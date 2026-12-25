module

public import MoserPolygon.Checker
public import MoserWormCover.FiniteArcReduction
public import MoserWormCover.PlanarGeometry
import Mathlib.Tactic

/-! # Vectors and lists of the checker -/

@[expose] public section

open Finset MoserWorm MoserWorm.UpperBound

namespace MoserWorm.Polygon

noncomputable section

def V.x (v : V) : ℝ := (v.a : ℝ) - v.b
def V.y (v : V) : ℝ := (v.c : ℝ) - v.d
def V.pl (v : V) : Plane := ⟨v.x, v.y⟩

def dot (v : V) (p : Plane) : ℝ := v.x * p.re + v.y * p.im
def crR (u v : V) : ℝ := u.x * v.y - u.y * v.x

theorem inner_pl (v : V) (p : Plane) : inner ℝ v.pl p = dot v p := by
  rw [inner_plane]; rfl

theorem crP_sub (u v : V) : (crP u v : ℝ) - crN u v = crR u v := by
  simp only [crP, crN, crR, V.x, V.y, Nat.add_eq, Nat.mul_eq]; push_cast; ring

theorem dtP_sub (u v : V) : (dtP u v : ℝ) - dtN u v = u.x * v.x + u.y * v.y := by
  simp only [dtP, dtN, V.x, V.y, Nat.add_eq, Nat.mul_eq]; push_cast; ring

theorem crR_pos {u v : V} (h : Nat.blt (crN u v) (crP u v) = true) : 0 < crR u v := by
  rw [← crP_sub, sub_pos, Nat.cast_lt]; exact Nat.blt_eq.mp h

theorem Rot.ap_x (R : Rot) (v : V) : (R.ap v).x = R.m.x * v.x - R.m.y * v.y := by
  obtain ⟨⟨a, b, c, d⟩, r⟩ := R
  obtain ⟨a', b', c', d'⟩ := v
  simp only [Rot.ap, V.x, V.y, Nat.add_eq, Nat.mul_eq]; push_cast; ring

theorem Rot.ap_y (R : Rot) (v : V) : (R.ap v).y = R.m.y * v.x + R.m.x * v.y := by
  obtain ⟨⟨a, b, c, d⟩, r⟩ := R
  obtain ⟨a', b', c', d'⟩ := v
  simp only [Rot.ap, V.x, V.y, Nat.add_eq, Nat.mul_eq]; push_cast; ring

theorem now_eq {α : Type} (x : ℕ) (f : ℕ → α) : now x f = f x := by cases x <;> rfl

theorem both_eq (x y : Bool) : Bool.rec (motive := fun _ => Bool) false y x = (x && y) := by
  cases x <;> rfl

theorem beq_eq {u v : V} (h : V.beq u v = true) : u = v := by
  obtain ⟨a, b, c, d⟩ := u
  obtain ⟨a', b', c', d'⟩ := v
  simp only [V.beq, both_eq, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-! ## Lists -/

theorem nth_getElem {α : Type} (l : List α) (z : α) (i : ℕ) (h : i < l.length) :
    nth l z i = l[i] := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih => cases i with
    | zero => rfl
    | succ j => exact ih j (by simpa using h)

theorem nth_mem {α : Type} {l : List α} {z : α} {i : ℕ} (h : i < l.length) : nth l z i ∈ l := by
  rw [nth_getElem _ _ _ h]; exact List.getElem_mem h

theorem at'_spec {α : Type} {l : List α} {i : ℕ} {f : α → Bool} (h : at' l i f = true) :
    ∃ x ∈ l, f x = true := by
  induction l generalizing i with
  | nil => exact absurd h (by simp [at'])
  | cons x xs ih => cases i with
    | zero => exact ⟨x, by simp, h⟩
    | succ j =>
      obtain ⟨y, hy, hf⟩ := ih (i := j) h
      exact ⟨y, by simp [hy], hf⟩

theorem all_iff {α : Type} (f : α → Bool) (l : List α) :
    all f l = true ↔ ∀ x ∈ l, f x = true := by
  induction l with
  | nil => simp [all]
  | cons x xs ih =>
    have : all f (x :: xs) = (f x && all f xs) := both_eq _ _
    rw [this]; simp [ih]

theorem any_iff {α : Type} (f : α → Bool) (l : List α) :
    any f l = true ↔ ∃ x ∈ l, f x = true := by
  induction l with
  | nil => simp [any]
  | cons x xs ih =>
    have : any f (x :: xs) = (f x || any f xs) := by
      change Bool.rec (motive := fun _ => Bool) (any f xs) true (f x) = _
      cases f x <;> rfl
    rw [this]; simp [ih]

theorem len_eq {α : Type} (l : List α) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

theorem app_eq {α : Type} (l m : List α) : app l m = l ++ m := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

/-! ## Order of the labels -/

theorem cr_trans {u v w : V} {σ : ℝ} (hu : 0 < σ * u.x) (hv : 0 < σ * v.x) (hw : 0 < σ * w.x)
    (h1 : 0 < crR u v) (h2 : 0 < crR v w) : 0 < crR u w := by
  have hid : (σ * v.x) * crR u w = (σ * u.x) * crR v w + (σ * w.x) * crR u v := by
    simp only [crR]; ring
  have : 0 < (σ * v.x) * crR u w := by rw [hid]; positivity
  exact pos_of_mul_pos_right this hv.le

/-- Facing one side and turning counterclockwise. -/
def Turns (σ : ℝ) (l : List V) : Prop :=
  (∀ v ∈ l, 0 < σ * v.x) ∧ l.Pairwise (fun a b => 0 < crR a b)

theorem Turns.cons {σ : ℝ} {u : V} {l : List V} (hu : 0 < σ * u.x) (h : Turns σ l)
    (h1 : ∀ v ∈ l, 0 < crR u v) : Turns σ (u :: l) :=
  ⟨by simpa using ⟨hu, h.1⟩, List.pairwise_cons.mpr ⟨h1, h.2⟩⟩

theorem side_pos {a b : ℕ} (h : Nat.blt b a = true) : (0 : ℝ) < a - b := by
  rw [sub_pos, Nat.cast_lt]; exact Nat.blt_eq.mp h

theorem rightGo_spec (l : List V) (u : V) (hu : 0 < 1 * u.x)
    (h : rightGo l u.a u.b u.c u.d = true) : Turns 1 l ∧ ∀ v ∈ l, 0 < crR u v := by
  induction l generalizing u with
  | nil => exact ⟨⟨by simp, by simp⟩, by simp⟩
  | cons v l ih =>
    have h' : (Nat.blt v.b v.a && (Nat.blt (crN u v) (crP u v) && rightGo l v.a v.b v.c v.d))
        = true := by rw [← both_eq, ← both_eq]; exact h
    simp only [Bool.and_eq_true] at h'
    have hv : 0 < 1 * v.x := by rw [one_mul]; exact side_pos h'.1
    have h1 := crR_pos h'.2.1
    obtain ⟨h2, h3⟩ := ih v hv h'.2.2
    refine ⟨h2.cons hv h3, fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact h1
    · exact cr_trans hu hv (h2.1 w hw) h1 (h3 w hw)

theorem leftGo_spec (l : List V) (u : V) (hu : 0 < -1 * u.x)
    (h : leftGo l u.a u.b u.c u.d = true) : Turns (-1) l ∧ ∀ v ∈ l, 0 < crR u v := by
  induction l generalizing u with
  | nil => exact ⟨⟨by simp, by simp⟩, by simp⟩
  | cons v l ih =>
    have h' : (Nat.blt v.a v.b && (Nat.blt (crN u v) (crP u v) && leftGo l v.a v.b v.c v.d))
        = true := by rw [← both_eq, ← both_eq]; exact h
    simp only [Bool.and_eq_true] at h'
    have hv : 0 < -1 * v.x := by have := side_pos h'.1; simp only [V.x]; linarith
    have h1 := crR_pos h'.2.1
    obtain ⟨h2, h3⟩ := ih v hv h'.2.2
    refine ⟨h2.cons hv h3, fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact h1
    · exact cr_trans hu hv (h2.1 w hw) h1 (h3 w hw)

theorem right_spec {l : List V} (h : right l = true) : Turns 1 l := by
  cases l with
  | nil => exact ⟨by simp, by simp⟩
  | cons u l =>
    have h' : (Nat.blt u.b u.a && rightGo l u.a u.b u.c u.d) = true := by
      rw [← both_eq]; exact h
    simp only [Bool.and_eq_true] at h'
    have hu : 0 < 1 * u.x := by rw [one_mul]; exact side_pos h'.1
    obtain ⟨h2, h3⟩ := rightGo_spec l u hu h'.2
    exact h2.cons hu h3

theorem left_spec {l : List V} (h : left l = true) : Turns (-1) l := by
  cases l with
  | nil => exact ⟨by simp, by simp⟩
  | cons u l =>
    have h' : (Nat.blt u.a u.b && leftGo l u.a u.b u.c u.d) = true := by
      rw [← both_eq]; exact h
    simp only [Bool.and_eq_true] at h'
    have hu : 0 < -1 * u.x := by have := side_pos h'.1; simp only [V.x]; linarith
    obtain ⟨h2, h3⟩ := leftGo_spec l u hu h'.2
    exact h2.cons hu h3

theorem labels_eq (R L : List V) :
    labels R L = ⟨0, 0, 0, 1⟩ :: ⟨0, 0, 0, 2⟩ :: (R ++ ⟨0, 0, 1, 0⟩ :: L) := by
  rw [labels, app_eq]

theorem labels_length (R L : List V) : (labels R L).length = R.length + L.length + 3 := by
  simp [labels_eq]; omega

theorem labels_right (R L : List V) (z : V) (i : ℕ) (h : i < R.length) :
    nth (labels R L) z (i + 2) = R[i] := by
  rw [nth_getElem _ _ _ (by rw [labels_length]; omega)]
  simp [labels_eq, List.getElem_append_left h]

theorem labels_top (R L : List V) (z : V) : nth (labels R L) z (R.length + 2) = ⟨0, 0, 1, 0⟩ := by
  rw [nth_getElem _ _ _ (by rw [labels_length]; omega)]
  simp [labels_eq]

theorem labels_left (R L : List V) (z : V) (j : ℕ) (h : j < L.length) :
    nth (labels R L) z (R.length + 3 + j) = L[j] := by
  rw [nth_getElem _ _ _ (by rw [labels_length]; omega)]
  have h1 : R.length + 3 + j = R.length + (j + 1) + 2 := by omega
  simp only [h1, labels_eq, List.getElem_cons_succ]
  rw [List.getElem_append_right (by omega)]
  simp

end

end MoserWorm.Polygon

end
