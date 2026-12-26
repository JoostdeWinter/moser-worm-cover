# Format of `cover.json.xz`

The file is JSON compressed with xz. All numbers are integers or fractions written as text. Indices start at zero. Section 2 of the paper explains the terms.

| Key | Content |
| --- | --- |
| `normals`, `offsets` | the sides n·x ≤ h, counterclockwise |
| `branches` | the balanced sets of sides, in the order of the branches. The weights of each set are scaled so that the last one is 1. |
| `picks` | `picks[k][q]` tells which contact of branch k replaces each contact of an earlier branch q |
| `tree` | the case tree in preorder, with equal kinds of data stored together |

The tree has these lists.

| Key | Content |
| --- | --- |
| `kinds` | one letter for each node: `r` rotation, `o` comparison, `l` final case |
| `rotations` | for each `r`: the tangent of half the rotation angle. The node has one child for each branch. |
| `comparisons` | for each `o`: selected rotations, contact i, contact j. The first child assumes that i is visited no later than j, the second child the reverse. |
| `rows` | for each `l`: the selected rotations on the path to this case, numbered from the root |
| `sizes` | for each `l`: the number of inequalities used |
| `gaps`, `weights` | for all inequalities used: the row number minus the previous row number in the same case, and the positive weight |

The contacts of a case are P₋, P₊, P₀, then the right-facing directions from down to up, then the left-facing directions from up to down. They come from the selected rotations and from all comparisons on the path. With n contacts and m selected rotations the row numbers are as follows.

| Row number k | Inequality |
| --- | --- |
| k < n² | contact i is at least as far as contact j in direction i, with k = i·n + j |
| n² | P₊ is not to the left of P₋ |
| n² + 1 to n² + m | the strict inequality of each selected rotation |
| above n² + m | the weak inequalities from earlier branches, for each selected rotation in turn |
