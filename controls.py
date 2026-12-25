"""Damages a valid proof in ten ways. Both checkers must reject every damaged copy.
Usage: python3 controls.py [cover.json.xz]"""
import json, lzma, sys
from fractions import Fraction as Q
from pathlib import Path
import audit, verify

name = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('cover.json.xz')
raw = lzma.open(name,'rt').read()

def smaller(c): c['offsets'][0] = str(Q(c['offsets'][0])*Q(99,100))
def tilted(c): c['normals'][1][1] = str(Q(c['normals'][1][1])+Q(1,50))
def lost_branch(c): c['branches'].pop()
def swapped(c): c['branches'][:2] = c['branches'][1::-1]
def lost_case(c): c['tree']['kinds'] = c['tree']['kinds'][:-1]
def heavier(c): c['tree']['weights'][0] *= 1000
def negative(c): c['tree']['weights'][1] *= -1
def lost_weight(c): c['tree']['weights'].pop()
def turned(c): c['tree']['rotations'][0] = '-1'
def fraction(c): c['tree']['weights'][2] += 0.5

for f in (smaller,tilted,lost_branch,swapped,lost_case,heavier,negative,lost_weight,turned,fraction):
    for tool,run in (('verify',verify.verify),('audit',audit.main)):
        c = json.loads(raw)
        f(c)
        try:
            run(c)
        except (ValueError,ArithmeticError,LookupError) as e:
            print(f'{f.__name__:12s}{tool:7s} rejected: {e}')
        else:
            sys.exit(f'NOT REJECTED: {f.__name__} by {tool}')
print('PASS. Every damaged copy was rejected.')
