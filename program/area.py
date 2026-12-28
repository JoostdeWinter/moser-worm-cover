"""Exact area of a shape. It also checks that the shape is bounded, that every side has an edge,
and that the shape contains a segment longer than one, which the proof needs.
Usage: python3 area.py shape.txt"""
import sys
from fractions import Fraction as Q
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from audit import polygon   # stops with an error if one of the three conditions fails

numbers = open(sys.argv[1]).read().split()
n = int(numbers[0])
sides = [tuple(map(int,numbers[1+3*i:4+3*i])) for i in range(n)]
area = polygon([(Q(x,10000),Q(y,10000)) for x,y,_ in sides],[Q(h,10**6) for *_,h in sides])
print(n,'sides. Area =',area,'=',float(area))
