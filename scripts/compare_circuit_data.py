#!/usr/bin/env python3
"""compare_circuit_data.py CIRCUIT_DIR EMITTED : compares the text printed by EmitKmx.lean with circuit.kmx, segment by
segment, line by line and by SHA-256.  The last line is ALL_EQUAL or SOME_DIFF."""
import csv, hashlib, os, sys

folder, emitted = sys.argv[1], sys.argv[2]
lines = open(os.path.join(folder, "circuit.kmx")).read().splitlines()
rows = list(csv.DictReader(open(os.path.join(folder, "segments.tsv")), delimiter="\t"))
segments, current = {}, None
for line in open(emitted):
    line = line.rstrip("\n")
    if line.startswith("@@SEG "):
        current = line[6:]
        segments[current] = []
    elif current is not None and line:
        segments[current].append(line)
sha = lambda ls: hashlib.sha256(("\n".join(ls) + "\n").encode()).hexdigest()
ok = True
for r in rows:
    a, b, name = int(r["first_line"]), int(r["end_line"]), r["segment"]
    lean = segments.get(name)
    same = lean is not None and lean == lines[a:b] and sha(lean) == r["sha256"]
    ok &= same
    print("%-18s lines %6d  %s  %s" % (name, b - a, r["sha256"][:16], "EQUAL" if same else "DIFFERENT"))
print("ALL_EQUAL" if ok else "SOME_DIFF")
sys.exit(0 if ok else 1)
