"""Read-only source audit for the OpenAI archive used by the number-field reduction.

Run with Python 3.10+ and a Git repository containing the fixed revision.
This checks source imports and explicit assembly references. No Lean proof
is checked. The full graph of elaborated proof terms may contain more edges.
"""
from graphlib import TopologicalSorter
from pathlib import Path
import os
import re
import subprocess
import sys

REV = "25d68c071b4859f800ddbe07a3d51f37830104d2"
PREFIX = "OAI.NumberTheory.Transcendence."
ENTRY = PREFIX + "Proofs.PeriodComparison"
ROOTS = [PREFIX + s for s in (
    "MumfordTate.E.CommonTheorem",
    "MumfordTate.B.InvariantVectorComparison",
    "MumfordTate.G.ComparisonTheorem",
)]
IMPORT = re.compile(r"^(?:public |private |meta |all )*import (?:all )?(OAI\.\S+)", re.M)
ASSEMBLY = re.compile(r"^theorem ([\w.]+?)\.assembled\b(.*?)(?=\n\n|\Z)", re.M | re.S)
CALL = re.compile(r"\(@([\w.]+?)\.assembled\b")
TOKENS = re.compile(r"\b(?:axiom|sorry|admit|native_decide|implemented_by|unsafe)\b")


def closure(edges, roots):
    pending, seen = list(roots), set()
    while pending:
        node = pending.pop()
        if node not in seen:
            pending.extend(edges[node])
            seen.add(node)
    return seen


def analyze(read):
    imports, assembly, hits = {}, {}, []
    pending = [ENTRY]
    while pending:
        name = pending.pop()
        if name in imports:
            continue
        src = read(name)
        imports[name] = IMPORT.findall(src)
        pending.extend(imports[name])
        for target, body in ASSEMBLY.findall(src):
            if target in assembly:
                raise ValueError(f"Duplicate assembly target {target}")
            assembly[target] = CALL.findall(body)
        for i, line in enumerate(src.splitlines(), 1):
            if TOKENS.search(line):
                hits.append((name, i, line))
    print("OAI source modules in the import scan", len(imports))
    print("Source token hits including prose, inspect manually")
    for name, number, line in sorted(hits):
        print(name, number, line)
    list(TopologicalSorter(imports).static_order())
    list(TopologicalSorter(assembly).static_order())
    print("Explicit assembly roots and dependencies including each root")
    for name in ROOTS:
        print(name, len(closure(assembly, [name])))
    both = closure(assembly, ROOTS[:2])
    print("Union of common group and invariant vector dependencies", len(both))
    print("Assembly targets from G and Spec in this union")
    for t in sorted(both):
        if t.startswith((PREFIX+"MumfordTate.G.", PREFIX+"MumfordTate.Spec.")):
            print(t)


def main(repo):
    with subprocess.Popen(
        ["git", "-C", str(repo), "cat-file", "--batch"],
        env={**os.environ, 'GIT_NO_LAZY_FETCH':'1'},
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
    ) as git:
        def read(name):
            key = f"{REV}:lean/{name.replace('.', '/')}.lean"
            git.stdin.write((key+"\n").encode())
            git.stdin.flush()
            info = git.stdout.readline().split()
            if len(info)!=3 or info[1]!=b"blob":
                raise FileNotFoundError(key)
            src = git.stdout.read(int(info[2]))
            if git.stdout.read(1)!=b"\n":
                raise EOFError(key)
            return src.decode("utf-8")
        try:
            analyze(read)
        finally:
            git.stdin.close()


if __name__ == "__main__":
    main(Path(sys.argv[1]))
