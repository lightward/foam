#!/usr/bin/env python3
"""buzzers: a desk laid out with in.here's buzzers frame, compiled to a Lean assay whose reach is foam's, not ours.

Reads lines `N<TAB>words` on stdin: a room tape's entries by number (only the buzzer shapes are read; anything else,
including `means N: …`, is skipped unread, so a person's own words never cross). Writes the assay on stdout.

  place / someone                  pieces, named by their entry number: place #5 is probe p5, someone #8 hears d8
  hears S P                        S's seat hears place P
  lands N                          (accepted; landing is what a door is)
  passes P Q                       Q also holds what P holds
  tells S X                        X (a place, or someone's direct probe) also holds what S hears
  me S                             the seat the walls are about
  private N                        a wall: writing N changes nothing S (me) hears
  off N                            line N taken back
  maybe tells …                    skipped, and said so: certain paths only in this slice

The reading of each probe is defined in Lean as its own field followed by the readings it relays from, so a wall
through a chain is the grow's to prove (or not), never this compiler's to have summed. The recursion runs on fuel (one
step per probe), structural, so Lean needs no termination argument; a loop in the relays is refused by name here,
since a loop's reach is a fixed point over time (a drip), which a static reading can't hold yet.
"""
import re, sys

lines = []
for raw in sys.stdin:
    m = re.match(r'^(\d+)\t(.*)$', raw.rstrip('\n'))
    if m: lines.append((int(m.group(1)), m.group(2).strip()))

offs = {int(t.split()[1]) for _, t in lines if re.fullmatch(r'off \d+', t)}
live = [(n, t) for n, t in lines if n not in offs]
places = [n for n, t in live if t == 'place']
people = [n for n, t in live if t == 'someone']
P, S = set(places), set(people)
skipped, unfit = [], []
hears, relays, me, private = {s: [] for s in people}, {}, None, []

def probe(n): return f'p{n}' if n in P else f'd{n}'

for n, t in live:
    w = t.split()
    if t.startswith('maybe tells'): skipped.append(n); continue
    if w[:1] == ['hears'] and len(w) == 3 and w[1].isascii() and w[1].isdigit() and w[2].isascii() and w[2].isdigit():
        a, b = int(w[1]), int(w[2])
        if a in S and b in P: hears[a].append(probe(b))
        else: unfit.append(n)
    elif w[:1] == ['passes'] and len(w) == 3 and w[1].isascii() and w[1].isdigit() and w[2].isascii() and w[2].isdigit():
        a, b = int(w[1]), int(w[2])
        if a in P and b in P and a != b: relays.setdefault(probe(b), []).append(('probe', probe(a)))
        else: unfit.append(n)
    elif w[:1] == ['tells'] and len(w) == 3 and w[1].isascii() and w[1].isdigit() and w[2].isascii() and w[2].isdigit():
        a, b = int(w[1]), int(w[2])
        if a in S and (b in P or b in S) and a != b: relays.setdefault(probe(b), []).append(('seat', a))
        else: unfit.append(n)
    elif w[:1] == ['me'] and len(w) == 2 and w[1].isascii() and w[1].isdigit():
        if int(w[1]) in S: me = int(w[1])
        else: unfit.append(n)
    elif w[:1] == ['private'] and len(w) == 2 and w[1].isascii() and w[1].isdigit():
        if int(w[1]) in P or int(w[1]) in S:
            if int(w[1]) not in private: private.append(int(w[1]))
        else: unfit.append(n)
    elif w[:1] and w[0] in ('hears', 'passes', 'tells', 'me', 'private', 'lands') and not (w[0] == 'lands' and len(w) == 2):
        unfit.append(n)

def seat(s): return hears[s] + [f'd{s}']
probes = [probe(n) for n in sorted(P | S)]
deps = {q: list(dict.fromkeys(x for kind, v in relays.get(q, []) for x in ([v] if kind == 'probe' else seat(v)))) for q in probes}

# a loop in the relays: refused by name
state, loop = {}, None
def visit(q, path):
    global loop
    if loop: return
    state[q] = 1
    for d in deps[q]:
        if state.get(d) == 1: loop = path[path.index(d):] + [d] if d in path else [q, d]; return
        if not state.get(d):
            visit(d, path + [d])
            if loop: return
    state[q] = 2
for q in probes:
    if not state.get(q): visit(q, [q])

name = 'Desk'
out = ['import Witness', 'open Room Face Witness', 'set_option autoImplicit false', '', f'namespace Buzzers.{name}', '']
out.append('-- compiled by tools/buzzers.py from a room\'s buzzer lines, numbers only; ' +
           (f'{len(skipped)} "maybe tells" line(s) skipped (certain paths only); ' if skipped else '') +
           (f'{len(unfit)} line(s) that don\'t fit skipped' if unfit else 'every line fit'))
if loop:
    out.append(f'-- REFUSED: the relays loop ({" → ".join(loop)}); a loop\'s reach is a fixed point over time, which a static reading can\'t hold yet')
    out.append(f'end Buzzers.{name}')
    print('\n'.join(out)); sys.exit(0)
if me is None or not private:
    out.append('-- nothing to prove: no `me`, or no `private` walls')
    out.append(f'end Buzzers.{name}')
    print('\n'.join(out)); sys.exit(0)

out += ['inductive Probe where', '  | ' + ' | '.join(probes), '  deriving DecidableEq', '']
out += ['structure Desk where'] + [f'  {q} : List Nat' for q in probes] + ['']
fuel = len(probes)
out.append('-- what a probe holds: its own field, then what each probe it relays from holds (one step of fuel per hop)')
out.append('def holds : Nat → Desk → Probe → List Nat')
out.append('  | 0, _, _ => []')
for q in probes:
    rhs = ' ++ '.join([f'r.{q}'] + [f'holds k r .{d}' for d in deps[q]])
    out.append(f'  | {"k" if deps[q] else "_"} + 1, r, .{q} => {rhs}')
out += ['', f'def deskFace : Face := ⟨Desk, Probe, List Nat, fun r q => holds {fuel} r q⟩', '']
out += [f'def youSeat : List Probe := [{", ".join("." + q for q in seat(me))}]', '']
for n in private:
    q = probe(n)
    out.append(f'def write{n} (r : Desk) (x : Nat) : Desk := {{ r with {q} := x :: r.{q} }}')
out.append('')
for n in private:
    out.append(f'theorem private{n}_changes_nothing_you_hear (r : Desk) (x : Nat) :')
    out.append(f'    reads deskFace youSeat (write{n} r x) = reads deskFace youSeat r := sorry')
    out.append('')
out.append(f'end Buzzers.{name}')
print('\n'.join(out))
