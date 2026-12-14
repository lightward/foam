#!/usr/bin/env bash
# inert: the capability graph a set of vectors describes, read for inertness (tools/counter inert)
#
#   tools/counter inert                    the product's vectors, the vectors only a file can carry, and the reactive
#                                          room's, which must be caught
#   tools/counter inert vectors.jsonl ...  these vectors, each held to the property
#   tools/counter inert --write-reactive   the reactive room's vectors, on stdout, from assays/reactive.lean
#
# the vectors are a kernel's own answers (everyoneishere's bin/capabilities writes the product's): from each tape the
# moves it admits, and its own readings, every end as it stands and the seats at rest, on the tape and after each
# admitted move. this asks of the graph they describe: is a seat at rest stirred by another seat's move; is an end at
# rest moved, or read differently, by any move; and do two admitted moves fail to pass each other anywhere but on one
# open end. where so, the witnesses, each class with its shortest tape. one thing found on an end at rest is no
# witness: an end balanced by an answer and never acked, taken later by the ack of the seat it reaches for. balance is
# a reading and the kernel does not consult it (everyoneishere's model.md, "Measure: the readings": "Computed, never
# stored, and nothing in the kernel depends on it"), so that ack is the kernel's to allow; it is printed as the
# boundary between the two layers, counted, and exits 0. the product's readings are also held to the
# assay's own (the theorems in assays/everyoneishere.lean speak of the assay's `restsOn`; this is where that meets the
# kernel's word), and what an answer balances, which the assay has no entry for, is counted as the gap.
#
# the check must be able to fail: assays/reactive.lean is the same kernel with two rules bent (a pass is a transfer; a
# let-go end is taken), its vectors are committed beside it and rewritten here from its defs on every run, and the
# default run is red if they have moved or if the reading does not catch them. exit 0 only when every vectors file
# asked to hold shows no reaction and the reactive room is caught. a reading, never a proof: it says what was found on
# these tapes, as of this run. the reader is tools/inert.lean, run as one file under an assay's own text
set -u
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

product="assays/everyoneishere.lean"
reactive="assays/reactive.lean"
files=()
write=0
for a in "$@"; do
  case "$a" in
    --write-reactive) write=1 ;;
    -h|--help) sed -n '2,/^set -u/p' "$0" | sed '$d' | sed 's/^# \{0,1\}//'; exit 2 ;;
    *) [ -f "$a" ] || { echo "inert: no vectors at $a"; exit 2; }; files+=("hold:$a") ;;
  esac
done

# one file: an assay's own text (its grown form where that stands and is no older), then the reader, the assay's
# namespace opened where the reader says ASSAY
probe() {
  local assay="$1" ns="$2" out="$3" src grown
  src="$assay"; grown="grown/assays/$(basename "$assay")"
  if [ -f "$grown" ] && [ ! "$grown" -ot "$assay" ]; then src="$grown"; fi
  {
    echo "import Lean"
    grep -E '^import ' "$src"
    [ "$src" = "$assay" ] && echo "set_option warn.sorry false"
    grep -vE '^import ' "$src"
    echo
    sed "s/^open ASSAY\$/open $ns/" tools/inert.lean
  } > "$out"
  echo "$src"
}

tmp="$(mktemp -d /tmp/inert.XXXXXX)"
trap 'rm -rf "$tmp"' EXIT

if [ "$write" = 1 ]; then
  probe "$reactive" Reactive.Treaty "$tmp/write.lean" >/dev/null
  exec lake env lean --run "$tmp/write.lean" write reactive
fi

status=0
if [ ${#files[@]} -eq 0 ]; then
  for f in assays/everyoneishere.capabilities.jsonl assays/everyoneishere.files.capabilities.jsonl; do
    [ -f "$f" ] && files+=("hold:$f")
  done
  probe "$reactive" Reactive.Treaty "$tmp/write.lean" >/dev/null
  if lake env lean --run "$tmp/write.lean" write reactive > "$tmp/reactive.jsonl" && cmp -s "$tmp/reactive.jsonl" assays/reactive.capabilities.jsonl; then
    echo "the reactive room's vectors: identical to what assays/reactive.lean writes now"
  else
    echo "the reactive room's vectors: MOVED — assays/reactive.capabilities.jsonl is not what assays/reactive.lean writes (tools/counter inert --write-reactive)"
    status=1
  fi
  files+=("react:assays/reactive.capabilities.jsonl")
fi

src="$(probe "$product" EveryoneIsHere "$tmp/read.lean")"
echo "the assay read: $src"
lake env lean --run "$tmp/read.lean" "${files[@]}" || status=1
exit $status
