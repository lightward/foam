#!/usr/bin/env bash
# capability: the product's kernel and its assay, asked the same questions (tools/counter capability)
#
#   tools/counter capability [vectors.jsonl] [--rows]
#
# the vectors (default assays/everyoneishere.capabilities.jsonl) are everyoneishere's kernel's own answers, written
# there by its bin/capabilities: from each tape, every candidate next move, and which it admitted. this asks
# EveryoneIsHere.admit the same candidates on the same tapes and prints the counts, every class of move where the
# two part with its shortest tape, and with --rows every row that parted. silent it is not: exit 0 only when
# nothing parted. the reader is tools/capability.lean, run as one file under the assay's own text (the grown assay
# where it stands and is no older than its source, so no vacancy is read; else the assay as written), the way a
# treaty vector is read against a trail: the admit asked is the assay's by construction
set -u
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

assay="assays/everyoneishere.lean"
vectors="assays/everyoneishere.capabilities.jsonl"
flags=()
for a in "$@"; do
  case "$a" in
    --rows) flags+=("$a") ;;
    -h|--help) sed -n '2,/^set -u/p' "$0" | sed '$d' | sed 's/^# \{0,1\}//'; exit 2 ;;
    *) vectors="$a" ;;
  esac
done
[ -f "$vectors" ] || { echo "capability: no vectors at $vectors (everyoneishere's bin/capabilities writes them)"; exit 2; }

src="$assay"
grown="grown/assays/$(basename "$assay")"
if [ -f "$grown" ] && [ ! "$grown" -ot "$assay" ]; then src="$grown"; fi

probe="$(mktemp /tmp/capability.XXXXXX).lean"
trap 'rm -f "$probe" "${probe%.lean}"' EXIT
{
  echo "import Lean"
  grep -E '^import ' "$src"
  [ "$src" = "$assay" ] && echo "set_option warn.sorry false"
  grep -vE '^import ' "$src"
  echo
  cat tools/capability.lean
} > "$probe"
echo "the assay read: $src"
lake env lean --run "$probe" "$vectors" ${flags[@]+"${flags[@]}"}
