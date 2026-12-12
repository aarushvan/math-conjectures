#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
export PYTHONDONTWRITEBYTECODE=1

LEAN_FILES=(
  01-dihedral-shuffle-squares/DihedralShuffleDisproof.lean
  02-oeis-a382427-a381717/WisemanA382427.lean
  03-oeis-a377090/HaslerLogCertificate.lean
  04-oeis-a384890/WisemanA384890.lean
  05-mo476077-johnston/JohnstonEsymmM345.lean
  05-mo476077-johnston/JohnstonM3LowerBound.lean
  06-berlow-stack-sorting/BerlowStackSorting.lean
  07-oeis-a384350/WisemanA384350.lean
  08-oeis-a383093/WisemanA383093.lean
  09-shuffle-antisquares/ShuffleAntiSquares.lean
  10-berlow-stack-sorting-132-213/BerlowMaxStart.lean
  11-mo475478-stanley-bivariate/TwoColumnIdentity.lean
  11-mo475478-stanley-bivariate/ExtremeRankFactor.lean
  11-mo475478-stanley-bivariate/WidthThreeSupport.lean
  12-mo507835-phan-lattice/PhanFiniteBlocks.lean
  13-oeis-a403080-diagonal-grid/DiagonalGrid.lean
)

echo "=== 1. Checking Lean 4 files for sorry/admit/unsafe/custom axioms ==="
if grep -rnE '\b(sorry|admit|axiom|unsafe)\b' "${LEAN_FILES[@]}"; then
  echo "ERROR: Forbidden proof placeholder or axiom keyword found!"
  exit 1
fi
echo "Clean: zero sorry/admit/axiom/unsafe tokens."

echo "=== 2. Checking repository for forbidden em dashes (U+2014) ==="
if grep -rn $'\xe2\x80\x94' --exclude-dir=.git --exclude="verify_a377090" --exclude="mo476077_search" .; then
  echo "ERROR: Forbidden U+2014 em dash found!"
  exit 1
fi
echo "Clean: zero em dashes across repository."

echo "=== 3. Kernel-checking all ${#LEAN_FILES[@]} Lean 4 proofs (leanprover/lean4:v4.36.0) ==="
for f in "${LEAN_FILES[@]}"; do
  echo "--- Compiling $f ---"
  if ! OUT="$(lean "$f" 2>&1)"; then
    echo "$OUT"
    exit 1
  fi
  echo "$OUT"
  if ! printf '%s\n' "$OUT" | awk '
    / depends on axioms: / {
      sub(/^.* depends on axioms: \[/, "")
      sub(/\]$/, "")
      count = split($0, deps, /, */)
      for (i = 1; i <= count; i++)
        if (deps[i] != "propext" && deps[i] != "Classical.choice" && deps[i] != "Quot.sound") {
          print "Unexpected Lean axiom:", deps[i]
          failed = 1
        }
    }
    END { exit failed }
  '; then
    echo "ERROR: Nonstandard Lean dependency detected in $f!"
    exit 1
  fi
done
echo "All ${#LEAN_FILES[@]} Lean 4 files kernel-checked cleanly."

echo "=== 4. Running Python verifiers across Tracks 01..16 ==="
python3 01-dihedral-shuffle-squares/verify_dihedral.py
python3 02-oeis-a382427-a381717/verify_a382427.py
python3 04-oeis-a384890/verify_a384890.py
python3 05-mo476077-johnston/python/verify_mo476077.py --self-test
python3 05-mo476077-johnston/python/verify_identities_m345.py
python3 06-berlow-stack-sorting/verify_berlow.py
python3 07-oeis-a384350/verify_a384350.py
python3 08-oeis-a383093/verify_a383093.py
python3 09-shuffle-antisquares/verify_antisquares.py
python3 10-berlow-stack-sorting-132-213/verify_berlow_132_213.py --through 13
python3 11-mo475478-stanley-bivariate/stanley_verify.py --degree 8
python3 11-mo475478-stanley-bivariate/verify_two_column.py
python3 11-mo475478-stanley-bivariate/verify_hooks.py
python3 11-mo475478-stanley-bivariate/verify_single_three.py --degree 10
python3 11-mo475478-stanley-bivariate/verify_strict_three.py
python3 11-mo475478-stanley-bivariate/audit_edges.py
python3 11-mo475478-stanley-bivariate/verify_width4.py --degree 18
python3 11-mo475478-stanley-bivariate/verify_one_two.py
python3 11-mo475478-stanley-bivariate/cone_certificate.py
python3 11-mo475478-stanley-bivariate/cone_certificate.py --one-two
python3 12-mo507835-phan-lattice/phan_periodic.py --dimensions 2 3 4 --periods 3 4 6 --steps 6000 --restarts 3
python3 12-mo507835-phan-lattice/verify_phan_n5.py
python3 13-oeis-a403080-diagonal-grid/verify_a403080.py
python3 13-oeis-a403080-diagonal-grid/verify_counts.py
python3 14-zhang-123-132-stack-sorting/verify_zhang_123_132.py
python3 15-oeis-a402716-graph-polynomial/verify_a402716.py
python3 16-mo325899-clifford-stanley/verify_mo325899.py --quick
python3 16-mo325899-clifford-stanley/verify_lifting.py

echo "=== 5. Compiling and running C / C++ verifiers ==="
BUILD_DIR="$(mktemp -d)"
trap 'rm -rf -- "$BUILD_DIR"' EXIT
clang -O3 -Wall -Wextra -Werror 03-oeis-a377090/verify_a377090.c -lm -o "$BUILD_DIR/verify_a377090"
"$BUILD_DIR/verify_a377090"

clang++ -O3 -std=c++20 -pthread -march=native 05-mo476077-johnston/cpp/mo476077_search.cpp -o "$BUILD_DIR/mo476077_search"
"$BUILD_DIR/mo476077_search" --blocks 3 12

echo "ALL CHECKS PASSED."
