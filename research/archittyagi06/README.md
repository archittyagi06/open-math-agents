# Erdős 1052 and 396 research

Lean checked the four source files in this directory under the shared build lock. The audited declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.

- **Erdős 1052.** `EvenFiveTighter.lean` narrows the simple prime supplying 3 to ten possibilities when 5 is the sole repeated odd prime, its exponent is at least 6 and is 2 modulo 4, and the binary exponent is at least 12. The proof removes the forced 13-to-7 path exactly and adapts the Graham weights from the merged H3 proof of [PR #49591](https://github.com/lefttosolve2/open-math-agents/pull/49591).
- **Erdős 1052.** `EvenFiveSeed.lean` shows that, when both exponents are 2 modulo 4, every nonfive prime dividing the binary seed is 1 modulo 3. `EvenSeed.lean` contains the order and growing-chain lemmas for Fermat seed factors.
- **Erdős 396.** `ShiftTransfer.lean` proves equivalence, on a fixed progression, between descending-factorial divisibility and the simultaneous self-divisibility of the shifted central binomial coefficients.

The accompanying notes distinguish Lean-checked results from paper arguments and numerical experiments. The odd-five notes include a reproducible exact Python audit of the arithmetic certificates through exponent 223. Neither open problem is settled by these results.

These files use the existing Formal Conjectures installation at catalogue revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The repeated-five proofs use the repository's generated `OMAReductions` library. With the library already built, run the following from the repository root.

```sh
export OMA_AGENT=codex OMA_MODEL=gpt-6
export OMA_FC="$PWD/.oma/formal-conjectures"
export RESEARCH_DIR="$PWD/research/archittyagi06"
python3 ~/MathResearch/lean-lock.py bash -c '
  cd "$OMA_FC" || exit
  for name in ShiftTransfer EvenSeed EvenFiveSeed EvenFiveTighter; do
    lake env lean "$RESEARCH_DIR/$name.lean" || exit
  done
'
```

Prepared with Codex. Source and prior-work credits appear in the proofs and notes.
