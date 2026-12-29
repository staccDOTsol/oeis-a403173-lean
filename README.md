> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# oeis-a403173-lean

Standalone zero-import Lean `4.37.1` companion formalization of structural obstructions, verified witnesses, and bounded exclusion for **OEIS A403173** (`google-deepmind/formal-conjectures#12819`: prime-complete consecutive composites).

Author: `@staccoverflow` (https://x.com/staccoverflow)

## Verified Theorems (`namespace OeisA403173`)

- `prime_complete_two_dvd` (std-3): every prime-complete integer is even (`2 | n`).
- `prime_complete_missing_prime` (`0` axioms): if primes `q < p` satisfy `p | n` and `!(q | n)`, then `n` is not prime-complete.
- `composite_gpf_two_mul_le` (std-3): every composite `x > 1` with prime factor `p | x` satisfies `2 * p <= x`.
- `consecutive_composites_gpf_bound` (std-3): for any run of `k` consecutive composites `m, ..., m+k-1` and prime `p | (m+i)`, `2 * p <= m + k - 1`.
- `witnesses_prime_complete` (`0` axioms): kernel-verified check of 9 consecutive-composite prime-complete runs: `(8, 3, 5)`, `(14, 3, 7)`, `(20, 3, 11)`, `(48, 3, 7)`, `(54, 3, 11)`, `(63, 4, 13)` (achieving `a(n) = 4`), `(98, 3, 11)`, `(350, 3, 13)`, `(440, 3, 17)`.
- `no_k5_1_to_100`, `no_k5_101_to_200`, `no_k5_201_to_300`, `no_k5_301_to_400`, `no_k5_401_to_500` (`0` axioms each): kernel-verified exclusion of all `k >= 5` consecutive-composite runs starting at `1 <= m <= 500`.

Notes on docstrings & scope: lines 26 and 222 mention `no_k5_start_le_500`, which is split into the five 100-element theorems `no_k5_1_to_100..no_k5_401_to_500`. The executable checkers (`isPrimeB`, `maxGpfRange`, `isRangePrimeCompleteB`) match `PrimeCompleteSpec` by inspection without a separate formal bridge theorem. The file is kept byte-for-byte identical to the audited SHA256.

## Contents

- `OEISA403173.lean` (`232` lines, `8,225` bytes, zero Mathlib, zero Std, zero `sorry`, zero `native_decide`, `-DautoImplicit=false`)
- `LICENSE` (MIT)
- `CHANGELOG.md`
- `.github/FUNDING.yml`
- `SHA256SUMS.txt`

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA403173.lean
shasum -a 256 -c SHA256SUMS.txt
```

`7/10` theorems use `0` axioms; the remaining `3/10` depend only on `[propext, Classical.choice, Quot.sound]`.
The general `le_four` conjecture remains open.
