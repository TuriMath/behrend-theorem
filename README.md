# Behrend's theorem

There are a constant `C` and a threshold `N` such that for every `n ≥ N` and every primitive subset `A ⊆ {1, …, n}` (no element divides another distinct element), the logarithmic density of `A` is at most `C / √(log log n)`, that is, `(∑_{a ∈ A} 1/a) / log n ≤ C / √(log log n)`. The constant is uniform over all `n` and all primitive `A`.

**Source:** Wikipedia, "Behrend's theorem"; F. Behrend, "On sequences of numbers not divisible one by another", *J. London Math. Soc.* s1-10 (1935) 42–44.
**Status:** verified, Tier 3.

## What is checked

`Theorems/Behrend/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

An Erdős-style LYM argument.

1. (`Lym.lean`) For a primitive set of squarefree numbers `≤ n` and any `T ≥ ∑_{p ≤ n} 1/p`, a weighted LYM inequality on the divisor lattice gives `∑ k!/(a T^k) ≤ 1` with `k = ω(a)`; it is proved by induction on the number of prime factors.
2. (`Poisson.lean`) Stirling gives `T^k/k! ≤ 2 e^T/√T`, hence `∑_{a ∈ B} 1/a ≤ 2 e^T/√T`.
3. (`Mertens.lean`) `∑_{p ≤ n} 1/p ≤ log log n + c`, from Legendre's formula and a Chebyshev bound plus an Abel summation induction. Taking `T = log log n + c` gives `e^T = e^c log n`, so no lower Mertens bound is needed.
4. Write `a = b² c` with `c` squarefree and use `∑ 1/b² ≤ 2`.

Main Mathlib lemmas: `Stirling.le_factorial_stirling`, `Chebyshev.theta_le_log4_mul_x`, `Nat.factorization_factorial`, `Nat.prod_factorization_pow_eq_self`, `Nat.sq_mul_squarefree_of_pos`, `Nat.prod_primeFactors_of_squarefree`, `sum_Ioo_inv_sq_le`, `Real.log_le_sub_one_of_pos`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
