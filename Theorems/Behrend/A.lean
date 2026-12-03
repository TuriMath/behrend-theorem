import Mathlib

/-!
# Behrend's theorem (1935): statement A (Noether)

Source: Wikipedia, "Behrend's theorem"; F. Behrend, J. London Math. Soc. s1-10 (1935), 42–44.
-/

namespace TuriMath.Behrend.A

/-- **Behrend's theorem.** There is one constant `C` and one threshold `N` such that for every
`n ≥ N` and every primitive `A ⊆ {1, …, n}`, the logarithmic density of `A` is at most
`C / √(log log n)`.

Mapping from the source quote to the Lean:
* "a set of integers from 1 to *n*" / "a subset of {1, …, *n*}" ↦ `A : Finset ℕ`, `A ⊆ Finset.Icc 1 n`
  (ℕ, not ℤ: the elements are the positive integers 1..n).
* "the weight of each integer *i* to be 1/*i*", "the total weight of the set" ↦ `∑ a ∈ A, 1 / (a : ℝ)`.
* "dividing … by log *n*" ↦ `/ Real.log n` (the quote allows log n as the normaliser; chosen over
  the harmonic number because it is the form in the bound).
* "no subset element is a multiple of any other element" ↦ `IsAntichain (· ∣ ·) (A : Set ℕ)`,
  i.e. for distinct `a, b ∈ A`, `¬ a ∣ b` (Mathlib's general antichain notion).
* "any primitive subset" ↦ `∀ A`, quantified *after* `C` and `N`: the constant is uniform over all
  `n` and all primitive `A` (that uniformity is the content of the theorem).
* "*O*(1/√(log log *n*))" (as `n → ∞`) ↦ `∃ C N, ∀ n ≥ N, … ≤ C / Real.sqrt (Real.log (Real.log n))`.
  "As `n → ∞`" is the threshold `N`; for `n ≥ N` large, `log log n > 0`, so the right side is not
  a junk value of `Real.sqrt` or division (a too-small `N` only makes the statement harder). -/
def Statement : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n →
    IsAntichain (· ∣ ·) (A : Set ℕ) →
      (∑ a ∈ A, 1 / (a : ℝ)) / Real.log n ≤ C / Real.sqrt (Real.log (Real.log n))

/-! ## Sanity section

Hypotheses of `Statement` (for a given `n`): `A ⊆ Finset.Icc 1 n` and `A` primitive.
They hold together for every `n ≥ 1` (so `N ≤ n` never makes the statement vacuous),
and for a non-trivial example. -/

/-- For every `n ≥ 1`, `A = {n}` is a primitive subset of `{1, …, n}`. -/
example (n : ℕ) (hn : 1 ≤ n) :
    ({n} : Finset ℕ) ⊆ Finset.Icc 1 n ∧ IsAntichain (· ∣ ·) (({n} : Finset ℕ) : Set ℕ) := by
  refine ⟨?_, ?_⟩
  · intro a ha
    simp only [Finset.mem_singleton] at ha
    subst ha
    simp [hn]
  · rw [Finset.coe_singleton]
    exact IsAntichain.singleton

/-- A non-trivial primitive set: `{6, 7, 8, 9, 10} ⊆ {1, …, 10}`. -/
example :
    ({6, 7, 8, 9, 10} : Finset ℕ) ⊆ Finset.Icc 1 10 ∧
      IsAntichain (· ∣ ·) (({6, 7, 8, 9, 10} : Finset ℕ) : Set ℕ) := by
  refine ⟨by decide, ?_⟩
  intro a ha b hb hab
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    simp_all

/-- The right-hand side is meaningful for large `n`: `log log n > 0` once `n ≥ 16`
(as `log 16 > 1`), so `√(log log n) > 0`. -/
example (n : ℕ) (hn : 16 ≤ n) : 0 < Real.sqrt (Real.log (Real.log n)) := by
  apply Real.sqrt_pos.mpr
  apply Real.log_pos
  have h16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have he : Real.exp 1 < 16 := by
    have := Real.exp_one_lt_d9
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 16 := Real.log_lt_log (Real.exp_pos 1) he
    _ ≤ Real.log n := Real.log_le_log (by norm_num) h16

end TuriMath.Behrend.A
