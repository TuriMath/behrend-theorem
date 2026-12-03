import Mathlib

/-!
# Behrend's theorem (1935), statement B

Formalizer B (Gauss), written blind to statement A.

## Source quote → Lean, line by line

* "a set of integers from 1 to n" / "A subset of {1, …, n}"
    ↦ `A : Finset ℕ` with `A ⊆ Finset.Icc 1 n`.
* "the weight of each integer i to be 1/i … the total weight of the set"
    ↦ `∑ a ∈ A, (1 : ℝ) / a`.
* "dividing … by log n" (the quote allows log n instead of the n-th harmonic number)
    ↦ `logDensity n A = (∑ a ∈ A, 1 / a) / Real.log n`.
* "primitive: no subset element is a multiple of any other element"
    ↦ `IsPrimitive A : ∀ a ∈ A, ∀ b ∈ A, a ∣ b → a = b`
      (for distinct a, b in A, a does not divide b).
* "the logarithmic density of any primitive subset must be small … O(1/√(log log n))"
    ↦ `∃ C N, ∀ n ≥ N, ∀ A, A ⊆ Icc 1 n → IsPrimitive A →
         logDensity n A ≤ C / √(log (log n))`.
  The O is as n → ∞ (hence "for all n ≥ N"), and the constant C is one constant
  for every n and every primitive A (C and N are chosen before n and A).
  The densities are nonnegative, so a one-sided bound is the same as `|·| ≤ C·|·|`.
-/

namespace TuriMath.Behrend.B

/-- A finite set of naturals is primitive: no element divides a different element. -/
def IsPrimitive (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ∣ b → a = b

/-- Logarithmic density of `A ⊆ {1, …, n}`: total weight `∑ 1/a`, divided by `log n`. -/
noncomputable def logDensity (n : ℕ) (A : Finset ℕ) : ℝ :=
  (∑ a ∈ A, (1 : ℝ) / a) / Real.log n

/-- **Behrend's theorem.** There are constants `C` and `N` such that for every `n ≥ N`
and every primitive `A ⊆ {1, …, n}`, the logarithmic density of `A` is at most
`C / √(log log n)`. -/
def Statement : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 n → IsPrimitive A →
      logDensity n A ≤ C / Real.sqrt (Real.log (Real.log n))

/-! ## Sanity section -/

instance (A : Finset ℕ) : Decidable (IsPrimitive A) := by
  unfold IsPrimitive; infer_instance

/-- The hypotheses can all hold at once: `{2, 3} ⊆ {1, …, 3}` and is primitive. -/
example : ({2, 3} : Finset ℕ) ⊆ Finset.Icc 1 3 ∧ IsPrimitive {2, 3} := by decide

/-- `{1}` on its own is primitive (as the issue notes). -/
example : IsPrimitive {1} := by decide

/-- Concrete check: `{6, 10, 15}` is primitive (no one divides another). -/
example : IsPrimitive {6, 10, 15} := by decide

/-- Concrete check: the odd-half `{6, 7, 8, 9, 10, 11}` ⊆ {1,…,11} is primitive
(every element is > 11/2, so no element has a proper multiple in range). -/
example : IsPrimitive (Finset.Icc 6 11) := by decide

/-- Concrete check: `{2, 4}` is not primitive, since 2 ∣ 4. -/
example : ¬ IsPrimitive {2, 4} := by decide

/-- Concrete check: `{1, 5}` is not primitive, since 1 divides everything. -/
example : ¬ IsPrimitive {1, 5} := by decide

/-- The total weight of `{2, 3}` is `1/2 + 1/3 = 5/6`. -/
example : (∑ a ∈ ({2, 3} : Finset ℕ), (1 : ℝ) / a) = 5 / 6 := by
  rw [Finset.sum_pair (by norm_num)]; norm_num

/-- For `n = 16` the bound is meaningful: `log (log 16) > 0`, since `16 > e^e`. -/
lemma loglog_pos_16 : 0 < Real.log (Real.log (16 : ℕ)) := by
  apply Real.log_pos
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  push_cast
  linarith

/-- Not vacuous: the bound with `C = 0` fails, because `{1}` has positive
logarithmic density for `n = 16`. So the statement really bounds something positive. -/
example : ¬ (∀ n : ℕ, 16 ≤ n → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → IsPrimitive A →
    logDensity n A ≤ 0 / Real.sqrt (Real.log (Real.log n))) := by
  intro h
  have h1 := h 16 le_rfl {1} (by decide) (by decide)
  have hlog : 0 < Real.log (16 : ℕ) := Real.log_pos (by norm_num)
  have : 0 < logDensity 16 {1} := by
    unfold logDensity
    simp only [Finset.sum_singleton, Nat.cast_one, div_one]
    exact div_pos one_pos hlog
  simp at h1
  linarith

end TuriMath.Behrend.B
