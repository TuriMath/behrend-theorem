import Mathlib

/-!
# Mertens-type upper bounds (elementary)

* `Σ_{p ≤ n} log p / p ≤ log n + log 4`
* `Σ_{p ≤ n} 1 / p ≤ log log n + c`   (`n ≥ 2`)
-/

namespace TuriMath.Behrend

open Real Finset Nat

/-- `Σ_{p ≤ n, p prime} f p`, as a sum over `primesLE n`. -/
lemma legendre_ge (p n : ℕ) (hp : p.Prime) : n / p ≤ (n !).factorization p := by
  by_cases hpn : p ≤ n
  · rw [Nat.factorization_factorial hp (Nat.lt_succ_self (Nat.log p n))]
    have h1 : 1 ∈ Finset.Ico 1 (Nat.log p n).succ := by
      simp only [Finset.mem_Ico, Nat.succ_eq_add_one]
      refine ⟨le_rfl, ?_⟩
      have : 1 ≤ Nat.log p n := Nat.log_pos hp.one_lt hpn
      omega
    have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1
    simpa using this
  · rw [Nat.div_eq_of_lt (by omega)]; exact Nat.zero_le _

lemma log_factorial_eq (n : ℕ) :
    Real.log (n ! : ℕ) = ∑ p ∈ Nat.primesLE n, ((n !).factorization p : ℝ) * Real.log p := by
  have hsub : (n !).factorization.support ⊆ Nat.primesLE n := by
    intro p hp
    have hp' := Nat.support_factorization (n !) ▸ hp
    rw [Nat.mem_primeFactors] at hp'
    rw [Nat.mem_primesLE]
    exact ⟨((Nat.Prime.dvd_factorial hp'.1).1 hp'.2.1), hp'.1⟩
  have h := Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)
  rw [Finsupp.prod_of_support_subset _ hsub _ (by simp)] at h
  conv_lhs => rw [← h]
  push_cast
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Real.log_pow]
  · intro p hp
    have := ((Nat.mem_primesLE).1 hp).2.pos
    positivity


/-- `Σ_{p ≤ n} log p / p`. -/
noncomputable def A1 (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, Real.log p / p

theorem mertens1 (n : ℕ) (hn : 1 ≤ n) : A1 n ≤ Real.log n + Real.log 4 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac : Real.log (n ! : ℕ) ≤ n * Real.log n := by
    calc Real.log (n ! : ℕ) ≤ Real.log ((n ^ n : ℕ) : ℝ) := by
          apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
          exact_mod_cast Nat.factorial_le_pow n
      _ = n * Real.log n := by push_cast; rw [Real.log_pow]
  have hlow : ∑ p ∈ Nat.primesLE n, ((n : ℝ) / p - 1) * Real.log p ≤ Real.log (n ! : ℕ) := by
    rw [log_factorial_eq]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp := (Nat.mem_primesLE.1 hp).2
    have hpR : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have h1 : ((n / p : ℕ) : ℝ) ≤ ((n !).factorization p : ℝ) := by exact_mod_cast legendre_ge p n hpp
    have h2 : (n : ℝ) < p * (((n / p : ℕ) : ℝ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ n hpp.pos
    have h3 : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
      rw [div_sub_one hpR.ne', div_le_iff₀ hpR]; nlinarith
    exact mul_le_mul_of_nonneg_right (h3.trans h1) hlog
  have htheta : ∑ p ∈ Nat.primesLE n, Real.log p ≤ n * Real.log 4 := by
    have := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (by positivity)
    rw [Chebyshev.theta_eq_sum_primesLE_log] at this; linarith
  have hsum : ∑ p ∈ Nat.primesLE n, ((n : ℝ) / p - 1) * Real.log p
      = n * A1 n - ∑ p ∈ Nat.primesLE n, Real.log p := by
    unfold A1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have : (n : ℝ) * A1 n ≤ n * (Real.log n + Real.log 4) := by linarith
  exact le_of_mul_le_mul_left this hnR


lemma sum_primesLE_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ Nat.primesLE (n + 1), f p
      = ∑ p ∈ Nat.primesLE n, f p + if (n + 1).Prime then f (n + 1) else 0 := by
  unfold Nat.primesLE Nat.primesBelow
  rw [Finset.range_add_one (n := n + 1), Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp)]; ring
  · simp

/-- `Σ_{p ≤ n} 1 / p`. -/
noncomputable def U1 (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, 1 / (p : ℝ)

lemma Nat.primesLE_zero_eq : Nat.primesLE 0 = ∅ := by decide

theorem mertens2_aux (n : ℕ) (hn : 2 ≤ n) :
    U1 n ≤ A1 n / Real.log n + Real.log (Real.log n) - Real.log 4 / Real.log n
      + (Real.log 4 / Real.log 2 - Real.log (Real.log 2)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hP : Nat.primesLE 2 = {2} := by decide
    have h2 : U1 2 = 1 / 2 := by
      unfold U1; rw [hP]; simp
    have h3 : A1 2 = Real.log 2 / 2 := by
      unfold A1; rw [hP]; simp
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [h2, h3]
    push_cast
    field_simp
    linarith
  | succ n hn ih =>
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hL : 0 < Real.log n := Real.log_pos (by linarith)
    have hL' : Real.log n < Real.log ((n + 1 : ℕ) : ℝ) := by
      apply Real.log_lt_log (by linarith); push_cast; linarith
    set L := Real.log (n : ℝ) with hLdef
    set L' := Real.log (((n + 1 : ℕ)) : ℝ) with hL'def
    have hL'0 : 0 < L' := hL.trans hL'
    have hM := mertens1 n (by omega)
    have hkey : (A1 n - Real.log 4) * (1 / L - 1 / L') ≤ Real.log L' - Real.log L := by
      have hd : 0 ≤ 1 / L - 1 / L' := by
        rw [sub_nonneg]; exact one_div_le_one_div_of_le hL hL'.le
      have h1 : (A1 n - Real.log 4) * (1 / L - 1 / L') ≤ L * (1 / L - 1 / L') :=
        mul_le_mul_of_nonneg_right (by linarith) hd
      have h2 : L * (1 / L - 1 / L') = 1 - L / L' := by field_simp
      have h3 : Real.log (L / L') ≤ L / L' - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hL hL'0)
      rw [Real.log_div hL.ne' hL'0.ne'] at h3
      linarith
    have e1 : A1 (n + 1) / L' = A1 n / L' + (if (n + 1).Prime then 1 / ((n + 1 : ℕ) : ℝ) else 0) := by
      unfold A1
      rw [sum_primesLE_succ, add_div]
      congr 1
      split_ifs
      · have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h0 : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 := hL'0.ne'
        field_simp
        rfl
      · simp
    have e2 : U1 (n + 1) = U1 n + (if (n + 1).Prime then 1 / ((n + 1 : ℕ) : ℝ) else 0) := by
      unfold U1; rw [sum_primesLE_succ]
    rw [e2]
    have : A1 (n + 1) / L' + Real.log L' - Real.log 4 / L' = A1 n / L' + (if (n + 1).Prime then 1 / ((n + 1 : ℕ) : ℝ) else 0) + Real.log L' - Real.log 4 / L' := by rw [e1]
    have e3 : (A1 n - Real.log 4) * (1 / L - 1 / L') = A1 n / L - Real.log 4 / L - (A1 n / L' - Real.log 4 / L') := by ring
    show _ ≤ A1 (n + 1) / L' + Real.log L' - Real.log 4 / L' + _
    linarith

/-- Mertens' second theorem, upper bound: `Σ_{p ≤ n} 1/p ≤ log log n + c₀` for `n ≥ 2`. -/
noncomputable def mertensC : ℝ := 1 + (Real.log 4 / Real.log 2 - Real.log (Real.log 2))

theorem mertens2 (n : ℕ) (hn : 2 ≤ n) : U1 n ≤ Real.log (Real.log n) + mertensC := by
  have h := mertens2_aux n hn
  have hM := mertens1 n (by omega)
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have : A1 n / Real.log n - Real.log 4 / Real.log n ≤ 1 := by
    rw [← sub_div, div_le_one hL]; linarith
  unfold mertensC; linarith

end TuriMath.Behrend
