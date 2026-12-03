import Mathlib

/-!
# Poisson-type bound: `T^k / k! ≤ 2 e^T / √T`

Auxiliary analytic lemma for Behrend's theorem (Stirling's formula, from Mathlib).
-/

namespace TuriMath.Behrend

open Real

/-- Exponent estimate: `k + k log(T/k) ≤ T - (√T - √k)²`. -/
lemma exponent_le (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    b ^ 2 + b ^ 2 * Real.log (a ^ 2 / b ^ 2) ≤ a ^ 2 - (a - b) ^ 2 := by
  have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (a ^ 2 / b ^ 2) = 2 * Real.log (a / b) := by
    rw [← div_pow, Real.log_pow]; push_cast; ring
  rw [h2]
  have h3 : b ^ 2 * (a / b - 1) = a * b - b ^ 2 := by field_simp
  nlinarith [h3, mul_le_mul_of_nonneg_left h1 (sq_nonneg b)]

lemma sqrt_le_exp (x : ℝ) (hx : 0 ≤ x) : 2 * √x ≤ Real.exp x := by
  have h := Real.add_one_le_exp x
  nlinarith [Real.sq_sqrt hx, sq_nonneg (√x - 1), Real.sqrt_nonneg x]

/-- `T^k/k! ≤ 2 e^T/√T` for all `T ≥ 1` (indeed for `T > 0`) and all `k`. -/
theorem pow_div_factorial_le (T : ℝ) (hT : 0 < T) (k : ℕ) :
    T ^ k / (k.factorial : ℝ) ≤ 2 * Real.exp T / √T := by
  have hsT : 0 < √T := Real.sqrt_pos.2 hT
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [le_div_iff₀ hsT]
    have := sqrt_le_exp T hT.le
    have h1 : (1:ℝ) ≤ Real.exp T := Real.one_le_exp hT.le
    nlinarith [Real.sqrt_nonneg T]
  · have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hst := Stirling.le_factorial_stirling k
    set a := √T with ha
    set b := √(k : ℝ) with hb
    have hbpos : 0 < b := Real.sqrt_pos.2 hkR
    have hTa : T = a ^ 2 := (Real.sq_sqrt hT.le).symm
    have hkb : (k : ℝ) = b ^ 2 := (Real.sq_sqrt hkR.le).symm
    have hfpos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hS : 0 < √(2 * π * k) * ((k : ℝ) / Real.exp 1) ^ k := by positivity
    have hexp : T ^ k / (((k : ℝ) / Real.exp 1) ^ k) =
        Real.exp ((k : ℝ) * (1 + Real.log (T / k))) := by
      rw [← div_pow, Real.exp_nat_mul, Real.exp_add, Real.exp_log (by positivity)]
      congr 1
      field_simp
    have hE : (k : ℝ) * (1 + Real.log (T / k)) ≤ T - (a - b) ^ 2 := by
      have := exponent_le a b (Real.sqrt_pos.2 hT) hbpos
      rw [← hTa, ← hkb] at this
      linarith
    have h1 : T ^ k / (k.factorial : ℝ) ≤
        (T ^ k / (((k : ℝ) / Real.exp 1) ^ k)) / √(2 * π * k) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (by positivity) (by rw [mul_comm]; exact hS)
        (by rw [mul_comm]; exact hst)
    rw [hexp] at h1
    have h2 : Real.exp ((k : ℝ) * (1 + Real.log (T / k))) ≤ Real.exp T * Real.exp (-(a - b) ^ 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
    have hsq : 1 ≤ √(2 * π * k) := by
      rw [Real.one_le_sqrt]
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [Real.pi_gt_three]
    have hpos : 0 < √(2 * π * k) := by linarith
    have h3 : T ^ k / (k.factorial : ℝ) ≤ Real.exp T * Real.exp (-(a - b) ^ 2) / √(2 * π * k) :=
      h1.trans (div_le_div_of_nonneg_right h2 hpos.le)
    refine h3.trans ?_
    have heT : 0 < Real.exp T := Real.exp_pos T
    by_cases hc : T ≤ 2 * k
    · -- √(2πk) ≥ √T
      have : a ≤ √(2 * π * k) := by
        apply Real.sqrt_le_sqrt
        have : (0:ℝ) < k := hkR
        nlinarith [Real.pi_gt_three]
      have he : Real.exp (-(a - b) ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (a - b)]
      calc Real.exp T * Real.exp (-(a - b) ^ 2) / √(2 * π * k)
          ≤ Real.exp T * 1 / a := by
            apply div_le_div₀ (by positivity) (by nlinarith) hsT this
        _ ≤ 2 * Real.exp T / a := by
            rw [mul_one]; apply div_le_div_of_nonneg_right _ hsT.le; linarith
    · rw [not_le] at hc
      have hk2 : b ≤ 3 / 4 * a := by
        rw [hb, ha]
        have : (k : ℝ) ≤ (3 / 4 * √T) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hT.le]; nlinarith
        calc √(k:ℝ) ≤ √((3 / 4 * √T) ^ 2) := Real.sqrt_le_sqrt this
          _ = 3 / 4 * √T := Real.sqrt_sq (by positivity)
      have hd : T / 16 ≤ (a - b) ^ 2 := by
        rw [hTa]; nlinarith
      have he : Real.exp (-(a - b) ^ 2) ≤ Real.exp (-(T / 16)) :=
        Real.exp_le_exp.2 (by linarith)
      have hsq16 : a ≤ 2 * Real.exp (T / 16) := by
        have := sqrt_le_exp (T / 16) (by positivity)
        have h16 : a = 4 * √(T / 16) := by
          rw [ha, show T = 4 ^ 2 * (T / 16) by ring, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]
          ring_nf
        rw [h16]; linarith
      have hen : Real.exp (-(T / 16)) ≤ 2 / a := by
        rw [Real.exp_neg, le_div_iff₀ hsT]
        have hp := Real.exp_pos (T / 16)
        calc (Real.exp (T / 16))⁻¹ * a ≤ (Real.exp (T / 16))⁻¹ * (2 * Real.exp (T / 16)) :=
              mul_le_mul_of_nonneg_left hsq16 (by positivity)
          _ = 2 := by field_simp
      calc Real.exp T * Real.exp (-(a - b) ^ 2) / √(2 * π * k)
          ≤ Real.exp T * Real.exp (-(T / 16)) := by
            rw [div_le_iff₀ hpos]
            have := mul_le_mul_of_nonneg_left he heT.le
            have h0 : 0 ≤ Real.exp T * Real.exp (-(T / 16)) := by positivity
            nlinarith
        _ ≤ Real.exp T * (2 / a) := mul_le_mul_of_nonneg_left hen heT.le
        _ = 2 * Real.exp T / a := by ring
