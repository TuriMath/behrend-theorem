import Theorems.Behrend.A
import Theorems.Behrend.Poisson
import Theorems.Behrend.Mertens
import Theorems.Behrend.Lym

/-!
# Behrend's theorem: proof

Strategy (Erdős-style LYM argument):
1. (`Lym.lean`) for a primitive set of squarefree numbers `≤ n` and any `T ≥ Σ_{p ≤ n} 1/p`,
   `Σ k!/(a T^k) ≤ 1` (`k = ω(a)`), a weighted LYM inequality on the divisor lattice.
2. (`Poisson.lean`) `T^k/k! ≤ 2 e^T/√T`, by Stirling; hence `Σ_{a ∈ B} 1/a ≤ 2 e^T/√T`.
3. (`Mertens.lean`) `Σ_{p ≤ n} 1/p ≤ log log n + c`, so with `T = log log n + c`,
   `e^T = e^c log n`.
4. Write `a = b² c` with `c` squarefree, and use `Σ 1/b² ≤ 2`.
-/

namespace TuriMath.Behrend

open Finset

theorem sqfree_bound (n : ℕ) (T : ℝ) (hT : 0 < T)
    (hS : ∑ p ∈ Nat.primesLE n, 1 / (p : ℝ) ≤ T)
    (B : Finset ℕ) (hsq : ∀ c ∈ B, Squarefree c) (hle : ∀ c ∈ B, c ≤ n)
    (hanti : ∀ a ∈ B, ∀ b ∈ B, a ∣ b → a = b) :
    ∑ c ∈ B, 1 / (c : ℝ) ≤ 2 * Real.exp T / √T := by
  have hsub : ∀ c ∈ B, c.primeFactors ⊆ Nat.primesLE n := by
    intro c hc p hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.le_of_mem_primeFactors hp).trans (hle c hc), Nat.prime_of_mem_primeFactors hp⟩
  have hlym := lym_aux n T hT hS (B.sup fun a => a.primeFactors.card) B
    (fun a ha => ⟨hsq a ha, hsub a ha, Finset.le_sup (f := fun a => a.primeFactors.card) ha⟩) hanti
  have hK : 0 ≤ 2 * Real.exp T / √T := by positivity
  calc ∑ c ∈ B, 1 / (c : ℝ)
      = ∑ c ∈ B, gW T c * (T ^ c.primeFactors.card / (c.primeFactors.card.factorial : ℝ)) := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast (hsq c hc).ne_zero
        have hTk : T ^ c.primeFactors.card ≠ 0 := by positivity
        have hf : (c.primeFactors.card.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        unfold gW
        field_simp
    _ ≤ ∑ c ∈ B, gW T c * (2 * Real.exp T / √T) :=
        Finset.sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (pow_div_factorial_le T hT _) (gW_nonneg hT c)
    _ = (∑ c ∈ B, gW T c) * (2 * Real.exp T / √T) := by rw [Finset.sum_mul]
    _ ≤ 1 * (2 * Real.exp T / √T) := mul_le_mul_of_nonneg_right hlym hK
    _ = _ := one_mul _


theorem primitive_bound (n : ℕ) (T : ℝ) (hT : 0 < T)
    (hS : ∑ p ∈ Nat.primesLE n, 1 / (p : ℝ) ≤ T) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 n) (hanti : ∀ a ∈ A, ∀ b ∈ A, a ∣ b → a = b) :
    ∑ a ∈ A, 1 / (a : ℝ) ≤ 4 * Real.exp T / √T := by
  set K := 2 * Real.exp T / √T with hKdef
  have hK : 0 ≤ K := by positivity
  let P : ℕ → ℕ → Prop := fun b a => b ^ 2 ∣ a ∧ Squarefree (a / b ^ 2)
  let Sb : ℕ → Finset ℕ := fun b => A.filter (P b)
  -- (i) every `a ∈ A` is counted for some `b`
  have hcover : ∑ a ∈ A, 1 / (a : ℝ) ≤ ∑ b ∈ Finset.Icc 1 n, ∑ a ∈ Sb b, 1 / (a : ℝ) := by
    have e : ∑ b ∈ Finset.Icc 1 n, ∑ a ∈ Sb b, 1 / (a : ℝ)
        = ∑ a ∈ A, ∑ b ∈ Finset.Icc 1 n, if P b a then 1 / (a : ℝ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_filter]
    rw [e]
    refine Finset.sum_le_sum fun a ha => ?_
    have haI := Finset.mem_Icc.1 (hA ha)
    obtain ⟨c, b, hc, hb, hbc, hsq⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < a by omega)
    have hbn : b ≤ n := by
      have : b ≤ b ^ 2 := by nlinarith [hb]
      have : b ^ 2 ≤ a := by rw [← hbc]; exact Nat.le_mul_of_pos_right _ hc
      omega
    have hPb : P b a := by
      refine ⟨⟨c, by rw [← hbc]⟩, ?_⟩
      have : a / b ^ 2 = c := by rw [← hbc, Nat.mul_div_cancel_left c (by positivity)]
      rw [this]; exact hsq
    have := Finset.single_le_sum (f := fun b => if P b a then 1 / (a : ℝ) else 0)
      (fun b _ => by split_ifs <;> positivity) (Finset.mem_Icc.2 ⟨hb, hbn⟩)
    simpa [hPb] using this
  -- (ii) the fibre sums
  have hfib : ∀ b ∈ Finset.Icc 1 n, ∑ a ∈ Sb b, 1 / (a : ℝ) ≤ 1 / (b : ℝ) ^ 2 * K := by
    intro b hb
    have hb1 : 1 ≤ b := (Finset.mem_Icc.1 hb).1
    have hb2 : 0 < b ^ 2 := by positivity
    have hb2R : (0 : ℝ) < (b : ℝ) ^ 2 := by positivity
    set Ab := (Sb b).image (· / b ^ 2) with hAb
    have hinj : ∀ x ∈ Sb b, ∀ y ∈ Sb b, x / b ^ 2 = y / b ^ 2 → x = y := by
      intro x hx y hy hxy
      have hx' := (Finset.mem_filter.1 hx).2.1
      have hy' := (Finset.mem_filter.1 hy).2.1
      rw [← Nat.mul_div_cancel' hx', ← Nat.mul_div_cancel' hy', hxy]
    have hAbS := sqfree_bound n T hT hS Ab ?_ ?_ ?_
    · have e : ∑ a ∈ Sb b, 1 / (a : ℝ) = 1 / (b : ℝ) ^ 2 * ∑ c ∈ Ab, 1 / (c : ℝ) := by
        rw [hAb, Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hd := (Finset.mem_filter.1 ha).2.1
        have hcast : ((a / b ^ 2 : ℕ) : ℝ) = (a : ℝ) / (b : ℝ) ^ 2 := by
          rw [Nat.cast_div hd (by positivity)]; push_cast; rfl
        rw [hcast]
        have : (a : ℝ) ≠ 0 := by
          have := (Finset.mem_Icc.1 (hA (Finset.mem_filter.1 ha).1)).1
          exact_mod_cast (by omega : a ≠ 0)
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left hAbS (by positivity)
    · intro c hc
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
      exact (Finset.mem_filter.1 ha).2.2
    · intro c hc
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
      have := (Finset.mem_Icc.1 (hA (Finset.mem_filter.1 ha).1)).2
      exact (Nat.div_le_self _ _).trans this
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hy
      have hd := (Finset.mem_filter.1 ha).2.1
      have hd' := (Finset.mem_filter.1 ha').2.1
      have : a ∣ a' := by
        rw [← Nat.mul_div_cancel' hd, ← Nat.mul_div_cancel' hd']
        exact mul_dvd_mul_left _ hxy
      rw [hanti a (Finset.mem_filter.1 ha).1 a' (Finset.mem_filter.1 ha').1 this]
  -- (iii) sum over b
  have hb2 : ∑ b ∈ Finset.Icc 1 n, 1 / (b : ℝ) ^ 2 ≤ 2 := by
    have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (n + 1)
    have hI : Finset.Icc 1 n = Finset.Ioo 0 (n + 1) := by ext x; simp; omega
    rw [hI]
    simp only [one_div]
    simpa using h
  calc ∑ a ∈ A, 1 / (a : ℝ) ≤ ∑ b ∈ Finset.Icc 1 n, ∑ a ∈ Sb b, 1 / (a : ℝ) := hcover
    _ ≤ ∑ b ∈ Finset.Icc 1 n, 1 / (b : ℝ) ^ 2 * K := Finset.sum_le_sum hfib
    _ = (∑ b ∈ Finset.Icc 1 n, 1 / (b : ℝ) ^ 2) * K := by rw [Finset.sum_mul]
    _ ≤ 2 * K := mul_le_mul_of_nonneg_right hb2 hK
    _ = 4 * Real.exp T / √T := by rw [hKdef]; ring


lemma mertensC_pos : 0 < mertensC := by
  unfold mertensC
  have h1 : Real.log (Real.log 2) ≤ 0 :=
    Real.log_nonpos (Real.log_pos (by norm_num)).le
      (by have := Real.log_two_lt_d9; linarith)
  have h2 : 0 ≤ Real.log 4 / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos (by norm_num)).le
  linarith

/-- **Behrend's theorem** (statement A): there are `C` and `N` such that every primitive
`A ⊆ {1, …, n}` with `n ≥ N` has `Σ_{a ∈ A} 1/a / log n ≤ C / √(log log n)`. -/
theorem main : A.Statement := by
  refine ⟨4 * Real.exp mertensC, 16, fun n hn S hS hanti => ?_⟩
  have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog1 : 1 < Real.log n := by
    have he : Real.exp 1 < 16 := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 16 := Real.log_lt_log (Real.exp_pos 1) he
      _ ≤ Real.log n := Real.log_le_log (by norm_num) hn16
  have hlogpos : 0 < Real.log n := by linarith
  have hll : 0 < Real.log (Real.log n) := Real.log_pos hlog1
  have hc := mertensC_pos
  set T := Real.log (Real.log n) + mertensC with hTdef
  have hTpos : 0 < T := by rw [hTdef]; linarith
  have hS' : ∑ p ∈ Nat.primesLE n, 1 / (p : ℝ) ≤ T := mertens2 n (by omega)
  have hanti' : ∀ a ∈ S, ∀ b ∈ S, a ∣ b → a = b := by
    intro a ha b hb hab
    by_contra hne
    exact hanti (by simpa using ha) (by simpa using hb) hne hab
  have hB := primitive_bound n T hTpos hS' S hS hanti'
  have hexp : Real.exp T = Real.log n * Real.exp mertensC := by
    rw [hTdef, Real.exp_add, Real.exp_log hlogpos]
  have hsq : √(Real.log (Real.log n)) ≤ √T := Real.sqrt_le_sqrt (by rw [hTdef]; linarith)
  have hsqpos : 0 < √(Real.log (Real.log n)) := Real.sqrt_pos.2 hll
  rw [div_le_iff₀ hlogpos]
  calc ∑ a ∈ S, 1 / (a : ℝ) ≤ 4 * Real.exp T / √T := hB
    _ ≤ 4 * Real.exp T / √(Real.log (Real.log n)) :=
        div_le_div_of_nonneg_left (by positivity) hsqpos hsq
    _ = 4 * Real.exp mertensC / √(Real.log (Real.log n)) * Real.log n := by rw [hexp]; ring

end TuriMath.Behrend
