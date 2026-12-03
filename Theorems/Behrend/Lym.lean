import Mathlib

/-!
# A weighted LYM inequality on squarefree numbers

For a primitive (divisibility-antichain) set `A` of squarefree numbers whose prime factors are
`≤ n`, and `T ≥ Σ_{p ≤ n} 1/p`, we have `Σ_{a ∈ A} k! / (a T^k) ≤ 1` with `k = ω(a)`.
(Probabilistic reading: random walk on the divisor lattice, choosing prime `p` with weight `1/(pT)`.)
-/

namespace TuriMath.Behrend

open Finset Nat

/-- The probability that the weighted random chain passes through `a`. -/
noncomputable def gW (T : ℝ) (a : ℕ) : ℝ :=
  ((a.primeFactors.card).factorial : ℝ) * (1 / (a : ℝ)) / T ^ a.primeFactors.card

lemma gW_nonneg {T : ℝ} (hT : 0 < T) (a : ℕ) : 0 ≤ gW T a := by
  unfold gW; positivity

lemma gW_one (T : ℝ) : gW T 1 = 1 := by simp [gW]

lemma card_pf_div {a p : ℕ} (ha : Squarefree a) (hp : p ∈ a.primeFactors) :
    (a / p).primeFactors.card + 1 = a.primeFactors.card := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨m, hm⟩ := Nat.dvd_of_mem_primeFactors hp
  have ha0 : a ≠ 0 := ha.ne_zero
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact ha0 hm
  have hdiv : a / p = m := by rw [hm]; exact Nat.mul_div_cancel_left m hpp.pos
  rw [hdiv]
  have hpm : p ∉ m.primeFactors := by
    intro hpm
    obtain ⟨c, hc⟩ := Nat.dvd_of_mem_primeFactors hpm
    have : p * p ∣ a := ⟨c, by rw [hm, hc]; ring⟩
    exact hpp.one_lt.ne' (Nat.isUnit_iff.1 (ha p this))
  have : a.primeFactors = insert p m.primeFactors := by
    rw [hm, Nat.primeFactors_mul hpp.ne_zero hm0, hpp.primeFactors]; rfl
  rw [this, Finset.card_insert_of_notMem hpm]

lemma g_rec {T : ℝ} (hT : 0 < T) {a : ℕ} (ha : Squarefree a) (hk : a.primeFactors.Nonempty) :
    gW T a = ∑ p ∈ a.primeFactors, gW T (a / p) * (1 / (p * T)) := by
  have ha0 : a ≠ 0 := ha.ne_zero
  set k := a.primeFactors.card with hkdef
  have hkpos : 0 < k := Finset.card_pos.2 hk
  have hterm : ∀ p ∈ a.primeFactors, gW T (a / p) * (1 / (p * T))
      = (((k - 1).factorial : ℕ) : ℝ) / (a * T ^ k) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hc := card_pf_div ha hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha0
    have hTne : T ≠ 0 := hT.ne'
    unfold gW
    rw [Nat.cast_div hdvd hpR]
    have hk1 : (a / p).primeFactors.card = k - 1 := by omega
    have hkk : T ^ k = T ^ (k - 1) * T := by
      rw [← pow_succ]; congr 1; omega
    rw [hk1, hkk]
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  unfold gW
  rw [← hkdef]
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [hj, Nat.add_sub_cancel, Nat.factorial_succ]
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha0
  have hTne : T ≠ 0 := hT.ne'
  push_cast
  field_simp


lemma sqfree_eq_of_dvd {x y : ℕ} (hx : Squarefree x) (hy : Squarefree y) (hxy : x ∣ y)
    (hc : y.primeFactors.card ≤ x.primeFactors.card) : x = y := by
  have hsub : x.primeFactors ⊆ y.primeFactors := Nat.primeFactors_mono hxy hy.ne_zero
  have heq := Finset.eq_of_subset_of_card_le hsub hc
  rw [← Nat.prod_primeFactors_of_squarefree hx, ← Nat.prod_primeFactors_of_squarefree hy, heq]

theorem lym_aux (n : ℕ) (T : ℝ) (hT : 0 < T)
    (hS : ∑ p ∈ Nat.primesLE n, 1 / (p : ℝ) ≤ T) :
    ∀ M : ℕ, ∀ A : Finset ℕ,
      (∀ a ∈ A, Squarefree a ∧ a.primeFactors ⊆ Nat.primesLE n ∧ a.primeFactors.card ≤ M) →
      (∀ a ∈ A, ∀ b ∈ A, a ∣ b → a = b) → ∑ a ∈ A, gW T a ≤ 1 := by
  intro M
  induction M with
  | zero =>
    intro A hA _
    have hsub : A ⊆ {1} := by
      intro a ha
      obtain ⟨hsq, _, hc⟩ := hA a ha
      have : a.primeFactors = ∅ := Finset.card_eq_zero.1 (by omega)
      rcases Nat.primeFactors_eq_empty.1 this with h | h
      · exact absurd h hsq.ne_zero
      · simp [h]
    calc ∑ a ∈ A, gW T a ≤ ∑ a ∈ ({1} : Finset ℕ), gW T a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => gW_nonneg hT a)
      _ = 1 := by simp [gW_one]
  | succ M ih =>
    intro A hA hanti
    set Top := A.filter (fun a => a.primeFactors.card = M + 1) with hTop
    set Rest := A.filter (fun a => ¬ a.primeFactors.card = M + 1) with hRest
    set B := Top.biUnion (fun a => a.primeFactors.image (fun p => a / p)) with hB
    have hBmem : ∀ b ∈ B, ∃ a ∈ A, a.primeFactors.card = M + 1 ∧ ∃ p ∈ a.primeFactors, a / p = b := by
      intro b hb
      simp only [hB, Finset.mem_biUnion, Finset.mem_image, hTop, Finset.mem_filter] at hb
      obtain ⟨a, ⟨haA, hac⟩, p, hp, rfl⟩ := hb
      exact ⟨a, haA, hac, p, hp, rfl⟩
    have hBprops : ∀ b ∈ B, Squarefree b ∧ b.primeFactors ⊆ Nat.primesLE n ∧
        b.primeFactors.card = M ∧ ∃ a ∈ A, b ∣ a ∧ a.primeFactors.card = M + 1 := by
      intro b hb
      obtain ⟨a, haA, hac, p, hp, rfl⟩ := hBmem b hb
      obtain ⟨hsq, hP, _⟩ := hA a haA
      have hdvd : a / p ∣ a := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
      refine ⟨hsq.squarefree_of_dvd hdvd, ?_, ?_, a, haA, hdvd, hac⟩
      · exact (Nat.primeFactors_mono hdvd hsq.ne_zero).trans hP
      · have := card_pf_div hsq hp; omega
    have hRprops : ∀ x ∈ Rest, x ∈ A ∧ Squarefree x ∧ x.primeFactors ⊆ Nat.primesLE n ∧
        x.primeFactors.card ≤ M := by
      intro x hx
      simp only [hRest, Finset.mem_filter] at hx
      obtain ⟨hxA, hxc⟩ := hx
      obtain ⟨h1, h2, h3⟩ := hA x hxA
      exact ⟨hxA, h1, h2, by omega⟩
    have hA' : ∀ a ∈ Rest ∪ B, Squarefree a ∧ a.primeFactors ⊆ Nat.primesLE n ∧
        a.primeFactors.card ≤ M := by
      intro a ha
      rcases Finset.mem_union.1 ha with h | h
      · obtain ⟨_, h1, h2, h3⟩ := hRprops a h; exact ⟨h1, h2, h3⟩
      · obtain ⟨h1, h2, h3, _⟩ := hBprops a h; exact ⟨h1, h2, h3.le⟩
    -- an element of `B` dividing something in `A` with at most M prime factors
    have hBdiv : ∀ b ∈ B, ∀ y ∈ A, b ∣ y → y.primeFactors.card ≤ M → b = y := by
      intro b hb y hy hby hyc
      obtain ⟨h1, h2, h3, a, haA, hba, hac⟩ := hBprops b hb
      exact sqfree_eq_of_dvd h1 (hA y hy).1 hby (by omega)
    have hBup : ∀ b ∈ B, ∀ y ∈ A, y ∣ b → y.primeFactors.card = M + 1 := by
      intro b hb y hy hyb
      obtain ⟨h1, h2, h3, a, haA, hba, hac⟩ := hBprops b hb
      have := hanti y hy a haA (hyb.trans hba)
      rw [this]; exact hac
    have hanti' : ∀ a ∈ Rest ∪ B, ∀ b ∈ Rest ∪ B, a ∣ b → a = b := by
      intro a ha b hb hab
      rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
      · obtain ⟨haA, _⟩ := hRprops a ha
        obtain ⟨hbA, _⟩ := hRprops b hb
        exact hanti a haA b hbA hab
      · obtain ⟨haA, _⟩ := hRprops a ha
        have := hBup b hb a haA hab
        exact absurd this (Finset.mem_filter.1 ha).2
      · obtain ⟨hbA, _, _, hbc⟩ := hRprops b hb
        exact hBdiv a ha b hbA hab hbc
      · obtain ⟨h1, h2, h3, a', haA, hba, hac⟩ := hBprops b hb
        obtain ⟨h1', h2', h3', _⟩ := hBprops a ha
        exact sqfree_eq_of_dvd h1' h1 hab (by omega)
    have hdisj : Disjoint Rest B := by
      rw [Finset.disjoint_left]
      intro x hxR hxB
      obtain ⟨hxA, _⟩ := hRprops x hxR
      have := hBup x hxB x hxA dvd_rfl
      exact (Finset.mem_filter.1 hxR).2 this
    have h1 := ih (Rest ∪ B) hA' hanti'
    rw [Finset.sum_union hdisj] at h1
    have hsplit := Finset.sum_filter_add_sum_filter_not A
      (fun a => a.primeFactors.card = M + 1) (gW T)
    have hkey : ∑ a ∈ Top, gW T a ≤ ∑ b ∈ B, gW T b := by
      have hrec : ∑ a ∈ Top, gW T a
          = ∑ a ∈ Top, ∑ p ∈ a.primeFactors, gW T (a / p) * (1 / ((p : ℝ) * T)) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have haA := Finset.mem_filter.1 ha
        refine g_rec hT (hA a haA.1).1 ?_
        rw [← Finset.card_pos]; omega
      rw [hrec, Finset.sum_sigma']
      let ph : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.1 / x.2, x.2)
      have hinj : ∀ x ∈ Top.sigma (fun a => a.primeFactors),
          ∀ y ∈ Top.sigma (fun a => a.primeFactors), ph x = ph y → x = y := by
        intro x hx y hy hxy
        simp only [ph, Prod.mk.injEq] at hxy
        obtain ⟨h1, h2⟩ := hxy
        rw [Finset.mem_sigma] at hx hy
        have hx1 : x.2 ∣ x.1 := Nat.dvd_of_mem_primeFactors hx.2
        have hy1 : y.2 ∣ y.1 := Nat.dvd_of_mem_primeFactors hy.2
        have : x.1 = y.1 := by
          rw [← Nat.div_mul_cancel hx1, ← Nat.div_mul_cancel hy1, h1, h2]
        exact Sigma.ext this (heq_of_eq h2)
      have himg := Finset.sum_image
        (f := fun y : ℕ × ℕ => gW T y.1 * (1 / ((y.2 : ℝ) * T))) hinj
      calc _ = ∑ y ∈ (Top.sigma (fun a => a.primeFactors)).image ph,
              gW T y.1 * (1 / ((y.2 : ℝ) * T)) := himg.symm
        _ ≤ ∑ y ∈ B ×ˢ Nat.primesLE n, gW T y.1 * (1 / ((y.2 : ℝ) * T)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro y hy
              rw [Finset.mem_image] at hy
              obtain ⟨x, hx, rfl⟩ := hy
              rw [Finset.mem_sigma] at hx
              rw [Finset.mem_product]
              constructor
              · simp only [hB, Finset.mem_biUnion, Finset.mem_image, ph]
                exact ⟨x.1, hx.1, x.2, hx.2, rfl⟩
              · exact (hA x.1 (Finset.mem_filter.1 hx.1).1).2.1 hx.2
            · intro y _ _; have := gW_nonneg hT y.1; positivity
        _ = ∑ b ∈ B, gW T b * ∑ p ∈ Nat.primesLE n, 1 / ((p : ℝ) * T) := by
            rw [Finset.sum_product]; simp_rw [Finset.mul_sum]
        _ ≤ ∑ b ∈ B, gW T b := by
            have hsum : ∑ p ∈ Nat.primesLE n, 1 / ((p : ℝ) * T) ≤ 1 := by
              have : ∑ p ∈ Nat.primesLE n, 1 / ((p : ℝ) * T)
                  = (∑ p ∈ Nat.primesLE n, 1 / (p : ℝ)) / T := by
                rw [Finset.sum_div]; refine Finset.sum_congr rfl fun p _ => ?_
                field_simp
              rw [this, div_le_one hT]; exact hS
            calc ∑ b ∈ B, gW T b * ∑ p ∈ Nat.primesLE n, 1 / ((p : ℝ) * T)
                ≤ ∑ b ∈ B, gW T b * 1 :=
                  Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left hsum (gW_nonneg hT b)
              _ = _ := by simp
    linarith
end TuriMath.Behrend
