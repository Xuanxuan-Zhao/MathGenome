import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Distance
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Conductor
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Fixed
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubePhase
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Padic
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.PSeries

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Conductor
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Fixed
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.MainProd
open scoped BigOperators ENNReal
open MeasureTheory Set

namespace LocalUniformity.Distance

noncomputable section

open private character_product twist_norm from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Padic

private def primeValue {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (f : ArithmeticSequence) (τ : ℝ) (p : ℕ) : ℂ :=
  f p * conjugate (characterSequence ξ p) * archimedeanTwist (-τ) p

private theorem primeValue_norm {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    {f : ArithmeticSequence} (hf : OneBounded f) (τ : ℝ) {p : ℕ} (hp : p.Prime) :
    ‖primeValue ξ f τ p‖ ≤ 1 := by
  unfold primeValue
  rw [norm_mul, norm_mul, twist_norm, mul_one]
  simpa [conjugate, characterSequence] using
    mul_le_mul (hf p hp.pos) (ξ.norm_le_one (p : ZMod q)) (norm_nonneg _) zero_le_one

private theorem localValue_one {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (f : ArithmeticSequence) (τ : ℝ) {p : ℕ} (hp : p.Prime) (hn : ¬ p ∣ q) :
    PadicSpec.localCoefficient ξ f τ p 1 = primeValue ξ f τ p := by
  have hmem : p ∉ q.primeFactors := fun h => hn (Nat.dvd_of_mem_primeFactors h)
  have hc : p.Coprime q := hp.coprime_iff_not_dvd.mpr hn
  rw [primeValue, character_product ξ p hc, PadicSpec.localCoefficient,
    Finset.erase_eq_of_notMem hmem]
  simp only [pow_one, conjugate, star_prod]
  ring

private theorem fullDistance_split {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (f : ArithmeticSequence) (τ X R : ℝ) (hRX : R ≤ X)
    (hqR : ∀ p ∈ q.primeFactors, (p : ℝ) ≤ R) :
    pretentiousDistanceSq f (characterTwist ξ τ) X =
      (∑ p ∈ (primesUpTo R).filter (fun p => ¬ p ∣ q),
        (1 - (primeValue ξ f τ p).re) / (p : ℝ)) +
      (∑ p ∈ q.primeFactors, (p : ℝ)⁻¹) + roughDistanceSq X R f ξ τ := by
  classical
  have htwist (n : ℕ) :
      f n * conjugate (characterTwist ξ τ n) = primeValue ξ f τ n := by
    have h (n : ℕ) : conjugate (archimedeanTwist τ n) = archimedeanTwist (-τ) n := by
      simp only [archimedeanTwist, conjugate, RCLike.star_def, ← Complex.exp_conj,
        map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
      congr 1
      ring
    simp only [characterTwist, primeValue, conjugate, star_mul', ← mul_assoc]
    rw [show star (archimedeanTwist τ n) = archimedeanTwist (-τ) n from h n]
  have hset : (primesUpTo X).filter (fun p : ℕ => ¬ R < (p : ℝ)) = primesUpTo R := by
    ext p
    simp only [Finset.mem_filter, mem_primesUpTo X p, mem_primesUpTo R p, not_lt]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hRX⟩, h.2⟩⟩
  have hdiv : (primesUpTo R).filter (fun p => p ∣ q) = q.primeFactors := by
    ext p
    simp only [Finset.mem_filter, mem_primesUpTo R p, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1.1, h.2, NeZero.ne q⟩,
      fun h => ⟨⟨h.1, hqR p (Nat.mem_primeFactors.mpr h)⟩, h.2.1⟩⟩
  unfold pretentiousDistanceSq roughDistanceSq
  simp only [htwist, primeValue]
  let d (p : ℕ) := (1 - (primeValue ξ f τ p).re) / (p : ℝ)
  change (∑ p ∈ primesUpTo X, d p) =
    (∑ p ∈ (primesUpTo R).filter (fun p => ¬ p ∣ q), d p) +
      (∑ p ∈ q.primeFactors, (p : ℝ)⁻¹) +
        (∑ p ∈ (primesUpTo X).filter (fun p : ℕ => R < (p : ℝ)), d p)
  conv_lhs =>
    rw [← Finset.sum_filter_add_sum_filter_not (primesUpTo X) (fun p : ℕ => R < (p : ℝ)) d,
      hset, ← Finset.sum_filter_add_sum_filter_not (primesUpTo R) (fun p => p ∣ q) d, hdiv]
  have hz : (∑ p ∈ q.primeFactors, d p) = ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ := by
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpz := characterSequence_eq_zero ξ p
      ((ZMod.isUnit_iff_coprime p q).not.mpr (hpp.coprime_iff_not_dvd.not.mpr (not_not.mpr hd)))
    simp [d, primeValue, hpz, conjugate, one_div]
  rw [hz]
  abel

private theorem square_sum_bound (s : Finset ℕ) :
    (∑ p ∈ s, ((p : ℝ) ^ 2)⁻¹) ≤ ∑' p : ℕ, ((p : ℝ) ^ 2)⁻¹ :=
  Summable.sum_le_tsum _ (fun _ _ => by positivity)
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ)))

private theorem cubeAverage_eq {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    finiteAverage s g = (∑ c ∈ s, g c) / (s.card : ℝ) := by
  simp [finiteAverage, Finset.expect, NNRat.smul_def, div_eq_mul_inv, mul_comm]

private theorem collision_average (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (s : Finset ℕ), 0 < N →
      (∀ p ∈ s, p.Prime) →
      finiteAverage (CubeDataSpec.cubes j N) (fun c =>
        if c ∉ CubeDataSpec.integerCollisions j N then
          ∑ p ∈ s, if c ∈ CubeDataSpec.residueCollisions j N p then (p : ℝ)⁻¹ else 0
        else 0) ≤ C := by
  classical
  obtain ⟨C, hC, hcol⟩ := CubeData.residue_collision_bound j
  let S := ∑' p : ℕ, ((p : ℝ) ^ 2)⁻¹
  have hS : 0 ≤ S := tsum_nonneg fun _ => by positivity
  refine ⟨2 * C * S + 1, by positivity, fun N s hN hs => ?_⟩
  let cubes := CubeDataSpec.cubes j N
  -- With distinct integer vertices, a colliding prime divides a nonzero difference of size at most N.
  let t := s.filter (fun p => p ≤ N)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ finiteAverage cubes (fun c =>
      ∑ p ∈ t, if c ∈ CubeDataSpec.residueCollisions j N p then (p : ℝ)⁻¹ else 0) := by
        rw [cubeAverage_eq, cubeAverage_eq]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply Finset.sum_le_sum
        intro c _
        by_cases hc : c ∉ CubeDataSpec.integerCollisions j N
        · rw [ite_eq_left hc, ← Finset.sum_filter, ← Finset.sum_filter]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨hp, hcp⟩ := Finset.mem_filter.mp hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨hp, CubeData.collision_prime_le hcp hc⟩, hcp⟩
          · intros
            positivity
        · rw [ite_eq_right hc]
          exact Finset.sum_nonneg fun p _ => by split <;> positivity
    _ = ∑ p ∈ t, (p : ℝ)⁻¹ *
        (((CubeDataSpec.residueCollisions j N p).card : ℝ) / (cubes.card : ℝ)) := by
          rw [cubeAverage_eq, Finset.sum_comm, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro p _
          rw [← Finset.sum_filter]
          have he : cubes.filter (fun c => c ∈ CubeDataSpec.residueCollisions j N p) =
              CubeDataSpec.residueCollisions j N p := by
            ext c
            exact ⟨fun h => (Finset.mem_filter.mp h).2,
              fun h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, h⟩⟩
          rw [he, Finset.sum_const, nsmul_eq_mul]
          ring
    _ ≤ ∑ p ∈ t, (2 * C) * ((p : ℝ) ^ 2)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hp, hpN⟩ := Finset.mem_filter.mp hp
      have hprime := hs p hp
      have hp' : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      have hPN : (p : ℝ) ≤ N := by exact_mod_cast hpN
      have hInv := inv_anti₀ hp' hPN
      calc
        _ ≤ (p : ℝ)⁻¹ * (C * ((p : ℝ)⁻¹ + (N : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left (hcol N p hN hprime) (by positivity)
        _ ≤ (p : ℝ)⁻¹ * (C * ((p : ℝ)⁻¹ + (p : ℝ)⁻¹)) := by gcongr
        _ = _ := by rw [pow_two, mul_inv_rev]; ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith [mul_le_mul_of_nonneg_left (square_sum_bound t) (show 0 ≤ 2 * C by positivity)]

private theorem conjugateAt_norm {j : ℕ} (w : CubeVertex j) (z : ℂ) :
    ‖CubeSpec.conjugateAt w z‖ = ‖z‖ := by
  by_cases hw : Even w.card <;> simp [CubeSpec.conjugateAt, hw, conjugate]

private theorem conjugateAt_sum {j : ℕ} (hj : 0 < j) (z : ℂ) :
    (∑ w : CubeVertex j, (CubeSpec.conjugateAt w z - 1)) =
      ((2 : ℝ) ^ j * (z.re - 1) : ℝ) := by
  classical
  let i : Fin j := ⟨0, hj⟩
  let flip (w : CubeVertex j) : CubeVertex j := if i ∈ w then w.erase i else insert i w
  have flip_flip (w : CubeVertex j) : flip (flip w) = w := by
    by_cases h : i ∈ w
    · simp [flip, h]
    · simp [flip, h]
  let e : CubeVertex j ≃ CubeVertex j := ⟨flip, flip, flip_flip, flip_flip⟩
  have hparity (w : CubeVertex j) : Even (flip w).card ↔ ¬ Even w.card := by
    by_cases h : i ∈ w
    · have hc := Finset.card_erase_add_one h
      simp only [flip, ite_eq_left h]
      rw [← hc, Nat.even_add_one, not_not]
    · simp [flip, h, Finset.card_insert_of_notMem, Nat.even_add_one]
  have hpair (w : CubeVertex j) :
      (CubeSpec.conjugateAt w z - 1) + (CubeSpec.conjugateAt (e w) z - 1) =
        (2 : ℂ) * ((z.re : ℂ) - 1) := by
    have he : Even (e w).card ↔ ¬ Even w.card := hparity w
    by_cases hw : Even w.card
    · simp only [CubeSpec.conjugateAt, ite_eq_left hw, ite_eq_right (not_congr he |>.mpr (not_not.mpr hw))]
      apply Complex.ext <;> simp [conjugate, two_mul]
    · simp only [CubeSpec.conjugateAt, ite_eq_right hw, ite_eq_left (he.mpr hw)]
      apply Complex.ext <;> simp [conjugate, two_mul]
  have h : (∑ w : CubeVertex j, ((CubeSpec.conjugateAt w z - 1) +
        (CubeSpec.conjugateAt (e w) z - 1))) =
      ∑ _w : CubeVertex j, (2 : ℂ) * ((z.re : ℂ) - 1) :=
    Finset.sum_congr rfl fun w _ => hpair w
  rw [Finset.sum_add_distrib,
    e.sum_comp (fun w : CubeVertex j => CubeSpec.conjugateAt w z - 1)] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  push_cast
  linear_combination h / 2

private theorem shifted_cylinder {p : ℕ} [Fact p.Prime] (a : ℤ) (d : ℕ) :
    MeasurableSet {x : ℤ_[p] | Compatible.residue p d (x + (a : ℤ_[p])) = 0} ∧
    Compatible.haar p {x : ℤ_[p] | Compatible.residue p d (x + (a : ℤ_[p])) = 0} =
      ((p : ℝ≥0∞) ^ d)⁻¹ := by
  have he : {x : ℤ_[p] | Compatible.residue p d (x + (a : ℤ_[p])) = 0} =
      Compatible.residue p d ⁻¹' {- (a : ZMod (p ^ d))} := by
    ext x
    simp [eq_neg_iff_add_eq_zero]
  rw [he]
  exact ⟨(Compatible.Results.residue_continuous p d).measurable
    (measurableSet_singleton _), Compatible.Results.cylinderMass p d _⟩

private theorem valuation_of_residues {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {a : ℕ}
    (h₁ : Compatible.residue p a x = 0) (h₂ : Compatible.residue p (a + 1) x ≠ 0) :
    x ≠ 0 ∧ x.valuation = a := by
  have hx : x ≠ 0 := by rintro rfl; exact h₂ (map_zero _)
  have hval : Compatible.valuation p x = (x.valuation : ℤ) := by
    have hx' : (x : ℚ_[p]) ≠ 0 := by simpa using hx
    rw [Compatible.valuation, Padic.addValuation.apply hx', PadicInt.valuation_coe]
  have hlo := (Compatible.Results.valuationResidue p x a).mpr h₁
  have hhi := mt (Compatible.Results.valuationResidue p x (a + 1)).mp h₂
  rw [hval] at hlo hhi
  norm_cast at hlo hhi
  exact ⟨hx, by omega⟩

private theorem local_first_order {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (hξ : ξ.IsPrimitive) {f : ArithmeticSequence} (hf : OneBounded f)
    (hm : CoprimeMultiplicative f) (hne : ∃ n : ℕ, 0 < n ∧ f n ≠ 0)
    (τ : ℝ) (p : ℕ) [Fact p.Prime] (hn : ¬ p ∣ q)
    (atZero : ℂ) (hzero : ‖atZero‖ ≤ 1) {j N : ℕ} (hj : 0 < j)
    (c : CubeDataSpec.CubeTuple j) (hc : c ∈ CubeDataSpec.cubes j N)
    (hd : c ∉ CubeDataSpec.residueCollisions j N p) :
    ‖PadicSpec.localCubeIntegral p (PadicSpec.localFactor ξ f τ p atZero) c -
        ((1 - (2 : ℝ) ^ j * (1 - (primeValue ξ f τ p).re) / (p : ℝ) : ℝ) : ℂ)‖ ≤
      2 * (2 : ℝ) ^ j * ((p : ℝ) ^ 2)⁻¹ := by
  classical
  let μ := Compatible.haar p
  let : IsProbabilityMeasure μ := Compatible.Results.haarProbability p
  let b := PadicSpec.localFactor ξ f τ p atZero
  let a (w : CubeVertex j) := CubeSpec.position c.1 c.2 w
  let L (d : ℕ) (w : CubeVertex j) : Set ℤ_[p] :=
    {x | Compatible.residue p d (x + (a w : ℤ_[p])) = 0}
  let B : Set ℤ_[p] := ⋃ w, L 2 w
  let z := primeValue ξ f τ p
  let u (w : CubeVertex j) := CubeSpec.conjugateAt w z - 1
  let F := PadicSpec.localCubeIntegrand p b c
  -- Use the valuation-one value on each first-level cylinder.
  -- The union of second-level cylinders contains every possible discrepancy.
  let G (x : ℤ_[p]) := 1 + ∑ w : CubeVertex j, (L 1 w).indicator (fun _ => u w) x
  have hP : p.Prime := Fact.out
  have hL (d : ℕ) (w : CubeVertex j) : MeasurableSet (L d w) ∧
      μ (L d w) = ((p : ℝ≥0∞) ^ d)⁻¹ := shifted_cylinder (a w) d
  have hB : MeasurableSet B := MeasurableSet.iUnion fun w => (hL 2 w).1
  have hunique (x : ℤ_[p]) {w v : CubeVertex j} (hw : x ∈ L 1 w) (hv : x ∈ L 1 v) :
      w = v := by
    by_contra h
    apply hd
    apply Finset.mem_filter.mpr
    refine ⟨hc, w, v, h, ?_⟩
    change Compatible.residue p 1 (_ + _) = 0 at hw hv
    simp only [map_add, map_intCast] at hw hv
    have he : (a w : ZMod (p ^ 1)) = (a v : ZMod (p ^ 1)) :=
      add_left_cancel (hw.trans hv.symm)
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr
    simpa only [pow_one] using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (p ^ 1)).mp he
  have hb (x : ℤ_[p]) (hx : x ≠ 0) :
      b x = PadicSpec.localCoefficient ξ f τ p x.valuation := by
    have hfac : q.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hn
    simp [b, PadicSpec.localFactor, hx, (Padic.local_character ξ hξ p).2 hfac]
  have hb0 (x : ℤ_[p]) (h : Compatible.residue p 1 x ≠ 0) : b x = 1 := by
    have hz : Compatible.residue p 0 x = 0 := by
      let : Subsingleton (ZMod (p ^ 0)) := by
        rw [pow_zero]
        infer_instance
      exact Subsingleton.elim _ _
    obtain ⟨hx, hv⟩ := valuation_of_residues hz h
    rw [hb x hx, hv, Padic.local_coefficient_zero ξ f hm hne]
  have hb1 (x : ℤ_[p]) (h₁ : Compatible.residue p 1 x = 0)
      (h₂ : Compatible.residue p 2 x ≠ 0) : b x = z := by
    obtain ⟨hx, hv⟩ := valuation_of_residues h₁ h₂
    rw [hb x hx, hv, localValue_one ξ f τ hP hn]
  have hbnd : ∀ x, ‖b x‖ ≤ 1 := Padic.local_factor_bound ξ f hf τ p atZero hzero
  have hFint : Integrable F μ :=
    (Padic.local_cube p b (Padic.local_factor_measurable ξ f τ p atZero) hbnd c).1
  have hFn (x : ℤ_[p]) : ‖F x‖ ≤ 1 := by
    rw [show F x = ∏ w : CubeVertex j, CubeSpec.conjugateAt w (b (x + (a w : ℤ_[p]))) by rfl,
      norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun w _ =>
      (conjugateAt_norm w _).trans_le (hbnd _)
  have hterm (w : CubeVertex j) : Integrable ((L 1 w).indicator fun _ => u w) μ :=
    (integrable_const _).indicator (hL 1 w).1
  have hGint : Integrable G μ := (integrable_const _).add
    (integrable_finsetSum _ fun w _ => hterm w)
  have hsingle (x : ℤ_[p]) (w : CubeVertex j) (hw : x ∈ L 1 w) :
      G x = CubeSpec.conjugateAt w z := by
    unfold G
    rw [Finset.sum_eq_single w (fun v _ hv => Set.indicator_of_notMem
      (fun hv' => hv (hunique x hv' hw)) _) (fun h => (h (Finset.mem_univ _)).elim),
      Set.indicator_of_mem hw]
    dsimp [u]
    ring
  have hnone (x : ℤ_[p]) (hx : ∀ w, x ∉ L 1 w) : G x = 1 := by
    simp [G, hx]
  have hGn (x : ℤ_[p]) : ‖G x‖ ≤ 1 := by
    by_cases hx : ∃ w, x ∈ L 1 w
    · obtain ⟨w, hw⟩ := hx
      rw [hsingle x w hw, conjugateAt_norm]
      exact primeValue_norm ξ hf τ hP
    · rw [hnone x (not_exists.mp hx), norm_one]
  have hconj (w : CubeVertex j) : CubeSpec.conjugateAt w 1 = 1 := by
    simp [CubeSpec.conjugateAt, conjugate]
  have hEq (x : ℤ_[p]) (hx : x ∉ B) : F x = G x := by
    change (∏ w : CubeVertex j, CubeSpec.conjugateAt w (b (x + (a w : ℤ_[p])))) = G x
    by_cases hw : ∃ w, x ∈ L 1 w
    · obtain ⟨w, hw⟩ := hw
      rw [hsingle x w hw, Finset.prod_eq_single w]
      · rw [hb1 _ hw (fun h => hx (Set.mem_iUnion.mpr ⟨w, h⟩))]
      · intro v _ hv
        rw [hb0 _ (fun h => hv (hunique x h hw)), hconj]
      · simp
    · rw [hnone x (not_exists.mp hw)]
      exact Finset.prod_eq_one fun w _ => by rw [hb0 _ (not_exists.mp hw w), hconj]
  have hGcalc : (∫ x, G x ∂μ) =
      ((1 - (2 : ℝ) ^ j * (1 - z.re) / (p : ℝ) : ℝ) : ℂ) := by
    have htermInt (w : CubeVertex j) :
        (∫ x, (L 1 w).indicator (fun _ => u w) x ∂μ) = ((p : ℂ)⁻¹) * u w := by
      rw [integral_indicator_const _ (hL 1 w).1, Measure.real, (hL 1 w).2]
      simp [Complex.real_smul]
    unfold G
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun w _ => hterm w),
      integral_finsetSum _ (fun w _ => hterm w), integral_const]
    simp only [probReal_univ, one_smul, htermInt, ← Finset.mul_sum, u,
      conjugateAt_sum hj]
    push_cast
    ring
  have hmass : μ.real B ≤ (2 : ℝ)^j * ((p : ℝ) ^ 2)⁻¹ := by
    have h := measure_iUnion_fintype_le μ (L 2)
    simp only [(hL 2 _).2, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin, nsmul_eq_mul] at h
    have hfin : ((2 ^ j : ℕ) : ℝ≥0∞) * ((p : ℝ≥0∞) ^ 2)⁻¹ ≠ ∞ := by
      exact ENNReal.mul_ne_top (by simp) (by simp [hP.ne_zero])
    simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_pow] using
      (ENNReal.toReal_mono hfin h)
  change ‖(∫ x, F x ∂μ) - _‖ ≤ _
  rw [← hGcalc, ← integral_sub hFint hGint]
  have heq : (fun x => F x - G x) = B.indicator (fun x => F x - G x) := by
    funext x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hEq x hx, sub_self]
  rw [heq, integral_indicator hB]
  exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ B)
    (fun x _ => (norm_sub_le _ _).trans (add_le_add (hFn x) (hGn x)))).trans
      (by linarith)

private def deficit (f : ArithmeticSequence) (a : ModelPair) (p : ℕ) : ℝ :=
  if p ∣ (a.xi.level : ℕ) then 0 else
    (1 - (primeValue a.xi.character f a.tau p).re) / (p : ℝ)

private def collisionWeight {j : ℕ} (N : ℕ) (s : Finset ℕ)
    (c : CubeDataSpec.CubeTuple j) : ℝ :=
  ∑ p ∈ s, if c ∈ CubeDataSpec.residueCollisions j N p then (p : ℝ)⁻¹ else 0

private def localNorm {j : ℕ} (f : ArithmeticSequence) (a : ModelPair)
    (p : {p : ℕ // p.Prime}) (c : CubeDataSpec.CubeTuple j) : ℝ :=
  ‖@PadicSpec.localCubeIntegral j p.val ⟨p.property⟩
    (@PadicSpec.localFactor _ a.xi.character f a.tau p.val ⟨p.property⟩ 0) c‖

private theorem localNorm_le_one {j : ℕ} {f : ArithmeticSequence} (hf : OneBounded f)
    (a : ModelPair) (p : {p : ℕ // p.Prime}) (c : CubeDataSpec.CubeTuple j) :
    localNorm f a p c ≤ 1 := by
  let : Fact p.val.Prime := ⟨p.property⟩
  exact (Padic.local_cube p.val _
    (Padic.local_factor_measurable a.xi.character f a.tau p.val 0)
    (Padic.local_factor_bound a.xi.character f hf a.tau p.val 0 (by simp)) c).2

private theorem localNorm_exp_bound {j N : ℕ} (hj : 0 < j) {f : ArithmeticSequence}
    (hf : OneBounded f) (hm : CoprimeMultiplicative f)
    (hne : ∃ n : ℕ, 0 < n ∧ f n ≠ 0) (a : ModelPair)
    (p : {p : ℕ // p.Prime}) {c : CubeDataSpec.CubeTuple j} (hc : c ∈ CubeDataSpec.cubes j N) :
    let m := (2 : ℝ)^j
    localNorm f a p c ≤ Real.exp
      ((2 * m + (2 * m)^2) * ((p.val : ℝ)^2)⁻¹ - m * deficit f a p.val +
        2 * m * (if c ∈ CubeDataSpec.residueCollisions j N p.val then (p.val : ℝ)⁻¹ else 0)) := by
  classical
  dsimp only
  let m := (2 : ℝ)^j
  let r := (p.val : ℝ)
  let K := 2 * m + (2 * m)^2
  have hm' : 0 < m := by positivity
  have hr : 0 < r := by dsimp [r]; exact_mod_cast p.property.pos
  have hK : 2 * m ≤ K := le_add_of_nonneg_right (sq_nonneg _)
  have hK' : (2 * m)^2 ≤ K := by dsimp [K]; linarith
  have hK0 : 0 ≤ K := hK.trans' (by positivity)
  have hu := localNorm_le_one hf a p c
  have hZ := primeValue_norm a.xi.character hf a.tau p.property
  let d := 1 - (primeValue a.xi.character f a.tau p.val).re
  have hd2 : d ≤ 2 := by
    have h := Complex.abs_re_le_norm (primeValue a.xi.character f a.tau p.val)
    dsimp [d]
    linarith [(neg_le_abs _).trans (h.trans hZ)]
  have hmax : m * (d / r) ≤ 2 * m / r := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) hr.le
  let e := if c ∈ CubeDataSpec.residueCollisions j N p.val then r⁻¹ else 0
  have he : 0 ≤ e := by dsimp only [e]; split <;> positivity
  change localNorm f a p c ≤ Real.exp (K * (r^2)⁻¹ - m * deficit f a p.val + 2 * m * e)
  by_cases hq : p.val ∣ (a.xi.level : ℕ)
  · rw [deficit, ite_eq_left hq, mul_zero, sub_zero]
    exact hu.trans (Real.one_le_exp (by positivity))
  rw [deficit, ite_eq_right hq]
  change localNorm f a p c ≤ Real.exp (K * (r^2)⁻¹ - m * (d / r) + 2 * m * e)
  by_cases hcol : c ∈ CubeDataSpec.residueCollisions j N p.val
  · dsimp [e]
    rw [ite_eq_left hcol]
    apply hu.trans
    apply Real.one_le_exp
    linarith [show 0 ≤ K * (r^2)⁻¹ by positivity, (div_eq_mul_inv (2 * m) r) ▸ hmax]
  have hexp : localNorm f a p c ≤ Real.exp (K * (r^2)⁻¹ - m * (d / r)) := by
    by_cases hsmall : r ≤ 2 * m
    · apply hu.trans
      apply Real.one_le_exp
      have hsmall' : 2 * m * r ≤ K := (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans
        (by simpa [pow_two] using hK')
      have hsmall'' : 2 * m / r ≤ K * (r^2)⁻¹ := by
        rw [← div_eq_mul_inv]
        apply (div_le_div_iff₀ hr (sq_pos_of_pos hr)).mpr
        simpa [pow_two, ← mul_assoc] using mul_le_mul_of_nonneg_right hsmall' hr.le
      linarith
    · let : Fact p.val.Prime := ⟨p.property⟩
      have hmain : 0 ≤ 1 - m * (d / r) := by
        have := (div_le_iff₀ hr).mpr (show 2 * m ≤ 1 * r by linarith)
        linarith
      have hloc := local_first_order a.xi.character a.xi.primitive hf hm hne a.tau
        p.val hq 0 (by simp) hj c hc hcol
      have hloc' : localNorm f a p c ≤ 1 - m * (d / r) + 2 * m * (r^2)⁻¹ := by
        let w := PadicSpec.localCubeIntegral p.val
          (PadicSpec.localFactor a.xi.character f a.tau p.val 0) c
        let t := 1 - m * (d / r)
        have hloc'' : ‖w - (t : ℂ)‖ ≤ 2 * m * (r^2)⁻¹ := by
          simpa only [w, t, m, r, d, mul_div_assoc] using hloc
        change ‖w‖ ≤ t + 2 * m * (r^2)⁻¹
        calc
          ‖w‖ = ‖w - (t : ℂ) + (t : ℂ)‖ := by rw [sub_add_cancel]
          _ ≤ ‖w - (t : ℂ)‖ + ‖(t : ℂ)‖ := norm_add_le _ _
          _ ≤ _ := by rw [Complex.norm_real, Real.norm_of_nonneg hmain]; linarith
      apply hloc'.trans
      have hkm := mul_le_mul_of_nonneg_right hK (show 0 ≤ (r^2)⁻¹ by positivity)
      linarith [Real.add_one_le_exp (K * (r^2)⁻¹ - m * (d / r))]
  exact hexp.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))

private theorem sum_cutoff (R : ℝ) (g : ℕ → ℝ) :
    (∑ p : PadicSpec.cutoffPrimes R, g p.val.val) = ∑ p ∈ primesUpTo R, g p := by
  rw [Finset.sum_coe_sort (PadicSpec.cutoffPrimes R) (fun p => g p.val)]
  simp only [PadicSpec.cutoffPrimes, Finset.sum_map]
  exact Finset.sum_attach _ _

private theorem product_exp_bound {j N : ℕ} (hj : 0 < j) {f : ArithmeticSequence}
    (hf : OneBounded f) (hm : CoprimeMultiplicative f)
    (hne : ∃ n : ℕ, 0 < n ∧ f n ≠ 0) (a : ModelPair) (R : ℝ)
    {c : CubeDataSpec.CubeTuple j} (hc : c ∈ CubeDataSpec.cubes j N) :
    let m := (2 : ℝ)^j
    let S := ∑' p : ℕ, ((p : ℝ)^2)⁻¹
    (∏ p : PadicSpec.cutoffPrimes R, localNorm f a p.val c) ≤ Real.exp
      ((2 * m + (2 * m)^2) * S - m * (∑ p ∈ primesUpTo R, deficit f a p) +
        2 * m * collisionWeight N (primesUpTo R) c) := by
  dsimp only
  let m := (2 : ℝ)^j
  let K := 2 * m + (2 * m)^2
  let g (p : ℕ) := K * ((p : ℝ)^2)⁻¹ - m * deficit f a p +
        2 * m * (if c ∈ CubeDataSpec.residueCollisions j N p then (p : ℝ)⁻¹ else 0)
  calc
    _ ≤ ∏ p : PadicSpec.cutoffPrimes R, Real.exp (g p.val.val) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ =>
        localNorm_exp_bound hj hf hm hne a p.val hc
    _ = Real.exp (∑ p ∈ primesUpTo R, g p) := by rw [← Real.exp_sum, sum_cutoff R g]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      simp only [g, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        collisionWeight]
      have hb := mul_le_mul_of_nonneg_left (square_sum_bound (primesUpTo R))
        (show 0 ≤ K by dsimp [K, m]; positivity)
      linarith

/-- A positive mean product forces a bounded sum of the small-prime deficits. -/
private theorem smallDistance_bound {j : ℕ} (hj : 0 < j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D L₀ : ℝ, 0 < D ∧ 0 < L₀ ∧
    ∀ (L : ℕ) (X : ℝ) (f : ArithmeticSequence) (a : ModelPair),
      L₀ ≤ (L : ℝ) → 0 < X → OneBounded f → CoprimeMultiplicative f →
      (∃ n : ℕ, 0 < n ∧ f n ≠ 0) →
      δ ≤ MainProdSpec.factorProductMean (j := j) f X a 0 L →
      (∑ p ∈ primesUpTo (modelCutoff X), deficit f a p) ≤ D := by
  classical
  obtain ⟨I, hI, hi⟩ := CubeData.integer_collision_bound j
  obtain ⟨C, hC, hcol⟩ := collision_average j
  let m := (2 : ℝ)^j
  let K := 2 * m + (2 * m)^2
  let S := ∑' p : ℕ, ((p : ℝ)^2)⁻¹
  let T := 4 * C / δ
  have hT : 0 < T := by dsimp [T]; positivity
  have hm' : 0 < m := by positivity
  let D := (K * S + 2 * m * T - Real.log (δ / 2)) / m
  refine ⟨max 1 D, max 1 (4 * I / δ), by positivity, by positivity, ?_⟩
  intro L X f a hL hX hf hm hne hmean
  let s := CubeDataSpec.cubes j L
  let P := primesUpTo (modelCutoff X)
  let E := collisionWeight (j := j) L P
  let V := ∑ p ∈ P, deficit f a p
  let b := Real.exp (K * S - m * V + 2 * m * T)
  let w (c : CubeDataSpec.CubeTuple j) :=
    ‖CubePhaseSpec.realFactor X a.tau c‖ *
      ∏ p : PadicSpec.cutoffPrimes (modelCutoff X), localNorm f a p.val c
  let i (c : CubeDataSpec.CubeTuple j) : ℝ :=
    if c ∈ CubeDataSpec.integerCollisions j L then 1 else 0
  let g (c : CubeDataSpec.CubeTuple j) : ℝ :=
    if c ∉ CubeDataSpec.integerCollisions j L then E c else 0
  have hb : 0 < b := Real.exp_pos _
  have hL' : (0 : ℝ) < L := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have hLn : 0 < L := by exact_mod_cast hL'
  have hs : 0 < (s.card : ℝ) := by
    suffices 0 < s.card by exact_mod_cast this
    have hcount := (CubeData.cube_count j L hLn).1
    by_contra! hs
    have hz : s.card = 0 := by omega
    have hpow : 0 < L ^ (j + 1) := pow_pos hLn _
    change L ^ (j + 1) ≤ _ * s.card at hcount
    rw [hz, mul_zero] at hcount
    omega
  have hE (c : CubeDataSpec.CubeTuple j) : 0 ≤ E c :=
    Finset.sum_nonneg fun _ _ => by split <;> positivity
  -- Charge repeated vertices directly and charge large collision weights by E / T.
  have hpoint (c : CubeDataSpec.CubeTuple j) (hc : c ∈ s) : w c ≤ b + i c + g c / T := by
    have hreal := CubePhase.norm_realFactor_le_one hX hc a.tau
    have hprod : 0 ≤ ∏ p : PadicSpec.cutoffPrimes (modelCutoff X), localNorm f a p.val c :=
      Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hwp : w c ≤ ∏ p : PadicSpec.cutoffPrimes (modelCutoff X), localNorm f a p.val c :=
      mul_le_of_le_one_left hprod hreal
    have hw : w c ≤ 1 := hwp.trans
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun p _ => localNorm_le_one hf a p.val c)
    by_cases hc' : c ∈ CubeDataSpec.integerCollisions j L
    · simpa [i, g, hc'] using hw.trans (show 1 ≤ b + 1 by linarith)
    rw [show i c = 0 by simp [i, hc'], show g c = E c by simp [g, hc'], add_zero]
    by_cases he : E c ≤ T
    · have hExp := hwp.trans (product_exp_bound hj hf hm hne a (modelCutoff X) hc)
      have hbt : w c ≤ b := hExp.trans (Real.exp_le_exp.mpr (by
        change K * S - m * V + 2 * m * E c ≤ K * S - m * V + 2 * m * T
        gcongr))
      exact hbt.trans (le_add_of_nonneg_right (div_nonneg (hE c) hT.le))
    · have ht : 1 ≤ E c / T := (le_div_iff₀ hT).mpr (by linarith [lt_of_not_ge he])
      exact hw.trans (by linarith)
  have hiMean : finiteAverage s i ≤ δ / 4 := by
    rw [cubeAverage_eq]
    have hsi : s.filter (fun c => c ∈ CubeDataSpec.integerCollisions j L) =
        CubeDataSpec.integerCollisions j L := by
      ext c
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, h⟩⟩
    unfold i
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hsi]
    refine (hi L hLn).trans ((div_le_iff₀ hL').mpr ?_)
    have hIL := (div_le_iff₀ hδ).mp ((le_max_right 1 (4 * I / δ)).trans hL)
    nlinarith
  have hgMean : finiteAverage s g / T ≤ δ / 4 := by
    have hcol' : finiteAverage s g ≤ C :=
      hcol L P hLn fun p hp => ((mem_primesUpTo _ _).mp hp).1
    apply (div_le_iff₀ hT).mpr
    have htC : δ / 4 * T = C := by
      dsimp [T]
      field_simp
    rwa [htC]
  have havg : finiteAverage s w ≤ b + finiteAverage s i + finiteAverage s g / T := by
    simp only [cubeAverage_eq]
    calc
      _ ≤ (∑ c ∈ s, (b + i c + g c / T)) / (s.card : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hpoint) hs.le
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.sum_div]
        field_simp
  have hδw : δ ≤ finiteAverage s w := by simpa [MainProdSpec.factorProductMean, w, localNorm] using hmean
  have hδb : δ / 2 ≤ b := by linarith
  have hlog := Real.log_le_log (by positivity : 0 < δ / 2) hδb
  rw [show Real.log b = K * S - m * V + 2 * m * T from Real.log_exp _] at hlog
  apply le_trans _ (le_max_right 1 D)
  apply (le_div_iff₀ hm').mpr
  linarith

private theorem cutoff_le_eventually : ∀ᶠ X : ℝ in Filter.atTop, modelCutoff X ≤ X := by
  have h := Real.tendsto_log_atTop.eventually
    ((Real.isLittleO_pow_log_id_atTop (n := 2)).def (by norm_num : (0 : ℝ) < 1))
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)]
    with X hX h1
  have hpos : 0 < X := zero_lt_one.trans_le h1
  have hlog : Real.log (Real.log X) ^ 2 ≤ Real.log X := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h1),
      abs_of_nonneg (sq_nonneg (Real.log (Real.log X)))] using hX
  exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hpos)

private theorem conductor_sum_bound (q Q : ℕ) (hq : q ≤ Q) :
    (∑ p ∈ q.primeFactors, (p : ℝ)⁻¹) ≤ Q + 1 := by
  calc
    _ ≤ ∑ _p ∈ q.primeFactors, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
    _ ≤ ∑ _p ∈ Finset.range (Q + 1), (1 : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hq))
      · intros
        positivity
    _ = _ := by simp

/-- The bound for the maximizing pair, conditional on the frozen input estimates. -/
theorem boundedDistance_conditional.{u,v}
    (conductor : ConductorSpec.boundedConductorStatement.{u,v})
    (modelBias : FixedSpec.modelBiasStatement.{u,v})
    (polynomialBox : FixedSpec.polynomialBoxStatement.{u,v})
    (positiveProduct : MainProdSpec.positiveProductStatement.{u,v}) :
    DistanceSpec.boundedDistanceStatement.{u,v} := by
  classical
  intro N k dim M hk B F hF η hη
  obtain ⟨K, hK, hmodel⟩ := modelBias η hη
  obtain ⟨Xb, Hb, hb⟩ := hmodel B F hF
  obtain ⟨C, A, Xbox, Hbox, _, _, hbox⟩ := polynomialBox B F hF η hη
  obtain ⟨Q, Hq, hq⟩ := conductor hk B F hF η hη
  obtain ⟨Xq, hq⟩ := hq A C
  obtain ⟨δ, Hp, hδ, hp⟩ := positiveProduct B F hF η hη
  obtain ⟨Xp, hp⟩ := hp A C
  obtain ⟨D, L₀, hD, _, hd⟩ := smallDistance_bound (j := k + 1) (by omega) hδ
  obtain ⟨Xscale, hscale⟩ := Filter.eventually_atTop.mp cutoff_le_eventually
  refine ⟨D + ((Q : ℝ) + 1) + K, max Xscale (max Xb (max Xbox (max Xp Xq))),
    max (L₀ + 1) (max Hb (max Hbox (max Hp Hq))), by positivity, ?_⟩
  intro X H f a hX hH had hf hm ha hηf
  simp only [max_le_iff] at hX hH
  obtain ⟨hXscale, hXb, hXbox, hXp, hXq⟩ := hX
  obtain ⟨hL, hHb, hHbox, hHp, hHq⟩ := hH
  have hXpos := had.1.trans_le had.2
  obtain ⟨hC, hA⟩ := hbox X H f a hXbox hHbox had hf hm ha hηf
  obtain ⟨hcoeff, hrough, _⟩ := hb X H f a hXb hHb had hf hm ha hηf
  have hnonzero : ¬ ModelSpec.ZeroOnPositive f := by
    intro hz
    simp [ModelSpec.coefficient, hz] at hcoeff
    linarith
  have hne : ∃ n : ℕ, 0 < n ∧ f n ≠ 0 := by
    obtain ⟨n, hn, hfn⟩ := (show ∃ n : ℕ, ∃ (_ : 0 < n), f n ≠ 0 by
      simpa only [ModelSpec.ZeroOnPositive, not_forall, not_imp] using hnonzero)
    exact ⟨n, hn, hfn⟩
  obtain ⟨L, _, hLH, _, hprod⟩ := hp X H f a hXp hHp had hf hm ha hηf hC hA
  have hprod0 := hprod 0 (by simp)
  have hsmall := hd L X f a (by linarith [(abs_le.mp hLH).1]) hXpos hf hm hne hprod0
  have hQ := hq X H f a hXq hHq had hf hm ha hηf hC hA
  have hl : a.xi.character.conductor = (a.xi.level : ℕ) := a.xi.primitive
  rw [hl] at hQ
  have hqR : ∀ p ∈ (a.xi.level : ℕ).primeFactors, (p : ℝ) ≤ modelCutoff X := by
    intro p hp
    have hc := (ha.2 hnonzero).1.1
    rw [hl] at hc
    have hR : 1 ≤ modelCutoff X := by
      unfold modelCutoff
      exact Real.one_le_exp (sq_nonneg _)
    exact (show (p : ℝ) ≤ (a.xi.level : ℕ) by exact_mod_cast Nat.le_of_mem_primeFactors hp).trans
      (hc.trans (Real.sqrt_le_self_iff.mpr (Or.inr hR)))
  rw [fullDistance_split a.xi.character f a.tau X (modelCutoff X) (hscale X hXscale) hqR]
  have hsmall' : (∑ p ∈ (primesUpTo (modelCutoff X)).filter (fun p => ¬ p ∣ (a.xi.level : ℕ)),
      (1 - (primeValue a.xi.character f a.tau p).re) / (p : ℝ)) ≤ D := by
    rw [Finset.sum_filter]
    simpa only [deficit, ite_not] using hsmall
  exact add_le_add (add_le_add hsmall' (conductor_sum_bound _ _ hQ)) hrough

end

end LocalUniformity.Distance

universe v8_closure_cba829dbf0740124_u0 v8_closure_cba829dbf0740124_u1
theorem _root_.«LocalUniformity».«Distance».«boundedDistance» : _root_.«LocalUniformity».«DistanceSpec».«boundedDistanceStatement».{v8_closure_cba829dbf0740124_u0, v8_closure_cba829dbf0740124_u1} :=
  @_root_.«LocalUniformity».«Distance».«boundedDistance_conditional».{v8_closure_cba829dbf0740124_u0, v8_closure_cba829dbf0740124_u1} (@_root_.«LocalUniformity».«Conductor».«boundedConductor».{v8_closure_cba829dbf0740124_u0, v8_closure_cba829dbf0740124_u1}) (@_root_.«LocalUniformity».«Fixed».«modelBias».{v8_closure_cba829dbf0740124_u0, v8_closure_cba829dbf0740124_u1}) (@_root_.«LocalUniformity».«Fixed».«polynomialBox».{v8_closure_cba829dbf0740124_u0, v8_closure_cba829dbf0740124_u1}) (@_root_.«LocalUniformity».«MainProd».«positiveProduct».{v8_closure_cba829dbf0740124_u0, v8_closure_cba829dbf0740124_u1})
