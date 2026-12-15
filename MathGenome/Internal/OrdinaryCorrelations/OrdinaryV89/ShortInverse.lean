import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ShortInverse
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CrudePair
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FixedBias
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ShortCube
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ShortFactor
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubeConductor
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubeDistance
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Model
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CrudePair
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FixedBias
open Filter
open scoped BigOperators
open LocalUniformity (CubeVertex ModelPair modelCutoff modelLog primesUpTo)
open LocalUniformity.AtomSpec (localUniformity)
open LocalUniformity.CubeSpec (conjugateAt cornerProduct intervalCubes position)
open LocalUniformity.CubeDataSpec (CubeTuple)
open LocalUniformity.ModelSpec (LargeScale model)
open LocalUniformity.PadicSpec (cutoffPrimes)
open LocalUniformity.TruncCubeSpec (centers)

namespace OrdinaryV89.ShortInverse

open private cutoff_le_eventually from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Distance

private theorem positive_product_mean {j H : ℕ} {f : ArithmeticSequence} {X δ : ℝ}
    {a : ModelPair} {z : ℕ → ℂ} (hδ : 0 < δ)
    (hlower : δ ≤ (ShortCubeSpec.fullCubeMean j H (model f X a) X).re)
    (happrox : ∀ c ∈ CubeFactorsSpec.positiveCubes j H,
      ‖(X : ℂ)⁻¹ * (∑ n ∈ centers X,
          ∏ ω : CubeVertex j, conjugateAt ω
            (model f X a (n + (position c.1 c.2 ω).toNat))) -
        (∏ p : cutoffPrimes (modelCutoff X),
          @CubeFactorsSpec.localCubeIntegral j p.val.val ⟨p.val.property⟩
            (@CubeFactorsSpec.localFactor _ a.xi.character f a.tau
              p.val.val ⟨p.val.property⟩ (z p.val.val)) c)‖ ≤ δ / 2) :
    δ / 2 ≤ CubeDistanceSpec.localProductMean j f (modelCutoff X) a z H := by
  classical
  let s := CubeFactorsSpec.positiveCubes j H
  let S (c : CubeTuple j) : ℂ :=
    (X : ℂ)⁻¹ * (∑ n ∈ centers X,
      ∏ ω : CubeVertex j, conjugateAt ω (model f X a (n + (position c.1 c.2 ω).toNat)))
  let P (c : CubeTuple j) : ℂ :=
    ∏ p : cutoffPrimes (modelCutoff X),
      @CubeFactorsSpec.localCubeIntegral j p.val.val ⟨p.val.property⟩
        (@CubeFactorsSpec.localFactor _ a.xi.character f a.tau
          p.val.val ⟨p.val.property⟩ (z p.val.val)) c
  have hcubes : intervalCubes j (AffineCubeTransferSpec.translatedBlock 1 H) = s := by
    congr 1
    simp [AffineCubeTransferSpec.translatedBlock]
  have hmean : (ShortCubeSpec.fullCubeMean j H (model f X a) X).re =
      s.expect (fun c => (S c).re) := by
    rw [ShortCubeSpec.fullCubeMean, hcubes]
    change Complex.re (s.expect _) = _
    calc
      _ = (s.expect S).re := by
        apply congrArg Complex.re
        apply Finset.expect_congr rfl
        intro c hc
        rw [div_eq_inv_mul]
        apply congrArg ((X : ℂ)⁻¹ * ·)
        apply Finset.sum_congr rfl
        intro n _
        unfold cornerProduct
        apply Finset.prod_congr rfl
        intro ω _
        have hpos := (CubeFactors.mem_positiveCubes.mp hc ω).1
        have hnonneg : 0 ≤ position c.1 c.2 ω := by omega
        have harg : 0 < (n : ℤ) + position c.1 c.2 ω := by omega
        simp only [zeroExtend, LocalUniformity.zeroExtend, harg,
          ite_true, Int.toNat_add (Int.natCast_nonneg n) hnonneg, Int.toNat_natCast]
      _ = _ := map_expect (Complex.reLm.restrictScalars ℚ≥0) S s
  rw [hmean] at hlower
  have hs : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.expect_empty] at hlower
    exact hδ.not_ge hlower
  have hbound : s.expect (fun c => (S c).re) ≤ s.expect (fun c => ‖P c‖ + δ / 2) := by
    apply Finset.expect_le_expect
    intro c hc
    calc
      (S c).re ≤ ‖S c‖ := Complex.re_le_norm _
      _ = ‖(S c - P c) + P c‖ := by rw [sub_add_cancel]
      _ ≤ ‖S c - P c‖ + ‖P c‖ := norm_add_le _ _
      _ ≤ ‖P c‖ + δ / 2 := by linarith only [happrox c hc]
  rw [Finset.expect_add_distrib, Finset.expect_const hs] at hbound
  have hprod : CubeDistanceSpec.localProductMean j f (modelCutoff X) a z H =
      s.expect (fun c => ‖P c‖) := by
    apply Finset.expect_congr rfl
    intro c _
    simp only [P, norm_prod]
  rw [hprod]
  linarith only [hlower, hbound]

theorem shortInverse_conditional.{u, v}
    (crudePair : CrudePairSpec.crudePairStatement.{u, v})
    (modelBias : FixedBiasSpec.modelBiasStatement.{u, v}) :
    ShortInverseSpec.shortInverseStatement.{u, v} := by
  intro N k d M B F hF η hη
  obtain ⟨Cbox, A, Xbox, Hbox, _, hA, hbox⟩ := crudePair B F hF η hη
  obtain ⟨K, _, hmodel⟩ := modelBias η hη
  obtain ⟨Xb, Hb, hb⟩ := hmodel B F hF
  obtain ⟨m, hm⟩ := exists_nat_gt (A + 1)
  let j := max (k + 1) m
  have hkj : k + 1 ≤ j := le_max_left _ _
  have hj : 2 ≤ j := by have := hF.1; omega
  have hAj : A + 1 < (j : ℝ) :=
    hm.trans_le (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨δ, Xcube, hδ, hXcube, hcube⟩ :=
    ShortCube.fullCubeLowerBound B F hF hF.1 (η / 4) (by positivity) j hkj
  obtain ⟨Q, Hq, _, hq⟩ := CubeConductor.boundedConductor j hj (δ / 2) (by positivity)
  obtain ⟨D, _, Hd, _, hd⟩ :=
    CubeDistance.small_prime_distance_bound j (by omega) (δ / 2) (by positivity)
  have hlarge : ∀ᶠ X : ℝ in atTop, LargeScale X := eventually_ge_atTop (Real.exp 1)
  have hscales := (ShortFactor.short_factor A Cbox j hAj hj (δ / 2) (by positivity)).and
    ((LocalUniformity.ModelData.cutoff_eventually_gt Cbox).and
      (cutoff_le_eventually.and hlarge))
  obtain ⟨Xfactor, hfactor⟩ := eventually_atTop.mp hscales
  let Hreal := Nat.ceil (max Hbox Hb)
  let C := max 1 (max (Q : ℝ) (D + ((Q : ℝ) + 1) + K))
  refine ⟨A, C, max Xfactor (max Xbox (max Xb Xcube)), max Hreal (max 2 (max Hq Hd)),
    hA, le_max_left _ _, ?_⟩
  intro X H f hX hH hshort hf hfm hbias
  simp only [max_le_iff] at hX hH
  obtain ⟨hXfactor, hXbox, hXb, hXc⟩ := hX
  obtain ⟨hHreal, hH2, hHq, hHd⟩ := hH
  obtain ⟨happrox, hcutoffLower, hcutoffUpper, hXL⟩ := hfactor X hXfactor
  have hH' : max Hbox Hb ≤ (H : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hHreal)
  have hXp : 0 < X := zero_lt_one.trans_le (hXcube.trans hXc)
  have hHX : (H : ℝ) ≤ X := hshort.trans (by linarith [Real.log_le_sub_one_of_pos hXp])
  have hadm : LocalUniformity.ShortAdmissible X H :=
    ⟨by exact_mod_cast (show 0 < H by omega), hHX⟩
  obtain ⟨a, ha⟩ := LocalUniformity.Model.choice_exists f X hf hfm.2 hXL
  obtain ⟨hcond, hτ⟩ := hbox X H f a hXbox ((le_max_left _ _).trans hH') hadm hf hfm.2 ha hbias
  obtain ⟨_, hrough, hmodelBias⟩ := hb X H f a hXb ((le_max_right _ _).trans hH')
    hadm hf hfm.2 ha hbias
  have hg : OneBounded (model f X a) := by
    have hnonzero : ¬ LocalUniformity.ModelSpec.ZeroOnPositive f := by
      intro hz
      exact one_ne_zero (hfm.1.symm.trans (hz 1 Nat.one_pos))
    simpa only [model, ite_eq_right hnonzero] using
      LocalUniformity.ModelData.model_one_bounded (modelCutoff X) f a.xi.character a.tau hf
  have hlower := hcube (model f X a) X H hg hXc hH2 hHX (by
    convert hmodelBias using 1
    ring)
  let z : ℕ → ℂ := fun _ => 0
  have hz : ∀ p ∈ primesUpTo (modelCutoff X), ‖z p‖ ≤ 1 := by simp [z]
  have hprod := positive_product_mean hδ hlower
    (fun c hc => happrox f a hf hfm hcond hτ z hz H c hshort hc)
  have hlevel : ((a.xi.level : ℕ) : ℝ) ≤ modelCutoff X := by
    rw [← a.xi.primitive]
    exact hcond.trans hcutoffLower.le
  have hQ : a.xi.character.conductor ≤ Q :=
    hq H hHq a.xi.character a.xi.primitive f hf hfm a.tau (modelCutoff X) hlevel z hz hprod
  have hsmall := hd H f (modelCutoff X) a z hHd hf hfm hprod
  have hdist := CubeDistance.full_distance_bound f X (modelCutoff X) a Q D K
    hcutoffUpper hQ hsmall hrough
  refine ⟨a.xi, a.tau, ?_, hτ, ?_⟩
  · exact (Nat.cast_le.mpr hQ).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact hdist.trans ((le_max_right _ _).trans (le_max_right _ _))

end OrdinaryV89.ShortInverse

universe v8_closure_130678c7176a1274_u0 v8_closure_130678c7176a1274_u1
theorem _root_.«OrdinaryV89».«ShortInverse».«shortInverse» : _root_.«OrdinaryV89».«ShortInverseSpec».«shortInverseStatement».{v8_closure_130678c7176a1274_u0, v8_closure_130678c7176a1274_u1} :=
  @_root_.«OrdinaryV89».«ShortInverse».«shortInverse_conditional».{v8_closure_130678c7176a1274_u0, v8_closure_130678c7176a1274_u1} (@_root_.«OrdinaryV89».«CrudePair».«crudePair».{v8_closure_130678c7176a1274_u0, v8_closure_130678c7176a1274_u1}) (@_root_.«OrdinaryV89».«FixedBias».«modelBias».{v8_closure_130678c7176a1274_u0, v8_closure_130678c7176a1274_u1})
