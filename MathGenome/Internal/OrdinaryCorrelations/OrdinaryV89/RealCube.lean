import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.RealCube
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.BiasMoment
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ModelDefs
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.MainProd
import Batteries.Tactic.OpenPrivate

open Filter
open scoped BigOperators

namespace OrdinaryV89.RealCube

open RealCubeSpec
open LocalUniformity (CubeVertex modelCutoff modelLog modelSequence)
open LocalUniformity.AtomSpec (IsFixedObservable)
open LocalUniformity.CubeDataSpec (CubeTuple)
open LocalUniformity.CubesSpec (integerCentreMean meanMoment)
open LocalUniformity.ModelSpec (model)
open CubeFactorsSpec (factorProductMean localCubeIntegral localFactor positiveCubes realFactor)

open private centre_sum_eq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.MainProd

theorem positiveIntegerCentres : positiveIntegerCentresStatement.{u, v} := by
  intro G k d M B F hF η hη
  obtain ⟨δ, hδ, hbiasMoment⟩ := BiasMoment.positiveBiasMoment B F hF η hη
  refine ⟨δ / 2, max 1 (4 / δ), 2, by positivity, ?_⟩
  intro g X H hg hX hH hHX hbias
  have hX₁ : 1 ≤ X := (le_max_left _ _).trans hX
  have hXpos : 0 < X := zero_lt_one.trans_le hX₁
  have hH₀ : 0 ≤ H := by linarith
  have hmoment : δ ≤ meanMoment (k + 1) g X H := (hbiasMoment g X H hg hH hHX hbias).2
  have herr := LocalUniformity.Cubes.fractionalEndpoints (k + 1) g X H (by omega) hg hX₁ hH₀
  have hsmall : 2 / X ≤ δ / 2 := by
    apply (div_le_iff₀ hXpos).2
    have h := (div_le_iff₀ hδ).1 ((le_max_right 1 (4 / δ)).trans hX)
    linarith
  let m := ⌊H⌋₊
  let r := Int.fract H
  let lo := integerCentreMean (k + 1) g X m
  let hi := integerCentreMean (k + 1) g X (m + 1)
  change |meanMoment (k + 1) g X H - ((1 - r) * lo + r * hi)| ≤ 2 / X at herr
  have havg : δ / 2 ≤ (1 - r) * lo + r * hi := by
    linarith [(le_abs_self _).trans (herr.trans hsmall)]
  have hr₀ : 0 ≤ r := Int.fract_nonneg H
  have hr₁ : r ≤ 1 := (Int.fract_lt_one H).le
  have hm : (m : ℝ) = (⌊H⌋ : ℝ) := by
    exact_mod_cast (show (m : ℤ) = ⌊H⌋ by
      dsimp [m]
      rw [← Int.floor_toNat, Int.toNat_of_nonneg (Int.floor_nonneg.mpr hH₀)])
  by_cases hlo : δ / 2 ≤ lo
  · refine ⟨m, Or.inl rfl, ?_, hlo⟩
    rw [hm, abs_le]
    constructor <;> linarith [Int.floor_le H, Int.lt_floor_add_one H]
  · have hhi : δ / 2 ≤ hi := by
      have h₁ := mul_le_mul_of_nonneg_left (le_max_left lo hi) (sub_nonneg.mpr hr₁)
      have h₂ := mul_le_mul_of_nonneg_left (le_max_right lo hi) hr₀
      have hmax : δ / 2 ≤ max lo hi := by linarith
      exact (le_max_iff.mp hmax).resolve_left hlo
    have hr : 0 < r := by
      by_contra! h
      have he : r = 0 := le_antisymm h hr₀
      exact hlo (by simpa only [he, sub_zero, one_mul, zero_mul, add_zero] using havg)
    refine ⟨m + 1, Or.inr ⟨hr, rfl⟩, ?_, hhi⟩
    rw [Nat.cast_add, Nat.cast_one, hm, abs_le]
    constructor <;> linarith [Int.floor_le H, Int.lt_floor_add_one H]

theorem uniformSeparation : uniformSeparationStatement :=
  LocalUniformity.FactorSeparation.separation

theorem positiveFactorProduct : positiveFactorProductStatement.{u, v} := by
  classical
  intro G k d M B F hF η hη
  obtain ⟨δ, X₁, H₀, hδ, hcentres⟩ := positiveIntegerCentres B F hF η hη
  refine ⟨δ / 2, H₀, by positivity, ?_⟩
  intro A C
  have hj : 2 ≤ k + 1 := Nat.succ_le_succ hF.1
  obtain ⟨X₂, hsep⟩ := eventually_atTop.mp
    (uniformSeparation (k + 1) hj A C (δ / 2) (by positivity))
  refine ⟨max (max X₁ X₂) 1, ?_⟩
  intro f X H a hf hmul hX hH hHX hbias hq hτ
  have hX₁ := ((le_max_left X₁ X₂).trans (le_max_left (max X₁ X₂) 1)).trans hX
  have hX₂ := ((le_max_right X₁ X₂).trans (le_max_left (max X₁ X₂) 1)).trans hX
  have hXpos : 0 < X := zero_lt_one.trans_le ((le_max_right (max X₁ X₂) 1).trans hX)
  obtain ⟨N, hN, hNH, hcentre⟩ :=
    hcentres (model f X a) X H (ModelDefs.model_one_bounded f X a hf).1 hX₁ hH hHX hbias
  have hNbound : (N : ℝ) ≤ X + 1 := by linarith [(abs_le.mp hNH).2]
  refine ⟨N, hN, hNH, (by linarith), ?_⟩
  intro z hz
  let s := positiveCubes (k + 1) N
  let g := modelSequence (modelCutoff X) f a.xi.character a.tau
  have hmodel : model f X a = g := by
    have hnz : ¬ LocalUniformity.ModelSpec.ZeroOnPositive f := fun he =>
      one_ne_zero (hmul.1.symm.trans (he 1 Nat.one_pos))
    simp only [model, ite_eq_right hnz, g]
  let S (c : CubeTuple (k + 1)) : ℂ :=
    (X : ℂ)⁻¹ * ∑ n ∈ LocalUniformity.TruncCubeSpec.centers X,
      ∏ ω : CubeVertex (k + 1), LocalUniformity.CubeSpec.conjugateAt ω
        (g (n + (LocalUniformity.CubeSpec.position c.1 c.2 ω).toNat))
  let P (c : CubeTuple (k + 1)) : ℂ :=
    realFactor X a.tau c * ∏ p : LocalUniformity.PadicSpec.cutoffPrimes (modelCutoff X),
      @localCubeIntegral _ p.val.val ⟨p.val.property⟩
        (@localFactor _ a.xi.character f a.tau p.val.val
          ⟨p.val.property⟩ (z p.val.val)) c
  have hcentreEq : integerCentreMean (k + 1) (model f X a) X N =
      s.expect (fun c => (S c).re) := by
    rw [integerCentreMean, hmodel]
    change Complex.re (s.expect _) = _
    calc
      _ = (s.expect S).re := congrArg Complex.re (Finset.expect_congr rfl fun c hc => by
        rw [centre_sum_eq hXpos.le g c hc, div_eq_inv_mul])
      _ = _ := map_expect (Complex.reLm.restrictScalars ℚ≥0) S s
  rw [hcentreEq] at hcentre
  have hs : s.Nonempty := by
    by_contra! he
    rw [he, Finset.expect_empty] at hcentre
    exact (not_le_of_gt hδ) hcentre
  let _ : NeZero (a.xi.level : ℕ) := ⟨a.xi.level.ne_zero⟩
  have hconductor : a.xi.character.conductor = (a.xi.level : ℕ) := a.xi.primitive
  have hlevel : (a.xi.level : ℝ) ≤ modelLog X ^ C := by
    simpa only [hconductor] using hq
  have hheight : |a.tau| ≤ 3 * X ^ A := by
    linarith [Real.rpow_nonneg hXpos.le A]
  have havg : s.expect (fun c => (S c).re) ≤ s.expect (fun c => ‖P c‖ + δ / 2) := by
    apply Finset.expect_le_expect
    intro c hc
    have herr : ‖S c - P c‖ ≤ δ / 2 :=
      hsep X hX₂ a.xi.character a.xi.primitive hlevel f hf hmul.2 hmul.1
        a.tau hheight z hz N c hNbound hc
    calc
      (S c).re ≤ ‖S c‖ := Complex.re_le_norm _
      _ = ‖(S c - P c) + P c‖ := by rw [sub_add_cancel]
      _ ≤ ‖S c - P c‖ + ‖P c‖ := norm_add_le _ _
      _ ≤ ‖P c‖ + δ / 2 := by linarith
  have hfactor : factorProductMean (j := k + 1) f X a z N = s.expect (fun c => ‖P c‖) :=
    Finset.expect_congr rfl fun c _ => by simp only [P, norm_mul, norm_prod]
  rw [Finset.expect_add_distrib, Finset.expect_const hs, ← hfactor] at havg
  linarith

end OrdinaryV89.RealCube
