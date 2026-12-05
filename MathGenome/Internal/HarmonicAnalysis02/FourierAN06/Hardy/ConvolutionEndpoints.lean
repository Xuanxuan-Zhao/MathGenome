import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.ConvolutionEndpoints
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.RealHardyDefinitions
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.CubeBMO
import MathGenome.Internal.HarmonicAnalysis01.AN06.Hardy.TwoAtoms
import MathGenome.Internal.HarmonicAnalysis01.AN06.Hardy.HardyBMODual
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.CzHardyInvariance
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.CzBmoEndpoint
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology

namespace FourierAN06.Hardy.ConvolutionEndpoints

open Specs.FourierAN06.Hardy.ConvolutionEndpoints
open ExpandedFA.SingularIntegrals StandardConvolution HilbertTransform
open ExpandedFA.PartIV CzHardyInvarianceSpec CzBmoEndpointSpec
open ExpandedFA.Hardy.HardyCZEndpointSpec (endpointConstant)
open ExpandedFA.Hardy.AtomicHardySpaceSpec (EmbeddingValue)
open AN06.Hardy (H1 L1 embedding BMO BMOFunction classOf Represents)
open Specs.ExpandedFA.SingularIntegrals.HilbertTransform
  (HasStandardRealization fromEuclidean toEuclidean)
open FourierAN06.Testing (cubeBMOENorm cubeMeanOscillation cubeMeanOscillationFormula
  cubeMeanOscillation_le_cubeBMOENorm)
open AN06.Geometry (Cube cubeSet)

theorem hardyEndpoint : HardyEndpoint := by
  intro d hd
  obtain ⟨C, hC, hInv⟩ := CzHardyInvariance.invariance d
  refine ⟨C, hC, fun T => ?_⟩
  obtain ⟨U, hU, hEq, hWeak, _⟩ := hInv ℂ T
  obtain ⟨E, hEa, hEc⟩ := CzHardyInvariance.endpoint_with_atom_agreement T
  obtain ⟨E', hE', hE'c⟩ := ExpandedFA.Hardy.HardyCZEndpoint.endpoint ℂ d T
  obtain ⟨S, hS, _⟩ := CZWeak.unique_extension ℂ d T
  have hEE : E = E' := by
    apply ContinuousLinearMap.ext
    intro f
    exact Lp.ext ((hEc S hS f).trans (hE'c S hS f).symm)
  refine ⟨U, hU, ?_, ?_⟩
  · change ‖(EmbeddingValue volume).comp U‖ ≤ _
    rw [hEq E hEa, hEE]
    exact hE'
  · intro f h2
    have h := hS.1 (embedding d f) (Lp.memLp (embedding d f)) h2
    rw [Lp.toLp_coeFn] at h
    exact (hWeak S hS f).trans h

private theorem canonicalBMO {d : ℕ} (T : Operator d) :
    ∃ A : H1 d →L[ℂ] L1 d, HardyTransposeAgreement T A ∧ ‖A‖ ≤ endpointConstant T := by
  obtain ⟨S, hS, hk, hn⟩ := CzBmoEndpoint.standard_transpose ℂ d T
  obtain ⟨A, hA, hAc⟩ := ExpandedFA.Hardy.HardyCZEndpoint.endpoint ℂ d S
  have he : endpointConstant S = endpointConstant T := by
    unfold endpointConstant
    rw [hk, hn]
  refine ⟨A, ?_, he ▸ hA⟩
  obtain ⟨W, hW, _⟩ := CZWeak.unique_extension ℂ d S
  intro f h2
  have hc := hW.1 (embedding d f) (Lp.memLp (embedding d f)) h2
  rw [Lp.toLp_coeFn, hS] at hc
  exact (hAc W hW f).trans hc

private theorem exactBMOClass {d : ℕ} {T : Operator d} {E : Linfty d ℂ → BMO d}
    (he : ConsistentWithL2 T E) : ExactBMOClass T E := by
  intro h h2
  obtain ⟨g, hg, c, hc⟩ := he h h2
  let f := T.operator (h2.toLp _)
  have hf : LocallyIntegrable (f : Space d → ℂ) volume := (Lp.memLp f).locallyIntegrable (by norm_num)
  have hN : AN06.Hardy.bmoENorm g.val = AN06.Hardy.bmoENorm f :=
    (ExpandedFA.Hardy.bmoENorm_congr_ae g.val (fun x => f x + c) hc).trans
      (ExpandedFA.Hardy.bmoENorm_add_const f hf c)
  have hn : AN06.Hardy.bmoENorm f < ∞ := by
    rw [← hN]
    exact g.property.2
  let b : BMOFunction d := ⟨f, hf, hn⟩
  refine ⟨b, rfl, hg.trans ((AN06.Hardy.classOf_eq_iff g b).2 ⟨c, ?_⟩)⟩
  filter_upwards [hc] with x hx
  change g.val x - f x = c
  rw [hx, add_sub_cancel_left]

theorem bmoEndpoint : BMOEndpoint := by
  intro d hd
  obtain ⟨M, hM, hEnd⟩ := CzBmoEndpoint.endpointOfHardyMap_bound (d := d)
  obtain ⟨D, hD, hCube⟩ := FourierAN06.Testing.cubeBMOLeBallBMO d hd
  refine ⟨max M (D * M), lt_of_lt_of_le hM (le_max_left _ _), fun T => ?_⟩
  obtain ⟨A, hA, hAn⟩ := canonicalBMO T
  let E := CzBmoEndpoint.endpointOfHardyMap A
  have hET : ‖E‖ ≤ M * endpointConstant T :=
    (hEnd ℂ A).trans (mul_le_mul_of_nonneg_left hAn hM.le)
  have hT : 0 ≤ endpointConstant T := (norm_nonneg A).trans hAn
  have he := CzBmoEndpoint.endpointOfHardyMap_consistent T A hA
  refine ⟨A, E, hA, hAn, hET.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hT),
    ?_, ?_, he, exactBMOClass he⟩
  · intro h
    obtain ⟨b, hb, _⟩ := CzBmoEndpoint.endpointOfHardyMap_represents A h
    exact ⟨b, hb⟩
  · intro h b hb
    obtain ⟨b', hb', hr⟩ := CzBmoEndpoint.endpointOfHardyMap_represents A h
    have he : classOf b = classOf b' := hb.symm.trans hb'
    obtain ⟨_, _, _, hDual⟩ := AN06.Hardy.hardy_bmo_duality d hd
    refine ⟨((hDual.2 b' _ hr).2.2 b).2 he,
      CzBmoEndpoint.transposeFunctional_apply A h, ?_⟩
    calc
      cubeBMOENorm b.val ≤ ENNReal.ofReal D * AN06.Hardy.bmoENorm b.val :=
        hCube b.val b.property.1
      _ = ENNReal.ofReal (D * ‖E h‖) := by
        have hfin : AN06.Hardy.bmoENorm b.val ≠ ∞ := b.property.2.ne
        have hn : ‖E h‖ = (AN06.Hardy.bmoENorm b.val).toReal :=
          (congrArg norm hb).trans (AN06.Hardy.bmoNorm_classOf b)
        rw [hn, ENNReal.ofReal_mul hD.le, ENNReal.ofReal_toReal hfin]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hB := (E.le_opNorm h).trans (mul_le_mul_of_nonneg_right hET (norm_nonneg h))
        calc
          D * ‖E h‖ ≤ D * ((M * endpointConstant T) * ‖h‖) :=
            mul_le_mul_of_nonneg_left hB hD.le
          _ = (D * M) * endpointConstant T * ‖h‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hT) (norm_nonneg h)


private theorem starAtom {d : ℕ} (a : AN06.Hardy.Atom d) :
    AN06.Hardy.IsAtom (star a.val) := by
  obtain ⟨hm, c, r, hr, hs⟩ := (AN06.Hardy.isAtom_iff a.val).1 a.property
  refine (AN06.Hardy.isAtom_iff (star a.val)).2 ⟨?_, c, r, hr, ?_⟩
  · rw [integral_congr_ae (Lp.coeFn_star a.val)]
    change (∫ x, (starRingEnd ℂ) (a.val x)) = 0
    rw [integral_conj, hm, map_zero]
  · filter_upwards [hs, Lp.coeFn_star a.val] with x hx hy
    change (star a.val : L1 d) x = star (a.val x) at hy
    rw [hy, norm_star]
    exact ⟨fun h => by rw [hx.1 h, star_zero], hx.2⟩

theorem hardyConjugation : HardyConjugation := by
  intro d f
  obtain ⟨a, c, hc, hs⟩ :=
    (ExpandedFA.Hardy.AtomicHardySpace.euclidean_sequence_range d (embedding d f)).1 ⟨f, rfl⟩
  let b (j : ℕ) : AN06.Hardy.Atom d := ⟨star (a j).val, starAtom (a j)⟩
  obtain ⟨g, hg, _⟩ := ExpandedFA.Hardy.AtomicHardySpace.sequence_series volume b
    (fun j => star (c j)) (by simpa only [norm_star] using hc)
  have he : Conjugates f g := by
    let J : L1 d →L[ℝ] L1 d := Complex.conjCLE.toContinuousLinearMap.compLpL 1 volume
    have hJ (v : L1 d) : J v = star v := by
      apply Lp.ext
      exact (ContinuousLinearMap.coeFn_compLpL _ v).trans (Lp.coeFn_star v).symm
    have hterm (j : ℕ) : J (c j • (a j).val) = star (c j) • (b j).val := by
      rw [hJ]
      apply Lp.ext
      filter_upwards [Lp.coeFn_star (c j • (a j).val), Lp.coeFn_smul (c j) (a j).val,
        Lp.coeFn_smul (star (c j)) (b j).val, Lp.coeFn_star (a j).val] with x h₁ h₂ h₃ h₄
      change _ = star ((c j • (a j).val : L1 d) x) at h₁
      change _ = c j • (a j).val x at h₂
      change _ = star (c j) • (b j).val x at h₃
      change (b j).val x = star ((a j).val x) at h₄
      rw [h₁, h₂, h₃, h₄, star_smul]
    apply hg.unique
    simpa only [hterm, hJ (embedding d f)] using J.hasSum hs
  exact ⟨g, he, fun g' hg' =>
    (ExpandedFA.Hardy.AtomicHardySpace.embedding_properties volume).1 (hg'.trans he.symm)⟩

theorem sesquilinearPairing : SesquilinearPairing := by
  intro d T A hA
  constructor
  · intro f g hg h2
    have he : (embedding d g : Space d → ℂ) =ᵐ[volume]
        fun x => star (embedding d f x) := hg.symm ▸ Lp.coeFn_star (embedding d f)
    have hv : (star (h2.toLp _) : StandardConvolution.L2 ℂ d) =ᵐ[volume] embedding d g := by
      filter_upwards [Lp.coeFn_star (h2.toLp _), h2.coeFn_toLp, he] with x h₁ h₂ h₃
      exact h₁.trans ((congrArg star h₂).trans h₃.symm)
    have hg2 := (Lp.memLp (star (h2.toLp _))).ae_eq hv
    have hl : hg2.toLp _ = (star (h2.toLp _) : StandardConvolution.L2 ℂ d) :=
      Lp.ext (hg2.coeFn_toLp.trans hv.symm)
    have h := hA g hg2
    change (A g : Space d → ℂ) =ᵐ[volume] transposeValue T.operator (hg2.toLp _) at h
    rw [hl] at h
    change (A g : Space d → ℂ) =ᵐ[volume]
      ((star (T.operator.adjoint (star (star (h2.toLp _)))) : StandardConvolution.L2 ℂ d) : Space d → ℂ) at h
    rw [star_star] at h
    filter_upwards [h, Lp.coeFn_star (A g), Lp.coeFn_star (T.operator.adjoint (h2.toLp _))]
      with x hx hy hz
    change (star (A g) : L1 d) x = star (A g x) at hy
    change (star (T.operator.adjoint (h2.toLp _)) : StandardConvolution.L2 ℂ d) x =
      star (T.operator.adjoint (h2.toLp _) x) at hz
    rw [hy, hx, hz, star_star]
  · intro h f g hg
    rw [← CzBmoEndpoint.transposeFunctional_eq, CzBmoEndpoint.transposeFunctional_apply]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_star (A g)] with x hx
    change (star (A g) : L1 d) x = star (A g x) at hx
    rw [hx, star_star, mul_comm]

abbrev intervalOscillation : IntervalOscillationType :=
  Specs.FourierAN06.Hardy.ConvolutionEndpoints.intervalOscillation

private theorem interval_cube (a z : ℝ) (haz : a < z) :
    ∃ Q : Cube 1, lineIsometry ⁻¹' cubeSet Q = Icc a z := by
  let Q : Cube 1 := (lineIsometry ((a + z) / 2), ⟨z - a, sub_pos.mpr haz⟩)
  refine ⟨Q, Set.ext fun x => ?_⟩
  have hn (y : Space 1) : ‖y‖ = |y (0 : Fin 1)| := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  change (∀ i : Fin 1, |lineIsometry x i - lineIsometry ((a + z) / 2) i| ≤ (z - a) / 2) ↔ _
  rw [Fin.forall_fin_one]
  change |(lineIsometry x - lineIsometry ((a + z) / 2)) (0 : Fin 1)| ≤ (z - a) / 2 ↔ _
  rw [← hn, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_le]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩

theorem intervalOscillation_eq_cube : IntervalOscillationFormula := by
  intro b a z haz
  obtain ⟨Q, hQ⟩ := interval_cube a z haz
  let e := lineIsometry.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have hi {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : Space 1 → Y) :
      (∫ x in Icc a z, g (lineIsometry x)) = ∫ x in cubeSet Q, g x := by
    rw [← hQ]
    exact lineIsometry.measurePreserving.setIntegral_preimage_emb e g _
  have hv : volume.real (Icc a z) = volume.real (cubeSet Q) := by
    rw [← hQ, Measure.real, Measure.real,
      lineIsometry.measurePreserving.measure_preimage
        (AN06.Geometry.isCompact_cubeSet Q).measurableSet.nullMeasurableSet]
  refine ⟨Q, hQ, ?_⟩
  change _ = cubeMeanOscillation b.val Q
  rw [cubeMeanOscillationFormula _ b.property.1]
  change ENNReal.ofReal ((volume.real (Icc a z))⁻¹ *
    ∫ x in Icc a z, ‖b.val (lineIsometry x) -
      (volume.real (Icc a z))⁻¹ • (∫ y in Icc a z, b.val (lineIsometry y))‖) = _
  rw [hv, hi b.val]
  exact congrArg (fun q : ℝ => ENNReal.ofReal ((volume.real (cubeSet Q))⁻¹ * q))
    (hi (fun x => ‖b.val x - FourierAN06.Testing.cubeMean b.val Q‖))


open FourierAN06.Hardy.RealHardyDefinitions
  (Tempered IsAtom IsAtomicExpansion atomicENorm coefficientPSum monomial HasVanishingMoments
    DistributionalSum)

private def AtomOn {d : ℕ} (r : ℝ≥0∞) (Q : Set (Space d)) (a : Space d → ℂ) : Prop :=
  MemLp a r volume ∧ (∀ᵐ x ∂volume, x ∉ Q → a x = 0) ∧ (∫ x, a x) = 0 ∧
    lpNorm a r volume ≤ volume.real Q ^ ((r⁻¹).toReal - 1)

private theorem atomOn_congr {d : ℕ} {r : ℝ≥0∞} {Q : Set (Space d)} {a b : Space d → ℂ}
    (h : a =ᵐ[volume] b) : AtomOn r Q a ↔ AtomOn r Q b := by
  unfold AtomOn
  rw [memLp_congr_ae h, integral_congr_ae h, ← toReal_eLpNorm, ← toReal_eLpNorm,
    eLpNorm_congr_ae h]
  apply and_congr_right
  intro _
  refine and_congr_left' ⟨?_, ?_⟩
  · intro ha
    filter_upwards [h, ha] with x hx hax hxQ
    rw [← hx, hax hxQ]
  · intro hb
    filter_upwards [h, hb] with x hx hbx hxQ
    rw [hx, hbx hxQ]

private theorem cubeAtom_iff {d : ℕ} {r : ℝ≥0∞} (hr : r = 2 ∨ r = ∞) (Q : Cube d)
    (a : Space d → ℂ) : IsAtom 1 r 0 Q a ↔ AtomOn r (cubeSet Q) a := by
  have hm : HasVanishingMoments 0 a ↔ (∫ x, a x) = 0 := by
    have hmon (x : Space d) : monomial (fun _ => 0) x = 1 := by
      change (∏ i, (x i : ℂ) ^ (0 : ℕ)) = 1
      simp
    constructor
    · intro h
      simpa only [hmon, one_mul] using h (fun _ => 0) (by simp)
    · intro h α hα
      have he : α = fun _ => 0 := by
        funext i
        have hi := Finset.single_le_sum (f := α) (fun j _ => Nat.zero_le (α j))
          (Finset.mem_univ i)
        exact Nat.le_zero.mp (hi.trans hα)
      simpa only [he, hmon, one_mul] using h
  have hv : volume (cubeSet Q) ≠ 0 := by
    rw [AN06.Geometry.volume_cubeSet]
    exact pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr Q.2.property)
  have ht : volume (cubeSet Q) ≠ ∞ :=
    (AN06.Geometry.isCompact_cubeSet Q).measure_lt_top.ne
  have hsize (ha : MemLp a r volume) :
      eLpNorm a r volume ≤ volume (cubeSet Q) ^ ((r⁻¹).toReal - 1) ↔
      lpNorm a r volume ≤ volume.real (cubeSet Q) ^ ((r⁻¹).toReal - 1) := by
    change _ ↔ (eLpNorm a r volume).toReal ≤ (volume (cubeSet Q)).toReal ^ _
    rw [ENNReal.toReal_rpow,
      ENNReal.toReal_le_toReal ha.eLpNorm_ne_top (ENNReal.rpow_ne_top_of_ne_zero hv ht)]
  change (_ ∧ _ ∧ _ ∧ _ ∧ HasVanishingMoments 0 a) ↔ _
  unfold AtomOn
  simp only [inv_one, hm]
  exact ⟨fun ⟨_, hs, ha, h, hm⟩ => ⟨ha, hs, hm, (hsize ha).1 h⟩,
    fun ⟨ha, hs, hm, h⟩ => ⟨hr, hs, ha, (hsize ha).2 h, hm⟩⟩

private theorem atomOn_enlarge {d : ℕ} {r : ℝ≥0∞} {Q B : Set (Space d)} {a : Space d → ℂ}
    (h : AtomOn r Q a) (hsub : Q ⊆ B) {D : ℝ} (hD : 0 < D)
    (hvol : volume.real B = D * volume.real Q) :
    AtomOn r B (((D ^ (1 - (r⁻¹).toReal) : ℝ) : ℂ)⁻¹ • a) := by
  let K : ℝ := D ^ (1 - (r⁻¹).toReal)
  have hK : 0 < K := Real.rpow_pos_of_pos hD _
  let k : ℂ := K
  refine ⟨h.1.const_smul k⁻¹, ?_, ?_, ?_⟩
  · filter_upwards [h.2.1] with x hx hxB
    change k⁻¹ • a x = 0
    rw [hx (fun hxQ => hxB (hsub hxQ)), smul_zero]
  · change (∫ x, k⁻¹ • a x) = 0
    rw [integral_smul, h.2.2.1, smul_zero]
  · change lpNorm (k⁻¹ • a) r volume ≤ _
    rw [lpNorm_const_smul]
    change ‖k⁻¹‖ * lpNorm a r volume ≤ _
    rw [norm_inv, Complex.norm_of_nonneg hK.le, hvol,
      Real.mul_rpow hD.le measureReal_nonneg, ← Real.rpow_neg hD.le]
    have hs : -(1 - (r⁻¹).toReal) = (r⁻¹).toReal - 1 := by ring
    change D ^ (-(1 - (r⁻¹).toReal)) * lpNorm a r volume ≤ _
    rw [hs]
    exact mul_le_mul_of_nonneg_left h.2.2.2 (Real.rpow_nonneg hD.le _)

private theorem ballAtomInfinity {d : ℕ} (a : L1 d) :
    AN06.Hardy.IsAtom a ↔ ∃ c : Space d, ∃ t : ℝ, 0 < t ∧ AtomOn ∞ (ball c t) a := by
  rw [AN06.Hardy.isAtom_iff]
  constructor
  · rintro ⟨hm, c, t, ht, ha⟩
    have hsup := ha.mono fun x hx => hx.2
    have hmLp := memLp_top_of_bound (Lp.aestronglyMeasurable a) _ hsup
    refine ⟨c, t, ht, hmLp, ha.mono (fun x hx => hx.1), hm, ?_⟩
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, zero_sub, Real.rpow_neg_one, ← toReal_eLpNorm]
    rw [eLpNorm_exponent_top hmLp.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hsup)).trans_eq
      (ENNReal.toReal_ofReal (inv_nonneg.mpr measureReal_nonneg))
  · rintro ⟨c, t, ht, hmLp, hs, hm, hn⟩
    refine ⟨hm, c, t, ht, ?_⟩
    have hn' : lpNorm a ∞ volume ≤ (volume.real (ball c t))⁻¹ := by simpa only [ENNReal.inv_top, ENNReal.toReal_zero, zero_sub, Real.rpow_neg_one] using hn
    filter_upwards [hs, ae_le_lpNorm_exponent_top hmLp] with x hx hnx
    exact ⟨hx, hnx.trans hn'⟩

private theorem ballAtomTwo {d : ℕ} (a : L1 d) :
    AN06.Hardy.IsTwoAtom a ↔ ∃ c : Space d, ∃ t : ℝ, 0 < t ∧ AtomOn 2 (ball c t) a := by
  change ExpandedFA.Hardy.HardyPAtomsSpec.IsPAtom d 2 a ↔ _
  unfold ExpandedFA.Hardy.HardyPAtomsSpec.IsPAtom AtomOn
  rw [ENNReal.ofReal_ofNat]
  have he : ((2 : ℝ≥0∞)⁻¹).toReal - 1 = 1 / (2 : ℝ) - 1 := by
    rw [ENNReal.toReal_inv]; norm_num
  simp only [he]
  constructor
  · rintro ⟨ha, hzero, c, t, ht, hs, hn⟩
    exact ⟨c, t, ht, ha, hs, hzero, by simpa only [← toReal_eLpNorm] using hn⟩
  · rintro ⟨c, t, ht, ha, hs, hzero, hn⟩
    exact ⟨ha, hzero, c, t, ht, hs, by simpa only [← toReal_eLpNorm] using hn⟩

open private cube_in_ball ball_in_cube from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.CubeBMO

private theorem cubeAtomLift (d : ℕ) (hd : 0 < d) (r : ℝ≥0∞) (hr : r = 2 ∨ r = ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Cube d) (a : Space d → ℂ) (ha : IsAtom 1 r 0 Q a),
      ∃ h : H1 d, embedding d h = (IsAtom.integrable ha).toL1 a ∧ ‖h‖ ≤ C := by
  obtain ⟨M, hM, hTwo⟩ := AN06.Hardy.two_atom_hardy_bound d hd
  let D := (Real.sqrt (d : ℝ) + 1) ^ d * volume.real (ball (0 : Space d) 1)
  have hD : 0 < D := mul_pos (pow_pos (by positivity) _)
    (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top)
  let K : ℝ := D ^ (1 - (r⁻¹).toReal)
  have hK : 0 < K := Real.rpow_pos_of_pos hD _
  let k : ℂ := K
  refine ⟨K * max M 1, mul_pos hK (zero_lt_one.trans_le (le_max_right _ _)), ?_⟩
  intro Q a ha
  obtain ⟨t, ht, hQ, hvol⟩ := cube_in_ball Q
  have hOn := atomOn_enlarge ((cubeAtom_iff hr Q a).1 ha) hQ hD hvol
  let b : L1 d := k⁻¹ • (IsAtom.integrable ha).toL1 a
  have hb : (b : Space d → ℂ) =ᵐ[volume] k⁻¹ • a := by
    filter_upwards [Lp.coeFn_smul k⁻¹ ((IsAtom.integrable ha).toL1 a),
      (IsAtom.integrable ha).coeFn_toL1] with x hx hy
    exact hx.trans (congrArg (fun z : ℂ => k⁻¹ • z) hy)
  have hOn' := (atomOn_congr hb).2 hOn
  have hl : ∃ h : H1 d, embedding d h = b ∧ ‖h‖ ≤ max M 1 := by
    rcases hr with rfl | rfl
    · obtain ⟨h, hh, hn⟩ := hTwo ⟨b, (ballAtomTwo b).2 ⟨Q.1, t, ht, hOn'⟩⟩
      exact ⟨h, hh, hn.trans (le_max_left _ _)⟩
    · let B : AN06.Hardy.Atom d := ⟨b, (ballAtomInfinity b).2 ⟨Q.1, t, ht, hOn'⟩⟩
      exact ⟨ExpandedFA.Hardy.AtomicHardySpace.atomElement volume B,
        ExpandedFA.Hardy.AtomicHardySpace.embedding_atomElement volume B,
        (ExpandedFA.Hardy.AtomicHardySpace.atomElement_norm volume B).trans (le_max_right _ _)⟩
  obtain ⟨h, hh, hn⟩ := hl
  have hk : k ≠ 0 := Complex.ofReal_ne_zero.mpr hK.ne'
  refine ⟨k • h, ?_, ?_⟩
  · rw [map_smul, hh]
    exact smul_inv_smul₀ hk _
  · rw [norm_smul, Complex.norm_of_nonneg hK.le]
    exact mul_le_mul_of_nonneg_left hn hK.le

private theorem ballAtomToCube (d : ℕ) (r : ℝ≥0∞) (hr : r = 2 ∨ r = ∞) :
    ∃ K : ℝ, 0 < K ∧ ∀ a : AN06.Hardy.Atom d,
      ∃ Q : Cube d, IsAtom 1 r 0 Q (((K : ℂ)⁻¹ • a.val : L1 d) : Space d → ℂ) := by
  let D := 4 ^ d / volume.real (ball (0 : Space d) 1)
  have hD : 0 < D := div_pos (by positivity)
    (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top)
  let K : ℝ := D ^ (1 - (r⁻¹).toReal)
  have hK : 0 < K := Real.rpow_pos_of_pos hD _
  refine ⟨K, hK, fun a => ?_⟩
  have hb : ∃ c : Space d, ∃ t : ℝ, 0 < t ∧ AtomOn r (ball c t) a.val := by
    rcases hr with rfl | rfl
    · exact (ballAtomTwo a.val).1
        (ExpandedFA.Hardy.HardyPAtoms.infinityAtoms_are_pAtoms d 2 (by norm_num) a)
    · exact (ballAtomInfinity a.val).1 a.property
  obtain ⟨c, t, ht, hb⟩ := hb
  obtain ⟨Q, hsub, hvol⟩ := ball_in_cube c t ht
  exact ⟨Q, (cubeAtom_iff hr Q _).2 ((atomOn_congr (Lp.coeFn_smul (K : ℂ)⁻¹ a.val)).2
    (atomOn_enlarge hb hsub hD hvol))⟩


private theorem coefficient_sum_one {c : ℕ → ℂ} :
    coefficientPSum 1 c < ∞ ↔ Summable (fun j => ‖c j‖) := by
  change (∑' j, ‖c j‖ₑ ^ (1 : ℝ)) < ∞ ↔ _
  rw [lt_top_iff_ne_top]
  simpa only [ENNReal.rpow_one] using (tsum_enorm_ne_top_iff_summable_norm (f := c))

private theorem coefficient_sum_value {c : ℕ → ℂ} (hc : Summable (fun j => ‖c j‖)) :
    coefficientPSum 1 c = ENNReal.ofReal (∑' j, ‖c j‖) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hc]
  simp [Specs.FourierAN06.Hardy.RealHardyDefinitions.coefficientPSum, ofReal_norm]

private theorem distributionalSum_of_hasSum {d : ℕ} (c : ℕ → ℂ) (a : ℕ → Space d → ℂ)
    (ha : ∀ j, Integrable (a j) volume) {f : L1 d}
    (hs : HasSum (fun j => c j • (ha j).toL1 (a j)) f) :
    DistributionalSum c a (Lp.toTemperedDistribution f) := by
  apply (FourierAN06.Hardy.RealHardyDefinitions.distributionalSum_iff c a ha _).2
  let Q := Lp.toTemperedDistributionCLM ℂ (volume : Measure (Space d)) 1
  have h := (Q.hasSum hs).tendsto_sum_nat
  simpa only [map_smul, Q, Lp.toTemperedDistributionCLM_apply,
    FourierAN06.Hardy.RealHardyDefinitions.ofIntegrable,
    Specs.FourierAN06.Hardy.RealHardyDefinitions.ofIntegrable] using h

theorem cubeAtomicSynthesis : CubeAtomicSynthesis := by
  intro d hd r hr
  obtain ⟨C, hC, hLift⟩ := cubeAtomLift d hd r hr
  refine ⟨C, hC, ?_⟩
  intro c a f hf
  have hf' : FourierAN06.Hardy.RealHardyDefinitions.IsAtomicExpansion 1 r 0 c a f := hf
  choose Q hQ using hf'.1
  let ha (j : ℕ) : Integrable (a j) volume := IsAtom.integrable (hQ j)
  choose u hu hn using fun j => hLift (Q j) (a j) (hQ j)
  have hc := coefficient_sum_one.1 hf'.2.1
  have hb (j : ℕ) : ‖c j • u j‖ ≤ C * ‖c j‖ := by
    rw [norm_smul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hn j) (norm_nonneg _)
  have hsum := (hc.mul_left C).of_norm_bounded hb |>.hasSum
  let h := ∑' j, c j • u j
  have hL : HasSum (fun j => c j • (ha j).toL1 (a j)) (embedding d h) := by
    simpa only [map_smul, hu] using (embedding d).hasSum hsum
  refine ⟨ha, h, hL, ?_, ?_⟩
  · have ht₁ := (FourierAN06.Hardy.RealHardyDefinitions.distributionalSum_iff c a ha _).1
      (distributionalSum_of_hasSum c a ha hL)
    have ht₂ := (FourierAN06.Hardy.RealHardyDefinitions.distributionalSum_iff c a ha _).1 hf'.2.2
    exact tendsto_nhds_unique ht₁ ht₂
  · exact hsum.norm_le_of_bounded
      (by simpa only [tsum_mul_left] using (hc.mul_left C).hasSum) hb

private theorem hardyTempered_injective (d : ℕ) :
    Function.Injective (fun h : H1 d => Lp.toTemperedDistribution (embedding d h)) := by
  apply (show Function.Injective (Lp.toTemperedDistributionCLM ℂ
    (volume : Measure (Space d)) 1) from
      LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot).comp
  exact (ExpandedFA.Hardy.AtomicHardySpace.embedding_properties volume).1

private theorem cubeNorm_le_approx {d : ℕ} {r : ℝ≥0∞}
    {K : ℝ} (hK : 0 < K)
    (hCube : ∀ a : AN06.Hardy.Atom d,
      ∃ Q : Cube d, IsAtom 1 r 0 Q (((K : ℂ)⁻¹ • a.val : L1 d) : Space d → ℂ))
    (h : H1 d) {ε : ℝ} (hε : 0 < ε) :
    atomicENorm 1 r 0 (Lp.toTemperedDistribution (embedding d h)) ≤
      ENNReal.ofReal (K * (‖h‖ + ε)) := by
  obtain ⟨v, hv, hvn⟩ := Submodule.Quotient.norm_mk_lt h hε
  have := ExpandedFA.Hardy.AtomicHardySpace.euclidean_atoms_nonempty d ℂ
  obtain ⟨a, c, hc, hs⟩ := ExpandedFA.Hardy.AtomicHardySpace.coefficient_sequence volume v
  let k : ℂ := K
  let b (j : ℕ) : L1 d := k⁻¹ • (a j).val
  let g (j : ℕ) : Space d → ℂ := b j
  let e (j : ℕ) : ℂ := k * c j
  have hg (j : ℕ) : ∃ Q, IsAtom 1 r 0 Q (g j) := hCube (a j)
  let hb (j : ℕ) : Integrable (g j) volume := L1.integrable_coeFn (b j)
  have heq (j : ℕ) : e j • (hb j).toL1 (g j) = c j • (a j).val := by
    have hLp : (hb j).toL1 (g j) = b j := Lp.toLp_coeFn (b j) _
    have hk : k ≠ 0 := Complex.ofReal_ne_zero.mpr hK.ne'
    rw [hLp]
    change (k * c j) • (k⁻¹ • (a j).val) = _
    rw [mul_comm k, mul_smul, smul_inv_smul₀ hk]
  have hS : HasSum (fun j => e j • (hb j).toL1 (g j)) (embedding d h) := by
    change (ExpandedFA.Hardy.AtomicHardySpaceSpec.KernelValue volume).mkQ v = h at hv
    have hemb : embedding d h = ExpandedFA.Hardy.AtomicHardySpaceSpec.SynthesisValue volume v :=
      (congrArg (embedding d) hv).symm
    simpa only [heq, hemb] using hs
  have he : HasSum (fun j => ‖e j‖) (K * ‖v‖) := by
    simpa only [e, k, norm_mul, Complex.norm_of_nonneg hK.le] using hc.mul_left K
  have hexp : IsAtomicExpansion 1 r 0 e g (Lp.toTemperedDistribution (embedding d h)) :=
    ⟨hg, coefficient_sum_one.2 he.summable, distributionalSum_of_hasSum e g hb hS⟩
  calc
    _ ≤ coefficientPSum 1 e ^ (1 : ℝ)⁻¹ := by
      exact iInf_le_of_le e (iInf_le_of_le g (iInf_le_of_le hexp le_rfl))
    _ = ENNReal.ofReal (K * ‖v‖) := by
      rw [inv_one, ENNReal.rpow_one, coefficient_sum_value he.summable, he.tsum_eq]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hvn.le hK.le)

theorem cubeAtomicEquivalence : CubeAtomicEquivalence := by
  intro d hd r hr
  obtain ⟨K, hK, hCube⟩ := ballAtomToCube d r hr
  obtain ⟨D, hD, hSyn⟩ := cubeAtomicSynthesis d hd r hr
  have upper (h : H1 d) :
      atomicENorm 1 r 0 (Lp.toTemperedDistribution (embedding d h)) ≤ ENNReal.ofReal (K * ‖h‖) := by
    let n := atomicENorm 1 r 0 (Lp.toTemperedDistribution (embedding d h))
    have hfin : n ≠ ∞ :=
      ((cubeNorm_le_approx hK hCube h zero_lt_one).trans_lt ENNReal.ofReal_lt_top).ne
    change n ≤ _
    rw [← ENNReal.ofReal_toReal hfin]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_forall_pos_le_add
    intro ε hε
    have he := cubeNorm_le_approx hK hCube h (div_pos hε hK)
    have he' := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rw [ENNReal.toReal_ofReal (by positivity), mul_add, mul_div_cancel₀ _ hK.ne'] at he'
    exact he'
  refine ⟨K, D, hK, hD, ?_, fun h => ⟨upper h, ?_⟩⟩
  · intro f
    constructor
    · rintro ⟨h, rfl⟩
      exact (upper h).trans_lt ENNReal.ofReal_lt_top
    · intro hf
      change (⨅ (c : ℕ → ℂ) (a : ℕ → Space d → ℂ) (_ : IsAtomicExpansion 1 r 0 c a f),
        coefficientPSum 1 c ^ (1 : ℝ)⁻¹) < ∞ at hf
      simp only [iInf_lt_iff] at hf
      obtain ⟨c, a, h, _⟩ := hf
      obtain ⟨_, u, _, hu, _⟩ := hSyn c a f h
      exact ⟨u, hu⟩
  · change _ ≤ ENNReal.ofReal D * ⨅ (c : ℕ → ℂ) (a : ℕ → Space d → ℂ)
        (_ : IsAtomicExpansion 1 r 0 c a (Lp.toTemperedDistribution (embedding d h))),
          coefficientPSum 1 c ^ (1 : ℝ)⁻¹
    simp only [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_ne_zero_iff.mpr hD) ENNReal.ofReal_ne_top]
    refine le_iInf fun c => le_iInf fun a => le_iInf fun hexp => ?_
    obtain ⟨_, u, _, hu, hUn⟩ := hSyn c a _ hexp
    have he := hardyTempered_injective d hu
    subst u
    have hc := coefficient_sum_one.1 hexp.2.1
    simpa only [inv_one, ENNReal.rpow_one, coefficient_sum_value hc, ← ENNReal.ofReal_mul hD.le]
      using ENNReal.ofReal_le_ofReal hUn


open ExpandedFA.Hardy.AtomicHardySpaceSpec (L1 HardyValue AtomValue IsAtomValue KernelValue SynthesisValue)

private theorem pullbackAtom {X Y : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
    (e : X ≃ᵢ Y) (hμ : MeasurePreserving e μ ν) {a : Lp ℂ 1 ν} (ha : IsAtomValue ν a) :
    IsAtomValue μ (Lp.compMeasurePreserving e hμ a) := by
  let a' := Lp.compMeasurePreserving e hμ a
  obtain ⟨hzero, c, r, hr, hpos, hfin, hs⟩ := ha
  have hpre : e ⁻¹' ball c r = ball (e.symm c) r := e.preimage_ball c r
  have hm : μ (ball (e.symm c) r) = ν (ball c r) := by
    rw [← hpre, hμ.measure_preimage isOpen_ball.measurableSet.nullMeasurableSet]
  have hae : (a' : X → ℂ) =ᵐ[μ] fun x => a (e x) := Lp.coeFn_compMeasurePreserving a hμ
  refine ⟨?_, e.symm c, r, hr, hm ▸ hpos, hm ▸ hfin, ?_⟩
  · rw [integral_congr_ae hae, hμ.integral_comp e.toHomeomorph.isClosedEmbedding.measurableEmbedding,
      hzero]
  · have hreal : μ.real (ball (e.symm c) r) = ν.real (ball c r) :=
      congrArg ENNReal.toReal hm
    filter_upwards [hae, hμ.quasiMeasurePreserving.ae hs] with x hx hy
    rw [hx, hreal]
    exact ⟨fun hn => hy.1 (fun h => hn (hpre ▸ h)), hy.2⟩

private theorem liftAtomMap {X Y : Type} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [Nonempty (AtomValue (𝕜 := ℂ) μ)]
    (P : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 ν)
    (hAtom : ∀ a : AtomValue (𝕜 := ℂ) μ, IsAtomValue ν (P a.val)) :
    ∃ J : HardyValue (𝕜 := ℂ) μ →L[ℂ] HardyValue (𝕜 := ℂ) ν,
      (∀ f, EmbeddingValue ν (J f) = P (EmbeddingValue μ f)) ∧
      ∀ f, ‖J f‖ ≤ ‖f‖ := by
  have liftCoeffs (v : ExpandedFA.Hardy.AtomicHardySpaceSpec.CoefficientsValue (𝕜 := ℂ) μ) :
      ∃ g : HardyValue (𝕜 := ℂ) ν, EmbeddingValue ν g = P (SynthesisValue μ v) ∧
        ‖g‖ ≤ ‖v‖ := by
    obtain ⟨a, c, hc, hs⟩ := ExpandedFA.Hardy.AtomicHardySpace.coefficient_sequence μ v
    let b (j : ℕ) : AtomValue (𝕜 := ℂ) ν := ⟨P (a j).val, hAtom (a j)⟩
    obtain ⟨g, hg, hgn⟩ := ExpandedFA.Hardy.AtomicHardySpace.sequence_series ν b c hc.summable
    refine ⟨g, hg.unique ?_, hgn.trans_eq hc.tsum_eq⟩
    simpa only [map_smul, b] using P.hasSum hs
  have hinj := (ExpandedFA.Hardy.AtomicHardySpace.embedding_properties (𝕜 := ℂ) ν).1
  have hexists (f : HardyValue (𝕜 := ℂ) μ) :
      ∃ g : HardyValue (𝕜 := ℂ) ν, EmbeddingValue ν g = P (EmbeddingValue μ f) ∧ ‖g‖ ≤ ‖f‖ := by
    obtain ⟨v, hv⟩ := (KernelValue (𝕜 := ℂ) μ).mkQ_surjective f
    obtain ⟨g, hg, _⟩ := liftCoeffs v
    have h₁ : EmbeddingValue ν g = P (EmbeddingValue μ f) := by
      rw [← hv]
      exact hg
    refine ⟨g, h₁, le_of_forall_pos_le_add fun ε hε => ?_⟩
    obtain ⟨w, hw, hwn⟩ := Submodule.Quotient.norm_mk_lt f hε
    change (KernelValue μ).mkQ w = f at hw
    obtain ⟨g', hg', hgn⟩ := liftCoeffs w
    have h₂ : EmbeddingValue ν g' = P (EmbeddingValue μ f) := by
      rw [← hw]
      exact hg'
    rw [hinj (h₁.trans h₂.symm)]
    exact hgn.trans hwn.le
  choose J hJ hJn using hexists
  let L : HardyValue (𝕜 := ℂ) μ →ₗ[ℂ] HardyValue (𝕜 := ℂ) ν := {
    toFun := J
    map_add' x y := hinj (by rw [map_add, hJ, hJ, hJ, map_add, map_add])
    map_smul' k x := hinj (by
      change EmbeddingValue ν (J (k • x)) = EmbeddingValue ν (k • J x)
      rw [map_smul, hJ, hJ, map_smul, map_smul]) }
  exact ⟨L.mkContinuous 1 (fun f => by rw [one_mul]; exact hJn f), hJ, hJn⟩

theorem lineAtomTransport : LineAtomTransport := by
  constructor
  · intro a ha
    exact pullbackAtom lineIsometry.symm.toIsometryEquiv lineIsometry.symm.measurePreserving ha
  · intro a ha
    exact pullbackAtom lineIsometry.toIsometryEquiv lineIsometry.measurePreserving ha

theorem lineHardyTransport : LineHardyTransport := by
  let μ : Measure ℝ := volume
  let ν : Measure (Space 1) := volume
  have : Nonempty (AtomValue (𝕜 := ℂ) μ) := by
    refine ⟨⟨0, ?_⟩⟩
    have h0 := Lp.coeFn_zero ℂ 1 μ
    refine ⟨by rw [integral_congr_ae h0]; simp, 0, 1, zero_lt_one,
      (measure_ball_pos μ 0 zero_lt_one).ne', measure_ball_ne_top, ?_⟩
    filter_upwards [h0] with x hx
    change (0 : LineLp ℂ 1) x = 0 at hx
    rw [hx, norm_zero]
    exact ⟨fun _ => rfl, inv_nonneg.mpr measureReal_nonneg⟩
  have := ExpandedFA.Hardy.AtomicHardySpace.euclidean_atoms_nonempty 1 ℂ
  let P : LineLp ℂ 1 →L[ℂ] L1 1 :=
    (Lp.compMeasurePreservingₗᵢ ℂ lineIsometry.symm lineIsometry.symm.measurePreserving).toContinuousLinearMap
  let Q : L1 1 →L[ℂ] LineLp ℂ 1 :=
    (Lp.compMeasurePreservingₗᵢ ℂ lineIsometry lineIsometry.measurePreserving).toContinuousLinearMap
  obtain ⟨J, hJ, hJn⟩ := liftAtomMap μ ν P fun a => lineAtomTransport.1 a.val a.property
  obtain ⟨K, hK, hKn⟩ := liftAtomMap ν μ Q fun a => lineAtomTransport.2 a.val a.property
  have hLeft (f : LineHardy) : K (J f) = f := by
    apply (ExpandedFA.Hardy.AtomicHardySpace.embedding_properties μ).1
    rw [hK, hJ]
    exact coordinate_transport.2.1 ℂ 1 _
  have hRight (f : H1 1) : J (K f) = f := by
    apply (ExpandedFA.Hardy.AtomicHardySpace.embedding_properties ν).1
    rw [hJ, hK]
    exact coordinate_transport.2.2 ℂ 1 _
  let JE : LineHardy ≃ₗᵢ[ℂ] H1 1 :=
    { toLinearEquiv := { J.toLinearMap with
        invFun := K
        left_inv := hLeft
        right_inv := hRight }
      norm_map' := fun f => by
        change ‖J f‖ = ‖f‖
        apply le_antisymm (hJn f)
        calc
          ‖f‖ = ‖K (J f)‖ := congrArg norm (hLeft f).symm
          _ ≤ ‖J f‖ := hKn (J f) }
  exact ⟨JE, hJ⟩

private theorem lineHardyAction_of_bounds {T : Operator 1} {C : ℝ}
    {U : H1 1 →L[ℂ] H1 1} (hU : HardyBounds C T U)
    (hL : ∀ f : ComplexL2, fromEuclidean 2 (T.operator (toEuclidean 2 f)) = complexHilbert f) :
    LineHardyAction U C T := by
  obtain ⟨J, hJ⟩ := lineHardyTransport
  let V := J.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (U.comp J.toContinuousLinearEquiv.toContinuousLinearMap)
  have hV (f : LineHardy) : J (V f) = U (J f) := J.apply_symm_apply _
  have hEm (f : LineHardy) :
      lineEmbedding (V f) = fromEuclidean 1 (embedding 1 (U (J f))) := by
    rw [← hV, hJ]
    exact (coordinate_transport.2.1 ℂ 1 _).symm
  have hn (f : LineHardy) : ‖V f‖ = ‖U (J f)‖ := J.symm.norm_map _
  refine ⟨J, hJ, V, hV, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg U).trans hU.1)
    intro f
    rw [hn, ← J.norm_map f]
    exact (U.le_opNorm _).trans (mul_le_mul_of_nonneg_right hU.1 (norm_nonneg _))
  · apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg ((embedding 1).comp U)).trans hU.2.1)
    intro f
    change ‖lineEmbedding (V f)‖ ≤ _
    rw [hEm, show ‖fromEuclidean 1 (embedding 1 (U (J f)))‖ = ‖embedding 1 (U (J f))‖
      from Lp.norm_compMeasurePreserving _ _, ← J.norm_map f]
    exact ((embedding 1).comp U |>.le_opNorm (J f)).trans
      (mul_le_mul_of_nonneg_right hU.2.1 (norm_nonneg _))
  · intro f h2
    have ht : (embedding 1 (J f) : Space 1 → ℂ) =ᵐ[volume]
        fun x => lineEmbedding f (lineIsometry.symm x) := by
      rw [hJ]
      exact Lp.coeFn_compMeasurePreserving _ _
    have hm := h2.comp_measurePreserving lineIsometry.symm.measurePreserving
    have h2E := hm.ae_eq ht.symm
    have hl : h2E.toLp _ = toEuclidean 2 (h2.toLp _) :=
      (MemLp.toLp_congr _ _ ht).trans (Lp.toLp_compMeasurePreserving _ _).symm
    have hAe := hU.2.2 (J f) h2E
    change (embedding 1 (U (J f)) : Space 1 → ℂ) =ᵐ[volume] T.operator (h2E.toLp _) at hAe
    rw [hl] at hAe
    have hback := Lp.coeFn_compMeasurePreserving (T.operator (toEuclidean 2 (h2.toLp _)))
      lineIsometry.measurePreserving
    change (fromEuclidean 2 (T.operator (toEuclidean 2 (h2.toLp _))) : ℝ → ℂ) =ᵐ[volume] _ at hback
    rw [hL] at hback
    rw [hEm]
    have hb := Lp.coeFn_compMeasurePreserving (embedding 1 (U (J f)))
      lineIsometry.measurePreserving
    filter_upwards [hb, lineIsometry.measurePreserving.quasiMeasurePreserving.ae hAe, hback]
      with x h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃.symm)

private theorem lineBMOTransposition_of_bounds {T : Operator 1} {C : ℝ}
    {A : H1 1 →L[ℂ] L1 1} {E : Linfty 1 ℂ →L[ℂ] BMO 1}
    {F : LineLp ℂ ∞ →L[ℂ] BMO 1} (hE : BMOTransposition C T A E)
    (hF : ∀ h, F h = E (toEuclidean ∞ h)) : LineBMOTransposition A F := by
  classical
  intro J hJ h g hg
  rw [hF] at hg
  obtain ⟨hr, hi, _⟩ := hE.2.2.2.2.1 (toEuclidean ∞ h) g hg
  let emb := lineIsometry.toHomeomorph.isClosedEmbedding.measurableEmbedding
  constructor
  · intro f
    rw [hi, ← lineIsometry.measurePreserving.integral_comp emb]
    have hp := Lp.coeFn_compMeasurePreserving (A (J f)) lineIsometry.measurePreserving
    have hq := lineIsometry.measurePreserving.quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving h lineIsometry.symm.measurePreserving)
    apply integral_congr_ae
    filter_upwards [hp, hq] with x hx hy
    change fromEuclidean 1 (A (J f)) x = A (J f) (lineIsometry x) at hx
    change toEuclidean ∞ h (lineIsometry x) = h (lineIsometry.symm (lineIsometry x)) at hy
    rw [hx, hy, lineIsometry.symm_apply_apply]
  · intro s c f hf
    let P : LineLp ℂ 1 →L[ℂ] L1 1 :=
      (Lp.compMeasurePreservingₗᵢ ℂ lineIsometry.symm lineIsometry.symm.measurePreserving).toContinuousLinearMap
    let t : LineAtom ↪ AN06.Hardy.Atom 1 :=
      ⟨fun a => ⟨P a.val, lineAtomTransport.1 a.val a.property⟩, fun a b hab =>
        Subtype.ext (by
          have he : P a.val = P b.val := congrArg Subtype.val hab
          calc
            a.val = fromEuclidean 1 (P a.val) := (coordinate_transport.2.1 ℂ 1 a.val).symm
            _ = fromEuclidean 1 (P b.val) := congrArg (fromEuclidean 1) he
            _ = b.val := coordinate_transport.2.1 ℂ 1 b.val)⟩
    let k := Function.extend t c (fun _ => 0)
    have hsum : embedding 1 (J f) = ∑ b ∈ s.map t, k b • b.val := by
      rw [Finset.sum_map]
      have hk (a : LineAtom) : k (t a) = c a :=
        t.injective.extend_apply c _ a
      simp only [hk]
      rw [hJ]
      change P (lineEmbedding f) = ∑ a ∈ s, c a • P a.val
      rw [hf, map_sum]
      simp only [map_smul]
    obtain ⟨hInt, hPair⟩ := hr (s.map t) k (J f) hsum
    have hfi : (embedding 1 (J f) : Space 1 → ℂ) =ᵐ[volume]
        fun x => lineEmbedding f (lineIsometry.symm x) := by
      rw [hJ]
      exact Lp.coeFn_compMeasurePreserving _ _
    have he : (fun x => embedding 1 (J f) x * g.val x) ∘ lineIsometry =ᵐ[volume]
        fun x => lineEmbedding f x * g.val (lineIsometry x) := by
      filter_upwards [lineIsometry.measurePreserving.quasiMeasurePreserving.ae hfi] with x hx
      change embedding 1 (J f) (lineIsometry x) = lineEmbedding f (lineIsometry.symm (lineIsometry x)) at hx
      simp only [Function.comp_apply, hx, lineIsometry.symm_apply_apply]
    refine ⟨((lineIsometry.measurePreserving.integrable_comp_emb emb).2 hInt).congr he, ?_⟩
    rw [hPair, ← lineIsometry.measurePreserving.integral_comp emb]
    exact integral_congr_ae he

theorem hilbertEndpoint : Specs.FourierAN06.Hardy.ConvolutionEndpoints.HilbertEndpoint := by
  obtain ⟨T, hk, hd, hL⟩ := standard_realizations.1
  obtain ⟨C₁, hC₁, hU⟩ := hardyEndpoint 1 one_pos
  obtain ⟨C₂, hC₂, hE⟩ := bmoEndpoint 1 one_pos
  obtain ⟨U, hU⟩ := hU T
  obtain ⟨A, E, hE⟩ := hE T
  let C := max C₁ C₂
  let K := C₂ * endpointConstant T + 1
  have hT : 0 ≤ endpointConstant T := (norm_nonneg A).trans hE.2.1
  have hSize : 0 ≤ operatorSize T := CzHardyInvariance.operatorSize_nonneg T
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  have hK : 0 < K := by dsimp [K]; positivity
  let F := E.comp (CzBmoEndpoint.lineToEuclideanLinfty (𝕜 := ℂ))
  have hF (h : LineLp ℂ ∞) : F h = E (toEuclidean ∞ h) := rfl
  have hUC : HardyBounds C T U :=
    ⟨hU.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hSize), hU.2⟩
  refine ⟨C, K, hC, hK, T, hk, hd, hL, U, A, E, F, hUC, ?_, hF, ?_, ?_, ?_,
    lineHardyAction_of_bounds hUC hL, lineBMOTransposition_of_bounds hE hF⟩
  · refine ⟨hE.1, hE.2.1, hE.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hT),
      hE.2.2.2.1, ?_, hE.2.2.2.2.2⟩
    intro h b hb
    obtain ⟨hr, hf, hs⟩ := hE.2.2.2.2.1 h b hb
    exact ⟨hr, hf, hs.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hT)
        (norm_nonneg h)))⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC.le hT)
    intro h
    rw [hF]
    exact (E.le_opNorm _).trans (by
      rw [show ‖toEuclidean ∞ h‖ = ‖h‖ from Lp.norm_compMeasurePreserving _ _]
      exact mul_le_mul_of_nonneg_right
        (hE.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hT)) (norm_nonneg h))
  · intro h h2
    have ht : (toEuclidean ∞ h : Space 1 → ℂ) =ᵐ[volume]
        fun x => h (lineIsometry.symm x) := Lp.coeFn_compMeasurePreserving _ _
    have hm := h2.comp_measurePreserving lineIsometry.symm.measurePreserving
    have h2E := hm.ae_eq ht.symm
    have hl : h2E.toLp _ = toEuclidean 2 (h2.toLp _) :=
      (MemLp.toLp_congr _ _ ht).trans (Lp.toLp_compMeasurePreserving _ _).symm
    obtain ⟨b, hb, c, hc⟩ := hE.2.2.2.2.2.1 (toEuclidean ∞ h) h2E
    refine ⟨b, c, hb, ?_⟩
    rw [hl] at hc
    have hback := Lp.coeFn_compMeasurePreserving (T.operator (toEuclidean 2 (h2.toLp _)))
      lineIsometry.measurePreserving
    change (fromEuclidean 2 (T.operator (toEuclidean 2 (h2.toLp _))) : ℝ → ℂ) =ᵐ[volume] _ at hback
    rw [hL] at hback
    filter_upwards [lineIsometry.measurePreserving.quasiMeasurePreserving.ae hc, hback]
      with x hx hy
    exact hx.trans (congrArg (· + c) hy.symm)
  · intro h b hb
    refine ⟨(locallyIntegrable_map_homeomorph lineIsometry.toHomeomorph).1 ?_, ?_⟩
    · change LocallyIntegrable b.val (Measure.map lineIsometry volume)
      rw [lineIsometry.measurePreserving.map_eq]
      exact b.property.1
    intro a z haz
    obtain ⟨Q, _, hQ⟩ := intervalOscillation_eq_cube b a z haz
    have hB := (hE.2.2.2.2.1 (toEuclidean ∞ h) b (by simpa only [hF] using hb)).2.2
    change cubeBMOENorm b.val ≤ _ at hB
    have hn : ‖toEuclidean ∞ h‖ = ‖h‖ := Lp.norm_compMeasurePreserving _ _
    rw [hn] at hB
    have hmain := hQ.trans_le ((cubeMeanOscillation_le_cubeBMOENorm _ _).trans hB)
    have hP : 0 ≤ C₂ * endpointConstant T * ‖h‖ := by positivity
    have hle := (ENNReal.ofReal_le_ofReal_iff hP).1 hmain
    exact hle.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg h))


end FourierAN06.Hardy.ConvolutionEndpoints
