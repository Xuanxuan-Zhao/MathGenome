import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Euclidean
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Oscillation.CurvedPhaseData

/-! Interfaces for the curved phase, graph extension, and spatial multiplier. -/

open MeasureTheory Set InnerProductSpace
open scoped ContDiff

namespace AN06.Oscillation

noncomputable section

open AN06.Fourier

abbrev hessian : Specs.AN06.Oscillation.hessianType := @Specs.AN06.Oscillation.hessian
abbrev HasDefiniteHessian : Specs.AN06.Oscillation.hasDefiniteHessianType := @Specs.AN06.Oscillation.HasDefiniteHessian
abbrev CurvedPhase : Specs.AN06.Oscillation.curvedPhaseType := @Specs.AN06.Oscillation.CurvedPhase
abbrev SmoothCompactAmplitude : Specs.AN06.Oscillation.smoothCompactAmplitudeType := @Specs.AN06.Oscillation.SmoothCompactAmplitude
abbrev translatedPhase : Specs.AN06.Oscillation.translatedPhaseType := @Specs.AN06.Oscillation.translatedPhase
abbrev translatedGradient : Specs.AN06.Oscillation.translatedGradientType := @Specs.AN06.Oscillation.translatedGradient
abbrev oscillatoryIntegral : Specs.AN06.Oscillation.oscillatoryIntegralType := @Specs.AN06.Oscillation.oscillatoryIntegral
abbrev PatchL2 : Specs.AN06.Oscillation.patchL2Type := @Specs.AN06.Oscillation.PatchL2
abbrev Spacetime : Specs.AN06.Oscillation.spacetimeType := Specs.AN06.Oscillation.Spacetime
abbrev spacetimeVolume : Specs.AN06.Oscillation.spacetimeVolumeType := Specs.AN06.Oscillation.spacetimeVolume
abbrev spacetimeIsometry : Specs.AN06.Oscillation.spacetimeIsometryType := Specs.AN06.Oscillation.spacetimeIsometry
abbrev spacetimeCoordinates : Specs.AN06.Oscillation.spacetimeCoordinatesType := Specs.AN06.Oscillation.spacetimeCoordinates
abbrev graphIntegrand : Specs.AN06.Oscillation.graphIntegrandType := @Specs.AN06.Oscillation.graphIntegrand
abbrev graphExtension : Specs.AN06.Oscillation.graphExtensionType := @Specs.AN06.Oscillation.graphExtension
abbrev graphSymbol : Specs.AN06.Oscillation.graphSymbolType := @Specs.AN06.Oscillation.graphSymbol
abbrev spatialMultiplier : Specs.AN06.Oscillation.spatialMultiplierType := @Specs.AN06.Oscillation.spatialMultiplier

variable {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ}

theorem translatedGradient_hasGradientWithinAt {ξ : Euclidean d}
    (hφ : DifferentiableWithinAt ℝ φ U ξ) (v : Euclidean d) :
    HasGradientWithinAt (translatedPhase φ v) (translatedGradient U φ v ξ) U ξ := by
  have hv : HasFDerivWithinAt (fun y => dot v y) (toDual ℝ (Euclidean d) v) U ξ :=
    (toDual ℝ (Euclidean d) v).hasFDerivAt.hasFDerivWithinAt
  rw [hasGradientWithinAt_iff_hasFDerivWithinAt]
  change HasFDerivWithinAt (φ + fun y => dot v y)
    (toDual ℝ (Euclidean d) (gradientWithin φ U ξ + v)) U ξ
  rw [map_add, toDual_gradientWithin]
  exact hφ.hasFDerivWithinAt.add hv

theorem smoothCompactAmplitude_contDiff {a : Euclidean d → ℂ} (hU : IsOpen U)
    (ha : SmoothCompactAmplitude U a) : ContDiff ℝ ∞ a := by
  apply contDiff_iff_contDiffAt.mpr
  intro ξ
  by_cases hξ : ξ ∈ U
  · exact (ha.1 ξ hξ).contDiffAt (hU.mem_nhds hξ)
  · have hsupport : ξ ∉ tsupport a := fun h => hξ (ha.2.2 h)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds hsupport] with y hy
    exact image_eq_zero_of_notMem_tsupport hy

theorem spacetimeCoordinates_apply (d : ℕ) (y : Euclidean (d + 1)) :
    spacetimeCoordinates d y = (y 0, WithLp.toLp 2 (fun j : Fin d => y j.succ)) := by
  let e : Fin 1 ⊕ Fin d ≃ Fin (d + 1) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 1 d))
  let b := OrthonormalBasis.singleton (Fin 1) ℝ
  change (b.repr.symm (WithLp.toLp 2 fun i => y (e (.inl i))),
    WithLp.toLp 2 fun j => y (e (.inr j))) = _
  refine Prod.ext ?_ ?_
  · have hb (z : Euclidean 1) : b.repr.symm z = z 0 := by
      have heq := congrArg (fun w : Euclidean 1 => w 0) (b.repr.apply_symm_apply z)
      change (OrthonormalBasis.singleton (Fin 1) ℝ).repr (b.repr.symm z) 0 = z 0 at heq
      rwa [OrthonormalBasis.singleton_repr] at heq
    rw [hb]
    rfl
  · apply congrArg (WithLp.toLp 2)
    funext j
    apply congrArg y
    apply Fin.ext
    simp [e, finSumFinEquiv]

theorem spacetimeCoordinates_measurePreserving (d : ℕ) :
    MeasurePreserving (spacetimeCoordinates d) volume (spacetimeVolume d) :=
  (WithLp.volume_preserving_ofLp (U := ℝ) (V := Euclidean d)).comp
    (spacetimeIsometry d).measurePreserving

private theorem amplitude_mul_integrable {χ h : Euclidean d → ℂ}
    (hU : IsOpen U) (hχ : SmoothCompactAmplitude U χ)
    (hh : MemLp h 2 ((volume : Measure (Euclidean d)).restrict U)) :
    IntegrableOn (fun ξ => χ ξ * h ξ) U volume := by
  have hχ₂ : MemLp χ 2 ((volume : Measure (Euclidean d)).restrict U) :=
    (smoothCompactAmplitude_contDiff hU hχ).continuous.memLp_of_hasCompactSupport hχ.2.1
  exact hχ₂.integrable_mul hh

theorem graphExtension_integrable {χ h : Euclidean d → ℂ}
    (hU : IsOpen U) (hφ : ContinuousOn φ U) (hχ : SmoothCompactAmplitude U χ)
    (hh : MemLp h 2 ((volume : Measure (Euclidean d)).restrict U)) (p : Spacetime d) :
    IntegrableOn (graphIntegrand φ χ h p) U volume := by
  let phase : Euclidean d → ℂ := fun ξ =>
    Complex.exp ((2 * Real.pi * (dot p.2 ξ + p.1 * φ ξ) : ℝ) * Complex.I)
  have hdot : ContinuousOn (fun ξ => dot p.2 ξ) U :=
    ((toDual ℝ (Euclidean d) p.2).continuous).continuousOn
  have hphase : ContinuousOn phase U := by dsimp [phase]; fun_prop
  exact (amplitude_mul_integrable hU hχ hh).bdd_mul
    (hphase.aestronglyMeasurable hU.measurableSet)
    (Filter.Eventually.of_forall fun ξ => (Complex.norm_exp_ofReal_mul_I _).le)

theorem graphExtension_congr (φ : Euclidean d → ℝ) (χ h k : Euclidean d → ℂ)
    (heq : h =ᵐ[(volume : Measure (Euclidean d)).restrict U] k) (p : Spacetime d) :
    (∫ ξ in U, graphIntegrand φ χ h p ξ ∂volume) =
      ∫ ξ in U, graphIntegrand φ χ k p ξ ∂volume := by
  apply integral_congr_ae
  filter_upwards [heq] with ξ hξ
  simp only [graphIntegrand, Specs.AN06.Oscillation.graphIntegrand, hξ]

theorem graphExtension_continuous {χ : Euclidean d → ℂ}
    (hU : IsOpen U) (hφ : ContinuousOn φ U) (hχ : SmoothCompactAmplitude U χ)
    (h : PatchL2 U) : Continuous (graphExtension U φ χ h) := by
  change Continuous (fun p => ∫ ξ in U, graphIntegrand φ χ h p ξ ∂volume)
  apply continuous_of_dominated (bound := fun ξ => ‖χ ξ * h ξ‖)
  · exact fun p => (graphExtension_integrable hU hφ hχ (Lp.memLp h) p).aestronglyMeasurable
  · intro p
    filter_upwards [] with ξ
    dsimp only [graphIntegrand, Specs.AN06.Oscillation.graphIntegrand]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · exact (amplitude_mul_integrable hU hχ (Lp.memLp h)).norm
  · filter_upwards [] with ξ
    have hdot : Continuous (fun p : Spacetime d => dot p.2 ξ) := by
      exact (continuous_snd : Continuous (Prod.snd : ℝ × Euclidean d → Euclidean d)).inner
        (𝕜 := ℝ) continuous_const
    dsimp [graphIntegrand, Specs.AN06.Oscillation.graphIntegrand]
    fun_prop

theorem spatialMultiplier_fourier_ae {χ : Euclidean d → ℂ}
    (hU : IsOpen U) (hφ : ContinuousOn φ U) (hχ : SmoothCompactAmplitude U χ)
    (t : ℝ) (g : L2 d) :
    (l2Fourier d (spatialMultiplier hU hφ hχ t g) : Euclidean d → ℂ) =ᵐ[volume]
      fun ξ => graphSymbol U φ χ t ξ * l2Fourier d g ξ := by
  simp only [spatialMultiplier, Specs.AN06.Oscillation.spatialMultiplier, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.holderL_apply_apply]
  refine (ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.mul ℂ ℂ) _ _).trans ?_
  filter_upwards [MemLp.coeFn_toLp (f := graphSymbol U φ χ t) _] with ξ hξ
  rw [ContinuousLinearMap.mul_apply', hξ]

end

end AN06.Oscillation
