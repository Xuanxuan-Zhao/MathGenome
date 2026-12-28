import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.SobolevRestriction
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Sobolev

noncomputable section
open TopologicalSpace MeasureTheory VariationalNotes.Sobolev P102.U4
open scoped ENNReal
namespace FourVolumeAnalysis.AN17.SobolevRestriction

section
variable {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ ν : Measure X} (h : ν ≤ μ) {q : ℝ≥0∞} [Fact (1 ≤ q)]

def restrictLp : Lp E q μ →L[ℝ] Lp E q ν := by
  let R := fun u : Lp E q μ => ((Lp.memLp u).mono_measure h).toLp u
  have e (u : Lp E q μ) : R u =ᵐ[ν] u := MemLp.coeFn_toLp _
  let L : Lp E q μ →ₗ[ℝ] Lp E q ν :=
    { toFun := R
      map_add' := by
        intro u v
        apply Lp.ext
        exact (e _).trans (((Lp.coeFn_add u v).filter_mono (ae_mono h)).trans
          (((e u).add (e v)).symm.trans (Lp.coeFn_add _ _).symm))
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [e (c • u), (Lp.coeFn_smul c u).filter_mono (ae_mono h),
          e u, Lp.coeFn_smul c (R u)] with x hx hy hz hw
        exact hx.trans (hy.trans ((congrArg (c • ·) hz.symm).trans hw.symm)) }
  refine L.mkContinuous 1 fun u => ?_
  change ‖R u‖ ≤ _
  unfold R
  rw [one_mul, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_ne_top (eLpNorm_mono_measure _ h)

theorem restrictLp_ae (u : Lp E q μ) : restrictLp h u =ᵐ[ν] u :=
  ((Lp.memLp u).mono_measure h).coeFn_toLp
end

variable {d m : ℕ} {Ω V : Opens (Domain d)} (h : V ≤ Ω) (p : Exponent)

private theorem measure_le (h : V ≤ Ω) : domainMeasure V ≤ domainMeasure Ω :=
  Measure.restrict_mono h le_rfl

private def extendTest (h : V ≤ Ω) (φ : TestSpace ℝ V) : TestSpace ℝ Ω :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans h⟩

private theorem pairing_restrict {ι : Type} [Fintype ι] (i : ι)
    (u : Lp (EuclideanSpace ℝ ι) p.ennreal (domainMeasure Ω)) (φ : TestSpace ℝ V) :
    lpTestPairing V p.ennreal φ (coordinateLp V p i (restrictLp (measure_le h) u)) =
    lpTestPairing Ω p.ennreal (extendTest h φ) (coordinateLp Ω p i u) := by
  rw [lpTestPairing_eq_integral, lpTestPairing_eq_integral]
  let f := fun x => (coordinateLp Ω p i u) x * φ x
  have hf (x) (hx : x ∉ V) : f x = 0 := by
    exact (congrArg ((coordinateLp Ω p i u) x * ·) (show φ x = 0 from φ.zero_on_compl hx)).trans
      (mul_zero _)
  calc
    _ = ∫ x in V, f x := by
      apply integral_congr_ae
      filter_upwards [coordinateLp_ae V p i (restrictLp (measure_le h) u),
        restrictLp_ae (measure_le h) u,
        (coordinateLp_ae Ω p i u).filter_mono (ae_mono (measure_le h))] with x hx hy hz
      unfold f
      rw [hx, hy, hz]
    _ = ∫ x, f x := setIntegral_eq_integral_of_forall_compl_eq_zero hf
    _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
      (s := (Ω : Set (Domain d))) (f := f) (fun x hx => hf x (fun hv => hx (h hv)))).symm

private def restrictFields (h : V ≤ Ω) (m : ℕ) (p : Exponent) :
    W1p Ω m p →L[ℝ] GraphAmbient V m p :=
  (WithLp.prodContinuousLinearEquiv p.ennreal ℝ (ValueLp V m p)
    (GradientLp V m p)).symm.toContinuousLinearMap.comp
      (((restrictLp (measure_le h)).comp (value Ω m p)).prod
        ((restrictLp (measure_le h)).comp (gradient Ω m p)))

private theorem restrictFields_mem (u : W1p Ω m p) :
    restrictFields h m p u ∈ weakDerivativeGraph V m p := by
  have hu := u.property
  simp only [weakDerivativeGraph, Submodule.mem_iInf, LinearMap.mem_ker] at hu ⊢
  intro i j φ
  change lpTestPairing V p.ennreal φ
      (coordinateLp V p (i,j) (restrictLp (measure_le h) (gradient Ω m p u))) +
    lpTestPairing V p.ennreal (testPartialWord V [j] φ)
      (coordinateLp V p i (restrictLp (measure_le h) (value Ω m p u))) = 0
  rw [pairing_restrict h p (i,j), pairing_restrict h p i]
  exact hu i j (extendTest h φ)

/-- Restriction of the entire first-order graph to an open subset. -/
def restriction (h : V ≤ Ω) (m : ℕ) (p : Exponent) : W1p Ω m p →L[ℝ] W1p V m p :=
  (restrictFields h m p).codRestrict _ (restrictFields_mem h p)

theorem exists_restriction : Spec.Restriction := by
  intro d m Ω V h p
  exact ⟨restriction h m p, fun u => restrictLp_ae (measure_le h) (value Ω m p u),
    fun u => restrictLp_ae (measure_le h) (gradient Ω m p u),
    (WeakSpace.map (restriction h m p)).continuous⟩

end FourVolumeAnalysis.AN17.SobolevRestriction
