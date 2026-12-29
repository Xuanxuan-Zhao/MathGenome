import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.D01_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.ZonalAverage
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.D01_03

open MeasureTheory Polynomial Specs.JointExpansions.AN13
namespace JointExpansions.AN16.Funk

attribute [local instance] arcProb

theorem average_harmonic (l : ℕ) (f : S → ℂ) (hf : f ∈ sphericalHarmonics l) (z : S) :
    average f z = Complex.ofReal ((legendre l).eval 0) * f z := by
  obtain ⟨w⟩ := nonempty_of_isProbabilityMeasure (arc z)
  have hw : inner ℝ z.val (includePoint z w).val = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.val.property
  obtain ⟨g, _, _, hg, h⟩ := zonalAverage l f hf z
  have hr : (0 : ℝ)^2 + 1^2 = 1 := by norm_num
  have he : latitude z 0 1 hr = includePoint z := by
    funext x
    apply Subtype.ext
    simp [latitude, includePoint]
  specialize h 0 1 hr (includePoint z w) hw
  rw [he, hg, zonal, hw, eval_mul, eval_C] at h
  change average f z = f z * ((legendre l).map (algebraMap ℝ ℂ)).eval
    (algebraMap ℝ ℂ 0) at h
  rw [eval_map_apply, mul_comm] at h
  exact h

theorem funkMultipliers : Expected.funkMultipliers := by
  obtain ⟨F, hn, ha, hav, _⟩ := operator
  have diag (l) (u : H) (hu : u ∈ harmonicL2 l) :
      F u = Complex.ofReal ((legendre l).eval 0) • u := by
    obtain ⟨f, hf, he⟩ := hu
    have hm := MemLp.ae_eq he (Lp.memLp u)
    have hu' : hm.toLp f = u := Lp.ext (hm.coeFn_toLp.trans he.symm)
    have hF := (hav f hm).2
    rw [hu'] at hF
    apply Lp.ext
    refine hF.trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul _ u).symm)
    filter_upwards [he] with z hz
    rw [Pi.smul_apply, hz, smul_eq_mul, average_harmonic l f hf]
  refine ⟨legendreNormalized, legendreOddZero, legendreEvenZero, average_harmonic,
    F, hn, ha, hav, diag, ?_⟩
  obtain ⟨_, _, _, h, hs⟩ := sphericalHarmonicExpansion
  intro u
  let v := fun l => (h.linearIsometryEquiv u l).val
  have hv : ∀ l, v l ∈ harmonicL2 l := fun l => (h.linearIsometryEquiv u l).property
  have sum : HasSum v u := (hs u).1
  refine ⟨v, hv, sum, ?_⟩
  rw [show (fun l => Complex.ofReal ((legendre l).eval 0) • v l) = F ∘ v from
    funext fun l => (diag l _ (hv l)).symm]
  exact sum.mapL F

end JointExpansions.AN16.Funk
