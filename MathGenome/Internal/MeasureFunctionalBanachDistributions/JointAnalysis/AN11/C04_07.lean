import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_07
import MathGenome.Internal.FourierSobolev.P102.Sobolev.GagliardoNirenberg
import MathGenome.Internal.FourierSobolev.P102.Sobolev.TrudingerMoser
import MathGenome.Internal.FourierSobolev.P102.U4.MeyersSerrin

noncomputable section
open MeasureTheory TopologicalSpace P102.U4 P102.Sobolev
open scoped ENNReal NNReal Distributions
namespace JointAnalysis.AN11

open GagliardoNirenberg in
theorem firstOrderInterpolation : Expected.FirstOrderInterpolation := by
  intro 𝕜 _ d hd p r q inst hp hr hrf hq a ha casesA he
  rcases casesA with ⟨hpd, ha1⟩ | ⟨rfl, hd2, ha1⟩ | ⟨hdp, _⟩ | ⟨rfl, rfl, ha1⟩
  · lift p to ℝ≥0 using hp.ne
    have h1 : 1 ≤ p := by exact_mod_cast inst.out
    have h2 : p < d := by exact_mod_cast hpd
    have h3 : (1 : ℕ) < d := by exact_mod_cast (h1.trans_lt h2)
    exact subcritical_conditional Extension.lipschitz_ambient_density
      Extension.lipschitz_extension subcritical_lipschitz subcritical_whole subcritical_zero
      𝕜 d h3 p h1 h2 r q hr hq a ha ha1 he
  · rw [ENNReal.toReal_natCast, sub_self, mul_zero, zero_add] at he
    have hrp := ENNReal.toReal_pos (zero_lt_one.trans_le hr).ne' hrf.ne
    have hpos : 0 < q.toReal⁻¹ := he.symm ▸ mul_pos (sub_pos.mpr ha1) (inv_pos.mpr hrp)
    have hqp := inv_pos.mp hpos
    have hqt := (ENNReal.toReal_pos_iff.mp hqp).2
    apply critical 𝕜 d hd2 r q hr _ hqt.ne a
    · simpa [Scaling] using he
    apply (ENNReal.toReal_le_toReal hrf.ne hqt.ne).mp
    apply (inv_le_inv₀ hqp hrp).mp
    rw [he]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  · exact supercritical 𝕜 d hd p hdp r q hr hq hrf.ne a ha he
  · exact one_dimension 𝕜 r q hr hq a ha ha1 he

private lemma partial_cast {d : ℕ} {Ω : Opens (Space d)} (𝕜 : Type) [RCLike 𝕜]
    (φ : TestSpace ℝ Ω) (l : List (Fin d)) :
    partialWord (RCLike.ofRealCLM (K := 𝕜) ∘ φ) l =
      RCLike.ofRealCLM (K := 𝕜) ∘ partialWord φ l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [partialWord, ih]
    rw [fderiv_comp x (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).differentiableAt
      ((partialWord_contDiff φ.contDiff l).differentiable (by simp) x),
      ContinuousLinearMap.fderiv]
    rfl

/-- Scalar inclusion commutes with all weak derivatives on the test closure. -/
private lemma lift_zero {d m : ℕ} {Ω : Opens (Space d)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (𝕜 : Type) [RCLike 𝕜] (u : SobolevZero ℝ Ω m p) :
    ∃ v : SobolevZero 𝕜 Ω m p, ∀ i : SobolevIndex d m,
      ∀ᵐ x ∂volume.restrict (Ω : Set (Space d)),
        ‖sobolevDerivative v.val i x‖ = ‖sobolevDerivative u.val i x‖ := by
  let L : ℝ →L[ℝ] 𝕜 := RCLike.ofRealCLM
  let F : P102.U4.Sobolev ℝ Ω m p → SobolevTuple 𝕜 Ω m p :=
    fun w => WithLp.toLp 1 (fun i => L.compLp (sobolevDerivative w i))
  have hc : Continuous F := by
    apply (PiLp.continuous_toLp 1 _).comp
    apply continuous_pi
    intro i
    exact (L.compLpL p (volume.restrict (Ω : Set (Space d)))).continuous.comp
      ((PiLp.continuous_apply 1 _ i).comp continuous_subtype_val)
  have hg : IsClosed (sobolevSubmodule 𝕜 Ω m p : Set (SobolevTuple 𝕜 Ω m p)) := by
    have he : (sobolevSubmodule 𝕜 Ω m p : Set _) = Set.range (fun w : P102.U4.Sobolev 𝕜 Ω m p => w.val) := by
      ext x
      exact ⟨fun h => ⟨⟨x,h⟩, rfl⟩, by rintro ⟨w,rfl⟩; exact w.property⟩
    rw [he]
    exact sobolev_tuple_image_closed (𝕜 := 𝕜) Ω m p
  have hz : IsClosed (sobolevZeroSubmodule 𝕜 Ω m p : Set (P102.U4.Sobolev 𝕜 Ω m p)) := by
    rw [zeroExtension_closure Ω m p]
    exact isClosed_closure
  have hmem : F u.val ∈ Subtype.val '' (sobolevZeroSubmodule 𝕜 Ω m p :
      Set (P102.U4.Sobolev 𝕜 Ω m p)) := by
    have hu := u.property
    change u.val ∈ (sobolevZeroSubmodule ℝ Ω m p : Set _) at hu
    rw [zeroExtension_closure Ω m p] at hu
    refine closure_minimal ?_ ((hg.isClosedMap_subtype_val _ hz).preimage hc) hu
    rintro w ⟨φ, hφ⟩
    let ψ : TestSpace 𝕜 Ω := TestFunction.postcompCLM L φ
    obtain ⟨v, hv⟩ := zeroExtension_smoothInclusion Ω m p ψ
    refine ⟨v, ?_, ?_⟩
    · rw [zeroExtension_closure Ω m p]
      exact subset_closure ⟨ψ, hv⟩
    apply PiLp.ext
    intro i
    apply Lp.ext
    change (sobolevDerivative v i : Space d → 𝕜) =ᵐ[_] L.compLp (sobolevDerivative w i)
    filter_upwards [test_representsSobolevOn ψ v hv i, test_representsSobolevOn φ w hφ i,
      L.coeFn_compLp (sobolevDerivative w i)] with x hx hy hz'
    rw [hx, hz', hy]
    exact congrFun (partial_cast 𝕜 φ (i.val.sort (· ≤ ·))) x
  obtain ⟨v, hv, he⟩ := hmem
  refine ⟨⟨v, hv⟩, fun i => ?_⟩
  change ∀ᵐ x ∂_, ‖v.val i x‖ = _
  rw [he]
  filter_upwards [L.coeFn_compLp (sobolevDerivative u.val i)] with x hx
  change ‖L.compLp (sobolevDerivative u.val i) x‖ = _
  rw [hx]
  exact RCLike.norm_ofReal _

open TrudingerMoser in
theorem criticalIntegrability : Expected.CriticalIntegrability := by
  intro 𝕜 _ d hd
  let : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩
  intro Ω hne hb α
  constructor
  · intro hfin
    by_contra! h
    have hsharp := trudinger_moser_sharpness d hd Ω hne hb α h
    apply (not_le_of_gt hfin)
    rw [← hsharp]
    refine iSup_le fun u => iSup_le fun hu => ?_
    obtain ⟨v, hv⟩ := lift_zero 𝕜 u
    have hgrad : eLpNorm (TrudingerMoser.weakGradient v.val) (d : ℝ≥0∞)
        (volume.restrict (Ω : Set (Space d))) ≤ 1 := by
      apply le_trans _ hu
      apply le_of_eq
      apply eLpNorm_congr_norm_ae (weakGradient_aestronglyMeasurable Ω _ _)
        (weakGradient_aestronglyMeasurable Ω _ _)
      filter_upwards [ae_all_iff.mpr (fun j => hv (firstSobolevIndex j))] with x hx
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (hx j))
    refine le_iSup_of_le v (le_iSup_of_le hgrad (le_of_eq ?_))
    apply lintegral_congr_ae
    filter_upwards [hv (zeroSobolevIndex d 1)] with x hx
    change ‖sobolevUnderlying v.val x‖ = ‖sobolevUnderlying u.val x‖ at hx
    simp only [hx]
  · intro hα
    obtain ⟨C, _, hC⟩ := trudinger_moser_bound d hd
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C))
      (hb.measure_lt_top (μ := volume)))
    refine iSup_le fun u => iSup_le fun hu => le_trans ?_ (hC 𝕜 Ω hne hb u hu)
    apply lintegral_mono
    intro x
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hα (Real.rpow_nonneg (norm_nonneg _) _)))

end JointAnalysis.AN11
