import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.MeyerPairing
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.WaveletCoefficients

noncomputable section
open MeasureTheory Specs.AN06.Fourier FourierAN06.Meyer.Spec
open Specs.FourierAN06.Scales
namespace JointExpansions.AN13.MeyerPairing

variable {d : ℕ}

private abbrev inc (f : RealL2 d) : EuclideanL2 d := Complex.ofRealCLM.compLp f
private abbrev proj (f : EuclideanL2 d) : RealL2 d := Complex.reCLM.compLp f

private lemma retract (f : RealL2 d) : proj (inc f) = f := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLp (inc f), Complex.ofRealCLM.coeFn_compLp f]
    with x h k
  exact h.trans (congrArg Complex.re k)

private lemma inner_inc (f g : RealL2 d) :
    inner ℂ (inc f) (inc g) = ↑(inner ℝ f g) := by
  rw [L2.inner_def, L2.inner_def]
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := volume) (f := fun x => inner ℝ (f x) (g x)))
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f, Complex.ofRealCLM.coeFn_compLp g]
    with x h k
  simp [inc, h, k]

private lemma real_basis {ι : Type} (B : HilbertBasis ι ℂ (EuclideanL2 d))
    (v : ι → RealL2 d) (hv : ∀ i, inc (v i) = B i) :
    ∃ R : HilbertBasis ι ℝ (RealL2 d), ∀ i, inc (R i) = B i := by
  classical
  have ho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    apply Complex.ofReal_injective
    rw [← inner_inc, hv, hv, orthonormal_iff_ite.mp B.orthonormal]
    split <;> simp
  have hs : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    have hz : inc f = 0 := by
      apply B.repr.injective
      apply lp.ext
      funext i
      have h : inner ℝ (v i) f = 0 :=
        Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_range_self i)) hf
      rw [B.repr_apply_apply, ← hv, inner_inc, h, map_zero]
      simp
    rw [Submodule.mem_bot, ← retract f, hz]
    exact map_zero (Complex.reCLM.compLpL 2 volume)
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot ho hs, ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact hv

private lemma project_smul (a : ℂ) (f : RealL2 d) :
    proj (a • inc f) = a.re • f := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLp (a • inc f), Lp.coeFn_smul a (inc f),
    Complex.ofRealCLM.coeFn_compLp f, Lp.coeFn_smul a.re f] with x h k l m
  rw [h, k, Pi.smul_apply, show inc f x = _ from l, m]
  simp [Complex.mul_re]

private lemma contract (f : RealL2 d) (g : EuclideanL2 d) :
    ‖f - proj g‖ ≤ ‖inc f - g‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub f (proj g), Lp.coeFn_sub (inc f) g,
    Complex.reCLM.coeFn_compLp g, Complex.ofRealCLM.coeFn_compLp f] with x h k l m
  rw [h, k, Pi.sub_apply, Pi.sub_apply, show proj g x = _ from l, show inc f x = _ from m]
  simpa using Complex.abs_re_le_norm ((f x : ℂ) - g x)

theorem pairing : pairingType := by
  intro d hd
  obtain ⟨φ, ψ, W, hw, hall⟩ := FourierAN06.Meyer.existsMeyerSystem
  obtain ⟨U, V, h⟩ := hall d hd
  obtain ⟨B, h₀, h₁⟩ := h.inhomogeneous_basis
  have hb : ∀ i, B i = (inhomogeneousWavelet U i).toLp 2
    | .inl k => h₀ k
    | .inr (j, ε, k) => h₁ j ε k
  have hr := FourierAN06.Scales.inhomogeneousWavelet_real h
  have hv (i) : inc (proj (B i)) = B i := by
    rw [hb]
    let w := inhomogeneousWavelet U i
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (proj (w.toLp 2)),
      Complex.reCLM.coeFn_compLp (w.toLp 2), w.coeFn_toLp 2 volume] with x h₁ h₂ h₃
    rw [h₁, proj, h₂, h₃]
    exact Complex.ext rfl (hr i x).symm
  obtain ⟨R, hR⟩ := real_basis B (fun i => proj (B i)) hv
  refine ⟨inferInstance, φ, ψ, W, U, V, B, R, hw, h, hr, hb, hR, ?_, ?_, ?_⟩
  · intro f i
    rw [inhomogeneousCoefficients, Lp.toTemperedDistribution_apply, B.repr_apply_apply,
      hb, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(inhomogeneousWavelet U i).coeFn_toLp 2 volume] with x hx
    rw [hx, RCLike.inner_apply', Complex.conj_eq_iff_im.mpr (hr i x)]
    simp [mul_comm]
  · intro f i
    rw [B.repr_apply_apply, R.repr_apply_apply, ← hR]
    exact inner_inc _ _
  · intro f s a
    have hp : proj (∑ i ∈ s, a i • B i) = ∑ i ∈ s, (a i).re • R i := by
      change (Complex.reCLM.compLpL 2 volume) _ = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hR]
      exact project_smul _ _
    exact ⟨hp, by rw [← hp]; exact contract _ _⟩

end JointExpansions.AN13.MeyerPairing
