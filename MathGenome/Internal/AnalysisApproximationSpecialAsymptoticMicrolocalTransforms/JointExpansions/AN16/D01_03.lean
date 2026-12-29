import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.D01_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.HarmonicConvergence

noncomputable section
open MeasureTheory Set JointExpansions.AN19
open scoped ContDiff ComplexConjugate
namespace JointExpansions.AN16
open SphereCalculus

namespace HarmonicExpansion

local instance : IsProbabilityMeasure sphereAreaProb := area.2

private abbrev Smooth (f : Direction 3 → ℂ) :=
  ContDiffOn ℝ ∞ (radialExtension f) {0}ᶜ

private lemma negLapSmooth {f} (hf : Smooth f) : Smooth (-sphereLaplacian f) := by
  have h : ContDiffOn ℝ ∞ (fun y => ∑ j : Fin 3,
      radialExtension (rotationDeriv j (rotationDeriv j f)) y) {0}ᶜ :=
    ContDiffOn.sum fun j _ => rotation_smooth j _ (rotation_smooth j _ hf)
  apply h.neg.congr
  intro y hy
  have hn : y ≠ 0 := hy
  simp [radialExtension, hn, sumSquares f hf]

private def pair (f g : Direction 3 → ℂ) := ∫ x, f x * conj (g x) ∂sphereAreaProb

private lemma green {f g} (hf : Smooth f) (hg : Smooth g) :
    pair (-sphereLaplacian f) g =
      ∑ j, pair (rotationDeriv j f) (rotationDeriv j g) := by
  have e (j) : pair (rotationDeriv j f) (rotationDeriv j g) =
      -pair (rotationDeriv j (rotationDeriv j f)) g := by
    apply neg_eq_iff_eq_neg.mp
    exact (skew j _ _ (rotation_smooth j f hf) hg).symm
  simp_rw [e, pair]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum, ← integral_neg]
  · apply integral_congr_ae
    filter_upwards with x
    rw [← Finset.sum_mul, ← sumSquares f hf, Pi.neg_apply, neg_mul]
  · intro j _
    exact ((continuous_sphere _ (rotation_smooth j _ (rotation_smooth j f hf))).mul
      (continuous_sphere _ hg).star).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

private lemma swap (f g) : conj (pair f g) = pair g f := by
  simp [pair, ← integral_conj, mul_comm]

private lemma eigenPair {f g} (hf : Smooth f) {l} (hg : g ∈ sphericalHarmonics l) :
    pair (-sphereLaplacian f) g = ((l : ℂ)*(l+1)) * pair f g := by
  have hs := harmonic_smooth l g hg
  have he : pair (-sphereLaplacian g) f = ((l : ℂ)*(l+1)) * pair g f := by
    unfold pair
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [Pi.neg_apply, eigenvalue l g hg]
    ring
  rw [green hs hf] at he
  have hc := congrArg (starRingEnd ℂ) he
  rw [green hf hs]
  simpa only [map_sum, swap, map_mul, map_natCast, map_add, map_one] using hc

variable (h : IsHilbertSum ℂ (fun l => harmonicL2 l) (fun l => (harmonicL2 l).subtypeₗᵢ))

private lemma componentPair {l} (a : harmonicL2 l) {u : SphereL2} {f g}
    (hu : ⇑u =ᵐ[sphereAreaProb] f) (ha : ⇑a.val =ᵐ[sphereAreaProb] g) :
    inner ℂ a (h.linearIsometryEquiv u l) = pair f g := by
  rw [← lp.inner_single_left (𝕜 := ℂ) l a (h.linearIsometryEquiv u), ← h.linearIsometryEquiv.symm.inner_map_map,
    h.linearIsometryEquiv_symm_apply_single, LinearIsometryEquiv.symm_apply_apply]
  change inner ℂ a.val u = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,ha] with x hx hy
  rw [RCLike.inner_apply,hx,hy]

set_option maxHeartbeats 800000 in
private lemma rapid (N : ℕ) {u : SphereL2} {f} (hu : ⇑u =ᵐ[sphereAreaProb] f)
    (hf : Smooth f) :
    ∃ C : ℝ, ∀ l : ℕ, ((l : ℝ)+1)^N * ‖(h.linearIsometryEquiv u l).val‖ ≤ C := by
  have bound (v : SphereL2) (l : ℕ) : ‖h.linearIsometryEquiv v l‖ ≤ ‖v‖ :=
    (lp.norm_apply_le_norm (by norm_num) _ _).trans_eq (h.linearIsometryEquiv.norm_map v)
  induction N generalizing u f with
  | zero =>
    exact ⟨‖u‖, fun l => by rw [pow_zero, one_mul]; exact bound u l⟩
  | succ N ih =>
    have hs := negLapSmooth hf
    let F : C(Direction 3, ℂ) := ⟨_, continuous_sphere _ hs⟩
    let v : SphereL2 := ContinuousMap.toLp 2 sphereAreaProb ℂ F
    have hv : ⇑v =ᵐ[sphereAreaProb] -sphereLaplacian f :=
      ContinuousMap.coeFn_toLp (μ := sphereAreaProb) (p := 2) (𝕜 := ℂ) F
    obtain ⟨C,hC⟩ := ih hv hs
    refine ⟨max ‖u‖ C, fun l => ?_⟩
    by_cases hl : l = 0
    · subst l
      simp only [Nat.cast_zero, zero_add, one_pow, one_mul]
      exact (bound u 0).trans (le_max_left ..)
    have proj : h.linearIsometryEquiv v l =
        ((l : ℂ)*(l+1)) • h.linearIsometryEquiv u l := by
      apply ext_inner_left ℂ
      intro a
      obtain ⟨g,hg,ha⟩ := a.property
      rw [inner_smul_right a (h.linearIsometryEquiv u l) ((l : ℂ)*(l+1)), componentPair h a hv ha, componentPair h a hu ha, eigenPair hf hg]
    apply le_trans _ (le_max_right _ _)
    apply le_trans _ (hC l)
    change _ ≤ _ * ‖h.linearIsometryEquiv v l‖
    rw [proj, norm_smul ((l : ℂ)*(l+1)) (h.linearIsometryEquiv u l), show ((l : ℂ)*(l+1)) = ↑((l : ℝ)*(l+1)) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_succ, mul_assoc]
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) hl') (norm_nonneg _)) (by positivity)

end HarmonicExpansion

theorem sphericalHarmonicExpansion : Expected.sphericalHarmonicExpansion := by
  have h : IsHilbertSum ℂ (fun l => harmonicL2 l) (fun l => (harmonicL2 l).subtypeₗᵢ) :=
    HarmonicBasis.total
  refine ⟨HarmonicAlgebra.harmonicDimension, HarmonicBasis.dimension, eigenvalue, h, ?_⟩
  intro u v rapid
  have hs : HasSum v u := by
    have hs := h.hasSum_linearIsometryEquiv_symm (h.linearIsometryEquiv u)
    rw [LinearIsometryEquiv.symm_apply_apply] at hs
    exact hs
  refine ⟨hs, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨f,hu,hf⟩ N
    exact HarmonicExpansion.rapid h N hu hf
  · intro hr
    let f := fun l => (HarmonicBasis.equiv l).symm (h.linearIsometryEquiv u l)
    obtain ⟨F,w,hw,hF,hsm,_⟩ := harmonicConvergence (fun l => (f l).val) v
      (fun l => (f l).property) (fun l => HarmonicBasis.representative _) hr
    obtain rfl := hw.unique hs
    exact ⟨F,hF,hsm⟩
  · intro hr f hf hv
    obtain ⟨F,w,hw,hF,hsm,hrot,hchart⟩ := harmonicConvergence f v hf hv hr
    obtain rfl := hw.unique hs
    exact ⟨F,hF,hsm,(hrot []).2,hchart⟩

end JointExpansions.AN16
