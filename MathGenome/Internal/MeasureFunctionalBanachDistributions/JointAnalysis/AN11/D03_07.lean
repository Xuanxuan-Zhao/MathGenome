import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D03_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.DiracObstruction
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PullbackLimit
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C02_06
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_05
noncomputable section
open P102.U4 TopologicalSpace Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace
namespace JointAnalysis.AN11
open private cutoff_agrees from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PullbackLimit


theorem hypersurfaceRestriction_conditional (hp : Expected.noncharacteristicPullback) :
    Expected.hypersurfaceRestriction := by
  intro m d W U i u hi hs hn
  have hnc : ∀ x ∈ W, ∀ η, (i x, η) ∈ Expected.wavefrontSetValue u →
      (fderiv ℝ i x).adjoint η ≠ 0 := by
    intro x hx η hη he
    apply hn x hx η hη.2.1 _ hη
    intro v
    rw [← ContinuousLinearMap.adjoint_inner_left, he, inner_zero_left]
  obtain ⟨w,hw,huniq,_⟩ := hp i u hi hs hnc
  exact ⟨w, hw, huniq⟩

theorem restrictionObstruction_conditional : Expected.restrictionObstruction := by
  refine ⟨diracWavefront, diracSquares, ?_⟩
  intro m d hmd i x hx
  obtain ⟨η,hw,he⟩ := diracConormal hmd i x hx
  refine ⟨η, hw.2.1, ?_, hw⟩
  intro v
  rw [← ContinuousLinearMap.adjoint_inner_left, he, inner_zero_left]

variable {m d : ℕ} {W Z X Y : Opens (Space m)} {U : Opens (Space d)}

private lemma regular_pairing_whole {f : Space m → ℂ} (hf : ContDiffOn ℝ ∞ f X)
    (φ : TestSpace ℂ X) :
    regularDistribution X f φ = ∫ x, f x * φ x := by
  rw [regularDistribution, TestFunction.integralAgainstBilinCLM_eq_integral
    (hf.continuousOn.locallyIntegrableOn X.isOpen.measurableSet)]
  change (∫ x, φ x * f x) = _
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

private lemma smooth_transport (i j : Space m → Space d)
    (hi : ContDiffOn ℝ ∞ i X)
    (g : SmoothChart X Y) (he : EqOn j (i ∘ g.toFun) Y)
    (T : Submersion.Operator Y X) (ht : Submersion.Extends Y X g.toFun T)
    (A : TestSpace ℂ Y →L[ℂ] TestSpace ℂ X) (ha : ∀ u, T u = u.comp A)
    (f : Space d → ℂ) (hf : ContDiff ℝ ∞ f) (φ : TestSpace ℂ Y) :
    (∫ x, f (i x) * A φ x) = ∫ x, f (j x) * φ x := by
  have hfi := hf.comp_contDiffOn hi
  have h := ht.1 (f ∘ i) hfi
  rw [ha] at h
  change (∫ x, (f ∘ i) x * A φ x) = _
  rw [← regular_pairing_whole hfi (A φ)]
  change ((regularDistribution X (f ∘ i)).comp A) φ = _
  rw [h, regular_pairing_whole (hfi.comp g.smooth g.mapsTo)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Y
  · rw [he hx]
    rfl
  · simp [φ.zero_on_compl hx]

private lemma unitMass (d : ℕ) : ∃ ρ : WholeTests d ℂ, (∫ z, ρ z) = 1 := by
  let β : ContDiffBump (0 : Space d) := ⟨1, 2, by norm_num, by norm_num⟩
  let r : RealKernel d := ⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed,
    Set.subset_univ _⟩
  refine ⟨complexKernel r, ?_⟩
  change (∫ z, (↑(β.normed volume z) : ℂ)) = 1
  rw [integral_complex_ofReal, β.integral_normed, Complex.ofReal_one]

theorem restrictionOverlap_conditional : Expected.restrictionOverlap := by
  intro m d W Z X Y U i j u w z hi hsi hj hsj hw hz hx hy g he
  obtain ⟨T,A,ht,_,hgraph,ha⟩ := Submersion.diffeomorphisms m Y X g
  refine ⟨A,hgraph,?_⟩
  apply ContinuousLinearMap.ext
  intro φ
  let ψ := zeroExtension ℂ hx (A φ)
  let θ := zeroExtension ℂ hy φ
  have ci := (show IsCompact (tsupport ψ) from ψ.hasCompactSupport).image_of_continuousOn
    (hsi.continuousOn.mono ψ.tsupport_subset)
  have cj := (show IsCompact (tsupport θ) from θ.hasCompactSupport).image_of_continuousOn
    (hsj.continuousOn.mono θ.tsupport_subset)
  obtain ⟨a,ha'⟩ := Push.bump (𝕜 := ℂ) (U := U) (ci.union cj)
    (union_subset (hi.mono_left ψ.tsupport_subset).image_subset
      (hj.mono_left θ.tsupport_subset).image_subset)
  obtain ⟨ρ,hρ⟩ := unitMass d
  have hc := (localize_spec u a).1
  have li := hw ψ (localize u a) hc
    (cutoff_agrees u a fun y hy' => ha' y (Or.inl hy')) ρ hρ
  have lj := hz θ (localize u a) hc
    (cutoff_agrees u a fun y hy' => ha' y (Or.inr hy')) ρ hρ
  change z θ = w ψ
  apply tendsto_nhds_unique lj
  apply li.congr'
  filter_upwards with ε
  simp [ψ, θ, zeroExtension, TestFunction.monoCLM_apply, hx, hy]
  exact smooth_transport i j (hsi.mono hx) g he T ht A ha _
    (Conv.kernelConvolution (localize u a) (Mollification.scaledKernel ρ ε)).1 φ

end JointAnalysis.AN11

theorem _root_.«JointAnalysis».«AN11».«hypersurfaceRestriction» : _root_.«JointAnalysis».«AN11».«Expected».«hypersurfaceRestriction» :=
  @_root_.«JointAnalysis».«AN11».«hypersurfaceRestriction_conditional» (@_root_.«JointAnalysis».«AN11».«noncharacteristicPullback»)
theorem _root_.«JointAnalysis».«AN11».«restrictionObstruction» : _root_.«JointAnalysis».«AN11».«Expected».«restrictionObstruction» :=
  @_root_.«JointAnalysis».«AN11».«restrictionObstruction_conditional»
theorem _root_.«JointAnalysis».«AN11».«restrictionOverlap» : _root_.«JointAnalysis».«AN11».«Expected».«restrictionOverlap» :=
  @_root_.«JointAnalysis».«AN11».«restrictionOverlap_conditional»
