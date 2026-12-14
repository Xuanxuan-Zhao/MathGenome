import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0504
import MathGenome.Internal.RiemannianGeometry01.Geo0701.WeakHarmonic
import MathGenome.Internal.RiemannianGeometry01.Geo0701.WeakStrictMinimum
import MathGenome.Internal.RiemannianGeometry01.Geo0701.WeakGradient

set_option autoImplicit false

namespace Geo0701.C0504

open TopologicalSpace MeasureTheory
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData
open Geo0701.WeakLaplacianSpec

universe u

theorem weak_harmonic_regularity : C0504Spec.weak_harmonic_regularityType.{u} :=
  WeakHarmonic.regularity

private theorem distributionDerivative_sub_const {n : ℕ} (Ω : P201Specs.Domain n)
    (F : P201Specs.Space n → ℝ) (i : Fin n) (a : ℝ)
    (hF : LocallyIntegrableOn F Ω volume)
    (ha : LocallyIntegrableOn (fun _ : P201Specs.Space n => a) Ω volume)
    (hzero : P201Specs.distributionDerivative ({i} : P201Specs.MultiIndex n)
      (P201Specs.regularDistribution Ω (fun _ => a)) =
      P201Specs.regularDistribution Ω (fun _ => (0 : ℝ))) :
    P201Specs.distributionDerivative ({i} : P201Specs.MultiIndex n)
      (P201Specs.regularDistribution Ω (F - fun _ => a)) =
    P201Specs.distributionDerivative ({i} : P201Specs.MultiIndex n)
      (P201Specs.regularDistribution Ω F) := by
  have he : P201Specs.regularDistribution Ω (F - fun _ => a) =
      P201Specs.regularDistribution Ω F - P201Specs.regularDistribution Ω (fun _ => a) :=
    P201.Heat.regularDistribution_sub hF ha
  rw [he]
  ext φ
  simp only [P102.U4.distributionPartial_singleton_apply, sub_apply, neg_sub]
  have hz := congrArg (fun T : P201Specs.Distribution ℝ Ω => T φ) hzero
  simp only [P102.U4.distributionPartial_singleton_apply] at hz
  have hreg : P201Specs.regularDistribution Ω (fun _ : P201Specs.Space n => (0 : ℝ)) φ = 0 := by
    rw [P102.U4.regular_pairing n ℝ Ω _ locallyIntegrableOn_zero]
    simp only [zero_mul, integral_zero]
  rw [hreg, neg_eq_zero] at hz
  rw [hz, zero_sub]

private theorem isWeakGradient_sub_const
    {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : RiemannianMetric S} {U : Opens M} {f : M → ℝ} (a : ℝ)
    {G : ∀ x : M, TangentSpace S x} (hG : isWeakGradient g U f G) :
    isWeakGradient g U (fun x => f x - a) G := by
  intro c
  let Ω := chartDomain c U
  let F : P201Specs.Space n → ℝ := fun y => f ((chart c).symm y)
  obtain ⟨hF, hcomponents⟩ := hG c
  obtain ⟨ha, hconstant⟩ := (WeakGradient.constants g U a).1 c
  refine ⟨hF.sub ha, fun i => ?_⟩
  obtain ⟨hcomp, hcov, hderiv⟩ := hcomponents i
  refine ⟨hcomp, hcov, ?_⟩
  have hzero : P201Specs.distributionDerivative ({i} : P201Specs.MultiIndex n)
      (P201Specs.regularDistribution Ω (fun _ => a)) =
      P201Specs.regularDistribution Ω (fun _ => (0 : ℝ)) := by
    simpa only [map_zero, LinearMap.zero_apply] using (hconstant i).2.2
  exact (distributionDerivative_sub_const Ω F i a hF ha hzero).trans hderiv

private theorem weakLaplacianLE_sub_const
    {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : RiemannianMetric S} {U : Opens M} {f h : M → ℝ} (a : ℝ)
    (hΔ : weakLaplacianLE g U f h) :
    weakLaplacianLE g U (fun x => f x - a) h := by
  obtain ⟨hh, G, hG, htests⟩ := hΔ
  exact ⟨hh, G, isWeakGradient_sub_const a hG, htests⟩

theorem strong_minimum_principle : C0504Spec.strong_minimum_principleType.{u} := by
  intro n M _ _ S _ g U f hU hf hΔ z hz hmin
  let v : M → ℝ := fun x => f x - f z
  have hv : locallyLipschitz g U v := by
    intro p hp
    obtain ⟨V, hpV, hVU, K, hK⟩ := hf p hp
    refine ⟨V, hpV, hVU, K, fun x hx y hy => ?_⟩
    simpa only [v, sub_sub_sub_cancel_right] using hK x hx y hy
  have hvΔ : weakLaplacianLE g U v 0 := weakLaplacianLE_sub_const (f z) hΔ
  have hnonneg : ∀ x ∈ U, 0 ≤ v x := fun x hx => sub_nonneg.mpr (hmin x hx)
  have hvz : v z = 0 := sub_self _
  intro x hx
  exact sub_eq_zero.mp ((WeakStrictMinimum.zeroSet g U v hv hvΔ hnonneg).2 hU z hz hvz x hx)

end Geo0701.C0504
