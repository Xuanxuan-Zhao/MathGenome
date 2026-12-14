import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.EllipticBootstrap
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.DifferentiatedEquation
import MathGenome.Internal.RiemannianGeometry01.Geo0701.SobolevDerivatives
import MathGenome.Internal.LinearPDE.P201.Elliptic.InteriorH2
import MathGenome.Internal.LinearPDE.P201.Elliptic.Neumann
import Mathlib.Analysis.Calculus.ContDiff.RCLike

import MathGenome.Internal.RiemannianGeometry01.Geo0701.DifferentiatedEquation
noncomputable section

namespace Geo0701.EllipticBootstrap

open Set MeasureTheory P201Specs P201Specs.InteriorH2
open scoped ContDiff InnerProductSpace

theorem localWeakEquationOfWeakEquation_conditional :
    Spec.localWeakEquationOfWeakEquation := by
  intro n Ω A u heq
  constructor
  · intro V hV
    obtain ⟨v, hv⟩ := P201.Neumann.exists_restriction Ω V (subset_closure.trans hV.2) u
    exact ⟨v, hv.1.symm⟩
  · intro V hV v hv φ
    have hVΩ : V ≤ Ω := subset_closure.trans hV.2
    obtain ⟨w, hw⟩ := P201.Neumann.exists_restriction Ω V hVΩ u
    have hvw : v = w := by
      apply (hToW ℝ V 1).injective
      apply P102.U4.sobolevUnderlying_injective
      exact Lp.ext (hv.trans hw.1)
    subst v
    have hg := P201.Neumann.restrictsTo_gradient Ω V hVΩ u w hw
    let ψ : Test ℝ Ω := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hVΩ⟩
    have hψ : (ψ : Space n → ℝ) = φ := rfl
    have hzero (x : Space n) (hx : x ∉ (V : Set (Space n))) : gradient φ x = 0 := by
      have hxs : x ∉ tsupport (φ : Space n → ℝ) := fun h => hx (φ.tsupport_subset h)
      change WithLp.toLp 2 (fun j : Fin n => fderiv ℝ (φ : Space n → ℝ) x (coordinate n j)) = 0
      rw [fderiv_of_notMem_tsupport ℝ hxs]
      rfl
    simp only [zero_mul, integral_zero]
    calc
      (∫ x in V, inner ℝ (A x (hGradient w x)) (gradient φ x)) =
          ∫ x in V, inner ℝ (A x (hGradient u x)) (gradient φ x) := by
        apply integral_congr_ae
        filter_upwards [hg] with x hx
        rw [hx]
      _ = ∫ x in Ω, inner ℝ (A x (hGradient u x)) (gradient φ x) := by
        symm
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hVΩ
        intro x hx
        simp [hzero x hx.2]
      _ = 0 := by simpa only [hψ, zero_mul, integral_zero] using heq ψ

theorem ellipticBootstrap_conditional
    (differentiate : Geo0701.DifferentiatedEquation.Spec.differentiatedEquation) :
    Spec.ellipticBootstrap := by
  intro n hn Ω A u hA hell hu heq m
  have hlip : LocallyLipschitzOn (Ω : Set (Space n)) A := by
    intro x hx
    have hs : ContDiffAt ℝ 1 A x :=
      (hA.contDiffAt (Ω.isOpen.mem_nhds hx)).of_le (by simp)
    obtain ⟨K, s, hxs, hsLip⟩ := hs.exists_lipschitzOnWith
    exact ⟨K, s, nhdsWithin_le_nhds hxs, hsLip⟩
  by_cases hm : 1 ≤ m
  · induction m, hm using Nat.le_induction with
    | base => exact hu
    | succ k hk ih =>
      apply Geo0701.SobolevDerivatives.raiseOrder hn hk ih
      intro α hα
      obtain ⟨v, f, hv, hderiv, hf, hveq, _⟩ := differentiate hn hA hk ih heq α hα
      exact ⟨v, P201.InteriorH2.interiorH2Regularity hn Ω A hlip hell v f hv hf hveq, hderiv⟩
  · have hm0 : m = 0 := by omega
    subst m
    apply Geo0701.SobolevDerivatives.reconstruct hn
      (Geo0701.SobolevDerivatives.locallyMemLp_of_locallyH hu)
    intro α hα
    obtain ⟨v, hv, hderiv⟩ := Geo0701.SobolevDerivatives.derivative hn hu α
      (hα.trans (Nat.zero_le 1))
    exact ⟨v, Geo0701.SobolevDerivatives.locallyMemLp_of_locallyH hv, hderiv⟩

theorem ellipticBootstrapOfWeakEquation_conditional
    (differentiate : Geo0701.DifferentiatedEquation.Spec.differentiatedEquation) :
    Spec.ellipticBootstrapOfWeakEquation := by
  intro n hn Ω A u hA hell heq
  obtain ⟨hu, hlocal⟩ := localWeakEquationOfWeakEquation_conditional heq
  exact ellipticBootstrap_conditional differentiate hn hA hell hu hlocal

end Geo0701.EllipticBootstrap

theorem _root_.«Geo0701».«EllipticBootstrap».«ellipticBootstrap» : _root_.«Geo0701».«EllipticBootstrap».«Spec».«ellipticBootstrap» :=
  @_root_.«Geo0701».«EllipticBootstrap».«ellipticBootstrap_conditional» (@_root_.«Geo0701».«DifferentiatedEquation».«differentiatedEquation»)
theorem _root_.«Geo0701».«EllipticBootstrap».«ellipticBootstrapOfWeakEquation» : _root_.«Geo0701».«EllipticBootstrap».«Spec».«ellipticBootstrapOfWeakEquation» :=
  @_root_.«Geo0701».«EllipticBootstrap».«ellipticBootstrapOfWeakEquation_conditional» (@_root_.«Geo0701».«DifferentiatedEquation».«differentiatedEquation»)
theorem _root_.«Geo0701».«EllipticBootstrap».«localWeakEquationOfWeakEquation» : _root_.«Geo0701».«EllipticBootstrap».«Spec».«localWeakEquationOfWeakEquation» :=
  @_root_.«Geo0701».«EllipticBootstrap».«localWeakEquationOfWeakEquation_conditional»
