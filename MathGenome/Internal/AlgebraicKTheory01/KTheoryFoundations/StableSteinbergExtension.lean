import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.StableSteinbergPresentation
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.PerfectGroupUniversalCentralExtension
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.StableSteinbergExtension
import Batteries.Tactic.OpenPrivate

namespace KTheoryFoundations

open ALG02GroupTheory.Extensions
open ALG02GroupTheory.IntegralBar (homology homologyMap)
open ALG02GroupTheory.BarProjectionKernel (ExtensionHom)
open Specs.SteinbergExtension (extension)
open PerfectGroupUniversalCentralExtension (homologyKernelEquiv)
open PerfectGroupUniversalCentralExtension.Spec (commutingBarClass)

universe u t

open private homologyKernelEquiv_val kernelTransgression_commuting kernelTransgression_natural
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.PerfectGroupUniversalCentralExtension

/-- The projection of the stable Steinberg presentation is universal over the elementary group. -/
theorem Steinberg.toElementary_isUniversal : Specs.SteinbergExtension.Universal.{u, t} :=
  StableSteinberg.steinbergExtension_isUniversal

namespace K₂

variable {R S : Type u} [Ring R] [Ring S]

/-- B12's canonical identification uses the signed SB01 comparison on the
Steinberg extension and has the direction from the kernel to homology. -/
noncomputable def homologyEquiv (R : Type u) [Ring R] :
    K₂ R ≃* Multiplicative (homology (Elementary R) 2) :=
  (homologyKernelEquiv (extension R) (Steinberg.toElementary_isUniversal.{u, 0} R)).symm

theorem homologyEquiv_symm_commuting {g h : Elementary R} (c : g * h = h * g)
    (a b : Steinberg R) (ha : Steinberg.toElementary a = g) (hb : Steinberg.toElementary b = h) :
    ((homologyEquiv R).symm (Multiplicative.ofAdd (commutingBarClass c)) : Steinberg R) =
      a * b * a⁻¹ * b⁻¹ := by
  change (homologyKernelEquiv (extension R) (Steinberg.toElementary_isUniversal.{u, 0} R)
    (Multiplicative.ofAdd (commutingBarClass c))).val = _
  rw [homologyKernelEquiv_val, kernelTransgression_commuting (extension R) _ c a b ha hb, inv_inv]

/-- Entrywise change of coefficients as a morphism of the actual Steinberg extensions. -/
private noncomputable def extensionMap (f : R →+* S) : ExtensionHom (extension R) (extension S) where
  kernel := K₂.map f
  middle := Steinberg.map f
  quotient := Elementary.map f
  inl_comm := rfl
  right_comm := Steinberg.toElementary_natural f

theorem homologyEquiv_natural (f : R →+* S) (x : K₂ R) :
    homologyEquiv S (K₂.map f x) =
      Multiplicative.ofAdd (homologyMap (Elementary.map f) 2 (homologyEquiv R x).toAdd) := by
  apply (homologyEquiv S).symm.injective
  rw [MulEquiv.symm_apply_apply]
  let hR := Steinberg.toElementary_isUniversal.{u, 0} R
  let hS := Steinberg.toElementary_isUniversal.{u, 0} S
  let F := extensionMap f
  let y := homologyEquiv R x
  have hx : homologyKernelEquiv (extension R) hR y = x := (homologyEquiv R).symm_apply_apply x
  apply Subtype.ext
  change F.middle x.val =
    (homologyKernelEquiv (extension S) hS
      (Multiplicative.ofAdd (homologyMap F.quotient 2 y.toAdd))).val
  rw [← hx, homologyKernelEquiv_val, homologyKernelEquiv_val,
    kernelTransgression_natural hR.1 hS.1 F y.toAdd, map_inv]
  rfl

theorem homology_identification : Specs.SteinbergExtension.KernelIdentification.{u} := by
  refine ⟨homologyEquiv, ?_, homologyEquiv_natural⟩
  intro R _ g h c a b ha hb
  exact homologyEquiv_symm_commuting c a b ha hb

end K₂
end KTheoryFoundations
