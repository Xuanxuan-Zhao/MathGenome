import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DeletedCharacter
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Banach
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.BanachAlgebra.Characters
import Mathlib.Topology.Compactification.OnePoint.Basic

noncomputable section
namespace IndexGeometry.AN10.DeletedCharacter
open Banach
open scoped ZeroAtInfty
universe u

section
variable {A : Type u} [NonUnitalNormedCommRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

private def liftEquiv : (A →ₙₐ[ℂ] ℂ) ≃ Character (forcedUnitization A) :=
  let e : forcedUnitization A ≃ₐ[ℂ] Unitization ℂ A := WithLp.unitizationAlgEquiv ℂ
  Unitization.lift.trans <| Equiv.trans
    (show (Unitization ℂ A →ₐ[ℂ] ℂ) ≃ (forcedUnitization A →ₐ[ℂ] ℂ) from
      { toFun := fun f => f.comp e.toAlgHom
        invFun := fun f => f.comp e.symm.toAlgHom
        left_inv := fun _ => AlgHom.ext fun _ => rfl
        right_inv := fun _ => AlgHom.ext fun _ => rfl })
    characterEquiv.symm

private def hom (χ : Character A) : A →ₙₐ[ℂ] ℂ where
  toFun := χ.val
  map_zero' := χ.val.map_zero
  map_add' := χ.val.map_add
  map_mul' := χ.property.2
  map_smul' := χ.val.map_smul

private theorem formula (χ : Character A) (x : forcedUnitization A) :
    (liftEquiv (hom χ)).val x = χ.val (WithLp.ofLp x).snd + augmentation A x :=
  add_comm _ _

private def forward (χ : Character A) :
    {ψ // ψ ≠ liftEquiv (0 : A →ₙₐ[ℂ] ℂ)} :=
  ⟨liftEquiv (hom χ), fun h => χ.property.1 <| LinearMap.ext fun a =>
    DFunLike.congr_fun (liftEquiv.injective h) a⟩

private def backward (ψ : {ψ // ψ ≠ liftEquiv (0 : A →ₙₐ[ℂ] ℂ)}) : Character A :=
  let f := liftEquiv.symm ψ.val
  ⟨{ toFun := f, map_add' := map_add f, map_smul' := map_smul f }, by
    refine ⟨fun h => ψ.property ?_, fun x y => map_mul f x y⟩
    rw [← liftEquiv.apply_symm_apply ψ.val]
    exact congrArg liftEquiv (show f = 0 from DFunLike.ext _ _ fun a => LinearMap.congr_fun h a)⟩

private theorem eval_cont (B : Type u) [NonUnitalRing B] [Module ℂ B] (a : B) :
    letI := characterTopology B
    Continuous (fun χ : Character B => χ.val a) := by
  let := characterTopology B
  exact (continuous_apply a).comp
    (show Continuous (fun χ : Character B => fun b => χ.val b) from continuous_induced_dom)

theorem extension : Specs.IndexGeometry.AN10.DeletedCharacter.extension.{u} := by
  intro A _ _ _ _ _
  let := characterTopology A
  let := characterTopology (forcedUnitization A)
  let : NormedCommRing (forcedUnitization A) :=
    { (inferInstance : NormedRing (forcedUnitization A)) with
      mul_comm := fun x y => (WithLp.equiv 1 (Unitization ℂ A)).injective
        (mul_comm (WithLp.ofLp x) (WithLp.ofLp y)) }
  have h := ExpandedFA.BanachAlgebra.Characters.compact_hausdorff (forcedUnitization A)
  have : T2Space (Character (forcedUnitization A)) := h.2
  refine ⟨h.1, h.2, liftEquiv (0 : A →ₙₐ[ℂ] ℂ), fun x => add_zero _, isOpen_compl_singleton, ?_⟩
  refine ⟨{ toFun := forward
            invFun := backward
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, formula, fun _ _ => rfl⟩
  · intro χ
    exact Subtype.ext (LinearMap.ext fun a =>
      DFunLike.congr_fun (liftEquiv.symm_apply_apply (hom χ)) a)
  · intro ψ
    exact Subtype.ext (liftEquiv.apply_symm_apply ψ.val)
  · apply Continuous.subtype_mk
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro x
    exact ((eval_cont A (WithLp.ofLp x).snd).add (continuous_const (y := augmentation A x))).congr
      (fun χ => (formula χ x).symm)
  · apply continuous_induced_rng.mpr
    exact continuous_pi fun a => (eval_cont (forcedUnitization A) (inclusion A a)).comp
      continuous_subtype_val
end

open Filter Topology OnePoint

theorem restriction : Specs.IndexGeometry.AN10.DeletedCharacter.restriction.{u} := by
  intro X _ _ _ p
  let Y := {x : X // x ≠ p}
  let e : OnePoint Y ≃ₜ X := OnePoint.equivOfIsEmbeddingOfRangeEq p
    (Subtype.val : Y → X) IsEmbedding.subtypeVal (by ext; simp [Y])
  have ep : e ∞ = p := rfl
  have ey (y : Y) : e y = y.val := rfl
  let K := {f : C(X, ℂ) // f p = 0}
  let R : K → C₀(Y, ℂ) := fun f =>
    { toFun := fun y => f.val y.val
      continuous_toFun := f.val.continuous.comp continuous_subtype_val
      zero_at_infty' := by
        have h := ((OnePoint.continuous_iff _).mp (f.val.continuous.comp e.continuous)).1
        simp only [Function.comp_apply, ep, f.property, coclosedCompact_eq_cocompact] at h
        exact h }
  have iso : Isometry R := by
    refine Isometry.of_dist_eq fun f g => ?_
    change dist (R f).toBCF (R g).toBCF = dist f.val g.val
    apply le_antisymm
    · exact (BoundedContinuousFunction.dist_le dist_nonneg).2 fun y =>
        ContinuousMap.dist_apply_le_dist y.val
    · apply (ContinuousMap.dist_le dist_nonneg).2
      intro x
      by_cases h : x = p
      · rw [h, f.property, g.property, dist_self]
        exact dist_nonneg
      · exact BoundedContinuousFunction.dist_coe_le_dist (f := (R f).toBCF)
          (g := (R g).toBCF) (⟨x, h⟩ : Y)
  have surj : Function.Surjective R := by
    intro g
    let G := OnePoint.continuousMapMk g.toContinuousMap 0
      (by rw [coclosedCompact_eq_cocompact]; exact g.zero_at_infty')
    let F := G.comp (show C(X, OnePoint Y) from ⟨e.symm, e.symm.continuous⟩)
    have hF (z : OnePoint Y) : F (e z) = G z := by
      change G (e.symm (e z)) = _
      rw [e.symm_apply_apply]
    refine ⟨⟨F, hF ∞⟩, ZeroAtInftyContinuousMap.ext fun y => hF y⟩
  let E : K ≃ᵢ C₀(Y, ℂ) :=
    { toEquiv := Equiv.ofBijective R ⟨iso.injective, surj⟩
      isometry_toFun := iso }
  refine ⟨E, fun _ _ => rfl, ?_, fun g => (E.symm g).property, ?_⟩
  · intro g x h
    exact DFunLike.congr_fun (E.apply_symm_apply g) (⟨x, h⟩ : Y)
  · intro f
    let z : K := ⟨0, rfl⟩
    have hz : E z = 0 := ZeroAtInftyContinuousMap.ext fun _ => rfl
    have h := E.dist_eq f z
    rw [hz, dist_zero_right] at h
    exact h.trans (dist_zero_right f.val)

end IndexGeometry.AN10.DeletedCharacter
