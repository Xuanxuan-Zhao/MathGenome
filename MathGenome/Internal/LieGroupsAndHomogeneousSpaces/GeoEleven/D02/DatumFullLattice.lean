import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.DatumFullLattice
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Topology.Instances.Int

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.IntegralDatum
namespace GeoEleven.D02.IntegralRootDatum

open DatumFullLatticeSpecs Topology
open scoped TensorProduct

universe u v

variable {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ]

private theorem baseChange_repr_toReal {ι : Type v} (b : Module.Basis ι ℤ Λ)
    (l : Λ) (i : ι) :
    (b.baseChange ℝ).repr (toReal l) i = (b.repr l i : ℝ) := by
  change (b.baseChange ℝ).repr (1 ⊗ₜ[ℤ] l) i = _
  simp

private noncomputable def realCoordinates {ι : Type v} [Fintype ι]
    (b : Module.Basis ι ℤ Λ) :
    letI := realificationTopology Λ
    Realification Λ ≃ₜ (ι → ℝ) := by
  letI := realificationTopology Λ
  letI : IsModuleTopology ℝ (Realification Λ) := ⟨rfl⟩
  letI : ContinuousAdd (Realification Λ) := ModuleTopology.continuousAdd ℝ (Realification Λ)
  letI : ContinuousSMul ℝ (Realification Λ) := ModuleTopology.continuousSMul ℝ (Realification Λ)
  let e := (b.baseChange ℝ).equivFun
  exact
    { e.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }

theorem toReal_closedDiscrete_conditional : closedDiscreteType.{u} := by
  intro Λ _ _ _ _
  let _ := realificationTopology Λ
  let b := Module.Free.chooseBasis ℤ Λ
  let e := realCoordinates b
  let c : (Module.Free.ChooseBasisIndex ℤ Λ → ℤ) →
      (Module.Free.ChooseBasisIndex ℤ Λ → ℝ) := Pi.map (fun _ n => (n : ℝ))
  have hc : IsClosedEmbedding c :=
    IsClosedEmbedding.piMap (fun _ => Int.isClosedEmbedding_coe_real)
  have h : IsClosedEmbedding (e.symm ∘ c) := e.symm.isClosedEmbedding.comp hc
  have hcomp : ⇑(toReal (Λ := Λ)) = (e.symm ∘ c) ∘ b.equivFun := by
    funext l
    apply e.injective
    change e (toReal l) = e (e.symm (c (b.equivFun l)))
    rw [e.apply_symm_apply]
    funext i
    exact baseChange_repr_toReal b l i
  change Function.Injective (toReal (Λ := Λ)) ∧
    IsClosed (Set.range (toReal (Λ := Λ))) ∧ IsDiscrete (Set.range (toReal (Λ := Λ)))
  have hrange : Set.range (toReal (Λ := Λ)) = Set.range (e.symm ∘ c) := by
    rw [hcomp, Set.range_comp, b.equivFun.surjective.range_eq, Set.image_univ]
  rw [hrange]
  refine ⟨?_,
    h.isClosed_range, h.isEmbedding.isInducing.isDiscrete_range⟩
  rw [hcomp]
  exact h.isEmbedding.injective.comp b.equivFun.injective

theorem compactParallelepiped_conditional : parallelepipedType.{u,v} := by
  intro Λ _ _ ι _ b
  let _ := realificationTopology Λ
  let bR := b.baseChange ℝ
  let e := realCoordinates b
  change IsCompact (parallelepiped bR) ∧
    ∀ x : Realification Λ, ∃ l : Λ, x - toReal l ∈ parallelepiped bR
  constructor
  · have he : (fun t : ι → ℝ => ∑ i, t i • bR i) = ⇑e.symm := by
      funext t
      exact (bR.equivFun_symm_apply t).symm
    rw [parallelepiped, he]
    exact isCompact_Icc.image e.symm.continuous
  · intro x
    let k : ι → ℤ := fun i => ⌊bR.repr x i⌋
    let l := b.equivFun.symm k
    have hl (i : ι) : b.repr l i = k i := by
      exact congrFun (b.equivFun.apply_symm_apply k) i
    refine ⟨l, ?_⟩
    rw [parallelepiped_basis_eq]
    intro i
    have hcoord : bR.repr (x - toReal l) i = Int.fract (bR.repr x i) := by
      rw [map_sub, Finsupp.sub_apply, baseChange_repr_toReal, hl]
      rfl
    rw [hcoord]
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

theorem realRoot_bijOn_integral_conditional
    (eval : IntegralDatumSpecs.realRootToRealType.{u}) : integralDualType.{u} := by
  intro Λ _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro α _ l
    exact ⟨α l, eval α l⟩
  · intro α _ β _ hab
    ext l
    apply Int.cast_injective (α := ℝ)
    rw [← eval α l, ← eval β l, hab]
  · intro f hf
    let b := Module.Free.chooseBasis ℤ Λ
    choose n hn using fun i => hf (b i)
    let α : Module.Dual ℤ Λ := b.constr ℤ n
    refine ⟨α, Set.mem_univ _, ?_⟩
    apply (b.baseChange ℝ).ext
    intro i
    have hb : b.baseChange ℝ i = toReal (b i) := b.baseChange_apply ℝ i
    rw [hb, eval α (b i), hn i]
    exact congrArg (fun z : ℤ => (z : ℝ)) (b.constr_basis ℤ n i)

end GeoEleven.D02.IntegralRootDatum

universe v8_closure_3906e2dfa1b5941f_u0 v8_closure_3906e2dfa1b5941f_u1
theorem _root_.«GeoEleven».«D02».«IntegralRootDatum».«compactParallelepiped» : _root_.«GeoEleven».«D02».«DatumFullLatticeSpecs».«parallelepipedType».{v8_closure_3906e2dfa1b5941f_u0, v8_closure_3906e2dfa1b5941f_u1} :=
  @_root_.«GeoEleven».«D02».«IntegralRootDatum».«compactParallelepiped_conditional».{v8_closure_3906e2dfa1b5941f_u0, v8_closure_3906e2dfa1b5941f_u1}
theorem _root_.«GeoEleven».«D02».«IntegralRootDatum».«realRoot_bijOn_integral» : _root_.«GeoEleven».«D02».«DatumFullLatticeSpecs».«integralDualType».{v8_closure_3906e2dfa1b5941f_u0} :=
  @_root_.«GeoEleven».«D02».«IntegralRootDatum».«realRoot_bijOn_integral_conditional».{v8_closure_3906e2dfa1b5941f_u0} (@_root_.«GeoEleven».«D02».«IntegralRootDatum».«realRoot_toReal».{v8_closure_3906e2dfa1b5941f_u0})
theorem _root_.«GeoEleven».«D02».«IntegralRootDatum».«toReal_closedDiscrete» : _root_.«GeoEleven».«D02».«DatumFullLatticeSpecs».«closedDiscreteType».{v8_closure_3906e2dfa1b5941f_u0} :=
  @_root_.«GeoEleven».«D02».«IntegralRootDatum».«toReal_closedDiscrete_conditional».{v8_closure_3906e2dfa1b5941f_u0}
