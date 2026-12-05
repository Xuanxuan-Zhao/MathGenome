import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.SubgroupDuality
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.PontryaginDuality
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.QuotientDual

import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.PontryaginDuality
namespace FourierAN06.LCA

open _root_.Specs.FourierAN06.LCA (bidualEvalValue pontryaginDualityProp subgroupDualityProp)

universe u

private noncomputable def dualOfEquiv {A B : Type u} [Monoid A] [Monoid B]
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ* B) :
    PontryaginDual B ≃ₜ* PontryaginDual A where
  toFun := PontryaginDual.map (e : A →ₜ* B)
  invFun := PontryaginDual.map (e.symm : B →ₜ* A)
  left_inv χ := PontryaginDual.ext fun b => congrArg χ (e.apply_symm_apply b)
  right_inv χ := PontryaginDual.ext fun a => congrArg χ (e.symm_apply_apply a)
  map_mul' := map_mul (PontryaginDual.map (e : A →ₜ* B))
  continuous_toFun := (PontryaginDual.map (e : A →ₜ* B)).continuous
  continuous_invFun := (PontryaginDual.map (e.symm : B →ₜ* A)).continuous

private theorem eq_one_of_forall_character_eq_one {A : Type u} [CommGroup A]
    [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A] [LocallyCompactSpace A]
    (duality : pontryaginDualityProp.{u}) (a : A) (ha : ∀ χ : PontryaginDual A, χ a = 1) :
    a = 1 := by
  obtain ⟨e, he⟩ := duality (G := A)
  apply e.injective
  rw [he a, map_one]
  exact PontryaginDual.ext ha

private theorem mem_annihilator_annihilator_iff {G : Type u} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (duality : pontryaginDualityProp.{u}) (H : Subgroup G) (hH : IsClosed (H : Set G))
    (x : G) : bidualEvalValue x ∈ annihilator (annihilator H) ↔ x ∈ H := by
  obtain ⟨pullback, hpullback⟩ := quotient_duality H hH
  constructor
  · intro hx
    apply (QuotientGroup.eq_one_iff x).mp
    apply eq_one_of_forall_character_eq_one duality
    intro χ
    have ht := mem_annihilator.mp hx (pullback χ).val (pullback χ).property
    change (pullback χ).val x = 1 at ht
    rwa [hpullback χ] at ht
  · intro hx
    exact mem_annihilator.mpr fun χ hχ => mem_annihilator.mp hχ x hx

/-- Subgroup and quotient duality, conditional on Pontryagin biduality. -/
theorem subgroupDuality_conditional (duality : pontryaginDualityProp.{u}) :
    subgroupDualityProp.{u} := by
  intro G _ _ _ _ _ H hH
  have hK := annihilator_closed H hH
  refine ⟨hK, quotient_duality H hH, ?_⟩
  let inclusion : H →ₜ* G := ⟨H.subtype, continuous_subtype_val⟩
  let restriction := PontryaginDual.map inclusion
  change Continuous restriction ∧ IsOpenMap restriction ∧ Function.Surjective restriction ∧
    restriction.toMonoidHom.ker = annihilator H
  have hker : restriction.toMonoidHom.ker = annihilator H := by
    ext χ
    change restriction χ = 1 ↔ ∀ x ∈ H, χ x = 1
    exact ⟨fun h x hx => DFunLike.congr_fun h ⟨x, hx⟩,
      fun h => PontryaginDual.ext fun x => h x x.property⟩
  let K := annihilator H
  have hClosedK : IsClosed (K : Set (PontryaginDual G)) := hK
  let Q := PontryaginDual G ⧸ K
  obtain ⟨eG, heG⟩ := duality (G := G)
  have hmem (x : G) : x ∈ H ↔ eG x ∈ annihilator K := by
    rw [heG x]
    exact (mem_annihilator_annihilator_iff duality H hH x).symm
  let eH : H ≃ₜ* annihilator K :=
    ContinuousMulEquiv.mk' (eG.toHomeomorph.subtype hmem)
      (fun x y => Subtype.ext (map_mul eG (x : G) (y : G)))
  let pullback : PontryaginDual Q ≃ₜ* annihilator K := quotientDualEquiv K hK
  let eHQ : H ≃ₜ* PontryaginDual Q := eH.trans pullback.symm
  obtain ⟨eQ, heQ⟩ := duality (G := Q)
  let quotientEquiv : Q ≃ₜ* PontryaginDual H := eQ.trans (dualOfEquiv eHQ)
  have hrestriction : (restriction : PontryaginDual G → PontryaginDual H) =
      quotientEquiv ∘ quotientProjection K := by
    funext χ
    apply PontryaginDual.ext
    intro x
    change χ (x : G) = eQ (quotientProjection K χ) (pullback.symm (eH x))
    rw [heQ]
    change χ (x : G) = pullback.symm (eH x) (quotientProjection K χ)
    have heval := DFunLike.congr_fun
      (congrArg Subtype.val (pullback.apply_symm_apply (eH x))) χ
    change pullback.symm (eH x) (quotientProjection K χ) = eG x χ at heval
    rw [heG] at heval
    exact heval.symm
  refine ⟨restriction.continuous, ?_, ?_, hker⟩
  · rw [hrestriction]
    exact quotientEquiv.toHomeomorph.isOpenMap.comp QuotientGroup.isOpenMap_coe
  · rw [hrestriction]
    exact quotientEquiv.surjective.comp QuotientGroup.mk_surjective

end FourierAN06.LCA

universe v8_closure_b44e28e9ad96b689_u0
theorem _root_.«FourierAN06».«LCA».«subgroupDuality» : _root_.«Specs».«FourierAN06».«LCA».«subgroupDualityProp».{v8_closure_b44e28e9ad96b689_u0} :=
  @_root_.«FourierAN06».«LCA».«subgroupDuality_conditional».{v8_closure_b44e28e9ad96b689_u0} (@_root_.«FourierAN06».«LCA».«pontryaginDuality».{v8_closure_b44e28e9ad96b689_u0})
