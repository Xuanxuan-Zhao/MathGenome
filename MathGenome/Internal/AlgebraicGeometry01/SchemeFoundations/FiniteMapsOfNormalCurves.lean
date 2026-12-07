import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteMapsOfNormalCurves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralCurves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperQuasiFiniteIsFinite
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Finiteness

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

namespace SchemeFoundations.FiniteMapsOfNormalCurves

universe u

open IntegralCurves (NormalProperCurve Nonconstant genericStalkMap)
open Specs.IntegralCurves (map_genericPoint)

variable {k : Type u} [Field k] (X Y : NormalProperCurve k)

private theorem finite_of_nonconstant (f : X.scheme ⟶ Y.scheme)
    [IsProper f] [IsDominant f] (hf : Nonconstant f) : IsFinite f := by
  have : IsLocallyNoetherian X.scheme :=
    LocallyOfFiniteType.isLocallyNoetherian X.structureMap
  have : CompactSpace X.scheme := QuasiCompact.compactSpace_of_compactSpace X.structureMap
  have : IsNoetherian X.scheme := ⟨⟩
  have hηY : ¬ IsClosed ({genericPoint Y.scheme} : Set Y.scheme) := by
    intro h
    have H : ({genericPoint Y.scheme} : Set Y.scheme) = Set.univ :=
      h.closure_eq.symm.trans (genericPoint_spec Y.scheme).def
    obtain ⟨x, z, hxz⟩ := hf
    have hy (y : Y.scheme) : y = genericPoint Y.scheme :=
      Set.mem_singleton_iff.mp (H.symm ▸ Set.mem_univ y)
    exact hxz ((hy (f x)).trans (hy (f z)).symm)
  have : LocallyQuasiFinite f := locallyQuasiFinite_iff_finite_preimage_singleton.mpr fun y ↦ by
    by_cases hy : y = genericPoint Y.scheme
    · apply (Set.finite_singleton (genericPoint X.scheme)).subset
      intro x hx
      by_contra h
      have hclosed := IntegralCurves.isClosed_singleton_of_ne_genericPoint
        X.isCurve.2.2.2 (fun hh ↦ h (Set.mem_singleton_iff.mpr hh))
      have himage := f.isClosedMap {x} hclosed
      rw [Set.image_singleton, (Set.mem_singleton_iff.mp hx).trans hy] at himage
      exact hηY himage
    · have hclosed := (IntegralCurves.isClosed_singleton_of_ne_genericPoint
        Y.isCurve.2.2.2 hy).preimage f.continuous
      obtain ⟨S, hS, hC, hI, hUnion⟩ :=
        NoetherianSpace.exists_finite_set_isClosed_irreducible hclosed
      rw [hUnion]
      refine hS.sUnion fun Z hZ ↦ ?_
      let x := (hI Z hZ).genericPoint
      have hx : IsGenericPoint x Z := (hI Z hZ).isGenericPoint_genericPoint (hC Z hZ)
      have hx' : x ≠ genericPoint X.scheme := by
        intro he
        have hm : x ∈ f ⁻¹' {y} :=
          hUnion ▸ (show x ∈ ⋃₀ S from Set.mem_sUnion_of_mem hx.mem hZ)
        exact hy ((Set.mem_singleton_iff.mp hm).symm.trans (he ▸ map_genericPoint f))
      rw [← hx.def, (IntegralCurves.isClosed_singleton_of_ne_genericPoint
        X.isCurve.2.2.2 hx').closure_eq]
      exact Set.finite_singleton _
  exact SchemeFoundations.isFinite_of_isProper_of_locallyQuasiFinite f

private theorem stalkMap_injective_of_dominant {A B : Scheme.{u}}
    [IsIntegral A] [IsIntegral B] (f : A ⟶ B) [IsDominant f] (x : A) :
    Function.Injective (f.stalkMap x).hom := by
  have h := f.stalkSpecializes_stalkMap (genericPoint A) x (genericPoint_specializes x)
  have hinj : Function.Injective ((f.stalkMap x ≫
      A.presheaf.stalkSpecializes (genericPoint_specializes x)).hom) := by
    rw [← h]
    have hg : IsField (B.presheaf.stalk (f (genericPoint A))) := by
      rw [map_genericPoint f]
      exact Field.toIsField B.functionField
    let : Field (B.presheaf.stalk (f (genericPoint A))) := hg.toField
    refine (f.stalkMap (genericPoint A)).hom.injective.comp ?_
    have H : ∀ (z : B) (e : z = genericPoint B) (hs : z ⤳ f x),
        Function.Injective (B.presheaf.stalkSpecializes hs).hom := by
      intro z e
      subst z
      intro hs
      exact IsFractionRing.injective (B.presheaf.stalk (f x)) B.functionField
    exact H _ (map_genericPoint f) _
  intro a b hab
  apply hinj
  exact congrArg (A.presheaf.stalkSpecializes (genericPoint_specializes x)).hom hab

private theorem flat_of_dominant (f : X.scheme ⟶ Y.scheme) [IsDominant f] : Flat f := by
  have : IsLocallyNoetherian Y.scheme :=
    LocallyOfFiniteType.isLocallyNoetherian Y.structureMap
  apply Flat.of_stalkMap
  intro x
  let := (f.stalkMap x).hom.toAlgebra
  have : IsIntegrallyClosed (Y.scheme.presheaf.stalk (f x)) := (Y.normal (f x)).2
  have : Ring.KrullDimLE 1 (Y.scheme.presheaf.stalk (f x)) := by
    apply krullDimLE_of_coheight_le
    have h := Order.coheight_le_krullDim (f x)
    rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y.scheme))] at h
    change (↑(Order.coheight (f x)) : WithBot ℕ∞) ≤ topologicalKrullDim Y.scheme at h
    rw [Y.isCurve.2.2.2] at h
    exact WithBot.coe_le_coe.mp h
  have : Ring.DimensionLEOne (Y.scheme.presheaf.stalk (f x)) :=
    ⟨fun hn hp ↦ hp.isMaximal_of_ne_bot hn⟩
  have : IsDedekindRing (Y.scheme.presheaf.stalk (f x)) := ⟨⟩
  have : Module.IsTorsionFree (Y.scheme.presheaf.stalk (f x)) (X.scheme.presheaf.stalk x) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (stalkMap_injective_of_dominant f x)
  exact (show Module.Flat (Y.scheme.presheaf.stalk (f x)) (X.scheme.presheaf.stalk x) from
    inferInstance)

set_option backward.isDefEq.respectTransparency false in
private theorem germToFunctionField_naturality {A B : Scheme.{u}} [IsIntegral A] [IsIntegral B]
    (f : A ⟶ B) [IsDominant f] (U : B.Opens) [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] :
    B.germToFunctionField U ≫ genericStalkMap f = f.app U ≫ A.germToFunctionField (f ⁻¹ᵁ U) := by
  have h : f (genericPoint A) ∈ U := (map_genericPoint f).symm ▸
    (show genericPoint B ∈ U from (genericPoint_spec B).mem_open_set_iff U.isOpen |>.mpr
      (by simpa using (inferInstance : Nonempty U)))
  simp only [Scheme.germToFunctionField, genericStalkMap, Specs.IntegralCurves.genericStalkMap,
    TopCat.Presheaf.stalkCongr_hom]
  rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes]
  exact f.germ_stalkMap U (genericPoint A) h

open scoped nonZeroDivisors in
private theorem functionField_degree_on_affine {A B : Scheme.{u}} [IsIntegral A] [IsIntegral B]
    (f : A ⟶ B) [IsDominant f] [IsFinite f] [Flat f] {U : B.Opens} (hU : IsAffineOpen U)
    (y : U) :
    letI : Algebra B.functionField A.functionField := (genericStalkMap f).hom.toAlgebra
    Module.Finite B.functionField A.functionField ∧
      f.finrank y.val = Module.finrank B.functionField A.functionField := by
  let V := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  let : Nonempty U := ⟨y⟩
  have hη : f (genericPoint A) ∈ U := (map_genericPoint f).symm ▸
    (genericPoint_specializes y.val).mem_open U.isOpen y.property
  let : Nonempty V := ⟨⟨genericPoint A, hη⟩⟩
  let R := Γ(B, U)
  let S := Γ(A, V)
  let φ : R ⟶ S := f.app U
  let : Algebra R S := φ.hom.toAlgebra
  let : Algebra B.functionField A.functionField := (genericStalkMap f).hom.toAlgebra
  let : Algebra R A.functionField := (φ ≫ A.germToFunctionField V).hom.toAlgebra
  have comm := germToFunctionField_naturality f U
  have : IsScalarTower R S A.functionField :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R B.functionField A.functionField :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom comm).symm
  have hfinite : φ.hom.Finite := f.finite_app U hU
  have : Module.Finite R S := hfinite
  have hflat : φ.hom.Flat := by
    simpa only [φ, Scheme.Hom.app_eq_appLE] using f.flat_appLE hU hV (le_rfl : V ≤ f ⁻¹ᵁ U)
  have : Module.Flat R S := hflat
  have : IsFractionRing R B.functionField :=
    functionField_isFractionRing_of_isAffineOpen B U hU
  have : IsFractionRing S A.functionField :=
    functionField_isFractionRing_of_isAffineOpen A V hV
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr (by
    have hi : Function.Injective ((B.germToFunctionField U ≫ genericStalkMap f).hom) :=
      (genericStalkMap f).hom.injective.comp (B.germToFunctionField_injective U)
    rw [comm] at hi
    intro a b hab
    apply hi
    exact congrArg (A.germToFunctionField V).hom hab)
  have hK : Module.Finite B.functionField A.functionField :=
    Module.Finite.of_isLocalization R S (nonZeroDivisors R)
  refine ⟨hK, ?_⟩
  have H : IsPullback hV.fromSpec (Spec.map φ) f hU.fromSpec := by
    apply IsPullback.flip
    refine IsOpenImmersion.isPullback _ _ _ _ ?_ ?_
    · simpa only [φ, Scheme.Hom.app_eq_appLE] using
        (hU.SpecMap_appLE_fromSpec f hV (le_rfl : V ≤ f ⁻¹ᵁ U)).symm
    · rw [hU.opensRange_fromSpec, hV.opensRange_fromSpec]
  obtain ⟨t, ht⟩ : y.val ∈ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    exact y.property
  rw [← ht, ← Scheme.Hom.finrank_of_isPullback _ _ _ _ H,
    Scheme.Hom.finrank_SpecMap_eq_finrank hfinite hflat]
  let p : PrimeSpectrum R := t
  change Module.rankAtStalk S p = _
  calc
    Module.rankAtStalk S p = Module.finrank R S :=
      (Module.rankAtStalk_eq p).trans (p.asIdeal.finrank_fiber_eq_finrank)
    _ = Module.finrank B.functionField A.functionField :=
      (IsFractionRing.finrank_eq R B.functionField S A.functionField).symm

theorem finiteLocallyFree_degree : Specs.FiniteMapsOfNormalCurves.finiteLocallyFreeDegreeType.{u} := by
  intro k _ X Y f hcomm hf
  have hdom : IsDominant f := IntegralCurves.dominant_of_nonconstant f Y.isCurve.2.2.2 hf
  have : IsProper (f ≫ Y.structureMap) := hcomm.symm ▸ X.proper
  have : IsProper f := IsProper.of_comp f Y.structureMap
  have : IsFinite f := finite_of_nonconstant X Y f hf
  have : Flat f := flat_of_dominant X Y f
  have : IsLocallyNoetherian Y.scheme :=
    LocallyOfFiniteType.isLocallyNoetherian Y.structureMap
  have presentation : LocallyOfFinitePresentation f := inferInstance
  let : Algebra Y.scheme.functionField X.scheme.functionField := (genericStalkMap f).hom.toAlgebra
  have atPoint (y : Y.scheme) :
      Module.Finite Y.scheme.functionField X.scheme.functionField ∧
      f.finrank y = Module.finrank Y.scheme.functionField X.scheme.functionField := by
    obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) trivial
    exact functionField_degree_on_affine f hU ⟨y, hy⟩
  exact ⟨hdom, ‹IsFinite f›, ‹Flat f›, presentation, (atPoint (genericPoint Y.scheme)).1,
    fun y ↦ (atPoint y).2⟩

end SchemeFoundations.FiniteMapsOfNormalCurves
