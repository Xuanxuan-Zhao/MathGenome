import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperPushforwardOnChow
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperQuasiFiniteIsFinite
import Mathlib.Data.Finsupp.Ext
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace SchemeFoundations.ProperPushforwardOnChow

open SchemeFoundations.Specs.ProperPushforwardOnChow
open SchemeFoundations.Specs.IntegralSchemeDimension
open SchemeFoundations.Specs.IntegralCurves (genericStalkMap map_genericPoint)
open ChowCycleSpecs DivisorSpecs
open private pointDim_residue_trdeg residueFieldMap_bijective
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open _root_.Specs.SchemeFoundations.IntegralSchemeNormalization
  (normalization fromNormalization genericPointMorphism)
open private branchesEquivFiber branch_residueDegree branchOrder_eq_schemeOrder finiteNormalStalkModel
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open private germToFunctionField_naturality from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteMapsOfNormalCurves
open private residueDegree_comp flat_fromSpecStalk isIso_stalkMap_of_flat_preimmersion
  genericStalkMap_algebraMap stalkFractionOrder ord_ringEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

attribute [local instance] specializationOrder

variable {X Y Z : Scheme.{u}}

private theorem residueScalarTower {k : Type u} [Field k]
    (p : Y ⟶ Spec (.of k)) (f : X ⟶ Y) (x : X) :
    letI := residueFieldAlgebra p (f x)
    letI := residueFieldAlgebra (f ≫ p) x
    letI := (f.residueFieldMap x).hom.toAlgebra
    IsScalarTower k (Y.residueField (f x)) (X.residueField x) := by
  letI := residueFieldAlgebra p (f x)
  letI := residueFieldAlgebra (f ≫ p) x
  letI := (f.residueFieldMap x).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ p).appTop ≫ X.Γevaluation x).hom =
    ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ Y.Γevaluation (f x) ≫ f.residueFieldMap x).hom
  rw [Scheme.Γevaluation_naturality f x, Scheme.Hom.comp_appTop, Category.assoc]

private theorem pointDim_map_le {k : Type u} [Field k] (p : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] (x : X) :
    pointDim (f x) ≤ pointDim x := by
  letI := residueFieldAlgebra p (f x)
  letI := residueFieldAlgebra (f ≫ p) x
  letI := (f.residueFieldMap x).hom.toAlgebra
  letI := residueScalarTower p f x
  obtain ⟨a, ha, hra⟩ := pointDim_residue_trdeg p (f x)
  obtain ⟨b, hb, hrb⟩ := pointDim_residue_trdeg (f ≫ p) x
  have h := trdeg_le_of_injective
    (IsScalarTower.toAlgHom k (Y.residueField (f x)) (X.residueField x))
    (f.residueFieldMap x).hom.injective
  rw [hra, hrb] at h
  change ChowCycleGroups.pointDim (f x) ≤ ChowCycleGroups.pointDim x
  rw [ha, hb]
  exact_mod_cast h

private theorem pointDim_add_coheight {k : Type u} [Field k] {T : Scheme.{u}}
    [IsIntegral T] (p : T ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (n : ℕ) (hn : topologicalKrullDim T = (n : WithBot ℕ∞)) (x : T) :
    ∃ d h : ℕ, pointDim x = (d : WithBot ℕ∞) ∧ Order.coheight x = (h : ℕ∞) ∧ d + h = n := by
  letI := residueFieldAlgebra p x
  obtain ⟨n', h, d, hn', hh, hd, hsum⟩ :=
    SchemeFoundations.IntegralSchemeDimension.stalk_dimension k T p x
  obtain ⟨d', hd', hd''⟩ := pointDim_residue_trdeg p x
  have he : d' = d := by exact_mod_cast hd''.symm.trans hd
  have hne : n' = n := by exact_mod_cast hn'.symm.trans hn
  subst d'
  subst n'
  rw [ringKrullDim_stalk_eq_coheight] at hh
  exact ⟨d, h, hd', WithBot.coe_injective hh, by omega⟩

private theorem pointDim_bound {T : Scheme.{u}} (x : T) :
    pointDim x ≤ topologicalKrullDim T :=
  topologicalKrullDim_subspace_le T (closure ({x} : Set T))

@[simp] private theorem properPush_single (f : X ⟶ Y) [IsProper f] (r : ℤ)
    (x : CyclePoint X r) (a : ℤ) :
    properPush f r (Finsupp.single x a) = a • pushGenerator f x := by
  simp [properPush]

theorem properPushId : properPushIdType.{u} := by
  intro X r
  apply Finsupp.addHom_ext
  intro x a
  rw [properPush_single]
  simp [pushGenerator, x.property, Finsupp.smul_single]

theorem properPushComp : properPushCompType.{u} := by
  intro k _ X Y Z p _ _ f g _ _ r
  apply Finsupp.addHom_ext
  intro x a
  rw [AddMonoidHom.comp_apply, properPush_single, properPush_single, map_zsmul]
  congr 1
  by_cases hy : HasDimension (pointDim (f x.val)) r
  · by_cases hz : HasDimension (pointDim (g (f x.val))) r
    · simp [pushGenerator, hy, hz, residueDegree_comp, Finsupp.smul_single, mul_comm]
    · simp [pushGenerator, hy, hz]
  · have hz : ¬ HasDimension (pointDim (g (f x.val))) r := by
      intro hz
      apply hy
      refine ⟨hz.1, le_antisymm ?_ ?_⟩
      · rw [← x.property.2]
        exact pointDim_map_le (g ≫ p) f x.val
      · rw [← hz.2]
        exact pointDim_map_le p g (f x.val)
    simp [pushGenerator, hy, hz]

theorem chowPushId : chowPushIdType.{u} := by
  intro X _ r
  unfold LiftsProperPush
  rw [properPushId, AddMonoidHom.id_comp, AddMonoidHom.comp_id]

theorem chowPushComp : chowPushCompType.{u} := by
  intro k _ X Y Z p _ _ f g _ _ r F G hF hG
  unfold LiftsProperPush at *
  rw [AddMonoidHom.comp_assoc, hF, ← AddMonoidHom.comp_assoc, hG,
    AddMonoidHom.comp_assoc, ← properPushComp p f g r]

private theorem chowPushExists_of_preserves (h : properPushPreservesType.{u}) :
    chowPushExistsType.{u} := by
  intro k _ X Y p _ _ f _ r
  letI : IsNoetherian X := noetherianOfFiniteType (f ≫ p)
  letI : IsNoetherian Y := noetherianOfFiniteType p
  let A := RationalEquivalence X r
  let B := RationalEquivalence Y r
  let F : Chow X r →+ Chow Y r := QuotientAddGroup.map A B (properPush f r) (h p f r)
  have hF : LiftsProperPush f r F := by
    apply AddMonoidHom.ext
    intro x
    exact QuotientAddGroup.map_mk' A B (properPush f r) (h p f r) x
  refine ⟨F, hF, fun G hG ↦ AddMonoidHom.ext fun z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective A z
  exact (DFunLike.congr_fun hG x).trans (DFunLike.congr_fun hF x).symm

private theorem map_apply_eq_finsum (f : X ⟶ Y) [QuasiCompact f]
    (D : AlgebraicCycle X ℤ) (y : Y) :
    AlgebraicCycle.map f pointDim pointDim D y =
      ∑ᶠ x : {x : X // f x = y}, (AlgebraicCycle.mapCoeff f pointDim pointDim x.val : ℤ) *
        D x.val := by
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
  rw [← finsum_subtype_eq_finsum_cond]
  apply finsum_congr
  intro x
  exact mul_comm _ _

private theorem map_eq_zero_of_pointDim (f : X ⟶ Y) [QuasiCompact f]
    (D : AlgebraicCycle X ℤ) (y : Y)
    (h : ∀ x : X, f x = y → D x ≠ 0 → pointDim x ≠ pointDim y) :
    AlgebraicCycle.map f pointDim pointDim D y = 0 := by
  rw [map_apply_eq_finsum]
  apply finsum_eq_zero_of_forall_eq_zero
  intro x
  by_cases hx : D x.val = 0
  · simp [hx]
  · simp [AlgebraicCycle.mapCoeff, x.property, h x.val x.property hx]

theorem pushPrincipalLargeDrop : pushPrincipalLargeDropType.{u} := by
  classical
  intro k _ V W _ _ p _ _ f _ _ d e hd he hlt D
  ext y
  change AlgebraicCycle.map f pointDim pointDim D.val y = 0
  apply map_eq_zero_of_pointDim
  intro x hxy hx hw
  obtain ⟨n, h, hn, hh, hsum⟩ := pointDim_add_coheight (f ≫ p) e he x
  have hh' : h = 1 := by exact_mod_cast hh.symm.trans (D.property hx)
  have hle := pointDim_bound y
  rw [← hw, hn, hd] at hle
  have hnd : n ≤ d := by exact_mod_cast hle
  omega

private theorem pointDim_generic (T : Scheme.{u}) [IsIntegral T] :
    pointDim (genericPoint T) = topologicalKrullDim T := by
  unfold pointDim
  rw [genericPoint_closure]
  exact (Homeomorph.Set.univ T).isHomeomorph.topologicalKrullDim_eq _

private theorem coheight_eq_zero_iff_generic (T : Scheme.{u}) [IsIntegral T] (x : T) :
    Order.coheight x = 0 ↔ x = genericPoint T := by
  rw [Order.coheight_eq_zero]
  exact ⟨fun h ↦ ((genericPoint_specializes x).antisymm (h (genericPoint_specializes x))).eq.symm,
    fun h y _ ↦ h ▸ genericPoint_specializes y⟩

private theorem pointDim_lt_of_ne_generic {k : Type u} [Field k] {T : Scheme.{u}}
    [IsIntegral T] (p : T ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (n : ℕ) (hn : topologicalKrullDim T = (n : WithBot ℕ∞))
    (x : T) (hx : x ≠ genericPoint T) : pointDim x < (n : WithBot ℕ∞) := by
  obtain ⟨d, h, hd, hh, hsum⟩ := pointDim_add_coheight p n hn x
  have hh' : h ≠ 0 := fun h0 ↦ hx ((coheight_eq_zero_iff_generic T x).mp (by simpa [h0] using hh))
  rw [hd]
  exact_mod_cast (show d < n by omega)

private theorem coheight_le_of_equal_dimension {k : Type u} [Field k] {V W : Scheme.{u}}
    [IsIntegral V] [IsIntegral W] (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    [QuasiCompact p] (f : V ⟶ W) [IsProper f]
    (hd : topologicalKrullDim V = topologicalKrullDim W) (x : V) :
    Order.coheight x ≤ Order.coheight (f x) := by
  obtain ⟨n, hn, _⟩ := SchemeFoundations.IntegralSchemeDimension.dimension k W p
  obtain ⟨a, h, ha, hh, hx⟩ := pointDim_add_coheight (f ≫ p) n (hd.trans hn) x
  obtain ⟨b, j, hb, hj, hy⟩ := pointDim_add_coheight p n hn (f x)
  have hle := pointDim_map_le p f x
  rw [ha, hb] at hle
  have hb' : b ≤ a := by exact_mod_cast hle
  rw [hh, hj]
  exact_mod_cast (show h ≤ j by omega)

private theorem fibre_coheight_eq_one {k : Type u} [Field k] {V W : Scheme.{u}}
    [IsIntegral V] [IsIntegral W] (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    [QuasiCompact p] (f : V ⟶ W) [IsProper f] [IsDominant f]
    (hd : topologicalKrullDim V = topologicalKrullDim W)
    (x : V) (hx : Order.coheight (f x) = 1) : Order.coheight x = 1 := by
  have hle := coheight_le_of_equal_dimension p f hd x
  rw [hx] at hle
  apply hle.antisymm
  have hlt : x < genericPoint V := by
    refine lt_of_le_of_ne (genericPoint_specializes x) ?_
    intro he
    rw [he, map_genericPoint f, (coheight_eq_zero_iff_generic W _).mpr rfl] at hx
    simp at hx
  simpa [(coheight_eq_zero_iff_generic V _).mpr rfl] using Order.coheight_add_one_le hlt

theorem finiteNearCodimensionOne : finiteNearCodimensionOneType.{u} := by
  intro k _ V W _ _ p _ _ f _ _ hd y hy
  apply exists_isFinite_morphismRestrict_of_finite_preimage_singleton
  letI : IsNoetherian V := noetherianOfFiniteType (f ≫ p)
  let S := f ⁻¹' closure ({y} : Set W)
  have hc : IsClosed S := isClosed_closure.preimage f.continuous
  letI : QuasiSober S := hc.isClosedEmbedding_subtypeVal.quasiSober
  have hnd : closure S ≠ Set.univ := by
    rw [hc.closure_eq]
    intro he
    have hg : genericPoint V ∈ S := he.symm ▸ Set.mem_univ _
    change f (genericPoint V) ∈ closure ({y} : Set W) at hg
    rw [map_genericPoint f, ← specializes_iff_mem_closure] at hg
    have heq : y = genericPoint W := (hg.antisymm (genericPoint_specializes y)).eq
    rw [(coheight_eq_zero_iff_generic W y).mpr heq] at hy
    simp at hy
  apply (NoetherianSpace.finite_coheight_one_of_closure_ne_univ hnd).subset
  intro x hx
  change f x = y at hx
  refine ⟨?_, fibre_coheight_eq_one p f hd x (hx.symm ▸ hy)⟩
  change f x ∈ closure ({y} : Set W)
  rw [hx]
  exact subset_closure (Set.mem_singleton y)

private theorem residueDegree_preimmersion (f : X ⟶ Y) [IsPreimmersion f] (x : X) :
    f.residueDegree x = 1 := by
  letI := (f.residueFieldMap x).hom.toAlgebra
  change Module.finrank (Y.residueField (f x)) (X.residueField x) = 1
  have h : Function.Bijective (Algebra.ofId (Y.residueField (f x)) (X.residueField x)) :=
    residueFieldMap_bijective f x
  exact (AlgEquiv.ofBijective _ h).toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self _)

private theorem genericFiber_flat [IsIntegral Y] (f : X ⟶ Y) :
    Flat (f.fiberι (genericPoint Y)) := by
  let η := genericPoint Y
  have h : IsIso (Y.residue η) := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(Y.residue η).hom.injective, Y.residue_surjective η⟩
  have : Flat (Y.fromSpecStalk η) := flat_fromSpecStalk Y η
  have H : Flat (Y.fromSpecResidueField η) := by
    unfold Scheme.fromSpecResidueField
    infer_instance
  exact MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback f (Y.fromSpecResidueField η)).flip H

private theorem genericFiber_integral_dominant [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] :
    IsIntegral (f.fiber (genericPoint Y)) ∧ IsDominant (f.fiberι (genericPoint Y)) := by
  let η := genericPoint Y
  let C := f.fiber η
  let i := f.fiberι η
  haveI : IsPreimmersion i := inferInstanceAs (IsPreimmersion (f.fiberι η))
  haveI : Flat i := genericFiber_flat f
  obtain ⟨z, hz⟩ : genericPoint X ∈ Set.range i := by
    rw [Scheme.Hom.range_fiberι]
    exact map_genericPoint f
  have hg : IsGenericPoint z (Set.univ : Set C) := by
    rw [isGenericPoint_def, i.isEmbedding.isInducing.closure_eq_preimage_closure_image,
      Set.image_singleton, hz, genericPoint_closure, Set.preimage_univ]
  haveI : IrreducibleSpace C := (irreducibleSpace_def C).mpr hg.isIrreducible
  haveI (x : C) : _root_.IsReduced (C.presheaf.stalk x) := by
    letI : IsIso (i.stalkMap x) := isIso_stalkMap_of_flat_preimmersion i x
    exact isReduced_of_injective (inv (i.stalkMap x)).hom
      ((asIso (i.stalkMap x)).symm.commRingCatIsoToRingEquiv.injective)
  haveI : IsReduced C := isReduced_of_isReduced_stalk C
  constructor
  · exact isIntegral_of_irreducibleSpace_of_isReduced C
  · refine ⟨?_⟩
    rw [DenseRange, dense_iff_closure_eq, ← genericPoint_closure (α := X)]
    exact Set.Subset.antisymm (by rw [genericPoint_closure]; exact Set.subset_univ _)
      (closure_mono (Set.singleton_subset_iff.mpr ⟨z, hz⟩))

private theorem coheight_eq_of_flat_preimmersion (i : X ⟶ Y) [Flat i] [IsPreimmersion i]
    (x : X) : Order.coheight (i x) = Order.coheight x := by
  letI := isIso_stalkMap_of_flat_preimmersion i x
  have h := (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv.ringKrullDim
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h
  exact WithBot.coe_injective h

open scoped nonZeroDivisors in
private theorem order_eq_of_flat_preimmersion [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (i : X ⟶ Y) [Flat i] [IsPreimmersion i] [IsDominant i] (x : X)
    (a : Y.functionFieldˣ) :
    Scheme.ord (genericStalkMap i a.val) x = Scheme.ord a.val (i x) := by
  let R := Y.presheaf.stalk (i x)
  let S := X.presheaf.stalk x
  letI : IsIso (i.stalkMap x) := isIso_stalkMap_of_flat_preimmersion i x
  let e : R ≃+* S := (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv
  have hdim := coheight_eq_of_flat_preimmersion i x
  by_cases hx : Order.coheight x = 1
  · obtain ⟨r, s, ha⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R) a.val
    have hr : r ≠ 0 := fun h ↦ a.ne_zero (by rw [← ha, h, IsLocalization.mk'_zero])
    have hs := mem_nonZeroDivisors_iff_ne_zero.mp s.property
    rw [← ha, IsFractionRing.mk'_eq_div, map_div₀, genericStalkMap_algebraMap,
      genericStalkMap_algebraMap]
    change Scheme.ord
      (algebraMap S X.functionField (e r) / algebraMap S X.functionField (e s.val)) x = _
    rw [stalkFractionOrder x hx ((map_ne_zero_iff e e.injective).mpr hr) ((map_ne_zero_iff e e.injective).mpr hs),
      stalkFractionOrder (i x) (hdim.trans hx) hr hs, ord_ringEquiv, ord_ringEquiv]
  · have hy : Order.coheight (i x) ≠ 1 := hdim.symm ▸ hx
    exact (Scheme.ord_eq_zero_of_coheight_neq_one hx _).trans
      (Scheme.ord_eq_zero_of_coheight_neq_one hy _).symm

private theorem genericStalkMap_isIso_of_flat_preimmersion
    [IsIntegral X] [IsIntegral Y] (i : X ⟶ Y) [Flat i] [IsPreimmersion i] [IsDominant i] :
    IsIso (genericStalkMap i) := by
  letI := isIso_stalkMap_of_flat_preimmersion i (genericPoint X)
  unfold genericStalkMap
  infer_instance

private def genericStalkAlgEquiv {k : Type u} [Field k] [IsIntegral X] [IsIntegral Y]
    (p : Y ⟶ Spec (.of k)) (i : X ⟶ Y) [IsDominant i] [IsIso (genericStalkMap i)] :
    letI := functionFieldAlgebra p
    letI := functionFieldAlgebra (i ≫ p)
    Y.functionField ≃ₐ[k] X.functionField := by
  letI := functionFieldAlgebra p
  letI := functionFieldAlgebra (i ≫ p)
  refine AlgEquiv.ofRingEquiv (f := (asIso (genericStalkMap i)).commRingCatIsoToRingEquiv) ?_
  intro a
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫
    Y.presheaf.germ ⊤ (genericPoint Y) trivial ≫ genericStalkMap i) a =
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (i ≫ p).appTop ≫
      X.presheaf.germ ⊤ (genericPoint X) trivial) a
  rw [SchemeFoundations.IntegralCurves.germ_top_genericStalkMap,
    Scheme.Hom.comp_appTop, Category.assoc]

private theorem genericFiber_functionFieldTower {k : Type u} [Field k] {T : Scheme.{u}}
    [IsIntegral T] [IsIntegral Y] (p : Y ⟶ Spec (.of k)) (y : Y)
    (q : T ⟶ Spec (Y.residueField y)) :
    letI := residueFieldAlgebra p y
    letI : Algebra (Y.residueField y) T.functionField :=
      functionFieldAlgebra (k := Y.residueField y) q
    letI := functionFieldAlgebra (q ≫ Y.fromSpecResidueField y ≫ p)
    IsScalarTower k (Y.residueField y) T.functionField := by
  letI := residueFieldAlgebra p y
  letI : Algebra (Y.residueField y) T.functionField :=
    functionFieldAlgebra (k := Y.residueField y) q
  letI := functionFieldAlgebra (q ≫ Y.fromSpecResidueField y ≫ p)
  apply IsScalarTower.of_algebraMap_eq'
  change ((Scheme.ΓSpecIso (.of k)).inv ≫
    (q ≫ Y.fromSpecResidueField y ≫ p).appTop ≫
    T.presheaf.germ ⊤ (genericPoint T) trivial).hom =
    ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ Y.Γevaluation y ≫
      (Scheme.ΓSpecIso (Y.residueField y)).inv ≫ q.appTop ≫
      T.presheaf.germ ⊤ (genericPoint T) trivial).hom
  congr 1
  simp only [Scheme.Hom.comp_appTop, Category.assoc, Scheme.fromSpecResidueField,
    Scheme.fromSpecStalk_appTop, Scheme.Γevaluation]
  simp [← Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.evaluation]

private theorem genericFiber_proper (f : X ⟶ Y) [IsProper f] (y : Y) :
    IsProper (f.fiberToSpecResidueField y) := by
  unfold Scheme.Hom.fiberToSpecResidueField
  exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback f (Y.fromSpecResidueField y))
    (inferInstance : IsProper f)

private theorem genericFiber_dimension {k : Type u} [Field k] {V W : Scheme.{u}}
    [IsIntegral V] [IsIntegral W] (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : V ⟶ W) [IsProper f] [IsDominant f] (d : ℕ)
    (hd : topologicalKrullDim W = (d : WithBot ℕ∞))
    (hV : topologicalKrullDim V = ((d + 1 : ℕ) : WithBot ℕ∞))
    [IsIntegral (f.fiber (genericPoint W))] [IsDominant (f.fiberι (genericPoint W))] :
    topologicalKrullDim (f.fiber (genericPoint W)) = 1 := by
  let η := genericPoint W
  let C := f.fiber η
  let q := f.fiberToSpecResidueField η
  let i := f.fiberι η
  letI : IsProper q := genericFiber_proper f η
  letI : Flat i := genericFiber_flat f
  letI : IsIso (genericStalkMap i) := genericStalkMap_isIso_of_flat_preimmersion i
  letI := residueFieldAlgebra p η
  letI : Algebra (W.residueField η) C.functionField :=
    functionFieldAlgebra (k := W.residueField η) q
  letI := functionFieldAlgebra (q ≫ W.fromSpecResidueField η ≫ p)
  letI := functionFieldAlgebra (f ≫ p)
  have hstruct : i ≫ f ≫ p = q ≫ W.fromSpecResidueField η ≫ p := by
    simpa only [Category.assoc] using congrArg (· ≫ p) (f.fiber_fac η)
  have heq : Algebra.trdeg k C.functionField = Algebra.trdeg k V.functionField := by
    have htr := congrArg (fun m : C ⟶ Spec (.of k) ↦
      letI := functionFieldAlgebra m
      Algebra.trdeg k C.functionField) hstruct
    have he :
        (letI := functionFieldAlgebra (i ≫ f ≫ p)
         Algebra.trdeg k C.functionField) = Algebra.trdeg k V.functionField := by
      letI := functionFieldAlgebra (i ≫ f ≫ p)
      exact (genericStalkAlgEquiv (f ≫ p) i).trdeg_eq.symm
    exact htr.symm.trans he
  letI := genericFiber_functionFieldTower p η q
  have ht := trdeg_add_eq k (W.residueField η) (A := C.functionField)
  obtain ⟨n, hn, hn'⟩ := SchemeFoundations.IntegralSchemeDimension.dimension k V (f ≫ p)
  obtain ⟨m, hm, hm'⟩ :=
    SchemeFoundations.IntegralSchemeDimension.dimension (W.residueField η) C q
  obtain ⟨j, hj, hj'⟩ := pointDim_residue_trdeg p η
  have he₁ : n = d + 1 := by exact_mod_cast hn.symm.trans hV
  have he₂ : j = d := by
    change pointDim (genericPoint W) = (j : WithBot ℕ∞) at hj
    rw [pointDim_generic, hd] at hj
    exact_mod_cast hj.symm
  rw [heq, hn', hm', hj'] at ht
  have hs : j + m = n := by exact_mod_cast ht
  have hmo : m = 1 := by omega
  simpa [hmo] using hm

theorem pushPrincipalGenericDegree : pushPrincipalGenericDegreeType.{u} := by
  classical
  intro k _ V W _ _ p _ _ f _ _ d hd hV η C q i
  have h := genericFiber_integral_dominant f
  letI : IsIntegral C := h.1
  letI : IsDominant i := h.2
  letI : IsProper q := genericFiber_proper f η
  letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian q
  letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
  letI : Flat i := genericFiber_flat f
  have hdim : topologicalKrullDim C = 1 := genericFiber_dimension p f d hd hV
  refine ⟨‹IsIntegral C›, ‹IsDominant i›, hdim, ?_⟩
  intro a D hD b
  have hη : pointDim η = (d : WithBot ℕ∞) := (pointDim_generic W).trans hd
  have hsupport : ∀ x : V, D.val x ≠ 0 → pointDim x = (d : WithBot ℕ∞) := by
    intro x hx
    obtain ⟨t, h, ht, hh, hs⟩ := pointDim_add_coheight (f ≫ p) (d + 1) hV x
    have hh' : h = 1 := by exact_mod_cast hh.symm.trans (D.property hx)
    have ht' : t = d := by omega
    simpa [ht'] using ht
  have hother : ∀ y : W, y ≠ η → AlgebraicCycle.map f pointDim pointDim D.val y = 0 := by
    intro y hy
    apply map_eq_zero_of_pointDim
    intro x _ hx
    rw [hsupport x hx]
    exact (pointDim_lt_of_ne_generic p d hd y hy).ne.symm
  have hηsum : AlgebraicCycle.map f pointDim pointDim D.val η =
      ∑ᶠ z : C, (q.residueDegree z : ℤ) * Scheme.ord b.val z := by
    rw [map_apply_eq_finsum]
    let e : C ≃ {x : V // f x = η} := (f.fiberHomeo η).toEquiv
    symm
    refine finsum_eq_of_bijective e e.bijective fun z ↦ ?_
    symm
    change (AlgebraicCycle.mapCoeff f pointDim pointDim (i z) : ℤ) * D.val (i z) = _
    have horder : Scheme.ord b.val z = D.val (i z) :=
      (order_eq_of_flat_preimmersion i z a).trans (hD _).symm
    rw [horder]
    by_cases hz : D.val (i z) = 0
    · rw [hz, mul_zero, mul_zero]
    have hfy : f (i z) = η := (f.fiberHomeo η z).property
    have hdeg : f.residueDegree (i z) = q.residueDegree z := by
      have h := congrArg (fun m : C ⟶ W ↦ m.residueDegree z) (f.fiber_fac η)
      rwa [residueDegree_comp, residueDegree_comp, residueDegree_preimmersion i,
        residueDegree_preimmersion (W.fromSpecResidueField η), mul_one, one_mul] at h
    simp [AlgebraicCycle.mapCoeff, hfy, hη, hsupport _ hz, hdeg]
  refine ⟨hηsum, hother, ?_⟩
  ext y
  change AlgebraicCycle.map f pointDim pointDim D.val y = 0
  by_cases hy : y = η
  · rw [hy, hηsum]
    exact SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves.principalDegreeZero q hdim b
  · exact hother y hy

private theorem functionFieldTower {k : Type u} [Field k] [IsIntegral X] [IsIntegral Y]
    (p : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsDominant f] :
    letI := functionFieldAlgebra p
    letI := functionFieldAlgebra (f ≫ p)
    letI := (genericStalkMap f).hom.toAlgebra
    IsScalarTower k Y.functionField X.functionField := by
  letI := functionFieldAlgebra p
  letI := functionFieldAlgebra (f ≫ p)
  letI := (genericStalkMap f).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ p).appTop ≫
    X.presheaf.germ ⊤ (genericPoint X) trivial).hom =
    ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫
      Y.presheaf.germ ⊤ (genericPoint Y) trivial ≫ genericStalkMap f).hom
  rw [SchemeFoundations.IntegralCurves.germ_top_genericStalkMap,
    Scheme.Hom.comp_appTop, Category.assoc]

private theorem functionField_finite_of_equal_dimension {k : Type u} [Field k]
    [IsIntegral X] [IsIntegral Y] (p : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] [IsDominant f]
    (h : topologicalKrullDim X = topologicalKrullDim Y) :
    letI := (genericStalkMap f).hom.toAlgebra
    Module.Finite Y.functionField X.functionField := by
  letI := functionFieldAlgebra p
  letI := functionFieldAlgebra (f ≫ p)
  letI := (genericStalkMap f).hom.toAlgebra
  letI := functionFieldTower p f
  obtain ⟨a, ha, hta⟩ := SchemeFoundations.IntegralSchemeDimension.dimension k Y p
  obtain ⟨b, hb, htb⟩ := SchemeFoundations.IntegralSchemeDimension.dimension k X (f ≫ p)
  have hab : a = b := by exact_mod_cast ha.symm.trans (h.symm.trans hb)
  have ht := trdeg_add_eq k Y.functionField (A := X.functionField)
  rw [hta, htb, ← hab] at ht
  have H : Algebra.trdeg Y.functionField X.functionField = 0 :=
    Cardinal.eq_of_add_eq_add_left (ht.trans (add_zero _).symm) Cardinal.natCast_lt_aleph0
  letI : Algebra.IsAlgebraic Y.functionField X.functionField := trdeg_eq_zero_iff.mp H
  have hFT : (genericStalkMap f).hom.EssFiniteType := by
    unfold genericStalkMap
    rw [CommRingCat.hom_comp]
    apply RingHom.EssFiniteType.comp _ (LocallyOfFiniteType.stalkMap f (genericPoint X))
    exact (RingHom.FiniteType.of_surjective _
      ((Y.presheaf.stalkCongr (Inseparable.of_eq
        (map_genericPoint f).symm)).commRingCatIsoToRingEquiv.surjective)).essFiniteType
  letI : Algebra.EssFiniteType Y.functionField X.functionField := hFT
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

private theorem pointDim_eq_iff_coheight_eq {k : Type u} [Field k] {V W : Scheme.{u}}
    [IsIntegral V] [IsIntegral W] (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    [QuasiCompact p] (f : V ⟶ W) [IsProper f]
    (hd : topologicalKrullDim V = topologicalKrullDim W) (x : V) :
    pointDim x = pointDim (f x) ↔ Order.coheight x = Order.coheight (f x) := by
  obtain ⟨n, hn, _⟩ := SchemeFoundations.IntegralSchemeDimension.dimension k W p
  obtain ⟨a, h, ha, hh, hx⟩ := pointDim_add_coheight (f ≫ p) n (hd.trans hn) x
  obtain ⟨b, j, hb, hj, hy⟩ := pointDim_add_coheight p n hn (f x)
  rw [ha, hb, hh, hj]
  constructor
  · intro he
    have he' : a = b := by exact_mod_cast he
    exact_mod_cast (show h = j by omega)
  · intro he
    have he' : h = j := by exact_mod_cast he
    exact_mod_cast (show a = b by omega)

open scoped nonZeroDivisors in
private theorem pushPrincipalNormalization {k : Type u} [Field k] {W : Scheme.{u}} [IsIntegral W]
    (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    [IsIntegral (normalization W)] [IsFinite (fromNormalization W)] [IsDominant (fromNormalization W)]
    (hd : topologicalKrullDim (normalization W) = topologicalKrullDim W)
    (a : W.functionFieldˣ) (D : WeilDiv (normalization W)) :
    let ν := fromNormalization W
    letI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian p
    letI : IsLocallyNoetherian (normalization W) := LocallyOfFiniteType.isLocallyNoetherian (ν ≫ p)
    (∀ x, D.val x = Scheme.ord (genericStalkMap ν a.val) x) →
    ∀ y, AlgebraicCycle.map ν pointDim pointDim D.val y = Scheme.ord a.val y := by
  classical
  dsimp only
  let ν := fromNormalization W
  letI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsLocallyNoetherian (normalization W) := LocallyOfFiniteType.isLocallyNoetherian (ν ≫ p)
  intro hD y
  by_cases hy : Order.coheight y = 1
  · let R := W.presheaf.stalk y
    let S := integralClosure R W.functionField
    obtain ⟨i, hi⟩ := DivisorOrdersAndNorms.normalizationStalkModel p y
    obtain ⟨r, s, hrs⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R) a.val
    have hr : r ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero fun hr ↦
      a.ne_zero (by rw [← hrs, hr, IsLocalization.mk'_zero])
    rw [map_apply_eq_finsum, ← finsum_comp_equiv (branchesEquivFiber ν y i hi), ← hrs,
      (DivisorOrdersAndNorms.normalizationOrder p y hy ⟨r, hr⟩ s).2,
      DivisorOrderSpecs.weightedOrder]
    apply finsum_congr
    intro q
    let x := branchesEquivFiber ν y i hi q
    have hx : Order.coheight x.val = 1 := fibre_coheight_eq_one p ν hd x.val (x.property.symm ▸ hy)
    have he : pointDim x.val = pointDim (ν x.val) :=
      (pointDim_eq_iff_coheight_eq p ν hd x.val).2 (hx.trans (x.property.symm ▸ hy).symm)
    change (AlgebraicCycle.mapCoeff ν pointDim pointDim x.val : ℤ) * D.val x.val = _
    rw [hD, ← hrs, branchOrder_eq_schemeOrder ν y i hi q hx ⟨r, hr⟩ s]
    have hdeg : ν.residueDegree x.val = q.1.inertiaDeg R := branch_residueDegree ν y i hi q
    simp only [AlgebraicCycle.mapCoeff, he, ite_eq_left, hdeg]
    rfl
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one hy]
    apply map_eq_zero_of_pointDim
    intro x hxy hx hd'
    have hc := (pointDim_eq_iff_coheight_eq p ν hd x).mp (hxy.symm ▸ hd')
    exact hy (hxy ▸ hc.symm.trans (D.property hx))

private theorem dominant_of_generic_in_range [IsIntegral Y] (f : X ⟶ Y)
    (h : genericPoint Y ∈ Set.range f) : IsDominant f :=
  ⟨(dense_iff_closure_eq.mpr (genericPoint_closure (α := Y))).mono
    (Set.singleton_subset_iff.mpr h)⟩

private theorem fromSpecStalk_dominant (T : Scheme.{u}) [IsIntegral T] (y : T) :
    IsDominant (T.fromSpecStalk y) := by
  apply dominant_of_generic_in_range
  rw [Scheme.range_fromSpecStalk]
  exact genericPoint_specializes y

private theorem genericStalkMap_Spec_algebraMap {R S : CommRingCat.{u}} [IsDomain R] [IsDomain S]
    (φ : R ⟶ S) [IsDominant (Spec.map φ)] (r : R) :
    genericStalkMap (Spec.map φ) (algebraMap R (Spec R).functionField r) =
      algebraMap S (Spec S).functionField (φ r) := by
  change ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ (genericPoint (Spec R)) trivial ≫
    genericStalkMap (Spec.map φ)) r =
    (φ ≫ (Scheme.ΓSpecIso S).inv ≫ (Spec S).presheaf.germ ⊤ (genericPoint (Spec S)) trivial) r
  rw [SchemeFoundations.IntegralCurves.germ_top_genericStalkMap,
    ← Scheme.ΓSpecIso_inv_naturality_assoc]

private theorem genericStalkMap_fromSpecStalk_algebraMap {T : Scheme.{u}} [IsIntegral T]
    (y : T) [IsDominant (T.fromSpecStalk y)] (r : T.presheaf.stalk y) :
    genericStalkMap (T.fromSpecStalk y) (algebraMap (T.presheaf.stalk y) T.functionField r) =
      algebraMap (T.presheaf.stalk y) (Spec (T.presheaf.stalk y)).functionField r := by
  obtain ⟨U, hy, a, rfl⟩ := T.presheaf.exists_germ_eq r
  let R := T.presheaf.stalk y
  let t := T.fromSpecStalk y
  have hη : genericPoint T ∈ U := (genericPoint_specializes y).mem_open U.isOpen hy
  letI : Nonempty U := ⟨⟨y, hy⟩⟩
  have hη' : genericPoint (Spec R) ∈ t ⁻¹ᵁ U := by
    change t (genericPoint (Spec R)) ∈ U
    exact (map_genericPoint t).symm ▸ hη
  letI : Nonempty (t ⁻¹ᵁ U) := ⟨⟨genericPoint _, hη'⟩⟩
  rw [T.algebraMap_germ_eq_germToFunctionField]
  have h := congrArg (fun m : Γ(T, U) ⟶ (Spec R).functionField ↦ m a)
    (germToFunctionField_naturality t U)
  refine h.trans ?_
  change (t.app U ≫ (Spec R).germToFunctionField (t ⁻¹ᵁ U)) a =
    (T.presheaf.germ U y hy ≫ (Scheme.ΓSpecIso R).inv ≫
      (Spec R).presheaf.germ ⊤ (genericPoint (Spec R)) trivial) a
  rw [Scheme.fromSpecStalk_app hy]
  simp only [Scheme.germToFunctionField, Category.assoc]
  have H := (Spec R).presheaf.germ_res (homOfLE (le_top : t ⁻¹ᵁ U ≤ ⊤))
    (genericPoint (Spec R)) hη'
  change (T.presheaf.germ U y hy ≫ (Scheme.ΓSpecIso R).inv ≫
    (Spec R).presheaf.map (homOfLE (le_top : t ⁻¹ᵁ U ≤ ⊤)).op ≫
      (Spec R).presheaf.germ (t ⁻¹ᵁ U) (genericPoint (Spec R)) hη') a = _
  rw [H]

private theorem ord_on_affine_branch {R S : Type u} [CommRing R] [IsLocalRing R] [CommRing S]
    [IsDomain S] [IsNoetherianRing S] [Algebra R S]
    (q : DivisorOrderSpecs.Branches R S)
    (hq : @Order.coheight (Spec (.of S)) (specializationOrder (Spec (.of S))).toPreorder
      ⟨q.1, q.2.1⟩ = 1)
    (a b : S) (ha : a ≠ 0) (hb : b ≠ 0) :
    let T := Spec (.of S)
    letI : Algebra S T.functionField := instAlgebraCarrierFunctionFieldSpec (.of S)
    Scheme.ord (algebraMap S T.functionField a / algebraMap S T.functionField b)
      (⟨q.1, q.2.1⟩ : Spec (.of S)) =
      DivisorOrderSpecs.branchOrder q a - DivisorOrderSpecs.branchOrder q b := by
  let T := Spec (.of S)
  let z : T := ⟨q.1, q.2.1⟩
  letI : q.1.IsPrime := q.2.1
  letI : Algebra S T.functionField := instAlgebraCarrierFunctionFieldSpec (.of S)
  let e := Spec.stalkIso (.of S) z
  let r : S →+* T.presheaf.stalk z :=
    e.inv.hom.comp (algebraMap S (Localization.AtPrime q.1))
  letI : Nonempty (⊤ : T.Opens) := ⟨⟨z, trivial⟩⟩
  have hh (s : S) : algebraMap (T.presheaf.stalk z) T.functionField (r s) =
      algebraMap S T.functionField s := by
    have h := congrArg (fun φ : CommRingCat.of S ⟶ T.presheaf.stalk z ↦ φ s)
      (Spec.algebraMap_stalkIso_inv (R := .of S) z)
    change r s = T.presheaf.germ ⊤ z trivial ((Scheme.ΓSpecIso (.of S)).inv s) at h
    rw [h, T.algebraMap_germ_eq_germToFunctionField]
    rfl
  have hinj : Function.Injective r :=
    e.commRingCatIsoToRingEquiv.symm.injective.comp
      (IsLocalization.injective _ q.1.primeCompl_le_nonZeroDivisors)
  change Scheme.ord _ z = _
  rw [← hh a, ← hh b, stalkFractionOrder z hq
    ((map_ne_zero_iff r hinj).mpr ha) ((map_ne_zero_iff r hinj).mpr hb)]
  have horder (s : S) : Ring.ord (T.presheaf.stalk z) (r s) =
      Ring.ord (Localization.AtPrime q.1) (algebraMap S (Localization.AtPrime q.1) s) :=
    ord_ringEquiv e.commRingCatIsoToRingEquiv.symm _
  unfold DivisorOrderSpecs.branchOrder
  rw [horder a, horder b]

private theorem genericStalkMap_congr [IsIntegral X] [IsIntegral Y]
    {f g : X ⟶ Y} [IsDominant f] [IsDominant g] (h : f = g) :
    genericStalkMap f = genericStalkMap g := by
  subst g
  rfl

private theorem genericStalkMap_comp [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsDominant f] [IsDominant g] :
    genericStalkMap (f ≫ g) = genericStalkMap g ≫ genericStalkMap f :=
  SchemeFoundations.IntegralCurves.genericStalkMap_comp f g

/-- Codimension-one norm formula on a finite map of normal integral schemes. -/
private theorem finiteNormal_norm_fibre {k : Type u} [Field k] {V W : Scheme.{u}}
    [IsIntegral V] [IsIntegral W] (p : W ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] (f : V ⟶ W) [IsFinite f] [IsDominant f]
    (hV : V.IsNormal) (hW : W.IsNormal)
    (hd : topologicalKrullDim V = topologicalKrullDim W)
    (y : W) (hy : Order.coheight y = 1) (a : V.functionFieldˣ) :
    letI := (genericStalkMap f).hom.toAlgebra
    letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
    letI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian p
    Scheme.ord (Algebra.norm W.functionField a.val) y =
      ∑ᶠ x : {x : V // f x = y}, (f.residueDegree x.val : ℤ) * Scheme.ord a.val x.val := by
  classical
  dsimp only
  let L := V.functionField
  let K := W.functionField
  let R := W.presheaf.stalk y
  letI : Algebra K L := (genericStalkMap f).hom.toAlgebra
  letI : Module.Finite K L := functionField_finite_of_equal_dimension p f hd
  letI : Algebra R L := Algebra.compHom L (algebraMap R K)
  letI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
  letI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsIntegrallyClosed R := (hW y).2
  let S := integralClosure R L
  let T := Spec (.of S)
  let m : T ⟶ Spec R := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let j := W.fromSpecStalk y
  letI : Module.Finite R S := (DivisorOrdersAndNorms.localIntegralClosure p y hy L).1
  letI : IsNoetherianRing S := IsNoetherianRing.of_finite R S
  letI : IsFractionRing S L := integralClosure.isFractionRing_of_finite_extension K L
  obtain ⟨i, hi⟩ := finiteNormalStalkModel hV f y
  letI : IsPreimmersion i := MorphismProperty.of_isPullback hi.flip
    (inferInstance : IsPreimmersion j)
  letI : Flat i := MorphismProperty.of_isPullback hi.flip (flat_fromSpecStalk W y)
  letI : IsDominant j := fromSpecStalk_dominant W y
  letI : IsDominant m := by
    constructor
    change DenseRange (PrimeSpectrum.comap (algebraMap R S))
    have hRL : Function.Injective (algebraMap R L) :=
      (algebraMap K L).injective.comp (IsFractionRing.injective R K)
    rw [IsScalarTower.algebraMap_eq R S L] at hRL
    have hRS : Function.Injective (algebraMap R S) :=
      fun _ _ h ↦ hRL (congrArg (algebraMap S L) h)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp hRS]
    exact bot_le
  have hmap : f (i (genericPoint T)) = genericPoint W := by
    calc
      f (i (genericPoint T)) = j (m (genericPoint T)) :=
        congrArg (fun φ : T ⟶ W ↦ φ (genericPoint T)) hi.w
      _ = _ := by rw [map_genericPoint m, map_genericPoint j]
  letI : IsDominant i := by
    apply dominant_of_generic_in_range
    refine ⟨genericPoint T, ?_⟩
    have hc := coheight_le_of_equal_dimension p f hd (i (genericPoint T))
    rw [hmap, (coheight_eq_zero_iff_generic W _).mpr rfl] at hc
    exact (coheight_eq_zero_iff_generic V _).mp (nonpos_iff_eq_zero.mp hc)
  letI : IsIso (genericStalkMap i) := genericStalkMap_isIso_of_flat_preimmersion i
  letI : Algebra S T.functionField := instAlgebraCarrierFunctionFieldSpec (.of S)
  letI : IsFractionRing S T.functionField := functionField_isFractionRing_of_affine (.of S)
  let e : T.functionField ≃ₐ[S] L := IsLocalization.algEquiv (nonZeroDivisors S) _ _
  let g : L ≃+* T.functionField := (asIso (genericStalkMap i)).commRingCatIsoToRingEquiv
  -- The two identifications of the function field of the stalk model agree over K,
  -- which suffices for the norm calculation.
  let α := g.trans e.toRingEquiv
  have hK : α.toRingHom.comp (algebraMap K L) = algebraMap K L := by
    apply IsFractionRing.ringHom_ext (A := R)
    intro r
    have h := congrArg (fun φ : K ⟶ T.functionField ↦ φ (algebraMap R K r))
      (genericStalkMap_congr (show i ≫ f = m ≫ j from hi.w))
    rw [genericStalkMap_comp i f, genericStalkMap_comp m j, CommRingCat.comp_apply,
      CommRingCat.comp_apply] at h
    change genericStalkMap i (genericStalkMap f (algebraMap R K r)) =
      genericStalkMap m (genericStalkMap j (algebraMap R K r)) at h
    rw [genericStalkMap_fromSpecStalk_algebraMap y r, genericStalkMap_Spec_algebraMap] at h
    change e (g (algebraMap K L (algebraMap R K r))) = _
    change g (algebraMap K L (algebraMap R K r)) =
      algebraMap S T.functionField (algebraMap R S r) at h
    rw [h, e.commutes, ← IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R K L]
  let E : L ≃ₐ[K] L := AlgEquiv.ofRingEquiv (f := α)
    (fun x ↦ congrArg (fun φ : K →+* L ↦ φ x) hK)
  obtain ⟨r, s, hsn, hrs⟩ := IsFractionRing.div_surjective S (α a.val)
  have hs : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hsn
  have hr : r ≠ 0 := fun hr ↦ a.ne_zero (α.injective (by simp [← hrs, hr]))
  have hga : g a.val = algebraMap S T.functionField r / algebraMap S T.functionField s := by
    apply e.injective
    rw [map_div₀, e.commutes, e.commutes]
    exact hrs.symm
  rw [← Algebra.norm_eq_of_algEquiv E a.val, show E a.val = α a.val from rfl, ← hrs,
    DivisorOrdersAndNorms.normOrder p y hy L r s hr hs, DivisorOrderSpecs.weightedOrder]
  refine finsum_eq_of_bijective (branchesEquivFiber f y i hi) (branchesEquivFiber f y i hi).bijective
    fun q ↦ ?_
  let x := branchesEquivFiber f y i hi q
  let z : T := ⟨q.1, q.2.1⟩
  have hx := fibre_coheight_eq_one p f hd x.val (x.property.symm ▸ hy)
  have hz : Order.coheight z = 1 := (coheight_eq_of_flat_preimmersion i z).symm.trans hx
  rw [← branch_residueDegree f y i hi q, ← ord_on_affine_branch q hz r s hr hs, ← hga]
  exact congrArg ((f.residueDegree x.val : ℤ) * ·) (order_eq_of_flat_preimmersion i z a)

private theorem norm_naturality_of_square {A B C D : Scheme.{u}}
    [IsIntegral A] [IsIntegral B] [IsIntegral C] [IsIntegral D]
    (f : A ⟶ B) (g : C ⟶ D) (i : C ⟶ A) (j : D ⟶ B)
    [IsDominant f] [IsDominant g] [IsDominant i] [IsDominant j]
    [IsIso (genericStalkMap i)] [IsIso (genericStalkMap j)]
    (h : g ≫ j = i ≫ f) (a : A.functionField) :
    letI := (genericStalkMap f).hom.toAlgebra
    letI := (genericStalkMap g).hom.toAlgebra
    genericStalkMap j (Algebra.norm B.functionField a) =
      Algebra.norm D.functionField (genericStalkMap i a) := by
  letI := (genericStalkMap f).hom.toAlgebra
  letI := (genericStalkMap g).hom.toAlgebra
  let e₁ := (asIso (genericStalkMap j)).commRingCatIsoToRingEquiv
  let e₂ := (asIso (genericStalkMap i)).commRingCatIsoToRingEquiv
  have hmap := genericStalkMap_congr h
  rw [genericStalkMap_comp g j, genericStalkMap_comp i f] at hmap
  have h' : (algebraMap D.functionField C.functionField).comp e₁ =
      e₂.toRingHom.comp (algebraMap B.functionField A.functionField) :=
    congrArg CommRingCat.Hom.hom hmap
  change e₁ (Algebra.norm B.functionField a) = Algebra.norm D.functionField (e₂ a)
  rw [Algebra.norm_eq_of_equiv_equiv e₁ e₂ h' a, RingEquiv.apply_symm_apply]

private theorem normal_of_openImmersion [IsIntegral X] (i : X ⟶ Y) [IsOpenImmersion i]
    (h : Y.IsNormal) : X.IsNormal := by
  intro x
  letI : IsIntegrallyClosed (Y.presheaf.stalk (i x)) := (h _).2
  exact ⟨inferInstance, IsIntegrallyClosed.of_equiv (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv⟩

private theorem normal_norm_fibre {k : Type u} [Field k] {V W : Scheme.{u}}
    [IsIntegral V] [IsIntegral W] (p : W ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] (f : V ⟶ W) [IsProper f] [IsDominant f]
    (hV : V.IsNormal) (hW : W.IsNormal)
    (hd : topologicalKrullDim V = topologicalKrullDim W)
    (y : W) (hy : Order.coheight y = 1) (a : V.functionFieldˣ) :
    letI := (genericStalkMap f).hom.toAlgebra
    letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
    letI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian p
    Scheme.ord (Algebra.norm W.functionField a.val) y =
      ∑ᶠ x : {x : V // f x = y}, (f.residueDegree x.val : ℤ) * Scheme.ord a.val x.val := by
  classical
  dsimp only
  letI := (genericStalkMap f).hom.toAlgebra
  letI : Module.Finite W.functionField V.functionField := functionField_finite_of_equal_dimension p f hd
  letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
  letI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨U, hyU, hfin⟩ := finiteNearCodimensionOne p f hd y hy
  let U' := f ⁻¹ᵁ U
  let f' := f ∣_ U
  let i := U'.ι
  let j := U.ι
  let q := j ≫ p
  let y' : U.toScheme := ⟨y, hyU⟩
  letI : Nonempty U := ⟨y'⟩
  have hη : f (genericPoint V) ∈ U :=
    (map_genericPoint f).symm ▸ ((genericPoint_spec W).mem_open_set_iff U.isOpen).mpr
      ⟨y, Set.mem_univ _, hyU⟩
  letI : Nonempty U' := ⟨⟨genericPoint V, hη⟩⟩
  letI : IsIntegral U := inferInstance
  letI : IsIntegral U' := inferInstance
  letI : IsFinite f' := hfin
  letI : IsDominant i := dominant_of_generic_in_range i ⟨⟨genericPoint V, hη⟩, rfl⟩
  letI : IsDominant j := dominant_of_generic_in_range j ⟨⟨genericPoint W, map_genericPoint f ▸ hη⟩, rfl⟩
  have H : f' ≫ j = i ≫ f := morphismRestrict_ι f U
  letI : IsDominant f' := by
    apply dominant_of_generic_in_range
    refine ⟨genericPoint U', j.isEmbedding.injective ?_⟩
    rw [map_genericPoint j]
    change (f' ≫ j) (genericPoint U') = _
    rw [H, Scheme.Hom.comp_apply, map_genericPoint i, map_genericPoint f]
  letI : IsIso (genericStalkMap i) := genericStalkMap_isIso_of_flat_preimmersion i
  letI : IsIso (genericStalkMap j) := genericStalkMap_isIso_of_flat_preimmersion j
  letI : IsNoetherian W := noetherianOfFiniteType p
  have hc : IsCompact (U : Set W) := NoetherianSpace.isCompact _
  letI : CompactSpace U := isCompact_iff_compactSpace.mp hc
  letI : QuasiCompact q := quasiCompact_of_compactSpace q
  letI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian q
  letI : IsLocallyNoetherian U' := LocallyOfFiniteType.isLocallyNoetherian (f' ≫ q)
  have hdim : topologicalKrullDim U' = topologicalKrullDim U :=
    (SchemeFoundations.IntegralSchemeDimension.open_dimension k V (f ≫ p) U').trans
      (hd.trans (SchemeFoundations.IntegralSchemeDimension.open_dimension k W p U).symm)
  letI := (genericStalkMap f').hom.toAlgebra
  let a' := Units.map (genericStalkMap i).hom.toMonoidHom a
  let b := Units.mk0 (Algebra.norm W.functionField a.val) (Algebra.norm_ne_zero_iff.mpr a.ne_zero)
  have hy' : Order.coheight y' = 1 := (coheight_eq_of_flat_preimmersion j y').symm.trans hy
  have hnorm := norm_naturality_of_square f f' i j H a.val
  have hb := order_eq_of_flat_preimmersion j y' b
  change Scheme.ord (genericStalkMap j (Algebra.norm W.functionField a.val)) y' =
    Scheme.ord (Algebra.norm W.functionField a.val) y at hb
  rw [hnorm] at hb
  change Scheme.ord (Algebra.norm U.toScheme.functionField a'.val) y' =
    Scheme.ord (Algebra.norm W.functionField a.val) y at hb
  rw [finiteNormal_norm_fibre q f' (normal_of_openImmersion i hV)
    (normal_of_openImmersion j hW) hdim y' hy' a'] at hb
  rw [← hb]
  let e : {x : U' // f' x = y'} ≃ {x : V // f x = y} := by
    refine Equiv.ofBijective (fun x ↦ ⟨i x.val, ?_⟩) ⟨?_, ?_⟩
    · have he := (congrArg (fun φ : U'.toScheme ⟶ W ↦ φ x.val) H).symm
      exact he.trans (congrArg j x.property)
    · intro x z h
      exact Subtype.ext (i.isEmbedding.injective
        (congrArg (fun t : {x : V // f x = y} ↦ t.val) h))
    · intro x
      have hx : x.val ∈ U' := by change f x.val ∈ U; rw [x.property]; exact hyU
      let z : U' := ⟨x.val, hx⟩
      have hz : f' z = y' := by
        apply j.isEmbedding.injective
        exact (congrArg (fun φ : U'.toScheme ⟶ W ↦ φ z) H).trans x.property
      exact ⟨⟨z, hz⟩, Subtype.ext rfl⟩
  refine finsum_eq_of_bijective e e.bijective fun x ↦ ?_
  change (f'.residueDegree x.val : ℤ) * Scheme.ord a'.val x.val =
    (f.residueDegree (i x.val) : ℤ) * Scheme.ord a.val (i x.val)
  rw [show Scheme.ord a'.val x.val = Scheme.ord a.val (i x.val) from
    order_eq_of_flat_preimmersion i x.val a]
  have he := congrArg (fun φ : U'.toScheme ⟶ W ↦ φ.residueDegree x.val) H
  rw [residueDegree_comp, residueDegree_comp, residueDegree_preimmersion i,
    residueDegree_preimmersion j, one_mul, mul_one] at he
  rw [he]

private theorem pushPrincipalNorm_normal {k : Type u} [Field k] {V W : Scheme.{u}}
    [IsIntegral V] [IsIntegral W] (p : W ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] (f : V ⟶ W) [IsProper f] [IsDominant f]
    (hV : V.IsNormal) (hW : W.IsNormal)
    (hd : topologicalKrullDim V = topologicalKrullDim W)
    (a : V.functionFieldˣ) (D : WeilDiv V) :
    letI := (genericStalkMap f).hom.toAlgebra
    letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
    letI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian p
    (∀ x, D.val x = Scheme.ord a.val x) →
    ∀ y, AlgebraicCycle.map f pointDim pointDim D.val y = Scheme.ord (Algebra.norm W.functionField a.val) y := by
  classical
  letI := (genericStalkMap f).hom.toAlgebra
  letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
  letI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian p
  intro hD y
  by_cases hy : Order.coheight y = 1
  · rw [normal_norm_fibre p f hV hW hd y hy a, map_apply_eq_finsum]
    apply finsum_congr
    intro x
    have hxy : Order.coheight (f x.val) = 1 := x.property.symm ▸ hy
    have h := fibre_coheight_eq_one p f hd x.val hxy
    have he := (pointDim_eq_iff_coheight_eq p f hd x.val).2 (h.trans hxy.symm)
    simp [AlgebraicCycle.mapCoeff, he, hD]
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one hy]
    apply map_eq_zero_of_pointDim
    intro x hxy hx hd'
    have hc := (pointDim_eq_iff_coheight_eq p f hd x).mp (hxy.symm ▸ hd')
    exact hy (hxy ▸ hc.symm.trans (D.property hx))

private theorem integral_image (f : X ⟶ Y) [QuasiCompact f] [IsIntegral X] :
    IsIntegral f.image := by
  haveI : IsReduced f.image := by
    constructor
    intro U
    constructor
    intro a ha
    apply TopCat.Presheaf.section_ext f.image.sheaf U a 0
    intro x hx
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
      (Y.isBasis_affineOpens.of_isInducing f.imageι.isEmbedding.isInducing).exists_subset_of_mem_open
        hx U.isOpen
    obtain ⟨T, hT, hTW⟩ := hW
    subst W
    let A := f.imageι ⁻¹ᵁ T
    letI : _root_.IsReduced Γ(f.image, A) :=
      isReduced_of_injective (f.toImage.app A).hom (f.toImage_app_injective ⟨T, hT⟩)
    have hAU : A ≤ U := hWU
    have hxA : x ∈ A := hxW
    let ρ := f.image.presheaf.map (homOfLE hAU).op
    have hz : ρ a = 0 := (ha.map ρ.hom).eq_zero
    change f.image.presheaf.germ U x hx a = f.image.presheaf.germ U x hx 0
    rw [← f.image.presheaf.germ_res (homOfLE hAU) x hxA]
    change f.image.presheaf.germ A x hxA (ρ a) = f.image.presheaf.germ A x hxA (ρ 0)
    simp only [hz, map_zero]
  have h := (IrreducibleSpace.isIrreducible_univ X).image f.toImage f.toImage.continuous.continuousOn
  rw [Set.image_univ] at h
  have h' := h.closure
  rw [f.toImage.denseRange.closure_range] at h'
  letI : IrreducibleSpace f.image := (irreducibleSpace_def f.image).mpr h'
  exact isIntegral_of_irreducibleSpace_of_isReduced f.image

private theorem properPush_cutWeil {k : Type u} [Field k] {V W : Scheme.{u}}
    [IsIntegral V] (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : V ⟶ W) [IsProper f] (r : ℤ)
    (hd : HasDimension (topologicalKrullDim V) (r + 1)) (D : WeilDiv V) :
    letI := QuasiCompact.compactSpace_of_compactSpace p
    letI := QuasiCompact.compactSpace_of_compactSpace (f ≫ p)
    properPush f r (cutCycle r D.val) = cutCycle r (AlgebraicCycle.map f pointDim pointDim D.val) := by
  letI := QuasiCompact.compactSpace_of_compactSpace p
  letI := QuasiCompact.compactSpace_of_compactSpace (f ≫ p)
  classical
  have hs : D.val.support ⊆ {x | HasDimension (pointDim x) r} := by
    intro x hx
    obtain ⟨d, h, h₁, h₂, h₃⟩ := pointDim_add_coheight (f ≫ p) (r + 1).toNat hd.2 x
    have hh : h = 1 := by exact_mod_cast h₂.symm.trans (D.property hx)
    have hr : 0 ≤ r := by omega
    have hrd : d = r.toNat := by omega
    exact ⟨hr, h₁.trans (by rw [hrd])⟩
  have h := SchemeFoundations.ChowCycleGroups.properPushMap f r (cutCycle r D.val)
  rw [toCycle_cutCycle _ hs] at h
  ext y
  exact (toCycle_apply_of_dim _ y).symm.trans (DFunLike.congr_fun h y.val)

private theorem principalImage_eq_properPush {k : Type u} [Field k] {V W : Scheme.{u}}
    [IsIntegral V] (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (i : V ⟶ W) [IsClosedImmersion i] (r : ℤ)
    (hd : HasDimension (topologicalKrullDim V) (r + 1)) (D : WeilDiv V) :
    letI := QuasiCompact.compactSpace_of_compactSpace p
    letI := QuasiCompact.compactSpace_of_compactSpace (i ≫ p)
    principalImage r i D = properPush i r (cutCycle r D.val) :=
  (properPush_cutWeil p i r hd D).symm

private theorem properPush_congr {f g : X ⟶ Y} [IsProper f] [IsProper g]
    (h : f = g) (r : ℤ) : properPush f r = properPush g r := by
  subst g
  rfl

private theorem properPushPreserves_of_principal_cases
    (hnorm : pushPrincipalNormType.{u}) (hcurve : pushPrincipalGenericDegreeType.{u})
    (hlarge : pushPrincipalLargeDropType.{u}) : properPushPreservesType.{u} := by
  classical
  intro k _ X Y p _ _ f _ r
  letI : IsNoetherian X := noetherianOfFiniteType (f ≫ p)
  letI : IsNoetherian Y := noetherianOfFiniteType p
  let A := RationalEquivalence X r
  let B := RationalEquivalence Y r
  change A ≤ B.comap (properPush f r)
  apply (AddSubgroup.closure_le _).mpr
  rintro c ⟨V, i, hi, hV, hd, D, hD, rfl⟩
  letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (i ≫ f ≫ p)
  let h : V ⟶ Y := i ≫ f
  let W := h.image
  let j : W ⟶ Y := h.imageι
  let g : V ⟶ W := h.toImage
  have hgj : g ≫ j = i ≫ f := h.toImage_imageι
  letI : IsIntegral W := integral_image h
  letI : IsProper g := by
    letI : IsProper (g ≫ j) := hgj.symm ▸ (inferInstance : IsProper h)
    exact IsProper.of_comp g j
  letI : IsDominant g := inferInstanceAs (IsDominant h.toImage)
  letI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (j ≫ p)
  letI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (j ≫ p)
  change properPush f r (principalImage r i D) ∈ B
  rw [principalImage_eq_properPush (f ≫ p) i r hd D, ← AddMonoidHom.comp_apply,
    ← properPushComp p i f r, ← properPush_congr hgj r, properPushComp p g j r, AddMonoidHom.comp_apply,
    properPush_cutWeil (j ≫ p) g r hd D]
  obtain ⟨d, hdimW, _⟩ := SchemeFoundations.IntegralSchemeDimension.dimension k W (j ≫ p)
  let e := (r + 1).toNat
  have hdimV : topologicalKrullDim V = (e : WithBot ℕ∞) := hd.2
  have hde : d ≤ e := by
    have hle := pointDim_map_le (j ≫ p) g (genericPoint V)
    rw [map_genericPoint g, pointDim_generic, pointDim_generic, hdimW, hdimV] at hle
    exact_mod_cast hle
  rcases Nat.eq_or_lt_of_le hde with heq | hlt
  · have hdim : topologicalKrullDim V = topologicalKrullDim W :=
      hdimV.trans (heq ▸ hdimW.symm)
    letI : Algebra W.functionField V.functionField := (genericStalkMap g).hom.toAlgebra
    obtain ⟨hfin, hmap⟩ := hnorm (j ≫ p) g hdim
    letI := hfin
    obtain ⟨a, ha⟩ := hD
    let b : W.functionFieldˣ := Units.mk0 (Algebra.norm W.functionField a.val)
      (Algebra.norm_ne_zero_iff.mpr a.ne_zero)
    let E := principalWeilOf W (SchemeFoundations.CartierAndWeilDivisors.principalWeilLocallyFinite W)
      (Additive.ofMul b)
    have hnormeq : AlgebraicCycle.map g pointDim pointDim D.val = E.val := by
      ext y
      exact hmap a D ha y
    have hw : HasDimension (topologicalKrullDim W) (r + 1) := ⟨hd.1, hdim.symm.trans hd.2⟩
    rw [hnormeq, ← principalImage_eq_properPush p j r hw E]
    apply AddSubgroup.subset_closure
    exact ⟨W, j, inferInstance, inferInstance, hw, E, ⟨b, fun _ ↦ rfl⟩, rfl⟩
  · have hz : AlgebraicCycle.map g pointDim pointDim D.val = 0 := by
      by_cases h1 : d + 1 = e
      · obtain ⟨_, _, _, H⟩ := hcurve (j ≫ p) g d hdimW (h1 ▸ hdimV)
        obtain ⟨a, ha⟩ := hD
        exact (H a D ha).2.2
      · exact hlarge (j ≫ p) g d e hdimW hdimV (by omega) D
    rw [hz, show cutCycle r (0 : AlgebraicCycle W ℤ) = 0 from Finsupp.ext fun _ ↦ rfl, map_zero]
    exact B.zero_mem

private theorem genericStalkMap_normalization_isIso (T : Scheme.{u}) [IsIntegral T]
    [IsIntegral (normalization T)] [IsDominant (fromNormalization T)] :
    IsIso (genericStalkMap (fromNormalization T)) := by
  let a := genericPointMorphism T
  let j := a.toNormalization
  have h := NormalizationAffineComparison.genericPullback T
  letI : Flat a := flat_fromSpecStalk T (genericPoint T)
  letI : Flat j := MorphismProperty.of_isPullback h.flip (inferInstance : Flat a)
  letI : IsPreimmersion j := MorphismProperty.of_isPullback h.flip (inferInstance : IsPreimmersion a)
  letI : IsDominant a := fromSpecStalk_dominant T (genericPoint T)
  letI : IsIso (genericStalkMap a) := genericStalkMap_isIso_of_flat_preimmersion a
  letI : IsIso (genericStalkMap j) := genericStalkMap_isIso_of_flat_preimmersion j
  have hmap := genericStalkMap_congr a.toNormalization_fromNormalization
  rw [genericStalkMap_comp] at hmap
  letI : IsIso (genericStalkMap (fromNormalization T) ≫ genericStalkMap j) := hmap.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ (genericStalkMap j)

private theorem dimension_normalization {k : Type u} [Field k] (T : Scheme.{u}) [IsIntegral T]
    (p : T ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    [IsIntegral (normalization T)] [IsFinite (fromNormalization T)] [IsDominant (fromNormalization T)] :
    topologicalKrullDim (normalization T) = topologicalKrullDim T := by
  let ν := fromNormalization T
  letI : IsIso (genericStalkMap ν) := genericStalkMap_normalization_isIso T
  letI := functionFieldAlgebra p
  letI := functionFieldAlgebra (ν ≫ p)
  obtain ⟨d, hd, hd'⟩ := SchemeFoundations.IntegralSchemeDimension.dimension k T p
  obtain ⟨e, he, he'⟩ := SchemeFoundations.IntegralSchemeDimension.dimension k (normalization T) (ν ≫ p)
  have h := (genericStalkAlgEquiv p ν).trdeg_eq
  rw [hd', he'] at h
  have hde : d = e := by exact_mod_cast h
  rw [he, hd, hde]

private theorem weil_support_dim {k : Type u} [Field k] [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (n : ℕ) (hn : topologicalKrullDim X = (n : WithBot ℕ∞)) (D : WeilDiv X) :
    D.val.support ⊆ {x | HasDimension (pointDim x) ((n : ℤ) - 1)} := by
  intro x hx
  obtain ⟨d, h, hd, hh, he⟩ := pointDim_add_coheight p n hn x
  have hh' : h = 1 := by exact_mod_cast hh.symm.trans (D.property hx)
  exact ⟨by omega, hd.trans (by congr 1; omega)⟩

private theorem map_comp_of_dimension {k : Type u} [Field k]
    (p : Z ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsProper f] [IsProper g]
    (D : AlgebraicCycle X ℤ) (r : ℤ) (hD : D.support ⊆ {x | HasDimension (pointDim x) r}) :
    AlgebraicCycle.map (f ≫ g) pointDim pointDim D =
      AlgebraicCycle.map g pointDim pointDim (AlgebraicCycle.map f pointDim pointDim D) := by
  classical
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace ((f ≫ g) ≫ p)
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (g ≫ p)
  letI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace p
  let c := cutCycle r D
  have hc : toCycle c = D := toCycle_cutCycle D hD
  calc
    _ = toCycle (properPush (f ≫ g) r c) := by
      rw [SchemeFoundations.ChowCycleGroups.properPushMap, hc]
    _ = toCycle (properPush g r (properPush f r c)) := by
      rw [properPushComp p f g r, AddMonoidHom.comp_apply]
    _ = _ := by rw [SchemeFoundations.ChowCycleGroups.properPushMap,
      SchemeFoundations.ChowCycleGroups.properPushMap, hc]

private theorem map_congr {f g : X ⟶ Y} [QuasiCompact f] [QuasiCompact g] (h : f = g)
    (D : AlgebraicCycle X ℤ) :
    AlgebraicCycle.map f pointDim pointDim D = AlgebraicCycle.map g pointDim pointDim D := by
  subst g
  rfl

theorem pushPrincipalNorm : pushPrincipalNormType.{u} := by
  classical
  intro k _ V W _ _ p _ _ f _ _ hd
  letI := (genericStalkMap f).hom.toAlgebra
  letI : Module.Finite W.functionField V.functionField := functionField_finite_of_equal_dimension p f hd
  letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
  letI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian p
  refine ⟨inferInstance, ?_⟩
  let N := normalization V
  let M := normalization W
  let i := fromNormalization V
  let j := fromNormalization W
  obtain ⟨hN, hNi, hNf, hNs, _⟩ := FiniteNormalizationTheorem.finiteNormalization k V (f ≫ p)
  obtain ⟨hM, hMi, hMf, hMs, _⟩ := FiniteNormalizationTheorem.finiteNormalization k W p
  letI : IsIntegral N := hNi
  letI : IsIntegral M := hMi
  letI : IsFinite i := hNf
  letI : IsFinite j := hMf
  letI : IsDominant i := ⟨hNs.denseRange⟩
  letI : IsDominant j := ⟨hMs.denseRange⟩
  letI : IsIso (genericStalkMap i) := genericStalkMap_normalization_isIso V
  letI : IsIso (genericStalkMap j) := genericStalkMap_normalization_isIso W
  letI : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian (i ≫ f ≫ p)
  letI : IsLocallyNoetherian M := LocallyOfFiniteType.isLocallyNoetherian (j ≫ p)
  obtain ⟨g, hg, _⟩ := NormalizationDominantFactorization.existsUnique_factorization_of_isIntegral hN (i ≫ f)
  letI : IsProper g := by
    letI : IsProper (g ≫ j) := hg.symm ▸ (inferInstance : IsProper (i ≫ f))
    exact IsProper.of_comp g j
  have hdimV := dimension_normalization V (f ≫ p)
  have hdimW := dimension_normalization W p
  have hgη : j (g (genericPoint N)) = genericPoint W := by
    change (g ≫ j) (genericPoint N) = genericPoint W
    rw [hg, map_genericPoint (i ≫ f)]
  letI : IsDominant g := by
    apply dominant_of_generic_in_range
    refine ⟨genericPoint N, ?_⟩
    have hc := coheight_le_of_equal_dimension p j hdimW (g (genericPoint N))
    rw [hgη, (coheight_eq_zero_iff_generic W _).mpr rfl] at hc
    exact (coheight_eq_zero_iff_generic M _).mp (nonpos_iff_eq_zero.mp hc)
  have hdim : topologicalKrullDim N = topologicalKrullDim M := hdimV.trans (hd.trans hdimW.symm)
  obtain ⟨n, hn, _⟩ := SchemeFoundations.IntegralSchemeDimension.dimension k V (f ≫ p)
  letI := (genericStalkMap g).hom.toAlgebra
  intro a D hD y
  let a' := Units.map (genericStalkMap i).hom.toMonoidHom a
  let b := Units.mk0 (Algebra.norm W.functionField a.val) (Algebra.norm_ne_zero_iff.mpr a.ne_zero)
  let b' := Units.map (genericStalkMap j).hom.toMonoidHom b
  let D' := principalWeilOf N (SchemeFoundations.CartierAndWeilDivisors.principalWeilLocallyFinite N)
    (Additive.ofMul a')
  let E' := principalWeilOf M (SchemeFoundations.CartierAndWeilDivisors.principalWeilLocallyFinite M)
    (Additive.ofMul b')
  have hDs : D'.val.support ⊆ {x | HasDimension (pointDim x) ((n : ℤ) - 1)} :=
    weil_support_dim (i ≫ f ≫ p) n (hdimV.trans hn) D'
  have hNi : AlgebraicCycle.map i pointDim pointDim D'.val = D.val := by
    ext x
    exact (pushPrincipalNormalization (f ≫ p) hdimV a D' (fun _ ↦ rfl) x).trans (hD x).symm
  have hMg : AlgebraicCycle.map g pointDim pointDim D'.val = E'.val := by
    ext x
    have h := pushPrincipalNorm_normal (j ≫ p) g hN hM hdim a' D' (fun _ ↦ rfl) x
    exact h.trans (congrArg (fun t : M.functionField ↦ Scheme.ord t x)
      (norm_naturality_of_square f g i j hg a.val).symm)
  have hmaps : AlgebraicCycle.map f pointDim pointDim D.val =
      AlgebraicCycle.map j pointDim pointDim E'.val := by
    calc
      _ = AlgebraicCycle.map f pointDim pointDim (AlgebraicCycle.map i pointDim pointDim D'.val) :=
        congrArg (AlgebraicCycle.map f pointDim pointDim) hNi.symm
      _ = AlgebraicCycle.map (i ≫ f) pointDim pointDim D'.val :=
        (map_comp_of_dimension p i f D'.val _ hDs).symm
      _ = AlgebraicCycle.map (g ≫ j) pointDim pointDim D'.val := map_congr hg.symm _
      _ = AlgebraicCycle.map j pointDim pointDim (AlgebraicCycle.map g pointDim pointDim D'.val) :=
        map_comp_of_dimension p g j D'.val _ hDs
      _ = _ := congrArg (AlgebraicCycle.map j pointDim pointDim) hMg
  rw [hmaps]
  exact pushPrincipalNormalization p hdimW b E' (fun _ ↦ rfl) y

theorem properPushPreserves : properPushPreservesType.{u} :=
  properPushPreserves_of_principal_cases pushPrincipalNorm pushPrincipalGenericDegree pushPrincipalLargeDrop

theorem chowPushExists : chowPushExistsType.{u} :=
  chowPushExists_of_preserves properPushPreserves

end

end SchemeFoundations.ProperPushforwardOnChow
