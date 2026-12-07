import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralCurves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalSchemes

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace SchemeFoundations.IntegralCurves

universe u

open SchemeFoundations.Specs.IntegralSchemeDimension (functionFieldAlgebra)

abbrev IsCurve : Specs.IntegralCurves.isCurveType.{u} := @Specs.IntegralCurves.isCurve
abbrev Nonconstant : Specs.IntegralCurves.nonconstantType.{u} := @Specs.IntegralCurves.nonconstant
abbrev NormalProperCurve : Specs.IntegralCurves.normalProperCurveType.{u} := Specs.IntegralCurves.NormalProperCurve
abbrev curveHom : Specs.IntegralCurves.curveHomType.{u} := @Specs.IntegralCurves.curveHom
abbrev FieldExtension : Specs.IntegralCurves.fieldExtensionType.{u} := Specs.IntegralCurves.FieldExtension
abbrev fieldHom : Specs.IntegralCurves.fieldHomType.{u} := @Specs.IntegralCurves.fieldHom
noncomputable abbrev genericStalkMap : Specs.IntegralCurves.genericStalkMapType.{u} :=
  @Specs.IntegralCurves.genericStalkMap

/-- A nongeneric point of an integral scheme of dimension one is closed. -/
theorem isClosed_singleton_of_ne_genericPoint {Y : Scheme.{u}} [IsIntegral Y]
    (hY : topologicalKrullDim Y = 1) {y : Y} (hy : y ≠ genericPoint Y) :
    IsClosed ({y} : Set Y) := by
  let C (z : Y) : IrreducibleCloseds Y :=
    ⟨closure ({z} : Set Y), isIrreducible_singleton.closure, isClosed_closure⟩
  have hlt : C y < C (genericPoint Y) := by
    refine lt_of_le_of_ne (by change closure {y} ⊆ closure {genericPoint Y}; simp) ?_
    intro h
    apply hy
    exact (show IsGenericPoint y (closure ({genericPoint Y} : Set Y)) from
      congrArg (fun Z : IrreducibleCloseds Y ↦ (Z : Set Y)) h).eq (by rfl)
  have hmin : IsMin (C y) :=
    (Order.krullDim_le_one_iff.mp hY.le (C y)).resolve_right (fun h ↦ h.not_lt hlt)
  apply closure_eq_iff_isClosed.mp
  refine Set.Subset.antisymm (fun z hz ↦ ?_) subset_closure
  have hzy : C z ≤ C y :=
    closure_minimal (Set.singleton_subset_iff.mpr hz) isClosed_closure
  have heq : C z = C y := le_antisymm hzy (hmin hzy)
  exact Set.mem_singleton_iff.mpr
    ((show IsGenericPoint z (closure ({y} : Set Y)) from
      congrArg (fun Z : IrreducibleCloseds Y ↦ (Z : Set Y)) heq).eq (by rfl))

theorem dominant_of_nonconstant : Specs.IntegralCurves.nonconstantDominantType.{u} := by
  intro X Y _ _ f hY hf
  have hη : f (genericPoint X) = genericPoint Y := by
    by_contra hn
    have hc := isClosed_singleton_of_ne_genericPoint hY hn
    obtain ⟨x, y, hxy⟩ := hf
    have eq_image (z : X) : f z = f (genericPoint X) := by
      have hs := (genericPoint_specializes z).map f.continuous
      simpa only [hc.closure_eq, Set.mem_singleton_iff] using hs.mem_closure
    exact hxy ((eq_image x).trans (eq_image y).symm)
  refine ⟨fun y ↦ closure_mono ?_ (genericPoint_specializes y).mem_closure⟩
  exact Set.singleton_subset_iff.mpr ⟨genericPoint X, hη⟩

theorem dominant_iff_nonconstant : Specs.IntegralCurves.dominantIffNonconstantType.{u} := by
  intro k _ X Y f hf
  refine ⟨fun hd ↦ ?_, fun hn ↦ dominant_of_nonconstant f Y.isCurve.2.2.2 hn⟩
  have hproper : IsProper (f ≫ Y.structureMap) := hf.symm ▸ X.proper
  have : IsProper f := IsProper.of_comp f Y.structureMap
  have hs : Function.Surjective f := f.surjective
  change ∃ x y : X.scheme, f x ≠ f y
  by_contra! hn
  have : Subsingleton Y.scheme := ⟨fun y z ↦ by
    obtain ⟨x, rfl⟩ := hs y
    obtain ⟨w, rfl⟩ := hs z
    exact hn x w⟩
  have : Subsingleton (IrreducibleCloseds Y.scheme) :=
    (irreducibleSetEquivPoints (α := Y.scheme)).injective.subsingleton
  have : Nonempty (IrreducibleCloseds Y.scheme) :=
    ⟨(irreducibleSetEquivPoints (α := Y.scheme)).symm (genericPoint Y.scheme)⟩
  have hzero : topologicalKrullDim Y.scheme = 0 := Order.krullDim_eq_zero
  rw [Y.isCurve.2.2.2] at hzero
  exact one_ne_zero hzero

theorem NormalProperCurve.isNormal {k : Type u} [Field k] (X : NormalProperCurve k) :
    X.scheme.IsNormal :=
  X.normal

/-- The underlying morphism of a curve morphism. -/
abbrev NormalProperCurve.hom {k : Type u} [Field k] {X Y : NormalProperCurve k}
    (f : X ⟶ Y) : X.scheme ⟶ Y.scheme := f.val

theorem NormalProperCurve.hom_nonconstant {k : Type u} [Field k] {X Y : NormalProperCurve k}
    (f : X ⟶ Y) : Nonconstant (NormalProperCurve.hom f) :=
  (dominant_iff_nonconstant X Y f.val f.property.1).mp f.property.2

theorem FieldExtension.hom_injective {k : Type u} [Field k] {K L : FieldExtension k}
    (f : K ⟶ L) : Function.Injective (show K.carrier →ₐ[k] L.carrier from f) :=
  (show K.carrier →ₐ[k] L.carrier from f).injective

/-- A nonconstant morphism over the field defines a morphism of proper curves. -/
def NormalProperCurve.homMk {k : Type u} [Field k] {X Y : NormalProperCurve k}
    (f : X.scheme ⟶ Y.scheme) (hf : f ≫ Y.structureMap = X.structureMap)
    (hn : Nonconstant f) : X ⟶ Y :=
  ⟨f, hf, (dominant_iff_nonconstant X Y f hf).mpr hn⟩

theorem functionField_trdeg_iff : Specs.IntegralCurves.functionFieldTrdegType.{u} := by
  intro k _ X p _ _ _
  let := functionFieldAlgebra p
  obtain ⟨d, hd, ht⟩ := IntegralSchemeDimension.dimension k X p
  rw [hd, ht]
  norm_cast

theorem functionField_fg : Specs.IntegralCurves.functionFieldFGType.{u} := by
  intro k _ X p _ _
  let := functionFieldAlgebra p
  let x : X := genericPoint X
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let : Nonempty U := ⟨⟨x, hxU⟩⟩
  let f : CommRingCat.of k ⟶ Γ(X, U) :=
    (Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ U le_top
  let : Algebra k Γ(X, U) := f.hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, U) :=
    (p.finiteType_appLE (isAffineOpen_top (Spec (.of k))) hU le_top).comp
      (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective)
  have : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  have : IsScalarTower k Γ(X, U) X.functionField := by
    apply IsScalarTower.of_algebraMap_eq'
    change ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫
      X.presheaf.germ ⊤ x trivial).hom = (f ≫ X.presheaf.germ U x hxU).hom
    simp only [f, Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res']
    rfl
  have : Algebra.EssFiniteType Γ(X, U) X.functionField :=
    Algebra.EssFiniteType.of_isLocalization X.functionField (nonZeroDivisors Γ(X, U))
  have := Algebra.EssFiniteType.comp k Γ(X, U) X.functionField
  exact IntermediateField.fg_top k X.functionField

section StalkMaps

variable {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem genericStalkMap_id : genericStalkMap (𝟙 X) = 𝟙 X.functionField := by
  unfold genericStalkMap Specs.IntegralCurves.genericStalkMap
  rw [Scheme.Hom.stalkMap_id]
  change X.presheaf.stalkSpecializes (specializes_refl (genericPoint X)) ≫
    𝟙 X.functionField = 𝟙 X.functionField
  simp

set_option backward.isDefEq.respectTransparency false in
theorem genericStalkMap_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsDominant f] [IsDominant g] :
    genericStalkMap (f ≫ g) = genericStalkMap g ≫ genericStalkMap f := by
  simp only [genericStalkMap, Specs.IntegralCurves.genericStalkMap, Scheme.Hom.stalkMap_comp, Category.assoc]
  rw [g.stalkMap_congr_point_assoc _ _ (Specs.IntegralCurves.map_genericPoint f).symm]
  simp only [TopCat.Presheaf.stalkCongr_hom]
  rw [← Category.assoc (Z.presheaf.stalkSpecializes _) (Z.presheaf.stalkSpecializes _),
    TopCat.Presheaf.stalkSpecializes_comp]

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem germ_top_genericStalkMap (f : X ⟶ Y) [IsDominant f] :
    Y.presheaf.germ ⊤ (genericPoint Y) trivial ≫ genericStalkMap f =
    f.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial := by
  simp only [genericStalkMap, Specs.IntegralCurves.genericStalkMap, TopCat.Presheaf.stalkCongr_hom]
  rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, Scheme.Hom.germ_stalkMap]
  rfl

end StalkMaps

variable {k : Type u} [Field k]

/-- The function field of a normal proper curve, as an extension of the ground field. -/
noncomputable def functionField (X : NormalProperCurve k) : FieldExtension k :=
  Specs.IntegralCurves.genericExtension X (functionField_fg X.structureMap)
    ((functionField_trdeg_iff X.structureMap).mp X.isCurve.2.2.2)

/-- Pullback on function fields respects the algebras over the ground field. -/
noncomputable def functionFieldMap {X Y : NormalProperCurve k} (f : X ⟶ Y) :
    (functionField Y).carrier →ₐ[k] (functionField X).carrier := by
  letI := f.property.2
  refine ⟨(genericStalkMap f.val).hom, fun a ↦ ?_⟩
  change (genericStalkMap f.val).hom
      (((Scheme.ΓSpecIso (.of k)).inv ≫ Y.structureMap.appTop ≫
        Y.scheme.presheaf.germ ⊤ (genericPoint Y.scheme) trivial).hom a) =
    (((Scheme.ΓSpecIso (.of k)).inv ≫ X.structureMap.appTop ≫
      X.scheme.presheaf.germ ⊤ (genericPoint X.scheme) trivial).hom a)
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp]
  simp only [Category.assoc, germ_top_genericStalkMap, ← Scheme.Hom.comp_appTop_assoc,
    f.property.1]

/-- The contravariant function-field functor on normal proper curves over a field. -/
noncomputable def functionFieldFunctor (k : Type u) [Field k] :
    (NormalProperCurve k)ᵒᵖ ⥤ FieldExtension k where
  obj X := functionField X.unop
  map f := functionFieldMap f.unop
  map_id X := by
    apply AlgHom.toRingHom_injective
    change (genericStalkMap (𝟙 X.unop.scheme)).hom = _
    rw [genericStalkMap_id]
    rfl
  map_comp f g := by
    apply AlgHom.toRingHom_injective
    let := f.unop.property.2
    let := g.unop.property.2
    change (genericStalkMap (g.unop.val ≫ f.unop.val)).hom = _
    rw [genericStalkMap_comp]
    rfl

theorem functionFieldFunctor_exists : Specs.IntegralCurves.functionFieldFunctorExistsType.{u} := by
  intro k _
  refine ⟨functionFieldFunctor k, ?_, ?_⟩
  · intro X
    exact ⟨_, _, rfl⟩
  · intro X Y f
    rfl

end SchemeFoundations.IntegralCurves
