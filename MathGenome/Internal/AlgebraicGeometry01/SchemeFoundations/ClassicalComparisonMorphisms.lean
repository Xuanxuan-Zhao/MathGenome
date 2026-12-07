import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalComparisonMorphisms
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTypeClosedPoints
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineClosedPointComparison
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.Topology.Sheaves.SheafCondition.Sites

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalPrevarieties
/-! The closed-point comparison for reduced finite-type schemes over an algebraically
closed field. The restriction is inverted by extending the base map through the generic
points of irreducible closed subsets and transporting section maps across the lattice
of opens. The basic opens of sections then detect locality at every stalk. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open Specs.SchemeFoundations.ClassicalPrevarieties
open Specs.SchemeFoundations.ClassicalComparisonMorphisms

noncomputable section

namespace SchemeFoundations.ClassicalComparisonMorphisms

universe u

set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] Specs.SchemeFoundations.ClassicalComparisonMorphisms.closedSpace

variable {k : Type u} [Field k]

noncomputable def closedSpace_conditional : ClosedSpaceType.{u} :=
  @Specs.SchemeFoundations.ClassicalComparisonMorphisms.closedSpace

noncomputable def closedSchemeMap_conditional : ClosedSchemeMapType.{u} :=
  @Specs.SchemeFoundations.ClassicalComparisonMorphisms.closedSchemeMap

private theorem opens_le_of_closedPoints (X : Scheme.{u}) [JacobsonSpace X]
    {U V : X.Opens} (h : ∀ x : closedPoints X, x.val ∈ U → x.val ∈ V) : U ≤ V := by
  intro x hx
  by_contra hxV
  obtain ⟨z, ⟨hzU, hzV⟩, hz⟩ :=
    nonempty_inter_closedPoints (Z := (U : Set X) \ (V : Set X)) ⟨x, hx, hxV⟩
      (U.isOpen.isLocallyClosed.inter V.isOpen.isClosed_compl.isLocallyClosed)
  exact hzV (h ⟨z, hz⟩ hzU)

private theorem opens_eq_of_closedPoints (X : Scheme.{u}) [JacobsonSpace X]
    {U V : X.Opens} (h : ∀ x : closedPoints X, x.val ∈ U ↔ x.val ∈ V) : U = V :=
  le_antisymm (opens_le_of_closedPoints X fun x => (h x).mp)
    (opens_le_of_closedPoints X fun x => (h x).mpr)

private instance (X : ReducedFiniteType k) : LocallyOfFiniteType X.obj.hom :=
  X.property.2.1

private instance (X : ReducedFiniteType k) : JacobsonSpace X.obj.left :=
  LocallyOfFiniteType.jacobsonSpace X.obj.hom

private theorem ambient_restrict (X : ReducedFiniteType k) (U : X.obj.left.Opens) :
    (ambientOpens X.obj.left).obj ((Opens.map (closedInclusion X.obj.left)).obj U) = U :=
  opens_eq_of_closedPoints X.obj.left fun x => mem_ambientOpens X.obj.left _ x

private theorem ambient_preimage {X Y : ReducedFiniteType k} (f : X ⟶ Y)
    (hf : Set.MapsTo f.hom.left (closedPoints X.obj.left) (closedPoints Y.obj.left))
    (V : Opens (closedPoints Y.obj.left)) :
    (ambientOpens X.obj.left).obj ((Opens.map (closedBase f hf)).obj V) =
      f.hom.left ⁻¹ᵁ (ambientOpens Y.obj.left).obj V :=
  opens_eq_of_closedPoints X.obj.left fun x =>
    (mem_ambientOpens X.obj.left _ x).trans
      (mem_ambientOpens Y.obj.left V (closedBase f hf x)).symm

private theorem closedMap_id (X : ReducedFiniteType k) (h) :
    closedSchemeMap (𝟙 X) h = 𝟙 (closedSpace X) := by
  refine PresheafedSpace.Hom.ext _ _ rfl ?_
  apply NatTrans.ext
  funext U
  simp only [eqToHom_refl, Functor.whiskerRight_id']
  apply CommAlgCat.hom_ext
  apply AlgHom.toRingHom_injective
  change (Scheme.Hom.appLE (𝟙 X.obj.left) _ _ (ambient_preimage_le (𝟙 X) h U.unop)).hom =
    (𝟙 _ : Γ(X.obj.left, (ambientOpens X.obj.left).obj U.unop) ⟶ _).hom
  simp [Scheme.Hom.appLE]
  exact congrArg CommRingCat.Hom.hom
    (X.obj.left.presheaf.map_id (op ((ambientOpens X.obj.left).obj U.unop)))

private theorem closedMap_comp {X Y Z : ReducedFiniteType k}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf) (hg) (hfg) :
    closedSchemeMap (f ≫ g) hfg = closedSchemeMap f hf ≫ closedSchemeMap g hg := by
  refine PresheafedSpace.Hom.ext _ _ rfl ?_
  apply NatTrans.ext
  funext U
  simp only [eqToHom_refl, Functor.whiskerRight_id']
  apply CommAlgCat.hom_ext
  apply AlgHom.toRingHom_injective
  change ((f.hom.left ≫ g.hom.left).appLE _ _ (ambient_preimage_le (f ≫ g) hfg U.unop)).hom =
    (g.hom.left.appLE _ _ (ambient_preimage_le g hg U.unop) ≫
      f.hom.left.appLE _ _ (ambient_preimage_le f hf ((Opens.map (closedBase g hg)).obj U.unop))).hom
  rw [Scheme.Hom.appLE_comp_appLE]
  rfl

private theorem closedMap_range {X Y : ReducedFiniteType k} (f : X ⟶ Y)
    [IsOpenImmersion f.hom.left] (hf) :
    Set.range (closedBase f hf) = Subtype.val ⁻¹' Set.range f.hom.left := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, rfl⟩
  · rintro ⟨y, hy⟩
    have hcl : y ∈ closedPoints X.obj.left := by
      have hp : y ∈ f.hom.left ⁻¹' closedPoints Y.obj.left := by
        change f.hom.left y ∈ closedPoints Y.obj.left
        rw [hy]
        exact x.property
      rwa [f.hom.left.isOpenEmbedding.preimage_closedPoints] at hp
    exact ⟨⟨y, hcl⟩, Subtype.ext hy⟩

private theorem closedMap_image {X Y : ReducedFiniteType k} (f : X ⟶ Y)
    [IsOpenImmersion f.hom.left] (hf) (h : IsOpenEmbedding (closedBase f hf))
    (W : Opens (closedPoints X.obj.left)) :
    (ambientOpens Y.obj.left).obj (h.functor.obj W) =
      f.hom.left ''ᵁ (ambientOpens X.obj.left).obj W := by
  apply opens_eq_of_closedPoints Y.obj.left
  intro x
  refine (mem_ambientOpens Y.obj.left (h.functor.obj W) x).trans ?_
  change x ∈ (closedBase f hf) '' (W : Set (closedPoints X.obj.left)) ↔
    x.val ∈ f.hom.left '' ((ambientOpens X.obj.left).obj W : Set X.obj.left)
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨y.val, (mem_ambientOpens X.obj.left W y).mpr hy, congrArg Subtype.val hxy⟩
  · rintro ⟨y, hy, hxy⟩
    have hycl : y ∈ closedPoints X.obj.left := by
      have hp : y ∈ f.hom.left ⁻¹' closedPoints Y.obj.left := by
        change f.hom.left y ∈ closedPoints Y.obj.left
        rw [hxy]
        exact x.property
      rwa [f.hom.left.isOpenEmbedding.preimage_closedPoints] at hp
    exact ⟨⟨y, hycl⟩, (mem_ambientOpens X.obj.left W _).mp hy, Subtype.ext hxy⟩

private theorem closedMap_openImmersion {X Y : ReducedFiniteType k} (f : X ⟶ Y)
    [IsOpenImmersion f.hom.left] (hf) :
    PresheafedSpace.IsOpenImmersion (closedSchemeMap f hf) := by
  have hk : IsEmbedding (closedBase f hf) :=
    (f.hom.left.isOpenEmbedding.isEmbedding.comp
      (IsEmbedding.subtypeVal (p := fun x : X.obj.left => x ∈ closedPoints X.obj.left))).codRestrict _ _
  have hOpen : IsOpenEmbedding (closedBase f hf) :=
    ⟨hk, (closedMap_range f hf).symm ▸ f.hom.left.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val⟩
  refine ⟨hOpen, fun W => ?_⟩
  let V := hOpen.functor.obj W
  let p := f.hom.left.appLE ((ambientOpens Y.obj.left).obj V)
    ((ambientOpens X.obj.left).obj ((Opens.map (closedBase f hf)).obj V)) (ambient_preimage_le f hf V)
  suffices hp : IsIso p by
    have : IsIso ((forget (CommAlgCat k)).map ((closedSchemeMap f hf).c.app (op V))) :=
      (forget CommRingCat).map_isIso p
    exact isIso_of_reflects_iso _ (forget (CommAlgCat k))
  have hv := ambient_preimage f hf V
  have happ : IsIso (f.hom.left.app ((ambientOpens Y.obj.left).obj V)) := by
    apply f.hom.left.isIso_app
    have hh := closedMap_image f hf hOpen W
    change (ambientOpens Y.obj.left).obj V ≤ _
    rw [hh]
    exact Set.image_subset_range _ _
  change IsIso (f.hom.left.app _ ≫ X.obj.left.presheaf.map (homOfLE (ambient_preimage_le f hf V)).op)
  have hEq : homOfLE (ambient_preimage_le f hf V) = eqToHom hv := Subsingleton.elim _ _
  rw [hEq]
  infer_instance

theorem open_comparison_conditional : OpenComparison.{u} := by
  intro k _ _ X U
  let hr := SchemeFoundations.FiniteTypeClosedPoints.open_subscheme_reduced X.obj.left X.property.1 U
  let ht := SchemeFoundations.FiniteTypeClosedPoints.open_subscheme_finite_type
    k X.obj.left X.obj.hom X.property.2 U
  let hf : Set.MapsTo U.ι (closedPoints U.toScheme) (closedPoints X.obj.left) :=
    fun x hx => by
      change x ∈ U.ι ⁻¹' closedPoints X.obj.left
      rwa [U.ι.isOpenEmbedding.preimage_closedPoints]
  let i := openInclusion X U hr ht
  let f := closedSchemeMap i hf
  let V := Specs.SchemeFoundations.FiniteTypeClosedPoints.restrictOpenToClosedPoints X.obj.left U
  let g := (closedSpace X).ofRestrict (Opens.isOpenEmbedding V)
  let : IsOpenImmersion i.hom.left := inferInstanceAs (IsOpenImmersion U.ι)
  let : PresheafedSpace.IsOpenImmersion f := closedMap_openImmersion i hf
  have hRange : Set.range f.base = Set.range g.base := by
    change Set.range (closedBase i hf) = Set.range (Subtype.val : V → closedPoints X.obj.left)
    rw [closedMap_range i hf, Subtype.range_val]
    exact congrArg (fun T => Subtype.val ⁻¹' T) U.range_ι
  refine ⟨hr, ht, hf, PresheafedSpace.IsOpenImmersion.isoOfRangeEq f g hRange, ?_⟩
  exact PresheafedSpace.IsOpenImmersion.lift_fac g f (le_of_eq hRange)

section TopologyExtension

private def closedSpecializations (X : ReducedFiniteType k) (x : X.obj.left) :
    Set (closedPoints X.obj.left) :=
  {z | z.val ∈ closure ({x} : Set X.obj.left)}

private theorem closedSpecializations_meets (X : ReducedFiniteType k) (x : X.obj.left)
    (U : X.obj.left.Opens) :
    (∃ z ∈ closedSpecializations X x, (z : X.obj.left) ∈ U) ↔ x ∈ U := by
  let C := closure ({x} : Set X.obj.left)
  have hC : closure (C ∩ closedPoints X.obj.left) = C :=
    JacobsonSpace.closure_inter_closedPoints isClosed_closure
  have h := closure_inter_open_nonempty_iff (s := C ∩ closedPoints X.obj.left) U.isOpen
  rw [hC] at h
  refine (Iff.trans ?_ h.symm).trans ((isGenericPoint_closure (x := x)).mem_open_set_iff U.isOpen).symm
  constructor
  · rintro ⟨z, hz, hzU⟩
    exact ⟨z.val, ⟨hz, z.property⟩, hzU⟩
  · rintro ⟨z, ⟨hzC, hzc⟩, hzU⟩
    exact ⟨⟨z, hzc⟩, hzC, hzU⟩

private theorem closedSpecializations_irreducible (X : ReducedFiniteType k) (x : X.obj.left) :
    IsIrreducible (closedSpecializations X x) := by
  constructor
  · obtain ⟨z, hz, -⟩ := (closedSpecializations_meets X x ⊤).mpr (by trivial)
    exact ⟨z, hz⟩
  · intro U V hU hV hSU hSV
    let U' := (ambientOpens X.obj.left).obj ⟨U, hU⟩
    let V' := (ambientOpens X.obj.left).obj ⟨V, hV⟩
    obtain ⟨y, hy, hyU⟩ := hSU
    obtain ⟨z, hz, hzV⟩ := hSV
    have hxU : x ∈ U' := (closedSpecializations_meets X x U').mp
      ⟨y, hy, (mem_ambientOpens X.obj.left ⟨U, hU⟩ y).mpr hyU⟩
    have hxV : x ∈ V' := (closedSpecializations_meets X x V').mp
      ⟨z, hz, (mem_ambientOpens X.obj.left ⟨V, hV⟩ z).mpr hzV⟩
    obtain ⟨w, hw, hwU, hwV⟩ := (closedSpecializations_meets X x (U' ⊓ V')).mpr ⟨hxU, hxV⟩
    exact ⟨w, hw, (mem_ambientOpens X.obj.left ⟨U, hU⟩ w).mp hwU,
      (mem_ambientOpens X.obj.left ⟨V, hV⟩ w).mp hwV⟩

variable {X Y : ReducedFiniteType k}
    (g : (closedSpace X).carrier ⟶ (closedSpace Y).carrier)

/-- The image of a point is the generic point of the closure of the images of
its closed specializations. -/
private def extendedPoint (x : X.obj.left) : Y.obj.left :=
  ((closedSpecializations_irreducible X x).image
    (closedInclusion Y.obj.left ∘ g)
    ((closedInclusion Y.obj.left).hom.continuous.comp g.hom.continuous).continuousOn).genericPoint

private theorem extendedPoint_mem (x : X.obj.left) (V : Y.obj.left.Opens) :
    extendedPoint g x ∈ V ↔ x ∈ (ambientOpens X.obj.left).obj
      ((Opens.map (g ≫ closedInclusion Y.obj.left)).obj V) := by
  let e : closedPoints X.obj.left → Y.obj.left := closedInclusion Y.obj.left ∘ g
  have hI := (closedSpecializations_irreducible X x).image e
    ((closedInclusion Y.obj.left).hom.continuous.comp g.hom.continuous).continuousOn
  change hI.genericPoint ∈ V ↔ _
  refine (hI.isGenericPoint_genericPoint_closure.mem_open_set_iff V.isOpen).trans
    ((closure_inter_open_nonempty_iff V.isOpen).trans ?_)
  let W := (Opens.map (g ≫ closedInclusion Y.obj.left)).obj V
  refine Iff.trans ?_ (closedSpecializations_meets X x ((ambientOpens X.obj.left).obj W))
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, hzV⟩
    exact ⟨z, hz, (mem_ambientOpens X.obj.left W z).mpr hzV⟩
  · rintro ⟨z, hz, hzW⟩
    exact ⟨e z, ⟨z, hz, rfl⟩, (mem_ambientOpens X.obj.left W z).mp hzW⟩

private def extendedBase : X.obj.left.carrier ⟶ Y.obj.left.carrier :=
  TopCat.ofHom ⟨extendedPoint g, by
    apply continuous_def.mpr
    intro V hV
    let O : Y.obj.left.Opens := ⟨V, hV⟩
    convert ((ambientOpens X.obj.left).obj
      ((Opens.map (g ≫ closedInclusion Y.obj.left)).obj O)).isOpen using 1
    exact Set.ext fun x => extendedPoint_mem g x O⟩

private theorem extendedBase_closed (x : closedPoints X.obj.left) :
    extendedBase g x.val = (g x).val := by
  have hS : closedSpecializations X x.val = {x} := by
    ext y
    change y.val ∈ closure ({x.val} : Set X.obj.left) ↔ y = x
    rw [x.property.closure_eq]
    exact Subtype.ext_iff.symm
  symm
  apply (isGenericPoint_closure (x := (g x).val)).eq
  have hI := (closedSpecializations_irreducible X x.val).image
    (closedInclusion Y.obj.left ∘ g)
      ((closedInclusion Y.obj.left).hom.continuous.comp g.hom.continuous).continuousOn
  have hp := hI.isGenericPoint_genericPoint_closure
  change IsGenericPoint hI.genericPoint (closure ({(g x).val} : Set Y.obj.left))
  have hImage : (closedInclusion Y.obj.left ∘ g) '' closedSpecializations X x.val =
      ({(g x).val} : Set Y.obj.left) := by
    rw [hS, Set.image_singleton]
    rfl
  exact hImage ▸ hp

end TopologyExtension

private theorem ambient_section_preimage {X Y : ReducedFiniteType k}
    (f : closedSpace X ⟶ closedSpace Y) (V : Y.obj.left.Opens) :
    (ambientOpens X.obj.left).obj
      ((Opens.map f.base).obj ((Opens.map (closedInclusion Y.obj.left)).obj V)) =
       (Opens.map (extendedBase f.base)).obj V := by
  apply Opens.ext
  exact Set.ext fun x => (extendedPoint_mem f.base x V).symm

private abbrev ambientAlgebraSpace (X : ReducedFiniteType k) :
    PresheafedSpace.{u,u+1,u} (CommAlgCat.{u} k) :=
  ⟨X.obj.left.carrier, algebraPresheaf X.obj.hom⟩

private def closedEmbedding (X : ReducedFiniteType k) :
    closedSpace X ⟶ ambientAlgebraSpace X where
  base := closedInclusion X.obj.left
  c := {
    app := fun U => (algebraPresheaf X.obj.hom).map (eqToHom (ambient_restrict X U.unop)).op
    naturality := by
      intro U V i
      change (algebraPresheaf X.obj.hom).map i ≫ (algebraPresheaf X.obj.hom).map _ =
        (algebraPresheaf X.obj.hom).map _ ≫ (algebraPresheaf X.obj.hom).map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1 }

private def extendAlgebraMap {X Y : ReducedFiniteType k} (f : closedSpace X ⟶ closedSpace Y) :
    ambientAlgebraSpace X ⟶ ambientAlgebraSpace Y where
  base := extendedBase f.base
  c := {
    app := fun U => (closedEmbedding Y).c.app U ≫
      f.c.app (op ((Opens.map (closedInclusion Y.obj.left)).obj U.unop)) ≫
      (algebraPresheaf X.obj.hom).map (eqToHom (ambient_section_preimage f U.unop).symm).op
    naturality := by
      intro U V i
      change (algebraPresheaf Y.obj.hom).map i ≫ _ = _
      rw [(closedEmbedding Y).c.naturality_assoc i]
      simp only [TopCat.Presheaf.pushforward_obj_map, Category.assoc]
      erw [f.c.naturality_assoc ((Opens.map (closedInclusion Y.obj.left)).op.map i)]
      simp only [TopCat.Presheaf.pushforward_obj_map, Functor.comp_map]
      congr 2
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1 }

private theorem extendAlgebraMap_comm {X Y : ReducedFiniteType k} (f : closedSpace X ⟶ closedSpace Y) :
    closedEmbedding X ≫ extendAlgebraMap f = f ≫ closedEmbedding Y := by
  have hbase : (closedEmbedding X ≫ extendAlgebraMap f).base = (f ≫ closedEmbedding Y).base := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    exact extendedBase_closed f.base
  apply PresheafedSpace.Hom.ext _ _ hbase
  apply NatTrans.ext
  funext U
  simp only [PresheafedSpace.comp_c_app]
  let T := op ((Opens.map (closedInclusion Y.obj.left)).obj U.unop)
  change ((closedEmbedding Y).c.app U ≫ f.c.app T ≫
      (algebraPresheaf X.obj.hom).map (eqToHom (ambient_section_preimage f U.unop).symm).op) ≫
      (closedEmbedding X).c.app _ ≫ (algebraPresheaf X.obj.hom).map _ =
      (closedEmbedding Y).c.app U ≫ f.c.app T
  simp only [Category.assoc, closedEmbedding]
  rw [← Functor.map_comp, ← Functor.map_comp]
  rw [← Category.comp_id ((algebraPresheaf Y.obj.hom).map
      (eqToHom (ambient_restrict Y U.unop)).op ≫ f.c.app T), Category.assoc]
  erw [← (algebraPresheaf X.obj.hom).map_id
    (op ((ambientOpens X.obj.left).obj ((Opens.map f.base).obj T.unop)))]
  congr 2

private abbrev forgetAlgebra (k : Type u) [Field k] : CommAlgCat.{u} k ⥤ CommRingCat.{u} :=
  forget₂ _ _

private instance forgetAlgebra_reflectsLimits :
    ReflectsLimits (forgetAlgebra k) :=
  inferInstanceAs (ReflectsLimits
    ((commAlgCatEquivUnder (CommRingCat.of k)).functor ⋙
      Under.forget (CommRingCat.of k)))

private instance forgetAlgebra_preservesConnectedColimits
    (J : Type u) [Category.{u} J] [IsConnected J] :
    PreservesColimitsOfShape J (forgetAlgebra k) :=
  inferInstanceAs (PreservesColimitsOfShape J
    ((commAlgCatEquivUnder (CommRingCat.of k)).functor ⋙
      Under.forget (CommRingCat.of k)))

private instance forgetAlgebra_preservesFilteredColimits :
    PreservesFilteredColimits (forget (CommAlgCat.{u} k)) := by
  constructor
  intro J _ hj
  let : IsConnected J := IsFiltered.isConnected J
  exact inferInstanceAs (PreservesColimitsOfShape J
    (forgetAlgebra k ⋙ forget CommRingCat))

private theorem algebraPresheaf_forget (X : ReducedFiniteType k) :
    algebraPresheaf X.obj.hom ⋙ forgetAlgebra k = X.obj.left.presheaf := rfl

private theorem ambientOpens_isContinuous (X : ReducedFiniteType k) :
    (ambientOpens X.obj.left).IsContinuous
      (Opens.grothendieckTopology (TopCat.of (closedPoints X.obj.left)))
      (Opens.grothendieckTopology X.obj.left.carrier) := by
  let : (ambientOpens X.obj.left).Full :=
    ⟨fun {U V} i => ⟨homOfLE (fun x hx =>
      (mem_ambientOpens X.obj.left V x).mp (i.le ((mem_ambientOpens X.obj.left U x).mpr hx))),
        Subsingleton.elim _ _⟩⟩
  apply Functor.isContinuous_of_coverPreserving
  · apply compatiblePreservingOfDownwardsClosed
    intro U V i
    exact ⟨(Opens.map (closedInclusion X.obj.left)).obj V, eqToIso (ambient_restrict X V)⟩
  · constructor
    intro U S hS
    let I := Σ V : Opens (closedPoints X.obj.left), {i : V ⟶ U // S i}
    let W : I → X.obj.left.Opens := fun i => (ambientOpens X.obj.left).obj i.1
    have hCover : (ambientOpens X.obj.left).obj U ≤ ⨆ i, W i := by
      apply opens_le_of_closedPoints X.obj.left
      intro x hx
      obtain ⟨V, i, hi, hxV⟩ := hS x ((mem_ambientOpens X.obj.left U x).mp hx)
      exact (le_iSup W (⟨V, i, hi⟩ : I)) ((mem_ambientOpens X.obj.left V x).mpr hxV)
    intro x hx
    obtain ⟨⟨V, i, hi⟩, hxV⟩ := Opens.mem_iSup.mp (hCover hx)
    exact ⟨_, (ambientOpens X.obj.left).map i, ⟨V, i, 𝟙 _, hi, rfl⟩, hxV⟩

private theorem closedSpace_isSheaf (X : ReducedFiniteType k) :
    (closedSpace X).presheaf.IsSheaf := by
  have hA : (algebraPresheaf X.obj.hom).IsSheaf := by
    apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forgetAlgebra k)
    rw [algebraPresheaf_forget]
    exact X.obj.left.sheaf.property
  let := ambientOpens_isContinuous X
  exact Functor.op_comp_isSheaf _ _ _ ⟨_, hA⟩

private instance closedEmbedding_app_isIso (X : ReducedFiniteType k) (U) :
    IsIso ((closedEmbedding X).c.app U) := by
  change IsIso ((algebraPresheaf X.obj.hom).map (eqToHom (ambient_restrict X U.unop)).op)
  infer_instance

private instance closedEmbedding_c_isIso (X : ReducedFiniteType k) :
    IsIso (closedEmbedding X).c :=
  NatIso.isIso_of_isIso_app _

private instance closedEmbedding_stalkMap_isIso (X : ReducedFiniteType k)
    (x : closedSpace X) : IsIso ((closedEmbedding X).stalkMap x) := by
  let : IsIso ((closedSpace X).presheaf.stalkPushforward _ (closedEmbedding X).base x) :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing (CommAlgCat k) (closedInclusion_inducing X.obj.left)
      (closedSpace X).presheaf x
  unfold PresheafedSpace.Hom.stalkMap
  infer_instance

private def algebraStalkIso (X : ReducedFiniteType k) (x : X.obj.left) :
    (forgetAlgebra k).obj ((algebraPresheaf X.obj.hom).stalk x) ≅ X.obj.left.presheaf.stalk x :=
  haveI : IsConnected (OpenNhds x)ᵒᵖ := IsFiltered.isConnected _
  preservesColimitIso (forgetAlgebra k)
    ((OpenNhds.inclusion (X := X.obj.left.carrier) x).op ⋙ algebraPresheaf X.obj.hom)

private theorem germ_algebraStalkIso (X : ReducedFiniteType k)
    (U : X.obj.left.Opens) (x : X.obj.left) (hx : x ∈ U) (s : Γ(X.obj.left, U)) :
    (algebraStalkIso X x).hom ((algebraPresheaf X.obj.hom).germ U x hx s) =
      X.obj.left.presheaf.germ U x hx s := by
  exact congrArg (fun t : Γ(X.obj.left, U) ⟶ X.obj.left.presheaf.stalk x => t s)
    (ι_preservesColimitIso_hom (forgetAlgebra k)
      ((OpenNhds.inclusion (X := X.obj.left.carrier) x).op ⋙ algebraPresheaf X.obj.hom) (op ⟨U, hx⟩))

private theorem germ_isUnit_iff (X : ReducedFiniteType k) (U : X.obj.left.Opens)
    (x : X.obj.left) (hx : x ∈ U) (s : Γ(X.obj.left, U)) :
    IsUnit ((algebraPresheaf X.obj.hom).germ U x hx s) ↔
      IsUnit (X.obj.left.presheaf.germ U x hx s) := by
  rw [← germ_algebraStalkIso X U x hx s]
  exact (isUnit_map_iff (algebraStalkIso X x).commRingCatIsoToRingEquiv
    ((algebraPresheaf X.obj.hom).germ U x hx s)).symm

private theorem stalkMap_square {X Y S T : PresheafedSpace.{u,u+1,u} (CommAlgCat.{u} k)}
    (a : X ⟶ S) (b : Y ⟶ T) (f : X ⟶ Y) (g : S ⟶ T)
    (h : a ≫ g = f ≫ b) (x : X) [IsIso (a.stalkMap x)]
    [IsIso (b.stalkMap (f.base x))] :
    IsLocalHom ((g.stalkMap (a.base x)).hom.toRingHom) ↔
      IsLocalHom ((f.stalkMap x).hom.toRingHom) := by
  let E := eqToIso (congrArg T.presheaf.stalk (congrArg
    (fun m : X ⟶ T => m.base x) h))
  have he := PresheafedSpace.stalkMap.congr_hom _ _ h x
  rw [PresheafedSpace.stalkMap.comp, PresheafedSpace.stalkMap.comp] at he
  -- The two vertical stalk maps and the transport along the equality of base
  -- points are isomorphisms, so each reflects units.
  change g.stalkMap (a.base x) ≫ a.stalkMap x =
    E.hom ≫ (b.stalkMap (f.base x) ≫ f.stalkMap x) at he
  have hA (s : _) : IsUnit (a.stalkMap x s) ↔ IsUnit s :=
    isUnit_map_iff (CommAlgCat.algEquivOfIso (asIso (a.stalkMap x))) s
  have hB (s : _) : IsUnit (b.stalkMap (f.base x) s) ↔ IsUnit s :=
    isUnit_map_iff (CommAlgCat.algEquivOfIso (asIso (b.stalkMap (f.base x)))) s
  have hE (s : _) : IsUnit (E.hom s) ↔ IsUnit s :=
    isUnit_map_iff (CommAlgCat.algEquivOfIso E) s
  have heval (s : _) :
      a.stalkMap x (g.stalkMap (a.base x) s) =
        f.stalkMap x (b.stalkMap (f.base x) (E.hom s)) :=
    congrArg (fun t => (t : T.presheaf.stalk _ ⟶ X.presheaf.stalk _) s) he
  constructor
  · intro hG
    constructor
    intro s hs
    obtain ⟨t, rfl⟩ :=
      ((CommAlgCat.algEquivOfIso E).trans
        (CommAlgCat.algEquivOfIso (asIso (b.stalkMap (f.base x))))).surjective s
    change IsUnit (f.stalkMap x (b.stalkMap (f.base x) (E.hom t))) at hs
    rw [← heval, hA] at hs
    exact (hB _).mpr ((hE _).mpr (hG.map_nonunit _ hs))
  · intro hF
    constructor
    intro s hs
    change IsUnit (g.stalkMap (a.base x) s) at hs
    have huv := (hA _).mpr hs
    rw [heval] at huv
    exact (hE _).mp ((hB _).mp (hF.map_nonunit _ huv))

private abbrev AllLocal {X Y : PresheafedSpace.{u,u+1,u} (CommAlgCat.{u} k)} (f : X ⟶ Y) :=
  ∀ x : X, IsLocalHom (f.stalkMap x).hom.toRingHom

private def ambientSchemeMap {X Y : ReducedFiniteType k} (f : X ⟶ Y) :
    ambientAlgebraSpace X ⟶ ambientAlgebraSpace Y where
  base := f.hom.left.base
  c := {
    app := fun U => ConcreteCategory.ofHom (C := CommAlgCat k) {
      toRingHom := (f.hom.left.app U.unop).hom
      commutes' := fun a => by
        let V := (f.hom.left ⁻¹ᵁ U.unop)
        change f.hom.left.app U.unop (Specs.SchemeFoundations.FiniteTypeClosedPoints.chartScalarMap
          Y.obj.hom U.unop a) =
          Specs.SchemeFoundations.FiniteTypeClosedPoints.chartScalarMap X.obj.hom V a
        have h : Specs.SchemeFoundations.FiniteTypeClosedPoints.chartScalarMap Y.obj.hom U.unop ≫
            f.hom.left.app U.unop =
            Specs.SchemeFoundations.FiniteTypeClosedPoints.chartScalarMap X.obj.hom V := by
          rw [f.hom.left.app_eq_appLE]
          exact scalar_appLE f.hom.left (Over.w f.hom) _ _ le_rfl
        exact congrArg (fun t : CommRingCat.of k ⟶ Γ(X.obj.left, V) => t a) h }
    naturality := by
      intro U V i
      apply CommAlgCat.hom_ext
      apply AlgHom.toRingHom_injective
      exact congrArg CommRingCat.Hom.hom (f.hom.left.naturality i) }

private theorem ambientSchemeMap_comm {X Y : ReducedFiniteType k} (f : X ⟶ Y) (hf) :
    closedEmbedding X ≫ ambientSchemeMap f = closedSchemeMap f hf ≫ closedEmbedding Y := by
  refine PresheafedSpace.Hom.ext _ _ rfl ?_
  apply NatTrans.ext
  funext U
  simp only [eqToHom_refl, Functor.whiskerRight_id', PresheafedSpace.comp_c_app]
  apply CommAlgCat.hom_ext
  apply AlgHom.toRingHom_injective
  change (f.hom.left.app U.unop ≫ X.obj.left.presheaf.map
      (eqToHom (ambient_restrict X (f.hom.left ⁻¹ᵁ U.unop))).op).hom =
    (Y.obj.left.presheaf.map (eqToHom (ambient_restrict Y U.unop)).op ≫
      f.hom.left.appLE _ _ (ambient_preimage_le f hf
        ((Opens.map (closedInclusion Y.obj.left)).obj U.unop))).hom
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  rfl

private theorem ringStalk_isLocal_iff {X Y : ReducedFiniteType k}
    (f : ambientAlgebraSpace X ⟶ ambientAlgebraSpace Y) (x : X.obj.left) :
    IsLocalHom (((forgetAlgebra k).mapPresheaf.map f).stalkMap x).hom ↔
      IsLocalHom (f.stalkMap x).hom.toRingHom := by
  let r := (forgetAlgebra k).mapPresheaf.map f
  have h (U : Y.obj.left.Opens) (hx : f.base x ∈ U) (s : Γ(Y.obj.left, U)) :
      IsUnit (r.stalkMap x (Y.obj.left.presheaf.germ U (f.base x) hx s)) ↔
        IsUnit (f.stalkMap x ((algebraPresheaf Y.obj.hom).germ U (f.base x) hx s)) := by
    erw [PresheafedSpace.stalkMap_germ_apply r, PresheafedSpace.stalkMap_germ_apply f]
    exact (germ_isUnit_iff X ((Opens.map f.base).obj U) x hx (f.c.app (op U) s)).symm
  constructor
  · intro hl
    constructor
    intro t ht
    obtain ⟨U, hx, s, rfl⟩ := (algebraPresheaf Y.obj.hom).exists_germ_eq t
    change IsUnit (f.stalkMap x ((algebraPresheaf Y.obj.hom).germ U (f.base x) hx s)) at ht
    exact (germ_isUnit_iff Y U (f.base x) hx s).mpr (hl.map_nonunit _ ((h U hx s).mpr ht))
  · intro hl
    constructor
    intro t ht
    obtain ⟨U, hx, s, rfl⟩ := Y.obj.left.presheaf.exists_germ_eq t
    change IsUnit (r.stalkMap x (Y.obj.left.presheaf.germ U (f.base x) hx s)) at ht
    exact (germ_isUnit_iff Y U (f.base x) hx s).mp (hl.map_nonunit _ ((h U hx s).mp ht))

private theorem closedSchemeMap_local {X Y : ReducedFiniteType k} (f : X ⟶ Y) (hf) :
    AllLocal (closedSchemeMap f hf) := by
  intro x
  apply (stalkMap_square (closedEmbedding X) (closedEmbedding Y) _ _
    (ambientSchemeMap_comm f hf) x).mp
  apply (ringStalk_isLocal_iff (ambientSchemeMap f) x.val).mp
  exact f.hom.left.toLRSHom.prop x.val

/-- Locality on closed stalks gives equality of the two unit loci, since both
are ambient opens. This proves locality on every stalk. -/
private theorem extendAlgebraMap_local {X Y : ReducedFiniteType k}
    (f : closedSpace X ⟶ closedSpace Y) (hf : AllLocal f) :
    AllLocal (extendAlgebraMap f) := by
  let g := extendAlgebraMap f
  let r := (forgetAlgebra k).mapPresheaf.map g
  have hc (x : closedPoints X.obj.left) :
      IsLocalHom (g.stalkMap x.val).hom.toRingHom :=
    (stalkMap_square (closedEmbedding X) (closedEmbedding Y) f g (extendAlgebraMap_comm f) x).mpr (hf x)
  have hOpen (U : Y.obj.left.Opens) (s : Γ(Y.obj.left, U)) :
      X.obj.left.basicOpen (r.c.app (op U) s) = (Opens.map g.base).obj (Y.obj.left.basicOpen s) := by
    apply opens_eq_of_closedPoints X.obj.left
    intro x
    have := (ringStalk_isLocal_iff g x.val).mpr (hc x)
    change x.val ∈ X.obj.left.basicOpen (r.c.app (op U) s) ↔ g.base x.val ∈ Y.obj.left.basicOpen s
    rw [Scheme.mem_basicOpen'', Scheme.mem_basicOpen'']
    refine exists_congr fun hx => ?_
    erw [← PresheafedSpace.stalkMap_germ_apply r U x.val hx s]
    exact isUnit_map_iff (r.stalkMap x.val).hom _
  intro x
  apply (ringStalk_isLocal_iff g x).mp
  constructor
  intro t ht
  obtain ⟨U, hx, s, rfl⟩ := Y.obj.left.presheaf.exists_germ_eq t
  change IsUnit (r.stalkMap x (Y.obj.left.presheaf.germ U (g.base x) hx s)) at ht
  erw [PresheafedSpace.stalkMap_germ_apply r U x hx s] at ht
  have hx' := (X.obj.left.mem_basicOpen (r.c.app (op U) s) x hx).mpr ht
  rw [hOpen] at hx'
  exact (Y.obj.left.mem_basicOpen s (g.base x) hx).mp hx'

private theorem extension_unique {X Y : ReducedFiniteType k}
    (f g : ambientAlgebraSpace X ⟶ ambientAlgebraSpace Y)
    (h : closedEmbedding X ≫ f = closedEmbedding X ≫ g) : f = g := by
  have hbase : f.base = g.base := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    apply Inseparable.eq
    refine inseparable_iff_forall_isOpen.mpr fun V hV => ?_
    let O : Y.obj.left.Opens := ⟨V, hV⟩
    have ho : (Opens.map f.base).obj O = (Opens.map g.base).obj O :=
      opens_eq_of_closedPoints X.obj.left fun z => by
        have hz := congrArg (fun m : closedSpace X ⟶ ambientAlgebraSpace Y => m.base z) h
        change f.base z.val = g.base z.val at hz
        change f.base z.val ∈ O ↔ g.base z.val ∈ O
        rw [hz]
    exact SetLike.ext_iff.mp ho x
  obtain ⟨f, cf⟩ := f
  obtain ⟨g, cg⟩ := g
  change f = g at hbase
  subst g
  refine PresheafedSpace.Hom.ext _ _ rfl ?_
  simp only [eqToHom_refl, Functor.whiskerRight_id']
  apply NatTrans.ext
  funext U
  have hu := PresheafedSpace.congr_app h U
  simp only [PresheafedSpace.comp_c_app, eqToHom_refl] at hu
  let A := (closedEmbedding X).c.app (op ((Opens.map f).obj U.unop))
  change cf.app U ≫ A = (cg.app U ≫ A) ≫ (closedSpace X).presheaf.map (𝟙 _) at hu
  erw [(closedSpace X).presheaf.map_id, Category.comp_id] at hu
  exact (cancel_mono A).mp hu

private instance closedEmbedding_mono (Y : ReducedFiniteType k) : Mono (closedEmbedding Y) where
  right_cancellation {T} f g h := by
    have hbase : f.base = g.base := by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun m : T ⟶ ambientAlgebraSpace Y => m.base x) h
    obtain ⟨f, cf⟩ := f
    obtain ⟨g, cg⟩ := g
    change f = g at hbase
    subst g
    refine PresheafedSpace.Hom.ext _ _ rfl ?_
    simp only [eqToHom_refl, Functor.whiskerRight_id']
    apply NatTrans.ext
    funext V
    let U := op ((ambientOpens Y.obj.left).obj V.unop)
    have hu := PresheafedSpace.congr_app h U
    simp only [PresheafedSpace.comp_c_app, eqToHom_refl] at hu
    let W := (Opens.map (closedEmbedding Y).base).op.obj U
    let A := (closedEmbedding Y).c.app U
    change A ≫ cf.app W = (A ≫ cg.app W) ≫ T.presheaf.map (𝟙 _) at hu
    erw [T.presheaf.map_id, Category.comp_id] at hu
    have hs := (cancel_epi A).mp hu
    have hv : ((Opens.map (closedEmbedding Y).base).op.obj U) = V :=
      congrArg op ((closedInclusion_inducing Y.obj.left).map_functorObj V.unop)
    exact (congrArg (fun V => cf.app V = cg.app V) hv) ▸ hs

private def liftedSchemeMap {X Y : ReducedFiniteType k} (f : closedSpace X ⟶ closedSpace Y)
    (hf : AllLocal f) : X.obj.left ⟶ Y.obj.left :=
  ⟨⟨(forgetAlgebra k).mapPresheaf.map (extendAlgebraMap f), fun x =>
    (ringStalk_isLocal_iff (extendAlgebraMap f) x).mpr (extendAlgebraMap_local f hf x)⟩⟩

private theorem liftedSchemeMap_over {X Y : ReducedFiniteType k} (f : closedSpace X ⟶ closedSpace Y)
    (hf : AllLocal f) : liftedSchemeMap f hf ≫ Y.obj.hom = X.obj.hom := by
  apply ext_to_Spec
  change (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    (liftedSchemeMap f hf ≫ Y.obj.hom).appTop =
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.obj.hom.appTop
  rw [Scheme.Hom.comp_appTop, ← Category.assoc]
  have scalar_top {S : Scheme.{u}} (p : S ⟶ Spec (CommRingCat.of k)) :
      Specs.SchemeFoundations.FiniteTypeClosedPoints.chartScalarMap p ⊤ =
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop := by
    unfold Specs.SchemeFoundations.FiniteTypeClosedPoints.chartScalarMap
    erw [p.appLE_eq_app]
  rw [← scalar_top, ← scalar_top]
  apply CommRingCat.hom_ext
  apply DFunLike.ext _ _
  intro a
  exact (extendAlgebraMap f).c.app (op ⊤) |>.hom.commutes a

private def liftedOverMap {X Y : ReducedFiniteType k} (f : closedSpace X ⟶ closedSpace Y)
    (hf : AllLocal f) : X ⟶ Y :=
  ObjectProperty.homMk (Over.homMk (liftedSchemeMap f hf) (liftedSchemeMap_over f hf))

private theorem ambient_liftedOverMap {X Y : ReducedFiniteType k} (f : closedSpace X ⟶ closedSpace Y)
    (hf : AllLocal f) : ambientSchemeMap (liftedOverMap f hf) = extendAlgebraMap f := by
  refine PresheafedSpace.Hom.ext _ _ rfl ?_
  simp only [eqToHom_refl, Functor.whiskerRight_id']
  apply NatTrans.ext
  funext U
  apply CommAlgCat.hom_ext
  apply AlgHom.toRingHom_injective
  rfl

private theorem closed_liftedOverMap {X Y : ReducedFiniteType k} (f : closedSpace X ⟶ closedSpace Y)
    (hf : AllLocal f) (h) : closedSchemeMap (liftedOverMap f hf) h = f := by
  apply (cancel_mono (closedEmbedding Y)).mp
  rw [← ambientSchemeMap_comm, ambient_liftedOverMap]
  exact extendAlgebraMap_comm f

private theorem ambientSchemeMap_inj {X Y : ReducedFiniteType k} :
    Function.Injective (ambientSchemeMap (X := X) (Y := Y)) := by
  intro f g h
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  apply Scheme.Hom.ext'
  apply LocallyRingedSpace.Hom.ext'
  exact congrArg ((forgetAlgebra k).mapPresheaf.map) h

private theorem closedSchemeMap_inj {X Y : ReducedFiniteType k} {f g : X ⟶ Y} (hf) (hg)
    (h : closedSchemeMap f hf = closedSchemeMap g hg) : f = g := by
  apply ambientSchemeMap_inj
  apply extension_unique
  rw [ambientSchemeMap_comm f hf, ambientSchemeMap_comm g hg, h]

section ComparisonMaps

variable [IsAlgClosed k]

private theorem keepsClosedPoints {X Y : ReducedFiniteType k} (f : X ⟶ Y) :
    Set.MapsTo f.hom.left (closedPoints X.obj.left) (closedPoints Y.obj.left) :=
  SchemeFoundations.FiniteTypeClosedPoints.maps_closed_points k X.obj.left Y.obj.left
    X.obj.hom Y.obj.hom f.hom.left (Over.w f.hom) X.property.2.1 Y.property.2.1

private def closedLocalEquiv (X Y : ReducedFiniteType k) :
    (X ⟶ Y) ≃ {f : closedSpace X ⟶ closedSpace Y // AllLocal f} :=
  Equiv.ofBijective (fun f => ⟨closedSchemeMap f (keepsClosedPoints f),
    closedSchemeMap_local f _⟩)
    ⟨fun _ _ h => closedSchemeMap_inj _ _ (congrArg Subtype.val h),
      fun ⟨g, hg⟩ => ⟨liftedOverMap g hg, Subtype.ext (closed_liftedOverMap g hg _)⟩⟩

omit [IsAlgClosed k] in
private theorem allLocal_iso {X Y : PresheafedSpace.{u,u+1,u} (CommAlgCat.{u} k)} (e : X ≅ Y) :
    AllLocal e.hom := fun x => ⟨fun s hs =>
      (isUnit_map_iff (CommAlgCat.algEquivOfIso (asIso (e.hom.stalkMap x))) s).mp hs⟩

omit [IsAlgClosed k] in
private theorem allLocal_comp {X Y Z : PresheafedSpace.{u,u+1,u} (CommAlgCat.{u} k)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : AllLocal f) (hg : AllLocal g) :
    AllLocal (f ≫ g) := by
  intro x
  rw [PresheafedSpace.stalkMap.comp]
  exact ⟨fun s hs => (hg (f.base x)).map_nonunit s ((hf x).map_nonunit _ hs)⟩

private def comparisonLocalEquiv {X Y : ReducedFiniteType k} (A : ComparisonModel X)
    (B : ComparisonModel Y) : (X ⟶ Y) ≃ LocalMorphism A.prevariety B.prevariety :=
  (closedLocalEquiv X Y).trans {
    toFun := fun f => ⟨A.identification.hom ≫ f.val ≫ B.identification.inv,
      allLocal_comp (allLocal_iso A.identification)
        (allLocal_comp f.property (allLocal_iso B.identification.symm))⟩
    invFun := fun f => ⟨A.identification.inv ≫ f.val ≫ B.identification.hom,
      allLocal_comp (allLocal_iso A.identification.symm)
        (allLocal_comp f.property (allLocal_iso B.identification))⟩
    left_inv := fun f => Subtype.ext (by simp)
    right_inv := fun f => Subtype.ext (by simp) }

private def regularEquivLocal (h : RegularMapEquivalence.{u}) (A B : Prevariety k) :
    RegularMap A B ≃ LocalMorphism A B :=
  (h A B).choose

private theorem regularEquivLocal_base (h : RegularMapEquivalence.{u}) (A B : Prevariety k)
    (f : RegularMap A B) :
    (regularEquivLocal h A B f).val.base = f.val :=
  (h A B).choose_spec f

private def comparisonEquiv (h : RegularMapEquivalence.{u}) {X Y : ReducedFiniteType k}
    (A : ComparisonModel X) (B : ComparisonModel Y) :
    (X ⟶ Y) ≃ RegularMap A.prevariety B.prevariety :=
  (comparisonLocalEquiv A B).trans (regularEquivLocal h A.prevariety B.prevariety).symm

private theorem comparisonEquiv_base (h : RegularMapEquivalence.{u}) {X Y : ReducedFiniteType k}
    (A : ComparisonModel X) (B : ComparisonModel Y) (f : X ⟶ Y) :
    (comparisonEquiv h A B f).val =
      (A.identification.hom ≫ closedSchemeMap f (keepsClosedPoints f) ≫ B.identification.inv).base := by
  rw [← regularEquivLocal_base h _ _ (comparisonEquiv h A B f)]
  change ((regularEquivLocal h _ _) ((regularEquivLocal h _ _).symm
    (comparisonLocalEquiv A B f))).val.base = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem comparisonEquiv_induced (h : RegularMapEquivalence.{u}) {X Y : ReducedFiniteType k}
    (A : ComparisonModel X) (B : ComparisonModel Y) (f : X ⟶ Y) :
    IsComparisonMap A B f (comparisonEquiv h A B f) := by
  refine ⟨keepsClosedPoints f, comparisonLocalEquiv A B f, (comparisonEquiv_base h A B f).symm, ?_⟩
  change (_ ≫ _ ≫ B.identification.inv) ≫ B.identification.hom = _
  simp
  rfl

theorem comparison_hom_equiv_conditional (h : RegularMapEquivalence.{u}) :
    ComparisonHomEquiv.{u} := by
  intro k _ _ X Y A B
  exact ⟨comparisonEquiv h A B, comparisonEquiv_induced h A B⟩

private theorem comparison_functor_of_atlas (h : RegularMapEquivalence.{u})
    (atlas : ClosedPointAtlas.{u}) : ComparisonFunctor.{u} := by
  intro k _ _
  let A (X : ReducedFiniteType k) := Classical.choice (atlas k X)
  let F : ReducedFiniteType k ⥤ Prevariety k := {
    obj := fun X => (A X).prevariety
    map := fun {X Y} => comparisonEquiv h (A X) (A Y)
    map_id := by
      intro X
      apply Subtype.ext
      rw [comparisonEquiv_base, closedMap_id]
      simp
      rfl
    map_comp := by
      intro X Y Z f g
      apply Subtype.ext
      change (comparisonEquiv h (A X) (A Z) (f ≫ g)).val =
        (comparisonEquiv h (A X) (A Y) f).val ≫ (comparisonEquiv h (A Y) (A Z) g).val
      rw [comparisonEquiv_base, comparisonEquiv_base, comparisonEquiv_base, closedMap_comp f g
        (keepsClosedPoints f) (keepsClosedPoints g)]
      rw [← PresheafedSpace.comp_base]
      simp }
  exact ⟨F, fun X => (A X).identification,
    ⟨fun f => (comparisonEquiv h _ _).surjective f⟩,
    ⟨fun hf => (comparisonEquiv h _ _).injective hf⟩,
    fun {X Y} f => comparisonEquiv_induced h (A X) (A Y) f⟩

end ComparisonMaps

section Atlas

open Specs.SchemeFoundations.AffineClosedPointComparison
open Specs.SchemeFoundations.ClassicalAffineSets AlgebraicSet
open Specs.SchemeFoundations.ClassicalRegularSheaf
open Specs.SchemeFoundations.FiniteTypeClosedPoints

private abbrev specScalar (A : Type u) [CommRing A] [Algebra k A] :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k A))

private abbrev affineObject (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [_root_.IsReduced A] : ReducedFiniteType k :=
  ⟨Over.mk (specScalar (k := k) A), by
    change IsReduced (Spec (CommRingCat.of A)) ∧
      Specs.SchemeFoundations.FiniteTypeMorphisms.isOfFiniteTypeValue (specScalar (k := k) A)
    refine ⟨inferInstance, ?_, ?_⟩
    · exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
        (RingHom.finiteType_algebraMap.mpr inferInstance)
    · exact (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact) (f := specScalar (k := k) A)).mpr
        (inferInstance : CompactSpace (Spec (CommRingCat.of A)))⟩

private theorem specScalar_sections (A : Type u) [CommRing A] [Algebra k A]
    (U : (Spec (CommRingCat.of A)).Opens) (a : k) :
    chartScalarMap (specScalar (k := k) A) U a =
      algebraMap A (spectrumSections U) (algebraMap k A a) := by
  let σ := CommRingCat.ofHom (algebraMap k A)
  let i : U ⟶ (⊤ : (Spec (CommRingCat.of A)).Opens) := homOfLE le_top
  have he : chartScalarMap (Spec.map σ) U = σ ≫
      CommRingCat.ofHom (algebraMap A (spectrumSections U)) := by
    unfold chartScalarMap
    change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (Spec.map σ).appTop) ≫ (Spec (CommRingCat.of A)).presheaf.map i.op = _
    rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc, ← Scheme.toOpen_eq]
  exact congrArg (fun t : CommRingCat.of k ⟶ Γ(Spec (CommRingCat.of A), U) => t a) he

variable [IsAlgClosed k] {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [_root_.IsReduced A] {n : ℕ}

private def classicalOpens (π : MvPolynomial (Fin n) k →ₐ[k] A) (hπ : Function.Surjective π) :
    (Spec (CommRingCat.of A)).Opens ⥤ Opens (presentedSet π).Points where
  obj := classicalOpen π hπ
  map i := homOfLE fun _ hx => i.le hx

private def sectionIso (π : MvPolynomial (Fin n) k →ₐ[k] A) (hπ : Function.Surjective π)
    (s : SectionEquivalences π hπ) (hs : IsSectionComparison s) :
    algebraPresheaf (specScalar (k := k) A) ≅
      (classicalOpens π hπ).op ⋙ regularPresheaf (presentedSet π) :=
  NatIso.ofComponents (fun U => by
    letI : Algebra k (spectrumSections U.unop) :=
      (chartScalarMap (specScalar (k := k) A) U.unop).hom.toAlgebra
    let e : spectrumSections U.unop ≃ₐ[k] regularFunctions (classicalOpen π hπ U.unop) :=
      { toRingEquiv := s U.unop
        commutes' := fun a => by
          change s U.unop (chartScalarMap (specScalar (k := k) A) U.unop a) = _
          rw [specScalar_sections]
          exact hs.2.1 U.unop a }
    exact CommAlgCat.isoMk e) (fun {U V} i => by
      apply CommAlgCat.hom_ext
      apply DFunLike.ext _ _
      intro a
      exact hs.2.2 U.unop V.unop i.unop.le a)

private def affineComparisonIso (π : MvPolynomial (Fin n) k →ₐ[k] A) (hπ : Function.Surjective π)
    (e : (presentedSet π).Points ≃ₜ closedPoints (PrimeSpectrum A))
    (he : ∀ x, (e x).val = spectrumPoint π hπ x)
    (s : SectionEquivalences π hπ) (hs : IsSectionComparison s) :
    affineModel (presentedSet π) ≅ closedSpace (affineObject (k := k) A) := by
  let E : TopCat.of (presentedSet π).Points ≅ (closedSpace (affineObject (k := k) A)).carrier :=
    TopCat.isoOfHomeo e
  apply PresheafedSpace.isoOfComponents E
  refine (eqToIso ?_).trans (Functor.isoWhiskerLeft
    (ambientOpens (Spec (CommRingCat.of A))).op (sectionIso π hπ s hs).symm)
  have h : Opens.map E.hom =
      ambientOpens (Spec (CommRingCat.of A)) ⋙ classicalOpens π hπ := by
    refine CategoryTheory.Functor.ext (fun V => ?_) (fun _ _ _ => Subsingleton.elim _ _)
    apply Opens.ext
    exact Set.ext fun x => ((mem_ambientOpens (Spec (CommRingCat.of A)) V (e x)).symm).trans
      (by rw [he x]; rfl)
  exact congrArg (fun F : Opens (closedPoints (PrimeSpectrum A)) ⥤ Opens (presentedSet π).Points =>
    F.op ⋙ regularPresheaf (presentedSet π)) h

omit [IsAlgClosed k] in
private theorem fromSpec_over (X : ReducedFiniteType k) (U : X.obj.left.Opens) (hU : IsAffineOpen U) :
    letI : Algebra k Γ(X.obj.left, U) := (chartScalarMap X.obj.hom U).hom.toAlgebra
    hU.fromSpec ≫ X.obj.hom = specScalar (k := k) Γ(X.obj.left, U) := by
  let : Algebra k Γ(X.obj.left, U) := (chartScalarMap X.obj.hom U).hom.toAlgebra
  apply ext_to_Spec
  change (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (hU.fromSpec ≫ X.obj.hom).appTop =
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (specScalar (k := k) Γ(X.obj.left, U)).appTop
  rw [← Scheme.ΓSpecIso_inv_naturality, Scheme.Hom.comp_appTop]
  have h : (homOfLE le_top : (⊤ : (Spec Γ(X.obj.left, U)).Opens) ⟶ ⊤).op = 𝟙 _ :=
    Subsingleton.elim _ _
  have hp := hU.fromSpec_app_of_le (⊤ : X.obj.left.Opens) le_top
  erw [h, (Spec Γ(X.obj.left, U)).presheaf.map_id, Category.comp_id] at hp
  calc
    _ = (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.obj.hom.appTop ≫
        (X.obj.left.presheaf.map (homOfLE le_top : U ⟶ ⊤).op ≫
          (Scheme.ΓSpecIso Γ(X.obj.left, U)).inv) :=
      congrArg (fun t : Γ(X.obj.left, ⊤) ⟶ Γ(Spec Γ(X.obj.left, U), ⊤) =>
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.obj.hom.appTop ≫ t) hp
    _ = _ := by
      rw [← Category.assoc, ← Category.assoc]
      rfl

private abbrev modelSpace (X : ReducedFiniteType k) : SheafedSpace (CommAlgCat.{u} k) :=
  ⟨closedSpace X, closedSpace_isSheaf X⟩

/-- The section comparison for the chosen polynomial presentation gives the
chart over the entire affine open. -/
private theorem chart_exists (X : ReducedFiniteType k)
    (U : X.obj.left.Opens) (hU : IsAffineOpen U) :
    ∃ C : AffineChart (modelSpace X), Set.range C.embedding.base =
      Subtype.val ⁻¹' (U : Set X.obj.left) := by
  let A := Γ(X.obj.left, U)
  let : Algebra k A := (chartScalarMap X.obj.hom U).hom.toAlgebra
  let : _root_.IsReduced A := X.property.1.component_reduced U
  let : Algebra.FiniteType k A :=
    RingHom.finiteType_algebraMap.mp
      (SchemeFoundations.FiniteTypeClosedPoints.chart_scalar_finite_type
        k X.obj.left X.obj.hom X.property.2.1 U hU)
  let V := affineObject (k := k) A
  let f : V ⟶ X := ObjectProperty.homMk (Over.homMk hU.fromSpec (fromSpec_over X U hU))
  obtain ⟨n, π, hπ, -⟩ := SchemeFoundations.AffineClosedPointComparison.reduced_finite_type_presentation
    (k := k) (A := A)
  obtain ⟨⟨e, he⟩, -⟩ := SchemeFoundations.AffineClosedPointComparison.closed_point_topology π hπ
  obtain ⟨s, hs⟩ := SchemeFoundations.AffineClosedPointComparison.section_comparison π hπ
  let E := affineComparisonIso π hπ e he s hs
  let g := closedSchemeMap f (keepsClosedPoints f)
  have hf : IsOpenImmersion f.hom.left := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  let : PresheafedSpace.IsOpenImmersion g := closedMap_openImmersion f (keepsClosedPoints f)
  let b := E.hom ≫ g
  have hb : PresheafedSpace.IsOpenImmersion b := by
    dsimp only [b]
    infer_instance
  refine ⟨⟨n, presentedSet π, b, hb⟩, ?_⟩
  change Set.range (fun x => g.base (e x)) = Subtype.val ⁻¹' (U : Set X.obj.left)
  rw [show Set.range (fun x => g.base (e x)) = Set.range g.base from
    (Function.Surjective.range_comp e.surjective _)]
  exact (closedMap_range f (keepsClosedPoints f)).trans
    (congrArg (fun T => Subtype.val ⁻¹' T) hU.range_fromSpec)

theorem closed_point_atlas_conditional : ClosedPointAtlas.{u} := by
  intro k _ _ X
  classical
  let : QuasiCompact X.obj.hom := X.property.2.2
  let : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  obtain ⟨I, hI, hCover⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp
    (show IsCompact ((⊤ : X.obj.left.Opens) : Set X.obj.left) from isCompact_univ)
  let : Fintype I := hI.fintype
  let d := Fintype.equivFin I
  choose C hC using fun i : I => chart_exists X i.val.1 i.val.2
  refine ⟨⟨⟨modelSpace X, Fintype.card I, C ∘ d.symm, ?_⟩, Iso.refl _⟩⟩
  intro x
  have hx : x.val ∈ (⊤ : X.obj.left.Opens) := trivial
  rw [hCover, Opens.mem_iSup] at hx
  obtain ⟨i, hi⟩ := hx
  obtain ⟨hiI, hx⟩ := Opens.mem_iSup.mp hi
  let j : I := ⟨i, hiI⟩
  have hr : x ∈ Set.range (C j).embedding.base := by
    rw [hC]
    exact hx
  obtain ⟨y, hy⟩ := hr
  refine ⟨d j, ?_⟩
  change ∃ y, (C (d.symm (d j))).embedding.base y = x
  rw [d.symm_apply_apply j]
  exact ⟨y, hy⟩

end Atlas

theorem comparison_functor_conditional (h : RegularMapEquivalence.{u}) : ComparisonFunctor.{u} :=
  comparison_functor_of_atlas h closed_point_atlas_conditional

end SchemeFoundations.ClassicalComparisonMorphisms

universe v8_closure_d757590cc192024f_u0
noncomputable def _root_.«SchemeFoundations».«ClassicalComparisonMorphisms».«closedSchemeMap» : _root_.«Specs».«SchemeFoundations».«ClassicalComparisonMorphisms».«ClosedSchemeMapType».{v8_closure_d757590cc192024f_u0} :=
  @_root_.«SchemeFoundations».«ClassicalComparisonMorphisms».«closedSchemeMap_conditional».{v8_closure_d757590cc192024f_u0}
noncomputable def _root_.«SchemeFoundations».«ClassicalComparisonMorphisms».«closedSpace» : _root_.«Specs».«SchemeFoundations».«ClassicalComparisonMorphisms».«ClosedSpaceType».{v8_closure_d757590cc192024f_u0} :=
  @_root_.«SchemeFoundations».«ClassicalComparisonMorphisms».«closedSpace_conditional».{v8_closure_d757590cc192024f_u0}
theorem _root_.«SchemeFoundations».«ClassicalComparisonMorphisms».«closed_point_atlas» : _root_.«Specs».«SchemeFoundations».«ClassicalComparisonMorphisms».«ClosedPointAtlas».{v8_closure_d757590cc192024f_u0} :=
  @_root_.«SchemeFoundations».«ClassicalComparisonMorphisms».«closed_point_atlas_conditional».{v8_closure_d757590cc192024f_u0}
theorem _root_.«SchemeFoundations».«ClassicalComparisonMorphisms».«comparison_functor» : _root_.«Specs».«SchemeFoundations».«ClassicalComparisonMorphisms».«ComparisonFunctor».{v8_closure_d757590cc192024f_u0} :=
  @_root_.«SchemeFoundations».«ClassicalComparisonMorphisms».«comparison_functor_conditional».{v8_closure_d757590cc192024f_u0} (@_root_.«SchemeFoundations».«ClassicalPrevarieties».«regular_map_equivalence».{v8_closure_d757590cc192024f_u0})
theorem _root_.«SchemeFoundations».«ClassicalComparisonMorphisms».«comparison_hom_equiv» : _root_.«Specs».«SchemeFoundations».«ClassicalComparisonMorphisms».«ComparisonHomEquiv».{v8_closure_d757590cc192024f_u0} :=
  @_root_.«SchemeFoundations».«ClassicalComparisonMorphisms».«comparison_hom_equiv_conditional».{v8_closure_d757590cc192024f_u0} (@_root_.«SchemeFoundations».«ClassicalPrevarieties».«regular_map_equivalence».{v8_closure_d757590cc192024f_u0})
theorem _root_.«SchemeFoundations».«ClassicalComparisonMorphisms».«open_comparison» : _root_.«Specs».«SchemeFoundations».«ClassicalComparisonMorphisms».«OpenComparison».{v8_closure_d757590cc192024f_u0} :=
  @_root_.«SchemeFoundations».«ClassicalComparisonMorphisms».«open_comparison_conditional».{v8_closure_d757590cc192024f_u0}
