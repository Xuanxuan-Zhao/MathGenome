import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalPrevarieties
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalRegularSheaf
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-! Classical prevarieties, with residue evaluation on their affine charts. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.ClassicalAffineSets
open TopCat.Presheaf

noncomputable section

namespace SchemeFoundations.ClassicalPrevarieties

open Specs.SchemeFoundations.ClassicalPrevarieties

universe u

abbrev affineModel := @Specs.SchemeFoundations.ClassicalPrevarieties.affineModel
abbrev AffineChart := @Specs.SchemeFoundations.ClassicalPrevarieties.AffineChart
abbrev Prevariety := @Specs.SchemeFoundations.ClassicalPrevarieties.Prevariety
abbrev affineEvaluation := @Specs.SchemeFoundations.ClassicalPrevarieties.affineEvaluation
abbrev Prevariety.stalkEvaluation {k : Type u} [Field k] [IsAlgClosed k]
    (X : Prevariety k) (x : X.space) :=
  Specs.SchemeFoundations.ClassicalPrevarieties.Prevariety.stalkEvaluation X x
abbrev Prevariety.sectionValues {k : Type u} [Field k] [IsAlgClosed k]
    (X : Prevariety k) (U : Opens X.space) (s : X.space.presheaf.obj (op U)) (x : U) :=
  Specs.SchemeFoundations.ClassicalPrevarieties.Prevariety.sectionValues X U s x
abbrev IsRegularMap := @Specs.SchemeFoundations.ClassicalPrevarieties.IsRegularMap
abbrev RegularMap := @Specs.SchemeFoundations.ClassicalPrevarieties.RegularMap
abbrev LocalMorphism := @Specs.SchemeFoundations.ClassicalPrevarieties.LocalMorphism
abbrev overlap := @Specs.SchemeFoundations.ClassicalPrevarieties.overlap
abbrev openChartMap := @Specs.SchemeFoundations.ClassicalPrevarieties.openChartMap
abbrev affineProduct := @Specs.SchemeFoundations.ClassicalPrevarieties.affineProduct

variable {k : Type u} [Field k]


private local instance forgetPreservesFilteredColimits :
    PreservesFilteredColimits (forget (CommAlgCat.{u} k)) where
  preserves_filtered_colimits J _ _ := by
    let := IsFiltered.isConnected (C := J)
    change PreservesColimitsOfShape J ((commAlgCatEquivUnder (CommRingCat.of k)).functor ⋙
      Under.forget (CommRingCat.of k) ⋙ forget CommRingCat.{u})
    infer_instance

private local instance forgetPreservesLimits : PreservesLimits (forget (CommAlgCat.{u} k)) := by
  change PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of k)).functor ⋙
    Under.forget (CommRingCat.of k) ⋙ forget CommRingCat.{u})
  infer_instance

theorem affine_evaluation_germ : AffineEvaluationGerm.{u} := by
  intro k _ n Z U x s
  change (((affineModel Z).presheaf.germ U x.val x.property) ≫ affineEvaluation x.val) s = _
  delta affineEvaluation Specs.SchemeFoundations.ClassicalPrevarieties.affineEvaluation germ
  let D := (OpenNhds.inclusion (X := TopCat.of Z.Points) x.val).op ⋙
    Specs.SchemeFoundations.ClassicalRegularSheaf.regularPresheaf Z
  erw [colimit.ι_desc (F := D)]
  rfl

private theorem affine_evaluation_isLocal {n : ℕ} {Z : AlgebraicSet k n} (x : Z.Points) :
    IsLocalHom (affineEvaluation x).hom.toRingHom := by
  let F := Specs.SchemeFoundations.ClassicalRegularSheaf.regularPresheaf Z
  constructor
  intro a ha
  obtain ⟨U, hx, s, rfl⟩ := F.exists_germ_eq a
  change IsUnit (affineEvaluation x (F.germ U x hx s)) at ha
  have hval : s.val ⟨x, hx⟩ ≠ 0 := by
    rw [← affine_evaluation_germ Z U ⟨x, hx⟩ s]
    exact ha.ne_zero
  obtain ⟨V, hVU, hxV, p, q, hfrac⟩ := s.property ⟨x, hx⟩
  have hp : AlgebraicSet.eval x p ≠ 0 := by
    intro hz
    apply hval
    rw [(hfrac ⟨x, hxV⟩).2, hz, zero_div]
  let W := V ⊓ AlgebraicSet.distinguishedOpen p
  have hxW : x ∈ W := ⟨hxV, hp⟩
  let i : W ⟶ U := homOfLE (inf_le_left.trans hVU)
  let t : AlgebraicSet.regularFunctions W :=
    ⟨fun y => AlgebraicSet.eval y.val q / AlgebraicSet.eval y.val p,
      SchemeFoundations.ClassicalAffineSets.AlgebraicSet.regular_fraction q p (fun y => y.property.2)⟩
  let sW : AlgebraicSet.regularFunctions W := F.map i.op s
  have hprod : sW * t = 1 := by
    apply Subtype.ext
    funext y
    obtain ⟨hq, hs⟩ := hfrac ⟨y.val, y.property.1⟩
    change s.val ⟨y.val, _⟩ * (AlgebraicSet.eval y.val q / AlgebraicSet.eval y.val p) = 1
    rw [hs, div_mul_div_comm, mul_comm (AlgebraicSet.eval y.val q), div_self (mul_ne_zero y.property.2 hq)]
  refine isUnit_iff_exists_inv.mpr ⟨F.germ W x hxW t, ?_⟩
  rw [← F.germ_res_apply i x hxW s]
  let g : AlgebraicSet.regularFunctions W →ₐ[k] F.stalk x := (F.germ W x hxW).hom
  change g sW * g t = 1
  exact (map_mul g sW t).symm.trans ((congrArg g hprod).trans (map_one g))

theorem affine_prevariety : AffinePrevariety.{u} := by
  intro k _ _ n Z
  let X : SheafedSpace (CommAlgCat.{u} k) :=
    { affineModel Z with IsSheaf := SchemeFoundations.ClassicalRegularSheaf.regular_isSheaf Z }
  let A : AffineChart X := ⟨n, Z, 𝟙 _, PresheafedSpace.IsOpenImmersion.ofIso (Iso.refl (affineModel Z))⟩
  exact ⟨⟨X, 1, fun _ => A, fun x => ⟨0, x, rfl⟩⟩, rfl⟩

private theorem eq_of_local_algebra_maps {R : Type u} [CommRing R] [Algebra k R]
    (f g : R →ₐ[k] k) [IsLocalHom g.toRingHom] : f = g := by
  ext a
  let b := a - algebraMap k R (f a)
  have hb : f b = 0 := by simp [b]
  have hnu : ¬ IsUnit b := fun h => (h.map f).ne_zero hb
  have hg : g b = 0 := by
    by_contra h
    exact hnu (isUnit_of_map_unit g.toRingHom b (isUnit_iff_ne_zero.mpr h))
  exact (sub_eq_zero.mp (show g a - f a = 0 by simpa [b] using hg)).symm

private theorem iso_isLocal {R S : CommAlgCat.{u} k} (e : R ≅ S) :
    IsLocalHom e.hom.hom.toRingHom :=
  isLocalHom_of_leftInverse e.inv.hom.toRingHom
    (fun r => by simp)

theorem stalk_evaluation_isLocal : StalkEvaluationIsLocal.{u} := by
  intro k _ _ X x
  unfold Specs.SchemeFoundations.ClassicalPrevarieties.Prevariety.stalkEvaluation
  let i := (X.covers x).choose
  let y := (X.covers x).choose_spec.choose
  let : PresheafedSpace.IsOpenImmersion (X.chart i).embedding := (X.chart i).isOpenImmersion
  let g := (X.chart i).embedding.stalkMap (show affineModel (X.chart i).algebraicSet from y)
  let t := eqToIso (congrArg X.space.presheaf.stalk
    (X.covers x).choose_spec.choose_spec.symm)
  have : IsIso g := PresheafedSpace.IsOpenImmersion.stalk_iso _ _
  let : IsLocalHom g.hom.toRingHom := iso_isLocal (asIso g)
  let : IsLocalHom (affineEvaluation y).hom.toRingHom := affine_evaluation_isLocal y
  let : IsLocalHom t.hom.hom.toRingHom := iso_isLocal t
  change IsLocalHom (((affineEvaluation y).hom.toRingHom.comp g.hom.toRingHom).comp
    t.hom.hom.toRingHom)
  infer_instance

theorem chart_evaluation : ChartEvaluation.{u} := by
  intro k _ _ X A y
  apply CommAlgCat.hom_ext
  let := stalk_evaluation_isLocal X (A.embedding.base y)
  exact eq_of_local_algebra_maps _ _

theorem stalk_residue_field : StalkResidueField.{u} := by
  intro k _ _ X x
  let R := X.space.presheaf.stalk x
  let f : R →ₐ[k] k := (X.stalkEvaluation x).hom
  let : IsLocalHom f.toRingHom := stalk_evaluation_isLocal X x
  let : IsLocalRing R := f.toRingHom.domain_isLocalRing
  have hker : RingHom.ker f.toRingHom = IsLocalRing.maximalIdeal R := by
    ext a
    change f a = 0 ↔ ¬ IsUnit a
    have hu : f a ≠ 0 ↔ IsUnit a :=
      isUnit_iff_ne_zero.symm.trans (isUnit_map_iff f.toRingHom a)
    simpa only [not_ne_iff] using not_congr hu
  let lift := Ideal.Quotient.liftₐ (IsLocalRing.maximalIdeal R) f
    (fun a ha => RingHom.mem_ker.mp (hker.symm ▸ ha))
  have hmap (a : R) : lift (IsLocalRing.residue R a) = f a := rfl
  have hinj : Function.Injective lift := by
    apply (injective_iff_map_eq_zero lift).mpr
    intro a
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective a
    intro hb
    apply (IsLocalRing.residue_eq_zero_iff b).mpr
    rw [← hker]
    exact RingHom.mem_ker.mpr hb
  have hsurj : Function.Surjective lift := by
    intro a
    exact ⟨algebraMap k _ a, lift.commutes a⟩
  exact ⟨inferInstance, AlgEquiv.ofBijective lift ⟨hinj, hsurj⟩, hmap⟩

section Maps

variable [IsAlgClosed k] {X Y : Prevariety k}

private def sectionEvaluation (X : Prevariety k) (U : Opens X.space) (x : U) :
    X.space.presheaf.obj (op U) →ₐ[k] k :=
  (X.space.presheaf.germ U x.val x.property ≫ X.stalkEvaluation x.val).hom

private theorem section_values_restrict (X : Prevariety k) {U V : Opens X.space}
    (i : op U ⟶ op V) (s : X.space.presheaf.obj (op U)) (x : V) :
    X.sectionValues V (X.space.presheaf.map i s) x =
      X.sectionValues U s ⟨x.val, i.unop.le x.property⟩ := by
  exact congrArg (fun t => X.stalkEvaluation x.val t)
    (X.space.presheaf.germ_res_apply' i x.val x.property s)

private theorem chart_section_values (X : Prevariety k) (A : AffineChart X.space)
    (U : Opens X.space) (s : X.space.presheaf.obj (op U))
    (y : (Opens.map A.embedding.base).obj U) :
    (A.embedding.c.app (op U) s).val y = X.sectionValues U s ⟨A.embedding.base y.val, y.property⟩ := by
  have hg := PresheafedSpace.stalkMap_germ_assoc A.embedding U y.val y.property (affineEvaluation y.val)
  rw [chart_evaluation X A y.val] at hg
  exact (affine_evaluation_germ A.algebraicSet _ y (A.embedding.c.app (op U) s)).symm.trans
    (ConcreteCategory.congr_hom hg s).symm

theorem section_values_injective : SectionValuesInjective.{u} := by
  intro k _ _ X U s t h
  apply TopCat.Presheaf.section_ext X.space.sheaf U
  intro x hx
  obtain ⟨i, y, rfl⟩ := X.covers x
  let A := X.chart i
  let : PresheafedSpace.IsOpenImmersion A.embedding := A.isOpenImmersion
  have hi : IsIso (A.embedding.stalkMap y) := PresheafedSpace.IsOpenImmersion.stalk_iso _ _
  have he : A.embedding.c.app (op U) s = A.embedding.c.app (op U) t := by
    apply Subtype.ext
    funext z
    exact (chart_section_values X A U s z).trans
      ((congrFun h ⟨A.embedding.base z.val, z.property⟩).trans
        (chart_section_values X A U t z).symm)
  apply (CommAlgCat.algEquivOfIso (asIso (A.embedding.stalkMap y))).injective
  change (A.embedding.stalkMap y) (X.space.presheaf.germ U (A.embedding.base y) hx s) =
    (A.embedding.stalkMap y) (X.space.presheaf.germ U (A.embedding.base y) hx t)
  have hg := PresheafedSpace.stalkMap_germ A.embedding U y hx
  exact (ConcreteCategory.congr_hom hg s).trans
    ((congrArg (fun b => (affineModel A.algebraicSet).presheaf.germ
      ((Opens.map A.embedding.base).obj U) y hx b) he).trans
        (ConcreteCategory.congr_hom hg t).symm)

theorem local_morphism_pointwise : LocalMorphismPointwise.{u} := by
  intro k _ _ X Y f
  have h (x : X.space) :
      f.val.stalkMap x ≫ X.stalkEvaluation x = Y.stalkEvaluation (f.val.base x) := by
    apply CommAlgCat.hom_ext
    let := stalk_evaluation_isLocal Y (f.val.base x)
    exact eq_of_local_algebra_maps _ _
  refine ⟨h, fun U s x => ?_⟩
  have hg := PresheafedSpace.stalkMap_germ_assoc f.val U x.val x.property (X.stalkEvaluation x.val)
  rw [h] at hg
  exact (ConcreteCategory.congr_hom hg s).symm

private def regularOfLocal (f : LocalMorphism X Y) : RegularMap X Y :=
  ⟨f.val.base, fun U s => ⟨f.val.c.app (op U) s, (local_morphism_pointwise f).2 U s⟩⟩

private def pullSection (f : RegularMap X Y) (U : Opens Y.space)
    (s : Y.space.presheaf.obj (op U)) : X.space.presheaf.obj (op ((Opens.map f.val).obj U)) :=
  (f.property U s).choose

private theorem pullSection_values (f : RegularMap X Y) (U : Opens Y.space)
    (s : Y.space.presheaf.obj (op U)) (x : (Opens.map f.val).obj U) :
    sectionEvaluation X _ x (pullSection f U s) =
      sectionEvaluation Y U ⟨f.val x.val, x.property⟩ s :=
  (f.property U s).choose_spec x

private def regularPullback (f : RegularMap X Y) (U : Opens Y.space) :
    Y.space.presheaf.obj (op U) →ₐ[k] X.space.presheaf.obj (op ((Opens.map f.val).obj U)) where
  toFun := pullSection f U
  map_one' := by
    apply section_values_injective
    funext x
    change sectionEvaluation X _ x (pullSection f U 1) = sectionEvaluation X _ x 1
    rw [pullSection_values, map_one, map_one]
  map_zero' := by
    apply section_values_injective
    funext x
    change sectionEvaluation X _ x (pullSection f U 0) = sectionEvaluation X _ x 0
    rw [pullSection_values, map_zero, map_zero]
  map_mul' a b := by
    apply section_values_injective
    funext x
    change sectionEvaluation X _ x (pullSection f U (a * b)) =
      sectionEvaluation X _ x (pullSection f U a * pullSection f U b)
    rw [pullSection_values, map_mul, map_mul, pullSection_values, pullSection_values]
  map_add' a b := by
    apply section_values_injective
    funext x
    change sectionEvaluation X _ x (pullSection f U (a + b)) =
      sectionEvaluation X _ x (pullSection f U a + pullSection f U b)
    rw [pullSection_values, map_add, map_add, pullSection_values, pullSection_values]
  commutes' a := by
    apply section_values_injective
    funext x
    change sectionEvaluation X _ x (pullSection f U (algebraMap k _ a)) =
      sectionEvaluation X _ x (algebraMap k _ a)
    rw [pullSection_values, AlgHom.commutes, AlgHom.commutes]

private def regularPresheafedMap (f : RegularMap X Y) :
    X.space.toPresheafedSpace ⟶ Y.space.toPresheafedSpace where
  base := f.val
  c := {
    app := fun U => CommAlgCat.ofHom (regularPullback f U.unop)
    naturality := by
      intro U V i
      apply CommAlgCat.hom_ext
      ext s
      apply section_values_injective
      funext x
      change X.sectionValues _ (pullSection f V.unop (Y.space.presheaf.map i s)) x =
        X.sectionValues _ (X.space.presheaf.map ((Opens.map f.val).op.map i)
          (pullSection f U.unop s)) x
      rw [section_values_restrict X]
      exact ((f.property V.unop (Y.space.presheaf.map i s)).choose_spec x).trans
        ((section_values_restrict Y i s ⟨f.val x.val, x.property⟩).trans
          ((f.property U.unop s).choose_spec
            ⟨x.val, (((Opens.map f.val).op.map i).unop.le x.property)⟩).symm) }

private def localOfRegular (f : RegularMap X Y) : LocalMorphism X Y := by
  refine ⟨regularPresheafedMap f, fun x => ?_⟩
  let g := regularPresheafedMap f
  have h : g.stalkMap x ≫ X.stalkEvaluation x = Y.stalkEvaluation (f.val x) := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro U hx
    rw [← Category.assoc, PresheafedSpace.stalkMap_germ, Category.assoc]
    apply CommAlgCat.hom_ext
    ext s
    exact pullSection_values f U s ⟨x, hx⟩
  constructor
  intro a ha
  have hu : IsUnit ((g.stalkMap x ≫ X.stalkEvaluation x).hom.toRingHom a) :=
    ha.map (X.stalkEvaluation x).hom.toRingHom
  rw [h] at hu
  exact (stalk_evaluation_isLocal Y (f.val x)).map_nonunit a hu

theorem regular_map_equivalence : RegularMapEquivalence.{u} := by
  intro k _ _ X Y
  refine ⟨{
    toFun := localOfRegular
    invFun := regularOfLocal
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun f => ?_ }, fun _ => rfl⟩
  apply Subtype.ext
  refine PresheafedSpace.ext (regularPresheafedMap (regularOfLocal f)) f.val rfl ?_
  change (regularPresheafedMap (regularOfLocal f)).c ≫
    Functor.whiskerRight (𝟙 (Opens.map f.val.base).op) X.space.presheaf = f.val.c
  erw [Functor.whiskerRight_id', Category.comp_id]
  ext U s
  apply section_values_injective
  funext x
  have hp := (local_morphism_pointwise f).2 U s x
  exact ((regularOfLocal f).property U s).choose_spec x |>.trans hp.symm

end Maps

open PresheafedSpace.IsOpenImmersion

private theorem open_chart_map_range {X : SheafedSpace (CommAlgCat.{u} k)} (A B : AffineChart X) :
    Set.range (openChartMap A (overlap A B)).base =
      Set.range A.embedding.base ∩ Set.range B.embedding.base := by
  let : PresheafedSpace.IsOpenImmersion B.embedding := B.isOpenImmersion
  have hB : (↑((opensFunctor B.embedding).obj ⊤) : Set X) = Set.range B.embedding.base := by
    change B.embedding.base '' (Set.univ : Set (affineModel B.algebraicSet)) = _
    exact Set.image_univ
  ext x
  change (∃ y : overlap A B, A.embedding.base y.val = x) ↔
    x ∈ Set.range A.embedding.base ∩ Set.range B.embedding.base
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y.val, rfl⟩, hB ▸ y.property⟩
  · rintro ⟨⟨y, rfl⟩, hy⟩
    refine ⟨⟨y, ?_⟩, rfl⟩
    change A.embedding.base y ∈ (↑((opensFunctor B.embedding).obj ⊤) : Set X)
    rw [hB]
    exact hy

theorem overlap_transition : OverlapTransition.{u} := by
  intro k _ X A B
  let : PresheafedSpace.IsOpenImmersion A.embedding := A.isOpenImmersion
  let : PresheafedSpace.IsOpenImmersion B.embedding := B.isOpenImmersion
  let f := openChartMap A (overlap A B)
  let g := openChartMap B (overlap B A)
  let : PresheafedSpace.IsOpenImmersion f :=
    PresheafedSpace.IsOpenImmersion.comp _ _
  let : PresheafedSpace.IsOpenImmersion g :=
    PresheafedSpace.IsOpenImmersion.comp _ _
  have h : Set.range f.base = Set.range g.base := by
    rw [open_chart_map_range, open_chart_map_range, Set.inter_comm]
  let e := isoOfRangeEq f g h
  have he : e.hom ≫ g = f := lift_fac g f (le_of_eq h)
  refine ⟨e, he, fun e' he' => ?_⟩
  apply Iso.ext
  exact (cancel_mono g).mp (he'.trans he.symm)

theorem affine_product_carrier : AffineProductCarrier.{u} := by
  intro k _ m n Z W x
  have zeroVanishing {d : ℕ} (V : AlgebraicSet k d) :
      MvPolynomial.zeroLocus k (MvPolynomial.vanishingIdeal k V.carrier) = V.carrier := by
    obtain ⟨I, hI⟩ := V.isZeroLocus
    apply le_antisymm _ (MvPolynomial.zeroLocus_vanishingIdeal_le _)
    rw [← hI]
    exact MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus I)
  have renameLocus {d : ℕ} (V : AlgebraicSet k d) (j : Fin d → Fin (m + n)) :
      (MvPolynomial.vanishingIdeal k V.carrier).map (MvPolynomial.rename j).toRingHom ≤
        MvPolynomial.vanishingIdeal k {x} ↔ x ∘ j ∈ V.carrier := by
    rw [Ideal.map_le_iff_le_comap]
    conv_rhs => rw [← zeroVanishing V]
    change (∀ p ∈ MvPolynomial.vanishingIdeal k V.carrier,
      MvPolynomial.rename j p ∈ MvPolynomial.vanishingIdeal k {x}) ↔ _
    simp only [MvPolynomial.mem_vanishingIdeal_singleton_iff, MvPolynomial.aeval_rename]
    rfl
  change x ∈ MvPolynomial.zeroLocus k (_ ⊔ _) ↔ _
  rw [← Set.singleton_subset_iff, MvPolynomial.le_zeroLocus_iff_le_vanishingIdeal,
    sup_le_iff, renameLocus, renameLocus]

end SchemeFoundations.ClassicalPrevarieties
