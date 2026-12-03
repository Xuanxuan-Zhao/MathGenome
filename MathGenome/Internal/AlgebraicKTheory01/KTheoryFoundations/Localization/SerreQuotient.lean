import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.SerreQuotient
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Subcategory

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open scoped ZeroObject

universe u v

namespace KTheoryFoundations.SerreQuotient

variable {A : Type u} [Category.{v} A]

abbrev Subcategory (P : ObjectProperty A) := P.FullSubcategory
abbrev inclusion (P : ObjectProperty A) : Subcategory P ⥤ A := P.ι

variable [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]

abbrev Quotient := Specs.D04Serre.quotient P
noncomputable abbrev s : A ⥤ Quotient P := Specs.D04Serre.quotientFunctor P

noncomputable abbrev quotientAbelian : Abelian (Quotient P) := Specs.D04Serre.quotientAbelian P

private lemma closedUnderBinaryProducts : P.IsClosedUnderBinaryProducts := by
  apply IsClosedUnderLimitsOfShape.mk'
  rintro _ ⟨F, hmem⟩
  let X := F.obj ⟨WalkingPair.left⟩
  let Y := F.obj ⟨WalkingPair.right⟩
  have hprod : P (X ⊞ Y) :=
    P.prop_X₂_of_shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact
      (hmem _) (hmem _)
  exact P.prop_of_iso (biprod.isoProd X Y ≪≫ HasLimit.isoOfNatIso (diagramIsoPair F).symm) hprod

instance subcategoryClosedUnderFiniteProducts : P.IsClosedUnderFiniteProducts := by
  have := closedUnderBinaryProducts P
  exact IsClosedUnderFiniteProducts.mk'

instance subcategoryAbelian : Abelian (Subcategory P) := inferInstanceAs (Abelian P.FullSubcategory)

theorem subcategory_isAbelian : Nonempty (Abelian (Subcategory P)) :=
  ⟨subcategoryAbelian P⟩

theorem inclusion_exact :
    PreservesFiniteLimits (inclusion P) ∧ PreservesFiniteColimits (inclusion P) := by
  constructor
  · rw [((Functor.preservesFiniteLimits_tfae (inclusion P)).out 4 3 :)]
    intro _ _ f
    exact P.preservesKernels_ι f
  · rw [((Functor.preservesFiniteColimits_tfae (inclusion P)).out 4 3 :)]
    intro _ _ f
    exact P.preservesCokernels_ι f

theorem exact : PreservesFiniteLimits (s P) ∧ PreservesFiniteColimits (s P) :=
  ⟨inferInstance, inferInstance⟩

instance essSurj : (s P).EssSurj := Localization.essSurj (s P) P.isoModSerre

theorem isZero_obj_iff (X : A) : IsZero ((s P).obj X) ↔ P X :=
  SerreClassLocalization.isZero_obj_iff (s P) P X

/-- The inclusion followed by localization is naturally isomorphic to zero. -/
noncomputable def restrictionIsoZero : inclusion P ⋙ s P ≅ 0 :=
  (Functor.isZero _ (fun X => (isZero_obj_iff P X.obj).2 X.property)).isoZero

theorem restriction_isZero : Nonempty (inclusion P ⋙ s P ≅ 0) :=
  ⟨restrictionIsoZero P⟩

theorem isIso_map_iff {X Y : A} (f : X ⟶ Y) :
    IsIso ((s P).map f) ↔ P (kernel f) ∧ P (cokernel f) :=
  SerreClassLocalization.isIso_map_iff (s P) P f

theorem map_eq_zero_iff {X Y : A} (f : X ⟶ Y) :
    (s P).map f = 0 ↔ P (Abelian.image f) :=
  SerreClassLocalization.map_eq_zero_iff (s P) P f

abbrev Stage := Specs.D04Serre.Stage P
abbrev Refinement {M N : A} := @Specs.D04Serre.Refinement _ _ _ P M N

variable {P} {M N : A}

private instance (S : Stage P M N) : IsIso ((s P).map S.inclusion) :=
  (isIso_map_iff P _).2 S.inclusion_mem

private instance (S : Stage P M N) : IsIso ((s P).map S.projection) :=
  (isIso_map_iff P _).2 S.projection_mem

@[reassoc (attr := simp)]
theorem evaluate_comp_projection (S : Stage P M N) (g : S.Hom) :
    S.evaluate g ≫ (s P).map S.projection =
      inv ((s P).map S.inclusion) ≫ (s P).map g := by
  simp [Specs.D04Serre.Stage.evaluate]

@[reassoc (attr := simp)]
theorem inclusion_comp_evaluate (S : Stage P M N) (g : S.Hom) :
    (s P).map S.inclusion ≫ S.evaluate g =
      (s P).map g ≫ inv ((s P).map S.projection) := by
  simp [Specs.D04Serre.Stage.evaluate]

@[reassoc (attr := simp)]
theorem inclusion_evaluate_projection (S : Stage P M N) (g : S.Hom) :
    (s P).map S.inclusion ≫ S.evaluate g ≫ (s P).map S.projection = (s P).map g := by
  simp

private theorem evaluate_eq_iff (S : Stage P M N) (g : S.Hom)
    (f : (s P).obj M ⟶ (s P).obj N) :
    S.evaluate g = f ↔ (s P).map S.inclusion ≫ f ≫ (s P).map S.projection = (s P).map g := by
  constructor
  · rintro rfl
    simp
  · intro h
    apply (cancel_epi ((s P).map S.inclusion)).mp
    apply (cancel_mono ((s P).map S.projection)).mp
    simp [Category.assoc, h]

theorem evaluate_refinement {S T : Stage P M N} (r : Refinement P S T) (g : S.Hom) :
    T.evaluate (r.hom g) = S.evaluate g := by
  apply (evaluate_eq_iff T _ _).2
  change _ = (s P).map (r.restrict ≫ g ≫ r.descend)
  simp only [← r.restrict_inclusion, ← r.projection_descend, Functor.map_comp, Category.assoc]
  rw [inclusion_evaluate_projection_assoc]

omit [P.IsSerreClass] in
theorem uniqueRefinement (S T : Stage P M N) : Subsingleton (Refinement P S T) := by
  constructor
  intro r t
  have h₁ : r.restrict = t.restrict := (cancel_mono S.inclusion).1
    (r.restrict_inclusion.trans t.restrict_inclusion.symm)
  have h₂ : r.descend = t.descend := (cancel_epi S.projection).1
    (r.projection_descend.trans t.projection_descend.symm)
  cases r
  cases t
  cases h₁
  cases h₂
  rfl

theorem commonStage (S T : Stage P M N) :
    ∃ U : Stage P M N, Nonempty (Refinement P S U) ∧ Nonempty (Refinement P T U) := by
  let a := pullback.fst S.inclusion T.inclusion
  let b := pullback.snd S.inclusion T.inclusion
  let c := pushout.inl S.projection T.projection
  let d := pushout.inr S.projection T.projection
  have ha := MorphismProperty.pullback_fst S.inclusion T.inclusion T.inclusion_mem
  have hc := MorphismProperty.pushout_inl S.projection T.projection T.projection_mem
  let U : Stage P M N :=
    { source := pullback S.inclusion T.inclusion
      target := pushout S.projection T.projection
      inclusion := a ≫ S.inclusion
      projection := S.projection ≫ c
      source_quotient := (P.isoModSerre.comp_mem a S.inclusion ha S.inclusion_mem).2
      target_kernel := (P.isoModSerre.comp_mem S.projection c S.projection_mem hc).1 }
  exact ⟨U, ⟨⟨a, c, rfl, rfl⟩⟩, ⟨⟨b, d, pullback.condition.symm, pushout.condition.symm⟩⟩⟩

theorem evaluate_eq_iff_commonStage {S T : Stage P M N} (f : S.Hom) (g : T.Hom) :
    S.evaluate f = T.evaluate g ↔
      ∃ (U : Stage P M N) (r : Refinement P S U) (t : Refinement P T U), r.hom f = t.hom g := by
  constructor
  · intro h
    obtain ⟨U, ⟨r⟩, ⟨t⟩⟩ := commonStage S T
    have hU : U.evaluate (r.hom f) = U.evaluate (t.hom g) := by
      simpa only [evaluate_refinement] using h
    have hmap : (s P).map (r.hom f) = (s P).map (t.hom g) := by
      simpa only [inclusion_evaluate_projection] using
        congrArg (fun z => (s P).map U.inclusion ≫ z ≫ (s P).map U.projection) hU
    let diff := r.hom f - t.hom g
    have hdiff : P (Abelian.image diff) := (map_eq_zero_iff P _).1 (by
      change (s P).map (r.hom f - t.hom g) = 0
      rw [Functor.map_sub, hmap, sub_self])
    have hk : P.isoModSerre (kernel.ι diff) :=
      P.isoModSerre_of_mono _ (P.prop_of_iso (Abelian.coimageIsoImage diff).symm hdiff)
    let V : Stage P M N :=
      { source := kernel diff
        target := U.target
        inclusion := kernel.ι diff ≫ U.inclusion
        projection := U.projection
        source_quotient := (P.isoModSerre.comp_mem _ _ hk U.inclusion_mem).2
        target_kernel := U.target_kernel }
    have hdiff' : kernel.ι diff ≫ r.hom f = kernel.ι diff ≫ t.hom g := by
      simpa only [diff, Preadditive.comp_sub, sub_eq_zero] using kernel.condition diff
    refine ⟨V, ⟨kernel.ι diff ≫ r.restrict, r.descend, by simp [V, r.restrict_inclusion],
      r.projection_descend⟩,
      ⟨kernel.ι diff ≫ t.restrict, t.descend, by simp [V, t.restrict_inclusion],
        t.projection_descend⟩, ?_⟩
    simpa only [Specs.D04Serre.Refinement.hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Category.assoc] using hdiff'
  · rintro ⟨U, r, t, h⟩
    rw [← evaluate_refinement r f, ← evaluate_refinement t g, h]

variable (P)

theorem leftFraction (f : P.isoModSerre.LeftFraction M N) :
    ∃ (S : Stage P M N) (g : S.Hom),
      S.evaluate g = f.map (s P) (Localization.inverts (s P) _) := by
  let e := Abelian.factorThruImage f.s
  let j := Abelian.image.ι f.s
  have he : P.isoModSerre e := f.hs.1.isoModSerre_factorThruImage
  have hj : P.isoModSerre j := f.hs.2.isoModSerre_image_ι
  let i := pullback.fst f.f j
  let g := pullback.snd f.f j
  let S : Stage P M N :=
    { source := pullback f.f j
      target := Abelian.image f.s
      inclusion := i
      projection := e
      source_quotient := (MorphismProperty.pullback_fst _ _ hj).2
      target_kernel := he.1 }
  refine ⟨S, g, (evaluate_eq_iff S _ _).2 ?_⟩
  change (s P).map i ≫ f.map (s P) (Localization.inverts (s P) _) ≫ (s P).map e = (s P).map g
  have : IsIso ((s P).map j) := (isIso_map_iff P _).2 hj
  have h₁ : (s P).map e ≫ (s P).map j = (s P).map f.s := by
    rw [← Functor.map_comp, Abelian.image.fac]
  have h₂ : i ≫ f.f = g ≫ j := pullback.condition
  apply (cancel_mono ((s P).map j)).mp
  simp only [Category.assoc, h₁, MorphismProperty.LeftFraction.map_comp_map_s, ← Functor.map_comp,
    h₂]

theorem rightFraction (f : P.isoModSerre.RightFraction M N) :
    ∃ (S : Stage P M N) (g : S.Hom),
      S.evaluate g = f.map (s P) (Localization.inverts (s P) _) := by
  let e := Abelian.factorThruImage f.s
  let j := Abelian.image.ι f.s
  have he : P.isoModSerre e := f.hs.1.isoModSerre_factorThruImage
  have hj : P.isoModSerre j := f.hs.2.isoModSerre_image_ι
  let p := pushout.inl f.f e
  let g := pushout.inr f.f e
  let S : Stage P M N :=
    { source := Abelian.image f.s
      target := pushout f.f e
      inclusion := j
      projection := p
      source_quotient := hj.2
      target_kernel := (MorphismProperty.pushout_inl _ _ he).1 }
  refine ⟨S, g, (evaluate_eq_iff S _ _).2 ?_⟩
  change (s P).map j ≫ f.map (s P) (Localization.inverts (s P) _) ≫ (s P).map p = (s P).map g
  have : IsIso ((s P).map e) := (isIso_map_iff P _).2 he
  have h₁ : (s P).map e ≫ (s P).map j = (s P).map f.s := by
    rw [← Functor.map_comp, Abelian.image.fac]
  have h₂ : f.f ≫ p = e ≫ g := pushout.condition
  apply (cancel_epi ((s P).map e)).mp
  simp only [← Category.assoc, h₁, MorphismProperty.RightFraction.map_s_comp_map,
    ← Functor.map_comp, h₂]

theorem exists_representative (f : (s P).obj M ⟶ (s P).obj N) :
    ∃ (S : Stage P M N) (g : S.Hom), S.evaluate g = f := by
  obtain ⟨φ, rfl⟩ := Localization.exists_leftFraction (s P) P.isoModSerre f
  exact leftFraction P φ

/-- A representative can use the chosen cokernel of an actual subobject. -/
theorem exists_subobject_representative (f : (s P).obj M ⟶ (s P).obj N) :
    ∃ (U : Subobject M) (V : Subobject N) (_ : P (cokernel U.arrow)) (_ : P (V : A))
      (g : (U : A) ⟶ cokernel V.arrow),
      (s P).map U.arrow ≫ f ≫ (s P).map (cokernel.π V.arrow) = (s P).map g := by
  obtain ⟨S, g, rfl⟩ := exists_representative P f
  let U := Subobject.mk S.inclusion
  let V := Subobject.mk (kernel.ι S.projection)
  let a := (Subobject.underlyingIso S.inclusion).hom
  have ha : a ≫ S.inclusion = U.arrow := Subobject.underlyingIso_hom_comp_eq_mk _
  have hu : P (cokernel U.arrow) := by
    have hi : IsIso ((s P).map U.arrow) := by
      rw [← ha, Functor.map_comp]
      infer_instance
    exact ((isIso_map_iff P _).1 hi).2
  have hv : P (V : A) :=
    P.prop_of_iso (Subobject.underlyingIso (kernel.ι S.projection)).symm S.target_kernel
  have hz : kernel.ι S.projection ≫ cokernel.π V.arrow = 0 := by
    rw [← Subobject.underlyingIso_arrow (kernel.ι S.projection), Category.assoc]
    simp [V]
  let b := Abelian.epiDesc S.projection (cokernel.π V.arrow) hz
  have hb : S.projection ≫ b = cokernel.π V.arrow := Abelian.comp_epiDesc _ _ _
  refine ⟨U, V, hu, hv, a ≫ g ≫ b, ?_⟩
  simp only [← ha, ← hb, Functor.map_comp, Category.assoc, inclusion_evaluate_projection_assoc]

/-- The identity inclusions give the stage with no restriction or quotient. -/
noncomputable def initialStage (M N : A) : Stage P M N where
  source := M
  target := N
  inclusion := 𝟙 M
  projection := 𝟙 N
  source_quotient := (P.isoModSerre.id_mem M).2
  target_kernel := (P.isoModSerre.id_mem N).1

instance stagesFiltered : IsFiltered (Stage P M N) where
  nonempty := ⟨initialStage P M N⟩
  cocone_objs S T := by
    obtain ⟨U, ⟨r⟩, ⟨t⟩⟩ := commonStage S T
    exact ⟨U, r, t, trivial⟩
  cocone_maps {S T} r t := by
    have := uniqueRefinement S T
    exact ⟨T, 𝟙 T, congrArg (· ≫ 𝟙 T) (Subsingleton.elim r t)⟩

/-- Evaluating representatives gives the cocone of Hom groups. -/
noncomputable def homCocone (M N : A) : Cocone (Specs.D04Serre.homDiagram P M N) where
  pt := AddCommGrpCat.of ((s P).obj M ⟶ (s P).obj N)
  ι :=
    { app S := AddCommGrpCat.ofHom
        { toFun := fun g => S.evaluate g.down
          map_zero' := by simp [Specs.D04Serre.Stage.evaluate]
          map_add' x y := by
            simp [Specs.D04Serre.Stage.evaluate, Preadditive.add_comp, Preadditive.comp_add] }
      naturality _ _ r := by
        apply AddCommGrpCat.ext
        intro g
        exact evaluate_refinement r g.down }

noncomputable def homCoconeIsColimit (M N : A) : IsColimit (homCocone P M N) := by
  let F := Specs.D04Serre.homDiagram P M N
  let G := forget AddCommGrpCat.{max u v}
  let e : Stage P M N ≌ AsSmall.{max u v} (Stage P M N) := AsSmall.equiv
  let : PreservesColimitsOfShape (Stage P M N) G :=
    preservesColimitsOfShape_of_equiv e.symm G
  let : ReflectsColimit F G := reflectsColimit_of_reflectsIsomorphisms F G
  apply isColimitOfReflects G
  apply Types.FilteredColimit.isColimitOf (F ⋙ G)
  · intro f
    obtain ⟨S, g, h⟩ := exists_representative P f
    exact ⟨S, ⟨g⟩, h.symm⟩
  · intro S T f g h
    obtain ⟨U, r, t, heq⟩ := (evaluate_eq_iff_commonStage f.down g.down).1 h
    exact ⟨U, r, t, ULift.ext heq⟩

theorem hom_filteredColimit (M N : A) :
    IsFiltered (Stage P M N) ∧
    ∃ ι : Specs.D04Serre.homDiagram P M N ⟶
        (Functor.const _).obj (AddCommGrpCat.of ((s P).obj M ⟶ (s P).obj N)),
      (∀ (S : Stage P M N) (g : S.Hom), ι.app S ⟨g⟩ = S.evaluate g) ∧
        Nonempty (IsColimit ⟨_, ι⟩) :=
  ⟨inferInstance, (homCocone P M N).ι, fun _ _ => rfl, ⟨homCoconeIsColimit P M N⟩⟩

private noncomputable def mappedKernel {X Y : A} (f : X ⟶ Y) :
    IsLimit (KernelFork.ofι ((s P).map (kernel.ι f))
      (show (s P).map (kernel.ι f) ≫ (s P).map f = 0 by rw [← Functor.map_comp]; simp)) :=
  KernelFork.mapIsLimit _ (kernelIsKernel f) (s P)

theorem kernel_and_cokernel (S : Stage P M N) (g : S.Hom) :
    (∃ (h : ((s P).map (kernel.ι g) ≫ (s P).map S.inclusion) ≫ S.evaluate g = 0),
      Nonempty (IsLimit (KernelFork.ofι _ h))) ∧
    (∃ (h : S.evaluate g ≫ ((s P).map S.projection ≫ (s P).map (cokernel.π g)) = 0),
      Nonempty (IsColimit (CokernelCofork.ofπ _ h))) := by
  constructor
  · have hw : ((s P).map (kernel.ι g) ≫ (s P).map S.inclusion) ≫ S.evaluate g = 0 := by
      rw [Category.assoc, inclusion_comp_evaluate, ← Category.assoc, ← Functor.map_comp]
      simp
    refine ⟨hw, ⟨?_⟩⟩
    apply KernelFork.IsLimit.ofι'
    intro W l hl
    have h : (l ≫ inv ((s P).map S.inclusion)) ≫ (s P).map g = 0 := by
      rw [Category.assoc, ← evaluate_comp_projection, ← Category.assoc, hl, zero_comp]
    obtain ⟨k, hk⟩ := KernelFork.IsLimit.lift' (mappedKernel P g) _ h
    change k ≫ (s P).map (kernel.ι g) = l ≫ inv ((s P).map S.inclusion) at hk
    exact ⟨k, by rw [← Category.assoc, hk]; simp⟩
  · have hw : S.evaluate g ≫ ((s P).map S.projection ≫ (s P).map (cokernel.π g)) = 0 := by
      rw [← Category.assoc, evaluate_comp_projection, Category.assoc, ← Functor.map_comp]
      simp
    refine ⟨hw, ⟨CokernelCofork.IsColimit.ofπ' _ hw ?_⟩⟩
    intro W l hl
    have h : (s P).map g ≫ (inv ((s P).map S.projection) ≫ l) = 0 := by
      rw [← Category.assoc, ← inclusion_comp_evaluate, Category.assoc, hl, comp_zero]
    have hc := (CokernelCofork.isColimitMapCoconeEquiv _ (s P)).1
      (isColimitOfPreserves (s P) (cokernelIsCokernel g))
    obtain ⟨k, hk⟩ := CokernelCofork.IsColimit.desc' hc _ h
    change (s P).map (cokernel.π g) ≫ k = inv ((s P).map S.projection) ≫ l at hk
    exact ⟨k, by rw [Category.assoc, hk]; simp⟩

noncomputable abbrev subobjectImage {M : A} (U : Subobject M) := Specs.D04Serre.subobjectImage P U

private theorem subobjectImage_mk {X M : A} (i : X ⟶ M) [Mono i] :
    subobjectImage P (Subobject.mk i) = Subobject.mk ((s P).map i) := by
  apply Subobject.mk_eq_mk_of_comm _ _ ((s P).mapIso (Subobject.underlyingIso i))
  rw [Functor.mapIso_hom, ← Functor.map_comp, Subobject.underlyingIso_hom_comp_eq_mk]

theorem lift_subobject {M : A} (U : Subobject ((s P).obj M)) :
    ∃ U' : Subobject M, subobjectImage P U' = U := by
  obtain ⟨N, ⟨e⟩⟩ := (essSurj P).mem_essImage (cokernel U.arrow)
  obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction (s P) P.isoModSerre
    (cokernel.π U.arrow ≫ e.inv)
  have h : (s P).map φ.f = cokernel.π U.arrow ≫ (e.inv ≫ (s P).map φ.s) := by
    rw [← MorphismProperty.LeftFraction.map_comp_map_s φ (s P) (Localization.inverts (s P) _),
      ← hφ, Category.assoc]
  have : IsIso ((s P).map φ.s) := Localization.inverts (s P) P.isoModSerre _ φ.hs
  have hU := isKernelCompMono
    (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel U.arrow))
    (e.inv ≫ (s P).map φ.s) h
  let hK := mappedKernel P φ.f
  refine ⟨Subobject.mk (kernel.ι φ.f), ?_⟩
  rw [subobjectImage_mk]
  apply Subobject.mk_eq_of_comm _ (IsLimit.conePointUniqueUpToIso hK hU)
  exact IsLimit.conePointUniqueUpToIso_hom_comp hK hU WalkingParallelPair.zero

theorem lift_nested_subobjects {M : A} (U V : Subobject ((s P).obj M)) (h : U ≤ V) :
    ∃ (U' V' : Subobject M), U' ≤ V' ∧ subobjectImage P U' = U ∧ subobjectImage P V' = V := by
  obtain ⟨V', hV⟩ := lift_subobject P V
  let i := (s P).map V'.arrow
  change Subobject.mk i = V at hV
  let u := Subobject.ofLEMk U i (h.trans hV.ge)
  obtain ⟨W', hW⟩ := lift_subobject P (Subobject.mk u)
  refine ⟨Subobject.mk (W'.arrow ≫ V'.arrow), V', Subobject.mk_le_of_comm W'.arrow rfl, ?_, hV⟩
  rw [subobjectImage_mk]
  change Subobject.mk ((s P).map W'.arrow) = Subobject.mk u at hW
  apply Subobject.mk_eq_of_comm _
    (Subobject.isoOfMkEqMk ((s P).map W'.arrow) u hW)
  have hu : u ≫ i = U.arrow := Subobject.ofLEMk_comp _
  rw [Functor.map_comp, ← hu, ← Category.assoc, Subobject.isoOfMkEqMk_hom,
    Subobject.ofMkLEMk_comp]

end KTheoryFoundations.SerreQuotient
