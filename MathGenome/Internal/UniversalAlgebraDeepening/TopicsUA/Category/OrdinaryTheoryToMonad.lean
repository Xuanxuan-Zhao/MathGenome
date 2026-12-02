import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryTheoryToMonad
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.OrdinaryTheoryDefinitions
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.OrdinaryArityNerveImage
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.OrdinaryPresheafMonad
import Mathlib.CategoryTheory.Limits.EssentiallySmall

open CategoryTheory CategoryTheory.Limits Opposite

namespace TopicsUA.OrdinaryTheoryToMonad

open OrdinaryPresheaf
open Specs.TopicsUA.OrdinaryTheoryToMonad (Theory diagram S triangleMap Compatible underlying)
open AritySkeleton (inclusion nerveHomEquiv)

universe w v u
noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (E : Type u) [Category.{v} E]
  (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable E κ]

local notation "N" => AritySkeleton.nerve E κ

variable {E κ} (T : Theory E κ)

private theorem representable_preserves (b : AritySkeleton E κ) :
    Specs.TopicsUA.OrdinaryTheory.isModel κ T.j (yoneda.obj (T.j.obj b)) := by
  intro J _ hJ
  have := T.preserves Jᵒᵖ (by simpa using hJ)
  have := preservesLimitsOfShape_op J T.j
  change PreservesLimitsOfShape J (T.j.op ⋙ yoneda.obj (T.j.obj b))
  infer_instance

theorem representablesPreserve :
    Specs.TopicsUA.OrdinaryTheoryToMonad.representablesPreserve.{w, v, u} := by
  intro E _ κ _ _ T b
  exact representable_preserves T b

private abbrev label {X : E} (b : CostructuredArrow (inclusion E κ) X) :=
  (nerveHomEquiv E κ X (op b.left)).symm b.hom

private theorem label_map {X : E} {b c : CostructuredArrow (inclusion E κ) X} (f : b ⟶ c) :
    ((N).obj X).map f.left.op (label c) = label b := by
  apply (nerveHomEquiv E κ X (op b.left)).injective
  rw [AritySkeleton.nerveHomEquiv_obj_map]
  change (inclusion E κ).map f.left ≫ (nerveHomEquiv E κ X (op c.left)) (label c) =
    (nerveHomEquiv E κ X (op b.left)) (label b)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact CostructuredArrow.w f

/-- The injections into the coend send an arrow to its class with the given label. -/
def coendCocone (X : E) : Cocone (diagram T X) where
  pt := (S T).obj ((N).obj X)
  ι :=
    { app b :=
        { app a := ↾fun h => ofPair T.j (W := (N).obj X) (label b) h
          naturality := by
            intro a a' f
            ext h
            rfl }
      naturality := by
        intro b c f
        ext a h
        change ofPair T.j (W := (N).obj X) (label c) (h ≫ T.j.map f.left) =
          ofPair T.j (W := (N).obj X) (label b) h
        rw [← label_map f]
        exact (ofPair_balance T.j f.left (label c) h).symm }

private def coendDesc (X : E) (c : Cocone (diagram T X)) :
    (coendCocone T X).pt ⟶ c.pt where
  app a := ↾(desc T.j (W := (N).obj X) (x := T.j.obj a.unop)
    (fun b z h => (c.ι.app (CostructuredArrow.mk
      (nerveHomEquiv E κ X (op b) z))).app a h)
    (by
      intro b b' f z h
      let p : CostructuredArrow (inclusion E κ) X :=
        CostructuredArrow.mk (nerveHomEquiv E κ X (op b) (((N).obj X).map f.op z))
      let q : CostructuredArrow (inclusion E κ) X :=
        CostructuredArrow.mk (nerveHomEquiv E κ X (op b') z)
      let g : p ⟶ q := CostructuredArrow.homMk f (by
        exact (AritySkeleton.nerveHomEquiv_obj_map E κ X f.op z).symm)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (c.w g) a) h |>.symm))
  naturality := by
    intro a a' f
    apply ConcreteCategory.hom_ext
    intro q
    induction q using value_induction with
    | h b z h =>
      exact ConcreteCategory.congr_hom
        ((c.ι.app (CostructuredArrow.mk (nerveHomEquiv E κ X (op b) z))).naturality f) h

/-- The balanced quotient is the colimit over arities mapping into X. -/
def coendIsColimit (X : E) : IsColimit (coendCocone T X) where
  desc := coendDesc T X
  fac c b := by
    obtain ⟨b, f, rfl⟩ := b.mk_surjective
    ext a h
    change (c.ι.app (CostructuredArrow.mk (nerveHomEquiv E κ X (op b)
      ((nerveHomEquiv E κ X (op b)).symm f)))).app a h = (c.ι.app (CostructuredArrow.mk f)).app a h
    rw [Equiv.apply_symm_apply]
  uniq c m hm := by
    apply NatTrans.ext
    funext a
    apply ConcreteCategory.hom_ext
    intro q
    induction q using value_induction with
    | h b z h =>
      let p : CostructuredArrow (inclusion E κ) X :=
        CostructuredArrow.mk (nerveHomEquiv E κ X (op b) z)
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app (hm p) a) h
      change m.app a (ofPair T.j (W := (N).obj X) (label p) h) = _ at e
      have hz : label p = z := (nerveHomEquiv E κ X (op b)).symm_apply_apply z
      rw [hz] at e
      exact e

theorem presheafColimit : Specs.TopicsUA.OrdinaryTheoryToMonad.presheafColimit.{w, v, u} := by
  intro E _ κ _ _ T X
  refine ⟨coendCocone T X, Iso.refl _, ⟨coendIsColimit T X⟩, ?_⟩
  intro b a h
  rfl

private theorem presheaf_mem_image (X : E) : (N).essImage ((S T).obj ((N).obj X)) := by
  let D := diagram T X
  have hD (b : CostructuredArrow (inclusion E κ) X) : (N).essImage (D.obj b) :=
    (AritySkeleton.nerveEssImageIff E κ _).2 (representable_preserves T b.left)
  let D' := Functor.essImage.liftFunctor D N hD
  let e := Functor.essImage.liftFunctorCompIso D N hD
  let : LocallySmall.{w} E := (inferInstance : HasCardinalFilteredGenerator E κ).toLocallySmall
  have : EssentiallySmall.{w} (CostructuredArrow (inclusion E κ) X) := inferInstance
  have : HasColimitsOfShape (CostructuredArrow (inclusion E κ) X) E :=
    hasColimitsOfShape_of_essentiallySmall _ _
  exact ⟨colimit D', ⟨preservesColimitIso N D' ≪≫ HasColimit.isoOfNatIso e ≪≫
    (colimit.isColimit D).coconePointUniqueUpToIso (coendIsColimit T X)⟩⟩

theorem preservesNerveImage :
    Specs.TopicsUA.OrdinaryTheoryToMonad.preservesNerveImage.{w, v, u} := by
  intro E _ κ _ _ T X
  exact presheaf_mem_image T X

/-- The presheaf monad preserves the replete essential image of the nerve. -/
theorem presheafMonad_maps_nerve_image {W : (AritySkeleton E κ)ᵒᵖ ⥤ Type w}
    (h : (N).essImage W) : (N).essImage ((S T).obj W) := by
  obtain ⟨X, ⟨e⟩⟩ := h
  exact Functor.essImage.ofIso ((S T).toFunctor.mapIso e) (presheaf_mem_image T X)

section RestrictMonad

variable {C D : Type*} [Category* C] [Category* D]
variable (F : C ⥤ D) [F.Full] [F.Faithful] (M : Monad D)
variable {Q : C ⥤ C} (e : Q ⋙ F ≅ F ⋙ M.toFunctor)

omit [F.Full] [F.Faithful] in
@[reassoc]
private theorem comparison_naturality {X Y : C} (f : X ⟶ Y) :
    F.map (Q.map f) ≫ e.hom.app Y = e.hom.app X ≫ M.map (F.map f) :=
  e.hom.naturality f

omit [F.Full] [F.Faithful] in
@[reassoc]
private theorem comparison_inv_naturality {X Y : C} (f : X ⟶ Y) :
    M.map (F.map f) ≫ e.inv.app Y = e.inv.app X ≫ F.map (Q.map f) :=
  e.inv.naturality f

private def liftedUnit : 𝟭 C ⟶ Q where
  app X := F.preimage (M.η.app (F.obj X) ≫ e.inv.app X)
  naturality X Y f := F.map_injective <| by
    simp only [Functor.id_map, Functor.map_comp, Functor.map_preimage, Category.assoc]
    change F.map f ≫ M.η.app (F.obj Y) ≫ e.inv.app Y =
      M.η.app (F.obj X) ≫ e.inv.app X ≫ F.map (Q.map f)
    rw [M.unit_naturality_assoc, comparison_inv_naturality]

@[reassoc]
private theorem map_liftedUnit (X : C) :
    F.map ((liftedUnit F M e).app X) ≫ e.hom.app X = M.η.app (F.obj X) := by
  simp [liftedUnit]

private def liftedMul : Q ⋙ Q ⟶ Q where
  app X := F.preimage (e.hom.app (Q.obj X) ≫ M.map (e.hom.app X) ≫
      M.μ.app (F.obj X) ≫ e.inv.app X)
  naturality X Y f := F.map_injective <| (cancel_mono (e.hom.app Y)).1 <| by
    simp only [Functor.comp_map, Functor.map_comp, Functor.map_preimage, Category.assoc]
    rw [comparison_naturality_assoc, ← Functor.map_comp_assoc, comparison_naturality,
      Functor.map_comp, Category.assoc]
    simp only [Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id, M.mu_naturality]

@[reassoc]
private theorem map_liftedMul (X : C) :
    F.map ((liftedMul F M e).app X) ≫ e.hom.app X =
      e.hom.app (Q.obj X) ≫ M.map (e.hom.app X) ≫ M.μ.app (F.obj X) := by
  simp [liftedMul]

private def liftMonad : Monad C where
  toFunctor := Q
  η := liftedUnit F M e
  μ := liftedMul F M e
  assoc X := F.map_injective <| (cancel_mono (e.hom.app X)).1 <| by
    simp only [Functor.map_comp, Category.assoc, map_liftedMul]
    rw [comparison_naturality_assoc, ← Functor.map_comp_assoc, map_liftedMul,
      map_liftedMul_assoc]
    simp only [Functor.map_comp, Category.assoc, ← M.mu_naturality_assoc, M.assoc]
    rfl
  left_unit X := F.map_injective <| (cancel_mono (e.hom.app X)).1 <| by
    simp only [Functor.id_obj, Functor.map_comp, Category.assoc,
      map_liftedMul, map_liftedUnit_assoc]
    rw [← M.unit_naturality_assoc]
    change e.hom.app X ≫ M.η.app (M.obj (F.obj X)) ≫ M.μ.app (F.obj X) =
      F.map (𝟙 (Q.obj X)) ≫ e.hom.app X
    rw [M.left_unit]
    erw [Category.comp_id, F.map_id, Category.id_comp]
  right_unit X := F.map_injective <| (cancel_mono (e.hom.app X)).1 <| by
    simp only [Functor.id_obj, Functor.map_comp, Category.assoc, map_liftedMul]
    rw [comparison_naturality_assoc, ← Functor.map_comp_assoc, map_liftedUnit,
      M.right_unit]
    change e.hom.app X ≫ 𝟙 (M.obj (F.obj X)) = F.map (𝟙 (Q.obj X)) ≫ e.hom.app X
    erw [Category.comp_id, F.map_id, Category.id_comp]


variable {L : Monad D} {R : C ⥤ C} (d : R ⋙ F ≅ F ⋙ L.toFunctor) (p : M ⟶ L)

private def liftedNatTrans : Q ⟶ R where
  app X := F.preimage (e.hom.app X ≫ p.app (F.obj X) ≫ d.inv.app X)
  naturality X Y f := F.map_injective <| (cancel_mono (d.hom.app Y)).1 <| by
    simp only [Functor.map_comp, Functor.map_preimage, Category.assoc,
      comparison_naturality_assoc]
    erw [comparison_naturality F L d f]
    simp only [Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc]
    erw [Category.comp_id, p.toNatTrans.naturality]

@[reassoc]
private theorem map_liftedNatTrans (X : C) :
    F.map ((liftedNatTrans F M e d p).app X) ≫ d.hom.app X =
      e.hom.app X ≫ p.app (F.obj X) := by
  simp [liftedNatTrans]

private def liftMonadHom : liftMonad F M e ⟶ liftMonad F L d where
  toNatTrans := liftedNatTrans F M e d p
  app_η X := F.map_injective <| (cancel_mono (d.hom.app X)).1 <| by
    change F.map ((liftedUnit F M e).app X ≫ (liftedNatTrans F M e d p).app X) ≫
      d.hom.app X = F.map ((liftedUnit F L d).app X) ≫ d.hom.app X
    rw [Functor.map_comp, Category.assoc, map_liftedNatTrans, map_liftedUnit]
    erw [map_liftedUnit_assoc F M e X, p.app_η]
  app_μ X := F.map_injective <| (cancel_mono (d.hom.app X)).1 <| by
    change F.map ((liftedMul F M e).app X ≫ (liftedNatTrans F M e d p).app X) ≫ d.hom.app X =
      F.map ((Q.map ((liftedNatTrans F M e d p).app X) ≫
        (liftedNatTrans F M e d p).app (R.obj X)) ≫ (liftedMul F L d).app X) ≫ d.hom.app X
    simp only [Functor.map_comp, Category.assoc, map_liftedNatTrans, map_liftedMul,
      map_liftedMul_assoc]
    rw [map_liftedNatTrans_assoc, comparison_naturality_assoc,
      ← p.toNatTrans.naturality_assoc, ← Functor.map_comp_assoc, map_liftedNatTrans]
    simp only [Functor.map_comp, Category.assoc, p.app_μ]
    rfl

private theorem liftMonadHom_id :
    liftMonadHom F M e e (𝟙 M) = 𝟙 (liftMonad F M e) := by
  apply MonadHom.ext'
  funext X
  apply F.map_injective
  apply (cancel_mono (e.hom.app X)).1
  change F.map ((liftedNatTrans F M e e (𝟙 M)).app X) ≫ e.hom.app X =
    F.map (𝟙 (Q.obj X)) ≫ e.hom.app X
  rw [map_liftedNatTrans]
  change e.hom.app X ≫ 𝟙 _ = F.map (𝟙 (Q.obj X)) ≫ e.hom.app X
  erw [Category.comp_id, F.map_id, Category.id_comp]

private theorem liftMonadHom_comp {O : Monad D} {V : C ⥤ C}
    (c : V ⋙ F ≅ F ⋙ O.toFunctor) (q : L ⟶ O) :
    liftMonadHom F M e c (p ≫ q) = liftMonadHom F M e d p ≫ liftMonadHom F L d c q := by
  apply MonadHom.ext'
  funext X
  apply F.map_injective
  apply (cancel_mono (c.hom.app X)).1
  change F.map ((liftedNatTrans F M e c (p ≫ q)).app X) ≫ c.hom.app X =
    F.map (((liftedNatTrans F M e d p).app X) ≫ ((liftedNatTrans F L d c q).app X)) ≫ c.hom.app X
  rw [Functor.map_comp, Category.assoc, map_liftedNatTrans, map_liftedNatTrans]
  erw [map_liftedNatTrans_assoc F M e d p X]
  rfl

end RestrictMonad

/-- The presheaf monad lifted to the ambient category through the nerve. -/
def ambientFunctor : E ⥤ E :=
  Functor.essImage.liftFunctor (N ⋙ (S T).toFunctor) N (presheaf_mem_image T)

/-- The comparison with the presheaf endofunctor. -/
def nerveComparison : ambientFunctor T ⋙ N ≅ N ⋙ (S T).toFunctor :=
  Functor.essImage.liftFunctorCompIso (N ⋙ (S T).toFunctor) N (presheaf_mem_image T)

/-- The monad on the ambient category induced by the theory. -/
def theoryMonad : Monad E := liftMonad N (S T) (nerveComparison T)

theorem nerveComparison_compatible :
    Compatible T (theoryMonad T) (nerveComparison T) :=
  ⟨map_liftedUnit N (S T) (nerveComparison T), map_liftedMul N (S T) (nerveComparison T)⟩

private instance presheaf_preserves_colimits : PreservesColimitsOfSize.{w, w} (S T).toFunctor := by
  have := (adjunction T.j).leftAdjoint_preservesColimits
  change PreservesColimitsOfSize.{w, w} (extension T.j ⋙ restriction T.j)
  infer_instance

theorem theoryMonad_accessible : (theoryMonad T).toFunctor.IsCardinalAccessible κ where
  preservesColimitOfShape J _ hJ := by
    have : PreservesColimitsOfShape J (N ⋙ (S T).toFunctor) := inferInstance
    have : PreservesColimitsOfShape J (ambientFunctor T ⋙ N) :=
      preservesColimitsOfShape_of_natIso (nerveComparison T).symm
    exact preservesColimitsOfShape_of_reflects_of_preserves (ambientFunctor T) N


section StrictTriangles

variable {A B C D : Type w} [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
  {j : A ⥤ B} {k : A ⥤ C} {l : A ⥤ D}

private abbrev SM (j : A ⥤ B) := presheafMonad.{w, w, w, w, w} j

private def presheafTriangle (H : B ⥤ C) (h : j ⋙ H = k) : SM j ⟶ SM k :=
  triangleMonadHom.{w, w, w, w, w, w} j H ≫ eqToHom (congrArg SM h)

private theorem presheafTriangle_toNatTrans (H : B ⥤ C) (h : j ⋙ H = k) :
    (presheafTriangle H h).toNatTrans =
      triangleNatTrans j H ≫ eqToHom (congrArg (fun j' => (SM j').toFunctor) h) := by
  subst k
  simp [presheafTriangle, triangleMonadHom]

private theorem presheafTriangle_id (j : A ⥤ B) :
    presheafTriangle (𝟭 B) (Functor.comp_id j) = 𝟙 (SM j) := by
  apply MonadHom.ext
  rw [presheafTriangle_toNatTrans]
  simp only [eqToHom_refl, Category.comp_id]
  funext W
  apply NatTrans.ext
  funext a
  apply ConcreteCategory.hom_ext
  intro q
  induction q using value_induction with
  | h b z h => rfl

private theorem presheafTriangle_comp (H : B ⥤ C) (K : C ⥤ D)
    (h : j ⋙ H = k) (h' : k ⋙ K = l) :
    presheafTriangle (H ⋙ K) ((Functor.assoc ..).symm.trans
      ((congrArg (· ⋙ K) h).trans h')) = presheafTriangle H h ≫ presheafTriangle K h' := by
  subst k
  subst l
  apply MonadHom.ext
  rw [MonadHom.comp_toNatTrans, presheafTriangle_toNatTrans, presheafTriangle_toNatTrans,
    presheafTriangle_toNatTrans]
  simp only [eqToHom_refl, Category.comp_id]
  funext W
  apply NatTrans.ext
  funext a
  apply ConcreteCategory.hom_ext
  intro q
  induction q using value_induction with
  | h b z h => rfl

end StrictTriangles

variable {U V : Theory E κ}

/-- The monad map associated to a triangle of theories. -/
def theoryMonadMap (f : T ⟶ U) : theoryMonad T ⟶ theoryMonad U :=
  liftMonadHom N (S T) (nerveComparison T) (nerveComparison U)
    (presheafTriangle f.functor f.comm)

@[reassoc]
private theorem theoryMonadMap_presheaf (f : T ⟶ U) (X : E) :
    (N).map ((theoryMonadMap T f).app X) ≫ (nerveComparison U).hom.app X =
      (nerveComparison T).hom.app X ≫ (presheafTriangle f.functor f.comm).app ((N).obj X) :=
  map_liftedNatTrans N (S T) (nerveComparison T) (nerveComparison U) _ X

@[reassoc]
theorem theoryMonadMap_comparison (f : T ⟶ U) (X : E) :
    (N).map ((theoryMonadMap T f).app X) ≫ (nerveComparison U).hom.app X =
      (nerveComparison T).hom.app X ≫ (triangleMap T f).app ((N).obj X) := by
  have h : (presheafTriangle f.functor f.comm).toNatTrans = triangleMap T f :=
    presheafTriangle_toNatTrans f.functor f.comm
  rw [← h]
  exact map_liftedNatTrans N (S T) (nerveComparison T) (nerveComparison U) _ X

set_option maxHeartbeats 500000 in
variable (E κ) in
/-- The functor taking a theory on the arities to its accessible monad. -/
def theoryToMonad : Theory E κ ⥤ AccessibleMonads E κ where
  obj T := ⟨theoryMonad T, theoryMonad_accessible T⟩
  map f := ⟨theoryMonadMap _ f⟩
  map_id T := by
    apply InducedCategory.hom_ext
    exact (congrArg (liftMonadHom N (S T) (nerveComparison T) (nerveComparison T))
      (presheafTriangle_id T.j)).trans (liftMonadHom_id N (S T) (nerveComparison T))
  map_comp {T U V} f g := by
    apply InducedCategory.hom_ext
    exact (congrArg (liftMonadHom N (S T) (nerveComparison T) (nerveComparison V))
      (presheafTriangle_comp f.functor g.functor f.comm g.comm)).trans
      (liftMonadHom_comp N (S T) (nerveComparison T) (nerveComparison U)
        (presheafTriangle f.functor f.comm) (nerveComparison V)
        (presheafTriangle g.functor g.comm))

section AlgebraTransport

variable {D : Type*} [Category* D] {M : Monad D}

/-- Transport an algebra along an isomorphism of its underlying object. -/
private def transportAlgebra (A : M.Algebra) {Y : D} (i : A.A ≅ Y) : M.Algebra where
  A := Y
  a := M.map i.inv ≫ A.a ≫ i.hom
  unit := by
    have h : i.inv ≫ M.η.app A.A = M.η.app Y ≫ M.map i.inv :=
      M.η.naturality i.inv
    rw [← (reassoc_of% h), A.unit_assoc, i.inv_hom_id]
  assoc := by
    rw [← M.mu_naturality_assoc, A.assoc_assoc]
    simp only [Functor.map_comp, Category.assoc]
    rw [← Functor.map_comp_assoc M.toFunctor i.hom i.inv, i.hom_inv_id,
      M.toFunctor.map_id, Category.id_comp]

private theorem transportAlgebra_hom {A B : M.Algebra} {Y Z : D} (i : A.A ≅ Y)
    (j : B.A ≅ Z) (g : A ⟶ B) (f : Y ⟶ Z) (h : i.hom ≫ f = g.f ≫ j.hom) :
    M.map f ≫ (transportAlgebra B j).a = (transportAlgebra A i).a ≫ f := by
  have hh : f ≫ j.inv = i.inv ≫ g.f := by
    apply (cancel_mono j.hom).1
    rw [Category.assoc, j.inv_hom_id, Category.comp_id, Category.assoc, ← h, i.inv_hom_id_assoc]
  change M.map f ≫ M.map j.inv ≫ B.a ≫ j.hom = (M.map i.inv ≫ A.a ≫ i.hom) ≫ f
  rw [← Functor.map_comp_assoc, hh, Functor.map_comp, Category.assoc, g.h_assoc]
  simp only [Category.assoc, h]

end AlgebraTransport

section RestrictAlgebra

variable {C D : Type*} [Category* C] [Category* D]
variable (F : C ⥤ D) [F.Full] [F.Faithful] (M : Monad D)
variable {Q : C ⥤ C} (e : Q ⋙ F ≅ F ⋙ M.toFunctor)
variable {X Y : C} {b : Q.obj X ⟶ X} {b' : Q.obj Y ⟶ Y}
variable {z : M.obj (F.obj X) ⟶ F.obj X} {z' : M.obj (F.obj Y) ⟶ F.obj Y}

private theorem lift_unit_iff (h : F.map b = e.hom.app X ≫ z) :
    (liftedUnit F M e).app X ≫ b = 𝟙 X ↔ M.η.app (F.obj X) ≫ z = 𝟙 (F.obj X) := by
  rw [← (F.map_injective.eq_iff), Functor.map_comp, h]
  erw [map_liftedUnit_assoc F M e X, F.map_id X]

private theorem lift_assoc_iff (h : F.map b = e.hom.app X ≫ z) :
    (liftedMul F M e).app X ≫ b = Q.map b ≫ b ↔ M.μ.app (F.obj X) ≫ z = M.map z ≫ z := by
  rw [← (F.map_injective.eq_iff), Functor.map_comp, Functor.map_comp]
  conv_lhs => rw [h, map_liftedMul_assoc F M e X]
  rw [comparison_naturality_assoc F M e b, h, Functor.map_comp, Category.assoc]
  constructor
  · intro h'
    exact (cancel_epi (M.map (e.hom.app X))).1
      ((cancel_epi (e.hom.app (Q.obj X))).1 h')
  · intro h'
    rw [h']

omit [F.Full] in
private theorem lift_hom_iff (h : F.map b = e.hom.app X ≫ z)
    (h' : F.map b' = e.hom.app Y ≫ z') (f : X ⟶ Y) :
    Q.map f ≫ b' = b ≫ f ↔ M.map (F.map f) ≫ z' = z ≫ F.map f := by
  rw [← (F.map_injective.eq_iff), Functor.map_comp, Functor.map_comp, h, h',
    comparison_naturality_assoc F M e f, Category.assoc]
  exact ⟨(cancel_epi (e.hom.app X)).1, fun w => by rw [w]⟩

private def lowerAlgebra (X : C) (z : M.obj (F.obj X) ⟶ F.obj X)
    (hu : M.η.app (F.obj X) ≫ z = 𝟙 _)
    (hm : M.μ.app (F.obj X) ≫ z = M.map z ≫ z) : (liftMonad F M e).Algebra :=
  let b := F.preimage (e.hom.app X ≫ z)
  have hb : F.map b = e.hom.app X ≫ z := F.map_preimage _
  { A := X
    a := b
    unit := (lift_unit_iff F M e hb).2 hu
    assoc := (lift_assoc_iff F M e hb).2 hm }

private def raiseAlgebra (A : (liftMonad F M e).Algebra) : M.Algebra := by
  let z := e.inv.app A.A ≫ F.map A.a
  have hz : F.map A.a = e.hom.app A.A ≫ z := by simp [z]
  exact
    { A := F.obj A.A
      a := z
      unit := (lift_unit_iff F M e hz).1 A.unit
      assoc := (lift_assoc_iff F M e hz).1 A.assoc }

end RestrictAlgebra

private def transportAlgebraIso {D : Type*} [Category* D] {M : Monad D}
    (A : M.Algebra) {Y : D} (i : A.A ≅ Y) : A ≅ transportAlgebra A i :=
  Monad.Algebra.isoMk i (by
    change M.map i.hom ≫ M.map i.inv ≫ A.a ≫ i.hom = A.a ≫ i.hom
    rw [← Functor.map_comp_assoc, i.hom_inv_id, M.toFunctor.map_id, Category.id_comp])

private abbrev concreteIso (M : OrdinaryTheory.ConcreteModels T N) :
    ((OrdinaryTheory.restriction T.j).obj M.obj.left) ≅ (N).obj M.obj.right :=
  letI : IsIso M.obj.hom := M.property
  asIso M.obj.hom

private abbrev presheafComparison : (T.targetᵒᵖ ⥤ Type w) ⥤ (S T).Algebra :=
  comparison.{w, w, w, w, w} T.j

private instance presheafComparison_isEquivalence : (presheafComparison T).IsEquivalence :=
  comparison_isEquivalence T.j T.bijective.surjective

private abbrev transportedModel (M : OrdinaryTheory.ConcreteModels T N) : (S T).Algebra :=
  transportAlgebra ((presheafComparison T).obj M.obj.left) (concreteIso T M)

private def concreteAlgebra (M : OrdinaryTheory.ConcreteModels T N) : (theoryMonad T).Algebra :=
  lowerAlgebra N (S T) (nerveComparison T) M.obj.right (transportedModel T M).a
    (transportedModel T M).unit (transportedModel T M).assoc

@[reassoc]
private theorem concreteAlgebra_map (M : OrdinaryTheory.ConcreteModels T N) :
    (N).map (concreteAlgebra T M).a =
      (nerveComparison T).hom.app M.obj.right ≫ (transportedModel T M).a :=
  (N).map_preimage _

set_option maxHeartbeats 500000 in
/-- Compare a concrete model directly to its algebra on the same carrier. -/
def concreteToAlgebra : OrdinaryTheory.ConcreteModels T N ⥤ (theoryMonad T).Algebra where
  obj M := concreteAlgebra T M
  map {M P} f :=
    { f := f.hom.right
      h := by
        apply (lift_hom_iff N (S T) (nerveComparison T)
          (concreteAlgebra_map T M) (concreteAlgebra_map T P) f.hom.right).2
        exact transportAlgebra_hom (M := S T)
          (A := (presheafComparison T).obj M.obj.left)
          (B := (presheafComparison T).obj P.obj.left)
          (concreteIso T M) (concreteIso T P)
          ((presheafComparison T).map f.hom.left) ((N).map f.hom.right) f.hom.w.symm }
  map_id _ := Monad.Algebra.Hom.ext rfl
  map_comp _ _ := Monad.Algebra.Hom.ext rfl

theorem concreteToAlgebra_over : concreteToAlgebra T ⋙ (theoryMonad T).forget = underlying T := rfl

private def concreteToAlgebra_preimage {M P : OrdinaryTheory.ConcreteModels T N}
    (f : (concreteToAlgebra T).obj M ⟶ (concreteToAlgebra T).obj P) : M ⟶ P := by
  let g : transportedModel T M ⟶ transportedModel T P :=
    { f := (N).map f.f
      h := (lift_hom_iff N (S T) (nerveComparison T)
        (concreteAlgebra_map T M) (concreteAlgebra_map T P) f.f).1 f.h }
  let eM := transportAlgebraIso ((presheafComparison T).obj M.obj.left) (concreteIso T M)
  let eP := transportAlgebraIso ((presheafComparison T).obj P.obj.left) (concreteIso T P)
  let q := (presheafComparison T).preimage (eM.hom ≫ g ≫ eP.inv)
  refine ⟨⟨q, f.f, ?_⟩⟩
  have he := congrArg Monad.Algebra.Hom.f ((presheafComparison T).map_preimage
    (eM.hom ≫ g ≫ eP.inv))
  change (OrdinaryTheory.restriction T.j).map q =
    M.obj.hom ≫ (N).map f.f ≫ (concreteIso T P).inv at he
  change (OrdinaryTheory.restriction T.j).map q ≫ P.obj.hom = M.obj.hom ≫ (N).map f.f
  rw [he, Category.assoc, Category.assoc]
  exact congrArg (fun z => M.obj.hom ≫ (N).map f.f ≫ z) (concreteIso T P).inv_hom_id |>.trans
    (by erw [Category.comp_id])

private theorem concreteToAlgebra_essSurj (A : (theoryMonad T).Algebra) :
    (concreteToAlgebra T).essImage A := by
  let B := raiseAlgebra N (S T) (nerveComparison T) A
  obtain ⟨W, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (presheafComparison T) B
  let β : (OrdinaryTheory.restriction T.j).obj W ≅ (N).obj A.A := (S T).forget.mapIso i
  let M : OrdinaryTheory.ConcreteModels T N := ⟨⟨W, A.A, β.hom⟩, β.isIso_hom⟩
  refine ⟨M, ⟨Monad.Algebra.isoMk (Iso.refl _) ?_⟩⟩
  change (theoryMonad T).map (𝟙 A.A) ≫ A.a = (concreteAlgebra T M).a ≫ 𝟙 A.A
  erw [(theoryMonad T).toFunctor.map_id, Category.id_comp, Category.comp_id]
  apply (N).map_injective
  rw [concreteAlgebra_map]
  have hi : (S T).map β.hom ≫ B.a = ((presheafComparison T).obj W).a ≫ β.hom := i.hom.h
  have hb : (transportedModel T M).a = B.a := by
    have hβ : concreteIso T M = β := Iso.ext rfl
    change (S T).map (concreteIso T M).inv ≫
      ((presheafComparison T).obj W).a ≫ (concreteIso T M).hom = B.a
    rw [hβ]
    rw [← hi, ← Functor.map_comp_assoc, β.inv_hom_id, (S T).toFunctor.map_id, Category.id_comp]
  rw [hb]
  change (N).map A.a = (nerveComparison T).hom.app A.A ≫
    (nerveComparison T).inv.app A.A ≫ (N).map A.a
  exact (Iso.hom_inv_id_app_assoc (nerveComparison T) A.A ((N).map A.a)).symm

theorem concreteToAlgebra_isEquivalence : (concreteToAlgebra T).IsEquivalence where
  faithful.map_injective := by
    intro M P f g h
    have hr : f.hom.right = g.hom.right := congrArg Monad.Algebra.Hom.f h
    apply InducedCategory.hom_ext
    apply CommaMorphism.ext _ hr
    apply (presheafComparison T).map_injective
    apply Monad.Algebra.Hom.ext
    change (OrdinaryTheory.restriction T.j).map f.hom.left =
      (OrdinaryTheory.restriction T.j).map g.hom.left
    let : IsIso P.obj.hom := P.property
    apply (cancel_mono P.obj.hom).1
    rw [f.hom.w, g.hom.w, hr]
  full.map_surjective := fun f => ⟨concreteToAlgebra_preimage T f, Monad.Algebra.Hom.ext rfl⟩
  essSurj.mem_essImage := concreteToAlgebra_essSurj T

/-- The restriction test determines precisely the concrete models up to choice of carrier. -/
def modelEquivalence : OrdinaryTheory.Models T ≌ OrdinaryTheory.ConcreteModels T N := by
  let X := OrdinaryTheory.concreteToModels (T := T) («N» := N)
    (AritySkeleton.nervePreservesSmallLimits E κ)
  have : X.IsEquivalence :=
    OrdinaryTheory.concreteToModels_isEquivalence (T := T)
      (AritySkeleton.nervePreservesSmallLimits E κ) (fun W hW => by
        obtain ⟨Y, ⟨e⟩⟩ := (AritySkeleton.nerveEssImageIff E κ W).2 hW
        exact ⟨Y, ⟨e.symm⟩⟩)
  exact X.asEquivalence.symm

section RestrictModel

open Specs.TopicsUA.OrdinaryTheory
  (ConcreteModelCategory isConcreteModel pullIsoComma_carrier restriction_triangle)

variable {A B C : Type w} [SmallCategory A] [SmallCategory B] [SmallCategory C]
  {X : Type*} [Category* X] {W : X ⥤ Aᵒᵖ ⥤ Type w}
  {j : A ⥤ B} {k : A ⥤ C}

private abbrev plainCarrier (j : A ⥤ B) : ConcreteModelCategory j W ⥤ X :=
  (isConcreteModel j W).ι ⋙ Comma.snd _ W

private theorem plainCarrier_pull (H : B ⥤ C) (h : j ⋙ H = k) :
    OrdinaryTheory.pullConcreteModels («N» := W) H h ⋙ plainCarrier j = plainCarrier k :=
  pullIsoComma_carrier (OrdinaryTheory.restriction H) (restriction_triangle H h)

private def pullCarrierIso (H : B ⥤ C) (h : j ⋙ H = k) :
    plainCarrier k ≅ OrdinaryTheory.pullConcreteModels («N» := W) H h ⋙ plainCarrier j :=
  eqToIso (plainCarrier_pull H h).symm

private def presheafAction (j : A ⥤ B) (P : ConcreteModelCategory j W) :
    (SM j).obj (W.obj P.obj.right) ⟶ W.obj P.obj.right :=
  letI : IsIso P.obj.hom := P.property
  (SM j).map (inv P.obj.hom) ≫ ((comparison.{w, w, w, w, w} j).obj P.obj.left).a ≫ P.obj.hom

set_option maxHeartbeats 400000 in
private theorem presheafAction_pull (H : B ⥤ C) (h : j ⋙ H = k)
    (P : ConcreteModelCategory k W) :
    let c := (pullCarrierIso (W := W) H h).hom.app P
    (SM j).map (W.map c) ≫
        presheafAction j ((OrdinaryTheory.pullConcreteModels H h).obj P) =
      (presheafTriangle H h).app (W.obj P.obj.right) ≫ presheafAction k P ≫ W.map c := by
  subst k
  have hIso : (pullCarrierIso (W := W) H rfl).hom.app P = 𝟙 P.obj.right := rfl
  rw [hIso]
  let : IsIso P.obj.hom := P.property
  change (SM j).map (W.map (𝟙 P.obj.right)) ≫
      (SM j).map (inv P.obj.hom) ≫
      ((comparison.{w, w, w, w, w} j).obj ((OrdinaryTheory.restriction H).obj P.obj.left)).a ≫
        P.obj.hom =
    (presheafTriangle H rfl).app (W.obj P.obj.right) ≫
      ((SM (j ⋙ H)).map (inv P.obj.hom) ≫
        ((comparison.{w, w, w, w, w} (j ⋙ H)).obj P.obj.left).a ≫ P.obj.hom) ≫
      W.map (𝟙 P.obj.right)
  rw [W.map_id, (SM j).toFunctor.map_id, Category.id_comp, Category.comp_id]
  rw [← (presheafTriangle H rfl).toNatTrans.naturality_assoc (inv P.obj.hom)]
  have hAct :
      (presheafTriangle H rfl).app ((OrdinaryTheory.restriction (j ⋙ H)).obj P.obj.left) ≫
        ((comparison.{w, w, w, w, w} (j ⋙ H)).obj P.obj.left).a =
      ((comparison.{w, w, w, w, w} j).obj ((OrdinaryTheory.restriction H).obj P.obj.left)).a := by
    apply NatTrans.ext
    funext a
    apply ConcreteCategory.hom_ext
    intro q
    induction q using value_induction with
    | h b z h => rfl
  erw [Category.assoc, ← (reassoc_of% hAct)]
  simp only [presheafTriangle, eqToHom_refl, Category.comp_id]
  rfl

end RestrictModel

set_option maxHeartbeats 800000 in
/-- The algebra comparison commutes with restriction of models along theory maps. -/
def concreteToAlgebra_pull (f : T ⟶ U) :
    concreteToAlgebra U ⋙ Monad.algebraFunctorOfMonadHom (theoryMonadMap T f) ≅
      OrdinaryTheory.pullConcreteModels f.functor f.comm ⋙ concreteToAlgebra T := by
  let e := pullCarrierIso (W := N) f.functor f.comm
  refine NatIso.ofComponents (fun M => Monad.Algebra.isoMk (e.app M) ?_) ?_
  · let M' := (OrdinaryTheory.pullConcreteModels f.functor f.comm).obj M
    let r := e.hom.app M
    change (theoryMonad T).map r ≫ (concreteAlgebra T M').a =
      ((theoryMonadMap T f).app M.obj.right ≫ (concreteAlgebra U M).a) ≫ r
    apply (N).map_injective
    simp only [Functor.map_comp, Category.assoc, concreteAlgebra_map]
    erw [comparison_naturality_assoc N (S T) (nerveComparison T) r,
      theoryMonadMap_presheaf_assoc]
    congr 1
    exact presheafAction_pull f.functor f.comm M
  · intro M P g
    apply Monad.Algebra.Hom.ext
    exact e.hom.naturality g

set_option maxHeartbeats 800000 in
theorem construction : Specs.TopicsUA.OrdinaryTheoryToMonad.construction.{w, v, u} := by
  intro E _ κ _ _
  refine ⟨theoryToMonad E κ, nerveComparison, concreteToAlgebra, nerveComparison_compatible,
    ?_, concreteToAlgebra_isEquivalence, ⟨concreteToAlgebra_over, ?_⟩,
    ?_, fun T => ⟨modelEquivalence T⟩⟩
  · intro T U f X
    exact theoryMonadMap_comparison T f X
  · intro T M
    change (AritySkeleton.nerve E κ).map ((theoryMonad T).map (𝟙 _) ≫
      (concreteAlgebra T M).a ≫ 𝟙 _) = _
    erw [(theoryMonad T).toFunctor.map_id, Category.comp_id, Category.id_comp]
    exact concreteAlgebra_map T M
  · intro T U f
    exact ⟨concreteToAlgebra_pull T f⟩

end
end TopicsUA.OrdinaryTheoryToMonad
