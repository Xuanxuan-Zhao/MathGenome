import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MODA02
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Specs.GeoVolumeTwo.MODA02
universe u
noncomputable section
namespace GeoVolumeTwo.MODA02
variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

abbrev stage (s : Finset R) := Algebra.adjoin k (s : Set R)

abbrev rings : Finset R ⥤ CommRingCat.{u} where
  obj s := CommRingCat.of (stage k R s)
  map {s t} f := CommRingCat.ofHom (Subalgebra.inclusion
    (show stage k R s ≤ stage k R t from Algebra.adjoin_mono (Finset.coe_subset.mpr
      (leOfHom f)))).toRingHom
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

abbrev unionCone : Cocone (rings k R) where
  pt := CommRingCat.of R
  ι := { app := fun s => CommRingCat.ofHom (stage k R s).val.toRingHom
         naturality := by intros; rfl }

lemma unionColimit : Nonempty (IsColimit (unionCone k R)) := by
  classical
  have : ReflectsFilteredColimits (forget CommRingCat) :=
    ⟨fun _ ↦ reflectsColimitsOfShape_of_reflectsIsomorphisms⟩
  refine ReflectsColimit.reflects (F := forget _) (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)
  · intro x
    exact ⟨{x}, ⟨x, Algebra.subset_adjoin (Finset.mem_singleton_self x)⟩, rfl⟩
  · intro i s t e
    exact ⟨i, 𝟙 _, Subtype.ext e⟩

abbrev bases := (rings k R).op ⋙ Scheme.Spec
abbrev limitBase : Cone (bases k R) := Scheme.Spec.mapCone (unionCone k R).op

def baseLimit : IsLimit (limitBase k R) :=
  isLimitOfPreserves Scheme.Spec (unionColimit k R).some.op

variable {k} (X : SchemeOverRing k)
abbrev b (i : (Finset R)ᵒᵖ) : (bases k R).obj i ⟶ Spec (CommRingCat.of k) :=
  baseMap (stage k R i.unop)
lemma b_map {i j : (Finset R)ᵒᵖ} (f : i ⟶ j) :
    (bases k R).map f ≫ b R j = b R (k := k) i := by
  change Spec.map ((rings k R).map f.unop) ≫ Spec.map _ = Spec.map _
  erw [← Spec.map_comp]
  rfl

abbrev families : (Finset R)ᵒᵖ ⥤ Scheme.{u} where
  obj i := pullback X.hom (b R i)
  map {i j} f := pullback.map _ _ _ _ (𝟙 _) ((bases k R).map f) (𝟙 _)
    (by simp) (by rw [Category.comp_id, b_map])
  map_id i := by apply pullback.hom_ext <;> simp
  map_comp f g := by apply pullback.hom_ext <;> simp [-Functor.comp_map]

abbrev familyCone : Cone (families R X) where
  pt := family X R
  π := { app := fun i => change X (stage k R i.unop)
         naturality := by
           intro i j f
           have h := (limitBase k R).w f
           change inclusion (stage k R i.unop) ≫ (bases k R).map f =
             inclusion (stage k R j.unop) at h
           change 𝟙 (family X R) ≫ _ = _
           erw [Category.id_comp]
           apply pullback.hom_ext <;> erw [Category.assoc] <;> simp [families, change, b, -Functor.comp_map, h] }

abbrev fst (i : (Finset R)ᵒᵖ) : (families R X).obj i ⟶ X.left :=
  pullback.fst _ _
abbrev snd (i : (Finset R)ᵒᵖ) : (families R X).obj i ⟶ (bases k R).obj i :=
  pullback.snd _ _

@[reassoc (attr := simp)] lemma mapFst {i j : (Finset R)ᵒᵖ} (f : i ⟶ j) :
    (families R X).map f ≫ fst R X j = fst R X i := by
  simp [families, fst]
@[reassoc (attr := simp)] lemma mapSnd {i j : (Finset R)ᵒᵖ} (f : i ⟶ j) :
    (families R X).map f ≫ snd R X j = snd R X i ≫ (bases k R).map f := by
  simp [families, snd, -Functor.comp_map]
@[reassoc (attr := simp)] lemma coneFst (i : (Finset R)ᵒᵖ) :
    (familyCone R X).π.app i ≫ fst R X i = pullback.fst X.hom (baseMap R) := by
  simp [familyCone, fst, change, b]
@[reassoc (attr := simp)] lemma coneSnd (i : (Finset R)ᵒᵖ) :
    (familyCone R X).π.app i ≫ snd R X i =
      pullback.snd X.hom (baseMap R) ≫ (limitBase k R).π.app i := by
  simp [familyCone, snd, change, b, limitBase, unionCone, inclusion]

variable (c : Cone (families R X))
abbrev toBases : Cone (bases k R) where
  pt := c.pt
  π := { app := fun i => c.π.app i ≫ snd R X i
         naturality := by
           intro i j f
           simp only [Functor.const_obj_map, Category.assoc,
             ← mapSnd, ← Category.assoc (c.π.app i) ((families R X).map f), c.w]
           exact Category.id_comp _ }

abbrev zeroIndex : (Finset R)ᵒᵖ := op ∅

lemma first_eq (i : (Finset R)ᵒᵖ) :
    c.π.app i ≫ fst R X i = c.π.app (zeroIndex R) ≫ fst R X (zeroIndex R) := by
  let f : i ⟶ zeroIndex R := (homOfLE (Finset.empty_subset i.unop)).op
  rw [← c.w f, Category.assoc, mapFst]

def familyLift : c.pt ⟶ family X R :=
  pullback.lift (c.π.app (zeroIndex R) ≫ fst R X (zeroIndex R))
    ((baseLimit k R).lift (toBases R X c)) (by
      have h : (limitBase k R).π.app (zeroIndex R) ≫ b R (zeroIndex R) =
          baseMap (k := k) R := by
        change inclusion _ ≫ baseMap _ = _
        erw [inclusion, baseMap, baseMap, ← Spec.map_comp]
        rfl
      erw [← h, ← Category.assoc, (baseLimit k R).fac]
      change (_ ≫ pullback.fst _ _) ≫ _ = (_ ≫ pullback.snd _ _) ≫ _
      erw [Category.assoc, Category.assoc, pullback.condition])

lemma liftFst : familyLift R X c ≫ pullback.fst _ _ =
    c.π.app (zeroIndex R) ≫ fst R X (zeroIndex R) := pullback.lift_fst .. 

lemma liftSnd : familyLift R X c ≫ pullback.snd _ _ =
    (baseLimit k R).lift (toBases R X c) := pullback.lift_snd ..

lemma facFst (i : (Finset R)ᵒᵖ) :
    (familyLift R X c ≫ (familyCone R X).π.app i) ≫ fst R X i =
      c.π.app i ≫ fst R X i := by
  rw [Category.assoc, coneFst, liftFst, first_eq R X c i]

lemma facSnd (i : (Finset R)ᵒᵖ) :
    (familyLift R X c ≫ (familyCone R X).π.app i) ≫ snd R X i =
      c.π.app i ≫ snd R X i := by
  rw [Category.assoc, coneSnd, ← Category.assoc, liftSnd]
  exact (baseLimit k R).fac (toBases R X c) i

def familyLimit : IsLimit (familyCone R X) where
  lift := familyLift R X
  fac c i := pullback.hom_ext (facFst R X c i) (facSnd R X c i)
  uniq c m hm := by
    apply pullback.hom_ext
    · rw [liftFst, ← hm, Category.assoc, coneFst]
    · rw [liftSnd]
      apply (baseLimit k R).hom_ext
      intro i
      rw [(baseLimit k R).fac, Category.assoc, ← coneSnd, ← Category.assoc, hm]

lemma transitionAffine {i j : (Finset R)ᵒᵖ} (f : i ⟶ j) :
    IsAffineHom ((families R X).map f) := by
  have sq : IsPullback ((families R X).map f) (snd R X i) (snd R X j)
      ((bases k R).map f) := by
    apply IsPullback.of_right _ (mapSnd R X f) (IsPullback.of_hasPullback X.hom (b R j))
    rw [mapFst, b_map]
    exact IsPullback.of_hasPullback _ _
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    sq.flip (by change IsAffineHom (Spec.map ((rings k R).map f.unop)); infer_instance)

open TopologicalSpace
open SchemeFoundations.LineBundleSpecs (unit)
lemma affineFrames {Y : Scheme.{u}} (L : LineBundle Y) (x : Y) :
    ∃ V : Y.Opens, x ∈ V ∧ IsAffineOpen V ∧ Nonempty (L.val.restrict V.ι ≅ unit V.toScheme) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := L.property x
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  let i : V ≤ U := hVU
  exact ⟨V, hxV, hV, ⟨(Scheme.Modules.restrictFunctorCongr (Y.homOfLE_ι i).symm).app L.val ≪≫
    (Scheme.Modules.restrictFunctorComp (Y.homOfLE i) U.ι).app L.val ≪≫
    (Scheme.Modules.restrictFunctor (Y.homOfLE i)).mapIso e ≪≫
    Scheme.Modules.restrictUnitIso (Y.homOfLE i)⟩⟩

variable [QuasiCompact X.hom] [IsSeparated X.hom]

omit [IsSeparated X.hom] in
lemma stageCompact (i : (Finset R)ᵒᵖ) : CompactSpace ((families R X).obj i) :=
  by
    let : CompactSpace ((bases k R).obj i) := inferInstanceAs (CompactSpace (Spec ((rings k R).obj i.unop)))
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd X.hom (b R i))

omit [QuasiCompact X.hom] in
lemma stageQS (i : (Finset R)ᵒᵖ) : QuasiSeparatedSpace ((families R X).obj i) :=
  by
    let : QuasiSeparatedSpace ((bases k R).obj i) := inferInstanceAs (QuasiSeparatedSpace (Spec ((rings k R).obj i.unop)))
    exact quasiSeparatedSpace_of_quasiSeparated (pullback.snd X.hom (b R i))

lemma descendCover (L : LineBundle (family X R)) :
    ∃ (i : (Finset R)ᵒᵖ) (s : Finset (family X R))
      (V : s → ((families R X).obj i).Opens), IsOpenCover V ∧
      ∀ j, IsAffineOpen (V j) ∧
        Nonempty (L.val.restrict ((familyCone R X).π.app i ⁻¹ᵁ V j).ι ≅ unit ((familyCone R X).π.app i ⁻¹ᵁ V j).toScheme) := by
  classical
  let : ∀ {i j} (f : i ⟶ j), IsAffineHom ((families R X).map f) := fun f => transitionAffine R X f
  let := stageCompact R X
  let := stageQS R X
  choose U hU ha ht using affineFrames L
  have cov : IsOpenCover U := by
    apply top_le_iff.mp
    exact fun x _ => (le_iSup U x : U x ≤ _) (hU x)
  obtain ⟨i, s, V, hV, he⟩ := Scheme.exists_isOpenCover_and_isAffine _ _
    (familyLimit R X) U cov ha
  refine ⟨i, s, V, hV, fun j => ⟨(he j).1, ?_⟩⟩
  have e : U j.val = (familyCone R X).π.app i ⁻¹ᵁ V j := (he j).2
  rw [← e]
  exact ht j.val

end GeoVolumeTwo.MODA02
namespace GeoVolumeTwo.MODA02
open scoped AlgebraicGeometry
open Scheme Scheme.Opens
variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  (c : Cone D) (hc : IsLimit c) [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
  {i : I}

omit [IsCofiltered I] [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] in
lemma coneLE {j : I} (f : j ⟶ i) (V : (D.obj i).Opens) :
    c.π.app i ⁻¹ᵁ V ≤ c.π.app j ⁻¹ᵁ D.map f ⁻¹ᵁ V := by
  rw [← Scheme.Hom.comp_preimage, c.w]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
include hc in
lemma descendSection {V : (D.obj i).Opens} (hV : IsAffineOpen V)
    (r : Γ(c.pt, c.π.app i ⁻¹ᵁ V)) :
    ∃ (j : Over i) (s : Γ(D.obj j.left, D.map j.hom ⁻¹ᵁ V)),
      (c.π.app j.left).appLE _ _ (coneLE D c j.hom V) s = r := by
  have (j : _) : IsAffine ((opensDiagram D i V).op.obj j).unop := hV.preimage _
  have (j : _) : IsAffine ((opensDiagram D i V).obj j) := hV.preimage _
  obtain ⟨⟨j⟩, s, hs⟩ := (Types.jointly_surjective_of_isColimit (isColimitOfPreserves
    (Scheme.Γ ⋙ forget _) (isLimitOpensCone D c hc i V).op) ((c.π.app i ⁻¹ᵁ V).topIso.inv r))
  obtain ⟨s, rfl⟩ := (D.map j.hom ⁻¹ᵁ V).topIso.symm.commRingCatIsoToRingEquiv.surjective s
  refine ⟨j, s, Eq.symm ?_⟩
  convert!
    show r = ((Scheme.Opens.topIso _).inv ≫ ((opensCone D c i V).π.app j).appTop ≫ (Scheme.Opens.topIso _).hom) s from
      (c.π.app i ⁻¹ᵁ V).topIso.commRingCatIsoToRingEquiv.symm_apply_eq.mp hs.symm using 3
  simp [Scheme.Hom.app_eq_appLE, Scheme.Hom.resLE_appLE]

variable {J : Type*} [Finite J] (V : J → (D.obj i).Opens)
include hc in
lemma descendSections (hV : ∀ a, IsAffineOpen (V a))
    (r : ∀ a, Γ(c.pt, c.π.app i ⁻¹ᵁ V a)) :
    ∃ (j : Over i) (s : ∀ a, Γ(D.obj j.left, D.map j.hom ⁻¹ᵁ V a)),
      ∀ a, (c.π.app j.left).appLE _ _ (coneLE D c j.hom (V a)) (s a) = r a := by
  classical
  choose j s hs using fun a => descendSection D c hc (hV a) (r a)
  let _ := Fintype.ofFinite J
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image j)
  let f (a : J) : k ⟶ j a := (hk (by simp)).some
  have le (a : J) : D.map k.hom ⁻¹ᵁ V a ≤
      D.map (f a).left ⁻¹ᵁ D.map (j a).hom ⁻¹ᵁ V a := by
    rw [← Hom.comp_preimage, ← D.map_comp, Over.w]
  refine ⟨k, fun a => (D.map (f a).left).appLE _ _ (le a) (s a), fun a => ?_⟩
  rw [← CommRingCat.comp_apply, Hom.appLE_comp_appLE, ← hs a]
  congr 3
  exact c.w _

include hc in
lemma descendEquations (hV : ∀ a, IsCompact (X := D.obj i) (V a))
    (s t : ∀ a, Γ(D.obj i, V a))
    (e : ∀ a, (c.π.app i).app (V a) (s a) = (c.π.app i).app (V a) (t a)) :
    ∃ j : Over i, ∀ a, (D.map j.hom).app (V a) (s a) =
      (D.map j.hom).app (V a) (t a) := by
  classical
  have h (a : J) : ∃ j : Over i, (D.map j.hom).app (V a) (s a) =
      (D.map j.hom).app (V a) (t a) := by
    obtain ⟨j, f, ef⟩ := exists_app_map_eq_map_of_isLimit D c hc (hV a) _ _ (e a)
    exact ⟨Over.mk f, ef⟩
  choose j hj using h
  let _ := Fintype.ofFinite J
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image j)
  refine ⟨k, fun a => ?_⟩
  let f : k ⟶ j a := (hk (by simp)).some
  have he : D.map k.hom = D.map f.left ≫ D.map (j a).hom := by
    rw [← D.map_comp, Over.w]
  generalize D.map k.hom = g at he ⊢
  subst g
  exact congrArg (fun x => (D.map f.left).app (D.map (j a).hom ⁻¹ᵁ V a) x) (hj a)

variable {K : Type*} [Finite K] (W : K → (D.obj i).Opens)

abbrev res {Y Z : Scheme.{u}} (f : Y ⟶ Z) {U T : Z.Opens} (h : T ≤ U) :=
  Y.presheaf.map ((TopologicalSpace.Opens.map f.base).map (homOfLE h)).op

omit [IsCofiltered I] [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] in
lemma coneRestrict {j : Over i} {U T : (D.obj i).Opens} (h : T ≤ U)
    (s : Γ(D.obj j.left, D.map j.hom ⁻¹ᵁ U)) :
    (c.π.app j.left).appLE _ _ (coneLE D c j.hom T)
      (res (D.map j.hom) h s) =
    res (c.π.app i) h ((c.π.app j.left).appLE _ _ (coneLE D c j.hom U) s) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
  simp [res, Hom.appLE, ← Functor.map_comp]
  rfl

omit [IsCofiltered I] [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] in
lemma coneInjective {j : Over i} {U : (D.obj i).Opens}
    (s t : Γ(D.obj j.left, D.map j.hom ⁻¹ᵁ U))
    (h : (c.π.app j.left).appLE _ _ (coneLE D c j.hom U) s =
         (c.π.app j.left).appLE _ _ (coneLE D c j.hom U) t) :
    (c.π.app j.left).app _ s = (c.π.app j.left).app _ t := by
  have e : c.π.app i ⁻¹ᵁ U = c.π.app j.left ⁻¹ᵁ D.map j.hom ⁻¹ᵁ U := by
    rw [← Hom.comp_preimage, c.w]
  let m := c.pt.presheaf.map (eqToHom e).op
  exact (ConcreteCategory.bijective_of_isIso m).injective h

/-- The same format handles a triple-overlap equation and an inverse equation. -/
structure Factor {Y : Scheme.{u}} (opens : J → Y.Opens) (T : Y.Opens) where
  index : J
  le : T ≤ opens index

def value {Y Z : Scheme.{u}} (opens : J → Z.Opens) (f : Y ⟶ Z)
    (s : ∀ a, Γ(Y, f ⁻¹ᵁ opens a)) {T : Z.Opens} (p : Option (Factor opens T)) :
    Γ(Y, f ⁻¹ᵁ T) :=
  match p with
  | none => 1
  | some q => res f q.le (s q.index)

omit [IsCofiltered I] [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] [Finite J] in
lemma coneValue (j : Over i) (s : ∀ a, Γ(D.obj j.left, D.map j.hom ⁻¹ᵁ V a))
    (r : ∀ a, Γ(c.pt, c.π.app i ⁻¹ᵁ V a))
    (hs : ∀ a, (c.π.app j.left).appLE _ _ (coneLE D c j.hom (V a)) (s a) = r a)
    {T : (D.obj i).Opens} (p : Option (Factor V T)) :
    (c.π.app j.left).appLE _ _ (coneLE D c j.hom T) (value V (D.map j.hom) s p) =
      value V (c.π.app i) r p := by
  cases p with
  | none => exact map_one _
  | some q =>
    unfold value
    dsimp only
    rw [coneRestrict D c (j := j), hs]

include hc in
lemma descendProducts (hV : ∀ a, IsAffineOpen (V a)) (hW : ∀ a, IsAffineOpen (W a))
    (p q z : ∀ a, Option (Factor V (W a))) (r : ∀ a, Γ(c.pt, c.π.app i ⁻¹ᵁ V a))
    (hr : ∀ a, value V (c.π.app i) r (p a) * value V (c.π.app i) r (q a) =
      value V (c.π.app i) r (z a)) :
    ∃ (j : Over i) (s : ∀ a, Γ(D.obj j.left, D.map j.hom ⁻¹ᵁ V a)),
      (∀ a, (c.π.app j.left).appLE _ _ (coneLE D c j.hom (V a)) (s a) = r a) ∧
      ∃ k : Over j.left, ∀ a,
        (D.map k.hom).app _ (value V (D.map j.hom) s (p a) * value V (D.map j.hom) s (q a)) =
        (D.map k.hom).app _ (value V (D.map j.hom) s (z a)) := by
  obtain ⟨j,s,hs⟩ := descendSections D c hc V hV r
  refine ⟨j,s,hs, descendEquations D c hc (fun a => D.map j.hom ⁻¹ᵁ W a)
    (fun a => ((hW a).preimage _).isCompact) _ _ ?_⟩
  intro a
  apply coneInjective D c (j := j) (U := W a)
  rw [map_mul, coneValue D c V j s r hs, coneValue D c V j s r hs,
    coneValue D c V j s r hs, hr]


omit [Finite J] in
lemma valueComp {X Y Z : Scheme.{u}} (opens : J → Z.Opens) (f : Y ⟶ Z) (g : X ⟶ Y)
    (s : ∀ a, Γ(Y, f ⁻¹ᵁ opens a)) {T : Z.Opens} (p : Option (Factor opens T)) :
    g.app _ (value opens f s p) =
      value opens (g ≫ f) (fun a => g.app _ (s a)) p := by
  cases p with
  | none => exact map_one _
  | some q =>
    dsimp only [value]
    erw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
    simp [res]
    rfl

include hc in
lemma commonStage (hV : ∀ a, IsAffineOpen (V a)) (hW : ∀ a, IsAffineOpen (W a))
    (p q z : ∀ a, Option (Factor V (W a))) (r : ∀ a, Γ(c.pt, c.π.app i ⁻¹ᵁ V a))
    (hr : ∀ a, value V (c.π.app i) r (p a) * value V (c.π.app i) r (q a) =
      value V (c.π.app i) r (z a)) :
    ∃ (j : Over i) (s : ∀ a, Γ(D.obj j.left, D.map j.hom ⁻¹ᵁ V a)),
      (∀ a, (c.π.app j.left).appLE _ _ (coneLE D c j.hom (V a)) (s a) = r a) ∧
      ∀ a, value V (D.map j.hom) s (p a) * value V (D.map j.hom) s (q a) =
        value V (D.map j.hom) s (z a) := by
  obtain ⟨j,s,hs,k,hk⟩ := descendProducts D c hc V W hV hW p q z r hr
  refine ⟨Over.mk (k.hom ≫ j.hom), ?_⟩
  suffices ∀ (f : D.obj k.left ⟶ D.obj i) (e : f = D.map k.hom ≫ D.map j.hom),
      ∃ t : ∀ a, Γ(D.obj k.left, f ⁻¹ᵁ V a),
        (∀ a, (c.π.app k.left).appLE _ (c.π.app i ⁻¹ᵁ V a) (by
          rw [e, ← Hom.comp_preimage, ← Category.assoc, c.w, c.w]) (t a) = r a) ∧
        ∀ a, value V f t (p a) * value V f t (q a) = value V f t (z a) from
    this _ (D.map_comp k.hom j.hom)
  rintro _ rfl
  refine ⟨fun a => (D.map k.hom).app _ (s a), fun a => ?_, fun a => ?_⟩
  · erw [← CommRingCat.comp_apply, ← Hom.comp_appLE, ← hs a]
    congr 3
    exact c.w _
  · have h := hk a
    rw [map_mul, valueComp, valueComp, valueComp] at h
    exact h

section
variable {Y Z : Scheme.{u}} (U : J → Z.Opens)

abbrev overlap (a : J × J) := U a.1 ⊓ U a.2
abbrev triple (a : J × J × J) := U a.1 ⊓ U a.2.1 ⊓ U a.2.2

def Cocycle (f : Y ⟶ Z) (s : ∀ a, Γ(Y, f ⁻¹ᵁ overlap U a)) : Prop :=
  (∀ a, s (a,a) = 1) ∧ ∀ a b d,
    res f (show triple U (a,b,d) ≤ overlap U (a,b) from inf_le_left) (s (a,b)) *
    res f (show triple U (a,b,d) ≤ overlap U (b,d) from
      inf_le_inf inf_le_right le_rfl) (s (b,d)) =
    res f (show triple U (a,b,d) ≤ overlap U (a,d) from
      inf_le_inf inf_le_left le_rfl) (s (a,d))

abbrev relationOpen : J ⊕ (J × J × J) → Z.Opens :=
  Sum.elim (fun a => overlap U (a,a)) (triple U)

def lhs₁ : ∀ a, Option (Factor (overlap U) (relationOpen U a))
  | .inl a => some ⟨(a,a), le_rfl⟩
  | .inr a => some ⟨(a.1,a.2.1), inf_le_left⟩

def lhs₂ : ∀ a, Option (Factor (overlap U) (relationOpen U a))
  | .inl _ => none
  | .inr a => some ⟨a.2, inf_le_inf inf_le_right le_rfl⟩

def rhs : ∀ a, Option (Factor (overlap U) (relationOpen U a))
  | .inl _ => none
  | .inr a => some ⟨(a.1,a.2.2), inf_le_inf inf_le_left le_rfl⟩

omit [Finite J] in
lemma cocycle_iff (f : Y ⟶ Z) (s : ∀ a, Γ(Y, f ⁻¹ᵁ overlap U a)) :
    Cocycle U f s ↔ ∀ a,
      value (overlap U) f s (lhs₁ U a) * value (overlap U) f s (lhs₂ U a) =
        value (overlap U) f s (rhs U a) := by
  have diag (a : J) :
      value (overlap U) f s (lhs₁ U (.inl a)) * value (overlap U) f s (lhs₂ U (.inl a)) =
        s (a,a) := by
    change (Y.presheaf.map (𝟙 _) (s (a,a))) * 1 = _
    erw [Y.presheaf.map_id, mul_one]
    rfl
  constructor
  · rintro ⟨h,e⟩ (a|⟨a,b,d⟩)
    · rw [diag, h]; rfl
    · exact e a b d
  · intro h
    refine ⟨fun a => ?_, fun a b d => h (.inr (a,b,d))⟩
    exact (diag a).symm.trans (h (.inl a))
end

include hc in
lemma descendCocycle [IsAffineHom (pullback.diagonal (terminal.from (D.obj i)))]
    (hV : ∀ a, IsAffineOpen (V a))
    (s : ∀ a, Γ(c.pt, c.π.app i ⁻¹ᵁ overlap V a)) (hs : Cocycle V (c.π.app i) s) :
    ∃ (j : Over i) (t : ∀ a, Γ(D.obj j.left, D.map j.hom ⁻¹ᵁ overlap V a)),
      (∀ a, (c.π.app j.left).appLE _ _ (coneLE D c j.hom (overlap V a)) (t a) = s a) ∧
      Cocycle V (D.map j.hom) t := by
  have hv (a : J × J) : IsAffineOpen (overlap V a) := (hV _).inf (hV _)
  have hw (a) : IsAffineOpen (relationOpen V a) := by
    cases a with
    | inl a => exact hv (a,a)
    | inr a => exact (hv (a.1,a.2.1)).inf (hV a.2.2)
  obtain ⟨j,t,e,h⟩ := commonStage D c hc _ _ hv hw (lhs₁ V) (lhs₂ V) (rhs V) s
    ((cocycle_iff V _ s).mp hs)
  exact ⟨j,t,e,(cocycle_iff V _ t).mpr h⟩
end GeoVolumeTwo.MODA02

namespace GeoVolumeTwo.MODA02
open scoped AlgebraicGeometry
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (X : SchemeOverRing k) [IsSeparated X.hom] {i : (Finset R)ᵒᵖ}
    {J : Type*} [Finite J]

lemma stageDiagonal (i : (Finset R)ᵒᵖ) :
    IsAffineHom (pullback.diagonal (terminal.from ((families R X).obj i))) := by
  have ha : IsAffine ((bases k R).obj i) :=
    inferInstanceAs (IsAffine (Spec ((rings k R).obj i.unop)))
  have hs : IsSeparated (terminal.from ((families R X).obj i)) := by
    rw [← terminal.comp_from (pullback.snd X.hom (b R i))]
    infer_instance
  infer_instance

lemma familyCocycle (V : J → ((families R X).obj i).Opens) (hV : ∀ a, IsAffineOpen (V a))
    (s : ∀ a, Γ(family X R, (familyCone R X).π.app i ⁻¹ᵁ overlap V a))
    (hs : Cocycle V ((familyCone R X).π.app i) s) :
    ∃ (j : Over i) (t : ∀ a, Γ((families R X).obj j.left,
        (families R X).map j.hom ⁻¹ᵁ overlap V a)),
      (stage k R j.left.unop).FG ∧
      (∀ a, ((familyCone R X).π.app j.left).appLE _ _
        (coneLE _ (familyCone R X) j.hom (overlap V a)) (t a) = s a) ∧
      Cocycle V ((families R X).map j.hom) t := by
  let : ∀ {i j} (f : i ⟶ j), IsAffineHom ((families R X).map f) := fun f => transitionAffine R X f
  have := stageDiagonal (R := R) X i
  obtain ⟨j,t,e,h⟩ := descendCocycle _ _ (familyLimit R X) V hV s hs
  exact ⟨j,t,⟨j.left.unop,rfl⟩,e,h⟩
end GeoVolumeTwo.MODA02

namespace GeoVolumeTwo.MODA02
open scoped AlgebraicGeometry
open SchemeFoundations.LineBundleSpecs (sectionMap unit)
open SchemeFoundations.LineBundles (pullbackSection sectionEquiv)
open SchemeFoundations.ProjTwistingLine (LineCocycle)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule restrictRing)
open private isIso_sectionMap_iff isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private restrictModule_comp restrictModule_smul restrictModule_refl restrictModule_add
  restrictRing_comp pullbackSection_restrict pullback_frame_bijective moduleHom_naturality
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Scheme.{u}} {J : Type u} {U : J → X.Opens} {M N : X.Modules}

structure Frames (M : X.Modules) (U : J → X.Opens) where
  sec : ∀ i, Γ(M, U i)
  frame : ∀ i, IsIso (sectionMap (sec i))

namespace Frames

def ofTrivial (h : ∀ i, Nonempty (M.restrict (U i).ι ≅ unit (U i).toScheme)) :
    Frames M U where
  sec i := (sectionEquiv M (U i)).symm (h i).some.inv
  frame i := by
    change IsIso ((sectionEquiv M (U i)) _)
    rw [Equiv.apply_symm_apply]
    infer_instance

variable (A : Frames M U)
def act (i : J) {W : X.Opens} (h : W ≤ U i) : Γ(X,W) ≃ₗ[Γ(X,W)] Γ(M,W) :=
  LinearEquiv.ofBijective
    { toFun := fun r => r • restrictModule h (A.sec i)
      map_add' := fun r t => add_smul r t _
      map_smul' := fun r t => mul_smul r t _ }
    ((isIso_sectionMap_iff _).mp (A.frame i) W h)

lemma act_apply (i : J) {W : X.Opens} (h : W ≤ U i) (r : Γ(X,W)) :
    A.act i h r = r • restrictModule h (A.sec i) := rfl

def coef (i j : J) : Γ(X, U i ⊓ U j) :=
  (A.act i inf_le_left).symm (restrictModule inf_le_right (A.sec j))

lemma coef_eq (i j : J) {W : X.Opens} (hi : W ≤ U i) (hj : W ≤ U j) :
    restrictRing (le_inf hi hj) (A.coef i j) • restrictModule hi (A.sec i) =
      restrictModule hj (A.sec j) := by
  have e : A.act i inf_le_left (A.coef i j) = restrictModule inf_le_right (A.sec j) :=
    LinearEquiv.apply_symm_apply _ _
  rw [act_apply] at e
  have t := congrArg (restrictModule (le_inf hi hj)) e
  rw [restrictModule_smul, restrictModule_comp, restrictModule_comp] at t
  exact t

def data : LineCocycle U where
  coefficient := A.coef
  self i := by
    apply (A.act i inf_le_left).injective
    rw [coef, LinearEquiv.apply_symm_apply, act_apply, one_smul]
  cocycle i j k W hi hj hk := by
    apply (A.act i hi).injective
    rw [act_apply, act_apply, mul_smul, smul_comm, A.coef_eq i j hi hj, A.coef_eq j k hj hk, A.coef_eq i k hi hk]

variable (B : Frames N U)
def trans (i : J) {W : X.Opens} (h : W ≤ U i) : Γ(M,W) ≃ₗ[Γ(X,W)] Γ(N,W) :=
  (A.act i h).symm.trans (B.act i h)

lemma trans_smul (i : J) {W : X.Opens} (h : W ≤ U i) (r : Γ(X,W)) :
    A.trans B i h (r • restrictModule h (A.sec i)) = r • restrictModule h (B.sec i) :=
  congrArg (B.act i h) ((A.act i h).symm_apply_apply r)

lemma trans_res (i : J) {V W : X.Opens} (h : W ≤ U i) (k : V ≤ W) (s : Γ(M,W)) :
    restrictModule k (A.trans B i h s) = A.trans B i (k.trans h) (restrictModule k s) := by
  obtain ⟨r,rfl⟩ := (A.act i h).surjective s
  rw [act_apply, trans_smul, restrictModule_smul, restrictModule_smul, restrictModule_comp,
    restrictModule_comp, trans_smul]

variable (cov : (⨆ i, U i) = ⊤) (eq : A.coef = B.coef)
include eq in
lemma agree (i j : J) {W : X.Opens} (hi : W ≤ U i) (hj : W ≤ U j) (s : Γ(M,W)) :
    A.trans B i hi s = A.trans B j hj s := by
  obtain ⟨r,rfl⟩ := (A.act i hi).surjective s
  rw [act_apply, trans_smul, map_smul, ← A.coef_eq j i hj hi, trans_smul, eq, B.coef_eq j i hj hi]

include cov eq in
lemma existsTransport (W : X.Opens) (s : Γ(M,W)) :
    ∃ t : Γ(N,W), ∀ (i : J) (V : X.Opens) (h : V ≤ W) (k : V ≤ U i),
      restrictModule h t = A.trans B i k (restrictModule h s) := by
  let F : TopCat.Sheaf Ab (X : TopCat.{u}) := ⟨N.presheaf, N.isSheaf⟩
  let a (i : J) : Γ(N,W ⊓ U i) := A.trans B i inf_le_right (restrictModule inf_le_left s)
  have hc : (⨆ i, W ⊓ U i) = W := by rw [← inf_iSup_eq, cov, inf_top_eq]
  have compat : TopCat.Presheaf.IsCompatible F.obj (fun i => W ⊓ U i) a := by
    intro i j
    change restrictModule (V := (W ⊓ U i) ⊓ (W ⊓ U j)) inf_le_left (a i) =
      restrictModule inf_le_right (a j)
    unfold a
    rw [trans_res, trans_res, restrictModule_comp, restrictModule_comp]
    exact A.agree B eq i j _ _ _
  obtain ⟨t,ht,_⟩ := F.existsUnique_gluing' (fun i => W ⊓ U i) W
    (fun _ => homOfLE inf_le_left) hc.ge a compat
  refine ⟨t, fun i V h k => ?_⟩
  have e : restrictModule (V := W ⊓ U i) inf_le_left t = a i := ht i
  rw [← restrictModule_comp (le_inf h k) inf_le_left, e]
  unfold a
  rw [trans_res, restrictModule_comp]

include cov in
lemma local_ext {W : X.Opens} {s t : Γ(N,W)}
    (h : ∀ i, restrictModule (V := W ⊓ U i) inf_le_left s = restrictModule inf_le_left t) :
    s = t := by
  let F : TopCat.Sheaf Ab (X : TopCat.{u}) := ⟨N.presheaf, N.isSheaf⟩
  exact F.eq_of_locally_eq' (fun i => W ⊓ U i) W (fun _ => homOfLE inf_le_left)
    (by rw [← inf_iSup_eq, cov, inf_top_eq]) s t h

def send (W : X.Opens) (s : Γ(M,W)) := (A.existsTransport B cov eq W s).choose

lemma send_local {W : X.Opens} (s : Γ(M,W)) (i : J) {V : X.Opens} (h : V ≤ W) (k : V ≤ U i) :
    restrictModule h (A.send B cov eq W s) = A.trans B i k (restrictModule h s) :=
  (A.existsTransport B cov eq W s).choose_spec i V h k

def hom : M ⟶ N where
  val := {
    app W := ModuleCat.ofHom {
      toFun := A.send B cov eq W.unop
      map_add' := by
        intro s t
        apply local_ext cov
        intro i
        change restrictModule (V := W.unop ⊓ U i) inf_le_left (A.send B cov eq W.unop (s+t)) =
          restrictModule inf_le_left (A.send B cov eq W.unop s + A.send B cov eq W.unop t)
        rw [restrictModule_add, send_local _ _ _ _ _ i _ inf_le_right,
          send_local _ _ _ _ _ i _ inf_le_right, send_local _ _ _ _ _ i _ inf_le_right,
          restrictModule_add, map_add]
      map_smul' := by
        intro r s
        apply local_ext cov
        intro i
        rw [restrictModule_smul, send_local _ _ _ _ _ i _ inf_le_right,
          send_local _ _ _ _ _ i _ inf_le_right, restrictModule_smul, map_smul]
        rfl }
    naturality := by
      intro W V v
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      change A.send B cov eq V.unop (restrictModule v.unop.le s) =
        restrictModule v.unop.le (A.send B cov eq W.unop s)
      apply local_ext cov
      intro i
      rw [send_local _ _ _ _ _ i _ inf_le_right, restrictModule_comp, restrictModule_comp,
        send_local _ _ _ _ _ i _ inf_le_right] }

include eq cov in
lemma iso : Nonempty (M ≅ N) := by
  have : IsIso (A.hom B cov eq) := by
    apply isIso_of_locally_app
    intro x
    have hx : x ∈ ⨆ i, U i := cov.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    refine ⟨U i, hi, fun V hv => (ConcreteCategory.isIso_iff_bijective _).mpr ?_⟩
    change Function.Bijective (A.send B cov eq V)
    have he : A.send B cov eq V = A.trans B i hv := by
      funext s
      simpa only [restrictModule_refl] using A.send_local B cov eq s i le_rfl hv
    rw [he]
    exact LinearEquiv.bijective _
  exact ⟨asIso (A.hom B cov eq)⟩
end Frames

open private smul_restrict_frame restrictRing_mul
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

def glued (C : LineCocycle U) : Frames C.sheaf U := ⟨C.frame,C.isFrame⟩

lemma gluedCoef (C : LineCocycle U) (i j : J) :
    (glued C).coef i j = C.coefficient i j := by
  apply ((glued C).act i inf_le_left).injective
  rw [Frames.coef, LinearEquiv.apply_symm_apply, Frames.act_apply]
  change restrictModule inf_le_right (C.frame j) =
    C.coefficient i j • restrictModule inf_le_left (C.frame i)
  rw [← one_smul Γ(X,U i ⊓ U j) (restrictModule inf_le_right (C.frame j)),
    smul_restrict_frame, smul_restrict_frame]
  apply Subtype.ext
  funext a
  let W := (U i ⊓ U j) ⊓ U a
  let ha : W ≤ U a := inf_le_right
  let hi : W ≤ U i := inf_le_left.trans inf_le_left
  let hj : W ≤ U j := inf_le_left.trans inf_le_right
  change restrictRing (le_inf ha hj) (C.coefficient a j) *
    restrictRing (V := W) inf_le_left (1 : Γ(X,U i ⊓ U j)) =
    restrictRing (le_inf ha hi) (C.coefficient a i) * restrictRing (le_inf hi hj) (C.coefficient i j)
  rw [C.cocycle a i j W ha hi hj]
  unfold restrictRing
  rw [map_one, mul_one]

def Frames.pull (A : Frames M U) (f : Y ⟶ X) :
    Frames ((modulePullback f).obj M) (fun i => f ⁻¹ᵁ U i) where
  sec i := pullbackSection f (A.sec i)
  frame i := (isIso_sectionMap_iff _).mpr fun _ h => pullback_frame_bijective f _ (A.frame i) h

lemma Frames.pull_coef (A : Frames M U) (f : Y ⟶ X) (i j : J) :
    (A.pull f).coef i j = f.app (U i ⊓ U j) (A.coef i j) := by
  apply ((A.pull f).act i inf_le_left).injective
  rw [Frames.coef, LinearEquiv.apply_symm_apply, Frames.act_apply]
  have h : restrictModule inf_le_right (A.sec j) =
      A.coef i j • restrictModule inf_le_left (A.sec i) :=
    ((A.act i inf_le_left).apply_symm_apply _).symm
  have e := congrArg (pullbackSection f) h
  have hs (r : Γ(X,U i ⊓ U j)) (s : Γ(M,U i ⊓ U j)) :
      pullbackSection f (r • s) = f.app _ r • pullbackSection f s :=
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app_smul r s
  rw [hs, pullbackSection_restrict, pullbackSection_restrict] at e
  exact e

variable (V : J → Z.Opens)
abbrev pre (f : X ⟶ Z) (i : J) := f ⁻¹ᵁ V i

lemma fromFrames (f : X ⟶ Z) (A : Frames M (pre V f)) :
    Cocycle V f (fun a => A.coef a.1 a.2) := by
  refine ⟨A.data.self, fun i j k => ?_⟩
  exact A.data.cocycle i j k (pre V f i ⊓ pre V f j ⊓ pre V f k) (inf_le_left.trans inf_le_left)
    (inf_le_left.trans inf_le_right) inf_le_right

def toLineCocycle (f : X ⟶ Z) (s : ∀ a, Γ(X, f ⁻¹ᵁ overlap V a))
    (h : Cocycle V f s) : LineCocycle (pre V f) where
  coefficient i j := s (i,j)
  self := h.1
  cocycle i j k W hi hj hk := by
    let t : W ≤ f ⁻¹ᵁ triple V (i,j,k) := le_inf (le_inf hi hj) hk
    have e := congrArg (restrictRing t) (h.2 i j k)
    change restrictRing t (restrictRing _ (s (i,j)) * restrictRing _ (s (j,k))) =
      restrictRing t (restrictRing _ (s (i,k))) at e
    rw [restrictRing_mul, restrictRing_comp, restrictRing_comp, restrictRing_comp] at e
    exact e

lemma preCover (cov : TopologicalSpace.IsOpenCover V) (f : X ⟶ Z) :
    (⨆ i, pre V f i) = ⊤ := by
  unfold pre
  rw [← Scheme.Hom.preimage_iSup, cov.iSup_eq_top, Scheme.Hom.preimage_top]

lemma realize (cov : TopologicalSpace.IsOpenCover V) (f : X ⟶ Y) (g : Y ⟶ Z) (p : X ⟶ Z)
    (e : f ≫ g = p) (A : Frames M (pre V p))
    (s : ∀ a, Γ(Y, g ⁻¹ᵁ overlap V a)) (h : Cocycle V g s)
    (he : ∀ i j, f.appLE _ (p ⁻¹ᵁ overlap V (i,j))
      (show p ⁻¹ᵁ overlap V (i,j) ≤ f ⁻¹ᵁ g ⁻¹ᵁ overlap V (i,j) by
        rw [← Scheme.Hom.comp_preimage,e]) (s (i,j)) = A.coef i j) :
    ∃ L : LineBundle Y, Nonempty ((modulePullback f).obj L.val ≅ M) := by
  subst p
  let C := toLineCocycle V g s h
  refine ⟨⟨C.sheaf, C.isLineBundle (preCover V cov g)⟩, ?_⟩
  apply Frames.iso ((glued C).pull f) A (preCover V cov (f ≫ g))
  funext i j
  rw [Frames.pull_coef, gluedCoef]
  have hh := he i j
  rw [Scheme.Hom.appLE] at hh
  change (f.app _ ≫ X.presheaf.map (𝟙 _)) (s (i,j)) = _ at hh
  rw [X.presheaf.map_id, Category.comp_id] at hh
  exact hh

theorem descent : Specs.GeoVolumeTwo.MODA02.descent.{u} := by
  intro k _ R _ _ X _ _ _ L
  obtain ⟨i,s,V,cov,h⟩ := descendCover R X L
  let A : Frames L.val (pre V ((familyCone R X).π.app i)) :=
    Frames.ofTrivial fun j => (h j).2
  obtain ⟨j,t,hfg,he,ht⟩ := familyCocycle X V (fun a => (h a).1) _ (fromFrames V _ A)
  exact ⟨stage k R j.left.unop, hfg, realize V cov _ _ _ ((familyCone R X).w j.hom)
    A t ht (fun a b => he (a,b))⟩

open private unitHom_ext_top pullbackSection_map from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private homEquiv_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

/-- A global function acts on every module, compatibly with restriction. -/
def scale (M : X.Modules) (r : Γ(X,⊤)) : M ⟶ M where
  val := {
    app W := ModuleCat.ofHom {
      toFun := fun s => restrictRing (V := W.unop) le_top r • s
      map_add' := fun _ _ => smul_add _ _ _
      map_smul' := fun a s => smul_comm (restrictRing (V := W.unop) le_top r) (show Γ(X,W.unop) from a) (show Γ(M,W.unop) from s) }
    naturality := by
      intro W V v
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      change restrictRing (V := V.unop) le_top r • restrictModule v.unop.le s =
        restrictModule v.unop.le (restrictRing (V := W.unop) le_top r • s)
      rw [restrictModule_smul, restrictRing_comp] }

lemma scale_app (M : X.Modules) (r : Γ(X,⊤)) (W : X.Opens) (s : Γ(M,W)) :
    (scale M r).app W s = restrictRing (V := W) le_top r • s := rfl

lemma scale_natural (a : M ⟶ N) (r : Γ(X,⊤)) : scale M r ≫ a = a ≫ scale N r := by
  apply Scheme.Modules.hom_ext
  intro W
  apply ConcreteCategory.hom_ext
  intro s
  exact a.app_smul (restrictRing le_top r) s

lemma scale_pull (f : Y ⟶ X) (M : X.Modules) (r : Γ(X,⊤)) :
    (modulePullback f).map (scale M r) = scale ((modulePullback f).obj M) (f.appTop r) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  apply Scheme.Modules.hom_ext
  intro W
  apply ConcreteCategory.hom_ext
  intro s
  unfold modulePullback
  rw [homEquiv_app, homEquiv_app, pullbackSection_map, scale_app, scale_app]
  have e : f.app W (restrictRing le_top r) =
      restrictRing (V := f ⁻¹ᵁ W) le_top (f.appTop r) := by
    exact congr($(f.naturality (homOfLE (show W ≤ ⊤ from le_top)).op) r)
  rw [← e]
  exact ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app_smul _ _

lemma scale_cancel (M : X.Modules) (r s : Γ(X,⊤)) (h : s*r = 1) :
    scale M r ≫ scale M s = 𝟙 _ := by
  apply Scheme.Modules.hom_ext
  intro W
  apply ConcreteCategory.hom_ext
  intro x
  change restrictRing (V := W) le_top s • restrictRing (V := W) le_top r • x = x
  rw [← mul_smul, ← restrictRing_mul, h]
  unfold restrictRing
  rw [map_one, one_smul]

lemma unitScale (a : unit X ⟶ unit X) :
    scale (unit X) (a.app ⊤ (1 : Γ(X,⊤))) = a := by
  apply unitHom_ext_top
  let r : Γ(X,⊤) := a.app ⊤ (1 : Γ(X,⊤))
  change X.presheaf.map (𝟙 _) r * 1 = r
  rw [X.presheaf.map_id, mul_one]
  rfl

def scalar (a : unit X ⟶ unit X) : Γ(X,⊤) := a.app ⊤ (1 : Γ(X,⊤))

lemma scalar_mul (a : unit X ≅ unit X) : scalar a.hom * scalar a.inv = 1 := by
  have e := a.inv.app_smul (scalar a.hom) (show Γ(unit X,⊤) from (1 : Γ(X,⊤)))
  change a.inv.app ⊤ (show Γ(X,⊤) from scalar a.hom * 1) = scalar a.hom * scalar a.inv at e
  rw [← e, mul_one]
  exact congr($(a.hom_inv_id).app ⊤ (1 : Γ(X,⊤)))

def liftScalar (M : X.Modules) (q : X ⟶ Y) (a : unit Y ≅ unit Y) : M ≅ M where
  hom := scale M (q.appTop (scalar a.hom))
  inv := scale M (q.appTop (scalar a.inv))
  hom_inv_id := scale_cancel _ _ _ (by rw [← map_mul, (show scalar a.inv * scalar a.hom = 1 from scalar_mul a.symm), map_one])
  inv_hom_id := scale_cancel _ _ _ (by rw [← map_mul, scalar_mul a, map_one])

lemma adjust (p : Y ⟶ X) (q : X ⟶ Y) (h : p ≫ q = 𝟙 Y)
    (e : M ≅ N) (t : (modulePullback p).obj N ≅ unit Y)
    (s : (modulePullback p).obj M ≅ unit Y) :
    ∃ e' : M ≅ N, (modulePullback p).map e'.hom ≫ t.hom = s.hom := by
  let b := (modulePullback p).mapIso e ≪≫ t
  let a := b.symm ≪≫ s
  refine ⟨liftScalar M q a ≪≫ e, ?_⟩
  change (modulePullback p).map (scale M (q.appTop (scalar a.hom)) ≫ e.hom) ≫ _ = _
  rw [Functor.map_comp, Category.assoc, scale_pull]
  have er : p.appTop (q.appTop (scalar a.hom)) = scalar a.hom := by
    change (p ≫ q).appTop _ = _
    rw [h]
    rfl
  rw [er]
  change scale _ (scalar a.hom) ≫ b.hom = _
  rw [scale_natural, scalar, unitScale]
  exact b.hom_inv_id_assoc s.hom

open SchemeFoundations.LineBundles (pullbackPic pullbackPicClass_comp pullbackPicClass_id
  pullbackLineBundle trivialLineBundle pullbackUnitIso)

lemma pb_comp (f : X ⟶ Y) (g : Y ⟶ Z) (a : Pic Z) :
    pullbackPic f (pullbackPic g a) = pullbackPic (f ≫ g) a :=
  (pullbackPicClass_comp f g a).symm

lemma class_iff (L K : LineBundle X) :
    picClass L = picClass K ↔ Nonempty (L.val ≅ K.val) :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

/-- Normalize a descended class along the section. Its correction term
vanishes after base change because the original restriction is trivial. -/
lemma normalize {S T : Scheme.{u}} (f : X ⟶ Y) (g : S ⟶ T)
    (p : S ⟶ X) (q : X ⟶ S) (p₀ : T ⟶ Y) (q₀ : Y ⟶ T)
    (hp₀ : p₀ ≫ q₀ = 𝟙 T) (h₁ : p ≫ f = g ≫ p₀) (h₂ : f ≫ q₀ = q ≫ g)
    (L : LineBundle X) (K : LineBundle Y)
    (e : (modulePullback f).obj K.val ≅ L.val)
    (t : (modulePullback p).obj L.val ≅ unit S) :
    ∃ A : LineBundle Y, Nonempty ((modulePullback f).obj A.val ≅ L.val) ∧
      Nonempty ((modulePullback p₀).obj A.val ≅ unit T) := by
  have he : pullbackPic f (picClass K) = picClass L :=
    (class_iff (pullbackLineBundle f K) L).mpr ⟨e⟩
  have ht : pullbackPic p (picClass L) = 1 :=
    (class_iff (pullbackLineBundle p L) (trivialLineBundle S)).mpr ⟨t⟩
  let b := pullbackPic p₀ (picClass K)
  have hb : pullbackPic g b = 1 := by
    unfold b
    rw [pb_comp, ← h₁, ← pb_comp, he, ht]
  obtain ⟨A,hA⟩ := Quotient.exists_rep (picClass K / pullbackPic q₀ b)
  change picClass A = _ at hA
  refine ⟨A, (class_iff (pullbackLineBundle f A) L).mp ?_,
    (class_iff (pullbackLineBundle p₀ A) (trivialLineBundle T)).mp ?_⟩
  · change pullbackPic f (picClass A) = picClass L
    rw [hA, map_div, he, pb_comp, h₂, ← pb_comp, hb, map_one, div_one]
  · change pullbackPic p₀ (picClass A) = 1
    rw [hA, map_div, pb_comp, hp₀, show pullbackPic (𝟙 T) b = b from pullbackPicClass_id T b]
    exact div_self' b

theorem pointedDescent : Specs.GeoVolumeTwo.MODA02.pointedDescent.{u} := by
  intro k _ R _ _ X _ _ _ p hp L t
  obtain ⟨A,hA,K,⟨e⟩⟩ := descent k R X L
  let q := pullback.snd X.hom (baseMap (k := k) R)
  let q₀ := pullback.snd X.hom (baseMap (k := k) A)
  have hq : point X p hp R ≫ q = 𝟙 _ := by simp [point,q]
  have hq₀ : point X p hp A ≫ q₀ = 𝟙 _ := by simp [point,q₀]
  have hchange : change X A ≫ q₀ = q ≫ inclusion A := by simp [change,q,q₀]
  obtain ⟨M,⟨u⟩,⟨s⟩⟩ := normalize (change X A) (inclusion A) (point X p hp R) q
    (point X p hp A) q₀ hq₀ (square X A p hp) hchange L K e t
  let d := compare X A p hp M.val ≪≫ (modulePullback (inclusion A)).mapIso s ≪≫
    pullbackUnitIso (inclusion A)
  obtain ⟨v,hv⟩ := adjust (point X p hp R) q hq u t d
  exact ⟨A,hA,M,v,s,hv⟩

end GeoVolumeTwo.MODA02
