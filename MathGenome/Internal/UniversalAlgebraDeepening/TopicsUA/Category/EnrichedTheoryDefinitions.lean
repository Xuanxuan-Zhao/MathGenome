import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonad
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedTheoryDefinitions
import Batteries.Tactic.OpenPrivate

/-! Lawvere theories and their strict enriched models on fixed arity labels. -/

noncomputable section

namespace TopicsUA

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category MonoidalCategory
open BraidedCategory Opposite
open scoped MonoidalClosed

set_option backward.isDefEq.respectTransparency false

universe w v i a k

abbrev ArityLabel := EnrichedTheorySpec.Label
abbrev LawvereTheory := @EnrichedTheorySpec.Lawvere.{w,v,i,a}
abbrev CovariantTheory := @EnrichedTheorySpec.Covariant.{w,v,i,a}
abbrev LawvereModel := @EnrichedTheorySpec.Model.{w,v,i,a}
abbrev enrichedArityNerve := @EnrichedTheorySpec.nerve.{w,v,i,a,k}

namespace LawvereTheory

open EnrichedTheorySpec
open EnrichedTheorySpec.Extension

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {A : Type a} [EnrichedCategory V A] {Φ : WeightClass.{w,v,i} V}

abbrev theoryCategory (E : LawvereTheory (A := A) Φ) := E.L
abbrev arities (E : LawvereTheory (A := A) Φ) := E.lawvereArity

/-- Package a limit-preserving arity functor on the fixed theory labels. -/
def ofArityFunctor (L : EnrichedCategory V (ArityLabel A)ᵒᵖ)
    (E : @EnrichedFunctor V _ _ Aᵒᵖ _ (ArityLabel A)ᵒᵖ L)
    (hl : letI := L; ∀ a, E.obj a = opLabelEquiv A a)
    (hE : @WeightClass.Continuous V _ _ _ Aᵒᵖ _ (ArityLabel A)ᵒᵖ L Φ E) :
    LawvereTheory (A := A) Φ :=
  ⟨⟨L, E, hl⟩, hE⟩

theorem arities_bijective (E : LawvereTheory (A := A) Φ) :
    Function.Bijective E.lawvereArity.obj := by
  let e : Aᵒᵖ ≃ E.L := opLabelEquiv A
  have h : E.lawvereArity.obj = e := funext E.obj.onLabels
  rw [h]
  exact e.bijective

/-- Read a labelled commuting triangle as a functor between its theory categories. -/
def triangle {E E' : LawvereTheory (A := A) Φ} (f : E ⟶ E') :
    EnrichedFunctor V E.L E'.L :=
  f.hom.functor

theorem triangle_commutes {E E' : LawvereTheory (A := A) Φ} (f : E ⟶ E') :
    E.lawvereArity.comp V (triangle f) = E'.lawvereArity :=
  f.hom.commutes

/-- Restriction of models reverses the direction of a theory morphism. -/
def restrict {E E' : LawvereTheory (A := A) Φ} (f : E ⟶ E') :
    LawvereModel E' ⥤ LawvereModel E where
  obj M := ⟨(precompose (triangle f)).obj M.obj, by
    change WeightClass.Continuous Φ (E.lawvereArity.comp V
      ((triangle f).comp V M.obj.toEnrichedFunctor))
    rw [← enriched_assoc, triangle_commutes]
    exact M.property⟩
  map g := ObjectProperty.homMk ((precompose (triangle f)).map g.hom)
  map_id M := by
    apply ObjectProperty.hom_ext
    exact (precompose (triangle f)).map_id M.obj
  map_comp g h := by
    apply ObjectProperty.hom_ext
    exact (precompose (triangle f)).map_comp g.hom h.hom

private theorem strictHom_heq {S : Type*} [EnrichedCategory V S]
    {F G F' G' : StrictEnrichedFunctor V S V} (hF : F = F') (hG : G = G')
    {f : F ⟶ G} {g : F' ⟶ G'}
    (h : ∀ x, HEq (f.app x) (g.app x)) : HEq f g := by
  subst hF
  subst hG
  exact heq_of_eq (StrictNatTrans.ext (funext fun x ↦ eq_of_heq (h x)))

private theorem modelObj_ext {E : LawvereTheory (A := A) Φ} {M N : LawvereModel E}
    (h : M.obj = N.obj) : M = N := by
  cases M
  cases N
  cases h
  rfl

private theorem modelHom_heq {E : LawvereTheory (A := A) Φ}
    {M N M' N' : LawvereModel E} (hM : M = M') (hN : N = N')
    {f : M ⟶ N} {g : M' ⟶ N'} (h : ∀ x, HEq (f.hom.app x) (g.hom.app x)) : HEq f g := by
  subst hM
  subst hN
  apply heq_of_eq
  apply ObjectProperty.hom_ext
  exact StrictNatTrans.ext (funext fun x ↦ eq_of_heq (h x))

theorem restrict_id (E : LawvereTheory (A := A) Φ) :
    restrict (𝟙 E) = 𝟭 (LawvereModel E) := by
  have h (M : LawvereModel E) : (restrict (𝟙 E)).obj M = M :=
    modelObj_ext (congrArg StrictEnrichedFunctor.of (enriched_id_comp M.obj.toEnrichedFunctor))
  apply Functor.hext h
  intro M N f
  exact modelHom_heq (h M) (h N) (fun _ ↦ HEq.rfl)

theorem restrict_comp {E E' E'' : LawvereTheory (A := A) Φ} (f : E ⟶ E') (g : E' ⟶ E'') :
    restrict (f ≫ g) = restrict g ⋙ restrict f := by
  have h (M : LawvereModel E'') :
      (restrict (f ≫ g)).obj M = (restrict g ⋙ restrict f).obj M :=
    modelObj_ext (congrArg StrictEnrichedFunctor.of (enriched_assoc (triangle f) (triangle g)
      M.obj.toEnrichedFunctor))
  apply Functor.hext h
  intro M N u
  exact modelHom_heq (h M) (h N) (fun _ ↦ HEq.rfl)

/-- Pulling back a model along a triangle commutes with its arity restriction. -/
theorem restrict_arities {E E' : LawvereTheory (A := A) Φ} (f : E ⟶ E') :
    restrict f ⋙ restriction E = restriction E' := by
  have h (M : LawvereModel E') :
      (restrict f ⋙ restriction E).obj M = (restriction E').obj M :=
    congrArg StrictEnrichedFunctor.of
      ((enriched_assoc E.lawvereArity (triangle f) M.obj.toEnrichedFunctor).symm.trans
        (congrArg (fun H ↦ H.comp V M.obj.toEnrichedFunctor) (triangle_commutes f)))
  apply Functor.hext h
  intro M N u
  apply strictHom_heq (h M) (h N)
  intro d
  have e := congrArg (fun (H : EnrichedFunctor V Aᵒᵖ E'.L) ↦ H.obj d) (triangle_commutes f)
  exact (show ∀ {x y : E'.L}, x = y → HEq (u.hom.app x) (u.hom.app y) from
    fun e ↦ by cases e; rfl) e

/-- The ordinary model category on any size of label type. -/
abbrev modelRestriction (E : LawvereTheory (A := A) Φ) := restriction E

end LawvereTheory

section OppositeTheories

open EnrichedTheorySpec
open EnrichedTheorySpec.Extension
open WeightedLimitsSpec (sections SectionCone leg IsUniversal IsComparison component doubleOpposite)

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {J : Type i} [EnrichedCategory V J] {C : Type*} [EnrichedCategory V C]

/-- Replacing the target by its double enriched opposite keeps the restricted representable. -/
private theorem sectionsDouble (H : EnrichedFunctor V J Cᵒᵖ) (y : C) :
    sections (doubleOpposite H) (op (op y)) = sections H y := by
  refine EnrichedFunctor.ext V (F := _) (G := _) (fun _ ↦ rfl) ?_
  intro d e
  change (H.map d e ≫ MonoidalClosed.curry (eComp V (op (op (op y)))
    (op (op (H.obj d))) (op (op (H.obj e))))) ≫ 𝟙 _ =
      H.map d e ≫ MonoidalClosed.curry (eComp V (op y) (H.obj d) (H.obj e))
  rw [Category.comp_id, doubleOpposite_comp]

private theorem transport_proj {W S T : EnrichedFunctor V J V} (e : S = T) (d : J) :
    eqToHom (congrArg (NaturalHom.obj W) e) ≫ NaturalHom.π W T d =
      NaturalHom.π W S d ≫ eqToHom (congrArg (fun (F : EnrichedFunctor V J V) ↦ (ihom (W.obj d)).obj (F.obj d)) e) := by
  cases e
  simp

private theorem transport_app {W S T : EnrichedFunctor V J V} (e : S = T)
    (c : StrictNatTrans W S) (d : J) :
    (cast (congrArg (StrictNatTrans W) e) c).app d =
      c.app d ≫ eqToHom (congrArg (fun (F : EnrichedFunctor V J V) ↦ (ihom (W.obj d)).obj (F.obj d)) e) := by
  cases e
  simp

variable {W : EnrichedFunctor V J V} {H : EnrichedFunctor V J Cᵒᵖ} {x : C}

private def toDoubleCone (c : SectionCone W H x) :
    SectionCone W (doubleOpposite H) (op (op x)) :=
  cast (congrArg (StrictNatTrans W) (sectionsDouble H x).symm) c

private def fromDoubleCone (c : SectionCone W (doubleOpposite H) (op (op x))) :
    SectionCone W H x :=
  cast (congrArg (StrictNatTrans W) (sectionsDouble H x)) c

private theorem toDoubleCone_leg (c : SectionCone W H x) (d : J) :
    leg (toDoubleCone c) d = leg c d := by
  unfold leg toDoubleCone
  rw [transport_app (sectionsDouble H x).symm c d]
  have h : eqToHom (congrArg (fun (F : EnrichedFunctor V J V) ↦ (ihom (W.obj d)).obj (F.obj d))
      (sectionsDouble H x).symm) = 𝟙 _ := rfl
  rw [h]
  exact congrArg MonoidalClosed.uncurry' (Category.comp_id (c.app d))

private theorem fromDoubleCone_leg (c : SectionCone W (doubleOpposite H) (op (op x))) (d : J) :
    leg (fromDoubleCone c) d = leg c d := by
  unfold leg fromDoubleCone
  rw [transport_app (sectionsDouble H x) c d]
  have h : eqToHom (congrArg (fun (F : EnrichedFunctor V J V) ↦ (ihom (W.obj d)).obj (F.obj d))
      (sectionsDouble H x)) = 𝟙 _ := rfl
  rw [h]
  exact congrArg MonoidalClosed.uncurry' (Category.comp_id (c.app d))

private theorem universal_double_iff {c : SectionCone W H x}
    {c' : SectionCone W (doubleOpposite H) (op (op x))}
    (hleg : ∀ d, leg c' d = leg c d) : IsUniversal c' ↔ IsUniversal c := by
  constructor
  · intro h y
    obtain ⟨f, hf, hi⟩ := h (op (op y))
    let e := sectionsDouble H y
    refine ⟨f ≫ eqToHom (congrArg (NaturalHom.obj W) e), ?_, inferInstance⟩
    intro d
    change (f ≫ eqToHom (congrArg (NaturalHom.obj W) e)) ≫ NaturalHom.π W (sections H y) d =
      component c y d
    rw [Category.assoc, transport_proj e d]
    have hzero : eqToHom (congrArg (fun (F : EnrichedFunctor V J V) ↦ (ihom (W.obj d)).obj (F.obj d)) e) = 𝟙 _ := rfl
    rw [hzero]
    change f ≫ (NaturalHom.π W (sections (doubleOpposite H) (op (op y))) d ≫ 𝟙 _) =
      component c y d
    rw [Category.comp_id]
    have hc := hf d
    change f ≫ NaturalHom.π W (sections (doubleOpposite H) (op (op y))) d =
      MonoidalClosed.curry (leg c' d ▷ _ ≫ eComp V (op (op (H.obj d).unop))
        (op (op x)) (op (op y))) at hc
    rw [doubleOpposite_comp, hleg] at hc
    exact hc
  · intro h y
    obtain ⟨f, hf, hi⟩ := h y.unop.unop
    let e := (sectionsDouble H y.unop.unop).symm
    refine ⟨f ≫ eqToHom (congrArg (NaturalHom.obj W) e), ?_, inferInstance⟩
    intro d
    change (f ≫ eqToHom (congrArg (NaturalHom.obj W) e)) ≫
      NaturalHom.π W (sections (doubleOpposite H) y) d = component c' y d
    rw [Category.assoc, transport_proj e d]
    have hzero : eqToHom (congrArg (fun (F : EnrichedFunctor V J V) ↦ (ihom (W.obj d)).obj (F.obj d)) e) = 𝟙 _ := rfl
    rw [hzero]
    change f ≫ (NaturalHom.π W (sections H y.unop.unop) d ≫ 𝟙 _) =
      MonoidalClosed.curry (leg c' d ▷ _ ≫ eComp V (op (op (H.obj d).unop))
        (op (op x)) (op (op y.unop.unop)))
    rw [Category.comp_id]
    rw [doubleOpposite_comp, hleg]
    exact hf d

variable {A : Type a} [EnrichedCategory V A] (Φ : WeightClass.{w,v,i} V)

/-- The dual functor on A preserves the actual weighted arity colimits exactly when
the theory functor on the opposite arities preserves the corresponding limits. -/
theorem dualArity_preserves (E : Extension (V := V) (opLabelEquiv A)) :
    letI := E.enrichment
    WeightClass.Continuous Φ E.arities ↔ WeightClass.Cocontinuous Φ (dualArity E) := by
  let _ := E.enrichment
  constructor
  · intro h D _ U hU H x c hc
    obtain ⟨d, hd, hleg⟩ := h U hU H (op x) (toDoubleCone c)
      ((universal_double_iff (toDoubleCone_leg c)).mpr hc)
    exact ⟨d, hd, fun a ↦ (hleg a).trans (congrArg (· ≫ _) (toDoubleCone_leg c a))⟩
  · intro h D _ U hU H x c hc
    obtain ⟨d, hd, hleg⟩ := h U hU H x.unop (fromDoubleCone c)
      ((universal_double_iff (fun a ↦ (fromDoubleCone_leg c a).symm)).mp hc)
    exact ⟨d, hd, fun a ↦ (hleg a).trans (congrArg (· ≫ _) (fromDoubleCone_leg c a))⟩

/-- Reversing internal arrows leaves the direction of a commuting theory triangle unchanged. -/
def lawvereCovariantEquivalence :
    LawvereTheory (A := A) Φ ≌ CovariantTheory (A := A) Φ where
  functor :=
    { obj E := ⟨E.obj, (dualArity_preserves Φ E.obj).mp E.property⟩
      map f := ⟨f.hom⟩ }
  inverse :=
    { obj E := ⟨E.obj, (dualArity_preserves Φ E.obj).mpr E.property⟩
      map f := ⟨f.hom⟩ }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)

@[instance_reducible]
private def reverseEnrichment {T : Type*} (Q : EnrichedCategory V Tᵒᵖ) :
    EnrichedCategory V T :=
  letI := Q
  { Hom x y := op (op x) ⟶[V] op (op y)
    id x := eId V (op (op x))
    comp x y z := eComp V (op (op x)) (op (op y)) (op (op z))
    id_comp x y := e_id_comp V (op (op x)) (op (op y))
    comp_id x y := e_comp_id V (op (op x)) (op (op y))
    assoc x y z t := e_assoc V (op (op x)) (op (op y)) (op (op z)) (op (op t)) }

omit [EnrichedBase.{w,v,i} V] in
private theorem enrichment_ext {T : Type*} {P Q : EnrichedCategory V T}
    (h : P.Hom = Q.Hom) (hi : HEq P.id Q.id) (hc : HEq P.comp Q.comp) : P = Q := by
  cases P
  cases Q
  cases h
  cases eq_of_heq hi
  cases eq_of_heq hc
  rfl

private theorem opposite_reverseEnrichment {T : Type*} (Q : EnrichedCategory V Tᵒᵖ) :
    @EnrichedCategory.opposite V _ _ _ T (reverseEnrichment Q) = Q := by
  let _ := Q
  refine enrichment_ext (P := _) (Q := Q) rfl HEq.rfl ?_
  apply heq_of_eq
  funext x y z
  change eComp V (op (op x)) (op (op y)) (op (op z)) = eComp V x y z
  exact doubleOpposite_comp x y z

private def extensionOfCovariant (Q : EnrichedCategory V (Label A)ᵒᵖᵒᵖ)
    (j : @EnrichedFunctor V _ _ A _ (Label A)ᵒᵖᵒᵖ Q)
    (h : letI := Q; ∀ a, j.obj a = op (op ⟨a⟩)) : Extension (V := V) (opLabelEquiv A) :=
  letI := Q
  letI L := reverseEnrichment Q
  { enrichment := L
    arities :=
      { obj a := (j.obj a.unop).unop
        map a b := j.map b.unop a.unop
        map_id a := j.map_id a.unop
        map_comp a b c := (WeightedLimitsSpec.opposite j).map_comp a b c }
    onLabels a := congrArg unop (h a.unop) }

omit [EnrichedBase.{w,v,i} V] in
private theorem enrichedFunctor_heq {S T : Type*} [EnrichedCategory V S]
    {P Q : EnrichedCategory V T} (e : P = Q)
    {f : @EnrichedFunctor V _ _ S _ T P} {g : @EnrichedFunctor V _ _ S _ T Q}
    (hobj : @EnrichedFunctor.obj V _ _ S _ T P f = @EnrichedFunctor.obj V _ _ S _ T Q g)
    (hmap : ∀ x y, HEq (@EnrichedFunctor.map V _ _ S _ T P f x y)
      (@EnrichedFunctor.map V _ _ S _ T Q g x y)) : HEq f g := by
  cases e
  cases f
  cases g
  cases hobj
  exact heq_of_eq (by congr; exact funext fun x ↦ funext fun y ↦ eq_of_heq (hmap x y))

private theorem dualArity_extensionOfCovariant (Q : EnrichedCategory V (Label A)ᵒᵖᵒᵖ)
    (j : @EnrichedFunctor V _ _ A _ (Label A)ᵒᵖᵒᵖ Q)
    (h : letI := Q; ∀ a, j.obj a = op (op ⟨a⟩)) :
    HEq (dualArity (extensionOfCovariant Q j h)) j := by
  refine enrichedFunctor_heq (opposite_reverseEnrichment Q) rfl ?_
  intro x y
  rfl

private theorem cocontinuous_heq {T : Type*} {P Q : EnrichedCategory V T}
    (e : P = Q) {f : @EnrichedFunctor V _ _ A _ T P} {g : @EnrichedFunctor V _ _ A _ T Q}
    (h : HEq f g) :
    @WeightClass.Cocontinuous V _ _ _ A _ T P Φ f ↔ @WeightClass.Cocontinuous V _ _ _ A _ T Q Φ g := by
  cases e
  cases eq_of_heq h
  rfl

/-- Package an arbitrary covariant labelled arity functor which preserves the arity colimits. -/
def CovariantTheory.ofArityFunctor (Q : EnrichedCategory V (Label A)ᵒᵖᵒᵖ)
    (j : @EnrichedFunctor V _ _ A _ (Label A)ᵒᵖᵒᵖ Q)
    (hl : letI := Q; ∀ a, j.obj a = op (op ⟨a⟩))
    (h : @WeightClass.Cocontinuous V _ _ _ A _ _ Q Φ j) : CovariantTheory (A := A) Φ :=
  ⟨extensionOfCovariant Q j hl, (cocontinuous_heq Φ (opposite_reverseEnrichment Q)
    (dualArity_extensionOfCovariant Q j hl)).mpr h⟩

theorem CovariantTheory.ofArityFunctor_arity (Q : EnrichedCategory V (Label A)ᵒᵖᵒᵖ)
    (j : @EnrichedFunctor V _ _ A _ (Label A)ᵒᵖᵒᵖ Q)
    (hl : letI := Q; ∀ a, j.obj a = op (op ⟨a⟩))
    (h : @WeightClass.Cocontinuous V _ _ _ A _ _ Q Φ j) :
    HEq (CovariantTheory.ofArityFunctor Φ Q j hl h).covariantArity j :=
  dualArity_extensionOfCovariant Q j hl

/-- The reversed theory functor has one object for each arity label. -/
theorem covariantArity_bijective (j : CovariantTheory (A := A) Φ) :
    Function.Bijective j.covariantArity.obj := by
  let e : A ≃ j.B :=
    ⟨fun a ↦ op (op ⟨a⟩), fun b ↦ b.unop.unop.arity, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h : j.covariantArity.obj = e := funext fun a ↦ congrArg op (j.obj.onLabels (op a))
  rw [h]
  exact e.bijective

/-- Read a triangle as an enriched functor in the covariant presentation. -/
def covariantTriangle {B B' : CovariantTheory (A := A) Φ} (f : B ⟶ B') :
    EnrichedFunctor V B.B B'.B := by
  let E := (lawvereCovariantEquivalence Φ).inverse.obj B
  let E' := (lawvereCovariantEquivalence Φ).inverse.obj B'
  change EnrichedFunctor V E.Lᵒᵖ E'.Lᵒᵖ
  exact WeightedLimitsSpec.opposite
    (LawvereTheory.triangle ((lawvereCovariantEquivalence Φ).inverse.map f))

theorem covariantTriangle_commutes {B B' : CovariantTheory (A := A) Φ} (f : B ⟶ B') :
    B.covariantArity.comp V (covariantTriangle Φ f) = B'.covariantArity := by
  let q := (lawvereCovariantEquivalence Φ).inverse.map f
  let E := (lawvereCovariantEquivalence Φ).inverse.obj B
  let E' := (lawvereCovariantEquivalence Φ).inverse.obj B'
  let p := LawvereTheory.triangle q
  have h (H : EnrichedFunctor V Aᵒᵖ E.L) :
      onOriginalSource (WeightedLimitsSpec.opposite (H.comp V p)) =
        (onOriginalSource (WeightedLimitsSpec.opposite H)).comp V (WeightedLimitsSpec.opposite p) := by
    refine EnrichedFunctor.ext V (F := _) (G := _) (fun _ ↦ rfl) ?_
    intro a b
    change (H.map (op b) (op a) ≫ p.map _ _) ≫ 𝟙 _ = H.map (op b) (op a) ≫ p.map _ _
    rw [Category.comp_id]
  change (onOriginalSource (WeightedLimitsSpec.opposite E.lawvereArity)).comp V
    (WeightedLimitsSpec.opposite p) = onOriginalSource (WeightedLimitsSpec.opposite E'.lawvereArity)
  exact (h E.lawvereArity).symm.trans
    (congrArg (fun (H : EnrichedFunctor V Aᵒᵖ E'.L) ↦
      onOriginalSource (WeightedLimitsSpec.opposite H)) (LawvereTheory.triangle_commutes q))

/-- In the covariant presentation models are presheaves on B, using the same arity test. -/
abbrev CovariantModel (B : CovariantTheory (A := A) Φ) :=
  LawvereModel ((lawvereCovariantEquivalence Φ).inverse.obj B)

private def onDoubleSource {S T : Type*} [EnrichedCategory V S] [EnrichedCategory V T]
    (F : EnrichedFunctor V S T) : EnrichedFunctor V Sᵒᵖᵒᵖ T where
  obj x := F.obj x.unop.unop
  map x y := F.map x.unop.unop y.unop.unop
  map_id x := F.map_id x.unop.unop
  map_comp x y z := by
    change eComp V (op (op x.unop.unop)) (op (op y.unop.unop)) (op (op z.unop.unop)) ≫
      F.map x.unop.unop z.unop.unop = _
    rw [doubleOpposite_comp]
    exact F.map_comp x.unop.unop y.unop.unop z.unop.unop

/-- In the covariant orientation a model is a presheaf on the theory category B. -/
def covariantModelPresheaf {B : CovariantTheory (A := A) Φ} (M : CovariantModel Φ B) :
    EnrichedFunctor V B.Bᵒᵖ V := by
  let E := (lawvereCovariantEquivalence Φ).inverse.obj B
  change EnrichedFunctor V E.Lᵒᵖᵒᵖ V
  exact onDoubleSource (modelFunctor M)

theorem covariantModelPresheaf_continuous {B : CovariantTheory (A := A) Φ} (M : CovariantModel Φ B) :
    WeightClass.Continuous Φ ((WeightedLimitsSpec.opposite B.covariantArity).comp V
      (covariantModelPresheaf Φ M)) :=
  M.property

/-- A presheaf passing the covariant arity test gives a model with the same labelled values. -/
def covariantModelOfPresheaf {B : CovariantTheory (A := A) Φ}
    (P : EnrichedFunctor V B.Bᵒᵖ V)
    (h : WeightClass.Continuous Φ ((WeightedLimitsSpec.opposite B.covariantArity).comp V P)) :
    CovariantModel Φ B := by
  let E := (lawvereCovariantEquivalence Φ).inverse.obj B
  let p : EnrichedFunctor V E.Lᵒᵖᵒᵖ V := P
  exact ⟨StrictEnrichedFunctor.of (onOriginalSource p), h⟩

/-- Strict model maps retain their components under reversal of the theory presentation. -/
def covariantModelPresheafMap {B : CovariantTheory (A := A) Φ} {M N : CovariantModel Φ B}
    (f : M ⟶ N) :
    StrictNatTrans (covariantModelPresheaf Φ M) (covariantModelPresheaf Φ N) where
  app x := f.hom.app x.unop.unop
  naturality x y := f.hom.naturality x.unop.unop y.unop.unop

/-- The same strict model category in the two presentations. -/
def covariantModelEquivalence (B : CovariantTheory (A := A) Φ) :
    CovariantModel Φ B ≌ CovariantPresheafModel B where
  functor :=
    { obj M := ⟨StrictEnrichedFunctor.of (covariantModelPresheaf Φ M),
        covariantModelPresheaf_continuous Φ M⟩
      map f := ObjectProperty.homMk (covariantModelPresheafMap Φ f)
      map_id _ := by
        apply ObjectProperty.hom_ext
        exact StrictNatTrans.ext rfl
      map_comp _ _ := by
        apply ObjectProperty.hom_ext
        exact StrictNatTrans.ext rfl }
  inverse :=
    { obj M := covariantModelOfPresheaf Φ M.obj.toEnrichedFunctor M.property
      map f := ObjectProperty.homMk
        { app x := f.hom.app (op (op x))
          naturality x y := f.hom.naturality (op (op x)) (op (op y)) }
      map_id _ := by
        apply ObjectProperty.hom_ext
        exact StrictNatTrans.ext rfl
      map_comp _ _ := by
        apply ObjectProperty.hom_ext
        exact StrictNatTrans.ext rfl }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)

def restrictCovariant {B B' : CovariantTheory (A := A) Φ} (f : B ⟶ B') :
    CovariantModel Φ B' ⥤ CovariantModel Φ B :=
  LawvereTheory.restrict ((lawvereCovariantEquivalence Φ).inverse.map f)

end OppositeTheories

section Nerve

open EnrichedTheorySpec.Extension

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {A : Type a} [EnrichedCategory V A] {K : Type k} [EnrichedCategory V K]
  (ι : EnrichedFunctor V A K)

open WeightedLimitsSpec (homFrom homTo opposite uncurry_enriched_comp)

open private TopicsUA.WeightedLimits.representables_natural from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

private theorem nerve_natural (X Y : K) :
    EnrichedNaturalHomSpec.IsNatural (enrichedArityNerve ι X) (enrichedArityNerve ι Y)
      (fun d ↦ (homFrom (ι.obj d.unop)).map X Y) := by
  intro d e
  let J := opposite ι
  change (β_ (X ⟶[V] Y) (d ⟶[V] e)).hom ≫
    ((J.map d e ≫ (homTo X).map (J.obj d) (J.obj e)) ⊗ₘ
      (homFrom (J.obj e).unop).map X Y) ≫ eComp V _ _ _ =
    ((homFrom (J.obj d).unop).map X Y ⊗ₘ (J.map d e ≫ (homTo Y).map (J.obj d) (J.obj e))) ≫
      eComp V _ _ _
  rw [← whiskerRight_comp_tensorHom_assoc, ← braiding_naturality_right_assoc,
    ← whiskerLeft_comp_tensorHom_assoc]
  exact congrArg ((X ⟶[V] Y) ◁ J.map d e ≫ ·)
    (TopicsUA.WeightedLimits.representables_natural (V := V) X Y (J.obj d) (J.obj e))

/-- The arity nerve on ordinary underlying categories, including large arity labels. -/
def arityNerveFunctor : ForgetEnrichment V K ⥤ StrictEnrichedFunctor V Aᵒᵖ V where
  obj X := .of (enrichedArityNerve ι (ForgetEnrichment.to V X))
  map {X Y} f := (StrictNatTrans.equivGraded _ _).symm
    { app d := ForgetEnrichment.homTo V f ≫
        (homFrom (ι.obj d.unop)).map (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)
      naturality d e := by
        have h := nerve_natural ι (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y) d e
        change (β_ (𝟙_ V) (d ⟶[V] e)).hom ≫ _ = _
        have hf := congrArg (fun g ↦
          ForgetEnrichment.homTo V f ▷ (d ⟶[V] e) ≫ g) h
        simpa only [comp_whiskerRight_assoc, Category.assoc, braiding_naturality_left_assoc,
          whiskerLeft_comp_tensorHom_assoc, whiskerRight_comp_tensorHom_assoc] using hf }
  map_id X := by
    apply StrictNatTrans.ext
    funext d
    let H := homFrom (V := V) (ι.obj d.unop)
    let x := ForgetEnrichment.to V X
    change ForgetEnrichment.homTo V (𝟙 X) ≫ H.map x x = eId V (H.obj x)
    exact congrArg (· ≫ H.map x x) (ForgetEnrichment.homTo_id V X) |>.trans (H.map_id x)
  map_comp {X Y Z} f g := by
    apply StrictNatTrans.ext
    funext d
    let H := homFrom (V := V) (ι.obj d.unop)
    let x := ForgetEnrichment.to V X
    let y := ForgetEnrichment.to V Y
    let z := ForgetEnrichment.to V Z
    change ForgetEnrichment.homTo V (f ≫ g) ≫ H.map x z =
      (λ_ (𝟙_ V)).inv ≫ ((ForgetEnrichment.homTo V f ≫ H.map x y) ⊗ₘ
        (ForgetEnrichment.homTo V g ≫ H.map y z)) ≫ eComp V _ _ _
    simp only [ForgetEnrichment.homTo_comp, Category.assoc]
    have h := H.map_comp x y z
    change (λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ ForgetEnrichment.homTo V g) ≫
      eComp V x y z ≫ H.map x z = _
    rw [h, tensorHom_comp_tensorHom_assoc]

end Nerve

/-- Concrete models with a specified ordinary nerve functor. -/
abbrev ConcreteModel := @EnrichedTheorySpec.Concrete.{w,v,i,a,k}

/-- Concrete models include a carrier and an isomorphism to its arity nerve. -/
abbrev ConcreteLawvereModel {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [EnrichedBase.{w,v,i} V] {A : Type a} [EnrichedCategory V A] {K : Type k}
    [EnrichedCategory V K] {Φ : WeightClass.{w,v,i} V}
    (E : LawvereTheory (A := A) Φ) (ι : EnrichedFunctor V A K) :=
  ConcreteModel E (arityNerveFunctor ι)

namespace ConcreteLawvereModel

open EnrichedTheorySpec

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {A : Type a} [EnrichedCategory V A] {K : Type k} [EnrichedCategory V K]
  {Φ : WeightClass.{w,v,i} V} {E E' : LawvereTheory (A := A) Φ}

/-- Construct a concrete presentation from its model, carrier, and chosen nerve isomorphism. -/
def ofIso {ι : EnrichedFunctor V A K} (M : LawvereModel E) (X : K)
    (e : (restriction E).obj M ≅ StrictEnrichedFunctor.of (enrichedArityNerve ι X)) :
    ConcreteLawvereModel E ι :=
  ⟨⟨M, ForgetEnrichment.of V X, e.hom⟩, inferInstance⟩

def model (ι : EnrichedFunctor V A K) : ConcreteLawvereModel E ι ⥤ LawvereModel E where
  obj X := X.obj.left
  map f := f.hom.left

def carrier (ι : EnrichedFunctor V A K) : ConcreteLawvereModel E ι ⥤ ForgetEnrichment V K where
  obj X := X.obj.right
  map f := f.hom.right

def comparison {ι : EnrichedFunctor V A K} (X : ConcreteLawvereModel E ι) :
    (restriction E).obj X.obj.left ≅ (arityNerveFunctor ι).obj X.obj.right := by
  haveI : IsIso X.obj.hom := X.property
  exact asIso X.obj.hom

/-- Pull back a concrete model along a triangle and keep its chosen carrier. -/
def restrict (f : E ⟶ E') (ι : EnrichedFunctor V A K) :
    ConcreteLawvereModel E' ι ⥤ ConcreteLawvereModel E ι := by
  let R := LawvereTheory.restrict f
  let h := LawvereTheory.restrict_arities f
  let N := arityNerveFunctor ι
  let F := Comma.mapLeft N (eqToHom h) ⋙ Comma.preLeft R (restriction E) N
  refine
    { obj := fun X ↦ ⟨F.obj X.obj, ?_⟩
      map := fun g ↦ ObjectProperty.homMk (F.map g.hom)
      map_id := fun X ↦ by
        apply ObjectProperty.hom_ext
        exact F.map_id X.obj
      map_comp := fun g k ↦ by
        apply ObjectProperty.hom_ext
        exact F.map_comp g.hom k.hom }
  have : IsIso X.obj.hom := X.property
  change IsIso ((eqToHom h).app X.obj.left ≫ X.obj.hom)
  infer_instance

@[simp] theorem restrict_carrier (f : E ⟶ E') (ι : EnrichedFunctor V A K) :
    restrict f ι ⋙ carrier (E := E) ι = carrier (E := E') ι := rfl

end ConcreteLawvereModel

/-- The property cutting out accessible monads inside all enriched monads. -/
abbrev IsAccessibleMonad := @EnrichedTheorySpec.accessibleMonad

/-- The full subcategory of enriched monads with accessible underlying endofunctor. -/
abbrev AccessibleEnrichedMonad {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [EnrichedBase.{w,v,i} V] (Φ : WeightClass.{w,v,i} V)
    (K : Type k) [EnrichedCategory V K] :=
  (show ObjectProperty (EnrichedMonad V K) from IsAccessibleMonad Φ).FullSubcategory

section EnrichedPrecomposition

open EnrichedTheorySpec

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {S T : Type i} [EnrichedCategory V S] [EnrichedCategory V T]
  (H : EnrichedFunctor V S T)

private def precompositionMap (M P : StrictEnrichedFunctor V T V) :
    (M ⟶[V] P) ⟶ ((precompose H).obj M ⟶[V] (precompose H).obj P) :=
  NaturalHom.lift (fun d ↦ NaturalHom.π M.toEnrichedFunctor P.toEnrichedFunctor (H.obj d)) (by
    intro d e
    have h := NaturalHom.naturality M.toEnrichedFunctor P.toEnrichedFunctor (H.obj d) (H.obj e)
    let Z := NaturalHom.obj M.toEnrichedFunctor P.toEnrichedFunctor
    have hh := congrArg (fun f ↦ Z ◁ H.map d e ≫ f) h
    change (β_ Z (d ⟶[V] e)).hom ≫
      ((H.map d e ≫ M.toEnrichedFunctor.map _ _) ⊗ₘ
        NaturalHom.π M.toEnrichedFunctor P.toEnrichedFunctor (H.obj e)) ≫ eComp V _ _ _ =
      (NaturalHom.π M.toEnrichedFunctor P.toEnrichedFunctor (H.obj d) ⊗ₘ
        (H.map d e ≫ P.toEnrichedFunctor.map _ _)) ≫ eComp V _ _ _
    dsimp only [Z] at hh ⊢
    simpa only [Category.assoc, braiding_naturality_right_assoc,
      whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc] using hh)

@[reassoc]
private theorem precompositionMap_π (M P : StrictEnrichedFunctor V T V) (d : S) :
    precompositionMap H M P ≫ NaturalHom.π ((precompose H).obj M).toEnrichedFunctor
      ((precompose H).obj P).toEnrichedFunctor d =
    NaturalHom.π M.toEnrichedFunctor P.toEnrichedFunctor (H.obj d) :=
  NaturalHom.lift_π _ _ d

/-- Precomposition between small functor categories acts on each natural family by restriction. -/
def precompositionAction : HomAction (V := V) (precompose (U := V) H) where
  map := precompositionMap H
  map_id M := by
    apply NaturalHom.hom_ext
    intro d
    simp only [Category.assoc, precompositionMap_π]
    exact (NaturalHom.identity_π M (H.obj d)).trans
      (NaturalHom.identity_π ((precompose H).obj M) d).symm
  map_comp M P Q := by
    apply NaturalHom.hom_ext
    intro d
    change (eComp V M P Q ≫ precompositionMap H M Q) ≫ NaturalHom.π
      ((precompose H).obj M).toEnrichedFunctor ((precompose H).obj Q).toEnrichedFunctor d =
      ((precompositionMap H M P ⊗ₘ precompositionMap H P Q) ≫
        NaturalHom.pointwiseOperations.compose _ _ _) ≫ NaturalHom.π
          ((precompose H).obj M).toEnrichedFunctor ((precompose H).obj Q).toEnrichedFunctor d
    simp only [Category.assoc, NaturalHom.compose_π, tensorHom_comp_tensorHom_assoc,
      precompositionMap_π]
    exact NaturalHom.compose_π M P Q (H.obj d)
  map_unit {M P} f := by
    apply NaturalHom.hom_ext
    intro d
    simp only [Category.assoc, precompositionMap_π]
    change NaturalHom.strictEquiv _ _ f ≫ NaturalHom.π M.toEnrichedFunctor P.toEnrichedFunctor
      (H.obj d) =
      NaturalHom.strictEquiv _ _ ((precompose H).map f) ≫ NaturalHom.π _ _ d
    rw [NaturalHom.strictEquiv_π, NaturalHom.strictEquiv_π]
    rfl

end EnrichedPrecomposition

section SmallModels

open EnrichedTheorySpec

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {A : Type i} [EnrichedCategory V A] {Φ : WeightClass.{w,v,i} V}

instance modelEnrichedOrdinaryCategory (E : LawvereTheory (A := A) Φ) :
    EnrichedOrdinaryCategory V (LawvereModel E) :=
  inferInstanceAs (EnrichedOrdinaryCategory V (ObjectProperty.FullSubcategory _))

variable (E : LawvereTheory (A := A) Φ)

/-- For small labels, the enriched hom between models represents all natural families on L. -/
theorem model_hom (M P : LawvereModel E) :
    (M ⟶[V] P) = NaturalHom.obj (modelFunctor M) (modelFunctor P) := rfl

/-- Enriched restriction of models to the arities. -/
def modelRestrictionAction : HomAction (V := V) (restriction E) :=
  let r := precompositionAction E.lawvereArity
  { map M P := r.map M.obj P.obj
    map_id M := r.map_id M.obj
    map_comp M P Q := r.map_comp M.obj P.obj Q.obj
    map_unit f := r.map_unit f.hom }

/-- Precomposition along a theory triangle is itself enriched on small model categories. -/
def modelReindexAction {E E' : LawvereTheory (A := A) Φ} (f : E ⟶ E') :
    HomAction (V := V) (LawvereTheory.restrict f) :=
  let r := precompositionAction (LawvereTheory.triangle f)
  { map M P := r.map M.obj P.obj
    map_id M := r.map_id M.obj
    map_comp M P Q := r.map_comp M.obj P.obj Q.obj
    map_unit g := r.map_unit g.hom }

variable {K : Type k} [EnrichedCategory V K] (ι : EnrichedFunctor V A K)

/-- On small arities the enriched nerve has the same ordinary arrow map as the large nerve. -/
def arityNerveAction : HomAction (V := V) (arityNerveFunctor ι) where
  map X Y := (WeightedLimits.sectionsFunctor (WeightedLimitsSpec.opposite ι)).map
    (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)
  map_id X := (WeightedLimits.sectionsFunctor (WeightedLimitsSpec.opposite ι)).map_id
    (ForgetEnrichment.to V X)
  map_comp X Y Z := (WeightedLimits.sectionsFunctor (WeightedLimitsSpec.opposite ι)).map_comp
    (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y) (ForgetEnrichment.to V Z)
  map_unit {X Y} f := by
    apply NaturalHom.hom_ext
    intro d
    simp only [Category.assoc]
    change ForgetEnrichment.homTo V f ≫
      (WeightedLimits.sectionsFunctor (WeightedLimitsSpec.opposite ι)).map _ _ ≫
        NaturalHom.π _ _ d =
      NaturalHom.strictEquiv _ _ ((arityNerveFunctor ι).map f) ≫ NaturalHom.π _ _ d
    have h := WeightedLimits.sectionsFunctor_map_π (WeightedLimitsSpec.opposite ι)
      (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y) d
    refine (congrArg (ForgetEnrichment.homTo V f ≫ ·) h).trans ?_
    rw [NaturalHom.strictEquiv_π]
    rfl

end SmallModels

namespace EnrichedConcrete

open EnrichedTheorySpec

section Operations

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  [HasBinaryProducts V] [HasEqualizers V]
  {C K D : Type*} [Category C] [Category K] [Category D]
  [EnrichedOrdinaryCategory V C] [EnrichedOrdinaryCategory V K]
  [EnrichedOrdinaryCategory V D]
  {F : C ⥤ D} {N : K ⥤ D} (f : HomAction (V := V) F) (n : HomAction (V := V) N)

local notation "p₁" => concreteModelProjection f n
local notation "p₂" => concreteCarrierProjection f n

theorem condition (X Y : Comma F N) :
    p₁ X Y ≫ f.map X.left Y.left ≫ eHomWhiskerLeft V (F.obj X.left) Y.hom =
      p₂ X Y ≫ n.map X.right Y.right ≫ eHomWhiskerRight V X.hom (N.obj Y.right) := by
  simpa only [postComparison, preComparison, Category.assoc] using
    equalizer.condition (postComparison f X Y) (preComparison n X Y)

theorem hom_ext {X Y : Comma F N} {W : V} {u v : W ⟶ concreteHom f n X Y}
    (h₁ : u ≫ p₁ X Y = v ≫ p₁ X Y) (h₂ : u ≫ p₂ X Y = v ≫ p₂ X Y) : u = v := by
  apply equalizer.hom_ext
  apply prod.hom_ext
  · simpa only [Category.assoc] using h₁
  · simpa only [Category.assoc] using h₂

/-- The unique lift of a compatible parameterized pair. -/
def lift {X Y : Comma F N} {W : V}
    (u : W ⟶ X.left ⟶[V] Y.left) (v : W ⟶ X.right ⟶[V] Y.right)
    (h : u ≫ f.map X.left Y.left ≫ eHomWhiskerLeft V (F.obj X.left) Y.hom =
      v ≫ n.map X.right Y.right ≫ eHomWhiskerRight V X.hom (N.obj Y.right)) :
    W ⟶ concreteHom f n X Y :=
  equalizer.lift (prod.lift u v) (by simpa only [postComparison, preComparison, Category.assoc,
    prod.lift_fst_assoc, prod.lift_snd_assoc] using h)

@[reassoc (attr := simp)]
theorem lift_model {X Y : Comma F N} {W : V} (u v h) :
    lift f n (X := X) (Y := Y) (W := W) u v h ≫ p₁ X Y = u := by
  simp [lift]

@[reassoc (attr := simp)]
theorem lift_carrier {X Y : Comma F N} {W : V} (u v h) :
    lift f n (X := X) (Y := Y) (W := W) u v h ≫ p₂ X Y = v := by
  simp [lift]

omit [HasBinaryProducts V] [HasEqualizers V] in
private theorem homEquiv_post {X Y Z : D} (u : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv V u ≫ eHomWhiskerLeft V X g = eHomEquiv V (u ≫ g) := by
  rw [eHomWhiskerLeft, eHomEquiv_comp, rightUnitor_inv_naturality_assoc,
    ← tensorHom_def_assoc, unitors_inv_equal]

omit [HasBinaryProducts V] [HasEqualizers V] in
private theorem homEquiv_pre {X Y Z : D} (u : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv V g ≫ eHomWhiskerRight V u Z = eHomEquiv V (u ≫ g) := by
  rw [eHomWhiskerRight, eHomEquiv_comp, leftUnitor_inv_naturality_assoc,
    ← tensorHom_def'_assoc]

/-- An ordinary compatible pair, considered as a unit-shaped map to the equalizer. -/
def unitMap {X Y : Comma F N} (u : X ⟶ Y) : 𝟙_ V ⟶ concreteHom f n X Y :=
  lift f n (eHomEquiv V u.left) (eHomEquiv V u.right) (by
    rw [← Category.assoc, f.map_unit, ← Category.assoc, n.map_unit, homEquiv_post, homEquiv_pre,
      u.w])

/-- Unit-shaped maps to the equalizer recover exactly the ordinary comma morphisms. -/
def homEquiv (X Y : Comma F N) : (X ⟶ Y) ≃ (𝟙_ V ⟶ concreteHom f n X Y) where
  toFun := unitMap f n
  invFun u :=
    { left := (eHomEquiv V).symm (u ≫ p₁ X Y)
      right := (eHomEquiv V).symm (u ≫ p₂ X Y)
      w := by
        apply (eHomEquiv V).injective
        have h := congrArg (fun g ↦ u ≫ g) (condition f n X Y)
        rw [← homEquiv_post, ← homEquiv_pre, ← f.map_unit, ← n.map_unit,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        simpa only [Category.assoc] using h }
  left_inv u := by
    apply CommaMorphism.ext
    · change (eHomEquiv V).symm (unitMap f n u ≫ p₁ X Y) = u.left
      rw [unitMap, lift_model, Equiv.symm_apply_apply]
    · change (eHomEquiv V).symm (unitMap f n u ≫ p₂ X Y) = u.right
      rw [unitMap, lift_carrier, Equiv.symm_apply_apply]
  right_inv u := by
    apply hom_ext f n
    · change lift f n _ _ _ ≫ p₁ X Y = u ≫ p₁ X Y
      rw [lift_model, Equiv.apply_symm_apply]
    · change lift f n _ _ _ ≫ p₂ X Y = u ≫ p₂ X Y
      rw [lift_carrier, Equiv.apply_symm_apply]

/-- Identity on a concrete model and identity on its carrier. -/
def id (X : Comma F N) : 𝟙_ V ⟶ concreteHom f n X X :=
  unitMap f n (𝟙 X)

@[reassoc (attr := simp)]
theorem id_model (X : Comma F N) : id f n X ≫ p₁ X X = eId V X.left := by
  simp only [id, unitMap, lift_model, Comma.id_left, eHomEquiv_id]

@[reassoc (attr := simp)]
theorem id_carrier (X : Comma F N) : id f n X ≫ p₂ X X = eId V X.right := by
  simp only [id, unitMap, lift_carrier, Comma.id_right, eHomEquiv_id]

open private TopicsUA.NaturalHom.comp_three from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedNaturalHom

omit [HasBinaryProducts V] [HasEqualizers V] in
private theorem middle {U X Y Z : D} (g : X ⟶ Y) :
    eHomWhiskerLeft V U g ▷ (Y ⟶[V] Z) ≫ eComp V U Y Z =
      (U ⟶[V] X) ◁ eHomWhiskerRight V g Z ≫ eComp V U X Z := by
  unfold eHomWhiskerLeft eHomWhiskerRight
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, ← e_assoc',
    associator_naturality_middle_assoc]
  have h : (ρ_ (U ⟶[V] X)).inv ▷ (Y ⟶[V] Z) ≫ (α_ _ _ _).hom =
      (U ⟶[V] X) ◁ (λ_ (Y ⟶[V] Z)).inv := by monoidal
  simp only [reassoc_of% h, whiskerLeft_comp, Category.assoc]

/-- Compose compatible pairs using composition of model families and carrier maps. -/
def comp (X Y Z : Comma F N) :
    (concreteHom f n X Y ⊗ concreteHom f n Y Z) ⟶ concreteHom f n X Z :=
  lift f n ((p₁ X Y ⊗ₘ p₁ Y Z) ≫ eComp V X.left Y.left Z.left)
    ((p₂ X Y ⊗ₘ p₂ Y Z) ≫ eComp V X.right Y.right Z.right) (by
      simp only [Category.assoc]
      rw [f.map_comp_assoc X.left Y.left Z.left, n.map_comp_assoc X.right Y.right Z.right]
      simp only [
        tensorHom_comp_tensorHom_assoc, eComp_eHomWhiskerLeft, eComp_eHomWhiskerRight,
        tensorHom_comp_whiskerLeft_assoc, tensorHom_comp_whiskerRight_assoc]
      rw [condition f n Y Z]
      rw [← tensorHom_comp_whiskerLeft_assoc, whiskerLeft_comp_assoc,
        tensorHom_comp_whiskerLeft_assoc, ← middle (V := V) Y.hom,
        tensorHom_comp_whiskerRight_assoc, Category.assoc (p₁ X Y), condition f n X Y])

@[reassoc (attr := simp)]
theorem comp_model (X Y Z : Comma F N) :
    comp f n X Y Z ≫ p₁ X Z = (p₁ X Y ⊗ₘ p₁ Y Z) ≫ eComp V X.left Y.left Z.left :=
  lift_model f n _ _ _

@[reassoc (attr := simp)]
theorem comp_carrier (X Y Z : Comma F N) :
    comp f n X Y Z ≫ p₂ X Z = (p₂ X Y ⊗ₘ p₂ Y Z) ≫ eComp V X.right Y.right Z.right :=
  lift_carrier f n _ _ _

@[instance_reducible]
def category : EnrichedCategory V (Comma F N) where
  Hom := concreteHom f n
  id := id f n
  comp := comp f n
  id_comp X Y := by
    apply hom_ext f n
    · simp only [Category.assoc, comp_model, Category.id_comp,
        whiskerRight_comp_tensorHom_assoc, id_model,
        leftUnitor_inv_comp_tensorHom_assoc, e_id_comp, Category.comp_id]
    · simp only [Category.assoc, comp_carrier, Category.id_comp,
        whiskerRight_comp_tensorHom_assoc, id_carrier,
        leftUnitor_inv_comp_tensorHom_assoc, e_id_comp, Category.comp_id]
  comp_id X Y := by
    apply hom_ext f n
    · simp only [Category.assoc, comp_model, Category.id_comp,
        whiskerLeft_comp_tensorHom_assoc, id_model,
        rightUnitor_inv_comp_tensorHom_assoc, e_comp_id, Category.comp_id]
    · simp only [Category.assoc, comp_carrier, Category.id_comp,
        whiskerLeft_comp_tensorHom_assoc, id_carrier,
        rightUnitor_inv_comp_tensorHom_assoc, e_comp_id, Category.comp_id]
  assoc X Y Z W := by
    apply hom_ext f n
    · simp only [Category.assoc, comp_model,
        whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc]
      rw [← TopicsUA.NaturalHom.comp_three, Iso.inv_hom_id_assoc]
    · simp only [Category.assoc, comp_carrier,
        whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc]
      rw [← TopicsUA.NaturalHom.comp_three, Iso.inv_hom_id_assoc]

/-- The canonical enrichment has the existing ordinary comma category as its underlying category. -/
@[instance_reducible]
def ordinaryEnrichment : EnrichedOrdinaryCategory V (Comma F N) where
  toEnrichedCategory := category f n
  homEquiv {X Y} := homEquiv f n X Y
  homEquiv_id _ := rfl
  homEquiv_comp {X Y Z} u v := by
    apply hom_ext f n
    · change unitMap f n (u ≫ v) ≫ p₁ X Z =
        ((λ_ (𝟙_ V)).inv ≫ (unitMap f n u ⊗ₘ unitMap f n v) ≫ comp f n X Y Z) ≫ p₁ X Z
      simp only [Category.assoc, comp_model, tensorHom_comp_tensorHom_assoc, unitMap, lift_model]
      exact eHomEquiv_comp V u.left v.left
    · change unitMap f n (u ≫ v) ≫ p₂ X Z =
        ((λ_ (𝟙_ V)).inv ≫ (unitMap f n u ⊗ₘ unitMap f n v) ≫ comp f n X Y Z) ≫ p₂ X Z
      simp only [Category.assoc, comp_carrier, tensorHom_comp_tensorHom_assoc, unitMap, lift_carrier]
      exact eHomEquiv_comp V u.right v.right

end Operations

end EnrichedConcrete

section ConcreteModels

open EnrichedTheorySpec

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {A : Type i} [EnrichedCategory V A] {Φ : WeightClass.{w,v,i} V}
  {K : Type k} [EnrichedCategory V K]
  (E : LawvereTheory (A := A) Φ) (ι : EnrichedFunctor V A K)

local instance : HasLimitsOfSize.{0,0} V := hasLimitsOfSizeShrink V

/-- The enrichment of concrete models uses compatible pairs on the model and its carrier. -/
instance concreteModelEnrichedOrdinaryCategory :
    EnrichedOrdinaryCategory V (ConcreteLawvereModel E ι) := by
  letI := EnrichedConcrete.ordinaryEnrichment (modelRestrictionAction E) (arityNerveAction ι)
  exact inferInstanceAs (EnrichedOrdinaryCategory V (ObjectProperty.FullSubcategory _))

theorem concrete_model_hom (X Y : ConcreteLawvereModel E ι) :
    (X ⟶[V] Y) =
      concreteHom (modelRestrictionAction E) (arityNerveAction ι) X.obj Y.obj := rfl

/-- The enriched functor to carriers projects to the K-component of a compatible family. -/
def concreteCarrier : EnrichedFunctor V (ConcreteLawvereModel E ι) K where
  obj X := ForgetEnrichment.to V X.obj.right
  map X Y := concreteCarrierProjection (modelRestrictionAction E) (arityNerveAction ι) X.obj Y.obj
  map_id X := EnrichedConcrete.id_carrier _ _ X.obj
  map_comp X Y Z := EnrichedConcrete.comp_carrier _ _ X.obj Y.obj Z.obj

end ConcreteModels

section Contracts

open EnrichedTheorySpec

theorem labelledDualPreservation : DualPreservation.{w,v,i,a} := by
  intro V _ _ _ A _ Φ E
  exact dualArity_preserves Φ E

theorem labelledDuality : DualPresentation.{w,v,i,a} := by
  intro V _ _ _ A _ Φ
  exact ⟨lawvereCovariantEquivalence Φ, fun _ ↦ rfl, covariantArity_bijective Φ,
    fun B ↦ ⟨covariantModelEquivalence Φ B⟩⟩

theorem covariantRecovery : CovariantRecovery.{w,v,i,a} := by
  intro V _ _ _ A _ Φ Q j hl h
  exact ⟨CovariantTheory.ofArityFunctor Φ Q j hl h, heq_of_eq (opposite_reverseEnrichment Q),
    CovariantTheory.ofArityFunctor_arity Φ Q j hl h⟩

theorem accessibleMonadCategory : AccessibleMonadCategory.{w,v,i,k} := by
  intro V _ _ _ K _ Φ
  let P : ObjectProperty (EnrichedMonad V K) := IsAccessibleMonad Φ
  refine ⟨inferInstance, ⟨P.fullyFaithfulι⟩, ?_⟩
  exact ⟨fun _ _ ↦ ⟨fun f ↦ f.hom, fun f ↦ ObjectProperty.homMk (P := P) f,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

theorem modelReindexing : ModelReindexing.{w,v,i,a} := by
  intro V _ _ _ A _ Φ
  refine ⟨LawvereTheory.restrict, LawvereTheory.restrict_id, LawvereTheory.restrict_comp,
    LawvereTheory.restrict_arities, fun _ _ ↦ rfl, ?_⟩
  intro E E' f M P g x
  rfl

theorem arityNerve_functoriality : NerveFunctor.{w,v,i,a,k} := by
  intro V _ _ _ A _ K _ ι
  exact ⟨arityNerveFunctor ι, fun _ ↦ rfl, fun _ _ ↦ HEq.rfl⟩

theorem smallModelEnrichment : ModelEnrichment.{w,v,i} := by
  intro V _ _ _ A _ Φ E
  refine ⟨modelEnrichedOrdinaryCategory E, fun _ _ ↦ rfl, ?_⟩
  intro M P f x
  change NaturalHom.strictEquiv (modelFunctor M) (modelFunctor P) f.hom ≫
    𝟙 _ ≫ NaturalHom.π (modelFunctor M) (modelFunctor P) x = f.hom.app x
  rw [Category.id_comp]
  exact NaturalHom.strictEquiv_π f.hom x

theorem compatiblePairs : CompatiblePairs := by
  intro V _ _ _ _ C K D _ _ _ _ _ _ F N f n X Y W u v
  constructor
  · intro h
    refine ⟨EnrichedConcrete.lift f n u v h, ⟨EnrichedConcrete.lift_model f n _ _ _,
      EnrichedConcrete.lift_carrier f n _ _ _⟩, ?_⟩
    intro p hp
    apply EnrichedConcrete.hom_ext f n
    · exact hp.1.trans (EnrichedConcrete.lift_model f n _ _ _).symm
    · exact hp.2.trans (EnrichedConcrete.lift_carrier f n _ _ _).symm
  · rintro ⟨p, ⟨hp₁, hp₂⟩, _⟩
    have h := congrArg (fun q ↦ p ≫ q) (EnrichedConcrete.condition f n X Y)
    simpa only [← Category.assoc, hp₁, hp₂] using h

theorem smallConcreteEnrichment : ConcreteEnrichment := by
  intro V _ _ _ _ C K D _ _ _ _ _ _ F N f n
  let _ := EnrichedConcrete.ordinaryEnrichment f n
  refine ⟨inferInstance, fun _ _ ↦ rfl, ?_⟩
  intro X Y g
  change (EnrichedConcrete.unitMap f n g.hom ≫ 𝟙 _ ≫
    concreteModelProjection f n X.obj Y.obj = eHomEquiv V g.hom.left) ∧
    (EnrichedConcrete.unitMap f n g.hom ≫ 𝟙 _ ≫
      concreteCarrierProjection f n X.obj Y.obj = eHomEquiv V g.hom.right)
  simp only [Category.id_comp, EnrichedConcrete.unitMap, EnrichedConcrete.lift_model,
    EnrichedConcrete.lift_carrier, and_self]

end Contracts

end TopicsUA
