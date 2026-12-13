import Mathlib.CategoryTheory.WithTerminal.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaKill
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETAA08
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaAbsoluteClosed

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice GeoVolumeTwo.Continuity GeoVolumeTwo.FiniteSite
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
namespace GeoVolumeTwo.EtaKill

variable {Λ : Type u} [CommRing Λ] {X Y Z : Scheme.{u}} {d : continuousChange.{u}}
  (M : ModuleCat.{u} Λ)

/-- A morphism out of the constant sheaf into a direct image is controlled
by the corresponding map to global sections on the source. -/
def descend (d : continuousChange.{u}) (p : Y ⟶ X) (F : Sh Y (ModuleCat.{u} Λ)) :
    (((constantMod X Λ).obj M) ⟶ (direct (ModuleCat.{u} Λ) d p).obj F) ≃ (M ⟶ F.obj.obj (op (identityObject Y))) :=
  ((adj Λ X).homEquiv M _).trans (Iso.homToEquiv ((sectionsIso (ModuleCat.{u} Λ) d p).app F))

lemma descend_transition (p : Y ⟶ X) :
    descend M d p (((constantMod Y Λ).obj M)) (transition d M p) = (adj Λ Y).unit.app M := by
  change ((adj Λ X).homEquiv M _) (transition d M p) ≫ (sectionsIso (ModuleCat.{u} Λ) d p).hom.app ((constantMod Y Λ).obj M) = _
  unfold transition
  rw [Equiv.apply_symm_apply, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

lemma descend_map (p : Y ⟶ X) {F G : Sh Y (ModuleCat.{u} Λ)}
    (a : ((constantMod X Λ).obj M) ⟶ (direct (ModuleCat.{u} Λ) d p).obj F) (g : F ⟶ G) :
    descend M d p G (a ≫ (direct (ModuleCat.{u} Λ) d p).map g) =
      descend M d p F a ≫ g.hom.app (op (identityObject Y)) := by
  change ((adj Λ X).homEquiv M _) (a ≫ (direct _ d p).map g) ≫ (sectionsIso (ModuleCat.{u} Λ) d p).hom.app G =
    (((adj Λ X).homEquiv M _) a ≫ (sectionsIso (ModuleCat.{u} Λ) d p).hom.app F) ≫ _
  rw [Adjunction.homEquiv_naturality_right, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((sectionsIso (ModuleCat.{u} Λ) d p).hom.naturality g)

/-- Equality with zero in a filtered colimit is detected at a stage. -/
lemma eventual {I : Type u} [Category.{u} I] [IsCofiltered I] (V : I → (ModuleCat.{u} Λ)) {L : (ModuleCat.{u} Λ)}
    (f : ∀ {j k : I}, (k ⟶ j) → (V j ⟶ V k)) (l : ∀ j, V j ⟶ L)
    (h : Universal V (@f) l) (z : IsZero L) (i : I) (x : V i) :
    ∃ (j : I) (a : j ⟶ i), f a x = 0 := by
  let D : Iᵒᵖ ⥤ (ModuleCat.{u} Λ) := {
                        obj j := V j.unop,
                        map a := f a.unop,
                        map_id j := h.1 _,
                        map_comp a b := h.2.1 _ _ }
  let c : Cocone D := { pt := L,
                        ι := { app j := l j.unop,
                               naturality j k a := (h.2.2.1 a.unop).trans (Category.comp_id _).symm } }
  let hc : IsColimit c := by
    apply IsColimit.ofExistsUnique
    intro s
    obtain ⟨g,hg,hu⟩ := h.2.2.2 s.pt (fun j => s.ι.app (op j)) (fun a => s.w a.op)
    exact ⟨g,fun j => hg j.unop,fun k hk => hu k (fun j => hk (op j))⟩
  have e := Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves (forget (ModuleCat.{u} Λ)) hc) (i := op i) x (0 : V i)
  obtain ⟨j,a,ha⟩ := e.mp (show l i x = l i 0 by rw [z.eq_of_tgt (l i) 0]; rfl)
  exact ⟨j.unop,a.unop, (show f a.unop x = f a.unop 0 from ha).trans (map_zero _)⟩

lemma unit_transition (d : continuousChange.{u}) (p : X ⟶ X) (h : p = 𝟙 X) (U : X.Etale) :
    (transition d M p).hom.app (op U) =
      ((constantMod X Λ).obj M).obj.map (idProjection p h U).op := by
  let F := (constantMod X Λ).obj M
  let a : F ⟶ (direct _ d p).obj F := ⟨{
    app V := F.obj.map (idProjection p h V.unop).op
    naturality V W f := by
      change F.obj.map f ≫ F.obj.map _ = _ ≫ F.obj.map ((change p).map f.unop).op
      rw [← Functor.map_comp, ← Functor.map_comp]
      apply congrArg F.obj.map
      apply Quiver.Hom.unop_inj
      apply MorphismProperty.Over.Hom.ext
      exact (pullback.lift_fst _ _ _).symm }⟩
  have e : transition d M p = a := by
    apply (descend M d p F).injective
    erw [descend_transition]
    change _ = ((adj Λ X).homEquiv M _) a ≫ F.obj.map (overIdentity p).inv.op
    rw [Adjunction.homEquiv_unit, Category.assoc]
    change _ = _ ≫ F.obj.map (idProjection p h (identityObject X)).op ≫ F.obj.map _
    have w : (overIdentity p).inv ≫ idProjection p h (identityObject X) = 𝟙 _ :=
      (terminal X).hom_ext _ _
    rw [← Functor.map_comp, ← op_comp, w, op_id, F.obj.map_id]
    exact (Category.comp_id _).symm
  rw [e]

lemma descend_comp {p : Y ⟶ X} {q : X ⟶ Z} {r : Y ⟶ Z} (e : r = p ≫ q)
    {F : Sh Y (ModuleCat.{u} Λ)} (a : (constantMod X Λ).obj M ⟶ (direct _ d p).obj F) :
    descend M d r F (transition d M q ≫ (direct _ d q).map a ≫
      (directComp _ d _ _ _ e).hom.app F) = descend M d p F a := by
  change ((adj Λ Z).homEquiv M _) (transition d M q ≫ (direct _ d q).map a ≫
      (directComp _ d _ _ _ e).hom.app F) ≫ (sectionsIso _ d r).hom.app F =
    ((adj Λ X).homEquiv M _) a ≫ (sectionsIso _ d p).hom.app F
  rw [Adjunction.homEquiv_naturality_right, Category.assoc]
  let t := (MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤) p q r e).hom.app (identityObject Z)
  have k : (overIdentity r).inv ≫ t = (overIdentity p).inv ≫ (change p).map (overIdentity q).inv :=
    ((terminal Y).ofIso ((overIdentity p).symm ≪≫ (change p).mapIso (overIdentity q).symm)).hom_ext _ _
  have w : (a.hom.app (op ((change q).obj (identityObject Z))) ≫ F.obj.map t.op) ≫
      F.obj.map (overIdentity r).inv.op = ((constantMod X Λ).obj M).obj.map (overIdentity q).inv.op ≫
      a.hom.app (op (identityObject X)) ≫ F.obj.map (overIdentity p).inv.op := by
    rw [Category.assoc, ← F.obj.map_comp, ← op_comp, k, op_comp, F.obj.map_comp, ← Category.assoc, ← Category.assoc, a.hom.naturality]
    rfl
  erw [w, ← Category.assoc]
  have v := descend_transition (d := d) M q
  change ((adj Λ Z).homEquiv M _) (transition d M q) ≫
    (sectionsIso _ d q).hom.app ((constantMod X Λ).obj M) = _ at v
  erw [v, Adjunction.homEquiv_unit, Category.assoc]

variable {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u})

lemma transition_comp (d : continuousChange.{u}) {p : Y ⟶ X} {q : X ⟶ Z}
    {r : Y ⟶ Z} (e : r = p ≫ q) :
    transition d M r = transition d M q ≫ (direct _ d q).map (transition d M p) ≫
      (directComp _ d _ _ _ e).hom.app _ := by
  apply (descend M d r _).injective
  rw [descend_comp, descend_transition, descend_transition]

def system (d : continuousChange.{u}) : System D (ModuleCat.{u} Λ) d where
  F i := (constantMod (D.obj i) Λ).obj M
  tr a := transition d M (D.map a)
  unit i := unit_transition M d _ (D.map_id i)
  comp a b := transition_comp M d (D.map_comp b a)

variable (c : Cone D)
def legs (d : continuousChange.{u}) :
    Legs (system M D d) c ((constantMod c.pt Λ).obj M) :=
  fun i => transition d M (c.π.app i)

lemma colim [IsCofiltered I] (d : continuousChange.{u}) :
    ColimitSheaf (system M D d) c (legs M D c d) := by
  refine ⟨fun a => transition_comp M d (c.w a).symm, ?_⟩
  intro F m hm
  let v (i : I) := descend M d (c.π.app i) F (m i)
  have w {i j : I} (a : j ⟶ i) : v i = v j := by
    unfold v
    rw [hm a]
    exact descend_comp M (c.w a).symm (m j)
  obtain ⟨i⟩ := IsCofiltered.nonempty (C := I)
  let E := (adj Λ c.pt).homEquiv M F
  have eq (g : (constantMod c.pt Λ).obj M ⟶ F) (j : I) :
      legs M D c d j ≫ (direct _ d (c.π.app j)).map g = m j ↔ E g = v j := by
    rw [← (descend M d (c.π.app j) F).injective.eq_iff, descend_map]
    unfold legs
    erw [descend_transition]
    exact Iff.rfl
  refine ⟨E.symm (v i), fun j => (eq _ j).mpr ?_, fun g hg => E.injective ?_⟩
  · rw [Equiv.apply_symm_apply, w (IsCofiltered.minToLeft i j), ← w (IsCofiltered.minToRight i j)]
  · rw [Equiv.apply_symm_apply]
    exact (eq g i).mp (hg i)

open WithTerminal

/-- Adjoin the base scheme to the diagram so that the class to be killed
is already a class at one of its stages. -/
def augment (m : ∀ i, D.obj i ⟶ Z)
    (w : ∀ i j (a : i ⟶ j), D.map a ≫ m j = m i)
    (p : c.pt ⟶ Z) (h : ∀ i, c.π.app i ≫ m i = p) :
    Cone (WithTerminal.lift D m w) where
  pt := c.pt
  π := {
    app j := match j with
      | .of i => c.π.app i
      | .star => p
    naturality i j a := by
      erw [Functor.const_obj_map, Category.id_comp]
      cases i <;> cases j
      · exact (c.w a).symm
      · exact (h _).symm
      · cases a
      · exact (Category.comp_id p).symm }

def augmentLimit [IsCofiltered I] (hc : IsLimit c) (m : ∀ i, D.obj i ⟶ Z)
    (w : ∀ i j (a : i ⟶ j), D.map a ≫ m j = m i)
    (p : c.pt ⟶ Z) (h : ∀ i, c.π.app i ≫ m i = p) :
    IsLimit (augment D c m w p h) := by
  let b (s : Cone (WithTerminal.lift D m w)) : Cone D :=
    { pt := s.pt
      π := { app i := s.π.app (.of i)
             naturality i j a := by
               erw [Functor.const_obj_map, Category.id_comp]
               exact (s.w (WithTerminal.incl.map a)).symm } }
  refine IsLimit.mk (fun s => hc.lift (b s)) ?_ ?_
  · intro s j
    cases j with
    | of i => exact hc.fac (b s) i
    | star =>
      obtain ⟨i⟩ := IsCofiltered.nonempty (C := I)
      change hc.lift (b s) ≫ p = _
      rw [← h i, ← Category.assoc, hc.fac]
      exact s.w (show WithTerminal.of i ⟶ star from default)
  · intro s f hf
    apply hc.hom_ext
    intro i
    rw [hc.fac]
    exact hf (.of i)

def Works (d : continuousChange.{u}) (P : Pull (ModuleCat.{u} Λ) d) : Prop :=
  ∀ {J : Type u} [Category.{u} J] [IsCofiltered J] (B : J ⥤ Scheme.{u})
    [∀ j, IsAffine (B.obj j)] (b : Cone B), IsLimit b →
    ∀ (N : ModuleCat.{u} Λ) (n : ℕ), global P (system N B d) b (legs N B b d) n

lemma killStage [IsCofiltered I] [∀ i, IsAffine (D.obj i)] [IsAffine Z]
    {P : Pull (ModuleCat.{u} Λ) d} (hp : Works d P) (hc : IsLimit c)
    (m : ∀ i, D.obj i ⟶ Z) (w : ∀ i j (a : i ⟶ j), D.map a ≫ m j = m i)
    (p : c.pt ⟶ Z) (h : ∀ i, c.π.app i ≫ m i = p)
    (n : ℕ) (z : IsZero (cohom M c.pt n)) (x : cohom M Z n) :
    ∃ i, restriction P M (m i) n x = 0 := by
  let B := WithTerminal.lift D m w
  have : ∀ j, IsAffine (B.obj j) := by
    intro j
    cases j with
    | of i => exact inferInstanceAs (IsAffine (D.obj i))
    | star => exact inferInstanceAs (IsAffine Z)
  have u := hp B _ (augmentLimit D c hc m w p h) M n
  obtain ⟨j,a,ha⟩ := eventual _ _ _ u z star x
  cases j with
  | of i => exact ⟨i,ha⟩
  | star =>
    obtain ⟨i⟩ := IsCofiltered.nonempty (C := I)
    have e := u.1 star
    have ha' : restriction P M (𝟙 Z) n x = 0 := ha
    change restriction P M (𝟙 Z) n = 𝟙 _ at e
    rw [e] at ha'
    change x = 0 at ha'
    exact ⟨i,by rw [ha',map_zero]⟩

end GeoVolumeTwo.EtaKill
end

open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace GeoVolumeTwo.EtaKill.Stages
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (P : Type u) [CommRing P] {R : Type u} [CommRing R] [Algebra P R]
  (s : Finset R)

/-- For a finite subset of the integral extension, keep its monic equations,
the constants it contains, and all addition and multiplication tables whose
three entries belong to the subset. -/
abbrev Rel := s ⊕ {a : P // algebraMap P R a ∈ s} ⊕
  {t : s × s × s // t.1.val + t.2.1.val = t.2.2.val} ⊕
  {t : s × s × s // t.1.val * t.2.1.val = t.2.2.val}

def eqn {B : Type u} [CommRing B] [Algebra P B] (v : s → B) : Rel P s → B
  | .inl i => Polynomial.aeval (v i) (minpoly P i.val)
  | .inr (.inl a) => v ⟨_,a.property⟩ - algebraMap P B a.val
  | .inr (.inr (.inl t)) => v t.val.1 + v t.val.2.1 - v t.val.2.2
  | .inr (.inr (.inr t)) => v t.val.1 * v t.val.2.1 - v t.val.2.2

def ideal : Ideal (MvPolynomial s P) := Ideal.span (Set.range (eqn P s X))
abbrev B := MvPolynomial s P ⧸ ideal P s
def gen (i : s) : B P s := Ideal.Quotient.mkₐ P (ideal P s) (X i)

lemma map_eqn {T U : Type u} [CommRing T] [CommRing U] [Algebra P T] [Algebra P U]
    (f : T →ₐ[P] U) (v : s → T) (e : Rel P s) :
    f (eqn P s v e) = eqn P s (f ∘ v) e := by
  rcases e with i|a|t|t <;> simp [eqn, Polynomial.aeval_algHom_apply]

lemma rel (e : Rel P s) : eqn P s (gen P s) e = 0 := by
  change eqn P s ((Ideal.Quotient.mkₐ P (ideal P s)) ∘ X) e = 0
  rw [← map_eqn]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self _))

def eval {T : Type u} [CommRing T] [Algebra P T] (v : s → T)
    (h : ∀ e, eqn P s v e = 0) : B P s →ₐ[P] T :=
  Ideal.Quotient.liftₐ (ideal P s) (aeval v) (by
    suffices ideal P s ≤ RingHom.ker (aeval v) from fun _ hx => this hx
    apply Ideal.span_le.mpr
    rintro _ ⟨e,rfl⟩
    change aeval v (eqn P s X e) = 0
    rw [map_eqn, show (aeval v ∘ X) = v from funext (aeval_X v)]
    exact h e)

@[simp] lemma eval_gen {T : Type u} [CommRing T] [Algebra P T] (v : s → T)
    (h : ∀ e, eqn P s v e = 0) (i : s) :
    eval P s v h (gen P s i) = v i := aeval_X v i

lemma ext {T : Type u} [CommRing T] [Algebra P T] {f g : B P s →ₐ[P] T}
    (h : ∀ i, f (gen P s i) = g (gen P s i)) : f = g :=
  Ideal.Quotient.algHom_ext P (MvPolynomial.algHom_ext h)

lemma fp [FaithfulSMul P R] : Algebra.FinitePresentation P (B P s) := by
  have : Finite {a : P // algebraMap P R a ∈ s} :=
    Finite.of_injective (fun a => (⟨_,a.property⟩ : s))
      (fun _ _ e => Subtype.ext (FaithfulSMul.algebraMap_injective P R (congrArg Subtype.val e)))
  exact Algebra.FinitePresentation.quotient (I := ideal P s)
    (Submodule.fg_span (Set.finite_range _))

lemma finite [FaithfulSMul P R] [Algebra.IsIntegral P R] : Module.Finite P (B P s) := by
  have := fp P s
  have : Algebra.IsIntegral P (B P s) := by
    constructor
    intro x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective P (ideal P s) x
    induction p using MvPolynomial.induction_on with
    | C a => exact isIntegral_algebraMap (x := a)
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      exact hp.mul ⟨_,minpoly.monic (Algebra.IsIntegral.isIntegral (R := P) i.val),
        rel P s (.inl i)⟩
  exact Algebra.IsIntegral.finite

def leg : B P s →ₐ[P] R := eval P s Subtype.val (by
  rintro (i|a|t|t)
  · exact minpoly.aeval P i.val
  · exact sub_self _
  · exact sub_eq_zero.mpr t.property
  · exact sub_eq_zero.mpr t.property)

variable {s} {t : Finset R}
def step (h : s ≤ t) : B P s →ₐ[P] B P t :=
  eval P s (fun i => gen P t ⟨i.val,h i.property⟩) (by
    let u (i : s) : t := ⟨i.val,h i.property⟩
    rintro (i|a|b|b)
    · exact rel P t (.inl (u i))
    · exact rel P t (.inr (.inl ⟨a.val,h a.property⟩))
    · exact rel P t (.inr (.inr (.inl ⟨(u b.val.1,u b.val.2.1,u b.val.2.2),b.property⟩)))
    · exact rel P t (.inr (.inr (.inr ⟨(u b.val.1,u b.val.2.1,u b.val.2.2),b.property⟩))))

@[simp] lemma step_gen (h : s ≤ t) (i : s) :
    step P h (gen P s i) = gen P t ⟨i.val,h i.property⟩ := eval_gen _ _ _ _ _
@[simp] lemma leg_gen (i : s) : leg P s (gen P s i) = i.val := eval_gen _ _ _ _ _

variable (R) [DecidableEq R]
def diagram : Finset R ⥤ CommRingCat.{u} where
  obj s := .of (B P s)
  map f := CommRingCat.ofHom (step P (leOfHom f)).toRingHom
  map_id s := by
    have w : step P (leOfHom (𝟙 s)) = AlgHom.id P (B P s) :=
      ext _ _ (by intro i; rw [step_gen]; rfl)
    rw [w]
    rfl
  map_comp f g := by
    have w : step P (leOfHom (f ≫ g)) =
        (step P (leOfHom g)).comp (step P (leOfHom f)) :=
      ext _ _ (by intro i; simp)
    rw [w]
    rfl

def cone : Cocone (diagram P R) where
  pt := .of R
  ι := {
    app s := CommRingCat.ofHom (leg P s).toRingHom
    naturality s t f := by
      have w : (leg P t).comp (step P (leOfHom f)) = leg P s :=
        ext _ _ (by intro i; simp)
      erw [Functor.const_obj_map, Category.comp_id]
      exact congrArg (fun g => CommRingCat.ofHom (AlgHom.toRingHom g)) w }

variable {R} (c : Cocone (diagram P R))

def image (s : Finset R) : B P s →+* c.pt := (c.ι.app s).hom
def value (r : R) : c.pt := image P c {r} (gen P {r} ⟨r,by simp⟩)

omit [DecidableEq R] in
lemma compat (h : s ≤ t) (x : B P s) :
    image P c t (step P h x) = image P c s x :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (c.w (homOfLE h))) x

omit [DecidableEq R] in
lemma value_eq (i : s) : value P c i.val = image P c s (gen P s i) := by
  unfold value
  rw [← compat P c (Finset.singleton_subset_iff.mpr i.property),step_gen]

lemma value_const (a : P) :
    value P c (algebraMap P R a) = image P c s (algebraMap P (B P s) a) := by
  let r := algebraMap P R a
  let t := insert r s
  have h : s ≤ t := Finset.subset_insert _ _
  let i : t := ⟨r,Finset.mem_insert_self _ _⟩
  have e : gen P t i = algebraMap P (B P t) a :=
    sub_eq_zero.mp (rel P t (.inr (.inl ⟨a,i.property⟩)))
  rw [← compat P c h, AlgHom.commutes, ← e, ← value_eq]

def lift : R →+* c.pt where
  toFun := value P c
  map_one' := by
    have w := value_const P (s := ∅) c 1
    simpa using w
  map_zero' := by
    have w := value_const P (s := ∅) c 0
    simpa using w
  map_add' x y := by
    let s : Finset R := {x,y,x+y}
    let i : s := ⟨x,by simp [s]⟩
    let j : s := ⟨y,by simp [s]⟩
    let k : s := ⟨x+y,by simp [s]⟩
    have e : gen P s i + gen P s j = gen P s k :=
      sub_eq_zero.mp (rel P s (.inr (.inr (.inl ⟨(i,j,k),rfl⟩))))
    exact (value_eq P c k).trans (by rw [← e,map_add,← value_eq,← value_eq])
  map_mul' x y := by
    let s : Finset R := {x,y,x*y}
    let i : s := ⟨x,by simp [s]⟩
    let j : s := ⟨y,by simp [s]⟩
    let k : s := ⟨x*y,by simp [s]⟩
    have e : gen P s i * gen P s j = gen P s k :=
      sub_eq_zero.mp (rel P s (.inr (.inr (.inr ⟨(i,j,k),rfl⟩))))
    exact (value_eq P c k).trans (by rw [← e,map_mul,← value_eq,← value_eq])

/-- The singleton stages determine the map out of the union, and stages
of at most three generators ensure that it preserves the ring operations. -/
def isColimit : IsColimit (cone P R) where
  desc c := CommRingCat.ofHom (lift P c)
  fac c s := by
    apply CommRingCat.Hom.ext
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      change value P c (leg P s (algebraMap P (B P s) a)) = _
      rw [AlgHom.commutes]
      exact value_const P c a
    · intro i
      change value P c (leg P s (gen P s i)) = _
      rw [leg_gen]
      exact value_eq P c i
  uniq c f hf := by
    apply CommRingCat.Hom.ext
    apply RingHom.ext
    intro (r : R)
    let i : ({r} : Finset R) := ⟨r,by simp⟩
    have e : f.hom (leg P {r} (gen P {r} i)) = value P c r :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hf {r})) (gen P {r} i)
    rw [leg_gen] at e
    exact e
end GeoVolumeTwo.EtaKill.Stages
end

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice GeoVolumeTwo.Continuity GeoVolumeTwo.FiniteSite
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
namespace GeoVolumeTwo.EtaKill
variable {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} {T Z X : Scheme.{u}}
  (m : ∀ i, D.obj i ⟶ T) (w : ∀ i j (a : i ⟶ j), D.map a ≫ m j = m i)
  (k : Z ⟶ T)

def base (w : ∀ i j (a : i ⟶ j), D.map a ≫ m j = m i) (k : Z ⟶ T) :
    I ⥤ Scheme.{u} where
  obj i := pullback (m i) k
  map {i j} a := pullback.lift (pullback.fst (m i) k ≫ D.map a) (pullback.snd _ _)
    (by rw [Category.assoc,w,pullback.condition])
  map_id i := by apply pullback.hom_ext <;> simp
  map_comp f g := by apply pullback.hom_ext <;> simp

variable (c : Cone D) (g : c.pt ⟶ T) (h : ∀ i, c.π.app i ≫ m i = g)
def baseCone (h : ∀ i, c.π.app i ≫ m i = g) : Cone (base m w k) where
  pt := pullback g k
  π := {
    app i := pullback.lift (pullback.fst g k ≫ c.π.app i) (pullback.snd _ _)
      (by rw [Category.assoc,h,pullback.condition])
    naturality i j a := by
      apply pullback.hom_ext <;> simp [base] }

def baseLimit [IsCofiltered I] (hc : IsLimit c) : IsLimit (baseCone m w k c g h) := by
  let α : base m w k ⟶ D := {
    app i := pullback.fst (m i) k
    naturality i j a := pullback.lift_fst _ _ _ }
  have := IsCofiltered.isConnected I
  refine isLimitOfIsPullbackOfIsConnected α _ c
    ⟨pullback.fst g k,fun i => (pullback.lift_fst _ _ _).symm⟩ ?_ hc
  intro i
  change IsPullback _ (pullback.fst g k) (pullback.fst (m i) k) (c.π.app i)
  apply IsPullback.of_right _ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback (m i) k).flip
  erw [pullback.lift_snd, h]
  exact (IsPullback.of_hasPullback g k).flip

variable {Λ : Type u} [CommRing Λ] {d : continuousChange.{u}} {P : Pull (ModuleCat.{u} Λ) d}
  (M : ModuleCat.{u} Λ)

lemma baseKill [IsCofiltered I] [IsAffine Z] [∀ i, IsAffineHom (m i)]
    (hp : Works d P) (hc : IsLimit c) (n : ℕ)
    (z : IsZero (cohom M (pullback g k) n)) (x : cohom M Z n)
    (h : ∀ i, c.π.app i ≫ m i = g) (w : ∀ i j (a : i ⟶ j), D.map a ≫ m j = m i) :
    ∃ i, restriction P M (pullback.snd (m i) k) n x = 0 := by
  have : ∀ i, IsAffine ((base m w k).obj i) := fun i =>
    inferInstanceAs (IsAffine (pullback (m i) k))
  exact killStage M _ _ hp (baseLimit m w k c g h hc)
    (fun i => pullback.snd (m i) k) (fun _ _ _ => pullback.lift_snd _ _ _)
    (pullback.snd g k) (fun _ => pullback.lift_snd _ _ _) n z x

def Killed (P : Pull (ModuleCat.{u} Λ) d) (i : Z ⟶ X) (n : ℕ) (x : cohom M Z n) :=
  ∃ (X' : Scheme.{u}) (f : X' ⟶ X), IsFinite f ∧ Surjective f ∧
    LocallyOfFinitePresentation f ∧ ∃ (Z' : Scheme.{u}) (p : Z' ⟶ Z) (j : Z' ⟶ X'),
    IsPullback p j i f ∧ restriction P M p n x = 0

lemma killedOfBase {S : Scheme.{u}} (f : S ⟶ T) [IsFinite f] [Surjective f]
    [LocallyOfFinitePresentation f] (i : Z ⟶ X) (l : X ⟶ T) (n : ℕ) (x : cohom M Z n)
    (hx : restriction P M (pullback.snd f (i ≫ l)) n x = 0) : Killed M P i n x := by
  let a := pullback.fst f (i ≫ l)
  let b := pullback.snd f (i ≫ l)
  let j := pullback.lift a (b ≫ i) (by rw [Category.assoc]; exact pullback.condition (f := f) (g := i ≫ l) :
    a ≫ f = (b ≫ i) ≫ l)
  refine ⟨_,pullback.snd f l,inferInstance,inferInstance,inferInstance,_,b,j,?_,hx⟩
  apply IsPullback.flip
  apply IsPullback.of_right _ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f l)
  rw [pullback.lift_fst]
  exact IsPullback.of_hasPullback _ _

section
open Stages
variable (A R : Type u) [CommRing A] [CommRing R] [Algebra A R]
  [FaithfulSMul A R] [Algebra.IsIntegral A R]

def specMap (A R : Type u) [CommRing A] [CommRing R] [Algebra A R] :
    Spec (.of R) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A R))

lemma overMap {B C : Type u} [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
    (f : B →ₐ[A] C) : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ specMap A B =
      specMap A C := by
  unfold specMap
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.Hom.ext
  exact RingHom.ext (fun a => f.commutes a)

/-- Every stage is surjective on spectra since the integral cover factors
through it. Base change to the closed subscheme detects a killing stage. -/
lemma byIntegral (i : Z ⟶ X) (l : X ⟶ Spec (.of A)) [IsAffine Z] (hp : Works d P)
    (n : ℕ) (x : cohom M Z n)
    (z : IsZero (cohom M (pullback (specMap A R) (i ≫ l)) n)) :
    Killed M P i n x := by
  classical
  let D := (diagram A R).op ⋙ Scheme.Spec
  let c : Cone D := Scheme.Spec.mapCone (cone A R).op
  let hc : IsLimit c := isLimitOfPreserves Scheme.Spec (Stages.isColimit A).op
  let m : ∀ j, D.obj j ⟶ Spec (.of A) := fun j => specMap A (B A j.unop)
  have hm : ∀ j, IsAffineHom (m j) := fun j =>
    inferInstanceAs (IsAffineHom (specMap A (B A j.unop)))
  have hw : ∀ j k (a : j ⟶ k), D.map a ≫ m k = m j :=
    fun _ _ a => overMap A (step A (leOfHom a.unop))
  have h : ∀ j, c.π.app j ≫ m j = specMap A R := fun j => overMap A (leg A j.unop)
  obtain ⟨j,hj⟩ := baseKill m (i ≫ l) c (specMap A R) M hp hc n z x h hw
  have hg : Surjective (specMap A R) := ⟨Algebra.IsIntegral.comap_surjective A R⟩
  have : Surjective (c.π.app j ≫ m j) := h j ▸ hg
  have := Surjective.of_comp (c.π.app j) (m j)
  have : IsFinite (m j) := (IsFinite.SpecMap_iff _).mpr
    (RingHom.finite_algebraMap.mpr (Stages.finite A j.unop))
  have : LocallyOfFinitePresentation (m j) :=
    (LocallyOfFinitePresentation.SpecMap_iff _).mpr
      (RingHom.finitePresentation_algebraMap.mpr (fp A j.unop))
  exact killedOfBase M (m j) i l n x hj
end

lemma polynomial [IsAffine X] : ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A)
    (l : X ⟶ Spec (.of A)), IsClosedImmersion l := by
  let A := MvPolynomial (Γ(X, ⊤)) ℤ
  let f : A →+* Γ(X, ⊤) := (MvPolynomial.aeval (R := ℤ) (id : Γ(X, ⊤) → Γ(X, ⊤))).toRingHom
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom f)) :=
    IsClosedImmersion.spec_of_surjective _ (fun x => ⟨MvPolynomial.X x,MvPolynomial.aeval_X _ _⟩)
  exact ⟨A,inferInstance,inferInstance,X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom f),inferInstance⟩

lemma byDomain (abs : Specs.GeoVolumeTwo.EtaAbsoluteClosed.absoluteClosed.{u})
    (A : Type u) [CommRing A] [IsDomain A] (i : Z ⟶ X) [IsClosedImmersion i]
    (l : X ⟶ Spec (.of A)) [IsClosedImmersion l] [IsAffine Z] (hp : Works d P)
    [Finite M] (n : ℕ) (hn : 0 < n) (x : cohom M Z n) : Killed M P i n x := by
  let F := FractionRing A
  let K := AlgebraicClosure F
  have : IsScalarTower A F K := inferInstance
  have : Algebra.IsAlgebraic A F := IsLocalization.isAlgebraic F (nonZeroDivisors A)
  have : Algebra.IsAlgebraic A K := Algebra.IsAlgebraic.trans A F K
  have hi : Function.Injective (algebraMap A K) :=
    (algebraMap F K).injective.comp (IsFractionRing.injective A F)
  let R := integralClosure A K
  have : IsFractionRing R K := integralClosure.isFractionRing_of_algebraic
    (fun x h => hi (h.trans (map_zero _).symm))
  have : IsIntegrallyClosed R := (IsIntegrallyClosed.integralClosure_eq_bot_iff K).mp integralClosure_idem
  have : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr
    (fun x y h => hi (congrArg (algebraMap R K) h))
  have : Algebra.IsIntegral A R := inferInstance
  apply byIntegral M A R i l hp n x
  let Y := pullback (specMap A R) (i ≫ l)
  have hz := abs R K (pullback.fst (specMap A R) (i ≫ l)) (𝟙 Y) Λ M n hn
  let e := EtaSlice.higherPost (inclusion (ModuleCat.{u} Λ) Y)
    (atObject _ (identityObject Y)) n
  exact hz.of_iso (e.app ((constantMod Y Λ).obj M)).symm

lemma works (Λ : Type u) [CommRing Λ] (d : continuousChange.{u}) :
    ∃ P : Pull (ModuleCat.{u} Λ) d, Works d P := by
  obtain ⟨P,hP⟩ := ETAA08.modules Λ d
  refine ⟨P,?_⟩
  intro J _ _ B _ b hb N n
  exact ((hP B b hb (system N B d)).2 _ _ (colim N B b d) n).1

lemma result (abs : Specs.GeoVolumeTwo.EtaAbsoluteClosed.absoluteClosed.{u}) :
    Specs.GeoVolumeTwo.EtaKill.kill.{u} := by
  intro Λ _ d
  obtain ⟨P,hP⟩ := works Λ d
  refine ⟨P,?_⟩
  intro Z X _ _ i _ M _ n hn x
  obtain ⟨A,_,_,l,_⟩ := polynomial (X := X)
  exact byDomain M abs A i l hP n hn x

theorem kill : Specs.GeoVolumeTwo.EtaKill.kill.{u} :=
  result EtaAbsoluteClosed.absoluteClosed

end GeoVolumeTwo.EtaKill
