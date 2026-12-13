import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotStrongCompactPowers
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotStrongOuterHorns
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotExtensionStrongRestriction
open Mot MotYonedaFree MotYonedaFree.Transport
namespace SeveralVariables
open MonoidalClosed
variable {A B C E D : SSet.{v}}

/-- Extension of parameter families. The preservation predicate is tested
only on the given parameters. When these include all vertices the extension
automatically satisfies the same predicate at every vertex. -/
def Relative (j : A ⟶ C) (P : (C ⟶ D) → Prop) : Prop :=
  ∀ {U V : SSet.{v}} (i : U ⟶ V) [Mono i] (a : C ⊗ U ⟶ D) (b : A ⊗ V ⟶ D),
    (∀ x : Vertex U, P (lift (𝟙 C) (SSet.const x) ≫ a)) →
    j ▷ U ≫ a = A ◁ i ≫ b →
    ∃ d : C ⊗ V ⟶ D, C ◁ i ≫ d = a ∧ j ▷ V ≫ d = b

lemma ofTrivial (j : A ⟶ C) (P : (C ⟶ D) → Prop)
    (h : Kan.Trivial ((fullPart (Mapping C D) (fun v => P (unname v))).ι ≫ (pre j).app D)) :
    Relative j P := by
  intro U V i _ a b ha e
  let X := fullPart (Mapping C D) (fun v => P (unname v))
  have good (x : Vertex U) : P (unname ((curry a).app _ x)) := by
    rw [unname,← SSet.const_comp,uncurry_natural_left,uncurry_curry]
    exact ha x
  let u : U ⟶ (X : SSet) := intoPart (P := fun v => P (unname v)) (curry a) good
  have : HasLiftingProperty i (X.ι ≫ (pre j).app D) := h i (by infer_instance)
  have q : CommSq u i (X.ι ≫ (pre j).app D) (curry b) := by
    constructor
    rw [← Category.assoc,show u ≫ X.ι = curry a from rfl,curry_pre_app,e]
    apply uncurry_injective
    rw [uncurry_curry,uncurry_natural_left,uncurry_curry]
  refine ⟨uncurry (q.lift ≫ X.ι),?_,?_⟩
  · rw [← uncurry_natural_left,← Category.assoc,q.fac_left,show u ≫ X.ι = curry a from rfl,uncurry_curry]
  · rw [← uncurry_pre_app,Category.assoc,q.fac_right,uncurry_curry]

theorem tensor {j : A ⟶ C} {k : B ⟶ E} {P : (C ⟶ D) → Prop} {Q : (E ⟶ D) → Prop}
    (h : Relative j P) (g : Relative k Q) : Relative (j ⊗ₘ k) (Both P Q) := by
  intro U V i _ a b ha sq
  let swap := fun (X Y T : SSet.{v}) => (α_ Y X T).inv ≫ ((β_ Y X).hom ▷ T)
  have w : j ▷ (B ⊗ U) ≫ (α_ C B U).inv ≫ ((C ◁ k) ▷ U) ≫ a =
      A ◁ (B ◁ i) ≫ (α_ A B V).inv ≫ b :=
    congrArg ((α_ A B U).inv ≫ ·) sq
  have h' (x : Vertex (B ⊗ U)) :
      P (lift (𝟙 C) (SSet.const x) ≫ (α_ C B U).inv ≫ ((C ◁ k) ▷ U) ≫ a) := by
    have w' := (ha x.2).1 (k.app _ x.1)
    rw [← Category.assoc] at w'
    convert w' using 1
    ext m y
    change a.app m ((y,k.app m (B.map _ x.1)),_) = a.app m ((y,E.map _ (k.app _ x.1)),_)
    rw [NatTrans.naturality_apply]
    rfl
  have : Mono (B ◁ i) := (tensorLeft B).map_mono _
  have : Mono (C ◁ i) := (tensorLeft C).map_mono _
  obtain ⟨d,l,r⟩ := h (B ◁ i) _ _ h' w
  let d' := (α_ C B V).hom ≫ d
  have v : k ▷ (C ⊗ U) ≫ swap C E U ≫ a =
      B ◁ (C ◁ i) ≫ swap C B V ≫ d' := by
    ext m x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app l.symm m) (show (C ⊗ B ⊗ U).obj m from (x.2.1,x.1,x.2.2))
  have g' (x : Vertex (C ⊗ U)) : Q (lift (𝟙 E) (SSet.const x) ≫ swap C E U ≫ a) :=
    (ha x.2).2 x.1
  obtain ⟨z,u,t⟩ := g (C ◁ i) _ _ g' v
  let z' := ((β_ C E).hom ▷ V) ≫ (α_ E C V).hom ≫ z
  refine ⟨z',?_,?_⟩
  · ext m x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app u m) (show (E ⊗ C ⊗ U).obj m from (x.1.2,x.1.1,x.2))
  · have e : ((C ◁ k) ▷ V) ≫ z' = d' := by
      ext m x
      exact ConcreteCategory.congr_hom (NatTrans.congr_app t m) (show (B ⊗ C ⊗ V).obj m from (x.1.2,x.1.1,x.2))
    ext m x
    have eq := (ConcreteCategory.congr_hom (NatTrans.congr_app e m) (show ((C ⊗ B) ⊗ V).obj m from ((j.app m x.1.1,x.1.2),x.2)))
    have eq2 := (ConcreteCategory.congr_hom (NatTrans.congr_app r m) (show (A ⊗ B ⊗ V).obj m from (x.1.1,x.1.2,x.2)))
    exact eq.trans eq2

lemma change {j : A ⟶ C} {k : B ⟶ E} {P : (C ⟶ D) → Prop}
    (h : Relative j P) (a : A ≅ B) (c : C ≅ E) (w : j ≫ c.hom = a.hom ≫ k) :
    Relative k (fun f => P (c.hom ≫ f)) := by
  intro U V i _ f g hf e
  have p (x : Vertex U) : P (lift (𝟙 C) (SSet.const x) ≫ c.hom ▷ U ≫ f) := hf x
  have q : j ▷ U ≫ c.hom ▷ U ≫ f = A ◁ i ≫ a.hom ▷ V ≫ g := by
    rw [← comp_whiskerRight_assoc,w,comp_whiskerRight_assoc,e,whisker_exchange_assoc]
  obtain ⟨z,l,r⟩ := h i _ _ p q
  refine ⟨c.inv ▷ V ≫ z,?_,?_⟩
  · rw [whisker_exchange_assoc,l,← comp_whiskerRight_assoc,c.inv_hom_id,id_whiskerRight,Category.id_comp]
  · have t : k ≫ c.inv = a.inv ≫ j := by
      rw [Iso.eq_inv_comp,← Category.assoc,← w,Category.assoc,c.hom_inv_id,Category.comp_id]
    rw [← comp_whiskerRight_assoc,t,comp_whiskerRight_assoc,r,← comp_whiskerRight_assoc,
      a.inv_hom_id,id_whiskerRight,Category.id_comp]

lemma powerRelative {j : A ⟶ C} {P : (C ⟶ D) → Prop} (h : Relative j P) (n : ℕ) :
    Relative (powMap j n) (Separate P n) := by
  induction n with
  | zero =>
    intro U V i _ a b ha e
    let r : power C 0 ⟶ power A 0 :=
      { app := fun _ => ↾fun _ => fun x => Fin.elim0 x
        naturality := by intros; ext; funext x; exact Fin.elim0 x }
    have l : r ≫ powMap j 0 = 𝟙 _ := by ext; funext x; exact Fin.elim0 x
    have t : powMap j 0 ≫ r = 𝟙 _ := by ext; funext x; exact Fin.elim0 x
    refine ⟨r ▷ V ≫ b,?_,?_⟩
    · rw [whisker_exchange_assoc,← e,← comp_whiskerRight_assoc,l,id_whiskerRight,Category.id_comp]
    · rw [← comp_whiskerRight_assoc,t,id_whiskerRight,Category.id_comp]
  | succ n ih =>
    apply change (tensor h ih) (cons A n) (cons C n)
    ext m x; funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem compactPower {C D : SSet.{u+1}} (h : FilteredRestriction C)
    (hd : Presentable.{u+1,u} D) (n : ℕ) :
    Relative (powMap (compacts C).ι n)
      (Separate (D := D) PreservesFiltered n) :=
  powerRelative (ofTrivial _ _ (h D hd)) n

open MotMappingCore Pointwise Equivalences

lemma parameterLift {j : A ⟶ C} {P : (C ⟶ D) → Prop} (h : Relative j P)
    {U V : SSet.{v}} (i : U ⟶ V) [Mono i] (a : U ⟶ Mapping C D) (b : V ⟶ Mapping A D)
    (ha : ∀ x : Vertex U, P (unname (a.app _ x))) (e : a ≫ (pre j).app D = i ≫ b) :
    ∃ d : V ⟶ Mapping C D, i ≫ d = a ∧ d ≫ (pre j).app D = b := by
  have good (x : Vertex U) : P (lift (𝟙 C) (SSet.const x) ≫ uncurry a) := by
    have hx := ha x
    rw [unname,← SSet.const_comp,uncurry_natural_left] at hx
    exact hx
  obtain ⟨d,l,r⟩ := h i (uncurry a) (uncurry b) good
    (by rw [← uncurry_pre_app,e,uncurry_natural_left])
  refine ⟨curry d,uncurry_injective ?_,uncurry_injective ?_⟩
  · rw [uncurry_natural_left,uncurry_curry,l]
  · rw [uncurry_pre_app,uncurry_curry,r]

abbrev marked (P : (C ⟶ D) → Prop) := fullPart (Mapping C D) (fun x => P (unname x))
abbrev test (j : A ⟶ C) (P : (C ⟶ D) → Prop) :=
  fiberProduct ((marked P).ι ≫ (pre j).app D) (core (Mapping A D)).ι

lemma testKan [D.Quasicategory] {j : A ⟶ C} {P : (C ⟶ D) → Prop}
    (h : Relative j P) : KanComplex (test j P) := by
  have : (Mapping A D).Quasicategory := MotMappingCore.exponentials.2 _ _
  have := coreKan (D := Mapping A D)
  refine (HomotopicalAlgebra.isFibrant_iff _).2 ⟨?_⟩
  rw [modelCategoryQuillen.fibrations_eq]
  intro S T u hf
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t _} _ => ?_⟩
  cases n with
  | zero =>
    let z := MotKan.hornPoint.{v} i
    refine ⟨⟨SSet.const (t.app _ z),?_,by subsingleton⟩⟩
    rw [comp_const,← const_comp]
    conv_rhs => rw [← Category.id_comp t]
    congr 1
    ext m x
    exact Subtype.ext ((MotKan.horn_val i ((SSet.const (X := (Λ[1,i] : SSet)) z).app m x)).trans
      (MotKan.horn_val i x).symm)
  | succ n =>
    let a := t ≫ first _ _ ≫ (marked P).ι
    obtain ⟨b,e⟩ := KanComplex.hornFilling (t ≫ second _ _)
    have w : a ≫ (pre j).app D = (horn (n+2) i).ι ≫ b ≫ (core (Mapping A D)).ι := by
      rw [← Category.assoc (horn (n+2) i).ι,← e]
      ext m x
      exact (t.app _ x).property
    obtain ⟨d,l,r⟩ := parameterLift h (horn (n+2) i).ι a (b ≫ (core (Mapping A D)).ι) (fun x => onPart (P := fun y => P (unname y)) ((t.app _ x).val.1)) w
    have good (x : Vertex Δ[n+2]) : P (unname (d.app _ x)) := by
      let z : Vertex (horn (n+2) i : SSet) := ⟨x,by rw [horn_obj_zero]; trivial⟩
      change P (unname (((horn (n+2) i).ι ≫ d).app _ z))
      rw [l]
      exact onPart (P := fun y => P (unname y)) ((t.app _ z).val.1)
    let g := intoPart (P := fun x => P (unname x)) d good
    have k : g ≫ (marked P).ι ≫ (pre j).app D = b ≫ (core (Mapping A D)).ι := r
    refine ⟨⟨pairOver g b k,over_ext ?_ e.symm,by subsingleton⟩⟩
    exact (cancel_mono (marked P).ι).mp l

lemma landsInCore {X Y : SSet.{v}} [X.KanComplex] (f : X ⟶ Y) :
    Subcomplex.range f ≤ core Y := by
  rintro m _ ⟨z,rfl⟩ e
  rw [← NatTrans.naturality_apply]
  exact good_map _ (Comparison.kanGood _ _)

lemma reflectCore [D.Quasicategory] {j : A ⟶ C} {P : (C ⟶ D) → Prop}
    (h : Relative j P) {V : SSet.{v}} (d : V ⟶ Mapping C D)
    (b : V ⟶ (core (Mapping A D) : SSet)) (hd : ∀ x : Vertex V, P (unname (d.app _ x)))
    (w : d ≫ (pre j).app D = b ≫ (core (Mapping A D)).ι) :
    Subcomplex.range d ≤ core (Mapping C D) := by
  have := testKan h
  let f : test j P ⟶ Mapping C D := first _ _ ≫ (marked P).ι
  let g := intoPart (P := fun y => P (unname y)) d hd
  let e : V ⟶ test j P := pairOver g b w
  rintro m _ ⟨x,rfl⟩
  exact landsInCore f m ⟨e.app _ x,rfl⟩

/-- With all vertices prescribed, equivalences on the compact restriction
lift to equivalences on the entire source, relative to the input parameters. -/
theorem coreLift [D.Quasicategory] {j : A ⟶ C} {P : (C ⟶ D) → Prop}
    (h : Relative j P) {U V : SSet.{v}} (i : U ⟶ V) [Mono i]
    (hi : Function.Surjective (i.app (op ⦋0⦌)))
    (a : U ⟶ (core (Mapping C D) : SSet)) (b : V ⟶ (core (Mapping A D) : SSet))
    (ha : ∀ x : Vertex U, P (unname (a.app _ x).val))
    (e : (a ≫ (core (Mapping C D)).ι) ≫ (pre j).app D = i ≫ b ≫ (core (Mapping A D)).ι) :
    ∃ d : V ⟶ (core (Mapping C D) : SSet), i ≫ d = a ∧
      (d ≫ (core (Mapping C D)).ι) ≫ (pre j).app D = b ≫ (core (Mapping A D)).ι ∧
      ∀ x : Vertex V, P (unname (d.app _ x).val) := by
  obtain ⟨d,l,r⟩ := parameterLift h i (a ≫ (core (Mapping C D)).ι)
    (b ≫ (core (Mapping A D)).ι) ha e
  have hd (x : Vertex V) : P (unname (d.app _ x)) := by
    obtain ⟨y,rfl⟩ := hi x
    change P (unname ((i ≫ d).app _ y))
    rw [l]
    exact ha y
  refine ⟨Subcomplex.lift d (reflectCore h d b hd r),?_,r,hd⟩
  exact (cancel_mono (core (Mapping C D)).ι).mp l

def tuple {n : ℕ} (f : Fin n → (A ⟶ D)) : A ⟶ power D n where
  app m := ↾fun x i => (f i).app m x
  naturality := by
    intro m l t
    ext x; funext i
    exact NatTrans.naturality_apply (f i) t x

lemma tuple_ext {n : ℕ} {f g : A ⟶ power D n}
    (h : ∀ i, f ≫ coord D i = g ≫ coord D i) : f = g := by
  ext m x; funext i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) m) x

lemma powerQuasi [D.Quasicategory] (n : ℕ) : (power D n).Quasicategory := by
  constructor
  intro k i a l r
  choose b h using fun t : Fin n => Quasicategory.hornFilling l r (a ≫ coord D t)
  exact ⟨tuple b,tuple_ext fun t => h t⟩

lemma outputRelative {j : A ⟶ C} {Q : (C ⟶ D) → Prop} (h : Relative j Q) (m : ℕ) :
    Relative j (fun f : C ⟶ power D m => ∀ t, Q (f ≫ coord D t)) := by
  intro U V i _ a b ha e
  choose d l r using fun t : Fin m => h i (a ≫ coord D t) (b ≫ coord D t)
    (fun x => by rw [← Category.assoc]; exact ha x t)
    (by rw [← Category.assoc,e,Category.assoc])
  exact ⟨tuple d,tuple_ext fun t => l t,tuple_ext fun t => r t⟩

abbrev SpaceOf (A B : SSet.{v}) := (core (Mapping A B) : SSet)
lemma spaceKan (A B : SSet.{v}) [B.Quasicategory] : (SpaceOf A B).KanComplex := by
  have : (Mapping A B).Quasicategory := exponentials.2 _ _
  exact coreKan

open CategoryHorn.LeftHorn
variable {X Y Z : SSet.{v}}
def act [B.Quasicategory] (f : C ⟶ A) (g : B ⟶ D) : SpaceOf A B ⟶ SpaceOf C D :=
  have := spaceKan A B
  Subcomplex.lift ((core _).ι ≫ (pre f).app B ≫ (ihom C).map g) (landsInCore _)

@[reassoc] lemma act_val [B.Quasicategory] (f : C ⟶ A) (g : B ⟶ D) :
    act f g ≫ (core _).ι = (core _).ι ≫ (pre f).app B ≫ (ihom C).map g := rfl

lemma act_comp [B.Quasicategory] [D.Quasicategory] (f : C ⟶ A) (g : B ⟶ D)
    (h : X ⟶ C) (k : D ⟶ Y) : act f g ≫ act h k = act (h ≫ f) (g ≫ k) := by
  apply (cancel_mono (core _).ι).mp
  rw [Category.assoc,act_val,act_val_assoc,act_val,pre_map,NatTrans.comp_app,
    Functor.map_comp,Category.assoc,← Category.assoc ((ihom C).map g),← pre_comm_ihom_map,Category.assoc]

lemma act_id [B.Quasicategory] : act (𝟙 A) (𝟙 B) = 𝟙 _ := by
  apply (cancel_mono (core _).ι).mp
  rw [act_val,pre_id,CategoryTheory.Functor.map_id,NatTrans.id_app,Category.id_comp,Category.comp_id,Category.id_comp]

def composeCore (A B D : SSet.{v})
    [B.Quasicategory] [D.Quasicategory] : SpaceOf A B ⊗ SpaceOf B D ⟶ SpaceOf A D :=
  have := spaceKan A B
  have := spaceKan B D
  have : (SpaceOf A B ⊗ SpaceOf B D).KanComplex := productKan
  Subcomplex.lift (((core _).ι ⊗ₘ (core _).ι) ≫ MonoidalClosed.comp A B D) (landsInCore _)

lemma composeLeft (f : A ⟶ B) (q : X ⟶ Mapping B D) :
    lift (SSet.const (Named f)) q ≫ MonoidalClosed.comp A B D = q ≫ (pre f).app D := by
  apply uncurry_injective
  rw [comp_eq,uncurry_natural_left,uncurry_curry,uncurry_pre_app,uncurry_eq,compTranspose]
  have e : uncurry (SSet.const (X := X) (Named f)) = fst _ _ ≫ f := by
    rw [constName,uncurry_natural_left,name,uncurry_curry]
    rfl
  rw [uncurry_eq] at e
  change lift (A ◁ (SSet.const (X := X) (Named f)) ≫ (ihom.ev A).app B)
    (snd _ _ ≫ q) ≫ (ihom.ev B).app D = _
  rw [e]
  rfl

lemma composeRight (p : X ⟶ Mapping A B) (g : B ⟶ D) :
    lift p (SSet.const (Named g)) ≫ MonoidalClosed.comp A B D = p ≫ (ihom A).map g := by
  apply uncurry_injective
  rw [comp_eq,uncurry_natural_left,uncurry_curry,uncurry_natural_right,uncurry_eq,compTranspose]
  have e : uncurry (SSet.const (X := X) (Named g)) = fst _ _ ≫ g := by
    rw [constName,uncurry_natural_left,name,uncurry_curry]
    rfl
  rw [uncurry_eq] at e
  change lift (A ◁ p ≫ (ihom.ev A).app B) (snd _ _) ≫
    (B ◁ (SSet.const (X := X) (Named g)) ≫ (ihom.ev B).app D) = _
  rw [e]
  rfl

def vary [A.Quasicategory] [B.Quasicategory] [D.Quasicategory]
    (p : Δ[1] ⟶ SpaceOf C A) (q : Δ[1] ⟶ SpaceOf B D) :
    SpaceOf A B ⊗ Δ[1] ⟶ SpaceOf C D :=
  lift (lift (snd _ _ ≫ p) (fst _ _) ≫ composeCore C A B) (snd _ _ ≫ q) ≫ composeCore C B D

lemma varyEnd [A.Quasicategory] [B.Quasicategory] [D.Quasicategory]
    (p : Δ[1] ⟶ SpaceOf C A) (q : Δ[1] ⟶ SpaceOf B D) (i : Fin 2)
    (f : C ⟶ A) (g : B ⟶ D)
    (h : p.app _ (stdSimplex.obj₀Equiv.symm i) = namedCore f)
    (k : q.app _ (stdSimplex.obj₀Equiv.symm i) = namedCore g) :
    MotKan.endpoint _ i ≫ vary p q = act f g := by
  apply (cancel_mono (core _).ι).mp
  rw [Category.assoc,act_val]
  let t := stdSimplex.obj₀Equiv.symm i
  change lift (lift (SSet.const t ≫ p ≫ (core _).ι) (core _).ι ≫ MonoidalClosed.comp C A B)
    (SSet.const t ≫ q ≫ (core _).ι) ≫ MonoidalClosed.comp C B D = _
  unfold t
  rw [← Category.assoc (SSet.const _) p,← Category.assoc (SSet.const _) q,
    SSet.const_comp,h,SSet.const_comp,SSet.const_comp,k,SSet.const_comp]
  change lift (lift (SSet.const (Named f)) (core _).ι ≫ MonoidalClosed.comp C A B)
    (SSet.const (Named g)) ≫ MonoidalClosed.comp C B D = _
  rw [composeRight,composeLeft,Category.assoc]
open MotKan Limits
variable {U V : SSet.{v}}

def RelPath (i : U ⟶ V) (f g : V ⟶ X) :=
  ∃ K : V ⊗ Δ[1] ⟶ X, ι₀ ≫ K = f ∧ ι₁ ≫ K = g ∧ (i ▷ _) ≫ K = fst _ _ ≫ i ≫ g

lemma slide [X.KanComplex] (i : U ⟶ V) [Mono i] (K L : V ⊗ Δ[1] ⟶ X)
    (h : (i ▷ _) ≫ K = (i ▷ _) ≫ L) (a b : Fin 2)
    (p : RelPath i (endpoint V a ≫ K) (endpoint V a ≫ L)) :
    RelPath i (endpoint V b ≫ K) (endpoint V b ≫ L) := by
  let D := Subcomplex.range i
  have ep : Epi (Subcomplex.toRange i ▷ Δ[1]) := (tensorRight Δ[1]).map_epi _
  have eq (f g : V ⊗ Δ[1] ⟶ X) (e : (i ▷ _) ≫ f = (i ▷ _) ≫ g) :
      (D.ι ▷ _) ≫ f = (D.ι ▷ _) ≫ g := by
    apply (cancel_epi (Subcomplex.toRange i ▷ Δ[1])).mp
    rw [← comp_whiskerRight_assoc,← comp_whiskerRight_assoc]
    exact e
  obtain ⟨R,r,s,t⟩ := p
  let T := SSet.boundary.{v} 1
  let W := D.unionProd T
  let j := Subcomplex.unionProd.ι₁ D T
  let k := Subcomplex.unionProd.ι₂ D T
  let u := Subcomplex.unionProd.isPushout D T
  let v := u.map (tensorRight Δ[1])
  let F := interchange V ≫ both K L
  let G := (fst _ Δ[1] ▷ Δ[1]) ≫ (D.ι ▷ _) ≫ L
  have w : ((D.ι ▷ (T : SSet)) ▷ Δ[1]) ≫ F = (((D : SSet) ◁ T.ι) ▷ Δ[1]) ≫ G := by
    apply sideExt
    · exact eq _ _ h
    · rfl
  let M := v.desc _ _ w
  have mj : (j ▷ _) ≫ M = F := v.inl_desc _ _ w
  have mk : (k ▷ _) ≫ M = G := v.inr_desc _ _ w
  have ma : endpoint _ a ≫ M = W.ι ≫ R := by
    apply u.hom_ext
    · change j ≫ _ = j ≫ _
      rw [← Category.assoc,show j ≫ endpoint _ a = endpoint _ a ≫ j ▷ Δ[1] from rfl,Category.assoc,mj]
      apply both_ext
      · exact r.symm
      · exact s.symm
    · change k ≫ _ = k ≫ _
      rw [← Category.assoc,show k ≫ endpoint _ a = endpoint _ a ≫ k ▷ Δ[1] from rfl,Category.assoc,mk]
      exact (eq R (fst _ _ ≫ endpoint _ a ≫ L) t).symm
  obtain ⟨N,_,n,_⟩ := prism W (terminal.from X) a R M (terminal.from _)
    (by simp) (by simp) ma
  have pull {A B : SSet.{v}} (f : A ⟶ B) (g : B ⊗ Δ[1] ⟶ X) :
      f ≫ endpoint B b ≫ g = endpoint A b ≫ f ▷ Δ[1] ≫ g := rfl
  refine ⟨endpoint _ b ≫ N,?_,?_,?_⟩
  · change (ins V 0 ≫ j ≫ W.ι) ≫ endpoint _ b ≫ N = _
    rw [Category.assoc,Category.assoc,pull W.ι,n,pull j,mj]
    rfl
  · change (ins V 1 ≫ j ≫ W.ι) ≫ endpoint _ b ≫ N = _
    rw [Category.assoc,Category.assoc,pull W.ι,n,pull j,mj]
    rfl
  · change (Subcomplex.toRange i ▷ Δ[1] ≫ k ≫ W.ι) ≫ endpoint _ b ≫ N = _
    rw [Category.assoc,Category.assoc,pull W.ι,n,pull k,mk]
    rfl

def Deforms (f g : X ⟶ Y) := ∃ H : X ⊗ Δ[1] ⟶ Y, ι₀ ≫ H = f ∧ ι₁ ≫ H = g

lemma reflect [X.KanComplex] (i : U ⟶ V) [Mono i] (f : X ⟶ Y) (g : Y ⟶ X)
    (h : Deforms (f ≫ g) (𝟙 X)) {a b : V ⟶ X} (e : i ≫ a = i ≫ b)
    (p : RelPath i (a ≫ f) (b ≫ f)) : RelPath i a b := by
  obtain ⟨H,l,r⟩ := h
  obtain ⟨K,s,t,w⟩ := p
  have q : RelPath i (ι₀ ≫ a ▷ _ ≫ H) (ι₀ ≫ b ▷ _ ≫ H) := by
    rw [ι₀_comp_assoc,ι₀_comp_assoc,l]
    refine ⟨K ≫ g,?_,?_,?_⟩ <;> simp only [← Category.assoc,s,t,w]
  have z := slide i (a ▷ _ ≫ H) (b ▷ _ ≫ H)
    (by rw [← comp_whiskerRight_assoc,e,comp_whiskerRight_assoc]) 0 1 q
  change RelPath i (ι₁ ≫ a ▷ _ ≫ H) (ι₁ ≫ b ▷ _ ≫ H) at z
  rwa [ι₁_comp_assoc,ι₁_comp_assoc,r,Category.comp_id,Category.comp_id] at z

lemma constantPath (i : U ⟶ V) (d : V ⟶ X) : RelPath i d d := ⟨fst _ _ ≫ d,rfl,rfl,rfl⟩

lemma liftEquiv [X.KanComplex] [Y.KanComplex] (i : U ⟶ V) [Mono i]
    (f : X ⟶ Y) (g : Y ⟶ X) (h : Deforms (𝟙 X) (f ≫ g)) (k : Deforms (g ≫ f) (𝟙 Y))
    (a : U ⟶ X) (b : V ⟶ Y) (e : a ≫ f = i ≫ b) :
    ∃ d : V ⟶ X, i ≫ d = a ∧ RelPath i (d ≫ f) b := by
  obtain ⟨H,l,r⟩ := h
  obtain ⟨K,s,t⟩ := extendHomotopy i (b ≫ g) (a ▷ _ ≫ H)
    (by rw [ι₁_comp_assoc,r,← Category.assoc,e,Category.assoc])
  let d := ι₀ ≫ K
  have w : i ≫ d = a := by unfold d; rw [← ι₀_comp_assoc,t,ι₀_comp_assoc,l,Category.comp_id]
  refine ⟨d,w,reflect i g f k (by rw [← Category.assoc,w,e]) ?_⟩
  have q : RelPath i (ι₀ ≫ d ▷ _ ≫ H) (ι₀ ≫ K) := by
    rw [ι₀_comp_assoc,l,Category.comp_id]
    exact constantPath i d
  have z := slide i (d ▷ _ ≫ H) K (by rw [← comp_whiskerRight_assoc,w,t]) 0 1 q
  change RelPath i (ι₁ ≫ d ▷ _ ≫ H) (ι₁ ≫ K) at z
  rwa [ι₁_comp_assoc,r,← Category.assoc,s] at z

lemma transfer [X.KanComplex] [Y.KanComplex] [A.KanComplex] [B.KanComplex]
    (p : X ⟶ Y) (q : A ⟶ B) (f : X ⟶ A) (g : A ⟶ X) (j : Y ⟶ B) (k : B ⟶ Y)
    (l : Deforms (𝟙 X) (f ≫ g)) (r : Deforms (g ≫ f) (𝟙 A))
    (t : Deforms (j ≫ k) (𝟙 Y)) (w : Deforms (f ≫ q) (p ≫ j))
    (i : U ⟶ V) [Mono i] (a : U ⟶ X) (b : V ⟶ Y) (e : a ≫ p = i ≫ b)
    (solve : ∀ c : V ⟶ B, (a ≫ f) ≫ q = i ≫ c → ∃ d : V ⟶ A, i ≫ d = a ≫ f ∧ d ≫ q = c) :
    ∃ d : V ⟶ X, i ≫ d = a ∧ RelPath i (d ≫ p) b := by
  obtain ⟨H,h₀,h₁⟩ := w
  obtain ⟨K,s,u⟩ := extendHomotopy i (b ≫ j) (a ▷ _ ≫ H)
    (by rw [ι₁_comp_assoc,h₁,← Category.assoc,e,Category.assoc])
  obtain ⟨c,v,z⟩ := solve (ι₀ ≫ K)
    (by rw [← ι₀_comp_assoc,u,ι₀_comp_assoc,h₀,Category.assoc])
  obtain ⟨d,m,R,o,n,bound⟩ := liftEquiv i f g l r a c v.symm
  refine ⟨d,m,reflect i j k t (by rw [← Category.assoc,m,e]) ?_⟩
  have init : RelPath i (ι₀ ≫ d ▷ _ ≫ H) (ι₀ ≫ K) := by
    rw [ι₀_comp_assoc,h₀,← Category.assoc,← z]
    refine ⟨R ≫ q,?_,?_,?_⟩
    · rw [← Category.assoc,o]
    · rw [← Category.assoc,n]
    · rw [← Category.assoc,bound]; simp only [Category.assoc]
  have res := slide i (d ▷ _ ≫ H) K (by rw [← comp_whiskerRight_assoc,m,u]) 0 1 init
  change RelPath i (ι₁ ≫ d ▷ _ ≫ H) (ι₁ ≫ K) at res
  rwa [ι₁_comp_assoc,h₁,← Category.assoc,s] at res

lemma varyAct [A.Quasicategory] [B.Quasicategory] [D.Quasicategory]
    {f f' : C ⟶ A} {g g' : B ⟶ D} (h : NaturallyEquivalent f f') (k : NaturallyEquivalent g g') :
    Deforms (act f g) (act f' g') := by
  obtain ⟨p,l,r⟩ := pathCore f f' h
  obtain ⟨q,s,t⟩ := pathCore g g' k
  exact ⟨vary p q,varyEnd p q 0 _ _ l s,varyEnd p q 1 _ _ r t⟩

lemma squareInv (a : X ⟶ Y) (j : A ⟶ C) (x : X ⟶ A) (y : Y ⟶ C)
    (s : A ⟶ X) (r : C ⟶ Y) (l : NaturallyEquivalent (s ≫ x) (𝟙 _))
    (k : NaturallyEquivalent (y ≫ r) (𝟙 _))
    (w : NaturallyEquivalent (a ≫ y) (x ≫ j)) :
    NaturallyEquivalent (j ≫ r) (s ≫ a) := by
  have h := MotYonedaFree.whisker l (𝟙 A) (j ≫ r)
  have t := MotYonedaFree.whisker k (s ≫ a) (𝟙 Y)
  have v := MotYonedaFree.whisker w s r
  simp only [Category.id_comp,Category.comp_id,Category.assoc] at h t v
  exact ⟨h.some.symm ≪≫ v.some.symm ≪≫ t.some⟩

lemma actPre [D.Quasicategory] (j : A ⟶ C) :
    act j (𝟙 D) ≫ (core _).ι = (core _).ι ≫ (pre j).app D := by
  rw [act_val,CategoryTheory.Functor.map_id,Category.comp_id]

lemma actVertex [B.Quasicategory] (f : C ⟶ A) (g : B ⟶ D)
    (v : Vertex (SpaceOf A B)) :
    unname ((act f g).app _ v).val = f ≫ unname v.val ≫ g := by
  change unname (((ihom C).map g).app _ (((pre f).app B).app _ v.val)) = _
  conv_lhs => rw [← namedUnname v.val,namedPre,namedPost,unnameNamed,Category.assoc]

lemma transportCore [A.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]
    (a : X ⟶ Y) (j : A ⟶ C) (x : X ⟶ A) (y : Y ⟶ C) (z : Z ⟶ D)
    (r : C ⟶ Y) (hx : CategoricalEquivalence x) (hz : CategoricalEquivalence z)
    (l : NaturallyEquivalent (y ≫ r) (𝟙 _)) (k : NaturallyEquivalent (r ≫ y) (𝟙 _))
    (w : NaturallyEquivalent (a ≫ y) (x ≫ j)) {Q : (C ⟶ D) → Prop} (h : Relative j Q) :
    CoreLiftUpTo a Z (fun f => Q (r ≫ f ≫ z)) := by
  obtain ⟨s,hs,ht⟩ := hx
  obtain ⟨t,hu,hv⟩ := hz
  have := spaceKan Y Z
  have := spaceKan X Z
  have := spaceKan C D
  have := spaceKan A D
  intro U V i _ hi b c hb e
  have L : Deforms (𝟙 _) (act r z ≫ act y t) := by
    rw [act_comp,← act_id (A := Y) (B := Z)]
    exact varyAct ⟨l.some.symm⟩ ⟨hu.some.symm⟩
  have R : Deforms (act y t ≫ act r z) (𝟙 _) := by
    rw [act_comp,← act_id (A := C) (B := D)]
    exact varyAct k hv
  have T : Deforms (act s z ≫ act x t) (𝟙 _) := by
    rw [act_comp,← act_id (A := X) (B := Z)]
    exact varyAct hs hu
  have W : Deforms (act r z ≫ act j (𝟙 D)) (act a (𝟙 Z) ≫ act s z) := by
    rw [act_comp,act_comp,Category.comp_id,Category.id_comp]
    exact varyAct (squareInv a j x y s r ht l w) ⟨Iso.refl _⟩
  have E : b ≫ act a (𝟙 Z) = i ≫ c := by
    apply (cancel_mono (core _).ι).mp
    rw [Category.assoc,actPre,Category.assoc,e]
  have solve (d : V ⟶ SpaceOf A D) (p : (b ≫ act r z) ≫ act j (𝟙 D) = i ≫ d) :
      ∃ u : V ⟶ SpaceOf C D, i ≫ u = b ≫ act r z ∧ u ≫ act j (𝟙 D) = d := by
    have good (v : Vertex U) : Q (unname (((b ≫ act r z).app _ v).val)) := by
      change Q (unname ((act r z).app _ (b.app _ v)).val)
      rw [actVertex]
      exact hb v
    obtain ⟨u,hu,he,_⟩ := coreLift h i hi (b ≫ act r z) d good
      (by rw [Category.assoc,← actPre,← Category.assoc,p,Category.assoc])
    refine ⟨u,hu,(cancel_mono (core _).ι).mp ?_⟩
    rw [Category.assoc,actPre,← Category.assoc,he]
  obtain ⟨d,hd,H,u,v,o⟩ := transfer _ _ _ _ _ _ L R T W i b c E solve
  exact ⟨d,H,hd,by rw [← Category.assoc,u,Category.assoc,actPre],v,o⟩

theorem localLift : Expected.localLift.{u} := by
  intro T R _ _ h hd n m X Y Z _ _ _ x y z hx _ hz r l k a w
  have : (compacts T : SSet).Quasicategory := fullQuasi _
  have := powerQuasi (D := (compacts T : SSet)) n
  have := powerQuasi (D := T) n
  have := powerQuasi (D := R) m
  let Q := fun f : power T n ⟶ power R m => ∀ i : Fin m, Separate PreservesFiltered n (f ≫ coord R i)
  have eq : P r z = fun f => Q (r ≫ f ≫ z) := by
    funext f
    simp only [P,Q,Category.assoc]
  rw [eq]
  intro U V i
  exact transportCore (Q := Q) a (powMap (compacts T).ι n) x y z r hx hz l k w
    (outputRelative (compactPower h hd n) m) i

end SeveralVariables
end GeoVolumeTwo.MotExtensionStrongRestriction
