import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayOperations
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYoneda
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay
open Mot Mot.Yoneda Mot.Day MotYonedaFree.Transport

variable {X P E T : SSet.{v}}

/-- Evaluate a natural equivalence in an arbitrary family. -/
lemma specialize {a b : P ⟶ E} (h : NaturallyEquivalent a b) (f : T ⟶ P) :
    NaturallyEquivalent (f ≫ a) (f ≫ b) := by
  unfold NaturallyEquivalent
  rw [← MotYonedaFree.namedPre, ← MotYonedaFree.namedPre f b]
  exact MotYonedaFree.transportIso ((MonoidalClosed.pre f).app E) h

lemma point {a b : T ⟶ Mapping X E} (h : NaturallyEquivalent a b) (t : Vertex T) :
    NaturallyEquivalent (unname (a.app _ t)) (unname (b.app _ t)) := by
  unfold NaturallyEquivalent
  rw [namedUnname, namedUnname]
  have k := MotYonedaFree.transportIso (Diagram.evaluate (Mapping X E) t) h
  rw [MotYonedaFree.Contraction.evalNamed, MotYonedaFree.Contraction.evalNamed] at k
  exact k

lemma extension (y : X ⟶ P) (hy : CategoricalEquivalence (restrict.{u,v} y E))
    (a : X ⟶ E) :
    ∃ b : P ⟶ E, Relations.Preserves.{v,u} b ∧ NaturallyEquivalent (y ≫ b) a := by
  obtain ⟨s,_,r⟩ := hy
  let z : Vertex (left.{u,v} P E) := s.app _ (Named a)
  refine ⟨unname z.val, z.property (𝟙 _), ?_⟩
  have h := point r (Named a)
  change NaturallyEquivalent (unname (((MonoidalClosed.pre y).app E).app _ z.val))
    (unname (Named a)) at h
  unfold unname at *
  rw [← SSet.const_comp, uncurry_pre_app, MotMappingCore.constName, uncurry_natural_left,
    name, uncurry_curry] at h
  exact h

/-- Extend a whole family of functors by choosing a single inverse of
restriction. The comparison is a natural equivalence in the parameter. -/
theorem extendFamily (y : X ⟶ P) (hy : free.{u,v} y)
    [E.Quasicategory] (hc : HasSmallColimits.{v,u} E) (a : T ⟶ Mapping X E) :
    ∃ b : T ⟶ Mapping P E, (∀ t : Vertex T, Relations.Preserves.{v,u} (unname (b.app _ t))) ∧
      NaturallyEquivalent (b ≫ (MonoidalClosed.pre y).app E) a := by
  obtain ⟨s,_,r⟩ := hy E hc
  refine ⟨a ≫ s ≫ (colimitFunctors.{u,v} P E).ι, fun t => ?_, ?_⟩
  · exact (s.app _ (a.app _ t)).property (𝟙 _)
  · simpa only [Category.assoc, Category.comp_id] using specialize r a

/-- First extend into the diagram category, then extend the other
variable. The middle comparison retains the first cocontinuous family. -/
theorem iterate (y : X ⟶ P) (hy : free.{u,v} y)
    [E.Quasicategory] (hc : HasSmallColimits.{v,u} E) (hm : HasSmallColimits.{v,u} (Mapping X E)) (a : X ⟶ Mapping X E) :
    ∃ (b : P ⟶ Mapping X E) (d : P ⟶ Mapping P E),
      Relations.Preserves.{v,u} b ∧
      (∀ t : Vertex P, Relations.Preserves.{v,u} (unname (d.app _ t))) ∧
      NaturallyEquivalent (d ≫ (MonoidalClosed.pre y).app E) b ∧
      NaturallyEquivalent (y ≫ d ≫ (MonoidalClosed.pre y).app E) a := by
  have : (Mapping X E).Quasicategory := MotMappingCore.exponentials.2 X E
  obtain ⟨b,hb,eb⟩ := extension y (hy _ hm) a
  obtain ⟨d,hd,ed⟩ := extendFamily y hy hc b
  have h := specialize ed y
  exact ⟨b,d,hb,hd,ed,⟨h.some ≪≫ eb.some⟩⟩

lemma post {a b : T ⟶ P} (h : NaturallyEquivalent a b) (f : P ⟶ X) :
    NaturallyEquivalent (a ≫ f) (b ≫ f) := by
  unfold NaturallyEquivalent
  rw [← MotYonedaFree.namedPost, ← MotYonedaFree.namedPost b f]
  exact MotYonedaFree.transportIso ((ihom T).map f) h

def pair (X : SSet.{v}) : X ⊗ X ⟶ power X 2 where
  app _ := ↾fun p i => if i = 0 then p.1 else p.2
  naturality := by
    intro n m a
    ext p
    funext i
    change (if i = 0 then X.map a p.1 else X.map a p.2) = X.map a (if i = 0 then p.1 else p.2)
    split <;> rfl

def coordinate (X : SSet.{v}) (i : Fin 2) : power X 2 ⟶ X where
  app _ := ↾fun p => p i
  naturality _ _ _ := rfl

theorem tensorExists (F : SymmetricMonoidal.{v}) : ∃ t, Tensor F t := by
  obtain ⟨s,_,hs⟩ := F.property 2
  let k := pair (value F.val 1) ≫ s
  have proj (i : Fin 2) : NaturallyEquivalent (k ≫ projection F.val 2 i)
      (pair (value F.val 1) ≫ coordinate _ i) := by
    have h := post (specialize hs (pair _)) (coordinate _ i)
    simp only [Category.assoc, Category.id_comp] at h
    unfold k
    rw [Category.assoc]
    exact h
  exact ⟨k ≫ Monoidal.fold F.val, k, proj 0, proj 1, ⟨Iso.refl _⟩⟩

/-- Uncurrying preserves equivalences, including those comparing a
restriction on both variables with the original bifunctor. -/
def flatten (X T E : SSet.{v}) :
    Mapping T (Mapping X E) ⟶ Mapping (X ⊗ T) E :=
  curry ((α_ X T _).hom ≫ uncurry (uncurry (𝟙 (Mapping T (Mapping X E)))))

lemma flattenNamed (a : T ⟶ Mapping X E) :
    (flatten X T E).app _ (Named a) = Named (uncurry a) := by
  have h : name a ≫ flatten X T E = name (uncurry a) := by
    apply uncurry_injective
    rw [flatten, uncurry_natural_left, uncurry_curry, name, name, uncurry_curry]
    have e := uncurry_natural_left (name a) (𝟙 (Mapping T (Mapping X E)))
    rw [Category.comp_id] at e
    have k := uncurry_natural_left (T ◁ name a) (uncurry (𝟙 (Mapping T (Mapping X E))))
    rw [← e, name, uncurry_curry, uncurry_natural_left] at k
    rw [← Category.assoc]
    exact (congrArg (fun f => (α_ X T (𝟙_ SSet)).hom ≫ f) k.symm)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit

lemma uncurryEquivalent {a b : T ⟶ Mapping X E} (h : NaturallyEquivalent a b) :
    NaturallyEquivalent (uncurry a) (uncurry b) := by
  unfold NaturallyEquivalent
  rw [← flattenNamed, ← flattenNamed b]
  exact MotYonedaFree.transportIso (flatten X T E) h

lemma slice (d : P ⟶ Mapping P E) (x : Vertex P) :
    lift (𝟙 P) (SSet.const x) ≫ uncurry d = unname (d.app _ x) := by
  rw [unname, ← SSet.const_comp, uncurry_natural_left, ← Category.assoc]
  rfl

theorem binary (y : X ⟶ P) (hy : free.{u,v} y)
    [E.Quasicategory] (hc : HasSmallColimits.{v,u} E)
    (hm : HasSmallColimits.{v,u} (Mapping X E)) (a : X ⊗ X ⟶ E) :
    ∃ (d : P ⊗ P ⟶ E) (b : P ⟶ Mapping X E),
      (∀ x : Vertex P, Relations.Preserves.{v,u} (lift (𝟙 P) (SSet.const x) ≫ d)) ∧
      Relations.Preserves.{v,u} b ∧
      NaturallyEquivalent ((y ▷ P) ≫ d) (uncurry b) ∧
      NaturallyEquivalent ((y ⊗ₘ y) ≫ d) a := by
  obtain ⟨b,d,hb,hd,ed,ea⟩ := iterate y hy hc hm (curry a)
  refine ⟨uncurry d, b, fun x => ?_, hb, ?_, ?_⟩
  · rw [slice]
    exact hd x
  · have h := uncurryEquivalent ed
    rw [uncurry_pre_app] at h
    exact h
  · have h := uncurryEquivalent ea
    rw [uncurry_natural_left, uncurry_pre_app, uncurry_curry, ← Category.assoc] at h
    exact h

/-- Apply the binary construction to the tensor of the given small
monoidal category in the chosen coordinates on its underlying category. -/
theorem onGenerators (F : SymmetricMonoidal.{v}) (e : X ⟶ value F.val 1)
    (y : X ⟶ P) (hy : free.{u,v} y) (r : value F.val 1 ⟶ X)
    [P.Quasicategory] (hc : HasSmallColimits.{v,u} P)
    (hm : HasSmallColimits.{v,u} (Mapping X P)) :
    ∃ (t : value F.val 1 ⊗ value F.val 1 ⟶ value F.val 1)
      (d : P ⊗ P ⟶ P) (b : P ⟶ Mapping X P),
      Tensor F t ∧
      (∀ x : Vertex P, Relations.Preserves.{v,u} (lift (𝟙 P) (SSet.const x) ≫ d)) ∧
      Relations.Preserves.{v,u} b ∧
      NaturallyEquivalent ((y ▷ P) ≫ d) (uncurry b) ∧
      NaturallyEquivalent ((y ⊗ₘ y) ≫ d) ((e ⊗ₘ e) ≫ t ≫ r ≫ y) := by
  obtain ⟨t,ht⟩ := tensorExists F
  obtain ⟨d,b,hd,hb,h1,h2⟩ := binary y hy hc hm ((e ⊗ₘ e) ≫ t ≫ r ≫ y)
  exact ⟨t,d,b,ht,hd,hb,h1,h2⟩

lemma preservesComp {a : T ⟶ X} {b : X ⟶ E}
    (ha : Relations.Preserves.{v,u} a) (hb : Relations.Preserves.{v,u} b) :
    Relations.Preserves.{v,u} (a ≫ b) := by
  intro J hs f c hc
  obtain ⟨d,⟨x,l⟩,hd⟩ := ha J hs f c hc
  obtain ⟨w,⟨z,m⟩,hw⟩ := hb J hs (f ≫ a) d hd
  refine ⟨w,⟨?_,?_⟩,hw⟩
  · rw [z,x]
    rfl
  · rw [m,l,Functor.map_comp,Functor.map_comp]
    rfl

/-- A sufficient criterion for the second variable. It only concerns the
ordinary extension operator, with no monoidal structure on P or E. -/
theorem separatelyOfExtension (y : X ⟶ P) (hy : free.{u,v} y)
    [E.Quasicategory] (hm : HasSmallColimits.{v,u} (Mapping X E))
    (s : Mapping X E ⟶ left.{u,v} P E)
    (hs : NaturallyEquivalent (s ≫ restrict.{u,v} y E) (𝟙 _))
    (he : ∀ x : Vertex P, Relations.Preserves.{v,u}
      (s ≫ (colimitFunctors.{u,v} P E).ι ≫ Diagram.evaluate E x))
    (a : X ⊗ X ⟶ E) :
    ∃ d : P ⊗ P ⟶ E, Separately.{u,v} d ∧ NaturallyEquivalent ((y ⊗ₘ y) ≫ d) a := by
  have : (Mapping X E).Quasicategory := MotMappingCore.exponentials.2 X E
  obtain ⟨b,hb,eb⟩ := extension y (hy _ hm) (curry a)
  let d := b ≫ s ≫ (colimitFunctors.{u,v} P E).ι
  refine ⟨uncurry d, fun x => ⟨?_,?_⟩,?_⟩
  · have k := uncurry_natural_left d (𝟙 (Mapping P E))
    rw [Category.comp_id] at k
    rw [k, ← Category.assoc]
    have eq : lift (SSet.const x) (𝟙 P) ≫ (P ◁ d) =
        d ≫ (λ_ _).inv ≫ (SSet.const (X := 𝟙_ SSet) x ▷ Mapping P E) := by
      ext n z <;> rfl
    rw [eq, Category.assoc, Category.assoc]
    simpa only [d, Category.assoc, Diagram.evaluate, MappingCore.evaluate] using
      preservesComp hb (he x)
  · rw [slice]
    exact (s.app _ (b.app _ x)).property (𝟙 _)
  · have h : NaturallyEquivalent (y ≫ d ≫ (MonoidalClosed.pre y).app E) (curry a) := by
      have k := specialize hs (y ≫ b)
      rw [Category.comp_id] at k
      exact ⟨k.some ≪≫ eb.some⟩
    have q := uncurryEquivalent h
    rw [uncurry_natural_left, uncurry_pre_app, uncurry_curry, ← Category.assoc] at q
    exact q

/-- Exponential transposition in a family, inverse to flatten. -/
def nest (X T E : SSet.{v}) :
    Mapping (X ⊗ T) E ⟶ Mapping T (Mapping X E) :=
  curry (curry ((α_ X T _).inv ≫ uncurry (𝟙 (Mapping (X ⊗ T) E))))

lemma nestNamed (a : X ⊗ T ⟶ E) :
    (nest X T E).app _ (Named a) = Named (curry a) := by
  have h : name a ≫ nest X T E = name (curry a) := by
    apply uncurry_injective
    rw [nest, uncurry_natural_left, uncurry_curry]
    conv_rhs => rw [name, uncurry_curry]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry]
    have e := uncurry_natural_left (name a) (𝟙 (Mapping (X ⊗ T) E))
    rw [Category.comp_id, name, uncurry_curry] at e
    rw [name, ← Category.assoc]
    exact (congrArg (fun f => (α_ X T (𝟙_ SSet)).inv ≫ f) e.symm)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit

lemma curryEquivalent {a b : X ⊗ T ⟶ E} (h : NaturallyEquivalent a b) :
    NaturallyEquivalent (curry a) (curry b) := by
  unfold NaturallyEquivalent
  rw [← nestNamed, ← nestNamed b]
  exact MotYonedaFree.transportIso (nest X T E) h

def familyLift (a : T ⟶ Mapping P E)
    (ha : ∀ t : Vertex T, Relations.Preserves.{v,u} (unname (a.app _ t))) :
    T ⟶ left.{u,v} P E :=
  MotYonedaFree.intoPart (P := preserves.{u,v}) a ha

theorem uniqueFamily (y : X ⟶ P) (hy : CategoricalEquivalence (restrict.{u,v} y E))
    {a b : T ⟶ Mapping P E}
    (ha : ∀ t : Vertex T, Relations.Preserves.{v,u} (unname (a.app _ t)))
    (hb : ∀ t : Vertex T, Relations.Preserves.{v,u} (unname (b.app _ t)))
    (h : NaturallyEquivalent (a ≫ (MonoidalClosed.pre y).app E)
        (b ≫ (MonoidalClosed.pre y).app E)) :
    NaturallyEquivalent a b := by
  obtain ⟨s,hs,_⟩ := hy
  let i := (colimitFunctors.{u,v} P E).ι
  have l := post (specialize hs (familyLift a ha)) i
  have r := post (specialize hs (familyLift b hb)) i
  have m := post h (s ≫ i)
  exact ⟨l.some.symm ≪≫ m.some ≪≫ r.some⟩

lemma sliceCurry (a : P ⊗ T ⟶ E) (t : Vertex T) :
    unname ((curry a).app _ t) = lift (𝟙 P) (SSet.const t) ≫ a := by
  rw [unname, ← SSet.const_comp, uncurry_natural_left, uncurry_curry, ← Category.assoc]
  rfl

theorem uniqueFirst (y : X ⟶ P) (hy : CategoricalEquivalence (restrict.{u,v} y E))
    {a b : P ⊗ T ⟶ E} (ha : LinearFirst.{u,v} a) (hb : LinearFirst.{u,v} b)
    (h : NaturallyEquivalent ((y ▷ T) ≫ a) ((y ▷ T) ≫ b)) :
    NaturallyEquivalent a b := by
  have step (f : P ⊗ T ⟶ E) :
      curry ((y ▷ T) ≫ f) = curry f ≫ (MonoidalClosed.pre y).app E := by
    apply uncurry_injective
    rw [uncurry_curry, uncurry_pre_app, uncurry_curry]
  have k := curryEquivalent h
  rw [step,step] at k
  have m := uniqueFamily y hy (fun t => by rw [sliceCurry]; exact ha t)
    (fun t => by rw [sliceCurry]; exact hb t) k
  simpa only [uncurry_curry] using uncurryEquivalent m

def switch (A B T : SSet.{v}) : A ⊗ (B ⊗ T) ⟶ B ⊗ (A ⊗ T) :=
  (α_ _ _ _).inv ≫ ((β_ A B).hom ▷ T) ≫ (α_ _ _ _).hom

def BilinearFamily (a : P ⊗ (P ⊗ T) ⟶ E) : Prop :=
  LinearFirst.{u,v} a ∧ LinearFirst.{u,v} (switch P P T ≫ a)

lemma linearParam {A B : SSet.{v}} (f : A ⟶ B) {a : P ⊗ B ⟶ E}
    (ha : LinearFirst.{u,v} a) : LinearFirst.{u,v} ((P ◁ f) ≫ a) := by
  intro x
  have k : lift (𝟙 P) (SSet.const x) ≫ (P ◁ f) = lift (𝟙 P) (SSet.const (f.app _ x)) := by
    rw [← SSet.const_comp]
    rfl
  rw [← Category.assoc,k]
  exact ha _

/-- The two restriction steps retain the parameter T and all of its arrows. -/
theorem uniqueBinaryFamily (y : X ⟶ P) (hy : CategoricalEquivalence (restrict.{u,v} y E))
    {a b : P ⊗ (P ⊗ T) ⟶ E} (ha : BilinearFamily.{u,v} a) (hb : BilinearFamily.{u,v} b)
    (h : NaturallyEquivalent ((y ⊗ₘ (y ▷ T)) ≫ a) ((y ⊗ₘ (y ▷ T)) ≫ b)) :
    NaturallyEquivalent a b := by
  have k := uniqueFirst y hy (linearParam (y ▷ T) ha.1) (linearParam (y ▷ T) hb.1) h
  have m := uniqueFirst y hy ha.2 hb.2 (specialize k (switch X P T))
  exact specialize m (switch P P T)

theorem uniqueBinary (y : X ⟶ P) (hy : CategoricalEquivalence (restrict.{u,v} y E))
    {a b : P ⊗ P ⟶ E} (ha : Separately.{u,v} a) (hb : Separately.{u,v} b)
    (h : NaturallyEquivalent ((y ⊗ₘ y) ≫ a) ((y ⊗ₘ y) ≫ b)) :
    NaturallyEquivalent a b := by
  have lin {f : P ⊗ P ⟶ E} (hf : Separately.{u,v} f) :
      LinearFirst.{u,v} f := fun t => (hf t).2
  have flip {f : P ⊗ P ⟶ E} (hf : Separately.{u,v} f) :
      LinearFirst.{u,v} ((β_ P P).hom ≫ f) := fun t => (hf t).1
  have k := uniqueFirst y hy (linearParam y (lin ha)) (linearParam y (lin hb)) h
  have m := uniqueFirst y hy (flip ha) (flip hb) (specialize k (β_ X P).hom)
  exact specialize m (β_ P P).hom

def substitute (y : X ⟶ P) (T : SSet.{v}) :
    ∀ n, inputs X T n ⟶ inputs P T n
  | 0 => 𝟙 T
  | n+1 => y ⊗ₘ substitute y T n

/-- Move one argument between the front of the list and the parameter.
The inverse puts it back in front. -/
def rotate (P A T : SSet.{v}) :
    ∀ n, inputs P (A ⊗ T) n ≅ A ⊗ inputs P T n
  | 0 => Iso.refl _
  | n+1 => whiskerLeftIso P (rotate P A T n) ≪≫
      (α_ P A _).symm ≪≫ whiskerRightIso (β_ P A) _ ≪≫ (α_ A P _)

lemma rotateSubstitute (y : X ⟶ P) (A T : SSet.{v}) (n : ℕ) :
    substitute y (A ⊗ T) n ≫ (rotate P A T n).hom =
    (rotate X A T n).hom ≫ (A ◁ substitute y T n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (y ⊗ₘ substitute y (A ⊗ T) n) ≫
        (P ◁ (rotate P A T n).hom) ≫ switch P A _ =
      ((X ◁ (rotate X A T n).hom) ≫ switch X A _) ≫ (A ◁ (y ⊗ₘ substitute y T n))
    rw [← Category.assoc]
    have k : (y ⊗ₘ substitute y (A ⊗ T) n) ≫ (P ◁ (rotate P A T n).hom) =
        y ⊗ₘ (substitute y (A ⊗ T) n ≫ (rotate P A T n).hom) := rfl
    rw [k,ih]
    rfl

def Multilinear (P T E : SSet.{v}) : ∀ n, (inputs P T n ⟶ E) → Prop
  | 0, _ => True
  | n+1, a => LinearFirst.{u,v} (P := P) (T := inputs P T n) a ∧
      Multilinear P (P ⊗ T) E n ((rotate P P T n).hom ≫ a)

/-- Two multilinear families agreeing on generators are naturally
equivalent. The parameter may itself be a category of diagrams. -/
theorem uniqueMultilinear (y : X ⟶ P) (hy : CategoricalEquivalence (restrict.{u,v} y E))
    (n : ℕ) {a b : inputs P T n ⟶ E}
    (ha : Multilinear.{u,v} P T E n a) (hb : Multilinear.{u,v} P T E n b)
    (h : NaturallyEquivalent (substitute y T n ≫ a) (substitute y T n ≫ b)) :
    NaturallyEquivalent a b := by
  induction n generalizing T with
  | zero => exact h
  | succ n ih =>
    rw [Multilinear] at ha hb
    change P ⊗ inputs P T n ⟶ E at a b
    have k := uniqueFirst y hy (linearParam (substitute y T n) ha.1)
      (linearParam (substitute y T n) hb.1) h
    have l := specialize k (rotate X P T n).hom
    rw [← Category.assoc, ← rotateSubstitute, Category.assoc,
        ← Category.assoc (rotate X P T n).hom, ← rotateSubstitute, Category.assoc] at l
    have m := ih ha.2 hb.2 l
    have q := specialize m (rotate P P T n).inv
    rw [Iso.inv_hom_id_assoc,Iso.inv_hom_id_assoc] at q
    exact q

section Pointwise
open MotMappingPointwise

theorem diagramColimits [E.Quasicategory] (hc : HasSmallColimits.{v,u} E)
    (T : SSet.{v}) : HasSmallColimits.{v,u} (Mapping T E) := by
  intro J hs f
  obtain ⟨c,hc',_⟩ := Family.jointOfFamily 0 f (hc J hs)
  exact ⟨c,hc'⟩

theorem pointwiseColimit [E.Quasicategory] (hc : HasSmallColimits.{v,u} E)
    {J : SSet.{v}} (hs : Small.{u} J.N) (f : J ⟶ Mapping T E)
    (c : Vertex (Mot.cocones f)) :
    IsColimit f c ↔ ∀ t : Vertex T, IsColimit (f ≫ Diagram.evaluate E t)
      ((mapCocone f (Diagram.evaluate E t)).app _ c) := by
  obtain ⟨d,hd,he⟩ := Family.jointOfFamily 0 f (hc J hs)
  have h (t : Vertex T) : IsColimit (f ≫ Diagram.evaluate E t)
      ((mapCocone f (Diagram.evaluate E t)).app _ d) := by
    obtain ⟨w,x,y,z⟩ := he t
    exact (imageCocone_iff _ _ _).mp ⟨w,⟨x,y⟩,z⟩
  simpa only [imageCocone_iff] using colimitDetection f d hd h c

theorem evalPreserves [E.Quasicategory] (hc : HasSmallColimits.{v,u} E)
    (t : Vertex T) : Relations.Preserves.{v,u} (Diagram.evaluate E t) := by
  intro J hs f c h
  exact (imageCocone_iff _ _ _).mpr ((pointwiseColimit hc hs f c).mp h t)

theorem preservesPointwise [E.Quasicategory] (hc : HasSmallColimits.{v,u} E)
    (a : X ⟶ Mapping T E) :
    Relations.Preserves.{v,u} a ↔
      ∀ t : Vertex T, Relations.Preserves.{v,u} (a ≫ Diagram.evaluate E t) := by
  refine ⟨fun ha t => preservesComp ha (evalPreserves hc t), ?_⟩
  intro h J hs f c hfc
  apply (imageCocone_iff _ _ _).mpr
  apply (pointwiseColimit hc hs _ _).mpr
  intro t
  have k := (imageCocone_iff _ _ _).mp (h t J hs f c hfc)
  have eq : (mapCocone f (a ≫ Diagram.evaluate E t)).app _ c =
      (mapCocone (f ≫ a) (Diagram.evaluate E t)).app _ ((mapCocone f a).app _ c) := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change ((ihom Δ[1]).map ((ihom J).map (a ≫ Diagram.evaluate E t))).app _ c.val.2 = _
      rw [Functor.map_comp,Functor.map_comp]
      rfl
  rw [← eq]
  exact k

end Pointwise

section Universes
open MotYonedaFree
universe w

/-- Present a small indexing shape in the universe of the unraised
presheaves, keeping all simplices and operators. -/
theorem smallModel (J : SSet.{v}) (h : Small.{u} J.N) :
    ∃ K : SSet.{u+1}, Small.{u} K.N ∧ Nonempty (Change J K) := by
  have lev : FunctorToTypes.Small.{u} J := by
    intro m
    let presentations := Σ z : J.N, m.unop ⟶ ⦋z.dim⦌
    let realize : presentations → J.obj m := fun p => J.map p.2.op p.1.simplex
    apply small_of_surjective (f := realize)
    intro x
    obtain ⟨n,θ,_,z,hz⟩ := J.exists_nonDegenerate (n := m.unop.len) x
    exact ⟨⟨SSet.N.mk _ z.property,θ⟩,hz.symm⟩
  have lev' : FunctorToTypes.Small.{u+1} J := by
    intro m
    have := lev m
    exact small_lift.{v,u+1,u} (J.obj m)
  let K : SSet.{u+1} := FunctorToTypes.shrink.{u+1} J
  let a : Change J K := {
    atLevel := fun n => equivShrink.{u+1} (J.obj n)
    natural := by
      intro n m i z
      change _ = equivShrink.{u+1} (J.obj m) (J.map i
        ((equivShrink.{u+1} (J.obj n)).symm (equivShrink.{u+1} (J.obj n) z)))
      rw [Equiv.symm_apply_apply] }
  exact ⟨K,a.smallN lev,⟨a⟩⟩

theorem changeColimits {C : SSet.{u+1}} {D : SSet.{w}} (e : Change C D)
    (hc : HasSmallColimits.{u+1,u} C) : HasSmallColimits.{w,u} D := by
  intro J hs f
  obtain ⟨K,hk,⟨a⟩⟩ := smallModel J hs
  obtain ⟨g,rfl⟩ := (Change.homEquiv a.symm e).surjective f
  obtain ⟨d,hd⟩ := hc K hk g
  exact ⟨_,Change.colimit (Change.matchMove a.symm e g) hd⟩

theorem presheafData (B : SSet.{u+1}) :
    (SSet.uliftFunctor.{v,u+1}.obj (presheaves B)).Quasicategory ∧
    HasSmallColimits.{max (u+1) v,u} (SSet.uliftFunctor.{v,u+1}.obj (presheaves B)) := by
  have : Spaces.{u}.Quasicategory := MotMapping.spaces.1
  have : (presheaves B).Quasicategory := MotMapping.exponentials.2 B.op Spaces
  let e := Change.up.{u+1,v} (presheaves B)
  exact ⟨e.quasi, changeColimits e (diagramColimits MotMapping.completeSpaces.2 B.op)⟩
end Universes

section Strict
open MotYonedaFree MotMappingPointwise.Family

/-- Boundary-relative extensions give a strict lift for arbitrary
simplicial parameter spaces, not just for individual functors. -/
theorem trivialRestriction (y : X ⟶ P) (h : ExtendsAlong.{v,u} y E) :
    Mot.Kan.Trivial (restrict.{u,v} y E) := by
  apply (MotKan.boundary _).mp
  intro n
  refine ⟨fun {a b} w => ?_⟩
  let i := (colimitFunctors.{u,v} P E).ι
  have hv (t : Vertex (∂Δ[n] : SSet)) :
      preserves.{u,v} ((curry (uncurry (a ≫ i))).app _ t) := by
    rw [curry_uncurry]
    exact onPart (P := preserves.{u,v}) (a.app _ t)
  have e : (y ▷ (∂Δ[n] : SSet)) ≫ uncurry (a ≫ i) =
      (X ◁ ∂Δ[n].ι) ≫ uncurry b := by
    rw [← uncurry_pre_app, ← uncurry_natural_left, Category.assoc]
    exact congrArg uncurry w.w
  obtain ⟨d,hd,hy,hv'⟩ := h n _ _ hv e
  refine ⟨⟨familyLift (curry d) hv', ?_, ?_⟩⟩
  · apply (cancel_mono i).mp
    change ∂Δ[n].ι ≫ curry d = a ≫ i
    rw [← curry_natural_left,hd,curry_uncurry]
  · change curry d ≫ (MonoidalClosed.pre y).app E = b
    apply uncurry_injective
    rw [uncurry_pre_app,uncurry_curry,hy]

open Limits in
theorem strictSection (y : X ⟶ P) (h : Mot.Kan.Trivial (restrict.{u,v} y E)) :
    ∃ s : Mapping X E ⟶ left.{u,v} P E, s ≫ restrict.{u,v} y E = 𝟙 _ := by
  have : HasLiftingProperty (initial.to (Mapping X E)) (restrict.{u,v} y E) :=
    h _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (initial.to _) (initial.to _) (restrict.{u,v} y E) (𝟙 _) := ⟨by simp⟩
  exact ⟨sq.lift,sq.fac_right⟩

/-- Closure under small pointwise colimits in a functor category.
This is the colimit-interchange step needed for separate preservation. -/
def ClosedUnderColimits (A E : SSet.{v}) : Prop :=
  ∀ (J : SSet.{v}), Small.{u} J.N → ∀ (f : J ⟶ Mapping A E)
    (c : Vertex (Mot.cocones f)), IsColimit f c →
    (∀ j : Vertex J, preserves.{u,v} (f.app _ j)) → preserves.{u,v} c.val.1

theorem preservesOnGenerators (y : X ⟶ P) (hd : dense.{u,v} y)
    {A : SSet.{v}} (h : ClosedUnderColimits.{u,v} A E) (f : P ⟶ Mapping A E)
    (hf : Relations.Preserves.{v,u} f)
    (hg : ∀ x : Vertex X, preserves.{u,v} (f.app _ (y.app _ x))) :
    ∀ p : Vertex P, preserves.{u,v} (f.app _ p) := by
  intro p
  obtain ⟨J,hs,_,t,_,c,e,_,hc⟩ := hd p
  obtain ⟨d,⟨z,_⟩,hcol⟩ := hf J hs _ c hc
  have k := h J hs _ d hcol (fun j => hg ((t ≫ first _ _).app _ j))
  rwa [z,e] at k

theorem sectionEvaluations [E.Quasicategory] (hc : HasSmallColimits.{v,u} E)
    (y : X ⟶ P) (hd : dense.{u,v} y)
    (h : ClosedUnderColimits.{u,v} (Mapping X E) E)
    (s : Mapping X E ⟶ left.{u,v} P E) (hs : s ≫ restrict.{u,v} y E = 𝟙 _) :
    ∀ p : Vertex P, Relations.Preserves.{v,u}
      (s ≫ (colimitFunctors.{u,v} P E).ι ≫ Diagram.evaluate E p) := by
  let a := s ≫ (colimitFunctors.{u,v} P E).ι
  have ha : Relations.Preserves.{v,u} (turn a) := by
    apply (preservesPointwise hc _).mpr
    intro t
    rw [Relative.atTurn]
    exact onPart (P := preserves.{u,v}) (s.app _ t)
  have hg (x : Vertex X) : preserves.{u,v} ((turn a).app _ (y.app _ x)) := by
    have k : y ≫ turn a = turn (𝟙 (Mapping X E)) := by
      have r := Relative.turnPrecomp a y
      rw [show a ≫ (MonoidalClosed.pre y).app E = 𝟙 _ from hs] at r
      rw [← r,turnTwice]
    change preserves.{u,v} ((y ≫ turn a).app _ x)
    rw [k,turnAt,Category.id_comp]
    change Relations.Preserves.{v,u} (unname (Named _))
    rw [unnameNamed]
    exact evalPreserves hc x
  intro p
  have hp := preservesOnGenerators y hd h _ ha hg p
  rw [turnAt] at hp
  change Relations.Preserves.{v,u} (unname (Named _)) at hp
  rw [unnameNamed] at hp
  exact hp

end Strict

section Binary
open MotYonedaFree MotMappingPointwise.Family

theorem strictBinary [E.Quasicategory] (hc : HasSmallColimits.{v,u} E)
    (y : X ⟶ P) (hd : dense.{u,v} y) (ht : Mot.Kan.Trivial (restrict.{u,v} y E))
    (h : ClosedUnderColimits.{u,v} (Mapping X E) E) (a : X ⊗ X ⟶ E) :
    ∃ d : P ⊗ P ⟶ E, Separately.{u,v} d ∧ (y ⊗ₘ y) ≫ d = a := by
  obtain ⟨s,hs⟩ := strictSection y ht
  let L := s ≫ (colimitFunctors.{u,v} P E).ι
  let b := curry ((β_ X X).hom ≫ a) ≫ L
  let d := turn b ≫ L
  have he := sectionEvaluations hc y hd h s hs
  have hb : Relations.Preserves.{v,u} (turn b) := by
    apply (preservesPointwise hc _).mpr
    intro t
    rw [Relative.atTurn]
    exact onPart (P := preserves.{u,v}) (s.app _ ((curry ((β_ X X).hom ≫ a)).app _ t))
  have e : L ≫ (MonoidalClosed.pre y).app E = 𝟙 _ := hs
  refine ⟨uncurry d,fun x => ⟨?_,?_⟩,?_⟩
  · rw [show lift (SSet.const x) (𝟙 P) = MotMappingPointwise.Family.insert x P from rfl,
      atK]
    have k := preservesComp hb (he x)
    exact k
  · rw [slice]
    exact onPart (P := preserves.{u,v}) (s.app _ ((turn b).app _ x))
  · have p : y ≫ turn b = curry a := by
      have k := Relative.turnPrecomp b y
      unfold b at k
      rw [Category.assoc,e,Category.comp_id] at k
      have l := congrArg (fun f => turn f) k

      rw [turnTwice,turn,turn,uncurry_curry] at l
      exact l
    have k : y ≫ d ≫ (MonoidalClosed.pre y).app E = curry a := by
      unfold d
      rw [Category.assoc,e,Category.comp_id,p]
    have l := congrArg (fun f => uncurry f) k

    rw [uncurry_natural_left,uncurry_pre_app,uncurry_curry] at l
    exact l
end Binary

lemma preSecond {a b : T ⟶ P} (h : NaturallyEquivalent a b) (d : X ⊗ P ⟶ E) :
    NaturallyEquivalent ((X ◁ a) ≫ d) ((X ◁ b) ≫ d) := by
  have k := uncurryEquivalent (post h (curry d))
  rw [uncurry_natural_left,uncurry_natural_left,uncurry_curry] at k
  exact k

lemma preBoth {a b : X ⟶ P} (h : NaturallyEquivalent a b) (d : P ⊗ P ⟶ E) :
    NaturallyEquivalent ((a ⊗ₘ a) ≫ d) ((b ⊗ₘ b) ≫ d) := by
  have k := specialize (preSecond h ((β_ P P).hom ≫ d)) (β_ X P).hom
  have l := specialize k (X ◁ a)
  have m := specialize (preSecond h d) (b ▷ X)
  exact ⟨l.some ≪≫ m.some⟩

theorem binaryThroughImage {A : SSet.{v}} [E.Quasicategory]
    (hc : HasSmallColimits.{v,u} E) (q : X ⟶ A) (hq : CategoricalEquivalence q)
    (i : A ⟶ P) (hd : dense.{u,v} i) (ht : Mot.Kan.Trivial (restrict.{u,v} i E))
    (h : ClosedUnderColimits.{u,v} (Mapping A E) E) (a : X ⊗ X ⟶ E) :
    ∃ d : P ⊗ P ⟶ E, Separately.{u,v} d ∧
      NaturallyEquivalent (((q ≫ i) ⊗ₘ (q ≫ i)) ≫ d) a := by
  obtain ⟨r,l,_⟩ := hq
  obtain ⟨d,hd',e⟩ := strictBinary hc i hd ht h ((r ⊗ₘ r) ≫ a)
  refine ⟨d,hd',?_⟩
  change NaturallyEquivalent ((q ⊗ₘ q) ≫ (i ⊗ₘ i) ≫ d) a
  rw [e]
  exact preBoth l a

section Presheaves
open MotYonedaFree
/-- The underlying bifunctor, including its comparison on both generators
and the intermediate colimit-preserving family. -/
theorem presheafOperation (B : SSet.{u+1}) [B.Quasicategory] (hs : Small.{u} B.N)
    (F : SymmetricMonoidal.{max (u+1) v}) (e : raised.{u,v} B ⟶ value F.val 1)
    (he : CategoricalEquivalence e) :
    ∃ y : B ⟶ presheaves B, represents y ∧ fullyFaithful y ∧ dense.{u,u+1} y ∧
    ∃ (r : value F.val 1 ⟶ raised.{u,v} B)
      (t : value F.val 1 ⊗ value F.val 1 ⟶ value F.val 1)
      (d : raised.{u,v} (presheaves B) ⊗ raised.{u,v} (presheaves B) ⟶
        raised.{u,v} (presheaves B))
      (b : raised.{u,v} (presheaves B) ⟶ Mapping (raised.{u,v} B) (raised.{u,v} (presheaves B))),
      let j := SSet.uliftFunctor.{v,u+1}.map y
      NaturallyEquivalent (e ≫ r) (𝟙 _) ∧ NaturallyEquivalent (r ≫ e) (𝟙 _) ∧
      Tensor F t ∧ LinearFirst.{u,_} d ∧ Relations.Preserves.{_,u} b ∧
      NaturallyEquivalent ((j ▷ _) ≫ d) (uncurry b) ∧
      NaturallyEquivalent ((j ⊗ₘ j) ≫ d) ((e ⊗ₘ e) ≫ t ≫ r ≫ j) := by
  obtain ⟨y,hr,hf,hd,hy⟩ := MotYoneda.yoneda.{u,v} B hs
  obtain ⟨r,l,k⟩ := he
  obtain ⟨hP,hc⟩ := presheafData.{u,v} B
  obtain ⟨t,d,b,ht,h1,h2,h3,h4⟩ :=
    onGenerators F e _ hy r hc (diagramColimits hc _)
  exact ⟨y,hr,hf,hd,r,t,d,b,l,k,ht,h1,h2,h3,h4⟩

abbrev imageCategory {B : SSet.{u+1}} (y : B ⟶ presheaves B) :=
  raised.{u,v} (MotYonedaFree.fullImage y).toSSet

theorem presheafRestriction {B : SSet.{u+1}} [B.Quasicategory] (hs : Small.{u} B.N)
    (y : B ⟶ presheaves B) (hr : represents y) (hf : fullyFaithful y) (hd : dense.{u,u+1} y)
    {D : SSet.{max (u+1) v}} [D.Quasicategory] (hc : HasSmallColimits.{_,u} D) :
    Mot.Kan.Trivial (restrict.{u,_} (inclusion.{u,v} y) D) := by
  have : Spaces.{u}.Quasicategory := MotMapping.spaces.1
  have : (presheaves B).Quasicategory := MotMapping.exponentials.2 B.op Spaces
  have := (presheafData.{u,v} B).1
  apply trivialRestriction
  exact extendByKan _ (denseRaisedImage hf hd) (smallElements hs y)
    (families.{u,v} B hs y hr hf hd D inferInstance hc)
    (preservation.{u,v} B hs y hr hf hd D inferInstance hc)

theorem presheafBilinear {B : SSet.{u+1}} [B.Quasicategory] (hs : Small.{u} B.N)
    (y : B ⟶ presheaves B) (hr : represents y) (hf : fullyFaithful y) (hd : dense.{u,u+1} y)
    {D : SSet.{max (u+1) v}} [D.Quasicategory] (hc : HasSmallColimits.{_,u} D)
    (h : ClosedUnderColimits.{u,_} (Mapping (imageCategory.{u,v} y) D) D)
    (a : raised.{u,v} B ⊗ raised.{u,v} B ⟶ D) :
    ∃ d : raised.{u,v} (presheaves B) ⊗ raised.{u,v} (presheaves B) ⟶ D,
      Separately.{u,_} d ∧ NaturallyEquivalent
        ((SSet.uliftFunctor.{v,u+1}.map y ⊗ₘ SSet.uliftFunctor.{v,u+1}.map y) ≫ d) a := by
  have : Spaces.{u}.Quasicategory := MotMapping.spaces.1
  have : (presheaves B).Quasicategory := MotMapping.exponentials.2 B.op Spaces
  have : (MotYonedaFree.fullImage y).toSSet.Quasicategory := fullQuasi _
  have q := raiseCategorical.{u+1,v} (factorEquivalence y hf)
  have k := binaryThroughImage hc _ q _ (denseRaisedImage hf hd)
    (presheafRestriction.{u,v} hs y hr hf hd hc) h a
  rw [← Functor.map_comp,factorImage_comp] at k
  exact k

end Presheaves
namespace Fubini
open MotMappingCore MotMappingCore.Pointwise MotMappingPointwise Mot.MappingUniversal
open MotMappingCore.Pointwise.Comparison
open MotYonedaFree.Interchange
variable {A B C D : SSet.{v}}

/-- A map on transformation spaces obtained by applying a functor and
then precomposing with the designated edge, with its composition triangle. -/
def ComparisonMap (f : A ⟶ B) (x : Vertex B) (y z : Vertex A) {target : Vertex B}
    (e : Vertex (Arr B)) (p : mappingSpace y z ⟶ mappingSpace x target) : Prop :=
  ∃ t : mappingSpace y z ⟶ Tri B, t ≫ edgeRestriction _ 2 = SSet.const e ∧
    t ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act f ∧
    t ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _

theorem compose [C.Quasicategory] {f : A ⟶ B} {g : B ⟶ C}
    {x target : Vertex C} {y middle : Vertex B} {z w : Vertex A}
    {e : Vertex (Arr B)} {l : Vertex (Arr C)}
    {p : mappingSpace z w ⟶ mappingSpace y middle}
    {q : mappingSpace y middle ⟶ mappingSpace x target}
    (hp : ComparisonMap f y z w e p) (hq : ComparisonMap g x y _ l q)
    (d : Vertex (Tri C)) (hl : (edgeRestriction C 2).app _ d = l)
    (hr : (edgeRestriction C 0).app _ d = (act g).app _ e) :
    ComparisonMap (f ≫ g) x z w ((edgeRestriction C 1).app _ d) (p ≫ q) := by
  obtain ⟨t,tl,tr,tm⟩ := hp
  obtain ⟨s,sl,sr,sm⟩ := hq
  obtain ⟨a,al,ar,am⟩ := paste (t ≫ (ihom Δ[2]).map g) (p ≫ s) (SSet.const d)
    (by rw [postFace,tm,Category.assoc,Category.assoc,sr])
    (by rw [postFace,tl,SSet.const_comp,SSet.const_comp,hr])
    (by rw [Category.assoc,sl,SSet.comp_const,SSet.const_comp,hl])
  refine ⟨a,?_,?_,?_⟩
  · rw [al,SSet.const_comp]
  · rw [ar,postFace,tr,Category.assoc,act,act,← Functor.map_comp]
  · rw [am,Category.assoc,sm]; rfl

theorem compare [B.Quasicategory] [A.Quasicategory]
    {f : A ⟶ B} {x target : Vertex B} {y z : Vertex A} {e : Vertex (Arr B)}
    {p q : mappingSpace y z ⟶ mappingSpace x target}
    (hp : ComparisonMap f x y z e p) (hq : ComparisonMap f x y z e q)
    (h : WeakEquivalence p) : WeakEquivalence q := by
  obtain ⟨t,tl,tr,tm⟩ := hp
  obtain ⟨s,sl,sr,sm⟩ := hq
  have := mappingKan y z
  exact comparisonWeak h t s tm sm (tl.trans sl.symm) (tr.trans sr.symm)

def UniversalAt (f : A ⟶ B) (x : Vertex B) (y z : Vertex A)
    (target : Vertex B) (e : Vertex (Arr B)) : Prop :=
  ∃ p : mappingSpace y z ⟶ mappingSpace x target,
    ComparisonMap f x y z e p ∧ WeakEquivalence p

theorem chain [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {f : A ⟶ B} {g : B ⟶ C}
    {x target : Vertex C} {y middle : Vertex B} {z w : Vertex A}
    {e : Vertex (Arr B)} {l : Vertex (Arr C)}
    (hp : UniversalAt f y z w middle e) (hq : UniversalAt g x y middle target l)
    (d : Vertex (Tri C)) (hl : (edgeRestriction C 2).app _ d = l)
    (hr : (edgeRestriction C 0).app _ d = (act g).app _ e) :
    UniversalAt (f ≫ g) x z w target ((edgeRestriction C 1).app _ d) := by
  obtain ⟨p,hp,wp⟩ := hp
  obtain ⟨q,hq,wq⟩ := hq
  have := mappingKan z w
  have := mappingKan y middle
  have := mappingKan x target
  exact ⟨_,compose hp hq d hl hr,MotYoneda.Points.weakComp wp wq⟩

theorem cancel [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {f : A ⟶ B} {g : B ⟶ C}
    {x target : Vertex C} {y middle : Vertex B} {z w : Vertex A}
    {e : Vertex (Arr B)} {l : Vertex (Arr C)}
    (hp : ∃ p : mappingSpace z w ⟶ mappingSpace y middle, ComparisonMap f y z w e p)
    (hq : UniversalAt g x y middle target l)
    (d : Vertex (Tri C)) (hl : (edgeRestriction C 2).app _ d = l)
    (hr : (edgeRestriction C 0).app _ d = (act g).app _ e)
    (h : UniversalAt (f ≫ g) x z w target ((edgeRestriction C 1).app _ d)) :
    UniversalAt f y z w middle e := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq,wq⟩ := hq
  obtain ⟨r,hr',wr⟩ := h
  have := mappingKan z w
  have := mappingKan y middle
  have := mappingKan x target
  exact ⟨p,hp,cancelWeak wq (compare hr' (compose hp hq d hl hr) wr)⟩

theorem push [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {f : A ⟶ B} {g : B ⟶ C} (hg : CategoricalEquivalence g)
    {y middle : Vertex B} {z w : Vertex A} {e : Vertex (Arr B)}
    (hp : UniversalAt f y z w middle e) :
    UniversalAt (f ≫ g) (g.app _ y) z w (g.app _ middle) ((act g).app _ e) := by
  obtain ⟨p,⟨t,tl,tr,tm⟩,wp⟩ := hp
  have := mappingKan z w
  have := mappingKan y middle
  have := mappingKan (g.app _ y) (g.app _ middle)
  refine ⟨p ≫ onMaps g _ _,⟨t ≫ (ihom Δ[2]).map g,?_,?_,?_⟩,
    MotYoneda.Points.weakComp wp (faithful hg _ _)⟩
  · rw [postFace,tl,SSet.const_comp]
  · rw [postFace,tr,Category.assoc,act,act,← Functor.map_comp]
  · rw [postFace,tm,Category.assoc,Category.assoc p,onMaps_eq]

open MotMappingExistence in
theorem colimitTest [A.Quasicategory] {f : B ⟶ A} (c : Vertex (Mot.cocones f)) :
    IsColimit f c ↔ ∀ x : Vertex A,
      UniversalAt (diagonal B A) (Named f) c.val.1 x ((diagonal B A).app _ x) c.val.2 := by
  rw [isColimit_iff]
  exact forall_congr' fun x => ⟨fun ⟨p,t,h,l,r,m⟩ => ⟨p,⟨t,l,r,m⟩,h⟩,
    fun ⟨p,⟨t,l,r,m⟩,h⟩ => ⟨p,t,h,l,r,m⟩⟩

open Family MotYonedaFree

def transpose (I J E : SSet.{v}) :
    Mapping I (Mapping J E) ⟶ Mapping J (Mapping I E) :=
  curry (cross (𝟙 _))

lemma transposed {I J E T : SSet.{v}} (f : T ⟶ Mapping I (Mapping J E)) :
    uncurry (f ≫ transpose I J E) = cross f := by
  rw [transpose,uncurry_natural_left,uncurry_curry,← crossPre,Category.comp_id]

lemma doubleTranspose {I J E : SSet.{v}} :
    transpose I J E ≫ transpose J I E = 𝟙 _ := by
  apply uncurry_injective
  apply uncurry_injective
  rw [transposed,cross,uncurry_curry,transpose,uncurry_curry,cross,uncurry_curry,
    ← Category.assoc,twice,Category.id_comp]

lemma transposeEquiv (I J E : SSet.{v}) : CategoricalEquivalence (transpose I J E) := by
  refine ⟨transpose J I E,?_,?_⟩ <;> rw [doubleTranspose] <;> exact ⟨Iso.refl _⟩

lemma transposeDiag (I J E : SSet.{v}) :
    diagonal I (Mapping J E) ≫ transpose I J E = (ihom J).map (diagonal I E) := by
  apply uncurry_injective
  have h := crossDiag (J := I) (𝟙 (Mapping J E))
  rw [Category.id_comp] at h
  rw [transposed,h]
  conv_rhs => rw [← Category.id_comp ((ihom J).map _), uncurry_natural_right]

lemma transposeNamed {I J E : SSet.{v}} (f : I ⟶ Mapping J E) :
    (transpose I J E).app _ (Named f) = Named (turn f) := by
  have h : name f ≫ transpose I J E = name (turn f) := by
    apply uncurry_injective
    apply uncurry_injective
    rw [transposed,cross,uncurry_curry,name,uncurry_curry,name,uncurry_curry,
      uncurry_natural_left,uncurry_natural_left,turn,uncurry_curry]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit

variable {I J E : SSet.{v}}

/-- Simultaneous composition, with the J parameter retained. -/
def mix (I J A E : SSet.{v}) :
    Mapping I A ⊗ Mapping J (Mapping A E) ⟶ Mapping J (Mapping I E) :=
  curry (curry (lift
    (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _) ≫ uncurry (𝟙 (Mapping I A)))
    (snd _ _ ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ uncurry (𝟙 (Mapping J (Mapping A E)))) ≫
    uncurry (𝟙 (Mapping A E))))

lemma mixLeft (g : I ⟶ A) :
    lift (SSet.const (Named g)) (𝟙 (Mapping J (Mapping A E))) ≫ mix I J A E =
      (ihom J).map ((MonoidalClosed.pre g).app E) := by
  apply uncurry_injective
  apply uncurry_injective
  have u := uncurry_natural_left (name g) (𝟙 (Mapping I A))
  rw [Category.comp_id,name,uncurry_curry] at u
  conv_rhs => rw [← Category.id_comp ((ihom J).map _),uncurry_natural_right,uncurry_pre_app]
  rw [mix,uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_curry,
    constName,name]
  have k := uncurry_natural_left (uncurry (𝟙 (Mapping J (Mapping A E)))) (𝟙 (Mapping A E))
  rw [Category.comp_id] at k
  let M := Mapping J (Mapping A E)
  change lift ((fst I (J ⊗ M) ≫ (ρ_ I).inv) ≫ (I ◁ curry ((ρ_ I).hom ≫ g)) ≫
    uncurry (𝟙 (Mapping I A))) (snd I (J ⊗ M) ≫ uncurry (𝟙 M)) ≫
    uncurry (𝟙 (Mapping A E)) = _ ≫ uncurry (uncurry (𝟙 M))
  rw [← u,Category.assoc,Iso.inv_hom_id_assoc,k]
  rfl

lemma mixRight (f : J ⟶ Mapping A E) :
    lift (𝟙 (Mapping I A)) (SSet.const (Named f)) ≫ mix I J A E =
      (ihom I).map (turn f) ≫ transpose I J E := by
  apply uncurry_injective
  apply uncurry_injective
  have u := uncurry_natural_left (name f) (𝟙 (Mapping J (Mapping A E)))
  rw [Category.comp_id,name,uncurry_curry] at u
  rw [transposed,cross,uncurry_curry,mix,uncurry_natural_left,uncurry_curry,
    uncurry_natural_left,uncurry_curry,constName,name]
  conv_rhs =>
    rw [← Category.id_comp ((ihom I).map _),uncurry_natural_right,uncurry_natural_left,
      turn,uncurry_curry]
  let M := Mapping I A
  have k := uncurry_natural_left f (𝟙 (Mapping A E))
  rw [Category.comp_id] at k
  change lift ((lift (fst I (J ⊗ M)) (snd _ _ ≫ snd _ _)) ≫ uncurry (𝟙 M))
    ((snd I (J ⊗ M) ≫ fst J M ≫ (ρ_ J).inv) ≫ (J ◁ curry ((ρ_ J).hom ≫ f)) ≫
    uncurry (𝟙 (Mapping J (Mapping A E)))) ≫ uncurry (𝟙 (Mapping A E)) = _
  rw [← u,Category.assoc,Category.assoc (fst J M),Iso.inv_hom_id_assoc,k]
  rfl

lemma fixedEnd {U : SSet.{v}} (e : Vertex (Arr A)) (i : Fin 2) :
    SSet.const (X := U) (SSet.stdSimplex.obj₀Equiv.symm i) ≫ unname e =
    SSet.const ((evalAt A 1 i).app _ e) := by
  rw [← SSet.const_comp,unname,← end_uncurry]
  have k := uncurry_natural_left (SemiCartesianMonoidalCategory.toUnit U) (SSet.const (X := 𝟙_ SSet) e)
  rw [SSet.comp_const] at k
  rw [k,← Category.assoc,← Category.assoc]
  rfl

def square (m : A ⊗ B ⟶ C) (e : Vertex (Arr A)) (l : Vertex (Arr B)) :=
  (unname e ⊗ₘ unname l) ≫ m

def side (m : A ⊗ B ⟶ C) (e : Vertex (Arr A)) (l : Vertex (Arr B)) (i : Fin 2) :=
  Named (Prism.piece i ≫ square m e l)

lemma face (m : A ⊗ B ⟶ C) (e : Vertex (Arr A)) (l : Vertex (Arr B))
    (i : Fin 2) (j : Fin 3) :
    (edgeRestriction _ j).app _ (side m e l i) =
      Named ((SSet.stdSimplex.δ j ≫ Prism.piece i) ≫ square m e l) := by
  rw [side,edgeRestriction,namedPre,Category.assoc]
  rfl

lemma seam (m : A ⊗ B ⟶ C) (e : Vertex (Arr A)) (l : Vertex (Arr B)) :
    (edgeRestriction _ 1).app _ (side m e l 0) =
    (edgeRestriction _ 1).app _ (side m e l 1) := by
  rw [face,face]
  have h : SSet.stdSimplex.δ 1 ≫ Prism.piece.{v} (n := 1) 0 =
      SSet.stdSimplex.δ 1 ≫ Prism.piece 1 := by
    apply SSet.yonedaEquiv.injective
    apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;> decide
  rw [h]

lemma horizontal (m : A ⊗ B ⟶ C) (e : Vertex (Arr A)) (l : Vertex (Arr B))
    (i : Fin 2) (j : Fin 3) (k : Fin 2)
    (h : SSet.stdSimplex.δ j ≫ Prism.piece.{v} i =
      lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm k))) :
    (edgeRestriction _ j).app _ (side m e l i) =
      (act (lift (𝟙 A) (SSet.const ((evalAt B 1 k).app _ l)) ≫ m)).app _ e := by
  rw [face,h,square,← Category.assoc]
  rw [← fixedEnd (U := A) l k]
  conv_rhs => rw [← namedUnname e,act,namedPost]
  rw [← Category.assoc]
  rfl

lemma vertical (m : A ⊗ B ⟶ C) (e : Vertex (Arr A)) (l : Vertex (Arr B))
    (i : Fin 2) (j : Fin 3) (k : Fin 2)
    (h : SSet.stdSimplex.δ j ≫ Prism.piece.{v} i =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm k)) (𝟙 Δ[1])) :
    (edgeRestriction _ j).app _ (side m e l i) =
      (act (lift (SSet.const ((evalAt A 1 k).app _ e)) (𝟙 B) ≫ m)).app _ l := by
  rw [face,h,square,← Category.assoc,← fixedEnd (U := B) e k]
  conv_rhs => rw [← namedUnname l,act,namedPost]
  rw [← Category.assoc]
  rfl

lemma diagPost (u : A ⟶ E) (J : SSet.{v}) :
    turn (SSet.const (X := J) (Named u)) = u ≫ diagonal J E := by
  apply uncurry_injective
  rw [turn,uncurry_curry,constName,uncurry_natural_left,name,uncurry_curry,
    uncurry_natural_left,diagonal,uncurry_curry]
  rfl

lemma mixTop (u : A ⟶ E) :
    lift (𝟙 (Mapping I A)) (SSet.const ((diagonal J (Mapping A E)).app _ (Named u))) ≫
      mix I J A E = (ihom I).map u ≫ diagonal J (Mapping I E) := by
  rw [diagonalNamed,mixRight,diagPost,Functor.map_comp,Category.assoc]
  have q : (ihom I).map (diagonal J E) ≫ transpose I J E = diagonal J (Mapping I E) := by
    rw [← transposeDiag,Category.assoc,doubleTranspose,Category.comp_id]
  rw [q]

lemma mixEnd (x : Vertex A) :
    lift (SSet.const ((diagonal I A).app _ x)) (𝟙 (Mapping J (Mapping A E))) ≫
      mix I J A E = (ihom J).map (Diagram.evaluate E x) ≫ (ihom J).map (diagonal I E) := by
  rw [diagonalNamed,mixLeft,← Functor.map_comp]
  congr 1
  apply uncurry_injective
  conv_lhs => rw [← Category.id_comp ((MonoidalClosed.pre _).app E),uncurry_pre_app]
  rw [uncurry_natural_left,diagonal,uncurry_curry]
  have k := atK x (𝟙 (Mapping A E))
  rw [Category.id_comp] at k
  unfold Diagram.evaluate
  rw [← k]
  rfl

lemma prePreserves [E.Quasicategory] (hc : HasSmallColimits.{v,u} E) (g : I ⟶ A) :
    Relations.Preserves.{v,u} ((MonoidalClosed.pre g).app E) := by
  apply (preservesPointwise hc _).mpr
  intro t
  rw [show Diagram.evaluate E t = Mot.MappingCore.evaluate E t from rfl,eval_pre]
  exact evalPreserves hc _

lemma turnPreserves [E.Quasicategory] (hc : HasSmallColimits.{v,u} E)
    (f : J ⟶ Mapping A E) (h : ∀ j : Vertex J, preserves.{u,v} (f.app _ j)) :
    Relations.Preserves.{v,u} (turn f) := by
  apply (preservesPointwise hc _).mpr
  intro t
  rw [Relative.atTurn]
  exact h t

lemma diagBoth (I J E : SSet.{v}) :
    diagonal I E ≫ diagonal J (Mapping I E) =
    diagonal J E ≫ (ihom J).map (diagonal I E) := diagNat _ _

lemma transposeHit (g : I ⟶ A) (f : J ⟶ Mapping A E) :
    (transpose I J E).app _ (Named (g ≫ turn f)) =
    Named (f ≫ (MonoidalClosed.pre g).app E) := by
  rw [transposeNamed,Relative.turnPrecomp]

lemma evalObject (x : Vertex A) (p : Vertex (Mapping A E)) :
    (Diagram.evaluate E x).app _ p = (unname p).app _ x := by
  rw [← Contraction.evalNamed x (unname p),namedUnname]

lemma targetHit (I J : SSet.{v}) (x : Vertex E) :
    (transpose I J E).app _ ((diagonal I (Mapping J E)).app _ ((diagonal J E).app _ x)) =
    (diagonal J (Mapping I E)).app _ ((diagonal I E).app _ x) := by
  have k := diagBoth I J E
  rw [← transposeDiag,← Category.assoc] at k
  exact congrArg (fun p : E ⟶ Mapping J (Mapping I E) => p.app (op ⦋0⦌) x) k.symm

lemma pushed [E.Quasicategory] (g : I ⟶ A) (f : J ⟶ Mapping A E)
    (c : Vertex (Mot.cocones g))
    (hc : IsColimit (g ≫ turn f) ((mapCocone g (turn f)).app _ c)) (x : Vertex E) :
    UniversalAt ((ihom J).map (diagonal I E)) (Named (f ≫ (MonoidalClosed.pre g).app E))
      (Named (f ≫ Diagram.evaluate E c.val.1)) ((diagonal J E).app _ x)
      ((diagonal J (Mapping I E)).app _ ((diagonal I E).app _ x))
      ((act ((ihom I).map (turn f) ≫ transpose I J E)).app _ c.val.2) := by
  have := exponentials.2 J E
  have := exponentials.2 I E
  have := exponentials.2 J (Mapping I E)
  have := exponentials.2 I (Mapping J E)
  have h := push (transposeEquiv I J E) ((colimitTest _).mp hc ((diagonal J E).app _ x))
  rw [transposeDiag,transposeHit,targetHit] at h
  rw [act,Functor.map_comp]
  rw [← turnAt]
  exact h

lemma squareEdges (g : I ⟶ A) (f : J ⟶ Mapping A E)
    (c : Vertex (Mot.cocones g)) (d : Vertex (Mot.cocones f)) :
    let t := side (mix I J A E) c.val.2 d.val.2
    (edgeRestriction _ 2).app _ (t 0) =
      (act ((ihom I).map (turn f) ≫ transpose I J E)).app _ c.val.2 ∧
    (edgeRestriction _ 0).app _ (t 0) =
      (act ((ihom J).map (diagonal I E))).app _
        ((act ((ihom J).map (Diagram.evaluate E c.val.1))).app _ d.val.2) ∧
    (edgeRestriction _ 2).app _ (t 1) =
      (act ((ihom J).map ((MonoidalClosed.pre g).app E))).app _ d.val.2 ∧
    (edgeRestriction _ 0).app _ (t 1) =
      (act (diagonal J (Mapping I E))).app _
        ((act ((ihom I).map (unname d.val.1))).app _ c.val.2) := by
  have s : (evalAt _ 1 0).app _ c.val.2 = Named g := (congrArg Prod.fst c.property).symm
  have t : (evalAt _ 1 1).app _ c.val.2 = (diagonal I A).app _ c.val.1 :=
    (congrArg Prod.snd c.property).symm
  have u : (evalAt _ 1 0).app _ d.val.2 = Named f := (congrArg Prod.fst d.property).symm
  have w : (evalAt _ 1 1).app _ d.val.2 = (diagonal J (Mapping A E)).app _ d.val.1 :=
    (congrArg Prod.snd d.property).symm
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [horizontal _ _ _ 0 2 0 (by apply SSet.yonedaEquiv.injective
                                   apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;> decide),
        u,mixRight]
  · rw [vertical _ _ _ 0 0 1 (by apply SSet.yonedaEquiv.injective
                                 apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;> decide),
        t,mixEnd,act,Functor.map_comp]
    rfl
  · rw [vertical _ _ _ 1 2 0 (by apply SSet.yonedaEquiv.injective
                                 apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;> decide),
        s,mixLeft]
  · have eq := mixTop (I := I) (J := J) (unname d.val.1)
    rw [namedUnname] at eq
    rw [horizontal _ _ _ 1 0 1 (by apply SSet.yonedaEquiv.injective
                                   apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;> decide),
        w,eq,act,Functor.map_comp]
    rfl

theorem closure [E.Quasicategory] (hc : HasSmallColimits.{v,u} E) (A : SSet.{v}) :
    ClosedUnderColimits.{u,v} A E := by
  intro J hs f d hd h I hi g c hg
  have := exponentials.2 J E
  have := exponentials.2 I E
  have := exponentials.2 J (Mapping I E)
  have p := (imageCocone_iff _ _ _).mp (turnPreserves hc f h I hi g c hg)
  have q := (imageCocone_iff _ _ _).mp (prePreserves hc g J hs f d hd)
  have r := (imageCocone_iff _ _ _).mp (evalPreserves hc c.val.1 J hs f d hd)
  apply (imageCocone_iff _ _ _).mpr
  apply (colimitTest _).mpr
  intro x
  obtain ⟨a,b,k,l⟩ := squareEdges g f c d
  have hr := (colimitTest _).mp r x
  change UniversalAt (diagonal J E) _ ((Diagram.evaluate E c.val.1).app _ d.val.1) x _
    ((act ((ihom J).map (Diagram.evaluate E c.val.1))).app _ d.val.2) at hr
  rw [evalObject] at hr
  have first := chain hr (pushed g f c p x) _ a b
  rw [seam,← diagBoth] at first
  have hq := (colimitTest _).mp q ((diagonal I E).app _ x)
  let u := unname d.val.1
  let z := (mapCocone g u).app _ c
  have source : ((mapCocone f ((MonoidalClosed.pre g).app E)).app _ d).val.1 =
      Named (g ≫ u) := by
    change ((MonoidalClosed.pre g).app E).app _ d.val.1 = _
    rw [← namedPre,show Named u = d.val.1 from namedUnname _]
  rw [source] at hq
  exact cancel (compositeCocone _ z x) hq _ k l first
end Fubini

section Application

/-- Day extension and uniqueness on bifunctors into any cocomplete
quasicategory, with restriction along the actual lifted Yoneda functor. -/
theorem bilinearExtension (B : SSet.{u+1}) [B.Quasicategory] (hs : Small.{u} B.N) :
    ∃ y : B ⟶ presheaves B, represents y ∧ fullyFaithful y ∧ dense.{u,u+1} y ∧
      let j := SSet.uliftFunctor.{v,u+1}.map y
      free.{u,_} j ∧
      ∀ (D : SSet.{max (u+1) v}) [D.Quasicategory], HasSmallColimits.{_,u} D →
      ∀ a : raised.{u,v} B ⊗ raised.{u,v} B ⟶ D,
      ∃ d : raised.{u,v} (presheaves B) ⊗ raised.{u,v} (presheaves B) ⟶ D,
        Separately.{u,_} d ∧ NaturallyEquivalent ((j ⊗ₘ j) ≫ d) a ∧
        ∀ b, Separately.{u,_} b → NaturallyEquivalent ((j ⊗ₘ j) ≫ b) a →
          NaturallyEquivalent d b := by
  obtain ⟨y,hr,hf,hd,hy⟩ := MotYoneda.yoneda.{u,v} B hs
  refine ⟨y,hr,hf,hd,hy,?_⟩
  intro D _ hc a
  obtain ⟨d,h,e⟩ := presheafBilinear hs y hr hf hd hc (Fubini.closure hc _) a
  refine ⟨d,h,e,?_⟩
  intro b hb eb
  exact uniqueBinary _ (hy D hc) h hb ⟨e.some ≪≫ eb.some.symm⟩

/-- Tensor on presheaves determined by its values on representables. -/
theorem dayTensor (B : SSet.{u+1}) [B.Quasicategory] (hs : Small.{u} B.N)
    (F : SymmetricMonoidal.{max (u+1) v}) (e : raised.{u,v} B ⟶ value F.val 1)
    (he : CategoricalEquivalence e) :
    ∃ y : B ⟶ presheaves B, represents y ∧ fullyFaithful y ∧ dense.{u,u+1} y ∧
    ∃ (r : value F.val 1 ⟶ raised.{u,v} B)
      (t : value F.val 1 ⊗ value F.val 1 ⟶ value F.val 1)
      (d : raised.{u,v} (presheaves B) ⊗ raised.{u,v} (presheaves B) ⟶
        raised.{u,v} (presheaves B)),
      let j := SSet.uliftFunctor.{v,u+1}.map y
      NaturallyEquivalent (e ≫ r) (𝟙 _) ∧ NaturallyEquivalent (r ≫ e) (𝟙 _) ∧
      Tensor F t ∧ Separately.{u,_} d ∧
      NaturallyEquivalent ((j ⊗ₘ j) ≫ d) ((e ⊗ₘ e) ≫ t ≫ r ≫ j) ∧
      ∀ b, Separately.{u,_} b →
        NaturallyEquivalent ((j ⊗ₘ j) ≫ b) ((e ⊗ₘ e) ≫ t ≫ r ≫ j) →
          NaturallyEquivalent d b := by
  obtain ⟨y,hr,hf,hd,_,extension'⟩ := bilinearExtension.{u,v} B hs
  obtain ⟨r,l,k⟩ := he
  obtain ⟨t,ht⟩ := tensorExists F
  obtain ⟨hP,hc⟩ := presheafData.{u,v} B
  obtain ⟨d,h,eq,uniq⟩ :=
    extension' _ hc ((e ⊗ₘ e) ≫ t ≫ r ≫ SSet.uliftFunctor.{v,u+1}.map y)
  exact ⟨y,hr,hf,hd,r,t,d,l,k,ht,h,eq,uniq⟩

end Application
open MotMappingPointwise MotMappingPointwise.Family
namespace Operations
variable {X P T U E A : SSet.{v}}

def parameter (P : SSet.{v}) (i : T ⟶ U) : ∀ n, inputs P T n ⟶ inputs P U n
  | 0 => i
  | n+1 => P ◁ parameter P i n

lemma paramMono (P : SSet.{v}) (i : T ⟶ U) [Mono i] (n : ℕ) :
    Mono (parameter P i n) := by
  induction n with
  | zero => exact (inferInstance : Mono i)
  | succ n ih =>
    change Mono (P ◁ parameter P i n)
    constructor
    intro W f g h
    apply CartesianMonoidalCategory.hom_ext
    · exact congrArg (· ≫ fst P (inputs P U n)) h
    · apply (cancel_mono (parameter P i n)).mp
      exact congrArg (· ≫ snd _ _) h

lemma separatePost (n : ℕ) (a : inputs P T n ⟶ E) (ha : Separate.{u,v} P T E n a)
    (f : E ⟶ A) (hf : Relations.Preserves.{v,u} f) :
    Separate.{u,v} P T A n (a ≫ f) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Separate] at ha ⊢
    refine ⟨fun x => ?_,fun x => ?_⟩
    · have k := preservesComp (ha.1 x) hf; exact k
    · exact ih _ (ha.2 x)

lemma separatePointwise [E.Quasicategory] (hc : HasSmallColimits.{v,u} E)
    (n : ℕ) (a : inputs P T n ⟶ Mapping A E)
    (h : ∀ x : Vertex A, Separate.{u,v} P T E n (a ≫ Diagram.evaluate E x)) :
    Separate.{u,v} P T (Mapping A E) n a := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Separate]
    refine ⟨fun t => ?_, fun t => ih _ (fun x => ?_)⟩
    · apply (preservesPointwise hc _).mpr
      intro x
      have e := h x
      rw [Separate] at e
      exact e.1 t
    · have e := h x
      rw [Separate] at e
      exact e.2 t

lemma separateParam (i : T ⟶ U) (n : ℕ) {a : inputs P U n ⟶ E}
    (ha : Separate.{u,v} P U E n a) :
    Separate.{u,v} P T E n (parameter P i n ≫ a) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Separate] at ha ⊢
    refine ⟨linearParam _ ha.1,fun t => ?_⟩
    have k : Family.insert t _ ≫ (P ◁ parameter P i n) =
        parameter P i n ≫ Family.insert t _ := by
      unfold Family.insert
      rw [comp_lift,SSet.comp_const,Category.comp_id]
      rfl
    erw [show parameter P i (n+1) = P ◁ parameter P i n from rfl,← Category.assoc,k,Category.assoc]
    exact ih (ha.2 t)

lemma reflectParam (i : T ⟶ U) (hi : Function.Surjective (i.app (op ⦋0⦌))) (n : ℕ)
    {a : inputs P U n ⟶ E} (ha : Separate.{u,v} P T E n (parameter P i n ≫ a)) :
    Separate.{u,v} P U E n a := by
  have hs (k : ℕ) : Function.Surjective ((parameter P i k).app (op ⦋0⦌)) := by
    induction k with
    | zero => exact hi
    | succ k hk =>
      intro x
      obtain ⟨t,ht⟩ := hk x.2
      exact ⟨(x.1,t),Prod.ext rfl ht⟩
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Separate] at ha ⊢
    refine ⟨fun t => ?_,fun p => ih ?_⟩
    · obtain ⟨x,rfl⟩ := hs n t
      have k := ha.1 x
      rw [← SSet.const_comp]
      exact k
    · have k := ha.2 p
      have eq : Family.insert p _ ≫ (P ◁ parameter P i n) =
          parameter P i n ≫ Family.insert p _ := by
        unfold Family.insert
        rw [comp_lift,SSet.comp_const,Category.comp_id]
        rfl
      erw [show parameter P i (n+1) = P ◁ parameter P i n from rfl,← Category.assoc,eq,Category.assoc] at k
      exact k

lemma strictMulti [E.Quasicategory] (hc : HasSmallColimits.{v,u} E)
    (y : X ⟶ P) (hd : dense.{u,v} y)
    (ht : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      Mot.Kan.Trivial (restrict.{u,v} y D))
    (n : ℕ) (a : inputs X T n ⟶ E) :
    ∃ d : inputs P T n ⟶ E, Separate.{u,v} P T E n d ∧ substitute y T n ≫ d = a := by
  induction n generalizing E with
  | zero => exact ⟨a,trivial,rfl⟩
  | succ n ih =>
    change X ⊗ inputs X T n ⟶ E at a
    have := MotMappingCore.exponentials.2 X E
    obtain ⟨b,hb,eb⟩ := ih (diagramColimits hc X) (curry a)
    obtain ⟨s,hs⟩ := strictSection y (ht E hc)
    let L := s ≫ (colimitFunctors.{u,v} P E).ι
    have e : L ≫ (MonoidalClosed.pre y).app E = 𝟙 _ := hs
    have he := sectionEvaluations hc y hd (Fubini.closure hc _) s hs
    refine ⟨uncurry (b ≫ L),?_,?_⟩
    · erw [Separate]
      refine ⟨fun t => ?_, fun p => ?_⟩
      · have k := sliceCurry (uncurry (b ≫ L)) t
        rw [curry_uncurry] at k
        erw [← k]
        exact MotYonedaFree.onPart (P := preserves.{u,v}) (s.app _ (b.app _ t))
      · erw [atK]
        exact separatePost n b hb _ (he p)
    · have q := congrArg uncurry (show substitute y T n ≫ (b ≫ L) ≫
          (MonoidalClosed.pre y).app E = curry a by rw [Category.assoc b,e,Category.comp_id,eb])
      rw [uncurry_natural_left,uncurry_pre_app,uncurry_curry] at q
      exact q

theorem relative [E.Quasicategory] (hc : HasSmallColimits.{v,u} E)
    (y : X ⟶ P)
    (ht : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      Mot.Kan.Trivial (restrict.{u,v} y D))
    (i : T ⟶ U) [Mono i] (hi : Function.Surjective (i.app (op ⦋0⦌)))
    (n : ℕ) (a : inputs P T n ⟶ E) (b : inputs X U n ⟶ E)
    (ha : Separate.{u,v} P T E n a)
    (w : substitute y T n ≫ a = parameter X i n ≫ b) :
    ∃ d : inputs P U n ⟶ E, Separate.{u,v} P U E n d ∧
      parameter P i n ≫ d = a ∧ substitute y U n ≫ d = b := by
  induction n generalizing E with
  | zero => exact ⟨b,trivial,w.symm,rfl⟩
  | succ n ih =>
    rw [Separate] at ha
    change P ⊗ inputs P T n ⟶ E at a
    change X ⊗ inputs X U n ⟶ E at b
    have := MotMappingCore.exponentials.2 X E
    let r := (MonoidalClosed.pre y).app E
    have h : Separate.{u,v} P T (Mapping X E) n (curry a ≫ r) := by
      apply separatePointwise hc
      intro x
      rw [Category.assoc, show r ≫ Diagram.evaluate E x =
          Diagram.evaluate E (y.app _ x) from MotMappingCore.Pointwise.eval_pre y x]
      erw [← atK,uncurry_curry]
      exact ha.2 _
    have sq : substitute y T n ≫ curry a ≫ r = parameter X i n ≫ curry b := by
      apply uncurry_injective
      unfold r
      rw [uncurry_natural_left,uncurry_pre_app,uncurry_curry,uncurry_natural_left,uncurry_curry]
      exact w
    obtain ⟨e,_,l,k⟩ := ih (diagramColimits hc X) _ _ h sq
    have hv (t : Vertex (inputs P T n)) :
        Relations.Preserves.{v,u} (unname ((curry a).app _ t)) := by
      rw [sliceCurry]
      exact ha.1 t
    have := paramMono P i n
    have : HasLiftingProperty (parameter P i n) (restrict.{u,v} y E) :=
      ht E hc _ (MorphismProperty.monomorphisms.infer_property _)
    have q : CommSq (familyLift (curry a) hv) (parameter P i n) (restrict.{u,v} y E) e :=
      ⟨l.symm⟩
    let d := q.lift ≫ (colimitFunctors.{u,v} P E).ι
    have dl : parameter P i n ≫ d = curry a := by
      unfold d
      rw [← Category.assoc,q.fac_left]
      rfl
    have dr : d ≫ r = e := q.fac_right
    have boundary : parameter P i (n+1) ≫ uncurry d = a := by
      change (P ◁ parameter P i n) ≫ uncurry d = _
      rw [← uncurry_natural_left,dl,uncurry_curry]
    refine ⟨uncurry d,reflectParam i hi _ ?_,boundary,?_⟩
    · erw [boundary,Separate]
      exact ha
    · have m := congrArg uncurry (show substitute y U n ≫ d ≫ r = curry b by rw [dr,k])
      unfold r at m
      rw [uncurry_natural_left,uncurry_pre_app,uncurry_curry] at m
      exact m

/-- Boundary-relative extension of multilinear operations in every arity.
The parameter is independent of the operation's inputs. At arity zero
the operation is just a family of objects. -/
theorem boundary [E.Quasicategory] (hc : HasSmallColimits.{v,u} E)
    (y : X ⟶ P) (hd : dense.{u,v} y)
    (ht : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      Mot.Kan.Trivial (restrict.{u,v} y D))
    (n m : ℕ) (a : inputs P (∂Δ[m] : SSet) n ⟶ E) (b : inputs X Δ[m] n ⟶ E)
    (ha : Separate.{u,v} P _ E n a)
    (w : substitute y _ n ≫ a = parameter X ∂Δ[m].ι n ≫ b) :
    ∃ d : inputs P Δ[m] n ⟶ E, Separate.{u,v} P _ E n d ∧
      parameter P ∂Δ[m].ι n ≫ d = a ∧ substitute y _ n ≫ d = b := by
  cases m with
  | zero =>
    obtain ⟨d,h,l⟩ := strictMulti hc y hd ht n b
    refine ⟨d,h,?_,l⟩
    have empty (k : ℕ) (p : SimplexCategoryᵒᵖ) :
        IsEmpty ((inputs P (∂Δ[0] : SSet.{v}) k).obj p) := by
      induction k with
      | zero =>
        constructor
        intro t
        obtain ⟨x,h⟩ := t
        rw [SSet.boundary_zero] at h
        contradiction
      | succ k ih => exact ⟨fun t => ih.false t.2⟩
    ext p x
    exact (empty n p).false x |>.elim
  | succ m =>
    apply relative hc y ht _ _ n a b ha w
    intro x
    exact ⟨⟨x,by rw [SSet.boundary_obj_eq_univ 0 (m+1) (by omega)]; trivial⟩,rfl⟩

theorem unique [E.Quasicategory] (hc : HasSmallColimits.{v,u} E)
    (y : X ⟶ P) (hy : free.{u,v} y)
    (n : ℕ) {a b : inputs P T n ⟶ E}
    (ha : Separate.{u,v} P T E n a) (hb : Separate.{u,v} P T E n b)
    (h : NaturallyEquivalent (substitute y T n ≫ a) (substitute y T n ≫ b)) :
    NaturallyEquivalent a b := by
  induction n generalizing E with
  | zero => exact h
  | succ n ih =>
    rw [Separate] at ha hb
    change P ⊗ inputs P T n ⟶ E at a b
    have := MotMappingCore.exponentials.2 X E
    let r := (MonoidalClosed.pre y).app E
    have sep (f : P ⊗ inputs P T n ⟶ E)
        (hf : ∀ p : Vertex P, Separate.{u,v} P T E n (Family.insert p _ ≫ f)) :
        Separate.{u,v} P T (Mapping X E) n (curry f ≫ r) := by
      apply separatePointwise hc
      intro x
      rw [Category.assoc, show r ≫ Diagram.evaluate E x =
          Diagram.evaluate E (y.app _ x) from MotMappingCore.Pointwise.eval_pre y x]
      erw [← atK,uncurry_curry]
      exact hf _
    have eq (f : P ⊗ inputs P T n ⟶ E) :
        curry ((y ⊗ₘ substitute y T n) ≫ f) = substitute y T n ≫ curry f ≫ r := by
      apply uncurry_injective
      unfold r
      rw [uncurry_curry,uncurry_natural_left,uncurry_pre_app,uncurry_curry]
      rfl
    change NaturallyEquivalent ((y ⊗ₘ substitute y T n) ≫ a) ((y ⊗ₘ substitute y T n) ≫ b) at h
    have q := curryEquivalent h
    rw [eq,eq] at q
    have k := uncurryEquivalent (ih (diagramColimits hc X) (sep a ha.2) (sep b hb.2) q)
    unfold r at k
    rw [uncurry_pre_app,uncurry_pre_app,uncurry_curry,uncurry_curry] at k
    exact uniqueFirst y (hy E hc) ha.1 hb.1 k

open MotYonedaFree in
theorem presheafBoundary {B : SSet.{u+1}} [B.Quasicategory] (hs : Small.{u} B.N)
    (y : B ⟶ presheaves B) (hr : represents y) (hf : fullyFaithful y) (hd : dense.{u,u+1} y)
    {D : SSet.{max (u+1) v}} [D.Quasicategory] (hc : HasSmallColimits.{_,u} D)
    (n m : ℕ) (a : inputs (raised.{u,v} (presheaves B)) (∂Δ[m] : SSet) n ⟶ D)
    (b : inputs (imageCategory.{u,v} y) Δ[m] n ⟶ D)
    (ha : Separate.{u,_} _ _ D n a)
    (w : substitute (inclusion.{u,v} y) _ n ≫ a = parameter _ ∂Δ[m].ι n ≫ b) :
    ∃ d : inputs (raised.{u,v} (presheaves B)) Δ[m] n ⟶ D, Separate.{u,_} _ _ D n d ∧
      parameter _ ∂Δ[m].ι n ≫ d = a ∧ substitute (inclusion.{u,v} y) _ n ≫ d = b := by
  have : Spaces.{u}.Quasicategory := MotMapping.spaces.1
  have : (presheaves B).Quasicategory := MotMapping.exponentials.2 B.op Spaces
  exact boundary hc _ (denseRaisedImage hf hd)
    (fun _ _ h => presheafRestriction hs y hr hf hd h) n m a b ha w

lemma paramCoordinates (P : SSet.{v}) (i : T ⟶ U) (n : ℕ) :
    (power P n ◁ i) ≫ (coordinates P U n).hom =
      (coordinates P T n).hom ≫ parameter P i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (power P (n+1) ◁ i) ≫ unpack P U n ≫ (P ◁ (coordinates P U n).hom) =
      (unpack P T n ≫ (P ◁ (coordinates P T n).hom)) ≫ (P ◁ parameter P i n)
    rw [Category.assoc,← MonoidalCategory.whiskerLeft_comp,← ih,MonoidalCategory.whiskerLeft_comp]
    rfl

lemma subCoordinates (y : X ⟶ P) (T : SSet.{v}) (n : ℕ) :
    (tuple y n ▷ T) ≫ (coordinates P T n).hom =
      (coordinates X T n).hom ≫ substitute y T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (tuple y (n+1) ▷ T) ≫ unpack P T n ≫ (P ◁ (coordinates P T n).hom) =
      (unpack X T n ≫ (X ◁ (coordinates X T n).hom)) ≫ (y ⊗ₘ substitute y T n)
    change unpack X T n ≫ (y ⊗ₘ ((tuple y n ▷ T) ≫ (coordinates P T n).hom)) =
      unpack X T n ≫ (y ⊗ₘ ((coordinates X T n).hom ≫ substitute y T n))
    rw [ih]

lemma paramReflection (n : ℕ) (a : inputs P T n ⟶ E)
    (h : ∀ t : Vertex T, Separate.{u,v} P (𝟙_ SSet) E n
      (parameter P (SSet.const t) n ≫ a)) : Separate.{u,v} P T E n a := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Separate]
    have he (t : Vertex T) := h t
    simp only [Separate] at he
    refine ⟨fun z => ?_,fun p => ih _ (fun t => ?_)⟩
    · have cover (k : ℕ) (z : Vertex (inputs P T k)) :
          ∃ (t : Vertex T) (x : Vertex (inputs P (𝟙_ SSet) k)),
            (parameter P (SSet.const t) k).app _ x = z := by
        induction k with
        | zero => exact ⟨z,PUnit.unit,MappingUniversal.constVertex _ _⟩
        | succ k hk =>
          obtain ⟨t,x,e⟩ := hk z.2
          exact ⟨t,(z.1,x),Prod.ext rfl e⟩
      obtain ⟨t,x,rfl⟩ := cover n z
      rw [← SSet.const_comp]
      exact (he t).1 x
    · have k := (he t).2 p
      have eq (i : (𝟙_ SSet) ⟶ T) : Family.insert p _ ≫ (P ◁ parameter P i n) =
          parameter P i n ≫ Family.insert p _ := by
        unfold Family.insert
        rw [comp_lift,SSet.comp_const,Category.comp_id]
        rfl
      erw [show parameter P (SSet.const (X := 𝟙_ SSet) t) (n+1) =
        P ◁ parameter P (SSet.const (X := 𝟙_ SSet) t) n from rfl,← Category.assoc,eq,Category.assoc] at k
      exact k

def writeOp (n : ℕ) (f : inputs P T n ⟶ E) : T ⟶ Mapping (power P n) E :=
  curry ((coordinates P T n).hom ≫ f)

lemma readWrite (n : ℕ) (a : inputs P T n ⟶ E) : readOp n (writeOp n a) = a := by
  rw [readOp,writeOp,uncurry_curry,Iso.inv_hom_id_assoc]

lemma readInjective (n : ℕ) :
    Function.Injective (@readOp P T E n) := by
  intro a b h
  apply uncurry_injective
  unfold readOp at h
  exact (cancel_epi _).mp h

lemma readPre (n : ℕ) (i : U ⟶ T) (f : T ⟶ Mapping (power P n) E) :
    readOp n (i ≫ f) = parameter P i n ≫ readOp n f := by
  apply (cancel_epi (coordinates P U n).hom).mp
  rw [readOp,readOp,Iso.hom_inv_id_assoc,uncurry_natural_left,
    ← Category.assoc (coordinates P U n).hom,← paramCoordinates,Category.assoc,Iso.hom_inv_id_assoc]

lemma readSub (n : ℕ) (y : X ⟶ P) (f : T ⟶ Mapping (power P n) E) :
    readOp n (f ≫ (MonoidalClosed.pre (tuple y n)).app E) =
      substitute y T n ≫ readOp n f := by
  apply (cancel_epi (coordinates X T n).hom).mp
  rw [readOp,readOp,Iso.hom_inv_id_assoc,uncurry_pre_app,
    ← Category.assoc (coordinates X T n).hom,← subCoordinates,Category.assoc,Iso.hom_inv_id_assoc]

theorem trivial_conditional [E.Quasicategory] (hc : HasSmallColimits.{v,u} E)
    (y : X ⟶ P) (hd : dense.{u,v} y)
    (ht : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      Mot.Kan.Trivial (restrict.{u,v} y D)) (n : ℕ) :
    Mot.Kan.Trivial (restriction.{u,v} y E n) := by
  let L := operations.{u,v} P E n
  apply (MotKan.boundary _).mp
  intro m
  refine ⟨fun {a b} w => ?_⟩
  have ha : Separate.{u,v} P _ E n (readOp n (a ≫ L.ι)) := by
    apply paramReflection
    intro t
    rw [← readPre,SSet.const_comp]
    exact MotYonedaFree.onPart (P := admissible.{u,v} P E n) (a.app _ t)
  have eq : substitute y _ n ≫ readOp n (a ≫ L.ι) = parameter X ∂Δ[m].ι n ≫ readOp n b := by
    rw [← readSub,← readPre,Category.assoc]
    exact congrArg (readOp n) w.w
  obtain ⟨d,h,l,r⟩ := boundary hc y hd ht n m _ _ ha eq
  have hv (t : Vertex (Δ[m] : SSet.{v})) : admissible.{u,v} P E n ((writeOp n d).app _ t) := by
    rw [admissible,← SSet.const_comp,readPre,readWrite]
    exact separateParam _ _ h
  let f := MotYonedaFree.intoPart (writeOp n d) hv
  have e : f ≫ L.ι = writeOp n d := rfl
  refine ⟨⟨f,?_,?_⟩⟩
  · apply (cancel_mono L.ι).mp
    rw [Category.assoc,e]
    apply readInjective n
    rw [readPre,readWrite,l]
  · change f ≫ L.ι ≫ (MonoidalClosed.pre (tuple y n)).app E = _
    rw [← Category.assoc,e]
    apply readInjective n
    rw [readSub,readWrite,r]


def tupleFamily (X P : SSet.{v}) (n : ℕ) :
    Mapping X P ⟶ Mapping (power X n) (power P n) :=
  curry (collect fun i : Fin n => (entry X n i ▷ _) ≫ uncurry (𝟙 (Mapping X P)))

lemma tupleNamed (n : ℕ) (f : X ⟶ P) :
    (tupleFamily X P n).app _ (Named f) = Named (tuple f n) := by
  have h : name f ≫ tupleFamily X P n = name (tuple f n) := by
    apply uncurry_injective
    rw [tupleFamily,uncurry_natural_left,uncurry_curry]
    conv_rhs => rw [name,uncurry_curry]
    have k := uncurry_natural_left (name f) (𝟙 (Mapping X P))
    rw [Category.comp_id] at k
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    have q : (entry X n i ▷ 𝟙_ SSet) ≫ (X ◁ name f) ≫ uncurry (𝟙 (Mapping X P)) =
        (entry X n i ▷ 𝟙_ SSet) ≫ (ρ_ X).hom ≫ f := by
      rw [← k,name,uncurry_curry]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app q m) x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit

lemma tupleComp (n : ℕ) (f : X ⟶ P) (g : P ⟶ A) : tuple (f ≫ g) n = tuple f n ≫ tuple g n := rfl
lemma tupleId (n : ℕ) (A : SSet.{v}) : tuple (𝟙 A) n = 𝟙 _ := rfl

lemma tupleEquiv (n : ℕ) {f : X ⟶ P} (h : CategoricalEquivalence f) :
    CategoricalEquivalence (tuple f n) := by
  have preserve {A : SSet.{v}} {g k : A ⟶ A} (hk : NaturallyEquivalent g k) :
      NaturallyEquivalent (tuple g n) (tuple k n) := by
    unfold NaturallyEquivalent
    rw [← tupleNamed,← tupleNamed n k]
    exact MotYonedaFree.transportIso (tupleFamily A A n) hk
  obtain ⟨g,l,r⟩ := h
  refine ⟨tuple g n,?_,?_⟩
  · simpa only [tupleComp,tupleId] using preserve l
  · simpa only [tupleComp,tupleId] using preserve r

open MotYonedaFree in
theorem multilinearRestriction {B : SSet.{u+1}} [B.Quasicategory] (hs : Small.{u} B.N)
    (y : B ⟶ presheaves B) (hr : represents y) (hf : fullyFaithful y) (hd : dense.{u,u+1} y)
    {D : SSet.{max (u+1) v}} [D.Quasicategory] (hc : HasSmallColimits.{_,u} D)
    (n : ℕ) : CategoricalEquivalence
      (restriction.{u,_} (SSet.uliftFunctor.{v,u+1}.map y) D n) := by
  have : Spaces.{u}.Quasicategory := MotMapping.spaces.1
  have : (presheaves B).Quasicategory := MotMapping.exponentials.2 B.op Spaces
  have : (MotYonedaFree.fullImage y).toSSet.Quasicategory := fullQuasi _
  have q := raiseCategorical.{u+1,v} (factorEquivalence y hf)
  have k := trivial_conditional hc (inclusion.{u,v} y) (denseRaisedImage hf hd)
    (fun _ _ h => presheafRestriction hs y hr hf hd h) n
  have h := catComp (categoricalOfTrivial _ k) (catPre (tupleEquiv n q) D)
  have eq : tuple (SSet.uliftFunctor.{v,u+1}.map y) n =
      tuple (raise.{u+1,v}.map (factorImage y)) n ≫ tuple (inclusion.{u,v} y) n := rfl
  unfold restriction
  rw [eq,pre_map,NatTrans.comp_app,← Category.assoc]
  exact h

end Operations
end GeoVolumeTwo.MotDay

namespace GeoVolumeTwo.MotDay.Core
open Mot Mot.SmallCategories MotMappingCore.Pointwise SSet SSet.HomotopyCategory
variable {A B T U : SSet.{v}}

lemma liftSplit [B.Quasicategory] (p : A ⟶ B) (hp : Mot.Kan.Trivial p)
    {x y : Vertex A} (e : Edge x y) (he : Good (p.app _ e.edge)) :
    ∃ d : Edge y x, homMk e ≫ homMk d = 𝟙 _ := by
  let a := A.σ 0 x
  have s : A.δ 1 e.edge = A.δ 1 a := by
    rw [e.src_eq]; exact (δ_comp_σ_succ_apply 0 x).symm
  have d : B.δ 1 (p.app _ a) = B.δ 1 (p.app _ e.edge) := by
    rw [← δ_naturality_apply,← δ_naturality_apply,s]
  obtain ⟨t,u,w⟩ := outerTwo he d
  let l := horn₂₀.isPushout.desc (SSet.yonedaEquiv.symm e.edge) (SSet.yonedaEquiv.symm a)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm,stdSimplex.δ_comp_yonedaEquiv_symm,s])
  have m : horn₂₀.ι₀₁ ≫ l = SSet.yonedaEquiv.symm e.edge := horn₂₀.isPushout.inl_desc _ _ _
  have n : horn₂₀.ι₀₂ ≫ l = SSet.yonedaEquiv.symm a := horn₂₀.isPushout.inr_desc _ _ _
  have sq : CommSq l Λ[2,0].ι p (SSet.yonedaEquiv.symm t) := by
    constructor
    apply horn₂₀.isPushout.hom_ext
    · rw [← Category.assoc,m,← Category.assoc,horn₂₀.ι₀₁,horn.ι_ι,
        stdSimplex.δ_comp_yonedaEquiv_symm,u,SSet.yonedaEquiv_symm_comp]
    · rw [← Category.assoc,n,← Category.assoc,horn₂₀.ι₀₂,horn.ι_ι,
        stdSimplex.δ_comp_yonedaEquiv_symm,w,SSet.yonedaEquiv_symm_comp]
  have : HasLiftingProperty Λ[2,0].ι p := hp _ (MorphismProperty.monomorphisms.infer_property _)
  apply splitTriangle e (SSet.yonedaEquiv sq.lift)
  · apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm,Equiv.symm_apply_apply,← horn.ι_ι 0 2 (by decide),
      Category.assoc,sq.fac_left]
    exact m
  · apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm,Equiv.symm_apply_apply,← horn.ι_ι 0 1 (by decide),
      Category.assoc,sq.fac_left]
    exact n

lemma jointReflects {I : Type} (p : I → (A ⟶ B))
    (split : ∀ {x y : Vertex A} (e : Edge x y), (∀ i, Good ((p i).app _ e.edge)) →
      ∃ d : Edge y x, homMk e ≫ homMk d = 𝟙 _)
    {e : A _⦋1⦌} (h : ∀ i, Good ((p i).app _ e)) : Good e := by
  let a := Edge.mk' e
  obtain ⟨d,r⟩ := split a h
  have hd : ∀ i, Good ((p i).app _ d.edge) := by
    intro i
    let F := mapHomotopyCategory (p i)
    have ha : IsIso (F.map (homMk a)) := (good_iff (a.map (p i))).mp (h i)
    apply (good_iff (d.map (p i))).mpr
    change IsIso (F.map (homMk d))
    have k : F.map (homMk d) = inv (F.map (homMk a)) := by
      apply (cancel_epi (F.map (homMk a))).mp
      rw [← F.map_comp,r,F.map_id,IsIso.hom_inv_id]
    rw [k]
    infer_instance
  obtain ⟨b,s⟩ := split d hd
  have l : homMk d ≫ homMk a = 𝟙 _ := by
    have mono : Mono (homMk d) := ⟨fun f g w => by
      rw [← Category.comp_id f,← Category.comp_id g,← s,← Category.assoc,w,Category.assoc]⟩
    apply (cancel_mono (homMk d)).mp
    rw [Category.assoc,r,Category.comp_id,Category.id_comp]
  exact ⟨homMk d,r,l⟩

lemma reflects [B.Quasicategory] (p : A ⟶ B) (hp : Mot.Kan.Trivial p)
    {e : A _⦋1⦌} (h : Good (p.app _ e)) : Good e := by
  exact jointReflects (fun _ : Unit => p) (fun e k => liftSplit p hp e (k ())) (fun _ => h)

theorem trivial [B.Quasicategory] (p : A ⟶ B) (hp : Mot.Kan.Trivial p) :
    Mot.Kan.Trivial (induced p) := by
  intro T U i hi
  have : HasLiftingProperty i p := hp _ hi
  refine ⟨fun {a b} w => ?_⟩
  have sq : CommSq (a ≫ (core A).ι) i p (b ≫ (core B).ι) := by
    constructor
    rw [Category.assoc,← Category.assoc i,← w.w]
    rfl
  have h (m : SimplexCategoryᵒᵖ) (x : U.obj m) :
      sq.lift.app m x ∈ (core A).obj m := by
    intro j
    apply reflects p hp
    rw [NatTrans.naturality_apply]
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right m) x
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply] at k
    rw [k]
    exact (b.app _ x).property j
  let d : U ⟶ (core A).toSSet := {
    app m := ↾fun x => ⟨sq.lift.app m x,h m x⟩
    naturality := by
      intro m n j
      ext x
      apply Subtype.ext
      exact NatTrans.naturality_apply sq.lift j x }
  refine ⟨⟨d,?_,?_⟩⟩
  · apply (cancel_mono (core A).ι).mp
    exact sq.fac_left
  · apply (cancel_mono (core B).ι).mp
    exact sq.fac_right

lemma family_eval {m : SimplexCategory} (x : (Mapping A B).obj (op m))
    (e : ⦋1⦌ ⟶ m) (a : Vertex A) :
    (MappingCore.evaluate B a).app _ ((Mapping A B).map e.op x) =
      (family x).app _ (stdSimplex.objEquiv.symm e,A.σ 0 a) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Prism.evaluate_un,Prism.un]
  have k : SSet.yonedaEquiv.symm ((Mapping A B).map e.op x) =
      SSet.stdSimplex.map e ≫ SSet.yonedaEquiv.symm x := by
    apply SSet.yonedaEquiv.injective
    rw [← SSet.yonedaEquiv_naturality,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rw [k,uncurry_natural_left]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change (uncurry (SSet.yonedaEquiv.symm x)).app _
    (A.map (⦋1⦌.const ⦋0⦌ 0).op a, stdSimplex.objEquiv.symm ((𝟙 ⦋1⦌) ≫ e)) =
    (uncurry (SSet.yonedaEquiv.symm x)).app _ (A.map (SimplexCategory.σ 0).op a, stdSimplex.objEquiv.symm e)
  rw [Category.id_comp,show ⦋1⦌.const ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]

theorem family_iff [B.Quasicategory] {m : SimplexCategory}
    (x : (Mapping A B).obj (op m)) :
    x ∈ (core (Mapping A B)).obj (op m) ↔ CoreFamily (family x) := by
  constructor
  · intro h e a
    rw [← family_eval]
    exact good_map (MappingCore.evaluate B a) (h e)
  · intro h e
    apply detect
    intro a
    rw [family_eval]
    exact h e a

variable {n : SimplexCategory} {i j : Index n}

def homMap {P : SSet.{v} → Prop} (X : CoherentSimplex P true n) (i j : Index n)
    [(X.ob j).val.Quasicategory] :
    flags i j ⟶ (core (Mapping (X.ob i).val (X.ob j).val)).toSSet where
  app m := ↾fun s => ⟨encode (X.act i j _ _ s.down.property), by
    rw [family_iff,family_encode]
    exact X.inv _ _ _ _ _ rfl⟩
  naturality := by
    intro m l a
    ext s
    apply Subtype.ext
    apply Function.LeftInverse.injective (@encode_family (X.ob i).val (X.ob j).val l.unop)
    change family (encode _) = family ((Mapping _ _).map a (encode _))
    rw [family_encode]
    refine Eq.trans ?_ (family_natural (encode (X.act i j _ _ s.down.property)) a.unop).symm
    rw [family_encode]
    exact X.natural i j _ _ s.down.property _ a.unop _

lemma action_natural (f : flags i j ⟶ (core (Mapping A B)).toSSet)
    {m l : SimplexCategory} {s : Flag n m} (h : Admissible i j s)
    (a : l ⟶ m) (k : Admissible i j (s ∘ a.toOrderHom)) :
    action f k = (stdSimplex.map a ▷ A) ≫ action f h := by
  let x : (flags.{v} i j).obj (op m) := ULift.up (⟨s,h⟩ : {s // Admissible i j s})
  change family (f.app _ ((flags i j).map a.op x)).val = _
  rw [NatTrans.naturality_apply]
  exact family_natural (f.app _ x).val a

lemma action_homMap {P : SSet.{v} → Prop} (X : CoherentSimplex P true n)
    [(X.ob j).val.Quasicategory] {m : SimplexCategory} {s : Flag n m} (h : Admissible i j s) :
    action (homMap X i j) h = X.act i j m s h :=
  family_encode _

def assemble {P : SSet.{v} → Prop} (ob : Index n → { X // P X })
    (q : ∀ i, (ob i).val.Quasicategory)
    (f : ∀ i j, flags i j ⟶ (core (Mapping (ob i).val (ob j).val)).toSSet)
    (unit : ∀ i m (s : Flag n m) (h : Admissible i i s), (∀ t, s t = {i}) →
      ∀ x, run (action (f i i) h) x = x)
    (comp : ∀ i j k m (s t r : Flag n m) (h : Admissible i j s)
      (g : Admissible j k t) (d : Admissible i k r), (∀ b, r b = s b ∪ t b) →
      ∀ x, run (action (f i k) d) x = run (action (f j k) g) (run (action (f i j) h) x)) :
    CoherentSimplex P true n where
  ob := ob
  act i j _ _ h := action (f i j) h
  inv i j m s h _ := by
    have := q j
    exact (family_iff _).mp ((f i j).app _ (ULift.up (⟨s,h⟩ : {s // Admissible i j s}))).property
  natural i j _ _ h _ a k := action_natural _ h a k
  unit := unit
  comp := comp

lemma fixedAction_eq (f : flags i j ⟶ (core (Mapping A B)).toSSet)
    {g : (fixedFlags i j).toSSet ⟶ (core (Mapping A B)).toSSet}
    (eq : (fixedFlags i j).ι ≫ f = g)
    {m : SimplexCategory} {s : Flag n m} (h : Admissible i j s) (w : Fixed i j s) :
    action f h = fixedAction g h w := by
  subst g
  rfl

lemma singleton {m : SimplexCategory} {s : Flag n m} (h : Admissible i i s) (t : Index m) :
    s t = {i} := by
  apply Set.Subset.antisymm
  · simpa using (h.2 t).2.2
  · exact Set.singleton_subset_iff.mpr (h.2 t).1

def complete {P : SSet.{v} → Prop} {ob : Index n → { X // P X }}
    (q : ∀ i, (ob i).val.Quasicategory) (p : Partial ob)
    (f : ∀ i j, flags i j ⟶ (core (Mapping (ob i).val (ob j).val)).toSSet)
    (e : ∀ i j, (fixedFlags i j).ι ≫ f i j = p.f i j) : CoherentSimplex P true n := by
  refine assemble ob q f ?_ ?_
  · intro i m s h _ x
    rw [fixedAction_eq _ (e i i) h (Or.inl rfl)]
    exact p.unit _ _ _ _ _
  intro i j k m s t r h g d l x
  have a : i ≤ j := ((h.2 0).2.2 (h.2 0).1).2
  have b : j ≤ k := ((g.2 0).2.2 (g.2 0).1).2
  rcases a.eq_or_lt with a|a
  · subst j
    have eq : r = t := by
      funext z
      rw [l,singleton h,Set.union_eq_self_of_subset_left
        (Set.singleton_subset_iff.mpr (g.2 z).1)]
    subst r
    rw [fixedAction_eq _ (e i i) h (Or.inl rfl),p.unit]
  rcases b.eq_or_lt with b|b
  · subst k
    have eq : r = s := by
      funext z
      rw [l,singleton g,Set.union_eq_self_of_subset_right
        (Set.singleton_subset_iff.mpr (h.2 z).2.1)]
    subst r
    rw [fixedAction_eq _ (e j j) g (Or.inl rfl),p.unit]
  rw [fixedAction_eq _ (e i j) h (Or.inr (Or.inr (Or.inl ⟨k,b⟩))),
    fixedAction_eq _ (e j k) g (Or.inr (Or.inl ⟨i,a⟩)),
    fixedAction_eq _ (e i k) d (Or.inr (Or.inr (Or.inr
      ⟨j,a,b,Or.inr fun z => by rw [l]; exact Or.inl (h.2 z).2.1⟩)))]
  exact p.comp _ _ _ a b _ _ _ _ h g d l x

/-- Extend all hom families of a coherent simplex along trivial fibrations.
The boundary includes every composite through a strictly intermediate object. -/
theorem liftSimplex {P : SSet.{v} → Prop} {ob : Index n → { X // P X }}
    (q : ∀ i, (ob i).val.Quasicategory) (p : Partial ob)
    {L R : Index n → Index n → SSet.{v}}
    (proj : ∀ i j, L i j ⟶ Mapping (ob i).val (ob j).val)
    (res : ∀ i j, L i j ⟶ R i j)
    (qr : ∀ i j, (R i j).Quasicategory)
    (tr : ∀ i j, Mot.Kan.Trivial (res i j))
    (a : ∀ i j, (fixedFlags i j).toSSet ⟶ (core (L i j)).toSSet)
    (b : ∀ i j, flags i j ⟶ (core (R i j)).toSSet)
    (ha : ∀ i j, a i j ≫ induced (proj i j) = p.f i j)
    (sq : ∀ i j, CommSq (a i j) (fixedFlags i j).ι (induced (res i j)) (b i j)) :
    ∃ (d : ∀ i j, flags i j ⟶ (core (L i j)).toSSet)
      (X : CoherentSimplex P true n) (_e : X.ob = ob),
      (∀ i j, (fixedFlags i j).ι ≫ d i j = a i j) ∧
      (∀ i j, d i j ≫ induced (res i j) = b i j) ∧
      (∀ i j m (s : Flag n m) (h : Admissible i j s),
        HEq (X.act i j m s h) (action (d i j ≫ induced (proj i j)) h)) := by
  have hl (i j : Index n) :
      HasLiftingProperty (fixedFlags i j).ι (induced (res i j)) := by
    have := qr i j
    exact trivial _ (tr i j) _ (MorphismProperty.monomorphisms.infer_property _)
  let d := fun i j => (sq i j).lift
  have left (i j) : (fixedFlags i j).ι ≫ d i j = a i j := (sq i j).fac_left
  have eq (i j) : (fixedFlags i j).ι ≫ d i j ≫ induced (proj i j) = p.f i j := by
    rw [← Category.assoc,left,ha]
  exact ⟨d,complete q p _ eq,rfl,left,fun i j => (sq i j).fac_right,
    fun _ _ _ _ _ => HEq.rfl⟩

end GeoVolumeTwo.MotDay.Core

namespace GeoVolumeTwo.MotDay.Core
open Mot Mot.SmallCategories MotMappingCore.Pointwise SSet SSet.HomotopyCategory Operations
variable {A B T : SSet.{v}} {k : ℕ}

lemma powerGood [B.Quasicategory] (x : (power B k) _⦋1⦌)
    (h : ∀ i, Good (x i)) : Good (C := power B k) x := by
  refine jointReflects (entry B k) ?_ h
  intro a b e he
  have aux (i : Fin k) : ∃ t : B _⦋2⦌, B.δ 2 t = e.edge i ∧ B.δ 1 t = B.σ 0 (a i) := by
    apply outerTwo (he i)
    refine (δ_comp_σ_succ_apply 0 (a i)).trans ?_
    exact congrFun e.src_eq.symm i
  choose t l r using aux
  exact splitTriangle e t (funext l) (funext r)

set_option maxHeartbeats 500000 in
def combine [B.Quasicategory] (f : Fin k → (T ⟶ (core (Mapping A B)).toSSet)) :
    T ⟶ (core (Mapping A (power B k))).toSSet where
  app m := ↾fun x => ⟨encode (collect fun i => family ((f i).app m x).val), by
    have := powerQuasi B k
    rw [family_iff,family_encode]
    intro e z
    apply powerGood
    intro i
    exact (family_iff _).mp ((f i).app m x).property e z⟩
  naturality := by
    intro m l a
    ext x
    apply Subtype.ext
    apply Function.LeftInverse.injective (@encode_family A (power B k) l.unop)
    change family (encode _) = family ((Mapping _ _).map a (encode _))
    rw [family_encode]
    refine Eq.trans ?_ (family_natural (encode (collect fun i => family ((f i).app m x).val)) a.unop).symm
    rw [family_encode]
    refine (congrArg collect (show (fun i => family ((f i).app l (T.map a x)).val) =
      (fun i => (stdSimplex.map a.unop ▷ A) ≫ family ((f i).app m x).val) from ?_)).trans rfl
    funext i
    rw [NatTrans.naturality_apply]
    exact family_natural ((f i).app m x).val a.unop

lemma combine_pre [B.Quasicategory] (f : Fin k → (T ⟶ (core (Mapping A B)).toSSet))
    {U : SSet.{v}} (a : U ⟶ T) :
    a ≫ combine f = combine (fun i => a ≫ f i) := rfl

variable {r : ℕ}

def bundle [B.Quasicategory] (φ : Fin r → Option (Fin k))
    (f : ∀ i, T ⟶ (core (Mapping (power A (arity φ i)) B)).toSSet) :
    T ⟶ (core (Mapping (power A r) (power B k))).toSSet :=
  combine fun i => f i ≫ induced ((MonoidalClosed.pre (select A φ i)).app B)

lemma family_pre {U : SSet.{v}} {m : SimplexCategory} (a : U ⟶ A)
    (x : (Mapping A B).obj (op m)) :
    family (((MonoidalClosed.pre a).app B).app _ x) =
      (_ ◁ a) ≫ family x := by
  rw [family, family,← SSet.yonedaEquiv_symm_comp,uncurry_pre_app,
    ← Category.assoc,← Category.assoc,BraidedCategory.braiding_naturality_right]

lemma bundle_pre [B.Quasicategory] {U : SSet.{v}} (a : U ⟶ A) (φ : Fin r → Option (Fin k))
    (f : ∀ i, T ⟶ (core (Mapping (power A (arity φ i)) B)).toSSet) :
    bundle φ f ≫ induced ((MonoidalClosed.pre (tuple a r)).app (power B k)) =
      bundle φ (fun i => f i ≫ induced ((MonoidalClosed.pre (tuple a (arity φ i))).app B)) := by
  ext m x
  apply Subtype.ext
  apply Function.LeftInverse.injective (@encode_family (power U r) (power B k) m.unop)
  let g := fun i => family (((MonoidalClosed.pre (select A φ i)).app B).app m ((f i).app m x).val)
  change family (((MonoidalClosed.pre (tuple a r)).app (power B k)).app m (encode (collect g))) =
    family (encode (collect fun i => family (((MonoidalClosed.pre (select U φ i)).app B).app m
      (((MonoidalClosed.pre (tuple a (arity φ i))).app B).app m ((f i).app m x).val))))
  rw [family_pre,family_encode,family_encode]
  change collect (fun i => (_ ◁ tuple a r) ≫ g i) = _
  apply congrArg collect
  funext i
  dsimp only [g]
  rw [family_pre,family_pre,family_pre,← Category.assoc,← Category.assoc]
  rfl

def realize [B.Quasicategory] (φ : Fin r → Option (Fin k))
    (f : ∀ i, T ⟶ slots.{u,v} A B φ i) :
    T ⟶ (core (Mapping (power A r) (power B k))).toSSet :=
  bundle φ fun i => f i ≫ induced (operations.{u,v} A B (arity φ i)).ι

set_option maxHeartbeats 500000 in
open Mot.Yoneda in
theorem liftBundle {X U : SSet.{v}} [B.Quasicategory] (hc : HasSmallColimits.{v,u} B)
    (y : X ⟶ A) (hd : dense.{u,v} y)
    (ht : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      Mot.Kan.Trivial (restrict.{u,v} y D))
    (φ : Fin r → Option (Fin k)) (l : T ⟶ U) [Mono l]
    (a : ∀ i, T ⟶ slots.{u,v} A B φ i)
    (b : ∀ i, U ⟶ (core (Mapping (power X (arity φ i)) B)).toSSet)
    (sq : ∀ i, CommSq (a i) l (induced (restriction.{u,v} y B (arity φ i))) (b i)) :
    ∃ d : ∀ i, U ⟶ slots.{u,v} A B φ i,
      (∀ i, l ≫ d i = a i) ∧
      (∀ i, d i ≫ induced (restriction.{u,v} y B (arity φ i)) = b i) ∧
      l ≫ realize φ d = realize φ a ∧
      realize φ d ≫ induced ((MonoidalClosed.pre (tuple y r)).app (power B k)) = bundle φ b := by
  have hl (i : Fin k) : HasLiftingProperty l (induced (restriction.{u,v} y B (arity φ i))) := by
    have := MotMappingCore.exponentials.2 (power X (arity φ i)) B
    exact trivial _ (Operations.trivial_conditional hc y hd ht _) _ (MorphismProperty.monomorphisms.infer_property _)
  let d := fun i => (sq i).lift
  have left : (fun i => l ≫ d i) = a := funext fun i => (sq i).fac_left
  have right : (fun i => d i ≫ induced (restriction.{u,v} y B (arity φ i))) = b :=
    funext fun i => (sq i).fac_right
  refine ⟨d,fun i => (sq i).fac_left,fun i => (sq i).fac_right,?_,?_⟩
  · rw [← left]
    rfl
  · unfold realize
    rw [bundle_pre]
    rw [← right]
    rfl

end GeoVolumeTwo.MotDay.Core

namespace GeoVolumeTwo.MotDay.Core
open Mot Mot.SmallCategories Mot.Yoneda MotYonedaFree Operations

variable {n : SimplexCategory}

set_option maxHeartbeats 600000 in
theorem extendTransitionsCore {X A : SSet.{v}} [A.Quasicategory] (hc : HasSmallColimits.{v,u} A)
    (y : X ⟶ A) (hd : dense.{u,v} y)
    (ht : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      Mot.Kan.Trivial (restrict.{u,v} y D))
    (r : Index n → ℕ) (φ : ∀ i j, Fin (r i) → Option (Fin (r j)))
    (p : Partial (powers A r))
    (a : ∀ i j o, (fixedFlags i j).toSSet ⟶ slots.{u,v} A A (φ i j) o)
    (b : ∀ i j o, flags i j ⟶ (core (Mapping (power X (arity (φ i j) o)) A)).toSSet)
    (ha : ∀ i j, realize (φ i j) (a i j) = p.f i j)
    (sq : ∀ i j o, CommSq (a i j o) (fixedFlags i j).ι
      (induced (restriction.{u,v} y A (arity (φ i j) o))) (b i j o)) :
    ∃ (d : ∀ i j o, flags i j ⟶ slots.{u,v} A A (φ i j) o)
      (Z : CoherentSimplex SSet.Quasicategory true n),
      Z.ob = powers A r ∧
      (∀ i j o, (fixedFlags i j).ι ≫ d i j o = a i j o) ∧
      (∀ i j o, d i j o ≫ induced (restriction.{u,v} y A (arity (φ i j) o)) = b i j o) ∧
      (∀ i j, realize (φ i j) (d i j) ≫
        induced ((MonoidalClosed.pre (tuple y (r i))).app (power A (r j))) =
        bundle (φ i j) (b i j)) ∧
      (∀ i j m (s : Flag n m) (h : Admissible i j s),
        HEq (Z.act i j m s h) (action (realize (φ i j) (d i j)) h)) := by
  choose d left right bd res using fun i j =>
    liftBundle hc y hd ht (φ i j) (fixedFlags i j).ι (a i j) (b i j) (sq i j)
  let f := fun i j => realize (φ i j) (d i j)
  have eq (i j) : (fixedFlags i j).ι ≫ f i j = p.f i j := (bd i j).trans (ha i j)
  exact ⟨d,complete (fun i => (powers A r i).property) p f eq,rfl,left,right,res,
    fun _ _ _ _ _ => HEq.rfl⟩


/-- The underlying map of a bundle is the tuple of its component families. -/
lemma bundle_forget {A B T : SSet.{v}} [B.Quasicategory] {r k : ℕ}
    (φ : Fin r → Option (Fin k))
    (f : ∀ i, T ⟶ (core (Mapping (power A (arity φ i)) B)).toSSet) :
    bundle φ f ≫ (core _).ι = bundleMap φ f := rfl

lemma realize_forget {A B T : SSet.{v}} [B.Quasicategory] {r k : ℕ}
    (φ : Fin r → Option (Fin k)) (f : ∀ i, T ⟶ slots.{u,v} A B φ i) :
    realize φ f ≫ (core _).ι = realizeMap φ f := rfl

set_option maxHeartbeats 700000 in
theorem extendTransitions_conditional : Expected.extendTransitions.{u,v} := by
  intro n X A inst hc y hd ht r φ p a b ha sq
  have h (i j) : realize (φ i j) (a i j) = p.f i j := by
    apply (cancel_mono (core (Mapping (power A (r i)) (power A (r j)))).ι).mp
    exact ha i j
  obtain ⟨d,Z,ob,l,t,w,e⟩ := extendTransitionsCore hc y hd ht r φ p a b h sq
  refine ⟨d,Z,ob,l,t,?_,e⟩
  intro i j
  exact congrArg (· ≫ (core (Mapping (power X (r i)) (power A (r j)))).ι) (w i j)

theorem presheafHypotheses_conditional {B : SSet.{u+1}} [B.Quasicategory] (hs : Small.{u} B.N)
    (y : B ⟶ presheaves B) (hr : represents y) (hf : fullyFaithful y) (hd : dense.{u,u+1} y) :
    (raised.{u,v} (presheaves B)).Quasicategory ∧
    HasSmallColimits.{_,u} (raised.{u,v} (presheaves B)) ∧
    dense.{u,_} (inclusion.{u,v} y) ∧
    (∀ (D : SSet.{max (u+1) v}) [D.Quasicategory], HasSmallColimits.{_,u} D →
      Mot.Kan.Trivial (restrict.{u,_} (inclusion.{u,v} y) D)) := by
  have : Spaces.{u}.Quasicategory := MotMapping.spaces.1
  have : (presheaves B).Quasicategory := MotMapping.exponentials.2 B.op Spaces
  exact ⟨(presheafData.{u,v} B).1,(presheafData.{u,v} B).2,denseRaisedImage hf hd,
    fun _ _ h => presheafRestriction hs y hr hf hd h⟩
end GeoVolumeTwo.MotDay.Core

namespace GeoVolumeTwo.MotDay.Operations
open Mot MotYonedaFree.Transport MotMappingPointwise.Family
variable {P E : SSet.{v}} {n : ℕ}

def flat (P : SSet.{v}) (n : ℕ) : inputs P (𝟙_ SSet) n ≅ power P n :=
  (coordinates P _ n).symm ≪≫ ρ_ _

lemma flatZero : (flat P (n+1)).hom ≫ entry P (n+1) 0 =
    fst P (inputs P (𝟙_ SSet) n) := rfl

lemma flatSucc (i : Fin n) : (flat P (n+1)).hom ≫ entry P (n+1) i.succ =
    snd P (inputs P (𝟙_ SSet) n) ≫ (flat P n).hom ≫ entry P n i := rfl

lemma entryExt {T : SSet.{v}} {a b : T ⟶ power P n}
    (h : ∀ i, a ≫ entry P n i = b ≫ entry P n i) : a = b := by
  ext m x
  funext i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) m) x

lemma linear_iff (n : ℕ) (f : power P n ⟶ E) :
    Linear.{u,v} f ↔ Separate.{u,v} P (𝟙_ SSet) E n ((flat P n).hom ≫ f) := by
  induction n with
  | zero => exact ⟨fun _ => True.intro,fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    let T := inputs P (𝟙_ SSet) n
    let part (p : Vertex P) := (flat P n).inv ≫ MotMappingPointwise.Family.insert p T ≫
      (flat P (n+1)).hom
    have z (p : Vertex P) : part p ≫ entry P (n+1) 0 = SSet.const p := by
      unfold part
      erw [Category.assoc (flat P n).inv,Category.assoc (MotMappingPointwise.Family.insert p T),flatZero,
        MotMappingPointwise.Family.insert,lift_fst,SSet.comp_const]
    have s (p : Vertex P) (i : Fin n) : part p ≫ entry P (n+1) i.succ = entry P n i := by
      unfold part
      erw [Category.assoc (flat P n).inv,Category.assoc (MotMappingPointwise.Family.insert p T),flatSucc,MotMappingPointwise.Family.insert,
        lift_snd_assoc,Category.id_comp,Iso.inv_hom_id_assoc]
    have aux (p : Vertex P) : Linear.{u,v} (part p ≫ f) ↔
        Separate.{u,v} P (𝟙_ SSet) E n (MotMappingPointwise.Family.insert p T ≫
          (flat P (n+1)).hom ≫ f) := by
      erw [ih]
      unfold part
      erw [Category.assoc (flat P n).inv,Category.assoc (MotMappingPointwise.Family.insert p T),Iso.hom_inv_id_assoc]
    erw [Separate]
    constructor
    · intro h
      constructor
      · intro t
        erw [← Category.assoc]
        apply h 0
        · erw [Category.assoc,flatZero,lift_fst]
        · intro j hj
          obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
          erw [Category.assoc,flatSucc,lift_snd_assoc,SSet.const_comp]
          exact ⟨_,rfl⟩
      · intro p
        apply (aux p).mp
        intro i a h₁ h₂
        erw [← Category.assoc]
        apply h i.succ
        · erw [Category.assoc,s,h₁]
        · intro j
          refine Fin.cases ?_ (fun l => ?_) j
          · intro _
            erw [Category.assoc,z,SSet.comp_const]
            exact ⟨_,rfl⟩
          · intro hl
            erw [Category.assoc,s]
            exact h₂ l (fun e => hl (congrArg Fin.succ e))
    · rintro ⟨h,k⟩ i
      refine Fin.cases ?_ (fun l => ?_) i
      · intro a h₁ h₂
        choose p hp using fun j : Fin n => h₂ j.succ (Fin.succ_ne_zero j)
        let t := (flat P n).inv.app _ (p : Vertex (power P n))
        have e : a = lift (𝟙 P) (SSet.const t) ≫ (flat P (n+1)).hom := by
          apply entryExt
          intro j
          refine Fin.cases ?_ (fun l => ?_) j
          · erw [Category.assoc,flatZero,lift_fst,h₁]
          · erw [hp,Category.assoc,flatSucc,lift_snd_assoc]
            have c : SSet.const (X := P) t = SSet.const (p : Vertex (power P n)) ≫ (flat P n).inv :=
              (SSet.const_comp _ _).symm
            erw [c,Category.assoc,Iso.inv_hom_id_assoc,SSet.const_comp]
            rfl
        erw [e,Category.assoc]
        exact h t
      · intro a h₁ h₂
        obtain ⟨p,hp⟩ := h₂ 0 (Fin.succ_ne_zero l).symm
        let b := collect fun j : Fin n => a ≫ entry P (n+1) j.succ
        have e : a = b ≫ part p := by
          apply entryExt
          intro j
          refine Fin.cases ?_ (fun j => ?_) j
          · rw [Category.assoc,z,SSet.comp_const,hp]
          · rw [Category.assoc,s]; rfl
        rw [e,Category.assoc]
        exact (aux p).mpr (k p) l b h₁ (fun j hj => h₂ j.succ (by simpa))

lemma admissible_iff (x : Vertex (Mapping (power P n) E)) :
    admissible.{u,v} P E n x ↔ Linear.{u,v} (unname x) := by
  rw [linear_iff,admissible,readOp,flat,unname,Iso.trans_hom,Iso.symm_hom,
    Category.assoc,Iso.hom_inv_id_assoc]

variable {B : SSet.{v}} {k : ℕ}

/-- Substitution for a partition of the live inputs. Parts may be empty. -/
theorem linear_substitution_conditional (s : Fin k → ℕ) (ι : ∀ j, Fin (s j) → Fin n)
    (inj : ∀ j, Function.Injective (ι j))
    (disj : ∀ j l, j ≠ l → ∀ a b, ι j a ≠ ι l b)
    (cover : ∀ i, ∃ j a, ι j a = i)
    {f : ∀ j, power P (s j) ⟶ B} (hf : ∀ j, Linear.{u,v} (f j))
    {g : power B k ⟶ E} (hg : Linear.{u,v} g) :
    Linear.{u,v} (collect (fun j => reindex P (ι j) ≫ f j) ≫ g) := by
  intro i a ha h
  obtain ⟨j,t,rfl⟩ := cover i
  let d := a ≫ reindex P (ι j) ≫ f j
  have hd : Relations.Preserves.{v,u} d := by
    unfold d
    rw [← Category.assoc]
    exact hf j t _ ha fun b hb => h _ (fun e => hb (inj j e))
  let w := a ≫ collect (fun l => reindex P (ι l) ≫ f l)
  have other (l : Fin k) (e : l ≠ j) : ∃ x : Vertex B, w ≫ entry B k l = SSet.const x := by
    choose y hy using fun b => h (ι l b) (disj l j e b t)
    have q : a ≫ reindex P (ι l) = SSet.const (y : Vertex (power P (s l))) := by
      apply entryExt
      intro b
      erw [SSet.const_comp]
      exact hy b
    change ∃ x : Vertex B, (a ≫ reindex P (ι l)) ≫ f l = SSet.const x
    erw [q,SSet.const_comp]
    exact ⟨_,rfl⟩
  let c (l : Fin k) : B ⟶ B := if e : l = j then 𝟙 B else SSet.const (other l e).choose
  have H : Relations.Preserves.{v,u} (collect c ≫ g) := by
    apply hg j
    · change c j = _
      simp [c]
    · intro l e
      change ∃ x : Vertex B, c l = _
      exact ⟨_,dite_eq_right e⟩
  have eq : w = d ≫ collect c := by
    apply entryExt
    intro l
    change w ≫ entry B k l = d ≫ c l
    by_cases e : l = j
    · subst l
      rw [show c j = 𝟙 B by simp [c],Category.comp_id]
      rfl
    · unfold c
      rw [dite_eq_right e,SSet.comp_const]
      exact (other l e).choose_spec
  rw [← Category.assoc]
  change Relations.Preserves.{v,u} (w ≫ g)
  rw [eq,Category.assoc]
  exact preservesComp hd H

open Core in
theorem linear_pointed (φ : Fin n → Option (Fin k)) (live : ∀ i, φ i ≠ none)
    {f : ∀ j, power P (arity φ j) ⟶ B} (hf : ∀ j, Linear.{u,v} (f j))
    {g : power B k ⟶ E} (hg : Linear.{u,v} g) :
    Linear.{u,v} (collect (fun j => select P φ j ≫ f j) ≫ g) := by
  let ι := fun j a => ((Fintype.equivFin (block φ j)).symm a).val
  refine linear_substitution_conditional _ ι ?_ ?_ ?_ hf hg
  · intro j a b h
    exact (Fintype.equivFin (block φ j)).symm.injective (Subtype.ext h)
  · intro j l h a b e
    have hj : φ (ι j a) = some j := ((Fintype.equivFin (block φ j)).symm a).property
    have hl : φ (ι l b) = some l := ((Fintype.equivFin (block φ l)).symm b).property
    rw [e,hl] at hj
    exact h (Option.some.inj hj.symm)
  · intro i
    obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp (live i)
    refine ⟨j,Fintype.equivFin (block φ j) ⟨i,hj⟩,?_⟩
    simp [ι]
end GeoVolumeTwo.MotDay.Operations

namespace GeoVolumeTwo.MotDay
example : Expected.trivial.{u,v} := @Operations.trivial_conditional.{u,v}
example : Expected.presheafHypotheses.{u,v} := @Core.presheafHypotheses_conditional.{u,v}
example : Expected.linear_substitution.{u,v} := @Operations.linear_substitution_conditional.{u,v}
end GeoVolumeTwo.MotDay

theorem _root_.«GeoVolumeTwo».«MotDay».«Core».«extendTransitions» : _root_.«GeoVolumeTwo».«MotDay».«Expected».«extendTransitions» :=
  @_root_.«GeoVolumeTwo».«MotDay».«Core».«extendTransitions_conditional»
theorem _root_.«GeoVolumeTwo».«MotDay».«Core».«presheafHypotheses» : _root_.«GeoVolumeTwo».«MotDay».«Expected».«presheafHypotheses» :=
  @_root_.«GeoVolumeTwo».«MotDay».«Core».«presheafHypotheses_conditional»
theorem _root_.«GeoVolumeTwo».«MotDay».«Operations».«linear_substitution» : _root_.«GeoVolumeTwo».«MotDay».«Expected».«linear_substitution» :=
  @_root_.«GeoVolumeTwo».«MotDay».«Operations».«linear_substitution_conditional»
theorem _root_.«GeoVolumeTwo».«MotDay».«Operations».«trivial» : _root_.«GeoVolumeTwo».«MotDay».«Expected».«trivial» :=
  @_root_.«GeoVolumeTwo».«MotDay».«Operations».«trivial_conditional»
