import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.ExactStructure
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.Category
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.ObjectProperty.Extensions
import Mathlib.CategoryTheory.ObjectProperty.ContainsZero

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v u' v'

namespace KTheoryFoundations.BoundedComplexes

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : Type u'} [Category.{v'} A] [Abelian A]

/-- The hypotheses on the exact embedding into the abelian category. -/
structure Embedding (D : ExactStructureData E) (i : E ⥤ A) : Prop where
  full : i.Full
  faithful : i.Faithful
  additive : i.Additive
  extensionClosed : i.essImage.IsClosedUnderExtensions
  exact_iff (S : ShortComplex E) :
    letI := additive
    D.IsConflation S ↔ (S.map i).ShortExact
  admissibleEpi_of_epi {X Y : E} (f : X ⟶ Y) :
    Epi (i.map f) → ExactStructureData.IsSecondLeg D.IsConflation f

/-- Each term outside the specified integer interval is a zero object. -/
def IsSupported {C : Type*} [Category* C] [HasZeroMorphisms C]
    (a b : ℤ) (K : CochainComplex C ℤ) : Prop :=
  ∀ n : ℤ, (n < a ∨ b < n) → IsZero (K.X n)

/-- A complex is bounded if its support fits in an integer interval. -/
def IsBounded {C : Type*} [Category* C] [HasZeroMorphisms C]
    (K : CochainComplex C ℤ) : Prop :=
  ∃ a b : ℤ, IsSupported a b K

/-- The support condition for the whole bounded category or a specified interval. -/
def support {C : Type*} [Category* C] [HasZeroMorphisms C]
    (window : Option (ℤ × ℤ)) : ObjectProperty (CochainComplex C ℤ) :=
  match window with
  | none => IsBounded
  | some (a, b) => IsSupported a b

/-- Mapping a cochain complex into the abelian category of the embedding. -/
abbrev ambient (i : E ⥤ A) [i.Additive] :
    CochainComplex E ℤ ⥤ CochainComplex A ℤ :=
  i.mapHomologicalComplex (ComplexShape.up ℤ)

/-- The full subcategory specified by support and, optionally, ambient acyclicity. -/
def objects (i : E ⥤ A) [i.Additive] (window : Option (ℤ × ℤ)) (acyclic : Bool) :
    ObjectProperty (CochainComplex E ℤ) :=
  fun K => support window K ∧ (acyclic = true → (ambient i |>.obj K).Acyclic)

abbrev Complexes (i : E ⥤ A) [i.Additive] (window : Option (ℤ × ℤ)) (acyclic : Bool) :=
  (objects i window acyclic).FullSubcategory

abbrev Bounded (i : E ⥤ A) [i.Additive] := Complexes i none false
abbrev BoundedAcyclic (i : E ⥤ A) [i.Additive] := Complexes i none true
abbrev Interval (i : E ⥤ A) [i.Additive] (a b : ℤ) := Complexes i (some (a, b)) false
abbrev IntervalAcyclic (i : E ⥤ A) [i.Additive] (a b : ℤ) := Complexes i (some (a, b)) true

/-- The fully faithful complex functor restricted to the full subcategory. -/
abbrev inclusion (i : E ⥤ A) [i.Additive] (window : Option (ℤ × ℤ)) (acyclic : Bool) :
    Complexes i window acyclic ⥤ CochainComplex A ℤ :=
  (objects i window acyclic).ι ⋙ ambient i

variable {i : E ⥤ A} [i.Additive] {window : Option (ℤ × ℤ)} {acyclic : Bool}

def cofibrations (D : ExactStructureData E) :
    MorphismProperty (Complexes i window acyclic) :=
  fun _ _ f => ∀ n : ℤ, ExactStructureData.IsFirstLeg D.IsConflation (f.hom.f n)

def deflations (D : ExactStructureData E) :
    MorphismProperty (Complexes i window acyclic) :=
  fun _ _ f => ∀ n : ℤ, ExactStructureData.IsSecondLeg D.IsConflation (f.hom.f n)

def v : MorphismProperty (Complexes i window acyclic) := MorphismProperty.isomorphisms _

def w : MorphismProperty (Complexes i window acyclic) :=
  fun _ _ f => QuasiIso ((inclusion i window acyclic).map f)

instance : Preadditive (Complexes i window acyclic) :=
  inferInstanceAs (Preadditive (objects i window acyclic).FullSubcategory)

def conflations (D : ExactStructureData E) (S : ShortComplex (Complexes i window acyclic)) :
    Prop :=
  ∀ n : ℤ, D.IsConflation
    (S.map ((objects i window acyclic).ι ⋙ HomologicalComplex.eval E (ComplexShape.up ℤ) n))


/-- Whether the specified degree belongs to the support interval. -/
def containsDegree (window : Option (ℤ × ℤ)) (n : ℤ) : Prop :=
  match window with
  | none => True
  | some (a, b) => a ≤ n ∧ n ≤ b

/-- Place an object in one degree with zero differential. -/
noncomputable def single (i : E ⥤ A) [i.Additive]
    (window : Option (ℤ × ℤ)) (n : ℤ) (hn : containsDegree window n) :
    E ⥤ Complexes i window false :=
  (objects i window false).lift (HomologicalComplex.single E (ComplexShape.up ℤ) n)
    (fun X => ⟨by
      have hz (a b : ℤ) (ha : a ≤ n) (hb : n ≤ b) :
          IsSupported a b ((HomologicalComplex.single E (ComplexShape.up ℤ) n).obj X) := by
        intro m hm
        apply HomologicalComplex.isZero_single_obj_X
        rintro rfl
        exact hm.elim (not_lt_of_ge ha) (not_lt_of_ge hb)
      cases window with
      | none => exact ⟨n, n, hz n n le_rfl le_rfl⟩
      | some ab => exact hz ab.1 ab.2 hn.1 hn.2,
      by simp⟩)

/-- Evaluation at a single degree. -/
def evaluation (i : E ⥤ A) [i.Additive] (window : Option (ℤ × ℤ)) (acyclic : Bool) (n : ℤ) :
    Complexes i window acyclic ⥤ E :=
  (objects i window acyclic).ι ⋙ HomologicalComplex.eval E (ComplexShape.up ℤ) n

end KTheoryFoundations.BoundedComplexes

namespace KTheoryFoundations.Specs.C10Complexes

open BoundedComplexes

def ComplexCategoryType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    (i : E ⥤ A) [i.Additive], Option (ℤ × ℤ) → Bool → Type (max u v)

def complexCategoryValue : ComplexCategoryType :=
  fun i _ window acyclic => Complexes i window acyclic

def Structures : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i)
    (window : Option (ℤ × ℤ)) (acyclic : Bool),
    letI := h.additive
    ∃ (bip : HasFiniteBiproducts (Complexes i window acyclic)),
      letI := bip
      ∃ (e : ExactStructureData (Complexes i window acyclic))
        (wv ww : Waldhausen.WaldhausenStructure (Complexes i window acyclic)),
        e.IsConflation = conflations D ∧
        wv.cofibrations = cofibrations D ∧ ww.cofibrations = cofibrations D ∧
        wv.weakEquivalences = v ∧ ww.weakEquivalences = w

def Conflations : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i)
    {window : Option (ℤ × ℤ)} {acyclic : Bool},
    letI := h.additive
    ∀ (S : ShortComplex (Complexes i window acyclic)),
      conflations D S ↔ (S.map (inclusion i window acyclic)).ShortExact

def AdmissibleLegs : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i)
    {window : Option (ℤ × ℤ)} {acyclic : Bool},
    letI := h.additive
    ∀ {X Y : Complexes i window acyclic} (f : X ⟶ Y),
      (cofibrations D f ↔ ExactStructureData.IsFirstLeg (conflations D) f) ∧
      (deflations D f ↔ ExactStructureData.IsSecondLeg (conflations D) f) ∧
      (deflations D f ↔ ∀ n : ℤ, Epi (((inclusion i window acyclic).map f).f n))

def PushoutsAndPullbacks : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i)
    {window : Option (ℤ × ℤ)} {acyclic : Bool},
    letI := h.additive
    let F := inclusion i window acyclic
    (∀ {U V X : Complexes i window acyclic} {j : U ⟶ V} (f : U ⟶ X),
      cofibrations D j → ∃ (P : Complexes i window acyclic) (a : V ⟶ P) (b : X ⟶ P),
        IsPushout (F.map j) (F.map f) (F.map a) (F.map b) ∧ cofibrations D b) ∧
    (∀ {U V X : Complexes i window acyclic} {q : U ⟶ V} (g : X ⟶ V),
      deflations D q → ∃ (P : Complexes i window acyclic) (a : P ⟶ U) (b : P ⟶ X),
        IsPullback (F.map a) (F.map b) (F.map q) (F.map g) ∧ deflations D b)

def QuotientCriterion : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i)
    {window : Option (ℤ × ℤ)} {acyclic : Bool},
    letI := h.additive
    ∀ (W : Waldhausen.WaldhausenStructure (Complexes i window acyclic)),
      W.cofibrations = cofibrations D →
      ∀ {X Y Q : Complexes i window acyclic} {f : X ⟶ Y} {q : Y ⟶ Q},
        _root_.Specs.KTheoryFoundations.Waldhausen.isCofibrationSequence W f q →
          (w f ↔ ((inclusion i window acyclic).obj Q).Acyclic)

def SingleAndEvaluation : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i)
    {window : Option (ℤ × ℤ)},
    letI := h.additive
    ∀ (bip : HasFiniteBiproducts (Complexes i window false)),
      letI := bip
      ∀ (e : ExactStructureData (Complexes i window false)),
        e.IsConflation = conflations D →
        ∀ (n : ℤ) (hn : containsDegree window n),
          C01.isExactFunctorValue D e (single i window n hn) ∧
          C01.isExactFunctorValue e D (evaluation i window false n)

def SingleWaldhausenExact : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i),
    letI := h.additive
    ∀ {window : Option (ℤ × ℤ)} (n : ℤ) (hn : containsDegree window n)
      (W : Waldhausen.WaldhausenStructure E),
        W.cofibrations = (fun _ _ f => ExactStructureData.IsFirstLeg D.IsConflation f) →
        W.weakEquivalences = MorphismProperty.isomorphisms E →
        ∀ (V : Waldhausen.WaldhausenStructure (Complexes i window false)),
          V.cofibrations = cofibrations D →
          _root_.Specs.KTheoryFoundations.Waldhausen.isExact W V (single i window n hn)

def AcyclicComplexes : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i),
    letI := h.additive
    ∀ {window : Option (ℤ × ℤ)},
      (∀ {X Y : Complexes i window true} (f : X ⟶ Y), w f) ∧
      (∀ (S : ShortComplex (Complexes i window false)), conflations D S →
        let F := inclusion i window false
        (∀ n, IsZero ((F.obj S.X₁).homology n)) →
        (∀ n, IsZero ((F.obj S.X₃).homology n)) →
        ∀ n, IsZero ((F.obj S.X₂).homology n))

end KTheoryFoundations.Specs.C10Complexes
