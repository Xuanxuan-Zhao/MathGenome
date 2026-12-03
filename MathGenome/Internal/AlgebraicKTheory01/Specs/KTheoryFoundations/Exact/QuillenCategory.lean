import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.ExactStructure
import Mathlib.CategoryTheory.Bicategory.Span.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.Data.Quot

/-! The canonical objects and span classes of Quillen's category. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Span

universe u v u' v'

namespace KTheoryFoundations

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

/-- A copy of the objects of the exact category, with its own morphisms. -/
structure QuillenObject (A : ExactStructureData E) where
  obj : E

namespace Specs.C03

abbrev deflations (A : ExactStructureData E) : MorphismProperty E :=
  fun _ _ p => ExactStructureData.IsSecondLeg A.IsConflation p

abbrev inflations (A : ExactStructureData E) : MorphismProperty E :=
  fun _ _ i => ExactStructureData.IsFirstLeg A.IsConflation i

abbrev AdmissibleSpan (A : ExactStructureData E) (X Y : E) :=
  Span (deflations A) (inflations A) X Y

def spanSetoid {A : ExactStructureData E} {X Y : E} : Setoid (AdmissibleSpan A X Y) where
  r S T := Nonempty (S ≅ T)
  iseqv := ⟨fun S => ⟨Iso.refl S⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩

abbrev SpanClass (A : ExactStructureData E) (X Y : E) :=
  Quotient (spanSetoid (A := A) (X := X) (Y := Y))

def spanClass {A : ExactStructureData E} {X Y : E}
    (S : AdmissibleSpan A X Y) : SpanClass A X Y :=
  Quotient.mk _ S

variable (A : ExactStructureData E)

private theorem pullback_deflation {P U V Y : E}
    {a : P ⟶ U} {b : P ⟶ V} {i : U ⟶ Y} {q : V ⟶ Y}
    (hq : deflations A q) (sq : IsPullback a b i q) : deflations A a := by
  obtain ⟨P₀, b₀, a₀, old, ha⟩ := A.admissibleEpi_pullback hq i
  let e := old.isoIsPullback _ _ sq.flip
  obtain ⟨K, k, w, h⟩ := ha
  have he := old.isoIsPullback_hom_snd _ _ sq.flip
  have hw : (k ≫ e.hom) ≫ a = 0 := by
    rw [Category.assoc, he, w]
  exact ⟨K, k ≫ e.hom, hw, A.conflation_of_iso (S := ShortComplex.mk k a₀ w)
    (ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) (by simp) (by simpa only [Iso.refl_hom, Category.comp_id] using he)) h⟩

private theorem pullback_inflation {P U V Y : E}
    {a : P ⟶ U} {b : P ⟶ V} {i : U ⟶ Y} {q : V ⟶ Y}
    (hi : inflations A i) (hq : deflations A q) (sq : IsPullback a b i q) :
    inflations A b := by
  obtain ⟨Z, r, w, h⟩ := hi
  let K := (A.isKernel h).some
  have hw : b ≫ (q ≫ r) = 0 := by
    rw [← Category.assoc, ← sq.w, Category.assoc, w, comp_zero]
  have L : IsLimit (KernelFork.ofι b hw) := by
    have hzero {T : E} (t : T ⟶ V) (ht : t ≫ (q ≫ r) = 0) :
        (t ≫ q) ≫ r = 0 := by simpa only [Category.assoc] using ht
    have liftι {T : E} (t : T ⟶ V) (ht : t ≫ (q ≫ r) = 0) :
        K.lift (KernelFork.ofι (t ≫ q) (hzero t ht)) ≫ i = t ≫ q :=
      K.fac _ WalkingParallelPair.zero
    letI : Mono i := mono_of_isLimit_fork K
    refine KernelFork.IsLimit.ofι b hw
      (fun t ht => sq.lift (K.lift (KernelFork.ofι (t ≫ q) (hzero t ht))) t (liftι t ht))
      (fun t ht => sq.lift_snd _ _ _) ?_
    intro T t ht m hm
    apply sq.hom_ext
    · rw [sq.lift_fst]
      apply (cancel_mono i).mp (by
        rw [liftι t ht, Category.assoc, sq.w, ← Category.assoc, hm])
    · simp only [sq.lift_snd, hm]
  obtain ⟨X, k, hk, hq'⟩ := A.admissibleEpi_comp hq
    (show deflations A r from ⟨U, i, w, h⟩)
  let e := IsLimit.conePointUniqueUpToIso (A.isKernel hq').some L
  exact ⟨Z, q ≫ r, hw, A.conflation_of_iso (S := ShortComplex.mk k (q ≫ r) hk)
    (ShortComplex.isoMk e (Iso.refl _) (Iso.refl _)
      (by
        simpa only [Iso.refl_hom, Category.comp_id, Fork.app_zero_eq_ι, KernelFork.ι_ofι] using
          IsLimit.conePointUniqueUpToIso_hom_comp (A.isKernel hq').some L WalkingParallelPair.zero) (by simp)) hq'⟩

instance : (deflations A).ContainsIdentities where id_mem := A.admissibleEpi_id
instance : (inflations A).ContainsIdentities where id_mem := A.admissibleMono_id
instance : (deflations A).IsStableUnderComposition where comp_mem _ _ hp hq := A.admissibleEpi_comp hp hq
instance : (inflations A).IsStableUnderComposition where comp_mem _ _ hi hj := A.admissibleMono_comp hi hj

instance : (deflations A).HasPullbacks where
  hasPullback f hp := by
    obtain ⟨_, _, _, sq, _⟩ := A.admissibleEpi_pullback hp f
    exact sq.hasPullback

instance : (deflations A).IsStableUnderBaseChange where
  of_isPullback sq hp := pullback_deflation A hp sq.flip

instance : (inflations A).IsStableUnderBaseChangeAgainst (deflations A) where
  isStableUnderBaseChangeAlong _ _ _q hq := ⟨fun sq hi => pullback_inflation A hi hq sq⟩

private abbrev asBicat (X : QuillenObject A) : SpanBicat E (deflations A) (inflations A) :=
  ⟨X.obj⟩

noncomputable def compSpan {X Y Z : E}
    (S : AdmissibleSpan A X Y) (T : AdmissibleSpan A Y Z) : AdmissibleSpan A X Z :=
  Span.comp S T

noncomputable def compClass {X Y Z : E} :
    SpanClass A X Y → SpanClass A Y Z → SpanClass A X Z :=
  Quotient.map₂ (compSpan A) (by
    intro S S' hS T T' hT
    obtain ⟨e⟩ := hS
    obtain ⟨f⟩ := hT
    let X' := asBicat A ⟨X⟩
    let Y' := asBicat A ⟨Y⟩
    let Z' := asBicat A ⟨Z⟩
    let e' : (S : X' ⟶ Y') ≅ (S' : X' ⟶ Y') := e
    let f' : (T : Y' ⟶ Z') ≅ (T' : Y' ⟶ Z') := f
    have eT := @Bicategory.whiskerRightIso _ _ X' Y' Z' S S' e' T
    have Sf := @Bicategory.whiskerLeftIso _ _ X' Y' Z' S' T T' f'
    exact ⟨eT ≪≫ Sf⟩)

@[instance_reducible]
noncomputable def categoryValue : Category.{max u v} (QuillenObject A) where
  Hom X Y := SpanClass A X.obj Y.obj
  id X := spanClass (Span.id X.obj)
  comp := compClass A
  id_comp {X Y} f := by
    induction f using Quotient.inductionOn with
    | _ S =>
      exact Quotient.sound ⟨SpanBicat.leftUnitor (c := asBicat A X) (c' := asBicat A Y) S⟩
  comp_id {X Y} f := by
    induction f using Quotient.inductionOn with
    | _ S =>
      exact Quotient.sound ⟨SpanBicat.rightUnitor (c := asBicat A X) (c' := asBicat A Y) S⟩
  assoc {W X Y Z} f g h := by
    induction f using Quotient.inductionOn with
    | _ S =>
      induction g using Quotient.inductionOn with
      | _ T =>
        induction h using Quotient.inductionOn with
        | _ U =>
          exact Quotient.sound ⟨SpanBicat.associator (c₁ := asBicat A W) (c₂ := asBicat A X)
            (c₃ := asBicat A Y) (c₄ := asBicat A Z) S T U⟩

/-- The representative of the image of a span is obtained by applying the functor
to its apex and both of its legs. -/
def mapSpanValue {A : ExactStructureData E}
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
    {B : ExactStructureData D} {F : E ⥤ D}
    (hF : C01.isExactFunctorValue A B F) {X Y : E} (S : AdmissibleSpan A X Y) :
    AdmissibleSpan B (F.obj X) (F.obj Y) where
  apex := F.obj S.apex
  l := F.map S.l
  r := F.map S.r
  wl := by
    obtain ⟨K, k, w, h⟩ := S.wl
    obtain ⟨add, exactF⟩ := hF
    let T := (ShortComplex.mk k S.l w).map F
    exact ⟨T.X₁, T.f, T.zero, exactF h⟩
  wr := by
    obtain ⟨Q, q, w, h⟩ := S.wr
    obtain ⟨add, exactF⟩ := hF
    let T := (ShortComplex.mk S.r q w).map F
    exact ⟨T.X₃, T.g, T.zero, exactF h⟩

/-- The graph of an isomorphism, given the canonical admissibility of its right leg. -/
def isoSpanValue {X Y : E} (e : X ≅ Y) : AdmissibleSpan A X Y where
  apex := X
  l := 𝟙 X
  r := e.hom
  wl := A.admissibleEpi_id X
  wr := by
    obtain ⟨Q, p, w, h⟩ := A.admissibleMono_id X
    have hp : p = 0 := by simpa using w
    have h' : e.hom ≫ (e.inv ≫ p) = 0 := by simp [hp]
    refine ⟨Q, e.inv ≫ p, h', A.conflation_of_iso (S := ShortComplex.mk (𝟙 X) p w) ?_ h⟩
    exact ShortComplex.isoMk (Iso.refl X) e (Iso.refl Q) (by simp) (by simp)


attribute [local instance] categoryValue

set_option linter.checkUnivs false

def ObjectType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E],
    ExactStructureData E → Type u

def objectValue : ObjectType := fun A => QuillenObject A

def CategoryType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E), Category.{max u v} (QuillenObject A)

def SpanType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E],
    ExactStructureData E → E → E → Type (max u v)

def spanValue : SpanType := fun A X Y => AdmissibleSpan A X Y

def ClassOfSpanType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} {X Y : QuillenObject A},
    AdmissibleSpan A X.obj Y.obj → (X ⟶ Y)

def classOfSpanValue : ClassOfSpanType := fun S => spanClass S

def IsoSpanType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} {X Y : E}, (X ≅ Y) → AdmissibleSpan A X Y

def graphSpanValue : IsoSpanType := fun {_} [_] [_] [_] {A} {_ _} e => isoSpanValue A e

def MapSpanType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E}
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
    {B : ExactStructureData D} {F : E ⥤ D},
    C01.isExactFunctorValue A B F →
    ∀ {X Y : E}, AdmissibleSpan A X Y → AdmissibleSpan B (F.obj X) (F.obj Y)

def SpanEquality : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} {X Y : QuillenObject A} {S T : AdmissibleSpan A X.obj Y.obj},
    classOfSpanValue S = classOfSpanValue T ↔
      ∃ e : S.apex ≅ T.apex, e.hom ≫ T.l = S.l ∧ e.hom ≫ T.r = S.r

def Identity : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} (X : QuillenObject A),
    𝟙 X = classOfSpanValue (X := X) (Y := X)
      ⟨X.obj, 𝟙 _, 𝟙 _, A.admissibleEpi_id _, A.admissibleMono_id _⟩

def AdmissibleProjections : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} {P U V Y : E}
    {a : P ⟶ U} {b : P ⟶ V} {i : U ⟶ Y} {q : V ⟶ Y},
    inflations A i → deflations A q → IsPullback a b i q →
      deflations A a ∧ inflations A b

def PullbackComposition : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} {X Y Z : QuillenObject A}
    (S : AdmissibleSpan A X.obj Y.obj) (T : AdmissibleSpan A Y.obj Z.obj)
    {P : E} {a : P ⟶ S.apex} {b : P ⟶ T.apex},
    IsPullback a b S.r T.l →
    ∃ (hl : deflations A (a ≫ S.l)) (hr : inflations A (b ≫ T.r)),
      classOfSpanValue S ≫ classOfSpanValue T = classOfSpanValue ⟨P, a ≫ S.l, b ≫ T.r, hl, hr⟩

def IsoCharacterization : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} {X Y : QuillenObject A} (f : X ⟶ Y),
    IsIso f ↔ ∃! e : X.obj ≅ Y.obj, f = classOfSpanValue (isoSpanValue A e)

section ExactFunctors

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
  {A : ExactStructureData E} {B : ExactStructureData D} {F G : E ⥤ D}

/-- A functor on the quotient has the stated action if it applies the given
exact functor to each object and to each admissible span representative. -/
def IsInduced (hF : C01.isExactFunctorValue A B F) (QF : QuillenObject A ⥤ QuillenObject B) :
    Prop :=
  (∀ X, QF.obj X = ⟨F.obj X.obj⟩) ∧
    ∀ {X Y : QuillenObject A} (S : AdmissibleSpan A X.obj Y.obj),
      HEq (QF.map (classOfSpanValue S))
        (classOfSpanValue (X := ⟨F.obj X.obj⟩) (Y := ⟨F.obj Y.obj⟩) (mapSpanValue hF S))

def ExactFunctorAction : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
    {A : ExactStructureData E} {B : ExactStructureData D} {F : E ⥤ D}
    (hF : C01.isExactFunctorValue A B F),
    ∃ QF : QuillenObject A ⥤ QuillenObject B, IsInduced hF QF

def NaturalIsoAction : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
    {A : ExactStructureData E} {B : ExactStructureData D} {F G : E ⥤ D}
    (hF : C01.isExactFunctorValue A B F) (hG : C01.isExactFunctorValue A B G) (e : F ≅ G),
    ∃ QF QG : QuillenObject A ⥤ QuillenObject B, IsInduced hF QF ∧ IsInduced hG QG ∧
      ∃ η : QF ≅ QG, ∀ X : QuillenObject A,
        HEq (η.hom.app X)
          (classOfSpanValue (X := ⟨F.obj X.obj⟩) (Y := ⟨G.obj X.obj⟩) (isoSpanValue B (e.app X.obj)))

def ExactEquivalenceAction : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
    {A : ExactStructureData E} {B : ExactStructureData D} (e : E ≌ D)
    (hF : C01.isExactFunctorValue A B e.functor) (hG : C01.isExactFunctorValue B A e.inverse),
    ∃ Qe : QuillenObject A ≌ QuillenObject B, IsInduced hF Qe.functor ∧ IsInduced hG Qe.inverse

end ExactFunctors

end Specs.C03
end KTheoryFoundations
