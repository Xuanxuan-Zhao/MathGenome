import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ExactRelationUniversalProperty
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StandardExactStructures
import Mathlib.CategoryTheory.Simple
import Mathlib.Data.Finsupp.Basic

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace KTheoryFoundations.FiniteLength
open ExactKZeroPresentation

/-- The small type of isomorphism classes represented by simple objects. -/
abbrev SimpleClasses (E : Type u) [Category.{v} E] [HasZeroMorphisms E]
    [EssentiallySmall.{w} E] : Type w :=
  { c : ObjectClasses.{w} E // ∃ X : E, Simple X ∧ objectClass X = c }

/-- The class of a simple object. -/
noncomputable def simpleClass {E : Type u} [Category.{v} E] [HasZeroMorphisms E]
    [EssentiallySmall.{w} E] (X : E) (hX : Simple X) : SimpleClasses.{w} E :=
  ⟨objectClass X, ⟨X, hX, rfl⟩⟩

variable {E : Type u} [Category.{v} E] [Abelian E]

/-- A finite filtration starting at zero and having simple successive quotients,
presented by its successive short exact sequences. -/
inductive Series : E → Type (max u v)
  | zero {X : E} (hX : IsZero X) : Series X
  | snoc (S : ShortComplex E) (hS : S.ShortExact) (h : Simple S.X₃)
      (s : Series S.X₁) : Series S.X₂

/-- An object has finite length if it admits a finite composition series. -/
abbrev HasFiniteLength (X : E) : Prop := Nonempty (Series X)

/-- The multiset of simple factors of a given composition series. -/
noncomputable def Series.factors [EssentiallySmall.{w} E] :
    {X : E} → Series X → Multiset (SimpleClasses.{w} E)
  | _, .zero _ => 0
  | _, .snoc S _ h s => simpleClass S.X₃ h ::ₘ s.factors

/-- The integer vector counting how many times each simple class occurs. -/
noncomputable def Series.multiplicities [EssentiallySmall.{w} E] {X : E} (s : Series X) :
    SimpleClasses.{w} E →₀ ℤ :=
  (s.factors.map fun c => Finsupp.single c (1 : ℤ)).sum

end KTheoryFoundations.FiniteLength

namespace KTheoryFoundations.Specs.A08Length

open FiniteLength

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Composition factors are independent of the series, including across isomorphisms. -/
def FactorsIndependent : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Abelian E] [EssentiallySmall.{w} E],
    (∀ X : E, HasFiniteLength X) →
    ∀ {X Y : E}, (X ≅ Y) → ∀ (s : Series X) (t : Series Y), s.factors.{w} = t.factors.{w}

/-- In a short exact sequence, the composition series of the ends combine into
a composition series of the middle with the sum of their factor multisets. -/
def FactorsAdditive : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Abelian E] [EssentiallySmall.{w} E]
    {S : ShortComplex E}, S.ShortExact →
    ∀ (s : Series S.X₁) (t : Series S.X₃),
      ∃ r : Series S.X₂, r.factors.{w} = s.factors.{w} + t.factors.{w}

/-- For the usual abelian exact structure the multiplicity vector gives the
Grothendieck group isomorphism with the free abelian group on simple classes. -/
def MultiplicityEquivalence : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Abelian E] [EssentiallySmall.{w} E]
    (A : ExactStructureData E), (∀ S : ShortComplex E, A.IsConflation S ↔ S.ShortExact) →
    (∀ X : E, HasFiniteLength X) →
    ∃ e : A06Def.exactKZeroValue.{w} A ≃+ (SimpleClasses.{w} E →₀ ℤ),
      (∀ (X : E) (s : Series X), e (A06Def.ofObjValue.{w} A X) = s.multiplicities) ∧
      (∀ (X : E) (h : Simple X),
        e.symm (Finsupp.single (simpleClass X h) 1) = A06Def.ofObjValue.{w} A X)

end KTheoryFoundations.Specs.A08Length
