import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizedFiberCombining
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizedIntervalProjection

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u

noncomputable section

namespace KTheoryFoundations.Specs.StabilizedFiber

open C07 MarkedIntervals IntervalProjection
open Action.Stabilized

attribute [local instance] C03.categoryValue hasBinaryBiproducts_of_finite_biproducts

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructureData E}

/-- The split extension is the orbit of the unit extension under common addition. -/
abbrev splitObject (h : ExtensionBase.IsSplit A) (C : E) (X : Fractions E) :
    StabilizedFixed A C :=
  StabilizedFiberCombining.orbitObject (Fixed.action A C) (ExtensionBase.unit h C).fixed X

/-- This common-summand representative extends the numerator leg over the
identity of the quotient. -/
abbrev splitRepresentative (h : ExtensionBase.IsSplit A) (C : E)
    {X Y : Fractions E} (f : Slots.Rep X Y) :
    Rep (Fixed.action A C) (splitObject h C X) (splitObject h C Y) :=
  StabilizedFiberCombining.orbitRepresentative (Fixed.action A C)
    (ExtensionBase.unit h C).fixed f

abbrev IsSplitExtensionFunctor (h : ExtensionBase.IsSplit A) (C : E)
    (F : Fractions E ⥤ StabilizedFixed A C) : Prop :=
  StabilizedFiberCombining.IsSplitOrbit h C F

/-- The split-extension functor induces a homotopy equivalence on classifying spaces. -/
def SplitComparison : Prop :=
  ∀ {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) (h : ExtensionBase.IsSplit A) (C : E),
    ∃ F : Fractions E ⥤ StabilizedFixed A C,
      IsSplitExtensionFunctor h C F ∧
        P202Specs.Topology.HasHomotopyInverse
          (TopologyModelSpec.classifyingSpace.map F.toCatHom).hom

/-- The span with zero apex represents the inclusion of zero. -/
def alpha (h : ExtensionBase.IsSplit A) (C : E) :
    (⟨0⟩ : QuillenObject A) ⟶ (⟨C⟩ : QuillenObject A) :=
  C03.classOfSpanValue
    ⟨0, 𝟙 _, 0, A.admissibleEpi_id _,
      ⟨C, 𝟙 C, (ExtensionBase.unit h C).fixed.zero, (ExtensionBase.unit h C).fixed.conflation⟩⟩

/-- The reverse of the deflation to zero has apex C and identity right leg. -/
def beta (h : ExtensionBase.IsSplit A) (C : E) :
    (⟨0⟩ : QuillenObject A) ⟶ (⟨C⟩ : QuillenObject A) :=
  let S := ShortComplex.mk (𝟙 C) (0 : C ⟶ (0 : E)) (by simp)
  C03.classOfSpanValue
    ⟨C, 0, 𝟙 _, ⟨C, 𝟙 C, S.zero,
      (h S).mpr ⟨ShortComplex.Splitting.ofIsIsoOfIsZero S
        (show IsIso (𝟙 C) from inferInstance) (isZero_zero E)⟩⟩, A.admissibleMono_id _⟩

/-- Cartesian pullback gives the identity and numerator translation on the two
specified spans out of zero, and all Cartesian base changes are homotopy
equivalences on classifying spaces. The projection and retractions are given
by the shared interval projection interface. -/
def BaseChangeEquivalences : Prop :=
  ∀ {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) (h : ExtensionBase.IsSplit A)
    (q : Marked A ⥤ QuillenObject A) (p : StabilizedMarked A ⥤ QuillenObject A),
    Projects A q → Stabilizes A q p →
    ∀ (j : ∀ C : E, stabilizedFixedForget A C ⋙ p =
          (Functor.const (StabilizedFixed A C)).obj (⟨C⟩ : QuillenObject A)),
    (∀ C : E, (Functor.Fiber.inducedFunctor (j C)).IsEquivalence) →
    ∀ (R : ∀ C : QuillenObject A, StructuredArrow C p ⥤ p.Fiber C)
      (adj : ∀ C, strictFiberToComma p C ⊣ R C),
    (∀ (C : QuillenObject A) (Z : StructuredArrow C p),
      p.IsStronglyCartesian Z.hom ((adj C).counit.app Z).right) →
    CoherentBaseChange p R →
    (∀ (F : ∀ C : E, Fractions E ⥤ StabilizedFixed A C),
      (∀ C, IsSplitExtensionFunctor h C (F C)) →
      ∀ C : E,
        Nonempty ((F C ⋙ Functor.Fiber.inducedFunctor (j C) ⋙
          fiberBaseChange p R (alpha h C)) ≅
          (F 0 ⋙ Functor.Fiber.inducedFunctor (j 0))) ∧
        Nonempty ((F C ⋙ Functor.Fiber.inducedFunctor (j C) ⋙
          fiberBaseChange p R (beta h C)) ≅
          (secondTranslation C ⋙ F 0 ⋙ Functor.Fiber.inducedFunctor (j 0)))) ∧
    ∀ {C D : QuillenObject A} (f : C ⟶ D),
      P202Specs.Topology.HasHomotopyInverse
        (TopologyModelSpec.classifyingSpace.map (fiberBaseChange p R f).toCatHom).hom

end KTheoryFoundations.Specs.StabilizedFiber
