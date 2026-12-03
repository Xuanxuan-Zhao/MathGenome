import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.MarkedIntervals
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.QuillenA
import Batteries.Tactic.OpenPrivate

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v d w

noncomputable section

namespace KTheoryFoundations.Specs.StabilizedIntervals

open C07 MarkedIntervals
open MarkedIntervals.Action.Stabilized
open TopologyModelSpec (classifyingSpace classifyingVertex)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section Action

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {D : Type d} [Category.{w} D] {a : Action E D}

/-- The interval transported along a selected representative of an addition. -/
abbrev liftTarget {X : a.Objects} {L : E}
    (f : Slots.Rep (single X.denominator) (single L)) : a.Objects :=
  ⟨L, a.add f.summand X.interval⟩

/-- The lift has the selected base isomorphism and the identity on the transported interval. -/
abbrev liftRepresentative {X : a.Objects} {L : E}
    (f : Slots.Rep (single X.denominator) (single L)) : Rep a X (liftTarget f) :=
  ⟨f.summand, f.leg (), 𝟙 _⟩

end Action

/-- The displayed lifts have the cocartesian universal property for all factorizations. -/
def ChosenLift : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {D : Type d} [Category.{w} D] {a : Action E D} {X : a.Objects} {L : E}
    (f : Slots.Rep (single X.denominator) (single L)),
    (denominatorFunctor a).IsStronglyCocartesian (Slots.arrow f)
      (represented (liftRepresentative (a := a) f))

/-- The strict fiber over an addition object is the category acted upon. -/
def StrictFiber : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {D : Type d} [Category.{w} D] (a : Action E D) (L : E),
    Nonempty (D ≌ (denominatorFunctor a).Fiber (single L))

section Intervals

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable (A : ExactStructureData E)

open private transport_conflation from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.MarkedIntervals

/-- The conflation with zero kernel, middle term and quotient. -/
def zeroMark : Marked A := by
  let S := ShortComplex.mk (𝟙 (0 : E)) (0 : (0 : E) ⟶ (0 : E)) (by simp)
  refine ⟨S, transport_conflation A (A.admissibleMono_id _) ?_⟩
  exact Cofork.IsColimit.mk _ (fun _ => 0)
    (fun s => (isZero_zero E).eq_of_src _ _)
    (fun s m _ => (isZero_zero E).eq_of_src _ _)

/-- The distinguished object has zero denominator and the all-zero marked interval. -/
abbrev markedZero : StabilizedMarked A := ⟨0, zeroMark A⟩

/-- The distinguished bare interval is the image of the all-zero marked one. -/
abbrev bareZero : StabilizedBare A := (stabilizedForget A).obj (markedZero A)

end Intervals

/-- The incoming comma categories of the marked-interval projection have contractible realizations. -/
def CommaContractible : Prop :=
  ∀ {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) (L : Addition E),
    ContractibleSpace (classifyingSpace.obj (Cat.of
      (CostructuredArrow (denominatorFunctor (markedAction A)) L)))

/-- The marked stabilization contracts to its distinguished zero vertex. -/
def MarkedContraction : Prop :=
  ∀ {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E),
    (ContinuousMap.id (classifyingSpace.obj (Cat.of (StabilizedMarked A)))).Homotopic
      (ContinuousMap.const _ (classifyingVertex (markedZero A)))

/-- The bare stabilization contracts to the corresponding distinguished zero vertex. -/
def BareContraction : Prop :=
  ∀ {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E),
    (ContinuousMap.id (classifyingSpace.obj (Cat.of (StabilizedBare A)))).Homotopic
      (ContinuousMap.const _ (classifyingVertex (bareZero A)))

end KTheoryFoundations.Specs.StabilizedIntervals
