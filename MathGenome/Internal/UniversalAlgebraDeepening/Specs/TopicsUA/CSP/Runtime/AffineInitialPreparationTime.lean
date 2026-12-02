import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FieldArithmetic
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans

/-! The reference initial affine producer on canonical frame words. -/

namespace TopicsUA.CSP.Runtime.AffineInitialPreparationTimeSpec

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open FiniteDecisionSpec FieldArithmeticSpec UniversalAlgebra WalksSpec
open TimeModelSpec (unary pairWords)

universe u v
set_option linter.checkUnivs false

/-- Dimensions are looked up by prime value. An absent block contributes no input coordinates. -/
def blockDimension (P : PrimeSpace) (p : Nat) : Nat :=
  if h : p ∈ P.primes then P.dimension ⟨p, h⟩ else 0

/-- Owner ordinals and quotient values are serialized as the prefix of a mask request. -/
def encodeQuotients (P : PrimeSpace) {n : Nat} (owner : P.Coordinate → Fin n)
    (values : Fin n → List P.Point) : Word :=
  encodeSpace P ++ unary n ++
    (MembershipQuerySpec.coordinates P).flatMap (fun c => unary (owner c).val) ++
    (List.finRange n).flatMap (fun v => encodeList (fun x => encodeVector x) (values v))

section Frame

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

def variableOrder (S : Frame.{u,0} w) : Fin (Fintype.card S.Variable) ≃ S.Variable :=
  (Fintype.orderIsoFinOfCardEq S.Variable rfl).toEquiv

def quotientOwners (S : Frame.{u,0} w)
    {Q : ∀ x, LinearQuotient (domainAlgebras S.operations x)}
    (P : ProductPresentation fun x => (Q x).space) :
    P.space.Coordinate → Fin (Fintype.card S.Variable) :=
  fun c => (variableOrder S).symm (P.coordinates c).1

def quotientValues (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (P : ProductPresentation fun x => (Q x).space) :
    Fin (Fintype.card S.Variable) → List P.space.Point :=
  fun i => (S.values (variableOrder S i)).map fun a =>
    P.coordinateIso (Function.update (0 : ∀ y, (Q y).space.Point) (variableOrder S i)
      (quotientMap (Q (variableOrder S i)) a))

def quotientWord (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (P : ProductPresentation fun x => (Q x).space) : Word :=
  encodeQuotients P.space.toPrimeSpace (quotientOwners (Q := Q) S P) (quotientValues S Q P)

end Frame

section Setup

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open FiniteDecisionSpec FieldArithmeticSpec
open WalksSpec (domainAlgebras)
open TimeModelSpec (unary readUnary readList pairWords unpairWords splitPrefix)
open FrameEncodingSpec (parseFrame)

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- Use occurrence order, and sort the distinct local quotient rows by the
wire representation of their scalar vector. -/
noncomputable def initialScopeRequest (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (P : ProductPresentation fun x => (Q x).space) : Request :=
  let rows : List (ScopeRows P.space.toPrimeSpace) :=
    S.tables.map fun (T : ExplicitTable S.D) =>
      @ScopeRows.mk P.space.toPrimeSpace (scopeCoordinates P T.scope)
        ((scopeQuotientRows (D := S.D) (A := domainAlgebras S.operations) Q P T).toList.mergeSort
          (fun x y => !(List.lex (encodeVector y) (encodeVector x))))
  .scopeRows P.space.toPrimeSpace rows

/-- The two products of setup are the grouped quotient data and the exact
first field request. No equation construction happens in this adapter. -/
noncomputable def initialSetup (data : FixedData w) (S : Frame.{u,0} w) : Option Word :=
  if ∀ x, (S.domains x).Nonempty then
    match getQuotients data S with
    | none => none
    | some Q =>
      let P := groupQuotients (fun x => (Q x).space) data.validArity
      some (pairWords (quotientWord S Q P) (initialScopeRequest S Q P).encode)
  else none

noncomputable def prepareInitial (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (input : Word) : Word :=
  FrameWordScansSpec.reply (match parseFrame number w data.arityBound input with
    | none => none
    | some S => initialSetup data S)


end Setup

def PrepareInitialTime : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
  ∀ (data : FixedData w) (number : A ≃ Fin (Fintype.card A)),
    TimeModelSpec.polyTime id id (prepareInitial data number)

def PrepareInitialType := type_of% (@prepareInitial)
noncomputable def prepareInitialValue : PrepareInitialType.{u} := @prepareInitial

end TopicsUA.CSP.Runtime.AffineInitialPreparationTimeSpec
