import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineRecoveryStateWords

namespace TopicsUA.CSP.Runtime.AffineRecoveryProjectionLayoutWordsSpec

open Affine
open Affine.LiftingQueriesSpec (projectionSpace)
open AffineRecoveryWordsSpec (Port portWord encodeCoordinate projectedFromInput tagOption)
open FieldArithmeticSpec (Request encodeList encodeSelected encodeSpace encodeVector)
open MembershipQuerySpec (coordinates)
open TimeModelSpec (Word unary pairWords readUnary unpairWords separatePair optionalPair polyTime)

abbrev Shape := List (Nat × Nat)

def spaceShape (P : PrimeSpace) : Shape :=
  (Finset.univ : Finset P.primes).sort.map fun p => (p.val, P.dimension p)

def encodeShape (blocks : Shape) : Word :=
  encodeList (fun b => unary b.1 ++ unary b.2) blocks

def coordinateAddress {P : PrimeSpace} (c : P.Coordinate) : Nat × Nat :=
  (c.1.val, c.2.val)

def scalarAddresses (blocks : Shape) : List (Nat × Nat) :=
  blocks.flatMap fun b => (List.range b.2).map fun i => (b.1, i)

def projectShape : Shape → Word → Shape
  | [], _ => []
  | (p, n) :: blocks, mask =>
    (p, (mask.take n).count true) :: projectShape blocks (mask.drop n)

def setSelected (blocks : Shape) (address : Nat × Nat) (mask : Word) : Word :=
  (scalarAddresses blocks).zipWith (fun a b => (a == address) || b) mask

def projectedSeedRequest (blocks : Shape) (mask : Word) : Word :=
  unary 9 ++ encodeShape (projectShape blocks mask)

def EncodeShapeEq : Prop :=
  ∀ P : PrimeSpace, encodeShape (spaceShape P) = encodeSpace P

def ScalarAddressesEq : Prop :=
  ∀ P : PrimeSpace, scalarAddresses (spaceShape P) = (coordinates P).map coordinateAddress

def ProjectShapeEq : Prop :=
  ∀ (P : PrimeSpace) (s : Finset P.Coordinate),
    projectShape (spaceShape P) (encodeSelected P s) = spaceShape (projectionSpace P s)

def SetSelectedEq : Prop :=
  ∀ (P : PrimeSpace) (c : P.Coordinate) (s : Finset P.Coordinate),
    setSelected (spaceShape P) (coordinateAddress c) (encodeSelected P s) =
      encodeSelected P (insert c s)

def ProjectedSeedRequestEq : Prop :=
  ∀ (P : PrimeSpace) (s : Finset P.Coordinate),
    projectedSeedRequest (spaceShape P) (encodeSelected P s) =
      (Request.seeds (projectionSpace P s)).encode

namespace MaskPrefix

def count : Nat → Word → Option (Nat × Word)
  | 0, input => some (0, input)
  | _ + 1, [] => none
  | n + 1, b :: input =>
    (count n input).map (fun (k, tail) => (k + if b then 1 else 0, tail))

def countInput (input : Word) : Option (Word × Word) := do
  let (n, mask) ← readUnary input
  let (k, rest) ← count n mask
  return (unary k, rest)

def CountInputTime : Prop :=
  polyTime id id (optionalPair ∘ countInput)

def CountInputTake : Prop :=
  ∀ {n : Nat} {mask : Word}, n ≤ mask.length →
    countInput (unary n ++ mask) = some (unary ((mask.take n).count true), mask.drop n)

end MaskPrefix

def setMaskBit (input : Word) : Option Word := do
  let (front, back) ← unpairWords input
  let _ :: tail := back | none
  return front ++ true :: tail

def SetMaskBitTime : Prop := polyTime id tagOption setMaskBit

def SetMaskBitSelected : Prop :=
  ∀ (P : PrimeSpace) (c : P.Coordinate) (s : Finset P.Coordinate),
    setMaskBit (unary ((scalarAddresses (spaceShape P)).idxOf (coordinateAddress c)) ++
      encodeSelected P s) = some (encodeSelected P (insert c s))

namespace AddressBlock

def pairWord (p : Nat × Word) : Word := separatePair (unary p.1, p.2)

/-- Ordered output of one dimension block with its already encoded prime label. -/
def addresses (p : Nat × Word) : Word :=
  (List.range p.1).flatMap (fun i => p.2 ++ unary i)

def AddressesTime : Prop := polyTime pairWord id addresses

def AddressesEq : Prop :=
  ∀ (d : Nat) (p : Word), addresses (d, p) = (List.range d).flatMap (fun i => p ++ unary i)

end AddressBlock

def projectInput (P : PrimeSpace) (s : Finset P.Coordinate) : Word :=
  pairWords (encodeSpace P) (encodeSelected P s)

def insertInput (P : PrimeSpace) (c : P.Coordinate) (s : Finset P.Coordinate) : Word :=
  pairWords (encodeSpace P) (pairWords (encodeCoordinate c) (encodeSelected P s))

def OutputSize {α : Type} (encode : α → Word) (f : Word → α) : Prop :=
  ∃ p : Polynomial Nat, ∀ input, (encode (f input)).length ≤ p.eval input.length

def CheckedWord (f : Word → Option Word) : Prop :=
  polyTime id tagOption f ∧ OutputSize tagOption f

/-- A completely consumed counted header and exactly one mask bit per coordinate. -/
def CompleteMaskInput (header mask : Word) : Prop :=
  ∃ blocks : Shape, header = encodeShape blocks ∧ mask.length = (blocks.map Prod.snd).sum

def ProjectHeaderSound (f : Word → Option Word) : Prop :=
  ∀ input output, f input = some output →
    ∃ header mask, input = pairWords header mask ∧ CompleteMaskInput header mask

def InsertSelectedSound (f : Word → Option Word) : Prop :=
  ∀ input output, f input = some output →
    ∃ header address mask, input = pairWords header (pairWords address mask) ∧
      CompleteMaskInput header mask

/-- Successful compression preserves every block, including unselected blocks. -/
def ProjectHeader (f : Word → Option Word) : Prop :=
  CheckedWord f ∧ ProjectHeaderSound f ∧ ∀ (P : PrimeSpace) (s : Finset P.Coordinate),
    f (projectInput P s) = some (encodeSpace (projectionSpace P s))

def InsertSelected (f : Word → Option Word) : Prop :=
  CheckedWord f ∧ InsertSelectedSound f ∧ ∀ (P : PrimeSpace) (c : P.Coordinate)
    (s : Finset P.Coordinate), f (insertInput P c s) = some (encodeSelected P (insert c s))

def SeedRequest (f : Word → Option Word) : Prop :=
  CheckedWord f ∧ ProjectHeaderSound f ∧ ∀ (P : PrimeSpace) (s : Finset P.Coordinate),
    f (projectInput P s) = some ((Request.seeds (projectionSpace P s)).encode)

def PendingAddresses (f : Word → Option Word) : Prop :=
  CheckedWord f ∧ ∀ P : PrimeSpace,
    f (encodeSpace P) = some (encodeList encodeCoordinate (coordinates P))

/-- The initial ask has an empty projected point, an ambient empty selection, and
a continuation whose saved state records the complete ordered pending list. -/
def StartProjected (f : Word → Port) : Prop :=
  polyTime id portWord f ∧ OutputSize portWord f ∧
    ∀ P : PrimeSpace,
      f (encodeSpace P) =
        .ask (some (encodeSelected P ∅)) (encodeVector (0 : (projectionSpace P ∅).Point))
          ([true, false, false] ++ pairWords (projectedFromInput P (coordinates P) ∅ []) [])

def ProjectionLayoutWords : Prop :=
  ∃ (projectHeader insertSelected seedRequest pendingAddresses : Word → Option Word)
    (startProjected : Word → Port),
    ProjectHeader projectHeader ∧ InsertSelected insertSelected ∧ SeedRequest seedRequest ∧
      PendingAddresses pendingAddresses ∧ StartProjected startProjected


def spaceShapeType := type_of% spaceShape
def encodeShapeType := type_of% encodeShape
def coordinateAddressType := type_of% @coordinateAddress
def scalarAddressesType := type_of% scalarAddresses
def projectShapeType := type_of% projectShape
def setSelectedType := type_of% setSelected
def projectedSeedRequestType := type_of% projectedSeedRequest
def MaskPrefix.countInputType := type_of% MaskPrefix.countInput
def setMaskBitType := type_of% setMaskBit
def AddressBlock.addressesType := type_of% AddressBlock.addresses

end TopicsUA.CSP.Runtime.AffineRecoveryProjectionLayoutWordsSpec
