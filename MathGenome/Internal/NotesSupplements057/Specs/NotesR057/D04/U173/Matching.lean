import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Chains

/-! R057-D04-173. Geometric operations on indexed occurrences before collection. -/
noncomputable section
open Set
open scoped ContDiff
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C06.JordanRegions.Model
open Specs.D04.C06.NullCovers.Model (ContentZero)
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model (Piece)
open Specs.NotesR057.D04.U173.Chains.Model

namespace Specs.NotesR057.D04.U173.Matching
namespace Model
variable {d n m : ℕ} {O : Set (E n)} {P : Fin m → Piece d O}

/-- Signed agreement on the actual regions. BijOn also separates empty regions
from singletons. In degree zero the only possible parameter is zero. -/
def Transport (p q : WeightedPatch d O) (δ : ℤ) : Prop :=
  (δ = 1 ∨ δ = -1) ∧
  (∃ h : LocalReparametrization p.patch.region q.patch.region (δ : ℝ),
    EqOn p.patch.map (q.patch.map ∘ h.map) p.patch.region ∧
    EqOn p.weight q.weight (q.patch.map '' q.patch.region)) ∧
  (d = 0 → p.patch.region.Nonempty →
    δ = 1 ∧ p.patch.map 0 = q.patch.map 0 ∧
    p.weight (p.patch.map 0) = q.weight (q.patch.map 0))

def Carried (x y : Occurrence P) : Prop :=
  y.owner = x.owner ∧ y.multiplicity = x.multiplicity ∧
  ∃ δ, Transport x.weighted y.weighted δ ∧
    signInt y.orientation = signInt x.orientation * δ

/-- Finite rules with disjoint sums for applying a rule in context.
Reindexing permits arbitrary enumerations, including the dependent owner type.
An empty cover deletes an empty occurrence. Repeated localization multiplies
the partition factors. -/
inductive Refinement {d n m : ℕ} {O : Set (E n)} {P : Fin m → Piece d O} :
    {ι κ : Type} → [Fintype ι] → [Fintype κ] →
    (ι → Occurrence P) → (κ → Occurrence P) → Prop
  | reindex {ι κ : Type} [Fintype ι] [Fintype κ]
      (L : ι → Occurrence P) (R : κ → Occurrence P)
      (e : κ ≃ ι) (he : ∀ i, R i = L (e i)) : Refinement L R
  | trans {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
      {L : ι → Occurrence P} {M : κ → Occurrence P} {R : τ → Occurrence P}
      (a : Refinement L M) (b : Refinement M R) : Refinement L R
  | append {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]
      {L : ι → Occurrence P} {R : κ → Occurrence P}
      {L' : τ → Occurrence P} {R' : υ → Occurrence P}
      (a : Refinement L R) (b : Refinement L' R') :
      Refinement (Sum.elim L L') (Sum.elim R R')
  | cover (x : Occurrence P) (k : ℕ) (S : Fin k → Set (E d))
      (hj : ∀ i, Jordan (S i)) (hs : ∀ i, S i ⊆ x.weighted.patch.region)
      (hc : x.weighted.patch.region = ⋃ i, S i)
      (hz : ∀ i j, i ≠ j → ContentZero (S i ∩ S j)) :
      Refinement (fun _ : Fin 1 => x) (fun i : Fin k =>
        { x with weighted := restrictWeighted x.weighted (S i) (hj i) (hs i) })
  | representative (x : Occurrence P) (q : WeightedPatch d O)
      (hr : x.weighted.patch.region = q.patch.region)
      (hf : EqOn x.weighted.patch.map q.patch.map q.patch.region)
      (hw : EqOn x.weighted.weight q.weight (q.patch.map '' q.patch.region)) :
      Refinement (fun _ : Fin 1 => x) (fun _ : Fin 1 => { x with weighted := q })
  | localize (x : Occurrence P) (k : ℕ) (w : Fin k → E n → ℝ)
      (smooth : ∀ i, ContDiff ℝ ∞ (w i)) (positive : ∀ i z, 0 ≤ w i z)
      (unity : ∃ V, IsOpen V ∧ x.weighted.patch.map '' x.weighted.patch.region ⊆ V ∧
        ∀ z ∈ V, ∑ i, w i z = 1) :
      Refinement (fun _ : Fin 1 => x) (fun i : Fin k =>
        { x with weighted := multiplyWeight x.weighted (w i) (smooth i).continuous.continuousOn })
  | transport (x y : Occurrence P) (h : Carried x y) :
      Refinement (fun _ : Fin 1 => x) (fun _ : Fin 1 => y)

def Paired (x y : Occurrence P) : Prop :=
  ∃ δ, Transport x.weighted y.weighted δ ∧
    x.multiplicity * signInt x.orientation * δ + y.multiplicity * signInt y.orientation = 0 ∧
    ((P x.owner.1).body.isRight = true → (P y.owner.1).body.isRight = true →
      x.multiplicity = y.multiplicity ∧ signInt x.orientation * δ = -signInt y.orientation)

/-- Final accounting, independent of the history of subdivision. -/
structure Accounting {ι : Type} {r : ℕ} (L : ι → Occurrence P)
    (outer : Fin r → Occurrence P) where
  pairCount : ℕ
  enumerate : (Fin r ⊕ (Fin pairCount × Bool)) ≃ ι
  outside : ∀ i, Carried (L (enumerate (.inl i))) (outer i)
  inside : ∀ j, Paired (L (enumerate (.inr (j, false)))) (L (enumerate (.inr (j, true))))

def Matched (P : Fin m → Piece d O) (a : Fin m → ℤ) {r : ℕ}
    (outer : Fin r → Occurrence P) : Prop :=
  ∃ (k : ℕ) (L : Fin k → Occurrence P), Refinement (original P a) L ∧ Nonempty (Accounting L outer)

end Model
open Model

def TransportType := {d n : ℕ} → {O : Set (E n)} →
  WeightedPatch d O → WeightedPatch d O → ℤ → Prop
def CarriedType := {d n m : ℕ} → {O : Set (E n)} → {P : Fin m → Piece d O} →
  Occurrence P → Occurrence P → Prop
def PairedType := CarriedType
def RefinementType := {d n m : ℕ} → {O : Set (E n)} → {P : Fin m → Piece d O} →
  {ι κ : Type} → [Fintype ι] → [Fintype κ] → (ι → Occurrence P) → (κ → Occurrence P) → Prop
def AccountingType := {d n m : ℕ} → {O : Set (E n)} → {P : Fin m → Piece d O} →
  {ι : Type} → {r : ℕ} → (ι → Occurrence P) → (Fin r → Occurrence P) → Type
def MatchedType := {d n m : ℕ} → {O : Set (E n)} → (P : Fin m → Piece d O) →
  (Fin m → ℤ) → {r : ℕ} → (Fin r → Occurrence P) → Prop
def TransportValue : TransportType := @Model.Transport
def CarriedValue : CarriedType := @Model.Carried
def RefinementValue : RefinementType := @Model.Refinement
def PairedValue : PairedType := @Model.Paired
def AccountingValue : AccountingType := @Model.Accounting
def MatchedValue : MatchedType := @Model.Matched
end Specs.NotesR057.D04.U173.Matching
