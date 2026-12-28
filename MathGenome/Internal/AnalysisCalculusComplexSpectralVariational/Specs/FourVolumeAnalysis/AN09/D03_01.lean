import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-! AN09-D03-01. Completeness is unnecessary for the definitions.
Use real scalar restriction on complex Banach spaces. -/
noncomputable section
open Filter Topology
namespace Specs.FourVolumeAnalysis.AN09
universe u v

def graphValueType := ∀ {X : Type u}, Set (X × X) → X → Set X

def graphValue {X : Type u} : Set (X × X) → X → Set X :=
  fun B x => {a | (x, a) ∈ B}

def graphDomainType := ∀ {X : Type u}, Set (X × X) → Set X

def graphDomain {X : Type u} : Set (X × X) → Set X :=
  fun B => {x | (graphValue B x).Nonempty}

def graphLEType := ∀ {X : Type u}, Set (X × X) → Set (X × X) → Prop

def graphLE {X : Type u} : Set (X × X) → Set (X × X) → Prop :=
  fun B C => B ⊆ C

def shiftRangeType := ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X], Set (X × X) → ℝ → Set X

def shiftRange {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] : Set (X × X) → ℝ → Set X :=
  fun B h => {z | ∃ x a, (x, a) ∈ B ∧ z = x + h • a}

def AccretiveType := ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X], Set (X × X) → Prop

def Accretive {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] : Set (X × X) → Prop :=
  fun B => ∀ ⦃x a y b : X⦄, (x, a) ∈ B → (y, b) ∈ B →
    ∀ h : ℝ, 0 < h → ‖x - y‖ ≤ ‖x - y + h • (a - b)‖

def MAccretiveType := ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X], Set (X × X) → Prop

def MAccretive {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] : Set (X × X) → Prop :=
  fun B => Accretive B ∧ ∀ h : ℝ, 0 < h → shiftRange B h = Set.univ

def MonotoneRelationType := ∀ {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X], Set (X × X) → Prop

def MonotoneRelation {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] : Set (X × X) → Prop :=
  fun B => ∀ ⦃x a y b : X⦄, (x, a) ∈ B → (y, b) ∈ B →
    0 ≤ inner ℝ (a - b) (x - y)

def MaximalMonotoneType := ∀ {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X], Set (X × X) → Prop

def MaximalMonotone {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] : Set (X × X) → Prop :=
  fun B => MonotoneRelation B ∧
    ∀ C, graphLE B C → MonotoneRelation C → C = B

def NonlinearContractionType := ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y], (X → Y) → Prop

def NonlinearContraction {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] : (X → Y) → Prop :=
  fun f => LipschitzWith 1 f

def NormConvergesType := ∀ {ι : Type u} {X : Type v} [NormedAddCommGroup X], (ι → X) → Filter ι → X → Prop

def NormConverges {ι : Type u} {X : Type v} [NormedAddCommGroup X] : (ι → X) → Filter ι → X → Prop :=
  fun f l x => Tendsto f l (𝓝 x)

def realificationType := ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X], InnerProductSpace ℝ X

@[instance_reducible]
def realification (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] : InnerProductSpace ℝ X :=
  InnerProductSpace.complexToReal

def exists_shiftType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : Set (X × X)}, MAccretive B → ∀ h : ℝ, 0 < h → ∀ z : X,
    ∃ x ∈ graphDomain B, ∃ a ∈ graphValue B x, z = x + h • a

-- The source uses the first slot for complex linearity.
def realification_innerType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (x y : X),
    letI := realification X
    inner ℝ x y = (inner ℂ y x).re

end Specs.FourVolumeAnalysis.AN09
