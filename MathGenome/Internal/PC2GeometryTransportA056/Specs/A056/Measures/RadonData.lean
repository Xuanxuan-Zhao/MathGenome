import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.CompactlySupported

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal CompactlySupported
namespace A056

/-- Take X to be the open domain itself with its subspace metric. -/
abbrev RCOpen (X : Type*) [TopologicalSpace X] :=
  {s : Set X // IsOpen s ∧ IsCompact (closure s)}

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def IsRadon (μ : Measure X) : Prop :=
  BorelSpace X ∧ IsLocallyFiniteMeasure μ ∧ μ.Regular ∧ μ.InnerRegular

/-- The chosen norm on V is the variation norm on values. In particular use
the mass norm on exterior vectors, dual to comass. Restrictions are extended
by zero to X. Taking U = W enforces support in U in the measure sense. -/
def CompatibleRestrictions (m : RCOpen X → VectorMeasure X V) : Prop :=
  (∀ U, IsFiniteMeasure (m U).variation) ∧
  ∀ U W : RCOpen X, U.val ⊆ W.val → (m W).restrict U.val = m U

abbrev LocalVectorMeasure (X : Type*) (V : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :=
  {m : RCOpen X → VectorMeasure X V // CompatibleRestrictions m}

namespace LocalVectorMeasure
variable (μ : LocalVectorMeasure X V)

def coordinate (U : RCOpen X) (l : V →L[ℝ] ℝ) : SignedMeasure X :=
  VectorMeasure.mapRangeL l (μ.val U)

private theorem mono {U W : RCOpen X} (h : U.val ⊆ W.val) :
    (μ.val U).variation ≤ (μ.val W).variation := by
  rw [← μ.property.2 U W h, VectorMeasure.variation_restrict U.property.1.measurableSet]
  exact Measure.restrict_le_self

private theorem sum_sup (f : ℕ → Set X) (s : Finset ℕ) :
    (∑ i ∈ s, ⨆ U, (μ.val U).variation (f i)) =
      ⨆ U, ∑ i ∈ s, (μ.val U).variation (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, ih]
    apply ENNReal.iSup_add_iSup
    intro U W
    let Z : RCOpen X := ⟨U.val ∪ W.val, U.property.1.union W.property.1, by
      rw [closure_union]
      exact U.property.2.union W.property.2⟩
    exact ⟨Z, add_le_add (mono μ (U := U) (W := Z) Set.subset_union_left _)
      (Finset.sum_le_sum fun j _ => mono μ (U := W) (W := Z) Set.subset_union_right _)⟩

/-- Exhaust over all relatively compact opens, directed by union. -/
def variation : Measure X :=
  Measure.ofMeasurable (fun s _ => ⨆ U, (μ.val U).variation s) (by simp) (by
    intro f hf hd
    simp only [measure_iUnion hd hf, ENNReal.tsum_eq_iSup_sum, sum_sup]
    exact iSup_comm)

def VaguelyConverges {ι : Type*} (F : Filter ι) (m : ι → LocalVectorMeasure X V)
    (ν : LocalVectorMeasure X V) : Prop :=
  ∀ (l : V →L[ℝ] ℝ) (f : C_c(X, ℝ)) (U : RCOpen X), tsupport f ⊆ U.val →
    Tendsto (fun i => ∫ᵛ x, f x ∂•(m i).coordinate U l) F
      (𝓝 (∫ᵛ x, f x ∂•ν.coordinate U l))

end LocalVectorMeasure

def VaguelyConverges {ι : Type*} (F : Filter ι) (m : ι → Measure X) (ν : Measure X) : Prop :=
  ∀ f : C_c(X, ℝ), Tendsto (fun i => ∫ x, f x ∂m i) F (𝓝 (∫ x, f x ∂ν))

/-- Evaluate with the test norm N, e.g. comass, and the given pairing. -/
def pairingDualNorm {A B : Type*} (N : A → ℝ) (pair : A → B → ℝ) (b : B) : ℝ :=
  ⨆ a : {a // N a ≤ 1}, |pair a.val b|

namespace RadonDataSpec
universe u v

def rcOpenType := ∀ (X : Type u) [TopologicalSpace X],
  Type u
def rcOpenTypeValue : rcOpenType := @A056.RCOpen

def isRadonType := ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X],
  Measure X → Prop
def isRadonTypeValue : isRadonType := @A056.IsRadon

def compatibleType := ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] {V : Type v} [NormedAddCommGroup V],
  (RCOpen X → VectorMeasure X V) → Prop
def compatibleTypeValue : compatibleType := @A056.CompatibleRestrictions

def localVectorMeasureType := ∀ (X : Type u) (V : Type v) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
  Type (max u v)
def localVectorMeasureTypeValue : localVectorMeasureType := @A056.LocalVectorMeasure

def coordinateType := ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
  LocalVectorMeasure X V → RCOpen X → (V →L[ℝ] ℝ) → SignedMeasure X
def coordinateTypeValue : coordinateType := @A056.LocalVectorMeasure.coordinate

def variationType := ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
  LocalVectorMeasure X V → Measure X
def variationTypeValue : variationType := @A056.LocalVectorMeasure.variation

def vectorVagueType := ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type*},
  Filter ι → (ι → LocalVectorMeasure X V) → LocalVectorMeasure X V → Prop
def vectorVagueTypeValue : vectorVagueType := @A056.LocalVectorMeasure.VaguelyConverges

def vagueType := ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] {ι : Type*},
  Filter ι → (ι → Measure X) → Measure X → Prop
def vagueTypeValue : vagueType := @A056.VaguelyConverges

def dualNormType := ∀ {A B : Type*},
  (A → ℝ) → (A → B → ℝ) → B → ℝ
def dualNormTypeValue : dualNormType := @A056.pairingDualNorm

def variation_apply : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (μ : LocalVectorMeasure X V) (s : Set X) (hs : MeasurableSet s),
    μ.variation s = ⨆ U : RCOpen X,
      ⨆ P : Finpartition (⟨s, hs⟩ : Subtype MeasurableSet), ∑ p ∈ P.parts, ‖μ.val U p.val‖ₑ

def variation_restrict : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (μ : LocalVectorMeasure X V) (U : RCOpen X),
    μ.variation.restrict U.val = (μ.val U).variation

def variation_radon : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (μ : LocalVectorMeasure X V), IsRadon μ.variation

def coordinate_restrict : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (μ : LocalVectorMeasure X V) (l : V →L[ℝ] ℝ) (U W : RCOpen X), U.val ⊆ W.val →
    (μ.coordinate W l).restrict U.val = μ.coordinate U l

end RadonDataSpec
end A056
