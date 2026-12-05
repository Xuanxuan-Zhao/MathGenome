import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothAtlases
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Count

/-! Ambient coordinate nullity for ordinary manifold charts (GEO-06 C06.06). -/

namespace Specs.Geo06.ManifoldChartNullSets

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData
open _root_.SmoothManifolds.AtlasData
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothAtlases
  (IsMixedAtlas MixedSmoothManifoldValue MixedContDiffCompatible ModelTransitionContDiff)
open Set MeasureTheory

universe u

/-- The ambient Lebesgue outer measure of the coordinate image is zero. -/
def NullInChartValue {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    (c : ModelChart n k M) (s : Set M) : Prop :=
  volume ((fun p => (c p).val) '' (s ∩ c.source)) = 0

def NullInChartType := type_of% @NullInChartValue

/-- The same chart test applies at smooth and finite regularity. -/
def NullInChartsValue {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    (A : Set (ModelChart n k M)) (s : Set M) : Prop :=
  ∀ c ∈ A, NullInChartValue c s

def NullInChartsType := type_of% @NullInChartsValue

/-- Nullity in the designated maximal smooth atlas. -/
def IsNullValue {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    (T : SmoothManifold n k M) (s : Set M) : Prop :=
  NullInChartsValue T.smoothStructure.val s

def IsNullType := type_of% @IsNullValue

/-- Chart nullity when the ordinary model kind is chosen separately by each chart. -/
def NullInMixedChartsValue {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (MixedModelChartValue n M)) (s : Set M) : Prop :=
  ∀ c ∈ A, NullInChartValue c.2 s

def NullInMixedChartsType := type_of% @NullInMixedChartsValue

def IsMixedNullValue {n : ℕ} {M : Type u} [TopologicalSpace M]
    (T : MixedSmoothManifoldValue n M) (s : Set M) : Prop :=
  NullInMixedChartsValue T.smoothStructure.val s

def IsMixedNullType := type_of% @IsMixedNullValue

/-- Nullity transports across the overlap of two compatible charts. -/
def nullInChart_on_overlapType : Prop :=
  ∀ {n : ℕ} {k l : ModelKind} {M : Type u} [TopologicalSpace M]
    [SecondCountableTopology M] {r : ℕ∞}, 1 ≤ r →
    {c : ModelChart n k M} → {d : ModelChart n l M} →
    ModelTransitionContDiff r (c.symm.trans d) →
    ∀ {s : Set M}, NullInChartValue c s → NullInChartValue d (s ∩ c.source)

/-- A chart compatible with a covering family has null image, even if it uses
a different ordinary model kind. The compatibility order may be finite. -/
def compatible_chart_nullType : Prop :=
  ∀ {n : ℕ} {k l : ModelKind} {M : Type u} [TopologicalSpace M]
    [SecondCountableTopology M] {r : ℕ∞}, 1 ≤ r →
    {A : Set (ModelChart n k M)} → IsAtlas A →
    {s : Set M} → NullInChartsValue A s →
    (d : ModelChart n l M) →
    (∀ c ∈ A, ModelTransitionContDiff r (c.symm.trans d)) →
    NullInChartValue d s

/-- Any two mutually compatible covering families of a fixed model give the
same null sets at class C^r, including r = ∞. -/
def nullInCharts_iff_of_compatibleType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    [SecondCountableTopology M] {r : ℕ∞}, 1 ≤ r →
    {A B : Set (ModelChart n k M)} → IsAtlas A → IsAtlas B →
    (∀ c ∈ A, ∀ d ∈ B, ContDiffCompatible r c d) →
    ∀ s : Set M, NullInChartsValue A s ↔ NullInChartsValue B s

def nullInCharts_iffType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    (T : SmoothManifold n k M) {A : Set (ModelChart n k M)}, IsAtlas A →
    (∀ c ∈ A, ∀ d ∈ T.smoothStructure.val, ContDiffCompatible (⊤ : ℕ∞) c d) →
    ∀ s : Set M, NullInChartsValue A s ↔ IsNullValue T s

def compatible_mixed_chart_nullType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [SecondCountableTopology M]
    {r : ℕ∞}, 1 ≤ r →
    {A : Set (MixedModelChartValue n M)} → IsMixedAtlas A →
    {s : Set M} → NullInMixedChartsValue A s →
    (d : MixedModelChartValue n M) →
    (∀ c ∈ A, MixedContDiffCompatible r c d) →
    NullInChartValue d.2 s

def nullInMixedCharts_iff_of_compatibleType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [SecondCountableTopology M]
    {r : ℕ∞}, 1 ≤ r →
    {A B : Set (MixedModelChartValue n M)} → IsMixedAtlas A → IsMixedAtlas B →
    (∀ c ∈ A, ∀ d ∈ B, MixedContDiffCompatible r c d) →
    ∀ s : Set M, NullInMixedChartsValue A s ↔ NullInMixedChartsValue B s

def nullInMixedCharts_iffType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (T : MixedSmoothManifoldValue n M) {A : Set (MixedModelChartValue n M)},
    IsMixedAtlas A →
    (∀ c ∈ A, ∀ d ∈ T.smoothStructure.val, MixedContDiffCompatible (⊤ : ℕ∞) c d) →
    ∀ s : Set M, NullInMixedChartsValue A s ↔ IsMixedNullValue T s

/-- The empty product of coordinate Lebesgue measures is counting measure. -/
def coordinate_volume_zero_eq_countType : Prop :=
  (volume : Measure (Euclidean 0)) = Measure.count

def nullInCharts_zero_iffType : Prop :=
  ∀ {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {A : Set (ModelChart 0 k M)}, IsAtlas A →
    ∀ s : Set M, NullInChartsValue A s ↔ s = ∅

def nullInMixedCharts_zero_iffType : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {A : Set (MixedModelChartValue 0 M)},
    IsMixedAtlas A → ∀ s : Set M, NullInMixedChartsValue A s ↔ s = ∅

/-- Relative open neighborhoods in the ordinary models have positive ambient
measure, including neighborhoods centered at a boundary point. -/
def model_open_volume_posType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {s : Set (ModelSpace n k)}, IsOpen s →
    s.Nonempty → 0 < volume (Subtype.val '' s : Set (Euclidean n))

end Specs.Geo06.ManifoldChartNullSets
