import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.UltraData
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact

open Filter
open scoped Topology

namespace Geo05.UltralimitSpec

open UltraDataSpec

universe u

variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}

private theorem coordinateLimit (ω : Ultrafilter ℕ) (x y : AdmissibleSequence X o) :
    Tendsto (fun i => dist (x.val i) (y.val i)) ω.toFilter (𝓝 (ultraDist ω x y)) := by
  let f : ℕ → ℝ := fun i => dist (x.val i) (y.val i)
  obtain ⟨Bx, hx⟩ := x.property
  obtain ⟨By, hy⟩ := y.property
  have hmem : Set.Icc 0 (Bx + By) ∈ ω.map f :=
    Ultrafilter.mem_map.2 <| Eventually.of_forall fun i =>
      ⟨dist_nonneg, (dist_triangle_right _ _ _).trans (add_le_add (hx i) (hy i))⟩
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds' (ω.map f) hmem
  exact tendsto_nhds_limUnder ⟨a, ha⟩

/-- The pseudometric used in the expected values. Its proof fields allow the
quotient and its metric to be defined independently of implementation modules. -/
@[instance_reducible]
private noncomputable def sequenceMetric (ω : Ultrafilter ℕ) :
    PseudoMetricSpace (AdmissibleSequence X o) where
  dist := ultraDist ω
  dist_self x := by
    have h := coordinateLimit ω x x
    simp only [dist_self] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  dist_comm x y := by
    apply tendsto_nhds_unique (coordinateLimit ω x y)
    have hf : (fun i => dist (x.val i) (y.val i)) = (fun i => dist (y.val i) (x.val i)) :=
      funext fun i => dist_comm _ _
    rw [hf]
    exact coordinateLimit ω y x
  dist_triangle x y z :=
    le_of_tendsto_of_tendsto' (coordinateLimit ω x z)
      ((coordinateLimit ω x y).add (coordinateLimit ω y z))
      (fun i => dist_triangle (x.val i) (y.val i) (z.val i))

def UltralimitType :=
  (ω : Ultrafilter ℕ) → (X : ℕ → Type u) → [∀ i, MetricSpace (X i)] → (∀ i, X i) → Type u

/-- The separation quotient of the uniformly bounded sequences, with the
pseudodistance given by the ultralimit of coordinate distances. -/
noncomputable def ultralimitValue : UltralimitType.{u} :=
  fun ω X _ o =>
    letI := sequenceMetric (X := X) (o := o) ω
    SeparationQuotient (AdmissibleSequence X o)

def UltralimitMetricType :=
  (ω : Ultrafilter ℕ) → (X : ℕ → Type u) → [∀ i, MetricSpace (X i)] →
    (o : ∀ i, X i) → MetricSpace (ultralimitValue ω X o)

noncomputable def ultralimitMetricValue : UltralimitMetricType.{u} :=
  fun ω X _ o =>
    @SeparationQuotient.instMetricSpace (AdmissibleSequence X o) (sequenceMetric ω)

def UltralimitMkType :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} (ω : Ultrafilter ℕ),
    AdmissibleSequence X o → ultralimitValue ω X o

noncomputable def ultralimitMkValue : UltralimitMkType.{u} :=
  fun {X} _ {o} ω =>
    letI := sequenceMetric (X := X) (o := o) ω
    SeparationQuotient.mk

def UltralimitOriginType :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] (ω : Ultrafilter ℕ) (o : ∀ i, X i),
    ultralimitValue ω X o

noncomputable def ultralimitOriginValue : UltralimitOriginType.{u} :=
  fun ω o => ultralimitMkValue ω (admissibleOrigin o)

def ultralimitMkSurjective : Prop :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] (o : ∀ i, X i) (ω : Ultrafilter ℕ),
    Function.Surjective (ultralimitMkValue (X := X) (o := o) ω)

def ultralimitMkEqIff : Prop :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    (ω : Ultrafilter ℕ) (x y : AdmissibleSequence X o),
    ultralimitMkValue ω x = ultralimitMkValue ω y ↔ ultraDist ω x y = 0

def ultralimitMkEqIffTendsto : Prop :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    (ω : Ultrafilter ℕ) (x y : AdmissibleSequence X o),
    ultralimitMkValue ω x = ultralimitMkValue ω y ↔
      Tendsto (fun i => dist (x.val i) (y.val i)) ω.toFilter (𝓝 0)

def ultralimitDistMk : Prop :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    (ω : Ultrafilter ℕ) (x y : AdmissibleSequence X o),
    letI := ultralimitMetricValue ω X o
    dist (ultralimitMkValue ω x) (ultralimitMkValue ω y) = ultraDist ω x y

def ultralimitDistIndependent : Prop :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    (ω : Ultrafilter ℕ) (x x' y y' : AdmissibleSequence X o),
    ultraDist ω x x' = 0 → ultraDist ω y y' = 0 → ultraDist ω x y = ultraDist ω x' y'

end Geo05.UltralimitSpec
