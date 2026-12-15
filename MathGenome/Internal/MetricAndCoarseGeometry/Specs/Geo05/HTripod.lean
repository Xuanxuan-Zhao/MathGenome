import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlim
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The metric comparison tripod and its fibers in D01.01. -/

open Set unitInterval

namespace Geo05.HTripodSpec

universe u

noncomputable section

variable {X : Type u} [MetricSpace X]

def tripodLegLengthType := ∀ {X : Type u} [MetricSpace X],
  SegmentSpec.GeodesicTriangle X → Fin 3 → ℝ

/-- The length of the leg at label `i`, with the other labels taken cyclically. -/
def tripodLegLength (T : SegmentSpec.GeodesicTriangle X) (i : Fin 3) : ℝ :=
  Metric.gromovProduct (T.v i) (T.v (i + 1)) (T.v (i + 2))

def MetricTripodType := ∀ {X : Type u} [MetricSpace X],
  SegmentSpec.GeodesicTriangle X → Type

/-- The three closed coordinate legs in the ℓ¹ metric. The origins are the same point. -/
abbrev MetricTripod (T : SegmentSpec.GeodesicTriangle X) :=
  {p : PiLp 1 (fun _ : Fin 3 => ℝ) //
    ∃ (i : Fin 3) (r : ℝ), r ∈ Icc 0 (tripodLegLength T i) ∧ p = PiLp.single 1 i r}

def tripodLegPointType := ∀ {X : Type u} [MetricSpace X]
  (T : SegmentSpec.GeodesicTriangle X) (i : Fin 3),
  Icc 0 (tripodLegLength T i) → MetricTripod T

/-- The point at radius `r` on the leg at label `i`. -/
def tripodLegPoint (T : SegmentSpec.GeodesicTriangle X) (i : Fin 3)
    (r : Icc 0 (tripodLegLength T i)) : MetricTripod T :=
  ⟨PiLp.single 1 i r.val, ⟨i, r.val, r.property, rfl⟩⟩

def TriangleSideParameterType := ∀ {X : Type u} [MetricSpace X],
  SegmentSpec.GeodesicTriangle X → Type

/-- The disjoint union of the arclength intervals, one for each labelled side. -/
abbrev TriangleSideParameter (T : SegmentSpec.GeodesicTriangle X) :=
  Σ i : Fin 3, SegmentSpec.ArcInterval (T.v i) (T.v (i + 1))

def triangleSidePointType := ∀ {X : Type u} [MetricSpace X]
  (T : SegmentSpec.GeodesicTriangle X), TriangleSideParameter T → X

/-- Evaluate the chosen side at arclength `r`, using parameter zero for a collapsed side. -/
def triangleSidePoint (T : SegmentSpec.GeodesicTriangle X) (p : TriangleSideParameter T) : X :=
  let ⟨i, r⟩ := p
  (T.side i).val ⟨r.val / dist (T.v i) (T.v (i + 1)),
    div_nonneg r.property.1 dist_nonneg, by
      by_cases h : dist (T.v i) (T.v (i + 1)) = 0
      · simp [h]
      · exact (div_le_one (lt_of_le_of_ne dist_nonneg (Ne.symm h))).2 r.property.2⟩

/-- Rescaling a normalized parameter to arclength preserves evaluation. -/
def triangleSidePoint_arcParameter : Prop :=
  ∀ {X : Type u} [MetricSpace X] (T : SegmentSpec.GeodesicTriangle X) (i : Fin 3) (s : I),
    triangleSidePoint T ⟨i, SegmentSpec.arcParameter (T.v i) (T.v (i + 1)) s⟩ =
      (T.side i).val s

def tripodComparisonType := ∀ {X : Type u} [MetricSpace X]
  (T : SegmentSpec.GeodesicTriangle X), TriangleSideParameter T → MetricTripod T

private theorem legLengths_add (T : SegmentSpec.GeodesicTriangle X) (i : Fin 3) :
    tripodLegLength T i + tripodLegLength T (i + 1) = dist (T.v i) (T.v (i + 1)) := by
  have h₁ : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
  have h₂ : i + 1 + 2 = i := by fin_cases i <;> decide
  unfold tripodLegLength
  rw [h₁, h₂, Metric.gromovProduct_comm (T.v (i + 1)),
    Metric.gromovProduct_add_gromovProduct₁₂]

/-- Travel from the initial tip to the origin and then out to the terminal tip. -/
def tripodComparison (T : SegmentSpec.GeodesicTriangle X)
    (p : TriangleSideParameter T) : MetricTripod T :=
  let ⟨i, r⟩ := p
  if h : r.val ≤ tripodLegLength T i then
    tripodLegPoint T i ⟨tripodLegLength T i - r.val,
      sub_nonneg.mpr h, sub_le_self _ r.property.1⟩
  else
    tripodLegPoint T (i + 1) ⟨r.val - tripodLegLength T i,
      sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)), by
        have hr := r.property.2
        rw [← legLengths_add T i] at hr
        exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using hr)⟩

def TripodFiberBoundType := ∀ {X : Type u} [MetricSpace X],
  SegmentSpec.GeodesicTriangle X → ℝ → Prop

/-- A diameter bound for every fiber, measured between the evaluated points in `X`. -/
def TripodFiberBound (T : SegmentSpec.GeodesicTriangle X) (τ : ℝ) : Prop :=
  0 ≤ τ ∧ ∀ p q : TriangleSideParameter T, tripodComparison T p = tripodComparison T q →
    dist (triangleSidePoint T p) (triangleSidePoint T q) ≤ τ

def UniformTripodFiberBoundType := ∀ (X : Type u) [MetricSpace X], ℝ → Prop

/-- A single nonnegative diameter bound works for every triangle with its chosen sides. -/
def UniformTripodFiberBound (X : Type u) [MetricSpace X] (τ : ℝ) : Prop :=
  0 ≤ τ ∧ ∀ T : SegmentSpec.GeodesicTriangle X, TripodFiberBound T τ

end

end Geo05.HTripodSpec
