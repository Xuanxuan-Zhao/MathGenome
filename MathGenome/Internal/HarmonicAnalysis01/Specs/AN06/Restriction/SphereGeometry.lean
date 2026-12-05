import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Euclidean
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace ContDiff

namespace Specs.AN06.Restriction

noncomputable section

open Specs.AN06.Fourier (Euclidean coordinateBasis)

def unitSphereType : Type 1 := ℕ → Type
abbrev UnitSphere : unitSphereType := fun n => sphere (0 : Euclidean n) 1

def surfaceMeasureType : Type := (n : ℕ) → Measure (UnitSphere n)
def surfaceMeasure : surfaceMeasureType := fun n => (volume : Measure (Euclidean n)).toSphere

def splitCoordinatesType : Type :=
  (d : ℕ) → Euclidean (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Euclidean d × ℝ)

/-- Separate the last standard coordinate from the first `d` coordinates. -/
def splitCoordinates : splitCoordinatesType := fun d =>
  (coordinateBasis (d + 1)).equiv
    ((coordinateBasis d).prod (OrthonormalBasis.singleton (Fin 1) ℝ)) finSumFinEquiv.symm

def sphereHeightType : Type := ∀ {d : ℕ}, Euclidean d → ℝ
def sphereHeight : sphereHeightType := fun x => Real.sqrt (1 - ‖x‖ ^ 2)

def sphereDensityType : Type := ∀ {d : ℕ}, Euclidean d → ℝ
def sphereDensity : sphereDensityType := fun x => (sphereHeight x)⁻¹

def northCapType : Type := ∀ {d : ℕ}, ℝ → Set (UnitSphere (d + 1))
def northCap : northCapType := fun {d} r =>
  {p | ‖(splitCoordinates d p.val).fst‖ < r ∧ 0 < (splitCoordinates d p.val).snd}

def closedNorthCapType : Type := ∀ {d : ℕ}, ℝ → Set (UnitSphere (d + 1))
def closedNorthCap : closedNorthCapType := fun {d} r =>
  {p | ‖(splitCoordinates d p.val).fst‖ ≤ r ∧ 0 < (splitCoordinates d p.val).snd}

private theorem graphPoint_mem {d : ℕ} (x : Euclidean d) (hx : ‖x‖ < 1) :
    (splitCoordinates d).symm (WithLp.toLp 2 (x, sphereHeight x)) ∈
      sphere (0 : Euclidean (d + 1)) 1 := by
  rw [mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map]
  have h : (sphereHeight x) ^ 2 = 1 - ‖x‖ ^ 2 :=
    Real.sq_sqrt (by nlinarith [norm_nonneg x])
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖x‖ ^ 2 + ‖sphereHeight x‖ ^ 2 = 1 ^ 2
  rw [Real.norm_eq_abs, sq_abs, h]
  ring

def sphereGraphType : Type := ∀ {d : ℕ}, Euclidean d → UnitSphere (d + 1)

/-- The north graph on the open unit ball. The value outside the chart is the north pole. -/
def sphereGraph : sphereGraphType := fun {d} x =>
  if hx : ‖x‖ < 1 then
    ⟨(splitCoordinates d).symm (WithLp.toLp 2 (x, sphereHeight x)), graphPoint_mem x hx⟩
  else
    ⟨(splitCoordinates d).symm (WithLp.toLp 2 ((0 : Euclidean d), sphereHeight 0)),
      graphPoint_mem 0 (by simp)⟩

def radialGraphType : Type := ∀ {d : ℕ}, Euclidean d × ℝ → Euclidean d × ℝ
def radialGraph : radialGraphType := fun p => p.2 • (p.1, sphereHeight p.1)

def sphereIsometryType : Type :=
  ∀ {n : ℕ}, (Euclidean n ≃ₗᵢ[ℝ] Euclidean n) → UnitSphere n → UnitSphere n
def sphereIsometry : sphereIsometryType := fun e p =>
  ⟨e p.val, by
    have hp := p.property
    simpa only [mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map] using hp⟩

def splitCoordinatesApplyType : Prop := ∀ {d : ℕ} (x : Euclidean (d + 1)),
  (∀ j : Fin d, (splitCoordinates d x).fst j = x j.castSucc) ∧
  (splitCoordinates d x).snd = x (Fin.last d)

def splitCoordinatesMeasurePreservingType : Prop := ∀ d : ℕ,
  MeasurePreserving (fun x => WithLp.ofLp (splitCoordinates d x))

def surfaceMassType : Prop := ∀ {n : ℕ}, 2 ≤ n →
  0 < surfaceMeasure n univ ∧ surfaceMeasure n univ < ⊤

def sphereIsometryVolumeType : Prop := ∀ {n : ℕ}
    (e : Euclidean n ≃ₗᵢ[ℝ] Euclidean n), MeasurePreserving e

def sphereIsometrySurfaceType : Prop := ∀ {n : ℕ}
    (e : Euclidean n ≃ₗᵢ[ℝ] Euclidean n),
    MeasurePreserving (sphereIsometry e) (surfaceMeasure n) (surfaceMeasure n)

def finiteCapCoverType : Prop := ∀ {d : ℕ} {r : ℝ}, 0 < r → r < 1 →
  ∃ s : Finset (Euclidean (d + 1) ≃ₗᵢ[ℝ] Euclidean (d + 1)),
    (⋃ e ∈ s, sphereIsometry e '' northCap (d := d) r) = univ

def sphereGraphChartType : Prop := ∀ {d : ℕ} {r : ℝ}, r ≤ 1 →
  InjOn (sphereGraph (d := d)) (ball 0 r) ∧
    sphereGraph '' (ball (0 : Euclidean d) r) = northCap r

def sphereGraphMeasureType : Prop := ∀ {d : ℕ} {r : ℝ}, r ≤ 1 →
  (surfaceMeasure (d + 1)).restrict (northCap r) =
    Measure.map sphereGraph
      (((volume : Measure (Euclidean d)).restrict (ball 0 r)).withDensity
        (fun x => ENNReal.ofReal (sphereDensity x)))

def sphereDensitySmoothType : Prop := ∀ d : ℕ,
  ContDiffOn ℝ ∞ (sphereDensity (d := d)) (ball 0 1)

def sphereDensityBoundsType : Prop := ∀ {d : ℕ} {r : ℝ}, r < 1 →
  ∀ x ∈ closedBall (0 : Euclidean d) r,
    1 ≤ sphereDensity x ∧ sphereDensity x ≤ (Real.sqrt (1 - r ^ 2))⁻¹

def sphereHeightSmoothType : Prop := ∀ d : ℕ,
  ContDiffOn ℝ ∞ (sphereHeight (d := d)) (ball 0 1)

def sphereHeightHessianType : Prop := ∀ {d : ℕ} {x : Euclidean d}, ‖x‖ < 1 →
  ∀ u v : Euclidean d,
    -iteratedFDeriv ℝ 2 sphereHeight x ![u, v] =
      ⟪u, v⟫_ℝ / sphereHeight x + ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ / sphereHeight x ^ 3

def sphereHeightCurvatureType : Prop := ∀ {d : ℕ} {x : Euclidean d}, ‖x‖ < 1 →
  ∀ u : Euclidean d, ‖u‖ ^ 2 ≤ -iteratedFDeriv ℝ 2 sphereHeight x ![u, u]

def radialGraphJacobianType : Prop := ∀ {d : ℕ} (p : Euclidean d × ℝ),
  ‖p.1‖ < 1 → 0 < p.2 → DifferentiableAt ℝ radialGraph p ∧
    |(fderiv ℝ radialGraph p).det| = p.2 ^ d / sphereHeight p.1

def closedCapMassType : Prop := ∀ d : ℕ, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
    c * δ ^ d ≤ (surfaceMeasure (d + 1)).real (closedNorthCap δ) ∧
    (surfaceMeasure (d + 1)).real (closedNorthCap δ) ≤ C * δ ^ d

end
end Specs.AN06.Restriction
