import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD03_01

noncomputable section
open scoped Manifold ContDiff ENNReal
open MeasureTheory Set
namespace IndexGeometry.GEO12.Neck
open HarmonicDisk

def pt (t θ : ℝ) : Plane := !₂[t, θ]
def slab (I : Set ℝ) : Set Plane := {x | x 0 ∈ I}
def period : ℝ := 2 * Real.pi

variable {N : Manifold} (h : RiemannianMetric N) (u : Plane → N)

def square (i : Fin 2) (x : Plane) :=
  h.g (u x) (partialMap u i x) (partialMap u i x)

/-- Angular derivative along the slice, including at an end. -/
def theta (t : ℝ) : ℝ :=
  ∫ θ in Icc (0 : ℝ) period,
    let f := fun s => u (pt t s)
    let v := mfderiv 𝓘(ℝ, ℝ) N.model f θ (1 : ℝ)
    h.g (f θ) v v

def energy (I : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ t in I, ∫⁻ θ in Icc 0 period, ENNReal.ofReal (density h u (pt t θ))

/-- End data are taken on the closed cylinder. Only interior derivatives
are needed for the equation, flux and uniform differential bound. -/
structure Harmonic (I : Set ℝ) (η : ℝ) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ u (slab I)
  periodic : ∀ t ∈ I, Function.Periodic (fun θ => u (pt t θ)) period
  equation : ∀ x ∈ slab (interior I), HarmonicDisk.tension h u x = 0
  flux : ∀ t ∈ interior I,
    (∫ θ in Icc (0 : ℝ) period, square h u 0 (pt t θ) - square h u 1 (pt t θ)) = 0
  small : ∀ x ∈ slab (interior I), Real.sqrt (2 * density h u x) ≤ η

def diamBound (I : Set ℝ) (B : ℝ) : Prop :=
  ∀ x ∈ slab I, ∀ y ∈ slab I, Geometry.distance h (u x) (u y) ≤ ENNReal.ofReal B

/-- We seek diameter control unconditionally under the differential bound,
since η can be chosen small enough for all interior unit disks. -/
def estimates : Prop :=
  ∀ (M : Manifold) [CompactSpace M] (g : RiemannianMetric M),
  ∃ η c C : ℝ, 0 < η ∧ 0 < c ∧ 0 < C ∧
  (∀ (v : Plane → M) (a b : ℝ), a < b → Harmonic g v (Icc a b) η →
    (∀ t ∈ Icc a b, theta g v t ≤ C *
      (theta g v a * Real.exp (-c * (t-a)) + theta g v b * Real.exp (-c * (b-t)))) ∧
    energy g v (Icc a b) ≤ ENNReal.ofReal (C * (theta g v a + theta g v b)) ∧
    diamBound g v (Icc (a+2) (b-2)) (C * (Real.sqrt (theta g v a) + Real.sqrt (theta g v b)))) ∧
  ∀ (v : Plane → M) (a : ℝ), Harmonic g v (Ici a) η → energy g v (Ici a) < ⊤ →
    (∀ t ∈ Ici a, theta g v t ≤ C * (theta g v a * Real.exp (-c * (t-a)))) ∧
    energy g v (Ici a) ≤ ENNReal.ofReal (C * theta g v a) ∧
    diamBound g v (Ici (a+2)) (C * Real.sqrt (theta g v a))

end IndexGeometry.GEO12.Neck
