import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.LinearAlgebra.Determinant

open Set

namespace Specs.OrdinaryV89.ApCoordinateSteps

abbrev Coordinates (ι : Type*) := ι → ℝ

/-- The derivative in the direction of the indicated coordinate vector. -/
noncomputable def coordinatePartial [Fintype ι] [DecidableEq ι]
    (g : Coordinates ι → ℝ) (x : Coordinates ι) (i : ι) : ℝ :=
  fderiv ℝ g x (Pi.single i 1)

inductive Step (ι : Type*) where
  | permute (σ : Equiv.Perm ι)
  | replace (i : ι) (g : Coordinates ι → ℝ)

def Step.apply [DecidableEq ι] : Step ι → Coordinates ι → Coordinates ι
  | .permute σ => fun x i => x (σ i)
  | .replace i g => fun x => Function.update x i (g x)

def Step.replacements : Step ι → ℕ
  | .permute _ => 0
  | .replace _ _ => 1

noncomputable def Step.jacobian [Fintype ι] [DecidableEq ι] :
    Step ι → Coordinates ι → ℝ
  | .permute _ => fun _ => 1
  | .replace i g => fun x => |coordinatePartial g x i|

/-- Each stage has an open source and target with a mutually inverse pair of C¹ maps. -/
structure Stage (ι : Type*) [Fintype ι] [DecidableEq ι] where
  step : Step ι
  chart : OpenPartialHomeomorph (Coordinates ι) (Coordinates ι)
  realizes : (chart : Coordinates ι → Coordinates ι) = step.apply
  smooth : ContDiffOn ℝ 1 chart chart.source
  inverseSmooth : ContDiffOn ℝ 1 chart.symm chart.target
  nonzero : ∀ x ∈ chart.source, step.jacobian x ≠ 0

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def run : List (Stage ι) → Coordinates ι → Coordinates ι
  | [], x => x
  | s :: ss, x => run ss (s.chart x)

/-- At every intermediate point the next chart is used within its open source. -/
def traverses : List (Stage ι) → Coordinates ι → Prop
  | [], _ => True
  | s :: ss, x => x ∈ s.chart.source ∧ traverses ss (s.chart x)

noncomputable def jacobians : List (Stage ι) → Coordinates ι → ℝ
  | [], _ => 1
  | s :: ss, x => s.step.jacobian x * jacobians ss (s.chart x)

/-- The determinant of a coordinate replacement is the corresponding diagonal partial derivative. -/
def ReplacementDeterminant : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {g : Coordinates ι → ℝ} {x : Coordinates ι},
    DifferentiableAt ℝ g x →
    (fderiv ℝ (Step.replace i g).apply x).det = coordinatePartial g x i

/-- The signed determinants multiply at the points used in the chain rule. -/
def CompositionDeterminant : Prop :=
  ∀ {ι : Type*} [Fintype ι] {f g : Coordinates ι → Coordinates ι} {x : Coordinates ι},
    DifferentiableAt ℝ f x → DifferentiableAt ℝ g (f x) →
    (fderiv ℝ (g ∘ f) x).det = (fderiv ℝ g (f x)).det * (fderiv ℝ f x).det

/-- The absolute Jacobian of the composed local maps is the product along the trajectory. -/
def ProductDeterminant : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (ss : List (Stage ι)) (x : Coordinates ι),
    traverses ss x → DifferentiableAt ℝ (run ss) x ∧
      |(fderiv ℝ (run ss) x).det| = jacobians ss x

/-- A single list of stages works throughout one open neighborhood of the base point. -/
def HasLocalFactorization (U : Set (Coordinates ι)) (f : Coordinates ι → Coordinates ι)
    (p : Coordinates ι) : Prop :=
  ∃ (W : Set (Coordinates ι)) (ss : List (Stage ι)),
    IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
    (ss.map (fun s => s.step.replacements)).sum ≤ Fintype.card ι ∧
    ∀ x ∈ W, traverses ss x ∧ run ss x = f x ∧
      |(fderiv ℝ f x).det| = jacobians ss x

/-- A C¹ map with invertible derivative factors locally into coordinate steps. -/
def LocalFactorization : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set (Coordinates ι)} {f : Coordinates ι → Coordinates ι} {p : Coordinates ι}
    {A : Coordinates ι ≃L[ℝ] Coordinates ι},
    IsOpen U → p ∈ U → ContDiffOn ℝ 1 f U →
    HasFDerivAt f (A : Coordinates ι →L[ℝ] Coordinates ι) p → HasLocalFactorization U f p

/-- The factorization applies at any point of the source of a C¹ diffeomorphism. -/
def LocalDiffeomorphismFactorization : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : OpenPartialHomeomorph (Coordinates ι) (Coordinates ι)} {p : Coordinates ι},
    p ∈ e.source → ContDiffOn ℝ 1 e e.source → ContDiffOn ℝ 1 e.symm e.target →
    HasLocalFactorization e.source e p

end Specs.OrdinaryV89.ApCoordinateSteps
