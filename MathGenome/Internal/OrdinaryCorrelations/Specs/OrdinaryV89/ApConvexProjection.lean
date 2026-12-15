import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Specs.OrdinaryV89.ApConvexProjection

/-- A point of the set that minimizes the distance to the given input. -/
def IsNearest {E : Type*} [NormedAddCommGroup E] (K : Set E) (x u : E) : Prop :=
  u ∈ K ∧ ∀ w ∈ K, ‖x - u‖ ≤ ‖x - w‖

/-- The nearest-point, variational and quantitative properties of the projection. -/
def IsConvexProjection (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (K : Set E) (p : E → E) : Prop :=
  (∀ x u, IsNearest K x u ↔ u = p x) ∧
  (∀ x u, u = p x ↔ u ∈ K ∧
    ∀ w ∈ K, RCLike.re (inner 𝕜 (x - u) (w - u)) ≤ 0) ∧
  (∀ x y, ‖p x - p y‖ ^ 2 ≤ RCLike.re (inner 𝕜 (x - y) (p x - p y)) ∧
    RCLike.re (inner 𝕜 (x - y) (p x - p y)) ≤ ‖x - y‖ * ‖p x - p y‖) ∧
  LipschitzWith 1 p

def hilbertProjectionStatement : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E],
    letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal 𝕜 E
    ∀ K : Set E, K.Nonempty → IsClosed K → Convex ℝ K →
      ∃ p : E → E, IsConvexProjection 𝕜 K p

/-- The probability simplex with the Euclidean norm on its ambient space. -/
def probabilitySimplex (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

def simplexProjectionStatement : Prop :=
  ∀ (ι : Type*) [Fintype ι] [Nonempty ι],
    ∃ p : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
      IsConvexProjection ℝ (probabilitySimplex ι) p

def unitDiscProjectionStatement : Prop :=
  IsConvexProjection ℂ (Metric.closedBall (0 : ℂ) 1)
    (fun z => z / (max 1 ‖z‖ : ℝ))

end Specs.OrdinaryV89.ApConvexProjection
