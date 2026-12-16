import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Convex.Basic

namespace ShiftLimits.Classical.Projection.Specs

open Filter InnerProductSpace
open scoped Topology

/-- The orthogonal projection onto a closed subspace uniquely attains the distance. -/
def NearestPoint : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E]
    (V : ClosedSubmodule 𝕜 E) (x : E),
    V.toSubmodule.starProjection x ∈ V ∧
      ‖x - V.toSubmodule.starProjection x‖ = Metric.infDist x (V : Set E) ∧
      ∀ v ∈ V, ‖x - v‖ = Metric.infDist x (V : Set E) →
        v = V.toSubmodule.starProjection x

def MinimizingSequence : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E]
    (V : ClosedSubmodule 𝕜 E) (x : E) (v : ℕ → E),
    (∀ n, v n ∈ V) →
    Tendsto (fun n => ‖x - v n‖) atTop (𝓝 (Metric.infDist x (V : Set E))) →
    Tendsto v atTop (𝓝 (V.toSubmodule.starProjection x)) ∧
      Tendsto (fun nm : ℕ × ℕ => ‖v nm.1 - v nm.2‖ ^ 2) (atTop ×ˢ atTop) (𝓝 0)

/-- Mathlib's inner product is linear in the second entry. -/
def ResidualOrthogonality : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E]
    (V : ClosedSubmodule 𝕜 E) (x : E) (v : E), v ∈ V →
    inner 𝕜 v (x - V.toSubmodule.starProjection x) = 0

def Linearity : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E]
    (V : ClosedSubmodule 𝕜 E) (a b : 𝕜) (x y : E),
    V.toSubmodule.starProjection (a • x + b • y) =
      a • V.toSubmodule.starProjection x + b • V.toSubmodule.starProjection y

def Pythagoras : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E]
    (V : ClosedSubmodule 𝕜 E) (x : E),
    ‖x‖ ^ 2 = ‖V.toSubmodule.starProjection x‖ ^ 2 + ‖x - V.toSubmodule.starProjection x‖ ^ 2

def Contractivity : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E]
    (V : ClosedSubmodule 𝕜 E) (x : E), ‖V.toSubmodule.starProjection x‖ ≤ ‖x‖

def FiniteProjectionFormula : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E]
    {ι : Type*} [Fintype ι] (e : ι → E),
    (∀ i, e i ≠ 0) → (Pairwise fun i j => inner 𝕜 (e i) (e j) = 0) → ∀ x : E,
    let V := Submodule.span 𝕜 (Set.range e)
    letI : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range e)
    letI : CompleteSpace V := FiniteDimensional.complete 𝕜 V
    V.starProjection x = ∑ i, (inner 𝕜 (e i) x / (‖e i‖ : 𝕜) ^ 2) • e i

def Bessel : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E]
    {ι : Type*} [Fintype ι] (e : ι → E),
    (∀ i, e i ≠ 0) → (Pairwise fun i j => inner 𝕜 (e i) (e j) = 0) → ∀ x : E,
    (∑ i, ‖inner 𝕜 (e i) x‖ ^ 2 / ‖e i‖ ^ 2) ≤ ‖x‖ ^ 2

def NestedDifference : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E]
    (V W : ClosedSubmodule 𝕜 E), V ≤ W → ∀ x : E,
    let d := W.toSubmodule.starProjection x - V.toSubmodule.starProjection x
    d ∈ W ∧ d ∈ V.toSubmodule.orthogonal ∧
      ‖d‖ ^ 2 = ‖W.toSubmodule.starProjection x‖ ^ 2 - ‖V.toSubmodule.starProjection x‖ ^ 2

def IncreasingProjectionLimit : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E]
    (V : ℕ → ClosedSubmodule 𝕜 E), Monotone V →
    (((⨆ n, V n : ClosedSubmodule 𝕜 E) : Set E) = closure (⋃ n, (V n : Set E))) ∧
      ∀ x : E, Tendsto (fun n => (V n).toSubmodule.starProjection x) atTop
        (𝓝 ((⨆ n, V n : ClosedSubmodule 𝕜 E).toSubmodule.starProjection x))

def DecreasingProjectionLimit : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E]
    (V : ℕ → ClosedSubmodule 𝕜 E), Antitone V →
    (((⨅ n, V n : ClosedSubmodule 𝕜 E) : Set E) = ⋂ n, (V n : Set E)) ∧
      ∀ x : E, Tendsto (fun n => (V n).toSubmodule.starProjection x) atTop
        (𝓝 ((⨅ n, V n : ClosedSubmodule 𝕜 E).toSubmodule.starProjection x))

/-- Normalize the Gram–Schmidt residuals at the indices where they are nonzero. -/
def DenseGramSchmidt : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E]
    (f : ℕ → E), DenseRange f →
    let e : {n : ℕ // gramSchmidt 𝕜 f n ≠ 0} → E := fun n => gramSchmidtNormed 𝕜 f n
    Orthonormal 𝕜 e ∧ (Submodule.span 𝕜 (Set.range e)).topologicalClosure = ⊤

def SeparableBasis : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E],
    ∃ f : ℕ → E, DenseRange f ∧
      ∃ b : HilbertBasis {n : ℕ // gramSchmidt 𝕜 f n ≠ 0} 𝕜 E,
        ∀ n, b n = gramSchmidtNormed 𝕜 f n

def Parseval : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E]
    {ι : Type*} (e : ι → E), Orthonormal 𝕜 e →
    (Submodule.span 𝕜 (Set.range e)).topologicalClosure = ⊤ →
    ∀ x : E, HasSum (fun i => ‖inner 𝕜 (e i) x‖ ^ 2) (‖x‖ ^ 2)

/-- The paper's formula using the projection residual for a functional attaining one. -/
def KernelProjectionRepresentation : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E]
    (ℓ : E →L[𝕜] 𝕜), ℓ ≠ 0 →
    (∃ x : E, ℓ x = 1) ∧
    ∀ x : E, ℓ x = 1 →
      let w := x - ℓ.ker.starProjection x
      w ≠ 0 ∧ ∀ y : E, ℓ y = inner 𝕜 w y / (‖w‖ : 𝕜) ^ 2

def RieszRepresentation : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E]
    (ℓ : E →L[𝕜] 𝕜), ∃! v : E, (∀ y : E, ℓ y = inner 𝕜 v y) ∧ (ℓ = 0 → v = 0)

def Adjoint : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (A : E →L[𝕜] F), ∃! B : F →L[𝕜] E,
      ∀ (h : F) (x : E), inner 𝕜 h (A x) = inner 𝕜 (B h) x

/-- A nearest-point map with the real-part characterization and quantitative bounds. -/
def IsNearestPointMap (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (K : Set E) (p : E → E) : Prop :=
  (∀ x u, (u ∈ K ∧ ∀ w ∈ K, ‖x - u‖ ≤ ‖x - w‖) ↔ u = p x) ∧
  (∀ x u, u = p x ↔ u ∈ K ∧
    ∀ w ∈ K, RCLike.re (inner 𝕜 (x - u) (w - u)) ≤ 0) ∧
  (∀ x y, ‖p x - p y‖ ^ 2 ≤ RCLike.re (inner 𝕜 (x - y) (p x - p y)) ∧
    RCLike.re (inner 𝕜 (x - y) (p x - p y)) ≤ ‖x - y‖ * ‖p x - p y‖) ∧
  LipschitzWith 1 p

def ClosedConvexProjection : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E],
    letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal 𝕜 E
    ∀ K : Set E, K.Nonempty → IsClosed K → Convex ℝ K →
      ∃ p : E → E, IsNearestPointMap 𝕜 K p

def SimplexProjection : Prop :=
  ∀ (ι : Type*) [Fintype ι] [Nonempty ι],
    ∃ p : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
      IsNearestPointMap ℝ {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} p

def UnitDiscProjection : Prop :=
  IsNearestPointMap ℂ (Metric.closedBall (0 : ℂ) 1)
    (fun z => z / (max 1 ‖z‖ : ℝ))

end ShiftLimits.Classical.Projection.Specs
