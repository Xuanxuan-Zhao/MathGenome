import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MetricVariation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Bernstein

noncomputable section
open Set Filter Topology
namespace IndexGeometry.GEO12.RicciBounds
open Geometry RicciFlow
variable {M : Manifold}

abbrev Slots (x : M) (k : ℕ) := Fin k → Tangent M x

/-- New derivative indices are prepended. -/
def jet (g : RiemannianMetric M) : (m : ℕ) → (x : M) → Slots x (4+m) → ℝ
  | 0, x, v => rm g x (v 0) (v 1) (v 2) (v 3)
  | m+1, x, v =>
    let w : Slots x (4+m) := fun i => v i.succ
    d (fun y => jet g m y (fun i => extend x (w i) y)) x (v 0) -
      ∑ i, jet g m x (Function.update w i (leviCivita g (extend x (w i)) x (v 0)))

def contraction (g : RiemannianMetric M) (x : M) :
    (k : ℕ) → (Slots x k → ℝ) → (Slots x k → ℝ) → ℝ
  | 0, f, h => f Fin.elim0 * h Fin.elim0
  | k+1, f, h => traceMetric g x fun v w =>
    contraction g x k (fun u => f (Fin.cons v u)) (fun u => h (Fin.cons w u))

def jetNorm (g : RiemannianMetric M) (m : ℕ) (x : M) :=
  Real.sqrt (contraction g x (4+m) (jet g m x) (jet g m x))

/-- Exactly four input slots are paired by two inverse metrics. -/
structure Term (m : ℕ) where
  a : ℕ
  b : ℕ
  order : a + b = m
  coeff : ℝ
  perm : (Fin (4+a) ⊕ Fin (4+b)) ≃ (Fin (4+m) ⊕ Fin 4)

def Term.eval {m : ℕ} (q : Term m) (g : RiemannianMetric M) (x : M)
    (v : Slots x (4+m)) :=
  q.coeff * traceMetric g x fun u w => traceMetric g x fun r s =>
    let z : Fin 4 → Tangent M x := ![u,w,r,s]
    let args := Sum.elim v z ∘ q.perm
    jet g q.a x (fun i => args (.inl i)) * jet g q.b x (fun i => args (.inr i))

def heatTrace (g : RiemannianMetric M) (m : ℕ) (x : M) (v : Slots x (4+m)) :=
  traceMetric g x fun u w => jet g (m+2) x (Fin.cons u (Fin.cons w v))

/-- The Uhlenbeck frame velocity is Ric raised in one slot. Allowing any
tuple with this velocity includes repeated orthonormal frame vectors. -/
def evolutionSpec : Prop :=
  ∀ n m : ℕ, ∃ Q : List (Term m), ∀ {M : Manifold}, M.dim = n → Closed M →
    ∀ (g : ℝ → RiemannianMetric M) (I : Set ℝ), Convex ℝ I → IsFlow g I →
    ∀ t ∈ I, ∀ (x : M) (v : ℝ → Slots x (4+m)),
    (∀ i, HasDerivWithinAt (fun r => v r i)
      (sharp (g t) x (ricci (g t) x (v t i))) I t) →
    HasDerivWithinAt (fun r => jet (g r) m x (v r))
      (heatTrace (g t) m x (v t) + (Q.map fun q => q.eval (g t) x (v t)).sum) I t

def delayedSpec : Prop :=
  ∀ (n m : ℕ) (B δ : ℝ), 0 < δ → ∃ C : ℝ,
    ∀ {M : Manifold}, M.dim = n → Closed M →
    ∀ (g : ℝ → RiemannianMetric M) (I : Set ℝ), Convex ℝ I → IsFlow g I →
    (∀ t ∈ I, ∀ x, rmNorm (g t) x ≤ B) →
    ∀ s ∈ I, ∀ t ∈ I, s + δ ≤ t → ∀ x, jetNorm (g t) m x ≤ C

/-- Zero on the empty manifold. -/
def peak (g : RiemannianMetric M) := sSup (insert 0 (range (rmNorm g)))

def maximumSpec : Prop :=
  ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ {M : Manifold}, M.dim = n → Closed M →
    ∀ (g : ℝ → RiemannianMetric M) (I : Set ℝ), Convex ℝ I → IsFlow g I →
    ∀ t ∈ I, ∀ k : ℝ, c * peak (g t)^2 < k →
      ∀ᶠ r in 𝓝[>] t, r ∈ I → peak (g r) ≤ peak (g t) + k * (r-t)

end IndexGeometry.GEO12.RicciBounds
