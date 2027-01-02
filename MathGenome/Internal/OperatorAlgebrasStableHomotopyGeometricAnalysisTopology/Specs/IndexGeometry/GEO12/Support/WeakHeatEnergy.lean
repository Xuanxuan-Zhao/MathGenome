import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakHeatRegularity
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
namespace IndexGeometry.GEO12.Support.WeakHeat
open Specs.IndexGeometry.GEO12.WeakHeat

variable {n : ℕ} {Q : Cylinder n} {u v w : Scalar n}

open Metric
/-- A weak balance law ∂t p + div q = r. -/
structure Law (n : ℕ) where
  p : Scalar n
  q : Fin n → Scalar n
  r : Scalar n

def Law.pair (J : Law n) (φ : Scalar n) (x : Point n) :=
  J.p x * dt φ x + (∑ i, J.q i x * dx i φ x) + J.r x * φ x

def patch (Q : Cylinder n) (x : Point n) (r : ℝ) :=
  closedBall x r ∩ Prod.snd ⁻¹' Iic Q.b

def axis (i : Fin n) : Point n := (Pi.single i 1,0)

def directional (a : Point n) (v : Scalar n) (z : Point n) := fderiv ℝ v z a

def WeakPartial (K : Set (Point n)) (a : Point n) (u v : Scalar n) : Prop :=
  ∀ φ : Scalar n, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ interior K →
    (∫ z in K, φ z * v z) = -(∫ z in K, directional a φ z * u z)

structure HasPartial (K : Set (Point n)) (a : Point n) (u v : Scalar n) : Prop where
  val : MemLp u 2 (volume.restrict K)
  der : MemLp v 2 (volume.restrict K)
  weak : WeakPartial K a u v

structure SquareBound (K : Set (Point n)) (v : Scalar n) (C N : ℝ) : Prop where
  mem : MemLp v 2 (volume.restrict K)
  le : (∫ z in K, v z ^ 2) ≤ C * N^2

variable {ι : Type} {e : ι → Point n}

def Reg (K : Set (Point n)) (e : ι → Point n) (C N : ℝ) : ℕ → Scalar n → Prop
  | 0, f => SquareBound K f C N
  | j+1, f => SquareBound K f C N ∧ ∀ i, ∃ v, HasPartial K (e i) f v ∧ Reg K e C N j v

abbrev Spatial (K : Set (Point n)) (C N : ℝ) := Reg K axis C N

def Balance (K : Set (Point n)) (J : Law n) : Prop :=
  ∀ ψ : Scalar n, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ interior K →
    (∫ z in K, J.pair ψ z) = 0

def evolutionLaw (P : Operator n) (u : Scalar n) (g H : Fin n → Scalar n) (s : Scalar n) :
    Law n where
  p := u
  q i z := -((∑ j, P.A i j z * g j z) + H i z)
  r z := (∑ i, P.B i z * g i z) + P.c z * u z + s z

structure Equation (P : Operator n) (K : Set (Point n)) (k : ℕ) (C N : ℝ)
    (u : Scalar n) (g H : Fin n → Scalar n) (s : Scalar n) : Prop where
  val : SquareBound K u C N
  grad : ∀ i, SquareBound K (g i) C N
  deriv : ∀ i, HasPartial K (axis i) u (g i)
  flux : ∀ i, Spatial K C N k (H i)
  source : Spatial K C N k s
  balance : Balance K (evolutionLaw P u g H s)


def fullAxes : Option (Fin n) → Point n
  | none => (0,1)
  | some i => axis i

def spatialGainSpec : Prop :=
  ∀ {n : ℕ} (Q : Cylinder n) (x : Point n) (b : ℝ), x ∈ Q.region → 0 < b →
  patch Q x b ⊆ Q.region → ∀ lam R C : ℝ, 0 < C →
  ∃ r D : ℝ, 0 < r ∧ r < b ∧ 0 < D ∧
  ∀ (P : Operator n) (u : Scalar n) (g H : Fin n → Scalar n) (s : Scalar n) (N : ℝ),
  0 ≤ N → Parabolic Q P lam → CoeffBound Q (patch Q x b) 1 P R →
  Equation P (patch Q x b) 1 C N u g H s →
  ∀ i j : Fin n, ∃ v, HasPartial (patch Q x r) (axis i) (g j) v ∧
    SquareBound (patch Q x r) v D N

end IndexGeometry.GEO12.Support.WeakHeat
