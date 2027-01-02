import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Parabolic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace IndexGeometry.GEO12.Flat
open Sobolev Parabolic.Systems
variable {M : Manifold} {K : Type} [RCLike K]

def elliptic (l L : ℝ) (A : Mat M) : Prop :=
  Positive (M := M) A ∧ ∀ ξ : X M, l * (∑ i, ξ i ^ 2) ≤ quad (M := M) A ξ ∧
    quad (M := M) A ξ ≤ L * (∑ i, ξ i ^ 2)

def gaussian (A : Mat M) (h : ℝ) (z : X M) : ℝ :=
  let B : Matrix (Ix M) (Ix M) ℝ := Matrix.of A
  Real.exp (-quad (M := M) (B⁻¹ : Matrix (Ix M) (Ix M) ℝ) z / (4*h)) /
    Real.sqrt ((4 * Real.pi * h) ^ M.dim * B.det)

def d2 (u : X M → K) (x : X M) (i j : Ix M) : K :=
  fderiv ℝ (fun y => fderiv ℝ u y (Pi.single j 1)) x (Pi.single i 1)

def kernel (A : Mat M) (i j : Ix M) (h : ℝ) (z : X M) :=
  d2 (M := M) (gaussian (M := M) A h) z i j

def moment (α C h order : ℝ) (g : X M → ℝ) : Prop :=
  Integrable g ∧ (∫ z, g z) = 0 ∧
  Integrable (fun z => |g z| * ‖z‖ ^ α) ∧
  (∫ z, |g z| * ‖z‖ ^ α) ≤ C * h ^ ((α - order)/2)

def moments : Prop :=
  ∀ (N : Manifold) (α l L : ℝ), 0 < α → α < 1 → 0 < l → l ≤ L →
    ∃ C : ℝ, 0 < C ∧ ∀ A : Mat N, elliptic (M := N) l L A →
    ∀ (i j : Ix N) (h : ℝ), 0 < h →
      let g := kernel (M := N) A i j
      moment (M := N) α C h 2 (g h) ∧
      (∀ k : Ix N, moment (M := N) α C h 3
        (fun z => fderiv ℝ (g h) z (Pi.single k 1))) ∧
      moment (M := N) α C h 4 (fun z => deriv (fun r => g r z) h)

abbrev Fn (N : Manifold) (V : Type) := X N × ℝ → V

def equation (A : Mat M) (T : ℝ) (v f : Fn M K) : Prop :=
  ∀ x : X M, ∀ t ∈ Icc 0 T,
    derivWithin (fun s => v (x,s)) (Icc 0 T) t =
      (∑ i, ∑ j, A i j • d2 (M := M) (fun y => v (y,t)) x i j) + f (x,t)

def data (α T : ℝ) (v f : Fn M K) : Prop :=
  (∃ D : Set (X M), IsCompact D ∧ ∀ x ∉ D, ∀ t ∈ Icc 0 T, v (x,t) = 0) ∧
  Regular (M := M) univ (Icc 0 T) 2 v ∧
  localNorm (M := M) univ (Icc 0 T) 0 α f < ⊤ ∧
  localNorm (M := M) univ (Icc 0 T) 2 α (fun p => v (p.1,0)) < ⊤

def integrand (A : Mat M) (f : Fn M K) (i j : Ix M) (x : X M) (t s : ℝ) (y : X M) :=
  kernel (M := M) A i j (t-s) (x-y) • (f (y,s) - f (x,s))

def representation : Prop :=
  ∀ (N : Manifold) (V : Type) [RCLike V] (α T : ℝ), 0 < α → α < 1 → 0 < T →
  ∀ A : Mat N, Positive (M := N) A → ∀ v f : Fn N V, data (M := N) α T v f →
  equation (M := N) A T v f → (∀ x, v (x,0) = 0) →
  ∀ (i j : Ix N) (x : X N), ∀ t ∈ Icc 0 T,
    let G := integrand (M := N) A f i j x t
    (∀ s ∈ Ico 0 t, Integrable (G s)) ∧
    IntegrableOn (fun s => ∫ y, G s y) (Ioc 0 t) ∧
    d2 (M := N) (fun y => v (y,t)) x i j = ∫ s in Ioc 0 t, ∫ y, G s y

/-- The constant extension records exactly the spatial trace cost.
The order-two local norm includes joint increments of D²v and v_t. -/
def estimate : Prop :=
  ∀ (N : Manifold) (V : Type) [RCLike V] (α l L T₀ : ℝ),
  0 < α → α < 1 → 0 < l → l ≤ L → 0 < T₀ →
  ∃ C : ℝ, 0 < C ∧ ∀ T ∈ Ioc 0 T₀, ∀ A : Mat N, elliptic (M := N) l L A →
  ∀ v f : Fn N V, data (M := N) α T v f → equation (M := N) A T v f →
    localNorm (M := N) univ (Icc 0 T) 2 α v ≤ ENNReal.ofReal C *
      (localNorm (M := N) univ (Icc 0 T) 0 α f +
       localNorm (M := N) univ (Icc 0 T) 2 α (fun p => v (p.1,0)))

end IndexGeometry.GEO12.Flat
