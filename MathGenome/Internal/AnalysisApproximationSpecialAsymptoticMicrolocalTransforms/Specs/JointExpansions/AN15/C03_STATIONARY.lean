import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.StationaryPartition
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C03_QUADRATIC_STATIONARY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C03_NONSTATIONARY
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
open Metric Filter Topology Set MeasureTheory Complex
open scoped ContDiff Real
namespace JointExpansions.AN15.Stationary
variable {d : ℕ}

/-- Matrix in the standard orthonormal basis of the translated Hessian. -/
def HessMatrix (φ : Space d → ℝ) (x : Space d) :=
  Matrix.toEuclideanLin.symm
    (((InnerProductSpace.toDual ℝ (Space d)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (hess (fun z => φ (x+z)) 0)).toLinearMap)

def mainTerm (φ : Space d → ℝ) (a : Space d → ℂ) (N : ℕ) (t : ℝ)
    (x : Space d) (p : Patch φ x) :=
  let H := HessMatrix φ x
  (↑((2 * π / t) ^ ((d : ℝ) / 2) : ℝ) *
    exp (I * t * ↑(φ x) + I * π * ↑(hessianSignature H) / 4) / ↑(Real.sqrt |H.det|)) *
  (∑ j ∈ Finset.range N, (I / 2) ^ j / (j.factorial * (t : ℂ) ^ j) *
    quadraticOpIterate H j (p.pull a) 0)

def Expansion (φ : Space d → ℝ) (a : Space d → ℂ) (S : Finset (Space d))
    (p : ∀ x ∈ S, Patch φ x) (N : ℕ) (C : ℝ) :=
  (∀ j : S, (p j j.property).pull a 0 = a j) ∧
  ∀ t : ℝ, 1 ≤ t →
    ‖osc φ a t - ∑ j ∈ S.attach, mainTerm φ a N t j (p j j.property)‖ ≤
      C * t ^ (-(d : ℝ) / 2 - N)

def Admissible (φ : Space d → ℝ) (a : Space d → ℂ) :=
  ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
  (∀ x ∈ tsupport a, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ φ z) ∧
  (∀ x ∈ critical φ a, RegularCenter (fun z => φ (x+z)))

def Separated {φ : Space d → ℝ} (S : Finset (Space d)) (p : ∀ x ∈ S, Patch φ x) :=
  ∀ i j : S, i ≠ j → Disjoint (tsupport (p i i.property).χ) (tsupport (p j j.property).χ)

def ExpectedStationary : Prop :=
  ∀ {d : ℕ} (φ : Space d → ℝ) (a : Space d → ℂ), Admissible φ a →
    (∃ (S : Finset (Space d)) (p : ∀ x ∈ S, Patch φ x), ↑S = critical φ a ∧ Separated S p) ∧
    ∀ (S : Finset (Space d)) (p : ∀ x ∈ S, Patch φ x), ↑S = critical φ a →
      ∀ N : ℕ, 1 ≤ N → ∃ C : ℝ, 0 ≤ C ∧ Expansion φ a S p N C

def coords (φ : Space d → ℝ) (z : Transport.Space d) : ℂ := φ (WithLp.toLp 2 z)

/-- The phase bounds use ordinary coordinate derivatives of positive order.
Energy is the squared Euclidean gradient norm. -/
def ExpectedStationaryUniform : Prop :=
  ∀ {d : ℕ} (K : Set (Space d)), IsCompact K → ∀ (R : ℝ) (N : ℕ), 1 ≤ N →
  ∃ m : ℕ, ∀ (ι : Type) (φ : ι → Space d → ℝ) (a : ι → Space d → ℂ)
    (S : ι → Finset (Space d)) (p : ∀ i x, x ∈ S i → Patch (φ i) x),
  let J := Σ i, ↥(S i)
  let q := fun j : J => p j.1 j.2 j.2.property
  (∀ i, Admissible (φ i) (a i) ∧ tsupport (a i) ⊆ K ∧
    ↑(S i) = critical (φ i) (a i) ∧ Separated (S i) (p i)) →
  (∃ L : ℕ, ∀ i, (S i).card ≤ L) →
  (∀ j : J, (q j).r ≤ R) →
  (∃ D : ℝ, ∀ j : J, ‖((HessMatrix (φ j.1) j.2)⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤ D) →
  BoundsThrough m a (fun _ => univ) →
  BoundsThrough m (fun j : J => (q j).χ) (fun _ => univ) →
  BoundsThrough (m+1) (fun j : J => (q j).X) (fun j => ball 0 (q j).r) →
  (∃ c B : ℝ, 0 < c ∧ ∀ i, ∀ z ∈ tsupport (a i),
    (∀ j : S i, z ∉ ball j.val (p i j j.property).s) →
    c^2 ≤ Transport.energy (coords (φ i)) (WithLp.ofLp z) ∧
    ∀ k, Transport.jetBound B (WithLp.ofLp z) (d+N) (Transport.partialD k (coords (φ i)))) →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, Expansion (φ i) (a i) (S i) (p i) N C
end JointExpansions.AN15.Stationary
