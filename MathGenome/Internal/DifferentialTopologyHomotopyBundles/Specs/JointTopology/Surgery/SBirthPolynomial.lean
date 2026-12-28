import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DHessian

noncomputable section
namespace JointTopology.Birth
open SmoothManifolds.ModelData MorseData Set Filter Topology
abbrev Space (k l : ℕ) := Euclidean k × Euclidean l × ℝ
variable {k l : ℕ}

def axis (u : ℝ) : Space k l := (0, 0, u)

def base (z : Space k l) : ℝ :=
  quadraticModel z.1 z.2.1 + z.2.2 ^ 3 / 3

def perturb (χ : Space k l → ℝ) (s : ℝ) (z : Space k l) : ℝ :=
  z.2.2 * (1 - (1+s) * χ z)

def family (χ : Space k l → ℝ) (ε s : ℝ) (z : Space k l) : ℝ :=
  base z + ε * perturb χ s z

/-- The maximal negative subspace convention of MorseData, in split coordinates. -/
def RegularHessian (f : Space k l → ℝ) (z : Space k l) (i : ℕ) : Prop :=
  let H := fderiv ℝ (fderiv ℝ f) z
  (∀ v, (∀ w, H v w = 0) → v = 0) ∧
  IsGreatest {d : ℕ | ∃ V : Submodule ℝ (Space k l), Module.finrank ℝ V = d ∧
    ∀ v ∈ V, v ≠ 0 → H v v < 0} i

def Model (χ : Space k l → ℝ) (r δ C : ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
  (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧ 0 < r ∧ 0 < δ ∧ 0 < C ∧
  (∀ z, ‖z‖ < r → χ z = 1) ∧
  (∀ s ∈ Icc (-1 : ℝ) 1, ∀ z ∈ tsupport χ, r ≤ ‖z‖ →
    ‖perturb χ s z‖ + ‖fderiv ℝ (perturb χ s) z‖ ≤ C) ∧
  ∀ ε ∈ Ioo (0 : ℝ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
    ContDiff ℝ (⊤ : ℕ∞) (family χ ε s) ∧
    tsupport (family χ ε s - family χ ε (-1)) ⊆ tsupport χ ∧
    (∀ z, fderiv ℝ (family χ ε s) z = 0 ↔
      0 ≤ s ∧ (z = axis (-Real.sqrt (ε*s)) ∨ z = axis (Real.sqrt (ε*s)))) ∧
    Real.sqrt (ε*s) < r ∧
    (s = 0 → family χ ε s =ᶠ[𝓝 0] base) ∧
    (0 < s → RegularHessian (family χ ε s) (axis (-Real.sqrt (ε*s))) (k+1) ∧
      RegularHessian (family χ ε s) (axis (Real.sqrt (ε*s))) k)

def birthType : Prop :=
  ∀ n k : ℕ, 1 ≤ n → k < n →
    ∃ (χ : Space k (n-k-1) → ℝ) (r δ C : ℝ), Model χ r δ C
end JointTopology.Birth
