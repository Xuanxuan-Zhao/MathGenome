import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace JointTopology.SHemisphere
open HandleData Set Filter Topology Real
open scoped ContDiff
variable {n : ℕ}

/-- Standard Sⁿ in split Euclidean coordinates. -/
abbrev Round (n : ℕ) := {p : V n × ℝ // ‖p.1‖ ^ 2 + p.2 ^ 2 = 1}

def edge (u : Sphere n) : Disk n := ⟨u.val, u.property.le⟩

def radial (u : Sphere n) (t : ℝ) (ht : |t| < 1) : Disk n :=
  ⟨(1 - |t|) • u.val, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht), u.property, mul_one]
    exact sub_le_self _ (abs_nonneg t)⟩

/-- Smooth ambient extensions of a parametrization and its local inverses.
Both inverse identities hold on relative neighborhoods. -/
def smoothPatch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (F : E → V n × ℝ) : Prop :=
  ∀ x ∈ s, ContDiffAt ℝ ∞ F x ∧ ∃ G : V n × ℝ → E,
    ContDiffAt ℝ ∞ G (F x) ∧ (∀ᶠ y in 𝓝[s] x, G (F y) = y) ∧
    ∀ᶠ z in 𝓝[{p : V n × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 = 1}] (F x), G z ∈ s ∧ F (G z) = z

/-- A concrete realization of the identity double. The open disk interiors
and the signed collar give the gluing atlas of 3.1. -/
def comparisonType : Prop := ∀ n : ℕ, 2 ≤ n →
  ∃ (i j : Disk n → Round n) (F H : V n → V n × ℝ)
    (C : V n × ℝ → V n × ℝ),
    IsQuotientMap (Sum.elim i j) ∧ IsEmbedding i ∧ IsEmbedding j ∧
    (∀ x y, i x = j y ↔ ∃ u : Sphere n, edge u = x ∧ edge u = y) ∧
    (∀ x, (i x).val = F x.val ∧ (j x).val = H x.val ∧
      (i x).val.2 = -cos (π / 2 * ‖x.val‖) ∧ (j x).val.2 = cos (π / 2 * ‖x.val‖) ∧
      (i x).val.1 = (j x).val.1 ∧
      (j x).val.1 = (sin (π / 2 * ‖x.val‖) / ‖x.val‖) • x.val) ∧
    smoothPatch {x | ‖x‖ < 1} F ∧ smoothPatch {x | ‖x‖ < 1} H ∧
    (∀ (u : Sphere n) (t : ℝ) (ht : |t| < 1),
      C (u.val, t) = (if t ≤ 0 then i (radial u t ht) else j (radial u t ht)).val) ∧
    smoothPatch {p : V n × ℝ | ‖p.1‖ = 1 ∧ |p.2| < 1} C
end JointTopology.SHemisphere
