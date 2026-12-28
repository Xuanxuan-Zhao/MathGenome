import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SRoundCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

noncomputable section
namespace JointTopology.BallTube
open HandleData Set Filter Topology
open scoped ContDiff
universe u

def profileDomain (r : ℝ) {e : ℝ} (P : RoundCompare.Profile e) : Set Plane :=
  {p | p ∈ square r ∧ -P.f (p.1-p.2) ≤ p.1+p.2}

def smoothRestriction {D E : Set Plane} (F : D → E) : Prop :=
  ∀ x : D, ∃ g : Plane → Plane, ContDiff ℝ ∞ g ∧
    ∀ᶠ y in 𝓝 x, (F y).val = g y.val

def compareGraphType : Prop :=
  ∀ {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X} {A : Pushout W Y a}
    (R : Rounding A), ∃ ε : ℝ, 0 < ε ∧ ∀ e : ℝ, 0 < e → e < ε →
    ∀ P : RoundCompare.Profile e, ∃ t : ℝ, R.support < t ∧ t < R.radius ∧
    ∃ F : R.domain ≃ₜ profileDomain R.radius P,
      (∀ x, (F x).val.1 - (F x).val.2 = x.val.1 - x.val.2) ∧
      (∀ x, x.val ∉ square t → (F x).val = x.val) ∧
      smoothRestriction F ∧ smoothRestriction F.symm

end JointTopology.BallTube
