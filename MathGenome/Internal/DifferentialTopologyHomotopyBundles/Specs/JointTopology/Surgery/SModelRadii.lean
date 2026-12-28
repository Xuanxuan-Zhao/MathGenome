import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSmoothHandle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SQuadraticTrace

noncomputable section
namespace JointTopology.Surgery.ModelRadii
open HandleData SmoothHandle Set Filter Topology
open scoped ContDiff

def Balanced {r s : ℝ} (B : Profile r s) : Prop :=
  ∀ t : angle r, t.val.1 + t.val.2 = -|t.val.1 - t.val.2| →
    let z := (B.change t).val
    z.1 - z.2 = t.val.1 - t.val.2 ∧ z.1 + z.2 = -B.φ (-(t.val.1 - t.val.2))

def Radial (b c : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ f 0 = 0 ∧ (∀ v : ℝ, 0 ≤ v → 0 < deriv f v) ∧
    ∀ v, b+c ≤ v → f v = v

def Matched {r s : ℝ} (B : Profile r s) (ε b c : ℝ) : Prop :=
  let D := ε/4
  let A := ε+D
  let L := (QuadraticData.radius (-1) b)^2
  let Q := fun x => L*x*(1+L*x)
  let P := fun w => (A+w)*(D+(B.φ (-w)+w)/2)
  let T := fun w => (A+w)*(D+w)
  ∃ (B' : Profile r s) (η : ℝ ≃ₜ ℝ) (β α : ℝ → ℝ),
    B'.φ = B.φ ∧ StrictMono η ∧ η 0 = 0 ∧ (∀ w, s/2 ≤ w → η w = w) ∧
    (∀ᶠ w in 𝓝 0, η w = 5*w) ∧ ContDiff ℝ ∞ η ∧ (∀ w, 0 ≤ w → 0 < deriv η w) ∧
    Radial b c β ∧ Radial b c α ∧
    (∀ x ∈ Icc (0 : ℝ) 1, β (Q x) = D*x*(ε+D*x) ∧ α (Q x) = P (A*(x-1))) ∧
    (∀ v, b ≤ v →
      (β v ≤ b → ∃ w : ℝ, 0 ≤ w ∧ β v = T w ∧ α v = P (η w)) ∧
      (b ≤ β v → α v = β v)) ∧
    ∀ p : angle r, p.val.1 + p.val.2 = -|p.val.1 - p.val.2| →
      let d := p.val.1 - p.val.2
      let d' := if d ≤ 0 then d else η d
      let z := (B'.change p).val
      z.1 - z.2 = d' ∧ z.1 + z.2 = -B.φ (-d')

def synchronizeType : Prop :=
  ∀ {r s ε b c : ℝ} (B : Profile r s), 0 < s → s < r → r < ε/4 →
    0 < ε → ε < 1/2 → 4*ε^2 < b → 0 < c → Balanced B → Matched B ε b c
end JointTopology.Surgery.ModelRadii
