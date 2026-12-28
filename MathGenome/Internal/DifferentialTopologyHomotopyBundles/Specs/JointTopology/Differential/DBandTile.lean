import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandDisk
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SRoundCompare

noncomputable section
namespace JointTopology.Bands.Planar
open HandleData SmoothManifolds.ModelData Set
universe u

def width {e : ℝ} (φ : RoundCompare.Profile e) (X : ℝ) : ℝ :=
  Real.sqrt ((1+(3/5:ℝ)^2-X^2+φ.f (1-(3/5:ℝ)^2-X^2))/2)

abbrev Tile {e : ℝ} (φ : RoundCompare.Profile e) :=
  {p : ℝ × ℝ // |p.1| < 3 ∧ |p.2| ≤ width φ p.1}

def Presentation (Y : Body.{u} 2) (b : Prop) [Decidable b] {e : ℝ}
    (φ : RoundCompare.Profile e) : Prop :=
  ∃ h : Tile φ → Y.X, Continuous h ∧ Function.Surjective h ∧
    (∀ (d : ℕ) (s : Set (Euclidean d)) (f : s → Tile φ) (x : s),
      ContinuousAt f x → (ambient Subtype.val s f x ↔ charts Y.smooth s (h ∘ f) x)) ∧
    ∀ p q, h p = h q ↔ p = q ∨
      (q.val.1 = p.val.1+4 ∨ q.val.1 = p.val.1-4) ∧
      q.val.2 = (if b then p.val.2 else -p.val.2)

abbrev Strip := ℝ × Icc (-1:ℝ) 1
abbrev coords (p : Strip) := (p.1,p.2.val)

def coverOfTileType : Prop :=
  ∀ {Y : Body.{u} 2} {b : Prop} [Decidable b] {e : ℝ} {φ : RoundCompare.Profile e},
  0 < e → e < 1/100 → Presentation Y b φ →
  ∃ q : Strip → Y.X, Continuous q ∧ Function.Surjective q ∧
    (∀ (d : ℕ) (s : Set (Euclidean d)) (f : s → Strip) (x : s),
      ContinuousAt f x → (ambient coords s f x ↔ charts Y.smooth s (q ∘ f) x)) ∧
    (∀ p, q p ∈ boundary Y.smooth ↔ |p.2.val| = 1) ∧
    ∀ p r, q p = q r ↔ ∃ n : ℤ, r.1 = p.1 + n ∧
      r.2.val = (if b ∨ Even n then p.2.val else -p.2.val)

end JointTopology.Bands.Planar
