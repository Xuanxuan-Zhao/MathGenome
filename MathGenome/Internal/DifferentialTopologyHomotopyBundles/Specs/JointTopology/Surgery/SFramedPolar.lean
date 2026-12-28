import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCrossingNormalize
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SFirstChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SChartRescale
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SRadialBall

noncomputable section
namespace JointTopology.FramedPolar
open HandleData SurgeryData Crossing FirstChart ChartRescale Radial Set
open scoped ContDiff
universe u
variable {k q : ℕ}

def labelsType : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q] {L M : Closed.{u} d} {a : Framing L k (q+1)}
    (B : Replacement a M) (N : Framing M (k+1) q)
    (e : Coordinates k) (j : Coordinates q) (r h : ℝ),
    Chart j → 0 < r → ProductPatch B N e j r h →
    ∃ (A : Axes q) (J : V q → V q) (b : ℝ),
      A.split (j.symm 0).val = (-1,0) ∧ J 0 = 0 ∧ 0 < b ∧ b < 1/4 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ b →
      ∃ F : Framing M (k+1) q, SameTrace N F ∧
        (∀ p, F.a p = N.a (p.1,disk (J (δ • p.2.val)))) ∧
        ∀ w : Sphere (k+1), ∀ z : Disk q, ∀ x : Disk k, ‖x.val‖ ≤ 2*h →
        ∀ y : Sphere (q+1), F.a (w,z) = B.insert (y,x) ↔
          w = e.symm x.val ∧ A.split y.val =
            (-Real.sqrt (1 - ‖δ • z.val‖^2),δ • z.val)

def north (x : V k) : Space k := (poleChart x).swap

def straightType : Prop :=
  ∀ {k : ℕ} [NeZero k] (e : Coordinates k), Chart e →
    ∃ (F : V (k+1) → Space k) (G : Space k → V (k+1)) (b : ℝ), 0 < b ∧
      (∀ v, ‖v‖ ≤ 1 → sq (F v) ≤ 1 ∧ G (F v) = v ∧ ContDiffAt ℝ ∞ F v ∧
        (‖v‖ = 1 ↔ sq (F v) = 1)) ∧
      (∀ x, sq x ≤ 1 → ‖G x‖ ≤ 1 ∧ F (G x) = x ∧ ContDiffAt ℝ ∞ G x) ∧
      ∀ x, ‖x‖ ≤ b → F (e.symm x).val = north x

def scaleType : Prop :=
  ∀ (k : ℕ) [NeZero k], ∃ f : ℝ → Space k → Space k,
    (∀ t : ℝ, 0 < t → ∀ p, ContDiffAt ℝ ∞ (Function.uncurry f) (t,p) ∧
      sq (f t p) = sq p ∧ f t⁻¹ (f t p) = p ∧
      (sq p ≤ 1/4 → f t p = p)) ∧
    (∀ t : ℝ, 0 < t → ∀ x, f t (north x) = north (t • x)) ∧
    (∀ p, f 1 p = p)

def fillType : Prop :=
  ∀ {k q : ℕ} [NeZero k] [NeZero q] (e : Coordinates k), Chart e →
  ∀ (r : DRound.Rounding) (w : CancelData.Width) (σ : ℝ), w.val < σ → σ < 1/4 →
    ∃ (R : V q → Space k → ℝ) (A : V q → ℝ) (b : ℝ), 0 < b ∧
    (∀ z, ‖z‖ < 1/3 → Graph r w z (R z) ∧ Polar r w z (R z) σ (A z) ∧
      ContDiffAt ℝ ∞ A z) ∧
    ∀ a : ℝ, 0 < a → a < b →
    ∃ (F : V q → V (k+1) → Space k) (G : V q → Space k → V (k+1)),
    ∀ z, ‖z‖ < 1/3 →
      (∀ v, ‖v‖ ≤ 1 → F z v ∈ CancelData.B r w z ∧ G z (F z v) = v ∧
        ContDiffAt ℝ ∞ (Function.uncurry F) (z,v) ∧
        (‖v‖ = 1 ↔ F z v ∈ frontier (CancelData.B r w z))) ∧
      (∀ x ∈ CancelData.B r w z, ‖G z x‖ ≤ 1 ∧ F z (G z x) = x ∧
        ContDiffAt ℝ ∞ (Function.uncurry G) (z,x)) ∧
      let t := Real.sin (A z) / (1 + Real.cos (A z)) / a
      0 < t ∧
      (∀ x, ‖x‖ ≤ b → F z (e.symm x).val =
        ray (north (t • x)) (R z (north (t • x)))) ∧
      (∀ θ : V k, ‖θ‖ = 1 → north (t • a • θ) = meridian θ (A z))

end JointTopology.FramedPolar
