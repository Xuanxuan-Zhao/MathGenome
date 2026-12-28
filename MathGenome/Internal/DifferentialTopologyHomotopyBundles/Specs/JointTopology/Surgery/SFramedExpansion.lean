import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SFramedPolar

noncomputable section
namespace JointTopology.FramedExpansion
open HandleData SurgeryData Crossing FirstChart FramedPolar Radial RimData Set
open scoped ContDiff
universe u
variable {k q : ℕ} [NeZero k] [NeZero q]

/-- Extended free-face coordinates, with longitude D(y)(|x|²-1).
On the patch this agrees with -h on the unchanged free face. -/
def long (D : V (q+1) → ℝ) (y : Sphere (q+1)) (x : V k) :=
  D y.val * (‖x‖^2 - 1)

def polarPoint (R : V q → Space k → ℝ) (A : V q → ℝ) (a : ℝ)
    (z : V q) (x : V k) : Space k :=
  let v := north ((Real.sin (A z) / (1 + Real.cos (A z)) / a) • x)
  ray v (R z v)

/-- The central exclusion and the full framed coordinates supplied by labels. -/
def Central {d : ℕ} {L M : Closed.{u} d} {f : Framing L k (q+1)}
    (B : Replacement f M) (F : Framing M (k+1) q) (e : Coordinates k)
    (C : Axes q) (δ h : ℝ) : Prop :=
  ∀ w : Sphere (k+1), ∀ z : Disk q, ∀ x : Disk k, ‖x.val‖ ≤ 2*h →
    ∀ y : Sphere (q+1), F.a (w,z) = B.insert (y,x) ↔
      w = e.symm x.val ∧ C.split y.val =
        (-Real.sqrt (1 - ‖δ • z.val‖^2),δ • z.val)

def expansionType : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q] {L M : Closed.{u} d} {f : Framing L k (q+1)}
    (B : Replacement f M) (F : Framing M (k+1) q) (e : Coordinates k)
    (C : Axes q) (δ h : ℝ), 0 < δ → δ < 1/4 → 0 < h → 2*h < 1 →
    Central B F e C δ h →
    ∃ (b : ℝ) (hb : 1 < b) (j : Wide (q+1) k b → M.X) (c : ℝ),
    Full M j ∧ (∀ p, j (includeWall hb p) = B.insert p) ∧ 0 < c ∧
    ∀ (r : DRound.Rounding) (w : CancelData.Width) (σ : ℝ), w.val < σ → σ < 1/4 → σ < c →
    ∀ (R : V q → Space k → ℝ) (A : V q → ℝ),
    (∀ z, ‖z‖ < 1/3 → Graph r w z (R z) ∧ Polar r w z (R z) σ (A z) ∧
        ContDiffAt ℝ ∞ A z) →
    ∀ a : ℝ, 0 < a → a < h →
    ∃ (D : V (q+1) → ℝ) (m : ℝ) (g : V (q+1) × V k → ℝ)
      (H : unitInterval × M.X → M.X),
      ContDiff ℝ ∞ D ∧ (∀ y, 1 < D y) ∧ a < m ∧ m < 2*h ∧ IsAmbientIsotopy M.smooth H ∧
      (∀ y : Sphere (q+1), ∀ x : V k, ‖x‖ ≤ m →
        ContDiffAt ℝ ∞ g (y.val,x) ∧ 0 < g (y.val,x) ∧
        (∀ t : unitInterval, ∃ v : Wide (q+1) k b, v.1 = y ∧
          v.2.val = (1-t.val+t.val*g (y.val,x)) • x ∧ ‖v.2.val‖ < b ∧
          H (t,B.insert (y,disk x)) = j v) ∧
        (‖x‖ = a → long D y (g (y.val,x) • x) = σ) ∧
        (∀ z : V q, ‖z‖ ≤ 1/4 → C.split y.val = (-Real.sqrt (1-‖z‖^2),z) →
          D y.val = 3 - Real.sqrt (1-‖z‖^2) ∧
          long D y (g (y.val,x) • x) = longitude z (polarPoint R A a z x))) ∧
      (∀ y : Sphere (q+1), ∀ θ : V k, ‖θ‖ = 1 → ∀ s ∈ Icc 0 m,
        0 < deriv (fun u => u * g (y.val,u • θ)) s) ∧
      ∀ p : Wall (k+1) q, (¬ ∃ x : V k, ‖x‖ ≤ a ∧ p.1 = e.symm x) →
        H (1,F.a p) ∈ range B.keep ∧
        ∀ v, H (1,F.a p) = j v → σ < long D v.1 v.2.val

end JointTopology.FramedExpansion
