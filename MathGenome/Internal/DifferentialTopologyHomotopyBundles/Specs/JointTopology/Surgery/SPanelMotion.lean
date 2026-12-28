import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

noncomputable section
namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology

structure PanelMotion (k q : ℕ) (ρ r δ : ℝ) where
  l : (Rim k q × leftHalf ρ) ≃ₜ (Rim k q × leftHalf ρ)
  h : (Rim k q × quadrant ρ) ≃ₜ (Rim k q × quadrant ρ)
  sl : openProduct (seamPlots k q _) (seamPlots k q _) l
  sh : openProduct (seamPlots k q _) (seamPlots k q _) h
  kl : ∃ K, IsCompact K ∧ ∀ x, x ∉ K → l x = x
  kh : ∃ K, IsCompact K ∧ ∀ x, x ∉ K → h x = x
  face : ∀ x, (l x).2.val.1 = 0 ↔ x.2.val.1 = 0
  side : ∀ x, (h x).2.val.1 = 0 ↔ x.2.val.1 = 0
  top : ∀ x, (h x).2.val.2 = 0 ↔ x.2.val.2 = 0
  center : ∀ x, x.2.val = (0,0) → h x = x
  agree : ∀ x y, x.1 = y.1 → x.2.val = y.2.val →
    (l x).1 = (h y).1 ∧ (l x).2.val = (h y).2.val
  leftSmall : ∀ x, x.2.val ∈ square r → (l x).2.val ∈ square δ
  rightSmall : ∀ x, x.2.val ∈ square r → (h x).2.val ∈ square δ

def PanelPath {k q : ℕ} {ρ r δ : ℝ} (m : PanelMotion k q ρ r δ) : Prop :=
  let X := Rim k q × leftHalf ρ
  let Z := Rim k q × quadrant ρ
  let P : Plots (ℝ × X) := pair (ambient (id : ℝ → ℝ)) (seamPlots k q (leftHalf ρ))
  let Q : Plots (ℝ × Z) := pair (ambient (id : ℝ → ℝ)) (seamPlots k q (quadrant ρ))
  ∃ (L : ℝ → X → X) (H : ℝ → Z → Z),
    (∃ e : (ℝ × X) ≃ₜ (ℝ × X), (∀ p, e p = (p.1,L p.1 p.2)) ∧ openProduct P P e) ∧
    (∃ e : (ℝ × Z) ≃ₜ (ℝ × Z), (∀ p, e p = (p.1,H p.1 p.2)) ∧ openProduct Q Q e) ∧
    L 0 = id ∧ H 0 = id ∧ L 1 = m.l ∧ H 1 = m.h ∧
    (∃ ε b : ℝ, 0 < ε ∧ ε < b ∧ b < ρ ∧ ∀ t,
      (∀ x : X, ‖x.2.val‖ ≤ ε ∨ b ≤ ‖x.2.val‖ → L t x = x) ∧
      (∀ x : Z, ‖x.2.val‖ ≤ ε ∨ b ≤ ‖x.2.val‖ → H t x = x)) ∧
    (∀ t x, (L t x).1 = x.1 ∧ ∃ c : ℝ, 0 < c ∧ (L t x).2.val = c • x.2.val) ∧
    (∀ t x, (H t x).1 = x.1 ∧ ∃ c : ℝ, 0 < c ∧ (H t x).2.val = c • x.2.val)

def PanelMotionExistsType : Prop :=
  ∀ {k q : ℕ} {ρ r δ : ℝ}, 0 < δ → δ < r → r < ρ →
    ∃ m : PanelMotion k q ρ r δ, PanelPath m

end JointTopology.ReorderData.Lower
