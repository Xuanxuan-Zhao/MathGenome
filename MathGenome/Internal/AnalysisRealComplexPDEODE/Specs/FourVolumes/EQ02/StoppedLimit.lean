import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set MeasureTheory Filter Topology
namespace FourVolumes.EQ02.Stopped

def Joint {E : Type*} [MetricSpace E] {a b : ℝ}
    (L R : ℕ → Icc a b) (y : ℕ → Icc a b → E) (f : ℕ → ℕ)
    (l r : Icc a b) (z : Icc a b → E) : Prop :=
  StrictMono f ∧ Tendsto (L ∘ f) atTop (𝓝 l) ∧ Tendsto (R ∘ f) atTop (𝓝 r) ∧
  Continuous z ∧ TendstoUniformly (y ∘ f) z atTop

def expected : Prop :=
  ∀ {E : Type*} [MetricSpace E] [ProperSpace E] {a b : ℝ}
    (s : Icc a b) (x : Icc a b → E) (ρ : ℝ)
    (L S R : ℕ → Icc a b) (y : ℕ → Icc a b → E) (m : ℝ → ℝ),
  a < s.val → s.val < b → Continuous x → 0 < ρ →
  (∀ j, L j ≤ S j ∧ S j ≤ R j) →
  Tendsto S atTop (𝓝 s) → Tendsto (fun j => y j (S j)) atTop (𝓝 (x s)) →
  (∀ j t, t ∈ Icc (L j) (R j) → dist (y j t) (x t) ≤ ρ) →
  (∀ j t, t ≤ L j → y j t = y j (L j)) →
  (∀ j t, R j ≤ t → y j t = y j (R j)) →
  IntegrableOn m (Icc a b) → (∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ m t) →
  (∀ j (u v : Icc a b), u ≤ v → dist (y j u) (y j v) ≤ ∫ t in u.val..v.val, m t) →
  (∀ g : ℕ → ℕ, StrictMono g → ∃ h : ℕ → ℕ, StrictMono h ∧
    ∃ l r z, Joint L R y (g ∘ h) l r z) ∧
  ((∀ j, a < (L j).val → dist (y j (L j)) (x (L j)) = ρ) →
   (∀ j, (R j).val < b → dist (y j (R j)) (x (R j)) = ρ) →
   (∀ f l r z, Joint L R y f l r z → l < s ∧ s < r) ∧
   ((∀ f l r z, Joint L R y f l r z → l < s → s < r → EqOn z x (Ioo l r)) →
    (∀ᶠ j in atTop, (L j).val = a ∧ (R j).val = b ∧ ∀ t, dist (y j t) (x t) < ρ) ∧
    TendstoUniformly y x atTop))

end FourVolumes.EQ02.Stopped
