import Mathlib.Analysis.Normed.Module.FiniteDimension

open Filter Topology

namespace Specs.IndexGeometry.TOP08.NormalRegionHeight

def exists_height : Prop :=
  ∀ {n : ℕ} {J K : Type} (F : Finset J) (G : Finset K),
    let E := Fin (n+1) → ℝ
    ∀ (l : J → K → E →ᵃ[ℝ] ℝ) (Y : Set E) (x : E), x ∈ Y →
    (∀ᶠ y in 𝓝 x, y ∈ Y ↔ ∃ a ∈ F, ∀ b ∈ G, 0 ≤ l a b y) →
    (x ∈ frontier Y → ∃ w : E, ∀ a ∈ F, (∀ b ∈ G, 0 ≤ l a b x) →
      ∀ b ∈ G, 0 < l a b w) →
    ∀ C : (E → ℝ) → Prop, (∀ f : E →ᵃ[ℝ] ℝ, C f) →
    (∀ {f g}, C f → C g → C (fun y => min (f y) (g y))) →
    (∀ {f g}, C f → C g → C (fun y => max (f y) (g y))) →
    ∃ (v : E) (p : E → ℝ), v ≠ 0 ∧ Continuous p ∧ C p ∧
      (∀ y : E, ∀ t : ℝ, p (y + t • v) = p y + t) ∧
      (∀ᶠ y in 𝓝 x, y ∈ Y ↔ 0 ≤ p y)

end Specs.IndexGeometry.TOP08.NormalRegionHeight
