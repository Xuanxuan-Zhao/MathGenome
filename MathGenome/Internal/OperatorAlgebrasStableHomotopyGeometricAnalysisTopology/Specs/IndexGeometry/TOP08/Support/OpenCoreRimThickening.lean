import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OpenCoreTubes

noncomputable section
open scoped ContDiff Topology
namespace IndexGeometry.TOP08.OpenCore
open CoreSpec OpenCoreSpec

def rimDomain (k : ℕ) : Set (Coord k) :=
  {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 5/4}

def rimCore (k : ℕ) : Set (Coord k) :=
  {p | p ∈ rimDomain k ∧ (p.2 = 0 ∨ ‖p.1‖ = 1)}

def rimScale {k : ℕ} (h : ℝ → ℝ) (p : Coord k) : Coord k :=
  (p.1, h (‖p.1‖ ^ 2) • p.2)

def rimThickeningStatement : Prop :=
  ∀ {k : ℕ}, 3 ≤ k → ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (f : Coord k → Y) (G : Set (Coord k)),
    (∀ p ∈ rimCore k, ContinuousWithinAt f (rimDomain k) p) →
    Set.InjOn f (rimCore k) →
    (∀ p ∈ rimCore k, ∃ U ∈ 𝓝[rimDomain k] p, Set.InjOn f U) →
    (∀ p ∈ rimCore k, G ∈ 𝓝[rimDomain k] p) →
    ∀ a ε : ℝ, 0 < a → a < 1 → 0 < ε →
    ∃ (l b : ℝ) (h : ℝ → ℝ), 0 < l ∧ l ≤ min ε 1 ∧ a < b ∧ b < 1 ∧
      ContDiff ℝ ∞ h ∧ (∀ t, 0 < h t ∧ h t ≤ 1) ∧
      (∀ t, t ≤ a → h t = l) ∧ (∀ t, b ≤ t → h t = 1) ∧
      Set.MapsTo (rimScale h) (rimDomain k) (rimDomain k ∩ G) ∧
      Set.InjOn (f ∘ rimScale h) (rimDomain k) ∧
      ContDiff ℝ ∞ (rimScale (k := k) h) ∧
      ∀ p : Coord k, Function.Injective (fderiv ℝ (rimScale h) p)

end IndexGeometry.TOP08.OpenCore
