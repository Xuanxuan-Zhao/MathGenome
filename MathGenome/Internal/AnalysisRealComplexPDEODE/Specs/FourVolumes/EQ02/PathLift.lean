import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.ContinuousMap.Compact

open Set
open scoped ContDiff

namespace FourVolumes.EQ02.Specs

/-- Data functions are extended arbitrarily outside the open set V.
The order k ranges over the finite orders and infinity. -/
def pathLift : Prop :=
  ∀ {J A E : Type} [TopologicalSpace J] [CompactSpace J]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Set A) (_ : IsOpen V) (k : ℕ∞) (G : J → A → E),
    ContinuousOn (fun p : J × A => G p.1 p.2) (univ ×ˢ V) →
    (∀ t, ContDiffOn ℝ k (G t) V) →
    (∀ n : ℕ, n ≤ k → ContinuousOn
      (fun p : J × A => iteratedFDeriv ℝ n (G p.1) p.2) (univ ×ˢ V)) →
    ∃ F : A → C(J, E), (∀ a ∈ V, ∀ t, F a t = G t a) ∧ ContDiffOn ℝ k F V ∧
      ∀ n : ℕ, n ≤ k → ∀ a ∈ V, ∀ v : Fin n → A, ∀ t,
        iteratedFDeriv ℝ n F a v t = iteratedFDeriv ℝ n (G t) a v

end FourVolumes.EQ02.Specs
