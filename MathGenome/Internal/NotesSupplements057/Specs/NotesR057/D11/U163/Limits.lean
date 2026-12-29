import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Separation.Hausdorff

open Filter Set
open scoped Topology

namespace Specs.NotesR057.D11.U163

/- R057-D11-163. Both scalar fields are Hausdorff. -/

def leftLimit_eq_of_countable : Prop :=
  ∀ {E : Type} [TopologicalSpace E] [T2Space E] {F G : ℝ → E} {s : Set ℝ} {x : ℝ} {a b : E},
    s.Countable → EqOn F G sᶜ →
    Tendsto F (𝓝[<] x) (𝓝 a) → Tendsto G (𝓝[<] x) (𝓝 b) → a = b

def rightLimit_eq_of_countable : Prop :=
  ∀ {E : Type} [TopologicalSpace E] [T2Space E] {F G : ℝ → E} {s : Set ℝ} {x : ℝ} {a b : E},
    s.Countable → EqOn F G sᶜ →
    Tendsto F (𝓝[>] x) (𝓝 a) → Tendsto G (𝓝[>] x) (𝓝 b) → a = b

def atBotLimit_eq_of_countable : Prop :=
  ∀ {E : Type} [TopologicalSpace E] [T2Space E] {F G : ℝ → E} {s : Set ℝ} {a b : E},
    s.Countable → EqOn F G sᶜ →
    Tendsto F atBot (𝓝 a) → Tendsto G atBot (𝓝 b) → a = b

end Specs.NotesR057.D11.U163
