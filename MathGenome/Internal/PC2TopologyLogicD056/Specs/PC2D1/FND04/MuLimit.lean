import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.MuSemantics
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Function.Iterate

namespace PC2D1.FND04.MuLimit

open Mu

/-- Chain length and remaining distance. The root is none. -/
abbrev Point := {p : ℕ × ℕ // p.2 ≤ p.1}
abbrev World := Option Point

def start (n : ℕ) : World := some ⟨(n,n), le_rfl⟩

def advance (p : Point) : Point :=
  ⟨(p.val.1, p.val.2 - 1), Nat.le_trans (Nat.sub_le _ _) p.property⟩

def edge : World → World → Prop
  | none, v => ∃ n, v = start n
  | some p, v => v = some (advance p)

def model : Modal.Model where
  W := World
  inhabitedWorlds := ⟨none⟩
  R := edge
  val a := {w | a = 0 ∧ ∃ p : Point, w = some p ∧ p.val.2 = 0}

def body : Formula := .disj (.atom 0) (.box (.var 0))

def step (S : Set World) : Set World := model.val 0 ∪ box model S

def limitStage : Set World := ⋃ n : ℕ, step^[n] ∅

namespace Expected

def exampleType : Prop :=
  Infinite model.W ∧
  (∀ w : model.W, ∃ v, model.R w v) ∧
  (∀ (ρ : Env model) (S : Set World), den model body (update model ρ 0 S) = step S) ∧
  (∀ n : ℕ, none ∉ step^[n] (∅ : Set World) ∧
    ∀ p : Point, some p ∈ step^[n] (∅ : Set World) ↔ p.val.2 < n) ∧
  none ∉ limitStage ∧ none ∈ step limitStage ∧
  (∀ ρ : Env model, none ∈ den model (.mu 0 body) ρ)

end Expected
end PC2D1.FND04.MuLimit
