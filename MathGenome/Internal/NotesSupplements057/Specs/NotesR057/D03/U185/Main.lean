import MathGenome.Internal.SingleVariableAnalysis.SingleVariableAnalysis.Ch17.AsymptoticScale

open Filter SingleVariableAnalysis
open scoped Topology

namespace NotesR057.D03.U185

noncomputable def φ (j : ℕ) : ℝ → ℝ := fun t =>
  if j = 0 then 1 else if j = 1 then t ^ 2 else t ^ (j + 3)

noncomputable def u (t : ℝ) := t ^ 2

noncomputable def spike (b x : ℝ) : ℝ := if x = b then 1 else 0

def scaleSpec : Prop :=
  IsScalarAsymptoticScale (𝓝[>] (0 : ℝ)) φ

def expansionSpec : Prop :=
  HasScalarAsymptoticExpansion (𝓝[>] (0 : ℝ)) φ (fun j => if j = 1 then 1 else 0) u

def obstructionSpec : Prop :=
  ∀ A B C : ℝ, ¬ ScalarLittleO (𝓝[>] (0 : ℝ))
    (fun t => t ^ 4 - (A + B * t ^ 2 + C * t ^ 5)) (fun t => t ^ 5)

def operationsSpec : Prop :=
  u * u = (fun t => t ^ 4) ∧ u ∘ u = (fun t => t ^ 4) ∧
  ∀ a : ℕ → ℝ, ¬ HasScalarExpansionThrough (𝓝[>] (0 : ℝ)) φ a (u * u) 2 ∧
    ¬ HasScalarExpansionThrough (𝓝[>] (0 : ℝ)) φ a (u ∘ u) 2

def centerSpec : Prop :=
  ∀ b : ℝ, (∀ m : ℕ, ScalarLittleO (𝓝[≠] (0 : ℝ))
    (fun z => spike b (b + z) - 0) (fun z => z ^ m)) ∧
    (fun _ : ℝ => spike b (b + 0)) = (fun _ => 1) ∧
    ¬ ScalarLittleO (𝓝[>] (0 : ℝ)) (fun _ => spike b (b + 0) - 0) (fun _ => 1)

end NotesR057.D03.U185
