import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.GenT

namespace PC2D1.FND04.TheoryT.C04_02
open Judgment

/-- Parallel computations in a typed expression. Only the original
binder declarations and classifiers are used in the recursive premises.
Unchanged siblings use keep. Conversions allow any assigned term type. -/
inductive Step : Ctx → Expr → Expr → Option Expr → Prop where
  | keep {Γ t C} : T (has Γ t C) → Step Γ t t C
  | root {Γ h xs t u C} : Compute h xs t u C → T (valid Γ) →
      (∀ i : Fin xs.length, T (Arg.check Γ xs[i])) → Step Γ t u C
  | inside {Γ h xs ys t u C E} : Form h xs t C → Form h ys u E →
      T (valid Γ) → xs.length = ys.length →
      (∀ i : Fin xs.length, ∀ j : Fin ys.length, i.val = j.val →
        Step (xs[i].localCtx ++ Γ) xs[i].expr ys[j].expr xs[i].classifier) →
      Step Γ t u C
  | convert {Γ t u A B} : Step Γ t u (some A) → T (tyEq Γ A B) → Step Γ t u (some B)

def Preserved (Γ : Ctx) (t u : Expr) (C : Option Expr) : Prop :=
  T (has Γ t C) ∧ T (has Γ u C) ∧ T (equal Γ t u C)

namespace Expected
def generation := TheoryT.Expected.generationType
def computation : Prop := ∀ {Γ h xs t u C}, Compute h xs t u C → T (valid Γ) →
  (∀ i : Fin xs.length, T (Arg.check Γ xs[i])) → Preserved Γ t u C
def contextual : Prop := ∀ {Γ t u C}, Step Γ t u C → Preserved Γ t u C
end Expected
end PC2D1.FND04.TheoryT.C04_02
