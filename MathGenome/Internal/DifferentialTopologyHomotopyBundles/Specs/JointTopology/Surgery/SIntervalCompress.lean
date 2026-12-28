import Mathlib.Analysis.Calculus.ContDiff.Defs

open scoped ENat
namespace JointTopology.Surgery

def intervalCompressType : Prop :=
  ∀ (l c r h a b ε : ℝ), l < c → c ≤ r → r < h → 0 < a → a < b → 0 < ε →
    ∃ g j : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ ContDiff ℝ (⊤ : ℕ∞) j ∧
      ∀ t : ℝ, StrictMono (fun x => g (t,x)) ∧ StrictMono (fun x => j (t,x)) ∧
        g (t,c) = c ∧ j (t,c) = c ∧
        (∀ x, j (t,g (t,x)) = x) ∧ (∀ x, g (t,j (t,x)) = x) ∧
        (∀ x, b ≤ |t| ∨ x ≤ l ∨ h ≤ x → g (t,x) = x ∧ j (t,x) = x) ∧
        (∀ x, |t| ≤ a → c ≤ x → x ≤ r → g (t,x) < c + ε)

end JointTopology.Surgery
