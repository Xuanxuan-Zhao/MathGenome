import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C09.PathsLength

/-! R057-D04-117. Length under continuous bijections of closed intervals. -/
open Set
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C09.PathsLength.Model
namespace Specs.NotesR057.D04.U117

def length_reparametrizeType : Prop :=
  ∀ {n : ℕ} (γ : ℝ → E n) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (h : ℝ → ℝ)
    (hc : ContinuousOn h (Icc c d)) (hb : BijOn h (Icc c d) (Icc a b)),
    length (γ ∘ h) c d = length γ a b

def singleton_lengthsType : Prop :=
  ∀ {n : ℕ} (γ : ℝ → E n) (a c : ℝ) (h : ℝ → ℝ),
    length (γ ∘ h) c c = 0 ∧ length γ a a = 0

def cubic_reparametrizeType : Prop :=
  ∀ {n : ℕ} (γ : ℝ → E n),
    let h := fun t : ℝ => t ^ 3
    ContinuousOn h (Icc (-1) 1) ∧ BijOn h (Icc (-1) 1) (Icc (-1) 1) ∧
      HasDerivAt h 0 0 ∧ length (γ ∘ h) (-1) 1 = length γ (-1) 1

end Specs.NotesR057.D04.U117
