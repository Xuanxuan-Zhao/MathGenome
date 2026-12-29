import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Grid

noncomputable section
open MeasureTheory
namespace JointExpansions.AN13.Grid

def haarFactor (e : Fin 2) (t : ℝ) : ℝ :=
  if e = 0 then (Set.Ico (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t
  else (Set.Ico (0 : ℝ) (1/2)).indicator (fun _ => (1 : ℝ)) t -
    (Set.Ico (1/2 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t

def haar {d : ℕ} (q : Cube d) (e : Bits d) (x : Point d) : ℝ :=
  Real.sqrt (2 ^ (q.level * d)) *
    ∏ i, haarFactor (e i) (2 ^ q.level * x i - (q.index i).val)

namespace Expected
def haarFactorType := Fin 2 → ℝ → ℝ
def haarType := {d : ℕ} → Cube d → Bits d → Point d → ℝ

def haarLocal : Prop := ∀ {d : ℕ} (q : Cube d) (e : Bits d),
  (∀ x, x ∉ box q → haar q e x = 0) ∧
  (∀ b, ∃ c, ∀ x ∈ box (child q b), haar q e x = c) ∧
  MemLp (haar q e) 2 volume ∧
  (e ≠ 0 → (∫ x, haar q e x) = 0)

def haarParent : Prop := ∀ {d : ℕ} (q : Cube d),
  haar q 0 = (box q).indicator (fun _ => Real.sqrt (2 ^ (q.level * d)))

/-- Gram matrix for the real-valued products, also their complex Gram matrix
under the real inclusion. -/
def haarGram : Prop := ∀ {d : ℕ} (q : Cube d) (e f : Bits d),
  (∫ x, haar q e x * haar q f x) = if e = f then 1 else 0

/-- Pointwise synthesis, including real and complex coefficients. -/
def haarExpansion : Prop := ∀ {d : ℕ} (q : Cube d)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Point d → E),
    (∀ x, x ∉ box q → g x = 0) →
    (∀ b, ∃ c, ∀ x ∈ box (child q b), g x = c) →
    ∃ a : Bits d → E, ∀ x, g x = ∑ e, haar q e x • a e

end Expected
end JointExpansions.AN13.Grid
