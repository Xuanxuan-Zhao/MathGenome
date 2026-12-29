import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.Energies

noncomputable section
namespace JointExpansions.AN14.Painleve.EnergyRow.Spec

/-- In a sphere chart u, extend jointly in x and the chart coordinate.
The equality is imposed only on the original regular locus. -/
def entireInChart (e : EnergyRow) (u : ℂ → ℂ) (f : ℂ → ℂ → ℂ) : Prop :=
  ∃ F : ℂ × ℂ → ℂ, (∀ a, AnalyticAt ℂ F a) ∧
    ∀ x y, e.regular x y → F (x, u y) = f x y

def rowIVResult (e : EnergyRow) (u : ℂ → ℂ) : Prop :=
  (∀ x y, e.regular x y →
    deriv (e.m x) y + 2 * A e.equation x y * e.m x y = 0) ∧
  ∀ p : Parameters, ∃ P : ℂ → ℂ → ℂ,
    (∀ x y, e.regular x y → e.PrimitiveAt p P x y) ∧
    entireInChart e u P ∧ entireInChart e u e.L ∧ entireInChart e u (e.J p P)

/-- The full chart sends −1 to infinity and infinity to 0.
The last chart also uses coordinate 0 at infinity. -/
def energyIV : Prop :=
  rowIVResult .IV (fun y => 1/(y+1)) ∧
  rowIVResult .IV₀ id ∧
  rowIVResult .IVInf (fun y => 1/y)

end JointExpansions.AN14.Painleve.EnergyRow.Spec
