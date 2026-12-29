import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.Energies

noncomputable section
namespace JointExpansions.AN14.Painleve.EnergyRow

def CubicCancellation (e : EnergyRow) : Prop :=
  ∀ x y, e.regular x y → deriv (e.m x) y + 2 * A e.equation x y * e.m x y = 0

/-- The chart t=1/(y-k) covers precisely the sphere minus k, with infinity at t=0. -/
def Spec.energyVI : Prop :=
  ∀ (k : ℂ) (p : Parameters), CubicCancellation (.VI k) ∧
    ∃ (P : ℂ → ℂ → ℂ) (F G H : ℂ × ℂ → ℂ),
      (∀ x t, (VI k).admissibleBase x →
        AnalyticAt ℂ F (x,t) ∧ AnalyticAt ℂ G (x,t) ∧ AnalyticAt ℂ H (x,t)) ∧
      (∀ x y, (VI k).admissibleBase x → y ≠ k → P x y = F (x,1/(y-k))) ∧
      ∀ x y, (VI k).regular x y → (VI k).PrimitiveAt p P x y ∧
        (VI k).L x y = G (x,1/(y-k)) ∧ (VI k).J p P x y = H (x,1/(y-k))

def Spec.energyVIZero : Prop :=
  ∀ p : Parameters, CubicCancellation VI₀ ∧
    ∃ (U : Set (ℂ × ℂ)) (P : ℂ → ℂ → ℂ) (G H : ℂ × ℂ → ℂ),
      IsOpen U ∧ (∀ x, VI₀.admissibleBase x → (x,0) ∈ U ∧ P x 0 = 0) ∧
      (∀ z ∈ U, AnalyticAt ℂ (fun w : ℂ × ℂ => P w.1 w.2) z ∧
        AnalyticAt ℂ G z ∧ AnalyticAt ℂ H z) ∧
      ∀ x y, (x,y) ∈ U → VI₀.regular x y → VI₀.PrimitiveAt p P x y ∧
        VI₀.L x y = G (x,y) ∧ VI₀.J p P x y = H (x,y)

end JointExpansions.AN14.Painleve.EnergyRow
