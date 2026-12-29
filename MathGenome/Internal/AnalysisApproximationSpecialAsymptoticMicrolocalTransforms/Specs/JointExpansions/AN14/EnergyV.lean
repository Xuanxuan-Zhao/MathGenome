import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.Energies

noncomputable section
namespace JointExpansions.AN14.Painleve.EnergyRow

def VAnalytic (f : ℂ → ℂ → ℂ) (x y : ℂ) : Prop :=
  AnalyticAt ℂ (fun z : ℂ × ℂ => f z.1 z.2) (x,y)

/-- Finite chart, with the indicated excluded denominator root. -/
def VFinite (e : EnergyRow) (p : Parameters) (root : ℂ)
    (P l j : ℂ → ℂ → ℂ) : Prop :=
  (∀ x y, e.regular x y →
    HasDerivAt (e.m x) (-2 * A e.equation x y * e.m x y) y ∧
    e.PrimitiveAt p P x y ∧ e.L x y = l x y ∧ e.J p P x y = j x y) ∧
  ∀ x y, x ≠ 0 → y ≠ root →
    VAnalytic P x y ∧ VAnalytic l x y ∧ VAnalytic j x y

/-- The reciprocal chart agrees with the extended finite chart on the overlap. -/
def VInfinity (f : ℂ → ℂ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ → ℂ, (∀ x u, x ≠ 0 → u ≠ -1 → VAnalytic g x u) ∧
    ∀ x u, x ≠ 0 → u ≠ -1 → u ≠ 0 → g x u = f x u⁻¹

def Spec.energyV : Prop :=
  ∀ p : Parameters,
    (∃ P l j, VFinite .V p (-1) P l j ∧ VInfinity P ∧ VInfinity l ∧ VInfinity j) ∧
    (∃ P l j, VFinite .V₀ p 1 P l j) ∧
    (∃ P l j, VFinite .V₁ p 0 P l j)

end JointExpansions.AN14.Painleve.EnergyRow
