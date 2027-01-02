import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealSymbol

noncomputable section
namespace IndexGeometry.TOP05.EightCoefficientSpec
open RealSpec RealGluingSpec RealSymbolSpec BalancedSpec RealPencilSpec
open scoped Quaternion OnePoint

def pr₂ : Map (times antipodal eight.action) eight.action :=
  ⟨⟨Prod.snd, continuous_snd⟩, fun _ => rfl⟩

def result : Prop :=
  ∃ (c : reduced eight), ∃ a₁ a₂ a₃,
    Step balancedSphere b.val a₁ ∧ Step (smash balancedSphere) b.val a₂ ∧
    Step (smash (smash balancedSphere)) b.val a₃ ∧ Clutched (a₃ (a₂ (a₁ b))) ∧
    ∃ (f : Map (times antipodal eight.action) smashFour.action)
      (p : KR0 eight.action →+ KR0 (times antipodal eight.action))
      (q : KR0 smashFour.action →+ KR0 (times antipodal eight.action)),
      (∀ s : A, f.f (s, (∞ : OnePoint (ℍ × ℍ))) = smashFour.base.point) ∧
      (∀ (s : A) (x y : ℍ), f.f (s, (↑(x,y) : OnePoint (ℍ × ℍ))) =
        crushFour.f (finitePt (z x (s.val * y)))) ∧
      Pulls pr₂ p ∧ Pulls f q ∧ p c.val = q (a₃ (a₂ (a₁ b))).val

end IndexGeometry.TOP05.EightCoefficientSpec
