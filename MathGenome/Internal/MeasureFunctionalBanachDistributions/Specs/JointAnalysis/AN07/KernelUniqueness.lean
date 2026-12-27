import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D04_07

open TopologicalSpace P102.U4
namespace JointAnalysis.AN07.Expected

def kernelUniqueness : Prop :=
  ∀ (a b : ℕ) (U : Opens (Space a)) (V : Opens (Space b))
    (K L : DistributionSpace ℂ (productOpen U V)),
    (∀ (f : TestSpace ℂ U) (g : TestSpace ℂ V) (h : TestSpace ℂ (productOpen U V)),
      (∀ z, h z = f (splitCoords a b z).1 * g (splitCoords a b z).2) → K h = L h) →
    K = L

/-- Agreement with a local kernel on separately zero-extended factors. -/
def kernelRestriction : Prop :=
  ∀ (a b : ℕ) (U U' : Opens (Space a)) (V V' : Opens (Space b))
    (hu : U' ≤ U) (hv : V' ≤ V)
    (K : DistributionSpace ℂ (productOpen U V))
    (L : DistributionSpace ℂ (productOpen U' V')),
    (∀ (f : TestSpace ℂ U') (g : TestSpace ℂ V')
      (H : TestSpace ℂ (productOpen U V)) (h : TestSpace ℂ (productOpen U' V')),
      (∀ z, H z = zeroExtension ℂ hu f (splitCoords a b z).1 *
        zeroExtension ℂ hv g (splitCoords a b z).2) →
      (∀ z, h z = f (splitCoords a b z).1 * g (splitCoords a b z).2) →
      K H = L h) →
    restrictDistribution (show productOpen U' V' ≤ productOpen U V from
      fun _ hz => ⟨hu hz.1, hv hz.2⟩) K = L

end JointAnalysis.AN07.Expected
