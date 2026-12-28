import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Symmetric

open ExpandedFA.Unbounded
namespace FourVolumeAnalysis.AN09.PerturbationSpec

def katoRellich : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : Operator ℂ H H), SymmetricSpec.selfAdjoint A → SymmetricSpec.symmetric B →
    (h : A.domain ≤ B.domain) → ∀ a b : ℝ, 0 ≤ a → a < 1 → 0 ≤ b →
    (∀ x : A.domain, ‖B ⟨x, h x.prop⟩‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖) →
    SymmetricSpec.selfAdjoint (A + B) ∧ (A + B).domain = A.domain ∧
      ∀ D : Submodule ℂ H, GraphSpec.IsCore A D → GraphSpec.IsCore (A + B) D

def katoRellichCore : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : Operator ℂ H H) (D : Submodule ℂ H), SymmetricSpec.selfAdjoint A →
    GraphSpec.IsCore A D → (h : D ≤ B.domain) → SymmetricSpec.symmetric (B.domRestrict D) →
    ∀ a b : ℝ, 0 ≤ a → a < 1 → 0 ≤ b →
    (∀ x : (A.domRestrict D).domain,
      ‖B ⟨x, h x.prop.1⟩‖ ≤ a * ‖(A.domRestrict D) x‖ + b * ‖(x : H)‖) →
    SymmetricSpec.essentiallySelfAdjoint ((A + B).domRestrict D) ∧
      ((A + B).domRestrict D).closure = A + (B.domRestrict D).closure ∧
      ((A + B).domRestrict D).closure.domain = A.domain

end FourVolumeAnalysis.AN09.PerturbationSpec
