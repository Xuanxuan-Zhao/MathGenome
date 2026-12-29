import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.DetectorConstruction

noncomputable section
open TopologicalSpace Filter Topology
namespace JointExpansions.AN19.CutoffRealization
variable {n : ℕ} {U : Opens (E n)}

def atoms (s : ℝ) (w : DistributionSpace U) : Set (Sym n) :=
  {a | ∃ (b c : TestSpace U) (γ : E n → ℂ) (D : Set (E n)),
    DetectorConstruction.Multiplier γ ∧
    (∀ x ∈ tsupport b, ∀ᶠ y in 𝓝 x, c y = 1) ∧
    IsOpen D ∧ Function.support γ ⊆ D ∧
    weightedSquareFiniteOn s (localizedFourier w c) D ∧
    a = fun z => b z.1 * γ z.2}

def Expected.realize : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} (s : ℝ) (w : DistributionSpace U)
    (a : Sym n), a ∈ AddSubmonoid.closure (atoms s w) →
    ∃ K : Kernel U, IsProperPsi 0 K ∧ HasLeftSymbol 0 K a ∧
      IsCompact (kernelSupport K) ∧ ∃ T, LocalMapping.DualAction K T ∧
      ∃ f : SobolevSpace n s, ∃ χ : TestSpace U, ∀ φ : TestSpace U,
        let v := P102.U4.coefficientTestProduct ⟨χ,χ.contDiff.contDiffOn⟩ φ
        T w φ = f.val (P102.U4.testToSchwartz n ℂ
          ⟨v,v.contDiff,v.hasCompactSupport,Set.subset_univ _⟩)

end JointExpansions.AN19.CutoffRealization
