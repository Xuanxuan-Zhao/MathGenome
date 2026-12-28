import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.PositivePeriods
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch22.DivisorSumConstraint

/-! AN04 §7.1. Orders and residues use punctured scalar germs. The quotient
and every representative condition use the original pair of periods. -/
namespace Specs.FourVolumeAnalysis.AN04.EllipticCounts
open Set _root_.D12Complex _root_.D12Complex.TorusSurface _root_.D12Complex.EllipticResidueSum

def residues : Prop :=
  ∀ a b : ℂ, LinearIndependent ℝ ![a, b] →
  ∀ F : ℂ → RiemannSphere, ScalarMeromorphicOn univ F → Periodic a b F →
    let f := scalarFinitePart F
    (∀ z, MeromorphicAt f z) ∧ Periodic a b f ∧
    (poleClasses a b f).Finite ∧
    (∃ s, CompletePoleRepresentatives a b f s) ∧
    ∀ s, CompletePoleRepresentatives a b f s → ∑ z ∈ s, Residue.residue f z = 0

def counts : Prop :=
  ∀ a b : ℂ, LinearIndependent ℝ ![a, b] →
  ∀ F : ℂ → RiemannSphere, ScalarMeromorphicOn univ F → Periodic a b F →
  (¬ ∃ c : ℂ, ∀ z, F z = sphereFinite c) →
  ∃ N : ℕ, 0 < N ∧ ∃ Z P : Torus a b →₀ ℕ,
    (∀ z : ℂ,
      meromorphicOrderAt (scalarFinitePart F) z ≠ ⊤ ∧
      Z (projection a b z) = (meromorphicOrderAt (scalarFinitePart F) z).untop₀.toNat ∧
      P (projection a b z) = (-(meromorphicOrderAt (scalarFinitePart F) z).untop₀).toNat) ∧
    Z.sum (fun _ n => n) = N ∧ P.sum (fun _ n => n) = N ∧
    ∀ c : ℂ, ∃ V : Torus a b →₀ ℕ,
      (∀ z : ℂ,
        meromorphicOrderAt (fun w => scalarFinitePart F w - c) z ≠ ⊤ ∧
        V (projection a b z) =
          (meromorphicOrderAt (fun w => scalarFinitePart F w - c) z).untop₀.toNat ∧
        (V (projection a b z) ≠ 0 ↔ F z = sphereFinite c)) ∧
      V.sum (fun _ n => n) = N

def sum_constraint : Prop :=
  ∀ a b : ℂ, LinearIndependent ℝ ![a, b] →
  ∀ F : ℂ → RiemannSphere, ScalarMeromorphicOn univ F → Periodic a b F →
  (¬ ∃ c : ℂ, ∀ z, F z = sphereFinite c) →
  ∀ A B : Multiset ℂ, DivisorSumConstraint.DivisorLists a b F A B →
    A.sum - B.sum ∈ lattice a b

end Specs.FourVolumeAnalysis.AN04.EllipticCounts
