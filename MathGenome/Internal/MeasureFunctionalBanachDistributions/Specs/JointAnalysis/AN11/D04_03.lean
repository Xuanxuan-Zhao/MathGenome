import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Periodize
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.CutoffLift
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.TorusDecay

open TopologicalSpace P102.U4 ExpandedFA.PartIV.Periodic JointAnalysis.AN07
namespace JointAnalysis.AN11.LocalSpec
noncomputable section

abbrev Stage {d : ℕ} (K : Compacts (Space d)) := FixedSupport d ℂ K

def Expands {d : ℕ} {K H : Compacts (Space d)} {ι : Type}
    (φ : Stage K) (u : ι → Stage H) : Prop :=
  ∃ ψ : Stage H, (∀ x, ψ x = φ x) ∧ HasSum u ψ

def Factor {d : ℕ} {K H : Compacts (Space d)}
    (f : Lattice d → Stage H) (c : Lattice d → Stage K →ₗ[ℂ] ℂ) : Prop :=
  (∀ q : Seminorm ℂ (Stage H), Continuous q → ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧
    ∀ k, q (f k) ≤ C * (1 + frequencyNorm k)^m) ∧
  ∀ φ, Expands φ (fun k => c k φ • f k)

def statement : Prop :=
  ∀ {a b : ℕ} (Q : PeriodBox a) (R : PeriodBox b)
    (K : Compacts (Space a)) (L : Compacts (Space b)),
    (K : Set (Space a)) ⊆ Q.region → (L : Set (Space b)) ⊆ R.region →
  ∃ (H : Compacts (Space a)) (J : Compacts (Space b))
    (f : Lattice a → Stage H) (g : Lattice b → Stage J)
    (u : Lattice a → Stage K →ₗ[ℂ] ℂ) (v : Lattice b → Stage L →ₗ[ℂ] ℂ)
    (c : Lattice a × Lattice b → Stage (productCompact K L) →ₗ[ℂ] ℂ)
    (t : Lattice a × Lattice b → Stage (productCompact H J)),
    K ≤ H ∧ (H : Set (Space a)) ⊆ Q.region ∧ L ≤ J ∧ (J : Set (Space b)) ⊆ R.region ∧
    Factor f u ∧ Factor g v ∧
    (∀ p z, t p z = f p.1 (splitCoords a b z).1 * g p.2 (splitCoords a b z).2) ∧
    (∀ (x : Stage K) (y : Stage L) (φ : Stage (productCompact K L)),
      (∀ z, φ z = x (splitCoords a b z).1 * y (splitCoords a b z).2) →
      ∀ p, c p φ = u p.1 x * v p.2 y) ∧
    (∀ N : ℤ, ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ φ p,
      ‖c p φ‖ ≤ C * coordinateSupSeminorm ℂ (productCompact K L) m φ /
        (1 + frequencyNorm p.1 + frequencyNorm p.2)^N) ∧
    ∀ φ, Expands φ (fun p => c p φ • t p) ∧
      ∀ q : Seminorm ℂ (Stage (productCompact H J)), Continuous q →
        Summable (fun p => q (c p φ • t p))
end
end JointAnalysis.AN11.LocalSpec
