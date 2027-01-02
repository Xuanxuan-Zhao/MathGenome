import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedThomContinuity

noncomputable section
namespace IndexGeometry.TOP05.OrientedThomFiltrationSpec
open ThomSpectra ThomLevels ThomHomologySpec OrientedThomContinuitySpec
open scoped TensorProduct

def calculation : Prop :=
  ∀ (A : Utower) (t : Tables A) (i : ℕ) (hi : 0 < i)
    (U : Homology.Theory.{0}), ContinuousPlus U →
    ∀ (V : ℤ → Type) [∀ n, AddCommGroup (V n)] (a : Plus (T A i))
      (l : ∀ n, U.H (shift i n) (obj a) →+ V n), ReducedComparison A i U V l →
    ∀ (C : ℤ → ℕ → Type) [∀ n k, AddCommGroup (C n k)]
      (p : Plus pointSpace),
      (∀ n k, Nonempty (C n k ≃+ U.H (shift i n - deg i k) (obj p))) →
    ∀ u : ∀ n k, ThomHomologySpec.Mono i k → C n k →+ V n,
      (∀ n k j, GeometricColumn A i k U V l n (C n k) (u n k j) (t i k hi j)) →
    ∀ n, ∃ F : ℕ → AddSubgroup (V n),
      Monotone F ∧ F 0 = ⊥ ∧ (∀ y, ∃ k, y ∈ F k) ∧
      ∃ q : ∀ k, F (k+1) →+ ThomHomologySpec.B A i k ⊗[ℤ] C n k,
        (∀ k (y : F (k+1)), q k y = 0 ↔ y.val ∈ F k) ∧
        ∀ k j, ∃ h : ∀ x, u n k j x ∈ F (k+1),
          ∃ e : C n k ≃+ C n k, ∀ x, q k ⟨u n k j x,h x⟩ = t i k hi j ⊗ₜ[ℤ] e x

end IndexGeometry.TOP05.OrientedThomFiltrationSpec
