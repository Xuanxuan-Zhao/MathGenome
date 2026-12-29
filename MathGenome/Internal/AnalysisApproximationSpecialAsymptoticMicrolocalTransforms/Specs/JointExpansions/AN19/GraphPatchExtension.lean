import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FioLimits

noncomputable section
open TopologicalSpace
namespace JointExpansions.AN19.GraphPatchExtension
open FioLimits

/-- Tests are already functions on the ambient space with support inside U. -/
abbrev whole {n : ℕ} {U : Opens (E n)} (u : TestSpace U) :
    TestSpace (⊤ : Opens (E n)) :=
  ⟨u, u.contDiff, u.hasCompactSupport, Set.subset_univ _⟩

def Expected.extendPatch : Prop :=
  ∀ {n N : ℕ} {X Y : Opens (E n)}, 0 < N → ∀ P : Patch Y X N,
    ∃ Q : Patch (⊤ : Opens (E n)) (⊤ : Opens (E n)) N,
      Q.Ω = P.Ω ∧ Q.φ = P.φ ∧ Q.a = P.a ∧ Q.order = P.order ∧
      ∀ (T : FioLimits.Op Y X) (R : FioLimits.Op X Y),
        (∀ v u, pair v (T u) = phaseAction P.K u v) →
        (∀ v u, pair (R v) u = phaseAction P.K u v) →
        (∀ u w, phaseAction Q.K (whole u) w = pair w (whole (T u))) ∧
        (∀ v z, phaseAction Q.K z (whole v) = pair (whole (R v)) z)

end JointExpansions.AN19.GraphPatchExtension
