import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerPrincipalDensity

open TopologicalSpace
namespace JointExpansions.AN19.Bolker.PrincipalDensity.ProbeCritical
open Conversion

def Expected.stationary : Prop :=
  ∀ {l n r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
    (F : Family Y X r) (C : Set (Rel l n)) (m : ℝ),
    Hyp F C m → n ≤ l → ∀ z : E n × E n, z.1 ∈ X → z.2 ≠ 0 →
    ∀ (i j : Fin r) (w : Cross l n (F.N i) (F.N j)),
    (firstArg z.1 w ∈ (F.P i).Ω → secondArg w ∈ (F.P j).Ω →
      firstArg z.1 w ∈ phaseEssentialSupport (F.P i).a →
      secondArg w ∈ phaseEssentialSupport (F.P j).a →
      (fderiv ℝ (crossPhase (F.P i) (F.P j) z) w = 0 ↔ Matches F i j z w)) ∧
    (Matches F i j z w → w.2.1 = z.1 ∧ crossPhase (F.P i) (F.P j) z w = 0)

def Expected.windows : Prop :=
  ∀ {l n r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
    (F : Family Y X r) (C : Set (Rel l n)) (m : ℝ),
    Hyp F C m → n ≤ l → ∀ z : E n × E n, z.1 ∈ X → z.2 ≠ 0 →
    (∀ i j, IsCompact {w | Matches F i j z w}) ∧
    ∃ β : ∀ i j, Cross l n (F.N i) (F.N j) → ℝ, ∀ i j, Window F i j z (β i j)

end JointExpansions.AN19.Bolker.PrincipalDensity.ProbeCritical
