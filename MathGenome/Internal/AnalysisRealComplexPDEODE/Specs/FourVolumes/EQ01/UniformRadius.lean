import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Series

noncomputable section
open FourVolumes.EQ01.Series.Spec
namespace FourVolumes.EQ01.UniformRadius.Spec

abbrev Point (d : ℕ) := Option (Fin d) → ℂ
abbrev Plane (d : ℕ) := Fin d → ℂ
variable {d N : ℕ} {q : Fin N → ℕ}

def atTime (a : ℂ) (x : Plane d) : Point d := fun i => i.elim a x

/-- Sup norm balls are equal-radius polydiscs. For arbitrary fixed polyradii
one may take any positive common lower bound for the finitely many radii. -/
def uniformType : Prop :=
  ∀ {d N : ℕ} (q : Fin N → ℕ), (∀ j, 0 < q j) →
  ∀ (R M : ℝ), 0 < R →
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
    ∀ (a : ℂ) (A : Fin N → MixedJet d q → Point d → ℂ)
      (f : Fin N → Point d → ℂ) (g : MixedData d q ℂ),
    (∀ i j, AnalyticOnNhd ℂ (A i j) (Metric.ball (atTime a 0) R)) →
    (∀ i j y, y ∈ Metric.ball (atTime a 0) R → ‖A i j y‖ ≤ M) →
    (∀ i, AnalyticOnNhd ℂ (f i) (Metric.ball (atTime a 0) R)) →
    (∀ i l, AnalyticOnNhd ℂ (g i l) (Metric.ball 0 R)) →
    ∃ u : Point d → Fin N → ℂ, AnalyticOnNhd ℂ u (Metric.ball (atTime a 0) r) ∧
      (∀ x ∈ Metric.ball (0 : Plane d) r, ∀ j (l : Fin (q j)),
        (partialAt none)^[l.val] (fun z => u z j) (atTime a x) = g j l x) ∧
      ∀ y ∈ Metric.ball (atTime a 0) r, ∀ i,
        (partialAt none)^[q i] (fun z => u z i) y =
          f i y + ∑ j : MixedJet d q, A i j y *
            mixedPartial (jetIndex j) (fun z => u z j.1) y

end FourVolumes.EQ01.UniformRadius.Spec
