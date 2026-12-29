import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U059.Objects

/-! R057-P2-01-059. Distributional characterization on arbitrary open sets. -/
open MeasureTheory P201 P201Specs.Dirichlet
open scoped ENNReal Matrix.Norms.Elementwise
namespace Specs.NotesR057.P201.U059

def flux_component_memLp : Prop :=
  ∀ {n : ℕ} (Ω : Domain n) (A : MatrixField n), MemLp A ∞ (domainMeasure Ω) →
  ∀ (u : Vℂ Ω) (i : Fin n),
    MemLp (fun x => ∑ j, (A x i j : ℂ) * hFirstDerivative u.val j x) 2 (domainMeasure Ω)

def distribution_iff_components : Prop :=
  ∀ {n : ℕ} (Ω : Domain n) (A : MatrixField n), MemLp A ∞ (domainMeasure Ω) →
  ∀ (u : Vℂ Ω) (f : Hℂ Ω),
    negativeDivergenceC Ω A u = regularDistribution Ω f ↔
      negativeDivergenceDistribution Ω (fun x => WithLp.toLp 2
        (fun i => ∑ j, A x i j * hFirstDerivative (reV Ω u).val j x)) =
          regularDistribution Ω (reH Ω f) ∧
      negativeDivergenceDistribution Ω (fun x => WithLp.toLp 2
        (fun i => ∑ j, A x i j * hFirstDerivative (imV Ω u).val j x)) =
          regularDistribution Ω (imH Ω f)

def distribution_iff_solves : Prop :=
  ∀ {n : ℕ} (Ω : Domain n) (A : MatrixField n), MemLp A ∞ (domainMeasure Ω) →
  ∀ (u : Vℂ Ω) (f : Hℂ Ω),
    negativeDivergenceC Ω A u = regularDistribution Ω f ↔
      Solves Ω A (pivot Ω (reH Ω f)) (reV Ω u).val ∧
      Solves Ω A (pivot Ω (imH Ω f)) (imV Ω u).val

end Specs.NotesR057.P201.U059
