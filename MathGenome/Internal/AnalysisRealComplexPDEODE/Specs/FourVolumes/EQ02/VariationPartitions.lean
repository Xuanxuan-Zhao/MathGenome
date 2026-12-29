import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.SmoothData
import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch06.HigherVariations
import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch01.Autonomization

noncomputable section
open D13Unified D13Unified.Ch06.HigherVariations
open scoped ContDiff
namespace FourVolumes.EQ02.VariationSpec
universe u v
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def term (g b : ℝ → X → X) (t : ℝ) (x : X) {j : ℕ}
    (v : Fin j → X) (c : OrderedFinpartition j) : X :=
  iteratedFDeriv ℝ c.length (b t) (g t x)
    (fun i => iteratedFDeriv ℝ (c.partSize i) (g t) x (v ∘ c.emb i))

/-- The same equation on the state slice and on the full data slice. -/
def Law (G : AutonomousODE Z) (z : Z) (L : X → Z)
    (g b : ℝ → X → X) (s t : ℝ) (x : X) (j : ℕ) (hj : 0 < j) : Prop :=
  (2 ≤ j → iteratedFDeriv ℝ j (g s) x = 0) ∧
  ∀ v : Fin j → X,
    H G j (t-s) z (L ∘ v) = L (iteratedFDeriv ℝ j (g t) x v) ∧
    (∀ c, partitionTerm G c (t-s) z (L ∘ v) = L (term g b t x v c)) ∧
    term g b t x v (oneBlock j hj) =
      fderiv ℝ (b t) (g t x) (iteratedFDeriv ℝ j (g t) x v) ∧
    HasDerivAt (fun r => iteratedFDeriv ℝ j (g r) x v)
      (∑ c, term g b t x v c) t

def equations : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (F : ParameterODE E P) (k : ℕ∞ω),
    ContDiffOn ℝ k (fun z => F.eval z.1.1 z.1.2 z.2) F.domain →
    ∀ (j : ℕ) (hj : 0 < j), (j : ℕ∞ω) ≤ k →
    ∀ (s t : ℝ) (ξ : E) (p : P), (t,((s,ξ),p)) ∈ solutionDomain F →
    Law F.autonomize ((s,ξ),p) (fun v => ((0,v),0))
      (fun r y => solutionValue F r s y p) (fun r y => F.eval r y p) s t ξ j hj ∧
    Law F.autonomize ((s,ξ),p) (fun v : E × P => ((0,v.1),v.2))
      (fun r y => (solutionValue F r s y.1 y.2,y.2))
      (fun r y => (F.eval r y.1 y.2,0)) s t (ξ,p) j hj

end FourVolumes.EQ02.VariationSpec
