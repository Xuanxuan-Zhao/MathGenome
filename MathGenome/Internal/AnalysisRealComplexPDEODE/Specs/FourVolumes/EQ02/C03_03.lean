import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Survival

open Set D13Unified FourVolumes.EQ02
namespace Specs.FourVolumes.EQ02.C03_03
universe u v

def dependence : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (F : ParameterODE E P) (D : (ℝ × E) × P → E →L[ℝ] E)
    (B : (ℝ × E) × P → P →L[ℝ] E),
    ContinuousOn D F.domain →
    (∀ z ∈ F.domain, HasFDerivAt (fun x => F.eval z.1.1 x z.2) (D z) z.1.2) →
    ContinuousOn B F.domain →
    (∀ z ∈ F.domain, HasFDerivAt (F.eval z.1.1 z.1.2) (B z) z.2) →
    ContDiffOn ℝ 1 (fun z : ℝ × ((ℝ × E) × P) =>
      solutionValue F z.1 z.2.1.1 z.2.1.2 z.2.2) (solutionDomain F) ∧
    ∀ (s : ℝ) (ξ : E) (p : P), ((s,ξ),p) ∈ F.domain →
      let I := lifespan F s ξ p
      let g := fun t => ((t,F.solutionCurve s ξ p t),p)
      let Y := fun t => fderiv ℝ (timeMap F t s p) ξ
      let Z := fun t => fderiv ℝ (solutionValue F t s ξ) p
      Z s = 0 ∧
      (∀ t ∈ I,
        HasFDerivAt (solutionValue F t s ξ) (Z t) p ∧
        HasDerivAt Z ((D (g t)).comp (Z t) + B (g t)) t ∧
        HasDerivAt (fun r => solutionValue F r s ξ p) (F.eval t (g t).1.2 p) t ∧
        HasDerivAt (fun r => solutionValue F t r ξ p) (-(Y t (F.eval s ξ p))) s ∧
        ∃ U : ℝ → ℝ → E →L[ℝ] E,
          (∀ r ∈ uIcc s t, U r r = ContinuousLinearMap.id ℝ E ∧
            ∀ w ∈ I, HasDerivAt (fun v => U v r) ((D (g w)).comp (U w r)) w) ∧
          Z t = ∫ r in s..t, (U t r).comp (B (g r))) ∧
      ∀ (a : P → E) (L : P →L[ℝ] E), a p = ξ → HasFDerivAt a L p →
        HasFDerivAt (fun q => solutionValue F s s (a q) q) L p ∧
        ∀ t ∈ I, HasFDerivAt (fun q => solutionValue F t s (a q) q)
          ((Y t).comp L + Z t) p

def exampleTime : Prop :=
  ∀ ξ s t : ℝ,
    let x := fun u v => ξ + (u^2 - v^2)/2
    x s s = ξ ∧ HasDerivAt (fun r => x r s) t t ∧
    HasDerivAt (x t) (-s) s ∧ (0 < s → s < t → |-s| < |t|)

end Specs.FourVolumes.EQ02.C03_03
