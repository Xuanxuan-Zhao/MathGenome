import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Branches

noncomputable section
namespace FourVolumes.AN05.Expected

/-- Each intermediate image is spanned over the previous one by
bounded powers of the next coordinate, hence by successive monomials. -/
def finiteBase : Prop :=
  ∀ {n : ℕ} (P : Ideal (Rn n)) [P.IsPrime],
    ∃ (d : ℕ) (b : ProjectionBase P d),
      (P = ⊥ → d = n ∧ b.coords = LinearEquiv.refl ℂ _) ∧
      (∃ T : ℕ → Subring (ProjectionR P),
        T d = (projectionInclusion b).range ∧ T n = ⊤ ∧
        ∀ i : Fin n, d ≤ i.val → T i.val ≤ T (i.val+1) ∧ ∃ m : ℕ, 0 < m ∧
          projectionCoordinate b i ∈ T (i.val+1) ∧
          ∀ x ∈ T (i.val+1), ∃ c : ℕ → ProjectionR P,
            (∀ j, c j ∈ T i.val) ∧
            x = ∑ j ∈ Finset.range m, c j * projectionCoordinate b i ^ j) ∧
      (∀ i, (projectionInclusion b).IsIntegralElem (projectionCoordinate b i)) ∧
      ∃ ι : ProjectionK d →+* ProjectionL P, Function.Injective ι ∧
        (∀ x, ι (algebraMap (ProjectionA d) (ProjectionK d) x) =
          algebraMap (ProjectionR P) (ProjectionL P) (projectionInclusion b x)) ∧
        ∀ F : Subfield (ProjectionL P), (∀ x, ι x ∈ F) →
          (∀ i : Fin n, d ≤ i.val →
            algebraMap (ProjectionR P) (ProjectionL P) (projectionCoordinate b i) ∈ F) →
          F = ⊤

end FourVolumes.AN05.Expected
