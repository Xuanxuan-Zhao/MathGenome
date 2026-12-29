import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerPrincipalDensity

open TopologicalSpace Filter Topology
namespace JointExpansions.AN19.Bolker.PrincipalDensity.ProbeTails

def Expected.localize : Prop :=
  ∀ {l n r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
    (F : Family Y X r) (C : Set (Rel l n)) (m : ℝ),
    Hyp F C m → n ≤ l → ∀ z : E n × E n, z.1 ∈ X → z.2 ≠ 0 →
    let μ := 2*m + ((l : ℝ)-n)/2
    ∃ β : ∀ i j, Cross l n (F.N i) (F.N j) → ℝ,
      (∀ i j, Window F i j z (β i j)) ∧
      ∃ V ∈ 𝓝 z.1, ∀ u : TestSpace X, (∀ᶠ y in 𝓝 z.1, u y = 1) →
        tsupport u ⊆ V → ∃ χ : ∀ j, E (F.N j) → ℂ, (∀ j, FrequencyCutoff (χ j)) ∧
        Tendsto (fun p : ℝ × ℝ => cutResponse F χ μ z.1 z.2 u p - coreSum F z u β p.1)
          (atTop.curry (𝓝[>] 0)) (𝓝 0)

end JointExpansions.AN19.Bolker.PrincipalDensity.ProbeTails
