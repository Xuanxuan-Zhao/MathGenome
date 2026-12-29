import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch21.SymmetricCoefficients

open D12Complex D12Complex.SymmetricCoefficientData

/-- R057-D12-233. Each signed symmetric coefficient has a reduced
representative whose denominator avoids every ordinary finite point. -/
def Specs.NotesR057.D12.U233.reducedCoefficientType : Prop :=
  ∀ (E : Finset RiemannSphere) (d : ℕ) (B : RiemannSphere → Multiset ℂ),
    AnalyticMultiset E d B → (∀ p ∈ E, CyclicPowerGrowth B p) →
    ∀ k : ℕ, k ≤ d → ∃ P R : Polynomial ℂ, IsCoprime P R ∧ R ≠ 0 ∧
      ∀ a : ℂ, sphereFinite a ∉ E →
        R.eval a ≠ 0 ∧ R.eval a * coefficient B k (sphereFinite a) = P.eval a
