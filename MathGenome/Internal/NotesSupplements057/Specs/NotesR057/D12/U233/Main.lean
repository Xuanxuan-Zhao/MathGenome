import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch21.SymmetricConverse

open D12Complex D12Complex.SymmetricCoefficientData Polynomial

/-- R057-D12-233. The polynomial equation retains all d factors with
multiplicity and has nonvanishing leading coefficient on every ordinary finite fiber. -/
def Specs.NotesR057.D12.U233.symmetricConverseType : Prop :=
  ∀ (E : Finset RiemannSphere) (d : ℕ) (B : RiemannSphere → Multiset ℂ),
    AnalyticMultiset E d B → (∀ p ∈ E, CyclicPowerGrowth B p) →
    ∃ (D : Polynomial ℂ) (Q : Polynomial (Polynomial ℂ)),
      D ≠ 0 ∧ Q ≠ 0 ∧ Q.coeff d = D ∧ Q.natDegree = d ∧
      ∀ a : ℂ, sphereFinite a ∉ E →
        D.eval a ≠ 0 ∧
        Q.map (evalRingHom a) =
          C (D.eval a) * ((B (sphereFinite a)).map (fun v => X - C v)).prod ∧
        (Q.map (evalRingHom a)).natDegree = d ∧
        ∀ v ∈ B (sphereFinite a), (Q.map (evalRingHom a)).eval v = 0
