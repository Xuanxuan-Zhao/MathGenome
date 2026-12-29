import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C02_RESULTANT

open Filter Topology Metric Polynomial
namespace FourVolumes.AN05.Expected

def hypersurfaceProjection : Prop :=
  ∀ {n : ℕ} {a : Cn (n+1)} (f : germRing a) (F : Cn (n+1) → ℂ),
    (F : Germ (𝓝 a) ℂ) = f.val → f ≠ 0 → F a = 0 →
    ∀ Ω ∈ 𝓝 a,
    ∃ (L : Cn (n+1) ≃L[ℂ] Cn (n+1)) (s r : ℝ) (d : ℕ)
      (P : (Rn n)[X]) (h : Distinguished P d)
      (p : (Cn n → ℂ)[X]) (D : Cn n → ℂ),
      let B := ball (0 : Cn n) s
      let Z := fun z : Cn n => {w : ℂ | ‖w‖ < r ∧ F (a + L (Fin.snoc z w)) = 0}
      0 < s ∧ 0 < r ∧ 1 ≤ d ∧ PolynomialRep P p ∧
      (∀ z ∈ B, ∀ w : ℂ, ‖w‖ < r → a + L (Fin.snoc z w) ∈ Ω) ∧
      (∀ j, HolomorphicOn (p.coeff j) B) ∧ HolomorphicOn D B ∧
      (D : Germ (𝓝 (0 : Cn n)) ℂ) = (mulDet h.1 P.derivative).val ∧
      (∀ z ∈ B, (fiberPoly p z).Monic ∧ (fiberPoly p z).natDegree = d ∧
        Z z = {w | (fiberPoly p z).IsRoot w} ∧ (Z z).Finite ∧ (Z z).Nonempty ∧
        (D z = 0 ↔ ∃ w, 1 < (fiberPoly p z).rootMultiplicity w)) ∧
      (∀ K ⊆ B, IsCompact K → IsCompact {x : Cn n × ℂ | x.1 ∈ K ∧ x.2 ∈ Z x.1}) ∧
      (∀ z ∈ B, D z ≠ 0 → ∃ V ⊆ B, IsOpen V ∧ z ∈ V ∧
        ∃ g : Fin d → Cn n → ℂ, (∀ i, HolomorphicOn (g i) V) ∧
          ∀ y ∈ V, Function.Injective (fun i => g i y) ∧ Z y = Set.range (fun i => g i y)) ∧
      ((Ideal.span {f}).IsRadical → mulDet h.1 P.derivative ≠ 0)

end FourVolumes.AN05.Expected
