import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C04_01

open D13Unified FourVolumes.EQ02 Filter
open scoped Matrix Matrix.Norms.Operator Topology

namespace Specs.FourVolumes.EQ02.FrameReduction

/-- The two injections given by e order the columns as known and supplementary.
Solutions are identified by equality on J. The last equivalence is quadrature
with arbitrary top initial data and a solution of the smaller system. -/
def reduction : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {m n : ℕ} (_ : m < n) (I : TimeInterval)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (X : Fin m → ℝ → Fin n → 𝕂),
    I.carrier.Nontrivial → ContinuousOn A I.carrier →
    (∀ i, HomogeneousSolution I A (X i)) →
    LinearIndependent 𝕂 (fun i (t : I.carrier) => X i t) →
    ∀ s ∈ I.carrier, ∃ (J : TimeInterval) (e : Fin m ⊕ Fin (n-m) ≃ Fin n)
      (H D B : ℝ → Matrix (Fin n) (Fin n) 𝕂),
    J.carrier ⊆ I.carrier ∧ J.carrier ∈ 𝓝[I.carrier] s ∧ J.carrier.Nontrivial ∧
    (∀ i t, (fun k => H t k (e (.inl i))) = X i t) ∧
    (∀ j t, (fun k => H t k (e (.inr j))) = (fun k => H s k (e (.inr j)))) ∧
    (∀ t ∈ J.carrier, IsUnit (H t)) ∧
    (∀ v, ContDiffOn ℝ 1 (fun t => H t *ᵥ v) J.carrier ∧
      ∀ t ∈ J.carrier, HasDerivWithinAt (fun r => H r *ᵥ v) (D t *ᵥ v) J.carrier t) ∧
    ContinuousOn B J.carrier ∧
    (∀ t ∈ J.carrier, B t = (H t)⁻¹ * (A t * H t - D t)) ∧
    (∀ t ∈ J.carrier, ∀ i k, B t k (e (.inl i)) = 0) ∧
    (∀ x y, Set.EqOn x (fun t => H t *ᵥ y t) J.carrier →
      (HomogeneousSolution J A x ↔ HomogeneousSolution J B y)) ∧
    (∀ x, HomogeneousSolution J A x →
      ∃ y, HomogeneousSolution J B y ∧ Set.EqOn x (fun t => H t *ᵥ y t) J.carrier ∧
        ∀ z, Set.EqOn x (fun t => H t *ᵥ z t) J.carrier → Set.EqOn z y J.carrier) ∧
    let l := fun i => e (.inl i)
    let r := fun i => e (.inr i)
    ∀ y : ℝ → Fin n → 𝕂, HomogeneousSolution J B y ↔
      HomogeneousSolution J (fun t => (B t).submatrix r r) (fun t => y t ∘ r) ∧
      ∀ t ∈ J.carrier, y t ∘ l = y s ∘ l +
        ∫ u in s..t, (B u).submatrix l r *ᵥ (y u ∘ r)

end Specs.FourVolumes.EQ02.FrameReduction
