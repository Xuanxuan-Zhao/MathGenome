import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SphericalGaussCodazzi

noncomputable section
namespace A056.SmoothLink

def SimonsIdentities : Prop :=
  ∀ {m : ℕ} {S : Set (E (m+1))} {T : E (m+1) → Submodule ℝ (E (m+1))}
    {ν : E (m+1) → E (m+1)}, IsLink S T → LinkNormal S T ν →
    let h := secondForm S T ν
    let q := fun y => tensorNorm T h y ^ 2
    (∀ y ∈ S, ∑ i, h y ![frame T y i, frame T y i] = 0) →
    ∀ x ∈ S,
    (∀ (b : OrthonormalBasis (Fin (m-1)) ℝ (T x)) (l : Fin (m-1) → ℝ),
      (∀ i, shape S T ν x (b i) = l i • (b i : E (m+1))) →
      ∀ i, laplacian S T h x ![b i,b i] =
        ∑ k ∈ Finset.univ.erase i, (l i - l k) * (1 + l k * l i) ∧
        (∑ k ∈ Finset.univ.erase i, (l i - l k) * (1 + l k * l i)) =
          ((m : ℝ) - 1 - q x) * l i) ∧
    (1/2 : ℝ) * scalarLaplacian S T q x =
      tensorNorm T (covariant S T h) x ^ 2 + ((m : ℝ) - 1) * q x - q x ^ 2

end A056.SmoothLink
