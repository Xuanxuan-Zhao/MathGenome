import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.ClCentralizer

namespace YeChenII.HiHalfplaneSpec

open Set D12Complex

/-- An involution on a domain admitting an upper half-plane coordinate has an
interior fixed point. In particular this applies to nonidentity involutions. -/
def involution_has_fixedPoint_type : Prop :=
  ∀ (U : Set ℂ) (P Pinv : ℂ → ℂ), BiholomorphicPair U upperHalfPlane P Pinv →
    ∀ g, IsBiholomorphism U U g → EqOn (g ∘ g) id U →
      ∃ z ∈ U, g z = z

/-- In the coordinate in which the two fixed endpoints of the dilation are
zero and infinity, an automorphism reversing the dilation has this form. -/
def halfPlane_dilation_reverser_type : Prop :=
  ∀ (a : ℝ), 0 < a → a ≠ 1 → ∀ g, IsBiholomorphism upperHalfPlane upperHalfPlane g →
    EqOn (fun z => g ((a : ℂ) * z)) (fun z => ((a⁻¹ : ℝ) : ℂ) * g z) upperHalfPlane →
    ∃ s : ℝ, 0 < s ∧ EqOn g (fun z => -(s : ℂ) / z) upperHalfPlane

/-- A reversing involution forces the fixed-point-free map into the dilation
case, with the involution given by a negative reciprocal in the same chart. -/
def involution_reverser_normalForm_type : Prop :=
  ∀ (U : Set ℂ) (P Pinv : ℂ → ℂ), BiholomorphicPair U upperHalfPlane P Pinv →
    ∀ f finv g, BiholomorphicPair U U f finv → IsBiholomorphism U U g →
    (¬ ∃ z ∈ U, f z = z) → EqOn (g ∘ g) id U →
    EqOn (g ∘ (f ∘ g)) finv U →
    ∃ C Cinv, BiholomorphicPair U upperHalfPlane C Cinv ∧
      ∃ a s : ℝ, 0 < a ∧ a ≠ 1 ∧ 0 < s ∧
        EqOn (C ∘ f) (fun z => (a : ℂ) * C z) U ∧
        EqOn (C ∘ g) (fun z => -(s : ℂ) / C z) U

end YeChenII.HiHalfplaneSpec
