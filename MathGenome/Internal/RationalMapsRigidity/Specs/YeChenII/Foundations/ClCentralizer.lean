import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Schwarz

noncomputable section

namespace YeChenII.ClCentralizerSpec

open Set Filter D12Complex
open scoped Topology

/-- The two nontrivial normal forms for fixed-point-free automorphisms.
The coordinate is a biholomorphism from the original domain to the upper half-plane. -/
def FixedPointFreeNormalForm (U : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ C Cinv, BiholomorphicPair U upperHalfPlane C Cinv ∧
    ((∃ a : ℝ, 0 < a ∧ a ≠ 1 ∧ EqOn (C ∘ f) (fun z => (a : ℂ) * C z) U) ∨
     (∃ b : ℝ, b ≠ 0 ∧ EqOn (C ∘ f) (fun z => C z + (b : ℂ)) U))

def halfPlaneAutomorphism_normalForm_type : Prop :=
  ∀ f, IsBiholomorphism upperHalfPlane upperHalfPlane f →
    ((¬ ∃ z ∈ upperHalfPlane, f z = z) ↔ FixedPointFreeNormalForm upperHalfPlane f)

def diskAutomorphism_normalForm_type : Prop :=
  ∀ f, IsBiholomorphism DiskSpec.unitDisk DiskSpec.unitDisk f →
    ((¬ ∃ z ∈ DiskSpec.unitDisk, f z = z) ↔ FixedPointFreeNormalForm DiskSpec.unitDisk f)

def halfPlane_dilation_centralizer_type : Prop :=
  ∀ (a : ℝ), 0 < a → a ≠ 1 → ∀ g,
    IsBiholomorphism upperHalfPlane upperHalfPlane g →
    (EqOn (fun z => g ((a : ℂ) * z)) (fun z => (a : ℂ) * g z) upperHalfPlane ↔
      ∃ s : ℝ, 0 < s ∧ EqOn g (fun z => (s : ℂ) * z) upperHalfPlane)

def halfPlane_translation_centralizer_type : Prop :=
  ∀ (b : ℝ), b ≠ 0 → ∀ g,
    IsBiholomorphism upperHalfPlane upperHalfPlane g →
    (EqOn (fun z => g (z + (b : ℂ))) (fun z => g z + (b : ℂ)) upperHalfPlane ↔
      ∃ t : ℝ, EqOn g (fun z => z + (t : ℂ)) upperHalfPlane)

def halfPlane_dilation_translation_distinct_type : Prop :=
  ∀ (a b : ℝ), 0 < a → a ≠ 1 → b ≠ 0 → ∀ g,
    IsBiholomorphism upperHalfPlane upperHalfPlane g →
    ¬ EqOn (fun z => g ((a : ℂ) * z)) (fun z => g z + (b : ℂ)) upperHalfPlane

def diskAutomorphism_common_centralizer_type : Prop :=
  ∀ f g h, IsBiholomorphism DiskSpec.unitDisk DiskSpec.unitDisk f →
    IsBiholomorphism DiskSpec.unitDisk DiskSpec.unitDisk g →
    IsBiholomorphism DiskSpec.unitDisk DiskSpec.unitDisk h →
    (¬ ∃ z ∈ DiskSpec.unitDisk, f z = z) →
    (¬ ∃ z ∈ DiskSpec.unitDisk, g z = z) →
    ¬ EqOn (f ∘ g) (g ∘ f) DiskSpec.unitDisk →
    EqOn (h ∘ f) (f ∘ h) DiskSpec.unitDisk →
    EqOn (h ∘ g) (g ∘ h) DiskSpec.unitDisk →
    EqOn h id DiskSpec.unitDisk

/-- Even pointwise convergence at a single point of the disk is impossible. -/
def diskAutomorphism_positive_powers_type : Prop :=
  ∀ f, IsBiholomorphism DiskSpec.unitDisk DiskSpec.unitDisk f →
    (¬ ∃ z ∈ DiskSpec.unitDisk, f z = z) →
    ∀ z ∈ DiskSpec.unitDisk, ∀ n : ℕ → ℕ, (∀ j, 0 < n j) →
      ¬ Tendsto (fun j => f^[n j] z) atTop (𝓝 z)

end YeChenII.ClCentralizerSpec
