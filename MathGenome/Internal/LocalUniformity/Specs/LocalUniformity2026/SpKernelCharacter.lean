import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpKernel

open Filter

namespace LocalUniformity.SpKernelCharacterSpec

open SpInvariantSpec SpInterpolateSpec SpGapsSpec SpKernelSpec

universe w u v

noncomputable section

variable {ι : Type w} {R : RootData.{w,u,v} ι}

/-- Bounds for the reference direction and the two quantities in the group
character test, in the original ambient coordinates. -/
def ReferenceBounds (l : Filter ι) (A : DescentData R) (U : ι → ℝ)
    (b H : ℕ) : Prop :=
  ∀ᶠ i in l, ∀ e₀ : ↥(A.retained i),
    ‖(R.basis i).basis.equivFun (W A U i e₀)‖ ≤ R.scale i ^ H ∧
    ∀ e : ↥(A.retained i),
      let g := SpCommutatorSpec.discrepancy A U i e₀ e
      ‖ChartSpec.logCoords (R.basis i).basis g‖ +
        ‖(R.basis i).basis.equivFun ⁅W A U i e₀, (R.group i).log g⁆‖ ≤ logScale R i ^ b

/-- The centre of the current Lie algebra and its actual exponential subgroup. -/
def CentralPayload (A : DescentData R) (U : ι → ℝ) (i : ι) (e₀ : ↥(A.retained i))
    (b H : ℕ) : Prop :=
  ∃ (Z : (R.group i).Algebra) (GZ : Subgroup (R.group i).G),
    Z ∈ {x | (R.group i).exp x ∈ A.subgroup i ∧
      ∀ y, (R.group i).exp y ∈ A.subgroup i → ⁅x, y⁆ = 0} ∧
    (GZ : Set (R.group i).G) = (R.group i).exp ''
      {x | (R.group i).exp x ∈ A.subgroup i ∧
        ∀ y, (R.group i).exp y ∈ A.subgroup i → ⁅x, y⁆ = 0} ∧
    (R.basis i).subgroupHeightAtMost GZ (logScale R i ^ b) ∧
    (∀ x y : GZ, x * y = y * x) ∧
    ‖(R.basis i).basis.equivFun (W A U i e₀ - Z)‖ ≤ logScale R i ^ b ∧
    ‖(R.basis i).basis.equivFun ((R.scale i / U i) • Z)‖ ≤ R.scale i ^ H

/-- The character on the current Lie algebra, expressed by an ambient linear
form, with its rational normalized lift and actual exponential kernel. -/
def KernelPayload (A : DescentData R) (U : ι → ℝ) (i : ι) (e₀ : ↥(A.retained i))
    (b : ℕ) (K₁ K₂ : ℝ) : Prop :=
  ∃ (χ : (R.group i).Algebra →ₗ[ℝ] ℝ) (r₁ : (R.group i).Algebra)
    (Gχ : Subgroup (R.group i).G),
    (∀ m, RationalEntryHeightAtMost (χ ((R.basis i).basis m)) (logScale R i ^ b)) ∧
    (R.group i).exp r₁ ∈ A.subgroup i ∧ χ r₁ = 1 ∧
    (∀ m, RationalEntryHeightAtMost ((R.basis i).basis.repr r₁ m) (logScale R i ^ b)) ∧
    (∀ x y, (R.group i).exp x ∈ A.subgroup i → (R.group i).exp y ∈ A.subgroup i →
      χ ⁅x, y⁆ = 0) ∧
    (∀ γ ∈ intersectionLattice A i, ∃ n : ℤ, χ ((R.group i).log γ) = (n : ℝ)) ∧
    (Gχ : Set (R.group i).G) = (R.group i).exp ''
      {x | (R.group i).exp x ∈ A.subgroup i ∧ χ x = 0} ∧
    (∀ g, g ∈ Gχ ↔ g ∈ A.subgroup i ∧ χ ((R.group i).log g) = 0) ∧
    (R.basis i).subgroupHeightAtMost Gχ (logScale R i ^ b) ∧
    (∃ d, HasLieDimension R i (A.subgroup i) (d + 1) ∧ HasLieDimension R i Gχ d) ∧
    |χ (W A U i e₀)| ≤ K₁ * (U i / R.radius i) ∧
    ∀ e : ↥(A.retained i),
      |χ ((R.group i).log (SpCommutatorSpec.discrepancy A U i e₀ e))| ≤
        K₂ * Real.sqrt (Real.log (logScale R i))

/-- Choose a reference before partitioning the filter. Both branches use that
same reference, and the constants do not depend on the family or stratum. -/
def kernelCharacterStatement : Prop :=
  ∀ (d k : ℕ), ∃ C : ℕ, 0 < C ∧
    ∀ (D b H : ℕ) (Δ K : ℝ), 1 ≤ D → 0 < Δ → Δ ≤ WidthSpec.delta → 1 ≤ K →
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
    ∀ {ι : Type w} (l : Filter ι) (R : RootData.{w,u,v} ι) (A : DescentData R) (U : ι → ℝ),
      R.dimension = d → R.filtrationDegree = k →
      IsDescentState l R A →
      SpScaleSpec.GramRequirement l D Δ (logScale R) R.primeScale →
      (∀ᶠ i in l,
        IsCharacterTestList D K (R.scale i) (R.primeScale i) (R.radius i) (R.positions i)
          (A.center i) (A.sign i) (U i) (A.retained i) ∧
        (∃ e, HasLieDimension R i (A.subgroup i) (e + 1)) ∧
        (R.basis i).structureConstantsHeightAtMost (logScale R i ^ b) ∧
        (R.basis i).subgroupHeightAtMost (A.subgroup i) (logScale R i ^ b)) →
      ReferenceBounds l A U b H →
      let b' := C * (1 + b + SpScaleSpec.a0 D + SpScaleSpec.A1 D)
      let H' := C * (1 + H)
      ∃ I : Set ι, ∃ ref : (i : ι) → Option ↥(A.retained i),
        (∀ᶠ i in l ⊓ 𝓟 I, ∃ e₀, ref i = some e₀ ∧ CentralPayload A U i e₀ b' H') ∧
        (∀ᶠ i in l ⊓ 𝓟 Iᶜ, ∃ e₀, ref i = some e₀ ∧ KernelPayload A U i e₀ b' K₁ K₂)

end

end LocalUniformity.SpKernelCharacterSpec
