import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpCommutator
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CharacterGroup

open Filter
open scoped BigOperators ContDiff

namespace LocalUniformity.SpKernelSpec

open SpInvariantSpec SpInterpolateSpec SpGapsSpec

universe w u v

noncomputable section

variable {ι : Type w} {R : RootData.{w,u,v} ι}

def logScale (R : RootData.{w,u,v} ι) (i : ι) : ℝ := Real.log (R.scale i)

/-- The current subgroup dimension, using its exponential Lie algebra. -/
def HasLieDimension (R : RootData.{w,u,v} ι) (i : ι)
    (H : Subgroup (R.group i).G) (d : ℕ) : Prop :=
  ∃ V : LieSubalgebra ℝ (R.group i).Algebra,
    (H : Set (R.group i).G) = (R.group i).exp '' (V : Set (R.group i).Algebra) ∧
    Module.finrank ℝ V = d

/-- Quantitative version of control, with one exponent for each fixed derivative order. -/
def ControlledWith (l : Filter ι) (R : RootData.{w,u,v} ι) (b : ℕ → ℕ)
    {J : ι → Type*} (f : (i : ι) → J i → ℝ → (R.group i).G) : Prop :=
  ∀ (C : ℝ), 0 < C → ∀ j : ℕ, ∀ᶠ i in l,
    ∀ a : J i, ∀ t ∈ window R i C, ∀ m : Fin R.dimension,
      let F := fun s => ChartSpec.logCoords (R.basis i).basis (f i a s) m
      ContDiffAt ℝ j F t ∧ |iteratedDeriv j F t| ≤ logScale R i ^ b j

def LogPolynomialWith (l : Filter ι) (R : RootData.{w,u,v} ι) (m H : ℕ)
    (g : (i : ι) → ℝ → (R.group i).G) : Prop :=
  ∀ᶠ i in l, ∃ X : Fin (m + 1) → (R.group i).Algebra,
    (∀ j, ‖(R.basis i).basis.equivFun (X j)‖ ≤ R.scale i ^ H) ∧
    ∀ t, (R.group i).log (g i t) = ∑ j : Fin (m + 1), t ^ (j : ℕ) • X j

/-- Quantitative data at a single step. The exponents for lower jets and the
rational data are included in the order (j) budget when (b) is monotone. -/
def StateBounds (l : Filter ι) (R : RootData.{w,u,v} ι) (A : DescentData R)
    (b : ℕ → ℕ) (m H : ℕ) : Prop :=
  LogPolynomialWith l R m H A.g ∧
  ControlledWith l R b A.factor ∧
  ControlledWith l R b (fun i (e : ↥(A.retained i)) => A.error i e) ∧
  ∀ᶠ i in l,
    (R.basis i).structureConstantsHeightAtMost (logScale R i ^ b 0) ∧
    (R.basis i).subgroupHeightAtMost (A.subgroup i) (logScale R i ^ b 0) ∧
    ‖ChartSpec.logCoords (R.basis i).basis (A.g i (R.root i))‖ ≤ logScale R i ^ b 0

def CentralOutcome (l : Filter ι) (R : RootData.{w,u,v} ι) (A : DescentData R)
    (U : ι → ℝ) (b : ℕ → ℕ) (H : ℕ) : Prop :=
  ∃ (V : (i : ι) → (R.group i).Algebra)
    (Zgroup : (i : ι) → Subgroup (R.group i).G)
    (L : (i : ι) → ℝ → (R.group i).G),
    ControlledWith l R b (fun i (_ : Unit) => L i) ∧
    (∀ᶠ i in l,
      (R.basis i).subgroupHeightAtMost (Zgroup i) (logScale R i ^ b 0) ∧
      (∀ x y : Zgroup i, x * y = y * x) ∧
      (∀ t : ℝ, (R.group i).exp (t • V i) ∈ Zgroup i) ∧
      ‖(R.basis i).basis.equivFun (V i)‖ ≤ R.scale i ^ H ∧
      ∃ (e₀ : ↥(A.retained i)) (Z : (R.group i).Algebra),
        (∀ x : (R.group i).Algebra, (R.group i).exp x ∈ A.subgroup i → ⁅Z, x⁆ = 0) ∧
        ‖(R.basis i).basis.equivFun (W A U i e₀ - Z)‖ ≤ logScale R i ^ b 0 ∧
        V i = (R.scale i / U i) • Z) ∧
    ∀ C : ℝ, 0 < C → ∀ᶠ i in l, ∀ t ∈ window R i C,
      R.trajectory i t = L i t * (R.group i).exp (Real.log (t / R.root i) • V i)

/-- The selected records form one fibre of the integer character values;
the new state uses the same root data, including the labelled positions. -/
def KernelOutcome (l : Filter ι) (R : RootData.{w,u,v} ι) (A : DescentData R)
    (U : ι → ℝ) (b : ℕ → ℕ) (m H : ℕ) (ρ K₁ K₂ : ℝ) : Prop :=
  ∃ (B : DescentData R) (χ : (i : ι) → (R.group i).Algebra →ₗ[ℝ] ℝ)
    (r₁ : (i : ι) → (R.group i).Algebra),
    let a := fun i t => (R.group i).exp (χ i ((R.group i).log (A.g i t)) • r₁ i)
    IsDescentState l R B ∧ StateBounds l R B b m H ∧
    ControlledWith l R b (fun i (_ : Unit) => a i) ∧ LogPolynomialWith l R m H a ∧
    ∀ᶠ i in l,
      B.retained i ⊆ A.retained i ∧ B.sign i = A.sign i ∧
      ρ * (A.retained i).card ≤
        (B.retained i).card * (1 + Real.sqrt (Real.log (logScale R i))) ∧
      (R.group i).exp (r₁ i) ∈ A.subgroup i ∧ χ i (r₁ i) = 1 ∧
      (∀ j, RationalEntryHeightAtMost ((R.basis i).basis.repr (r₁ i) j)
        (logScale R i ^ b 0)) ∧
      (∀ x y : (R.group i).Algebra,
        (R.group i).exp x ∈ A.subgroup i → (R.group i).exp y ∈ A.subgroup i →
          χ i ⁅x, y⁆ = 0) ∧
      (∀ γ ∈ intersectionLattice A i, ∃ k : ℤ, χ i ((R.group i).log γ) = (k : ℝ)) ∧
      (∀ x, x ∈ B.subgroup i ↔ x ∈ A.subgroup i ∧ χ i ((R.group i).log x) = 0) ∧
      (∃ d, HasLieDimension R i (A.subgroup i) (d + 1) ∧
        HasLieDimension R i (B.subgroup i) d) ∧
      (∀ t, B.g i t = (a i t)⁻¹ * A.g i t) ∧
      ∃ (e₀ : ↥(A.retained i)) (e' : ↥(B.retained i)) (k : ℤ),
        |χ i (W A U i e₀)| ≤ K₁ * (U i / R.radius i) ∧
        (∀ e : ↥(A.retained i),
          |χ i ((R.group i).log (SpCommutatorSpec.discrepancy A U i e₀ e))| ≤
            K₂ * Real.sqrt (Real.log (logScale R i))) ∧
        B.center i = gap (R.scale i) (R.positions i) e'.val ∧
        ∀ e ∈ B.retained i,
          χ i ((R.group i).log (A.latticeConstant i e)) = (k : ℝ) ∧
          B.latticeConstant i e = (A.latticeConstant i e'.val)⁻¹ * A.latticeConstant i e ∧
          ∀ t, B.error i e t =
            (a i (dilation R i (B.center i) (B.sign i) e * t))⁻¹ *
              A.error i e (t / dilation R i (A.center i) (A.sign i) e'.val) *
              (A.error i e'.val (t / dilation R i (A.center i) (A.sign i) e'.val))⁻¹ * a i t

/-- The central and kernel cases may occur on different scales in one family. -/
def kernelDescentStatement : Prop :=
  ∀ (d k m f : ℕ), ∃ C : ℕ → ℕ, (∀ j, 0 < C j) ∧
    ∀ (D : ℕ) (Δ : ℝ) (b : ℕ → ℕ) (H : ℕ) (K : ℝ),
      1 ≤ D → 0 < Δ → Δ ≤ WidthSpec.delta → Monotone b → 1 ≤ b 0 → 1 ≤ K →
    ∃ ρ K₁ K₂ : ℝ, 0 < ρ ∧ 0 < K₁ ∧ 0 < K₂ ∧
    ∀ {ι : Type w} (l : Filter ι) (R : RootData.{w,u,v} ι) (A : DescentData R) (U : ι → ℝ),
      R.dimension = d → R.filtrationDegree = k → A.factorCount = f →
      IsDescentState l R A → StateBounds l R A b m H →
      SpScaleSpec.GramRequirement l D Δ (logScale R) R.primeScale →
      (∀ᶠ i in l,
        IsCharacterTestList D K (R.scale i) (R.primeScale i) (R.radius i) (R.positions i)
          (A.center i) (A.sign i) (U i) (A.retained i) ∧
        ∃ e, HasLieDimension R i (A.subgroup i) (e + 1)) →
      let b' := fun j => C j * (1 + b j + SpScaleSpec.a0 D + SpScaleSpec.A1 D + SpScaleSpec.K0 D)
      let H' := C 0 * (1 + H)
      ∃ I : Set ι,
        CentralOutcome (l ⊓ 𝓟 I) R A U b' H' ∧
        KernelOutcome (l ⊓ 𝓟 Iᶜ) R A U b' (C 0 * (m + 1)) H' ρ K₁ K₂

end

end LocalUniformity.SpKernelSpec
