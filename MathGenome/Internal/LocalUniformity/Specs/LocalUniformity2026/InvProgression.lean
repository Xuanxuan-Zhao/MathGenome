import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Data.ZMod.Basic
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvSize

open scoped BigOperators
open Module MeasureTheory

namespace LocalUniformity.InvProgressionSpec

noncomputable section

/-- The basis bound for a full lattice in a Euclidean space. -/
def latticeBasisStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L],
    ∃ b : Basis (Fin (finrank ℝ E)) ℤ L,
      (∏ i, ‖(b i : E)‖) ≤ (2 : ℝ) ^ (finrank ℝ E ^ 2) * ZLattice.covolume L

abbrev Coordinates (D : ℕ) := EuclideanSpace ℝ (Fin D)

/-- The lattice consisting of the integer vectors plus integer multiples of ℓ/M. -/
def cyclicLattice {D : ℕ} (M : ℕ) (ℓ : Fin D → ℤ) : Submodule ℤ (Coordinates D) where
  carrier := {x | ∃ (k : ℤ) (z : Fin D → ℤ),
    ∀ i, x i = (z i : ℝ) + (k : ℝ) * ((ℓ i : ℝ) / M)}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨k, z, hx⟩ ⟨l, w, hy⟩
    refine ⟨k+l, z+w, fun i => ?_⟩
    change x i + y i = _ + _
    rw [hx, hy]
    simp
    ring
  smul_mem' := by
    rintro c x ⟨k, z, hx⟩
    refine ⟨c*k, fun i => c*z i, fun i => ?_⟩
    change c • x i = _ + _
    rw [hx, ← Int.cast_smul_eq_zsmul ℝ]
    simp only [smul_eq_mul, Int.cast_mul]
    ring

/-- A lift of a residue has each coordinate congruent to ℓᵢ k/M modulo the integers. -/
def IsLift {D M : ℕ} (ℓ : Fin D → ℤ) (u : ZMod M) (x : Coordinates D) : Prop :=
  ∃ (k : ℤ) (z : Fin D → ℤ), (k : ZMod M) = u ∧
    ∀ i, x i = (z i : ℝ) + (k : ℝ) * ((ℓ i : ℝ) / M)

/-- The cyclic Bohr set defined by distance at most ρ from the integers in all frequencies. -/
def bohrSet {D : ℕ} (M : ℕ) (ℓ : Fin D → ℤ) (ρ : ℝ) : Set (ZMod M) :=
  {u | ∃ x : Coordinates D, IsLift ℓ u x ∧ ∀ i, |x i| ≤ ρ}

def cyclicCovolumeStatement : Prop :=
  ∀ (D M : ℕ) (ℓ : Fin D → ℤ), 0 < M → (∃ i, ℓ i = 1) →
    ∃ h : DiscreteTopology (cyclicLattice M ℓ),
      letI := h
      IsZLattice ℝ (cyclicLattice M ℓ) ∧
      ZLattice.covolume (cyclicLattice M ℓ) = 1 / (M : ℝ)

abbrev CoefficientBox {D : ℕ} (R : Fin D → ℤ) :=
  ∀ i, ↥(Finset.Icc (-R i) (R i))

def liftedVector {D M : ℕ} {ℓ : Fin D → ℤ} {R : Fin D → ℤ}
    (b : Basis (Fin D) ℤ (cyclicLattice M ℓ)) (n : CoefficientBox R) : Coordinates D :=
  ∑ i, (n i : ℤ) • (b i : Coordinates D)

def progressionStatement : Prop :=
  ∀ (D M : ℕ) (ℓ : Fin D → ℤ) (ρ : ℝ),
    0 < M → (∃ i, ℓ i = 1) → 0 < ρ → ρ ≤ 1 / 4 →
    ∃ (b : Basis (Fin D) ℤ (cyclicLattice M ℓ)) (R : Fin D → ℤ)
      (g : cyclicLattice M ℓ →+ ZMod M),
      let P : CoefficientBox R → ZMod M := fun n => g (∑ i, (n i : ℤ) • b i)
      (∀ i, R i = ⌊ρ / (2 * (D : ℝ) * ‖(b i : Coordinates D)‖)⌋) ∧
      (ρ / (2 * (D : ℝ))) ^ D * (2 : ℝ)⁻¹ ^ (D ^ 2) * M ≤
        (Fintype.card (CoefficientBox R) : ℝ) ∧
      (∀ x : cyclicLattice M ℓ, IsLift ℓ (g x) x) ∧
      Function.Injective P ∧
      (∀ (n : CoefficientBox R) i, |liftedVector b n i| ≤ ρ / 2) ∧
      (∀ n, P n ∈ bohrSet M ℓ ρ) ∧
      (∀ n m, P n - P m ∈ bohrSet M ℓ ρ) ∧
      ∀ (d : ℕ) (f : ZMod M → (Fin d → ℝ)),
        (∀ x y, x ∈ bohrSet M ℓ ρ → y ∈ bohrSet M ℓ ρ →
          x+y ∈ bohrSet M ℓ ρ → f (x+y) = f x + f y) →
        ∃ T : Coordinates D →ₗ[ℝ] (Fin d → ℝ),
          ∀ n, f (P n) = T (liftedVector b n)

def controlledSizeStatement : Prop :=
  ∀ C₁ C₂ : ℕ, ∃ C : ℕ, ∀ (A : ℝ) (D : ℕ) (ρ : ℝ),
    2 ≤ A → 0 < D → 0 < ρ → ρ ≤ 1 / 4 →
    InvSizeSpec.ControlledCount A C₁ D → ρ⁻¹ ≤ InvSizeSpec.Q A C₂ →
    (InvSizeSpec.Q A C)⁻¹ ≤
      (ρ / (2 * (D : ℝ))) ^ D * (2 : ℝ)⁻¹ ^ (D ^ 2)

end

end LocalUniformity.InvProgressionSpec
