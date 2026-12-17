import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Noise
import Mathlib.LinearAlgebra.StdBasis

open MeasureTheory

namespace ComplexShiftLimits.LatticeSpec

noncomputable section

abbrev ExponentVector (s : ℕ) := Fin s → ℤ

/-- The expected product of the indicated site characters. Exponents off the
finite set of sites have no effect. -/
def mixedTorusMoment {s : ℕ} (μ : ShiftSpec.ProcessLaw (NoiseSpec.Torus s))
    (F : Finset ℤ) (v : ℤ → ExponentVector s) : ℂ :=
  ∫ x : ShiftSpec.Path (NoiseSpec.Torus s),
    ∏ h ∈ F, (NoiseSpec.torusCharacter (v h) (x h) : ℂ)
      ∂(μ : Measure (ShiftSpec.Path (NoiseSpec.Torus s)))

/-- All individual site exponents from mixed moments with nonzero expectation. -/
def survivingExponents {s : ℕ} (μ : ShiftSpec.ProcessLaw (NoiseSpec.Torus s)) :
    Set (ExponentVector s) :=
  {w | ∃ (F : Finset ℤ) (v : ℤ → ExponentVector s) (j : ℤ),
    j ∈ F ∧ mixedTorusMoment μ F v ≠ 0 ∧ v j = w}

/-- The integer span of the surviving site exponents of the law. -/
def characterLattice {s : ℕ} (μ : ShiftSpec.ProcessLaw (NoiseSpec.Torus s)) :
    Submodule ℤ (ExponentVector s) :=
  Submodule.span ℤ (survivingExponents μ)

/-- The ordered basis sends a coefficient vector to its integer linear
combination in the ambient lattice. -/
def latticeRowMap {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) : ExponentVector m →ₗ[ℤ] ExponentVector s :=
  (Pi.basisFun ℤ (Fin m)).constr ℤ (fun i => (b i : ExponentVector s))

/-- The torus homomorphism whose coordinates are the ordered basis characters. -/
def torusProjection {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) : NoiseSpec.Torus s →* NoiseSpec.Torus m where
  toFun z i := NoiseSpec.torusCharacter (b i : ExponentVector s) z
  map_one' := by
    funext i
    change NoiseSpec.torusCharacter (b i : ExponentVector s) 1 = 1
    simp [NoiseSpec.torusCharacter]
  map_mul' z w := by
    funext i
    change NoiseSpec.torusCharacter (b i : ExponentVector s) (z * w) =
      NoiseSpec.torusCharacter (b i : ExponentVector s) z *
        NoiseSpec.torusCharacter (b i : ExponentVector s) w
    simp [NoiseSpec.torusCharacter, mul_zpow, Finset.prod_mul_distrib]

/-- The fibre over the identity of the torus projection. -/
def torusKernel {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) : Subgroup (NoiseSpec.Torus s) :=
  (torusProjection b).ker

/-- A subgroup is pure relative to an ambient lattice if it contains each
ambient vector whose nonzero integer multiple lies in the subgroup. -/
def IsPureIn {s : ℕ} (Λ L : Submodule ℤ (ExponentVector s)) : Prop :=
  Λ ≤ L ∧ ∀ (v : ExponentVector s), v ∈ L →
    ∀ k : ℤ, k ≠ 0 → k • v ∈ Λ → v ∈ Λ

abbrev ExponentVectorType := type_of% @ExponentVector
abbrev mixedTorusMomentType := type_of% @mixedTorusMoment
abbrev survivingExponentsType := type_of% @survivingExponents
abbrev characterLatticeType := type_of% @characterLattice
abbrev latticeRowMapType := type_of% @latticeRowMap
abbrev torusProjectionType := type_of% @torusProjection
abbrev torusKernelType := type_of% @torusKernel
abbrev IsPureInType := type_of% @IsPureIn

end

end ComplexShiftLimits.LatticeSpec
