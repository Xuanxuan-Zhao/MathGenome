import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.Complexification
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.ComplexLieBaseChange
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.SemisimpleBaseChange

open scoped TensorProduct

universe u v w

namespace GeoEleven.Complexification

open LieAlgebrasAndRepresentations.RealForms

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L]
variable {M : Type v} [LieRing M] [LieAlgebra ℝ M]
variable {N : Type w} [LieRing N] [LieAlgebra ℝ N]

/-- Extend a real Lie map by acting on the real factor of the tensor product. -/
def map (f : L →ₗ⁅ℝ⁆ M) : Complexification L →ₗ⁅ℂ⁆ Complexification M :=
  Specs.GeoEleven.C05.ComplexLieBaseChange.map f

@[simp] theorem map_tmul (f : L →ₗ⁅ℝ⁆ M) (z : ℂ) (x : L) :
    map f (z ⊗ₜ[ℝ] x) = z ⊗ₜ[ℝ] f x :=
  rfl

@[simp] theorem map_id : map (LieHom.id : L →ₗ⁅ℝ⁆ L) = LieHom.id := by
  apply LieHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul z x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem map_comp (g : M →ₗ⁅ℝ⁆ N) (f : L →ₗ⁅ℝ⁆ M) :
    map (g.comp f) = (map g).comp (map f) := by
  apply LieHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul z x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

@[simp] theorem map_ofReal (f : L →ₗ⁅ℝ⁆ M) (x : L) :
    map f (ofReal L x) = ofReal M (f x) :=
  rfl

theorem map_conjugation (f : L →ₗ⁅ℝ⁆ M) (x : Complexification L) :
    map f (conjugation L x) = conjugation M (map f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z x => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Extend a real Lie equivalence to the complexifications. -/
def mapEquiv (e : L ≃ₗ⁅ℝ⁆ M) : Complexification L ≃ₗ⁅ℂ⁆ Complexification M :=
  Specs.GeoEleven.C05.ComplexLieBaseChange.mapEquiv e

@[simp] theorem mapEquiv_tmul (e : L ≃ₗ⁅ℝ⁆ M) (z : ℂ) (x : L) :
    mapEquiv e (z ⊗ₜ[ℝ] x) = z ⊗ₜ[ℝ] e x :=
  rfl

/-- The packaged conjugation on the complexification. -/
def realStructure (L : Type u) [LieRing L] [LieAlgebra ℝ L] :
    Conjugation (Complexification L) :=
  coefficientConjugation L

@[simp] theorem realStructure_map : (realStructure L).map = conjugation L :=
  rfl

theorem fixedEquiv :
    ∃ e : L ≃ₗ⁅ℝ⁆ (realStructure L).fixed, ∀ x, (e x : Complexification L) = ofReal L x :=
  coefficient_fixed_equiv L

theorem conjugation_fixed_iff (x : Complexification L) :
    conjugation L x = x ↔ ∃ y : L, ofReal L y = x :=
  coefficient_fixed_iff L x

/-- Recover a complex Lie algebra from the fixed algebra of a conjugation. -/
theorem fixedComplexification {H : Type u} [LieRing H] [LieAlgebra ℂ H]
    (σ : Conjugation H) :
    ∃ e : Complexification σ.fixed ≃ₗ⁅ℂ⁆ H,
      ∀ (z : ℂ) (x : σ.fixed), e (z ⊗ₜ[ℝ] x) = z • (x : H) :=
  fixed_complexification σ

section ComplexTarget

variable {H : Type v} [LieRing H] [LieAlgebra ℂ H]

/-- Extend a real Lie map to an already complex target by complex linearity. -/
noncomputable def lift (f : L →ₗ⁅ℝ⁆ H) : Complexification L →ₗ⁅ℂ⁆ H :=
  Specs.GeoEleven.C05.ComplexLieBaseChange.lift f

@[simp] theorem lift_tmul (f : L →ₗ⁅ℝ⁆ H) (z : ℂ) (x : L) :
    lift f (z ⊗ₜ[ℝ] x) = z • f x :=
  rfl

theorem lift_unique (f : L →ₗ⁅ℝ⁆ H) (g : Complexification L →ₗ⁅ℂ⁆ H)
    (h : ∀ x, g (ofReal L x) = f x) : g = lift f := by
  apply LieHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul z x =>
    have hz : z ⊗ₜ[ℝ] x = z • ofReal L x := by
      rw [ofReal_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    calc
      g (z ⊗ₜ[ℝ] x) = z • f x := by rw [hz, map_smul, h]
      _ = lift f (z ⊗ₜ[ℝ] x) := (lift_tmul f z x).symm
  | add x y hx hy => simp only [map_add, hx, hy]

end ComplexTarget

/-- The natural complexified Lie direct sum. -/
def prodEquiv (L : Type u) [LieRing L] [LieAlgebra ℝ L]
    (M : Type v) [LieRing M] [LieAlgebra ℝ M] :
    Complexification (L × M) ≃ₗ⁅ℂ⁆ (Complexification L × Complexification M) :=
  Specs.GeoEleven.C05.ComplexLieBaseChange.prodEquiv L M

@[simp] theorem prodEquiv_tmul (z : ℂ) (x : L) (y : M) :
    prodEquiv L M (z ⊗ₜ[ℝ] (x, y)) = (z ⊗ₜ[ℝ] x, z ⊗ₜ[ℝ] y) :=
  rfl

/-- The center of the complexification is the scalar extension of the real center. -/
theorem center_baseChange :
    (LieAlgebra.center ℝ L).baseChange ℂ = LieAlgebra.center ℂ (Complexification L) := by
  apply le_antisymm
  · intro x hx
    rw [LieSubmodule.mem_baseChange_iff] at hx
    revert x
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    change y ∈ LieAlgebra.center ℝ L at hy
    rw [LieModule.mem_maxTrivSubmodule] at hy
    change (1 : ℂ) ⊗ₜ[ℝ] y ∈ LieAlgebra.center ℂ (Complexification L)
    rw [LieModule.mem_maxTrivSubmodule]
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a w => simp [hy]
    | add z w hz hw => simp only [LieRing.add_lie, hz, hw, add_zero]
  · intro x hx
    rw [LieModule.mem_maxTrivSubmodule] at hx
    have brackets (y : L) :
        (1 : ℂ) ⊗ₜ[ℝ] ⁅y, tensorRe L x⁆ + Complex.I ⊗ₜ[ℝ] ⁅y, tensorIm L x⁆ = 0 := by
      have h := congrArg (fun z : Complexification L => ⁅(1 : ℂ) ⊗ₜ[ℝ] y, z⁆)
        (tensor_decomposition L x)
      simpa only [LieRing.lie_add, bracket_tmul, one_mul, hx] using h
    have hr : tensorRe L x ∈ LieAlgebra.center ℝ L := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro y
      simpa using congrArg (tensorRe L) (brackets y)
    have hi : tensorIm L x ∈ LieAlgebra.center ℝ L := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro y
      simpa using congrArg (tensorIm L) (brackets y)
    rw [← tensor_decomposition L x]
    exact (LieAlgebra.center ℝ L |>.baseChange ℂ).add_mem
      (LieSubmodule.tmul_mem_baseChange_of_mem 1 hr)
      (LieSubmodule.tmul_mem_baseChange_of_mem Complex.I hi)

theorem killingForm_baseChange (L : Type u) [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] :
    LieAlgebrasAndRepresentations.killingForm ℂ (Complexification L) =
      (LieAlgebrasAndRepresentations.killingForm ℝ L).baseChange ℂ :=
  LieAlgebrasAndRepresentations.killingForm_baseChange ℝ ℂ L

theorem killingForm_nondegenerate_baseChange (L : Type u) [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L]
    (h : (LieAlgebrasAndRepresentations.killingForm ℝ L).Nondegenerate) :
    (LieAlgebrasAndRepresentations.killingForm ℂ (Complexification L)).Nondegenerate := by
  rw [killingForm_baseChange L]
  exact LieAlgebrasAndRepresentations.bilinForm_nondegenerate_baseChange _ h

end GeoEleven.Complexification
