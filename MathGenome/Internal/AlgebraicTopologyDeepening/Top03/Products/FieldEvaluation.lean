import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.FieldEvaluation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficientsCohomology
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Evaluation identifies dual cohomology over a field with the full dual of homology. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory
open P202Specs.UniversalCoefficientsCohomology
open Algebraic (cycles cycleBoundaries homologyClass)

namespace Top03.Products.FieldEvaluation

universe u v

variable (k : Type u) [Field k]

private theorem quotientEvaluation_apply (C : ChainComplex (ModuleCat.{v} k) ℕ) (n : ℕ)
    (a : cycles (cochains k C) n) (z : cycles C n) :
    quotientEvaluation k C n (homologyClass _ n a) (homologyClass C n z) =
      (show C.X n →ₗ[k] k from a.val) z.val :=
  rfl

/-- The kernel of evaluation is zero since a functional vanishing on cycles
factors through the outgoing differential and extends across its image. -/
private theorem quotientEvaluation_injective (C : ChainComplex (ModuleCat.{v} k) ℕ) (n : ℕ) :
    Function.Injective (quotientEvaluation k C n) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨a, rfl⟩ := (cycleBoundaries (cochains k C) n).mkQ_surjective x
  change quotientEvaluation k C n (homologyClass _ n a) = 0 at hx
  let d := (C.d n ((ComplexShape.down ℕ).next n)).hom
  have ha : (show C.X n →ₗ[k] k from a.val) ∈ (LinearMap.ker d).dualAnnihilator := by
    refine ((LinearMap.ker d).mem_dualAnnihilator _).2 ?_
    intro z hz
    let z' : cycles C n := ⟨z, hz⟩
    rw [← quotientEvaluation_apply k C n a z', hx]
    rfl
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker d] at ha
  obtain ⟨b, hb⟩ := ha
  rw [Submodule.mem_bot]
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨b, hb⟩

/-- Extend the functional on cycles obtained by pulling back from homology.
The extension still vanishes on boundaries, so it represents a cohomology class. -/
private theorem quotientEvaluation_surjective (C : ChainComplex (ModuleCat.{v} k) ℕ) (n : ℕ) :
    Function.Surjective (quotientEvaluation k C n) := by
  intro φ
  obtain ⟨a, ha⟩ := (φ.comp (homologyClass C n)).exists_extend
  have hagrees (z : cycles C n) : a z.val = φ (homologyClass C n z) :=
    LinearMap.congr_fun ha z
  have hcocycle : (show (cochains k C).X n from a) ∈ cycles (cochains k C) n := by
    apply LinearMap.ext
    intro b
    let z : cycles C n := ⟨(C.d ((ComplexShape.down ℕ).prev n) n).hom b,
      P103.Specs.Ch10.Complexes.boundaryInclusion C n ⟨b, rfl⟩⟩
    have hz : homologyClass C n z = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨b, rfl⟩
    change a z.val = 0
    rw [hagrees z, hz, map_zero]
  let ac : cycles (cochains k C) n := ⟨a, hcocycle⟩
  refine ⟨homologyClass _ n ac, ?_⟩
  apply (cycleBoundaries C n).quot_hom_ext
  intro z
  exact (quotientEvaluation_apply k C n ac z).trans (hagrees z)

theorem evaluation_bijective : Expected.evaluationBijective.{u,v} := by
  intro k _ C n
  let e : (Algebraic.Homology C n →ₗ[k] k) ≃ₗ[k] (C.homology n →ₗ[k] k) :=
    LinearEquiv.arrowCongr (quotientHomologyEquiv k C n).symm (LinearEquiv.refl k k)
  exact e.bijective.comp
    ((show Function.Bijective (quotientEvaluation k C n) from
      ⟨quotientEvaluation_injective k C n, quotientEvaluation_surjective k C n⟩).comp
        (quotientHomologyEquiv k (cochains k C) n).bijective)

/-- The linear equivalence whose underlying arrow is the canonical evaluation. -/
def evaluationEquiv (C : ChainComplex (ModuleCat.{v} k) ℕ) (n : ℕ) :
    (cochains k C).homology n ≃ₗ[k] (C.homology n →ₗ[k] k) :=
  LinearEquiv.ofBijective (evaluation k C n) (evaluation_bijective k C n)

theorem evaluation_formula : Expected.evaluationFormula.{u,v} := by
  intro k _ C n a z
  simpa only [evaluation, cycleClass, LinearMap.comp_apply, LinearMap.lcomp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using quotientEvaluation_apply k C n a z

open P202.UniversalCoefficientsCohomology (cycleClass_surjective cycleClass_map) in
theorem evaluation_natural : Expected.evaluationNatural.{u,v} := by
  intro k _ C D f n a z
  obtain ⟨a, rfl⟩ := cycleClass_surjective k (cochains k D) n a
  obtain ⟨z, rfl⟩ := cycleClass_surjective k C n z
  rw [cycleClass_map, cycleClass_map, evaluation_formula, evaluation_formula]
  rfl

theorem cycles_zero : Expected.cyclesZero.{u,v} := by
  intro k _ C
  unfold cycles
  rw [ChainComplex.next_nat_zero, C.shape 0 0 (by decide), ModuleCat.hom_zero, LinearMap.ker_zero]

end Top03.Products.FieldEvaluation
