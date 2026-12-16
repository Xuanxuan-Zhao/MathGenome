import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Fourier
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApCyclicProjectors

open LocalUniformity OrdinaryV89
open scoped BigOperators

namespace ShiftLimits.Classical.Fourier

noncomputable section

open FourierSpec

universe u v

def projector : projectorType.{u} := ApCyclicProjectors.projector

def coefficient : coefficientType.{u} := ApFourier.coefficient

def cyclicCharacters : cyclicCharactersType := ApFourier.cyclicCharacters

def cyclicFourier : cyclicFourierType := ApFourier.cyclicFourier

theorem geometricSum : geometricSumStatement := ApFourier.geometricSum

theorem projectorFormula : projectorFormulaStatement.{u} := ApCyclicProjectors.projectorFormula

theorem periodic : periodicStatement.{u} := ApCyclicProjectors.periodic

theorem invariantSubspace : invariantSubspaceStatement.{u} := ApCyclicProjectors.invariantSubspace

theorem restrictProjector : restrictProjectorStatement.{u} := ApCyclicProjectors.restrictProjector

theorem hilbertAdjoint : hilbertAdjointStatement.{u} := ApCyclicProjectors.hilbertAdjoint

theorem fixedSpaceProjectors : fixedSpaceProjectorsStatement.{u} := ApCyclicProjectors.fixedSpaceProjectors

theorem hilbertFixedSpace : hilbertFixedSpaceStatement.{u} := ApCyclicProjectors.hilbertFixedSpace

theorem shift : shiftStatement := ApCyclicProjectors.shift

theorem shiftFourier : shiftFourierStatement := ApCyclicProjectors.shiftFourier

theorem coordinateShift : coordinateShiftStatement.{u} := ApCyclicProjectors.coordinateShift

theorem cyclicPhase : cyclicPhaseStatement := ApFourier.cyclicPhase

theorem cyclicInversion : cyclicInversionStatement := ApFourier.cyclicInversion

theorem cyclicParseval : cyclicParsevalStatement := ApFourier.cyclicParseval

theorem characterUnitNorm : characterUnitNormStatement.{u} := ApFourier.unitary

theorem jointEigenbasis : jointEigenbasisStatement.{u} := ApFourier.jointEigenbasis

theorem jointEigenvector : jointEigenvectorStatement.{u} := ApFourier.jointEigenvector

theorem inversion : inversionStatement.{u} := ApFourier.inversion

theorem parseval : parsevalStatement.{u} := ApFourier.parseval

theorem productCharacters : productCharactersStatement.{u, v} := ApFourier.productCharacters

theorem unitsOne : unitsOneStatement := ApFourier.unitsOne

theorem translations : translationsStatement.{u} := by
  intro G _ _ a b
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f g
    simpa only [uniformInner, ApCyclicProjectorsSpec.translate, LinearMap.coe_mk,
      AddHom.coe_mk, mul_comm (conjugate _)] using ApFourier.translationUnitary a g f
  · ext f x
    change f (x + a + b) = f (x + b + a)
    rw [add_right_comm]
  · ext f x
    change f (x + -a + a) = f x
    rw [add_assoc, neg_add_cancel, add_zero]
  · ext f x
    change f (x + a + -a) = f x
    rw [add_assoc, add_neg_cancel, add_zero]

theorem uniformEigenbasis : uniformEigenbasisStatement.{u} := by
  classical
  intro G _ _
  obtain ⟨b, hb, hEigen, hOrth⟩ := ApFourier.jointEigenbasis (G := G)
  refine ⟨b, hb, ?_, ?_, ?_⟩
  · intro χ a
    funext x
    exact hEigen χ a x
  · intro χ ψ
    simpa only [uniformInner, mul_comm (conjugate _), eq_comm] using hOrth ψ χ
  · intro χ f
    rw [hb]
    change finiteAverage Finset.univ (fun x => f x * conjugate (χ x)) =
      finiteAverage Finset.univ (fun x => conjugate (χ x) * f x)
    simp only [mul_comm (conjugate _)]

theorem untwistedFixedSpace : untwistedFixedSpaceStatement.{u} := by
  intro d _ H _ _ U
  let fixedLaws (V : Module.End ℂ H) : Prop :=
    ∃ hS : ∀ x ∈ ApCyclicProjectorsSpec.fixedSpace d V,
        V x ∈ ApCyclicProjectorsSpec.fixedSpace d V,
      ApCyclicProjectorsSpec.laws d (V.restrict hS)
  have h : fixedLaws ((1 : ℂ) • U.toLinearEquiv.toLinearMap) :=
    ApCyclicProjectors.fixedSpaceProjectors d U 1 norm_one
  rw [one_smul] at h
  exact h

theorem phaseTwistedFixedSpace : phaseTwistedFixedSpaceStatement.{u} := by
  intro d _ H _ _ U t
  exact ApCyclicProjectors.fixedSpaceProjectors d U (additivePhase t)
    (Complex.norm_exp_ofReal_mul_I _)

theorem productFourier : productFourierStatement.{u} := by
  classical
  intro ι _ d _
  obtain ⟨e, he⟩ := ApFourier.productCharacters (fun i => ZMod (d i))
  let modes := (Equiv.piCongrRight (fun i => ApFourierSpec.cyclicCharacters (d i))).trans e
  refine ⟨modes, ?_, ?_, ?_⟩
  · intro a x
    change e (fun i => ApFourierSpec.cyclicCharacters (d i) (a i)) x = _
    rw [he]
    apply Finset.prod_congr rfl
    intro i _
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
      ApFourier.cyclicPhase (d i) ((a i).val : ℤ) ((x i).val : ℤ)
  · intro f x
    exact (ApFourier.inversion f x).trans
      (Fintype.sum_equiv modes _ _ (fun _ => rfl)).symm
  · intro f
    exact (Fintype.sum_equiv modes _ _ (fun _ => rfl)).trans (ApFourier.parseval f)

theorem unitGroupFourier : unitGroupFourierStatement := by
  classical
  intro q _
  dsimp only
  let G := Additive (ZMod q)ˣ
  let e := ApFourierSpec.dirichletEquiv q
  let characters := Fintype.ofEquiv (AddChar G ℂ) e
  have hval (ψ : DirichletCharacter ℂ q) (x : G) :
      ψ (x.toMul : ZMod q) = e.symm ψ x := by
    have h := ApFourier.dirichletOfUnit q (e.symm ψ) x.toMul
    change e (e.symm ψ) (x.toMul : ZMod q) = e.symm ψ x at h
    simpa only [Equiv.apply_symm_apply] using h
  obtain ⟨b, hb, he, ho, _⟩ := uniformEigenbasis (G := G)
  refine ⟨b.reindex e, ?_, ?_, ?_, ?_, ?_⟩
  · intro ψ x
    rw [Module.Basis.reindex_apply, hb, hval]
  · intro ψ a
    simpa only [Module.Basis.reindex_apply, hval] using he (e.symm ψ) a
  · intro ψ ξ
    simpa only [Module.Basis.reindex_apply, Equiv.apply_eq_iff_eq] using
      ho (e.symm ψ) (e.symm ξ)
  · intro f x
    simp only [hval]
    exact (ApFourier.inversion f x).trans
      (@Equiv.sum_comp _ _ _ characters _ _ e.symm
        (fun χ => ApFourierSpec.coefficient f χ * χ x)).symm
  · intro f
    exact (@Equiv.sum_comp _ _ _ characters _ _ e.symm
      (fun χ => ‖ApFourierSpec.coefficient f χ‖ ^ 2)).trans (ApFourier.parseval f)

end

end ShiftLimits.Classical.Fourier
