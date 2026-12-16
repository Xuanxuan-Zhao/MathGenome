import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApCyclicProjectors

open LocalUniformity OrdinaryV89
open scoped BigOperators

namespace ShiftLimits.Classical.FourierSpec

noncomputable section

universe u v

def projectorType := ApCyclicProjectorsSpec.projectorType.{u}

def projector : projectorType.{u} := ApCyclicProjectorsSpec.projector

def coefficientType := ApFourierSpec.coefficientType.{u}

def coefficient : coefficientType.{u} := ApFourierSpec.coefficient

def cyclicCharactersType := ApFourierSpec.cyclicCharactersType

def cyclicCharacters : cyclicCharactersType := ApFourierSpec.cyclicCharacters

def cyclicFourierType := ApFourierSpec.cyclicFourierType

def cyclicFourier : cyclicFourierType := ApFourierSpec.cyclicFourier

def geometricSumStatement : Prop := ApFourierSpec.geometricSumStatement

def projectorFormulaStatement : Prop := ApCyclicProjectorsSpec.projectorFormulaStatement.{u}

def periodicStatement : Prop := ApCyclicProjectorsSpec.periodicStatement.{u}

def invariantSubspaceStatement : Prop := ApCyclicProjectorsSpec.invariantSubspaceStatement.{u}

def restrictProjectorStatement : Prop := ApCyclicProjectorsSpec.restrictProjectorStatement.{u}

def hilbertAdjointStatement : Prop := ApCyclicProjectorsSpec.hilbertAdjointStatement.{u}

def fixedSpaceProjectorsStatement : Prop := ApCyclicProjectorsSpec.fixedSpaceStatement.{u}

def hilbertFixedSpaceStatement : Prop := ApCyclicProjectorsSpec.hilbertFixedSpaceStatement.{u}

def shiftStatement : Prop := ApCyclicProjectorsSpec.shiftStatement

def shiftFourierStatement : Prop := ApCyclicProjectorsSpec.shiftFourierStatement

def coordinateShiftStatement : Prop := ApCyclicProjectorsSpec.coordinateShiftStatement.{u}

def cyclicPhaseStatement : Prop := ApFourierSpec.cyclicPhaseStatement

def cyclicInversionStatement : Prop := ApFourierSpec.cyclicInversionStatement

def cyclicParsevalStatement : Prop := ApFourierSpec.cyclicParsevalStatement

def characterUnitNormStatement : Prop := ApFourierSpec.unitaryStatement.{u}

def jointEigenbasisStatement : Prop := ApFourierSpec.jointEigenbasisStatement.{u}

def jointEigenvectorStatement : Prop := ApFourierSpec.jointEigenvectorStatement.{u}

def inversionStatement : Prop := ApFourierSpec.inversionStatement.{u}

def parsevalStatement : Prop := ApFourierSpec.parsevalStatement.{u}

def productCharactersStatement : Prop := ApFourierSpec.productCharactersStatement.{u, v}

def unitsOneStatement : Prop := ApFourierSpec.unitsOneStatement

/-- The uniform-probability inner product, linear in its second argument. -/
def uniformInner {G : Type u} [Fintype G] (f g : G → ℂ) : ℂ :=
  finiteAverage Finset.univ (fun x => conjugate (f x) * g x)

def translationsStatement : Prop :=
  ∀ {G : Type u} [AddCommGroup G] [Fintype G] (a b : G),
    let T := ApCyclicProjectorsSpec.translate (G := G)
    (∀ f g, uniformInner (T a f) (T a g) = uniformInner f g) ∧
    T a * T b = T b * T a ∧ T (-a) * T a = 1 ∧ T a * T (-a) = 1

def uniformEigenbasisStatement : Prop := by
  classical
  exact ∀ {G : Type u} [AddCommGroup G] [Fintype G],
    ∃ b : Module.Basis (AddChar G ℂ) ℂ (G → ℂ),
      (∀ χ, b χ = ⇑χ) ∧
      (∀ χ a, ApCyclicProjectorsSpec.translate a (b χ) = χ a • b χ) ∧
      (∀ χ ψ, uniformInner (b χ) (b ψ) = if χ = ψ then 1 else 0) ∧
      (∀ χ f, ApFourierSpec.coefficient f χ = uniformInner (b χ) f)

def untwistedFixedSpaceStatement : Prop :=
  ∀ (d : ℕ) [NeZero d] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H),
    let V := U.toLinearEquiv.toLinearMap
    let S := ApCyclicProjectorsSpec.fixedSpace d V
    ∃ hS : ∀ x ∈ S, V x ∈ S, ApCyclicProjectorsSpec.laws d (V.restrict hS)

def phaseTwistedFixedSpaceStatement : Prop :=
  ∀ (d : ℕ) [NeZero d] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (t : ℝ),
    let V := additivePhase t • U.toLinearEquiv.toLinearMap
    let S := ApCyclicProjectorsSpec.fixedSpace d V
    ∃ hS : ∀ x ∈ S, V x ∈ S, ApCyclicProjectorsSpec.laws d (V.restrict hS)

/-- Fourier inversion and Parseval indexed by one residue frequency per coordinate. -/
def productFourierStatement : Prop := by
  classical
  exact ∀ {ι : Type u} [Fintype ι] (d : ι → ℕ) [∀ i, NeZero (d i)],
    let G := ∀ i, ZMod (d i)
    letI : Fintype G := inferInstanceAs (Fintype (∀ i, ZMod (d i)))
    ∃ modes : G ≃ AddChar G ℂ,
      (∀ a x, modes a x =
        ∏ i, additivePhase (((a i).val : ℝ) * ((x i).val : ℝ) / (d i : ℝ))) ∧
      (∀ (f : G → ℂ) x, f x =
        ∑ a : G, ApFourierSpec.coefficient f (modes a) * modes a x) ∧
      (∀ f : G → ℂ, (∑ a : G, ‖ApFourierSpec.coefficient f (modes a)‖ ^ 2) =
        finiteAverage Finset.univ (fun x => ‖f x‖ ^ 2))

/-- The Fourier characters of the unit group agree on units with the corresponding
    Dirichlet characters. The basis and averages are on the unit group. -/
def unitGroupFourierStatement : Prop := by
  classical
  exact ∀ (q : ℕ) [NeZero q],
    let G := Additive (ZMod q)ˣ
    let e := ApFourierSpec.dirichletEquiv q
    letI : Fintype (DirichletCharacter ℂ q) := Fintype.ofEquiv (AddChar G ℂ) e
    let χ (ψ : DirichletCharacter ℂ q) (x : G) := ψ (x.toMul : ZMod q)
    ∃ b : Module.Basis (DirichletCharacter ℂ q) ℂ (G → ℂ),
      (∀ ψ x, b ψ x = χ ψ x) ∧
      (∀ ψ a, ApCyclicProjectorsSpec.translate a (b ψ) = χ ψ a • b ψ) ∧
      (∀ ψ ξ, uniformInner (b ψ) (b ξ) = if ψ = ξ then 1 else 0) ∧
      (∀ (f : G → ℂ) x, f x =
        ∑ ψ : DirichletCharacter ℂ q, ApFourierSpec.coefficient f (e.symm ψ) * χ ψ x) ∧
      (∀ f : G → ℂ, (∑ ψ : DirichletCharacter ℂ q, ‖ApFourierSpec.coefficient f (e.symm ψ)‖ ^ 2) =
        finiteAverage Finset.univ (fun x => ‖f x‖ ^ 2))

end

end ShiftLimits.Classical.FourierSpec
