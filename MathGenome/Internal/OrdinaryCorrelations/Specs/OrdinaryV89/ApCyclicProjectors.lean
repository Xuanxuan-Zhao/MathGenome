import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApFourier
import Mathlib.Analysis.InnerProductSpace.Adjoint

open LocalUniformity
open scoped BigOperators InnerProductSpace

namespace OrdinaryV89.ApCyclicProjectorsSpec

noncomputable section

universe u

local notation "χ" => ApFourierSpec.cyclicCharacters

def projector (d : ℕ) [NeZero d] {E : Type u} [AddCommGroup E] [Module ℂ E]
    (U : Module.End ℂ E) (a : ZMod d) : Module.End ℂ E :=
  (d : ℂ)⁻¹ • ∑ j : ZMod d, χ d a (-j) • U ^ j.val

def projectorType :=
  ∀ (d : ℕ) [NeZero d] {E : Type u} [AddCommGroup E] [Module ℂ E],
    Module.End ℂ E → ZMod d → Module.End ℂ E

def projectorFormulaStatement : Prop :=
  ∀ (d : ℕ) [NeZero d] {E : Type u} [AddCommGroup E] [Module ℂ E]
    (U : Module.End ℂ E) (a : ZMod d),
    projector d U a = (d : ℂ)⁻¹ • ∑ j ∈ Finset.range d,
      additivePhase (-(a.val : ℝ) * (j : ℝ) / (d : ℝ)) • U ^ j

def laws (d : ℕ) [NeZero d] {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (U : Module.End ℂ E) : Prop := by
  classical
  exact
    (∀ a, (projector d U a).IsSymmetric) ∧
    (∀ a, U * projector d U a =
      additivePhase ((a.val : ℝ) / (d : ℝ)) • projector d U a) ∧
    (∑ a : ZMod d, projector d U a) = 1 ∧
    (∀ a b, projector d U b * projector d U a =
      if a = b then projector d U a else 0) ∧
    (∀ f : E, (∑ a : ZMod d, ‖projector d U a f‖ ^ 2) = ‖f‖ ^ 2)

def periodicStatement : Prop :=
  ∀ (d : ℕ) [NeZero d] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Module.End ℂ H),
    (∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ) → U ^ d = 1 → laws d U

def restrictProjectorStatement : Prop :=
  ∀ (d : ℕ) [NeZero d] {E : Type u} [AddCommGroup E] [Module ℂ E]
    (U : Module.End ℂ E) (S : Submodule ℂ E)
    (hS : ∀ x ∈ S, U x ∈ S) (a : ZMod d) (f : S),
    (projector d (U.restrict hS) a f : E) = projector d U a (f : E)

def hilbertAdjointStatement : Prop :=
  ∀ (d : ℕ) [NeZero d] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : Module.End ℂ H), laws d U →
    ∀ a : ZMod d, ∃ P : H →L[ℂ] H,
      P.toLinearMap = projector d U a ∧ ContinuousLinearMap.adjoint P = P

def invariantSubspaceStatement : Prop :=
  ∀ (d : ℕ) [NeZero d] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (S : Submodule ℂ H)
    (hS : ∀ x ∈ S, U x ∈ S),
    (∀ x ∈ S, (U.toLinearEquiv.toLinearMap ^ d) x = x) →
    laws d (U.toLinearEquiv.toLinearMap.restrict hS)

def fixedSpace {H : Type u} [AddCommGroup H] [Module ℂ H]
    (d : ℕ) (U : Module.End ℂ H) : Submodule ℂ H :=
  LinearMap.ker (U ^ d - 1)

def fixedSpaceStatement : Prop :=
  ∀ (d : ℕ) [NeZero d] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (z : ℂ), ‖z‖ = 1 →
    let V := z • U.toLinearEquiv.toLinearMap
    ∃ hV : ∀ x ∈ fixedSpace d V, V x ∈ fixedSpace d V,
      laws d (V.restrict hV)

def hilbertFixedSpaceStatement : Prop :=
  ∀ (d : ℕ) [NeZero d] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) (z : ℂ), ‖z‖ = 1 →
    let V := z • U.toLinearEquiv.toLinearMap
    let S := fixedSpace d V
    ∃ hV : ∀ x ∈ S, V x ∈ S,
      laws d (V.restrict hV) ∧
      ∃ _hComplete : CompleteSpace S,
        ∀ a : ZMod d, ∃ P : S →L[ℂ] S,
          P.toLinearMap = projector d (V.restrict hV) a ∧ ContinuousLinearMap.adjoint P = P

def translate {G : Type u} [Add G] (s : G) : Module.End ℂ (G → ℂ) where
  toFun f x := f (x + s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fourierTerm (d : ℕ) [NeZero d] (a : ZMod d) (f : ZMod d → ℂ)
    (x : ZMod d) : ℂ :=
  additivePhase ((a.val : ℝ) * (x.val : ℝ) / (d : ℝ)) *
    ((d : ℂ)⁻¹ * ∑ j ∈ Finset.range d,
      f (j : ZMod d) * additivePhase (-(a.val : ℝ) * (j : ℝ) / (d : ℝ)))

def shiftStatement : Prop :=
  ∀ (d : ℕ) [NeZero d] (a : ZMod d) (f : ZMod d → ℂ) (x : ZMod d),
    projector d (translate (1 : ZMod d)) a f x = fourierTerm d a f x

def shiftFourierStatement : Prop :=
  ∀ (d : ℕ) [NeZero d] (a : ZMod d) (f : ZMod d → ℂ) (x : ZMod d),
    projector d (translate (1 : ZMod d)) a f x =
      ApFourierSpec.cyclicFourier f a * χ d a x

def coordinateShiftStatement : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) [∀ i, NeZero (d i)]
    (i : ι) (a : ZMod (d i)) (f : (∀ j, ZMod (d j)) → ℂ) (x : ∀ j, ZMod (d j)),
    projector (d i) (translate (Pi.single i (1 : ZMod (d i)))) a f x =
      fourierTerm (d i) a (fun t => f (Function.update x i t)) (x i)

end

end OrdinaryV89.ApCyclicProjectorsSpec
