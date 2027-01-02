import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DeletedCharacter
import Mathlib.Topology.Algebra.Module.Spaces.CharacterSpace

namespace Specs.IndexGeometry.AN10.Gelfand
open Banach
open scoped ZeroAtInfty
universe u

def unital : Prop :=
  ∀ (A : Type u) [NormedCommRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [Nontrivial A] [NormOneClass A],
    letI := characterTopology A
    (∀ χ : Character A, ∃ f : A →L[ℂ] ℂ, f.toLinearMap = χ.val ∧
      ‖f‖ = 1 ∧ ∀ a, ‖χ.val a‖ ≤ ‖a‖) ∧
    (∃ e : Character A ≃ₜ WeakDual.characterSpace ℂ A, ∀ χ a, e χ a = χ.val a) ∧
    T2Space (Character A) ∧
    ∃ hc : CompactSpace (Character A),
      letI := hc
      ∃ G : A →ₐ[ℂ] C(Character A, ℂ),
        (∀ a χ, G a χ = transform A a χ) ∧
        (∀ a, ‖G a‖ ≤ ‖a‖) ∧
        (∀ a, Set.range (G a) = Banach.spectrum A a) ∧
        RingHom.ker G = (⨅ I : {I : Ideal A // I.IsMaximal}, I.val) ∧
        ∀ a, ‖G a‖ = radius A a

def nonunital : Prop :=
  ∀ (A : Type u) [NonUnitalNormedCommRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A],
    letI := characterTopology A
    letI := characterTopology (forcedUnitization A)
    ∃ p : Character (forcedUnitization A),
      (∀ x, p.val x = augmentation A x) ∧
      (∃ e : Character A ≃ₜ {ψ // ψ ≠ p},
        (∀ χ x, (e χ).val.val x = χ.val (WithLp.ofLp x).snd + augmentation A x) ∧
        (∀ ψ a, (e.symm ψ).val a = ψ.val.val (inclusion A a))) ∧
      (∀ χ : Character A, ∃! ψ : Character (forcedUnitization A),
        ψ ≠ p ∧ ∀ a, ψ.val (inclusion A a) = χ.val a) ∧
      ∃ G : A → C₀(Character A, ℂ), ∀ a χ, G a χ = transform A a χ

end Specs.IndexGeometry.AN10.Gelfand
