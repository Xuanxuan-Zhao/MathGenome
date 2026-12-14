import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Fourier.ZMod

open scoped BigOperators

namespace LocalUniformity
namespace FiniteFourierSpec

noncomputable section

universe u

/-- Finite abelian groups are written additively. A multiplicative group can be
used as `Additive G`, in particular when G is a group of units. -/
def coefficientType :=
  ∀ {G : Type u} [AddCommGroup G] [Fintype G], (G → ℂ) → AddChar G ℂ → ℂ

def coefficient : coefficientType.{u} :=
  fun f χ => finiteAverage Finset.univ (fun x => f x * conjugate (χ x))

def unitaryStatement : Prop :=
  ∀ {G : Type u} [AddCommGroup G] [Finite G] (χ : AddChar G ℂ) (x : G), ‖χ x‖ = 1

def characterOrthogonalityStatement : Prop := by
  classical
  exact ∀ {G : Type u} [AddCommGroup G] [Fintype G] (χ ψ : AddChar G ℂ),
    finiteAverage Finset.univ (fun x : G => χ x * conjugate (ψ x)) =
      if χ = ψ then 1 else 0

def pointOrthogonalityStatement : Prop := by
  classical
  exact ∀ {G : Type u} [AddCommGroup G] [Finite G] (x y : G),
    finiteAverage Finset.univ (fun χ : AddChar G ℂ => χ x * conjugate (χ y)) =
      if x = y then 1 else 0

def completenessStatement : Prop :=
  ∀ {G : Type u} [AddCommGroup G] [Finite G],
    ∃ b : Module.Basis (AddChar G ℂ) ℂ (G → ℂ), ∀ χ : AddChar G ℂ, b χ = ⇑χ

def inversionStatement : Prop :=
  ∀ {G : Type u} [AddCommGroup G] [Fintype G] (f : G → ℂ) (x : G),
    f x = ∑ χ : AddChar G ℂ, coefficient f χ * χ x

def parsevalStatement : Prop :=
  ∀ {G : Type u} [AddCommGroup G] [Fintype G] (f : G → ℂ),
    (∑ χ : AddChar G ℂ, ‖coefficient f χ‖ ^ 2) =
      finiteAverage Finset.univ (fun x => ‖f x‖ ^ 2)

def cyclicCharactersType :=
  ∀ (M : ℕ) [NeZero M], ZMod M ≃ AddChar (ZMod M) ℂ

def cyclicCharacters : cyclicCharactersType :=
  fun M => (AddChar.zmodAddEquiv (n := M)).toEquiv

def cyclicPhaseStatement : Prop :=
  ∀ (M : ℕ) [NeZero M] (n x : ℤ), cyclicCharacters M (n : ZMod M) (x : ZMod M) =
    additivePhase ((n : ℝ) * (x : ℝ) / (M : ℝ))

def cyclicFourierType :=
  ∀ {M : ℕ} [NeZero M], (ZMod M → ℂ) → ZMod M → ℂ

def cyclicFourier : cyclicFourierType :=
  fun {M} _ f n => coefficient f (cyclicCharacters M n)

def cyclicFourierDftStatement : Prop :=
  ∀ {M : ℕ} [NeZero M] (f : ZMod M → ℂ) (n : ZMod M),
    cyclicFourier f n = ZMod.dft f n / (M : ℂ)

def cyclicInversionStatement : Prop :=
  ∀ {M : ℕ} [NeZero M] (f : ZMod M → ℂ) (x : ZMod M),
    f x = ∑ n : ZMod M, cyclicFourier f n * cyclicCharacters M n x

def cyclicParsevalStatement : Prop :=
  ∀ {M : ℕ} [NeZero M] (f : ZMod M → ℂ),
    (∑ n : ZMod M, ‖cyclicFourier f n‖ ^ 2) =
      finiteAverage Finset.univ (fun x => ‖f x‖ ^ 2)

/-- Restriction and zero extension for the characters of a residue ring's unit group. -/
def dirichletEquivType :=
  ∀ (q : ℕ) [NeZero q], AddChar (Additive (ZMod q)ˣ) ℂ ≃ DirichletCharacter ℂ q

def dirichletEquiv : dirichletEquivType :=
  fun _ => (AddChar.toMonoidHomEquiv.trans MonoidHom.toHomUnitsMulEquiv.toEquiv).trans
    MulChar.equivToUnitHom.symm

def dirichletOfUnitStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : AddChar (Additive (ZMod q)ˣ) ℂ) (a : (ZMod q)ˣ),
    dirichletEquiv q χ (a : ZMod q) = χ (Additive.ofMul a)

def dirichletOffUnitsStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : AddChar (Additive (ZMod q)ˣ) ℂ) (a : ZMod q),
    ¬IsUnit a → dirichletEquiv q χ a = 0

end

end FiniteFourierSpec
end LocalUniformity
