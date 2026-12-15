import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.FiniteFourier

open LocalUniformity

namespace OrdinaryV89.ApFourierSpec

noncomputable section

universe u v

def coefficientType :=
  ∀ {G : Type u} [AddCommGroup G] [Fintype G], (G → ℂ) → AddChar G ℂ → ℂ

def coefficient : coefficientType.{u} :=
  FiniteFourierSpec.coefficient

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
  FiniteFourierSpec.cyclicCharacters

def cyclicPhaseStatement : Prop :=
  ∀ (M : ℕ) [NeZero M] (n x : ℤ), cyclicCharacters M (n : ZMod M) (x : ZMod M) =
    additivePhase ((n : ℝ) * (x : ℝ) / (M : ℝ))

def cyclicFourierType :=
  ∀ {M : ℕ} [NeZero M], (ZMod M → ℂ) → ZMod M → ℂ

def cyclicFourier : cyclicFourierType :=
  FiniteFourierSpec.cyclicFourier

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
  FiniteFourierSpec.dirichletEquiv

def dirichletOfUnitStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : AddChar (Additive (ZMod q)ˣ) ℂ) (a : (ZMod q)ˣ),
    dirichletEquiv q χ (a : ZMod q) = χ (Additive.ofMul a)

def dirichletOffUnitsStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : AddChar (Additive (ZMod q)ˣ) ℂ) (a : ZMod q),
    ¬IsUnit a → dirichletEquiv q χ a = 0

def translationUnitaryStatement : Prop :=
  ∀ {G : Type u} [AddCommGroup G] [Fintype G] (a : G) (f g : G → ℂ),
    finiteAverage Finset.univ (fun x => f (x + a) * conjugate (g (x + a))) =
      finiteAverage Finset.univ (fun x => f x * conjugate (g x))

def jointEigenbasisStatement : Prop := by
  classical
  exact ∀ {G : Type u} [AddCommGroup G] [Fintype G],
    ∃ b : Module.Basis (AddChar G ℂ) ℂ (G → ℂ),
      (∀ χ, b χ = ⇑χ) ∧
      (∀ χ a x, b χ (x + a) = χ a * b χ x) ∧
      (∀ χ ψ, finiteAverage Finset.univ (fun x => b χ x * conjugate (b ψ x)) =
        if χ = ψ then 1 else 0)

def jointEigenvectorStatement : Prop :=
  ∀ {G : Type u} [AddCommGroup G] [Finite G] (f : G → ℂ) (eigenvalue : G → ℂ),
    f ≠ 0 → (∀ a x, f (x + a) = eigenvalue a * f x) →
      f 0 ≠ 0 ∧ ∃ χ : AddChar G ℂ,
        (∀ a, eigenvalue a = χ a) ∧ (∀ x, f x = f 0 * χ x) ∧ (∀ a, ‖χ a‖ = 1)

def geometricSumStatement : Prop :=
  ∀ (d : ℕ) [NeZero d] (a : ℤ),
    (d : ℂ)⁻¹ * ∑ j ∈ Finset.range d, additivePhase ((a : ℝ) * (j : ℝ) / (d : ℝ)) =
      if (d : ℤ) ∣ a then 1 else 0

def productCharactersStatement : Prop :=
  ∀ {ι : Type u} [Fintype ι] (G : ι → Type v) [∀ i, AddCommGroup (G i)]
    [∀ i, Fintype (G i)],
    ∃ e : (∀ i, AddChar (G i) ℂ) ≃ AddChar (∀ i, G i) ℂ,
      ∀ χ x, e χ x = ∏ i, χ i (x i)

def unitsOneStatement : Prop :=
  ∀ a : (ZMod 1)ˣ, a = 1

end

end OrdinaryV89.ApFourierSpec
