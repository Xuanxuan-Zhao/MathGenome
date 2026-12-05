import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.ElementaryFactorDuals
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.ProductDual
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.ElementaryDuality

/-! Compact-open duality and bidual evaluation for the elementary abelian models. -/

namespace AN06.Groups

open Specs.AN06.Groups (ElementaryFactor)
open private dualCongr from MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.ProductDual

/-- A perfect pairing in both orders identifies bidual evaluation with transport of the
isomorphism coming from the transposed pairing. -/
private theorem biduality_of_transposed_pairings {G P : Type*}
    [Monoid G] [TopologicalSpace G] [Monoid P] [TopologicalSpace P]
    (d : P ≃ₜ* CharacterGroup G) (e : G ≃ₜ* CharacterGroup P)
    (h : ∀ (x : G) (t : P), e x t = d t x) :
    ∃ b : G ≃ₜ* CharacterGroup (CharacterGroup G), ∀ x, b x = bidualEval x := by
  refine ⟨e.trans (dualCongr d), fun x => PontryaginDual.ext fun χ => ?_⟩
  change e x (d.symm χ) = χ x
  rw [h, d.apply_symm_apply]

/-- The Fourier pairing gives the topological group isomorphism from the elementary
parameter group to the compact-open dual. -/
noncomputable def elementaryDualEquiv (m : ElementaryFactor) :
    m.dual.Carrier ≃ₜ* CharacterGroup m.Carrier := by
  cases m with
  | real => exact realDualEquiv
  | circle => exact circleDualEquiv
  | lattice => exact latticeDualEquiv
  | cyclic N h =>
      letI : NeZero N := ⟨Nat.ne_of_gt h⟩
      exact cyclicDualEquiv N

@[simp]
theorem elementaryDualEquiv_apply (m : ElementaryFactor) (t : m.dual.Carrier) :
    elementaryDualEquiv m t = m.character t := by
  cases m <;> rfl

theorem elementaryFactorDuality : Specs.AN06.Groups.elementaryFactorDualityProp := by
  intro m
  refine ⟨⟨elementaryDualEquiv m, elementaryDualEquiv_apply m⟩, ?_⟩
  cases m with
  | real =>
      apply biduality_of_transposed_pairings realDualEquiv realDualEquiv
      intro x t
      simp only [realDualEquiv_apply, realCharacter_apply, mul_right_comm]
  | circle =>
      exact biduality_of_transposed_pairings circleDualEquiv latticeDualEquiv (fun _ _ => rfl)
  | lattice =>
      exact biduality_of_transposed_pairings latticeDualEquiv circleDualEquiv (fun _ _ => rfl)
  | cyclic N h =>
      let : NeZero N := ⟨Nat.ne_of_gt h⟩
      exact biduality_of_transposed_pairings (cyclicDualEquiv N) (cyclicDualEquiv N)
        (cyclicCharacter_apply_comm N)

theorem elementaryProductDuality : Specs.AN06.Groups.elementaryProductDualityProp := by
  classical
  intro ι _ m
  let G := fun i => (m i).Carrier
  let ePi : (∀ i, (m i).dual.Carrier) ≃ₜ* (∀ i, CharacterGroup (G i)) :=
    ContinuousMulEquiv.mk' (Homeomorph.piCongrRight fun i => (elementaryDualEquiv (m i)).toHomeomorph)
      (fun x y => funext fun i => map_mul (elementaryDualEquiv (m i)) (x i) (y i))
  constructor
  · refine ⟨ePi.trans (productDual G).symm, fun t x => ?_⟩
    change (productDual G).symm (fun i => elementaryDualEquiv (m i) (t i)) x = _
    simp only [productDual_symm_apply, elementaryDualEquiv_apply]
  · choose b hb using fun i => (elementaryFactorDuality (m i)).2
    exact productBiduality ι G b hb

end AN06.Groups
