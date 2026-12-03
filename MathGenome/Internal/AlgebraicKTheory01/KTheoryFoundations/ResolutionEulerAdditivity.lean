import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ResolutionEulerIndependence
import MathGenome.Internal.AlgebraCore.P103.Ch10.Horseshoe
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ResolutionEulerAdditivity

/-! Additivity of the Euler class of finite projective resolutions. -/

open scoped BigOperators

universe u v

namespace KTheoryFoundations.FiniteProjectiveResolution

/-- In a short exact sequence, finite projective resolutions of the ends give a
finite projective resolution of the middle. Its Euler class is the sum of
the Euler classes of the ends, for any choice of the middle resolution. -/
theorem euler_additivity {R : Type u} [Ring R] {L M N : Type v}
    [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    [Module Rᵐᵒᵖ L] [Module Rᵐᵒᵖ M] [Module Rᵐᵒᵖ N]
    (i : L →ₗ[Rᵐᵒᵖ] M) (p : M →ₗ[Rᵐᵒᵖ] N)
    (hi : Function.Injective i) (hex : Function.Exact i p) (hp : Function.Surjective p)
    (P : FiniteProjectiveResolution R L) (Q : FiniteProjectiveResolution R N) :
    ∃ _ : FiniteProjectiveResolution R M,
      ∀ S : FiniteProjectiveResolution R M, S.euler = P.euler + Q.euler := by
  obtain ⟨H⟩ := P103.Ch10.Horseshoe.projective_horseshoe Rᵐᵒᵖ L M N i p hi hex hp
    P.resolution Q.resolution P.projective Q.projective
  let T : FiniteProjectiveResolution R M :=
    { resolution := H.middle
      projective := H.projective
      finite := fun n => by
        have := (FiniteProjective.directSum (P.term n) (Q.term n)).property.1
        exact Module.Finite.equiv (H.term n).symm
      length := max P.length Q.length
      zero_above := fun n hn => by
        have := P.zero_above n ((le_max_left _ _).trans hn)
        have := Q.zero_above n ((le_max_right _ _).trans hn)
        exact (H.term n).injective.subsingleton }
  have hterm (n : ℕ) : KZero.of (T.term n) = KZero.of (P.term n) + KZero.of (Q.term n) := by
    let D := FiniteProjective.directSum (P.term n) (Q.term n)
    have h : ProjectiveClass.of (T.term n) = ProjectiveClass.of D :=
      (ProjectiveClass.of_eq_iff (T.term n) D).2 ⟨H.term n⟩
    exact (congrArg KZero.ofClass h).trans (KZero.of_directSum _ _)
  refine ⟨T, fun S => (euler_eq S T).trans ?_⟩
  rw [euler_eq_sum_of_le P T.length (le_max_left _ _),
    euler_eq_sum_of_le Q T.length (le_max_right _ _)]
  change (∑ n ∈ Finset.range T.length, ((-1 : ℤ) ^ n) • KZero.of (T.term n)) = _
  simp only [hterm, smul_add, Finset.sum_add_distrib]

end KTheoryFoundations.FiniteProjectiveResolution
