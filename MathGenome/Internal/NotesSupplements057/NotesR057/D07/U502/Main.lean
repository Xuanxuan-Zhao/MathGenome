import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D07.U502.Main
import MathGenome.Internal.D07.Ch22.LocalizationUniversal
import Mathlib.Algebra.Polynomial.Monic

namespace NotesR057.D07.U502

open Specs.D07.Ch22.LocalizationUniversal D07.Ch22.LocalizationUniversal Polynomial

universe u

/-- R057-D07-502. The projection onto the x-axis detects every power of x. -/
theorem crossingLocalization : Specs.NotesR057.D07.U502.CrossingLocalization.{u} := by
  intro k _ _
  let f : MvPolynomial (Fin 2) k →+* Polynomial k :=
    MvPolynomial.eval₂Hom C (fun i => if i = 0 then X else 0)
  have h : CrossingIdeal k ≤ RingHom.ker f := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    simp [f]
  let ev : CrossingRing k →+* Polynomial k := Ideal.Quotient.lift _ f h
  have hx : ev (crossingX k) = X := by
    change f (MvPolynomial.X 0) = X
    simp [f]
  have hp : ∀ n : ℕ, crossingX k ^ n ≠ 0 := by
    intro n hn
    apply (monic_X_pow (R := k) n).ne_zero
    simpa only [map_pow, hx, map_zero] using congrArg ev hn
  refine ⟨⟨ev, hx, ?_, ?_⟩, hp, ?_, (zeroDivisorExample k).2⟩
  · change f (MvPolynomial.X 1) = 0
    simp [f]
  · intro a
    change f (MvPolynomial.C a) = C a
    simp [f]
  · apply (nonzeroIff _ _).mpr
    rintro ⟨n, hn⟩
    exact hp n hn

/-- R057-D07-502. A nilpotent denominator collapses the entire ring. -/
theorem nilpotentLocalization : Specs.NotesR057.D07.U502.NilpotentLocalization.{u} := by
  intro R _ _ a ha
  obtain ⟨n, hn⟩ := ha
  have hs : Subsingleton (Localization (Submonoid.powers a)) :=
    (zeroRingIff R _).mpr ⟨n, hn⟩
  exact ⟨hs, fun hinj => zero_ne_one (hinj (Subsingleton.elim _ _))⟩

end NotesR057.D07.U502
