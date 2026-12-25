import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C02_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RealRadical
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C02_04
import Mathlib.RingTheory.Polynomial.Basic

namespace JointGeometry.GEO13_C02_05

open JointGeometry.GEO13
open Specs.JointGeometry.GEO13_C02_04 (Comparison)
open MvPolynomial (zeroLocus vanishingIdeal)

universe u

private theorem isRealIdeal_vanishingIdeal {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} (V : Set (Fin n → R)) :
    IsRealIdeal (vanishingIdeal R V) := by
  intro k a ha j x hx
  have hsum := MvPolynomial.mem_vanishingIdeal_iff.mp ha x hx
  simp only [map_sum, map_pow] at hsum
  exact (Finset.sum_sq_eq_zero_iff Finset.univ _).mp hsum j (Finset.mem_univ j)

private theorem exists_strict_comparison {A : Type*} [CommRing A] {P : Set A}
    (hP : IsPrimeCone P) {f : A} (hf : f ∉ coneSupport P) :
    ∃ s : Comparison, s.holdsAtCone P f ∧
      ∀ {K : Type u} [Field K] [LinearOrder K] (a : K), s.holds a → a ≠ 0 := by
  rcases hP.2.1 f with hfP | hnegP
  · exact ⟨.gt, ⟨hfP, fun h => hf ⟨hfP, h⟩⟩, fun _ h => ne_of_gt h⟩
  · exact ⟨.lt, ⟨hnegP, fun h => hf ⟨h, hnegP⟩⟩, fun _ h => ne_of_lt h⟩

theorem realNullstellensatz : Specs.JointGeometry.GEO13_C02_05.RealNullstellensatz.{u} := by
  classical
  intro R _ _ _ _ n I
  change _ = realRadical I
  rw [realRadical_eq_prime_intersection]
  refine congrArg (fun J : Ideal (MvPolynomial (Fin n) R) => (J : Set (MvPolynomial (Fin n) R))) ?_
  apply le_antisymm
  · intro f hf
    by_contra h
    change f ∉ sInf _ at h
    rw [Ideal.mem_sInf] at h
    push Not at h
    obtain ⟨p, ⟨hIp, hp, order, ordered⟩, hfp⟩ := h
    let o : ResidueOrder (MvPolynomial (Fin n) R) := ⟨p, hp, order, ordered⟩
    let P := residuePullback o
    have hP : IsPrimeCone P := residuePullback_bijOn.mapsTo (Set.mem_univ o)
    have hsupp : (p : Set (MvPolynomial (Fin n) R)) = coneSupport P :=
      residuePullback_support o
    have hfsupp : f ∉ coneSupport P := hsupp ▸ hfp
    obtain ⟨s, hs, hs_ne⟩ := exists_strict_comparison hP hfsupp
    obtain ⟨k, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
      (IsNoetherian.noetherian I)
    change Ideal.span (Set.range g) = I at hg
    have hgP (j : Fin k) : Comparison.holdsAtCone P Comparison.eq (g j) := by
      change g j ∈ coneSupport P
      rw [← hsupp]
      exact hIp (hg ▸ Ideal.subset_span (Set.mem_range_self j))
    let polys : Fin (k + 1) → MvPolynomial (Fin n) R := Fin.cons f g
    let signs : Fin (k + 1) → Comparison := Fin.cons s (fun _ => Comparison.eq)
    have htests (j : Fin (k + 1)) :
        Comparison.holdsAtCone P (signs j) (polys j) := by
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa [polys, signs] using hs
      · simpa [polys, signs] using hgP i
    obtain ⟨x, hx⟩ := GEO13_C02_04.primeConeSigns P hP polys signs htests
    have hxV : x ∈ zeroLocus R I := by
      rw [← hg, MvPolynomial.zeroLocus_span]
      rintro _ ⟨j, rfl⟩
      have hj := hx j.succ
      simpa only [polys, signs, Fin.cons_succ, Comparison.holds, MvPolynomial.aeval_eq_eval] using hj
    have hfx : s.holds (MvPolynomial.eval x f) := by
      simpa [polys, signs] using hx 0
    exact hs_ne _ hfx (MvPolynomial.mem_vanishingIdeal_iff.mp hf x hxV)
  · exact (realRadical_isLeast I).2
      ⟨MvPolynomial.le_vanishingIdeal_zeroLocus I, isRealIdeal_vanishingIdeal _⟩

end JointGeometry.GEO13_C02_05
