import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_05_Points
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

namespace JointGeometry

open MvPolynomial

/-- A polynomial quotient is finite-dimensional over its coefficient field if and
only if its system of equations has finitely many solutions in the algebraic closure. -/
theorem finiteQuotientIffFiniteZeroLocus (K σ : Type*) [Field K] [Finite σ]
    (I : Ideal (MvPolynomial σ K)) :
    Module.Finite K (MvPolynomial σ K ⧸ I) ↔
      (zeroLocus (AlgebraicClosure K) I).Finite := by
  classical
  let L := AlgebraicClosure K
  let q := Ideal.Quotient.mkₐ K I
  let x : σ → MvPolynomial σ K ⧸ I := fun i => q (X i)
  constructor
  · intro h
    -- Each coordinate of a solution is a root of a fixed monic polynomial.
    have hcoord (i : σ) : IsIntegral K (x i) := IsIntegral.of_finite K _
    choose p hpMonic hpZero using hcoord
    let roots (i : σ) : Set L := ↑((p i).aroots L).toFinset
    have hfinite (i : σ) : (roots i).Finite := Finset.finite_toSet _
    refine (Set.Finite.pi' hfinite).subset ?_
    intro a ha i
    let e := Ideal.Quotient.liftₐ I (aeval a) (mem_zeroLocus_iff.mp ha)
    have he : e (x i) = a i := by
      change (e.comp q) (X i) = a i
      rw [Ideal.Quotient.liftₐ_comp, aeval_X]
    change a i ∈ roots i
    simp only [roots, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_aroots]
    refine ⟨(hpMonic i).ne_zero, ?_⟩
    have hz : Polynomial.aeval (x i) (p i) = 0 := hpZero i
    rw [← he, Polynomial.aeval_algHom_apply, hz, map_zero]
  · intro h
    -- Use minimal polynomials over K of the coordinates at the finitely many points.
    have hcoord (i : σ) : IsIntegral K (x i) := by
      let points := h.toFinset
      let p : Polynomial K := ∏ a ∈ points, minpoly K (a i)
      have hp : p.Monic := Polynomial.monic_prod_of_monic _ _ fun a _ =>
        minpoly.monic (Algebra.IsIntegral.isIntegral (a i))
      have hv : Polynomial.aeval (X i) p ∈ vanishingIdeal K (zeroLocus L I) := by
        apply mem_vanishingIdeal_iff.mpr
        intro a ha
        rw [← Polynomial.aeval_algHom_apply, aeval_X]
        change Polynomial.aeval (a i) (∏ b ∈ points, minpoly K (b i)) = 0
        rw [map_prod]
        exact Finset.prod_eq_zero (h.mem_toFinset.mpr ha) (minpoly.aeval K (a i))
      rw [vanishingIdeal_zeroLocus_eq_radical] at hv
      obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hv
      refine ⟨p ^ m, hp.pow m, ?_⟩
      change Polynomial.aeval (q (X i)) (p ^ m) = 0
      rw [Polynomial.aeval_algHom_apply, map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
    -- The quotient is generated as an algebra by these integral coordinate classes.
    have hgen : Algebra.adjoin K (Set.range x) = ⊤ := by
      have hsurj : Function.Surjective q := Ideal.Quotient.mk_surjective
      rw [show Set.range x = q '' Set.range X from Set.range_comp q X,
        ← AlgHom.map_adjoin, adjoin_range_X, Algebra.map_top,
        (AlgHom.range_eq_top q).mpr hsurj]
    rw [Module.finite_def]
    have hfg := fg_adjoin_of_finite (Set.finite_range x) (by
      rintro _ ⟨i, rfl⟩
      exact hcoord i)
    rw [hgen] at hfg
    exact hfg

end JointGeometry
