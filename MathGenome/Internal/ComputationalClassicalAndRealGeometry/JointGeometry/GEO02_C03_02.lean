import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C03_02_Closure
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C03_02_Finite
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_02
import Mathlib.RingTheory.Ideal.GoingUp

namespace JointGeometry.ProjectedFiber

open Specs.ProjectedFiber Specs.ProjectedFinite
open VariableBlocks

theorem projectedClosure : projectedClosureType :=
  fun I => ProjectedClosure.closureProjectionEqZeroLocusContraction I

/-- A point over an algebraically closed field extends along an integral injection
when the base point map is split by the coefficient field. -/
private theorem extendPoint
    {A B K : Type*} [CommRing A] [CommRing B] [Field K] [IsAlgClosed K]
    (i : A →+* B) (e : A →+* K) (s : K →+* A)
    (hs : e.comp s = RingHom.id K)
    (hi : Function.Injective i) (hint : i.IsIntegral) :
    ∃ v : B →+* K, v.comp i = e := by
  let : Algebra A B := i.toAlgebra
  let : Algebra.IsIntegral A B := ⟨hint⟩
  have he (k : K) : e (s k) = k := RingHom.congr_fun hs k
  let : (RingHom.ker e).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective e (fun k => ⟨s k, he k⟩)
  have hker : RingHom.ker (algebraMap A B) ≤ RingHom.ker e := by
    change RingHom.ker i ≤ RingHom.ker e
    rw [(RingHom.injective_iff_ker_eq_bot i).mp hi]
    exact bot_le
  obtain ⟨M, hM, hMunder⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (RingHom.ker e) hker
  let : M.IsMaximal := hM
  let q := Ideal.Quotient.mk M
  let kmap := (q.comp i).comp s
  -- In the residue field, each base element agrees with its evaluated scalar.
  have hcomp : kmap.comp e = q.comp i := by
    ext1 x
    change q (i (s (e x))) = q (i x)
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    change s (e x) - x ∈ M.under A
    rw [hMunder, RingHom.mem_ker, map_sub, he, sub_self]
  have hkmap : kmap.IsIntegral := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := M) x
    have hy := (hint y).map q
    rw [← hcomp] at hy
    exact hy.of_comp
  let eqv := RingEquiv.ofBijective kmap
    (IsAlgClosed.ringHom_bijective_of_isIntegral kmap hkmap)
  refine ⟨eqv.symm.toRingHom.comp q, ?_⟩
  ext1 x
  change eqv.symm (q (i x)) = e x
  calc
    eqv.symm (q (i x)) = eqv.symm (kmap (e x)) :=
      congrArg eqv.symm (RingHom.congr_fun hcomp x).symm
    _ = e x := eqv.symm_apply_apply (e x)

private theorem liftOfMemIdeal
    {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (f : MvPolynomial (Fin (n + 1)) K) (hf : f ∈ I)
    (hd : 0 < (lastVariable K n f).natDegree)
    (a : Fin n → K) (ha : a ∈ zeroLocus K (contraction (m := n) (r := 1) I))
    (hc : MvPolynomial.aeval a (leadingCoefficient f) ≠ 0) :
    ∃ b : K, appendPoint a b ∈ zeroLocus K I := by
  let c := leadingCoefficient f
  let qA := Ideal.Quotient.mk (Specs.VariableBlocks.contractionValue (m := n) (r := 1) I)
  let jA := algebraMap (Base I) (LocalBase I c)
  let jB := algebraMap (Joint I) (LocalJoint I c)
  let i := localizedInclusion I c
  let e₀ : Base I →+* K :=
    Ideal.Quotient.lift _ (MvPolynomial.aeval a).toRingHom (fun p hp => ha p hp)
  have hunit : IsUnit (e₀ (baseClass I c)) := isUnit_iff_ne_zero.mpr hc
  let e : LocalBase I c →+* K := IsLocalization.Away.lift (baseClass I c) hunit
  have he (p : MvPolynomial (Fin n) K) :
      e (jA (qA p)) = MvPolynomial.aeval a p :=
    IsLocalization.Away.lift_eq (baseClass I c) hunit (qA p)
  let s := (jA.comp qA).comp MvPolynomial.C
  have hs : e.comp s = RingHom.id K := by
    ext1 k
    change e (jA (qA (MvPolynomial.C k))) = k
    rw [he, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]
  obtain ⟨v, hv⟩ := extendPoint i e s hs (ProjectedFinite.localizedInclusionInjective I c)
    (ProjectedFinite.localizedInclusionFinite I f hf hd).to_isIntegral
  let g := v.comp (jB.comp (Ideal.Quotient.mk I))
  have hret (p : MvPolynomial (Fin n) K) :
      g (inclusion K n 1 p) = MvPolynomial.aeval a p := by
    change v (jB (Ideal.Quotient.mk I (inclusion K n 1 p))) = _
    rw [← ProjectedFinite.quotientInclusion_baseClass I p,
      ← ProjectedFinite.localizedInclusion_algebraMap I c (qA p)]
    exact (RingHom.congr_fun hv (jA (qA p))).trans (he p)
  let b := g (MvPolynomial.X (Fin.last n))
  have hg : g = (MvPolynomial.aeval (appendPoint a b)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro k
      simpa using hret (MvPolynomial.C k)
    · intro j
      refine Fin.lastCases ?_ (fun l => ?_) j
      · change b = MvPolynomial.aeval (appendPoint a b) (MvPolynomial.X (Fin.last n))
        simp
      · have hx : inclusion K n 1 (MvPolynomial.X l) = MvPolynomial.X l.castSucc :=
          MvPolynomial.rename_X _ _
        simpa [hx] using hret (MvPolynomial.X l)
  refine ⟨b, fun p hp => ?_⟩
  change (MvPolynomial.aeval (appendPoint a b)).toRingHom p = 0
  rw [← hg]
  change v (jB (Ideal.Quotient.mk I p)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero, map_zero]

theorem liftOfLeadingCoefficient : liftOfLeadingCoefficientType := by
  intro K _ _ n s f a I ha h
  obtain ⟨j, hd, hc⟩ := h
  exact liftOfMemIdeal I (f j) (Ideal.subset_span ⟨j, rfl⟩) hd a ha hc

end JointGeometry.ProjectedFiber
