import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C02_FINITE_QUOTIENT
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.FreeAnalyticQuotient
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_PREPARATION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GoodDirection
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot

noncomputable section
open Filter Topology Polynomial
namespace FourVolumes.AN05

theorem finiteQuotient : Expected.finiteQuotient := freeAnalyticQuotient

variable {n d : ℕ}

private lemma distinguishedFactor {P Q : (Rn n)[X]} (hp : Distinguished P d)
    (hq : Q.Monic) (hd : Q ∣ P) : Distinguished Q Q.natDegree := by
  obtain ⟨hm,rfl,h⟩ := hp
  let v := germValue (0 : Cn n)
  have hs : P.map v = X ^ P.natDegree := by
    ext i
    obtain hi | rfl | hi := lt_trichotomy i P.natDegree
    · simp [hi.ne,v,h i hi]
    · simp [hm]
    · simp [coeff_eq_zero_of_natDegree_lt hi,hi.ne']
  have hd' := Polynomial.map_dvd v hd
  rw [hs] at hd'
  obtain ⟨j,_,ha⟩ := (dvd_prime_pow prime_X _).mp hd'
  have eq := eq_of_monic_of_associated (hq.map v) (monic_X_pow j) ha
  have e := congrArg natDegree eq
  rw [hq.natDegree_map, natDegree_X_pow] at e
  refine ⟨hq,rfl,fun i hi => ?_⟩
  simpa [v, (hi.trans_eq e).ne] using congrArg (fun p : ℂ[X] => p.coeff i) eq

private lemma primeFactor {P Q : (Rn n)[X]} (hp : Distinguished P d)
    (hn : evalLast n P ≠ 0) (hq : Prime Q) (hd : Q ∣ P) : Prime (evalLast n Q) := by
  have hu : IsUnit Q.leadingCoeff := by
    obtain ⟨R,he⟩ := hd
    have h := hp.1.leadingCoeff
    rw [he,leadingCoeff_mul] at h
    exact isUnit_of_mul_isUnit_left (h.symm ▸ isUnit_one : IsUnit (Q.leadingCoeff * R.leadingCoeff))
  let F := Q * C (↑hu.unit⁻¹ : Rn n)
  have hm : F.Monic := monic_mul_C_of_leadingCoeff_mul_eq_one hu.mul_val_inv
  have ha : Associated Q F := associated_mul_unit_right _ _ (hu.unit⁻¹.isUnit.map C)
  have hf := ha.symm.dvd.trans hd
  have hn' : evalLast n F ≠ 0 := ne_zero_of_dvd_ne_zero hn (map_dvd (evalLast n) hf)
  let alg := ((Ideal.Quotient.mk (Ideal.span ({evalLast n F} : Set (Rn (n+1))))).comp (adjoinLast n)).toAlgebra
  obtain ⟨⟨e,_⟩,_⟩ := freeAnalyticQuotient F (distinguishedFactor hp hm hf)
  have := AdjoinRoot.isDomain_of_prime (ha.prime_iff.mp hq)
  apply (ha.map (evalLast n)).prime_iff.mpr
  apply (Ideal.span_singleton_prime hn').mp
  apply (Ideal.Quotient.isDomain_iff_prime _).mp
  exact Function.Injective.isDomain e.symm e.symm.injective

private lemma regularZero {g : Rn (n+1)} (hg : RegularInLast g 0) : IsUnit g := by
  obtain ⟨h,hn,he⟩ := hg
  rw [pow_zero,one_mul] at he
  obtain ⟨G,_,hG⟩ := g.property
  rw [← hG] at he
  have e := congrArg Germ.value he
  change G (Fin.snoc (0 : Cn n) (0 : ℂ)) = germValue 0 h at e
  have hz : (Fin.snoc (0 : Cn n) (0 : ℂ) : Cn (n+1)) = 0 := by
    ext i
    induction i using Fin.lastCases <;> simp
  rw [hz] at e
  apply (germUnit g).2
  change g.val.value ≠ 0
  rw [← hG, Germ.value_ofFun,e]
  exact hn

private lemma regularChange (f : Rn (n+1)) (hf : f ≠ 0) :
    ∃ e : Rn (n+1) ≃+* Rn (n+1), ∃ d, RegularInLast (e f) d := by
  obtain ⟨L,H⟩ := goodDirection (fun _ : Unit => f) (fun _ => hf)
  obtain ⟨g,hg,d,hd⟩ := H ()
  have hol (T : Cn (n+1) ≃L[ℂ] Cn (n+1)) : HolomorphicMapOn T Set.univ := by
    refine ⟨isOpen_univ, fun j => (holomorphicIff isOpen_univ).2 ?_⟩
    fun_prop
  obtain ⟨e,he⟩ := germChange L L.symm _ _ (hol L) (hol L.symm)
    (Set.mem_univ _) (Set.mem_univ _) (map_zero _) (map_zero _)
    (Eventually.of_forall fun z => L.symm_apply_apply z)
    (Eventually.of_forall fun z => L.apply_symm_apply z)
  have eq : e f = g := by
    obtain ⟨F,_,hF⟩ := f.property
    apply Subtype.ext
    rw [he f F hF,hg,← hF]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z => congrArg F (zero_add (L z)).symm
  exact ⟨e,d,eq.symm ▸ hd⟩

theorem germUFD (n : ℕ) : UniqueFactorizationMonoid (Rn n) := by
  induction n with
  | zero =>
    let e := RingEquiv.ofBijective (germValue (0 : Cn 0)) germZeroDim
    exact e.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  | succ n ih =>
    apply UniqueFactorizationMonoid.of_exists_prime_factors
    intro f hf
    by_cases hu : IsUnit f
    · exact ⟨0, by simp, by simpa using (associated_one_iff_isUnit.mpr hu).symm⟩
    obtain ⟨e,d,hd⟩ := regularChange f hf
    have pos : 1 ≤ d := Nat.pos_of_ne_zero fun hz => by
      subst d
      exact hu (by simpa using (regularZero hd).map e.symm)
    obtain ⟨⟨u,P⟩,⟨hunit,hp,he⟩,_⟩ := (weierstrassPreparation (e f) pos hd).1
    change e f = u * evalLast n P at he
    have hn : evalLast n P ≠ 0 := by
      intro h
      apply hf
      apply e.injective
      rw [he,h,mul_zero,map_zero]
    obtain ⟨s,hs,ha⟩ := UniqueFactorizationMonoid.exists_prime_factors P hp.1.ne_zero
    let v := e.symm.toRingHom.comp (evalLast n)
    refine ⟨s.map v, ?_, ?_⟩
    · intro b hb
      obtain ⟨Q,hQ,rfl⟩ := Multiset.mem_map.mp hb
      exact (MulEquiv.prime_iff e.symm).mpr
        (primeFactor hp hn (hs Q hQ) ((Multiset.dvd_prod hQ).trans ha.dvd))
    · rw [Multiset.prod_hom]
      apply (ha.map v).trans
      have h : Associated (evalLast n P) (e f) := by
        rw [he,mul_comm]
        exact associated_mul_unit_right _ _ hunit
      change Associated (e.symm (evalLast n P)) f
      simpa only [RingEquiv.symm_apply_apply] using h.map e.symm

theorem germIntegrallyClosed (n : ℕ) : IsIntegrallyClosed (Rn n) := by
  have := germUFD n
  exact UniqueFactorizationMonoid.instIsIntegrallyClosed

end FourVolumes.AN05
