import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_08_Split
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C03_05_Points
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient

open scoped TensorProduct

namespace JointGeometry

open MvPolynomial

private noncomputable def polynomialQuotientBaseChange
    {K L σ : Type*} [Field K] [Field L] [Algebra K L]
    (I : Ideal (MvPolynomial σ K)) :
    L ⊗[K] (MvPolynomial σ K ⧸ I) ≃ₐ[L]
      (MvPolynomial σ L ⧸ I.map (MvPolynomial.map (algebraMap K L))) := by
  let e := algebraTensorAlgEquiv (σ := σ) K L
  refine (Algebra.TensorProduct.tensorQuotientEquiv L (MvPolynomial σ K) L I).trans
    (Ideal.quotientEquivAlg _ _ e ?_)
  change I.map (MvPolynomial.map (algebraMap K L)) =
    (I.map (Algebra.TensorProduct.includeRight (R := K) (A := L)).toRingHom).map e.toRingHom
  rw [Ideal.map_map (Algebra.TensorProduct.includeRight (R := K) (A := L)).toRingHom
    e.toRingHom]
  congr 1
  apply RingHom.ext
  intro p
  change MvPolynomial.map (algebraMap K L) p = e (1 ⊗ₜ[K] p)
  simp [e]

private theorem polynomialQuotientBaseChange_tmul
    {K L σ : Type*} [Field K] [Field L] [Algebra K L]
    (I : Ideal (MvPolynomial σ K)) (c : L) (p : MvPolynomial σ K) :
    polynomialQuotientBaseChange I (c ⊗ₜ[K] Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk _ (c • MvPolynomial.map (algebraMap K L) p) := by
  simp only [polynomialQuotientBaseChange, AlgEquiv.trans_apply,
    Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul, Ideal.quotientEquivAlg_mk,
    algebraTensorAlgEquiv_tmul]

private theorem aeval_map_coefficients
    {K L σ : Type*} [Field K] [Field L] [Algebra K L]
    (a : σ → L) (p : MvPolynomial σ K) :
    aeval (R := L) a (MvPolynomial.map (algebraMap K L) p) = aeval a p := by
  change eval a (MvPolynomial.map (algebraMap K L) p) =
    eval₂ (algebraMap K L) a p
  rw [eval_map]

private theorem finiteRadicalQuotientEvaluation
    {L σ : Type*} [Field L] [IsAlgClosed L] [Finite σ]
    (J : Ideal (MvPolynomial σ L)) (V : Set (σ → L))
    (hV : V = zeroLocus L J) (hfin : V.Finite) (hrad : J.IsRadical) :
    ∃ e : (MvPolynomial σ L ⧸ J) ≃ₐ[L] (V → L),
      ∀ (p : MvPolynomial σ L) (a : V), e (Ideal.Quotient.mk J p) a = aeval a.val p := by
  classical
  let := hfin.fintype
  let f : MvPolynomial σ L →ₐ[L] (V → L) := AlgHom.pi fun a : V => aeval a.val
  have hker : RingHom.ker f = J := by
    calc
      RingHom.ker f = vanishingIdeal L V := by
        ext p
        exact ⟨fun h a ha => congrFun (RingHom.mem_ker.mp h) ⟨a, ha⟩,
          fun h => RingHom.mem_ker.mpr (funext fun a => h a.val a.property)⟩
      _ = J := by rw [hV, vanishingIdeal_zeroLocus_eq_radical, hrad.radical]
  let m (a : V) : Ideal (MvPolynomial σ L) := vanishingIdeal L {a.val}
  have hcoprime : Pairwise (fun a b : V => IsCoprime (m a) (m b)) := by
    intro a b hab
    have : (m a).IsMaximal := by dsimp [m]; infer_instance
    have : (m b).IsMaximal := by dsimp [m]; infer_instance
    apply Ideal.isCoprime_of_isMaximal
    intro heq
    apply hab
    apply Subtype.ext
    funext i
    have ha : X i - C (a.val i) ∈ m a := by
      change _ ∈ vanishingIdeal L {a.val}
      rw [mem_vanishingIdeal_singleton_iff]
      simp
    rw [heq] at ha
    change _ ∈ vanishingIdeal L {b.val} at ha
    rw [mem_vanishingIdeal_singleton_iff] at ha
    symm
    simpa [sub_eq_zero] using ha
  have hsurj : Function.Surjective f := by
    intro v
    obtain ⟨q, hq⟩ := Ideal.quotientInfToPiQuotient_surj hcoprime
      (fun a => Ideal.Quotient.mk (m a) (C (v a)))
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨p, funext fun a => ?_⟩
    have ha := congrFun hq a
    rw [Ideal.quotientInfToPiQuotient_mk'] at ha
    let g : (MvPolynomial σ L ⧸ m a) →ₐ[L] L :=
      Ideal.Quotient.liftₐ (m a) (aeval a.val) fun p hp =>
        (mem_vanishingIdeal_singleton_iff _ _).mp hp
    have he := congrArg g ha
    change aeval a.val p = aeval a.val (C (v a)) at he
    simpa [f] using he
  refine ⟨(Ideal.quotientEquivAlgOfEq L hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj), ?_⟩
  intro p a
  simp [f]

/-- After base change to the algebraic closure, evaluation identifies a
geometrically reduced finite quotient with the functions on its geometric points.
The number of such points is the dimension over the original field. -/
theorem geometricQuotientSplitsByEvaluation
    (K σ : Type*) [Field K] [Finite σ] [Nonempty σ]
    (I : Ideal (MvPolynomial σ K))
    (hfin : Module.Finite K (MvPolynomial σ K ⧸ I))
    (_hpos : 0 < Module.finrank K (MvPolynomial σ K ⧸ I))
    (hred : IsReduced (AlgebraicClosure K ⊗[K] (MvPolynomial σ K ⧸ I))) :
    (zeroLocus (AlgebraicClosure K) I).Finite ∧
    Nat.card (zeroLocus (AlgebraicClosure K) I) =
      Module.finrank K (MvPolynomial σ K ⧸ I) ∧
    ∃ e : (AlgebraicClosure K ⊗[K] (MvPolynomial σ K ⧸ I)) ≃ₐ[AlgebraicClosure K]
        (zeroLocus (AlgebraicClosure K) I → AlgebraicClosure K),
      ∀ (c : AlgebraicClosure K) (p : MvPolynomial σ K)
        (a : zeroLocus (AlgebraicClosure K) I),
        e (c ⊗ₜ[K] Ideal.Quotient.mk I p) a = c * aeval a.val p := by
  let L := AlgebraicClosure K
  let V := zeroLocus L I
  have hVfin : V.Finite := (finiteQuotientIffFiniteZeroLocus K σ I).mp hfin
  let J := I.map (MvPolynomial.map (algebraMap K L))
  let e₀ := polynomialQuotientBaseChange (L := L) I
  have hrad : J.IsRadical := (Ideal.isRadical_iff_quotient_reduced J).mpr
    (isReduced_of_injective e₀.symm e₀.symm.injective)
  have hV : V = zeroLocus L J := by
    ext a
    constructor
    · intro ha
      have hle : J ≤ RingHom.ker (aeval (R := L) a) := by
        apply Ideal.map_le_iff_le_comap.mpr
        intro p hp
        exact RingHom.mem_ker.mpr ((aeval_map_coefficients a p).trans (ha p hp))
      exact fun p hp => RingHom.mem_ker.mp (hle hp)
    · intro ha p hp
      exact (aeval_map_coefficients a p).symm.trans (ha _ (Ideal.mem_map_of_mem _ hp))
  obtain ⟨e₁, he₁⟩ := finiteRadicalQuotientEvaluation J V hV hVfin hrad
  let e := e₀.trans e₁
  refine ⟨hVfin, ?_, e, ?_⟩
  · let := hVfin.fintype
    change Nat.card V = Module.finrank K (MvPolynomial σ K ⧸ I)
    rw [Nat.card_eq_fintype_card, ← Module.finrank_fintype_fun_eq_card L,
      ← e.toLinearEquiv.finrank_eq, Module.finrank_baseChange]
  · intro c p a
    change e₁ (polynomialQuotientBaseChange (L := L) I (c ⊗ₜ[K] Ideal.Quotient.mk I p)) a = _
    rw [polynomialQuotientBaseChange_tmul, he₁, map_smul, smul_eq_mul, aeval_map_coefficients]

end JointGeometry
