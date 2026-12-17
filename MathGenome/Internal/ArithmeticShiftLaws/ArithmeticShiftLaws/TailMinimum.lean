import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.IntrinsicTail
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailMinimum

namespace ArithmeticShiftLaws

open GermsSpec (IntrinsicData)

private theorem avoids_empty (n : ℕ) : Avoids n ∅ :=
  fun _ h => (Finset.notMem_empty _ h).elim

private theorem empty_isPrimeSet : IsPrimeSet (∅ : Finset ℕ) :=
  fun p h => (Finset.notMem_empty p h).elim

private theorem one_supported (Q : Finset ℕ) : SupportedOnPrimes 1 Q :=
  fun _ hp hd => (hp.not_dvd_one hd).elim

/-- At the tail dimension, even the span after any finite prime exclusion
already fills the representing algebra. -/
private theorem spans_at_tail_dimension {F : ℕ → ℂ}
    {A : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {V : ℕ → A} {L : A →ₗ[ℂ] ℂ} (hrep : IsRepresentation F V L)
    (hd : Module.finrank ℂ A = Module.finrank ℂ (RowDual F)) :
    ∀ P : Finset ℕ, IsPrimeSet P → primeAvoidingSpan V P = ⊤ := by
  obtain ⟨Q, hQ, hmin⟩ := exists_minimal_stablePrimeSet V
  obtain ⟨W, hW⟩ := exists_stableSubalgebra V Q hrep.1 hQ
  obtain ⟨T⟩ := exists_tailIdentification F V L Q W hW hrep hQ
  let : FiniteDimensional ℂ W :=
    FiniteDimensional.of_injective W.val.toLinearMap Subtype.val_injective
  have hquot : Module.finrank ℂ (W ⧸ stableIdeal V L Q W) ≤ Module.finrank ℂ W :=
    LinearMap.finrank_le_finrank_of_surjective
      (f := (Ideal.Quotient.mkₐ ℂ (stableIdeal V L Q W)).toLinearMap)
      (Ideal.Quotient.mkₐ_surjective ℂ _)
  intro P hP
  apply Submodule.eq_top_of_finrank_eq
  refine (Submodule.finrank_le _).antisymm ?_
  calc
    Module.finrank ℂ A = Module.finrank ℂ (W ⧸ stableIdeal V L Q W) :=
      hd.trans T.dualEquiv.finrank_eq.symm
    _ ≤ Module.finrank ℂ W := hquot
    _ = Module.finrank ℂ (primeAvoidingSpan V Q) := by
      rw [← hW, Subalgebra.finrank_toSubmodule]
    _ ≤ Module.finrank ℂ (primeAvoidingSpan V P) := hmin P hP

private theorem empty_stable_of_full_spans {A : Type} [CommRing A] [Algebra ℂ A]
    {V : ℕ → A} (hspan : ∀ P : Finset ℕ, IsPrimeSet P → primeAvoidingSpan V P = ⊤) :
    IsStablePrimeSet V ∅ :=
  ⟨empty_isPrimeSet, fun P hP _ => (hspan P hP).trans (hspan ∅ empty_isPrimeSet).symm⟩

theorem minimumDimension_eq_tailRank_iff :
    TailMinimumSpec.minimumDimension_eq_tailRank_iffStatement := by
  intro F hF hr
  obtain ⟨Q₀, h₀, hB, hd, _, I, _⟩ := intrinsicDecomposition F hF hr
  constructor
  · intro hm
    obtain ⟨k, _, ⟨A, _, _, _, hA, V, L, hrep⟩, hk⟩ :=
      minimumDimension_attained F ((finiteCoprimeRank_iff_finiteMinimumDimension F).mp hr)
    have hdim : Module.finrank ℂ A = Module.finrank ℂ (RowDual F) :=
      ENat.natCast_inj.mp ((congrArg (fun n : ℕ => (n : ℕ∞)) hA).trans (hk.trans (hm.trans hd)))
    have hstable := empty_stable_of_full_spans (spans_at_tail_dimension hrep hdim)
    obtain ⟨W, hW⟩ := exists_stableSubalgebra V ∅ hrep.1 hstable
    obtain ⟨T⟩ := exists_tailIdentification F V L ∅ W hW hrep hstable
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact hp.2 (T.regular p hp.1 (Finset.notMem_empty _))
  · intro he
    let := I.toGermAlgebra.toCommRing
    let := I.toGermAlgebra.toAlgebra
    let : FiniteDimensional ℂ (RowDual F) := hB
    have h₀' : ((∅ : Finset ℕ) : Set ℕ) = exceptionalPrimes F := by simpa using he.symm
    let G := regularTailMap F I ∅
    let L : RowDual F →ₗ[ℂ] ℂ := LinearMap.applyₗ (R := ℂ) (row F 1)
    have hrep : IsRepresentation F G L := by
      refine ⟨(regularTailMap_spec F I ∅).1, ?_⟩
      intro n hn
      have h := regularTailMap_normal F I ∅ h₀' 1 n Nat.one_pos (one_supported ∅) hn
        (avoids_empty n)
      rw [one_mul] at h
      exact h
    have hpos : 0 < Module.finrank ℂ (RowDual F) := by
      have h := (one_le_tailRank hF).trans_eq hd
      exact Nat.pos_of_ne_zero (by
        intro hz
        simp [hz] at h)
    have hmin : minimumDimension F ≤ (Module.finrank ℂ (RowDual F) : ℕ∞) :=
      iInf_le_of_le _ (iInf_le _ ⟨hpos, ⟨RowDual F, inferInstance, inferInstance,
        inferInstance, rfl, G, L, hrep⟩⟩)
    exact (hmin.trans_eq hd.symm).antisymm
      ((tailRank_le_coprimeRank F).trans (coprimeRank_le_minimumDimension F))

theorem minimalRepresentation_equiv_intrinsic :
    TailMinimumSpec.minimalRepresentation_equiv_intrinsicStatement := by
  intro F hF hr he I A _ _ _ V L hrep hA
  obtain ⟨_, _, _, hd, _⟩ := intrinsicDecomposition F hF hr
  have hm := (minimumDimension_eq_tailRank_iff F hF hr).mpr he
  have hdim : Module.finrank ℂ A = Module.finrank ℂ (RowDual F) :=
    ENat.natCast_inj.mp (hA.trans (hm.trans hd))
  have hspan := spans_at_tail_dimension hrep hdim
  have hstable := empty_stable_of_full_spans hspan
  let W : Subalgebra ℂ A := ⊤
  have hW : W.toSubmodule = primeAvoidingSpan V ∅ := by
    rw [hspan ∅ empty_isPrimeSet]
    rfl
  obtain ⟨T⟩ := exists_tailIdentification F V L ∅ W hW hrep hstable
  let := I.toGermAlgebra.toCommRing
  let := I.toGermAlgebra.toAlgebra
  let eTop : W ≃ₐ[ℂ] A := Subalgebra.topEquiv
  let π := Ideal.Quotient.mkₐ ℂ (stableIdeal V L ∅ W)
  have hπs : Function.Surjective π := Ideal.Quotient.mkₐ_surjective ℂ _
  let : FiniteDimensional ℂ W :=
    FiniteDimensional.of_surjective eTop.symm.toLinearEquiv.toLinearMap eTop.symm.surjective
  let : FiniteDimensional ℂ (W ⧸ stableIdeal V L ∅ W) :=
    FiniteDimensional.of_surjective π.toLinearMap hπs
  have hdim' : Module.finrank ℂ W = Module.finrank ℂ (W ⧸ stableIdeal V L ∅ W) :=
    eTop.toLinearEquiv.finrank_eq.trans (hdim.trans T.dualEquiv.finrank_eq.symm)
  have hπi : Function.Injective π :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim'
      (f := π.toLinearMap)).mpr hπs
  let eQuot := AlgEquiv.ofBijective π ⟨hπi, hπs⟩
  have hAlg := tailAlgebra_unique T hstable hrep.1 I
  let eDual : (W ⧸ stableIdeal V L ∅ W) ≃ₐ[ℂ] RowDual F :=
    AlgEquiv.ofLinearEquiv T.dualEquiv T.unit_eq (fun x y => by
      change T.dualEquiv (x * y) = I.mul (T.dualEquiv x) (T.dualEquiv y)
      rw [hAlg, T.mul_eq])
  have h₀ : ((∅ : Finset ℕ) : Set ℕ) = exceptionalPrimes F := by simpa using he.symm
  refine ⟨eTop.symm.trans (eQuot.trans eDual), ?_, ?_⟩
  · intro n hn
    have hnquot := stableQuotientMap_of_avoids V L ∅ W hW n hn (avoids_empty n)
      (eTop.symm (V n)) rfl
    exact (congrArg T.dualEquiv hnquot.symm).trans
      (regularTailMap_agrees T hstable hrep.1 I ∅ h₀ n hn (avoids_empty n)).symm
  · intro x
    have h := T.row_apply 1 Nat.one_pos (one_supported ∅) 1 Nat.one_pos
      (avoids_empty 1) (T.dualEquiv (π (eTop.symm x)))
    change T.dualEquiv (π (eTop.symm x)) (row F 1) = _ at h
    rw [tailQuotientMap_one (L := L) hW empty_isPrimeSet hrep.1, one_mul,
      LinearEquiv.symm_apply_apply] at h
    refine h.trans ((stableQuotientForm_mk V L ∅ W 1 Nat.one_pos (one_supported ∅)
      (eTop.symm x)).trans ?_)
    change L (V 1 * x) = L x
    rw [hrep.1.1, one_mul]

end ArithmeticShiftLaws
