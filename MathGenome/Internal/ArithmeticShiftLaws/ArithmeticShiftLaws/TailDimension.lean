import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RegularExtension
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RankBound
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailDimension

namespace ArithmeticShiftLaws

open scoped Matrix

private theorem tailQuotient_finiteDimensional
    {A : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A) (L : A →ₗ[ℂ] ℂ) (Q : Finset ℕ) (W : Subalgebra ℂ A) :
    FiniteDimensional ℂ (W ⧸ stableIdeal V L Q W) := by
  let : FiniteDimensional ℂ W :=
    FiniteDimensional.of_injective W.val.toLinearMap Subtype.val_injective
  exact FiniteDimensional.of_surjective
    (Ideal.Quotient.mkₐ ℂ (stableIdeal V L Q W)).toLinearMap
    (Ideal.Quotient.mkₐ_surjective ℂ _)

private theorem exceptionalFinset_isPrimeSet {F : ℕ → ℂ} {Q₀ : Finset ℕ}
    (h₀ : (Q₀ : Set ℕ) = exceptionalPrimes F) : IsPrimeSet Q₀ := by
  intro p hp
  have he : p ∈ exceptionalPrimes F := h₀ ▸ (show p ∈ (Q₀ : Set ℕ) from hp)
  exact he.1

private theorem regularTailMap_pairing (F : ℕ → ℂ) (I : IntrinsicData F) (Q₀ : Finset ℕ)
    (h₀ : (Q₀ : Set ℕ) = exceptionalPrimes F) (a b : ℕ+)
    (hb : Avoids (b : ℕ) Q₀) (hab : (a : ℕ).Coprime b) :
    F ((a : ℕ) * (b : ℕ)) = regularTailMap F I Q₀ b (row F a) := by
  have h := regularTailMap_row F I Q₀ h₀ a b b.pos hb hab (rowEvalOne F)
  rw [I.mul_comm (regularTailMap F I Q₀ b), I.one_mul] at h
  exact (rowEvalOne_row F ⟨(a : ℕ) * (b : ℕ), Nat.mul_pos a.pos b.pos⟩).symm.trans h

theorem restrictedRank_le_intrinsicDimension :
    TailDimensionSpec.restrictedRank_le_intrinsicDimensionStatement := by
  classical
  intro A _ _ _ F V L Q W hW T _ _ _ I Q₀ h₀
  let := tailQuotient_finiteDimensional V L Q W
  let : FiniteDimensional ℂ (RowDual F) :=
    FiniteDimensional.of_surjective T.dualEquiv.toLinearMap T.dualEquiv.surjective
  unfold CoreSpec.restrictedCoprimeRank
  refine iSup_le fun m => iSup_le fun n => iSup_le fun a => iSup_le fun b =>
    iSup_le fun hab => ?_
  let E : RowDual F →ₗ[ℂ] (Fin m → ℂ) :=
    LinearMap.pi fun i => (Module.Dual.eval ℂ (rowSpace F)) (row F (a i))
  have hle : Submodule.span ℂ (Set.range (rectangleMatrix F a b).col) ≤ E.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine ⟨regularTailMap F I Q₀ (b j), ?_⟩
    funext i
    exact (regularTailMap_pairing F I Q₀ h₀ (a i) (b j) (hab.2 j) (hab.1 i j)).symm
  have hr : (rectangleMatrix F a b).rank ≤ Module.finrank ℂ (RowDual F) :=
    (rectangleMatrix F a b).rank_eq_finrank_span_cols.trans_le
      ((Submodule.finrank_mono hle).trans E.finrank_range_le)
  exact_mod_cast hr

set_option maxHeartbeats 800000 in
theorem exists_intrinsicDimension_rectangle :
    TailDimensionSpec.exists_intrinsicDimension_rectangleStatement := by
  classical
  intro A _ _ _ F V L Q W hW T hQ hrep _ I Q₀ S h₀ hS
  let := tailQuotient_finiteDimensional V L Q W
  let : FiniteDimensional ℂ (rowSpace F) :=
    FiniteDimensional.of_surjective T.rowEquiv.toLinearMap T.rowEquiv.surjective
  have hrows : Submodule.span ℂ (Set.range (row F)) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff (rowSpace F) (fun n => (row F n).property)).2 rfl
  let B := Module.Basis.ofSpan hrows.ge
  let k := Module.finrank ℂ (RowDual F)
  let := B.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ (rowSpace F))
  have hcard := (Module.finrank_eq_card_basis B).symm.trans
    (Subspace.dual_finrank_eq (K := ℂ) (V := rowSpace F)).symm
  let e := Fintype.equivFinOfCardEq hcard
  let B' := B.reindex e
  have ha (i : Fin k) : ∃ a : ℕ+, row F a = B' i :=
    Module.Basis.ofSpan_subset hrows.ge ⟨e.symm i, by simp [B', B]⟩
  choose a ha using ha
  let P := (Finset.univ.biUnion fun i => (a i : ℕ).primeFactors)
  let U := S ∪ Q₀ ∪ P
  have hP : IsPrimeSet P := by
    intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    exact Nat.prime_of_mem_primeFactors hi
  have hU : IsPrimeSet U := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (Finset.mem_union.mp hp).elim (hS p) (exceptionalFinset_isPrimeSet h₀ p)
    · exact hP p hp
  have h₀U : Q₀ ⊆ U := fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have hSU : S ⊆ U := fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  let X := {n : ℕ+ // Avoids (n : ℕ) U}
  let G (x : X) := regularTailMap F I Q₀ (x.1 : ℕ)
  have hspan : Submodule.span ℂ (Set.range G) = ⊤ := by
    convert regularTailMap_span T hQ hrep.1 I Q₀ U h₀ hU h₀U using 2
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.1.pos, x.2, rfl⟩
    · rintro ⟨v, hv, hva, rfl⟩
      exact ⟨⟨⟨v, hv⟩, hva⟩, rfl⟩
  let E : rowSpace F →ₗ[ℂ] (X → ℂ) :=
    LinearMap.pi fun x => G x
  have hE : Function.Injective E := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro r hr
    have hz : Submodule.span ℂ (Set.range G) ≤
        LinearMap.ker ((Module.Dual.eval ℂ (rowSpace F)) r) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      exact LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp hr) x)
    apply (Module.forall_dual_apply_eq_zero_iff ℂ r).mp
    intro w
    exact LinearMap.mem_ker.mp (hz (hspan.symm ▸ Submodule.mem_top))
  obtain ⟨x, hx⟩ := exists_invertible_evaluation (fun i => E (B' i))
    (B'.linearIndependent.map' E (LinearMap.ker_eq_bot.mpr hE))
  let b (j : Fin k) : ℕ+ := (x j).1
  have hadm : Admissible a b := by
    intro i j
    apply Nat.coprime_of_dvd
    intro p hp hpa
    exact (x j).2 p (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Nat.mem_primeFactors.mpr ⟨hp, hpa, (a i).pos.ne'⟩⟩))
  refine ⟨a, b, hadm, fun j p hp => (x j).2 p (hSU hp), ?_⟩
  have hm : (rectangleMatrix F a b)ᵀ = Matrix.of (fun i j => E (B' j) (x i)) := by
    ext i j
    change F ((a j : ℕ) * (b i : ℕ)) = G (x i) (B' j)
    rw [← ha j]
    exact regularTailMap_pairing F I Q₀ h₀ (a j) (b i)
      (fun p hp => (x i).2 p (h₀U hp)) (hadm j i)
  rwa [← hm, Matrix.det_transpose] at hx

theorem tailRank_eq_intrinsicDimension :
    TailDimensionSpec.tailRank_eq_intrinsicDimensionStatement := by
  intro A _ _ _ F V L Q W hW T hQ hrep hF I Q₀ h₀
  unfold CoreSpec.tailRank
  apply le_antisymm
  · exact iInf_le_of_le Q₀ (iInf_le_of_le (exceptionalFinset_isPrimeSet h₀)
      (restrictedRank_le_intrinsicDimension T hQ hrep hF I Q₀ h₀))
  · refine le_iInf fun S => le_iInf fun hS => ?_
    obtain ⟨a, b, hab, hS', hdet⟩ :=
      exists_intrinsicDimension_rectangle T hQ hrep hF I Q₀ S h₀ hS
    have hr := Matrix.rank_of_det_ne_zero hdet
    rw [Fintype.card_fin] at hr
    rw [← hr]
    exact rectangle_rank_le_restrictedCoprimeRank F S a b hab hS'

end ArithmeticShiftLaws
