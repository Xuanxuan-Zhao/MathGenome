import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D07.U204.Main

/-! R057-D07-204. The quotient map factors through deletion since the
two homomorphisms agree on each variable. -/
open MvPolynomial
universe u v
namespace NotesR057.D07.U204

theorem coordinateQuotients : Specs.CoordinateQuotients.{u,v} := by
  intro R _ I _ i f K
  let inc : {j : I // j ≠ i} → I := Subtype.val
  have hi : f (X i) = 0 := by
    have hn : i ∉ Set.range inc := by
      rintro ⟨j, hj⟩
      exact j.property hj
    change killCompl (f := inc) Subtype.val_injective (X i : MvPolynomial I R) = 0
    rw [killCompl, aeval_X, dite_eq_right hn]
  have hj : ∀ j (h : j ≠ i), f (X j) = X ⟨j,h⟩ := by
    intro j h
    have he := killCompl_rename_app (f := inc) Subtype.val_injective
      (X ⟨j,h⟩ : MvPolynomial {j : I // j ≠ i} R)
    rw [rename_X] at he
    exact he
  have hs : Function.Surjective f :=
    fun p => ⟨rename inc p, killCompl_rename_app Subtype.val_injective p⟩
  have hk : RingHom.ker f = K := by
    apply le_antisymm
    · let q := Ideal.Quotient.mkₐ R K
      have he : q = (q.comp (rename inc)).comp f := by
        apply MvPolynomial.algHom_ext
        intro j
        rw [AlgHom.comp_apply, AlgHom.comp_apply]
        by_cases h : j = i
        · subst j
          rw [hi, map_zero, map_zero]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
        · rw [hj j h, rename_X]
      intro p hp
      change f p = 0 at hp
      change p ∈ K
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q p = 0
      rw [he, AlgHom.comp_apply, hp, map_zero]
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hi))
  refine ⟨hi, hj, killCompl_C Subtype.val_injective, hs, hk, ?_, ?_⟩
  · intro p
    rw [← RingHom.mem_ker, hk]
    exact Ideal.mem_span_singleton
  · exact ⟨(Ideal.quotientEquivAlgOfEq R hk.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hs), fun _ => rfl⟩

theorem oneVariable : Specs.OneVariable.{u,v} := by
  intro R _ I _ i K
  have : IsEmpty {j : I // j ≠ i} := ⟨fun j => j.property (Subsingleton.elim _ _)⟩
  obtain ⟨hi, _, hc, _, _, _, e, he⟩ := coordinateQuotients R I i
  let g := isEmptyAlgEquiv R {j : I // j ≠ i}
  refine ⟨e.trans g, ?_, ?_⟩
  · rw [AlgEquiv.trans_apply, he, hi, map_zero]
  · intro a
    rw [AlgEquiv.trans_apply, he, hc]
    exact g.commutes a

theorem zeroRing : Specs.ZeroRing.{u,v} := by
  intro R _ _ I _ i K
  have h (J : Type v) : Subsingleton (MvPolynomial J R) :=
    ⟨fun _ _ => MvPolynomial.ext _ _ fun _ => Subsingleton.elim _ _⟩
  have := h I
  refine ⟨h I, (Ideal.eq_top_iff_one K).mpr ?_, inferInstance, h _⟩
  rw [Subsingleton.elim (1 : MvPolynomial I R) 0]
  exact K.zero_mem

theorem threeVariables : Specs.ThreeVariables.{u} := by
  intro R _ K
  obtain ⟨hi, hj, hc, _, _, _, e, he⟩ := coordinateQuotients R (Fin 3) 0
  let s := finSuccAboveEquiv (0 : Fin 3)
  refine ⟨e.trans (renameEquiv R s.symm), ?_, ?_, ?_⟩
  · rw [AlgEquiv.trans_apply, he, hi, map_zero]
  · intro j
    rw [AlgEquiv.trans_apply, he, hj _ (Fin.succ_ne_zero j), renameEquiv_apply, rename_X]
    have hs : (⟨j.succ, Fin.succ_ne_zero j⟩ : {k : Fin 3 // k ≠ 0}) = s j := by
      apply Subtype.ext
      change j.succ = Fin.succAbove 0 j
      rw [Fin.succAbove_zero]
    rw [hs, Equiv.symm_apply_apply]
  · intro a
    rw [AlgEquiv.trans_apply, he, hc, renameEquiv_apply, rename_C]

end NotesR057.D07.U204
