import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FreeAnalyticQuotient
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_DIVISION

noncomputable section
open Polynomial
namespace FourVolumes.AN05
private theorem quotientOfDivision {R S : Type} [CommRing R] [Nontrivial R] [CommRing S]
    (P : R[X]) (h : P.Monic) (i : R →+* S) (v : R[X] →+* S)
    (hc : ∀ a, v (C a) = i a)
    (sur : ∀ g, ∃ q F, g = v P * q + v F)
    (uniq : ∀ F : R[X], F.degree < P.degree → v P ∣ v F → F = 0) :
    let I := Ideal.span ({v P} : Set S)
    let π := Ideal.Quotient.mk I
    letI := (π.comp i).toAlgebra
    (∃ e : AdjoinRoot P ≃ₐ[R] (S ⧸ I),
      ∀ F, e (AdjoinRoot.mk P F) = π (v F)) ∧
    (∃ b : Module.Basis (Fin P.natDegree) R (S ⧸ I),
      ∀ j, b j = π (v X) ^ j.val) := by
  intro I π
  letI := (π.comp i).toAlgebra
  have hz : π (v P) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let f : AdjoinRoot P →ₐ[R] (S ⧸ I) :=
    { Ideal.Quotient.lift (Ideal.span {P}) (π.comp v)
        (by
          intro a ha
          obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
          rw [RingHom.comp_apply, map_mul, map_mul, hz, zero_mul]) with
      commutes' := by
        intro a
        change π (v (C a)) = π (i a)
        rw [hc] }
  have hf (F) : f (AdjoinRoot.mk P F) = π (v F) := rfl
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).2
    intro x hx
    obtain ⟨F,rfl⟩ := AdjoinRoot.mk_surjective x
    have eq : AdjoinRoot.mk P (F %ₘ P) = AdjoinRoot.mk P F :=
      AdjoinRoot.mk_leftInverse h (AdjoinRoot.mk P F)
    rw [← eq, hf] at hx
    have he := uniq _ (degree_modByMonic_lt F h)
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx))
    rw [← eq, he, map_zero]
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q,F,rfl⟩ := sur g
    refine ⟨AdjoinRoot.mk P F, ?_⟩
    change f _ = π _
    rw [hf, map_add, map_mul, hz, zero_mul, zero_add]
  let e := AlgEquiv.ofBijective f ⟨inj,onto⟩
  refine ⟨⟨e,hf⟩, ⟨(AdjoinRoot.powerBasis' h).basis.map e.toLinearEquiv, ?_⟩⟩
  intro j
  refine ((AdjoinRoot.powerBasis' h).basis.map_apply e.toLinearEquiv j).trans ?_
  refine (congrArg e.toLinearEquiv ((AdjoinRoot.powerBasis' h).basis_eq_pow j)).trans ?_
  change f (AdjoinRoot.mk P X ^ j.val) = _
  rw [map_pow, hf]

theorem freeAnalyticQuotient : Expected.freeAnalyticQuotient := by
  intro n d P h
  obtain ⟨hm,rfl,ha⟩ := h
  have hX : evalLast n X = coordinateGerm (Fin.last n) := eval₂_X _ _
  rw [← hX]
  apply quotientOfDivision P hm (adjoinLast n) (evalLast n) (fun a => eval₂_C _ _)
  · intro g
    by_cases hd : P.natDegree = 0
    · exact ⟨g,0,by rw [hm.natDegree_eq_zero.mp hd, map_one, one_mul, map_zero, add_zero]⟩
    obtain ⟨⟨q,F⟩,⟨_,e⟩,_⟩ := weierstrassDivision P g (Nat.pos_of_ne_zero hd) ⟨hm,rfl,ha⟩
    exact ⟨q,F,e⟩
  · rintro F hF ⟨q,eq⟩
    rw [degree_eq_natDegree hm.ne_zero] at hF
    by_cases hd : P.natDegree = 0
    · rw [hd, Nat.cast_zero] at hF
      by_contra hn
      rw [degree_eq_natDegree hn] at hF
      exact (not_lt_of_ge (WithBot.coe_le_coe.mpr (Nat.zero_le F.natDegree))) hF
    have H := weierstrassDivision P (evalLast n F) (Nat.pos_of_ne_zero hd) ⟨hm,rfl,ha⟩
    have e : ((0,F) : Rn (n+1) × Polynomial (Rn n)) = (q,0) :=
      H.unique ⟨hF, by simp⟩ ⟨by simp, by simpa using eq⟩
    exact congrArg Prod.snd e

end FourVolumes.AN05
