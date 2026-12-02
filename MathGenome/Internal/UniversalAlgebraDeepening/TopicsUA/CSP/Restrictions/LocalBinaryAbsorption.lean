import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Set.Card
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismImages
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.BinaryTermNormalization
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.CenterDiagonal

/-! The local criterion for a center to absorb under a binary term (SA10). -/

namespace TopicsUA.CSP

open UniversalAlgebra
open private substituteBinaryTerm eval_substituteBinaryTerm absorbsWith_iff_binary
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.BinaryTermNormalization

universe s u

variable {S : Signature.{s}} {A : Type u} [Finite A]
variable {M : Algebra S A} {w : S.Symbol} {C : Set A}

private theorem center_closed (hC : IsCenter M w C) (hne : C.Nonempty) :
    IsSubuniverse M C := by
  intro σ a ha
  -- An operation taking central inputs outside the center produces a forbidden diagonal.
  by_contra hout
  let z := M.op σ a
  let generators := C ×ˢ C ∪ ({z} ×ˢ C) ∪ (C ×ˢ {z})
  apply hC.diagonal_not_mem_generated hne hout
  exact generatedSubuniverse_isSubuniverse (M.prod M) generators σ
    (fun i => (a i, a i)) fun i =>
      subset_generatedSubuniverse _ _ (Or.inl (Or.inl ⟨ha i, ha i⟩))

private theorem normalized_eval_mem_center (hC : IsCenter M w C) (hne : C.Nonempty)
    {t : Term S (Fin 2)} (ht : IsNormalizedBinaryTerm M t) {x : A} (hx : x ∈ C) (y : A) :
    t.eval M ![x, y] ∈ C := by
  by_contra hout
  let z := t.eval M ![x, y]
  let generators := ({z} ×ˢ C) ∪ (C ×ˢ {z})
  let v : Fin 2 → A × A := ![(x, z), (z, x)]
  have hv : ∀ i, v i ∈ generators := Fin.forall_fin_two.mpr
    ⟨Or.inr ⟨hx, rfl⟩, Or.inl ⟨rfl, hx⟩⟩
  have heval : t.eval (M.prod M) v = (z, z) := by
    have hfst : (Hom.prodFst M M) ∘ v = ![x, z] :=
      funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    have hsnd : (Hom.prodSnd M M) ∘ v = ![z, x] :=
      funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    have h₁ := (Hom.prodFst M M).map_eval v t
    have h₂ := (Hom.prodSnd M M).map_eval v t
    rw [hfst] at h₁
    rw [hsnd] at h₂
    apply Prod.ext
    · exact h₁.trans (ht x y).1
    · exact h₂.trans (ht x y).2
  apply hC.diagonal_not_mem_generated_cross hne hout
  rw [← heval]
  exact (generatedSubuniverse_isSubuniverse _ generators).eval_mem t v
    (fun i => subset_generatedSubuniverse _ _ (hv i))

omit [Finite A] in
private theorem exists_eval_of_mem_generated_pair {x y z : A}
    (hz : z ∈ generatedSubuniverse M ({x, y} : Set A)) :
    ∃ t : Term S (Fin 2), t.eval M ![x, y] = z := by
  obtain ⟨n, t, v, hv, heval⟩ := mem_generatedSubuniverse_iff_finite_term.mp hz
  have hchoice (i : Fin n) : ∃ j : Fin 2, (![x, y] : Fin 2 → A) j = v i := by
    rcases (Set.mem_insert_iff.mp (hv i)) with hi | hi
    · exact ⟨0, hi.symm⟩
    · exact ⟨1, (Set.mem_singleton_iff.mp hi).symm⟩
  choose f hf using hchoice
  refine ⟨t.rename f, ?_⟩
  rw [Term.eval_rename, show ![x, y] ∘ f = v from funext hf, heval]

omit [Finite A] in
private theorem eval_binary_inclusion {H : Set A} (hH : IsSubuniverse M H)
    (t : Term S (Fin 2)) (a b : H) :
    hH.inclusion (t.eval hH.algebra ![a, b]) = t.eval M ![(a : A), (b : A)] := by
  have hv : hH.inclusion ∘ ![a, b] = ![(a : A), (b : A)] :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  simpa only [hv] using hH.inclusion.map_eval ![a, b] t

/-- If the two-generated subalgebras meeting the center in one generator
have proper binary absorbers, the center has a single binary absorbing term. -/
theorem IsCenter.isBinaryAbsorber_of_local (hC : IsCenter M w C) (hne : C.Nonempty)
    (hlocal : ∀ b ∉ C, ∀ c ∈ C,
      ∃ K : Set (generatedSubuniverse M ({b, c} : Set A)),
        IsBinaryAbsorber (generatedSubuniverse_isSubuniverse M {b, c}).algebra K ∧
          K ≠ Set.univ) :
    IsBinaryAbsorber M C := by
  classical
  let G (b c : A) := generatedSubuniverse M ({b, c} : Set A)
  let preservesCenter (t : Term S (Fin 2)) :=
    ∀ x ∈ C, ∀ y : A, t.eval M ![x, y] ∈ C
  have hpair (b c : A) (hc : c ∈ C) :
      ∃ t : Term S (Fin 2), preservesCenter t ∧ t.eval M ![b, c] ∈ C := by
    generalize hn : (G b c).ncard = n
    induction n using Nat.strong_induction_on generalizing b c with
    | h n ih =>
      by_cases hb : b ∈ C
      · exact ⟨.var 0, fun _ hx _ => hx, hb⟩
      let H := G b c
      let hH : IsSubuniverse M H := generatedSubuniverse_isSubuniverse M _
      obtain ⟨K, ⟨hK, ⟨d, hd⟩, t, ht⟩, hproper⟩ := hlocal b hb c hc
      obtain ⟨p, hnorm, _, habs⟩ := normalize_binary_term hC.1 t
      have hp := absorbsWith_iff_binary.mp (habs H hH K ht)
      let bH : H := ⟨b, subset_generatedSubuniverse M _ (by simp)⟩
      let cH : H := ⟨c, subset_generatedSubuniverse M _ (by simp)⟩
      let b₁ := p.eval M ![b, (d : A)]
      let c₁ := p.eval M ![c, (d : A)]
      let L : Set A := hH.inclusion '' K
      have hb₁ : b₁ ∈ L :=
        ⟨p.eval hH.algebra ![bH, d], hp bH d (.inr hd), eval_binary_inclusion hH p bH d⟩
      have hc₁ : c₁ ∈ L :=
        ⟨p.eval hH.algebra ![cH, d], hp cH d (.inr hd), eval_binary_inclusion hH p cH d⟩
      have hGH : G b₁ c₁ ⊂ H := by
        have hGL : G b₁ c₁ ⊆ L := generatedSubuniverse_least (hH.inclusion.isSubuniverse_image hK)
          (by simpa only [Set.insert_subset_iff, Set.singleton_subset_iff] using And.intro hb₁ hc₁)
        have hLH : L ⊂ H := by
          refine ⟨?_, ?_⟩
          · rintro _ ⟨a, _, rfl⟩
            exact a.property
          · intro hHL
            apply hproper (Set.eq_univ_of_forall fun a => ?_)
            obtain ⟨a', ha', heq⟩ := hHL a.property
            exact (Subtype.ext heq : a' = a) ▸ ha'
        exact hGL.trans_ssubset hLH
      have hlt : (G b₁ c₁).ncard < n := hn ▸ Set.ncard_lt_ncard hGH
      obtain ⟨q, hq, hqbc⟩ := ih _ hlt b₁ c₁ (normalized_eval_mem_center hC hne hnorm hc _) rfl
      -- Express the step into the proper absorber using terms on the original generators.
      obtain ⟨r, hr⟩ := exists_eval_of_mem_generated_pair d.property
      let p₁ := substituteBinaryTerm p (.var 0) r
      let p₂ := substituteBinaryTerm p (.var 1) r
      refine ⟨substituteBinaryTerm q p₁ p₂, ?_, ?_⟩
      · intro x hx y
        rw [eval_substituteBinaryTerm]
        apply hq
        dsimp only [p₁]
        rw [eval_substituteBinaryTerm]
        exact normalized_eval_mem_center hC hne hnorm hx _
      · simpa only [p₁, p₂, eval_substituteBinaryTerm, Term.eval_var, hr, b₁, c₁,
          Matrix.cons_val_zero, Matrix.cons_val_one] using hqbc
  let _ := Fintype.ofFinite A
  have hfinite (F : Finset (A × A)) :
      ∃ t : Term S (Fin 2), preservesCenter t ∧
        ∀ z ∈ F, z.2 ∈ C → t.eval M ![z.1, z.2] ∈ C := by
    induction F using Finset.induction_on with
    | empty => exact ⟨.var 0, fun _ hx _ => hx, by simp⟩
    | @insert z F _ ih =>
      obtain ⟨t, ht, hF⟩ := ih
      by_cases hz : z.2 ∈ C
      · obtain ⟨q, hq, hqz⟩ := hpair (t.eval M ![z.1, z.2]) z.2 hz
        -- Applying q preserves the pairs for which t already gives a central value.
        refine ⟨substituteBinaryTerm q t (.var 1), ?_, ?_⟩
        · intro x hx y
          rw [eval_substituteBinaryTerm]
          exact hq _ (ht x hx y) _
        · intro z' hz' hz'C
          rw [eval_substituteBinaryTerm]
          rcases Finset.mem_insert.mp hz' with rfl | hz'F
          · exact hqz
          · exact hq _ (hF z' hz'F hz'C) _
      · refine ⟨t, ht, fun z' hz' hz'C => ?_⟩
        rcases Finset.mem_insert.mp hz' with rfl | hz'F
        · exact (hz hz'C).elim
        · exact hF z' hz'F hz'C
  obtain ⟨t, ht, ht'⟩ := hfinite Finset.univ
  exact (isBinaryAbsorber_iff M C).mpr
    ⟨center_closed hC hne, hne, t, fun x hx y =>
      ⟨ht x hx y, ht' (y, x) (Finset.mem_univ _) hx⟩⟩

end TopicsUA.CSP
