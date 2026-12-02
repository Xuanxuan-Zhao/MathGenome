import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.BinaryTermNormalization

/-! Restriction of linking and a diagonal witness (SA11). -/

namespace TopicsUA.CSP

open UniversalAlgebra

universe s u v x

variable {S : Signature.{s}} {A : Type u} {B : Type v}
  {M : Algebra S A} {N : Algebra S B} {R : Set (A × B)} {C : Set A} {D : Set B}

private theorem eval_prod {X : Type x} (t : Term S X) (a : X → A × B) :
    t.eval (M.prod N) a = (t.eval M (fun i => (a i).1), t.eval N (fun i => (a i).2)) :=
  Prod.ext ((Hom.prodFst M N).map_eval a t) ((Hom.prodSnd M N).map_eval a t)

/-- A common absorbing term carries one-coordinate walks to walks in the restriction. -/
theorem isLinked_restriction_of_common_term {n : ℕ} {t : Term S (Fin n)}
    (hM : IsIdempotentAlgebra M) (_hN : IsIdempotentAlgebra N)
    (hR : IsCompatibleRelation M N R) (hlink : IsLinked R) (_hsub : IsSubdirect R)
    (hC : IsSubuniverse M C) (hCne : C.Nonempty)
    (_hD : IsSubuniverse N D) (_hDne : D.Nonempty)
    (htC : AbsorbsWith M C t) (htD : AbsorbsWith N D t)
    (hsub : IsSubdirect {p : C × D | ((p.1 : A), (p.2 : B)) ∈ R}) :
    IsLinked {p : C × D | ((p.1 : A), (p.2 : B)) ∈ R} := by
  classical
  let R' : Set (C × D) := {p | ((p.1 : A), (p.2 : B)) ∈ R}
  change IsLinked R'
  have hproj := (isSubdirect_iff R').1 hsub
  choose neighbor hneighbor using hproj.1
  let leftValue (a : Fin n → C) : C :=
    ⟨t.eval M (fun j => (a j).val), hC.eval_mem t _ (fun j => (a j).property)⟩
  have updateReachable (a : Fin n → C) (i : Fin n) (c : C) :
      (bipartiteGraph R').Reachable
        (.inl (leftValue a)) (.inl (leftValue (Function.update a i c))) := by
    let xs (x : A) := Function.update (fun j => (a j).val) i x
    let ys (y : B) := Function.update (fun j => (neighbor (a j)).val) i y
    let leftVertex (x : A) : C :=
      ⟨t.eval M (xs x), htC.2 i _ (fun j hj => by simp [xs, hj])⟩
    let rightVertex (y : B) : D :=
      ⟨t.eval N (ys y), htD.2 i _ (fun j hj => by
        simp [ys, hj])⟩
    have mapEdge (x : A) (y : B) (hxy : (x, y) ∈ R) :
        (leftVertex x, rightVertex y) ∈ R' := by
      have hm := hR.eval_mem t (fun j => (xs x j, ys y j)) (by
        intro j
        by_cases hj : j = i
        · subst j
          simpa [xs, ys] using hxy
        · simpa [xs, ys, hj] using
            (show ((a j).val, (neighbor (a j)).val) ∈ R from hneighbor (a j)))
      rw [eval_prod] at hm
      exact hm
    let f : bipartiteGraph R →g bipartiteGraph R' :=
      { toFun := Sum.map leftVertex rightVertex
        map_rel' := by
          rintro (x | y) (x' | y') h
          · exact h.elim
          · exact mapEdge x y' h
          · exact mapEdge x' y h
          · exact h.elim }
    have eval_update (b : C) : leftVertex b.val = leftValue (Function.update a i b) := by
      apply Subtype.ext
      change t.eval M (xs b.val) = t.eval M (fun j => (Function.update a i b j).val)
      exact congrArg (fun inputs => t.eval M inputs)
        (Function.comp_update Subtype.val a i b).symm
    have hp := (hlink.preconnected (Sum.inl (a i).val) (Sum.inl c.val)).map f
    change (bipartiteGraph R').Reachable (.inl (leftVertex (a i).val))
      (.inl (leftVertex c.val)) at hp
    simpa only [eval_update, Function.update_eq_self] using hp
  have arraysReachable (a b : Fin n → C) :
      (bipartiteGraph R').Reachable (.inl (leftValue a)) (.inl (leftValue b)) := by
    let replaceOn (J : Finset (Fin n)) (j : Fin n) := if j ∈ J then b j else a j
    have hpartial (J : Finset (Fin n)) :
        (bipartiteGraph R').Reachable (.inl (leftValue a)) (.inl (leftValue (replaceOn J))) := by
      induction J using Finset.induction_on with
      | empty =>
        simp [replaceOn]
      | @insert i J _ ih =>
        have hupdate : replaceOn (insert i J) = Function.update (replaceOn J) i (b i) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [replaceOn]
          · simp [replaceOn, hj]
        rw [hupdate]
        exact ih.trans (updateReachable (replaceOn J) i (b i))
    simpa [replaceOn] using hpartial Finset.univ
  have leftDiagonal (c : C) : leftValue (fun _ => c) = c :=
    Subtype.ext (hM.eval_diagonal t c.val)
  have leftReachable (c c' : C) : (bipartiteGraph R').Reachable (.inl c) (.inl c') := by
    simpa only [leftDiagonal] using arraysReachable (fun _ => c) (fun _ => c')
  obtain ⟨c₀, hc₀⟩ := hCne
  change (bipartiteGraph R').Connected
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl ⟨c₀, hc₀⟩, ?_⟩
  rintro (c | d)
  · exact leftReachable _ c
  · obtain ⟨c, hcd⟩ := hproj.2 d
    have edge : (bipartiteGraph R').Adj (.inl c) (.inr d) := hcd
    exact (leftReachable _ c).trans edge.reachable

/-- Block composition supplies a common term for the two absorbers. -/
theorem isLinked_restriction
    (hM : IsIdempotentAlgebra M) (hN : IsIdempotentAlgebra N)
    (hR : IsCompatibleRelation M N R) (hlink : IsLinked R) (hsub : IsSubdirect R)
    (hC : Absorbs M C) (hD : Absorbs N D)
    (hsub' : IsSubdirect {p : C × D | ((p.1 : A), (p.2 : B)) ∈ R}) :
    IsLinked {p : C × D | ((p.1 : A), (p.2 : B)) ∈ R} := by
  obtain ⟨hC, hCne, m, p, hp⟩ := hC
  obtain ⟨hD, hDne, n, q, hq⟩ := hD
  let t := blockComposeTerm p q
  have hn : 0 < m * n := Nat.mul_pos hp.1 hq.1
  have htC : AbsorbsWith M C t := by
    refine ⟨hn, fun k a ha => ?_⟩
    simp only [t, eval_blockComposeTerm]
    apply hp.2 (finProdFinEquiv.symm k).1
    intro i hi
    apply hC.eval_mem
    intro j
    apply ha
    intro h
    exact hi (congrArg Prod.fst (finProdFinEquiv.eq_symm_apply.mpr h))
  have htD : AbsorbsWith N D t := by
    refine ⟨hn, fun k a ha => ?_⟩
    simp only [t, eval_blockComposeTerm]
    apply hD.eval_mem
    intro i
    apply hq.2 (finProdFinEquiv.symm k).2
    intro j hj
    apply ha
    intro h
    exact hj (congrArg Prod.snd (finProdFinEquiv.eq_symm_apply.mpr h))
  exact isLinked_restriction_of_common_term hM hN hR hlink hsub hC hCne hD hDne htC htD hsub'

/-- In a compatible reflexive relation, a nonempty binary absorber contains a diagonal. -/
theorem exists_diagonal_mem_binary_absorber [Finite A]
    {M : Algebra S A} {R : Set (A × A)} (hM : IsIdempotentAlgebra M)
    (hR : IsCompatibleRelation M M R) (hrefl : ∀ a : A, (a, a) ∈ R) {K : Set R}
    (_hK : IsSubuniverse hR.algebra K) (hKne : K.Nonempty)
    (ht : ∃ t : Term S (Fin 2), AbsorbsWith hR.algebra K t) :
    ∃ a : A, (⟨(a, a), hrefl a⟩ : R) ∈ K := by
  have hRel (σ : S.Symbol) (z : R) : hR.algebra.op σ (fun _ => z) = z := by
    apply Subtype.ext
    change (M.op σ (fun _ => z.val.1), M.op σ (fun _ => z.val.2)) = z.val
    rw [(hM σ).2, (hM σ).2]
  obtain ⟨t, htK⟩ := ht
  obtain ⟨p, hp, hpreserve, _⟩ := normalize_binary_term hRel t
  have hpK := hpreserve K htK
  have evalPair (a b : R) : (p.eval hR.algebra ![a, b]).val =
      (p.eval M ![a.val.1, b.val.1], p.eval M ![a.val.2, b.val.2]) := by
    calc
      _ = p.eval (M.prod M) (fun i => (![a, b] i).val) :=
        hR.inclusion.map_eval ![a, b] p
      _ = _ := by
        rw [eval_prod]
        congr 2 <;> exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have evalDiagonal (a : A) : p.eval M ![a, a] = a := by
    rw [show ![a, a] = (fun _ : Fin 2 => a) from
      funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)]
    exact hM.eval_diagonal p a
  obtain ⟨q, hq⟩ := hKne
  let diag (a : A) : R := ⟨(a, a), hrefl a⟩
  let a := q.val.1
  let z := p.eval hR.algebra ![diag a, q]
  have hzK : z ∈ K := hpK.2 0 _ (by simpa [Fin.forall_fin_two] using hq)
  have hzLeft : z.val.1 = a :=
    (congrArg Prod.fst (evalPair (diag a) q)).trans (evalDiagonal a)
  let d := z.val.2
  have had : p.eval M ![a, d] = d :=
    (congrArg Prod.snd (evalPair (diag a) z)).symm.trans
      (congrArg (fun r : R => r.val.2) (hp (diag a) q).1)
  have heq : p.eval hR.algebra ![z, diag d] = diag d := by
    apply Subtype.ext
    rw [evalPair]
    exact Prod.ext (by simpa only [hzLeft] using had) (evalDiagonal d)
  have hmem := hpK.2 1 ![z, diag d] (by simpa [Fin.forall_fin_two] using hzK)
  rw [heq] at hmem
  exact ⟨d, hmem⟩

end TopicsUA.CSP
