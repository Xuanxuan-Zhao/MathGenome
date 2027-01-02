import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.AvoidFinite
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_07
import Mathlib.Data.Finset.Card

namespace PC2D1.FND05.AvoidFinite

private def outside (L D : List ℕ) := L.filter fun i => decide (i ∉ D)

private theorem outside_pr : Primrec₂ outside := by
  have hm : PrimrecRel (fun (i : ℕ) (D : List ℕ) => i ∈ D) :=
    (Primrec.eq (α := ℕ)).exists_mem_list.swap.of_eq (by simp [Function.swap])
  exact hm.not.listFilter

private def unpack (a : ℕ) := (Encodable.decode a : Option (ℕ × List ℕ)).getD (0, [])

private theorem unpack_pr : Primrec unpack :=
  Primrec.option_getD.comp .decode (.const _)

private theorem fresh {L D : List ℕ} (hl : L.length = D.length + 1)
    (h : outside L D = [] → L.Nodup) : outside L D ≠ [] := by
  intro he
  have sub : L.toFinset ⊆ D.toFinset := by
    intro i hi
    rw [List.mem_toFinset] at hi ⊢
    by_contra hn
    have hi' : i ∈ outside L D := List.mem_filter.mpr ⟨hi, decide_eq_true hn⟩
    simp [he] at hi'
  have hc := (Finset.card_le_card sub).trans D.toFinset_card_le
  rw [List.toFinset_card_of_nodup (h he), hl] at hc
  omega

theorem avoid : Spec.avoid := by
  intro θ ψ hθ hψ
  let k := fun a => (unpack a).2.length + 1
  have hk : Computable k :=
    Computable.succ.comp (Primrec.list_length.comp (Primrec.snd.comp unpack_pr)).to_comp
  let G := fun a (j : ℕ) L x =>
    bif decide (outside L (unpack a).2 = []) then Part.some j else θ (unpack a).1 x
  have hG : Partrec (fun q : ℕ × ℕ × List ℕ × ℕ => G q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    have hu := unpack_pr.comp (Primrec.fst (β := ℕ × List ℕ × ℕ))
    have hc : PrimrecPred (fun q : ℕ × ℕ × List ℕ × ℕ => outside q.2.2.1 (unpack q.1).2 = []) :=
      Primrec.eq.comp (outside_pr.comp (Primrec.fst.comp (Primrec.snd.comp .snd))
        (Primrec.snd.comp hu)) (.const [])
    have hj : Computable (fun q : ℕ × ℕ × List ℕ × ℕ => q.2.1) := Computable.fst.comp .snd
    exact Partrec.cond hc.decide.to_comp hj.partrec
      (hθ.2.1.comp (Primrec.fst.comp hu).to_comp (Computable.snd.comp (Computable.snd.comp .snd)))
  obtain ⟨p,hp,hlen,_,he⟩ := C01_07.simultaneous hψ k hk G hG
  refine ⟨fun e D => (outside (p (Encodable.encode (e,D))) D).headI,
    Primrec.list_headI.to_comp.comp (outside_pr.to_comp.comp (hp.comp Primrec.encode.to_comp) .snd), ?_⟩
  intro e D
  let a := Encodable.encode (e,D)
  have ua : unpack a = (e,D) := by simp [a, unpack]
  have hl : (p a).length = D.length + 1 := by rw [hlen]; simp [k, ua]
  have eq (j : Fin (p a).length) (x : ℕ) :
      ψ ((p a).get j) x =
      (bif decide (outside (p a) D = []) then Part.some j.val else θ e x) := by
    simpa [G, ua, List.getElem?_eq_getElem j.isLt] using
      he a j.val (by rw [← hlen]; exact j.isLt) x
  have hn : outside (p a) D ≠ [] := by
    apply fresh hl
    intro h
    apply List.nodup_iff_injective_get.mpr
    intro i j hij
    have z := (eq i 0).symm.trans ((congrArg (fun n => ψ n 0) hij).trans (eq j 0))
    apply Fin.ext
    simpa [h] using z
  have hm : (outside (p a) D).headI ∈ outside (p a) D := by
    generalize outside (p a) D = l at hn ⊢
    cases l with
    | nil => exact (hn rfl).elim
    | cons => exact List.mem_cons_self
  obtain ⟨hm',hd⟩ := List.mem_filter.mp hm
  refine ⟨of_decide_eq_true hd, ?_⟩
  obtain ⟨j,hj,hval⟩ := List.getElem_of_mem hm'
  change ψ (outside (p a) D).headI = θ e
  rw [← hval]
  funext x
  simpa [hn] using eq ⟨j,hj⟩ x

theorem infiniteIndices : Spec.infiniteIndices := by
  intro ψ hψ f hf hfin
  obtain ⟨e, he⟩ := hψ.1 f hf
  obtain ⟨t, _, ht⟩ := avoid hψ hψ
  obtain ⟨hn, eq⟩ := ht e hfin.toFinset.toList
  exact hn (Finset.mem_toList.mpr (hfin.mem_toFinset.mpr (eq.trans he)))

theorem injection : Spec.injection := by
  intro θ ψ hθ hψ
  obtain ⟨t, ht, spec⟩ := avoid hθ hψ
  let used : ℕ → List ℕ := Nat.rec [] (fun n L => t n L :: L)
  have step : Computable₂ (fun _ : ℕ => fun q : ℕ × List ℕ => t q.1 q.2 :: q.2) :=
    Computable.list_cons.comp (ht.comp (Computable.fst.comp .snd) (Computable.snd.comp .snd))
      (Computable.snd.comp .snd)
  have hu : Computable used := Computable.nat_rec .id (.const []) step
  let g := fun n => t n (used n)
  refine ⟨g, ht.comp .id hu, ?_, fun n => (spec n (used n)).2⟩
  have mem (i j : ℕ) (hij : i < j) : g i ∈ used j := by
    induction j with
    | zero => omega
    | succ j ih =>
      change g i ∈ g j :: used j
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with h | h
      · subst i
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
  have ne (i j : ℕ) (h : i < j) : g i ≠ g j := by
    intro eq
    exact (spec j (used j)).1 (eq ▸ mem i j h : g j ∈ used j)
  intro i j eq
  exact (lt_trichotomy i j).elim (fun h => (ne i j h eq).elim)
    (fun h => h.resolve_right fun h' => ne j i h' eq.symm)

end PC2D1.FND05.AvoidFinite
