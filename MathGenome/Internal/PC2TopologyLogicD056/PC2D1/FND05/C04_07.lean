import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C04_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C04_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.DenseClass

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.C04_07
open Presentation EffectiveSyntax Oracle
noncomputable section
universe u v w
variable {L : Language.{u,v}} {M : Type w}

theorem density : Expected.density := by
  intro M e ι _ C h
  exact DenseClass.denseClass e C h

lemma diagram_iff (S : Signature L) (A : L.Structure M) (g : ℕ ≃ M) (c : ℕ) :
    bit (diagramOf S A g) c = true ↔
    (letI := A; ∃ p, Atom S c p ∧ p.Realize g) := by
  let := A
  let : L.Structure ℕ := pullback A g
  let f : ℕ ≃[L] M := (_root_.Equiv.inducedStructureEquiv (L := L) g.symm).symm
  have he (p : L.Formula ℕ) : p.Realize g ↔ p.Realize (id : ℕ → ℕ) :=
    StrongHomClass.realize_formula f p (v := id)
  rw [C04_01.bit_true]
  constructor
  · rintro ⟨p,h,hp,hr⟩
    exact ⟨p,⟨h,hp rfl⟩,(he p).mpr hr⟩
  · rintro ⟨p,⟨h,hp⟩,hr⟩
    exact ⟨p,h,fun _ => hp,(he p).mp hr⟩

lemma same_atom {S : Signature L} {c : ℕ} {p r : L.Formula ℕ}
    (hp : Atom S c p) (hr : Atom S c r) : p = r :=
  (coding S).2.1 (hp.1.trans hr.1.symm)

lemma local_truth [L.Structure M] (p : L.Formula ℕ) (g ρ : ℕ → M)
    (h : ∀ i ∈ p.freeVarFinset, g i = ρ i) : p.Realize g ↔ p.Realize ρ := by
  have H (v : ℕ → M) (hv : ∀ i ∈ p.freeVarFinset, g i = v i) :
      (p.restrictFreeVar Subtype.val).Realize g default ↔ p.Realize v :=
    BoundedFormula.realize_restrictFreeVar v (fun a => hv a a.property)
  exact (H g (fun _ _ => rfl)).symm.trans (H ρ h)

theorem sound : Expected.sound := by
  intro L S M A e n ts ρ hc hr
  let := A
  refine ⟨hr.1, ?_⟩
  intro g hg
  have ha : agrees (full (diagramOf S A g)) (questions ts) := by
    intro q hq
    apply congrArg some
    apply Bool.eq_iff_iff.mpr
    rw [diagram_iff]
    have H (p) (hp : Atom S q.1 p) : p.Realize g ↔ q.2 = true :=
      (local_truth p g ρ (fun i hi => hg ⟨i,(hc.2.2 q hq).2 p hp i hi⟩)).trans
        (hr.2 q hq p hp)
    constructor
    · rintro ⟨p,hp,h⟩
      exact (H p hp).mp h
    · intro h
      obtain ⟨p,hp⟩ := (hc.2.2 q hq).1 h
      exact ⟨p,hp,(H p hp).mpr h⟩
  have sub (t : Trace) (ht : t ∈ ts) (a) (h : agrees a (questions ts)) :
      agrees a t.2.2.2 := fun q hq => h q (List.mem_flatMap.mpr ⟨t,ht,hq⟩)
  have H (t : Trace) (ht : t ∈ ts) := (verify_iff e (full (diagramOf S A g))
    t.1 t.2.2.1 t.2.2.2 t.2.1).mp ⟨hc.1 t ht,sub t ht _ ha⟩
  refine ⟨ha,?_,?_⟩
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    exact (mem_eval_iff ..).mpr ⟨_,(H t ht).1⟩
  · intro t ht
    apply replay_halt _ _ _ _ t.2.2.1 ((bounded_iff ..).mp (H t ht).1).1
    rw [(H t ht).2]
    exact sub t ht _ hc.2.1

private lemma traces (e : ℕ) (a : Answers) (xs : List (ℕ × ℕ))
    (h : ∀ z ∈ xs, z.2 ∈ eval e a z.1) :
    ∃ ts, io ts = xs ∧ (∀ t ∈ ts, verify e t.1 t.2.2.1 t.2.2.2 t.2.1 = true) ∧
      agrees a (questions ts) := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp,by simp [agrees,questions]⟩
  | cons z xs ih =>
    obtain ⟨s,l,hv,ha⟩ := (exactness.2.2 e a z.1 z.2).mp (h z (by simp))
    obtain ⟨ts,hi,hv',ha'⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨(z.1,z.2,s,l)::ts,congrArg (List.cons z) hi,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact hv
      · exact hv' t ht
    · intro q hq
      change q ∈ l ++ questions ts at hq
      exact (List.mem_append.mp hq).elim (ha q) (ha' q)

theorem complete : Expected.complete := by
  intro L S M A g e k xs h
  let := A
  obtain ⟨ts,hi,hv,ha⟩ := traces e (full (diagramOf S A g)) xs h
  obtain ⟨vars,_,_,hf,fresh,_,hb⟩ := vars S
  let cs := (questions ts).map Prod.fst
  refine ⟨max k (fresh cs),ts,le_max_left ..,hi,
    ⟨hv,agrees_replay _ _ ha,?_⟩,g.injective.comp Fin.val_injective,?_⟩
  · intro q hq
    refine ⟨fun hq' => ?_,?_⟩
    · obtain ⟨p,hp,_⟩ := (diagram_iff S A g q.1).mp ((Option.some.inj (ha q hq)).trans hq')
      exact ⟨p,hp⟩
    · intro p hp i hi
      rw [← hf p,hp.1,List.mem_toFinset] at hi
      exact lt_of_lt_of_le (hb cs _ (List.mem_map_of_mem hq) i hi) (le_max_right ..)
  · intro q hq p hp
    rw [← show bit (diagramOf S A g) q.1 = q.2 from Option.some.inj (ha q hq),diagram_iff]
    exact ⟨fun h => ⟨p,hp,h⟩,fun ⟨r,hr,h⟩ => same_atom hr hp ▸ h⟩

open Computable
private theorem scan {α β : Type} [Primcodable α] [Primcodable β] [Inhabited β]
    {l : α → List β} {f : α × β → Bool} (hl : Computable l) (hf : Computable f) :
    ∃ test : α → Bool, Computable test ∧ ∀ a, test a = true ↔ ∀ b ∈ l a, f (a,b) = true := by
  let step (a : α) (z : ℕ × Bool) := z.2 && f (a,(l a).getD z.1 default)
  have hs : Computable₂ step := (Primrec.and.to_comp.comp (snd.comp snd)
    (hf.comp (fst.pair ((Primrec.list_getD default).to_comp.comp (hl.comp fst)
      (fst.comp snd))))).to₂
  refine ⟨_,nat_rec (list_length.comp hl) (const true) hs,fun a => ?_⟩
  have aux (n : ℕ) : Nat.rec (motive := fun _ => Bool) true (fun i y => step a (i,y)) n = true ↔
      ∀ i < n, f (a,(l a).getD i default) = true := by
    induction n with
    | zero => simp
    | succ n ih => simp only [step,Bool.and_eq_true,Nat.forall_lt_succ_right,← ih]
  rw [aux]
  constructor
  · intro h b hb
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
    simpa [List.getD,i.isLt] using h i i.isLt
  · intro h i hi
    simpa [List.getD,hi] using h _ (List.getElem_mem hi)

private theorem validity (S : Signature L) :
    ∃ valid : ℕ → Bool, Computable valid ∧ ∀ c, valid c = true ↔ ∃ p, Atom S c p := by
  obtain ⟨_,test,_,_,ht,_,_,he,_⟩ := tests S
  let tag (c : ℕ) := c.pred.unpair.1
  have hg : Computable tag := fst.comp (unpair.comp pred)
  refine ⟨fun c => test c && (tag c == 5 || tag c == 6),
    Primrec.and.to_comp.comp ht (Primrec.or.to_comp.comp
      (Primrec.beq.to_comp.comp hg (const 5)) (Primrec.beq.to_comp.comp hg (const 6))),?_⟩
  intro c
  rw [Bool.and_eq_true,he]
  constructor
  · rintro ⟨⟨p,rfl⟩,h⟩
    refine ⟨p,rfl,?_⟩
    cases p <;> simp [tag,form,fc,node] at h
    · exact .equal _ _
    · exact .rel _ _
  · rintro ⟨p,rfl,hp⟩
    refine ⟨⟨p,rfl⟩,?_⟩
    cases hp <;> simp [tag,form,Term.bdEqual,Relations.boundedFormula,fc,node]

private lemma questions_pr : Primrec questions := by
  have h : Primrec (fun l : List Trace => l.foldr (fun t r => t.2.2.2 ++ r) ([] : Log)) :=
    Primrec.list_foldr .id (.const []) (Primrec.list_append.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp .snd))))
      (Primrec.snd.comp .snd)).to₂
  apply h.of_eq
  intro l
  induction l <;> simp_all [questions]

private theorem checkQuery (S : Signature L) {valid : ℕ → Bool} (hv : Computable valid)
    (he : ∀ c, valid c = true ↔ ∃ p, Atom S c p) :
    ∃ test : ℕ × (ℕ × Bool) → Bool, Computable test ∧ ∀ n q, test (n,q) = true ↔
      (q.2 = true → ∃ p, Atom S q.1 p) ∧
      ∀ p, Atom S q.1 p → ∀ i ∈ p.freeVarFinset, i < n := by
  obtain ⟨v,hv',_,hf,_⟩ := vars S
  have lt : Computable (fun a : (ℕ × ℕ × Bool) × ℕ => decide (a.2 < a.1.1)) :=
    (Primrec.nat_lt.comp .snd (Primrec.fst.comp .fst)).decide.to_comp
  obtain ⟨b,hb,eb⟩ := scan (hv'.comp (fst.comp snd)) lt
  refine ⟨fun a => bif valid a.2.1 then b a else !a.2.2,
    cond (hv.comp (fst.comp snd)) hb ((Primrec.dom_bool Bool.not).to_comp.comp (snd.comp snd)),?_⟩
  intro n q
  dsimp only
  cases h : valid q.1 with
  | false =>
    have hn : ¬ ∃ p, Atom S q.1 p := by rw [← he,h]; decide
    simp only [Bool.cond_false,Bool.not_eq_true']
    constructor
    · intro hq
      exact ⟨by simp [hq],fun p hp => (hn ⟨p,hp⟩).elim⟩
    · intro H
      cases hq : q.2
      · rfl
      · exact (hn (H.1 hq)).elim
  | true =>
    obtain ⟨p,hp⟩ := (he _).mp h
    simp only [Bool.cond_true,eb,decide_eq_true_eq]
    constructor
    · intro H
      refine ⟨fun _ => ⟨p,hp⟩,fun r hr i hi => H i ?_⟩
      rwa [← hf r,hr.1,List.mem_toFinset] at hi
    · intro H i hi
      apply H.2 p hp
      rwa [← hf p,hp.1,List.mem_toFinset]

private abbrev Data := ℕ × ℕ × List Trace

set_option maxHeartbeats 1000000 in
theorem effective : Expected.effective := by
  intro L S
  obtain ⟨valid,hv,he⟩ := validity S
  refine ⟨⟨valid,hv,he⟩,?_⟩
  obtain ⟨test,ht,et⟩ := checkQuery S hv he
  have hl : Primrec (fun a : Data => questions a.2.2) :=
    questions_pr.comp (Primrec.snd.comp .snd)
  have verifyComp : Computable (fun a : Data × Trace =>
      verify a.1.1 a.2.1 a.2.2.2.1 a.2.2.2.2 a.2.2.1) := by
    have d : Computable (fun a : Data × Trace => a.2.2) := snd.comp snd
    have r := snd.comp d
    have h := Oracle.primitive.2.2.2.to_comp.comp ((fst.comp fst).pair ((fst.comp snd).pair
      ((fst.comp r).pair ((snd.comp r).pair (fst.comp d)))))
    exact h
  obtain ⟨f,hf,ef⟩ := scan (snd.comp snd) verifyComp
  have replayComp : Computable (fun a : Data × (ℕ × Bool) =>
      decide (replay (questions a.1.2.2) a.2.1 = some a.2.2)) :=
    (Primrec.eq.comp (Primrec.listLookup.comp (Primrec.fst.comp .snd) (hl.comp .fst))
      (Primrec.option_some.comp (Primrec.snd.comp .snd))).decide.to_comp
  obtain ⟨r,hr,er⟩ := scan hl.to_comp replayComp
  have queryComp : Computable (fun a : Data × (ℕ × Bool) => test (a.1.2.1,a.2)) :=
    ht.comp ((fst.comp (snd.comp fst)).pair snd)
  obtain ⟨b,hb,eb⟩ := scan hl.to_comp queryComp
  refine ⟨_,Primrec.and.to_comp.comp hf (Primrec.and.to_comp.comp hr hb),?_⟩
  intro e n ts
  simp only [Bool.and_eq_true,ef,er,eb,decide_eq_true_eq,et,Candidate,agrees]

end
end PC2D1.FND05.C04_07
