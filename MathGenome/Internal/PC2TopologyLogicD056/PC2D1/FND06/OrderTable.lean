import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.OrderTable
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_06a
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ThinSections
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.OrderTable
open FND05 Lightface KBOrder Oracle SequenceTrees C05_05 D03_06a FND04.PairData FND04.Pair
open private Form Form.pull Form.congr Form.neg Form.and Form.or Form.ex Form.all
  Form.fixed Form.pr Form.iff Access Access.run from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.JumpHierarchy
open private digit from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.HypClass
open private impF viaForm stops from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_06a
noncomputable section
open scoped Classical
variable {z : Base} {E L K : Code} {R S : Graph} {i j : ℕ}

private theorem wf (h : E ∈ WO) : WellFounded E.rel := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  exact ⟨fun f => (descent E).mp h |>.2 ⟨f.val,f.property⟩⟩

private theorem whole (h : E ∈ WO) : wfPart E = E := by
  have d : {i | i ∈ E.dom ∧ Acc E.rel i} = E.dom := by
    ext i
    exact ⟨fun p => p.1,fun p => ⟨p,(wf h).apply i⟩⟩
  unfold wfPart
  dsimp only
  rw [d]
  have e : (fun i j => i ∈ E.dom ∧ j ∈ E.dom ∧ E.rel i j) = E.rel := by
    funext i j
    exact propext ⟨fun p => p.2.2,fun p => ⟨(h.1 _ _ p).1,(h.1 _ _ p).2,p⟩⟩
  rw [e]

private def len (h : linear E) := orderType (wfPart E) (partWO h)
private def rk (h : linear E) (a : (wfPart E).dom) : Ordinal.{0} :=
  @Ordinal.typein _ (onField (wfPart E)) (partWO h).2 a

private theorem smaller (h : linear E) (a : (wfPart E).dom) : rk h a < len h := by
  let _ := (partWO h).2
  exact Ordinal.typein_lt_type _ a

private theorem existsRank (h : linear E) {o} (p : o < len h) :
    ∃ a, rk h a = o := by
  let _ := (partWO h).2
  exact Ordinal.typein_surj (onField (wfPart E)) p

private theorem cmp (h : linear E) {a b : (wfPart E).dom} :
    rk h a < rk h b ↔ E.rel a b := by
  let _ := (partWO h).2
  exact (Ordinal.typein_lt_typein (onField (wfPart E)) (a := a) (b := b)).trans
    ⟨fun p => p.2.2,fun p => ⟨a.property,b.property,p⟩⟩

private theorem prev (h : linear E) (hi : i ∈ (wfPart E).dom) {a} (p : E.rel a i) :
    a ∈ (wfPart E).dom := ⟨(h.1 _ _ p).1,hi.2.inv p⟩

private def same (h : linear E) (g : linear L) : Graph := fun i j =>
  ∃ (hi : i ∈ (wfPart E).dom) (hj : j ∈ (wfPart L).dom), rk h ⟨i,hi⟩ = rk g ⟨j,hj⟩

private theorem forth (h : linear E) (g : linear L) (p : same h g i j) :
    ∀ a, E.rel a i → ∃ b, L.rel b j ∧ same h g a b := by
  obtain ⟨hi,hj,e⟩ := p
  intro a r
  have ha := prev h hi r
  have u : rk h ⟨a,ha⟩ < rk g ⟨j,hj⟩ := e ▸ (cmp h).mpr r
  obtain ⟨b,hb⟩ := existsRank g (u.trans (smaller g _))
  exact ⟨b,(cmp g (a := b) (b := ⟨j,hj⟩)).mp (hb.symm ▸ u),ha,b.property,hb.symm⟩

private theorem upper (h : linear E) (g : linear L)
    (p : ∀ a, E.rel a i → ∃ b, L.rel b j ∧ same h g a b)
    (hi : i ∈ (wfPart E).dom) (hj : j ∈ (wfPart L).dom) :
    rk h ⟨i,hi⟩ ≤ rk g ⟨j,hj⟩ := by
  by_contra! bad
  obtain ⟨a,ha⟩ := existsRank h (bad.trans (smaller h _))
  obtain ⟨b,r,_,hb,e⟩ := p a ((cmp h (a := a) (b := ⟨i,hi⟩)).mp (ha.symm ▸ bad))
  have t := (cmp g (a := ⟨b,hb⟩) (b := ⟨j,hj⟩)).mpr r
  exact (ne_of_lt t) (e.symm.trans ha)

private theorem canonical (h : linear E) (g : linear L) : Match E L (same h g) := by
  have flip {a b} : same h g a b ↔ same g h b a :=
    ⟨fun ⟨u,v,e⟩ => ⟨v,u,e.symm⟩,fun ⟨u,v,e⟩ => ⟨v,u,e.symm⟩⟩
  constructor
  · rintro i j a b ⟨hi,hj,e⟩ ⟨ha,hb,d⟩
    rw [← cmp h (a := ⟨a,ha⟩) (b := ⟨i,hi⟩),← cmp g (a := ⟨b,hb⟩) (b := ⟨j,hj⟩),e,d]
  intro i j
  constructor
  · intro p
    have ⟨hi,hj,_⟩ := p
    refine ⟨hi.1,hj.1,forth h g p,fun b r => ?_⟩
    obtain ⟨a,s,t⟩ := forth g h (flip.mp p) b r
    exact ⟨a,s,flip.mpr t⟩
  · rintro ⟨u,v,p,q⟩
    have hi : i ∈ (wfPart E).dom := ⟨u,.intro _ fun a r => by
      obtain ⟨_,_,ha,_⟩ := p a r
      exact ha.2⟩
    have hj : j ∈ (wfPart L).dom := ⟨v,.intro _ fun b r => by
      obtain ⟨_,_,_,hb,_⟩ := q b r
      exact hb.2⟩
    refine ⟨hi,hj,le_antisymm (upper h g p hi hj) (upper g h ?_ hj hi)⟩
    intro b r
    obtain ⟨a,s,t⟩ := q b r
    exact ⟨a,s,flip.mp t⟩

private theorem uniqueAt (p : Match E L R) (q : Match E L S)
    (u : Acc E.rel i ∨ Acc L.rel j) : R i j ↔ S i j := by
  have step (a b : ℕ) (ih : ∀ c d, E.rel c a → L.rel d b → (R c d ↔ S c d)) :
      R a b ↔ S a b := by
    rw [p.2,q.2]
    unfold below
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr
      (forall_congr' fun c => imp_congr_right fun r =>
        exists_congr fun d => and_congr_right fun s => ih c d r s)
      (forall_congr' fun d => imp_congr_right fun s =>
        exists_congr fun c => and_congr_right fun r => ih c d r s)
  rcases u with h|h
  · induction h generalizing j with
    | intro a _ ih => exact step a j fun c d r _ => ih c r
  · induction h generalizing i with
    | intro b _ ih => exact step i b fun c d _ s => ih d s

private theorem len_lt (h : linear E) (w : E ∈ WO) (r : turingLE (name E) (oracle z)) :
    len h < omegaOne z := by
  have e : len h = orderType E w := by
    unfold len
    generalize_proofs p
    revert p
    rw [whole w]
    exact fun _ => rfl
  rw [e]
  have m : orderType E w ∈ recursiveTypes z := ⟨E,w,r,rfl⟩
  rwa [(bound z).1] at m

private theorem cover (h : linear E) (g : linear L) (w : E ∈ WO)
    (lt : len h ≤ len g) : ∀ i, i ∈ E.dom → ∃ j, same h g i j := by
  intro a p
  have m : a ∈ (wfPart E).dom := ⟨p,(wf w).apply a⟩
  obtain ⟨b,hb⟩ := existsRank g ((smaller h ⟨a,m⟩).trans_le lt)
  exact ⟨b,m,b.property,hb.symm⟩

private theorem good (g : linear K) (h : linear L) (w : L ∈ WO)
    (lt : len h ≤ len g) (z : Base) : ∃! x, Answer z K L x := by
  let T : ℕ → Graph
    | 0 => same h g
    | e+1 => if v : valid z e then same v.2 h else fun _ _ => False
  let x := characteristic {q | T (fstT q) (fstT (sndT q)) (sndT (sndT q))}
  have er (a) : row x a = T a := by
    funext i j
    simp [row,x,characteristic,bit,(projections a (pairT i j)).1,
      (projections a (pairT i j)).2,(projections i j).1,(projections i j).2]
  have ax : Answer z K L x := by
    refine ⟨fun q => ?_,?_,?_,?_⟩
    · have u := C05_02.binary {q | T (fstT q) (fstT (sndT q)) (sndT (sndT q))} q
      change x q ≤ 1 at u
      omega
    · rw [er]
      exact canonical h g
    · rw [er]
      exact cover h g w lt
    · intro e
      rw [er]
      constructor
      · intro v
        simp only [T,dite_eq_left v]
        exact canonical v.2 h
      · intro v
        simp [T,v]
  refine ⟨x,ax,fun y ay => ?_⟩
  have eq (e a b) : row y e a b ↔ row x e a b := by
    cases e with
    | zero => exact uniqueAt ay.2.1 ax.2.1 (.inl ((wf w).apply _))
    | succ e =>
      by_cases v : valid z e
      · exact uniqueAt ((ay.2.2.2 e).1 v) ((ax.2.2.2 e).1 v) (.inr ((wf w).apply _))
      · exact iff_of_false ((ay.2.2.2 e).2 v a b) ((ax.2.2.2 e).2 v a b)
  funext q
  have t := eq (fstT q) (fstT (sndT q)) (sndT (sndT q))
  simp only [row,(reconstruction (sndT q)).1,(reconstruction q).1] at t
  rcases ax.1 q with u|u <;> rcases ay.1 q with v|v <;> simp_all only [zero_ne_one,iff_true,true_iff]

private theorem transport (p : Match E L R) (r : R i j) :
    Acc E.rel i ↔ Acc L.rel j := by
  constructor
  · intro h
    induction h generalizing j with
    | intro a _ ih =>
      refine .intro _ fun b s => ?_
      obtain ⟨c,t,u⟩ := ((p.2 _ _).mp r).2.2.2 b s
      exact ih c t u
  · intro h
    induction h generalizing i with
    | intro b _ ih =>
      refine .intro _ fun a s => ?_
      obtain ⟨c,t,u⟩ := ((p.2 _ _).mp r).2.2.1 a s
      exact ih c t u

-- An inaccessible source point must map above every accessible target point.
-- A target point of rank len h would then have a preimage of that same rank.
private theorem longEnough {x} (g : linear K) (h : linear L) (bad : L ∉ WO)
    (p : Answer z K L x) : len g ≤ len h := by
  by_contra! lt
  obtain ⟨k,hk⟩ := existsRank g lt
  have ex : ∃ i ∈ L.dom, ¬ Acc L.rel i := by
    by_contra! no
    apply bad
    apply (descent _).mpr
    refine ⟨h,?_⟩
    rintro ⟨f,hf⟩
    exact stops (no (f 0) (h.1 _ _ (hf 0)).2) f rfl hf
  obtain ⟨a,ha,u⟩ := ex
  obtain ⟨b,r⟩ := p.2.2.1 a ha
  have nb := mt (transport p.2.1 r).mpr u
  have kb : K.rel k b := by
    by_contra n
    have ne : ¬ K.rel b k := fun s => nb (k.property.2.inv s)
    have e := g.2.trichotomous ⟨k.val,k.property.1⟩ ⟨b,((p.2.1.2 _ _).mp r).2.1⟩ n ne
    have eq : k.val = b := congrArg Subtype.val e
    exact nb (eq ▸ k.property.2)
  obtain ⟨i,_,s⟩ := ((p.2.1.2 _ _).mp r).2.2.2 _ kb
  obtain ⟨hi,_,d⟩ := (uniqueAt p.2.1 (canonical h g) (.inr k.property.2)).mp s
  exact (ne_of_lt (smaller h ⟨i,hi⟩)) (d.trans hk)

open private baseAccess recover from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.HypClass
open C05_01 StringCodes

private def family (z : Base) (q : ℕ) :=
  kbCode (code '' (C05_02.uniTree z q).val)

private theorem uniformFamily (z : Base) : Uniform z (family z) := by
  let D : Env ℕ := ⟨fun _ => oracle z,id⟩
  have t := C05_02.sectionC (E := D) (Z := fun _ => oracle z) (x := fun _ _ => [])
    (C.last D).query (C.const _ 0) (C.const _ 0) (C.input D).left.left
    (C.input D).left.right (C.input D).right
  obtain ⟨d,hd⟩ := t.program
  obtain ⟨k,hk,_,ek⟩ := OraclePrograms.specialization
  obtain ⟨s,hs,es⟩ := OraclePrograms.substitution
  obtain ⟨b,hb⟩ := KBOrder.effective.1
  refine ⟨fun i => s (k d i) b,hs.comp (hk.comp (.const d) .id) (.const b),fun i q => ?_⟩
  let S := code '' (C05_02.uniTree z i).val
  have u : computes (k d i) (oracle z) (characteristic S) := by
    intro j
    rw [ek]
    have mem : j ∈ S ↔ decode j ∈ (C05_02.uniTree z i).val := by
      constructor
      · rintro ⟨a,p,rfl⟩
        simpa using p
      · exact fun p => ⟨_,p,code_decode j⟩
    have eq : characteristic S j = truth (decode j ∈ (C05_02.uniTree z i).val) := by
      simp [characteristic,truth,bit,mem]
    rw [eq]
    simpa only [D,id_eq,(projections i j).1,(projections i j).2,C05_02.uniTree] using hd (pairT i j)
  rw [es _ _ _ _ u]
  exact hb S q

private theorem represents {A} (h : Pi11 z (C05_02.integers A)) :
    ∃ e, ∀ i, i ∈ A ↔ family z (pairT e i) ∈ WO := by
  obtain ⟨e,p⟩ := C05_02.universalInt z {i | i ∉ A} h
  refine ⟨e,fun i => ?_⟩
  unfold family
  rw [detection _]
  simp [C05_02.uniIff,← p,(projections e i).1,(projections e i).2]

private theorem correct {e} (r : computes e (oracle z) (characteristic (name E)))
    (h : linear E) : program z e = E ∧ valid z e := by
  have eq : program z e = E := congrArg ofName (recover r) |>.trans (coding.1 E)
  refine ⟨eq,fun q => ?_,eq.symm ▸ h⟩
  have m := r q
  unfold characteristic at m
  cases he : bit (name E) q <;> rw [he] at m
  · exact .inl m
  · exact .inr m

private theorem restrictFamily {f} (hf : Uniform z f) (e : ℕ) :
    Uniform z (fun i => f (pairT e i)) := by
  obtain ⟨g,h,r⟩ := hf
  exact ⟨_,h.comp (pairT_pr.comp (.const e) .id),fun i => r _⟩

section Syntax
variable {α : Type} [Primcodable α] {e a b : α → ℕ}

private theorem liftP (h : Primrec e) : Primrec (fun p : ℕ × α => e p.2) :=
  h.comp .snd

private theorem runF (he : Primrec e) (ha : Primrec a) (hb : Primrec b) :
    Form z (fun p _ => b p ∈ phi (e p) (oracle z) (a p)) :=
  Access.run (baseAccess z) he ha hb

private theorem domF (he : Primrec e) (ha : Primrec a) :
    Form z (fun p _ => a p ∈ (program z (e p)).dom) :=
  runF he (pairT_pr.comp (.const 0) ha) (.const 1)

private theorem ltF (he : Primrec e) (ha : Primrec a) (hb : Primrec b) :
    Form z (fun p _ => (program z (e p)).rel (a p) (b p)) :=
  runF he (pairT_pr.comp (Primrec.succ.comp ha) hb) (.const 1)

private theorem rowF (he : Primrec e) (ha : Primrec a) (hb : Primrec b) :
    Form z (fun p x => row (x 0) (e p) (a p) (b p)) :=
  digit (pairT_pr.comp he (pairT_pr.comp ha hb)) (.const 1)

private theorem linIff : linear E ↔
    ∀ i j k, (E.rel i j → i ∈ E.dom ∧ j ∈ E.dom) ∧ ¬ E.rel i i ∧
    (E.rel i j → E.rel j k → E.rel i k) ∧
    (i ∈ E.dom → j ∈ E.dom → ¬ E.rel i j → ¬ E.rel j i → i = j) := by
  constructor
  · rintro ⟨s,l⟩ i j k
    refine ⟨s i j,fun h => l.irrefl ⟨i,(s i i h).1⟩ h,?_,?_⟩
    · intro h g
      exact l.trans ⟨i,(s i j h).1⟩ ⟨j,(s i j h).2⟩ ⟨k,(s j k g).2⟩ h g
    · intro hi hj f g
      exact congrArg Subtype.val (l.trichotomous ⟨i,hi⟩ ⟨j,hj⟩ f g)
  · intro v
    exact ⟨fun i j => (v i j 0).1,{
      irrefl := fun i => (v i 0 0).2.1
      trans := fun i j k => (v i j k).2.2.1
      trichotomous := fun i j f g => Subtype.ext ((v i j 0).2.2.2 i.property j.property f g)
    }⟩

private theorem validF (he : Primrec e) : Form z (fun p _ => valid z (e p)) := by
  simp only [valid,linIff]
  have i : Primrec (fun p : ℕ × ℕ × ℕ × α => p.2.2.1) := liftP (liftP .fst)
  have j : Primrec (fun p : ℕ × ℕ × ℕ × α => p.2.1) := liftP .fst
  have d := liftP (liftP (liftP he))
  exact Form.and
    (Form.all (Form.or (runF (liftP he) .fst (.const 0)) (runF (liftP he) .fst (.const 1))))
    (Form.all (Form.all (Form.all (Form.and
      (impF (ltF d i j) (Form.and (domF d i) (domF d j))) (Form.and
      (Form.neg (ltF d i i)) (Form.and
      (impF (ltF d i j) (impF (ltF d j .fst) (ltF d i .fst)))
      (impF (domF d i) (impF (domF d j) (impF (Form.neg (ltF d i j))
        (impF (Form.neg (ltF d j i)) (Form.pr (Primrec.eq.comp i j))))))))))))

set_option maxHeartbeats 800000 in
private theorem matchF (he : Primrec e) (ha : Primrec a) (hb : Primrec b) :
    Form z (fun p x => Match (program z (a p)) (program z (b p)) (row (x 0) (e p))) := by
  have i : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × α => p.2.2.2.1) := liftP (liftP (liftP .fst))
  have j : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × α => p.2.2.1) := liftP (liftP .fst)
  have u : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × α => p.2.1) := liftP .fst
  have v : Primrec (fun p : ℕ × ℕ × ℕ × α => p.2.2.1) := liftP (liftP .fst)
  have w : Primrec (fun p : ℕ × ℕ × ℕ × α => p.2.1) := liftP .fst
  have A := liftP (liftP ha)
  have B := liftP (liftP hb)
  have D := liftP (liftP he)
  have A' := liftP (liftP A)
  have B' := liftP (liftP B)
  have D' := liftP (liftP D)
  exact Form.and (Form.all (Form.all (Form.all (Form.all
    (impF (rowF D' i j) (impF (rowF D' u .fst)
      (Form.iff (ltF A' u i) (ltF B' .fst j))))))))
    (Form.all (Form.all (Form.iff (rowF D (liftP .fst) .fst)
      (Form.and (domF A (liftP .fst)) (Form.and (domF B .fst) (Form.and
        (Form.all (impF (ltF (liftP A) .fst v)
          (Form.ex (Form.and (ltF B' .fst j) (rowF D' u .fst)))))
        (Form.all (impF (ltF (liftP B) .fst w)
          (Form.ex (Form.and (ltF A' .fst i) (rowF D' .fst u)))))))))))

private theorem ansF (he : Primrec e) (ha : Primrec a) :
    Form z (fun p x => Answer z (program z (e p)) (program z (a p)) (x 0)) := by
  exact Form.and (Form.all (Form.or (digit .fst (.const 0)) (digit .fst (.const 1))))
    (Form.and (matchF (.const 0) ha he) (Form.and
      (Form.all (impF (domF (liftP ha) .fst) (Form.ex (rowF (.const 0) (liftP .fst) .fst))))
      (Form.all (Form.and
        (impF (validF .fst) (matchF (Primrec.succ.comp .fst) .fst (liftP ha)))
        (impF (Form.neg (validF .fst)) (Form.all (Form.all (Form.neg
          (rowF (Primrec.succ.comp (liftP (liftP .fst))) (liftP .fst) .fst)))))))))

private theorem answerArithmetic {D : ℕ → Code} (r : turingLE (name K) (oracle z))
    (g : linear K) (h : Uniform z D) (l : ∀ n, linear (D n)) :
    Form z (fun n : ℕ => fun x => Answer z K (D n) (x 0)) := by
  obtain ⟨e,p⟩ := r
  obtain ⟨f,hf,h⟩ := h
  apply Form.congr (ansF (.const e) hf)
  intro n x
  rw [(correct p g).1,(correct (h n) (l n)).1]

private theorem outputF (he : Primrec e) :
    Form z (fun p x => computes (e p) (oracle z) (x 0)) := by
  apply Form.congr (Form.all (Form.ex (Form.and (digit (liftP .fst) .fst)
    (runF (liftP (liftP he)) (liftP .fst) .fst))))
  intro p x
  simp [computes]
end Syntax

private theorem imageSigma {D : ℕ → Code} {B : Set ℕ}
    (u : Uniform z D) (h : Sigma11 z (C05_02.integers B)) :
    Sigma11 z (C05_02.reals ((fun j => characteristic (name (D j))) '' B)) := by
  obtain ⟨f,hf,hc⟩ := u
  have hs : Sigma11 (m := 1) (r := 1) z (fun a _ => a 0 ∈ B) := by
    apply C05_02.mapSigma h (fun a _ => a) (fun _ _ => Fin.elim0)
    · exact C.input _
    · exact C.const _ 0
  have ho : Arithmetic (m := 1) (r := 1) z (fun a x => computes (f (a 0)) (oracle z) (x 0)) := by
    simpa [Arithmetic,List.ofFn_succ,tupleT] using outputF (z := z) hf 1 id Primrec.id
  have p := (C05_01.finite z _ _ hs (FastCodes.sigmaArith ho)).1
  apply C05_02.sigmaEq ((C05_01.numbers z _).1 p).1
  intro a x
  constructor
  · rintro ⟨i,hi,t⟩
    exact ⟨i,hi,funext fun q => Part.mem_unique (hc i q) (t q)⟩
  · rintro ⟨i,hi,eq⟩
    exact ⟨i,hi,eq ▸ hc i⟩

private theorem bounded {D : ℕ → Code} {B : Set ℕ}
    (u : Uniform z D) (h : Sigma11 z (C05_02.integers B))
    (w : ∀ i, i ∈ B ↔ D i ∈ WO) (l : ∀ i, linear (D i)) :
    ∃ γ < omegaOne z, ∀ i ∈ B, len (l i) < γ := by
  have eq (i) : ofName {q | characteristic (name (D i)) q = 1} = D i := by
    have t : {q | characteristic (name (D i)) q = 1} = name (D i) := by
      ext q
      simp [characteristic,bit]
    rw [t,coding.1 _]
  have sub : (fun j => characteristic (name (D j))) '' B ⊆ C05_02.wellOrders := by
    rintro _ ⟨i,hi,rfl⟩
    refine ⟨C05_02.binary _ ,?_⟩
    change ofName _ ∈ WO
    rw [eq]
    exact (w i).mp hi
  obtain ⟨γ,_,g,b⟩ := D03_02.bound z _ (imageSigma u h) sub
  refine ⟨γ,g,fun i hi => ?_⟩
  have t := b _ ⟨i,hi,rfl⟩
  dsimp only at t
  rw [eq] at t
  unfold len
  generalize_proofs p
  revert p
  rw [whole ((w i).mp hi)]
  exact t

private def test (z : Base) (L : Code) (x : Baire) (e k : ℕ) :=
  ∀ i, i ∈ (program z e).dom → ∃ b, L.rel b k ∧ row x (e+1) i b

private theorem reduceAt {x : Baire} {B : Set ℕ}
    (h : linear L) (big : omegaOne z ≤ len h) (ax : Answer z K L x)
    (hb : Delta11 z (C05_02.integers B))
    {D : ℕ → Code} (l : ∀ j, linear (D j)) (w : ∀ j, j ∈ B ↔ D j ∈ WO)
    {f : ℕ → ℕ} (hf : Primrec f)
    (r : ∀ j, computes (f j) (oracle z) (characteristic (name (D j)))) :
    ∃ k ∈ (wfPart L).dom, ∀ j, valid z (f j) ∧ (j ∈ B ↔ test z L x (f j) k) := by
  obtain ⟨γ,t,b⟩ := bounded ⟨f,hf,r⟩ hb.1 w l
  obtain ⟨k,hk⟩ := existsRank h (t.trans_le big)
  refine ⟨k,k.property,fun j => ?_⟩
  obtain ⟨eq,v⟩ := correct (r j) (l j)
  have m := (ax.2.2.2 (f j)).1 v
  refine ⟨v,?_⟩
  unfold test
  rw [eq] at m ⊢
  constructor
  · intro hj i hi
    have p : i ∈ (wfPart (D j)).dom := ⟨hi,(wf ((w j).mp hj)).apply i⟩
    have lt := (smaller (l j) ⟨i,p⟩).trans (b j hj)
    obtain ⟨a,ha⟩ := existsRank h (lt.trans (t.trans_le big))
    have rel := (cmp h (a := a) (b := k)).mp (ha.trans_lt (lt.trans_eq hk.symm))
    exact ⟨a,rel,(uniqueAt m (canonical (l j) h) (.inl p.2)).mpr ⟨p,a.property,ha.symm⟩⟩
  · intro all
    apply (w j).mpr
    apply (descent _).mpr
    refine ⟨l j,?_⟩
    rintro ⟨g,hg⟩
    obtain ⟨a,s,u⟩ := all (g 0) ((l j).1 _ _ (hg 0)).2
    exact stops ((transport m u).mpr (k.property.2.inv s)) g rfl hg

theorem reduction : Expected.reduction := by
  rintro z K L x _ h bad g ⟨_,he⟩ ax B hb
  obtain ⟨e,w⟩ := represents hb.2
  obtain ⟨f,hf,r⟩ := restrictFamily (uniformFamily z) e
  have big : omegaOne z ≤ len h := he.ge.trans (longEnough g h bad ax)
  obtain ⟨k,p,q⟩ := reduceAt h big ax hb (fun _ => comparison _) w hf r
  exact ⟨f,k,hf,p,q⟩

private theorem testF {α : Type} [Primcodable α] {e k : α → ℕ}
    (r : turingLE (name L) (oracle z)) (he : Primrec e) (hk : Primrec k) :
    Form z (fun a x => test z L (x 0) (e a) (k a)) := by
  have rel : Form z (fun p : ℕ × ℕ × α => fun _ => L.rel p.1 (k p.2.2)) :=
    Form.congr (Form.fixed r (pairT_pr.comp (Primrec.succ.comp .fst) (liftP (liftP hk))))
      (fun _ _ => (bits L _ _).2)
  exact Form.all (impF (domF (liftP he) .fst)
    (Form.ex (Form.and rel (rowF (Primrec.succ.comp (liftP (liftP he))) (liftP .fst) .fst))))

private theorem deltaForm {x : Baire} (hx : x ∈ HYP z)
    {P : ℕ → Reals 1 → Prop} (p : Form z P) :
    Delta11 z (C05_02.integers {i | P i (fun _ => x)}) := by
  let B := {i | P i (fun _ => x)}
  apply (integerSets z B).mpr
  apply (reals z (characteristic B)).mp
  have r := Form.pull p fstT_pr
  have a := Form.pr (z := z) (Primrec.eq.comp sndT_pr (.const 1))
  have b := Form.pr (z := z) (Primrec.eq.comp sndT_pr (.const 0))
  apply viaForm hx (Form.or (Form.and r a) (Form.and (Form.neg r) b))
  intro i j
  by_cases h : P i (fun _ => x) <;>
    simp [B,characteristic,bit,(projections i j).1,(projections i j).2,h,eq_comm]

-- Only the tests obtained from the universal tree family are needed.
-- The diagonal input pairs its family parameter e with the finite cut k.
private theorem negative {x : Baire} (r : turingLE (name L) (oracle z))
    (h : linear L) (big : omegaOne z ≤ len h) (ax : Answer z K L x) : x ∉ HYP z := by
  intro hx
  obtain ⟨f,hf,hc⟩ := uniformFamily z
  let B := {i | ¬ test z L x (f (pairT (fstT i) i)) (sndT i)}
  have hb : Delta11 z (C05_02.integers B) :=
    deltaForm hx (Form.neg (testF r (hf.comp (pairT_pr.comp fstT_pr .id)) sndT_pr))
  obtain ⟨e,w⟩ := represents hb.2
  obtain ⟨k,_,p⟩ := reduceAt h big ax hb (fun _ => comparison _) w
    (hf.comp (pairT_pr.comp (.const e) .id)) (fun i => hc (pairT e i))
  have u := (p (pairT e k)).2
  simp only [B,Set.mem_ofPred_eq,(projections e k).1,(projections e k).2] at u
  exact iff_not_self u.symm

set_option maxHeartbeats 600000 in
theorem table : Expected.table := by
  intro z A ha
  obtain ⟨K,r,g,bad,⟨p,he⟩,nd⟩ := kleeneOrder z
  obtain ⟨e,w⟩ := represents ha
  let D := fun i => family z (pairT e i)
  have u : Uniform z D := restrictFamily (uniformFamily z) e
  have l : ∀ n, linear (D n) := fun _ => comparison _
  have ar := answerArithmetic r g u l
  refine ⟨K,D,r,g,bad,⟨p,he⟩,nd,u,fun n => ⟨l n,w n⟩,?_,fun n => ?_⟩
  · simpa [Arithmetic,List.ofFn_succ,tupleT] using ar 1 id Primrec.id
  have recD : turingLE (name (D n)) (oracle z) := by
    obtain ⟨f,_,t⟩ := u
    exact ⟨_,t n⟩
  constructor
  · intro hn
    have wo := (w n).mp hn
    have lt : len (l n) ≤ len g := (len_lt (l n) wo recD).le.trans he.ge
    obtain ⟨x,ax,un⟩ := good g (l n) wo lt z
    refine ⟨x,ax,ThinSections.singleton z x ?_,un⟩
    have eq : C05_02.reals {x} = (fun _ : Numbers 0 => fun y : Reals 1 =>
        Answer z K (D n) (y 0)) := by
      funext a y
      apply propext
      exact ⟨fun hy => (show y 0 = x from hy).symm ▸ ax,fun hy => un _ hy⟩
    rw [eq]
    exact ar 0 (fun _ => n) (Primrec.const n)
  · intro hn x ax
    exact negative recD (l n) (he.ge.trans (longEnough g (l n) (mt (w n).mpr hn) ax)) ax
end
end PC2D1.FND06.OrderTable
