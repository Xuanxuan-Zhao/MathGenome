import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.CertificateSearch
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.EffectiveSyntax
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Hilbert
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ProofCheck

open FirstOrder FirstOrder.Language JointFoundations.FND03
namespace PC2D1.FND05.CertificateSearch
open EffectiveSyntax Enumeration Computable
universe u v
variable {L : Language.{u,v}} (S : Signature L)
set_option maxHeartbeats 1500000

open FND04 ProofCheck in
theorem arithmetic : Spec.arithmetic := by
  intro P T
  obtain ⟨c,h⟩ := components P T.toFlags
  obtain ⟨pr,hc⟩ := checking P T c h
  refine ⟨c,h,pr,fun a => ?_⟩
  rw [← FND04.Hilbert.localBridge, ← decoration]
  apply exists_congr
  intro n
  rw [(hc n _).2]
  simp [SyntaxCodes.form_injective.eq_iff]

private theorem inductionNode {C : ℕ → Prop} (z : C 0)
    (s : ∀ k a b, C a → C b → C (node k a b)) (c : ℕ) : C c := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    cases c with
    | zero => exact z
    | succ m =>
      obtain ⟨i,r,e⟩ : ∃ i r, Nat.pair i r = m := ⟨_,_,Nat.pair_unpair m⟩
      obtain ⟨a,b,e'⟩ : ∃ a b, Nat.pair a b = r := ⟨_,_,Nat.pair_unpair r⟩
      subst m r
      exact s i a b
        (ih a (Nat.lt_succ_of_le ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))))
        (ih b (Nat.lt_succ_of_le ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _))))

private def rows (n : ℕ) : List (List Bool) :=
  Nat.rec (motive := fun _ => List (List Bool)) [ [] ]
    (fun _ r => r.map (true :: ·) ++ r.map (false :: ·)) n

private theorem rows_pr : Primrec rows :=
  Primrec.nat_rec₁ [ [] ] (Primrec.list_append.comp
    (Primrec.list_map .snd (Primrec.list_cons.comp (.const true) .snd).to₂)
    (Primrec.list_map .snd (Primrec.list_cons.comp (.const false) .snd).to₂)).to₂

private theorem row_mem (l : List Bool) : l ∈ rows l.length := by
  induction l with
  | nil => exact List.mem_cons_self
  | cons b l ih =>
    change b :: l ∈ (rows l.length).map (true :: ·) ++ (rows l.length).map (false :: ·)
    cases b <;> simp [ih]

private def scan (f : List Bool → Bool) (l : List (List Bool)) :=
  Nat.rec (motive := fun _ => Bool) true
    (fun i b => b && f (l.getD i [])) l.length

private theorem scan_iff (f : List Bool → Bool) (l : List (List Bool)) :
    scan f l = true ↔ ∀ v ∈ l, f v = true := by
  have aux (n : ℕ) :
      Nat.rec (motive := fun _ => Bool) true
        (fun i b => b && f (l.getD i [])) n = true ↔ ∀ i < n, f (l.getD i []) = true := by
    induction n with
    | zero => simp
    | succ n ih => simp only [Bool.and_eq_true, ih, Nat.forall_lt_succ_right]
  rw [scan,aux]
  constructor
  · intro h v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
    simpa [List.getD,hi] using h i hi
  · intro h i hi
    simp only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact h _ (List.getElem_mem _)

private def imp (a b : ℕ) := node 7 a b
private def bot := node 4 0 0
private def eqc (a b : ℕ) := node 5 a b

private def interp {B : Type} (z : B) (op : B → B → B) (n : ℕ) (g : ℕ → B) :=
  fold z fun p => bif p.1 == 0 then
    (bif decide (p.2.1 < n) then g p.2.1 else z)
    else op p.2.2.2.1 p.2.2.2.2

private theorem interp_comp {A B : Type} [Primcodable A] [Primcodable B]
    (z : B) {op : B → B → B} {n : A → ℕ} {g : A → ℕ → B}
    (ho : Computable₂ op) (hn : Computable n) (hg : Computable₂ g) :
    Computable₂ (fun a => interp z op (n a) (g a)) := by
  unfold interp
  apply fold_comp
  let T := A × Input B
  have k : Computable (fun p : T => p.2.1) := fst.comp snd
  have a : Computable (fun p : T => p.2.2.1) := fst.comp (snd.comp snd)
  have l : Computable (fun p : T => p.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have r : Computable (fun p : T => p.2.2.2.2.2) := snd.comp (snd.comp (snd.comp (snd.comp snd)))
  exact (cond (Primrec.beq.to_comp.comp k (const 0))
    (cond (Primrec.nat_lt.decide.to_comp.comp a (hn.comp fst)) (hg.comp fst a) (const z))
    (ho.comp l r)).to₂

private def truth (n c : ℕ) (v : List Bool) :=
  interp false (fun x y => (!x) || y) n (fun i => v.getD i false) c

private def entry (ok : ℕ → Bool) (l : List ℕ) (i : ℕ) :=
  bif ok (l.getD i 0) then l.getD i 0 else bot

private def fill (ok : ℕ → Bool) (l : List ℕ) :=
  interp bot imp l.length (entry ok l)

private def taut (ok : ℕ → Bool) (l : List ℕ) (c : ℕ) :=
  bif scan (truth l.length c) (rows l.length) then fill ok l c else 0

private theorem imp_comp : Computable₂ imp :=
  (node_pr.to_comp.comp ((const 7).pair Computable.id)).to₂

private theorem taut_comp {ok : ℕ → Bool} (ho : Computable ok) :
    Computable₂ (taut ok) := by
  have e : Computable₂ (entry ok) := by
    have d := (Primrec.list_getD (0 : ℕ)).to_comp
    exact (cond (ho.comp (d.comp fst snd)) (d.comp fst snd) (const bot)).to₂
  have fi : Computable₂ (fill ok) := interp_comp bot imp_comp list_length e
  have tr : Computable₂ (fun (p : ℕ × List Bool) c => truth p.1 c p.2) := by
    exact interp_comp false
      (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp fst) snd).to₂ fst
      ((Primrec.list_getD false).to_comp.comp (snd.comp fst) snd).to₂
  let T := List ℕ × ℕ
  have n : Computable (fun p : T => p.1.length) := list_length.comp fst
  have r := rows_pr.to_comp.comp n
  have sc : Computable (fun p : T => scan (truth p.1.length p.2) (rows p.1.length)) := by
    unfold scan
    exact nat_rec (list_length.comp r) (const true)
      (Primrec.and.to_comp.comp (snd.comp snd)
        (tr.comp ((n.comp fst).pair ((Primrec.list_getD ([] : List Bool)).to_comp.comp
          (r.comp fst) (fst.comp snd))) (snd.comp fst))).to₂
  exact (cond sc (fi.comp fst snd) (const 0)).to₂

private theorem form_bot : form S (⊥ : NamedFormula L) = bot := rfl
private theorem form_imp (p q : NamedFormula L) :
    form S (p.imp q) = imp (form S p) (form S q) := by rw [form,fc]; rfl

private theorem form_ne (p : NamedFormula L) : form S p ≠ 0 := by
  cases p <;> simp [form,fc]

private theorem truth_imp (x y : Bool) : ((!x) || y) = true ↔ (x = true → y = true) := by
  cases x <;> cases y <;> simp

variable {ok : ℕ → Bool}
private theorem taut_complete (ho : ∀ c, ok c = true ↔ c ∈ Set.range (form S))
    {n : ℕ} (a : PropPattern n) (f : Fin n → NamedFormula L) (h : ∀ v, a.eval v) :
    taut ok (List.ofFn fun i => form S (f i)) (pattern a) = form S (a.instantiate f) := by
  let l := List.ofFn fun i => form S (f i)
  have len : l.length = n := List.length_ofFn
  have aux (p : PropPattern n) : fill ok l (pattern p) = form S (p.instantiate f) ∧
      ∀ v, truth l.length (pattern p) v = true ↔
        p.eval (fun i => v.getD i.val false = true) := by
    induction p with
    | falsum => simp [fill,truth,interp,pattern,PropPattern.eval,PropPattern.instantiate,form_bot]
    | atom i =>
      have he : l.getD i.val 0 = form S (f i) := by simp [l,List.getD]
      have hm := (ho (form S (f i))).mpr ⟨_,rfl⟩
      have ee : entry ok l i.val = form S (f i) := by rw [entry,he,hm]; rfl
      simp [fill,truth,interp,pattern,PropPattern.eval,PropPattern.instantiate,len,i.isLt,ee]
    | imp p q hp hq =>
      simp only [fill,truth,interp] at hp hq ⊢
      simp only [fold_node,show (1 == (0 : ℕ)) = false from rfl,Bool.cond_false,pattern,PropPattern.instantiate,PropPattern.eval,form_imp,hp.1,hq.1,truth_imp,hp.2,hq.2]
      simp
  have ht := (scan_iff (truth l.length (pattern a)) (rows l.length)).mpr
    (fun v _ => ((aux a).2 v).mpr (h _))
  unfold taut
  rw [ht]
  exact (aux a).1

private def Safe (T : L.Theory) (b : ℕ) :=
  b ≠ 0 → ∃ p, form S p = b ∧ Hilbert.Derives T p

private theorem taut_sound (ho : ∀ c, ok c = true ↔ c ∈ Set.range (form S))
    (T : L.Theory) (l : List ℕ) (c : ℕ) : Safe S T (taut ok l c) := by
  classical
  have ex (i : Fin l.length) : ∃ p, form S p = entry ok l i.val := by
    unfold entry
    cases h : ok (l.getD i.val 0)
    · exact ⟨⊥,form_bot S⟩
    · exact (ho _).mp h
  choose f hf using ex
  have aux (k : ℕ) : ∃ a : PropPattern l.length,
      fill ok l k = form S (a.instantiate f) ∧ ∀ v, truth l.length k v = true ↔
        a.eval (fun i => v.getD i.val false = true) := by
    induction k using inductionNode with
    | z => exact ⟨.falsum, by simp [fill,interp,PropPattern.instantiate,form_bot],fun v => by simp [truth,interp,PropPattern.eval]⟩
    | s t a b ha hb =>
      rcases ha with ⟨p,hp,ep⟩
      rcases hb with ⟨q,hq,eq⟩
      by_cases ht : t = 0
      · subst t
        by_cases h : a < l.length
        · refine ⟨.atom ⟨a,h⟩,?_,?_⟩
          · simp [fill,interp,h,PropPattern.instantiate,hf]
          · simp [truth,interp,h,PropPattern.eval]
        · exact ⟨.falsum,by simp [fill,interp,h,PropPattern.instantiate,form_bot],
            by simp [truth,interp,h,PropPattern.eval]⟩
      · refine ⟨.imp p q,?_,?_⟩
        · simp only [fill,interp,fold_node,beq_eq_false_iff_ne.mpr ht,Bool.cond_false,
            PropPattern.instantiate,form_imp] at hp hq ⊢
          rw [hp,hq]
        · simp only [truth,interp,fold_node,beq_eq_false_iff_ne.mpr ht,Bool.cond_false,
            PropPattern.eval,truth_imp] at ep eq ⊢
          intro v
          rw [ep,eq]
  obtain ⟨p,hp,ep⟩ := aux c
  unfold taut
  cases h : scan (truth l.length c) (rows l.length)
  · exact fun hn => (hn rfl).elim
  · refine fun _ => ⟨_,hp.symm,⟨.taut p f ?_⟩⟩
    intro v
    let w := List.ofFn fun i => decide (v i)
    have hw : w ∈ rows l.length := by simpa [w] using row_mem w
    have hv : (fun i : Fin l.length => w.getD i.val false = true) = v := by
      funext i
      simp [w,List.getD]
    rw [← hv,← ep]
    exact (scan_iff _ _).mp h w hw

private structure Ops where
  tm : ℕ → Bool
  fm : ℕ → Bool
  sn : ℕ → Bool
  vars : ℕ → List ℕ
  sub : ℕ × ℕ × ℕ → ℕ
  gen : ℕ × ℕ → ℕ
  ct : Computable tm
  cf : Computable fm
  cs : Computable sn
  cv : Computable vars
  cu : Computable sub
  cg : Computable gen

private structure Valid (o : Ops) : Prop where
  tm : ∀ c, o.tm c = true ↔ c ∈ Set.range (term S)
  fm : ∀ c, o.fm c = true ↔ c ∈ Set.range (form S)
  sn : ∀ c, o.sn c = true ↔ c ∈ Set.range (sent S)
  vars : ∀ p, (o.vars (form S p)).toFinset = p.freeVarFinset
  sub : ∀ p x r, o.sub (form S p,x,term S r) = form S (substName x r p)
  gen : ∀ p x, o.gen (form S p,x) = form S (forallName x p)

private theorem getOps : ∃ o, Valid S o := by
  obtain ⟨t,f,s,ct,cf,cs,ht,hf,hs⟩ := tests S
  obtain ⟨v,cv,_,hv,_⟩ := vars S
  obtain ⟨u,cu,_,hu,_,g,cg,hg⟩ := ops S
  exact ⟨⟨t,f,s,v,u,g,ct,cf,cs,cv,cu,cg⟩,ht,hf,hs,hv,hu,hg⟩

open FND04 (PRScheme)
open FND04.ProofCheck (tester testerPR)
private def gate (b : Bool) (n : ℕ) := bif b then n else 0

private def step (o : Ops) (r : PRScheme 2) (d : Input ℕ) :=
  let k := d.1.unpair.1
  let x := d.1.unpair.2
  let a := d.2.1
  let b := d.2.2.1
  let l := d.2.2.2.1
  let m := d.2.2.2.2
  let s := b.unpair.1
  let t := b.unpair.2
  bif k == 0 then gate (o.sn a && tester r a b == 1) a else
  bif k == 1 then taut o.fm (Denumerable.ofNat (List ℕ) b) a else
  bif k == 2 then gate (o.fm a && o.tm b) (imp (o.gen (a,x)) (o.sub (a,x,b))) else
  bif k == 3 then gate (o.fm a && o.fm b && decide (x ∉ o.vars a))
    (imp (o.gen (imp a b,x)) (imp a (o.gen (b,x)))) else
  bif k == 4 then gate (o.tm a) (eqc a a) else
  bif k == 5 then gate (o.fm a && o.tm s && o.tm t)
    (imp (eqc s t) (imp (o.sub (a,x,s)) (o.sub (a,x,t)))) else
  bif k == 6 then gate (o.fm x && !(m == 0) && l == imp m x) x else
  gate (!(l == 0)) (o.gen (l,x))

private def check (o : Ops) (r : PRScheme 2) := fold 0 (step o r)

private theorem check_comp (o : Ops) (r : PRScheme 2) : Computable (check o r) := by
  have mem : PrimrecRel (fun l : List ℕ => fun x : ℕ => x ∉ l) := by
    apply PrimrecRel.not
    exact (Primrec.eq.exists_mem_list).of_eq (by simp)
  have ec : Computable₂ eqc := (node_pr.to_comp.comp ((const 5).pair Computable.id)).to₂
  have g : Computable₂ gate := (cond fst snd (const 0)).to₂
  have a : Computable (fun d : Input ℕ => d.2.1) := fst.comp snd
  have b : Computable (fun d : Input ℕ => d.2.2.1) := fst.comp (snd.comp snd)
  have l : Computable (fun d : Input ℕ => d.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have m : Computable (fun d : Input ℕ => d.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have k : Computable (fun d : Input ℕ => d.1.unpair.1) := fst.comp (unpair.comp fst)
  have x : Computable (fun d : Input ℕ => d.1.unpair.2) := snd.comp (unpair.comp fst)
  have s := fst.comp (unpair.comp b)
  have t := snd.comp (unpair.comp b)
  have tag := fun i : ℕ => Primrec.beq.to_comp.comp k (const i)
  have andc := Primrec.and.to_comp
  have nz := fun {f : Input ℕ → ℕ} (hf : Computable f) =>
    Primrec.not.to_comp.comp (Primrec.beq.to_comp.comp hf (const 0))
  have ax := g.comp (andc.comp (o.cs.comp a)
    (Primrec.beq.to_comp.comp ((testerPR r).to_comp.comp a b) (const 1))) a
  have ta := (taut_comp o.cf).comp ((Computable.ofNat (List ℕ)).comp b) a
  have inst := g.comp (andc.comp (o.cf.comp a) (o.ct.comp b))
    (imp_comp.comp (o.cg.comp (a.pair x)) (o.cu.comp (a.pair (x.pair b))))
  have dist := g.comp (andc.comp (andc.comp (o.cf.comp a) (o.cf.comp b))
      (mem.decide.to_comp.comp (o.cv.comp a) x))
    (imp_comp.comp (o.cg.comp ((imp_comp.comp a b).pair x))
      (imp_comp.comp a (o.cg.comp (b.pair x))))
  have refl := g.comp (o.ct.comp a) (ec.comp a a)
  have rep := g.comp (andc.comp (andc.comp (o.cf.comp a) (o.ct.comp s)) (o.ct.comp t))
    (imp_comp.comp (ec.comp s t) (imp_comp.comp (o.cu.comp (a.pair (x.pair s)))
      (o.cu.comp (a.pair (x.pair t)))))
  have mp := g.comp (andc.comp (andc.comp (o.cf.comp x) (nz m))
    (Primrec.beq.to_comp.comp l (imp_comp.comp m x))) x
  have gen := g.comp (nz l) (o.cg.comp (l.pair x))
  have st : Computable (step o r) := cond (tag 0) ax (cond (tag 1) ta
    (cond (tag 2) inst (cond (tag 3) dist (cond (tag 4) refl (cond (tag 5) rep
      (cond (tag 6) mp gen))))))
  exact (fold_comp (A := ℕ) (g := fun _ => step o r) 0 (st.comp snd).to₂).comp (const 0) Computable.id

private theorem form_eq (s t : NamedTerm L) :
    form S (s.equal t) = eqc (term S s) (term S t) := by
  change fc S id (.equal (n := 0) (s.relabel Sum.inl) (t.relabel Sum.inl)) = _
  rw [fc,lift_term,lift_term]
  rfl

private theorem check_node (o : Ops) (r : PRScheme 2) (k a b : ℕ) :
    check o r (node k a b) = step o r (k,a,b,check o r a,check o r b) :=
  fold_node _ _ _ _ _

variable {o : Ops} (h : Valid S o) {T : L.Theory} {r : PRScheme 2}
include h in
private theorem complete {w : L.Sentence → ℕ}
    (hw : ∀ s ∈ T, tester r (sent S s) (w s) = 1)
    {p} (d : HilbertTree T p) : check o r (annotate S w d) = form S p := by
  have ft (p) := (h.fm (form S p)).mpr ⟨p,rfl⟩
  have tt (t) := (h.tm (term S t)).mpr ⟨t,rfl⟩
  have st (s) := (h.sn (sent S s)).mpr ⟨s,rfl⟩
  induction d with
  | premise s hs =>
    simp [annotate,check_node,step,gate,st,hw s hs,(coding S).2.2.2.1]
  | taut a f ha =>
    simp only [annotate,check_node,step,Nat.unpair_pair,Denumerable.ofNat_encode]
    exact taut_complete S h.fm a f ha
  | inst x p t =>
    simp [annotate,check_node,step,gate,ft,tt,h.gen,h.sub,form_imp]
  | dist x p q hx =>
    have hn : x ∉ o.vars (form S p) := by
      simpa [← h.vars p] using hx
    simp only [annotate,check_node,step,Nat.unpair_pair]
    change gate (o.fm (form S p) && o.fm (form S q) && decide (x ∉ o.vars (form S p)))
      (imp (o.gen (imp (form S p) (form S q),x))
        (imp (form S p) (o.gen (form S q,x)))) = _
    rw [← form_imp]
    rw [h.gen,h.gen]
    simp [gate,ft,hn,form_imp]
  | refl t => simp [annotate,check_node,step,gate,tt,form_eq]
  | replace x p s t =>
    simp [annotate,check_node,step,gate,ft,tt,h.sub,form_imp,form_eq]
  | mp d e hd he =>
    simp [annotate,check_node,step,gate,hd,he,ft,form_imp,form_ne]
  | gen x d hd =>
    simp [annotate,check_node,step,gate,hd,form_ne,h.gen]

private theorem gate_safe {c : Bool} {n : ℕ} (g : c = true → Safe S T n) :
    Safe S T (gate c n) := by
  cases c
  · exact fun h => (h rfl).elim
  · exact g rfl

private theorem safe_of (p : NamedFormula L) (d : HilbertTree T p) :
    Safe S T (form S p) := fun _ => ⟨p,rfl,⟨d⟩⟩

include h in
private theorem sound (hr : ∀ s, s ∈ T ↔ ∃ i, tester r (sent S s) i = 1)
    (n : ℕ) : Safe S T (check o r n) := by
  induction n using inductionNode with
  | z =>
    rw [check,fold_zero]
    exact fun hn => (hn rfl).elim
  | s k a b ha hb =>
    rw [check_node]
    let x := k.unpair.2
    simp only [step,Bool.cond_eq_ite]
    split_ifs
    · apply gate_safe
      simp only [Bool.and_eq_true,beq_iff_eq]
      rintro ⟨hs,he⟩
      obtain ⟨s,rfl⟩ := (h.sn _).mp hs
      rw [← (coding S).2.2.2.1 s]
      exact safe_of S _ (.premise s ((hr s).mpr ⟨b,he⟩))
    · exact taut_sound S h.fm _ _ _
    · apply gate_safe
      simp only [Bool.and_eq_true]
      rintro ⟨hp,ht⟩
      obtain ⟨p,rfl⟩ := (h.fm _).mp hp
      obtain ⟨t,rfl⟩ := (h.tm _).mp ht
      rw [h.gen,h.sub,← form_imp]
      exact safe_of S _ (.inst x p t)
    · apply gate_safe
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      rintro ⟨⟨hp,hq⟩,hn⟩
      obtain ⟨p,rfl⟩ := (h.fm _).mp hp
      obtain ⟨q,rfl⟩ := (h.fm _).mp hq
      rw [← form_imp,h.gen,h.gen,← form_imp,← form_imp]
      exact safe_of S _ (.dist x p q (by simpa [← h.vars p] using hn))
    · apply gate_safe
      intro ht
      obtain ⟨t,rfl⟩ := (h.tm _).mp ht
      rw [← form_eq]
      exact safe_of S _ (.refl t)
    · apply gate_safe
      simp only [Bool.and_eq_true]
      rintro ⟨⟨hp,hs⟩,ht⟩
      obtain ⟨p,rfl⟩ := (h.fm _).mp hp
      obtain ⟨s,es⟩ := (h.tm _).mp hs
      obtain ⟨t,et⟩ := (h.tm _).mp ht
      rw [← es,← et,← form_eq,h.sub,h.sub,← form_imp,← form_imp]
      exact safe_of S _ (.replace x p s t)
    · apply gate_safe
      simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,beq_iff_eq]
      rintro ⟨⟨hq,hm⟩,he⟩
      obtain ⟨q,eq⟩ := (h.fm _).mp hq
      obtain ⟨p,ep,⟨dp⟩⟩ := hb hm
      rw [← ep,← eq,← form_imp] at he
      obtain ⟨u,eu,⟨du⟩⟩ := ha (he.symm ▸ form_ne S (p.imp q))
      have hu := (coding S).2.1 (eu.trans he)
      subst u
      rw [← eq]
      exact safe_of S _ (.mp du dp)
    · apply gate_safe
      simp only [Bool.not_eq_true',beq_eq_false_iff_ne]
      intro hn
      obtain ⟨p,ep,⟨d⟩⟩ := ha hn
      rw [← ep,h.gen]
      exact safe_of S _ (.gen x d)

theorem certificates : Spec.certificates := by
  classical
  intro L S T hT
  obtain ⟨o,ho⟩ := getOps S
  obtain ⟨r,_,hr⟩ := (C02_01.presentations _).2.2.2.mp hT
  have hs (s : L.Sentence) : s ∈ T ↔ ∃ i, tester r (sent S s) i = 1 := by
    change s ∈ T ↔ sent S s ∈ {x | ∃ i, r.eval ![x,i] = 1}
    rw [hr]
    constructor
    · exact fun h => ⟨s,h,rfl⟩
    · rintro ⟨t,ht,e⟩
      exact (coding S).2.2.1 e ▸ ht
  have ex (s : L.Sentence) : ∃ i, s ∈ T → tester r (sent S s) i = 1 := by
    by_cases e : s ∈ T
    · obtain ⟨i,hi⟩ := (hs s).mp e
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun h => (e h).elim⟩
  choose w hw using ex
  have hc := @complete L S o ho T r w hw
  have hd := sound S ho hs
  have iffD (p : NamedFormula L) : (∃ n, check o r n = form S p) ↔ Hilbert.Derives T p := by
    constructor
    · rintro ⟨n,hn⟩
      obtain ⟨q,hq,d⟩ := hd n (fun e => form_ne S p (hn.symm.trans e))
      exact (coding S).2.1 (hq.trans hn) ▸ d
    · rintro ⟨d⟩
      exact ⟨_,hc d⟩
  refine ⟨r,w,check o r,hs,hw,check_comp o r,hc,hd,iffD,?_,?_⟩
  · intro s
    rw [← (coding S).2.2.2.1 s,iffD]
    exact strongCompleteness T s
  · intro U e a
    rw [iffD,e,FND04.Hilbert.localBridge]

theorem search : Spec.search := by
  intro L S T hT
  obtain ⟨_,_,c,_,_,hc,_,_,_,hs,_⟩ := certificates S T hT
  obtain ⟨_,_,b,_,_,hb,_,_,he⟩ := tests S
  let test (x n : ℕ) := b x && (c n == x)
  have ht : Computable₂ test :=
    (Primrec.and.to_comp.comp (hb.comp fst) (Primrec.beq.to_comp.comp (hc.comp snd) fst)).to₂
  refine (C02_01.presentations _).1.mpr
    ⟨fun x => Nat.rfind fun n => Part.some (test x n),Partrec.rfind ht.partrec₂,?_⟩
  intro x
  change (∃ n, true ∈ Part.some (test x n) ∧ ∀ k < n, (Part.some (test x k)).Dom) ↔ _
  have yes (n) : true ∈ Part.some (test x n) ↔ x ∈ Set.range (sent S) ∧ c n = x := by
    unfold test
    rw [Part.mem_some_iff,eq_comm,Bool.and_eq_true,he,beq_iff_eq]
  constructor
  · rintro ⟨n,hn,_⟩
    obtain ⟨⟨s,rfl⟩,h⟩ := (yes n).mp hn
    exact ⟨s,(hs s).mp ⟨n,h⟩,rfl⟩
  · rintro ⟨s,h,rfl⟩
    obtain ⟨n,hn⟩ := (hs s).mpr h
    exact ⟨n,(yes n).mpr ⟨⟨s,rfl⟩,hn⟩,fun _ _ => Part.some_dom _⟩

end PC2D1.FND05.CertificateSearch
