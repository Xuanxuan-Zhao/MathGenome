import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_06a
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_02
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.D03_06a
open FND05 Lightface SequenceTrees KBOrder Oracle C05_05 StringCodes
open FND04.PairData FND04.Pair
open private cut cutRed linTrans from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.KBOrder
open private Form Form.pull Form.congr Form.neg Form.and Form.or Form.ex Form.all
  Form.fixed Form.pr from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.JumpHierarchy
open private digit from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.HypClass
noncomputable section
open scoped Classical

variable {z : Base} {K D : Code}

private theorem stops {r : ℕ → ℕ → Prop} {a} (h : Acc r a) :
    ∀ f : Baire, f 0 = a → (∀ n, r (f (n+1)) (f n)) → False := by
  induction h with
  | intro a _ ih =>
    rintro f rfl hf
    exact ih _ (hf 0) (fun i => f (i+1)) rfl (fun i => hf (i+1))

theorem partWO (hl : linear K) : wfPart K ∈ WO := by
  let _ := hl.2
  let e : RelEmbedding (onField (wfPart K)) (onField K) := {
    toFun := fun i => ⟨i.val,i.property.1⟩
    inj' := fun _ _ h => Subtype.ext (congrArg (fun y : K.dom => y.val) h)
    map_rel_iff' := fun {i j} => ⟨fun h => ⟨i.property,j.property,h⟩,fun h => h.2.2⟩ }
  apply (descent _).mpr
  refine ⟨⟨fun _ _ h => ⟨h.1,h.2.1⟩,e.isStrictTotalOrder⟩,?_⟩
  rintro ⟨f,h⟩
  exact stops (h 0).2.1.2 f rfl (fun n => (h n).2.2)

theorem partBound (hl : linear K) (hr : turingLE (name K) (oracle z)) :
    orderType (wfPart K) (partWO hl) ≤ omegaOne z := by
  let _ := (partWO hl).2
  by_contra! h
  obtain ⟨a,ha⟩ := Ordinal.typein_surj (onField (wfPart K)) h
  have mem (i : (cut a K).dom) : i.val ∈ (wfPart K).dom :=
    ⟨(hl.1 _ _ i.property).1,a.property.2.inv i.property⟩
  let e : RelEmbedding (onField (cut a K))
      (Subrel (onField (wfPart K)) (onField (wfPart K) · a)) := {
    toFun := fun i => ⟨⟨i.val,mem i⟩,mem i,a.property,i.property⟩
    inj' := fun _ _ eq => Subtype.ext (congrArg (fun x => x.val.val) eq)
    map_rel_iff' := fun {i j} =>
      ⟨fun p => ⟨i.property,j.property,p.2.2⟩,fun p => ⟨mem i,mem j,p.2.2⟩⟩ }
  have sur : Function.Surjective e := fun i => ⟨⟨i.val.val,i.property.2.2⟩,rfl⟩
  have g : cut a K ∈ WO := ⟨fun _ _ p => ⟨p.1,p.2.1⟩,e.isWellOrder⟩
  let _ := g.2
  have bad : omegaOne z ∈ recursiveTypes z :=
    ⟨_,g,transfer hr (cutRed a K), (RelIso.ofSurjective e sur).ordinalType_congr.trans ha⟩
  rw [(bound z).1] at bad
  exact lt_irrefl (omegaOne z) bad

private theorem step {a} (h : ¬ Acc K.rel a) : ∃ b, K.rel b a ∧ ¬ Acc K.rel b := by
  by_contra! p
  exact h (.intro _ p)

private theorem chain {a} : ¬ Acc K.rel a ↔
    ∃ f : Baire, f 0 = a ∧ ∀ n, K.rel (f (n+1)) (f n) := by
  constructor
  · intro h
    let S := {i // ¬ Acc K.rel i}
    let g : S → S := fun i => ⟨(step i.property).choose,(step i.property).choose_spec.2⟩
    let f : ℕ → S := Nat.rec ⟨a,h⟩ (fun _ i => g i)
    exact ⟨fun i => (f i).val,rfl,fun n => (step (f n).property).choose_spec.1⟩
  · rintro ⟨f,e,h⟩ p
    exact stops p f e h

private def mapsBelow (K D : Code) (a : ℕ) (x : Baire) :=
  (∀ i, K.rel i a → x i ∈ D.dom) ∧
  ∀ i j, K.rel j a → K.rel i j → D.rel (x i) (x j)

private theorem criterion (hl : linear K) (hd : D ∈ WO)
    (he : orderType (wfPart K) (partWO hl) = orderType D hd) (a : ℕ) :
    Acc K.rel a ↔ ∃ x, mapsBelow K D a x := by
  let _ := (partWO hl).2
  let _ := hd.2
  constructor
  · intro ha
    obtain ⟨e⟩ := Ordinal.type_le_iff.mp (show Ordinal.type (onField (wfPart K)) ≤
      Ordinal.type (onField D) from he.le)
    let x : Baire := fun i => if h : i ∈ (wfPart K).dom then (e ⟨i,h⟩).val else 0
    have m {i} (p : K.rel i a) : i ∈ (wfPart K).dom := ⟨(hl.1 _ _ p).1,ha.inv p⟩
    refine ⟨x,fun i p => ?_,fun i j p q => ?_⟩
    · simp only [x,dite_eq_left (m p)]
      exact (e ⟨i,m p⟩).property
    · have u := m (linTrans hl q p)
      simp only [x,dite_eq_left u,dite_eq_left (m p)]
      have w : onField (wfPart K) ⟨i,u⟩ ⟨j,m p⟩ := ⟨u,m p,q⟩
      exact e.map_rel_iff.mpr w
  · rintro ⟨x,_,h⟩
    by_contra hn
    obtain ⟨f,rfl,hf⟩ := chain.mp hn
    have p (n : ℕ) : K.rel (f (n+1)) (f 0) := by
      induction n with
      | zero => exact hf 0
      | succ n ih => exact linTrans hl (hf _) ih
    exact ((descent _).mp hd).2 ⟨fun n => x (f (n+1)),fun n => h _ _ (p n) (hf _)⟩


variable {α : Type} [Primcodable α] {i j : α → ℕ}
private theorem impF {P Q : α → Reals 1 → Prop} (h : Form z P) (k : Form z Q) :
    Form z (fun a x => P a x → Q a x) :=
  Form.congr (Form.neg (Form.and h (Form.neg k))) (by intros; tauto)

private theorem relF (hr : turingLE (name K) (oracle z)) (hi : Primrec i) (hj : Primrec j) :
    Form z (fun a _ => K.rel (i a) (j a)) :=
  Form.congr (Form.fixed hr (pairT_pr.comp (Primrec.succ.comp hi) hj))
    (fun _ _ => (bits K _ _).2)

private theorem readF (hi : Primrec i) {P : ℕ × α → Reals 1 → Prop}
    (hp : Form z P) : Form z (fun a x => P (x 0 (i a),a) x) :=
  Form.congr (Form.ex (Form.and (digit (hi.comp Primrec.snd) Primrec.fst) hp))
    (by intros; simp)

private theorem readRel (hr : turingLE (name K) (oracle z)) (hi : Primrec i) (hj : Primrec j) :
    Form z (fun a x => K.rel (x 0 (i a)) (x 0 (j a))) := by
  have p := relF hr (Primrec.fst.comp (Primrec.snd (α := ℕ) (β := ℕ × α))) Primrec.fst
  exact readF hi (readF (hj.comp Primrec.snd) p)

private theorem accHyp (hl : linear K) (hr : turingLE (name K) (oracle z))
    (hd : D ∈ WO) (hs : turingLE (name D) (oracle z))
    (he : orderType (wfPart K) (partWO hl) = orderType D hd) :
    characteristic {a | Acc K.rel a} ∈ HYP z := by
  apply (reals z _).mpr
  apply (integerSets z {a | Acc K.rel a}).mp
  have dom : Form z (fun a : ℕ × ℕ => fun x => x 0 a.1 ∈ D.dom) := by
    have p : Form z (fun a : ℕ × ℕ × ℕ => fun _ => a.1 ∈ D.dom) :=
      Form.congr (Form.fixed hs (pairT_pr.comp (.const 0) Primrec.fst))
        (fun _ _ => (bits D _ 0).1)
    exact readF Primrec.fst p
  have u : Primrec (fun a : ℕ × ℕ × ℕ => a.2.1) := .comp .fst .snd
  have v : Primrec (fun a : ℕ × ℕ × ℕ => a.2.2) := .comp .snd .snd
  have h : Form z (fun a : ℕ => fun x => mapsBelow K D a (x 0)) :=
    Form.and (Form.all (impF (relF hr Primrec.fst Primrec.snd) dom))
      (Form.all (Form.all (impF (relF hr Primrec.fst v)
        (impF (relF hr u Primrec.fst) (readRel hs u Primrec.fst)))))
  have k : Form z (fun a : ℕ => fun x => x 0 0 = a ∧ ∀ n, K.rel (x 0 (n+1)) (x 0 n)) :=
    Form.and (digit (.const 0) Primrec.id)
      (Form.all (readRel hr (Primrec.succ.comp Primrec.fst) Primrec.fst))
  refine ⟨⟨_,h 1 id Primrec.id,?_⟩,⟨_,k 1 id Primrec.id,?_⟩⟩
  · intro a x
    simpa only [List.ofFn_succ,List.ofFn_zero,tupleT,id_eq,Fin.cons_zero,Set.mem_ofPred_eq] using
      criterion hl hd he (a 0)
  · intro a x
    simpa only [List.ofFn_succ,List.ofFn_zero,tupleT,id_eq,Fin.cons_zero,Set.mem_ofPred_eq] using
      (chain (K := K) (a := a 0))

private theorem viaForm {f g : Baire} (hf : f ∈ HYP z) {P : ℕ → Reals 1 → Prop}
    (hp : Form z P) (e : ∀ i j, P (pairT i j) (fun _ => f) ↔ g i = j) :
    g ∈ HYP z := by
  apply (D03_03.graphBridge z g).mpr
  apply D03_03.hyper z f g ((D03_03.graphBridge z f).mp hf) _ (hp 2 id Primrec.id)
  intro a
  simpa [List.ofFn_succ,tupleT] using e (a 0) (a 1)


private def good (K : Code) (x : Baire) (i j : ℕ) := K.rel j i ∧ x j = 0
private def next (K : Code) (x : Baire) (i j : ℕ) :=
  good K x i j ∧ ∀ b, b < j → ¬ good K x i b

private theorem goodF (hr : turingLE (name K) (oracle z)) (hi : Primrec i) (hj : Primrec j) :
    Form z (fun a x => good K (x 0) (i a) (j a)) :=
  Form.and (relF hr hj hi) (digit hj (.const 0))

private theorem nextF (hr : turingLE (name K) (oracle z)) (hi : Primrec i) (hj : Primrec j) :
    Form z (fun a x => next K (x 0) (i a) (j a)) :=
  Form.and (goodF hr hi hj) (Form.all
    (impF (Form.pr (Primrec.nat_lt.comp Primrec.fst (hj.comp Primrec.snd)))
      (Form.neg (goodF hr (hi.comp Primrec.snd) Primrec.fst))))

private def traceAt (q n : ℕ) := (decode q).getD n 0
private theorem tracePR : Primrec₂ traceAt :=
  ((Primrec.list_getD 0).comp (decode_pr.comp Primrec.fst) Primrec.snd).to₂

private def runTo (K : Code) (a p : ℕ) (x : Reals 1) :=
  ∃ q, traceAt q 0 = a ∧ traceAt q (fstT p) = sndT p ∧
    ∀ n, n < fstT p → next K (x 0) (traceAt q n) (traceAt q (n+1))

private theorem runF (hr : turingLE (name K) (oracle z)) (a : ℕ) :
    Form z (runTo K a) := by
  have q : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := .comp .fst .snd
  have n := fstT_pr.comp (Primrec.snd.comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ)))
  exact Form.ex (Form.and
    (Form.pr (Primrec.eq.comp (tracePR.comp Primrec.fst (.const 0)) (.const a)))
    (Form.and (Form.pr (Primrec.eq.comp (tracePR.comp Primrec.fst (fstT_pr.comp Primrec.snd))
      (sndT_pr.comp Primrec.snd)))
      (Form.all (impF (Form.pr (Primrec.nat_lt.comp Primrec.fst n))
        (nextF hr (tracePR.comp q Primrec.fst) (tracePR.comp q (Primrec.succ.comp Primrec.fst)))))))

private theorem runIff {f x : Baire} (h : ∀ n, next K x (f n) (f (n+1))) (i j : ℕ) :
    runTo K (f 0) (pairT i j) (fun _ => x) ↔ f i = j := by
  unfold runTo
  rw [(projections _ _).1,(projections _ _).2]
  constructor
  · rintro ⟨q,h0,hj,hq⟩
    have e (n) (hn : n ≤ i) : traceAt q n = f n := by
      induction n with
      | zero => exact h0
      | succ n ih =>
        have p := hq n hn
        rw [ih (by omega)] at p
        exact le_antisymm (le_of_not_gt (fun u => p.2 _ u (h n).1))
          (le_of_not_gt (fun u => (h n).2 _ u p.1))
    exact (e i le_rfl).symm.trans hj
  · rintro rfl
    let q := code (initial f (i+1))
    have e (n) (hn : n ≤ i) : traceAt q n = f n := by
      simp only [traceAt,q,inverse.1,SequenceTrees.initial,List.getD]
      rw [List.getElem?_eq_getElem (by simpa using Nat.lt_succ_of_le hn)]
      simp only [List.getElem_ofFn,Option.getD_some]
    refine ⟨q,e 0 (by omega),e i le_rfl,fun n hn => ?_⟩
    rw [e n hn.le,e _ hn]
    exact h n

private theorem hypDescent (hl : linear K) (hr : turingLE (name K) (oracle z))
    (hi : K ∉ WO) (hx : characteristic {a | Acc K.rel a} ∈ HYP z) :
    ∃ f ∈ HYP z, ∀ n, K.rel (f (n+1)) (f n) := by
  let x := characteristic {a | Acc K.rel a}
  have zero (i) : x i = 0 ↔ ¬ Acc K.rel i := by
    by_cases h : Acc K.rel i <;> simp [x,characteristic,bit,h]
  have ex : ∃ f : Baire, ∀ n, K.rel (f (n+1)) (f n) := by
    by_contra hn
    exact hi ((descent _).mpr ⟨hl,hn⟩)
  obtain ⟨b,hb⟩ := ex
  let S := {i // ¬ Acc K.rel i}
  have pick (i : S) : ∃ j : S, next K x i j := by
    obtain ⟨j,p,r⟩ := step i.property
    have hp : ∃ j, good K x i j := ⟨j,p,(zero j).mpr r⟩
    have k := Nat.find_spec hp
    exact ⟨⟨_,(zero _).mp k.2⟩,k,fun _ u => Nat.find_min hp u⟩
  choose g hg using pick
  let f : ℕ → S := Nat.rec ⟨b 0,fun h => stops h b rfl hb⟩ (fun _ i => g i)
  have h (n) : next K x (f n).val (f (n+1)).val := hg (f n)
  exact ⟨fun n => (f n).val,viaForm hx (runF hr _) (runIff (f := fun n => (f n).val) h),
    fun n => (h n).1.1⟩


private theorem peel (s : ℕ → List ℕ) (h : ∀ n, kb (s (n+1)) (s n)) :
    ∃ N a, ∃ (t : ℕ → List ℕ), (∀ n, s (N+n) = a :: t n) ∧ ∀ n, kb (t (n+1)) (t n) := by
  have ex (n : ℕ) : ∃ a l, s (n+1) = a :: l := by
    obtain ⟨i,p,_⟩ := h n
    cases e : s (n+1) with
    | nil => simp [e] at p
    | cons a l => exact ⟨a,l,rfl⟩
  choose a l ha using ex
  have cmp (n) : a (n+1) < a n ∨ a (n+1) = a n ∧ kb (l (n+1)) (l n) := by
    have p := h (n+1)
    rw [ha (n+1),ha n,kb_cons] at p
    exact p
  have anti : Antitone a := antitone_nat_of_succ_le (fun n =>
    (cmp n).elim le_of_lt (fun p => p.1.le))
  have hit : ∃ v, ∃ n, a n = v := ⟨_,0,rfl⟩
  obtain ⟨N,hN⟩ := Nat.find_spec hit
  have st (n) : a (N+n) = a N := le_antisymm (anti (by omega))
    (hN.le.trans (Nat.find_min' hit ⟨_,rfl⟩))
  refine ⟨N+1,a N,fun n => l (N+n),fun n => ?_,fun n => ?_⟩
  · rw [show N+1+n = N+n+1 by omega,ha,st]
  · have p := cmp (N+n)
    rw [Nat.add_assoc,st (n+1),st n] at p
    exact (p.resolve_left (lt_irrefl _)).2

private theorem stable (i : ℕ) (s : ℕ → List ℕ) (h : ∀ n, kb (s (n+1)) (s n)) :
    ∃ a N, ∀ n, N ≤ n → i < (s n).length ∧ (s n).getD i 0 = a := by
  induction i generalizing s with
  | zero =>
    obtain ⟨N,a,t,e,_⟩ := peel s h
    refine ⟨a,N,fun n hn => ?_⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    simp [e,List.getD]
  | succ i ih =>
    obtain ⟨N,a,t,e,p⟩ := peel s h
    obtain ⟨b,M,k⟩ := ih t p
    refine ⟨b,N+M,fun n hn => ?_⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
    rw [e]
    simpa [List.getD] using k m (by omega)

private def eventualDigit (p : ℕ) (x : Reals 1) :=
  ∃ N, ∀ n, N ≤ n → traceAt (x 0 n) (fstT p) = sndT p

private theorem eventualF (z : Base) : Form z eventualDigit := by
  have u : Primrec (fun a : ℕ × ℕ × ℕ => a.2.1) := .comp .fst .snd
  have v : Primrec (fun a : ℕ × ℕ × ℕ × ℕ => a.2.2.2) :=
    .comp .snd (.comp .snd .snd)
  exact Form.ex (Form.all (impF (Form.pr (Primrec.nat_le.comp u Primrec.fst))
    (readF Primrec.fst (Form.pr (Primrec.eq.comp
      (tracePR.comp Primrec.fst (fstT_pr.comp v)) (sndT_pr.comp v))))))

theorem pathOfDescent {T : SequenceTrees.Tree ℕ} {f : Baire} (hf : f ∈ HYP z)
    (h : ∀ n, (kbCode (code '' T.val)).rel (f (n+1)) (f n)) :
    ∃ x ∈ body T, x ∈ HYP z := by
  let s (n) := decode (f n)
  have hs (n) : s n ∈ T.val := by
    obtain ⟨l,hl,e⟩ := (h n).2.1
    unfold s
    rwa [← e,inverse.1]
  choose x N hx using fun i => stable i s (fun n => (h n).2.2)
  refine ⟨x,?_,viaForm hf (eventualF z) ?_⟩
  · intro k
    let m := (Finset.range (k+1)).sup N
    have b (i) (hi : i ≤ k) := hx i m (Finset.le_sup (f := N)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    have len := (b k le_rfl).1
    apply T.property _ (hs m)
    apply List.prefix_iff_eq_take.mpr
    simp only [SequenceTrees.initial,List.length_ofFn]
    apply List.ext_getElem
    · simp [min_eq_left len.le]
    · intro i hi hi'
      have ik : i < k := by simpa using hi
      have e := (b i ik.le).2
      simp only [List.getD,List.getElem?_eq_getElem (ik.trans len),Option.getD_some] at e
      simpa using e.symm
  · intro i j
    unfold eventualDigit
    rw [(projections _ _).1,(projections _ _).2]
    constructor
    · rintro ⟨M,p⟩
      exact (hx i (max M (N i)) (le_max_right _ _)).2.symm.trans (p _ (le_max_left _ _))
    · rintro rfl
      exact ⟨N i,fun n hn => (hx i n hn).2⟩

theorem kleeneOrder : Expected.kleeneOrder := by
  intro z
  obtain ⟨T,ht,hb,hn⟩ := C05_06.kleeneTree z
  let K := kbCode (code '' T.val)
  have hl : linear K := comparison _
  have hr := recursiveKB ht
  have hi : K ∉ WO := fun p => (detection T).mp p hb
  have stop : ∀ f ∈ HYP z, ¬ ∀ n : ℕ, K.rel (f (n+1)) (f n) := by
    intro f hf h
    obtain ⟨x,hx,hg⟩ := pathOfDescent (T := T) hf h
    exact hn x hx hg
  refine ⟨K,hr,hl,hi,⟨partWO hl,(partBound hl hr).eq_of_not_lt ?_⟩,stop⟩
  intro lt
  have recType : orderType (wfPart K) (partWO hl) ∈ recursiveTypes z := by
    rw [(bound z).1]
    exact lt
  obtain ⟨D,hd,hs,e⟩ := recType
  obtain ⟨f,hf,p⟩ := hypDescent hl hr hi (accHyp hl hr hd hs e.symm)
  exact stop f hf p

end
end PC2D1.FND06.D03_06a


