import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C04_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C04_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RelativeEnumeration
import Batteries.Tactic.OpenPrivate
open FirstOrder FirstOrder.Language Encodable
namespace PC2D1.FND05.C04_08
open EffectiveSyntax Oracle C04_07 Presentation C04_01 Computable
open private scan from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C04_07
noncomputable section
universe u v w
variable {L : Language.{u,v}} {M : Type w} {m k : ℕ}
set_option maxHeartbeats 350000

def unpack {α : Type} [Primcodable α] [Inhabited α] (s : ℕ) : α :=
  (decode s).getD default

lemma unpack_comp {α : Type} [Primcodable α] [Inhabited α] :
    Computable (unpack (α := α)) := option_getD Computable.decode (const _)

@[simp] lemma unpack_encode {α : Type} [Primcodable α] [Inhabited α] (x : α) :
    unpack (code x) = x := by simp [unpack]

lemma code_inj {α : Type} [Primcodable α] : Function.Injective (code (α := α)) :=
  Encodable.encode_injective

def sizeBound (m : ℕ) (t : Fin k → ℕ) := max m (upper (List.ofFn t) + 1)
lemma size_comp (m : ℕ) : Computable (sizeBound (k := k) m) := by
  have hu : Primrec upper :=
    Primrec.list_foldr .id (.const 0) (Primrec.nat_max.comp
      (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
  have ht : Primrec (@List.ofFn ℕ k) :=
    Primrec.list_ofFn (f := fun i (t : Fin k → ℕ) => t i)
      (fun i => Primrec.fin_app.comp .id (.const i))
  exact (Primrec.nat_max.comp (.const m) (Primrec.succ.comp (hu.comp ht))).to_comp

lemma size_lt (m : ℕ) (t : Fin k → ℕ) (i : Fin k) : t i < sizeBound m t :=
  lt_of_lt_of_le (Nat.lt_succ_of_le (upper_bound (List.mem_ofFn.mpr ⟨i,rfl⟩))) (le_max_right _ _)

variable (S : Signature L) (A : L.Structure M) (R : (Fin k → M) → Prop)

abbrev Ticket (k : ℕ) := (Fin k → ℕ) × ℕ × ℕ × ℕ × Log

def EncWorks (enc : (Fin k → ℕ) → ℕ) (e : ℕ) (g : ℕ ≃ M) :=
  enumerates e (diagramOf S A g) {x | ∃ t, enc t = x ∧ R (g ∘ t)}

lemma denseEncoded (enc : (Fin k → ℕ) → ℕ) (ce : Computable enc) (hinj : Function.Injective enc) (e : ℕ) (p : Fin m ↪ M)
    (dense : ∀ n (q : Fin n ↪ M) (h : m ≤ n),
      (∀ i, q (Fin.castLE h i) = p i) →
      ∃ g, EncWorks S A R enc e g ∧ g ∈ cylinder q) :
    Defines S A R p := by
  obtain ⟨f,_,hf⟩ := RelativeEnumeration.conversions.1
  obtain ⟨test,ht,he⟩ := (effective S).2
  let z : ℕ → Ticket k := unpack
  let t (s : ℕ) := (z s).1
  let n (s : ℕ) := (z s).2.1
  let l (s : ℕ) := (z s).2.2.2.2
  let tr (s : ℕ) : Trace := (enc (t s),(z s).2.2)
  have hz : Computable z := unpack_comp
  have ht' : Computable t := fst.comp hz
  have hn : Computable n := fst.comp (snd.comp hz)
  have hl : Computable l := snd.comp (snd.comp (snd.comp (snd.comp hz)))
  have htr : Computable tr := (ce.comp ht').pair (snd.comp (snd.comp hz))
  let ok (s : ℕ) := decide (sizeBound m (t s) ≤ n s) && test (f e,n s,[tr s])
  have hok : Computable ok :=
    Primrec.and.to_comp.comp (Primrec.nat_le.decide.to_comp.comp ((size_comp m).comp ht') hn)
      (ht.comp ((const _).pair (hn.pair (Primrec.list_cons.to_comp.comp htr (const [])))))
  have spec (s) : ok s = true ↔ sizeBound m (t s) ≤ n s ∧ Candidate S (f e) (n s) [tr s] := by
    simp [ok,he]
  refine ⟨ok,n,n,fun _ => Fin.val,t,l,hok,hn,hn,const _,ht',hl,?_,?_⟩
  · intro s hs
    obtain ⟨hb,hc⟩ := (spec s).mp hs
    refine ⟨le_rfl,fun i => lt_of_lt_of_le i.isLt ((le_max_left ..).trans hb),
      fun i => lt_of_lt_of_le (size_lt m _ i) hb,?_⟩
    simpa [questions,tr,l] using hc.2.2
  intro x
  constructor
  · intro hx
    obtain ⟨g,hg,hp⟩ := dense m p le_rfl (fun _ => rfl)
    let u := g.symm ∘ x
    have hu : g ∘ u = x := by funext i; simp [u]
    have hd : enc u ∈ RelativeEnumeration.domain (f e) (diagramOf S A g) := by
      rw [hf e _ _ hg]
      exact ⟨u,rfl,hu.symm ▸ hx⟩
    obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨N,ts,hN,hi,hc,hr⟩ := C04_07.complete S A g (f e) (sizeBound m u)
      [(enc u,b)] (by simpa using hb)
    obtain ⟨⟨i,j,v,w⟩,ts,rfl⟩ := List.exists_cons_of_ne_nil
      (show ts ≠ [] by intro h; simp [h,io] at hi)
    simp [io] at hi
    rcases hi with ⟨⟨rfl,rfl⟩,rfl⟩
    let ticket : Ticket k := (u,N,j,v,w)
    have hz' : z (code ticket) = ticket := unpack_encode ticket
    have hn' : n (code ticket) = N := congrArg (fun o : Ticket k => o.2.1) hz'
    have ht'' : t (code ticket) = u := congrArg Prod.fst hz'
    have hl' : l (code ticket) = w := congrArg (fun o : Ticket k => o.2.2.2.2) hz'
    refine ⟨code ticket,?_,g,?_,funext hp,?_,?_⟩
    · apply (spec _).mpr
      unfold tr
      rw [hn',ht'',hz']
      exact ⟨hN,hc⟩
    · rw [hn']
      exact hr.1
    · rw [ht'']
      exact hu
    · rw [hl']
      simpa [questions] using hr.2
  · rintro ⟨s,hs,y,hy,hp,hx,hr⟩
    obtain ⟨hb,hc⟩ := (spec s).mp hs
    let q : Fin (n s) ↪ M := ⟨_,hy⟩
    obtain ⟨g,hg,hq⟩ := dense _ q ((le_max_left ..).trans hb) (fun i => congrFun hp i)
    have real : Realizes S A (n s) [tr s] y := ⟨hy,by simpa [questions,tr,l] using hr⟩
    have run := (C04_07.sound S A _ _ _ _ hc real).2 g hq
    have hd : enc (t s) ∈ RelativeEnumeration.domain (f e) (diagramOf S A g) :=
      Part.dom_iff_mem.mpr ⟨(tr s).2.1,run.2.1 (enc (t s),(tr s).2.1)
        (by simp [io,tr])⟩
    rw [hf e _ _ hg] at hd
    obtain ⟨u,hu,hR⟩ := hd
    obtain rfl := hinj hu
    have H : g ∘ t s = x := by
      rw [← hx]
      exact funext fun i => hq ⟨_,lt_of_lt_of_le (size_lt m _ i) hb⟩
    rwa [H] at hR

lemma fromDense (e : ℕ) (p : Fin m ↪ M)
    (dense : ∀ n (q : Fin n ↪ M) (h : m ≤ n),
      (∀ i, q (Fin.castLE h i) = p i) →
      ∃ g, Works S A R e g ∧ g ∈ cylinder q) :
    Defines S A R p :=
  denseEncoded S A R code Computable.encode code_inj e p dense

lemma oracleScan {I : Type w} {X : I → Set ℕ}
    {α β : Type} [Primcodable α] [Primcodable β] [Inhabited β]
    {l : α → List β} {f : I → α × β → Bool} (hl : Computable l) (hf : U X f) :
    ∃ test : I → α → Bool, U X test ∧ ∀ i a, test i a = true ↔ ∀ b ∈ l a, f i (a,b) = true := by
  let step (i : I) (p : α × ℕ × Bool) := p.2.2 && f i (p.1,(l p.1).getD p.2.1 default)
  have hs : U X step :=
    ((U.ofComp (snd.comp snd)).pair (hf.pre (fst.pair
      ((Primrec.list_getD default).to_comp.comp (hl.comp fst) (fst.comp snd))))).map Primrec.and.to_comp
  let acc (i : I) (a : α) := Nat.rec (motive := fun _ => Bool) true (fun n b => step i (a,n,b))
  refine ⟨_,(U.iter (U.ofComp (const true)) hs acc (fun _ _ => rfl) (fun _ _ _ => rfl)).pre
    (Computable.id.pair (list_length.comp hl)),fun i a => ?_⟩
  have aux (n : ℕ) : acc i a n = true ↔ ∀ j < n, f i (a,(l a).getD j default) = true := by
    induction n with
    | zero => simp [acc]
    | succ n ih =>
      change (acc i a n && f i (a,(l a).getD n default)) = true ↔ _
      rw [Bool.and_eq_true,ih,Nat.forall_lt_succ_right]
  change acc i a (l a).length = true ↔ _
  rw [aux]
  constructor
  · intro h b hb
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hb
    simpa [List.getD,j.isLt] using h j j.isLt
  · intro h j hj
    simpa [List.getD,hj] using h _ (List.getElem_mem hj)

def val (w : List ℕ) (i : ℕ) := w.getD i 0

lemma distinctTest :
    ∃ test : ℕ × List ℕ → Bool, Computable test ∧ ∀ d w, test (d,w) = true ↔
      Function.Injective (fun i : Fin d => val w i.val) := by
  have hc : Computable (fun a : ((ℕ × List ℕ) × ℕ) × ℕ =>
      !(val a.1.1.2 a.1.2 == val a.1.1.2 a.2) || (a.1.2 == a.2)) := by
    have hw : Computable (fun a : ((ℕ × List ℕ) × ℕ) × ℕ => a.1.1.2) :=
      snd.comp (fst.comp fst)
    have get := (Primrec.list_getD 0).to_comp
    exact Primrec.or.to_comp.comp ((Primrec.dom_bool Bool.not).to_comp.comp
      (Primrec.beq.to_comp.comp (get.comp hw (snd.comp fst)) (get.comp hw snd)))
      (Primrec.beq.to_comp.comp (snd.comp fst) snd)
  obtain ⟨t,ht,et⟩ := scan (Primrec.list_range.to_comp.comp (fst.comp fst)) hc
  obtain ⟨b,hb,eb⟩ := scan (Primrec.list_range.to_comp.comp fst) ht
  refine ⟨b,hb,fun d w => ?_⟩
  simp only [eb,et,List.mem_range,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,
    beq_eq_false_iff_ne,ne_eq]
  constructor
  · intro h i j he
    exact Fin.ext ((h i i.isLt j j.isLt).resolve_left (not_not.mpr he))
  · intro h i hi j hj
    exact or_iff_not_imp_left.mpr fun he => congrArg Fin.val
      (h (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) (not_not.mp he))

def instantiate (w : List ℕ) := edit (free ∘ val w) bound

lemma instantiate_comp : Computable₂ instantiate :=
  edit_comp (f := fun w => free ∘ val w) (g := fun _ => bound)
    (free_comp.comp ((Primrec.list_getD 0).to_comp.comp fst snd)).to₂ (bound_comp.comp snd).to₂

lemma atomAnswer (g : ℕ ≃ M) (w : List ℕ) (c : ℕ) (b : L.Formula ℕ) (hb : Atom S c b) :
    bit (diagramOf S A g) (instantiate w c) = true ↔
      (letI := A; b.Realize (g ∘ val w)) := by
  let := A
  have hat : Atom S (instantiate w c) (Formula.relabel (val w) b) := by
    refine ⟨?_,hb.2.relabel _⟩
    rw [← hb.1]
    unfold form Formula.relabel instantiate
    symm
    apply edit_fc
    rintro n (i|i) <;> simp [vc,BoundedFormula.relabelAux]
  rw [diagram_iff,← Formula.realize_relabel]
  constructor
  · rintro ⟨a,ha,h⟩
    rwa [same_atom hat ha]
  · exact fun h => ⟨_,hat,h⟩

abbrev Check := List ℕ × Log

lemma literalTest :
    ∃ test : (ℕ ≃ M) → Check → Bool, U (diagramOf S A) test ∧
      ∀ g w l, test g (w,l) = true ↔
        (letI := A; ∀ q ∈ l, ∀ b, Atom S q.1 b → (b.Realize (g ∘ val w) ↔ q.2 = true)) := by
  let := A
  obtain ⟨valid,hv,ev⟩ := (effective S).1
  let T := Check × (ℕ × Bool)
  have hq : Computable (fun a : T => instantiate a.1.1 a.2.1) :=
    instantiate_comp.comp (fst.comp fst) (fst.comp snd)
  have h : U (diagramOf S A) (fun g (a : T) =>
      !valid a.2.1 || (bit (diagramOf S A g) (instantiate a.1.1 a.2.1) == a.2.2)) :=
    ((U.ofComp ((Primrec.dom_bool Bool.not).to_comp.comp (hv.comp (fst.comp snd)))).pair
      (((U.ask.pre hq).pair (U.ofComp (snd.comp snd))).map Primrec.beq.to_comp)).map
      Primrec.or.to_comp
  obtain ⟨test,ht,et⟩ := oracleScan snd h
  refine ⟨test,ht,fun g w l => ?_⟩
  rw [et]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro _
  simp only [Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,Bool.eq_false_iff,ne_eq,ev]
  constructor
  · intro H b hb
    rw [← atomAnswer S A g w _ b hb,H.resolve_left (not_not.mpr ⟨b,hb⟩)]
  · intro H
    by_cases h : ∃ b, Atom S q.1 b
    · obtain ⟨b,hb⟩ := h
      exact Or.inr (Bool.eq_iff_iff.mpr ((atomAnswer S A g w _ b hb).trans (H b hb)))
    · exact Or.inl h

lemma select_comp : Computable (fun z : List ℕ × (Fin k → ℕ) => val z.1 ∘ z.2) :=
  (Primrec.fin_curry.mpr ((Primrec.list_getD 0).comp (Primrec.fst.comp .fst)
    (Primrec.fin_app.comp (Primrec.snd.comp .fst) .snd)).to₂).to_comp

lemma extendList (p : Fin m → M) (h : Defines S A R p) : ExistentialList S A R p := by
  let := A
  obtain ⟨pr,n,d,a,r,l,hpr,hn,hd,ha,hr,hl,wf,h⟩ := h
  refine ⟨pr,n,d,a,r,l,fun _ => ⊤,hpr,hn,hd,ha,hr,hl,const _,?_,?_⟩
  · exact fun s hs => ⟨BoundedFormula.IsQF.top,by simp, wf s hs⟩
  · intro x
    simpa using h x

def boolStep (X : Set ℕ) (p : Input Bool) : Bool :=
  bif p.1 == 7 then (!p.2.2.2.1 || p.2.2.2.2)
  else bif p.1 == 4 then false else bit X (node p.1 p.2.1 p.2.2.1)

set_option maxHeartbeats 400000 in
lemma boolEval : U (diagramOf S A) (fun g => fold false (boolStep (diagramOf S A g))) := by
  refine U.foldCode false (s := fun g => boolStep (diagramOf S A g)) ?_
  have cp : Computable (fun p : Input Bool => (p.1,p.2.1,p.2.2.1)) :=
    fst.pair ((fst.comp snd).pair (fst.comp (snd.comp snd)))
  have c : Computable (fun p : Input Bool => node p.1 p.2.1 p.2.2.1) :=
    by
      have hh := node_pr.to_comp.comp cp
      exact hh
  have h : Computable (fun p : Input Bool => !p.2.2.2.1 || p.2.2.2.2) :=
    Primrec.or.to_comp.comp ((Primrec.dom_bool Bool.not).to_comp.comp
      (fst.comp (snd.comp (snd.comp snd)))) (snd.comp (snd.comp (snd.comp snd)))
  exact ((U.ofComp Computable.id).pair (U.ask.pre c)).map
    (cond (Primrec.beq.to_comp.comp (fst.comp fst) (const 7)) (h.comp fst)
      (cond (Primrec.beq.to_comp.comp (fst.comp fst) (const 4)) (const false) snd))

lemma boolCorrect (g : ℕ ≃ M) (p : L.Formula ℕ) (hp : p.IsQF) :
    fold false (boolStep (diagramOf S A g)) (form S p) = true ↔
      (letI := A; p.Realize g) := by
  let := A
  change _ ↔ p.Realize g
  induction hp with
  | falsum => simp [form,fc,boolStep,Formula.Realize]; exact _root_.id
  | @of_isAtomic p ha =>
    have he : fold false (boolStep (diagramOf S A g)) (form S p) =
        bit (diagramOf S A g) (form S p) := by
      cases ha <;> simp [form,Term.bdEqual,Relations.boundedFormula,fc,boolStep]
    rw [he,diagram_iff]
    have hat : Atom S (form S p) p := ⟨rfl,ha⟩
    exact ⟨fun ⟨_,hb,h⟩ => same_atom hb hat ▸ h,fun h => ⟨_,hat,h⟩⟩
  | imp _ _ ih jh =>
    rw [Formula.realize_imp,← ih,← jh]
    have logic (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
      cases a <;> cases b <;> decide
    simp only [form,fc,fold_node]
    exact logic _ _

lemma evalAt (g : ℕ ≃ M) (w : List ℕ) (p : L.Formula ℕ) (hp : p.IsQF) :
    fold false (boolStep (diagramOf S A g)) (instantiate w (form S p)) = true ↔
      (letI := A; p.Realize (g ∘ val w)) := by
  let := A
  have he : instantiate w (form S p) = form S (Formula.relabel (val w) p) := by
    unfold form Formula.relabel instantiate
    apply edit_fc
    rintro n (i|i) <;> simp [vc,BoundedFormula.relabelAux]
  have hq : (Formula.relabel (val w) p).IsQF := hp.relabel _
  rw [he, boolCorrect S A g _ hq, Formula.realize_relabel]

lemma enumerateEncoded (enc : (Fin k → ℕ) → ℕ) (ce : Computable enc)
    (p : Fin m → M) (hp : ExistentialList S A R p) (b : Fin m → ℕ) :
    ∃ e, ∀ g : ℕ ≃ M, g ∘ b = p → EncWorks S A R enc e g := by
  let := A
  obtain ⟨pr,n,d,a,r,l,φ,hpr,_,hd,ha,hr,hl,hφ,wf,defn⟩ := hp
  obtain ⟨inj,hi,ei⟩ := distinctTest
  obtain ⟨lit,ht,et⟩ := literalTest S A
  let s (u : ℕ) := (unpack (α := ℕ × List ℕ) u).1
  let w (u : ℕ) := (unpack (α := ℕ × List ℕ) u).2
  have hs : Computable s := fst.comp unpack_comp
  have hw : Computable w := snd.comp unpack_comp
  let ok (u : ℕ) := pr (s u) && inj (d (s u),w u) && ((val (w u) ∘ a (s u)) == b)
  have hok : Computable ok := Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp (hpr.comp hs) (hi.comp ((hd.comp hs).pair hw)))
    (Primrec.beq.to_comp.comp (select_comp.comp (hw.pair (ha.comp hs))) (const b))
  let out (u : ℕ) := enc (val (w u) ∘ r (s u)) + 1
  have ho : Computable out := succ.comp (ce.comp
    (select_comp.comp (hw.pair (hr.comp hs))))
  let check (g : ℕ ≃ M) (u : ℕ) :=
    fold false (boolStep (diagramOf S A g)) (instantiate (w u) (form S (φ (s u))))
  have hcheck : U (diagramOf S A) check :=
    (boolEval S A).pre (instantiate_comp.comp hw (hφ.comp hs))
  let f (g : ℕ ≃ M) (u : ℕ) :=
    bif ok u && lit g (w u,l (s u)) && check g u then out u else 0
  have H : U (diagramOf S A) f :=
    ((((((U.ofComp hok).pair (ht.pre (hw.pair (hl.comp hs)))).map Primrec.and.to_comp).pair
      hcheck).map Primrec.and.to_comp).pair (U.ofComp ho)).map (cond fst snd (const 0))
  obtain ⟨e,he⟩ := H
  refine ⟨e,fun g hg => ⟨f g,fun u => ?_,fun x => ?_⟩⟩
  · simpa using he g u
  have emit (u) : f g u = x + 1 ↔ pr (s u) = true ∧
      Function.Injective (fun i : Fin (d (s u)) => val (w u) i.val) ∧
      val (w u) ∘ a (s u) = b ∧
      (∀ q ∈ l (s u), ∀ c, Atom S q.1 c → (c.Realize (g ∘ val (w u)) ↔ q.2 = true)) ∧
      check g u = true ∧ enc (val (w u) ∘ r (s u)) = x := by
    simp [f,ok,out,Bool.cond_eq_ite,ite_eq_iff,ei,et,and_assoc]
  simp only [emit]
  constructor
  · rintro ⟨t,rfl,hR⟩
    obtain ⟨j,hj,y,⟨hy,hp',hx,hq⟩,hqf⟩ := (defn _).mp hR
    obtain ⟨hQ,hV,hd',ha',hr',hl'⟩ := wf j hj
    let v := List.ofFn (fun i : Fin (n j) => g.symm (y i.val))
    have hv (i : ℕ) (h : i < n j) : g (val v i) = y i := by
      simp [val,v,List.getD,h]
    refine ⟨code (j,v),?_⟩
    have sj : s (code (j,v)) = j := congrArg Prod.fst (unpack_encode (j,v))
    have wv : w (code (j,v)) = v := congrArg Prod.snd (unpack_encode (j,v))
    unfold check
    rw [sj,wv,evalAt S A g v _ hQ]
    refine ⟨hj,?_,?_,?_,?_,congrArg enc ?_⟩
    · intro i i' h
      apply hy
      exact (hv _ (lt_of_lt_of_le i.isLt hd')).symm.trans
        ((congrArg g h).trans (hv _ (lt_of_lt_of_le i'.isLt hd')))
    · funext i
      apply g.injective
      exact (hv _ (ha' i)).trans (congrFun (hp'.trans hg.symm) i)
    · intro q hq' c hc
      exact (local_truth c _ y (fun i h => hv i ((hl' q hq').2 c hc i h))).trans (hq q hq' c hc)
    · exact (local_truth _ _ y (fun i h => hv i (hV i h))).mpr hqf
    · funext i
      exact g.injective ((hv _ (hr' i)).trans (congrFun hx i))
  · rintro ⟨u,hj,hy,hb,hq,hcheck',hx⟩
    refine ⟨_,hx,(defn _).mpr ⟨_,hj,g ∘ val (w u),⟨g.injective.comp hy,?_,rfl,hq⟩,
      (evalAt S A g _ _ (wf _ hj).1).mp hcheck'⟩⟩
    exact (congrArg (fun z => g ∘ z) hb).trans hg

lemma enumerateList (p : Fin m → M) (hp : Defines S A R p) (b : Fin m → ℕ) :
    ∃ e, ∀ g : ℕ ≃ M, g ∘ b = p → Works S A R e g :=
  enumerateEncoded S A R code Computable.encode p (extendList S A R p hp) b

theorem intrinsic : Expected.intrinsic := by
  intro L S M A h k R
  constructor
  · constructor
    · intro H
      obtain ⟨e,m,p,hd⟩ := DenseClass.denseClass h (fun e => {g | Works S A R e g}) H
      exact ⟨m,p,fromDense S A R e p hd⟩
    · rintro ⟨m,p,hp⟩ g
      obtain ⟨e,he⟩ := enumerateList S A R p hp (g.symm ∘ p)
      exact ⟨e,he g (by funext i; simp)⟩
  · constructor
    · rintro ⟨e,he⟩
      apply fromDense S A R e (⟨Fin.elim0,fun i => Fin.elim0 i⟩ : Fin 0 ↪ M)
      intro n q _ _
      obtain ⟨g,hg⟩ := DenseClass.extendPrefix h q
      exact ⟨g,he g,hg⟩
    · intro hp
      obtain ⟨e,he⟩ := enumerateList S A R _ hp Fin.elim0
      exact ⟨e,fun g => he g (funext fun i => Fin.elim0 i)⟩

def triCode (t : Fin k → ℕ) := FND04.PairData.tupleT (List.ofFn t)

lemma triComp : Computable (triCode (k := k)) := by
  have ht : Primrec (@List.ofFn ℕ k) :=
    Primrec.list_ofFn (f := fun i (t : Fin k → ℕ) => t i)
      (fun i => Primrec.fin_app.comp .id (.const i))
  exact (FND04.Pair.primitive.2.2.2.2.2.1.comp ht).to_comp

lemma triInj : Function.Injective (triCode (k := k)) :=
  Function.LeftInverse.injective (g := PartialTree.unpackTuple k) PartialTree.unpack_ofFn

lemma source_iff (e : ℕ) (g : ℕ ≃ M) :
    SourceWorks S A R e g ↔ EncWorks S A R triCode e g := by
  unfold SourceWorks EncWorks Enumeration.relationCode triCode
  simp only [and_comm]

theorem intrinsicGeneral : Expected.intrinsicGeneral := by
  intro L S M A h k R
  simp only [source_iff]
  constructor
  · constructor
    · intro H
      obtain ⟨e,m,p,hd⟩ := DenseClass.denseClass h
        (fun e => {g | EncWorks S A R triCode e g}) H
      exact ⟨m,p,extendList S A R p (denseEncoded S A R triCode triComp triInj e p hd)⟩
    · rintro ⟨m,p,hp⟩ g
      obtain ⟨e,he⟩ := enumerateEncoded S A R triCode triComp p hp (g.symm ∘ p)
      exact ⟨e,he g (by funext i; simp)⟩
  · constructor
    · rintro ⟨e,he⟩
      apply extendList
      apply denseEncoded S A R triCode triComp triInj e
        (⟨Fin.elim0,fun i => Fin.elim0 i⟩ : Fin 0 ↪ M)
      intro n q _ _
      obtain ⟨g,hg⟩ := DenseClass.extendPrefix h q
      exact ⟨g,he g,hg⟩
    · intro hp
      obtain ⟨e,he⟩ := enumerateEncoded S A R triCode triComp _ hp Fin.elim0
      exact ⟨e,fun g => he g (funext fun i => Fin.elim0 i)⟩
end
end PC2D1.FND05.C04_08
