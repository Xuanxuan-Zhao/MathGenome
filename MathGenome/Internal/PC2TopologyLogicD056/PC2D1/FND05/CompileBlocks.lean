import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.CompileBlocks
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RegisterMacros
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PartialTrees
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.Blocks
open Register Register.Macros PartialTree
open private smaller packed from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PR
abbrev build : Spec.CompileType := @compile

theorem allocation : Spec.allocation := by
  refine ⟨Primrec.nat_mul.comp .id (Primrec.nat_add.comp .id (.const 3)), ?_, ?_⟩
  · have h : Primrec (fun z : List ℕ × ℕ × ℕ => z.1.foldr max z.2.1) :=
      Primrec.list_foldr (h := fun _ p => max p.1 p.2) .fst (Primrec.fst.comp .snd)
        (Primrec.nat_max.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
    exact Primrec.nat_add.comp (Primrec.succ.comp h) (Primrec.snd.comp .snd)
  intro n e x o ho
  have le (l : List ℕ) : o ≤ l.foldr max o ∧ ∀ r ∈ l, r ≤ l.foldr max o := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldr_cons, List.mem_cons]
      refine ⟨ih.1.trans (le_max_right ..), ?_⟩
      rintro r (rfl|hr)
      · exact le_max_left .. 
      · exact (ih.2 r hr).trans (le_max_right ..)
  obtain ⟨ha,hb⟩ := le (List.ofFn x)
  refine ⟨ho, fun j _ => ⟨by unfold fresh; omega, fun i => ?_⟩, ?_⟩
  · have := hb _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    unfold fresh
    omega
  · unfold fresh
    intros
    omega

variable {p q : Program} {s t u : Registers} {i j k n m : ℕ}

theorem stuck {a b : ℕ} (h : Trace p p.length s a t b) : b = 0 ∧ t = s := by
  cases h with
  | done => exact ⟨rfl,rfl⟩
  | next e => simp [step,start] at e

theorem uniqueExit (a : Executes p s t) (b : Executes p s u) : t = u := by
  obtain ⟨n,h⟩ := a
  obtain ⟨m,g⟩ := b
  suffices aux : ∀ {i s t n}, Trace p i s p.length t n →
      ∀ {u m}, Trace p i s p.length u m → t = u from aux h g
  intro i s t n ht
  generalize eq : p.length = z at ht
  induction ht with
  | done =>
    rw [← eq]
    exact fun hu => (stuck hu).2.symm
  | next e tail ih =>
    intro u m hu
    cases hu with
    | done => simp [step,start,← eq] at e
    | next f hu =>
      have eqs := e.symm.trans f
      simp [start] at eqs
      obtain ⟨rfl,rfl⟩ := eqs
      exact ih eq hu

def Forever (p : Program) (i : ℕ) (s : Registers) :=
  ∀ n, ∃ j t, Trace p i s j t n

theorem noExit (h : Infinite p s) (a : Executes p s t) : False := by
  obtain ⟨n,g⟩ := a
  obtain ⟨j,u,b⟩ := h (n+1)
  have e := sound b
  rw [run,sound g] at e
  simp [step,start] at e

theorem extendTrace {a : ℕ} (h : Trace p i s j t a)
    (g : ∀ b ≤ n, ∃ k u, Trace p j t k u b) : ∃ k u, Trace p i s k u n := by
  induction h generalizing n with
  | done => exact g n le_rfl
  | next e _ ih =>
    cases n with
    | zero => exact ⟨_,_,.done _ _⟩
    | succ n =>
      obtain ⟨_,_,b⟩ := ih (n := n) (fun l hl => g l (by omega))
      exact ⟨_,_,.next e b⟩

theorem leftInf (q : Program) (h : Infinite p s) : Infinite (seq p q) s := by
  intro n
  obtain ⟨j,t,g⟩ := h n
  exact ⟨j,t,by
    simpa using (g.embed (q := seq p q) 0 (by
      intro a x f
      have ha : a < p.length := by
        by_contra! hn
        simp [List.getElem?_eq_none hn] at f
      cases x <;> simp [seq,List.getElem?_append_left ha,f,shift]))⟩

theorem rightInf (a : Executes p s t) (h : Infinite q t) : Infinite (seq p q) s := by
  obtain ⟨_,g⟩ := a
  have e := embedding g [] (relocate p.length q)
  have z : shift 0 = id := by funext x; cases x <;> simp [shift]
  simp [relocate,z] at e
  apply fun n => extendTrace e ?_
  intro b _
  obtain ⟨_,_,l⟩ := h b
  have d := embedding l p []
  simp only [List.append_nil,add_zero] at d
  exact ⟨_,_,d⟩

def Real {α : Type} (p : Program) (s : Registers) (a : Part α) (f : α → Registers) :=
  (∃ v ∈ a, Executes p s (f v)) ∨ (¬a.Dom ∧ Infinite p s)

variable {α β : Type} {a : Part α} {f : α → Registers} {b : α → Part β} {g : β → Registers}

theorem Real.bind (h : Real p s a f) (l : ∀ v ∈ a, Real q (f v) (b v) g) :
    Real (seq p q) s (a.bind b) g := by
  rcases h with ⟨v,hv,e⟩|⟨hn,hi⟩
  · rcases l v hv with ⟨w,hw,d⟩|⟨hn,hi⟩
    · exact .inl ⟨_,Part.mem_bind_iff.mpr ⟨_,hv,hw⟩,composition e d⟩
    · refine .inr ⟨?_,rightInf e hi⟩
      intro hd
      obtain ⟨z,hz,hb⟩ := Part.mem_bind_iff.mp (Part.get_mem hd)
      exact hn ((Part.mem_unique hv hz).symm ▸ (show (b z).Dom from hb.1))
  · exact .inr ⟨fun h => hn h.1,leftInf _ hi⟩

theorem Real.after {u' : α → Registers} (h : Real p s a f) (l : ∀ v ∈ a, Executes q (f v) (u' v)) :
    Real (seq p q) s a u' := by
  rcases h with ⟨v,hv,e⟩|⟨hn,hi⟩
  · exact .inl ⟨_,hv,composition e (l _ hv)⟩
  · exact .inr ⟨hn,leftInf _ hi⟩

theorem before (e : Executes p s t) (h : Real q t a f) : Real (seq p q) s a f := by
  rcases h with ⟨v,hv,d⟩|⟨hn,hi⟩
  · exact .inl ⟨_,hv,composition e d⟩
  · exact .inr ⟨hn,rightInf e hi⟩

theorem argsReal {o : ℕ} (I : Registers → Prop) (hs : I s)
    (a : Fin m → ℕ) (d : Fin m → Part ℕ) (ps : Fin m → Program)
    (F : (Fin m → ℕ) → Part ℕ)
    (ha : Function.Injective a) (ho : ∀ i, a i ≠ o) (hz : ∀ i, s (a i) = 0)
    (stable : ∀ t, I t → ∀ i v, I (t.update (a i) v))
    (hg : ∀ t, I t → ∀ i, Real (ps i) t (d i) (t.update (a i)))
    (hf : ∀ t, I t → Real p t (F (fun i => t (a i))) (t.update o)) :
    Real (args ps a p) s ((gather d).bind F) (s.update o) := by
  induction m generalizing s I with
  | zero =>
    have he : gather d = Part.some (fun i => s (a i)) :=
      Part.eq_some_iff.mpr ((mem_gather ..).mpr fun i => Fin.elim0 i)
    rw [args, he, Part.bind_some]
    exact hf _ hs
  | succ m ih =>
    have he : (gather d).bind F = (d 0).bind (fun v =>
        (gather (Fin.tail d)).bind (fun y => F (Fin.cons v y))) := by
      apply Part.ext
      intro r
      simp only [Part.mem_bind_iff,mem_gather]
      constructor
      · rintro ⟨y,hy,h⟩
        exact ⟨_,hy 0,Fin.tail y,fun i => hy i.succ,by rwa [Fin.cons_self_tail]⟩
      · rintro ⟨v,hv,y,hy,h⟩
        refine ⟨_,?_,h⟩
        intro i
        cases i using Fin.cases with
        | zero => simpa using hv
        | succ i => simpa using (show y i ∈ d i.succ from hy i)
    rw [args,he]
    apply (hg s hs 0).bind
    intro v _
    have ne (i : Fin m) : a i.succ ≠ a 0 := ha.ne (Fin.succ_ne_zero i)
    let J := fun t : Registers => I t ∧ t (a 0) = v
    have rest := ih J (s := s.update (a 0) v) ⟨stable s hs 0 v,by simp⟩
      (Fin.tail a) (Fin.tail d) (Fin.tail ps) (fun y => F (Fin.cons v y))
      (fun i j h => Fin.succ_injective _ (ha h)) (fun i => ho i.succ)
      (fun i => by simp [Fin.tail,Finsupp.update_apply,ne,hz])
      (fun t ht i u => ⟨stable t ht.1 i.succ u,by
        simp [Fin.tail,Finsupp.update_apply,(ne i).symm,ht.2]⟩)
      (fun t ht i => hg t ht.1 i.succ)
      (fun t ht => by
        have eq : Fin.cons v (fun i => t (Fin.tail a i)) = (fun i => t (a i)) := by
          funext i
          cases i using Fin.cases <;> simp [Fin.tail, ht.2]
        rw [eq]
        exact hf t ht.1)
    apply rest.after
    intro r _
    have eq : ((s.update (a 0) v).update o r).update (a 0) 0 = s.update o r := by
      rw [Finsupp.update_comm _ (ho 0).symm, Finsupp.update_idem]
      have z := Finsupp.update_self s (a 0)
      rw [hz] at z
      rw [z]
    exact eq ▸ clearing _ _

variable {r c : ℕ}

theorem cyclePre (r c : ℕ) (q : Program) {a : ℕ} (e : Trace p 0 s j t a) :
    Trace (cycleCode p r q c) 0 s j t a := by
  have h := embedding e [] ([Instr.dec r (p.length+1) (p.length+1+q.length+1)] ++
    relocate (p.length+1) q ++ [.inc c 0])
  have z : shift 0 = id := by funext x; cases x <;> simp [shift]
  simpa [cycleCode,relocate,z,List.append_assoc] using h

theorem cycleDec (p q : Program) (r c : ℕ) :
    (cycleCode p r q c)[p.length]? =
      some (.dec r (p.length+1) (cycleCode p r q c).length) := by
  simp [cycleCode, List.append_assoc,relocate]; omega

theorem cycleDone (q : Program) (c : ℕ) (e : Executes p s t) (z : t r = 0) :
    Executes (cycleCode p r q c) s t := by
  obtain ⟨_,h⟩ := e
  exact ⟨_,(cyclePre r c q h).join (.next (by simp [step,start,cycleDec,z]) (.done _ _))⟩

theorem cycleStep (c : ℕ) (e : Executes p s t) (z : t r ≠ 0)
    (d : Executes q (t.update r (t r - 1)) u) :
    ∃ n, Trace (cycleCode p r q c) 0 s 0 (u.update c (u c + 1)) (n+1) := by
  obtain ⟨a,h⟩ := e
  obtain ⟨b,g⟩ := d
  have hp := embedding g (p ++ [.dec r (p.length+1) (p.length+1+q.length+1)]) [.inc c 0]
  simp only [List.length_append,List.length_singleton,add_zero] at hp
  have inc : (cycleCode p r q c)[p.length+1+q.length]? = some (.inc c 0) := by
    unfold cycleCode
    rw [List.getElem?_append_right (by simp [relocate]; omega)]
    simp [relocate,show p.length+1+q.length = p.length+(q.length+1) by omega]
  have endStep : Trace (cycleCode p r q c) (p.length+1+q.length) u 0
      (u.update c (u c + 1)) 1 :=
    .next (by simp [step,start,inc]) (.done _ _)
  have e' : Trace (cycleCode p r q c) p.length t 0 (u.update c (u c + 1)) (1+b+1) :=
    .next (by simp [step,start,cycleDec,z]) (hp.join endStep)
  exact ⟨1+b+a,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
    (cyclePre r c q h).join e'⟩

theorem cycleBlocked (c : ℕ) (e : Executes p s t) (z : t r ≠ 0)
    (d : Infinite q (t.update r (t r - 1))) : Infinite (cycleCode p r q c) s := by
  obtain ⟨a,h⟩ := e
  intro n
  apply extendTrace (cyclePre r c q h)
  rintro (_|b) _
  · exact ⟨_,_,.done _ _⟩
  obtain ⟨_,_,g⟩ := d b
  have hp := embedding g (p ++ [.dec r (p.length+1) (p.length+1+q.length+1)]) [.inc c 0]
  simp only [List.length_append,List.length_singleton,add_zero] at hp
  exact ⟨_,_,.next (by simp [step,start,cycleDec,z]) hp⟩

theorem skip (s : Registers) : Executes [] s s := ⟨0,.done _ _⟩

theorem reset {a v : ℕ} (h : s a = v) : s.update a v = s := h ▸ Finsupp.update_self s a

theorem Real.run (h : Real p s a f) {v} (hv : v ∈ a) : Executes p s (f v) := by
  rcases h with ⟨w,hw,e⟩|⟨hn,_⟩
  · rwa [Part.mem_unique hv hw]
  · exact (hn hv.1).elim

theorem extendPositive {a : ℕ} (h : Trace p i s j t (a+1))
    (g : ∀ b ≤ n, ∃ k u, Trace p j t k u b) : ∃ k u, Trace p i s k u (n+1) := by
  cases h with
  | next e tail =>
    obtain ⟨_,_,d⟩ := extendTrace tail g
    exact ⟨_,_,.next e d⟩

noncomputable def searchState (s : Registers) (c r j v : ℕ) := (s.update c j).update r v

theorem searchReal (s : Registers) (c r : ℕ) (ne : r ≠ c) (hz : s r = 0)
    (test : ℕ → Part ℕ) (ans : Part ℕ)
    (spec : ∀ j, j ∈ ans ↔ 0 ∈ test j ∧ ∀ i < j, ∃ v ∈ test i, v ≠ 0)
    (ht : ∀ j v, Real p (searchState s c r j v) (test j) (searchState s c r j)) :
    Real (seq (clear c) (cycleCode p r [] c)) s ans (s.update c) := by
  apply before (clearing s c)
  let S := searchState s c r
  let P := cycleCode p r [] c
  have init (j : ℕ) : S j 0 = s.update c j :=
    reset (by simp [Finsupp.update_apply,ne,hz])
  have advance (j v w : ℕ) (e : Executes p (S j v) (S j w)) (hw : w ≠ 0) :
      ∃ b, Trace P 0 (S j v) 0 (S (j+1) (w-1)) (b+1) := by
    have z : S j w r ≠ 0 := by simp [S,searchState,hw]
    obtain ⟨b,g⟩ := cycleStep c e z (skip _)
    refine ⟨b,?_⟩
    simpa [S,searchState,Finsupp.update_apply,ne.symm,Finsupp.update_comm _ ne,P] using g
  rw [← init 0]
  by_cases dom : ans.Dom
  · let k := ans.get dom
    obtain ⟨hk,prior⟩ := (spec k).mp (Part.get_mem dom)
    left
    refine ⟨k,Part.get_mem dom,?_⟩
    have reach (j : ℕ) (hj : j ≤ k) : ∃ v, Reaches P 0 (S 0 0) 0 (S j v) := by
      induction j with
      | zero => exact ⟨0,0,.done _ _⟩
      | succ j ih =>
        obtain ⟨v,_,g⟩ := ih (by omega)
        obtain ⟨w,hw,hn⟩ := prior j hj
        obtain ⟨_,d⟩ := advance j v w ((ht j v).run hw) hn
        exact ⟨_,_,g.join d⟩
    obtain ⟨v,_,g⟩ := reach k le_rfl
    have e : Executes p (S k v) (S k 0) := (ht k v).run hk
    obtain ⟨_,d⟩ := cycleDone [] c e (show S k 0 r = 0 by simp [S,searchState])
    rw [← init k]
    exact ⟨_,g.join d⟩
  right
  refine ⟨dom,?_⟩
  suffices aux : ∀ n j v, (∀ i < j, ∃ w ∈ test i, w ≠ 0) →
      ∃ a t, Trace P 0 (S j v) a t n from fun n => aux n 0 0 (by simp)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j v prior
    rcases ht j v with ⟨w,hw,e⟩|⟨_,d⟩
    · have hn : w ≠ 0 := by
        rintro rfl
        exact dom ((spec j).mpr ⟨hw,prior⟩).1
      obtain ⟨b,g⟩ := advance j v w e hn
      cases n with
      | zero => exact ⟨_,_,.done _ _⟩
      | succ n =>
        apply extendPositive g
        intro m hm
        apply ih m (by omega)
        intro i hi
        by_cases he : i = j
        · subst i; exact ⟨_,hw,hn⟩
        · exact prior i (by omega)
    · obtain ⟨_,_,g⟩ := d n
      exact ⟨_,_,cyclePre r c [] g⟩

theorem prependReal (h : Reaches p 0 s 0 t) (d : Real p t a f) : Real p s a f := by
  obtain ⟨_,g⟩ := h
  rcases d with ⟨v,hv,_,e⟩|⟨hn,hi⟩
  · exact .inl ⟨_,hv,_,g.join e⟩
  · exact .inr ⟨hn,fun _ => extendTrace g (fun b _ => hi b)⟩

theorem cleanCopy {a o z : ℕ} (ao : a ≠ o) (az : a ≠ z) (oz : o ≠ z) (hz : s z = 0) :
    Executes (copy a o z) s (s.update o (s a)) := by
  have h := copying s a o z ao az oz
  rwa [reset (show (s.update o (s a)) z = 0 by simp [Finsupp.update_apply,oz.symm,hz])] at h

theorem replaceOut {o z v : ℕ} (ne : z ≠ o) (hz : s z = 0) :
    Executes (seq (clear o) (move z o)) (s.update z v) (s.update o v) := by
  apply composition (clearing _ _)
  have h := moving ((s.update z v).update o 0) z o ne
  simp [Finsupp.update_apply,ne] at h
  rw [Finsupp.update_comm _ ne.symm] at h
  simpa only [Finsupp.update_idem,reset hz] using h

noncomputable def loopState (s : Registers) (o r c d j v : ℕ) :=
  ((s.update o v).update r d).update c j

theorem countReal (s : Registers) (o r c k : ℕ)
    (ro : r ≠ o) (co : c ≠ o) (rc : r ≠ c) (hr : s r = 0) (hc : s c = 0)
    (ans : ℕ → Part ℕ) (next : ℕ → ℕ → Part ℕ)
    (hs : ∀ j, ans (j+1) = (ans j).bind (next j))
    (ht : ∀ d j v, Real q (loopState s o r c d j v) (next j v) (loopState s o r c d j))
    (base : Real p s (ans 0) (s.update o))
    (cp : ∀ v, Executes copyCode (s.update o v) ((s.update o v).update r k)) :
    Real (seq p (seq copyCode (seq (cycleCode [] r q c) (clear c)))) s (ans k) (s.update o) := by
  let S := loopState s o r c
  have dom (j : ℕ) (hj : j ≤ k) : (ans k).Dom → (ans j).Dom := by
    induction hj using Nat.decreasingInduction with
    | self => exact id
    | of_succ j _ ih =>
      intro h
      have d := ih h
      rw [hs] at d
      exact d.1
  have loop (j : ℕ) (hj : j ≤ k) (v : ℕ) (hv : v ∈ ans j) :
      Real (cycleCode [] r q c) (S (k-j) j v) (ans k) (S 0 k) := by
    induction hj using Nat.decreasingInduction generalizing v with
    | self =>
      rw [Nat.sub_self]
      exact .inl ⟨_,hv,cycleDone q c (skip _) (by simp [S,loopState,Finsupp.update_apply,rc])⟩
    | of_succ j hj ih =>
      have z : S (k-j) j v r ≠ 0 := by
        simp [S,loopState,Finsupp.update_apply,rc]; omega
      have eq : (S (k-j) j v).update r (S (k-j) j v r - 1) = S (k-(j+1)) j v := by
        simp [S,loopState,Finsupp.update_apply,rc,Finsupp.update_comm _ rc.symm,Nat.sub_sub]
      have test : Real q ((S (k-j) j v).update r (S (k-j) j v r - 1))
          (next j v) (S (k-(j+1)) j) := eq.symm ▸ ht _ _ _
      rcases test with ⟨w,hw,e⟩|⟨hn,hi⟩
      · obtain ⟨b,g⟩ := cycleStep c (skip _) z e
        have hw' : w ∈ ans (j+1) := by rw [hs]; exact Part.mem_bind_iff.mpr ⟨_,hv,hw⟩
        apply prependReal _ (ih _ hw')
        exact ⟨b+1,by simpa [S,loopState] using g⟩
      · refine .inr ⟨?_,cycleBlocked c (skip _) z hi⟩
        intro h
        have d := dom (j+1) hj h
        rw [hs,Part.eq_some_iff.mpr hv,Part.bind_some] at d
        exact hn d
  rcases base with ⟨v,hv,e⟩|⟨hn,hi⟩
  · apply before e
    apply before (cp v)
    have g := loop 0 (Nat.zero_le _) v hv
    have eq : S (k-0) 0 v = (s.update o v).update r k :=
      reset (by simp [Finsupp.update_apply,rc.symm,co,hc])
    rw [eq] at g
    apply g.after
    intro w _
    have d := clearing (S 0 k w) c
    unfold S loopState at d
    rw [Finsupp.update_idem,reset (show ((s.update o w).update r 0) c = 0 by
      simp [Finsupp.update_apply,rc.symm,co,hc]),reset (show (s.update o w) r = 0 by
      simp [Finsupp.update_apply,ro,hr])] at d
    simpa only [S,loopState,reset (show (s.update o w) r = 0 by simp [Finsupp.update_apply,ro,hr])] using d
  · exact .inr ⟨fun h => hn (dom 0 (by omega) h),leftInf _ hi⟩

theorem room {a b d : ℕ} (h : a < b) (hd : d ≤ b+2) :
    d + width a ≤ width b := by
  have h' := Nat.mul_le_mul (show a+1 ≤ b by omega) (show a+3 ≤ b+2 by omega)
  have h'' := Nat.mul_le_mul_right b (show 1 ≤ b by omega)
  unfold width
  simp only [Nat.add_mul,Nat.mul_add, Nat.mul_one, Nat.one_mul] at *
  omega

theorem wide {n} (e : PartialTree n) : 3 ≤ width e.code := by
  have h : 0 < e.code := by cases e <;> simp [code,FND04.PRScheme.pack]
  have := room (d := 1) h (by omega)
  unfold width
  rw [Nat.mul_add]
  omega

def Good {n} (e : PartialTree n) :=
  ∀ (x : Fin n → ℕ) o w (s : Registers), Fits x o w (width e.code) →
    (∀ j < width e.code, s (w j) = 0) →
    Real (compile e x o w) s (e.eval (fun i => s (x i))) (s.update o)

variable {x : Fin n → ℕ} {w : ℕ → ℕ} {o K : ℕ}

theorem fitsDrop {y : Fin m → ℕ} {z d b : ℕ} (h : Fits x o w K)
    (bound : d+b ≤ K) (sep : ∀ i, y i ≠ z)
    (out : z = o ∨ ∃ i < d, z = w i)
    (inp : ∀ i, (∃ j, y i = x j) ∨ y i = o ∨ ∃ j < d, y i = w j) :
    Fits y z (drop w d) b := by
  unfold drop
  refine ⟨sep,fun j hj => ?_, fun i hi j hj he =>
    h.2.2 _ (by omega) _ (by omega) (by omega)⟩
  obtain ⟨ho,hx⟩ := h.2.1 (d+j) (by omega)
  constructor
  · rcases out with rfl|⟨i,hi,rfl⟩
    · exact ho
    · exact h.2.2 _ (by omega) _ (by omega) (by omega)
  intro i
  rcases inp i with ⟨l,he⟩|he|⟨l,hl,he⟩ <;> rw [he]
  · exact hx l
  · exact ho.symm
  · exact h.2.2 _ (by omega) _ (by omega) (by omega)

theorem arity_le (e : PartialTree n) : n < e.code := by
  cases e <;> rw [code,packed] <;> exact Nat.lt_succ_of_le (Nat.left_le_pair ..)

theorem goodComp {f : PartialTree m} {gs : Fin m → PartialTree n}
    (hf : Good f) (hg : ∀ i, Good (gs i)) : Good (.comp f gs) := by
  intro x o w s h hz
  let K := width (comp f gs).code
  let a := fun i : Fin m => w i.val
  have ht : f.code < (comp f gs).code ∧ ∀ i, (gs i).code < (comp f gs).code := by
    rw [code]
    obtain ⟨l,r⟩ := smaller n 3 f.code (List.ofFn fun i => (gs i).code)
    exact ⟨l,fun i => r _ (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩
  have hm := (arity_le f).trans ht.1
  have bf : m + width f.code ≤ K := room ht.1 (by omega)
  have bg (i) : m + width (gs i).code ≤ K := room (ht.2 i) (by omega)
  have lt (i : Fin m) : i.val < K := by omega
  have ne (i : Fin m) : a i ≠ o := (h.2.1 _ (lt i)).1
  let I := fun t : Registers => (∀ i, t (x i) = s (x i)) ∧
    ∀ j, m ≤ j → j < K → t (w j) = 0
  rw [compile,PartialTree.eval]
  apply argsReal I ⟨fun _ => rfl,fun j _ hj => hz j hj⟩
  · exact fun i j e => Fin.ext (by
      by_contra hn
      exact h.2.2 _ (lt i) _ (lt j) hn e)
  · exact ne
  · exact fun i => hz _ (lt i)
  · intro t ht i v
    constructor
    · intro l
      simp [Finsupp.update_apply,a,(h.2.1 _ (lt i)).2 l,ht.1]
    · intro j hj hu
      have neq := h.2.2 j hu _ (lt i) (by omega)
      simp [Finsupp.update_apply,a,neq,ht.2 j hj hu]
  · intro t ht i
    have d := hg i x (a i) (drop w m) t
      (fitsDrop h (bg i) (h.2.1 _ (lt i)).2 (.inr ⟨i.val,i.isLt,rfl⟩)
        (fun j => .inl ⟨j,rfl⟩))
      (fun j hj => ht.2 (m+j) (by omega) (by have := bg i; omega))
    simpa only [ht.1] using d
  · intro t ht
    exact hf a o (drop w m) t
      (fitsDrop h bf ne (.inl rfl) (fun i => .inr (.inr ⟨_,i.isLt,rfl⟩)))
      (fun j hj => ht.2 (m+j) (by omega) (by omega))

theorem goodMu {g : PartialTree (n+1)} (hg : Good g) : Good (.mu g) := by
  intro x o w s h hz
  let y := fun i => s (x i)
  have ht : g.code < (mu g).code := by rw [code]; exact (smaller ..).1
  have bd := room (d := 1) ht (by omega)
  obtain ⟨ne,nx⟩ := h.2.1 0 (by omega)
  rw [compile]
  apply searchReal s o (w 0) ne (hz 0 (by omega))
    (fun j => g.eval (Fin.snoc y j)) _ (mem_mu g y)
  intro j v
  have fit : Fits (Fin.snoc x o) (w 0) (drop w 1) (width g.code) := by
    apply fitsDrop h bd _ (.inr ⟨0,by decide,rfl⟩)
    · intro i
      cases i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact .inr (.inl rfl)
      | cast i => rw [Fin.snoc_castSucc]; exact .inl ⟨i,rfl⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using ne.symm
      | cast i => simpa using nx i
  let t := searchState s o (w 0) j v
  have d := hg _ _ _ t fit (by
    intro i hi
    have lt : 1+i < width (mu g).code := by omega
    simp [t,searchState,drop,Finsupp.update_apply,(h.2.1 _ lt).1,
      h.2.2 _ lt 0 (by omega) (by omega),hz _ lt])
  have eq : (fun i => t ((Fin.snoc x o : Fin (n+1) → ℕ) i)) = Fin.snoc y j := by
    funext i
    cases i using Fin.lastCases <;>
      simp [t,searchState,y,Finsupp.update_apply,ne.symm,nx,h.1]
  rw [eq] at d
  have e : t.update (w 0) = searchState s o (w 0) j := by
    funext a; simp [t,searchState]
  rwa [e] at d

theorem goodPrec {g : PartialTree n} {l : PartialTree (n+2)}
    (hg : Good g) (hl : Good l) : Good (.prec g l) := by
  intro x o w s h hz
  let y := fun i => s (x (Fin.castSucc i))
  let k := s (x (Fin.last n))
  let X : Fin (n+2) → ℕ := Fin.snoc (Fin.snoc (Fin.init x) (w 1)) o
  let ans := fun j : ℕ => (prec g l).eval (Fin.snoc y j)
  let next := fun j v : ℕ => l.eval (Fin.snoc (Fin.snoc y j) v)
  have htg : g.code < (prec g l).code := by rw [code]; exact (smaller ..).1
  have htl : l.code < (prec g l).code := by
    rw [code]; exact (smaller ..).2 _ (List.mem_singleton_self _)
  have big := wide (prec g l)
  have bg := room (d := 3) htg (by omega)
  have bl := room (d := 3) htl (by omega)
  obtain ⟨h0,n0⟩ := h.2.1 0 (by omega)
  obtain ⟨h1,n1⟩ := h.2.1 1 (by omega)
  obtain ⟨h2,n2⟩ := h.2.1 2 (by omega)
  have n01 := h.2.2 0 (by omega) 1 (by omega) (by decide)
  have n02 := h.2.2 0 (by omega) 2 (by omega) (by decide)
  have n12 := h.2.2 1 (by omega) 2 (by omega) (by decide)
  have eq : (fun i => s (x i)) = (Fin.snoc y k : Fin (n+1) → ℕ) := by
    funext i; cases i using Fin.lastCases <;> simp [y,k]
  rw [compile,eq]
  apply countReal s o (w 0) (w 1) k h0 h1 n01 (hz 0 (by omega)) (hz 1 (by omega))
    ans next (prec_succ g l y)
  · intro d j v
    let t := loopState s o (w 0) (w 1) d j v
    have fit : Fits X (w 2) (drop w 3) (width l.code) := by
      apply fitsDrop h bl _ (.inr ⟨2,by decide,rfl⟩)
      · intro i
        cases i using Fin.lastCases with
        | last => simp [X]
        | cast i =>
          cases i using Fin.lastCases with
          | last =>
            simp only [X,Fin.snoc_castSucc,Fin.snoc_last]
            exact .inr (.inr ⟨1,by decide,rfl⟩)
          | cast i =>
            simp only [X,Fin.snoc_castSucc,Fin.init]
            exact .inl ⟨_,rfl⟩
      · intro i
        cases i using Fin.lastCases with
        | last => simpa [X] using h2.symm
        | cast i =>
          cases i using Fin.lastCases with
          | last => simpa [X] using n12
          | cast i => simpa [X,Fin.init] using n2 i.castSucc
    have e := hl _ _ _ t fit (by
      intro i hi
      have lt : 3+i < width (prec g l).code := by omega
      simp [t,loopState,drop,Finsupp.update_apply,(h.2.1 _ lt).1,
        h.2.2 _ lt 0 (by omega) (by omega),h.2.2 _ lt 1 (by omega) (by omega),hz _ lt])
    have et : (fun i => t (X i)) = (Fin.snoc (Fin.snoc y j) v : Fin (n+2) → ℕ) := by
      funext i
      cases i using Fin.lastCases with
      | last => simp [X,t,loopState,Finsupp.update_apply,h0.symm,h1.symm]
      | cast i =>
        cases i using Fin.lastCases <;>
          simp [X,t,loopState,Fin.init,y,Finsupp.update_apply,n0,n1,h.1]
    rw [et] at e
    apply e.after
    intro a _
    have z : t (w 2) = 0 := by
      simp [t,loopState,Finsupp.update_apply,n02.symm,n12.symm,h2,hz 2 (by omega)]
    have out : t.update o a = loopState s o (w 0) (w 1) d j a := by
      unfold t loopState
      rw [Finsupp.update_comm _ h1,Finsupp.update_comm _ h0,Finsupp.update_idem]
    rw [← out]
    exact replaceOut h2 z
  · unfold ans
    rw [prec_zero]
    exact hg (Fin.init x) o (drop w 3) s
      (fitsDrop h bg (fun i => h.1 i.castSucc) (.inl rfl)
        (fun i => .inl ⟨i.castSucc,rfl⟩))
      (fun i hi => hz (3+i) (by omega))
  · intro v
    have z : (s.update o v) (w 2) = 0 := by
      simp [Finsupp.update_apply,h2,hz 2 (by omega)]
    have e := cleanCopy (n0 (Fin.last n)) (n2 (Fin.last n)) n02 z
    simpa [k,Finsupp.update_apply,h.1] using e

theorem good (e : PartialTree n) : Good e := by
  induction e with
  | zero =>
    intro x o w s _ _
    rw [compile,PartialTree.eval]
    exact .inl ⟨0,Part.mem_some _,clearing _ _⟩
  | succ =>
    intro x o w s h hz
    have big := wide PartialTree.succ
    obtain ⟨ho,hx⟩ := h.2.1 0 (by omega)
    rw [compile,PartialTree.eval]
    left
    refine ⟨_,Part.mem_some _,composition (cleanCopy (h.1 0) (hx 0) ho.symm (hz 0 (by omega))) ?_⟩
    simpa using loading (s.update o (s (x 0))) o 1
  | proj i =>
    intro x o w s h hz
    have big := wide (proj i)
    obtain ⟨ho,hx⟩ := h.2.1 0 (by omega)
    rw [compile,PartialTree.eval]
    exact .inl ⟨_,Part.mem_some _,cleanCopy (h.1 i) (hx i) ho.symm (hz 0 (by omega))⟩
  | comp _ _ hf hg => exact goodComp hf hg
  | prec _ _ hg hh => exact goodPrec hg hh
  | mu _ hg => exact goodMu hg

theorem correct : Spec.correct := by
  intro n e x o w s h hz
  have d := good e x o w s h hz
  refine ⟨fun t => ⟨?_,?_⟩,?_⟩
  · intro ht
    rcases d with ⟨v,hv,g⟩|⟨_,hi⟩
    · exact ⟨_,hv,uniqueExit ht g⟩
    · exact (noExit hi ht).elim
  · rintro ⟨v,hv,rfl⟩
    exact d.run hv
  · intro hn
    rcases d with ⟨v,hv,_⟩|⟨_,hi⟩
    · exact (hn hv.1).elim
    · exact hi

end PC2D1.FND05.Blocks
