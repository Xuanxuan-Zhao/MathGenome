import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OracleRuns
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Oracle
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BoundedRun

namespace PC2D1.FND05.Oracle
open PC2D1.FND04 PairData StringCodes
noncomputable section

theorem fetch (e i : ℕ) :
    (decodeProgram e)[i]? =
    if i < length (fstT e) then some (decodeInstr (read (fstT e) i)) else none := by
  unfold decodeProgram decode
  split
  · next h => rw [List.getElem?_eq_getElem (by simpa using h)]; simp
  · next h => rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h)]

theorem advance_pack (e : ℕ) (a : Answers) (z : State) :
    advance e a (pack e z) = pack e (step (decodeProgram e) a z) := by
  obtain ⟨⟨pc,f,t⟩,l⟩ := z
  cases t with
  | halted | looping => rfl
  | running =>
    change advance e a ((0,pc,BoundedRun.table e f),l) = _
    simp only [advance, ite_true, step, Register.step, eraseQueries, List.getElem?_map, fetch]
    split
    · have hn : read (fstT e) pc ≤ e :=
        (BoundedRun.read_le _ _).trans (Pair.reconstruction e).2.1
      generalize read (fstT e) pc = n at hn ⊢
      have hu := (Nat.div_le_self n 2).trans hn
      have hr := (Pair.reconstruction _).2.1.trans hu
      simp only [decodeInstr]
      split
      · simp only [Option.map_some, Register.decodeInstr]
        split
        · rfl
        · simp only [BoundedRun.execute]
          split
          · have h := (Pair.reconstruction _).2.1.trans ((Nat.div_le_self (n/2) 2).trans hu)
            rw [BoundedRun.table_read _ _ _ h, BoundedRun.table_replace]
            rfl
          · have h := (Pair.reconstruction _).2.1.trans ((Nat.div_le_self (n/2-2) 2).trans
              ((Nat.sub_le _ _).trans hu))
            rw [BoundedRun.table_read _ _ _ h, BoundedRun.table_replace]
            dsimp only
            split <;> rfl
      · rw [BoundedRun.table_read _ _ _ hr]
        dsimp only
        cases a (f (fstT (n / 2))) <;> rfl
    · rfl

theorem correspondence : RunSpec.correspondence := by
  intro e a x s
  have h : simulate e a x s = pack e (stage e a x s) := by
    unfold stage
    induction s with
    | zero => rfl
    | succ s ih => rw [simulate, ih, run, advance_pack]
  refine ⟨h, ?_⟩
  rw [h, bounded]
  generalize stage e a x s = z
  obtain ⟨⟨pc,f,t⟩,l⟩ := z
  have hr := BoundedRun.table_read e f 0 (Nat.zero_le e)
  unfold BoundedRun.table at hr
  cases t <;> simp [output, pack, BoundedRun.pack, hr]


set_option maxHeartbeats 800000 in
theorem uniform : RunSpec.uniform := by
  intro α inst a ha
  have adv : Primrec (fun p : ℕ × α × Record => advance p.1 (a p.2.1) p.2.2) := by
    have q : Primrec (fun p : ℕ × α × Record => p.2.2) := Primrec.snd.comp .snd
    have c := Primrec.fst.comp q
    have l := Primrec.snd.comp q
    have d := Primrec.snd.comp c
    have pc := Primrec.fst.comp d
    have w := Primrec.snd.comp d
    have f : Primrec (fun p : ℕ × α × Record => fstT p.1) := Pair.fstT_pr.comp .fst
    have n := read_pr.comp f pc
    have u := Primrec.nat_div.comp n (.const 2)
    have k := read_pr.comp w (Pair.fstT_pr.comp u)
    have j := Pair.sndT_pr.comp u
    have miss := ((Primrec.const 2).pair d).pair l
    have br : Primrec₂ (fun p : ℕ × α × Record => fun b : Bool =>
        let m := sndT (read (fstT p.1) p.2.2.1.2.1 / 2)
        if b then fstT m else sndT m) :=
      (Primrec.ite (Primrec.eq.comp .snd (.const true))
        ((Pair.fstT_pr.comp j).comp .fst) ((Pair.sndT_pr.comp j).comp .fst)).to₂
    have ans := ha.comp (Primrec.fst.comp .snd) k
    exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp c) (.const 0))
      (Primrec.ite (Primrec.nat_lt.comp pc (length_pr.comp f))
        (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp n (.const 2)) (.const 0))
          ((Primrec.ite (Primrec.eq.comp u (.const 0)) (.pair (.const 1) d)
            (BoundedRun.execute_pr.comp u w)).pair l)
          (Primrec.option_casesOn ans miss
            ((Primrec.pair (.const 0) ((br.comp .fst .snd).pair (w.comp .fst))).pair
              (Primrec.list_cons.comp ((k.comp .fst).pair .snd) (l.comp .fst))).to₂))
        miss) q
  refine ⟨adv, ?_⟩
  have base : Primrec (fun p : ℕ × α × ℕ => pack p.1 (initial p.2.2)) :=
    (BoundedRun.initial_pr.comp (.pair .fst (Primrec.snd.comp .snd))).pair (.const [])
  have it : Primrec₂ (fun p : ℕ × α × ℕ => simulate p.1 (a p.2.1) p.2.2) := by
    have h : Primrec₂ (fun p : ℕ × α × ℕ => fun v : ℕ × Record =>
        advance p.1 (a p.2.1) v.2) :=
      (adv.comp (.pair (Primrec.fst.comp .fst)
        (.pair (Primrec.fst.comp (Primrec.snd.comp .fst)) (Primrec.snd.comp .snd)))).to₂
    apply (Primrec.nat_rec base h).of_eq
    intro p s
    induction s with
    | zero => rfl
    | succ s ih => exact congrArg (advance p.1 (a p.2.1)) ih
  exact it.comp (.pair .fst (.pair (Primrec.fst.comp .snd)
    (Primrec.fst.comp (Primrec.snd.comp .snd)))) (Primrec.snd.comp (Primrec.snd.comp .snd))

theorem output_pr : Primrec output :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp .fst) (.const 1))
    (Primrec.option_some.comp (read_pr.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
      (.const 0))) (.const none)

theorem primitive : RunSpec.primitive := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (output_pr.comp (uniform finite Primrec.list_getElem?).2).of_eq
    intro p
    exact (correspondence _ _ _ _).2
  · have h : Primrec (fun n : ℕ => (n / 2, n % 2 == 1)) :=
      (Primrec.nat_div.comp .id (.const 2)).pair
        (Primrec.beq.comp (Primrec.nat_mod.comp .id (.const 2)) (.const 1))
    exact Pair.fstT_pr.pair (Primrec.list_map (decode_pr.comp Pair.sndT_pr) (h.comp .snd).to₂)
  · have h : Primrec (fun q : ℕ × Bool => 2 * q.1 + q.2.toNat) :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .fst)
        ((Primrec.dom_bool Bool.toNat).comp .snd)
    exact (Pair.pairT_pr.comp .fst (code_pr.comp
      (Primrec.list_map .snd (h.comp .snd).to₂))).to₂
  · have r : Primrec₂ replay := (Primrec.listLookup.comp .snd .fst).to₂
    have d : Primrec (fun p : ℕ × ℕ × ℕ × Log × ℕ => p.2.2) := Primrec.snd.comp .snd
    have l := Primrec.fst.comp (Primrec.snd.comp d)
    have y := Primrec.snd.comp (Primrec.snd.comp d)
    have q := (uniform replay r).2.comp
      (.pair .fst (l.pair (.pair (Primrec.fst.comp .snd) (Primrec.fst.comp d))))
    exact (Primrec.eq.comp ((output_pr.comp q).pair (Primrec.snd.comp q))
      ((Primrec.option_some.comp y).pair l)).decide

theorem decode_code_log (s : ℕ) (l : Log) :
    decodeTranscript (transcriptCode s l) = (s,l) := by
  unfold decodeTranscript transcriptCode
  rw [(Pair.projections _ _).1, (Pair.projections _ _).2, decode_code, List.map_map]
  congr 1
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [List.map_cons, ih]
    obtain ⟨n,b⟩ := q
    cases b <;> simp [Bool.toNat, Nat.add_mod]
    omega

theorem step_agrees (p : Program) (a : Answers) (z : State) (ha : agrees a z.log) :
    agrees a (step p a z).log := by
  unfold step
  dsimp only
  split
  · exact ha
  · exact ha
  · split
    · split
      · exact ha
      · next h =>
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact h
        · exact ha q hq
    · exact ha

theorem stage_agrees (e : ℕ) (a : Answers) (x s : ℕ) :
    agrees a (stage e a x s).log := by
  unfold stage
  induction s with
  | zero => simp [run,initial,agrees]
  | succ s ih => exact step_agrees _ _ _ ih

theorem step_replay (p : Program) (a b : Answers) (z : State)
    (h : (step p a z).cfg.tag ≠ .looping) (hb : agrees b (step p a z).log) :
    z.cfg.tag ≠ .looping ∧ agrees b z.log ∧ step p a z = step p b z := by
  cases ht : z.cfg.tag with
  | looping => simp [step,ht] at h
  | halted => simp [step,ht] at hb ⊢; exact hb
  | running =>
    refine ⟨by decide, ?_⟩
    simp only [step,ht] at h hb ⊢
    generalize p[z.cfg.pc]? = op at h hb ⊢
    rcases op with _ | (op | ⟨r,i,j⟩)
    · exact ⟨hb,rfl⟩
    · exact ⟨hb,rfl⟩
    · dsimp only at h hb ⊢
      cases he : a (z.cfg.regs r) with
      | none => simp [he] at h
      | some v =>
        rw [he] at hb
        have hv : b (z.cfg.regs r) = some v := hb (z.cfg.regs r,v) (List.mem_cons_self ..)
        rw [hv]
        exact ⟨fun q hq => hb _ (List.mem_cons_of_mem _ hq),rfl⟩

theorem replay_to (e : ℕ) (a b : Answers) (x s : ℕ)
    (h : (stage e a x s).cfg.tag ≠ .looping) (hb : agrees b (stage e a x s).log) :
    ∀ t ≤ s, stage e a x t = stage e b x t := by
  unfold stage at *
  induction s with
  | zero => intro t ht; obtain rfl := Nat.eq_zero_of_le_zero ht; rfl
  | succ s ih =>
    obtain ⟨hz,hl,he⟩ := step_replay _ _ _ _ h hb
    intro t ht
    rcases Nat.eq_or_lt_of_le ht with rfl | ht
    · rw [run,run,he,ih hz hl s le_rfl]
    · exact ih hz hl t (by omega)

theorem frozen (e : ℕ) (a : Answers) (x s : ℕ) (h : haltsAt e a x s) :
    ∀ t, s ≤ t → stage e a x t = stage e a x s := by
  unfold haltsAt stage at *
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih => rw [run,ih]; simp [step,h]

theorem replay_halt (e : ℕ) (a b : Answers) (x s : ℕ) (h : haltsAt e a x s)
    (hb : agrees b (stage e a x s).log) : ∀ t, stage e a x t = stage e b x t := by
  have ht := replay_to e a b x s (by unfold haltsAt at h; rw [h]; decide) hb
  intro t
  rcases le_total t s with hl|hl
  · exact ht _ hl
  · have h' : haltsAt e b x s := by unfold haltsAt; rw [← ht _ le_rfl]; exact h
    rw [frozen e a x s h t hl, frozen e b x s h' t hl, ht s le_rfl]

theorem mem_finish_iff (e : ℕ) (a : Answers) (x : ℕ) (z : State) :
    z ∈ finish e a x ↔ ∃ s, haltsAt e a x s ∧ stage e a x s = z := by
  classical
  constructor
  · rintro ⟨h,hz⟩
    exact ⟨Nat.find h, Nat.find_spec h, hz⟩
  · rintro ⟨s,h,rfl⟩
    have hd : ∃ t, haltsAt e a x t := ⟨s,h⟩
    exact ⟨hd, (frozen e a x _ (Nat.find_spec hd) s (Nat.find_min' hd h)).symm⟩

theorem bounded_iff (e : ℕ) (a : Answers) (x s y : ℕ) :
    bounded e a x s = some y ↔ haltsAt e a x s ∧ (stage e a x s).cfg.regs 0 = y := by
  simp [bounded,haltsAt]

theorem mem_eval_iff (e : ℕ) (a : Answers) (x y : ℕ) :
    y ∈ eval e a x ↔ ∃ s, bounded e a x s = some y := by
  rw [eval, Part.mem_map_iff]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨s,h,rfl⟩ := (mem_finish_iff _ _ _ _).mp hz
    exact ⟨s,(bounded_iff ..).mpr ⟨h,rfl⟩⟩
  · rintro ⟨s,hs⟩
    obtain ⟨h,rfl⟩ := (bounded_iff ..).mp hs
    exact ⟨_,(mem_finish_iff ..).mpr ⟨s,h,rfl⟩,rfl⟩

theorem agrees_replay (a : Answers) (l : Log) (h : agrees a l) : agrees (replay l) l := by
  intro q hq
  obtain ⟨i,b⟩ := q
  unfold replay
  change l.lookup i = some b
  have hv : a i = some b := h _ hq
  induction l with
  | nil => simp at hq
  | cons u l ih =>
    obtain ⟨k,v⟩ := u
    rw [List.lookup_cons]
    by_cases he : i = k
    · subst k
      have hw : a i = some v := h (i,v) (by simp)
      simp [Option.some.inj (hw.symm.trans hv)]
    · simp only [beq_eq_false_iff_ne.mpr he]
      exact ih (fun w hw => h w (by simp [hw])) (by simpa [he,Ne.symm he] using hq)

theorem verify_iff (e : ℕ) (a : Answers) (x s : ℕ) (l : Log) (y : ℕ) :
    verify e x s l y = true ∧ agrees a l ↔
    bounded e a x s = some y ∧ (stage e a x s).log = l := by
  have hv : verify e x s l y = true ↔
      bounded e (replay l) x s = some y ∧ (stage e (replay l) x s).log = l := by
    unfold verify
    dsimp only
    rw [decide_eq_true_eq, Prod.mk.injEq, (correspondence _ _ _ _).2,
      (correspondence _ _ _ _).1]
    rfl
  rw [hv, bounded_iff, bounded_iff]
  unfold haltsAt
  constructor
  · rintro ⟨⟨⟨ht,hy⟩,hl⟩,ha⟩
    have he := replay_halt e (replay l) a x s ht (by rw [hl]; exact ha) s
    rw [← he]
    exact ⟨⟨ht,hy⟩,hl⟩
  · rintro ⟨⟨ht,hy⟩,hl⟩
    have ha : agrees a l := hl ▸ stage_agrees e a x s
    have he := replay_halt e a (replay l) x s ht (by rw [hl]; exact agrees_replay a l ha) s
    rw [← he]
    exact ⟨⟨⟨ht,hy⟩,hl⟩,ha⟩

theorem exactness : RunSpec.exactness := by
  refine ⟨decode_code_log,verify_iff,?_⟩
  intro e a x y
  simp only [mem_eval_iff,verify_iff]
  constructor
  · rintro ⟨s,h⟩
    exact ⟨s,_,h,rfl⟩
  · rintro ⟨s,l,h,_⟩
    exact ⟨s,h⟩

theorem lt_use {q : ℕ × Bool} {l : Log} (h : q ∈ l) : q.1 < use l := by
  induction l with
  | nil => contradiction
  | cons v l ih =>
    obtain ⟨i,b⟩ := v
    rw [use]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.lt_of_succ_le (le_max_left _ _)
    · exact lt_of_lt_of_le (ih h) (le_max_right _ _)

theorem persistence : RunSpec.persistence := by
  intro e a b x s h hb
  have he := replay_halt e a b x s h (by
    intro q hq
    rw [← hb _ (lt_use hq)]
    exact stage_agrees e a x s q hq)
  have hf : finish e a x = finish e b x := by
    apply Part.ext
    intro z
    simp only [mem_finish_iff,haltsAt,he]
  exact ⟨he,hf,by rw [eval,eval,hf],by rw [runUse,runUse,hf]⟩

theorem union_extends (C : Set Prefix)
    (hc : ∀ σ ∈ C, ∀ τ ∈ C, List.IsPrefix σ τ ∨ List.IsPrefix τ σ)
    (σ : Prefix) (hs : σ ∈ C) (i : ℕ) (hi : i < σ.length) :
    full (unionOracle C) i = finite σ i := by
  have hm : i ∈ unionOracle C ↔ σ[i] = true := by
    constructor
    · rintro ⟨τ,ht,hb⟩
      unfold finite at hb
      have hj : i < τ.length := by
        by_contra! h
        rw [List.getElem?_eq_none h] at hb
        contradiction
      rw [List.getElem?_eq_getElem hj] at hb
      have he : σ[i] = τ[i] := by
        rcases hc σ hs τ ht with h|h
        · exact h.getElem hi
        · exact (h.getElem hj).symm
      exact he.trans (Option.some.inj hb)
    · intro h
      exact ⟨σ,hs,by rw [finite,List.getElem?_eq_getElem hi,h]⟩
  rw [full, finite,List.getElem?_eq_getElem hi]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa only [bit,decide_eq_true_eq] using hm

theorem chain : RunSpec.chain := by
  intro C hc hu e x y
  unfold phi phiPrefix
  simp only [mem_eval_iff,bounded_iff]
  constructor
  · rintro ⟨s,h,hy⟩
    obtain ⟨σ,hs,hl⟩ := hu (use (stage e (full (unionOracle C)) x s).log)
    have he := (persistence e _ (finite σ) x s h
      (fun i hi => union_extends C hc σ hs i (lt_of_lt_of_le hi hl))).1 s
    refine ⟨σ,hs,s,?_⟩
    unfold haltsAt
    rw [← he]
    exact ⟨h,hy⟩
  · rintro ⟨σ,hs,s,h,hy⟩
    have he := replay_halt e (finite σ) (full (unionOracle C)) x s h (by
      intro q hq
      have hv := stage_agrees e (finite σ) x s q hq
      have hi : q.1 < σ.length := by
        by_contra! hn
        rw [finite, List.getElem?_eq_none hn] at hv
        contradiction
      rw [union_extends C hc σ hs _ hi]
      exact hv) s
    refine ⟨s,?_⟩
    unfold haltsAt
    rw [← he]
    exact ⟨h,hy⟩

end
end PC2D1.FND05.Oracle
