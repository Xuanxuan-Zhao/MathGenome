import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RegisterMacros
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Register

namespace PC2D1.FND05.Register.Macros
open PC2D1.FND04 PairData
noncomputable section

namespace Impl
abbrev shift : ℕ → Instr → Instr := Macros.shift
abbrev relocate : ℕ → Program → Program := Macros.relocate
abbrev seq : Program → Program → Program := Macros.seq
abbrev unused : Program → ℕ → Prop := Macros.unused
abbrev Reaches : Program → ℕ → Registers → ℕ → Registers → Prop := Macros.Reaches
abbrev Executes : Program → Registers → Registers → Prop := Macros.Executes
abbrev jump : ℕ → ℕ → Program := Macros.jump
abbrev clear : ℕ → Program := Macros.clear
abbrev move : ℕ → ℕ → Program := Macros.move
abbrev copy : ℕ → ℕ → ℕ → Program := Macros.copy
abbrev load : ℕ → ℕ → Program := Macros.load
abbrev raw : Program → ℕ := Macros.raw
abbrev shiftCode : ℕ → ℕ → ℕ := Macros.shiftCode
abbrev seqCode : ℕ → ℕ → ℕ := Macros.seqCode
end Impl

variable {p q : Program} {i j k n m : ℕ} {s t u : Registers}

theorem run_first (p : Program) (c : Config) (n : ℕ) :
    run p c (n+1) = run p (step p c) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (step p) ih

theorem sound : Spec.sound := by
  intro p i s j t n h
  induction h with
  | done => rfl
  | next h _ ih => rw [run_first, h, ih]

theorem Trace.join (h : Trace p i s j t n) (g : Trace p j t k u m) :
    Trace p i s k u (m+n) := by
  induction h with
  | done => exact g
  | next e _ ih => exact .next e (ih g)

theorem Trace.embed (h : Trace p i s j t n) (d : ℕ)
    (fetch : ∀ a x, p[a]? = some x → q[d+a]? = some (shift d x)) :
    Trace q (d+i) s (d+j) t n := by
  induction h with
  | done => exact .done _ _
  | @next i s j t k u n e _ ih =>
    refine .next ?_ ih
    simp only [step, start] at e ⊢
    cases f : p[i]? with
    | none => simp [f] at e
    | some x =>
      rw [fetch i x f]
      cases x with
      | halt => simp [f] at e
      | inc => simp [f] at e; simp [shift, e.1, e.2]
      | dec a =>
        by_cases z : s a = 0 <;> simp [f, z] at e <;> simp [shift, z] <;> exact e

theorem embedding : Spec.embedding := by
  intro p i s j t n h l r
  apply h.embed
  intro a x f
  have lt : a < p.length := by
    by_contra! hn
    simp [List.getElem?_eq_none hn] at f
  rw [List.getElem?_append_left (by simp [relocate, lt]),
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  simp [relocate, f]

/-- If the block keeps taking internal running steps, no surrounding code
can cause it to halt. Missing instructions are excluded by the trace premise. -/
theorem embedded_divergence
    (h : ∀ n, ∃ j t, Trace p i s j t n) (l r : Program) :
    ¬ (finish (l ++ relocate l.length p ++ r) (start (l.length+i) s)).Dom := by
  rintro ⟨n, hn⟩
  obtain ⟨j,t,g⟩ := h n
  unfold haltsAt at hn
  rw [sound (embedding g l r)] at hn
  contradiction

theorem composition : Spec.composition := by
  rintro p q s t u ⟨n,h⟩ ⟨m,g⟩
  have a := embedding h [] (relocate p.length q)
  have b := embedding g p []
  have e : relocate 0 p = p := by
    have ee : shift 0 = id := by funext x; cases x <;> simp [shift]
    simp [relocate, ee]
  simp only [List.length_nil, e, List.nil_append, zero_add] at a
  simp only [List.append_nil, add_zero] at b
  refine ⟨m+n, ?_⟩
  simpa only [seq, List.length_append, relocate, List.length_map] using a.join b

private theorem frameStep (e : step p (start i s) = start j t) (a : ℕ) (ha : unused p a) :
    t a = s a ∧ ∀ v, step p (start i (s.update a v)) = start j (t.update a v) := by
  simp only [step, start] at e ⊢
  cases f : p[i]? with
  | none => simp [f] at e
  | some x =>
    have ne := ha x (List.mem_of_getElem? f)
    cases x with
    | halt => simp [f] at e
    | inc r =>
      change a ≠ r at ne
      simp [f] at e
      rw [← e.1, ← e.2]
      simp [Finsupp.coe_update, ne, ne.symm, Finsupp.update_comm s ne]
    | dec r =>
      change a ≠ r at ne
      by_cases z : s r = 0 <;> simp [f, z] at e <;>
        rw [← e.1, ← e.2] <;>
        simp [Finsupp.coe_update, ne, ne.symm, z, Finsupp.update_comm s ne]

theorem extension : Spec.extension := by
  intro p i s j t n h a ha
  induction h with
  | done => exact ⟨rfl, fun _ => .done _ _⟩
  | next e _ ih =>
    obtain ⟨eq, he⟩ := frameStep e a ha
    exact ⟨ih.1.trans eq, fun v => .next (he v) (ih.2 v)⟩

theorem frame : Spec.frame := by
  rintro b s t ⟨⟨_,h⟩,_⟩ r hl hs
  exact (extension h r (b.footprint r hl hs)).1

theorem fresh : Spec.fresh := by
  intro p r hr x hx touch
  have bound : ∀ l : List ℕ, ∀ y ∈ l, y ≤ StringCodes.code l := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro y hy
      obtain ⟨_,hl,ht⟩ := Pair.reconstruction (pairT a (StringCodes.code l))
      rw [(Pair.projections _ _).1] at hl
      rw [(Pair.projections _ _).2] at ht
      rw [StringCodes.code, StringCodes.cons]
      rcases List.mem_cons.mp hy with rfl | h
      · omega
      · have := ih y h
        omega
  have lt := lt_of_le_of_lt (bound _ _ (List.mem_map_of_mem (f := encodeInstr) hx)) hr
  have le (i : ℕ) : r ≤ pairT r i := by
    simpa only [(Pair.projections _ _).1] using (Pair.reconstruction (pairT r i)).2.1
  cases x with
  | halt => exact touch
  | inc a i =>
    change r = a at touch
    subst a
    rw [encodeInstr] at lt
    have := le i
    omega
  | dec a i j =>
    change r = a at touch
    subst a
    rw [encodeInstr] at lt
    have := le (pairT i j)
    omega

theorem Reaches.before (h : Reaches p j t k u) (e : step p (start i s) = start j t) :
    Reaches p i s k u := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n+1, .next e hn⟩

theorem jumping : Spec.jumping := by
  intro s z j hz
  exact ⟨1, .next (by simp [step, start, jump, hz]) (.done j s)⟩

theorem clearing : Spec.clearing := by
  intro s a
  generalize h : s a = d
  induction d generalizing s with
  | zero =>
    rw [← h, Finsupp.update_self]
    exact ⟨1, .next (by simp [step, start, clear, h]) (.done 1 s)⟩
  | succ d ih =>
    have g := ih (s.update a d) (by simp)
    rw [Finsupp.update_idem] at g
    exact Reaches.before g (by simp [step, start, clear, h])

theorem moving : Spec.moving := by
  intro s a b ab
  generalize h : s a = d
  induction d generalizing s with
  | zero =>
    rw [add_zero, ← h, Finsupp.update_self, Finsupp.update_self]
    exact ⟨1, .next (by simp [step, start, move, h]) (.done 2 s)⟩
  | succ d ih =>
    have g := ih ((s.update a d).update b (s b + 1)) (by simp [Finsupp.coe_update, ab])
    rw [Finsupp.update_comm _ ab.symm, Finsupp.update_idem] at g
    simp only [Finsupp.coe_update, Function.update_self, Finsupp.update_idem,
      Nat.add_right_comm (s b) 1 d] at g
    rw [← Nat.add_assoc]
    exact Reaches.before (Reaches.before (i := 1) (s := s.update a d) g
      (by simp [step, start, move, Finsupp.coe_update, ab.symm]))
      (by simp [step, start, move, h])

theorem splitting (s : Registers) (a b c : ℕ) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Executes (splitMove a b c) s
      (((s.update a 0).update b (s b + s a)).update c (s c + s a)) := by
  generalize h : s a = d
  induction d generalizing s with
  | zero =>
    rw [add_zero, add_zero, ← h, Finsupp.update_self, Finsupp.update_self, Finsupp.update_self]
    exact ⟨1, .next (by simp [step, start, splitMove, h]) (.done 3 s)⟩
  | succ d ih =>
    have g := ih (((s.update a d).update b (s b + 1)).update c (s c + 1))
      (by simp [Finsupp.coe_update, ab, ac])
    rw [Finsupp.update_comm _ ac.symm, Finsupp.update_comm _ ab.symm,
      Finsupp.update_idem, Finsupp.update_comm _ bc.symm, Finsupp.update_idem,
      Finsupp.update_idem] at g
    simp only [Finsupp.coe_update, Function.update_self, Function.update_of_ne bc,
      Nat.add_right_comm (s b) 1 d, Nat.add_right_comm (s c) 1 d] at g
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    have g' := Reaches.before (i := 2) (s := (s.update a d).update b (s b + 1)) g
      (by simp [step, start, splitMove, Finsupp.coe_update, ac.symm, bc.symm])
    exact Reaches.before (Reaches.before (i := 1) (s := s.update a d) g'
      (by simp [step, start, splitMove, Finsupp.coe_update, ab.symm]))
      (by simp [step, start, splitMove, h])

theorem copying : Spec.copying := by
  intro s a b c ab ac bc
  refine composition (clearing s b) (composition (clearing _ c)
    (composition (splitting _ a b c ab ac bc) ?_))
  have h := moving (((((s.update b 0).update c 0).update a 0).update b (s a)).update c (s a))
    c a ac.symm
  simp [Finsupp.coe_update, ab, ac, bc] at h ⊢
  convert h using 1
  ext x
  by_cases ha : x = a
  · subst x
    simp [Finsupp.coe_update, ab, ac]
  by_cases hb : x = b
  · subst x
    simp [Finsupp.coe_update, bc, ab.symm]
  by_cases hc : x = c
  · subst x
    simp [Finsupp.coe_update, ac.symm]
  simp [Finsupp.coe_update, ha, hb, hc]

theorem loading : Spec.loading := by
  intro s a n
  induction n with
  | zero =>
    rw [add_zero, Finsupp.update_self]
    exact ⟨0, .done 0 s⟩
  | succ n ih =>
    have e : load a (n+1) = seq (load a n) [.inc a 1] := by
      simp [load, List.range_succ, seq, relocate, shift]
    rw [e]
    refine composition ih ?_
    exact ⟨1, .next (by simp [step, start, Finsupp.update_idem, Nat.add_assoc])
      (.done 1 _)⟩

theorem decode_encode (x : Instr) : decodeInstr (encodeInstr x) = x := by
  cases x with
  | halt => rfl
  | inc r i =>
    let u := pairT r i
    change decodeInstr (2*u+1) = _
    rw [decodeInstr, ite_eq_right (by omega), ite_eq_left (by omega),
        show (2*u+1)/2 = u by omega, (Pair.projections r i).1, (Pair.projections r i).2]
  | dec r i j =>
    let u := pairT r (pairT i j)
    change decodeInstr (2*u+2) = _
    rw [decodeInstr, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [show (2*u+2-2)/2 = u by omega, u, (Pair.projections _ _).1,
      (Pair.projections _ _).2]

theorem shift_raw (d : ℕ) (p : Program) : shiftCode d (raw p) = raw (relocate d p) := by
  simp [shiftCode, raw, relocate, List.map_map, Function.comp_def, decode_encode]

theorem append_raw (p q : Program) : StringCodes.concat (raw p) (raw q) = raw (p ++ q) := by
  simp [raw, StringCodes.edits.2.2]

theorem seq_raw (p q : Program) : seqCode (raw p) (raw q) = raw (seq p q) := by
  rw [seqCode, shift_raw, append_raw, show StringCodes.length (raw p) = p.length by simp [raw]]
  rfl

section
variable {α : Type} [Primcodable α] {a i j : α → ℕ}

theorem inc_pr (ha : Primrec a) (hi : Primrec i) :
    Primrec (fun x => encodeInstr (.inc (a x) (i x))) :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) (Pair.pairT_pr.comp ha hi)) (.const 1)

theorem dec_pr (ha : Primrec a) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun x => encodeInstr (.dec (a x) (i x) (j x))) :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2)
    (Pair.pairT_pr.comp ha (Pair.pairT_pr.comp hi hj))) (.const 2)

theorem shifted_pr (hd : Primrec a) (hn : Primrec i) :
    Primrec (fun x => encodeInstr (shift (a x) (decodeInstr (i x)))) := by
  have hu := Primrec.nat_div.comp hn (.const 2)
  have hv := Primrec.nat_div.comp (Primrec.nat_sub.comp hn (.const 2)) (.const 2)
  have h := Primrec.ite (Primrec.eq.comp hn (.const 0)) (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hn (.const 2)) (.const 1))
      (inc_pr (Pair.fstT_pr.comp hu) (Primrec.nat_add.comp hd (Pair.sndT_pr.comp hu)))
      (dec_pr (Pair.fstT_pr.comp hv)
        (Primrec.nat_add.comp hd (Pair.fstT_pr.comp (Pair.sndT_pr.comp hv)))
        (Primrec.nat_add.comp hd (Pair.sndT_pr.comp (Pair.sndT_pr.comp hv)))))
  apply h.of_eq
  intro x
  simp only [decodeInstr]
  split <;> first | rfl | split <;> rfl
end

open StringCodes in
theorem shiftCode_pr : Primrec₂ shiftCode := by
  have h : Primrec₂ (fun p : ℕ × ℕ => fun i => encodeInstr (shift p.1 (decodeInstr i))) :=
    (shifted_pr (Primrec.fst.comp .fst) .snd).to₂
  exact (code_pr.comp (Primrec.list_map (decode_pr.comp .snd) h)).to₂

theorem seqCode_pr : Primrec₂ seqCode :=
  (StringCodes.concat_pr.comp .fst
    (shiftCode_pr.comp (StringCodes.length_pr.comp .fst) .snd)).to₂

theorem load_pr : Primrec₂ (fun a n => raw (load a n)) := by
  have h : Primrec₂ (fun p : ℕ × ℕ => fun i => encodeInstr (.inc p.1 (i+1))) :=
    (inc_pr (Primrec.fst.comp .fst) (Primrec.succ.comp .snd)).to₂
  apply (StringCodes.code_pr.comp (Primrec.list_map (Primrec.list_range.comp .snd) h)).to₂.of_eq
  intro a n
  simp [raw, load, List.map_map, Function.comp_def]

open StringCodes in
theorem jump_pr : Primrec₂ (fun z j => raw (jump z j)) :=
  (cons_pr.comp (dec_pr .fst .snd .snd) (.const 0)).to₂

open StringCodes in
theorem clear_pr : Primrec (fun a => raw (clear a)) :=
  cons_pr.comp (dec_pr .id (.const 0) (.const 1)) (.const 0)

open StringCodes in
theorem move_pr : Primrec₂ (fun a b => raw (move a b)) :=
  (cons_pr.comp (dec_pr .fst (.const 1) (.const 2))
    (cons_pr.comp (inc_pr .snd (.const 0)) (.const 0))).to₂

open StringCodes in
theorem splitMove_pr : Primrec₂ (fun a (bc : ℕ × ℕ) => raw (splitMove a bc.1 bc.2)) :=
  (cons_pr.comp (dec_pr .fst (.const 1) (.const 3))
    (cons_pr.comp (inc_pr (Primrec.fst.comp .snd) (.const 2))
      (cons_pr.comp (inc_pr (Primrec.snd.comp .snd) (.const 0)) (.const 0)))).to₂

theorem copy_pr : Primrec₂ (fun a (bc : ℕ × ℕ) => raw (copy a bc.1 bc.2)) := by
  have hb : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp .snd
  have hc : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp .snd
  apply (seqCode_pr.comp (clear_pr.comp hb) (seqCode_pr.comp (clear_pr.comp hc)
    (seqCode_pr.comp (splitMove_pr.comp .fst .snd) (move_pr.comp hc .fst)))).to₂.of_eq
  intro a bc
  simp only [seq_raw, copy]

theorem coding : Spec.coding :=
  ⟨shift_raw, append_raw, seq_raw, shiftCode_pr, StringCodes.concat_pr, seqCode_pr,
   load_pr, jump_pr, clear_pr, move_pr, copy_pr⟩
end
end PC2D1.FND05.Register.Macros
