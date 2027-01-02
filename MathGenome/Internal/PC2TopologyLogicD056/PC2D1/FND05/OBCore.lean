import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OBCore
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CompileBlocks
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Oracle

namespace PC2D1.FND05.OracleBlocks
open Oracle FND04 FND04.PairData
open Register (Registers start)
noncomputable section

abbrev Impl.Block := OracleBlocks.Block
abbrev Impl.Generated := OracleBlocks.Generated
abbrev Impl.loopF := OracleBlocks.loopF

variable {P p q : Program} {X : Set ℕ} {i j k d : ℕ} {s t u : Registers}

@[simp] theorem shift_zero (a : Instr) : shift 0 a = a := by
  cases a with
  | query => simp [shift]
  | ordinary op => cases op <;> simp [shift, Register.Macros.shift]

theorem shift_add (d e : ℕ) (a : Instr) : shift d (shift e a) = shift (d+e) a := by
  cases a with
  | query => simp [shift, Nat.add_assoc]
  | ordinary op => cases op <;> simp [shift, Register.Macros.shift, Nat.add_assoc]

@[simp] theorem seq_length (p q : Program) : (seq p q).length = p.length + q.length := by
  simp [seq]

theorem placement : CoreSpec.placement := by
  intro l p r i a ha
  have h : i < p.length := by
    by_contra! hn
    simp [List.getElem?_eq_none hn] at ha
  rw [List.getElem?_append_left (by simp [h]), List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]
  simp [ha]

theorem placed_start (p r : Program) : Placed (p ++ r) 0 p := by
  simpa [show shift 0 = id from funext shift_zero] using placement [] p r

theorem Placed.seq (h : Placed P d (OracleBlocks.seq p q)) :
    Placed P d p ∧ Placed P (d+p.length) q := by
  constructor
  · intro i a ha
    apply h
    have lt : i < p.length := by
      by_contra! hn
      simp [List.getElem?_eq_none hn] at ha
    rwa [OracleBlocks.seq, List.getElem?_append_left lt]
  · intro i a ha
    rw [Nat.add_assoc, ← shift_add]
    apply h
    rw [OracleBlocks.seq, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    simp [ha]

theorem Placed.singleton {a : Instr} (h : Placed P d [a]) : P[d]? = some (shift d a) :=
  h 0 a rfl

theorem Walk.trans (h : Walk P X i s j t) (g : Walk P X j t k u) : Walk P X i s k u := by
  induction h with
  | refl => exact g
  | next e _ ih => exact .next e (ih g)

theorem One.walk (h : One P X i s j t) : Walk P X i s j t := .next h (.refl _ _)

theorem queryStep : CoreSpec.query := by
  intro P i r a b h X s l
  exact ⟨(s r,bit X (s r)) :: l, by simp [step, start, h, full]⟩

theorem ordinaryStep : CoreSpec.ordinary := by
  intro P i op h s j t e X l
  refine ⟨l, ?_⟩
  cases op with
  | halt => simp [Register.step, start] at e
  | inc =>
    simp [Register.step, start] at e
    simp [step, start, h, Register.step, eraseQueries, e.1, e.2]
  | dec a =>
    by_cases z : s a = 0 <;> simp [Register.step, start, z] at e <;>
      simp [step, start, h, Register.step, eraseQueries, z] <;> exact e

theorem liftTrace {b : Register.Program} {n}
    (h : Register.Macros.Trace b i s j t n) (hp : Placed P d (embed b)) (X : Set ℕ) :
    Walk P X (d+i) s (d+j) t := by
  induction h with
  | done => exact .refl _ _
  | @next i s j t k u n e _ ih =>
    refine .next ?_ ih
    cases f : b[i]? with
    | none => simp [Register.step, start, f] at e
    | some op =>
      have hf := hp i (.ordinary op) (by simp [embed, f])
      apply ordinaryStep (op := Register.Macros.shift d op) hf
      cases op with
      | halt => simp [Register.step, start, f] at e
      | inc =>
        simp [Register.step, start, f] at e
        simp [Register.step, start, Register.Macros.shift, e.1, e.2]
      | dec a =>
        by_cases z : s a = 0 <;> simp [Register.step, start, f, z] at e <;>
          simp [Register.step, start, Register.Macros.shift, z] <;> simp [e.1, e.2]

theorem liftExec : CoreSpec.liftExec := by
  rintro p s t ⟨n,h⟩ P d hp X
  exact liftTrace h hp X

theorem prMacro : CoreSpec.prMacro := by
  intro n f hf x o ho
  obtain ⟨g,rfl⟩ := (PRScheme.tuple_iff f).mpr hf
  let w := fun j => o+1+j
  let e := PartialTree.liftPR g
  have fits : Blocks.Fits x o w (Blocks.width e.code) := by
    simp only [Blocks.Fits, w]
    exact ⟨fun i => (ho i).ne, fun j _ => ⟨by omega, fun i => by have := ho i; omega⟩,
      fun i _ j _ h => by omega⟩
  refine ⟨Blocks.compile e x o w, fun s hs => ?_⟩
  apply ((Blocks.correct e x o w s fits (fun j _ => hs _ (by unfold w; omega))).1 _).mpr
  refine ⟨_, ?_, rfl⟩
  unfold e
  rw [PartialTree.eval_liftPR]
  exact Part.mem_some _

theorem run_first (P : Program) (a : Answers) (z : State) (n : ℕ) :
    run P a z (n+1) = run P a (step P a z) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (step P a) ih

theorem Walk.run_eq (h : Walk P X i s j t) (l : Log) :
    ∃ n l', run P (full X) ⟨start i s,l⟩ n = ⟨start j t,l'⟩ := by
  induction h generalizing l with
  | refl => exact ⟨0,l,rfl⟩
  | next e _ ih =>
    obtain ⟨m,hm⟩ := e l
    obtain ⟨n,l',hn⟩ := ih m
    exact ⟨n+1,l', by rw [run_first,hm,hn]⟩

theorem One.halts (h : One P X i s j t) {l n}
    (a : (run P (full X) ⟨start i s,l⟩ n).cfg.tag = .halted) :
    ∃ m < n, ∃ l', (run P (full X) ⟨start j t,l'⟩ m).cfg.tag = .halted := by
  cases n with
  | zero => cases a
  | succ n =>
    obtain ⟨l',e⟩ := h l
    rw [run_first,e] at a
    exact ⟨n, Nat.lt_succ_self _, l', a⟩

theorem Walk.halts (h : Walk P X i s j t) {l n}
    (a : (run P (full X) ⟨start i s,l⟩ n).cfg.tag = .halted) :
    ∃ m ≤ n, ∃ l', (run P (full X) ⟨start j t,l'⟩ m).cfg.tag = .halted := by
  induction h generalizing l n with
  | refl => exact ⟨n,le_rfl,l,a⟩
  | next e _ ih =>
    obtain ⟨m,hm,l',b⟩ := e.halts a
    obtain ⟨k,hk,c⟩ := ih b
    exact ⟨k,hk.trans hm.le,c⟩

theorem Walk.never (h : Walk P X i s j t) (g : Never P X j t) : Never P X i s := by
  intro l n a
  obtain ⟨m,_,l',b⟩ := h.halts a
  exact g l' m b

private theorem reg_round (x : Register.Instr) :
    Register.decodeInstr (Register.encodeInstr x) = x := by
  have fst (x y) := (Pair.projections x y).1
  have snd (x y) := (Pair.projections x y).2
  have odd (n : ℕ) : (2*n+1)/2 = n := by omega
  have even (n : ℕ) : (2*n+2-2)/2 = n := by omega
  cases x with
  | halt => rfl
  | inc r i =>
    simp [Register.decodeInstr, Register.encodeInstr, odd, fst, snd, Nat.add_mod]
  | dec r i j =>
    simp [Register.decodeInstr, Register.encodeInstr, even, fst, snd, Nat.add_mod]

theorem instr_round (a : Instr) : decodeInstr (encodeInstr a) = a := by
  have fst (x y) := (Pair.projections x y).1
  have snd (x y) := (Pair.projections x y).2
  have odd (n : ℕ) : (2*n+1)/2 = n := by omega
  cases a <;> simp [decodeInstr, encodeInstr, reg_round, odd, fst, snd, Nat.add_mod]

theorem program_round (p : Program) (tag : ℕ) :
    decodeProgram (encodeProgram p tag) = p := by
  rw [decodeProgram, encodeProgram, (Pair.projections _ _).1, StringCodes.decode_code,
    List.map_map, show decodeInstr ∘ encodeInstr = id from funext instr_round, List.map_id]

theorem run_stable {a : Answers} {z : State} {n m : ℕ}
    (h : (run P a z n).cfg.tag = .halted) (le : n ≤ m) :
    run P a z m = run P a z n := by
  induction le with
  | refl => rfl
  | step _ ih => rw [run,ih]; simp [step,h]

theorem phi_of_halt {e x n : ℕ} (h : haltsAt e (full X) x n) :
    (stage e (full X) x n).cfg.regs 0 ∈ phi e X x := by
  classical
  have a : ∃ m, haltsAt e (full X) x m := ⟨n,h⟩
  have b := Nat.find_spec a
  have eq : stage e (full X) x n = stage e (full X) x (Nat.find a) :=
    run_stable b (Nat.find_min' a h)
  exact ⟨a, congrArg (fun z : State => z.cfg.regs 0) eq.symm⟩

theorem phi_of_walk {e x : ℕ} (he : decodeProgram e = P)
    (h : Walk P X 0 (Finsupp.single 0 x) j t)
    (endp : P[j]? = some (.ordinary .halt)) : t 0 ∈ phi e X x := by
  obtain ⟨n,l,hn⟩ := h.run_eq []
  have hit : stage e (full X) x (n+1) = ⟨⟨j,t,.halted⟩,l⟩ := by
    rw [stage,he,run]
    change step P (full X) (run P (full X) ⟨start 0 (Finsupp.single 0 x),[]⟩ n) = _
    rw [hn]
    simp [step, start, endp, Register.step, eraseQueries]
  have hh : haltsAt e (full X) x (n+1) := by unfold haltsAt; rw [hit]
  have v := phi_of_halt hh
  rw [hit] at v
  exact v

theorem phi_eq_of_paths {e x : ℕ} {v : Part ℕ} (he : decodeProgram e = P)
    (endp : P[j]? = some (.ordinary .halt))
    (ok : ∀ y ∈ v, ∃ t : Registers, Walk P X 0 (Finsupp.single 0 x) j t ∧ t 0 = y)
    (bad : ¬ v.Dom → Never P X 0 (Finsupp.single 0 x)) : phi e X x = v := by
  by_cases hv : v.Dom
  · obtain ⟨t,ht,eq⟩ := ok _ (Part.get_mem hv)
    exact Part.mem_right_unique (phi_of_walk he ht endp) (eq.symm ▸ Part.get_mem hv)
  apply Part.ext
  intro y
  constructor
  · rintro ⟨⟨n,hn⟩,_⟩
    unfold haltsAt stage at hn
    rw [he] at hn
    exact (bad hv [] n hn).elim
  · exact fun h => (hv (Part.dom_iff_mem.mpr ⟨y,h⟩)).elim

theorem Block.uniform {f : Family} (hf : Block f) : Uniform f := by
  obtain ⟨p,hp⟩ := hf 0
  let P : Program := p ++ [.ordinary .halt]
  refine ⟨encodeProgram P 0, fun X x => ?_⟩
  have stop : P[p.length]? = some (.ordinary .halt) := by
    unfold P
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have h := hp P 0 (placed_start p _) X (Finsupp.single 0 x) (by
    intro j hj
    simp [Finsupp.single_apply, Nat.ne_of_gt hj, Nat.ne_of_lt hj])
  rw [Finsupp.single_eq_same, Nat.zero_add] at h
  apply phi_eq_of_paths (program_round P 0) stop _ h.2
  intro y hy
  exact ⟨_,h.1 y hy,by simp⟩

end
end PC2D1.FND05.OracleBlocks
