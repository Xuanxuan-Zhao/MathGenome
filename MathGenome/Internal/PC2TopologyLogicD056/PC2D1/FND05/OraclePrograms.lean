import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OraclePrograms
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OracleBlocks
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OracleRuns
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_06

namespace PC2D1.FND05.OraclePrograms
open Oracle OracleBlocks FND04 PairData Pair StringCodes
noncomputable section

theorem universal : Spec.universal := by
  obtain ⟨u,hu⟩ := interpreter
  exact ⟨u,fun e X x => by simp [hu]⟩

theorem specialization : Spec.specialization := by
  have hp := pairT_pr.comp (fstT_pr.comp fstT_pr)
    (pairT_pr.comp (sndT_pr.comp fstT_pr) sndT_pr)
  obtain ⟨k,hk,h⟩ := ((Generated.pr _ hp).bind generatedInterpreter).uniform.parameters
  exact ⟨fun e a => k (pairT e a), hk.comp₂ pairT_pr, (hk.comp₂ pairT_pr).to_comp,
    fun e a X x => by simp [h]⟩

theorem padding : Spec.padding := by
  obtain ⟨a,b,c,_⟩ := C01_06.paddingProperties
  refine ⟨a,b,c,?_⟩
  intro e b X
  funext x
  apply Part.ext
  intro y
  simp only [phi,mem_eval_iff,bounded_iff,haltsAt,stage,decodeProgram,C01_06.padding,Machine.left]

theorem strictComposition : Spec.strictComposition := by
  have first := (Generated.pr _ (pairT_pr.comp (fstT_pr.comp fstT_pr) sndT_pr)).bind
    generatedInterpreter
  have second := Generated.pr _ (sndT_pr.comp fstT_pr)
  obtain ⟨k,hk,h⟩ := ((second.pair first).bind generatedInterpreter).uniform.parameters
  refine ⟨fun e d => k (pairT e d), hk.comp₂ pairT_pr, ?_⟩
  intro e d X x
  rw [h]
  simp only [Part.bind_some,Machine.left,Machine.right]
  apply Part.ext
  intro y
  simp [Part.mem_bind_iff]

theorem substitution : Spec.substitution := OracleBlocks.substitution

theorem closure : Spec.closure :=
  ⟨basic,composition,recursion,minimization⟩

private theorem embedRun (p : Register.Program) (a : Answers) (x s : ℕ) :
    run (embed p) a (initial x) s = ⟨Register.run p (Register.initial x) s, []⟩ := by
  have erase : eraseQueries (embed p) = p := by
    simp [eraseQueries,embed,Function.comp_def]
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [run,ih,Register.run]
    generalize Register.run p (Register.initial x) s = c
    cases c with
    | mk i r t =>
      cases t
      · rw [step,erase]
        cases h : p[i]? <;> simp [embed,h]
      · rfl
      · rfl

private theorem embedEval (e u : ℕ) (he : decodeProgram u = embed (Register.decodeProgram e)) :
    ∀ a x, eval u a x = Register.phi e x := by
  intro a x
  classical
  have ht : (fun s => (stage u a x s).cfg) =
      Register.run (Register.decodeProgram e) (Register.initial x) := by
    funext s
    simp only [stage,he,embedRun]
  have iffH (s) : haltsAt u a x s ↔ Register.haltsAt (Register.decodeProgram e) (Register.initial x) s := by
    unfold haltsAt Register.haltsAt
    rw [show (stage u a x s).cfg = _ from congrFun ht s]
  apply Part.ext' (exists_congr iffH)
  intro h g
  change (stage u a x (Nat.find (show ∃ s, haltsAt u a x s from h))).cfg.regs 0 =
    (Register.run (Register.decodeProgram e) (Register.initial x) (Nat.find (show ∃ s, Register.haltsAt (Register.decodeProgram e) (Register.initial x) s from g))).regs 0
  have hn := Nat.find_congr' (hp := (show ∃ s, haltsAt u a x s from h))
    (hq := (show ∃ s, Register.haltsAt (Register.decodeProgram e) (Register.initial x) s from g))
    (fun {i} => iffH i)
  rw [hn]
  exact congrArg (fun c : Register.Config => c.regs 0) (congrFun ht _)

theorem ordinary : Spec.ordinary := by
  let k := fun e => pairT (code ((decode (fstT e)).map (fun n => 2*n))) 0
  have hp : Primrec k := pairT_pr.comp (code_pr.comp
    (Primrec.list_map (decode_pr.comp fstT_pr)
      (Primrec.nat_mul.comp (.const 2) Primrec.snd).to₂)) (.const 0)
  refine ⟨k,hp,?_⟩
  intro e
  have he : decodeProgram (k e) = embed (Register.decodeProgram e) := by
    simp [k,decodeProgram,Register.decodeProgram,embed,Function.comp_def,decodeInstr]
  exact ⟨he,embedEval e _ he⟩

private def bits (X : Set ℕ) (n : ℕ) := (List.range n).map (characteristic X)

private def word (v : ℕ) : Prefix := (decode v).map (fun n => decide (n = 1))

private theorem wordPR : Primrec word :=
  Primrec.list_map decode_pr ((Primrec.eq.comp Primrec.snd (.const 1)).decide).to₂

private theorem readBits (X : Set ℕ) (n i : ℕ) :
    finite (word (code (bits X n))) i = if i < n then full X i else none := by
  by_cases h : i < n
  · simp [finite,word,bits,h,characteristic,full]
  · simp [finite,word,bits,h]

private theorem getBits : Generated (fun X z => Part.some (code (bits X (sndT z)))) := by
  have queryBit := (Generated.pr _ (fstT_pr.comp sndT_pr)).bind Generated.ask
  have keep := Generated.pr _ (sndT_pr.comp sndT_pr)
  have single : Primrec (fun n : ℕ => code [n]) := cons_pr.comp .id (.const 0)
  have step := (keep.pair queryBit).bind (.pr _ (concat_pr.comp fstT_pr (single.comp sndT_pr)))
  have it := generatedIteration _ _ (Generated.pr _ (Primrec.const 0)) step
  convert it using 1
  funext X z
  generalize sndT z = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteration,← ih]
    simp [bits,concat,List.range_succ]

-- z = ((e,x), ((i,y),(s,n))). Check a finite computation in s steps using n bits.
private def test (z v : ℕ) : ℕ :=
  if phiPrefixStage (fstT (fstT z)) (word v)
      (pairT (sndT (fstT z)) (fstT (fstT (sndT z)))) (fstT (sndT (sndT z))) =
      some (sndT (fstT (sndT z))) then 0 else 1

private theorem testPR : Primrec₂ test := by
  have dataPR : Primrec (fun p : ℕ × ℕ => fstT p.1) := fstT_pr.comp .fst
  have j : Primrec (fun p : ℕ × ℕ => sndT p.1) := sndT_pr.comp .fst
  have pos := pairT_pr.comp (sndT_pr.comp dataPR) (fstT_pr.comp (fstT_pr.comp j))
  have sim := Oracle.primitive.1.comp ((fstT_pr.comp dataPR).pair
    ((wordPR.comp .snd).pair (pos.pair (fstT_pr.comp (sndT_pr.comp j)))))
  exact Primrec.ite (Primrec.eq.comp sim (Primrec.option_some.comp
    (sndT_pr.comp (fstT_pr.comp j)))) (.const 0) (.const 1)

private def checkRun (X : Set ℕ) (z : ℕ) :=
  test z (code (bits X (sndT (sndT (sndT z)))))

private theorem checkGen : Generated (fun X z => Part.some (checkRun X z)) := by
  have read := (Generated.pr _ (sndT_pr.comp sndT_pr)).bind getBits
  simpa only [Part.bind_some,Part.map_some,Machine.left,Machine.right,checkRun,id_eq] using
    ((Generated.pr _ Primrec.id).pair read).bind (.pr _ (testPR.comp fstT_pr sndT_pr))

private theorem checked (X : Set ℕ) (e x j : ℕ) :
    checkRun X (pairT (pairT e x) j) = 0 ↔
    bounded e (finite (word (code (bits X (sndT (sndT j))))))
      (pairT x (fstT (fstT j))) (fstT (sndT j)) = some (sndT (fstT j)) := by
  simp [checkRun,test,phiPrefixStage]

private theorem sound (X : Set ℕ) (e x j : ℕ)
    (h : checkRun X (pairT (pairT e x) j) = 0) :
    sndT (fstT j) ∈ phi e X (pairT x (fstT (fstT j))) := by
  have ht := (checked X e x j).mp h
  obtain ⟨hh,_⟩ := (bounded_iff _ _ _ _ _).mp ht
  have ha := stage_agrees (e := e) (a := finite (word (code (bits X (sndT (sndT j))))))
    (x := pairT x (fstT (fstT j))) (s := fstT (sndT j))
  have eq := replay_halt _ _ (full X) _ _ hh (by
    intro q hq
    have hbit := ha q hq
    rw [readBits] at hbit
    split at hbit
    · exact hbit
    · contradiction)
  apply (mem_eval_iff _ _ _ _).mpr
  refine ⟨fstT (sndT j),?_⟩
  unfold bounded at ht ⊢
  rw [← eq]
  exact ht

private theorem complete (X : Set ℕ) (e x i y : ℕ)
    (h : y ∈ phi e X (pairT x i)) :
    ∃ j, checkRun X (pairT (pairT e x) j) = 0 := by
  obtain ⟨s,hs⟩ := (mem_eval_iff _ _ _ _).mp h
  have hh := ((bounded_iff _ _ _ _ _).mp hs).1
  let n := use (stage e (full X) (pairT x i) s).log
  have eq := (persistence e _ (finite (word (code (bits X n)))) _ _ hh (by
    intro r hr
    rw [readBits,if_pos hr])).1
  refine ⟨pairT (pairT i y) (pairT s n), (checked _ _ _ _).mpr ?_⟩
  simp only [Machine.left,Machine.right]
  unfold bounded at hs ⊢
  rw [← eq]
  exact hs

theorem dovetail : Spec.dovetail := by
  have race := generatedSearch _ checkGen
  obtain ⟨k,hk,h⟩ := (race.bind (.pr _ fstT_pr)).uniform.parameters
  refine ⟨k,hk,?_⟩
  intro e X x
  rw [h]
  have valid : ∀ z ∈ (search (fun Y u => Part.some (checkRun Y u)) X (pairT e x)).bind
      (fun j => Part.some (fstT j)), sndT z ∈ phi e X (pairT x (fstT z)) := by
    intro z hz
    obtain ⟨j,hj,hz⟩ := Part.mem_bind_iff.mp hz
    have ht := (Nat.mem_rfind.mp hj).1
    have hc : checkRun X (pairT (pairT e x) j) = 0 := by simpa using ht
    have he : z = fstT j := by simpa using hz
    rw [he]
    exact sound X e x j hc
  refine ⟨⟨?_,?_⟩,valid⟩
  · intro hd
    obtain ⟨z,hz⟩ := Part.dom_iff_mem.mp hd
    exact ⟨fstT z,Part.dom_iff_mem.mpr ⟨_,valid z hz⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hi
    obtain ⟨j,hj⟩ := complete X e x i y hy
    have hd : (search (fun Y u => Part.some (checkRun Y u)) X (pairT e x)).Dom := by
      apply Nat.rfind_dom.mpr
      exact ⟨j,by simp [hj],fun {_} _ => trivial⟩
    obtain ⟨m,hm⟩ := Part.dom_iff_mem.mp hd
    exact Part.dom_iff_mem.mpr ⟨fstT m,Part.mem_bind_iff.mpr ⟨m,hm,Part.mem_some _⟩⟩

end
end PC2D1.FND05.OraclePrograms
