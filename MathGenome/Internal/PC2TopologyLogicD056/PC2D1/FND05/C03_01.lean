import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OracleRuns
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OraclePrograms

namespace PC2D1.FND05.C03_01
open Oracle OraclePrograms

theorem simulation : Expected.simulation :=
  ⟨correspondence, uniform, primitive, exactness⟩

theorem programs : Expected.programs :=
  ⟨universal, specialization, padding, strictComposition, substitution, ordinary⟩

theorem useBound : Expected.useBound := by
  intro l u
  constructor
  · intro h q hq
    exact lt_of_lt_of_le (lt_use hq) h
  · induction l with
    | nil => exact fun _ => Nat.zero_le _
    | cons q l ih =>
      obtain ⟨n,b⟩ := q
      intro h
      rw [use]
      exact max_le (Nat.succ_le_of_lt (h (n,b) List.mem_cons_self))
        (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

theorem stability : Expected.stability := by
  intro e a b x y u hy hu hagree
  obtain ⟨z,hz,he⟩ := (Part.mem_map_iff _).mp hu
  obtain ⟨s,hs,rfl⟩ := (mem_finish_iff ..).mp hz
  have hp := persistence e a b x s hs (fun i hi => hagree i (he ▸ hi))
  rw [← hp.2.2.1, ← hp.2.2.2]
  exact ⟨hy,hu⟩

theorem finiteOracleComputations : Expected.finiteOracleComputations :=
  ⟨simulation, programs, useBound, persistence, stability, chain⟩

open OracleBlocks FND04 PairData Pair StringCodes
open private bits word wordPR readBits getBits from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OraclePrograms

private theorem ordinaryBound (p : Register.Program) (c : Register.Config) (m : ℕ)
    (h : ∀ i, c.regs i ≤ m) (i : ℕ) : (Register.step p c).regs i ≤ m + 1 := by
  unfold Register.step
  split <;> try exact Nat.le_succ_of_le (h i)
  split <;> try exact Nat.le_succ_of_le (h i)
  · simp only [Register.start, Finsupp.update_apply]
    split
    · exact Nat.succ_le_succ (h _)
    · exact Nat.le_succ_of_le (h i)
  · split
    · exact Nat.le_succ_of_le (h i)
    · simp only [Register.start, Finsupp.update_apply]
      split
      · exact Nat.le_succ_of_le (le_trans (Nat.sub_le _ _) (h _))
      · exact Nat.le_succ_of_le (h i)

private theorem registerBound (p : Program) (a : Answers) (x t : ℕ) :
    ∀ i, (run p a (initial x) t).cfg.regs i ≤ x + t := by
  induction t with
  | zero =>
    intro i
    simp only [run, initial, Register.initial, Register.start, Finsupp.single_apply, Nat.add_zero]
    split <;> simp
  | succ t ih =>
    intro i
    rw [run]
    unfold step
    dsimp only
    split <;> try exact Nat.le_succ_of_le (ih i)
    split
    · split <;> exact Nat.le_succ_of_le (ih i)
    · exact ordinaryBound _ _ _ ih i

private theorem sameRun (p : Program) (a b : Answers) (x t : ℕ)
    (h : ∀ i, i ≤ x + t → a i = b i) :
    run p a (initial x) t = run p b (initial x) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, run, ← ih (fun i hi => h i (Nat.le_succ_of_le hi))]
    unfold step
    dsimp only
    split <;> try rfl
    split
    · next r j k he =>
        rw [h _ (Nat.le_succ_of_le (registerBound p a x t r))]
    · rfl

private noncomputable def report (z v : ℕ) : ℕ :=
  Option.casesOn (phiPrefixStage (fstT z) (word v) (fstT (sndT z)) (sndT (sndT z))) 0 Nat.succ

private theorem reportPR : Primrec₂ report := by
  have d : Primrec (fun p : ℕ × ℕ => sndT p.1) := sndT_pr.comp .fst
  have sim := Oracle.primitive.1.comp ((fstT_pr.comp .fst).pair
    ((wordPR.comp .snd).pair ((fstT_pr.comp d).pair (sndT_pr.comp d))))
  exact Primrec.option_casesOn sim (.const 0) (Primrec.succ.comp Primrec.snd).to₂

theorem boundedSimulator : Expected.boundedSimulator := by
  have size := Primrec.succ.comp (Primrec.nat_add.comp (fstT_pr.comp sndT_pr)
    (sndT_pr.comp sndT_pr))
  have read := (Generated.pr _ (pairT_pr.comp (.const 0) size)).bind getBits
  obtain ⟨b,hb⟩ := (((Generated.pr _ Primrec.id).pair read).bind
    (.pr _ (reportPR.comp fstT_pr sndT_pr))).uniform
  refine ⟨b, fun X e x s => ?_⟩
  have eq := sameRun (decodeProgram e) (finite (word (code (bits X (x+s+1)))))
    (full X) x s (fun i hi => by rw [readBits, ite_eq_left (Nat.lt_succ_of_le hi)])
  rw [hb]
  simp only [Part.bind_some, Part.map_some, Machine.left, Machine.right, id_eq, report,
    phiPrefixStage, phiStage, bounded, stage, eq]
  rfl

theorem fullFiniteOracleComputations : Expected.fullFiniteOracleComputations :=
  ⟨boundedSimulator, finiteOracleComputations⟩

end PC2D1.FND05.C03_01
