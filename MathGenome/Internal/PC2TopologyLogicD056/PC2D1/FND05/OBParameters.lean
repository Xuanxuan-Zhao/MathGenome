import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OBParameters
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OBCore
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RegisterMacros
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_01

namespace PC2D1.FND05.OracleBlocks
open Oracle FND04 FND04.PairData
open Register (Registers start)
noncomputable section
namespace Parameters

private def input (x : ℕ) : Registers := Finsupp.single 0 x
private def loaded (x d : ℕ) := (input x).update 1 d

open Register.Macros in
private theorem packer : ∃ b : Register.Program, ∀ x d,
    Executes b (loaded x d) (input (pairT d x)) := by
  let g := fun v : Fin 2 → ℕ => pairT (v 1) (v 0)
  have hg : Primrec g := Pair.pairT_pr.comp (Primrec.fin_app.comp .id (.const 1))
    (Primrec.fin_app.comp .id (.const 0))
  obtain ⟨b,hb⟩ := prMacro g hg (fun i => i.val) 2 (fun i => i.isLt)
  refine ⟨Register.Macros.seq b (Register.Macros.seq (clear 1)
    (Register.Macros.seq (clear 0) (move 2 0))), ?_⟩
  intro x d
  have h := hb (loaded x d) (by
    intro j hj
    simp [loaded, input, Finsupp.coe_update, Finsupp.single_apply,
      show j ≠ 1 by omega, show 0 ≠ j by omega])
  have e := composition h (composition (clearing _ 1)
    (composition (clearing _ 0) (moving _ 2 0 (by decide))))
  convert e using 1
  ext j
  by_cases hj : j = 0
  · subst j
    simp [g, loaded, input, Finsupp.coe_update]
  by_cases h1 : j = 1
  · subst j
    simp [input, Finsupp.coe_update]
  by_cases h2 : j = 2
  · subst j
    simp [input, Finsupp.coe_update]
  simp [loaded, input, Finsupp.coe_update, hj, h1, h2]

private def jumpTo (j : ℕ) : Instr := .ordinary (.dec 3 j j)

private def front (q : Program) : Program :=
  [jumpTo (1 + q.length)] ++ q.map (shift 1)

private def specialize (q : Program) (d : ℕ) : Program :=
  front q ++ (embed (Register.Macros.load 1 d)).map (shift (front q).length) ++ [jumpTo 1]

private theorem codePR (q : Program) :
    Primrec (fun d => encodeProgram (specialize q d) 0) := by
  have h : Primrec₂ (fun (_ : ℕ) (i : ℕ) =>
      encodeInstr (.ordinary (.inc 1 ((front q).length + (i+1))))) :=
    (Primrec.nat_mul.comp (.const 2) (Register.Macros.inc_pr (.const 1)
      (Primrec.nat_add.comp (.const (front q).length) (Primrec.succ.comp .snd)))).to₂
  have m := Primrec.list_map Primrec.list_range h
  have a := Primrec.list_append.comp (.const ((front q).map encodeInstr)) m
  have b := Primrec.list_append.comp a (.const [encodeInstr (jumpTo 1)])
  apply (Pair.pairT_pr.comp (StringCodes.code_pr.comp b) (.const 0)).of_eq
  intro d
  simp [encodeProgram, specialize, embed, Register.Macros.load, Function.comp_def,
    shift, Register.Macros.shift]

private theorem jumpWalk {P : Program} {i j : ℕ} {s : Registers}
    (h : P[i]? = some (jumpTo j)) (hs : s 3 = 0) (X : Set ℕ) :
    Walk P X i s j s :=
  One.walk (ordinaryStep (op := .dec 3 j j) h (by simp [Register.step, start, hs]) X)

private theorem enter (q : Program) (d x : ℕ) (X : Set ℕ) :
    Placed (specialize q d) 1 q ∧
    Walk (specialize q d) X 0 (input x) 1 (loaded x d) := by
  let a := front q
  let b := Register.Macros.load 1 d
  let c := (embed b).map (shift a.length)
  constructor
  · simpa only [specialize, front, List.append_assoc, List.length_cons, List.length_nil,
      Nat.zero_add, c, a, b] using
      placement [jumpTo (1 + q.length)] q (c ++ [jumpTo 1])
  have first : (specialize q d)[0]? = some (jumpTo a.length) := by
    simp [specialize, a, front, Nat.add_comm]
  have last : (specialize q d)[a.length + b.length]? = some (jumpTo 1) := by
    change (a ++ c ++ [jumpTo 1])[a.length + b.length]? = _
    have len : (a ++ c).length = a.length + b.length := by simp [c, embed]
    rw [List.getElem?_append_right len.le, len, Nat.sub_self]
    rfl
  have h := liftExec (Register.Macros.loading (input x) 1 d)
    (placement a (embed b) [jumpTo 1]) X
  have z : input x 1 = 0 := by simp [input]
  rw [z, Nat.zero_add] at h
  exact (jumpWalk first (by simp [input]) X).trans
    (h.trans (jumpWalk last (by simp [loaded, input, Finsupp.coe_update]) X))

end Parameters

open Parameters in
theorem blockParameters : ∀ f : Family, Block f → ∃ k : ℕ → ℕ, Primrec k ∧
    ∀ d X x, phi (k d) X x = f X (pairT d x) := by
  intro f hf
  obtain ⟨p,hp⟩ := hf 0
  obtain ⟨b,hb⟩ := packer
  let q := seq (embed b) (seq p [.ordinary .halt])
  refine ⟨fun d => encodeProgram (specialize q d) 0, codePR q, ?_⟩
  intro d X x
  obtain ⟨hq,w⟩ := enter q d x X
  obtain ⟨hl,hr⟩ := Placed.seq hq
  obtain ⟨hm,he⟩ := hr.seq
  have stop := he.singleton
  rw [show shift _ (.ordinary .halt) = .ordinary .halt from rfl] at stop
  have walk := liftExec (hb x d) hl X
  have len : (embed b).length = b.length := by simp [embed]
  rw [len] at hm stop
  have path := w.trans walk
  have h := hp _ _ hm X (input (pairT d x)) (by
    intro j hj
    simp [input, Finsupp.single_apply, Nat.ne_of_lt hj])
  rw [show input (pairT d x) 0 = pairT d x by simp [input]] at h
  apply phi_eq_of_paths (program_round _ 0) stop _ (fun hn => path.never (h.2 hn))
  intro y hy
  exact ⟨_, path.trans (h.1 y hy), by simp⟩

end
end PC2D1.FND05.OracleBlocks
