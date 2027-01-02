import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_11
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RegisterCertificate
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.ColumnConstraints

namespace PC2D1.FND05.C02_11.Impl
open Register ColumnConstraints Dioph

private def valid (p : Program) (c : Config) : Prop :=
  match c.tag with
  | .running => True
  | .halted => p[c.pc]? = some .halt
  | .looping => p[c.pc]? = none

private theorem invariant (p : Program) (entry : ℕ) (a : Registers) (s : ℕ) :
    valid p (run p (start entry a) s) := by
  induction s with
  | zero => exact True.intro
  | succ s ih =>
    rw [run]
    generalize run p (start entry a) s = c at *
    cases h : c.tag with
    | halted | looping => simpa only [step,h] using ih
    | running =>
      cases f : p[c.pc]? with
      | none => simp [valid,step,h,f]
      | some i =>
        cases i with
        | halt | inc => simp [valid,step,h,f,start]
        | dec r i j => by_cases z : c.regs r = 0 <;> simp [valid,step,h,f,start,z]

private theorem cover (p : Program) (O : Finset ℕ) :
    ∃ R : Finset ℕ, Covers p R ∧ O ⊆ R := by
  let reg : Instr → ℕ
    | .halt => 0
    | .inc r _ | .dec r _ _ => r
  refine ⟨insert 0 (O ∪ (p.map reg).toFinset), ⟨by simp, ?_⟩, ?_⟩
  · intro i hi
    have h : reg i ∈ insert 0 (O ∪ (p.map reg).toFinset) :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨i,hi,rfl⟩)))
    cases i with
    | halt => trivial
    | inc | dec => exact h
  · exact fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)

private theorem every {α ι : Type} [Finite α] [Finite ι] {P : ι → (α → ℕ) → Prop}
    (a : ∀ i, Dioph {x | P i x}) : Dioph {x | ∀ i, P i x} :=
  finiteDioph_iff.mp (finiteInter P fun i => finiteDioph_iff.mpr (a i))

theorem prescribed : C02_11.prescribed := by
  intro p entry I O
  obtain ⟨R,hc,ho⟩ := cover p O
  let j : ↥O → ↥R := fun r => ⟨r.val,ho r.property⟩
  let A := ↥I ⊕ ↥O
  let D := A ⊕ Coord p R
  have input (r : ↥R) :
      DiophFn (fun v : D → ℕ => load I (fun i => v (.inl (.inl i))) r.val) := by
    simp only [load,Finsupp.onFinset_apply]
    by_cases h : r.val ∈ I
    · simp only [dite_eq_left h]
      exact proj_dioph _
    · simp only [dite_eq_right h]
      exact const_dioph 0
  have H : Dioph {v : D → ℕ | constraints p R entry (v ∘ Sum.inr) ∧
      (∀ r : ↥R, v (.inr (.inr (.inl r))) = load I (fun i => v (.inl (.inl i))) r.val) ∧
      ∀ r : ↥O, v (.inr (.inr (.inr (.inl (j r))))) = v (.inl (.inr r))} :=
    (reindex_dioph D Sum.inr (finiteDioph_iff.mp (polynomial p R entry hc))).inter
      ((every fun r : ↥R => eq_dioph (proj_dioph (α := D) (.inr (.inr (.inl r)))) (input r)).inter
       (every fun r : ↥O => eq_dioph (proj_dioph (α := D) (.inr (.inr (.inr (.inl (j r))))))
         (proj_dioph (α := D) (.inl (.inr r)))))
  apply finiteDioph_iff.mpr
  refine Dioph.ext (ex_dioph H) ?_
  intro x
  let a := load I (x ∘ Sum.inl)
  let c := run p (start entry a)
  constructor
  · rintro ⟨y,hy,hi,hf⟩
    let t := y (.inl 1)
    let z := fun r : ↥R => y (.inr (.inr (.inl r)))
    obtain ⟨halt,fin⟩ := (RegisterCertificate.correct p R entry t a z hc).mp
      ⟨y,hy,rfl,hi,fun _ => rfl⟩
    change p[(c t).pc]? = some .halt at halt
    have hv : valid p (c t) := invariant p entry a t
    have hs : (step p (c t)).tag = .halted ∧ (step p (c t)).regs = (c t).regs := by
      cases ht : (c t).tag with
      | running | halted => simp [step,ht,halt]
      | looping => simp [valid,ht,halt] at hv
    refine ⟨t+1,hs.1,?_⟩
    intro r
    change (step p (c t)).regs r.val = _
    rw [hs.2]
    exact (fin (j r)).trans (hf r)
  · rintro ⟨s,hs,hf⟩
    have hv : valid p (c s) := invariant p entry a s
    change (c s).tag = .halted at hs
    simp only [valid,hs] at hv
    let z := fun r : ↥R => (c s).regs r.val
    obtain ⟨y,hy,_,hi,hz⟩ := (RegisterCertificate.correct p R entry s a z hc).mpr
      ⟨hv,fun _ => rfl⟩
    exact ⟨y,hy,hi,fun r => (hz (j r)).trans (hf r)⟩

theorem halting : C02_11.halting := by
  intro p entry I
  apply finiteDioph_iff.mpr
  refine Dioph.ext (finiteDioph_iff.mp (eliminate (prescribed p entry I ∅))) ?_
  intro x
  constructor
  · rintro ⟨_,s,h,_⟩
    exact ⟨s,h⟩
  · rintro ⟨s,h⟩
    exact ⟨fun _ => 0,s,h,fun r => False.elim (Finset.notMem_empty r.val r.property)⟩

end PC2D1.FND05.C02_11.Impl
