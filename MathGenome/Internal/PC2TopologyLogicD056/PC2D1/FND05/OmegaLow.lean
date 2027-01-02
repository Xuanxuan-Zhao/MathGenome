import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OmegaLow
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D01_03

namespace PC2D1.FND05.OmegaLow
open Oracle BinaryTrees SequenceTrees OmegaIdeal
noncomputable section

private def Decides (U : Set ℕ) (e : ℕ) (T : BitTree) : Prop :=
  IsInfinite T ∧ computes e U (Oracle.characteristic (code '' T.val))

private theorem uniqueTree {U e T R} (h : Decides U e T) (k : Decides U e R) :
    T = R := by
  apply Subtype.ext
  apply Set.image_injective.mpr code_injective
  ext n
  have one (A : Set ℕ) : Oracle.characteristic A n = 1 ↔ n ∈ A := by
    simp [Oracle.characteristic, bit]
  rw [← one, ← one, Part.mem_unique (h.2 n) (k.2 n)]

private theorem advance (X U : Set ℕ) (e : ℕ) :
    ∃ Y, turingLE X Y ∧ turingEquiv (jump Y) (jump X) ∧
      (turingLE U X →
        (∀ T, Decides U e T → ∃ P, IsPath T P ∧ Y = join X (asSet P)) ∧
        ((¬ ∃ T, Decides U e T) → Y = X)) := by
  by_cases h : turingLE U X ∧ ∃ T, Decides U e T
  · obtain ⟨le, T, ht⟩ := h
    obtain ⟨i, hi⟩ := turingLE.trans (A := code '' T.val) ⟨e, ht.2⟩ le
    obtain ⟨_, _, basis⟩ := D01_03.relativeLowBasis
    obtain ⟨P, hp, _, eq⟩ := basis X T i ht.1 hi
    refine ⟨join X (asSet P), leJoinLeft .., ⟨?_, D01_03.jumpMono (leJoinLeft ..)⟩,
      fun _ => ⟨?_, fun hn => (hn ⟨T,ht⟩).elim⟩⟩
    · exact (D01_03.jumpMono (joinLE (leJoinRight ..) (leJoinLeft ..))).trans eq.1
    · intro R hr
      rw [uniqueTree hr ht]
      exact ⟨P,hp,rfl⟩
  · exact ⟨X, turingLE.refl _, ⟨turingLE.refl _, turingLE.refl _⟩,
      fun le => ⟨fun T ht => (h ⟨le,T,ht⟩).elim, fun _ => rfl⟩⟩

private def chain : ℕ → Set ℕ
  | 0 => ∅
  | s+1 => (advance (chain s) (chain (Nat.unpair s).1) (Nat.unpair s).2).choose
termination_by n => n
decreasing_by
  all_goals have := Nat.unpair_left_le s; omega

private theorem step (s : ℕ) :
    turingLE (chain s) (chain (s+1)) ∧
    turingEquiv (jump (chain (s+1))) (jump (chain s)) := by
  rw [chain.eq_2 s]
  exact ⟨(advance (chain s) (chain (Nat.unpair s).1) (Nat.unpair s).2).choose_spec.1, (advance (chain s) (chain (Nat.unpair s).1) (Nat.unpair s).2).choose_spec.2.1⟩

private theorem increasing (i s : ℕ) (h : i ≤ s) : turingLE (chain i) (chain s) := by
  induction h with
  | refl => exact turingLE.refl _
  | step _ ih => exact ih.trans (step _).1

private theorem low (s : ℕ) : turingEquiv (jump (chain s)) (jump ∅) := by
  induction s with
  | zero => rw [chain]; exact ⟨turingLE.refl _, turingLE.refl _⟩
  | succ s ih => exact ⟨(step s).2.1.trans ih.1, ih.2.trans (step s).2.2⟩

private theorem scheduled (s i e : ℕ) (hs : Nat.unpair s = (i,e)) :
    i ≤ s ∧
    (∀ T, Decides (chain i) e T →
      ∃ P, IsPath T P ∧ chain (s+1) = join (chain s) (asSet P)) ∧
    ((¬ ∃ T, Decides (chain i) e T) → chain (s+1) = chain s) := by
  have hi : i ≤ s := by simpa [hs] using Nat.unpair_left_le s
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show ((Nat.unpair s).1, (Nat.unpair s).2) = (i,e) from hs)
  rw [chain.eq_2 s]
  exact ⟨hi, (advance (chain s) (chain (Nat.unpair s).1) (Nat.unpair s).2).choose_spec.2.2 (increasing _ s hi)⟩

private def family : Set (Set ℕ) := {X | ∃ i, turingLE X (chain i)}

private theorem ideal : Ideal family := by
  refine ⟨⟨chain 0, 0, turingLE.refl _⟩, ?_, ?_⟩
  · rintro X ⟨i,hi⟩ Y hy
    exact ⟨i, hy.trans hi⟩
  · rintro X ⟨i,hi⟩ Y ⟨j,hj⟩
    exact ⟨max i j, joinLE (hi.trans (increasing _ _ (le_max_left ..)))
      (hj.trans (increasing _ _ (le_max_right ..)))⟩

private theorem paths : Paths family := by
  rintro T ⟨i,e,he⟩ ht
  obtain ⟨P,hp,hnext⟩ := (scheduled _ i e (Nat.unpair_pair i e)).2.1 T ⟨ht,he⟩
  exact ⟨P, ⟨Nat.pair i e + 1, by rw [hnext]; exact leJoinRight ..⟩, hp⟩

private theorem omission : jump ∅ ∉ family := by
  rintro ⟨i,hi⟩
  exact C03_02.jumpNotBelow (jump ∅) ((D01_03.jumpMono hi).trans (low i).1)

theorem construction : Expected.construction := by
  refine ⟨chain, by rw [chain], increasing, low, ?_, ideal, paths, omission⟩
  intro s i e hs
  obtain ⟨hi, yes, no⟩ := scheduled s i e hs
  refine ⟨hi, ?_, no⟩
  intro T ht he
  obtain ⟨P,hp,hnext⟩ := yes T ⟨ht,he⟩
  exact ⟨P,hp,hnext,(step s).2⟩

theorem lowIdeal : Expected.lowIdeal := by
  refine ⟨family, ideal, paths, omission, fun h => omission (h ∅ ?_)⟩
  exact ⟨0, by rw [chain]; exact turingLE.refl _⟩

end
end PC2D1.FND05.OmegaLow
