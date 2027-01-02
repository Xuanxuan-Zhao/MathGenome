import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D04_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ModalFO
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ModalMatch

namespace PC2D1.FND04.D04_06
open Modal World
universe u v

theorem translation : Expected.translation.{u,v} := ModalFO.truth
theorem invariant : Expected.invariant.{u,v} := @Model.Bisimulation.agree
theorem converse : Expected.converse.{u,v} := Model.generated_agree_bisimulation

variable {b c : Bool} {k : ℕ} {x : World b} {y : World c}

private inductive Similar (k : ℕ) : World b → World c → Prop where
  | roots : Similar k root root
  | same (i j n : ℕ) : Similar k (finite i n) (finite j n)
  | long {a d} : Long k a → Long k d → Similar k a d

private theorem Similar.symm (s : Similar k x y) : Similar k y x := by
  cases s with
  | roots => exact .roots
  | same i j n => exact .same j i n
  | long a d => exact .long d a

private theorem advance (h : Long (k+1) x) : ∃ z, Edge x z ∧ Long k z := by
  cases x with
  | root => contradiction
  | finite i n =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero k h)
    | succ n => exact ⟨_, .step i n, Nat.le_of_succ_le_succ h⟩
  | infinite e i => exact ⟨_, .next e i, trivial⟩

private theorem forth (s : Similar (k+1) x y) {z} (e : Edge x z) :
    ∃ w, Edge y w ∧ Similar k z w := by
  cases s with
  | roots =>
    cases e with
    | start n => exact ⟨_, .start n, .same 0 0 n⟩
    | extra h => exact ⟨_, .start k, .long trivial (Nat.le_refl _)⟩
  | same i j n =>
    cases e with
    | step _ m => exact ⟨_, .step j m, .same _ _ m⟩
  | long hx hy =>
    obtain ⟨w, ew, hw⟩ := advance hy
    refine ⟨w, ew, .long ?_ hw⟩
    cases e with
    | start | extra => contradiction
    | step => exact Nat.le_of_succ_le_succ hx
    | next => trivial

private theorem transfer (A : Formula) (s : Similar k x y) (h : A.depth ≤ k) :
    (chains b).Sat x A ↔ (chains c).Sat y A := by
  induction A generalizing k x y with
  | atom p => simp only [Model.Sat]; exact Iff.rfl
  | bot | top => simp only [Model.Sat]
  | neg A ih =>
    rw [Formula.depth] at h
    simp only [Model.Sat, ih s h]
  | conj A B ia ib | disj A B ia ib | imp A B ia ib | iff A B ia ib =>
    rw [Formula.depth, max_le_iff] at h
    simp only [Model.Sat, ia s h.1, ib s h.2]
  | box A ih =>
    rw [Formula.depth] at h
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ k =>
      have ha := Nat.le_of_succ_le_succ h
      simp only [Model.Sat]
      constructor
      · intro hx w ew
        obtain ⟨z, ez, sw⟩ := forth s.symm ew
        exact (ih sw.symm ha).mp (hx z ez)
      · intro hy z ez
        obtain ⟨w, ew, sz⟩ := forth s ez
        exact (ih sz ha).mpr (hy w ew)

theorem depthAgreement : Expected.depthAgreement := by
  intro b c k x y hx hy A h
  exact transfer A (.long hx hy) h

theorem rootAgreement : Expected.rootAgreement := by
  intro A
  exact transfer A .roots (Nat.le_refl _)

private theorem impossibleBack (Z : World false → World true → Prop)
    (back : ∀ a d, Z a d → ∀ w, Edge d w → ∃ z, Edge a z ∧ Z z w) :
    ¬ Z root root := by
  have stop : ∀ n i j, ¬ Z (finite i n) (infinite rfl j) := by
    intro n
    induction n with
    | zero =>
      intro i j h
      obtain ⟨z, ez, _⟩ := back _ _ h _ (.next rfl j)
      cases ez
    | succ n ih =>
      intro i j h
      obtain ⟨z, ez, hz⟩ := back _ _ h _ (.next rfl j)
      cases ez
      exact ih _ _ hz
  intro h
  obtain ⟨z, ez, hz⟩ := back _ _ h _ (.extra rfl)
  cases ez with
  | start n => exact stop n 0 0 hz
  | extra e => cases e

theorem noMatch : Expected.noMatch := by
  intro Z h
  exact impossibleBack Z (fun a d ha => (h a d ha).2.2)

theorem counterexample : Expected.counterexample := by
  have agree : Model.Agree Set.univ (rooted false) (rooted true)
      (origin false) (origin true) := by
    intro A _
    exact (Model.generated_sat (chains false) root (origin false) A).trans
      ((rootAgreement A).trans (Model.generated_sat (chains true) root (origin true) A).symm)
  refine ⟨agree, ?_⟩
  intro bis
  let Z : World false → World true → Prop := fun a d =>
    ∃ (ha : a ∈ (chains false).reachable root) (hd : d ∈ (chains true).reachable root),
      Model.Agree Set.univ (rooted false) (rooted true) ⟨a, ha⟩ ⟨d, hd⟩
  refine impossibleBack Z ?_ ⟨.refl, .refl, agree⟩
  rintro a d ⟨ha, hd, ad⟩ w ew
  have hw : w ∈ (chains true).reachable root := Relation.ReflTransGen.tail hd ew
  obtain ⟨⟨z, hz⟩, ez, zw⟩ := (bis ⟨a, ha⟩ ⟨d, hd⟩ ad).2.2 ⟨w, hw⟩ ew
  exact ⟨z, ez, hz, hw, zw⟩

end PC2D1.FND04.D04_06
