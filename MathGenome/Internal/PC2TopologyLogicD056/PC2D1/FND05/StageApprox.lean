import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.StageApprox
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_01

namespace PC2D1.FND05.StageApprox
open Oracle Enumeration

variable {S : ℕ → Set ℕ} {A B : Set ℕ}

theorem Presentation.mem (h : Presentation S A) (i : ℕ) :
    i ∈ A ↔ ∃ s, i ∈ S s := by
  rw [h.2.2.2, Set.mem_iUnion]

theorem enumerableUnion : Expected.enumerableUnion := by
  intro S A h
  let f := fun n : ℕ => cond (bit (S n.unpair.1) n.unpair.2) (n.unpair.2 + 1) 0
  apply (C02_01.presentations A).2.2.1.mpr
  refine ⟨f, Computable.cond (h.1.comp (Computable.fst.comp Computable.unpair)
    (Computable.snd.comp Computable.unpair))
    (Computable.succ.comp (Computable.snd.comp Computable.unpair)) (.const 0), ?_⟩
  ext i
  rw [h.mem]
  constructor
  · rintro ⟨n, hn⟩
    by_cases hi : n.unpair.2 ∈ S n.unpair.1
    · have he : n.unpair.2 = i := by simpa [f, bit, hi] using hn
      exact ⟨n.unpair.1, he ▸ hi⟩
    · simp [f, bit, hi] at hn
  · rintro ⟨s, hi⟩
    exact ⟨Nat.pair s i, by simp [f, bit, hi]⟩

theorem settles : Expected.settles := by
  intro S A h u
  have single (i : ℕ) : ∃ n : ℕ, ∀ s ≥ n, (i ∈ S s ↔ i ∈ A) := by
    by_cases hi : i ∈ A
    · obtain ⟨n, hn⟩ := (h.mem i).mp hi
      exact ⟨n, fun _ hs => ⟨fun _ => hi, fun _ => h.2.2.1 hs hn⟩⟩
    · exact ⟨0, fun s _ => ⟨fun hs => (h.mem i).mpr ⟨s,hs⟩, fun ha => (hi ha).elim⟩⟩
  induction u with
  | zero => exact ⟨0, fun _ _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ u ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := single u
    refine ⟨max n m, ?_⟩
    intro s hs i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · exact hm s (le_trans (le_max_right _ _) hs)
    · exact hn s (le_trans (le_max_left _ _) hs) i hl

variable {e x s y u : ℕ}

theorem Seen.converges (h : Seen A e x s y u) :
    y ∈ phi e A x ∧ u ∈ runUse e (full A) x := by
  refine ⟨(mem_eval_iff ..).mpr ⟨s,h.1⟩, (Part.mem_map_iff _).mpr
    ⟨stage e (full A) x s, (mem_finish_iff ..).mpr ⟨s,?_,rfl⟩,h.2⟩⟩
  exact ((bounded_iff ..).mp h.1).1

theorem Seen.transfer (h : Seen A e x s y u)
    (ha : ∀ i < u, i ∈ A ↔ i ∈ B) {t : ℕ} (ht : s ≤ t) :
    Seen B e x t y u := by
  obtain ⟨hh,hy⟩ := (bounded_iff ..).mp h.1
  have he := (persistence e (full A) (full B) x s hh (by
    intro i hi
    have hi' := ha i (h.2 ▸ hi)
    by_cases hm : i ∈ A
    · simp [full, bit, hm, hi'.mp hm]
    · simp [full, bit, hm, mt hi'.mpr hm])).1 t
  have eq := he.symm.trans (frozen e (full A) x s hh t ht)
  refine ⟨(bounded_iff ..).mpr ⟨?_,?_⟩,?_⟩
  · unfold haltsAt
    rw [eq]
    exact hh
  · rw [eq]
    exact hy
  · rw [eq]
    exact h.2

theorem eventual : Expected.eventual := by
  intro S A h e x y hy
  obtain ⟨s, hs⟩ := (mem_eval_iff ..).mp hy
  let u := use (stage e (full A) x s).log
  have saved : Seen A e x s y u := ⟨hs,rfl⟩
  obtain ⟨n, hn⟩ := settles S A h u
  refine ⟨u, saved.converges.2, max n s, ?_⟩
  intro t ht
  exact saved.transfer (fun i hi => (hn t (le_trans (le_max_left _ _) ht) i hi).symm)
    (le_trans (le_max_right _ _) ht)

theorem restraint : Expected.restraint := by
  intro S A h s r hr e x y u saved hu
  have stable (t : ℕ) (ht : s ≤ t) (i : ℕ) (hi : i < u) :
      i ∈ S s ↔ i ∈ S t :=
    ⟨fun hm => h.2.2.1 ht hm, hr t ht i (lt_of_lt_of_le hi hu)⟩
  have finalRun : Seen A e x s y u := by
    apply saved.transfer _ le_rfl
    intro i hi
    rw [h.mem]
    constructor
    · exact fun hm => ⟨s,hm⟩
    · rintro ⟨t, hm⟩
      exact (stable (max s t) (le_max_left _ _) i hi).mpr
        (h.2.2.1 (le_max_right _ _) hm)
  exact ⟨fun t ht => saved.transfer (stable t ht) ht, finalRun, finalRun.converges⟩

end PC2D1.FND05.StageApprox
