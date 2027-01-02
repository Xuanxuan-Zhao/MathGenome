import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C02_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C02_02

namespace PC2D1.FND04.Beta
open PC2D1.FND04.Binding

private theorem alphaRev {m n : Lam} (e : m.Alpha n) : n.Alpha m :=
  Eq.symm (show m.raw.pointers = n.raw.pointers from e)

/-- Complete one row of the parallel reduction grid. -/
theorem Parallel.strip {m n p : Lam} (s : Parallel m n) (h : ParallelMany m p) :
    ∃ q, ParallelMany n q ∧ Parallel p q := by
  unfold ParallelMany at h
  induction h with
  | refl e => exact ⟨n, Star.refl (Eq.refl _), .alpha (alphaRev e) s (Eq.refl _)⟩
  | tail _ t ih =>
    obtain ⟨q, hq, u⟩ := ih
    obtain ⟨r, v, w⟩ := u.diamond t
    exact ⟨r, Star.tail hq v, w⟩

theorem confluence {m n p : Lam} (h : Many m n) (k : Many m p) :
    ∃ q, Many n q ∧ Many p q := by
  have a := Parallel.coincidence.mpr h
  clear h
  unfold ParallelMany at a
  induction a with
  | refl e => exact ⟨p, Many.trans (Star.refl (alphaRev e)) k, Star.refl (Eq.refl _)⟩
  | tail _ s ih =>
    obtain ⟨q, u, v⟩ := ih
    obtain ⟨r, w, t⟩ := s.strip (Parallel.coincidence.mpr u)
    exact ⟨r, Parallel.coincidence.mp w, v.trans t.many⟩

theorem Many.zigzag {m n : Lam} (h : Many m n) : Zigzag m n := by
  unfold Many at h
  induction h with
  | refl e => exact Star.refl e
  | tail _ s ih => exact Star.tail ih (.inl s)

theorem churchRosser {m n : Lam} : Zigzag m n ↔ ∃ q, Many m q ∧ Many n q := by
  constructor
  · intro h
    unfold Zigzag at h
    induction h with
    | refl e => exact ⟨_, Star.refl e, Star.refl (Eq.refl _)⟩
    | tail _ s ih =>
      obtain ⟨q, u, v⟩ := ih
      cases s with
      | inl t =>
        obtain ⟨r, a, b⟩ := confluence v t.parallel.many
        exact ⟨r, u.trans a, b⟩
      | inr t => exact ⟨q, u, t.parallel.many.trans v⟩
  · rintro ⟨q, u, v⟩
    have z := u.zigzag
    clear u
    unfold Many at v
    induction v with
    | refl e =>
      cases z with
      | refl a => exact Star.refl (Eq.trans (show m.raw.pointers = _ from a) (alphaRev e))
      | tail t s =>
        cases s with
        | inl b => exact Star.tail t (.inl (.alpha (Eq.refl _) b (alphaRev e)))
        | inr b => exact Star.tail t (.inr (.alpha e b (Eq.refl _)))
    | tail _ s ih => exact ih (Star.tail z (.inr s))

theorem Normal.stable {m n : Lam} (hm : Normal m) (h : Many m n) : m.Alpha n := by
  unfold Many at h
  induction h with
  | refl e => exact e
  | tail _ s ih => exact (hm _ (.alpha ih s (Eq.refl _))).elim

theorem normalUnique {m n : Lam} (h : Zigzag m n) (hm : Normal m) (hn : Normal n) :
    m.Alpha n := by
  obtain ⟨q, u, v⟩ := churchRosser.mp h
  exact Eq.trans (show m.raw.pointers = q.raw.pointers from hm.stable u)
    (alphaRev (hn.stable v))

end PC2D1.FND04.Beta
