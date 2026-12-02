import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.SmoothWalks
import Mathlib.Data.List.Basic

namespace TopicsUA.CSP.BalancedFences

open SmoothWalks

universe u

variable {α : Type u} {E : α → α → Prop}

private abbrev forwards (n : ℕ) : Word := List.replicate n .forward
private abbrev backwards (n : ℕ) : Word := List.replicate n .backward
private abbrev fenceBlock (k : ℕ) : Word := forwards k ++ backwards k

private theorem fence_zero (k : ℕ) : fence k 0 = [] := rfl

private theorem fence_succ (k r : ℕ) : fence k (r + 1) = fenceBlock k ++ fence k r := rfl

private theorem fence_one (k : ℕ) : fence k 1 = fenceBlock k := by
  rw [fence_succ k 0, fence_zero, List.append_nil]

private theorem fence_add (k r s : ℕ) : fence k (r + s) = fence k r ++ fence k s := by
  unfold fence SmoothWalks.Spec.fence
  rw [List.replicate_add, List.flatten_append]

private theorem fenceBlock_split {k i : ℕ} (hi : i ≤ k) :
    fenceBlock k = forwards i ++ (forwards (k - i) ++ backwards k) := by
  rw [← List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le hi]

private theorem length_forwards (n : ℕ) : algebraicLength (forwards n) = (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1 + algebraicLength (forwards n) = (n.succ : ℤ)
    rw [ih]
    omega

private theorem length_backwards (n : ℕ) : algebraicLength (backwards n) = -(n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change -1 + algebraicLength (backwards n) = -(n.succ : ℤ)
    rw [ih]
    omega

private theorem reverseWord_append (v w : Word) :
    reverseWord (v ++ w) = reverseWord w ++ reverseWord v := by
  simp only [reverseWord, List.reverse_append, List.map_append]

private theorem reverseWord_fenceBlock (k : ℕ) : reverseWord (fenceBlock k) = fenceBlock k := by
  simp [reverseWord, fenceBlock, forwards, backwards, Orientation.flip]

private theorem reverseWord_fence (k r : ℕ) : reverseWord (fence k r) = fence k r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    calc
      reverseWord (fence k (r + 1)) = fence k r ++ fenceBlock k := by
        rw [fence_succ, reverseWord_append, ih, reverseWord_fenceBlock]
      _ = fence k (r + 1) := by
        rw [fence_add, fence_one]

/-- Smoothness lets us trace any word backwards from a specified terminal vertex. -/
private theorem wordWalk_exists_source (hE : smooth E) (w : Word) (b : α) :
    ∃ c, wordWalk E w c b := by
  induction w with
  | nil => exact ⟨b, rfl⟩
  | cons s w ih =>
    obtain ⟨c, hc⟩ := ih
    cases s with
    | forward =>
      obtain ⟨d, hdc⟩ := (hE c).1
      exact ⟨d, c, hdc, hc⟩
    | backward =>
      obtain ⟨d, hcd⟩ := (hE c).2
      exact ⟨d, c, hcd, hc⟩

/-- From height i on one climb, finish the block and climb to height j on the
next block. If j − i is the length of a single letter, this can realize its edge. -/
private theorem wordWalk_fenceStep (hE : smooth E) {k i j : ℕ} (hi : i ≤ k)
    {s : Orientation} (hij : (j : ℤ) - (i : ℤ) = algebraicLength [s])
    {x y z : α} (hxy : wordWalk E (forwards i) x y) (hyz : wordWalk E [s] y z) :
    wordWalk E (fenceBlock k ++ forwards j) x z := by
  let w := (forwards (k - i) ++ backwards k) ++ forwards j
  have hl : algebraicLength w = algebraicLength [s] := by
    dsimp [w]
    rw [algebraicLength_append, algebraicLength_append, length_forwards, length_backwards,
      length_forwards, ← hij]
    omega
  have hw : wordWalk E w y z := by
    cases s with
    | forward => exact expandForward hE (n := 1) hl hyz
    | backward => exact expandBackward hE (n := 1) hl hyz
  rw [fenceBlock_split hi, List.append_assoc]
  exact wordWalk_append_of hxy hw

/-- With room for every step above and below the initial height i, replace each
letter by a segment of the fence. Each replacement advances by one block. -/
private theorem wordWalk_fencePrefix (hE : smooth E) (w : Word) {k i : ℕ}
    (hlo : w.length ≤ i) (hhi : i + w.length ≤ k) :
    ∃ j ≤ k, ∀ {x y z : α}, wordWalk E (forwards i) x y → wordWalk E w y z →
      wordWalk E (fence k w.length ++ forwards j) x z := by
  induction w generalizing i with
  | nil =>
    refine ⟨i, by simpa using hhi, ?_⟩
    intro x y z hxy hyz
    change y = z at hyz
    simpa only [hyz, List.length_nil, fence_zero, List.nil_append] using hxy
  | cons s w ih =>
    have stepHeight :
        ∃ j : ℕ, w.length ≤ j ∧ j + w.length ≤ k ∧
          (j : ℤ) - (i : ℤ) = algebraicLength [s] := by
      simp only [List.length_cons] at hlo hhi
      cases s with
      | forward =>
        refine ⟨i + 1, by omega, by omega, ?_⟩
        change ((i + 1 : ℕ) : ℤ) - (i : ℤ) = 1
        omega
      | backward =>
        refine ⟨i - 1, by omega, by omega, ?_⟩
        change ((i - 1 : ℕ) : ℤ) - (i : ℤ) = -1
        omega
    obtain ⟨j, hjlo, hjhi, hij⟩ := stepHeight
    obtain ⟨m, hm, hrest⟩ := ih hjlo hjhi
    refine ⟨m, hm, ?_⟩
    intro x y z hxy hyz
    obtain ⟨d, hyd, hdz⟩ := (wordWalk_append [s] w).mp hyz
    have hxd := wordWalk_fenceStep hE (k := k) (by omega) hij hxy hyd
    obtain ⟨p, hxp, hpd⟩ := (wordWalk_append (fenceBlock k) (forwards j)).mp hxd
    rw [List.length_cons, fence_succ, List.append_assoc]
    exact wordWalk_append_of hxp (hrest hpd hdz)

/-- A single fence from a vertex of the component has exactly that component as its image. -/
theorem fenceReach {α : Type u} [Finite α] {E : α → α → Prop}
    (hE : smooth E) {a : α} {q : Word}
    (hl : algebraicLength q = 1) (hq : wordWalk E q a a) :
    ∃ c ∈ weakComponent E a, ∃ k r : ℕ,
      ∀ b : α, wordWalk E (fence k r) c b ↔ b ∈ weakComponent E a := by
  obtain ⟨w, hw⟩ := uniformReach hE hl hq
  let i := w.length
  let k := i + i + 1
  obtain ⟨c, hca⟩ := wordWalk_exists_source hE (forwards i) a
  have hac := wordWalk_reverse hca
  obtain ⟨j, hj, hprefix⟩ := wordWalk_fencePrefix hE w (k := k) (i := i) le_rfl
    (by dsimp [k, i]; omega)
  refine ⟨c, weakComponent_iff_wordWalk.mpr ⟨_, hac⟩, k, w.length + 1, ?_⟩
  intro b
  constructor
  · intro hcb
    exact weakComponent_iff_wordWalk.mpr ⟨_, wordWalk_append_of hac hcb⟩
  · intro hb
    obtain ⟨d, hdb⟩ := wordWalk_exists_source hE (forwards (k - j) ++ backwards k) b
    have hd : d ∈ weakComponent E a := by
      exact weakComponent_iff_wordWalk.mpr ⟨_, wordWalk_append_of (hw b hb) (wordWalk_reverse hdb)⟩
    have hcd := hprefix hca (hw d hd)
    rw [fence_add, fence_one, fenceBlock_split hj, ← List.append_assoc]
    exact wordWalk_append_of hcd hdb

/-- One fence works for every ordered pair in the given weak component. -/
theorem fenceAllPairs {α : Type u} [Finite α] {E : α → α → Prop}
    (hE : smooth E) {a : α} {q : Word}
    (hl : algebraicLength q = 1) (hq : wordWalk E q a a) :
    ∃ k r : ℕ, ∀ b ∈ weakComponent E a, ∀ c ∈ weakComponent E a,
      wordWalk E (fence k r) b c := by
  obtain ⟨p, _, k, r, hp⟩ := fenceReach hE hl hq
  refine ⟨k, r + r, ?_⟩
  intro b hb c hc
  have hbp := wordWalk_reverse ((hp b).mpr hb)
  rw [reverseWord_fence] at hbp
  rw [fence_add]
  exact wordWalk_append_of hbp ((hp c).mpr hc)

end TopicsUA.CSP.BalancedFences
