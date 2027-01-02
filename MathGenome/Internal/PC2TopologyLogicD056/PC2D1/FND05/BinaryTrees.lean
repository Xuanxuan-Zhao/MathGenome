import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BinaryTrees
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.SequenceTrees

namespace PC2D1.FND05.BinaryTrees
open SequenceTrees
open PC2D1.FND04.PairData

namespace Impl
noncomputable section
abbrev BitWord := BinaryTrees.BitWord
abbrev BitTree := BinaryTrees.BitTree
abbrev cylinder := BinaryTrees.cylinder
abbrev body := BinaryTrees.body
abbrev IsPerfect := BinaryTrees.IsPerfect
abbrev IsPath := BinaryTrees.IsPath
abbrev IsInfinite := BinaryTrees.IsInfinite
abbrev code := BinaryTrees.code
abbrev asSet := BinaryTrees.asSet
abbrev bits := BinaryTrees.bits
abbrev characteristic := BinaryTrees.characteristic
abbrev nodeTest := BinaryTrees.nodeTest
abbrev level := BinaryTrees.level
abbrev levelTest := BinaryTrees.levelTest
end
end Impl

theorem bits_true (A : Set ℕ) (i : ℕ) : bits A i = true ↔ i ∈ A := by
  simp [bits]

theorem bits_asSet (x : Cantor) : bits (asSet x) = x := by
  funext i
  apply Bool.eq_iff_iff.mpr
  exact bits_true _ _

theorem asSet_bits (A : Set ℕ) : asSet (bits A) = A :=
  Set.ext (bits_true A)

private theorem diagonal_lt {a b c d : ℕ} (h : a+b < c+d) :
    pairT a b < pairT c d := by
  have hm : Monotone T := monotone_nat_of_le_succ fun i => by
    rw [T]
    omega
  have hh := hm (show a+b+1 ≤ c+d from h)
  rw [T] at hh
  unfold pairT
  omega

private theorem pair_eq {a b c d : ℕ} (h : pairT a b = pairT c d) :
    a = c ∧ b = d := by
  rcases lt_trichotomy (a+b) (c+d) with hl|he|hg
  · exact False.elim ((diagonal_lt hl).ne h)
  · unfold pairT at h
    rw [he] at h
    omega
  · exact False.elim ((diagonal_lt hg).ne h.symm)

theorem code_injective : Function.Injective code := by
  intro s t
  induction s generalizing t with
  | nil =>
    cases t <;> simp [code, StringCodes.code, StringCodes.cons]
    omega
  | cons a s ih =>
    cases t with
    | nil => simp [code, StringCodes.code, StringCodes.cons]
    | cons b t =>
      simp only [code, List.map_cons, StringCodes.code, StringCodes.cons, Nat.add_left_cancel_iff]
      intro h
      obtain ⟨hab, hst⟩ := pair_eq h
      have he : a = b := by cases a <;> cases b <;> simp_all [Bool.toNat]
      rw [he, ih hst]

theorem mem_level (s : BitWord) (n : ℕ) : s ∈ level n ↔ s.length = n := by
  induction n generalizing s with
  | zero => simp [level]
  | succ n ih =>
    cases s with
    | nil => simp [level]
    | cons a s => cases a <;> simp [level, ih]

theorem nodeTest_true (T : BitTree) (s : BitWord) :
    nodeTest (characteristic T) s = true ↔ s ∈ T.val := by
  rw [nodeTest, characteristic, bits_true]
  exact code_injective.mem_set_image

theorem levelTest_true (T : BitTree) (n : ℕ) :
    levelTest (characteristic T) n = true ↔ ∃ s ∈ T.val, s.length = n := by
  simp only [levelTest, List.any_eq_true, mem_level, nodeTest_true]
  exact exists_congr fun _ => and_comm

theorem path_iff (T : BitTree) (x : Cantor) :
    IsPath T x ↔ ∀ n, nodeTest (characteristic T) (initial x n) = true := by
  simp only [nodeTest_true]
  rfl

theorem infinite_iff_levels (T : BitTree) :
    IsInfinite T ↔ ∀ n, levelTest (characteristic T) n = true := by
  simp only [levelTest_true]
  constructor
  · intro h n
    obtain ⟨s, hs, hn⟩ := h n
    exact ⟨s.take n, T.property (List.take_prefix n s) hs, by simp [hn]⟩
  · intro h n
    obtain ⟨s, hs, hn⟩ := h n
    exact ⟨s, hs, hn.ge⟩

theorem infinite_iff (T : BitTree) : IsInfinite T ↔ T.val.Infinite := by
  constructor
  · intro h hf
    obtain ⟨m, hm⟩ := (hf.image List.length).bddAbove
    obtain ⟨s, hs, hn⟩ := h (m+1)
    exact Nat.not_succ_le_self m (hn.trans (hm ⟨s, hs, rfl⟩))
  · intro h n
    by_contra! hn
    apply h
    apply (List.finite_toSet ((List.range n).flatMap level)).subset
    intro s hs
    exact List.mem_flatMap.mpr ⟨s.length, List.mem_range.mpr (hn s hs),
      (mem_level s _).mpr rfl⟩

theorem cylinder_basis :
    TopologicalSpace.IsTopologicalBasis (Set.range BinaryTrees.cylinder) := by
  convert PiNat.isTopologicalBasis_cylinders (fun _ => Bool) using 1
  ext U
  constructor
  · rintro ⟨s, rfl⟩
    let x : Cantor := fun i => s[i]?.getD false
    have hx : initial x s.length = s := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simp [initial, x]
    exact ⟨x, s.length, (congrArg BinaryTrees.cylinder hx.symm).trans (cylinder_initial x s.length)⟩
  · rintro ⟨x, n, rfl⟩
    exact ⟨initial x n, cylinder_initial x n⟩

end PC2D1.FND05.BinaryTrees
