import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.InductiveSet
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.Peano

namespace JointFoundations.FND01.Counting

universe u

abbrev succ := Specs.JointFoundations.FND01.Counting.succ
abbrev inductiveSet := Specs.JointFoundations.FND01.Counting.inductiveSet
abbrev least := Specs.JointFoundations.FND01.Counting.least
abbrev numeral := Specs.JointFoundations.FND01.Counting.numeral

theorem infinity : inductiveSet ZFSet.omega.{u} :=
  ⟨ZFSet.omega_zero, fun _ => ZFSet.omega_succ⟩

theorem numeral_succ (n : ℕ) : numeral.{u} (n+1) = succ (numeral n) :=
  Function.iterate_succ_apply' _ _ _

variable {I : ZFSet.{u}}

theorem numeral_mem (h : inductiveSet I) (n : ℕ) : numeral n ∈ I := by
  induction n with
  | zero => exact h.1
  | succ n ih => rw [numeral_succ]; exact h.2 _ ih

theorem least_inductive (h : inductiveSet I) : inductiveSet (least I) := by
  refine ⟨ZFSet.mem_sep.mpr ⟨h.1, fun _ _ hj => hj.1⟩, ?_⟩
  intro x hx
  obtain ⟨hi, hall⟩ := ZFSet.mem_sep.mp hx
  exact ZFSet.mem_sep.mpr ⟨h.2 _ hi, fun J sub hj => hj.2 _ (hall J sub hj)⟩

theorem mem_least (h : inductiveSet I) (x : ZFSet.{u}) :
    x ∈ least I ↔ ∃ n, numeral n = x := by
  constructor
  · intro hx
    let J := ZFSet.sep (fun y => ∃ n, numeral n = y) I
    have hj : inductiveSet J := by
      refine ⟨ZFSet.mem_sep.mpr ⟨h.1, 0, rfl⟩, ?_⟩
      intro y hy
      obtain ⟨hi, n, rfl⟩ := ZFSet.mem_sep.mp hy
      exact ZFSet.mem_sep.mpr ⟨h.2 _ hi, n+1, numeral_succ n⟩
    exact (ZFSet.mem_sep.mp ((ZFSet.mem_sep.mp hx).2 J ZFSet.sep_subset hj)).2
  · rintro ⟨n, rfl⟩
    exact numeral_mem (least_inductive h) n

theorem construction : Specs.JointFoundations.FND01.Counting.construction.{u} := by
  intro I h
  refine ⟨least_inductive h, ?_, mem_least h⟩
  intro J hj
  constructor
  · intro x hx
    obtain ⟨n, rfl⟩ := (mem_least h x).mp hx
    exact numeral_mem hj n
  · exact ZFSet.ext fun x => (mem_least h x).trans (mem_least hj x).symm

theorem mem_numeral (x : ZFSet.{u}) (n : ℕ) :
    x ∈ numeral n ↔ ∃ k < n, numeral k = x := by
  induction n with
  | zero => exact iff_of_false (ZFSet.notMem_empty x) (by rintro ⟨k, hk, _⟩; omega)
  | succ n ih =>
    rw [numeral_succ, show x ∈ succ (numeral n) ↔ x = numeral n ∨ x ∈ numeral n from
      ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self _, rfl⟩
      · exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with he | hl
      · exact Or.inl (congrArg _ he)
      · exact Or.inr ⟨k, hl, rfl⟩

theorem numeral_lt {m n : ℕ} (h : m < n) : numeral.{u} m ∈ numeral n :=
  (mem_numeral _ _).mpr ⟨m, h, rfl⟩

theorem numeral_injective : Function.Injective numeral.{u} := by
  intro m n e
  rcases lt_trichotomy m n with h | h | h
  · have hm := numeral_lt.{u} h
    rw [e] at hm
    exact (ZFSet.mem_irrefl _ hm).elim
  · exact h
  · have hn := numeral_lt.{u} h
    rw [e] at hn
    exact (ZFSet.mem_irrefl _ hn).elim

theorem numeral_order (m n : ℕ) : m < n ↔ numeral.{u} m ∈ numeral n := by
  refine ⟨numeral_lt, fun h => ?_⟩
  obtain ⟨k, hk, e⟩ := (mem_numeral _ _).mp h
  exact numeral_injective e ▸ hk

theorem union_succ (n : ZFSet.{u}) (ht : ∀ m ∈ n, m ⊆ n) :
    ZFSet.sUnion (succ n) = n := by
  apply ZFSet.ext
  intro x
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨m, hm, hx⟩
    rcases ZFSet.mem_insert_iff.mp hm with rfl | h
    · exact hx
    · exact ht m h hx
  · exact fun hx => ⟨n, ZFSet.mem_insert _ _, hx⟩

theorem setLaws : Specs.JointFoundations.FND01.Counting.setLaws.{u} := by
  refine ⟨fun _ _ => ZFSet.mem_insert_iff, union_succ, ?_⟩
  intro I h x hx
  obtain ⟨n, rfl⟩ := (mem_least h x).mp hx
  refine ⟨?_, ?_, ZFSet.mem_irrefl _, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨k, _, rfl⟩ := (mem_numeral _ _).mp hy
    exact numeral_mem (least_inductive h) k
  · intro y hy z hz
    obtain ⟨k, hk, rfl⟩ := (mem_numeral _ _).mp hy
    obtain ⟨j, hj, rfl⟩ := (mem_numeral _ _).mp hz
    exact numeral_lt (lt_trans hj hk)
  · intro hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n =>
      exact ⟨numeral_lt (Nat.zero_lt_succ n),
        numeral n, numeral_mem (least_inductive h) n, (numeral_succ n).symm⟩
  · intro y hy
    obtain ⟨k, hk, rfl⟩ := (mem_numeral _ _).mp hy
    change succ (numeral.{u} k) ∈ numeral n ∨ succ (numeral.{u} k) = numeral n
    rw [← numeral_succ]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hl | he
    · exact Or.inl (numeral_lt hl)
    · exact Or.inr (congrArg _ he)
  · intro y hy
    refine ⟨?_, fun hm => ⟨fun e => ZFSet.mem_irrefl _ (e ▸ hm : numeral.{u} n ∈ numeral n),
      ZFSet.mem_asymm hm⟩⟩
    obtain ⟨k, rfl⟩ := (mem_least h y).mp hy
    rcases lt_trichotomy k n with hl | he | hg
    · exact Or.inl (numeral_lt hl)
    · exact Or.inr (Or.inl (congrArg _ he))
    · exact Or.inr (Or.inr (numeral_lt hg))

theorem model : Specs.JointFoundations.FND01.Counting.model.{u} := by
  intro I h
  let P := {x : ZFSet // x ∈ least I}
  have hi := least_inductive h
  let f : ℕ → P := fun n => ⟨numeral n, numeral_mem hi n⟩
  let s : P → P := fun x => ⟨succ x.val, hi.2 _ x.property⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ e => numeral_injective (congrArg Subtype.val e)
    · intro x
      obtain ⟨n, hn⟩ := (mem_least h _).mp x.property
      exact ⟨n, Subtype.ext hn⟩
  have step (n : ℕ) : f (n+1) = s (f n) := Subtype.ext (numeral_succ n)
  refine ⟨f 0, s, f, rfl, fun _ => rfl, ?_, fun _ => rfl, hf, numeral_order⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y e
    obtain ⟨m, rfl⟩ := hf.2 x
    obtain ⟨n, rfl⟩ := hf.2 y
    rw [← step, ← step] at e
    exact congrArg f (Nat.succ.inj (hf.1 e))
  · intro x e
    obtain ⟨n, rfl⟩ := hf.2 x
    rw [← step] at e
    exact Nat.succ_ne_zero n (hf.1 e)
  · intro A hz hs
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, rfl⟩ := hf.2 x
    induction n with
    | zero => exact hz
    | succ n ih => rw [step]; exact hs _ ih

end JointFoundations.FND01.Counting
