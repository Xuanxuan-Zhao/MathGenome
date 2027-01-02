import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PathObstruction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BinaryTrees

namespace PC2D1.FND05.PathObstruction
open Enumeration BinaryTrees SequenceTrees EnumConversions

private def test (a b i u : ℕ) : Prop :=
  (StringCodes.read u i = 0 ∨ StringCodes.read u i = 1) ∧
  (i ∉ WStage a (StringCodes.length u) ∨ StringCodes.read u i = 1) ∧
  (i ∉ WStage b (StringCodes.length u) ∨ StringCodes.read u i = 0)

private theorem testPR (a b : ℕ) : PrimrecRel (test a b) := by
  have stage (e : ℕ) : PrimrecPred (fun q : ℕ × ℕ =>
      q.1 ∈ WStage e (StringCodes.length q.2)) :=
    stagesProof.1.comp (.pair (.const e) (.pair (StringCodes.length_pr.comp .snd) .fst))
  have digit (k : ℕ) : PrimrecPred (fun q : ℕ × ℕ => StringCodes.read q.2 q.1 = k) :=
    Primrec.eq.comp (StringCodes.read_pr.comp .snd .fst) (.const k)
  exact ((digit 0).or (digit 1)).and
    (((stage a).not.or (digit 1)).and ((stage b).not.or (digit 0)))

private theorem onBits (a b : ℕ) (s : BitWord) :
    (∀ i < StringCodes.length (code s), test a b i (code s)) ↔ constraints a b s := by
  simp only [code, StringCodes.length_code, List.length_map, constraints]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  simp [test, StringCodes.read_code, List.getD_eq_getElem?_getD, hi, or_iff_not_imp_left]

private theorem decidableCodes (a b : ℕ) :
    DecidableSet (code '' {s | constraints a b s}) := by
  apply (decisionBridgeProof _).mpr
  apply ((testPR a b).forall_lt.comp StringCodes.length_pr .id).computablePred.of_eq
  intro u
  constructor
  · intro h
    obtain ⟨l, rfl⟩ := StringCodes.code_surjective u
    let s := l.map (fun n => decide (n = 1))
    have eq : code s = StringCodes.code l := by
      unfold code
      congr 1
      apply List.ext_getElem
      · simp [s]
      intro i _ hi
      have hd := (h i (by simpa using hi)).1
      simp [StringCodes.read_code, List.getD_eq_getElem?_getD, hi] at hd
      rcases hd with hd | hd <;> simp [s, hd]
    refine ⟨s, (onBits a b s).mp ?_, eq⟩
    rw [eq]
    exact h
  · rintro ⟨s, hs, rfl⟩
    exact (onBits a b s).mpr hs

private theorem closed (a b : ℕ) : IsTree {s | constraints a b s} := by
  rintro s t ⟨v, rfl⟩ ht i hi
  have le : s.length ≤ (s ++ v).length := by simp
  have h := ht i (lt_of_lt_of_le hi le)
  rw [List.getElem_append_left hi] at h
  exact ⟨fun ha => h.1 ((stagesProof.2 a).2.1 le ha),
    fun hb => h.2 ((stagesProof.2 b).2.1 le hb)⟩

private theorem stageSub (e n : ℕ) : WStage e n ⊆ W e := by
  rw [← (stagesProof.2 e).2.2]
  exact Set.subset_iUnion _ n

private theorem seen {e i : ℕ} (h : i ∈ W e) :
    ∃ n, i < n ∧ i ∈ WStage e n := by
  rw [← (stagesProof.2 e).2.2] at h
  obtain ⟨s, hs⟩ := Set.mem_iUnion.mp h
  exact ⟨max (i+1) s, Nat.lt_of_succ_le (le_max_left _ _), (stagesProof.2 e).2.1 (le_max_right _ _) hs⟩

theorem obstruction : Expected.obstruction := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hd⟩ := C02_06.diagonal
  let T : BitTree := ⟨{s | constraints a b s}, closed a b⟩
  have path : IsPath T (bits A₀) := by
    intro n
    change constraints a b (initial (bits A₀) n)
    simp only [constraints, initial, List.length_ofFn, List.getElem_ofFn]
    intro i _
    constructor
    · intro hi
      exact (bits_true _ _).mpr (ha ▸ stageSub a n hi)
    · intro hi
      apply Bool.eq_false_iff.mpr
      intro ht
      exact Set.disjoint_left.mp hd ((bits_true _ _).mp ht) (hb ▸ stageSub b n hi)
  refine ⟨a, b, T, ha, hb, fun _ => Iff.rfl, decidableCodes a b, ?_, path, ?_⟩
  · intro n
    exact ⟨_, path n, by simp [initial]⟩
  intro x hx
  have force (n : ℕ) : ∀ i < n,
      (i ∈ WStage a n → x i = true) ∧ (i ∈ WStage b n → x i = false) := by
    have h : constraints a b (initial x n) := hx n
    simpa only [constraints, initial, List.length_ofFn, List.getElem_ofFn] using h
  have sep : Separator A₀ A₁ (asSet x) := by
    rw [← ha, ← hb]
    refine ⟨?_, Set.disjoint_left.mpr ?_⟩
    · intro i hi
      obtain ⟨n, lt, h⟩ := seen hi
      exact (force n i lt).1 h
    · intro i hi h
      obtain ⟨n, lt, hs⟩ := seen h
      exact Bool.false_ne_true (((force n i lt).2 hs).symm.trans hi)
  have nd := C02_06.inseparable _ sep
  refine ⟨sep, nd, fun hc => nd ?_⟩
  exact (decisionBridgeProof _).mpr (Primrec.eq.decide.to_comp.comp hc (.const true)).computablePred

end PC2D1.FND05.PathObstruction
