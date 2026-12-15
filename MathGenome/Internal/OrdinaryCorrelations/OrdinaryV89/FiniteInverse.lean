import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FiniteInverse
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubeIntervals
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalInverse
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LastCS
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
import Batteries.Tactic.OpenPrivate

open LocalUniformity (ShortInterval)
open LocalUniformity.CubeSpec (intervalGowers)
open LocalUniformity.AtomSpec (localCorrelation nilsequence conjugateObservable)
open LocalUniformity.FilteredLieGroup.AdaptedPolynomial (eval)
open scoped BigOperators

namespace OrdinaryV89.FiniteInverse

open private fixed_detection
  LocalUniformity.LocalInverse.FixedTest.model LocalUniformity.LocalInverse.FixedTest.dim
  LocalUniformity.LocalInverse.FixedTest.observable LocalUniformity.LocalInverse.FixedTest.fixed
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalInverse

private theorem mem_block (m : ℕ) (n : ℤ) :
    n ∈ (blockInterval m).integers ↔ 0 ≤ n ∧ n < (m : ℤ) := by
  have hleft : ⌊(-1 : ℝ)⌋ = -1 := by norm_num
  have hright : ⌊(-1 : ℝ) + (m : ℝ)⌋ = -1 + (m : ℤ) := by
    rw [Int.floor_add_natCast, hleft]
  simp only [blockInterval, ShortInterval.integers, hleft, hright, Finset.mem_Ioc]
  omega

private theorem mem_positive_window (m : ℕ) (n : ℤ) :
    n ∈ (ShortInterval.mk 0 m).integers ↔ 0 < n ∧ n ≤ (m : ℤ) := by
  simp [ShortInterval.integers]

private theorem window_sum (m : ℕ) (f g : ℤ → ℂ) :
    (∑ n ∈ (blockInterval m).integers, f n * g (n + 1)) =
      ∑ n ∈ (ShortInterval.mk 0 m).integers, f (n - 1) * g n := by
  refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_block] at hn
    rw [mem_positive_window]
    omega
  · intros
    omega
  · intro n hn
    rw [mem_positive_window] at hn
    refine ⟨n - 1, (mem_block m (n - 1)).mpr (by omega), by omega⟩
  · intro n _
    rw [add_sub_cancel_right]

/-- Fixed-family inverse detection from the companion's interval result,
with the word indexed as in the ordinary-correlation paper. -/
theorem detect : statement := by
  classical
  intro s hs δ hδ hδ₂
  obtain ⟨η, H₀, hη, ι, hι, T, hT⟩ := fixed_detection s hs δ hδ hδ₂
  let := hι
  let e := Fintype.equivFin ι
  let tests (i : Fin (Fintype.card ι)) : FixedTest (s - 1) :=
    let t := T (e.symm i)
    let M := LocalUniformity.LocalInverse.FixedTest.model t
    let F := LocalUniformity.LocalInverse.FixedTest.observable t
    ⟨M.group, M.space, LocalUniformity.LocalInverse.FixedTest.dim t, M.basis, conjugateObservable F,
      LocalUniformity.Atoms.conjugateFixedObservable M.basis F (LocalUniformity.LocalInverse.FixedTest.fixed t)⟩
  let m₀ := max 1 ⌈H₀⌉₊
  have hm₀ : 0 < m₀ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  refine ⟨η / 2, m₀, by positivity, hm₀, Fintype.card ι, tests, ?_⟩
  intro m hm f hf hu a
  have hmpos : 0 < m := hm₀.trans_le hm
  have hmH : H₀ ≤ (m : ℝ) :=
    (Nat.le_ceil H₀).trans (Nat.cast_le.mpr ((le_max_right 1 ⌈H₀⌉₊).trans hm))
  let b : ArithmeticSequence := fun n =>
    if (n : ℤ) - 1 ∈ (blockInterval m).integers then f ((n : ℤ) - 1) else 0
  have hb : OneBounded b := by
    intro n _
    dsimp only [b]
    split
    · exact hf _ ‹_›
    · simp
  let I : ShortInterval := ⟨0, m⟩
  have hletters (n : ℤ) (hn : n ∈ I.integers) : zeroExtend b n = f (n - 1) := by
    have hn' := (mem_positive_window m n).mp hn
    have hmem : n - 1 ∈ (blockInterval m).integers := (mem_block m _).mpr (by omega)
    simp [LocalUniformity.zeroExtend, hn'.1, b, Int.toNat_of_nonneg hn'.1.le, hmem]
  have hnorm : intervalGowers s I (zeroExtend b) = blockGowers s m f := by
    have hcard : I.integers.card = m := by
      have hc := CubeIntervals.integerCount 0 m (Nat.cast_nonneg m)
      change (I.integers.card : ℤ) = _ at hc
      simpa using hc
    rw [CubeIntervals.translateGowers, hcard]
    apply LocalUniformity.LastCS.intervalGowers_congr
    intro n hn
    have hn' := (mem_block m n).mp hn
    have hmem : 1 + n ∈ I.integers := (mem_positive_window m _).mpr (by omega)
    simpa [I, add_comm 1 n] using hletters (1 + n) hmem
  obtain ⟨i, hi⟩ := hT b hb 0 m hmH (hnorm.symm ▸ hu)
  let t := T i
  let M := LocalUniformity.LocalInverse.FixedTest.model t
  let F := conjugateObservable (LocalUniformity.LocalInverse.FixedTest.observable t)
  change η * (m : ℝ) ≤ localCorrelation F b 0 m at hi
  have hlt : η / 2 * (m : ℝ) < localCorrelation F b 0 m :=
    (mul_lt_mul_of_pos_right (by linarith) (Nat.cast_pos.mpr hmpos)).trans_le hi
  let _ : Nonempty M.space.AdaptedPolynomial := by
    obtain ⟨p, _⟩ := (LocalUniformity.Word.adaptedGroup M.group (s - 1)
      M.space.toFilteredLieGroup).1
    exact ⟨p⟩
  unfold localCorrelation at hlt
  obtain ⟨p, hp⟩ := exists_lt_of_lt_ciSup hlt
  obtain ⟨q, hq⟩ := LocalUniformity.Word.affine M.group (s - 1)
    M.space.toFilteredLieGroup 1 (1 - (a : ℝ)) (eval p) ⟨p, rfl⟩
  have hshift (n : ℤ) : nilsequence F q (n + a) = nilsequence F p (n + 1) := by
    unfold nilsequence
    rw [congrFun hq]
    congr 3
    push_cast
    ring
  have hsum :
      (∑ n ∈ (blockInterval m).integers, f n * nilsequence F q (n + a)) =
        ∑ n ∈ I.integers, zeroExtend b n * nilsequence F p n := by
    simp_rw [hshift]
    rw [window_sum]
    exact Finset.sum_congr rfl fun n hn => by rw [hletters n hn]
  have hcor : η / 2 * (m : ℝ) ≤
      ‖∑ n ∈ (blockInterval m).integers, f n * nilsequence F q (n + a)‖ := by
    rw [hsum]
    exact hp.le
  refine ⟨e i, ?_⟩
  dsimp only [tests]
  rw [e.symm_apply_apply]
  exact ⟨q, hcor⟩

end OrdinaryV89.FiniteInverse
