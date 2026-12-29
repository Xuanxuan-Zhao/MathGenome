import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U163.Sequence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Set D11.Ch12
namespace NotesR057.D11.U163.Sequence

private noncomputable def point (i : ℕ) : ℝ := 2 / ((i : ℝ) + 2)

private lemma decreasing : StrictAnti point := by
  intro i j hij
  exact div_lt_div_of_pos_left (by norm_num) (by positivity)
    (by gcongr)

private lemma point_mem (i : ℕ) : point i ∈ reciprocals ↔ i % 2 = 0 := by
  have cross (j : ℕ) (hj : 1 ≤ j) : point i = 1 / (j : ℝ) ↔ 2 * j = i + 2 := by
    unfold point
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul]
    exact_mod_cast Iff.rfl
  constructor
  · rintro ⟨j, hj, he⟩
    have := (cross j hj).mp he
    omega
  · intro hi
    exact ⟨i / 2 + 1, by omega, (cross _ (by omega)).mpr (by omega)⟩

private lemma unit_step (i : ℕ) :
    edist (spikes (point i)) (spikes (point (i + 1))) = 1 := by
  by_cases h : i % 2 = 0
  · have h' : (i + 1) % 2 ≠ 0 := by omega
    simp [spikes, indicator, point_mem, h, h', edist_dist]
  · have h' : (i + 1) % 2 = 0 := by omega
    simp [spikes, indicator, point_mem, h, h', edist_dist, Real.dist_eq]

/-- R057-D11-163. Finite reversed segments interleave reciprocals and zero points. -/
theorem reciprocalExample : reciprocalExampleSpec := by
  have chains (n : ℕ) : ∃ u : ℕ → ℝ, StrictMonoOn u (Iic n) ∧
      (∀ i ≤ n, u i ∈ Icc (0 : ℝ) 1) ∧
      ∀ i < n, edist (spikes (u (i+1))) (spikes (u i)) = 1 := by
    refine ⟨fun i => point (n - i), ?_, ?_, ?_⟩
    · intro i hi j hj hij
      change j ≤ n at hj
      exact decreasing (by omega : n - j < n - i)
    · intro i _
      refine ⟨by unfold point; positivity, ?_⟩
      exact (decreasing.antitone (Nat.zero_le (n-i))).trans (by norm_num [point])
    · intro i hi
      dsimp
      convert unit_step (n - (i+1)) using 1
      rw [show n - (i+1) + 1 = n - i by omega]
  have hv : variation spikes 0 1 = ⊤ := by
    rw [variation_eq_eVariationOn]
    by_contra h
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h
    obtain ⟨u, hu, hs, he⟩ := chains n
    apply hn.not_ge
    have bound := eVariationOn.sum_le_of_monotoneOn_Iic (f := spikes) hu.monotoneOn hs
    rw [Finset.sum_congr rfl (fun i hi => he i (Finset.mem_range.mp hi))] at bound
    simpa using bound
  have hg : globalVariation spikes = ⊤ := by
    apply top_unique
    rw [← hv]
    exact le_iSup_of_le (0 : ℝ) (le_iSup_of_le (1 : ℝ) le_rfl)
  refine ⟨?_, ?_, chains, hv, hg, by simp [GloballyBV, hg]⟩
  · apply (countable_range (fun j : ℕ => 1 / (j : ℝ))).mono
    rintro x ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩
  · intro x hx
    exact indicator_of_notMem hx _

end NotesR057.D11.U163.Sequence
