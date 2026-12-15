import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Curves

/-! Partition formula and length laws for curves on real intervals. -/

open scoped BigOperators ENNReal NNReal Topology
open Set Filter

namespace Geo05

universe u v w

variable {X : Type u} [MetricSpace X]

private theorem extend_strict_partition (γ : ℝ → X) {a b : ℝ} {n : ℕ} {t : ℕ → ℝ}
    (ht : StrictMonoOn t (Iic n)) (hm : ∀ i ∈ Iic n, t i ∈ Icc a b) :
    ∃ (k : ℕ) (z : ℕ → ℝ), StrictMonoOn z (Iic k) ∧
      (∀ i ∈ Iic k, z i ∈ Icc a b) ∧ z 0 = a ∧ z k = b ∧
      (∑ i ∈ Finset.range n, edist (γ (t i)) (γ (t (i + 1)))) ≤
        ∑ i ∈ Finset.range k, edist (γ (z i)) (γ (z (i + 1))) := by
  have prepend : ∃ (m : ℕ) (s : ℕ → ℝ), StrictMonoOn s (Iic m) ∧
      (∀ i ∈ Iic m, s i ∈ Icc a b) ∧ s 0 = a ∧
      (∑ i ∈ Finset.range n, edist (γ (t i)) (γ (t (i + 1)))) ≤
        ∑ i ∈ Finset.range m, edist (γ (s i)) (γ (s (i + 1))) := by
    by_cases h : t 0 = a
    · exact ⟨n, t, ht, hm, h, le_rfl⟩
    have ha : a < t 0 := lt_of_le_of_ne (hm 0 (Nat.zero_le n)).1 (Ne.symm h)
    let s : ℕ → ℝ
      | 0 => a
      | i + 1 => t i
    refine ⟨n + 1, s, ?_, ?_, rfl, ?_⟩
    · intro i hi j hj hij
      simp only [mem_Iic] at hi hj
      cases i with
      | zero =>
        cases j with
        | zero => exact (lt_irrefl _ hij).elim
        | succ j =>
          change a < t j
          exact ha.trans_le (ht.monotoneOn (Nat.zero_le n) (show j ≤ n by omega)
            (Nat.zero_le j))
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          change t i < t j
          exact ht (show i ≤ n by omega) (show j ≤ n by omega) (show i < j by omega)
    · intro i hi
      simp only [mem_Iic] at hi
      cases i with
      | zero => exact ⟨le_rfl, ha.le.trans (hm 0 (Nat.zero_le n)).2⟩
      | succ i => exact hm i (show i ≤ n by omega)
    · rw [Finset.sum_range_succ']
      exact le_self_add
  obtain ⟨m, s, hs, hsm, hsa, hsum⟩ := prepend
  by_cases h : s m = b
  · exact ⟨m, s, hs, hsm, hsa, h, hsum⟩
  have hb : s m < b := lt_of_le_of_ne (hsm m (mem_Iic.mpr le_rfl)).2 h
  let z (i : ℕ) := if i ≤ m then s i else b
  refine ⟨m + 1, z, ?_, ?_, by simp [z, hsa], by simp [z], hsum.trans ?_⟩
  · intro i hi j hj hij
    have him : i ≤ m := by simp only [mem_Iic] at hj; omega
    by_cases hjm : j ≤ m
    · simpa [z, him, hjm] using hs him hjm hij
    · simp only [z, ite_eq_left him, ite_eq_right hjm]
      exact (hs.monotoneOn him (mem_Iic.mpr le_rfl) him).trans_lt hb
  · intro i hi
    by_cases him : i ≤ m
    · simpa [z, him] using hsm i him
    · simpa [z, him] using
        (show b ∈ Icc a b from ⟨(hsm m (mem_Iic.mpr le_rfl)).1.trans hb.le, le_rfl⟩)
  · rw [Finset.sum_range_succ]
    calc
      _ = ∑ i ∈ Finset.range m, edist (γ (z i)) (γ (z (i + 1))) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        simp [z, hi'.le, show i + 1 ≤ m by omega]
      _ ≤ _ := le_self_add

/-- Length is the supremum of the sums over all strict partitions with both endpoints.
Each distance is embedded in the extended nonnegative reals by `edist_dist`. -/
theorem curveLength_eq_iSup_partitions (γ : ℝ → X) {a b : ℝ} (_hab : a ≤ b) :
    curveLength γ a b =
      ⨆ p : (n : ℕ) × {t : ℕ → ℝ //
        StrictMonoOn t (Iic n) ∧ (∀ i ∈ Iic n, t i ∈ Icc a b) ∧ t 0 = a ∧ t n = b},
        ∑ i ∈ Finset.range p.1, edist (γ (p.2.1 i)) (γ (p.2.1 (i + 1))) := by
  have hvariation : curveLength γ a b =
      ⨆ p : (n : ℕ) × {t : ℕ → ℝ //
        StrictMonoOn t (Iic n) ∧ ∀ i ∈ Iic n, t i ∈ Icc a b},
        ∑ i ∈ Finset.range p.1, edist (γ (p.2.1 i)) (γ (p.2.1 (i + 1))) := by
    rw [curveLength, eVariationOn.eVariationOn_eq_strictMonoOn]
    congr 1
    funext p
    exact Finset.sum_congr rfl fun i _ => edist_comm _ _
  rw [hvariation]
  apply le_antisymm
  · refine iSup_le ?_
    rintro ⟨n, t, ht, hm⟩
    obtain ⟨k, z, hz, hzm, hza, hzb, hsum⟩ := extend_strict_partition γ ht hm
    exact le_iSup_of_le ⟨k, z, hz, hzm, hza, hzb⟩ hsum
  · refine iSup_le ?_
    rintro ⟨n, t, ht, hm, _, _⟩
    exact le_iSup_of_le ⟨n, t, ht, hm⟩ le_rfl

theorem curveLength_add (γ : ℝ → X) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    curveLength γ a c = curveLength γ a b + curveLength γ b c := by
  simpa [curveLength] using
    (eVariationOn.Icc_add_Icc γ (s := univ) hab hbc (mem_univ b)).symm

theorem curveLength_le_liminf {ι : Type v} {p : Filter ι}
    {γ : ℝ → X} {γs : ι → ℝ → X} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, Tendsto (fun i => γs i t) p (𝓝 (γ t))) :
    curveLength γ a b ≤ p.liminf (fun i => curveLength (γs i) a b) :=
  (le_liminf_iff).mpr fun _ hlt => eVariationOn.lowerSemicontinuous_aux h hlt

theorem edist_le_curveLength (γ : ℝ → X) {a b : ℝ} (hab : a ≤ b) :
    edist (γ a) (γ b) ≤ curveLength γ a b :=
  eVariationOn.edist_le γ (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)

theorem curveLength_le_of_lipschitzOnWith {γ : ℝ → X} {a b : ℝ} {C : ℝ≥0}
    (h : LipschitzOnWith C γ (Icc a b)) :
    curveLength γ a b ≤ (C : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
  simpa [curveLength, eVariationOn_id_Icc] using
    h.comp_eVariationOn_le (g := id) (mapsTo_id (Icc a b))

theorem curveLength_comp_of_monotoneOn (γ : ℝ → X) (φ : ℝ → ℝ) {a b c d : ℝ}
    (hφ : MonotoneOn φ (Icc c d)) (himage : φ '' Icc c d = Icc a b) :
    curveLength (γ ∘ φ) c d = curveLength γ a b := by
  rw [curveLength, eVariationOn.comp_eq_of_monotoneOn γ φ hφ, himage]
  rfl

theorem curveLength_comp_of_antitoneOn (γ : ℝ → X) (φ : ℝ → ℝ) {a b c d : ℝ}
    (hφ : AntitoneOn φ (Icc c d)) (himage : φ '' Icc c d = Icc a b) :
    curveLength (γ ∘ φ) c d = curveLength γ a b := by
  rw [curveLength, eVariationOn.comp_eq_of_antitoneOn γ φ hφ, himage]
  rfl

theorem curveLength_reverse (γ : ℝ → X) (a b : ℝ) :
    curveLength (fun t => γ (a + b - t)) a b = curveLength γ a b := by
  apply curveLength_comp_of_antitoneOn γ (fun t => a + b - t)
  · intro x _ y _ h
    exact sub_le_sub_left h _
  · have h₁ : a + b - b = a := add_sub_cancel_right a b
    have h₂ : a + b - a = b := by rw [add_comm, add_sub_cancel_right]
    have hmaps : MapsTo (fun t => a + b - t) (Icc a b) (Icc a b) := by
      intro t ht
      exact ⟨h₁.symm.le.trans (sub_le_sub_left ht.2 (a + b)),
        (sub_le_sub_left ht.1 (a + b)).trans h₂.le⟩
    apply Subset.antisymm hmaps.image_subset
    intro t ht
    exact ⟨a + b - t, hmaps ht, sub_sub_cancel _ _⟩

theorem curveLength_comp_isometry {Y : Type w} [MetricSpace Y] (γ : ℝ → X) {f : X → Y}
    (hf : Isometry f) (a b : ℝ) :
    curveLength (f ∘ γ) a b = curveLength γ a b := by
  simp only [curveLength, eVariationOn, Function.comp_apply, hf.edist_eq]

end Geo05
