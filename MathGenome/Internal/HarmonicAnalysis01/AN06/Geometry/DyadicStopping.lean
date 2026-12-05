import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.Dyadic
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.DyadicStopping
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AN06.Geometry

open Specs.AN06.Geometry

noncomputable section

abbrev dyadicStoppingCubes := @dyadicStoppingCubesValue
abbrev IsDyadicStoppingPartition := @IsDyadicStoppingPartitionValue

variable {d : ℕ} {E : Type} [NormedAddCommGroup E]
variable (G : DyadicGrid d) (hG : IsDyadicGrid G)

local notation "B" => (fun q : G.Index => dyadicBox (G.cube q))

private theorem dyadicBox_volume_ne_zero (Q : CubeValue d) : volume (dyadicBox Q) ≠ 0 := by
  rw [volume_dyadicBox]
  exact pow_ne_zero _ (by simpa using Q.2.property)

private theorem dyadicBox_volume_ne_top (Q : CubeValue d) : volume (dyadicBox Q) ≠ ∞ := by
  rw [volume_dyadicBox]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

include hG in
private theorem volume_dyadicAncestor (q : G.Index) (n : ℕ) :
    volume (B (dyadicAncestor G q n)) = ((2 : ℝ≥0∞) ^ d) ^ n * volume (B q) := by
  induction n with
  | zero => simp [dyadicAncestor, dyadicAncestorValue]
  | succ n ih =>
      change volume (B (G.parent^[n + 1] q)) = _
      change volume (B (G.parent^[n] q)) = _ at ih
      rw [Function.iterate_succ_apply', volume_dyadicParent G hG, ih, pow_succ']
      exact (mul_assoc _ _ _).symm

private theorem one_lt_dyadicVolumeRatio (hd : 0 < d) : 1 < (2 : ℝ≥0∞) ^ d :=
  one_lt_pow₀ (by norm_num) hd.ne'

include hG in
private theorem volume_lt_volume_dyadicAncestor (hd : 0 < d)
    (q : G.Index) {n : ℕ} (hn : 0 < n) :
    volume (B q) < volume (B (dyadicAncestor G q n)) := by
  rw [volume_dyadicAncestor G hG]
  simpa only [one_mul] using ENNReal.mul_lt_mul_left
    (dyadicBox_volume_ne_zero (G.cube q)) (dyadicBox_volume_ne_top (G.cube q))
    (one_lt_pow₀ (one_lt_dyadicVolumeRatio hd) hn.ne')

include hG in
private theorem ancestor_of_inter_of_level_lt {q r : G.Index}
    (h : G.level q < G.level r) (hi : (B q ∩ B r).Nonempty) :
    ∃ n : ℕ, 0 < n ∧ dyadicAncestor G q n = r :=
  ⟨(G.level r - G.level q).toNat, by omega, dyadicAncestor_of_inter G hG q r h.le hi⟩

include hG in
theorem dyadicStoppingCubes_iff_maximal (hd : 0 < d) (S : Set G.Index)
    (f : Point d → E) (t : ℝ≥0) (q : G.Index) :
    q ∈ dyadicStoppingCubes G S f t ↔
      q ∈ S ∧ (t : ℝ≥0∞) < dyadicAbsAverage f (G.cube q) ∧
        ∀ r ∈ S, B q ⊆ B r → r ≠ q → dyadicAbsAverage f (G.cube r) ≤ t := by
  constructor
  · rintro ⟨hqS, hq, hmax⟩
    refine ⟨hqS, hq, ?_⟩
    intro r hrS hsubset hne
    have hx := cubeLower_mem_dyadicBox (G.cube q)
    have hi : (B q ∩ B r).Nonempty := ⟨_, hx, hsubset hx⟩
    have hlt : G.level q < G.level r := by
      rcases lt_trichotomy (G.level q) (G.level r) with h | h | h
      · exact h
      · exact False.elim (hne ((hG.partition (G.level r) _).unique ⟨rfl, hsubset hx⟩ ⟨h, hx⟩))
      · have hi' : (B r ∩ B q).Nonempty := ⟨_, hsubset hx, hx⟩
        obtain ⟨n, hn, heq⟩ := ancestor_of_inter_of_level_lt G hG h hi'
        have hv := volume_lt_volume_dyadicAncestor G hG hd r hn
        rw [heq] at hv
        exact False.elim ((not_lt_of_ge (measure_mono hsubset)) hv)
    obtain ⟨n, hn, heq⟩ := ancestor_of_inter_of_level_lt G hG hlt hi
    subst r
    exact hmax n hn hrS
  · rintro ⟨hqS, hq, hmax⟩
    refine ⟨hqS, hq, ?_⟩
    intro n hn hnS
    obtain ⟨hlevel, hsubset⟩ := dyadicAncestor_spec G hG q n
    refine hmax _ hnS hsubset fun heq => ?_
    change dyadicAncestor G q n = q at heq
    rw [heq] at hlevel
    omega

theorem lt_dyadicMaximalOn_iff (S : Set G.Index) (f : Point d → E) (x : Point d)
    (t : ℝ≥0∞) : t < dyadicMaximalOn G S f x ↔
      ∃ q ∈ S, x ∈ B q ∧ t < dyadicAbsAverage f (G.cube q) := by
  simp only [dyadicMaximalOn, dyadicMaximalOnValue, lt_iSup_iff, Subtype.exists, exists_prop]

private theorem dyadicMaximalOn_univ (f : Point d → E) (x : Point d) :
    dyadicMaximalOn G univ f x = dyadicMaximal G f x := by
  unfold dyadicMaximalOn dyadicMaximalOnValue dyadicMaximal dyadicMaximalValue
  exact le_antisymm
    (iSup_le fun q => le_iSup_of_le q.1 le_rfl)
    (iSup_le fun q => le_iSup_of_le ⟨q, mem_univ q⟩ le_rfl)

include hG in
theorem measurable_dyadicMaximalOn (S : Set G.Index) (f : Point d → E) :
    Measurable (dyadicMaximalOn G S f) := by
  let _ := hG.countable
  apply measurable_of_Ioi
  intro t
  have heq : (dyadicMaximalOn G S f) ⁻¹' Ioi t =
      ⋃ q : {q // q ∈ S ∧ t < dyadicAbsAverage f (G.cube q)}, B q.1 := by
    ext x
    simp only [mem_preimage, mem_Ioi, lt_dyadicMaximalOn_iff, mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨q, hq, hx, ht⟩
      exact ⟨q, ⟨hq, ht⟩, hx⟩
    · rintro ⟨q, ⟨hq, ht⟩, hx⟩
      exact ⟨q, hq, hx, ht⟩
  rw [heq]
  exact MeasurableSet.iUnion fun q => measurableSet_dyadicBox (G.cube q.1)

include hG in
theorem measurable_dyadicMaximal (f : Point d → E) : Measurable (dyadicMaximal G f) := by
  rw [← funext (dyadicMaximalOn_univ G f)]
  exact measurable_dyadicMaximalOn G hG univ f

variable {G} {S : Set G.Index} {f : Point d → E} {t : ℝ≥0}

private theorem dyadicStoppingCubes_pairwiseDisjoint (hG : IsDyadicGrid G) :
    (dyadicStoppingCubes G S f t).PairwiseDisjoint B := by
  intro q hq r hr hne
  by_contra hdisj
  have hi := not_disjoint_iff_nonempty_inter.mp hdisj
  rcases lt_trichotomy (G.level q) (G.level r) with h | h | h
  · obtain ⟨n, hn, heq⟩ := ancestor_of_inter_of_level_lt G hG h hi
    subst r
    exact hr.2.1.not_ge (hq.2.2 n hn hr.1)
  · obtain ⟨x, hxq, hxr⟩ := hi
    exact hne ((hG.partition (G.level r) x).unique ⟨h, hxq⟩ ⟨rfl, hxr⟩)
  · have hi' : (B r ∩ B q).Nonempty := by simpa only [inter_comm] using hi
    obtain ⟨n, hn, heq⟩ := ancestor_of_inter_of_level_lt G hG h hi'
    subst q
    exact hq.2.1.not_ge (hr.2.2 n hn hq.1)

private theorem exists_dyadicStoppingCube (hG : IsDyadicGrid G)
    (q : G.Index) (hqS : q ∈ S) (hq : (t : ℝ≥0∞) < dyadicAbsAverage f (G.cube q))
    (N : ℕ) (hN : ∀ n > N, dyadicAncestor G q n ∈ S →
      dyadicAbsAverage f (G.cube (dyadicAncestor G q n)) ≤ t) :
    ∃ r ∈ dyadicStoppingCubes G S f t, B q ⊆ B r := by
  classical
  let P (n : ℕ) := dyadicAncestor G q n ∈ S ∧
    (t : ℝ≥0∞) < dyadicAbsAverage f (G.cube (dyadicAncestor G q n))
  let n := Nat.findGreatest P N
  have hzero : P 0 := ⟨hqS, hq⟩
  have hn : P n := Nat.findGreatest_spec (Nat.zero_le N) hzero
  refine ⟨dyadicAncestor G q n, ⟨hn.1, hn.2, ?_⟩, (dyadicAncestor_spec G hG q n).2⟩
  intro m hm hmS
  by_contra! hmavg
  have hnm : dyadicAncestor G q (m + n) = dyadicAncestor G (dyadicAncestor G q n) m :=
    Function.iterate_add_apply _ _ _ _
  have hP : P (m + n) := by
    change dyadicAncestor G q (m + n) ∈ S ∧ _
    exact ⟨hnm.symm ▸ hmS, hnm.symm ▸ hmavg⟩
  by_cases hle : m + n ≤ N
  · have hle' : m + n ≤ n := Nat.le_findGreatest hle hP
    omega
  · exact hP.2.not_ge (hN _ (by omega) hP.1)

private theorem dyadicMaximalOn_stopping_of_bounded (hG : IsDyadicGrid G)
    (hbound : ∀ q ∈ S, ∃ N : ℕ, ∀ n > N, dyadicAncestor G q n ∈ S →
      dyadicAbsAverage f (G.cube (dyadicAncestor G q n)) ≤ t) :
    IsDyadicStoppingPartition G S f t {x | (t : ℝ≥0∞) < dyadicMaximalOn G S f x} := by
  let _ := hG.countable
  let T := dyadicStoppingCubes G S f t
  have hd : T.PairwiseDisjoint B := dyadicStoppingCubes_pairwiseDisjoint hG
  have heq : (⋃ q : T, B q.1) = {x | (t : ℝ≥0∞) < dyadicMaximalOn G S f x} := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, lt_dyadicMaximalOn_iff]
    constructor
    · rintro ⟨q, hx⟩
      exact ⟨q.1, q.2.1, hx, q.2.2.1⟩
    · rintro ⟨q, hqS, hx, hq⟩
      obtain ⟨N, hN⟩ := hbound q hqS
      obtain ⟨r, hr, hrs⟩ := exists_dyadicStoppingCube hG q hqS hq N hN
      exact ⟨⟨r, hr⟩, hrs hx⟩
  refine ⟨Set.to_countable T, hd, heq, ?_⟩
  rw [← heq]
  have hdisjoint : Pairwise fun i j : T => Disjoint (B i.1) (B j.1) :=
    fun i j hij => hd i.2 j.2 (fun he => hij (Subtype.ext he))
  exact (measure_iUnion hdisjoint (fun q : T => measurableSet_dyadicBox (G.cube q.1))).symm

private theorem dyadicStoppingCube_average_le (hG : IsDyadicGrid G) {q : G.Index}
    (hq : q ∈ dyadicStoppingCubes G S f t) (hp : G.parent q ∈ S) :
    dyadicAbsAverage f (G.cube q) ≤ (2 : ℝ≥0∞) ^ d * t := by
  have hpavg : dyadicAbsAverage f (G.cube (G.parent q)) ≤ t := hq.2.2 1 Nat.one_pos hp
  change (∫⁻ x in B (G.parent q), ‖f x‖ₑ) / volume (B (G.parent q)) ≤ _ at hpavg
  change (∫⁻ x in B q, ‖f x‖ₑ) / volume (B q) ≤ _
  rw [ENNReal.div_le_iff (dyadicBox_volume_ne_zero (G.cube (G.parent q)))
    (dyadicBox_volume_ne_top (G.cube (G.parent q)))] at hpavg
  rw [ENNReal.div_le_iff (dyadicBox_volume_ne_zero (G.cube q))
    (dyadicBox_volume_ne_top (G.cube q))]
  calc
    (∫⁻ x in B q, ‖f x‖ₑ) ≤ ∫⁻ x in B (G.parent q), ‖f x‖ₑ :=
      lintegral_mono_set (hG.subset_parent q)
    _ ≤ (t : ℝ≥0∞) * volume (B (G.parent q)) := hpavg
    _ = (2 : ℝ≥0∞) ^ d * t * volume (B q) := by
      rw [volume_dyadicParent G hG]
      ac_rfl

private theorem dyadicStoppingCubes_volume_sum_le (hG : IsDyadicGrid G) (ht : 0 < t)
    {A : Set (Point d)} (hA : ∀ q ∈ S, B q ⊆ A) :
    (∑' q : dyadicStoppingCubes G S f t, volume (B q.1)) ≤
      (t : ℝ≥0∞)⁻¹ * ∫⁻ x in A, ‖f x‖ₑ := by
  let _ := hG.countable
  let T := dyadicStoppingCubes G S f t
  have ht' : (0 : ℝ≥0∞) < t := by exact_mod_cast ht
  have hd : T.PairwiseDisjoint B := dyadicStoppingCubes_pairwiseDisjoint hG
  have hsingle (q : T) :
      volume (B q.1) ≤ (t : ℝ≥0∞)⁻¹ * ∫⁻ x in B q.1, ‖f x‖ₑ := by
    have hq := q.2.2.1
    change (t : ℝ≥0∞) < (∫⁻ x in B q.1, ‖f x‖ₑ) / volume (B q.1) at hq
    have hmul := (ENNReal.lt_div_iff_mul_lt (Or.inl (dyadicBox_volume_ne_zero _))
      (Or.inl (dyadicBox_volume_ne_top _))).mp hq
    rw [mul_comm, ← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (Or.inl ht'.ne') (Or.inl ENNReal.coe_ne_top)).mpr
      (by simpa only [mul_comm] using hmul.le)
  calc
    (∑' q : T, volume (B q.1)) ≤ ∑' q : T, (t : ℝ≥0∞)⁻¹ * ∫⁻ x in B q.1, ‖f x‖ₑ :=
      ENNReal.tsum_le_tsum hsingle
    _ = (t : ℝ≥0∞)⁻¹ * ∫⁻ x in ⋃ q : T, B q.1, ‖f x‖ₑ := by
      rw [ENNReal.tsum_mul_left, lintegral_iUnion (fun q : T => measurableSet_dyadicBox (G.cube q.1))
        (fun i j hij => hd i.2 j.2 (Subtype.val_injective.ne hij))]
    _ ≤ _ := mul_le_mul_right (lintegral_mono_set (iUnion_subset fun q : T => hA q.1 q.2.1)) _

variable (G)

include hG in
theorem dyadicMaximal_stopping (f : Point d → E) (t : ℝ≥0) (ht : 0 < t)
    (hdecay : ∀ q : G.Index, Tendsto
      (fun n : ℕ => dyadicAbsAverage f (G.cube (dyadicAncestor G q n))) atTop (𝓝 0)) :
    IsDyadicStoppingPartition G univ f t {x | (t : ℝ≥0∞) < dyadicMaximal G f x} ∧
      ∀ q ∈ dyadicStoppingCubes G univ f t,
        dyadicAbsAverage f (G.cube q) ≤ (2 : ℝ≥0∞) ^ d * t := by
  refine ⟨?_, fun q hq => dyadicStoppingCube_average_le hG hq (mem_univ (G.parent q))⟩
  simp_rw [← dyadicMaximalOn_univ G f]
  apply dyadicMaximalOn_stopping_of_bounded hG
  intro q _
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (ENNReal.tendsto_nhds_zero.mp (hdecay q) _ (ENNReal.coe_pos.mpr ht))
  exact ⟨N, fun n hn _ => hN n hn.le⟩

include hG in
theorem dyadicMaximalOn_descendants_stopping (q : G.Index) (f : Point d → E) (t : ℝ≥0)
    (ht : 0 < t) :
    let S := dyadicDescendants G q
    let T := dyadicStoppingCubes G S f t
    IsDyadicStoppingPartition G S f t {x | (t : ℝ≥0∞) < dyadicMaximalOn G S f x} ∧
      (∀ r ∈ T, r ≠ q → dyadicAbsAverage f (G.cube r) ≤ (2 : ℝ≥0∞) ^ d * t) ∧
      (∑' r : T, volume (B r.1)) ≤ (t : ℝ≥0∞)⁻¹ * ∫⁻ x in B q, ‖f x‖ₑ := by
  refine ⟨dyadicMaximalOn_stopping_of_bounded hG ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨N, hN⟩ := hr
    refine ⟨N, fun n hn hm => ?_⟩
    obtain ⟨m, hm⟩ := hm
    have hNr := (dyadicAncestor_spec G hG r N).1
    have hnr := (dyadicAncestor_spec G hG r n).1
    have hmr := (dyadicAncestor_spec G hG (dyadicAncestor G r n) m).1
    change dyadicAncestor G r N = q at hN
    change dyadicAncestor G (dyadicAncestor G r n) m = q at hm
    rw [hN] at hNr
    rw [hm, hnr] at hmr
    omega
  · intro r hr hne
    apply dyadicStoppingCube_average_le hG hr
    obtain ⟨n, hn⟩ := hr.1
    cases n with
    | zero => exact False.elim (hne hn)
    | succ n =>
        refine ⟨n, ?_⟩
        change G.parent^[n + 1] r = q at hn
        rw [Function.iterate_succ_apply] at hn
        exact hn
  · apply dyadicStoppingCubes_volume_sum_le hG ht
    rintro r ⟨n, hn⟩
    change dyadicAncestor G r n = q at hn
    simpa only [hn] using (dyadicAncestor_spec G hG r n).2

theorem localDyadicMaximal_stopping (Q : CubeValue d) (f : Point d → E) (t : ℝ≥0)
    (ht : 0 < t) (hQ : dyadicAbsAverage f Q ≤ t) :
    let G := topDyadicGrid Q
    let S := dyadicDescendants G (0, fun _ => 0)
    let T := dyadicStoppingCubes G S f t
    IsDyadicStoppingPartition G S f t {x | (t : ℝ≥0∞) < localDyadicMaximal Q f x} ∧
      (∀ r ∈ T, dyadicAbsAverage f (G.cube r) ≤ (2 : ℝ≥0∞) ^ d * t) ∧
      (∑' r : T, volume (dyadicBox (G.cube r.1))) ≤
        (t : ℝ≥0∞)⁻¹ * ∫⁻ x in dyadicBox Q, ‖f x‖ₑ := by
  obtain ⟨hpartition, hparent, hsum⟩ := dyadicMaximalOn_descendants_stopping
    (topDyadicGrid Q) (top_isDyadicGrid Q) (0, fun _ => 0) f t ht
  refine ⟨hpartition, ?_, ?_⟩
  · intro r hr
    refine hparent r hr fun heq => ?_
    subst r
    exact hr.2.1.not_ge (by simpa only [topDyadicGrid_root] using hQ)
  · simpa only [topDyadicGrid_root] using hsum

theorem localDyadicMaximal_weak_one (Q : CubeValue d) (f : Point d → E) (t : ℝ≥0)
    (ht : 0 < t) :
    volume {x | (t : ℝ≥0∞) < localDyadicMaximal Q f x} ≤
      (t : ℝ≥0∞)⁻¹ * ∫⁻ x in dyadicBox Q, ‖f x‖ₑ := by
  obtain ⟨hpartition, _, hsum⟩ := dyadicMaximalOn_descendants_stopping
    (topDyadicGrid Q) (top_isDyadicGrid Q) (0, fun _ => 0) f t ht
  have hvolume := hpartition.2.2.2
  change _ = volume {x | (t : ℝ≥0∞) < localDyadicMaximal Q f x} at hvolume
  rw [← hvolume]
  simpa only [topDyadicGrid_root] using hsum

include hG in
theorem tendsto_dyadicAbsAverage_ancestor (hd : 0 < d) (f : Point d → E)
    (hf : HasFiniteIntegral f volume) (q : G.Index) :
    Tendsto (fun n : ℕ => dyadicAbsAverage f (G.cube (dyadicAncestor G q n))) atTop (𝓝 0) := by
  have hpow := ENNReal.tendsto_pow_atTop_nhds_top_iff.mpr (one_lt_dyadicVolumeRatio hd)
  have hvol : Tendsto (fun n : ℕ => volume (B (dyadicAncestor G q n))) atTop (𝓝 ∞) := by
    rw [show (fun n : ℕ => volume (B (dyadicAncestor G q n))) =
      (fun n : ℕ => ((2 : ℝ≥0∞) ^ d) ^ n * volume (B q)) from
        funext (volume_dyadicAncestor G hG q)]
    simpa only [ENNReal.top_mul (dyadicBox_volume_ne_zero (G.cube q))] using
      ENNReal.Tendsto.mul_const (b := volume (B q)) hpow (Or.inl ENNReal.top_ne_zero)
  have hlarge := ENNReal.Tendsto.const_div (a := ∫⁻ x, ‖f x‖ₑ) hvol
    (Or.inr (ne_of_lt hf))
  rw [ENNReal.div_top] at hlarge
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlarge (fun _ => zero_le) ?_
  intro n
  exact ENNReal.div_le_div_right
    (by simpa only [Measure.restrict_univ] using
      (lintegral_mono_set (μ := volume) (f := fun x => ‖f x‖ₑ)
        (subset_univ (B (dyadicAncestor G q n))))) _

include hG in
theorem dyadicMaximal_volume_sum (f : Point d → E) (t : ℝ≥0) (ht : 0 < t) :
    (∑' q : dyadicStoppingCubes G univ f t, volume (B q.1)) ≤
      (t : ℝ≥0∞)⁻¹ * ∫⁻ x, ‖f x‖ₑ := by
  simpa only [Measure.restrict_univ] using dyadicStoppingCubes_volume_sum_le
    (S := univ) (f := f) hG ht (A := univ) (fun _ _ => subset_univ _)

include hG in
theorem dyadicMaximal_weak_one (hd : 0 < d) (f : Point d → E)
    (hf : HasFiniteIntegral f volume) (t : ℝ≥0) (ht : 0 < t) :
    volume {x | (t : ℝ≥0∞) < dyadicMaximal G f x} ≤ (t : ℝ≥0∞)⁻¹ * ∫⁻ x, ‖f x‖ₑ := by
  have hp := (dyadicMaximal_stopping G hG f t ht
    (tendsto_dyadicAbsAverage_ancestor G hG hd f hf)).1
  exact hp.2.2.2 ▸ dyadicMaximal_volume_sum G hG f t ht

theorem standardDyadicMaximal_weak_one (hd : 0 < d) (f : Point d → E)
    (hf : Integrable f volume) (t : ℝ≥0) (ht : 0 < t) :
    volume {x | (t : ℝ≥0∞) < dyadicMaximal (standardDyadicGrid d) f x} ≤
      (t : ℝ≥0∞)⁻¹ * eLpNorm f 1 volume := by
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
  exact dyadicMaximal_weak_one _ (standard_isDyadicGrid d) hd f hf.hasFiniteIntegral t ht

theorem dyadicAbsAverage_of_nonneg (h : Point d → ℝ) (hh : LocallyIntegrable h volume)
    (hn : 0 ≤ᵐ[(volume : Measure (Point d))] h) (Q : CubeValue d) :
    dyadicAbsAverage h Q = ENNReal.ofReal (dyadicAverage h Q) := by
  have hlocal := (hh.integrableOn_isCompact (isCompact_cubeSet Q)).congr_set_ae (dyadicBox_ae_eq Q)
  have hnonneg : 0 ≤ᵐ[(volume : Measure (Point d)).restrict (dyadicBox Q)] h :=
    ae_mono Measure.restrict_le_self hn
  have htop := dyadicBox_volume_ne_top Q
  have hpos := ENNReal.toReal_pos (dyadicBox_volume_ne_zero Q) htop
  change (∫⁻ x in dyadicBox Q, ‖h x‖ₑ) / volume (dyadicBox Q) =
    ENNReal.ofReal ((volume (dyadicBox Q)).toReal⁻¹ * ∫ x in dyadicBox Q, h x)
  rw [lintegral_enorm_of_ae_nonneg hnonneg, ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
    ofReal_integral_eq_lintegral_ofReal hlocal hnonneg, ENNReal.ofReal_inv_of_pos hpos,
    ENNReal.ofReal_toReal htop, ENNReal.div_eq_inv_mul]

end

end AN06.Geometry
