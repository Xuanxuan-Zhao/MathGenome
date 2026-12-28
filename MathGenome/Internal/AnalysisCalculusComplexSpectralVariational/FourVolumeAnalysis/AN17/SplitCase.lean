import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.ConcentrationFunction
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.SplitCase
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Metric Topology Set

namespace FourVolumeAnalysis.AN17

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

private theorem positiveVariation {d : ℕ} (ν : Measure (E d)) [IsFiniteMeasure ν] :
    ν.toSignedMeasure.totalVariation = ν := by
  let J : JordanDecomposition (E d) :=
    { posPart := ν, negPart := 0, mutuallySingular := Measure.MutuallySingular.zero_right }
  have e : J.toSignedMeasure = ν.toSignedMeasure := by
    simp [JordanDecomposition.toSignedMeasure, J, Measure.toSignedMeasure_zero]
  rw [← e, SignedMeasure.totalVariation, JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  exact add_zero ν

private theorem omitted {d : ℕ} (ν : Measure (E d)) [IsFiniteMeasure ν]
    {s t : Set (E d)} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s ⊆ t) :
    ν.toSignedMeasure - ((ν.restrict s).toSignedMeasure + (ν.restrict tᶜ).toSignedMeasure) =
      (ν.restrict (t \ s)).toSignedMeasure := by
  have e : ν.restrict (t \ s) + (ν.restrict s + ν.restrict tᶜ) = ν := by
    rw [← add_assoc, add_comm _ (ν.restrict s), ← Measure.restrict_union' disjoint_sdiff_right hs,
        union_sdiff_cancel h, Measure.restrict_add_restrict_compl ht]
  apply sub_eq_iff_eq_add.mpr
  rw [← Measure.toSignedMeasure_add, ← Measure.toSignedMeasure_add]
  congr 1
  exact e.symm

theorem splitRestrictions : Specs.FourVolumeAnalysis.AN17.splitRestrictionsType := by
  intro d μ _ y r R hr hgap hann I O
  have err := fun j => omitted (μ j) (s := ball (y j) (r j)) isOpen_ball.measurableSet isOpen_ball.measurableSet
    (ball_subset_ball (hr j).le)
  refine ⟨?_, err, ?_⟩
  · intro L
    filter_upwards [hgap.eventually (eventually_ge_atTop L)] with j hj
    intro x hx z hz
    have hi := mem_closedBall.mp (closure_ball_subset_closedBall
      (Measure.support_restrict_subset hx).1)
    have ho := (Measure.support_restrict_subset hz).1
    rw [isOpen_ball.isClosed_compl.closure_eq] at ho
    have hz' : R j ≤ dist z (y j) := le_of_not_gt ho
    change L ≤ R j - r j at hj
    rw [dist_comm x z]
    linarith [dist_triangle z x (y j)]
  · apply hann.congr'
    filter_upwards with j
    dsimp [I, O]
    rw [err, positiveVariation, measureReal_restrict_apply_univ]

private theorem diagonalChoice (P : ℕ → ℕ → Prop) (h : ∀ n, ∀ᶠ j in atTop, P n j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, P n (φ n) := by
  have aux : ∀ n b : ℕ, ∃ j, b < j ∧ P n j :=
    fun n b => ((eventually_gt_atTop b).and (h n)).exists
  choose f hf using aux
  let φ : ℕ → ℕ := Nat.rec (f 0 0) (fun n k => f (n+1) k)
  refine ⟨φ, strictMono_nat_of_lt_succ (fun n => (hf (n+1) (φ n)).1), ?_⟩
  rintro (_ | n)
  · exact (hf 0 0).2
  · exact (hf (n+1) (φ n)).2

theorem splitCase : Specs.FourVolumeAnalysis.AN17.splitCaseType := by
  intro d μ _ m a Q _hm mass hQ ha _ha₀ _ham
  let k := fun n : ℕ => n + 1
  let K := fun n => k n + k n
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hK : Tendsto K atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hk
  let r := fun n => (k n : ℝ)
  let R := fun n => (K n : ℝ)
  have hr : ∀ n, 0 < r n ∧ r n < R n := by
    intro n
    have hp : 0 < (k n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    exact ⟨hp, by simpa [R, K, r] using hp⟩
  have tr : Tendsto r atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have gap : Tendsto (fun n => R n - r n) atTop atTop := by
    simpa [R, K, r] using tr
  let P := fun n j => ∃ y : E d,
    Q (k n) - ε n < (μ j).real (ball y (r n)) ∧
    (μ j).real (ball y (R n)) < Q (K n) + ε n
  have ev : ∀ n, ∀ᶠ j in atTop, P n j := by
    intro n
    have ep : 0 < ε n := Nat.one_div_pos_of_nat
    have kp : 0 < k n := Nat.succ_pos n
    filter_upwards [(hQ (k n) kp).eventually (lt_mem_nhds (sub_lt_self _ ep)),
      (hQ (K n) (Nat.add_pos_left kp _)).eventually (gt_mem_nhds (lt_add_of_pos_right _ ep))]
      with j hj hJ
    obtain ⟨y, hy⟩ := exists_lt_of_lt_ciSup
      (f := fun y : E d => (μ j).real (ball y (r n))) hj
    refine ⟨y, hy, lt_of_le_of_lt ?_ hJ⟩
    apply le_ciSup (f := fun z : E d => (μ j).real (ball z (R n))) _ y
    exact ⟨m, forall_mem_range.mpr fun z => (measureReal_mono (subset_univ _)).trans_eq (mass j)⟩
  obtain ⟨φ, hφ, hP⟩ := diagonalChoice P ev
  unfold P at hP
  choose y hy using hP
  refine ⟨φ, hφ, y, r, R, hr, tr, gap, ?_⟩
  let u := fun n => (μ (φ n)).real (ball (y n) (r n))
  let v := fun n => (μ (φ n)).real (ball (y n) (R n))
  have huv : u ≤ v := fun n => measureReal_mono (ball_subset_ball (hr n).2.le)
  have lo : Tendsto (fun n => Q (k n) - ε n) atTop (𝓝 a) := by
    simpa using (ha.comp hk).sub he
  have hi : Tendsto (fun n => Q (K n) + ε n) atTop (𝓝 a) := by
    simpa using (ha.comp hK).add he
  have hu : Tendsto u atTop (𝓝 a) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi (fun n => (hy n).1.le)
      (fun n => (huv n).trans (hy n).2.le)
  have hv : Tendsto v atTop (𝓝 a) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
      (fun n => (hy n).1.le.trans (huv n)) (fun n => (hy n).2.le)
  refine ⟨hu, ?_, ?_⟩
  · have hd := hv.sub hu
    rw [sub_self] at hd
    apply hd.congr'
    filter_upwards with n
    exact (measureReal_sdiff (ball_subset_ball (hr n).2.le) isOpen_ball.measurableSet).symm
  · apply (tendsto_const_nhds (x := m) |>.sub hv).congr'
    filter_upwards with n
    rw [measureReal_compl isOpen_ball.measurableSet, mass]

end FourVolumeAnalysis.AN17
