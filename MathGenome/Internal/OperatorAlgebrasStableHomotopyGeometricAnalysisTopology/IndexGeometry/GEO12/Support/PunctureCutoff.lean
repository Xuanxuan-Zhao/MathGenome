import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PunctureCutoff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PunctureCenter
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PunctureTruncation
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IsLUB

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace IndexGeometry.GEO12.YM.Puncture
open Gauge CurvatureRegularityD0202

variable {n : ℕ} {G : StructureGroup n} {p : Patch}

lemma ballIntegral_zero {f : V → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : IntegrableOn f (ball 0 R)) :
    Tendsto (fun r => ∫ z in ball (0 : V) r, f z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have small : Tendsto (fun r : ℝ => volume (ball (0 : V) r)) (𝓝[>] 0) (𝓝 0) := by
    have hp : Tendsto (fun r : ℝ => r ^ 4) (𝓝[>] 0) (𝓝 0) := by
      have hh : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hh.pow 4
    have ht := ENNReal.Tendsto.mul_const (b := volume (ball (0 : V) 1))
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hp) (Or.inr measure_ball_lt_top.ne)
    rw [ENNReal.ofReal_zero, zero_mul] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [Measure.addHaar_ball volume _ (le_of_lt hr)]
    simp [V]
  have hm : Tendsto ((volume.restrict (ball (0 : V) R)) ∘ fun r => ball 0 r)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply small.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with r hr
    simp only [Function.comp_apply, Measure.restrict_apply measurableSet_ball,
      inter_eq_self_of_subset_left (ball_subset_ball (le_of_lt hr))]
  apply (Integrable.tendsto_setIntegral_nhds_zero hf hm).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with r hr
  rw [Measure.restrict_restrict_of_subset (ball_subset_ball (le_of_lt hr))]

namespace Data
variable (d : Data p G)

lemma energy_nonneg (z : V) : 0 ≤ d.energy z :=
  mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)

/-- Filling in a value of the density at the puncture leaves finite energy unchanged. -/
lemma integrableOn_deleted_iff {R : ℝ} :
    IntegrableOn d.energy (ball 0 R \ {0}) ↔ IntegrableOn d.energy (ball 0 R) :=
  integrableOn_congr_set_ae (sdiff_null_ae_eq_self (measure_singleton _))

lemma shrink (hi : IntegrableOn d.energy (ball 0 p.R)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ R < p.R ∧ (∫ z in ball 0 R, d.energy z) < ε := by
  have h := (ballIntegral_zero p.pos hi).eventually (gt_mem_nhds hε)
  have hh : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < p.R ∧ (∫ z in ball 0 r, d.energy z) < ε := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds p.pos), h]
      with r hr hr' he using ⟨hr, hr', he⟩
  exact hh.exists

/-- A ball of radius r/4 around any point in the double shell avoids zero
and stays inside B(0,3r). The local center estimate therefore controls all
these points by the energy of a single shrinking ball. -/
lemma decay_of_integrable (hi : IntegrableOn d.energy (ball 0 p.R)) : d.decay := by
  obtain ⟨C, ε, a, hc, he, ha, estimate⟩ := center d hi
  intro η hη
  obtain ⟨R,hR,hr,small⟩ := d.shrink hi (show 0 < min ε ((η/(16*C))^2) from
    lt_min he (by positivity))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show 0 < min (a/3) (R/3) from lt_min (by positivity) (by positivity)))] with r h h'
  have hpos : 0 < r := h
  obtain ⟨hra,hrR⟩ := lt_min_iff.mp (show r < min (a/3) (R/3) from h')
  intro z zl zu
  have sub : ball z (r/4) ⊆ ball 0 (min a R) \ {0} := by
    intro w hw
    have hw' := mem_ball.mp hw
    constructor
    · rw [mem_ball]
      have hd := dist_triangle w z 0
      simp only [dist_zero_right] at hd ⊢
      exact lt_min (by linarith) (by linarith)
    · rintro (rfl : w = 0)
      rw [dist_zero_left] at hw'
      linarith
  have sb := (sub.trans sdiff_subset).trans (ball_subset_ball (min_le_right _ _))
  have hle := setIntegral_mono_set (hi.mono_set (ball_subset_ball hr.le))
    (ae_of_all _ d.energy_nonneg) (ae_of_all _ (fun w => @sb w))
  obtain ⟨e₁,e₂⟩ := lt_min_iff.mp (hle.trans_lt small)
  have est := estimate z (r/4) (by positivity) (by linarith)
    (sub.trans (sdiff_subset_sdiff (ball_subset_ball (min_le_min le_rfl hr.le)) Subset.rfl)) e₁
  have hs := (Real.sqrt_lt' (by positivity : 0 < η/(16*C))).mpr e₂
  have b := (lt_div_iff₀ (by positivity : 0 < 16*C)).mp hs
  linarith

/-- Supremum formulation of shell decay. The same bound also proves that
the set whose real supremum is taken is eventually bounded above. -/
lemma tendsto_shell_sup (hi : IntegrableOn d.energy (ball 0 p.R)) :
    let values := fun r : ℝ => (d.magnitude ∘ p.e) '' {z : V | r/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2*r}
    (∀ᶠ r in 𝓝[>] (0 : ℝ), BddAbove (values r)) ∧
      Tendsto (fun r => r^2 * sSup (values r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro values
  have upper (η : ℝ) (hη : 0 < η) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ η / r^2 ∈ upperBounds (values r) := by
    filter_upwards [self_mem_nhdsWithin, d.decay_of_integrable hi η hη] with r hr bound
    change 0 < r at hr
    refine ⟨hr, ?_⟩
    rintro _ ⟨z, ⟨lo, up⟩, rfl⟩
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (bound z lo up).le
  refine ⟨(upper 1 one_pos).mono fun _ h => ⟨_, h.2⟩, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [upper (ε/2) (half_pos hε)] with r h
  obtain ⟨hr, ub⟩ := h
  have hn : 0 ≤ sSup (values r) := by
    apply Real.sSup_nonneg
    rintro _ ⟨z, _, rfl⟩
    simp only [Function.comp_apply, magnitude]
    split
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg _) hn)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [mul_comm, ← le_div_iff₀ (by positivity)]
  exact Real.sSup_le ub (by positivity)

end Data

def shell (r : ℝ) := {z : V | r/2 ≤ ‖z‖ ∧ ‖z‖ ≤ r}

lemma shell_measurable (r : ℝ) : MeasurableSet (shell r) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

lemma shell_sub (r : ℝ) : shell r ⊆ closedBall 0 r := by
  intro z hz
  simpa only [mem_closedBall, dist_zero_right] using hz.2

lemma shell_energy {r δ : ℝ} (hr : 0 < r) (hd : 0 ≤ δ) {E : V → ℝ}
    (hi : IntegrableOn E (shell r))
    (bound : ∀ z ∈ shell r, r^4 * E z ≤ δ) :
    (∫ z in shell r, E z) ≤ volume.real (ball (0 : V) 1) * δ := by
  have fin : volume (shell r) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono (shell_sub r)) measure_closedBall_lt_top).ne
  calc
    _ ≤ ∫ _z in shell r, δ / r^4 := by
      apply setIntegral_mono_on hi (integrableOn_const fin) (shell_measurable r)
      intro z hz
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact bound z hz
    _ = volume.real (shell r) * (δ/r^4) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ volume.real (closedBall (0 : V) r) * (δ/r^4) :=
      mul_le_mul_of_nonneg_right (measureReal_mono (shell_sub r) measure_closedBall_lt_top.ne) (by positivity)
    _ = _ := by
      rw [Measure.addHaar_real_closedBall volume _ hr.le]
      simp only [V,finrank_euclideanSpace, Fintype.card_fin]
      field_simp

namespace Data
variable (d : Data p G)

lemma total_energy {R r δ : ℝ} (hr : 0 < r) (hrR : r < R) (hd : 0 ≤ δ)
    (hi : IntegrableOn d.energy (ball 0 R)) {E : V → ℝ}
    (hE : IntegrableOn E (ball 0 R))
    (bound : ∀ z ∈ shell r, r^4 * E z ≤ δ)
    (off : ∀ z ∈ ball 0 R, z ∉ shell r → E z ≤ d.energy z) :
    (∫ z in ball 0 R, E z) ≤ (∫ z in ball 0 R, d.energy z) +
      volume.real (ball (0 : V) 1) * δ := by
  have sub := (shell_sub r).trans (closedBall_subset_ball hrR)
  have he := shell_energy hr hd (hE.mono_set sub) bound
  have hdiff := setIntegral_mono_on (hE.mono_set (sdiff_subset (t := shell r)))
    (hi.mono_set sdiff_subset) (measurableSet_ball.diff (shell_measurable r))
    (fun z hz => off z hz.1 hz.2)
  rw [setIntegral_sdiff (shell_measurable r) hE sub,
    setIntegral_sdiff (shell_measurable r) hi sub] at hdiff
  have hn : 0 ≤ ∫ z in shell r, d.energy z := integral_nonneg d.energy_nonneg
  linarith

/-- Reserve half the energy budget for the transition shell. The outer radius
is fixed before choosing how small the shell energy must be. -/
lemma assemble (hi : IntegrableOn d.energy (ball 0 p.R)) (dec : d.decay)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ R < p.R ∧ (∫ z in ball 0 R, d.energy z) < ε ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < R ∧ d.cutoff R r ε η := by
  obtain ⟨a,ha,app⟩ := d.truncation hi dec
  obtain ⟨S,hS,hp,hs⟩ := d.shrink hi (half_pos hε)
  let R := min S (a/2)
  have hr : 0 < R := lt_min hS (half_pos ha)
  have rs : R ≤ S := min_le_left _ _
  have ra : R < a := (min_le_right _ _).trans_lt (half_lt_self ha)
  have ri := hi.mono_set (ball_subset_ball (rs.trans hp.le))
  have e := (setIntegral_mono_set (hi.mono_set (ball_subset_ball hp.le))
    (ae_of_all _ d.energy_nonneg) (ae_of_all _ (fun z => @ball_subset_ball V _ 0 R S rs z))).trans_lt hs
  refine ⟨R,hr,rs.trans_lt hp,e.trans (half_lt_self hε),?_⟩
  intro η hη
  let v := volume.real (ball (0 : V) 1)
  have hv : 0 ≤ v := measureReal_nonneg
  let δ := min η (ε/2) / (v+1)
  have hd : 0 < δ := div_pos (lt_min hη (half_pos hε)) (by positivity)
  have hδ : v * δ < min η (ε/2) := by
    have hm : (v+1)*δ = min η (ε/2) := mul_div_cancel₀ _ (by positivity)
    linarith
  obtain ⟨hη',hε'⟩ := lt_min_iff.mp hδ
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr),
    app R hr ra δ hd] with r h h' ex
  obtain ⟨B,H,hb,lie,cur,zero,ext,int,bnd,off⟩ := ex
  refine ⟨h,h',B,H,hb,lie,cur,zero,ext,int,?_,?_⟩
  · exact (d.total_energy h h' hd.le ri int bnd off).trans_lt
      ((add_lt_add e hε').trans_eq (add_halves ε))
  · exact (shell_energy h hd.le (int.mono_set ((shell_sub r).trans
      (closedBall_subset_ball h'))) bnd).trans_lt hη'

/-- Choose a sequence of connections on a common ball. Each form is smooth
on a neighborhood of the closed half-ball, which contains all the shells. -/
lemma cutoff_sequence (hi : IntegrableOn d.energy (ball 0 p.R \ {0})) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ R < p.R ∧ (∫ z in ball 0 R, d.energy z) < ε ∧
    ∃ (r : ℕ → ℝ) (B : ℕ → Form p.M n 1) (H : ℕ → Form p.M n 2),
      let E := fun j z => p.density z * size p.g (H j) G (p.e z) ^ 2
      StrictAnti r ∧ Tendsto r atTop (𝓝[>] 0) ∧
      (∀ j, 0 < r j ∧ r j < R/2 ∧ SmoothOnForm (p.domain R) (B j) ∧
        (∀ x ∈ p.domain R, ∀ v, part (B j) x v ∈ G.lie) ∧
        Curvature (p.domain R) (B j) (H j) ∧
        (∀ z : V, ‖z‖ ≤ r j/2 → B j (p.e z) = 0) ∧ d.exterior (B j) R (r j) ∧
        IntegrableOn (E j) (ball 0 R) ∧ (∫ z in ball 0 R, E j z) < ε) ∧
      Tendsto (fun j => ∫ z in shell (r j), E j z) atTop (𝓝 0) := by
  have full := d.integrableOn_deleted_iff.mp hi
  obtain ⟨R, hR, hp, small, app⟩ := d.assemble full (d.decay_of_integrable full) ε hε
  obtain ⟨u, anti, pos, lim⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0 : ℝ)
  have lim' : Tendsto u atTop (𝓝 0) := lim.mono_right nhdsWithin_le_nhds
  have select (j : ℕ) : ∀ᶠ k in atTop, u k < R/2 ∧ d.cutoff R (u k) ε (u j) := by
    filter_upwards [lim'.eventually (gt_mem_nhds (half_pos hR)),
      lim.eventually (app (u j) (pos j))] with k hk h using ⟨hk, h.2.2⟩
  obtain ⟨φ, inc, good⟩ := extraction_forall_of_eventually select
  have ex (j : ℕ) := (good j).2
  unfold cutoff at ex
  choose B H h using ex
  refine ⟨R, hR, hp, small, u ∘ φ, B, H, anti.comp_strictMono inc,
    lim.comp inc.tendsto_atTop, ?_, ?_⟩
  · intro j
    obtain ⟨sm, lie, cur, zero, ext, int, total, _⟩ := h j
    exact ⟨pos _, (good j).1, sm, lie, cur, zero, ext, int, total⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim'
    · exact fun _ => integral_nonneg fun _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    · intro j
      obtain ⟨_, _, _, _, _, _, _, bound⟩ := h j
      exact bound.le

end Data
end IndexGeometry.GEO12.YM.Puncture

namespace IndexGeometry.GEO12.Support

/-- Finite energy gives uniform rescaled curvature decay and smooth
full-ball cutoffs in compatible exterior gauges (D02.04). -/
theorem punctureCutoff : Specs.IndexGeometry.GEO12.punctureCutoff := by
  intro n G p d hi
  have dec := d.decay_of_integrable hi
  exact ⟨dec, d.assemble hi dec⟩

end IndexGeometry.GEO12.Support
