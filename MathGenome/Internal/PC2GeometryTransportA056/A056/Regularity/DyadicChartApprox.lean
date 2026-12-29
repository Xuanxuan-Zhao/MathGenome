import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DyadicChartApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Measure
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PolyhedralPush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.OrderedPrism
import Mathlib.Analysis.Calculus.Rademacher

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
namespace A056.DyadicChartApprox
variable {m : ℕ} {a : E m} {d : ℝ}

lemma cube_compact (a : E m) (d : ℝ) : IsCompact (cube a d) := by
  let s := fun i : Fin m => Icc (a i) (a i + d)
  have h : cube a d = WithLp.toLp 2 '' (univ.pi s) := by
    ext x
    constructor
    · exact fun hx => ⟨x.ofLp, fun i _ => hx i, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact fun i => hy i trivial
  rw [h]
  exact (isCompact_univ_pi fun i => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

lemma width_pos (hd : 0 < d) (j : ℕ) : 0 < width d j := by unfold width; positivity

lemma width_mul (d : ℝ) (j : ℕ) : (↑(2^j : ℕ) : ℝ) * width d j = d := by
  unfold width
  push_cast
  field_simp

lemma cell_sub (hd : 0 < d) {j : ℕ} (p : Index m j) : cell a d j p ⊆ cube a d := by
  intro x hx i
  have h := hx i
  change a i + (p i).val * width d j ≤ x i ∧
    x i ≤ a i + (p i).val * width d j + width d j at h
  have hw := width_pos hd j
  have hp : ((p i).val : ℝ) + 1 ≤ ↑(2^j : ℕ) := by exact_mod_cast (p i).isLt
  constructor
  · exact le_trans (le_add_of_nonneg_right (by positivity)) h.1
  · nlinarith [width_mul d j, mul_le_mul_of_nonneg_right hp hw.le]

lemma cells_cover (a : E m) (hd : 0 < d) (j : ℕ) : cube a d = ⋃ p, cell a d j p := by
  refine Subset.antisymm ?_ (iUnion_subset (cell_sub hd))
  intro x hx
  have hw := width_pos hd j
  have aux (i : Fin m) : ∃ k : Fin (2^j), x i ∈
      Icc (a i + k.val * width d j) (a i + k.val * width d j + width d j) := by
    let y := (x i - a i) / width d j
    have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr (hx i).1) hw.le
    by_cases h : ⌊y⌋₊ < 2^j
    · refine ⟨⟨_, h⟩, ?_, ?_⟩
      · linarith [(le_div_iff₀ hw).mp (Nat.floor_le hy)]
      · linarith [(div_lt_iff₀ hw).mp (Nat.lt_floor_add_one y)]
    · have hn : 0 < (2^j : ℕ) := by positivity
      refine ⟨⟨2^j - 1, by omega⟩, ?_⟩
      have hl : (↑(2^j : ℕ) : ℝ) ≤ y :=
        le_trans (by exact_mod_cast le_of_not_gt h) (Nat.floor_le hy)
      simp only [mem_Icc, Nat.cast_sub hn, Nat.cast_one]
      constructor <;> linarith [(le_div_iff₀ hw).mp hl, width_mul d j, (hx i).2]
  choose p hp using aux
  exact mem_iUnion.mpr ⟨p, hp⟩

lemma coord_null (i : Fin m) (c : ℝ) : volume {x : E m | x i = c} = 0 := by
  let S : AffineSubspace ℝ (E m) := {
    carrier := {x | x i = c}
    smul_vsub_vadd_mem' := by
      intro r x y z hx hy hz
      change r * (x i - y i) + z i = c
      simp only [mem_ofPred_eq] at hx hy hz
      simp [hx, hy, hz] }
  apply Measure.addHaar_affineSubspace volume S
  intro h
  have hx : (WithLp.toLp 2 (fun _ : Fin m => c+1) : E m) ∈ S := by rw [h]; trivial
  change c + 1 = c at hx
  linarith

lemma cells_disjoint (a : E m) (hd : 0 < d) (j : ℕ) :
    Pairwise (Function.onFun (AEDisjoint volume) (cell a d j)) := by
  have aux (p q : Index m j) (i : Fin m) (h : p i < q i) :
      AEDisjoint volume (cell a d j p) (cell a d j q) := by
    apply measure_mono_null _ (coord_null i (corner a d j q i))
    intro x hx
    have hp := (hx.1 i).2
    have hq := (hx.2 i).1
    change x i = corner a d j q i
    refine le_antisymm (hp.trans ?_) hq
    have hi : ((p i).val : ℝ) + 1 ≤ (q i).val := by exact_mod_cast h
    change a i + (p i).val * width d j + width d j ≤ a i + (q i).val * width d j
    linarith [mul_le_mul_of_nonneg_right hi (width_pos hd j).le]
  intro p q hpq
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hpq
  rcases lt_or_gt_of_ne hi with h | h
  · exact aux p q i h
  · exact (aux q p i h).symm

lemma cell_measure (a : E m) (hd : 0 < d) (j : ℕ) :
    volume.restrict (cube a d) = ∑ p, volume.restrict (cell a d j p) := by
  rw [cells_cover a hd j, Measure.restrict_iUnion_ae (cells_disjoint a hd j)
    (fun _ => (cube_compact _ _).measurableSet.nullMeasurableSet), Measure.sum_fintype]

def step (a : E m) (d : ℝ) (j : ℕ) (b : Index m j → ℤ) (x : E m) :=
  ∑ p, (cell a d j p).indicator (fun _ => b p) x

lemma step_ae (a : E m) (hd : 0 < d) (j : ℕ) (b : Index m j → ℤ) (p : Index m j) :
    ∀ᵐ x ∂volume.restrict (cell a d j p), step a d j b x = b p := by
  classical
  have hm : MeasurableSet (cell a d j p) := (cube_compact _ _).measurableSet
  have hv : ∀ᵐ x ∂volume.restrict (cell a d j p), ∀ q : Index m j, q ≠ p → x ∉ cell a d j q := by
    refine ae_all_iff.mpr fun q => (ae_restrict_iff' hm).mpr ?_
    by_cases h : q = p
    · simp [h]
    · rw [ae_iff]
      exact measure_mono_null (fun x hx => by simpa [h] using hx)
        (show volume (cell a d j p ∩ cell a d j q) = 0 from cells_disjoint a hd j (Ne.symm h))
  filter_upwards [hv, ae_restrict_mem hm] with x hx hx'
  unfold step
  rw [Finset.sum_eq_single p]
  · exact indicator_of_mem hx' _
  · exact fun q _ h => indicator_of_notMem (hx q h) _
  · simp

lemma step_int (a : E m) (hd : 0 < d) (j : ℕ) (b : Index m j → ℤ) :
    IntegrableOn (fun x => (step a d j b x : ℝ)) (cube a d) := by
  unfold IntegrableOn
  rw [cell_measure a hd j, integrable_finsetSum_measure]
  intro p _
  have : IsFiniteMeasure (volume.restrict (cell a d j p)) :=
    isFiniteMeasure_restrict.mpr (cube_compact _ _).measure_lt_top.ne
  exact (integrable_const (b p : ℝ)).congr ((step_ae a hd j b p).mono fun x hx => by simp [hx])

lemma width_zero (d : ℝ) : Tendsto (width d) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))

lemma cell_small (a : E m) (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ p : Index m j, ∀ x ∈ cell a d j p, dist x (corner a d j p) < δ := by
  let A := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap
  have h : Tendsto (fun j => ‖A‖ * width d j) atTop (𝓝 0) := by
    simpa using (width_zero d).const_mul ‖A‖
  filter_upwards [h.eventually (gt_mem_nhds hδ)] with j hj
  intro p x hx
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((A.le_opNorm (x - corner a d j p).ofLp).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg A))) hj
  apply (pi_norm_le_iff_of_nonneg (width_pos hd j).le).mpr
  intro i
  rw [Real.norm_eq_abs, abs_le]
  change -width d j ≤ x i - corner a d j p i ∧ x i - corner a d j p i ≤ width d j
  constructor <;> linarith [(hx i).1, (hx i).2, width_pos hd j]

lemma rounded_bound {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (u : α → ℤ) (hu : Integrable (fun x => (u x : ℝ)) μ) (c : ℝ) :
    (∫ x, |(round (⨍ y, (u y : ℝ) ∂μ) : ℝ) - u x| ∂μ) ≤
      4 * ∫ x, |(u x : ℝ) - c| ∂μ := by
  let r := ⨍ y, (u y : ℝ) ∂μ
  have hc : Integrable (fun x => |(u x : ℝ) - c|) μ := (hu.sub (integrable_const c)).abs
  have hr : (∫ _ : α, |r - c| ∂μ) ≤ ∫ x, |(u x : ℝ) - c| ∂μ := by
    refine le_trans (le_of_eq ?_) (abs_integral_le_integral_abs (f := fun x => (u x : ℝ) - c))
    rw [integral_sub hu (integrable_const c), integral_const, integral_const,
      ← measure_smul_average μ (fun x => (u x : ℝ)), ← smul_sub, smul_eq_mul,
      smul_eq_mul, abs_mul, abs_of_nonneg measureReal_nonneg]
  calc
    _ ≤ ∫ x, 2 * (|r - c| + |(u x : ℝ) - c|) ∂μ := by
      apply integral_mono ((integrable_const _).sub hu).abs (((integrable_const _).add hc).const_mul _)
      intro x
      change |(round r : ℝ) - u x| ≤ 2 * (|r - c| + |(u x : ℝ) - c|)
      have h := abs_sub_le r c (u x : ℝ)
      rw [abs_sub_comm c] at h
      have h' := abs_sub_le (round r : ℝ) r (u x : ℝ)
      rw [abs_sub_comm _ r] at h'
      linarith [round_le r (u x)]
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (integrable_const _) hc]
      linarith

lemma cell_bound (a : E m) (hd : 0 < d) (u : E m → ℤ)
    (hu : IntegrableOn (fun x => (u x : ℝ)) (cube a d))
    (g : E m → ℝ) (hg : IntegrableOn g (cube a d)) (η : ℝ)
    (j : ℕ) (p : Index m j) (hosc : ∀ x ∈ cell a d j p, dist (g x) (g (corner a d j p)) < η) :
    (∫ x in cell a d j p, |(step a d j (averageInt a d u j) x : ℝ) - u x|) ≤
      4 * ∫ x in cell a d j p, (|(u x : ℝ) - g x| + η) := by
  let μ := volume.restrict (cell a d j p)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (cube_compact _ _).measure_lt_top.ne
  have hu' : Integrable (fun x => (u x : ℝ)) μ := hu.mono_set (cell_sub hd p)
  have hg' : Integrable g μ := hg.mono_set (cell_sub hd p)
  let c := g (corner a d j p)
  refine le_trans (le_of_eq (integral_congr_ae ?_)) ((rounded_bound μ u hu' c).trans ?_)
  · filter_upwards [step_ae a hd j (averageInt a d u j) p] with x hx
    rw [hx]
    rfl
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply integral_mono_ae (hu'.sub (integrable_const c)).abs
      ((hu'.sub hg').abs.add (integrable_const η))
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet (cell a d j p) from
      (cube_compact _ _).measurableSet)] with x hx
    have h := hosc x hx
    rw [Real.dist_eq] at h
    exact (abs_sub_le _ (g x) c).trans (add_le_add le_rfl h.le)

theorem rounding : Spec.rounding := by
  intro m _ a d hd u hu
  let v := fun j => step a d j (averageInt a d u j)
  have hv (j : ℕ) : IntegrableOn (fun x => (v j x : ℝ)) (cube a d) := step_int a hd j _
  refine ⟨v, fun j => ⟨hv j, step_ae a hd j _⟩, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let μ := volume.restrict (cube a d)
  have hfin : volume (cube a d) ≠ ∞ := (cube_compact a d).measure_lt_top.ne
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin
  have : μ.Regular := Measure.Regular.restrict_of_measure_ne_top hfin
  have hu' : Integrable (fun x => (u x : ℝ)) μ := hu
  obtain ⟨g, _, happrox, hg, hgi⟩ :=
    hu'.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 16 by positivity)
  simp only [Real.norm_eq_abs] at happrox
  let η := ε / 16 / (μ.real univ + 1)
  have hη : 0 < η := by unfold η; positivity
  have hη' : μ.real univ * η ≤ ε / 16 := by
    have h : 0 < μ.real univ + 1 := by positivity
    calc
      _ ≤ (μ.real univ + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = _ := mul_div_cancel₀ _ h.ne'
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp
    ((cube_compact a d).uniformContinuousOn_of_continuous hg.continuousOn) η hη
  filter_upwards [cell_small a hd hδ] with j hj
  have hc (p : Index m j) : corner a d j p ∈ cube a d :=
    cell_sub hd p (fun _ => ⟨le_rfl, le_add_of_nonneg_right (width_pos hd j).le⟩)
  let e := fun x => |(v j x : ℝ) - u x|
  let r := fun x => |(u x : ℝ) - g x|
  have he : Integrable e μ := ((hv j).sub hu').abs
  have hr : Integrable r μ := (hu'.sub hgi).abs
  have hb : (∫ x, e x ∂μ) ≤ 4 * ∫ x, r x + η ∂μ := by
    have hci : Integrable (fun x => r x + η) μ := hr.add (integrable_const _)
    unfold μ at he hci ⊢
    rw [cell_measure a hd j] at he hci ⊢
    rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp he),
      integral_finsetSum_measure (integrable_finsetSum_measure.mp hci), Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => cell_bound a hd u hu g hgi η j p
      (fun x hx => hosc x (cell_sub hd p hx) _ (hc p) (hj p x hx))
  rw [integral_add hr (integrable_const η), integral_const, smul_eq_mul] at hb
  change dist (∫ x, e x ∂μ) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun x => abs_nonneg _))]
  change (∫ x, r x ∂μ) ≤ ε / 16 at happrox
  linarith

variable {j r : ℕ}

lemma norm_coord_bound {x : E r} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, ‖x i‖ ≤ b) :
    ‖x‖ ≤ (r + 1 : ℝ) * b := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _ : Fin r, b^2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _
    _ = r * b^2 := by simp
    _ ≤ _ := by rw [mul_pow]; gcongr; nlinarith [sq_nonneg (r : ℝ)]

lemma vertex_order (a : E m) (hd : 0 < d) (t : Tile m j) (i l : Fin (m+1)) (h : i ≤ l)
    (b : Fin m) : vertex a d j t i b ≤ vertex a d j t l b := by
  simp only [vertex, WithLp.ofLp_toLp]
  have := width_pos hd j
  split_ifs <;> first | linarith | omega

lemma vertex_cell (a : E m) (hd : 0 < d) (t : Tile m j) (i : Fin (m+1)) :
    vertex a d j t i ∈ cell a d j t.1 := by
  intro b
  simp only [vertex, WithLp.ofLp_toLp, mem_Icc]
  have := width_pos hd j
  split <;> constructor <;> linarith

lemma vertex_dist (a : E m) (hd : 0 < d) (t : Tile m j) (i l : Fin (m+1)) :
    ‖vertex a d j t i - vertex a d j t l‖ ≤ (m + 1 : ℝ) * width d j := by
  apply norm_coord_bound (width_pos hd j).le
  intro b
  rw [Real.norm_eq_abs, abs_le]
  change -width d j ≤ vertex a d j t i b - vertex a d j t l b ∧
    vertex a d j t i b - vertex a d j t l b ≤ width d j
  have hi := vertex_cell a hd t i b
  have hl := vertex_cell a hd t l b
  constructor <;> linarith [hi.1, hi.2, hl.1, hl.2]

def readRank (t : Tile m j) (k : Fin (m+1)) : E m →L[ℝ] ℝ :=
  if h : k.val < m then EuclideanSpace.proj (t.2.symm ⟨k.val, h⟩) else 0

lemma readRank_le (t : Tile m j) (k : Fin (m+1)) (x : E m) : ‖readRank t k x‖ ≤ ‖x‖ := by
  unfold readRank
  split
  · exact PiLp.norm_apply_le _ _
  · simp

lemma readRank_sub (t : Tile m j) (k i l : Fin (m+1)) :
    readRank t k (vertex a d j t i - vertex a d j t l) =
      (if k < i then width d j else 0) - (if k < l then width d j else 0) := by
  unfold readRank
  split
  · rename_i h
    change vertex a d j t i (t.2.symm ⟨k.val,h⟩) - vertex a d j t l (t.2.symm ⟨k.val,h⟩) = _
    simp [vertex]
  · simp [show ¬ k < i by omega, show ¬ k < l by omega]

lemma face_recover (t : Tile m j) (e : Fin (r+1) ↪o Fin (m+1)) (z : E r) (i : Fin r) :
    let v := vertex a d j t
    let w := ∑ l : Fin r, z l • (v (e l.succ) - v (e 0))
    readRank t (e i.castSucc) w - readRank t (e i.succ) w = width d j * z i := by
  dsimp only
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp [map_smul, readRank_sub, Fin.castSucc_lt_succ_iff, mul_comm]
  · intro l _ h
    have h' : i ≤ l ↔ i < l := le_iff_lt_or_eq.trans (or_iff_left (Ne.symm h))
    simp [map_smul, readRank_sub, Fin.castSucc_lt_succ_iff, h']
  · simp

lemma face_bounds (a : E m) (hd : 0 < d) (t : Tile m j) (e : Fin (r+1) ↪o Fin (m+1)) (z : E r) :
    let v := vertex a d j t
    let w := ∑ i : Fin r, z i • (v (e i.succ) - v (e 0))
    let C := ((m : ℝ) + 2)^2
    width d j * ‖z‖ ≤ C * ‖w‖ ∧ ‖w‖ ≤ C * width d j * ‖z‖ := by
  intro v w C
  have hr := Fintype.card_le_of_injective e e.injective
  simp only [Fintype.card_fin] at hr
  have hr' : (r : ℝ) ≤ m := by exact_mod_cast (show r ≤ m by omega)
  have hw := width_pos hd j
  constructor
  · have h : ‖width d j • z‖ ≤ (r + 1 : ℝ) * (2 * ‖w‖) := by
      apply norm_coord_bound (by positivity)
      intro i
      change ‖width d j * z i‖ ≤ _
      rw [← face_recover (a := a) t e z i, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (readRank_le _ _ _) (readRank_le _ _ _))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw, ← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by unfold C; nlinarith) (norm_nonneg w))
  · calc
      _ ≤ ∑ _ : Fin r, ‖z‖ * ((m + 1 : ℝ) * width d j) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le z i) (vertex_dist a hd t _ _) (norm_nonneg _) (norm_nonneg _)
      _ = (r * (m + 1 : ℝ)) * width d j * ‖z‖ := by simp; ring
      _ ≤ _ := by
        have hh : (r : ℝ) * (m + 1) ≤ C := by unfold C; nlinarith
        gcongr

def cutVertex (c x : E m) (h s : ℝ) : E m :=
  WithLp.toLp 2 fun i => c i + (Ioc 0 (x i - c i)).indicator (fun _ => h) s

lemma cut_hull {c x : E m} {h : ℝ} (hh : 0 < h) (hx : x ∈ cube c h)
    {S : Set (E m)} (hs : S.Finite) (hcut : ∀ s ∈ Ioc 0 h, cutVertex c x h s ∈ S) :
    x ∈ convexHull ℝ S := by
  have hi : IntegrableOn (cutVertex c x h) (Ioc 0 h) := by
    apply Integrable.of_eval_piLp
    intro i
    exact (integrable_const (c i)).add ((integrable_const h).indicator measurableSet_Ioc)
  have hav : (⨍ s in Ioc 0 h, cutVertex c x h s) = x := by
    rw [setAverage_eq, Real.volume_real_Ioc, sub_zero, max_eq_left hh.le]
    ext i
    rw [PiLp.smul_apply, eval_integral_piLp (integrable_piLp_iff.mp hi)]
    change h⁻¹ * (∫ s in Ioc 0 h, c i + (Ioc 0 (x i - c i)).indicator (fun _ => h) s) = x i
    rw [integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Ioc),
      setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (Ioc_subset_Ioc_right (by linarith [(hx i).2])),
      setIntegral_const, setIntegral_const, Real.volume_real_Ioc, Real.volume_real_Ioc,
      sub_zero, sub_zero, max_eq_left hh.le, max_eq_left (sub_nonneg.mpr (hx i).1)]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hmem := (convex_convexHull ℝ S).set_average_mem (hs.isCompact_convexHull ℝ).isClosed
    (show volume (Ioc 0 h) ≠ 0 by simp [Real.volume_Ioc, hh]) measure_Ioc_lt_top.ne
    ((ae_restrict_mem measurableSet_Ioc).mono fun s h => subset_convexHull ℝ S (hcut s h)) hi
  exact hav ▸ hmem

def SortedAt (c x : E m) (σ : Equiv.Perm (Fin m)) : Prop :=
  ∀ i l, σ i ≤ σ l → x l - c l ≤ x i - c i

lemma cut_mem (t : Tile m j) {x : E m} (hs : SortedAt (corner a d j t.1) x t.2)
    {s : ℝ} (h : 0 < s) :
    cutVertex (corner a d j t.1) x (width d j) s ∈ range (vertex a d j t) := by
  let c := corner a d j t.1
  let P := Finset.univ.filter (fun i : Fin m => s ≤ x i - c i)
  obtain ⟨l, hl⟩ : ∃ l : Fin (m+1), ∀ i, s ≤ x i - c i ↔ (t.2 i).val < l.val := by
    by_cases hp : P.Nonempty
    · obtain ⟨i, hi, hmax⟩ := P.exists_max_image t.2 hp
      refine ⟨(t.2 i).succ, fun b => ⟨fun hb => ?_, fun hb => ?_⟩⟩
      · have := hmax b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        exact Nat.lt_succ_of_le this
      · exact (Finset.mem_filter.mp hi).2.trans (hs b i (Nat.le_of_lt_succ hb))
    · refine ⟨0, fun i => iff_of_false (fun hi => hp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
        (by simp)⟩
  refine ⟨l, ?_⟩
  ext i
  simp only [vertex, cutVertex, WithLp.ofLp_toLp, indicator, mem_Ioc, h, true_and]
  simp only [show s ≤ x i - corner a d j t.1 i ↔ _ from hl i]

lemma simplex_iff (hd : 0 < d) (t : Tile m j) {x : E m} :
    x ∈ simplex a d j t ↔ x ∈ cell a d j t.1 ∧ SortedAt (corner a d j t.1) x t.2 := by
  let c := corner a d j t.1
  let S := {y | y ∈ cell a d j t.1 ∧ SortedAt c y t.2}
  have hS : Convex ℝ S := by
    intro y hy z hz u v hu hv huv
    have eq (i : Fin m) : (u • y + v • z) i - c i = u * (y i - c i) + v * (z i - c i) := by
      change u * y i + v * z i - c i = _
      linear_combination c i * huv
    constructor
    · intro i
      have aux {p : E m} (hp : p ∈ cell a d j t.1) : p i - c i ∈ Icc 0 (width d j) :=
        ⟨sub_nonneg.mpr (hp i).1, by unfold c; linarith [(hp i).2]⟩
      have h := convex_Icc (𝕜 := ℝ) (0 : ℝ) (width d j) (aux hy.1) (aux hz.1) hu hv huv
      simp only [smul_eq_mul, ← eq] at h
      change c i ≤ _ ∧ _ ≤ c i + width d j
      constructor <;> linarith [h.1, h.2]
    · intro i l hil
      rw [eq, eq]
      exact add_le_add (mul_le_mul_of_nonneg_left (hy.2 i l hil) hu)
        (mul_le_mul_of_nonneg_left (hz.2 i l hil) hv)
  constructor
  · apply convexHull_min _ hS
    rintro _ ⟨l, rfl⟩
    refine ⟨vertex_cell a hd t l, ?_⟩
    intro i b hib
    simp only [vertex, c, WithLp.ofLp_toLp, add_sub_cancel_left]
    have := width_pos hd j
    split_ifs <;> first | linarith | omega
  · rintro ⟨hx, hs⟩
    exact cut_hull (width_pos hd j) hx (finite_range _) (fun _ h => cut_mem t hs h.1)

lemma tiles_cover (a : E m) (hd : 0 < d) (p : Index m j) :
    cell a d j p = ⋃ σ, simplex a d j (p, σ) := by
  refine Subset.antisymm ?_ (iUnion_subset fun σ x hx => ((simplex_iff hd (p, σ)).mp hx).1)
  intro x hx
  let g := fun i => corner a d j p i - x i
  refine mem_iUnion.mpr ⟨(Tuple.sort g).symm, (simplex_iff hd _).mpr ⟨hx, ?_⟩⟩
  intro i l hil
  have h := Tuple.monotone_sort g hil
  simp only [Function.comp_apply, Equiv.apply_symm_apply, g] at h
  dsimp
  linarith

lemma cut_eq (hd : 0 < d) {p q : Index m j} {x : E m}
    (hp : x ∈ cell a d j p) (hq : x ∈ cell a d j q) {s : ℝ} (hs : s ∈ Ioc 0 (width d j)) :
    cutVertex (corner a d j p) x (width d j) s = cutVertex (corner a d j q) x (width d j) s := by
  ext i
  have aux (b c : Index m j) (hb : x ∈ cell a d j b) (hc : x ∈ cell a d j c) (hlt : b i < c i) :
      cutVertex (corner a d j b) x (width d j) s i =
      cutVertex (corner a d j c) x (width d j) s i := by
    have h : ((b i).val : ℝ) + 1 ≤ (c i).val := by exact_mod_cast hlt
    have hab : corner a d j b i + width d j ≤ corner a d j c i := by
      simp only [corner, WithLp.ofLp_toLp]
      linarith [mul_le_mul_of_nonneg_right h (width_pos hd j).le]
    have h1 : s ∈ Ioc 0 (x i - corner a d j b i) := ⟨hs.1, by linarith [(hc i).1, hs.2]⟩
    have h2 : s ∉ Ioc 0 (x i - corner a d j c i) := fun hh => by linarith [hh.2, (hb i).2, hs.1]
    simp only [cutVertex, WithLp.ofLp_toLp, indicator_of_mem h1, indicator_of_notMem h2, add_zero]
    linarith [(hc i).1, (hb i).2]
  rcases lt_trichotomy (p i) (q i) with h | h | h
  · exact aux p q hp hq h
  · simp [cutVertex, corner, h]
  · exact (aux q p hq hp h).symm

lemma tiles_inter (a : E m) (hd : 0 < d) (t u : Tile m j) :
    simplex a d j t ∩ simplex a d j u =
      convexHull ℝ (range (vertex a d j t) ∩ range (vertex a d j u)) := by
  refine Subset.antisymm ?_ (subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  rintro x ⟨ht, hu⟩
  obtain ⟨hp, hs⟩ := (simplex_iff hd t).mp ht
  obtain ⟨hq, hv⟩ := (simplex_iff hd u).mp hu
  refine cut_hull (width_pos hd j) hp ((finite_range _).inter_of_left _) ?_
  intro s h
  refine ⟨cut_mem t hs h.1, ?_⟩
  rw [cut_eq hd hp hq h]
  exact cut_mem u hv h.1

lemma nested (a : E m) (hd : 0 < d) {k : ℕ} (hjk : j ≤ k) (t : Tile m k) :
    ∃ u : Tile m j, simplex a d k t ⊆ simplex a d j u := by
  let n := 2^(k-j)
  have hn : 0 < n := by unfold n; positivity
  have hp : 2^j * n = 2^k := by unfold n; rw [← pow_add, Nat.add_sub_of_le hjk]
  have hw : width d j = n * width d k := by
    apply mul_left_cancel₀ (show (↑(2^j : ℕ) : ℝ) ≠ 0 by positivity)
    rw [width_mul, ← mul_assoc, ← Nat.cast_mul, hp, width_mul]
  let p : Index m j := fun i => ⟨(t.1 i).val / n,
    (Nat.div_lt_iff_lt_mul hn).mpr (hp.symm ▸ (t.1 i).isLt)⟩
  let b := fun i => (t.1 i).val % n
  let g := fun i => toLex (-(b i : ℤ), t.2 i)
  let σ := (Tuple.sort g).symm
  refine ⟨(p,σ), convexHull_min ?_ (convex_convexHull _ _)⟩
  rintro _ ⟨l, rfl⟩
  have hv (i : Fin m) : vertex a d k t l i - corner a d j p i =
      (b i : ℝ) * width d k + (if (t.2 i).val < l.val then width d k else 0) := by
    have h : (n : ℝ) * (p i).val + b i = (t.1 i).val := by
      exact_mod_cast Nat.div_add_mod (t.1 i).val n
    simp only [vertex, corner, WithLp.ofLp_toLp, hw]
    linear_combination -width d k * h
  have hpos := width_pos hd k
  apply (simplex_iff hd (p,σ)).mpr
  constructor
  · intro i
    have hb : (b i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.mod_lt (t.1 i).val hn
    have h := hv i
    change corner a d j p i ≤ _ ∧ _ ≤ corner a d j p i + width d j
    rw [hw]
    split at h <;> constructor <;> nlinarith [mul_le_mul_of_nonneg_right hb hpos.le,
      show 0 ≤ (b i : ℝ) * width d k by positivity]
  · intro i r hir
    have h := Tuple.monotone_sort g hir
    change g (Tuple.sort g (σ i)) ≤ g (Tuple.sort g (σ r)) at h
    simp only [σ, Equiv.apply_symm_apply] at h
    change _ - corner a d j p r ≤ _ - corner a d j p i
    rw [hv, hv]
    rcases Prod.Lex.toLex_le_toLex.mp h with h | ⟨h, h'⟩
    · change -(b i : ℤ) < -(b r : ℤ) at h
      have hb : (b r : ℝ) + 1 ≤ b i := by exact_mod_cast (show b r + 1 ≤ b i by omega)
      split_ifs <;> linarith [mul_le_mul_of_nonneg_right hb hpos.le]
    · change -(b i : ℤ) = -(b r : ℤ) at h
      change t.2 i ≤ t.2 r at h'
      rw [show b i = b r by omega]
      split_ifs <;> first | linarith | omega

theorem mesh : Spec.mesh := by
  intro m _
  refine ⟨((m : ℝ)+2)^2, by positivity, ?_⟩
  intro a d hd j
  exact ⟨tiles_cover a hd, cells_cover a hd j, tiles_inter a hd, fun _ h => nested a hd h,
    fun t => ⟨vertex_order a hd t, fun _ => face_bounds a hd t⟩⟩

variable {N : ℕ} {L : ℝ≥0}
def slopeMap (d : ℝ) (t : Tile m j) (y : Fin (m+1) → E N) : E m →L[ℝ] E N :=
  ∑ i : Fin m, (readRank t i.castSucc).smulRight
    ((width d j)⁻¹ • (y i.succ - y i.castSucc))

def affinePart (a : E m) (d : ℝ) (t : Tile m j) (F : E m → E N) (x : E m) :=
  let v := vertex a d j t
  F (v 0) + slopeMap d t (F ∘ v) (x - v 0)

lemma slope_edge (a : E m) (hd : 0 < d) (t : Tile m j) (y : Fin (m+1) → E N) (i : Fin m) :
    slopeMap d t y (vertex a d j t i.succ - vertex a d j t i.castSucc) =
      y i.succ - y i.castSucc := by
  rw [slopeMap, sum_apply, Finset.sum_eq_single i]
  · simp [ContinuousLinearMap.smulRight_apply, readRank_sub, Fin.castSucc_lt_succ_iff,
      smul_inv_smul₀ (width_pos hd j).ne']
  · intro l _ h
    have h' : l ≤ i ↔ l < i := le_iff_lt_or_eq.trans (or_iff_left h)
    simp [ContinuousLinearMap.smulRight_apply, readRank_sub, Fin.castSucc_lt_succ_iff, h']
  · simp

lemma affine_vertex (a : E m) (hd : 0 < d) (t : Tile m j) (F : E m → E N) (i : Fin (m+1)) :
    affinePart a d t F (vertex a d j t i) = F (vertex a d j t i) := by
  induction i using Fin.induction with
  | zero => simp [affinePart]
  | succ i ih =>
    have h := slope_edge a hd t (F ∘ vertex a d j t) i
    simp only [affinePart, map_sub, Function.comp_apply] at h ih ⊢
    linear_combination (norm := abel) ih + h

lemma affine_combo (a : E m) (d : ℝ) (t : Tile m j) (F : E m → E N)
    {u v : ℝ} (huv : u + v = 1) (x y : E m) :
    affinePart a d t F (u • x + v • y) = u • affinePart a d t F x + v • affinePart a d t F y := by
  simp only [affinePart, map_sub, map_add, map_smul, smul_add, smul_sub]
  generalize F (vertex a d j t 0) = b
  generalize slopeMap d t (F ∘ vertex a d j t) (vertex a d j t 0) = w
  linear_combination (norm := abel) -(Convex.combo_self huv b) + (Convex.combo_self huv w)

lemma affine_agree (hd : 0 < d) (t u : Tile m j) (F : E m → E N) {x : E m}
    (ht : x ∈ simplex a d j t) (hu : x ∈ simplex a d j u) :
    affinePart a d t F x = affinePart a d u F x := by
  have hx := (tiles_inter a hd t u).le ⟨ht,hu⟩
  let S := {y | affinePart a d t F y = affinePart a d u F y}
  have hs : Convex ℝ S := by
    intro y hy z hz b c _ _ hbc
    change affinePart _ _ _ _ _ = affinePart _ _ _ _ _
    rw [affine_combo _ _ _ _ hbc, affine_combo a d u F hbc,
      show affinePart a d t F y = _ from hy, show affinePart a d t F z = _ from hz]
  refine convexHull_min ?_ hs hx
  rintro _ ⟨⟨i,rfl⟩, ⟨l,hl⟩⟩
  change affinePart a d t F _ = affinePart a d u F _
  rw [affine_vertex a hd, ← hl, affine_vertex a hd]

lemma edge_bound (a : E m) (hd : 0 < d) (t : Tile m j)
    (A : E m →L[ℝ] E N) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i : Fin m, ‖A (vertex a d j t i.succ - vertex a d j t i.castSucc)‖ ≤
      D * width d j) : ‖A‖ ≤ m * D := by
  let v := vertex a d j t
  have hw := width_pos hd j
  apply A.opNorm_le_bound (by positivity)
  intro x
  have hx : width d j • x =
      ∑ i : Fin m, readRank t i.castSucc x • (v i.succ - v i.castSucc) := by
    ext b
    let l := t.2 b
    have he (y : E m) : y b = readRank t l.castSucc y := by
      simp [readRank, l]
    rw [he, he (∑ _ : Fin m, _), map_smul, map_sum, Finset.sum_eq_single l]
    · simp [v, map_smul, readRank_sub, Fin.castSucc_lt_succ_iff, mul_comm]
    · intro i _ hne
      have h' : l ≤ i ↔ l < i := le_iff_lt_or_eq.trans (or_iff_left (Ne.symm hne))
      simp [v, map_smul, readRank_sub, Fin.castSucc_lt_succ_iff, h']
    · simp
  apply le_of_mul_le_mul_left _ hw
  calc
    _ = ‖A (width d j • x)‖ := by rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hw]
    _ ≤ ∑ _ : Fin m, ‖x‖ * (D * width d j) := by
      rw [hx, map_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [map_smul, norm_smul]
      exact mul_le_mul (readRank_le _ _ _) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

lemma vertex_cube (a : E m) (hd : 0 < d) (t : Tile m j) (i : Fin (m+1)) :
    vertex a d j t i ∈ cube a d := cell_sub hd _ (vertex_cell a hd t i)

lemma tile_exists (hd : 0 < d) (j : ℕ) {x : E m} (hx : x ∈ cube a d) :
    ∃ t : Tile m j, x ∈ simplex a d j t := by
  rw [cells_cover a hd j] at hx
  obtain ⟨p,hp⟩ := mem_iUnion.mp hx
  rw [tiles_cover a hd p] at hp
  obtain ⟨σ,hσ⟩ := mem_iUnion.mp hp
  exact ⟨(p,σ), hσ⟩

def interpolate (a : E m) (d : ℝ) (j : ℕ) (F : E m → E N) (x : E m) :=
  open Classical in
  if h : ∃ t : Tile m j, x ∈ simplex a d j t then affinePart a d h.choose F x else 0

lemma interp_eq (hd : 0 < d) (t : Tile m j) (F : E m → E N) {x : E m} (hx : x ∈ simplex a d j t) :
    interpolate a d j F x = affinePart a d t F x := by
  have h : ∃ t : Tile m j, x ∈ simplex a d j t := ⟨t,hx⟩
  rw [interpolate, dite_eq_left h]
  exact affine_agree hd _ _ F h.choose_spec hx

def lip (m : ℕ) (L : ℝ≥0) : ℝ≥0 := m * (L * (m+1))

lemma tile_lip (hd : 0 < d) (t : Tile m j) {F : E m → E N}
    (hF : LipschitzOnWith L F (cube a d)) : LipschitzWith (lip m L) (affinePart a d t F) := by
  let v := vertex a d j t
  let A := slopeMap d t (F ∘ v)
  have ha : ‖A‖ ≤ (lip m L : ℝ) := by
    simp only [lip, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
    apply edge_bound a hd t A (by positivity)
    intro i
    rw [slope_edge a hd]
    rw [mul_assoc, ← dist_eq_norm]
    exact (hF.dist_le_mul _ (vertex_cube a hd t _) _ (vertex_cube a hd t _)).trans
      (mul_le_mul_of_nonneg_left (by rw [dist_eq_norm]; exact vertex_dist a hd t _ _) L.coe_nonneg)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (F (v 0) + A (x - v 0)) (F (v 0) + A (y - v 0)) ≤ _
  rw [dist_add_left, dist_eq_norm, ← map_sub, sub_sub_sub_cancel_right, dist_eq_norm]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))


lemma radial_lip {G : E m → E N} (h : ∀ x, ∀ᶠ y in 𝓝 x, dist (G y) (G x) ≤ L * dist y x) :
    LipschitzWith L G := by
  have hc : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (h x)
      (by simpa using ((tendsto_id : Tendsto id (𝓝 x) (𝓝 x)).dist (tendsto_const_nhds (x := x))).const_mul (L : ℝ))
  apply LipschitzWith.of_dist_le_mul
  intro y x
  let f := fun t : ℝ => x + t • (y-x)
  have hf : Continuous f := by unfold f; fun_prop
  let S := {t : ℝ | dist (G (f t)) (G x) ≤ L * (t * dist y x)}
  have hs : IsClosed S := isClosed_le ((hc.comp hf).dist continuous_const) (by fun_prop)
  have h0 : (0 : ℝ) ∈ S := by simp [S,f]
  have hgt (s : ℝ) (hs' : s ∈ S ∩ Ico 0 1) : S ∈ 𝓝[>] s := by
    have he := (hf.continuousAt (x := s)).continuousWithinAt (s := Ioi s)
    filter_upwards [he.eventually (h (f s)), self_mem_nhdsWithin] with t ht hts
    have hd : dist (f t) (f s) = (t-s) * dist y x := by
      unfold f
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr hts), dist_eq_norm]
    change dist _ _ ≤ _
    refine (dist_triangle _ (G (f s)) _).trans ((add_le_add ht hs'.1).trans ?_)
    rw [hd]
    exact le_of_eq (by ring)
  have hm := IsClosed.Icc_subset_of_forall_mem_nhdsWithin
    (hs.inter isClosed_Icc) h0 hgt (right_mem_Icc.mpr zero_le_one)
  simpa [S,f] using hm

def clip (a : E m) (d : ℝ) (x : E m) : E m :=
  WithLp.toLp 2 fun i => min (a i + d) (max (a i) (x i))

lemma clip_mem (a : E m) (hd : 0 < d) (x : E m) : clip a d x ∈ cube a d :=
  fun _ => ⟨le_min (le_add_of_nonneg_right hd.le) (le_max_left _ _), min_le_left _ _⟩

lemma clip_id {x : E m} (hx : x ∈ cube a d) : clip a d x = x := by
  ext i
  simp [clip, max_eq_right (hx i).1, min_eq_right (hx i).2]

lemma clip_lip (a : E m) (d : ℝ) : LipschitzWith (m + 1 : ℝ≥0) (clip a d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  apply norm_coord_bound dist_nonneg
  intro i
  have h : LipschitzWith 1 (fun r : ℝ => min (a i + d) (max (a i) r)) := by
    simpa using (LipschitzWith.const (a i + d)).min ((LipschitzWith.const (a i)).max
      (LipschitzWith.id (α := ℝ)))
  have h' := h.dist_le_mul (x i) (y i)
  rw [NNReal.coe_one, one_mul] at h'
  exact h'.trans (PiLp.dist_apply_le _ _ _)

def chart (a : E m) (d : ℝ) (F : E m → E N) (j : ℕ) :=
  interpolate a d j F ∘ clip a d

lemma chart_lip (hd : 0 < d) {F : E m → E N} (hF : LipschitzOnWith L F (cube a d)) (j : ℕ) :
    LipschitzWith (lip m L * (m+1)) (chart a d F j) := by
  apply radial_lip
  intro x
  have he : ∀ᶠ y in 𝓝 x, ∀ t : Tile m j, clip a d y ∈ simplex a d j t →
      clip a d x ∈ simplex a d j t := by
    refine eventually_all.mpr fun t => ?_
    by_cases h : clip a d x ∈ simplex a d j t
    · exact Eventually.of_forall (fun _ _ => h)
    have hc : IsClosed (simplex a d j t) := ((finite_range _).isCompact_convexHull ℝ).isClosed
    exact ((clip_lip a d).continuous.continuousAt.eventually
      (hc.isOpen_compl.eventually_mem h)).mono (fun _ hy hy' => False.elim (hy hy'))
  filter_upwards [he] with y hy
  obtain ⟨t, ht⟩ := tile_exists hd j (clip_mem a hd y)
  rw [chart, Function.comp_apply, Function.comp_apply, interp_eq hd t F ht, interp_eq hd t F (hy t ht),
    NNReal.coe_mul, mul_assoc]
  exact ((tile_lip hd t hF).dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left ((clip_lip a d).dist_le_mul _ _) (by positivity))

lemma chart_eq (hd : 0 < d) (t : Tile m j) (F : E m → E N) {x : E m} (hx : x ∈ simplex a d j t) :
    chart a d F j x = affinePart a d t F x := by
  rw [chart, Function.comp_apply, clip_id (cell_sub hd _ ((simplex_iff hd t).mp hx).1)]
  exact interp_eq hd t F hx

lemma chart_vertex (a : E m) (hd : 0 < d) (t : Tile m j) (F : E m → E N) (i : Fin (m+1)) :
    chart a d F j (vertex a d j t i) = F (vertex a d j t i) := by
  rw [chart_eq hd t F (subset_convexHull ℝ _ (mem_range_self i)), affine_vertex a hd]


open scoped RealInnerProductSpace

def Region (P : E m → Prop) : Prop :=
  ∃ H : Set (E m × ℝ), H.Finite ∧ ∀ x, P x ↔ ∀ h ∈ H, ⟪h.1,x⟫ ≤ h.2

lemma Region.le (A : E m →L[ℝ] ℝ) (c : ℝ) : Region (fun x => A x ≤ c) := by
  refine ⟨{((InnerProductSpace.toDual ℝ (E m)).symm A,c)}, finite_singleton _, ?_⟩
  simp [InnerProductSpace.toDual_symm_apply]

lemma Region.and {P Q : E m → Prop} (hp : Region P) (hq : Region Q) :
    Region (fun x => P x ∧ Q x) := by
  obtain ⟨H,hH,h⟩ := hp
  obtain ⟨G,hG,g⟩ := hq
  exact ⟨H ∪ G,hH.union hG,fun x => by simp only [h,g,Set.forall_mem_union]⟩

lemma Region.all {ι : Type} [Finite ι] {P : ι → E m → Prop} (hp : ∀ i, Region (P i)) :
    Region (fun x => ∀ i, P i x) := by
  choose H hf h using hp
  exact ⟨⋃ i, H i, finite_iUnion hf,fun x => by simp only [h,Set.forall_mem_iUnion]⟩

lemma Region.pre {P : E m → Prop} (hp : Region P) (A : E m →L[ℝ] E m) (b : E m) :
    Region (fun x => P (b + A x)) := by
  obtain ⟨H,hH,h⟩ := hp
  have := hH.to_subtype
  have he : (fun x => P (b + A x)) = (fun x => ∀ i : H, ⟪i.val.1,b + A x⟫ ≤ i.val.2) := by
    ext x
    simp [h]
  rw [he]
  apply Region.all
  intro i
  let L := (InnerProductSpace.toDual ℝ (E m)) i.val.1
  have e : (fun x => ⟪i.val.1,b + A x⟫ ≤ i.val.2) =
      (fun x => L.comp A x ≤ i.val.2 - ⟪i.val.1,b⟫) := by
    ext x
    simp [L, inner_add_right, le_sub_iff_add_le, add_comm]
  rw [e]
  exact Region.le _ _

lemma tile_region (a : E m) (hd : 0 < d) (t : Tile m j) :
    Region (fun x => x ∈ simplex a d j t) := by
  let c := corner a d j t.1
  let P : Fin m → E m →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  simp_rw [simplex_iff hd t]
  apply Region.and
  · change Region (fun x => ∀ i, x i ∈ Icc (c i) (c i + width d j))
    apply Region.all
    intro i
    simp only [mem_Icc]
    apply Region.and
    · simpa [P] using Region.le (-P i) (-c i)
    · exact Region.le (P i) _
  · change Region (fun x => ∀ i l, t.2 i ≤ t.2 l → x l - c l ≤ x i - c i)
    refine Region.all fun i => Region.all fun l => ?_
    by_cases hil : t.2 i ≤ t.2 l
    · simp only [hil, true_implies]
      have e : (fun x : E m => x l - c l ≤ x i - c i) = (fun x => (P l - P i) x ≤ c l - c i) := by
        ext x
        change x l - c l ≤ x i - c i ↔ x l - x i ≤ c l - c i
        constructor <;> intro <;> linarith
      rw [e]
      exact Region.le _ _
    · exact ⟨∅,finite_empty,fun _ => by simp [hil]⟩

def zone (a : E m) (d : ℝ) (i : Fin m) (z : Option Bool) (x : E m) : Prop :=
  match z with
  | none => a i ≤ x i ∧ x i ≤ a i + d
  | some false => x i ≤ a i
  | some true => a i + d ≤ x i

lemma zone_region (a : E m) (d : ℝ) (i : Fin m) (z : Option Bool) : Region (zone a d i z) := by
  let P : E m →L[ℝ] ℝ := EuclideanSpace.proj i
  have h (c : ℝ) : Region (fun x : E m => c ≤ x i) := by simpa [P] using Region.le (-P) (-c)
  match z with
  | none => exact (h _).and (Region.le P _)
  | some false => exact Region.le P _
  | some true => exact h _

lemma clip_regions (a : E m) (hd : 0 < d) (z : Fin m → Option Bool) :
    ∃ (A : E m →L[ℝ] E m) (b : E m), ∀ x, (∀ i, zone a d i (z i) x) → clip a d x = b + A x := by
  let B : Fin m → E m →L[ℝ] ℝ := fun i => if z i = none then EuclideanSpace.proj i else 0
  let b : E m := WithLp.toLp 2 fun i => match z i with
    | none => 0
    | some false => a i
    | some true => a i + d
  let A := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi B)
  refine ⟨A,b,fun x h => ?_⟩
  ext i
  change min (a i + d) (max (a i) (x i)) = b i + B i x
  specialize h i
  rcases hz : z i with _ | u
  · simp [zone,hz] at h
    simp [B,b,hz,max_eq_right h.1,min_eq_right h.2]
  · cases u <;> simp [zone,hz] at h
    · simp [B,b,hz,max_eq_left h,min_eq_right (show a i ≤ a i + d by linarith)]
    · simp [B,b,hz,min_eq_left (h.trans (le_max_right (a i) (x i)))]

lemma chart_pwa (a : E m) (hd : 0 < d) (F : E m → E N) (j : ℕ) :
    PolyhedralPush.PiecewiseAffine (chart a d F j) := by
  intro K _
  choose A b he using clip_regions a hd
  let I := (Fin m → Option Bool) × Tile m j
  let P := fun (i : I) (x : E m) => (∀ l, zone a d l (i.1 l) x) ∧
    b i.1 + A i.1 x ∈ simplex a d j i.2
  have hr (i : I) : Region (P i) :=
    (Region.all (fun l => zone_region a d l (i.1 l))).and ((tile_region a hd i.2).pre _ _)
  choose H hf hh using hr
  refine ⟨⋃ i, H i, finite_iUnion hf, ?_⟩
  intro x _
  have hz (l : Fin m) : ∃ z, zone a d l z x := by
    by_cases h : x l ≤ a l
    · exact ⟨some false,h⟩
    rcases le_total (a l + d) (x l) with h' | h'
    · exact ⟨some true,h'⟩
    exact ⟨none,le_of_not_ge h,h'⟩
  choose z h using hz
  obtain ⟨t, ht⟩ := tile_exists hd j (clip_mem a hd x)
  rw [he z x h] at ht
  let i : I := (z,t)
  let v := vertex a d j t
  let M := slopeMap d t (F ∘ v)
  refine ⟨H i, subset_iUnion H i, (hh i x).mp ⟨h,ht⟩, M.comp (A z),
    F (v 0) + M (b z - v 0), ?_⟩
  intro y hy
  obtain ⟨hy1,hy2⟩ := (hh i y).mpr hy.2
  rw [chart, Function.comp_apply, he z y hy1, interp_eq hd t F hy2]
  change F (v 0) + M (b z + A z y - v 0) = F (v 0) + M (b z - v 0) + M (A z y)
  rw [show b z + A z y - v 0 = b z - v 0 + A z y by abel, map_add, add_assoc]

lemma chart_maps (hd : 0 < d) {K : Set (E N)} (hk : IsChainBox K) {F : E m → E N}
    (hf : MapsTo F (cube a d) K) (j : ℕ) : MapsTo (chart a d F j) (cube a d) K := by
  have hc : Convex ℝ K := by
    obtain ⟨b,c,_,rfl⟩ := hk
    intro x hx y hy u v hu hv huv i
    exact convex_Icc (b i) (c i) (hx i) (hy i) hu hv huv
  intro x hx
  obtain ⟨t, ht⟩ := tile_exists hd j hx
  rw [chart_eq hd t F ht]
  have hs : Convex ℝ (affinePart a d t F ⁻¹' K) := by
    intro y hy z hz u v hu hv huv
    rw [mem_preimage, affine_combo _ _ _ _ huv]
    exact hc hy hz hu hv huv
  refine convexHull_min ?_ hs ht
  rintro _ ⟨i,rfl⟩
  rw [mem_preimage, affine_vertex a hd]
  exact hf (vertex_cube a hd t i)

lemma chart_adapted (a : E m) (hd : 0 < d) (F : E m → E N) (t : Tile m j) :
    PolyhedralPush.Adapted (chart a d F j) (vertex a d j t) := by
  let v := vertex a d j t
  let M := slopeMap d t (F ∘ v)
  refine ⟨M, F (v 0) - M (v 0), ?_⟩
  intro x hx
  rw [chart_eq hd t F hx]
  change F (v 0) + M (x - v 0) = F (v 0) - M (v 0) + M x
  rw [map_sub]
  abel

lemma vertex_near (hd : 0 < d) (t : Tile m j) {x : E m} (hx : x ∈ simplex a d j t)
    (l : Fin (m+1)) : dist (vertex a d j t l) x ≤ (m+1 : ℝ) * width d j := by
  rw [dist_eq_norm]
  apply norm_coord_bound (width_pos hd j).le
  intro b
  have hi := vertex_cell a hd t l b
  have hl := ((simplex_iff hd t).mp hx).1 b
  rw [Real.norm_eq_abs, abs_le]
  change -width d j ≤ vertex a d j t l b - x b ∧ vertex a d j t l b - x b ≤ width d j
  constructor <;> linarith [hi.1, hi.2, hl.1, hl.2]

lemma chart_uniform (hd : 0 < d) {F : E m → E N} (hF : LipschitzOnWith L F (cube a d)) :
    TendstoUniformlyOn (chart a d F) F atTop (cube a d) := by
  let B := lip m L * (m + 1)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have h : Tendsto (fun j => ((L : ℝ) + B) * ((m+1 : ℝ) * width d j)) atTop (𝓝 0) := by
    simpa using ((width_zero d).const_mul (m+1 : ℝ)).const_mul ((L : ℝ) + B)
  filter_upwards [h.eventually (gt_mem_nhds hε)] with j hj
  intro x hx
  obtain ⟨t,ht⟩ := tile_exists hd j hx
  let y := vertex a d j t 0
  have h1 := hF.dist_le_mul x hx y (vertex_cube a hd t 0)
  rw [dist_comm x] at h1
  have h2 := (chart_lip hd hF j).dist_le_mul y x
  unfold y at h2
  rw [chart_vertex a hd] at h2
  refine lt_of_le_of_lt ((dist_triangle _ (F y) _).trans ((add_le_add h1 h2).trans ?_)) hj
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_left (vertex_near hd t ht _) (by positivity)

lemma chart_deriv (hd : 0 < d) (t : Tile m j) (F : E m → E N) {x : E m}
    (hx : x ∈ interior (simplex a d j t)) :
    HasFDerivAt (chart a d F j) (slopeMap d t (F ∘ vertex a d j t)) x := by
  let v := vertex a d j t
  let M := slopeMap d t (F ∘ v)
  have h : HasFDerivAt (affinePart a d t F) M x := by
    exact
      (M.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (v 0))).const_add (F (v 0))
  have he : ∀ᶠ y in 𝓝 x, y ∈ simplex a d j t := mem_interior_iff_mem_nhds.mp hx
  exact h.congr_of_eventuallyEq (he.mono fun _ hy => chart_eq hd t F hy)

lemma derivative_limit (hd : 0 < d) {x : E m} {F : E m → E N}
    (hf : DifferentiableAt ℝ F x) (ht : ∀ j, ∃ t, x ∈ interior (simplex a d j t)) :
    Tendsto (fun j => fderiv ℝ (chart a d F j) x) atTop (𝓝 (fderiv ℝ F x)) := by
  let A := fderiv ℝ F x
  let R := fun y => F y - F x - A (y-x)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c := ε / (2 * (m+1 : ℝ)^2)
  have hc : 0 < c := by unfold c; positivity
  have hb : (m : ℝ) * (2 * c * (m+1)) < ε := by
    unfold c
    field_simp
    nlinarith
  obtain ⟨δ,hδ,hsmall⟩ := Metric.eventually_nhds_iff.mp (hf.hasFDerivAt.isLittleO.bound hc)
  have hw : Tendsto (fun j => (m+1 : ℝ) * width d j) atTop (𝓝 0) := by
    simpa using (width_zero d).const_mul (m+1 : ℝ)
  filter_upwards [hw.eventually (gt_mem_nhds hδ)] with j hj
  obtain ⟨t, hx⟩ := ht j
  let v := vertex a d j t
  have hr (l : Fin (m+1)) : ‖R (v l)‖ ≤ c * ((m+1 : ℝ) * width d j) := by
    have h := vertex_near hd t (interior_subset hx) l
    refine (hsmall (h.trans_lt hj)).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    rwa [dist_eq_norm] at h
  rw [dist_eq_norm, (chart_deriv hd t F hx).fderiv]
  refine lt_of_le_of_lt (edge_bound a hd t _ (by positivity) ?_) hb
  intro i
  rw [sub_apply, slope_edge a hd, Function.comp_apply, Function.comp_apply]
  have he : F (v i.succ) - F (v i.castSucc) - A (v i.succ - v i.castSucc) =
      R (v i.succ) - R (v i.castSucc) := by
    simp only [R, map_sub]
    abel
  change ‖F (v i.succ) - F (v i.castSucc) - A (v i.succ - v i.castSucc)‖ ≤ _
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add (hr _) (hr _)).trans (le_of_eq (by ring)))

lemma ae_tiles (a : E m) (hd : 0 < d) :
    ∀ᵐ x ∂volume.restrict (cube a d), ∀ j, ∃ t, x ∈ interior (simplex a d j t) := by
  refine ae_all_iff.mpr fun j => ?_
  have h : ∀ᵐ x ∂volume, ∀ t : Tile m j, x ∉ frontier (simplex a d j t) := by
    refine ae_all_iff.mpr fun t => ?_
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using
      (show volume (frontier (simplex a d j t)) = 0 from
        (convex_convexHull ℝ _).addHaar_frontier volume)
  filter_upwards [ae_restrict_mem (cube_compact a d).measurableSet, ae_restrict_of_ae h] with x hx hh
  obtain ⟨t, ht⟩ := tile_exists hd j hx
  exact ⟨t, by_contra fun hn => hh t ⟨subset_closure ht, hn⟩⟩

theorem interpolation : Spec.interpolation := by
  intro m _ L
  refine ⟨lip m L * (m+1), ?_⟩
  intro N a d hd K hk F hF hK
  refine ⟨chart a d F, fun j => ⟨chart_lip hd hF j, chart_pwa a hd F j,
    chart_maps hd hk hK j, fun t => ⟨chart_adapted a hd F t, chart_vertex a hd t F⟩⟩,
    chart_uniform hd hF, ?_⟩
  filter_upwards [ae_tiles a hd, hF.ae_differentiableWithinAt (cube_compact a d).measurableSet]
    with x ht hx
  obtain ⟨t, h⟩ := ht 0
  have hf := hx.differentiableAt (mem_of_superset (mem_interior_iff_mem_nhds.mp h)
    (fun _ hy => cell_sub hd _ ((simplex_iff hd t).mp hy).1))
  refine ⟨hf, ?_, derivative_limit hd hf ht⟩
  intro j
  obtain ⟨u, hu⟩ := ht j
  exact (chart_deriv hd u F hu).differentiableAt


open PolyhedralOperations
lemma cube_convex (a : E m) (d : ℝ) : Convex ℝ (cube a d) := by
  intro x hx y hy u v hu hv h i
  exact convex_Icc (a i) (a i + d) (hx i) (hy i) hu hv h

lemma cube_full (a : E m) (hd : 0 < d) : FullPolytope (cube a d) := by
  constructor
  · let S := ⋃ t : Tile m 0, range (vertex a d 0 t)
    refine ⟨S, finite_iUnion fun _ => finite_range _, Subset.antisymm ?_
      (convexHull_min ?_ (cube_convex a d))⟩
    · intro x hx
      obtain ⟨t,ht⟩ := tile_exists hd 0 hx
      exact convexHull_mono (subset_iUnion (fun t : Tile m 0 => range (vertex a d 0 t)) t) ht
    · exact iUnion_subset fun t => range_subset_iff.mpr (vertex_cube a hd t)
  · let x : E m := WithLp.toLp 2 fun i => a i + d/2
    refine ⟨x,mem_interior_iff_mem_nhds.mpr ?_⟩
    change ∀ᶠ y in 𝓝 x, ∀ i, y i ∈ Icc (a i) (a i + d)
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous (fun y : E m => y i) := (EuclideanSpace.proj i).continuous
    exact hc.continuousAt (Icc_mem_nhds (by change a i < a i + d/2; linarith)
      (by change a i + d/2 < a i + d; linarith))

lemma step_mem (a : E m) (hd : 0 < d) (j : ℕ) (b : Index m j → ℤ) :
    stepCurrent a d j b ∈ polyhedralIn (cube a d) m := by
  apply AddSubgroup.sum_mem
  intro p _
  apply AddSubgroup.zsmul_mem
  let P : Piece m m := ⟨AffineIsometry.id,cell a d j p,cube_full _ (width_pos hd j)⟩
  apply P.mem
  rintro _ ⟨x,hx,rfl⟩
  exact cell_sub hd p hx

def assemble (p : ℝ × E m) := timeSlice p.1 p.2

@[simp] lemma assemble_time (s : ℝ) (x : E m) : timeSlice s x 0 = s := by simp [timeSlice]
@[simp] lemma assemble_space (s : ℝ) (x : E m) : spaceProjection m (timeSlice s x) = x := by
  ext i
  change timeSlice s x i.succ = x i
  simp [timeSlice]

lemma split_assemble (x : E (m+1)) : timeSlice (x 0) (spaceProjection m x) = x := by
  ext i
  cases i using Fin.cases with
  | zero => simp
  | succ l => simp [timeSlice]; rfl

lemma assemble_meas : MeasurePreserving (assemble (m := m)) := by
  have h := (PiLp.volume_preserving_toLp (Fin (m+1))).comp
    (((volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).symm).comp
      ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_ofLp (Fin m))))
  convert h using 1
  funext p
  ext i
  cases i using Fin.cases <;> simp [assemble,timeSlice,MeasurableEquiv.piFinSuccAbove]

lemma assemble_emb : MeasurableEmbedding (assemble (m := m)) := by
  have hl : Function.LeftInverse (fun z : E (m+1) => (z 0, spaceProjection m z)) assemble := by
    intro p
    simp [assemble]
  exact (hl.isClosedEmbedding (by fun_prop) SmoothPush.joint).measurableEmbedding

def slab (S : Set (E m)) := assemble '' (Icc 0 1 ×ˢ S)

lemma slab_iff {S : Set (E m)} {z : E (m+1)} :
    z ∈ slab S ↔ z 0 ∈ Icc (0:ℝ) 1 ∧ spaceProjection m z ∈ S := by
  constructor
  · rintro ⟨⟨s,x⟩,⟨hs,hx⟩,rfl⟩
    all_goals simp_all [assemble]
  · exact fun h => ⟨(z 0,spaceProjection m z),h,split_assemble z⟩

lemma slab_full {S : Set (E m)} (hs : FullPolytope S) : FullPolytope (slab S) := by
  obtain ⟨⟨V,hv,he⟩,⟨x,hx⟩⟩ := hs
  have hc : Convex ℝ S := he.symm ▸ convex_convexHull ℝ V
  have ha : Convex ℝ (slab S) := by
    intro y hy z hz u v hu hv' h
    rw [slab_iff] at hy hz ⊢
    rw [map_add,map_smul,map_smul]
    exact ⟨convex_Icc _ _ hy.1 hz.1 hu hv' h,hc hy.2 hz.2 hu hv' h⟩
  constructor
  · let W := timeSlice 0 '' V ∪ timeSlice 1 '' V
    have hm (s : ℝ) (h : timeSlice s '' V ⊆ W) : S ⊆ timeSlice s ⁻¹' convexHull ℝ W := by
      rw [he]
      refine convexHull_min (fun y hy => subset_convexHull ℝ W (h ⟨y,hy,rfl⟩)) ?_
      intro y hy z hz u v hu hv' huv
      have hh : timeSlice s (u • y + v • z) = u • timeSlice s y + v • timeSlice s z := by
        ext i
        cases i using Fin.cases <;> simp [timeSlice,← add_mul,huv]
      rw [mem_preimage,hh]
      exact convex_convexHull ℝ W hy hz hu hv' huv
    refine ⟨W,(hv.image _).union (hv.image _),Subset.antisymm ?_ (convexHull_min ?_ ha)⟩
    · rintro _ ⟨⟨s,y⟩,⟨hs,hy⟩,rfl⟩
      have he' : assemble (s,y) = (1-s) • timeSlice 0 y + s • timeSlice 1 y := by
        ext i
        cases i using Fin.cases <;> simp [assemble,timeSlice] <;> ring
      rw [he']
      exact convex_convexHull ℝ W (hm 0 subset_union_left hy) (hm 1 subset_union_right hy)
        (sub_nonneg.mpr hs.2) hs.1 (by ring)
    · have hv' : V ⊆ S := he.symm ▸ subset_convexHull ℝ V
      rintro _ (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩)
      · exact ⟨(0,y),⟨left_mem_Icc.mpr zero_le_one,hv' hy⟩,rfl⟩
      · exact ⟨(1,y),⟨right_mem_Icc.mpr zero_le_one,hv' hy⟩,rfl⟩
  · refine ⟨timeSlice (1/2) x, mem_interior_iff_mem_nhds.mpr ?_⟩
    have ht : Continuous (fun z : E (m+1) => z 0) := (EuclideanSpace.proj 0).continuous
    have h1 := ht.continuousAt (x := timeSlice (1/2) x)
    have h2 := (spaceProjection m).continuous.continuousAt (x := timeSlice (1/2) x)
    unfold ContinuousAt at h2
    rw [assemble_space] at h2
    filter_upwards [h1 (Icc_mem_nhds (show (0:ℝ) < timeSlice (1/2) x 0 by norm_num)
      (show timeSlice (1/2) x 0 < 1 by norm_num)), h2 (mem_interior_iff_mem_nhds.mp hx)]
      with z hz hzz using slab_iff.mpr ⟨hz,hzz⟩

abbrev domainCurrent (S : Set (E m)) := polytopeCurrent (AffineIsometry.id : E m →ᵃⁱ[ℝ] E m) S

lemma domain_mem {S : Set (E m)} (hs : FullPolytope S) :
    domainCurrent S ∈ polyhedralIn univ m :=
  (Piece.mk AffineIsometry.id S hs).mem (subset_univ _)

lemma domain_eval {S : Set (E m)} (hs : FullPolytope S) (α : AmbientTest m m) :
    domainCurrent S α = ∫ x in S, α x (EuclideanSpace.basisFun (Fin m) ℝ) := by
  rw [domainCurrent,polytopeCurrent_apply _ _ hs, H_eq_euclideanVolume,AffineIsometry.coe_id,image_id]
  rfl

lemma slice_frame (m : ℕ) :
    Matrix.vecCons (timeSlice 1 (0 : E m))
      (spaceInclusion m ∘ EuclideanSpace.basisFun (Fin m) ℝ) =
      (EuclideanSpace.basisFun (Fin (m+1)) ℝ : Fin (m+1) → E (m+1)) := by
  ext i l
  cases i using Fin.cases <;> cases l using Fin.cases <;>
    simp [timeSlice,spaceInclusion,EuclideanSpace.basisFun_apply,PiLp.single_apply, Pi.single_apply]

lemma slab_product {S : Set (E m)} (hs : FullPolytope S) :
    IsIntervalProduct (domainCurrent S) (domainCurrent (slab S)) := by
  intro α
  have hc : IsCompact S := hs.1.choose_spec.2.symm ▸ hs.1.choose_spec.1.isCompact_convexHull ℝ
  let g := fun z : E (m+1) => α z (EuclideanSpace.basisFun (Fin (m+1)) ℝ)
  have hg : Continuous g :=
    (frameVector (EuclideanSpace.basisFun (Fin (m+1)) ℝ)).continuous.comp α.contDiff.continuous
  change domainCurrent (slab S) α = _
  rw [domain_eval (slab_full hs),slab,assemble_meas.setIntegral_image_emb assemble_emb g]
  erw [
    setIntegral_prod (μ := volume) (ν := volume) (s := Icc 0 1) (fun x => g (assemble x)) ((hg.comp SmoothPush.joint).continuousOn.integrableOn_compact (isCompact_Icc.prod hc)),
    intervalPairing,intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s _
  dsimp only
  rw [domain_eval hs]
  apply setIntegral_congr_fun hc.measurableSet
  intro x _
  dsimp only
  rw [sliceTest_apply,slice_frame]
  rfl

lemma step_product (a : E m) (hd : 0 < d) (j : ℕ) (b : Index m j → ℤ) {P}
    (hp : IsIntervalProduct (stepCurrent a d j b) P) : P ∈ polyhedralIn univ ((m : ℤ)+1) := by
  let S := cell a d j
  have hs (p : Index m j) : FullPolytope (S p) := cube_full _ (width_pos hd j)
  have hn (p : Index m j) : CompactNormal (domainCurrent (S p)) :=
    PolyhedralPush.normal ⟨_,domain_mem (hs p)⟩
  have he : P = ∑ p, b p • domainCurrent (slab (S p)) := by
    apply ContinuousLinearMap.ext
    intro α
    rw [hp,intervalPairing]
    simp only [stepCurrent,sum_apply,smul_apply,← Int.cast_smul_eq_zsmul ℝ]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro p _
      rw [intervalIntegral.integral_smul, slab_product (hs p) α]
      rfl
    · intro p _
      exact ((continuous_const (y := (b p : ℝ))).smul (SmoothPush.sliceCont (hn p) α)).intervalIntegrable _ _
  rw [he]
  exact AddSubgroup.sum_mem _ fun p _ => AddSubgroup.zsmul_mem _ (domain_mem (slab_full (hs p))) _


open PolyhedralPush IntegerFlatMetric
lemma slice_dist (s t : ℝ) (x y : E m) :
    dist (timeSlice s x) (timeSlice t y) ^ 2 = dist s t ^ 2 + dist x y ^ 2 := by
  simp only [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ (n := m)]
  simp [timeSlice]

lemma slice_lip (m : ℕ) (s : ℝ) : LipschitzWith 1 (timeSlice (N := m) s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := slice_dist s s x y
  simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h
  rw [NNReal.coe_one, one_mul]
  nlinarith [dist_nonneg (x := x) (y := y)]

lemma affine_pwa (A : E m →L[ℝ] E N) (b : E N) : PiecewiseAffine (fun x => b + A x) :=
  fun _ _ => ⟨∅,finite_empty, fun _ _ => ⟨∅,Subset.rfl, by simp, A,b,fun _ _ => rfl⟩⟩

lemma slice_eq (s : ℝ) (x : E m) : timeSlice s x = timeSlice s (0 : E m) + spaceInclusion m x := by
  change timeSlice s x = timeSlice s (0 : E m) + timeSlice 0 x
  ext i
  cases i using Fin.cases <;> simp [timeSlice]

lemma slice_pwa (m : ℕ) (s : ℝ) : PiecewiseAffine (timeSlice (N := m) s) := by
  rw [show timeSlice (N := m) s = fun x => timeSlice s (0 : E m) + spaceInclusion m x from
    funext (slice_eq s)]
  exact affine_pwa _ _

lemma straight_linear (m : ℕ) (s : ℝ) :
    ∃ A : E (m+1) →L[ℝ] E (m+1), straightHomotopy (timeSlice (N := m) 0) (timeSlice s) = A := by
  refine ⟨(EuclideanSpace.proj 0).smulRight (timeSlice s (0 : E m)) +
    (spaceInclusion m).comp (spaceProjection m), ?_⟩
  funext x
  change (1-x 0) • timeSlice 0 (spaceProjection m x) + x 0 • timeSlice s (spaceProjection m x) =
    x 0 • timeSlice s (0 : E m) + timeSlice 0 (spaceProjection m x)
  rw [slice_eq s (spaceProjection m x),smul_add,sub_smul,one_smul]
  change _ + (_ + x 0 • timeSlice 0 (spaceProjection m x)) = _
  abel

lemma hom_unique {l : ℤ} {T : AmbientCurrent m l} {f g : E m → E N} {P Q}
    (h : IsHomotopyCurrent T f g P) (h' : IsHomotopyCurrent T f g Q) : P = Q := by
  obtain ⟨U,hu,hp⟩ := h
  obtain ⟨V,hv,hq⟩ := h'
  have he : U = V := ContinuousLinearMap.ext fun α => (hu α).trans (hv α).symm
  subst V
  exact NormalPush.unique hp hq

lemma hom_bound {l : ℤ} {T : AmbientCurrent m l} (ht : CompactNormal T) {s : ℝ} (hs : 0 ≤ s)
    {P} (hp : IsHomotopyCurrent T (timeSlice 0) (timeSlice s) P) :
    currentMass P ≤ ENNReal.ofReal s * currentMass T := by
  obtain ⟨U,hu,_⟩ := NormalPush.push ht (slice_lip m 0)
  obtain ⟨V,hv,_⟩ := NormalPush.push ht (slice_lip m s)
  obtain ⟨A,_,ha,_,hn,_,_,hb⟩ :=
    NormalPush.homotopy ht (slice_lip m 0) (slice_lip m s) hu.1 hv.1
  rw [hom_unique hp ha]
  have hd : supportDisplacement T (timeSlice 0) (timeSlice s) ≤ s := by
    apply NormalPush.disp_le hs
    intro x _
    have h := slice_dist 0 s x x
    rw [dist_self,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg hs] at h
    nlinarith
  simp only [NNReal.coe_one,max_self,one_pow,mul_one] at hb
  rw [← ENNReal.ofReal_toReal hn.2.1.ne]
  refine (ENNReal.ofReal_le_ofReal (hb.trans (mul_le_mul_of_nonneg_right hd
    ENNReal.toReal_nonneg))).trans ?_
  rw [ENNReal.ofReal_mul hs, ENNReal.ofReal_toReal ht.2.1.ne]

lemma cast_mass {l k : ℤ} (h : l = k) (B : AmbientCurrent m l) (A : AmbientCurrent m k)
    (he : ∀ α, A α = B (Eq.mpr (congrArg (AmbientTest m) h) α)) :
    currentMass A = currentMass B := by
  subst k
  exact congrArg currentMass (ContinuousLinearMap.ext he)

lemma fill_chain {N : ℕ} {l : ℤ} (C : PolyhedralChain N (l+1)) :
    fillingBoundary (m := l) C ∈ polyhedralIn univ l := by
  unfold fillingBoundary
  have aux {i k : ℤ} (h : i = k) (T : AmbientCurrent N i) (hT : T ∈ polyhedralIn univ i) :
      (h ▸ T : AmbientCurrent N k) ∈ polyhedralIn univ k := by subst k; exact hT
  exact aux (add_sub_cancel_right l 1) _ (PolyhedralOperations.boundary C.property)
lemma cylinder {i : ℕ} (hd : 0 < d) (b : Index m i → ℤ) (T : PolyhedralChain m m)
    (he : T.val = stepCurrent a d i b) {s : ℝ} (hs : 0 ≤ s)
    (U V : PolyhedralChain (m+1) m) (hu : IsPushLimit T.val (timeSlice 0) U.val)
    (hv : IsPushLimit T.val (timeSlice s) V.val) :
    ∃ B : PolyhedralChain (m+1) m, ∃ C : PolyhedralChain (m+1) ((m:ℤ)+1),
      (V-U-B).val = fillingBoundary (m := m) C ∧
      polyhedralMass B ≤ ENNReal.ofReal s * currentMass (currentBoundary T.val) ∧
      polyhedralMass C ≤ ENNReal.ofReal s * polyhedralMass T := by
  have ht := PolyhedralPush.normal T
  obtain ⟨A,D,ha,hD,_,_,hid,_⟩ :=
    NormalPush.homotopy ht (slice_lip m 0) (slice_lip m s) hu hv
  have hm : A ∈ polyhedralIn univ ((m : ℤ)+1) := by
    obtain ⟨P,hp,hq⟩ := ha
    rw [he] at hp
    let W : PolyhedralChain (m+1) ((m : ℤ)+1) := ⟨P, step_product a hd i b hp⟩
    obtain ⟨M,hM⟩ := straight_linear m s
    rw [hM] at hq
    have hl : PiecewiseAffine M := by simpa using affine_pwa M 0
    obtain ⟨Q,_,_,uniq⟩ := PolyhedralPush.push M.lipschitzWith hl
    rw [← uniq _ W A hq]
    exact (Q _ W).property
  let C : PolyhedralChain (m+1) ((m:ℤ)+1) := ⟨A,hm⟩
  let J : PolyhedralChain (m+1) m := ⟨fillingBoundary (m := m) C,fill_chain C⟩
  let B := V-U-J
  refine ⟨B,C,?_,?_,hom_bound ht hs ha⟩
  · rw [show V-U-B = J by unfold B; abel]
  · rw [polyhedralMass,cast_mass (sub_add_cancel (m : ℤ) 1) D B.val ?_]
    · exact hom_bound (SmoothPush.bdNormal ht) hs hD
    intro α
    change V.val α - U.val α - fillingBoundary (m := m) C α = _
    rw [IntegerFlatMetric.fill_apply, hid]
    change A _ + _ - A _ = _
    abel


lemma push_fill {l : ℤ} (P : ∀ k : ℤ, PolyhedralChain m k →+ PolyhedralChain N k)
    (hb : ∀ k (T : PolyhedralChain m k) (U : PolyhedralChain m (k-1)),
      U.val = currentBoundary T.val → (P (k-1) U).val = currentBoundary (P k T).val)
    (D : PolyhedralChain m l) (C : PolyhedralChain m (l+1)) (h : D.val = fillingBoundary (m := l) C) :
    (P l D).val = fillingBoundary (m := l) (P (l+1) C) := by
  have aux {i k : ℤ} (e : i-1 = k) (X : PolyhedralChain m i) (Y : PolyhedralChain m k)
      (he : Y.val = (e ▸ currentBoundary X.val : AmbientCurrent m k)) :
      (P k Y).val = (e ▸ currentBoundary (P i X).val : AmbientCurrent N k) := by
    subst k
    exact hb i _ _ he
  exact aux (add_sub_cancel_right l 1) C D h

lemma slice_adapted {H : E (m+1) → E N} {f : E m → E N} {s : ℝ} {v : Fin (m+1) → E m}
    (hf : Adapted f v) (he : ∀ x ∈ convexHull ℝ (range v), H (timeSlice s x) = f x) :
    Adapted H (timeSlice s ∘ v) := by
  obtain ⟨A,b,ha⟩ := hf
  refine ⟨A.comp (spaceProjection m), b, ?_⟩
  let S := convexHull ℝ (range v)
  have hc : Convex ℝ (timeSlice s '' S) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ u w hu hw huw
    refine ⟨_,convex_convexHull ℝ _ hx hy hu hw huw,?_⟩
    ext i
    cases i using Fin.cases <;> simp [timeSlice,← add_mul,huw]
  have hs : range (timeSlice s ∘ v) ⊆ timeSlice s '' S :=
    range_subset_iff.mpr fun i => ⟨v i,subset_convexHull ℝ _ (mem_range_self i),rfl⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := convexHull_min hs hc hy
  simp only [he x hx,ha hx,ContinuousLinearMap.comp_apply,assemble_space]

lemma endpoint {H : E (m+1) → E N} {f : E m → E N} {s : ℝ} {D : ℝ≥0}
    (hf : LipschitzWith L f) (ha : PiecewiseAffine f)
    (hH : LipschitzWith D H) (he : ∀ x ∈ cube a d, H (timeSlice s x) = f x)
    (P : PolyhedralChain (m+1) m →+ PolyhedralChain N m)
    (hp : ∀ X, IsPushLimit X.val H (P X).val)
    (T : PolyhedralChain m m) (ht : T.val ∈ polyhedralIn (cube a d) m)
    (Q : PolyhedralChain N m) (hq : IsPushLimit T.val f Q.val) :
    ∃ U : PolyhedralChain (m+1) m, IsPushLimit T.val (timeSlice s) U.val ∧ P U = Q := by
  obtain ⟨R,hr,_,_⟩ := PolyhedralPush.push hf ha
  obtain ⟨S,hs,_,_⟩ := PolyhedralPush.push (slice_lip m s) (slice_pwa m s)
  refine ⟨S m T,(hs _ T).1,?_⟩
  let G := (P.comp (S m) - R m).ker
  let J := G.map (polyhedralIn univ (m : ℤ) (N := m)).subtype
  have hj : T.val ∈ J := by
    refine (AddSubgroup.closure_le J).mpr ?_ (PolyhedralPush.cut (k := m) ha ht)
    rintro _ ⟨v,hv,had,rfl⟩
    let X : PolyhedralChain m m := ⟨_,PolyhedralOperations.simplex_mem v (subset_univ _)⟩
    refine ⟨X,?_,rfl⟩
    change P (S m X) - R m X = 0
    apply sub_eq_zero.mpr
    apply Subtype.ext
    have hslice : Adapted (timeSlice s) v :=
      ⟨spaceInclusion m, timeSlice s (0 : E m), fun x _ => slice_eq s x⟩
    have hX : (S m X).val = orderedSimplex (timeSlice s ∘ v) :=
      NormalPush.unique (hs _ X).1 (PolyhedralPush.simplex (slice_lip m s) v hslice).1
    have Hpush := hp (S m X)
    rw [hX] at Hpush
    have had' := slice_adapted had (fun x hx => he x (hv hx))
    rw [NormalPush.unique Hpush (PolyhedralPush.simplex hH _ had').1,
      NormalPush.unique (hr _ X).1 (PolyhedralPush.simplex hf v had).1]
    congr 1
    exact funext fun i => he _ (hv (subset_convexHull ℝ _ (mem_range_self i)))
  obtain ⟨U,hu,hu'⟩ := hj
  have e : U = T := Subtype.ext hu'
  subst U
  exact (sub_eq_zero.mp (show P (S m T) - R m T = 0 from hu)).trans
    (Subtype.ext (NormalPush.unique (hr _ T).1 hq))


lemma flat_of_bridge {i : ℕ} (hd : 0 < d) (b : Index m i → ℤ) (T : PolyhedralChain m m)
    (he : T.val = stepCurrent a d i b) {s : ℝ} (hs : 0 ≤ s)
    {H : E (m+1) → E N} {f g : E m → E N} {D : ℝ≥0}
    (hf : LipschitzWith L f) (hg : LipschitzWith L g) (hfa : PiecewiseAffine f) (hga : PiecewiseAffine g)
    (hH : LipschitzWith D H) (hA : PiecewiseAffine H)
    (h0 : ∀ x ∈ cube a d, H (timeSlice 0 x) = g x)
    (h1 : ∀ x ∈ cube a d, H (timeSlice s x) = f x)
    (P Q : PolyhedralChain N m) (hp : IsPushLimit T.val f P.val) (hq : IsPushLimit T.val g Q.val) :
    polyhedralFlat (P-Q) ≤ ENNReal.ofReal ((D+1 : ℝ)^(m+1) * s) *
      (polyhedralMass T + currentMass (currentBoundary T.val)) := by
  obtain ⟨R,hr,_,_⟩ := PolyhedralPush.push hH hA
  have ht : T.val ∈ polyhedralIn (cube a d) m := he.symm ▸ step_mem a hd i b
  obtain ⟨U,hu,eu⟩ := endpoint hg hga hH h0 (R m) (fun X => (hr _ X).1) T ht Q hq
  obtain ⟨V,hv,ev⟩ := endpoint hf hfa hH h1 (R m) (fun X => (hr _ X).1) T ht P hp
  obtain ⟨B,C,e,hb,hc⟩ := cylinder hd b T he hs U V hu hv
  have h := push_fill R (fun k X => (hr k X).2.2.2) _ _ e
  rw [map_sub,map_sub,eu,ev] at h
  refine (IntegerFlatMetric.flat_le (P-Q) (R m B) (R _ C) ?_).trans ?_
  · intro α
    rw [← IntegerFlatMetric.fill_apply, ← h]
    change (P-Q).val α = (R m B).val α + ((P-Q).val α - (R m B).val α)
    abel
  have hb' := (hr _ B).2.1
  have hc' := (hr _ C).2.1
  have aux (n : ℕ) (hn : n ≤ m+1) :
      ENNReal.ofReal (D : ℝ)^n ≤ ENNReal.ofReal ((D+1 : ℝ)^(m+1)) := by
    rw [← ENNReal.ofReal_pow D.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    exact (pow_le_pow_left₀ D.coe_nonneg (by linarith : (D : ℝ) ≤ D+1) n).trans
      (pow_le_pow_right₀ (by simp) hn)
  rw [ENNReal.ofReal_mul (by positivity),mul_add,add_comm]
  apply add_le_add
  · rw [mul_assoc]
    exact hc'.trans (mul_le_mul' (aux _ (by omega)) hc)
  · rw [mul_assoc]
    exact hb'.trans (mul_le_mul' (aux _ (by omega)) hb)
lemma rank_ext (σ : Equiv.Perm (Fin m)) :
    ∃ τ : Equiv.Perm (Fin (m+1)), τ 0 = Fin.last m ∧ ∀ i, τ i.succ = (σ i).castSucc := by
  let f : Fin (m+1) → Fin (m+1) := Fin.cons (Fin.last m) (fun i => (σ i).castSucc)
  have hi : Function.Injective f := by
    intro i l
    cases i using Fin.cases <;> cases l using Fin.cases <;> simp [f, Fin.castSucc_ne_last,
      Ne.symm (Fin.castSucc_ne_last _)]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),rfl,fun i => by
    change f i.succ = (σ i).castSucc
    simp [f]⟩

lemma raise_tile {k : ℕ} (hjk : j ≤ k) (a : E m) {D : ℝ}
    (hw : width D k = width d j) (n : Fin (2^k)) (t : Tile m j) :
    ∃ u : Tile (m+1) k, ∀ i : Fin (m+1),
      timeSlice (n.val * width d j) (vertex a d j t i) =
        vertex (timeSlice 0 a) D k u i.castSucc := by
  obtain ⟨τ,h0,hτ⟩ := rank_ext t.2
  let p : Index (m+1) k := Fin.cons n (fun l => (t.1 l).castLE (Nat.pow_le_pow_right (by decide) hjk))
  refine ⟨(p,τ),?_⟩
  intro i
  ext b
  cases b using Fin.cases with
  | zero =>
    have hi : ¬Fin.last m < i := not_lt.mpr (Fin.le_last i)
    simp [vertex,corner,p,timeSlice,h0,hw,hi]
  | succ l => simp [vertex,corner,p,timeSlice,hτ,hw]; rfl

lemma slice_combo (s : ℝ) (x y : E m) {u v : ℝ} (h : u+v=1) :
    timeSlice s (u • x + v • y) = u • timeSlice s x + v • timeSlice s y := by
  ext i
  cases i using Fin.cases <;> simp [timeSlice,← add_mul,h]

lemma bridge_end {k r : ℕ} (hd : 0 < d) {D : ℝ} (hD : 0 < D) (hjk : j ≤ k)
    (hw : width D k = width d j) (hrj : r ≤ j) (n : Fin (2^k))
    (F : E (m+1) → E N) (f : E m → E N)
    (ha : ∀ t, Adapted f (vertex a d r t))
    (he : ∀ x ∈ cube a d, F (timeSlice (n.val * width d j) x) = f x) :
    ∀ x ∈ cube a d, chart (timeSlice 0 a) D F k (timeSlice (n.val * width d j) x) = f x := by
  intro x hx
  let s := n.val * width d j
  obtain ⟨t,ht⟩ := tile_exists hd j hx
  obtain ⟨u,hu⟩ := raise_tile hjk a hw n t
  obtain ⟨v,hv⟩ := nested a hd hrj t
  obtain ⟨A,b,hf⟩ := ha v
  let R := simplex (timeSlice 0 a) D k u
  let G := affinePart (timeSlice 0 a) D u F
  let S := {y | timeSlice s y ∈ R ∧ G (timeSlice s y) = b + A y}
  have hc : Convex ℝ S := by
    intro y hy z hz p q h₁ h₂ hpq
    change timeSlice _ _ ∈ R ∧ G _ = _
    rw [slice_combo _ _ _ hpq]
    refine ⟨convex_convexHull ℝ _ hy.1 hz.1 h₁ h₂ hpq,?_⟩
    have hg : G (p • timeSlice s y + q • timeSlice s z) =
        p • G (timeSlice s y) + q • G (timeSlice s z) := affine_combo _ _ _ _ hpq _ _
    rw [hg,hy.2,hz.2,smul_add,smul_add,map_add,map_smul,map_smul]
    linear_combination (norm := abel) Convex.combo_self hpq b
  have hm : range (vertex a d j t) ⊆ S := by
    rintro _ ⟨l,rfl⟩
    have hl := hf (hv (subset_convexHull ℝ _ (mem_range_self l)))
    change timeSlice (n.val * width d j) _ ∈ R ∧
      affinePart _ _ _ _ (timeSlice (n.val * width d j) _) = _
    rw [hu l,affine_vertex _ hD,← hu l,he _ (vertex_cube a hd t _)]
    exact ⟨subset_convexHull ℝ _ ⟨l.castSucc,(hu l).symm⟩,hl⟩
  obtain ⟨h1,h2⟩ := convexHull_min hm hc ht
  exact (chart_eq hD u F h1).trans (h2.trans (hf (hv ht)).symm)


def spatialClip (a : E m) (d : ℝ) := clip a d ∘ spaceProjection m

lemma spatial_lip (a : E m) (d : ℝ) : LipschitzWith (m+1) (spatialClip a d) := by
  have hp : LipschitzWith 1 (spaceProjection m) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := slice_dist (x 0) (y 0) (spaceProjection m x) (spaceProjection m y)
    rw [split_assemble,split_assemble] at h
    rw [NNReal.coe_one,one_mul]
    nlinarith [dist_nonneg (x := x) (y := y),sq_nonneg (dist (x 0) (y 0))]
  simpa [spatialClip] using (clip_lip a d).comp hp

def timeWeight (s : ℝ) (z : E (m+1)) := min 1 (max 0 (z 0 / s))

def blend (a : E m) (d s : ℝ) (f g : E m → E N) (z : E (m+1)) :=
  (1-timeWeight s z) • g (spatialClip a d z) + timeWeight s z • f (spatialClip a d z)

lemma blend_start (s : ℝ) (f g : E m → E N) : ∀ x ∈ cube a d,
    blend a d s f g (timeSlice 0 x) = g x := by
  intro x hx
  simp [blend,timeWeight,spatialClip,clip_id hx]

lemma blend_end {s : ℝ} (hs : 0 < s) (f g : E m → E N) : ∀ x ∈ cube a d,
    blend a d s f g (timeSlice s x) = f x := by
  intro x hx
  simp [blend,timeWeight,spatialClip,clip_id hx,div_self hs.ne']
lemma blend_lip (hd : 0 < d) {s : ℝ} (hs : 0 < s) {f g : E m → E N}
    (hf : LipschitzWith L f) (hg : LipschitzWith L g) (h : ∀ x ∈ cube a d, dist (f x) (g x) ≤ s) :
    LipschitzWith (L * (m+1) + 1) (blend a d s f g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let p := spatialClip a d
  let u := timeWeight s x
  let v := timeWeight s y
  let M := ((L * (m+1) : ℝ≥0) : ℝ) * dist x y
  have h₁ : ‖g (p x) - g (p y)‖ ≤ M := by
    rw [← dist_eq_norm]
    exact (hg.comp (spatial_lip a d)).dist_le_mul _ _
  have h₂ : ‖f (p x) - f (p y)‖ ≤ M := by
    rw [← dist_eq_norm]
    exact (hf.comp (spatial_lip a d)).dist_le_mul _ _
  have h₃ : ‖f (p y) - g (p y)‖ ≤ s := by
    rw [← dist_eq_norm]
    exact h _ (clip_mem a hd _)
  have hu : 0 ≤ u := le_min zero_le_one (le_max_left _ _)
  have hu' : 0 ≤ 1-u := sub_nonneg.mpr (min_le_left _ _)
  have h₄ : |u-v| * s ≤ dist x y := by
    have hw : LipschitzWith 1 (fun r : ℝ => min 1 (max 0 r)) := by
      simpa using (LipschitzWith.const (1 : ℝ)).min ((LipschitzWith.const (0 : ℝ)).max
        (LipschitzWith.id (α := ℝ)))
    have hh := hw.dist_le_mul (x 0 / s) (y 0 / s)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div,abs_of_pos hs] at hh
    exact ((le_div_iff₀ hs).mp hh).trans (by rw [← Real.dist_eq]; exact PiLp.dist_apply_le x y 0)
  have he : blend a d s f g x - blend a d s f g y =
      ((1-u) • (g (p x) - g (p y)) + u • (f (p x) - f (p y))) +
        (u-v) • (f (p y) - g (p y)) := by
    unfold blend
    dsimp only [p,u,v]
    module
  rw [dist_eq_norm,he,NNReal.coe_add,NNReal.coe_one,add_mul,one_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hu,abs_of_nonneg hu']
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁ hu') (mul_le_mul_of_nonneg_left h₂ hu)).trans
      (le_of_eq (show (1-u)*M + u*M = M by ring))
  · rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)).trans h₄

lemma bridge_scale (hd : 0 < d) {u : ℝ} (hu : 0 < u) (l : ℕ) :
    ∃ j ≥ l, ∃ k ≥ j, ∃ D : ℝ, 0 < D ∧ width D k = width d j ∧
      ∃ n : Fin (2^k), u ≤ n.val * width d j ∧ n.val * width d j ≤ 2 * u := by
  obtain ⟨j, hj, hw⟩ := ((eventually_ge_atTop l).and
    ((width_zero d).eventually (gt_mem_nhds hu))).exists
  have hp := width_pos hd j
  let b := ⌊u / width d j⌋₊ + 1
  have hb : u ≤ (b : ℝ) * width d j := by
    unfold b
    push_cast
    exact ((div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)).le
  have hb' : (b : ℝ) * width d j ≤ 2 * u := by
    unfold b
    push_cast
    linarith [(le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hu.le hp.le))]
  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt b (by decide : (1 : ℕ) < 2)
  let k := max j q
  have hk : b < 2^k := hq.trans_le (Nat.pow_le_pow_right (by decide) (le_max_right j q))
  refine ⟨j,hj,k,le_max_left _ _,(2:ℝ)^k * width d j,by positivity,?_,⟨b,hk⟩,hb,hb'⟩
  unfold width
  field_simp


def bridgeLip (m : ℕ) (L : ℝ≥0) := lip (m+1) (L*(m+1)+1) * ((m+1 : ℕ)+1 : ℝ≥0)

lemma bridge (hd : 0 < d) {u : ℝ} (hu : 0 < u) {f g : E m → E N}
    (hf : LipschitzWith L f) (hg : LipschitzWith L g) (h : ∀ x ∈ cube a d, dist (f x) (g x) ≤ u)
    {j k : ℕ} (ha : ∀ t, Adapted f (vertex a d j t)) (hb : ∀ t, Adapted g (vertex a d k t)) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 2*u ∧ ∃ H : E (m+1) → E N,
      LipschitzWith (bridgeLip m L) H ∧ PiecewiseAffine H ∧
      (∀ x ∈ cube a d, H (timeSlice 0 x) = g x) ∧ (∀ x ∈ cube a d, H (timeSlice s x) = f x) := by
  obtain ⟨l,hl,r,hr,D,hD,hw,n,hn,hn'⟩ := bridge_scale hd hu (max j k)
  let s := n.val * width d l
  have hs : 0 < s := hu.trans_le hn
  let G := blend a d s f g
  have hG : LipschitzWith (L * (m+1) + 1) G := blend_lip hd hs hf hg fun x hx => (h x hx).trans hn
  refine ⟨s,hs,hn',chart (timeSlice 0 a) D G r, chart_lip hD hG.lipschitzOnWith r,
    chart_pwa _ hD _ _,?_,bridge_end hd hD hr hw (le_max_left j k |>.trans hl) n G f ha
      (blend_end hs f g)⟩
  let z : Fin (2^r) := ⟨0,by positivity⟩
  have hz : (z.val : ℝ) * width d l = 0 := by simp [z]
  have h0 := bridge_end hd hD hr hw (le_max_right j k |>.trans hl) z G g hb
  rw [hz] at h0
  exact h0 (blend_start s f g)

theorem flat : Spec.flat := by
  intro m _ L
  let D := bridgeLip m L
  let C := ((D : ℝ) + 1)^(m+1) * 2
  refine ⟨C,by unfold C; positivity,?_⟩
  intro N a d hd i b
  have ht : stepCurrent a d i b ∈ polyhedralIn univ m := by
    exact AddSubgroup.sum_mem _ fun p _ => AddSubgroup.zsmul_mem _
      (domain_mem (S := cell a d i p) (cube_full _ (width_pos hd i))) _
  let T : PolyhedralChain m m := ⟨_,ht⟩
  refine ⟨T,rfl,?_⟩
  intro j k f g hf hg hfa hga ha hb P Q hp hq
  let u := ⨆ x : cube a d, dist (f x) (g x)
  have hu (x : E m) (hx : x ∈ cube a d) : dist (f x) (g x) ≤ u := by
    have h : BddAbove (range (fun x : cube a d => dist (f x) (g x))) := by
      refine ((cube_compact a d).image (hf.continuous.dist hg.continuous)).bddAbove.mono ?_
      rintro _ ⟨z,rfl⟩
      exact ⟨z,z.property,rfl⟩
    exact le_ciSup h (⟨x,hx⟩ : cube a d)
  have hu' : 0 ≤ u := dist_nonneg.trans (hu a fun _ => ⟨le_rfl,le_add_of_nonneg_right hd.le⟩)
  have hn := (PolyhedralPush.normal T).2
  have hm : polyhedralMass T + currentMass (currentBoundary T.val) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hn.1.ne,hn.2.ne⟩
  have hw : Tendsto (fun n => C * (u + width d n)) atTop (𝓝 (C * u)) := by
    simpa using ((width_zero d).const_add u).const_mul C
  apply ge_of_tendsto (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hw) (Or.inr hm))
  refine Eventually.of_forall fun n => ?_
  have hw' := width_pos hd n
  obtain ⟨s,hs,hs',H,hH,hA,h0,h1⟩ := bridge hd (show 0 < u + width d n by positivity)
    hf hg (fun x hx => (hu x hx).trans (le_add_of_nonneg_right hw'.le)) ha hb
  refine (flat_of_bridge (a := a) hd b T rfl hs.le hf hg hfa hga hH hA h0 h1 P Q hp hq).trans ?_
  refine mul_le_mul' ?_ le_rfl
  apply ENNReal.ofReal_le_ofReal
  change ((D : ℝ) + 1)^(m+1) * s ≤ C * (u + width d n)
  unfold C
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs' (by positivity)

end A056.DyadicChartApprox

