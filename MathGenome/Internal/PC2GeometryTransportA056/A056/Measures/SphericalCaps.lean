import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SphericalCaps
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_LEBESGUE_NORMALIZATION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ImageEstimate
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith

open MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace A056
noncomputable section

namespace Cap
variable {m : ℕ}

private lemma height_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a < 1/2) (hb' : b < 1/2) :
    √(1-b^2) - √(1-a^2) ≤ |a-b| := by
  have aux (x : ℝ) (hx : 0 ≤ x) (h : x < 1/2) :
      (√(1-x^2))^2 = 1-x^2 ∧ 1/2 ≤ √(1-x^2) := by
    have e := Real.sq_sqrt (show 0 ≤ 1-x^2 by nlinarith)
    exact ⟨e, by nlinarith [Real.sqrt_nonneg (1-x^2)]⟩
  obtain ⟨e, l⟩ := aux a ha ha'
  obtain ⟨f, k⟩ := aux b hb hb'
  have h : a^2-b^2 ≤ |a-b| := by
    calc
      _ = (a-b)*(a+b) := by ring
      _ ≤ |a-b| * 1 := mul_le_mul (le_abs_self _) (by linarith) (by linarith) (abs_nonneg _)
      _ = _ := mul_one _
  apply le_of_mul_le_mul_right _ (show 0 < √(1-b^2) + √(1-a^2) by linarith)
  nlinarith [mul_nonneg (abs_nonneg (a-b)) (show 0 ≤ √(1-b^2) + √(1-a^2) - 1 by linarith)]

private lemma chart {z : E (m+1)} (hz : ‖z‖ = 1) {u : ℝ} (hu : 0 < u) (hu' : u < 1/2) :
    ∃ (p : E (m+1) → E m) (g : E m → E (m+1)),
      LipschitzWith 1 p ∧ LipschitzOnWith 2 g (ball 0 u) ∧
      ball 0 (u/2) ⊆ p '' (sphere 0 1 ∩ ball z u) ∧
      sphere 0 1 ∩ ball z u ⊆ g '' ball 0 u := by
  letI : Fact (Module.finrank ℝ (E (m+1)) = m+1) := ⟨finrank_euclideanSpace_fin⟩
  let V := (ℝ ∙ z)ᗮ
  let e : V ≃ₗᵢ[ℝ] E m :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton m (𝕜 := ℝ)
      (show z ≠ 0 by intro h; simp [h] at hz)).repr
  let p := fun y => e (V.orthogonalProjectionOnto y)
  let g := fun x : E m => (e.symm x : E (m+1)) + √(1-‖x‖^2) • z
  have hp : LipschitzWith 1 p := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [p, e.isometry.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
    exact V.norm_orthogonalProjectionOnto_apply_le _
  have h0 : V.orthogonalProjectionOnto z = 0 := by
    apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
    simp [V]
  have hg : LipschitzOnWith 2 g (ball 0 u) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [mem_ball, dist_zero_right] at hx hy
    have h : |√(1-‖x‖^2) - √(1-‖y‖^2)| ≤ dist x y := by
      apply le_trans _ (abs_norm_sub_norm_le x y)
      apply abs_sub_le_iff.mpr
      exact ⟨by rw [abs_sub_comm]; exact height_le (norm_nonneg _) (norm_nonneg _) (hy.trans hu') (hx.trans hu'),
        height_le (norm_nonneg _) (norm_nonneg _) (hx.trans hu') (hy.trans hu')⟩
    refine (dist_add_add_le _ _ _ _).trans ?_
    rw [show dist (e.symm x : E (m+1)) (e.symm y : E (m+1)) = dist x y from e.symm.isometry.dist_eq x y, dist_eq_norm (_ • z), ← sub_smul,
      norm_smul, hz, mul_one, Real.norm_eq_abs]
    norm_num
    linarith
  refine ⟨p, g, hp, hg, ?_, ?_⟩
  · intro x hx
    rw [mem_ball, dist_zero_right] at hx
    refine ⟨g x, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_sphere, dist_zero_right]
      have ho := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (e.symm x).property
      have h : ‖g x‖^2 = 1 := by
        unfold g
        rw [norm_add_sq_real, real_inner_smul_right, ho, norm_smul, hz, mul_one, Real.norm_eq_abs,
          sq_abs, Submodule.norm_coe, e.symm.norm_map, Real.sq_sqrt (by nlinarith [norm_nonneg x])]
        ring
      nlinarith [norm_nonneg (g x)]
    · have h := hg.dist_le_mul (x := x) (y := 0) (by rw [mem_ball, dist_zero_right]; linarith)
        (mem_ball_self hu)
      have gz : g 0 = z := by simp [g]
      rw [gz, dist_zero_right] at h
      rw [mem_ball]
      norm_num at h
      linarith
    · simp [p, g, h0, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  · rintro y ⟨hy, dy⟩
    rw [mem_sphere, dist_zero_right] at hy
    rw [mem_ball, dist_comm, dist_eq_norm] at dy
    have hyz : 0 ≤ ⟪z,y⟫_ℝ := by
      have h := norm_sub_sq_real z y
      rw [hz, hy] at h
      nlinarith [norm_nonneg (z-y)]
    have py : (e.symm (p y) : E (m+1)) = y - ⟪z,y⟫_ℝ • z := by
      simp only [p, e.symm_apply_apply, Submodule.coe_orthogonalProjectionOnto_apply,
        V, Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ hz]
    refine ⟨p y, ?_, ?_⟩
    · have h := hp.dist_le_mul z y
      have pz : p z = 0 := by simp [p, h0]
      rw [pz, dist_zero_left, NNReal.coe_one, one_mul, dist_eq_norm] at h
      rw [mem_ball, dist_zero_right] <;> exact h.trans_lt dy
    · have eq : 1-‖p y‖^2 = ⟪z,y⟫_ℝ ^ 2 := by
        rw [← e.symm.norm_map (p y), ← Submodule.norm_coe, py, norm_sub_sq_real,
          real_inner_smul_right, real_inner_comm y z, norm_smul, hz, hy, Real.norm_eq_abs,
          mul_one, sq_abs]
        ring
      unfold g
      rw [py, eq, Real.sqrt_sq hyz, sub_add_cancel]
end Cap


theorem sphericalCaps (m : ℕ) :
    ∃ a b : ℝ≥0∞, 0 < a ∧ a ≤ b ∧ b < ∞ ∧
    ∀ z ∈ sphere (0 : E (m+1)) 1, ∀ u : ℝ, 0 < u → u < 1/2 →
      a * ENNReal.ofReal u ^ m ≤ H m (sphere (0 : E (m+1)) 1 ∩ ball z u) ∧
      H m (sphere (0 : E (m+1)) 1 ∩ ball z u) ≤ b * ENNReal.ofReal u ^ m := by
  refine ⟨ω m * ENNReal.ofReal (1/2) ^ m, ω m * 2 ^ m,
    pos_iff_ne_zero.mpr (mul_ne_zero (ω_pos m).ne' (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by norm_num)).ne')), ?_,
    ENNReal.mul_lt_top (ω_lt_top _) (ENNReal.pow_lt_top (by simp)), ?_⟩
  · have h : ENNReal.ofReal (1/2) ≤ 2 := by
      rw [← ENNReal.ofReal_ofNat 2]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    gcongr
  intro z hz u hu hu'
  rw [mem_sphere, dist_zero_right] at hz
  obtain ⟨p, g, hp, hg, h1, h2⟩ := Cap.chart hz hu hu'
  constructor
  · have h := (measure_mono (μ := H m) h1).trans
      (H_image_le_lipschitz hp.lipschitzOnWith (Nat.cast_nonneg m))
    rw [H_eq_lebesgueVolume, lebesgueVolume_ball _ (half_pos hu),
      show u/2 = 1/2*u by ring, ENNReal.ofReal_mul (by norm_num), mul_pow,
      ENNReal.coe_one, ENNReal.one_rpow, one_mul, ← mul_assoc] at h
    exact h
  · have h := (measure_mono (μ := H m) h2).trans
      (H_image_le_lipschitz hg (Nat.cast_nonneg m))
    rw [H_eq_lebesgueVolume, lebesgueVolume_ball _ hu, ENNReal.rpow_natCast,
      ENNReal.coe_ofNat, ← mul_assoc, mul_comm (2 ^ m : ℝ≥0∞)] at h
    exact h

private lemma capCover (m : ℕ) :
    ∃ t ⊆ sphere (0 : E (m+1)) 1, t.Finite ∧
      sphere (0 : E (m+1)) 1 ⊆ ⋃ z ∈ t, sphere 0 1 ∩ ball z (1/4) := by
  obtain ⟨t, ht, hf, hc⟩ := (isCompact_sphere (0 : E (m+1)) 1).finite_cover_balls
    (show (0 : ℝ) < 1/4 by norm_num)
  refine ⟨t, ht, hf, fun x hx => ?_⟩
  obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (hc hx)
  exact mem_iUnion₂.mpr ⟨z,hz,hx,h⟩

theorem sphereSurface (m : ℕ) :
    let σ := (H m).restrict (sphere (0 : E (m+1)) 1)
    IsFiniteMeasure σ ∧ σ ≠ 0 ∧ Measure.Regular σ := by
  intro σ
  obtain ⟨a,b,ha,_,hb,h⟩ := sphericalCaps m
  obtain ⟨t,ht,hf,hc⟩ := capCover m
  have fin : IsFiniteMeasure σ := by
    apply isFiniteMeasure_restrict.mpr
    apply ne_of_lt
    refine (measure_mono hc).trans_lt (measure_biUnion_lt_top hf fun z hz => ?_)
    exact (h z (ht hz) _ (by norm_num) (by norm_num)).2.trans_lt
      (ENNReal.mul_lt_top hb (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
  refine ⟨fin, ?_, inferInstance⟩
  obtain ⟨z,hz⟩ := (NormedSpace.sphere_nonempty (x := (0 : E (m+1)))).mpr zero_le_one
  have hp : 0 < σ univ := by
    rw [Measure.restrict_apply_univ]
    have hpos : 0 < a * ENNReal.ofReal (1/4) ^ m := pos_iff_ne_zero.mpr
      (mul_ne_zero ha.ne' (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by norm_num)).ne'))
    exact hpos.trans_le
      ((h z hz (1/4) (by norm_num) (by norm_num)).1.trans (measure_mono inter_subset_left))
  intro he
  simp [he] at hp


theorem sphereZeroCounting :
    (H 0).restrict (sphere (0 : E 1) 1) = Measure.count.restrict (sphere (0 : E 1) 1) := by
  obtain ⟨t,ht,hf,hc⟩ := capCover 0
  have hs : (sphere (0 : E 1) 1).Finite := by
    refine (hf.biUnion fun z hz => ?_).subset hc
    have hz' := ht hz
    rw [mem_sphere, dist_zero_right] at hz'
    obtain ⟨_,g,_,_,_,h⟩ := Cap.chart (m := 0) hz' (u := 1/4) (by norm_num) (by norm_num)
    exact ((Set.toFinite (ball (0 : E 0) (1/4))).image g).subset h
  have hsingle (x : E 1) : H 0 {x} = 1 := by
    have hc0 : c 0 = 1 := by simpa using c_natCast 0
    simp [H, hc0, Measure.hausdorffMeasure_zero_singleton]
  have heq (s : Set (E 1)) (h : s.Finite) : H 0 s = Measure.count s := by
    induction s, h using Set.Finite.induction_on with
    | empty => simp
    | @insert x s hx _ ih =>
      have hd : Disjoint s {x} := disjoint_singleton_right.mpr hx
      rw [← singleton_union, union_comm, measure_union hd (measurableSet_singleton _),
        measure_union hd (measurableSet_singleton _), ih, hsingle, Measure.count_singleton]
  ext s h
  rw [Measure.restrict_apply h, Measure.restrict_apply h]
  exact heq _ (hs.subset inter_subset_right)

end
end A056

