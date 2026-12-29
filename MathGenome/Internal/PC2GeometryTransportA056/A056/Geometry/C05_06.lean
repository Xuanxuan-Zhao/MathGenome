import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C05_06
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C05_05
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section
namespace A056.Geometry.C05_06
open GLattice Module Submodule Set Metric
local notation "P" => E 2
local notation "PlaneMap" => P ≃ₗ[ℝ] P

private lemma pair_range (b : Fin 2 → P) : range b = {b 0, b 1} := by
  ext x
  simp [Fin.exists_fin_two, eq_comm]

private lemma realize (B : PlaneMap) (u v : P) (h : span ℤ {u,v} = lattice B) :
    ∃ C : PlaneMap, lattice C = lattice B ∧ columns C 0 = u ∧ columns C 1 = v := by
  let f : Fin 2 → P := ![u,v]
  have hf : span ℤ (range f) = lattice B := by rw [pair_range]; exact h
  have ht : ⊤ ≤ span ℝ (range f) := by
    have hh : span ℝ (lattice B : Set P) = ⊤ := ZSpan.span_top (columns B)
    rw [← hh, ← hf]
    exact span_le.mpr (span_le_restrictScalars ℤ ℝ (range f))
  let b := basisOfTopLeSpanOfCardEqFinrank f ht (by simp [E])
  let C := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.equiv b (Equiv.refl _)
  have hc : ⇑(columns C) = f := by
    funext i
    simp [columns, C, b, coe_basisOfTopLeSpanOfCardEqFinrank]
  exact ⟨C, by rw [lattice, hc, hf], by rw [hc]; rfl, by rw [hc]; rfl⟩

private lemma gram (B : PlaneMap) :
    |B.toLinearMap.det| ^ 2 = ‖columns B 0‖ ^ 2 * ‖columns B 1‖ ^ 2 -
      inner ℝ (columns B 0) (columns B 1) ^ 2 := by
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have entry (i j : Fin 2) : LinearMap.toMatrix e e B.toLinearMap i j = columns B j i := by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    rfl
  rw [sq_abs, ← LinearMap.det_toMatrix e, Matrix.det_fin_two,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [entry, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
  ring

private lemma minimumPair (B : PlaneMap) :
    ∃ u v : P, span ℤ {u,v} = lattice B ∧
      ∀ x y : P, span ℤ {x,y} = lattice B → ‖u‖ + ‖v‖ ≤ ‖x‖ + ‖y‖ := by
  let f : P × P → ℝ := fun p => ‖p.1‖ + ‖p.2‖
  let p := (columns B 0, columns B 1)
  let S := {q : P × P | span ℤ {q.1,q.2} = lattice B ∧ f q ≤ f p}
  have hp : p ∈ S := ⟨by unfold lattice; rw [pair_range], le_rfl⟩
  have ht := lattice_finite_inter B (isBounded_closedBall (x := (0 : P)) (r := f p))
  have hs : S.Finite := by
    apply (ht.prod ht).subset
    rintro ⟨x,y⟩ ⟨h,hl⟩
    change span ℤ {x,y} = lattice B at h
    change ‖x‖ + ‖y‖ ≤ f p at hl
    simp only [Set.mem_prod, mem_inter_iff, mem_closedBall, dist_zero_right,
      SetLike.mem_coe, ← h]
    exact ⟨⟨by linarith [norm_nonneg y], subset_span (by simp)⟩,
      by linarith [norm_nonneg x], subset_span (by simp)⟩
  obtain ⟨q,hq,hm⟩ := hs.toFinset.exists_min_image f ⟨p,hs.mem_toFinset.mpr hp⟩
  have h := hs.mem_toFinset.mp hq
  refine ⟨q.1,q.2,h.1,fun x y he => ?_⟩
  rcases le_total (f (x,y)) (f p) with hl | hl
  · exact hm (x,y) (hs.mem_toFinset.mpr ⟨he,hl⟩)
  · exact h.2.trans hl

private lemma spanTest (u v : P) (L : Submodule ℤ P) :
    span ℤ {u,v} ≤ L ↔ u ∈ L ∧ v ∈ L := by
  simp [span_le, Set.insert_subset_iff]

private lemma shear (u v : P) : span ℤ {u,v-u} = span ℤ {u,v} := by
  apply le_antisymm
  · obtain ⟨h,k⟩ := (spanTest u v _).mp le_rfl
    exact (spanTest ..).mpr ⟨h, sub_mem k h⟩
  · obtain ⟨h,k⟩ := (spanTest u (v-u) _).mp le_rfl
    exact (spanTest ..).mpr ⟨h, by simpa using add_mem k h⟩

private lemma reduced (B : PlaneMap) :
    ∃ C : PlaneMap, lattice C = lattice B ∧
      let u := columns C 0
      let v := columns C 1
      0 ≤ inner ℝ u v ∧ 2 * inner ℝ u v ≤ ‖u‖^2 ∧ 2 * inner ℝ u v ≤ ‖v‖^2 := by
  obtain ⟨u,v,h,hm⟩ := minimumPair B
  obtain ⟨w,hw,he,hi⟩ : ∃ w : P, span ℤ {u,w} = lattice B ∧ ‖w‖ = ‖v‖ ∧
      0 ≤ inner ℝ u w := by
    rcases le_total 0 (inner ℝ u v) with hp|hp
    · exact ⟨v,h,rfl,hp⟩
    refine ⟨-v, ?_, norm_neg _, by rw [inner_neg_right]; linarith⟩
    rw [← h]
    apply le_antisymm
    · obtain ⟨s,t⟩ := (spanTest u v _).mp le_rfl
      exact (spanTest ..).mpr ⟨s, neg_mem t⟩
    · obtain ⟨s,t⟩ := (spanTest u (-v) _).mp le_rfl
      exact (spanTest ..).mpr ⟨s, by simpa using neg_mem t⟩
  obtain ⟨C,hC,h₀,h₁⟩ := realize B u w hw
  refine ⟨C,hC,?_⟩
  dsimp only
  rw [h₀,h₁]
  have hv : ‖w‖ ≤ ‖w-u‖ := by linarith [hm u (w-u) ((shear u w).trans hw)]
  have hu : ‖u‖ ≤ ‖u-w‖ := by
    linarith [hm w (u-w) (by rw [shear, Set.pair_comm, hw])]
  have hv' := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hu' := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [norm_sub_sq_real, real_inner_comm] at hv'
  rw [norm_sub_sq_real] at hu'
  exact ⟨hi,by linarith,by linarith⟩

private lemma detPos (B : PlaneMap) : 0 < |B.toLinearMap.det| := by
  rw [← LinearMap.det_toMatrix (columns B)]
  exact abs_pos.mpr (B.isUnit_det _ _).ne_zero

private lemma density (B C : PlaneMap) (h : lattice C = lattice B) (r : ℝ) (hr : 0 ≤ r) :
    spatialMean B r = ENNReal.ofReal (Real.pi * r^2 / |C.toLinearMap.det|) := by
  rw [C05_05.mean B r hr, ← covolume_congr C B h, covolume_eq_det,
    ENNReal.ofReal_div_of_pos (detPos C), ENNReal.ofReal_mul Real.pi_pos.le,
    ENNReal.ofReal_pow hr]
  simp [ω, euclideanVolume]

private lemma triangularLength (u v : P) (a : ℝ) (hu : ‖u‖ = a) (hv : ‖v‖ = a)
    (hi : inner ℝ u v = a^2/2) (x : P) (hx : x ∈ span ℤ {u,v}) (hn : x ≠ 0) :
    a ≤ ‖x‖ := by
  obtain ⟨m,n,h⟩ := mem_span_pair.mp hx
  have eq : ‖x‖^2 = ((↑(m^2 + m*n + n^2 : ℤ) : ℝ)) * a^2 := by
    rw [← h, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ n,
      norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right, hi, hu, hv, mul_pow, mul_pow, sq_abs, sq_abs]
    push_cast
    ring
  have hp : 0 < (m^2 + m*n + n^2 : ℤ) := by
    have hp : 0 < ((↑(m^2 + m*n + n^2 : ℤ) : ℝ)) := by
      by_contra! hh
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hh (sq_nonneg a)))
        (by rw [← eq]; exact pow_pos (norm_pos_iff.mpr hn) 2)
    exact_mod_cast hp
  have h1 : (1 : ℝ) ≤ (↑(m^2 + m*n + n^2 : ℤ) : ℝ) := by
    exact_mod_cast (show 1 ≤ (m^2 + m*n + n^2 : ℤ) by omega)
  nlinarith only [eq, le_mul_of_one_le_left (sq_nonneg a) h1, norm_nonneg x, sq_nonneg (a - ‖x‖)]

private lemma areaSq (r : ℝ) :
    (2 * Real.sqrt 3 * r^2)^2 = 3 / 4 * ((2*r)^2 * (2*r)^2) := by
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem attainment (B : PlaneMap) (a : ℝ) (ht : isTriangular (lattice B) a) :
    ballPacking (lattice B) (a / 2) ∧
    spatialMean B (a / 2) = ENNReal.ofReal (Real.pi / (2 * Real.sqrt 3)) := by
  obtain ⟨ha,C,hC,hn,hi⟩ := ht
  constructor
  · apply (GCellRadii.packing_iff B _ (by positivity)).mpr
    obtain ⟨x,hx,hne,he⟩ := (firstMinimum (lattice B) ⟨B,rfl⟩).1
    rw [hC,lattice,pair_range] at hx
    rw [← he]
    exact div_le_div_of_nonneg_right (triangularLength _ _ a (hn 0) (hn 1) hi x hx hne)
      (by norm_num)
  · rw [density B C hC.symm _ (by positivity)]
    have hg := gram C
    rw [hn,hn,hi] at hg
    have hd : |C.toLinearMap.det| = 2 * Real.sqrt 3 * (a/2)^2 := by
      have he : |C.toLinearMap.det|^2 = (2 * Real.sqrt 3 * (a/2)^2)^2 := by
        rw [hg, areaSq]
        ring
      nlinarith only [he,detPos C,show 0 < 2 * Real.sqrt 3 * (a/2)^2 by positivity]
    congr 1
    apply (div_eq_div_iff (detPos C).ne' (by positivity)).mpr
    rw [hd]
    ring

private lemma areaBound (x y z d r : ℝ) (hd : 0 < d) (hr : 0 ≤ r)
    (hx : 2*r ≤ x) (hy : 2*r ≤ y) (hz : 0 ≤ z) (hu : 2*z ≤ x^2)
    (hv : 2*z ≤ y^2) (hg : d^2 = x^2 * y^2 - z^2) :
    2 * Real.sqrt 3 * r^2 ≤ d ∧
    (d = 2 * Real.sqrt 3 * r^2 → x = 2*r ∧ y = 2*r ∧ z = (2*r)^2/2) := by
  have hp : 0 ≤ 2*r := by positivity
  have hx' := pow_le_pow_left₀ hp hx 2
  have hy' := pow_le_pow_left₀ hp hy 2
  have hxy := mul_le_mul hx' hy' (sq_nonneg _) (sq_nonneg _)
  have hzz := mul_le_mul hu hv (by positivity) (sq_nonneg _)
  have hs := areaSq r
  constructor
  · nlinarith only [hs,hzz,hxy,hg,hd,show 0 ≤ 2 * Real.sqrt 3 * r^2 by positivity]
  intro he
  rw [← he] at hs
  have eq : x^2 * y^2 = (2*r)^2 * (2*r)^2 := by nlinarith only [hs,hg,hxy,hzz]
  have ha : 0 < (2*r)^2 := by
    by_contra! h
    have h0 := le_antisymm h (sq_nonneg _)
    rw [h0] at hs
    nlinarith
  have ex : x = 2*r := by
    apply le_antisymm _ hx
    by_contra! h
    have ht := mul_lt_mul_of_lt_of_le_of_pos_of_nonneg
      (pow_lt_pow_left₀ h hp (by decide : 2 ≠ 0)) hy' ha (sq_nonneg _)
    exact ht.ne eq.symm
  rw [ex] at eq
  have ey := mul_left_cancel₀ ha.ne' eq
  refine ⟨ex, by nlinarith, ?_⟩
  rw [ex,ey] at hg
  nlinarith only [hg,hs,hz,ha]

theorem optimal (B : PlaneMap) (r : ℝ) (hr : 0 ≤ r) (hp : ballPacking (lattice B) r) :
    spatialMean B r ≤ ENNReal.ofReal (Real.pi / (2 * Real.sqrt 3)) ∧
    (spatialMean B r = ENNReal.ofReal (Real.pi / (2 * Real.sqrt 3)) ↔
      isTriangular (lattice B) (2 * r)) := by
  obtain ⟨C,hC,hred⟩ := reduced B
  obtain ⟨hz,hu,hv⟩ := hred
  have hl (i : Fin 2) : 2*r ≤ ‖columns C i‖ := by
    have hm := (GCellRadii.packing_iff B r hr).mp hp
    have hc : columns C i ∈ lattice B := by
      rw [← hC]
      exact subset_span (mem_range_self i)
    have hn := (firstMinimum (lattice B) ⟨B,rfl⟩).2
      ⟨_,hc,(columns C).ne_zero i,rfl⟩
    linarith
  have hd := detPos C
  obtain ⟨hbound,heq⟩ := areaBound _ _ _ _ r hd hr (hl 0) (hl 1) hz hu hv (gram C)
  have h3 : 0 < 2 * Real.sqrt 3 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [density B C hC r hr]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_iff₀ hd h3).mpr
    linarith only [mul_le_mul_of_nonneg_left hbound Real.pi_pos.le]
  · rw [density B C hC r hr, ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity),
      div_eq_div_iff hd.ne' h3.ne']
    intro he
    have he' : |C.toLinearMap.det| = 2 * Real.sqrt 3 * r^2 := by
      apply mul_left_cancel₀ Real.pi_pos.ne'
      linarith only [he]
    obtain ⟨h₀,h₁,hi⟩ := heq he'
    refine ⟨?_,C,hC.symm,?_,hi⟩
    · rw [← h₀]
      exact norm_pos_iff.mpr ((columns C).ne_zero 0)
    · intro i
      exact Fin.cases h₀ (fun j => by rw [Subsingleton.elim j 0]; exact h₁) i
  · intro ht
    simpa using (attainment B (2*r) ht).2

end A056.Geometry.C05_06
