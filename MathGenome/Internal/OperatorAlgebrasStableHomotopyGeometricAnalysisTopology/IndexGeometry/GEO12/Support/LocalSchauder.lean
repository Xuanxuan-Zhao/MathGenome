import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LocalSchauder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.FlatSchauder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SchauderJets
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SchauderJetComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SchauderHigher
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SchauderCharts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SchauderBundle
import Mathlib.Analysis.Calculus.ContDiff.Bounds

noncomputable section
open Set
open scoped ENNReal ContDiff
open ContinuousMultilinearMap
namespace IndexGeometry.GEO12.Localization
open Sobolev Parabolic.Systems Flat
variable {M : Manifold} {K : Type} [RCLike K] {T α H B r : ℝ}

/-- The Hölder bound on the coefficient is only needed on the active set.
The witness for each point may be taken on the spatial exterior of the cutoff. -/
theorem freeze_product {g : Fn M K} {a : Fn M ℝ} {z : X M × ℝ}
    {S : Set (X M × ℝ)} (ha : 0 ≤ α) (hr : 0 ≤ r) (hH : 0 ≤ H)
    (hz : z ∈ S) (hsize : ∀ p ∈ S, distance (M := M) p z ≤ r)
    (hcoeff : ∀ p ∈ S, ∀ q ∈ S, ‖a p - a q‖ ≤ H * distance (M := M) p q ^ α)
    (hg : Bound M T α B g) (hout : ∀ p ∈ slab M T, p ∉ S → g p = 0)
    (hzero : ∀ p ∈ S, ∃ q ∈ slab M T, g q = 0 ∧ distance (M := M) p q ≤ r) :
    Bound M T α (2 * H * r^α * B) (fun p => (a p - a z) • g p) := by
  have hB := hg.pos
  have hr' := Real.rpow_nonneg hr α
  have osc (p) (hp : p ∈ S) : ‖a p - a z‖ ≤ H * r^α :=
    (hcoeff p hp z hz).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (distance_nonneg _ _) (hsize p hp) ha) hH)
  have small (p) (hp : p ∈ slab M T) (hs : p ∈ S) : ‖g p‖ ≤ B * r^α := by
    obtain ⟨q,hq,e,d⟩ := hzero p hs
    have h := hg.diff p hp q hq
    rw [e,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (distance_nonneg _ _) d ha) hB)
  have half : H * r^α * B ≤ 2 * H * r^α * B := by
    nlinarith [mul_nonneg (mul_nonneg hH hr') hB]
  refine ⟨by positivity,?_,?_⟩
  · intro p hp
    by_cases hs : p ∈ S
    · rw [norm_smul]
      exact (mul_le_mul (osc p hs) (hg.norm p hp) (norm_nonneg _) (by positivity)).trans half
    rw [hout p hp hs,smul_zero,norm_zero]
    positivity
  intro p hp q hq
  have hd := Real.rpow_nonneg (distance_nonneg (M := M) p q) α
  have base := mul_le_mul_of_nonneg_right half hd
  by_cases hs : p ∈ S
  · have h1 : ‖(a p - a z) • (g p - g q)‖ ≤ H*r^α*B*distance (M := M) p q ^ α := by
      rw [norm_smul,mul_assoc (H*r^α)]
      exact mul_le_mul (osc p hs) (hg.diff p hp q hq) (norm_nonneg _) (by positivity)
    by_cases ht : q ∈ S
    · rw [show (a p - a z) • g p - (a q - a z) • g q =
          (a p - a z) • (g p - g q) + (a p - a q) • g q by
            simp only [sub_smul,smul_sub]; abel]
      apply (norm_add_le _ _).trans
      rw [norm_smul (a p - a q)]
      refine (add_le_add h1 (mul_le_mul (hcoeff p hs q ht) (small q hq ht)
        (norm_nonneg _) (by positivity))).trans_eq ?_
      ring
    rw [hout q hq ht,smul_zero,sub_zero]
    rw [hout q hq ht,sub_zero] at h1
    exact h1.trans base
  by_cases ht : q ∈ S
  · have h := hg.diff p hp q hq
    rw [hout p hp hs,zero_sub,norm_neg] at h
    rw [hout p hp hs,smul_zero,zero_sub,norm_neg,norm_smul]
    apply le_trans _ base
    rw [mul_assoc (H*r^α)]
    exact mul_le_mul (osc q ht) h (norm_nonneg _) (by positivity)
  rw [hout p hp hs,hout q hq ht,smul_zero,smul_zero,sub_zero,norm_zero]
  exact (mul_nonneg (by positivity) hd).trans base

def perturbation (M : Manifold) (A : Fn M (Mat M)) (z : X M × ℝ) (v : Fn M K) : Fn M K :=
  fun p => ∑ i, ∑ j, (A p i j - A z i j) • secondEntry (M := M) v i j p

theorem perturbation_bound {v : Fn M K} {A : Fn M (Mat M)} {z : X M × ℝ}
    {S : Set (X M × ℝ)} (ha : 0 ≤ α) (hr : 0 ≤ r) (hH : 0 ≤ H)
    (hz : z ∈ S) (hsize : ∀ p ∈ S, distance (M := M) p z ≤ r)
    (hcoeff : ∀ i j, ∀ p ∈ S, ∀ q ∈ S,
      ‖A p i j - A q i j‖ ≤ H * distance (M := M) p q ^ α)
    (hv : Regular (M := M) univ (Icc 0 T) 2 v) (hc : cost M T 2 α v < ⊤)
    (hout : ∀ p ∈ slab M T, p ∉ S → ∀ i j, secondEntry (M := M) v i j p = 0)
    (hzero : ∀ _ : Ix M, ∀ p ∈ S, ∃ q ∈ slab M T, q ∉ S ∧ distance (M := M) p q ≤ r) :
    Bound M T α ((M.dim:ℝ)^2 * (2 * H * r^α) * (cost M T 2 α v).toReal)
      (perturbation M A z v) := by
  let F (i j : Ix M) (p : X M × ℝ) := (A p i j - A z i j) • secondEntry (M := M) v i j p
  let D := 2 * H * r^α * (cost M T 2 α v).toReal
  have hD : 0 ≤ D := by unfold D; positivity
  have h (i j : Ix M) : Bound M T α D (F i j) := by
    apply freeze_product (a := fun p => A p i j) ha hr hH hz hsize (hcoeff i j)
      ((cost_components hc hv).2.2 i j) (fun p hp hs => hout p hp hs i j)
    intro p hp
    obtain ⟨q,hq,hs,d⟩ := hzero i p hp
    exact ⟨q,hq,hout q hq hs i j,d⟩
  have hsum := bound_sum (T := T) (α := α) (F := fun i p => ∑ j, F i j p)
    (mul_nonneg (Nat.cast_nonneg (Fintype.card (Ix M))) hD)
    (fun i => bound_sum (F := F i) hD (h i))
  apply hsum.mono
  simp only [Ix,Fintype.card_fin,D]
  exact le_of_eq (by ring)

theorem freeze_equation {v f : Fn M K} {A : Fn M (Mat M)} (z : X M × ℝ)
    (he : ∀ p ∈ slab M T, velocity (M := M) v T p =
      (∑ i, ∑ j, A p i j • secondEntry (M := M) v i j p) + f p) :
    equation (M := M) (A z) T v (fun p => perturbation M A z v p + f p) := by
  intro x t ht
  let p := (x,t)
  change velocity (M := M) v T p = (∑ i, ∑ j, A z i j • secondEntry (M := M) v i j p) +
    (perturbation M A z v p + f p)
  rw [he p ⟨mem_univ _,ht⟩]
  simp only [perturbation, sub_smul, Finset.sum_sub_distrib]
  abel

/-- A uniform estimate after localization, with all lower terms included in f.
Only the matrix at the freezing point needs ellipticity for this step. -/
theorem compact_estimate (M : Manifold) (K : Type) [RCLike K] {l L T₀ : ℝ}
    (ha : 0 < α) (ha1 : α < 1) (hl : 0 < l) (hlL : l ≤ L) (ht₀ : 0 < T₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ∈ Ioc 0 T₀, ∀ r H : ℝ, 0 ≤ r → 0 ≤ H →
    C * ((M.dim:ℝ)^2 * (2 * H * r^α)) ≤ 1 / 4 →
    ∀ (A : Fn M (Mat M)) (z : X M × ℝ) (S : Set (X M × ℝ)),
    elliptic (M := M) l L (A z) → z ∈ S →
    (∀ p ∈ S, distance (M := M) p z ≤ r) →
    (∀ i j, ∀ p ∈ S, ∀ q ∈ S,
      ‖A p i j - A q i j‖ ≤ H * distance (M := M) p q ^ α) →
    (∀ _ : Ix M, ∀ p ∈ S, ∃ q ∈ slab M T, q ∉ S ∧ distance (M := M) p q ≤ r) →
    ∀ v f : Fn M K, data (M := M) α T v f → cost M T 2 α v < ⊤ →
    (∀ p ∈ slab M T, p ∉ S → ∀ i j, secondEntry (M := M) v i j p = 0) →
    (∀ p ∈ slab M T, velocity (M := M) v T p =
      (∑ i, ∑ j, A p i j • secondEntry (M := M) v i j p) + f p) →
    (cost M T 2 α v).toReal ≤ 4*C*inputCost M T α v f := by
  obtain ⟨C,hC,hflat⟩ := flat_estimate M K α l L T₀ ha ha1 hl hlL ht₀
  refine ⟨C,hC,?_⟩
  intro T ht r H hr hH hsmall A z S he hz hsize hcoeff hzero v f hd hc hout hEq
  let D := (M.dim:ℝ)^2 * (2 * H * r^α)
  let R := (cost M T 2 α v).toReal
  let F := (cost M T 0 α f).toReal
  let Z := (cost M T 2 α (trace M v)).toReal
  let g : Fn M K := fun p => perturbation M A z v p + f p
  have hb : Bound M T α (D*R + F) g :=
    (perturbation_bound ha.le hr hH hz hsize hcoeff hd.2.1 hc hout hzero).add
      (forcing_bound hd.2.2.1)
  have hg : cost M T 0 α g < ⊤ := hb.cost_le.trans_lt ENNReal.ofReal_lt_top
  have hd' : data (M := M) α T v g := ⟨hd.1,hd.2.1,hg,hd.2.2.2⟩
  have h := hflat T ht (A z) he v g hd' (freeze_equation z hEq)
  have hz' : cost M T 2 α (trace M v) < ⊤ := hd.2.2.2
  change cost M T 2 α v ≤ ENNReal.ofReal C *
    (cost M T 0 α g + cost M T 2 α (trace M v)) at h
  have h' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hg.ne,hz'.ne⟩)) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC.le,ENNReal.toReal_add hg.ne hz'.ne] at h'
  have hb' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb.cost_le
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hb.pos)] at hb'
  have hR : 0 ≤ R := ENNReal.toReal_nonneg
  have hZ : 0 ≤ Z := ENNReal.toReal_nonneg
  change C * D ≤ _ at hsmall
  change R ≤ C * ((cost M T 0 α g).toReal + Z) at h'
  change R ≤ 4*C*(F+Z)
  linarith only [h',mul_le_mul_of_nonneg_left hb' hC.le,
    mul_le_mul_of_nonneg_right hsmall hR,mul_nonneg hC.le hZ]

open Filter Topology

theorem choose_radius (M : Manifold) (C H : ℝ) (ha : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ ∈ Ioc 0 δ,
    C * ((M.dim:ℝ)^2 * (2 * H * (3*ρ)^α)) ≤ 1 / 4 := by
  let F (ρ : ℝ) := C * ((M.dim:ℝ)^2 * (2 * H * (3*ρ)^α))
  have h : Continuous F := by unfold F; fun_prop (disch := positivity)
  have h0 : F 0 < 1 / 4 := by simp [F, Real.zero_rpow ha.ne']
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp (h.continuousAt.eventually (gt_mem_nhds h0))
  refine ⟨d/2,by positivity,fun ρ hρ => le_of_lt (hsub ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq,sub_zero,abs_of_pos hρ.1]
  linarith [hρ.2]

abbrev box (M : Manifold) (x : X M) (ρ T : ℝ) :=
  Metric.closedBall x ρ ×ˢ Icc 0 T

theorem box_exterior {x : X M} {ρ : ℝ} (hr : 0 < ρ) (i : Ix M)
    (p : X M × ℝ) (hp : p ∈ box M x ρ T) :
    ∃ q ∈ slab M T, q ∉ box M x ρ T ∧ distance (M := M) p q ≤ 3*ρ := by
  let y := p.1 + Pi.single i (3*ρ)
  have h : dist p.1 y = 3*ρ := by
    simp [y,dist_eq_norm,Pi.norm_single ,hr.le]
  refine ⟨(y,p.2),⟨mem_univ _,hp.2⟩,?_,by simp [distance,h]⟩
  intro hy
  have h1 : dist p.1 x ≤ ρ := Metric.mem_closedBall.mp hp.1
  have h2 : dist y x ≤ ρ := Metric.mem_closedBall.mp hy.1
  rw [dist_comm] at h2
  linarith [dist_triangle p.1 x y]

theorem box_estimate (M : Manifold) (K : Type) [RCLike K] {l L T₀ : ℝ}
    (ha : 0 < α) (ha1 : α < 1) (hl : 0 < l) (hlL : l ≤ L) (ht₀ : 0 < T₀)
    (hH : 0 ≤ H) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ ρ ∈ Ioc 0 δ, ∀ T ∈ Ioc 0 T₀, T ≤ ρ^2 →
    ∀ (A : Fn M (Mat M)) (x : X M),
    elliptic (M := M) l L (A (x,T)) →
    (∀ i j, ∀ p ∈ box M x ρ T, ∀ q ∈ box M x ρ T,
      ‖A p i j - A q i j‖ ≤ H * distance (M := M) p q ^ α) →
    ∀ v f : Fn M K, Regular (M := M) univ (Icc 0 T) 2 v →
    cost M T 2 α v < ⊤ → cost M T 0 α f < ⊤ → cost M T 2 α (trace M v) < ⊤ →
    (∀ t ∈ Icc 0 T, tsupport (fun y => v (y,t)) ⊆ Metric.closedBall x ρ) →
    (∀ p ∈ slab M T, velocity (M := M) v T p =
      (∑ i, ∑ j, A p i j • secondEntry (M := M) v i j p) + f p) →
    (cost M T 2 α v).toReal ≤ C*inputCost M T α v f := by
  obtain ⟨C,hC,h⟩ := compact_estimate M K ha ha1 hl hlL ht₀
  obtain ⟨δ,hδ,hs⟩ := choose_radius M C H ha
  refine ⟨4*C,δ,by positivity,hδ,?_⟩
  intro ρ hρ T ht htρ A x he hcoeff v f hv hc hf hz hsupp hEq
  have hr := hρ.1
  refine h T ht (3*ρ) H (by positivity) hH (hs ρ hρ) A (x,T) (box M x ρ T)
    he ⟨Metric.mem_closedBall_self hr.le,ht.1.le,le_rfl⟩ ?_ hcoeff
    (box_exterior hr) v f ⟨?_,hv,hf,hz⟩ hc ?_ hEq
  · intro p hp
    have hd : dist p.1 x ≤ ρ := Metric.mem_closedBall.mp hp.1
    have ht' : |p.2 - T| ≤ ρ^2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hp.2.2)]
      linarith [hp.2.1]
    change dist p.1 x + Real.sqrt |p.2-T| ≤ 3*ρ
    linarith [Real.sqrt_le_iff.mpr ⟨hr.le,ht'⟩]
  · refine ⟨Metric.closedBall x ρ,isCompact_closedBall _ _,?_⟩
    intro y hy t ht'
    by_contra hne
    exact hy (hsupp t ht' (subset_closure hne))
  · intro p hp hnot i j
    have ho : p.1 ∉ tsupport (fun y => v (y,p.2)) :=
      fun hm => hnot ⟨hsupp p.2 hp.2 hm,hp.2⟩
    unfold secondEntry d2
    have hh : p.1 ∉ tsupport (fun y => fderiv ℝ (fun w => v (w,p.2)) y (Pi.single j 1)) :=
      fun hm => ho (tsupport_fderiv_apply_subset ℝ (Pi.single j 1) hm)
    rw [fderiv_of_notMem_tsupport ℝ hh]
    simp

/-- Iteration for nested domains parameterized by t. The a priori upper
bound drops out. The gap exponent is preserved. -/
theorem nested_estimate (u : ℝ → ℝ) (k : ℕ) {a b A B : ℝ}
    (hab : a < b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hub : ∀ t ∈ Ico a b, u t ≤ B)
    (hstep : ∀ t ∈ Ico a b, ∀ s ∈ Ioo t b,
      u t ≤ u s / (2 * 2^k) + A / (s-t)^k) :
    u a ≤ 2 * 2^k * A / (b-a)^k := by
  let F (t : ℝ) := (b-t)^k * u t
  have step (t) (ht : t ∈ Ico a b) :
      F t ≤ F ((t+b)/2) / 2 + 2^k * A := by
    let s := (t+b)/2
    have hs : s ∈ Ioo t b := ⟨by unfold s; linarith [ht.2],by unfold s; linarith [ht.2]⟩
    have e : b-t = 2*(s-t) := by unfold s; ring
    have e' : b-s = s-t := by unfold s; ring
    have hp := sub_pos.mpr hs.1
    apply (mul_le_mul_of_nonneg_left (hstep t ht s hs)
      (pow_nonneg (sub_nonneg.mpr ht.2.le) k)).trans
    change _ ≤ (b-s)^k * u s / 2 + 2^k*A
    rw [e,e',mul_pow]
    exact le_of_eq (by field_simp)
  have bound (n : ℕ) (t) (ht : t ∈ Ico a b) :
      F t ≤ 2 * 2^k * A + (1/2:ℝ)^n * ((b-a)^k * B) := by
    induction n generalizing t with
    | zero =>
      rw [pow_zero,one_mul]
      apply le_add_of_nonneg_of_le (by positivity)
      exact (mul_le_mul_of_nonneg_left (hub t ht) (pow_nonneg (sub_nonneg.mpr ht.2.le) k)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr ht.2.le)
          (sub_le_sub_left ht.1 b) _) hB)
    | succ n ih =>
      have h := ih ((t+b)/2) ⟨by linarith [ht.1,ht.2],by linarith [ht.2]⟩
      rw [pow_succ]
      linarith only [step t ht,h]
  rw [le_div_iff₀ (pow_pos (sub_pos.mpr hab) k),mul_comm]
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_const ((b-a)^k * B)
  have hx := ge_of_tendsto' (tendsto_const_nhds (x := 2*2^k*A) |>.add hlim)
    (fun n => bound n a ⟨le_rfl,hab⟩)
  simpa [F] using hx

/-- Spatial difference quotients give a free interpolation length. -/
theorem gradient_interpolation {v : Fn M K} {S : ℝ}
    (hv : Regular (M := M) univ (Icc 0 T) 2 v)
    (hB : 0 ≤ B) (hS : 0 ≤ S) (hr : 0 < r)
    (hs : ∀ p ∈ slab M T, ‖v p‖ ≤ S)
    (hh : ∀ i, ∀ p ∈ slab M T, ‖secondEntry (M := M) v i i p‖ ≤ B)
    (i : Ix M) (p : X M × ℝ) (hp : p ∈ slab M T) :
    ‖firstEntry M v i p‖ ≤ 2*r*B + 4*S/r := by
  let e : X M := Pi.single i 1
  let y (s : ℝ) := p.1 + s • e
  let F (s : ℝ) := v (y s,p.2)
  let G (s : ℝ) := firstEntry M v i (y s,p.2)
  let J (s : ℝ) := secondEntry (M := M) v i i (y s,p.2)
  have hu := regular_space hv hp.2
  have h1 : ∀ s, HasDerivAt F (G s) s :=
    spatial_line (M := M) (hu.differentiable (by simp)) p.1 e
  have h2 : ∀ s, HasDerivAt G (J s) s :=
    spatial_line (M := M) ((partialC1 hu e).differentiable one_ne_zero) p.1 e
  let b := B + 2*S/r^2
  have hb : B ≤ b := le_add_of_nonneg_right (by positivity)
  have hF : ‖F r - F 0‖ ≤ b*r^2 := by
    apply (norm_sub_le _ _).trans
    apply (add_le_add (hs (y r,p.2) ⟨mem_univ _,hp.2⟩)
      (hs (y 0,p.2) ⟨mem_univ _,hp.2⟩)).trans
    unfold b
    rw [add_mul, div_mul_cancel₀ _ (by positivity : r^2 ≠ 0)]
    linarith [mul_nonneg hB (sq_nonneg r)]
  have hi := line_interpolate F G J h1 h2 hr (hB.trans hb) hF
    (fun s => (hh i (y s,p.2) ⟨mem_univ _,hp.2⟩).trans hb)
  have eq : 2*b*r = 2*r*B + 4*S/r := by unfold b; field_simp; ring
  rw [eq] at hi
  simpa only [G,y,zero_smul,add_zero,Prod.mk.eta] using hi

theorem holder_interpolation {g : Fn M K} {S : ℝ}
    (ha : 0 ≤ α) (ha1 : α ≤ 1) (hB : 0 ≤ B) (hS : 0 ≤ S) (hr : 0 < r)
    (hs : ∀ p ∈ slab M T, ‖g p‖ ≤ S)
    (hl : ∀ p ∈ slab M T, ∀ q ∈ slab M T, ‖g p - g q‖ ≤ B * distance (M := M) p q) :
    Bound M T α (S + B*r^(1-α) + 2*S/r^α) g := by
  refine ⟨by positivity,fun p hp => (hs p hp).trans
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))),?_⟩
  intro p hp q hq
  let d := distance (M := M) p q
  have hd : 0 ≤ d := distance_nonneg _ _
  have hd' := Real.rpow_nonneg hd α
  by_cases e : d ≤ r
  · apply (hl p hp q hq).trans
    have h : d^(1-α) * d^α = d := by
      rw [← Real.rpow_add_of_nonneg hd (sub_nonneg.mpr ha1) ha,sub_add_cancel,Real.rpow_one]
    change B*d ≤ _ * d^α
    calc
      _ = B*d^(1-α)*d^α := by rw [mul_assoc,h]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hd'
        exact ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hd e (sub_nonneg.mpr ha1)) hB).trans
          (le_add_of_nonneg_left hS)).trans (le_add_of_nonneg_right (by positivity))
  apply (norm_sub_le _ _).trans
  apply (add_le_add (hs p hp) (hs q hq)).trans
  rw [← two_mul]
  calc
    _ = 2*S/r^α * r^α := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (by positivity))
      (Real.rpow_le_rpow hr.le (le_of_not_ge e) ha) (by positivity) (by positivity)

theorem BoundOn.toFlat {g : Fn M K} (h : BoundOn M (slab M T) α B g) :
    Bound M T α B g := ⟨h.pos,h.norm,h.diff⟩

theorem product_supported {Q : Set (X M × ℝ)} {f g : Fn M K}
    (hf : BoundOn M Q α H f) (hg : Bound M T α B g)
    (hs : ∀ p ∈ slab M T, p ∉ Q → g p = 0) :
    Bound M T α (2*H*B) (fun p => f p * g p) := by
  have hH := hf.pos
  have hB := hg.pos
  have h2 : H*B ≤ 2*H*B := by nlinarith
  refine ⟨by positivity,?_,?_⟩
  · intro p hp
    by_cases h : p ∈ Q
    · rw [norm_mul]
      exact (mul_le_mul (hf.norm p h) (hg.norm p hp) (norm_nonneg _) hH).trans h2
    rw [hs p hp h,mul_zero,norm_zero]
    positivity
  intro p hp q hq
  have hd := Real.rpow_nonneg (distance_nonneg (M := M) p q) α
  have base : H*(B*distance (M := M) p q^α) ≤ 2*H*B*distance (M := M) p q^α := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 hd
  have hg' := hg.diff p hp q hq
  by_cases h : p ∈ Q
  · by_cases k : q ∈ Q
    · rw [show f p * g p - f q * g q =
        f p * (g p - g q) + (f p - f q) * g q by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul]
      refine (add_le_add (mul_le_mul (hf.norm p h) hg' (norm_nonneg _) hH)
        (mul_le_mul (hf.diff p h q k) (hg.norm q hq) (norm_nonneg _)
          (mul_nonneg hH hd))).trans_eq ?_
      ring
    rw [hs q hq k,mul_zero,sub_zero,norm_mul]
    rw [hs q hq k,sub_zero] at hg'
    exact (mul_le_mul (hf.norm p h) hg' (norm_nonneg _) hH).trans base
  rw [hs p hp h,mul_zero,zero_sub,norm_neg]
  by_cases k : q ∈ Q
  · rw [hs p hp h,zero_sub,norm_neg] at hg'
    rw [norm_mul]
    exact (mul_le_mul (hf.norm q k) hg' (norm_nonneg _) hH).trans base
  rw [hs q hq k,mul_zero,norm_zero]
  exact (mul_nonneg hH (mul_nonneg hB hd)).trans base

theorem product_bound {f g : Fn M K} (hf : Bound M T α H f) (hg : Bound M T α B g) :
    Bound M T α (2*H*B) (fun p => f p * g p) :=
  product_supported (Q := slab M T) ⟨hf.pos,hf.norm,hf.diff⟩ hg
    (fun _ hp hn => False.elim (hn hp))

variable {m : ℕ}

def rhs (A : Coeff M K m) (v f : Unknown M K m) (u : Fin m) : Fn M K :=
  fun p => (∑ i, ∑ w, A.B p i u w * firstEntry M (v w) i p) +
    (∑ w, A.C p u w * v w p) + f u p

theorem rhs_bound {x : X M} {ρ : ℝ} {A : Coeff M K m} {v f : Unknown M K m} {F : ℝ}
    (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hb : ∀ i u w, BoundOn M (box M x ρ T) α H (fun p => A.B p i u w))
    (hc : ∀ u w, BoundOn M (box M x ρ T) α H (fun p => A.C p u w))
    (hs : ∀ u, ∀ t ∈ Icc 0 T, tsupport (fun y => v u (y,t)) ⊆ Metric.closedBall x ρ)
    (hv : ∀ w, Bound M T α B (v w))
    (hg : ∀ i w, Bound M T α B (firstEntry M (v w) i))
    (hf : ∀ w, Bound M T α F (f w)) (u : Fin m) :
    Bound M T α (((M.dim:ℝ)+1) * m * (2*H*B) + F) (rhs A v f u) := by
  have ho (w) (p) (hp : p ∈ slab M T) (hn : p ∉ box M x ρ T) :
      p.1 ∉ tsupport (fun y => v w (y,p.2)) :=
    fun hy => hn ⟨hs w p.2 hp.2 hy,hp.2⟩
  have hv0 (w) (p) (hp : p ∈ slab M T) (hn : p ∉ box M x ρ T) : v w p = 0 := by
    by_contra h
    exact ho w p hp hn (subset_closure h)
  have hg0 (i w) (p) (hp : p ∈ slab M T) (hn : p ∉ box M x ρ T) :
      firstEntry M (v w) i p = 0 := by
    unfold firstEntry
    rw [fderiv_of_notMem_tsupport ℝ (ho w p hp hn)]
    rfl
  have hp : 0 ≤ 2*H*B := by positivity
  have h1 (i : Ix M) := bound_sum
    (F := fun w p => A.B p i u w * firstEntry M (v w) i p) hp
    (fun w => product_supported (hb i u w) (hg i w) (hg0 i w))
  have h2 := bound_sum (F := fun i p => ∑ w, A.B p i u w * firstEntry M (v w) i p)
    (mul_nonneg (Nat.cast_nonneg _) hp) h1
  have h3 := bound_sum (F := fun w p => A.C p u w * v w p) hp
    (fun w => product_supported (hc u w) (hv w) (hv0 w))
  apply ((h2.add h3).add (hf u)).mono
  simp only [Ix,Fintype.card_fin]
  exact le_of_eq (by ring)

theorem system_box_estimate (M : Manifold) (K : Type) [RCLike K] {l L T₀ : ℝ}
    (ha : 0 < α) (ha1 : α < 1) (hl : 0 < l) (hlL : l ≤ L) (ht₀ : 0 < T₀)
    (hH : 0 ≤ H) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ ρ ∈ Ioc 0 δ, ∀ T ∈ Ioc 0 T₀, T ≤ ρ^2 →
    ∀ (m : ℕ) (A : Coeff M K m) (x : X M),
    elliptic (M := M) l L (A.A (x,T)) →
    (∀ i j, ∀ p ∈ box M x ρ T, ∀ q ∈ box M x ρ T,
      ‖A.A p i j - A.A q i j‖ ≤ H * distance (M := M) p q ^ α) →
    (∀ i u w, BoundOn M (box M x ρ T) α H (fun p => A.B p i u w)) →
    (∀ u w, BoundOn M (box M x ρ T) α H (fun p => A.C p u w)) →
    ∀ v f : Unknown M K m, solves (M := M) univ (Icc 0 T) A v f →
    (∀ u, Regular (M := M) univ (Icc 0 T) 2 (v u)) →
    (∀ u, cost M T 2 α (v u) < ⊤) →
    (∀ u, cost M T 2 α (trace M (v u)) < ⊤) →
    (∀ u, ∀ t ∈ Icc 0 T, tsupport (fun y => v u (y,t)) ⊆ Metric.closedBall x ρ) →
    ∀ B F : ℝ, 0 ≤ B → (∀ w, Bound M T α B (v w)) →
    (∀ i w, Bound M T α B (firstEntry M (v w) i)) →
    (∀ w, Bound M T α F (f w)) →
    ∀ u, (cost M T 2 α (v u)).toReal ≤ C *
      (2*(((M.dim:ℝ)+1)*m*(2*H*B)+F) + (cost M T 2 α (trace M (v u))).toReal) := by
  obtain ⟨C,δ,hC,hδ,h⟩ := box_estimate M K ha ha1 hl hlL ht₀ hH
  refine ⟨C,δ,hC,hδ,?_⟩
  intro ρ hr T ht htρ m A x he hA hb hc v f eq hv hcost hz hs B F hB hV hG hF u
  have hrhs := rhs_bound hH hB hb hc hs hV hG hF u
  have hfin := hrhs.cost_le.trans_lt ENNReal.ofReal_lt_top
  have hest := h ρ hr T ht htρ A.A x he hA (v u) (rhs A v f u)
    (hv u) (hcost u) hfin (hz u) (hs u)
  have hbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrhs.cost_le
  rw [ENNReal.toReal_ofReal (mul_nonneg zero_le_two hrhs.pos)] at hbound
  refine (hest ?_).trans (mul_le_mul_of_nonneg_left (add_le_add hbound le_rfl) hC.le)
  rintro ⟨y,t⟩ hp
  simpa only [velocity,secondEntry,rhs,firstEntry,add_assoc] using eq y (mem_univ _) t hp.2 u

section Interior
variable {D U : Set (X M)} {I : Set ℝ} {v : Fn M K} {a b S : ℝ}

def timeSemi (M : Manifold) {V : Type} [NormedAddCommGroup V]
    (D : Set (X M)) (I : Set ℝ) (α : ℝ) (g : Fn M V) :=
  ⨆ x ∈ D, ⨆ t ∈ I, ⨆ u ∈ I, ⨆ _ : t ≠ u,
    ENNReal.ofReal (‖g (x,t) - g (x,u)‖ / |t-u| ^ ((1+α)/2))

theorem jet_summand {k i j : ℕ} (hij : i + 2*j ≤ k) :
    let g := mixed (M := M) D I i j v
    supCost (M := M) (D ×ˢ I) g +
      (if i + 2*j = k then seminorm (M := M) (D ×ˢ I) α g else 0) +
      (if i + 2*j + 1 = k then timeSemi M D I α g else 0) ≤
    localNorm (M := M) D I k α v := by
  unfold localNorm
  dsimp only
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
    (Finset.mem_range.mpr (show j < k / 2 + 1 by omega)))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => (zero_le : (0:ℝ≥0∞) ≤ _))
    (Finset.mem_range.mpr (show i < k - 2*j + 1 by omega)))
  exact le_rfl

theorem jet_sup {k i j : ℕ} (hij : i + 2*j ≤ k) (hB : 0 ≤ B)
    (hn : localNorm (M := M) D I k α v ≤ ENNReal.ofReal B)
    {p : X M × ℝ} (hp : p ∈ D ×ˢ I) :
    ‖mixed (M := M) D I i j v p‖ ≤ B := by
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  refine le_trans ?_ ((jet_summand hij).trans hn)
  refine le_trans ?_ (le_self_add.trans le_self_add)
  exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)

theorem spatial_regular (hv : Regular (M := M) D I 2 v) {t : ℝ} (ht : t ∈ I) :
    ContDiffOn ℝ 2 (fun x => v (x,t)) D := by
  let e := continuousMultilinearCurryFin0 ℝ ℝ K
  have h := (hv 0 (by decide)).2.1 t ht
  simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply] at h
  simpa [e,Function.comp_def] using e.contDiff.comp_contDiffOn h

theorem spatial_norm (hD : IsOpen D) (hB : 0 ≤ B)
    (hn : localNorm (M := M) D I 2 α v ≤ ENNReal.ofReal B)
    {t : ℝ} (ht : t ∈ I) {x : X M} (hx : x ∈ D) (i : ℕ) (hi : i ≤ 2) :
    ‖iteratedFDeriv ℝ i (fun y => v (y,t)) x‖ ≤ B := by
  have hh := jet_sup (i := i) (j := 0) hi hB hn (p := (x,t)) ⟨hx,ht⟩
  unfold mixed at hh
  rw [iteratedFDerivWithin_of_isOpen _ hD hx] at hh
  simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply] at hh
  rw [← (continuousMultilinearCurryFin0 ℝ ℝ K).symm.norm_iteratedFDeriv_comp_left]
  exact hh

theorem first_time_increment (hD : IsOpen D) (hB : 0 ≤ B)
    (hn : localNorm (M := M) D I 2 α v ≤ ENNReal.ofReal B)
    {t u : ℝ} (ht : t ∈ I) (hu : u ∈ I) {x : X M} (hx : x ∈ D)
    (i : Ix M) :
    ‖firstEntry M v i (x,t) - firstEntry M v i (x,u)‖ ≤ B * |t-u|^((1+α)/2) := by
  by_cases he : t = u
  · subst t
    rw [sub_self,norm_zero]; positivity
  let g := mixed (M := M) D I 1 0 v
  have htime : timeSemi M D I α g ≤ ENNReal.ofReal B :=
    le_add_self.trans ((jet_summand (i := 1) (j := 0) (by decide : 1+2*0 ≤ 2)).trans hn)
  have hg : ‖g (x,t) - g (x,u)‖ ≤ B * |t-u|^((1+α)/2) := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr he)) _)).mp
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    refine le_trans ?_ htime
    exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le t (le_iSup_of_le ht
      (le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le he le_rfl))))))
  have e (s : ℝ) : g (x,s) ![Pi.single i 1] 0 = firstEntry M v i (x,s) := by
    unfold g mixed
    rw [iteratedFDerivWithin_of_isOpen _ hD hx]
    simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply]
    let iso := (continuousMultilinearCurryFin0 ℝ ℝ K).symm.toContinuousLinearEquiv
    change iteratedFDeriv ℝ 1 (iso ∘ fun y => v (y,s)) x ![Pi.single i 1] 0 = _
    rw [iso.iteratedFDeriv_comp_left]
    simp [iso,firstEntry]
  rw [← e t,← e u]
  exact (jet_norm (M := M) (g (x,t)-g (x,u)) ![Pi.single i 1]
    (by intro k; fin_cases k; simp [Pi.norm_single])).trans hg

theorem spatial_increments (hD : IsOpen D) (hc : Convex ℝ D) (hB : 0 ≤ B)
    (hv : controlled (M := M) D I 2 α B v)
    {t : ℝ} (ht : t ∈ I) {x y : X M} (hx : x ∈ D) (hy : y ∈ D) :
    ‖v (x,t) - v (y,t)‖ ≤ B * dist x y ∧
    ∀ i, ‖firstEntry M v i (x,t) - firstEntry M v i (y,t)‖ ≤ B * dist x y := by
  let f := fun z => v (z,t)
  have hf (z) (hz : z ∈ D) : ContDiffAt ℝ 2 f z :=
    (spatial_regular hv.1 ht).contDiffAt (hD.mem_nhds hz)
  rw [dist_eq_norm]
  constructor
  · apply hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
      (fun z hz => (hf z hz).differentiableAt (by simp)) _ hy hx
    intro z hz
    rw [← norm_iteratedFDeriv_one]
    exact spatial_norm hD hB hv.2 ht hz 1 (by decide)
  intro i
  have hdf (z) (hz : z ∈ D) : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf z hz).fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt (by simp)
  have h2 (z) (hz : z ∈ D) : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ B := by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact spatial_norm hD hB hv.2 ht hz 2 le_rfl
  have h := hc.norm_image_sub_le_of_norm_fderiv_le hdf h2 hy hx
  have h' := (fderiv ℝ f x - fderiv ℝ f y).le_opNorm (Pi.single i 1)
  rw [Pi.norm_single,norm_one,mul_one] at h'
  exact h'.trans h

theorem time_increment (hab : a < b) (hB : 0 ≤ B)
    (hv : controlled (M := M) D (Icc a b) 2 α B v)
    {t u : ℝ} (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) {x : X M} (hx : x ∈ D) :
    ‖v (x,t) - v (x,u)‖ ≤ B * |t-u| := by
  have hd := ((hv.1 1 (by decide)).1 x hx).differentiableOn (by simp)
  have h (s) (hs : s ∈ Icc a b) :
      ‖derivWithin (fun w => v (x,w)) (Icc a b) s‖ ≤ B := by
    have h' := jet_sup (i := 0) (j := 1) (by decide) hB hv.2 (p := (x,s)) ⟨hx,hs⟩
    unfold mixed at h'
    rw [norm_iteratedFDerivWithin_zero,norm_iteratedFDerivWithin_one _
      (uniqueDiffOn_Icc hab s hs)] at h'
    simpa only [norm_derivWithin_eq_norm_fderivWithin] using h'
  exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hd s hs).hasDerivWithinAt) h hu ht

/-- Both lower orders are parabolically Lipschitz at distances at most one.
The spatial and time segments stay in the same cylinder. -/
theorem lower_increments (hD : IsOpen D) (hc : Convex ℝ D) (hB : 0 ≤ B)
    (ha : 0 ≤ α) (hab : a < b) (hv : controlled (M := M) D (Icc a b) 2 α B v)
    {p q : X M × ℝ} (hp : p ∈ D ×ˢ Icc a b) (hq : q ∈ D ×ˢ Icc a b)
    (hd : distance (M := M) p q ≤ 1) :
    ‖v p - v q‖ ≤ B * distance (M := M) p q ∧
    ∀ i, ‖firstEntry M v i p - firstEntry M v i q‖ ≤ B * distance (M := M) p q := by
  let d := |p.2-q.2|
  have hs : Real.sqrt d ≤ 1 := (le_add_of_nonneg_left dist_nonneg).trans hd
  have hle : d ≤ Real.sqrt d := by
    calc
      d = (Real.sqrt d)^2 := (Real.sq_sqrt (abs_nonneg _)).symm
      _ ≤ _ := by nlinarith [Real.sqrt_nonneg d]
  have he : d^((1+α)/2) ≤ Real.sqrt d := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (hle.trans hs) (by norm_num) (by linarith)
  obtain ⟨h0,h1⟩ := spatial_increments hD hc hB hv hp.2 hp.1 hq.1
  unfold distance
  rw [mul_add]
  constructor
  · apply (norm_sub_le_norm_sub_add_norm_sub _ (v (q.1,p.2)) _).trans
    exact add_le_add h0 ((time_increment hab hB hv hp.2 hq.2 hq.1).trans
      (mul_le_mul_of_nonneg_left hle hB))
  intro i
  apply (norm_sub_le_norm_sub_add_norm_sub _ (firstEntry M v i (q.1,p.2)) _).trans
  exact add_le_add (h1 i) ((first_time_increment hD hB hv.2 hp.2 hq.2 hq.1 i).trans
    (mul_le_mul_of_nonneg_left he hB))

theorem inner_gradient (hD : IsOpen D) (hc : Convex ℝ D) (hB : 0 ≤ B)
    (hr : 0 < r) (hv : controlled (M := M) D I 2 α B v)
    (hs : ∀ p ∈ D ×ˢ I, ‖v p‖ ≤ S)
    {x : X M} (hx : Metric.closedBall x r ⊆ D) {t : ℝ} (ht : t ∈ I)
    (i : Ix M) :
    ‖firstEntry M v i (x,t)‖ ≤ B*r + 2*S/r := by
  let e : X M := Pi.single i 1
  let y := fun s : ℝ => x+s • e
  let g := fun s : ℝ => firstEntry M v i (y s,t)
  let f := fun s : ℝ => v (y s,t) - s • g 0
  have hdist (s : ℝ) (hs' : 0 ≤ s) : dist (y s) x = s := by
    simp [y,dist_eq_norm,norm_smul,e,Pi.norm_single,abs_of_nonneg hs']
  have hy (s) (hs' : s ∈ Icc 0 r) : y s ∈ D :=
    hx (Metric.mem_closedBall.mpr ((hdist s hs'.1).le.trans hs'.2))
  have h0 : y 0 = x := by simp [y]
  have hd (s) (hs' : s ∈ Icc 0 r) : HasDerivWithinAt f (g s - g 0) (Icc 0 r) s := by
    have he : HasDerivAt y e s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const e).const_add x
    have hf := ((spatial_regular hv.1 ht).contDiffAt
      (hD.mem_nhds (hy s hs'))).differentiableAt (by simp)
    have hh : HasDerivAt (fun u => v (y u,t)) (g s) s :=
      hf.hasFDerivAt.comp_hasDerivAt s he
    simpa only [one_smul] using! (hh.sub ((hasDerivAt_id' s).smul_const (g 0))).hasDerivWithinAt
  have hg (s) (hs' : s ∈ Icc 0 r) : ‖g s - g 0‖ ≤ B*r := by
    have h := (spatial_increments hD hc hB hv ht (hy s hs') (hy 0 ⟨le_rfl,hr.le⟩)).2 i
    apply h.trans
    rw [h0,hdist _ hs'.1]
    exact mul_le_mul_of_nonneg_left hs'.2 hB
  have hh := (convex_Icc (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le hd hg
    (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le)
  unfold f at hh
  rw [zero_smul,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_pos hr,sub_right_comm,norm_sub_rev] at hh
  have hvs := (norm_sub_le _ _).trans (add_le_add
    (hs (y r,t) ⟨hy r ⟨hr.le,le_rfl⟩,ht⟩) (hs (y 0,t) ⟨hy 0 ⟨le_rfl,hr.le⟩,ht⟩))
  have hfinal := (norm_le_norm_sub_add (r • g 0) (v (y r,t) - v (y 0,t))).trans
    (add_le_add hh hvs)
  rw [norm_smul, Real.norm_eq_abs,abs_of_pos hr] at hfinal
  have he : g 0 = firstEntry M v i (x,t) := by simp [g,h0]
  rw [he] at hfinal
  apply le_of_mul_le_mul_right _ hr
  rw [add_mul,div_mul_cancel₀ _ hr.ne']
  linarith

theorem interpolate_on {Q : Set (X M × ℝ)} {g : Fn M K}
    (ha : 0 ≤ α) (ha1 : α ≤ 1) (hr : r ∈ Ioc 0 1) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hs : ∀ p ∈ Q, ‖g p‖ ≤ B*r + 2*S/r)
    (hd : ∀ p ∈ Q, ∀ q ∈ Q, distance (M := M) p q ≤ 1 →
      ‖g p - g q‖ ≤ B * distance (M := M) p q) :
    BoundOn M Q α (2*B*r^(1-α) + 4*S/r^2) g := by
  have hr0 := hr.1
  have hrα := Real.rpow_pos_of_pos hr0 α
  let C := 2*B*r^(1-α) + 4*S/r^2
  have hc : 0 ≤ C := by unfold C; positivity
  have hfar : 2*(B*r + 2*S/r) ≤ C*r^α := by
    unfold C
    rw [add_mul,mul_assoc (2*B),← Real.rpow_add hr0,sub_add_cancel,Real.rpow_one]
    have he : r ≤ r^α := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr0 hr.2 ha1
    have hl := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*S/r^2)
    rw [show 4*S/r^2*r = 4*S/r by field_simp] at hl
    simp only [div_eq_mul_inv] at hl ⊢
    linarith only [hl]
  refine ⟨hc,?_,?_⟩
  · intro p hp
    have h1 := mul_le_of_le_one_right hc (Real.rpow_le_one hr0.le hr.2 ha)
    linarith [hs p hp,norm_nonneg (g p)]
  intro p hp q hq
  let d := distance (M := M) p q
  have hd0 : 0 ≤ d := distance_nonneg _ _
  change _ ≤ C*d^α
  rcases le_total d r with h | h
  · apply (hd p hp q hq (h.trans hr.2)).trans
    have he : d^(1-α)*d^α = d := by
      rw [← Real.rpow_add_of_nonneg hd0 (sub_nonneg.mpr ha1) ha,sub_add_cancel,Real.rpow_one]
    calc
      B*d = B*d^(1-α)*d^α := by rw [mul_assoc,he]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd0 α)
        apply (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hd0 h (sub_nonneg.mpr ha1)) hB).trans
        exact le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_right (by linarith : B ≤ 2*B) (by positivity)) (by positivity)
  apply (norm_sub_le _ _).trans
  apply (add_le_add (hs p hp) (hs q hq)).trans
  rw [← two_mul]
  exact hfar.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr0.le h ha) hc)

theorem lower_on (hD : IsOpen D) (hc : Convex ℝ D)
    (ha : 0 ≤ α) (ha1 : α ≤ 1) (hr : r ∈ Ioc 0 1) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hab : a < b) (hv : controlled (M := M) D (Icc a b) 2 α B v)
    (hs : ∀ p ∈ D ×ˢ Icc a b, ‖v p‖ ≤ S)
    (hu : ∀ x ∈ U, Metric.closedBall x r ⊆ D) :
    let C := 2*B*r^(1-α) + 4*S/r^2
    BoundOn M (U ×ˢ Icc a b) α C v ∧
    ∀ i, BoundOn M (U ×ˢ Icc a b) α C (firstEntry M v i) := by
  have hr0 := hr.1
  have sub : U ×ˢ Icc a b ⊆ D ×ˢ Icc a b :=
    prod_mono (fun x hx => hu x hx (Metric.mem_closedBall_self hr0.le)) Subset.rfl
  constructor
  · apply interpolate_on ha ha1 hr hB hS
    · intro p hp
      apply (hs p (sub hp)).trans
      apply le_add_of_nonneg_of_le (by positivity)
      exact (le_div_iff₀ hr0).mpr (by nlinarith [hr.2])
    exact fun p hp q hq hd =>
      (lower_increments hD hc hB ha hab hv (sub hp) (sub hq) hd).1
  intro i
  apply interpolate_on ha ha1 hr hB hS
  · exact fun p hp => inner_gradient hD hc hB hr0 hv hs (hu p.1 hp.1) hp.2 i
  exact fun p hp q hq hd =>
    (lower_increments hD hc hB ha hab hv (sub hp) (sub hq) hd).2 i

/-- Uniform polynomial dependence on the inverse interpolation parameter.
Taking ε no larger than the lateral gap suffices. -/
theorem polynomial_lower (ha : 0 < α) (ha1 : α < 1) :
    ∃ n : ℕ, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ {D U : Set (X M)} {a b B S : ℝ} {v : Fn M K},
    IsOpen D → Convex ℝ D → 0 ≤ B → 0 ≤ S → a < b →
    controlled (M := M) D (Icc a b) 2 α B v →
    (∀ p ∈ D ×ˢ Icc a b, ‖v p‖ ≤ S) →
    (∀ x ∈ U, Metric.closedBall x ε ⊆ D) →
    let C := 2*B*ε + 4*S/ε^n
    BoundOn M (U ×ˢ Icc a b) α C v ∧
    ∀ i, BoundOn M (U ×ˢ Icc a b) α C (firstEntry M v i) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(1-α))
  have hpos : 0 < 1-α := by linarith
  have hkm := (div_lt_iff₀ hpos).mp hk
  have hk' : 1 ≤ k := by
    have h : 0 < (k:ℝ) := lt_trans (by positivity) hk
    exact_mod_cast (show 0 < k by exact_mod_cast h)
  refine ⟨k*2,?_⟩
  intro ε he D U a b B S v hD hc hB hS hab hv hs hu
  have hε := he.1
  have hr : ε^k ≤ ε := by
    simpa using pow_le_pow_of_le_one hε.le he.2 hk'
  obtain ⟨h0,h1⟩ := lower_on hD hc ha.le ha1.le
    (show ε^k ∈ Ioc (0:ℝ) 1 from ⟨by positivity,hr.trans he.2⟩)
    hB hS hab hv hs (U := U) (fun x hx => (Metric.closedBall_subset_closedBall hr).trans (hu x hx))
  have hsmall : (ε^k)^(1-α) ≤ ε := by
    rw [← Real.rpow_natCast_mul hε.le]
    simpa using Real.rpow_le_rpow_of_exponent_ge hε he.2 hkm.le
  have hle : 2*B*(ε^k)^(1-α) + 4*S/(ε^k)^2 ≤ 2*B*ε + 4*S/ε^(k*2) := by
    rw [pow_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hsmall (by positivity)) le_rfl
  exact ⟨h0.mono Subset.rfl hle,fun i => (h1 i).mono Subset.rfl hle⟩

end Interior
theorem zero_bound {D : Set (X M)} {I : Set ℝ} {g : Fn M K} (hH : 0 ≤ H)
    (h : localNorm (M := M) D I 0 α g ≤ ENNReal.ofReal H) :
    BoundOn M (D ×ˢ I) α H g := by
  have h0 : supCost (M := M) (D ×ˢ I) g + seminorm (M := M) (D ×ˢ I) α g ≤
      ENNReal.ofReal H := by
    simp [localNorm] at h
    simpa only [supCost,seminorm,mixed,iteratedFDerivWithin_zero_eq_comp,Function.comp_apply,
      ← map_sub,LinearIsometryEquiv.norm_map] using h
  refine ⟨hH,fun p hp => ?_,fun p hp q hq => ?_⟩
  · apply (ENNReal.ofReal_le_ofReal_iff hH).mp
    refine le_trans ?_ (le_self_add.trans h0)
    exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)
  by_cases he : p = q
  · subst q
    rw [sub_self,norm_zero]
    exact mul_nonneg hH (Real.rpow_nonneg (distance_nonneg _ _) _)
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (distance_pos he) α)).mp
  apply (ENNReal.ofReal_le_ofReal_iff hH).mp
  refine le_trans ?_ (le_add_self.trans h0)
  exact le_iSup_of_le p (le_iSup_of_le hp (le_iSup_of_le q
    (le_iSup_of_le hq (le_iSup_of_le he le_rfl))))

theorem absorb_lower {C J : ℝ} (hC : 0 < C) (hJ : 0 ≤ J) (n : ℕ) :
    ∃ ε ∈ Ioc (0:ℝ) 1, ∃ L : ℝ, 0 < L ∧ ∀ B S F Z : ℝ,
      0 ≤ B → 0 ≤ S → 0 ≤ F → 0 ≤ Z →
      B ≤ C*(2*(J*(2*B*ε + 4*S/ε^n) + F) + Z) → B ≤ L*(F+S+Z) := by
  let ε := 1/(8*C*J+1)
  have hp : 0 < 8*C*J+1 := by positivity
  have he : ε ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold ε; positivity, (div_le_iff₀ hp).mpr (by nlinarith [mul_nonneg hC.le hJ])⟩
  have hsmall : 8*C*J*ε ≤ 1 := by
    unfold ε
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hp).mpr
    linarith
  have hε := he.1
  let D := 8*C*J/ε^n
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨ε,he,2*(D+2*C),by positivity,?_⟩
  intro B S F Z hB hS hF hZ h
  have h' : B ≤ B/2 + (D*S+2*C*F+C*Z) := by
    apply h.trans
    unfold D
    simp only [div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_right hsmall hB]
  linarith only [h',mul_nonneg hD hF,mul_nonneg hD hZ,mul_nonneg hC.le hS,mul_nonneg hC.le hZ]

/-- A full a priori estimate with the supremum term for supported systems.
All three coefficient fields are tested only inside the support box. -/
theorem supported_system (M : Manifold) (K : Type) [RCLike K] (m : ℕ) {l L T₀ : ℝ}
    (ha : 0 < α) (ha1 : α < 1) (hl : 0 < l) (hlL : l ≤ L) (ht₀ : 0 < T₀)
    (hH : 0 ≤ H) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ ρ ∈ Ioc 0 δ, ∀ T ∈ Ioc 0 T₀, T ≤ ρ^2 →
    ∀ (A : Coeff M K m) (x : X M),
    bounds (Metric.closedBall x ρ) (Icc 0 T) 0 α l L H A →
    ∀ v f : Unknown M K m, solves (M := M) univ (Icc 0 T) A v f →
    (∀ u, Regular (M := M) univ (Icc 0 T) 2 (v u)) →
    (∀ u, cost M T 2 α (v u) < ⊤) →
    (∀ u, ∀ t ∈ Icc 0 T, tsupport (fun y => v u (y,t)) ⊆ Metric.closedBall x ρ) →
    ∀ F S Z : ℝ, 0 ≤ F → 0 ≤ S → 0 ≤ Z →
    (∀ u, cost M T 0 α (f u) ≤ ENNReal.ofReal F) →
    (∀ u, supCost (M := M) (slab M T) (v u) ≤ ENNReal.ofReal S) →
    (∀ u, cost M T 2 α (trace M (v u)) ≤ ENNReal.ofReal Z) →
    ∀ u, controlled (M := M) univ (Icc 0 T) 2 α (C*(F+S+Z)) (v u) := by
  obtain ⟨C,δ,hC,hδ,h⟩ := system_box_estimate M K ha ha1 hl hlL ht₀ hH
  obtain ⟨n,hn⟩ := polynomial_lower (M := M) (K := K) ha ha1
  let J := ((M.dim:ℝ)+1)*m*(2*H)
  obtain ⟨ε,he,D,hD,hd⟩ := absorb_lower hC (show 0 ≤ J by unfold J; positivity) n
  refine ⟨D,δ,hD,hδ,?_⟩
  intro ρ hr T ht htρ A x hA v f heq hv hcost hs F S Z hF hS hZ hf hsup hz u
  let N (i : Fin m) := (cost M T 2 α (v i)).toReal
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image Finset.univ N ⟨u,Finset.mem_univ u⟩
  have hN : 0 ≤ N w := ENNReal.toReal_nonneg
  have hcn (i) : controlled (M := M) univ (Icc 0 T) 2 α (N w) (v i) := by
    refine ⟨hv i,?_⟩
    exact (ENNReal.le_ofReal_iff_toReal_le (hcost i).ne hN).mpr (hw i (Finset.mem_univ _))
  have hvs (i) (p) (hp : p ∈ slab M T) : ‖v i p‖ ≤ S := by
    apply (ENNReal.ofReal_le_ofReal_iff hS).mp
    refine le_trans ?_ (hsup i)
    exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)
  have hlo (i) := hn ε he (U := univ) isOpen_univ (convex_univ) hN hS ht.1
    (hcn i) (hvs i) (fun _ _ => subset_univ _)
  have hε := he.1
  have hest := h ρ hr T ht htρ m A x
    (hA.1 (x,T) ⟨Metric.mem_closedBall_self hr.1.le,ht.1.le,le_rfl⟩)
    (fun i j => (zero_bound hH (hA.2.1 i j).2).diff)
    (fun i j k => zero_bound hH (hA.2.2.1 i j k).2)
    (fun j k => zero_bound hH (hA.2.2.2 j k).2)
    v f heq hv hcost (fun i => (hz i).trans_lt ENNReal.ofReal_lt_top) hs
    (2*N w*ε+4*S/ε^n) F (by positivity) (fun i => (hlo i).1.toFlat)
    (fun i j => ((hlo j).2 i).toFlat) (fun i => (zero_bound hF (hf i)).toFlat) w
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hz w)
  rw [ENNReal.toReal_ofReal hZ] at htr
  have hfinal := hd (N w) S F Z hN hS hF hZ
  refine ⟨hv u,(hcn u).2.trans (ENNReal.ofReal_le_ofReal (hfinal ?_))⟩
  apply hest.trans
  unfold J
  rw [mul_assoc (((M.dim:ℝ)+1)*m) (2*H)]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl htr) hC.le

section Restriction
variable {D U : Set (X M)} {I J : Set ℝ} {v w : Fn M K} {k : ℕ}

/-- Equality on the smaller cylinder suffices. In particular this applies
when one of the functions is a cutoff extension. -/
theorem restrict_jets (hD : UniqueDiffOn ℝ D) (hU : UniqueDiffOn ℝ U)
    (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J)
    (hs : U ⊆ D) (ht : J ⊆ I) (hv : Regular (M := M) D I k v)
    (he : EqOn w v (U ×ˢ J)) :
    Regular (M := M) U J k w ∧
    ∀ r s : ℕ, r + 2*s ≤ k →
      EqOn (mixed (M := M) U J r s w) (mixed (M := M) D I r s v) (U ×ˢ J) := by
  have et (x) (hx : x ∈ U) : EqOn (fun t => w (x,t)) (fun t => v (x,t)) J :=
    fun t hy => he (show (x,t) ∈ U ×ˢ J from ⟨hx,hy⟩)
  have es (s) (h : 2*s ≤ k) (t) (hy : t ∈ J) :
      EqOn (fun x => iteratedFDerivWithin ℝ s (fun u => w (x,u)) J t)
        (fun x => iteratedFDerivWithin ℝ s (fun u => v (x,u)) I t) U := by
    intro x hx
    exact (iteratedFDerivWithin_congr (et x hx) hy s).trans
      (iteratedFDerivWithin_subset ht hJ hI ((hv s h).1 x (hs hx)) hy)
  have ej (r s : ℕ) (h : r+2*s ≤ k) :
      EqOn (mixed (M := M) U J r s w) (mixed (M := M) D I r s v) (U ×ˢ J) := by
    intro p hp
    have hs' : 2*s ≤ k := by omega
    have hr : r ≤ k - 2*s := by omega
    exact (iteratedFDerivWithin_congr (es s hs' p.2 hp.2) hp.1 r).trans
      (iteratedFDerivWithin_subset hs hU hD
        (((hv s hs').2.1 p.2 (ht hp.2)).of_le (by exact_mod_cast hr)) hp.1)
  refine ⟨?_,ej⟩
  intro s h
  obtain ⟨hf,hg,hh⟩ := hv s h
  exact ⟨fun x hx => ((hf x (hs hx)).mono ht).congr (et x hx),
    fun t hy => ((hg t (ht hy)).mono hs).congr (es s h t hy),
    fun r hr => ((hh r hr).mono (prod_mono hs ht)).congr (ej r s hr)⟩

theorem restrict_norm (hs : U ⊆ D) (ht : J ⊆ I)
    (ej : ∀ r s : ℕ, r + 2*s ≤ k →
      EqOn (mixed (M := M) U J r s w) (mixed (M := M) D I r s v) (U ×ˢ J)) :
    localNorm (M := M) U J k α w ≤ localNorm (M := M) D I k α v := by
  unfold localNorm
  apply Finset.sum_le_sum
  intro s hss
  apply Finset.sum_le_sum
  intro r hrr
  rw [Finset.mem_range] at hss hrr
  have h := ej r s (by omega)
  have sub := prod_mono hs ht
  apply add_le_add
  · apply add_le_add
    · refine iSup_le fun p => iSup_le fun hp => ?_
      rw [h hp]
      exact le_iSup_of_le p (le_iSup_of_le (sub hp) le_rfl)
    · split
      · refine iSup_le fun p => iSup_le fun hp => iSup_le fun q => iSup_le fun hq =>
          iSup_le fun hn => ?_
        rw [h hp,h hq]
        exact le_iSup_of_le p (le_iSup_of_le (sub hp) (le_iSup_of_le q
          (le_iSup_of_le (sub hq) (le_iSup_of_le hn le_rfl))))
      exact le_rfl
  split
  · refine iSup_le fun x => iSup_le fun hx => iSup_le fun t => iSup_le fun hy =>
      iSup_le fun u => iSup_le fun hu => iSup_le fun hn => ?_
    rw [h (show (x,t) ∈ U ×ˢ J from ⟨hx,hy⟩),h (show (x,u) ∈ U ×ˢ J from ⟨hx,hu⟩)]
    exact le_iSup_of_le x (le_iSup_of_le (hs hx) (le_iSup_of_le t (le_iSup_of_le (ht hy)
      (le_iSup_of_le u (le_iSup_of_le (ht hu) (le_iSup_of_le hn le_rfl))))))
  exact le_rfl

theorem controlled_restrict (hD : UniqueDiffOn ℝ D) (hU : UniqueDiffOn ℝ U)
    (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J)
    (hs : U ⊆ D) (ht : J ⊆ I) (hv : controlled (M := M) D I k α B v)
    (he : EqOn w v (U ×ˢ J)) :
    controlled (M := M) U J k α B w := by
  obtain ⟨hw,ej⟩ := restrict_jets hD hU hI hJ hs ht hv.1 he
  exact ⟨hw,(restrict_norm hs ht ej).trans hv.2⟩

theorem bounds_restrict {A : Coeff M K m} {l L : ℝ}
    (hD : UniqueDiffOn ℝ D) (hU : UniqueDiffOn ℝ U)
    (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J)
    (hs : U ⊆ D) (ht : J ⊆ I) (hA : bounds D I k α l L H A) :
    bounds U J k α l L H A :=
  ⟨fun p hp => hA.1 p (prod_mono hs ht hp),
   fun i j => controlled_restrict hD hU hI hJ hs ht (hA.2.1 i j) (fun _ _ => rfl),
   fun i j u => controlled_restrict hD hU hI hJ hs ht (hA.2.2.1 i j u) (fun _ _ => rfl),
   fun i j => controlled_restrict hD hU hI hJ hs ht (hA.2.2.2 i j) (fun _ _ => rfl)⟩

theorem solves_restrict {A : Coeff M K m} {v f : Unknown M K m}
    (hJ : UniqueDiffOn ℝ J) (hs : U ⊆ D) (ht : J ⊆ I)
    (hv : ∀ i, Regular (M := M) D I 2 (v i)) (he : solves (M := M) D I A v f) :
    solves (M := M) U J A v f := by
  intro x hx t hy i
  have hd := ((hv i 1 (by decide)).1 x (hs hx)).differentiableOn (by simp) t (ht hy)
  rw [(hd.hasDerivWithinAt.mono ht).derivWithin (hJ t hy)]
  exact he x (hs hx) t (ht hy) i

end Restriction
section Cutoff
variable {χ v f : Fn M K} {A : Fn M (Mat M)} {D : Set (X M)}

def crossTerm (M : Manifold) (χ v : Fn M K) (i j : Ix M) (p : X M × ℝ) :=
  secondEntry (M := M) χ i j p * v p +
    firstEntry M χ i p * firstEntry M v j p +
    firstEntry M χ j p * firstEntry M v i p

theorem second_product {p : X M × ℝ}
    (hχ : ContDiffAt ℝ 2 (fun z => χ (z,p.2)) p.1)
    (hv : ContDiffAt ℝ 2 (fun z => v (z,p.2)) p.1) (i j : Ix M) :
    secondEntry (M := M) (χ*v) i j p =
      χ p * secondEntry (M := M) v i j p + crossTerm M χ v i j p := by
  let c := fun z => χ (z,p.2)
  let u := fun z => v (z,p.2)
  let e : X M := Pi.single j 1
  let d (g : X M → K) := fun y => fderiv ℝ g y e
  have h : d (c*u) =ᶠ[𝓝 p.1] (c*d u + u*d c) := by
    filter_upwards [hχ.eventually (by simp), hv.eventually (by simp)] with y hc hu
    have hc' : DifferentiableAt ℝ c y := hc.differentiableAt (by simp)
    have hu' : DifferentiableAt ℝ u y := hu.differentiableAt (by simp)
    unfold d
    rw [fderiv_mul hc' hu']
    simp
  have hd {g : X M → K} (hg : ContDiffAt ℝ 2 g p.1) : DifferentiableAt ℝ (d g) p.1 :=
    ((hg.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).clm_apply
      (contDiffAt_const (c := e))).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ c p.1 := hχ.differentiableAt (by simp)
  have hu : DifferentiableAt ℝ u p.1 := hv.differentiableAt (by simp)
  change fderiv ℝ (d (c*u)) p.1 (Pi.single i 1) = _
  rw [h.fderiv_eq,((hc.hasFDerivAt.mul (hd hv).hasFDerivAt).add
      (hu.hasFDerivAt.mul (hd hχ).hasFDerivAt)).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    crossTerm,secondEntry,firstEntry,d2,d,c,u,e,Prod.mk.eta]
  ring

def localizedSource (M : Manifold) (T : ℝ) (A : Fn M (Mat M)) (χ v f : Fn M K) : Fn M K :=
  fun p => velocity (M := M) χ T p * v p + χ p * f p -
    ∑ i, ∑ j, A p i j • crossTerm M χ v i j p

theorem localized_inside (ht : 0 < T) (hD : IsOpen D)
    (hχ : Regular (M := M) univ (Icc 0 T) 2 χ)
    (hv : Regular (M := M) D (Icc 0 T) 2 v)
    {p : X M × ℝ} (hp : p ∈ D ×ˢ Icc 0 T)
    (he : velocity (M := M) v T p =
      (∑ i, ∑ j, A p i j • secondEntry (M := M) v i j p) + f p) :
    velocity (M := M) (χ*v) T p =
      (∑ i, ∑ j, A p i j • secondEntry (M := M) (χ*v) i j p) +
        localizedSource M T A χ v f p := by
  have hc := time_has_deriv hχ p.1 p.2 hp.2
  have hu := (((hv 1 (by decide)).1 p.1 hp.1).differentiableOn (by simp) p.2 hp.2).hasDerivWithinAt
  have hv' : velocity (M := M) (χ*v) T p =
      velocity (M := M) χ T p * v p + χ p * velocity (M := M) v T p :=
    (hc.mul hu).derivWithin (uniqueDiffOn_Icc ht _ hp.2)
  have h := second_product (M := M) (χ := χ) (v := v) (p := p)
    (regular_space hχ hp.2).contDiffAt ((spatial_regular hv hp.2).contDiffAt (hD.mem_nhds hp.1))
  rw [hv',he]
  simp only [h,localizedSource,smul_add,Finset.sum_add_distrib,mul_add,Finset.mul_sum,
    mul_smul_comm]
  abel

/-- Spatial support in a fixed set for the whole time interval also
forces the one-sided time derivative to vanish off the set. -/
theorem jets_outside (hs : ∀ t ∈ Icc 0 T, tsupport (fun x => χ (x,t)) ⊆ D)
    {p : X M × ℝ} (hp : p ∈ slab M T) (ho : p.1 ∉ D) :
    χ p = 0 ∧ velocity (M := M) χ T p = 0 ∧
    (∀ i, firstEntry M χ i p = 0) ∧ ∀ i j, secondEntry (M := M) χ i j p = 0 := by
  have hz (t) (ht : t ∈ Icc 0 T) : χ (p.1,t) = 0 := by
    by_contra hn
    exact ho (hs t ht (subset_closure hn))
  have h : p.1 ∉ tsupport (fun x => χ (x,p.2)) := fun hm => ho (hs p.2 hp.2 hm)
  refine ⟨hz _ hp.2,?_,?_,?_⟩
  · have he : (fun t => χ (p.1,t)) =ᶠ[𝓝[Icc 0 T] p.2] fun _ => 0 :=
      eventually_mem_nhdsWithin.mono hz
    unfold velocity
    rw [he.derivWithin_eq (hz _ hp.2)]
    simp
  · intro i
    unfold firstEntry
    rw [fderiv_of_notMem_tsupport ℝ h]
    rfl
  · intro i j
    have hj : p.1 ∉ tsupport (fun y => fderiv ℝ (fun x => χ (x,p.2)) y (Pi.single j 1)) :=
      fun hm => h (tsupport_fderiv_apply_subset ℝ _ hm)
    unfold secondEntry d2
    rw [fderiv_of_notMem_tsupport ℝ hj]
    rfl

theorem localized_equation (ht : 0 < T) (hD : IsOpen D)
    (hχ : Regular (M := M) univ (Icc 0 T) 2 χ)
    (hs : ∀ t ∈ Icc 0 T, tsupport (fun x => χ (x,t)) ⊆ D)
    (hv : Regular (M := M) D (Icc 0 T) 2 v)
    (he : ∀ p ∈ D ×ˢ Icc 0 T, velocity (M := M) v T p =
      (∑ i, ∑ j, A p i j • secondEntry (M := M) v i j p) + f p) :
    ∀ p ∈ slab M T, velocity (M := M) (χ*v) T p =
      (∑ i, ∑ j, A p i j • secondEntry (M := M) (χ*v) i j p) +
        localizedSource M T A χ v f p := by
  intro p hp
  by_cases hx : p.1 ∈ D
  · exact localized_inside ht hD hχ hv ⟨hx,hp.2⟩ (he p ⟨hx,hp.2⟩)
  obtain ⟨h0,h1,h2,h3⟩ := jets_outside hs hp hx
  have hprod (t) (ht' : t ∈ Icc 0 T) : tsupport (fun y => (χ*v) (y,t)) ⊆ D :=
    (tsupport_mul_subset_left (f := fun y => χ (y,t)) (g := fun y => v (y,t))).trans (hs t ht')
  obtain ⟨_,hd,_,hh⟩ := jets_outside (χ := χ*v) hprod hp hx
  simp [localizedSource,crossTerm,h0,h1,h2,h3,hd,hh]

theorem cutoff_system_equation {L : Coeff M K m} {u g : Unknown M K m}
    (ht : 0 < T) (hD : IsOpen D)
    (hχ : Regular (M := M) univ (Icc 0 T) 2 χ)
    (hs : ∀ t ∈ Icc 0 T, tsupport (fun x => χ (x,t)) ⊆ D)
    (hv : ∀ i, Regular (M := M) D (Icc 0 T) 2 (u i))
    (he : solves (M := M) D (Icc 0 T) L u g) (i : Fin m) :
    ∀ p ∈ slab M T, velocity (M := M) (χ*u i) T p =
      (∑ j, ∑ k, L.A p j k • secondEntry (M := M) (χ*u i) j k p) +
        localizedSource M T L.A χ (u i) (rhs L u g i) p := by
  apply localized_equation ht hD hχ hs (hv i)
  rintro ⟨y,t⟩ hp
  simpa only [velocity,secondEntry,rhs,firstEntry,add_assoc] using he y hp.1 t hp.2 i

variable {Q : Set (X M × ℝ)} {F P : ℝ}

theorem BoundOn.ofReal (K : Type) [RCLike K] {g : Fn M ℝ} (hg : BoundOn M Q α B g) :
    BoundOn M Q α B (fun p => (g p : K)) := by
  refine ⟨hg.pos,fun p hp => ?_,fun p hp q hq => ?_⟩
  · simpa using hg.norm p hp
  rw [← RCLike.ofReal_sub]
  rw [RCLike.norm_ofReal,← Real.norm_eq_abs]
  exact hg.diff p hp q hq

theorem sum_on {ι : Type} [Fintype ι] (g : ι → Fn M K) (hB : 0 ≤ B)
    (h : ∀ i, BoundOn M Q α B (g i)) :
    BoundOn M Q α (Fintype.card ι * B) (fun p => ∑ i, g i p) := by
  refine ⟨by positivity,fun p hp => ?_,fun p hp q hq => ?_⟩
  · apply (norm_sum_le _ _).trans
    exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).norm p hp).trans_eq (by simp)
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (h i).diff p hp q hq).trans_eq (by simp [mul_assoc])

theorem local_rhs {L : Coeff M K m} {u g : Unknown M K m}
    (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hb : ∀ i j k, BoundOn M Q α H (fun p => L.B p i j k))
    (hc : ∀ j k, BoundOn M Q α H (fun p => L.C p j k))
    (hv : ∀ w, BoundOn M Q α B (u w))
    (hg : ∀ i w, BoundOn M Q α B (firstEntry M (u w) i))
    (hf : ∀ w, BoundOn M Q α F (g w)) (i : Fin m) :
    BoundOn M Q α (((M.dim:ℝ)+1)*m*(2*H*B)+F) (rhs L u g i) := by
  have hp : 0 ≤ 2*H*B := by positivity
  have h1 (j : Ix M) := sum_on (fun w p => L.B p j i w * firstEntry M (u w) j p) hp
    (fun w => (hb j i w).mul (hg j w))
  have h2 := sum_on (fun j p => ∑ w, L.B p j i w * firstEntry M (u w) j p)
    (mul_nonneg (Nat.cast_nonneg _) hp) h1
  have h3 := sum_on (fun w p => L.C p i w * u w p) hp (fun w => (hc i w).mul (hv w))
  apply ((h2.add h3).add (hf i)).mono Subset.rfl
  simp only [Ix,Fintype.card_fin]
  exact le_of_eq (by ring)

structure CutoffBounds (M : Manifold) (D : Set (X M)) (T α P : ℝ) (χ : Fn M K) : Prop where
  regular : Regular (M := M) univ (Icc 0 T) 2 χ
  support : ∀ t ∈ Icc 0 T, tsupport (fun x => χ (x,t)) ⊆ D
  val : Bound M T α P χ
  time : Bound M T α P (velocity (M := M) χ T)
  grad : ∀ i, Bound M T α P (firstEntry M χ i)
  hess : ∀ i j, Bound M T α P (secondEntry (M := M) χ i j)

theorem cutoff_mul {c : Fn M K} (hc : Bound M T α P c)
    (hz : ∀ p ∈ slab M T, p.1 ∉ D → c p = 0)
    (hv : BoundOn M (D ×ˢ Icc 0 T) α B v) :
    Bound M T α (2*B*P) (fun p => c p * v p) := by
  have hh := product_supported hv hc (fun p hp hn => hz p hp (fun h => hn ⟨h,hp.2⟩))
  simpa only [mul_comm] using hh

theorem localized_bound (hχ : CutoffBounds M D T α P χ) (hH : 0 ≤ H)
    (hA : ∀ i j, BoundOn M (D ×ˢ Icc 0 T) α H (fun p => A p i j))
    (hv : BoundOn M (D ×ˢ Icc 0 T) α B v)
    (hg : ∀ i, BoundOn M (D ×ˢ Icc 0 T) α B (firstEntry M v i))
    (hf : BoundOn M (D ×ˢ Icc 0 T) α F f) :
    Bound M T α (2*B*P + 2*F*P + (M.dim:ℝ)^2 * (2*H*(6*B*P)))
      (localizedSource M T A χ v f) := by
  have hB := hv.pos
  have hP := hχ.val.pos
  have ho := @jets_outside M K _ T χ D hχ.support
  have h0 := cutoff_mul hχ.time (fun p hp he => (ho hp he).2.1) hv
  have h1 := cutoff_mul hχ.val (fun p hp he => (ho hp he).1) hf
  have h2 (i j) : Bound M T α (6*B*P) (crossTerm M χ v i j) := by
    have a := cutoff_mul (hχ.hess i j) (fun p hp he => (ho hp he).2.2.2 i j) hv
    have b := cutoff_mul (hχ.grad i) (fun p hp he => (ho hp he).2.2.1 i) (hg j)
    have c := cutoff_mul (hχ.grad j) (fun p hp he => (ho hp he).2.2.1 j) (hg i)
    apply ((a.add b).add c).mono
    exact le_of_eq (by ring)
  let G (i j : Ix M) (p : X M × ℝ) := A p i j • crossTerm M χ v i j p
  have h3 (i j) : Bound M T α (2*H*(6*B*P)) (G i j) := by
    simp only [G,RCLike.real_smul_eq_coe_mul]
    apply product_supported ((hA i j).ofReal K) (h2 i j)
    intro p hp hn
    obtain ⟨_,_,hd,he⟩ := ho hp (fun h => hn ⟨h,hp.2⟩)
    simp [crossTerm,hd,he]
  have h4 := bound_sum (T := T) (α := α) (F := fun i p => ∑ j, G i j p)
    (mul_nonneg (Nat.cast_nonneg (Fintype.card (Ix M))) (by positivity : 0 ≤ 2*H*(6*B*P)))
    (fun i => bound_sum (F := G i) (by positivity) (h3 i))
  have h5 := h4.smul (a := -1) (L := 1) (by simp)
  have h6 := (h0.add h1).add h5
  simp only [neg_smul,one_smul,one_mul,← sub_eq_add_neg,Ix,Fintype.card_fin] at h6
  apply h6.mono
  exact le_of_eq (by ring)

def sourceCost (M : Manifold) (m : ℕ) (H P B F : ℝ) :=
  2*B*P + 2*(((M.dim:ℝ)+1)*m*(2*H*B)+F)*P + (M.dim:ℝ)^2 * (2*H*(6*B*P))

theorem cutoff_estimate (M : Manifold) (K : Type) [RCLike K] {l L T₀ : ℝ}
    (ha : 0 < α) (ha1 : α < 1) (hl : 0 < l) (hlL : l ≤ L) (ht₀ : 0 < T₀)
    (hH : 0 ≤ H) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ ρ ∈ Ioc 0 δ, ∀ T ∈ Ioc 0 T₀, T ≤ ρ^2 →
    ∀ (m : ℕ) (A : Coeff M K m) (x : X M) (D : Set (X M)),
    IsOpen D → Metric.closedBall x ρ ⊆ D →
    bounds D (Icc 0 T) 0 α l L H A →
    ∀ v f : Unknown M K m, solves (M := M) D (Icc 0 T) A v f →
    (∀ i, Regular (M := M) D (Icc 0 T) 2 (v i)) →
    ∀ B F P Z : ℝ, 0 ≤ B → 0 ≤ F → 0 ≤ Z →
    (∀ i, BoundOn M (D ×ˢ Icc 0 T) α B (v i)) →
    (∀ i j, BoundOn M (D ×ˢ Icc 0 T) α B (firstEntry M (v i) j)) →
    (∀ i, controlled (M := M) D (Icc 0 T) 0 α F (f i)) →
    ∀ χ : Fn M K, CutoffBounds M (Metric.closedBall x ρ) T α P χ →
    ∀ i, Regular (M := M) univ (Icc 0 T) 2 (χ*v i) →
    cost M T 2 α (χ*v i) < ⊤ →
    cost M T 2 α (trace M (χ*v i)) ≤ ENNReal.ofReal Z →
    ∀ U : Set (X M), IsOpen U → ∀ c ∈ Ico 0 T, (∀ p ∈ U ×ˢ Icc c T, χ p = 1) →
    controlled (M := M) U (Icc c T) 2 α (C*(2*sourceCost M m H P B F + Z)) (v i) := by
  obtain ⟨C,δ,hC,hδ,h⟩ := box_estimate M K ha ha1 hl hlL ht₀ hH
  refine ⟨C,δ,hC,hδ,?_⟩
  intro ρ hr T ht htρ m A x D hD hsub hA v f eq hv B F P Z hB hF hZ hV hG hf χ hχ
    i hv' hfin hz U hU c hc hplateau
  have hbox : box M x ρ T ⊆ D ×ˢ Icc 0 T := prod_mono hsub Subset.rfl
  have hp : (x,T) ∈ box M x ρ T :=
    ⟨Metric.mem_closedBall_self hr.1.le,ht.1.le,le_rfl⟩
  have hχ' : CutoffBounds M D T α P χ :=
    {hχ with support := fun t ht' => (hχ.support t ht').trans hsub}
  have hcoef (j k) := zero_bound hH (hA.2.1 j k).2
  have hR := local_rhs hH hB (fun j k w => zero_bound hH (hA.2.2.1 j k w).2)
    (fun j k => zero_bound hH (hA.2.2.2 j k).2)
    hV (fun j k => hG k j) (fun j => zero_bound hF (hf j).2) i
    (L := A) (g := f)
  let G := localizedSource M T A.A χ (v i) (rhs A v f i)
  have hsrc : Bound M T α (sourceCost M m H P B F) G :=
    localized_bound hχ' hH hcoef (hV i) (hG i) hR
  have heq := cutoff_system_equation ht.1 hD hχ.regular hχ'.support hv eq i
  have hest := h ρ hr T ht htρ A.A x (hA.1 _ (hbox hp))
    (fun j k p hp' q hq => (hcoef j k).diff p (hbox hp') q (hbox hq))
    (χ*v i) G hv' hfin (hsrc.cost_le.trans_lt ENNReal.ofReal_lt_top)
    (hz.trans_lt ENNReal.ofReal_lt_top)
    (fun t ht' => (tsupport_mul_subset_left (f := fun y => χ (y,t))
      (g := fun y => v i (y,t))).trans (hχ.support t ht')) heq
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsrc.cost_le
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
  rw [ENNReal.toReal_ofReal (mul_nonneg zero_le_two hsrc.pos)] at h1
  rw [ENNReal.toReal_ofReal hZ] at h2
  have h3 := hest.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC.le)
  have h4 : controlled (M := M) univ (Icc 0 T) 2 α
      (C*(2*sourceCost M m H P B F + Z)) (χ*v i) :=
    ⟨hv', (ENNReal.le_ofReal_iff_toReal_le hfin.ne (ENNReal.toReal_nonneg.trans h3)).mpr h3⟩
  apply controlled_restrict uniqueDiffOn_univ hU.uniqueDiffOn (uniqueDiffOn_Icc ht.1)
    (uniqueDiffOn_Icc hc.2) (subset_univ _) (Icc_subset_Icc_left hc.1) h4
  intro p hmem
  simp [hplateau p hmem]

end Cutoff
section Classical
variable {D : Set (X M)} {v : Fn M K}

theorem spatial_eval {p : X M × ℝ} {I : Set ℝ} (hD : IsOpen D) (hp : p.1 ∈ D)
    {r : ℕ} (m : Fin r → X M) :
    mixed (M := M) D I r 0 v p m 0 = iteratedFDeriv ℝ r (fun x => v (x,p.2)) p.1 m := by
  unfold mixed
  rw [iteratedFDerivWithin_of_isOpen _ hD hp]
  simp only [iteratedFDerivWithin_zero_eq_comp,Function.comp_apply]
  let e := (continuousMultilinearCurryFin0 ℝ ℝ K).symm.toContinuousLinearEquiv
  change iteratedFDeriv ℝ r (e ∘ fun x => v (x,p.2)) p.1 m 0 = _
  rw [e.iteratedFDeriv_comp_left]
  rfl

theorem spatial_eval_two {p : X M × ℝ} {I : Set ℝ} (hD : IsOpen D) (hp : p.1 ∈ D)
    (hv : ContDiffAt ℝ 2 (fun x => v (x,p.2)) p.1) (i j : Ix M) :
    mixed (M := M) D I 2 0 v p ![Pi.single i 1,Pi.single j 1] 0 =
      secondEntry (M := M) v i j p := by
  rw [spatial_eval hD hp,iteratedFDeriv_two_apply]
  have h := (hv.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt (by simp)
  unfold secondEntry d2
  rw [fderiv_clm_apply h (differentiableAt_const (Pi.single j 1))]
  simp

theorem jet_continuous {V : Type} [NormedAddCommGroup V] {g : Fn M V}
    (ha : 0 < α) (hg : Bound M T α B g) : ContinuousOn g (slab M T) := by
  intro p hp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Continuous (fun q => B * distance (M := M) q p ^ α) :=
    continuous_const.mul ((Real.continuous_rpow_const ha.le).comp (by unfold distance; fun_prop))
  have hl := (h.tendsto p).mono_left (nhdsWithin_le_nhds (s := slab M T))
  simp only [distance,dist_self,sub_self,abs_zero,Real.sqrt_zero,add_zero,
    Real.zero_rpow ha.ne',mul_zero] at hl
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_mem_nhdsWithin.mono fun q hq => hg.diff q hq p hp) hl

structure ClassicalData (M : Manifold) (T α B : ℝ) (v : Fn M K) : Prop where
  space : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun x => v (x,t))
  time : ∀ x, ContDiffOn ℝ 1 (fun t => v (x,t)) (Icc 0 T)
  val : Bound M T α B v
  grad : ∀ i, Bound M T α B (firstEntry M v i)
  hess : ∀ i j, Bound M T α B (secondEntry (M := M) v i j)
  vel : Bound M T α B (velocity (M := M) v T)

theorem ClassicalData.spatial (h : ClassicalData M T α B v) (r : ℕ) (hr : r ≤ 2) :
    Bound M T α ((M.dim:ℝ)^r * B) (jetAt M T r 0 v) := by
  let G (i : Fin r → Ix M) (p : X M × ℝ) :=
    jetAt M T r 0 v p (fun k => Pi.single (i k) 1) 0
  have hg (i : Fin r → Ix M) : Bound M T α B (G i) := by
    suffices ∃ f : Fn M K, Bound M T α B f ∧ EqOn (G i) f (slab M T) by
      obtain ⟨f,hf,he⟩ := this
      exact ⟨hf.pos,fun p hp => (congrArg norm (he hp)).le.trans (hf.norm p hp),
        fun p hp q hq => by rw [he hp,he hq]; exact hf.diff p hp q hq⟩
    interval_cases r
    · refine ⟨v,h.val,fun p hp => ?_⟩
      unfold G; rw [jetAt,spatial_eval isOpen_univ hp.1,iteratedFDeriv_zero_apply]
    · refine ⟨_,h.grad (i 0),fun p hp => ?_⟩
      unfold G; rw [jetAt,spatial_eval isOpen_univ hp.1,iteratedFDeriv_one_apply]
      rfl
    · refine ⟨_,h.hess (i 0) (i 1),fun p hp => ?_⟩
      have e : (fun k => (Pi.single (i k) 1 : X M)) =
          ![Pi.single (i 0) 1,Pi.single (i 1) 1] := by funext k; fin_cases k <;> rfl
      unfold G; rw [e]
      exact spatial_eval_two isOpen_univ hp.1 (h.space _ hp.2).contDiffAt _ _
  have hB := h.val.pos
  refine ⟨by positivity,fun p hp => components_norm (M := M) _ hB
    (fun i => (hg i).norm p hp),?_⟩
  intro p hp q hq
  rw [mul_assoc]
  exact components_norm (M := M) _
    (mul_nonneg hB (Real.rpow_nonneg (distance_nonneg _ _) _)) (fun i => (hg i).diff p hp q hq)

theorem ClassicalData.regular (h : ClassicalData M T α B v) (ht : 0 < T) (ha : 0 < α) :
    Regular (M := M) univ (Icc 0 T) 2 v := by
  have hc := jet_continuous ha (velocity_jet_bound ht h.vel)
  intro s hs
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · refine ⟨fun x _ => (h.time x).of_le (by simp),fun t ht' => ?_,
      fun r hr => jet_continuous ha (h.spatial r hr)⟩
    let e := (continuousMultilinearCurryFin0 ℝ ℝ K).symm
    simpa [iteratedFDerivWithin_zero_eq_comp,e,Function.comp_def] using
      (e.contDiff.comp (h.space t ht')).contDiffOn (s := univ)
  refine ⟨fun x _ => h.time x,fun t ht' => ?_,fun r hr => ?_⟩
  · have he := hc.comp (f := fun x : X M => (x,t)) (s := univ)
      (by fun_prop) (fun _ _ => ⟨mem_univ _,ht'⟩)
    have he' := (continuousMultilinearCurryFin0 ℝ (X M) (ℝ [×1]→L[ℝ] K)).continuous.comp_continuousOn he
    simpa [jetAt,mixed,iteratedFDerivWithin_zero_eq_comp,Function.comp_def] using he'
  obtain rfl : r = 0 := by omega
  exact hc

def classicalCost (M : Manifold) : ℝ :=
  3 + 3*M.dim + 2*(M.dim:ℝ)^2

theorem ClassicalData.control (h : ClassicalData M T α B v) (ht : 0 < T) (ha : 0 < α) :
    controlled (M := M) univ (Icc 0 T) 2 α (classicalCost M * B) v := by
  have hv := h.regular ht ha
  have h0 := h.spatial 0 (by decide)
  have h1 := h.spatial 1 (by decide)
  have h2 := h.spatial 2 le_rfl
  have htime := first_cost hv h.hess h.vel
  have hvel := velocity_jet_bound ht h.vel
  have hB := h.val.pos
  refine ⟨hv,?_⟩
  rw [show localNorm (M := M) univ (Icc 0 T) 2 α v = _ from cost_two v T α]
  refine (add_le_add (add_le_add (add_le_add (sup_le h0.norm)
    (add_le_add (sup_le h1.norm) htime)) (add_le_add (sup_le h2.norm) h2.semi))
    (add_le_add (sup_le hvel.norm) hvel.semi)).trans_eq ?_
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold classicalCost
  ring

theorem top_on {V : Type} [NormedAddCommGroup V] {g : Fn M V} {Q : Set (X M × ℝ)}
    (hB : 0 ≤ B) (hs : supCost (M := M) Q g + seminorm (M := M) Q α g ≤ ENNReal.ofReal B) :
    BoundOn M Q α B g := by
  refine ⟨hB,fun p hp => ?_,fun p hp q hq => ?_⟩
  · apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    refine le_trans ?_ (le_self_add.trans hs)
    exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)
  by_cases he : p = q
  · subst q
    rw [sub_self,norm_zero]
    exact mul_nonneg hB (Real.rpow_nonneg (distance_nonneg _ _) _)
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (distance_pos he) α)).mp
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  refine le_trans ?_ (le_add_self.trans hs)
  exact le_iSup_of_le p (le_iSup_of_le hp (le_iSup_of_le q
    (le_iSup_of_le hq (le_iSup_of_le he le_rfl))))

theorem local_top (ht : 0 < T) (hD : IsOpen D) (hB : 0 ≤ B)
    (hv : controlled (M := M) D (Icc 0 T) 2 α B v) :
    (∀ i j, BoundOn M (D ×ˢ Icc 0 T) α B (secondEntry (M := M) v i j)) ∧
    BoundOn M (D ×ˢ Icc 0 T) α B (velocity (M := M) v T) := by
  let Q := D ×ˢ Icc 0 T
  have h2 : BoundOn M Q α B (mixed (M := M) D (Icc 0 T) 2 0 v) :=
    top_on hB (le_self_add.trans ((jet_summand (i := 2) (j := 0) le_rfl).trans hv.2))
  have h1 : BoundOn M Q α B (mixed (M := M) D (Icc 0 T) 0 1 v) :=
    top_on hB (le_self_add.trans ((jet_summand (i := 0) (j := 1) le_rfl).trans hv.2))
  constructor
  · intro i j
    let m : Fin 2 → X M := ![Pi.single i 1,Pi.single j 1]
    have hm : ∀ k, ‖m k‖ ≤ 1 := by intro k; fin_cases k <;> simp [m,Pi.norm_single]
    have e (p) (hp : p ∈ Q) :
        mixed (M := M) D (Icc 0 T) 2 0 v p m 0 = secondEntry (M := M) v i j p :=
      spatial_eval_two hD hp.1 ((spatial_regular hv.1 hp.2).contDiffAt (hD.mem_nhds hp.1)) i j
    refine ⟨hB,fun p hp => ?_,fun p hp q hq => ?_⟩
    · rw [← e p hp]
      exact (jet_norm (M := M) _ m hm).trans (h2.norm p hp)
    rw [← e p hp,← e q hq]
    exact (jet_norm (M := M) (mixed D (Icc 0 T) 2 0 v p - mixed D (Icc 0 T) 2 0 v q)
      m hm).trans (h2.diff p hp q hq)
  let g := mixed (M := M) D (Icc 0 T) 0 1 v
  have e (p) (hp : p ∈ Q) : g p 0 (fun _ => 1) = velocity (M := M) v T p := by
    unfold g mixed
    rw [iteratedFDerivWithin_zero_apply,iteratedFDerivWithin_one_apply (uniqueDiffOn_Icc ht _ hp.2)]
    rfl
  have hn (L : X M [×0]→L[ℝ] ℝ [×1]→L[ℝ] K) : ‖L 0 (fun _ => 1)‖ ≤ ‖L‖ := by
    apply ((L 0).le_opNorm (fun _ => 1)).trans
    simpa using L.le_opNorm 0
  refine ⟨hB,fun p hp => ?_,fun p hp q hq => ?_⟩
  · rw [← e p hp]
    exact (hn _).trans (h1.norm p hp)
  rw [← e p hp,← e q hq]
  exact (hn (g p - g q)).trans (h1.diff p hp q hq)

theorem bound_transfer {f g : Fn M K} (h : Bound M T α B g)
    (e : EqOn f g (slab M T)) : Bound M T α B f :=
  ⟨h.pos,fun p hp => (congrArg norm (e hp)).le.trans (h.norm p hp),
    fun p hp q hq => by rw [e hp,e hq]; exact h.diff p hp q hq⟩

theorem product_classical {χ : Fn M K} {P R : ℝ}
    (ht : 0 < T) (hD : IsOpen D) (hχ : CutoffBounds M D T α P χ)
    (hB : 0 ≤ B) (hv : controlled (M := M) D (Icc 0 T) 2 α B v)
    (hV : BoundOn M (D ×ˢ Icc 0 T) α R v)
    (hG : ∀ i, BoundOn M (D ×ˢ Icc 0 T) α R (firstEntry M v i)) :
    ClassicalData M T α (8*(B+R)*P) (χ*v) := by
  have hR := hV.pos
  have hP := hχ.val.pos
  have hBP := mul_nonneg hB hP
  have hRP := mul_nonneg hR hP
  have h1 := hχ.regular
  have h2 := hv.1
  have sp (t) (ht' : t ∈ Icc 0 T) :
      tsupport (fun y => (χ*v) (y,t)) ⊆ D :=
    (tsupport_mul_subset_left (f := fun y => χ (y,t)) (g := fun y => v (y,t))).trans
      (hχ.support t ht')
  have ho := @jets_outside M K _ T χ D hχ.support
  have ho' := @jets_outside M K _ T (χ*v) D sp
  have z (p) (hp : p ∈ slab M T) (h : p.1 ∉ D) := (ho hp h).1
  have zd (i) (p) (hp : p ∈ slab M T) (h : p.1 ∉ D) := (ho hp h).2.2.1 i
  have zdd (i j) (p) (hp : p ∈ slab M T) (h : p.1 ∉ D) := (ho hp h).2.2.2 i j
  obtain ⟨hH,hT⟩ := local_top ht hD hB hv
  constructor
  · intro t ht'
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ D
    · exact (regular_space h1 ht').contDiffAt.mul
        ((spatial_regular h2 ht').contDiffAt (hD.mem_nhds hx))
    apply (contDiffAt_const (c := (0:K))).congr_of_eventuallyEq
    exact notMem_tsupport_iff_eventuallyEq.mp (fun hm => hx (sp t ht' hm))
  · intro x
    by_cases hx : x ∈ D
    · exact ((h1 1 (by decide)).1 x (mem_univ _)).mul ((h2 1 (by decide)).1 x hx)
    apply (contDiffOn_const (c := (0:K))).congr
    exact fun t ht' => (ho' (p := (x,t)) ⟨mem_univ _,ht'⟩ hx).1
  · exact (cutoff_mul hχ.val z hV).mono (by linarith only [hBP,hRP])
  · intro i
    have hh := (cutoff_mul hχ.val z (hG i)).add (cutoff_mul (hχ.grad i) (zd i) hV)
    apply bound_transfer (hh.mono (by linarith only [hBP,hRP]))
    intro p hp
    by_cases hx : p.1 ∈ D
    · have hc := (regular_space h1 hp.2).differentiable (by simp) p.1
      have hu := ((spatial_regular h2 hp.2).contDiffAt (hD.mem_nhds hx)).differentiableAt
        (by simp)
      change fderiv ℝ ((fun y => χ (y,p.2)) * (fun y => v (y,p.2))) p.1 (Pi.single i 1) = _
      rw [fderiv_mul hc hu]
      simp [firstEntry,mul_comm]
    simp [(ho' hp hx).2.2.1 i,(ho hp hx).1,(ho hp hx).2.2.1 i]
  · intro i j
    have hcross := ((cutoff_mul (hχ.hess i j) (zdd i j) hV).add
      (cutoff_mul (hχ.grad i) (zd i) (hG j))).add
      (cutoff_mul (hχ.grad j) (zd j) (hG i))
    have hh := (cutoff_mul hχ.val z (hH i j)).add hcross
    apply bound_transfer (hh.mono (by linarith only [hBP,hRP]))
    intro p hp
    by_cases hx : p.1 ∈ D
    · exact second_product (p := p) (regular_space h1 hp.2).contDiffAt
        ((spatial_regular h2 hp.2).contDiffAt (hD.mem_nhds hx)) i j
    obtain ⟨hz,_,hg,hh'⟩ := ho hp hx
    simp [hz,hg,hh',(ho' hp hx).2.2.2]
  · have hh := (cutoff_mul hχ.time (fun p hp he => (ho hp he).2.1) hV).add
      (cutoff_mul hχ.val z hT)
    apply bound_transfer (hh.mono (by linarith only [hBP,hRP]))
    intro p hp
    by_cases hx : p.1 ∈ D
    · have hc := time_has_deriv h1 p.1 p.2 hp.2
      have hu := (((h2 1 (by decide)).1 p.1 hx).differentiableOn (by simp) p.2 hp.2).hasDerivWithinAt
      exact (hc.mul hu).derivWithin (uniqueDiffOn_Icc ht _ hp.2)
    simp [(ho' hp hx).2.1,(ho hp hx).1,(ho hp hx).2.1]

theorem lower_fixed (hD : IsOpen D) (hc : Convex ℝ D) (hB : 0 ≤ B)
    (ha : 0 < α) (ha1 : α < 1) (ht : 0 < T)
    (hv : controlled (M := M) D (Icc 0 T) 2 α B v) :
    BoundOn M (D ×ˢ Icc 0 T) α (6*B) v ∧
    ∀ i, BoundOn M (D ×ˢ Icc 0 T) α (6*B) (firstEntry M v i) := by
  have hle : 2*B*(1:ℝ)^(1-α) + 4*B/(1:ℝ)^2 ≤ 6*B := by simp; linarith
  have h (f : Fn M K) (hs : ∀ p ∈ D ×ˢ Icc 0 T, ‖f p‖ ≤ B)
      (hd : ∀ p ∈ D ×ˢ Icc 0 T, ∀ q ∈ D ×ˢ Icc 0 T, distance (M := M) p q ≤ 1 →
        ‖f p - f q‖ ≤ B * distance (M := M) p q) :
      BoundOn M (D ×ˢ Icc 0 T) α (6*B) f := by
    refine (interpolate_on ha.le ha1.le ⟨zero_lt_one,le_rfl⟩ hB hB ?_ hd).mono Subset.rfl hle
    intro p hp
    linarith [hs p hp]
  constructor
  · refine h v ?_ (fun p hp q hq hd => (lower_increments hD hc hB ha.le ht hv hp hq hd).1)
    intro p hp
    simpa using spatial_norm hD hB hv.2 hp.2 hp.1 0 (by decide)
  intro i
  refine h _ ?_ (fun p hp q hq hd => (lower_increments hD hc hB ha.le ht hv hp hq hd).2 i)
  intro p hp
  have h' := spatial_norm hD hB hv.2 hp.2 hp.1 1 (by decide)
  rw [norm_iteratedFDeriv_one] at h'
  have h'' := (fderiv ℝ (fun y => v (y,p.2)) p.1).le_opNorm (Pi.single i 1)
  rw [Pi.norm_single,norm_one,mul_one] at h''
  exact h''.trans h'

theorem bound_trace (ha : 0 < α) (ht : 0 < T) (hv : Bound M T α B v) :
    Bound M T α B (trace M v) := by
  have h0 (p : X M × ℝ) : (p.1,(0:ℝ)) ∈ slab M T := ⟨mem_univ _,le_rfl,ht.le⟩
  refine ⟨hv.pos,fun p _ => hv.norm _ (h0 p),fun p hp q hq => ?_⟩
  apply (hv.diff _ (h0 p) _ (h0 q)).trans
  apply mul_le_mul_of_nonneg_left _ hv.pos
  apply Real.rpow_le_rpow (distance_nonneg _ _) _ ha.le
  simp [distance]

theorem cutoff_trace {χ : Fn M K} {P : ℝ} (ht : 0 < T) (ha : 0 < α)
    (hχ : CutoffBounds M D T α P χ) : CutoffBounds M D T α P (trace M χ) := by
  refine ⟨trace_regular hχ.regular ht,fun t _ => hχ.support 0 ⟨le_rfl,ht.le⟩,
    bound_trace ha ht hχ.val,?_,fun i => bound_trace ha ht (hχ.grad i),
    fun i j => bound_trace ha ht (hχ.hess i j)⟩
  have hP := hχ.val.pos
  refine ⟨hP,fun p hp => ?_,fun p hp q hq => ?_⟩
  · simpa [velocity,trace] using hP
  simpa [velocity,trace] using mul_nonneg hP
    (Real.rpow_nonneg (distance_nonneg (M := M) p q) α)

theorem trace_zero_cost {χ : Fn M K} (hz : ∀ x, χ (x,0) = 0) :
    cost M T 2 α (trace M (χ*v)) = 0 := by
  have he : trace M (χ*v) = fun _ => (0:K) := by funext p; simp [trace,hz]
  rw [he,cost_two]
  simp [supCost,seminorm,timeCost,jetAt,mixed,iteratedFDerivWithin_succ_const,
    iteratedFDerivWithin_zero_eq_comp]

theorem product_trace_control {χ : Fn M K} {P Z : ℝ} (ht : 0 < T)
    (ha : 0 < α) (ha1 : α < 1) (hD : IsOpen D) (hc : Convex ℝ D)
    (hχ : CutoffBounds M D T α P χ) (hZ : 0 ≤ Z)
    (hz : controlled (M := M) D (Icc 0 T) 2 α Z (trace M v)) :
    cost M T 2 α (trace M (χ*v)) ≤ ENNReal.ofReal (classicalCost M * (56*Z*P)) := by
  obtain ⟨hV,hG⟩ := lower_fixed hD hc hZ ha ha1 ht hz
  have h := (product_classical ht hD (cutoff_trace ht ha hχ) hZ hz hV hG).control ht ha
  rw [show (56:ℝ)*Z*P = 8*(Z+6*Z)*P by ring]
  exact h.2

end Classical
/-- One patch with an arbitrary inner time interval reaching the top.
The interpolation parameter can be as small as needed, independently of
the cylinder's duration. All data norms are on the outer domain. -/
theorem patch_estimate (M : Manifold) (K : Type) [RCLike K] {l L T₀ : ℝ}
    (ha : 0 < α) (ha1 : α < 1) (hl : 0 < l) (hlL : l ≤ L) (ht₀ : 0 < T₀)
    (hH : 0 ≤ H) :
    ∃ C δ : ℝ, ∃ n : ℕ, 0 < C ∧ 0 < δ ∧
    ∀ ρ ∈ Ioc 0 δ, ∀ T ∈ Ioc 0 T₀, T ≤ ρ^2 → ∀ c ∈ Ico 0 T, ∀ ε ∈ Ioc (0:ℝ) 1,
    ∀ (m : ℕ) (A : Coeff M K m) (x : X M) (U D W : Set (X M)),
    IsOpen U → IsOpen D → Convex ℝ D → IsOpen W → Convex ℝ W →
    Metric.closedBall x ρ ⊆ D → (∀ y ∈ D, Metric.closedBall y ε ⊆ W) →
    bounds W (Icc 0 T) 0 α l L H A →
    ∀ v f : Unknown M K m, solves (M := M) W (Icc 0 T) A v f →
    ∀ B F P S Z : ℝ, 0 ≤ B → 0 ≤ F → 0 ≤ S → 0 ≤ Z →
    (∀ i, controlled (M := M) W (Icc 0 T) 2 α B (v i)) →
    (∀ i, supCost (M := M) (W ×ˢ Icc 0 T) (v i) ≤ ENNReal.ofReal S) →
    (∀ i, controlled (M := M) W (Icc 0 T) 0 α F (f i)) →
    (c = 0 → ∀ i, controlled (M := M) W (Icc 0 T) 2 α Z (trace M (v i))) →
    ∀ χ : Fn M K, CutoffBounds M (Metric.closedBall x ρ) T α P χ →
    (∀ p ∈ U ×ˢ Icc c T, χ p = 1) → (c ≠ 0 → ∀ y, χ (y,0) = 0) →
    ∀ i, controlled (M := M) U (Icc c T) 2 α
      (C*(2*sourceCost M m H P (2*B*ε + 4*S/ε^n) F +
        if c = 0 then classicalCost M * (56*Z*P) else 0)) (v i) := by
  obtain ⟨C,δ,hC,hδ,h⟩ := cutoff_estimate M K ha ha1 hl hlL ht₀ hH
  obtain ⟨n,hinterp⟩ := polynomial_lower (M := M) (K := K) ha ha1
  refine ⟨C,δ,n,hC,hδ,?_⟩
  intro ρ hr T ht htρ c hct ε hε m A x U D W hU hD hcD hW hcW hsub hgap hA
    v f heq B F P S Z hB hF hS hZ hv hs hf hz χ hχ hone hzero i
  have hε0 := hε.1
  have hP := hχ.val.pos
  have sub : D ⊆ W := fun y hy => hgap y hy (Metric.mem_closedBall_self hε0.le)
  have hu := uniqueDiffOn_Icc ht.1
  have hres {g : Fn M K} {R : ℝ} {k : ℕ}
      (hg : controlled (M := M) W (Icc 0 T) k α R g) :
      controlled (M := M) D (Icc 0 T) k α R g :=
    controlled_restrict hW.uniqueDiffOn hD.uniqueDiffOn hu hu sub Subset.rfl hg (fun _ _ => rfl)
  have hsup (j) (p) (hp : p ∈ W ×ˢ Icc 0 T) : ‖v j p‖ ≤ S := by
    apply (ENNReal.ofReal_le_ofReal_iff hS).mp
    refine le_trans ?_ (hs j)
    exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)
  have hlo (j) := hinterp ε hε hW hcW hB hS ht.1 (hv j) (hsup j) hgap
  have hχ' : CutoffBounds M D T α P χ :=
    {hχ with support := fun t ht' => (hχ.support t ht').trans hsub}
  have hw := (product_classical ht.1 hD hχ' hB (hres (hv i)) (hlo i).1
    (hlo i).2).control ht.1 ha
  have he : solves (M := M) D (Icc 0 T) A v f :=
    fun y hy => heq y (sub hy)
  refine h ρ hr T ht htρ m A x D hD hsub
    (bounds_restrict hW.uniqueDiffOn hD.uniqueDiffOn hu hu sub Subset.rfl hA)
    v f he (fun j => (hres (hv j)).1) _ F P _ (by positivity) hF ?_
    (fun j => (hlo j).1) (fun j k => (hlo j).2 k)
    (fun j => hres (hf j)) χ hχ i hw.1 (hw.2.trans_lt ENNReal.ofReal_lt_top)
    ?_ U hU c hct hone
  · split
    · unfold classicalCost; positivity
    · exact le_rfl
  · split
    · rename_i h0
      exact product_trace_control ht.1 ha ha1 hD hcD hχ' hZ (hres (hz h0 i))
    · rename_i hn
      rw [trace_zero_cost (hzero hn)]
      exact zero_le

section Bumps
def window (s : ℝ) := Real.smoothTransition (2-2*s^2)

theorem window_one {s : ℝ} (h : |s| ≤ 1/2) : window s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  obtain ⟨h1,h2⟩ := abs_le.mp h
  nlinarith

theorem window_zero {s : ℝ} (h : 1 ≤ |s|) : window s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [sq_abs s]

def profile (M : Manifold) (K : Type) [RCLike K] : Fn M K := fun p =>
  RCLike.ofRealCLM (window p.2 * ∏ i, window (p.1 i))

theorem profile_smooth (M : Manifold) (K : Type) [RCLike K] :
    ContDiff ℝ ∞ (profile M K) := by
  have hw : ContDiff ℝ ∞ window := Real.smoothTransition.contDiff.comp
    (g := Real.smoothTransition) (f := fun s : ℝ => 2-2*s^2) (by fun_prop)
  apply (RCLike.ofRealCLM (K := K)).contDiff.comp
    (f := fun p : X M × ℝ => window p.2 * ∏ i, window (p.1 i))
  apply (hw.comp contDiff_snd).mul
  exact contDiff_prod (f := fun i (p : X M × ℝ) => window (p.1 i))
    (fun i _ => hw.comp (f := fun p : X M × ℝ => p.1 i) (by fun_prop))

theorem profile_space_zero (p : X M × ℝ) (h : 1 < ‖p.1‖) :
    profile M K p = 0 := by
  have hex : ∃ i, 1 < |p.1 i| := by
    by_contra! hc
    exact h.not_ge ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => hc i))
  obtain ⟨i,hi⟩ := hex
  unfold profile
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (window_zero hi.le),mul_zero,_root_.map_zero]

theorem profile_time_zero (p : X M × ℝ) (h : 1 ≤ |p.2|) :
    profile M K p = 0 := by
  unfold profile
  rw [window_zero h,zero_mul,_root_.map_zero]

theorem profile_one (p : X M × ℝ) (hx : ‖p.1‖ ≤ 1/2) (ht : |p.2| ≤ 1/2) :
    profile M K p = 1 := by
  have he (i) : window (p.1 i) = 1 :=
    window_one ((norm_le_pi_norm p.1 i).trans hx)
  simp [profile,he,window_one ht]

theorem profile_compact (M : Manifold) (K : Type) [RCLike K] :
    HasCompactSupport (profile M K) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : X M × ℝ) 1)
  intro p hp
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  exact ⟨le_of_not_gt (fun h => hp (profile_space_zero p h)),
    le_of_not_gt (fun h => hp (profile_time_zero p h.le))⟩

def rescale (M : Manifold) (x : X M) (T L : ℝ) (p : X M × ℝ) : X M × ℝ :=
  (L • (p.1-x), L^2 * (p.2-T))

def directional (M : Manifold) (g : Fn M K) (e : X M × ℝ) : Fn M K :=
  fun p => fderiv ℝ g p e

structure SmoothBound (M : Manifold) (k : ℕ) (B : ℝ) (g : Fn M K) : Prop where
  smooth : ContDiff ℝ ∞ g
  bound : ∀ i ≤ k, ∀ p, ‖iteratedFDeriv ℝ i g p‖ ≤ B

variable {k : ℕ} {g : Fn M K} {L : ℝ}

theorem SmoothBound.dir (hg : SmoothBound M (k+1) B g) {e : X M × ℝ} (he : ‖e‖ ≤ 1) :
    SmoothBound M k B (directional M g e) := by
  have h := hg.smooth.fderiv_right (m := ∞) (by simp)
  refine ⟨h.clm_apply contDiff_const,fun i hi p => ?_⟩
  apply (norm_iteratedFDeriv_clm_apply_const (c := e) (h.contDiffAt (x := p))
    (show (i:ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).trans
  rw [norm_iteratedFDeriv_fderiv]
  exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (hg.bound _ (by omega) p)

theorem SmoothBound.scaled (hg : SmoothBound M k B g) (hk : 1 ≤ k)
    (ha : 0 < α) (ha1 : α < 1) (hL : 1 ≤ L) (x : X M) (T : ℝ) :
    Bound M T α (2*B*L^2) (fun p => g (rescale M x T L p)) := by
  have hn (p) : ‖g p‖ ≤ B := by simpa using hg.bound 0 (Nat.zero_le _) p
  have hB := (norm_nonneg _).trans (hn 0)
  have hL0 : 0 < L := by linarith
  have hL2 : 1 ≤ L^2 := by nlinarith
  have hl : B ≤ B*L^2 := le_mul_of_one_le_right hB hL2
  have hh : B*L^2 ≤ 2*B*L^2 := by nlinarith
  refine ⟨by positivity,fun p _ => (hn _).trans (hl.trans hh),?_⟩
  intro p hp q hq
  let d := distance (M := M) p q
  have hd0 : 0 ≤ d := distance_nonneg _ _
  rcases le_total d 1 with hd|hd
  · have hd' : d ≤ d^α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' hd0 hd ha.le ha1.le
    have hdist : ‖rescale M x T L p - rescale M x T L q‖ ≤ L^2 * d := by
      simp only [rescale,Prod.mk_sub_mk,Prod.norm_def,← smul_sub,← mul_sub,
        sub_sub_sub_cancel_right,norm_smul,norm_mul,Real.norm_eq_abs,abs_of_pos hL0,
        abs_of_nonneg (sq_nonneg L)]
      apply max_le
      · exact mul_le_mul (by nlinarith : L ≤ L^2)
          (by rw [← dist_eq_norm]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _))
          (norm_nonneg _) (sq_nonneg L)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg L)
      have he : Real.sqrt |p.2-q.2| ≤ d := le_add_of_nonneg_left dist_nonneg
      nlinarith [Real.sq_sqrt (abs_nonneg (p.2-q.2)),Real.sqrt_nonneg |p.2-q.2|]
    have hh' (z) (_ : z ∈ (univ : Set (X M × ℝ))) : ‖fderiv ℝ g z‖ ≤ B := by
      simpa using hg.bound 1 hk z
    apply (convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hg.smooth.differentiable (by simp) z) hh' (mem_univ _) (mem_univ _)).trans
    apply (mul_le_mul_of_nonneg_left hdist hB).trans
    rw [← mul_assoc]
    exact mul_le_mul hh hd' hd0 (by positivity)
  have h1 := Real.one_le_rpow hd ha.le
  exact (norm_sub_le _ _).trans ((add_le_add (hn _) (hn _)).trans
    (le_trans (by linarith : B+B ≤ 2*B*L^2) (le_mul_of_one_le_right (by positivity) h1)))

def scaled (M : Manifold) (x : X M) (T L : ℝ) (g : Fn M K) : Fn M K :=
  g ∘ rescale M x T L

def spaceDir (M : Manifold) (i : Ix M) : X M × ℝ := (Pi.single i 1,0)

theorem first_scaled (hg : ContDiff ℝ ∞ g) (x : X M) (T L : ℝ) (i : Ix M) :
    firstEntry M (scaled M x T L g) i =
      fun p => L • scaled M x T L (directional M g (spaceDir M i)) p := by
  funext p
  have he := (((hasFDerivAt_id (𝕜 := ℝ) p.1).sub_const x).const_smul L).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) (L^2*(p.2-T)) p.1)
  have h := ((hg.differentiable (by simp) (rescale M x T L p)).hasFDerivAt.comp p.1 he).fderiv
  refine (congrArg (fun f : X M →L[ℝ] K => f (Pi.single i 1)) h).trans ?_
  change fderiv ℝ g (rescale M x T L p) (L • (Pi.single i (1:ℝ) : X M),0) = _
  rw [show (L • (Pi.single i (1:ℝ) : X M),(0:ℝ)) = L • spaceDir M i by
      simp [spaceDir,Prod.smul_mk],_root_.map_smul]
  rfl

theorem second_scaled (hg : ContDiff ℝ ∞ g) (x : X M) (T L : ℝ) (i j : Ix M) :
    secondEntry (M := M) (scaled M x T L g) i j =
      fun p => L^2 • scaled M x T L
        (directional M (directional M g (spaceDir M j)) (spaceDir M i)) p := by
  let G := directional M g (spaceDir M j)
  have hG : ContDiff ℝ ∞ G := (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  funext p
  change fderiv ℝ (fun y => firstEntry M (scaled M x T L g) j (y,p.2)) p.1
    (Pi.single i 1) = _
  rw [first_scaled hg x T L j]
  change fderiv ℝ (L • (fun y => scaled M x T L G (y,p.2))) p.1 (Pi.single i 1) = _
  rw [fderiv_const_smul_field,Pi.smul_apply,ContinuousLinearMap.smul_apply]
  change L • firstEntry M (scaled M x T L G) i p = _
  rw [first_scaled hG,smul_smul,← sq]

theorem velocity_scaled (hg : ContDiff ℝ ∞ g) (x : X M) (ht : 0 < T) (L : ℝ)
    (p : X M × ℝ) (hp : p ∈ slab M T) :
    velocity (M := M) (scaled M x T L g) T p =
      L^2 • scaled M x T L (directional M g (0,1)) p := by
  have he : HasDerivAt (fun s => rescale M x T L (p.1,s)) (0,L^2) p.2 := by
    have hh := (hasDerivAt_const p.2 (L • (p.1-x))).prodMk
      (((hasDerivAt_id' p.2).sub_const T).const_mul (L^2))
    simpa only [rescale,mul_one] using! hh
  have h := ((hg.differentiable (by simp) (rescale M x T L p)).hasFDerivAt.comp_hasDerivAt p.2 he)
  have hh := h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht _ hp.2)
  rw [show ((0:X M),L^2) = L^2 • ((0:X M),(1:ℝ)) by simp [Prod.smul_mk],
    _root_.map_smul] at hh
  exact hh

theorem scaled_classical (hg : SmoothBound M 3 B g) (hB : 0 ≤ B)
    (ha : 0 < α) (ha1 : α < 1) (hL : 1 ≤ L) (x : X M) (ht : 0 < T) :
    ClassicalData M T α (2*B*L^4) (scaled M x T L g) := by
  have hL0 : 0 < L := by linarith
  have hL2 : 1 ≤ L^2 := by nlinarith
  have he (i : Ix M) : ‖spaceDir M i‖ ≤ 1 := by
    simp [spaceDir,Prod.norm_def,Pi.norm_single]
  have hscale {f : Fn M K} (hf : Bound M T α (2*B*L^2) f) (a : ℝ) (ha' : ‖a‖ ≤ L^2) :
      Bound M T α (2*B*L^4) (fun p => a • f p) := by
    apply (hf.smul ha').mono
    exact le_of_eq (by ring)
  constructor
  · intro t _
    exact (hg.smooth.of_le (by simp : (2:ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp
      (f := fun y => rescale M x T L (y,t)) (by unfold rescale; fun_prop)
  · intro y
    exact ((hg.smooth.of_le (by simp : (1:ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp
      (f := fun t => rescale M x T L (y,t)) (by unfold rescale; fun_prop)).contDiffOn
  · simpa only [one_smul] using! hscale (hg.scaled (by decide) ha ha1 hL x T)
      1 (by simpa using hL2)
  · intro i
    rw [first_scaled hg.smooth]
    exact hscale ((hg.dir (he i)).scaled (by decide) ha ha1 hL x T) L
      (by rw [Real.norm_eq_abs,abs_of_pos hL0]; nlinarith)
  · intro i j
    rw [second_scaled hg.smooth]
    exact hscale (((hg.dir (he j)).dir (he i)).scaled (by decide) ha ha1 hL x T)
      (L^2) (by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)])
  · have hd := hg.dir (e := (0,1)) (by simp [Prod.norm_def])
    exact bound_transfer (hscale (hd.scaled (by decide) ha ha1 hL x T) (L^2)
      (by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)])) (fun p hp =>
        velocity_scaled hg.smooth x ht L p hp)

theorem cutoff_exists (M : Manifold) (K : Type) [RCLike K] (ha : 0 < α) (ha1 : α < 1) :
    ∃ P : ℝ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) 1, ∀ T : ℝ, 0 < T → ∀ x : X M,
    ∃ χ : Fn M K, CutoffBounds M (Metric.closedBall x ρ) T α (P*(ρ⁻¹)^4) χ ∧
      (∀ p ∈ Metric.ball x (ρ/2) ×ˢ Icc (T - ρ^2/2) T, χ p = 1) ∧
      (ρ^2 ≤ T → ∀ y, χ (y,0) = 0) := by
  obtain ⟨B,hB,hb⟩ := (profile_compact M K).exists_bound_iteratedFDeriv (profile_smooth M K) 3
  have hg : SmoothBound M 3 (B+1) (profile M K) :=
    ⟨profile_smooth M K,fun i hi p => (hb i hi p).trans (by linarith)⟩
  refine ⟨2*(B+1),by positivity,?_⟩
  intro ρ hr T ht x
  have hρ := hr.1
  let χ := scaled M x T ρ⁻¹ (profile M K)
  have h := scaled_classical hg (by positivity) ha ha1 (one_le_inv₀ hρ |>.mpr hr.2) x ht
  refine ⟨χ,⟨h.regular ht ha,?_,h.val,h.vel,h.grad,h.hess⟩,?_,?_⟩
  · intro t _
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    by_contra ho
    apply hy
    apply profile_space_zero
    change 1 < ‖ρ⁻¹ • (y-x)‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hρ),inv_mul_eq_div,
      one_lt_div hρ,← dist_eq_norm]
    exact lt_of_not_ge (fun hle => ho (Metric.mem_closedBall.mpr hle))
  · intro p hp
    apply profile_one
    · change ‖ρ⁻¹ • (p.1-x)‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hρ),inv_mul_eq_div,
        div_le_iff₀ hρ,← dist_eq_norm]
      linarith [Metric.mem_ball.mp hp.1]
    change |ρ⁻¹^2 * (p.2-T)| ≤ _
    rw [inv_pow,abs_mul,abs_of_pos (by positivity : 0 < (ρ^2)⁻¹),
      abs_of_nonpos (sub_nonpos.mpr hp.2.2),inv_mul_eq_div,div_le_iff₀ (sq_pos_of_pos hρ)]
    linarith [hp.2.1]
  · intro he y
    apply profile_time_zero
    change 1 ≤ |ρ⁻¹^2 * (0-T)|
    rw [inv_pow,abs_mul,abs_of_pos (by positivity : 0 < (ρ^2)⁻¹),zero_sub,
      abs_neg,abs_of_pos ht,inv_mul_eq_div,one_le_div (sq_pos_of_pos hρ)]
    exact he

end Bumps
def patchFactor (M : Manifold) (m : ℕ) (H : ℝ) :=
  8 + 8*((M.dim:ℝ)+1)*m*H + 24*(M.dim:ℝ)^2*H + 56*classicalCost M

theorem patchFactor_pos (M : Manifold) (m : ℕ) (hH : 0 ≤ H) :
    0 < patchFactor M m H := by unfold patchFactor classicalCost; positivity

theorem patchFactor_bound (M : Manifold) (m : ℕ) {P B F Z : ℝ}
    (hH : 0 ≤ H) (hP : 0 ≤ P) (hB : 0 ≤ B) (hF : 0 ≤ F) (hZ : 0 ≤ Z) :
    2*sourceCost M m H P B F + classicalCost M * (56*Z*P) ≤
      patchFactor M m H * P * (B+F+Z) := by
  let d := 4 + 8*((M.dim:ℝ)+1)*m*H + 24*(M.dim:ℝ)^2*H
  have hd : 0 ≤ d := by unfold d; positivity
  have hcl : 0 ≤ classicalCost M := by unfold classicalCost; positivity
  calc
    _ = d*P*B + 4*P*F + 56*classicalCost M*P*Z := by unfold d sourceCost; ring
    _ ≤ d*P*(B+F+Z) + 4*P*(B+F+Z) + 56*classicalCost M*P*(B+F+Z) := by
      gcongr <;> linarith
    _ = _ := by unfold d patchFactor; ring

/-- A concrete centered patch. Either the initial trace is paid and T is
short, or T is a full parabolic radius squared and only the last half of
the interval is used. In both cases the upper endpoint is retained. -/
theorem local_step (M : Manifold) (K : Type) [RCLike K] (m : ℕ) {l L T₀ : ℝ}
    (ha : 0 < α) (ha1 : α < 1) (hl : 0 < l) (hlL : l ≤ L) (ht₀ : 0 < T₀)
    (hH : 0 ≤ H) :
    ∃ C δ : ℝ, ∃ n : ℕ, 0 < C ∧ 0 < δ ∧
    ∀ ρ ∈ Ioc 0 δ, ∀ T ∈ Ioc 0 T₀, ∀ c : ℝ,
    ((c = 0 ∧ T ≤ ρ^2/2) ∨ (T = ρ^2 ∧ c = T/2)) →
    ∀ ε ∈ Ioc 0 ρ, ∀ (A : Coeff M K m) (x : X M),
    let W := Metric.ball x (3*ρ)
    let I := Icc 0 T
    bounds W I 0 α l L H A →
    ∀ v f : Unknown M K m, solves (M := M) W I A v f →
    ∀ B F S Z : ℝ, 0 ≤ B → 0 ≤ F → 0 ≤ S → 0 ≤ Z →
    (∀ i, controlled (M := M) W I 2 α B (v i)) →
    (∀ i, supCost (M := M) (W ×ˢ I) (v i) ≤ ENNReal.ofReal S) →
    (∀ i, controlled (M := M) W I 0 α F (f i)) →
    (c = 0 → ∀ i, controlled (M := M) W I 2 α Z (trace M (v i))) →
    ∀ i, controlled (M := M) (Metric.ball x (ρ/2)) (Icc c T) 2 α
      (C*(ρ⁻¹)^4*(2*B*ε + 4*S/ε^n + F + if c = 0 then Z else 0)) (v i) := by
  obtain ⟨C,δ,n,hC,hδ,h⟩ := patch_estimate M K ha ha1 hl hlL ht₀ hH
  obtain ⟨P,hP,hcut⟩ := cutoff_exists M K ha ha1
  have hpf := patchFactor_pos M m hH
  refine ⟨C*patchFactor M m H*P,min δ 1,n,by positivity,by positivity,?_⟩
  intro ρ hr T ht c hcase ε he A x W I hA v f heq B F S Z hB hF hS hZ hv hs hf hz i
  have hρ := hr.1
  have hρ1 := hr.2.trans (min_le_right _ _)
  have hε := he.1
  have htime : T ≤ ρ^2 ∧ c ∈ Ico 0 T ∧ T - ρ^2/2 ≤ c ∧ (c ≠ 0 → ρ^2 ≤ T) := by
    rcases hcase with ⟨h0,h1⟩|⟨h0,h1⟩
    · exact ⟨by linarith [ht.1],⟨h0.ge,by linarith [ht.1]⟩,by linarith,
        fun hn => False.elim (hn h0)⟩
    · exact ⟨h0.le,⟨by linarith [ht.1],by linarith [ht.1]⟩,by linarith,fun _ => h0.ge⟩
  obtain ⟨χ,hχ,hone,hzero⟩ := hcut ρ ⟨hρ,hρ1⟩ T ht.1 x
  have hgap : ∀ y ∈ Metric.ball x (2*ρ), Metric.closedBall y ε ⊆ W := by
    intro y hy
    apply Metric.closedBall_subset_ball'
    linarith [Metric.mem_ball.mp hy,he.2]
  have hpatch := h ρ ⟨hρ,hr.2.trans (min_le_left _ _)⟩ T ht htime.1 c htime.2.1 ε
    ⟨hε,he.2.trans hρ1⟩ m A x (Metric.ball x (ρ/2)) (Metric.ball x (2*ρ)) W
    Metric.isOpen_ball Metric.isOpen_ball (convex_ball _ _) Metric.isOpen_ball (convex_ball _ _)
    (Metric.closedBall_subset_ball (by linarith)) hgap hA v f heq B F _ S Z hB hF hS hZ
    hv hs hf hz χ hχ
    (fun p hp => hone p ⟨hp.1,htime.2.2.1.trans hp.2.1,hp.2.2⟩)
    (fun hn => hzero (htime.2.2.2 hn)) i
  refine ⟨hpatch.1,hpatch.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  let Z' := if c = 0 then Z else 0
  have hZ' : 0 ≤ Z' := by unfold Z'; split <;> positivity
  rw [show (if c = 0 then classicalCost M * (56*Z*(P*(ρ⁻¹)^4)) else 0) =
      classicalCost M * (56*Z'*(P*(ρ⁻¹)^4)) by unfold Z'; split <;> simp]
  refine (mul_le_mul_of_nonneg_left
    (patchFactor_bound M m hH (by positivity) (by positivity) hF hZ') hC.le).trans_eq ?_
  unfold Z'
  ring

section TimeShift
open scoped Pointwise
variable {V : Type} {D : Set (X M)} {I J : Set ℝ} {a : ℝ} {v : Fn M K} {k : ℕ}

def shift (M : Manifold) (a : ℝ) (v : Fn M V) : Fn M V := fun p => v (p.1,a+p.2)

theorem shift_mem (he : a +ᵥ I = J) {t : ℝ} (ht : t ∈ I) : a+t ∈ J :=
  he ▸ (show a+t ∈ a +ᵥ I from ⟨t,ht,rfl⟩)

theorem shift_iter (he : a +ᵥ I = J) (j : ℕ) (v : Fn M K) (t : ℝ) :
    (fun x => iteratedFDerivWithin ℝ j (fun u => shift M a v (x,u)) I t) =
    fun x => iteratedFDerivWithin ℝ j (fun u => v (x,u)) J (a+t) := by
  funext x
  subst J
  exact iteratedFDerivWithin_comp_add_left (𝕜 := ℝ) (f := fun u => v (x,u)) j a t

theorem shift_mixed (he : a +ᵥ I = J) (i j : ℕ) :
    mixed (M := M) D I i j (shift M a v) = shift M a (mixed (M := M) D J i j v) := by
  funext p
  unfold mixed
  rw [shift_iter he]
  rfl

theorem shift_regular (he : a +ᵥ I = J) (hv : Regular (M := M) D J k v) :
    Regular (M := M) D I k (shift M a v) := by
  intro s hs
  obtain ⟨h1,h2,h3⟩ := hv s hs
  constructor
  · intro x hx
    exact (h1 x hx).comp (f := fun t => a+t) (by fun_prop) (fun _ ht => shift_mem he ht)
  constructor
  · intro t ht
    rw [shift_iter he]
    exact h2 _ (shift_mem he ht)
  intro r hr
  rw [shift_mixed he]
  exact (h3 r hr).comp (f := fun p : X M × ℝ => (p.1,a+p.2))
    (by fun_prop) (fun _ hp => ⟨hp.1,shift_mem he hp.2⟩)

theorem shift_sup [NormedAddCommGroup V] {g : Fn M V} (he : a +ᵥ I = J) :
    supCost (M := M) (D ×ˢ I) (shift M a g) ≤ supCost (M := M) (D ×ˢ J) g := by
  refine iSup_le fun p => iSup_le fun hp => ?_
  exact le_iSup_of_le (p.1,a+p.2) (le_iSup_of_le
    (show (p.1,a+p.2) ∈ D ×ˢ J from ⟨hp.1,shift_mem he hp.2⟩) le_rfl)

theorem shift_semi [NormedAddCommGroup V] {g : Fn M V} (he : a +ᵥ I = J) :
    seminorm (M := M) (D ×ˢ I) α (shift M a g) ≤ seminorm (M := M) (D ×ˢ J) α g := by
  refine iSup_le fun p => iSup_le fun hp => iSup_le fun q => iSup_le fun hq =>
    iSup_le fun hn => ?_
  have hne : (p.1,a+p.2) ≠ (q.1,a+q.2) := by
    intro h
    exact hn (Prod.ext (Prod.mk.inj h).1 (add_left_cancel (Prod.mk.inj h).2))
  refine le_iSup_of_le (p.1,a+p.2) (le_iSup_of_le
    (show (p.1,a+p.2) ∈ D ×ˢ J from ⟨hp.1,shift_mem he hp.2⟩)
    (le_iSup_of_le (q.1,a+q.2) (le_iSup_of_le
      (show (q.1,a+q.2) ∈ D ×ˢ J from ⟨hq.1,shift_mem he hq.2⟩) (le_iSup_of_le hne ?_))))
  simp [distance,shift]

theorem shift_norm (he : a +ᵥ I = J) :
    localNorm (M := M) D I k α (shift M a v) ≤ localNorm (M := M) D J k α v := by
  unfold localNorm
  apply Finset.sum_le_sum
  intro s _
  apply Finset.sum_le_sum
  intro r _
  dsimp only
  rw [shift_mixed he]
  apply add_le_add (add_le_add (shift_sup he) ?_)
  · split
    · refine iSup_le fun x => iSup_le fun hx => iSup_le fun t => iSup_le fun hy =>
        iSup_le fun u => iSup_le fun hu => iSup_le fun hn => ?_
      refine le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le (a+t)
        (le_iSup_of_le (shift_mem he hy) (le_iSup_of_le (a+u)
        (le_iSup_of_le (shift_mem he hu) (le_iSup_of_le (show a+t ≠ a+u by simpa) ?_))))))
      simp [shift]
    exact le_rfl
  split
  · exact shift_semi he
  exact le_rfl

theorem shift_control (he : a +ᵥ I = J) (hv : controlled (M := M) D J k α B v) :
    controlled (M := M) D I k α B (shift M a v) :=
  ⟨shift_regular he hv.1,(shift_norm he).trans hv.2⟩

theorem unshift_control (he : a +ᵥ I = J)
    (hv : controlled (M := M) D I k α B (shift M a v)) :
    controlled (M := M) D J k α B v := by
  have hh : -a +ᵥ J = I := by rw [← he,neg_vadd_vadd]
  have e : shift M (-a) (shift M a v) = v := by funext p; simp [shift]
  exact e ▸ shift_control hh hv

def shiftedCoeff (a : ℝ) (A : Coeff M K m) : Coeff M K m :=
  ⟨shift M a A.A,shift M a A.B,shift M a A.C⟩

theorem shift_bounds {A : Coeff M K m} {l L : ℝ} (he : a +ᵥ I = J)
    (hA : bounds D J k α l L H A) : bounds D I k α l L H (shiftedCoeff a A) :=
  ⟨fun p hp => hA.1 (p.1,a+p.2) ⟨hp.1,shift_mem he hp.2⟩,
   fun i j => shift_control he (hA.2.1 i j),
   fun i j w => shift_control he (hA.2.2.1 i j w),
   fun i j => shift_control he (hA.2.2.2 i j)⟩

theorem shift_solves {A : Coeff M K m} {v f : Unknown M K m} (he : a +ᵥ I = J)
    (h : solves (M := M) D J A v f) :
    solves (M := M) D I (shiftedCoeff a A) (fun i => shift M a (v i)) (fun i => shift M a (f i)) := by
  intro x hx t ht i
  simp only [shiftedCoeff,shift,derivWithin]
  rw [fderivWithin_comp_add_left (f := fun s => v i (x,s)) a,he]
  exact h x hx _ (shift_mem he ht) i

theorem translated_step (M : Manifold) (K : Type) [RCLike K] (m : ℕ) {l L T₀ : ℝ}
    (ha : 0 < α) (ha1 : α < 1) (hl : 0 < l) (hlL : l ≤ L) (ht₀ : 0 < T₀)
    (hH : 0 ≤ H) :
    ∃ C δ : ℝ, ∃ n : ℕ, 0 < C ∧ 0 < δ ∧
    ∀ ρ ∈ Ioc 0 δ, ∀ T ∈ Ioc 0 T₀, ∀ a c : ℝ,
    ((c = 0 ∧ T ≤ ρ^2/2) ∨ (T = ρ^2 ∧ c = T/2)) →
    ∀ ε ∈ Ioc 0 ρ, ∀ (A : Coeff M K m) (x : X M),
    let W := Metric.ball x (3*ρ)
    let I := Icc a (a+T)
    bounds W I 0 α l L H A →
    ∀ v f : Unknown M K m, solves (M := M) W I A v f →
    ∀ B F S Z : ℝ, 0 ≤ B → 0 ≤ F → 0 ≤ S → 0 ≤ Z →
    (∀ i, controlled (M := M) W I 2 α B (v i)) →
    (∀ i, supCost (M := M) (W ×ˢ I) (v i) ≤ ENNReal.ofReal S) →
    (∀ i, controlled (M := M) W I 0 α F (f i)) →
    (c = 0 → ∀ i, controlled (M := M) W I 2 α Z (fun p => v i (p.1,a))) →
    ∀ i, controlled (M := M) (Metric.ball x (ρ/2)) (Icc (a+c) (a+T)) 2 α
      (C*(ρ⁻¹)^4*(2*B*ε + 4*S/ε^n + F + if c = 0 then Z else 0)) (v i) := by
  obtain ⟨C,δ,n,hC,hδ,h⟩ := local_step M K m ha ha1 hl hlL ht₀ hH
  refine ⟨C,δ,n,hC,hδ,?_⟩
  intro ρ hr T ht d c hcase ε he A x W I hA v f eq B F S Z hB hF hS hZ hv hs hf hz i
  have e : d +ᵥ Icc 0 T = I := by simp [I]
  have e' : d +ᵥ Icc c T = Icc (d+c) (d+T) := by simp
  apply unshift_control e'
  refine h ρ hr T ht c hcase ε he (shiftedCoeff d A) x (shift_bounds e hA)
    (fun j => shift M d (v j)) (fun j => shift M d (f j)) (shift_solves e eq)
    B F S Z hB hF hS hZ (fun j => shift_control e (hv j))
    (fun j => (shift_sup e).trans (hs j)) (fun j => shift_control e (hf j)) ?_ i
  intro h0 j
  have et : trace M (shift M d (v j)) = shift M d (fun p => v j (p.1,d)) := by
    funext p; simp [trace,shift]
  rw [et]
  exact shift_control e (hz h0 j)

end TimeShift
section Cover
variable {v : Fn M K} {W U : Set (X M)} {I J : Set ℝ} {η : ℝ}

def Covered (M : Manifold) (W U : Set (X M)) (I J : Set ℝ) (α η B : ℝ) (v : Fn M K) :=
  ∀ p ∈ U ×ˢ J, ∀ q ∈ U ×ˢ J, distance (M := M) p q ≤ η →
    ∃ (D : Set (X M)) (L : Set ℝ), UniqueDiffOn ℝ D ∧ UniqueDiffOn ℝ L ∧
      D ⊆ W ∧ L ⊆ I ∧ p ∈ D ×ˢ L ∧ q ∈ D ×ˢ L ∧ controlled (M := M) D L 2 α B v

theorem patch_time {D : Set (X M)} (hB : 0 ≤ B)
    (hv : controlled (M := M) D I 2 α B v)
    {x : X M} (hx : x ∈ D) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) (hn : t ≠ s) :
    let g := mixed (M := M) D I 1 0 v
    ‖g (x,t)-g (x,s)‖ ≤ B * |t-s|^((1+α)/2) := by
  have hh : timeSemi M D I α (mixed (M := M) D I 1 0 v) ≤ ENNReal.ofReal B :=
    le_add_self.trans ((jet_summand (i := 1) (j := 0) (by decide : 1+2*0 ≤ 2)).trans hv.2)
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) _)).mp
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  refine le_trans ?_ hh
  exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le t (le_iSup_of_le ht
    (le_iSup_of_le s (le_iSup_of_le hs (le_iSup_of_le hn le_rfl))))))

theorem far_pair {V : Type} [NormedAddCommGroup V] {u w : V} {d β : ℝ}
    (hB : 0 ≤ B) (hu : ‖u‖ ≤ B) (hw : ‖w‖ ≤ B)
    (hη : η ∈ Ioc 0 1) (hd : η ≤ d) (hb : 0 ≤ β) (hb' : β ≤ 2) :
    ‖u-w‖ ≤ (2*B/η^2)*d^β := by
  have hη0 := hη.1
  have h : η^2 ≤ d^β := by
    rw [← Real.rpow_two]
    exact (Real.rpow_le_rpow_of_exponent_ge hη0 hη.2 hb').trans
      (Real.rpow_le_rpow hη0.le hd hb)
  refine (norm_sub_le _ _).trans ((add_le_add hu hw).trans ?_)
  rw [← two_mul]
  exact (div_mul_cancel₀ (2*B) (by positivity : η^2 ≠ 0)).symm.le.trans
      (mul_le_mul_of_nonneg_left h (by positivity))

theorem glue_estimate (hW : UniqueDiffOn ℝ W) (hU : UniqueDiffOn ℝ U)
    (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J)
    (hu : U ⊆ W) (hj : J ⊆ I) (hv : Regular (M := M) W I 2 v)
    (ha : 0 < α) (ha1 : α < 1) (hη : η ∈ Ioc 0 1) (hB : 0 ≤ B)
    (hcover : Covered M W U I J α η B v) :
    controlled (M := M) U J 2 α (14*B/η^2) v := by
  obtain ⟨hreg,he⟩ := restrict_jets hW hU hI hJ hu hj hv (w := v) (fun _ _ => rfl)
  let Q := U ×ˢ J
  let C := 2*B/η^2
  have hη0 := hη.1
  have hC : B ≤ C := by
    apply (le_div_iff₀ (sq_pos_of_pos hη0)).mpr
    have h : η^2 ≤ 1 := by nlinarith [hη.2]
    nlinarith
  have hC0 := hB.trans hC
  have loc (r s : ℕ) (hr : r+2*s ≤ 2) (p) (hp : p ∈ Q) (q) (hq : q ∈ Q)
      (hd : distance (M := M) p q ≤ η) :
      ∃ D L, p ∈ D ×ˢ L ∧ q ∈ D ×ˢ L ∧ controlled (M := M) D L 2 α B v ∧
        mixed (M := M) U J r s v p = mixed (M := M) D L r s v p ∧
        mixed (M := M) U J r s v q = mixed (M := M) D L r s v q := by
    obtain ⟨D,L,hD,hL,hs,ht,hp',hq',hw⟩ := hcover p hp q hq hd
    have e := (restrict_jets hW hD hI hL hs ht hv (w := v) (fun _ _ => rfl)).2 r s hr
    exact ⟨D,L,hp',hq',hw,(he r s hr hp).trans (e hp').symm,
      (he r s hr hq).trans (e hq').symm⟩
  have hn (r s : ℕ) (hr : r+2*s ≤ 2) (p) (hp : p ∈ Q) :
      ‖mixed (M := M) U J r s v p‖ ≤ B := by
    obtain ⟨D,L,hp',_,hw,e,_⟩ := loc r s hr p hp p hp (by simp [distance,hη0.le])
    rw [e]
    exact jet_sup hr hB hw.2 hp'
  have sup (r s : ℕ) (hr : r+2*s ≤ 2) :
      supCost (M := M) Q (mixed (M := M) U J r s v) ≤ ENNReal.ofReal C :=
    iSup_le fun p => iSup_le fun hp => ENNReal.ofReal_le_ofReal ((hn r s hr p hp).trans hC)
  have semi (r s : ℕ) (hr : r+2*s = 2) :
      seminorm (M := M) Q α (mixed (M := M) U J r s v) ≤ ENNReal.ofReal C := by
    refine iSup_le fun p => iSup_le fun hp => iSup_le fun q => iSup_le fun hq =>
      iSup_le fun hne => ENNReal.ofReal_le_ofReal ?_
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (distance_pos hne) _)).mpr
    rcases le_total (distance (M := M) p q) η with hd|hd
    · obtain ⟨D,L,hp',hq',hw,e,e'⟩ := loc r s hr.le p hp q hq hd
      have htop : BoundOn M (D ×ˢ L) α B (mixed (M := M) D L r s v) := by
        apply top_on hB
        have h := (jet_summand hr.le).trans hw.2
        simpa only [hr,if_true,show ¬(2:ℕ)+1=2 by decide,if_false,add_zero] using h
      rw [e,e']
      exact (htop.diff p hp' q hq').trans (mul_le_mul_of_nonneg_right hC
        (Real.rpow_nonneg (distance_nonneg _ _) _))
    exact far_pair hB (hn r s hr.le p hp) (hn r s hr.le q hq) hη hd ha.le (by linarith)
  have hm : timeSemi M U J α (mixed (M := M) U J 1 0 v) ≤ ENNReal.ofReal C := by
    refine iSup_le fun x => iSup_le fun hx => iSup_le fun t => iSup_le fun ht =>
      iSup_le fun u => iSup_le fun hu' => iSup_le fun hne => ENNReal.ofReal_le_ofReal ?_
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) _)).mpr
    have hp : (x,t) ∈ Q := ⟨hx,ht⟩
    have hq : (x,u) ∈ Q := ⟨hx,hu'⟩
    rcases le_total (Real.sqrt |t-u|) η with hd|hd
    · obtain ⟨D,L,hp',hq',hw,e,e'⟩ := loc 1 0 (by decide) _ hp _ hq
        (by simpa [distance] using hd)
      rw [e,e']
      exact (patch_time hB hw hp'.1 hp'.2 hq'.2 hne).trans
        (mul_le_mul_of_nonneg_right hC (by positivity))
    rw [show |t-u|^((1+α)/2) = (Real.sqrt |t-u|)^(1+α) by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul (abs_nonneg _)]; ring_nf]
    exact far_pair hB (hn 1 0 (by decide) _ hp) (hn 1 0 (by decide) _ hq) hη hd
      (by linarith) (by linarith)
  refine ⟨hreg,?_⟩
  have e : localNorm (M := M) U J 2 α v =
      supCost (M := M) Q (mixed U J 0 0 v) +
      (supCost (M := M) Q (mixed U J 1 0 v) + timeSemi M U J α (mixed U J 1 0 v)) +
      (supCost (M := M) Q (mixed U J 2 0 v) + seminorm (M := M) Q α (mixed U J 2 0 v)) +
      (supCost (M := M) Q (mixed U J 0 1 v) + seminorm (M := M) Q α (mixed U J 0 1 v)) := by
    norm_num [localNorm,Finset.sum_range_succ,Q,timeSemi]
  rw [e]
  refine (add_le_add (add_le_add (add_le_add (sup 0 0 (by decide))
    (add_le_add (sup 1 0 (by decide)) hm)) (add_le_add (sup 2 0 le_rfl) (semi 2 0 rfl)))
      (add_le_add (sup 0 1 le_rfl) (semi 0 1 rfl))).trans_eq ?_
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold C
  ring

end Cover
section Cylinders

theorem choose_window {a b c t u ρ : ℝ} (hr : 0 < ρ) (hac : a ≤ c) (hcb : c < b)
    (hedge : c = a ∨ a + ρ^2 ≤ c) (ht : t ∈ Icc c b) (hu : u ∈ Icc c b)
    (hd : Real.sqrt |t-u| ≤ ρ/4) :
    ∃ w d T s : ℝ, ρ ≤ w ∧ w ≤ 2*ρ ∧ a ≤ d ∧ d+T ≤ b ∧ 0 < T ∧
      ((s = 0 ∧ T ≤ w^2/2) ∨ (T = w^2 ∧ s = T/2)) ∧
      (s = 0 → d = a ∧ c = a) ∧
      t ∈ Icc (d+s) (d+T) ∧ u ∈ Icc (d+s) (d+T) := by
  have hdist : |t-u| ≤ ρ^2/2 := by
    nlinarith [Real.sq_sqrt (abs_nonneg (t-u)), Real.sqrt_nonneg |t-u|]
  have h := abs_le.mp hdist
  by_cases hmax : a+ρ^2 ≤ max t u
  · refine ⟨ρ,max t u-ρ^2,ρ^2,ρ^2/2,le_rfl,by linarith,by linarith,?_,
      sq_pos_of_pos hr,Or.inr ⟨rfl,rfl⟩,?_,?_,?_⟩
    · linarith [max_le ht.2 hu.2]
    · intro he; nlinarith [sq_pos_of_pos hr]
    · constructor
      · rcases le_total t u with h'|h' <;> simp only [max_eq_left,max_eq_right,h'] <;>
          linarith [h.1,h.2,sq_nonneg ρ]
      linarith [le_max_left t u]
    constructor
    · rcases le_total t u with h'|h' <;> simp only [max_eq_left,max_eq_right,h'] <;>
        linarith [h.1,h.2,sq_nonneg ρ]
    linarith [le_max_right t u]
  have h1 := (le_max_left t u).trans (le_of_not_ge hmax)
  have h2 := (le_max_right t u).trans (le_of_not_ge hmax)
  have he := hedge.resolve_right (fun h' => hmax (h'.trans (ht.1.trans (le_max_left _ _))))
  let z := min b (a+ρ^2)
  have hz : a < z := lt_min (hac.trans_lt hcb) (by nlinarith [sq_pos_of_pos hr])
  have hzb : z ≤ b := min_le_left _ _
  have hzr : z ≤ a+ρ^2 := min_le_right _ _
  refine ⟨2*ρ,a,z-a,0,by linarith,le_rfl,le_rfl,by linarith,by linarith,
    Or.inl ⟨rfl,by nlinarith [sq_nonneg ρ]⟩,fun _ => ⟨rfl,he⟩,?_,?_⟩
  · constructor <;> linarith [ht.1,show t ≤ z from le_min ht.2 h1]
  constructor <;> linarith [hu.1,show u ≤ z from le_min hu.2 h2]

theorem cylinder_step (M : Manifold) (K : Type) [RCLike K] (m : ℕ) {l L T₀ : ℝ}
    (ha : 0 < α) (ha1 : α < 1) (hl : 0 < l) (hlL : l ≤ L) (ht₀ : 0 < T₀)
    (hH : 0 ≤ H) :
    ∃ C δ : ℝ, ∃ n : ℕ, 0 < C ∧ 0 < δ ∧
    ∀ ρ ∈ Ioc 0 δ, ∀ ε ∈ Ioc 0 ρ, ∀ (x : X M) (r R a b c : ℝ), r+6*ρ ≤ R →
    a ≤ c → c < b → b-a ≤ T₀ → (c = a ∨ a+ρ^2 ≤ c) →
    let W := Metric.ball x R
    let I := Icc a b
    ∀ A : Coeff M K m, bounds W I 0 α l L H A →
    ∀ v f : Unknown M K m, solves (M := M) W I A v f →
    ∀ B F S Z : ℝ, 0 ≤ B → 0 ≤ F → 0 ≤ S → 0 ≤ Z →
    (∀ i, controlled (M := M) W I 2 α B (v i)) →
    (∀ i, supCost (M := M) (W ×ˢ I) (v i) ≤ ENNReal.ofReal S) →
    (∀ i, controlled (M := M) W I 0 α F (f i)) →
    (c = a → ∀ i, controlled (M := M) W I 2 α Z (fun p => v i (p.1,a))) →
    ∀ i, controlled (M := M) (Metric.ball x r) (Icc c b) 2 α
      (C*(ρ⁻¹)^6*(2*B*ε + 4*S/ε^n + F + Z)) (v i) := by
  obtain ⟨C,δ,n,hC,hδ,h⟩ := translated_step M K m ha ha1 hl hlL ht₀ hH
  refine ⟨224*C,min 1 (δ/2),n,by positivity,by positivity,?_⟩
  intro ρ hr ε he x r R a b c hgap hac hcb ht₀' hedge W I A hA v f eq
    B F S Z hB hF hS hZ hv hs hf hz i
  have hρ := hr.1
  have hε := he.1
  have hI := uniqueDiffOn_Icc (hac.trans_lt hcb)
  have hW : UniqueDiffOn ℝ W := Metric.isOpen_ball.uniqueDiffOn
  let V := 2*B*ε + 4*S/ε^n + F
  have hV : 0 ≤ V := by unfold V; positivity
  let E := C*(ρ⁻¹)^4*(V+Z)
  have hE : 0 ≤ E := by unfold E; positivity
  have hcov : Covered M W (Metric.ball x r) I (Icc c b) α (ρ/4) E (v i) := by
    intro p hp q hq hd
    obtain ⟨w,d,T,s,hw,hw',had,hdb,hT,hcase,hinit,hp',hq'⟩ :=
      choose_window hρ hac hcb hedge hp.2 hq.2 ((le_add_of_nonneg_left dist_nonneg).trans hd)
    have hw0 := hρ.trans_le hw
    have hδ' := hr.2.trans (min_le_right _ _)
    have hsub : Metric.ball p.1 (3*w) ⊆ W := by
      apply Metric.ball_subset_ball'
      linarith [Metric.mem_ball.mp hp.1]
    have htime : Icc d (d+T) ⊆ I := Icc_subset_Icc had hdb
    have hL := uniqueDiffOn_Icc (show d < d+T by linarith)
    have hD : UniqueDiffOn ℝ (Metric.ball p.1 (3*w)) := Metric.isOpen_ball.uniqueDiffOn
    have hres {g : Fn M K} {k : ℕ} {Y : ℝ}
        (hg : controlled (M := M) W I k α Y g) :
        controlled (M := M) (Metric.ball p.1 (3*w)) (Icc d (d+T)) k α Y g :=
      controlled_restrict hW hD hI hL hsub htime hg (fun _ _ => rfl)
    have hsup (j) : supCost (M := M) (Metric.ball p.1 (3*w) ×ˢ Icc d (d+T)) (v j)
        ≤ ENNReal.ofReal S := by
      refine iSup_le fun z => iSup_le fun hm => le_trans ?_ (hs j)
      exact le_iSup_of_le z (le_iSup_of_le (prod_mono hsub htime hm) le_rfl)
    have htr (e : s = 0) (j) := hres (hz (hinit e).2 j)
    have hstep := h w ⟨hw0,by linarith⟩ T ⟨hT,by linarith⟩ d s hcase ε
      ⟨hε,he.2.trans hw⟩ A p.1 (bounds_restrict hW hD hI hL hsub htime hA)
      v f (solves_restrict hL hsub htime (fun j => (hv j).1) eq)
      B F S Z hB hF hS hZ (fun j => hres (hv j)) hsup (fun j => hres (hf j))
      (fun e j => by simpa only [(hinit e).1] using htr e j) i
    have hst : 0 ≤ s ∧ s < T := by
      rcases hcase with ⟨h',_⟩|⟨_,h'⟩ <;> constructor <;> linarith
    refine ⟨Metric.ball p.1 (w/2),Icc (d+s) (d+T),Metric.isOpen_ball.uniqueDiffOn,
      uniqueDiffOn_Icc (by linarith [hst.2]),
      (Metric.ball_subset_ball (by linarith : w/2 ≤ 3*w)).trans hsub,
      Icc_subset_Icc (by linarith [hst.1]) hdb,
      ⟨Metric.mem_ball_self (by positivity),hp'⟩,⟨?_,hq'⟩,hstep.1,
      hstep.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · rw [Metric.mem_ball,dist_comm]
      have hdist : dist p.1 q.1 ≤ ρ/4 := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hd
      linarith
    change C*(w⁻¹)^4*(V + if s = 0 then Z else 0) ≤ C*(ρ⁻¹)^4*(V+Z)
    have hz' : (if s = 0 then Z else 0) ≤ Z := by split <;> simp [hZ]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hz')
      (show 0 ≤ C*(ρ⁻¹)^4 by positivity))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (inv_anti₀ hρ hw) 4)
        hC.le) (by positivity)
  have hη : ρ/4 ∈ Ioc (0:ℝ) 1 := ⟨by positivity,by linarith [hr.2.trans (min_le_left _ _)]⟩
  have hgl := glue_estimate hW Metric.isOpen_ball.uniqueDiffOn hI (uniqueDiffOn_Icc hcb)
    (Metric.ball_subset_ball (by linarith : r ≤ R)) (Icc_subset_Icc_left hac)
    (hv i).1 ha ha1 hη hE hcov
  rw [show 14*E/(ρ/4)^2 = 224*C*(ρ⁻¹)^6*(V+Z) by unfold E; field_simp; ring] at hgl
  exact hgl

theorem choose_scales {C δ : ℝ} (n : ℕ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ k : ℕ, ∃ L : ℝ, 0 < L ∧ ∀ d ∈ Ioc (0:ℝ) 1,
      ∃ ρ ∈ Ioc 0 δ, 6*ρ ≤ d ∧ ∃ ε ∈ Ioc 0 ρ,
      ∀ B F S Z : ℝ, 0 ≤ B → 0 ≤ F → 0 ≤ S → 0 ≤ Z →
      C*(ρ⁻¹)^6*(2*B*ε + 4*S/ε^n + F + Z) ≤
        B/(2*2^k) + L*(F+S+Z)/d^k := by
  let k := 6 + 6*n
  let γ := min δ (1/6)
  let β := 1/(4*2^k*(C+1))
  have hγ : 0 < γ := by unfold γ; positivity
  have hγ1 : γ ≤ 1/6 := min_le_right _ _
  have hβ : 0 < β := by unfold β; positivity
  have hp : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hβ1 : β ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*2^k*(C+1))).mpr
    nlinarith
  let A := 4/β^n+1
  have hA : 0 < A := by unfold A; positivity
  refine ⟨k,(C+1)*A/γ^k,by positivity,?_⟩
  intro d hd
  have hd0 := hd.1
  let ρ := γ*d
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ ≤ γ := mul_le_of_le_one_right hγ.le hd.2
  have hρ1 : ρ ≤ 1 := by linarith
  have h6 : ρ^6 ≤ ρ := by
    simpa using pow_le_pow_of_le_one hρ.le hρ1 (by decide : 1 ≤ 6)
  refine ⟨ρ,⟨hρ,hρ'.trans (min_le_left _ _)⟩,?_,β*ρ^6,
    ⟨by positivity,(mul_le_of_le_one_left (by positivity) hβ1).trans h6⟩,?_⟩
  · unfold ρ
    nlinarith
  intro B F S Z hB hF hS hZ
  have hb : C*(ρ⁻¹)^6*(2*B*(β*ρ^6)) ≤ B/(2*2^k) := by
    have h : C*(ρ⁻¹)^6*(2*B*(β*ρ^6)) = C*B/(2*2^k*(C+1)) := by
      unfold β
      field_simp
      ring
    rw [h,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hB (by positivity : 0 ≤ (2:ℝ)^k)]
  have he : C*(ρ⁻¹)^6*(4*S/(β*ρ^6)^n + F + Z) =
      C*(4/β^n*S + (F+Z)*(ρ^6)^n)/ρ^k := by
    rw [show ρ^k = ρ^6*(ρ^6)^n by unfold k; rw [pow_add,pow_mul],mul_pow]
    field_simp
    ring
  have hh : 4/β^n*S + (F+Z)*(ρ^6)^n ≤ A*(F+S+Z) := by
    apply (add_le_add le_rfl (mul_le_of_le_one_right (add_nonneg hF hZ)
      (pow_le_one₀ (by positivity) (h6.trans hρ1)))).trans
    unfold A
    nlinarith [mul_nonneg (show 0 ≤ 4/β^n by positivity) (add_nonneg hF hZ)]
  rw [add_assoc (2*B*_),add_assoc (2*B*_),mul_add]
  apply add_le_add hb
  rw [he]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (show C ≤ C+1 by linarith) hh (by positivity) (by positivity))
    (pow_nonneg hρ.le k)).trans_eq ?_
  unfold ρ
  rw [mul_pow]
  ring

/-- The base order of the cylinder estimate, including systems and the time top. -/
theorem cylinder_base (N : Manifold) (V : Type) [RCLike V] (m : ℕ) (α l L H T₀ : ℝ)
    (ha : 0 < α) (ha1 : α < 1) (hl : 0 < l) (hlL : l ≤ L) (hH : 0 ≤ H) (ht₀ : 0 < T₀) :
    ∃ C : ℝ, ∃ n : ℕ, 0 < C ∧
    ∀ (x : X N) (r R a b c δ : ℝ), 0 < r → δ ∈ Ioc 0 1 → r + δ ≤ R →
    a ≤ c → c < b → b - a ≤ T₀ → (c = a ∨ a + δ^2 ≤ c) →
    let D := Metric.ball x R
    let U := Metric.ball x r
    let I := Icc a b
    let J := Icc c b
    ∀ A : Coeff N V m, bounds D I 0 α l L H A →
    ∀ v f : Unknown N V m, solves (M := N) D I A v f →
    ∀ F S Z : ℝ, 0 ≤ F → 0 ≤ S → 0 ≤ Z →
    (∀ i, controlled (M := N) D I 0 α F (f i)) →
    (∀ i, Regular (M := N) D I 2 (v i) ∧ localNorm (M := N) D I 2 α (v i) < ⊤ ∧
      supCost (M := N) (D ×ˢ I) (v i) ≤ ENNReal.ofReal S) →
    (c = a → ∀ i, controlled (M := N) D I 2 α Z (fun p => v i (p.1,a))) →
    ∀ i, controlled (M := N) U J 2 α (C * (δ⁻¹)^n * (F + S + if c = a then Z else 0)) (v i) := by
  obtain ⟨C,d,n,hC,hd,hstep⟩ := cylinder_step N V m ha ha1 hl hlL ht₀ hH
  obtain ⟨k,Y,hY,hscale⟩ := choose_scales n (show 0 ≤ m*C by positivity) hd
  refine ⟨2*2^k*Y,k,by positivity,?_⟩
  intro x r R a b c δ _ hδ hR hac hcb ht hedge D U I J A hA v f heq F S Z
    hF hS hZ hf hv hz i
  let Z' := if c = a then Z else 0
  have hZ' : 0 ≤ Z' := by unfold Z'; split <;> positivity
  let start (t : ℝ) := if c = a then a else c-t^2
  let W (t : ℝ) := Metric.ball x (r+t)
  let P (t : ℝ) := Icc (start t) b
  have hstart (t) (ht' : t ∈ Ico 0 δ) : a ≤ start t ∧ start t ≤ c := by
    unfold start
    split
    · exact ⟨le_rfl,hac⟩
    · rename_i hn
      constructor
      · nlinarith [hedge.resolve_left hn,ht'.1,ht'.2]
      exact sub_le_self _ (sq_nonneg _)
  have hD : UniqueDiffOn ℝ D := Metric.isOpen_ball.uniqueDiffOn
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (hac.trans_lt hcb)
  have hW (t) : UniqueDiffOn ℝ (W t) := Metric.isOpen_ball.uniqueDiffOn
  have hP (t) (ht' : t ∈ Ico 0 δ) : UniqueDiffOn ℝ (P t) :=
    uniqueDiffOn_Icc ((hstart t ht').2.trans_lt hcb)
  have sw (t) (ht' : t ∈ Ico 0 δ) : W t ⊆ D :=
    Metric.ball_subset_ball (show r+t ≤ R by linarith [ht'.2])
  have sp (t) (ht' : t ∈ Ico 0 δ) : P t ⊆ I := Icc_subset_Icc_left (hstart t ht').1
  have restr (t) (ht' : t ∈ Ico 0 δ) {g : Fn N V} {j : ℕ} {B : ℝ}
      (hg : controlled (M := N) D I j α B g) : controlled (M := N) (W t) (P t) j α B g :=
    controlled_restrict hD (hW t) hI (hP t ht') (sw t ht') (sp t ht') hg (fun _ _ => rfl)
  let E (t) (j) := localNorm (M := N) (W t) (P t) 2 α (v j)
  let B (t) := ∑ j, (E t j).toReal
  have hB (t) : 0 ≤ B t := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hres (t) (ht' : t ∈ Ico 0 δ) (j) :
      Regular (M := N) (W t) (P t) 2 (v j) ∧
      E t j ≤ localNorm (M := N) D I 2 α (v j) := by
    obtain ⟨h1,h2⟩ := restrict_jets hD (hW t) hI (hP t ht') (sw t ht') (sp t ht')
      (hv j).1 (w := v j) (fun _ _ => rfl)
    exact ⟨h1,restrict_norm (sw t ht') (sp t ht') h2⟩
  have hctrl (t) (ht' : t ∈ Ico 0 δ) (j) :
      controlled (M := N) (W t) (P t) 2 α (B t) (v j) := by
    have hfin := (hres t ht' j).2.trans_lt (hv j).2.1
    refine ⟨(hres t ht' j).1,(ENNReal.le_ofReal_iff_toReal_le hfin.ne (hB t)).mpr ?_⟩
    change (E t j).toReal ≤ B t
    exact Finset.single_le_sum (f := fun j => (E t j).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)
  have hub (t) (ht' : t ∈ Ico 0 δ) :
      B t ≤ ∑ j, (localNorm (M := N) D I 2 α (v j)).toReal :=
    Finset.sum_le_sum fun j _ => ENNReal.toReal_mono (hv j).2.1.ne (hres t ht' j).2
  have recStep (t : ℝ) (ht' : t ∈ Ico 0 δ) (s : ℝ) (hs : s ∈ Ioo t δ) :
      B t ≤ B s / (2*2^k) + Y*(F+S+Z')/(s-t)^k := by
    have hs' : s ∈ Ico 0 δ := ⟨ht'.1.trans hs.1.le,hs.2⟩
    have hgap : s-t ∈ Ioc (0:ℝ) 1 :=
      ⟨sub_pos.mpr hs.1,by linarith [ht'.1,hs.2,hδ.2]⟩
    obtain ⟨ρ,hr,hρ,ε,hε,hcost⟩ := hscale _ hgap
    have hρ0 := hr.1
    have he : start t = start s ∧ c = a ∨ start s + ρ^2 ≤ start t ∧ start s < start t := by
      by_cases hca : c = a
      · exact Or.inl ⟨by simp [start,hca],hca⟩
      right
      simp only [start,if_neg hca]
      have hle : ρ^2 ≤ (s-t)^2 := pow_le_pow_left₀ hρ0.le (by linarith) _
      constructor <;> nlinarith [ht'.1,hs.1,sq_pos_of_pos hρ0]
    have has : start s ≤ start t := he.elim (fun h => h.1.ge) (fun h => h.2.le)
    have htt : b-start s ≤ T₀ := by linarith [(hstart s hs').1]
    have hA' := bounds_restrict hD (hW s) hI (hP s hs') (sw s hs') (sp s hs') hA
    have eq' := solves_restrict (hP s hs') (sw s hs') (sp s hs') (fun j => (hv j).1) heq
    have hsup (j) : supCost (M := N) (W s ×ˢ P s) (v j) ≤ ENNReal.ofReal S := by
      refine iSup_le fun p => iSup_le fun hp => le_trans ?_ (hv j).2.2
      exact le_iSup_of_le p (le_iSup_of_le (prod_mono (sw s hs') (sp s hs') hp) le_rfl)
    have htr (h : start t = start s) (j) :
        controlled (M := N) (W s) (P s) 2 α Z' (fun p => v j (p.1,start s)) := by
      have hca := (he.resolve_right (fun hh => hh.2.ne h.symm)).2
      simpa only [Z',start,hca,if_true] using restr s hs' (hz hca j)
    have h := hstep ρ hr ε hε x (r+t) (r+s) (start s) b (start t) (by linarith)
      has ((hstart t ht').2.trans_lt hcb) htt (he.imp And.left And.left)
      A hA' v f eq' (B s) F S Z' (hB s) hF hS hZ' (hctrl s hs') hsup
      (fun j => restr s hs' (hf j)) htr
    let X := C*(ρ⁻¹)^6*(2*B s*ε+4*S/ε^n+F+Z')
    have hX : 0 ≤ X := by have := hB s; have := hε.1; unfold X; positivity
    have hj (j) : (E t j).toReal ≤ X := by
      have hy := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h j).2
      rw [ENNReal.toReal_ofReal hX] at hy
      exact hy
    apply (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold X
    rw [← mul_assoc,← mul_assoc]
    exact hcost _ _ _ _ (hB s) hF hS hZ'
  have hfinal := nested_estimate B k hδ.1 (by positivity)
    (Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)) hub recStep
  have hv0 := hctrl 0 ⟨le_rfl,hδ.1⟩ i
  have e0 : start 0 = c := by by_cases h : c = a <;> simp [start,h]
  have e1 : W 0 = U := by simp [W,U]
  have e2 : P 0 = J := by simp [P,J,e0]
  rw [e1,e2] at hv0
  refine ⟨hv0.1,hv0.2.trans (ENNReal.ofReal_le_ofReal (hfinal.trans_eq ?_))⟩
  unfold Z'
  ring

end Cylinders

/-- Interior Schauder estimates through the upper time edge, with initial
data charged only when the smaller cylinder reaches the initial slice. -/
theorem local_schauder : cylinderEstimate :=
  higher_of_base cylinder_base

/-- Closed-manifold estimate before the maximum principle removes the supremum term. -/
theorem closed_schauder : slabEstimate :=
  slab_of_cylinder local_schauder

end IndexGeometry.GEO12.Localization
