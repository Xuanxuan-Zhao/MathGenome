import Batteries.Tactic.OpenPrivate
import Mathlib.ModelTheory.Algebra.Ring.Definability
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Strata
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_DimensionRules
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_FaultCharts
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

namespace JointGeometry.GEO13

open Set Filter Asymptotics
open scoped Topology
open Specs.JointGeometry.GEO13_FaultCharts

noncomputable section

local notation "Coords" => fun n : ℕ => Fin n → ℝ
local notation "Euc" => fun n : ℕ => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

private def euclideanDerivative (e : Coords n → Coords n) (x : Coords n) :
    Euc n →L[ℝ] Euc n :=
  (toEuclidean n).toContinuousLinearMap.comp
    ((fderiv ℝ e x).comp (toEuclidean n).symm.toContinuousLinearMap)

private theorem inverse_euclideanDerivative
    (e : OpenPartialHomeomorph (Coords n) (Coords n)) {x : Coords n}
    (hx : x ∈ e.source) (he : DifferentiableAt ℝ e x)
    (hi : DifferentiableAt ℝ e.symm (e x)) (v : Euc n) :
    euclideanDerivative e.symm (e x) (euclideanDerivative e x v) = v := by
  have hev : (e.symm : Coords n → Coords n) ∘ e =ᶠ[𝓝 x] id := e.eventually_left_inverse hx
  have h := (hi.hasFDerivAt.comp x he.hasFDerivAt).congr_of_eventuallyEq hev.symm
  have h' := h.unique (hasFDerivAt_id x)
  have h'' := congrArg (fun A : Coords n →L[ℝ] Coords n => A ((toEuclidean n).symm v)) h'
  let J := toEuclidean n
  change J (fderiv ℝ e.symm (e x) (J.symm (J (fderiv ℝ e x (J.symm v))))) = v
  rw [J.symm_apply_apply]
  change fderiv ℝ e.symm (e x) (fderiv ℝ e x (J.symm v)) = J.symm v at h''
  rw [h'', J.apply_symm_apply]

private theorem tangent_map_le
    (e : OpenPartialHomeomorph (Coords n) (Coords n)) {S : Set (Coords n)} {x : Coords n}
    (hx : x ∈ e.source) (he : DifferentiableAt ℝ e x) :
    (embeddedTangentSpace S x).map (euclideanDerivative e x).toLinearMap ≤
      embeddedTangentSpace (e '' (S ∩ e.source)) (e x) := by
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro v ⟨c, hc, hS, hd⟩
  apply Submodule.subset_span
  refine ⟨e ∘ c, by simp [hc], ?_, ?_⟩
  · have hW := hd.continuousAt.eventually_mem (e.open_source.mem_nhds (hc.symm ▸ hx))
    filter_upwards [hW, hS] with t hw hs
    exact ⟨c t, ⟨hs, hw⟩, rfl⟩
  · have h := he.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hc.symm
    change HasDerivAt (e ∘ c) ((toEuclidean n).symm
      (toEuclidean n (fderiv ℝ e x ((toEuclidean n).symm v)))) 0
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact h

private theorem symm_image_restrict
    (e : OpenPartialHomeomorph (Coords n) (Coords n)) (S : Set (Coords n)) :
    e.symm '' ((e '' (S ∩ e.source)) ∩ e.target) = S ∩ e.source := by
  ext x
  constructor
  · rintro ⟨z, ⟨⟨a, ha, rfl⟩, _⟩, rfl⟩
    rwa [e.left_inv ha.2]
  · intro hx
    exact ⟨e x, ⟨⟨x, hx, rfl⟩, e.map_source hx.2⟩, e.left_inv hx.2⟩

private theorem tangent_inter_open {S W : Set (Coords n)} {x : Coords n}
    (hW : IsOpen W) (hx : x ∈ W) :
    embeddedTangentSpace (S ∩ W) x = embeddedTangentSpace S x := by
  unfold embeddedTangentSpace Specs.JointGeometry.GEO13_Strata.embeddedTangentSpace
  congr 1
  ext v
  constructor
  · rintro ⟨c, hc, h, hd⟩
    exact ⟨c, hc, h.mono fun _ ht => ht.1, hd⟩
  · rintro ⟨c, hc, h, hd⟩
    exact ⟨c, hc, h.and (hd.continuousAt.eventually_mem (hW.mem_nhds (hc.symm ▸ hx))), hd⟩

private theorem tangent_symm_map_le
    (e : OpenPartialHomeomorph (Coords n) (Coords n)) {S : Set (Coords n)} {x : Coords n}
    (hx : x ∈ e.source) (hi : DifferentiableAt ℝ e.symm (e x)) :
    (embeddedTangentSpace (e '' (S ∩ e.source)) (e x)).map
      (euclideanDerivative e.symm (e x)).toLinearMap ≤ embeddedTangentSpace S x := by
  have h := tangent_map_le e.symm (S := e '' (S ∩ e.source)) (e.map_source hx) hi
  change _ ≤ embeddedTangentSpace (e.symm '' ((e '' (S ∩ e.source)) ∩ e.target))
    (e.symm (e x)) at h
  rwa [symm_image_restrict, e.left_inv hx, tangent_inter_open e.open_source hx] at h

private theorem tendsto_apply_operator {α : Type*} {l : Filter α}
    {A : α → Euc n →L[ℝ] Euc n} {B : Euc n →L[ℝ] Euc n}
    {v : α → Euc n} {w : Euc n}
    (hA : Tendsto A l (𝓝 B)) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun k => A k (v k)) l (𝓝 (B w)) :=
  ((continuous_fst.clm_apply continuous_snd).continuousAt
    (x := (B, w))).tendsto.comp (hA.prodMk_nhds hv)

private theorem projection_limit_range {A : ℕ → Submodule ℝ (Euc n)}
    {P : Euc n →L[ℝ] Euc n}
    (h : Tendsto (fun k => (A k).starProjection) atTop (𝓝 P)) :
    P = (LinearMap.range P.toLinearMap).starProjection := by
  have hs : P.toLinearMap.IsSymmetricProjection := by
    constructor
    · change P.toLinearMap * P.toLinearMap = P.toLinearMap
      apply LinearMap.ext
      intro v
      change P (P v) = P v
      exact tendsto_nhds_unique
        (tendsto_apply_operator h (tendsto_apply_operator h tendsto_const_nhds))
        ((tendsto_apply_operator h tendsto_const_nhds).congr fun k => by
          change (A k).starProjection v = (A k).starProjection ((A k).starProjection v)
          exact ((A k).starProjection_eq_self_iff.mpr (by simp)).symm)
    · intro u v
      have h₁ := (continuous_const (y := u)).inner (𝕜 := ℝ) (continuous_id : Continuous fun w : Euc n => w)
      have h₂ := (continuous_id : Continuous fun w : Euc n => w).inner (𝕜 := ℝ) (continuous_const (y := v))
      exact tendsto_nhds_unique
        ((h₂.continuousAt (x := P u)).tendsto.comp (tendsto_apply_operator h tendsto_const_nhds))
        (((h₁.continuousAt (x := P v)).tendsto.comp (tendsto_apply_operator h tendsto_const_nhds)).congr
          fun k => ((A k).starProjection_isSymmetric u v).symm)
  obtain ⟨_, heq⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hs
  exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun heq v

private theorem projection_subseq (A : ℕ → Submodule ℝ (Euc n)) :
    ∃ (L : Submodule ℝ (Euc n)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => (A (φ k)).starProjection) atTop (𝓝 L.starProjection) := by
  obtain ⟨P, -, φ, hφ, hP⟩ :=
    (isCompact_closedBall (0 : Euc n →L[ℝ] Euc n) 1).tendsto_subseq
      (x := fun k => (A k).starProjection) (fun k => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          simpa only [one_mul] using (A k).norm_starProjection_apply_le v)
  change Tendsto (fun k => (A (φ k)).starProjection) atTop (𝓝 P) at hP
  refine ⟨LinearMap.range P.toLinearMap, φ, hφ, ?_⟩
  exact (projection_limit_range hP) ▸ hP

private theorem continuous_euclideanDerivative_at
    {f : Coords n → Coords n} {x : Coords n} (h : ContDiffAt ℝ 1 f x) :
    ContinuousAt (euclideanDerivative f) x :=
  continuousAt_const.clm_comp ((h.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const)

private theorem limit_mem_of_mem {A : ℕ → Submodule ℝ (Euc n)} {L : Submodule ℝ (Euc n)}
    {v : ℕ → Euc n} {w : Euc n}
    (hp : Tendsto (fun k => (A k).starProjection) atTop (𝓝 L.starProjection))
    (hv : Tendsto v atTop (𝓝 w)) (hm : ∀ k, v k ∈ A k) : w ∈ L := by
  apply L.starProjection_eq_self_iff.mp
  exact tendsto_nhds_unique
    ((tendsto_apply_operator hp hv).congr fun k => (A k).starProjection_eq_self_iff.mpr (hm k))
    hv

private theorem projection_limits_transport
    (e : OpenPartialHomeomorph (Coords n) (Coords n)) {S : Set (Coords n)}
    {x : ℕ → Coords n} {y : Coords n} (hy : y ∈ e.source)
    (he : ContDiffOn ℝ 1 e e.source) (hi : ContDiffOn ℝ 1 e.symm e.target)
    (hx : ∀ k, x k ∈ e.source) (hxy : Tendsto x atTop (𝓝 y))
    {L M : Submodule ℝ (Euc n)}
    (hL : Tendsto (fun k => tangentProjection S (x k)) atTop (𝓝 L.starProjection))
    (hM : Tendsto (fun k => tangentProjection (e '' (S ∩ e.source)) (e (x k)))
      atTop (𝓝 M.starProjection)) (v : Euc n) :
    euclideanDerivative e y v ∈ M ↔ v ∈ L := by
  let A k := embeddedTangentSpace S (x k)
  let B k := embeddedTangentSpace (e '' (S ∩ e.source)) (e (x k))
  have heAt {a} (ha : a ∈ e.source) : ContDiffAt ℝ 1 e a :=
    he.contDiffAt (e.open_source.mem_nhds ha)
  have hiAt {a} (ha : a ∈ e.target) : ContDiffAt ℝ 1 e.symm a :=
    hi.contDiffAt (e.open_target.mem_nhds ha)
  have hd := (continuous_euclideanDerivative_at (heAt hy)).tendsto.comp hxy
  have hdi := (continuous_euclideanDerivative_at (hiAt (e.map_source hy))).tendsto.comp
    ((e.continuousAt hy).tendsto.comp hxy)
  constructor
  · intro hv
    have hw := tendsto_apply_operator hdi (tendsto_apply_operator hM (tendsto_const_nhds
      (x := euclideanDerivative e y v)))
    rw [M.starProjection_eq_self_iff.mpr hv,
      inverse_euclideanDerivative e hy ((heAt hy).differentiableAt one_ne_zero)
        ((hiAt (e.map_source hy)).differentiableAt one_ne_zero)] at hw
    apply limit_mem_of_mem (A := A) hL hw
    intro k
    apply tangent_symm_map_le e (hx k)
      ((hiAt (e.map_source (hx k))).differentiableAt one_ne_zero)
    exact Submodule.mem_map_of_mem (by simp : (B k).starProjection _ ∈ B k)
  · intro hv
    have hw := tendsto_apply_operator hd (tendsto_apply_operator hL (tendsto_const_nhds (x := v)))
    rw [L.starProjection_eq_self_iff.mpr hv] at hw
    apply limit_mem_of_mem (A := B) hM hw
    intro k
    apply tangent_map_le e (hx k) ((heAt (hx k)).differentiableAt one_ne_zero)
    exact Submodule.mem_map_of_mem (by simp : (A k).starProjection _ ∈ A k)

private def unitDirection (v : Euc n) : Euc n := ‖v‖⁻¹ • v

private theorem norm_unitDirection {v : Euc n} (hv : v ≠ 0) :
    ‖unitDirection v‖ = 1 := by
  rw [unitDirection, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private theorem continuousAt_unitDirection {v : Euc n} (hv : v ≠ 0) :
    ContinuousAt unitDirection v :=
  (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hv)).smul continuousAt_id

private theorem unitDirection_pos_smul (r : ℝ) (hr : 0 < r) (v : Euc n) :
    unitDirection (r • v) = unitDirection v := by
  rw [unitDirection, unitDirection, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_inv,
    smul_smul, mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

private theorem tendsto_scaled_remainder {α : Type*} {l : Filter α}
    {r d : α → Euc n} (h : r =o[l] d) :
    Tendsto (fun k => ‖d k‖⁻¹ • r k) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  convert h.norm_norm.tendsto_div_nhds_zero using 1
  ext k
  simp [norm_smul, div_eq_mul_inv, mul_comm]

private theorem secant_transport
    (e : OpenPartialHomeomorph (Coords n) (Coords n)) {y : Coords n}
    (hy : y ∈ e.source) (he : ContDiffOn ℝ 1 e e.source)
    (hi : ContDiffOn ℝ 1 e.symm e.target)
    {x z : ℕ → Coords n} (hxz : ∀ k, x k ≠ z k)
    (hx : Tendsto x atTop (𝓝 y)) (hz : Tendsto z atTop (𝓝 y))
    {u : Euc n} (hu : Tendsto (fun k => secantDirection (x k) (z k)) atTop (𝓝 u)) :
    Tendsto (fun k => secantDirection (e (x k)) (e (z k))) atTop
      (𝓝 (unitDirection (euclideanDerivative e y u))) := by
  let J := toEuclidean n
  let D := euclideanDerivative e y
  let d k := J (x k - z k)
  let d' k := J (e (x k) - e (z k))
  have heAt := he.contDiffAt (e.open_source.mem_nhds hy)
  have hiAt := hi.contDiffAt (e.open_target.mem_nhds (e.map_source hy))
  have hstrict : HasStrictFDerivAt (fun w => J (e (J.symm w))) D (J y) := by
    have h := heAt.hasStrictFDerivAt one_ne_zero
    have hJ := J.toContinuousLinearMap.hasStrictFDerivAt (x := e y)
    have hJi := J.symm.toContinuousLinearMap.hasStrictFDerivAt (x := J y)
    have h' := (hJ.comp y h).comp (J y) (by simpa only [ContinuousLinearEquiv.coe_coe,
      J.symm_apply_apply] using hJi)
    change HasStrictFDerivAt _ (J.toContinuousLinearMap.comp
      ((fderiv ℝ e y).comp J.symm.toContinuousLinearMap)) _
    rw [← ContinuousLinearMap.comp_assoc]
    exact h'
  have hxy := J.continuous.continuousAt.tendsto.comp hx
  have hzy := J.continuous.continuousAt.tendsto.comp hz
  have hrem : (fun k => d' k - D (d k)) =o[atTop] d := by
    have hr := hstrict.isLittleO.comp_tendsto (hxy.prodMk_nhds hzy)
    change (fun k => J (e (J.symm (J (x k)))) - J (e (J.symm (J (z k)))) -
      D (J (x k) - J (z k))) =o[atTop] (fun k => J (x k) - J (z k)) at hr
    simpa only [d, d', map_sub, J.symm_apply_apply] using hr
  have hsum := (tendsto_scaled_remainder hrem).add
    (D.continuous.continuousAt.tendsto.comp hu)
  have hscaled : Tendsto (fun k => ‖d k‖⁻¹ • d' k) atTop (𝓝 (D u)) := by
    rw [zero_add] at hsum
    refine hsum.congr fun k => ?_
    change ‖d k‖⁻¹ • (d' k - D (d k)) + D (‖d k‖⁻¹ • d k) = ‖d k‖⁻¹ • d' k
    rw [map_smul, ← smul_add, sub_add_cancel]
  have hdn k : d k ≠ 0 := fun h => hxz k (sub_eq_zero.mp (J.injective (by rwa [map_zero])))
  have hun : ‖u‖ = 1 :=
    tendsto_nhds_unique hu.norm (tendsto_const_nhds.congr fun k => (norm_unitDirection (hdn k)).symm)
  have hDu : D u ≠ 0 := by
    intro h
    have hiD := inverse_euclideanDerivative e hy (heAt.differentiableAt one_ne_zero)
      (hiAt.differentiableAt one_ne_zero) u
    change euclideanDerivative e.symm (e y) (D u) = u at hiD
    rw [h, map_zero] at hiD
    simp [← hiD] at hun
  refine ((continuousAt_unitDirection hDu).tendsto.comp hscaled).congr fun k => ?_
  exact unitDirection_pos_smul _ (inv_pos.mpr (norm_pos_iff.mpr (hdn k))) (d' k)

private theorem sequence_tail_in_open {α : Type*} [TopologicalSpace α]
    {x : ℕ → α} {y : α} {W : Set α} (h : Tendsto x atTop (𝓝 y))
    (hW : IsOpen W) (hy : y ∈ W) :
    ∃ N : ℕ, ∀ k ≥ N, x k ∈ W :=
  eventually_atTop.mp (h.eventually (hW.eventually_mem hy))

set_option maxHeartbeats 1200000 in
private theorem faults_transport_forward
    (e : OpenPartialHomeomorph (Coords n) (Coords n)) {S T : Set (Coords n)}
    {y : Coords n} (hy : y ∈ e.source) (hST : Disjoint S T)
    (he : ContDiffOn ℝ 1 e e.source) (hi : ContDiffOn ℝ 1 e.symm e.target) :
    let S' := e '' (S ∩ e.source)
    let T' := e '' (T ∩ e.source)
    (WhitneyAFault S T y → WhitneyAFault S' T' (e y)) ∧
    (WhitneyBFault S T y → WhitneyBFault S' T' (e y)) := by
  dsimp only
  let S' := e '' (S ∩ e.source)
  let T' := e '' (T ∩ e.source)
  let D := euclideanDerivative e y
  have ht (hyT : y ∈ T) : e y ∈ T' := ⟨y, ⟨hyT, hy⟩, rfl⟩
  constructor
  · rintro ⟨hyT, x, L, hx, hp, hbad⟩
    obtain ⟨N, hN⟩ := sequence_tail_in_open hx e.open_source hy
    let a k := (x (k + N)).val
    have ha k : a k ∈ e.source := hN _ (Nat.le_add_left _ _)
    obtain ⟨M, φ, hφ, hM⟩ := projection_subseq (fun k => embeddedTangentSpace S' (e (a k)))
    have hsub := (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
    have hxy : Tendsto (a ∘ φ) atTop (𝓝 y) := hx.comp hsub
    have hxP : Tendsto (fun k => tangentProjection S (a (φ k))) atTop (𝓝 L.starProjection) :=
      hp.comp hsub
    have hmem := projection_limits_transport e hy he hi (fun k => ha (φ k)) hxy hxP hM
    refine ⟨ht hyT, (fun k => ⟨e (a (φ k)), ⟨a (φ k), ⟨(x _).property, ha _⟩, rfl⟩⟩),
      M, (e.continuousAt hy).tendsto.comp hxy, hM, ?_⟩
    intro hgood
    apply hbad
    intro v hv
    apply (hmem v).mp
    apply hgood
    exact tangent_map_le e hy ((he.contDiffAt (e.open_source.mem_nhds hy)).differentiableAt
      one_ne_zero) (Submodule.mem_map_of_mem hv)
  · rintro ⟨hyT, x, z, L, u, hx, hz, hp, hbad⟩
    obtain ⟨Nx, hNx⟩ := sequence_tail_in_open hx e.open_source hy
    obtain ⟨Nz, hNz⟩ := sequence_tail_in_open hz e.open_source hy
    let N := max Nx Nz
    let a k := (x (k + N)).val
    let b k := (z (k + N)).val
    have ha k : a k ∈ e.source :=
      hNx _ ((le_max_left Nx Nz).trans (Nat.le_add_left _ _))
    have hb k : b k ∈ e.source :=
      hNz _ ((le_max_right Nx Nz).trans (Nat.le_add_left _ _))
    obtain ⟨M, φ, hφ, hM⟩ := projection_subseq (fun k => embeddedTangentSpace S' (e (a k)))
    have hsub := (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
    have hxy : Tendsto (a ∘ φ) atTop (𝓝 y) := hx.comp hsub
    have hzy : Tendsto (b ∘ φ) atTop (𝓝 y) := hz.comp hsub
    have hxP : Tendsto (fun k => tangentProjection S (a (φ k))) atTop (𝓝 L.starProjection) :=
      ((continuous_fst.continuousAt (x := (L.starProjection, u))).tendsto.comp hp).comp hsub
    have hu : Tendsto (fun k => secantDirection (a (φ k)) (b (φ k))) atTop (𝓝 u) :=
      ((continuous_snd.continuousAt (x := (L.starProjection, u))).tendsto.comp hp).comp hsub
    have hmem := projection_limits_transport e hy he hi (fun k => ha (φ k)) hxy hxP hM
    have hn k : a (φ k) ≠ b (φ k) := by
      intro hab
      have hzT : b (φ k) ∈ T := (z _).property
      rw [← hab] at hzT
      exact Set.disjoint_left.mp hST (x _).property hzT
    refine ⟨ht hyT, (fun k => ⟨e (a (φ k)), ⟨a (φ k), ⟨(x _).property, ha _⟩, rfl⟩⟩),
      (fun k => ⟨e (b (φ k)), ⟨b (φ k), ⟨(z _).property, hb _⟩, rfl⟩⟩), M,
      unitDirection (D u), (e.continuousAt hy).tendsto.comp hxy,
      (e.continuousAt hy).tendsto.comp hzy,
      hM.prodMk_nhds (secant_transport e hy he hi hn hxy hzy hu), ?_⟩
    intro hw
    apply hbad
    apply (hmem u).mp
    have hDu : D u ≠ 0 := fun h => hbad (by
      have hiD := inverse_euclideanDerivative e hy
        ((he.contDiffAt (e.open_source.mem_nhds hy)).differentiableAt one_ne_zero)
        ((hi.contDiffAt (e.open_target.mem_nhds (e.map_source hy))).differentiableAt one_ne_zero) u
      change euclideanDerivative e.symm (e y) (D u) = u at hiD
      rw [h, map_zero] at hiD
      rw [← hiD]
      exact L.zero_mem)
    simpa only [unitDirection, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hDu), one_smul]
      using M.smul_mem ‖D u‖ hw

private theorem aFault_inter_open {S T W : Set (Coords n)} {y : Coords n}
    (hW : IsOpen W) (hy : y ∈ W) :
    WhitneyAFault (S ∩ W) (T ∩ W) y → WhitneyAFault S T y := by
  rintro ⟨hyT, x, L, hx, hp, hf⟩
  refine ⟨hyT.1, (fun k => ⟨(x k).val, (x k).property.1⟩), L, hx, ?_, ?_⟩
  · refine hp.congr fun k => ?_
    change (embeddedTangentSpace (S ∩ W) (x k).val).starProjection =
      (embeddedTangentSpace S (x k).val).starProjection
    rw [tangent_inter_open hW (x k).property.2]
  · change ¬ embeddedTangentSpace (T ∩ W) y ≤ L at hf
    rwa [tangent_inter_open hW hy] at hf

private theorem bFault_inter_open {S T W : Set (Coords n)} {y : Coords n}
    (hW : IsOpen W) :
    WhitneyBFault (S ∩ W) (T ∩ W) y → WhitneyBFault S T y := by
  rintro ⟨hyT, x, z, L, u, hx, hz, hp, hf⟩
  refine ⟨hyT.1, (fun k => ⟨(x k).val, (x k).property.1⟩),
    (fun k => ⟨(z k).val, (z k).property.1⟩), L, u, hx, hz, ?_, hf⟩
  exact hp.congr fun k => congrArg (fun K => (K.starProjection,
    secantDirection (x k).val (z k).val)) (tangent_inter_open hW (x k).property.2)

/-- Both faults are preserved by local ambient coordinate changes of class C¹. -/
theorem whitneyFaults_invariant : whitneyFaultsInvarianceStatement := by
  intro n S T y e _ hy hST _ he hi
  let S' := e '' (S ∩ e.source)
  let T' := e '' (T ∩ e.source)
  have hST' : Disjoint S' T' := by
    rw [Set.disjoint_left]
    rintro w ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact Set.disjoint_left.mp hST ha.1 ((e.injOn hb.2 ha.2 hab) ▸ hb.1)
  have hf := faults_transport_forward e hy hST he hi
  have hb := faults_transport_forward e.symm (e.map_source hy) hST' hi he
  change (WhitneyAFault S' T' (e y) → WhitneyAFault (e.symm '' (S' ∩ e.target))
    (e.symm '' (T' ∩ e.target)) (e.symm (e y))) ∧
    (WhitneyBFault S' T' (e y) → WhitneyBFault (e.symm '' (S' ∩ e.target))
    (e.symm '' (T' ∩ e.target)) (e.symm (e y))) at hb
  dsimp only [S', T'] at hb
  rw [symm_image_restrict, symm_image_restrict, e.left_inv hy] at hb
  exact ⟨⟨hf.1, (aFault_inter_open e.open_source hy).comp hb.1⟩,
    ⟨hf.2, (bFault_inter_open e.open_source).comp hb.2⟩⟩


private def secantGraphAt (S : Set (Coords n)) (x : Coords n) :
    Set (Coords n × Euc n) :=
  {q | q.1 ∈ S ∧ q.1 ≠ x ∧ q.2 = secantDirection q.1 x}

private theorem tangent_unit_iff_secant_cluster {p d : ℕ} {S : Set (Coords n)}
    (hS : IsEmbeddedManifold p d S) {x : Coords n} (hx : x ∈ S) (v : Euc n) :
    (v ∈ embeddedTangentSpace S x ∧ ‖v‖ = 1) ↔ (x, v) ∈ closure (secantGraphAt S x) := by
  obtain ⟨hp, -, hchart⟩ := hS
  obtain ⟨e, U, f, W, hc⟩ := hchart x hx
  have ht := tangentSpace_of_localGraph hp hx hc
  obtain ⟨hU, hf, hW, hxW, hg⟩ := hc
  obtain ⟨hqU, hxGraph⟩ := (hg x hxW).mp hx
  let J := toEuclidean n
  let A := (ContinuousLinearMap.fst ℝ (Coords d) (Coords (n - d))).comp e.toContinuousLinearMap
  let a := A x
  let g (q : Coords d) := J (e.symm (q, f q))
  let B := J.toContinuousLinearMap.comp (e.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ (Coords d)).prod (fderiv ℝ f a)))
  have hgx : g a = J x := by
    change J (e.symm ((e x).1, f (e x).1)) = J x
    rw [← hxGraph, Prod.mk.eta, e.symm_apply_apply]
  have hfd := (hf.differentiableOn (by exact_mod_cast hp.ne') a hqU).differentiableAt
    (hU.mem_nhds hqU)
  have hgd : HasFDerivAt g B a :=
    J.hasFDerivAt.comp _ (e.symm.hasFDerivAt.comp a ((hasFDerivAt_id a).prodMk hfd.hasFDerivAt))
  have htan : embeddedTangentSpace S x = B.range := ht
  constructor
  · rintro ⟨hv, hnorm⟩
    rw [htan] at hv
    obtain ⟨b, hb⟩ := hv
    let c (t : ℝ) := g (a + t • b)
    have hline : HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add a
    have hd : HasDerivAt c v 0 := by
      rw [← hb]
      exact hgd.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hc0 : c 0 = J x := by simp [c, hgx]
    let t (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
    have htpos k : 0 < t k := by dsimp [t]; positivity
    have htt : Tendsto t atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hh := hd.hasFDerivAt.isLittleO.comp_tendsto htt
    have hr : (fun k => c (t k) - J x - t k • v) =o[atTop] t := by
      simpa [Function.comp_def, hc0, ContinuousLinearMap.smulRight_apply] using hh
    have hscale : Tendsto (fun k => (t k)⁻¹ • (c (t k) - J x)) atTop (𝓝 v) := by
      have hzero : Tendsto (fun k => (t k)⁻¹ • (c (t k) - J x - t k • v)) atTop (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        convert hr.norm_norm.tendsto_div_nhds_zero using 1
        ext k
        simp [norm_smul, Real.norm_eq_abs, abs_of_pos (htpos k), div_eq_mul_inv, mul_comm]
      refine (zero_add v ▸ hzero.add tendsto_const_nhds).congr fun k => ?_
      rw [smul_sub, smul_smul, inv_mul_cancel₀ (htpos k).ne', one_smul, sub_add_cancel]
    have hv0 : v ≠ 0 := fun h => by simp [h] at hnorm
    have hsec : Tendsto (fun k => unitDirection (c (t k) - J x)) atTop (𝓝 v) := by
      have hlim := (continuousAt_unitDirection hv0).tendsto.comp hscale
      have hv' : unitDirection v = v := by simp [unitDirection, hnorm]
      rw [hv'] at hlim
      exact hlim.congr fun k => unitDirection_pos_smul _ (inv_pos.mpr (htpos k)) _
    let z k := J.symm (c (t k))
    have hzt : Tendsto z atTop (𝓝 x) := by
      have hz := J.symm.continuous.continuousAt.tendsto.comp (hd.continuousAt.tendsto.comp htt)
      change Tendsto z atTop (𝓝 (J.symm (c 0))) at hz
      rwa [hc0, J.symm_apply_apply] at hz
    have hneq : ∀ᶠ k in atTop, z k ≠ x := by
      filter_upwards [hscale.eventually (isOpen_compl_singleton.eventually_mem
        (show v ∈ ({0} : Set (Euc n))ᶜ from hv0))] with k hk
      intro h
      have h' := congrArg J h
      change J (J.symm (c (t k))) = J x at h'
      rw [J.apply_symm_apply] at h'
      exact hk (by simp [h'])
    have haU : a ∈ U := hqU
    have hq : ∀ᶠ k in atTop, a + t k • b ∈ U :=
      (hline.continuousAt.tendsto.comp htt).eventually (by simpa only [zero_smul, add_zero] using hU.eventually_mem haU)
    have hmem : ∀ᶠ k in atTop, (z k, unitDirection (c (t k) - J x)) ∈ secantGraphAt S x := by
      filter_upwards [hq, hneq, hzt.eventually (hW.eventually_mem hxW)] with k hk hn hw
      refine ⟨(hg _ hw).mpr ?_, hn, ?_⟩
      · have hval : e (z k) = (a + t k • b, f (a + t k • b)) := by
          change e (J.symm (J (e.symm _))) = _
          rw [J.symm_apply_apply, e.apply_symm_apply]
        rw [hval]
        exact ⟨hk, rfl⟩
      · change unitDirection (c (t k) - J x) = unitDirection (J (z k - x))
        rw [map_sub, J.apply_symm_apply]
    exact mem_closure_of_tendsto (hzt.prodMk_nhds hsec) hmem
  · intro hv
    obtain ⟨s, hs, hsl⟩ := mem_closure_iff_seq_limit.mp hv
    let z k := (s k).1
    have hz : Tendsto z atTop (𝓝 x) := (continuous_fst.continuousAt (x := (x, v))).tendsto.comp hsl
    have hu : Tendsto (fun k => secantDirection (z k) x) atTop (𝓝 v) :=
      ((continuous_snd.continuousAt (x := (x, v))).tendsto.comp hsl).congr fun k => (hs k).2.2
    have hdne k : J (z k - x) ≠ 0 := fun heq =>
      (hs k).2.1 (sub_eq_zero.mp (J.injective (by rwa [map_zero])))
    have hvn : ‖v‖ = 1 := tendsto_nhds_unique hu.norm
      (tendsto_const_nhds.congr fun k => (norm_unitDirection (hdne k)).symm)
    let C := B.comp (A.comp J.symm.toContinuousLinearMap)
    have hd : HasFDerivAt (fun w => g (A (J.symm w))) C (J x) := by
      have hb : HasFDerivAt g B (A (J.symm (J x))) := by rwa [J.symm_apply_apply]
      exact hb.comp (J x) ((A.comp J.symm.toContinuousLinearMap).hasFDerivAt (x := J x))
    have hr := hd.isLittleO.comp_tendsto (J.continuous.continuousAt.tendsto.comp hz)
    change (fun k => g (A (J.symm (J (z k)))) - g (A (J.symm (J x))) -
      C (J (z k) - J x)) =o[atTop] (fun k => J (z k) - J x) at hr
    simp only [J.symm_apply_apply, ← map_sub] at hr
    change g (A x) = J x at hgx
    rw [hgx] at hr
    have heq : ∀ᶠ k in atTop, g (A (z k)) = J (z k) := by
      filter_upwards [hz.eventually (hW.eventually_mem hxW)] with k hk
      have hj := ((hg _ hk).mp (hs k).1).2
      change J (e.symm ((e (z k)).1, f (e (z k)).1)) = _
      rw [← hj, Prod.mk.eta, e.symm_apply_apply]
    have hr' : (fun k => J (z k - x) - C (J (z k - x))) =o[atTop] (fun k => J (z k - x)) := by
      exact hr.congr' (heq.mono fun k hk => by simp [hk, map_sub]) EventuallyEq.rfl
    have hlim := tendsto_scaled_remainder hr'
    have hdiff := hu.sub (C.continuous.continuousAt.tendsto.comp hu)
    have h0 : v - C v = 0 := tendsto_nhds_unique
      (hdiff.congr fun k => by
        change ‖J (z k - x)‖⁻¹ • J (z k - x) - C (‖J (z k - x)‖⁻¹ • J (z k - x)) = _
        rw [map_smul, smul_sub]) hlim
    exact ⟨htan.symm ▸ ⟨A (J.symm v), (sub_eq_zero.mp h0).symm⟩, hvn⟩


open private dCongr dPull dAnd dNot dImp dEx dAll dFiniteAll dLt
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open FirstOrder
open MvPolynomial
universe v w
variable {E : Expansion.{0,v,w} ℝ}

private theorem dPolynomialZero {ι : Type} (p : MvPolynomial ι ℝ) :
    Definable E {x | p.eval x = 0} := by
  letI : Ring.CompatibleRing ℝ := Ring.compatibleRingOfRing ℝ
  letI := orderedRingStructure ℝ
  letI := E.interpretation
  letI : E.inclusion.IsExpansionOn ℝ := E.preserves
  have h := Ring.mvPolynomial_zeroLocus_definable {p}
  let l : Language.ring →ᴸ orderedRingLanguage := Language.LHom.sumInl
  have h' := (h.map_expansion l).map_expansion E.inclusion
  apply dCongr (h'.mono (subset_univ _))
  intro x
  rw [show (↑({p} : Finset (MvPolynomial ι ℝ)) : Set (MvPolynomial ι ℝ)) = {p} from Finset.coe_singleton _]
  constructor
  · intro hx q hq
    have hle : Ideal.span ({p} : Set _) ≤ RingHom.ker (MvPolynomial.aeval x).toRingHom :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    exact hle hq
  · intro hx
    exact hx p (Ideal.subset_span (mem_singleton p))

private theorem dPolynomialEq {ι : Type} (p q : MvPolynomial ι ℝ) :
    Definable E {x | p.eval x = q.eval x} :=
  dCongr (dPolynomialZero (p - q)) fun x => by simp [sub_eq_zero]

private theorem dBoxAny {ι κ : Type} [Finite κ] (a b c : κ → ι) :
    Definable E {x | ∀ i, x (a i) < x (c i) ∧ x (c i) < x (b i)} :=
  dFiniteAll fun i => dAnd (dLt (a i) (c i)) (dLt (c i) (b i))

private theorem nhds_coordinateBoxes {κ : Type} [Finite κ] (a : κ → ℝ) :
    (𝓝 a).HasBasis (fun z : κ ⊕ κ → ℝ => ∀ i, z (.inl i) < a i ∧ a i < z (.inr i))
      (fun z => {b | ∀ i, z (.inl i) < b i ∧ b i < z (.inr i)}) := by
  constructor
  intro U
  constructor
  · intro hU
    rw [nhds_pi, Filter.mem_pi] at hU
    obtain ⟨I, hI, V, hV, hVU⟩ := hU
    choose l r ha hsub using fun i => mem_nhds_iff_exists_Ioo_subset.mp (hV i)
    exact ⟨Sum.elim l r, ha, fun x hx => hVU (fun i _ => hsub i (hx i))⟩
  · rintro ⟨z, ha, hz⟩
    apply mem_of_superset _ hz
    rw [show {b | ∀ i, z (.inl i) < b i ∧ b i < z (.inr i)} =
      univ.pi (fun i => Ioo (z (.inl i)) (z (.inr i))) by ext; simp]
    exact set_pi_mem_nhds finite_univ (fun i _ => Ioo_mem_nhds (ha i).1 (ha i).2)

private theorem dFiberClosure {ι κ : Type} [Finite κ]
    {s : Set (ι ⊕ κ → ℝ)} (hs : Definable E s) :
    Definable E {z | z ∘ Sum.inr ∈ closure {y | Sum.elim (z ∘ Sum.inl) y ∈ s}} := by
  have hForm := dAll
    (dImp
      (dBoxAny (fun i => Sum.inr (Sum.inl i)) (fun i => Sum.inr (Sum.inr i))
        (fun i => Sum.inl (Sum.inr i)))
      (dEx (dAnd
        (dBoxAny (fun i => Sum.inl (Sum.inr (Sum.inl i))) (fun i => Sum.inl (Sum.inr (Sum.inr i)))
          Sum.inr)
        (dPull (P := fun z => z ∈ s) hs
          (Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl i))) Sum.inr)))))
  apply dCongr hForm
  intro z
  rw [mem_closure_iff_nhds_basis (nhds_coordinateBoxes (z ∘ Sum.inr))]
  simp only [mem_ofPred_eq, Sum.comp_elim, and_comm]
  rfl

private theorem dClosure {κ : Type} [Finite κ] {s : Set (κ → ℝ)} (hs : Definable E s) :
    Definable E (closure s) := by
  have hf := dFiberClosure (ι := Empty) (dPull (P := fun z => z ∈ s) hs Sum.inr)
  apply dCongr (dPull hf (Sum.elim Empty.elim id))
  intro z
  rfl

private theorem dSecant {ι : Type} (a b c : Fin n → ι) :
    Definable E {x | x ∘ a ≠ x ∘ b ∧ x ∘ c =
      (toEuclidean n).symm (secantDirection (x ∘ a) (x ∘ b))} := by
  classical
  let r : ι ⊕ (Fin 1 ⊕ Fin 1) := .inr (.inl 0)
  let t : ι ⊕ (Fin 1 ⊕ Fin 1) := .inr (.inr 0)
  have h := dEx (dAnd
    (dPolynomialEq (E := E) (X r * X t ^ 2) 1)
    (dAnd (dPolynomialEq (∑ j : Fin n, X (Sum.inl (c j)) ^ 2) 1)
      (dFiniteAll fun j : Fin n =>
        dPolynomialEq (X (Sum.inl (a j)) - X (Sum.inl (b j))) (X r * X (Sum.inl (c j))))))
  have hne := dNot (dFiniteAll fun j : Fin n => dPolynomialEq (E := E) (X (a j)) (X (b j)))
  apply dCongr (dAnd hne h)
  intro x
  simp only [eval_X]
  rw [show (∀ k, x (a k) = x (b k)) ↔ x ∘ a = x ∘ b from
    ⟨funext, fun h k => congrFun h k⟩]
  refine and_congr_right fun hne => ?_
  simp only [map_mul, map_pow, map_one, eval_X, map_sum, map_sub, Sum.elim_inl]
  let J := toEuclidean n
  let z := J (x ∘ a - x ∘ b)
  let u := J (x ∘ c)
  change x ∘ c = J.symm (unitDirection z) ↔
    ∃ y : (Fin 1 ⊕ Fin 1) → ℝ, y (.inl 0) * y (.inr 0) ^ 2 = 1 ∧
      (∑ j, u j ^ 2) = 1 ∧ ∀ j, z j = y (.inl 0) * u j
  have hsq : ‖u‖ ^ 2 = ∑ j, u j ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  constructor
  · intro hc
    have hz : z ≠ 0 := fun h => hne (sub_eq_zero.mp (J.injective (by rwa [map_zero])))
    have hu : u = unitDirection z := by
      change J (x ∘ c) = _
      rw [hc, J.apply_symm_apply]
    have hnz := norm_pos_iff.mpr hz
    refine ⟨Sum.elim (fun _ => ‖z‖) (fun _ => (Real.sqrt ‖z‖)⁻¹), ?_, ?_, ?_⟩
    · simp only [Sum.elim_inl, Sum.elim_inr, inv_pow, Real.sq_sqrt hnz.le, mul_inv_cancel₀ hnz.ne']
    · rw [← hsq, hu, norm_unitDirection hz, one_pow]
    · intro j
      have hh : z = ‖z‖ • u := by
        rw [hu, unitDirection, smul_smul, mul_inv_cancel₀ hnz.ne', one_smul]
      exact congrArg (fun q : Euc n => q j) hh
  · rintro ⟨y, hy, hs, hz⟩
    have hpos : 0 < y (.inl 0) := by nlinarith [sq_nonneg (y (.inr 0))]
    have hu : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
    have hzu : z = y (.inl 0) • u := PiLp.ext hz
    have hzn : ‖z‖ = y (.inl 0) := by rw [hzu, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hpos]
    change J.symm u = J.symm (unitDirection z)
    congr 1
    rw [unitDirection, hzn, hzu, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]


private theorem dTangentUnit {p d : ℕ} {S : Set (Coords n)}
    (hS : IsDefinableManifold E p d S) :
    Definable E {q : Fin n ⊕ Fin n → ℝ | q ∘ Sum.inl ∈ S ∧
      toEuclidean n (q ∘ Sum.inr) ∈ embeddedTangentSpace S (q ∘ Sum.inl) ∧
      ‖toEuclidean n (q ∘ Sum.inr)‖ = 1} := by
  let R : Set (Fin n ⊕ (Fin n ⊕ Fin n) → ℝ) :=
    {q | q ∘ Sum.inr ∘ Sum.inl ∈ S ∧
      q ∘ Sum.inr ∘ Sum.inl ≠ q ∘ Sum.inl ∧
      q ∘ Sum.inr ∘ Sum.inr = (toEuclidean n).symm
        (secantDirection (q ∘ Sum.inr ∘ Sum.inl) (q ∘ Sum.inl))}
  have hR : Definable E R :=
    dAnd (dPull (P := fun q => q ∈ S) hS.1 (Sum.inr ∘ Sum.inl))
      (dSecant (Sum.inr ∘ Sum.inl) Sum.inl (Sum.inr ∘ Sum.inr))
  let pull : Fin n ⊕ (Fin n ⊕ Fin n) → Fin n ⊕ Fin n :=
    Sum.elim Sum.inl (Sum.elim Sum.inl Sum.inr)
  apply dCongr (dAnd (dPull (P := fun q => q ∈ S) hS.1 Sum.inl)
    (dPull (dFiberClosure hR) pull))
  intro q
  refine and_congr_right fun hq => ?_
  rw [tangent_unit_iff_secant_cluster hS.2 hq]
  let J := toEuclidean n
  let h : (Fin n ⊕ Fin n → ℝ) ≃ₜ Coords n × Euc n :=
    (Homeomorph.sumArrowHomeomorphProdArrow (X := ℝ)).trans
      ((Homeomorph.refl _).prodCongr J.toHomeomorph)
  have hsets :
      {y | Sum.elim (q ∘ Sum.inl) y ∈ R} = h ⁻¹' secantGraphAt S (q ∘ Sum.inl) := by
    ext y
    change (_ ∧ _ ∧ y ∘ Sum.inr = J.symm _) ↔ (_ ∧ _ ∧ J (y ∘ Sum.inr) = _)
    simp only [J.eq_symm_apply]
    rfl
  have hpull : (q ∘ pull) ∘ Sum.inr = Sum.elim (q ∘ Sum.inl) (q ∘ Sum.inr) := by
    funext i
    cases i <;> rfl
  change (q ∘ Sum.inl, J (q ∘ Sum.inr)) ∈ closure _ ↔
    ((q ∘ pull) ∘ Sum.inr) ∈ closure {y | Sum.elim (q ∘ Sum.inl) y ∈ R}
  rw [hpull, hsets, ← h.preimage_closure]
  rfl

private def coordinateMatrix (n : ℕ) :
    (Euc n →L[ℝ] Euc n) ≃L[ℝ] (Fin n × Fin n → ℝ) :=
  let B := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let uncurry : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (Fin n × Fin n → ℝ) :=
    { toFun := fun m ij => m ij.1 ij.2
      invFun := fun m => Matrix.of fun i j => m (i, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  LinearEquiv.toContinuousLinearEquiv
    ((LinearMap.toContinuousLinearMap.symm.trans (LinearMap.toMatrix B B)).trans uncurry)

private theorem coordinateMatrix_apply (P : Euc n →L[ℝ] Euc n) :
    coordinateMatrix n P = projectionEntries P := by
  funext ij
  let B := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  change LinearMap.toMatrix B B P.toLinearMap ij.1 ij.2 = _
  rw [LinearMap.toMatrix_apply]
  change ((EuclideanSpace.basisFun (Fin n) ℝ).repr
    (P ((EuclideanSpace.basisFun (Fin n) ℝ) ij.2))) ij.1 = _
  simp [EuclideanSpace.basisFun_apply, projectionEntries]

private theorem apply_coordinateMatrix (P : Euc n →L[ℝ] Euc n) (u : Euc n) (i : Fin n) :
    (P u) i = ∑ j, coordinateMatrix n P (i, j) * u j := by
  let B := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have h := congrFun (LinearMap.toMatrix_mulVec_repr B B P.toLinearMap u) i
  change (P u) i = ∑ j, LinearMap.toMatrix B B P.toLinearMap i j * u j
  exact h.symm

private theorem symmetric_iff_coordinateMatrix (P : Euc n →L[ℝ] Euc n) :
    P.toLinearMap.IsSymmetric ↔ ∀ i j, coordinateMatrix n P (i, j) = coordinateMatrix n P (j, i) := by
  rw [← LinearMap.isHermitian_toMatrix_iff (EuclideanSpace.basisFun (Fin n) ℝ)]
  change _ = _ ↔ _
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  constructor
  · intro h i j
    exact (congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) h).symm
  · intro h
    ext i j
    exact (h i j).symm

private theorem dFixed {ι : Type} (m : Fin n × Fin n → ι) (a : Fin n → ι) :
    Definable E {q | (coordinateMatrix n).symm (q ∘ m) (toEuclidean n (q ∘ a)) =
      toEuclidean n (q ∘ a)} := by
  classical
  apply dCongr (dFiniteAll fun i : Fin n =>
    dPolynomialEq (E := E) (∑ j : Fin n, X (m (i, j)) * X (a j)) (X (a i)))
  intro q
  let P := (coordinateMatrix n).symm (q ∘ m)
  let J := toEuclidean n
  change P (J (q ∘ a)) = J (q ∘ a) ↔ _
  have h (i : Fin n) : (P (J (q ∘ a))) i = ∑ j, q (m (i,j)) * q (a j) := by
    rw [apply_coordinateMatrix]
    change ∑ j, coordinateMatrix n ((coordinateMatrix n).symm (q ∘ m)) (i, j) * q (a j) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  simp only [map_sum, map_mul, eval_X]
  exact ⟨fun he i => (h i).symm.trans (congrArg (fun z : Euc n => z i) he),
    fun he => PiLp.ext fun i => (h i).trans (he i)⟩

private theorem dIdempotent {ι : Type} (m : Fin n × Fin n → ι) :
    Definable E {q | IsIdempotentElem
      ((coordinateMatrix n).symm (q ∘ m)).toLinearMap} := by
  classical
  apply dCongr (dFiniteAll fun ij : Fin n × Fin n =>
    dPolynomialEq (E := E) (∑ k : Fin n, X (m (ij.1, k)) * X (m (k, ij.2))) (X (m ij)))
  intro q
  let B := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let P := (coordinateMatrix n).symm (q ∘ m)
  have he (i j : Fin n) : LinearMap.toMatrix B B P.toLinearMap i j = q (m (i,j)) :=
    congrFun ((coordinateMatrix n).apply_symm_apply (q ∘ m)) (i,j)
  change P.toLinearMap * P.toLinearMap = P.toLinearMap ↔ _
  rw [← (LinearMap.toMatrix B B).injective.eq_iff, LinearMap.toMatrix_mul]
  simp only [map_sum, map_mul, eval_X]
  constructor
  · intro hp ij
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M ij.1 ij.2) hp
    simpa only [Matrix.mul_apply, he] using hh
  · intro hp
    ext i j
    simpa only [Matrix.mul_apply, he] using hp (i,j)

private theorem dSymmetric {ι : Type} (m : Fin n × Fin n → ι) :
    Definable E {q | ((coordinateMatrix n).symm (q ∘ m)).toLinearMap.IsSymmetric} := by
  apply dCongr (dFiniteAll fun ij : Fin n × Fin n =>
    dPolynomialEq (E := E) (X (m (ij.1, ij.2))) (X (m (ij.2, ij.1))))
  intro q
  simp only [symmetric_iff_coordinateMatrix, ContinuousLinearEquiv.apply_symm_apply, eval_X]
  exact ⟨fun h ij => h ij.1 ij.2, fun h i j => h (i,j)⟩

private theorem dUnit {ι : Type} (a : Fin n → ι) :
    Definable E {q | ‖toEuclidean n (q ∘ a)‖ = 1} := by
  classical
  apply dCongr (dPolynomialEq (E := E) (∑ j : Fin n, X (a j) ^ 2) 1)
  intro q
  let u := toEuclidean n (q ∘ a)
  have hsq : ‖u‖ ^ 2 = ∑ j, q (a j) ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, u]
  simp only [map_sum, map_pow, eval_X, map_one, ← hsq]
  constructor
  · intro h
    change ‖u‖ = 1 at h
    rw [h, one_pow]
  · intro h
    change ‖u‖ = 1
    nlinarith [norm_nonneg u]

private theorem submodule_eq_of_unit {L M : Submodule ℝ (Euc n)}
    (h : ∀ v : Euc n, ‖v‖ = 1 → (v ∈ L ↔ v ∈ M)) : L = M := by
  ext v
  by_cases hv : v = 0
  · simp [hv]
  have hscale : ‖v‖ • unitDirection v = v := by
    rw [unitDirection, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  exact ⟨fun hL => hscale ▸ M.smul_mem _ ((h _ (norm_unitDirection hv)).mp (L.smul_mem _ hL)),
    fun hM => hscale ▸ L.smul_mem _ ((h _ (norm_unitDirection hv)).mpr (M.smul_mem _ hM))⟩

set_option maxHeartbeats 800000 in
/-- The graph of the tangent projection in canonical matrix coordinates is definable. -/
theorem tangentProjection_definable : tangentProjectionDefinableStatement := by
  intro n d p E S hS
  let m : Fin n × Fin n → (Fin n ⊕ (Fin n × Fin n)) ⊕ Fin n := Sum.inl ∘ Sum.inr
  let a : Fin n → (Fin n ⊕ (Fin n × Fin n)) ⊕ Fin n := Sum.inl ∘ Sum.inl
  let v : Fin n → (Fin n ⊕ (Fin n × Fin n)) ⊕ Fin n := Sum.inr
  have ht := dPull (dTangentUnit hS) (Sum.elim a v)
  have he := dAll (dImp (dUnit (E := E) v) (dAnd
    (dImp (dFixed m v) ht) (dImp ht (dFixed m v))))
  apply dCongr (dAnd (dPull (P := fun q => q ∈ S) hS.1 Sum.inl)
    (dAnd (dIdempotent Sum.inr) (dAnd (dSymmetric Sum.inr) he)))
  intro q
  let P := (coordinateMatrix n).symm (q ∘ Sum.inr)
  let x := q ∘ Sum.inl
  change (∃ z : S, x = z.val ∧ q ∘ Sum.inr = _) ↔ x ∈ S ∧
    IsIdempotentElem P.toLinearMap ∧ P.toLinearMap.IsSymmetric ∧
      ∀ v : Coords n, ‖toEuclidean n v‖ = 1 →
        ((P (toEuclidean n v) = toEuclidean n v → x ∈ S ∧
          toEuclidean n v ∈ embeddedTangentSpace S x ∧ ‖toEuclidean n v‖ = 1) ∧
        (x ∈ S ∧ toEuclidean n v ∈ embeddedTangentSpace S x ∧ ‖toEuclidean n v‖ = 1 →
          P (toEuclidean n v) = toEuclidean n v))
  constructor
  · rintro ⟨z, hz, hp⟩
    have hx : x ∈ S := hz.symm ▸ z.property
    have hP : P = tangentProjection S x := by
      apply (coordinateMatrix n).injective
      rw [(coordinateMatrix n).apply_symm_apply, coordinateMatrix_apply, hz, hp]
    rw [hP]
    refine ⟨hx, (ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.mpr
        (embeddedTangentSpace S x).isIdempotentElem_starProjection),
      (embeddedTangentSpace S x).starProjection_isSymmetric, fun v hv => ?_⟩
    exact ⟨fun h => ⟨hx, Submodule.starProjection_eq_self_iff.mp h, hv⟩,
      fun h => Submodule.starProjection_eq_self_iff.mpr h.2.1⟩
  · rintro ⟨hx, hid, hsym, h⟩
    have hP : P = (LinearMap.range P.toLinearMap).starProjection := by
      obtain ⟨_, h'⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp ⟨hid, hsym⟩
      exact ContinuousLinearMap.ext fun w => LinearMap.congr_fun h' w
    have heq : LinearMap.range P.toLinearMap = embeddedTangentSpace S x := by
      apply submodule_eq_of_unit
      intro w hw
      obtain ⟨v, rfl⟩ := (toEuclidean n).surjective w
      have hh := h v hw
      rw [hP] at hh
      exact ⟨fun hv => (hh.1 (Submodule.starProjection_eq_self_iff.mpr hv)).2.1,
        fun hv => Submodule.starProjection_eq_self_iff.mp (hh.2 ⟨hx, hv, hw⟩)⟩
    refine ⟨⟨x, hx⟩, rfl, ?_⟩
    have hc := (coordinateMatrix n).apply_symm_apply (q ∘ Sum.inr)
    change coordinateMatrix n P = _ at hc
    have hs : P = tangentProjection S x := hP.trans
      (congrArg (fun K : Submodule ℝ (Euc n) => K.starProjection) heq)
    rw [hs, coordinateMatrix_apply] at hc
    exact hc.symm


private theorem tendsto_sumElim {α ι κ : Type} {l : Filter α}
    {f : α → ι → ℝ} {g : α → κ → ℝ} {x : ι → ℝ} {y : κ → ℝ}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun k => Sum.elim (f k) (g k)) l (𝓝 (Sum.elim x y)) :=
  (Homeomorph.sumArrowHomeomorphProdArrow (X := ℝ)).symm.continuous.continuousAt.tendsto.comp
    (hf.prodMk_nhds hg)

private theorem tendsto_precompose {α ι κ : Type} {l : Filter α}
    {f : α → ι → ℝ} {x : ι → ℝ}
    (hf : Tendsto f l (𝓝 x)) (j : κ → ι) :
    Tendsto (fun k => f k ∘ j) l (𝓝 (x ∘ j)) :=
  (continuous_pi (fun i => continuous_apply (j i))).continuousAt.tendsto.comp hf

private def projectionGraph (S : Set (Coords n)) : Set (Fin n ⊕ (Fin n × Fin n) → ℝ) :=
  {q | q ∘ Sum.inl ∈ S ∧ q ∘ Sum.inr = coordinateMatrix n (tangentProjection S (q ∘ Sum.inl))}

private theorem dProjectionGraph {p d : ℕ} {S : Set (Coords n)} (h : IsDefinableManifold E p d S) :
    Definable E (projectionGraph S) := by
  apply dCongr (tangentProjection_definable E h)
  intro q
  change (_ ∧ _) ↔ ∃ x : S, q ∘ Sum.inl = x.val ∧ _
  simp only [coordinateMatrix_apply]
  exact ⟨fun ⟨hx, hm⟩ => ⟨⟨_, hx⟩, rfl, hm⟩,
    fun ⟨x, hx, hm⟩ => ⟨hx.symm ▸ x.property, hx.symm ▸ hm⟩⟩

private theorem projectionGraph_closure_iff {S : Set (Coords n)} (y : Coords n)
    (P : Euc n →L[ℝ] Euc n) :
    Sum.elim y (coordinateMatrix n P) ∈ closure (projectionGraph S) ↔
      ∃ x : ℕ → S, Tendsto (fun k => (x k).val) atTop (𝓝 y) ∧
        Tendsto (fun k => tangentProjection S (x k).val) atTop (𝓝 P) := by
  constructor
  · intro h
    obtain ⟨q, hq, hqt⟩ := mem_closure_iff_seq_limit.mp h
    refine ⟨fun k => ⟨q k ∘ Sum.inl, (hq k).1⟩, tendsto_precompose hqt Sum.inl, ?_⟩
    have hm := tendsto_precompose hqt Sum.inr
    have hp := (coordinateMatrix n).symm.continuous.continuousAt.tendsto.comp hm
    change Tendsto _ _ (𝓝 ((coordinateMatrix n).symm (coordinateMatrix n P))) at hp
    rw [(coordinateMatrix n).symm_apply_apply] at hp
    refine hp.congr fun k => ?_
    change (coordinateMatrix n).symm (q k ∘ Sum.inr) = _
    rw [(hq k).2, ContinuousLinearEquiv.symm_apply_apply]
  · rintro ⟨x, hx, hp⟩
    apply mem_closure_iff_seq_limit.mpr
    refine ⟨fun k => Sum.elim (x k).val (coordinateMatrix n (tangentProjection S (x k).val)),
      fun k => ⟨(x k).property, rfl⟩, ?_⟩
    exact tendsto_sumElim hx ((coordinateMatrix n).continuous.continuousAt.tendsto.comp hp)

local notation "JointIndex" => fun n : ℕ => Fin n ⊕ (Fin n ⊕ ((Fin n × Fin n) ⊕ Fin n))

private def secantProjectionGraph (S T : Set (Coords n)) : Set (JointIndex n → ℝ) :=
  {q | q ∘ Sum.inl ∈ S ∧ q ∘ Sum.inr ∘ Sum.inl ∈ T ∧
      q ∘ Sum.inl ≠ q ∘ Sum.inr ∘ Sum.inl ∧
      q ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl =
        coordinateMatrix n (tangentProjection S (q ∘ Sum.inl)) ∧
      q ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr =
        (toEuclidean n).symm (secantDirection (q ∘ Sum.inl) (q ∘ Sum.inr ∘ Sum.inl))}

private theorem dSecantProjectionGraph {p d : ℕ} {S T : Set (Coords n)}
    (hS : IsDefinableManifold E p d S) (hT : Definable E T) :
    Definable E (secantProjectionGraph S T) := by
  let a : Fin n → JointIndex n := Sum.inl
  let b : Fin n → JointIndex n := Sum.inr ∘ Sum.inl
  let m : Fin n × Fin n → JointIndex n := Sum.inr ∘ Sum.inr ∘ Sum.inl
  let u : Fin n → JointIndex n := Sum.inr ∘ Sum.inr ∘ Sum.inr
  apply dCongr (dAnd (dPull (P := fun q => q ∈ projectionGraph S) (dProjectionGraph hS)
    (Sum.elim a m)) (dAnd (dPull (P := fun q => q ∈ T) hT b) (dSecant a b u)))
  intro q
  change (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ _ ∧ _ ∧ _)
  tauto

private theorem secantProjectionGraph_closure_iff {S T : Set (Coords n)} (hST : Disjoint S T)
    (y : Coords n) (P : Euc n →L[ℝ] Euc n) (u : Euc n) :
    Sum.elim y (Sum.elim y (Sum.elim (coordinateMatrix n P) ((toEuclidean n).symm u))) ∈
      closure (secantProjectionGraph S T) ↔
      ∃ (x : ℕ → S) (z : ℕ → T), Tendsto (fun k => (x k).val) atTop (𝓝 y) ∧
        Tendsto (fun k => (z k).val) atTop (𝓝 y) ∧
        Tendsto (fun k => (tangentProjection S (x k).val, secantDirection (x k).val (z k).val))
          atTop (𝓝 (P, u)) := by
  let J := toEuclidean n
  constructor
  · intro h
    obtain ⟨q, hq, hqt⟩ := mem_closure_iff_seq_limit.mp h
    let x (k : ℕ) : S := ⟨q k ∘ Sum.inl, (hq k).1⟩
    let z (k : ℕ) : T := ⟨q k ∘ Sum.inr ∘ Sum.inl, (hq k).2.1⟩
    have hm := tendsto_precompose hqt (Sum.inr ∘ Sum.inr ∘ Sum.inl)
    have hu := tendsto_precompose hqt (Sum.inr ∘ Sum.inr ∘ Sum.inr)
    have hp := (coordinateMatrix n).symm.continuous.continuousAt.tendsto.comp hm
    have hv := J.continuous.continuousAt.tendsto.comp hu
    change Tendsto _ _ (𝓝 ((coordinateMatrix n).symm (coordinateMatrix n P))) at hp
    change Tendsto _ _ (𝓝 (J (J.symm u))) at hv
    rw [(coordinateMatrix n).symm_apply_apply] at hp
    rw [J.apply_symm_apply] at hv
    refine ⟨x, z, tendsto_precompose hqt Sum.inl, tendsto_precompose hqt (Sum.inr ∘ Sum.inl),
      (hp.prodMk_nhds hv).congr fun k => ?_⟩
    apply Prod.ext
    · change (coordinateMatrix n).symm (q k ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) = _
      rw [(hq k).2.2.2.1, ContinuousLinearEquiv.symm_apply_apply]
    · change J (q k ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) = _
      rw [(hq k).2.2.2.2, ContinuousLinearEquiv.apply_symm_apply]
  · rintro ⟨x, z, hx, hz, hpair⟩
    have hp := (continuous_fst.continuousAt (x := (P, u))).tendsto.comp hpair
    have hu := (continuous_snd.continuousAt (x := (P, u))).tendsto.comp hpair
    apply mem_closure_iff_seq_limit.mpr
    refine ⟨fun k => Sum.elim (x k).val (Sum.elim (z k).val
      (Sum.elim (coordinateMatrix n (tangentProjection S (x k).val))
        (J.symm (secantDirection (x k).val (z k).val)))), ?_, ?_⟩
    · intro k
      refine ⟨(x k).property, (z k).property, fun he => ?_, rfl, rfl⟩
      change (x k).val = (z k).val at he
      exact Set.disjoint_left.mp hST (x k).property (he.symm ▸ (z k).property)
    · exact tendsto_sumElim hx (tendsto_sumElim hz (tendsto_sumElim
        ((coordinateMatrix n).continuous.continuousAt.tendsto.comp hp)
        (J.symm.continuous.continuousAt.tendsto.comp hu)))

set_option maxHeartbeats 850000 in
/-- Both fault loci are definable, by closure of the corresponding joint graphs. -/
theorem whitneyFaults_definable : whitneyFaultsDefinableStatement := by
  intro n dS dT p E S T hS hT hST _
  let J := toEuclidean n
  let a : Fin n → Fin n ⊕ ((Fin n × Fin n) ⊕ Fin n) := Sum.inl
  let m : Fin n × Fin n → Fin n ⊕ ((Fin n × Fin n) ⊕ Fin n) := Sum.inr ∘ Sum.inl
  let b : Fin n → Fin n ⊕ ((Fin n × Fin n) ⊕ Fin n) := Sum.inr ∘ Sum.inr
  constructor
  · apply dCongr (dEx (dAnd (dPull (P := fun q => q ∈ closure (projectionGraph S))
      (dClosure (dProjectionGraph hS)) (Sum.elim a m))
      (dAnd (dPull (dTangentUnit hT) (Sum.elim a b)) (dNot (dFixed m b)))))
    intro y
    have hm (w : (Fin n × Fin n) ⊕ Fin n → ℝ) :
        Sum.elim y w ∘ Sum.elim a m = Sum.elim y (w ∘ Sum.inl) := by
      funext i
      cases i <;> rfl
    simp only [hm]
    change WhitneyAFault S T y ↔ ∃ w : (Fin n × Fin n) ⊕ Fin n → ℝ,
      Sum.elim y (w ∘ Sum.inl) ∈ closure (projectionGraph S) ∧
      (y ∈ T ∧ J (w ∘ Sum.inr) ∈ embeddedTangentSpace T y ∧ ‖J (w ∘ Sum.inr)‖ = 1) ∧
      (coordinateMatrix n).symm (w ∘ Sum.inl) (J (w ∘ Sum.inr)) ≠ J (w ∘ Sum.inr)
    constructor
    · rintro ⟨hy, x, L, hx, hp, hf⟩
      change ¬ ∀ ⦃v⦄, v ∈ embeddedTangentSpace T y → v ∈ L at hf
      push Not at hf
      obtain ⟨v, hvT, hvL⟩ := hf
      have hv : v ≠ 0 := fun h => hvL (h.symm ▸ L.zero_mem)
      let u := unitDirection v
      have huL : u ∉ L := fun h => hvL (by
        have hh := L.smul_mem ‖v‖ h
        have hvu : ‖v‖ • u = v := by
          change ‖v‖ • (‖v‖⁻¹ • v) = v
          rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
        rwa [hvu] at hh)
      refine ⟨Sum.elim (coordinateMatrix n L.starProjection) (J.symm u), ?_, ⟨hy, ?_, ?_⟩, ?_⟩
      · exact (projectionGraph_closure_iff y L.starProjection).mpr ⟨x, hx, hp⟩
      · change J (J.symm u) ∈ embeddedTangentSpace T y
        rw [J.apply_symm_apply]
        exact (embeddedTangentSpace T y).smul_mem ‖v‖⁻¹ hvT
      · change ‖J (J.symm u)‖ = 1
        rw [J.apply_symm_apply]
        exact norm_unitDirection hv
      · change ¬ (coordinateMatrix n).symm (coordinateMatrix n L.starProjection) (J (J.symm u)) = J (J.symm u)
        rwa [ContinuousLinearEquiv.symm_apply_apply, J.apply_symm_apply, Submodule.starProjection_eq_self_iff]
    · rintro ⟨w, hw, ⟨hy, hvT, _⟩, hvL⟩
      let P := (coordinateMatrix n).symm (w ∘ Sum.inl)
      let v := J (w ∘ Sum.inr)
      change Sum.elim y (w ∘ Sum.inl) ∈ closure (projectionGraph S) at hw
      rw [← (coordinateMatrix n).apply_symm_apply (w ∘ Sum.inl)] at hw
      obtain ⟨x, hx, hp⟩ := (projectionGraph_closure_iff y P).mp hw
      let L := LinearMap.range P.toLinearMap
      have he := projection_limit_range hp
      change P = L.starProjection at he
      change P v ≠ v at hvL
      rw [he] at hvL
      exact ⟨hy, x, L, hx, he ▸ hp, fun h => hvL (L.starProjection_eq_self_iff.mpr (h hvT))⟩
  · apply dCongr (dAnd (show Definable E T from hT.1)
      (dEx (dAnd (dPull (P := fun q => q ∈ closure (secantProjectionGraph S T))
        (dClosure (dSecantProjectionGraph hS hT.1)) (Sum.elim a (Sum.elim a (Sum.elim m b))))
        (dNot (dFixed m b)))))
    intro y
    have hm (w : (Fin n × Fin n) ⊕ Fin n → ℝ) :
        Sum.elim y w ∘ Sum.elim a (Sum.elim a (Sum.elim m b)) =
          Sum.elim y (Sum.elim y (Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr))) := by
      funext i
      rcases i with i | i
      · rfl
      rcases i with i | i
      · rfl
      cases i <;> rfl
    simp only [hm]
    change WhitneyBFault S T y ↔ y ∈ T ∧ ∃ w : (Fin n × Fin n) ⊕ Fin n → ℝ,
      Sum.elim y (Sum.elim y (Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr))) ∈
        closure (secantProjectionGraph S T) ∧
      (coordinateMatrix n).symm (w ∘ Sum.inl) (J (w ∘ Sum.inr)) ≠ J (w ∘ Sum.inr)
    constructor
    · rintro ⟨hy, x, z, L, u, hx, hz, hp, hf⟩
      refine ⟨hy, Sum.elim (coordinateMatrix n L.starProjection) (J.symm u),
        (secantProjectionGraph_closure_iff hST y L.starProjection u).mpr ⟨x, z, hx, hz, hp⟩, ?_⟩
      change ¬ (coordinateMatrix n).symm (coordinateMatrix n L.starProjection) (J (J.symm u)) = J (J.symm u)
      rwa [ContinuousLinearEquiv.symm_apply_apply, J.apply_symm_apply, Submodule.starProjection_eq_self_iff]
    · rintro ⟨hy, w, hw, hf⟩
      let P := (coordinateMatrix n).symm (w ∘ Sum.inl)
      let u := J (w ∘ Sum.inr)
      change Sum.elim y (Sum.elim y (Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr))) ∈
        closure (secantProjectionGraph S T) at hw
      rw [← (coordinateMatrix n).apply_symm_apply (w ∘ Sum.inl),
        ← J.symm_apply_apply (w ∘ Sum.inr)] at hw
      obtain ⟨x, z, hx, hz, hp⟩ := (secantProjectionGraph_closure_iff hST y P u).mp hw
      let L := LinearMap.range P.toLinearMap
      have he := projection_limit_range ((continuous_fst.continuousAt (x := (P, u))).tendsto.comp hp)
      change P = L.starProjection at he
      change P u ≠ u at hf
      rw [he] at hf
      exact ⟨hy, x, z, L, u, hx, hz, he ▸ hp, fun h => hf (L.starProjection_eq_self_iff.mpr h)⟩


open private one_marked definable_cell_carrier definable_chart_preimage
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ContinuityStep
open private definable_range from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Injection

private theorem dLinearGraph {ι κ ρ : Type} [Fintype κ] [Fintype ρ]
    (L : (κ → ℝ) →ₗ[ℝ] (ρ → ℝ)) (a : κ → ι) (b : ρ → ι) :
    Definable E {z | z ∘ b = L (z ∘ a)} := by
  classical
  let A := LinearMap.toMatrix' L
  apply dCongr (dFiniteAll fun j : ρ =>
    dPolynomialEq (E := E) (X (b j)) (∑ i, C (A j i) * X (a i)))
  intro z
  have h := LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ κ) (Pi.basisFun ℝ ρ) L (z ∘ a)
  change A.mulVec (z ∘ a) = L (z ∘ a) at h
  rw [← h, funext_iff]
  simp only [map_sum, map_mul, eval_X, eval_C]
  rfl

private theorem dLinearMap {k l : ℕ} {A : Set (Coords k)} (hA : Definable E A)
    (L : Coords k →ₗ[ℝ] Coords l) :
    DefinableMap E (fun x : A => L x.val) := by
  apply dCongr (dAnd (dPull (P := fun z => z ∈ A) hA Sum.inl)
    (dLinearGraph L Sum.inl Sum.inr))
  intro z
  exact ⟨fun ⟨x, hx, h⟩ => ⟨hx.symm ▸ x.property, hx.symm ▸ h⟩,
    fun ⟨hx, h⟩ => ⟨⟨_, hx⟩, rfl, h⟩⟩

private theorem dRestrictedMap {k l : ℕ} {A B : Set (Coords k)} {f : A → Coords l}
    (hf : DefinableMap E f) (hB : Definable E B) (hBA : B ⊆ A) :
    DefinableMap E (fun x : B => f ⟨x.val, hBA x.property⟩) := by
  apply dCongr (dAnd (dPull (P := fun q => q ∈ B) hB Sum.inl) hf)
  intro q
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨hx.symm ▸ x.property, ⟨⟨x.val, hBA x.property⟩, hx, h⟩⟩
  · rintro ⟨hBq, x, hx, h⟩
    refine ⟨⟨q ∘ Sum.inl, hBq⟩, rfl, ?_⟩
    have hh : (⟨q ∘ Sum.inl, hBA hBq⟩ : A) = x := Subtype.ext hx
    exact h.trans (congrArg f hh.symm)

private theorem dCoordinateBox {k : ℕ} (l r : Coords k) :
    Definable E {x : Coords k | ∀ i, l i < x i ∧ x i < r i} := by
  have h := dEx (dAnd (dBoxAny (fun i : Fin k => Sum.inr (Sum.inl i))
    (fun i => Sum.inr (Sum.inr i)) Sum.inl)
    (dFiniteAll fun i : Fin k => dAnd
      (dPolynomialEq (E := E) (X (Sum.inr (Sum.inl i))) (C (l i)))
      (dPolynomialEq (E := E) (X (Sum.inr (Sum.inr i))) (C (r i)))))
  apply dCongr h
  intro x
  simp only [eval_X, eval_C, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun hx => ⟨Sum.elim l r, hx, fun _ => ⟨rfl, rfl⟩⟩,
    fun ⟨z, hx, hz⟩ i => by simpa only [(hz i).1, (hz i).2] using hx i⟩

private theorem dInterior {ι : Type} [Finite ι] {A : Set (ι → ℝ)} (hA : Definable E A) :
    Definable E (interior A) := by
  rw [interior_eq_compl_closure_compl]
  exact dNot (dClosure (dNot hA))

private theorem coordinateTopology_real (k : ℕ) :
    Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ k =
      (inferInstance : TopologicalSpace (Coords k)) := by
  unfold Specs.JointGeometry.GEO13_RCF.coordinateTopology
  rw [← (OrderTopology.topology_eq_generate_intervals (α := ℝ))]

private theorem cell_power_real {k : ℕ} (D : CylindricalDecomposition ℝ k)
    (hD : IsDefinableDecomposition E D) (c : D.1) :
    ∃ e : c.val.carrier ≃ₜ (univ : Set (Coords c.val.dimension)),
      DefinableMap E (fun x => (e x).val) ∧ DefinableMap E (fun x => (e.symm x).val) := by
  have h := cell_power E D hD c
  unfold Specs.JointGeometry.GEO13_CellGeometry.HasDefinableHomeomorph at h
  rw [coordinateTopology_real, coordinateTopology_real] at h
  exact h

private theorem full_iff_interior_real {k : ℕ} (ho : IsOMinimal E)
    {A : Set (Coords k)} (hA : Definable E A) :
    intrinsicDimension E A = (k : WithBot ℕ) ↔ (interior A).Nonempty := by
  have h := intrinsic_dimension_full_iff_interior E ho hA
  change intrinsicDimension E A = (k : WithBot ℕ) ↔
    (@interior (Coords k) (Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ k) A).Nonempty at h
  rw [coordinateTopology_real] at h
  exact h

private theorem intrinsicDimension_cell_patch {k : ℕ}
    (ho : IsOMinimal E) (D : CylindricalDecomposition ℝ k)
    (hD : IsDefinableDecomposition E D) (c : D.1) {Q : Set (Coords k)}
    (hQ : Definable E Q) (hQo : IsOpen Q) (hCn : (c.val.carrier ∩ Q).Nonempty) :
    intrinsicDimension E (c.val.carrier ∩ Q) = (c.val.dimension : WithBot ℕ) := by
  obtain ⟨e, he, hi⟩ := cell_power_real D hD c
  let A := c.val.carrier ∩ Q
  let B : Set (Coords c.val.dimension) := {z | ∃ v : (univ : Set (Coords c.val.dimension)),
    z = v.val ∧ (e.symm v).val ∈ Q}
  have hA : Definable E A := dAnd (definable_cell_carrier hD c) hQ
  have hB : Definable E B := definable_chart_preimage hi hQ
  have hBo : IsOpen B := by
    let i := Homeomorph.Set.univ (Coords c.val.dimension)
    have hc : Continuous (fun z => (e.symm (i.symm z)).val) :=
      continuous_subtype_val.comp (e.symm.continuous.comp i.symm.continuous)
    convert hQo.preimage hc using 1
    ext z
    exact ⟨fun ⟨v, hv, h⟩ => by subst z; exact h, fun h => ⟨i.symm z, rfl, h⟩⟩
  let eA (x : A) : c.val.carrier := ⟨x.val, x.property.1⟩
  let j : A ≃ B :=
    { toFun := fun x => ⟨(e (eA x)).val,
        ⟨e (eA x), rfl, by simpa only [e.symm_apply_apply] using x.property.2⟩⟩
      invFun := fun y => ⟨(e.symm ⟨y.val, mem_univ _⟩).val,
        (e.symm ⟨y.val, mem_univ _⟩).property, by
          obtain ⟨v, hv, h⟩ := y.property
          have hv' : (⟨y.val, mem_univ _⟩ : (univ : Set (Coords c.val.dimension))) = v :=
            Subtype.ext hv
          rwa [hv']⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change (e.symm (e (eA x))).val = (eA x).val
        exact congrArg (fun a : c.val.carrier => a.val) (e.symm_apply_apply (eA x))
      right_inv := by
        intro y
        apply Subtype.ext
        change (e (e.symm ⟨y.val, mem_univ _⟩)).val = y.val
        exact congrArg (fun a : (univ : Set (Coords c.val.dimension)) => a.val)
          (e.apply_symm_apply ⟨y.val, mem_univ _⟩) }
  have hj : DefinableMap E (fun x => (j x).val) :=
    dRestrictedMap he hA inter_subset_left
  have hBn : B.Nonempty := by
    obtain ⟨x, hx⟩ := hCn
    exact ⟨(j ⟨x, hx⟩).val, (j ⟨x, hx⟩).property⟩
  exact (intrinsic_dimension_bijection E j hj).trans
    ((full_iff_interior_real ho hB).mpr (by rwa [hBo.interior_eq]))

private theorem exists_full_cell {k d : ℕ} (ho : IsOMinimal E)
    {A : Set (Coords k)} (hA : Definable E A)
    (hd : intrinsicDimension E A = (d : WithBot ℕ)) :
    ∃ (D : CylindricalDecomposition ℝ k), IsDefinableDecomposition E D ∧
      ∃ c : D.1, c.val.carrier ⊆ A ∧ c.val.dimension = d := by
  obtain ⟨D, hD, hcompat⟩ := one_marked (cell_decomposition E ho k) hA
  let C : Set (Cell ℝ k) := {c ∈ D.1 | c.carrier ⊆ A}
  let K : Set (WithBot ℕ) := (fun c : Cell ℝ k => (c.dimension : WithBot ℕ)) '' C
  have hK : K.Finite := ((decompositionFinite D).subset (show C ⊆ D.1 from fun _ h => h.1)).image _
  have hsup : sSup K = (d : WithBot ℕ) :=
    (intrinsic_dimension_decomposition E ho A D hD hcompat).symm.trans hd
  have hne : K.Nonempty := by
    by_contra! h
    rw [h, csSup_empty] at hsup
    exact WithBot.bot_ne_coe hsup
  have hm := hne.csSup_mem hK
  rw [hsup] at hm
  obtain ⟨c, hc, he⟩ := hm
  exact ⟨D, hD, ⟨c, hc.1⟩, hc.2, WithBot.coe_injective he⟩

set_option maxHeartbeats 1200000 in
/-- Full-dimensional definable subsets contain an open patch in local graph coordinates. -/
theorem fullDimension_flatPatch : fullDimensionFlatPatchStatement := by
  intro n d p E F T ho hT hF hFT hdim
  obtain ⟨D, hD, c, hcF, hcDim⟩ := exists_full_cell ho hF hdim
  obtain ⟨g, _, _⟩ := cell_power_real D hD c
  let x : Coords n := (g.symm ⟨0, mem_univ _⟩).val
  have hxC : x ∈ c.val.carrier := (g.symm ⟨0, mem_univ _⟩).property
  have hxT : x ∈ T := hFT (hcF hxC)
  obtain ⟨e, U, f, W, hchart⟩ := hT.2.2.2 x hxT
  obtain ⟨hU, hfu, hW, hxW, hgraph⟩ := hchart
  obtain ⟨s, hs, hsW⟩ := (nhds_coordinateBoxes x).mem_iff.mp (hW.mem_nhds hxW)
  let Q : Set (Coords n) := {z | ∀ i, s (.inl i) < z i ∧ z i < s (.inr i)}
  have hQ : Definable E Q := dCoordinateBox (s ∘ Sum.inl) (s ∘ Sum.inr)
  have hQo : IsOpen Q := by
    rw [show Q = univ.pi (fun i => Ioo (s (.inl i)) (s (.inr i))) by ext; simp only [Q, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo]
    ]
    exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hCdim := intrinsicDimension_cell_patch ho D hD c hQ hQo ⟨x, hxC, hs⟩
  rw [hcDim] at hCdim
  let R := F ∩ Q
  have hR : Definable E R := dAnd hF hQ
  let A := (ContinuousLinearMap.fst ℝ (Coords d) (Coords (n - d))).comp e.toContinuousLinearMap
  let B : Set (Coords d) := range fun z : R => A z.val
  have hA : DefinableMap E (fun z : R => A z.val) := dLinearMap hR A.toLinearMap
  have hB : Definable E B := definable_range hA
  have hAt (z : R) : A z.val ∈ U ∧ (e z.val).2 = f (A z.val) :=
    (hgraph _ (hsW z.property.2)).mp (hFT z.property.1)
  have hinj : Function.Injective (fun z : R => A z.val) := by
    intro j k hjk
    apply Subtype.ext
    apply e.injective
    apply Prod.ext hjk
    change (e j.val).2 = (e k.val).2
    exact (hAt j).2.trans ((congrArg f hjk).trans (hAt k).2.symm)
  let j : R ≃ B := Equiv.ofInjective _ hinj
  have hDim := intrinsic_dimension_bijection E j hA
  have hsub : c.val.carrier ∩ Q ⊆ R := inter_subset_inter_left Q hcF
  have hlow := intrinsic_dimension_mono E ho hsub
  have hFull : intrinsicDimension E B = (d : WithBot ℕ) :=
    le_antisymm (intrinsic_dimension_le_ambient E ho B)
      (hCdim.symm.le.trans (hlow.trans hDim.le))
  let V := interior B
  obtain ⟨q, hq⟩ := (full_iff_interior_real ho hB).mp hFull
  let y := (j.symm ⟨q, interior_subset hq⟩).val
  have hy : y ∈ R := (j.symm ⟨q, interior_subset hq⟩).property
  have hyq : A y = q := congrArg Subtype.val (j.apply_symm_apply ⟨q, interior_subset hq⟩)
  have hVU : V ⊆ U := fun r hr => by
    obtain ⟨z, rfl⟩ := interior_subset (s := B) hr
    exact (hAt z).1
  have hpatch (r : Coords d) (hr : r ∈ V) : e.symm (r, f r) ∈ R := by
    obtain ⟨z, hz⟩ := interior_subset (s := B) hr
    rw [← hz, ← (hAt z).2]
    change e.symm ((e z.val).1, (e z.val).2) ∈ R
    rw [Prod.mk.eta, e.symm_apply_apply]
    exact z.property
  refine ⟨y, e, U, f, W, V, hy.1, ⟨hU, hfu, hW, hsW hy.2, hgraph⟩,
    isOpen_interior, (show A y ∈ V by rw [hyq]; exact hq), hVU, fun r hr => ⟨hsW (hpatch r hr).2, (hpatch r hr).1⟩, ?_⟩
  let L : (Fin d ⊕ Fin (n - d) → ℝ) →ₗ[ℝ] Coords n :=
    e.symm.toLinearMap.comp (LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin (n - d)) ℝ ℝ).toLinearMap
  have dimg := dEx (dAnd (dLinearGraph L Sum.inl Sum.inr)
    (dPull (P := fun z => z ∈ R) hR Sum.inr))
  apply dCongr (dAnd (dPull (P := fun z => z ∈ V) (dInterior hB) Sum.inl) dimg)
  intro w
  let w₁ := w ∘ Sum.inl
  let w₂ := w ∘ Sum.inr
  change (∃ z : V, w₁ = z.val ∧ w₂ = f z.val) ↔
    w₁ ∈ V ∧ ∃ z : Coords n, z = e.symm (w₁,w₂) ∧ z ∈ R
  constructor
  · rintro ⟨z, hz, hh⟩
    refine ⟨hz.symm ▸ z.property, e.symm (w₁, w₂), rfl, ?_⟩
    rw [hh, ← hz]
    exact hpatch w₁ (hz.symm ▸ z.property)
  · rintro ⟨hv, z, rfl, hz⟩
    refine ⟨⟨w₁, hv⟩, rfl, ?_⟩
    have hh := (hAt ⟨e.symm (w₁,w₂), hz⟩).2
    change (e (e.symm (w₁, w₂))).2 = f (e (e.symm (w₁,w₂))).1 at hh
    rwa [e.apply_symm_apply] at hh


private theorem dLinearPreimage {ι κ : Type} [Fintype ι] [Fintype κ]
    (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) {Z : Set (κ → ℝ)} (hZ : Definable E Z) :
    Definable E (L ⁻¹' Z) := by
  apply dCongr (dEx (dAnd (dLinearGraph L Sum.inl Sum.inr)
    (dPull (P := fun x => x ∈ Z) hZ Sum.inr)))
  intro x
  change L x ∈ Z ↔ ∃ y, y = L x ∧ y ∈ Z
  simp

set_option maxHeartbeats 800000 in
/-- The local change of coordinates subtracts the graph on the entire cylinder. -/
theorem localGraph_flattening : localGraphFlatteningStatement := by
  intro n d p E T x e U V f W hchart hV hVU hpatch hf
  obtain ⟨_, hfd, _, _, hg⟩ := hchart
  let A := (ContinuousLinearMap.fst ℝ (Coords d) (Coords (n - d))).comp e.toContinuousLinearMap
  let B := (ContinuousLinearMap.snd ℝ (Coords d) (Coords (n - d))).comp e.toContinuousLinearMap
  let C := A ⁻¹' V
  let φ (z : Coords n) := e.symm (A z, B z - f (A z))
  let ψ (z : Coords n) := e.symm (A z, B z + f (A z))
  have hφ (z : Coords n) : e (φ z) = (A z, B z - f (A z)) := e.apply_symm_apply _
  have hψ (z : Coords n) : e (ψ z) = (A z, B z + f (A z)) := e.apply_symm_apply _
  have hAφ (z : Coords n) : A (φ z) = A z := by
    have hm := congrArg Prod.fst (hφ z)
    exact hm
  have hAψ (z : Coords n) : A (ψ z) = A z := by
    have hm := congrArg Prod.fst (hψ z)
    exact hm
  have hBφ (z : Coords n) : B (φ z) = B z - f (A z) := congrArg Prod.snd (hφ z)
  have hBψ (z : Coords n) : B (ψ z) = B z + f (A z) := congrArg Prod.snd (hψ z)
  have hCo : IsOpen C := hV.preimage A.continuous
  have hA : ContDiffOn ℝ (p : ℕ) A C := A.contDiff.contDiffOn
  have hB : ContDiffOn ℝ (p : ℕ) B C := B.contDiff.contDiffOn
  have hfA : ContDiffOn ℝ (p : ℕ) (fun z => f (A z)) C :=
    hfd.comp hA fun z hz => hVU hz
  have hφd : ContDiffOn ℝ (p : ℕ) φ C :=
    e.symm.contDiff.comp_contDiffOn (hA.prodMk (hB.sub hfA))
  have hψd : ContDiffOn ℝ (p : ℕ) ψ C :=
    e.symm.contDiff.comp_contDiffOn (hA.prodMk (hB.add hfA))
  let h : OpenPartialHomeomorph (Coords n) (Coords n) :=
    { toFun := φ
      invFun := ψ
      source := C
      target := C
      map_source' := fun z hz => show A (φ z) ∈ V by rwa [hAφ]
      map_target' := fun z hz => show A (ψ z) ∈ V by rwa [hAψ]
      left_inv' := fun z _ => by
        change e.symm (A (φ z), B (φ z) + f (A (φ z))) = z
        rw [hAφ, hBφ, sub_add_cancel]
        exact e.symm_apply_apply z
      right_inv' := fun z _ => by
        change e.symm (A (ψ z), B (ψ z) - f (A (ψ z))) = z
        rw [hAψ, hBψ, add_sub_cancel_right]
        exact e.symm_apply_apply z
      continuousOn_toFun := hφd.continuousOn
      continuousOn_invFun := hψd.continuousOn
      open_source := hCo
      open_target := hCo }
  refine ⟨h, rfl, rfl, hφd, hψd, ?_, ?_⟩
  · let Q := LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) ℝ ℝ
    let L₁ := A.toLinearMap.comp (LinearMap.fst ℝ (Coords n) (Coords n))
    let L₂ := A.toLinearMap.comp (LinearMap.snd ℝ (Coords n) (Coords n))
    let M₁ := B.toLinearMap.comp (LinearMap.fst ℝ (Coords n) (Coords n))
    let M₂ := B.toLinearMap.comp (LinearMap.snd ℝ (Coords n) (Coords n))
    let R := LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin (n - d)) ℝ ℝ
    let G := R.symm.toLinearMap.comp ((L₁.prod (M₁ - M₂)).comp Q.toLinearMap)
    let N := (L₁ - L₂).comp Q.toLinearMap
    have h0 : Definable E {u : Coords d | u = 0} := by
      apply dCongr (dFiniteAll fun i : Fin d => dPolynomialEq (E := E) (X i) 0)
      intro u
      simp only [eval_X, map_zero]
      exact ⟨fun h i => congrFun h i, funext⟩
    apply dCongr (dAnd (dLinearPreimage N h0) (dLinearPreimage G hf))
    intro q
    let a := q ∘ Sum.inl
    let b := q ∘ Sum.inr
    change (∃ z : C, a = z.val ∧ b = φ z.val) ↔
      A a - A b = 0 ∧ ∃ z : V, A a = z.val ∧ B a - B b = f z.val
    constructor
    · rintro ⟨z, hza, hzb⟩
      rw [hza, hzb, hAφ, hBφ]
      exact ⟨sub_self _, ⟨A z.val, z.property⟩, rfl, sub_sub_cancel _ _⟩
    · rintro ⟨hAeq, z, hz, hBeq⟩
      refine ⟨⟨a, (show A a ∈ V from hz.symm ▸ z.property)⟩, rfl, ?_⟩
      apply e.injective
      rw [hφ]
      apply Prod.ext
      · exact (sub_eq_zero.mp hAeq).symm
      · change B b = B a - f (A a)
        rw [hz, ← hBeq, sub_sub_cancel]
  · change φ '' ((T ∩ W) ∩ C) = _
    ext z
    constructor
    · rintro ⟨y, ⟨⟨hyT, hyW⟩, hyC⟩, rfl⟩
      refine ⟨A y, hyC, ?_⟩
      change e.symm (A y, 0) = e.symm (A y, B y - f (A y))
      rw [show B y = f (A y) from ((hg _ hyW).mp hyT).2, sub_self]
    · rintro ⟨q, hq, rfl⟩
      let y := e.symm (q, f q)
      have hAy : A y = q := congrArg Prod.fst (e.apply_symm_apply (q, f q))
      have hBy : B y = f q := congrArg Prod.snd (e.apply_symm_apply (q, f q))
      have hyU : A y ∈ U := by rw [hAy]; exact hVU hq
      refine ⟨y, ⟨⟨(hg _ (hpatch q hq)).mpr ⟨hyU, ?_⟩, hpatch q hq⟩,
        (show A y ∈ V by rwa [hAy])⟩, ?_⟩
      · change B y = f (A y)
        rw [hAy, hBy]
      · change e.symm (A y, B y - f (A y)) = _
        rw [hAy, hBy, sub_self]

end

end JointGeometry.GEO13
