import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.ODEDynamics.D13Unified.Ch06.CkDependence
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GraphCoordinates
import Mathlib.Analysis.Calculus.ContDiff.Bounds

noncomputable section
open Metric Filter Set
open scoped Manifold ContDiff Topology
namespace IndexGeometry.GEO12.Support.GraphCoordinates
set_option maxHeartbeats 1200000
open Geometry GraphPeak

abbrev E := (Space →L[ℝ] Space →L[ℝ] ℝ) × (Space →L[ℝ] Space →L[ℝ] Space)
variable {N : Manifold} {h : RiemannianMetric N} {ρ L : ℝ}
  {e : OpenPartialHomeomorph Space N} {W : Space → E} {C : ℕ → ℝ}

structure Bounds (h : RiemannianMetric N) (L ρ : ℝ) (e : OpenPartialHomeomorph Space N)
    (W : Space → E) (C : ℕ → ℝ) : Prop where
  sub : ball 0 ρ ⊆ e.source
  forward : ContMDiffOn 𝓘(ℝ, Space) N.model ∞ e (ball 0 ρ)
  backward : ContMDiffOn N.model 𝓘(ℝ, Space) ∞ e.symm (e '' ball 0 ρ)
  smooth : ContDiffOn ℝ ∞ W (ball 0 ρ)
  bound : ∀ k : ℕ, ∀ t ∈ ball 0 ρ, ‖iteratedFDeriv ℝ k W t‖ ≤ C k
  metric : ∀ t ∈ ball 0 ρ, ∀ v w, (W t).1 v w = scaledMetric h L e v w t
  hess : ∀ t ∈ ball 0 ρ, ∀ (l : Space →L[ℝ] ℝ) (v w : Space),
    let J := mfderiv 𝓘(ℝ, Space) N.model e t
    l ((W t).2 v w) =
        h.g (e t) (J w) (leviCivita h (gradient h (l ∘ e.symm)) (e t) (J v))
  lower : ∀ t ∈ ball 0 ρ, ∀ v, ‖v‖^2 ≤ 4 * (W t).1 v v
  upper : ∀ t ∈ ball 0 ρ, ∀ v, (W t).1 v v ≤ 4 * ‖v‖^2

def pull (e : OpenPartialHomeomorph Space N) (t : Space) (v : Tangent N (e t)) : Space :=
  mfderiv N.model 𝓘(ℝ, Space) e.symm (e t) v

private theorem post_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X → ℝ) (add : ∀ x y, A (x + y) = A x + A y)
    (smul : ∀ (c : ℝ) x, A (c • x) = c • A x) {b : ℝ} (hb : 0 ≤ b) (ha : ∀ z, ‖A z‖ ≤ b * ‖z‖)
    {f : Space → X} {t : Space} (hf : ContDiffAt ℝ ∞ f t) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (A ∘ f) t‖ ≤ b * ‖iteratedFDeriv ℝ k f t‖ :=
  let A : X →ₗ[ℝ] ℝ := { toFun := A, map_add' := add, map_smul' := smul }
  ((A.mkContinuous b ha).norm_iteratedFDeriv_comp_left hf (by simp)).trans
    (mul_le_mul_of_nonneg_right ((A.mkContinuous b ha).opNorm_le_bound hb ha) (norm_nonneg _))

namespace Bounds
variable (a : Bounds h L ρ e W C)
include a

theorem coeff (v w : Space) (k : ℕ) (t : Space) (ht : t ∈ ball 0 ρ) :
    ‖iteratedFDeriv ℝ k (scaledMetric h L e v w) t‖ ≤ C k * ‖v‖ * ‖w‖ := by
  let A : E → ℝ := fun z => z.1 v w
  have add (x y : E) : A (x + y) = A x + A y := rfl
  have smul (c : ℝ) (x : E) : A (c • x) = c • A x := rfl
  have ha (z : E) : ‖A z‖ ≤ ‖v‖ * ‖w‖ * ‖z‖ := by
    change ‖z.1 v w‖ ≤ _
    calc
      _ ≤ ‖z.1 v‖ * ‖w‖ := (z.1 v).le_opNorm _
      _ ≤ ‖z‖ * ‖v‖ * ‖w‖ := by
        gcongr
        exact (z.1.le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_fst_le z) (norm_nonneg _))
      _ = _ := by ring
  have eq : scaledMetric h L e v w =ᶠ[𝓝 t] A ∘ W := by
    filter_upwards [isOpen_ball.mem_nhds ht] with z hz
    exact (a.metric z hz v w).symm
  rw [(eq.iteratedFDeriv ℝ k).self_of_nhds]
  refine (post_bound (X := E) A add smul (b := ‖v‖ * ‖w‖) (by positivity) ha
    (a.smooth.contDiffAt (isOpen_ball.mem_nhds ht)) k).trans ?_
  rw [mul_assoc (C k), mul_comm (C k)]
  exact mul_le_mul_of_nonneg_left (a.bound k t ht) (by positivity)

theorem inverse {t : Space} (ht : t ∈ ball 0 ρ) (v : Tangent N (e t)) :
    mfderiv 𝓘(ℝ, Space) N.model e t
      (pull e t v) = v := by
  have hb := (a.backward.contMDiffAt
    ((e.isOpen_image_of_subset_source isOpen_ball a.sub).mem_nhds
      (mem_image_of_mem e ht))).mdifferentiableAt (by simp)
  have hf := (a.forward.contMDiffAt (isOpen_ball.mem_nhds
    (show e.symm (e t) ∈ ball 0 ρ by rwa [e.left_inv (a.sub ht)]))).mdifferentiableAt (by simp)
  have eq : e ∘ e.symm =ᶠ[𝓝 (e t)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source (a.sub ht))] with y hy
    exact e.right_inv hy
  have q := mfderiv_comp_apply (e t) hf hb v
  rw [eq.mfderiv_eq, mfderiv_id, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] at q
  let u : Space := mfderiv N.model 𝓘(ℝ, Space) e.symm (e t) v
  have aux (x : Space) (hx : x = t)
      (hh : tangentSpaceCast N.model (e t) (e x) v =
        mfderiv 𝓘(ℝ, Space) N.model e x u) :
      mfderiv 𝓘(ℝ, Space) N.model e t u = v := by
    subst x
    exact hh.symm
  exact aux _ (e.left_inv (a.sub ht)) q

theorem inverse_bound (hL : 0 < L) {t : Space} (ht : t ∈ ball 0 ρ)
    (v : Tangent N (e t)) :
    ‖(pull e t v)‖ ≤
      2 * (L * Real.sqrt (h.g (e t) v v)) := by
  have b := a.lower t ht (pull e t v)
  rw [a.metric t ht, scaledMetric, a.inverse ht v] at b
  have q := Real.sqrt_le_sqrt b
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL.le,
    show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]] at q
  exact q

theorem estimates (hL : 0 < L) (y : N) (hy : y ∈ e '' ball 0 ρ)
    (m : Plane →L[ℝ] ℝ) (hm : ‖m‖ ≤ 1/10) :
    let B := 4 + 8 * |C 0|
    let φ := fun x => (e.symm x).2 - m (e.symm x).1
    let speed := fun v => Real.sqrt (h.g y v v)
    (∀ v, ‖d φ y v‖ ≤ B * (L * speed v)) ∧
    (∀ v w, ‖h.g y w (leviCivita h (gradient h φ) y v)‖ ≤
      B * (L * speed v) * (L * speed w)) := by
  obtain ⟨t,ht,rfl⟩ := hy
  let l := ContinuousLinearMap.snd ℝ Plane ℝ - m.comp (ContinuousLinearMap.fst ℝ Plane ℝ)
  have hl (u : Space) : ‖l u‖ ≤ 2 * ‖u‖ := by
    change ‖u.2 - m u.1‖ ≤ _
    have b : ‖m u.1‖ ≤ 1 * ‖u‖ := (m.le_opNorm _).trans
      (mul_le_mul (by linarith) (norm_fst_le u) (norm_nonneg _) zero_le_one)
    linarith [norm_sub_le u.2 (m u.1), norm_snd_le u]
  let D := pull e t
  let r := fun v => L * Real.sqrt (h.g (e t) v v)
  have hr (v) : 0 ≤ r v := mul_nonneg hL.le (Real.sqrt_nonneg _)
  constructor
  · intro v
    have hb := (a.backward.contMDiffAt
      ((e.isOpen_image_of_subset_source isOpen_ball a.sub).mem_nhds
        (mem_image_of_mem e ht))).mdifferentiableAt (by simp)
    have hd : d (l ∘ e.symm) (e t) v = l (D v) := by
      unfold d
      rw [mfderiv_comp_apply _ l.differentiableAt.mdifferentiableAt hb,
        mfderiv_eq_fderiv, l.fderiv]
      rfl
    change ‖d (l ∘ e.symm) (e t) v‖ ≤ (4 + 8 * |C 0|) * r v
    rw [hd]
    calc
      _ ≤ 2 * (2 * r v) := (hl _).trans (by gcongr; exact a.inverse_bound hL ht v)
      _ ≤ _ := by rw [← mul_assoc]; gcongr; linarith [abs_nonneg (C 0)]
  · intro v w
    have eq := a.hess t ht l (D v) (D w)
    dsimp only at eq
    rw [a.inverse ht w, a.inverse ht v] at eq
    have hw := a.bound 0 t ht
    rw [norm_iteratedFDeriv_zero] at hw
    have hh : ‖(W t).2‖ ≤ |C 0| := (norm_snd_le _).trans (hw.trans (le_abs_self _))
    change ‖h.g (e t) w (leviCivita h (gradient h (l ∘ e.symm)) (e t) v)‖ ≤
      (4 + 8 * |C 0|) * r v * r w
    rw [← eq]
    calc
      _ ≤ 2 * ‖(W t).2 (D v) (D w)‖ := hl _
      _ ≤ 2 * (‖(W t).2‖ * ‖(D v : Space)‖ * ‖(D w : Space)‖) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (((W t).2 (D v)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((W t).2.le_opNorm _) (norm_nonneg _))
      _ ≤ 2 * (|C 0| * (2 * r v) * (2 * r w)) := by
        have := hr v
        have := hr w
        gcongr <;> exact a.inverse_bound hL ht _
      _ = 8 * |C 0| * r v * r w := by ring
      _ ≤ _ := by gcongr; linarith
end Bounds

theorem compare {z z₀ : E} (hd : ‖z - z₀‖ < 1/2)
    (h0 : ∀ v : Space, z₀.1 v v = @inner ℝ Plane _ v.1 v.1 + v.2*v.2)
    (v : Space) : ‖v‖^2 ≤ 4 * z.1 v v ∧ z.1 v v ≤ 4 * ‖v‖^2 := by
  have h : |z.1 v v - z₀.1 v v| ≤ 1/2 * ‖v‖ * ‖v‖ := by
    change ‖(z - z₀).1 v v‖ ≤ _
    refine (((z - z₀).1 v).le_opNorm v).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact ((z - z₀).1.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((norm_fst_le _).trans hd.le) (norm_nonneg _))
  rw [h0, real_inner_self_eq_norm_sq] at h
  have h1 := sq_le_sq' (by linarith [norm_nonneg v, norm_nonneg v.1]) (norm_fst_le v)
  have h2 := sq_le_sq' (by linarith [norm_nonneg v, norm_nonneg v.2]) (norm_snd_le v)
  have h3 : ‖v.2‖^2 = v.2 * v.2 := by rw [Real.norm_eq_abs, sq_abs, sq]
  have h4 : ‖v‖^2 ≤ ‖v.1‖^2 + ‖v.2‖^2 := by
    rw [Prod.norm_def]
    rcases le_total ‖v.1‖ ‖v.2‖ with hv|hv
    · rw [max_eq_right hv]; exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left hv]; exact le_add_of_nonneg_right (sq_nonneg _)
  constructor <;> nlinarith [abs_le.mp h |>.1, abs_le.mp h |>.2, sq_nonneg ‖v‖]

/-- The same disk works at all orders, including for a limiting scale parameter. -/
theorem uniform {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Type} [TopologicalSpace P] [CompactSpace P]
    (F : P → Space → X) (U : Set (P × Space)) (ho : IsOpen U)
    (hz : ∀ p, (p,0) ∈ U)
    (hc : ContinuousOn (fun q : P × Space => F q.1 q.2) U)
    (hj : ∀ k : ℕ, ContinuousOn (fun q : P × Space => iteratedFDeriv ℝ k (F q.1) q.2) U) :
    ∃ (r : ℝ) (K : ℕ → ℝ), 0 < r ∧ ∀ p t, t ∈ ball (0 : Space) r →
      (p,t) ∈ U ∧ (∀ k, ‖iteratedFDeriv ℝ k (F p) t‖ ≤ K k) ∧
      ‖F p t - F p 0‖ < 1/2 := by
  have hbase : Continuous (fun q : P × Space => F q.1 0) :=
    hc.comp_continuous (continuous_fst.prodMk continuous_const) (fun q => hz q.1)
  let V := {q : P × Space | ‖F q.1 q.2 - F q.1 0‖ < 1/2}
  have hop : IsOpen (U ∩ V) := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨hq,hv⟩
    exact inter_mem (ho.mem_nhds hq)
      (((hc.continuousAt (ho.mem_nhds hq)).sub hbase.continuousAt).norm
        (gt_mem_nhds hv))
  have hs : (univ : Set P) ×ˢ ({0} : Set Space) ⊆ U ∩ V := by
    rintro ⟨p,t⟩ ⟨_,ht⟩
    change t = 0 at ht
    subst t
    exact ⟨hz p, by norm_num [V]⟩
  obtain ⟨A,B,_,hb,ha,hb0,hsub⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton hop hs
  obtain ⟨r,hr,hrb⟩ := nhds_basis_closedBall.mem_iff.mp (hb.mem_nhds (hb0 (mem_singleton 0)))
  have sub : (univ : Set P) ×ˢ closedBall (0 : Space) r ⊆ U ∩ V :=
    fun _ hq => hsub ⟨ha hq.1, hrb hq.2⟩
  choose K hK using fun k => (isCompact_univ.prod (isCompact_closedBall (0 : Space) r)).exists_bound_of_continuousOn
    ((hj k).mono (sub.trans inter_subset_left))
  refine ⟨r,K,hr,fun p t ht => ?_⟩
  have hpt : (p,t) ∈ (univ : Set P) ×ˢ closedBall (0 : Space) r :=
    ⟨mem_univ _, ball_subset_closedBall ht⟩
  exact ⟨(sub hpt).1, fun k => hK k _ hpt, (sub hpt).2⟩

open scoped InnerProductSpace
open Module

theorem adapted (hn : N.dim = 3) (s : Sheet h) (p : s.S) :
    ∃ T : Space ≃ₗ[ℝ] Tangent N (s.f p),
    (∀ v w, h.g (s.f p) (T v) (T w) = @inner ℝ Plane _ v.1 w.1 + v.2*w.2) ∧
    (∀ v : Plane, ∃ w, mfderiv s.S.model N.model s.f p w = T (v,0)) ∧
    (∀ w, ∃ v : Plane, mfderiv s.S.model N.model s.f p w = T (v,0)) := by
  let x := s.f p
  let : FiniteDimensional ℝ (Tangent N x) := Module.Finite.of_basis (basis x)
  let cd : InnerProductSpace.Core ℝ (Tangent N x) :=
    { inner := fun v w => h.g x v w
      conj_inner_symm := fun v w => h.symm x w v
      re_inner_nonneg := fun v => by
        by_cases hv : v = 0
        · simp [hv]
        exact (h.positive x v hv).le
      add_left := by intros; rw [map_add, LinearMap.add_apply]
      smul_left := by intros; simp [map_smul]
      definite := fun v hh => by
        by_contra hv
        exact (h.positive x v hv).ne' hh }
  let := cd.toNormedAddCommGroup
  let := InnerProductSpace.ofCore cd.toCore
  let D : Tangent s.S p →ₗ[ℝ] Tangent N x := (mfderiv s.S.model N.model s.f p).toLinearMap
  let K := LinearMap.range D
  have hk : finrank ℝ K = 2 := by
    rw [show K = LinearMap.range D from rfl,
      LinearMap.finrank_range_of_inj (show Function.Injective D from s.embedded.1.2 p),
      finrank_eq_card_basis (basis p), Fintype.card_fin, s.dim]
  have hdim : finrank ℝ (Tangent N x) = 3 := by
    rw [finrank_eq_card_basis (basis x), Fintype.card_fin, hn]
  have ho := K.finrank_add_finrank_orthogonal
  rw [hk, hdim] at ho
  let A := (stdOrthonormalBasis ℝ Plane).equiv (stdOrthonormalBasis ℝ K)
    (finCongr (by simp [Plane, hk]))
  let B := (stdOrthonormalBasis ℝ ℝ).equiv (stdOrthonormalBasis ℝ Kᗮ)
    (finCongr (by rw [Module.finrank_self]; omega))
  let T := (A.toLinearEquiv.prodCongr B.toLinearEquiv).trans
    (K.prodEquivOfIsCompl Kᗮ K.isCompl_orthogonal)
  have eval (v : Space) : T v = (A v.1).val + (B v.2).val := rfl
  have horiz (v : Plane) : T (v,0) = (A v).val := by simp [eval]
  refine ⟨T, ?_, ?_, ?_⟩
  · intro v w
    change ⟪T v, T w⟫_ℝ = _
    rw [eval, eval, inner_add_left, inner_add_right, inner_add_right,
      (B w.2).property _ (A v.1).property, real_inner_comm (A w.1).val (B v.2).val,
      (B v.2).property _ (A w.1).property, add_zero, zero_add]
    change ⟪A v.1,A w.1⟫_ℝ + ⟪B v.2,B w.2⟫_ℝ = _
    rw [A.inner_map_map, B.inner_map_map, RCLike.inner_apply]
    simp [mul_comm]
  · intro v
    rw [horiz]
    exact (A v).property
  · intro w
    obtain ⟨v,hv⟩ := A.surjective (⟨D w,w,rfl⟩ : K)
    exact ⟨v, by rw [horiz, hv]; rfl⟩

theorem Bounds.vertical (a : Bounds h L ρ e W C) (hr : 0 < ρ) (hL : 0 < L)
    (s : Sheet h) (p : s.S) (T : Space ≃ₗ[ℝ] Tangent N (s.f p))
    (ht : ∀ w, ∃ v : Plane, mfderiv s.S.model N.model s.f p w = T (v,0))
    (he : e 0 = s.f p)
    (hd : ∀ v : Space, tangentSpaceCast N.model (e 0) (s.f p)
      (mfderiv 𝓘(ℝ, Space) N.model e 0 v) = L⁻¹ • T v) (w : Tangent s.S p) :
    (mfderiv s.S.model 𝓘(ℝ, Space) (e.symm ∘ s.f) p w : Space).2 = 0 := by
  have h0 : (0 : Space) ∈ ball 0 ρ := mem_ball_self hr
  have hb := (a.backward.contMDiffAt
    ((e.isOpen_image_of_subset_source isOpen_ball a.sub).mem_nhds
      (show s.f p ∈ e '' ball 0 ρ from ⟨0,h0,he⟩))).mdifferentiableAt (by simp)
  have hf := (s.embedded.1.1 p).mdifferentiableAt (by simp)
  let D (y : N) (v : Tangent N y) : Space := mfderiv N.model 𝓘(ℝ, Space) e.symm y v
  have inv (y : N) (hy : e 0 = y) (v : Tangent N y) :
      tangentSpaceCast N.model (e 0) y
        (mfderiv 𝓘(ℝ, Space) N.model e 0 (D y v)) = v := by
    subst y
    exact a.inverse h0 v
  obtain ⟨u,hu⟩ := ht w
  let v := mfderiv s.S.model N.model s.f p w
  have eq := inv (s.f p) he v
  rw [hd] at eq
  have eq' : D (s.f p) v = L • (u, (0 : ℝ)) := by
    apply T.injective
    rw [map_smul, ← hu]
    exact (inv_smul_eq_iff₀ hL.ne').mp eq
  rw [mfderiv_comp_apply p hb hf]
  change (D (s.f p) v).2 = 0
  rw [eq']
  simp


def Regular {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Type} [TopologicalSpace P] (F : P → Space → X) (U : Set (P × Space)) : Prop :=
  ContinuousOn (fun q : P × Space => F q.1 q.2) U ∧
  ∀ k : ℕ, ContinuousOn (fun q : P × Space => iteratedFDeriv ℝ k (F q.1) q.2) U

/-- A parametrization need not be injective. In particular one may use a finite
disjoint union of compact local frame parametrizations, with a scale in [0,1]. -/
structure Family (N : Manifold) (h : RiemannianMetric N) where
  P : Type
  [top : TopologicalSpace P]
  [compact : CompactSpace P]
  U : Set (P × Space)
  opened : IsOpen U
  zero : ∀ p, (p,0) ∈ U
  F : P → Space → E
  regular : Regular F U
  center : ∀ p (v : Space), (F p 0).1 v v = @inner ℝ Plane _ v.1 v.1 + v.2*v.2
  charts : ∀ (x : N) (T : Space ≃ₗ[ℝ] Tangent N x),
    (∀ v w, h.g x (T v) (T w) = @inner ℝ Plane _ v.1 w.1 + v.2*w.2) →
    ∀ L : ℝ, 1 ≤ L → ∃ (p : P) (e : OpenPartialHomeomorph Space N),
    let V := {t | (p,t) ∈ U}
    V ⊆ e.source ∧ e 0 = x ∧
    (∀ v : Space, tangentSpaceCast N.model (e 0) x
      (mfderiv 𝓘(ℝ, Space) N.model e 0 v) = L⁻¹ • T v) ∧
    (∀ z ∈ V, expGraph h x (L⁻¹ • T z) (e z)) ∧
    ContMDiffOn 𝓘(ℝ, Space) N.model ∞ e V ∧
    ContMDiffOn N.model 𝓘(ℝ, Space) ∞ e.symm (e '' V) ∧
    ContDiffOn ℝ ∞ (F p) V ∧
    (∀ t ∈ V, ∀ v w, (F p t).1 v w = scaledMetric h L e v w t) ∧
    (∀ t ∈ V, ∀ (l : Space →L[ℝ] ℝ) (v w : Space),
      let J := mfderiv 𝓘(ℝ, Space) N.model e t
      l ((F p t).2 v w) =
        h.g (e t) (J w) (leviCivita h (gradient h (l ∘ e.symm)) (e t) (J v)))

attribute [instance] Family.top Family.compact

theorem of_family (families : ∀ (M : Manifold), M.dim = 3 → Closed M →
    ∀ g : RiemannianMetric M, Nonempty (Family M g)) :
    IndexGeometry.GEO12.GraphCoordinates.coordinates := by
  intro M hm hc g
  obtain ⟨f⟩ := families M hm hc g
  obtain ⟨r,K,hr,hk⟩ := uniform (X := E) f.F f.U f.opened f.zero f.regular.1 f.regular.2
  refine ⟨r, 4 + 8 * |K 0|, K, hr, by positivity, ?_⟩
  intro s p L hL
  obtain ⟨T,hT,ht,hw⟩ := adapted hm s p
  obtain ⟨i,e,hs,h0,hd,hg,hf,hb,hW,hG,hH⟩ := f.charts (s.f p) T hT L hL
  have sub : ball (0 : Space) r ⊆ {t | (i,t) ∈ f.U} := fun t ht => (hk i t ht).1
  have comp (t) (ht : t ∈ ball (0 : Space) r) :=
    compare (z := f.F i t) (z₀ := f.F i 0) (hk i t ht).2.2 (f.center i)
  have a : Bounds g L r e (f.F i) K :=
    ⟨sub.trans hs, hf.mono sub, hb.mono (image_mono sub), hW.mono sub,
      fun k t ht => (hk i t ht).2.1 k, fun t ht => hG t (sub ht),
      fun t ht => hH t (sub ht), fun t ht v => (comp t ht v).1,
      fun t ht v => (comp t ht v).2⟩
  have hl := zero_lt_one.trans_le hL
  exact ⟨T,e,f.F i,hT,ht,a.sub,h0,fun z hz => hg z (sub hz),a.forward,a.backward,
    a.vertical hr hl s p T hw h0 hd,a.coeff,a.smooth,a.bound,
    fun t ht => ⟨a.metric t ht,a.hess t ht,a.lower t ht,a.upper t ht⟩,
    a.estimates hl⟩

section Scaling
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem radial_jet {f : Space → X} {U : Set Space} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (a b : ℝ) (k : ℕ) (t : Space) (ht : b • t ∈ U) :
    iteratedFDeriv ℝ k (fun z => a • f (b • z)) t =
      a • (b^k • iteratedFDeriv ℝ k f (b • t)) := by
  let D : Space →L[ℝ] Space := b • ContinuousLinearMap.id ℝ Space
  have op := ho.preimage D.continuous
  have hx : t ∈ D ⁻¹' U := ht
  have hx' : D t ∈ U := ht
  have hk : (k : WithTop ℕ∞) ≤ ∞ := by simp
  have h := ((hf.comp_continuousLinearMap D).contDiffAt (op.mem_nhds hx)).of_le hk
  have eq := D.iteratedFDerivWithin_comp_right hf ho.uniqueDiffOn op.uniqueDiffOn hx hk
  rw [iteratedFDerivWithin_eq_iteratedFDeriv op.uniqueDiffOn h hx,
    iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn
      ((hf.contDiffAt (ho.mem_nhds hx')).of_le hk) hx'] at eq
  change iteratedFDeriv ℝ k (a • (f ∘ D)) t = _
  rw [iteratedFDeriv_const_smul_apply h, eq]
  apply congrArg (a • ·)
  ext m
  simpa [D] using (iteratedFDeriv ℝ k f (b • t)).map_smul_univ (fun _ => b) m

theorem Regular.scale {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    {F : P → Space → X} {U : Set (P × Space)}
    (reg : Regular F U) (ho : IsOpen U)
    (hs : ∀ p, ContDiffOn ℝ ∞ (F p) {t | (p,t) ∈ U})
    {i : Q → P} (hi : Continuous i) {a b : Q → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Regular (fun q z => a q • F (i q) (b q • z))
      {w : Q × Space | (i w.1,b w.1 • w.2) ∈ U} := by
  let D := fun w : Q × Space => (i w.1,b w.1 • w.2)
  have hd : Continuous D := (hi.comp continuous_fst).prodMk
    ((hb.comp continuous_fst).smul continuous_snd)
  have hm : MapsTo D (D ⁻¹' U) U := fun _ h => h
  constructor
  · exact (ha.comp continuous_fst).continuousOn.smul (reg.1.comp hd.continuousOn hm)
  intro k
  apply ((ha.comp continuous_fst).continuousOn.smul
    (((hb.comp continuous_fst).pow k).continuousOn.smul
      ((reg.2 k).comp hd.continuousOn hm))).congr
  intro w hw
  exact radial_jet (ho.preimage (continuous_const.prodMk continuous_id))
    (hs (i w.1)) (a w.1) (b w.1) k w.2 hw

theorem Regular.add {P : Type} [TopologicalSpace P]
    {F G : P → Space → X} {U : Set (P × Space)}
    (f : Regular F U) (g : Regular G U)
    (hf : ∀ p t, (p,t) ∈ U → ContDiffAt ℝ ∞ (F p) t)
    (hg : ∀ p t, (p,t) ∈ U → ContDiffAt ℝ ∞ (G p) t) :
    Regular (fun p => F p + G p) U := by
  refine ⟨f.1.add g.1, fun k => ((f.2 k).add (g.2 k)).congr ?_⟩
  rintro ⟨p,t⟩ ht
  exact iteratedFDeriv_add_apply (i := k) ((hf p t ht).of_le (by simp))
    ((hg p t ht).of_le (by simp))

end Scaling

section Parameters

variable {P : Type} [TopologicalSpace P] {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {U : Set (P × Space)}

theorem Regular.post {F : P → Space → X} (reg : Regular F U)
    (hs : ∀ p t, (p,t) ∈ U → ContDiffAt ℝ ∞ (F p) t) (A : X →L[ℝ] Y) :
    Regular (fun p => A ∘ F p) U := by
  refine ⟨A.continuous.comp_continuousOn reg.1, ?_⟩
  intro k
  let D := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => Space) X Y A
  apply (D.continuous.comp_continuousOn (reg.2 k)).congr
  rintro ⟨p,t⟩ ht
  exact A.iteratedFDeriv_comp_left (hs p t ht) (by simp)

def dilate (b : ℝ) (W : Space → X × Y) (z : Space) : X × Y :=
  ((W (b • z)).1, b • (W (b • z)).2)

theorem smooth_dilate (b : ℝ) {W : Space → X × Y} {V : Set Space}
    (hs : ContDiffOn ℝ ∞ W V) :
    ContDiffOn ℝ ∞ (dilate b W) {z | b • z ∈ V} := by
  have h := hs.comp_continuousLinearMap (b • ContinuousLinearMap.id ℝ Space)
  exact h.fst.prodMk (h.snd.const_smul b)

abbrev Scale := Set.Icc (0 : ℝ) 1

def zoom (U : Set (P × Space)) : Set ((P × Scale) × Space) :=
  {q | (q.1.1, q.1.2.val • q.2) ∈ U}

theorem zoom_open (ho : IsOpen U) : IsOpen (zoom U) :=
  ho.preimage (show Continuous (fun q : (P × Scale) × Space =>
    (q.1.1, q.1.2.val • q.2)) by fun_prop)

theorem Regular.dilate {F : P → Space → X × Y} (reg : Regular F U)
    (ho : IsOpen U) (hs : ∀ p, ContDiffOn ℝ ∞ (F p) {z | (p,z) ∈ U}) :
    Regular (fun q : P × Scale => GraphCoordinates.dilate q.2.val (F q.1)) (zoom U) := by
  let A := (ContinuousLinearMap.fst ℝ X Y).prod (0 : X × Y →L[ℝ] Y)
  let B := (0 : X × Y →L[ℝ] X).prod (ContinuousLinearMap.snd ℝ X Y)
  let b : P × Scale → ℝ := fun q => q.2.val
  have hb : Continuous b := continuous_subtype_val.comp continuous_snd
  have atF (p t) (ht : (p,t) ∈ U) := (hs p).contDiffAt
    ((ho.preimage (continuous_const.prodMk continuous_id)).mem_nhds ht)
  have smooth (L : X × Y →L[ℝ] X × Y) (p) :
      ContDiffOn ℝ ∞ (L ∘ F p) {z | (p,z) ∈ U} :=
    L.contDiff.comp_contDiffOn (hs p)
  have scaled (L : X × Y →L[ℝ] X × Y) (a : P × Scale → ℝ)
      (q : P × Scale) (z) (hz : (q,z) ∈ zoom U) :
      ContDiffAt ℝ ∞ (fun t => a q • (L ∘ F q.1) (b q • t)) z := by
    have hh := ((smooth L q.1).comp_continuousLinearMap
      (b q • ContinuousLinearMap.id ℝ Space)).const_smul (a q)
    exact hh.contDiffAt (((ho.preimage (continuous_const.prodMk continuous_id)).preimage
      (b q • ContinuousLinearMap.id ℝ Space).continuous).mem_nhds hz)
  have ra := (reg.post atF A).scale ho (smooth A) continuous_fst
    (continuous_const (y := (1 : ℝ))) hb
  have rb := (reg.post atF B).scale ho (smooth B) continuous_fst hb hb
  have he : (fun q : P × Scale => (fun z => (1:ℝ) • (A ∘ F q.1) (b q • z)) +
      (fun z => b q • (B ∘ F q.1) (b q • z))) =
      (fun q : P × Scale => GraphCoordinates.dilate q.2.val (F q.1)) := by
    funext q z
    simp [A,B,b,GraphCoordinates.dilate,Prod.smul_mk]
  rw [← he]
  exact ra.add rb (scaled A fun _ => 1) (scaled B b)

end Parameters

structure Normal (h : RiemannianMetric N) (x : N) (T : Space ≃ₗ[ℝ] Tangent N x)
    (e : OpenPartialHomeomorph Space N) (W : Space → E) (V : Set Space) : Prop where
  sub : V ⊆ e.source
  center : e 0 = x
  derivative : ∀ v : Space, tangentSpaceCast N.model (e 0) x
      (mfderiv 𝓘(ℝ, Space) N.model e 0 v) = T v
  radial : ∀ z ∈ V, expGraph h x (T z) (e z)
  forward : ContMDiffOn 𝓘(ℝ, Space) N.model ∞ e V
  backward : ContMDiffOn N.model 𝓘(ℝ, Space) ∞ e.symm (e '' V)
  metric : ∀ t ∈ V, ∀ v w, (W t).1 v w = scaledMetric h 1 e v w t
  hess : ∀ t ∈ V, ∀ (l : Space →L[ℝ] ℝ) (v w : Space),
      let J := mfderiv 𝓘(ℝ, Space) N.model e t
      l ((W t).2 v w) =
        h.g (e t) (J w) (leviCivita h (gradient h (l ∘ e.symm)) (e t) (J v))

def contract (e : OpenPartialHomeomorph Space N) (L : ℝ) (hl : 0 < L) :=
  (Homeomorph.smulOfNeZero L hl.ne' : Space ≃ₜ Space).symm.toOpenPartialHomeomorph.trans e

theorem contract_D {z : Space} (hl : 0 < L)
    (hd : MDifferentiableAt 𝓘(ℝ, Space) N.model e (L⁻¹ • z)) (v : Space) :
    mfderiv 𝓘(ℝ, Space) N.model (contract e L hl) z v =
      mfderiv 𝓘(ℝ, Space) N.model e (L⁻¹ • z) (L⁻¹ • v : Space) := by
  let D := L⁻¹ • ContinuousLinearMap.id ℝ Space
  have hd' : MDifferentiableAt 𝓘(ℝ, Space) 𝓘(ℝ, Space) D z :=
    D.differentiableAt.mdifferentiableAt
  have he : mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) D z v = D v := by
    rw [mfderiv_eq_fderiv, D.fderiv]
    rfl
  exact (mfderiv_comp_apply z hd hd' v).trans
    (congrArg (mfderiv 𝓘(ℝ, Space) N.model e (D z)) he)

namespace Normal
variable {x : N} {T : Space ≃ₗ[ℝ] Tangent N x} {V : Set Space}
    (n : Normal h x T e W V)
include n

theorem metric_scale (hl : 0 < L) (ho : IsOpen V)
    {t : Space} (ht : L⁻¹ • t ∈ V) (v w : Space) :
    (W (L⁻¹ • t)).1 v w = scaledMetric h L (contract e L hl) v w t := by
  have hd := (n.forward.contMDiffAt (ho.mem_nhds ht)).mdifferentiableAt (by simp)
  let u := L⁻¹ • t
  let J := mfderiv 𝓘(ℝ, Space) N.model e u
  have hJ (a : Space) : mfderiv 𝓘(ℝ, Space) N.model (contract e L hl) t a =
      L⁻¹ • J a :=
    (contract_D hl hd a).trans (map_smul J _ (show TangentSpace 𝓘(ℝ, Space) u from a))
  rw [n.metric _ ht]
  change 1^2 * h.g (e u) (J v) (J w) =
    L^2 * h.g (e u) (mfderiv 𝓘(ℝ, Space) N.model (contract e L hl) t v)
      (mfderiv 𝓘(ℝ, Space) N.model (contract e L hl) t w)
  rw [hJ v, hJ w, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

theorem hess_scale (hl : 0 < L) (ho : IsOpen V)
    {t : Space} (ht : L⁻¹ • t ∈ V) (l : Space →L[ℝ] ℝ) (v w : Space) :
    let c := contract e L hl
    let J := mfderiv 𝓘(ℝ, Space) N.model c t
    l (L⁻¹ • (W (L⁻¹ • t)).2 v w) =
        h.g (c t) (J w) (leviCivita h (gradient h (l ∘ c.symm)) (c t) (J v)) := by
  have hd := (n.forward.contMDiffAt (ho.mem_nhds ht)).mdifferentiableAt (by simp)
  have eq : l ∘ (contract e L hl).symm = (L • l) ∘ e.symm := by
    funext y
    exact map_smul l L (e.symm y)
  dsimp only
  rw [eq, contract_D hl hd w, contract_D hl hd v]
  refine Eq.trans ?_ (n.hess _ ht (L • l) (L⁻¹ • v) (L⁻¹ • w))
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp

theorem derivative_scale (hl : 0 < L) (ho : IsOpen V) (h0 : (0 : Space) ∈ V) (v : Space) :
    let c := contract e L hl
    tangentSpaceCast N.model (c 0) x (mfderiv 𝓘(ℝ, Space) N.model c 0 v) = L⁻¹ • T v := by
  let D (z : Space) := tangentSpaceCast N.model (e z) x
    (mfderiv 𝓘(ℝ, Space) N.model e z (L⁻¹ • v : Space))
  have hd := (n.forward.contMDiffAt (ho.mem_nhds
    (show L⁻¹ • (0 : Space) ∈ V by rwa [smul_zero]))).mdifferentiableAt (by simp)
  refine (congrArg (tangentSpaceCast N.model ((contract e L hl) 0) x)
    (contract_D hl hd v)).trans ?_
  change D (L⁻¹ • (0 : Space)) = _
  rw [smul_zero]
  exact (n.derivative _).trans (map_smul T _ _)

end Normal

def Ortho (h : RiemannianMetric N) (x : N) (T : Space ≃ₗ[ℝ] Tangent N x) :=
  ∀ v w, h.g x (T v) (T w) = @inner ℝ Plane _ v.1 w.1 + v.2*w.2

theorem Normal.value_zero {x : N} {T : Space ≃ₗ[ℝ] Tangent N x} {V : Set Space}
    (n : Normal h x T e W V) (h0 : (0 : Space) ∈ V) (ht : Ortho h x T) (v : Space) :
    (W 0).1 v v = @inner ℝ Plane _ v.1 v.1 + v.2*v.2 := by
  have hc (y : N) (hy : y = x) (w : Tangent N y) :
      h.g y w w = h.g x (tangentSpaceCast N.model y x w) (tangentSpaceCast N.model y x w) := by
    subst y
    rfl
  rw [n.metric _ h0, scaledMetric, one_pow, one_mul, hc _ n.center, n.derivative, ht]

theorem family_of_normal {P : Type} [TopologicalSpace P] [CompactSpace P]
    (U : Set (P × Space)) (ho : IsOpen U) (hz : ∀ p, (p,0) ∈ U)
    (F : P → Space → E) (hr : Regular F U)
    (hs : ∀ p, ContDiffOn ℝ ∞ (F p) {z | (p,z) ∈ U})
    (center : ∀ p (v : Space), (F p 0).1 v v = @inner ℝ Plane _ v.1 v.1 + v.2*v.2)
    (charts : ∀ (x : N) (T : Space ≃ₗ[ℝ] Tangent N x), Ortho h x T →
      ∃ p e, Normal h x T e (F p) {z | (p,z) ∈ U}) :
    Nonempty (Family N h) := by
  refine ⟨⟨P × Scale, zoom U, zoom_open ho, ?_, fun q => dilate q.2.val (F q.1),
    hr.dilate ho hs, ?_, ?_⟩⟩
  · intro q
    change (q.1,q.2.val • (0 : Space)) ∈ U
    rw [smul_zero]; exact hz _
  · intro q v
    change (F q.1 (q.2.val • (0 : Space))).1 v v = _
    rw [smul_zero, center]
  intro x T ht L hL
  obtain ⟨p,e,n⟩ := charts x T ht
  have hl : 0 < L := by linarith
  let b : Scale := ⟨L⁻¹, inv_nonneg.mpr hl.le, inv_le_one_of_one_le₀ hL⟩
  let V := {z | (p,z) ∈ U}
  have op : IsOpen V := ho.preimage (continuous_const.prodMk continuous_id)
  let D := L⁻¹ • ContinuousLinearMap.id ℝ Space
  let c := contract e L hl
  refine ⟨(p,b), c, ?_, ?_, n.derivative_scale hl op (hz p), ?_, ?_, ?_,
    smooth_dilate _ (hs p), fun t ht => n.metric_scale hl op ht,
    fun t ht => n.hess_scale hl op ht⟩
  · exact fun z hz => ⟨mem_univ _, n.sub hz⟩
  · change e (L⁻¹ • (0 : Space)) = x
    rw [smul_zero, n.center]
  · intro z hz
    rw [← map_smul]
    exact n.radial (D z) hz
  · exact n.forward.comp D.contDiff.contMDiff.contMDiffOn (fun _ hz => hz)
  · have hh := (L • ContinuousLinearMap.id ℝ Space).contDiff.contMDiff.comp_contMDiffOn n.backward
    apply hh.mono
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨D z,hz,rfl⟩

/-- A compact parametrization covering the orthonormal frames over a set. -/
structure Patch (h : RiemannianMetric N) (K : Set N) where
  P : Type
  [top : TopologicalSpace P]
  [compact : CompactSpace P]
  U : Set (P × Space)
  opened : IsOpen U
  zero : ∀ p, (p,0) ∈ U
  F : P → Space → E
  regular : Regular F U
  smooth : ∀ p, ContDiffOn ℝ ∞ (F p) {z | (p,z) ∈ U}
  center : ∀ p (v : Space), (F p 0).1 v v = @inner ℝ Plane _ v.1 v.1 + v.2*v.2
  charts : ∀ x ∈ K, ∀ T : Space ≃ₗ[ℝ] Tangent N x, Ortho h x T →
      ∃ p e, Normal h x T e (F p) {z | (p,z) ∈ U}

attribute [instance] Patch.top Patch.compact

section Union
variable {ι : Type} {P : ι → Type} [∀ i, TopologicalSpace (P i)]
  {U : ∀ i, Set (P i × Space)}

def joined (U : ∀ i, Set (P i × Space)) : Set ((Σ i, P i) × Space) :=
  {z | (z.1.2,z.2) ∈ U z.1.1}

theorem joined_nhds (i : ι) (p : P i) (z : Space) :
    map (Prod.map (Sigma.mk i : P i → Σ i, P i) id) (𝓝 (p,z)) =
      𝓝 ((⟨i,p⟩ : Σ i, P i),z) :=
  (isOpenMap_sigmaMk.prodMap IsOpenMap.id).map_nhds_eq
    (continuous_sigmaMk.prodMap continuous_id).continuousAt

theorem joined_open (ho : ∀ i, IsOpen (U i)) : IsOpen (joined U) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨⟨i,p⟩,z⟩ hz
  rw [← joined_nhds]
  exact (ho i).mem_nhds (show (p,z) ∈ U i from hz)

theorem joined_cont {X : Type} [TopologicalSpace X]
    (ho : ∀ i, IsOpen (U i)) (f : (Σ i, P i) × Space → X)
    (hc : ∀ i, ContinuousOn (fun q : P i × Space => f (⟨i,q.1⟩, q.2)) (U i)) :
    ContinuousOn f (joined U) := by
  rintro ⟨⟨i,p⟩,z⟩ hz
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt, ← joined_nhds, tendsto_map'_iff]
  exact (hc i).continuousAt ((ho i).mem_nhds (show (p,z) ∈ U i from hz))

theorem Regular.joined {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ∀ i, P i → Space → X} (ho : ∀ i, IsOpen (U i))
    (hr : ∀ i, Regular (F i) (U i)) :
    Regular (fun p : Σ i, P i => F p.1 p.2) (GraphCoordinates.joined U) :=
  ⟨joined_cont ho _ fun i => (hr i).1, fun k => joined_cont ho _ fun i => (hr i).2 k⟩

end Union

theorem family_of_patches [CompactSpace N]
    (localCharts : ∀ x : N, ∃ K ∈ 𝓝 x, Nonempty (Patch h K)) :
    Nonempty (Family N h) := by
  choose K hk hp using localCharts
  obtain ⟨s,hcov⟩ := isCompact_univ.elim_finite_subcover
    (fun x => interior (K x)) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hk x)⟩)
  let a (i : s) := (hp i.val).some
  let U (i : s) := (a i).U
  let F (i : s) := (a i).F
  have ho (i : s) : IsOpen (U i) := (a i).opened
  refine family_of_normal (joined U) (joined_open ho) (fun p => (a p.1).zero p.2)
    (fun p => F p.1 p.2) (Regular.joined (F := F) ho (fun i => (a i).regular))
    (fun p => (a p.1).smooth p.2) (fun p => (a p.1).center p.2) ?_
  intro x T ht
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov (mem_univ x))
  let i : s := ⟨y,hy⟩
  obtain ⟨p,e,n⟩ := (a i).charts x (interior_subset hxy) T ht
  exact ⟨⟨i,p⟩,e,n⟩

section SmoothParameters
variable {X Y P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace P]
  {U : Set (X × Space)} {F : X × Space → Y}

theorem slice_jet (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ F U)
    (k : ℕ) (x : X) (z : Space) (hz : (x,z) ∈ U) :
    iteratedFDeriv ℝ k (fun t => F (x,t)) z =
      (iteratedFDeriv ℝ k F (x,z)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ X Space) := by
  let A := ContinuousLinearMap.inr ℝ X Space
  let a : X × Space := (x,0)
  let V := (fun y => a + y) ⁻¹' U
  have hv : IsOpen V := ho.preimage (continuous_const.add continuous_id)
  have hg : ContDiffOn ℝ ∞ (fun y => F (a+y)) V :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ h => h)
  have eq (y) : a + A y = (x,y) := by simp [a,A]
  have hy : A z ∈ V := by show a + A z ∈ U; rwa [eq]
  have op := hv.preimage A.continuous
  have hpre : z ∈ A ⁻¹' V := hy
  have hk : (k : WithTop ℕ∞) ≤ ∞ := by simp
  have hh := A.iteratedFDerivWithin_comp_right hg hv.uniqueDiffOn op.uniqueDiffOn hpre hk
  rw [iteratedFDerivWithin_eq_iteratedFDeriv op.uniqueDiffOn
    (((hg.comp_continuousLinearMap A).contDiffAt (op.mem_nhds hpre)).of_le hk) hpre,
    iteratedFDerivWithin_eq_iteratedFDeriv hv.uniqueDiffOn
      ((hg.contDiffAt (hv.mem_nhds hy)).of_le hk) hy,
    iteratedFDeriv_comp_add_left, eq] at hh
  simpa only [Function.comp_def, eq] using hh

theorem regular_of_joint (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ F U)
    {g : P → X} (hg : Continuous g) :
    Regular (fun p z => F (g p,z)) {q : P × Space | (g q.1,q.2) ∈ U} := by
  let A := Prod.map g (id : Space → Space)
  have ha : Continuous A := hg.prodMap continuous_id
  have hm : MapsTo A (A ⁻¹' U) U := fun _ h => h
  refine ⟨hf.continuousOn.comp ha.continuousOn hm, fun k => ?_⟩
  let D := ContinuousMultilinearMap.compContinuousLinearMapL (F := Y)
    (fun _ : Fin k => ContinuousLinearMap.inr ℝ X Space)
  have hc := ContinuousOn.continuousOn_iteratedFDeriv (k := k) hf ho (by simp)
  apply (D.continuous.comp_continuousOn (hc.comp ha.continuousOn hm)).congr
  intro q hq
  exact slice_jet ho hf k _ _ hq

end SmoothParameters

section Frames
variable {P Y : Type} [TopologicalSpace P] [CompactSpace P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

def matrices (g : P → Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ) : Set (P × (Space →L[ℝ] Y)) :=
  {q | ∀ v w : Space, g q.1 (q.2 v) (q.2 w) = @inner ℝ Plane _ v.1 w.1 + v.2*w.2}

theorem compact_matrices (g : P → Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (hc : Continuous (fun q : P × Y × Y => g q.1 q.2.1 q.2.2))
    (hp : ∀ p v, v ≠ 0 → 0 < g p v v) : IsCompact (matrices g) := by
  have cl : IsClosed (matrices g) := by
    unfold matrices
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro v
    apply isClosed_iInter
    intro w
    exact isClosed_eq (hc.comp (show Continuous (fun q : P × (Space →L[ℝ] Y) =>
      (q.1, q.2 v, q.2 w)) by fun_prop)) continuous_const
  have hs : IsCompact ((univ : Set P) ×ˢ sphere (0 : Y) 1) :=
    isCompact_univ.prod (isCompact_sphere _ _)
  have pos : ∃ c : ℝ, 0 < c ∧ ∀ p v, ‖v‖ = 1 → c ≤ g p v v := by
    by_cases hn : ((univ : Set P) ×ˢ sphere (0 : Y) 1).Nonempty
    · obtain ⟨⟨p,v⟩,hv,hmin⟩ := hs.exists_isMinOn (f := fun q : P × Y => g q.1 q.2 q.2) hn
        (hc.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd))).continuousOn
      refine ⟨g p v v,hp _ _ ?_,fun p w hw => hmin (a := (p,w)) ⟨mem_univ _, ?_⟩⟩
      · have hh : v ∈ sphere (0 : Y) 1 := hv.2
        intro he
        simp [he] at hh
      · simpa [mem_sphere] using hw
    · exact ⟨1,one_pos,fun p v hv => (hn ⟨(p,v),mem_univ _,by simpa [mem_sphere] using hv⟩).elim⟩
  obtain ⟨c,hc',hmin⟩ := pos
  refine (isCompact_univ.prod (isCompact_closedBall (0 : Space →L[ℝ] Y)
    (Real.sqrt (2/c)))).of_isClosed_subset cl ?_
  rintro ⟨p,A⟩ hA
  refine ⟨mem_univ _, ?_⟩
  change A ∈ closedBall (0 : Space →L[ℝ] Y) _
  rw [mem_closedBall, dist_zero_right]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
  intro v hv
  by_cases hz : A v = 0
  · rw [hz, norm_zero]; exact Real.sqrt_nonneg _
  have ht := hmin p _ (norm_smul_inv_norm (𝕜 := ℝ) hz)
  have ha : g p (A v) (A v) = @inner ℝ Plane _ v.1 v.1 + v.2*v.2 := hA v v
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ha,
    real_inner_self_eq_norm_sq] at ht
  have hn := norm_pos_iff.mpr hz
  have hn1 := (norm_fst_le v).trans hv.le
  have hn2 := (norm_snd_le v).trans hv.le
  have hsq : ‖v.2‖^2 = v.2 * v.2 := by rw [Real.norm_eq_abs, sq_abs, sq]
  have hb : ‖v.1‖ ^ 2 + v.2 * v.2 ≤ 2 := by
    nlinarith [norm_nonneg v.1,norm_nonneg v.2]
  apply Real.le_sqrt (norm_nonneg _) (by positivity) |>.mpr
  rw [le_div_iff₀ hc']
  simp only [RCLike.ofReal_real_eq_id, id_eq] at ht
  field_simp at ht
  nlinarith

end Frames

abbrev MatrixParam (N : Manifold) := Model N × (Space →L[ℝ] Model N)

def coordMetric (h : RiemannianMetric N) {K : Set N}
    (J : ∀ x : K, Tangent N x.val ≃ₗ[ℝ] Model N) (x : K) :=
  (h.g x.val).compl₁₂ (J x).symm.toLinearMap (J x).symm.toLinearMap

def matrixOf {x : N} (J : Tangent N x ≃ₗ[ℝ] Model N)
    (T : Space ≃ₗ[ℝ] Tangent N x) : Space →L[ℝ] Model N :=
  (T.trans J).toLinearMap.toContinuousLinearMap

theorem matrix_frame (hn : N.dim = 3) {K : Set N}
    (J : ∀ x : K, Tangent N x.val ≃ₗ[ℝ] Model N)
    (x : K) (A : Space →L[ℝ] Model N) (ha : (x,A) ∈ matrices (coordMetric h J)) :
    ∃ T : Space ≃ₗ[ℝ] Tangent N x.val, Ortho h x.val T ∧ matrixOf (J x) T = A := by
  let B := (J x).symm.toLinearMap.comp A.toLinearMap
  have eq (v w : Space) : h.g x.val (B v) (B w) =
      @inner ℝ Plane _ v.1 w.1 + v.2*w.2 := ha v w
  have hi : Function.Injective B := by
    apply (injective_iff_map_eq_zero B).mpr
    intro v hv
    have hh := eq v v
    rw [hv,map_zero,real_inner_self_eq_norm_sq] at hh
    have h₁ : ‖v.1‖ = 0 := by nlinarith [sq_nonneg v.2]
    have h₂ : v.2 = 0 := by nlinarith [sq_nonneg ‖v.1‖]
    exact Prod.ext (norm_eq_zero.mp h₁) h₂
  let : FiniteDimensional ℝ (Tangent N x.val) := Module.Finite.of_basis (basis x.val)
  have hr : Module.finrank ℝ Space = Module.finrank ℝ (Tangent N x.val) := by
    rw [Module.finrank_eq_card_basis (basis x.val)]
    simp [Space,Plane,hn,Module.finrank_prod]
  have hb := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hi
  refine ⟨LinearEquiv.ofBijective B ⟨hi,hb⟩,eq,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  exact (J x).apply_symm_apply (A v)

theorem patch_of_joint (hn : N.dim = 3) {K : Set N} (hk : IsCompact K)
    (J : ∀ x : K, Tangent N x.val ≃ₗ[ℝ] Model N)
    (hc : Continuous (fun q : K × Model N × Model N =>
      coordMetric h J q.1 q.2.1 q.2.2))
    (a : K → Model N) (ha : Continuous a)
    (U : Set (MatrixParam N × Space)) (ho : IsOpen U)
    (F : MatrixParam N × Space → E) (hf : ContDiffOn ℝ ∞ F U)
    (charts : ∀ x : K, ∀ T : Space ≃ₗ[ℝ] Tangent N x.val, Ortho h x.val T →
      let q := (a x, matrixOf (J x) T)
      (q,0) ∈ U ∧ ∃ e, Normal h x.val T e (fun z => F (q,z)) {z | (q,z) ∈ U}) :
    Nonempty (Patch h K) := by
  let := isCompact_iff_compactSpace.mp hk
  let S := matrices (coordMetric h J)
  have hs : IsCompact S := compact_matrices _ hc fun p v hv =>
    h.positive p.val ((J p).symm v) (fun he => hv ((J p).symm.injective (he.trans (map_zero _).symm)))
  let := isCompact_iff_compactSpace.mp hs
  let i : S → MatrixParam N := fun s => (a s.val.1,s.val.2)
  have hi : Continuous i := (ha.comp continuous_subtype_val.fst).prodMk continuous_subtype_val.snd
  let V := {q : S × Space | (i q.1,q.2) ∈ U}
  have op : IsOpen V := ho.preimage (hi.prodMap continuous_id)
  have data (s : S) : (i s,0) ∈ U ∧
      ∀ v : Space, (F (i s,0)).1 v v = @inner ℝ Plane _ v.1 v.1 + v.2*v.2 := by
    obtain ⟨T,ht,eq⟩ := matrix_frame hn J s.val.1 s.val.2 s.property
    have hh := charts s.val.1 T ht
    dsimp only at hh
    rw [eq] at hh
    obtain ⟨h0,e,n⟩ := hh
    exact ⟨h0,n.value_zero h0 ht⟩
  refine ⟨⟨S,V,op,fun s => (data s).1,fun s z => F (i s,z),regular_of_joint ho hf hi,
    ?_,fun s => (data s).2,?_⟩⟩
  · intro s
    exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h)
  · intro x hx T ht
    let p : K := ⟨x,hx⟩
    have hm : (p,matrixOf (J p) T) ∈ S := by
      intro v w
      change h.g p.val ((J p).symm (J p (T v))) ((J p).symm (J p (T w))) = _
      rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
      exact ht v w
    obtain ⟨e,n⟩ := (charts p T ht).2
    exact ⟨⟨_,hm⟩,e,n⟩

open Transport.Native

def axes (a x : N) (hx : x ∈ (extChartAt N.model a).source) :
    Tangent N x ≃ₗ[ℝ] Model N :=
  (isInvertible_mfderiv_extChartAt hx).choose.toLinearEquiv

theorem axes_apply (a x : N) (hx : x ∈ (extChartAt N.model a).source)
    (v : Tangent N x) : axes a x hx v = components a x v := by
  exact DFunLike.congr_fun (isInvertible_mfderiv_extChartAt hx).choose_spec v

theorem axes_symm_basis (a x : N) (hx : x ∈ (extChartAt N.model a).source)
    (i : Fin N.dim) : (axes a x hx).symm (Pi.single i 1) = coordField a i x := by
  apply (axes a x hx).injective
  rw [LinearEquiv.apply_symm_apply, axes_apply]
  unfold coordField extend components
  symm
  refine ((isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mp rfl).symm.trans ?_
  rw [mfderiv_extChartAt_self]
  simp [basis]
  rfl

theorem metric_expansion {a x : N} (hx : x ∈ (extChartAt N.model a).source)
    (v w : Model N) :
    h.g x ((axes a x hx).symm v) ((axes a x hx).symm w) =
      ∑ i, ∑ j, v i * (w j * h.g x (coordField a i x) (coordField a j x)) := by
  have expand (u : Model N) :
      (axes a x hx).symm u = ∑ i, u i • coordField a i x := by
    have hu : u = ∑ i, u i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu, map_sum]
    simp only [map_smul, axes_symm_basis]
  rw [expand, expand]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem metric_continuous (h : RiemannianMetric N) (a : N) {K : Set N}
    (hk : K ⊆ (extChartAt N.model a).source) :
    Continuous (fun q : K × Model N × Model N =>
      coordMetric h (fun x : K => axes a x.val (hk x.property)) q.1 q.2.1 q.2.2) := by
  have hc (i j : Fin N.dim) : Continuous (fun q : K × Model N × Model N =>
      h.g q.1.val (coordField a i q.1.val) (coordField a j q.1.val)) :=
    (h.smooth _ (isOpen_extChartAt_source a) _ _ (extend_smooth a (basis a i))
      (extend_smooth a (basis a j))).continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_fst) (fun q => hk q.1.property)
  change Continuous (fun q : K × Model N × Model N =>
    h.g q.1.val ((axes a q.1.val (hk q.1.property)).symm q.2.1)
      ((axes a q.1.val (hk q.1.property)).symm q.2.2))
  simp_rw [metric_expansion]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply i).comp continuous_snd.fst).mul
      (((continuous_apply j).comp continuous_snd.snd).mul (hc i j))

/-- The center and the frame are expressed in a single ambient chart at a.
The open set for joint smoothness can depend on that chart. -/
def LocalNormal (h : RiemannianMetric N) (a : N) : Prop :=
  ∃ O ∈ 𝓝 a, ∃ (U : Set (MatrixParam N × Space)) (F : MatrixParam N × Space → E),
  IsOpen U ∧ ContDiffOn ℝ ∞ F U ∧
  ∀ x ∈ O, ∀ hx : x ∈ (extChartAt N.model a).source,
  ∀ T : Space ≃ₗ[ℝ] Tangent N x, Ortho h x T →
    let q := (extChartAt N.model a x, matrixOf (axes a x hx) T)
    (q,0) ∈ U ∧ ∃ e, Normal h x T e (fun z => F (q,z)) {z | (q,z) ∈ U}

theorem of_local (loc : ∀ (M : Manifold), M.dim = 3 → Closed M →
    ∀ (g : RiemannianMetric M) (a : M), LocalNormal g a) :
    IndexGeometry.GEO12.GraphCoordinates.coordinates := by
  apply of_family
  intro M hm hc g
  let := hc.1
  apply family_of_patches
  intro a
  obtain ⟨O,hO,U,F,ho,hf,ch⟩ := loc M hm hc g a
  obtain ⟨K,hk,ha,hs⟩ := exists_compact_subset
    (isOpen_interior.inter (isOpen_extChartAt_source (I := M.model) a))
    (show a ∈ interior O ∩ (extChartAt M.model a).source from
      ⟨mem_interior_iff_mem_nhds.mpr hO,mem_extChartAt_source _⟩)
  have hk' := hs.trans inter_subset_right
  refine ⟨K,mem_interior_iff_mem_nhds.mp ha,patch_of_joint hm hk
    (fun x => axes a x.val (hk' x.property)) (metric_continuous g a hk')
    (fun x => extChartAt M.model a x.val)
    ((continuousOn_extChartAt a).mono hk').domRestrict U ho F hf ?_⟩
  exact fun x => ch x.val (interior_subset (hs x.property).1) (hk' x.property)

namespace Spray
open D13Unified D13Unified.Ch06.StateDerivative D13Unified.Ch06.C1Dependence
open Specs.D13Unified.Ch01.AutonomousParameters

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem stationary (f : AutonomousODE X) (hf : ContDiffOn ℝ 1 f.eval f.domain)
    {x : X} (hx : x ∈ f.domain) (he : f.eval x = 0) (t : ℝ) :
    t ∈ (flowInterval f x).carrier ∧ flow f t x = x := by
  obtain ⟨_,_,_,_,_,hu,_⟩ := ODE.canonical_solution f.toODE
    (f.locallyLipschitzInState_of_contDiffOn hf) 0 x hx
  let I : OpenTimeInterval := ⟨⟨univ,univ_nonempty,ordConnected_univ⟩,isOpen_univ⟩
  have hd (s : ℝ) : HasDerivAt (fun _ : ℝ => x) (f.eval x) s := by
    rw [he]
    exact hasDerivAt_const _ _
  obtain ⟨hI,hx'⟩ := hu I (fun _ => x)
    ⟨⟨contDiffOn_const,fun _ _ => hx,fun s _ => hd s⟩,mem_univ _,rfl⟩
  exact ⟨hI (mem_univ t),hx' (mem_univ t)⟩

theorem variation (f : AutonomousODE X) (hf : ContDiffOn ℝ 1 f.eval f.domain)
    {x : X} (hx : x ∈ f.domain) (he : f.eval x = 0)
    (B : X →L[ℝ] X) (hb : HasFDerivAt f.eval B x) (hn : ∀ v, B (B v) = 0) :
    HasFDerivAt (flow f 1) (ContinuousLinearMap.id ℝ X + B) x := by
  let Y (t : ℝ) := ContinuousLinearMap.id ℝ X + t • B
  have hconst : (fun r => (coefficient f x r).comp (Y r)) = fun _ : ℝ => B := by
    funext r
    have h : coefficient f x r = B := by
      change fderiv ℝ f.eval (flow f r x) = B
      rw [(stationary f hf hx he r).2,hb.fderiv]
    rw [h]
    ext v
    simp [Y, hn]
  have hv : IsVariation f x 0 1 Y := by
    refine ⟨(continuous_const.add (continuous_id.smul continuous_const)).continuousOn, ?_⟩
    intro t _
    rw [hconst, intervalIntegral.integral_const]
    simp [Y]
  have hh := state_derivative f hf x hx 0 1 (left_mem_Icc.mpr zero_le_one)
    (fun t _ => (stationary f hf hx he t).1) Y hv 1 (right_mem_Icc.mpr zero_le_one)
  simpa [Y] using hh

theorem smooth_flow (f : AutonomousODE X) (hf : ContDiffOn ℝ ∞ f.eval f.domain) :
    IsOpen (flowDomain f) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × X => flow f q.1 q.2) (flowDomain f) := by
  have h1 : ContDiffOn ℝ 1 f.eval f.domain := hf.of_le (by simp)
  refine ⟨isOpen_flowDomain f h1, ?_⟩
  rw [contDiffOn_infty]
  intro k
  exact (Ch06.CkDependence.autonomous_joint_ck (k+1) (Nat.succ_pos k) f
    (hf.of_le (by simp))).of_le (by exact_mod_cast Nat.le_succ k)

structure Coeff (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  U : Set X
  op : IsOpen U
  Γ : X → X →L[ℝ] X →L[ℝ] X
  smooth : ContDiffOn ℝ ∞ Γ U

namespace Coeff
variable (c : Coeff X)

def rhs (q : X × X) := (q.2, -(c.Γ q.1 q.2 q.2))

omit [FiniteDimensional ℝ X] in
theorem smooth_rhs : ContDiffOn ℝ ∞ c.rhs (Prod.fst ⁻¹' c.U) := by
  have h : ContDiffOn ℝ ∞ (fun q : X × X => c.Γ q.1) (Prod.fst ⁻¹' c.U) :=
    c.smooth.comp contDiffOn_fst (fun _ h => h)
  exact contDiffOn_snd.prodMk ((h.clm_apply contDiffOn_snd).clm_apply contDiffOn_snd).neg

def ode : AutonomousODE (X × X) where
  domain := Prod.fst ⁻¹' c.U
  isOpen_domain := c.op.preimage continuous_fst
  field := fun q => c.rhs q.val
  continuous_field := c.smooth_rhs.continuousOn.domRestrict

omit [FiniteDimensional ℝ X] in
theorem eval {q : X × X} (hq : q.1 ∈ c.U) : c.ode.eval q = c.rhs q := by
  simp [AutonomousODE.eval, autonomousEvalValue, ode, hq]

omit [FiniteDimensional ℝ X] in
theorem smooth_eval : ContDiffOn ℝ ∞ c.ode.eval c.ode.domain :=
  c.smooth_rhs.congr (fun _ h => c.eval h)

theorem c1 : ContDiffOn ℝ 1 c.ode.eval c.ode.domain := c.smooth_eval.of_le (by simp)

def B (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : X × X →L[ℝ] X × X :=
  (ContinuousLinearMap.snd ℝ X X).prod 0

omit [FiniteDimensional ℝ X] in
theorem deriv_zero {x : X} (hx : x ∈ c.U) :
    HasFDerivAt c.ode.eval (B X) (x,0) := by
  have h := ((c.smooth.contDiffAt (c.op.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hΓ := h.comp (x, (0 : X)) (ContinuousLinearMap.fst ℝ X X).hasFDerivAt
  have hv := (ContinuousLinearMap.snd ℝ X X).hasFDerivAt (x := (x,(0:X)))
  have hh := hv.prodMk ((hΓ.clm_apply hv).clm_apply hv).neg
  have eq : c.ode.eval =ᶠ[𝓝 (x,(0:X))] c.rhs := by
    filter_upwards [c.ode.isOpen_domain.mem_nhds (show (x,(0:X)) ∈ c.ode.domain from hx)]
      with q hq using c.eval hq
  apply HasFDerivAt.congr_of_eventuallyEq _ eq
  simpa [B,rhs,Function.comp_def] using! hh

theorem rest {x : X} (hx : x ∈ c.U) (t : ℝ) :
    t ∈ (flowInterval c.ode (x,0)).carrier ∧ flow c.ode t (x,0) = (x,0) :=
  stationary _ c.c1 hx (by rw [c.eval hx]; simp [rhs]) t

def endpoint (q : X × X) : X × X := (q.1, (flow c.ode 1 q).1)

def shear (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (X × X) ≃L[ℝ] (X × X) where
  toFun q := (q.1, q.1 + q.2)
  invFun q := (q.1, q.2 - q.1)
  left_inv := by intro q; simp
  right_inv := by intro q; simp
  map_add' := by intros; simp; abel
  map_smul' := by intros; simp [smul_add]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem endpoint_deriv {x : X} (hx : x ∈ c.U) :
    HasFDerivAt c.endpoint (shear X).toContinuousLinearMap (x,0) := by
  have hh := variation c.ode c.c1 (x := (x,0)) hx
    (by rw [c.eval hx]; simp [rhs]) (B X) (c.deriv_zero hx) (by intro v; simp [B])
  let p := ContinuousLinearMap.fst ℝ X X
  exact p.hasFDerivAt.prodMk (p.hasFDerivAt.comp _ hh)

def domain : Set (X × X) := {q | (1,q) ∈ flowDomain c.ode}

theorem domain_open : IsOpen c.domain :=
  (smooth_flow _ c.smooth_eval).1.preimage (continuous_const.prodMk continuous_id)

theorem endpoint_smooth : ContDiffOn ℝ ∞ c.endpoint c.domain :=
  contDiffOn_fst.prodMk (((smooth_flow _ c.smooth_eval).2.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h)).fst)

theorem joint_inverse {x : X} (hx : x ∈ c.U) :
    ∃ d : OpenPartialHomeomorph (X × X) (X × X),
      (x,0) ∈ d.source ∧ d.source ⊆ c.domain ∧ (⇑d = c.endpoint) ∧
      ContDiffOn ℝ ∞ d d.source ∧ ContDiffOn ℝ ∞ d.symm d.target := by
  let := FiniteDimensional.complete ℝ X
  have hm : (x,(0:X)) ∈ c.domain := ⟨hx,(c.rest hx 1).1⟩
  have h := c.endpoint_smooth.contDiffAt (c.domain_open.mem_nhds hm)
  have hd := c.endpoint_deriv hx
  let e := h.toOpenPartialHomeomorph c.endpoint hd (by simp)
  have he : (x,(0:X)) ∈ e.source := h.mem_toOpenPartialHomeomorph_source hd (by simp)
  let V := {q | (fderiv ℝ c.endpoint q).IsInvertible}
  have hv : V ∈ 𝓝 (x,(0:X)) := by
    have hi : (fderiv ℝ c.endpoint (x,0)).IsInvertible :=
      ⟨shear X, hd.fderiv.symm⟩
    exact (c.endpoint_smooth.continuousOn_fderiv_of_isOpen c.domain_open (by simp)
      |>.continuousAt (c.domain_open.mem_nhds hm)) hi.eventually_nhds
  let d := e.restrOpen (c.domain ∩ interior V) (c.domain_open.inter isOpen_interior)
  have hs : d.source ⊆ c.domain := fun _ hq => hq.2.1
  refine ⟨d,⟨he,hm,mem_interior_iff_mem_nhds.mpr hv⟩,hs,rfl,c.endpoint_smooth.mono hs,?_⟩
  intro y hy
  have hy' := d.map_target hy
  have hv' : (fderiv ℝ c.endpoint (d.symm y)).IsInvertible := show d.symm y ∈ V from interior_subset hy'.2.2
  obtain ⟨A,hA⟩ := hv'
  have hf := c.endpoint_smooth.contDiffAt (c.domain_open.mem_nhds (hs hy'))
  have hh := (hf.differentiableAt (by simp)).hasFDerivAt
  rw [← hA] at hh
  exact (d.contDiffAt_symm hy hh hf).contDiffWithinAt

theorem traj {q : X × X} (hq : q ∈ c.domain) :
    let γ := fun t => flow c.ode t q
    γ 0 = q ∧ ContDiffOn ℝ 1 γ (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      (γ t).1 ∈ c.U ∧ HasDerivAt γ (c.rhs (γ t)) t := by
  have hi := flow_ivp c.ode c.c1 (ξ := q) hq.1
  have hsub : Icc (0 : ℝ) 1 ⊆ (flowInterval c.ode q).carrier :=
    (flowInterval c.ode q).ordConnected.out hi.2.1 hq.2
  refine ⟨hi.2.2, hi.1.1.mono hsub, fun t ht => ?_⟩
  have hx : (flow c.ode t q).1 ∈ c.U := hi.1.2.1 t (hsub ht)
  refine ⟨hx, ?_⟩
  rw [← c.eval hx]
  exact hi.1.2.2 t (hsub ht)

end Coeff

/-- Restriction of a base-preserving local homeomorphism to a single fiber. -/
def slice (d : OpenPartialHomeomorph (X × X) (X × X))
    (hd : ∀ q, (d q).1 = q.1) (x : X) : OpenPartialHomeomorph X X where
  toFun v := (d (x,v)).2
  invFun y := (d.symm (x,y)).2
  source := {v | (x,v) ∈ d.source}
  target := {y | (x,y) ∈ d.target}
  map_source' := by
    intro v hv
    change (x,(d (x,v)).2) ∈ d.target
    have e : (x,(d (x,v)).2) = d (x,v) := Prod.ext (hd (x,v)).symm rfl
    rw [e]
    exact d.map_source hv
  map_target' := by
    intro y hy
    change (x,(d.symm (x,y)).2) ∈ d.source
    have e : x = (d.symm (x,y)).1 :=
      (congrArg Prod.fst (d.right_inv (show (x,y) ∈ d.target from hy))).symm.trans (hd _)
    rw [show (x,(d.symm (x,y)).2) = d.symm (x,y) from Prod.ext e rfl]
    exact d.map_target hy
  left_inv' := by
    intro v hv
    rw [show (x,(d (x,v)).2) = d (x,v) from Prod.ext (hd (x,v)).symm rfl,d.left_inv hv]
  right_inv' := by
    intro y hy
    have e : x = (d.symm (x,y)).1 :=
      (congrArg Prod.fst (d.right_inv (show (x,y) ∈ d.target from hy))).symm.trans (hd _)
    change (d (x,(d.symm (x,y)).2)).2 = y
    rw [show (x,(d.symm (x,y)).2) = d.symm (x,y) from Prod.ext e rfl,d.right_inv hy]
  open_source := d.open_source.preimage (continuous_const.prodMk continuous_id)
  open_target := d.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun := (d.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h)).snd
  continuousOn_invFun := (d.symm.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h)).snd

end Spray

namespace Euclid
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

abbrev Input (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] := (X × (Y →L[ℝ] X)) × Y

variable (d : OpenPartialHomeomorph (X × X) (X × X))

def initial (q : Input X Y) := (q.1.1, q.1.2 q.2)

def domain : Set (Input X Y) :=
  {q | q.1.2.IsInvertible ∧ initial q ∈ d.source}

theorem opened [CompleteSpace Y] : IsOpen (domain (Y := Y) d) :=
  (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (show Continuous (fun q : Input X Y => q.1.2) by fun_prop)).inter
    (d.open_source.preimage (show Continuous (initial (X := X) (Y := Y)) from
      continuous_fst.fst.prodMk (continuous_fst.snd.clm_apply continuous_snd)))

def J (q : Input X Y) :=
  (ContinuousLinearMap.snd ℝ X X).comp ((fderiv ℝ d (initial q)).comp
    ((ContinuousLinearMap.inr ℝ X X).comp q.1.2))

def G (g : X → X →L[ℝ] X →L[ℝ] ℝ) (q : Input X Y) :=
  (g (d (initial q)).2).bilinearComp (J d q) (J d q)

def H (Γ : X → X →L[ℝ] X →L[ℝ] X) (q : Input X Y) :=
  let y := d (initial q)
  let L := (ContinuousLinearMap.inr ℝ X X).comp (J d q)
  let B := (fderiv ℝ (fderiv ℝ d.symm) y).bilinearComp L L
  let A := (fderiv ℝ d.symm y).comp (ContinuousLinearMap.inr ℝ X X)
  let C := (Γ y.2).bilinearComp (J d q) (J d q)
  let D := B - (ContinuousLinearMap.compL ℝ Y X (X × X) A).comp C
  (ContinuousLinearMap.compL ℝ Y (X × X) Y
    (q.1.2.inverse.comp (ContinuousLinearMap.snd ℝ X X))).comp D

variable [FiniteDimensional ℝ Y]

theorem tensors_smooth {U : Set X} (g : X → X →L[ℝ] X →L[ℝ] ℝ)
    (Γ : X → X →L[ℝ] X →L[ℝ] X)
    (hg : ContDiffOn ℝ ∞ g U) (hc : ContDiffOn ℝ ∞ Γ U)
    (hd : ContDiffOn ℝ ∞ d d.source) (hi : ContDiffOn ℝ ∞ d.symm d.target)
    (hu : ∀ q ∈ d.source, (d q).2 ∈ U) :
    ContDiffOn ℝ ∞ (fun q : Input X Y => (G d g q,H d Γ q)) (domain d) := by
  have ht : ContDiffOn ℝ ∞ (initial (X := X) (Y := Y)) (domain d) :=
    contDiffOn_fst.fst.prodMk (contDiffOn_fst.snd.clm_apply contDiffOn_snd)
  have hm : MapsTo (initial (X := X) (Y := Y)) (domain d) d.source := fun _ h => h.2
  have he := hd.comp ht hm
  have hJ (v : Y) : ContDiffOn ℝ ∞ (fun q : Input X Y => J d q v) (domain d) :=
    (((hd.fderiv_of_isOpen d.open_source (by simp)).comp ht hm).clm_apply
      (contDiffOn_const.prodMk (contDiffOn_fst.snd.clm_apply contDiffOn_const))).snd
  have ms : MapsTo (fun q : Input X Y => (d (initial q)).2) (domain d) U :=
    fun q h => hu _ h.2
  have mt : MapsTo (d ∘ (initial (X := X) (Y := Y))) (domain d) d.target :=
    fun q h => d.map_source h.2
  have hA : ContDiffOn ℝ ∞ (fun q : Input X Y => q.1.2.inverse) (domain d) := by
    intro q hq
    exact hq.1.contDiffAt_map_inverse.comp_contDiffWithinAt q contDiffWithinAt_fst.snd
  apply ContDiffOn.prodMk
  · refine contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr fun w => ?_
    exact ((hg.comp he.snd ms).clm_apply (hJ v)).clm_apply (hJ w)
  · refine contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr fun w => ?_
    have h₁ : ContDiffOn ℝ ∞ (fderiv ℝ d.symm) d.target :=
      hi.fderiv_of_isOpen d.open_target (by simp)
    have h₂ : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ d.symm)) d.target :=
      h₁.fderiv_of_isOpen d.open_target (by simp)
    have hc' := ((hc.comp he.snd ms).clm_apply (hJ v)).clm_apply (hJ w)
    have hL (u) : ContDiffOn ℝ ∞ (fun q : Input X Y => ((0 : X),J d q u)) (domain d) :=
      contDiffOn_const.prodMk (hJ u)
    exact hA.clm_apply (((((h₂.comp he mt).clm_apply (hL v)).clm_apply (hL w)).sub
      ((h₁.comp he mt).clm_apply (contDiffOn_const.prodMk hc'))).snd)
end Euclid
namespace Euclid
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d : OpenPartialHomeomorph (X × X) (X × X)}

theorem insert_deriv (x y : X) : HasFDerivAt (fun z => (x,z))
    (ContinuousLinearMap.inr ℝ X X) y :=
  (hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id y)

theorem log_diff (hi : ContDiffOn ℝ ∞ d.symm d.target) (L : X × X →L[ℝ] ℝ)
    (x y : X) (hy : (x,y) ∈ d.target) (v : X) :
    fderiv ℝ (fun z => L (d.symm (x,z))) y v = L (fderiv ℝ d.symm (x,y) (0,v)) := by
  have hs := (hi.contDiffAt (d.open_target.mem_nhds hy)).differentiableAt (by simp)
  exact DFunLike.congr_fun
    (L.hasFDerivAt.comp y (hs.hasFDerivAt.comp y (insert_deriv x y))).fderiv v

theorem log_diff₂ (hi : ContDiffOn ℝ ∞ d.symm d.target) (L : X × X →L[ℝ] ℝ)
    (x y : X) (hy : (x,y) ∈ d.target) (v w : X) :
    fderiv ℝ (fun u => fderiv ℝ (fun z => L (d.symm (x,z))) u w) y v =
      L (fderiv ℝ (fderiv ℝ d.symm) (x,y) (0,v) (0,w)) := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ d.symm) d.target :=
    hi.fderiv_of_isOpen d.open_target (by simp)
  have hs := (hd.contDiffAt (d.open_target.mem_nhds hy)).differentiableAt (by simp)
  let ev := ContinuousLinearMap.apply ℝ (X × X) ((0,w) : X × X)
  have he : (fun u => fderiv ℝ (fun z => L (d.symm (x,z))) u w) =ᶠ[𝓝 y]
      L ∘ ev ∘ fderiv ℝ d.symm ∘ (fun u => (x,u)) := by
    filter_upwards [(d.open_target.preimage (continuous_const.prodMk continuous_id)).mem_nhds
      (show y ∈ (fun u => (x,u)) ⁻¹' d.target from hy)] with u hu using log_diff hi L x u hu w
  rw [he.fderiv_eq]
  exact DFunLike.congr_fun
    (L.hasFDerivAt.comp y (ev.hasFDerivAt.comp y (hs.hasFDerivAt.comp y
      (insert_deriv x y)))).fderiv v

theorem eval_H (hd : ∀ q, (d q).1 = q.1) (hi : ContDiffOn ℝ ∞ d.symm d.target)
    (Γ : X → X →L[ℝ] X →L[ℝ] X) (q : Input X Y) (hq : initial q ∈ d.source)
    (l : Y →L[ℝ] ℝ) (v w : Y) :
    let y := (d (initial q)).2
    let ψ := fun z => l (q.1.2.inverse (d.symm (q.1.1,z)).2)
    l (H d Γ q v w) =
      fderiv ℝ (fun u => fderiv ℝ ψ u (J d q w)) y (J d q v) -
        fderiv ℝ ψ y (Γ y (J d q v) (J d q w)) := by
  let L := l.comp (q.1.2.inverse.comp (ContinuousLinearMap.snd ℝ X X))
  let y := (d (initial q)).2
  have he : (q.1.1,y) = d (initial q) := Prod.ext (hd (initial q)).symm rfl
  have hy : (q.1.1,y) ∈ d.target := he.symm ▸ d.map_source hq
  change l (H d Γ q v w) =
    fderiv ℝ (fun u => fderiv ℝ (fun z => L (d.symm (q.1.1,z))) u (J d q w)) y (J d q v) -
      fderiv ℝ (fun z => L (d.symm (q.1.1,z))) y (Γ y (J d q v) (J d q w))
  rw [log_diff₂ hi L _ _ hy,log_diff hi L _ _ hy,he,← map_sub]
  rfl

theorem eval_J (hd : ContDiffOn ℝ ∞ d d.source) (x : X) (A : Y →L[ℝ] X)
    (z : Y) (hz : (x,A z) ∈ d.source) (v : Y) :
    fderiv ℝ (fun t => (d (x,A t)).2) z v = J d ((x,A),z) v := by
  have hs := (hd.contDiffAt (d.open_source.mem_nhds hz)).differentiableAt (by simp)
  exact DFunLike.congr_fun
    ((ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp z (hs.hasFDerivAt.comp z
      ((insert_deriv x (A z)).comp z A.hasFDerivAt))).fderiv v

end Euclid
namespace Coordinates

theorem target_open (hc : Closed N) (a : N) :
    IsOpen (extChartAt N.model a).target := by
  let : BoundarylessManifold N.model N :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hc.2
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  apply mem_interior_iff_mem_nhds.mp
  let e := extChartAt N.model a
  have h : e (e.symm y) ∈ interior e.target :=
    (N.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ a) (by simpa only [e,extChartAt_source] using e.map_target hy)).mp
        BoundarylessManifold.isInteriorPoint
  rwa [e.right_inv hy] at h

abbrev chart (hc : Closed N) (a : N) : OpenPartialHomeomorph N (Model N) where
  toPartialEquiv := extChartAt N.model a
  open_source := isOpen_extChartAt_source a
  open_target := target_open hc a
  continuousOn_toFun := continuousOn_extChartAt a
  continuousOn_invFun := continuousOn_extChartAt_symm a

variable (hc : Closed N) (a : N)

theorem chart_smooth :
    ContMDiffOn N.model 𝓘(ℝ, Model N) ∞ (chart hc a) (chart hc a).source :=
  fun y hy => (contMDiffAt_extChartAt' (I := N.model) (x := a)
    (x' := y) (by change y ∈ (extChartAt N.model a).source at hy; rwa [extChartAt_source] at hy)).contMDiffWithinAt

theorem inv_smooth :
    ContMDiffOn 𝓘(ℝ, Model N) N.model ∞ (chart hc a).symm (chart hc a).target :=
  contMDiffOn_extChartAt_symm _

theorem chain_scalar {x : N} (hx : x ∈ (chart hc a).source)
    {φ : N → ℝ} {ψ : Model N → ℝ}
    (he : φ =ᶠ[𝓝 x] ψ ∘ chart hc a) (hd : DifferentiableAt ℝ ψ (chart hc a x))
    (v : Tangent N x) :
    d φ x v = fderiv ℝ ψ (chart hc a x) (axes a x hx v) := by
  have hm := ((chart_smooth hc a).contMDiffAt
    ((chart hc a).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt 𝓘(ℝ, Model N) 𝓘(ℝ, ℝ) ψ (chart hc a x) :=
    hd.mdifferentiableAt
  unfold d
  rw [he.mfderiv_eq,ContinuousLinearMap.comp_apply,mfderiv_comp_apply x hψ hm,
    mfderiv_eq_fderiv, axes_apply]
  rfl

theorem chain_vector {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : Z → N} {z : Z} (hf : MDifferentiableAt 𝓘(ℝ, Z) N.model f z)
    (hx : f z ∈ (chart hc a).source) {g : Z → Model N}
    (he : (chart hc a) ∘ f =ᶠ[𝓝 z] g) (v : Z) :
    axes a (f z) hx (mfderiv 𝓘(ℝ, Z) N.model f z v) = fderiv ℝ g z v := by
  have hm := ((chart_smooth hc a).contMDiffAt
    ((chart hc a).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [axes_apply,← he.fderiv_eq]
  have hh := mfderiv_comp_apply z hm hf v
  rw [mfderiv_eq_fderiv] at hh
  exact hh.symm

end Coordinates

open Transport.Native TensorCalculus
namespace Coordinates
variable (a : N)

def constant : Model N →ₗ[ℝ] TangentField N where
  toFun v x := (mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model a) x).inverse v
  map_add' u v := funext fun x => map_add
    (mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model a) x).inverse
    (show TangentSpace 𝓘(ℝ, Model N) (extChartAt N.model a x) from u) v
  map_smul' r v := funext fun x => map_smul
    (mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model a) x).inverse r
    (show TangentSpace 𝓘(ℝ, Model N) (extChartAt N.model a x) from v)

theorem constant_axes {x : N} (hx : x ∈ (extChartAt N.model a).source) (v : Model N) :
    constant a v x = (axes a x hx).symm v := by
  apply (isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mpr
  exact (LinearEquiv.apply_symm_apply (axes a x hx) v).symm.trans
    (axes_apply a x hx _)

theorem constant_smooth (v : Model N) :
    VectorFieldOn N (extChartAt N.model a).source (constant a v) := by
  let A := axes a a (mem_extChartAt_source _)
  have he : constant a v = extend a (A.symm v) := by
    have h : components a a (A.symm v) = v :=
      (axes_apply a a (mem_extChartAt_source _) _).symm.trans (A.apply_symm_apply _)
    funext x
    unfold extend
    rw [h]
    rfl
  rw [he]
  exact extend_smooth _ _

variable (h : RiemannianMetric N)

def gammaAt (h : RiemannianMetric N) (x : N) (hx : x ∈ (extChartAt N.model a).source) :
    Model N →L[ℝ] Model N →L[ℝ] Model N := by
  have hd (v) := diff_of_smooth (isOpen_extChartAt_source a) hx (constant_smooth a v)
  refine (LinearMap.mk₂ ℝ (fun v w => axes a x hx
    (nabla h (constant a v) (constant a w) x)) ?_ ?_ ?_ ?_).toContinuousBilinearMap
  · intro u v w
    rw [map_add,nabla_add_left h (hd u) (hd v) (hd w),map_add]
  · intro r v w
    have hc : DiffScalar x (fun _ => r) := mdifferentiableAt_const
    rw [map_smul]
    exact (congrArg (axes a x hx) (nabla_smul_left h hc (hd v) (hd w))).trans
      (map_smul _ _ _)
  · intro v u w
    rw [map_add,nabla_add_right h (hd v) (hd u) (hd w),map_add]
  · intro r v w
    have hc : DiffScalar x (fun _ => r) := mdifferentiableAt_const
    have H := nabla_leibniz h hc (hd v) (hd w)
    have hz : act (constant a v) (fun _ => r) x = 0 := by simp [act,d,mfderiv_const]; rfl
    rw [hz,zero_smul,zero_add] at H
    rw [map_smul]
    exact (congrArg (axes a x hx) H).trans (map_smul _ _ _)

open Classical in
def gamma (h : RiemannianMetric N) (y : Model N) : Model N →L[ℝ] Model N →L[ℝ] Model N :=
  if hy : y ∈ (extChartAt N.model a).target then
    gammaAt a h _ ((extChartAt N.model a).map_target hy)
  else 0

theorem gamma_smooth :
    ContDiffOn ℝ ∞ (gamma a h) (extChartAt N.model a).target := by
  refine contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr fun w => ?_
  apply contMDiffOn_iff_contDiffOn.mp
  
  apply contMDiffOn_pi_module_iff.mpr
  intro i
  have hs := nabla_smooth h (isOpen_extChartAt_source a)
    (constant_smooth a v) (constant_smooth a w)
  have hh := coframe_smooth (x := a) i _ (isOpen_extChartAt_source a) Subset.rfl _ hs
  refine (hh.comp (contMDiffOn_extChartAt_symm a) (extChartAt N.model a).mapsTo_symm).congr
    ?_
  intro z hz
  rw [gamma,dite_eq_left hz]
  exact congrFun (axes_apply a _ ((extChartAt N.model a).map_target hz)
    (nabla h (constant a v) (constant a w) _)) i

def metric (y : Model N) : Model N →L[ℝ] Model N →L[ℝ] ℝ :=
  let x := (extChartAt N.model a).symm y
  let B := (LinearMap.proj x : (TangentField N) →ₗ[ℝ] Tangent N x).comp (constant a)
  ((h.g x).compl₁₂ B B).toContinuousBilinearMap

theorem metric_smooth :
    ContDiffOn ℝ ∞ (metric a h) (extChartAt N.model a).target := by
  refine contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr fun w => ?_
  have hs := h.smooth _ (isOpen_extChartAt_source a) _ _
    (constant_smooth a v) (constant_smooth a w)
  exact contMDiffOn_iff_contDiffOn.mp
    (hs.comp (contMDiffOn_extChartAt_symm a) (extChartAt N.model a).mapsTo_symm)

theorem metric_apply {x : N} (hx : x ∈ (extChartAt N.model a).source)
    (v w : Tangent N x) :
    metric a h (extChartAt N.model a x) (axes a x hx v) (axes a x hx w) = h.g x v w := by
  let q := extChartAt N.model a
  change h.g (q.symm (q x)) (constant a (axes a x hx v) (q.symm (q x)))
    (constant a (axes a x hx w) (q.symm (q x))) = _
  rw [q.left_inv hx,constant_axes a hx, constant_axes a hx,LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

theorem gamma_apply {x : N} (hx : x ∈ (extChartAt N.model a).source)
    (v w : Model N) :
    gamma a h (extChartAt N.model a x) v w =
      axes a x hx (nabla h (constant a v) (constant a w) x) := by
  let q := extChartAt N.model a
  have aux (y : N) (hy : y ∈ q.source) (he : y = x) :
      gammaAt a h y hy v w = axes a x hx (nabla h (constant a v) (constant a w) x) := by
    subst y
    rfl
  rw [gamma,dite_eq_left (q.map_source hx)]
  exact aux _ _ (q.left_inv hx)

theorem hess_expr {R : Set N} (ho : IsOpen R) {φ : N → ℝ} (hf : ScalarOn N R φ)
    {x : N} (hx : x ∈ R) (ha : x ∈ (extChartAt N.model a).source) (v w : Model N) :
    let V := constant a v
    let W := constant a w
    h.g x (W x) (leviCivita h (gradient h φ) x (V x)) =
      d (fun y => d φ y (W y)) x (V x) - d φ x (nabla h V W x) := by
  have hg : VectorFieldOn N R (gradient h φ) := by
    apply smooth_of_metric h ho
    intro B hb hs Z hz
    exact (directional_smooth hb (hf.mono hs) hz).congr (fun p _ => metricDual N h p _ _)
  have H := compatible N h _ (ho.inter (isOpen_extChartAt_source a)) _ _ _
    ((constant_smooth a v).mono inter_subset_right)
    ((constant_smooth a w).mono inter_subset_right) (hg.mono inter_subset_left) x ⟨hx,ha⟩
  have eq (p : N) (u : Tangent N p) : h.g p u (gradient h φ p) = d φ p u :=
    metricDual N h p _ _
  simp only [eq] at H
  exact eq_sub_of_add_eq' H.symm

variable (hc : Closed N)

theorem scalar_hess {R : Set N} (ho : IsOpen R) {φ : N → ℝ} (hf : ScalarOn N R φ)
    {x : N} (hx : x ∈ R) (ha : x ∈ (chart hc a).source)
    {ψ : Model N → ℝ} (he : φ =ᶠ[𝓝 x] ψ ∘ chart hc a)
    {U : Set (Model N)} (hu : IsOpen U) (hy : chart hc a x ∈ U) (hs : ContDiffOn ℝ ∞ ψ U)
    (V W : Tangent N x) :
    let v := axes a x ha V
    let w := axes a x ha W
    let y := chart hc a x
    h.g x W (leviCivita h (gradient h φ) x V) =
      fderiv ℝ (fun u => fderiv ℝ ψ u w) y v - fderiv ℝ ψ y (gamma a h y v w) := by
  let v := axes a x ha V
  let w := axes a x ha W
  have ev : constant a v x = V := (constant_axes a ha v).trans
    ((axes a x ha).symm_apply_apply V)
  have ew : constant a w x = W := (constant_axes a ha w).trans
    ((axes a x ha).symm_apply_apply W)
  have hh := hess_expr a h ho hf hx ha v w
  dsimp only at hh
  rw [ev,ew] at hh
  have hd : ContDiffOn ℝ ∞ (fun u => fderiv ℝ ψ u w) U :=
    (hs.fderiv_of_isOpen hu (by simp)).clm_apply contDiffOn_const
  have eq : (fun z => d φ z (constant a w z)) =ᶠ[𝓝 x]
      (fun u => fderiv ℝ ψ u w) ∘ chart hc a := by
    filter_upwards [eventually_eventually_nhds.mpr he, (chart hc a).open_source.mem_nhds ha,
      ((chart hc a).continuousAt ha) (hu.mem_nhds hy)] with z hz hz' hz''
    change d φ z _ = fderiv ℝ ψ (chart hc a z) w
    rw [chain_scalar hc a hz' hz ((hs.contDiffAt (hu.mem_nhds hz'')).differentiableAt (by simp)),
      constant_axes a hz', LinearEquiv.apply_symm_apply]
  rw [hh,chain_scalar hc a ha eq ((hd.contDiffAt (hu.mem_nhds hy)).differentiableAt (by simp)),
    chain_scalar hc a ha he ((hs.contDiffAt (hu.mem_nhds hy)).differentiableAt (by simp))]
  dsimp only
  erw [gamma_apply a h ha]

theorem center_hess {p : N} (v : Tangent N p) (i : Fin N.dim) :
    let φ := fun y => chart hc p y i
    h.g p v (leviCivita h (gradient h φ) p v) =
      -(components p p (leviCivita h (extend p v) p v) i) := by
  let e := chart hc p
  let l : Model N →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hf : ScalarOn N e.source (l ∘ e) :=
    l.contDiff.contMDiff.comp_contMDiffOn (chart_smooth hc p)
  have H := scalar_hess p h hc e.open_source hf hp hp
    (ψ := l) EventuallyEq.rfl isOpen_univ (mem_univ _) l.contDiff.contDiffOn v v
  dsimp only at H
  have eq : constant p (axes p p hp v) = extend p v := by
    rw [axes_apply]
    rfl
  have eh : constant p (axes p p hp v) p = v := by rw [eq, extend_self]
  have eg : gamma p h (e p) (axes p p hp v) (axes p p hp v) =
      components p p (leviCivita h (extend p v) p v) := by
    erw [gamma_apply p h hp,nabla,eh,eq,axes_apply]
  simp [l.fderiv] at H
  rw [eg] at H
  exact H

end Coordinates

namespace Coordinates
variable (hc : Closed N) (a : N) (h : RiemannianMetric N)
open D13Unified.Ch06.StateDerivative

def spray : Spray.Coeff (Model N) :=
  ⟨(chart hc a).target, (chart hc a).open_target, gamma a h, gamma_smooth a h⟩

theorem differentiate_velocity {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ψ : X → ℝ} {U : Set X} (ho : IsOpen U) (hs : ContDiffOn ℝ ∞ ψ U)
    {y u : ℝ → X} {t : ℝ} {b : X}
    (hy : y t ∈ U) (hd : HasDerivAt y (u t) t) (ha : HasDerivAt u (-b) t) :
    HasDerivAt (fun r => fderiv ℝ ψ (y r) (u r))
      (fderiv ℝ (fun z => fderiv ℝ ψ z (u t)) (y t) (u t) - fderiv ℝ ψ (y t) b) t := by
  have hf : ContDiffOn ℝ ∞ (fderiv ℝ ψ) U := hs.fderiv_of_isOpen ho (by simp)
  have H := ((hf.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  let L := ContinuousLinearMap.apply ℝ ℝ (u t)
  have e : fderiv ℝ (fun z => fderiv ℝ ψ z (u t)) (y t) (u t) =
      fderiv ℝ (fderiv ℝ ψ) (y t) (u t) (u t) :=
    DFunLike.congr_fun (L.hasFDerivAt.comp _ H).fderiv _
  rw [e, sub_eq_add_neg, ← map_neg]
  exact (H.comp_hasDerivAt t hd).clm_apply ha

theorem velocity_coord {y u : ℝ → Model N} {t : ℝ} (ht : t ∈ Geometry.unitInterval)
    (hy : y t ∈ (chart hc a).target) (hd : HasDerivAt y (u t) t) :
    let c := (chart hc a).symm ∘ y
    axes a (c t) ((chart hc a).map_target hy) (velocity c Geometry.unitInterval t) = u t := by
  let e := chart hc a
  let c := e.symm ∘ y
  have hm := ((inv_smooth hc a).contMDiffAt
    (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hm' : MDifferentiableAt 𝓘(ℝ, ℝ) N.model c t :=
    hm.comp t hd.differentiableAt.mdifferentiableAt
  have eq : e ∘ c =ᶠ[𝓝 t] y := by
    filter_upwards [hd.continuousAt (e.open_target.mem_nhds hy)] with r hr using e.right_inv hr
  dsimp only [velocity, Geometry.unitInterval]
  rw [mfderivWithin_eq_mfderiv ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht) hm']
  exact (chain_vector hc a hm' (e.map_target hy) eq 1).trans hd.deriv

theorem accel {y u : ℝ → Model N}
    (hy : MapsTo y Geometry.unitInterval (chart hc a).target)
    (hd : ∀ t ∈ Geometry.unitInterval, HasDerivAt y (u t) t)
    (t : ℝ) (ht : t ∈ Geometry.unitInterval)
    (ha : HasDerivAt u (-(gamma a h (y t) (u t) (u t))) t) :
    let c := (chart hc a).symm ∘ y
    let v := velocity c Geometry.unitInterval
    HasDerivWithinAt (fun r => components (c t) (c r) (v r))
      (-(components (c t) (c t) (leviCivita h (extend (c t) (v t)) (c t) (v t))))
      Geometry.unitInterval t := by
  let e := chart hc a
  let c := e.symm ∘ y
  let v := velocity c Geometry.unitInterval
  let p := c t
  let f := chart hc p
  have hp : p ∈ f.source := mem_extChartAt_source p
  have hpa : p ∈ e.source := e.map_target (hy ht)
  have he : e p = y t := e.right_inv (hy ht)
  let U := e.target ∩ e.symm ⁻¹' f.source
  have ho : IsOpen U := e.symm.isOpen_inter_preimage f.open_source
  have hyt : y t ∈ U := ⟨hy ht,hp⟩
  have hv (r) (hr : r ∈ Geometry.unitInterval) :
      axes a (c r) (e.map_target (hy hr)) (v r) = u r :=
    velocity_coord hc a hr (hy hr) (hd r hr)
  apply hasDerivWithinAt_pi.mpr
  intro i
  let l : Model N →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let φ := l ∘ f
  let ψ := φ ∘ e.symm
  have hf : ScalarOn N f.source φ :=
    l.contDiff.contMDiff.comp_contMDiffOn (chart_smooth hc p)
  have hs : ContDiffOn ℝ ∞ ψ U := contMDiffOn_iff_contDiffOn.mp
    (hf.comp ((inv_smooth hc a).mono inter_subset_left) (fun _ h => h.2))
  have heq (x : N) (hx : x ∈ e.source) : φ =ᶠ[𝓝 x] ψ ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    exact congrArg φ (e.left_inv hz).symm
  have H := scalar_hess a h hc f.open_source hf hp hpa (heq p hpa) ho
    (show e p ∈ U by rw [he]; exact hyt) hs (v t) (v t)
  dsimp only at H
  have eq : (fun r => components p (c r) (v r) i) =ᶠ[𝓝[Geometry.unitInterval] t]
      (fun r => fderiv ℝ ψ (y r) (u r)) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((hd t ht).continuousAt (ho.mem_nhds hyt))] with r hr hru
    have hx : c r ∈ f.source := hru.2
    have hre : e (c r) = y r := e.right_inv (hy hr)
    have df := ((chart_smooth hc p).contMDiffAt (f.open_source.mem_nhds hx)).mdifferentiableAt
      (by simp)
    have hl : MDifferentiableAt 𝓘(ℝ, Model N) 𝓘(ℝ, ℝ) l (f (c r)) :=
      l.differentiableAt.mdifferentiableAt
    have hφ : d φ (c r) (v r) = components p (c r) (v r) i := by
      unfold d φ
      rw [mfderiv_comp_apply _ hl df,mfderiv_eq_fderiv,l.fderiv]
      rfl
    have hmem : e (c r) ∈ U := hre.symm ▸ hru
    rw [← hφ,chain_scalar hc a (x := c r) (e.map_target (hy hr)) (heq (c r) (e.map_target (hy hr)))
      ((hs.contDiffAt (ho.mem_nhds hmem)).differentiableAt (by simp)),hv r hr,hre]
  have hh := differentiate_velocity ho hs hyt (hd t ht) ha
  have hvt : axes a p hpa (v t) = u t := hv t ht
  rw [hvt,he] at H
  rw [← H] at hh
  have cc : h.g p (v t) (leviCivita h (gradient h φ) p (v t)) =
      -(components p p (leviCivita h (extend p (v t)) p (v t)) i) :=
    center_hess h hc (v t) i
  rw [cc] at hh
  exact hh.hasDerivWithinAt.congr_of_eventuallyEq_of_mem eq ht

theorem native_exp {x : N} (hx : x ∈ (chart hc a).source) (v : Tangent N x)
    (hq : (chart hc a x,axes a x hx v) ∈ (spray hc a h).domain) :
    expGraph h x v ((chart hc a).symm
      ((spray hc a h).endpoint (chart hc a x,axes a x hx v)).2) := by
  let C := spray hc a h
  let e := chart hc a
  let q := (e x,axes a x hx v)
  let γ := fun t => flow C.ode t q
  let y := fun t => (γ t).1
  let u := fun t => (γ t).2
  let c := e.symm ∘ y
  obtain ⟨hi,hs,he⟩ := C.traj (q := q) hq
  have hy : MapsTo y Geometry.unitInterval e.target := fun t ht => (he t ht).1
  have hd (t) (ht : t ∈ Geometry.unitInterval) : HasDerivAt y (u t) t :=
    (he t ht).2.fst
  have ha (t) (ht : t ∈ Geometry.unitInterval) :
      HasDerivAt u (-(gamma a h (y t) (u t) (u t))) t := (he t ht).2.snd
  have h0 : c 0 = x := (congrArg e.symm (congrArg Prod.fst hi)).trans (e.left_inv hx)
  refine ⟨c,⟨?_,fun t ht => accel hc a h hy hd t ht (ha t ht)⟩,⟨h0,?_⟩,rfl⟩
  · exact ((inv_smooth hc a).of_le (by simp)).comp
      (contMDiffOn_iff_contDiffOn.mpr hs.fst) hy
  · have ht : (0 : ℝ) ∈ Geometry.unitInterval := left_mem_Icc.mpr zero_le_one
    have eq : axes a (c 0) (e.map_target (hy ht)) (velocity c Geometry.unitInterval 0) =
        axes a x hx v :=
      (velocity_coord hc a ht (hy ht) (hd 0 ht)).trans (congrArg Prod.snd hi)
    have aux (p : N) (hp : p ∈ e.source) (hpx : p = x) (w : Tangent N p)
        (hw : axes a p hp w = axes a x hx v) : hpx ▸ w = v := by
      subst p
      exact (axes a x hx).injective hw
    exact aux _ _ h0 _ eq

end Coordinates

namespace Coordinates
open Euclid

structure Joint (hc : Closed N) (a : N) (h : RiemannianMetric N) where
  d : OpenPartialHomeomorph (Model N × Model N) (Model N × Model N)
  sub : d.source ⊆ (spray hc a h).domain
  eq : ⇑d = (spray hc a h).endpoint
  smooth : ContDiffOn ℝ ∞ d d.source
  inv : ContDiffOn ℝ ∞ d.symm d.target

namespace Joint
variable {hc : Closed N} {a : N} (j : Joint hc a h)

theorem over (q : Model N × Model N) : (j.d q).1 = q.1 := by
  rw [j.eq]; rfl

theorem lands (q) (hq : q ∈ j.d.source) :
    (j.d q).2 ∈ (chart hc a).target := by
  rw [j.eq]
  exact (((spray hc a h).traj (j.sub hq)).2.2 1 (right_mem_Icc.mpr zero_le_one)).1

variable (p : Model N) (A : Space ≃L[ℝ] Model N)

def fiber : OpenPartialHomeomorph Space N :=
  (A.toHomeomorph.toOpenPartialHomeomorph.trans (Spray.slice j.d j.over p)).trans
    (chart hc a).symm

def V : Set Space := {z | (p,A z) ∈ j.d.source}

theorem op : IsOpen (j.V p A) :=
  j.d.open_source.preimage (continuous_const.prodMk A.continuous)

theorem source : j.V p A ⊆ (j.fiber p A).source :=
  fun z hz => ⟨⟨mem_univ _,hz⟩,j.lands (p,A z) hz⟩

theorem mem {z} (hz : z ∈ j.V p A) : j.fiber p A z ∈ (chart hc a).source :=
  (chart hc a).map_target (j.lands (p,A z) hz)

theorem val {z} (hz : z ∈ j.V p A) :
    chart hc a (j.fiber p A z) = (j.d (p,A z)).2 :=
  (chart hc a).right_inv (j.lands (p,A z) hz)

theorem forward : ContMDiffOn 𝓘(ℝ, Space) N.model ∞ (j.fiber p A) (j.V p A) := by
  have hf : ContDiffOn ℝ ∞ (fun z => (j.d (p,A z)).2) (j.V p A) :=
    (j.smooth.comp (contDiff_const.prodMk A.contDiff).contDiffOn (fun _ h => h)).snd
  exact (inv_smooth hc a).comp (contMDiffOn_iff_contDiffOn.mpr hf)
    (fun z hz => j.lands (p,A z) hz)

theorem target {z} (hz : z ∈ j.V p A) :
    (p,chart hc a (j.fiber p A z)) ∈ j.d.target := by
  rw [j.val p A hz, show (p,(j.d (p,A z)).2) = j.d (p,A z) from
    Prod.ext (j.over (p,A z)).symm rfl]
  exact j.d.map_source hz

theorem backward :
    ContMDiffOn N.model 𝓘(ℝ, Space) ∞ (j.fiber p A).symm ((j.fiber p A) '' j.V p A) := by
  let R := {y | (p,y) ∈ j.d.target}
  have hh : ContDiffOn ℝ ∞ (fun y => A.symm (j.d.symm (p,y)).2) R :=
    A.symm.contDiff.comp_contDiffOn
      ((j.inv.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h)).snd)
  have hs : (j.fiber p A) '' j.V p A ⊆ (chart hc a).source := by
    rintro _ ⟨z,hz,rfl⟩
    exact j.mem p A hz
  have hm : MapsTo (chart hc a) ((j.fiber p A) '' j.V p A) R := by
    rintro _ ⟨z,hz,rfl⟩
    exact j.target p A hz
  exact (contMDiffOn_iff_contDiffOn.mpr hh).comp ((chart_smooth hc a).mono hs) hm

theorem deriv {z} (hz : z ∈ j.V p A) (v : Space) :
    axes a (j.fiber p A z) (j.mem p A hz)
      (mfderiv 𝓘(ℝ, Space) N.model (j.fiber p A) z v) =
        J j.d ((p,A.toContinuousLinearMap),z) v := by
  have hf := ((j.forward p A).contMDiffAt ((j.op p A).mem_nhds hz)).mdifferentiableAt (by simp)
  have eq : chart hc a ∘ j.fiber p A =ᶠ[𝓝 z] (fun t => (j.d (p,A t)).2) :=
    eventuallyEq_of_mem ((j.op p A).mem_nhds hz) (fun _ ht => j.val p A ht)
  exact (chain_vector hc a hf (j.mem p A hz) eq v).trans
    (eval_J j.smooth p A.toContinuousLinearMap z hz v)

theorem metric_eq {z} (hz : z ∈ j.V p A) (v w : Space) :
    G j.d (metric a h) ((p,A.toContinuousLinearMap),z) v w =
      scaledMetric h 1 (j.fiber p A) v w z := by
  let D := mfderiv 𝓘(ℝ, Space) N.model (j.fiber p A) z
  have eq := metric_apply a h (x := j.fiber p A z) (j.mem p A hz) (D v) (D w)
  change metric a h (chart hc a (j.fiber p A z)) _ _ = _ at eq
  rw [j.val p A hz,j.deriv p A hz v,j.deriv p A hz w] at eq
  rw [scaledMetric,one_pow,one_mul]
  exact eq

theorem hess_eq {z} (hz : z ∈ j.V p A) (l : Space →L[ℝ] ℝ) (v w : Space) :
    let c := j.fiber p A
    let D := mfderiv 𝓘(ℝ, Space) N.model c z
    l (H j.d (gamma a h) ((p,A.toContinuousLinearMap),z) v w) =
      h.g (c z) (D w) (leviCivita h (gradient h (l ∘ c.symm)) (c z) (D v)) := by
  let c := j.fiber p A
  let D := mfderiv 𝓘(ℝ, Space) N.model c z
  let q : Input (Model N) Space := ((p,A.toContinuousLinearMap),z)
  let R := {y | (p,y) ∈ j.d.target}
  let ψ := fun y => l (A.toContinuousLinearMap.inverse (j.d.symm (p,y)).2)
  have hp : ContDiffOn ℝ ∞ ψ R := l.contDiff.comp_contDiffOn
    (A.toContinuousLinearMap.inverse.contDiff.comp_contDiffOn
      (j.inv.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h)).snd)
  have he : l ∘ c.symm =ᶠ[𝓝 (c z)] ψ ∘ chart hc a := by
    apply Eventually.of_forall
    intro y
    simp only [ψ,Function.comp_apply,ContinuousLinearMap.inverse_equiv]
    rfl
  have ho := c.isOpen_image_of_subset_source (j.op p A) (j.source p A)
  have hf : ScalarOn N (c '' j.V p A) (l ∘ c.symm) :=
    l.contDiff.contMDiff.comp_contMDiffOn (j.backward p A)
  have eq := scalar_hess a h hc ho hf (mem_image_of_mem c hz) (j.mem p A hz) he
    (j.d.open_target.preimage (continuous_const.prodMk continuous_id)) (j.target p A hz) hp
    (D v) (D w)
  dsimp only at eq
  rw [j.val p A hz,j.deriv p A hz v,j.deriv p A hz w] at eq
  exact (eval_H j.over j.inv (gamma a h) q hz l v w).trans eq.symm

theorem center {x : N} (hx : x ∈ (chart hc a).source) :
    j.fiber (chart hc a x) A 0 = x := by
  let C := spray hc a h
  change (chart hc a).symm (j.d (chart hc a x,A 0)).2 = x
  rw [map_zero,j.eq]
  change (chart hc a).symm (D13Unified.Ch06.StateDerivative.flow C.ode 1
    (chart hc a x,0)).1 = x
  rw [(C.rest ((chart hc a).map_source hx) 1).2]
  exact (chart hc a).left_inv hx

theorem center_deriv {x : N} (hx : x ∈ (chart hc a).source)
    (hz : (chart hc a x,(0 : Model N)) ∈ j.d.source) (v : Space) :
    let c := j.fiber (chart hc a x) A
    tangentSpaceCast N.model (c 0) x (mfderiv 𝓘(ℝ, Space) N.model c 0 v) =
      (axes a x hx).symm (A v) := by
  let p := chart hc a x
  have h0 : (0 : Space) ∈ j.V p A := by change (p,A 0) ∈ j.d.source; rwa [map_zero]
  have Hj := j.deriv p A h0 v
  have hv : J j.d ((p,A.toContinuousLinearMap),(0 : Space)) v = A v := by
    change (fderiv ℝ j.d (p,A 0) (0,A v)).2 = _
    rw [map_zero,j.eq,((spray hc a h).endpoint_deriv ((chart hc a).map_source hx)).fderiv]
    change (0 : Model N) + A v = A v
    rw [zero_add]
  have aux (y : N) (hy : y ∈ (chart hc a).source) (he : y = x)
      (w : Tangent N y) (hw : axes a y hy w = A v) :
      tangentSpaceCast N.model y x w = (axes a x hx).symm (A v) := by
    subst y
    exact ((axes a x hx).eq_symm_apply).mpr hw
  exact aux _ (j.mem p A h0) (j.center A hx) _ (Hj.trans hv)

theorem localNormal (base : (chart hc a a,(0 : Model N)) ∈ j.d.source) :
    LocalNormal h a := by
  have ha : a ∈ (chart hc a).source := mem_extChartAt_source _
  have cn : ContinuousAt (fun x => (chart hc a x,(0 : Model N))) a :=
    ((chart hc a).continuousAt ha).prodMk_nhds continuousAt_const
  refine ⟨{x | (chart hc a x,(0 : Model N)) ∈ j.d.source},
    cn (j.d.open_source.mem_nhds base),domain (Y := Space) j.d,
    fun q => (G j.d (metric a h) q,H j.d (gamma a h) q),opened j.d,
    tensors_smooth j.d (metric a h) (gamma a h) (metric_smooth a h)
      (gamma_smooth a h) j.smooth j.inv j.lands,?_⟩
  intro x hbase hx T _
  let A : Space ≃L[ℝ] Model N := (T.trans (axes a x hx)).toContinuousLinearEquiv
  let p := chart hc a x
  let q := (p,A.toContinuousLinearMap)
  have hz : (p,A 0) ∈ j.d.source := by rw [map_zero]; exact hbase
  refine ⟨⟨⟨A,rfl⟩,hz⟩,j.fiber p A,?_⟩
  have eq : {z : Space | (q,z) ∈ domain j.d} = j.V p A :=
    Set.ext fun _ => ⟨fun ht => ht.2,fun ht => ⟨⟨A,rfl⟩,ht⟩⟩
  change Normal h x T _ _ {z : Space | (q,z) ∈ domain j.d}
  rw [eq]
  refine ⟨j.source p A,j.center A hx,fun v => (j.center_deriv A hx hbase v).trans
    ((axes a x hx).symm_apply_apply (T v)),?_,j.forward p A,j.backward p A,
    fun _ ht => j.metric_eq p A ht,fun _ ht => j.hess_eq p A ht⟩
  intro z ht
  change expGraph h x (T z) ((chart hc a).symm (j.d (p,A z)).2)
  rw [j.eq]
  exact native_exp hc a h hx (T z) (j.sub ht)

end Joint
end Coordinates

theorem coordinates : IndexGeometry.GEO12.GraphCoordinates.coordinates := by
  apply of_local
  intro M _ hc g a
  have ha : a ∈ (Coordinates.chart hc a).source := mem_extChartAt_source _
  obtain ⟨d,h0,sub,eq,hd,hi⟩ :=
    (Coordinates.spray hc a g).joint_inverse (x := Coordinates.chart hc a a)
       ((Coordinates.chart hc a).map_source ha)
  let j : Coordinates.Joint hc a g := ⟨d,sub,eq,hd,hi⟩
  exact j.localNormal h0
end IndexGeometry.GEO12.Support.GraphCoordinates
