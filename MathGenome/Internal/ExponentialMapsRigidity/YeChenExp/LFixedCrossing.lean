import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LFixedCrossing
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LLiftImage
noncomputable section

open Filter Set D12Complex
open scoped Function Topology

namespace YeChenExp

open Specs.YeChenExp.Base
open Specs.YeChenExp.CDepthDef
open Specs.YeChenExp.Geometry
open Specs.YeChenExp.Limits
open Specs.YeChenExp.LComponentData
open Specs.YeChenExp.LReturns
open Specs.YeChenExp.MSingularSet
open Specs.YeChenExp.CReturnDef Specs.YeChenExp.CAnnulusDef
open Specs.YeChenExp.CAnnulus Specs.YeChenExp.CNesting
open Specs.YeChenExp.L213 Specs.YeChenExp.LLiftData
open Specs.YeChenExp.Scales Specs.YeChenExp.M131
open Specs.YeChenExp.LInnerKernel Specs.YeChenExp.JordanSides
open MeasureTheory
open private section_sides from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
open private height_cells_finite from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
open private period_positive from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
open private rectangle_compact from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
open private annulusTime_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices
open private tendsto_at_moving_point from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
open private deriv_ne_zero_of_univalent from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit

open private signed_halfPlane_disk_cover from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic

private theorem rightHalfPlane_open : IsOpen depthHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem rightHalfPlane_convex : Convex ℝ depthHalfPlane :=
  convex_halfSpace_re_gt 0

private theorem verticalTranslate_mem_halfPlane {z : ℂ} (hz : z ∈ depthHalfPlane) (h : ℝ) :
    z + (h : ℂ) * Complex.I ∈ depthHalfPlane := by
  change 0 < (z + (h : ℂ) * Complex.I).re
  simpa [Complex.add_re, Complex.mul_re] using (show 0 < z.re from hz)

private theorem rightHalfPlane_hyperbolic {z : ℂ} (hz : z ∈ depthHalfPlane) :
    IsHyperbolicComponent depthHalfPlane z := by
  have hz' : 0 < z.re := hz
  have h := signed_halfPlane_disk_cover 0 z (ne_of_gt hz')
  have he : {w : ℂ | 0 < (w.re - 0) / (z.re - 0)} = depthHalfPlane := by
    ext w
    change 0 < (w.re - 0) / (z.re - 0) ↔ 0 < w.re
    simpa only [sub_zero] using
      (div_pos_iff_of_pos_right hz' : 0 < w.re / z.re ↔ 0 < w.re)
  rw [he] at h
  exact ⟨rightHalfPlane_open, _, h⟩

private theorem rightHalfPlane_derivative_bound {C : ℂ → ℂ}
    (hC : HolomorphicOn depthHalfPlane C) (hm : MapsTo C depthHalfPlane depthHalfPlane)
    {z : ℂ} (hz : z ∈ depthHalfPlane) :
    ‖deriv C z‖ ≤ (C z).re / z.re := by
  have hw := hm hz
  have hz' : 0 < z.re := hz
  have hw' : 0 < (C z).re := hw
  have hpre := rightHalfPlane_convex.isPreconnected
  have hd := hyperbolicDensity_contract (rightHalfPlane_hyperbolic hz)
    (rightHalfPlane_hyperbolic hw)
  rw [hpre.connectedComponentIn hz, hpre.connectedComponentIn hw] at hd
  have h := hd hC hm
  change hyperbolicDensity depthHalfPlane (C z) * ‖deriv C z‖ ≤
    hyperbolicDensity depthHalfPlane z at h
  have hρ := (hyperbolicDensity_halfPlane 0).2
  change (∀ z : ℂ, 0 < z.re → hyperbolicDensity depthHalfPlane z = 1 / (z.re - 0)) at hρ
  rw [hρ z hz', hρ (C z) hw', sub_zero, sub_zero, one_div_mul_eq_div] at h
  apply (le_div_iff₀ hz').2
  have h' := (div_le_iff₀ hw').mp h
  calc
    ‖deriv C z‖ * z.re ≤ ((C z).re / z.re) * z.re :=
      mul_le_mul_of_nonneg_right (by simpa only [div_eq_mul_inv, mul_comm, mul_one] using h') hz'.le
    _ = (C z).re := div_mul_cancel₀ _ hz'.ne'

private theorem crossing_limit_coordinates
    {c : ℂ} {μ : ℂ → ℂ} {U : Specs.YeChenExp.Limits.FreeUltrafilter}
    {r : ℕ → ℝ} {d : ℕ → ℕ} {mark : ℂ} (hdata : LComponentData c μ U r d mark)
    {P Q B₀ : ℂ → ℂ}
    (hpair : BiholomorphicPair depthHalfPlane (returnComponent c U r d mark) P Q)
    (hB : UnivalentOn depthHalfPlane B₀)
    (havoid : MapsTo B₀ depthHalfPlane (closedSingularSet c U r)ᶜ)
    {v : ℝ} {z : ℂ} (hv : 1 ≤ v) (hz : z ∈ depthHalfPlane)
    (hmark : B₀ (v : ℂ) = P z) :
    let A := returnComponent c U r d mark
    let C := Q ∘ B₀
    MapsTo B₀ depthHalfPlane A ∧ UnivalentOn depthHalfPlane C ∧
      MapsTo C depthHalfPlane depthHalfPlane ∧
      C (v : ℂ) = z ∧ ‖deriv C (v : ℂ)‖ ≤ z.re / v ∧ z.re / v ≤ z.re := by
  dsimp only
  have hvS : (v : ℂ) ∈ depthHalfPlane := by
    change 0 < (v : ℂ).re
    simpa only [Complex.ofReal_re] using (zero_lt_one.trans_le hv)
  have hcomponent := hdata.2.2.2.2.2.2.1
  have hmarkA : B₀ (v : ℂ) ∈ returnComponent c U r d mark := hmark ▸ hpair.2.2.1 hz
  have hpre := rightHalfPlane_convex.isPreconnected.image B₀
    (fun w hw => (hB.1.2 w hw).continuousAt.continuousWithinAt)
  have hsubset := hpre.subset_connectedComponentIn (mem_image_of_mem B₀ hvS) havoid.image_subset
  rw [← connectedComponentIn_eq (hcomponent ▸ hmarkA), ← hcomponent] at hsubset
  have hmaps : MapsTo B₀ depthHalfPlane (returnComponent c U r d mark) :=
    mapsTo_iff_image_subset.mpr hsubset
  have hhol : HolomorphicOn depthHalfPlane (Q ∘ B₀) :=
    ⟨rightHalfPlane_open, fun w hw => (hpair.2.1.2 _ (hmaps hw)).comp w (hB.1.2 _ hw)⟩
  have hCmaps := hpair.2.2.2.1.comp hmaps
  have hCmark : (Q ∘ B₀) (v : ℂ) = z := by
    change Q (B₀ (v : ℂ)) = z
    rw [hmark]
    exact hpair.2.2.2.2.1 hz
  refine ⟨hmaps, ⟨hhol, hpair.2.2.2.2.2.injOn.comp hB.2 hmaps⟩, hCmaps, hCmark, ?_, ?_⟩
  · simpa only [hCmark, Complex.ofReal_re] using rightHalfPlane_derivative_bound hhol hCmaps hvS
  · apply div_le_self (le_of_lt (show 0 < z.re from hz)) hv

private theorem path_meets_disk_frontier {D : Set ℂ} {g : ℝ → ℂ} {N : ℝ}
    (hN : 1 ≤ N) (hg : ContinuousOn g (Icc 1 N))
    (hout : g 1 ∉ D) (hin : g N ∈ D) :
    ∃ v ∈ Icc 1 N, g v ∈ frontier D := by
  by_contra! hn
  have hpre := isPreconnected_Icc.image g hg
  have hsub : g '' Icc 1 N ⊆ interior D ∪ (closure D)ᶜ := by
    rintro w ⟨v, hv, rfl⟩
    by_cases h : g v ∈ closure D
    · exact Or.inl (by
        by_contra h'
        exact hn v hv ⟨h, h'⟩)
    · exact Or.inr h
  have hdis : Disjoint (interior D) (closure D)ᶜ :=
    disjoint_left.mpr fun _ h h' => h' (subset_closure (interior_subset h))
  rcases hpre.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl hdis hsub with hi | ho
  · exact hout (interior_subset (hi (mem_image_of_mem g ⟨le_rfl, hN⟩)))
  · exact (ho (mem_image_of_mem g ⟨hN, le_rfl⟩)) (subset_closure hin)

private theorem completed_iterate_univalent {O : Set ℂ} {f J : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hJ : UnivalentOn O J) {m k : ℕ} (hm : m ≤ k)
    (hk : InjOn ((f^[k]) ∘ J) O) {r : ℂ} (hr : r ≠ 0) :
    UnivalentOn O (fun z => (f^[m]) (J z) / r) := by
  refine ⟨⟨hJ.1.1, fun z hz => (((hf.iterate m) _).comp z (hJ.1.2 z hz)).div_const r⟩, ?_⟩
  intro x hx y hy heq
  apply hk hx hy
  have h := (div_left_inj' hr).mp heq
  have h' := congrArg (f^[k - m]) h
  simpa only [← Function.iterate_add_apply, Nat.sub_add_cancel hm, Function.comp_apply] using h'

private theorem nonzero_univalent_limit
    (U : FreeUltrafilter) (O : ℕ → Set ℂ) (S : Set ℂ)
    (B : ℕ → ℂ → ℂ) (v : ℕ → ℂ) (v₀ w : ℂ)
    (hS : IsDomain S) (hv₀ : v₀ ∈ S)
    (hv : Tendsto v (freeFilter U) (𝓝 v₀))
    (hw : Tendsto (fun n => B n (v n)) (freeFilter U) (𝓝 w))
    (hB : ∀ᶠ n in freeFilter U, UnivalentOn (O n) (B n) ∧
      ∀ z ∈ O n, B n z ≠ 0)
    (hO : ∀ K : Set ℂ, IsCompact K → K ⊆ S → ∀ᶠ n in freeFilter U, K ⊆ O n) :
    ∃ B₀ : ℂ → ℂ, HolomorphicConvergesOn (freeFilter U) O S B B₀ ∧ B₀ v₀ = w ∧
      (InjOn B₀ S ∨ ∃ b : ℂ, EqOn B₀ (fun _ => b) S) := by
  have : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨δ, hδ, hδS⟩ := Metric.isOpen_iff.mp hS.2.1 v₀ hv₀
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hK : Metric.closedBall v₀ (3 * δ / 4) ⊆ S :=
    (Metric.closedBall_subset_ball (by linarith)).trans hδS
  have hbv : ∀ᶠ n in freeFilter U, ‖B n (v n)‖ < ‖w‖ + 1 := by
    exact hw.norm.eventually_lt_const (lt_add_one _)
  have hder : ∀ᶠ n in freeFilter U, ‖deriv (B n) (v n)‖ ≤ 4 * (‖w‖ + 1) / r := by
    filter_upwards [hB, hbv, hO _ (isCompact_closedBall _ _) hK,
      hv.eventually (Metric.ball_mem_nhds v₀ (show 0 < δ / 4 by positivity))]
      with n hn hnval hnK hnv
    have hsub : Metric.ball (v n) r ⊆ O n := by
      intro z hz
      apply hnK
      rw [Metric.mem_closedBall]
      have hz' := Metric.mem_ball.mp hz
      have hv' := Metric.mem_ball.mp hnv
      exact (dist_triangle z (v n) v₀).trans (by dsimp [r] at hz'; linarith)
    have hq := quarter (B n) (v n) r hr
      ⟨⟨Metric.isOpen_ball, fun z hz => hn.1.1.2 z (hsub hz)⟩, hn.1.2.mono hsub⟩
    have hz : (0 : ℂ) ∉ Metric.ball (B n (v n)) (r * ‖deriv (B n) (v n)‖ / 4) := by
      intro hm
      obtain ⟨z, hz, he⟩ := hq hm
      exact hn.2 z (hsub hz) he
    apply (le_div_iff₀ hr).2
    have hle := le_of_not_gt (fun hlt => hz (Metric.mem_ball.mpr hlt))
    rw [dist_zero_left] at hle
    linarith
  have hb (K : Set ℂ) (hKC : IsCompact K) (hKS : K ⊆ S) :
      ∃ M : ℝ, ∀ᶠ n in freeFilter U, K ⊆ O n ∧ ∀ z ∈ K, ‖B n z‖ ≤ M := by
    obtain ⟨_, C, _, hC, hdist⟩ := koebe_compact_bounds (freeFilter U) O S B v v₀
      hS hv₀ hv (hB.mono fun _ h => h.1) hO K hKC hKS
    refine ⟨C * (4 * (‖w‖ + 1) / r) + (‖w‖ + 1), ?_⟩
    filter_upwards [hO K hKC hKS, hdist, hder, hbv] with n hn hdn hdn' hb
    refine ⟨hn, fun z hz => ?_⟩
    calc
      ‖B n z‖ ≤ ‖B n z - B n (v n)‖ + ‖B n (v n)‖ := by simpa [norm_sub_rev, add_comm] using norm_le_insert (B n (v n)) (B n z)
      _ ≤ _ := add_le_add (((hdn z hz).1).trans (mul_le_mul_of_nonneg_left hdn' hC.le)) hb.le
  have hhol := hB.mono fun _ h => h.1.1
  obtain ⟨G, hG⟩ := spherical_ultralimit_of_bounded U O S B hS hhol hb
  rcases finite_spherical_ultralimit U O S B G hS hhol hG with hfin | hinf
  · obtain ⟨_, hlim⟩ := hfin
    let B₀ := scalarFinitePart G
    have hvK : ∀ᶠ n in freeFilter U, v n ∈ Metric.closedBall v₀ (3 * δ / 4) :=
      hv.eventually (Metric.closedBall_mem_nhds _ (by positivity))
    have hconv := (hlim.2.2 (isCompact_closedBall v₀ (3 * δ / 4)) hK).2.tendsto_comp
      (hlim.1.2 v₀ hv₀).continuousAt.continuousWithinAt
      (tendsto_nhdsWithin_iff.mpr ⟨hv, hvK⟩)
    exact ⟨B₀, hlim, tendsto_nhds_unique hconv hw,
      injective_or_constant_ultralimit U O S B B₀ hS hlim (fun K hc hs =>
        ((hO K hc hs).and hB).mono fun _ hn => hn.2.1.2.mono hn.1)⟩
  · obtain ⟨M, hM⟩ := hb {v₀} isCompact_singleton (singleton_subset_iff.mpr hv₀)
    let e := 1 / Real.sqrt (1 + M ^ 2)
    have he : 0 < e := by dsimp [e]; positivity
    have hevent := (hG {v₀} isCompact_singleton (singleton_subset_iff.mpr hv₀)).2 e he
    obtain ⟨n, hn, hn'⟩ := (hM.and hevent).exists
    have hnval := hn.2 v₀ (mem_singleton _)
    have hnch := hn' v₀ (mem_singleton _)
    rw [hinf hv₀] at hnch
    change D12Complex.Chordal.chordal D12Complex.sphereInfty (D12Complex.sphereFinite (B n v₀)) < e at hnch
    rw [(D12Complex.Chordal.chordal_infty.2 _).2] at hnch
    have hle : ‖B n v₀‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (B n v₀), hnval]
    exact ((not_lt_of_ge (one_div_le_one_div_of_le (by positivity)
      (Real.sqrt_le_sqrt (add_le_add_right hle 1)))) hnch).elim


private theorem one_mem_halfPlane : (1 : ℂ) ∈ depthHalfPlane := by
  change 0 < (1 : ℂ).re
  simp

private theorem halfPlane_domain : IsDomain depthHalfPlane :=
  ⟨⟨1, one_mem_halfPlane⟩, rightHalfPlane_open, rightHalfPlane_convex.isPreconnected⟩

private theorem stretch_domains (l : Filter ℕ) (J G : ℕ → ℂ → ℂ) (x : ℕ → ℂ)
    (h : ∀ R, StretchNeighborhood R → ∀ᶠ n in l,
      J n 1 = x n ∧ UnivalentOn R (J n) ∧ UnivalentOn R (G n)) :
    ∃ O : ℕ → Set ℂ, (∀ᶠ n in l,
      J n 1 = x n ∧ UnivalentOn (O n) (J n) ∧ UnivalentOn (O n) (G n)) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ depthHalfPlane → ∀ᶠ n in l, K ⊆ O n := by
  classical
  let S := depthHalfPlane
  let _ : LocallyCompactSpace S := rightHalfPlane_open.locallyCompactSpace
  let E := CompactExhaustion.choice S
  let K : ℕ → Set ℂ := fun k => Subtype.val '' E k
  have hc (k : ℕ) : IsCompact (K k) := (E.isCompact k).image continuous_subtype_val
  have hs (k : ℕ) : K k ⊆ S := by rintro _ ⟨z, _, rfl⟩; exact z.property
  have hm : Monotone K := fun _ _ hkl => image_mono (E.subset hkl)
  have hstep (k : ℕ) : K k ⊆ interior (K (k + 1)) :=
    (image_mono (E.subset_interior_succ k)).trans
      (rightHalfPlane_open.isOpenEmbedding_subtypeVal.isOpenMap.image_interior_subset _)
  obtain ⟨k₀, hk₀⟩ := E.exists_superset_of_isCompact (isCompact_singleton (x := ⟨1, one_mem_halfPlane⟩))
  have h1 (k : ℕ) : (1 : ℂ) ∈ interior (K (k₀ + k + 1)) :=
    hstep _ (hm (Nat.le_add_right ..) ⟨⟨1, one_mem_halfPlane⟩, hk₀ (mem_singleton _), rfl⟩)
  let R := fun k => interior (K (k₀ + k + 1))
  have hrmono : Monotone R := fun _ _ hkl => interior_mono (hm (by omega))
  let good := fun n k => J n 1 = x n ∧ UnivalentOn (R k) (J n) ∧ UnivalentOn (R k) (G n)
  have hg (k : ℕ) : ∀ᶠ n in l, good n k := by
    have hsub : closure (R k) ⊆ K (k₀ + k + 1) :=
      closure_minimal interior_subset (hc _).isClosed
    exact h _ ⟨isOpen_interior, h1 _, (hc _).of_isClosed_subset isClosed_closure hsub,
      hsub.trans (hs _)⟩
  let O := fun n => ⋃ k, ⋃ (_ : good n k), R k
  have ho (n : ℕ) : IsOpen (O n) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior
  refine ⟨O, (hg 0).mono ?_, ?_⟩
  · intro n hn
    have hu (F : ℂ → ℂ) (hF : ∀ k, good n k → UnivalentOn (R k) F) : UnivalentOn (O n) F := by
      refine ⟨⟨ho n, ?_⟩, ?_⟩
      · intro z hz
        obtain ⟨k, hk⟩ := mem_iUnion.mp hz
        obtain ⟨hgk, hzk⟩ := mem_iUnion.mp hk
        exact (hF k hgk).1.2 z hzk
      · intro z hz w hw he
        obtain ⟨k, hk⟩ := mem_iUnion.mp hz
        obtain ⟨j, hj⟩ := mem_iUnion.mp hw
        obtain ⟨hgk, hzk⟩ := mem_iUnion.mp hk
        obtain ⟨hgj, hwj⟩ := mem_iUnion.mp hj
        rcases le_total k j with hkj | hjk
        · exact (hF j hgj).2 (hrmono hkj hzk) hwj he
        · exact (hF k hgk).2 hzk (hrmono hjk hwj) he
    exact ⟨hn.1, hu _ (fun _ hk => hk.2.1), hu _ (fun _ hk => hk.2.2)⟩
  · intro L hL hLS
    have hpre : IsCompact (Subtype.val ⁻¹' L : Set S) :=
      rightHalfPlane_open.isOpenEmbedding_subtypeVal.isEmbedding.isCompact_iff.mpr (by
        rwa [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hLS])
    obtain ⟨k, hk⟩ := E.exists_superset_of_isCompact hpre
    filter_upwards [hg k] with n hn z hz
    have hzK : z ∈ K k := ⟨⟨z, hLS hz⟩, hk hz, rfl⟩
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hn, hstep _ (hm (by omega) hzK)⟩⟩

private theorem lift_uniformDiskError {μ : ℂ → ℂ} {E : Set ℂ}
    (hE : LiftLebesgueSet μ E) {x : ℕ → ℂ} (hx : ∀ n, x n ∈ E)
    (hμ : AEMeasurable μ planeArea) (hbound : ∀ᵐ z ∂planeArea, ‖μ z‖ ≤ 1) :
    UniformDiskError μ x := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hE.2.2 ε hε
  refine ⟨δ, hδ, ?_⟩
  intro n t ht htδ
  have hint : IntegrableOn (fun z => μ z - μ (x n)) (disk (x n) t) planeArea := by
    let : IsFiniteMeasure (planeArea.restrict (disk (x n) t)) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono (μ := planeArea) (t := Metric.closedBall (x n) t)
          Metric.ball_subset_closedBall).trans_lt
          ((isCompact_closedBall (x n) t).measure_lt_top (μ := planeArea))⟩
    change Integrable _ (planeArea.restrict (disk (x n) t))
    apply Integrable.of_bound ((hμ.mono_measure Measure.restrict_le_self).aestronglyMeasurable.sub
      aestronglyMeasurable_const) 2
    filter_upwards [ae_mono Measure.restrict_le_self hbound] with z hz
    have hnorm := (hE.2.1 _ (hx n)).1
    change ‖μ z - μ (x n)‖ ≤ 2
    linarith [norm_sub_le (μ z) (μ (x n))]
  rw [← ofReal_integral_norm_eq_lintegral_enorm hint]
  apply ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < Real.pi * t ^ 2 * ε) |>.2
  have he := (abs_lt.mp (h t ⟨ht, htδ⟩ _ (hx n))).2
  exact (div_lt_iff₀ (by positivity : 0 < Real.pi * t ^ 2)).mp he |>.trans_eq (mul_comm _ _)


private theorem graph_covers_circle_coordinate {H : ℝ} (hH : 0 < H)
    {Φ : ℝ → AddCircle H → ℂ} {Ξ : ℂ → ℂ}
    {α γ X B s t R ε u : ℝ}
    (hemb : Topology.IsEmbedding (annulusCylinderMap Φ α γ))
    (hchart : AnnulusChartOn Φ id Ξ B α γ 1 X s t R ε)
    (hX : X ∈ Icc α γ) (hε : 0 < ε) (hsmall : 6 * ε < H)
    (hst : s ≤ X - ε ∧ X + ε ≤ t)
    (hu : Icc (u - 2 * ε) (u + 2 * ε) ⊆ Icc (-R) R)
    (hΞ : ContinuousOn Ξ (returnRectangle s t (-R) R)) :
    ∃ z ∈ returnRectangle s t (-R) R, |z.re - X| < ε ∧
      Ξ z = Φ X (↑(B + u) : AddCircle H) := by
  let : Fact (0 < H) := ⟨hH⟩
  obtain ⟨g, hg, hgraph, _, _⟩ := hchart.2.1
  let L := Icc (u - 2 * ε) (u + 2 * ε)
  let z : ℝ → ℂ := fun y => ⟨g y, y⟩
  have hz (y : ℝ) (hy : y ∈ L) : z y ∈ returnRectangle s t (-R) R := by
    have hr := abs_lt.mp (hgraph y (hu hy)).1
    exact ⟨⟨by change s ≤ g y; linarith [hst.1, hr.1],
      by change g y ≤ t; linarith [hst.2, hr.2]⟩, hu hy⟩
  let : Nonempty (Icc α γ × AddCircle H) := ⟨⟨⟨X, hX⟩, 0⟩⟩
  let F := annulusCylinderMap Φ α γ
  let e := Function.invFun F
  have he : Function.LeftInverse e F := Function.leftInverse_invFun hemb.injective
  have hc : MapsTo (Ξ ∘ z) L (range F) := by
    intro y hy
    obtain ⟨Y, hY⟩ := (hgraph y (hu hy)).2
    exact ⟨(⟨X, hX⟩, Y), hY⟩
  have hcont : ContinuousOn (fun y => e (Ξ (z y))) L := by
    rw [hemb.isInducing.continuousOn_iff]
    apply (hΞ.comp (s := L) ?_ hz).congr
    · intro y hy
      exact (Function.invFun_eq) (hc hy)
    · exact (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        ((hg.mono hu).prodMk continuous_id.continuousOn))
  let a₀ := B + u - 3 * ε
  let ec := AddCircle.openPartialHomeomorphCoe (p := H) (a := a₀)
  have hlift (y : ℝ) (hy : y ∈ L) :
      ∃ w : ℝ, |w - y| < ε ∧ B + w ∈ ec.source ∧
        (e (Ξ (z y))).2 = ec (B + w) := by
    obtain ⟨x, w, hx, _, hw, heq⟩ := hchart.1 (z y) (hz y hy)
    change |w - y| < ε at hw
    have hsource : B + w ∈ ec.source := by
      change a₀ < B + w ∧ B + w < a₀ + H
      have hw' := abs_lt.mp hw
      exact ⟨by dsimp [a₀]; linarith [hy.1, hw'.1],
        by dsimp [a₀]; linarith [hy.2, hw'.2]⟩
    refine ⟨w, hw, hsource, ?_⟩
    change _ = (↑(B + w) : AddCircle H)
    rw [← heq]
    exact congrArg Prod.snd (he (⟨x, ⟨hx.1.le, hx.2.le⟩⟩, ↑(B + w)))
  let k := fun y => ec.symm (e (Ξ (z y))).2
  have hk : ContinuousOn k L := by
    apply ec.continuousOn_invFun.comp (continuous_snd.comp_continuousOn hcont)
    intro y hy
    obtain ⟨w, _, hw, heq⟩ := hlift y hy
    change (e (Ξ (z y))).2 ∈ ec.target
    rw [heq]
    exact ec.map_source hw
  have hclose (y : ℝ) (hy : y ∈ L) : |k y - (B + y)| < ε := by
    obtain ⟨w, hw, hws, heq⟩ := hlift y hy
    dsimp [k]
    rw [heq, ec.left_inv hws, add_sub_add_left_eq_sub]
    exact hw
  have hlu : u - 2 * ε ≤ u + 2 * ε := by linarith
  have hlow := (abs_lt.mp (hclose _ ⟨le_rfl, hlu⟩)).2
  have hhigh := (abs_lt.mp (hclose _ ⟨hlu, le_rfl⟩)).1
  obtain ⟨y, hy, hyk⟩ := intermediate_value_Icc hlu hk
    (show B + u ∈ Icc (k (u - 2 * ε)) (k (u + 2 * ε)) by
      constructor <;> linarith)
  obtain ⟨w, hw, hws, heq⟩ := hlift y hy
  have hw' : B + w = B + u := by
    rw [← hyk]
    exact (congrArg ec.symm heq).trans (ec.left_inv hws) |>.symm
  obtain ⟨v, hv⟩ := (hgraph y (hu hy)).2
  have hv' : (e (Ξ (z y))).2 = v := by
    rw [← hv]
    exact congrArg Prod.snd (he (⟨X, hX⟩, v))
  refine ⟨z y, hz y hy, (hgraph y (hu hy)).1, ?_⟩
  rw [← hv, ← hv', heq, hw']
  rfl


private theorem section_coordinates {U : FreeUltrafilter}
    {f : ℂ → ℂ} {χ : ℕ → ℂ → ℂ}
    {p q : ℕ → ℕ} {a b α γ X s t : ℝ} {H : ℕ → ℝ}
    {Φ : (n : ℕ) → ℝ → AddCircle (H n) → ℂ}
    (hH : H = fun n => returnHeight (p n) (q n) a b)
    (hpos : ∀ᶠ n in freeFilter U, 0 < p n ∧ 0 < q n)
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α)
    (hαs : α < s) (hsX : s < X) (hXt : X < t) (htγ : t < γ)
    (hsec : Specs.YeChenExp.LInnerKernel.IsSectionAnnulus U Φ χ f p q a b (Ioi 0) X 1)
    (hχ : ∀ j n, ContinuousOn (annulusIterateChart f (χ n) (p n) (q n) j)
      (returnRectangle s t (-(max a b + 1)) (max a b + 1))) :
    let R := max a b + 1
    let K := returnRectangle s t (-R) R
    (∀ᶠ n in freeFilter U, ∀ w ∈ annulusCrossSection (Φ n) X,
      ∃ j : ℤ, ∃ Z ∈ K, w = annulusIterateChart f (χ n) (p n) (q n) j Z) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ n in freeFilter U, ∀ j : ℤ, ∀ Z ∈ K,
      annulusIterateChart f (χ n) (p n) (q n) j Z ∈ annulusCrossSection (Φ n) X →
      |Z.re - X| < ε := by
  subst H
  dsimp only
  have hR : 0 < max a b + 1 := by linarith [le_max_left a b]
  have hI : IsAnnulusInterval (Ioi 0) α γ :=
    ⟨by linarith, fun _ hy => hα.trans_le hy.1⟩
  have hX : X ∈ Ioo α γ := ⟨by linarith, by linarith⟩
  obtain ⟨hnest, hcharts⟩ := hsec.2 α γ hI hX
  have hc := hcharts s t hαs (hsX.le.trans hXt.le) htγ _ hR
  refine ⟨?_, ?_⟩
  · let ε := min (min (X - s) (t - X)) (min (min a b / 8) (1 / 4))
    have hε : 0 < ε := by dsimp [ε]; positivity
    have h1 : ε ≤ X - s := (min_le_left ..).trans (min_le_left ..)
    have h2 : ε ≤ t - X := (min_le_left ..).trans (min_le_right ..)
    have h3 : ε ≤ min a b / 8 := (min_le_right ..).trans (min_le_left ..)
    have h4 : ε ≤ 1 / 4 := (min_le_right ..).trans (min_le_right ..)
    filter_upwards [hpos, hnest, hc ε hε] with n hn hN hC w hw
    obtain ⟨v, rfl⟩ := hw
    obtain ⟨hH, hcells⟩ := height_cells_finite hn.1 hn.2 ha hb
    obtain ⟨j, u, _, hu, rfl⟩ := hcells v
    have hu' : u ≤ max a b := hu.2.le.trans (by
      unfold annulusSliceHeight Specs.YeChenExp.CAnnulusDef.annulusSliceHeight
      split
      · exact le_max_left ..
      · exact le_max_right ..)
    have hHmin : min a b ≤ returnHeight (p n) (q n) a b := by
      have hp : (returnGCD (p n) (q n) : ℝ) ≤ p n := by
        exact_mod_cast Nat.le_of_dvd hn.1 (Nat.gcd_dvd_left _ _)
      have hg : 0 < (returnGCD (p n) (q n) : ℝ) := by
        exact_mod_cast Nat.gcd_pos_of_pos_left _ hn.1
      unfold returnHeight
      apply (le_div_iff₀ hg).2
      have hpa := mul_le_mul_of_nonneg_right hp (show 0 ≤ min a b from le_min ha.le hb.le)
      have hpb := mul_le_mul_of_nonneg_left (min_le_right a b) (Nat.cast_nonneg (α := ℝ) (p n))
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (q n)) ha.le]
    have hemb : Topology.IsEmbedding (annulusCylinderMap (Φ n) α γ) := hN.1
    have huK : Icc (u - 2 * ε) (u + 2 * ε) ⊆ Icc (-(max a b + 1)) (max a b + 1) := by
      intro y hy
      exact ⟨by linarith [hu.1, hy.1, le_max_left a b],
        by linarith [hu', hy.2]⟩
    obtain ⟨Z, hZ, _, heq⟩ :=
      graph_covers_circle_coordinate hH hemb (hC (j : ℤ))
        ⟨hX.1.le, hX.2.le⟩ hε (by linarith) ⟨by linarith, by linarith⟩ huK (hχ _ _)
    exact ⟨j, Z, hZ, heq.symm⟩
  · intro ε hε
    filter_upwards [hc ε hε] with n hn j Z hZ hmem
    obtain ⟨g, _, hg, _, heq⟩ := (hn j).2.1
    have hr := (heq Z hZ).mp hmem
    rw [hr]
    exact (hg _ hZ.2).1

private theorem compact_ultrafilter_mark {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    (U : FreeUltrafilter) (hK : IsCompact K) (y : ℕ → Y)
    (hy : ∀ᶠ n in freeFilter U, y n ∈ K) :
    ∃ y₀ ∈ K, Tendsto y (freeFilter U) (𝓝 y₀) :=
  hK.ultrafilter_le_nhds' (U.1.map y) hy

private theorem band_chart {U : FreeUltrafilter} {f : ℂ → ℂ} {χ : ℕ → ℂ → ℂ}
    {p q : ℕ → ℕ} {a b Xminus X Xplus s t R : ℝ}
    {H : ℕ → ℝ} {Φ : (n : ℕ) → ℝ → AddCircle (H n) → ℂ}
    (hminus : 0 < Xminus) (hs : Xminus < s) (hsX : s < X)
    (hXt : X < t) (ht : t < Xplus) (hR : 0 < R)
    (hsec : IsSectionAnnulus U Φ χ f p q a b (Ioi 0) X 1) :
    ∀ᶠ n in freeFilter U, ∀ j : ℤ, ∀ z ∈ returnRectangle s t (-R) R,
      annulusIterateChart f (χ n) (p n) (q n) j z ∈
        closure (annulusInnerDisk (Φ n) Xminus) \ annulusInnerDisk (Φ n) Xplus := by
  have hx : X ∈ Ioo Xminus Xplus := ⟨hs.trans hsX, hXt.trans ht⟩
  have hI : IsAnnulusInterval (Ioi 0) Xminus Xplus :=
    ⟨hx.1.le.trans hx.2.le, fun _ h => hminus.trans_le h.1⟩
  obtain ⟨hN, hC⟩ := hsec.2 Xminus Xplus hI hx
  filter_upwards [hN, hC s t hs (hsX.le.trans hXt.le) ht R hR 1 zero_lt_one] with n hn hc j z hz
  obtain ⟨x, y, hx', _, _, hxy⟩ := (hc j).1 z hz
  have he := (hn.2.2.2 _ ⟨le_rfl, hI.1⟩ _ ⟨hI.1, le_rfl⟩ hI.1).2.2
  have hm : annulusIterateChart f (χ n) (p n) (q n) j z ∈
      range (fun w : Ioo Xminus Xplus × AddCircle (H n) => (Φ n) w.1.val w.2) :=
    ⟨(⟨x, hx'⟩, _), hxy⟩
  change Set.range _ = _ at he
  simp only [id_eq] at he
  rw [he] at hm
  exact ⟨subset_closure hm.1, fun h => hm.2 (subset_closure h)⟩

/-- The normalized full return converges to the chart composed with the sum of the two translations. -/
private theorem normalized_full_return {U : FreeUltrafilter} {f P : ℂ → ℂ}
    {r : ℕ → ℝ} {p q : ℕ → ℕ} {a b : ℝ}
    (hr : ∀ n, (r n : ℂ) ≠ 0) (hf : Differentiable ℂ f)
    (hP : UnivalentOn depthHalfPlane P)
    (h : ReturnData U.1 f (Ioi 0) (fun n z => (r n : ℂ) * P z) p q a b) :
    HolomorphicConvergesOn (freeFilter U) (fun _ => depthHalfPlane) depthHalfPlane
      (fun n z => (f^[returnTime (p n) (q n)]) ((r n : ℂ) * P z) / (r n : ℂ))
      (fun z => P (z + ((a - b : ℝ) : ℂ) * Complex.I)) := by
  let chart := fun n z => (r n : ℂ) * P z
  let shift := fun z : ℂ => z + ((a - b : ℝ) : ℂ) * Complex.I
  have hs : MapsTo shift depthHalfPlane depthHalfPlane :=
    fun _ hz => verticalTranslate_mem_halfPlane hz (a - b)
  have hd : Differentiable ℂ shift := differentiable_id.add_const _
  have hrtn : ReturnConverges U.1.toFilter (returnStrip (Ioi 0)) f chart
      (fun n => returnTime (p n) (q n)) (a - b) := by
    simpa only [Nat.one_mul, Nat.cast_one, one_mul] using
      returnMultiple_converges U.1 f (Ioi 0) chart p q a b isOpen_Ioi
        h.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1
        h.2.2.2.2.2.2.2.2.2.2.1 1
  refine ⟨⟨rightHalfPlane_open, fun z hz => (hP.1.2 _ (hs hz)).comp z (hd z)⟩,
    Eventually.of_forall (fun n => ⟨rightHalfPlane_open, fun z hz =>
      (((hf.iterate _) _).comp z ((hP.1.2 z hz).const_mul (r n : ℂ))).div_const _⟩), ?_⟩
  intro K hK hKS
  obtain ⟨x₀, x₁, y₀, y₁, hRS, _, hsh, hm, hconv⟩ := hrtn hK hKS
  let R := returnRectangle x₀ x₁ y₀ y₁
  have huc := (rectangle_compact x₀ x₁ y₀ y₁).uniformContinuousOn_of_continuous
    (fun z hz => (hP.1.2 z (hRS hz)).continuousAt.continuousWithinAt : ContinuousOn P R)
  refine ⟨Eventually.of_forall fun _ => hKS, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hδP⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [hm, Metric.tendstoUniformlyOn_iff.mp hconv δ hδ] with n hn hdist z hz
  obtain ⟨hM, heq⟩ := returnMap_spec (hn hz)
  have hval : (f^[returnTime (p n) (q n)]) (chart n z) / (r n : ℂ) =
      P (returnMap f (chart n) (interior R) (returnTime (p n) (q n)) z) := by
    rw [← heq]
    exact mul_div_cancel_left₀ _ (hr n)
  rw [dist_comm]
  change dist ((f^[returnTime (p n) (q n)]) (chart n z) / (r n : ℂ)) (P (shift z)) < ε
  rw [hval]
  exact hδP _ (interior_subset hM) _ (interior_subset (hsh hz)) (by simpa only [dist_comm, shift] using hdist z hz)

private theorem iterate_lifts_eq {f : ℂ → ℂ} {k : ℕ} {I : Set ℝ}
    {g h : ℝ → ℂ} (hI : IsPreconnected I)
    (hlocal : ∀ z : ℂ, ∃ V ∈ 𝓝 z, InjOn (f^[k]) V)
    (hg : ContinuousOn g I) (hh : ContinuousOn h I)
    (he : EqOn ((f^[k]) ∘ g) ((f^[k]) ∘ h) I)
    {v : ℝ} (hv : v ∈ I) (hv' : g v = h v) : EqOn g h I := by
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hI
  let K : Set I := {x | g x = h x}
  have hg' := continuousOn_iff_continuous_domRestrict.mp hg
  have hh' := continuousOn_iff_continuous_domRestrict.mp hh
  have hclosed : IsClosed K := isClosed_eq hg' hh'
  have hopen : IsOpen K := isOpen_iff_mem_nhds.mpr fun z hz => by
    obtain ⟨V, hV, hVI⟩ := hlocal (g z)
    have hz' : g z = h z := hz
    have hgv := hg'.continuousAt.preimage_mem_nhds hV (x := z)
    have hhv := hh'.continuousAt.preimage_mem_nhds (x := z) (hz' ▸ hV)
    filter_upwards [hgv, hhv] with w hw hw'
    exact hVI hw hw' (he w.property)
  have hK := (show IsClopen K from ⟨hclosed, hopen⟩).eq_univ ⟨⟨v, hv⟩, hv'⟩
  intro y hy
  have : (⟨y, hy⟩ : I) ∈ K := hK ▸ mem_univ _
  exact this

private theorem exp_iterate_local_inj {c : ℂ} (hc : c ≠ 0) (k : ℕ) (z : ℂ) :
    ∃ V ∈ 𝓝 z, InjOn ((Specs.YeChenExp.Exp.f c)^[k]) V := by
  have h := hasDerivAt_iterate c k z
  have hne : (∏ j ∈ Finset.range k, (Specs.YeChenExp.Exp.f c)^[j + 1] z) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => iterate_ne_zero hc (Nat.succ_pos j) _
  have hf : Differentiable ℂ ((Specs.YeChenExp.Exp.f c)^[k]) := fun w =>
    (hasDerivAt_iterate c k w).differentiableAt
  have hs := (hf.contDiff.contDiffAt : ContDiffAt ℂ 1 ((Specs.YeChenExp.Exp.f c)^[k]) z).hasStrictDerivAt' h one_ne_zero
  refine ⟨_, hs.eventually_left_inverse hne, ?_⟩
  intro x hx y hy he
  exact hx.symm.trans ((congrArg _ he).trans hy)


/-- A constant completed-return limit allows the inverse near the crossing to lift
the entire real segment. Uniqueness identifies its initial point with the original orbit. -/
private theorem constant_return_forces_band
    {U : FreeUltrafilter} {c : ℂ} (hc : c ≠ 0)
    {r : ℕ → ℝ} (hr : ∀ n, (r n : ℂ) ≠ 0)
    {T t i : ℕ → ℕ} {N : ℝ} (hN : 1 ≤ N)
    {v : ℕ → ℝ} {Z : ℕ → ℂ} {z₀ : ℂ}
    {J : ℕ → ℂ → ℂ} {x : ℕ → ℂ} {P : ℂ → ℂ}
    {O : ℕ → Set ℂ} {F : ℂ → ℂ} {B₀ : ℂ → ℂ}
    {band : ℕ → Set ℂ} {W : Set ℂ}
    (hW : IsOpen W) (hzW : z₀ ∈ W) (hzS : z₀ ∈ depthHalfPlane)
    (hd : deriv F z₀ ≠ 0) (hZ : Tendsto Z (freeFilter U) (𝓝 z₀))
    (hBand : ∀ᶠ n in freeFilter U, ∀ z ∈ W,
      (Specs.YeChenExp.Exp.f c)^[t n] ((r n : ℂ) * P z) ∈ band n)
    (hP : HolomorphicOn depthHalfPlane P)
    (hF : HolomorphicConvergesOn (freeFilter U) (fun _ => depthHalfPlane) depthHalfPlane
      (fun n z => (Specs.YeChenExp.Exp.f c)^[T n] ((r n : ℂ) * P z) / (r n : ℂ)) F)
    (hB : CompactConvergesOn (freeFilter U) O depthHalfPlane
      (fun n z => (Specs.YeChenExp.Exp.f c)^[i n + (T n - t n)] (J n z) / (r n : ℂ)) B₀)
    (hconst : EqOn B₀ (fun _ => F z₀) depthHalfPlane)
    (hmarks : ∀ᶠ n in freeFilter U, t n ≤ T n ∧ v n ∈ Icc 1 N ∧
      (Specs.YeChenExp.Exp.f c)^[i n] (J n (v n : ℂ)) = (Specs.YeChenExp.Exp.f c)^[t n] ((r n : ℂ) * P (Z n)) ∧
      J n 1 = x n ∧ UnivalentOn (O n) (J n)) :
    ∀ᶠ n in freeFilter U, (Specs.YeChenExp.Exp.f c)^[i n] (x n) ∈ band n := by
  let l := freeFilter U
  let f := Specs.YeChenExp.Exp.f c
  let Fₙ := fun n z => (f^[T n]) ((r n : ℂ) * P z) / (r n : ℂ)
  let B := fun n z => (f^[i n + (T n - t n)]) (J n z) / (r n : ℂ)
  let I := Icc (1 : ℝ) N
  let L := Complex.ofReal '' I
  have hL : IsCompact L := isCompact_Icc.image Complex.continuous_ofReal
  have hLS : L ⊆ depthHalfPlane := by
    rintro _ ⟨y, hy, rfl⟩
    change 0 < (y : ℂ).re
    simpa only [Complex.ofReal_re] using zero_lt_one.trans_le hy.1
  have : l.NeBot := U.1.neBot
  obtain ⟨ρ, σ, hρ, hσ, hsub, g, G, _, _, _, _, hG, hGlim, _⟩ :=
    regularInverseGermConvergence l (fun _ => depthHalfPlane) depthHalfPlane Fₙ F z₀ W
      hF hzS hd hW hzW
  let V := Metric.ball (F z₀) σ
  have hBV : ∀ᶠ n in l, MapsTo (B n) L V := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hB hL hLS).2 σ hσ] with n hn z hz
    have hh := hn z hz
    rw [hconst (hLS hz)] at hh
    exact Metric.mem_ball.mpr (by simpa only [dist_comm] using hh)
  filter_upwards [hG, hGlim.2.1, hmarks, hBand, (hB hL hLS).1, hBV,
    hZ.eventually (Metric.ball_mem_nhds z₀ hρ)] with n hGn hGh hn hb hnL hnB hnZ
  obtain ⟨hnt, hnv, hcross, hJx, hJ⟩ := hn
  let u := fun y : ℝ => (f^[i n]) (J n (y : ℂ))
  let w := fun y : ℝ => (f^[t n]) ((r n : ℂ) * P (G n (B n (y : ℂ))))
  have hcast : MapsTo Complex.ofReal I (O n) := fun y hy => hnL (mem_image_of_mem _ hy)
  have hmaps : MapsTo (fun y : ℝ => B n (y : ℂ)) I V :=
    fun y hy => hnB (mem_image_of_mem _ hy)
  have hU : ContinuousOn u I := by
    have hcontJ : ContinuousOn (J n) (O n) := fun z hz =>
      (hJ.1.2 z hz).continuousAt.continuousWithinAt
    exact (continuous_iff_continuousAt.mpr (fun z =>
      (hasDerivAt_iterate c (i n) z).continuousAt)).comp_continuousOn
        (hcontJ.comp Complex.continuous_ofReal.continuousOn hcast)
  have hBcont : ContinuousOn (fun y : ℝ => B n (y : ℂ)) I := by
    have hEqFun : (fun y : ℝ => B n (y : ℂ)) =
        fun y : ℝ => (f^[T n - t n]) (u y) / (r n : ℂ) := by
      funext y
      dsimp [B, u]
      rw [Nat.add_comm (i n), Function.iterate_add_apply]
    rw [hEqFun]
    exact ((continuous_iff_continuousAt.mpr
      (fun z => (hasDerivAt_iterate c (T n - t n) z).continuousAt)).comp_continuousOn hU).div_const _
  have hwcont : ContinuousOn w I := by
    have hgcont : ContinuousOn (G n) V := fun z hz => (hGh.2 z hz).continuousAt.continuousWithinAt
    have hPcont : ContinuousOn P depthHalfPlane :=
      fun z hz => (hP.2 z hz).continuousAt.continuousWithinAt
    have hm : MapsTo (fun y : ℝ => G n (B n (y : ℂ))) I depthHalfPlane :=
      fun y hy => (hsub (Metric.ball_subset_closedBall (hGn.2.2.1 (hmaps hy)))).1
    exact ((continuous_iff_continuousAt.mpr fun z => (hasDerivAt_iterate c (t n) z).continuousAt)).comp_continuousOn
      ((hPcont.comp (hgcont.comp hBcont hmaps) hm).const_mul (r n : ℂ))
  have huEval (y : ℝ) : (f^[T n - t n]) (u y) / (r n : ℂ) = B n (y : ℂ) := by
    dsimp [u, B]
    rw [← Function.iterate_add_apply, Nat.add_comm]
  have hwEval (y : ℝ) : (f^[T n - t n]) (w y) / (r n : ℂ) = Fₙ n (G n (B n (y : ℂ))) := by
    dsimp [w, Fₙ]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hnt]
  have hEq : EqOn ((f^[T n - t n]) ∘ u) ((f^[T n - t n]) ∘ w) I := by
    intro y hy
    apply (div_left_inj' (hr n)).mp
    change (f^[T n - t n]) (u y) / (r n : ℂ) = (f^[T n - t n]) (w y) / (r n : ℂ)
    rw [huEval, hwEval, hGn.2.2.2 (hmaps hy)]
  have hZv : Fₙ n (Z n) = B n (v n : ℂ) := by
    rw [← huEval]
    dsimp [u, Fₙ]
    rw [hcross, ← Function.iterate_add_apply, Nat.sub_add_cancel hnt]
  have hGv := hGn.2.1.2 (hGn.2.2.1 (hmaps hnv)) hnZ
    ((hGn.2.2.2 (hmaps hnv)).trans hZv.symm)
  have hwv : u (v n) = w (v n) := by
    dsimp [u, w]
    rw [hGv, hcross]
  have h1 : (1 : ℝ) ∈ I := ⟨le_rfl, hN⟩
  have hw1 := iterate_lifts_eq isPreconnected_Icc (exp_iterate_local_inj hc _)
    hU hwcont hEq hnv hwv h1
  change (f^[i n]) (J n ((1 : ℝ) : ℂ)) = w 1 at hw1
  rw [Complex.ofReal_one, hJx] at hw1
  rw [hw1]
  exact hb _ (hsub (Metric.ball_subset_closedBall (hGn.2.2.1 (hmaps h1)))).2

private theorem crossing_image_regular
    (hregular : Specs.YeChenExp.LLiftImage.liftImage_regular_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ E : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {O : ℕ → Set ℂ} {J : ℕ → ℂ → ℂ} {m : ℕ → ℕ} {B₀ : ℂ → ℂ}
    (hregime : Specs.YeChenExp.MRegime.MRegime c μ)
    (hΓ : Specs.YeChenExp.CPuzzleDef.PuzzleBoundary c Γ)
    (hr : IsScale U r) (hE : LiftLebesgueSet μ E)
    (hx : ∀ᶠ n in freeFilter U, J n 1 ∈ E)
    (hm : ∀ᶠ n in freeFilter U, 1 ≤ m n ∧ UnivalentOn (O n) (J n) ∧
      UnivalentOn (O n) (fun z => (Specs.YeChenExp.Exp.f c)^[m n] (J n z) / (r n : ℂ)))
    (hB : CompactConvergesOn (freeFilter U) O depthHalfPlane
      (fun n z => (Specs.YeChenExp.Exp.f c)^[m n] (J n z) / (r n : ℂ)) B₀)
    (hInj : InjOn B₀ depthHalfPlane) :
    MapsTo B₀ depthHalfPlane (closedSingularSet c U r)ᶜ := by
  classical
  have : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨n₀, hn₀⟩ := hx.exists
  let J' := fun n => if J n 1 ∈ E then J n else fun _ => J n₀ 1
  have hJ' : ∀ᶠ n in freeFilter U, J' n = J n := hx.mono fun n hn => ite_eq_left hn
  have hx' (n : ℕ) : J' n 1 ∈ E := by
    dsimp [J']
    split_ifs with hn <;> assumption
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hE.1
  have hline := hregime.1.2.2.2.1
  obtain ⟨F, _, _, _, hF⟩ := hline.2
  have hbound : ∀ᵐ z ∂planeArea, ‖μ z‖ ≤ 1 := by
    filter_upwards [hF] with z hz
    rw [hz]
    by_cases hmem : z ∈ F <;> simp [hmem]
  have hm' : ∀ᶠ n in freeFilter U, 1 ≤ m n ∧ UnivalentOn (O n) (J' n) ∧
      UnivalentOn (O n) (fun z => (Specs.YeChenExp.Exp.f c)^[m n] (J' n z) / (r n : ℂ)) := by
    filter_upwards [hm, hJ'] with n hn he
    rwa [he]
  have hB' : CompactConvergesOn (freeFilter U) O depthHalfPlane
      (fun n z => (Specs.YeChenExp.Exp.f c)^[m n] (J' n z) / (r n : ℂ)) B₀ := by
    intro K hK hKS
    refine ⟨(hB hK hKS).1, ?_⟩
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hJ', Metric.tendstoUniformlyOn_iff.mp (hB hK hKS).2 ε hε] with n he hn z hz
    rw [he]
    exact hn z hz
  have h₂ : (2 : ℂ) ∈ depthHalfPlane := by change 0 < (2 : ℂ).re; norm_num
  have hncon : ∃ v ∈ depthHalfPlane, ∃ w ∈ depthHalfPlane, B₀ v ≠ B₀ w :=
    ⟨1, one_mem_halfPlane, 2, h₂, fun he => (by norm_num : (1 : ℂ) ≠ 2)
      (hInj one_mem_halfPlane h₂ he)⟩
  obtain ⟨hreg, hdis⟩ := hregular c μ Γ U r O depthHalfPlane J' m B₀ hregime hΓ hr
    halfPlane_domain one_mem_halfPlane ⟨R, Eventually.of_forall fun n => by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hR (hx' n)⟩
    (fun n => (hE.2.1 _ (hx' n)).1) (lift_uniformDiskError hE hx' hline.1 hbound)
    hm' hB' hncon
  exact mapsTo_iff_image_subset.mpr (hreg.trans hdis)

set_option maxHeartbeats 600000 in
/-- The premature crossing and its Schwarz–Pick estimate, conditional on the lift-image inclusion. -/
theorem fixed_disk_crossing_conditional :
    Specs.YeChenExp.LLiftImage.liftImage_regular_type →
      Specs.YeChenExp.LFixedCrossing.fixed_disk_crossing_type := by
  classical
  intro hregular c μ U r d mark Γ E hdata hΓ hE
  dsimp only
  intro P Q hpair p q a b W V Xminus X Xplus hminus hminusX hXplus
    hret hsec N hN x s i J hstretch hentry
  let l := freeFilter U
  let f := Specs.YeChenExp.Exp.f c
  let chart := fun n z => (r n : ℂ) * P z
  let T := fun n => returnTime (p n) (q n)
  let Φ := fun n => annulusPhi f (chart n) (W n) (V n) (p n) (q n) a b
  let D := fun y n => annulusInnerDisk (Φ n) y
  let I := Icc (1 : ℝ) N
  let L := Complex.ofReal '' I
  let u := fun n (v : ℝ) => (f^[i n]) (J n (v : ℂ))
  let s₁ := (Xminus + X) / 2
  let t₁ := (X + Xplus) / 2
  let R := max a b + 1
  let K := returnRectangle s₁ t₁ (-R) R
  have : l.NeBot := U.1.neBot
  have hc : c ≠ 0 := hdata.1.1.1
  have hr : ∀ n, (r n : ℂ) ≠ 0 := fun n => Complex.ofReal_ne_zero.mpr (hdata.2.1.1 n).ne'
  have ha : 0 < a := hret.2.2.2.2.2.1
  have hb : 0 < b := hret.2.2.2.2.2.2.1
  have hpq : ∀ᶠ n in l, 0 < p n ∧ 0 < q n := hret.2.2.2.2.2.2.2.1
  have hP : UnivalentOn depthHalfPlane P := ⟨hpair.1, hpair.2.2.2.2.1.injOn⟩
  have hXmem : X ∈ Ioo Xminus Xplus := ⟨hminusX, hXplus⟩
  have hIann : IsAnnulusInterval (Ioi 0) Xminus Xplus :=
    ⟨hminusX.le.trans hXplus.le, fun _ hz => hminus.trans_le hz.1⟩
  obtain ⟨O, hO, hOex⟩ := stretch_domains l J (fun n => (f^[s n + T n]) ∘ J n) x hstretch
  have hL : IsCompact L := isCompact_Icc.image Complex.continuous_ofReal
  have hLS : L ⊆ depthHalfPlane := by
    rintro _ ⟨v, hv, rfl⟩
    change 0 < (v : ℂ).re
    simpa only [Complex.ofReal_re] using zero_lt_one.trans_le hv.1
  have hfront : ∀ᶠ n in l, frontier (D X n) = annulusCrossSection (Φ n) X := by
    filter_upwards [(hsec.2 _ _ hIann hXmem).1, hpq] with n hn hp
    obtain ⟨loop, hloop⟩ := hn.2.1 X ⟨hminusX.le, hXplus.le⟩
    obtain ⟨htrace, _, hsides⟩ := section_sides (period_positive hp.1 hp.2 ha hb) hloop
    exact hsides.frontier_inside.trans htrace
  have hKs : K ⊆ depthHalfPlane := fun z hz => by
    change 0 < z.re
    exact (show 0 < s₁ by dsimp [s₁]; linarith).trans_le hz.1.1
  have hcont (j : ℤ) (n : ℕ) :
      ContinuousOn (annulusIterateChart f (chart n) (p n) (q n) j) K :=
    ((hret.1.iterate _).continuous).comp_continuousOn
      (fun z hz => ((hP.1.2 z (hKs hz)).const_mul (r n : ℂ)).continuousAt.continuousWithinAt)
  obtain ⟨hcover, hclose⟩ := section_coordinates rfl hpq ha hb hminus
    (show Xminus < s₁ by dsimp [s₁]; linarith) (show s₁ < X by dsimp [s₁]; linarith)
    (show X < t₁ by dsimp [t₁]; linarith) (show t₁ < Xplus by dsimp [t₁]; linarith) hsec hcont
  have hwit : ∀ᶠ n in l, ∃ v ∈ I, ∃ j : ℤ, ∃ Z ∈ K,
      u n v ∈ annulusCrossSection (Φ n) X ∧
        u n v = annulusIterateChart f (chart n) (p n) (q n) j Z := by
    filter_upwards [hentry, hO, hOex L hL hLS, hfront, hcover] with n hn hnO hinc hf hcov
    have huc : ContinuousOn (u n) I := by
      have hcontJ : ContinuousOn (J n) (O n) := fun z hz =>
        (hnO.2.1.1.2 z hz).continuousAt.continuousWithinAt
      have hcast : MapsTo Complex.ofReal I (O n) :=
        fun v hv => hinc (mem_image_of_mem _ hv)
      exact (hret.1.iterate _).continuous.comp_continuousOn
        (hcontJ.comp Complex.continuous_ofReal.continuousOn hcast)
    have hout : u n 1 ∉ D X n := by
      simpa only [u, Complex.ofReal_one, hnO.1] using hn.2.2.1
    obtain ⟨v, hv, hv'⟩ := path_meets_disk_frontier hN.le huc hout hn.2.2.2.2
    rw [hf] at hv'
    obtain ⟨j, Z, hZ, he⟩ := hcov _ hv'
    exact ⟨v, hv, j, Z, hZ, hv', he⟩
  let witness := fun n (v : ℝ) (j : ℤ) (Z : ℂ) =>
    v ∈ I ∧ Z ∈ K ∧ u n v ∈ annulusCrossSection (Φ n) X ∧
      u n v = annulusIterateChart f (chart n) (p n) (q n) j Z
  let chosen : ℕ → ℝ × ℤ × ℂ := fun n =>
    if h : ∃ w : ℝ × ℤ × ℂ, witness n w.1 w.2.1 w.2.2 then h.choose else (1, 0, 0)
  let v := fun n => (chosen n).1
  let j := fun n => (chosen n).2.1
  let Z := fun n => (chosen n).2.2
  have hw : ∀ᶠ n in l, witness n (v n) (j n) (Z n) := by
    filter_upwards [hwit] with n hn
    obtain ⟨v', hv', j', Z', hZ', hmem, heq⟩ := hn
    have h : ∃ w : ℝ × ℤ × ℂ, witness n w.1 w.2.1 w.2.2 :=
      ⟨(v', j', Z'), hv', hZ', hmem, heq⟩
    dsimp [v, j, Z, chosen]
    rw [dite_eq_left h]
    exact h.choose_spec
  obtain ⟨v₀, hv₀, hv⟩ := compact_ultrafilter_mark U (isCompact_Icc (a := (1 : ℝ)) (b := N)) v
    (hw.mono fun _ h => h.1)
  obtain ⟨Z₀, hZ₀, hZ⟩ := compact_ultrafilter_mark U (rectangle_compact s₁ t₁ (-R) R) Z
    (hw.mono fun _ h => h.2.1)
  have hZre : Z₀.re = X := by
    apply tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp hZ)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hw, hclose ε hε] with n hn hh
    rw [Real.dist_eq]
    exact hh (j n) (Z n) hn.2.1 (by rw [← hn.2.2.2]; exact hn.2.2.1)
  have ht₀ : ∀ᶠ n in l, annulusTime (p n) (q n) (j n) < T n :=
    hpq.mono fun n hn => annulusTime_lt (show 0 < p n + q n by omega) (j n)
  let t := fun n => annulusTime (p n) (q n) (j n)
  let m := fun n => i n + (T n - t n)
  let B := fun n z => (f^[m n]) (J n z) / (r n : ℂ)
  let F := fun z => P (z + ((a - b : ℝ) : ℂ) * Complex.I)
  let Fₙ := fun n z => (f^[T n]) (chart n z) / (r n : ℂ)
  have hF : HolomorphicConvergesOn l (fun _ => depthHalfPlane) depthHalfPlane Fₙ F :=
    normalized_full_return hr hret.1 hP hret
  have hBounds : ∀ᶠ n in l, 1 ≤ m n ∧ m n ≤ s n + T n := by
    filter_upwards [ht₀, hentry] with n hn he
    have hi := he.2.1
    dsimp [m]
    change t n < T n at hn
    omega
  have hBu : ∀ᶠ n in l, UnivalentOn (O n) (B n) ∧ ∀ z ∈ O n, B n z ≠ 0 := by
    filter_upwards [hO, hBounds] with n hn hm
    exact ⟨completed_iterate_univalent hret.1 hn.2.1 hm.2 hn.2.2.2 (hr n),
      fun z _ => div_ne_zero (iterate_ne_zero hc hm.1 _) (hr n)⟩
  have hZ₀S := hKs hZ₀
  have hmark : Tendsto (fun n => B n (v n : ℂ)) l (𝓝 (F Z₀)) := by
    obtain ⟨ρ, hρ, hρS⟩ := Metric.isOpen_iff.mp rightHalfPlane_open Z₀ hZ₀S
    have hK' := (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hρS
    apply (tendsto_at_moving_point ((hF.2.2 (isCompact_closedBall Z₀ (ρ / 2)) hK').2)
      (Metric.closedBall_mem_nhds _ (half_pos hρ)) hZ (hF.1.2 _ hZ₀S).continuousAt).congr'
    filter_upwards [hw, ht₀] with n hn ht
    change t n < T n at ht
    change (f^[T n]) (chart n (Z n)) / (r n : ℂ) =
      (f^[i n + (T n - t n)]) (J n (v n : ℂ)) / (r n : ℂ)
    rw [Nat.add_comm (i n), Function.iterate_add_apply]
    change _ = (f^[T n - t n]) (u n (v n)) / (r n : ℂ)
    rw [hn.2.2.2]
    change _ = (f^[T n - t n]) ((f^[t n]) (chart n (Z n))) / (r n : ℂ)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel ht.le]
  have hvS : (v₀ : ℂ) ∈ depthHalfPlane := hLS (mem_image_of_mem _ hv₀)
  obtain ⟨B₀, hB, hBmark, hcase⟩ := nonzero_univalent_limit U O depthHalfPlane B
    (fun n => (v n : ℂ)) (v₀ : ℂ) (F Z₀) halfPlane_domain hvS
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hv) hmark hBu hOex
  have hBInj : InjOn B₀ depthHalfPlane := by
    rcases hcase with hinj | ⟨b₀, hconst⟩
    · exact hinj
    have hb₀ : b₀ = F Z₀ := (hconst hvS).symm.trans hBmark
    have hconst' : EqOn B₀ (fun _ => F Z₀) depthHalfPlane := fun z hz => (hconst hz).trans hb₀
    have hFInj : InjOn F depthHalfPlane := by
      intro z hz w hw' he
      exact add_right_cancel
        (hP.2 (verticalTranslate_mem_halfPlane hz (a - b))
          (verticalTranslate_mem_halfPlane hw' (a - b)) he)
    have hmarks : ∀ᶠ n in l, t n ≤ T n ∧ v n ∈ I ∧
        (f^[i n]) (J n (v n : ℂ)) = (f^[t n]) (chart n (Z n)) ∧
        J n 1 = x n ∧ UnivalentOn (O n) (J n) := by
      filter_upwards [hw, ht₀, hO] with n hn ht hnO
      exact ⟨ht.le, hn.1, hn.2.2.2, hnO.1, hnO.2.1⟩
    let R' := R + 1
    have hR : 0 < R := by dsimp [R]; linarith [ha, le_max_left a b]
    have hband := band_chart hminus (show Xminus < s₁ by dsimp [s₁]; linarith)
      (show s₁ < X by dsimp [s₁]; linarith) (show X < t₁ by dsimp [t₁]; linarith)
      (show t₁ < Xplus by dsimp [t₁]; linarith) (show 0 < R' by dsimp [R']; linarith) hsec
    let K' := {z : ℂ | z.re ∈ Ioo s₁ t₁ ∧ z.im ∈ Ioo (-R') R'}
    have hK'o : IsOpen K' := (isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im)
    have hK'Z : Z₀ ∈ K' := by
      have hIm : Z₀.im ∈ Icc (-R) R := hZ₀.2
      change Z₀.re ∈ Ioo s₁ t₁ ∧ Z₀.im ∈ Ioo (-R') R'
      rw [hZre]
      exact ⟨⟨by dsimp [s₁]; linarith, by dsimp [t₁]; linarith⟩,
        ⟨by dsimp [R']; linarith [hIm.1], by dsimp [R']; linarith [hIm.2]⟩⟩
    have hK'K : K' ⊆ returnRectangle s₁ t₁ (-R') R' :=
      fun _ hz => ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
    have hnBand : ∀ᶠ n in l, ∀ z ∈ K',
        (f^[t n]) (chart n z) ∈ closure (D Xminus n) \ D Xplus n :=
      hband.mono fun n hn z hz => hn (j n) z (hK'K hz)
    have hforbid := constant_return_forces_band hc hr hN.le hK'o hK'Z hZ₀S
      (deriv_ne_zero_of_univalent ⟨hF.1, hFInj⟩ hZ₀S) hZ hnBand hP.1 hF hB.2.2
      hconst' hmarks
    obtain ⟨n, hn, he⟩ := (hforbid.and hentry).exists
    exact (he.2.2.2.1 hn).elim
  have havoid := crossing_image_regular hregular hdata.1 hΓ hdata.2.1 hE
    (by filter_upwards [hO, hentry] with n hn he; rw [hn.1]; exact he.1)
    (by filter_upwards [hO, hBounds, hBu] with n hn hm hbu; exact ⟨hm.1, hn.2.1, hbu.1⟩)
    hB.2.2 hBInj
  let z := Z₀ + ((a - b : ℝ) : ℂ) * Complex.I
  have hzre : z.re = X := by simp [z, Complex.add_re, Complex.mul_re, hZre]
  have hzS : z ∈ depthHalfPlane := by
    change 0 < z.re
    rw [hzre]
    exact hminus.trans hminusX
  obtain ⟨hmap, hCuni, hCmaps, hCmark, hder, hle⟩ :=
    crossing_limit_coordinates hdata hpair ⟨hB.1, hBInj⟩ havoid hv₀.1 hzS hBmark
  refine ⟨v, v₀, j, Z, Z₀, O, B₀, hv₀, hv, hZ, hZre, ?_, hB.2.2,
    ⟨hB.1, hBInj⟩, hmap, hCuni, hCmaps, hCmark, (congrArg Complex.re hCmark).trans hzre, ?_, ?_⟩
  · filter_upwards [hw, ht₀, hBounds, hBu] with n hn ht hm hbu
    exact ⟨hn.1, ht, hm.1, hm.2, hn.2.2.1, hn.2.2.2, hbu.1⟩
  · simpa only [hzre] using hder
  · simpa only [hzre] using hle

end YeChenExp

theorem _root_.«YeChenExp».«fixed_disk_crossing» : _root_.«Specs».«YeChenExp».«LFixedCrossing».«fixed_disk_crossing_type» :=
  @_root_.«YeChenExp».«fixed_disk_crossing_conditional» (@_root_.«YeChenExp».«liftImage_regular»)
