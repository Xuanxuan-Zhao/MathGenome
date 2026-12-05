import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.BundleDiscShrinking
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothPartitions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Pi

namespace Geo06.BundleDiscShrinking

open _root_.SmoothManifolds (ModelKind scalarContDiffAt_iff scalarContDiff_const
  scalarContDiff_mul scalarContDiff_finsum)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
  _root_.SmoothManifolds.PartitionData
open Bundle Set Filter
open scoped Topology BigOperators

universe u v w

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} (g : SmoothFiberMetric B)

private noncomputable def coordSquare (i : ι) (z : M × Euclidean r) : ℝ :=
  g.form z.1 ((B.trivialization i).symm z.1 z.2) ((B.trivialization i).symm z.1 z.2)

/-- The squared fiber norm is a quadratic polynomial in the fiber coordinates
whose coefficients are continuous in the base coordinates. -/
private theorem continuousOn_coordSquare (i : ι) :
    ContinuousOn (coordSquare g i) ((B.trivialization i).target) := by
  classical
  let e := B.trivialization i
  let : e.IsLinear ℝ := B.linear i
  let b (j : Fin r) : Euclidean r := Pi.single j 1
  let a (j k : Fin r) (p : M) := g.form p (e.symm p (b j)) (e.symm p (b k))
  have ha (j k : Fin r) : ContinuousOn (a j k) e.baseSet := by
    intro p hp
    have hp' : p ∈ B.baseSet i := (B.trivialization_baseSet i) ▸ hp
    exact ((g.smooth i j k p hp').1).continuousWithinAt
  have hterm (j k : Fin r) :
      ContinuousOn (fun z : M × Euclidean r => z.2 j * (z.2 k * a j k z.1)) e.target := by
    have hj (l : Fin r) : Continuous (fun z : M × Euclidean r => z.2 l) :=
      (continuous_apply l).comp continuous_snd
    exact (hj j).continuousOn.mul
      ((hj k).continuousOn.mul ((ha j k).comp continuous_fst.continuousOn (fun _ hz =>
        e.mem_target.mp hz)))
  refine (continuousOn_finsetSum Finset.univ fun j _ => continuousOn_finsetSum Finset.univ fun k _ =>
    hterm j k).congr ?_
  intro z hz
  have hp : z.1 ∈ e.baseSet := e.mem_target.mp hz
  let L := e.symmₗ ℝ z.1
  have hv : ∑ j, z.2 j • b j = z.2 := by
    simpa only [b, ← Pi.single_smul, smul_eq_mul, mul_one] using
      (LinearMap.sum_single_apply (fun _ : Fin r => ℝ) z.2)
  have hL : e.symm z.1 z.2 = ∑ j, z.2 j • e.symm z.1 (b j) := by
    calc
      e.symm z.1 z.2 = L z.2 := (e.symmₗ_apply hp _).symm
      _ = L (∑ j, z.2 j • b j) := congrArg L hv.symm
      _ = ∑ j, z.2 j • e.symm z.1 (b j) := by
        rw [map_sum]
        simp only [map_smul]
        simp only [L, e.symmₗ_apply hp]
  let f := g.form z.1
  change f (e.symm z.1 z.2) (e.symm z.1 z.2) = _
  rw [hL]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, f, a]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [g.symmetric z.1 (e.symm z.1 (b k)) (e.symm z.1 (b j))]

private theorem continuous_bundleNorm :
    Continuous (fun q : TotalSpace (Euclidean r) E =>
      Real.sqrt (g.form q.proj q.snd q.snd)) := by
  apply Real.continuous_sqrt.comp
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨i, hi⟩ := B.covers q.proj
  let e := B.trivialization i
  have hq : q ∈ e.source := e.mem_source.mpr ((B.trivialization_baseSet i).symm ▸ hi)
  have hc := (continuousOn_coordSquare g i).comp e.continuousOn (fun _ hx => e.map_source hx)
  apply (hc.continuousAt (e.open_source.mem_nhds hq)).congr
  filter_upwards [e.open_source.mem_nhds hq] with x hx
  have he := e.symm_proj_apply x (e.mem_source.mp hx)
  simp only [Function.comp_apply, coordSquare]
  rw [e.coe_fst hx, he]

/-- In a trivialization, compactness of a coordinate sphere gives a positive
lower bound on the metric there, uniform in an open base neighborhood. -/
private theorem exists_positive_sphere_bound (i : ι) (p : M)
    (hp : p ∈ (B.trivialization i).baseSet) {d : ℝ} (hd : 0 < d) :
    ∃ (U : Set M) (t : ℝ), IsOpen U ∧ p ∈ U ∧ 0 < t ∧
      ∀ x ∈ U, ∀ v ∈ Metric.sphere (0 : Euclidean r) d, t < coordSquare g i (x, v) := by
  let e := B.trivialization i
  let : e.IsLinear ℝ := B.linear i
  let k : (M × ℝ) × Euclidean r → M × Euclidean r := fun z => (z.1.1, z.2)
  have hk : Continuous k := continuous_fst.fst.prodMk continuous_snd
  let A := k ⁻¹' e.target
  have hA : IsOpen A := e.open_target.preimage hk
  let N := {z ∈ A | z.1.2 < coordSquare g i (k z)}
  have hN : IsOpen N := by
    have hcont := (continuousOn_coordSquare g i).comp hk.continuousOn
      (fun z (hz : z ∈ A) => hz)
    exact (continuous_fst.snd.continuousOn.prodMk hcont).isOpen_inter_preimage hA
      isOpen_lt_prod
  have hslice : { (p, (0 : ℝ)) } ×ˢ Metric.sphere (0 : Euclidean r) d ⊆ N := by
    rintro ⟨⟨x, t⟩, v⟩ ⟨hxt, hv⟩
    have hxt' : (x, t) = (p, 0) := mem_singleton_iff.mp hxt
    rcases Prod.mk.inj hxt' with ⟨hxp, ht0⟩
    subst x
    subst t
    have hv0 : v ≠ 0 := by
      intro h
      subst v
      have := mem_sphere_zero_iff_norm.mp hv
      simp at this
      exact hd.ne' this.symm
    refine ⟨e.mem_target.mpr hp, g.positive p _ ?_⟩
    change (e.linearEquivAt ℝ p hp).symm v ≠ 0
    exact (e.linearEquivAt ℝ p hp).symm.map_ne_zero_iff.mpr hv0
  obtain ⟨V, _, hV, _, hpV, hsubSphere, hVN⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) hN hslice
  obtain ⟨U, J, hU, hpU, hJ, h0J, hUJ⟩ :=
    mem_nhds_prod_iff'.mp (hV.mem_nhds (hpV (mem_singleton (p, 0))))
  obtain ⟨b, hb, hbJ⟩ := Metric.isOpen_iff.mp hJ 0 h0J
  have hhalf : b / 2 ∈ J := hbJ (mem_ball_zero_iff.mpr (by
    rw [Real.norm_of_nonneg (by positivity)]
    linarith))
  refine ⟨U, b / 2, hU, hpU, by positivity, ?_⟩
  intro x hx v hv
  have hz : ((x, b / 2), v) ∈ N :=
    hVN ⟨hUJ (show (x, b / 2) ∈ U ×ˢ J from ⟨hx, hhalf⟩), hsubSphere hv⟩
  exact hz.2

private theorem exists_local_disc_radius (W : Set (TotalSpace (Euclidean r) E))
    (hW : IsOpen W) (p : M) (hpW : (⟨p, 0⟩ : TotalSpace (Euclidean r) E) ∈ W) :
    ∃ (U : Set M) (c : ℝ), IsOpen U ∧ p ∈ U ∧ 0 < c ∧
      ∀ q : TotalSpace (Euclidean r) E, q.proj ∈ U →
        Real.sqrt (g.form q.proj q.snd q.snd) < c → q ∈ W := by
  obtain ⟨i, hi⟩ := B.covers p
  let e := B.trivialization i
  let : e.IsLinear ℝ := B.linear i
  have hp : p ∈ e.baseSet := (B.trivialization_baseSet i).symm ▸ hi
  let P := e.target ∩ e.toOpenPartialHomeomorph.symm ⁻¹' W
  have hP : IsOpen P := e.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hW
  have hpP : (p, (0 : Euclidean r)) ∈ P := by
    refine ⟨e.mem_target.mpr hp, ?_⟩
    change e.toOpenPartialHomeomorph.symm (p, 0) ∈ W
    rw [← e.mk_symm hp]
    change (⟨p, (e.linearEquivAt ℝ p hp).symm 0⟩ : TotalSpace (Euclidean r) E) ∈ W
    simpa only [map_zero] using hpW
  obtain ⟨V, J, hV, hpV, hJ, h0J, hVJ⟩ := mem_nhds_prod_iff'.mp (hP.mem_nhds hpP)
  obtain ⟨d, hd, hdJ⟩ := Metric.isOpen_iff.mp hJ 0 h0J
  obtain ⟨U, t, hU, hpU, ht, hbound⟩ := exists_positive_sphere_bound g i p hp hd
  refine ⟨U ∩ V ∩ e.baseSet, Real.sqrt t, (hU.inter hV).inter e.open_baseSet,
    ⟨⟨hpU, hpV⟩, hp⟩, Real.sqrt_pos.2 ht, ?_⟩
  intro q ⟨⟨hqU, hqV⟩, hqB⟩ hq
  let v := (e q).2
  have hsymm : e.symm q.proj v = q.snd := e.symm_proj_apply q hqB
  suffices hball : v ∈ Metric.ball 0 d by
    have hPq : (q.proj, v) ∈ P := hVJ ⟨hqV, hdJ hball⟩
    have hmem : e.toOpenPartialHomeomorph.symm (q.proj, v) ∈ W := hPq.2
    rw [e.mk_proj_snd (e.mem_source.mpr hqB),
      e.symm_apply_apply (e.mem_source.mpr hqB)] at hmem
    exact hmem
  apply mem_ball_zero_iff.mpr
  by_contra! hv
  have hvpos := hd.trans_le hv
  let s := d / ‖v‖
  have hs : 0 ≤ s := div_nonneg hd.le hvpos.le
  have hs1 : s ≤ 1 := (div_le_one hvpos).2 hv
  have hmem : s • v ∈ Metric.sphere (0 : Euclidean r) d := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hs, div_mul_cancel₀ _ hvpos.ne']
  have hqnonneg : 0 ≤ g.form q.proj q.snd q.snd := by
    by_cases hz : q.snd = 0
    · simp [hz]
    · exact (g.positive q.proj _ hz).le
  have hqt := (Real.sqrt_lt_sqrt_iff hqnonneg).mp hq
  have hscale : e.symm q.proj (s • v) = s • q.snd := by
    change (e.linearEquivAt ℝ q.proj hqB).symm (s • v) = s • q.snd
    rw [map_smul]
    exact congrArg (s • ·) hsymm
  have h := hbound q.proj hqU (s • v) hmem
  change t < g.form q.proj (e.symm q.proj (s • v)) (e.symm q.proj (s • v)) at h
  rw [hscale] at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  have hle : s * (s * g.form q.proj q.snd q.snd) ≤ g.form q.proj q.snd q.snd :=
    (mul_le_of_le_one_left (mul_nonneg hs hqnonneg) hs1).trans
      (mul_le_of_le_one_left hqnonneg hs1)
  linarith

/-- Patch admissible constant radii by a smooth partition of unity on the base. -/
theorem exists_smooth_disc_neighborhood :
    Specs.Geo06.BundleDiscShrinking.exists_smooth_disc_neighborhoodType.{u,v,w} := by
  classical
  intro n r a M _ S ι E _ _ _ B g W hW hzero
  choose U c hU hcover hc hdisc using fun p => exists_local_disc_radius g W hW p (hzero p)
  obtain ⟨ρ, ⟨hρ, hρnonneg, hρlf, hρsum⟩, hsub⟩ :=
    Geo06.SmoothPartitions.exists_smooth_partition S U hU (fun p => ⟨p, hcover p⟩)
  let f (i : M) (p : M) := ρ i p * c i
  let ε (p : M) := ∑ᶠ i, f i p
  have hfSupport (i : M) : sectionSupport (f i) ⊆ sectionSupport (ρ i) := by
    apply closure_mono
    intro p hp
    exact fun hz => hp (by simp [f, hz])
  have hε : ScalarSmooth S.smoothStructure.val ε :=
    scalarContDiff_finsum (fun i => scalarContDiff_mul (hρ i)
      (scalarContDiff_const _ _ (c i))) (hρlf.subset hfSupport)
  have hfinite (p : M) : Function.HasFiniteSupport (fun i => ρ i p) :=
    (hρlf.point_finite p).subset (fun _ hi => subset_closure hi)
  have hfFinite (p : M) : Function.HasFiniteSupport (fun i => f i p) :=
    (hfinite p).subset (fun i hi hz => hi (by simp [f, hz]))
  have hεpos (p : M) : 0 < ε p := by
    have hactive : ∃ i, 0 < ρ i p := by
      by_contra! h
      have hz (i : M) : ρ i p = 0 := (h i).antisymm (hρnonneg i p)
      exact zero_ne_one (by simpa only [hz, finsum_zero] using hρsum p)
    obtain ⟨i, hi⟩ := hactive
    exact finsum_pos (fun j => mul_nonneg (hρnonneg j p) (hc j).le)
      ⟨i, mul_pos hi (hc i)⟩ (hfFinite p)
  refine ⟨ε, hε, hεpos, ?_, ?_, ?_⟩
  · have hεcont : Continuous ε :=
      continuous_iff_continuousAt.mpr fun p => ((scalarContDiffAt_iff _ _ _ _).mp (hε p)).1
    have hproj : Continuous (TotalSpace.proj : TotalSpace (Euclidean r) E → M) :=
      continuous_iff_continuousAt.mpr fun q => (B.projection_smooth q).1
    exact isOpen_lt (continuous_bundleNorm g) (hεcont.comp hproj)
  · intro p
    change Real.sqrt (g.form p 0 0) < ε p
    simpa using hεpos p
  · intro q hq
    let p := q.proj
    let t := Real.sqrt (g.form p q.snd q.snd)
    change t < ε p at hq
    have hi : ∃ i, ρ i p ≠ 0 ∧ t < c i := by
      by_contra! h
      have htFinite : Function.HasFiniteSupport (fun i => ρ i p * t) :=
        (hfinite p).subset (fun i hi hz => hi (by simp [hz]))
      have hle : ε p ≤ ∑ᶠ i, ρ i p * t := finsum_le_finsum (hfFinite p) htFinite
        (fun i => by
          by_cases hzero : ρ i p = 0
          · simp [f, hzero]
          · exact mul_le_mul_of_nonneg_left (h i hzero) (hρnonneg i p))
      rw [← finsum_mul, hρsum p, one_mul] at hle
      exact (not_lt_of_ge hle) hq
    obtain ⟨i, hi, ht⟩ := hi
    exact hdisc i q (hsub i (subset_closure hi)) ht

end Geo06.BundleDiscShrinking
