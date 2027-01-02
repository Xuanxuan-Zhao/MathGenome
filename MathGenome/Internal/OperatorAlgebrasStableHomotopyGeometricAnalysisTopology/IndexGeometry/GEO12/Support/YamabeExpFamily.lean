import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Conformal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.AtlasComparison
import Mathlib.Algebra.BigOperators.Pi
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeExpFamily
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0106
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LocalCurveTrapping

noncomputable section
open Filter Set
open scoped Topology ContDiff
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.BundleOperationsData
open P202.MetricData (tangentStructure)
open P202.ExponentialData P202.GeodesicData
open P202.Geometry.LocalCurveTrapping
open P202.Geometry.ExponentialNormalCoordinates (orthonormal_norm_formula fiberInclusion_chart fiberInclusion_continuousAt)
namespace IndexGeometry.GEO12.Yamabe.NormalFamily
open Geometry
set_option maxHeartbeats 1200000
variable {n : ℕ}

def velocity (W : Fin n → Euclidean n) : Flat n →L[ℝ] Euclidean n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => ∑ i, z.ofLp i • W i
    map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }

lemma smooth_velocity :
    ContDiff ℝ ∞ (fun p : Params n × Flat n => velocity p.1.2 p.2) := by
  change ContDiff ℝ ∞ (fun p : Params n × Flat n => ∑ i, p.2.ofLp i • p.1.2 i)
  apply ContDiff.sum
  intro i _
  exact (((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).contDiff.comp contDiff_snd))).smul
      ((contDiff_apply ℝ (fun _ : Fin n => Euclidean n) i).comp (contDiff_snd.comp contDiff_fst))

variable {M : Manifold} {P : ChartPartition M} {g₀ : RiemannianMetric M} (s : Slices P g₀)
    (c : TangentIndex s.normal.S) (o : M) (W : Fin M.dim → Euclidean M.dim)

lemma velocity_eq (j : ℕ) (hj : s.x j ∈ c.val.source) (z : Flat M.dim) :
    velocity (components s c j) z =
      (tangentStructure s.normal.S).fiberCoordinates.equiv c.val c.property (s.x j) hj
        ((s.frame j).symm z.ofLp) := by
  change (∑ i, z.ofLp i • components s c j i) = _
  conv_rhs => rw [pi_eq_sum_univ' z.ofLp, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul]
  unfold components
  erw [(P202.MetricData.tangentRealization s.normal.S).coordinates c _ hj]

lemma velocity_bijective (ho : o ∈ c.val.source) (hx : Tendsto s.x atTop (𝓝 o))
    (hw : Tendsto (components s c) atTop (𝓝 W)) : Function.Bijective (velocity W) := by
  have hi : Function.Injective (velocity W) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have hv : Tendsto (fun j => velocity (components s c j) z) atTop (𝓝 (velocity W z)) :=
      tendsto_finsetSum Finset.univ fun i _ => (tendsto_const_nhds (x := z.ofLp i)).smul (tendsto_pi_nhds.mp hw i)
    rw [hz] at hv
    have ht := (chartNorm_continuousAt s.normal.m c o ho 0).tendsto.comp (hx.prodMk_nhds hv)
    have he : ∀ᶠ j in atTop, chartNorm s.normal.m c (s.x j) (velocity (components s c j) z) = ‖z‖ := by
      filter_upwards [hx.eventually (c.val.open_source.mem_nhds ho)] with j hj
      rw [velocity_eq s c j hj, chartNorm_coordinates, orthonormal_norm_formula _ _ _ (s.orthonormal j),
        ← Real.sqrt_sq (norm_nonneg z), EuclideanSpace.real_norm_sq_eq]
    have h : chartNorm s.normal.m c o 0 = ‖z‖ :=
      tendsto_nhds_unique ht ((tendsto_const_nhds (x := ‖z‖)).congr' (he.mono fun _ h => h.symm))
    simpa [chartNorm] using h.symm
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (velocity W).toLinearMap)
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M.dim => ℝ)).toLinearEquiv.finrank_eq).mp hi⟩

lemma params_tendsto (ho : o ∈ c.val.source) (hx : Tendsto s.x atTop (𝓝 o))
    (hw : Tendsto (components s c) atTop (𝓝 W)) :
    Tendsto (fun p : ℕ × Flat M.dim => (params s c p.1, p.2))
      (atTop ×ˢ 𝓝 0) (𝓝 (limitParams c o W, 0)) := by
  have hp : Tendsto (params s c) atTop (𝓝 (limitParams c o W)) :=
    (continuous_subtype_val.continuousAt.tendsto.comp
      ((c.val.continuousAt ho).tendsto.comp hx)).prodMk_nhds hw
  exact (hp.comp tendsto_fst).prodMk_nhds tendsto_snd

lemma chart_tendsto {X : Type} [TopologicalSpace X] {k : ℕ}
    (e : ModelChart k .euclidean X) {x : X} (he : x ∈ e.source)
    {ι : Type} {l : Filter ι} {f : ι → X} (hf : ∀ᶠ i in l, f i ∈ e.source)
    (ht : Tendsto (fun i => (e (f i)).val) l (𝓝 (e x).val)) :
    Tendsto f l (𝓝 x) := by
  have ht' : Tendsto (fun i => e (f i)) l (𝓝 (e x)) := tendsto_subtype_rng.mpr ht
  have h := (e.continuousAt_symm (e.map_source he)).tendsto.comp ht'
  rw [e.left_inv he] at h
  exact h.congr' (hf.mono fun i hi => e.left_inv hi)

def phasePoint (j : ℕ) (z : Flat M.dim) : Phase s.normal.S :=
  ⟨s.x j, (s.frame j).symm z.ofLp⟩

def phaseCoords (p : Params M.dim × Flat M.dim) : Euclidean (M.dim + M.dim) :=
  (tangentStructure s.normal.S).productCoordinates.linearEquiv (p.1.1, velocity p.1.2 p.2)

lemma phase_smooth : ContDiff ℝ ∞ (phaseCoords s) :=
  (tangentStructure s.normal.S).productCoordinates.linearEquiv.toContinuousLinearEquiv.contDiff.comp
    ((contDiff_fst.comp contDiff_fst).prodMk smooth_velocity)

lemma phase_eq (j : ℕ) (hj : s.x j ∈ c.val.source) (z : Flat M.dim) :
    (((tangentStructure s.normal.S).chart c.val c.property) (phasePoint s j z)).val =
      phaseCoords s (params s c j, z) := by
  rw [(tangentStructure s.normal.S).chart_apply _ _ _ hj]
  unfold phaseCoords params
  dsimp only
  rw [velocity_eq s c j hj]
  rfl

lemma phase_zero (h : o ∈ c.val.source) :
    (((tangentStructure s.normal.S).chart c.val c.property) ⟨o,0⟩).val =
      phaseCoords s (limitParams c o W, 0) := by
  rw [(tangentStructure s.normal.S).chart_apply _ _ _ h]
  simp [phaseCoords, limitParams]

theorem exp_family : expFamilyType := by
  intro M P g₀ s c o W ho hx hw
  let b := (tangentStructure s.normal.S).chart c.val c.property
  let w : Phase s.normal.S := ⟨o,0⟩
  have hb := SmoothManifolds.TangentBundle.chart_mem s.normal.S
    (tangentStructure s.normal.S) c.val c.property
  have hwb : w ∈ b.source := by
    rw [show b.source = _ from (tangentStructure s.normal.S).chart_source c.val c.property]
    exact ho
  obtain ⟨hdom, hz⟩ := Geo0701.C0106.zero_section _ _ _ s.normal.maximal o
  have hzero : exponential s.normal.F w = o := hz
  have hsm := Geo0701.C0106.smooth _ _ _ s.normal.maximal w hdom
  have hc : exponential s.normal.F w ∈ c.val.source := by rw [hzero]; exact ho
  obtain ⟨U,hU,hmem,G,hG,heq⟩ := hsm.2 b hb c.val c.property hwb hc
  have hcoord : (b w).val = phaseCoords s (limitParams c o W, 0) :=
    phase_zero s c o W ho
  change (b w).val ∈ U at hmem
  rw [hcoord] at hmem
  refine ⟨G ∘ phaseCoords s, (hG.contDiffAt (hU.mem_nhds hmem)).comp _
    (phase_smooth s).contDiffAt, ?_, ?_, ?_⟩
  · change G _ = _
    rw [← hcoord]
    have h : G (b w).val = (c.val (exponential s.normal.F w)).val := heq.eq_of_nhds
    rw [h,hzero]
  · let f := fun p : ℕ × Flat M.dim => phasePoint s p.1 p.2
    let l := (atTop : Filter ℕ) ×ˢ 𝓝 (0 : Flat M.dim)
    have hj : ∀ᶠ p in l, s.x p.1 ∈ c.val.source :=
      (hx.comp tendsto_fst).eventually (c.val.open_source.mem_nhds ho)
    have hf : Tendsto f l (𝓝 w) := by
      apply chart_tendsto b hwb
      · unfold b
        rw [(tangentStructure s.normal.S).chart_source]
        exact hj
      · rw [hcoord]
        exact ((phase_smooth s).continuous.continuousAt.tendsto.comp
          (params_tendsto s c o W ho hx hw)).congr'
          (hj.mono fun p hp => (phase_eq s c p.1 hp p.2).symm)
    filter_upwards [hj,hf.eventually heq,hf.eventually (hsm.1.eventually
      (c.val.open_source.mem_nhds hc))] with p hp he hs
    refine ⟨hs, ?_⟩
    change _ = G _
    rw [← phase_eq s c p.1 hp p.2]
    exact he.symm
  · let E := (tangentStructure s.normal.S).fiberCoordinates.equiv c.val c.property o ho
    let k := fun x : Euclidean M.dim => (⟨o,E.symm x⟩ : Phase s.normal.S)
    have hk : Tendsto k (𝓝 0) (𝓝 w) := by
      have h : ContinuousAt k 0 := fiberInclusion_continuousAt o c.val c.property ho 0
      have he : k 0 = w := by simp [k,w]
      exact he ▸ h.tendsto
    have hd : HasFDerivAt (fun x => (c.val (exponential s.normal.F (k x))).val)
        (ContinuousLinearMap.id ℝ (Euclidean M.dim)) 0 :=
      Geo0701.C0106.derivative_zero _ _ _ s.normal.maximal o c.val c.property ho
    have hd0 : HasFDerivAt (fun x => (c.val (exponential s.normal.F (k x))).val) (ContinuousLinearMap.id ℝ (Euclidean M.dim)) (velocity W 0) := by rw [map_zero]; exact hd
    have hd' := hd0.comp 0 (show HasFDerivAt (velocity W) (velocity W) 0 from
      (velocity W).hasFDerivAt)
    have hder : HasFDerivAt (fun z => G (phaseCoords s (limitParams c o W,z)))
        (velocity W) 0 := by
      apply hd'.congr_of_eventuallyEq
      have hv : Tendsto (velocity W) (𝓝 0) (𝓝 0) := by
        simpa using (velocity W).continuous.continuousAt (x := 0) |>.tendsto
      filter_upwards [(hk.comp hv).eventually heq] with z h
      change G (b (k (velocity W z))).val = _ at h
      have he : (b (k (velocity W z))).val = phaseCoords s (limitParams c o W,z) :=
        fiberInclusion_chart o c.val c.property ho _
      rw [he] at h
      exact h
    change Function.Bijective (fderiv ℝ (fun z => G (phaseCoords s (limitParams c o W,z))) 0)
    rw [hder.fderiv]
    exact velocity_bijective s c o W ho hx hw

lemma represents_scalarOn (ho : o ∈ c.val.source) (hx : Tendsto s.x atTop (𝓝 o))
    (hw : Tendsto (components s c) atTop (𝓝 W)) {f : M → ℝ} (hf : ScalarOn M univ f) :
    Represents s c o W (fun j z => f (expPoint s j z)) := by
  obtain ⟨H,hH,hzero,heq,_⟩ := exp_family s c o W ho hx hw
  have ht : Tendsto (fun p : ℕ × Flat M.dim => expPoint s p.1 p.2)
      (atTop ×ˢ 𝓝 0) (𝓝 o) := by
    apply chart_tendsto c.val ho (heq.mono fun _ h => h.1)
    rw [← hzero]
    exact (hH.continuousAt.tendsto.comp (params_tendsto s c o W ho hx hw)).congr'
      (heq.mono fun _ h => h.2.symm)
  have hsf : SmoothManifolds.ScalarContDiffAt (⊤ : ℕ∞) s.normal.S.smoothStructure.val f o := by
    have h := (Support.AtlasComparison.scalars M univ isOpen_univ f).mp hf o (mem_univ o)
    refine ⟨h.1,fun e he hx' => ?_⟩
    obtain ⟨d,hd,hod⟩ := M.presentation.smoothStructure.property.1.1 o
    exact SmoothManifolds.LocalCoordinateExtension.comp (h.2 d hd hod)
      ((s.normal.backward o).2 e he d hd hx' hod)
  obtain ⟨U,hU,hu,G,hG,hg⟩ := ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hsf).2
    c.val c.property ho
  change (c.val o).val ∈ U at hu
  rw [← hzero] at hu
  refine ⟨G ∘ H, ((hG.contDiffAt (hU.mem_nhds hu)).comp _ hH).of_le (by simp), ?_⟩
  filter_upwards [heq,ht.eventually hg] with p hp h
  change f (expPoint s p.1 p.2) = G (H _)
  rw [← hp.2]
  exact h.symm

theorem scalar_family : scalarFamilyType := by
  intro M P g₀ s c o W ho hx hw
  exact represents_scalarOn s c o W ho hx hw (Conformal.scalar_smooth g₀)

end IndexGeometry.GEO12.Yamabe.NormalFamily
