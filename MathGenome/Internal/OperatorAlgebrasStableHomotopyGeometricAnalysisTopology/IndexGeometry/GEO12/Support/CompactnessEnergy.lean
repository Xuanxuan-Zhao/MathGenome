import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CompactnessEnergy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompactnessExterior
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise ENNReal
namespace IndexGeometry.GEO12.Concentration
open _root_.IndexGeometry.GEO12.Geometry Gauge GaugeCompact BoundaryHodge Specs.IndexGeometry.GEO12
open YM.CurvatureEstimate YM.CurvatureRegularityD0202
open private covariant curvatureLieOn from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompactnessExterior
open private rho rhoDiff chartGram from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompactnessEquation
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {g : RiemannianMetric M} {G : StructureGroup r}
  {S : ℕ → Solution g G} {I : Type} {C : I → LocalChart M}
  {q : ∀ i, GaugeSequence S (C i)} {H : AtlasLimit q}

private lemma localPair (s : Solution g G) (a x : M) (hx : x ∈ s.B.patch a) :
    formPair g (fun u v => G.inner u v) (s.F x) (s.F x) x =
    formPair g (fun u v => G.inner u v) (s.F a) (s.F a) x := by
  have h := covariant (A := s.A a) (B := s.A x) (u := s.B.t a x)
    (F := s.F a) (K := s.F x) ((s.B.opened a).inter (s.B.opened x))
    (fun V o h => (s.ym.1.1 a).1 V o (h.trans inter_subset_left))
    ⟨s.B.smooth a x,fun y hy => G.unitary _ (s.B.group a x y hy)⟩
    (s.ym.1.2 a x) (fun y hy => (s.curvature a).2 y hy.1)
    (fun y hy => (s.curvature x).2 y hy.2) (x := x) ⟨hx,s.B.covers x⟩
  have m := curvatureLieOn (G := G) (s.B.opened a) (s.ym.1.1 a).1
    (s.ym.1.1 a).2 (s.curvature a) hx
  unfold formPair
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h,h,G.invariant _ (s.B.group a x x ⟨hx,s.B.covers x⟩) _ (m _) _ (m _)]

private lemma energyContinuous (s : Solution g G) (c : LocalChart M) :
    ContinuousOn (chartEnergy s c) c.e.source := by
  have hs : Continuous (fun x => formPair g (fun u v => G.inner u v) (s.F x) (s.F x) x) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have o := s.B.opened x
    have n := o.mem_nhds (s.B.covers x)
    exact ((pairing_smooth g G o (s.curvature x).1 (s.curvature x).1).continuousOn.continuousAt n).congr
      (eventually_of_mem n fun y hy => (localPair s x y hy).symm)
  exact (hs.comp_continuousOn c.e.continuousOn).mul
    (show ContinuousOn (rho g c) c.e.source from fun z hz =>
      (rhoDiff g hz).continuousAt.continuousWithinAt)

private lemma finiteLimit {W : Set X} (hw : MeasurableSet W)
    (f : ℕ → X → ℝ) (u : X → ℝ) (hu : ∀ z, 0 ≤ u z)
    (hf : ∀ n, ContinuousOn (f n) W)
    (ht : ∀ z ∈ W, Tendsto (fun n => f n z) atTop (𝓝 (u z)))
    (b : ℕ → ℝ≥0∞) (B : ℝ≥0∞) (hb : Tendsto b atTop (𝓝 B)) (hB : B ≠ ⊤)
    (le : ∀ n, (∫⁻ z in W, ENNReal.ofReal (f n z)) ≤ b n) :
    IntegrableOn u W := by
  have ha : ∀ᵐ z ∂volume.restrict W, Tendsto (fun n => f n z) atTop (𝓝 (u z)) :=
    (ae_restrict_mem hw).mono ht
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hf n).aestronglyMeasurable hw) ha, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (ae_of_all _ hu)).mpr
  let v := fun n z => ENNReal.ofReal (f n z)
  have hm : ∀ n, AEMeasurable (v n) (volume.restrict W) :=
    fun n => ((hf n).aemeasurable hw).ennreal_ofReal
  calc
    _ = ∫⁻ z in W, liminf (fun n => v n z) atTop :=
      lintegral_congr_ae (ha.mono fun z h => ((ENNReal.tendsto_ofReal h).liminf_eq).symm)
    _ ≤ liminf (fun n => ∫⁻ z in W, v n z) atTop := lintegral_liminf_le' hm
    _ ≤ liminf b atTop := liminf_le_liminf (Eventually.of_forall le)
    _ = B := hb.liminf_eq
    _ < ⊤ := lt_top_iff_ne_top.mpr hB

theorem punctureEnergy :
  ∀ {M : Manifold}, Closed M → ∀ (dim : M.dim = 4) {g : RiemannianMetric M}
    {r : ℕ} {G : StructureGroup r} {S : ℕ → Solution g G} {I : Type}
    {C : I → LocalChart M} {q : ∀ i, GaugeSequence S (C i)} {H : AtlasLimit q}
    (E : Exterior H) (F : Finset M) (cover : (⋃ i, (C i).e.target) = (F : Set M)ᶜ)
    (P : ChartPartition M) (ρ : ℕ → FiniteMeasure M) (ν : FiniteMeasure M),
    Tendsto ρ atTop (𝓝 ν) → (∀ n, (ρ n : Measure M) = (S n).measure P) →
    (∀ n (c : LocalChart M), (S n).measure P c.e.target =
      ∫⁻ z in c.e.source, ENNReal.ofReal (chartEnergy (S n) c z)) →
    ∀ (c : LocalChart M) (R : ℝ) (pos : 0 < R)
      (src : c.e.source = Metric.ball 0 R) (inside : Disjoint c.e.target (M.model.boundary M)),
      c.e 0 ∈ F → ∀ (isolated : ∀ x ∈ c.e.target, x ∈ F → x = c.e 0),
      IntegrableOn (restrictExterior E F cover dim c R pos src inside isolated).energy
        (Metric.ball 0 R \ {0}) := by
  intro M _ dim g r G S I C q H E F cover P ρ ν weak eq chart c R pos src inside _ iso
  let p : BallChart := ⟨M,dim,g,R,pos,c.e,src,c.smooth,c.inverse,inside⟩
  let d : BallAtlas p G := restrictExterior E F cover dim c R pos src inside iso
  let W := Metric.ball (0 : X) R \ {0}
  have sub : W ⊆ c.e.source := by rw [src]; exact sdiff_subset
  have mass : Tendsto (fun n => (ρ n : Measure M) univ) atTop
      (𝓝 ((ν : Measure M) univ)) := by
    simpa only [Function.comp_def, FiniteMeasure.mass, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      using (ENNReal.continuous_coe.tendsto ν.mass).comp weak.mass
  refine finiteLimit (W := W) (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet
    (fun n => chartEnergy (S (H.ψ n)) c) d.energy
    (fun z => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    (fun n => (energyContinuous _ c).mono sub) ?_ _ _ (mass.comp H.mono.tendsto_atTop)
    (measure_ne_top _ _) ?_
  · intro z hz
    have mem : ∃ i, p.e z ∈ d.U i := by
      rw [← mem_iUnion,d.cover]
      exact mem_image_of_mem _ hz
    have hx : c.e z ∈ (C mem.choose).e.target := mem.choose_spec.1
    have mag : d.magnitude (p.e z) ^ 2 =
        formPair g (fun u v => G.inner u v) (E.F mem.choose) (E.F mem.choose) (c.e z) := by
      rw [BallAtlas.magnitude,dif_pos mem,YM.size]
      exact Real.sq_sqrt (formPair_nonneg g G (C mem.choose).e.open_target
        (E.regular mem.choose) (E.lie mem.choose) (E.curvature mem.choose) hx)
    have density : BallAtlas.density p z = rho g c z := by
      simp [BallAtlas.density,p,rho,chartGram,unitVec,vec]
    rw [BallAtlas.energy,mag,density,mul_comm]
    exact (E.energy mem.choose _ hx).mul_const (rho g c z)
  · intro n
    refine (lintegral_mono_set sub).trans ?_
    change (∫⁻ z in c.e.source, ENNReal.ofReal (chartEnergy (S (H.ψ n)) c z)) ≤
      (ρ (H.ψ n) : Measure M) univ
    rw [← chart,eq]
    exact measure_mono (subset_univ _)

end IndexGeometry.GEO12.Concentration
