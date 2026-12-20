import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.LocalPrimitive
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.BracketFromFlow
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularLevels
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

set_option autoImplicit false
noncomputable section

namespace Geo0702.Immersion.LocalPrimitive

open SmoothManifolds (ModelKind coordinate_tangent_model manifoldContDiffAt_iff_oneChart)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.ParametricTransversalityData
open Set Filter
open scoped Topology

universe u

theorem coordinate_primitive : Specs.Geo0702.Immersion.LocalPrimitive.CoordinatePrimitive := by
  intro n d s θ hs hconv hθ hclosed
  have hdiff := hθ.differentiableOn (by simp)
  have hsymm : ∀ x ∈ s, ∀ v w, fderiv ℝ θ x v w = fderiv ℝ θ x w v := by
    intro x hx v w
    have hθx := hdiff.differentiableAt (hs.mem_nhds hx)
    have h := hclosed (fun _ => v) (fun _ => w) contDiffOn_const contDiffOn_const x hx
    simpa [VectorField.lieBracket, fderiv_clm_apply hθx (differentiableAt_const _),
      sub_eq_zero] using h
  obtain ⟨f, hf⟩ := hconv.exists_forall_hasFDerivAt_of_fderiv_symmetric hs hdiff hsymm
  refine ⟨f, (contDiffOn_infty_iff_fderiv_of_isOpen hs).2 ⟨?_, ?_⟩, hf⟩
  · exact fun x hx => (hf x hx).differentiableAt.differentiableWithinAt
  · exact hθ.congr (fun x hx => (hf x hx).fderiv)

private theorem chart_coordinates_exists {n : ℕ} {k : ModelKind} {M : Type u}
    [TopologicalSpace M] (S : SmoothManifold n k M) (e : ModelChart n k M)
    (he : e ∈ S.smoothStructure.val) (p : M) (hp : p ∈ e.source) :
    ∃ E : TangentSpace S p ≃ₗ[ℝ] Euclidean n, IsChartCoordinates S p e E := by
  obtain ⟨coords, _, E, hcoords, hE, _, _⟩ := coordinate_tangent_model S p e he hp
  exact ⟨E, coords, hcoords, hE⟩

private theorem lifted_chart_source (d : ℕ) :
    (liftedEuclideanChart.{u} d).source = univ := rfl

/-- The standard Euclidean target is available in the universe of the source. -/
theorem standard_target_exists (d : ℕ) :
    ∃ T : SmoothManifold d .euclidean (ULift.{u} (Euclidean d)),
      liftedEuclideanChart d ∈ T.smoothStructure.val := by
  exact ⟨SmoothManifolds.RegularLevels.singleChartManifold
    (liftedEuclideanChart d) (lifted_chart_source d),
    SmoothManifolds.RegularLevels.singleChartManifold_chart_mem _ _⟩

theorem intrinsic_jacobian : Specs.Geo0702.Immersion.LocalPrimitive.IntrinsicJacobian.{u} := by
  intro n d M _ S T hT e he f p hp s H hs hps hH hrep E hE
  let F₀ : M → ULift.{u} (Euclidean d) := ULift.up ∘ f
  have hHp : ContDiffAt ℝ (⊤ : ℕ∞) H (e p).val := hH.contDiffAt (hs.mem_nhds hps)
  have hc : ContinuousAt (fun q : M => (e q).val) p :=
    continuous_subtype_val.continuousAt.comp (e.continuousAt hp)
  have hcontf : ContinuousAt f p := (hHp.continuousAt.comp (f := fun q : M => (e q).val) hc).congr hrep
  have hcont : ContinuousAt F₀ p := Homeomorph.ulift.symm.continuous.continuousAt.comp hcontf
  have hfp : F₀ p ∈ (liftedEuclideanChart d).source := by rw [lifted_chart_source]; trivial
  have hf : ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val F₀ p := by
    exact (manifoldContDiffAt_iff_oneChart _ _ _ S.smoothStructure.property.1
      T.smoothStructure.property.1 F₀ p).2
      ⟨hcont, e, he, liftedEuclideanChart d, hT, hp, hfp, s, hs, hps, H, hH, hrep⟩
  obtain ⟨L, hL, _⟩ := SmoothManifolds.BracketFromFlow.differentialAt_exists S T F₀ p hf
  obtain ⟨F, hF⟩ := chart_coordinates_exists T _ hT (F₀ p) hfp
  refine ⟨hf, L, F, hL, hF, ?_⟩
  obtain ⟨xs, _, _, hxs, _, _, hformula⟩ := coordinate_tangent_model S p e he hp
  obtain ⟨xs', hxs', heval⟩ := hE
  obtain ⟨ys, hys, hFeval⟩ := hF
  have hsame (i : Fin n) : xs i = xs' i := Subtype.ext ((hxs i).trans (hxs' i).symm)
  have hv (v : TangentSpace S p) : E v = ∑ i, (v.val (xs i)) • Pi.single i (1 : ℝ) := by
    ext j
    simp [heval, hsame, Pi.single_apply]
  apply LinearMap.ext
  intro v
  change F (L v) = fderiv ℝ H (e p).val (E v)
  ext j
  let k := SmoothManifolds.BracketFromFlow.localGermPullback S T F₀ p hf (ys j)
  have hk : Germ.ofFun (fun q => f q j) = k.val :=
    (SmoothManifolds.BracketFromFlow.localGermPullback_rep S T F₀ p hf (ys j) _ (hys j).symm).symm
  have hkH : GermChartExtension S p e k (fun z => H z j) :=
    ⟨⟨s, hs, hps, (contDiffOn_pi.mp hH) j⟩,
      (Germ.coe_eq.mpr (hrep.fun_comp (fun z => z j))).trans hk⟩
  calc
    F (L v) j = (L v).val (ys j) := hFeval _ _
    _ = v.val k := hL v (ys j) k _ (hys j).symm hk
    _ = ∑ i, v.val (xs i) * fderiv ℝ (fun z => H z j) (e p).val (Pi.single i 1) :=
      hformula v k _ hkH
    _ = fderiv ℝ (fun z => H z j) (e p).val (E v) := by
      rw [hv, map_sum]
      simp only [map_smul, smul_eq_mul]
    _ = (fderiv ℝ H (e p).val (E v)) j := by
      rw [fderiv_apply (hHp.differentiableAt (by simp))]
      rfl

theorem local_primitive : Specs.Geo0702.Immersion.LocalPrimitive.ChartPrimitive.{u} := by
  intro n d M _ S T hT e he p hp r hr _ θ hθ hclosed
  obtain ⟨H, hH, hDH⟩ := coordinate_primitive (Metric.ball (e p).val r) θ
    Metric.isOpen_ball (convex_ball _ _) hθ hclosed
  let ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hρr : ρ < r := half_lt_self hr
  let U := ChartDomain e (Metric.ball (e p).val ρ)
  have hU : IsOpen U := e.isOpen_inter_preimage (Metric.isOpen_ball.preimage continuous_subtype_val)
  let f : M → Euclidean d := fun q => H (e q).val
  refine ⟨ρ, f, hρ, hρr, hU, ⟨hp, Metric.mem_ball_self hρ⟩, ?_, ?_⟩
  · intro q hq
    obtain ⟨E, hE⟩ := chart_coordinates_exists S e he q hq.1
    exact (intrinsic_jacobian S T hT e he f q hq.1 _ H Metric.isOpen_ball
      (Metric.ball_subset_ball hρr.le hq.2) hH (EventuallyEq.rfl) E hE).1
  · intro q hq E hE
    have hqr : (e q).val ∈ Metric.ball (e p).val r := Metric.ball_subset_ball hρr.le hq.2
    have hj := (intrinsic_jacobian S T hT e he f q hq.1 _ H Metric.isOpen_ball
      hqr hH (EventuallyEq.rfl) E hE).2
    rwa [(hDH _ hqr).fderiv] at hj


private theorem euclidean_differential_unique {n d : ℕ} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {T : SmoothManifold d .euclidean (ULift.{u} (Euclidean d))}
    {f : M → Euclidean d} {p : M}
    (hf : ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val (ULift.up ∘ f) p)
    {A B : TangentSpace S p →ₗ[ℝ] Euclidean d}
    (hA : HasEuclideanDifferential S T f p A) (hB : HasEuclideanDifferential S T f p B) :
    A = B := by
  obtain ⟨L, F, hL, ⟨xs, hxs, hF⟩, rfl⟩ := hA
  obtain ⟨K, G, hK, ⟨ys, hys, hG⟩, rfl⟩ := hB
  obtain ⟨D, _, hD⟩ := SmoothManifolds.BracketFromFlow.differentialAt_exists S T _ p hf
  have hLK : L = K := (hD L hL).trans (hD K hK).symm
  subst K
  have hFG : F = G := by
    apply LinearEquiv.ext
    intro v
    funext i
    exact (hF v i).trans ((congrArg v.val (Subtype.ext ((hxs i).trans (hys i).symm))).trans
      (hG v i).symm)
  rw [hFG]

private def ambientChart {n : ℕ} {M : Type u} [TopologicalSpace M]
    (e : ModelChart n .euclidean M) : OpenPartialHomeomorph M (Euclidean n) :=
  e.trans (Homeomorph.Set.univ (Euclidean n)).toOpenPartialHomeomorph

private theorem ambientChart_apply {n : ℕ} {M : Type u} [TopologicalSpace M]
    (e : ModelChart n .euclidean M) (q : M) : ambientChart e q = (e q).val := rfl

private theorem ambientChart_source {n : ℕ} {M : Type u} [TopologicalSpace M]
    (e : ModelChart n .euclidean M) : (ambientChart e).source = e.source := by
  change e.source ∩ e ⁻¹' univ = e.source
  simp

/-- Each point of a chart source admits a coordinate ball centered at its image. -/
theorem coordinate_ball_exists {n : ℕ} {M : Type u} [TopologicalSpace M]
    (e : ModelChart n .euclidean M) {p : M} (hp : p ∈ e.source) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (e p).val r ⊆ Subtype.val '' e.target := by
  let ψ := ambientChart e
  have hpψ : p ∈ ψ.source := by simpa [ψ, ambientChart_source] using hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ψ.open_target _ (ψ.map_source hpψ)
  refine ⟨r, hr, fun y hy => ?_⟩
  have hyψ : y ∈ ψ.target := hball hy
  have hq : ψ.symm y ∈ e.source := by
    simpa [ψ, ambientChart_source] using ψ.map_target hyψ
  exact ⟨e (ψ.symm y), e.map_source hq, ψ.right_inv hyψ⟩

/-- A germ of a smooth map gives the ordinary derivative after applying the inverse chart. -/
private theorem coordinate_hasFDerivAt {n d : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M)
    (T : SmoothManifold d .euclidean (ULift.{u} (Euclidean d)))
    (hT : liftedEuclideanChart d ∈ T.smoothStructure.val)
    (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    (f : M → Euclidean d) (z : Euclidean n) (hz : z ∈ (ambientChart e).target)
    (hf : ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val
      (ULift.up ∘ f) ((ambientChart e).symm z))
    (A : TangentSpace S ((ambientChart e).symm z) →ₗ[ℝ] Euclidean d)
    (hA : HasEuclideanDifferential S T f ((ambientChart e).symm z) A)
    (E : TangentSpace S ((ambientChart e).symm z) ≃ₗ[ℝ] Euclidean n)
    (hE : IsChartCoordinates S ((ambientChart e).symm z) e E) :
    ∃ D : Euclidean n →L[ℝ] Euclidean d,
      HasFDerivAt (f ∘ (ambientChart e).symm) D z ∧
      D.toLinearMap.comp E.toLinearMap = A := by
  let ψ := ambientChart e
  let q := ψ.symm z
  have hqψ : q ∈ ψ.source := ψ.map_target hz
  have hq : q ∈ e.source := by simpa [ψ, ambientChart_source] using hqψ
  have heq : (e q).val = z := ψ.right_inv hz
  have hfq : (ULift.up ∘ f) q ∈ (liftedEuclideanChart d).source := by
    rw [lifted_chart_source]; trivial
  obtain ⟨s, hs, hqs, H, hH, hrep⟩ := hf.2 e he (liftedEuclideanChart d) hT hq hfq
  change (fun y => H (e y).val) =ᶠ[𝓝 q] f at hrep
  have hj := (intrinsic_jacobian S T hT e he f q hq s H hs hqs hH hrep E hE).2
  refine ⟨fderiv ℝ H (e q).val, ?_, euclidean_differential_unique hf hj hA⟩
  have hdiff : HasFDerivAt H (fderiv ℝ H (e q).val) (e q).val :=
    ((hH.contDiffAt (hs.mem_nhds hqs)).differentiableAt (by simp)).hasFDerivAt
  rw [heq] at hdiff ⊢
  apply hdiff.congr_of_eventuallyEq
  have ht : Tendsto ψ.symm (𝓝 z) (𝓝 q) := (ψ.symm.continuousAt hz).tendsto
  filter_upwards [hrep.comp_tendsto ht, ψ.open_target.mem_nhds hz] with y hy hyt
  exact hy.symm.trans (congrArg H (ψ.right_inv hyt))

theorem primitive_uniqueness : Specs.Geo0702.Immersion.LocalPrimitive.PrimitiveUniqueness.{u} := by
  intro n d M _ S T hT U hU hconn f g hf hg hsame
  let h : U → Euclidean d := fun p => f p - g p
  have hloc : IsLocallyConstant h := by
    apply (IsLocallyConstant.iff_eventually_eq h).2
    intro p
    obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p.val
    let ψ := ambientChart e
    have hpψ : p.val ∈ ψ.source := by simpa [ψ, ambientChart_source] using hp
    have hpt : ψ p.val ∈ ψ.target := ψ.map_source hpψ
    have hopen := ψ.isOpen_inter_preimage_symm hU
    have hmem : ψ p.val ∈ ψ.target ∩ ψ.symm ⁻¹' U :=
      ⟨hpt, by simpa only [mem_preimage, ψ.left_inv hpψ] using p.property⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen _ hmem
    let s := Metric.ball (ψ p.val) r
    have hd (z : Euclidean n) (hz : z ∈ s) :
        ∃ D : Euclidean n →L[ℝ] Euclidean d,
          HasFDerivAt (f ∘ ψ.symm) D z ∧ HasFDerivAt (g ∘ ψ.symm) D z := by
      have hzt : z ∈ ψ.target := (hball hz).1
      have hqU : ψ.symm z ∈ U := (hball hz).2
      have hqe : ψ.symm z ∈ e.source := by
        simpa [ψ, ambientChart_source] using ψ.map_target hzt
      obtain ⟨E, hE⟩ := chart_coordinates_exists S e he (ψ.symm z) hqe
      obtain ⟨A, hAf, hAg⟩ := hsame _ hqU
      obtain ⟨D, hD, hDA⟩ := coordinate_hasFDerivAt S T hT e he f z hzt
        (hf _ hqU) A hAf E hE
      obtain ⟨B, hB, hBA⟩ := coordinate_hasFDerivAt S T hT e he g z hzt
        (hg _ hqU) A hAg E hE
      have hDB : D = B := by
        apply ContinuousLinearMap.ext
        intro w
        obtain ⟨v, rfl⟩ := E.surjective w
        exact congrArg (fun L : TangentSpace S (ψ.symm z) →ₗ[ℝ] Euclidean d => L v)
          (hDA.trans hBA.symm)
      exact ⟨D, hD, hDB.symm ▸ hB⟩
    obtain ⟨a, ha⟩ := Metric.isOpen_ball.exists_eq_add_of_fderiv_eq
      (convex_ball (ψ p.val) r).isPreconnected
      (fun z hz => ((hd z hz).choose_spec.1).differentiableAt.differentiableWithinAt)
      (fun z hz => ((hd z hz).choose_spec.2).differentiableAt.differentiableWithinAt)
      (fun z hz => ((hd z hz).choose_spec.1).fderiv.trans ((hd z hz).choose_spec.2).fderiv.symm)
    have hlocal (q : M) (hq : q ∈ ψ.source) (hqs : ψ q ∈ s) : f q - g q = a := by
      have hh := ha hqs
      change f (ψ.symm (ψ q)) = g (ψ.symm (ψ q)) + a at hh
      rw [ψ.left_inv hq] at hh
      exact sub_eq_iff_eq_add'.2 hh
    have hnhds : ψ.source ∩ ψ ⁻¹' s ∈ 𝓝 p.val :=
      (ψ.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds ⟨hpψ, Metric.mem_ball_self hr⟩
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hnhds] with q hq
    exact (hlocal q.val hq.1 hq.2).trans (hlocal p.val hpψ (Metric.mem_ball_self hr)).symm
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hconn
  obtain ⟨a, ha⟩ := hloc.exists_eq_const
  exact ⟨a, fun p hp => sub_eq_iff_eq_add'.1 (congrFun ha ⟨p, hp⟩)⟩

end Geo0702.Immersion.LocalPrimitive
