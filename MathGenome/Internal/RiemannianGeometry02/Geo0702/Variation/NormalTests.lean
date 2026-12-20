import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Variation.NormalTests
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Variation.AreaData
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Normal
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace Geo0702.Variation.NormalTests

open Set Filter
open scoped Topology
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.MapData SmoothManifolds.FrameData SmoothManifolds.TangentBundleData
  SmoothManifolds.DifferentialData SmoothManifolds.BundleOperationsData
open P202.MetricData P202.ConnectionData P202.VolumeVariationData P202.CurveConnectionData
  P202.GeodesicData P202.ExponentialData
open P202.Geometry
open Specs.Geo0702.Variation.AreaData
open Specs.Geo0702.Variation.NormalTests

universe u

private theorem velocity_zero_of_constant_germ {m : ℕ} {b : ModelKind}
    {N : Type u} [TopologicalSpace N] {T : SmoothManifold m b N}
    {c : ℝ → N} {t : ℝ} (hc : c =ᶠ[𝓝 t] fun _ => c t) :
    P202.CurveData.HasVelocityAt T c t 0 := by
  simpa using PiecewiseCurves.HasVelocityAt.congr
    (PiecewiseCurves.hasVelocityAt_const (S := T) (c t) t) hc.symm

/-- A fixed parameter germ has zero intrinsic velocity and acceleration. -/
theorem accelerationVanishesOff : AccelerationVanishesOff.{u} := by
  intro n a b M N _ _ S T F V C K hfixed p hp
  let c := fun s => V.variation.map s p
  have hgerm : ∀ s ∈ V.variation.domain, c =ᶠ[𝓝 s] fun _ => c s := by
    intro s hs
    filter_upwards [V.variation.open_domain.mem_nhds hs] with t ht
    exact (hfixed t ht p hp).trans (hfixed s hs p hp).symm
  have hv (s : ℝ) (hs : s ∈ V.variation.domain) : P202.CurveData.velocity T c s = 0 :=
    PiecewiseCurves.velocity_eq (velocity_zero_of_constant_germ (hgerm s hs))
  obtain ⟨e, he, hec⟩ := T.smoothStructure.property.1.1 (c 0)
  let j : TangentIndex T := ⟨e, he⟩
  let B := tangentBundle T
  let frame := SmoothManifolds.ConstantRankBundles.trivializationFrame B j
  have hj : c 0 ∈ B.baseSet j := (tangentRealization T).baseSet j ▸ hec
  have hopen : IsOpen (B.baseSet j) :=
    B.trivialization_baseSet j ▸ (B.trivialization j).open_baseSet
  have hcoeff : coefficientsAlong frame c (P202.CurveData.velocity T c) =ᶠ[𝓝 0]
      fun _ => 0 := by
    filter_upwards [V.variation.open_domain.mem_nhds V.variation.zero_mem] with s hs
    simp [coefficientsAlong, hv s hs]
  have hd := ((hasDerivAt_const 0 (0 : Euclidean (n + 1))).congr_of_eventuallyEq
    hcoeff).hasDerivWithinAt (s := univ)
  refine ⟨0, CurveCovariantDerivative.ordinary_velocity_iff.mpr
    (velocity_zero_of_constant_germ (hgerm 0 V.variation.zero_mem)),
    _, hopen, frame, hj, 0, hd, ?_⟩
  change 0 = frameDerivative C frame c (P202.CurveData.velocity T c) 0 hj 0 0
  simp [frameDerivative, coefficientsAlong, hv 0 V.variation.zero_mem]

/-- Pair the transported initial velocity with the unit normal. -/
theorem recoverNormalTest : RecoverNormalTest.{u} := by
  intro n a b M N _ _ S T F i g h G ν V hnormal
  let v (p : M) : TangentSpace T (F p) :=
    cast (congrArg (TangentSpace T) (congrFun V.initial p))
      (variationVelocity V.variation p)
  have hv : IsSmoothMap S (tangentBundle T).totalManifold
      (fun p => (⟨F p, v p⟩ : Bundle.TotalSpace (Euclidean (n + 1)) (TangentSpace T))) := by
    have he : (fun p => (⟨F p, v p⟩ : Bundle.TotalSpace (Euclidean (n + 1)) (TangentSpace T))) =
        (fun p => ⟨V.variation.map 0 p, variationVelocity V.variation p⟩) := by
      funext p
      exact Bundle.TotalSpace.mk_cast (congrFun V.initial p) (variationVelocity V.variation p)
    rw [he]
    exact P202.Geometry.VolumeFirstVariation.variationVelocity_ambient_smooth V.variation
  let f₀ : M → ℝ := fun p => pairing h (F p) (v p) (ambientNormal ν p)
  have hf : VectorSmooth S.smoothStructure.val f₀ :=
    fun p => P202.Geometry.SmoothMetrics.metric_pairing_smoothAt S (tangentBundle T) h
      F v (ambientNormal ν) p (i.smooth p) (hv p)
      (Geo0702.Variation.AreaData.ambientNormal_smooth ν p)
  have hfscalar : SmoothManifolds.ScalarSmooth S.smoothStructure.val f₀ := by
    intro p
    refine ⟨continuousAt_pi.mpr (fun _ => (hf p).1), ?_⟩
    intro c hc hp
    obtain ⟨U, hU, hpU, L, hL, heq⟩ := (hf p).2 c hc hp
    exact ⟨U, hU, hpU, fun x (_ : Fin 1) => L x,
      contDiffOn_pi.mpr (fun _ => hL), heq.mono (fun _ hq => congrArg (fun r (_ : Fin 1) => r) hq)⟩
  let f : GlobalSmooth S := ⟨f₀, (SmoothManifolds.mem_globalSmoothAlgebra_iff S f₀).mpr hfscalar⟩
  obtain ⟨K, hK, hKi, hfixed⟩ := V.fixed
  let : T2Space M := S.topologicalManifold.hausdorff
  have hsupp : tsupport f₀ ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro p hp
    by_contra hpk
    have hgerm : (fun s => V.variation.map s p) =ᶠ[𝓝 0] fun _ => V.variation.map 0 p := by
      filter_upwards [V.variation.open_domain.mem_nhds V.variation.zero_mem] with s hs
      exact (hfixed s hs p hpk).trans (congrFun V.initial p).symm
    have hzero := PiecewiseCurves.velocity_eq (velocity_zero_of_constant_germ (T := T) hgerm)
    have hvzero : v p = 0 := by
      change cast (congrArg (TangentSpace T) (congrFun V.initial p))
        (P202.CurveData.velocity T (fun s => V.variation.map s p) 0) = 0
      rw [hzero]
      exact GeodesicCriticalityCorners.cast_tangent_zero (S := T) (congrFun V.initial p)
    exact hp (by simp [f₀, hvzero])
  refine ⟨⟨f, hK.of_isClosed_subset isClosed_closure hsupp, hsupp.trans hKi⟩, ?_, fun _ => rfl⟩
  intro p
  change v p = f₀ p • ambientNormal ν p
  have hunit : pairing h (F p) (ambientNormal ν p) (ambientNormal ν p) = 1 :=
    (G.normalForm p (ν.section_.val p) (ν.section_.val p)).symm.trans (ν.unit p)
  obtain ⟨r, hr⟩ := hnormal p
  change v p = r • ambientNormal ν p at hr
  have hfr : f₀ p = r := by
    dsimp [f₀]
    rw [hr, map_smul, LinearMap.smul_apply, hunit]
    simp
  rw [hfr, hr]


section Slices

variable {n m : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N}
  {I : Set ℝ} {A : ℝ → M → N}

private theorem chart_slice_extension {c : ModelChart n a M} {d : ModelChart m b N}
    {U : Set (ℝ × Euclidean n)} {L : ℝ × Euclidean n → Euclidean m} {s : ℝ} {p : M}
    (hs : s ∈ I) (hp : p ∈ c.source) (hU : IsOpen U) (hz : (s, (c p).val) ∈ U)
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) L U)
    (heq : ∀ t ∈ I, ∀ x : ModelSpace n a, (t, x.val) ∈ U → x ∈ c.target →
      A t (c.symm x) ∈ d.source ∧ L (t, x.val) = (d (A t (c.symm x))).val) :
    A s p ∈ d.source ∧ ChartContDiffAt ⊤ c d (A s) p := by
  have hc : ContinuousAt (fun q : M => (s, (c q).val)) p :=
    continuousAt_const.prodMk (continuous_subtype_val.continuousAt.comp (c.continuousAt hp))
  refine ⟨?_, (fun x : Euclidean n => (s, x)) ⁻¹' U,
    hU.preimage (continuous_const.prodMk continuous_id), hz, fun x => L (s, x), ?_, ?_⟩
  · simpa only [c.left_inv hp] using (heq s hs (c p) hz (c.map_source hp)).1
  · exact hL.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => hx)
  · filter_upwards [c.open_source.mem_nhds hp, hc.preimage_mem_nhds (hU.mem_nhds hz)] with q hq hqU
    simpa only [c.left_inv hq] using (heq s hs (c q) hqU (c.map_source hq)).2

private theorem smooth_slice (hI : IsOpen I)
    (hcont : ContinuousOn (fun z : ℝ × M => A z.1 z.2) (I ×ˢ univ))
    (hsm : JointSmoothOn S T I A) {s : ℝ} (hs : s ∈ I) : IsSmoothMap S T (A s) := by
  intro p
  obtain ⟨c, hc, d, hd, hp, _, U, L, hU, hz, hL, heq⟩ := hsm s hs p
  have hj := (hcont (s, p) ⟨hs, mem_univ p⟩).continuousAt
    ((hI.prod isOpen_univ).mem_nhds ⟨hs, mem_univ p⟩)
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
    S.smoothStructure.property.1 T.smoothStructure.property.1 (A s) p).mpr
  obtain ⟨hdp, hchart⟩ := chart_slice_extension hs hp hU hz hL heq
  exact ⟨hj.comp (continuousAt_const.prodMk continuousAt_id), c, hc, d, hd, hp, hdp, hchart⟩

private theorem slice_jacobian_injective_iff {s : ℝ} {p : M}
    (hsmooth : IsSmoothMap S T (A s))
    (D : TangentSpace S p →ₗ[ℝ] TangentSpace T (A s p))
    (hD : IsDifferential S T (A s) p D)
    {c : ModelChart n a M} {d : ModelChart m b N}
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (hp : p ∈ c.source) (hq : A s p ∈ d.source)
    {U : Set (ℝ × Euclidean n)} {L : ℝ × Euclidean n → Euclidean m}
    (hU : IsOpen U) (hz : (s, (c p).val) ∈ U) (hL : ContDiffOn ℝ (⊤ : ℕ∞) L U)
    (heq : (fun q : M => L (s, (c q).val)) =ᶠ[𝓝 p] (fun q => (d (A s q)).val)) :
    Function.Injective D ↔ Function.Injective
      ((fderiv ℝ L (s, (c p).val)).comp (ContinuousLinearMap.inr ℝ ℝ (Euclidean n))) := by
  let E := SmoothManifolds.coordinateDerivationEquiv S p c hc hp
  let J := SmoothManifolds.coordinateDerivationEquiv T (A s p) d hd hq
  let B := (fderiv ℝ L (s, (c p).val)).comp (ContinuousLinearMap.inr ℝ ℝ (Euclidean n))
  have hB : fderiv ℝ (fun x => L (s, x)) (c p).val = B := by
    have hs' : HasFDerivAt (fun x : Euclidean n => (s, x))
        (ContinuousLinearMap.inr ℝ ℝ (Euclidean n)) (c p).val :=
      (hasFDerivAt_const s (c p).val).prodMk (hasFDerivAt_id _)
    exact (((hL.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp
      (c p).val hs').fderiv
  have hcoord := SmoothManifolds.differential_jacobian S T (A s) hsmooth p D hD
    c d hc hd hp hq E J
    (SmoothManifolds.coordinateDerivationEquiv_isChartCoordinates S p c hc hp)
    (SmoothManifolds.coordinateDerivationEquiv_isChartCoordinates T (A s p) d hd hq)
    ((fun x : Euclidean n => (s, x)) ⁻¹' U) (fun x => L (s, x))
    (hU.preimage (continuous_const.prodMk continuous_id)) hz
    (hL.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => hx)) heq
  rw [hB] at hcoord
  constructor
  · intro hi x y hxy
    apply E.symm.injective
    apply hi
    apply J.injective
    simpa only [hcoord, LinearEquiv.apply_symm_apply] using hxy
  · intro hi x y hxy
    apply E.injective
    apply hi
    change B (E x) = B (E y)
    rw [← hcoord x, ← hcoord y, hxy]

/-- Full rank persists uniformly on the compact support. Off the support the
spatial germ agrees with the initial immersion. -/
theorem shrinkToImmersions : ShrinkToImmersions.{u} := by
  intro n m a b M N _ _ S T I hI h0 A i hcont hsm K hK hfixed
  let smooth (s : ℝ) (hs : s ∈ I) := smooth_slice hI hcont hsm hs
  let Good : Set (ℝ × M) :=
    {z | ∃ hs : z.1 ∈ I, Function.Injective
      (SmoothManifolds.differential S T (A z.1) (smooth z.1 hs) z.2)}
  have hGood (p : M) : Good ∈ 𝓝 (0, p) := by
    obtain ⟨c, hc, d, hd, hp, _, U, L, hU, hzp, hL, heq⟩ := hsm 0 h0 p
    let coordinate (z : ℝ × M) := (z.1, (c z.2).val)
    have hcoordinate : ContinuousAt coordinate (0, p) :=
      continuousAt_fst.prodMk (continuous_subtype_val.continuousAt.comp
        ((c.continuousAt hp).comp continuousAt_snd))
    have hslice (s : ℝ) (hs : s ∈ I) (q : M) (hq : q ∈ c.source)
        (hz : (s, (c q).val) ∈ U) :
        Function.Injective (SmoothManifolds.differential S T (A s) (smooth s hs) q) ↔
          Function.Injective ((fderiv ℝ L (s, (c q).val)).comp
            (ContinuousLinearMap.inr ℝ ℝ (Euclidean n))) := by
      have hdq := (chart_slice_extension hs hq hU hz hL heq).1
      have hcoords : (fun r : M => L (s, (c r).val)) =ᶠ[𝓝 q]
          (fun r => (d (A s r)).val) := by
        have hφ : ContinuousAt (fun r : M => (s, (c r).val)) q :=
          continuousAt_const.prodMk (continuous_subtype_val.continuousAt.comp (c.continuousAt hq))
        filter_upwards [c.open_source.mem_nhds hq, hφ.preimage_mem_nhds (hU.mem_nhds hz)] with r hr hrU
        simpa only [c.left_inv hr] using (heq s hs (c r) hrU (c.map_source hr)).2
      exact slice_jacobian_injective_iff (smooth s hs) _
        (SmoothManifolds.differential_spec S T (A s) (smooth s hs) q)
        hc hd hq hdq hU hz hL hcoords
    have hbase : Function.Injective (SmoothManifolds.differential S T (A 0) (smooth 0 h0) p) := by
      obtain ⟨L₀, hL₀, hunique⟩ := SmoothManifolds.differential_exists S T (A 0) i.smooth p
      have h₁ := hunique _ (i.isDifferential p)
      have h₂ := hunique _ (SmoothManifolds.differential_spec S T (A 0) (smooth 0 h0) p)
      rw [h₂, ← h₁]
      exact i.injective p
    have hbase' := (hslice 0 h0 p hp hzp).mp hbase
    have hcontD : ContinuousAt (fun z => (fderiv ℝ L (coordinate z)).comp
        (ContinuousLinearMap.inr ℝ ℝ (Euclidean n))) (0, p) :=
      (ContinuousAt.comp (f := coordinate)
        ((hL.contDiffAt (hU.mem_nhds hzp)).continuousAt_fderiv (by simp)) hcoordinate).clm_comp
          continuousAt_const
    filter_upwards [continuousAt_fst.preimage_mem_nhds (hI.mem_nhds h0),
      continuousAt_snd.preimage_mem_nhds (c.open_source.mem_nhds hp),
      hcoordinate.preimage_mem_nhds (hU.mem_nhds hzp),
      hcontD.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds hbase')]
      with z hzs hzp' hz hi
    exact ⟨hzs, (hslice z.1 hzs z.2 hzp' hz).mpr hi⟩
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ interior Good := by
    rintro ⟨t, p⟩ ⟨ht, _⟩
    have ht' : t = 0 := ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (hGood p)
  obtain ⟨U, W, hU, _, h0U, hKW, hUW⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior hsub
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp
    ((hU.inter hI).mem_nhds ⟨h0U (mem_singleton 0), h0⟩)
  have htime : Ioo (-ε) ε ⊆ U ∩ I := by
    simpa only [Real.ball_eq_Ioo, zero_sub, zero_add] using hεsub
  refine ⟨ε, hε, fun s hs => (htime hs).2, ?_⟩
  intro s hs
  have hsI := (htime hs).2
  let D := SmoothManifolds.differential S T (A s) (smooth s hsI)
  refine ⟨⟨smooth s hsI, D, SmoothManifolds.differential_spec S T (A s) (smooth s hsI), ?_⟩⟩
  intro p
  by_cases hp : p ∈ K
  · exact (interior_subset (hUW ⟨(htime hs).1, hKW hp⟩) : (s, p) ∈ Good).choose_spec
  · let : T2Space M := S.topologicalManifold.hausdorff
    have heq : A s =ᶠ[𝓝 p] A 0 :=
      Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hp) (fun q hq => hfixed s hsI q hq)
    have he := heq.eq_of_nhds
    let transport (x y : N) (e : x = y) : TangentSpace T x ≃ₗ[ℝ] TangentSpace T y :=
      e ▸ LinearEquiv.refl ℝ (TangentSpace T x)
    have transport_eval (x y : N) (e : x = y) (w : TangentSpace T x)
        (r : N → ℝ) (u : SmoothGerm T y) (hr : Filter.Germ.ofFun r = u.val) :
        ∃ u' : SmoothGerm T x, Filter.Germ.ofFun r = u'.val ∧
          (transport x y e w).val u = w.val u' := by
      subst y
      exact ⟨u, hr, rfl⟩
    let J := transport (A 0 p) (A s p) he.symm
    have hJ : IsDifferential S T (A s) p (J.toLinearMap.comp (i.differential p)) := by
      intro v u w r hr hw
      have hw' : Filter.Germ.ofFun (r ∘ A 0) = w.val :=
        (Filter.Germ.coe_eq.mpr (heq.fun_comp r).symm).trans hw
      change (J (i.differential p v)).val u = v.val w
      obtain ⟨u', hu', heval⟩ := transport_eval (A 0 p) (A s p) he.symm
        (i.differential p v) r u hr
      exact heval.trans (i.isDifferential p v u' w r hu' hw')
    obtain ⟨L₀, _, hunique⟩ := SmoothManifolds.differential_exists S T (A s) (smooth s hsI) p
    have hD := hunique _ (SmoothManifolds.differential_spec S T (A s) (smooth s hsI) p)
    rw [show D p = J.toLinearMap.comp (i.differential p) from hD.trans (hunique _ hJ).symm]
    exact J.injective.comp (i.injective p)

end Slices

section Exponential

open SmoothManifolds.TangentBundleData

variable {n m : ℕ} {a : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold m .euclidean N} {F : M → N}
  {v : (p : M) → TangentSpace T (F p)}

private def scaledPhase (v : (p : M) → TangentSpace T (F p)) (f : GlobalSmooth S)
    (z : ℝ × M) : Phase T :=
  ⟨F z.2, z.1 • (f.val z.2 • v z.2)⟩

private theorem scaledPhase_chart
    (hv : IsSmoothMap S (phaseManifold T) (fun p => (⟨F p, v p⟩ : Phase T)))
    (f : GlobalSmooth S) (s : ℝ) (p : M) :
    ∃ (c : ModelChart n a M) (_hc : c ∈ S.smoothStructure.val)
      (d : ModelChart (m + m) .euclidean (Phase T)) (_hd : d ∈ (phaseManifold T).smoothStructure.val),
      p ∈ c.source ∧ scaledPhase v f (s, p) ∈ d.source ∧
      ∃ (U : Set (ℝ × Euclidean n)) (H : ℝ × Euclidean n → Euclidean (m + m)),
        IsOpen U ∧ (s, (c p).val) ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) H U ∧
        ∀ᶠ z : ℝ × M in 𝓝 (s, p), scaledPhase v f z ∈ d.source ∧
          H (z.1, (c z.2).val) = (d (scaledPhase v f z)).val := by
  let B := tangentStructure T
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨e, he, hpe⟩ := T.smoothStructure.property.1.1 (F p)
  let d := B.chart e he
  let w (q : M) : Phase T := ⟨F q, v q⟩
  have hd : d ∈ (phaseManifold T).smoothStructure.val :=
    SmoothManifolds.TangentBundle.chart_mem T B e he
  have hw : w p ∈ d.source := by
    rw [B.chart_source]
    exact hpe
  have hsp : scaledPhase v f (s, p) ∈ d.source := by
    rw [B.chart_source]
    exact hpe
  obtain ⟨U, hU, hpU, J, hJ, hJeq⟩ := (hv p).2 c hc d hd hp hw
  obtain ⟨W, hW, hpW, k, hk, hkeq⟩ :=
    ((SmoothManifolds.mem_globalSmoothAlgebra_iff S f.val).mp f.property p).2 c hc hp
  let P := B.productCoordinates.linearEquiv.toContinuousLinearEquiv
  let K (x : Euclidean n) := P.symm (J x)
  let H (z : ℝ × Euclidean n) := P ((K z.2).1, (z.1 * k z.2 0) • (K z.2).2)
  have hK : ContDiffOn ℝ (⊤ : ℕ∞) K U :=
    P.symm.contDiff.comp_contDiffOn hJ
  have hk₀ : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => k x 0) W := contDiffOn_pi.mp hk 0
  let D : Set (ℝ × Euclidean n) := Prod.snd ⁻¹' (U ∩ W)
  have hUs : MapsTo Prod.snd D U := fun _ hx => hx.1
  have hWs : MapsTo Prod.snd D W := fun _ hx => hx.2
  have hKd := hK.comp contDiff_snd.contDiffOn hUs
  have hkd := hk₀.comp contDiff_snd.contDiffOn hWs
  refine ⟨c, hc, d, hd, hp, hsp, D, H, (hU.inter hW).preimage continuous_snd,
    ⟨hpU, hpW⟩, P.contDiff.comp_contDiffOn
      (hKd.fst.prodMk ((contDiff_fst.contDiffOn.mul hkd).smul hKd.snd)), ?_⟩
  filter_upwards [hJeq.comp_tendsto (continuousAt_snd : ContinuousAt Prod.snd (s, p)),
    hkeq.comp_tendsto (continuousAt_snd : ContinuousAt Prod.snd (s, p)),
    (continuousAt_snd : ContinuousAt Prod.snd (s, p)).preimage_mem_nhds
      ((hv p).1.preimage_mem_nhds (d.open_source.mem_nhds hw))]
    with z hz hzf hzd
  have hez : F z.2 ∈ e.source := by
    change w z.2 ∈ d.source at hzd
    rwa [B.chart_source] at hzd
  have hzw : scaledPhase v f z ∈ d.source := by
    rw [B.chart_source]
    exact hez
  refine ⟨hzw, ?_⟩
  have hchart := B.chart_apply e he (w z.2) hez
  have hcoords : K (c z.2).val =
      ((e (F z.2)).val, B.fiberCoordinates.equiv e he (F z.2) hez (v z.2)) := by
    change P.symm (J (c z.2).val) = _
    change J (c z.2).val = (d (w z.2)).val at hz
    rw [hz]
    exact (congrArg P.symm hchart).trans (P.symm_apply_apply _)
  have hscalar : k (c z.2).val 0 = f.val z.2 := congrFun hzf 0
  have hscaled := B.chart_apply e he (scaledPhase v f z) hez
  change H (z.1, (c z.2).val) = _
  rw [hscaled]
  simp [H, hcoords, hscalar, scaledPhase, smul_smul, P]

private theorem scaledPhase_continuous
    (hv : IsSmoothMap S (phaseManifold T) (fun p => (⟨F p, v p⟩ : Phase T)))
    (f : GlobalSmooth S) : Continuous (scaledPhase v f) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨s, p⟩
  obtain ⟨c, _, d, _, hp, hd, U, H, hU, hz, hH, heq⟩ := scaledPhase_chart hv f s p
  have hφ : ContinuousAt (fun z : ℝ × M => (z.1, (c z.2).val)) (s, p) :=
    continuousAt_fst.prodMk (continuous_subtype_val.continuousAt.comp
      ((c.continuousAt hp).comp continuousAt_snd))
  have hchart : ContinuousAt (fun z => (d (scaledPhase v f z)).val) (s, p) :=
    (ContinuousAt.comp (f := fun z : ℝ × M => (z.1, (c z.2).val))
      (hH.continuousOn.continuousAt (hU.mem_nhds hz)) hφ).congr (heq.mono fun _ h => h.2)
  have hsub : ContinuousAt (fun z => d (scaledPhase v f z)) (s, p) :=
    tendsto_subtype_rng.mpr hchart
  have hback := ContinuousAt.comp (f := fun z => d (scaledPhase v f z))
    (d.continuousAt_symm (d.map_source hd)) hsub
  change ContinuousAt (fun z => d.symm (d (scaledPhase v f z))) (s, p) at hback
  exact hback.congr (heq.mono fun _ h => d.left_inv h.1)


private theorem exponential_joint_smooth
    (hv : IsSmoothMap S (phaseManifold T) (fun p => (⟨F p, v p⟩ : Phase T)))
    (f : GlobalSmooth S)
    {E : SmoothManifolds.MaximalFlowData.CurveFamily (Phase T)}
    (hE : ManifoldSmoothOn (phaseManifold T).smoothStructure.val T.smoothStructure.val
      (exponential E) (exponentialDomain E))
    {I : Set ℝ} (hdom : ∀ s ∈ I, ∀ p : M, scaledPhase v f (s, p) ∈ exponentialDomain E) :
    JointSmoothOn S T I (fun s p => exponential E (scaledPhase v f (s, p))) := by
  intro s hs p
  let Q := scaledPhase v f
  let x := Q (s, p)
  obtain ⟨c, hc, d, hd, hp, hx, U, H, hU, hz, hH, hrep⟩ := scaledPhase_chart hv f s p
  obtain ⟨e, he, hxe⟩ := T.smoothStructure.property.1.1 (exponential E x)
  obtain ⟨W, hW, hxW, J, hJ, hJeq⟩ := (hE x (hdom s hs p)).2 d hd e he hx hxe
  have hQ : ContinuousAt Q (s, p) := (scaledPhase_continuous hv f).continuousAt
  have hcomp := hJeq.comp_tendsto hQ
  have hsource := (ContinuousAt.comp (f := Q) (hE x (hdom s hs p)).1 hQ).preimage_mem_nhds
    (e.open_source.mem_nhds hxe)
  have hlocal : ∀ᶠ z : ℝ × M in 𝓝 (s, p),
      exponential E (Q z) ∈ e.source ∧ J (H (z.1, (c z.2).val)) = (e (exponential E (Q z))).val := by
    filter_upwards [hrep, hcomp, hsource] with z hz hzc hzs
    exact ⟨hzs, (congrArg J hz.2).trans hzc⟩
  obtain ⟨R, Z, hR, hsR, hZ, hpZ, hRZ⟩ := mem_nhds_prod_iff'.mp hlocal
  have htarget : IsOpen (c.target ∩ c.symm ⁻¹' Z) :=
    c.continuousOn_symm.isOpen_inter_preimage c.open_target hZ
  obtain ⟨Y, hY, hYeq⟩ := isOpen_induced_iff.mp htarget
  let V := (U ∩ H ⁻¹' W) ∩ (R ×ˢ Y)
  have hV : IsOpen V := (hH.continuousOn.isOpen_inter_preimage hU hW).inter (hR.prod hY)
  have hpY : (c p).val ∈ Y := by
    change c p ∈ Subtype.val ⁻¹' Y
    rw [hYeq]
    refine ⟨c.map_source hp, ?_⟩
    change c.symm (c p) ∈ Z
    rwa [c.left_inv hp]
  have hrepEq : (fun z : ℝ × M => H (z.1, (c z.2).val)) =ᶠ[𝓝 (s, p)]
      (fun z => (d (Q z)).val) := hrep.mono (fun _ h => h.2)
  have hxJ : H (s, (c p).val) ∈ W := hrepEq.eq_of_nhds.symm ▸ hxW
  refine ⟨c, hc, e, he, hp, hxe, V, J ∘ H, hV, ⟨⟨hz, hxJ⟩, hsR, hpY⟩,
    hJ.comp (hH.mono (fun _ hy => hy.1.1)) (fun _ hy => hy.1.2), ?_⟩
  intro t _ y hty hyt
  have hyY : y ∈ Subtype.val ⁻¹' Y := hty.2.2
  rw [hYeq] at hyY
  have hlocal' := hRZ (show (t, c.symm y) ∈ R ×ˢ Z from ⟨hty.2.1, hyY.2⟩)
  exact ⟨hlocal'.1, by
    change J (H (t, y.val)) = _
    simpa only [c.right_inv hyt] using hlocal'.2⟩

/-- Exponentiate the scaled normal on a common time interval and restrict to
immersed slices. The radial identity computes the initial velocity. -/
theorem realizeNormalTest : RealizeNormalTest.{u} := by
  intro n a M N _ _ S T F i g h G ν f
  let C := G.ambientLeviCivita
  let E := Specs.Geo0702.Core.Geodesics.maximalGeodesicFamilyValue C
  have hE := Geo0702.maximalGeodesicFamily_spec C
  let v := ambientNormal ν
  have hv : IsSmoothMap S (phaseManifold T) (fun p => (⟨F p, v p⟩ : Phase T)) := fun p =>
    SmoothManifolds.manifoldContDiffAt_comp
      (tangentBundle T).totalManifold.smoothStructure.property.1.1
      (Geo0702.Variation.AreaData.ambientNormal_smooth ν p)
      ((tangentRealization T).smooth_to_original ⟨F p, v p⟩)
  let Q := scaledPhase v f.val
  let A (s : ℝ) (p : M) := exponential E (Q (s, p))
  let K := tsupport f.val.val
  have hK : IsCompact K := f.property.1
  have hzero (p : M) : (⟨F p, 0⟩ : Phase T) ∈ exponentialDomain E ∧
      fiberExponential E (F p) 0 = F p := Geo0701.C0106.zero_section T C E hE (F p)
  have hQ : Continuous Q := scaledPhase_continuous hv f.val
  have hD : IsOpen (Q ⁻¹' exponentialDomain E) :=
    (Geo0702.exponentialDomain_open C E hE).preimage hQ
  have h0K : ({0} : Set ℝ) ×ˢ K ⊆ Q ⁻¹' exponentialDomain E := by
    rintro ⟨s, p⟩ ⟨hs, hp⟩
    have h : s = 0 := hs
    subst s
    simpa [Q, scaledPhase] using (hzero p).1
  obtain ⟨I, W, hI, hW, h0I, hKW, hIW⟩ :=
    generalized_tube_lemma isCompact_singleton hK hD h0K
  have h0 : (0 : ℝ) ∈ I := h0I (mem_singleton 0)
  have hoff (p : M) (hp : p ∉ K) : f.val.val p = 0 := image_eq_zero_of_notMem_tsupport hp
  have hdom (s : ℝ) (hs : s ∈ I) (p : M) : Q (s, p) ∈ exponentialDomain E := by
    by_cases hp : p ∈ K
    · exact hIW ⟨hs, hKW hp⟩
    · simpa [Q, scaledPhase, hoff p hp] using (hzero p).1
  have hfixed (s : ℝ) (p : M) (hp : p ∉ K) : A s p = F p := by
    simpa [A, Q, scaledPhase, exponential, fiberExponential, hoff p hp] using (hzero p).2
  have hA0 : A 0 = F := by
    funext p
    simpa [A, Q, scaledPhase, exponential, fiberExponential] using (hzero p).2
  have hexp := Geo0701.C0106.smooth T C E hE
  have hcont : ContinuousOn (fun z : ℝ × M => A z.1 z.2) (I ×ˢ univ) := by
    intro z hz
    exact ((hexp (Q z) (hdom z.1 hz.1 z.2)).1.comp hQ.continuousAt).continuousWithinAt
  have hsm : JointSmoothOn S T I A := exponential_joint_smooth hv f.val hexp hdom
  have i₀ : SmoothImmersion S T (A 0) := hA0.symm ▸ i
  obtain ⟨ε, hε, hsub, himm⟩ := shrinkToImmersions hI h0 i₀ hcont hsm hK
    (fun s _ p hp => (hfixed s p hp).trans (congrFun hA0 p).symm)
  have hε0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  let B : SmoothVariation S T :=
    ⟨Ioo (-ε) ε, isOpen_Ioo, hε0, A, hcont.mono (prod_mono hsub Subset.rfl),
      fun s hs => Classical.choice (himm s hs),
      fun s hs p => by
        obtain ⟨c, hc, d, hd, hp, hpd, U, J, hU, hz, hJ, heq⟩ := hsm s (hsub hs) p
        exact ⟨c, hc, d, hd, hp, hpd, U, J, hU, hz, hJ, fun t ht => heq t (hsub ht)⟩⟩
  let V : SupportedVariation S T F := ⟨B, hA0, K, hK, f.property.2, fun s _ p => hfixed s p⟩
  refine ⟨V, ε, hε, rfl, ?_, fun s hs p => ⟨hdom s (hsub hs) p, rfl⟩,
    fun s _ p => hfixed s p⟩
  intro p
  let w : Phase T := ⟨F p, f.val.val p • v p⟩
  let γ : ℝ → N := fun s => (E.curve w s).1
  have hvel : P202.CurveData.HasVelocityAt T γ 0 (E.curve w 0).2 :=
    CurveCovariantDerivative.ordinary_velocity_iff.mp ((hE w).2.2.1 0 (hE w).1).1
  have hrad : γ =ᶠ[𝓝 0] fun s => A s p := by
    filter_upwards [(E.interval w).isOpen.mem_nhds (hE w).1] with s hs
    exact ((Geo0701.C0106.radial_identity T C E hE (F p) w.2 s).2 hs).symm
  have hvelA := PiecewiseCurves.velocity_eq (PiecewiseCurves.HasVelocityAt.congr hvel hrad)
  have hw : E.curve w 0 = w := (hE w).2.1
  change cast (congrArg (TangentSpace T) (congrFun hA0 p))
    (P202.CurveData.velocity T (fun s => A s p) 0) = w.2
  rw [hvelA]
  apply eq_of_heq
  exact (cast_heq _ _).trans ((cast_heq _ _).trans (Sigma.ext_iff.mp hw).2)

end Exponential
end Geo0702.Variation.NormalTests
