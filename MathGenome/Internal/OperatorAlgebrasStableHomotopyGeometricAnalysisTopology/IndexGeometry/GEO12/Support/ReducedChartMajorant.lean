import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.OrdinaryDensity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMinimum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ReducedChartMajorant
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
namespace IndexGeometry.GEO12.ReducedChartMajorant
open IndexGeometry.GEO12.Geometry RicciFlow OrdinaryChartCalculus ReducedLimit SupportDistribution
variable {M : Manifold} {g : ℝ → RiemannianMetric M}
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

lemma openTarget (hb : M.model.boundary M = ∅) (a : M) :
    IsOpen (extChartAt M.model a).target := by
  let E := extChartAt M.model a
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  have hi : M.model.IsInteriorPoint (E.symm y) := by
    apply (M.model.isInteriorPoint_or_isBoundaryPoint _).resolve_right
    change E.symm y ∉ M.model.boundary M
    simp [hb]
  have hu : E (E.symm y) ∈ interior E.target :=
    (M.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ a) (by simpa only [E, extChartAt_source] using E.map_target hy)).mp hi
  rw [E.right_inv hy] at hu
  exact ⟨_, interior_subset, isOpen_interior, hu⟩

private def region (a : M) := {z : Terminal.Z M.dim | z.1 0 < 0 ∧ z.2 ∈ (extChartAt M.model a).target}

private lemma regionOpen (hb : M.model.boundary M = ∅) (a : M) : IsOpen (region a) :=
  (isOpen_lt ((continuous_apply _).comp continuous_fst) continuous_const).inter
    ((openTarget hb a).preimage continuous_snd)

private lemma localTest (hb : M.model.boundary M = ∅) (a : M) (ρ : M → ℝ)
    (hr : ContMDiff M.model 𝓘(ℝ, ℝ) ∞ ρ) (hk : HasCompactSupport ρ)
    (hs : tsupport ρ ⊆ (extChartAt M.model a).source)
    (η : ℝ → ℝ) (he : ContDiff ℝ 1 η) (hl : HasCompactSupport η) (ht : tsupport η ⊆ Iio 0) :
    let E := extChartAt M.model a
    let r := E.target.indicator (ρ ∘ E.symm)
    test (region a) (fun z => η (z.1 0) * r z.2) ∧ ContinuousOn r E.target := by
  intro E r
  have hd (y) (hy : y ∈ E.target) : ContDiffAt ℝ 1 r y := by
    have hn := (openTarget hb a).mem_nhds hy
    have h := (hr (E.symm y)).comp y ((contMDiffOn_extChartAt_symm a).contMDiffAt hn)
    apply ((contMDiffAt_iff_contDiffAt.mp h).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).congr_of_eventuallyEq
    filter_upwards [hn] with w hw using indicator_of_mem hw _
  refine ⟨?_,fun y hy => (hd y hy).continuousAt.continuousWithinAt⟩
  let L := (fun z : Terminal.Z M.dim => (z.1 0,z.2)) ⁻¹' (tsupport η ×ˢ (E '' tsupport ρ))
  have hc : IsCompact L := by
    let e : Terminal.Z M.dim ≃L[ℝ] ℝ × Model M :=
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).prodCongr (.refl ℝ _)
    exact e.toHomeomorph.isCompact_preimage.mpr
      (IsCompact.prod hl (IsCompact.image_of_continuousOn hk ((continuousOn_extChartAt a).mono hs)))
  have hsub : tsupport (fun z : Terminal.Z M.dim => η (z.1 0) * r z.2) ⊆ L := by
    apply closure_minimal _ hc.isClosed
    intro z hz
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp (show η (z.1 0) * r z.2 ≠ 0 from hz)
    have hy : z.2 ∈ E.target := by
      by_contra hn
      exact h₂ (indicator_of_notMem hn _)
    rw [show r z.2 = ρ (E.symm z.2) from indicator_of_mem hy _] at h₂
    exact ⟨subset_tsupport _ h₁, E.symm z.2, subset_tsupport _ h₂, E.right_inv hy⟩
  refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans ?_, ?_⟩
  · rintro z ⟨hz,x,hx,hxz⟩
    exact ⟨ht hz, hxz ▸ E.map_source (hs hx)⟩
  · intro z hz
    have htime : ContDiff ℝ 1 (fun w : Terminal.Z M.dim => w.1 0) :=
      (ContinuousLinearMap.proj 0 : V 1 →L[ℝ] ℝ).contDiff.comp contDiff_fst
    obtain ⟨K,W,hw,hK⟩ := (((he.comp htime).contDiffAt (x := z)).mul
      ((hd _ hz.2).comp z contDiffAt_snd)).exists_lipschitzOnWith
    exact ⟨K,W,mem_nhdsWithin_of_mem_nhds hw,hK⟩

private lemma lipGaussian {f : ℝ → M → ℝ} {q : M} (hi : identities g q f) (a : M) :
    LocallyLipschitzOn (region a) (Terminal.gaussian (lift a f)) := by
  obtain ⟨_,_,hh⟩ := hi
  have hl := (hh a).1
  let D := fun z : Terminal.Z M.dim => (4 * Real.pi * -z.1 0) ^ (-(M.dim : ℝ) / 2)
  have hd : LocallyLipschitzOn (region a) D := by
    intro z hz
    have ht : ContDiff ℝ 1 (fun w : Terminal.Z M.dim => w.1 0) :=
      (ContinuousLinearMap.proj 0 : V 1 →L[ℝ] ℝ).contDiff.comp contDiff_fst
    have hc : ContDiffAt ℝ 1 D z :=
      (contDiffAt_const.mul ht.contDiffAt.neg).rpow_const_of_ne
        (mul_pos (show 0 < 4 * Real.pi by positivity) (neg_pos.mpr hz.1)).ne'
    obtain ⟨K,W,hw,hK⟩ := hc.exists_lipschitzOnWith
    exact ⟨K,W,mem_nhdsWithin_of_mem_nhds hw,hK⟩
  have hm : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 * p.2) := contDiff_fst.mul contDiff_snd
  have he : ContDiff ℝ 1 (fun s : ℝ => Real.exp (-s)) := contDiff_id.neg.exp
  exact locallyLipschitzOn_iff_restrict.mpr
    (hm.locallyLipschitz.comp (hd.restrict.prodMk (he.locallyLipschitz.comp hl.restrict)))

private lemma pull {a : M} {y : Model M} (hy : y ∈ (extChartAt M.model a).target)
    {w : M → ℝ} (hw : DifferentiableAt ℝ (w ∘ (extChartAt M.model a).symm) y)
    (i : Fin M.dim) :
    dx (w ∘ (extChartAt M.model a).symm) y i =
      d w ((extChartAt M.model a).symm y) (coordField a i ((extChartAt M.model a).symm y)) := by
  let E := extChartAt M.model a
  let x := E.symm y
  have hx : x ∈ E.source := E.map_target hy
  have he : MDifferentiableAt M.model 𝓘(ℝ, Model M) E x :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source,E] using hx)
  have hw' : MDifferentiableAt 𝓘(ℝ, Model M) 𝓘(ℝ, ℝ) (w ∘ E.symm) (E x) := by
    rw [show E x = y from E.right_inv hy]
    exact hw.mdifferentiableAt
  have hc : (w ∘ E.symm) ∘ E =ᶠ[𝓝 x] w := by
    filter_upwards [(isOpen_extChartAt_source a).mem_nhds hx] with p hp using congrArg w (E.left_inv hp)
  have h := mfderiv_comp x hw' he
  rw [hc.mfderiv_eq, mfderiv_eq_fderiv, show E x = y from E.right_inv hy] at h
  have hv : mfderiv M.model 𝓘(ℝ, Model M) E x (coordField a i x) = e i := by
    have h' := (isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mp
      (show coordField a i x = coordField a i x from rfl)
    refine h'.symm.trans ?_
    rw [show components a a (basis a i) = Pi.basisFun ℝ (Fin M.dim) i by
      unfold components; erw [mfderiv_extChartAt_self]; rfl, Pi.basisFun_apply]
    rfl
  have heq := DFunLike.congr_fun h (coordField a i x)
  change d w x (coordField a i x) = fderiv ℝ (w ∘ E.symm) y
    (mfderiv M.model 𝓘(ℝ, Model M) E x (coordField a i x)) at heq
  rw [hv] at heq
  exact heq.symm

private lemma dtCut (η : ℝ → ℝ) (he : ContDiff ℝ 1 η) {n} (r : V n → ℝ) (z : Terminal.Z n) :
    Terminal.dt (fun w => η (w.1 0) * r w.2) z = deriv η (z.1 0) * r z.2 :=
  (((he.differentiable (by simp)) (z.1 0)).hasDerivAt.mul_const (r z.2)).deriv

private lemma dtOff {n} {φ : Terminal.Z n → ℝ} {z} (hz : z ∉ tsupport φ) :
    Terminal.dt φ z = 0 := by
  have ht : Tendsto (fun s : ℝ => ((fun _ : Fin 1 => s),z.2)) (𝓝 (z.1 0)) (𝓝 z) := by
    have h : Continuous (fun s : ℝ => ((fun _ : Fin 1 => s),z.2)) := by fun_prop
    convert h.tendsto (z.1 0) using 2
    exact Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]) rfl
  have he : (fun s => φ (fun _ => s,z.2)) =ᶠ[𝓝 (z.1 0)] fun _ => 0 :=
    ht.eventually (notMem_tsupport_iff_eventuallyEq.mp hz)
  unfold Terminal.dt
  rw [he.deriv_eq]
  simp

open OrdinaryDensity TensorCalculus

private lemma spatial (hb : M.model.boundary M = ∅) (a : M) (k : RiemannianMetric M)
    (w ρ : M → ℝ) (hr : ContMDiff M.model 𝓘(ℝ, ℝ) ∞ ρ) (b : ℝ)
    {y : Model M} (hy : y ∈ (extChartAt M.model a).target)
    (hw : DifferentiableAt ℝ (w ∘ (extChartAt M.model a).symm) y) :
    let E := extChartAt M.model a
    let x := E.symm y
    (∑ i, ∑ j, (matrixAt k a x)⁻¹ i j * dx (w ∘ E.symm) y i *
      dx (fun p => b * E.target.indicator (ρ ∘ E.symm) p) y j) =
      b * d ρ x (gradient k w x) := by
  intro E x
  have hx : x ∈ E.source := E.map_target hy
  have hn := (openTarget hb a).mem_nhds hy
  have hd : DifferentiableAt ℝ (ρ ∘ E.symm) y :=
    (contMDiffAt_iff_contDiffAt.mp ((hr x).comp y
      ((contMDiffOn_extChartAt_symm a).contMDiffAt hn))).differentiableAt (by simp)
  have hp (j : Fin M.dim) : dx (fun p => b * E.target.indicator (ρ ∘ E.symm) p) y j =
      b * d ρ x (coordField a j x) := by
    have he : (fun p => b * E.target.indicator (ρ ∘ E.symm) p) =ᶠ[𝓝 y]
        fun p => b * (ρ ∘ E.symm) p := by
      filter_upwards [hn] with p h using congrArg (b * ·) (indicator_of_mem h _)
    unfold dx
    rw [he.fderiv_eq, fderiv_const_mul hd]
    exact congrArg (b * ·) (pull hy hd j)
  have hq (i : Fin M.dim) : dx (w ∘ E.symm) y i = d w x (coordField a i x) := pull hy hw i
  simp_rw [hp, hq]
  rw [← dual k ρ, k.symm, dual]
  conv_rhs => rhs; rhs; rw [← coframe_span hx (gradient k ρ x)]
  simp only [d, map_sum, map_smul, smul_eq_mul, coframe_inverse k hx, dual,
    Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

private lemma regularField (hb : M.model.boundary M = ∅) (hg : IsFlow g (Iio 0)) (a : M) :
    Regular (region a) (field g a) := by
  refine ⟨regionOpen hb a, fun z hz =>
    OrdinaryChartCalculus.positive (g (z.1 0)) ((extChartAt M.model a).map_target hz.2), ?_⟩
  intro i j z hz
  let E := extChartAt M.model a
  have ht : ContDiff ℝ ∞ (fun w : Terminal.Z M.dim => w.1 0) :=
    (ContinuousLinearMap.proj 0 : V 1 →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have hs₀ : ContMDiffAt 𝓘(ℝ, Model M) M.model ∞ E.symm z.2 := (contMDiffOn_extChartAt_symm a).contMDiffAt
    ((openTarget hb a).mem_nhds hz.2)
  have hs := hs₀.comp z (contDiffAt_snd (𝕜 := ℝ)).contMDiffAt
  have h := hg.1 _ (isOpen_extChartAt_source a) (coordField a i) (coordField a j)
    (Transport.Native.extend_smooth a _) (Transport.Native.extend_smooth a _)
  have hm : MapsTo (fun w : Terminal.Z M.dim => (w.1 0,E.symm w.2)) (region a)
      (Iio 0 ×ˢ E.source) := fun _ hw => ⟨hw.1,E.map_target hw.2⟩
  apply contMDiffWithinAt_iff_contDiffWithinAt.mp
  exact (h _ (hm hz)).comp z (ht.contMDiff.contMDiffAt.prodMk hs).contMDiffWithinAt hm

private lemma integrate {n} {U : Set (Terminal.Z n)} {G : MetricField 1 n}
    {u R φ : Terminal.Z n → ℝ} (hg : Regular U G) (hu : LocallyLipschitzOn U u)
    (hr : ContinuousOn R U) (hf : test U φ) (hd : ContinuousOn (Terminal.dt φ) U)
    {P c : ℝ → ℝ} (hp : Continuous P) (hc : Continuous c) :
    IntegrableOn (fun z => (-P (u z) * Terminal.dt φ z + R z * (P (u z) - u z * c (u z)) *
      φ z - c (u z) * SupportDistribution.pairing G u φ z) * SupportDistribution.density G z) U := by
  have p := hp.comp_continuousOn hu.continuousOn
  have c' := hc.comp_continuousOn hu.continuousOn
  have h := controlled_cont hg.1 ((p.neg.mul hd).add
    ((hr.mul (p.sub (hu.continuousOn.mul c'))).mul hf.2.2.continuousOn))
  have k := (controlled_cont hg.1 c'.neg).mul (controlled_pair hg hu hf.2.2)
  simp only [Function.comp_def, Pi.neg_apply] at h k
  simp only [sub_eq_add_neg, ← neg_mul] at h ⊢
  apply ((h.add k).mul (controlled_cont hg.1 (density_cont hg Subset.rfl))).integrable hf.1 hf.2.1
  intro z hz
  simp [dtOff hz, image_eq_zero_of_notMem_tsupport hz, pair_zero hz]

private lemma slices {n} {S : Set (V n)} (hs : IsOpen S) (B : Terminal.Z n → ℝ)
    (p : Terminal.Z n → Prop)
    (hi : IntegrableOn B {z | z.1 0 < 0 ∧ z.2 ∈ S})
    (ha : ∀ᵐ z ∂volume.restrict {z : Terminal.Z n | z.1 0 < 0 ∧ z.2 ∈ S}, p z) :
    let H := fun t => ∫ y in S, B (fun _ => t,y)
    IntegrableOn H (Iio 0) ∧ (∫ t in Iio 0, H t) = ∫ z in {z | z.1 0 < 0 ∧ z.2 ∈ S}, B z ∧
    ∀ᵐ t ∂volume.restrict (Iio (0 : ℝ)), IntegrableOn (fun y => B (fun _ => t,y)) S ∧
      ∀ᵐ y ∂volume.restrict S, p (fun _ => t,y) := by
  intro H
  let e := unpackTime n
  let W := Iio (0 : ℝ) ×ˢ S
  let μ := (volume.restrict (Iio (0 : ℝ))).prod (volume.restrict S)
  have hv : MeasurePreserving e (volume.restrict (e ⁻¹' W)) μ := by
    unfold μ
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (unpack_volume n).restrict_preimage (isOpen_Iio.prod hs).measurableSet
  let F := B ∘ e.symm
  have he : F ∘ e = B := funext fun z => congrArg B (e.symm_apply_apply z)
  have hf : Integrable F μ := (hv.integrable_comp_emb (unpack_embedding n)).mp (he.symm ▸ hi)
  have hq : ∀ᵐ w ∂μ, p (e.symm w) := by
    rw [← hv.map_eq, (unpack_embedding n).ae_map_iff]
    filter_upwards [ha] with z hz
    exact (congrArg p (e.symm_apply_apply z)).symm ▸ hz
  refine ⟨hf.integral_prod_left, ?_, ?_⟩
  · have h := hv.integral_comp (unpack_embedding n) F
    rw [show (fun z => F (e z)) = B from he] at h
    exact (integral_prod F hf).symm.trans h.symm
  · filter_upwards [hf.prod_right_ae, Measure.ae_ae_of_ae_prod hq] with t ht h using ⟨ht,h⟩

theorem chartMajorant : Specs.IndexGeometry.GEO12.ReducedChartMajorant.chartMajorant := by
  intro M g q f hb hg hi a ρ hr hρ hk hs η he hη hl ht P c hp hc E U G u R J φ B H v
  obtain ⟨hf,hrc⟩ := localTest hb a ρ hr hk hs η he hl ht
  have ho := openTarget hb a
  have hu : LocallyLipschitzOn U u := lipGaussian hi a
  have htime : Continuous (fun w : Terminal.Z M.dim => w.1 0) :=
    (continuous_apply _).comp continuous_fst
  have hR : ContinuousOn R U := by
    have hn : (Iio (0 : ℝ)).Nontrivial :=
      ⟨-1,by norm_num,-2,by norm_num,by norm_num⟩
    have h := (ActionMinimum.scalar_smooth hg (convex_Iio _) hn).continuousOn
    have hy : ContinuousOn (fun z : Terminal.Z M.dim => E.symm z.2) U :=
      (continuousOn_extChartAt_symm a).comp continuous_snd.continuousOn (fun _ hz => hz.2)
    have hcomp := h.comp (htime.continuousOn.prodMk hy) (fun _ hz => ⟨hz.1,mem_univ _⟩)
    exact hcomp
  have hd : ContinuousOn (Terminal.dt φ) U := by
    have hy : ContinuousOn (fun z : Terminal.Z M.dim => E.target.indicator (ρ ∘ E.symm) z.2) U :=
      hrc.comp continuous_snd.continuousOn (fun _ hz => hz.2)
    exact (((he.continuous_deriv_one.comp htime).continuousOn).mul hy).congr
      (fun z _ => dtCut η he (E.target.indicator (ρ ∘ E.symm)) z)
  have hB : IntegrableOn B U := integrate (regularField hb hg a) hu hR hf hd hp hc
  refine ⟨hf, ?_, hB, ?_⟩
  · intro z hz
    unfold φ
    rw [indicator_of_mem hz.2]
    exact mul_nonneg (hη _) (hρ _)
  obtain ⟨hH,hEq,hSlices⟩ := slices ho B (DifferentiableAt ℝ u) hB
    (ae_diff (regionOpen hb a) hu)
  refine ⟨hH,hEq,?_⟩
  filter_upwards [hSlices] with t h
  refine ⟨h.1,?_⟩
  filter_upwards [ae_restrict_mem ho.measurableSet, h.2] with y hy hdy
  intro x
  let z : Terminal.Z M.dim := (fun _ => t,y)
  have hw : DifferentiableAt ℝ (v t ∘ E.symm) y :=
    hdy.comp y ((differentiableAt_const (fun _ : Fin 1 => t)).prodMk differentiableAt_id)
  have hpair : SupportDistribution.pairing G u φ z =
      η t * d ρ x (gradient (g t) (v t) x) :=
    spatial hb a (g t) (v t) ρ hr (η t) hy hw
  have hφ : φ z = η t * ρ x := congrArg (η t * ·) (indicator_of_mem hy (ρ ∘ E.symm))
  have hdt : Terminal.dt φ z = deriv η t * ρ x :=
    (dtCut η he (E.target.indicator (ρ ∘ E.symm)) z).trans (congrArg (deriv η t * ·) (indicator_of_mem hy (ρ ∘ E.symm)))
  change B z = J z * _
  unfold B
  rw [hpair, hφ, hdt, show u z = v t x from rfl, show R z = scalar (g t) x from rfl]
  rw [mul_comm _ (J z), ← mul_assoc (-P (v t x))]
end IndexGeometry.GEO12.ReducedChartMajorant
