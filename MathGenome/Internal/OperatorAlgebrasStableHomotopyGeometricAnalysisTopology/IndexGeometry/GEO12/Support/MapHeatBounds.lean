import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalSchauder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC03_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Extrinsic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MapHeatBounds
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC04_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC04_05
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open scoped Manifold ContDiff Topology
open Set MeasureTheory Filter
namespace IndexGeometry.GEO12.MapHeatBounds
open Geometry MapEnergy Variation Bochner.MapFormula
variable {M N : Manifold} (g : RiemannianMetric M) (h : RiemannianMetric N)
  (P : ChartPartition M) {I : Set ℝ} {F : ℝ → M → N}

theorem zero_density (hd : M.dim = 0) (u : M → N) (x : M) :
    energyDensity g h u x = 0 := by
  obtain ⟨b,hb⟩ := frame_exists g x
  have hi : IsEmpty (Fin M.dim) := by rw [hd]; infer_instance
  have he := energy_frame g h u hb
  rw [Finset.sum_of_isEmpty] at he
  linarith

theorem loss_nonneg (u : M → N) : 0 ≤ loss g h P u := by
  apply tsum_nonneg
  intro i
  apply integral_nonneg
  intro z
  exact mul_nonneg (nonneg h _) (Real.sqrt_nonneg _)

theorem reparam (hc : Closed M) (hf : heatFlow g h I F) {r : ℝ → ℝ}
    (hr : ContDiff ℝ ∞ r) (ht : ∀ᶠ s in 𝓝 (0 : ℝ), r s ∈ I) :
    admissible (fun s => F (r s)) := by
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp ht
  refine ⟨U,ho,hz,?_,fun t _ x hx => False.elim (by simp [hc.2] at hx)⟩
  have hd : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ r := contMDiff_iff_contDiff.mpr hr
  have hp : ContMDiff ((𝓘(ℝ,ℝ)).prod M.model) ((𝓘(ℝ,ℝ)).prod M.model) ∞
      (fun z : ℝ × M => (r z.1,z.2)) :=
    (hd.comp contMDiff_fst).prodMk contMDiff_snd
  exact hf.1.comp hp.contMDiffOn fun z hz => ⟨hU hz.1,trivial⟩

theorem energy_cont (hc : Closed M) (hf : heatFlow g h I F) {T : ℝ}
    (hT : 0 < T) (hs : Icc 0 T ⊆ I) :
    ContinuousOn (fun s => E g h P (F s)) (Icc 0 T) := by
  let := hc.1
  let r := fun s : ℝ => T * (Real.sin s + 1) / 2
  have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  have hi (s) : r s ∈ I := by
    apply hs
    unfold r
    constructor
    · exact div_nonneg (mul_nonneg hT.le (by linarith [Real.neg_one_le_sin s])) (by norm_num)
    · nlinarith [Real.sin_le_one s]
  have H : Continuous (fun s => E g h P (F (r s))) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have ha := reparam g h hc hf (r := fun t => r (t+s)) (by fun_prop)
      (Eventually.of_forall fun _ => hi _)
    have hd := (C0404.first M N g h P _ ha).2.continuousAt
    have hw := hd.comp_of_eq (f := fun t => t-s) (x := s)
      (by fun_prop) (sub_self s)
    simpa [Function.comp_def] using hw
  have hw : Continuous (fun t : ℝ => Real.arcsin (2*t/T-1)) := by fun_prop
  apply (H.comp hw).continuousOn.congr
  intro t ht
  have ha : r (Real.arcsin (2*t/T-1)) = t := by
    unfold r
    rw [Real.sin_arcsin (by linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht.1) hT.le])
      (by linarith [(div_le_iff₀ hT).mpr (show 2*t ≤ 2*T by linarith [ht.2])])]
    field_simp
    ring
  simp [ha]

theorem energy_rate (hc : Closed M) (hf : heatFlow g h I F) {t : ℝ} (ht : I ∈ 𝓝 t) :
    HasDerivAt (fun s => E g h P (F s)) (-loss g h P (F t)) t := by
  let := hc.1
  let r : ℝ → ℝ := fun s => s + t
  have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  have hm : I ∈ 𝓝 (r 0) := by simpa [r]
  have ha := reparam g h hc hf hr (hr.continuous.continuousAt hm)
  have he : field (fun s => F (r s)) = tension g h (F (r 0)) := by
    funext x
    rw [← hf.2 _ (mem_of_mem_nhds hm) x]
    have hd := (curve_diff g h hf (mem_of_mem_nhds hm) x).mdifferentiableAt hm
    have hp : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) r 0 :=
      (contMDiff_iff_contDiff.mpr hr).mdifferentiable (by simp) _
    change velocity ((fun s => F s x) ∘ r) univ 0 = _
    unfold velocity
    erw [mfderivWithin_univ, mfderivWithin_of_mem_nhds hm, mfderiv_comp_apply _ hd hp,
      mfderiv_eq_fderiv]
    have hx : fderiv ℝ r 0 1 = 1 := by
      exact ((hasDerivAt_id' (0:ℝ)).add_const t).deriv
    erw [hx]
  have H := (C0404.first M N g h P _ ha).2
  rw [he] at H
  have D := H.scomp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  change HasDerivAt _ ((1 : ℝ) • -loss g h P (F (r 0))) t at D
  rw [show r 0 = t from zero_add t, one_smul] at D
  simpa [Function.comp_def,r] using D

theorem dissipation : dissipationSpec := by
  intro M N hc _ g h P I F hi hz hf T ht hT
  rcases hT.eq_or_lt with he|hp
  · subst T
    simp
  have hs := hi.out hz ht
  have hcont : ContinuousOn (fun s => -E g h P (F s)) (Icc 0 T) :=
    (energy_cont g h P hc hf hp hs).neg
  have hd : ∀ s ∈ Ioo 0 T, HasDerivAt (fun r => -E g h P (F r)) (loss g h P (F s)) s := by
    intro s hS
    have hm := mem_of_superset (Icc_mem_nhds hS.1 hS.2) hs
    have H := (energy_rate g h P hc hf hm).neg
    rw [neg_neg] at H
    exact H
  have hl : IntervalIntegrable (fun s => loss g h P (F s)) volume 0 T := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := fun s => -E g h P (F s))
    · rwa [uIcc_of_le hp.le]
    · rw [min_eq_left hp.le,max_eq_right hp.le]
      exact hd
    · exact fun _ _ => loss_nonneg g h P _
  refine ⟨hl,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.le hcont hd hl]
  ring

open Extrinsic

theorem derivative_zero_dim (hd : M.dim = 0) (hn : Closed N)
    (n : ℕ) (e : N → Ambient n) (he : Continuous e) (k : ℕ) :
    ∃ C : ℝ, ∀ (f : Model M → N) (z : Model M),
      ‖iteratedFDeriv ℝ k (e ∘ f) z‖ ≤ C := by
  let := hn.1
  by_cases hk : k = 0
  · obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn he.continuousOn
    refine ⟨C,fun f z => ?_⟩
    rw [hk,norm_iteratedFDeriv_zero]
    exact hC _ trivial
  have hi : IsEmpty (Fin M.dim) := by rw [hd]; infer_instance
  refine ⟨0,fun f z => ?_⟩
  have hf : e ∘ f = fun _ => e (f z) :=
    funext fun y => congrArg (e ∘ f) (Subsingleton.elim y z)
  rw [hf,iteratedFDeriv_const_of_ne hk]
  simp

theorem energy_le_initial (hc : Closed M) (hn : Closed N) (hi : I.OrdConnected)
    (hz : 0 ∈ I) (hf : heatFlow g h I F) {t : ℝ} (ht : t ∈ I) (ht' : 0 ≤ t) :
    E g h P (F t) ≤ E g h P (F 0) := by
  rw [← (dissipation hc hn g h P I F hi hz hf t ht ht').2]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht' fun _ _ =>
    loss_nonneg g h P _)

open Heat Heat.C03_02
local instance (M : Manifold) : MeasurableSpace M := borel M

theorem kernel_bound (hc : Closed M) {μ : Volume g} {K : ScalarKernel M}
    (hk : Fundamental μ K) {δ : ℝ} (hd : 0 < δ) :
    BddAbove (Set.range (Function.uncurry (K δ))) := by
  let := hc.1
  exact (isCompact_range (hk.1 δ hd)).bddAbove

theorem convolution_bound (hc : Closed M) {μ : Volume g} {K : ScalarKernel M}
    (hk : Fundamental μ K) {δ : ℝ} (hd : 0 < δ)
    {f : M → ℝ} (hf : Continuous f) (hi : Integrable f μ.ν.μ)
    (hp : ∀ y, 0 ≤ f y) (x : M) :
    evolve μ K f δ x ≤ (⨆ z : M × M, K δ z.1 z.2) * ∫ y, f y ∂μ.ν.μ := by
  obtain ⟨ha,he⟩ := (hk.2 f hf).2.2 δ hd x
  rw [he, ← integral_const_mul]
  apply integral_mono ha (hi.const_mul _)
  intro y
  exact mul_le_mul_of_nonneg_right (le_ciSup (f := Function.uncurry (K δ))
    (kernel_bound g hc hk hd) (x,y)) (hp y)


/-- Comparison on a closed slab. Only a left derivative is needed at the final time. -/
theorem compare_slab (hc : Closed M) {T c : ℝ} (hT : 0 < T)
    (f v : ℝ → M → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hi : ∀ x, f 0 x ≤ v 0 x)
    (hs : ScalarSolves g v)
    (hd : ∀ t ∈ Ioc 0 T, ∀ x, ∃ r, HasDerivWithinAt (fun s => f s x) r (Icc 0 T) t ∧
      r - laplacian g (f t) x ≤ c * f t x)
    (hm : ∀ t ∈ Ioc 0 T, ∀ x,
      IsMinOn (fun y => v t y - Real.exp (-c*t) * f t y) univ x →
      Real.exp (-c*t) * laplacian g (f t) x ≤ laplacian g (v t) x)
    (y : M) : f T y ≤ Real.exp (c*T) * v T y := by
  let := hc.1
  let p := fun t : ℝ => Real.exp (-c*t)
  let w := fun z : ℝ × M => v z.1 z.2 - p z.1 * f z.1 z.2
  have hw : ContinuousOn w (Icc 0 T ×ˢ univ) :=
    hv.sub ((show Continuous (fun z : ℝ × M => p z.1) by unfold p; fun_prop).continuousOn.mul hf)
  have h0 (x : M) : 0 ≤ w (0,x) := by simpa [w,p] using sub_nonneg.mpr (hi x)
  suffices 0 ≤ w (T,y) by
    have H := sub_nonneg.mp this
    change p T * f T y ≤ v T y at H
    unfold p at H
    rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at H
    exact H
  by_contra! hy
  let ε := -w (T,y) / (2*T)
  have he : 0 < ε := by exact div_pos (neg_pos.mpr hy) (by positivity)
  let b := fun z : ℝ × M => w z + ε*z.1
  have hb : b (T,y) < 0 := by
    have e : ε * T = -w (T,y) / 2 := by unfold ε; field_simp
    change w (T,y) + ε*T < 0
    linarith
  obtain ⟨⟨t,x⟩,⟨ht,_⟩,hmin⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn
    ⟨(T,y),⟨hT.le,le_rfl⟩,trivial⟩ (show ContinuousOn b _ from
      hw.add (continuous_const.mul continuous_fst).continuousOn)
  have neg : b (t,x) < 0 := lt_of_le_of_lt (hmin (a := (T,y)) ⟨⟨hT.le,le_rfl⟩,trivial⟩) hb
  have ht' : 0 < t := ht.1.lt_of_ne (by
    rintro rfl
    exact neg.not_ge (by simpa [b] using h0 x))
  have ti : t ∈ Ioc 0 T := ⟨ht',ht.2⟩
  have hx := hm t ti x (fun z _ => le_of_add_le_add_right
    (show w (t,x) + ε*t ≤ w (t,z) + ε*t from hmin (a := (t,z)) ⟨ht,trivial⟩))
  obtain ⟨r,hr,hr'⟩ := hd t ti x
  have dp : HasDerivAt p (p t * -c) t := by
    simpa [p] using ((hasDerivAt_id' t).const_mul (-c)).exp
  have db := (((hs t ht').2 x).hasDerivWithinAt.sub
    (dp.hasDerivWithinAt.mul hr)).add ((hasDerivAt_id' t).const_mul ε).hasDerivWithinAt
  have dl := db.mono_of_mem_nhdsWithin (s := Iio t) (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht')]
      with s (hs : s < t) (hs' : 0 < s) using ⟨hs'.le,hs.le.trans ht.2⟩)
  have hn : laplacian g (v t) x - (p t * -c * f t x + p t * r) + ε*1 ≤ 0 := by
    apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Iio t by simp)).mp dl)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht')]
      with s (hs : s < t) (hs' : 0 < s)
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr
      (hmin (a := (s,x)) ⟨⟨hs'.le,hs.le.trans ht.2⟩,trivial⟩)) (sub_nonpos.mpr hs.le)
  change p t * _ ≤ _ at hx
  linarith only [hn,hx,he,mul_le_mul_of_nonneg_left hr' (show 0 ≤ p t from (Real.exp_pos _).le)]


theorem density_cont (hf : heatFlow g h I F) {T : ℝ} (hT : 0 < T) (hs : Icc 0 T ⊆ I) :
    ContinuousOn (fun z : ℝ × M => energyDensity g h (F z.1) z.2) (Icc 0 T ×ˢ univ) := by
  let r := fun s : ℝ => T * (Real.sin s + 1) / 2
  have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  have hi (s) : r s ∈ I := by
    apply hs
    unfold r
    constructor
    · exact div_nonneg (mul_nonneg hT.le (by linarith [Real.neg_one_le_sin s])) (by norm_num)
    · nlinarith [Real.sin_le_one s]
  have hd : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ r := contMDiff_iff_contDiff.mpr hr
  have hp : ContMDiff ((𝓘(ℝ,ℝ)).prod M.model) ((𝓘(ℝ,ℝ)).prod M.model) ∞
      (fun z : ℝ × M => (r z.1,z.2)) :=
    (hd.comp contMDiff_fst).prodMk contMDiff_snd
  have H : Continuous (fun z : ℝ × M => energyDensity g h (F (r z.1)) z.2) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (C0404.density_smooth h g (K := 𝓘(ℝ,ℝ)) (F := fun s => F (r s))
      isOpen_univ (mem_univ z.1) (hf.1.comp hp.contMDiffOn fun w _ => ⟨hi _,trivial⟩)
      z.2).continuousAt
  have hw : Continuous (fun z : ℝ × M => (Real.arcsin (2*z.1/T-1),z.2)) := by fun_prop
  apply (H.comp hw).continuousOn.congr
  rintro ⟨t,x⟩ ⟨ht,_⟩
  have ha : r (Real.arcsin (2*t/T-1)) = t := by
    unfold r
    rw [Real.sin_arcsin (by linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht.1) hT.le])
      (by linarith [(div_le_iff₀ hT).mpr (show 2*t ≤ 2*T by linarith [ht.2])])]
    field_simp
    ring
  simp [ha]

theorem shifted_subsolution {c : ℝ} (hr : ∀ x v, -c * g.g x v v ≤ ricci g x v v)
    (hn : ∀ y v w, rm h y v w w v ≤ 0) (hi : I.OrdConnected) (hf : heatFlow g h I F)
    {a T : ℝ} (ha : a ∈ I) (hb : a + T ∈ I) :
    ∀ t ∈ Ioc 0 T, ∀ x, ∃ r, HasDerivWithinAt
      (fun s => energyDensity g h (F (a+s)) x) r (Icc 0 T) t ∧
      r - laplacian g (energyDensity g h (F (a+t))) x ≤ 2*c * energyDensity g h (F (a+t)) x := by
  intro t ht x
  have hm : MapsTo (fun s => a+s) (Icc 0 T) I :=
    fun s hs => hi.out ha hb ⟨le_add_of_nonneg_right hs.1,add_le_add_right hs.2 _⟩
  obtain ⟨r,hd,he⟩ := Bochner.estimate g h c hr hn I F hi hf (a+t) (hm ⟨ht.1.le,ht.2⟩) x
  refine ⟨r,?_,he⟩
  simpa [Function.comp_def] using hd.scomp t ((hasDerivAt_id' t).const_add a).hasDerivWithinAt hm


open TensorCalculus Transport.Native

private theorem form_cont (B : BilinearField M) (hb : bilinearOn univ B)
    (a : M) {K : Set M} (hs : K ⊆ (extChartAt M.model a).source) :
    ContinuousOn (fun p : M × Model M =>
      B p.1 (liftCoord a p.1 p.2) (liftCoord a p.1 p.2))
      (K ×ˢ Metric.sphere (0 : Model M) 1) := by
  simp only [Extrinsic.expand, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  have hc (k : Fin M.dim) : Continuous (fun p : M × Model M => p.2 k) :=
    (continuous_apply k).comp continuous_snd
  have H := (hb _ (isOpen_extChartAt_source a) (subset_univ _) _ _
    (extend_smooth a (basis a j)) (extend_smooth a (basis a i))).continuousOn
  exact (hc i).continuousOn.mul ((hc j).continuousOn.mul
    (H.comp continuous_fst.continuousOn fun _ hp => hs hp.1))

private theorem local_ricci (a : M) {K : Set M} (hk : IsCompact K)
    (hs : K ⊆ (extChartAt M.model a).source) :
    ∃ C : ℝ, ∀ y ∈ K, ∀ v : Tangent M y, -C * g.g y v v ≤ ricci g y v v := by
  let S := K ×ˢ Metric.sphere (0 : Model M) 1
  let q := fun (B : BilinearField M) (p : M × Model M) =>
    B p.1 (liftCoord a p.1 p.2) (liftCoord a p.1 p.2)
  have hG : bilinearOn univ g.g := fun V ho _ => g.smooth V ho
  have hpos (p : M × Model M) (hp : p ∈ S) : 0 < q g.g p :=
    g.positive _ _ (lift_ne a hs hp)
  have hR := form_cont (ricciForm g) (ricciForm_smooth g) a hs
  obtain ⟨C,hC⟩ := (hk.prod (isCompact_sphere (0 : Model M) 1)).exists_bound_of_continuousOn
    (hR.neg.div (form_cont g.g hG a hs) (fun p hp => (hpos p hp).ne'))
  refine ⟨C,fun y hy v => ?_⟩
  change _ ≤ ricciForm g y v v
  by_cases hv : v = 0
  · simp [hv]
  let z := components a y v
  have hz : liftCoord a y z = v :=
    (isInvertible_mfderiv_extChartAt (hs hy)).inverse_apply_eq.mpr rfl
  have hn : z ≠ 0 := fun e => hv (hz.symm.trans (by rw [e,map_zero]))
  let r := ‖z‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hn)
  have hp : (y,r • z) ∈ S := ⟨hy,by simp [r,norm_smul,hn]⟩
  have hle := (div_le_iff₀ (hpos _ hp)).mp ((le_abs_self _).trans (hC _ hp))
  simp only [Pi.neg_apply,q,map_smul,hz,LinearMap.smul_apply,smul_eq_mul] at hle
  apply le_of_mul_le_mul_left _ (mul_pos hr hr)
  linarith only [hle]

theorem ricci_lower (hc : Closed M) :
    ∃ C : ℝ, ∀ y v, -C * g.g y v v ≤ ricci g y v v := by
  let := hc.1
  choose U hK hU hs using fun a : M =>
    exists_compact_subset (isOpen_extChartAt_source (I := M.model) a) (mem_extChartAt_source a)
  choose C hC using fun a => local_ricci g a (hK a) (hs a)
  obtain ⟨s,hs'⟩ := CompactSpace.elim_nhds_subcover U
    (fun a => mem_interior_iff_mem_nhds.mp (hU a))
  obtain ⟨D,hD⟩ := (s.finite_toSet.image C).bddAbove
  refine ⟨D,fun y v => ?_⟩
  have hy : y ∈ ⋃ a ∈ s, U a := by rw [hs']; trivial
  obtain ⟨a,ha,hya⟩ := mem_iUnion₂.mp hy
  exact (mul_le_mul_of_nonneg_right (neg_le_neg (hD (mem_image_of_mem C ha)))
    (nonneg g v)).trans (hC a y hya v)

open Sobolev.Scale
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

theorem weight_eq (μ : Volume g) (a x : M) (hx : x ∈ (Sobolev.chart a).source) :
    Integration.weight g a x = Sobolev.rho μ.d a x := by
  rw [rho_adapted μ.d a hx, μ.value]
  have he : chartFrame a x = ⇑(adaptedBasis a x) :=
    funext fun i => HeatCoordinateConnection.coord_eq a i x hx
  unfold Integration.weight
  rw [he]
  rfl

theorem integral_eq (hc : Closed M) (μ : Volume g) (f : M → ℝ) (hf : Continuous f) :
    Variation.integral g P f = ∫ x, f x ∂μ.ν.μ := by
  let := hc.1
  let := Spectrum.finiteDensity hc μ.ν
  have hi : Integrable f μ.ν.μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hs := hasSum_integral_iUnion P.borel P.disjoint hi.integrableOn
  rw [P.covers,setIntegral_univ] at hs
  apply HasSum.tsum_eq
  apply HasSum.congr_fun hs
  intro i
  let a := P.center i
  let c := openChart hc a
  let S := c '' P.piece i
  have sub : P.piece i ⊆ c.source := P.subordinate i
  have hS : S ⊆ c.target := image_subset_iff.mpr (sub.trans c.mapsTo)
  have hmem : S = c.target ∩ c.symm ⁻¹' P.piece i := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨c.map_source (sub hx),by simpa [c.left_inv (sub hx)]⟩
    · exact fun hz => ⟨c.symm z,hz.2,c.right_inv hz.1⟩
  have ms : MeasurableSet S := by
    rw [hmem]
    have H := (MeasurableEmbedding.subtype_coe c.open_target.measurableSet).measurableSet_image' ((continuousOn_iff_continuous_restrict.mp c.continuousOn_symm).measurable (P.borel i))
    convert H using 1
    ext z
    exact ⟨fun h => ⟨⟨z,h.1⟩,h.2,rfl⟩,by rintro ⟨y,hy,rfl⟩; exact ⟨y.2,hy⟩⟩
  let r := fun y => ENNReal.ofReal (Sobolev.rho μ.d a (c.symm y))
  have hr : AEMeasurable r (volume.restrict c.target) :=
    (((rho_smooth μ.d a).continuousOn.comp c.continuousOn_symm c.mapsTo_symm).aemeasurable
      c.open_target.measurableSet).ennreal_ofReal
  have hm : Measure.map c (μ.ν.μ.restrict c.source) =
      (volume.restrict c.target).withDensity r := μ.ν.formula a
  have hg : AEMeasurable c (μ.ν.μ.restrict c.source) :=
    c.continuousOn.aemeasurable c.open_source.measurableSet
  let u := S.indicator (f ∘ c.symm)
  have hu : AEStronglyMeasurable u (Measure.map c (μ.ν.μ.restrict c.source)) :=
    (aestronglyMeasurable_indicator_iff ms).mpr ((hf.comp_continuousOn (c.continuousOn_symm.mono hS)).aestronglyMeasurable ms)
  have he : (P.piece i).indicator f =ᵐ[μ.ν.μ.restrict c.source] u ∘ c := by
    filter_upwards [ae_restrict_mem c.open_source.measurableSet] with x hx
    have hxS : c x ∈ S ↔ x ∈ P.piece i := by rw [hmem,mem_inter_iff,mem_preimage,c.left_inv hx]; exact and_iff_right (c.map_source hx)
    by_cases h : x ∈ P.piece i
    · simp [u,h,hxS.mpr h,c.left_inv hx]
    · simp [u,h,mt hxS.mp h]
  symm
  change (∫ x in P.piece i, f x ∂μ.ν.μ) =
    ∫ z in S, f (c.symm z) * Integration.weight g a (c.symm z)
  rw [← integral_indicator (P.borel i), ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := c.source) (fun x hx => indicator_of_notMem (mt (@sub x) hx) f), integral_congr_ae he,Function.comp_def,
    ← integral_map hg hu,hm,integral_withDensity_eq_integral_toReal_smul₀ hr
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← inter_eq_left.mpr hS, ← Measure.restrict_restrict ms, ← integral_indicator ms]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem c.open_target.measurableSet] with z hz
  by_cases h : z ∈ S
  · simp [u,r,h,weight_eq g μ a _ (c.map_target hz),
      ENNReal.toReal_ofReal (rho_pos μ.d a (c.map_target hz)).le,mul_comm]
  · simp [u,h]

theorem comparison : comparisonSpec := by
  intro M N hc hn g h hsec
  let := hc.1
  obtain ⟨c,hr⟩ := ricci_lower g hc
  refine ⟨2*c,fun P I F hi hz hf => ⟨fun hd _ _ => zero_density g h hd _,?_⟩⟩
  intro hd μ
  obtain ⟨hex,hcon⟩ := scalarTheorem hc hd g μ
  refine ⟨hex,fun K hk δ hδ => ⟨kernel_bound g hc hk hδ,?_⟩⟩
  intro t ht hdt x
  let a := t - δ
  have ha0 : 0 ≤ a := sub_nonneg.mpr hdt
  have hat : a + δ = t := sub_add_cancel t δ
  have ha : a ∈ I := hi.out hz ht ⟨ha0,sub_le_self _ hδ.le⟩
  have hb : a + δ ∈ I := hat.symm ▸ ht
  let f := fun s => energyDensity g h (F (a+s))
  let u := energyDensity g h (F a)
  have hu : Continuous u := C0404.energy_continuous h g (flow_slice g h hf ha)
  let v := evolve μ K u
  obtain ⟨hv,hs,_⟩ := hk.2 u hu
  have hcont : ContinuousOn (Function.uncurry f) (Icc 0 δ ×ˢ univ) := by
    have H := density_cont g h hf (hδ.trans_le hdt) (hi.out hz ht)
    apply H.comp (f := fun z : ℝ × M => (a+z.1,z.2)) (by fun_prop)
    exact fun _ hZ => ⟨⟨add_nonneg ha0 hZ.1.1,(add_le_add_right hZ.1.2 a).trans_eq hat⟩,trivial⟩
  have H : f δ x ≤ Real.exp (2*c*δ) * v δ x := by
    refine compare_slab g hc hδ f v hcont (hv.mono fun _ hZ => ⟨hZ.1.1,trivial⟩)
      (fun y => by simp [v,f,evolve,u]) hs (shifted_subsolution g h hr hsec hi hf ha hb) ?_ x
    intro s hS y hm
    have hI : a+s ∈ I := hi.out ha hb ⟨le_add_of_nonneg_right hS.1.le,add_le_add_right hS.2 _⟩
    have hF : ScalarOn M univ (f s) := energy_smooth g h (flow_slice g h hf hI)
    have hV : ScalarOn M univ (v s) := (hs s hS.1).1
    have hP : ScalarOn M univ (fun z => Real.exp (-(2*c)*s) * f s z) :=
      contMDiffOn_const.mul hF
    have tr : TraceFormula g := traceFormula (scalarData hc hd g)
    have Hm := minLaw hc tr _ _ hV hP y hm
    rw [tr _ hP] at Hm
    rw [tr _ hF]
    have e := affineTrace hc g (Real.exp (-(2*c)*s)) 0 hF y
    simp only [sub_zero] at e
    exact e.ge.trans Hm
  have hpos : ∀ y, 0 ≤ u y := fun y => div_nonneg (sq_nonneg _) (by norm_num)
  let := Spectrum.finiteDensity hc μ.ν
  have Hk := convolution_bound g hc hk hδ hu
    (hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)) hpos x
  have hE : (∫ y, u y ∂μ.ν.μ) = E g h P (F a) :=
    (integral_eq g P hc μ u hu).symm.trans (C0404.energy_eq h g P (flow_slice g h hf ha)).symm
  rw [hE] at Hk
  have hp : 0 ≤ ⨆ z : M × M, K δ z.1 z.2 :=
    (((hcon K hk).1.1 δ hδ x).1 x).trans
      (le_ciSup (f := Function.uncurry (K δ)) (kernel_bound g hc hk hδ) (x,x))
  have L := H.trans (mul_le_mul_of_nonneg_left (Hk.trans (mul_le_mul_of_nonneg_left
    (energy_le_initial g h P hc hn hi hz hf ha ha0) hp)) (Real.exp_pos _).le)
  unfold f at L
  rw [hat,← mul_assoc] at L
  exact L


theorem spatial_smooth {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (v : ℝ → X → V) (p : ℝ × X)
    (hv : ContDiffAt ℝ ∞ (Function.uncurry v) p) (k : ℕ) :
    ContDiffAt ℝ ∞ (fun q : ℝ × X => iteratedFDeriv ℝ k (v q.1) q.2) p := by
  induction k with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ X V).symm.contDiff.contDiffAt.comp p hv
  | succ k ih =>
    let w := fun q : ℝ × X => iteratedFDeriv ℝ k (v q.1)
    have hw : ContDiffAt ℝ ∞ (Function.uncurry w) (p,p.2) :=
      ih.comp (p,p.2) (f := fun z : (ℝ × X) × X => (z.1.1,z.2)) (by fun_prop)
    have hd := hw.fderiv (g := Prod.snd) (m := ∞) (by fun_prop) (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => X) V).symm.contDiff.contDiffAt.comp p hd

/-- The terminal norm for slab iteration may depend on the preterminal time. -/
theorem compact_slab (hc : Closed M) (hf : heatFlow g h I F) {T : ℝ}
    (ht : 0 < T) (hs : Icc 0 T ⊆ I)
    {n : ℕ} (e : N → Ambient n) (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e)
    (a : M) {B : Set (Model M)} (hb : IsCompact B)
    (hB : B ⊆ (extChartAt M.model a).target) (k : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ z ∈ B,
      ‖iteratedFDeriv ℝ k (e ∘ F t ∘ (extChartAt M.model a).symm) z‖ ≤ C := by
  let r := fun s : ℝ => T * (Real.sin s + 1) / 2
  let j := fun t : ℝ => Real.arcsin (2*t/T-1)
  have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  have hj : Continuous j := by unfold j; fun_prop
  have hi (s) : r s ∈ I := by
    apply hs
    unfold r
    constructor
    · exact div_nonneg (mul_nonneg ht.le (by linarith [Real.neg_one_le_sin s])) (by norm_num)
    · nlinarith [Real.sin_le_one s]
  let c := (extChartAt M.model a).symm
  let v := fun s => e ∘ F (r s) ∘ c
  have hv (s : ℝ) (z : Model M) (hz : z ∈ B) :
      ContDiffAt ℝ ∞ (Function.uncurry v) (s,z) := by
    have hc' : ContMDiffAt 𝓘(ℝ, Model M) M.model ∞ c z :=
      (contMDiffWithinAt_extChartAt_symm_target a (hB hz)).contMDiffAt
        ((SymbolRules.chartTargetOpen hc a).mem_nhds (hB hz))
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × Model M) 𝓘(ℝ,ℝ) ∞
        (fun p => r p.1) (s,z) := contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × Model M) 𝓘(ℝ,Model M) ∞
        Prod.snd (s,z) := contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
    have H := (hf.1 (r s,c z) ⟨hi s,trivial⟩).comp (s,z)
      (h1.prodMk (hc'.comp (s,z) h2)).contMDiffWithinAt
      (show MapsTo (fun q : ℝ × Model M => (r q.1,c q.2)) univ (I ×ˢ univ) from fun _ _ => ⟨hi _,trivial⟩)
    exact contMDiffAt_iff_contDiffAt.mp ((he _).comp (s,z) (H.contMDiffAt univ_mem))
  have hcont : ContinuousOn (fun q : ℝ × Model M => iteratedFDeriv ℝ k (v q.1) q.2)
      ((j '' Icc 0 T) ×ˢ B) :=
    fun q hq => (spatial_smooth v q (hv _ _ hq.2) k).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_Icc.image hj).prod hb).exists_bound_of_continuousOn hcont
  refine ⟨C,fun t h z hz => ?_⟩
  have ha : r (j t) = t := by
    unfold r j
    rw [Real.sin_arcsin (by linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.1) ht.le])
      (by linarith [(div_le_iff₀ ht).mpr (show 2*t ≤ 2*T by linarith [h.2])])]
    field_simp
    ring
  have H := hC (j t,z) ⟨mem_image_of_mem j h,hz⟩
  unfold v at H
  rw [ha] at H
  exact H

/-- Convert polynomial interpolation costs into the small coefficient required
by the nested cylinder iteration. The exponent is independent of C. -/
theorem absorption_step (m n : ℕ) (C : ℝ) (hC : 0 < C) :
    let k := m + (m+1)*n
    ∃ A : ℝ, 0 ≤ A ∧ ∀ d X Y : ℝ, 0 < d → d ≤ 1 → 0 ≤ Y →
      (∀ ε ∈ Ioc (0 : ℝ) d, X ≤ C/d^m * (1 + Y*ε + 1/ε^n)) →
      X ≤ Y/(2 * 2^k) + A/d^k := by
  intro k
  let L := 1 + C * (2 * 2^k)
  have hL : 0 < L := by unfold L; positivity
  have h1 : 1 ≤ L := by unfold L; exact le_add_of_nonneg_right (by positivity)
  refine ⟨C * (1 + L^n), by positivity, ?_⟩
  intro d X Y hd hd1 hY h
  let ε := d^(m+1)/L
  have he : ε ∈ Ioc (0:ℝ) d := by
    refine ⟨by unfold ε; positivity, (div_le_iff₀ hL).mpr ?_⟩
    exact (pow_le_of_le_one hd.le hd1 (Nat.succ_ne_zero m)).trans (le_mul_of_one_le_right hd.le h1)
  apply (h ε he).trans
  have hs : C/d^m * (Y*ε) ≤ Y/(2 * 2^k) := by
    unfold ε
    rw [pow_succ]
    field_simp
    have h2 : C * (2 * 2^k) * d ≤ L :=
      (mul_le_of_le_one_right (by positivity) hd1).trans (le_add_of_nonneg_left zero_le_one)
    linarith only [mul_le_mul_of_nonneg_left h2 hY]
  have hb : C/d^m ≤ C/d^k :=
    div_le_div_of_nonneg_left hC.le (by positivity)
      (pow_le_pow_of_le_one hd.le hd1 (Nat.le_add_right _ _))
  have heq : C/d^m * (1/ε^n) = C * L^n / d^k := by
    unfold ε k
    rw [div_pow,pow_add d m ((m+1)*n),pow_mul]
    field_simp
  linarith only [hs,hb,heq,show C*(1+L^n)/d^k = C/d^k + C*L^n/d^k by ring]

theorem absorb_slabs (m n : ℕ) {a b C : ℝ} (hab : a < b) (hlen : b-a ≤ 1) (hC : 0 < C) :
    ∃ D : ℝ, ∀ u : ℝ → ℝ, (∀ t ∈ Ico a b, 0 ≤ u t) →
    (∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico a b, u t ≤ B) →
    (∀ t ∈ Ico a b, ∀ s ∈ Ioo t b, ∀ ε ∈ Ioc (0 : ℝ) (s-t),
      u t ≤ C/(s-t)^m * (1 + u s*ε + 1/ε^n)) → u a ≤ D := by
  obtain ⟨A,hA,H⟩ := absorption_step m n C hC
  let k := m + (m+1)*n
  refine ⟨2 * 2^k * A / (b-a)^k,?_⟩
  rintro u hu ⟨B,hB,hb⟩ hs
  refine Localization.nested_estimate u k hab hA hB hb ?_
  intro t ht s hS
  exact H (s-t) (u t) (u s) (sub_pos.mpr hS.1) (by linarith [ht.1,hS.2])
    (hu s ⟨ht.1.trans hS.1.le,hS.2⟩) (hs t ht s hS)


open Localization Flat Parabolic.Systems
open scoped ENNReal

/-- Interior estimate for semilinear systems whose forcing is Lipschitz
in the first jets on the bounded range in question. The a priori bound B
is allowed to vary from slab to slab. -/
theorem semilinear_interior (M : Manifold) (m : ℕ) {α l L H S J a b : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hl : 0 < l) (hlL : l ≤ L) (hH : 0 ≤ H)
    (hS : 0 ≤ S) (hJ : 0 ≤ J) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    ∃ D : ℝ, ∀ (x : Model M) (T : ℝ) (A : Coeff M ℝ m) (v f : Unknown M ℝ m),
    let U := fun s => Metric.ball x s
    let I := fun s => Icc (T-s) T
    bounds (U b) (I b) 0 α l L H A →
    solves (M := M) (U b) (I b) A v f →
    (∃ B : ℝ, 0 ≤ B ∧ ∀ i, controlled (M := M) (U b) (I b) 2 α B (v i)) →
    (∀ i p, p ∈ U b ×ˢ I b → ‖v i p‖ ≤ S) →
    (∀ r s R : ℝ, a ≤ r → r ≤ s → s ≤ b → 0 ≤ R →
      (∀ i, BoundOn M (U r ×ˢ I s) α R (v i) ∧
        ∀ j, BoundOn M (U r ×ˢ I s) α R (firstEntry M (v i) j)) →
      ∀ i, controlled (M := M) (U r) (I s) 0 α (J*(1+R)) (f i)) →
    ∀ i, controlled (M := M) (U a) (I a) 2 α D (v i) := by
  obtain ⟨C,k,hC,Hc⟩ := local_schauder M ℝ m 0 α l L H 1 hα hα' hl hlL hH zero_lt_one
  obtain ⟨n,Hn⟩ := polynomial_lower (M := M) (K := ℝ) hα hα'
  let W := 1 + J + S + J*(4*S*2^n)
  have hw : 0 < W := by unfold W; positivity
  obtain ⟨D,Hd⟩ := absorb_slabs k n hab (by linarith) (show 0 < C*2^k*W by positivity)
  refine ⟨D,?_⟩
  rintro x T A v f U I hA he ⟨B,hB,hv⟩ hs hF i
  let u := fun s => ⨆ j, (localNorm (M := M) (U s) (I s) 2 α (v j)).toReal
  have ui (s : ℝ) (j) : (localNorm (M := M) (U s) (I s) 2 α (v j)).toReal ≤ u s :=
    le_ciSup (f := fun j => (localNorm (M := M) (U s) (I s) 2 α (v j)).toReal) (Set.finite_range _).bddAbove j
  have hu (s : ℝ) : 0 ≤ u s := ENNReal.toReal_nonneg.trans (ui s i)
  have us {s : ℝ} (h : s ∈ Ico a b) (j) :
      controlled (M := M) (U s) (I s) 2 α B (v j) :=
    controlled_restrict Metric.isOpen_ball.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn
      (uniqueDiffOn_Icc (by linarith)) (uniqueDiffOn_Icc (by linarith [h.1]))
      (Metric.ball_subset_ball h.2.le) (Icc_subset_Icc_left (by linarith [h.2])) (hv j)
      (fun _ _ => rfl)
  have hfin (s : ℝ) (h : s ∈ Ico a b) (j) :=
    ((us h j).2.trans_lt ENNReal.ofReal_lt_top).ne
  have ub (s : ℝ) (h : s ∈ Ico a b) : u s ≤ B := by
    letI : Nonempty (Fin m) := ⟨i⟩
    exact ciSup_le fun j => (ENNReal.le_ofReal_iff_toReal_le (hfin s h j) hB).mp (us h j).2
  have haa : a ∈ Ico a b := ⟨le_rfl,hab⟩
  have huD : u a ≤ D := by
    refine Hd u (fun s _ => hu s) ⟨B,hB,ub⟩ ?_
    intro t ht s hst ε hε
    have hsb : s ∈ Ico a b := ⟨ht.1.trans hst.1.le,hst.2⟩
    let d := (s-t)/2
    let r := t+d
    have hd : d ∈ Ioc (0:ℝ) 1 := by unfold d; constructor <;> linarith [hst.1,ht.1,hst.2]
    have hr : r < s := by unfold r d; linarith [hst.1]
    have hr' : a ≤ r := ht.1.trans (le_add_of_nonneg_right hd.1.le)
    have hε' : ε/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos hε.1,by linarith [hε.2,ht.1,hst.2]⟩
    have hT : T-s < T := by linarith [hsb.1]
    have hsub : U r ⊆ U b := Metric.ball_subset_ball (hr.le.trans hst.2.le)
    have htime : I s ⊆ I b := Icc_subset_Icc_left (by linarith [hst.2])
    have hub (j) : controlled (M := M) (U s) (I s) 2 α (u s) (v j) :=
      ⟨(us hsb j).1,(ENNReal.le_ofReal_iff_toReal_le (hfin s hsb j) (hu s)).mpr (ui s j)⟩
    have hsup (j) (p) (hp : p ∈ U s ×ˢ I s) :=
      hs j p (prod_mono (Metric.ball_subset_ball hst.2.le) htime hp)
    let R := 2*u s*(ε/2) + 4*S/(ε/2)^n
    have hR : 0 ≤ R := by have := hu s; have := hε.1; unfold R; positivity
    have hforce := hF r s R hr' hr.le hst.2.le hR (fun j =>
      Hn _ hε' Metric.isOpen_ball (convex_ball _ _) (hu s) hS hT (hub j) (hsup j)
        (fun y hy z hz => by
          have hy' := Metric.mem_ball.mp hy
          have hz' := Metric.mem_closedBall.mp hz
          apply Metric.mem_ball.mpr
          unfold r d at hy'
          linarith [dist_triangle z y x,hε.2]))
    have ut := uniqueDiffOn_Icc hT
    have ut' : UniqueDiffOn ℝ (I b) := uniqueDiffOn_Icc (by linarith)
    have hA' := bounds_restrict Metric.isOpen_ball.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn
      ut' ut hsub htime hA
    have he' := solves_restrict ut hsub htime (fun j => (hv j).1) he
    have hne : T-t ≠ T-s := by linarith [hst.1]
    have H' := Hc x t r (T-s) T (T-t) d (ha.trans_le ht.1) hd le_rfl
      (by linarith [hst.1]) (by linarith [ht.1]) (by linarith [hst.2])
      (Or.inr (by nlinarith [hd.1,hd.2,show 2*d = s-t by unfold d; ring]))
      A hA' v f he' (J*(1+R)) S 0 (mul_nonneg hJ (by linarith)) hS le_rfl hforce
      (fun j => by
        have h := controlled_restrict Metric.isOpen_ball.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn
          ut' ut hsub htime (hv j) (w := v j) (fun _ _ => rfl)
        exact ⟨h.1,h.2.trans_lt ENNReal.ofReal_lt_top, iSup_le fun p => iSup_le fun hp =>
          ENNReal.ofReal_le_ofReal (hs j p (prod_mono hsub htime hp))⟩)
      (fun h => (hne h).elim)
    simp only [if_neg hne,add_zero] at H'
    letI : Nonempty (Fin m) := ⟨i⟩
    unfold u
    apply ciSup_le
    intro j
    have hd0 := hd.1
    have hp : 0 ≤ C * (d⁻¹)^k * (J*(1+R)+S) := by positivity
    apply ((ENNReal.le_ofReal_iff_toReal_le (hfin t ht j) hp).mp (H' j).2).trans
    rw [show C * (d⁻¹)^k = C*2^k/(s-t)^k by unfold d; rw [inv_div,div_pow,mul_div_assoc],
      show C*2^k*W/(s-t)^k = C*2^k/(s-t)^k * W by ring, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by have := sub_pos.mpr hst.1; positivity)
    have h1 : J + S ≤ W := by unfold W; linarith [show 0 ≤ J*(4*S*2^n) by positivity]
    have h2 : J ≤ W := by linarith
    have h3 : J*(4*S*2^n) ≤ W := by unfold W; linarith
    have h4 : R = u s*ε + (4*S*2^n)*(1/ε^n) := by
      unfold R
      rw [div_pow,div_div_eq_mul_div]
      ring
    rw [h4]
    have := hε.1
    linarith only [h1, mul_le_mul_of_nonneg_right h2 (mul_nonneg (hu s) hε.1.le),
      mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1/ε^n by positivity)]
  exact ⟨(us haa i).1,(ENNReal.le_ofReal_iff_toReal_le (hfin a haa i)
    ((hu a).trans huD)).mpr ((ui a i).trans huD)⟩

/-- Higher order iteration on concentric cylinders with a common end time.
The forcing may cost one derivative. Each estimate is uniform in the family. -/
theorem bootstrap (M : Manifold) {m : ℕ} {α l L b : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hl : 0 < l) (hlL : l ≤ L) (hb : b ≤ 1)
    (x : Model M) (times : Set ℝ) (A : Coeff M ℝ m) (v f : Unknown M ℝ m) :
    let U := fun s => Metric.ball x s
    let I := fun T s => Icc (T-s) T
    (∀ k : ℕ, ∃ H : ℝ, 0 ≤ H ∧ ∀ T ∈ times, ∀ r ∈ Ioo 0 b,
      bounds (U r) (I T r) k α l L H A) →
    (∀ T ∈ times, ∀ r ∈ Ioo 0 b, solves (M := M) (U r) (I T r) A v f) →
    (∀ r ∈ Ioo 0 b, ∃ B : ℝ, 0 ≤ B ∧ ∀ T ∈ times, ∀ i,
      controlled (M := M) (U r) (I T r) 2 α B (v i)) →
    (∀ (k : ℕ) (r : ℝ), r ∈ Ioo 0 b → ∀ B : ℝ, 0 ≤ B →
      ∃ F : ℝ, 0 ≤ F ∧ ∀ T ∈ times,
      (∀ i, controlled (M := M) (U r) (I T r) (k+2) α B (v i)) →
      ∀ i, controlled (M := M) (U r) (I T r) (k+1) α F (f i)) →
    ∀ k : ℕ, ∀ r ∈ Ioo 0 b, ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ times, ∀ i,
      controlled (M := M) (U r) (I T r) (k+2) α C (v i) := by
  intro U I hA hsolve hbase hforce k
  induction k with
  | zero => exact hbase
  | succ k ih =>
    intro r hr
    let R := (r+b)/2
    have hs : R ∈ Ioo 0 b := by unfold R; constructor <;> linarith [hr.1,hr.2]
    let d := R-r
    have hd : d ∈ Ioc (0:ℝ) 1 := by unfold d R; constructor <;> linarith [hr.1,hr.2]
    obtain ⟨H,hH,hA'⟩ := hA (k+1)
    obtain ⟨C,n,hC,hc⟩ := local_schauder M ℝ m (k+1) α l L H 1 hα hα' hl hlL hH zero_lt_one
    obtain ⟨B,hB,hv⟩ := ih R hs
    obtain ⟨F,hF,hf⟩ := hforce k R hs B hB
    obtain ⟨S,hS,hsup⟩ := hbase R hs
    have hd' := hd.1
    refine ⟨C * (d⁻¹)^n * (F+S),by positivity,?_⟩
    intro T hT i
    have hne : T-r ≠ T-R := by unfold d at hd'; linarith
    have hposs : ∀ j, supCost (M := M) (U R ×ˢ I T R) (v j) ≤ ENNReal.ofReal S := by
      intro j
      have h := jet_summand (M := M) (i := 0) (j := 0) (k := 2) (D := U R)
        (I := I T R) (v := v j) (α := α) (by decide)
      have ht := h.trans (hsup T hT j).2
      have h0 := le_self_add.trans (le_self_add.trans ht)
      simpa only [Parabolic.Systems.mixed,supCost,iteratedFDerivWithin_zero_eq_comp,
        Function.comp_apply,LinearIsometryEquiv.norm_map] using h0
    have H' := hc x r R (T-R) T (T-r) d hr.1 hd (by unfold d; linarith)
      (by unfold d at hd'; linarith) (by linarith [hr.1]) (by linarith [hs.2])
      (Or.inr (by nlinarith [hd.2,show d = R-r from rfl]))
      A (hA' T hT R hs) v f (hsolve T hT R hs) F S 0 hF hS le_rfl
      (hf T hT (hv T hT)) (fun j =>
        ⟨(hsup T hT j).1,(hsup T hT j).2.trans_lt ENNReal.ofReal_lt_top,hposs j⟩)
      (fun h => (hne h).elim) i
    simpa only [if_neg hne,add_zero] using H'


/-- Cases not requiring a uniform estimate as the terminal time varies. -/
theorem derivative_cases (hc : Closed M) (hn : Closed N) (hi : I.OrdConnected)
    (hz : 0 ∈ I) (hf : heatFlow g h I F) {n : ℕ} (e : N → Ambient n)
    (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e) {δ : ℝ} (hδ : 0 < δ)
    (a : M) {B : Set (Model M)} (hb : IsCompact B) (hB : B ⊆ (extChartAt M.model a).target)
    (k : ℕ) (cases : M.dim = 0 ∨ k = 0 ∨ ∃ T, IsGreatest I T) :
    ∃ C : ℝ, ∀ t ∈ I, 2 * δ ≤ t → ∀ z ∈ B,
      ‖iteratedFDeriv ℝ k (e ∘ F t ∘ (extChartAt M.model a).symm) z‖ ≤ C := by
  rcases cases with hd|hk|⟨T,hT⟩
  · obtain ⟨C,hC⟩ := derivative_zero_dim hd hn n e he.continuous k
    exact ⟨C,fun t _ _ z _ => hC (F t ∘ (extChartAt M.model a).symm) z⟩
  · let := hn.1
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn he.continuous.continuousOn
    refine ⟨C,fun t _ _ z _ => ?_⟩
    rw [hk,norm_iteratedFDeriv_zero]
    exact hC _ trivial
  · by_cases hp : 0 < T
    · obtain ⟨C,hC⟩ := compact_slab g h hc hf hp (hi.out hz hT.1) e he a hb hB k
      exact ⟨C,fun t ht hdt => hC t ⟨by linarith,hT.2 ht⟩⟩
    · exact ⟨0,fun t ht hdt => False.elim (by linarith [hT.2 ht])⟩

section VolumeConstruction

theorem chartPartition_exists (hc : Closed M) : Nonempty (ChartPartition M) := by
  classical
  let := hc.1
  let U := fun a : M => (extChartAt M.model a).source
  obtain ⟨s,hs⟩ := CompactSpace.elim_nhds_subcover U fun a =>
    (isOpen_extChartAt_source a).mem_nhds (mem_extChartAt_source a)
  obtain ⟨j,hj⟩ := Countable.exists_injective_nat ↥s
  let e := (Equiv.ofInjective j hj).symm
  let c := fun i : Set.range j => (e i).val
  let V := fun i => U (c i)
  have hm (i) : MeasurableSet (V i) := (isOpen_extChartAt_source (I := M.model) (c i)).measurableSet
  have hd (i) : MeasurableSet (disjointed V i) := by
    rw [disjointed_eq_inter_compl]
    exact (hm i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hm j).compl)
  refine ⟨⟨Set.range j,c,disjointed V,hd,disjointed_subset V,disjoint_disjointed V,?_⟩⟩
  rw [iUnion_disjointed]
  apply eq_univ_of_forall
  intro x
  obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (show x ∈ ⋃ a ∈ s, U a by rw [hs]; trivial)
  obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
  exact mem_iUnion.mpr ⟨i,by simpa [V,c,hi] using hx⟩

def metricDensity : PositiveDensity M where
  value := volumeDensity g
  positive x b := Real.sqrt_pos.mpr (gramPositive g x b).det_pos
  change x b c := by
    have he (e : Frame M x) : LinearMap.BilinForm.toMatrix e (g.g x) = gram g x e := by
      ext i j
      exact LinearMap.BilinForm.toMatrix_apply e (g.g x) i j
    have h : (b.toMatrix c).transpose * gram g x b * b.toMatrix c = gram g x c :=
      by simpa only [he] using LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c (g.g x)
    unfold volumeDensity
    rw [← h,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
      mul_right_comm,Real.sqrt_mul (mul_self_nonneg _),Real.sqrt_mul_self_eq_abs]
  smooth U ho b hb := by
    intro x hx
    have hd := smooth_det (x := x) (fun y => gram g y (b y)) (fun i j =>
      (g.smooth U ho _ _ (hb i) (hb j)).contMDiffAt (ho.mem_nhds hx))
    exact ((contMDiffAt_iff_contDiffAt.mpr
      (Real.contDiffAt_sqrt (n := ∞) (gramPositive g x (b x)).det_pos.ne')).comp x hd).contMDiffWithinAt


variable (hc : Closed M) (d : PositiveDensity M)

private theorem image_meas {a : M} {S : Set M} (hm : MeasurableSet S)
    (hs : S ⊆ (openChart hc a).source) : MeasurableSet (openChart hc a '' S) := by
  let c := openChart hc a
  have H := (MeasurableEmbedding.subtype_coe c.open_target.measurableSet).measurableSet_image'
    ((continuousOn_iff_continuous_restrict.mp c.continuousOn_symm).measurable hm)
  convert H using 1
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨c x,c.map_source (hs hx)⟩,?_,rfl⟩
    change c.symm (c x) ∈ S
    rwa [c.left_inv (hs hx)]
  · rintro ⟨y,hy,rfl⟩
    exact ⟨c.symm y,hy,c.right_inv y.2⟩

def chartMass (a : M) (S : Set M) :=
  ∫⁻ y in openChart hc a '' S, ENNReal.ofReal (Sobolev.rho d a ((openChart hc a).symm y))

theorem chartMass_eq {a b : M} {S : Set M} (hm : MeasurableSet S)
    (ha : S ⊆ (openChart hc a).source) (hb : S ⊆ (openChart hc b).source) :
    chartMass hc d a S = chartMass hc d b S := by
  let A := openChart hc a
  let B := openChart hc b
  let f := A ∘ B.symm
  let L := fun z => tangentCoordChange M.model b a (B.symm z)
  have hd : ∀ z ∈ B '' S, HasFDerivWithinAt f (L z) (B '' S) z := by
    rintro _ ⟨x,hx,rfl⟩
    unfold L
    rw [B.left_inv (hb hx)]
    exact (hasFDerivWithinAt_tangentCoordChange (I := M.model) (x := b) (y := a)
      (z := x) ⟨hb hx,ha hx⟩).mono (image_subset_iff.mpr fun w hw =>
        extChartAt_target_subset_range b (B.map_source (hb hw)))
  have hin : InjOn f (B '' S) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    simp only [f,Function.comp_apply,B.left_inv (hb hx),B.left_inv (hb hy)] at h
    exact congrArg B (A.injOn (ha hx) (ha hy) h)
  have eq : f '' (B '' S) = A '' S := by
    rw [image_image]
    exact image_congr fun x hx => congrArg A (B.left_inv (hb hx))
  unfold chartMass
  rw [← eq,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (image_meas hc hm hb) hd hin]
  apply setLIntegral_congr_fun (image_meas hc hm hb)
  rintro _ ⟨x,hx,rfl⟩
  simp only [L,f,A,B,Function.comp_apply,(openChart hc b).left_inv (hb hx),(openChart hc a).left_inv (ha hx),
    rho_change d (ha hx) (hb hx),ENNReal.ofReal_mul (rho_pos d a (ha hx)).le,mul_comm]


def pieceMeasure (a : M) (S : Set M) : Measure M :=
  let c := openChart hc a
  Measure.map c.symm ((volume.restrict (c '' S)).withDensity
    (fun z => ENNReal.ofReal (Sobolev.rho d a (c.symm z))))

theorem pieceMeasure_apply {a : M} {S U : Set M} (hm : MeasurableSet S)
    (hs : S ⊆ (openChart hc a).source) (hu : MeasurableSet U) :
    pieceMeasure hc d a S U = chartMass hc d a (U ∩ S) := by
  let c := openChart hc a
  have ht : c '' S ⊆ c.target := image_subset_iff.mpr (hs.trans c.mapsTo)
  have he : c.symm ⁻¹' U ∩ c '' S = c '' (U ∩ S) := by
    ext z
    constructor
    · rintro ⟨hz,x,hx,rfl⟩
      change c.symm (c x) ∈ U at hz
      rw [c.left_inv (hs hx)] at hz
      exact ⟨x,⟨hz,hx⟩,rfl⟩
    · rintro ⟨x,⟨h,hx⟩,rfl⟩
      exact ⟨show c.symm (c x) ∈ U by rwa [c.left_inv (hs hx)],x,hx,rfl⟩
  let r := fun z => ENNReal.ofReal (Sobolev.rho d a (c.symm z))
  have hme := image_meas hc hm hs
  have H : AEMeasurable c.symm ((volume.restrict (c '' S)).withDensity r) :=
    ((c.continuousOn_symm.mono ht).aemeasurable hme).mono_ac
      (withDensity_absolutelyContinuous _ _)
  unfold pieceMeasure
  rw [Measure.map_apply_of_aemeasurable H hu, withDensity_apply' _ _,
    Measure.restrict_restrict' hme,he]
  rfl

def patched : Measure M :=
  Measure.sum fun i => pieceMeasure hc d (P.center i) (P.piece i)

theorem patched_apply {a : M} {U : Set M} (hu : MeasurableSet U)
    (ha : U ⊆ (openChart hc a).source) :
    patched P hc d U = chartMass hc d a U := by
  let c := openChart hc a
  let S := fun i => c '' (U ∩ P.piece i)
  have hm (i) : MeasurableSet (S i) :=
    image_meas hc (hu.inter (P.borel i)) (inter_subset_left.trans ha)
  have hdis : Pairwise (Function.onFun Disjoint S) := by
    intro i j hn
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    have he := c.injOn (ha hy.1) (ha hx.1) e
    subst y
    exact disjoint_left.mp (P.disjoint hn) hx.2 hy.2
  have he : c '' U = ⋃ i, S i := by
    unfold S
    rw [← image_iUnion,← inter_iUnion,P.covers,inter_univ]
  unfold patched chartMass
  rw [Measure.sum_apply _ hu,he,lintegral_iUnion hm hdis]
  apply tsum_congr
  intro i
  have h : P.piece i ⊆ (openChart hc (P.center i)).source := P.subordinate i
  rw [pieceMeasure_apply hc d (P.borel i) h hu]
  exact chartMass_eq hc d (hu.inter (P.borel i)) (inter_subset_right.trans h)
    (inter_subset_left.trans ha)

def densityMeasure : Sobolev.DensityMeasure d where
  μ := patched P hc d
  formula a := by
    let c := openChart hc a
    ext U hu
    have hm : MeasurableSet (c ⁻¹' U ∩ c.source) := by
      have hh := (MeasurableEmbedding.subtype_coe c.open_source.measurableSet).measurableSet_image'
        ((continuousOn_iff_continuous_domRestrict.mp c.continuousOn).measurable hu)
      convert hh using 1
      ext x
      exact ⟨fun h => ⟨⟨x,h.2⟩,h.1,rfl⟩,by rintro ⟨y,hy,rfl⟩; exact ⟨hy,y.2⟩⟩
    have H : AEMeasurable c ((patched P hc d).restrict c.source) :=
      c.continuousOn.aemeasurable c.open_source.measurableSet
    change (Measure.map c ((patched P hc d).restrict c.source)) U =
      ((volume.restrict c.target).withDensity fun y => ENNReal.ofReal (Sobolev.rho d a (c.symm y))) U
    rw [Measure.map_apply_of_aemeasurable H hu, Measure.restrict_apply' c.open_source.measurableSet,
      patched_apply P hc d hm inter_subset_right,withDensity_apply _ hu,Measure.restrict_restrict hu]
    unfold chartMass
    have he : c '' (c ⁻¹' U ∩ c.source) = U ∩ c.target := by
      rw [image_preimage_inter,c.image_source_eq_target]
    rw [he]


def riemannianVolume : Volume g where
  d := metricDensity g
  value := rfl
  ν := densityMeasure P hc (metricDensity g)

end VolumeConstruction

theorem uniform_energy (hc : Closed M) (hn : Closed N)
    (hs : ∀ y v w, rm h y v w w v ≤ 0) (hi : I.OrdConnected) (hz : 0 ∈ I)
    (hf : heatFlow g h I F) {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ I, δ ≤ t → ∀ x, energyDensity g h (F t) x ≤ B := by
  by_cases hm : M.dim = 0
  · exact ⟨0,le_rfl,fun t _ _ x => (zero_density g h hm (F t) x).le⟩
  obtain ⟨Q⟩ := chartPartition_exists hc
  obtain ⟨C,hC⟩ := comparison hc hn g h hs
  let μ := riemannianVolume g Q hc
  obtain ⟨⟨K,hK⟩,H⟩ := (hC Q I F hi hz hf).2 (by omega) μ
  let R := Real.exp (C * δ) * (⨆ z : M × M, K δ z.1 z.2) * E g h Q (F 0)
  exact ⟨max 0 R,le_max_left _ _,fun t ht hdt x =>
    ((H K hK δ hd).2 t ht hdt x).trans (le_max_right _ _)⟩


section FirstOrder
variable {n : ℕ} {e : N → Ambient n}

/-- Compactness controls the norm of the differential even when e is not an immersion. -/
theorem test_bound (hn : Closed N) (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y v, ‖mvfderiv N.model e y v‖ ≤ D * lengthG h y v := by
  let := hn.1
  choose U hK hU hs using fun a : N =>
    exists_compact_subset (isOpen_extChartAt_source (I := N.model) a) (mem_extChartAt_source a)
  have pos (a) (p : N × Model N) (hp : p ∈ U a ×ˢ Metric.sphere (0 : Model N) 1) :
      0 < given a h p := Real.sqrt_pos.mpr (h.positive _ _ (lift_ne a (hs a) hp))
  choose C hC using fun a => ((hK a).prod (isCompact_sphere (0 : Model N) 1)).exists_bound_of_continuousOn
    ((continuousInduced a he (hs a)).div (continuousGiven a h (hs a))
      (fun p hp => (pos a p hp).ne'))
  obtain ⟨s,hcov⟩ := CompactSpace.elim_nhds_subcover U fun a =>
    mem_interior_iff_mem_nhds.mp (hU a)
  obtain ⟨D,hD⟩ := (s.finite_toSet.image C).bddAbove
  refine ⟨max 0 D,le_max_left _ _,fun y v => ?_⟩
  by_cases hv : v = 0
  · simp [hv,lengthG]
  obtain ⟨a,ha,hy⟩ := mem_iUnion₂.mp (show y ∈ ⋃ a ∈ s, U a by rw [hcov]; trivial)
  let z := components a y v
  have hz : liftCoord a y z = v :=
    (isInvertible_mfderiv_extChartAt (hs a hy)).inverse_apply_eq.mpr rfl
  have hne : z ≠ 0 := fun h0 => hv (hz.symm.trans (by rw [h0,map_zero]))
  let r := ‖z‖⁻¹
  have hp : (y,r • z) ∈ U a ×ˢ Metric.sphere (0 : Model N) 1 :=
    ⟨hy,by simp [norm_smul,r,hne]⟩
  have hb := (div_le_iff₀ (pos a _ hp)).mp (((le_abs_self _).trans (hC a _ hp)).trans
    ((hD (mem_image_of_mem C ha)).trans (le_max_right 0 D)))
  simp only [Extrinsic.induced,given,map_smul,hz,norm_smul,lengthG_smul] at hb
  rw [mul_left_comm (max 0 D)] at hb
  exact le_of_mul_le_mul_left hb (norm_pos_iff.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hne)))

theorem chart_first (hc : Closed M) (a : M) {z : Model M}
    (hz : z ∈ (extChartAt M.model a).target) {u : M → N}
    (hu : Smooth M N u) (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e) (v : Model M) :
    let c := (extChartAt M.model a).symm
    fderiv ℝ (e ∘ u ∘ c) z v =
      mvfderiv N.model e (u (c z)) (differential u (c z) (liftCoord a (c z) v)) := by
  intro c
  have ht := (openTarget hc a).mem_nhds hz
  have hd : MDifferentiableAt 𝓘(ℝ,Model M) M.model c z :=
    ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) a hz).contMDiffAt ht).mdifferentiableAt
      (by simp)
  have hc' : liftCoord a (c z) = mfderiv 𝓘(ℝ,Model M) M.model c z := by
    unfold liftCoord
    erw [ContinuousLinearMap.inverse_eq (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hz)
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hz),
      mfderivWithin_of_mem_nhds (mem_of_superset ht (extChartAt_target_subset_range a))]
  have du := (hu (c z)).mdifferentiableAt (by simp)
  have H := mvfderiv_comp_apply z ((he (u (c z))).mdifferentiableAt (by simp)) (du.comp z hd) v
  erw [mvfderiv_eq_fderiv, mfderiv_comp_apply z du hd, ← hc'] at H
  exact H

theorem test_direction_bound {u : M → N} {x : M} {D R : ℝ}
    (hD : 0 ≤ D) (hd : ∀ y v, ‖mvfderiv N.model e y v‖ ≤ D * lengthG h y v)
    (hr : energyDensity g h u x ≤ R) (v : Tangent M x) :
    ‖mvfderiv N.model e (u x) (differential u x v)‖ ≤
      M.dim * (lengthG g x v * (D * Real.sqrt (2*R))) := by
  obtain ⟨b,hb⟩ := frame_exists g x
  have eq : (∑ i, (g.g x (b i) v)^2) = g.g x v v := by
    conv_rhs => arg 2; rw [← Bochner.MapFormula.expand g hb v]
    simp only [map_sum,LinearMap.sum_apply,LinearMap.smul_apply,map_smul,smul_eq_mul,g.symm x v,sq]
  have hc (i) : ‖g.g x (b i) v‖ ≤ lengthG g x v := by
    rw [Real.norm_eq_abs, lengthG,← eq,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => (g.g x (b i) v)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have he (i) : lengthG h (u x) (differential u x (b i)) ≤ Real.sqrt (2*R) := by
    apply Real.sqrt_le_sqrt
    apply le_trans _ (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2))
    rw [energy_frame g h u hb]
    exact Finset.single_le_sum (fun i _ => nonneg h (differential u x (b i))) (Finset.mem_univ i)
  nth_rw 1 [← Bochner.MapFormula.expand g hb v]
  simp only [map_sum,map_smul]
  refine (norm_sum_le _ _).trans ?_
  let W := lengthG g x v * (D * Real.sqrt (2*R))
  refine (Finset.sum_le_sum (g := fun _ => W) ?_).trans_eq (by simp [W])
  intro i _
  rw [norm_smul]
  exact mul_le_mul (hc i) ((hd _ _).trans (mul_le_mul_of_nonneg_left (he i) hD))
    (norm_nonneg _) (Real.sqrt_nonneg _)

theorem first_derivative (hc : Closed M) (hn : Closed N)
    (hs : ∀ y v w, rm h y v w w v ≤ 0) (hi : I.OrdConnected) (hz : 0 ∈ I)
    (hf : heatFlow g h I F) (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e)
    {δ : ℝ} (hd : 0 < δ) (a : M) {B : Set (Model M)} (hb : IsCompact B)
    (hB : B ⊆ (extChartAt M.model a).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ I, δ ≤ t → ∀ z ∈ B,
      ‖iteratedFDeriv ℝ 1 (e ∘ F t ∘ (extChartAt M.model a).symm) z‖ ≤ C := by
  let c := extChartAt M.model a
  obtain ⟨D,hD,hd'⟩ := test_bound h hn he
  obtain ⟨R,hR,hr⟩ := uniform_energy g h hc hn hs hi hz hf hd
  have hK : IsCompact (c.symm '' B) :=
    hb.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono hB)
  have hsub : c.symm '' B ⊆ c.source := image_subset_iff.mpr fun _ h => c.map_target (hB h)
  obtain ⟨L,hL⟩ := (hK.prod (isCompact_sphere (0 : Model M) 1)).exists_bound_of_continuousOn
    (continuousGiven a g hsub)
  refine ⟨M.dim * (max 0 L * (D * Real.sqrt (2*R))),by positivity,?_⟩
  intro t ht hdt z hZ
  rw [norm_iteratedFDeriv_one]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro w hw
  have hx := hL (c.symm z,w) ⟨mem_image_of_mem _ hZ,by simpa using hw⟩
  have hy : lengthG g (c.symm z) (liftCoord a (c.symm z) w) ≤ max 0 L :=
    ((le_abs_self _).trans hx).trans (le_max_right _ _)
  rw [chart_first hc a (hB hZ) (flow_slice g h hf ht) he]
  exact (test_direction_bound g h hD hd' (hr t ht hdt _) _).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy (by positivity)) (by positivity))

end FirstOrder

/-- Parabolic estimates for scalar observables on neighborhoods of each
source coordinate imply all the required seminorm estimates. -/
def LocalControl (M N : Manifold) (F : ℝ → M → N) (times : Set ℝ) : Prop :=
  ∀ (a : M) (x : Model M), x ∈ (extChartAt M.model a).target →
    ∀ e : N → ℝ, ContMDiff N.model 𝓘(ℝ,ℝ) ∞ e → ∀ k : ℕ,
    ∃ r α C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ T ∈ times,
      controlled (M := M) (Metric.ball x r) (Icc (T-r) T) (k+2) α C
        (fun p => e (F p.2 ((extChartAt M.model a).symm p.1)))

theorem scalar_uniform {times : Set ℝ} (hl : LocalControl M N F times)
    (a : M) {B : Set (Model M)} (hb : IsCompact B)
    (hB : B ⊆ (extChartAt M.model a).target)
    (e : N → ℝ) (he : ContMDiff N.model 𝓘(ℝ,ℝ) ∞ e) (k : ℕ) :
    ∃ C : ℝ, ∀ t ∈ times, ∀ z ∈ B,
      ‖iteratedFDeriv ℝ k (e ∘ F t ∘ (extChartAt M.model a).symm) z‖ ≤ C := by
  choose r α C hr hC H using fun x : B => hl a x (hB x.2) e he k
  obtain ⟨s,hs⟩ := hb.elim_nhds_subcover' (fun x hx => Metric.ball x (r ⟨x,hx⟩))
    (fun x hx => Metric.ball_mem_nhds _ (hr ⟨x,hx⟩))
  obtain ⟨D,hD⟩ := (s.finite_toSet.image C).bddAbove
  refine ⟨D,fun t ht z hz => ?_⟩
  obtain ⟨x,hx,hz'⟩ := mem_iUnion₂.mp (hs hz)
  apply le_trans _ (hD (mem_image_of_mem C hx))
  have h := jet_sup (i := k) (j := 0) (by omega : k + 2*0 ≤ k+2) (hC x) (H x t ht).2
    (p := (z,t)) ⟨hz',sub_le_self _ (hr x).le,le_rfl⟩
  unfold Parabolic.Systems.mixed at h
  rw [iteratedFDerivWithin_of_isOpen _ Metric.isOpen_ball hz'] at h
  simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply] at h
  rw [← (continuousMultilinearCurryFin0 ℝ ℝ ℝ).symm.norm_iteratedFDeriv_comp_left]
  exact h

theorem assemble_derivatives (hc : Closed M) (hf : heatFlow g h I F)
    {δ : ℝ} (hl : LocalControl M N F (I ∩ Ici (2*δ))) {n : ℕ} (e : N → Ambient n)
    (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e) (a : M)
    {B : Set (Model M)} (hb : IsCompact B) (hB : B ⊆ (extChartAt M.model a).target) (k : ℕ) :
    ∃ C : ℝ, ∀ t ∈ I, 2 * δ ≤ t → ∀ z ∈ B,
      ‖iteratedFDeriv ℝ k (e ∘ F t ∘ (extChartAt M.model a).symm) z‖ ≤ C := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let p := fun i : Fin n => (PiLp.proj 2 (fun _ : Fin n => ℝ) i : Ambient n →L[ℝ] ℝ)
  choose C hC using fun i =>
    scalar_uniform hl a hb hB (p i ∘ e) ((p i).contMDiff.comp he) k
  obtain ⟨D,hD⟩ := (Set.finite_range C).bddAbove
  refine ⟨‖L.symm.toContinuousLinearMap‖ * max 0 D,?_⟩
  intro t ht hdt z hz
  let v := e ∘ F t ∘ (extChartAt M.model a).symm
  have hsm : ContDiffAt ℝ ∞ v z := by
    have hinv : ContMDiffAt 𝓘(ℝ,Model M) M.model ∞ (extChartAt M.model a).symm z :=
      (contMDiffWithinAt_extChartAt_symm_target a (hB hz)).contMDiffAt
        ((openTarget hc a).mem_nhds (hB hz))
    exact contMDiffAt_iff_contDiffAt.mp ((he _).comp z (((flow_slice g h hf ht) _).comp z hinv))
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro w
  let y := iteratedFDeriv ℝ k v z w
  have hL : ‖L y‖ ≤ max 0 D * ∏ i, ‖w i‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ max 0 D * ∏ i, ‖w i‖)).mpr
    intro i
    have h1 : ‖iteratedFDeriv ℝ k (p i ∘ v) z‖ ≤ max 0 D :=
      (hC i t ⟨ht,hdt⟩ z hz).trans ((hD (mem_range_self i)).trans (le_max_right _ _))
    rw [(p i).iteratedFDeriv_comp_left hsm (by simp)] at h1
    exact ContinuousMultilinearMap.le_of_opNorm_le h1 w
  rw [mul_assoc]
  exact (show ‖y‖ ≤ _ by
    simpa using (L.symm.toContinuousLinearMap.le_of_opNorm_le_of_le le_rfl hL))


section Composition
open Localization.Higher
variable {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {φ : (ι → ℝ) → ℝ}

theorem smooth_cost (hk : IsCompact K) (hs : ∀ x ∈ K, ContDiffAt ℝ ∞ φ x) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ x ∈ K, ‖φ x‖ ≤ L) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖φ x - φ y‖ ≤ L * ‖x-y‖ := by
  have hl : LocallyLipschitzOn K φ := by
    intro x hx
    obtain ⟨L,U,hU,h⟩ := ((hs x hx).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,h⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hk
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hL.continuousOn
  refine ⟨max B (L:ℝ),L.coe_nonneg.trans (le_max_right _ _),
    fun x hx => (hB x hx).trans (le_max_left _ _),fun x hx y hy => ?_⟩
  simpa only [dist_eq_norm] using (hL.dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_right (le_max_right B _) dist_nonneg)

theorem compose_holder (M : Manifold) (hk : IsCompact K)
    (hs : ∀ x ∈ K, ContDiffAt ℝ ∞ φ x) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (Q : Set (Model M × ℝ)) (α B : ℝ), 0 ≤ B →
      ∀ v : ι → Fn M ℝ, (∀ p ∈ Q, (fun i => v i p) ∈ K) →
      (∀ i, BoundOn M Q α B (v i)) →
      BoundOn M Q α (L*(1+B)) (fun p => φ fun i => v i p) := by
  obtain ⟨L,hL,hb,hl⟩ := smooth_cost hk hs
  refine ⟨L,hL,fun Q α B hB v hv hu =>
    ⟨by positivity,fun p hp => (hb _ (hv p hp)).trans (le_mul_of_one_le_right hL (by linarith)),?_⟩⟩
  intro p hp q hq
  apply (hl _ (hv p hp) _ (hv q hq)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hL
  have hn := Real.rpow_nonneg (distance_nonneg (M := M) p q) α
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  exact fun i => ((hu i).diff p hp q hq).trans (mul_le_mul_of_nonneg_right (by linarith) hn)

private theorem linear_expansion (A : (ι → ℝ) →L[ℝ] ℝ) (z : ι → ℝ) :
    A z = ∑ i, A (Pi.basisFun ℝ ι i) * z i := by
  conv_lhs => rw [← (Pi.basisFun ℝ ι).sum_repr z]
  simp only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,mul_comm]

/-- Bounds for all partial derivatives of the composite, uniform over the
cylinder and the input family with values in the fixed compact set. -/
theorem compose_jets (M : Manifold) (k : ℕ) (hk : IsCompact K)
    (hs : ∀ x ∈ K, ContDiffAt ℝ ∞ φ x) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Set (Model M)) (J : Set ℝ) (α : ℝ),
      IsOpen D → UniqueDiffOn ℝ J → ∀ v : ι → Fn M ℝ,
      (∀ p ∈ D ×ˢ J, (fun i => v i p) ∈ K) →
      (∀ i, Jets M D J k α B (v i)) →
      Jets M D J k α C (fun p => φ fun i => v i p) := by
  induction k using Nat.strong_induction_on generalizing φ with
  | h k ih =>
    let ψ := fun i x => fderiv ℝ φ x (Pi.basisFun ℝ ι i)
    have hψ (i) (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ (ψ i) x :=
      ((hs x hx).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    obtain ⟨L,hL,hb,hl⟩ := smooth_cost hk hs
    obtain ⟨P,hP,hp⟩ := compose_holder M hk hs
    have aux (j : ℕ) (hj : j < k) :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Set (Model M)) (J : Set ℝ) (α : ℝ),
        IsOpen D → UniqueDiffOn ℝ J → ∀ v w : ι → Fn M ℝ,
        (∀ p ∈ D ×ˢ J, (fun i => v i p) ∈ K) →
        (∀ i, Jets M D J k α B (v i)) → (∀ i, Jets M D J j α B (w i)) →
        Jets M D J j α C (fun p => fderiv ℝ φ (fun i => v i p) (fun i => w i p)) := by
      choose A hA H using fun i => ih j hj (hψ i)
      obtain ⟨R,hR⟩ := (Set.finite_range A).bddAbove
      refine ⟨Fintype.card ι * (2^(j+1)*max 0 R*B),by positivity,?_⟩
      intro D J α ho hu v w hv hv' hw
      rw [show (fun p => fderiv ℝ φ (fun i => v i p) (fun i => w i p)) =
        fun p => ∑ i, ψ i (fun l => v l p) * w i p from funext fun p => linear_expansion _ _]
      apply jetsSum ho hu
      intro i
      have h := H i D J α ho hu v hv (fun l => (hv' l).lower hj.le le_rfl)
      exact (h.lower le_rfl ((hR (mem_range_self i)).trans (le_max_right _ _))).mul (hw i) ho hu
    choose A hA H using aux
    obtain ⟨R,hR⟩ := (Set.finite_range (fun i : Fin k => A i i.isLt)).bddAbove
    let C := max (P*(1+B)) (max R (L*B))
    have hc : 0 ≤ C := (show 0 ≤ P*(1+B) by positivity).trans (le_max_left _ _)
    have hr (j : ℕ) (hj : j < k) : A j hj ≤ C :=
      (hR ⟨⟨j,hj⟩,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    refine ⟨C,hc,?_⟩
    intro D J α ho hu v hv hj
    let V := fun p => fun i => v i p
    have hdiff (p) (h : p ∈ D ×ˢ J) := (hs _ (hv p h)).differentiableAt (by simp)
    rw [Jets]
    refine ⟨(hp _ α B hB v hv (fun i => (hj i).val)).mono Subset.rfl (le_max_left _ _),?_,?_⟩
    · intro h1
      have hd (p : Model M × ℝ) (h : p ∈ D ×ˢ J) :
          DifferentiableAt ℝ (fun x => V (x,p.2)) p.1 :=
        differentiableAt_pi.mpr fun i => ((hj i).space h1).2.1 p h
      refine ⟨?_,fun p h => (hdiff p h).comp p.1 (hd p h),?_⟩
      · intro x hx t ht u hu'
        apply (hl _ (hv (x,t) ⟨hx,ht⟩) _ (hv (x,u) ⟨hx,hu'⟩)).trans
        apply le_trans _ (mul_le_mul_of_nonneg_right
          (show L*B ≤ C from (le_max_right _ _).trans (le_max_right _ _)) (by positivity))
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hL
        exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
          ((hj i).space h1).1 x hx t ht u hu'
      intro w hw
      have H' := H (k-1) (by omega) D J α ho hu v (fun i => Higher.dx M w (v i))
        hv hj (fun i => ((hj i).space h1).2.2 w hw)
      apply (H'.lower le_rfl (hr _ (by omega))).restrict ho hu Subset.rfl Subset.rfl
      intro p h
      unfold Higher.dx
      have Hc := fderiv_comp p.1 (hdiff p h) (hd p h)
      have eq := fderiv_pi (φ := fun i x => v i (x,p.2))
        (fun i => ((hj i).space h1).2.1 p h)
      exact congrArg (fun A : Model M →L[ℝ] ℝ => A w) (Hc.trans (congrArg _ eq))
    · intro h2
      have hd (p : Model M × ℝ) (h : p ∈ D ×ˢ J) :
          HasDerivWithinAt (fun t => V (p.1,t)) (fun i => dt M J (v i) p) J p.2 :=
        hasDerivWithinAt_pi.mpr fun i => (((hj i).time h2).1 p h).hasDerivWithinAt
      have hc' (p) (h : p ∈ D ×ˢ J) :=
        (hdiff p h).hasFDerivAt.comp_hasDerivWithinAt p.2 (hd p h)
      refine ⟨fun p h => (hc' p h).differentiableWithinAt,?_⟩
      have H' := H (k-2) (by omega) D J α ho hu v (fun i => dt M J (v i))
        hv hj (fun i => ((hj i).time h2).2)
      apply (H'.lower le_rfl (hr _ (by omega))).restrict ho hu Subset.rfl Subset.rfl
      exact fun p h => (hc' p h).derivWithin (hu _ h.2)

end Composition

section SmoothSystem
open Localization.Higher
variable {m : ℕ}

abbrev InputIndex (M : Manifold) (m : ℕ) := Fin m ⊕ (Fin m × Ix M)

def firstJet (M : Manifold) (v : Unknown M ℝ m) : InputIndex M m → Fn M ℝ
  | .inl i => v i
  | .inr (i,j) => firstEntry M (v i) j

def sourceTerm (M : Manifold) (φ : Fin m → (InputIndex M m → ℝ) → ℝ)
    (v : Unknown M ℝ m) : Unknown M ℝ m :=
  fun i p => φ i (fun l => firstJet M v l p)

variable {K : Set (InputIndex M m → ℝ)} {φ : Fin m → (InputIndex M m → ℝ) → ℝ}
    {α : ℝ}

theorem source_zero (hk : IsCompact K) (hs : ∀ i x, x ∈ K → ContDiffAt ℝ ∞ (φ i) x)
    (ha : 0 < α) (ha' : α < 1) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (x : Model M) (r t T R : ℝ), t < T → T-t ≤ 1 → 0 ≤ R →
      ∀ v : Unknown M ℝ m,
      (∀ p ∈ Metric.ball x r ×ˢ Icc t T, (fun i => firstJet M v i p) ∈ K) →
      (∀ i, BoundOn M (Metric.ball x r ×ˢ Icc t T) α R (v i) ∧
        ∀ j, BoundOn M (Metric.ball x r ×ˢ Icc t T) α R (firstEntry M (v i) j)) →
      ∀ i, controlled (M := M) (Metric.ball x r) (Icc t T) 0 α (J*(1+R))
        (sourceTerm M φ v i) := by
  choose L hL H using fun i => compose_holder M hk (hs i)
  obtain ⟨D,hD⟩ := (Set.finite_range L).bddAbove
  obtain ⟨C,hC,h⟩ := jets_to_controlled M ℝ 0 α 1 ha ha' zero_lt_one
  refine ⟨C * max 0 D,by positivity,?_⟩
  intro x r t T R ht hT hR v hv hB i
  rw [mul_assoc]
  apply h x r t T _ ht hT (by positivity)
  have hh := H i _ α R hR (firstJet M v) hv (by
    rintro (j|⟨j,l⟩)
    · exact (hB j).1
    · exact (hB j).2 l)
  rw [Jets]
  exact ⟨hh.mono Subset.rfl (mul_le_mul_of_nonneg_right
    ((hD (mem_range_self i)).trans (le_max_right _ _)) (by positivity)),
    fun h => by omega, fun h => by omega⟩

theorem source_higher (hk : IsCompact K) (hs : ∀ i x, x ∈ K → ContDiffAt ℝ ∞ (φ i) x)
    (ha : 0 < α) (ha' : α < 1) (k : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (x : Model M) (r t T : ℝ), t < T → T-t ≤ 1 →
      ∀ v : Unknown M ℝ m,
      (∀ p ∈ Metric.ball x r ×ˢ Icc t T, (fun i => firstJet M v i p) ∈ K) →
      (∀ i, controlled (M := M) (Metric.ball x r) (Icc t T) (k+2) α B (v i)) →
      ∀ i, controlled (M := M) (Metric.ball x r) (Icc t T) (k+1) α J
        (sourceTerm M φ v i) := by
  obtain ⟨P,hP,hp⟩ := controlled_to_jets M ℝ (k+2) α 1 ha ha' zero_lt_one
  obtain ⟨C,hC,h⟩ := jets_to_controlled M ℝ (k+1) α 1 ha ha' zero_lt_one
  choose L hL H using fun i => compose_jets M (k+1) hk (hs i) (mul_nonneg hP.le hB)
  obtain ⟨D,hD⟩ := (Set.finite_range L).bddAbove
  refine ⟨C * max 0 D,by positivity,?_⟩
  intro x r t T ht hT v hv hb i
  apply h x r t T _ ht hT (by positivity)
  have hj (j) := hp x r t T B ht hT hB _ (hb j)
  have hh := H i _ _ α Metric.isOpen_ball (uniqueDiffOn_Icc ht) (firstJet M v) hv (by
    rintro (j|⟨j,l⟩)
    · exact (hj j).lower (by omega) le_rfl
    · exact ((hj j).space (by omega)).2.2 _ (unit_le l))
  exact hh.lower le_rfl ((hD (mem_range_self i)).trans (le_max_right _ _))


theorem smooth_system (hk : IsCompact K) (hs : ∀ i x, x ∈ K → ContDiffAt ℝ ∞ (φ i) x)
    {l L b : ℝ} (hα : 0 < α) (hα' : α < 1) (hl : 0 < l) (hlL : l ≤ L)
    (hb : 0 < b) (hb' : b ≤ 1)
    (x : Model M) (times : Set ℝ) (A : Coeff M ℝ m) (v : Unknown M ℝ m) :
    let U := fun s => Metric.ball x s
    let I := fun T s => Icc (T-s) T
    (∀ k : ℕ, ∃ H : ℝ, 0 ≤ H ∧ ∀ T ∈ times, bounds (U b) (I T b) k α l L H A) →
    (∀ T ∈ times, solves (M := M) (U b) (I T b) A v (sourceTerm M φ v)) →
    (∀ T ∈ times, ∃ B : ℝ, 0 ≤ B ∧ ∀ i, controlled (M := M) (U b) (I T b) 2 α B (v i)) →
    (∀ T ∈ times, ∀ p ∈ U b ×ˢ I T b, (fun i => firstJet M v i p) ∈ K) →
    ∀ k : ℕ, ∀ r ∈ Ioo 0 b, ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ times, ∀ i,
      controlled (M := M) (U r) (I T r) (k+2) α C (v i) := by
  intro U I hA he hv hK
  have sub (T r s : ℝ) (hr : r ≤ s) (hs : s ≤ b) :
      U r ×ˢ I T s ⊆ U b ×ˢ I T b :=
    Set.prod_mono (Metric.ball_subset_ball (hr.trans hs)) (Icc_subset_Icc_left (by linarith))
  apply bootstrap M hα hα' hl hlL hb' x times A v (sourceTerm M φ v)
  · intro k
    obtain ⟨H,hH,h⟩ := hA k
    refine ⟨H,hH,?_⟩
    intro T ht r hr
    exact bounds_restrict Metric.isOpen_ball.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn
      (uniqueDiffOn_Icc (by linarith)) (uniqueDiffOn_Icc (by linarith [hr.1]))
      (Metric.ball_subset_ball hr.2.le) (Icc_subset_Icc_left (by linarith [hr.2])) (h T ht)
  · intro T ht r hr
    obtain ⟨B,_,h⟩ := hv T ht
    exact solves_restrict (uniqueDiffOn_Icc (by linarith [hr.1]))
      (Metric.ball_subset_ball hr.2.le) (Icc_subset_Icc_left (by linarith [hr.2]))
      (fun i => (h i).1) (he T ht)
  · intro a ha
    obtain ⟨H,hH,h⟩ := hA 0
    obtain ⟨S,hS⟩ := hk.exists_bound_of_continuousOn continuous_id.continuousOn
    obtain ⟨J,hJ,hj⟩ := source_zero hk hs hα hα'
    obtain ⟨D,hd⟩ := semilinear_interior M m hα hα' hl hlL hH (le_max_left 0 S)
      hJ ha.1 ha.2 hb'
    refine ⟨max 0 D,le_max_left _ _,?_⟩
    intro T ht i
    have hsup (j) (p) (hp : p ∈ U b ×ˢ I T b) : ‖v j p‖ ≤ max 0 S :=
      (norm_le_pi_norm (fun i => firstJet M v i p) (Sum.inl j)).trans
        ((hS _ (hK T ht p hp)).trans (le_max_right _ _))
    have hh := hd x T A v _ (h T ht) (he T ht) (hv T ht) hsup
      (fun r s R har hrs hsb hR => hj x r (T-s) T R (by linarith [ha.1])
        (by linarith) hR v (fun p hp => hK T ht p (sub T r s hrs hsb hp))) i
    exact ⟨hh.1,hh.2.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩
  · intro k r hr B hB
    obtain ⟨J,hJ,hj⟩ := source_higher hk hs hα hα' k hB
    refine ⟨J,hJ,?_⟩
    intro T ht
    exact hj x r (T-r) T (by linarith [hr.1]) (by linarith [hr.2]) v
      (fun p hp => hK T ht p (sub T r r le_rfl hr.2.le hp))

end SmoothSystem

section Cylinder
open Localization.Higher
variable {α b : ℝ}

theorem const_jets (M : Manifold) (k : ℕ) (D : Set (Model M)) (J : Set ℝ)
    (α : ℝ) {c : ℝ} (hc : ‖c‖ ≤ 1) : Jets M D J k α 1 (fun _ => c) := by
  induction k using Nat.strong_induction_on generalizing c with
  | h k ih =>
    rw [Jets]
    refine ⟨⟨zero_le_one,fun _ _ => hc,?_⟩,fun h => ⟨?_,fun p _ => differentiableAt_const _,?_⟩,
      fun h => ⟨fun p _ => differentiableWithinAt_const _,?_⟩⟩
    · intro p hp q hq
      rw [sub_self,norm_zero,one_mul]
      exact Real.rpow_nonneg (distance_nonneg _ _) _
    · intro x hx t ht u hu
      rw [sub_self,norm_zero]
      positivity
    · intro w hw
      unfold Higher.dx; simpa [Higher.dx] using ih (k-1) (by omega) (c := 0) (by simp)
    · unfold dt; simpa [dt] using ih (k-2) (by omega) (c := 0) (by simp)

def coord (M : Manifold) (T : ℝ) : Option (Ix M) → Fn M ℝ
  | none => fun p => p.2 - T
  | some i => fun p => p.1 i

theorem coord_jets (M : Manifold) (k : ℕ) (x : Model M) (T : ℝ)
    (ha : 0 < α) (ha' : α < 1) (hb : 0 < b) (hb' : b ≤ 1) (i : Option (Ix M)) :
    Jets M (Metric.ball x b) (Icc (T-b) T) k α (2+‖x‖) (coord M T i) := by
  have h₁ : 1 ≤ 2+‖x‖ := by linarith [norm_nonneg x]
  have htime {t u : ℝ} (ht : t ∈ Icc (T-b) T) (hu : u ∈ Icc (T-b) T) :
      |t-u| ≤ 1 := abs_le.mpr (by constructor <;> linarith [ht.1,ht.2,hu.1,hu.2])
  have hh (p q : Model M × ℝ) (hp : p.1 ∈ Metric.ball x b)
      (hq : q.1 ∈ Metric.ball x b) (ht : p.2 ∈ Icc (T-b) T) (hu : q.2 ∈ Icc (T-b) T) :
      ‖coord M T i p - coord M T i q‖ ≤ (2+‖x‖) * distance (M := M) p q ^ α := by
    have hspace : dist p.1 q.1 ≤ 2 := by
      linarith [dist_triangle_right p.1 q.1 x,Metric.mem_ball.mp hp,Metric.mem_ball.mp hq]
    have ht' := htime ht hu
    have hd : ‖coord M T i p - coord M T i q‖ ≤ min (distance (M := M) p q) 2 := by
      cases i with
      | none =>
        simp only [coord,sub_sub_sub_cancel_right,Real.norm_eq_abs]
        exact le_min ((Real.le_sqrt_of_sq_le (by nlinarith [abs_nonneg (p.2-q.2)])).trans
          (le_add_of_nonneg_left dist_nonneg)) (by linarith)
      | some j =>
        have he : ‖p.1 j-q.1 j‖ ≤ dist p.1 q.1 := by
          rw [dist_eq_norm]
          exact norm_le_pi_norm (p.1-q.1) j
        exact le_min (he.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))) (he.trans hspace)
    have hn := distance_nonneg (M := M) p q
    by_cases h : distance (M := M) p q ≤ 1
    · exact (hd.trans (min_le_left _ _)).trans (((Real.rpow_one _).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_ge' hn h ha.le ha'.le)).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hn _) h₁))
    exact (hd.trans (min_le_right _ _)).trans ((le_add_of_nonneg_right (norm_nonneg x)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (le_of_not_ge h) ha.le)))
  rw [Jets]
  refine ⟨⟨by positivity,?_,fun p hp q hq => hh p q hp.1 hq.1 hp.2 hq.2⟩,
    fun _ => ⟨?_,?_,?_⟩,fun _ => ⟨?_,?_⟩⟩
  · intro p hp
    cases i with
    | none => exact (Real.norm_eq_abs _).le.trans ((htime hp.2 (right_mem_Icc.mpr (by linarith))).trans h₁)
    | some j =>
      apply (norm_le_pi_norm p.1 j).trans
      linarith [norm_le_norm_sub_add p.1 x,dist_eq_norm p.1 x,Metric.mem_ball.mp hp.1]
  · intro z hz t ht u hu
    cases i with
    | none =>
      simp only [coord, sub_sub_sub_cancel_right,Real.norm_eq_abs]
      exact ((Real.rpow_one _).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (htime ht hu)
          (by positivity : 0 ≤ (1+α)/2) (by linarith))).trans
        (le_mul_of_one_le_left (by positivity) h₁)
    | some j => simp only [coord,sub_self,norm_zero]; positivity
  · intro p hp
    cases i <;> simp only [coord] <;> fun_prop
  · intro w hw
    cases i with
    | none => unfold Higher.dx; simpa [Higher.dx,coord] using
        (const_jets M (k-1) (Metric.ball x b) (Icc (T-b) T) α (c := 0) (by simp)).lower le_rfl h₁
    | some j =>
      have h : Higher.dx M w (coord M T (some j)) = fun _ => w j :=
        funext fun p => congrArg (fun A : Model M →L[ℝ] ℝ => A w)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Ix M => ℝ) j).hasFDerivAt.fderiv
      rw [h]
      exact (const_jets M _ _ _ _ ((norm_le_pi_norm w j).trans hw)).lower le_rfl h₁
  · intro p hp
    cases i <;> simp only [coord] <;> fun_prop
  · cases i with
    | some j => unfold dt; simpa [dt,coord] using
        (const_jets M (k-2) (Metric.ball x b) (Icc (T-b) T) α (c := 0) (by simp)).lower le_rfl h₁
    | none =>
      have hu : UniqueDiffOn ℝ (Icc (T-b) T) := uniqueDiffOn_Icc (by linarith)
      apply ((const_jets M (k-2) (Metric.ball x b) (Icc (T-b) T) α (c := 1)
        (by simp)).lower le_rfl h₁).restrict Metric.isOpen_ball hu Subset.rfl Subset.rfl
      exact fun p hp => ((hasDerivAt_id' p.2).sub_const T).hasDerivWithinAt.derivWithin (hu _ hp.2)


theorem translated_control (M : Manifold) (k : ℕ) (x : Model M)
    (ha : 0 < α) (ha' : α < 1) (hb : 0 < b) (hb' : b ≤ 1)
    (f : Fn M ℝ) (hf : ∀ p ∈ Metric.closedBall x b ×ˢ Icc (-b) 0, ContDiffAt ℝ ∞ f p) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ T : ℝ, controlled (M := M) (Metric.ball x b) (Icc (T-b) T) k α H
      (fun p => f (p.1,p.2-T)) := by
  let enc : Model M × ℝ → Option (Ix M) → ℝ := fun p i => coord M 0 i p
  let dec : (Option (Ix M) → ℝ) → Model M × ℝ := fun z => (fun i => z (some i),z none)
  have hc : Continuous enc := by
    apply continuous_pi
    intro i
    cases i <;> simp only [enc,coord] <;> fun_prop
  have hd : ContDiff ℝ ∞ dec := by unfold dec; fun_prop
  have he (p) : dec (enc p) = p := by simp [dec,enc,coord]
  have hk := ((isCompact_closedBall x b).prod (isCompact_Icc (a := -b) (b := 0))).image hc
  have hs : ∀ z ∈ enc '' (Metric.closedBall x b ×ˢ Icc (-b) 0), ContDiffAt ℝ ∞ (f ∘ dec) z := by
    rintro _ ⟨p,hp,rfl⟩
    exact ContDiffAt.comp _ (by rw [he]; exact hf _ hp) hd.contDiffAt
  obtain ⟨B,hB,H⟩ := compose_jets M k hk hs (by positivity : 0 ≤ 2+‖x‖)
  obtain ⟨C,hC,h⟩ := jets_to_controlled M ℝ k α 1 ha ha' zero_lt_one
  refine ⟨C*B,by positivity,?_⟩
  intro T
  apply h x b (T-b) T B (by linarith) (by linarith) hB
  apply H _ _ α Metric.isOpen_ball (uniqueDiffOn_Icc (by linarith)) (coord M T) _
    (coord_jets M k x T ha ha' hb hb')
  intro p hp
  refine ⟨(p.1,p.2-T),⟨Metric.ball_subset_closedBall hp.1,?_⟩,?_⟩
  · change -b ≤ p.2-T ∧ p.2-T ≤ 0; constructor <;> linarith [hp.2.1,hp.2.2]
  · funext i
    cases i <;> simp [enc,coord]

theorem smooth_control (M : Manifold) (k : ℕ) (x : Model M) (T : ℝ)
    (ha : 0 < α) (ha' : α < 1) (hb : 0 < b) (hb' : b ≤ 1)
    (f : Fn M ℝ) (hf : ∀ p ∈ Metric.closedBall x b ×ˢ Icc (T-b) T, ContDiffAt ℝ ∞ f p) :
    ∃ H : ℝ, 0 ≤ H ∧ controlled (M := M) (Metric.ball x b) (Icc (T-b) T) k α H f := by
  obtain ⟨H,hH,h⟩ := translated_control M k x ha ha' hb hb' (fun p => f (p.1,p.2+T)) (by
    intro p hp
    have hm : (p.1,p.2+T) ∈ Metric.closedBall x b ×ˢ Icc (T-b) T :=
      ⟨hp.1,by constructor <;> linarith [hp.2.1,hp.2.2]⟩
    exact (hf _ hm).comp (f := fun q : Model M × ℝ => (q.1,q.2+T)) p (by fun_prop))
  exact ⟨H,hH,by simpa using h T⟩

theorem uniform_family {ι : Type} [Finite ι] (M : Manifold) (k : ℕ) (x : Model M)
    (α b : ℝ) (times : Set ℝ) (f : ι → Fn M ℝ)
    (hf : ∀ i, ∃ H : ℝ, 0 ≤ H ∧ ∀ T ∈ times,
      controlled (M := M) (Metric.ball x b) (Icc (T-b) T) k α H (f i)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ T ∈ times, ∀ i,
      controlled (M := M) (Metric.ball x b) (Icc (T-b) T) k α H (f i) := by
  choose A _ h using hf
  obtain ⟨D,hD⟩ := (Set.finite_range A).bddAbove
  refine ⟨max 0 D,le_max_left _ _,?_⟩
  intro T ht i
  exact ⟨(h i T ht).1,(h i T ht).2.trans
    (ENNReal.ofReal_le_ofReal ((hD (mem_range_self i)).trans (le_max_right _ _)))⟩

def principal (M : Manifold) (m : ℕ) (A : Model M → Mat M) : Coeff M ℝ m where
  A p := A p.1
  B _ _ _ _ := 0
  C _ _ _ := 0

theorem principal_bounds (M : Manifold) (m k : ℕ) (x : Model M)
    (ha : 0 < α) (ha' : α < 1) (hb : 0 < b) (hb' : b ≤ 1)
    {l L : ℝ} (A : Model M → Mat M)
    (hp : ∀ z ∈ Metric.ball x b, elliptic (M := M) l L (A z))
    (hs : ∀ z ∈ Metric.closedBall x b, ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) z) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ T : ℝ,
      bounds (Metric.ball x b) (Icc (T-b) T) k α l L H (principal M m A) := by
  let f : Option (Ix M × Ix M) → Fn M ℝ := fun i p => i.elim 0 (fun ij => A p.1 ij.1 ij.2)
  obtain ⟨H,hH,h⟩ := uniform_family M k x α b univ f (by
    intro i
    obtain ⟨D,hD,d⟩ := translated_control M k x ha ha' hb hb' (f i) (by
      intro p hp
      cases i with
      | none => exact contDiffAt_const
      | some ij => exact (hs p.1 hp.1 ij.1 ij.2).comp p contDiffAt_fst)
    exact ⟨D,hD,fun T _ => d T⟩)
  exact ⟨H,hH,fun T => ⟨fun p hy => hp _ hy.1,fun i j => h T trivial (some (i,j)),
    fun _ _ _ => h T trivial none,fun _ _ => h T trivial none⟩⟩

theorem smooth_principal_system (M : Manifold) {m : ℕ}
    {K : Set (InputIndex M m → ℝ)} {φ : Fin m → (InputIndex M m → ℝ) → ℝ}
    (hk : IsCompact K) (hs : ∀ i x, x ∈ K → ContDiffAt ℝ ∞ (φ i) x)
    {l L : ℝ} (hl : 0 < l) (hlL : l ≤ L) (hb : 0 < b) (hb' : b ≤ 1)
    (x : Model M) (times : Set ℝ) (A : Model M → Mat M)
    (hp : ∀ z ∈ Metric.ball x b, elliptic (M := M) l L (A z))
    (hA : ∀ z ∈ Metric.closedBall x b, ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) z)
    (v : Unknown M ℝ m)
    (hv : ∀ T ∈ times, ∀ i, ∀ p ∈ Metric.closedBall x b ×ˢ Icc (T-b) T, ContDiffAt ℝ ∞ (v i) p)
    (he : ∀ T ∈ times, solves (M := M) (Metric.ball x b) (Icc (T-b) T)
      (principal M m A) v (sourceTerm M φ v))
    (hK : ∀ T ∈ times, ∀ p ∈ Metric.ball x b ×ˢ Icc (T-b) T, (fun i => firstJet M v i p) ∈ K) :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ times, ∀ i,
      controlled (M := M) (Metric.ball x (b/2)) (Icc (T-b/2) T) (k+2) (1/2) C (v i) := by
  have ha : (0:ℝ) < 1/2 := by norm_num
  have ha' : (1:ℝ)/2 < 1 := by norm_num
  intro k
  refine smooth_system hk hs ha ha' hl hlL hb hb' x times (principal M m A) v ?_ he ?_ hK k
    (b/2) (by constructor <;> linarith)
  · intro j
    obtain ⟨H,hH,h⟩ := principal_bounds M m j x ha ha' hb hb' A hp hA
    exact ⟨H,hH,fun T _ => h T⟩
  · intro T ht
    obtain ⟨H,hH,h⟩ := uniform_family M 2 x (1/2) b {T} v (by
      intro i
      obtain ⟨D,hD,d⟩ := smooth_control M 2 x T ha ha' hb hb' _ (hv T ht i)
      exact ⟨D,hD,by rintro _ rfl; exact d⟩)
    exact ⟨H,hH,h T rfl⟩

end Cylinder

section Symbol

def chartGram (a y : M) := gram g y (adaptedBasis a y)

def symbol (a : M) (z : Model M) : Mat M :=
  fun i j => (chartGram g a ((extChartAt M.model a).symm z))⁻¹ i j

theorem symbol_positive (a : M) (z : Model M) : Positive (M := M) (symbol g a z) := by
  let y := (extChartAt M.model a).symm z
  have hp : ((chartGram g a y)⁻¹).PosDef := (gramPositive g y (adaptedBasis a y)).inv
  constructor
  · intro i j
    exact (show (chartGram g a y)⁻¹ i j = (chartGram g a y)⁻¹ j i by
      simpa [Matrix.conjTranspose_apply] using congrArg (fun A => A j i) hp.isHermitian.eq)
  intro v hv
  have h := hp.dotProduct_mulVec_pos hv
  simp only [star_trivial,dotProduct,Matrix.mulVec,Finset.mul_sum] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  change v i * (symbol g a z i j * v j) = _
  ring

theorem symbol_smooth (hc : Closed M) (a : M) {z : Model M}
    (hz : z ∈ (extChartAt M.model a).target) (i j : Ix M) :
    ContDiffAt ℝ ∞ (fun w => symbol g a w i j) z := by
  let c := extChartAt M.model a
  let y := c.symm z
  have hy : y ∈ c.source := c.map_target hz
  have ho : IsOpen c.source := isOpen_extChartAt_source a
  have ha (k l) : SmoothScalar y (fun w => chartGram g a w k l) :=
    (g.smooth c.source ho _ _ (adapted_smooth a k) (adapted_smooth a l)).contMDiffAt
      (ho.mem_nhds hy)
  have hd (w) : (chartGram g a w).det ≠ 0 := (gramPositive g w (adaptedBasis a w)).det_pos.ne'
  have hs : SmoothScalar y (fun w => (chartGram g a w)⁻¹ i j) := by
    apply smooth_solution (chartGram g a) (fun _ k => (1 : Matrix (Ix M) (Ix M) ℝ) k j)
      (fun w k => (chartGram g a w)⁻¹ k j) ha (fun _ => contMDiffAt_const) (hd y) _ i
    apply Eventually.of_forall
    intro w
    funext k
    exact congrArg (fun A : Matrix (Ix M) (Ix M) ℝ => A k j)
      (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hd w)))
  exact contMDiffAt_iff_contDiffAt.mp (hs.comp z
    ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) a hz).contMDiffAt
      ((openTarget hc a).mem_nhds hz)))

theorem symbol_elliptic (hc : Closed M) (hm : 1 ≤ M.dim) (a : M)
    {B : Set (Model M)} (hB : IsCompact B) (hne : B.Nonempty)
    (ht : B ⊆ (extChartAt M.model a).target) :
    ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧ ∀ z ∈ B, elliptic (M := M) l L (symbol g a z) := by
  let U := Ambient M.dim
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M.dim => ℝ)
  let S := Metric.sphere (0 : U) 1
  let q := fun p : Model M × U => quad (M := M) (symbol g a p.1) (e p.2)
  have hq : ContinuousOn q (B ×ˢ S) := by
    intro p hp
    have hs (i j) : ContinuousAt (fun z => symbol g a z i j) p.1 :=
      (symbol_smooth g hc a (ht hp.1) i j).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold q quad
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    exact (((hs i j).comp continuousAt_fst).mul ((continuous_apply i).comp
      (e.continuous.comp continuous_snd)).continuousAt).mul ((continuous_apply j).comp
        (e.continuous.comp continuous_snd)).continuousAt
  have hS : S.Nonempty := by
    refine ⟨e.symm (Pi.single ⟨0,hm⟩ 1),?_⟩
    rw [Metric.mem_sphere,dist_zero_right]
    have hn := EuclideanSpace.real_norm_sq_eq (e.symm (Pi.single ⟨0,hm⟩ 1))
    change _ = ∑ i, (e (e.symm (Pi.single ⟨0,hm⟩ 1)) i)^2 at hn
    simp [Pi.single_apply] at hn
    rcases hn with h|h <;> linarith [norm_nonneg (e.symm (Pi.single ⟨0,hm⟩ 1))]
  have hk := hB.prod (isCompact_sphere (0 : U) 1)
  obtain ⟨p,hp,hmin⟩ := hk.exists_isMinOn (hne.prod hS) hq
  obtain ⟨w,hw,hmax⟩ := hk.exists_isMaxOn (hne.prod hS) hq
  have hn : e p.2 ≠ 0 := by
    rw [map_ne_zero_iff _ e.injective]
    intro h
    simpa [h] using hp.2
  refine ⟨q p,q w,(symbol_positive g a p.1).2 _ hn,hmin hw,fun z hz =>
    ⟨symbol_positive g a z,?_⟩⟩
  intro ξ
  by_cases hξ : ξ = 0
  · simp [hξ,quad]
  let v := e.symm ξ
  have hv : v ≠ 0 := (map_ne_zero_iff _ e.symm.injective).mpr hξ
  let u := ‖v‖⁻¹ • v
  have hu : (z,u) ∈ B ×ˢ S := ⟨hz,by simp [S,u,norm_smul,hv]⟩
  have hsum : ∑ i, ξ i ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change _ = ∑ i, (e (e.symm ξ) i)^2
    rw [e.apply_symm_apply]
  have eq : quad (M := M) (symbol g a z) ξ = q (z,u) * ‖v‖ ^ 2 := by
    have h : ξ = ‖v‖ • e u := by
      rw [← map_smul,show ‖v‖ • u = v from smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v]
      exact (e.apply_symm_apply ξ).symm
    conv_lhs => rw [h]
    simp only [q,quad,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsum,eq]
  exact ⟨mul_le_mul_of_nonneg_right (hmin hu) (sq_nonneg _),
    mul_le_mul_of_nonneg_right (hmax hu) (sq_nonneg _)⟩

end Symbol

section Observables

def observed (a : M) (F : ℝ → M → N) (f : Model M → N → ℝ) : Fn M ℝ :=
  fun p => f p.1 (F p.2 ((extChartAt M.model a).symm p.1))

def Observable (M N : Manifold) (f : Model M → N → ℝ) : Prop :=
  (∃ i : Ix M, f = fun z _ => z i) ∨
  ∃ e : N → ℝ, ContMDiff N.model 𝓘(ℝ,ℝ) ∞ e ∧ f = fun _ => e

theorem observed_smooth (hc : Closed M) (hf : heatFlow g h I F) (a : M)
    {f : Model M → N → ℝ} (ho : Observable M N f) {p : Model M × ℝ}
    (hz : p.1 ∈ (extChartAt M.model a).target) (ht : I ∈ 𝓝 p.2) :
    ContDiffAt ℝ ∞ (observed a F f) p := by
  rcases ho with ⟨i,rfl⟩|⟨e,he,rfl⟩
  · unfold observed
    fun_prop
  let c := (extChartAt M.model a).symm
  have hinv : ContMDiffAt 𝓘(ℝ,Model M) M.model ∞ c p.1 :=
    (contMDiffWithinAt_extChartAt_symm_target a hz).contMDiffAt ((openTarget hc a).mem_nhds hz)
  have hd := (hf.1 (p.2,c p.1) ⟨mem_of_mem_nhds ht,trivial⟩).contMDiffAt
    (prod_mem_nhds ht univ_mem)
  have h1 : ContMDiffAt 𝓘(ℝ, Model M × ℝ) 𝓘(ℝ,Model M) ∞ Prod.fst p :=
    contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
  have h2 : ContMDiffAt 𝓘(ℝ, Model M × ℝ) 𝓘(ℝ,ℝ) ∞ Prod.snd p :=
    contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
  exact contMDiffAt_iff_contDiffAt.mp ((he _).comp p (hd.comp p (h2.prodMk (hinv.comp p h1))))

theorem observed_bound (hc : Closed M) (hn : Closed N)
    (hs : ∀ y v w, rm h y v w w v ≤ 0) (hi : I.OrdConnected) (hz : 0 ∈ I)
    (hf : heatFlow g h I F) {δ : ℝ} (hd : 0 < δ) (a : M) {B : Set (Model M)}
    (hb : IsCompact B) (hB : B ⊆ (extChartAt M.model a).target)
    {f : Model M → N → ℝ} (ho : Observable M N f) :
    ∃ C : ℝ, ∀ t ∈ I, δ ≤ t → ∀ z ∈ B, ∀ j,
      ‖firstEntry M (observed a F f) j (z,t)‖ ≤ C := by
  rcases ho with ⟨i,rfl⟩|⟨e,he,rfl⟩
  · refine ⟨1,?_⟩
    intro t ht hdt z hz j
    have hh := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Ix M => ℝ) i).hasFDerivAt
      (x := z)
    change ‖fderiv ℝ (fun w : Model M => w i) z (Pi.single j 1)‖ ≤ 1
    erw [hh.fderiv]
    exact (norm_le_pi_norm _ i).trans (Higher.unit_le j)
  let u : Ambient 1 := EuclideanSpace.single 0 1
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  have hL (x : ℝ) : ‖L x‖ = ‖x‖ := by
    change ‖x • u‖ = _
    simp [norm_smul,u,EuclideanSpace.single,PiLp.norm_single]
  obtain ⟨C,hC,hc'⟩ := first_derivative g h hc hn hs hi hz hf (L.contMDiff.comp he) hd a hb hB
  refine ⟨C,?_⟩
  intro t ht hdt z hZ j
  let v := e ∘ F t ∘ (extChartAt M.model a).symm
  have hv : DifferentiableAt ℝ v z := by
    have hinv : ContMDiffAt 𝓘(ℝ,Model M) M.model ∞ (extChartAt M.model a).symm z :=
      (contMDiffWithinAt_extChartAt_symm_target a (hB hZ)).contMDiffAt
        ((openTarget hc a).mem_nhds (hB hZ))
    exact (contMDiffAt_iff_contDiffAt.mp
      ((he _).comp z (((flow_slice g h hf ht) _).comp z hinv))).differentiableAt (by simp)
  have hD := hc' t ht hdt z hZ
  rw [norm_iteratedFDeriv_one] at hD
  change ‖fderiv ℝ (L ∘ v) z‖ ≤ C at hD
  rw [fderiv_comp z L.differentiableAt hv,L.fderiv] at hD
  change ‖fderiv ℝ v z (Pi.single j 1)‖ ≤ C
  rw [← hL]
  simpa using (L.comp (fderiv ℝ v z)).le_of_opNorm_le_of_le hD (Higher.unit_le j)

variable {m : ℕ}

def jetData (M N : Manifold) (f : Fin m → Model M → N → ℝ)
    (p : (Model M × N) × (Fin m × Ix M → ℝ)) : InputIndex M m → ℝ :=
  Sum.elim (fun i => f i p.1.1 p.1.2) p.2

theorem compact_jets (hc : Closed M) (hn : Closed N)
    (hs : ∀ y v w, rm h y v w w v ≤ 0) (hi : I.OrdConnected) (hz : 0 ∈ I)
    (hf : heatFlow g h I F) {δ : ℝ} (hd : 0 < δ) (a : M) {B : Set (Model M)}
    (hb : IsCompact B) (hB : B ⊆ (extChartAt M.model a).target)
    {f : Fin m → Model M → N → ℝ} (ho : ∀ i, Observable M N (f i)) :
    ∃ K : Set (InputIndex M m → ℝ), IsCompact K ∧
      (∀ q ∈ K, ∃ z ∈ B, ∃ y w, q = jetData M N f ((z,y),w)) ∧
      ∀ t ∈ I, δ ≤ t → ∀ z ∈ B,
        (fun j => firstJet M (fun i => observed a F (f i)) j (z,t)) ∈ K := by
  let := hn.1
  choose C hC using fun i => observed_bound g h hc hn hs hi hz hf hd a hb hB (ho i)
  obtain ⟨D,hD⟩ := (Set.finite_range C).bddAbove
  have he : Continuous (jetData M N f) := by
    apply continuous_pi
    rintro (i|j)
    · change Continuous (fun p : (Model M × N) × (Fin m × Ix M → ℝ) => f i p.1.1 p.1.2)
      rcases ho i with ⟨k,h⟩|⟨e,he,h⟩
      · rw [h]; fun_prop
      · rw [h]; exact he.continuous.comp (continuous_snd.comp continuous_fst)
    · exact (continuous_apply j).comp continuous_snd
  refine ⟨_,((hb.prod (isCompact_univ (X := N))).prod
    (isCompact_closedBall 0 (max 0 D))).image he,?_,?_⟩
  · rintro _ ⟨⟨⟨z,y⟩,w⟩,hp,rfl⟩
    exact ⟨z,hp.1.1,y,w,rfl⟩
  intro t ht hdt z hZ
  let w := fun ij : Fin m × Ix M => firstEntry M (observed a F (f ij.1)) ij.2 (z,t)
  refine ⟨((z,F t ((extChartAt M.model a).symm z)),w),⟨⟨hZ,trivial⟩,?_⟩,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (le_max_left _ _)]
    exact fun ij => (hC ij.1 t ht hdt z hZ ij.2).trans
      ((hD (mem_range_self _)).trans (le_max_right _ _))
  · funext j
    cases j <;> rfl

/-- A coordinate description of the flow. The unknowns can include spatial
coordinates and smooth scalar functions of the target. -/
def CoordinateEquation (g : RiemannianMetric M) (I : Set ℝ) (F : ℝ → M → N) : Prop :=
  ∀ (a : M) (e : N → ℝ), ContMDiff N.model 𝓘(ℝ,ℝ) ∞ e →
  ∃ (m : ℕ) (f : Fin m → Model M → N → ℝ) (φ : Fin m → (InputIndex M m → ℝ) → ℝ),
  (∀ i, Observable M N (f i)) ∧ (∃ i, f i = fun _ => e) ∧
  (∀ i z, z ∈ (extChartAt M.model a).target → ∀ y w,
    ContDiffAt ℝ ∞ (φ i) (jetData M N f ((z,y),w))) ∧
  ∀ D ⊆ (extChartAt M.model a).target, ∀ J : Set ℝ, UniqueDiffOn ℝ J →
    (∀ t ∈ J, I ∈ 𝓝 t) →
    let v := fun i => observed a F (f i)
    solves (M := M) D J (principal M m (symbol g a)) v (sourceTerm M φ v)

theorem local_of_equation (hc : Closed M) (hn : Closed N) (hm : 1 ≤ M.dim)
    (hs : ∀ y v w, rm h y v w w v ≤ 0) (hi : I.OrdConnected) (hz : 0 ∈ I)
    (hf : heatFlow g h I F) {δ : ℝ} (hd : 0 < δ) (hng : ¬ ∃ T, IsGreatest I T)
    (heq : CoordinateEquation g I F) : LocalControl M N F (I ∩ Ici (2*δ)) := by
  intro a x hx e he k
  obtain ⟨m,f,φ,ho,⟨i,hi'⟩,hsmooth,hsolve⟩ := heq a e he
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((openTarget hc a).mem_nhds hx)
  let b := min r (min δ 1)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ : b ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hB := (Metric.closedBall_subset_closedBall (min_le_left r (min δ 1))).trans hsub
  have hball := Metric.ball_subset_closedBall.trans hB
  have hcomp := isCompact_closedBall x b
  obtain ⟨l,L,hl,hL,hp⟩ := symbol_elliptic g hc hm a hcomp ⟨x,Metric.mem_closedBall_self hb.le⟩ hB
  obtain ⟨K,hK,hrep,hval⟩ := compact_jets g h hc hn hs hi hz hf hd a hcomp hB ho
  have hφ (j) (q) (hq : q ∈ K) : ContDiffAt ℝ ∞ (φ j) q := by
    obtain ⟨z,hz,y,w,rfl⟩ := hrep q hq
    exact hsmooth j z (hB hz) y w
  have htime (T) (ht : T ∈ I ∩ Ici (2*δ)) (t) (hu : t ∈ Icc (T-b) T) :
      I ∈ 𝓝 t ∧ δ ≤ t := by
    have hdt : δ ≤ t := by linarith [hu.1,show 2*δ ≤ T from ht.2]
    have hu' : ∃ u ∈ I, T < u := by
      by_contra! h
      exact hng ⟨T,ht.1,h⟩
    obtain ⟨u,hui,htu⟩ := hu'
    exact ⟨mem_of_superset (Icc_mem_nhds (hd.trans_le hdt) (hu.2.trans_lt htu))
      (hi.out hz hui),hdt⟩
  let v := fun j => observed a F (f j)
  obtain ⟨C,hC,H⟩ := smooth_principal_system M hK hφ hl hL hb hb' x (I ∩ Ici (2*δ))
    (symbol g a) (fun z h => hp z (Metric.ball_subset_closedBall h))
    (fun z h => symbol_smooth g hc a (hB h)) v
    (fun T ht j p hq => observed_smooth g h hc hf a (ho j) (hB hq.1) (htime T ht _ hq.2).1)
    (fun T ht => hsolve _ hball _ (uniqueDiffOn_Icc (by linarith))
      (fun t hu => (htime T ht t hu).1))
    (fun T ht p hq => hval _ (mem_of_mem_nhds (htime T ht _ hq.2).1) (htime T ht _ hq.2).2
      _ (Metric.ball_subset_closedBall hq.1)) k
  refine ⟨b/2,1/2,C,by positivity,hC,?_⟩
  intro T ht
  have hh := H T ht i
  unfold v at hh
  rw [hi'] at hh
  exact hh

theorem derivative_of_coordinateEquation
    (hcoord : ∀ {M N : Manifold}, Closed M → Closed N →
      ∀ (g : RiemannianMetric M) (h : RiemannianMetric N) (I : Set ℝ) (F : ℝ → M → N),
      heatFlow g h I F → CoordinateEquation g I F) : derivativeSpec := by
  intro M N hc hn g h hs I F hi hz hf n e he δ hd a B hb hB k
  by_cases hcase : M.dim = 0 ∨ k = 0 ∨ ∃ T, IsGreatest I T
  · exact derivative_cases g h hc hn hi hz hf e he hd a hb hB k hcase
  push Not at hcase
  have hm : 1 ≤ M.dim := Nat.one_le_iff_ne_zero.mpr hcase.1
  exact assemble_derivatives g h hc hf (local_of_equation g h hc hn hm hs hi hz hf hd
    (fun ⟨T,hT⟩ => hcase.2.2 T hT) (hcoord hc hn g h I F hf)) e he a hb hB k

end Observables

section ScalarGeometry

theorem trace_basis (x : M) (B : Tangent M x →ₗ[ℝ] Cotangent M x) (b : Frame M x) :
    traceMetric g x (fun v w => B v w) =
    ∑ i, ∑ j, (gram g x b)⁻¹ i j * B (b i) (b j) := by
  rw [C0404.trace_in_dual_frame g x B b b.coord (fun v => b.sum_repr v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : g.g x (∑ j, (gram g x b)⁻¹ i j • b j) = b.coord i := by
    apply b.ext
    intro k
    have h := congrArg (fun A : Matrix (Fin M.dim) (Fin M.dim) ℝ => A i k)
      (Matrix.nonsing_inv_mul (gram g x b)
        (isUnit_iff_ne_zero.mpr (gramPositive g x b).det_pos.ne'))
    simpa [Matrix.mul_apply,gram,Matrix.one_apply,Module.Basis.coord_apply,Finsupp.single_apply,
      LinearMap.sum_apply,eq_comm] using h
  have hh : sharp g x (b.coord i) = ∑ j, (gram g x b)⁻¹ i j • b j := by
    apply metric_ext g
    intro k
    rw [metricDual M,g.symm x (basis x k),he]
  simp only [hh,map_sum,map_smul,smul_eq_mul]

theorem tension_basis {u : M → N} (hu : Smooth M N u) (x : M) (b : Frame M x)
    (c : Cotangent N (u x)) :
    c (tension g h u x) = ∑ i, ∑ j, (gram g x b)⁻¹ i j *
      c (mapHessian g h u x (b i) (b j)) := by
  have e := trace_basis g x ((Bochner.MapFormula.H g h hu x).flip.compr₂ c) b
  simp only [tension,map_sum,map_smul,smul_eq_mul]
  exact e

theorem grad_smooth {e : M → ℝ} (he : ContMDiff M.model 𝓘(ℝ,ℝ) ∞ e) :
    VectorFieldOn M univ (gradient g e) := by
  let α : OneForm M := fun y => (mvfderiv M.model e y).toLinearMap
  have ha : CovectorFieldOn M univ α := fun V hv _ Y hY =>
    directional_smooth hv he.contMDiffOn hY
  exact raised_smooth g isOpen_univ ha

def scalarHess (e : M → ℝ) (x : M) (v w : Tangent M x) :=
  g.g x (leviCivita g (gradient g e) x v) w

theorem grad_eval (e : M → ℝ) (x : M) (v : Tangent M x) :
    g.g x (gradient g e x) v = d e x v := by
  rw [g.symm]
  exact metricDual M g x (mvfderiv M.model e x).toLinearMap v

theorem scalar_chain {u : M → N} (hu : Smooth M N u) {e : N → ℝ}
    (he : ContMDiff N.model 𝓘(ℝ,ℝ) ∞ e) {U : Set M} (ho : IsOpen U)
    {x : M} (hx : x ∈ U) {X Y : TangentField M} (hX : VectorFieldOn M U X)
    (hY : VectorFieldOn M U Y) :
    d e (u x) (mapHessian g h u x (X x) (Y x)) =
      d (act Y (e ∘ u)) x (X x) - d (e ∘ u) x (nabla g X Y x) -
      scalarHess h e (u x) (push u X x) (push u Y x) := by
  have hg := grad_smooth h he
  have hv := along_pull hu isOpen_univ (show MapsTo u U univ from fun _ _ => trivial) hg
  have hd := (along_metric h hu ho hx hv (along_push hu ho hY) X).2
  have hf (y : M) (v : Tangent M y) :
      d (e ∘ u) y v = d e (u y) (differential u y v) :=
    mfderiv_comp_apply y ((he _).mdifferentiableAt (by simp)) ((hu _).mdifferentiableAt (by simp)) v
  have eq : alongPair h (pull u (gradient h e)) (push u Y) = act Y (e ∘ u) := by
    funext y
    unfold alongPair Transport.Native.act
    rw [hf]
    exact grad_eval h e _ _
  rw [eq] at hd
  unfold alongPair at hd
  rw [alongD_pull h hu isOpen_univ (mem_univ (u x)) hg X] at hd
  rw [← second_eq g h hu ho hx hX hY,hf x]
  unfold Transport.Native.act at hd ⊢
  change _ = scalarHess h e (u x) (push u X x) (push u Y x) +
    h.g (u x) (gradient h e (u x)) (alongD u h X (push u Y) x) at hd
  rw [grad_eval] at hd
  simp only [secondForm,Pi.sub_apply,d,map_sub] at *
  unfold push Transport.pushed differential at *
  have alg (A B C D : ℝ) (e : A = B + C) : C - D = A - D - B := by rw [e]; ring
  exact alg _ _ _ _ hd

theorem chart_d (hc : Closed M) (a : M) {z : Model M}
    (hz : z ∈ (extChartAt M.model a).target) {f : M → ℝ}
    (hf : SmoothScalar ((extChartAt M.model a).symm z) f) (i : Ix M) :
    let y := (extChartAt M.model a).symm z
    d f y (coordField a i y) =
      fderiv ℝ (f ∘ (extChartAt M.model a).symm) z (Pi.single i 1) := by
  let c := (extChartAt M.model a).symm
  have ht := (openTarget hc a).mem_nhds hz
  have hd : MDifferentiableAt 𝓘(ℝ,Model M) M.model c z :=
    ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) a hz).contMDiffAt ht).mdifferentiableAt
      (by simp)
  have H := mfderiv_comp_apply z (hf.mdifferentiableAt (by simp)) hd (Pi.single i 1)
  erw [mfderiv_eq_fderiv] at H
  intro y
  erw [H]
  unfold d coordField Geometry.extend
  rw [coord_basis, Pi.basisFun_apply]
  erw [ContinuousLinearMap.inverse_eq (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hz)
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hz),
    mfderivWithin_of_mem_nhds (mem_of_superset ht (extChartAt_target_subset_range a))]
  rfl

theorem chart_d2 (hc : Closed M) (a : M) {z : Model M}
    (hz : z ∈ (extChartAt M.model a).target) {f : M → ℝ}
    (hf : ContMDiff M.model 𝓘(ℝ,ℝ) ∞ f) (i j : Ix M) :
    let y := (extChartAt M.model a).symm z
    d (Transport.Native.act (coordField a j) f) y (coordField a i y) =
      d2 (M := M) (f ∘ (extChartAt M.model a).symm) z i j := by
  intro y
  have ho := isOpen_extChartAt_source (I := M.model) a
  have hy := (extChartAt M.model a).map_target hz
  have hs : SmoothScalar y (Transport.Native.act (coordField a j) f) :=
    (directional_smooth ho hf.contMDiffOn (extend_smooth a (basis a j))).contMDiffAt (ho.mem_nhds hy)
  rw [chart_d hc a hz hs i]
  unfold d2
  apply congrArg (fun A : Model M →L[ℝ] ℝ => A (Pi.single i 1))
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(openTarget hc a).mem_nhds hz] with w hw
  exact chart_d hc a hw (hf _) j

theorem chart_time (hf : heatFlow g h I F) {t : ℝ} (ht : I ∈ 𝓝 t)
    {J : Set ℝ} (hu : UniqueDiffWithinAt ℝ J t) (x : M)
    {e : N → ℝ} (he : ContMDiff N.model 𝓘(ℝ,ℝ) ∞ e) :
    derivWithin (fun s => e (F s x)) J t = d e (F t x) (tension g h (F t) x) := by
  have hv := (curve_diff g h hf (mem_of_mem_nhds ht) x).mdifferentiableAt ht
  have he' := (he (F t x)).mdifferentiableAt (by simp)
  have hr := mfderiv_comp_apply t he' hv (1 : ℝ)
  erw [mfderiv_eq_fderiv] at hr
  have hd := mdifferentiableAt_iff_differentiableAt.mp (he'.comp t hv)
  rw [← hf.2 _ (mem_of_mem_nhds ht) x]
  unfold Geometry.velocity d
  rw [mfderivWithin_of_mem_nhds ht]
  exact (hd.hasDerivAt.hasDerivWithinAt.derivWithin hu).trans hr

def christoffel (a : M) (z : Model M) (i j k : Ix M) : ℝ :=
  let y := (extChartAt M.model a).symm z
  coframe a k y (nabla g (coordField a i) (coordField a j) y)

theorem christoffel_smooth (hc : Closed M) (a : M) {z : Model M}
    (hz : z ∈ (extChartAt M.model a).target) (i j k : Ix M) :
    ContDiffAt ℝ ∞ (fun w => christoffel g a w i j k) z := by
  have ho := isOpen_extChartAt_source (I := M.model) a
  have hy := (extChartAt M.model a).map_target hz
  have hs := coframe_smooth k _ ho Subset.rfl _ (nabla_smooth g ho
    (extend_smooth a (basis a i)) (extend_smooth a (basis a j)))
  exact contMDiffAt_iff_contDiffAt.mp ((hs.contMDiffAt (ho.mem_nhds hy)).comp z
    ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) a hz).contMDiffAt
      ((openTarget hc a).mem_nhds hz)))


theorem scalar_equation (hc : Closed M) (hf : heatFlow g h I F) {t : ℝ}
    (ht : I ∈ 𝓝 t) {J : Set ℝ} (hu : UniqueDiffWithinAt ℝ J t)
    (a : M) {z : Model M} (hz : z ∈ (extChartAt M.model a).target)
    {e : N → ℝ} (he : ContMDiff N.model 𝓘(ℝ,ℝ) ∞ e) :
    let y := (extChartAt M.model a).symm z
    let v := observed a F (fun _ => e)
    derivWithin (fun s => v (z,s)) J t =
      (∑ i, ∑ j, symbol g a z i j • d2 (M := M) (fun w => v (w,t)) z i j) +
      ∑ i, ∑ j, symbol g a z i j *
        (-(∑ k, christoffel g a z i j k * firstEntry M v k (z,t)) -
          scalarHess h e (F t y) (push (F t) (coordField a i) y)
            (push (F t) (coordField a j) y)) := by
  intro y v
  have hs := flow_slice g h hf (mem_of_mem_nhds ht)
  have ho := isOpen_extChartAt_source (I := M.model) a
  have hy : y ∈ (extChartAt M.model a).source := (extChartAt M.model a).map_target hz
  have hE := he.comp hs
  have hX (i) : VectorFieldOn M (extChartAt M.model a).source (coordField a i) :=
    extend_smooth a (basis a i)
  have heq (i) : adaptedBasis a y i = coordField a i y :=
    (HeatCoordinateConnection.coord_eq a i y hy).symm
  have hd (W : Tangent M y) : d (e ∘ F t) y W =
      ∑ k, coframe a k y W * firstEntry M v k (z,t) := by
    conv_lhs => rw [← coframe_span hy W]
    unfold d
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    change coframe a k y W * d (e ∘ F t) y (coordField a k y) = _
    exact congrArg (coframe a k y W * ·) (chart_d hc a hz (hE y) k)
  refine (chart_time g h hf ht hu y he).trans ?_
  refine (tension_basis g h hs y (adaptedBasis a y)
    (mfderiv N.model 𝓘(ℝ,ℝ) e (F t y)).toLinearMap).trans ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [heq i, heq j]
  change symbol g a z i j * d e (F t y)
    (mapHessian g h (F t) y (coordField a i y) (coordField a j y)) = _
  rw [scalar_chain g h hs he ho hy (hX i) (hX j),hd,chart_d2 hc a hz hE i j]
  simp only [smul_eq_mul,christoffel,v,observed,Function.comp_def,y]
  ring

end ScalarGeometry

section TargetCoordinates
structure Window (N : Manifold) where
  a : N
  w : N → ℝ
  c : N → Model N
  hw : ContMDiff N.model 𝓘(ℝ,ℝ) ∞ w
  hc : ContMDiff N.model 𝓘(ℝ,Model N) ∞ c
  pos : ∀ y, 0 ≤ w y
  range : ∀ y, c y ∈ (extChartAt N.model a).target
  active : ∀ y, w y ≠ 0 →
    y ∈ (extChartAt N.model a).source ∧ c =ᶠ[𝓝 y] (extChartAt N.model a)

theorem window_at (hn : Closed N) (a : N) : ∃ W : Window N, 0 < W.w a := by
  let := hn.1
  let c := extChartAt N.model a
  have hs : a ∈ c.source := mem_extChartAt_source _
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp ((openTarget hn a).mem_nhds (c.map_source hs))
  have hU : c.source ∩ c ⁻¹' Metric.ball (c a) r ∈ 𝓝 a :=
    inter_mem (extChartAt_source_mem_nhds a)
      ((continuousAt_extChartAt (I := N.model) a) (Metric.ball_mem_nhds _ hr))
  obtain ⟨K,hK,hKc,hKU⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨L,hL,hLc,hLK⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.mpr hK)
  obtain ⟨b,hb,hrb,hsb,he⟩ := exists_contMDiff_support_eq_eq_one_iff (n := ⊤)
    N.model isOpen_interior hLc hLK
  obtain ⟨w,hw,hws,hwp⟩ := (isOpen_interior (s := L)).exists_contMDiff_support_eq (n := ⊤)
    N.model
  let f := fun y => b y • c y + (1-b y) • c a
  have hz (y) (h : y ∉ K) : f y = c a := by
    have hz : y ∉ Function.support b := by rw [hsb]; exact fun hy => h (interior_subset hy)
    simp [f,Function.notMem_support.mp hz]
  have hf : ContMDiff N.model 𝓘(ℝ,Model N) ∞ f := by
    intro y
    by_cases hy : y ∈ K
    · have hc : ContMDiffAt N.model 𝓘(ℝ,Model N) ∞ c y :=
        contMDiffAt_extChartAt' (by simpa [c] using (hKU hy).1)
      exact ((hb y).smul hc).add ((contMDiffAt_const.sub (hb y)).smul contMDiffAt_const)
    · apply (contMDiffAt_const (c := c a)).congr_of_eventuallyEq
      filter_upwards [hKc.isOpen_compl.mem_nhds hy] with z h
      exact hz z h
  refine ⟨⟨a,w,f,hws,hf,hwp,?_,?_⟩,?_⟩
  · intro y
    by_cases hy : y ∈ K
    · have h := hrb (mem_range_self y)
      exact hsub ((convex_ball (c a) r) (hKU hy).2 (Metric.mem_ball_self hr)
        h.1 (sub_nonneg.mpr h.2) (by ring))
    · rw [hz y hy]
      exact c.map_source hs
  · intro y hy
    have hm : y ∈ interior L := hw ▸ (show y ∈ Function.support w from hy)
    refine ⟨(hKU (interior_subset (hLK (interior_subset hm)))).1,?_⟩
    filter_upwards [isOpen_interior.mem_nhds hm] with z hz'
    simp [f,(he z).mp (interior_subset hz'),c]
  · have ha : a ∈ Function.support w := by rw [hw]; exact mem_interior_iff_mem_nhds.mpr hL
    exact lt_of_le_of_ne (hwp a) (Ne.symm ha)


theorem finite_windows (hn : Closed N) :
    ∃ (s : Finset N) (W : s → Window N), ∀ y, 0 < ∑ i, (W i).w y := by
  let := hn.1
  choose W h using window_at hn
  let U := fun a : N => {y | 0 < (W a).w y}
  obtain ⟨s,hs⟩ := CompactSpace.elim_nhds_subcover U (fun a =>
    ((W a).hw.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (h a))))
  refine ⟨s,fun i => W i,fun y => ?_⟩
  obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp (show y ∈ ⋃ a ∈ s, U a by rw [hs]; trivial)
  exact Finset.sum_pos' (fun i _ => (W i).pos y) ⟨⟨i,hi⟩,Finset.mem_univ _,hy⟩

def hessEntry (e : N → ℝ) (a : N) (i j : Ix N) (z : Model N) :=
  let y := (extChartAt N.model a).symm z
  scalarHess h e y (coordField a i y) (coordField a j y)

theorem hessEntry_smooth (hn : Closed N) {e : N → ℝ} (he : ContMDiff N.model 𝓘(ℝ,ℝ) ∞ e)
    (a : N) (i j : Ix N) {z : Model N} (hz : z ∈ (extChartAt N.model a).target) :
    ContDiffAt ℝ ∞ (hessEntry h e a i j) z := by
  have ho := isOpen_extChartAt_source (I := N.model) a
  have hy := (extChartAt N.model a).map_target hz
  have hs := h.smooth _ ho _ _ (nabla_smooth h ho (extend_smooth a (basis a i))
    ((grad_smooth h he).mono (subset_univ _))) (extend_smooth a (basis a j))
  exact contMDiffAt_iff_contDiffAt.mp ((hs.contMDiffAt (ho.mem_nhds hy)).comp z
    ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) a hz).contMDiffAt
      ((openTarget hn a).mem_nhds hz)))

theorem window_hess (W : Window N) {e : N → ℝ} (he : ContMDiff N.model 𝓘(ℝ,ℝ) ∞ e)
    (y : N) (hy : W.w y ≠ 0) (v w : Tangent N y) :
    (∑ i, ∑ j, d (fun z => W.c z i) y v * d (fun z => W.c z j) y w *
      hessEntry h e W.a i j (W.c y)) = scalarHess h e y v w := by
  obtain ⟨hz,hc⟩ := W.active y hy
  have hcoord (i : Ix N) (u : Tangent N y) : d (fun z => W.c z i) y u = coframe W.a i y u := by
    have hp := projD (N := N) ((W.hc y).mdifferentiableAt (by simp)) i u
    have hd := hc.mfderiv_eq (I := N.model) (I' := 𝓘(ℝ,Model N))
    exact hp.trans (congrArg (fun L => L u i) hd)
  let L := leviLinear h (diff_of_smooth isOpen_univ (mem_univ y) (grad_smooth h he))
  have eq (i j) : hessEntry h e W.a i j (W.c y) =
      h.g y (L (coordField W.a i y)) (coordField W.a j y) := by
    unfold hessEntry
    rw [hc.eq_of_nhds,(extChartAt N.model W.a).left_inv hz]
    rfl
  change _ = h.g y (L v) w
  conv_rhs => rw [← coframe_span hz v,← coframe_span hz w]
  simp only [hcoord,eq,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring


abbrev Labels (N : Manifold) (σ : Type) := Unit ⊕ σ ⊕ (σ × Ix N)

variable {σ : Type} [Fintype σ]

def tests (W : σ → Window N) (e : N → ℝ) : Labels N σ → N → ℝ
  | .inl _ => e
  | .inr (.inl a) => (W a).w
  | .inr (.inr (a,i)) => fun y => (W a).c y i

theorem tests_smooth (W : σ → Window N) {e : N → ℝ} (he : ContMDiff N.model 𝓘(ℝ,ℝ) ∞ e)
    (i : Labels N σ) : ContMDiff N.model 𝓘(ℝ,ℝ) ∞ (tests W e i) := by
  rcases i with _|a|⟨a,i⟩
  · exact he
  · exact (W a).hw
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Ix N => ℝ) i).contMDiff.comp (W a).hc

def quadratic (W : σ → Window N) (e : N → ℝ) (q v w : Labels N σ → ℝ) : ℝ :=
  (∑ a, q (.inr (.inl a)) * ∑ i, ∑ j,
    v (.inr (.inr (a,i))) * w (.inr (.inr (a,j))) *
    hessEntry h e (W a).a i j (fun k => q (.inr (.inr (a,k))))) /
    (∑ a, q (.inr (.inl a)))

theorem quadratic_eval (W : σ → Window N) (hw : ∀ y, 0 < ∑ i, (W i).w y)
    {e : N → ℝ} (he : ContMDiff N.model 𝓘(ℝ,ℝ) ∞ e)
    (f : N → ℝ) (y : N) (v w : Tangent N y) :
    quadratic h W e (fun k => tests W f k y) (fun k => d (tests W f k) y v)
      (fun k => d (tests W f k) y w) = scalarHess h e y v w := by
  simp only [quadratic,tests]
  rw [div_eq_iff (hw y).ne',mul_comm,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : (W a).w y = 0
  · simp [ha]
  rw [window_hess h (W a) he y ha v w]

theorem quadratic_smooth (hn : Closed N) (W : σ → Window N) (hw : ∀ y, 0 < ∑ i, (W i).w y)
    {e : N → ℝ} (he : ContMDiff N.model 𝓘(ℝ,ℝ) ∞ e)
    (f : N → ℝ) (y : N)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (q v w : E → Labels N σ → ℝ) (hq : ContDiffAt ℝ ∞ q x)
    (hv : ContDiffAt ℝ ∞ v x) (hw' : ContDiffAt ℝ ∞ w x)
    (heq : ∀ i, q x i = tests W f i y) :
    ContDiffAt ℝ ∞ (fun p => quadratic h W e (q p) (v p) (w p)) x := by
  have H (a : σ) (i j : Ix N) : ContDiffAt ℝ ∞ (fun p =>
      hessEntry h e (W a).a i j (fun k => q p (.inr (.inr (a,k))))) x := by
    have hr : (fun k => q x (.inr (.inr (a,k)))) ∈ (extChartAt N.model (W a).a).target := by
      simp only [heq,tests]
      exact (W a).range y
    exact (hessEntry_smooth h hn he _ i j hr).comp (f := fun p k => q p (.inr (.inr (a,k))))
      x (by fun_prop)
  unfold quadratic
  apply ContDiffAt.div
  · fun_prop
  · fun_prop
  · simp only [heq,tests]; exact (hw y).ne'


variable {m : ℕ} (E : (Ix M ⊕ Labels N σ) ≃ Fin m)

def family (W : σ → Window N) (e : N → ℝ) (r : Fin m) (z : Model M) (y : N) : ℝ :=
  Sum.elim z (fun j => tests W e j y) (E.symm r)

def location (q : InputIndex M m → ℝ) : Model M :=
  fun i => q (.inl (E (.inl i)))

def values (q : InputIndex M m → ℝ) : Labels N σ → ℝ :=
  fun j => q (.inl (E (.inr j)))

def slopes (i : Ix M) (q : InputIndex M m → ℝ) : Labels N σ → ℝ :=
  fun j => q (.inr (E (.inr j),i))

def forcing (a : M) (W : σ → Window N) (e : N → ℝ) (r : Fin m)
    (q : InputIndex M m → ℝ) : ℝ :=
  Sum.elim (fun _ => 0) (fun l =>
    ∑ i, ∑ j, symbol g a (location E q) i j *
      (-(∑ k, christoffel g a (location E q) i j k * q (.inr (r,k))) -
        quadratic h W (tests W e l) (values E q) (slopes E i q) (slopes E j q))) (E.symm r)

theorem forcing_smooth (hc : Closed M) (hn : Closed N) (a : M)
    (W : σ → Window N) (hw : ∀ y, 0 < ∑ i, (W i).w y)
    {e : N → ℝ} (he : ContMDiff N.model 𝓘(ℝ,ℝ) ∞ e)
    (r : Fin m) (z : Model M) (hz : z ∈ (extChartAt M.model a).target) (y : N) w :
    ContDiffAt ℝ ∞ (forcing g h E a W e r) (jetData M N (family E W e) ((z,y),w)) := by
  let q := jetData M N (family E W e) ((z,y),w)
  have hx : location E q = z := by funext i; simp [location,q,jetData,family]
  have hy (i) : values E q i = tests W e i y := by simp [values,q,jetData,family]
  have hd : ContDiffAt ℝ ∞ (location E) q := by unfold location; fun_prop
  have ht : location E q ∈ (extChartAt M.model a).target := hx.symm ▸ hz
  unfold forcing
  cases E.symm r with
  | inl k => exact contDiffAt_const
  | inr l =>
    simp only [Sum.elim_inr]
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    apply ((symbol_smooth g hc a ht i j).comp q hd).mul
    apply ContDiffAt.sub
    · apply ContDiffAt.neg
      apply ContDiffAt.sum
      intro k _
      exact ((christoffel_smooth g hc a ht i j k).comp q hd).mul (by fun_prop)
    · exact quadratic_smooth h hn W hw (tests_smooth W he l) e y (values E) (slopes E i)
        (slopes E j) (by unfold values; fun_prop) (by unfold slopes; fun_prop)
        (by unfold slopes; fun_prop) hy

theorem family_left (W : σ → Window N) (e : N → ℝ) (i : Ix M) :
    family E W e (E (.inl i)) = fun z _ => z i := by
  funext z y
  simp [family]

theorem family_right (W : σ → Window N) (e : N → ℝ) (i : Labels N σ) :
    family E W e (E (.inr i)) = fun _ => tests W e i := by
  funext z y
  simp [family]

theorem observed_slope (hc : Closed M) (hf : heatFlow g h I F) (a : M) {z : Model M}
    (hz : z ∈ (extChartAt M.model a).target) {t : ℝ} (ht : t ∈ I)
    {e : N → ℝ} (he : ContMDiff N.model 𝓘(ℝ,ℝ) ∞ e) (i : Ix M) :
    let y := (extChartAt M.model a).symm z
    firstEntry M (observed a F (fun _ => e)) i (z,t) =
      d e (F t y) (push (F t) (coordField a i) y) := by
  intro y
  have hu := flow_slice g h hf ht
  exact (chart_d hc a hz ((he.comp hu) y) i).symm.trans
    (mfderiv_comp_apply y ((he _).mdifferentiableAt (by simp))
      ((hu _).mdifferentiableAt (by simp)) _)

theorem axis_second (M : Manifold) (z : Model M) (k i j : Ix M) :
    d2 (M := M) (fun w => w k) z i j = 0 := by
  have h (y : Model M) : fderiv ℝ (fun w : Model M => w k) y =
      (ContinuousLinearMap.proj k : Model M →L[ℝ] ℝ) :=
    (ContinuousLinearMap.proj k : Model M →L[ℝ] ℝ).fderiv
  simp [d2,h]


theorem family_solves (hc : Closed M) (hf : heatFlow g h I F) (a : M)
    (W : σ → Window N) (hw : ∀ y, 0 < ∑ i, (W i).w y)
    {e : N → ℝ} (he : ContMDiff N.model 𝓘(ℝ,ℝ) ∞ e)
    (D : Set (Model M)) (hD : D ⊆ (extChartAt M.model a).target)
    (J : Set ℝ) (hJ : UniqueDiffOn ℝ J) (htime : ∀ t ∈ J, I ∈ 𝓝 t) :
    let v := fun i => observed a F (family E W e i)
    solves (M := M) D J (principal M m (symbol g a)) v
      (sourceTerm M (forcing g h E a W e) v) := by
  intro v z hz t ht r
  have ht' := htime t ht
  let y := (extChartAt M.model a).symm z
  let q := fun j => firstJet M v j (z,t)
  have hx : location E q = z := by
    funext i
    change observed a F (family E W e (E (.inl i))) (z,t) = z i
    rw [family_left]
    rfl
  have hy : values E q = fun k => tests W e k (F t y) := by
    funext k
    change observed a F (family E W e (E (.inr k))) (z,t) = _
    rw [family_right]
    rfl
  have hd (i : Ix M) : slopes E i q =
      fun k => d (tests W e k) (F t y) (push (F t) (coordField a i) y) := by
    funext k
    change firstEntry M (observed a F (family E W e (E (.inr k)))) i (z,t) = _
    rw [family_right]
    exact observed_slope g h hc hf a (hD hz) (mem_of_mem_nhds ht') (tests_smooth W he k) i
  simp only [principal,zero_mul,Finset.sum_const_zero,add_zero]
  change _ = _ + forcing g h E a W e r q
  obtain ⟨k,rfl⟩ := E.surjective r
  cases k with
  | inl k =>
    have hleft : v (E (.inl k)) = fun p => p.1 k := by
      unfold v
      rw [family_left]
      rfl
    simp [hleft,forcing,axis_second]
  | inr l =>
    have hright : v (E (.inr l)) = observed a F (fun _ => tests W e l) := by
      unfold v
      rw [family_right]
    rw [hright]
    simp only [forcing,E.symm_apply_apply,Sum.elim_inr,hx,hy,hd,
      quadratic_eval h W hw (tests_smooth W he l)]
    have hg (k : Ix M) : q (.inr (E (.inr l),k)) =
        firstEntry M (observed a F (fun _ => tests W e l)) k (z,t) :=
      congrArg (fun f => firstEntry M f k (z,t)) hright
    simp only [hg]
    exact scalar_equation g h hc hf ht' (hJ t ht) a (hD hz) (tests_smooth W he l)

end TargetCoordinates

theorem coordinate_equation (hc : Closed M) (hn : Closed N) (hf : heatFlow g h I F) :
    CoordinateEquation g I F := by
  intro a e he
  obtain ⟨s,W,hw⟩ := finite_windows hn
  let E := Fintype.equivFin (Ix M ⊕ Labels N s)
  refine ⟨_,family E W e,forcing g h E a W e,?_,?_,forcing_smooth g h E hc hn a W hw he,
    family_solves g h E hc hf a W hw he⟩
  · intro r
    obtain ⟨i,rfl⟩ := E.surjective r
    rcases i with i|j
    · exact Or.inl ⟨i,family_left E W e i⟩
    · exact Or.inr ⟨_,tests_smooth W he j,family_right E W e j⟩
  · exact ⟨E (.inr (.inl ())),family_right E W e (.inl ())⟩

theorem derivative : derivativeSpec :=
  derivative_of_coordinateEquation fun hc hn g h _ _ hf => coordinate_equation g h hc hn hf

end IndexGeometry.GEO12.MapHeatBounds
