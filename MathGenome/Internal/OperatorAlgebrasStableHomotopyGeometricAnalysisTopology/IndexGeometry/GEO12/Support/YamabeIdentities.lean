import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricVariation
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpatialTimeDerivative
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Conformal
import Mathlib.Geometry.Manifold.Algebra.Structures
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeIdentities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open scoped Manifold ContDiff Topology
open Filter Set
namespace IndexGeometry.GEO12.Yamabe
open Geometry
set_option maxHeartbeats 800000
variable {M : Manifold} {P : ChartPartition M} {I : Set ℝ}
  {g₀ : RiemannianMetric M} {g : ℝ → RiemannianMetric M} {u : ℝ → M → ℝ}

lemma zeroRate {f : ℝ → ℝ} (hi : I.OrdConnected)
    (hf : ∀ t ∈ I, HasDerivWithinAt f 0 I t) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    f t = f s := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : ℝ)) (C := 0) hf (by simp) (convex_iff_ordConnected.mpr hi) hs ht
  simpa [sub_eq_zero] using h

lemma powerRate {f : ℝ → ℝ} {t b : ℝ} (hp : 0 < f t)
    (hf : HasDerivWithinAt f (b * f t) I t) (k : ℝ) :
    HasDerivWithinAt (fun s => f s ^ k) (k * b * f t ^ k) I t := by
  convert hf.rpow_const (p := k) (.inl hp.ne') using 1
  rw [Real.rpow_sub_one hp.ne']
  field_simp

lemma dimPos {n : ℕ} (hn : 3 ≤ n) : 0 < (n : ℝ) - 2 :=
  sub_pos.mpr (by exact_mod_cast (show 2 < n from hn))

lemma exponents {n : ℕ} (hn : 3 ≤ n) : c n * (4 / ((n : ℝ) - 2)) = 1 := by
  have h := (dimPos hn).ne'
  unfold c
  field_simp

lemma slice (hu : factor I g₀ g u) {t} (ht : t ∈ I) : ScalarOn M univ (u t) := by
  exact hu.1.comp (f := fun x : M => (t,x)) (contMDiffOn_const.prodMk contMDiffOn_id)
    (fun x hx => ⟨ht,hx⟩)

lemma smoothFromFactor (hu : factor I g₀ g u) : smoothMetrics I g := by
  intro U ho X Y hX hY z hz
  have h := hu.1 z ⟨hz.1,mem_univ _⟩
  have hp : ContDiffAt ℝ ∞ (fun y : ℝ => y ^ (4 / ((M.dim : ℝ) - 2) : ℝ)) (u z.1 z.2) :=
    contDiffAt_id.rpow_const_of_ne (hu.2.2 _ hz.1 _).1.ne'
  have hh := (hp.comp_contMDiffWithinAt (f := fun z : ℝ × M => u z.1 z.2) (x := z) h).mono (Set.prod_mono (Subset.refl I) (subset_univ U))
  have h0 : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun w : ℝ × M => g₀.g w.2 (X w.2) (Y w.2)) (I ×ˢ U) :=
    (g₀.smooth U ho X Y hX hY).comp contMDiffOn_snd (fun _ hw => hw.2)
  exact (hh.mul (h0 z hz)).congr_of_mem (fun w hw => (hu.2.2 _ hw.1 _).2 _ _) hz

lemma recoverODE (hu : factor I g₀ g u) (hn : 3 ≤ M.dim) (hd : factorODE P I g u)
    (t : ℝ) (ht : t ∈ I) (x : M) (v w : Tangent M x) :
    HasDerivWithinAt (fun s => (g s).g x v w)
      (-(scalar (g t) x - r P (g t)) * (g t).g x v w) I t := by
  have h := (powerRate (hu.2.2 t ht x).1 (hd t ht x)
    (4 / ((M.dim : ℝ) - 2))).mul_const (g₀.g x v w)
  rw [(hu.2.2 t ht x).2 v w]
  convert h.congr (fun s hs => (hu.2.2 s hs x).2 v w) ((hu.2.2 t ht x).2 v w) using 1
  have he := exponents hn
  linear_combination (scalar (g t) x - r P (g t)) * (u t x ^ (4 / ((M.dim : ℝ) - 2) : ℝ)) *
    g₀.g x v w * he

lemma atZero (hu : factor I g₀ g u) (h0 : 0 ∈ I) : g 0 = g₀ := by
  have he : (g 0).g = g₀.g := by
    funext x
    ext v w
    rw [(hu.2.2 0 h0 x).2, hu.2.1, Real.one_rpow, one_mul]
  generalize g 0 = G at he ⊢
  cases G
  cases g₀
  cases he
  rfl

lemma ratio {A B : ℝ → ℝ} (hI : I.OrdConnected) (h0 : 0 ∈ I)
    (hb : ∀ t, 0 < B t) (k : ℝ → ℝ)
    (hA : ∀ t ∈ I, HasDerivWithinAt A (k t * A t) I t)
    (hB : ∀ t ∈ I, HasDerivWithinAt B (k t * B t) I t)
    (t : ℝ) (ht : t ∈ I) : A t = B t / B 0 * A 0 := by
  have he : A t / B t = A 0 / B 0 := by
    apply zeroRate (f := fun t => A t / B t) hI _ h0 ht
    intro s hs
    convert (hA s hs).div (hB s hs) (hb s).ne' using 1
    ring
  rw [div_eq_iff (hb t).ne'] at he
  rw [he]
  ring

lemma inversePowerRate {f : ℝ → ℝ} {t b k : ℝ} (hk : k ≠ 0)
    (ht : t ∈ I) (hp : ∀ s ∈ I, 0 < f s)
    (hf : HasDerivWithinAt (fun s => f s ^ k) (k * b * f t ^ k) I t) :
    HasDerivWithinAt f (b * f t) I t := by
  have h := powerRate (f := fun s => f s ^ k) (Real.rpow_pos_of_pos (hp t ht) k) hf k⁻¹
  have e (s) (hs : s ∈ I) : f s = (f s ^ k) ^ k⁻¹ := by
    rw [← Real.rpow_mul (hp s hs).le, mul_inv_cancel₀ hk, Real.rpow_one]
  convert h.congr e (e t ht) using 1
  rw [← e t ht, inv_mul_cancel_left₀ hk]

open Transport.Native

lemma smoothRatio (hg : smoothMetrics I g) {F : ℝ → M → ℝ}
    (hF : ∀ t ∈ I, ∀ x v w, (g t).g x v w = F t x * g₀.g x v w)
    (hn : 3 ≤ M.dim) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => F z.1 z.2) (I ×ˢ univ) := by
  rintro ⟨t,x⟩ hz
  let v := basis x ⟨0,by omega⟩
  let X := extend x v
  let U := (extChartAt M.model x).source
  have ho : IsOpen U := isOpen_extChartAt_source x
  have hx : x ∈ U := mem_extChartAt_source x
  have hs : VectorFieldOn M U X := extend_smooth x v
  have ha := hg U ho X X hs hs
  let B := fun z : ℝ × M => g₀.g z.2 (X z.2) (X z.2)
  have hb : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞ B (I ×ˢ U) :=
    (g₀.smooth U ho X X hs hs).comp contMDiffOn_snd (fun _ hw => hw.2)
  have hne : B (t,x) ≠ 0 := by
    dsimp [B, X]
    rw [extend_self]
    exact (g₀.positive _ _ ((basis x).ne_zero _)).ne'
  have hmem : (t,x) ∈ I ×ˢ U := ⟨hz.1,hx⟩
  have H := (ha _ hmem).div₀ (hb _ hmem) hne
  have hsub : I ×ˢ U ∈ 𝓝[I ×ˢ (univ : Set M)] (t,x) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds (ho.mem_nhds hx))] with y hy h
    exact ⟨hy.1,h⟩
  apply (H.mono_of_mem_nhdsWithin hsub).congr_of_eventuallyEq_of_mem _ hz
  filter_upwards [hsub, nhdsWithin_le_of_mem hsub
    ((hb _ hmem).continuousWithinAt.eventually_ne hne)] with y hy h
  exact (eq_div_iff h).mpr (hF _ hy.1 _ _ _).symm

lemma makeFactor (h : flow P I g₀ g) : ∃ u, factor I g₀ g u ∧ factorODE P I g u := by
  obtain ⟨_, hn, h0, hi, _, _, hs, rfl, hd⟩ := h
  let v := fun x : M => basis x ⟨0,by omega⟩
  let B := fun x : M => fun t : ℝ => (g t).g x (v x) (v x)
  let F := fun t x => B x t / B x 0
  have hb (x : M) (t : ℝ) : 0 < B x t := (g t).positive x _ ((basis x).ne_zero _)
  have hp (t : ℝ) (x : M) : 0 < F t x := div_pos (hb x t) (hb x 0)
  have he (t) (ht : t ∈ I) (x : M) (a b : Tangent M x) :
      (g t).g x a b = F t x * (g 0).g x a b :=
    ratio (A := fun s => (g s).g x a b) hi h0 (hb x)
      (fun s => -(scalar (g s) x - r P (g s))) (fun s h => hd s h x a b)
      (fun s h => hd s h x (v x) (v x)) t ht
  refine ⟨fun t x => F t x ^ c M.dim, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    have hh : ContDiffAt ℝ ∞ (fun y : ℝ => y ^ c M.dim) (F z.1 z.2) :=
      contDiffAt_id.rpow_const_of_ne (hp _ _).ne'
    exact hh.comp_contMDiffWithinAt (x := z) (f := fun w : ℝ × M => F w.1 w.2)
      (smoothRatio hs he hn z hz)
  · intro x
    simp only [F, div_self (hb x 0).ne', Real.one_rpow]
  · intro t ht x
    refine ⟨Real.rpow_pos_of_pos (hp t x) _, fun a b => ?_⟩
    rw [← Real.rpow_mul (hp _ _).le, exponents hn, Real.rpow_one, he t ht]
  · intro t ht x
    have hh : HasDerivWithinAt (fun s => F s x)
        (-(scalar (g t) x - r P (g t)) * F t x) I t := by
      unfold F
      rw [← mul_div_assoc]
      exact (hd t ht x (v x) (v x)).div_const _
    convert powerRate (f := fun s => F s x) (hp t x) hh (c M.dim) using 1
    ring

lemma critical {n : ℕ} (hn : 3 ≤ n) : Conformal.p n = q n := by
  have h := (dimPos hn).ne'
  unfold Conformal.p q p
  field_simp
  ring

section

lemma factorEquations (hn : 3 ≤ M.dim) (hu : factor I g₀ g u) :
    factorODE P I g u ↔ powerPDE P I g₀ g u := by
  have e (t) (ht : t ∈ I) (x : M) :
      p M.dim * c M.dim * (a M.dim * laplacian g₀ (u t) x -
        scalar g₀ x * u t x + r P (g t) * (u t x) ^ p M.dim) =
      p M.dim * (-c M.dim * (scalar (g t) x - r P (g t))) * (u t x) ^ p M.dim := by
    have h := Conformal.curvature M hn g₀ (g t) (u t) (slice hu ht)
      (fun y => (hu.2.2 t ht y).1) (fun y => (hu.2.2 t ht y).2) x
    rw [critical hn, q, add_sub_cancel_right] at h
    change scalar (g t) x * u t x ^ p M.dim =
      -a M.dim * laplacian g₀ (u t) x + scalar g₀ x * u t x at h
    linear_combination p M.dim * c M.dim * h
  constructor
  · intro hd t ht x
    rw [e t ht x]
    exact powerRate (f := fun s => u s x) (hu.2.2 t ht x).1 (hd t ht x) _
  · intro hd t ht x
    have h := hd t ht x
    rw [e t ht x] at h
    have hp : 0 < p M.dim := div_pos (by positivity) (dimPos hn)
    exact inversePowerRate (f := fun s => u s x) hp.ne' ht
      (fun s hs => (hu.2.2 s hs x).1) h

theorem reduction : Specs.IndexGeometry.GEO12.Yamabe.reduction := by
  intro M P I g₀ g h
  obtain ⟨u,hu,hd⟩ := makeFactor h
  exact ⟨u,hu,hd,(factorEquations h.2.1 hu).mp hd⟩

theorem recovery : Specs.IndexGeometry.GEO12.Yamabe.recovery := by
  intro M P I g₀ g u hc hn h0 hi hsub ht hu h
  exact ⟨hc, hn, h0, hi, hsub, ht, smoothFromFactor hu, atZero hu h0,
    recoverODE hu hn (h.elim id (factorEquations hn hu).mpr)⟩
end

section Integrals
open MeasureTheory
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M]

lemma measureRep (P : ChartPartition M) (G : RiemannianMetric M) :
    ∃ μ : Measure M, IsFiniteMeasure μ ∧ ∀ f : M → ℝ, Continuous f →
      integral P G f = ∫ x, f x ∂μ := by
  obtain ⟨μ,_,hfin,he,_⟩ := P202.Geometry.RiemannianVolume.measure_chart_exists (Transport.metric G)
  refine ⟨μ, ⟨hfin univ isCompact_univ⟩, fun f hf => ?_⟩
  let F : CompactlySupportedContinuousMap M ℝ := ⟨⟨f,hf⟩, HasCompactSupport.of_compactSpace _⟩
  exact (Support.Integration.volumeComparison M G _ (Transport.pairing_eq G) P F).symm.trans
    (he F).symm

lemma divergenceZero (hc : Closed M) (P : ChartPartition M) (G : RiemannianMetric M)
    {X : TangentField M} (hx : VectorFieldOn M univ X) :
    integral P G (divergence G X) = 0 := by
  let A : P202.ConnectionData.Field M.presentation :=
    ⟨Transport.field X, fun x => (Transport.smooth_genome isOpen_univ X).mp hx x (mem_univ x)⟩
  have hs : IsCompact (SmoothManifolds.ModelData.sectionSupport A.val) :=
    isClosed_closure.isCompact
  obtain ⟨F,hF,he⟩ := P202.Geometry.DivergenceGreen.divergence_boundaryless
    (Transport.metric G) _ (Transport.isLeviCivita G)
    ((Support.Integration.boundary_eq M).trans hc.2) A hs
  rw [Support.Integration.volumeComparison M G _ (Transport.pairing_eq G) P F] at he
  have eq := Support.Integration.divergenceComparison M G _ (Transport.pairing_eq G)
    (Transport.connection G) A X (fun x => Transport.pointDerivative_eq G isOpen_univ hx (mem_univ x))
  simp_rw [hF, eq] at he
  exact he

lemma integralRate (P : ChartPartition M) (G : RiemannianMetric M)
    {F D : ℝ → M → ℝ} (hi : Convex ℝ I)
    (hf : ∀ s ∈ I, Continuous (F s))
    (hd : ContinuousOn (fun z : ℝ × M => D z.1 z.2) (I ×ˢ univ))
    (hr : ∀ s ∈ I, ∀ x, HasDerivWithinAt (fun r => F r x) (D s x) I s)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s => integral P G (F s)) (integral P G (D t)) I t := by
  have hdt : Continuous (D t) := continuousOn_univ.mp
    (hd.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht,hx⟩))
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hdt.continuousOn
  obtain ⟨U,ho,hu⟩ := continuousOn_iff'.mp hd.norm (Iio (C+1)) isOpen_Iio
  have sub : ({t} : Set ℝ) ×ˢ (univ : Set M) ⊆ U := by
    rintro ⟨s,x⟩ ⟨rfl : s = t,hx⟩
    exact (show (s,x) ∈ U ∩ (I ×ˢ univ) by
      rw [← hu]
      exact ⟨lt_of_le_of_lt (hC x hx) (lt_add_one _),ht,hx⟩).1
  obtain ⟨V,W,hv,_,hv',hw',hvw⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ ho sub
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (hv' (mem_singleton t)))
  obtain ⟨μ,hμ,he⟩ := measureRep P G
  have hint (s) (hs : s ∈ I) : Integrable (F s) μ :=
    (hf s hs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hasDerivWithinAt_iff_tendsto_slope, he _ hdt]
  let L := 𝓝[I \ {t}] t
  let S := fun s x => slope (fun r => F r x) t s
  have hm : ∀ᶠ s in L, s ∈ I \ {t} := self_mem_nhdsWithin
  have hlim : Tendsto (fun s => ∫ x, S s x ∂μ) L (𝓝 (∫ x, D t x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C + 1) _ _
      (integrable_const _)
    · exact ae_of_all _ fun x => hasDerivWithinAt_iff_tendsto_slope.mp (hr t ht x)
    · filter_upwards [hm] with s hs
      simp only [S, slope_def_field]
      exact (((hint s hs.1).sub (hint t ht)).div_const _).aestronglyMeasurable
    · filter_upwards [hm, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hε)] with s hs hb
      apply ae_of_all
      intro x
      simp only [S, slope_def_field, norm_div]
      apply (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs.2))).mpr
      apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r => F r x) (f' := fun r => D r x)
        (fun r h => (hr r h.1 x).mono inter_subset_left) _
        (hi.inter (convex_ball t ε)) ⟨ht,Metric.mem_ball_self hε⟩ ⟨hs.1,hb⟩
      intro r h
      have hru : (r,x) ∈ U ∩ (I ×ˢ univ) :=
        ⟨hvw ⟨hball h.2,hw' (mem_univ x)⟩,h.1,mem_univ _⟩
      rw [← hu] at hru
      exact le_of_lt hru.1
  apply hlim.congr'
  filter_upwards [hm] with s hs
  simp only [S, slope_def_field, integral_div, integral_sub (hint s hs.1) (hint t ht),
    he _ (hf s hs.1), he _ (hf t ht)]
end Integrals

abbrev Joint (I : Set ℝ) (F : ℝ → M → ℝ) := ContMDiffOn
  (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => F z.1 z.2) (I ×ˢ univ)

section
open Support.SpatialTimeDerivative
open private chartSmooth timeRate pull uniqueDomain from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpatialTimeDerivative

lemma jointRate {F D : ℝ → M → ℝ} (hi : Convex ℝ I) (hn : I.Nontrivial)
    (hf : Joint I F) (hr : ∀ s ∈ I, ∀ x, HasDerivWithinAt (fun r => F r x) (D s x) I s) :
    Joint I D := by
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  have hu := uniqueDiffOn_convex hi (hi.nontrivial_iff_nonempty_interior.mp hn)
  let e := extChartAt M.model x
  have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ e x :=
    contMDiffAt_extChartAt' (mem_chart_source _ _)
  have hq : ContMDiffAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ × Model M) ∞
      (fun p : ℝ × M => (p.1,e p.2)) (t,x) :=
    contMDiffAt_fst.prodMk_space (he.comp (t,x) contMDiffAt_snd)
  have hd := (chartSmooth isOpen_univ hf ht hx (mem_extChartAt_source x)).fderivWithin_right
    (m := ∞) (uniqueDomain M hi hn) (by simp) ⟨ht,mem_range_self _⟩
  have hc := hd.contMDiffWithinAt.comp (t,x) (hq.contMDiffWithinAt (s := I ×ˢ univ))
    (by intro p hp; exact ⟨hp.1,mem_range_self _⟩)
  apply (hc.clm_apply (contMDiffWithinAt_const (c := ((1 : ℝ),(0 : Model M))))).congr_of_eventuallyEq_of_mem _ ⟨ht,hx⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (continuous_snd.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := M.model) x).mem_nhds (mem_extChartAt_source x)))] with z hz he'
  have h := timeRate (S := range M.model) (z := e z.2) (mem_range_self _)
    ((chartSmooth isOpen_univ hf hz.1 hz.2 he').differentiableWithinAt (by simp)).hasFDerivWithinAt
  dsimp only [Function.comp_apply, e]
  rw [← h.derivWithin (hu _ hz.1), ← (hr _ hz.1 z.2).derivWithin (hu _ hz.1)]
  simp only [pull, e, (extChartAt M.model x).left_inv he']
end

open TensorCalculus
lemma jointLap (G : RiemannianMetric M) (hi : Convex ℝ I) (hu : factor I g₀ g u) :
    Joint I (fun t => laplacian G (u t)) := by
  rintro ⟨t,x⟩ hz
  let U := (extChartAt M.model x).source
  have ho : IsOpen U := isOpen_extChartAt_source x
  have hx : x ∈ U := mem_extChartAt_source x
  let X := coordField x
  let Y := fun i => raised G (coframe x i)
  have hX (i) : VectorFieldOn M U (X i) := extend_smooth x _
  have hY (i) : VectorFieldOn M U (Y i) := raised_smooth G ho (coframe_smooth i)
  have h := hu.1.mono (Set.prod_mono (Subset.refl I) (subset_univ U))
  have hH (i : Fin M.dim) : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Conformal.Hess G (u p.1) p.2 (X i p.2) (Y i p.2)) (I ×ˢ U) := by
    have h1 := Support.SpatialTimeDerivative.spatialSmooth (F := u) ho hi h (hY i)
    have h2 := Support.SpatialTimeDerivative.spatialSmooth
      (F := fun t => act (Y i) (u t)) ho hi h1 (hX i)
    have h3 := Support.SpatialTimeDerivative.spatialSmooth (F := u) ho hi h
      (nabla_smooth G ho (hX i) (hY i))
    apply (h2.sub h3).congr
    intro z hz
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans
      (Conformal.twice_f G ho hz.2 (slice hu hz.1) (hX i) (hY i)).symm))
  have hsub : I ×ˢ U ∈ 𝓝[I ×ˢ (univ : Set M)] (t,x) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds (ho.mem_nhds hx))] with y hy h
    exact ⟨hy.1,h⟩
  have hh := ContMDiffWithinAt.sum (t := Finset.univ) (f := fun i (p : ℝ × M) => Conformal.Hess G (u p.1) p.2 (X i p.2) (Y i p.2)) (fun i _ => hH i (t,x) ⟨hz.1,hx⟩)
  apply (hh.mono_of_mem_nhdsWithin hsub).congr_of_eventuallyEq_of_mem _ hz
  filter_upwards [hsub] with z hz
  let A := leviLinear G (diff_of_smooth isOpen_univ (mem_univ z.2)
    (Conformal.grad_smooth G (slice hu hz.1)))
  refine (trace_chart G hz.2 A).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (metricDual M G z.2 (coframe x i z.2) (A (X i z.2))).symm

lemma jointPow (hu : factor I g₀ g u) (k : ℝ) :
    Joint I (fun s x => u s x ^ k) := by
  intro z hz
  have h : ContDiffAt ℝ ∞ (fun y : ℝ => y ^ k) (u z.1 z.2) :=
    contDiffAt_id.rpow_const_of_ne (hu.2.2 _ hz.1 _).1.ne'
  exact h.comp_contMDiffWithinAt (f := fun w : ℝ × M => u w.1 w.2) (x := z) (hu.1 _ hz)

lemma jointScalar (hi : Convex ℝ I) (hn : 3 ≤ M.dim) (hu : factor I g₀ g u) :
    Joint I (fun t => scalar (g t)) := by
  have h0 : Joint (M := M) I (fun _ => scalar g₀) :=
    (Conformal.scalar_smooth g₀).comp contMDiffOn_snd (fun _ hz => hz.2)
  have ha : Joint (M := M) I (fun _ _ => -a M.dim) := contMDiffOn_const
  have hh := ((ha.mul (jointLap g₀ hi hu)).add (h0.mul hu.1)).div₀ (jointPow hu (p M.dim))
    (fun z hz => (Real.rpow_pos_of_pos (hu.2.2 _ hz.1 _).1 _).ne')
  apply hh.congr
  intro z hz
  apply (eq_div_iff (Real.rpow_pos_of_pos (hu.2.2 _ hz.1 _).1 _).ne').mpr
  have he := Conformal.curvature M hn g₀ (g z.1) (u z.1) (slice hu hz.1)
    (fun y => (hu.2.2 _ hz.1 y).1) (fun y => (hu.2.2 _ hz.1 y).2) z.2
  rw [critical hn, q, add_sub_cancel_right] at he
  exact he

lemma integralChange (P : ChartPartition M) (hn : 3 ≤ M.dim) (hu : factor I g₀ g u)
    {t : ℝ} (ht : t ∈ I) (F : M → ℝ) :
    integral P (g t) F = integral P g₀ (fun x => F x * u t x ^ q M.dim) := by
  have hd (b x : M) : coordinateDensity (g t) b x =
      (u t x) ^ q M.dim * coordinateDensity g₀ b x := by
    let A (G : RiemannianMetric M) := Matrix.of fun i j =>
      G.g x (chartFrame b x i) (chartFrame b x j)
    have he : A (g t) = Conformal.scale M.dim (u t x) • A g₀ := by
      ext i j
      exact (hu.2.2 t ht x).2 _ _
    have hp := (hu.2.2 t ht x).1
    have hs : 0 < Conformal.scale M.dim (u t x) := Real.rpow_pos_of_pos hp _
    change Real.sqrt (A (g t)).det = _ * Real.sqrt (A g₀).det
    rw [he, Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (pow_nonneg hs.le _),
      Conformal.scale_volume hp, critical hn]
  simp only [integral, hd, mul_assoc]

lemma movingRate (h : flow P I g₀ g) {F D : ℝ → M → ℝ} (hf : Joint I F)
    (hr : ∀ s ∈ I, ∀ x, HasDerivWithinAt (fun r => F r x) (D s x) I s)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s => integral P (g s) (F s))
      (integral P (g t) (fun x => D t x - (M.dim : ℝ) / 2 *
        (scalar (g t) x - r P (g t)) * F t x)) I t := by
  obtain ⟨u, hu, hd⟩ := makeFactor h
  obtain ⟨hc,hn,h0,hi,_,⟨b,hb,hpos⟩,_⟩ := h
  let _ := hc.1
  have hI := convex_iff_ordConnected.mpr hi
  have hnt : I.Nontrivial := ⟨0,h0,b,hb,hpos.ne⟩
  let W := fun s x => u s x ^ q M.dim
  let A := fun s x => F s x * W s x
  let B := fun s x => (D s x - (M.dim : ℝ) / 2 *
        (scalar (g s) x - r P (g s)) * F s x) * W s x
  have ha : Joint I A := hf.mul (jointPow hu _)
  have hq : q M.dim * c M.dim = (M.dim : ℝ) / 2 := by
    rw [← critical hn]
    have hp := (dimPos hn).ne'
    unfold Conformal.p c
    field_simp
    norm_num
  have he (s) (hs : s ∈ I) (x : M) :
      HasDerivWithinAt (fun r => A r x) (B s x) I s := by
    have hw := powerRate (f := fun r => u r x) (hu.2.2 s hs x).1 (hd s hs x) (q M.dim)
    convert (hr s hs x).mul hw using 1
    dsimp only [B,W]
    rw [← hq]
    ring
  have ha' (s) (hs : s ∈ I) : Continuous (A s) := continuousOn_univ.mp
    (ha.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨hs,hx⟩))
  have hB := jointRate hI hnt ha he
  rw [integralChange P hn hu ht]
  exact (integralRate P g₀ hI ha' hB.continuousOn he ht).congr
    (fun s hs => integralChange P hn hu hs _) (integralChange P hn hu ht _)

section
open MeasureTheory
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable [CompactSpace M]

lemma centered (P : ChartPartition M) (G : RiemannianMetric M) :
    integral P G (fun x => scalar G x - r P G) = 0 := by
  obtain ⟨μ,hμ,he⟩ := measureRep P G
  have hs := Conformal.smooth_cont (Conformal.scalar_smooth G)
  have hi := hs.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  rw [he (fun x => scalar G x - r P G) (hs.sub continuous_const)]
  unfold r volume
  rw [he _ hs, he (fun _ => 1) continuous_const,
    integral_sub hi (integrable_const _), integral_const, integral_const]
  simp only [smul_eq_mul, mul_one]
  by_cases hm : μ = 0
  · simp [hm]
  have hn : μ.real univ ≠ 0 := by
    simp [Measure.real, ENNReal.toReal_eq_zero_iff, hm, measure_ne_top]
  field_simp
  ring

lemma centeredMultiple (P : ChartPartition M) (G : RiemannianMetric M) (b : ℝ) :
    integral P G (fun x => b * (scalar G x - r P G)) = 0 := by
  obtain ⟨μ,hμ,he⟩ := measureRep P G
  have hs := (Conformal.smooth_cont (Conformal.scalar_smooth G)).sub (continuous_const (y := r P G))
  rw [he (fun x => b * (scalar G x - r P G)) (continuous_const.mul hs), integral_const_mul, ← he (fun x => scalar G x - r P G) hs, centered, mul_zero]
end

lemma volumeFixed (h : flow P I g₀ g) {t : ℝ} (ht : t ∈ I) :
    volume P (g t) = volume P g₀ := by
  have h0 := h.2.2.1
  have hi := h.2.2.2.1
  have he := h.2.2.2.2.2.2.2.1
  let _ := h.1.1
  rw [← he]
  apply zeroRate (f := fun s => volume P (g s)) hi _ h0 ht
  intro s hs
  have hd := movingRate (F := fun _ _ => 1) (D := fun _ _ => 0) h contMDiffOn_const
    (fun s _ _ => hasDerivWithinAt_const s I 1) hs
  simp only [mul_one, zero_sub, ← neg_mul, centeredMultiple] at hd
  exact hd

theorem conservation : Specs.IndexGeometry.GEO12.Yamabe.conservation := by
  intro M P I g₀ g h t ht
  refine ⟨volumeFixed h ht, fun u hu => ?_⟩
  have he := volumeFixed h ht
  unfold volume at he
  rw [integralChange P h.2.1 hu ht] at he
  simpa only [volume, one_mul] using he

section Variation
open MetricVariation
variable (G : RiemannianMetric M) (b : ℝ)

def dilation : Two M := fun x v w => (b - scalar G x) * G.g x v w

lemma diffFactor (x : M) (v : Tangent M x) :
    d (fun y => b - scalar G y) x v = (-1 : ℝ) * d (scalar G) x v := by
  have hh : DiffScalar x (scalar G) :=
    (Conformal.scalar_smooth G).contMDiffAt (by simp) |>.mdifferentiableAt (by simp)
  rw [d_sub (mdifferentiableAt_const (c := b)) hh]
  have hz : d (fun _ : M => b) x v = 0 := by
    unfold d
    rw [mfderiv_const]
    rfl
  rw [hz, zero_sub, neg_one_mul]

lemma dilationCov (x : M) (v w z : Tangent M x) :
    cov G (dilation G b) x v w z =
      (-1 : ℝ) * (d (scalar G) x v * G.g x z w) := by
  have hh : DiffScalar x (scalar G) :=
    (Conformal.scalar_smooth G).contMDiffAt (by simp) |>.mdifferentiableAt (by simp)
  have h := compatible M G _ (isOpen_extChartAt_source x) _ _ _
    (extend_smooth x v) (extend_smooth x w) (extend_smooth x z) x (mem_extChartAt_source x)
  simp only [nabla, extend_self] at h
  unfold cov ConnectionTimeDerivative.cov dilation
  rw [d_mul (f := fun y => b - scalar G y) ((mdifferentiableAt_const (c := b)).sub hh)
    (metric_diff G (diff_extend w) (diff_extend z)), diffFactor, h, extend_self, extend_self,
    G.symm x z w]
  ring

lemma dilationDiv :
    divTwo G (dilation G b) = (-1 : ℝ) • Geometry.gradient G (scalar G) := by
  funext x
  change sharp G x (fun w => traceMetric G x fun u v => cov G (dilation G b) x u v w) =
    (-1 : ℝ) • sharp G x (d (scalar G) x)
  rw [← sharp_scale]
  congr 1
  funext w
  simp only [dilationCov, trace_scale]
  exact congrArg ((-1 : ℝ) * ·)
    (Conformal.tr_pair G (mvfderiv M.model (scalar G) x).toLinearMap w)

lemma dilationPair (x : M) :
    pair G (dilation G b) (ricci G) x = (b - scalar G x) * scalar G x := by
  have he (u v : Tangent M x) :
      traceMetric G x (fun w z => G.g x u w * ricci G x v z) = ricci G x u v := by
    rw [← trace_swap]
    simp only [mul_comm (G.g x u _)]
    rw [Transport.ricci_symmetric G x u v]
    exact Conformal.tr_pair G (ricciForm G x v) u
  simp only [pair, dilation, mul_assoc (b - scalar G x), trace_scale, he]
  rfl

lemma dilationLap (x : M) :
    laplacian G (fun y => traceMetric G y (dilation G b y)) x =
      -(M.dim : ℝ) * laplacian G (scalar G) x := by
  have he : (fun y => traceMetric G y (dilation G b y)) =
      fun y => (M.dim : ℝ) * (b - scalar G y) := by
    funext y
    change traceMetric G y (fun u v => (b - scalar G y) * G.g y u v) = _
    rw [trace_scale, Conformal.tr_g, mul_comm]
  have hg : Geometry.gradient G (fun y => b - scalar G y) =
      (-1 : ℝ) • Geometry.gradient G (scalar G) := by
    funext y
    exact (congrArg (sharp G y) (funext (diffFactor G b y))).trans (sharp_scale G y _ _)
  rw [he, laplacian_scale]
  unfold laplacian divergence
  rw [hg]
  simp only [levi_scale, map_smul, LinearMap.smul_apply, smul_eq_mul, trace_scale]
  ring
end Variation

def scalarRHS (P : ChartPartition M) (G : RiemannianMetric M) (x : M) :=
  ((M.dim : ℝ) - 1) * laplacian G (scalar G) x + scalar G x * (scalar G x - r P G)

lemma scalarRate (h : flow P I g₀ g) (t) (ht : t ∈ I) (x : M) :
    HasDerivWithinAt (fun s => scalar (g s) x) (scalarRHS P (g t) x) I t := by
  obtain ⟨_,_,_,hi,_,_,hs,_,hd⟩ := h
  let G := g t
  let b := r P G
  have hv : MetricVariation.variation g I t (dilation G b) := by
    intro y v w
    unfold dilation
    rw [← neg_sub]
    exact hd t ht y v w
  have hh := MetricVariation.scalarVariation M g I (convex_iff_ordConnected.mpr hi) hs t ht _ hv x
  convert hh using 1
  change scalarRHS P G x = -MetricVariation.pair G (dilation G b) (ricci G) x +
    divergence G (MetricVariation.divTwo G (dilation G b)) x -
      laplacian G (fun y => traceMetric G y (dilation G b y)) x
  rw [dilationPair, dilationDiv, dilationLap]
  unfold scalarRHS laplacian divergence b
  simp only [MetricVariation.levi_scale, map_smul, LinearMap.smul_apply, smul_eq_mul,
    MetricVariation.trace_scale]
  ring

section Average
open MeasureTheory
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

lemma integralLinear (hc : Closed M) (P : ChartPartition M) (G : RiemannianMetric M)
    (a b : ℝ) {F H : M → ℝ} (hf : Continuous F) (hh : Continuous H) :
    integral P G (fun x => a * F x + b * H x) =
      a * integral P G F + b * integral P G H := by
  let _ := hc.1
  obtain ⟨μ,hμ,he⟩ := measureRep P G
  have h1 : Continuous (fun x => a * F x) := continuous_const.mul hf
  have h2 : Continuous (fun x => b * H x) := continuous_const.mul hh
  rw [he (fun x => a * F x + b * H x) (h1.add h2), he F hf, he H hh,
    integral_add (h1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (h2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_const_mul, integral_const_mul]
end Average

lemma totalRate (hc : Closed M) (P : ChartPartition M) (G : RiemannianMetric M) :
    integral P G (fun x => scalarRHS P G x - (M.dim : ℝ) / 2 *
       (scalar G x - r P G) * scalar G x) =
      (-((M.dim : ℝ) - 2) / 2) * integral P G (fun x => (scalar G x - r P G) ^ 2) := by
  let _ := hc.1
  let L := laplacian G (scalar G)
  let B := fun x => scalar G x - r P G
  let k := -((M.dim : ℝ) - 2) / 2
  have hs := Conformal.scalar_smooth G
  have hg := Conformal.grad_smooth G hs
  have hl : Continuous L := Conformal.smooth_cont (Conformal.div_smooth G hg)
  have hb : Continuous B := (Conformal.smooth_cont hs).sub continuous_const
  have hz : integral P G L = 0 := divergenceZero hc P G hg
  have hB : integral P G B = 0 := centered P G
  have he : (fun x => scalarRHS P G x - (M.dim : ℝ) / 2 *
       (scalar G x - r P G) * scalar G x) =
      fun x => ((M.dim : ℝ) - 1) * L x + k * (1 * (B x ^ 2) + r P G * B x) := by
    funext x
    dsimp only [scalarRHS, L, k, B]
    ring
  have hw : Continuous (fun x => 1 * (B x ^ 2) + r P G * B x) :=
    (continuous_const.mul (hb.pow 2)).add (continuous_const.mul hb)
  rw [he, integralLinear hc P G _ _ hl hw, hz,
    integralLinear hc P G 1 (r P G) (F := fun x => B x ^ 2) (hb.pow 2) hb, hB]
  simp only [mul_zero, add_zero, zero_add, one_mul]
  rfl

theorem evolution : Specs.IndexGeometry.GEO12.Yamabe.evolution := by
  intro M P I g₀ g h t ht
  refine ⟨scalarRate h t ht, ?_⟩
  obtain ⟨u,hu,_⟩ := makeFactor h
  have hj := jointScalar (convex_iff_ordConnected.mpr h.2.2.2.1) h.2.1 hu
  have hd := movingRate (F := fun s => scalar (g s)) (D := fun s => scalarRHS P (g s))
    h hj (scalarRate h) ht
  rw [totalRate h.1 P (g t)] at hd
  have he (s) (hs : s ∈ I) :
      r P (g s) = integral P (g s) (scalar (g s)) / volume P g₀ := by
    rw [r, volumeFixed h hs]
  convert (hd.div_const (volume P g₀)).congr he (he t ht) using 1
  rw [div_mul_eq_div_div]
  ring

end IndexGeometry.GEO12.Yamabe
