import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC06_05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ParabolicRoughSystem
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SobolevScaleCore
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Analysis.Matrix.Order
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LocalMapHeat
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Extrinsic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Maximum

noncomputable section
open scoped Manifold ContDiff Topology
open Set IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.MapEnergy
open IndexGeometry.GEO12.Extrinsic
namespace IndexGeometry.GEO12.LocalMapHeat
variable {M N : Manifold} {n : ℕ} {I : Set ℝ} {F : ℝ → M → N}
  {e : N → Ambient n}

theorem timeDerivative (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e)
    {c : ℝ → N} {t : ℝ} (hc : ContMDiffWithinAt 𝓘(ℝ, ℝ) N.model ∞ c I t)
    (ht : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) I t) :
    mvfderivWithin 𝓘(ℝ, ℝ) (e ∘ c) I t (1 : ℝ) =
      mvfderiv N.model e (c t) (velocity c I t) := by
  unfold mvfderivWithin
  rw [mfderiv_comp_mfderivWithin t ((he _).mdifferentiableAt (by simp))
    (hc.mdifferentiableWithinAt (by simp)) ht]
  rfl

theorem embeddedEquation (g : RiemannianMetric M) (h : RiemannianMetric N)
    (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e)
    (hi : ∀ y, Function.Injective (mfderiv N.model 𝓘(ℝ, Ambient n) e y))
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) N.model ∞ (Function.uncurry F) (I ×ˢ univ))
    {t : ℝ} (ht : t ∈ I) (hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) I t) (x : M) :
    velocity (fun r => F r x) I t = tension g h (F t) x ↔
    mvfderivWithin 𝓘(ℝ, ℝ) (e ∘ fun r => F r x) I t (1 : ℝ) =
      vectorLaplacian g (e ∘ F t) x - contract g x (fun v w =>
        hessian h e (F t x) (differential (F t) x v) (differential (F t) x w)) := by
  have hs : Smooth M N (F t) := by
    exact hF.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨ht, trivial⟩)
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) N.model ∞ (fun r => F r x) I :=
    hF.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (fun _ hr => ⟨hr, trivial⟩)
  rw [timeDerivative he (hc t ht) hu, composition M N g h n e (F t) he hs x,
    add_sub_cancel_right]
  exact (hi (F t x)).eq_iff.symm

open scoped RealInnerProductSpace

theorem nearestNormal (hN : Closed N) (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e)
    (z : Ambient n) (p : N) (hp : ∀ y, ‖z - e p‖ ≤ ‖z - e y‖) (v : Tangent N p) :
    ⟪z - e p, mvfderiv N.model e p v⟫ = 0 := by
  letI : BoundarylessManifold N.model N :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hN.2
  let a := extChartAt N.model p p
  let f := writtenInExtChartAt N.model 𝓘(ℝ, Ambient n) p e
  have ha : range N.model ∈ 𝓝 a :=
    mem_interior_iff_mem_nhds.mp BoundarylessManifold.isInteriorPoint
  have hf : f a = e p := by
    simp [f, a, writtenInExtChartAt]
  have hm : IsLocalMin (fun y => ‖z - f y‖ ^ 2) a := by
    filter_upwards with y
    rw [hf]
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa [f, writtenInExtChartAt, extChartAt_model_space_eq_id] using
      hp ((extChartAt N.model p).symm y)
  rw [((he p).mdifferentiableAt (by simp)).mvfderiv, fderivWithin_of_mem_nhds ha]
  let w : SmoothManifolds.ModelData.Euclidean N.dim := v
  change ⟪z - e p, fderiv ℝ f a w⟫ = 0
  by_cases hd : DifferentiableAt ℝ f a
  · have H := DFunLike.congr_fun (hm.hasFDerivAt_eq_zero
      (hd.hasFDerivAt.const_sub z).norm_sq) w
    change 2 • ⟪z - f a, -(fderiv ℝ f a w)⟫ = (0 : ℝ) at H
    rw [hf, inner_neg_right, two_smul] at H
    linarith
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

theorem residualPairing (g : RiemannianMetric M) (h : RiemannianMetric N)
    (hN : Closed N) (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e)
    {u : M → N} (hu : Smooth M N u) (x : M) (z A D : Ambient n)
    (hp : ∀ y, ‖z - e (u x)‖ ≤ ‖z - e y‖) (v : Tangent N (u x))
    (hA : A = D - contract g x (fun r s =>
      hessian h e (u x) (differential u x r) (differential u x s))) :
    ⟪z - e (u x), (A - mvfderiv N.model e (u x) v) -
      (D - vectorLaplacian g (e ∘ u) x)⟫ = 0 := by
  rw [hA, composition M N g h n e u he hu x]
  simp only [inner_sub_right, inner_add_right, nearestNormal hN he z (u x) hp]
  ring

open Parabolic
theorem vanishing {X : Type} [TopologicalSpace X] [CompactSpace X]
    {s b : ℝ} (A : Parabolic.Field X) (v : ℝ → X → Ambient n)
    (hc : ContinuousOn (Function.uncurry v) (Icc s b ×ˢ univ))
    (hi : ∀ x, v s x = 0)
    (hs : ∀ t ∈ Ioc s b, ∀ x,
      Super A (fun _ _ => 0) (fun r y => -(‖v r y‖ ^ 2)) t x) :
    ∀ t ∈ Icc s b, ∀ x, v t x = 0 := by
  have H := Parabolic.comparison univ s b 0 A (fun _ _ => 0)
    (fun r y => -(‖v r y‖ ^ 2)) isCompact_univ (by
      apply (hc.norm.pow 2).neg.congr
      intro p _
      simp [Function.uncurry])
    (fun x _ => by simp [hi]) (fun t ht x _ _ => ⟨Filter.univ_mem, le_rfl, hs t ht x⟩)
  intro t ht x
  have h := H t ht x trivial
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (v t x)])

structure Projection (N : Manifold) (n : ℕ) where
  emb : N → Ambient n
  smooth : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ emb
  embedding : Topology.IsEmbedding emb
  inj : ∀ y, Function.Injective (mfderiv N.model 𝓘(ℝ, Ambient n) emb y)
  W : Set (Ambient n)
  P : Ambient n → N
  isOpen : IsOpen W
  covers : range emb ⊆ W
  regular : ContMDiffOn 𝓘(ℝ, Ambient n) N.model ∞ P W
  nearest : ∀ z ∈ W, ∀ y, ‖z - emb (P z)‖ ≤ ‖z - emb y‖

namespace Projection
variable (D : Projection N n) (g : RiemannianMetric M) (h : RiemannianMetric N)

theorem left : Function.LeftInverse D.P D.emb := by
  intro y
  apply D.embedding.injective
  have H := D.nearest (D.emb y) (D.covers (mem_range_self y)) y
  simpa [sub_eq_zero, eq_comm] using H

def Solves (J : Set ℝ) (U : ℝ → M → Ambient n) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Ambient n) ∞
    (Function.uncurry U) (J ×ˢ univ) ∧
  (∀ t ∈ J, ∀ x, U t x ∈ D.W) ∧
  ∀ t ∈ J, ∀ x, mvfderivWithin 𝓘(ℝ, ℝ) (fun r => U r x) J t (1 : ℝ) =
    vectorLaplacian g (U t) x - contract g x (fun v w =>
      hessian h D.emb ((D.P ∘ U t) x)
        (differential (D.P ∘ U t) x v) (differential (D.P ∘ U t) x w))

theorem liftFlow (hu : UniqueDiffOn ℝ I) (hf : heatFlow g h I F) :
    D.Solves g h I (fun r => D.emb ∘ F r) := by
  refine ⟨D.smooth.comp_contMDiffOn hf.1, fun t _ x => D.covers (mem_range_self _), ?_⟩
  intro t ht x
  have H : D.P ∘ (D.emb ∘ F t) = F t := funext fun y => D.left (F t y)
  dsimp only
  rw [H]
  exact (embeddedEquation g h D.smooth D.inj hf.1 ht (hu t ht).uniqueMDiffWithinAt x).mp
    (hf.2 t ht x)

theorem projectFlow (hu : UniqueDiffOn ℝ I) {U : ℝ → M → Ambient n}
    (hs : D.Solves g h I U) (hr : ∀ t ∈ I, U t = D.emb ∘ (D.P ∘ U t)) :
    heatFlow g h I (fun r => D.P ∘ U r) := by
  let f := fun r => D.P ∘ U r
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) N.model ∞
      (Function.uncurry f) (I ×ˢ univ) :=
    D.regular.comp hs.1 (fun p hp => hs.2.1 p.1 hp.1 p.2)
  refine ⟨hf, ?_⟩
  intro t ht x
  apply (embeddedEquation g h D.smooth D.inj hf ht (hu t ht).uniqueMDiffWithinAt x).mpr
  have H : EqOn (D.emb ∘ fun r => f r x) (fun r => U r x) I :=
    fun r h => congrFun (hr r h).symm x
  have T : D.emb ∘ f t = U t := (hr t ht).symm
  rw [T, mvfderivWithin_eq_fderivWithin, fderivWithin_congr H (H ht)]
  simpa only [mvfderivWithin_eq_fderivWithin] using hs.2.2 t ht x

theorem uniqueFromAmbient {s : ℝ} (hc : I.OrdConnected) (hs : IsLeast I s)
    (hun : ∀ U V, D.Solves g h I U → D.Solves g h I V → U s = V s → EqOn U V I)
    {G : ℝ → M → N} (hf : heatFlow g h I F) (hg : heatFlow g h I G) (heq : F s = G s) :
    EqOn F G I := by
  intro t ht
  rcases (hs.2 ht).eq_or_lt with rfl | hst
  · exact heq
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_convex (convex_iff_ordConnected.mpr hc)
    ((show (Ioo s t).Nonempty from exists_between hst).mono (interior_maximal
      (Ioo_subset_Icc_self.trans (hc.out hs.1 ht)) isOpen_Ioo))
  have H := hun _ _ (D.liftFlow g h hu hf) (D.liftFlow g h hu hg)
    (congrArg (fun u => D.emb ∘ u) heq) ht
  exact funext fun x => D.embedding.injective (congrFun H x)

theorem existsFromAmbient (hM : Closed M) (hN : Closed N)
    (hp : Specs.IndexGeometry.GEO12.LocalMapHeat.preservation)
    (s : ℝ) (u : M → N)
    (ha : ∃ b, s < b ∧ ∃ U, U s = D.emb ∘ u ∧ D.Solves g h (Icc s b) U) :
    ∃ b, s < b ∧ ∃ F, F s = u ∧ heatFlow g h (Icc s b) F := by
  obtain ⟨b, hb, U, hi, hs⟩ := ha
  have hr := (hp M N hM hN g h n D.emb D.smooth D.embedding D.inj D.W D.P D.isOpen
    D.covers D.regular D.nearest s b hb U hs.1 hs.2.1 hs.2.2).2
    (fun x => ⟨u x, (congrFun hi x).symm⟩)
  refine ⟨b, hb, _, ?_, D.projectFlow g h (uniqueDiffOn_Icc hb) hs hr⟩
  rw [hi]
  exact funext fun x => D.left (u x)

end Projection

theorem spaceTimeDeriv {U : ℝ → M → Ambient n}
    (hs : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Ambient n) ∞
      (Function.uncurry U) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) (x : M) :
    HasDerivWithinAt (fun r => U r x)
      (mvfderivWithin 𝓘(ℝ, ℝ) (fun r => U r x) I t (1 : ℝ)) I t := by
  have H : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Ambient n) ∞ (fun r => U r x) I :=
    hs.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ hr => ⟨hr, trivial⟩)
  rw [mvfderivWithin_eq_fderivWithin]
  exact (mdifferentiableWithinAt_iff_differentiableWithinAt.mp
    ((H t ht).mdifferentiableWithinAt (by simp))).hasDerivWithinAt

namespace Projection
variable (D : Projection N n) (g : RiemannianMetric M) (h : RiemannianMetric N)

theorem distanceDerivative (hN : Closed N) {U : ℝ → M → Ambient n}
    (hs : D.Solves g h I U) {t : ℝ} (ht : t ∈ I) (hu : UniqueDiffWithinAt ℝ I t) (x : M) :
    let f := fun r => D.P ∘ U r
    HasDerivWithinAt (fun r => ‖U r x - D.emb (f r x)‖ ^ 2)
      (2 * ⟪U t x - D.emb (f t x),
        vectorLaplacian g (U t) x - vectorLaplacian g (D.emb ∘ f t) x⟫) I t := by
  intro f
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) N.model ∞
      (Function.uncurry f) (I ×ˢ univ) :=
    D.regular.comp hs.1 (fun p hp => hs.2.1 p.1 hp.1 p.2)
  have he : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Ambient n) ∞
      (Function.uncurry fun r => D.emb ∘ f r) (I ×ˢ univ) :=
    D.smooth.comp_contMDiffOn hf
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) N.model ∞ (fun r => f r x) I :=
    hf.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ hr => ⟨hr, trivial⟩)
  have hft : Smooth M N (f t) :=
    hf.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨ht, trivial⟩)
  have H := residualPairing g h hN D.smooth hft x (U t x) _ _
    (D.nearest _ (hs.2.1 t ht x)) (velocity (fun r => f r x) I t) (hs.2.2 t ht x)
  rw [inner_sub_right, sub_eq_zero, ← timeDerivative D.smooth (hc t ht)
    hu.uniqueMDiffWithinAt] at H
  rw [← H]
  exact ((spaceTimeDeriv hs.1 ht x).sub (spaceTimeDeriv he ht x)).norm_sq

end Projection

/-- A positive spatial maximum cannot grow if its time derivative is nonpositive. -/
theorem maximumBound {X : Type} [TopologicalSpace X] [CompactSpace X]
    {s b : ℝ} (q : ℝ → X → ℝ)
    (hc : ContinuousOn (Function.uncurry q) (Icc s b ×ˢ univ))
    (hi : ∀ x, q s x = 0)
    (hd : ∀ t ∈ Ioc s b, ∀ x, (∀ y, q t y ≤ q t x) →
      ∃ d ≤ (0 : ℝ), HasDerivWithinAt (fun r => q r x) d (Icc s b) t) :
    ∀ r ∈ Icc s b, ∀ y, q r y ≤ 0 := by
  intro r hr y
  by_contra! hy
  obtain ⟨k,hk,hkr⟩ : ∃ k : ℝ, 0 < k ∧ k * (r-s) < q r y := by
    use q r y / (r-s+1)
    have hn : 0 < r-s+1 := by linarith [hr.1]
    refine ⟨div_pos hy hn, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ hn]
    nlinarith
  let w := fun p : ℝ × X => q p.1 p.2 - k * (p.1 - s)
  have hw : ContinuousOn w (Icc s b ×ˢ univ) :=
    hc.sub (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn
  obtain ⟨⟨t,x⟩, ⟨ht,_⟩, hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    ⟨(r,y), hr, trivial⟩ hw
  have H (a : ℝ) (ha : a ∈ Icc s b) (z : X) :
      q a z - k * (a-s) ≤ q t x - k * (t-s) := hm (a := (a,z)) ⟨ha,trivial⟩
  have hst : s < t := ht.1.lt_of_ne (by
    rintro rfl
    have := H r hr y
    rw [hi] at this
    linarith)
  obtain ⟨d,hd0,hdt⟩ := hd t ⟨hst,ht.2⟩ x (fun z => by linarith [H t ht z])
  have hl : HasDerivWithinAt (fun a => q a x) d (Iio t) t := by
    apply hdt.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hst)]
      with a (ha : a < t) (ha' : s < a)
    exact ⟨ha'.le, ha.le.trans ht.2⟩
  have hkd : k ≤ d := by
    apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Iio t by simp)).mp hl)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hst)]
      with a (ha : a < t) (ha' : s < a)
    rw [slope_def_field, le_div_iff_of_neg (sub_neg.mpr ha)]
    linarith [H a ⟨ha'.le, ha.le.trans ht.2⟩ x]
  exact hk.not_ge (hkd.trans hd0)


/-- The two spatial facts needed for the distance argument. -/
def SpatialEstimate (g : RiemannianMetric M) (n : ℕ) : Prop :=
  ∀ A B : M → Ambient n, ContMDiff M.model 𝓘(ℝ, Ambient n) ∞ A →
    ContMDiff M.model 𝓘(ℝ, Ambient n) ∞ B → ∀ x,
    let q := fun y => ‖A y - B y‖ ^ 2
    let d := 2 * ⟪A x - B x, vectorLaplacian g A x - vectorLaplacian g B x⟫
    d ≤ laplacian g q x ∧ ((∀ y, q y ≤ q x) → d ≤ 0)

theorem preservationOfSpatial
    (sp : ∀ (M : Manifold), Closed M → ∀ (g : RiemannianMetric M) n, SpatialEstimate g n) :
    Specs.IndexGeometry.GEO12.LocalMapHeat.preservation := by
  intro M N hM hN g h n e he hi hd W P ho hw hp hn s b hb U hs hr F q ht
  let D : Projection N n := ⟨e,he,hi,hd,W,P,ho,hw,hp,hn⟩
  have hU : D.Solves g h (Icc s b) U := ⟨hs,hr,ht⟩
  have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) N.model ∞
      (Function.uncurry F) (Icc s b ×ˢ univ) :=
    hp.comp hs (fun p h => hr p.1 h.1 p.2)
  have hE : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Ambient n) ∞
      (Function.uncurry fun r => e ∘ F r) (Icc s b ×ˢ univ) :=
    he.comp_contMDiffOn hF
  have H (t : ℝ) (hmem : t ∈ Icc s b) (x : M) :=
    sp M hM g n (U t) (e ∘ F t)
      (hs.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨hmem,trivial⟩))
      (hE.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨hmem,trivial⟩)) x
  constructor
  · intro t hmem x
    have hu := uniqueDiffOn_Icc hb t hmem
    rw [zero_mul, sub_nonpos]
    exact (D.distanceDerivative g h hN hU hmem hu x).derivWithin hu |>.le.trans (H t hmem x).1
  intro hinit
  letI : CompactSpace M := hM.1
  have hc : ContinuousOn (Function.uncurry q) (Icc s b ×ˢ univ) := by
    apply ((hs.continuousOn.sub hE.continuousOn).norm.pow 2).congr
    intro p _
    rfl
  have hq : ∀ x, q s x = 0 := by
    intro x
    obtain ⟨y,hy⟩ := hinit x
    change ‖U s x - D.emb (D.P (U s x))‖ ^ 2 = 0
    change D.emb y = U s x at hy
    rw [← hy, D.left y, sub_self, norm_zero]
    norm_num
  have Hq := maximumBound q hc hq (fun t ht x hm => by
    have hmem : t ∈ Icc s b := ⟨ht.1.le,ht.2⟩
    exact ⟨_, (H t hmem x).2 hm,
      D.distanceDerivative g h hN hU hmem (uniqueDiffOn_Icc hb t hmem) x⟩)
  intro t ht
  funext x
  have hx : ‖U t x - e (F t x)‖ ^ 2 ≤ 0 := Hq t ht x
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg _))))

open Transport.Native TensorCalculus

theorem gradientPair (g : RiemannianMetric M) (f : M → ℝ) (x : M) (v : Tangent M x) :
    g.g x v (gradient g f x) = d f x v :=
  metricDual M g x (mvfderiv M.model f x).toLinearMap v

theorem gradientSmooth (g : RiemannianMetric M) {f : M → ℝ}
    (hf : ContMDiff M.model 𝓘(ℝ, ℝ) ∞ f) :
    VectorFieldOn M univ (gradient g f) := by
  apply smooth_of_metric g isOpen_univ
  intro B hb _ Z hz
  intro x hx
  simp only [gradientPair]
  exact (smoothD (hf x) (hz.contMDiffAt (hb.mem_nhds hx))).contMDiffWithinAt

theorem scalarHessian (g : RiemannianMetric M) {f : M → ℝ}
    (hf : ContMDiff M.model 𝓘(ℝ, ℝ) ∞ f) (x : M) (v w : Tangent M x) :
    g.g x (leviCivita g (gradient g f) x v) w =
      d (fun y => d f y (extend x w y)) x v - d f x (leviCivita g (extend x w) x v) := by
  have H := compatible M g _ (isOpen_extChartAt_source x) _ _ _
    (extend_smooth x v) (extend_smooth x w)
    ((gradientSmooth g hf).mono (subset_univ _)) x (mem_extChartAt_source x)
  simp only [nabla, extend_self, gradientPair] at H
  rw [g.symm, H, add_sub_cancel_left]

theorem scalarTrace (g : RiemannianMetric M) {f : M → ℝ}
    (hf : ContMDiff M.model 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    laplacian g f x = traceMetric g x (fun v w =>
      d (fun y => d f y (extend x w y)) x v - d f x (leviCivita g (extend x w) x v)) := by
  unfold laplacian divergence
  simp only [scalarHessian g hf]


theorem dInner {A B : M → Ambient n} {x : M}
    (ha : MDifferentiableAt M.model 𝓘(ℝ, Ambient n) A x)
    (hb : MDifferentiableAt M.model 𝓘(ℝ, Ambient n) B x) (v : Tangent M x) :
    d (fun y => ⟪A y, B y⟫) x v =
      ⟪A x, mvfderiv M.model B x v⟫ + ⟪mvfderiv M.model A x v, B x⟫ := by
  have H := (ha.hasMFDerivAt.2.inner ℝ hb.hasMFDerivAt.2)
  let f : M → ℝ := fun y => ⟪A y, B y⟫
  have he : HasMFDerivAt M.model 𝓘(ℝ, ℝ) f x
      ((fderivInnerCLM ℝ (A x, B x)).comp
        ((mvfderiv M.model A x).prod (mvfderiv M.model B x))) := by
    refine ⟨ha.continuousAt.inner hb.continuousAt, ?_⟩
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      OpenPartialHomeomorph.refl_apply, extChartAt_to_inv] at H
    exact H
  unfold d
  rw [he.mfderiv]
  rfl

theorem squareHessian (g : RiemannianMetric M) {A : M → Ambient n}
    (ha : ContMDiff M.model 𝓘(ℝ, Ambient n) ∞ A) (x : M) (v w : Tangent M x) :
    g.g x (leviCivita g (gradient g (fun y => ‖A y‖ ^ 2)) x v) w =
      2 * (⟪A x, hessian g A x v w⟫ + ⟪mvfderiv M.model A x v, mvfderiv M.model A x w⟫) := by
  have hq : ContMDiff M.model 𝓘(ℝ, ℝ) ∞ (fun y => ‖A y‖ ^ 2) :=
    by
      simp_rw [← real_inner_self_eq_norm_sq]
      exact contDiff_inner.comp_contMDiff (ha.prodMk_space ha)
  have hA := ha.mdifferentiable (by simp)
  have H (y : M) (u : Tangent M y) : d (fun z => ‖A z‖ ^ 2) y u =
      ⟪A y, mvfderiv M.model A y u⟫ + ⟪A y, mvfderiv M.model A y u⟫ := by
    simpa only [real_inner_self_eq_norm_sq, real_inner_comm (mvfderiv M.model A y u)]
      using dInner (hA y) (hA y) u
  let B := fun y => mvfderiv M.model A y (extend x w y)
  have hb : ContMDiffAt M.model 𝓘(ℝ, Ambient n) ∞ B x :=
    smoothD (ha x) ((extend_smooth x w).contMDiffAt
      ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)))
  have hc : ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ (fun y => ⟪A y,B y⟫) x :=
    contDiff_inner.comp_contMDiffAt ((ha x).prodMk_space hb)
  have hd := hc.mdifferentiableAt (by simp)
  rw [scalarHessian g hq]
  simp only [H]
  rw [d_add hd hd, dInner (hA x) (hb.mdifferentiableAt (by simp))]
  simp only [B, extend_self, hessian, inner_sub_right]
  ring


theorem tracePositive (g : RiemannianMetric M) (x : M) (A : Tangent M x → Ambient n) :
    0 ≤ traceMetric g x (fun v w => ⟪A v, A w⟫) := by
  let a := fun k i => A (basis x i) k
  let G := (gram g x (basis x))⁻¹
  have H (k : Fin n) := (gramPositive g x (basis x)).inv.posSemidef.dotProduct_mulVec_nonneg (a k)
  refine le_trans (Finset.sum_nonneg (s := Finset.univ) (fun k _ => H k)) (le_of_eq ?_)
  simp only [traceMetric, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mulVec,
    dotProduct, Pi.star_apply, star_trivial, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  unfold a
  ring

theorem squareBound (g : RiemannianMetric M) {A : M → Ambient n}
    (ha : ContMDiff M.model 𝓘(ℝ, Ambient n) ∞ A) (x : M) :
    2 * ⟪A x, vectorLaplacian g A x⟫ ≤ laplacian g (fun y => ‖A y‖ ^ 2) x := by
  have h := tracePositive g x (mvfderiv M.model A x)
  suffices laplacian g (fun y => ‖A y‖ ^ 2) x =
      2 * ⟪A x, vectorLaplacian g A x⟫ +
      2 * traceMetric g x (fun v w => ⟪mvfderiv M.model A x v, mvfderiv M.model A x w⟫) by
    linarith
  simp only [laplacian, divergence, traceMetric, squareHessian g ha, vectorLaplacian,
    Extrinsic.contract, inner_sum, real_inner_smul_right, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

open Filter
theorem curveD {X : TangentField M} {c : ℝ → M} {t : ℝ}
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) M.model c t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (c t)))) {f : M → ℝ}
    (hf : MDifferentiableAt M.model 𝓘(ℝ, ℝ) f (c t)) :
    deriv (f ∘ c) t = d f (c t) (X (c t)) := by
  have H := (hf.hasMFDerivAt.comp t hc).mfderiv
  have E := DFunLike.congr_fun H (1 : ℝ)
  rw [mfderiv_eq_fderiv] at E
  change deriv (f ∘ c) t = d f (c t) ((1 : ℝ) • X (c t)) at E
  rwa [one_smul] at E

theorem maximumJet (hM : Closed M) {f : M → ℝ}
    (hf : ContMDiff M.model 𝓘(ℝ, ℝ) ∞ f) (x : M) (hm : ∀ y, f y ≤ f x)
    (v : Tangent M x) :
    d f x v = 0 ∧ d (fun y => d f y (extend x v y)) x v ≤ 0 := by
  letI : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hM.2
  have hv := (extend_smooth x v).contMDiffAt
    ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
  obtain ⟨c,he,hc⟩ := exists_isMIntegralCurveAt_of_contMDiffAt (v := extend x v)
    (0 : ℝ) (hv.of_le (by simp)) BoundarylessManifold.isInteriorPoint
  have hmax : IsLocalMax (f ∘ c) 0 := Eventually.of_forall fun t => by
    simpa only [Function.comp_apply,he] using (show f (c t) ≤ f (c 0) by rw [he]; exact hm _)
  let F := fun y => d f y (extend x v y)
  have hd : deriv (f ∘ c) =ᶠ[𝓝 (0 : ℝ)] F ∘ c := by
    filter_upwards [hc] with t ht
    exact curveD (X := extend x v) ht ((hf _).mdifferentiableAt (by simp))
  constructor
  · have h0 := hmax.deriv_eq_zero
    rw [hd.eq_of_nhds, Function.comp_apply] at h0
    unfold F at h0
    rw [he, extend_self] at h0
    exact h0
  have hF : ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ F x := smoothD (hf x) hv
  have hF' : ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ F (c 0) := he.symm ▸ hF
  have H := curveD (X := extend x v) hc.hasMFDerivAt (hF'.mdifferentiableAt (by simp))
  rw [he, extend_self, ← hd.deriv_eq] at H
  change d F x v ≤ 0
  rw [← H]
  by_contra! hp
  have hmin := isLocalMin_of_deriv_deriv_pos hp hmax.deriv_eq_zero
    ((hf _).continuousAt.comp hc.hasMFDerivAt.continuousAt)
  have eq : f ∘ c =ᶠ[𝓝 (0 : ℝ)] fun _ => (f ∘ c) 0 :=
    (hmax.and hmin).mono fun _ h => le_antisymm h.1 h.2
  rw [eq.deriv.deriv_eq] at hp
  simp at hp


open scoped MatrixOrder in
theorem traceNonpos (g : RiemannianMetric M) (x : M)
    (L : Tangent M x →ₗ[ℝ] Tangent M x) (hn : ∀ v, g.g x (L v) v ≤ 0) :
    traceMetric g x (fun v w => g.g x (L v) w) ≤ 0 := by
  obtain ⟨R,hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (gramPositive g x (basis x)).inv.posSemidef.nonneg
  let V := fun k => ∑ i, R k i • basis x i
  refine le_trans (le_of_eq ?_) (Finset.sum_nonpos (s := Finset.univ) (fun k _ => hn (V k)))
  unfold traceMetric
  rw [hR]
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Finset.sum_mul, V,
    map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem laplacianMaximum (hM : Closed M) (g : RiemannianMetric M) {f : M → ℝ}
    (hf : ContMDiff M.model 𝓘(ℝ, ℝ) ∞ f) (x : M) (hm : ∀ y, f y ≤ f x) :
    laplacian g f x ≤ 0 := by
  apply traceNonpos g x (leviLinear g (diff_of_smooth isOpen_univ (mem_univ x)
    (gradientSmooth g hf)))
  intro v
  change g.g x (leviCivita g (gradient g f) x v) v ≤ 0
  rw [scalarHessian g hf, (maximumJet hM hf x hm _).1, sub_zero]
  exact (maximumJet hM hf x hm v).2

theorem laplacianSub (g : RiemannianMetric M) {A B : M → Ambient n}
    (ha : ContMDiff M.model 𝓘(ℝ, Ambient n) ∞ A)
    (hb : ContMDiff M.model 𝓘(ℝ, Ambient n) ∞ B) (x : M) :
    vectorLaplacian g (A - B) x = vectorLaplacian g A x - vectorLaplacian g B x := by
  have H (v w : Tangent M x) :
      hessian g (A - B) x v w = hessian g A x v w - hessian g B x v w := by
    have hw := (extend_smooth x w).contMDiffAt
      ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
    have E (y : M) := mvfderiv_sub ((ha y).mdifferentiableAt (by simp))
      ((hb y).mdifferentiableAt (by simp))
    simp only [hessian, E, ContinuousLinearMap.sub_apply]
    rw [mvfderiv_fun_sub ((smoothD (ha x) hw).mdifferentiableAt (by simp))
      ((smoothD (hb x) hw).mdifferentiableAt (by simp)), ContinuousLinearMap.sub_apply]
    abel
  simp only [vectorLaplacian, Extrinsic.contract, H, smul_sub, Finset.sum_sub_distrib]

theorem preservation : Specs.IndexGeometry.GEO12.LocalMapHeat.preservation := by
  apply preservationOfSpatial
  intro M hM g n A B ha hb x q d
  have hq : ContMDiff M.model 𝓘(ℝ, ℝ) ∞ q := by
    unfold q
    simp_rw [← real_inner_self_eq_norm_sq]
    exact contDiff_inner.comp_contMDiff ((ha.sub hb).prodMk_space (ha.sub hb))
  have H : d ≤ laplacian g q x := by
    have h := squareBound g (ha.sub hb) x
    erw [laplacianSub g ha hb] at h
    exact h
  exact ⟨H, fun hm => H.trans (laplacianMaximum hM g hq x hm)⟩

def coords (n : ℕ) : Ambient n ≃L[ℝ] (Fin n → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv

def ambientBundle (M : Manifold) (n : ℕ) : SmoothBundle M ℝ where
  rank := n
  fiber _ := Ambient n
  patch _ := univ
  opened _ := isOpen_univ
  covers _ := trivial
  coord _ _ := (coords n).toLinearEquiv
  transition _ _ _ _ := contMDiffOn_const

theorem ambientSection {U : Set M} {A : M → Ambient n} :
    (ambientBundle M n).SectionOn U A ↔ ContMDiffOn M.model 𝓘(ℝ, Ambient n) ∞ A U := by
  constructor
  · intro hs
    have H : ContMDiffOn M.model 𝓘(ℝ, Fin n → ℝ) ∞ (coords n ∘ A) U := by
      apply contMDiffOn_pi_module_iff.mpr
      intro i x hx
      exact (hs x i x ⟨hx,trivial⟩).mono (fun _ hy => ⟨hy,trivial⟩)
    have h := (coords n).symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn H
    apply h.congr
    intro x _
    exact ((coords n).symm_apply_apply (A x)).symm
  · intro hs a i
    have H := (coords n).toContinuousLinearMap.contMDiff.comp_contMDiffOn hs
    exact (contMDiffOn_pi_module_iff.mp H i).mono inter_subset_left

def flat (M : Manifold) (n : ℕ) : (ambientBundle M n).Connection where
  D A x := (mvfderiv M.model (show M → Ambient n from A) x).toLinearMap
  smooth U ho A X ha hx := by
    apply ambientSection.mpr
    intro x h
    exact (smoothD ((ambientSection.mp ha).contMDiffAt (ho.mem_nhds h))
      (hx.contMDiffAt (ho.mem_nhds h))).contMDiffWithinAt
  locality U ho A B _ _ he x hx := by
    have H : (show M → Ambient n from A) =ᶠ[𝓝 x] B :=
      eventuallyEq_of_mem (ho.mem_nhds hx) he
    exact LinearMap.ext (Dcongr H)
  add U ho A B ha hb x hx := by
    have H := mvfderiv_add
      (((ambientSection.mp ha).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))
      (((ambientSection.mp hb).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))
    exact congrArg ContinuousLinearMap.toLinearMap H
  leibniz U ho f A hf ha x hx v := by
    have H := mvfderiv_smul ((hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))
      (((ambientSection.mp ha).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))
    have E := DFunLike.congr_fun H v
    rw [ContinuousLinearMap.add_apply, add_comm] at E
    exact E


open Parabolic.Systems Sobolev

def background (hM : Closed M) (g : RiemannianMetric M) (n : ℕ) :
    Background (ambientBundle M n) where
  closed := hM
  metric := g
  conn := flat M n
  atlas := (Sobolev.Scale.partition_exists hM _).some

theorem ambientPrincipal (hM : Closed M) (g : RiemannianMetric M)
    {a x : M} {U : Set M} (hx : x ∈ (chart a).source)
    (ho : IsOpen U) (hu : x ∈ U) {A : M → Ambient n}
    (ha : ContMDiffOn M.model 𝓘(ℝ, Ambient n) ∞ A U) :
    Systems.principal g (flat M n) a (Reference.invMetric g a (chart a x)) A x =
      vectorLaplacian g A x := by
  have H := Reference.principal_eq (background hM g n)
    (a := a) (x := x) ⟨hx,trivial⟩ ho hu (ambientSection.mpr ha)
  refine H.trans ?_
  unfold roughLaplacian
  rw [neg_neg]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rfl


theorem pathSmooth {A : ℝ → M → Ambient n} :
    SmoothPath (E := ambientBundle M n) I A ↔
      ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Ambient n) ∞
        (Function.uncurry A) (I ×ˢ univ) := by
  constructor
  · intro h p hp
    let a := p.2
    let S := (I ×ˢ (univ : Set M)) ∩ Prod.snd ⁻¹' (chart a).source
    have hm : Prod.snd ⁻¹' (chart a).source ∈ 𝓝 p :=
      continuous_snd.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source a).mem_nhds (mem_extChartAt_source a))
    apply (contMDiffWithinAt_inter hm).mp
    have H : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, X M × ℝ) ∞
        (fun q : ℝ × M => (chart a q.2, q.1)) S :=
      ((contMDiffOn_extChartAt (I := M.model) (x := a) (n := ∞)).comp (s := S) contMDiffOn_snd (fun q hq => by simpa only [chart, extChartAt_source] using hq.2)).prodMk_space
        contMDiffOn_fst
    have L := ((h a).contMDiffOn.comp H (fun q hq =>
      ⟨⟨q.2, ⟨⟨hq.2,trivial⟩,trivial⟩,rfl⟩, hq.1.1⟩))
    have K := (coords n).symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn L
    apply (show ContMDiffOn _ _ ∞ (Function.uncurry A) S from K.congr ?_) p
      ⟨hp,mem_extChartAt_source a⟩
    intro q hq
    change A q.1 q.2 = (coords n).symm (coords n (A q.1 ((chart a).symm (chart a q.2))))
    rw [(chart a).left_inv hq.2, ContinuousLinearEquiv.symm_apply_apply]
  · intro h a
    let S := domain (ambientBundle M n) a univ ×ˢ I
    have H : ContMDiffOn 𝓘(ℝ, X M × ℝ) (𝓘(ℝ, ℝ).prod M.model) ∞
        (fun q : X M × ℝ => (q.2, (chart a).symm q.1)) S :=
      contDiff_snd.contMDiff.contMDiffOn.prodMk
        ((contMDiffOn_extChartAt_symm a).comp contDiff_fst.contMDiff.contMDiffOn
          (fun _ hq => (Localization.Charts.domain_target hq.1).1))
    exact ((coords n).toContinuousLinearMap.contMDiff.comp_contMDiffOn
      (h.comp H (fun _ hq => ⟨hq.2,trivial⟩))).contDiffOn

theorem pathDerivative {A : ℝ → M → Ambient n}
    (ha : SmoothPath (E := ambientBundle M n) I A) {t : ℝ} (ht : t ∈ I)
    (hu : UniqueDiffWithinAt ℝ I t) (x : M) :
    Systems.timeDerivative (E := ambientBundle M n) I A t x =
      mvfderivWithin 𝓘(ℝ, ℝ) (fun r => A r x) I t (1 : ℝ) := by
  have H := (coords n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
    (spaceTimeDeriv (pathSmooth.mp ha) ht x)
  exact (coords n).symm_apply_eq.mpr (H.derivWithin hu)

namespace Projection
variable (D : Projection N n) (hM : Closed M) (g : RiemannianMetric M) (h : RiemannianMetric N)

def term (A : M → Ambient n) (x : M) : Ambient n :=
  contract g x (fun v w => hessian h D.emb ((D.P ∘ A) x)
    (differential (D.P ∘ A) x v) (differential (D.P ∘ A) x w))

def system (B : M → Jet (ambientBundle M n) → Fin n → ℝ) :
    QuasilinearData (ambientBundle M n) where
  allowed a := {z | z.1 ∈ domain (ambientBundle M n) a univ ∧ (coords n).symm z.2.2.1 ∈ D.W}
  A a z := Reference.invMetric g a z.1
  B := B

variable (B : M → Jet (ambientBundle M n) → Fin n → ℝ)

def Represents : Prop :=
  ∀ a x : M, x ∈ (chart a).source → ∀ t : ℝ, ∀ A : M → Ambient n, ∀ U : Set M,
    IsOpen U → x ∈ U → ContMDiffOn M.model 𝓘(ℝ, Ambient n) ∞ A U → A x ∈ D.W →
    (coords n).symm (B a (jet (flat M n) a t A x)) = -D.term g h A x

theorem allowed_iff {a x : M} (hx : x ∈ (chart a).source) (t : ℝ) (A : M → Ambient n) :
    jet (flat M n) a t A x ∈ (D.system g B).allowed a ↔ A x ∈ D.W := by
  change (chart a x ∈ domain (ambientBundle M n) a univ ∧
    (coords n).symm (coords n (A x)) ∈ D.W) ↔ _
  rw [ContinuousLinearEquiv.symm_apply_apply, and_iff_right ⟨x,⟨⟨hx,trivial⟩,trivial⟩,rfl⟩]

theorem systemAt (rep : D.Represents g h B) {a x : M} (hx : x ∈ (chart a).source)
    (t : ℝ) {A : M → Ambient n} {U : Set M} (ho : IsOpen U) (hu : x ∈ U)
    (ha : ContMDiffOn M.model 𝓘(ℝ, Ambient n) ∞ A U) (hw : A x ∈ D.W) :
    quasiAt (background hM g n) (D.system g B) a t A x =
      vectorLaplacian g A x - D.term g h A x := by
  rw [sub_eq_add_neg]
  exact congrArg₂ (fun u v : Ambient n => u + v) (ambientPrincipal hM g hx ho hu ha)
    (rep a x hx t A U ho hu ha hw)

theorem parabolic (rep : D.Represents g h B)
    (sm : ∀ a, ContDiffOn ℝ ∞ (B a) ((D.system g B).allowed a)) :
    QuasilinearSystem (background hM g n) (D.system g B) := by
  constructor
  · intro a
    refine ⟨?_, fun z hz => ⟨hz.1, Reference.inv_pos g a z.1⟩, ?_, sm a⟩
    · exact ((Localization.Charts.domain_open hM a).preimage continuous_fst).inter
        (D.isOpen.preimage ((coords n).symm.continuous.comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd))))
    · exact (Reference.inv_smooth (background hM g n) a).comp
        contDiffOn_fst (fun _ hz => hz.1)
  · intro a x hx t A U ho hu ha
    have hx' := mem_extChartAt_source (I := M.model) x
    have H := D.allowed_iff g B hx.1 t A
    refine ⟨H.trans (D.allowed_iff g B hx' t A).symm, fun hw => ?_⟩
    exact (D.systemAt hM g h B rep hx.1 t ho hu (ambientSection.mp ha) (H.mp hw)).trans
      (D.systemAt hM g h B rep hx' t ho hu (ambientSection.mp ha) (H.mp hw)).symm

theorem solution_iff (rep : D.Represents g h B) (hu : UniqueDiffOn ℝ I)
    (A : ℝ → M → Ambient n) :
    C06_05.SmoothSolution (background hM g n) (D.system g B) 0 I A ↔ D.Solves g h I A := by
  have he (t : ℝ) (x : M) := D.allowed_iff g B (mem_extChartAt_source (I := M.model) x) t (A t)
  have eq (hs : SmoothPath (E := ambientBundle M n) I A) (t : ℝ) (ht : t ∈ I)
      (x : M) (hw : A t x ∈ D.W) :
      evolution (background hM g n) (D.system g B) 0 A t x =
        vectorLaplacian g (A t) x - D.term g h (A t) x := by
    have hA : ContMDiff M.model 𝓘(ℝ, Ambient n) ∞ (A t) :=
      (pathSmooth.mp hs).comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun _ => ⟨ht,trivial⟩)
    change quasiAt (background hM g n) (D.system g B) x t (A t) x + 0 = _
    rw [add_zero]
    exact D.systemAt hM g h B rep (mem_extChartAt_source x) t isOpen_univ
      (mem_univ x) hA.contMDiffOn hw
  constructor
  · rintro ⟨hs,hq⟩
    have hw (t : ℝ) (ht : t ∈ I) (x : M) := (he t x).mp ((hq t ht).1 x)
    refine ⟨pathSmooth.mp hs, hw, fun t ht x => ?_⟩
    exact (pathDerivative hs ht (hu t ht) x).symm.trans
      ((congrFun (hq t ht).2 x).trans (eq hs t ht x (hw t ht x)))
  · rintro ⟨hs,hw,hq⟩
    have hp := pathSmooth.mpr hs
    refine ⟨hp, fun t ht => ⟨fun x => (he t x).mpr (hw t ht x), ?_⟩⟩
    funext x
    exact (pathDerivative hp ht (hu t ht) x).trans
      ((hq t ht x).trans (eq hp t ht x (hw t ht x)).symm)

include hM
theorem localExistence (hN : Closed N) (rep : D.Represents g h B)
    (sm : ∀ a, ContDiffOn ℝ ∞ (B a) ((D.system g B).allowed a))
    (s : ℝ) (u : M → N) (hu : Smooth M N u) :
    ∃ b, s < b ∧ ∃ F, F s = u ∧ heatFlow g h (Icc s b) F := by
  apply D.existsFromAmbient g h hM hN preservation s u
  have had : admissible (background hM g n) (D.system g B) s (D.emb ∘ u) :=
    fun x => (D.allowed_iff g B (mem_extChartAt_source x) s _).mpr
      (D.covers (mem_range_self _))
  obtain ⟨b,hb,U,hi,hs⟩ := C06_05.smooth_short_time _ _ 0
    (D.parabolic hM g h B rep sm) (Or.inl rfl) s (D.emb ∘ u)
    (ambientSection.mpr (D.smooth.comp hu).contMDiffOn) had
  exact ⟨b,hb,U,hi,(D.solution_iff hM g h B rep (uniqueDiffOn_Icc hb) U).mp hs⟩

theorem localUniqueness (rep : D.Represents g h B)
    (sm : ∀ a, ContDiffOn ℝ ∞ (B a) ((D.system g B).allowed a))
    {s : ℝ} (hc : I.OrdConnected) (hs : IsLeast I s)
    {G : ℝ → M → N} (hf : heatFlow g h I F) (hg : heatFlow g h I G) (he : F s = G s) :
    EqOn F G I := by
  apply D.uniqueFromAmbient g h hc hs _ hf hg he
  intro U V hU hV hi t ht
  rcases (hs.2 ht).eq_or_lt with rfl | hst
  · exact hi
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_convex (convex_iff_ordConnected.mpr hc)
    ((show (Ioo s t).Nonempty from exists_between hst).mono (interior_maximal
      (Ioo_subset_Icc_self.trans (hc.out hs.1 ht)) isOpen_Ioo))
  exact C06_05.smooth_uniqueness _ _ 0 (D.parabolic hM g h B rep sm) (Or.inl rfl)
    I s hc hs U V ((D.solution_iff hM g h B rep hu U).mpr hU)
    ((D.solution_iff hM g h B rep hu V).mpr hV) hi ht

end Projection

namespace Projection
variable (D : Projection N n) (g : RiemannianMetric M) (h : RiemannianMetric N)
def component (i : Fin n) : Ambient n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (coords n).toContinuousLinearMap

theorem linearD {A : N → Ambient n} {p : N}
    (ha : MDifferentiableAt N.model 𝓘(ℝ, Ambient n) A p)
    (L : Ambient n →L[ℝ] ℝ) (v : Tangent N p) :
    d (L ∘ A) p v = L (mvfderiv N.model A p v) := by
  change mvfderiv N.model (L ∘ A) p v = _
  rw [mvfderiv_comp_apply p L.hasMFDerivAt.mdifferentiableAt ha]
  change mfderiv 𝓘(ℝ,Ambient n) 𝓘(ℝ,ℝ) L (A p) _ = _
  rw [L.hasMFDerivAt.mfderiv]
  rfl

def form (i : Fin n) (p : N) : Tangent N p →ₗ[ℝ] Tangent N p →ₗ[ℝ] ℝ :=
  (h.g p).comp (leviLinear h (diff_of_smooth isOpen_univ (mem_univ p)
    (gradientSmooth h ((component i).contMDiff.comp D.smooth))))

theorem form_apply (i : Fin n) (p : N) (v w : Tangent N p) :
    D.form h i p v w = component i (hessian h D.emb p v w) := by
  have hf := (component i).contMDiff.comp D.smooth
  have hw := (extend_smooth p w).contMDiffAt
    ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))
  change h.g p (leviCivita h (gradient h (component i ∘ D.emb)) p v) w = _
  rw [scalarHessian h hf]
  have H (y : N) := (D.smooth y).mdifferentiableAt (by simp)
  simp only [linearD (H _), hessian, map_sub]
  exact congrArg (fun a => a - component i (mvfderiv N.model D.emb p
    (leviCivita h (extend p w) p v))) (linearD
      ((smoothD (D.smooth p) hw).mdifferentiableAt (by simp)) (component i) v)

abbrev J (M : Manifold) (n : ℕ) := Jet (ambientBundle M n)
def point (z : J M n) := (coords n).symm z.2.2.1
def direction (z : J M n) (j : Ix M) : Ambient n := (coords n).symm (z.2.2.2 j)
def projected (z : J M n) (j : Ix M) : Tangent N (D.P (point z)) :=
  mfderiv 𝓘(ℝ, Ambient n) N.model D.P (point z) (direction z j)

def coefficient (a : M) (z : J M n) (i : Fin n) : ℝ :=
  -∑ j, ∑ k, Reference.invMetric g a z.1 j k *
    D.form h i (D.P (point z)) (D.projected z j) (D.projected z k)

theorem projected_jet (g : RiemannianMetric M) (hM : Closed M) (a x : M) (t : ℝ) (A : M → Ambient n)
    {U : Set M} (ho : IsOpen U) (hu : x ∈ U)
    (ha : ContMDiffOn M.model 𝓘(ℝ, Ambient n) ∞ A U) (hw : A x ∈ D.W) (j : Ix M) :
    D.projected (jet (flat M n) a t A x) j =
      differential (D.P ∘ A) x (axis a x j) := by
  unfold differential
  rw [mfderiv_comp x ((D.regular.contMDiffAt (D.isOpen.mem_nhds hw)).mdifferentiableAt
    (by simp)) ((ha.contMDiffAt (ho.mem_nhds hu)).mdifferentiableAt (by simp))]
  have H := Reference.first_cov (background hM g n) ho hu
    (ambientSection.mpr ha) (axis a x j)
  unfold projected direction
  simp only [jet]
  exact congrArg (fun u : Ambient n => mfderiv 𝓘(ℝ, Ambient n) N.model D.P (A x) u) H

set_option maxHeartbeats 800000 in
theorem represents (hM : Closed M) : D.Represents g h (D.coefficient g h) := by
  intro a x hx t A U ho hu ha hw
  apply (coords n).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, map_neg]
  funext i
  let L := (differential (D.P ∘ A) x).toLinearMap
  have H := Heat.Spectrum.realContraction g x (basis x) (chartBasis a x)
    ((D.form h i (D.P (A x))).compl₁₂ L L)
  change D.coefficient g h a (jet (flat M n) a t A x) i = -component i (D.term g h A x)
  unfold coefficient
  simp only [D.projected_jet g hM a x t A ho hu ha hw]
  have hv (j k : Ix M) : Reference.invMetric g a (jet (flat M n) a t A x).1 j k =
      (gram g x (chartBasis a x))⁻¹ j k := by
    simp only [Reference.invMetric, jet]
    rw [(chart a).left_inv hx]
  have he (j : Ix M) : axis a x j = chartBasis a x j :=
    HeatCoordinateConnection.coord_eq a j x hx
  simp only [LinearMap.compl₁₂_apply, L, ContinuousLinearMap.coe_coe] at H
  simp only [hv, he, ← D.form_apply, term, Extrinsic.contract, map_sum, map_smul, smul_eq_mul]
  exact congrArg Neg.neg H.symm

theorem frameSmooth (a : N) (i : Fin n) (j k : Ix N) :
    ScalarOn N (chart a).source
      (fun p => D.form h i p (coordField a j p) (coordField a k p)) := by
  have ho := isOpen_extChartAt_source (I := N.model) a
  exact h.smooth _ ho _ _ (nabla_smooth h ho (extend_smooth a (basis a j))
    ((gradientSmooth h ((component i).contMDiff.comp D.smooth)).mono (subset_univ _)))
    (extend_smooth a (basis a k))

theorem frameExpansion (a p : N) (hp : p ∈ (chart a).source) (i : Fin n)
    (v w : Tangent N p) :
    D.form h i p v w = ∑ j, ∑ k, components a p v j * (components a p w k *
      D.form h i p (coordField a j p) (coordField a k p)) := by
  have H (u : Tangent N p) : u = ∑ j, components a p u j • coordField a j p := by
    rw [← expand]
    exact ((isInvertible_mfderiv_extChartAt hp).inverse_apply_eq.mpr rfl).symm
  conv_lhs => rw [H v, H w]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem pointSmooth : ContDiff ℝ ∞ (point (M := M) (n := n)) :=
  (coords n).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))

theorem directionSmooth (j : Ix M) :
    ContDiff ℝ ∞ (fun z : J M n => direction z j) :=
  (coords n).symm.toContinuousLinearMap.contDiff.comp
    ((contDiff_apply ℝ _ j).comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))

theorem componentSmooth {z : J M n} (hw : point z ∈ D.W) (a : N)
    (ha : D.P (point z) ∈ (chart a).source) (j : Ix M) (k : Ix N) :
    ContDiffAt ℝ ∞ (fun w : J M n =>
      components a (D.P (point w)) (D.projected w j) k) z := by
  have hp := D.regular.contMDiffAt (D.isOpen.mem_nhds hw)
  have hc := (contMDiffOn_extChartAt (I := N.model) (x := a) (n := ∞)).contMDiffAt
    (by rw [← extChartAt_source (I := N.model)]; exact (isOpen_extChartAt_source a).mem_nhds ha)
  have he : ContDiffAt ℝ ∞ (chart a ∘ D.P) (point z) := (hc.comp _ hp).contDiffAt
  have H := ((he.fderiv_right (m := ∞) (by simp)).comp z pointSmooth.contDiffAt).clm_apply
    (directionSmooth j).contDiffAt
  apply ((contDiff_apply ℝ _ k).contDiffAt.comp z H).congr_of_eventuallyEq
  have ht := hp.continuousAt.comp (pointSmooth (M := M)).continuous.continuousAt
  filter_upwards [pointSmooth.continuous.continuousAt.preimage_mem_nhds
    (D.isOpen.mem_nhds hw), ht.preimage_mem_nhds ((isOpen_extChartAt_source a).mem_nhds ha)]
    with w hw' ha'
  have cp := D.regular.contMDiffAt (D.isOpen.mem_nhds hw')
  have cc := (contMDiffOn_extChartAt (I := N.model) (x := a) (n := ∞)).contMDiffAt
    (x := D.P (point w)) (by rw [← extChartAt_source (I := N.model)]; exact (isOpen_extChartAt_source a).mem_nhds ha')
  have eq := mfderiv_comp (point w) (cc.mdifferentiableAt (by simp))
    (cp.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at eq
  exact congrArg (fun L : TangentSpace 𝓘(ℝ, Ambient n) (point w) →L[ℝ]
      TangentSpace 𝓘(ℝ, Model N) ((chart a ∘ D.P) (point w)) =>
        (show Model N from L (direction w j)) k) eq.symm

theorem formSmooth {z : J M n} (hw : point z ∈ D.W) (i : Fin n) (j k : Ix M) :
    ContDiffAt ℝ ∞ (fun w : J M n => D.form h i (D.P (point w))
      (D.projected w j) (D.projected w k)) z := by
  let a := D.P (point z)
  have ha : D.P (point z) ∈ (chart a).source := mem_extChartAt_source a
  have hp := (D.regular.contMDiffAt (D.isOpen.mem_nhds hw)).comp z
    (pointSmooth (M := M)).contMDiff.contMDiffAt
  have ht := (isOpen_extChartAt_source a).mem_nhds ha
  have H := fun r s => (((D.frameSmooth h a i r s).contMDiffAt ht).comp z hp).contDiffAt
  have H' := ContDiffAt.sum (s := Finset.univ) fun r _ =>
    ContDiffAt.sum (s := Finset.univ) fun s _ =>
      (D.componentSmooth hw a ha j r).mul ((D.componentSmooth hw a ha k s).mul (H r s))
  apply H'.congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.preimage_mem_nhds ht] with w hh
  exact D.frameExpansion h a _ hh i _ _

theorem coefficientSmooth (hM : Closed M) (a : M) :
    ContDiffOn ℝ ∞ (D.coefficient g h a) ((D.system g (D.coefficient g h)).allowed a) := by
  refine contDiffOn_pi.mpr fun i => ?_
  apply ContDiffOn.neg
  apply ContDiffOn.sum
  intro j _
  apply ContDiffOn.sum
  intro k _
  have H := contDiffOn_pi.mp (contDiffOn_pi.mp
    (Reference.inv_smooth (background hM g n) a) j) k
  exact (H.comp contDiffOn_fst (fun _ hz => hz.1)).mul
    (fun _ hz => (D.formSmooth h hz.2 i j k).contDiffWithinAt)

end Projection

namespace TubeConstruction
/-- Apply the local inverse to an initially only pointwise continuous branch. -/
theorem smoothBranch {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : E → E) (u : Z → E) (r : Z → E) (z : Z)
    (hc : ContinuousAt u z) (hr : ContDiff ℝ ∞ r) (he : ∀ᶠ w in 𝓝 z, T (u w) = r w)
    (ht : ∀ᶠ y in 𝓝 (u z), ContDiffAt ℝ ∞ T y)
    (hi : Function.Injective (fderiv ℝ T (u z))) :
    ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ u w := by
  have H := ht.self_of_nhds
  let L := fderiv ℝ T (u z)
  have hb : Function.Bijective L :=
    ⟨hi, LinearMap.injective_iff_surjective.mp (show Function.Injective L.toLinearMap from hi)⟩
  let l := (LinearEquiv.ofBijective L.toLinearMap hb).toContinuousLinearEquiv
  have hd : HasFDerivAt T (l : E →L[ℝ] E) (u z) :=
    (H.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := H.toOpenPartialHomeomorph T hd hn
  have hs : u z ∈ e.source := H.mem_toOpenPartialHomeomorph_source hd hn
  have hinv : L.IsInvertible := ⟨l,rfl⟩
  have hinv' := (H.fderiv_right (m := ∞) (by simp)).continuousAt.eventually
    hinv.eventually_nhds
  have hu : u =ᶠ[𝓝 z] e.symm ∘ r := by
    filter_upwards [he, hc.preimage_mem_nhds (e.open_source.mem_nhds hs)] with w hw hw'
    rw [Function.comp_apply, ← hw]
    exact (e.left_inv hw').symm
  have hm : e.symm (r z) = u z := hu.eq_of_nhds.symm
  have hz : r z ∈ e.target := he.self_of_nhds ▸ e.map_source hs
  have hcont : ContinuousAt (e.symm ∘ r) z :=
    (e.continuousAt_symm hz).comp hr.continuous.continuousAt
  filter_upwards [hu.eventuallyEq_nhds, hr.continuous.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds hz), hcont.eventually (show ∀ᶠ y in 𝓝 ((e.symm ∘ r) z),
        ContDiffAt ℝ ∞ T y ∧ (fderiv ℝ T y).IsInvertible by
          rw [Function.comp_apply, hm]; exact ht.and hinv')] with w hw hw' hw''
  obtain ⟨hT,k,hk⟩ := hw''
  have hder : HasFDerivAt T (k : E →L[ℝ] E) (e.symm (r w)) := by
    rw [hk]
    exact (hT.differentiableAt (by simp)).hasFDerivAt
  exact ((e.contDiffAt_symm hw' hder hT).comp w hr.contDiffAt).congr_of_eventuallyEq hw

abbrev Space (m : ℕ) := Fin m → ℝ
variable {m : ℕ}
def normalMap (f : Space m → Ambient n) (p : Ambient n × Space m) :
    Ambient n × Space m :=
  (p.1, fun i => ⟪f p.2 - p.1, fderiv ℝ f p.2 (Pi.basisFun ℝ (Fin m) i)⟫)

theorem normalSmooth {f : Space m → Ambient n} {p : Ambient n × Space m}
    (hf : ContDiffAt ℝ ∞ f p.2) : ContDiffAt ℝ ∞ (normalMap f) p := by
  apply contDiffAt_fst.prodMk
  apply contDiffAt_pi.mpr
  intro i
  exact ((hf.comp p contDiffAt_snd).sub contDiffAt_fst).inner ℝ
    (((hf.fderiv_right (m := ∞) (by simp)).comp p contDiffAt_snd).clm_apply contDiffAt_const)

set_option maxHeartbeats 600000 in
theorem normalInjective {f : Space m → Ambient n} {p : Ambient n × Space m}
    (hf : ContDiffAt ℝ ∞ f p.2) (he : f p.2 = p.1)
    (hi : Function.Injective (fderiv ℝ f p.2)) :
    Function.Injective (fderiv ℝ (normalMap f) p) := by
  have H := ((normalSmooth (p := p) hf).differentiableAt (by simp)).hasFDerivAt
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have h1 : v.1 = 0 := by
    have eq := DFunLike.congr_fun ((H.fst).unique (hasFDerivAt_fst : HasFDerivAt
      (@Prod.fst (Ambient n) (Space m)) (ContinuousLinearMap.fst ℝ _ _) p)) v
    simpa [hv] using eq.symm
  have h2 (i : Fin m) :
      ⟪fderiv ℝ f p.2 v.2, fderiv ℝ f p.2 (Pi.basisFun ℝ (Fin m) i)⟫ = 0 := by
    let b := Pi.basisFun ℝ (Fin m) i
    let Y := fun w : Ambient n × Space m => fderiv ℝ f w.2 b
    have hY : ContDiffAt ℝ ∞ Y p :=
      ((hf.fderiv_right (m := ∞) (by simp)).comp p contDiffAt_snd).clm_apply contDiffAt_const
    have hX := (((hf.differentiableAt (by simp)).hasFDerivAt.comp p
      (hasFDerivAt_snd : HasFDerivAt (@Prod.snd (Ambient n) (Space m))
        (ContinuousLinearMap.snd ℝ _ _) p)).sub hasFDerivAt_fst)
    have hD := hX.inner ℝ (hY.differentiableAt (by simp)).hasFDerivAt
    let l : Ambient n × Space m →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
    have eq := DFunLike.congr_fun (hD.unique (l.hasFDerivAt.comp p H)) v
    change ⟪f p.2 - p.1, fderiv ℝ Y p v⟫ + ⟪fderiv ℝ f p.2 v.2 - v.1, Y p⟫ = l (fderiv ℝ (normalMap f) p v) at eq
    rw [he, sub_self, inner_zero_left, zero_add, h1, sub_zero, hv, map_zero] at eq
    exact eq
  have h3 : (innerSL ℝ (fderiv ℝ f p.2 v.2)).comp (fderiv ℝ f p.2) = 0 := by
    apply ContinuousLinearMap.coe_injective
    exact (Pi.basisFun ℝ (Fin m)).ext h2
  have hz : fderiv ℝ f p.2 v.2 = 0 :=
    inner_self_eq_zero.mp (DFunLike.congr_fun h3 v.2)
  exact Prod.ext h1 (hi (hz.trans (map_zero _).symm))

theorem normalMinimum {f : Space m → Ambient n} (z : Ambient n) (x : Space m)
    (hf : DifferentiableAt ℝ f x) (hm : ∀ y, ‖f x - z‖ ≤ ‖f y - z‖) :
    normalMap f (z,x) = (z,0) := by
  have H : IsLocalMin (fun y => ‖f y - z‖ ^ 2) x :=
    Eventually.of_forall fun y => pow_le_pow_left₀ (norm_nonneg _) (hm y) 2
  have h := H.hasFDerivAt_eq_zero (hf.hasFDerivAt.sub_const z).norm_sq
  refine Prod.ext rfl (funext fun i => ?_)
  have E := DFunLike.congr_fun h (Pi.basisFun ℝ (Fin m) i)
  change 2 • ⟪f x - z, fderiv ℝ f x (Pi.basisFun ℝ (Fin m) i)⟫ = (0 : ℝ) at E
  rw [two_smul] at E
  change ⟪f x - z, fderiv ℝ f x (Pi.basisFun ℝ (Fin m) i)⟫ = 0
  linarith

variable {P : Ambient n → N}
theorem nearestContinuous (he : Topology.IsEmbedding e)
    (hp : ∀ z y, ‖z - e (P z)‖ ≤ ‖z - e y‖) (x : N) :
    ContinuousAt P (e x) ∧ P (e x) = x := by
  have hx : P (e x) = x := by
    apply he.injective
    simpa [sub_eq_zero,eq_comm] using hp (e x) x
  refine ⟨?_,hx⟩
  rw [ContinuousAt, hx, he.tendsto_nhds_iff]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (e x) (half_pos hε)] with z hz
  have H := dist_triangle (e (P z)) z (e x)
  rw [dist_comm (e (P z)) z] at H
  change dist z (e x) < ε / 2 at hz
  have H' := hp z x
  rw [← dist_eq_norm, ← dist_eq_norm] at H'
  change dist (e (P z)) (e x) < ε
  linarith

theorem chartInjective (hN : Closed N)
    (hs : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e) (x : N)
    (hi : Function.Injective (mfderiv N.model 𝓘(ℝ, Ambient n) e x)) :
    Function.Injective (fderiv ℝ (e ∘ (chart x).symm) (chart x x)) := by
  letI : BoundarylessManifold N.model N :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hN.2
  have ha : range N.model ∈ 𝓝 (chart x x) :=
    mem_interior_iff_mem_nhds.mp BoundarylessManifold.isInteriorPoint
  have H := ((hs x).mdifferentiableAt (by simp)).mvfderiv
  rw [fderivWithin_of_mem_nhds ha] at H
  intro v w heq
  apply hi (a₁ := v) (a₂ := w)
  have K := DFunLike.congr_fun H (show Tangent N x from v)
  have L := DFunLike.congr_fun H (show Tangent N x from w)
  exact K.trans (heq.trans L.symm)

set_option maxHeartbeats 800000 in
theorem nearestSmooth (hN : Closed N) (hs : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e)
    (he : Topology.IsEmbedding e)
    (hi : ∀ x, Function.Injective (mfderiv N.model 𝓘(ℝ, Ambient n) e x))
    (hp : ∀ z y, ‖z - e (P z)‖ ≤ ‖z - e y‖) (x : N) :
    ∀ᶠ z in 𝓝 (e x), ContMDiffAt 𝓘(ℝ, Ambient n) N.model ∞ P z := by
  letI : BoundarylessManifold N.model N :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hN.2
  obtain ⟨hc,hx⟩ := nearestContinuous he hp x
  let c := chart x
  let f := e ∘ c.symm
  let u := fun z => (z, c (P z))
  have hcx : ContinuousAt c x := (contMDiffAt_extChartAt (I := N.model) (n := ∞) (x := x)).continuousAt
  have hu : ContinuousAt u (e x) :=
    continuousAt_id.prodMk (hcx.comp_of_eq hc hx)
  have hu0 : u (e x) = (e x, c x) := by simp [u,hx]
  have hsrc : ∀ᶠ z in 𝓝 (e x), P z ∈ c.source :=
    hc.preimage_mem_nhds (by rw [hx]; exact extChartAt_source_mem_nhds x)
  have ht : c.target ∈ 𝓝 (c x) :=
    mem_interior_iff_mem_nhds.mp (N.model.isInteriorPoint_iff.mp
      (show N.model.IsInteriorPoint x from BoundarylessManifold.isInteriorPoint))
  have hct : ∀ᶠ y in 𝓝 (c x), ContMDiffAt 𝓘(ℝ, Model N) N.model ∞ c.symm y :=
    (eventually_eventually_nhds.mpr ht).mono fun y hy =>
      (contMDiffOn_extChartAt_symm (I := N.model) (n := ∞) x).contMDiffAt hy
  have hf : ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y :=
    hct.mono fun y hy => ((hs _).comp y hy).contDiffAt
  have hcu : Tendsto (c ∘ P) (𝓝 (e x)) (𝓝 (c x)) := by
    rw [← hx] at hcx
    simpa only [Function.comp_apply,hx] using (hcx.comp hc).tendsto
  have H : ∀ᶠ w in 𝓝 (e x), ContDiffAt ℝ ∞ u w := by
    apply smoothBranch (normalMap f) u (fun z => (z,0)) _ hu
      (contDiff_id.prodMk contDiff_const)
    · filter_upwards [hsrc, hcu.eventually hf] with z hz hd
      apply normalMinimum z (c (P z)) (hd.differentiableAt (by simp))
      intro y
      rw [norm_sub_rev, norm_sub_rev (f y)]
      simpa only [f,Function.comp_apply,c.left_inv hz] using hp z (c.symm y)
    · rw [hu0]
      exact (continuousAt_snd.eventually hf).mono fun _ h => normalSmooth h
    · rw [hu0]
      exact normalInjective hf.self_of_nhds (congrArg e (c.left_inv (mem_extChartAt_source x)))
        (chartInjective hN hs x (hi x))
  filter_upwards [H, hcu.eventually hct, hsrc.eventually_nhds] with z hz hcz hsz
  apply (hcz.comp z hz.snd.contMDiffAt).congr_of_eventuallyEq
  exact hsz.mono fun w hw => (c.left_inv hw).symm

end TubeConstruction

theorem projectionExists (N : Manifold) [Nonempty N] (hN : Closed N) :
    ∃ n, Nonempty (Projection N n) := by
  letI : CompactSpace N := hN.1
  obtain ⟨n,e,hs,he,hi⟩ := Support.existsEuclideanEmbedding N
  have hmin (z : Ambient n) : ∃ p : N, ∀ y, ‖z - e p‖ ≤ ‖z - e y‖ := by
    obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := N))
      ((continuous_const (y := z)).sub hs.continuous).norm.continuousOn
    exact ⟨p,fun y => hp (mem_univ y)⟩
  choose P hP using hmin
  let W := {z | ContMDiffAt 𝓘(ℝ, Ambient n) N.model ∞ P z}
  refine ⟨n,⟨⟨e,hs,he.isEmbedding,hi,interior W,P,isOpen_interior,?_,?_,fun z _ => hP z⟩⟩⟩
  · rintro _ ⟨x,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr
      (TubeConstruction.nearestSmooth hN hs he.isEmbedding hi hP x)
  · intro z hz
    exact (show ContMDiffAt 𝓘(ℝ, Ambient n) N.model ∞ P z from
      interior_subset hz).contMDiffWithinAt

theorem existence : Specs.IndexGeometry.GEO12.LocalMapHeat.existence := by
  intro M N hM hN g h s u hu
  cases isEmpty_or_nonempty M with
  | inl h0 =>
    refine ⟨s + 1, by linarith, fun _ => u, rfl, ?_, ?_⟩
    · intro p _
      exact isEmptyElim p.2
    · intro t _ x
      exact isEmptyElim x
  | inr hm =>
    letI : Nonempty N := hm.map u
    obtain ⟨n,⟨D⟩⟩ := projectionExists N hN
    exact D.localExistence hM g h (D.coefficient g h) hN
      (D.represents g h hM) (D.coefficientSmooth g h hM) s u hu

theorem uniqueness : Specs.IndexGeometry.GEO12.LocalMapHeat.uniqueness := by
  intro M N hM hN g h I s hc hs F G hf hg hi
  cases isEmpty_or_nonempty M with
  | inl h0 => exact fun _ _ => funext fun x => isEmptyElim x
  | inr hm =>
    letI : Nonempty N := hm.map (F s)
    obtain ⟨n,⟨D⟩⟩ := projectionExists N hN
    exact D.localUniqueness hM g h (D.coefficient g h) (D.represents g h hM)
      (D.coefficientSmooth g h hM) hc hs hf hg hi

end IndexGeometry.GEO12.LocalMapHeat
