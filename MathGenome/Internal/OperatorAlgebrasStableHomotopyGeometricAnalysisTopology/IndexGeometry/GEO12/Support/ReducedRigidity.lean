import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ReducedChartMajorant
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ReducedMassCancellation
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.WeakHeatRegularity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ReducedLimit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.OrdinaryChartCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ReducedRigidity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_A02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SolitonFlow
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section
open scoped Manifold ContDiff Topology Kronecker
open Set Filter MeasureTheory
namespace IndexGeometry.GEO12.ReducedRigidity
open IndexGeometry.GEO12.Geometry RicciFlow MetricVariation HeatIdentity TensorCalculus
open OrdinaryChartCalculus ReducedLimit
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {f : ℝ → M → ℝ}
set_option maxHeartbeats 1600000

abbrev Heat (g : ℝ → RiemannianMetric M) (f : ℝ → M → ℝ) :=
  ConjugateHeat g (Iio 0) (fun t => density (-t) (f t))

lemma positive (f : ℝ → M → ℝ) (t : ℝ) (ht : t < 0) (x : M) :
    0 < density (-t) (f t) x := pos x _ (neg_pos.mpr ht)

lemma tauRate (t : ℝ) (_ : t ∈ Iio (0 : ℝ)) :
    HasDerivWithinAt (fun s => -s) (-1) (Iio 0) t :=
  (hasDerivWithinAt_id t _).neg

lemma smoothPotential (hv : Heat g f) : Joint (Iio 0) f :=
  jointF (τ := fun s => -s) (convex_Iio _) (show (Iio (0 : ℝ)).Nontrivial from ⟨-1, by norm_num, -2, by norm_num, by norm_num⟩) (t := -1)
    (by norm_num) (fun _ ht => neg_pos.mpr ht) tauRate hv.1

lemma potentialRate (hv : Heat g f) {t : ℝ} (ht : t ∈ Iio 0) (x : M) :
    HasDerivWithinAt (fun s => f s x) (rate (g t) (-t) (f t) x) (Iio 0) t :=
  fRate x ht (τ := fun s => -s) (fun _ hs => neg_pos.mpr hs)
    (tauRate t ht) hv (slice (smoothPotential hv) ht)

lemma bracketAt (hv : Heat g f) {t : ℝ} (ht : t < 0) (x : M)
    (he : -2 * deriv (fun s => f s x) t + gradSq (g t) (f t) x -
      scalar (g t) x + f t x / (-t) = 0) :
    B (g t) (-t) (f t) x = 0 := by
  rw [((potentialRate hv ht x).hasDerivAt (Iio_mem_nhds ht)).deriv] at he
  unfold rate at he
  have hn := ht.ne
  field_simp at he
  unfold B A
  linarith

lemma bracketTime (hg : IsFlow g (Iio 0)) (hv : Heat g f) (x : M) :
    ContinuousOn (fun s => B (g s) (-s) (f s) x) (Iio 0) := by
  intro t ht
  exact (bRate x (convex_Iio _) hg ht (smoothPotential hv)
    (τ := fun s => -s) (neg_pos.mpr ht) (tauRate t ht) (potentialRate hv ht)).continuousWithinAt

lemma tensorZero (k : RiemannianMetric M) (x : M) (S : Two M)
    (h : pair k S S x = 0) (L : Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] ℝ)
    (he : ∀ v w, L v w = S x v w) (v w : Tangent M x) : S x v w = 0 := by
  let A := (gram k x (basis x))⁻¹
  have ha : A.PosDef := (Transport.Native.gramPositive k x _).inv
  let u : Fin M.dim × Fin M.dim → ℝ := fun p => S x (basis x p.1) (basis x p.2)
  have hu : u = 0 := by
    apply SolitonFlow.zero_of_pair _ (ha.kronecker ha)
    rw [SolitonFlow.pair_kronecker]
    exact (congrArg Real.sqrt h).trans Real.sqrt_zero
  have hl : L = 0 := by
    apply (basis x).ext
    intro i
    apply (basis x).ext
    intro j
    rw [he]
    exact congrFun hu (i,j)
  rw [← he, hl]
  rfl

theorem shrinker (hg : IsFlow g (Iio 0)) (hv : Heat g f) (hb : bracket g f) :
    equation g f := by
  intro t ht x v w
  let S : Two M := fun y u z => ricci (g t) y u z + hess (g t) (f t) y u z -
      (g t).g y u z / (2 * (-t))
  let D := fun s => defect (g s) (-s) (f s)
  have hz (s : ℝ) (hs : s < 0) : D s = fun _ => 0 := by
    funext y
    exact mul_eq_zero_of_left (hb s hs y) _
  have hd : HasDerivWithinAt (fun s => D s x)
      (-laplacian (g t) (D t) x + scalar (g t) x * D t x +
        2 * (-t) * pair (g t) S S x * density (-t) (f t) x) (Iio 0) t :=
    localConjugateHeat M g _ (convex_Iio _) hg (fun s => -s) f
      (fun _ hs => neg_pos.mpr hs) tauRate hv t ht x
  have hc : HasDerivWithinAt (fun s => D s x) 0 (Iio 0) t :=
    (hasDerivWithinAt_const t (Iio 0) (0 : ℝ)).congr
      (fun s hs => congrFun (hz s hs) x) (congrFun (hz t ht) x)
  have he := (hd.hasDerivAt (Iio_mem_nhds ht)).unique (hc.hasDerivAt (Iio_mem_nhds ht))
  rw [hz t ht, lapConst, neg_zero, mul_zero, add_zero, zero_add] at he
  have hp := (mul_eq_zero.mp he).resolve_right (positive f t ht x).ne'
  have hS := (mul_eq_zero.mp hp).resolve_left (mul_pos (by norm_num) (neg_pos.mpr ht)).ne'
  apply sub_eq_zero.mp
  let L := ricciForm (g t) x +
    Bochner.firstLinear (g t) (gradSm (g t) (slice (smoothPotential hv) ht)) x -
    (2 * (-t))⁻¹ • (g t).g x
  apply tensorZero (g t) x S hS L _ v w
  intro a b
  change ricci (g t) x a b + hess (g t) (f t) x a b -
    (2 * (-t))⁻¹ * (g t).g x a b = _
  simp only [S, div_eq_mul_inv, mul_comm]

section Charts
open SupportDistribution
set_option backward.isDefEq.respectTransparency false

/-- The ordinary pairing formula needs only an open chart target here,
since the limit need not be compact. -/
lemma normInChart (hb : M.model.boundary M = ∅) (a : M) (z : Terminal.Z M.dim)
    (hy : z.2 ∈ (extChartAt M.model a).target) (hf : Sm (f (z.1 0))) :
    SupportDistribution.pairing (field g a) (lift a f) (lift a f) z =
      gradSq (g (z.1 0)) (f (z.1 0)) ((extChartAt M.model a).symm z.2) := by
  let E := extChartAt M.model a
  let x := E.symm z.2
  let k := g (z.1 0)
  let F := f (z.1 0)
  let X := gradient k F x
  have hx : x ∈ E.source := E.map_target hy
  have hn := (ReducedChartMajorant.openTarget hb a).mem_nhds hy
  have hs : ContMDiffAt 𝓘(ℝ, Model M) M.model ∞ E.symm z.2 := (contMDiffOn_extChartAt_symm a).contMDiffAt hn
  have hL := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hy
  rw [mfderivWithin_of_mem_nhds (mem_of_superset hn (extChartAt_target_subset_range a))] at hL
  have hd := mfderiv_comp z.2 (HeatIdentity.diff x hf) (hs.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  have hdx (i : Fin M.dim) : dx (F ∘ E.symm) z.2 i = d F x (coordField a i x) := by
    have he : coordField a i x = mfderiv 𝓘(ℝ, Model M) M.model E.symm z.2 (e i) := by
      apply (isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mpr
      rw [coord_basis, Pi.basisFun_apply]
      exact (DFunLike.congr_fun hL (e i)).symm
    rw [he]
    exact DFunLike.congr_fun hd (e i)
  change (∑ i, ∑ j, (matrixAt k a x)⁻¹ i j *
    dx (F ∘ E.symm) z.2 i * dx (F ∘ E.symm) z.2 j) = k.g x X X
  rw [HeatIdentity.dual]
  conv_rhs => rhs; rw [← coframe_span hx X]
  simp only [hdx, d, map_sum, map_smul, smul_eq_mul, coframe_inverse k hx,
    X, HeatIdentity.dual, Finset.mul_sum, mul_comm, mul_left_comm]

theorem entropyBracket (hb : M.model.boundary M = ∅) (hg : IsFlow g (Iio 0))
    {q : M} (hi : identities g q f) (hv : Heat g f) : bracket g f := by
  obtain ⟨A,_,hA⟩ := hi
  intro t ht a
  let E := extChartAt M.model a
  let I : Set (V 1) := {s | s 0 < 0}
  have ho : IsOpen I := isOpen_lt (continuous_apply _) continuous_const
  have hu := ReducedChartMajorant.openTarget hb a
  have he := (hA a).2.1
  change ∀ᵐ z ∂volume.restrict (I ×ˢ E.target), _ at he
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at he
  have ha := mem_extChartAt_source (I := M.model) a
  have hh : (fun s : V 1 => B (g (s 0)) (-(s 0)) (f (s 0)) a) =ᵐ[volume.restrict I]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [Measure.ae_ae_of_ae_prod he, ae_restrict_mem ho.measurableSet] with s hs hsI
    have hf := HeatIdentity.slice (smoothPotential hv) (show s 0 ∈ Iio (0:ℝ) from hsI)
    have hx : (fun y => B (g (s 0)) (-(s 0)) (f (s 0)) (E.symm y)) =ᵐ[volume.restrict E.target]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hs, ae_restrict_mem hu.measurableSet] with y hy hm
      have h := hy.2.2
      rw [normInChart (g := g) hb a (s,y) hm hf] at h
      exact bracketAt hv hsI (E.symm y) h
    have hc := (smB (g (s 0)) hf (-(s 0))).continuousOn.comp
      (continuousOn_extChartAt_symm (I := M.model) a) (mapsTo_univ _ _)
    have hy := Measure.eqOn_open_of_ae_eq hx hu hc continuousOn_const (E.map_source ha)
    simpa only [E.left_inv ha] using hy
  have hc := (bracketTime hg hv a).comp (continuous_apply (0 : Fin 1)).continuousOn
    (show MapsTo (fun s : V 1 => s 0) I (Iio (0:ℝ)) from fun _ h => h)
  exact Measure.eqOn_open_of_ae_eq hh ho hc continuousOn_const (x := fun _ => t) ht

end Charts

section Motion
open IndexGeometry.GEO12.Pullback SolitonFlow
open private solutionSmooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ConnectionTimeDerivative
set_option backward.isDefEq.respectTransparency false

lemma driftComponents (hg : IsFlow g (Iio 0)) (hf : Joint (Iio 0) f)
    (a : M) (i : Fin M.dim) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => coframe a i p.2 (SolitonFlow.drift g f p.1 p.2))
      (Iio 0 ×ˢ (extChartAt M.model a).source) := by
  let U := (extChartAt M.model a).source
  have ho : IsOpen U := isOpen_extChartAt_source a
  have hc (j) : VectorFieldOn M U (coordField a j) := Transport.Native.extend_smooth a _
  let A := fun p : ℝ × M => matrixAt (g p.1) a p.2
  let b := fun (p : ℝ × M) j => -d (f p.1) p.2 (coordField a j p.2)
  let X := fun p : ℝ × M => SolitonFlow.drift g f p.1 p.2
  let v := fun (p : ℝ × M) j => coframe a j p.2 (X p)
  refine solutionSmooth (S := Iio 0 ×ˢ U) A b v (fun j k => hg.1 _ ho _ _ (hc j) (hc k))
    (fun j => (Support.SpatialTimeDerivative.spatialSmooth (F := f) ho (convex_Iio _)
      (hf.mono (Set.prod_mono (Subset.refl _) (subset_univ _))) (hc j)).neg)
    (fun p hp => (OrdinaryChartCalculus.positive _ hp.2).det_pos.ne') ?_ i
  intro p hp
  funext j
  have he : b p j = (g p.1).g p.2 (coordField a j p.2) (X p) := by
    simp only [X, SolitonFlow.drift, map_neg, HeatIdentity.dual, b]
  rw [he]
  conv_rhs => rw [← coframe_span hp.2 (X p)]
  simp [A, v, matrixAt, Matrix.mulVec, dotProduct, mul_comm]

lemma smoothDrift (hg : IsFlow g (Iio 0)) (hf : Joint (Iio 0) f)
    {a b : ℝ} (hb : b < 0) :
    SmoothFieldOnStrip (Icc a b) (SolitonFlow.drift g f) := by
  let X := SolitonFlow.drift g f
  let Y := fun p : ℝ × M => (⟨p.2, X p.1 p.2⟩ : TangentBundle M.model M)
  intro z hz
  refine ⟨Y, ?_, Eventually.of_forall fun _ => rfl⟩
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (Iio_mem_nhds (hz.1.2.trans_lt hb))] with p hp
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_snd, contMDiffAt_pi_module_iff.mpr ?_⟩
  intro i
  have hn := (isOpen_extChartAt_source (I := M.model) p.2).mem_nhds (mem_extChartAt_source p.2)
  apply ((driftComponents hg hf p.2 i).contMDiffAt
    (prod_mem_nhds (Iio_mem_nhds hp) hn)).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hn] with u hu
  have hm : u.2 ∈ (trivializationAt (Model M) (Tangent M) p.2).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hu
  change (trivializationAt (Model M) (Tangent M) p.2 ⟨u.2, X u.1 u.2⟩).2 i = _
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hm,
    TangentBundle.continuousLinearMapAt_trivializationAt (by simpa using hu)]
  rfl

theorem similarityOfGrowth (hb : M.model.boundary M = ∅) (hg : IsFlow g (Iio 0))
    (hf : Joint (Iio 0) f) (he : equation g f)
    (hl : ∀ a b : ℝ, a < b → b < 0 → ∃ k : RiemannianMetric M,
      CompleteMetric k ∧ LinearGrowth k (Icc a b) (SolitonFlow.drift g f)) :
    canonical g f := by
  intro a b hab hb' s hs
  have hsub : Icc a b ⊆ Iio (0 : ℝ) := fun _ ht => ht.2.trans_lt hb'
  apply SolitonFlow.selfSimilar (f := f) (τ := fun t => -t) _ s hs
  refine ⟨hb, hab, ⟨?_, ?_⟩, fun _ ht => neg_pos.mpr (hsub ht),
    fun t ht => (tauRate t (hsub ht)).mono hsub, smoothDrift hg hf hb',
    hl a b hab hb', fun t ht => he t (hsub ht)⟩
  · intro U ho X Y hx hy
    exact (hg.1 U ho X Y hx hy).mono (Set.prod_mono hsub (Subset.refl _))
  · intro t ht x v w
    exact (hg.2 t (hsub ht) x v w).mono hsub

end Motion

open IndexGeometry.GEO12.Pointed IndexGeometry.GEO12.Pullback
open scoped ENNReal
variable [ConnectedSpace M]

lemma completeReference (hb : M.model.boundary M = ∅) {k : RiemannianMetric M}
    (hc : completeMetric k) : CompleteMetric k := by
  obtain ⟨S,m,C,T,F,e,hto,hfrom,he,hm,hC,_,hF⟩ := Support.Geodesics.boundaryless M k hb
  have h := ReducedBallGrowth.distance_presentation hto hfrom he hm hC hF
  obtain ⟨d,ht,hd,_⟩ := complete_presentation h hc
  letI := d.replaceTopology ht.symm
  intro c hseq
  obtain ⟨y,hy⟩ := hc c hseq
  refine ⟨y, EMetric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [hy ε hε] with i hi
  rw [edist_dist, show dist (c i) y = _ from hd (c i) y]
  rw [h] at hi
  exact hi

omit [ConnectedSpace M] in
lemma metricBound (hg : IsFlow g (Iio 0)) {a b C : ℝ} (hab : a < b) (hb : b < 0)
    (hr : ∀ t ∈ Icc a b, ∀ x, rmNorm (g t) x ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x v,
      (g s).g x v v ≤ K * (g t).g x v v := by
  let D : ℝ := 2 * (M.dim * |C|)
  have hn : 0 ≤ D := by unfold D; positivity
  refine ⟨Real.exp (D * (b-a)), Real.one_le_exp_iff.mpr
    (mul_nonneg hn (sub_nonneg.mpr hab.le)), ?_⟩
  intro s hs t ht x v
  by_cases hv : v = 0
  · simp [hv]
  let F := fun s => (g s).g x v v
  have hp (r) : 0 < F r := (g r).positive _ _ hv
  have hd (r) (h : r ∈ Icc a b) :
      HasDerivWithinAt (fun u => Real.log (F u)) (-2 * ricci (g r) x v v / F r)
        (Icc a b) r :=
    ((hg.2 r (h.2.trans_lt hb) x v v).mono
      (show Icc a b ⊆ Iio (0:ℝ) from fun _ hu => hu.2.trans_lt hb)).log (hp r).ne'
  have hl (r) (h : r ∈ Icc a b) : ‖-2 * ricci (g r) x v v / F r‖ ≤ D := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hp r), abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0:ℝ)<2), div_le_iff₀ (hp r)]
    unfold D
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((GrowthContractions.ricci_le (g r) v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((hr r h x).trans (le_abs_self C)) (Nat.cast_nonneg _)) (hp r).le)) (by norm_num)
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hl ht hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have hi : |s-t| ≤ b-a := abs_le.mpr ⟨by linarith [ht.2,hs.1], by linarith [ht.1,hs.2]⟩
  have he := Real.exp_le_exp.mpr ((le_abs_self _).trans
    (h.trans (mul_le_mul_of_nonneg_left hi hn)))
  rw [Real.exp_sub, Real.exp_log (hp s), Real.exp_log (hp t)] at he
  exact (div_le_iff₀ (hp t)).mp he

lemma leOnOpen {X : Type} [TopologicalSpace X] [MeasureSpace X]
    [Measure.IsOpenPosMeasure (volume : Measure X)] {U : Set X} {u v : X → ℝ}
    (ho : IsOpen U) (hu : ContinuousOn u U) (hv : ContinuousOn v U)
    (h : ∀ᵐ x ∂volume.restrict U, u x ≤ v x) : ∀ x ∈ U, u x ≤ v x := by
  have he : (fun x => min (u x) (v x)) =ᵐ[volume.restrict U] u :=
    h.mono fun _ hx => min_eq_left hx
  intro x hx
  exact min_eq_left_iff.mp (Measure.eqOn_open_of_ae_eq he ho (hu.inf hv) hu hx)

lemma gradientControl (hb : M.model.boundary M = ∅) (hg : IsFlow g (Iio 0))
    {q : M} (hi : identities g q f) (hv : Heat g f) {a b K : ℝ} (hab : a < b)
    (hb' : b < 0) (hc : completeMetric (g a)) (hk : 1 ≤ K)
    (hm : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x v,
      (g s).g x v v ≤ K * (g t).g x v v) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Ioo a b, ∀ x,
      Real.sqrt (gradSq (g t) (f t) x) ≤ L * (1 + (distance (g a) q x).toReal) := by
  obtain ⟨A,hpos,hA⟩ := hi
  have hK : 0 < K := zero_lt_one.trans_le hk
  let r := fun x => (distance (g a) q x).toReal
  obtain ⟨hfin,hcont,_⟩ := proper_distance _ hb hc
  have hr := hcont.comp (show Continuous (fun x : M => (q,x)) from continuous_const.prodMk continuous_id)
  dsimp only [Function.comp_def] at hr
  let L := A * ((Real.sqrt (-b))⁻¹ + K / (-b))
  have hL : 0 ≤ L := mul_nonneg hpos.le (add_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (div_nonneg hK.le (neg_pos.mpr hb').le))
  refine ⟨L,hL,?_⟩
  intro t ht x
  let E := extChartAt M.model x
  let I : Set (SupportDistribution.V 1) := {s | s 0 ∈ Ioo a b}
  have ho : IsOpen I := isOpen_Ioo.preimage (continuous_apply (0 : Fin 1) : Continuous (fun s : SupportDistribution.V 1 => s 0))
  have hu := ReducedChartMajorant.openTarget hb x
  have he := (hA x).2.1
  let J : Set (SupportDistribution.V 1) := {s | s 0 < 0}
  change ∀ᵐ z ∂volume.restrict (J ×ˢ E.target), _ at he
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at he
  have hs := ae_restrict_of_ae_restrict_of_subset
    (show I ⊆ J from fun _ h => h.2.trans hb') (Measure.ae_ae_of_ae_prod he)
  let P := fun (s : SupportDistribution.V 1) => Real.sqrt (gradSq (g (s 0)) (f (s 0)) x)
  have hp : ContinuousOn P I := by
    have ht' : ContinuousOn (fun u => gradSq (g u) (f u) x) (Iio 0) :=
      fun u hu => (gradRate x (convex_Iio _) hg hu (smoothPotential hv)
        (potentialRate hv hu)).continuousWithinAt
    exact (ht'.sqrt.comp (continuous_apply (0 : Fin 1)).continuousOn (show MapsTo (fun s : SupportDistribution.V 1 => s 0) I (Iio (0:ℝ)) from fun _ h => h.2.trans hb'))
  suffices ∀ᵐ s ∂volume.restrict I, P s ≤ L * (1 + r x) from
    leOnOpen ho hp continuousOn_const this (fun _ => t) ht
  filter_upwards [hs, ae_restrict_mem ho.measurableSet] with s hs hsi
  have hst : s 0 < 0 := hsi.2.trans hb'
  have hf := HeatIdentity.slice (smoothPotential hv) (show s 0 ∈ Iio (0:ℝ) from hst)
  have h1 := (sqSm (g (s 0)) hf).continuousOn.sqrt.comp
    (continuousOn_extChartAt_symm (I := M.model) x) (mapsTo_univ _ _)
  have h2 : ContinuousOn (fun y => L * (1 + r (E.symm y))) E.target :=
    continuousOn_const.mul (continuousOn_const.add
      (hr.comp_continuousOn (continuousOn_extChartAt_symm (I := M.model) x)))
  have hx := mem_extChartAt_source (I := M.model) x
  suffices ∀ᵐ y ∂volume.restrict E.target, Real.sqrt (gradSq (g (s 0)) (f (s 0)) (E.symm y)) ≤
      L * (1 + r (E.symm y)) by
    have h := leOnOpen hu h1 h2 this (E x) (E.map_source hx)
    simpa only [Function.comp_apply, E, P, (extChartAt M.model x).left_inv hx] using h
  filter_upwards [hs, ae_restrict_mem hu.measurableSet] with y hy hym
  have h := hy.2.1
  rw [normInChart (g := g) hb x (s,y) hym hf] at h
  let z := E.symm y
  apply h.trans
  have hb0 := neg_pos.mpr hb'
  have hbs := neg_le_neg hsi.2.le
  have hd : (distance (g (s 0)) q z).toReal ≤ K * r z :=
    LengthGrowth.distance_compare hk (hm _ (Ioo_subset_Icc_self hsi) a
      (left_mem_Icc.mpr hab.le)) (hfin q z)
  have hrz : 0 ≤ r z := ENNReal.toReal_nonneg
  change A * ((Real.sqrt (-(s 0)))⁻¹ + (distance (g (s 0)) q z).toReal / (-(s 0))) ≤
    A * ((Real.sqrt (-b))⁻¹ + K / (-b)) * (1 + r z)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hpos.le
  have hu' := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hb0) (Real.sqrt_le_sqrt hbs)
  simp only [one_div] at hu'
  refine (add_le_add hu' (div_le_div₀ (mul_nonneg hK.le hrz) hd hb0 hbs)).trans ?_
  rw [mul_div_right_comm]
  nlinarith only [div_nonneg hK.le hb0.le, mul_nonneg (inv_nonneg.mpr
    (Real.sqrt_nonneg (-b))) hrz]

def BoundedStrips (g : ℝ → RiemannianMetric M) :=
  ∀ a b : ℝ, a < b → b < 0 → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, rmNorm (g t) x ≤ C

theorem driftGrowth (hb : M.model.boundary M = ∅) (hg : IsFlow g (Iio 0))
    (hc : ∀ t < (0 : ℝ), completeMetric (g t)) (hr : BoundedStrips g)
    {q : M} (hi : identities g q f) (hv : Heat g f) (a b : ℝ) (hab : a < b) (hb' : b < 0) :
    ∃ k : RiemannianMetric M, CompleteMetric k ∧
      LinearGrowth k (Icc a b) (SolitonFlow.drift g f) := by
  let u := a - 1
  let w := b / 2
  have huw : u < w := by unfold u w; linarith
  have hw : w < 0 := by unfold w; linarith
  have hu := huw.trans hw
  obtain ⟨C,hC⟩ := hr u w huw hw
  obtain ⟨K,hK,hm⟩ := metricBound hg huw hw hC
  obtain ⟨L,hL,hl⟩ := gradientControl hb hg hi hv huw hw (hc u hu) hK hm
  have hfin := (proper_distance _ hb (hc u hu)).1
  refine ⟨g u,completeReference hb (hc u hu),?_⟩
  intro o
  let d := fun x y => (distance (g u) x y).toReal
  have hd (x y) : 0 ≤ d x y := ENNReal.toReal_nonneg
  refine ⟨Real.sqrt K * L * (1 + d q o), by have := hd q o; positivity, ?_⟩
  intro t ht x _
  have hi' : t ∈ Ioo u w := ⟨by unfold u; linarith [ht.1], by unfold w; linarith [ht.2]⟩
  let X := gradient (g t) (f t) x
  have hh := hm u (left_mem_Icc.mpr huw.le) t (Ioo_subset_Icc_self hi') x X
  change Real.sqrt ((g u).g x (-X) (-X)) ≤ _
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
  apply (Real.sqrt_le_sqrt hh).trans
  rw [Real.sqrt_mul (zero_le_one.trans hK)]
  refine (mul_le_mul_of_nonneg_left (hl t hi' x) (Real.sqrt_nonneg _)).trans ?_
  have ht' : d q x ≤ d q o + d o x := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin q o, hfin o x⟩)
      (LengthGrowth.distance_triangle (g u) q o x)
    rwa [ENNReal.toReal_add (hfin q o) (hfin o x)] at h
  rw [← mul_assoc, mul_assoc (Real.sqrt K * L)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.sqrt_nonneg _) hL)
  change 1 + d q x ≤ (1 + d q o) * (1 + d o x)
  nlinarith [mul_nonneg (hd q o) (hd o x)]

theorem rigidityOfHeat (hb : M.model.boundary M = ∅) (hg : IsFlow g (Iio 0))
    (hc : ∀ t < (0 : ℝ), completeMetric (g t)) (hr : BoundedStrips g)
    {q : M} (hi : identities g q f) (hv : Heat g f) :
    Heat g f ∧ (∀ t < (0 : ℝ), ∀ x, 0 < density (-t) (f t) x) ∧
    Joint (Iio 0) f ∧ bracket g f ∧ equation g f ∧ canonical g f := by
  have hf := smoothPotential hv
  have h := entropyBracket hb hg hi hv
  have he := shrinker hg hv h
  exact ⟨hv, positive f, hf, h, he,
    similarityOfGrowth hb hg hf he (driftGrowth hb hg hc hr hi hv)⟩

section Regularity
open Specs.IndexGeometry.GEO12.WeakHeat
omit [ConnectedSpace M]
set_option backward.isDefEq.respectTransparency false

def reversedDensity (a : M) (f : ℝ → M → ℝ) (z : Point M.dim) : ℝ :=
  density z.2 (f (-z.2)) ((extChartAt M.model a).symm z.1)

def reversedRegion (a : M) : Set (Point M.dim) :=
  (extChartAt M.model a).target ×ˢ Ioi (0 : ℝ)

theorem continuousReversed {q : M} (hi : identities g q f) (a : M) :
    ContinuousOn (reversedDensity a f) (reversedRegion a) := by
  obtain ⟨A,_,ha⟩ := hi
  let R := fun z : Point M.dim => ((fun _ : Fin 1 => -z.2),z.1)
  have hR : Continuous R := by unfold R; fun_prop
  have hf : ContinuousOn ((lift a f) ∘ R) (reversedRegion a) :=
    (ha a).1.continuousOn.comp hR.continuousOn
      (fun z hz => ⟨neg_neg_of_pos hz.2,hz.1⟩)
  have ht : ContinuousOn (fun z : Point M.dim => (4 * Real.pi * z.2) ^
      (-(M.dim : ℝ) / 2)) (reversedRegion a) := by
    apply (continuousOn_const.mul continuous_snd.continuousOn).rpow_const
    intro z hz
    have h : 0 < z.2 := hz.2
    exact Or.inl (mul_pos (show 0 < 4 * Real.pi by positivity) h).ne'
  exact ht.mul hf.neg.rexp

/-- Interior cylinders are in spatial-coordinate, reversed-time order.
The coefficient and weak equation checks are needed locally at every point. -/
def localWeak (f : ℝ → M → ℝ) : Prop :=
  ∀ a : M, ∀ t < (0 : ℝ), ∃ (Q : Cylinder M.dim) (P : Operator M.dim) (lam : ℝ),
    (extChartAt M.model a a, -t) ∈ interior Q.region ∧ Q.region ⊆ reversedRegion a ∧
    Parabolic Q P lam ∧ Weak Q P 0 (reversedDensity a f)

theorem smoothOfLocalWeak {q : M} (hi : identities g q f) (hw : localWeak f) :
    Joint (Iio 0) (fun t => density (-t) (f t)) := by
  rintro ⟨t,a⟩ ⟨ht,_⟩
  let E := extChartAt M.model a
  let Z := fun p : ℝ × M => (E p.2,-p.1)
  obtain ⟨Q,P,lam,hz,hsub,hp,hu⟩ := hw a t ht
  obtain ⟨v,hv,he⟩ := Support.WeakHeat.smoothRepresentative _ Q P lam hp _ _ hu
  have hcont := (continuousReversed hi a).mono hsub
  have heq := Measure.eqOn_of_ae_eq he hcont hv.continuousOn
    (Support.WeakHeat.dense_interior Q)
  have hs : ContDiffAt ℝ ∞ (reversedDensity a f) (Z (t,a)) :=
    (hv.congr heq).contDiffAt (mem_interior_iff_mem_nhds.mp hz)
  have hc : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ E a :=
    contMDiffAt_extChartAt' (mem_chart_source _ _)
  have hZ : ContMDiffAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Point M.dim) ∞ Z (t,a) :=
    (hc.comp (t,a) contMDiffAt_snd).prodMk_space contMDiffAt_fst.neg
  apply ContMDiffAt.contMDiffWithinAt
  apply (hs.contMDiffAt.comp (t,a) hZ).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := M.model) a).mem_nhds (mem_extChartAt_source a))] with p hp
  simp only [Function.comp_apply, Z, reversedDensity, E, neg_neg,
    (extChartAt M.model a).left_inv hp]
end Regularity

section Cutoffs
local instance (M : Manifold) : MeasurableSpace M := borel M

def cutoff (k : RiemannianMetric M) (q : M) (R : ℝ) (x : M) : ℝ :=
  max 0 (min 1 (2 - (distance k q x).toReal / R))

omit [ConnectedSpace M] in
lemma cutoffRange (k : RiemannianMetric M) (q : M) (R : ℝ) (x : M) :
    cutoff k q R x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma cutoffRegular (hb : M.model.boundary M = ∅) {k : RiemannianMetric M}
    (hc : completeMetric k) (q : M) {R : ℝ} (hr : 0 < R) :
    Continuous (cutoff k q R) ∧ HasCompactSupport (cutoff k q R) := by
  obtain ⟨_,hcont,hcomp⟩ := proper_distance _ hb hc
  have hd := hcont.comp (show Continuous (fun y : M => (q,y)) from continuous_const.prodMk continuous_id)
  dsimp only [Function.comp_def] at hd
  refine ⟨continuous_const.sup (continuous_const.inf (continuous_const.sub (hd.div_const R))),?_⟩
  apply HasCompactSupport.of_support_subset_isCompact (hcomp q (2 * R))
  intro x hx
  by_contra! h
  apply hx
  apply max_eq_left
  exact (min_le_right _ _).trans (sub_nonpos.mpr ((le_div_iff₀ hr).mpr (le_of_not_ge h)))

omit [ConnectedSpace M] in
lemma cutoffMassError {h : RiemannianMetric M} {q : M} {s A c R : ℝ} {l : M → ℝ}
    (V : Volume h) (he : gaussianBound V q s l A c) (hr : 0 < R)
    {χ : M → ℝ} (hχ : Continuous χ) (hval : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x, distance h q x < ENNReal.ofReal R → χ x = 1) :
    dist (massAt V (-s) l) (∫ x, χ x * density (-s) l x ∂V.measure.μ) ≤
      A * Real.exp (-c * R^2) := by
  letI : BorelSpace M := ⟨rfl⟩
  let v := density (-s) l
  let u := fun x => χ x * v x
  have hu : Integrable u V.measure.μ := he.1.bdd_mul (c := 1) hχ.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hval x).1]
      exact (hval x).2)
  have hp (x : M) : 0 ≤ v x := (he.2.1 x).1.le
  have hle (x : M) : u x ≤ v x := mul_le_of_le_one_left (hp x) (hval x).2
  let S := {x | ENNReal.ofReal R ≤ distance h q x}
  rw [Real.dist_eq, massAt, abs_of_nonneg (sub_nonneg.mpr (integral_mono hu he.1 hle)),
    ← integral_sub he.1 hu]
  have heq : ∫ x in S, (v - u) x ∂V.measure.μ = ∫ x, (v - u) x ∂V.measure.μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [u, hone x (lt_of_not_ge hx)]
  apply le_trans _ (he.2.2 R hr)
  change (∫ x, (v - u) x ∂V.measure.μ) ≤ ∫ x in S, v x ∂V.measure.μ
  rw [← heq]
  exact setIntegral_mono (he.1.sub hu).integrableOn he.1.integrableOn
    (fun x => sub_le_self _ (mul_nonneg (hval x).1 (hp x)))

theorem uniformCutoffMass (hb : M.model.boundary M = ∅) (hg : IsFlow g (Iio 0))
    (hc : ∀ t < (0 : ℝ), completeMetric (g t)) (hr : BoundedStrips g)
    (q : M) (U : ∀ t, Volume (g t)) {m a b : ℝ} (hab : a < b) (hb' : b < 0)
    (hm : ∀ s < (0 : ℝ), massAt (U s) (-s) (f s) = m)
    (he : ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ s ∈ Icc a b, gaussianBound (U s) q s (f s) A c) :
    ∃ K : ℝ, 1 ≤ K ∧ TendstoUniformlyOn
      (fun (R s : ℝ) => ∫ x, cutoff (g a) q (K*R) x * density (-s) (f s) x ∂(U s).measure.μ)
      (fun _ => m) atTop (Icc a b) := by
  obtain ⟨A,c,_,hc',hest⟩ := he
  obtain ⟨C,hC⟩ := hr a b hab hb'
  obtain ⟨K,hK,hcmp⟩ := metricBound hg hab hb' hC
  have hk := zero_lt_one.trans_le hK
  refine ⟨K,hK,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have hpow := (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).const_mul_atTop hc'
  have hd : Tendsto (fun R : ℝ => A * Real.exp (-c * R^2)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr hpow)).const_mul A
  filter_upwards [eventually_gt_atTop (0 : ℝ), hd.eventually (gt_mem_nhds hε)] with R hR hsmall
  intro s hs
  have hkr := mul_pos hk hR
  have hs' := hs.2.trans_lt hb'
  rw [← hm s hs']
  refine lt_of_le_of_lt (cutoffMassError (U s) (hest s hs) hR
    (cutoffRegular hb (hc a (hab.trans hb')) q hkr).1 (cutoffRange _ _ _) ?_) hsmall
  intro x hx
  have hfin := (proper_distance _ hb (hc s hs')).1 q x
  have hlt : (distance (g s) q x).toReal < R := by
    simpa [ENNReal.toReal_ofReal hR.le] using ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hx
  have hle := (LengthGrowth.distance_compare hK (hcmp a (left_mem_Icc.mpr hab.le) s hs)
    hfin).trans (mul_le_mul_of_nonneg_left hlt.le hk.le)
  have hr' := (div_le_one hkr).mpr hle
  unfold cutoff
  rw [min_eq_left (by linarith only [hr']), max_eq_right zero_le_one]

omit [ConnectedSpace M] in
/-- A flux bounded by the product of a linear gradient bound and an inverse
radius cutoff bound has an exponentially small integral on the annulus.
The outer radius B R and the inner radius R are in the current metric. -/
theorem annularFlux {k : RiemannianMetric M} (V : Volume k) {q : M}
    {s A c B C R : ℝ} {l : M → ℝ} (he : gaussianBound V q s l A c)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hR : 1 ≤ R)
    (F : M → ℝ) (hi : Integrable F V.measure.μ)
    (hs : ∀ x, distance k q x < ENNReal.ofReal R → F x = 0)
    (hb : ∀ᵐ x ∂V.measure.μ, F x ≠ 0 →
      (distance k q x).toReal ≤ B * R ∧
      |F x| ≤ C * ((1 + (distance k q x).toReal) / R) * density (-s) l x) :
    |∫ x, F x ∂V.measure.μ| ≤ C * (1 + B) * (A * Real.exp (-c * R^2)) := by
  let S := {x | ENNReal.ofReal R ≤ distance k q x}
  have hr := zero_lt_one.trans_le hR
  have hn : 0 ≤ C * (1 + B) := mul_nonneg hC (by linarith)
  have hz : (∫ x in S, F x ∂V.measure.μ) = ∫ x, F x ∂V.measure.μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hs x (lt_of_not_ge hx)
  rw [← hz, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (he.2.2 R hr) hn)
  rw [← integral_const_mul]
  apply integral_mono_ae hi.norm.integrableOn (he.1.const_mul _).integrableOn
  apply ae_restrict_of_ae
  filter_upwards [hb] with x hx
  have hv := (he.2.1 x).1.le
  by_cases h : F x = 0
  · rw [h, norm_zero]
    exact mul_nonneg hn hv
  rw [Real.norm_eq_abs]
  exact (hx h).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mpr (by linarith only [hR,(hx h).1])) hC) hv)
end Cutoffs

namespace ChartHeat
open Specs.IndexGeometry.GEO12.WeakHeat
variable {n : ℕ} {U : Set (Point n)} {Q : Cylinder n} {u : Scalar n}

local instance : (volume : Measure (Point n)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

lemma derivativeLp (ho : IsOpen U) (hu : LocallyLipschitzOn U u)
    {K : Set (Point n)} (hk : IsCompact K) (hs : K ⊆ U) (v : Point n) :
    MemLp (fun z => fderiv ℝ u z v) 2 (volume.restrict K) := by
  obtain ⟨T,hT,hKT,hTU⟩ := exists_compact_between hk ho hs
  obtain ⟨L,hL⟩ := (hu.mono hTU).exists_lipschitzOnWith_of_compact hT
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  apply MemLp.of_bound (measurable_fderiv_apply_const ℝ u v).aestronglyMeasurable
    ((L : ℝ) * ‖v‖)
  filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
  exact ((fderiv ℝ u z).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp (hKT hz)) hL) (norm_nonneg _))

lemma weakDerivative (ho : IsOpen U) (hu : LocallyLipschitzOn U u)
    {S : Set (Point n)} (hs : S ⊆ U) {φ : Scalar n} (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (ht : tsupport φ ⊆ S) (v : Point n) :
    (∫ z in S, (u z * fderiv ℝ φ z v + fderiv ℝ u z v * φ z)) = 0 := by
  have hsu := ht.trans hs
  obtain ⟨T,hT,hKT,hTU⟩ := exists_compact_between hk ho hsu
  obtain ⟨L,hL⟩ := (hu.mono hTU).exists_lipschitzOnWith_of_compact hT
  obtain ⟨w,hw,he⟩ := hL.extend_real
  obtain ⟨D,hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hk hφ (by simp)
  have H := hw.integral_lineDeriv_mul_eq (μ := volume) hD hk v
  have hwd : (fun z => lineDeriv ℝ w z v * φ z) =ᵐ[volume]
      (fun z => fderiv ℝ w z v * φ z) := by
    filter_upwards [hw.ae_differentiableAt (μ := volume)] with z hz
    rw [hz.lineDeriv_eq_fderiv]
  rw [integral_congr_ae hwd] at H
  simp_rw [(hφ.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
    map_neg, neg_mul, integral_neg] at H
  have hzero (x : Point n) (hx : x ∉ tsupport φ) :
      u x * fderiv ℝ φ x v + fderiv ℝ u x v * φ x = 0 := by
    simp [fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx]
  have h1 : Integrable (fun z => fderiv ℝ φ z v * w z) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).mul hw.continuous
    · apply HasCompactSupport.of_support_subset_isCompact hk
      intro z hz
      by_contra hn
      apply hz
      simp [fderiv_of_notMem_tsupport ℝ hn]
  have h2 : Integrable (fun z => fderiv ℝ w z v * φ z) := by
    apply (hφ.continuous.integrable_of_hasCompactSupport hk).bdd_mul
      (c := (L : ℝ) * ‖v‖) (measurable_fderiv_apply_const ℝ w v).aestronglyMeasurable
    exact Eventually.of_forall fun z => ((fderiv ℝ w z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hw) (norm_nonneg _))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => hzero x (fun h => hx (ht h)))]
  have eq : (fun z => u z * fderiv ℝ φ z v + fderiv ℝ u z v * φ z) =
      (fun z => fderiv ℝ φ z v * w z + fderiv ℝ w z v * φ z) := by
    funext z
    by_cases hz : z ∈ tsupport φ
    · have h : u =ᶠ[𝓝 z] w := he.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp (hKT hz))
      rw [h.fderiv_eq, h.eq_of_nhds, mul_comm]
    · simp [fderiv_of_notMem_tsupport ℝ hz, image_eq_zero_of_notMem_tsupport hz]
  rw [eq, integral_add h1 h2, H, add_neg_cancel]

abbrev Coeff (n : ℕ) := Point n → Matrix (Fin n) (Fin n) ℝ

def op (A : Coeff n) (J : Scalar n) : Operator n where
  A i j z := A z i j
  B j z := -J z * ∑ i, A z i j * dx i (fun p => (J p)⁻¹) z
  c z := J z * dt (fun p => (J p)⁻¹) z

def weighted (A : Coeff n) (J u ψ : Scalar n) (z : Point n) :=
  (u z * dt ψ z - ∑ i, ∑ j, A z i j * dx j u z * dx i ψ z) * J z

def Equality (U : Set (Point n)) (A : Coeff n) (J u : Scalar n) :=
  ∀ ψ : Scalar n, ContDiffOn ℝ ∞ ψ U → HasCompactSupport ψ → tsupport ψ ⊆ U →
    (∫ z in U, weighted A J u ψ z) = 0

variable {A : Coeff n} {J : Scalar n}

lemma weightedDiv (A : Coeff n) (u : Scalar n) {z : Point n}
    (hp : J z ≠ 0) (hd : DifferentiableAt ℝ J z)
    {φ : Scalar n} (hφ : DifferentiableAt ℝ φ z) :
    weighted A J u (fun w => φ w * (J w)⁻¹) z =
      u z * dt φ z - (∑ i, ∑ j, (op A J).A i j z * dx j u z * dx i φ z) +
      ((∑ i, (op A J).B i z * dx i u z) + (op A J).c z * u z + 0) * φ z := by
  let D : Scalar n := fun w => (J w)⁻¹
  have hD : DifferentiableAt ℝ D z := hd.inv hp
  have h (v : Point n) : fderiv ℝ (fun w => φ w * (J w)⁻¹) z v =
      φ z * fderiv ℝ D z v + (J z)⁻¹ * fderiv ℝ φ z v := by
    change fderiv ℝ (φ * D) z v = _
    rw [(hφ.hasFDerivAt.mul hD.hasFDerivAt).fderiv]
    rfl
  have hs : (∑ i, ∑ j, A z i j * dx j u z *
      dx i (fun w => φ w * (J w)⁻¹) z) * J z =
      (∑ i, ∑ j, A z i j * dx j u z * dx i φ z) -
      (∑ j, (op A J).B j z * dx j u z) * φ z := by
    simp only [op, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i => -J z * (A z i j * dx i (fun w => (J w)⁻¹) z) *
      dx j u z * φ z)]
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold dx
    rw [h]
    change _ = _ - -J z * (A z i j * fderiv ℝ D z _) * _ * _
    field_simp
    ring
  unfold weighted
  rw [sub_mul, hs]
  simp only [op, dt, h, D]
  field_simp
  ring

lemma weightedZero (A : Coeff n) (J u : Scalar n) {ψ : Scalar n}
    {z : Point n} (hz : z ∉ tsupport ψ) : weighted A J u ψ z = 0 := by
  simp [weighted, dt, dx, fderiv_of_notMem_tsupport ℝ hz]

lemma weakOfEquality (ho : IsOpen U) (hs : Q.region ⊆ U) (hu : LocallyLipschitzOn U u)
    (hj : ContDiffOn ℝ ∞ J U) (hp : ∀ z ∈ U, J z ≠ 0) (he : Equality U A J u) :
    Weak Q (op A J) 0 u := by
  refine ⟨contDiffOn_const, ?_, fun i => dx i u, fun i K hk hK =>
    derivativeLp ho hu hk (hK.trans hs) _, ?_⟩
  · intro K hk hK
    let : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
    have hc := hu.continuousOn.mono (hK.trans hs)
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
    exact MemLp.of_bound (hc.aestronglyMeasurable hk.measurableSet) C
      ((ae_restrict_mem hk.measurableSet).mono hC)
  intro φ hφ hk ht
  refine ⟨fun i => weakDerivative ho hu hs hφ hk (ht.trans interior_subset) _, ?_⟩
  let ψ := fun z => φ z * (J z)⁻¹
  have hsub : tsupport ψ ⊆ Q.region :=
    tsupport_mul_subset_left.trans (ht.trans interior_subset)
  have hψ := he ψ (hφ.contDiffOn.mul (hj.inv hp)) hk.mul_right (hsub.trans hs)
  have h0 (x) (hx : x ∉ Q.region) : weighted A J u ψ x = 0 :=
    weightedZero A J u (fun h => hx (hsub h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => h0 x (mt (@hs x) hx)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h0] at hψ
  refine Eq.trans (setIntegral_congr_fun (Q.isOpen.measurableSet.prod measurableSet_Ioc) ?_) hψ
  intro z hz
  exact (weightedDiv A u (hp z (hs hz))
    ((hj.contDiffAt (ho.mem_nhds (hs hz))).differentiableAt (by simp))
    (hφ.differentiable (by simp) z)).symm

lemma localElliptic {z : Point n} (ha : ∀ i j, ContinuousAt (fun p => A p i j) z)
    (hp : (A z).PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ p in 𝓝 z, ∀ ξ : Fin n → ℝ,
      lam * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, A p i j * ξ j * ξ i := by
  let S := Metric.sphere (0 : Fin n → ℝ) 1
  let L := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 z
  have h : ∀ᶠ w : (ℝ × Point n) × (Fin n → ℝ) in L ×ˢ 𝓝ˢ S,
      w.1.1 * (∑ i, w.2 i ^ 2) < ∑ i, ∑ j, A w.1.2 i j * w.2 j * w.2 i := by
    rw [(isCompact_sphere _ _).prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    intro v hv
    have hv' : v ≠ 0 := by rintro rfl; simp at hv
    have pos : 0 < ∑ i, ∑ j, A z i j * v j * v i := by
      simpa only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, mul_comm,
        mul_assoc, mul_left_comm] using hp.dotProduct_mulVec_pos hv'
    let F := L ×ˢ 𝓝 v
    have hvx (i : Fin n) : Tendsto (fun w => w.2 i) F (𝓝 (v i)) :=
      ((continuous_apply i).tendsto v).comp tendsto_snd
    have ht : Tendsto (fun w => w.1.1) F (𝓝 (0 : ℝ)) :=
      (tendsto_fst.mono_right nhdsWithin_le_nhds).comp tendsto_fst
    have hm (i j) : Tendsto (fun w => A w.1.2 i j) F (𝓝 (A z i j)) :=
      (ha i j).tendsto.comp (tendsto_snd.comp tendsto_fst)
    exact (ht.mul (tendsto_finsetSum _ fun i _ => (hvx i).pow 2)).eventually_lt
      (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        ((hm i j).mul (hvx j)).mul (hvx i)) (by rw [zero_mul]; exact pos)
  obtain ⟨lam,hpos,hp'⟩ := (eventually_mem_nhdsWithin.and h.curry.curry).exists
  refine ⟨lam,hpos,?_⟩
  filter_upwards [hp'] with p hq ξ
  by_cases hx : ξ = 0
  · simp [hx]
  have hv : ‖ξ‖⁻¹ • ξ ∈ S := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have he := (hq.self_of_nhdsSet _ hv).le
  apply le_of_mul_le_mul_left _ (show 0 < (‖ξ‖⁻¹)^2 by positivity)
  simpa only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum,Finset.sum_mul,pow_two,
    mul_comm, mul_assoc, mul_left_comm] using he

lemma smallCylinder {x : Fin n → ℝ} {r : ℝ} (hn : U ∈ 𝓝 (x,r)) :
    ∃ Q : Cylinder n, (x,r) ∈ interior Q.region ∧ Q.region ⊆ U := by
  rw [nhds_prod_eq] at hn
  obtain ⟨S,hS,I,hI,hsub⟩ := mem_prod_iff.mp hn
  obtain ⟨a,b,_,hh,hab⟩ := exists_Icc_mem_subset_of_mem_nhds hI
  have hr : r ∈ Ioo a b := by rw [← interior_Icc]; exact mem_interior_iff_mem_nhds.mpr hh
  let Q : Cylinder n := ⟨interior S, isOpen_interior, a, b, hr.1.trans hr.2⟩
  refine ⟨Q, ?_, (Set.prod_mono interior_subset (Ioc_subset_Icc_self.trans hab)).trans hsub⟩
  rw [Cylinder.region,interior_prod_eq,Q.isOpen.interior_eq,interior_Ioc]
  exact ⟨mem_interior_iff_mem_nhds.mpr hS,hr⟩

theorem cylinderOfEquality (ho : IsOpen U) (hu : LocallyLipschitzOn U u)
    (hj : ContDiffOn ℝ ∞ J U) (hp : ∀ z ∈ U, J z ≠ 0)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) U)
    (hpd : ∀ z ∈ U, (A z).PosDef) (he : Equality U A J u) (z : Point n) (hz : z ∈ U) :
    ∃ (Q : Cylinder n) (P : Operator n) (lam : ℝ), z ∈ interior Q.region ∧ Q.region ⊆ U ∧
      Parabolic Q P lam ∧ Weak Q P 0 u := by
  obtain ⟨lam,hl,h⟩ := localElliptic (fun i j => (ha i j).continuousOn.continuousAt
    (ho.mem_nhds hz)) (hpd _ hz)
  obtain ⟨Q,hzQ,hQ⟩ := smallCylinder (x := z.1) (r := z.2)
    (inter_mem (ho.mem_nhds hz) h)
  have hsub : Q.region ⊆ U := hQ.trans inter_subset_left
  have hi : ContDiffOn ℝ ∞ (fun w => (J w)⁻¹) U := hj.inv hp
  have hd (v : Point n) : ContDiffOn ℝ ∞ (fun w => fderiv ℝ (fun p => (J p)⁻¹) w v) U :=
    (hi.fderiv_of_isOpen ho (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply contDiffOn_const
  refine ⟨Q,op A J,lam,hzQ,hsub,⟨hl,fun i j => (ha i j).mono hsub,?_,
    (hj.mul (hd (0,1))).mono hsub,fun _ h => (hQ h).2⟩,
    weakOfEquality ho hsub hu hj hp he⟩
  intro j
  exact (hj.neg.mul (ContDiffOn.sum fun i _ => (ha i j).mul (hd (Pi.single i 1,0)))).mono hsub


lemma supportedIntegrable {p φ : Scalar n} (ho : IsOpen U) (hp : ContinuousOn p U)
    (hk : HasCompactSupport φ) (ht : tsupport φ ⊆ U)
    (he : ∀ z ∉ tsupport φ, p z = 0) : Integrable p := by
  apply Continuous.integrable_of_hasCompactSupport
  · apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ tsupport φ
    · exact hp.continuousAt (ho.mem_nhds (ht hz))
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (((isClosed_tsupport φ).isOpen_compl.eventually_mem hz).mono fun w hw => (he w hw).symm)
  · exact HasCompactSupport.of_support_subset_isCompact hk
      (fun z hz => by_contra fun h => hz (he z h))

lemma directionSmooth (ho : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (v : Point n) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ u z v) U :=
  (hu.fderiv_of_isOpen ho (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply contDiffOn_const

def flux (A : Coeff n) (J u : Scalar n) (i : Fin n) : Scalar n :=
  fun z => J z * ∑ j, A z i j * dx j u z

def parts (p φ : Scalar n) (v : Point n) : Scalar n :=
  fun z => p z * fderiv ℝ φ z v + fderiv ℝ p z v * φ z

lemma partsIntegral (ho : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    {φ : Scalar n} (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (ht : tsupport φ ⊆ U) (v : Point n) :
    Integrable (parts u φ v) ∧ (∫ z, parts u φ v z) = 0 := by
  have he : ∀ z ∉ tsupport φ, parts u φ v z = 0 := by
    intro z hz
    simp [parts, fderiv_of_notMem_tsupport ℝ hz, image_eq_zero_of_notMem_tsupport hz]
  refine ⟨supportedIntegrable ho ?_ hk ht he, ?_⟩
  · exact (hu.continuousOn.mul (directionSmooth ho hφ.contDiffOn v).continuousOn).add
      ((directionSmooth ho hu v).continuousOn.mul hφ.continuous.continuousOn)
  · have hl : LocallyLipschitzOn U u := by
      intro z hz
      obtain ⟨L,S,hS,hL⟩ := ((hu.contDiffAt (ho.mem_nhds hz)).of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).exists_lipschitzOnWith
      exact ⟨L,S,mem_nhdsWithin_of_mem_nhds hS,hL⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := U) (fun z hz => he z (fun h => hz (ht h)))]
    exact weakDerivative ho hl (Subset.rfl) hφ hk ht v

theorem classical (ho : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (hj : ContDiffOn ℝ ∞ J U) (ha : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) U)
    (he : Equality U A J u) {z : Point n} (hz : z ∈ U) :
    dt (u * J) z = ∑ i, dx i (flux A J u i) z := by
  let D := fun w => dt (u * J) w - ∑ i, dx i (flux A J u i) w
  have hf (i) : ContDiffOn ℝ ∞ (flux A J u i) U :=
    hj.mul (ContDiffOn.sum fun j _ => (ha i j).mul (directionSmooth ho hu _))
  have hc : ContinuousOn D U :=
    ((directionSmooth ho (hu.mul hj) (0,1)).sub
      (ContDiffOn.sum fun i _ => directionSmooth ho (hf i) (Pi.single i 1,0))).continuousOn
  suffices h : D =ᵐ[volume.restrict U] (fun _ => 0) from
    sub_eq_zero.mp (Measure.eqOn_open_of_ae_eq h ho hc continuousOn_const hz)
  change ∀ᵐ w ∂volume.restrict U, D w = 0
  rw [ae_restrict_iff' ho.measurableSet]
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hc.locallyIntegrableOn ho.measurableSet)
  intro φ hφ hk ht
  have h1 := partsIntegral ho (hu.mul hj) hφ hk ht (0,1)
  have h2 (i : Fin n) := partsIntegral ho (hf i) hφ hk ht (Pi.single i 1,0)
  have h3 : Integrable (fun w => φ w • D w) :=
    supportedIntegrable ho (hφ.continuous.continuousOn.smul hc) hk ht
      (fun w hw => by simp [image_eq_zero_of_notMem_tsupport hw])
  have eq : weighted A J u φ = fun w => parts (u * J) φ (0,1) w -
      (∑ i, parts (flux A J u i) φ (Pi.single i 1,0) w) - φ w • D w := by
    funext w
    simp only [weighted, D, parts, dt, dx, Pi.mul_apply, smul_eq_mul, sub_mul, mul_sub,
      Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
    have aux : (∑ i, ∑ j, A w i j * fderiv ℝ u w (Pi.single j 1,0) *
        fderiv ℝ φ w (Pi.single i 1,0) * J w) =
        ∑ i, flux A J u i w * fderiv ℝ φ w (Pi.single i 1,0) := by
      simp only [flux, dx, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intros
      ring
    rw [aux, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have h := he φ hφ.contDiffOn hk ht
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun w hw => weightedZero A J u (fun h => hw (ht h))), eq] at h
  dsimp only at h
  erw [
    integral_sub (h1.1.sub' (integrable_finsetSum Finset.univ fun i _ => (h2 i).1)) h3,
    integral_sub h1.1 (integrable_finsetSum Finset.univ fun i _ => (h2 i).1),
    integral_finsetSum _ (fun i _ => (h2 i).1), h1.2] at h
  simpa only [fun i => (h2 i).2, Finset.sum_const_zero, sub_zero, zero_sub, neg_eq_zero] using h

omit [ConnectedSpace M]
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.Elementwise
open private Geo0702.OrthogonalGroup.smooth_matrix_inv Geo0702.OrthogonalGroup.smooth_matrix_det from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.OrthogonalGroup

def reverse (n : ℕ) (z : Point n) : Terminal.Z n := (fun _ => -z.2, z.1)

def matrix (g : ℝ → RiemannianMetric M) (a : M) : Coeff M.dim :=
  field g a ∘ reverse M.dim

def jac (g : ℝ → RiemannianMetric M) (a : M) (z : Point M.dim) : ℝ :=
  Real.sqrt (matrix g a z).det

def inverseMatrix (g : ℝ → RiemannianMetric M) (a : M) : Coeff M.dim :=
  fun z => (matrix g a z)⁻¹

lemma regionOpen (hb : M.model.boundary M = ∅) (a : M) : IsOpen (reversedRegion a) :=
  (ReducedChartMajorant.openTarget hb a).prod isOpen_Ioi

lemma matrixPositive (g : ℝ → RiemannianMetric M) (a : M)
    {z : Point M.dim} (hz : z ∈ reversedRegion a) :
    (matrix g a z).PosDef :=
  OrdinaryChartCalculus.positive (g (-z.2)) ((extChartAt M.model a).map_target hz.1)

lemma matrixSmooth (hb : M.model.boundary M = ∅) (hg : IsFlow g (Iio 0)) (a : M)
    {z : Point M.dim} (hz : z ∈ reversedRegion a) :
    ContDiffAt ℝ ∞ (matrix g a) z := by
  let E := extChartAt M.model a
  let R := fun p : Point M.dim => (-p.2,E.symm p.1)
  have hs : ContMDiffAt 𝓘(ℝ, Model M) M.model ∞ E.symm z.1 :=
    (contMDiffOn_extChartAt_symm a).contMDiffAt ((ReducedChartMajorant.openTarget hb a).mem_nhds hz.1)
  have hr : ContMDiffAt 𝓘(ℝ, Point M.dim) (𝓘(ℝ, ℝ).prod M.model) ∞ R z :=
    contDiffAt_snd.neg.contMDiffAt.prodMk (hs.comp z contDiffAt_fst.contMDiffAt)
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  have h := hg.1 _ (isOpen_extChartAt_source a) (coordField a i) (coordField a j)
    (Transport.Native.extend_smooth a _) (Transport.Native.extend_smooth a _)
  have hn : Iio (0 : ℝ) ×ˢ E.source ∈ 𝓝 (R z) :=
    prod_mem_nhds (Iio_mem_nhds (neg_neg_of_pos hz.2))
      ((isOpen_extChartAt_source a).mem_nhds (E.map_target hz.1))
  exact contMDiffAt_iff_contDiffAt.mp ((h.contMDiffAt hn).comp z hr)

lemma jacSmooth (hb : M.model.boundary M = ∅) (hg : IsFlow g (Iio 0)) (a : M) :
    ContDiffOn ℝ ∞ (jac g a) (reversedRegion a) :=
  fun _ hz => ((Geo0702.OrthogonalGroup.smooth_matrix_det
    (matrixSmooth hb hg a hz)).sqrt (matrixPositive g a hz).det_pos.ne').contDiffWithinAt

lemma invSmooth (hb : M.model.boundary M = ∅) (hg : IsFlow g (Iio 0)) (a : M)
    (i j : Fin M.dim) :
    ContDiffOn ℝ ∞ (fun z => inverseMatrix g a z i j) (reversedRegion a) := by
  intro z hz
  have h := Geo0702.OrthogonalGroup.smooth_matrix_inv
    (matrixSmooth hb hg a hz) (matrixPositive g a hz).det_pos.ne'
  exact (contDiffAt_pi.mp (contDiffAt_pi.mp h i) j).contDiffWithinAt

lemma reversedLip (hb : M.model.boundary M = ∅) {q : M} (hi : identities g q f) (a : M) :
    LocallyLipschitzOn (reversedRegion a) (reversedDensity a f) := by
  obtain ⟨_,_,hh⟩ := hi
  let V := {z : Terminal.Z M.dim | z.1 0 < 0 ∧ z.2 ∈ (extChartAt M.model a).target}
  have ho : IsOpen V :=
    (isOpen_lt ((continuous_apply _).comp continuous_fst) continuous_const).inter
      ((ReducedChartMajorant.openTarget hb a).preimage continuous_snd)
  have hl : LocallyLipschitzOn (reversedRegion a) ((lift a f) ∘ reverse M.dim) := by
    intro z hz
    have hmem : reverse M.dim z ∈ V := ⟨neg_neg_of_pos hz.2,hz.1⟩
    obtain ⟨K,W,hw,hw'⟩ := (hh a).1 hmem
    rw [ho.nhdsWithin_eq hmem] at hw
    have hR : ContDiff ℝ 1 (reverse M.dim) := by unfold reverse; fun_prop
    obtain ⟨L,S,hS,hS'⟩ := hR.contDiffAt.exists_lipschitzOnWith (x := z)
    exact ⟨_,_,mem_nhdsWithin_of_mem_nhds
      (inter_mem (hR.continuous.continuousAt.preimage_mem_nhds hw) hS),
      hw'.comp (hS'.mono inter_subset_right) (fun _ h => h.1)⟩
  let D := fun z : Point M.dim => (4 * Real.pi * z.2) ^ (-(M.dim : ℝ) / 2)
  have hd : LocallyLipschitzOn (reversedRegion a) D := by
    intro z hz
    have hc : ContDiffAt ℝ 1 D z :=
      (contDiffAt_const.mul contDiffAt_snd).rpow_const_of_ne
        (mul_pos (show 0 < 4 * Real.pi by positivity) (show 0 < z.2 from hz.2)).ne'
    obtain ⟨K,W,hw,hK⟩ := hc.exists_lipschitzOnWith
    exact ⟨K,W,mem_nhdsWithin_of_mem_nhds hw,hK⟩
  have hm : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 * p.2) := contDiff_fst.mul contDiff_snd
  have he : ContDiff ℝ 1 (fun s : ℝ => Real.exp (-s)) := contDiff_id.neg.exp
  exact locallyLipschitzOn_iff_restrict.mpr
    (hm.locallyLipschitz.comp (hd.restrict.prodMk (he.locallyLipschitz.comp hl.restrict)))

def chartEquality (g : ℝ → RiemannianMetric M) (f : ℝ → M → ℝ) :=
  ∀ a, Equality (reversedRegion a) (inverseMatrix g a) (jac g a) (reversedDensity a f)

theorem localWeakOfEquality (hb : M.model.boundary M = ∅) (hg : IsFlow g (Iio 0))
    {q : M} (hi : identities g q f) (he : chartEquality g f) : localWeak f := by
  intro a t ht
  exact cylinderOfEquality (regionOpen hb a) (reversedLip hb hi a) (jacSmooth hb hg a)
    (fun _ hz => (Real.sqrt_pos.mpr (matrixPositive g a hz).det_pos).ne')
    (invSmooth hb hg a) (fun _ hz => (matrixPositive g a hz).inv) (he a) _
    ⟨(extChartAt M.model a).map_source (mem_extChartAt_source a),neg_pos.mpr ht⟩

lemma reversedSmooth (hb : M.model.boundary M = ∅)
    (hu : Joint (Iio 0) (fun t => density (-t) (f t))) (a : M) :
    ContDiffOn ℝ ∞ (reversedDensity a f) (reversedRegion a) := by
  intro z hz
  let E := extChartAt M.model a
  let R := fun p : Point M.dim => (-p.2,E.symm p.1)
  have hs : ContMDiffAt 𝓘(ℝ, Model M) M.model ∞ E.symm z.1 :=
    (contMDiffOn_extChartAt_symm a).contMDiffAt ((ReducedChartMajorant.openTarget hb a).mem_nhds hz.1)
  have hr : ContMDiffAt 𝓘(ℝ, Point M.dim) (𝓘(ℝ, ℝ).prod M.model) ∞ R z :=
    contDiffAt_snd.neg.contMDiffAt.prodMk (hs.comp z contDiffAt_fst.contMDiffAt)
  have hn : Iio (0 : ℝ) ×ˢ (univ : Set M) ∈ 𝓝 (R z) :=
    prod_mem_nhds (Iio_mem_nhds (neg_neg_of_pos hz.2)) univ_mem
  unfold reversedDensity
  simpa only [Function.comp_def, R, E, neg_neg, reversedDensity] using
    (contMDiffAt_iff_contDiffAt.mp ((hu.contMDiffAt hn).comp z hr)).contDiffWithinAt

def center (x : M) (t : ℝ) : Point M.dim := (extChartAt M.model x x, -t)

lemma centerMem (x : M) {t : ℝ} (ht : t < 0) : center x t ∈ reversedRegion x :=
  ⟨(extChartAt M.model x).map_source (mem_extChartAt_source x),neg_pos.mpr ht⟩

lemma jacCenter (x : M) (t : ℝ) :
    jac g x (center x t) = volumeDensity (g t) x (basis x) := by
  change Real.sqrt (matrixAt (g (- -t)) x ((extChartAt M.model x).symm (extChartAt M.model x x))).det = _
  rw [neg_neg, (extChartAt M.model x).left_inv (mem_extChartAt_source x)]
  simp only [matrixAt,coordField,Transport.Native.extend_self,volumeDensity,gram]

lemma heatRate (hb : M.model.boundary M = ∅) (hg : IsFlow g (Iio 0))
    (hu : Joint (Iio 0) (fun t => density (-t) (f t))) (x : M) {t : ℝ} (ht : t < 0)
    (h : dt (reversedDensity x f * jac g x) (center x t) =
      jac g x (center x t) * laplacian (g t) (density (-t) (f t)) x) :
    HasDerivWithinAt (fun s => density (-s) (f s) x)
      (-laplacian (g t) (density (-t) (f t)) x + scalar (g t) x * density (-t) (f t) x)
      (Iio 0) t := by
  let p := reversedDensity x f * jac g x
  have hd : DifferentiableAt ℝ p (center x t) :=
    (((reversedSmooth hb hu x).mul (jacSmooth hb hg x)).contDiffAt
      ((regionOpen hb x).mem_nhds (centerMem x ht))).differentiableAt (by simp)
  have hc : HasDerivAt (center x) (0,-1) t :=
    (hasDerivAt_const t (extChartAt M.model x x)).prodMk (hasDerivAt_id' t).neg
  have H := hd.hasFDerivAt.comp_hasDerivAt t hc
  rw [show ((0,-1) : Point M.dim) = -(0,1) by simp, map_neg] at H
  have hv (s : ℝ) (hs : s < 0) : jac g x (center x s) ≠ 0 :=
    (Real.sqrt_pos.mpr (matrixPositive g x (centerMem x hs)).det_pos).ne'
  have HJ := MetricVariation.volumeFlow x hg (show t ∈ Iio (0:ℝ) from ht) (basis x)
  simp_rw [← jacCenter] at HJ
  have Hq := H.hasDerivWithinAt.div HJ (hv t ht)
  have he (s : ℝ) (hs : s < 0) :
      density (-s) (f s) x = (p ∘ center x) s / jac g x (center x s) := by
    have hx : reversedDensity x f (center x s) = density (-s) (f s) x := by
      unfold reversedDensity center
      dsimp only
      rw [neg_neg,(extChartAt M.model x).left_inv (mem_extChartAt_source x)]
    simp only [Function.comp_apply,p,Pi.mul_apply,hx,mul_div_cancel_right₀ _ (hv s hs)]
  have H' := Hq.congr_of_eventuallyEq (f₁ := fun s => density (-s) (f s) x)
    (Eventually.mono self_mem_nhdsWithin fun s hs => he s hs) (he t ht)
  convert H' using 1
  have hx : reversedDensity x f (center x t) = density (-t) (f t) x := by
    simp only [reversedDensity, center, neg_neg]
    rw [(extChartAt M.model x).left_inv (mem_extChartAt_source x)]
  simp only [p, Function.comp_apply,Pi.mul_apply,hx]
  unfold dt at h
  rw [h]
  have := hv t ht
  field_simp
  ring

open Transport.Native
def connectionTrace (k : RiemannianMetric M) (x : M) (i : Fin M.dim) :=
  ∑ j, coframe x j x (leviCivita k (coordField x j) x (basis x i))

lemma divergenceComponents (k : RiemannianMetric M) (x : M) {X : TangentField M}
    (hX : VectorFieldOn M (extChartAt M.model x).source X) :
    divergence k X x = ∑ i, (d (fun y => coframe x i y (X y)) x (basis x i) +
      connectionTrace k x i * coframe x i x (X x)) := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  let L := leviLinear k (diff_of_smooth ho hx hX)
  change traceMetric k x (fun u v => k.g x (L u) v) = _
  rw [trace_chart k hx L]
  have he (i : Fin M.dim) :
      coframe x i x (L (coordField x i x)) =
        d (fun y => coframe x i y (X y)) x (basis x i) +
          ∑ j, coframe x i x (leviCivita k (coordField x i) x (basis x j)) *
            coframe x j x (X x) := by
    have h := covectorD_eval k ho hx (coframe_smooth i) (extend_smooth x (basis x i)) hX
    unfold dualD nabla at h
    simp only [extend_self] at h
    have ha : covectorD k (Geometry.extend x (basis x i)) (coframe x i) x (X x) =
        -∑ j, coframe x i x (leviCivita k (coordField x i) x (basis x j)) *
          coframe x j x (X x) := by
      conv_lhs => rw [← coframe_span hx (X x)]
      simp only [map_sum, map_smul, smul_eq_mul,coordField,extend_self, covectorD_coframe,
        mul_neg, Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm,coordinate_symmetry k x (basis x i) (basis x j)]
    rw [ha] at h
    simp only [coordField,extend_self]
    change coframe x i x (leviCivita k X x (basis x i)) = _
    unfold coordField at h
    exact eq_add_of_sub_eq' (by linarith only [h])
  simp_rw [he,connectionTrace,Finset.sum_mul]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_comm (f := fun i j =>
    coframe x i x (leviCivita k (coordField x i) x (basis x j)) * coframe x j x (X x))]

def step (y : Model M) (i : Fin M.dim) (s : ℝ) := y + s • SupportDistribution.e i

lemma stepRate (y : Model M) (i : Fin M.dim) :
    HasDerivAt (step (M := M) y i) (SupportDistribution.e i) 0 := by
  simpa only [step,id_eq,one_smul,zero_add] using!
    (hasDerivAt_const (0:ℝ) y).add ((hasDerivAt_id' (0:ℝ)).smul_const (SupportDistribution.e i))

lemma dxRate {p : Scalar M.dim} {y : Model M} {r : ℝ}
    (hd : DifferentiableAt ℝ p (y,r)) (i : Fin M.dim) :
    HasDerivAt (fun s => p (step (M := M) y i s,r)) (dx i p (y,r)) 0 := by
  have h := (stepRate (M := M) y i).prodMk (hasDerivAt_const (0:ℝ) r)
  have hh : DifferentiableAt ℝ p (step (M := M) y i 0,r) := by simpa [step] using hd
  simpa only [step,zero_smul,add_zero,Function.comp_apply, Function.comp_def] using!
    hh.hasFDerivAt.comp_hasDerivAt 0 h

lemma pullRate (hb : M.model.boundary M = ∅) {a : M} {y : Model M}
    (hy : y ∈ (extChartAt M.model a).target) {F : M → ℝ}
    (hf : MDifferentiableAt M.model 𝓘(ℝ, ℝ) F ((extChartAt M.model a).symm y))
    (i : Fin M.dim) :
    let E := extChartAt M.model a
    HasDerivAt (fun s => F (E.symm (step (M := M) y i s)))
      (d F (E.symm y) (coordField a i (E.symm y))) 0 := by
  intro E
  have hn := (ReducedChartMajorant.openTarget hb a).mem_nhds hy
  have hs : ContMDiffAt 𝓘(ℝ, Model M) M.model ∞ E.symm y :=
    (contMDiffOn_extChartAt_symm a).contMDiffAt hn
  have hL := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hy
  rw [mfderivWithin_of_mem_nhds (mem_of_superset hn (extChartAt_target_subset_range a))] at hL
  have hd := mfderiv_comp y hf (hs.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  have he : coordField a i (E.symm y) = mfderiv 𝓘(ℝ, Model M) M.model E.symm y
      (SupportDistribution.e i) := by
    apply (isInvertible_mfderiv_extChartAt (E.map_target hy)).inverse_apply_eq.mpr
    rw [coord_basis, Pi.basisFun_apply]
    exact (DFunLike.congr_fun hL (SupportDistribution.e i)).symm
  have h : DifferentiableAt ℝ (F ∘ E.symm) (step (M := M) y i 0) := by
    simp only [step,zero_smul,add_zero]
    exact mdifferentiableAt_iff_differentiableAt.mp (hf.comp y (hs.mdifferentiableAt (by simp)))
  have H := h.hasFDerivAt.comp_hasDerivAt 0 (stepRate (M := M) y i)
  simp only [step,zero_smul,add_zero] at H
  rw [he]
  have eq : fderiv ℝ (F ∘ E.symm) y (SupportDistribution.e i) = d F (E.symm y) (mfderiv 𝓘(ℝ, Model M) M.model E.symm y (SupportDistribution.e i)) := DFunLike.congr_fun hd (SupportDistribution.e i)
  rw [eq] at H
  exact H


def changeMatrix (k : RiemannianMetric M) (x : M) (i : Fin M.dim) :=
  Matrix.of fun j l => d (fun y => matrixAt k x y j l) x (basis x i)

lemma traceChange (k : RiemannianMetric M) (x : M) (i : Fin M.dim) :
    ((matrixAt k x x)⁻¹ * changeMatrix k x i).trace = 2 * connectionTrace k x i := by
  have hx := mem_extChartAt_source (I := M.model) x
  have hs : ((matrixAt k x x)⁻¹).IsSymm :=
    Matrix.IsSymm.inv (show (matrixAt k x x).IsSymm from Matrix.ext fun _ _ => k.symm _ _ _)
  have he (j l) : changeMatrix k x i l j =
      k.g x (basis x j) (leviCivita k (coordField x l) x (basis x i)) +
      k.g x (basis x l) (leviCivita k (coordField x j) x (basis x i)) := by
    rw [← k.symm x (leviCivita k (coordField x l) x (basis x i)) (basis x j)]
    exact compatible_coord k x (basis x i) l j
  have hb (j) : coordField x j x = basis x j := extend_self _ _
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,he,mul_add,Finset.sum_add_distrib,
    connectionTrace, coframe_inverse k hx,hb,two_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  rw [hs.apply]

lemma centerPull (hb : M.model.boundary M = ∅) (x : M) {F : M → ℝ}
    (hf : ScalarOn M (extChartAt M.model x).source F) (i : Fin M.dim) :
    let E := extChartAt M.model x
    HasDerivAt (fun s => F (E.symm (step (M := M) (E x) i s))) (d F x (basis x i)) 0 := by
  intro E
  have hx : x ∈ E.source := mem_extChartAt_source x
  have h := pullRate hb (E.map_source hx) ((hf.contMDiffAt
    ((isOpen_extChartAt_source x).mem_nhds (E.map_target (E.map_source hx)))).mdifferentiableAt
      (by simp)) i
  dsimp only at h
  rw [E.left_inv hx] at h
  exact (show coordField x i x = basis x i from extend_self x _ ) ▸ h

lemma jacRate (hb : M.model.boundary M = ∅) (g : ℝ → RiemannianMetric M)
    (x : M) (t : ℝ) (i : Fin M.dim) :
    HasDerivAt (fun s => jac g x (step (M := M) (extChartAt M.model x x) i s,-t))
      (jac g x (center x t) * connectionTrace (g t) x i) 0 := by
  let E := extChartAt M.model x
  let k := g t
  let A := fun s => matrixAt k x (E.symm (step (M := M) (E x) i s))
  have hA : A 0 = matrixAt k x x := by
    simp only [A,step,zero_smul,add_zero]
    rw [E.left_inv (mem_extChartAt_source x)]
  have hp : 0 < (A 0).det := hA.symm ▸
    (OrdinaryChartCalculus.positive k (mem_extChartAt_source x)).det_pos
  have ha (j l) : HasDerivWithinAt (fun s => A s j l) (changeMatrix k x i j l) univ 0 :=
    (centerPull hb x (F := fun y => matrixAt k x y j l)
      (k.smooth _ (isOpen_extChartAt_source x) _ _ (extend_smooth x _) (extend_smooth x _))
      i).hasDerivWithinAt
  have hr := ((detRate (matrixRate (A := A) (H := changeMatrix k x i) ha)
    (isUnit_iff_ne_zero.mpr hp.ne')).sqrt hp.ne').hasDerivAt univ_mem
  have ht : ((A 0)⁻¹ * changeMatrix k x i).trace = 2 * connectionTrace k x i := by
    rw [hA,traceChange]
  have hJ (s : ℝ) : jac g x (step (M := M) (E x) i s,-t) = Real.sqrt (A s).det := by
    change Real.sqrt (matrixAt (g (- -t)) x (E.symm (step (M := M) (E x) i s))).det = _
    rw [neg_neg]
  have hz := hJ 0
  simp only [step,zero_smul,add_zero] at hz
  change HasDerivAt (fun s => jac g x (step (M := M) (E x) i s,-t)) _ _
  simp_rw [hJ]
  rw [show jac g x (center x t) = _ from hz]
  rw [ht] at hr
  convert hr using 1
  symm
  apply (div_eq_iff (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hp).ne')).mpr
  change _ = _ * connectionTrace k x i * _
  linear_combination -2 * connectionTrace k x i * Real.sq_sqrt hp.le


lemma fluxValue (hb : M.model.boundary M = ∅) (g : ℝ → RiemannianMetric M)
    (hu : Joint (Iio 0) (fun t => density (-t) (f t))) (x : M) {t : ℝ} (ht : t < 0)
    (i : Fin M.dim) {y : Model M} (hy : y ∈ (extChartAt M.model x).target) :
    let w := (extChartAt M.model x).symm y
    flux (inverseMatrix g x) (jac g x) (reversedDensity x f) i (y,-t) =
      jac g x (y,-t) * coframe x i w (gradient (g t) (density (-t) (f t)) w) := by
  intro w
  let V := density (-t) (f t)
  have hv : Sm V := HeatIdentity.slice hu (show t ∈ Iio (0:ℝ) from ht)
  have hD := ((reversedSmooth hb hu x).contDiffAt ((regionOpen hb x).mem_nhds
    (show (y,-t) ∈ reversedRegion x from ⟨hy,neg_pos.mpr ht⟩))).differentiableAt (by simp)
  have he (j : Fin M.dim) : dx j (reversedDensity x f) (y,-t) = d V w (coordField x j w) := by
    have h := dxRate (M := M) hD j
    simp only [reversedDensity,neg_neg] at h
    exact h.unique (pullRate hb hy (HeatIdentity.diff w hv) j)
  rw [coframe_inverse (g t) ((extChartAt M.model x).map_target hy)]
  have hm : inverseMatrix g x (y,-t) = (matrixAt (g t) x w)⁻¹ := by
    change (matrixAt (g (- -t)) x w)⁻¹ = _
    rw [neg_neg]
  simp only [flux,hm,he,OrdinaryChartCalculus.dual,V,w]

lemma fluxSum (hb : M.model.boundary M = ∅) (hg : IsFlow g (Iio 0))
    (hu : Joint (Iio 0) (fun t => density (-t) (f t))) (x : M) {t : ℝ} (ht : t < 0) :
    (∑ i, dx i (flux (inverseMatrix g x) (jac g x) (reversedDensity x f) i) (center x t)) =
      jac g x (center x t) * laplacian (g t) (density (-t) (f t)) x := by
  let E := extChartAt M.model x
  let X := gradient (g t) (density (-t) (f t))
  have hv := HeatIdentity.slice hu (show t ∈ Iio (0:ℝ) from ht)
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx : x ∈ E.source := mem_extChartAt_source x
  have hX : VectorFieldOn M E.source X := grad_smooth _ ho (hv.mono (subset_univ _))
  rw [laplacian,divergenceComponents (g t) x hX, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : ScalarOn M E.source (fun y => coframe x i y (X y)) :=
    coframe_smooth i _ ho (Subset.refl _) X hX
  have h := (jacRate hb g x t i).mul (centerPull hb x hs i)
  have hf : ContDiffOn ℝ ∞ (flux (inverseMatrix g x) (jac g x) (reversedDensity x f) i)
      (reversedRegion x) :=
    (jacSmooth hb hg x).mul (ContDiffOn.sum fun j _ => (invSmooth hb hg x i j).mul
      (directionSmooth (regionOpen hb x) (reversedSmooth hb hu x) _))
  have hd := (hf.contDiffAt ((regionOpen hb x).mem_nhds (centerMem x ht))).differentiableAt (by simp)
  have hz : E.symm (step (M := M) (E x) i 0) = x := by
    simp only [step,zero_smul,add_zero]
    exact E.left_inv hx
  have hc := congrArg (fun y => coframe x i y (X y)) hz
  have H := dxRate (M := M) (y := E x) (r := -t) hd i
  have hn : ∀ᶠ s in 𝓝 (0:ℝ), step (M := M) (E x) i s ∈ E.target :=
    (stepRate (M := M) (E x) i).continuousAt.eventually
      ((ReducedChartMajorant.openTarget hb x).eventually_mem (by simp only [step,zero_smul,add_zero]; exact E.map_source hx))
  have HH := H.unique (h.congr_of_eventuallyEq
    (hn.mono fun s hs' => fluxValue hb g hu x ht i hs'))
  rw [hc] at HH
  simp only [step,zero_smul,add_zero] at HH
  refine HH.trans ?_
  dsimp only [center,E]
  ring

theorem heatOfEquality (hb : M.model.boundary M = ∅) (hg : IsFlow g (Iio 0))
    {q : M} (hi : identities g q f) (he : chartEquality g f) : Heat g f := by
  have hu := smoothOfLocalWeak hi (localWeakOfEquality hb hg hi he)
  refine ⟨hu, fun t ht x => heatRate hb hg hu x ht ?_⟩
  exact (classical (regionOpen hb x) (reversedSmooth hb hu x) (jacSmooth hb hg x)
    (invSmooth hb hg x) (he x) (centerMem x ht)).trans (fluxSum hb hg hu x ht)

end ChartHeat
end IndexGeometry.GEO12.ReducedRigidity
namespace IndexGeometry.GEO12.ReducedRigidity.Truncation
open Real.smoothTransition
def gate (ε v : ℝ) := Real.smoothTransition ((v - ε) / ε)
def primitive (ε v : ℝ) := ∫ w in (0:ℝ)..v, gate ε w
def error (ε v : ℝ) := v - primitive ε v

lemma smooth (ε : ℝ) : ContDiff ℝ 1 (gate ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)

lemma rate {ε : ℝ} (h : 0 < ε) (v : ℝ) : 0 ≤ deriv (gate ε) v :=
  Monotone.deriv_nonneg (g := gate ε) fun _ _ ha =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right ha _) h.le)

lemma zeroGate {ε v : ℝ} (h : 0 < ε) (hv : v ≤ ε) : gate ε v = 0 :=
  zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) h.le)

lemma oneGate {ε v : ℝ} (h : 0 < ε) (hv : 2 * ε ≤ v) : gate ε v = 1 :=
  one_of_one_le ((le_div_iff₀ h).mpr (by linarith))

lemma primitiveRate (ε v : ℝ) : HasDerivAt (primitive ε) (gate ε v) v := by
  have hc := (smooth ε).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma zeroPrimitive {ε v : ℝ} (h : 0 < ε) (hv : v ≤ ε) : primitive ε v = 0 := by
  have he : EqOn (gate ε) (fun _ => 0) (uIcc 0 v) :=
    fun _ hw => zeroGate h (hw.2.trans (sup_le h.le hv))
  rw [primitive,intervalIntegral.integral_congr he,intervalIntegral.integral_const,smul_zero]

lemma bounds {ε v : ℝ} (h : 0 < ε) (hv : 0 ≤ v) :
    0 ≤ primitive ε v ∧ primitive ε v ≤ v * gate ε v ∧ v * gate ε v ≤ v := by
  refine ⟨intervalIntegral.integral_nonneg hv (fun _ _ => nonneg _), ?_,
    mul_le_of_le_one_right hv (le_one _)⟩
  have H := intervalIntegral.integral_mono_on (μ := volume) hv
    ((smooth ε).continuous.intervalIntegrable _ _)
    (continuous_const (y := gate ε v) |>.intervalIntegrable _ _) (fun w hw =>
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hw.2 ε) h.le))
  simpa [intervalIntegral.integral_const,primitive] using H

lemma errorBounds {ε v : ℝ} (h : 0 < ε) (hv : 0 ≤ v) :
    0 ≤ error ε v ∧ error ε v ≤ v ∧ error ε v ≤ 2 * ε := by
  obtain ⟨hp,ha,hb⟩ := bounds h hv
  unfold error
  refine ⟨sub_nonneg.mpr (ha.trans hb), sub_le_self _ hp, ?_⟩
  by_cases he : 2 * ε ≤ v
  · have hc := (smooth ε).continuous
    have ht := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 (2*ε)) (hc.intervalIntegrable _ v)
    have heq : EqOn (gate ε) (fun _ => 1) (uIcc (2*ε) v) := by
      rw [uIcc_of_le he]
      exact fun _ hw => oneGate h hw.1
    rw [intervalIntegral.integral_congr heq,intervalIntegral.integral_const,smul_eq_mul] at ht
    have hp' := (bounds h (show 0 ≤ 2*ε by positivity)).1
    unfold primitive at *
    linarith
  · linarith

lemma primitiveSmooth (ε : ℝ) : ContDiff ℝ 1 (primitive ε) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun v => (primitiveRate ε v).differentiableAt, ?_⟩
  rw [show deriv (primitive ε) = gate ε from funext fun v => (primitiveRate ε v).deriv]
  exact (smooth ε).continuous

open Terminal SupportDistribution
variable {n : ℕ} {U : Set (Z n)} {G : MetricField 1 n} {u R φ : Z n → ℝ}

def defect (G : MetricField 1 n) (u R φ : Z n → ℝ) (z : Z n) :=
  ((dt u z - R z * u z) * φ z - SupportDistribution.pairing G u φ z) * density G z

def upper (G : MetricField 1 n) (u R φ : Z n → ℝ) (ε : ℝ) (z : Z n) :=
  (-primitive ε (u z) * dt φ z +
    R z * (primitive ε (u z) - u z * gate ε (u z)) * φ z -
    gate ε (u z) * SupportDistribution.pairing G u φ z) * density G z

lemma testIntegrable (ho : IsOpen U) (hφ : test U φ) (v : Z n) :
    IntegrableOn (fun z => fderiv ℝ φ z v) U := by
  obtain ⟨L,hl⟩ := test_global ho hφ
  have h : IntegrableOn (fun z => fderiv ℝ φ z v) (tsupport φ) := by
    apply (integrableOn_const (C := (L:ℝ) * ‖v‖) hφ.1.measure_lt_top.ne).mono'
      (measurable_fderiv_apply_const ℝ φ v).aestronglyMeasurable
    exact Eventually.of_forall fun z => ((fderiv ℝ φ z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hl) (norm_nonneg _))
  apply Integrable.integrableOn
  rw [← integrable_indicator_iff (isClosed_tsupport φ).measurableSet] at h
  convert h using 1
  symm
  apply Set.indicator_eq_self.mpr
  intro z hz
  contrapose! hz
  simp [fderiv_of_notMem_tsupport ℝ hz]

theorem integralUpper (ho : IsOpen U) (hp : ∀ z ∈ U, (G z).PosDef)
    (hu : LocallyLipschitzOn U u) (hJ : LocallyLipschitzOn U (density G))
    (hR : ∀ z ∈ U, dt (density G) z = -R z * density G z)
    (hφ : test U φ) (hn : ∀ z ∈ U, 0 ≤ φ z) {ε : ℝ} (he : 0 < ε)
    (hd : IntegrableOn (defect G u R (fun z => gate ε (u z) * φ z)) U)
    (hi : IntegrableOn (upper G u R φ ε) U) :
    (∫ z in U, defect G u R (fun z => gate ε (u z) * φ z) z) ≤
      ∫ z in U, upper G u R φ ε z := by
  have ht := chain U ho (density G) hJ φ hφ id contDiff_id
  have hs := chain U ho u hu _ ht.1 (primitive ε) (primitiveSmooth ε)
  let H := fun z => primitive ε (u z) * (density G z * φ z)
  let D := fun z => fderiv ℝ H z (1,0)
  have hiD : IntegrableOn D U := testIntegrable ho hs.1 _
  have hz : (∫ z in U, D z) = 0 := hs.2.2 _
  rw [← add_zero (∫ z in U, upper G u R φ ε z), ← hz, ← integral_add hi hiD]
  apply integral_mono_ae hd (hi.add hiD)
  filter_upwards [ae_restrict_mem ho.measurableSet,ht.2.1,hs.2.1,
    pairing_chain G ho hu hφ (smooth ε)] with z h hu' hv' hpa
  have hp' : 0 ≤ SupportDistribution.pairing G u u z := by
    rw [pair_dot]
    simpa using (hp z h).inv.posSemidef.dotProduct_mulVec_nonneg (dx (slice u z.1) z.2)
  have hD : D z = (gate ε (u z) * density G z * φ z * dt u z +
      primitive ε (u z) * (-R z * density G z * φ z + density G z * dt φ z)) := by
    have hJ' := hR z h
    rw [time_fderiv hu'.1] at hJ'
    unfold D H
    dsimp only [id_eq] at hv' hu'
    rw [hv'.2.2.fderiv,hu'.2.2.fderiv,time_fderiv hv'.1,time_fderiv hu'.2.1]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      (primitiveRate ε (u z)).deriv, deriv_id,hJ']
    ring
  simp only [Pi.add_apply, defect, upper,hpa,hD]
  have ha := mul_nonneg (mul_nonneg (mul_nonneg (rate he (u z)) (hn z h)) hp')
    (show 0 ≤ density G z from Real.sqrt_nonneg _)
  linarith only [ha]
end IndexGeometry.GEO12.ReducedRigidity.Truncation

namespace IndexGeometry.GEO12.ReducedRigidity.ChartHeat
open Specs.IndexGeometry.GEO12.WeakHeat
open IndexGeometry.GEO12.Geometry RicciFlow OrdinaryChartCalculus ReducedLimit Truncation
open private exists_coordFrame from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMinimum
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {f : ℝ → M → ℝ} {n : ℕ}
set_option backward.isDefEq.respectTransparency false

def turn (n : ℕ) : Terminal.Z n ≃L[ℝ] Point n :=
  (OrdinaryDensity.unpackTime n).trans
    (((ContinuousLinearEquiv.neg ℝ).prodCongr (.refl ℝ _)).trans
      (ContinuousLinearEquiv.prodComm ℝ ℝ _))

lemma turn_apply (z : Terminal.Z n) : turn n z = (z.2,-z.1 0) := rfl

lemma turnVolume (n : ℕ) : MeasurePreserving (turn n) volume volume := by
  have hs : MeasurePreserving Prod.swap (volume : Measure (ℝ × (Fin n → ℝ)))
      (volume : Measure (Point n)) := Measure.measurePreserving_swap
  exact hs.comp (((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (MeasurePreserving.id (volume : Measure (Fin n → ℝ)))).comp (OrdinaryDensity.unpack_volume n))

def domain (a : M) : Set (Terminal.Z M.dim) :=
  {z | z.1 0 < 0 ∧ z.2 ∈ (extChartAt M.model a).target}

lemma domainOpen (hb : M.model.boundary M = ∅) (a : M) : IsOpen (domain a) :=
  (isOpen_lt ((continuous_apply _).comp continuous_fst) continuous_const).inter
    ((ReducedChartMajorant.openTarget hb a).preimage continuous_snd)

lemma turnDomain (a : M) : turn M.dim ⁻¹' reversedRegion a = domain a := by
  ext z
  change (z.2 ∈ (extChartAt M.model a).target ∧ 0 < -z.1 0) ↔ _
  rw [neg_pos,and_comm]
  rfl

lemma reversedTurn (a : M) (f : ℝ → M → ℝ) :
    reversedDensity a f ∘ turn M.dim = Terminal.gaussian (lift a f) := by
  funext z
  simp only [Function.comp_apply,turn_apply,reversedDensity,neg_neg]
  rfl

lemma jacTurn (a : M) (g : ℝ → RiemannianMetric M) :
    jac g a ∘ turn M.dim = SupportDistribution.density (field g a) := by
  funext z
  change Real.sqrt (field g a (reverse M.dim (turn M.dim z))).det = _
  have he : reverse M.dim (turn M.dim z) = z := by
    ext i
    · simp only [reverse,turn_apply,neg_neg]
      exact congrArg z.1 (Subsingleton.elim _ _)
    · rfl
  rw [he]
  rfl

lemma volumeRate (hg : IsFlow g (Iio 0)) (a : M) (z : Terminal.Z M.dim)
    (hz : z ∈ domain a) :
    Terminal.dt (SupportDistribution.density (field g a)) z =
      -lift a (fun t => scalar (g t)) z * SupportDistribution.density (field g a) z := by
  let x := (extChartAt M.model a).symm z.2
  obtain ⟨B,hB⟩ := exists_coordFrame a x ((extChartAt M.model a).map_target hz.2)
  have hd := MetricVariation.volumeFlow x hg (show z.1 0 ∈ Iio (0:ℝ) from hz.1) B
  change deriv (fun s => OrdinaryLocalizedHeat.gramRoot (g s) a x) (z.1 0) =
    -scalar (g (z.1 0)) x * OrdinaryLocalizedHeat.gramRoot (g (z.1 0)) a x
  simp_rw [OrdinaryDensity.chartVolume_frame _ hB]
  exact (hd.hasDerivAt (Iio_mem_nhds hz.1)).deriv

lemma pullLip {a : M} {p : Scalar M.dim} (hb : M.model.boundary M = ∅)
    (hp : LocallyLipschitzOn (reversedRegion a) p) :
    LocallyLipschitzOn (domain a) (p ∘ turn M.dim) := by
  intro z hz
  have hm : turn M.dim z ∈ reversedRegion a := by rwa [← mem_preimage,turnDomain]
  obtain ⟨K,W,hw,hK⟩ := hp hm
  rw [(regionOpen hb a).nhdsWithin_eq hm] at hw
  exact ⟨_,_,mem_nhdsWithin_of_mem_nhds ((turn M.dim).continuous.continuousAt.preimage_mem_nhds hw),
    hK.comp (turn M.dim).toContinuousLinearMap.lipschitzWith.lipschitzOnWith
      (show MapsTo (turn M.dim) (turn M.dim ⁻¹' W) W from fun _ h => h)⟩

lemma smoothLip {a : M} {p : Scalar M.dim} (hb : M.model.boundary M = ∅)
    (hp : ContDiffOn ℝ ∞ p (reversedRegion a)) :
    LocallyLipschitzOn (domain a) (p ∘ turn M.dim) := by
  apply pullLip hb
  intro z hz
  obtain ⟨K,S,hS,hK⟩ := ((hp.contDiffAt ((regionOpen hb a).mem_nhds hz)).of_le
    (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).exists_lipschitzOnWith
  exact ⟨K,S,mem_nhdsWithin_of_mem_nhds hS,hK⟩

lemma turnTest {a : M} {p : Scalar M.dim} (hb : M.model.boundary M = ∅)
    (hp : ContDiffOn ℝ ∞ p (reversedRegion a)) (hk : HasCompactSupport p)
    (ht : tsupport p ⊆ reversedRegion a) :
    SupportDistribution.test (domain a) (p ∘ turn M.dim) := by
  refine ⟨hk.comp_isClosedEmbedding (turn M.dim).toHomeomorph.isClosedEmbedding,?_,smoothLip hb hp⟩
  rw [← turnDomain]
  exact (tsupport_comp_subset_preimage p (turn M.dim).continuous).trans (preimage_mono ht)


lemma turnTime {p : Scalar n} {z : Terminal.Z n}
    (hp : DifferentiableAt ℝ p (turn n z)) :
    Terminal.dt (p ∘ turn n) z = -dt p (turn n z) := by
  have h := hp.hasFDerivAt.comp z (turn n).hasFDerivAt
  rw [Terminal.time_fderiv h.differentiableAt,h.fderiv]
  change fderiv ℝ p (turn n z) (turn n (1,0)) = _
  rw [show turn n (1,0) = -(0,1) by simp [turn_apply],map_neg]
  rfl

lemma turnSpace {p : Scalar n} {z : Terminal.Z n}
    (hp : DifferentiableAt ℝ p (turn n z)) (i : Fin n) :
    SupportDistribution.dx (SupportDistribution.slice (p ∘ turn n) z.1) z.2 i =
      dx i p (turn n z) := by
  have h := hp.hasFDerivAt.comp z (turn n).hasFDerivAt
  rw [SupportDistribution.dx_slice h.differentiableAt,h.fderiv]
  change fderiv ℝ p (turn n z) (turn n (0,SupportDistribution.e i)) = _
  simp only [turn_apply,Pi.zero_apply,neg_zero]
  rfl

lemma turnPair {a : M} {p u : Scalar M.dim} {z : Terminal.Z M.dim}
    (hz : z ∈ domain a) (hu : DifferentiableAt ℝ u (turn M.dim z))
    (hp : DifferentiableAt ℝ p (turn M.dim z)) :
    SupportDistribution.pairing (field g a) (u ∘ turn M.dim) (p ∘ turn M.dim) z =
    ∑ i, ∑ j, inverseMatrix g a (turn M.dim z) i j *
      dx j u (turn M.dim z) * dx i p (turn M.dim z) := by
  have he : reverse M.dim (turn M.dim z) = z := by
    ext i
    · simp only [reverse,turn_apply,neg_neg]
      exact congrArg z.1 (Subsingleton.elim _ _)
    · rfl
  have hs : ((field g a z)⁻¹).IsSymm := by
    exact Matrix.IsSymm.inv (Matrix.ext fun _ _ => (g (z.1 0)).symm _ _ _)
  unfold SupportDistribution.pairing
  rw [Finset.sum_comm]
  simp only [turnSpace hu,turnSpace hp,inverseMatrix,matrix,Function.comp_apply,he]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs.apply]

def vanishing (g : ℝ → RiemannianMetric M) (f : ℝ → M → ℝ) :=
  ∀ a : M, ∀ φ, SupportDistribution.test (domain a) φ →
    let D := defect (field g a) (Terminal.gaussian (lift a f)) (lift a fun s => scalar (g s)) φ
    IntegrableOn D (domain a) ∧ (∫ z in domain a, D z) = 0

lemma byParts {U : Set (Terminal.Z n)} {G : SupportDistribution.MetricField 1 n}
    {u R φ : Terminal.Z n → ℝ} (ho : IsOpen U)
    (hu : LocallyLipschitzOn U u) (hJ : LocallyLipschitzOn U (SupportDistribution.density G))
    (hR : ∀ z ∈ U, Terminal.dt (SupportDistribution.density G) z =
      -R z * SupportDistribution.density G z)
    (hφ : SupportDistribution.test U φ)
    (hd : IntegrableOn (defect G u R φ) U) (hz : (∫ z in U, defect G u R φ z) = 0) :
    (∫ z in U, (-u z * Terminal.dt φ z - SupportDistribution.pairing G u φ z) *
      SupportDistribution.density G z) = 0 := by
  have ht := SupportDistribution.chain U ho (SupportDistribution.density G) hJ φ hφ id contDiff_id
  have hs := SupportDistribution.chain U ho u hu _ ht.1 id contDiff_id
  let H := fun z => u z * (SupportDistribution.density G z * φ z)
  let D := fun z => fderiv ℝ H z (1,0)
  have hiD : IntegrableOn D U := testIntegrable ho hs.1 _
  have hzero : (∫ z in U, D z) = 0 := hs.2.2 _
  have hsub := integral_sub hd hiD
  rw [hz,hzero,sub_zero] at hsub
  refine Eq.trans ?_ hsub
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ho.measurableSet,ht.2.1,hs.2.1] with z h hu' hv'
  have hJ' := hR z h
  rw [Terminal.time_fderiv hu'.1] at hJ'
  simp only [id_eq] at hv' hu'
  simp only [Truncation.defect,D,H,Terminal.time_fderiv hv'.1,Terminal.time_fderiv hu'.2.1,
    hv'.2.2.fderiv, hu'.2.2.fderiv, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,deriv_id,hJ']
  ring

theorem equalityOfVanishing (hb : M.model.boundary M = ∅) (hg : IsFlow g (Iio 0))
    {q : M} (hi : identities g q f) (hv : vanishing g f) : chartEquality g f := by
  intro a ψ hψ hk ht
  have hφ := turnTest hb hψ hk ht
  have ho := domainOpen hb a
  have hJ := smoothLip hb (jacSmooth hb hg a)
  rw [jacTurn] at hJ
  have hu := pullLip hb (reversedLip hb hi a)
  rw [reversedTurn] at hu
  obtain ⟨hd,hz⟩ := hv a _ hφ
  have H := byParts ho hu hJ (volumeRate hg a) hφ hd hz
  rw [← (turnVolume M.dim).setIntegral_preimage_emb
    (turn M.dim).toHomeomorph.toMeasurableEquiv.measurableEmbedding, turnDomain]
  refine Eq.trans (integral_congr_ae ?_) H
  rw [← reversedTurn] at hu
  filter_upwards [ae_restrict_mem ho.measurableSet,SupportDistribution.ae_diff ho hu] with z h hdz
  have hp := (hψ.contDiffAt ((regionOpen hb a).mem_nhds
    (show turn M.dim z ∈ reversedRegion a by rwa [← mem_preimage,turnDomain]))).differentiableAt
      (by simp)
  have hdu : DifferentiableAt ℝ (reversedDensity a f) (turn M.dim z) := by
    have he : (reversedDensity a f ∘ turn M.dim) ∘ (turn M.dim).symm = reversedDensity a f := by
      ext w
      simp
    have H' := (show DifferentiableAt ℝ (reversedDensity a f ∘ turn M.dim)
      ((turn M.dim).symm (turn M.dim z)) by simpa using hdz).comp (turn M.dim z)
        (turn M.dim).symm.differentiableAt
    rwa [he] at H'
  rw [← reversedTurn,← jacTurn,turnTime hp,turnPair h hdu hp]
  simp only [Function.comp_apply,weighted,neg_mul_neg]

end IndexGeometry.GEO12.ReducedRigidity.ChartHeat

namespace IndexGeometry.GEO12.ReducedRigidity.Truncation
open Terminal SupportDistribution
variable {n : ℕ} {U : Set (Z n)} {G : MetricField 1 n} {u R φ χ : Z n → ℝ}
set_option backward.isDefEq.respectTransparency false

def SmallTests (U : Set (Z n)) (G : MetricField 1 n) (u R : Z n → ℝ) :=
  ∀ φ, test U φ → ∀ δ : ℝ, 0 < δ → ∃ χ, test U χ ∧ (∀ z ∈ U, |φ z| ≤ χ z) ∧
    (∫ z in U, defect G u R χ z) ≤ δ

lemma subtract (ho : IsOpen U) (hχ : test U χ) (hφ : test U φ) :
    test U (χ - φ) ∧ defect G u R (χ - φ) =ᵐ[volume.restrict U]
      defect G u R χ - defect G u R φ := by
  refine ⟨⟨hχ.1.sub hφ.1,(tsupport_sub χ φ).trans (union_subset hχ.2.1 hφ.2.1),
    hχ.2.2.sub hφ.2.2⟩,?_⟩
  filter_upwards [ae_diff ho hχ.2.2,ae_diff ho hφ.2.2] with z hc hf
  have he : SupportDistribution.pairing G u (χ - φ) z =
      SupportDistribution.pairing G u χ z - SupportDistribution.pairing G u φ z := by
    simp only [SupportDistribution.pairing,dx_slice (hc.sub hf),dx_slice hc,dx_slice hf,
      (hc.hasFDerivAt.sub hf.hasFDerivAt).fderiv, ContinuousLinearMap.sub_apply,
      mul_sub, Finset.sum_sub_distrib]
  simp only [Pi.sub_apply, defect,he]
  ring

theorem vanish (ho : IsOpen U) (hs : SmallTests U G u R)
    (hp : ∀ ψ, test U ψ → (∀ z ∈ U, 0 ≤ ψ z) →
      IntegrableOn (defect G u R ψ) U ∧ 0 ≤ ∫ z in U, defect G u R ψ z)
    (hφ : test U φ) :
    IntegrableOn (defect G u R φ) U ∧ (∫ z in U, defect G u R φ z) = 0 := by
  suffices aux : ∀ δ : ℝ, 0 < δ →
      IntegrableOn (defect G u R φ) U ∧ |∫ z in U, defect G u R φ z| ≤ δ by
    refine ⟨(aux 1 one_pos).1, abs_nonpos_iff.mp ?_⟩
    exact le_of_forall_gt fun δ hδ => lt_of_le_of_lt (aux (δ/2) (half_pos hδ)).2 (half_lt_self hδ)
  intro δ hδ
  obtain ⟨χ,hχ,hle,hsmall⟩ := hs φ hφ δ hδ
  obtain ⟨hc,_⟩ := hp χ hχ (fun z hz => (abs_nonneg _).trans (hle z hz))
  obtain ⟨hm,hem⟩ := subtract (G := G) (u := u) (R := R) ho hχ hφ
  obtain ⟨hi,hn⟩ := hp _ hm fun z hz => sub_nonneg.mpr ((abs_le.mp (hle z hz)).2)
  have hf : IntegrableOn (defect G u R φ) U := by
    apply (hc.sub hi).congr
    filter_upwards [hem] with z hz
    simp only [Pi.sub_apply] at hz ⊢
    rw [hz,sub_sub_cancel]
  rw [integral_congr_ae hem, Pi.sub_def,integral_sub hc hf] at hn
  have ha : test U (χ + φ) :=
    ⟨hχ.1.add hφ.1,(tsupport_add χ φ).trans (union_subset hχ.2.1 hφ.2.1),
      hχ.2.2.add hφ.2.2⟩
  obtain ⟨hia,hna⟩ := hp _ ha fun z hz => by
    simp only [Pi.add_apply]; linarith [(abs_le.mp (hle z hz)).1]
  have he := (subtract (G := G) (u := u) (R := R) ho ha hφ).2
  rw [add_sub_cancel_right] at he
  have eq := integral_congr_ae he
  rw [Pi.sub_def,integral_sub hia hf] at eq
  exact ⟨hf, abs_le.mpr ⟨by linarith,by linarith⟩⟩

end IndexGeometry.GEO12.ReducedRigidity.Truncation

namespace IndexGeometry.GEO12.ReducedRigidity
open IndexGeometry.GEO12.Geometry RicciFlow OrdinaryChartCalculus ReducedLimit ChartHeat Truncation
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {f : ℝ → M → ℝ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

def Exhaustion (g : ℝ → RiemannianMetric M) (f : ℝ → M → ℝ) :=
  ∀ a : M, SmallTests (domain a) (field g a) (Terminal.gaussian (lift a f))
    (lift a fun s => scalar (g s))

lemma heatOfExhaustion (hb : M.model.boundary M = ∅) (hg : IsFlow g (Iio 0))
    {q : M} (hi : identities g q f) (he : Exhaustion g f) : Heat g f := by
  apply heatOfEquality hb hg hi
  apply equalityOfVanishing hb hg hi
  obtain ⟨A,_,h⟩ := hi
  exact fun a _ hφ => vanish (domainOpen hb a) (he a)
    (fun ψ hψ hn => ((h a).2.2 ψ hψ hn).2) hφ

namespace Localization
open private sum_d from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.OrdinaryInteriorMass

def Weight (a : M) (ρ : M → ℝ) :=
  ContMDiff M.model 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ HasCompactSupport ρ ∧
    tsupport ρ ⊆ (extChartAt M.model a).source

structure Cover (a : M) (L K : Set M) where
  indices : Finset M
  base : indices
  center : base.val = a
  ρ : indices → M → ℝ
  regular : ∀ i, Weight i.val (ρ i)
  anchor : ∀ x ∈ L, ρ base x = 1
  total : ∀ x ∈ K, (∑ i, ρ i x) = 1 ∧ ∀ v : Tangent M x, (∑ i, d (ρ i) x v) = 0

theorem coverExists (a : M) {L K : Set M} (hl : IsCompact L)
    (hs : L ⊆ (extChartAt M.model a).source) (hk : IsCompact K) :
    Nonempty (Cover a L K) := by
  classical
  letI := M.model.locallyCompactSpace
  letI := ChartedSpace.locallyCompactSpace (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) M
  obtain ⟨P,hP,hLP,_⟩ := exists_compact_between (hl.union hk) isOpen_univ (subset_univ _)
  obtain ⟨Q,hQ,hPQ,_⟩ := exists_compact_between hP isOpen_univ (subset_univ _)
  let W (b : M) := (extChartAt M.model b).source ∩ interior Q ∩
    (if b = a then univ else Lᶜ)
  have hw (b) : IsOpen (W b) := by
    apply ((isOpen_extChartAt_source b).inter isOpen_interior).inter
    split
    · exact isOpen_univ
    · exact hl.isClosed.isOpen_compl
  have hcov : P ⊆ ⋃ b, W b := by
    intro x hx
    by_cases h : x ∈ L
    · exact mem_iUnion.mpr ⟨a,⟨hs h,hPQ hx⟩,by simp⟩
    · exact mem_iUnion.mpr ⟨x,⟨mem_extChartAt_source x,hPQ hx⟩,by split <;> simp [h]⟩
  obtain ⟨S,hS⟩ := hP.elim_finite_subcover W hw hcov
  let T := insert a S
  let i₀ : T := ⟨a,Finset.mem_insert_self _ _⟩
  have ht : P ⊆ ⋃ i : T, W i.val := by
    intro x hx
    obtain ⟨b,hb,h⟩ := mem_iUnion₂.mp (hS hx)
    exact mem_iUnion.mpr ⟨⟨b,Finset.mem_insert_of_mem hb⟩,h⟩
  obtain ⟨p,hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model hP.isClosed
    (fun i : T => W i.val) (fun i => hw i.val) ht
  let ρ : T → M → ℝ := fun i => p i
  have hone (x) (hx : x ∈ P) : ∑ i, ρ i x = 1 :=
    (finsum_eq_sum_of_fintype _).symm.trans (p.sum_eq_one hx)
  refine ⟨⟨T,i₀,rfl,ρ,fun i => ⟨(p i).contMDiff,p.nonneg i,?_,fun _ h => (hp i h).1.1⟩,
    ?_,?_⟩⟩
  · exact hQ.of_isClosed_subset (isClosed_tsupport _) (fun _ h => interior_subset (hp i h).1.2)
  · intro x hx
    rw [← hone x (interior_subset (hLP (Or.inl hx)))]
    symm
    apply Fintype.sum_eq_single i₀
    intro i hi
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hm := (hp i h).2
    rw [if_neg (show i.val ≠ a from fun e => hi (Subtype.ext e))] at hm
    exact hm hx
  · intro x hx
    have hy := hLP (Or.inr hx)
    refine ⟨hone x (interior_subset hy),fun v => ?_⟩
    have he : (∑ i, ρ i) =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hy] with y h
      rw [Finset.sum_apply,hone y h]
    rw [← (sum_d ρ (fun i => (p i).contMDiff) Finset.univ x v).2]
    unfold d
    rw [he.mfderiv_eq,mfderiv_const]
    simp <;> rfl


open OrdinaryLocalizedHeat Pointed
open private gramRoot_slice from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.OrdinaryLocalizedHeat
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

lemma transfer (hb : M.model.boundary M = ∅) {k : RiemannianMetric M} (V : Volume k)
    (a : M) (F : M → ℝ) (G : Model M → ℝ)
    (hz : ∀ x ∉ (extChartAt M.model a).source, F x = 0)
    (hi : IntegrableOn G (extChartAt M.model a).target)
    (he : ∀ᵐ y ∂volume.restrict (extChartAt M.model a).target,
      G y = gramRoot k a ((extChartAt M.model a).symm y) * F ((extChartAt M.model a).symm y)) :
    Integrable F V.measure.μ ∧
      (∫ x, F x ∂V.measure.μ) = ∫ y in (extChartAt M.model a).target, G y := by
  let E := extChartAt M.model a
  let μ := V.measure.μ
  let w := fun y => ENNReal.ofReal (gramRoot k a (E.symm y))
  let p := F ∘ E.symm
  have hs := (isOpen_extChartAt_source (I := M.model) a).measurableSet
  have ht := (ReducedChartMajorant.openTarget hb a).measurableSet
  have hm := (continuousOn_extChartAt (I := M.model) a).aemeasurable (μ := μ) hs
  have hw : AEMeasurable w (volume.restrict E.target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn ((gramRoot_slice k a).comp
      (continuousOn_extChartAt_symm a) E.mapsTo_symm)).aemeasurable ht
  have hmap : Measure.map E (μ.restrict E.source) = (volume.restrict E.target).withDensity w := by
    refine (V.measure.formula a).trans (withDensity_congr_ae ?_)
    filter_upwards [ae_restrict_mem (μ := volume) ht] with y hy
    exact congrArg ENNReal.ofReal (OrdinaryDensity.rho_chart V (E.map_target hy))
  have heq : (fun y => (w y).toReal • p y) =ᵐ[volume.restrict E.target] G := by
    filter_upwards [he] with y hy
    rw [hy,smul_eq_mul,ENNReal.toReal_ofReal (show 0 ≤ gramRoot k a (E.symm y)
      from Real.sqrt_nonneg _)]
    rfl
  have hp : Integrable p (Measure.map E (μ.restrict E.source)) := by
    rw [hmap,integrable_withDensity_iff_integrable_smul₀' hw
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact hi.congr heq.symm
  have hf : p ∘ E =ᵐ[μ.restrict E.source] F := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact congrArg F (E.left_inv hx)
  constructor
  · apply (integrableOn_iff_integrable_of_support_subset
      (show Function.support F ⊆ E.source from fun x h => by_contra fun hn => h (hz x hn))).mp
    exact ((integrable_map_measure hp.aestronglyMeasurable hm).mp hp).congr hf
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,← integral_congr_ae hf]
    exact (integral_map hm hp.aestronglyMeasurable).symm.trans (by
      rw [hmap,integral_withDensity_eq_integral_toReal_smul₀ hw
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),integral_congr_ae heq])

def value (f : ℝ → M → ℝ) (t : ℝ) := density (-t) (f t)

lemma compactLevel [ConnectedSpace M] (hb : M.model.boundary M = ∅)
    (hg : IsFlow g (Iio 0)) (hc : ∀ t < (0 : ℝ), completeMetric (g t))
    (hr : BoundedStrips g) (q : M) (V : ∀ t, Volume (g t))
    {a b : ℝ} (hab : a < b) (hb' : b < 0)
    (he : ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ s ∈ Icc a b, gaussianBound (V s) q s (f s) A c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ ∀ s ∈ Icc a b, ∀ x, ε ≤ value f s x → x ∈ K := by
  obtain ⟨A,c,hA,hc',hest⟩ := he
  obtain ⟨C,hC⟩ := hr a b hab hb'
  obtain ⟨B,hB,hcmp⟩ := metricBound hg hab hb' hC
  have hpow := (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).const_mul_atTop hc'
  have hd : Tendsto (fun R : ℝ => A * Real.exp (-c * R^2)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr hpow)).const_mul A
  obtain ⟨R,hR,hsmall⟩ := ((eventually_gt_atTop (0:ℝ)).and (hd.eventually (gt_mem_nhds hε))).exists
  refine ⟨_,(proper_distance _ hb (hc a (hab.trans hb'))).2.2 q (B*R),?_⟩
  intro s hs x hx
  have hfin := (proper_distance _ hb (hc s (hs.2.trans_lt hb'))).1 q x
  apply (LengthGrowth.distance_compare hB (hcmp a (left_mem_Icc.mpr hab.le) s hs) hfin).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hB)
  by_contra! h
  apply (not_lt.mpr (hx.trans ((hest s hs).2.1 x).2))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hR.le h.le 2) (neg_nonpos.mpr hc'.le))) hA.le) hsmall

/-- A product test prior to truncation in the density variable. -/
def productTest (a : M) (ρ : M → ℝ) (η : ℝ → ℝ) (z : Terminal.Z M.dim) :=
  let E := extChartAt M.model a
  η (z.1 0) * E.target.indicator (ρ ∘ E.symm) z.2

def truncated (a : M) (ρ : M → ℝ) (η : ℝ → ℝ) (f : ℝ → M → ℝ) (ε : ℝ)
    (z : Terminal.Z M.dim) :=
  gate ε (Terminal.gaussian (lift a f) z) * productTest a ρ η z

def localBound (g : ℝ → RiemannianMetric M) (f : ℝ → M → ℝ)
    (a : M) (ρ : M → ℝ) (η : ℝ → ℝ) (ε : ℝ) (t : ℝ) :=
  ∫ y in (extChartAt M.model a).target,
    upper (field g a) (Terminal.gaussian (lift a f)) (lift a fun s => scalar (g s))
      (productTest a ρ η) ε (fun _ => t,y)

def spatialBound (g : ℝ → RiemannianMetric M) (f : ℝ → M → ℝ)
    (ρ : M → ℝ) (η : ℝ → ℝ) (ε t : ℝ) (x : M) :=
  let r := value f t x;
  -primitive ε r * deriv η t * ρ x +
    scalar (g t) x * (primitive ε r - r * gate ε r) * (η t * ρ x) -
    gate ε r * (η t * d ρ x (gradient (g t) (value f t) x))

lemma spatialOff {a : M} {ρ : M → ℝ} (hρ : Weight a ρ) (η : ℝ → ℝ) (ε t : ℝ)
    (x : M) (hx : x ∉ (extChartAt M.model a).source) :
    spatialBound g f ρ η ε t x = 0 := by
  have h : x ∉ tsupport ρ := fun h => hx (hρ.2.2.2 h)
  have he : ρ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp h
  have hd (v : Tangent M x) : d ρ x v = 0 := by
    unfold d
    rw [he.mfderiv_eq,mfderiv_const]
    rfl
  simp [spatialBound,hd,image_eq_zero_of_notMem_tsupport h]

def testDefect (g : ℝ → RiemannianMetric M) (f : ℝ → M → ℝ)
    (a : M) (φ : Terminal.Z M.dim → ℝ) :=
  ∫ z in domain a, Truncation.defect (field g a) (Terminal.gaussian (lift a f))
    (lift a fun s => scalar (g s)) φ z

structure TimeTest (η : ℝ → ℝ) (b c : ℝ) : Prop where
  lt : b < c
  neg : c < 0
  regular : ContDiff ℝ 1 η
  nonneg : ∀ s, 0 ≤ η s
  support : tsupport η ⊆ Icc b c

variable {q : M} {η : ℝ → ℝ} {b c ε : ℝ}

theorem weightEstimate (hb : M.model.boundary M = ∅) (hg : IsFlow g (Iio 0))
    (hi : identities g q f) (V : ∀ t, Volume (g t))
    (hη : TimeTest η b c) (he : 0 < ε) {a : M} {ρ : M → ℝ} (hρ : Weight a ρ) :
    SupportDistribution.test (domain a) (truncated a ρ η f ε) ∧
    (∀ z ∈ domain a, 0 ≤ truncated a ρ η f ε z) ∧
    IntegrableOn (localBound g f a ρ η ε) (Iio 0) ∧
    0 ≤ testDefect g f a (truncated a ρ η f ε) ∧
    testDefect g f a (truncated a ρ η f ε) ≤ (∫ t in Iio 0, localBound g f a ρ η ε t) ∧
    ∀ᵐ t ∂volume.restrict (Iio (0 : ℝ)),
      Integrable (spatialBound g f ρ η ε t) (V t).measure.μ ∧
      (∫ x, spatialBound g f ρ η ε t x ∂(V t).measure.μ) = localBound g f a ρ η ε t := by
  have hk : HasCompactSupport η := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hη.support
  have ht : tsupport η ⊆ Iio 0 := fun _ h => (hη.support h).2.trans_lt hη.neg
  obtain ⟨hφ,hn,hB,hH,hEq,hSlices⟩ := ReducedChartMajorant.chartMajorant M g q f hb hg hi
    a ρ hρ.1 hρ.2.1 hρ.2.2.1 hρ.2.2.2 η hη.regular hη.nonneg hk ht
    (primitive ε) (gate ε) (primitiveSmooth ε).continuous (Truncation.smooth ε).continuous
  have ho := domainOpen hb a
  have hu := pullLip hb (reversedLip hb hi a)
  rw [reversedTurn] at hu
  have hc : SupportDistribution.test (domain a) (truncated a ρ η f ε) :=
    (SupportDistribution.chain _ ho _ hu _ hφ (gate ε) (Truncation.smooth ε)).1
  have hpos : ∀ z ∈ domain a, 0 ≤ truncated a ρ η f ε z :=
    fun z hz => mul_nonneg (Real.smoothTransition.nonneg _) (hn z hz)
  obtain ⟨_,_,h⟩ := hi
  have hdef := ((h a).2.2 _ hc hpos).2
  refine ⟨hc,hpos,hH,hdef.2,?_,?_⟩
  · have hJ := smoothLip hb (jacSmooth hb hg a)
    rw [jacTurn] at hJ
    have hp (z) (hz : z ∈ domain a) : (field g a z).PosDef :=
      OrdinaryChartCalculus.positive (g (z.1 0)) ((extChartAt M.model a).map_target hz.2)
    exact (integralUpper ho hp hu hJ (volumeRate hg a) hφ hn he hdef.1 hB).trans_eq hEq.symm
  · filter_upwards [hSlices] with t h
    exact transfer hb (V t) a (spatialBound g f ρ η ε t) _
      (spatialOff hρ η ε t) h.1 h.2


lemma timeTestExists {a : M} {ψ : Terminal.Z M.dim → ℝ}
    (hψ : SupportDistribution.test (domain a) ψ) :
    ∃ (b c : ℝ) (η : ℝ → ℝ), TimeTest η b c ∧
      ∀ z ∈ tsupport ψ, |ψ z| ≤ η (z.1 0) := by
  let T := fun z : Terminal.Z M.dim => z.1 0
  let S := insert (-1 : ℝ) (T '' tsupport ψ)
  have hk : IsCompact S :=
    (hψ.1.image ((continuous_apply _).comp continuous_fst)).insert _
  have hn : S.Nonempty := ⟨-1,mem_insert _ _⟩
  obtain ⟨l,hl,hlo⟩ := hk.exists_isLeast hn
  obtain ⟨r,hr,hhi⟩ := hk.exists_isGreatest hn
  have hr0 : r < 0 := by
    rcases hr with h|⟨z,hz,rfl⟩
    · rw [h]; norm_num
    · exact (hψ.2.1 hz).1
  have hlr : l ≤ r := hlo hr
  have hs : S ⊆ interior (Icc (l-1) (r/2)) := by
    rw [interior_Icc]
    intro s h
    constructor <;> linarith only [hlo h,hhi h,hr0]
  obtain ⟨u,hu,hu0,hu1⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, ℝ) (n := 1) hk.isClosed hs
  obtain ⟨B,hB⟩ := hψ.1.exists_bound_of_continuousOn (hψ.2.2.continuousOn.mono hψ.2.1)
  refine ⟨l-1,r/2,fun s => |B| * u s,⟨by linarith,by linarith,
    contDiff_const.mul (contMDiff_iff_contDiff.mp u.contMDiff),
    fun t => mul_nonneg (abs_nonneg _) (hu1 t).1,?_⟩,?_⟩
  · apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra h
    exact ht (by simp [hu0 t h])
  · intro z hz
    have he : u (z.1 0) = 1 :=
      hu.self_of_nhdsSet _ (mem_insert_of_mem _ (mem_image_of_mem T hz))
    change |ψ z| ≤ |B| * u (z.1 0)
    rw [he,mul_one,← Real.norm_eq_abs]
    exact (hB z hz).trans (le_abs_self B)

lemma eventuallyOne (hb : M.model.boundary M = ∅) (hi : identities g q f)
    {a : M} {ψ : Terminal.Z M.dim → ℝ} (hψ : SupportDistribution.test (domain a) ψ)
    {e : ℕ → ℝ} (he : ∀ k, 0 < e k) (het : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∀ z ∈ tsupport ψ, gate (e k) (Terminal.gaussian (lift a f) z) = 1 := by
  by_cases hn : (tsupport ψ).Nonempty
  · have hu := pullLip hb (reversedLip hb hi a)
    rw [reversedTurn] at hu
    obtain ⟨z,hz,hm⟩ := hψ.1.exists_isMinOn hn (hu.continuousOn.mono hψ.2.1)
    have hp : 0 < Terminal.gaussian (lift a f) z :=
      positive f _ (hψ.2.1 hz).1 ((extChartAt M.model a).symm z.2)
    have ht : Tendsto (fun k => 2 * e k) atTop (𝓝 0) := by simpa using het.const_mul 2
    filter_upwards [ht.eventually (gt_mem_nhds hp)] with k hk
    exact fun w hw => oneGate (he k) (hk.le.trans (hm hw))
  · exact Eventually.of_forall fun _ z hz => (hn ⟨z,hz⟩).elim


def Slices (g : ℝ → RiemannianMetric M) (f : ℝ → M → ℝ)
    (V : ∀ t, Volume (g t)) (η : ℝ → ℝ) (b c ε : ℝ) (H : ℝ → ℝ) :=
  ∀ᵐ t ∂volume.restrict (Iio (0:ℝ)),
    ∃ (S : Finset M) (ρ : S → M → ℝ),
      (∀ i, ContMDiff M.model 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧
      (∀ x, t ∈ Icc b c → ε ≤ value f t x →
        (∑ i, ρ i x) = 1 ∧ ∀ w : Tangent M x, (∑ i, d (ρ i) x w) = 0) ∧
      (∀ i, Integrable (spatialBound g f (ρ i) η ε t) (V t).measure.μ) ∧
      H t = ∑ i, ∫ x, spatialBound g f (ρ i) η ε t x ∂(V t).measure.μ

/-- The integral of a single term of the partition controls the defect on the
chosen chart. All the other terms have nonnegative integrals. -/
theorem atLevel (hb : M.model.boundary M = ∅) (hg : IsFlow g (Iio 0))
    (hi : identities g q f) (V : ∀ t, Volume (g t))
    (hη : TimeTest η b c) (he : 0 < ε) {a : M} {ψ : Terminal.Z M.dim → ℝ}
    (hψ : SupportDistribution.test (domain a) ψ)
    (hdom : ∀ z ∈ tsupport ψ, |ψ z| ≤ η (z.1 0))
    {K : Set M} (hk : IsCompact K)
    (hlev : ∀ s ∈ Icc b c, ∀ x, ε ≤ value f s x → x ∈ K) :
    ∃ H : ℝ → ℝ, IntegrableOn H (Iio 0) ∧ Slices g f V η b c ε H ∧
    ((∀ z ∈ tsupport ψ, gate ε (Terminal.gaussian (lift a f) z) = 1) →
      ∃ χ, SupportDistribution.test (domain a) χ ∧ (∀ z ∈ domain a, |ψ z| ≤ χ z) ∧
        testDefect g f a χ ≤ (∫ t in Iio 0, H t)) := by
  classical
  let E := extChartAt M.model a
  let L := (fun z : Terminal.Z M.dim => E.symm z.2) '' tsupport ψ
  have hl : IsCompact L := hψ.1.image_of_continuousOn
    ((continuousOn_extChartAt_symm a).comp continuous_snd.continuousOn
      (fun _ h => (hψ.2.1 h).2))
  have hs : L ⊆ E.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact E.map_target (hψ.2.1 hz).2
  obtain ⟨p⟩ := coverExists a hl hs hk
  let A := fun i : p.indices => localBound g f i.val (p.ρ i) η ε
  let H := fun t => ∑ i, A i t
  have h (i : p.indices) := weightEstimate hb hg hi V hη he (p.regular i)
  have hA (i : p.indices) : IntegrableOn (A i) (Iio 0) := (h i).2.2.1
  refine ⟨H, integrable_finsetSum _ (fun i _ => hA i),?_,?_⟩
  · filter_upwards [ae_all_iff.mpr (fun i => (h i).2.2.2.2.2)] with t ht
    refine ⟨p.indices,p.ρ,fun i => (p.regular i).1,
      fun x ht' hx => p.total x (hlev t ht' x hx),fun i => (ht i).1,?_⟩
    exact Finset.sum_congr rfl fun i _ => (ht i).2.symm
  · intro hone
    have hsum : (∫ t in Iio 0, A p.base t) ≤ ∫ t in Iio 0, H t := by
      unfold H
      rw [integral_finsetSum _ (fun i _ => hA i)]
      exact Finset.single_le_sum (f := fun i => ∫ t in Iio 0, A i t)
        (fun i _ => (h i).2.2.2.1.trans (h i).2.2.2.2.1) (Finset.mem_univ p.base)
    have htest := (h p.base).1
    have hpos := (h p.base).2.1
    have hbd := (h p.base).2.2.2.2.1.trans hsum
    rw [p.center] at htest hpos hbd
    refine ⟨_,htest,?_,hbd⟩
    intro z hz
    by_cases hz' : z ∈ tsupport ψ
    · have hx : E.symm z.2 ∈ L := mem_image_of_mem _ hz'
      change |ψ z| ≤ gate ε (Terminal.gaussian (lift a f) z) *
        (η (z.1 0) * E.target.indicator (p.ρ p.base ∘ E.symm) z.2)
      rw [hone z hz', one_mul,indicator_of_mem hz.2,Function.comp_apply,p.anchor _ hx,mul_one]
      exact hdom z hz'
    · rw [image_eq_zero_of_notMem_tsupport hz', abs_zero]
      exact hpos z hz


/-- Density superlevel sets are compact on a strip. Truncating on them gives
a nonnegative spatial energy term, and the remaining integrated error
vanishes by the constant-mass identity. -/
theorem exhaustion [ConnectedSpace M] (hb : M.model.boundary M = ∅) (hg : IsFlow g (Iio 0))
    (hc : ∀ t < (0 : ℝ), completeMetric (g t)) (hr : BoundedStrips g)
    (hi : identities g q f) (V : ∀ t, Volume (g t))
    (hG : ∀ I : Set ℝ, IsCompact I → I ⊆ Iio 0 → ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      ∀ s ∈ I, gaussianBound (V s) q s (f s) A c)
    {m : ℝ} (hm : ∀ s < (0 : ℝ), massAt (V s) (-s) (f s) = m) : Exhaustion g f := by
  intro a ψ hψ δ hδ
  obtain ⟨b,c,η,hη,hdom⟩ := timeTestExists hψ
  have hstrip := hG (Icc b c) isCompact_Icc (fun _ h => h.2.trans_lt hη.neg)
  obtain ⟨C,hC⟩ := hr b c hη.lt hη.neg
  let e := fun k : ℕ => 1 / ((k:ℝ) + 1)
  have he (k : ℕ) : 0 < e k := by unfold e; positivity
  have het : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hmass (t : ℝ) (ht : t < 0) : (∀ x, 0 ≤ value f t x) ∧
      Integrable (value f t) (V t).measure.μ ∧ massAt (V t) (-t) (f t) = m := by
    obtain ⟨_,_,_,_,h⟩ := hG {t} isCompact_singleton (singleton_subset_iff.mpr ht)
    exact ⟨fun x => (positive f t ht x).le,(h t (mem_singleton t)).1,hm t ht⟩
  have hl (k : ℕ) : ∃ H : ℝ → ℝ, IntegrableOn H (Iio 0) ∧ Slices g f V η b c (e k) H ∧
      ((∀ z ∈ tsupport ψ, gate (e k) (Terminal.gaussian (lift a f) z) = 1) →
        ∃ χ, SupportDistribution.test (domain a) χ ∧ (∀ z ∈ domain a, |ψ z| ≤ χ z) ∧
          testDefect g f a χ ≤ (∫ t in Iio 0, H t)) := by
    obtain ⟨K,hk,hlev⟩ := compactLevel hb hg hc hr q V hη.lt hη.neg hstrip (he k)
    exact atLevel hb hg hi V hη (he k) hψ hdom hk hlev
  choose H hH hs hχ using hl
  have hlim := ReducedMassCancellation.cancellation M g V f m hmass b c C hη.lt hη.neg hC
    η hη.nonneg hη.regular hη.support e he het (fun k => primitive (e k)) (fun k => gate (e k))
    (fun _ => ⟨(primitiveSmooth _).continuous,(Truncation.smooth _).continuous⟩)
    (fun k _ h => ⟨zeroPrimitive (he k) h.2, zeroGate (he k) h.2⟩)
    (fun k r h => by
      obtain ⟨hp,hr',hu⟩ := bounds (he k) h
      exact ⟨hp,hr',hu,(errorBounds (he k) h).2.2⟩)
    H hH hs δ hδ
  obtain ⟨k,hk,hsmall⟩ := ((eventuallyOne hb hi hψ he het).and hlim).exists
  obtain ⟨χ,hχ',hle,hd⟩ := hχ k hk
  exact ⟨χ,hχ',hle,hd.trans hsmall⟩

end Localization

theorem rigidity : Specs.IndexGeometry.GEO12.ReducedRigidity.rigidity := by
  intro M q g f hconn hb hg hc hr hi V hG hm
  obtain ⟨m,_,hm⟩ := hm
  have he := Localization.exhaustion hb hg hc hr hi V hG hm
  exact rigidityOfHeat hb hg hc hr hi (heatOfExhaustion hb hg hi he)

end IndexGeometry.GEO12.ReducedRigidity
