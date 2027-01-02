import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CompleteExponentialMinimizers
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Matrix
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_A01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ReducedBallGrowth
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ReducedJacobians
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ReducedScalarLimit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ReducedVolumes
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ReducedLimit

/-!
# Singular reduced lengths in pointed Type-I limits

For D04.04, first pass monotonicity to a singular reduced length on the original
closed flow. On the pointed limit, compare distances by lifting short curves
until their first exit. Compact chart estimates then give one subsequence
on the negative strip. The local differential identities use D04.A01, while
compact change of variables and Gaussian tail bounds give convergence of mass.
-/

noncomputable section
open scoped Manifold Topology ENNReal
open MeasureTheory Filter Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.OrdinaryDensity
open IndexGeometry.GEO12.Pointed

namespace IndexGeometry.GEO12.ReducedLimit
section Mass
local instance (M : Manifold) : MeasurableSpace M := borel M
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {T C : ℝ} {p : M}
  {l : ℝ → M → ℝ}

theorem mass_convergence [ConnectedSpace M] (V : ∀ t, Volume (g t))
    {b : ℕ → ℝ} (ht : Tendsto b atTop (𝓝 T))
    (hl : TendstoLocallyUniformlyOn (fun i (z : ℝ × M) => ordinary g (b i) p z.1 z.2)
      (fun z => l z.1 z.2) atTop (Ioo 0 T ×ˢ connectedComponent p))
    {t : ℝ} (ht' : t ∈ Ioo 0 T) (finite : IsFiniteMeasure (V t).measure.μ)
    (cont : ∀ i, t < b i → ContinuousOn (ordinary g (b i) p t) (connectedComponent p))
    (lower : ∃ B : ℝ, ∀ i, t < b i → ∀ x, -B ≤ ordinary g (b i) p t x) :
    Tendsto (fun i => mass g V (b i) p t) atTop (𝓝 (original V T l t)) := by
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨B,hB⟩ := lower
  have hx (x : M) : x ∈ connectedComponent p := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _
  let a := fun u : ℝ => (4 * Real.pi * (u-t)) ^ (-(M.dim : ℝ) / 2)
  have hτ := sub_pos.mpr ht'.2
  have ha : Tendsto (fun i => a (b i)) atTop (𝓝 (a T)) :=
    ((ht.sub_const t).const_mul (4 * Real.pi)).rpow_const (Or.inl (by positivity))
  have he := ht.eventually (lt_mem_nhds ht'.2)
  simp only [mass,PreconnectedSpace.connectedComponent_eq_univ,Measure.restrict_univ,
    original,massAt]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (a T + 1) * Real.exp B)
  · filter_upwards [he] with i hi
    have H := cont i hi
    rw [PreconnectedSpace.connectedComponent_eq_univ,continuousOn_univ] at H
    exact (continuous_const.mul H.neg.rexp).aestronglyMeasurable
  · filter_upwards [he,ha.eventually (gt_mem_nhds (show a T < a T + 1 by linarith))]
      with i hi hi'
    apply Eventually.of_forall
    intro x
    change ‖a (b i) * Real.exp (-ordinary g (b i) p t x)‖ ≤ _
    have hn : 0 ≤ a (b i) := by
      unfold a
      have := sub_pos.mpr hi
      positivity
    rw [Real.norm_of_nonneg (mul_nonneg hn (Real.exp_pos _).le)]
    exact mul_le_mul hi'.le (Real.exp_le_exp.mpr (neg_le.mp (hB i hi x)))
      (Real.exp_pos _).le (hn.trans hi'.le)
  · exact integrable_const _
  · exact Eventually.of_forall fun x => ha.mul (hl.tendsto_at (a := (t,x)) ⟨ht',hx x⟩).neg.rexp

theorem monotonicity_of_ordinary
    (bounds : Specs.IndexGeometry.GEO12.LengthGrowth.quadraticBounds)
    (mon : Specs.IndexGeometry.GEO12.OrdinaryDensity.monotone)
    (init : Specs.IndexGeometry.GEO12.OrdinaryDensity.initial)
    (terminal : Specs.IndexGeometry.GEO12.Terminal.massBound)
    (finite : ∀ {M : Manifold}, Closed M → ∀ {k : RiemannianMetric M} (V : Volume k),
      IsFiniteMeasure V.measure.μ)
    (change : ∀ {M : Manifold}, Closed M → ∀ {k m : RiemannianMetric M}
      (V : Volume k) (W : Volume m), W.measure.μ = 0 → V.measure.μ = 0)
    (cont : ∀ {M : Manifold} {g : ℝ → RiemannianMetric M} {T C b t : ℝ},
      Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
      b ∈ Ioo 0 T → t ∈ Ioo 0 b → ∀ p, ContinuousOn (ordinary g b p t) (connectedComponent p)) :
    Specs.IndexGeometry.GEO12.ReducedLimit.monotonicity := by
  rintro M g T ⟨h,hconn,hT,hg,C,hC⟩ p l hs V
  have hu := PreconnectedSpace.connectedComponent_eq_univ p
  constructor
  · obtain ⟨b,hb,_,ht,hl⟩ := hs
    obtain ⟨c,B,hc,_,H⟩ := bounds M g T C h hT hg hC
    have lim (t : ℝ) (h' : t ∈ Ioo 0 T) :
        Tendsto (fun i => mass g V (b i) p t) atTop (𝓝 (original V T l t)) := by
      refine mass_convergence V ht hl h' (finite h _) (fun i hi =>
        cont h hT hg hC (hb i) ⟨h'.1,hi⟩ p) ⟨B,?_⟩
      intro i hi x
      have hx : x ∈ connectedComponent p := hu.symm ▸ mem_univ x
      apply le_trans _ (H (b i) p t x ⟨h'.1.le,hi,(hb i).2,hx⟩).1
      change -B ≤ c * ((distance (g t) p x).toReal ^ 2 / backwardTime (b i) t) - B
      exact (by
        have : 0 ≤ c * ((distance (g t) p x).toReal ^ 2 / backwardTime (b i) t) :=
          mul_nonneg hc.le (div_nonneg (sq_nonneg _) (sub_pos.mpr hi).le)
        linarith)
    intro x hx y hy hxy
    apply le_of_tendsto_of_tendsto (lim x hx) (lim y hy)
    filter_upwards [ht.eventually (lt_mem_nhds hy.2)] with i hi
    exact mon M g T C h hT hg hC (b i) p (hb i) V ⟨hx.1.le,hxy.trans_lt hi⟩ ⟨hy.1.le,hi⟩ hxy
  · intro t ht
    have hm := terminal M g T C h hT hg hC p l hs V t ht
    simp only [Terminal.zeroDensity,hu,indicator_univ] at hm
    refine ⟨?_,hm.2⟩
    have hd (x : M) : 0 < density (T-t) (l t) x := by
      have := sub_pos.mpr ht.2
      unfold density
      positivity
    have hsupp : Function.support (density (T-t) (l t)) = univ :=
      eq_univ_of_forall fun x => (hd x).ne'
    unfold original massAt
    rw [integral_pos_iff_support_of_nonneg (fun x => (hd x).le) hm.1,hsupp,
      pos_iff_ne_zero, Ne,Measure.measure_univ_eq_zero]
    intro hz
    obtain ⟨s,hs⟩ := ((init M g T C h hT hg hC t p ht V).eventually
      (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))).exists
    simp [mass,change h (V s) (V t) hz] at hs

theorem terminal_value {F : ℝ → ℝ} (hT : 0 < T) (hm : MonotoneOn F (Ioo 0 T))
    (hb : ∀ t ∈ Ioo 0 T, F t ∈ Ioc 0 1) :
    ∃ m ∈ Ioc (0 : ℝ) 1, Tendsto F (𝓝[<] T) (𝓝 m) := by
  let S := F '' Ioo 0 T
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hT
  have ne : S.Nonempty := ⟨_,mem_image_of_mem F hx⟩
  have ub : ∀ y ∈ S, y ≤ 1 := by
    rintro _ ⟨t,ht,rfl⟩
    exact (hb t ht).2
  have bd : BddAbove S := ⟨1,ub⟩
  refine ⟨sSup S,⟨(hb x hx).1.trans_le (le_csSup bd (mem_image_of_mem F hx)),
    csSup_le ne ub⟩,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    obtain ⟨_,⟨t,ht,rfl⟩,hat⟩ := exists_lt_of_lt_csSup ne ha
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.2),self_mem_nhdsWithin]
      with y hy hy'
    exact hat.trans_le (hm ht ⟨ht.1.trans hy,hy'⟩ hy.le)
  · intro a ha
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT),self_mem_nhdsWithin]
      with y hy hy'
    exact (le_csSup bd (mem_image_of_mem F (show y ∈ Ioo 0 T from ⟨hy,hy'⟩))).trans_lt ha

theorem time_limit {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop atTop)
    (T : ℝ) {s : ℝ} (hs : s < 0) :
    Tendsto (fun j => T + s / r j) atTop (𝓝[<] T) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa using ((tendsto_const_nhds (x := s)).div_atTop ht).const_add T,
    Eventually.of_forall fun j => add_lt_of_neg_right _ (div_neg_of_neg_of_pos hs (hr j))⟩

theorem masses_of_convergence {N : Manifold} {r : ℕ → ℝ} {u : ℕ → ℕ}
    {k : ℕ → ℝ → RiemannianMetric M} {h : ℝ → RiemannianMetric N}
    {V : ∀ t, Volume (g t)} {W : ∀ j s, Volume (k j s)} {U : ∀ s, Volume (h s)}
    {f : ℝ → N → ℝ} (hT : 0 < T) (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop atTop)
    (hu : StrictMono u) (hm : MonotoneOn (original V T l) (Ioo 0 T))
    (hb : ∀ t ∈ Ioo 0 T, original V T l t ∈ Ioc 0 1)
    (scale : ∀ s : ℝ, s < 0 → ∀ᶠ j in atTop, massAt (W j s) (-s) (rescaled T r l j s) =
      original V T l (T+s/r j))
    (lim : ∀ s : ℝ, s < 0 →
      Tendsto (fun i => massAt (W (u i) s) (-s) (rescaled T r l (u i) s))
        atTop (𝓝 (massAt (U s) (-s) (f s)))) :
    masses V T r W U l f u := by
  obtain ⟨m,hb',hl⟩ := terminal_value hT hm hb
  refine ⟨m,hb',hl,fun s hs => ⟨?_,scale s hs,lim s hs⟩⟩
  apply tendsto_nhds_unique (lim s hs)
  apply ((hl.comp (time_limit hr ht T hs)).comp hu.tendsto_atTop).congr'
  exact (hu.tendsto_atTop.eventually (scale s hs)).mono fun i hi => hi.symm

theorem scaled_ratio {k m : RiemannianMetric M} (V : Volume m)
    {r : ℝ} (hr : 0 < r) (he : ∀ x v w, k.g x v w = r * m.g x v w) (x : M) :
    volumeDensity k x (basis x) / volumeDensity m x (basis x) = r ^ ((M.dim : ℝ) / 2) := by
  have hp := V.density.positive x (basis x)
  rw [V.metric] at hp
  have eq : gram k x (basis x) = r • gram m x (basis x) := by
    ext i j
    exact he x _ _
  rw [div_eq_iff hp.ne', volumeDensity, eq, Matrix.det_smul, Fintype.card_fin,
    Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul hr.le]
  rw [show (M.dim : ℝ) * (1 / 2) = M.dim / 2 by ring]; rfl

theorem scaled_mass {k m : RiemannianMetric M} (V : Volume m) (W : Volume k)
    {r s : ℝ} (hr : 0 < r) (hs : s < 0)
    (he : ∀ x v w, k.g x v w = r * m.g x v w)
    (hv : W.measure.μ = V.measure.μ.withDensity (fun x =>
      ENNReal.ofReal (volumeDensity k x (basis x) / volumeDensity m x (basis x))))
    (T : ℝ) (f : M → ℝ) :
    massAt W (-s) f = massAt V (T - (T + s/r)) f := by
  simp_rw [scaled_ratio V hr he] at hv
  rw [massAt,hv,withDensity_const,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,← integral_const_mul,massAt]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  unfold density
  rw [show 4 * Real.pi * (T - (T + s/r)) = (4 * Real.pi * -s) / r by ring,
    Real.div_rpow (show 0 ≤ 4 * Real.pi * -s from mul_nonneg (by positivity) (neg_nonneg.mpr hs.le)) hr.le,neg_div,Real.rpow_neg hr.le,div_inv_eq_mul]
  ring

section Gaussian
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → ℝ}
    {c B L : ℝ}

/-- Uniform over spaces whose unit annuli have the same exponential volume bound. -/
def gaussianConstant (B L c : ℝ) :=
  ∑' n : ℕ, (B * Real.exp (L + (L+1)^2 / (4*c))) * Real.exp (-1) ^ n

lemma gaussian_integral (hd : Measurable d) (hn : ∀ x, 0 ≤ d x)
    (hB : 0 < B) (hc : 0 < c)
    (hv : ∀ n : ℕ, μ {x | d x < (n:ℝ) + 1} ≤ ENNReal.ofReal (B * Real.exp (L * (n+1)))) :
    Integrable (fun x => Real.exp (-c * d x ^ 2)) μ ∧
      (∫ x, Real.exp (-c * d x ^ 2) ∂μ) ≤ gaussianConstant B L c := by
  let C := B * Real.exp (L + (L+1)^2 / (4*c))
  let S := fun n : ℕ => {x | d x < (n:ℝ) + 1}
  have hs (n) : MeasurableSet (S n) := measurableSet_lt hd measurable_const
  let a := fun n : ℕ => ENNReal.ofReal (Real.exp (-c * (n:ℝ)^2))
  let F := fun n : ℕ => (S n).indicator (fun _ => a n)
  have hf (n) : AEMeasurable (F n) μ :=
    (measurable_const.indicator (hs n)).aemeasurable
  have sm : Summable (fun n : ℕ => C * Real.exp (-1) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0))).mul_left C
  have hp (n : ℕ) : 0 ≤ C * Real.exp (-1) ^ n := by unfold C; positivity
  have H : (∫⁻ x, ENNReal.ofReal (Real.exp (-c * d x ^ 2)) ∂μ) ≤
      ENNReal.ofReal (gaussianConstant B L c) := by
    refine le_trans (b := ∫⁻ x, ∑' n, F n x ∂μ) (lintegral_mono ?_) ?_
    · intro x
      apply le_trans _ (ENNReal.le_tsum (f := fun n => F n x) ⌊d x⌋₊)
      unfold F
      rw [indicator_of_mem (show x ∈ S ⌊d x⌋₊ from Nat.lt_floor_add_one (d x))]
      apply ENNReal.ofReal_le_ofReal
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (pow_le_pow_left₀ (by positivity) (Nat.floor_le (hn x)) 2) (neg_nonpos.mpr hc.le))
    rw [lintegral_tsum hf,gaussianConstant,ENNReal.ofReal_tsum_of_nonneg hp sm]
    apply ENNReal.tsum_le_tsum
    intro n
    unfold F
    rw [lintegral_indicator_const (hs n)]
    apply le_trans (mul_le_mul_right (hv n) (a n))
    unfold a C
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_nat_mul,mul_assoc,← Real.exp_add,mul_left_comm,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hB.le
    apply Real.exp_le_exp.mpr
    have h : -c * (n:ℝ)^2 + (L+1)*n ≤ (L+1)^2/(4*c) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (2*c*n - (L+1))]
    linarith
  have nn : 0 ≤ᵐ[μ] (fun x => Real.exp (-c * d x ^ 2)) :=
    Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hi : Integrable (fun x => Real.exp (-c * d x ^ 2)) μ :=
    ⟨(measurable_const.mul (hd.pow_const 2)).exp.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal nn).mpr (H.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi nn] at H
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hp)).mp H⟩

theorem gaussian_tails (hd : Measurable d) (hn : ∀ x, 0 ≤ d x)
    (hB : 0 < B) (hc : 0 < c)
    (hv : ∀ n : ℕ, μ {x | d x < (n:ℝ) + 1} ≤ ENNReal.ofReal (B * Real.exp (L * (n+1))))
    {A : ℝ} (hA : 0 < A) {f : X → ℝ} (hf : AEStronglyMeasurable f μ)
    (hp : ∀ x, 0 ≤ f x) (hg : ∀ x, f x ≤ A * Real.exp (-(2*c) * d x ^ 2)) :
    Integrable f μ ∧ ∀ R : ℝ, 0 ≤ R →
      (∫ x in {x | R ≤ d x}, f x ∂μ) ≤
        A * gaussianConstant B L c * Real.exp (-c * R^2) := by
  obtain ⟨hi,hI⟩ := gaussian_integral hd hn hB hc hv
  have hi' : Integrable f μ := by
    apply (hi.const_mul A).mono' hf
    apply Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (hp x)]
    apply (hg x).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))) hA.le
  refine ⟨hi',?_⟩
  intro R hR
  have hs : MeasurableSet {x | R ≤ d x} := measurableSet_le measurable_const hd
  rw [← integral_indicator hs]
  apply le_trans (integral_mono (hi'.indicator hs)
    ((hi.const_mul A).mul_const (Real.exp (-c * R^2))) ?_)
  · rw [integral_mul_const,integral_const_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI hA.le) (Real.exp_pos _).le
  intro x
  by_cases hx : R ≤ d x
  · rw [indicator_of_mem (show x ∈ {x | R ≤ d x} from hx)]
    apply (hg x).trans
    simp only [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hA.le
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hx 2) hc.le]
  · rw [indicator_of_notMem (show x ∉ {x | R ≤ d x} from hx)]
    exact mul_nonneg (mul_nonneg hA.le (Real.exp_pos _).le) (Real.exp_pos _).le

end Gaussian

theorem compact_mass_error {k : RiemannianMetric M} {V : Volume k} {s A c : ℝ}
    {f : M → ℝ} (hb : gaussianBound V p s f A c) {K : Set M} (hk : MeasurableSet K)
    {R : ℝ} (hr : 0 < R) (hcov : {x | distance k p x < ENNReal.ofReal R} ⊆ K) :
    dist (massAt V (-s) f) (∫ x in K, density (-s) f x ∂V.measure.μ) ≤
      A * Real.exp (-c * R^2) := by
  have hn (x : M) : 0 ≤ density (-s) f x := (hb.2.1 x).1.le
  rw [Real.dist_eq,massAt,← integral_add_compl hk hb.1,add_sub_cancel_left,
    abs_of_nonneg (integral_nonneg hn)]
  apply le_trans _ (hb.2.2 R hr)
  exact setIntegral_mono_set hb.1.integrableOn (Eventually.of_forall hn)
    (Eventually.of_forall fun x hx => show ENNReal.ofReal R ≤ distance k p x from le_of_not_gt fun h => hx (hcov h))

theorem integral_limit {N : Manifold} {q : N} {r : ℕ → ℝ} {u : ℕ → ℕ}
    {k : ℕ → ℝ → RiemannianMetric M} {h : ℝ → RiemannianMetric N}
    {W : ∀ j s, Volume (k j s)} {U : ∀ s, Volume (h s)}
    {f : ℝ → N → ℝ} {E : Comparison (A := fun _ => M) q (fun _ => p)}
    (hu : StrictMono u) (hc : covers E k) (he : estimates T r p q W U l f)
    {s : ℝ} (hs : s < 0)
    (proper : ∀ R : ℝ, 0 < R → ∃ K : Set N, IsCompact K ∧
      {x | distance (h s) q x < ENNReal.ofReal R} ⊆ K)
    (localMass : ∀ K : Set N, IsCompact K →
      Tendsto (fun i => ∫ x in E.map (u i) '' K,
        density (-s) (rescaled T r l (u i) s) x ∂(W (u i) s).measure.μ) atTop
        (𝓝 (∫ x in K, density (-s) (f s) x ∂(U s).measure.μ))) :
    Tendsto (fun i => massAt (W (u i) s) (-s) (rescaled T r l (u i) s))
      atTop (𝓝 (massAt (U s) (-s) (f s))) := by
  let : BorelSpace M := ⟨rfl⟩
  let : BorelSpace N := ⟨rfl⟩
  have sub : ({s} : Set ℝ) ⊆ Iio 0 := singleton_subset_iff.mpr hs
  obtain ⟨A,c,_,hc',hlim,hseq⟩ := he {s} isCompact_singleton sub
  have decay : Tendsto (fun R : ℝ => A * Real.exp (-c * R^2)) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).const_mul_atTop hc'
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr hpow)).const_mul A
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he3 : 0 < ε/3 := by positivity
  obtain ⟨R,hR,hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (decay.eventually (gt_mem_nhds he3))).exists
  obtain ⟨K,hK,hcov⟩ := hc {s} isCompact_singleton sub R hR
  obtain ⟨L,hL,hball⟩ := proper R hR
  have hKL := hK.union hL
  have herr := compact_mass_error (hlim s rfl) hKL.measurableSet hR
    (hball.trans subset_union_right)
  filter_upwards [hu.tendsto_atTop.eventually hcov,hu.tendsto_atTop.eventually hseq,
    hu.tendsto_atTop.eventually E.pointedEmbedding,
    hu.tendsto_atTop.eventually (E.exhausts _ hKL),
    Metric.tendsto_nhds.mp (localMass _ hKL) _ he3] with i hi hj hp hd hnear
  have hk := hKL.image_of_continuousOn (hp.2.2.2.1.continuousOn.mono hd)
  have hi' := compact_mass_error (hj s rfl) hk.measurableSet hR
    ((hi.2 s rfl).trans (image_mono subset_union_left))
  rw [dist_comm] at herr
  exact lt_of_le_of_lt (dist_triangle4 _ _ _ _) (add_thirds ε ▸
    add_lt_add (add_lt_add (hi'.trans_lt hsmall) hnear) (herr.trans_lt hsmall))

theorem scaled_distance {k m : RiemannianMetric M} {r : ℝ} (hr : 0 < r)
    (he : ∀ x v w, k.g x v w = r * m.g x v w) (x y : M) :
    distance k x y = ENNReal.ofReal (Real.sqrt r) * distance m x y := by
  have hn := (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hr)).ne'
  have hl (γ : ℝ → M) : length k γ Geometry.unitInterval =
      ENNReal.ofReal (Real.sqrt r) * length m γ Geometry.unitInterval := by
    unfold length
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [he,Real.sqrt_mul hr.le,ENNReal.ofReal_mul (Real.sqrt_nonneg r)]
  simp only [distance,hl,ENNReal.mul_iInf_of_ne hn ENNReal.ofReal_ne_top]

theorem gaussian_of_growth {k : RiemannianMetric M} {V : Volume k}
    {a b c B L D s : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hD : 0 < D)
    (hs : a ≤ -s) (hs' : -s ≤ b)
    (hd : Measurable (fun x => (distance k p x).toReal))
    (hfin : ∀ x, distance k p x ≠ ⊤)
    (hv : ∀ n : ℕ, V.measure.μ {x | distance k p x < ENNReal.ofReal ((n:ℝ) + 1)} ≤
      ENNReal.ofReal (D * Real.exp (L * (n+1))))
    {f : M → ℝ} (hf : AEStronglyMeasurable (density (-s) f) V.measure.μ)
    (hg : ∀ x, c * ((distance k p x).toReal^2 / (-s)) - B ≤ f x) :
    let A := (4 * Real.pi * a) ^ (-(M.dim : ℝ) / 2) * Real.exp B
    let d := c / b / 2
    gaussianBound V p s f (max A (A * gaussianConstant D L d)) d := by
  intro A d
  have hτ := ha.trans_le hs
  have hA : 0 < A := by unfold A; positivity
  have hpos (x : M) : 0 < density (-s) f x := by unfold density; positivity
  have hgauss (x : M) : density (-s) f x ≤
      A * Real.exp (-(2*d) * (distance k p x).toReal^2) := by
    unfold density A
    rw [mul_assoc _ (Real.exp B),← Real.exp_add]
    apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
    · apply Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_left hs (by positivity))
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
    apply Real.exp_le_exp.mpr
    have H := (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sq_nonneg (distance k p x).toReal) hτ hs') hc.le)
    unfold d
    have hx := hg x
    simp only [div_eq_mul_inv] at H hx ⊢
    linarith
  simp_rw [ENNReal.lt_ofReal_iff_toReal_lt (hfin _)] at hv
  obtain ⟨hi,ht⟩ := gaussian_tails hd (fun _ => ENNReal.toReal_nonneg) hD
    (show 0 < d by unfold d; positivity) hv hA hf (fun x => (hpos x).le) hgauss
  refine ⟨hi,fun x => ⟨hpos x,(hgauss x).trans ?_⟩,?_⟩
  · apply mul_le_mul (le_max_left _ _) _ (Real.exp_pos _).le (hA.le.trans (le_max_left _ _))
    apply Real.exp_le_exp.mpr
    have : 0 < d := by unfold d; positivity
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  intro R hR
  simp_rw [ENNReal.ofReal_le_iff_le_toReal (hfin _)]
  exact (ht R hR.le).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

section Blowup
variable {N : Manifold} {q : N} {r : ℕ → ℝ} {u : ℕ → ℕ}
    {k : ℕ → ℝ → RiemannianMetric M} {h : ℝ → RiemannianMetric N}
    {W : ∀ j s, Volume (k j s)} {U : ∀ s, Volume (h s)}
    {f : ℝ → N → ℝ} {E : Comparison (A := fun _ => M) q (fun _ => p)}

lemma eventually_slice (hT : 0 < T) (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop atTop)
    {s : ℝ} (hs : s < 0) :
    ∀ᶠ j in atTop, T+s/r j ∈ Ioo 0 T ∧ s ∈ Ico (-r j*T) 0 := by
  have H := time_limit hr ht T hs
  filter_upwards [H.eventually (Ioo_mem_nhdsLT hT)] with j hj
  change T + s / r j ∈ Ioo 0 T at hj
  have hi : -T < s/r j := by linarith [hj.1]
  exact ⟨hj,by linarith [(lt_div_iff₀ (hr j)).mp hi],hs⟩

def Quadratic (k : RiemannianMetric M) (p : M) (s : ℝ) (f : M → ℝ) (c B : ℝ) :=
  ∀ x, let D := (distance k p x).toReal^2 / (-s)
       c * D - B ≤ f x ∧ f x ≤ B * (1 + D)

theorem quadratic_rescaling [ConnectedSpace M]
    (hr : ∀ j, 0 < r j)
    (hk : ∀ j, ∀ s ∈ Ico (-r j * T) 0, ∀ x v w,
      (k j s).g x v w = r j * (g (T + s / r j)).g x v w)
    {c B : ℝ} (hg : ∀ t ∈ Ioo 0 T, ∀ x ∈ connectedComponent p,
      let D := (distance (g t) p x).toReal ^ 2 / (T-t)
      c * D - B ≤ l t x ∧ l t x ≤ B * (1 + D))
    {s : ℝ} (hs : s < 0) (j : ℕ) (hj : T+s/r j ∈ Ioo 0 T) :
    Quadratic (k j s) p s (rescaled T r l j s) c B := by
  have hi : -T < s/r j := by linarith [hj.1]
  have hjs : s ∈ Ico (-r j*T) 0 := ⟨by linarith [(lt_div_iff₀ (hr j)).mp hi],hs⟩
  intro x
  have h := hg _ hj x (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ x)
  dsimp only [rescaled]
  dsimp only at h
  rw [scaled_distance (hr j) (hk j s hjs),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hr j).le]
  rw [show T - (T + s/r j) = -s/r j by ring,div_div_eq_mul_div,mul_comm _ (r j)] at h
  exact h

theorem quadratic_limit {c B : ℝ} {s : ℝ} (hs : s < 0)
    (hq : ∀ᶠ j in atTop, Quadratic (k j s) p s (rescaled T r l j s) c B)
    (hu : StrictMono u)
    (hd : ∀ x, Tendsto (fun j => (distance (k j s) p (E.map j x)).toReal)
      atTop (𝓝 (distance (h s) q x).toReal))
    (hl : TendstoLocallyUniformlyOn
        (fun i (z : ℝ × N) => rescaled T r l (u i) z.1 (E.map (u i) z.2))
        (fun z => f z.1 z.2) atTop (Iio 0 ×ˢ univ)) :
    Quadratic (h s) q s (f s) c B := by
  intro x
  have hd' := (((hd x).comp hu.tendsto_atTop).pow 2).div_const (-s)
  have hf := hl.tendsto_at (a := (s,x)) ⟨hs,mem_univ x⟩
  constructor
  · apply le_of_tendsto_of_tendsto ((hd'.const_mul c).sub_const B) hf
    filter_upwards [hu.tendsto_atTop.eventually hq] with i hi
    exact (hi _).1
  · apply le_of_tendsto_of_tendsto hf ((hd'.const_add 1).const_mul B)
    filter_upwards [hu.tendsto_atTop.eventually hq] with i hi
    exact (hi _).2

/-- Slice data needed for the Gaussian estimate. The constants D and L
are independent of the radius. -/
def BallGrowth {k : RiemannianMetric M} (V : Volume k) (p : M) (D L : ℝ) :=
  Measurable (fun x => (distance k p x).toReal) ∧ (∀ x, distance k p x ≠ ⊤) ∧
  ∀ n : ℕ, V.measure.μ {x | distance k p x < ENNReal.ofReal ((n:ℝ) + 1)} ≤
      ENNReal.ofReal (D * Real.exp (L * (n+1)))

theorem uniform_estimates {c B : ℝ} (hc : 0 < c)
    (hql : ∀ s < 0, Quadratic (h s) q s (f s) c B)
    (hqj : ∀ j, ∀ s < 0, T+s/r j ∈ Ioo 0 T →
      Quadratic (k j s) p s (rescaled T r l j s) c B)
    (hT : 0 < T) (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop atTop)
    (hl : ∀ s < 0, AEStronglyMeasurable (density (-s) (f s)) (U s).measure.μ)
    (hj : ∀ j, ∀ s < 0, T+s/r j ∈ Ioo 0 T →
      AEStronglyMeasurable (density (-s) (rescaled T r l j s)) (W j s).measure.μ)
    (hv : ∀ I : Set ℝ, IsCompact I → I ⊆ Iio 0 →
      ∃ D L : ℝ, 0 < D ∧ (∀ s ∈ I, BallGrowth (U s) q D L) ∧
      ∀ᶠ j in atTop, ∀ s ∈ I, BallGrowth (W j s) p D L) :
    estimates T r p q W U l f := by
  intro I hI hneg
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1,1,one_pos,one_pos,by simp,by simp⟩
  obtain ⟨a,ha,hmax⟩ := hI.exists_isMaxOn hne continuous_id.continuousOn
  obtain ⟨b,hb,hmin⟩ := hI.exists_isMinOn hne continuous_id.continuousOn
  have ha' : 0 < -a := neg_pos.mpr (hneg ha)
  have hb' : 0 < -b := neg_pos.mpr (hneg hb)
  obtain ⟨D,L,hD,hlv,hjv⟩ := hv I hI hneg
  let d := c / (-b) / 2
  let A := fun n : ℕ => (4 * Real.pi * -a) ^ (-(n : ℝ) / 2) * Real.exp B
  let P := fun n => max (A n) (A n * gaussianConstant D L d)
  have hp : 0 < A N.dim := by unfold A; positivity
  have pad {X : Manifold} {m : RiemannianMetric X} {v : Volume m} {x : X} {s : ℝ}
      {z : X → ℝ} {C : ℝ} (H : gaussianBound v x s z C d)
      (H' : C ≤ max (P N.dim) (P M.dim)) :
      gaussianBound v x s z (max (P N.dim) (P M.dim)) d :=
    ⟨H.1,fun y => ⟨(H.2.1 y).1,(H.2.1 y).2.trans
      (mul_le_mul_of_nonneg_right H' (Real.exp_pos _).le)⟩,fun R hR =>
      (H.2.2 R hR).trans (mul_le_mul_of_nonneg_right H' (Real.exp_pos _).le)⟩
  refine ⟨max (P N.dim) (P M.dim),d,
    hp.trans_le ((le_max_left _ _).trans (le_max_left _ _)),by unfold d; positivity,?_,?_⟩
  · intro s hs
    obtain ⟨hm,hf,hv'⟩ := hlv s hs
    exact pad (gaussian_of_growth ha' hb' hc hD (neg_le_neg (hmax hs))
      (neg_le_neg (hmin hs)) hm hf hv' (hl s (hneg hs))
      (fun x => (hql s (hneg hs) x).1)) (le_max_left _ _)
  filter_upwards [hjv,eventually_slice hT hr ht (s := b) (hneg hb)] with j hvj hbj
  intro s hs
  obtain ⟨hm,hf,hv'⟩ := hvj s hs
  have hs' : s < 0 := hneg hs
  have ht' : T+s/r j ∈ Ioo 0 T :=
    ⟨hbj.1.1.trans_le (add_le_add_right (div_le_div_of_nonneg_right (hmin hs) (hr j).le) _),
      add_lt_of_neg_right _ (div_neg_of_neg_of_pos hs' (hr j))⟩
  exact pad (gaussian_of_growth ha' hb' hc hD (neg_le_neg (hmax hs))
    (neg_le_neg (hmin hs)) hm hf hv' (hj j s hs' ht')
    (fun x => (hqj j s hs' ht' x).1)) (le_max_right _ _)

theorem compact_integral_of_jacobians (hu : StrictMono u) (he : estimates T r p q W U l f)
    (hl : TendstoLocallyUniformlyOn
        (fun i (z : ℝ × N) => rescaled T r l (u i) z.1 (E.map (u i) z.2))
        (fun z => f z.1 z.2) atTop (Iio 0 ×ˢ univ))
    {s : ℝ} (hs : s < 0)
    (hcont : ∀ᶠ j in atTop, Continuous (rescaled T r l j s))
    {K : Set N} (hK : IsCompact K) (hvol : (U s).measure.μ K ≠ ⊤)
    {J : ℕ → N → ℝ} (hJ : TendstoUniformlyOn J (fun _ => 1) atTop K)
    (hm : ∀ᶠ j in atTop, ContinuousOn (J j) K)
    (hchange : ∀ᶠ j in atTop, ∀ F : M → ℝ, Continuous F →
      (∫ x in E.map j '' K, F x ∂(W j s).measure.μ) =
        ∫ y in K, F (E.map j y) * J j y ∂(U s).measure.μ) :
    Tendsto (fun i => ∫ x in E.map (u i) '' K,
        density (-s) (rescaled T r l (u i) s) x ∂(W (u i) s).measure.μ) atTop
        (𝓝 (∫ x in K, density (-s) (f s) x ∂(U s).measure.μ)) := by
  let : BorelSpace N := ⟨rfl⟩
  let : IsFiniteMeasure ((U s).measure.μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hvol⟩
  obtain ⟨i,hi⟩ := E.pointedEmbedding.exists
  have hdim : N.dim = M.dim := hi.1
  have sub : ({s} : Set ℝ) ⊆ Iio 0 := singleton_subset_iff.mpr hs
  obtain ⟨A,c,hA,hc,_,hseq⟩ := he {s} isCompact_singleton sub
  let F := fun j => density (-s) (rescaled T r l j s)
  have hfc : ∀ᶠ j in atTop, Continuous (F j) :=
    hcont.mono fun j hj => continuous_const.mul hj.neg.rexp
  suffices H : Tendsto (fun i => ∫ y in K, F (u i) (E.map (u i) y) * J (u i) y
      ∂(U s).measure.μ) atTop (𝓝 (∫ y in K, density (-s) (f s) y ∂(U s).measure.μ)) by
    apply H.congr'
    filter_upwards [hu.tendsto_atTop.eventually hchange,hu.tendsto_atTop.eventually hfc]
      with i h1 h2
    exact (h1 _ h2).symm
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => A * 2)
  · refine hu.tendsto_atTop.eventually (p := fun j => AEStronglyMeasurable (fun y => F j (E.map j y) * J j y) ((U s).measure.μ.restrict K)) ?_
    filter_upwards [E.pointedEmbedding,E.exhausts K hK,hm,hfc] with j hj hsub hmj hfj
    exact ((hfj.comp_continuousOn (hj.2.2.2.1.continuousOn.mono hsub)).mul hmj
      ).aestronglyMeasurable hK.measurableSet
  · refine hu.tendsto_atTop.eventually (p := fun j => ∀ᵐ y ∂(U s).measure.μ.restrict K, ‖F j (E.map j y) * J j y‖ ≤ A * 2) ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hJ 1 one_pos,hseq] with j hj hgj
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    rw [norm_mul]
    have hp := (hgj s rfl).2.1 (E.map j y)
    have hf : ‖F j (E.map j y)‖ ≤ A := by
      rw [Real.norm_of_nonneg hp.1.le]
      exact hp.2.trans (mul_le_of_le_one_right hA.le
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))))
    have hj' := hj y hy
    rw [Real.dist_eq,abs_lt] at hj'
    exact mul_le_mul hf (by rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith)
      (norm_nonneg _) hA.le
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    have hf := (hl.tendsto_at (a := (s,y)) ⟨hs,mem_univ y⟩).neg.rexp
    have H := (hf.const_mul ((4 * Real.pi * -s) ^ (-(M.dim : ℝ) / 2))).mul
      ((hJ.tendsto_at hy).comp hu.tendsto_atTop)
    rw [mul_one] at H
    unfold density
    rw [hdim]
    exact H

lemma first_exit {K O : Set M} (hk : IsClosed K) (ho : IsOpen O) (hsub : O ⊆ K)
    {γ : ℝ → M} (hc : ContinuousOn γ Geometry.unitInterval)
    (h0 : γ 0 ∈ O) (h1 : γ 1 ∉ K) :
    ∃ t ∈ Ioc (0:ℝ) 1, MapsTo γ (Icc 0 t) K ∧ γ t ∉ O := by
  let S := Geometry.unitInterval ∩ γ ⁻¹' Oᶜ
  have hs : IsCompact S := by
    have hi : IsCompact Geometry.unitInterval := isCompact_Icc
    let : CompactSpace Geometry.unitInterval := isCompact_iff_compactSpace.mp hi
    have HH := (ho.isClosed_compl.preimage (continuousOn_iff_continuous_domRestrict.mp hc)).isCompact
    have eq : S = Subtype.val '' ((Geometry.unitInterval.domRestrict γ) ⁻¹' Oᶜ) := by
      ext t
      exact ⟨fun ht => ⟨⟨t,ht.1⟩,ht.2,rfl⟩,by rintro ⟨u,hu,rfl⟩; exact ⟨u.property,hu⟩⟩
    exact eq.symm ▸ HH.image continuous_subtype_val
  obtain ⟨t,ht,hle⟩ := hs.exists_isLeast ⟨1,⟨zero_le_one,le_rfl⟩,fun h => h1 (hsub h)⟩
  have hp : 0 < t := lt_of_le_of_ne ht.1.1 (by rintro rfl; exact ht.2 h0)
  have hmap : MapsTo γ (Ico 0 t) K := by
    intro a ha
    apply hsub
    by_contra h
    exact ha.2.not_ge (hle ⟨⟨ha.1,ha.2.le.trans ht.1.2⟩,h⟩)
  have HM := hmap.closure_of_continuousOn (hc.mono (by
    rw [closure_Ico hp.ne]; exact Icc_subset_Icc_right ht.1.2))
  rw [closure_Ico hp.ne,hk.closure_eq] at HM
  exact ⟨t,⟨hp,ht.1.2⟩,HM,ht.2⟩

lemma open_image {j : ℕ} (ho : IsOpen (E.map j '' E.domain j))
    (he : Topology.IsEmbedding (fun x : E.domain j => E.map j x.val))
    {O : Set N} (hO : IsOpen O) (hsub : O ⊆ E.domain j) : IsOpen (E.map j '' O) := by
  let e := fun x : E.domain j => E.map j x.val
  have eq : range e = E.map j '' E.domain j := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact ⟨_,y.property,rfl⟩,
      by rintro ⟨y,hy,rfl⟩; exact ⟨⟨y,hy⟩,rfl⟩⟩
  have he' : Topology.IsOpenEmbedding e := ⟨he,eq.symm ▸ ho⟩
  have heq : E.map j '' O = e '' (Subtype.val ⁻¹' O) := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨⟨y,hsub hy⟩,hy,rfl⟩,
      by rintro ⟨y,hy,rfl⟩; exact ⟨_,hy,rfl⟩⟩
  rw [heq]
  exact he'.isOpenMap _ (hO.preimage continuous_subtype_val)

theorem covers_of_path_bounds
    (H : ∀ I : Set ℝ, IsCompact I → I ⊆ Iio 0 → ∀ R : ℝ, 0 < R →
      ∃ K : Set N, IsCompact K ∧ q ∈ interior K ∧
        ∀ᶠ j in atTop, ∀ s ∈ I, ∀ γ : ℝ → M,
          ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 γ Geometry.unitInterval → γ 0 = p →
          ∀ t ∈ Ioc (0:ℝ) 1, MapsTo γ (Icc 0 t) (E.map j '' K) →
          γ t ∉ E.map j '' interior K →
          ENNReal.ofReal R ≤ length (k j s) γ Geometry.unitInterval) :
    covers E k := by
  intro I hi hneg R hr
  obtain ⟨K,hK,hq,hb⟩ := H I hi hneg R hr
  refine ⟨K,hK,?_⟩
  filter_upwards [E.exhausts K hK,E.pointedEmbedding,E.openImage,hb] with j hj he ho h
  refine ⟨hj,?_⟩
  intro s hs x hx
  change distance (k j s) p x < _ at hx
  simp only [distance,iInf_lt_iff] at hx
  obtain ⟨γ,hγ,h0,h1,hl⟩ := hx
  by_contra hn
  have hc := hK.image_of_continuousOn (he.2.2.2.1.continuousOn.mono hj)
  have hop := open_image ho he.2.2.2.2.2 isOpen_interior (interior_subset.trans hj)
  obtain ⟨t,ht,hm,hout⟩ := first_exit hc.isClosed hop (image_mono interior_subset)
    hγ.continuousOn ⟨q,hq,he.2.2.1.trans h0.symm⟩ (by rwa [h1])
  exact hl.not_ge (h s hs γ hγ h0 t ht hm hout)
end Blowup

/-- The singular reduced volume on the original flow is nondecreasing and belongs to (0,1]. -/
theorem monotonicity : Specs.IndexGeometry.GEO12.ReducedLimit.monotonicity := by
  apply monotonicity_of_ordinary LengthGrowth.quadraticBounds OrdinaryDensity.monotone
    OrdinaryDensity.initial Terminal.massBound (@finite_volume) _
    (by intros; apply ordinary_continuous <;> assumption)
  intro M h k m V W hz
  rw [measure_change h V W,hz,withDensity_zero_left]

lemma singular_continuous (h : ClosedTypeI g T) (hl : Singular g T p l)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : Continuous (l t) := by
  obtain ⟨hM,hconn,hT,hg,C,hC⟩ := h
  obtain ⟨b,hb,_,hu,hf⟩ := hl
  have hc := PreconnectedSpace.connectedComponent_eq_univ p
  rw [hc] at hf
  apply continuousOn_univ.mp
  apply (hf.comp (fun x => (t,x)) (t := univ) (fun x _ => ⟨ht,mem_univ _⟩)
    (continuous_const.prodMk continuous_id).continuousOn).continuousOn
  apply Eventually.frequently
  filter_upwards [hu.eventually (lt_mem_nhds ht.2)] with i hi
  have H := ordinary_continuous hM hT hg hC (hb i) ⟨ht.1,hi⟩ p
  rw [hc] at H
  exact H

lemma rescaled_masses {N : Manifold} {q : N} {r : ℕ → ℝ} {u : ℕ → ℕ}
    {k : ℕ → ℝ → RiemannianMetric M} {h : ℝ → RiemannianMetric N}
    {W : ∀ j s, Volume (k j s)} {U : ∀ s, Volume (h s)}
    {f : ℝ → N → ℝ} {E : Comparison (A := fun _ => M) q (fun _ => p)}
    (V : ∀ t, Volume (g t)) (hM : ClosedTypeI g T) (hl : Singular g T p l)
    (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop atTop)
    (hk : ∀ j, ∀ s ∈ Ico (-r j * T) 0, ∀ x v w,
      (k j s).g x v w = r j * (g (T + s / r j)).g x v w)
    (hu : StrictMono u) (hc : covers E k) (he : estimates T r p q W U l f)
    (proper : ∀ s < 0, ∀ R : ℝ, 0 < R → ∃ K : Set N, IsCompact K ∧
      {x | distance (h s) q x < ENNReal.ofReal R} ⊆ K)
    (localMass : ∀ s < 0, ∀ K : Set N, IsCompact K →
      Tendsto (fun i => ∫ x in E.map (u i) '' K,
        density (-s) (rescaled T r l (u i) s) x ∂(W (u i) s).measure.μ) atTop
        (𝓝 (∫ x in K, density (-s) (f s) x ∂(U s).measure.μ))) :
    masses V T r W U l f u := by
  obtain ⟨hm,hb⟩ := monotonicity M g T hM p l hl V
  refine masses_of_convergence hM.2.2.1 hr ht hu hm hb ?_
    (fun s hs => integral_limit hu hc he hs (proper s hs) (localMass s hs))
  intro s hs
  filter_upwards [eventually_slice hM.2.2.1 hr ht hs] with j hj
  exact scaled_mass (V _) (W j s) (hr j) hs (hk j s hj.2)
    (measure_change hM.1 (W j s) (V _)) T _

section Extraction
variable {N : Manifold} {q : N} {r : ℕ → ℝ}
    {k : ℕ → ℝ → RiemannianMetric M} {h : ℝ → RiemannianMetric N}
    {E : Comparison (A := fun _ => M) q (fun _ => p)}

def pullLength (T : ℝ) (r : ℕ → ℝ) (l : ℝ → M → ℝ)
    (E : Comparison (A := fun _ => M) q (fun _ => p)) (j : ℕ) (z : ℝ × N) :=
  rescaled T r l j z.1 (E.map j z.2)

theorem extract_quadratic (hM : ClosedTypeI g T) (hl : Singular g T p l)
    (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop atTop)
    (hk : ∀ j, ∀ s ∈ Ico (-r j * T) 0, ∀ x v w,
      (k j s).g x v w = r j * (g (T + s / r j)).g x v w)
    (hd : ∀ s < 0, ∀ x, Tendsto (fun j => (distance (k j s) p (E.map j x)).toReal)
      atTop (𝓝 (distance (h s) q x).toReal))
    (osc : ∀ z ∈ (Iio 0 ×ˢ univ : Set (ℝ × N)), ∀ ε : ℝ, 0 < ε → ∃ O ∈ 𝓝 z,
      ∀ᶠ j in atTop, ∀ y ∈ O, dist (pullLength T r l E j y) (pullLength T r l E j z) < ε) :
    ∃ (u : ℕ → ℕ) (f : ℝ → N → ℝ) (c B : ℝ), StrictMono u ∧ 0 < c ∧ 0 < B ∧
      TendstoLocallyUniformlyOn (fun i => pullLength T r l E (u i))
        (fun z => f z.1 z.2) atTop (Iio 0 ×ˢ univ) ∧
      (∀ s < 0, Quadratic (h s) q s (f s) c B) ∧
      ∀ j, ∀ s < 0, T+s/r j ∈ Ioo 0 T →
        Quadratic (k j s) p s (rescaled T r l j s) c B := by
  obtain ⟨hm,hcon,hT,hg,C,hC⟩ := hM
  obtain ⟨c,B,hc,hB,H⟩ := Terminal.growth M g T C hm hT hg hC
  have Q := fun j s (hs : s < 0) => quadratic_rescaling hr hk (H p l hl) hs j
  have Q' (s : ℝ) (hs : s < 0) :
      ∀ᶠ j in atTop, Quadratic (k j s) p s (rescaled T r l j s) c B :=
    (eventually_slice hT hr ht hs).mono fun j hj => Q j s hs hj.1
  have bounded : ∀ z ∈ (Iio 0 ×ˢ univ : Set (ℝ × N)), ∃ a b,
      ∀ᶠ j in atTop, pullLength T r l E j z ∈ Icc a b := by
    rintro ⟨s,x⟩ ⟨hs,_⟩
    have hd' := ((hd s hs x).pow 2).div_const (-s)
    let D := (distance (h s) q x).toReal ^ 2 / (-s)
    refine ⟨c*D-B-1,B*(1+D)+1,?_⟩
    filter_upwards [Q' s hs,((hd'.const_mul c).sub_const B).eventually
      (lt_mem_nhds (sub_one_lt _)),((hd'.const_add 1).const_mul B).eventually
      (gt_mem_nhds (lt_add_one _))] with j hj hlo hhi
    exact ⟨hlo.le.trans (hj (E.map j x)).1,(hj (E.map j x)).2.trans hhi.le⟩
  obtain ⟨u,F,hu,hF⟩ := Terminal.extract _ _ bounded osc
  refine ⟨u,fun s x => F (s,x),c,B,hu,hc,hB,hF,?_,Q⟩
  intro s hs
  exact quadratic_limit (f := fun t x => F (t,x)) (E := E) hs (Q' s hs) hu (hd s hs) hF

theorem limit_slice_continuous (hM : ClosedTypeI g T) (hl : Singular g T p l)
    (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop atTop)
    {u : ℕ → ℕ} {f : ℝ → N → ℝ} (hu : StrictMono u)
    (hF : TendstoLocallyUniformlyOn (fun i => pullLength T r l E (u i))
        (fun z => f z.1 z.2) atTop (Iio 0 ×ˢ univ)) {s : ℝ} (hs : s < 0) :
    Continuous (f s) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨j,hj⟩ := (E.exhausts {x} isCompact_singleton).exists
  have hc := hF.comp (fun y => (s,y)) (t := E.domain j) (fun y _ => ⟨hs,mem_univ _⟩)
    (continuous_const.prodMk continuous_id).continuousOn
  have HH : ContinuousOn (f s) (E.domain j) := by
    apply hc.continuousOn
    apply Eventually.frequently
    filter_upwards [hu.tendsto_atTop.eventually E.pointedEmbedding,
      hu.tendsto_atTop.eventually (eventually_slice hM.2.2.1 hr ht hs),
      hu.tendsto_atTop.eventually (eventually_ge_atTop j)] with i hi hi' hji
    exact (singular_continuous hM hl hi'.1).comp_continuousOn
      (hi.2.2.2.1.continuousOn.mono (E.nested hji))
  exact HH.continuousAt ((E.opened j).mem_nhds (hj rfl))

/-- The measure-theoretic part of the limit argument, with geometric
comparison and change of variables isolated from the limit passage. -/
theorem estimates_and_masses (hM : ClosedTypeI g T) (hl : Singular g T p l)
    (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop atTop)
    (hk : ∀ j, ∀ s ∈ Ico (-r j * T) 0, ∀ x v w,
      (k j s).g x v w = r j * (g (T + s / r j)).g x v w)
    (V : ∀ t, Volume (g t)) (W : ∀ j s, Volume (k j s)) (U : ∀ s, Volume (h s))
    {u : ℕ → ℕ} {f : ℝ → N → ℝ} (hu : StrictMono u)
    (hF : TendstoLocallyUniformlyOn (fun i => pullLength T r l E (u i))
        (fun z => f z.1 z.2) atTop (Iio 0 ×ˢ univ))
    {c B : ℝ} (hc : 0 < c)
    (hql : ∀ s < 0, Quadratic (h s) q s (f s) c B)
    (hqj : ∀ j, ∀ s < 0, T+s/r j ∈ Ioo 0 T →
      Quadratic (k j s) p s (rescaled T r l j s) c B)
    (hv : ∀ I : Set ℝ, IsCompact I → I ⊆ Iio 0 →
      ∃ D L : ℝ, 0 < D ∧ (∀ s ∈ I, BallGrowth (U s) q D L) ∧
      ∀ᶠ j in atTop, ∀ s ∈ I, BallGrowth (W j s) p D L)
    (hcov : covers E k)
    (proper : ∀ s < 0, ∀ R : ℝ, 0 < R → ∃ K : Set N, IsCompact K ∧
      {x | distance (h s) q x < ENNReal.ofReal R} ⊆ K)
    (jac : ∀ s < 0, ∀ K : Set N, IsCompact K → (U s).measure.μ K ≠ ⊤ ∧
      ∃ J : ℕ → N → ℝ, TendstoUniformlyOn J (fun _ => 1) atTop K ∧
        (∀ᶠ j in atTop, ContinuousOn (J j) K) ∧
        ∀ᶠ j in atTop, ∀ F : M → ℝ, Continuous F →
          (∫ x in E.map j '' K, F x ∂(W j s).measure.μ) =
            ∫ y in K, F (E.map j y) * J j y ∂(U s).measure.μ) :
    estimates T r p q W U l f ∧ masses V T r W U l f u := by
  let : BorelSpace M := ⟨rfl⟩
  let : BorelSpace N := ⟨rfl⟩
  have he : estimates T r p q W U l f := by
    refine uniform_estimates hc hql hqj hM.2.2.1 hr ht ?_ ?_ hv
    · intro s hs
      exact (continuous_const.mul
        (limit_slice_continuous hM hl hr ht hu hF hs).neg.rexp).aestronglyMeasurable
    · intro j s _ hj
      exact (continuous_const.mul (singular_continuous hM hl hj).neg.rexp).aestronglyMeasurable
  refine ⟨he,rescaled_masses V hM hl hr ht hk hu hcov he proper ?_⟩
  intro s hs K hK
  obtain ⟨hvol,J,hJ,hm,hchange⟩ := jac s hs K hK
  exact compact_integral_of_jacobians (E := E) hu he hF hs
    ((eventually_slice hM.2.2.1 hr ht hs).mono fun _ hj => singular_continuous hM hl hj.1)
    hK hvol hJ hm hchange

end Extraction

section Patches
open Terminal SupportDistribution
variable {n : ℕ} {U W : Set (Z n)} {G : MetricField 1 n} {R D f : Z n → ℝ} {A : ℝ}

lemma extend_weak {F : Z n → ℝ} (hw : Weak W G F) (hsub : W ⊆ U)
    (hz : ∀ z ∉ W, F z = 0) : Weak U G F := by
  have H : ∀ z ∉ W, F z * SupportDistribution.density G z = 0 :=
    fun z h => by rw [hz z h,zero_mul]
  refine ⟨(hw.1.integrable_of_forall_notMem_eq_zero H).integrableOn,?_⟩
  have ht := hw.2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero H] at ht
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z h => H z (fun hz => h (hsub hz)))]
  exact ht

lemma differential_of_compacts (ho : IsOpen U)
    (h : ∀ K, IsCompact K → K ⊆ U → ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧
      Differential W G R D f A) :
    Differential U G R D f A := by
  have H : ∀ z ∈ U, ∃ W ∈ 𝓝 z, IsOpen W ∧ Differential W G R D f A := by
    intro z hz
    obtain ⟨W,hw,hs,_,hd⟩ := h {z} isCompact_singleton (singleton_subset_iff.mpr hz)
    exact ⟨W,hw.mem_nhds (hs rfl),hw,hd⟩
  choose! O hO hop hd using H
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨L,K,hK,hL⟩ := (hd z hz).1 (mem_of_mem_nhds (hO z hz))
    exact ⟨L,K,mem_nhdsWithin_of_mem_nhds
      (by rwa [nhdsWithin_eq_nhds.mpr (hO z hz)] at hK),hL⟩
  · obtain ⟨t,ht,htu,hc⟩ := (IsLindelof.of_coe (s := U)).elim_nhds_subcover O hO
    rw [ae_restrict_iff' ho.measurableSet]
    filter_upwards [(ae_ball_iff ht).mpr (fun i hi =>
      (ae_restrict_iff' (hop i (htu i hi)).measurableSet).mp (hd i (htu i hi)).2.1)] with z hz hzu
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hc hzu)
    exact hz i hi hi'
  intro φ hφ hn
  obtain ⟨W,_,hs,hu,hW⟩ := h (tsupport φ) hφ.1 hφ.2.1
  obtain ⟨h1,h2⟩ := hW.2.2 φ ⟨hφ.1,hs,hφ.2.2.mono hu⟩ (fun z hz => hn z (hu hz))
  have hp (u : Z n → ℝ) (z : Z n) (hz : z ∉ W) :
      SupportDistribution.pairing G u φ z = 0 := by
    have he : slice φ z.1 =ᶠ[𝓝 z.2] fun _ => 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs z) hz)).comp_tendsto
        (g := fun y => (z.1,y)) (continuous_const.prodMk continuous_id).continuousAt
    simp [SupportDistribution.pairing,dx,he.fderiv_eq]
  refine ⟨extend_weak h1 hu ?_,extend_weak h2 hu ?_⟩ <;>
    intro z hz <;> simp [image_eq_zero_of_notMem_tsupport (mt (@hs z) hz),hp _ z hz]

lemma compact_limit_reindex {F : ℕ → Z n → ℝ} (h : CompactLimit U F f)
    {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) : CompactLimit U (F ∘ v) f := by
  intro K hK hsub
  exact fun V hV => hv.eventually (h K hK hsub V hV)

/-- The pullback expression for the rescaled coefficients with the chart
dimension explicit. At n = M.dim this reduces to Terminal.scaledMetric. -/
def rescaledForm {n : ℕ} (g : ℝ → RiemannianMetric M) (T r : ℝ) (e : V n → M) :
    MetricField 1 n := fun z =>
  let L := mfderiv 𝓘(ℝ, V n) M.model e z.2
  Matrix.of fun i j => r * (g (T + z.1 0 / r)).g (e z.2)
    (L (SupportDistribution.e i)) (L (SupportDistribution.e j))

open scoped ContDiff
theorem patch_differential {N : Manifold} {q : N}
    {E : Comparison (A := fun _ => M) q (fun _ => p)}
    {r : ℕ → ℝ} {u : ℕ → ℕ} {f : ℝ → N → ℝ}
    (H : Charts g T A p l) (hr : ∀ j, 0 < r j) (hu : StrictMono u)
    (hl : TendstoLocallyUniformlyOn (fun i => pullLength T r l E (u i))
        (fun z => f z.1 z.2) atTop (Iio 0 ×ˢ univ))
    (hdim : n = M.dim)
    {O : Set (V n)} {I : Set ℝ} (ho : IsOpen O) (hi : IsOpen I) (hn : I ⊆ Iio 0)
    {e : V n → N} (he : ContinuousOn e O)
    (ht : ∀ᶠ j in atTop, ∀ s ∈ I, 0 < T + s / r j)
    (hemb : ∀ᶠ j in atTop,
      MapsTo (E.map j ∘ e) O (connectedComponent p) ∧ InjOn (E.map j ∘ e) O ∧
      ContMDiffOn 𝓘(ℝ, V n) M.model ∞ (E.map j ∘ e) O ∧
      ∀ x ∈ O, Function.Bijective (mfderiv 𝓘(ℝ, V n) M.model (E.map j ∘ e) x))
    {G : MetricField 1 n} {R D : Z n → ℝ} :
    let S : Set (Z n) := ((fun t : V 1 => t 0) ⁻¹' I) ×ˢ O
    Regular S G → ContinuousOn R S → ContinuousOn D S →
    (∀ i j, CompactLimit S (fun k z => rescaledForm g T (r k) (E.map k ∘ e) z i j)
      (fun z => G z i j)) →
    CompactLimit S (fun k z => scalar (g (T + z.1 0 / r k)) (E.map k (e z.2)) / r k) R →
    CompactLimit S (fun k z => Real.sqrt (r k) *
      (distance (g (T + z.1 0 / r k)) p (E.map k (e z.2))).toReal) D →
    Differential S G R D (fun z => f (z.1 0) (e z.2)) A := by
  subst n
  intro S hG hR hD hm hsc hdist
  obtain ⟨m,hmon⟩ := eventually_atTop.mp (hu.tendsto_atTop.eventually (ht.and hemb))
  let v := fun i => u (i+m)
  have hv : Tendsto v atTop atTop := hu.tendsto_atTop.comp (tendsto_add_atTop_nat m)
  refine H O I ho hi hn (r ∘ v) (fun i => E.map (v i) ∘ e) (fun i => hr _)
    (fun i => (hmon (i+m) (Nat.le_add_left _ _)).1)
    (fun i => (hmon (i+m) (Nat.le_add_left _ _)).2) G R D _ hG hR hD
    (fun i j => compact_limit_reindex (hm i j) hv) (compact_limit_reindex hsc hv) ?_ ?_
  · intro K hK hs ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (compact_limit_reindex hdist hv K hK hs) ε hε] with i hi z hz
    have h := hi z hz
    rw [dist_comm,Real.dist_eq,abs_lt] at h
    exact (sub_lt_iff_lt_add'.mp h.2).le
  let P := fun z : Z M.dim => (z.1 0,e z.2)
  have hp : ContinuousOn P S :=
    ((continuous_apply 0).comp continuous_fst).continuousOn.prodMk
      (he.comp continuous_snd.continuousOn (fun _ hz => hz.2))
  have H' := hl.comp P (t := S) (fun _ hz => ⟨hn hz.1,mem_univ _⟩) hp
  intro K hK hs
  have H'' := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (H'.mono hs)
  exact fun V hV => (tendsto_add_atTop_nat m).eventually (H'' V hV)
end Patches
end Mass

section Properness
open SmoothManifolds.AtlasData P202.CompleteExponentialData P202.CompletenessData
open P202.Geometry.CompleteExponentialMinimizers
variable {M : Manifold} {k : RiemannianMetric M}

section Presentation
variable [ConnectedSpace M] {S : SmoothManifold M.dim .euclidean M}
  {m : P202.MetricData.RiemannianMetric S}

lemma complete_presentation (he : ∀ x y, distance k x y = ENNReal.ofReal (lengthDistance m x y))
    (hc : completeMetric k) : LengthMetricComplete m := by
  obtain ⟨d,ht,hd⟩ := lengthDistance_metric m
  let := d.replaceTopology ht.symm
  have hdist (x y : M) : distance k x y = edist x y := by
    rw [he,edist_dist,show dist x y = lengthDistance m x y from hd x y]
  refine ⟨d.replaceTopology ht.symm,rfl,hd,Metric.complete_of_cauchySeq_tendsto ?_⟩
  intro u hu
  obtain ⟨x,hx⟩ := hc u (by simp_rw [hdist]; exact EMetric.cauchySeq_iff.mp hu)
  simp_rw [hdist] at hx
  exact ⟨x,EMetric.tendsto_nhds.mpr hx⟩
end Presentation

section Native
variable [ConnectedSpace M]
lemma proper_distance (k : RiemannianMetric M) (hb : M.model.boundary M = ∅)
    (hc : completeMetric k) :
    (∀ x y : M, distance k x y ≠ ⊤) ∧
    Continuous (fun z : M × M => (distance k z.1 z.2).toReal) ∧
    ∀ p : M, ∀ R : ℝ, IsCompact {x | (distance k p x).toReal ≤ R} := by
  obtain ⟨S,m,C,T,F,e,hto,hfrom,he,hm,hC,_,hF⟩ := Support.Geodesics.boundaryless M k hb
  have h := ReducedBallGrowth.distance_presentation hto hfrom he hm hC hF
  have hcomplete := complete_presentation h hc
  have hproper := ((Support.Geodesics.complete S m C hC).2 hcomplete).1
  have heq (x y : M) : (distance k x y).toReal = lengthDistance m x y := by
    rw [h,ENNReal.toReal_ofReal (lengthDistance_nonneg m x y)]
  simp_rw [heq]
  exact ⟨fun x y => by rw [h]; exact ENNReal.ofReal_ne_top,
    lengthDistance_continuous m,fun p R => (hproper p R).1⟩
end Native
end Properness

section MetricBounds
lemma compact_eventually {ι : Type} {L : Filter ι} {Y : Type} [TopologicalSpace Y] {K : Set Y} (hc : IsCompact K)
    {P : ι → Y → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z : ι × Y in L ×ˢ 𝓝[K] x, P z.1 z.2) :
    ∀ᶠ j in L, ∀ x ∈ K, P j x := by
  have aux (x) (hx : x ∈ K) : ∃ V ∈ 𝓝 x, ∀ᶠ j in L, ∀ y ∈ V, y ∈ K → P j y := by
    obtain ⟨a,ha,b,hb,he⟩ := eventually_prod_iff.mp (h x hx)
    obtain ⟨V,hv,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hb
    exact ⟨V,hv,ha.mono fun j hj y hy hy' => he hj (hs ⟨hy,hy'⟩)⟩
  choose! V hV he using aux
  obtain ⟨t,ht,hcover⟩ := hc.elim_nhds_subcover V hV
  filter_upwards [(eventually_all_finset t).mpr (fun i hi => he i (ht i hi))] with j hj x hx
  obtain ⟨i,hi,hix⟩ := mem_iUnion₂.mp (hcover hx)
  exact hj i hi x hix hx

variable {n : ℕ}
def matrixSquare (g : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :=
  ∑ i, v i * ∑ j, g i j * v j

lemma square_scale (g : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (r : ℝ) :
    matrixSquare g (r • v) = r^2 * matrixSquare g v := by
  simp only [matrixSquare,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma tendsto_square {Y : Type} {L : Filter Y} {F : Y → Matrix (Fin n) (Fin n) ℝ}
    {f : Matrix (Fin n) (Fin n) ℝ} (h : ∀ i j, Tendsto (fun y => F y i j) L (𝓝 (f i j)))
    (v : Fin n → ℝ) :
    Tendsto (fun z : Y × (Fin n → ℝ) => matrixSquare (F z.1) z.2)
      (L ×ˢ 𝓝 v) (𝓝 (matrixSquare f v)) := by
  have hv (i : Fin n) : Tendsto (fun z : Y × (Fin n → ℝ) => z.2 i) (L ×ˢ 𝓝 v)
      (𝓝 (v i)) := ((continuous_apply i).tendsto v).comp tendsto_snd
  exact tendsto_finsetSum _ fun i _ => (hv i).mul (tendsto_finsetSum _ fun j _ =>
    ((h i j).comp tendsto_fst).mul (hv j))

lemma compare_squares {Y : Type} {L : Filter Y} {F H : Y → Matrix (Fin n) (Fin n) ℝ}
    {f : Matrix (Fin n) (Fin n) ℝ} (hp : f.PosDef)
    (hF : ∀ i j, Tendsto (fun y => F y i j) L (𝓝 (f i j)))
    (hH : ∀ i j, Tendsto (fun y => H y i j) L (𝓝 (f i j))) {b : ℝ} (hb : 1 < b) :
    ∀ᶠ y in L, ∀ v, matrixSquare (F y) v ≤ b * matrixSquare (H y) v := by
  let S := Metric.sphere (0 : Fin n → ℝ) 1
  have he : ∀ᶠ z : Y × (Fin n → ℝ) in L ×ˢ 𝓝ˢ S,
      matrixSquare (F z.1) z.2 < b * matrixSquare (H z.1) z.2 := by
    rw [(isCompact_sphere _ _).prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    intro v hv
    have hv' : v ≠ 0 := by rintro rfl; simp at hv
    have pos : 0 < matrixSquare f v := by
      simpa only [star_trivial,matrixSquare,dotProduct,Matrix.mulVec] using
        hp.dotProduct_mulVec_pos hv'
    exact (tendsto_square hF v).eventually_lt ((tendsto_square hH v).const_mul b)
      (lt_mul_of_one_lt_left pos hb)
  filter_upwards [he.curry] with y hy v
  by_cases hz : v = 0
  · simp [hz,matrixSquare]
  have hv : ‖v‖⁻¹ • v ∈ S := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have H' := hy.self_of_nhdsSet _ hv
  rw [square_scale,square_scale,mul_left_comm b] at H'
  exact (lt_of_mul_lt_mul_left H' (sq_nonneg _)).le

lemma moving_squares {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D K : Set X} {G : ℕ → X × ℝ → Matrix (Fin n) (Fin n) ℝ}
    {g : X × ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hs : ∀ i j, smoothLimitOn (D ×ˢ Iio 0) (fun k z => G k z i j) (fun z => g z i j))
    (hc : IsCompact K) (hk : K ⊆ D) {s : ℝ} (ht : s < 0)
    (hp : ∀ x ∈ K, (g (x,s)).PosDef)
    {b : ℝ} (hb : 1 < b) :
    ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 s, ∀ x ∈ K, ∀ v,
      matrixSquare (G z.1 (x,z.2)) v ≤ b * matrixSquare (g (x,s)) v ∧
      matrixSquare (g (x,s)) v ≤ b * matrixSquare (G z.1 (x,z.2)) v := by
  apply compact_eventually hc
  intro x hx
  let L := ((atTop : Filter ℕ) ×ˢ 𝓝 s) ×ˢ 𝓝[K] x
  obtain ⟨I,hI,hi,his⟩ := exists_compact_subset isOpen_Iio (show s ∈ Iio 0 from ht)
  have sub := prod_mono hk his
  have mem : (x,s) ∈ K ×ˢ I := ⟨hx,interior_subset hi⟩
  have hproj : Tendsto (fun z : (ℕ × ℝ) × X => (z.1.1,z.2,z.1.2)) L
      (atTop ×ˢ 𝓝[K ×ˢ I] (x,s)) := by
    rw [nhdsWithin_prod_eq,nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)]
    exact tendsto_fst.fst.prodMk (tendsto_snd.prodMk tendsto_fst.snd)
  have h1 (i j) : Tendsto (fun z : (ℕ × ℝ) × X => G z.1.1 (z.2,z.1.2) i j) L
      (𝓝 (g (x,s) i j)) := (ReducedJacobians.joint_values (hs i j) (hc.prod hI) sub mem).comp hproj
  have h2 (i j) : Tendsto (fun z : (ℕ × ℝ) × X => g (z.2,s) i j) L (𝓝 (g (x,s) i j)) := by
    have H : Tendsto (fun z : (ℕ × ℝ) × X => (z.2,s)) L (𝓝[K ×ˢ I] (x,s)) := by
      rw [nhdsWithin_prod_eq,nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)]
      exact tendsto_snd.prodMk tendsto_const_nhds
    exact (((hs i j).1.continuousOn.mono sub) _ mem).tendsto.comp H
  filter_upwards [compare_squares (F := fun z => G z.1.1 (z.2,z.1.2)) (H := fun z => g (z.2,s))
    (hp x hx) h1 h2 hb,compare_squares (F := fun z => g (z.2,s)) (H := fun z => G z.1.1 (z.2,z.1.2))
    (hp x hx) h2 h1 hb] with z ha hc v
  exact ⟨ha v,hc v⟩
end MetricBounds

section ComparisonEstimates
variable {N M : Manifold} {p : M} {q : N} {E : Comparison (A := fun _ => M) q (fun _ => p)}
  {k : ℕ → ℝ → RiemannianMetric M} {h : ℝ → RiemannianMetric N} {J : ℕ → Set ℝ}

def FormComparison (F : N → M) (g : RiemannianMetric N) (m : RiemannianMetric M)
    (b : ℝ) (x : N) :=
  ∀ v : Tangent N x, let L := mfderiv N.model M.model F x
    m.g (F x) (L v) (L v) ≤ b * g.g x v v ∧
    g.g x v v ≤ b * m.g (F x) (L v) (L v)

lemma form_square {a x : N} {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    (B : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (L : Tangent N x →ₗ[ℝ] Y)
    (w : Model N) :
    matrixSquare (Matrix.of fun i j => B (L (chartFrame a x i)) (L (chartFrame a x j))) w =
    B (L (∑ i, w i • coordField a i x)) (L (∑ i, w i • coordField a i x)) := by
  simp only [matrixSquare,Matrix.of_apply,chartFrame,coordField,map_sum,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,mul_comm]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

lemma chart_comparison (hflow : flowAlong E J k (Iio 0) h)
    {s : ℝ} (hs : s < 0) {b : ℝ} (hb : 1 < b) {a : N} {K : Set N}
    (hc : IsCompact K) (hk : K ⊆ (extChartAt N.model a).source) :
    ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 s, ∀ x ∈ K,
      FormComparison (E.map z.1) (h s) (k z.1 z.2) b x := by
  let e := extChartAt N.model a
  have hI : (Iio (0:ℝ)).Nontrivial := ⟨-1,by norm_num,-2,by norm_num,by norm_num⟩
  let G := fun j (y : Model N × ℝ) => Matrix.of fun i l =>
    pulledCoefficient (E.map j) (k j y.2) a i l y.1
  let g := fun y : Model N × ℝ => Matrix.of fun i l => coefficient (h y.2) a i l y.1
  have hi := hc.image_of_continuousOn ((continuousOn_extChartAt a).mono hk)
  have sub : e '' K ⊆ e.target := image_subset_iff.mpr fun _ hx => e.map_source (hk hx)
  have hp : ∀ y ∈ e '' K, (g (y,s)).PosDef :=
    fun _ hy => OrdinaryChartCalculus.positive (h s) (e.map_target (sub hy))
  filter_upwards [moving_squares (G := G) (g := g) (hflow.2.2 hI a) hi sub hs hp hb]
    with z hz x hx v
  let w : Model N := fun i => TensorCalculus.coframe a i x v
  have hw : ∑ i, w i • coordField a i x = v := TensorCalculus.coframe_span (hk hx) v
  let L := mfderiv N.model M.model (E.map z.1) x
  have e1 : matrixSquare (G z.1 (e x,z.2)) w = (k z.1 z.2).g (E.map z.1 x) (L v) (L v) := by
    simp only [G,pulledCoefficient,e]
    rw [(extChartAt N.model a).left_inv (hk hx)]
    exact (form_square (a := a) ((k z.1 z.2).g (E.map z.1 x)) L.toLinearMap w).trans (by rw [hw]; rfl)
  have e2 : matrixSquare (g (e x,s)) w = (h s).g x v v := by
    simp only [g,coefficient,e]
    rw [(extChartAt N.model a).left_inv (hk hx)]
    exact (form_square (a := a) ((h s).g x) LinearMap.id w).trans (by rw [hw]; rfl)
  have H := hz _ (mem_image_of_mem e hx) w
  rw [e1,e2] at H
  exact H

theorem moving_comparison (hflow : flowAlong E J k (Iio 0) h)
    {s : ℝ} (hs : s < 0) {b : ℝ} (hb : 1 < b) {K : Set N} (hc : IsCompact K) :
    ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 s, ∀ x ∈ K,
      FormComparison (E.map z.1) (h s) (k z.1 z.2) b x := by
  let := SmoothManifolds.TopologicalManifold.locallyCompactSpace N.presentation.topologicalManifold
  apply compact_eventually hc
  intro a _
  obtain ⟨D,hd,ha,hd'⟩ := exists_compact_subset (isOpen_extChartAt_source (I := N.model) a)
    (mem_extChartAt_source a)
  exact ((chart_comparison hflow hs hb hd hd').prod_mk
    (show ∀ᶠ x in 𝓝[K] a, x ∈ D from mem_nhdsWithin_of_mem_nhds
      (mem_interior_iff_mem_nhds.mp ha))).mono (fun z hz => hz.1 z.2 hz.2)

end ComparisonEstimates

open scoped ContDiff

section Inverse
variable {N M : Manifold} {F : N → M} {G : M → N} {x : N}

lemma inverse_smooth (hb : N.model.boundary N = ∅)
    (hd : N.dim = M.dim) (hc : ContMDiffAt N.model M.model ∞ F x)
    (hi : Function.Injective (mfderiv N.model M.model F x))
    (hG : ContinuousAt G (F x)) (he : ∀ᶠ y in 𝓝 x, G (F y) = y) :
    ContMDiffAt M.model N.model ∞ G (F x) := by
  let a := extChartAt N.model x
  let b := extChartAt M.model (F x)
  have hint : N.model.IsInteriorPoint x := by
    apply (N.model.isInteriorPoint_or_isBoundaryPoint x).resolve_right
    change x ∉ N.model.boundary N
    rw [hb]; exact notMem_empty _
  have hr : range N.model ∈ 𝓝 (a x) := mem_interior_iff_mem_nhds.mp hint
  have ht : a.target ∈ 𝓝 (a x) := mem_interior_iff_mem_nhds.mp
    ((N.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ x) (mem_chart_source _ x)).mp hint)
  let f := b ∘ F ∘ a.symm
  let g := a ∘ G ∘ b.symm
  have hf : ContDiffAt ℝ ∞ f (a x) := (contMDiffAt_iff.mp hc).2.contDiffAt hr
  have hj : Function.Injective (fderiv ℝ f (a x)) := by
    unfold mfderiv at hi
    rw [ite_eq_left (hc.mdifferentiableAt (by simp)),fderivWithin_of_mem_nhds hr] at hi
    exact hi
  have hd' : Module.finrank ℝ (Model N) = Module.finrank ℝ (Model M) := by
    simp only [Model,Module.finrank_pi,Fintype.card_fin,hd]
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd'
    (f := (fderiv ℝ f (a x)).toLinearMap)).mp hj
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ f (a x))
    (LinearMap.ker_eq_bot.mpr hj) (LinearMap.range_eq_top.mpr hsur)
  have H : HasFDerivAt f (L : Model N →L[ℝ] Model M) (a x) :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hinv : ∀ᶠ y in 𝓝 (a x), g (f y) = y := by
    have ha : Tendsto a.symm (𝓝 (a x)) (𝓝 x) := by
      have HH := (continuousOn_extChartAt_symm (I := N.model) x).continuousAt ht
      have HH' : Tendsto a.symm (𝓝 (a x)) (𝓝 (a.symm (a x))) := HH.tendsto
      rwa [a.left_inv (mem_extChartAt_source x)] at HH'
    filter_upwards [ht,ha.eventually he,(hc.continuousAt.tendsto.comp ha).eventually
      ((isOpen_extChartAt_source (I := M.model) _).mem_nhds (mem_extChartAt_source (F x)))]
      with y hy h1 h2
    change F (a.symm y) ∈ b.source at h2
    simp only [g,f,Function.comp_apply]
    rw [b.left_inv h2,h1,a.right_inv hy]
  have hgi : ContDiffAt ℝ ∞ g (f (a x)) :=
    (hf.to_localInverse H (by simp)).congr_of_eventuallyEq
      ((hf.hasStrictFDerivAt' H (by simp)).localInverse_unique hinv)
  have heq : f (a x) = b (F x) := by
    simp only [f,Function.comp_apply,a.left_inv (mem_extChartAt_source x)]
  rw [heq] at hgi
  refine contMDiffAt_iff.mpr ⟨hG,?_⟩
  rw [he.self_of_nhds]
  exact hgi.contDiffWithinAt

end Inverse

section LengthComparison
variable {N M : Manifold} {p : M} {q : N} {E : Comparison (A := fun _ => M) q (fun _ => p)}
  {k : ℕ → ℝ → RiemannianMetric M} {h : ℝ → RiemannianMetric N} {J : ℕ → Set ℝ}

lemma smooth_inverse_maps (hb : N.model.boundary N = ∅)
    (E : Comparison (A := fun _ => M) q (fun _ => p)) :
    ∀ᶠ j in atTop, ∃ G : M → N, LeftInvOn G (E.map j) (E.domain j) ∧
      ∀ y ∈ E.map j '' E.domain j, ContMDiffAt M.model N.model 1 G y := by
  let : Nonempty N := ⟨q⟩
  filter_upwards [E.pointedEmbedding,E.openImage] with j hj ho
  have hi : InjOn (E.map j) (E.domain j) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hj.2.2.2.2.2.injective
      (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hxy)
  let G := Function.invFunOn (E.map j) (E.domain j)
  have hinv : LeftInvOn G (E.map j) (E.domain j) := hi.leftInvOn_invFunOn
  refine ⟨G,hinv,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hxn := (E.opened j).mem_nhds hx
  have hG : ContinuousAt G (E.map j x) := by
    rw [ContinuousAt,hinv hx]
    intro A ha
    obtain ⟨V,hv,hopen,hxv⟩ := mem_nhds_iff.mp (inter_mem ha hxn)
    have hs : V ⊆ E.domain j := hv.trans inter_subset_right
    have hu := open_image ho hj.2.2.2.2.2 hopen hs
    apply mem_of_superset (hu.mem_nhds (mem_image_of_mem (E.map j) hxv))
    rintro _ ⟨y,hy,rfl⟩
    change G (E.map j y) ∈ A
    rw [hinv (hs hy)]
    exact (hv hy).1
  exact (inverse_smooth hb hj.1 (hj.2.2.2.1.contMDiffAt hxn) (hj.2.2.2.2.1 x hx) hG
    (mem_of_superset hxn fun _ hy => hinv hy)).of_le (by simp)

open _root_.Manifold (pathELength pathELength_eq_lintegral_mfderivWithin_Icc
  riemannianEDist_le_pathELength pathELength_mono pathELength_congr)

lemma subcurve_distance (g : RiemannianMetric N) {c : ℝ → N} {t : ℝ}
    (ht : 0 ≤ t) (hc : ContMDiffOn 𝓘(ℝ, ℝ) N.model 1 c (Icc 0 t)) :
    distance g (c 0) (c t) ≤ length g c (Icc 0 t) := by
  let : ∀ u : N, ENorm (Tangent N u) := LengthGrowth.tangentENorm g
  let : ∀ u : N, ENormSMulClass ℝ (Tangent N u) := LengthGrowth.normScaling g
  rw [LengthGrowth.distance_eq]
  have H := riemannianEDist_le_pathELength hc rfl rfl ht
  rw [pathELength_eq_lintegral_mfderivWithin_Icc] at H
  exact H

lemma initial_length (g : RiemannianMetric N) {c d : ℝ → N} {t : ℝ}
    (ht : t ≤ 1) (he : EqOn c d (Icc 0 t)) :
    length g c (Icc 0 t) ≤ length g d Geometry.unitInterval := by
  let : ∀ u : N, ENorm (Tangent N u) := LengthGrowth.tangentENorm g
  have H : pathELength N.model c 0 t ≤ pathELength N.model d 0 1 := by
    rw [pathELength_congr he]
    exact pathELength_mono le_rfl ht
  rw [pathELength_eq_lintegral_mfderivWithin_Icc,pathELength_eq_lintegral_mfderivWithin_Icc] at H
  exact H

lemma length_comparison {F : N → M} {g : RiemannianMetric N} {m : RiemannianMetric M}
    {b t : ℝ} (hb : 0 < b) (ht : 0 < t) {c : ℝ → N}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) N.model 1 c (Icc 0 t))
    (hF : ∀ u ∈ Icc 0 t, ContMDiffAt N.model M.model 1 F (c u))
    (he : ∀ u ∈ Icc 0 t, FormComparison F g m (b^2) (c u)) :
    length m (F ∘ c) (Icc 0 t) ≤ ENNReal.ofReal b * length g c (Icc 0 t) ∧
    length g c (Icc 0 t) ≤ ENNReal.ofReal b * length m (F ∘ c) (Icc 0 t) := by
  have hs {x y : ℝ} (h : x ≤ b^2 * y) :
      ENNReal.ofReal (Real.sqrt x) ≤ ENNReal.ofReal b * ENNReal.ofReal (Real.sqrt y) := by
    rw [← ENNReal.ofReal_mul hb.le,← Real.sqrt_sq hb.le,← Real.sqrt_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt h)
  have H (u) (hu : u ∈ Icc 0 t) : velocity (F ∘ c) (Icc 0 t) u =
      mfderiv N.model M.model F (c u) (velocity c (Icc 0 t) u) := by
    exact DFunLike.congr_fun (mfderiv_comp_mfderivWithin u
      ((hF u hu).mdifferentiableAt one_ne_zero)
      ((hc u hu).mdifferentiableWithinAt one_ne_zero)
      (uniqueDiffOn_Icc ht u hu).uniqueMDiffWithinAt) (1 : ℝ)
  unfold length
  constructor <;> rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] <;>
    apply lintegral_mono_ae <;> filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu <;>
    rw [H u hu]
  · exact hs (he u hu _).1
  · exact hs (he u hu _).2

lemma lifted_length {F : N → M} {G : M → N} {g : RiemannianMetric N}
    {m : RiemannianMetric M} {K : Set N} (hinv : LeftInvOn G F K)
    (hG : ∀ y ∈ F '' K, ContMDiffAt M.model N.model 1 G y)
    (hF : ∀ x ∈ K, ContMDiffAt N.model M.model 1 F x)
    {b t : ℝ} (hb : 0 < b) (ht : t ∈ Ioc (0:ℝ) 1)
    (he : ∀ x ∈ K, FormComparison F g m (b^2) x)
    {γ : ℝ → M} (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 γ Geometry.unitInterval)
    (hm : MapsTo γ (Icc 0 t) (F '' K)) :
    distance g (G (γ 0)) (G (γ t)) ≤ ENNReal.ofReal b * length m γ Geometry.unitInterval := by
  have hmap (u) (hu : u ∈ Icc 0 t) : G (γ u) ∈ K ∧ F (G (γ u)) = γ u := by
    obtain ⟨x,hx,h⟩ := hm hu
    rw [← h,hinv hx]
    exact ⟨hx,rfl⟩
  have hc' : ContMDiffOn 𝓘(ℝ, ℝ) N.model 1 (G ∘ γ) (Icc 0 t) :=
    fun u hu => (hG _ (hm hu)).comp_contMDiffWithinAt u
      (hc.mono (Icc_subset_Icc_right ht.2) u hu)
  apply (subcurve_distance g ht.1.le hc').trans
  apply (length_comparison hb ht.1 hc' (fun u hu => hF _ (hmap u hu).1)
    (fun u hu => he _ (hmap u hu).1)).2.trans
  exact mul_le_mul_right (initial_length m ht.2 (fun u hu => (hmap u hu).2)) _

lemma short_curve {m : RiemannianMetric M} {x y : M} {r : ℝ≥0∞}
    (hd : distance m x y < r) :
    ∃ γ : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 γ Geometry.unitInterval ∧
      γ 0 = x ∧ γ 1 = y ∧ length m γ Geometry.unitInterval < r := by
  simpa only [distance,iInf_lt_iff,exists_prop] using hd

lemma short_comparison {g : RiemannianMetric N} {m : RiemannianMetric M}
    {x y : M} {z w : N} {R : ℝ≥0∞} (h : distance m x y < R)
    {b : ℝ} (hb : 0 < b)
    (H : ∀ γ : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 γ Geometry.unitInterval →
      γ 0 = x → γ 1 = y → length m γ Geometry.unitInterval < R →
      distance g z w ≤ ENNReal.ofReal b * length m γ Geometry.unitInterval) :
    distance g z w ≤ ENNReal.ofReal b * distance m x y := by
  rw [mul_comm,← ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hb).ne' ENNReal.ofReal_ne_top]
  apply le_of_forall_gt
  intro r hr
  obtain ⟨γ,hγ,h0,h1,hl⟩ := short_curve (lt_min h hr)
  apply lt_of_le_of_lt _ (lt_min_iff.mp hl).2
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hb).ne' ENNReal.ofReal_ne_top,mul_comm]
  exact H γ hγ h0 h1 (lt_min_iff.mp hl).1

lemma curve_inside {g : RiemannianMetric N} {R : ℝ≥0∞} {γ : ℝ → N}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) N.model 1 γ Geometry.unitInterval)
    (hl : length g γ Geometry.unitInterval < R) {t : ℝ} (ht : t ∈ Geometry.unitInterval) :
    distance g (γ 0) (γ t) < R :=
  lt_of_le_of_lt ((subcurve_distance g ht.1 (hγ.mono (Icc_subset_Icc_right ht.2))).trans
    (initial_length g ht.2 (fun _ _ => rfl))) hl

lemma trapped {F : N → M} {G : M → N} {g : RiemannianMetric N}
    {m : RiemannianMetric M} {K : Set N} (hinv : LeftInvOn G F K)
    (hG : ∀ y ∈ F '' K, ContMDiffAt M.model N.model 1 G y)
    (hF : ∀ x ∈ K, ContMDiffAt N.model M.model 1 F x)
    (hcl : IsClosed (F '' K)) (ho : IsOpen (F '' interior K))
    {b : ℝ} (hb : 0 < b) (he : ∀ x ∈ K, FormComparison F g m (b^2) x)
    {R : ℝ≥0∞} (hk : {x | distance g q x < ENNReal.ofReal b * R} ⊆ interior K)
    (hq : q ∈ interior K) (hp : F q = p)
    {γ : ℝ → M} (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 γ Geometry.unitInterval)
    (h0 : γ 0 = p) (hl : length m γ Geometry.unitInterval < R) :
    MapsTo γ Geometry.unitInterval (F '' K) := by
  intro t ht
  by_contra hn
  have hbase : γ 0 ∈ F '' interior K := ⟨q,hq,hp.trans h0.symm⟩
  let c := fun u : ℝ => γ (min u t)
  have cc : ContinuousOn c Geometry.unitInterval := hc.continuousOn.comp
    (continuous_id.min continuous_const).continuousOn
    (fun _ hu => ⟨le_min hu.1 ht.1,(min_le_right _ _).trans ht.2⟩)
  obtain ⟨u,hu,hm,hout⟩ := first_exit hcl ho (image_mono interior_subset)
    cc (by simpa [c,min_eq_left ht.1] using hbase)
    (by simpa [c,min_eq_right ht.2] using hn)
  have hut : u ≤ t := le_of_not_gt fun h => hn (by
    have H := hm (right_mem_Icc.mpr hu.1.le)
    simpa [c,min_eq_right h.le] using H)
  have HM : MapsTo γ (Icc 0 u) (F '' K) := by
    intro a ha
    simpa [c,min_eq_left (ha.2.trans hut)] using hm ha
  have hh := lifted_length hinv hG hF hb hu he hc HM
  rw [h0,← hp,hinv (interior_subset hq)] at hh
  have hi := hk (show G (γ u) ∈ {x | distance g q x < ENNReal.ofReal b * R} from
    hh.trans_lt (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hb).ne'
      ENNReal.ofReal_ne_top hl))
  obtain ⟨x,hx,hxu⟩ := HM (right_mem_Icc.mpr hu.1.le)
  apply hout
  change γ (min u t) ∈ _
  rw [min_eq_left hut]
  exact ⟨G (γ u),hi,by rw [← hxu,hinv hx]⟩

set_option maxHeartbeats 350000 in
/-- Compare a fixed complete slice to the varying metrics at nearby times.
The short paths needed in the reverse comparison cannot leave the chart. -/
theorem comparison_ball [ConnectedSpace N] (hb : N.model.boundary N = ∅)
    (hflow : flowAlong E J k (Iio 0) h)
    {s : ℝ} (hs : s < 0) (hc : completeMetric (h s))
    {b R : ℝ} (hb1 : 1 < b) (hR : 0 < R) :
    ∃ K : Set N, IsCompact K ∧ ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 s,
      K ⊆ E.domain z.1 ∧
      {y | distance (k z.1 z.2) p y < ENNReal.ofReal R} ⊆ E.map z.1 '' K ∧
      ∀ x : N, b * (distance (h s) q x).toReal < R →
        (distance (k z.1 z.2) p (E.map z.1 x)).toReal ≤ b * (distance (h s) q x).toReal ∧
        (distance (h s) q x).toReal ≤ b * (distance (k z.1 z.2) p (E.map z.1 x)).toReal := by
  obtain ⟨hfin,hcont,hcomp⟩ := proper_distance _ hb hc
  have hb0 : 0 < b := zero_lt_one.trans hb1
  let K := {x | (distance (h s) q x).toReal ≤ b * R}
  have hK : IsCompact K := hcomp q _
  have hball : {x | distance (h s) q x < ENNReal.ofReal b * ENNReal.ofReal R} ⊆ interior K := by
    rw [← ENNReal.ofReal_mul hb0.le]
    have HH : Continuous (fun x : N => (q,x)) := continuous_const.prodMk continuous_id
    have ct := hcont.comp HH
    have ho := isOpen_lt ct (continuous_const (y := b * R))
    have hsub : {x | (distance (h s) q x).toReal < b * R} ⊆ K := fun _ hx =>
      (show _ < b * R from hx).le
    refine subset_trans ?_ (interior_maximal hsub ho)
    exact fun x hx => (ENNReal.lt_ofReal_iff_toReal_lt (hfin q x)).mp hx
  have hq : q ∈ interior K := hball (by
    simp only [mem_ofPred_eq,LengthGrowth.distance_self]
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr hb0,ENNReal.ofReal_pos.mpr hR⟩)
  refine ⟨K,hK,?_⟩
  have hm := moving_comparison hflow hs (show 1 < b^2 by nlinarith) hK
  have HE := (E.exhausts K hK).and (E.pointedEmbedding.and
    (E.openImage.and (smooth_inverse_maps hb E)))
  have HP : Tendsto (Prod.fst : ℕ × ℝ → ℕ) (atTop ×ˢ 𝓝 s) atTop := tendsto_fst
  filter_upwards [HP.eventually HE,hm] with z hz hj
  obtain ⟨hsub,he,ho,G,hinv,hG⟩ := hz
  have hF (x) (hx : x ∈ K) : ContMDiffAt N.model M.model 1 (E.map z.1) x :=
    (he.2.2.2.1.contMDiffAt ((E.opened _).mem_nhds (hsub hx))).of_le (by simp)
  have hG' (y) (hy : y ∈ E.map z.1 '' K) := hG y (image_mono hsub hy)
  have hcl := (hK.image_of_continuousOn (he.2.2.2.1.continuousOn.mono hsub)).isClosed
  have hop := open_image ho he.2.2.2.2.2 isOpen_interior (interior_subset.trans hsub)
  have hi : LeftInvOn G (E.map z.1) K := fun x hx => hinv (hsub hx)
  have safe := fun γ (hγ : ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 γ Geometry.unitInterval)
    (h0 : γ 0 = p) => trapped hi hG' hF hcl hop hb0 hj hball hq he.2.2.1 hγ h0
  refine ⟨hsub,?_,?_⟩
  · intro y hy
    obtain ⟨γ,hγ,h0,h1,hl⟩ := short_curve (m := k z.1 z.2) (x := p) (y := y) hy
    rw [← h1]
    exact safe γ hγ h0 hl ⟨zero_le_one,le_rfl⟩
  intro x hx
  have hx' : distance (h s) q x < ENNReal.ofReal b * ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_mul hb0.le,ENNReal.lt_ofReal_iff_toReal_lt (hfin q x)]
    have hn := ENNReal.toReal_nonneg (a := distance (h s) q x)
    nlinarith
  have hu : distance (k z.1 z.2) p (E.map z.1 x) ≤ ENNReal.ofReal b * distance (h s) q x := by
    apply short_comparison hx' hb0
    intro γ hγ h0 h1 hl
    have hγK (t) (ht : t ∈ Geometry.unitInterval) : γ t ∈ K := by
      have H := curve_inside hγ hl ht
      rw [h0] at H
      exact interior_subset (hball H)
    have hh := length_comparison hb0 zero_lt_one hγ (fun t ht => hF _ (hγK t ht))
      (fun t ht => hj _ (hγK t ht))
    exact le_trans (b := length (k z.1 z.2) (E.map z.1 ∘ γ) Geometry.unitInterval)
      (iInf_le_of_le (E.map z.1 ∘ γ) (iInf_le_of_le
        (show ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 (E.map z.1 ∘ γ) Geometry.unitInterval from
          fun t ht => (hF _ (hγK t ht)).comp_contMDiffWithinAt t (hγ t ht))
        (iInf_le_of_le ((congrArg (E.map z.1) h0).trans he.2.2.1)
        (iInf_le _ (congrArg (E.map z.1) h1))))) hh.1
  have hu' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin q x)) hu
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb0.le] at hu'
  have hne := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin q x)) hu
  have hd := (ENNReal.lt_ofReal_iff_toReal_lt hne).mpr (hu'.trans_lt hx)
  have hv : distance (h s) q x ≤ ENNReal.ofReal b * distance (k z.1 z.2) p (E.map z.1 x) := by
    apply short_comparison hd hb0
    intro γ hγ h0 h1 hl
    have H := lifted_length hi hG' hF hb0 ⟨zero_lt_one,le_rfl⟩ hj hγ (safe γ hγ h0 hl)
    have h0' := (congrArg G (h0.trans he.2.2.1.symm)).trans (hi (interior_subset hq))
    rw [h0',h1,hi (interior_subset (hball hx'))] at H
    exact H
  have hv' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne) hv
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb0.le] at hv'
  exact ⟨hu',hv'⟩

end LengthComparison

section Distances
variable {N M : Manifold} {p : M} {q : N} {E : Comparison (A := fun _ => M) q (fun _ => p)}
  {k : ℕ → ℝ → RiemannianMetric M} {h : ℝ → RiemannianMetric N} {J : ℕ → Set ℝ}

variable [ConnectedSpace N]

theorem covered_balls (hb : N.model.boundary N = ∅)
    (hflow : flowAlong E J k (Iio 0) h) (hc : ∀ s < 0, completeMetric (h s)) :
    covers E k := by
  intro I hI hneg R hr
  have H (s) (hs : s ∈ I) : ∃ K : Set N, IsCompact K ∧
      ∃ V ∈ 𝓝 s, ∀ᶠ j in atTop, ∀ t ∈ V,
        {y | distance (k j t) p y < ENNReal.ofReal R} ⊆ E.map j '' K := by
    obtain ⟨K,hK,H⟩ := comparison_ball hb hflow (hneg hs) (hc s (hneg hs))
      (show (1:ℝ) < 2 by norm_num) hr
    obtain ⟨A,hA,B,hB,H'⟩ := eventually_prod_iff.mp H
    exact ⟨K,hK,{t | B t},hB,hA.mono fun j hj t ht => (H' hj ht).2.1⟩
  choose! K hK V hV hcov using H
  obtain ⟨L,hL,hsub⟩ := hI.elim_nhds_subcover V hV
  have hKL := L.finite_toSet.isCompact_biUnion (fun s hs => hK s (hL s hs))
  refine ⟨_,hKL,?_⟩
  filter_upwards [E.exhausts _ hKL,(eventually_all_finset L).mpr
    (fun s hs => hcov s (hL s hs))] with j hj hj'
  refine ⟨hj,fun s hs => ?_⟩
  obtain ⟨t,ht,hts⟩ := mem_iUnion₂.mp (hsub hs)
  exact (hj' t ht s hts).trans (image_mono (subset_biUnion_of_mem ht))

def pointedRadius (m : ℝ → RiemannianMetric N) (q : N) (z : ℝ × N) :=
  (distance (m z.1) q z.2).toReal

def pulledRadius (k : ℕ → ℝ → RiemannianMetric M)
    (E : Comparison (A := fun _ => M) q (fun _ => p)) (j : ℕ) (z : ℝ × N) :=
  (distance (k j z.1) p (E.map j z.2)).toReal

theorem distance_near_slice (hb : N.model.boundary N = ∅)
    (hflow : flowAlong E J k (Iio 0) h) {s : ℝ} (hs : s < 0) (hc : completeMetric (h s))
    {K : Set N} (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 s, ∀ x ∈ K,
      dist (pulledRadius k E z.1 (z.2,x)) (pointedRadius h q (s,x)) < ε := by
  have hcont := (proper_distance _ hb hc).2.1.comp
    (show Continuous (fun x : N => (q,x)) from continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  let A := |C|+1
  have hA : 0 < A := by unfold A; positivity
  let b := 1 + ε/A
  have h1 : 1 < b := lt_add_of_pos_right _ (div_pos he hA)
  have hb0 : 0 < b := zero_lt_one.trans h1
  obtain ⟨_,_,H⟩ := comparison_ball hb hflow hs hc h1 (mul_pos hb0 hA)
  filter_upwards [H] with z hz x hx
  let d := pointedRadius h q (s,x)
  let d' := pulledRadius k E z.1 (z.2,x)
  have hbound : d < A := by
    have h0 : ‖d‖ ≤ C := hC x hx
    rw [Real.norm_eq_abs] at h0
    exact ((le_abs_self d).trans (h0.trans (le_abs_self _))).trans_lt (lt_add_one _)
  obtain ⟨hup,hlo⟩ := hz.2.2 x (mul_lt_mul_of_pos_left hbound hb0)
  change d' ≤ b * d at hup
  change d ≤ b * d' at hlo
  have Hδ : b * d < d + ε := by
    have H := mul_lt_mul_of_pos_left hbound (div_pos he hA)
    rw [div_mul_cancel₀ _ hA.ne'] at H
    unfold b
    linarith
  change dist d' d < ε
  rw [Real.dist_eq,abs_lt]
  constructor
  · by_cases hle : d' ≤ d
    · linarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr h1.le)]
    · linarith
  · linarith

theorem distance_convergence (hb : N.model.boundary N = ∅)
    (hflow : flowAlong E J k (Iio 0) h) {s : ℝ} (hs : s < 0) (hc : completeMetric (h s))
    (x : N) : Tendsto (fun j => (distance (k j s) p (E.map j x)).toReal)
      atTop (𝓝 (distance (h s) q x).toReal) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  exact (distance_near_slice hb hflow hs hc (isCompact_singleton (x := x)) he).curry.mono
    fun j hj => hj.self_of_nhds x rfl

lemma radius_continuous (hb : N.model.boundary N = ∅)
    (hflow : flowAlong E J k (Iio 0) h) (hc : ∀ s < 0, completeMetric (h s)) :
    ContinuousOn (pointedRadius h q) (Iio 0 ×ˢ univ) := by
  let := SmoothManifolds.TopologicalManifold.locallyCompactSpace N.presentation.topologicalManifold
  rintro ⟨s,x⟩ ⟨hs,_⟩
  obtain ⟨K,hK,hx,_⟩ := exists_compact_subset isOpen_univ (mem_univ x)
  have H := (proper_distance _ hb (hc s hs)).2.1.comp
    (show Continuous (fun y : N => (q,y)) from continuous_const.prodMk continuous_id)
  apply ContinuousAt.continuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε/3 := by positivity
  obtain ⟨A,hA,B,hB,hb'⟩ := eventually_prod_iff.mp (distance_near_slice hb hflow hs (hc s hs) hK he')
  have Hx : ∀ᶠ y in 𝓝 x, dist (pointedRadius h q (s,y)) (pointedRadius h q (s,x)) < ε/3 :=
    Metric.tendsto_nhds.mp (H.tendsto x) _ he'
  rw [nhds_prod_eq]
  filter_upwards [(show ∀ᶠ t in 𝓝 s, B t from hB).and (gt_mem_nhds (show s < 0 from hs)) |>.prod_mk
    (Hx.and (show ∀ᶠ y in 𝓝 x, y ∈ K from mem_interior_iff_mem_nhds.mp hx))] with z hz
  obtain ⟨j,hj,hj'⟩ := (hA.and (Metric.tendsto_nhds.mp
    (distance_convergence hb hflow hz.1.2 (hc _ hz.1.2) z.2) _ he')).exists
  have ht := hb' hj hz.1.1 z.2 hz.2.2
  change dist (pulledRadius k E j z) (pointedRadius h q z) < ε/3 at hj'
  rw [dist_comm] at hj'
  exact (dist_triangle4 _ (pulledRadius k E j z) (pointedRadius h q (s,z.2)) _).trans_lt
    (add_thirds ε ▸ add_lt_add (add_lt_add hj' ht) hz.2.1)

theorem radius_uniform (hb : N.model.boundary N = ∅)
    (hflow : flowAlong E J k (Iio 0) h) (hc : ∀ s < 0, completeMetric (h s)) :
    TendstoLocallyUniformlyOn (pulledRadius k E) (pointedRadius h q) atTop (Iio 0 ×ˢ univ) := by
  let := SmoothManifolds.TopologicalManifold.locallyCompactSpace N.presentation.topologicalManifold
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  rintro ε he ⟨s,x⟩ ⟨hs,_⟩
  obtain ⟨K,hK,hx,_⟩ := exists_compact_subset isOpen_univ (mem_univ x)
  have he' : 0 < ε/3 := by positivity
  obtain ⟨A,hA,B,hB,hb'⟩ := eventually_prod_iff.mp (distance_near_slice hb hflow hs (hc s hs) hK he')
  refine ⟨{t | B t ∧ t < 0} ×ˢ K,mem_nhdsWithin_of_mem_nhds ?_,?_⟩
  · rw [nhds_prod_eq]
    exact prod_mem_prod (inter_mem hB (gt_mem_nhds (show s < 0 from hs))) (mem_interior_iff_mem_nhds.mp hx)
  filter_upwards [hA] with i hi z hz
  have ht := hb' hi hz.1.1 z.2 hz.2
  rw [dist_comm] at ht
  have hneg : z.1 < 0 := hz.1.2
  have hle : dist (pointedRadius h q z) (pointedRadius h q (s,z.2)) ≤ ε/3 := by
    apply le_of_tendsto ((distance_convergence hb hflow hneg (hc _ hneg) z.2).dist
      (tendsto_const_nhds (x := pointedRadius h q (s,z.2))))
    exact hA.mono fun j hj => (hb' hj hz.1.1 z.2 hz.2).le
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hle ht).trans (by linarith))

end Distances

section EquationBounds
variable {N M : Manifold} {p : M} {q : N} {E : Comparison (A := fun _ => M) q (fun _ => p)}
  {k : ℕ → ℝ → RiemannianMetric M} {h : ℝ → RiemannianMetric N} {J : ℕ → Set ℝ}

variable [ConnectedSpace N] {g : ℝ → RiemannianMetric M} {T : ℝ}
  {l : ℝ → M → ℝ} {r : ℕ → ℝ}

lemma compact_rescaling_bounds (hM : ClosedTypeI g T) (hl : Singular g T p l)
    (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop atTop)
    (hk : ∀ j, ∀ s ∈ Ico (-r j * T) 0, ∀ x v w,
      (k j s).g x v w = r j * (g (T + s / r j)).g x v w)
    (hb : N.model.boundary N = ∅) (hflow : flowAlong E J k (Iio 0) h)
    (hc : ∀ s < 0, completeMetric (h s))
    {K : Set (ℝ × N)} (hK : IsCompact K) (hn : K ⊆ Iio 0 ×ˢ univ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, ∀ z ∈ K, T+z.1/r j ∈ Ioo 0 T ∧
      (-z.1)⁻¹ ≤ A ∧ pulledRadius k E j z ≤ A ∧ |pullLength T r l E j z| ≤ A := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · exact ⟨1,one_pos,by simp⟩
  obtain ⟨a,ha,hmax⟩ := hK.exists_isMaxOn hne continuous_fst.continuousOn
  obtain ⟨b,hb',hmin⟩ := hK.exists_isMinOn hne continuous_fst.continuousOn
  have ha' : 0 < -a.1 := neg_pos.mpr (hn ha).1
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    ((radius_uniform hb hflow hc).mono hn)
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn ((radius_continuous hb hflow hc).mono hn)
  obtain ⟨hm,hcon,hT,hg,C,hC⟩ := hM
  obtain ⟨c,B,hc',hB,H⟩ := Terminal.growth M g T C hm hT hg hC
  let L := |D|+1
  have hL : 0 < L := by unfold L; positivity
  let P := B*(1+L^2 / (-a.1))
  have hP : 0 < P := by unfold P; positivity
  refine ⟨(-a.1)⁻¹ + L + P,by positivity,?_⟩
  filter_upwards [eventually_slice hT hr ht (s := b.1) (hn hb').1,
    Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos] with j hj hu' z hz
  have hs : z.1 < 0 := (hn hz).1
  have ht' : T+z.1/r j ∈ Ioo 0 T :=
    ⟨hj.1.1.trans_le (add_le_add_right (div_le_div_of_nonneg_right (hmin hz) (hr j).le) _),
      add_lt_of_neg_right _ (div_neg_of_neg_of_pos hs (hr j))⟩
  have hR : pulledRadius k E j z ≤ L := by
    have h1 := hu' z hz
    rw [Real.dist_eq,abs_lt] at h1
    have h2 := hD z hz
    rw [Real.norm_eq_abs] at h2
    unfold L
    linarith [le_abs_self D,le_abs_self (pointedRadius h q z)]
  have hi := one_div_le_one_div_of_le ha' (neg_le_neg (show z.1 ≤ a.1 from hmax hz))
  rw [one_div,one_div] at hi
  refine ⟨ht',by linarith,by linarith [inv_pos.mpr ha'],?_⟩
  have hz0 : 0 ≤ pulledRadius k E j z := ENNReal.toReal_nonneg
  have hq := quadratic_rescaling hr hk (H p l hl) hs j ht' (E.map j z.2)
  let d := pulledRadius k E j z ^ 2 / (-z.1)
  change c*d-B ≤ pullLength T r l E j z ∧ pullLength T r l E j z ≤ B*(1+d) at hq
  have hd : 0 ≤ d := div_nonneg (sq_nonneg _) (neg_pos.mpr hs).le
  have hd' : d ≤ L^2 / (-a.1) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hz0 hR 2) (neg_pos.mpr hs).le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) ha' (neg_le_neg (hmax hz)))
  have hpb : B ≤ P := by unfold P; nlinarith [mul_nonneg hB.le (hd.trans hd')]
  have hpu : B*(1+d) ≤ P := mul_le_mul_of_nonneg_left (by linarith) hB.le
  rw [abs_le]
  constructor <;> linarith [inv_pos.mpr ha',mul_nonneg hc'.le hd]

lemma compact_equation_bounds (hM : ClosedTypeI g T) (hl : Singular g T p l)
    (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop atTop)
    (hk : ∀ j, ∀ s ∈ Ico (-r j * T) 0, ∀ x v w,
      (k j s).g x v w = r j * (g (T + s / r j)).g x v w)
    (hb : N.model.boundary N = ∅) (hflow : flowAlong E J k (Iio 0) h)
    (hc : ∀ s < 0, completeMetric (h s))
    {K : Set (ℝ × N)} (hK : IsCompact K) (hn : K ⊆ Iio 0 ×ˢ univ)
    {A : ℝ} (hA : 0 < A) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ j in atTop, ∀ z ∈ K,
      let t := T+z.1/r j
      let y := E.map j z.2
      t ∈ Ioo 0 T ∧ |scalar (g t) y / r j| ≤ L ∧
      |l t y / (-z.1)| ≤ L ∧ A * ((Real.sqrt (-z.1))⁻¹ +
        Real.sqrt (r j) * (distance (g t) p y).toReal / (-z.1)) ≤ L := by
  obtain ⟨B,hB,hj⟩ := compact_rescaling_bounds hM hl hr ht hk hb hflow hc hK hn
  obtain ⟨hm,_,hT,hg,C,hC⟩ := hM
  obtain ⟨D,hD,hsc,_⟩ := GrowthContractions.contract M g T C hm hT hg hC
  refine ⟨D*B + B*B + A*(Real.sqrt B+B*B),by positivity,?_⟩
  filter_upwards [hj] with j hj' z hz
  obtain ⟨ht',hi,hd,hl'⟩ := hj' z hz
  have hs : z.1 < 0 := (hn hz).1
  have hp := neg_pos.mpr hs
  have hr' := hr j
  have hjs : z.1 ∈ Ico (-r j*T) 0 := by
    have hi' : -T < z.1 / r j := by linarith [ht'.1]
    exact ⟨by linarith [(lt_div_iff₀ hr').mp hi'],hs⟩
  unfold pulledRadius at hd
  rw [scaled_distance hr' (hk j _ hjs), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hd
  have h₁ := mul_nonneg hD hB.le
  have h₂ := mul_self_nonneg B
  have h₃ := mul_nonneg hA.le (add_nonneg (Real.sqrt_nonneg B) h₂)
  refine ⟨ht',?_,?_,?_⟩
  · rw [abs_div,abs_of_pos hr']
    refine (div_le_div_of_nonneg_right (hsc _ ⟨ht'.1.le,ht'.2⟩ _) hr'.le).trans ?_
    have he : D / (T - (T + z.1 / r j)) / r j = D * (-z.1)⁻¹ := by
        rw [show T - (T + z.1 / r j) = -z.1 / r j by ring, div_div_eq_mul_div]
        field_simp
    linarith [mul_le_mul_of_nonneg_left hi hD]
  · rw [abs_div,abs_of_pos hp,div_eq_mul_inv]
    exact (mul_le_mul hl' hi (inv_nonneg.mpr hp.le) hB.le).trans (by linarith)
  · rw [div_eq_mul_inv, ← Real.sqrt_inv]
    exact (mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt hi)
      (mul_le_mul hd hi (inv_nonneg.mpr hp.le) hB.le)) hA.le).trans (by linarith)

open Terminal SupportDistribution StrongGradient
open scoped NNReal
lemma equation_lipschitz {n : ℕ} {U : Set (Z n)} {x : Z n} {δ L D : ℝ}
    {F : Z n → ℝ} {G : MetricField 1 n}
    (ho : IsOpen U) (hsub : Metric.closedBall x δ ⊆ U)
    (hl : LocallyLipschitzOn U F)
    (hp : ∀ z ∈ U, (G z).PosDef) (hg : ∀ z ∈ U, ∀ i, G z i i ≤ D)
    (he : ∀ᵐ z ∂volume.restrict U,
      Real.sqrt (SupportDistribution.pairing G F F z) ≤ L ∧
      |2 * dt F z - SupportDistribution.pairing G F F z| ≤ L + L) :
    LipschitzOnWith ((L^2 + L + L)/2 + ∑ _ : Fin n, (L^2+D)/2).toNNReal F
      (Metric.ball x δ) := by
  obtain ⟨C,hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall x δ) (hl.mono hsub)
  have hw := Metric.ball_subset_closedBall.trans hsub
  have : (volume : Measure (Z n)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  apply chord_bound Metric.isOpen_ball (convex_ball _ _) (hC.mono Metric.ball_subset_closedBall)
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
    ae_restrict_of_ae_restrict_of_subset hw he,
    ae_restrict_of_ae_restrict_of_subset hw (ae_diff ho hl)] with z hz hq hd
  have H := hp z (hw hz)
  have hn : 0 ≤ SupportDistribution.pairing G F F z := by
    rw [pair_dot]
    simpa using H.inv.posSemidef.dotProduct_mulVec_nonneg (dx (slice F z.1) z.2)
  have hub := (Real.sq_sqrt hn).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hq.1 2)
  refine ⟨hd,fun v => (derivative_bound hd v).trans
    (mul_le_mul_of_nonneg_right (le_trans ?_ (Real.le_coe_toNNReal _)) (norm_nonneg _))⟩
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
  · obtain ⟨h₁,h₂⟩ := abs_le.mp hq.2
    rw [abs_le]
    constructor <;> linarith
  · apply (component_bound H _ i).trans
    rw [← pair_dot]
    exact div_le_div_of_nonneg_right (add_le_add hub (hg z (hw hz) i)) (by norm_num)

open OrdinaryChartCalculus OrdinaryChartSupports OrdinaryDensity LengthFirst

lemma patch_lipschitz (hM : ClosedTypeI g T) (hl : Singular g T p l)
    (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop atTop)
    (hk : ∀ j, ∀ s ∈ Ico (-r j * T) 0, ∀ x v w,
      (k j s).g x v w = r j * (g (T + s / r j)).g x v w)
    (hb : N.model.boundary N = ∅) (hflow : flowAlong E J k (Iio 0) h)
    (hc : ∀ s < 0, completeMetric (h s))
    {K : Set (ℝ × N)} (hK : IsCompact K) (hn : K ⊆ Iio 0 ×ˢ univ)
    {n : ℕ} (hdim : n = M.dim) {ψ : V n → N} {U : Set (Z n)} {x : Z n} {δ D : ℝ}
    (ho : IsOpen U) (hsub : Metric.closedBall x δ ⊆ U)
    (hu : ∀ z ∈ U, (z.1 0,ψ z.2) ∈ K)
    (hd : ∀ᶠ j in atTop, ∀ z ∈ U,
      ContMDiffAt 𝓘(ℝ, V n) M.model ∞ (E.map j ∘ ψ) z.2 ∧
      Function.Bijective (mfderiv 𝓘(ℝ, V n) M.model (E.map j ∘ ψ) z.2) ∧
      ∀ i, rescaledForm g T (r j) (E.map j ∘ ψ) z i i ≤ D) :
    ∃ C : ℝ≥0, ∀ᶠ j in atTop, LipschitzOnWith C
      (fun z : Z n => pullLength T r l E j (z.1 0,ψ z.2)) (Metric.ball x δ) := by
  subst n
  change ∃ C : ℝ≥0, ∀ᶠ j in atTop, LipschitzOnWith C (rescale T (r j) (E.map j ∘ ψ) l)
    (Metric.ball x δ)
  obtain ⟨C,hC⟩ := hM.2.2.2.2
  have hm := hM.1
  have hT := hM.2.2.1
  have hg := hM.2.2.2.1
  obtain ⟨A,hA,H⟩ := Terminal.differential M g T C hm hT hg hC
  obtain ⟨L,_,hL⟩ := compact_equation_bounds hM hl hr ht hk hb hflow hc hK hn hA
  have hll (a) : LocallyLipschitzOn (patch p a T) (lift a l) := by
    have hw : IsOpen (region p a T) :=
      (unpackTime M.dim).toHomeomorph.isOpen_preimage.mp (patch_open hm p a T)
    exact unpack_lip hw (Terminal.regularity M g T C hm hT hg hC p l hl a)
  refine ⟨((L^2 + L + L)/2 + ∑ _ : Fin M.dim, (L^2+D)/2).toNNReal,?_⟩
  filter_upwards [hd,hL] with j hj hLj
  let : ConnectedSpace M := hM.2.1
  have d : ComparisonData p T (r j) (E.map j ∘ ψ) U :=
    ⟨ho,hr j,fun z hz => neg_pos.mpr (hn (hu z hz)).1,fun z hz => (hLj _ (hu z hz)).1.1,
      fun _ _ => by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _,
      fun z hz => (hj z hz).1,fun z hz => (hj z hz).2.1⟩
  have hdiag : ∀ z ∈ U, ∀ i, scaledMetric g T (r j) (E.map j ∘ ψ) z i i ≤ D :=
    fun z hz => (hj z hz).2.2
  apply equation_lipschitz d.isOpen hsub (rescale_lip d hll)
    (rescale_regular d (regular_terminal hm hT hg hC p)).2.1 hdiag
  filter_upwards [ae_restrict_mem d.isOpen.measurableSet,
    rescale_first hm d (H p l hl).1] with z hz hy
  obtain ⟨_,hsc,hf,hb'⟩ := hLj _ (hu z hz)
  obtain ⟨he,hgrad⟩ := scale_point (g := g) (T := T) (hr j) (d.neg z hz)
    ((d.smooth z hz).mdifferentiableAt (by simp)) (d.bij z hz)
    l p A hy.1 hy.2.1 hy.2.2.1 hy.2.2.2
  refine ⟨hgrad.trans hb',?_⟩
  rw [he]
  dsimp only [rescale,tau,Function.comp_apply] at *
  rw [abs_le] at hf hsc ⊢
  constructor <;> linarith

end EquationBounds

section Limit
open scoped NNReal
variable {N M : Manifold} {p : M} {q : N} {E : Comparison (A := fun _ => M) q (fun _ => p)}
  {k : ℕ → ℝ → RiemannianMetric M} {h : ℝ → RiemannianMetric N}
  {g : ℝ → RiemannianMetric M} {T : ℝ} {l : ℝ → M → ℝ} {r : ℕ → ℝ}

section GrowthTransfer
local instance chartBorel (M : Manifold) : MeasurableSpace M := borel M

variable {D L : ℝ} {s : ℝ} {W : ∀ j s, Volume (k j s)} {U : ∀ s, Volume (h s)}

lemma BallGrowth.enlarge {m : RiemannianMetric M} {V : Volume m} {D' : ℝ}
    (hv : BallGrowth V p D L) (hD : D ≤ D') : BallGrowth V p D' L :=
  ⟨hv.1,hv.2.1,fun n => (hv.2.2 n).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le))⟩

/-- Pulling the constant function back gives a lower bound on the volume of
the image. Only a tail of the sequence is needed for each fixed compact. -/
lemma compact_volume_bound {K : Set N} (hK : IsCompact K)
    (hvol : (U s).measure.μ K ≠ ⊤)
    {J : ℕ → N → ℝ} (hJ : TendstoUniformlyOn J (fun _ => 1) atTop K)
    (hcont : ∀ᶠ j in atTop, ContinuousOn (J j) K)
    (hchange : ∀ᶠ j in atTop, ∀ F : M → ℝ, Continuous F →
      (∫ x in E.map j '' K, F x ∂(W j s).measure.μ) =
        ∫ y in K, F (E.map j y) * J j y ∂(U s).measure.μ) :
    ∀ᶠ j in atTop, ((U s).measure.μ K).toReal ≤
      2 * ((W j s).measure.μ (E.map j '' K)).toReal := by
  let : BorelSpace N := ⟨rfl⟩
  let := ReducedJacobians.finite_local (U s)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hJ (1/2) (by norm_num),hcont,hchange]
    with j hj hc he
  have hx : ∀ x ∈ K, (1/2:ℝ) ≤ J j x := by
    intro x hx
    have hh := hj x hx
    rw [Real.dist_eq,abs_lt] at hh
    linarith
  have hle := setIntegral_mono_on (integrableOn_const (C := (1/2:ℝ)) hvol)
    (hc.integrableOn_compact hK) hK.measurableSet hx
  have he' := he (fun _ => 1) continuous_const
  simp only [one_mul,setIntegral_const,smul_eq_mul,mul_one,Measure.real] at he' hle
  linarith

lemma limit_ball_growth (hD : 0 < D)
    (hfin : ∀ x, distance (h s) q x ≠ ⊤)
    (hct : Continuous (fun z : N × N => (distance (h s) z.1 z.2).toReal))
    (hc : ∀ R : ℝ, IsCompact {x | (distance (h s) q x).toReal ≤ R})
    (hd : ∀ K : Set N, IsCompact K → ∀ᶠ j in atTop, ∀ x ∈ K,
      dist (distance (k j s) p (E.map j x)).toReal (distance (h s) q x).toReal < 1)
    (hg : ∀ᶠ j in atTop, BallGrowth (W j s) p D L)
    (hv : ∀ K : Set N, IsCompact K → (U s).measure.μ K ≠ ⊤ ∧
      ∀ᶠ j in atTop, ((U s).measure.μ K).toReal ≤
        2 * ((W j s).measure.μ (E.map j '' K)).toReal) :
    BallGrowth (U s) q (2 * D * Real.exp L) L := by
  let : BorelSpace N := ⟨rfl⟩
  have hdist := hct.comp (show Continuous (fun x : N => (q,x)) from
    continuous_const.prodMk continuous_id)
  refine ⟨hdist.measurable,hfin,?_⟩
  intro n
  let K := {x | (distance (h s) q x).toReal ≤ (n:ℝ)+1}
  have hK : IsCompact K := hc _
  obtain ⟨hf,hv'⟩ := hv K hK
  obtain ⟨j,hj,hdj,hvj⟩ := (hg.and ((hd _ hK).and hv')).exists
  have hsub : {x | distance (h s) q x < ENNReal.ofReal ((n:ℝ)+1)} ⊆ K :=
    fun x hx => ((ENNReal.lt_ofReal_iff_toReal_lt (hfin x)).mp hx).le
  have him : E.map j '' K ⊆
      {x | distance (k j s) p x < ENNReal.ofReal (((n+1:ℕ):ℝ)+1)} := by
    rintro _ ⟨x,hx,rfl⟩
    apply (ENNReal.lt_ofReal_iff_toReal_lt (hj.2.1 _)).mpr
    have hh := hdj x hx
    rw [Real.dist_eq,abs_lt] at hh
    change (distance (h s) q x).toReal ≤ (n:ℝ)+1 at hx
    push_cast
    linarith
  have hup := (measure_mono him).trans (hj.2.2 (n+1))
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
  rw [ENNReal.toReal_ofReal (by positivity)] at hu
  apply (measure_mono hsub).trans
  apply (ENNReal.ofReal_toReal hf).symm.le.trans
  apply ENNReal.ofReal_le_ofReal
  apply hvj.trans
  apply (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans
  push_cast
  rw [show L * ((n:ℝ)+1+1) = L + L * ((n:ℝ)+1) by ring,Real.exp_add]
  exact le_of_eq (by ring)

end GrowthTransfer

open Terminal SupportDistribution OrdinaryChartCalculus

/-- The full negative strip in a single limit chart. -/
def chartStrip (a : N) : Set (Z N.dim) :=
  {z | z.1 0 < 0 ∧ z.2 ∈ (extChartAt N.model a).target}

def chartPoint (a : N) (z : Z N.dim) : ℝ × N :=
  (z.1 0,(extChartAt N.model a).symm z.2)

lemma chartPoint_continuous (a : N) :
    ContinuousOn (chartPoint a) (chartStrip a) :=
  ((continuous_apply 0).comp continuous_fst).continuousOn.prodMk
    ((continuousOn_extChartAt_symm a).comp continuous_snd.continuousOn (fun _ hz => hz.2))

lemma chartPoint_maps (a : N) : MapsTo (chartPoint a) (chartStrip a) (Iio 0 ×ˢ univ) :=
  fun _ hz => ⟨hz.1,mem_univ _⟩

lemma chartPull_limit (a : N) {F : ℕ → ℝ × N → ℝ} {f : ℝ × N → ℝ}
    (hF : TendstoLocallyUniformlyOn F f atTop (Iio 0 ×ˢ univ)) :
    CompactLimit (chartStrip a) (fun j => F j ∘ chartPoint a) (f ∘ chartPoint a) := by
  intro K hK hs
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    ((hF.comp (chartPoint a) (chartPoint_maps a) (chartPoint_continuous a)).mono hs)

lemma chart_regular (hb : N.model.boundary N = ∅)
    (hflow : flowAlong E (fun j => Ico (-r j * T) 0) k (Iio 0) h) (a : N) :
    Regular (chartStrip a) (field h a) := by
  have ht : Continuous (fun z : Z N.dim => z.1 0) := (continuous_apply _).comp continuous_fst
  refine ⟨(isOpen_lt ht continuous_const).inter
    ((ReducedScalarLimit.targetOpen hb a).preimage continuous_snd),
    fun z hz => OrdinaryChartCalculus.positive (h (z.1 0))
      ((extChartAt N.model a).map_target hz.2),?_⟩
  intro i j
  have hI : (Iio (0:ℝ)).Nontrivial := ⟨-1,by norm_num,-2,by norm_num,by norm_num⟩
  have hc : ContDiff ℝ ∞ (fun z : Z N.dim => (z.2,z.1 0)) :=
    contDiff_snd.prodMk ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).comp contDiff_fst)
  exact (hflow.2.2 hI a i j).1.comp hc.contDiffOn (fun _ hz => ⟨hz.2,hz.1⟩)

/-- For a compact set of spatial coordinates, eventually the full comparison
map, expressed in this chart, is a smooth injective local diffeomorphism. -/
lemma chart_embeddings [ConnectedSpace M] (hb : N.model.boundary N = ∅)
    (E : Comparison (A := fun _ => M) q (fun _ => p)) (a : N)
    {O : Set (Model N)} (hc : IsCompact O) (hs : O ⊆ (extChartAt N.model a).target) :
    ∀ᶠ j in atTop,
      let e := E.map j ∘ (extChartAt N.model a).symm
      MapsTo e O (connectedComponent p) ∧ InjOn e O ∧
      ContMDiffOn 𝓘(ℝ, Model N) M.model ∞ e O ∧
      ∀ x ∈ O, Function.Bijective (mfderiv 𝓘(ℝ, Model N) M.model e x) := by
  let c := extChartAt N.model a
  have hK := hc.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono hs)
  filter_upwards [E.pointedEmbedding,E.exhausts _ hK] with j hj hsub
  have hm : MapsTo c.symm O (E.domain j) := fun x hx => hsub (mem_image_of_mem _ hx)
  have hi : InjOn (E.map j) (E.domain j) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hj.2.2.2.2.2.injective
      (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hxy)
  refine ⟨by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mapsTo_univ _ _,
    hi.comp (c.symm.injOn.mono hs) hm,
    hj.2.2.2.1.comp ((contMDiffOn_extChartAt_symm a).mono hs) hm,?_⟩
  intro x hx
  have hF := (hj.2.2.2.1.contMDiffAt ((E.opened j).mem_nhds
    (hm hx))).mdifferentiableAt (by simp)
  have hdim : Module.finrank ℝ (Model N) = Module.finrank ℝ (Model M) := by
    simp only [Model,Module.finrank_pi,Fintype.card_fin,hj.1]
  have inj := hj.2.2.2.2.1 _ (hm hx)
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (mfderiv N.model M.model (E.map j) (c.symm x)).toLinearMap)).mp inj
  obtain ⟨hd,he⟩ := ReducedJacobians.inverse_deriv hb (hs hx)
  rw [mfderiv_comp x hF hd,he]
  exact (show Function.Bijective (mfderiv N.model M.model (E.map j) (c.symm x))
    from ⟨inj,surj⟩).comp (ReducedJacobians.invD (c.map_target (hs hx))).inverse.bijective

lemma chart_coefficient_eq (hb : N.model.boundary N = ∅) (a : N)
    {z : Z N.dim} (hz : z.2 ∈ (extChartAt N.model a).target)
    {F : N → M} (hd : MDifferentiableAt N.model M.model F ((extChartAt N.model a).symm z.2))
    {b : ℝ} {m : RiemannianMetric M}
    (hm : ∀ x v w, m.g x v w = b * (g (T + z.1 0 / b)).g x v w)
    (i j : Fin N.dim) :
    pulledCoefficient F m a i j z.2 = rescaledForm g T b (F ∘ (extChartAt N.model a).symm) z i j := by
  obtain ⟨hc,he⟩ := ReducedJacobians.inverse_deriv hb hz
  unfold pulledCoefficient rescaledForm
  simp only [Matrix.of_apply,Function.comp_apply,mfderiv_comp z.2 hd hc,he,
    hm,ReducedJacobians.frame_eq,ReducedJacobians.unitVec,Pi.basisFun_apply,SupportDistribution.e]
  rfl

lemma chart_metric_limit
    (hk : ∀ j, ∀ s ∈ Ico (-r j * T) 0, ∀ x v w,
      (k j s).g x v w = r j * (g (T + s / r j)).g x v w)
    (hb : N.model.boundary N = ∅)
    (hflow : flowAlong E (fun j => Ico (-r j * T) 0) k (Iio 0) h) (a : N) (i j : Fin N.dim) :
    CompactLimit (chartStrip a)
      (fun m z => rescaledForm g T (r m) (E.map m ∘ (extChartAt N.model a).symm) z i j)
      (fun z => field h a z i j) := by
  intro K hK hs
  let P := fun z : Z N.dim => (z.2,z.1 0)
  have hp : Continuous P := continuous_snd.prodMk ((continuous_apply _).comp continuous_fst)
  have hI : (Iio (0:ℝ)).Nontrivial := ⟨-1,by norm_num,-2,by norm_num,by norm_num⟩
  have hsub : P '' K ⊆ (extChartAt N.model a).target ×ˢ Iio 0 := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨(hs hz).2,(hs hz).1⟩
  have hlim := ReducedJacobians.smooth_values (hflow.2.2 hI a i j) (hK.image hp) hsub
  have hlim' := (hlim.comp P).mono (show K ⊆ P ⁻¹' (P '' K) from subset_preimage_image _ _)
  have him := hK.image_of_continuousOn ((chartPoint_continuous a).mono hs)
  have ht := hflow.1 _ (him.image continuous_fst)
    (by rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩; exact (hs hz).1)
  apply hlim'.congr
  filter_upwards [E.pointedEmbedding,E.exhausts _ (him.image continuous_snd),ht] with m hm he ht'
  intro z hz
  have hz' := mem_image_of_mem (chartPoint a) hz
  have hy := he (mem_image_of_mem Prod.snd hz')
  exact chart_coefficient_eq hb a (hs hz).2
    ((hm.2.2.2.1.contMDiffAt ((E.opened m).mem_nhds hy)).mdifferentiableAt (by simp))
    (hk m _ (ht' (mem_image_of_mem Prod.fst hz'))) i j

variable [ConnectedSpace N]

lemma local_lipschitz (hM : ClosedTypeI g T) (hl : Singular g T p l)
    (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop atTop)
    (hk : ∀ j, ∀ s ∈ Ico (-r j * T) 0, ∀ x v w,
      (k j s).g x v w = r j * (g (T + s / r j)).g x v w)
    (hb : N.model.boundary N = ∅)
    (hflow : flowAlong E (fun j => Ico (-r j * T) 0) k (Iio 0) h)
    (hc : ∀ s < 0, completeMetric (h s))
    (a : N) {z : Z N.dim} (hz : z ∈ chartStrip a) :
    ∃ W ∈ 𝓝 z, ∃ C : ℝ≥0, ∀ᶠ j in atTop,
      LipschitzOnWith C (pullLength T r l E j ∘ chartPoint a) W := by
  let : ConnectedSpace M := hM.2.1
  have hg := chart_regular hb hflow a
  obtain ⟨K,hK,hzK,hs⟩ := exists_compact_subset hg.1 hz
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hzK)
  have hproj : Prod.snd '' K ⊆ (extChartAt N.model a).target := by
    rintro _ ⟨y,hy,rfl⟩
    exact (hs hy).2
  obtain ⟨O,hO,hKO,hO'⟩ := exists_compact_between (hK.image continuous_snd)
    (ReducedScalarLimit.targetOpen hb a) hproj
  have hmetric := chart_metric_limit hk hb hflow a
  choose B hB using fun i => Terminal.eventual_bound hK (hmetric i i K hK hs)
    ((hg.2.2 i i).continuousOn.mono hs)
  obtain ⟨D,hD⟩ := (finite_range B).bddAbove
  have him := hK.image_of_continuousOn ((chartPoint_continuous a).mono hs)
  have hn : chartPoint a '' K ⊆ Iio 0 ×ˢ univ := by
    rintro _ ⟨y,hy,rfl⟩
    exact chartPoint_maps a (hs hy)
  obtain ⟨_,hj⟩ := E.pointedEmbedding.exists
  refine ⟨Metric.ball z δ,Metric.ball_mem_nhds z hδ,
    patch_lipschitz hM hl hr ht hk hb hflow hc him hn hj.1
      (ψ := (extChartAt N.model a).symm) (D := D) isOpen_interior hsub
      (fun y hy => mem_image_of_mem (chartPoint a) (interior_subset hy)) ?_⟩
  filter_upwards [chart_embeddings hb E a hO hO',eventually_all.mpr hB] with j he hb' y hy
  have hmem := hKO (mem_image_of_mem Prod.snd (interior_subset hy))
  refine ⟨he.2.2.1.contMDiffAt (mem_interior_iff_mem_nhds.mp hmem),
    he.2.2.2 _ (interior_subset hmem),fun i => ?_⟩
  exact (le_abs_self _).trans ((hb' i y (interior_subset hy)).trans (hD (mem_range_self i)))

theorem oscillation (hM : ClosedTypeI g T) (hl : Singular g T p l)
    (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop atTop)
    (hk : ∀ j, ∀ s ∈ Ico (-r j * T) 0, ∀ x v w,
      (k j s).g x v w = r j * (g (T + s / r j)).g x v w)
    (hb : N.model.boundary N = ∅)
    (hflow : flowAlong E (fun j => Ico (-r j * T) 0) k (Iio 0) h)
    (hc : ∀ s < 0, completeMetric (h s)) :
    ∀ z ∈ (Iio 0 ×ˢ univ : Set (ℝ × N)), ∀ ε : ℝ, 0 < ε → ∃ O ∈ 𝓝 z,
      ∀ᶠ j in atTop, ∀ y ∈ O, dist (pullLength T r l E j y) (pullLength T r l E j z) < ε := by
  rintro ⟨s,a⟩ ⟨hs,_⟩ ε hε
  let c := extChartAt N.model a
  let P := fun y : ℝ × N => ((fun _ : Fin 1 => y.1),c y.2)
  have ha : a ∈ c.source := mem_extChartAt_source a
  have hz : P (s,a) ∈ chartStrip a := ⟨hs,c.map_source ha⟩
  have hp : ContinuousAt P (s,a) :=
    (continuous_pi (fun _ => continuous_fst)).continuousAt.prodMk
      ((continuousAt_extChartAt (I := N.model) a).tendsto.comp (continuous_snd.tendsto (s,a)))
  obtain ⟨W,hW,C,hC⟩ := local_lipschitz hM hl hr ht hk hb hflow hc a hz
  have ht' : Tendsto (fun y => (C : ℝ) * dist (P y) (P (s,a))) (𝓝 (s,a)) (𝓝 0) := by
    simpa using (hp.tendsto.dist (tendsto_const_nhds (x := P (s,a)))).const_mul (C : ℝ)
  have inv (y : ℝ × N) (hy : y.2 ∈ c.source) : chartPoint a (P y) = y := by
    change (y.1,c.symm (c y.2)) = y
    rw [c.left_inv hy]
  have hO : ∀ᶠ y in 𝓝 (s,a),
      y.2 ∈ c.source ∧ P y ∈ W ∧ (C : ℝ) * dist (P y) (P (s,a)) < ε := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := N.model) a).mem_nhds ha),
      hp.preimage_mem_nhds hW,ht'.eventually (gt_mem_nhds hε)] with y hy hy' hdist
    exact ⟨hy,hy',hdist⟩
  refine ⟨_,hO,?_⟩
  filter_upwards [hC] with j hj y hy
  have H := hj.dist_le_mul (P y) hy.2.1 _ (mem_of_mem_nhds hW)
  rw [Function.comp_apply,Function.comp_apply,inv y hy.1,inv (s,a) ha] at H
  exact H.trans_lt hy.2.2

lemma chart_radius_limit
    (hr : ∀ j, 0 < r j)
    (hk : ∀ j, ∀ s ∈ Ico (-r j * T) 0, ∀ x v w,
      (k j s).g x v w = r j * (g (T + s / r j)).g x v w)
    (hb : N.model.boundary N = ∅)
    (hflow : flowAlong E (fun j => Ico (-r j * T) 0) k (Iio 0) h)
    (hc : ∀ s < 0, completeMetric (h s)) (a : N) :
    CompactLimit (chartStrip a)
      (fun j z => Real.sqrt (r j) *
        (distance (g (T + z.1 0 / r j)) p (E.map j ((extChartAt N.model a).symm z.2))).toReal)
      (lift a fun s x => (distance (h s) q x).toReal) := by
  intro K hK hs
  have H := chartPull_limit a (radius_uniform hb hflow hc) K hK hs
  have ht : Continuous (fun z : Z N.dim => z.1 0) := (continuous_apply _).comp continuous_fst
  have hI := hflow.1 _ (hK.image ht) (by rintro _ ⟨z,hz,rfl⟩; exact (hs hz).1)
  apply H.congr
  filter_upwards [hI] with j hj
  intro z hz
  change (distance (k j (z.1 0)) p (E.map j ((extChartAt N.model a).symm z.2))).toReal = _
  rw [scaled_distance (hr j) (hk j _ (hj (mem_image_of_mem _ hz))),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

lemma compact_times (hT : 0 < T) (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop atTop)
    {I : Set ℝ} (hI : IsCompact I) (hneg : I ⊆ Iio 0) :
    ∀ᶠ j in atTop, ∀ s ∈ I, 0 < T + s / r j := by
  rcases I.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨a,ha,hmin⟩ := hI.exists_isMinOn hne continuous_id.continuousOn
  filter_upwards [eventually_slice hT hr ht (s := a) (hneg ha)] with j hj s hs
  exact hj.1.1.trans_le (add_le_add_right (div_le_div_of_nonneg_right (hmin hs) (hr j).le) _)

/-- Apply the pointed strong-gradient result in the original comparison
charts. For each compact test support we may discard a separate finite prefix. -/
theorem limit_identities (hM : ClosedTypeI g T) (hl : Singular g T p l)
    (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop atTop)
    (hk : ∀ j, ∀ s ∈ Ico (-r j * T) 0, ∀ x v w,
      (k j s).g x v w = r j * (g (T + s / r j)).g x v w)
    (hb : N.model.boundary N = ∅) (hh : IsFlow h (Iio 0))
    (hc : ∀ s < 0, completeMetric (h s))
    (hflow : flowAlong E (fun j => Ico (-r j * T) 0) k (Iio 0) h)
    {u : ℕ → ℕ} {f : ℝ → N → ℝ} (hu : StrictMono u)
    (hF : TendstoLocallyUniformlyOn (fun i => pullLength T r l E (u i))
        (fun z => f z.1 z.2) atTop (Iio 0 ×ˢ univ)) :
    identities h q f := by
  let : ConnectedSpace M := hM.2.1
  obtain ⟨C,hC⟩ := hM.2.2.2.2
  obtain ⟨A,hA,H⟩ := Terminal.pointed M g T C hM.1 hM.2.2.1 hM.2.2.2.1 hC
  obtain ⟨hsc,hR⟩ := ReducedScalarLimit.convergence M g T hM p l hl r hr ht k hk
    N q h inferInstance hb hh hc E hflow
  obtain ⟨_,hj⟩ := E.pointedEmbedding.exists
  refine ⟨A,hA,fun a => ?_⟩
  have hg := chart_regular hb hflow a
  apply differential_of_compacts hg.1
  intro K hK hs
  have htime : Continuous (fun z : Z N.dim => z.1 0) := (continuous_apply _).comp continuous_fst
  obtain ⟨I,hI,hKI,hI'⟩ := exists_compact_between (hK.image htime) (isOpen_Iio (a := (0:ℝ)))
    (by rintro _ ⟨z,hz,rfl⟩; exact (hs hz).1)
  obtain ⟨O,hO,hKO,hO'⟩ := exists_compact_between (hK.image continuous_snd)
    (ReducedScalarLimit.targetOpen hb a) (by rintro _ ⟨z,hz,rfl⟩; exact (hs hz).2)
  let W : Set (Z N.dim) := ((fun t : V 1 => t 0) ⁻¹' interior I) ×ˢ interior O
  have ho : IsOpen W := (isOpen_interior.preimage (continuous_apply _)).prod isOpen_interior
  have hw : W ⊆ chartStrip a := fun _ hz =>
    ⟨hI' (interior_subset hz.1),hO' (interior_subset hz.2)⟩
  refine ⟨W,ho,fun z hz => ⟨hKI (mem_image_of_mem _ hz),hKO (mem_image_of_mem _ hz)⟩,hw,?_⟩
  have hG : Regular W (field h a) := ⟨ho,fun z hz => hg.2.1 z (hw hz),
    fun i j => (hg.2.2 i j).mono hw⟩
  have hR' := (hR.comp (chartPoint_continuous a) (chartPoint_maps a)).mono hw
  have hD := ((radius_continuous hb hflow hc).comp
    (chartPoint_continuous a) (chartPoint_maps a)).mono hw
  refine patch_differential (H p l hl) hr hu hF hj.1 (O := interior O) (I := interior I)
    isOpen_interior isOpen_interior (interior_subset.trans hI')
    ((continuousOn_extChartAt_symm a).mono (interior_subset.trans hO')) ?_ ?_
    hG hR' hD ?_ ?_ ?_
  · exact (compact_times hM.2.2.1 hr ht hI hI').mono fun _ ht s hs => ht s (interior_subset hs)
  · filter_upwards [chart_embeddings hb E a hO hO'] with j he
    exact ⟨he.1.mono_left interior_subset,he.2.1.mono interior_subset,
      he.2.2.1.mono interior_subset,fun x hx => he.2.2.2 x (interior_subset hx)⟩
  · exact fun i j K' hc' hs' => chart_metric_limit hk hb hflow a i j K' hc' (hs'.trans hw)
  · exact fun K' hc' hs' => chartPull_limit a hsc K' hc' (hs'.trans hw)
  · exact fun K' hc' hs' => chart_radius_limit hr hk hb hflow hc a K' hc' (hs'.trans hw)

set_option maxHeartbeats 350000 in
/-- Extract the limiting length, its weak identities and Gaussian estimates,
and identify its mass on every negative slice with the terminal reduced volume. -/
theorem extraction : Specs.IndexGeometry.GEO12.ReducedLimit.extraction := by
  intro M g T hM p l hl r hr ht k hk N q h hN hb hh hc E hflow
  have hcov := covered_balls hb hflow hc
  have hd := fun s (hs : s < 0) => distance_convergence hb hflow hs (hc s hs)
  obtain ⟨u,f,c,B,hu,hc',_,hF,hql,hqj⟩ := extract_quadratic (h := h) (E := E)
    hM hl hr ht hk hd (oscillation hM hl hr ht hk hb hflow hc)
  have hid := limit_identities hM hl hr ht hk hb hh hc hflow hu hF
  let V : ∀ t, Volume (g t) :=
    fun t => (ReducedVolumes.existsVolume M hM.2.1 hM.1.2 (g t)).some
  let W : ∀ j s, Volume (k j s) :=
    fun j s => (ReducedVolumes.existsVolume M hM.2.1 hM.1.2 (k j s)).some
  let U : ∀ s, Volume (h s) :=
    fun s => (ReducedVolumes.existsVolume N hN hb (h s)).some
  have jac := ReducedJacobians.jacobians M g T hM p l hl r hr ht k hk
    N q h hN hb hh hc E hflow W U
  refine ⟨hcov,u,f,hu,hF,hid,V,W,U,
    estimates_and_masses hM hl hr ht hk V W U hu hF hc' hql hqj ?_ hcov ?_ jac⟩
  · intro I hI hn
    obtain ⟨D,L,hD,hg⟩ := ReducedBallGrowth.bounds M g T hM p l hl r hr ht k hk
      N q h hN hb hh hc E hflow W I hI hn
    -- A radius increase of one and a Jacobian lower bound of 1/2 suffice
    -- for every fixed limit ball with a common constant on the time set.
    refine ⟨max D (2*D*Real.exp L),L,hD.trans_le (le_max_left _ _),?_,?_⟩
    · intro s hs
      have hs' : s < 0 := hn hs
      obtain ⟨hfin,hct,hpr⟩ := proper_distance _ hb (hc s hs')
      refine BallGrowth.enlarge (D := 2*D*Real.exp L) ?_ (le_max_right _ _)
      refine limit_ball_growth (E := E) (W := W) (U := U) (s := s) (L := L) hD (hfin q)
        hct (hpr q) ?_
        (hg.mono fun j hj => hj s hs) ?_
      · intro K hK
        exact (distance_near_slice hb hflow hs' (hc s hs') hK one_pos).curry.mono
          fun j hj => hj.self_of_nhds
      intro K hK
      obtain ⟨hf,J,hJ,hcont,hchange⟩ := jac s hs' K hK
      exact ⟨hf,compact_volume_bound (s := s) (E := E) (W := W) (U := U) hK hf hJ hcont hchange⟩
    filter_upwards [hg] with j hj s hs
    exact BallGrowth.enlarge (D := D) (hj s hs) (le_max_left _ _)
  intro s hs R _
  obtain ⟨hfin,_,hpr⟩ := proper_distance _ hb (hc s hs)
  exact ⟨_,hpr q R,fun x hx => ((ENNReal.lt_ofReal_iff_toReal_lt (hfin q x)).mp hx).le⟩

end Limit
end IndexGeometry.GEO12.ReducedLimit
