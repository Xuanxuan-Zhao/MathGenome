import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EntropyReverseHeat
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_03
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC06_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Maximum

noncomputable section
open scoped Manifold ContDiff
open MeasureTheory Set Filter Topology
namespace IndexGeometry.GEO12.ReverseHeat
open Geometry RicciFlow MetricVariation Transport.Native HeatIdentity EntropyProof
local instance (M : Manifold) : MeasurableSpace M := borel M
variable {M : Manifold} {t : ℝ} {g : ℝ → RiemannianMetric M}
set_option maxHeartbeats 1200000

/-- Spatial comparison uses straight lines in an extended chart. Closedness puts the chart centre in the interior of its target. -/
def line (x : M) (v : Tangent M x) (r : ℝ) :=
  extChartAt M.model x x + r • components x x v

def curve (x : M) (v : Tangent M x) (r : ℝ) :=
  (extChartAt M.model x).symm (line x v r)

@[simp] lemma start (x : M) (v : Tangent M x) : curve x v 0 = x := by
  simp only [curve, line, zero_smul, add_zero, (extChartAt M.model x).left_inv
    (mem_extChartAt_source x)]

lemma along (hM : Closed M) (x : M) (v : Tangent M x) {f : M → ℝ}
    (hf : ScalarOn M (extChartAt M.model x).source f) :
    ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (f ∘ curve x v)
      (d f (curve x v r) (extend x v (curve x v r))) r := by
  let e := extChartAt M.model x
  have hl (r : ℝ) : HasDerivAt (line x v) (components x x v) r := by
    have h := ((hasDerivAt_id' r).smul_const (components x x v)).const_add (e x)
    rw [one_smul] at h
    exact h
  have ht : e.target ∈ 𝓝 (line x v 0) := by
    simp only [line, zero_smul, add_zero]
    exact SymbolRules.chartTarget hM (mem_extChartAt_source x)
  filter_upwards [(hl 0).continuousAt.preimage_mem_nhds ht] with r hr
  let y := curve x v r
  have hy : y ∈ e.source := e.map_target hr
  have he : e y = line x v r := e.right_inv hr
  have hf' : ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ f (e.symm (e y)) := by
    rw [e.left_inv hy]
    exact hf.contMDiffAt ((isOpen_extChartAt_source x).mem_nhds hy)
  have hd : DifferentiableAt ℝ (f ∘ e.symm) (e y) :=
    (hf'.comp (e y) (SymbolRules.inverseSmooth hM hy)).mdifferentiableAt (by simp) |>.differentiableAt
  change HasDerivAt _ (d f y (extend x v y)) _
  rw [Localization.Bundle.MetricFormula.scalar_direction hy f hd,
    show components x y (extend x v y) = components x x v from
      ((isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mp rfl).symm]
  rw [he] at hd ⊢
  exact hd.hasFDerivAt.comp_hasDerivAt r (hl r)

open private second from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Maximum

lemma minimum (hM : Closed M) (G : RiemannianMetric M) {x : M} {f : M → ℝ}
    (hf : Sm f) (hm : ∀ y, f x ≤ f y) (v : Tangent M x) :
    0 ≤ G.g x (leviCivita G (gradient G f) x v) v := by
  let U := (extChartAt M.model x).source
  have ho : IsOpen U := isOpen_extChartAt_source x
  have hx : x ∈ U := mem_extChartAt_source x
  have hs : ScalarOn M U f := hf.mono (subset_univ _)
  have hl (w : Tangent M x) : IsLocalMin (f ∘ curve x w) 0 := by
    filter_upwards with r
    simpa using hm (curve x w r)
  have hz (w : Tangent M x) : d f x w = 0 := by
    have h := (along hM x w hs).self_of_nhds.deriv
    rw [start, extend_self] at h
    exact h.symm.trans (hl w).deriv_eq_zero
  let X := extend x v
  have hv : VectorFieldOn M U X := extend_smooth x v
  let F := fun y => d f y (X y)
  have hF : ScalarOn M U F := directional_smooth ho hs hv
  have h2 := (along hM x v hF).self_of_nhds.deriv
  rw [start, extend_self] at h2
  have he : deriv (f ∘ curve x v) =ᶠ[𝓝 0] F ∘ curve x v :=
    (along hM x v hs).mono fun _ h => h.deriv
  have hp := second (hl v) (along hM x v hs).self_of_nhds.continuousAt
  rw [he.deriv_eq,h2] at hp
  have hc := TensorCalculus.compatible M G U ho X (gradient G f) X hv
    ((gradSm G hf).mono (subset_univ U)) hv x hx
  have hpair (y : M) (w : Tangent M y) :
      G.g y (gradient G f y) w = d f y w :=
    (G.symm y _ _).trans (dual _ _ _ _)
  simp only [hpair, nabla, X, extend_self] at hc
  rw [hz (leviCivita G (extend x v) x v), add_zero] at hc
  rw [← hc]
  exact hp


lemma laplacian_min (hM : Closed M) (G : RiemannianMetric M) {x : M} {f : M → ℝ}
    (hf : Sm f) (hm : ∀ y, f x ≤ f y) : 0 ≤ laplacian G f x := by
  let B := Bochner.firstLinear G (gradSm G hf) x
  let b := basis x
  let A := (gram G x b)⁻¹
  have ha : A.PosSemidef := (gramPositive G x b).inv.posSemidef
  obtain ⟨m,V,hV⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp ha
  change 0 ≤ ∑ i, ∑ j, A i j * B (b i) (b j)
  rw [hV]
  simp only [Matrix.sum_apply, Matrix.vecMulVec, Matrix.of_apply, Pi.star_apply, star_trivial, Finset.sum_mul]
  rw [Finset.sum_comm]
  -- commute the innermost sum to the outside
  simp_rw [show ∀ j, (∑ i, ∑ k, V k i * V k j * B (b i) (b j)) =
    ∑ k, ∑ i, V k i * V k j * B (b i) (b j) from fun j => Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro k _
  let v := ∑ i, V k i • b i
  have h : 0 ≤ B v v := minimum hM G hf hm v
  simpa only [v, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm] using h


open private detSmooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ConnectionTimeDerivative

/-- Use the square of the volume ratio to work directly with smooth determinants. Differentiating this ratio recovers scalar curvature. -/
lemma ratioSquare {I : Set ℝ} (hg : SmoothMetrics g I) (ht : t ∈ I) :
    Joint I (fun s x => ratio (g s) (g t) x ^ 2) := by
  rintro ⟨s,a⟩ ⟨hs,_⟩
  let U := (extChartAt M.model a).source
  have ho : IsOpen U := isOpen_extChartAt_source a
  let A := fun (r : ℝ) (y : M) =>
    Matrix.of fun i j => (g r).g y (coordField a i y) (coordField a j y)
  have hd := detSmooth (S := I ×ˢ U) (fun p => A p.1 p.2)
    (fun i j => hg U ho _ _ (extend_smooth a (basis a i)) (extend_smooth a (basis a j)))
  have he (r : ℝ) (y : M) (hy : y ∈ U) :
      0 < (A t y).det ∧ ratio (g r) (g t) y ^ 2 = (A r y).det / (A t y).det := by
    obtain ⟨b,hb⟩ := inFrame a y hy
    have ha (q : ℝ) : A q y = gram (g q) y b := by simp only [A, gram, hb]
    simp only [ha]
    refine ⟨(gramPositive _ _ _).det_pos, ?_⟩
    have ev (q : ℝ) : (gram (g q) y b).det = (volumeDensity (g q) y b)^2 :=
      (Real.sq_sqrt (gramPositive _ _ _).det_pos.le).symm
    rw [ev, ev, ← div_pow, volumeDensity_change _ y b,
      volumeDensity_change (g t) y b, mul_div_mul_left _ _
        (show |((basis y).toMatrix b).det| ≠ 0 from abs_ne_zero.mpr ((basis y).isUnit_det b).ne_zero)]
    rfl
  have hp : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) (𝓘(ℝ, ℝ).prod M.model) ∞
      (fun p : ℝ × M => (t,p.2)) (I ×ˢ U) := contMDiffOn_const.prodMk contMDiffOn_snd
  have h := hd.div₀ (hd.comp hp (fun _ h => ⟨ht,h.2⟩))
    (fun p h => (he t p.2 h.2).1.ne')
  have h' := h.congr (f₁ := fun p => ratio (g p.1) (g t) p.2 ^ 2)
    (fun p h => (he p.1 p.2 h.2).2)
  apply (h' (s,a) ⟨hs,mem_extChartAt_source a⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (continuous_snd.continuousAt.preimage_mem_nhds (ho.mem_nhds (mem_extChartAt_source a)))]
    with p h h'
  exact ⟨h.1,h'⟩

lemma scalarJoint (ht : 0 < t) (hg : IsFlow g (Icc 0 t)) :
    Joint (Icc 0 t) (fun s => scalar (g s)) := by
  let q := fun s x => ratio (g s) (g t) x ^ 2
  have hq : Joint (Icc 0 t) q := ratioSquare hg.1 (right_mem_Icc.mpr ht.le)
  have hd : Joint (Icc 0 t) (fun s x => -scalar (g s) x * (2 * q s x)) := by
    apply timeJoint (convex_Icc _ _) ⟨0,left_mem_Icc.mpr ht.le,t,right_mem_Icc.mpr ht.le,ht.ne⟩ hq
    intro s hs x
    convert! ((volumeFlow x hg hs (basis x)).div_const (volumeDensity (g t) x (basis x))).pow 2 using 1
    simp only [q,ratio,Nat.cast_ofNat]
    ring
  apply (hd.neg.div₀ (contMDiffOn_const.mul hq)
    (show ∀ p ∈ Icc 0 t ×ˢ (univ : Set M), (2 : ℝ) * q p.1 p.2 ≠ 0 from
      fun p _ => mul_ne_zero two_ne_zero (pow_ne_zero _ (div_ne_zero
        (volPos _ _).ne' (volPos _ _).ne')))).congr
  rintro ⟨s,x⟩ _
  change scalar (g s) x = -(-scalar (g s) x * (2 * q s x)) / (2 * q s x)
  rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ (show 2 * q s x ≠ 0 from mul_ne_zero two_ne_zero
    (pow_ne_zero _ (div_ne_zero (volPos _ _).ne' (volPos _ _).ne')))]

lemma reflect {s : ℝ} (h : s ∈ Icc 0 t) : t - s ∈ Icc 0 t :=
  ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩

def Forward (g : ℝ → RiemannianMetric M) (t : ℝ) (v : ℝ → M → ℝ) : Prop :=
  Joint (Icc 0 t) v ∧ ∀ r ∈ Icc 0 t, ∀ x,
    HasDerivWithinAt (fun s => v s x)
      (laplacian (g (t-r)) (v r) x - scalar (g (t-r)) x * v r x) (Icc 0 t) r

/-- At a negative minimum of w(v − m w), the spatial Laplacian is nonnegative and the left time derivative is nonpositive. The equation contradicts these signs for K greater than the absolute curvature bound. -/
lemma positive (hM : Closed M) (ht : 0 < t) (hg : IsFlow g (Icc 0 t))
    {v : ℝ → M → ℝ} (hv : Forward g t v) (h0 : ∀ x, 0 < v 0 x) :
    ∀ s ∈ Icc 0 t, ∀ x, 0 < v s x := by
  intro s hs y
  let : CompactSpace M := hM.1
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn ⟨y,mem_univ _⟩
    (cont (slice (F := v) hv.1 (left_mem_Icc.mpr ht.le))).continuousOn
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (scalarJoint ht hg).continuousOn
  let K := C + 1
  let w := fun r : ℝ => Real.exp (-K * r)
  have hw : Continuous w := by unfold w; fun_prop
  have hp (r) : 0 < w r := Real.exp_pos _
  let m := v 0 z
  let B := fun r => m * w r
  have hb (r) : 0 < B r := mul_pos (h0 z) (hp r)
  suffices B s ≤ v s y from (hb s).trans_le this
  by_contra! h
  have hc : ContinuousOn (fun p : ℝ × M => w p.1 * (v p.1 p.2 - B p.1))
      (Icc 0 t ×ˢ univ) :=
    (hw.comp continuous_fst).continuousOn.mul
      (hv.1.continuousOn.sub (continuous_const.mul (hw.comp continuous_fst)).continuousOn)
  obtain ⟨⟨r,x⟩,⟨hr,_⟩,hmin⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn
    ⟨(s,y),hs,mem_univ _⟩ hc
  have H (q) (hq : q ∈ Icc 0 t) (a : M) :
      w r * (v r x - B r) ≤ w q * (v q a - B q) :=
    hmin (a := (q,a)) ⟨hq,mem_univ _⟩
  have hn := neg_of_mul_neg_right ((H s hs y).trans_lt
    (mul_neg_of_pos_of_neg (hp s) (sub_neg.mpr h))) (hp r).le
  have hpos : 0 < r := hr.1.lt_of_ne (by
    rintro rfl
    have hx : m ≤ v 0 x := hz (mem_univ x)
    simp [B,w] at hn
    exact hn.not_ge hx)
  let G := g (t-r)
  have hl : 0 ≤ laplacian G (v r) x := laplacian_min hM G (slice hv.1 hr) fun a =>
    by have hle := le_of_mul_le_mul_left (H r hr a) (hp r); linarith only [hle]
  have hR : |scalar G x| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact hC (t-r,x) ⟨reflect hr,mem_univ x⟩
  have dw : HasDerivAt w (w r * (-K)) r := by
    simpa [w] using ((hasDerivAt_id' r).const_mul (-K)).exp
  have hd := dw.hasDerivWithinAt.mul
    ((hv.2 r hr x).sub (dw.const_mul m).hasDerivWithinAt)
  have ds := (hasDerivWithinAt_iff_tendsto_slope' (show r ∉ Iio r by simp)).mp
    (hd.mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hpos)]
        with q (hq : q < r) (hq' : 0 < q)
      exact ⟨hq'.le,hq.le.trans hr.2⟩))
  have hn' : w r * (-K) * (v r x - B r) + w r *
      (laplacian G (v r) x - scalar G x * v r x - m * (w r * (-K))) ≤ 0 := by
    apply le_of_tendsto ds
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hpos)]
      with q (hq : q < r) (hq' : 0 < q)
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr
      (H q ⟨hq'.le,hq.le.trans hr.2⟩ x)) (sub_nonpos.mpr hq.le)
  have h1 : 0 < K + scalar G x := by unfold K; linarith [(abs_le.mp hR).1]
  have h2 : 0 < K - scalar G x := by unfold K; linarith [(abs_le.mp hR).2]
  have hh := mul_pos (hp r) (add_pos_of_nonneg_of_pos hl
    (add_pos (mul_pos h1 (neg_pos.mpr hn)) (mul_pos h2 (hb r))))
  unfold B at hn' hh
  linarith only [hh,hn']

lemma reverse {v : ℝ → M → ℝ} (hv : Forward g t v) :
    ConjugateHeat g (Icc 0 t) (fun s => v (t-s)) := by
  constructor
  · have hp : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) (𝓘(ℝ, ℝ).prod M.model) ∞
        (fun p : ℝ × M => (t-p.1,p.2)) (Icc 0 t ×ˢ univ) :=
      (contMDiffOn_const.sub contMDiffOn_fst).prodMk contMDiffOn_snd
    exact hv.1.comp hp fun _ h => ⟨reflect h.1,h.2⟩
  intro s hs x
  have hd := (hv.2 _ (reflect hs) x).comp s
    ((hasDerivAt_id' s).const_sub t).hasDerivWithinAt (fun _ h => reflect h)
  rw [sub_sub_cancel, mul_neg_one, neg_sub, sub_eq_neg_add] at hd
  exact hd

lemma zeroDim (hd : M.dim = 0) {z : M → ℝ} (hz : Sm z) :
    Forward g t (fun _ => z) := by
  constructor
  · exact hz.comp contMDiffOn_snd (fun _ _ => mem_univ _)
  intro s _ x
  let : IsEmpty (Fin M.dim) := hd.symm ▸ inferInstanceAs (IsEmpty (Fin 0))
  simpa [laplacian, divergence, scalar, traceMetric] using
    (hasDerivWithinAt_const s (Icc 0 t) (z x))

lemma assemble {z : M → ℝ} (hM : Closed M) (ht : 0 < t) (hg : IsFlow g (Icc 0 t))
    (hp : ∀ x, 0 < z x) {v : ℝ → M → ℝ} (hv : Forward g t v) (hi : v 0 = z) :
    ∃ u, ConjugateHeat g (Icc 0 t) u ∧ u t = z ∧ ∀ s ∈ Icc 0 t, ∀ x, 0 < u s x := by
  refine ⟨_,reverse hv,by simpa using hi,fun s hs => positive hM ht hg hv ?_ _ (reflect hs)⟩
  rwa [hi]

open Parabolic.Systems Parabolic.C06_04

abbrev realLine (N : Manifold) : SmoothBundle N ℝ where
  rank := 1
  fiber _ := ℝ
  patch _ := univ
  opened _ := isOpen_univ
  covers _ := mem_univ _
  coord _ _ :=
    { toFun := fun u _ => u
      invFun := fun v => v 0
      left_inv := fun _ => rfl
      right_inv := fun v => funext fun i => congrArg v (Subsingleton.elim 0 i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  transition _ _ _ _ := contMDiffOn_const

lemma section_iff {U : Set M} {z : M → ℝ} :
    (realLine M).SectionOn U z ↔ ScalarOn M U z := by
  constructor
  · intro h x hx
    exact (h x 0).mono (subset_inter Subset.rfl (subset_univ _)) x hx
  · exact fun h _ _ => h.mono inter_subset_left

def flat (N : Manifold) : (realLine N).Connection where
  D s x := (mvfderiv N.model (show N → ℝ from s) x).toLinearMap
  smooth U ho s X hs hx := section_iff.mpr (directional_smooth ho (section_iff.mp hs) hx)
  locality U ho s u _ _ he x hx := by
    have h : s =ᶠ[𝓝 x] u := eventuallyEq_of_mem (ho.mem_nhds hx) he
    apply LinearMap.ext
    intro v
    exact TensorCalculus.d_congr (show (s : N → ℝ) =ᶠ[𝓝 x] u from h) v
  add U ho s u hs hu x hx := by
    apply LinearMap.ext
    intro v
    exact TensorCalculus.d_add
      (((section_iff.mp hs).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))
      (((section_iff.mp hu).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)) v
  leibniz U ho f s hf hs x hx v := by
    change d (fun y => f y * s y) x v = d f x v * s x + f x * d s x v
    rw [TensorCalculus.d_mul (hf.contMDiffAt (ho.mem_nhds hx) |>.mdifferentiableAt (by simp))
      (((section_iff.mp hs).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))]
    ring

def background (hM : Closed M) (G : RiemannianMetric M) : Background (realLine M) :=
  ⟨hM,G,flat M,(Sobolev.Scale.partition_exists hM _).some⟩

/-- Apply C06.04 with zero forcing and constant extension of the smooth initial section. -/
lemma solve (ht : 0 < t) {z : M → ℝ} (hz : Sm z)
    {G : Background (realLine M)} {A : LinearData (realLine M)} {α l L : ℝ}
    (ha : LinearSystem G (Icc 0 t) α l L A) :
    ∃ v, Solution G (Icc 0 t) α A 0 z v := by
  have hc (a : ℝ) : ODE.TimeHB M (Icc 0 t) α ‖a‖ (fun _ => a) := by
    refine ⟨norm_nonneg _,fun _ _ => le_rfl,?_⟩
    intro p _ q _
    rw [sub_self,norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by unfold Parabolic.Systems.distance; positivity) _)
  have h := Modes.product_holder G ht ha.1 ha.2.1 (section_iff.mpr hz)
    (fun s _ => hasDerivWithinAt_const s (Icc 0 t) (1 : ℝ)) (hc 1) (hc 0)
  have he : (fun _ : ℝ => (1 : ℝ) • (show Sobolev.Field (realLine M) from z)) = (fun _ => z) := funext fun _ => one_smul ℝ _
  rw [he] at h
  let H := coefficientNorm G.atlas (Icc 0 t) α A
  obtain ⟨_,_,hs⟩ := parabolic_estimate G α l L H.toReal t ha.1 ha.2.1
    ha.2.2.1 ha.2.2.2.1 ENNReal.toReal_nonneg ht
  obtain ⟨v,hv,_⟩ := hs t ⟨ht,le_rfl⟩ A ha
    (le_of_eq (ENNReal.ofReal_toReal ha.2.2.2.2.1.ne).symm)
    0 (zero_holder G _ _ ha.1 ha.2.1).1 z h
  exact ⟨v,hv⟩

open TensorCalculus Parabolic.Reference

lemma rough (G : RiemannianMetric M) {f : M → ℝ} (hf : Sm f) (x : M) :
    -roughLaplacian G (flat M) f x = laplacian G f x := by
  unfold roughLaplacian
  rw [neg_neg]
  unfold laplacian divergence traceMetric
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change _ * (d (fun y => d f y (coordField x j y)) x (basis x i) -
    d f x (leviCivita G (coordField x j) x (basis x i))) = _
  congr 1
  let U := (extChartAt M.model x).source
  have ho : IsOpen U := isOpen_extChartAt_source x
  have hx : x ∈ U := mem_extChartAt_source x
  have hv (k) : VectorFieldOn M U (coordField x k) := extend_smooth x _
  have hc := TensorCalculus.compatible M G U ho _ (gradient G f) _ (hv i)
    ((gradSm G hf).mono (subset_univ U)) (hv j) x hx
  have hpair (y : M) (w : Tangent M y) :
      G.g y (gradient G f y) w = d f y w :=
    (G.symm y _ _).trans (dual _ _ _ _)
  simp only [hpair, nabla, coordField, extend_self] at hc
  exact sub_eq_of_eq_add hc

def gamma (G : RiemannianMetric M) (a x : M) (i j k : Fin M.dim) :=
  coframe a k x (nabla G (coordField a i) (coordField a j) x)

def drift (G H : RiemannianMetric M) (a : M) (y : Model M) (k : Fin M.dim) :=
  ∑ i, ∑ j, invMetric H a y i j *
    (gamma G a ((Sobolev.chart a).symm y) i j k - gamma H a ((Sobolev.chart a).symm y) i j k)

/-- The fixed background G supplies the Hessian. The drift contracts the difference of the two connections against the moving inverse metric. -/
def data (G : RiemannianMetric M) (g : ℝ → RiemannianMetric M) (t : ℝ) :
    LinearData (realLine M) where
  A a p := invMetric (g (t-p.2)) a p.1
  B a p k _ _ := drift G (g (t-p.2)) a p.1 k
  C a p _ _ := -scalar (g (t-p.2)) ((Sobolev.chart a).symm p.1)

lemma drift_pair {a x : M} (hx : x ∈ (Sobolev.chart a).source) (G H : RiemannianMetric M)
    (f : M → ℝ) :
    (∑ k, drift G H a (Sobolev.chart a x) k * d f x (coordField a k x)) =
      ∑ i, ∑ j, invMetric H a (Sobolev.chart a x) i j *
        (d f x (nabla G (coordField a i) (coordField a j) x) -
         d f x (nabla H (coordField a i) (coordField a j) x)) := by
  have he (w : Tangent M x) :
      ∑ k, coframe a k x w * d f x (coordField a k x) = d f x w := by
    have h := congrArg (mvfderiv M.model f x) (coframe_span hx w)
    simp only [map_sum,map_smul,smul_eq_mul] at h
    exact h
  have eq : (Sobolev.chart a).symm (Sobolev.chart a x) = x := (Sobolev.chart a).left_inv hx
  simp only [drift, gamma, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
  erw [eq, he, he]

lemma operator_eq (hM : Closed M) (G : RiemannianMetric M)
    {a x : M} (hx : x ∈ Sobolev.patch (realLine M) a)
    {U : Set M} (ho : IsOpen U) (hu : x ∈ U) {f : M → ℝ} (hf : ScalarOn M U f)
    (r : ℝ) :
    linearAt (background hM G) (data G g t) a r f x =
      -roughLaplacian (g (t-r)) (flat M) f x - scalar (g (t-r)) x * f x := by
  let H := g (t-r)
  let y := Sobolev.chart a x
  let A := invMetric H a y
  have hs := section_iff.mpr hf
  have he (w : Tangent M x) : first (flat M) f x w = d f x w :=
    first_cov (background hM G) ho hu hs w
  have hp : principal H (flat M) a A f x = -roughLaplacian H (flat M) f x :=
    principal_eq (background hM H) hx ho hu hs
  have hr : (∑ k, drift G H a y k * d f x (coordField a k x)) =
      principal H (flat M) a A f x - principal G (flat M) a A f x := by
    rw [drift_pair hx.1]
    unfold Parabolic.Systems.principal
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Parabolic.Systems.second,he,axis,nabla,smul_eq_mul,show ∀ r : ℝ, (RCLike.ofReal r : ℝ) = r from fun _ => rfl, A,y]
    ring
  change Parabolic.Systems.principal G (flat M) a A f x +
    ((∑ k, (Parabolic.Systems.act (E := realLine M) ((data G g t).B a (y,r) k)
      ((realLine M).coord a x (first (flat M) f x (axis a x k)))) +
        Parabolic.Systems.act (E := realLine M) ((data G g t).C a (y,r)) ((realLine M).coord a x (f x))) 0) =
    -roughLaplacian H (flat M) f x - scalar H x * f x
  simp only [Pi.add_apply,Finset.sum_apply,Parabolic.Systems.act,he]
  change Parabolic.Systems.principal G (flat M) a A f x +
    ((∑ k, ∑ _ : Fin 1, drift G H a y k * d f x (coordField a k x)) +
      ∑ _ : Fin 1, -scalar H ((Sobolev.chart a).symm y) * f x) = _
  simp only [Fin.sum_univ_one,hr,hp,show (Sobolev.chart a).symm y = x from
    (Sobolev.chart a).left_inv hx.1]
  ring

open Sobolev hiding Holder holderNorm
open IndexGeometry.GEO12.Localization Localization.Charts

lemma finiteCost {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S W : Set (X M)} (hc : IsCompact S) (ho : IsOpen W) (hs : S ⊆ W)
    {f : X M × ℝ → V} (hf : ContDiffOn ℝ ∞ f (W ×ˢ Icc 0 t))
    {α : ℝ} (ha : 0 < α) (ha' : α < 1) :
    supCost (M := M) (S ×ˢ Icc 0 t) f < ⊤ ∧
    seminorm (M := M) (S ×ˢ Icc 0 t) α f < ⊤ := by
  have hl : LocallyLipschitzOn (S ×ˢ Icc 0 t) f := by
    intro p hp
    have h : ContDiffWithinAt ℝ 1 f (univ ×ˢ Icc 0 t) p := by
      apply ((hf p ⟨hs hp.1,hp.2⟩).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (continuous_fst.continuousAt.preimage_mem_nhds (ho.mem_nhds (hs hp.1)))] with q hq hw
      exact ⟨hw,hq.2⟩
    obtain ⟨B,D,hD,hB⟩ := h.exists_lipschitzOnWith ((convex_univ).prod (convex_Icc _ _))
    exact ⟨B,D,nhdsWithin_mono _ (prod_mono (subset_univ S) Subset.rfl) hD,hB⟩
  have hK := hc.prod (isCompact_Icc (a := (0 : ℝ)) (b := t))
  obtain ⟨B,hB⟩ := hl.exists_lipschitzOnWith_of_compact hK
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn
    (hf.continuousOn.mono (prod_mono hs Subset.rfl))
  let L := |A| + |A| + B
  have hL : 0 ≤ L := by unfold L; positivity
  have hx (x) (h : x ∈ S ×ˢ Icc 0 t) := (hA _ h).trans (le_abs_self A)
  have h : HB M S (Icc 0 t) α L f := by
    refine ⟨hL,fun p hp => (hx _ hp).trans ?_,?_⟩
    · unfold L; linarith [abs_nonneg A,B.coe_nonneg]
    intro p hp q hq
    by_cases e : p = q
    · subst q; rw [sub_self,norm_zero]
      exact mul_nonneg hL (Real.rpow_nonneg (by unfold Parabolic.Systems.distance; positivity) _)
    by_cases hd : Parabolic.Systems.distance (M := M) p q ≤ 1
    · rw [← dist_eq_norm]
      refine (hB.dist_le_mul _ hp _ hq).trans ?_
      apply mul_le_mul (le_add_of_nonneg_left (by positivity)) _ dist_nonneg hL
      refine le_trans ?_ ((Real.rpow_one _).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_ge (par_pos e) hd ha'.le))
      rw [Prod.dist_eq,Real.dist_eq]
      unfold Parabolic.Systems.distance at hd ⊢
      have hsq := Real.sq_sqrt (abs_nonneg (p.2-q.2))
      have hnn := Real.sqrt_nonneg |p.2-q.2|
      apply max_le (le_add_of_nonneg_right hnn)
      nlinarith [dist_nonneg (x := p.1) (y := q.1)]
    refine (norm_sub_le _ _).trans ((add_le_add (hx _ hp) (hx _ hq)).trans ?_)
    exact le_trans (by unfold L; linarith [B.coe_nonneg] : |A| + |A| ≤ L)
      (le_mul_of_one_le_right hL (Real.one_le_rpow (le_of_not_ge hd) ha.le))
  exact ⟨lt_of_le_of_lt h.sup ENNReal.ofReal_lt_top, lt_of_le_of_lt h.semi ENNReal.ofReal_lt_top⟩

abbrev slab (a : M) (t : ℝ) := domain (realLine M) a univ ×ˢ Icc 0 t

lemma pullSmooth (a : M) {F : ℝ × M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞ F (Icc 0 t ×ˢ (chart a).source)) :
    ContDiffOn ℝ ∞ (fun p : X M × ℝ => F (t-p.2,(chart a).symm p.1)) (slab a t) := by
  have hc : ContMDiffOn 𝓘(ℝ, X M × ℝ) (𝓘(ℝ, ℝ).prod M.model) ∞
      (fun p => (t-p.2,(chart a).symm p.1)) (slab a t) :=
    (contMDiffOn_const.sub (contDiff_snd.contMDiff.contMDiffOn)).prodMk
      ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).comp
        contDiff_fst.contMDiff.contMDiffOn (fun _ h => (domain_target h.1).1))
  exact (hf.comp hc (fun _ h => ⟨reflect h.2,(domain_target h.1).2.1⟩)).contDiffOn

open scoped Matrix.Norms.Operator in
lemma smoothA (a : M) (hg : SmoothMetrics g (Icc 0 t)) :
    ContDiffOn ℝ ∞ ((data (g t) g t).A a) (slab a t) := by
  let V := Fin M.dim
  let T := fun p : X M × ℝ => gram (g (t-p.2)) ((chart a).symm p.1)
    (chartBasis a ((chart a).symm p.1))
  let L : (V → V → ℝ) →L[ℝ] Matrix V V ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  have ht : ContDiffOn ℝ ∞ (fun p i j => T p i j) (slab a t) := by
    refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
    exact pullSmooth a (hg _ (isOpen_extChartAt_source a) _ _
      (SymbolRules.chartFrame a i) (SymbolRules.chartFrame a j))
  refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
  let R : Matrix V V ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap _ _ i j)
  intro p hp
  have hinv : ContDiffAt ℝ ∞ Ring.inverse (T p) := by
    obtain ⟨u,hu⟩ := (Matrix.isUnit_iff_isUnit_det (T p)).mpr
      (isUnit_iff_ne_zero.mpr (gram_pos (g (t-p.2)) a _).det_pos.ne')
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have h : ContDiffAt ℝ ∞ (R ∘ Ring.inverse ∘ L) (fun i j => T p i j) :=
    R.contDiff.contDiffAt.comp _ (ContDiffAt.comp (f := L) _ hinv L.contDiff.contDiffAt)
  simp only [data,invMetric,Matrix.nonsing_inv_eq_ringInverse]
  exact h.comp_contDiffWithinAt p (ht p hp)

lemma smoothB (a : M) (ht : 0 < t) (hg : SmoothMetrics g (Icc 0 t)) :
    ContDiffOn ℝ ∞ ((data (g t) g t).B a) (slab a t) := by
  have h (i j k : Fin M.dim) : ContDiffOn ℝ ∞
      (fun p : X M × ℝ => gamma (g (t-p.2)) a ((chart a).symm p.1) i j k) (slab a t) := by
    have hv (l) : VectorFieldOn M (chart a).source (coordField a l) := extend_smooth a _
    exact pullSmooth a ((ConnectionTimeDerivative.connectionSmooth (convex_Icc _ _) hg
      (isOpen_extChartAt_source a) (hv i) (hv j) a k).mono (fun _ hp => ⟨hp.1,hp.2,hp.2⟩))
  refine contDiffOn_pi.mpr fun k => contDiffOn_pi.mpr fun _ => contDiffOn_pi.mpr fun _ => ?_
  simp only [data,drift]
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  have h0 := (h i j k).comp (s := slab a t) (f := fun p : X M × ℝ => (p.1,(0:ℝ)))
    (contDiffOn_fst.prodMk contDiffOn_const) (fun _ hp => ⟨hp.1,left_mem_Icc.mpr ht.le⟩)
  simp only [Function.comp_def,sub_zero] at h0
  exact (contDiffOn_pi.mp (contDiffOn_pi.mp (smoothA a hg) i) j).mul (h0.sub (h i j k))

lemma smoothC (a : M) (ht : 0 < t) (hg : IsFlow g (Icc 0 t)) :
    ContDiffOn ℝ ∞ ((data (g t) g t).C a) (slab a t) := by
  refine contDiffOn_pi.mpr fun _ => contDiffOn_pi.mpr fun _ => ?_
  exact (pullSmooth a ((scalarJoint ht hg).mono
    (prod_mono Subset.rfl (subset_univ _)))).neg

lemma system (hM : Closed M) (ht : 0 < t) (hg : IsFlow g (Icc 0 t))
    {α : ℝ} (ha : 0 < α) (ha' : α < 1) :
    ∃ l L, LinearSystem (background hM (g t)) (Icc 0 t) α l L (data (g t) g t) := by
  let G := background hM (g t)
  let D := data (g t) g t
  let S := ⋃ j, D.A (G.atlas.center j) '' (core G.atlas j ×ˢ Icc 0 t)
  have hc : IsCompact S := isCompact_iUnion fun j =>
    ((core_compact G j).prod isCompact_Icc).image_of_continuousOn
      ((smoothA _ hg.1).continuousOn.mono (prod_mono (core_sub G j) Subset.rfl))
  have hp : ∀ A ∈ S, Positive (M := M) A := by
    intro A h
    obtain ⟨j,p,_,rfl⟩ := mem_iUnion.mp h
    exact inv_pos _ _ _
  obtain ⟨l,L,hl,hL,h⟩ := elliptic_compact hc hp
  refine ⟨l,L,ha,ha',hl,hL,?_,?_,?_⟩
  · apply ENNReal.sum_lt_top.mpr
    intro j _
    let a := G.atlas.center j
    have H {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X M × ℝ → Z}
        (hf : ContDiffOn ℝ ∞ f (slab a t)) :=
      finiteCost (core_compact G j) (domain_open hM a) (core_sub G j) hf ha ha'
    obtain ⟨h1,h2⟩ := H (smoothA a hg.1)
    obtain ⟨h3,h4⟩ := H (smoothB a ht hg.1)
    obtain ⟨h5,h6⟩ := H (smoothC a ht hg)
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩
  · intro j p hp'
    exact ⟨inv_pos _ _ _,h _ (mem_iUnion.mpr ⟨j,p,hp',rfl⟩)⟩
  · intro a x hx r _ f U ho hu hf
    have hs := section_iff.mp hf
    exact (operator_eq (g := g) (t := t) hM (g t) hx ho hu hs r).trans
      (operator_eq hM (g t) ⟨mem_extChartAt_source x,mem_univ x⟩ ho hu hs r).symm

abbrev Evolution (hM : Closed M) (g : ℝ → RiemannianMetric M) (t : ℝ)
    (z : M → ℝ) (v : ℝ → M → ℝ) :=
  Solution (background hM (g t)) (Icc 0 t) (1/2) (data (g t) g t) 0 z v

lemma existence (hM : Closed M) (ht : 0 < t) (hg : IsFlow g (Icc 0 t))
    {z : M → ℝ} (hz : Sm z) : ∃ v, Evolution hM g t z v := by
  obtain ⟨l,L,ha⟩ := system hM ht hg (α := 1/2) (by norm_num) (by norm_num)
  exact solve ht hz ha

lemma forward_of_joint (hM : Closed M) (ht : 0 < t) {z : M → ℝ} {v : ℝ → M → ℝ}
    (hv : Evolution hM g t z v) (hj : Joint (Icc 0 t) v) : Forward g t v := by
  refine ⟨hj,?_⟩
  intro r hr x
  have hp : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod M.model) ∞
      (fun s : ℝ => (s,x)) (Icc 0 t) := contMDiffOn_id.prodMk contMDiffOn_const
  have hd : DifferentiableWithinAt ℝ (fun s => v s x) (Icc 0 t) r :=
    ((hj.comp hp (fun _ h => ⟨h,mem_univ _⟩)).contDiffOn r hr).differentiableWithinAt (by simp)
  have he : derivWithin (fun s => v s x) (Icc 0 t) r =
      timeDerivative (E := realLine M) (Icc 0 t) v r x :=
    Localization.Bundle.time_chart (E := realLine M) x x v (uniqueDiffOn_Icc ht r hr)
      (fun _ => hd) 0
  have hOp := operator_eq (g := g) (t := t) hM (g t)
    (a := x) ⟨mem_extChartAt_source x,mem_univ x⟩ isOpen_univ (mem_univ x) (slice hj hr) r
  rw [rough _ (slice hj hr)] at hOp
  have h := hd.hasDerivWithinAt
  rw [he,sub_eq_zero.mp (hv.2.2 r hr)] at h
  rw [← hOp]
  exact h

theorem of_regularity
    (regular : ∀ (N : Manifold) (hN : Closed N), 0 < N.dim →
      ∀ (G : ℝ → RiemannianMetric N) (T : ℝ), 0 < T → IsFlow G (Icc 0 T) →
      ∀ (z : N → ℝ), Sm z → ∀ v, Evolution hN G T z v → Joint (Icc 0 T) v) :
    Spec.entropyReverseHeat := by
  intro N hN G T ht hg z hz hp
  rcases Nat.eq_zero_or_pos N.dim with hd | hd
  · exact assemble hN ht hg hp (zeroDim hd hz) rfl
  obtain ⟨v,hv⟩ := existence hN ht hg hz
  exact assemble hN ht hg hp
    (forward_of_joint hN ht hv (regular N hN hd G T ht hg z hz v hv)) hv.2.1


open Higher Metric Flat
variable {c : X M} {R : ℝ}
abbrev box (c : X M) (R t : ℝ) := closedBall c R ×ˢ Icc 0 t

lemma jetBound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X M × ℝ → V} (hf : ContDiffOn ℝ ∞ f (box c R t)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L : V →L[ℝ] ℝ, (∀ w, ‖L w‖ ≤ ‖w‖) →
      BoundOn M (ball c R ×ˢ Icc 0 t) (1/2) B (L ∘ f) ∧
      TimeBound M (ball c R) (Icc 0 t) (1/2) B (L ∘ f) := by
  have hc : IsCompact (box c R t) := (isCompact_closedBall _ _).prod isCompact_Icc
  have hv : Convex ℝ (box c R t) := (convex_closedBall _ _).prod (convex_Icc _ _)
  obtain ⟨K,hK⟩ := ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitzOn hv
    ).exists_lipschitzOnWith_of_compact hc
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  let B := 2 * |A| + K
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB,fun L hL => ?_⟩
  let S := ball c R ×ˢ Icc 0 t
  have hs : S ⊆ box c R t := prod_mono ball_subset_closedBall Subset.rfl
  have hn (p) (hp : p ∈ S) : ‖(L ∘ f) p‖ ≤ |A| :=
    (hL _).trans ((hA p (hs hp)).trans (le_abs_self A))
  have h (p) (hp : p ∈ S) (q) (hq : q ∈ S) (u β : ℝ) (hu : 0 ≤ u)
      (hb : 0 < β) (hb' : β ≤ 1) (hd : u ≤ 1 → dist p q ≤ u) :
      ‖(L ∘ f) p - (L ∘ f) q‖ ≤ B * u^β := by
    by_cases h1 : u ≤ 1
    · simp only [Function.comp_apply, ← map_sub]
      refine (hL _).trans ?_
      rw [← dist_eq_norm]
      apply (hK.dist_le_mul _ (hs hp) _ (hs hq)).trans
      apply mul_le_mul (le_add_of_nonneg_left (by positivity)) _ dist_nonneg hB
      apply (hd h1).trans
      rcases hu.eq_or_lt with e | e
      · rw [← e, Real.zero_rpow hb.ne']
      exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge e h1 hb')
    exact (norm_sub_le _ _).trans ((add_le_add (hn p hp) (hn q hq)).trans
      ((show |A|+|A| ≤ B by unfold B; linarith [K.coe_nonneg]).trans
        (le_mul_of_one_le_right hB (Real.one_le_rpow (le_of_not_ge h1) hb.le))))
  refine ⟨⟨hB,fun p hp => (hn p hp).trans (by unfold B; linarith [K.coe_nonneg,abs_nonneg A]),?_⟩,?_⟩
  · intro p hp q hq
    apply h p hp q hq _ _ (by unfold Parabolic.Systems.distance; positivity) (by norm_num) (by norm_num)
    intro hd
    rw [Prod.dist_eq,Real.dist_eq]
    unfold Parabolic.Systems.distance at hd ⊢
    have hnn := Real.sqrt_nonneg |p.2-q.2|
    apply max_le (le_add_of_nonneg_right hnn)
    nlinarith [dist_nonneg (x := p.1) (y := q.1), Real.sq_sqrt (abs_nonneg (p.2-q.2))]
  · intro x hx s hs' u hu
    exact h _ ⟨hx,hs'⟩ _ ⟨hx,hu⟩ _ _ (abs_nonneg _) (by norm_num) (by norm_num)
      (by simp [Prod.dist_eq,Real.dist_eq])

/-- Induct on the parabolic order, simultaneously for all contractive scalar projections. Evaluation on a unit spatial direction or on the time axis preserves contractivity. -/
lemma smoothJets (ht : 0 < t) (hr : 0 < R) (k : ℕ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X M × ℝ → V} (hf : ContDiffOn ℝ ∞ f (box c R t)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L : V →L[ℝ] ℝ, (∀ w, ‖L w‖ ≤ ‖w‖) →
      Jets M (ball c R) (Icc 0 t) k (1/2) B (L ∘ f) := by
  induction k generalizing V with
  | zero =>
    obtain ⟨B,hB,h⟩ := jetBound hf
    refine ⟨B,hB,fun L hL => ?_⟩
    rw [Jets]
    exact ⟨(h L hL).1,by omega,by omega⟩
  | succ k ih =>
    have hu : UniqueDiffOn ℝ (box c R t) :=
      (uniqueDiffOn_convex (convex_closedBall c R)
        ⟨c,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr)⟩).prod (uniqueDiffOn_Icc ht)
    let F := fderivWithin ℝ f (box c R t)
    obtain ⟨B,hB,h⟩ := jetBound hf
    obtain ⟨C,hC,h'⟩ := ih (f := F) (hf.fderivWithin hu (by simp))
    refine ⟨max B C,le_max_of_le_left hB,fun L hL => ?_⟩
    let S := ball c R ×ˢ Icc 0 t
    have H (p) (hp : p ∈ S) : HasFDerivWithinAt (L ∘ f) (L.comp (F p)) (box c R t) p :=
      L.hasFDerivAt.comp_hasFDerivWithinAt p
        ((hf p ⟨ball_subset_closedBall hp.1,hp.2⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have aux (v : X M × ℝ) (hv : ‖v‖ ≤ 1) :
        Jets M (ball c R) (Icc 0 t) k (1/2) C (fun p => L (F p v)) := by
      apply h' (L.comp (ContinuousLinearMap.apply ℝ V v))
      intro w
      exact (hL (w v)).trans ((w.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv))
    have hx (p) (hp : p ∈ S) : HasFDerivAt (fun y => (L ∘ f) (y,p.2))
        ((L.comp (F p)).comp (ContinuousLinearMap.inl ℝ (X M) ℝ)) p.1 := by
      have hi := (hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1)
      have hh := (H p hp).comp p.1 (hi.hasFDerivWithinAt (s := ball c R))
        (show MapsTo (fun y => (y,p.2)) (ball c R) (box c R t) from fun _ hy => ⟨ball_subset_closedBall hy,hp.2⟩)
      exact hh.hasFDerivAt (isOpen_ball.mem_nhds hp.1)
    have hy (p) (hp : p ∈ S) : HasDerivWithinAt (fun s => (L ∘ f) (p.1,s))
        (L (F p (0,1))) (Icc 0 t) p.2 := by
      have hh := (H p hp).comp_hasDerivWithinAt p.2
        (((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)).hasDerivWithinAt)
        (show MapsTo (fun s => (p.1,s)) (Icc 0 t) (box c R t) from fun _ hs => ⟨ball_subset_closedBall hp.1,hs⟩)
      exact hh
    rw [Jets]
    refine ⟨(h L hL).1.mono Subset.rfl (le_max_left _ _),fun _ => ⟨?_,fun p hp =>
      (hx p hp).differentiableAt,?_⟩, fun hn => ⟨fun p hp => (hy p hp).differentiableWithinAt,?_⟩⟩
    · intro x hxx s hs u htu
      exact ((h L hL).2 _ hxx _ hs _ htu).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · intro e he
      apply (aux (e,0) (by simp [Prod.norm_def,he])).lower (by omega) (le_max_right _ _) |>.restrict
        isOpen_ball (uniqueDiffOn_Icc ht) Subset.rfl Subset.rfl
      intro p hp
      unfold Higher.dx
      rw [(hx p hp).fderiv]
      rfl
    · apply (aux (0,1) (by simp [Prod.norm_def])).lower (by omega) (le_max_right _ _) |>.restrict
        isOpen_ball (uniqueDiffOn_Icc ht) Subset.rfl Subset.rfl
      intro p hp
      exact (hy p hp).derivWithin (uniqueDiffOn_Icc ht _ hp.2)

abbrev cyl (c : X M) (R t : ℝ) := ball c R ×ˢ Icc 0 t

def totalD (M : Manifold) (t : ℝ) (u : Fn M ℝ) (p : X M × ℝ) :
    X M × ℝ →L[ℝ] ℝ :=
  (fderiv ℝ (fun y => u (y,p.2)) p.1).comp (ContinuousLinearMap.fst ℝ _ _) +
    Higher.dt M (Icc 0 t) u p • ContinuousLinearMap.snd ℝ _ _

/-- Split the increment into a spatial increment at the old time and a time increment at the new spatial point. The mean value estimate works at both ends of the interval. -/
lemma totalDeriv {u : Fn M ℝ} (hx : Spatial M (ball c R) (Icc 0 t) u)
    (hy : Temporal M (ball c R) (Icc 0 t) u)
    (hc : ContinuousOn (Higher.dt M (Icc 0 t) u) (cyl c R t))
    (p) (hp : p ∈ cyl c R t) : HasFDerivWithinAt u (totalD M t u p) (cyl c R t) p := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  let d := Higher.dt M (Icc 0 t) u
  obtain ⟨δ,hδ,h⟩ := Metric.continuousWithinAt_iff.mp (hc p hp) (ε/2) (half_pos he)
  have hs := (hx p hp).hasFDerivAt.isLittleO.def (half_pos he)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hδ),
    mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt.preimage_mem_nhds hs)]
    with q hq hq' hs'
  have hd : dist q p < δ := hq'
  rw [Prod.dist_eq] at hd
  let J := Icc 0 t ∩ ball p.2 δ
  have hJ : Convex ℝ J := (convex_Icc _ _).inter (convex_ball _ _)
  have a (s) (hs : s ∈ J) : HasDerivWithinAt
      (fun r => u (q.1,r) - d p * r) (d (q.1,s) - d p) J s := by
    have hall :=
      (((hy (q.1,s) ⟨hq.1,hs.1⟩).hasDerivWithinAt.sub
        ((hasDerivAt_id' s).const_mul (d p)).hasDerivWithinAt).mono
          (show J ⊆ Icc 0 t from inter_subset_left))
    rw [mul_one] at hall
    exact hall
  have b (s) (hs : s ∈ J) : ‖d (q.1,s) - d p‖ ≤ ε/2 := by
    rw [← dist_eq_norm]
    apply (h (x := (q.1,s)) ⟨hq.1,hs.1⟩ ?_).le
    rw [Prod.dist_eq]
    exact max_lt (max_lt_iff.mp hd).1 hs.2
  have hv := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le a b
    (show p.2 ∈ J from ⟨hp.2,mem_ball_self hδ⟩) ⟨hq.2,(max_lt_iff.mp hd).2⟩
  have hw : ‖u (q.1,p.2) - u p - Higher.dx M (q.1-p.1) u p‖ ≤ ε/2 * ‖q.1-p.1‖ := hs'
  have eq : u q - u p - totalD M t u p (q-p) =
      (u (q.1,p.2) - u p - Higher.dx M (q.1-p.1) u p) +
      (u (q.1,q.2) - d p * q.2 - (u (q.1,p.2) - d p * p.2)) := by
    simp only [totalD,Higher.dx,add_apply,ContinuousLinearMap.comp_apply,
      smul_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
      Prod.fst_sub,Prod.snd_sub,smul_eq_mul, d,Prod.mk.eta]
    ring
  rw [eq,Prod.norm_def]
  apply (norm_add_le _ _).trans
  apply (add_le_add hw hv).trans
  simp only [Prod.fst_sub,Prod.snd_sub]
  nlinarith [le_max_left ‖q.1-p.1‖ ‖q.2-p.2‖,le_max_right ‖q.1-p.1‖ ‖q.2-p.2‖]

lemma jointJets (ht : 0 < t) (n : ℕ) {u : Fn M ℝ} {k : ℕ} {B : ℝ}
    (hk : 2*n ≤ k) (h : Jets M (ball c R) (Icc 0 t) k (1/2) B u) :
    ContDiffOn ℝ n u (cyl c R t) := by
  induction n generalizing u k with
  | zero => exact contDiffOn_zero.mpr (Comparison.continuous_bound (by norm_num) h.val)
  | succ n ih =>
    obtain ⟨_,hx,hd⟩ := h.space (by omega)
    obtain ⟨hy,ht'⟩ := h.time (by omega)
    have hdt := ih (by omega : 2*n ≤ k-2) ht'
    have hD := totalDeriv hx hy hdt.continuousOn
    have hu : UniqueDiffOn ℝ (cyl c R t) := isOpen_ball.uniqueDiffOn.prod (uniqueDiffOn_Icc ht)
    rw [Nat.cast_succ]
    apply contDiffOn_succ_of_fderiv_apply (fun p hp => (hD p hp).differentiableWithinAt)
      (by simp)
    intro w
    let b := ‖w.1‖ + 1
    have hb : 0 < b := by unfold b; positivity
    have hle : ‖b⁻¹ • w.1‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hb.le),inv_mul_le_iff₀ hb]
      unfold b
      linarith
    have hdx := ih (by omega : 2*n ≤ k-1) (hd _ hle)
    apply ((contDiffOn_const (c := b) |>.mul hdx).add
      (hdt.mul (contDiffOn_const (c := w.2)))).congr
    intro p hp
    rw [(hD p hp).fderivWithin (hu p hp)]
    simp only [totalD,Higher.dx,add_apply,ContinuousLinearMap.comp_apply,
      smul_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
      map_smul,smul_eq_mul,mul_inv_cancel_left₀ hb.ne']

lemma uniformControl (ht : 0 < t) (hr : 0 < R) (k : ℕ)
    {ι : Type} [Fintype ι] (f : ι → Fn M ℝ)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (box c R t)) :
    ∃ H : ℝ, 0 < H ∧ ∀ i, controlled (M := M) (ball c R) (Icc 0 t) k (1/2) H (f i) := by
  obtain ⟨C,hC,h⟩ := jets_to_controlled M ℝ k (1/2) t (by norm_num) (by norm_num) ht
  obtain ⟨B,hB,hb⟩ := uniform_finite (Q := fun i b => Jets M (ball c R) (Icc 0 t)
      k (1/2) b (f i)) (by
    intro i
    obtain ⟨b,hb,hh⟩ := smoothJets ht hr k (hf i)
    exact ⟨b+1,by positivity,(hh (ContinuousLinearMap.id ℝ ℝ) (fun _ => le_rfl)).lower
      le_rfl (by linarith)⟩)
  refine ⟨C*B,mul_pos hC hB,fun i => h c R 0 t B ht (by simp) hB.le _ ?_⟩
  obtain ⟨b,hb',hh⟩ := hb i
  exact hh.lower le_rfl hb'

lemma controlMono {k : ℕ} {B C : ℝ} {f : Fn M ℝ}
    (h : controlled (M := M) (ball c R) (Icc 0 t) k (1/2) B f) (hl : B ≤ C) :
    controlled (M := M) (ball c R) (Icc 0 t) k (1/2) C f :=
  ⟨h.1,h.2.trans (ENNReal.ofReal_le_ofReal hl)⟩

structure SmoothCoeff {m : ℕ} (c : X M) (R t : ℝ) (Q : Coeff M ℝ m) : Prop where
  A : ∀ i j, ContDiffOn ℝ ∞ (fun p => Q.A p i j) (box c R t)
  B : ∀ i u w, ContDiffOn ℝ ∞ (fun p => Q.B p i u w) (box c R t)
  C : ∀ u w, ContDiffOn ℝ ∞ (fun p => Q.C p u w) (box c R t)

lemma highBounds {m : ℕ} (ht : 0 < t) (hr : 0 < R) (k : ℕ)
    {Q : Coeff M ℝ m} (hq : SmoothCoeff c R t Q) {l L : ℝ}
    (he : ∀ p ∈ cyl c R t, Flat.elliptic (M := M) l L (Q.A p)) :
    ∃ H : ℝ, 0 < H ∧ Localization.bounds (M := M) (ball c R) (Icc 0 t) k (1/2) l L H Q := by
  obtain ⟨A,ha,ha'⟩ := uniformControl ht hr k
    (fun ij : Ix M × Ix M => fun p => Q.A p ij.1 ij.2) (fun _ => hq.A _ _)
  obtain ⟨B,hb,hb'⟩ := uniformControl ht hr k
    (fun ij : Ix M × Fin m × Fin m => fun p => Q.B p ij.1 ij.2.1 ij.2.2)
    (fun _ => hq.B _ _ _)
  obtain ⟨C,hc,hc'⟩ := uniformControl ht hr k
    (fun ij : Fin m × Fin m => fun p => Q.C p ij.1 ij.2) (fun _ => hq.C _ _)
  exact ⟨A+B+C,by positivity,he,fun i j => controlMono (ha' (i,j)) (by linarith),
    fun i u w => controlMono (hb' (i,u,w)) (by linarith),
    fun u w => controlMono (hc' (u,w)) (by linarith)⟩

/-- Use the higher cylinder estimate with the full closed time interval at every order. Only the spatial ball shrinks. -/
lemma gain {m : ℕ} (ht : 0 < t) {r : ℝ} (hr : 0 < r) (hR : r < R)
    {Q : Coeff M ℝ m} (hq : SmoothCoeff c R t Q) {l L : ℝ} (hl : 0 < l) (hL : l ≤ L)
    (he : ∀ p ∈ cyl c R t, Flat.elliptic (M := M) l L (Q.A p))
    {v f : Unknown M ℝ m} (hs : solves (M := M) (ball c R) (Icc 0 t) Q v f)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (box c R t))
    (hz : ∀ i, ContDiffOn ℝ ∞ (fun p => v i (p.1,0)) (box c R t))
    {B : ℝ} (hb : 0 ≤ B) (hv : ∀ i, controlled (M := M) (ball c R) (Icc 0 t) 2 (1/2) B (v i))
    (i : Fin m) : ContDiffOn ℝ ∞ (v i) (cyl c r t) := by
  have hr' := hr.trans hR
  have ha : (0 : ℝ) < 1/2 := by norm_num
  have ha' : (1 : ℝ)/2 < 1 := by norm_num
  obtain ⟨U,hU,hu⟩ := controlled_to_jets M ℝ 2 (1/2) t ha ha' ht
  have hsup (j) : supCost (M := M) (cyl c R t) (v j) ≤ ENNReal.ofReal (U*B) := by
    have h := hu c R 0 t B ht (by simp) hb _ (hv j)
    exact iSup_le fun p => iSup_le fun hp => ENNReal.ofReal_le_ofReal (h.val.norm p hp)
  apply contDiffOn_infty.mpr
  intro n
  let k := 2*n
  obtain ⟨H,hH,hQ⟩ := highBounds ht hr' k hq he
  obtain ⟨F,hF,hf'⟩ := uniformControl ht hr' k f hf
  obtain ⟨Z,hZ,hz'⟩ := uniformControl ht hr' (k+2) (fun j p => v j (p.1,0)) hz
  obtain ⟨C,N,hC,h⟩ := local_schauder M ℝ m k (1/2) l L H t ha ha' hl hL hH.le ht
  let δ := min 1 (R-r)
  have hd : δ ∈ Ioc (0:ℝ) 1 := ⟨lt_min one_pos (sub_pos.mpr hR),min_le_left _ _⟩
  have hgap : r+δ ≤ R := by linarith [show δ ≤ R-r from min_le_right _ _]
  have est := h c r R 0 t 0 δ hr hd hgap le_rfl ht (by simp) (.inl rfl)
    Q hQ v f hs F (U*B) Z hF.le (mul_nonneg hU.le hb) hZ.le hf'
    (fun j => ⟨(hv j).1,(hv j).2.trans_lt ENNReal.ofReal_lt_top,hsup j⟩)
    (fun _ => hz') i
  obtain ⟨D,_,hd'⟩ := controlled_to_jets M ℝ (k+2) (1/2) t ha ha' ht
  simp only [ite_true] at est
  have hd0 := hd.1
  exact jointJets ht n (show 2*n ≤ k+2 by unfold k; omega)
    (hd' c r 0 t _ ht (by simp) (by positivity) _ est)

open Localization.Bundle hiding frame
lemma smoothCorrected (hM : Closed M) (ht : 0 < t) (hg : IsFlow g (Icc 0 t))
    (P : SchauderCover (background hM (g t))) (j : Fin P.count)
    {W : Correction (realLine M)} (hw : W.smooth (closedBall (P.center j) (P.R j))) :
    SmoothCoeff (P.center j) (P.R j) t (corrected P j W (data (g t) g t)) := by
  let a := Localization.Bundle.frame P j
  let D := data (g t) g t
  let S := box (P.center j) (P.R j) t
  have hm : S ⊆ slab a t := prod_mono (P.inside j) Subset.rfl
  have A (i k) : ContDiffOn ℝ ∞ (fun p => D.A a p i k) S :=
    (contDiffOn_pi.mp (contDiffOn_pi.mp (smoothA a hg.1) i) k).mono hm
  have B (i u w) : ContDiffOn ℝ ∞ (fun p => D.B a p i u w) S :=
    (contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp (smoothB a ht hg.1) i) u) w).mono hm
  have C (u w) : ContDiffOn ℝ ∞ (fun p => D.C a p u w) S :=
    (contDiffOn_pi.mp (contDiffOn_pi.mp (smoothC a ht hg) u) w).mono hm
  have pull {f : X M → ℝ} (hf : ContDiffOn ℝ ∞ f (closedBall (P.center j) (P.R j))) :
      ContDiffOn ℝ ∞ (fun p => f p.1) S :=
    hf.comp contDiffOn_fst (fun _ hp => hp.1)
  refine ⟨A,fun i u w => ?_,fun u w => ?_⟩
  · simp only [corrected,show ∀ r : ℝ, (RCLike.ofReal r : ℝ) = r from fun _ => rfl]
    exact (B i u w).add (ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
      (A k l).mul (pull (hw.2.1 k l i u w)))
  · simp only [corrected,show ∀ r : ℝ, (RCLike.ofReal r : ℝ) = r from fun _ => rfl]
    exact ((C u w).add (ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
      (A k l).mul (pull (hw.2.2 k l u w)))).add
        (ContDiffOn.sum fun k _ => ContDiffOn.sum fun z _ =>
          (B k u z).mul (pull (hw.1 k z w)))

lemma rawSmooth (hM : Closed M) (ht : 0 < t) (hg : IsFlow g (Icc 0 t))
    {z : M → ℝ} (hz : Sm z) {v : ℝ → M → ℝ} (hv : Evolution hM g t z v)
    (P : SchauderCover (background hM (g t))) (j : Fin P.count) :
    ContDiffOn ℝ ∞ (fun p : X M × ℝ => v p.2 ((chart (Localization.Bundle.frame P j)).symm p.1))
      (cyl (P.center j) (P.r j) t) := by
  let G := background hM (g t)
  let D := data (g t) g t
  let a := Localization.Bundle.frame P j
  have ha : (0 : ℝ) < 1/2 := by norm_num
  have ha' : (1 : ℝ)/2 < 1 := by norm_num
  obtain ⟨l,L,hA⟩ := system hM ht hg ha ha'
  obtain ⟨V,hV⟩ := formulas G
  obtain ⟨W,hW,hw⟩ := represents_of_formula P (fun a => ⟨V a,hV a⟩) j
  obtain ⟨U,hU,hu⟩ := chart_control P (1/2) t ha ha' ht
  let B := (holderNorm G.atlas (Icc 0 t) 2 (1/2) v).toReal
  have hc := hu 0 t ht (by simp) 2 (.inr rfl) v hv.1 B ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal hv.1.2.2.2.1.ne).ge j
  have hs := raw_solves P ht hA hv.2.2 j hw (fun i => (hc i).1)
  have hq := smoothCorrected hM ht hg P j hW
  have he : ∀ p ∈ cyl (P.center j) (P.R j) t,
      Flat.elliptic (M := M) l L ((corrected P j W D).A p) :=
    fun p hp => hA.2.2.2.2.2.1 (P.index j) p
      ⟨outer_core P j (ball_subset_closedBall hp.1),hp.2⟩
  have hf (i : Fin (realLine M).rank) : ContDiffOn ℝ ∞ (rawComponents P 0 j i)
      (box (P.center j) (P.R j) t) := contDiffOn_const
  have hi (i : Fin (realLine M).rank) : ContDiffOn ℝ ∞
      (fun p => rawComponents P v j i (p.1,0)) (box (P.center j) (P.R j) t) := by
    change ContDiffOn ℝ ∞ (fun p : X M × ℝ => v 0 ((chart a).symm p.1)) (box (P.center j) (P.R j) t)
    rw [show v 0 = z from hv.2.1]
    have h := (hz.comp (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a)
      (mapsTo_univ _ _)).contDiffOn
    exact h.comp contDiffOn_fst (fun _ hp =>
      (domain_target (P.inside j hp.1)).1)
  exact gain ht (P.pos j) (P.margin j) hq hA.2.2.1 hA.2.2.2.1 he hs hf hi
    (mul_nonneg hU.le ENNReal.toReal_nonneg) hc 0

/-- Transfer smoothness on the smaller cylinders back through the covering charts. -/
theorem regularity (hM : Closed M) (ht : 0 < t) (hg : IsFlow g (Icc 0 t))
    {z : M → ℝ} (hz : Sm z) {v : ℝ → M → ℝ} (hv : Evolution hM g t z v) :
    Joint (Icc 0 t) v := by
  obtain ⟨P⟩ := exists_schauderCover (background hM (g t))
  rintro ⟨s,x⟩ ⟨hs,_⟩
  obtain ⟨j,hx,hj⟩ := P.covers x
  let a := Localization.Bundle.frame P j
  let q := fun p : ℝ × M => (chart a p.2,p.1)
  let S := cyl (P.center j) (P.r j) t
  let T := Icc 0 t ×ˢ (univ : Set M)
  let U := T ∩ q ⁻¹' S
  have he : ContMDiffAt M.model 𝓘(ℝ, X M) ∞ (chart a) x :=
    contMDiffAt_extChartAt' (by simpa [Sobolev.chart] using hx.1)
  have hq : ContMDiffAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, X M × ℝ) ∞ q (s,x) :=
    (he.comp (s,x) contMDiffAt_snd).prodMk_space contMDiffAt_fst
  have h := ((rawSmooth hM ht hg hz hv P j).contMDiffOn _ ⟨hj,hs⟩).comp
    (s,x) (hq.contMDiffWithinAt (s := U)) (show MapsTo q U S from fun _ h => h.2)
  have hc : U ∈ 𝓝[T] (s,x) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (hq.continuousAt.fst.preimage_mem_nhds (isOpen_ball.mem_nhds hj))] with p hp h'
    exact ⟨hp,h',hp.1⟩
  apply (h.mono_of_mem_nhdsWithin hc).congr_of_eventuallyEq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds' hx.1))] with p hp
    exact congrArg (v p.1) ((chart a).left_inv hp).symm
  · exact congrArg (v s) ((chart a).left_inv hx.1).symm

end IndexGeometry.GEO12.ReverseHeat

namespace IndexGeometry.GEO12

theorem entropyReverseHeat : Spec.entropyReverseHeat :=
  ReverseHeat.of_regularity fun _ hM _ _ _ ht hg _ hz _ hv =>
    ReverseHeat.regularity hM ht hg hz hv

end IndexGeometry.GEO12
