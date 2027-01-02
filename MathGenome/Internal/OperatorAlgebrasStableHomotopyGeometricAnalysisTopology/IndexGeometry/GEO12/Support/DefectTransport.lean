import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DefectTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_A05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_A02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DistanceCutoff
import MathGenome.Internal.RiemannianGeometry01.Geo0701.CompactMinimum
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.DefectTransport
open IndexGeometry.GEO12.Geometry RicciFlow DistanceCutoff PointedKernel
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} [ConnectedSpace M] {g : ℝ → RiemannianMetric M}
  {q : M} {b t H K B L C : ℝ} {φ : ℝ → ℝ}
set_option maxHeartbeats 1800000

lemma fin (m : RiemannianMetric M) (x y : M) : distance m x y ≠ ⊤ :=
  (LengthBridge.finite_iff m x y).mpr (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)

lemma complete (hc : Closed M) (m : RiemannianMetric M) :
    CompleteDistance m (distReal m) := by
  let := hc.1
  obtain ⟨R⟩ := Component.rebase_exists m hc.2
  have hd : CompleteDistance m (P202.CompleteExponentialData.lengthDistance R.k) :=
    ⟨R.B,R.k,R.L,R.j.1,R.i.1,R.diff,fun x v w => (R.iso x v w).symm,
      Geo0701.CompactMinimum.length_complete R.B R.k,rfl⟩
  have e : distReal m = P202.CompleteExponentialData.lengthDistance R.k :=
    funext fun x => funext fun y => (LengthBridge.native m (fin m x y)).trans (hd.native x y).symm
  rwa [e]

lemma gradient (hc : Closed M) (hp : Profile φ B) (x : M)
    (hx : MDifferentiableAt M.model 𝓘(ℝ, ℝ) (distReal (g t) q) x) :
    gradSq (g t) (cutoff g q φ H C L t) x ≤ B/L^2 * cutoff g q φ H C L t x := by
  let r := distReal (g t) q
  let F := fun s => scaled φ L (s + shift H C t)
  have d := (hp.scaled_smooth L).differentiable (by simp) (r x + shift H C t)
  have hf : HasDerivAt F (deriv (scaled φ L) (r x + shift H C t)) (r x) := by
    simpa using! d.hasDerivAt.comp (r x) ((hasDerivAt_id' (r x)).add_const (shift H C t))
  have hg := RampCalculus.support_gradSq (g t) hc.2 q hx rfl
    (Eventually.of_forall fun y => ⟨fin _ _ _,le_rfl⟩)
  change gradSq (g t) (F ∘ r) x ≤ B/L^2 * F (r x)
  unfold gradSq
  rw [RampCalculus.gradient_chain _ hx hf.differentiableAt,hf.deriv,map_smul,map_smul,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
  exact (mul_le_of_le_one_right (sq_nonneg _) hg.2).trans (hp.scaled_slope L _)

lemma strip (hb : b < H) (hk : 0 ≤ K)
    (hu : ∀ t ∈ Icc 0 b, ∀ x, rmNorm (g t) x ≤ K/(H-t)) : StripBound g (Icc 0 b) :=
  fun _ sub _ => ⟨K/(H-b), fun s hs x => (hu s (sub hs) x).trans
    (div_le_div_of_nonneg_left hk (sub_pos.mpr hb) (sub_le_sub_left (sub hs).2 H))⟩

def SupportAt (g : ℝ → RiemannianMetric M) (h : ℝ → M → ℝ) (k t : ℝ) (x : M) :=
  ∃ (f : M → ℝ) (u : ℝ → ℝ) (v : ℝ), (∃ U ∈ 𝓝 x, ScalarOn M U f) ∧
    f x = h t x ∧ (∀ᶠ y in 𝓝 x, f y ≤ h t y) ∧
    HasDerivAt u v t ∧ u t = h t x ∧ (∀ᶠ s in 𝓝 t, u s ≤ h s x) ∧
    v - laplacian (g t) f x ≤ k * h t x

open private spatial from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PointedCutoffTesting

lemma compare (hc : Closed M) (hb : 0 < b) (hg : IsFlow g (Icc 0 b))
    {h w : ℝ → M → ℝ} {k : ℝ}
    (ch : ContinuousOn (Function.uncurry h) (Icc 0 b ×ˢ univ))
    (hs : ∀ t ∈ Ioo 0 b, ∀ x, SupportAt g h k t x)
    (hw : KernelDuality.Joint (Icc 0 b) w)
    (dw : ∀ s ∈ Icc 0 b, ∀ x, HasDerivWithinAt (fun r => w r x)
      (laplacian (g s) (w s) x) (Icc 0 b) s) (hi : ∀ x, h 0 x ≤ w 0 x)
    (r : ℝ) (hr : r ∈ Icc 0 b) (y : M) : Real.exp (-k*r) * h r y ≤ w r y := by
  let := hc.1
  let E := fun s => Real.exp (-k*s)
  let F := fun z : ℝ × M => E z.1 * h z.1 z.2 - w z.1 z.2
  have cf : ContinuousOn F (Icc 0 b ×ˢ univ) :=
    (((continuous_const.mul continuous_fst).rexp.continuousOn).mul ch).sub hw.continuousOn
  have cr : ContinuousOn (fun s => F (s,y)) (Icc 0 b) :=
    cf.comp (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h,trivial⟩)
  apply sub_nonpos.mp
  refine ContinuousWithinAt.closure_le (f := fun s => F (s,y)) (g := fun _ => 0)
    (show r ∈ closure (Ico 0 b) by rw [closure_Ico hb.ne]; exact hr)
    ((cr r hr).mono Ico_subset_Icc_self) continuousWithinAt_const ?_
  intro s hsb
  by_contra! hp
  let G := fun z : ℝ × M => (b-z.1)*F z
  have hy : (s,y) ∈ Icc 0 b ×ˢ (univ : Set M) := ⟨Ico_subset_Icc_self hsb,trivial⟩
  obtain ⟨⟨t,x⟩,⟨ht,_⟩,hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    ⟨_,hy⟩ (show ContinuousOn G _ from (continuousOn_const.sub continuousOn_fst).mul cf)
  have pos : 0 < (b-t)*F (t,x) := (mul_pos (sub_pos.mpr hsb.2) hp).trans_le (hm hy)
  have pt := pos_of_mul_pos_right pos (sub_nonneg.mpr ht.2)
  have tb : t < b := ht.2.lt_of_ne (by intro e; change t = b at e; simp [e] at pos)
  have ot : 0 < t := ht.1.lt_of_ne (by
    intro e
    change 0 = t at e
    subst t
    exact (not_lt_of_ge (hi x)) (by simpa [F,E] using pt))
  obtain ⟨f,u,v,⟨U,hU,hf⟩,fx,lf,du,ut,lu,rate⟩ := hs t ⟨ot,tb⟩ x
  have dom : DirichletKernels.Domain univ x := ⟨hc.2,isOpen_univ,isCompact_univ.closure,
    trivial,by simp⟩
  have he : 0 < E t := Real.exp_pos _
  have lap := spatial dom hb hg ht (mem_univ x) hU
    (f := fun z => E t * f z) (contMDiffOn_const.mul hf) (KernelDuality.slice hw ht) (by
      filter_upwards [lf] with z hz
      have hh : (b-t)*F (t,z) ≤ (b-t)*F (t,x) := hm (show (t,z) ∈ _ from ⟨ht,trivial⟩)
      change E t * f z - w t z ≤ E t * f x - w t x
      rw [fx]
      exact (sub_le_sub (mul_le_mul_of_nonneg_left hz he.le) (le_refl (w t z))).trans (le_of_mul_le_mul_left hh (sub_pos.mpr tb)))
  have eq : laplacian (g t) (fun z => E t * f z) x = E t * laplacian (g t) f x := by
    have d : deriv (fun z : ℝ => E t * z) = fun _ => E t := by
      funext z
      simpa using! ((hasDerivAt_id' z).const_mul (E t)).deriv
    have l := RampCalculus.laplacian_chain (g t) isOpen_interior
      (hf.mono interior_subset) (mem_interior_iff_mem_nhds.mpr hU)
      (F := fun z => E t * z) (contDiff_const.mul contDiff_id)
    rw [d,deriv_const,zero_mul,add_zero] at l
    exact l
  rw [eq] at lap
  have dw := (dw t ht x).hasDerivAt (mem_of_superset (Ioo_mem_nhds ot tb) Ioo_subset_Icc_self)
  have de : HasDerivAt E (E t * -k) t := by
    simpa [E] using ((hasDerivAt_id' t).const_mul (-k)).exp
  have dm : IsLocalMax (fun s => (b-s)*(E s*u s-w s x)) t := by
    filter_upwards [lu,Ioo_mem_nhds ot tb] with z hz hz'
    change (b-z)*(E z*u z-w z x) ≤ (b-t)*(E t*u t-w t x)
    rw [ut]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le) (le_refl (w z x)))
      (sub_nonneg.mpr hz'.2.le)).trans (hm (show (z,x) ∈ _ from ⟨Ioo_subset_Icc_self hz',trivial⟩))
  have e := dm.hasDerivAt_eq_zero (((hasDerivAt_id' t).const_sub b).mul ((de.mul du).sub dw))
  rw [ut] at e
  change 0 < E t*h t x-w t x at pt
  linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr tb.le)
    (show E t * -k * h t x + E t * v - laplacian (g t) (w t) x ≤ 0 by
      linarith [mul_le_mul_of_nonneg_left rate he.le])]

open P202.Geometry P202.Geometry.SmoothMetrics P202.CompleteExponentialData
open P202.CurveData (PiecewiseC1Curve speed)
open Component RampCalculus

/-- Simultaneous upper tests of the distance, with the initial index interval
chosen independently at each contact point. -/
lemma upper (hc : Closed M) (hg : IsFlow g (Icc 0 b)) (hstrip : StripBound g (Icc 0 b))
    (ht : t ∈ Ioo 0 b) (q x : M) {a R : ℝ} (ha : 0 < a)
    (hr : a ≤ distReal (g t) q x) (hn : 0 ≤ R) (hk : ∀ y, rmNorm (g t) y ≤ R) :
    ∃ (f : M → ℝ) (u : ℝ → ℝ) (v : ℝ) (U : Set M), IsOpen U ∧ x ∈ U ∧
      ScalarOn M U f ∧ f x = distReal (g t) q x ∧
      (∀ᶠ y in 𝓝 x, distReal (g t) q y ≤ f y) ∧
      HasDerivAt u v t ∧ u t = distReal (g t) q x ∧
      (∀ s, distReal (g s) q x ≤ u s) ∧
      laplacian (g t) f x ≤ v + (M.dim+1:ℝ)*(1/a+a*R) := by
  let := hc.1
  let : CompactSpace (connectedComponent q) := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  let : ConnectedSpace (connectedComponent q) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let m := g t
  let r := distReal m q x
  let y : connectedComponent q := ⟨x,(LengthBridge.finite_iff m q x).mp (fin m q x)⟩
  let o : connectedComponent q := ⟨q,mem_connectedComponent⟩
  obtain ⟨S,p,hi,hp,he⟩ := Component.presentation hc.2 q
  obtain ⟨i,hl,_⟩ := Component.immersion hi hp he
  let G := pullbackMetric (Transport.metric m) _ i
  have dist (z : connectedComponent q) : lengthDistance G o z = distReal m q z.val :=
    (congrArg sInf (pathLengths_pull m i hp he o z)).trans (LengthBridge.native m (fin _ _ _)).symm
  obtain ⟨A⟩ := rebase_exists m hc.2
  obtain ⟨iso,inc⟩ := inclusion A i hl
  obtain ⟨D,hD,_⟩ := Geo0701.C0103.exists_unique G
  obtain ⟨T,hT,_⟩ := Geo0701.C0201.curvature_and_commutators.2.1 D
  obtain ⟨F,hF⟩ := Geo0701.C0105.family_exists S D
  obtain ⟨J,c,hc',hj,hq,hx,unit,f,sm,val,up,idx⟩ :=
    Support.intrinsicIndexSupport S G (Geo0701.CompactMinimum.length_complete S G)
      D hD T hT F hF o y r a (dist y) ha hr
  let γ := PiecewiseCurves.postcompose _ i.smooth
    (CompleteExponentialMinimizers.geodesicRepresentative D J c hc' (ha.le.trans hr) hj)
  have vel (s) (hs : s ∈ Icc 0 r) :
      P202.CurveData.velocity M.presentation γ s = i.differential (c s).1 (c s).2 :=
    PiecewiseCurves.velocity_eq (PiecewiseCurves.HasVelocityAt.postcomp i.smooth
      (MetricGeodesicCompleteness.geodesic_hasVelocityAt D hc' (hj hs)) _ (i.isDifferential _))
  have speed1 (s) (hs : s ∈ Icc 0 r) : speed (Transport.metric m) γ s = 1 := by
    unfold speed
    rw [vel s hs]
    exact unit s (hj hs)
  have ti : t ∈ interior (Icc 0 b) := by rwa [interior_Icc]
  obtain ⟨int,der⟩ := energy_time_derivative γ ti hg (rate_of_strip hstrip)
  have bound (s) (hs : s ∈ Icc 0 a) : pathRicci γ m s ≤ (M.dim+1:ℝ)*R := by
    have e := path_speed_sq γ m s
    rw [speed1 s ⟨hs.1,hs.2.trans hr⟩,one_pow] at e
    apply (le_abs_self _).trans
    apply (ricci_bound _ _ _).trans
    rw [← e,one_mul]
    exact mul_le_mul (by linarith) (hk _) (Real.sqrt_nonneg _) (by positivity)
  obtain ⟨W,hw,hy,hs⟩ := chart_domain hc.2 hp x (h := f) (by rw [show p x = y from he y]; exact sm)
  let e := Sobolev.chart x
  let U := e.source ∩ e ⁻¹' W
  let u := f ∘ p ∘ e.symm
  have ho : IsOpen U := (continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) hw
  have hu : x ∈ U := ⟨mem_extChartAt_source _,hy⟩
  have smooth : ScalarOn M U (u ∘ e) := by
    apply (contMDiffOn_iff_contDiffOn.mpr hs).comp
    · exact (contMDiffOn_extChartAt (x := x)).mono (by
        simpa only [U,e,Sobolev.chart,extChartAt_source] using
          (inter_subset_left : e.source ∩ e ⁻¹' W ⊆ e.source))
    exact fun _ h => h.2
  refine ⟨_,_,_,U,ho,hu,smooth,?_,?_,der.add_const ((r-0)/2),
    (unit_action γ _ speed1).trans (sub_zero r),?_,?_⟩
  · change f (p (e.symm (e x))) = r
    rw [e.left_inv hu.1,show p x = y from he y,val]
  · have tend : Tendsto p (𝓝 x) (𝓝 y) := by
      simpa only [show p x = y from he y] using (hp x).1.tendsto
    filter_upwards [tend.eventually up,ho.eventually_mem hu] with z hz hz'
    change distReal m q z ≤ f (p (e.symm (e z)))
    rw [e.left_inv hz'.1]
    rw [dist] at hz
    have ez : (p z).val = z := congrArg Subtype.val (he ⟨z,(LengthBridge.finite_iff m q z).mp (fin _ _ _)⟩)
    rwa [ez] at hz
  · intro s
    have h := (LengthBridge.path (g s) γ).2
    rw [show γ 0 = q from congrArg Subtype.val hq,show γ r = x from congrArg Subtype.val hx] at h
    exact h.trans (length_le_action γ _)
  have hd := hs.contDiffAt (hw.mem_nhds hy)
  rw [chart_laplacian m hc.2 x (hd.of_le (by simp)) ho hu smooth]
  obtain ⟨E,hE⟩ := RicciScalarBianchi.exists_orthonormal_basis G y
  have tr := trace_pull hc.2 A iso hD hF he f y hd E hE
  refine tr.trans_le ((idx E hE).trans ?_)
  have ric (s) (hs : s ∈ Icc 0 r) :
      P202.RicciData.ricci T (c s).1 (c s).2 (c s).2 = pathRicci γ m s := by
    unfold pathRicci pathVelocity
    rw [vel s hs]
    exact ricci_pull A i iso inc hD hT _ _
  refine le_trans (le_of_eq (congrArg₂ (· + ·) ?_ ?_)) (by
    simpa only [add_sub_cancel_right] using index_error ha hr (n := (M.dim:ℝ)+1) (by simp) hn int bound)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha.le]
    intro s h
    exact congrArg (fun z => (M.dim:ℝ)/a^2-(s/a)^2*z) (ric s ⟨h.1,h.2.trans hr⟩)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr]
    intro s h
    exact congrArg Neg.neg (ric s ⟨ha.le.trans h.1,h.2⟩)

lemma joint (hg : IsFlow g (Icc 0 b)) (hs : StripBound g (Icc 0 b)) (q : M) (H C : ℝ) :
    ContinuousOn (fun z : ℝ × M => distReal (g z.1) q z.2 + shift H C z.1)
      (Icc 0 b ×ˢ univ) := by
  have hd := joint_distance q hg hs (fun _ _ => LengthBridge.continuous _ _)
  have h : ContinuousOn (fun z : ℝ × M => distReal (g z.1) q z.2) (Icc 0 b ×ˢ univ) :=
    fun z hz => (ENNReal.continuousAt_toReal (fin _ _ _)).comp_continuousWithinAt (f := fun w : ℝ × M => distance (g w.1) q w.2) (hd z hz)
  exact h.add
    (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.sub continuousOn_fst).sqrt))

lemma supports (hc : Closed M) (hg : IsFlow g (Icc 0 b)) (hb : b < H)
    (hk : 0 ≤ K) (hu : ∀ t ∈ Icc 0 b, ∀ x, rmNorm (g t) x ≤ K/(H-t))
    (hC : (M.dim+1:ℝ)*(1+K) ≤ C) (hp : Profile φ B) (hL : 0 < L)
    (hs : Real.sqrt H ≤ L - 2*C*Real.sqrt H) (ht : t ∈ Ioo 0 b) (x : M) :
    SupportAt g (cutoff g q φ H C L) (B/L^2) t x := by
  have htH := ht.2.trans hb
  have ht' : t ∈ Ico 0 H := ⟨ht.1.le,htH⟩
  have hst := strip hb hk hu
  let r := distReal (g t) q x
  let c := shift H C t
  let h := cutoff g q φ H C L
  have hC' : 0 ≤ C := le_trans (by positivity) hC
  by_cases hlt : r + c < L
  · have cont := (joint hg hst q H C).continuousAt (x := (t,x))
      (prod_mem_nhds (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self) univ_mem)
    have near : ∀ᶠ z : ℝ × M in 𝓝 (t,x), h z.1 z.2 = 1 := by
      filter_upwards [cont.eventually (gt_mem_nhds hlt)] with z hz
      exact hp.plateau _ ((div_le_one hL).mpr hz.le)
    have e : h t x = 1 := near.self_of_nhds
    refine ⟨fun _ => 1,fun _ => 1,0,⟨univ,univ_mem,contMDiffOn_const⟩,e.symm,?_,
      hasDerivAt_const _ _,e.symm,?_,?_⟩
    · filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually near]
        with y hy using hy.ge
    · filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually near]
        with s hs' using hs'.ge
    · change 0 - _ ≤ _ * h t x
      rw [laplacian_const,e,sub_zero,mul_one]
      exact div_nonneg hp.pos.le (sq_nonneg _)
  have ha := Real.sqrt_pos.mpr (sub_pos.mpr htH)
  obtain ⟨f,u,v,U,ho,hx,hf,fx,lf,du,ut,lu,lap⟩ :=
    upper hc hg hst ht q x ha (transition ht' hC' hs (le_of_not_gt hlt))
      (div_nonneg hk (sub_nonneg.mpr htH.le)) (hu t (Ioo_subset_Icc_self ht))
  have bound : laplacian (g t) f x ≤ v + C / Real.sqrt (H-t) := by
    have e := typeI_error (c := (M.dim:ℝ)+1) (K := K) htH
    rw [neg_mul,neg_div,neg_inj] at e
    rw [e] at lap
    exact lap.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hC ha.le))
  have grad := support_gradSq (g t) hc.2 q (TensorCalculus.diff_scalar_on ho hx hf)
    fx (lf.mono fun y hy => ⟨fin _ _ _,hy⟩)
  let F := scaled φ L
  have hm : Antitone F := fun _ _ h => hp.decreasing (div_le_div_of_nonneg_right h hL.le)
  have sm := hp.scaled_smooth L
  let A := fun s => F (s+c)
  have ds : deriv A = fun s => deriv F (s+c) := by
    funext s
    simpa using! (((sm.differentiable (by simp) (s+c)).hasDerivAt).comp s
      ((hasDerivAt_id' s).add_const c)).deriv
  have dd : deriv (deriv A) r = deriv (deriv F) (r+c) := by
    rw [ds]
    simpa using! ((((contDiff_infty_iff_deriv.mp sm).2.differentiable (by simp) (r+c)).hasDerivAt).comp r
      ((hasDerivAt_id' r).add_const c)).deriv
  have sa : ContDiff ℝ ∞ A := sm.comp (contDiff_id.add contDiff_const)
  have d := du.add (shift_deriv C htH)
  have dt := ((sm.differentiable (by simp) (u t + shift H C t)).hasDerivAt).comp t d
  rw [ut] at dt
  refine ⟨A ∘ f,_,_,⟨U,ho.mem_nhds hx,(contMDiff_iff_contDiff.mpr sa).comp_contMDiffOn hf⟩,
    congrArg A fx,lf.mono (fun y hy => hm (add_le_add hy (le_refl c))),dt,?_,?_,?_⟩
  · exact congrArg (fun z => F (z+c)) ut
  · exact Eventually.of_forall fun s => hm (add_le_add (lu s) (le_refl (shift H C s)))
  · change deriv F (r+c) * _ - laplacian (g t) (A ∘ f) x ≤ B/L^2 * F (r+c)
    rw [laplacian_chain _ ho hf hx sa,show f x = r from fx,dd,ds]
    have e := hp.corrected_error L (r+c) _ grad
    change deriv F (r+c)*0 - deriv (deriv F) (r+c)*_ ≤ B/L^2 * F (r+c) at e
    linarith [mul_le_mul_of_nonpos_left bound (show deriv F (r+c) ≤ 0 from hm.deriv_nonpos)]

open KernelCompact KernelDuality DefectSign
variable {V : ∀ s, Volume (g s)} {u w : ℝ → M → ℝ}

open HeatIdentity in
lemma adjoint (hc : Closed M) (hb : 0 < b) (hg : IsFlow g (Icc 0 b))
    (hu : Kernel V 0 b q u) :
    KernelDuality.Joint (Ico 0 b) (D g b u) ∧
    ∀ w, TerminalEntropy.Forward g 0 b w →
      MonotoneOn (fun s => test V (D g b u) (w s) s) (Ico 0 b) := by
  let J := Ico 0 b
  have h0 := left_mem_Ico.mpr hb
  have hj : Convex ℝ J := convex_Ico (0:ℝ) b
  have hn := (window hb (.inr rfl) h0).2.1
  have hg' := restrictFlow hg Ico_subset_Icc_self
  have ht (s) (hs : s ∈ J) : 0 < b-s := sub_pos.mpr hs.2
  have dt (s) (_ : s ∈ J) : HasDerivWithinAt (fun r => b-r) (-1) J s :=
    (hasDerivWithinAt_id s J).const_sub b
  have eq (s) (hs : s ∈ J) : density (b-s) (pot b u s) = u s :=
    (kernelDefectSign hc inferInstance g 0 b hb hg V q u hu s hs).1
  have heat : ConjugateHeat g J (fun s => density (b-s) (pot b u s)) := by
    refine ⟨hu.1.1.congr (fun p h => congrFun (eq p.1 h.1) p.2),?_⟩
    intro t h x
    dsimp only
    rw [eq t h]
    exact (hu.1.2 t h x).congr (fun s hs => congrFun (eq s hs) x) (congrFun (eq t h) x)
  have jf := jointF (F := pot b u) hj hn h0 ht dt heat.1
  have jr := jointTime hj hn jf (ht := fun s => rate (g s) (b-s) (pot b u s))
    (fun s hs x => fRate x hs ht (dt s hs) heat (KernelDuality.slice jf hs))
  have jt : KernelDuality.Joint J (fun s _ => b-s : ℝ → M → ℝ) :=
    contMDiffOn_const.sub contMDiffOn_fst
  have jd : KernelDuality.Joint J (D g b u) := by
    apply ((((jt.mul ((lapJoint hj hg'.1 jf).sub jr)).add jf).sub
      (contMDiffOn_const (c := (M.dim:ℝ)/2))).mul hu.1.1).congr
    rintro ⟨s,x⟩ ⟨hs,_⟩
    dsimp only [D, defect,rate,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
    rw [eq s hs]
    have := ht s hs
    field_simp
    ring
  refine ⟨jd,fun w hw => testedMono (u := D g b u) hc V hb hg' hw jd
    (localConjugateHeat M g J hj hg' _ _ ht dt heat) ?_⟩
  intro s hs x
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (ht s hs).le)
    (square_nonneg _ _ _)) (HeatIdentity.pos x _ (ht s hs)).le)

lemma majorant [CompactSpace M] {f : M → ℝ} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ k : M → ℝ, ScalarOn M univ k ∧ ∀ x, k x ∈ Icc (f x) (f x + ε) := by
  let A := fun x => Icc (f x) (f x + ε)
  have loc (x) : ∃ c, ∀ᶠ y in 𝓝 x, c ∈ A y := by
    refine ⟨f x + ε/2,?_⟩
    filter_upwards [hf.continuousAt.eventually (gt_mem_nhds (show f x < f x + ε/2 by linarith)),
      hf.continuousAt.eventually (lt_mem_nhds (show f x - ε/2 < f x by linarith))]
      with y h1 h2 using ⟨h1.le,by linarith⟩
  obtain ⟨k,hk⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const M.model
    (n := ⊤) (t := A) (fun _ => convex_Icc _ _) loc
  exact ⟨k,k.contMDiff.contMDiffOn,hk⟩

lemma passToCutoff (hc : Closed M) (hb : 0 < b) (hg : IsFlow g (Icc 0 b))
    (V : ∀ s, Volume (g s)) (q : M) {h : ℝ → M → ℝ} {k : ℝ}
    (ch : ContinuousOn (Function.uncurry h) (Icc 0 b ×ˢ univ))
    (nn : ∀ t x, 0 ≤ h t x)
    (hs : ∀ t ∈ Ioo 0 b, ∀ x, SupportAt g h k t x)
    (p : M → ℝ) (cp : Continuous p) (np : ∀ x, 0 ≤ p x) (A : ℝ)
    (lower : ∀ w, TerminalEntropy.Forward g 0 b w →
      (∀ s ∈ Icc 0 b, ∀ x, Real.exp (-k*s) * h s x ≤ w s x) →
      A ≤ ∫ x, w 0 x * p x ∂(V 0).measure.μ) :
    A ≤ ∫ x, h 0 x * p x ∂(V 0).measure.μ := by
  let := hc.1
  have h0 : (0:ℝ) ∈ Icc 0 b := left_mem_Icc.mpr hb.le
  have c : Continuous (h 0) := continuousOn_univ.mp
    (ch.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨h0,trivial⟩))
  let μ := (V 0).measure.μ
  have tend : Tendsto (fun ε : ℝ => (∫ x, h 0 x * p x ∂μ) + ε * ∫ x, p x ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, h 0 x * p x ∂μ)) := by
    simpa using! (tendsto_const_nhds (x := ∫ x, h 0 x * p x ∂μ) (f := 𝓝[>] (0:ℝ))).add
      ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const (∫ x, p x ∂μ))
  apply ge_of_tendsto tend
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨f,hf,bounds⟩ := majorant c (show 0 < ε from he)
  obtain ⟨w,hw,ini,dw⟩ := (KernelCauchy.result_theorem hc inferInstance g 0 b hb hg V q f hf).2
  have cmp := compare hc hb hg ch hs hw dw (fun x => by rw [ini]; exact (bounds x).1)
  have fw : TerminalEntropy.Forward g 0 b w :=
    ⟨hw,dw,fun s h x => (mul_nonneg (Real.exp_pos _).le (nn s x)).trans (cmp s h x)⟩
  refine (lower w fw cmp).trans ?_
  rw [← integral_const_mul,← integral_add (cint hc (V 0) (c.fun_mul cp))
    ((cint hc (V 0) cp).const_mul ε)]
  apply integral_mono (cint hc (V 0) ((cont (KernelDuality.slice hw h0)).fun_mul cp))
    ((cint hc (V 0) (c.fun_mul cp)).add ((cint hc (V 0) cp).const_mul ε))
  intro x
  change w 0 x * p x ≤ h 0 x * p x + ε * p x
  rw [ini,← add_mul]
  exact mul_le_mul_of_nonneg_right (bounds x).2 (np x)

/-- Uniform in the regular end time, the curvature scale and the flow.
The two smallness tests use the smaller of the two radii. -/
theorem transport : transportType := by
  obtain ⟨φ,B,hp⟩ := DistanceCutoff.profile
  obtain ⟨c,hc,cmp⟩ := DistanceCutoff.comparison
  refine ⟨φ,B,hp,?_⟩
  intro M inst closed K hk
  have cn := hc M.dim
  let K' := K + ((M.dim:ℝ)+1)*(1+K)/c M.dim
  have kk : K ≤ K' := le_add_of_nonneg_right (by positivity)
  have hk' := hk.trans kk
  let C := c M.dim * (1+K')
  have hC : 0 < C := by unfold C; positivity
  have big : (M.dim+1:ℝ)*(1+K) ≤ C := by
    unfold C K'
    field_simp
    nlinarith
  refine ⟨C,hC,?_⟩
  intro g H b Q β hb bh hQ hβ small tiny hg hu V q u kern a v ha localBound L hL h
  have hL' : 1/20 ≤ L := by rcases hL with rfl|rfl <;> norm_num
  have lp : 0 < L := by linarith
  have sh : Real.sqrt H ≤ L - 2*C*Real.sqrt H := by linarith
  have sub : Icc 0 b ⊆ Ico 0 H := fun _ ht => ⟨ht.1,ht.2.trans_lt bh⟩
  have st := strip bh hk hu
  have bound (t) (ht : t ∈ Icc 0 b) (x) : rmNorm (g t) x ≤ K'/(H-t) :=
    (hu t ht x).trans (div_le_div_of_nonneg_right kk (sub_nonneg.mpr (sub ht).2.le))
  refine ⟨?_,fun t _ x hx => gradient closed hp x hx,?_⟩
  · intro p
    have d := cmp M closed.2 g (Icc 0 b) (fun t => distReal (g t)) (convex_Icc ..) hg
      (fun _ _ => complete closed _) st q p
    exact (d.2.2.2.2 H K' (hb.trans bh) hk' sub bound).2.2 φ B hp L lp sh
  have ch : ContinuousOn (Function.uncurry h) (Icc 0 b ×ˢ univ) :=
    hp.smooth.continuous.comp_continuousOn ((joint hg st q H C).div_const L)
  have nn (t) (x) : 0 ≤ h t x := (hp.range _).1
  have hs : ∀ t ∈ Ioo 0 b, ∀ x, SupportAt g h (B/L^2) t x :=
    fun _ ht x => supports closed hg bh hk hu big hp lp sh ht x
  have plateau (t) (x) (hr : distReal (g t) q x ≤ 1/Real.sqrt Q) : h t x = 1 := by
    apply hp.plateau
    apply (div_le_one lp).mpr
    unfold shift
    nlinarith [Real.sqrt_nonneg (H-t)]
  have h0 := left_mem_Ico.mpr hb
  have atime : a ∈ Ico 0 b := ⟨ha,sub_lt_self _ (by positivity)⟩
  obtain ⟨jd,mono⟩ := adjoint closed hb hg kern
  have sign (t) (ht : t ∈ Ico 0 b) (x) : 0 ≤ -v t x :=
    neg_nonneg.mpr ((kernelDefectSign closed inst g 0 b hb hg V q u kern t ht).2 x)
  have cv (t) (ht : t ∈ Ico 0 b) : Continuous (v t) := cont (KernelDuality.slice jd ht)
  constructor
  · have low := passToCutoff closed hb hg V q ch nn hs (fun x => -v 0 x)
      (cv 0 h0).neg (sign 0 h0) (β * Real.exp (-(B/L^2)*H))
    suffices β * Real.exp (-(B/L^2)*H) ≤ ∫ x, h 0 x * -v 0 x ∂(V 0).measure.μ by
      simp only [mul_neg,integral_neg] at this
      rw [neg_mul]
      exact le_neg.mp this
    apply low
    intro w hw cmpw
    have m := mono w hw h0 atime ha
    simp only [KernelCompact.test] at m
    simp only [mul_neg,integral_neg]
    refine le_trans ?_ (neg_le_neg m)
    let S := {x | distReal (g a) q x < 1/Real.sqrt Q}
    let μ := (V a).measure.μ
    let E := Real.exp (-(B/L^2)*H)
    have cdist : Continuous (distReal (g a) q) :=
      continuous_iff_continuousAt.mpr fun x =>
        (ENNReal.continuousAt_toReal (fin (g a) q x)).comp (LengthBridge.continuous _ _).continuousAt
    have meas : MeasurableSet S := (isOpen_lt cdist continuous_const).measurableSet
    have ca := Ico_subset_Icc_self atime
    have ia := cint closed (V a) (cv a atime).neg
    have iw := cint closed (V a) ((cont (KernelDuality.slice hw.1 ca)).mul (cv a atime).neg)
    calc
      _ ≤ (∫ x in S, -v a x ∂μ) * E := mul_le_mul_of_nonneg_right localBound (Real.exp_pos _).le
      _ = ∫ x in S, E * -v a x ∂μ := by rw [integral_const_mul,mul_comm]
      _ ≤ ∫ x in S, w a x * -v a x ∂μ := by
        apply setIntegral_mono_on (ia.const_mul E).integrableOn iw.integrableOn meas
        intro x hx
        apply mul_le_mul_of_nonneg_right _ (sign a atime x)
        have h1 := cmpw a ca x
        rw [plateau a x (le_of_lt hx),mul_one] at h1
        exact le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (atime.2.trans bh).le (neg_nonpos.mpr (div_nonneg hp.pos.le (sq_nonneg L))))) h1
      _ ≤ ∫ x, w a x * -v a x ∂μ := setIntegral_le_integral iw
        (Eventually.of_forall fun x => mul_nonneg (hw.2.2 a ca x) (sign a atime x))
      _ = _ := by simp only [mul_neg,integral_neg]; rfl
  · apply passToCutoff closed hb hg V q ch nn hs (u 0)
      (cont (KernelDuality.slice kern.1.1 h0)) (kern.2.1 0 h0).1
    intro w hw cmpw
    have e := cmpw b (right_mem_Icc.mpr hb.le) q
    rw [plateau b q (by unfold distReal; rw [distance_self,ENNReal.toReal_zero]; positivity),mul_one] at e
    exact e.trans_eq (TerminalEntropy.pairing closed inst g 0 b hb hg V q u kern w hw 0 h0).symm

end IndexGeometry.GEO12.DefectTransport
