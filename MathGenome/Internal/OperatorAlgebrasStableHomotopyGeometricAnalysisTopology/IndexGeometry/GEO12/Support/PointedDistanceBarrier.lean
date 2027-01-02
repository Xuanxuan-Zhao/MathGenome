import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CompleteLocalIsometry
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PointedDistanceBarrier
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DistanceCutoff

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.PointedKernel
open _root_.IndexGeometry.GEO12.Geometry RicciFlow DistanceCutoff
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {a b t L B K : ℝ} {φ : ℝ → ℝ}

/-- Error budget with a fixed half-unit initial ramp. -/
def rampError (n : ℕ) (K : ℝ) := ((n : ℝ)+1)*(1/(1/2:ℝ)+(1/2)*K)

def cost (B E : ℝ) := 2*B + 2*(B+1)*E

theorem scaled_error (hp : Profile φ B) (hL : 1 ≤ L)
    {E : ℝ} (he : 0 ≤ E) (r w D v : ℝ) (hv : v ∈ Icc (0:ℝ) 1)
    (hd : D ≤ w + E) :
    let F := scaled φ (3*L/4)
    deriv F r * w - (deriv F r * D + deriv (deriv F) r * v) ≤ cost B E / L := by
  intro F
  let R := 3*L/4
  have hR : 0 < R := by unfold R; linarith
  have hl : 0 < L := by linarith
  have hb := hp.pos
  have hm : Antitone F := fun _ _ h => hp.decreasing (div_le_div_of_nonneg_right h hR.le)
  have hs : -deriv φ (r/R) ≤ B+1 := by
    nlinarith [hp.slope (r/R), mul_le_of_le_one_right hb.le (hp.range (r/R)).2,
      sq_nonneg (deriv φ (r/R) + 1)]
  have h1 : -deriv F r ≤ 2*(B+1)/L := by
    change -deriv (scaled φ R) r ≤ _
    rw [hp.scaled_deriv, ← neg_div]
    refine (div_le_div_of_nonneg_right hs hR.le).trans ?_
    rw [div_le_div_iff₀ hR hl]
    unfold R
    nlinarith
  have h2 : B/R^2 * scaled φ R r ≤ 2*B/L := by
    refine (mul_le_of_le_one_right (by positivity) (hp.range (r/R)).2).trans ?_
    rw [div_le_div_iff₀ (by positivity) hl]
    have : L ≤ 2*R^2 := by unfold R; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hb.le]
  have h3 := (hp.corrected_error R r v hv).trans h2
  change deriv F r * 0 - deriv (deriv F) r * v ≤ _ at h3
  unfold cost
  rw [add_div, mul_div_right_comm _ E]
  linarith [mul_le_mul_of_nonneg_right h1 he,
    mul_le_mul_of_nonpos_left hd (show deriv F r ≤ 0 from hm.deriv_nonpos)]

def radial (φ : ℝ → ℝ) (L : ℝ) (r : ℝ≥0∞) :=
  scaled φ (3*L/4) (min r (ENNReal.ofReal (3*L/2))).toReal

theorem radial_continuous (hp : Profile φ B) (L : ℝ) : Continuous (radial φ L) :=
  (hp.scaled_smooth _).continuous.comp
    (show Continuous (fun r : ℝ≥0∞ => (min r (ENNReal.ofReal (3*L/2))).toReal) from
      continuous_iff_continuousAt.mpr fun r =>
        (ENNReal.continuousAt_toReal (ne_of_lt (lt_of_le_of_lt (min_le_right r (ENNReal.ofReal (3*L/2)))
          ENNReal.ofReal_lt_top))).comp (f := fun r => min r (ENNReal.ofReal (3*L/2)))
            (continuous_id.min continuous_const).continuousAt)

theorem radial_zero (hp : Profile φ B) (hL : 1 ≤ L) {r : ℝ≥0∞}
    (hr : ENNReal.ofReal (3*L/2) ≤ r) : radial φ L r = 0 := by
  unfold radial scaled
  rw [min_eq_right hr, ENNReal.toReal_ofReal (by linarith)]
  exact hp.vanishes _ ((le_div_iff₀ (by linarith : 0 < 3*L/4)).mpr (by linarith))

theorem radial_real (hp : Profile φ B) (hL : 1 ≤ L) {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    radial φ L r = scaled φ (3*L/4) r.toReal := by
  rcases le_total r (ENNReal.ofReal (3*L/2)) with h|h
  · simp [radial,min_eq_left h]
  rw [radial_zero hp hL h]
  symm
  apply hp.vanishes
  rw [ge_iff_le, le_div_iff₀ (by linarith : 0 < 3*L/4)]
  linarith [ (ENNReal.ofReal_le_iff_le_toReal hr).mp h ]

open P202.CurveData (PiecewiseC1Curve energy speed)

def rampTrace {r : ℝ} (γ : PiecewiseC1Curve M.presentation 0 r)
    (m : RiemannianMetric M) :=
  (∫ s in (0:ℝ)..(1/2:ℝ), (M.dim:ℝ)/(1/2:ℝ)^2 - (s/(1/2:ℝ))^2 * pathRicci γ m s) +
    (∫ s in (1/2:ℝ)..r, -pathRicci γ m s)

theorem action_support (hf : IsFlow g (Icc a b))
    (hk : ∀ s ∈ Icc a b, ∀ x, rmNorm (g s) x ≤ K) (hK : 0 ≤ K)
    (ht : t ∈ Ioo a b) {r : ℝ} (hr : 1/2 ≤ r)
    (γ : PiecewiseC1Curve M.presentation 0 r)
    (hu : ∀ s ∈ Icc 0 r, speed (Transport.metric (g t)) γ s = 1) :
    ∃ (u : ℝ → ℝ) (w : ℝ), HasDerivAt u w t ∧ u t = r ∧
      (∀ s, P202.CurveData.length (Transport.metric (g s)) γ ≤ u s) ∧
      rampTrace γ (g t) ≤ w + rampError M.dim K := by
  have hi : t ∈ interior (Icc a b) := by rwa [interior_Icc]
  have hs : StripBound g (Icc a b) :=
    fun _ h _ => ⟨K,fun s h' => hk s (h h')⟩
  obtain ⟨hint,hd⟩ := energy_time_derivative γ hi hf (rate_of_strip hs)
  refine ⟨_,_,hd.add_const ((r-0)/2), (unit_action γ _ hu).trans (sub_zero r),
    fun s => length_le_action γ _, ?_⟩
  have hb (s : ℝ) (h : s ∈ Icc (0:ℝ) (1/2)) :
      pathRicci γ (g t) s ≤ ((M.dim:ℝ)+1)*K := by
    have hh := path_speed_sq γ (g t) s
    rw [hu s ⟨h.1,h.2.trans hr⟩, one_pow] at hh
    apply (le_abs_self _).trans
    apply (ricci_bound _ _ _).trans
    rw [← hh, one_mul]
    exact mul_le_mul (by linarith) (hk t (interior_subset hi) _) (Real.sqrt_nonneg _) (by positivity)
  simpa only [add_sub_cancel_right, rampTrace, rampError] using
    index_error (by norm_num : (0:ℝ) < 1/2) hr (n := (M.dim:ℝ)+1) (by simp) hK hint hb

theorem laplacian_const (m : RiemannianMetric M) (x : M) (c : ℝ) :
    laplacian m (fun _ => c) x = 0 := by
  have h : Geometry.gradient m (fun _ => c) = Geometry.gradient m (fun _ => 0) := by
    funext y
    simp only [Geometry.gradient, sharp, d, mfderiv_const]
    rfl
  change divergence m _ x = _
  rw [h]
  simpa [laplacian] using MetricVariation.laplacian_scale m x 0 (fun _ => 0)


/-- Spatial second variation formulated intrinsically. The last equality
records the scalar chain rule with squared gradient v at the contact. -/
def SpatialRamp (m : RiemannianMetric M) (q x : M) (r : ℝ) : Prop :=
  ∃ (γ : PiecewiseC1Curve M.presentation 0 r), γ 0 = q ∧ γ r = x ∧
    (∀ s ∈ Icc 0 r, speed (Transport.metric m) γ s = 1) ∧
    ∃ (f : M → ℝ) (v : ℝ), f x = r ∧
      (∀ᶠ y in 𝓝 x, distance m q y ≠ ⊤ ∧ (distance m q y).toReal ≤ f y) ∧
      laplacian m f x ≤ rampTrace γ m ∧ v ∈ Icc (0:ℝ) 1 ∧
      ∀ F : ℝ → ℝ, ContDiff ℝ ∞ F →
        (∃ U ∈ 𝓝 x, ScalarOn M U (F ∘ f)) ∧
        laplacian m (F ∘ f) x = deriv F r * laplacian m f x + deriv (deriv F) r * v

def cutoff (g : ℝ → RiemannianMetric M) (q : M) (φ : ℝ → ℝ) (L : ℝ) (t : ℝ) (x : M) :=
  radial φ L (distance (g t) q x)

theorem radial_le (hp : Profile φ B) (hL : 1 ≤ L) {r : ℝ≥0∞} {u : ℝ}
    (hr : r ≠ ⊤) (hu : r.toReal ≤ u) :
    scaled φ (3*L/4) u ≤ radial φ L r := by
  rw [radial_real hp hL hr]
  exact hp.decreasing (div_le_div_of_nonneg_right hu (by linarith : 0 ≤ 3*L/4))

theorem distance_self (m : RiemannianMetric M) (q : M) : distance m q q = 0 := by
  refine le_antisymm ?_ bot_le
  unfold distance
  refine iInf_le_of_le (fun _ => q) (iInf_le_of_le contMDiffOn_const
    (iInf_le_of_le rfl (iInf_le_of_le rfl ?_)))
  simp [Geometry.length, velocity, mfderivWithin_const]
  change (∫⁻ _t in Geometry.unitInterval, ENNReal.ofReal (Real.sqrt (m.g q 0 0))) = 0
  simp


theorem barrier_of_ramps (q : M) (hf : IsFlow g (Icc a b))
    (hk : ∀ s ∈ Icc a b, ∀ x, rmNorm (g s) x ≤ K) (hK : 0 ≤ K)
    (hcont : ContinuousOn (fun z : ℝ × M => distance (g z.1) q z.2) (Icc a b ×ˢ univ))
    (hball : ∀ R : ℝ, ∃ C : Set M, IsCompact C ∧ ∀ s ∈ Icc a b, ∀ x,
      distance (g s) q x < ENNReal.ofReal R → x ∈ C)
    (hpath : ∀ s ∈ Icc a b, ∀ {r : ℝ} (γ : PiecewiseC1Curve M.presentation 0 r),
      γ 0 = q → distance (g s) q (γ r) ≠ ⊤ ∧
        (distance (g s) q (γ r)).toReal ≤ P202.CurveData.length (Transport.metric (g s)) γ)
    (hramp : ∀ t ∈ Ioo a b, ∀ x, distance (g t) q x ≠ ⊤ →
      1/2 ≤ (distance (g t) q x).toReal →
      SpatialRamp (g t) q x (distance (g t) q x).toReal) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 1 ≤ L → ∃ H, DistanceBarrier g a b q c L H := by
  obtain ⟨φ,B,hp⟩ := DistanceCutoff.profile
  have hb := hp.pos
  have he : 0 ≤ rampError M.dim K := by unfold rampError; positivity
  have hc : 0 < cost B (rampError M.dim K) := by unfold cost; positivity
  refine ⟨_,hc,?_⟩
  intro L hL
  have hl : 0 < L := by linarith
  have hR : 0 < 3*L/4 := by linarith
  let H := cutoff g q φ L
  have hn (s : ℝ) (y : M) : H s y ∈ Icc (0:ℝ) 1 := hp.range _
  refine ⟨H, (radial_continuous hp L).comp_continuousOn hcont, fun t _ => hn t, ?_, ?_,
    fun _ _ _ h => radial_zero hp hL h, ?_⟩
  · change radial φ L (distance (g b) q q) = 1
    rw [distance_self, radial_real hp hL ENNReal.zero_ne_top]
    exact hp.plateau _ (by simp)
  · obtain ⟨C,hC,hsub⟩ := hball (3*L/2)
    exact ⟨C,hC,fun t ht x hx => radial_zero hp hL (le_of_not_gt fun h => hx (hsub t ht x h))⟩
  intro t ht x
  have hi : Icc a b ∈ 𝓝 t := mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
  have hpos := (div_pos hc hl).le
  by_cases hz : H t x = 0
  · refine ⟨fun _ => 0,fun _ => 0,0,⟨univ,univ_mem,contMDiffOn_const⟩, hz.symm,
      Eventually.of_forall (fun y => (hn t y).1),hasDerivAt_const _ _,hz.symm,
      Eventually.of_forall (fun s => (hn s x).1),?_⟩
    simpa only [laplacian_const, sub_zero] using hpos
  have hfin : distance (g t) q x ≠ ⊤ :=
    fun h => hz (radial_zero hp hL (h.symm ▸ le_top))
  let r := (distance (g t) q x).toReal
  let F := scaled φ (3*L/4)
  have hval : H t x = F r := radial_real hp hL hfin
  by_cases hr : 1/2 ≤ r
  · obtain ⟨γ,hq,hx,hu,f,v,hfval,hupper,htrace,hv,hchain⟩ := hramp t ht x hfin hr
    obtain ⟨u,w,hd,huval,hlen,hw⟩ := action_support hf hk hK ht hr γ hu
    obtain ⟨hs,hlap⟩ := hchain F (hp.scaled_smooth _)
    have hdF := ((hp.scaled_smooth (3*L/4)).differentiable (by simp) (u t)).hasDerivAt.comp t hd
    rw [huval] at hdF
    refine ⟨F ∘ f,F ∘ u,deriv F r * w,hs,?_,?_,hdF,?_,?_,?_⟩
    · rw [Function.comp_apply,hfval,hval]
    · filter_upwards [hupper] with y hy
      exact radial_le hp hL hy.1 hy.2
    · rw [Function.comp_apply,huval,hval]
    · filter_upwards [hi] with s hs'
      have hy := hpath s hs' γ hq
      rw [hx] at hy
      exact radial_le hp hL hy.1 (hy.2.trans (hlen s))
    · rw [hlap]
      exact scaled_error hp hL he r w _ v hv (htrace.trans hw)
  have hnear : ∀ᶠ z : ℝ × M in 𝓝 (t,x), H z.1 z.2 = 1 := by
    have hlt : distance (g t) q x < ENNReal.ofReal (3*L/4) := by
      rw [ENNReal.lt_ofReal_iff_toReal_lt hfin]
      change r < _
      linarith
    have hc' := hcont.continuousAt (x := (t,x)) (prod_mem_nhds hi univ_mem)
    filter_upwards [hc'.eventually (gt_mem_nhds hlt)] with z hz'
    have hne := ne_of_lt (hz'.trans_le le_top)
    change radial φ L _ = _
    rw [radial_real hp hL hne]
    exact hp.plateau _ ((div_le_one hR).mpr ((ENNReal.lt_ofReal_iff_toReal_lt hne).mp hz').le)
  refine ⟨fun _ => 1, fun _ => 1, 0, ⟨univ,univ_mem,contMDiffOn_const⟩,
    hnear.self_of_nhds.symm, ?_, hasDerivAt_const _ _, hnear.self_of_nhds.symm, ?_, ?_⟩
  · filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hnear]
      with y hy using hy.ge
  · filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hnear]
      with s hs using hs.ge
  · simpa only [laplacian_const, sub_zero] using hpos


/-- Closed-strip distortion, including pairs in different components. -/
theorem distance_distortion (hf : IsFlow g (Icc a b)) (hk : StripBound g (Icc a b)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x y,
      distance (g t) x y ≤ ENNReal.ofReal (Real.exp (A * ‖t-s‖)) * distance (g s) x y := by
  obtain ⟨A,ha,hA⟩ := rate_of_strip hk _ (Subset.refl _) isCompact_Icc
  refine ⟨A,ha,?_⟩
  intro s hs t ht x y
  let C := Real.exp (A * ‖t-s‖)
  have hc : 1 ≤ C := Real.one_le_exp (by positivity)
  have hpos : 0 < C := zero_lt_one.trans_le hc
  have hspeed (p : M) (v : Tangent M p) :
      Real.sqrt ((g t).g p v v) ≤ C * Real.sqrt ((g s).g p v v) := by
    by_cases hv : v = 0
    · simp [hv]
    let f := fun r => (g r).g p v v
    have hp (r) : 0 < f r := (g r).positive p v hv
    have hd (r) (hr : r ∈ Icc a b) : HasDerivWithinAt (fun z => Real.log (f z))
        ((-2 * ricci (g r) p v v) / f r) (Icc a b) r :=
      (hf.2 r hr p v v).log (hp r).ne'
    have hb (r) (hr : r ∈ Icc a b) : ‖(-2 * ricci (g r) p v v) / f r‖ ≤ A := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hp r), div_le_iff₀ (hp r)]
      exact hA r hr p v
    have H := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hs ht
    rw [Real.norm_eq_abs] at H
    have H' := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp ((le_abs_self _).trans H))
    rw [Real.exp_add, Real.exp_log (hp t), Real.exp_log (hp s)] at H'
    change Real.sqrt (f t) ≤ C * Real.sqrt (f s)
    refine (Real.sqrt_le_sqrt H').trans ?_
    rw [Real.sqrt_mul hpos.le]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hpos.le, by nlinarith⟩)
      (Real.sqrt_nonneg _)
  have hn : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  change _ ≤ ENNReal.ofReal C * distance (g s) x y
  unfold distance
  simp only [ENNReal.mul_iInf_of_ne hn ENNReal.ofReal_ne_top]
  refine le_iInf fun c => le_iInf fun h => le_iInf fun h₀ => le_iInf fun h₁ =>
    iInf_le_of_le c (iInf_le_of_le h (iInf_le_of_le h₀ (iInf_le_of_le h₁ ?_)))
  unfold Geometry.length
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro r
  dsimp only
  rw [← ENNReal.ofReal_mul hpos.le]
  exact ENNReal.ofReal_le_ofReal (hspeed _ _)


theorem joint_distance (q : M) (hf : IsFlow g (Icc a b)) (hk : StripBound g (Icc a b))
    (hslice : ∀ t ∈ Icc a b, Continuous (distance (g t) q)) :
    ContinuousOn (fun z : ℝ × M => distance (g z.1) q z.2) (Icc a b ×ˢ univ) := by
  obtain ⟨A,_,hA⟩ := distance_distortion hf hk
  rintro ⟨t,x⟩ ⟨ht,_⟩
  let F (c : ℝ) (z : ℝ × M) :=
    ENNReal.ofReal (Real.exp (c * ‖z.1-t‖)) * distance (g t) q z.2
  have H (c : ℝ) : Tendsto (F c) (𝓝[Icc a b ×ˢ univ] (t,x)) (𝓝 (distance (g t) q x)) := by
    have h : Continuous (F c) :=
      (show Continuous (fun z : ℝ × M => ENNReal.ofReal (Real.exp (c * ‖z.1-t‖))) from
        ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (continuous_fst.sub continuous_const).norm))).ennreal_mul
        ((hslice t ht).comp continuous_snd)
        (fun _ => Or.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
        (fun _ => Or.inr ENNReal.ofReal_ne_top)
    have he : F c (t,x) = distance (g t) q x := by simp [F]
    exact he ▸ (show Tendsto (F c) (𝓝[Icc a b ×ˢ univ] (t,x)) (𝓝 (F c (t,x))) from
      h.continuousWithinAt)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (H (-A)) (H A)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have h := hA z.1 hz.1 t ht q z.2
    rw [norm_sub_rev] at h
    apply (mul_le_mul_of_nonneg_left h (show 0 ≤ ENNReal.ofReal (Real.exp (-A * ‖z.1-t‖)) from bot_le)).trans
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      neg_mul, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  · filter_upwards [self_mem_nhdsWithin] with z hz using hA t ht z.1 hz.1 q z.2

theorem common_ball (q : M) (hab : a < b) (hf : IsFlow g (Icc a b))
    (hk : StripBound g (Icc a b))
    (hproper : ∀ R : ℝ, IsCompact {x | distance (g a) q x ≤ ENNReal.ofReal R})
    (R : ℝ) : ∃ C : Set M, IsCompact C ∧ ∀ s ∈ Icc a b, ∀ x,
      distance (g s) q x < ENNReal.ofReal R → x ∈ C := by
  obtain ⟨A,ha,hA⟩ := distance_distortion hf hk
  refine ⟨_,hproper (Real.exp (A*(b-a))*R),?_⟩
  intro s hs x hx
  change distance (g a) q x ≤ _
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply (hA s hs a (left_mem_Icc.mpr hab.le) q x).trans
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ ha))) hx.le
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hs.1)]
  linarith [hs.2]


/-- Remaining one-slice facts use the extended C¹ distance on M. -/
structure SliceFacts (m : RiemannianMetric M) (q : M) : Prop where
  continuous : Continuous (distance m q)
  proper : ∀ R : ℝ, IsCompact {x | distance m q x ≤ ENNReal.ofReal R}
  path : ∀ {r : ℝ} (γ : PiecewiseC1Curve M.presentation 0 r), γ 0 = q →
    distance m q (γ r) ≠ ⊤ ∧
    (distance m q (γ r)).toReal ≤ P202.CurveData.length (Transport.metric m) γ
  ramp : ∀ x, distance m q x ≠ ⊤ → 1/2 ≤ (distance m q x).toReal →
    SpatialRamp m q x (distance m q x).toReal

theorem barrier_of_slices
    (h : ∀ {M : Manifold}, M.model.boundary M = ∅ → ∀ (m : RiemannianMetric M),
      Pointed.completeMetric m → ∀ q : M, SliceFacts m q) :
    distanceBarrierResult := by
  rintro M q a b hab hb g hf hc ⟨K,hK⟩
  have hs (t) (ht : t ∈ Icc a b) := h hb (g t) (hc t ht) q
  have ha := left_mem_Icc.mpr hab.le
  have hk : StripBound g (Icc a b) := fun _ hsub _ => ⟨K,fun t ht => hK t (hsub ht)⟩
  exact barrier_of_ramps q hf hK ((Real.sqrt_nonneg _).trans (hK a ha q))
    (joint_distance q hf hk (fun t ht => (hs t ht).continuous))
    (common_ball q hab hf hk (hs a ha).proper)
    (fun t ht => (hs t ht).path) (fun t ht => (hs t (Ioo_subset_Icc_self ht)).ramp)


namespace LengthBridge
open _root_.Manifold Support.AtlasComparison P202.Geometry.PiecewiseCurves
open P202.CurveData (CoordinateC1On)
variable (m : RiemannianMetric M)

def fiberNorm (x : M) : ENorm (Tangent M x) :=
  ⟨fun v => ENNReal.ofReal (Real.sqrt (m.g x v v))⟩

theorem fiberSMul (x : M) :
    letI := fiberNorm m x
    ENormSMulClass ℝ (Tangent M x) := by
  letI := fiberNorm m x
  constructor
  intro r v
  change ENNReal.ofReal (Real.sqrt (m.g x (r • v) (r • v))) =
    ‖r‖ₑ * ENNReal.ofReal (Real.sqrt (m.g x v v))
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc,
    ← sq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, ENNReal.ofReal_mul (norm_nonneg r),
    ofReal_norm_eq_enorm, ← Real.norm_eq_abs]

section

theorem path_eq (c : ℝ → M) (a b : ℝ) :
    letI := fiberNorm m
    pathELength M.model c a b = Geometry.length m c (Icc a b) := by
  letI := fiberNorm m
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  rfl

theorem distance_eq (x y : M) :
    letI := fiberNorm m
    distance m x y = riemannianEDist M.model x y := by
  letI := fiberNorm m
  letI := fiberSMul m
  refine le_antisymm (le_of_forall_gt fun r hr => ?_) ?_
  · obtain ⟨c,hx,hy,hc,h⟩ := exists_lt_of_riemannianEDist_lt hr
    rw [path_eq] at h
    exact lt_of_le_of_lt (iInf_le_of_le c (iInf_le_of_le hc
      (iInf_le_of_le hx (iInf_le_of_le hy le_rfl)))) h
  · refine le_iInf fun c => le_iInf fun hc => le_iInf fun hx => le_iInf fun hy => ?_
    exact (riemannianEDist_le_pathELength hc hx hy zero_le_one).trans_eq (path_eq m c _ _)

theorem triangle (x y z : M) : distance m x z ≤ distance m x y + distance m y z := by
  letI := fiberNorm m
  letI := fiberSMul m
  simp only [distance_eq]
  exact riemannianEDist_triangle

theorem comm (x y : M) : distance m x y = distance m y x := by
  letI := fiberNorm m
  letI := fiberSMul m
  rw [distance_eq,distance_eq,riemannianEDist_comm]

end

theorem smooth_piece {c : ℝ → M} {J : Set ℝ} (h : P202.CurveData.CoordinateC1On M.presentation c J)
    (hc : ContinuousOn c J) : ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 c J := by
  intro t ht
  obtain ⟨e,he,hp,f,hf,hft,heq⟩ := h t ht
  obtain ⟨U,hU,hx,F,hF,hrep⟩ :=
    SmoothManifolds.chartContDiffAt_of_compatible
      (M.presentation.smoothStructure.property.1.2 e he (Atlas.chart M (c t))
        (M.compatible (chart_mem_atlas _ _))) hp (mem_chart_source _ _)
  refine contMDiffWithinAt_iff_target.mpr ⟨hc t ht,?_⟩
  rw [contMDiffWithinAt_iff_contDiffWithinAt]
  change (e (c t)).val ∈ U at hx
  rw [← hft] at hx
  apply ((hF.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
    |>.comp t hf).contDiffWithinAt.congr_of_eventuallyEq_of_mem _ ht
  filter_upwards [hrep.comp_tendsto (hc t ht),heq] with s hs hs'
  simp only [Function.comp_apply, extValue, ← hs']
  exact hs.symm


theorem velocity_match {c : ℝ → M} {t : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) M.model c t)
    (hv : P202.CurveData.HasVelocityAt M.presentation c t (P202.CurveData.velocity M.presentation c t)) :
    (Atlas.tangentEquiv M (c t)).symm (P202.CurveData.velocity M.presentation c t) =
      mfderiv 𝓘(ℝ, ℝ) M.model c t (1 : ℝ) := by
  let p := c t
  have hx : c t ∈ (Atlas.chart M p).source := mem_chart_source _ _
  have hd := hasVelocityAt_coordinates hv (Atlas.chart M p) (Transport.index p).property hx
  have he := (Transport.coordinates p (c t) hx (mfderiv 𝓘(ℝ, ℝ) M.model c t (1:ℝ)))
  rw [(P202.MetricData.tangentRealization M.presentation).coordinates (Transport.index p) (c t) hx] at he
  apply (Atlas.tangentEquiv M (c t)).injective
  rw [LinearEquiv.apply_symm_apply]
  apply ((P202.MetricData.tangentStructure M.presentation).fiberCoordinates.equiv
    (Atlas.chart M p) (Transport.index p).property (c t) hx).injective
  refine Eq.trans ?_ he.symm
  unfold components
  refine Eq.trans ?_ (mfderiv_comp_apply (g := extChartAt M.model p) t (mdifferentiableAt_extChartAt hx) hc (1 : ℝ))
  rw [mfderiv_eq_fderiv]
  simp only [Function.comp_def, extValue]
  exact hd.deriv.symm

theorem piece_regular (c : PiecewiseC1Curve M.presentation a b) (i : Fin c.pieces) :
    ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 c (Icc (c.node i.castSucc) (c.node i.succ)) :=
  smooth_piece (c.regular i) (c.continuousOn.mono
    (Icc_subset_Icc (node_mem c i.castSucc).1 (node_mem c i.succ).2))

theorem length_eq (c : PiecewiseC1Curve M.presentation a b) :
    letI := fiberNorm m
    pathELength M.model c a b = ENNReal.ofReal (P202.CurveData.length (Transport.metric m) c) := by
  letI := fiberNorm m
  have hn (t : ℝ) : 0 ≤ P202.CurveData.speed (Transport.metric m) c t :=
    P202.Geometry.SmoothMetrics.tangentNorm_nonneg _ _ _
  rw [pathELength_eq_lintegral_mfderiv_Icc, P202.CurveData.length,
    intervalIntegral.integral_of_le c.ordered,
    ofReal_integral_eq_lintegral_ofReal (speed_integrable _ c).1 (Eventually.of_forall hn),
    restrict_Ioc_eq_restrict_Icc]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (ae_restrict_of_ae ((P202.CurveData.breakpoints c).finite_toSet.countable.ae_notMem volume))]
    with t ht he
  obtain ⟨i,hi⟩ := exists_piece_off_breakpoints c ht he
  have hd := ((piece_regular c i).contMDiffAt (Icc_mem_nhds hi.1 hi.2)).mdifferentiableAt one_ne_zero
  have hv := velocity_match hd (velocity_on_piece c i hi)
  change ENNReal.ofReal (Real.sqrt (m.g (c t) (mfderiv 𝓘(ℝ,ℝ) M.model c t (1:ℝ))
    (mfderiv 𝓘(ℝ,ℝ) M.model c t (1:ℝ)))) = _
  rw [← hv]
  rfl

theorem partition_bound (c : ℝ → M) {k : ℕ} (u : Fin (k+1) → ℝ)
    (hu : Monotone u)
    (h : ∀ i : Fin k, ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 c (Icc (u i.castSucc) (u i.succ))) :
    letI := fiberNorm m
    distance m (c (u 0)) (c (u (Fin.last k))) ≤ pathELength M.model c (u 0) (u (Fin.last k)) := by
  letI := fiberNorm m
  letI := fiberSMul m
  induction k with
  | zero =>
    change distance m (c (u 0)) (c (u 0)) ≤ _
    rw [distance_self]
    exact bot_le
  | succ k ih =>
    let i := Fin.last k
    have hprev := ih (fun j => u j.castSucc) (hu.comp (Fin.strictMono_castSucc.monotone))
      (fun j => by simpa only [Fin.succ_castSucc] using h j.castSucc)
    have hle := hu (Fin.castSucc_le_succ i)
    have hlast := riemannianEDist_le_pathELength (h i) rfl rfl hle
    rw [← distance_eq m] at hlast
    exact (triangle m _ (c (u i.castSucc)) _).trans
      ((add_le_add hprev hlast).trans_eq (pathELength_add (hu (Fin.zero_le _)) hle))

theorem path_bound (c : PiecewiseC1Curve M.presentation a b) :
    distance m (c a) (c b) ≤ ENNReal.ofReal (P202.CurveData.length (Transport.metric m) c) := by
  have H := partition_bound m c c.node c.monotone_node (piece_regular c)
  rw [c.first_node,c.last_node,length_eq] at H
  exact H


open P202.DistanceData P202.Geometry.LengthDistance

theorem short_curve {x y : M} {r : ℝ≥0∞} (hr : distance m x y < r) :
    ∃ c : PiecewiseC1Curve M.presentation 0 1, c 0 = x ∧ c 1 = y ∧
      ENNReal.ofReal (P202.CurveData.length (Transport.metric m) c) < r := by
  letI := fiberNorm m
  letI := fiberSMul m
  rw [distance_eq] at hr
  obtain ⟨c,hx,hy,hc,hl,_,_⟩ := exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
  have hreg (J : Set ℝ) : P202.CurveData.CoordinateC1On M.presentation c J := by
    intro t _
    have hd := (contMDiffAt_iff_target.mp (hc t)).2
    rw [contMDiffAt_iff_contDiffAt] at hd
    refine ⟨Atlas.chart M (c t),M.compatible (chart_mem_atlas _ _), mem_chart_source _ _,
      _,hd,extValue _ _ _,Eventually.of_forall fun s => (extValue _ _ _).symm⟩
  let γ : PiecewiseC1Curve M.presentation 0 1 :=
    ⟨zero_le_one,c,hc.continuous.continuousOn,1,fun i => (i.val : ℝ),
      fun i j hij => Nat.cast_le.mpr hij,by simp,by simp,fun _ => hreg _⟩
  refine ⟨γ,hx,hy,?_⟩
  rw [← length_eq]
  exact hl


theorem path (c : PiecewiseC1Curve M.presentation a b) :
    distance m (c a) (c b) ≠ ⊤ ∧
    (distance m (c a) (c b)).toReal ≤ P202.CurveData.length (Transport.metric m) c := by
  have h := path_bound m c
  refine ⟨ne_of_lt (h.trans_lt ENNReal.ofReal_lt_top),?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (length_nonneg _ _))

theorem basis_distance (x : M) :
    (𝓝 x).HasBasis (fun r : ℝ≥0∞ => 0 < r) (fun r => {y | distance m x y < r}) := by
  apply (basis_sets (𝓝 x)).to_hasBasis'
  · intro U hU
    obtain ⟨V,hVU,hV,hx⟩ := mem_nhds_iff.mp hU
    obtain ⟨r,hr,htrap⟩ := local_curve_trapping (Transport.metric m) x V hV hx
    refine ⟨ENNReal.ofReal r,ENNReal.ofReal_pos.mpr hr,?_⟩
    intro y hy
    obtain ⟨c,hx',hy',hl⟩ := short_curve m hy
    exact hVU (hy' ▸ htrap c hx' ((ENNReal.ofReal_lt_ofReal_iff hr).mp hl))
  · intro r hr
    obtain ⟨s,hs,hsr⟩ := exists_between hr
    have hn := ne_of_lt (hsr.trans_le le_top)
    obtain ⟨U,hU,hx,hshort⟩ := local_short_curves (Transport.metric m) x s.toReal
      (ENNReal.toReal_pos hs.ne' hn)
    filter_upwards [hU.mem_nhds hx] with y hy
    obtain ⟨a,b,c,hx',hy',hl⟩ := hshort y hy
    have h := path_bound m c
    rw [hx',hy'] at h
    exact h.trans_lt ((ENNReal.ofReal_lt_iff_lt_toReal (length_nonneg _ _) hn).mpr hl |>.trans hsr)

abbrev emetric : EMetricSpace M :=
  letI := PseudoEMetricSpace.ofEDistOfTopology (distance m) (distance_self m)
    (comm m) (triangle m) (basis_distance m)
  EMetricSpace.ofT0PseudoEMetricSpace M

theorem continuous (x : M) : Continuous (distance m x) := by
  letI := emetric m
  exact (continuous_const (y := x)).edist continuous_id

theorem complete (hc : Pointed.completeMetric m) :
    letI := emetric m
    CompleteSpace M := by
  letI := emetric m
  apply EMetric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨x,hx⟩ := hc u (EMetric.cauchySeq_iff.mp hu)
  exact ⟨x,EMetric.tendsto_nhds.mpr hx⟩


def ball (q : M) (r : ℝ) : Set M := {x | distance m q x ≤ ENNReal.ofReal r}

theorem ball_closed (q : M) (r : ℝ) : IsClosed (ball m q r) :=
  isClosed_le (continuous m q) continuous_const

theorem ball_net (q : M) {r R δ : ℝ} (hr : 0 ≤ r) (hd : 0 < δ) (hR : R < r + δ)
    {x : M} (hx : x ∈ ball m q R) :
    ∃ y ∈ ball m q r, distance m x y < ENNReal.ofReal δ := by
  by_cases h : distance m q x ≤ ENNReal.ofReal r
  · exact ⟨x,h,by rw [distance_self]; exact ENNReal.ofReal_pos.mpr hd⟩
  letI := fiberNorm m
  letI := fiberSMul m
  have H : distance m q x < ENNReal.ofReal (r + δ) :=
    lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < r + δ)).mpr hR)
  rw [distance_eq] at H
  obtain ⟨c,hq,hx',hc,hl⟩ := exists_lt_of_riemannianEDist_lt H
  have hu := (continuous m q).comp_continuousOn hc.continuousOn
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc zero_le_one hu
    (show ENNReal.ofReal r ∈ Icc (distance m q (c 0)) (distance m q (c 1)) by
      rw [hq,hx',distance_self]; exact ⟨bot_le,(lt_of_not_ge h).le⟩)
  change distance m q (c s) = _ at he
  refine ⟨c s, he.le, ?_⟩
  rw [comm, ← ENNReal.add_lt_add_iff_left (ENNReal.ofReal_ne_top (r := r)), ← he]
  have h₁ := riemannianEDist_le_pathELength (hc.mono (Icc_subset_Icc_right hs.2)) hq rfl hs.1
  have h₂ := riemannianEDist_le_pathELength (hc.mono (Icc_subset_Icc_left hs.1)) rfl hx' hs.2
  rw [distance_eq,distance_eq]
  have H' := (add_le_add h₁ h₂).trans_eq (pathELength_add hs.1 hs.2)
  rw [ENNReal.ofReal_add hr hd.le, ← he, distance_eq] at hl
  exact H'.trans_lt hl

theorem larger_ball (q : M) {r : ℝ} (hr : 0 ≤ r) (h : IsCompact (ball m q r)) :
    ∃ s > r, IsCompact (ball m q s) := by
  letI := emetric m
  letI : LocallyCompactSpace M := _root_.Manifold.locallyCompact_of_finiteDimensional M.model
  obtain ⟨δ,hδ,hc⟩ := h.exists_isCompact_cthickening
  refine ⟨r+δ/2,by linarith,hc.of_isClosed_subset (ball_closed m _ _) ?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := ball_net m q hr hδ (by linarith : r+δ/2 < r+δ) hx
  exact Metric.mem_cthickening_of_edist_le x y δ _ hy hxy.le


theorem proper (hc : Pointed.completeMetric m) (q : M) (R : ℝ) :
    IsCompact (ball m q R) := by
  letI := emetric m
  haveI : CompleteSpace M := complete m hc
  let S := {r : ℝ | 0 ≤ r ∧ IsCompact (ball m q r)}
  have h0 : (0:ℝ) ∈ S := by
    refine ⟨le_rfl, isCompact_singleton (x := q) |>.of_isClosed_subset (ball_closed m q 0) ?_⟩
    intro y hy
    change edist q y ≤ ENNReal.ofReal 0 at hy
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero, edist_eq_zero] at hy
    exact hy.symm
  by_contra hbad
  have hb : BddAbove S := by
    refine ⟨R,fun r hr => le_of_not_gt fun h => hbad (hr.2.of_isClosed_subset
      (ball_closed m q R) ?_)⟩
    exact fun y hy => le_trans hy (ENNReal.ofReal_le_ofReal h.le)
  have hs : IsCompact (ball m q (sSup S)) := by
    apply isCompact_iff_totallyBounded_isComplete.mpr
    refine ⟨EMetric.totallyBounded_iff.mpr ?_,(ball_closed m _ _).isComplete⟩
    intro ε hε
    obtain ⟨e,he,he'⟩ := exists_between hε
    have hn := ne_of_lt (he'.trans_le le_top)
    let δ := e.toReal / 2
    have hd : 0 < δ := half_pos (ENNReal.toReal_pos he.ne' hn)
    obtain ⟨r,hr,hlt⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨0,h0⟩)
      (sub_lt_self (sSup S) hd)
    obtain ⟨T,hT,hsub⟩ := EMetric.totallyBounded_iff.mp hr.2.totallyBounded
      _ (ENNReal.ofReal_pos.mpr hd)
    refine ⟨T,hT,?_⟩
    intro x hx
    obtain ⟨y,hy,hxy⟩ := ball_net m q hr.1 hd (sub_lt_iff_lt_add.mp hlt) hx
    obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp (hsub hy)
    refine mem_iUnion₂.mpr ⟨z,hz,Metric.mem_eball.mpr ?_⟩
    have ht := (edist_triangle x y z).trans
      (add_le_add (show edist x y ≤ ENNReal.ofReal δ from hxy.le) (Metric.mem_eball.mp hyz).le)
    rw [← ENNReal.ofReal_add hd.le hd.le, show δ + δ = e.toReal from add_halves _,
      ENNReal.ofReal_toReal hn] at ht
    exact ht.trans_lt he'
  have hn := le_csSup hb h0
  obtain ⟨s,hgt,hc'⟩ := larger_ball m q hn hs
  exact hgt.not_ge (le_csSup hb (show s ∈ S from ⟨hn.trans hgt.le,hc'⟩))

theorem finite_iff (x y : M) : distance m x y ≠ ⊤ ↔ y ∈ connectedComponent x := by
  rw [← path_exists M.presentation]
  constructor
  · intro hn
    obtain ⟨c,hx,hy,_⟩ := short_curve m (lt_top_iff_ne_top.mpr hn)
    exact ⟨0,1,c,hx,hy⟩
  · rintro ⟨a,b,c,rfl,rfl⟩
    exact (path m c).1

theorem native {x y : M} (hn : distance m x y ≠ ⊤) :
    (distance m x y).toReal = sInf (P202.DistanceData.pathLengths (Transport.metric m) x y) := by
  have h := (path_exists M.presentation x y).mpr ((finite_iff m x y).mp hn)
  refine le_antisymm (le_csInf ((pathLengths_nonempty_iff _ x y).mpr h) ?_) ?_
  · rintro L ⟨a,b,c,rfl,rfl,rfl⟩
    exact (path m c).2
  · apply le_of_forall_gt
    intro r hr
    obtain ⟨c,hx,hy,hl⟩ := short_curve m ((ENNReal.lt_ofReal_iff_toReal_lt hn).mpr hr)
    exact lt_of_le_of_lt (csInf_le (pathLengths_bddBelow _ _ _) ⟨0,1,c,hx,hy,rfl⟩)
      ((ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hr)).mp hl)

end LengthBridge

theorem barrier_of_spatial_ramps
    (h : ∀ {M : Manifold}, M.model.boundary M = ∅ → ∀ (m : RiemannianMetric M),
      Pointed.completeMetric m → ∀ q x : M, distance m q x ≠ ⊤ →
      1/2 ≤ (distance m q x).toReal → SpatialRamp m q x (distance m q x).toReal) :
    distanceBarrierResult := by
  apply barrier_of_slices
  intro M hb m hc q
  refine ⟨LengthBridge.continuous m q,LengthBridge.proper m hc q,?_,h hb m hc q⟩
  rintro r c rfl
  exact LengthBridge.path m c


namespace RampCalculus
open TensorCalculus Transport.Native
variable (m : RiemannianMetric M) {U : Set M} {f : M → ℝ} {x : M}

theorem d_comp {F : ℝ → ℝ} (hf : DiffScalar x f)
    (hF : DifferentiableAt ℝ F (f x)) (v : Tangent M x) :
    d (F ∘ f) x v = deriv F (f x) * d f x v := by
  unfold d
  rw [mfderiv_comp_apply x (mdifferentiableAt_iff_differentiableAt.mpr hF) hf,
    mfderiv_eq_fderiv]
  exact (fderiv_eq_smul_deriv (𝕜 := ℝ) (f := F) (x := f x)
    (d f x v)).trans (mul_comm _ _)

theorem pairing (y : M) (v : Tangent M y) :
    m.g y v (Geometry.gradient m f y) = d f y v :=
  metricDual M m y (mfderiv M.model 𝓘(ℝ, ℝ) f y).toLinearMap v

theorem smooth_gradient (ho : IsOpen U) (hf : ScalarOn M U f) :
    VectorFieldOn M U (Geometry.gradient m f) := by
  apply smooth_of_metric m ho
  intro B hb hsub Z hz
  exact (directional_smooth hb (hf.mono hsub) hz).congr (fun y _ => pairing m y _)

theorem gradient_chain {F : ℝ → ℝ} (hf : DiffScalar x f)
    (hF : DifferentiableAt ℝ F (f x)) :
    Geometry.gradient m (F ∘ f) x = deriv F (f x) • Geometry.gradient m f x := by
  apply metric_ext m
  intro i
  simp only [map_smul,smul_eq_mul,pairing,d_comp hf hF]

theorem hess_chain (ho : IsOpen U) (hf : ScalarOn M U f) (hx : x ∈ U)
    {F : ℝ → ℝ} (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) (u v : Tangent M x) :
    m.g x (leviCivita m (Geometry.gradient m (F ∘ f)) x u) v =
    deriv F (f x) * m.g x (leviCivita m (Geometry.gradient m f) x u) v +
    deriv (deriv F) (f x) * (d f x u * d f x v) := by
  let A := deriv F ∘ f
  have he : Geometry.gradient m (F ∘ f) =ᶠ[𝓝 x] A • Geometry.gradient m f := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact gradient_chain m (diff_scalar_on ho hy hf) (hF.differentiable (by simp) _)
  have hD := (contDiff_infty_iff_deriv.mp hF).2.differentiable (by simp)
  have hd := diff_scalar_on ho hx hf
  have ha : DiffScalar x A :=
    (mdifferentiableAt_iff_differentiableAt.mpr (hD (f x))).comp x hd
  have eq := (nabla_congr m (extend x u) he).trans (nabla_leibniz m ha (diff_extend u)
    (diff_of_smooth ho hx (smooth_gradient m ho hf)))
  simp only [nabla,act,extend_self,A,d_comp hd (hD (f x))] at eq
  rw [eq,map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,m.symm x (Geometry.gradient m f x),pairing]
  simp only [Function.comp_apply]
  ring

theorem laplacian_chain (ho : IsOpen U) (hf : ScalarOn M U f) (hx : x ∈ U)
    {F : ℝ → ℝ} (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) :
    laplacian m (F ∘ f) x = deriv F (f x) * laplacian m f x +
      deriv (deriv F) (f x) * gradSq m f x := by
  have htr : traceMetric m x (fun u v => d f x u * d f x v) = gradSq m f x := by
    unfold gradSq
    rw [pairing]
    let L : Cotangent M x := (mfderiv M.model 𝓘(ℝ, ℝ) f x).toLinearMap
    change traceMetric m x (fun u v => L u * L v) = L (sharp m x L)
    simp only [traceMetric,sharp,map_sum,map_smul,smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [← htr]
  unfold laplacian divergence
  rw [← MetricVariation.trace_scale, ← MetricVariation.trace_scale]
  simp only [traceMetric,hess_chain m ho hf hx hF,mul_add,Finset.sum_add_distrib]


theorem straight (hb : M.model.boundary M = ∅) (x : M) (v : Tangent M x) :
    ∃ c : ℝ → M, c 0 = x ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ) M.model 1 c t ∧
      mfderiv 𝓘(ℝ, ℝ) M.model c t (1:ℝ) = extend x v (c t) := by
  let e := extChartAt M.model x
  let w := components x x v
  let z := fun t : ℝ => e x + t • w
  let c := e.symm ∘ z
  have hz : ContDiff ℝ 1 z := by unfold z; fun_prop
  have h0 : z 0 = e x := by simp [z]
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), z t ∈ e.target :=
    hz.continuous.continuousAt.eventually
      ((Support.Spatial.chart_open hb x).eventually_mem (h0.symm ▸
        e.map_source (mem_extChartAt_source x)))
  refine ⟨c,by rw [show c 0 = e.symm (z 0) from rfl,h0,e.left_inv (mem_extChartAt_source x)],?_⟩
  filter_upwards [hmem] with t ht
  have hne := (Support.Spatial.chart_open hb x).mem_nhds ht
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) M.model 1 c t :=
    ((contMDiffOn_extChartAt_symm x).contMDiffAt hne).comp t
      (contMDiffAt_iff_contDiffAt.mpr hz.contDiffAt)
  refine ⟨hc,?_⟩
  have hx : c t ∈ e.source := e.map_target ht
  have hdiff : MDifferentiableAt M.model 𝓘(ℝ, Model M) e (c t) :=
    mdifferentiableAt_extChartAt (by simpa [e] using hx)
  have he : e ∘ c =ᶠ[𝓝 t] z := by
    filter_upwards [hz.continuous.continuousAt.eventually
      ((Support.Spatial.chart_open hb x).eventually_mem ht)] with r hr using e.right_inv hr
  have hd : HasDerivAt (e ∘ c) w t := by
    have h : HasDerivAt z w t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add (e x)
    exact h.congr_of_eventuallyEq he
  symm
  apply (isInvertible_mfderiv_extChartAt (I := M.model) hx).inverse_apply_eq.mpr
  have hcomp := mfderiv_comp_apply t hdiff (hc.mdifferentiableAt one_ne_zero) (1:ℝ)
  rw [mfderiv_eq_fderiv] at hcomp
  exact (hcomp.symm.trans hd.deriv).symm


theorem straight_bound {c : ℝ → M} (v : Tangent M x)
    (h0 : c 0 = x) (hc : ∀ᶠ t in 𝓝 (0 : ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ) M.model 1 c t ∧
      mfderiv 𝓘(ℝ, ℝ) M.model c t (1:ℝ) = extend x v (c t))
    {C : ℝ} (hC : Real.sqrt (m.g x v v) < C) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), distance m x (c t) ≤ ENNReal.ofReal (C * t) := by
  letI := LengthBridge.fiberNorm m
  letI := LengthBridge.fiberSMul m
  let F := fun y => m.g y (extend x v y) (extend x v y)
  have hF : ContinuousAt F x :=
    (m.smooth _ (isOpen_extChartAt_source x) _ _ (extend_smooth x v)
      (extend_smooth x v)).continuousOn.continuousAt (extChartAt_source_mem_nhds x)
  have h : ContinuousAt (fun t => Real.sqrt (F (c t))) 0 :=
    ((show ContinuousAt F (c 0) by rwa [h0]).comp hc.self_of_nhds.1.continuousAt).sqrt
  have he := hc.and (h.eventually (gt_mem_nhds
    (show Real.sqrt (F (c 0)) < C by simpa [h0,F,extend_self] using hC)))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hδ)] with t ht hlt
  change 0 < t at ht
  have hh (s) (hs : s ∈ Icc 0 t) := hsub (show s ∈ Metric.ball (0:ℝ) δ by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
    exact hs.2.trans_lt hlt)
  have hreg : ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 c (Icc 0 t) :=
    fun s hs => (hh s hs).1.1.contMDiffWithinAt
  rw [LengthBridge.distance_eq]
  apply (_root_.Manifold.riemannianEDist_le_pathELength hreg h0 rfl ht.le).trans
  rw [_root_.Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  calc
    _ ≤ ∫⁻ _ in Icc (0:ℝ) t, ENNReal.ofReal C := by
      apply setLIntegral_mono' measurableSet_Icc
      intro s hs
      erw [(hh s hs).1.2]
      exact ENNReal.ofReal_le_ofReal (hh s hs).2.le
    _ = _ := by
      rw [setLIntegral_const,Real.volume_Icc,sub_zero,ENNReal.ofReal_mul (by
        exact (Real.sqrt_nonneg _).trans hC.le)]

theorem support_derivative (hb : M.model.boundary M = ∅) (q : M)
    (hf : DiffScalar x f) 
    (hf0 : f x = (distance m q x).toReal)
    (hs : ∀ᶠ y in 𝓝 x, distance m q y ≠ ⊤ ∧ (distance m q y).toReal ≤ f y)
    (v : Tangent M x) : -d f x v ≤ Real.sqrt (m.g x v v) := by
  obtain ⟨c,h0,hc⟩ := straight hb x v
  have hcm := hc.self_of_nhds.1.mdifferentiableAt one_ne_zero
  have hfm : DiffScalar (c 0) f := by rwa [h0]
  have hd : HasDerivAt (f ∘ c) (d f x v) 0 := by
    have h := mfderiv_comp_apply 0 hfm hcm (1:ℝ)
    rw [hc.self_of_nhds.2, mfderiv_eq_fderiv] at h
    change deriv (f ∘ c) 0 = d f (c 0) (extend x v (c 0)) at h
    rw [h0,extend_self] at h
    rw [← h]
    exact (mdifferentiableAt_iff_differentiableAt.mp (hfm.comp _ hcm)).hasDerivAt
  apply le_of_forall_gt
  intro C hC
  obtain ⟨D,hD,hDC⟩ := exists_between hC
  apply lt_of_le_of_lt _ hDC
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd.neg).2
  have he : ∀ᶠ t in 𝓝 (0:ℝ), distance m q (c t) ≠ ⊤ ∧
      (distance m q (c t)).toReal ≤ f (c t) :=
    hcm.continuousAt.eventually (by rwa [h0])
  filter_upwards [straight_bound m v h0 hc hD,he.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hy hp
  change 0 < t at hp
  have h' := (LengthBridge.triangle m q (c t) x).trans
    (add_le_add le_rfl ((LengthBridge.comm m _ _).le.trans ht))
  have H := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hy.1,ENNReal.ofReal_ne_top⟩) h'
  rw [ENNReal.toReal_add hy.1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal
    (mul_nonneg ((Real.sqrt_nonneg _).trans hD.le) hp.le)] at H
  simp only [slope_def_field, Pi.neg_apply, Function.comp_apply,h0,sub_zero,hf0]
  rw [div_le_iff₀ hp]
  linarith [hy.2]

theorem support_gradSq (hb : M.model.boundary M = ∅) (q : M)
    (hf : DiffScalar x f) 
    (hf0 : f x = (distance m q x).toReal)
    (hs : ∀ᶠ y in 𝓝 x, distance m q y ≠ ⊤ ∧ (distance m q y).toReal ≤ f y) :
    gradSq m f x ∈ Icc (0:ℝ) 1 := by
  have h := support_derivative m hb q hf hf0 hs (-Geometry.gradient m f x)
  rw [d_neg_dir,neg_neg,← pairing m, map_neg,map_neg,LinearMap.neg_apply,neg_neg] at h
  have hn : 0 ≤ gradSq m f x := quadratic_nonneg _ _ _
  change gradSq m f x ≤ Real.sqrt (gradSq m f x) at h
  refine ⟨hn,?_⟩
  nlinarith [Real.sq_sqrt hn]


theorem of_upper (hb : M.model.boundary M = ∅) {q : M} {r : ℝ}
    (hr : r = (distance m q x).toReal)
    (γ : PiecewiseC1Curve M.presentation 0 r) (hq : γ 0 = q) (hx : γ r = x)
    (hu : ∀ s ∈ Icc 0 r, speed (Transport.metric m) γ s = 1)
    (ho : IsOpen U) (hU : x ∈ U) (hf : ScalarOn M U f) (hf0 : f x = r)
    (hs : ∀ᶠ y in 𝓝 x, distance m q y ≠ ⊤ ∧ (distance m q y).toReal ≤ f y)
    (ht : laplacian m f x ≤ rampTrace γ m) : SpatialRamp m q x r := by
  refine ⟨γ,hq,hx,hu,f,gradSq m f x,hf0,hs,ht,
    support_gradSq m hb q (diff_scalar_on ho hU hf) (hf0.trans hr) hs,?_⟩
  intro F hF
  refine ⟨⟨U,ho.mem_nhds hU,?_⟩,?_⟩
  · exact (contMDiff_iff_contDiff.mpr hF).comp_contMDiffOn hf
  · simpa only [hf0] using laplacian_chain m ho hf hU hF

open SupportDistribution
theorem chart_d (p : M) {y : M} (hy : y ∈ (Sobolev.chart p).source)
    {u : Model M → ℝ} (hu : DifferentiableAt ℝ u (Sobolev.chart p y)) (i : Fin M.dim) :
    d (u ∘ Sobolev.chart p) y (coordField p i y) = dx u (Sobolev.chart p y) i := by
  have he : MDifferentiableAt M.model 𝓘(ℝ, Model M) (Sobolev.chart p) y :=
    mdifferentiableAt_extChartAt (by simpa [Sobolev.chart] using hy)
  have hc : components p y (coordField p i y) = components p p (basis p i) :=
    ((isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mp rfl).symm
  rw [coord_basis] at hc
  unfold components at hc
  unfold d
  rw [mfderiv_comp_apply y (mdifferentiableAt_iff_differentiableAt.mpr hu) he,
    mfderiv_eq_fderiv]
  erw [hc]
  rw [Pi.basisFun_apply]
  rfl


theorem local_hess (ho : IsOpen U) (hx : x ∈ U) (hf : ScalarOn M U f)
    (u v : Tangent M x) :
    m.g x (leviCivita m (Geometry.gradient m f) x u) v =
      d (fun y => d f y (extend x v y)) x u - d f x (leviCivita m (extend x v) x u) := by
  let W := U ∩ (Sobolev.chart x).source
  have hw : IsOpen W := ho.inter (isOpen_extChartAt_source _)
  have he (w) : VectorFieldOn M W (extend x w) := (extend_smooth x w).mono inter_subset_right
  have h := compatible M m W hw _ _ _ (he u) (he v)
    (smooth_gradient m hw (hf.mono inter_subset_left)) x ⟨hx,mem_extChartAt_source _⟩
  simp only [nabla, extend_self, pairing] at h
  rw [m.symm x v] at h
  linarith

abbrev center (x : M) : Space M.dim := (0, Sobolev.chart x x)

theorem centered_gamma (hb : M.model.boundary M = ∅) (x : M) (k i j : Fin M.dim) :
    gamma (matrix (fun _ => m) x) (center x) k i j =
      components x x (leviCivita m (coordField x j) x (basis x i)) k := by
  have hz : (center x).2 ∈ (Sobolev.chart x).target :=
    (Sobolev.chart x).map_source (mem_extChartAt_source _)
  rw [← Support.Spatial.gamma_eq hb _ hz,Transport.christoffel_eq]
  have he : Support.Spatial.point x (center x) = x :=
    (Sobolev.chart x).left_inv (mem_extChartAt_source _)
  dsimp only
  rw [he]; simp only [coordField,extend_self]

theorem centered_d (x : M) {u : Model M → ℝ}
    (hu : DifferentiableAt ℝ u (Sobolev.chart x x)) (i : Fin M.dim) :
    d (u ∘ Sobolev.chart x) x (basis x i) = dx u (Sobolev.chart x x) i := by
  have h := chart_d x (mem_extChartAt_source x) hu i
  rwa [coordField,extend_self] at h

theorem centered_expand (x : M) {u : Model M → ℝ}
    (hu : DifferentiableAt ℝ u (Sobolev.chart x x)) (v : Tangent M x) :
    d (u ∘ Sobolev.chart x) x v =
      ∑ k, components x x v k * dx u (Sobolev.chart x x) k := by
  let L : Cotangent M x := (mfderiv M.model 𝓘(ℝ,ℝ) (u ∘ Sobolev.chart x) x).toLinearMap
  have h := congrArg L (coframe_span (mem_extChartAt_source x) v)
  simp only [map_sum,map_smul,smul_eq_mul,coordField,extend_self] at h
  refine h.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg (components x x v i * ·) (centered_d x hu i)

theorem chart_laplacian (hb : M.model.boundary M = ∅) (x : M) {u : Model M → ℝ}
    (hu : ContDiffAt ℝ 2 u (Sobolev.chart x x))
    (ho : IsOpen U) (hx : x ∈ U) (hf : ScalarOn M U (u ∘ Sobolev.chart x)) :
    laplacian m (u ∘ Sobolev.chart x) x =
      traceHess (matrix (fun _ => m) x) u (center x) := by
  have hmat : matrix (fun _ => m) x (center x) = gram m x (basis x) := by
    ext i j
    have he : (Sobolev.chart x).symm (Sobolev.chart x x) = x :=
      (Sobolev.chart x).left_inv (mem_extChartAt_source x)
    simp only [DistanceCutoff.matrix,center,Matrix.of_apply,gram,coordField]
    rw [he,extend_self,extend_self]
  unfold laplacian divergence traceMetric traceHess
  rw [hmat]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  dsimp only
  rw [local_hess m ho hx hf, centered_expand x (hu.differentiableAt (by norm_num))]
  congr 1
  · have hd : ContDiffAt ℝ 1 (fun y => dx u y j) (Sobolev.chart x x) :=
      (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    refine Eq.trans ?_ (centered_d x (hd.differentiableAt one_ne_zero) i)
    apply d_congr
    have he : ContinuousAt (Sobolev.chart x) x := continuousAt_extChartAt _
    filter_upwards [extChartAt_source_mem_nhds (I := M.model) x,
      he.eventually (hu.eventually (by simp))] with y hy hd'
    exact chart_d x hy (hd'.differentiableAt (by norm_num)) j
  · simp only [centered_gamma m hb]; rfl


/-- Spatial index support at the center of a preferred chart. -/
def ChartRamp (q x : M) (r : ℝ) : Prop :=
  ∃ (γ : PiecewiseC1Curve M.presentation 0 r), γ 0 = q ∧ γ r = x ∧
    (∀ s ∈ Icc 0 r, P202.CurveData.speed (Transport.metric m) γ s = 1) ∧
    ∃ (u : Model M → ℝ) (W : Set (Model M)), IsOpen W ∧ Sobolev.chart x x ∈ W ∧
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) u W ∧ u (Sobolev.chart x x) = r ∧
      (∀ᶠ y in 𝓝 (Sobolev.chart x x),
        (distance m q ((Sobolev.chart x).symm y)).toReal ≤ u y) ∧
      traceHess (DistanceCutoff.matrix (fun _ => m) x) u (center x) ≤ rampTrace γ m

theorem of_chart (hb : M.model.boundary M = ∅) (q x : M) (hn : distance m q x ≠ ⊤)
    (h : ChartRamp m q x (distance m q x).toReal) :
    SpatialRamp m q x (distance m q x).toReal := by
  obtain ⟨γ,hq,hx,hu,u,W,hw,hwx,hd,he,hupper,htr⟩ := h
  let e := Sobolev.chart x
  have hc : ContinuousAt e x := continuousAt_extChartAt _
  let U := e.source ∩ e ⁻¹' W
  have ho : IsOpen U := (continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) hw
  have hU : x ∈ U := ⟨mem_extChartAt_source _,hwx⟩
  have hf : ScalarOn M U (u ∘ e) := by
    apply (contMDiffOn_iff_contDiffOn.mpr hd).comp
    · exact (contMDiffOn_extChartAt (x := x)).mono (by
        simpa only [U,e,Sobolev.chart,extChartAt_source] using
          (inter_subset_left : e.source ∩ e ⁻¹' W ⊆ e.source))
    · exact fun _ hy => hy.2
  refine of_upper m hb rfl γ hq hx hu ho hU hf he ?_ ?_
  · filter_upwards [hc.eventually hupper,extChartAt_source_mem_nhds (I := M.model) x,
      (LengthBridge.continuous m q).continuousAt.eventually (gt_mem_nhds
        (lt_top_iff_ne_top.mpr hn))] with y hy hy' hy''
    refine ⟨hy''.ne,?_⟩
    rw [e.left_inv hy'] at hy
    exact hy
  · exact (chart_laplacian m hb x ((hd.contDiffAt (hw.mem_nhds hwx)).of_le (by simp))
      ho hU hf).trans_le htr

end RampCalculus

theorem LengthBridge.component_complete (m : RiemannianMetric M)
    (hc : Pointed.completeMetric m) (q : M) :
    ∃ d : MetricSpace (connectedComponent q),
      d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (connectedComponent q)) ∧
      (∀ x y, @dist _ d.toDist x y =
        sInf (P202.DistanceData.pathLengths (Transport.metric m) x.val y.val)) ∧
      @CompleteSpace _ d.toUniformSpace := by
  letI := emetric m
  haveI : CompleteSpace M := complete m hc
  have hn (x y : connectedComponent q) : distance m x.val y.val ≠ ⊤ := by
    rw [finite_iff, ← connectedComponent_eq x.property]
    exact y.property
  let d : MetricSpace (connectedComponent q) := EMetricSpace.toMetricSpace hn
  exact ⟨d,rfl,fun x y => native m (hn x y),isClosed_connectedComponent.isComplete.completeSpace_coe⟩

theorem barrier_of_chart_ramps
    (h : ∀ {M : Manifold}, M.model.boundary M = ∅ → ∀ (m : RiemannianMetric M),
      Pointed.completeMetric m → ∀ q x : M, x ∈ connectedComponent q →
      1/2 ≤ (distance m q x).toReal →
        RampCalculus.ChartRamp m q x (distance m q x).toReal) :
    distanceBarrierResult := by
  apply barrier_of_spatial_ramps
  intro M hb m hc q x hn hr
  exact RampCalculus.of_chart m hb q x hn (h hb m hc q x ((LengthBridge.finite_iff m q x).mp hn) hr)


namespace Component
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TensorData
open Support.AtlasComparison

theorem no_boundary (hb : M.model.boundary M = ∅) :
    SmoothManifolds.intrinsicBoundary M.presentation = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h := (SmoothManifolds.intrinsicBoundary_iff_chart M.presentation (Atlas.chart M x)
    (Transport.index x).property x (mem_chart_source _ _)).mp hx
  have hi : M.model.IsInteriorPoint x :=
    (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr (show x ∉ M.model.boundary M by rw [hb]; exact notMem_empty _)
  unfold ModelWithCorners.IsInteriorPoint at hi
  rw [extValue,modelRange] at hi
  exact (SmoothManifolds.mem_modelFace_iff_not_mem_interior _).mp h hi

theorem opened (q : M) : IsOpen (connectedComponent q) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  rw [connectedComponent_eq hx]
  obtain ⟨V,hV,hx,h⟩ := P202.Geometry.LengthDistance.local_path_exists (S := M.presentation) x
  exact mem_of_superset (hV.mem_nhds hx)
    (fun y hy => P202.Geometry.LengthDistance.path_mem_component (h y hy))

theorem presentation (hb : M.model.boundary M = ∅) (q : M) :
    ∃ (S : SmoothManifold M.dim .euclidean (connectedComponent q))
      (p : M → connectedComponent q),
      IsSmoothMap S M.presentation Subtype.val ∧ IsSmoothMap M.presentation S p ∧
      (∀ y : connectedComponent q, p y.val = y) := by
  classical
  let U := connectedComponent q
  have ho := opened q
  obtain ⟨E,hj,hi⟩ := SmoothManifolds.exists_boundaryless_euclidean_smoothManifold
    M.presentation (no_boundary hb)
  obtain ⟨S,_,hS,hs⟩ := SmoothManifolds.exists_openSubset_smoothManifold E U ho
  let p : M → U := fun y => if h : y ∈ U then ⟨y,h⟩ else ⟨q,mem_connectedComponent⟩
  have hp (y : U) : p y.val = y := by simp [p,y.property]
  refine ⟨S,p,fun y => SmoothManifolds.manifoldContDiffAt_comp E.smoothStructure.property.1.1
    (hs y) (hi y.val),?_,hp⟩
  suffices H : IsSmoothMap E S p from fun y =>
    SmoothManifolds.manifoldContDiffAt_comp E.smoothStructure.property.1.1 (hj y) (H y)
  intro y
  by_cases hy : y ∈ U
  · have he : (Subtype.val ∘ p) =ᶠ[𝓝 y] id := by
      filter_upwards [ho.mem_nhds hy] with z hz
      exact congrArg Subtype.val (hp ⟨z,hz⟩)
    have hc : ContinuousAt p y :=
      IsInducing.subtypeVal.continuousAt_iff.mpr (continuousAt_id.congr he.symm)
    obtain ⟨c,hc',hy'⟩ := E.smoothStructure.property.1.1 y
    let d := c.subtypeRestr (s := ⟨U,ho⟩) ⟨p y⟩
    have hd : d ∈ S.smoothStructure.val := by
      rw [hS]
      exact SmoothManifolds.subset_maximalExtension
        (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ E.smoothStructure.property.1 U ho)
        ⟨⟨p y⟩,c,hc',rfl⟩
    apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _
      E.smoothStructure.property.1 S.smoothStructure.property.1 p y).mpr
    refine ⟨hc,c,hc',d,hd,hy',?_,?_⟩
    · simpa [d,p,hy] using hy'
    · exact SmoothManifolds.LocalCoordinateExtension.congr
        (SmoothManifolds.LocalCoordinateExtension.self _ (fun z => (c z).val) y)
        (he.symm.fun_comp (fun z => (c z).val))
  · have he : (fun _ : M => (⟨q,mem_connectedComponent⟩ : U)) =ᶠ[𝓝 y] p := by
      filter_upwards [isClosed_connectedComponent.isOpen_compl.mem_nhds hy] with z hz
      simp [p,show z ∉ U from hz]
    apply SmoothManifolds.manifoldContDiffAt_congr _ he
    refine ⟨continuousAt_const,?_⟩
    intro c _ d _ _ _
    exact ⟨univ,isOpen_univ,mem_univ _,fun _ => (d ⟨q,mem_connectedComponent⟩).val,
      contDiffOn_const,EventuallyEq.rfl⟩

open P202.Geometry.PiecewiseCurves (postcompose velocity_postcompose length_eq_of_eqOn)
open P202.Geometry.SmoothMetrics (pullbackMetric)
open P202.DistanceData (pathLengths)
open P202.CurveData (length)

variable {q : M} {S : SmoothManifold M.dim .euclidean (connectedComponent q)}
    (m : RiemannianMetric M)

theorem length_pull (i : P202.MetricData.SmoothImmersion S M.presentation Subtype.val)
    (c : PiecewiseC1Curve S a b) :
    P202.CurveData.length (pullbackMetric (Transport.metric m) _ i) c =
    P202.CurveData.length (Transport.metric m) (postcompose _ i.smooth c) := by
  unfold P202.CurveData.length
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(P202.CurveData.breakpoints c).finite_toSet.countable.ae_notMem volume]
    with t ht ht'
  rw [uIoc_of_le c.ordered] at ht'
  unfold P202.CurveData.speed
  rw [velocity_postcompose _ i.smooth c (Ioc_subset_Icc_self ht') ht
    (i.differential (c t)) (i.isDifferential (c t))]
  rfl

theorem pathLengths_pull (i : P202.MetricData.SmoothImmersion S M.presentation Subtype.val)
    {p : M → connectedComponent q} (hp : IsSmoothMap M.presentation S p)
    (he : ∀ y : connectedComponent q, p y.val = y) (x y : connectedComponent q) :
    pathLengths (pullbackMetric (Transport.metric m) _ i) x y =
      pathLengths (Transport.metric m) x.val y.val := by
  ext L
  constructor
  · rintro ⟨a,b,c,rfl,rfl,rfl⟩
    exact ⟨a,b,postcompose _ i.smooth c,rfl,rfl,length_pull m i c⟩
  · rintro ⟨a,b,c,hx,hy,rfl⟩
    refine ⟨a,b,postcompose _ hp c,(congrArg p hx).trans (he x),
      (congrArg p hy).trans (he y),?_⟩
    rw [length_pull m i]
    apply length_eq_of_eqOn
    intro t ht
    have hm : c t ∈ connectedComponent q := by
      rw [connectedComponent_eq x.property,← hx]
      exact (isPreconnected_Icc.image c c.continuousOn).subset_connectedComponent
        (mem_image_of_mem c (left_mem_Icc.mpr c.ordered)) (mem_image_of_mem c ht)
    exact congrArg Subtype.val (he ⟨c t,hm⟩).symm

theorem pull_complete (hc : Pointed.completeMetric m)
    (i : P202.MetricData.SmoothImmersion S M.presentation Subtype.val)
    {p : M → connectedComponent q} (hp : IsSmoothMap M.presentation S p)
    (he : ∀ y : connectedComponent q, p y.val = y) :
    P202.CompletenessData.LengthMetricComplete (pullbackMetric (Transport.metric m) _ i) := by
  obtain ⟨d,ht,hd,hc'⟩ := LengthBridge.component_complete m hc q
  exact ⟨d,ht,fun x y => (hd x y).trans (congrArg sInf (pathLengths_pull m i hp he x y).symm),hc'⟩

theorem immersion {p : M → connectedComponent q}
    (hi : IsSmoothMap S M.presentation Subtype.val) (hp : IsSmoothMap M.presentation S p)
    (he : ∀ y : connectedComponent q, p y.val = y) :
    ∃ i : P202.MetricData.SmoothImmersion S M.presentation Subtype.val,
      IsLocalDiffeomorphism S M.presentation Subtype.val ∧
      ∀ x, Function.Bijective (i.differential x) := by
  have hl : IsLocalDiffeomorphism S M.presentation Subtype.val := by
    refine ⟨hi,fun x => ⟨p,hp _,he x,Eventually.of_forall he,?_⟩⟩
    filter_upwards [(opened q).mem_nhds x.property] with z hz
    exact congrArg Subtype.val (he ⟨z,hz⟩)
  have hd := SmoothManifolds.Tensors.differential_bijective_of_localDiffeomorphism
    S M.presentation Subtype.val hl
  exact ⟨⟨hi,SmoothManifolds.differential _ _ _ hi,SmoothManifolds.differential_spec _ _ _ hi,
    fun x => (hd x).1⟩,hl,hd⟩


open SmoothManifolds.MaximalFlowData SmoothManifolds.TangentData
open P202.ConnectionData P202.LeviCivitaData P202.GeodesicData P202.ExponentialData
open P202.CompleteExponentialData P202.CurvatureData P202.RicciData
open P202.Geometry
open P202.MetricData (IsLocalIsometry IsMetricPreserving SmoothImmersion)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

section
variable {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : SmoothManifold n .euclidean X} {B : SmoothManifold n .euclidean Y}
    {g : P202.MetricData.RiemannianMetric A} {k : P202.MetricData.RiemannianMetric B}
    {C : Connection (tangentBundle A)} {D : Connection (tangentBundle B)}
    {F : CurveFamily (Phase A)} {G : CurveFamily (Phase B)}
    {f : X → Y}

theorem exponential_germ (hi : IsLocalIsometry g k f)
    (hc : IsLeviCivita g C) (hd : IsLeviCivita k D)
    (hF : P202.GeodesicData.IsMaximalFamily A C F)
    (hG : P202.GeodesicData.IsMaximalFamily B D G)
    (x : X) (v : TangentSpace A x) :
    ∀ᶠ t in 𝓝 (0:ℝ), f (fiberExponential F x (t • v)) =
      fiberExponential G (f x) (t • SmoothManifolds.differential A B f hi.1.1 x v) := by
  let a : Phase A := ⟨x,v⟩
  let b : Phase B := ⟨f x,SmoothManifolds.differential A B f hi.1.1 x v⟩
  have h := CompleteLocalIsometry.localIsometry_geodesic g k f hi C D hc hd (hF a).2.2.1
  have he := GeodesicIVP.overlap_unique B D (F.interval a) (G.interval b) _ _
    h (hG b).2.2.1 0 ⟨(hF a).1,(hG b).1⟩ (by
      unfold CompleteLocalIsometry.mapPhase
      rw [(hF a).2.1,(hG b).2.1])
  filter_upwards [(F.interval a).isOpen.mem_nhds (hF a).1,
    (G.interval b).isOpen.mem_nhds (hG b).1] with t ha hb
  rw [(ExponentialNormalCoordinates.radial_identity A C F hF x v t ha).2,
    (ExponentialNormalCoordinates.radial_identity B D G hG _ _ t hb).2]
  exact congrArg Sigma.fst (he ⟨ha,hb⟩)

theorem ricci_map (hi : IsLocalIsometry g k f)
    (hc : IsLeviCivita g C) (hd : IsLeviCivita k D)
    {T : CurvatureTensor A} {R : CurvatureTensor B}
    (ht : RepresentsCurvature C T) (hr : RepresentsCurvature D R)
    (x : X) (v : TangentSpace A x) :
    P202.RicciData.ricci T x v v =
      P202.RicciData.ricci R (f x) (SmoothManifolds.differential A B f hi.1.1 x v)
        (SmoothManifolds.differential A B f hi.1.1 x v) := by
  let L := SmoothManifolds.differential A B f hi.1.1
  have hL := SmoothManifolds.differential_spec A B f hi.1.1
  have hm : IsMetricPreserving g k f L := by
    obtain ⟨U,hU,h⟩ := hi.2
    have : U = L := funext fun p =>
      (SmoothManifolds.differential_exists A B f hi.1.1 p).unique (hU p) (hL p)
    exact this ▸ h
  let e := LinearEquiv.ofBijective (L x)
    (SmoothManifolds.Tensors.differential_bijective_of_localDiffeomorphism A B f hi.1 x)
  obtain ⟨b,_⟩ := RicciScalarBianchi.exists_orthonormal_basis g x
  rw [RicciScalarBianchi.ricci_basis T x b, RicciScalarBianchi.ricci_basis R (f x) (b.map e)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := P202.GlobalGaussBonnet.localIsometry_curvatureTensor f hi.1 L hL g k hm
    C D hc hd T R ht hr x (b j) v v
  change e _ = R.val (f x) (e (b j)) (e v) (e v) at h
  change _ = (b.map e).repr (R.val (f x) ((b.map e) j) (e v) (e v)) j
  rw [Module.Basis.map_apply,← h,Module.Basis.map_repr,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
end


theorem chart_domain (hb : M.model.boundary M = ∅) {p : M → connectedComponent q}
    (hp : IsSmoothMap M.presentation S p) (x : M) {h : connectedComponent q → ℝ}
    (hh : SmoothManifolds.FrameData.VectorSmoothAt S.smoothStructure.val h (p x)) :
    ∃ W : Set (Model M), IsOpen W ∧ Sobolev.chart x x ∈ W ∧
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) (h ∘ p ∘ (Sobolev.chart x).symm) W := by
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 (p x)
  obtain ⟨U,ho,hu,F,hF,hf⟩ := (hp x).2 (Atlas.chart M x) (Transport.index x).property
    c hc (mem_chart_source _ _) hx
  obtain ⟨V,hv,hxv,H,hH,he⟩ := hh.2 c hc hx
  let a := Sobolev.chart x
  have h0 : a.symm (a x) = x := a.left_inv (mem_extChartAt_source x)
  have hT := (Support.Spatial.chart_open hb x).mem_nhds
    ((Sobolev.chart x).map_source (mem_extChartAt_source x))
  have hy : ContinuousAt a.symm (a x) := (continuousOn_extChartAt_symm x).continuousAt hT
  have ha : a x ∈ U := by rw [show a x = _ from extValue M x x]; exact hu
  have hb' : F (a x) ∈ V := by
    rw [show a x = _ from extValue M x x]
    have heq : F (Atlas.chart M x x).val = (c (p x)).val := hf.self_of_nhds
    rwa [heq]
  have hEq : H ∘ F =ᶠ[𝓝 (a x)] h ∘ p ∘ a.symm := by
    have ht : Tendsto a.symm (𝓝 (a x)) (𝓝 x) := by simpa only [h0] using hy.tendsto
    filter_upwards [hT,hf.comp_tendsto ht,he.comp_tendsto ((hp x).1.tendsto.comp ht)]
      with z hz hz' hz''
    have e : (Atlas.chart M x (a.symm z)).val = z :=
      (extValue M x _).symm.trans (a.right_inv hz)
    exact (congrArg H ((congrArg F e.symm).trans hz')).trans hz''
  have hW := hF.continuousOn.isOpen_inter_preimage ho hv
  obtain ⟨W,hsub,hw,hxw⟩ := mem_nhds_iff.mp
    (inter_mem (hW.mem_nhds (show a x ∈ U ∩ F ⁻¹' V from ⟨ha,hb'⟩)) hEq)
  refine ⟨W,hw,hxw,?_⟩
  apply (hH.comp (hF.mono (show W ⊆ U from fun _ hy => (hsub hy).1.1))
    (fun _ hy => (hsub hy).1.2)).congr
  exact fun _ hy => (hsub hy).2.symm

structure Rebase where
  B : SmoothManifold M.dim .euclidean M
  k : P202.MetricData.RiemannianMetric B
  j : IsLocalDiffeomorphism M.presentation B id
  i : IsLocalDiffeomorphism B M.presentation id
  L : ∀ x, TangentSpace B x ≃ₗ[ℝ] TangentSpace M.presentation x
  diff : ∀ x, SmoothManifolds.DifferentialData.IsDifferential B M.presentation id x (L x).toLinearMap
  iso : IsMetricPreserving k (Transport.metric m) id (fun x => (L x).toLinearMap)

theorem rebase_exists (hb : M.model.boundary M = ∅) : Nonempty (Rebase m) := by
  obtain ⟨B,hj,hi⟩ := SmoothManifolds.exists_boundaryless_euclidean_smoothManifold
    M.presentation (no_boundary hb)
  have a : IsLocalDiffeomorphism B M.presentation id :=
    ⟨hi,fun x => ⟨id,hj x,rfl,EventuallyEq.rfl,EventuallyEq.rfl⟩⟩
  have b : IsLocalDiffeomorphism M.presentation B id :=
    ⟨hj,fun x => ⟨id,hi x,rfl,EventuallyEq.rfl,EventuallyEq.rfl⟩⟩
  have hd := SmoothManifolds.Tensors.differential_bijective_of_localDiffeomorphism
    B M.presentation id a
  let d := SmoothManifolds.differential B M.presentation id hi
  let D : SmoothImmersion B M.presentation id :=
    ⟨hi,d,SmoothManifolds.differential_spec _ _ _ hi,fun x => (hd x).1⟩
  exact ⟨⟨B,pullbackMetric (Transport.metric m) id D,b,a,
    fun x => LinearEquiv.ofBijective (d x) (hd x),D.isDifferential,fun _ _ _ => rfl⟩⟩

variable {m}
theorem inclusion (R : Rebase m) (i : SmoothImmersion S M.presentation Subtype.val)
    (hl : IsLocalDiffeomorphism S M.presentation Subtype.val) :
    ∃ H : IsLocalIsometry (pullbackMetric (Transport.metric m) _ i) R.k Subtype.val,
      ∀ x v, R.L x.val (SmoothManifolds.differential S R.B Subtype.val H.1.1 x v) =
        i.differential x v := by
  have he : IsLocalDiffeomorphism S R.B Subtype.val :=
    SmoothManifolds.Tensors.isLocalDiffeomorphism_comp S M.presentation R.B Subtype.val id hl R.j
  let L := SmoothManifolds.differential S R.B Subtype.val he.1
  have hd := SmoothManifolds.differential_spec S R.B Subtype.val he.1
  have h (x : connectedComponent q) :
      (R.L x.val).toLinearMap.comp (L x) = i.differential x :=
    (SmoothManifolds.differential_exists S M.presentation Subtype.val i.smooth x).unique
      (SmoothManifolds.differential_comp S R.B M.presentation Subtype.val id
        he.1 R.i.1 x _ _ (hd x) (R.diff x.val)) (i.isDifferential x)
  refine ⟨⟨he,L,hd,?_⟩,fun x v => LinearMap.congr_fun (h x) v⟩
  intro x v w
  rw [← R.iso]
  change P202.MetricData.pairing _ _ (((R.L x.val).toLinearMap.comp (L x)) v)
    (((R.L x.val).toLinearMap.comp (L x)) w) = _
  rw [h]
  rfl


open RampCalculus SupportDistribution
theorem trace_pull (hb : M.model.boundary M = ∅) (R : Rebase m)
    {g : P202.MetricData.RiemannianMetric S}
    (hi : IsLocalIsometry g R.k Subtype.val)
    {C : Connection (tangentBundle S)} (hc : IsLeviCivita g C)
    {F : CurveFamily (Phase S)} (hF : P202.GeodesicData.IsMaximalFamily S C F)
    {p : M → connectedComponent q} (he : ∀ y : connectedComponent q, p y.val = y)
    (h : connectedComponent q → ℝ) (y : connectedComponent q)
    (hh : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (h ∘ p ∘ (Sobolev.chart y.val).symm)
      (Sobolev.chart y.val y.val))
    (B : Module.Basis (Fin M.dim) ℝ (TangentSpace S y)) (hB : IsOrthonormalBasis g y B) :
    traceHess (DistanceCutoff.matrix (fun _ => m) y.val) (h ∘ p ∘ (Sobolev.chart y.val).symm)
      (center y.val) =
    ∑ i, deriv (deriv (fun r : ℝ => h (fiberExponential F y (r • B i)))) 0 := by
  obtain ⟨D,hd,_⟩ := Geo0701.C0103.exists_unique R.k
  obtain ⟨G,hG⟩ := Geo0701.C0105.family_exists R.B D
  let L := SmoothManifolds.differential S R.B Subtype.val hi.1.1
  let e := LinearEquiv.ofBijective (L y)
    (SmoothManifolds.Tensors.differential_bijective_of_localDiffeomorphism S R.B _ hi.1 y)
  have hm : IsMetricPreserving g R.k Subtype.val L := by
    obtain ⟨U,hU,h'⟩ := hi.2
    have : U = L := funext fun x =>
      (SmoothManifolds.differential_exists S R.B _ hi.1.1 x).unique (hU x)
        (SmoothManifolds.differential_spec _ _ _ hi.1.1 x)
    exact this ▸ h'
  have hB' : IsOrthonormalBasis R.k y.val (B.map e) :=
    fun i j => (hm y (B i) (B j)).trans (hB i j)
  have hz : (center y.val).2 ∈ (Sobolev.chart y.val).target :=
    (Sobolev.chart y.val).map_source (mem_extChartAt_source _)
  have H (x : M) (hx : x = Support.Spatial.point y.val (center y.val))
      (b : Module.Basis (Fin M.dim) ℝ (TangentSpace R.B x)) (h' : IsOrthonormalBasis R.k x b) :
      traceHess (DistanceCutoff.matrix (fun _ => m) y.val) (h ∘ p ∘ (Sobolev.chart y.val).symm)
        (center y.val) =
      ∑ i, deriv (deriv (fun r : ℝ => h (p (fiberExponential G x (r • b i))))) 0 := by
    subst x
    exact Support.Spatial.trace R.i R.diff hd hb (fun _ => m) hz R.iso hG (h ∘ p) hh b h'
  refine (H y.val ((Sobolev.chart y.val).left_inv (mem_extChartAt_source _)).symm
    (B.map e) hB').trans (Finset.sum_congr rfl fun i _ => ?_)
  apply Filter.EventuallyEq.deriv_eq
  apply Filter.EventuallyEq.deriv
  filter_upwards [exponential_germ hi hc hd hF hG y (B i)] with r hr
  exact congrArg h ((congrArg p hr.symm).trans (he _))

theorem ricci_pull (R : Rebase m) (i : SmoothImmersion S M.presentation Subtype.val)
    (hi : IsLocalIsometry (pullbackMetric (Transport.metric m) _ i) R.k Subtype.val)
    (he : ∀ x v, R.L x.val (SmoothManifolds.differential S R.B Subtype.val hi.1.1 x v) =
        i.differential x v)
    {C : Connection (tangentBundle S)} (hc : IsLeviCivita (pullbackMetric (Transport.metric m) _ i) C)
    {T : CurvatureTensor S} (ht : RepresentsCurvature C T)
    (x : connectedComponent q) (v : TangentSpace S x) :
    P202.RicciData.ricci T x v v = Geometry.ricci m x.val
      ((Atlas.tangentEquiv M x.val).symm (i.differential x v))
      ((Atlas.tangentEquiv M x.val).symm (i.differential x v)) := by
  obtain ⟨D,hd,_⟩ := Geo0701.C0103.exists_unique R.k
  obtain ⟨T',ht',_⟩ := Geo0701.C0201.curvature_and_commutators.2.1 D
  rw [ricci_map hi hc hd ht ht', Support.Spatial.ricci_transfer R.i R.diff R.iso hd ht',he]


theorem chart_ramp (hb : M.model.boundary M = ∅) (hc : Pointed.completeMetric m)
    (i : SmoothImmersion S M.presentation Subtype.val)
    (hi : IsLocalDiffeomorphism S M.presentation Subtype.val)
    {p : M → connectedComponent q} (hp : IsSmoothMap M.presentation S p)
    (he : ∀ y : connectedComponent q, p y.val = y)
    (y : connectedComponent q) (r : ℝ) (hr : (distance m q y.val).toReal = r)
    (hr' : 1/2 ≤ r) : ChartRamp m q y.val r := by
  letI : ConnectedSpace (connectedComponent q) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let g := pullbackMetric (Transport.metric m) _ i
  let o : connectedComponent q := ⟨q,mem_connectedComponent⟩
  have hdist (z : connectedComponent q) :
      lengthDistance g o z = (distance m q z.val).toReal := by
    rw [LengthBridge.native m ((LengthBridge.finite_iff m _ _).mpr z.property)]
    exact congrArg sInf (pathLengths_pull m i hp he o z)
  obtain ⟨R⟩ := rebase_exists m hb
  obtain ⟨hiso,hinc⟩ := inclusion R i hi
  obtain ⟨C,hC,_⟩ := Geo0701.C0103.exists_unique g
  obtain ⟨T,hT,_⟩ := Geo0701.C0201.curvature_and_commutators.2.1 C
  obtain ⟨F,hF⟩ := Geo0701.C0105.family_exists S C
  obtain ⟨J,u,hu,hs,hq,hx,hunit,h,hh,hval,hupper,hindex⟩ :=
    Support.intrinsicIndexSupport S g (pull_complete m hc i hp he) C hC T hT F hF o y r
      (1/2) ((hdist y).trans hr) (by norm_num) hr'
  let γ := postcompose _ i.smooth (CompleteExponentialMinimizers.geodesicRepresentative
    C J u hu (by linarith : 0 ≤ r) hs)
  have hv (s : ℝ) (hs' : s ∈ Icc 0 r) :
      P202.CurveData.velocity M.presentation γ s = i.differential (u s).1 (u s).2 :=
    PiecewiseCurves.velocity_eq (PiecewiseCurves.HasVelocityAt.postcomp i.smooth
      (MetricGeodesicCompleteness.geodesic_hasVelocityAt C hu (hs hs')) _ (i.isDifferential _))
  refine ⟨γ,congrArg Subtype.val hq,congrArg Subtype.val hx,?_,?_⟩
  · intro s hs'
    unfold P202.CurveData.speed
    rw [hv s hs']
    exact hunit s (hs hs')
  have hric (s : ℝ) (hs' : s ∈ Icc 0 r) :
      P202.RicciData.ricci T (u s).1 (u s).2 (u s).2 = pathRicci γ m s := by
    unfold pathRicci pathVelocity
    rw [hv s hs']
    exact ricci_pull R i hiso hinc hC hT _ _
  obtain ⟨W,hw,hwy,hsm⟩ := chart_domain hb hp y.val (h := h) (by rwa [he])
  let a := Sobolev.chart y.val
  have ha : a.symm (a y.val) = y.val := a.left_inv (mem_extChartAt_source _)
  refine ⟨_,W,hw,hwy,hsm,?_,?_,?_⟩
  · change h (p (a.symm (a y.val))) = r
    rw [ha,he,hval]
  · have ht := (Support.Spatial.chart_open hb y.val).mem_nhds
      (a.map_source (mem_extChartAt_source _))
    have ht' : Tendsto a.symm (𝓝 (a y.val)) (𝓝 y.val) := by
      have H : ContinuousAt a.symm (a y.val) := (continuousOn_extChartAt_symm y.val).continuousAt ht
      simpa only [ha] using H.tendsto
    have ht'' : Tendsto (p ∘ a.symm) (𝓝 (a y.val)) (𝓝 y) := by
      simpa only [he] using (hp y.val).1.tendsto.comp ht'
    filter_upwards [ht''.eventually hupper,ht'.eventually ((opened q).eventually_mem y.property)]
      with z hz hz'
    rw [hdist] at hz
    have H : p (a.symm z) = ⟨a.symm z,hz'⟩ := he ⟨a.symm z,hz'⟩
    change (distance m q (a.symm z)).toReal ≤ h (p (a.symm z))
    rw [H]
    simpa only [Function.comp_apply,H] using hz
  · obtain ⟨B,hB⟩ := RicciScalarBianchi.exists_orthonormal_basis g y
    rw [trace_pull hb R hiso hC hF he h y (hsm.contDiffAt (hw.mem_nhds hwy)) B hB]
    refine (hindex B hB).trans_eq (congrArg₂ (· + ·) ?_ ?_)
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
      intro s hs'
      exact congrArg (fun w => (M.dim:ℝ)/(1/2:ℝ)^2 - (s/(1/2:ℝ))^2 * w)
        (hric s ⟨hs'.1,hs'.2.trans hr'⟩)
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le hr']
      intro s hs'
      exact congrArg Neg.neg (hric s ⟨by linarith [hs'.1],hs'.2⟩)

end Component

theorem exists_distanceBarrier : distanceBarrierResult := by
  apply barrier_of_chart_ramps
  intro M hb m hc q x hx hr
  obtain ⟨S,p,hi,hp,he⟩ := Component.presentation hb q
  obtain ⟨i,hl,_⟩ := Component.immersion hi hp he
  exact Component.chart_ramp hb hc i hl hp he ⟨x,hx⟩ _ rfl hr

end IndexGeometry.GEO12.PointedKernel
