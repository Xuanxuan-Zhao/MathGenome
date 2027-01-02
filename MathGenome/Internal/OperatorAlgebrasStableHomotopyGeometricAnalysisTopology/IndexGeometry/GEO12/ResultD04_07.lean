import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PlaneProjection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ProjectedMass
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_06
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_07

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Filter Set MeasureTheory
open IndexGeometry.GEO12.MeanFlow
namespace IndexGeometry.GEO12.TangentFlow
open PlaneProjection (FrameMap graphJet_tendsto graphArea graphArea_pos graph_area_formula
  Space std graphGram fixedTime fixedTime_smooth fixedTime_deriv)
open ProjectedMass (chartIntegrable chartIntegrable_of_continuous)

variable {M : Manifold} {m : ℕ} {I : Set ℝ} {F : ℝ → M → Ambient m}
  {t₀ : ℝ} {r : ℕ → ℝ} (P : Geometry.ChartPartition M) (x₀ : Ambient m)

theorem mass_nonneg (t : ℝ) (ht : t < t₀) : 0 ≤ gaussianMass P F x₀ t₀ t := by
  have := sub_pos.mpr ht
  apply tsum_nonneg
  intro i
  apply integral_nonneg
  intro z
  dsimp [huiskenKernel]
  positivity

theorem diss_nonneg (t : ℝ) (ht : t < t₀) :
    0 ≤ Huisken.dissipation P (F t) x₀ t₀ t := by
  have := sub_pos.mpr ht
  apply tsum_nonneg
  intro i
  apply integral_nonneg
  intro z
  dsimp [huiskenKernel]
  positivity

theorem mass_antitone (h : closedMCF I F) :
    AntitoneOn (gaussianMass P F x₀ t₀) (I ∩ Iio t₀) := by
  have d := fun (t : ℝ) (ht : t ∈ I ∩ Iio t₀) =>
    (huiskenMonotonicity h P x₀ t₀ t ht.1 ht.2).mono (inter_subset_left (t := Iio t₀))
  have e := fun (t : ℝ) (ht : t ∈ interior (I ∩ Iio t₀)) =>
    (d t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  refine antitoneOn_of_deriv_nonpos ((convex_iff_ordConnected.mpr h.2.1).inter
    (convex_Iio _)) (fun t ht => (d t ht).continuousWithinAt)
    (fun t ht => (e t ht).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [(e t ht).deriv]
  exact neg_nonpos.mpr (diss_nonneg (F := F) P x₀ t (interior_subset ht).2)

theorem density_exists (h : closedMCF I F) (hi : I ∈ 𝓝[<] t₀) :
    ∃ θ, hasGaussianDensity P I F x₀ t₀ θ := by
  let f := gaussianMass P F x₀ t₀
  let D := I ∩ Iio t₀
  have hd : D ∈ 𝓝[<] t₀ := inter_mem hi self_mem_nhdsWithin
  have ne := Filter.nonempty_of_mem hd
  have hb : BddBelow (f '' D) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact mass_nonneg P x₀ t ht.2
  refine ⟨sInf (f '' D), ?_⟩
  unfold hasGaussianDensity
  rw [nhdsWithin_inter_of_mem hi]
  refine ⟨inferInstance, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    filter_upwards [hd] with t ht
    exact ha.trans_le (csInf_le hb (mem_image_of_mem f ht))
  · intro b hb'
    obtain ⟨_,⟨t,ht,rfl⟩,lt⟩ := exists_lt_of_csInf_lt (ne.image f) hb'
    filter_upwards [hd, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show t < t₀ from ht.2))]
      with u hu htu
    exact (mass_antitone P x₀ h ht hu (le_of_lt htu)).trans_lt lt

theorem time_tendsto (hr : Tendsto r atTop atTop) {s : ℝ} (hs : s < 0) :
    Tendsto (fun j => time t₀ (r j) s) atTop (𝓝[<] t₀) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa [time] using (tendsto_const_nhds (x := t₀)).add
      ((tendsto_const_nhds (x := s)).div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hr))
  · filter_upwards [hr.eventually (eventually_gt_atTop 0)] with j hj
    exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos hs (by positivity))

theorem kernel_scale {s a : ℝ} (ha : 0 < a) (hs : s < 0) (y : Ambient m) :
    huiskenKernel x₀ t₀ (time t₀ a s) y =
      huiskenKernel 0 0 s (a • (y - x₀)) * a ^ m := by
  have he : (a ^ 2) ^ (-(m : ℝ) / 2) = (a ^ m)⁻¹ := by
    rw [← Real.rpow_natCast_mul ha.le, show (↑(2 : ℕ) : ℝ) * (-(m : ℝ) / 2) =
      -(m : ℝ) by push_cast; ring, Real.rpow_neg ha.le, Real.rpow_natCast]
  have hneg := neg_pos.mpr hs
  unfold huiskenKernel
  dsimp only
  rw [show t₀ - time t₀ a s = -s / a ^ 2 by unfold time; ring,
      zero_sub, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
      ← mul_div_assoc, Real.div_rpow (by positivity) (by positivity), he, div_inv_eq_mul,
      show -(‖y - x₀‖ ^ 2) / (4 * (-s / a ^ 2)) = -((a * ‖y - x₀‖) ^ 2) / (4 * -s) by
        field_simp]
  ring

lemma differential_scale {f : M → Ambient m} (hf : hypersurface f) (x : M)
    (a : ℝ) (v : Tangent M x) :
    differential (fun z => a • (f z - x₀)) x v = a • differential f x v := by
  have hd := (((hf.2.2.1.mdifferentiable (by simp) x).hasMFDerivAt.sub
    (hasMFDerivAt_const x₀ x)).const_smul a).mfderiv
  change mfderiv M.model 𝓘(ℝ, Ambient m) (fun z => a • (f z - x₀)) x = _ at hd
  unfold differential
  rw [hd]
  change a • (differential f x v - (0 : Ambient m)) = _
  rw [sub_zero]
  rfl

lemma hypersurface_scale {f : M → Ambient m} (hf : hypersurface f)
    {a : ℝ} (ha : 0 < a) : hypersurface (fun z => a • (f z - x₀)) := by
  refine ⟨hf.1,hf.2.1,?_,?_⟩
  · exact (contMDiff_const (c := a) (I := M.model) (I' := 𝓘(ℝ, ℝ))).smul
      (hf.2.2.1.sub (contMDiff_const (c := x₀)))
  · intro x v w e
    rw [differential_scale x₀ hf, differential_scale x₀ hf] at e
    apply hf.2.2.2 x
    simpa only [inv_smul_smul₀ ha.ne'] using congrArg (fun y => a⁻¹ • y) e

theorem gram_scale {f : M → Ambient m} (hf : hypersurface f) (x : M)
    (b : Fin M.dim → Tangent M x) (a : ℝ) :
    inducedGram (fun z => a • (f z - x₀)) x b = (a ^ 2) • inducedGram f x b := by
  ext i j
  simp only [inducedGram, Matrix.of_apply, differential_scale x₀ hf, real_inner_smul_left,
    real_inner_smul_right, Matrix.smul_apply, smul_eq_mul]
  ring

theorem mass_scale {s a : ℝ} (ha : 0 < a) (hs : s < 0)
    (hf : hypersurface (F (time t₀ a s))) :
    gaussianMass P (blowup F x₀ t₀ a) 0 0 s =
      gaussianMass P F x₀ t₀ (time t₀ a s) := by
  apply tsum_congr
  intro i
  apply integral_congr_ae
  filter_upwards with z
  unfold blowup
  dsimp only
  rw [gram_scale x₀ hf, Matrix.det_smul, Fintype.card_fin, show (a ^ 2) ^ M.dim = (a ^ m) ^ 2 by rw [hf.1, pow_right_comm],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ a ^ m),
    kernel_scale x₀ ha hs]
  ring

theorem scaled_mass_limit (h : closedMCF I F) (hi : I ∈ 𝓝[<] t₀)
    (hr : Tendsto r atTop atTop) {θ : ℝ} (hd : hasGaussianDensity P I F x₀ t₀ θ)
    {s : ℝ} (hs : s < 0) :
    Tendsto (fun j => gaussianMass P (blowup F x₀ t₀ (r j)) 0 0 s) atTop (𝓝 θ) := by
  have ht := time_tendsto (t₀ := t₀) hr hs
  have d := hd.2
  rw [nhdsWithin_inter_of_mem hi] at d
  apply (d.comp ht).congr'
  filter_upwards [ht.eventually hi, hr.eventually (eventually_gt_atTop 0)] with j hj hp
  exact (mass_scale P x₀ hp hs (h.2.2.2.2 _ hj).1).symm

/-- Any fixed negative time window contains a slice with arbitrarily small
dissipation in parabolic units. This avoids integrating a time derivative. -/
theorem small_dissipation (h : closedMCF I F) (hi : I ∈ 𝓝[<] t₀)
    (hr : Tendsto r atTop atTop) {a b ε : ℝ} (hab : a < b) (hb : b < 0) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∃ t ∈ Ioo (time t₀ (r j) a) (time t₀ (r j) b),
      t ∈ I ∧ Huisken.dissipation P (F t) x₀ t₀ t / r j ^ 2 < ε := by
  obtain ⟨θ,hd⟩ := density_exists P x₀ h hi
  have d := hd.2
  rw [nhdsWithin_inter_of_mem hi] at d
  have ta := time_tendsto (t₀ := t₀) hr (hab.trans hb)
  have tb := time_tendsto (t₀ := t₀) hr hb
  have lim := (d.comp ta).sub (d.comp tb)
  rw [sub_self] at lim
  filter_upwards [ta.eventually hi, tb.eventually hi, tb.eventually self_mem_nhdsWithin,
    hr.eventually (eventually_gt_atTop 0),
    lim.eventually (gt_mem_nhds (mul_pos he (sub_pos.mpr hab)))] with j ha hbj ht hp hdrop
  let A := time t₀ (r j) a
  let B := time t₀ (r j) b
  have hAB : A < B := add_lt_add_right (div_lt_div_of_pos_right hab (by positivity : 0 < r j ^ 2)) _
  have sub : Icc A B ⊆ I := h.2.1.out ha hbj
  have der := fun t (ht' : t ∈ Icc A B) =>
    (huiskenMonotonicity h P x₀ t₀ t (sub ht') (ht'.2.trans_lt ht)).mono sub
  obtain ⟨t,ht',eq⟩ := exists_hasDerivAt_eq_slope (gaussianMass P F x₀ t₀)
    (fun u => -Huisken.dissipation P (F u) x₀ t₀ u) hAB
    (fun u hu => (der u hu).continuousWithinAt)
    (fun u hu => (der u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
  refine ⟨t,ht',sub (Ioo_subset_Icc_self ht'),?_⟩
  rw [eq_div_iff (sub_pos.mpr hAB).ne'] at eq
  have len : B - A = (b - a) / r j ^ 2 := by unfold A B time; ring
  rw [len] at eq
  change gaussianMass P F x₀ t₀ A - gaussianMass P F x₀ t₀ B < ε * (b - a) at hdrop
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hab).le
  rw [← mul_div_assoc, neg_mul, neg_div] at eq
  rw [div_mul_eq_mul_div]
  linarith

theorem normal_drift_sq (h : smoothMCF I F) {t : ℝ} (ht : t ∈ I) (τ : ℝ) (x : M) :
    ⟪Huisken.drift I F t x₀ τ x, Huisken.normal (F t) x⟫_ℝ ^ 2 =
    ‖Huisken.defect (F t) x₀ τ x‖ ^ 2 := by
  have hv := (h.2.2.2 t ht).2 x _ (Huisken.normal_unit (h.2.2.2 t ht).1 x)
  rw [← Huisken.defect_scalar h ht, sq]
  congr 1
  rw [Huisken.drift, inner_add_left, real_inner_smul_left, Huisken.velocity, hv]

theorem normalized_derivative (h : smoothMCF (Iio 0) F) {s : ℝ} (hs : s < 0) (x : M) :
    HasDerivAt (fun u => (Real.sqrt (-u))⁻¹ • F u x)
      ((Real.sqrt (-s))⁻¹ • Huisken.drift (Iio 0) F s 0 |s| x) s := by
  have hn := neg_pos.mpr hs
  have hsq := Real.sqrt_pos.mpr hn
  have hv := (Huisken.velocity_deriv h hs x).hasDerivAt (gt_mem_nhds hs)
  have hd := (((hasDerivAt_id' s).neg.sqrt hn.ne').inv hsq.ne').smul hv
  convert hd using 1
  simp only [Huisken.drift, sub_zero, abs_of_neg hs, Pi.neg_apply, Pi.inv_apply, smul_add, smul_smul]
  congr 2
  rw [Real.sq_sqrt hn.le]
  have hsn := hs.ne
  field_simp

theorem normalized_normal_zero (h : smoothMCF (Iio 0) F) {s : ℝ} (hs : s < 0) (x : M)
    (hz : Huisken.defect (F s) 0 |s| x = 0) :
    ⟪deriv (fun u => (Real.sqrt (-u))⁻¹ • F u x) s, Huisken.normal (F s) x⟫_ℝ = 0 := by
  have e := normal_drift_sq 0 h (t := s) hs |s| x
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at e
  rw [(normalized_derivative h hs x).deriv, real_inner_smul_left, sq_eq_zero_iff.mp e, mul_zero]

variable {L : Manifold} {J : ℕ → Set ℝ} {G : ℕ → ℝ → M → Ambient m}
    {N : ℝ → L → Ambient m} {q : ℕ}

/-- A point on any limit branch is approached at the same time by the approximants. -/
theorem approach (hc : smoothLocalImmersionConvergence J G N q)
    {t : ℝ} (ht : t < 0) {a : Ambient m} (ha : a ∈ range (N t))
    {W : Set (ℝ × Ambient m)} (hw : W ∈ 𝓝 (t,a)) :
    ∀ᶠ j in atTop, ∃ x, (t,G j t x) ∈ W := by
  obtain ⟨n,A,U,V,u,v,_,_,hz,_,_,h0,⟨p,_,hp⟩,hv,hl⟩ := (hc.2.2 t ht a).1 ha
  obtain ⟨x,hx⟩ := ha
  have az : A (0,0) = 0 := A.map_zero
  obtain ⟨i,hi⟩ := (hp (t,0) hz).2.2 x 0 h0 (by simpa [az] using hx)
  have hu := ((hp (t,0) hz).2.1 i).2
  rw [hi,hx] at hu
  have hu0 : u i (t,0) = 0 := by
    have ee : A (0,u i (t,0)) = 0 := by simpa using hu.symm
    exact congrArg Prod.snd (A.injective (ee.trans A.map_zero.symm))
  let k : Fin n × Fin q := (i,⟨0,hc.1⟩)
  have l := (hl k 0).tendsto_at hz
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] at l
  have lv : Tendsto (fun j => v j k (t,0)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply,k,hu0] using
      ((continuousMultilinearCurryFin0 ℝ (Base m) ℝ).continuous.tendsto _).comp l
  have lc : Continuous (fun b : ℝ => (t,a + A (0,b))) := by fun_prop
  have w := ((lc.tendsto 0).comp lv).eventually (show W ∈ 𝓝 (t,a + A (0,0)) by simpa [az] using hw)
  filter_upwards [hv,w] with j hj hW
  obtain ⟨p',_,hp'⟩ := hj
  refine ⟨p' k (t,0), ?_⟩
  rw [((hp' (t,0) hz).2.1 k).2]
  exact hW

abbrev Negative := Iio (0 : ℝ)

def rayTimes (N : ℝ → L → Ambient m) (y : Ambient m) : Set Negative :=
  {s | Real.sqrt |s.val| • y ∈ range (N s.val)}

theorem ray_closed (hc : smoothLocalImmersionConvergence J G N q) (y : Ambient m) :
    IsClosed (rayTimes N y) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro s hs
  obtain ⟨W,hw,he⟩ := (hc.2.2 s s.property _).2 hs
  obtain ⟨V,hv,ho,hp⟩ := mem_nhds_iff.mp hw
  have ct : Continuous (fun u : Negative => (u.val,Real.sqrt |u.val| • y)) := by fun_prop
  filter_upwards [ct.continuousAt (x := s) (ho.mem_nhds hp)] with u hu
  intro h
  obtain ⟨j,hj,x,hx⟩ := (he.and (approach hc u.property h (ho.mem_nhds hu))).exists
  exact hj (u,G j u x) (hv hx) u.property ⟨x,rfl⟩

theorem homothety_of_ray_open (hc : smoothLocalImmersionConvergence J G N q)
    (hop : ∀ y, IsOpen (rayTimes N y)) {s : ℝ} (hs : s < 0) :
    range (N s) = (fun y => Real.sqrt |s| • y) '' range (N (-1)) := by
  have allTimes (y : Ambient m) (t u : Negative) (ht : t ∈ rayTimes N y) :
      Real.sqrt |u.val| • y ∈ range (N u.val) := by
    change u ∈ rayTimes N y
    have : PreconnectedSpace Negative := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Iio
    rw [IsClopen.eq_univ ⟨ray_closed hc y, hop y⟩ ⟨t,ht⟩]
    trivial
  have hne : Real.sqrt |s| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hs.ne)).ne'
  ext x
  constructor
  · intro hx
    refine ⟨(Real.sqrt |s|)⁻¹ • x, ?_, smul_inv_smul₀ hne x⟩
    have hmem : (⟨s,hs⟩ : Negative) ∈ rayTimes N ((Real.sqrt |s|)⁻¹ • x) := by
      change Real.sqrt |s| • (Real.sqrt |s|)⁻¹ • x ∈ range (N s)
      rwa [smul_inv_smul₀ hne]
    simpa using allTimes _ _ ⟨-1,by norm_num⟩ hmem
  · rintro ⟨y,hy,rfl⟩
    apply allTimes y ⟨-1,by norm_num⟩ ⟨s,hs⟩
    change Real.sqrt |(-1 : ℝ)| • y ∈ range (N (-1))
    simpa using hy

/-- Only a local upper estimate is needed for the plane exclusion. -/
theorem density_le_one (h : closedMCF I F) (hi : I ∈ 𝓝[<] t₀)
    (hr : Tendsto r atTop atTop) {θ : ℝ} (hd : hasGaussianDensity P I F x₀ t₀ θ)
    (tails : uniformTails P (fun j => blowup F x₀ t₀ (r j)))
    (bound : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      gaussianMass P (blowup F x₀ t₀ (r j)) 0 0 (-1) -
        tailMass P (blowup F x₀ t₀ (r j) (-1)) R < 1 + ε) : θ ≤ 1 := by
  by_contra! hθ
  let ε := (θ - 1) / 3
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨R,hR,ht⟩ := tails ε he
  have hg := scaled_mass_limit P x₀ h hi hr hd (s := -1) (by norm_num)
  obtain ⟨j,hj,hb,hl⟩ := (ht.and ((bound R hR ε he).and
    (hg.eventually (lt_mem_nhds (show 1 + 2 * ε < θ by unfold ε; linarith))))).exists
  dsimp only at hj hl
  linarith


/-- Velocity in a moving system of parameters. -/
theorem moving_derivative {s : ℝ} {c : ℝ → L}
    (h : MDifferentiableAt (𝓘(ℝ, ℝ).prod L.model) 𝓘(ℝ, Ambient m)
      (Function.uncurry N) (s,c s))
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) L.model c s) :
    HasDerivAt (fun u => N u (c u))
      (deriv (fun u => N u (c s)) s +
        differential (N s) (c s) (mfderiv 𝓘(ℝ, ℝ) L.model c s (1 : ℝ))) s := by
  have hid : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id s := mdifferentiableAt_id
  have e := mfderiv_comp s h (hid.prodMk hc)
  have d := (mdifferentiableAt_iff_differentiableAt.mp (h.comp s (hid.prodMk hc))).hasDerivAt
  rw [mfderiv_prodMk hid hc, mfderiv_eq_fderiv] at e
  have ev := DFunLike.congr_fun e (1 : ℝ)
  let v : TangentSpace (𝓘(ℝ, ℝ).prod L.model) (s,c s) := ((1 : ℝ),mfderiv 𝓘(ℝ, ℝ) L.model c s (1 : ℝ))
  have ee := mfderiv_prod_eq_add_apply (v := v) h
  rw [mfderiv_eq_fderiv (f := fun u => Function.uncurry N (u,c s))] at ee
  rw [mfderiv_id] at ev
  convert d using 1 <;> try rfl
  exact (ev.trans ee).symm

def horizontal (A : FrameMap m) : Ambient m →L[ℝ] (Fin m → ℝ) :=
  (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ).comp A.symm.toContinuousLinearMap

lemma horizontal_apply (A : FrameMap m) (w : Fin m → ℝ) (b : ℝ) :
    horizontal A (A (w,b)) = w := by
  change (A.symm (A (w,b))).1 = w
  rw [A.symm_apply_apply]

theorem horizontal_surj {f : L → Ambient m} {p : (Fin m → ℝ) → L}
    {w : Fin m → ℝ} (A : FrameMap m) (a : Ambient m)
    (hf : hypersurface f) (hp : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ) L.model p w)
    (he : ∀ᶠ b in 𝓝 w, horizontal A (f (p b)) = horizontal A a + b) :
    Function.Surjective (fun v => horizontal A (differential f (p w) v)) := by
  have df := hf.2.2.1.mdifferentiable (by simp) (p w)
  have eq := mfderiv_comp w df hp
  rw [mfderiv_eq_fderiv] at eq
  have hfp := mdifferentiableAt_iff_differentiableAt.mp (df.comp w hp)
  have dh := (horizontal A).hasFDerivAt.comp w hfp.hasFDerivAt
  have eq' := dh.fderiv.symm.trans ((show (horizontal A) ∘ f ∘ p =ᶠ[𝓝 w]
    (fun b => horizontal A a + b) from he).fderiv_eq.trans
      ((hasFDerivAt_id (𝕜 := ℝ) w).const_add (horizontal A a)).fderiv)
  intro b
  refine ⟨mfderiv 𝓘(ℝ, Fin m → ℝ) L.model p w b, ?_⟩
  have ev : fderiv ℝ (f ∘ p) w b = differential f (p w)
      (mfderiv 𝓘(ℝ, Fin m → ℝ) L.model p w b) := DFunLike.congr_fun eq b
  change horizontal A (differential f (p w) _) = _
  rw [← ev]
  exact DFunLike.congr_fun eq' b

lemma vertical_zero {f : L → Ambient m} {x : L} {n v : Ambient m} {A : FrameMap m}
    (hn : unitNormal f x n)
    (hs : Function.Surjective (fun w => horizontal A (differential f x w)))
    (hv : horizontal A v = 0) (hp : ⟪v,n⟫_ℝ = 0) : v = 0 := by
  by_contra hne
  have hb : (A.symm v).2 ≠ 0 := by
    intro h
    apply hne
    apply A.symm.injective
    rw [map_zero]
    exact Prod.ext hv h
  obtain ⟨w,hw⟩ := hs (horizontal A n)
  dsimp only at hw
  let c := (A.symm (n - differential f x w)).2 / (A.symm v).2
  have eq : n - differential f x w = c • v := by
    apply A.symm.injective
    rw [map_smul]
    apply Prod.ext
    · change horizontal A (n - differential f x w) = c • horizontal A v
      rw [map_sub, hw,hv,smul_zero,sub_self]
    · exact (div_mul_cancel₀ _ hb).symm
  have d := congrArg (fun z => ⟪z,n⟫_ℝ) eq
  simp only [inner_sub_left, hn.2, real_inner_smul_left, hp, real_inner_self_eq_norm_sq,
    hn.1,one_pow,sub_zero,mul_zero,one_ne_zero] at d

theorem moving_normalized {s : ℝ} {c : ℝ → L} (h : smoothMCF (Iio 0) N)
    (hs : s < 0) (hc : MDifferentiableAt 𝓘(ℝ, ℝ) L.model c s)
    (hz : Huisken.defect (N s) 0 |s| (c s) = 0) :
    ∃ v, HasDerivAt (fun u => (Real.sqrt (-u))⁻¹ • N u (c u)) v s ∧
      ⟪v, Huisken.normal (N s) (c s)⟫_ℝ = 0 := by
  have hn := neg_pos.mpr hs
  have hd := ((h.2.2.1 (s,c s) ⟨hs,trivial⟩).contMDiffAt
    ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hs,trivial⟩)).mdifferentiableAt (by simp)
  have d := moving_derivative (N := N) hd hc
  have e := (((hasDerivAt_id' s).neg.sqrt hn.ne').inv (Real.sqrt_pos.mpr hn).ne')
  have f := (Huisken.velocity_deriv h hs (c s)).hasDerivAt (gt_mem_nhds hs)
  have g := normalized_normal_zero h hs (c s) hz
  erw [(e.smul f).deriv] at g
  refine ⟨_, e.smul d, ?_⟩
  rw [f.deriv,smul_add, add_right_comm,inner_add_left,g,
    real_inner_smul_left, (Huisken.normal_unit (h.2.2.2 s hs).1 (c s)).2, mul_zero,add_zero]

theorem normalized_path_constant {s : ℝ} {c : ℝ → L} {A : FrameMap m}
    {y : Ambient m} (h : smoothMCF (Iio 0) N) (hs : s < 0)
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) L.model c s)
    (hz : Huisken.defect (N s) 0 |s| (c s) = 0)
    (hsurj : Function.Surjective (fun w => horizontal A (differential (N s) (c s) w)))
    (he : ∀ᶠ t in 𝓝 s, horizontal A (N t (c t)) = Real.sqrt (-t) • horizontal A y) :
    HasDerivAt (fun u => (Real.sqrt (-u))⁻¹ • N u (c u)) 0 s := by
  obtain ⟨v,hv,hp⟩ := moving_normalized h hs hc hz
  have ec : (horizontal A) ∘ (fun u => (Real.sqrt (-u))⁻¹ • N u (c u)) =ᶠ[𝓝 s]
      (fun _ => horizontal A y) := by
    filter_upwards [he,gt_mem_nhds hs] with t ht hn
    simp only [Function.comp_apply, map_smul, ht,
      inv_smul_smul₀ (Real.sqrt_pos.mpr (neg_pos.mpr hn)).ne']
  have dh := (horizontal A).hasFDerivAt.comp_hasDerivAt s hv
  have hzero := dh.unique ((hasDerivAt_const s (horizontal A y)).congr_of_eventuallyEq ec)
  rwa [vertical_zero (Huisken.normal_unit (h.2.2.2 s hs).1 _) hsurj hzero hp] at hv

theorem ray_open (hc : smoothLocalImmersionConvergence J G N q)
    (h : smoothMCF (Iio 0) N)
    (hz : ∀ t < 0, ∀ x, Huisken.defect (N t) 0 |t| x = 0) (y : Ambient m) :
    IsOpen (rayTimes N y) := by
  rw [isOpen_iff_mem_nhds]
  intro s hs
  let a := Real.sqrt |s.val| • y
  have ha : a ∈ range (N s.val) := hs
  obtain ⟨n,A,U,V,u,v,_,ho,hz0,ht,_,h0,⟨p,hp,he⟩,_⟩ := (hc.2.2 s s.property a).1 ha
  obtain ⟨x,hx⟩ := ha
  have az : A (0,0) = 0 := A.map_zero
  obtain ⟨i,hi⟩ := (he (s,0) hz0).2.2 x 0 h0 (by simpa [az] using hx)
  let z : ℝ → Base m := fun t => (t,Real.sqrt (-t) • horizontal A y - horizontal A a)
  let c := p i ∘ z
  let f : ℝ → Ambient m := fun t => (Real.sqrt (-t))⁻¹ • N t (c t)
  have hs0 : s.val < 0 := s.property
  have ez : z s = (s.val,0) := by simp [z,a,abs_of_neg hs0]
  have cz : Continuous z := by unfold z; fun_prop
  have heart : ∀ t, z t ∈ U → HasDerivAt f 0 t := by
    intro t hu
    have ht0 : t < 0 := ht _ hu
    have dp := ((hp i).1 (z t) hu).contMDiffAt (ho.mem_nhds hu)
    have dz : DifferentiableAt ℝ z t :=
      (differentiableAt_id.prodMk (((differentiableAt_id.neg.sqrt
        (neg_pos.mpr ht0).ne').smul (differentiableAt_const _)).sub (differentiableAt_const _)))
    have dc := (dp.mdifferentiableAt (by simp)).comp t
      (mdifferentiableAt_iff_differentiableAt.mpr dz)
    apply normalized_path_constant (A := A) (y := y) h ht0 dc (hz _ ht0 _)
    · let b : (Fin m → ℝ) → Base m := fun w => (t,w)
      have db : DifferentiableAt ℝ b (z t).2 := (differentiableAt_const _).prodMk differentiableAt_id
      have d := (dp.mdifferentiableAt (by simp)).comp (z t).2
        (mdifferentiableAt_iff_differentiableAt.mpr db)
      apply horizontal_surj (p := p i ∘ b) (w := (z t).2) A a (h.2.2.2 t ht0).1 d
      filter_upwards [db.continuousAt (ho.mem_nhds hu)] with w hw
      change horizontal A (N (b w).1 (p i (b w))) = _
      rw [((he _ hw).2.1 i).2, map_add, horizontal_apply]
    · filter_upwards [cz.continuousAt (x := t) (ho.mem_nhds hu)] with r hr
      change horizontal A (N (z r).1 (p i (z r))) = _
      rw [((he _ hr).2.1 i).2, map_add, horizontal_apply]
      simp only [z,add_sub_cancel]
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (cz.continuousAt (x := s.val) (ho.mem_nhds (show z s ∈ U by rwa [ez])))
  have hf : f s = y := by
    unfold f c
    rw [Function.comp_apply, ez,hi,hx]
    unfold a
    rw [abs_of_neg hs0,inv_smul_smul₀ (Real.sqrt_pos.mpr (neg_pos.mpr hs0)).ne']
  filter_upwards [continuous_subtype_val.continuousAt (x := s) (Metric.ball_mem_nhds _ hδ)]
    with t ht'
  have eq := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball s.val δ).isPreconnected
    (f := f) (fun u hu => (heart u (hball hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => (heart u (hball hu)).deriv) ht' (Metric.mem_ball_self hδ)
  have ht0 : t.val < 0 := t.property
  refine ⟨c t, ?_⟩
  rw [abs_of_neg ht0, ← hf, ← eq]
  exact (smul_inv_smul₀ (Real.sqrt_pos.mpr (neg_pos.mpr ht0)).ne' _).symm

theorem homothety (hc : smoothLocalImmersionConvergence J G N q)
    (h : smoothMCF (Iio 0) N)
    (hz : ∀ t < 0, ∀ x, Huisken.defect (N t) 0 |t| x = 0) {s : ℝ} (hs : s < 0) :
    range (N s) = (fun y => Real.sqrt |s| • y) '' range (N (-1)) :=
  homothety_of_ray_open hc (ray_open hc h hz) hs

/-- The vertical speed relative to parabolic dilation in a fixed graph box.
The coordinates need not be orthogonal. -/
def graphResidual (A : FrameMap m) (a : Ambient m) (u : Base m → ℝ) (z : Base m) : ℝ :=
  fderiv ℝ u z (1, -(2 * |z.1|)⁻¹ • (horizontal A a + z.2)) +
    (2 * |z.1|)⁻¹ * ((A.symm a).2 + u z)

section GraphLimit
variable {U : Set (Base m)} {z : Base m} {u : Base m → ℝ} {v : ℕ → Base m → ℝ}
    (A : FrameMap m) (a : Ambient m)
    (ho : IsOpen U) (hz : z ∈ U) (hu : ContDiffOn ℝ ∞ u U)
    (hl : ∀ k, TendstoLocallyUniformlyOn (fun j => iteratedFDeriv ℝ k (v j))
      (iteratedFDeriv ℝ k u) atTop U)

include ho hz hu hl

theorem residual_tendsto (ht : z.1 < 0) :
    Tendsto (fun p : ℕ × Base m => graphResidual A a (v p.1) p.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (graphResidual A a u z)) := by
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 z
  have dz : Tendsto (@Prod.snd ℕ (Base m)) l (𝓝 z) := tendsto_snd
  have dt : Tendsto (fun p : ℕ × Base m => (2 * |p.2.1|)⁻¹) l (𝓝 ((2 * |z.1|)⁻¹)) :=
    ((tendsto_const_nhds (x := (2 : ℝ))).mul dz.fst_nhds.abs).inv₀
      (mul_ne_zero (by norm_num) (abs_ne_zero.mpr ht.ne))
  have dv := (graphJet_tendsto ho hz hu hl 0).eval_const (0 : Fin 0 → Base m)
  simp only [iteratedFDeriv_zero_apply] at dv
  let b : Base m → Base m := fun w => (1, -(2 * |w.1|)⁻¹ • (horizontal A a + w.2))
  have db : Tendsto (fun p : ℕ × Base m => b p.2) l (𝓝 (b z)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).prodMk_nhds (dt.neg.smul ((tendsto_const_nhds (x := horizontal A a)).add dz.snd_nhds))
  have df := (graphJet_tendsto ho hz hu hl 1).eval
    (show Tendsto (fun p : ℕ × Base m => fun _ : Fin 1 => b p.2) l (𝓝 (fun _ => b z)) from
      tendsto_pi_nhds.mpr fun _ => db)
  simp only [iteratedFDeriv_one_apply] at df
  exact df.add (dt.mul ((tendsto_const_nhds (x := (A.symm a).2)).add dv))

theorem residual_lower_bound (ht : z.1 < 0) (hne : graphResidual A a u z ≠ 0) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∃ W ∈ 𝓝 z, W ⊆ U ∧ ∀ᶠ j in atTop, ∀ w ∈ W,
      ε < |graphResidual A a (v j) w| ∧ ‖fderiv ℝ (v j) w‖ < C := by
  have hp := abs_pos.mpr hne
  have d := (residual_tendsto A a ho hz hu hl ht).abs.eventually
    (lt_mem_nhds (half_lt_self hp))
  have e := (graphJet_tendsto ho hz hu hl 1).norm.eventually
    (gt_mem_nhds (lt_add_one _))
  simp only [norm_iteratedFDeriv_one] at e
  obtain ⟨p,hp',b,hb,hd⟩ := eventually_prod_iff.mp (d.and e)
  refine ⟨_,_,half_pos hp,show 0 < ‖fderiv ℝ u z‖ + 1 by positivity,
    U ∩ {w | b w}, inter_mem (ho.mem_nhds hz) hb, inter_subset_left, ?_⟩
  filter_upwards [hp'] with j hj w hw
  exact hd hj hw.2

end GraphLimit

section GraphMotion
variable {z : Base m} {u : Base m → ℝ} {p : Base m → L}
    {A : FrameMap m} {a : Ambient m}
    (hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod L.model) 𝓘(ℝ, Ambient m)
      (Function.uncurry N) (z.1,p z))
    (hp : MDifferentiableAt 𝓘(ℝ, Base m) L.model p z)
    (hu : DifferentiableAt ℝ u z)
    (he : ∀ᶠ w in 𝓝 z, N w.1 (p w) = a + A (w.2,u w))

include hd hp hu he

theorem graph_velocity (b : Fin m → ℝ) :
    A (b,fderiv ℝ u z (1,b)) = deriv (fun t => N t (p z)) z.1 +
      differential (N z.1) (p z) (mfderiv 𝓘(ℝ, Base m) L.model p z ((1,b) : Base m)) := by
  have hf : MDifferentiableAt 𝓘(ℝ, Base m) 𝓘(ℝ, ℝ) Prod.fst z :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
  have e := mfderiv_comp z hd (hf.prodMk hp)
  rw [mfderiv_prodMk hf hp, mfderiv_eq_fderiv, mfderiv_eq_fderiv,
    fderiv_fst] at e
  have d := (A.toContinuousLinearMap.hasFDerivAt.comp z
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).prodMk hu.hasFDerivAt)).const_add a
  have eq : Function.uncurry N ∘ (fun w => (w.1,p w)) =ᶠ[𝓝 z]
      (fun w => a + (A.toContinuousLinearMap ∘ (fun w => (w.2,u w))) w) := he
  rw [eq.fderiv_eq (𝕜 := ℝ), d.fderiv] at e
  let v : TangentSpace (𝓘(ℝ, ℝ).prod L.model) (z.1,p z) :=
    ((1 : ℝ),mfderiv 𝓘(ℝ, Base m) L.model p z ((1,b) : Base m))
  have ee := mfderiv_prod_eq_add_apply (v := v) hd
  rw [mfderiv_eq_fderiv (f := fun t => Function.uncurry N (t,p z))] at ee
  exact (DFunLike.congr_fun e ((1,b) : Base m)).trans ee

theorem graph_pair {n : Ambient m} (hn : unitNormal (N z.1) (p z) n) :
    graphResidual A a u z * ⟪A (0,1),n⟫_ℝ =
      ⟪deriv (fun t => N t (p z)) z.1 + (2 * |z.1|)⁻¹ • N z.1 (p z), n⟫_ℝ := by
  let k := (2 * |z.1|)⁻¹
  let b := -k • (horizontal A a + z.2)
  have eq : graphResidual A a u z • A (0,1) =
      A (b,fderiv ℝ u z (1,b)) + k • N z.1 (p z) := by
    rw [he.self_of_nhds]
    apply A.symm.injective
    rw [map_smul, A.symm_apply_apply, map_add, A.symm_apply_apply, map_smul,
      map_add, A.symm_apply_apply]
    apply Prod.ext
    · change graphResidual A a u z • (0 : Fin m → ℝ) = b + k • (horizontal A a + z.2)
      rw [smul_zero]
      simp only [b,neg_smul,neg_add_cancel]
    · change graphResidual A a u z * 1 = fderiv ℝ u z (1,b) + k * ((A.symm a).2 + u z)
      rw [mul_one]
      rfl
  rw [← real_inner_smul_left,eq,graph_velocity hd hp hu he,inner_add_left,
    inner_add_left,hn.2,add_zero,inner_add_left]

/-- Decompose the normal using one graph tangent vector and the vertical direction. -/
theorem graph_normal {n : Ambient m} (hn : unitNormal (N z.1) (p z) n) :
    ((A.symm n).2 - fderiv ℝ u z (0,horizontal A n)) * ⟪A (0,1),n⟫_ℝ = 1 := by
  let b := horizontal A n
  let c := (A.symm n).2 - fderiv ℝ u z (0,b)
  have decomp : c • A (0,1) =
      n - (A (b,fderiv ℝ u z (1,b)) - A (0,fderiv ℝ u z (1,0))) := by
    apply A.symm.injective
    rw [map_smul, A.symm_apply_apply, map_sub, map_sub, A.symm_apply_apply, A.symm_apply_apply]
    apply Prod.ext
    · change c • (0 : Fin m → ℝ) = b - (b - 0)
      simp
    · change c * 1 = (A.symm n).2 - (fderiv ℝ u z (1,b) - fderiv ℝ u z (1,0))
      rw [← map_sub,show ((1,b) : Base m) - (1,0) = (0,b) by simp, mul_one]
  change c * _ = _
  rw [← real_inner_smul_left,decomp,graph_velocity hd hp hu he b,graph_velocity hd hp hu he 0]
  simp only [inner_sub_left,inner_add_left,hn.2,real_inner_self_eq_norm_sq,hn.1,one_pow,
    add_zero,sub_self,sub_zero]

theorem graph_estimate {n : Ambient m} (hn : unitNormal (N z.1) (p z) n) :
    |graphResidual A a u z| ≤
      (1 + ‖fderiv ℝ u z‖) * ‖A.symm.toContinuousLinearMap‖ *
      |⟪deriv (fun t => N t (p z)) z.1 + (2 * |z.1|)⁻¹ • N z.1 (p z), n⟫_ℝ| := by
  let c := (A.symm n).2 - fderiv ℝ u z (0,horizontal A n)
  have hc : |c| ≤ (1 + ‖fderiv ℝ u z‖) * ‖A.symm.toContinuousLinearMap‖ := by
    have hA : ‖A.symm n‖ ≤ ‖A.symm.toContinuousLinearMap‖ := by
      have hv := A.symm.toContinuousLinearMap.le_opNorm n
      rw [hn.1,mul_one] at hv
      exact hv
    have hb : ‖((0,horizontal A n) : Base m)‖ ≤ ‖A.symm.toContinuousLinearMap‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact (norm_fst_le (A.symm n)).trans hA
    rw [← Real.norm_eq_abs, add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_snd_le (A.symm n)).trans hA)
      (((fderiv ℝ u z).le_opNorm _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))))
  rw [← graph_pair hd hp hu he hn]
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
  rw [← abs_mul, mul_left_comm, show c * _ = 1 from graph_normal hd hp hu he hn, mul_one]
end GraphMotion

theorem time_derivative (s R : ℝ) : HasDerivAt (time t₀ R) (1 / R ^ 2) s :=
  ((hasDerivAt_id' s).div_const (R ^ 2)).const_add t₀

theorem blowup_smooth_at (h : smoothMCF I F) {s R : ℝ}
    (ht : I ∈ 𝓝 (time t₀ R s)) (x : M) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Ambient m)
      (Function.uncurry (blowup F x₀ t₀ R)) (s,x) := by
  have d := ((h.2.2.1 (time t₀ R s,x) ⟨mem_of_mem_nhds ht,trivial⟩).contMDiffAt
    (prod_mem_nhds ht univ_mem)).mdifferentiableAt (by simp)
  have dp : MDifferentiableAt (𝓘(ℝ, ℝ).prod M.model) (𝓘(ℝ, ℝ).prod M.model)
      (fun q : ℝ × M => (time t₀ R q.1, q.2)) (s,x) :=
    ((mdifferentiableAt_iff_differentiableAt.mpr
      (time_derivative (t₀ := t₀) s R).differentiableAt).comp (s,x)
        mdifferentiableAt_fst).prodMk mdifferentiableAt_snd
  exact (((d.comp (s,x) dp).hasMFDerivAt.sub
    (hasMFDerivAt_const x₀ (s,x))).const_smul R).mdifferentiableAt

theorem blowup_normal (h : smoothMCF I F) {s R : ℝ}
    (ht : I ∈ 𝓝 (time t₀ R s)) (x : M) :
    unitNormal (blowup F x₀ t₀ R s) x (Huisken.normal (F (time t₀ R s)) x) := by
  have hf := (h.2.2.2 _ (mem_of_mem_nhds ht)).1
  have hn := Huisken.normal_unit hf x
  refine ⟨hn.1,fun v => ?_⟩
  have d := (((hf.2.2.1.mdifferentiable (by simp) x).hasMFDerivAt.sub
    (hasMFDerivAt_const x₀ x)).const_smul R).mfderiv
  change mfderiv M.model 𝓘(ℝ, Ambient m) (blowup F x₀ t₀ R s) x = _ at d
  unfold differential
  rw [d]
  change ⟪R • (differential (F (time t₀ R s)) x v - (0 : Ambient m)), _⟫_ℝ = 0
  rw [sub_zero,real_inner_smul_left,hn.2,mul_zero]

theorem blowup_drift (h : smoothMCF I F) {s R : ℝ} (hs : s < 0) (hr : 0 < R)
    (ht : I ∈ 𝓝 (time t₀ R s)) (x : M) :
    deriv (fun t => blowup F x₀ t₀ R t x) s + (2 * |s|)⁻¹ • blowup F x₀ t₀ R s x =
    R⁻¹ • Huisken.drift I F (time t₀ R s) x₀ (t₀ - time t₀ R s) x := by
  have d := (Huisken.velocity_deriv h (mem_of_mem_nhds ht) x).hasDerivAt ht
  have da := ((d.scomp s (time_derivative s R)).sub_const x₀).const_smul R
  erw [da.deriv]
  rw [Huisken.drift,smul_add,blowup,smul_smul,smul_smul,smul_smul,
    show R * (1 / R ^ 2) = R⁻¹ by field_simp,abs_of_neg hs]
  congr 2
  have hneg := neg_pos.mpr hs
  rw [show t₀ - time t₀ R s = -s / R ^ 2 by unfold time; ring]
  field_simp

theorem scaled_graph_estimate {A : FrameMap m} {a : Ambient m}
    {p : Base m → M} {u : Base m → ℝ} {z : Base m} {R : ℝ}
    (h : smoothMCF I F) (hs : z.1 < 0) (hr : 0 < R)
    (ht : I ∈ 𝓝 (time t₀ R z.1))
    (hp : MDifferentiableAt 𝓘(ℝ, Base m) M.model p z)
    (hu : DifferentiableAt ℝ u z)
    (he : ∀ᶠ w in 𝓝 z, blowup F x₀ t₀ R w.1 (p w) = a + A (w.2,u w)) :
    |graphResidual A a u z| ≤ (1 + ‖fderiv ℝ u z‖) * ‖A.symm.toContinuousLinearMap‖ *
      (‖Huisken.defect (F (time t₀ R z.1)) x₀ (t₀ - time t₀ R z.1) (p z)‖ / R) := by
  have e := graph_estimate (N := blowup F x₀ t₀ R) (blowup_smooth_at x₀ h ht (p z))
    hp hu he (blowup_normal x₀ h ht (p z))
  have d := normal_drift_sq x₀ h (mem_of_mem_nhds ht) (t₀ - time t₀ R z.1) (p z)
  have dd := congrArg Real.sqrt d
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_sq (norm_nonneg _)] at dd
  rw [blowup_drift x₀ h hs hr ht, real_inner_smul_left, abs_mul, abs_inv,abs_of_pos hr,
    dd,inv_mul_eq_div] at e
  exact e

theorem defect_zero_of_residual {A : FrameMap m} {a : Ambient m}
    {p : Base m → L} {u : Base m → ℝ} {z : Base m}
    (h : smoothMCF (Iio 0) N) (hs : z.1 < 0)
    (hp : MDifferentiableAt 𝓘(ℝ, Base m) L.model p z)
    (hu : DifferentiableAt ℝ u z)
    (he : ∀ᶠ w in 𝓝 z, N w.1 (p w) = a + A (w.2,u w))
    (hr : graphResidual A a u z = 0) :
    Huisken.defect (N z.1) 0 |z.1| (p z) = 0 := by
  have hd := ((h.2.2.1 (z.1,p z) ⟨hs,trivial⟩).contMDiffAt
    ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hs,trivial⟩)).mdifferentiableAt (by simp)
  have d := graph_pair (N := N) hd hp hu he (Huisken.normal_unit (h.2.2.2 z.1 hs).1 (p z))
  rw [hr,zero_mul] at d
  have e := normal_drift_sq 0 h hs |z.1| (p z)
  rw [Huisken.drift,sub_zero,← ((Huisken.velocity_deriv h hs (p z)).hasDerivAt
    (gt_mem_nhds hs)).deriv,← d,zero_pow (by decide : 2 ≠ 0)] at e
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp e.symm)

theorem kernel_patch {U : Set (Base m)} {z : Base m} {u : Base m → ℝ}
    {v : ℕ → Base m → ℝ} (A : FrameMap m) (a : Ambient m)
    (ho : IsOpen U) (hz : z ∈ U) (hu : ContDiffOn ℝ ∞ u U)
    (hl : ∀ k, TendstoLocallyUniformlyOn (fun j => iteratedFDeriv ℝ k (v j))
      (iteratedFDeriv ℝ k u) atTop U) (ht : z.1 < 0) :
    ∃ η : ℝ, 0 < η ∧ ∃ W ∈ 𝓝 z, ∀ᶠ j in atTop, ∀ w ∈ W,
      η < huiskenKernel 0 0 w.1 (a + A (w.2,v j w)) := by
  have dv := (graphJet_tendsto ho hz hu hl 0).eval_const (0 : Fin 0 → Base m)
  simp only [iteratedFDeriv_zero_apply] at dv
  have dz : Tendsto (@Prod.snd ℕ (Base m)) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  let K : Base m × ℝ → ℝ := fun p => huiskenKernel 0 0 p.1.1 (a + A (p.1.2,p.2))
  have ht' : 0 < 0 - z.1 := sub_pos.mpr ht
  have hpos : 0 < K (z,u z) := by dsimp [K,huiskenKernel]; positivity
  have ck : ContinuousAt K (z,u z) := by
    unfold K huiskenKernel
    dsimp only
    apply ContinuousAt.mul
    · apply ContinuousAt.rpow_const
      · fun_prop
      · exact Or.inl (by dsimp; positivity)
    · apply ContinuousAt.rexp
      apply ContinuousAt.div
      · fun_prop
      · fun_prop
      · dsimp
        positivity
  obtain ⟨p,hp,b,hb,e⟩ := eventually_prod_iff.mp
    ((ck.tendsto.comp (dz.prodMk_nhds dv)).eventually (lt_mem_nhds (half_lt_self hpos)))
  refine ⟨_,half_pos hpos,{w | b w},hb,?_⟩
  filter_upwards [hp] with j hj w hw
  exact e hj hw

/-- A nonzero defect would persist on one whole sheet in a fixed open
space-time box, uniformly along the rescaled sequence. -/
theorem persistent_patch (h : smoothMCF I F) (hr : Tendsto r atTop atTop)
    (hc : smoothLocalImmersionConvergence (fun j => {s | time t₀ (r j) s ∈ I})
      (fun j => blowup F x₀ t₀ (r j)) N q)
    (hn : smoothMCF (Iio 0) N) {s : ℝ} (hs : s < 0) {x : L}
    (hd : Huisken.defect (N s) 0 |s| x ≠ 0) :
    ∃ (A : FrameMap m) (W : Set (Base m)) (δ η C : ℝ),
      IsOpen W ∧ (s,0) ∈ W ∧ (∀ z ∈ W, z.1 < 0) ∧ 0 < δ ∧ 0 < η ∧ 0 < C ∧
      ∀ᶠ j in atTop, ∃ (p : Base m → M) (u : Base m → ℝ),
        ContMDiffOn 𝓘(ℝ, Base m) M.model ∞ p W ∧ ContDiffOn ℝ ∞ u W ∧
        ∀ z ∈ W, ‖fderiv ℝ u z‖ < C ∧ blowup F x₀ t₀ (r j) z.1 (p z) = N s x + A (z.2,u z) ∧
          η < huiskenKernel 0 0 z.1 (N s x + A (z.2,u z)) ∧
          (I ∈ 𝓝 (time t₀ (r j) z.1) →
          δ < ‖Huisken.defect (F (time t₀ (r j) z.1)) x₀
            (t₀ - time t₀ (r j) z.1) (p z)‖ / r j) := by
  obtain ⟨n,A,U,V,u,v,_,ho,hz,ht,_,h0,⟨p,hp,he⟩,hv,hl⟩ :=
    (hc.2.2 s hs (N s x)).1 ⟨x,rfl⟩
  have az : A (0,0) = 0 := A.map_zero
  obtain ⟨i,hi⟩ := (he (s,0) hz).2.2 x 0 h0 (by simp [az])
  have dne : graphResidual A (N s x) (u i) (s,0) ≠ 0 := by
    intro e
    apply hd
    rw [← hi]
    apply defect_zero_of_residual (p := p i) (z := (s,0)) hn hs
      (((hp i).1 _ hz).contMDiffAt (ho.mem_nhds hz) |>.mdifferentiableAt (by simp))
      (((hp i).2.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)) _ e
    filter_upwards [ho.mem_nhds hz] with w hw
    exact ((he w hw).2.1 i).2
  let k : Fin n × Fin q := (i,⟨0,hc.1⟩)
  obtain ⟨ε,C,hε,hC,B,hB,hBU,hj⟩ := residual_lower_bound A (N s x) ho hz
    (hp i).2 (hl k) hs dne
  obtain ⟨η,hη,D,hD,hK⟩ := kernel_patch A (N s x) ho hz (hp i).2 (hl k) hs
  obtain ⟨W,hW,oW,zW⟩ := mem_nhds_iff.mp (inter_mem hB hD)
  have sub : W ⊆ U := fun _ hw => hBU (hW hw).1
  let D' := (1 + C) * ‖A.symm.toContinuousLinearMap‖ + 1
  have hD' : 0 < D' := by unfold D'; positivity
  refine ⟨A,W,ε / D',η,C,oW,zW,fun z hw => ht z (sub hw),div_pos hε hD',hη,hC,?_⟩
  filter_upwards [hv,hj,hK,hr.eventually (eventually_gt_atTop 0)] with j hpj hbj hkj hrj
  obtain ⟨l,hsmooth,heq⟩ := hpj
  refine ⟨l k,v j k,(hsmooth k).1.mono sub,(hsmooth k).2.mono sub,?_⟩
  intro z hw
  have zu := sub hw
  refine ⟨(hbj z (hW hw).1).2,((heq z zu).2.1 k).2,hkj z (hW hw).2,?_⟩
  intro hz'
  obtain ⟨lo,up⟩ := hbj z (hW hw).1
  have est := scaled_graph_estimate x₀ (p := l k) (A := A) (a := N s x) (u := v j k)
    h (ht z zu) hrj hz'
    (((hsmooth k).1 _ zu).contMDiffAt (ho.mem_nhds zu) |>.mdifferentiableAt (by simp))
    (((hsmooth k).2.contDiffAt (ho.mem_nhds zu)).differentiableAt (by simp))
    (by filter_upwards [ho.mem_nhds zu] with w hwu; exact ((heq w hwu).2.1 k).2)
  rw [div_lt_iff₀ hD',mul_comm]
  apply (lo.trans_le est).trans_le
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_right (add_le_add_right up.le 1) (norm_nonneg _)).trans
    (le_add_of_nonneg_right zero_le_one)


open Geometry

theorem defect_weight_continuous (h : smoothMCF I F) {t : ℝ} (ht : t ∈ I) :
    Continuous (fun x => ‖Huisken.defect (F t) x₀ (t₀ - t) x‖ ^ 2 *
      huiskenKernel x₀ t₀ t (F t x)) := by
  have hf := (h.2.2.2 t ht).1
  have hw : ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ (Huisken.drift I F t x₀ (t₀ - t)) :=
    (Huisken.velocity_smooth h ht).add
      ((contMDiff_const (c := (2 * (t₀ - t))⁻¹) (I := M.model) (I' := 𝓘(ℝ,ℝ))).smul
        (hf.2.2.1.sub (contMDiff_const (c := x₀))))
  have hd := (HuiskenVariation.normal_component_smooth hf _ hw _
    (Huisken.normal_unit hf)).continuous
  apply Continuous.mul
  · convert hd.norm.pow 2 using 1
    funext x
    simp only [Pi.pow_apply]
    rw [norm_smul, (Huisken.normal_unit hf x).1, mul_one, Real.norm_eq_abs, sq_abs,
      normal_drift_sq x₀ h ht]
  · have := hf.2.2.1.continuous
    simp only [huiskenKernel, div_eq_mul_inv]
    fun_prop

theorem dissipation_integrable (h : closedMCF I F) {t : ℝ} (ht : t ∈ I) :
    chartIntegrable P (F t) (fun x => ‖Huisken.defect (F t) x₀ (t₀ - t) x‖ ^ 2 *
      huiskenKernel x₀ t₀ t (F t x)) :=
  chartIntegrable_of_continuous P h.1 (h.2.2.2.2 t ht).1 (defect_weight_continuous x₀ h.2 ht)


/-- Apply the Euclidean substitution theorem on the pullbacks of the
disjoint chart pieces. No openness of those pieces is needed. -/
theorem lift_integral_le {f : M → Ambient m} {g : M → ℝ}
    (hg : ∀ x, 0 ≤ g x) (hint : chartIntegrable P f g)
    {D : Set (Model M)} (hm : MeasurableSet D)
    {p : Model M → M} (hc : ContinuousOn p D) (hi : InjOn p D)
    (hp : ∀ w ∈ D, MDifferentiableAt 𝓘(ℝ, Model M) M.model p w)
    {b : Model M → ℝ} (hb : IntegrableOn b D)
    (hbound : ∀ w ∈ D, ∀ a, p w ∈ (extChartAt M.model a).source →
      b w ≤ |(fderiv ℝ ((extChartAt M.model a) ∘ p) w).det| *
        (g (p w) * Real.sqrt (inducedGram f (p w) (chartFrame a (p w))).det)) :
    ∫ w in D, b w ≤ Integration.chartSum P (fun a x =>
      g x * Real.sqrt (inducedGram f x (chartFrame a x)).det) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let S : P.indices → Set (Model M) := fun i => D ∩ p ⁻¹' P.piece i
  have meas (i : P.indices) : MeasurableSet (S i) := by
    have em := (MeasurableEmbedding.subtype_coe hm).measurableSet_image'
      ((P.borel i).preimage (continuousOn_iff_continuous_domRestrict.mp hc).measurable)
    convert em using 1
    ext w
    exact ⟨fun hw => ⟨⟨w,hw.1⟩,hw.2,rfl⟩,by rintro ⟨x,hx,rfl⟩; exact ⟨x.property,hx⟩⟩
  have dis : Pairwise (Function.onFun Disjoint S) := by
    intro i j h
    exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp (P.disjoint h) hx.2 hy.2
  have cover : ⋃ i, S i = D := by
    simp only [S, ← inter_iUnion, ← preimage_iUnion, P.covers, preimage_univ, inter_univ]
  have hsum := hasSum_integral_iUnion meas dis (show IntegrableOn b (⋃ i, S i) by rwa [cover])
  rw [cover] at hsum
  rw [← hsum.tsum_eq]
  apply hsum.summable.tsum_le_tsum _ hint.2
  intro i
  let a := P.center i
  let e := extChartAt M.model a
  let φ := e ∘ p
  let G := fun z => g (e.symm z) * Real.sqrt
    (inducedGram f (e.symm z) (chartFrame a (e.symm z))).det
  have src (w) (hw : w ∈ S i) : p w ∈ e.source := P.subordinate i hw.2
  have sub : φ '' S i ⊆ e '' P.piece i := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨p w,hw.2,rfl⟩
  have inj : InjOn φ (S i) := by
    intro x hx y hy he
    exact hi hx.1 hy.1 (e.injOn (src x hx) (src y hy) he)
  have dh (w) (hw : w ∈ S i) : HasFDerivWithinAt φ (fderiv ℝ φ w) (S i) w := by
    have de : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ e (p w) :=
      contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using src w hw)
    exact (mdifferentiableAt_iff_differentiableAt.mp
      ((de.mdifferentiableAt (by simp)).comp w (hp w hw.1))).hasFDerivAt.hasFDerivWithinAt
  have int : IntegrableOn G (e '' P.piece i) := hint.1 i
  have nn : 0 ≤ᵐ[volume.restrict (e '' P.piece i)] G :=
    Eventually.of_forall fun z => mul_nonneg (hg _) (Real.sqrt_nonneg _)
  refine le_trans ?_ (setIntegral_mono_set int nn (Eventually.of_forall fun _ h => sub h))
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume (meas i) dh inj G]
  apply setIntegral_mono_on (hb.mono_set (show S i ⊆ D from inter_subset_left))
    ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (meas i) dh inj G).mp
      (int.mono_set sub)) (meas i)
  intro w hw
  dsimp only [G,φ,Function.comp_apply,smul_eq_mul]
  rw [e.left_inv (src w hw)]
  exact hbound w hw.1 a (src w hw)

theorem graphArea_lower (A : FrameMap m) {C : ℝ} (hc : 0 < C) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ d : (Fin m → ℝ) →L[ℝ] ℝ, ‖d‖ ≤ C → κ ≤ graphArea A d := by
  have h : Continuous (graphArea A) := by
    unfold graphArea
    apply Continuous.sqrt
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    dsimp [Matrix.gram]
    fun_prop
  obtain ⟨d,_,hd⟩ := (isCompact_closedBall 0 C).exists_isMinOn
    (Metric.nonempty_closedBall.mpr hc.le) h.continuousOn
  exact ⟨_,graphArea_pos A d,fun d' h' => hd (by simpa using h')⟩

theorem slice_bound (x₀ : Ambient M.dim) {F : ℝ → M → Ambient M.dim}
    (h : closedMCF I F) {s R : ℝ} (hs : s < 0) (hr : 0 < R)
    (ht : time t₀ R s ∈ I) {A : FrameMap M.dim} {a : Ambient M.dim}
    {D : Set (Model M)} (ho : IsOpen D) (hfin : volume D ≠ ⊤)
    {p : Model M → M} {u : Model M → ℝ}
    (hp : ∀ w ∈ D, MDifferentiableAt 𝓘(ℝ, Model M) M.model p w)
    (hu : ∀ w ∈ D, DifferentiableAt ℝ u w)
    (he : ∀ w ∈ D, blowup F x₀ t₀ R s (p w) = a + A (w,u w))
    {κ δ η : ℝ} (hk : 0 < κ) (hd : 0 < δ) (hn : 0 < η)
    (hb : ∀ w ∈ D, κ ≤ graphArea A (fderiv ℝ u w) ∧
      η < huiskenKernel 0 0 s (a + A (w,u w)) ∧
      δ < ‖Huisken.defect (F (time t₀ R s)) x₀ (t₀ - time t₀ R s) (p w)‖ / R) :
    volume.real D * (δ ^ 2 * η * κ) ≤
      Huisken.dissipation P (F (time t₀ R s)) x₀ t₀ (time t₀ R s) / R ^ 2 := by
  have hi : InjOn p D := by
    intro w hw v hv eq
    have e := (he w hw).symm.trans (by rw [eq,he v hv])
    exact congrArg Prod.fst (A.injective (add_left_cancel e))
  have lt : time t₀ R s < t₀ := add_lt_of_neg_right _ (div_neg_of_neg_of_pos hs (by positivity))
  have nn (x : M) : 0 ≤ ‖Huisken.defect (F (time t₀ R s)) x₀ (t₀ - time t₀ R s) x‖ ^ 2 *
      huiskenKernel x₀ t₀ (time t₀ R s) (F (time t₀ R s) x) := by
    have := sub_pos.mpr lt
    unfold huiskenKernel
    dsimp only
    positivity
  rw [le_div_iff₀ (by positivity : 0 < R ^ 2),mul_assoc]
  have hb' : IntegrableOn (fun _ => δ ^ 2 * η * κ * R ^ 2) D :=
    integrableOn_const hfin
  have eb : volume.real D * (δ ^ 2 * η * κ * R ^ 2) =
      ∫ _ in D, δ ^ 2 * η * κ * R ^ 2 := by rw [setIntegral_const,smul_eq_mul]
  rw [eb]
  apply lift_integral_le P nn (dissipation_integrable P x₀ h ht) ho.measurableSet
    (fun w hw => (hp w hw).continuousAt.continuousWithinAt) hi hp hb'
  intro w hw b hwb
  have eq : ∀ᶠ v in 𝓝 w, R • F (time t₀ R s) (p v) = (a + R • x₀) + A (v,u v) := by
    filter_upwards [ho.mem_nhds hw] with v hv
    have e := he v hv
    rw [blowup,smul_sub] at e
    rw [sub_eq_iff_eq_add.mp e,add_right_comm]
  have jac := graph_area_formula (h.2.2.2.2 _ ht).1 (hp w hw) (hu w hw) hr eq hwb
  obtain ⟨ha,hk',hd'⟩ := hb w hw
  have hsq := pow_le_pow_left₀ (by positivity) ((lt_div_iff₀ hr).mp hd').le 2
  have hh := mul_le_mul (mul_le_mul hsq hk'.le hn.le (sq_nonneg _)) ha hk.le
    (mul_nonneg (sq_nonneg _) (hn.le.trans hk'.le))
  rw [← jac,← he w hw] at hh
  rw [kernel_scale x₀ hr hs]
  unfold blowup at hh
  convert hh using 1 <;> ring


theorem partition_exists (h : Closed M) (x : M) : Nonempty (ChartPartition M) := by
  classical
  have : CompactSpace M := h.1
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let U := fun a : M => (extChartAt M.model a).source
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U
    (fun a => isOpen_extChartAt_source a)
    (fun a _ => mem_iUnion.mpr ⟨a,mem_extChartAt_source a⟩)
  obtain ⟨a,ha⟩ := mem_iUnion.mp (ht (mem_univ x))
  obtain ⟨hat,_⟩ := mem_iUnion.mp ha
  obtain ⟨c,hc⟩ := t.countable_toSet.exists_eq_range ⟨a,hat⟩
  let f := U ∘ c
  refine ⟨⟨univ,fun i => c i,fun i => disjointed f i.val,
    fun i => MeasurableSet.disjointed (fun n => (isOpen_extChartAt_source (c n)
      (I := M.model)).measurableSet) i.val,
    fun i => disjointed_le f i.val,fun _ _ h => disjoint_disjointed f
      (Subtype.val_injective.ne h),?_⟩⟩
  apply eq_univ_of_forall
  intro y
  obtain ⟨b,hb⟩ := mem_iUnion.mp (ht (mem_univ y))
  obtain ⟨hbt,hy⟩ := mem_iUnion.mp hb
  obtain ⟨k,rfl⟩ := (show b ∈ range c by rw [← hc]; exact hbt)
  have hdis : y ∈ ⋃ n, disjointed f n := by
    rw [iUnion_disjointed]
    exact mem_iUnion.mpr ⟨k,hy⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hdis
  exact mem_iUnion.mpr ⟨⟨j,trivial⟩,hj⟩

theorem small_rescaled_slice (h : closedMCF I F) (hi : I ∈ 𝓝[<] t₀)
    (hr : Tendsto r atTop atTop) {a b ε : ℝ} (hab : a < b) (hb : b < 0) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∃ s ∈ Ioo a b, I ∈ 𝓝 (time t₀ (r j) s) ∧
      Huisken.dissipation P (F (time t₀ (r j) s)) x₀ t₀ (time t₀ (r j) s) / r j ^ 2 < ε := by
  filter_upwards [small_dissipation P x₀ h hi hr hab hb he,
    (time_tendsto hr (hab.trans hb)).eventually hi, (time_tendsto hr hb).eventually hi,
    hr.eventually (eventually_gt_atTop 0)] with j hj ha hb' hrj
  obtain ⟨t,⟨ht,ht'⟩,_,hε⟩ := hj
  have hsq := sq_pos_of_pos hrj
  let s := (t - t₀) * r j ^ 2
  have eq : time t₀ (r j) s = t := by unfold time s; field_simp; ring
  have h1 : a < s := (div_lt_iff₀ hsq).mp (lt_sub_iff_add_lt'.mpr ht)
  have h2 : s < b := (lt_div_iff₀ hsq).mp (sub_lt_iff_lt_add'.mpr ht')
  refine ⟨s,⟨h1,h2⟩,?_⟩
  rw [eq]
  exact ⟨mem_of_superset (Icc_mem_nhds ht ht') (h.2.1.out ha hb'),hε⟩


/-- Smooth convergence and the closed flow identity force the pointwise
shrinker equation once the local MCF equation is passed to the limit. -/
theorem shrinker (h : closedMCF I F) (hi : I ∈ 𝓝[<] t₀) (hr : Tendsto r atTop atTop)
    (hc : smoothLocalImmersionConvergence (fun j => {s | time t₀ (r j) s ∈ I})
      (fun j => blowup F x₀ t₀ (r j)) N q)
    (hn : smoothMCF (Iio 0) N) (s : ℝ) (hs : s < 0) (x : L) :
    Huisken.defect (N s) 0 |s| x = 0 := by
  have dim := (h.2.2.2.2 _ (Filter.nonempty_of_mem hi).choose_spec).1.1
  subst m
  by_contra hd
  obtain ⟨A,W,δ,η,C,oW,mW,tW,hδ,hη,hC,patch⟩ := persistent_patch x₀ h.2 hr hc hn hs hd
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (oW.mem_nhds mW)
  obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hU (gt_mem_nhds hs))
  obtain ⟨d,hd',hball⟩ := Metric.mem_nhds_iff.mp hV
  let D := Metric.ball (0 : Model M) d
  have pos : 0 < volume.real D := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume _ hd').ne' measure_ball_lt_top.ne
  let E := (0 : Model M →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Model M))
  obtain ⟨κ,hκ,area⟩ := graphArea_lower A (by positivity : 0 < C * ‖E‖ + 1)
  have target := mul_pos pos (mul_pos (mul_pos (sq_pos_of_pos hδ) hη) hκ)
  obtain ⟨_,p,_,_⟩ := patch.exists
  obtain ⟨P⟩ := partition_exists h.1 (p (s,0))
  let b' := (s + b) / 2
  have mb : b' ∈ Ioo a b := by unfold b'; constructor <;> linarith
  obtain ⟨j,⟨l,u,hl,hu,e⟩,hrj,t,ht,hI,small⟩ := (patch.and
    ((hr.eventually (eventually_gt_atTop 0)).and
      (small_rescaled_slice P x₀ h hi hr mb.1 (hab mb).2 target))).exists
  have sub (w) (hw : w ∈ D) : (t,w) ∈ W :=
    hUV ⟨(hab ⟨ht.1, ht.2.trans mb.2⟩).1,hball hw⟩
  let B := fun w : Model M => (t,w)
  have db (w) : HasFDerivAt B E w :=
    (hasFDerivAt_const t w).prodMk (hasFDerivAt_id w)
  have du (w) (hw : w ∈ D) := (hu.contDiffAt (oW.mem_nhds (sub w hw))).differentiableAt
    (by simp)
  apply small.not_ge
  refine slice_bound P x₀ h (ht.2.trans (hab mb).2) hrj (mem_of_mem_nhds hI)
    (p := l ∘ B) (u := u ∘ B) (a := N s x) (A := A)
    Metric.isOpen_ball measure_ball_lt_top.ne ?_ ?_ ?_ hκ hδ hη ?_
  · intro w hw
    exact (((hl _ (sub w hw)).contMDiffAt (oW.mem_nhds (sub w hw))).mdifferentiableAt
      (by simp)).comp w (mdifferentiableAt_iff_differentiableAt.mpr (db w).differentiableAt)
  · exact fun w hw => (du w hw).comp w (db w).differentiableAt
  · exact fun w hw => (e _ (sub w hw)).2.1
  · intro w hw
    obtain ⟨bound,_,kernel,lower⟩ := e _ (sub w hw)
    refine ⟨area _ ?_,kernel,lower hI⟩
    rw [((du w hw).hasFDerivAt.comp w (db w)).fderiv]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right bound.le (norm_nonneg _))).trans (le_add_of_nonneg_right zero_le_one)

open private firstRep formRep chartPair invSmooth center gramPos
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
open Matrix

section Trace
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def metricTrace (G H : Matrix ι ι ℝ) := ∑ i, ∑ j, G⁻¹ i j * H i j

lemma metricTrace_eq (G H : Matrix ι ι ℝ) :
    metricTrace G H = (G⁻¹ * Hᵀ).trace := by
  simp [metricTrace, Matrix.trace,Matrix.mul_apply]

lemma trace_congruence (G H B : Matrix ι ι ℝ) (h : IsUnit B.det) :
    metricTrace (Bᵀ * G * B) (Bᵀ * H * B) = metricTrace G H := by
  have ht : IsUnit Bᵀ.det := by rwa [det_transpose]
  rw [metricTrace_eq, metricTrace_eq, transpose_mul, transpose_mul, transpose_transpose,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Bᵀ)⁻¹ Bᵀ, Matrix.nonsing_inv_mul _ ht, Matrix.one_mul,
    Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h,
    Matrix.mul_one]

lemma metricTrace_smul (G H : Matrix ι ι ℝ) (c : ℝ) :
    metricTrace G (c • H) = c * metricTrace G H := by
  simp only [metricTrace,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm c]
end Trace

section ChartTrace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι]

lemma paired_gram_change (B : Module.Basis ι ℝ E) (v : ι → E)
    (T : E →L[ℝ] E →L[ℝ] Ambient m) (n : Ambient m) :
    Matrix.of (fun i j => ⟪T (v i) (v j), n⟫_ℝ) =
    (B.toMatrix v)ᵀ * Matrix.of (fun i j => ⟪T (B i) (B j),n⟫_ℝ) * B.toMatrix v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  conv_lhs => rw [← B.sum_toMatrix_smul_self v i, ← B.sum_toMatrix_smul_self v j]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    sum_inner,real_inner_smul_left,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma first_gram_change (B : Module.Basis ι ℝ E) (v : ι → E)
    (T : E →L[ℝ] Ambient m) :
    Matrix.of (fun i j => ⟪T (v i), T (v j)⟫_ℝ) =
    (B.toMatrix v)ᵀ * Matrix.of (fun i j => ⟪T (B i),T (B j)⟫_ℝ) * B.toMatrix v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  conv_lhs => rw [← B.sum_toMatrix_smul_self v i, ← B.sum_toMatrix_smul_self v j]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring
end ChartTrace

section Second
variable {E D V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V] [NormedSpace ℝ V]

def hess (f : E → V) (z : E) := fderiv ℝ (fderiv ℝ f) z

lemma hess_comp {f : D → V} {q : E → D} {w : E}
    (hf : ContDiffAt ℝ 2 f (q w)) (hq : ContDiffAt ℝ 2 q w) (i j : E) :
    hess (f ∘ q) w i j =
    fderiv ℝ f (q w) (hess q w i j) + hess f (q w) (fderiv ℝ q w i) (fderiv ℝ q w j) := by
  have dh := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have dq := (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have d := (dh.hasFDerivAt.comp w (hq.differentiableAt (by simp)).hasFDerivAt).clm_comp
    dq.hasFDerivAt
  have eq : fderiv ℝ (f ∘ q) =ᶠ[𝓝 w] fun y =>
      (fderiv ℝ f (q y)).comp (fderiv ℝ q y) := by
    filter_upwards [hq.eventually (by simp), hq.continuousAt.eventually (hf.eventually (by simp))]
      with y hy hfy
    exact fderiv_comp y (hfy.differentiableAt (by simp)) (hy.differentiableAt (by simp))
  unfold hess
  erw [eq.fderiv_eq,d.fderiv]
  rfl
end Second

def graphTrace (A : FrameMap m) (u : Space m → ℝ) (w : Space m) :=
  metricTrace (graphGram A (fderiv ℝ u w))
    (Matrix.of fun i j => hess u w (std m i) (std m j))

lemma graphGram_det_pos (A : FrameMap m) (d : Space m →L[ℝ] ℝ) :
    0 < (graphGram A d).det := by
  exact Real.sqrt_pos.mp (graphArea_pos A d)

section Spatial
variable {R : ℝ} {y : Ambient m} {A : FrameMap m}
    {g : Space m → Ambient m} {u : Space m → ℝ} {w : Space m}

lemma graph_first (dg : DifferentiableAt ℝ g w) (du : DifferentiableAt ℝ u w)
    (e : ∀ᶠ b in 𝓝 w, R • g b = y + A (b,u b)) (j : Space m) :
    R • fderiv ℝ g w j = A (j,fderiv ℝ u w j) := by
  have d := (A.toContinuousLinearMap.hasFDerivAt.comp w
    ((hasFDerivAt_id w).prodMk du.hasFDerivAt)).const_add y
  have de := (dg.hasFDerivAt.const_smul R).unique
    (d.congr_of_eventuallyEq (show R • g =ᶠ[𝓝 w] _ from e))
  exact DFunLike.congr_fun de j

lemma graph_second (dg : ContDiffAt ℝ 2 g w) (du : ContDiffAt ℝ 2 u w)
    (e : ∀ᶠ b in 𝓝 w, R • g b = y + A (b,u b)) (i j : Space m) :
    R • hess g w i j = hess u w i j • A (0,1) := by
  have a := ((dg.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) j w)
  have b := ((du.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) j w)
  have d := A.toContinuousLinearMap.hasFDerivAt.comp w
    ((hasFDerivAt_const j w).prodMk b)
  have ee : R • (fun z => fderiv ℝ g z j) =ᶠ[𝓝 w]
      A.toContinuousLinearMap ∘ (fun z => (j,fderiv ℝ u z j)) := by
    filter_upwards [dg.eventually (by simp),du.eventually (by simp),eventually_eventually_nhds.mpr e]
      with z hz hu he
    exact graph_first (hz.differentiableAt (by simp)) (hu.differentiableAt (by simp)) he j
  have eq := DFunLike.congr_fun ((a.const_smul R).unique (d.congr_of_eventuallyEq ee)) i
  simp only [ContinuousLinearMap.comp_zero,zero_add] at eq
  rw [← map_smul A,show hess u w i j • ((0,1) : Space m × ℝ) = (0,hess u w i j) by simp]
  exact eq

lemma graph_jets {f : Space m → Ambient m} {q : Space m → Space m}
    (hf : ContDiffAt ℝ 2 f (q w)) (hq : ContDiffAt ℝ 2 q w)
    (hu : ContDiffAt ℝ 2 u w)
    (e : ∀ᶠ b in 𝓝 w, R • f (q b) = y + A (b,u b))
    {n : Ambient m} (hn : ∀ v, ⟪fderiv ℝ f (q w) v,n⟫_ℝ = 0) :
    let v := fun i => R • fderiv ℝ q w (std m i)
    (∀ i, fderiv ℝ f (q w) (v i) = A (std m i,fderiv ℝ u w (std m i))) ∧
    (∀ i j, ⟪hess f (q w) (v i) (v j), n⟫_ℝ =
      (R * ⟪A (0,1),n⟫_ℝ) * hess u w (std m i) (std m j)) := by
  intro v
  have d := hf.comp w hq
  constructor
  · intro i
    have eg := graph_first (d.differentiableAt (by simp)) (hu.differentiableAt (by simp)) e (std m i)
    rw [fderiv_comp w (hf.differentiableAt (by simp)) (hq.differentiableAt (by simp))] at eg
    rw [← eg]
    exact map_smul _ _ _
  · intro i j
    have eg := congrArg (fun b => ⟪b,n⟫_ℝ) (graph_second d hu e (std m i) (std m j))
    rw [hess_comp hf hq,real_inner_smul_left,inner_add_left,hn,zero_add,
      real_inner_smul_left] at eg
    simp only [v,map_smul,_root_.smul_apply,real_inner_smul_left]
    rw [eg]
    ring
end Spatial

def coordTrace (f : Space m → Ambient m) (z : Space m) (n : Ambient m) :=
  metricTrace (Matrix.of fun i j => ⟪fderiv ℝ f z (std m i), fderiv ℝ f z (std m j)⟫_ℝ)
    (Matrix.of fun i j => ⟪hess f z (std m i) (std m j),n⟫_ℝ)

theorem trace_graph {R : ℝ} {y : Ambient m} {A : FrameMap m}
    {f : Space m → Ambient m} {q : Space m → Space m} {u : Space m → ℝ} {w : Space m}
    (hf : ContDiffAt ℝ 2 f (q w)) (hq : ContDiffAt ℝ 2 q w)
    (hu : ContDiffAt ℝ 2 u w)
    (e : ∀ᶠ b in 𝓝 w, R • f (q b) = y + A (b,u b))
    {n : Ambient m} (hn : ∀ v, ⟪fderiv ℝ f (q w) v,n⟫_ℝ = 0) :
    coordTrace f (q w) n = (R * ⟪A (0,1),n⟫_ℝ) * graphTrace A u w := by
  let v := fun i => R • fderiv ℝ q w (std m i)
  obtain ⟨d₁,d₂⟩ := graph_jets hf hq hu e hn
  have g := first_gram_change (std m) v (fderiv ℝ f (q w))
  have a := paired_gram_change (std m) v (hess f (q w)) n
  have eqg : graphGram A (fderiv ℝ u w) =
      (std m |>.toMatrix v)ᵀ * Matrix.of (fun i j =>
        ⟪fderiv ℝ f (q w) (std m i), fderiv ℝ f (q w) (std m j)⟫_ℝ) * (std m).toMatrix v := by
    rw [← g]
    ext i j
    simp only [graphGram,Matrix.of_apply,v,d₁]
  have hb := (graphGram_det_pos A (fderiv ℝ u w)).ne'
  rw [eqg, Matrix.det_mul] at hb
  have inv := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hb)
  unfold graphTrace coordTrace
  rw [← metricTrace_smul,eqg,← trace_congruence _ _ _ inv, ← a]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,v,d₂]

theorem scalarMean_graph {R : ℝ} {y : Ambient m} {A : FrameMap m}
    {f : M → Ambient m} {p : Space m → M} {u : Space m → ℝ} {w : Space m}
    (hf : hypersurface f)
    (hp : ContMDiffAt 𝓘(ℝ, Space m) M.model ∞ p w)
    (hu : ContDiffAt ℝ 2 u w)
    (he : ∀ᶠ b in 𝓝 w, R • f (p b) = y + A (b,u b))
    {n : Ambient m} (hn : unitNormal f (p w) n) :
    scalarMean f (p w) n = (R * ⟪A (0,1),n⟫_ℝ) * graphTrace A u w := by
  have hdim := hf.1
  subst m
  let x := p w
  let e := extChartAt M.model x
  let q := e ∘ p
  let g := f ∘ e.symm
  have hx : p w ∈ e.source := mem_extChartAt_source _
  have ce : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ e (p w) :=
    contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using hx)
  have hq : ContDiffAt ℝ 2 q w :=
    (contMDiffAt_iff_contDiffAt.mp (ce.comp w hp)).of_le (by simp)
  have hInv := invSmooth hf.2.1 x
  have hg : ContDiffAt ℝ 2 g (q w) :=
    (contMDiffAt_iff_contDiffAt.mp ((hf.2.2.1 _).comp _ hInv)).of_le (by simp)
  have hpair (v) : ⟪fderiv ℝ g (q w) v,n⟫_ℝ = 0 := by
    apply chartPair hf (hInv.mdifferentiableAt (by simp)) _ v
    rw [center x]
    exact hn.2
  have hge : ∀ᶠ b in 𝓝 w, R • g (q b) = y + A (b,u b) := by
    filter_upwards [he,hp.continuousAt ((isOpen_extChartAt_source x).mem_nhds hx)] with b hb he'
    change R • f (e.symm (e (p b))) = _
    rw [e.left_inv he',hb]
  refine Eq.trans ?_ (trace_graph hg hq hu hge hpair)
  have comp (i) : components x x (basis x i) = std M.dim i := by
    unfold components
    rw [mfderiv_extChartAt_self]
    rfl
  have hG : inducedGram f x (basis x) =
      Matrix.of (fun i j => ⟪fderiv ℝ g (q w) (std M.dim i),
        fderiv ℝ g (q w) (std M.dim j)⟫_ℝ) := by
    ext i j
    simp only [inducedGram,Matrix.of_apply]
    rw [firstRep (x := x) hx (hg.differentiableAt (by simp)),
      firstRep (x := x) hx (hg.differentiableAt (by simp)), comp,comp]
    rfl
  change scalarMean f x n = _
  unfold scalarMean coordTrace metricTrace
  dsimp only
  rw [hG]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [formRep (x := x) hg,comp,comp]
  rfl

def GraphHeat (A : FrameMap m) (u : Base m → ℝ) (z : Base m) : Prop :=
  fderiv ℝ u z (1,0) = graphTrace A (u ∘ fixedTime z.1) z.2

section Heat
variable {p : Base m → M} {z : Base m} {u : Base m → ℝ} {A : FrameMap m}
    {a : Ambient m} {R : ℝ}

lemma graph_speed {G : ℝ → M → Ambient m} {n : Ambient m}
    (hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Ambient m)
      (Function.uncurry G) (z.1,p z))
    (hp : MDifferentiableAt 𝓘(ℝ, Base m) M.model p z)
    (hu : DifferentiableAt ℝ u z)
    (he : ∀ᶠ w in 𝓝 z, G w.1 (p w) = a + A (w.2,u w))
    (hn : unitNormal (G z.1) (p z) n) :
    ⟪deriv (fun t => G t (p z)) z.1,n⟫_ℝ = ⟪A (0,1),n⟫_ℝ * fderiv ℝ u z (1,0) := by
  have e := congrArg (fun v => ⟪v,n⟫_ℝ) (graph_velocity (N := G) hd hp hu he 0)
  have eq : A (0,fderiv ℝ u z (1,0)) = fderiv ℝ u z (1,0) • A (0,1) := by
    rw [← map_smul A]; simp
  simp only [eq,real_inner_smul_left,inner_add_left,hn.2,add_zero] at e
  exact e.symm.trans (mul_comm _ _)

lemma slice_mean {f : M → Ambient m} {n : Ambient m}
    (hf : hypersurface f) (hp : ContMDiffAt 𝓘(ℝ, Base m) M.model ∞ p z)
    (hu : ContDiffAt ℝ ∞ u z)
    (he : ∀ᶠ b in 𝓝 z.2, R • f (p (z.1,b)) = a + A (b,u (z.1,b)))
    (hn : unitNormal f (p z) n) :
    scalarMean f (p z) n = (R * ⟪A (0,1),n⟫_ℝ) * graphTrace A (u ∘ fixedTime z.1) z.2 := by
  have c := fixedTime_smooth z.1 z.2
  exact scalarMean_graph (p := p ∘ fixedTime z.1) (u := u ∘ fixedTime z.1) (w := z.2)
    hf (hp.comp z.2 (contMDiffAt_iff_contDiffAt.mpr c))
    ((hu.comp z.2 c).of_le (by simp)) he hn

lemma scaled_heat (h : smoothMCF I F) (hr : 0 < R) (ht : I ∈ 𝓝 (time t₀ R z.1))
    (hp : ContMDiffAt 𝓘(ℝ, Base m) M.model ∞ p z)
    (hu : ContDiffAt ℝ ∞ u z)
    (he : ∀ᶠ w in 𝓝 z, blowup F x₀ t₀ R w.1 (p w) = a + A (w.2,u w)) :
    GraphHeat A u z := by
  let t := time t₀ R z.1
  let n := Huisken.normal (F t) (p z)
  have hm : t ∈ I := mem_of_mem_nhds ht
  have hf := (h.2.2.2 t hm).1
  have hn : unitNormal (F t) (p z) n := Huisken.normal_unit hf _
  have es : ∀ᶠ b in 𝓝 z.2, R • F t (p (z.1,b)) = (a + R • x₀) + A (b,u (z.1,b)) := by
    filter_upwards [(fixedTime_smooth z.1 z.2).continuousAt.eventually he] with b hb
    change R • (F t (p (z.1,b)) - x₀) = a + A (b,u (z.1,b)) at hb
    rw [smul_sub] at hb
    rw [sub_eq_iff_eq_add.mp hb, add_right_comm]
  have e := ((h.2.2.2 t hm).2 (p z) n hn).trans (slice_mean (z := z) hf hp hu es hn)
  have dg := blowup_smooth_at x₀ h ht (p z)
  have ng := blowup_normal x₀ h ht (p z)
  have hdp := hp.mdifferentiableAt (by simp)
  have hdu := hu.differentiableAt (by simp)
  have speed := graph_speed (G := blowup F x₀ t₀ R) dg hdp hdu he ng
  have nv : ⟪A (0,1),n⟫_ℝ ≠ 0 := by
    have nv' := graph_normal (N := blowup F x₀ t₀ R) dg hdp hdu he ng
    exact right_ne_zero_of_mul (nv'.trans_ne one_ne_zero)
  have d := (Huisken.velocity_deriv h hm (p z)).hasDerivAt ht
  have da := ((d.scomp z.1 (time_derivative (t₀ := t₀) z.1 R)).sub_const x₀).const_smul R
  erw [da.deriv] at speed
  rw [smul_smul,show R * (1 / R ^ 2) = R⁻¹ by field_simp,real_inner_smul_left,
    Huisken.velocity,e, ← mul_assoc,← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul] at speed
  exact mul_left_cancel₀ nv speed.symm
end Heat
section Pass
variable {A : FrameMap m} {z : Base m} {u : Base m → ℝ}

lemma graphHeat_equiv (hu : ContDiffAt ℝ ∞ u z) :
    GraphHeat A u z ↔ fderiv ℝ u z (1,0) =
      metricTrace
        (Matrix.gram ℝ (fun i => A (std m i,fderiv ℝ u z (0,std m i))))
        (Matrix.of (fun i j => hess u z (0,std m i) (0,std m j))) := by
  have c := fixedTime_smooth z.1 z.2
  have d := fderiv_comp z.2 (hu.differentiableAt (by simp))
    (c.differentiableAt (by simp))
  have zero : hess (fixedTime z.1) z.2 = 0 := by
    unfold hess
    rw [show fderiv ℝ (fixedTime (m := m) z.1) =
      fun _ => (0 : Space m →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Space m)) from
      funext (fixedTime_deriv z.1),fderiv_const_apply]
  have e (i j : Space m) : hess (u ∘ fixedTime z.1) z.2 i j = hess u z (0,i) (0,j) := by
    rw [hess_comp (hu.of_le (by simp)) (c.of_le (by simp)), zero, fixedTime_deriv]
    simp
    <;> rfl
  unfold GraphHeat graphTrace
  simp_rw [e,d,fixedTime_deriv]
  rfl

lemma heat_limit {v : ℕ → Base m → ℝ}
    (hu : ContDiffAt ℝ ∞ u z)
    (hl : ∀ k, Tendsto (fun j => iteratedFDeriv ℝ k (v j) z) atTop
      (𝓝 (iteratedFDeriv ℝ k u z)))
    (hv : ∀ᶠ j in atTop, ContDiffAt ℝ ∞ (v j) z ∧ GraphHeat A (v j) z) :
    GraphHeat A u z := by
  have d (b : Base m) : Tendsto (fun j => fderiv ℝ (v j) z b) atTop
      (𝓝 (fderiv ℝ u z b)) := by
    simpa only [iteratedFDeriv_one_apply] using (hl 1).eval_const (fun _ => b)
  have dd (a b : Base m) : Tendsto (fun j => hess (v j) z a b) atTop
      (𝓝 (hess u z a b)) := by
    simpa [iteratedFDeriv_two_apply,hess] using (hl 2).eval_const ![a,b]
  let X := fun (f : Base m → ℝ) (i : Fin m) => A (std m i,fderiv ℝ f z (0,std m i))
  let G := fun f => Matrix.gram ℝ (X f)
  let H := fun (f : Base m → ℝ) => Matrix.of fun i j => hess f z (0,std m i) (0,std m j)
  have dx (i : Fin m) : Tendsto (fun j => X (v j) i) atTop (𝓝 (X u i)) :=
    (A.continuous.tendsto _).comp ((tendsto_const_nhds (x := std m i)).prodMk_nhds
      (d (0,std m i)))
  have dg : Tendsto (fun j => G (v j)) atTop (𝓝 (G u)) := by
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => (dx i).inner (dx k)
  have hg : (G u).det ≠ 0 :=
    (graphGram_det_pos A ((fderiv ℝ u z).comp
      (ContinuousLinearMap.inr ℝ ℝ (Space m)))).ne'
  have di : Tendsto (fun j => (G (v j))⁻¹) atTop (𝓝 (G u)⁻¹) :=
    (continuousAt_matrix_inv (G u) (by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv by funext x; exact Ring.inverse_eq_inv x]; exact continuousAt_inv₀ hg)).tendsto.comp dg
  have tr : Tendsto (fun j => metricTrace (G (v j)) (H (v j))) atTop
      (𝓝 (metricTrace (G u) (H u))) := by
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro k _
    exact ((continuous_id.matrix_elem i k).continuousAt.tendsto.comp di).mul
      (dd (0,std m i) (0,std m k))
  apply (graphHeat_equiv hu).mpr
  apply tendsto_nhds_unique (d (1,0))
  apply tr.congr'
  filter_upwards [hv] with j hj
  exact ((graphHeat_equiv hj.1).mp hj.2).symm
end Pass

theorem graph_mcf {p : Base m → L} {z : Base m} {u : Base m → ℝ} {A : FrameMap m}
    {a : Ambient m} (hn : smoothProper N) (hs : z.1 < 0)
    (hp : ContMDiffAt 𝓘(ℝ, Base m) L.model ∞ p z)
    (hu : ContDiffAt ℝ ∞ u z)
    (he : ∀ᶠ w in 𝓝 z, N w.1 (p w) = a + A (w.2,u w))
    (heat : GraphHeat A u z) {n : Ambient m} (hn' : unitNormal (N z.1) (p z) n) :
    ⟪derivWithin (fun t => N t (p z)) (Iio 0) z.1,n⟫_ℝ = scalarMean (N z.1) (p z) n := by
  have hd := ((hn.2.1 (z.1,p z) ⟨hs,trivial⟩).contMDiffAt
    ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hs,trivial⟩)).mdifferentiableAt (by simp)
  have es : ∀ᶠ b in 𝓝 z.2, (1 : ℝ) • N z.1 (p (z.1,b)) = a + A (b,u (z.1,b)) := by
    simp only [one_smul]
    exact (fixedTime_smooth z.1 z.2).continuousAt.eventually he
  rw [derivWithin_of_mem_nhds (isOpen_Iio.mem_nhds hs),
    graph_speed (G := N) hd (hp.mdifferentiableAt (by simp)) (hu.differentiableAt (by simp)) he hn',
    slice_mean (z := z) (hn.2.2 z.1 hs).1 hp hu es hn', one_mul]
  exact congrArg _ heat

theorem limit_mcf (h : smoothMCF I F) (hi : I ∈ 𝓝[<] t₀)
    (hr : Tendsto r atTop atTop) (hn : smoothProper N)
    (hc : smoothLocalImmersionConvergence (fun j => {s | time t₀ (r j) s ∈ I})
      (fun j => blowup F x₀ t₀ (r j)) N q) :
    smoothMCF (Iio 0) N := by
  refine ⟨ordConnected_Iio, ⟨-2,by norm_num,-1,by norm_num,by norm_num⟩,hn.2.1,?_⟩
  intro s hs
  refine ⟨(hn.2.2 s hs).1,?_⟩
  intro x ν hν
  obtain ⟨n,A,U,V,u,v,_,ho,hz,_,_,h0,⟨p,hp,he⟩,hv,hl⟩ :=
    (hc.2.2 s hs (N s x)).1 ⟨x,rfl⟩
  have az : A (0,0) = 0 := A.map_zero
  obtain ⟨i,hi'⟩ := (he (s,0) hz).2.2 x 0 h0 (by simp [az])
  let k : Fin n × Fin q := (i,⟨0,hc.1⟩)
  have hu := (hp i).2.contDiffAt (ho.mem_nhds hz)
  have heat : GraphHeat A (u i) (s,0) := by
    apply heat_limit (v := fun j => v j k) hu (fun d => (hl k d).tendsto_at hz)
    obtain ⟨a,ha,ha'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hi
    have tm := time_tendsto (t₀ := t₀) hr (s := s) hs
    filter_upwards [hv,hr.eventually (eventually_gt_atTop 0),
      tm.eventually (Ioo_mem_nhdsLT ha)] with j hj hrj hj'
    obtain ⟨l,hsmooth,heq⟩ := hj
    have ht := mem_of_superset (isOpen_Ioo.mem_nhds hj') ha'
    have hvj := (hsmooth k).2.contDiffAt (ho.mem_nhds hz)
    refine ⟨hvj,scaled_heat x₀ (p := l k) (a := N s x) h hrj ht
      (((hsmooth k).1 _ hz).contMDiffAt (ho.mem_nhds hz)) hvj ?_⟩
    filter_upwards [ho.mem_nhds hz] with w hw
    exact ((heq w hw).2.1 k).2
  rw [← hi'] at hν ⊢
  refine graph_mcf (a := N s x) (p := p i) (z := (s,0)) hn hs
    (((hp i).1 _ hz).contMDiffAt (ho.mem_nhds hz)) hu ?_ heat hν
  filter_upwards [ho.mem_nhds hz] with w hw
  exact ((he w hw).2.1 i).2

theorem smooth_tangent_shrinker (h : closedMCF I F) (hi : I ∈ 𝓝[<] t₀)
    (hr : Tendsto r atTop atTop) (hn : smoothProper N)
    (hc : smoothLocalImmersionConvergence (fun j => {s | time t₀ (r j) s ∈ I})
      (fun j => blowup F x₀ t₀ (r j)) N q) :
    smoothMCF (Iio 0) N ∧
    (∀ s < 0, ∀ x, Huisken.defect (N s) 0 |s| x = 0) ∧
    (∀ s < 0, range (N s) = (fun y => Real.sqrt |s| • y) '' range (N (-1))) := by
  have law := limit_mcf x₀ h.2 hi hr hn hc
  have eq := shrinker x₀ h hi hr hc law
  exact ⟨law,eq,fun _ hs => homothety hc law eq hs⟩

/-- A plane covered once gives a truncated Gaussian mass at most 1 in the limit.
The tail hypothesis enters only when comparing this with the original density. -/
theorem exclude_plane (h : closedMCF I F) (hi : I ∈ 𝓝[<] t₀)
    (hr : Tendsto r atTop atTop) (hn : smoothProper N)
    (hc : smoothLocalImmersionConvergence (fun j => {s | time t₀ (r j) s ∈ I})
      (fun j => blowup F x₀ t₀ (r j)) N 1)
    {θ : ℝ} (tails : uniformTails P (fun j => blowup F x₀ t₀ (r j)))
    (hd : hasGaussianDensity P I F x₀ t₀ θ) (hθ : 1 < θ) :
    ¬ singlePlane (N (-1)) := by
  intro plane
  have dim := (h.2.2.2.2 _ (Filter.nonempty_of_mem hi).choose_spec).1.1
  subst m
  have hf : ∀ᶠ j in atTop, hypersurface (blowup F x₀ t₀ (r j) (-1)) := by
    have ht := time_tendsto (t₀ := t₀) hr (s := -1) (by norm_num)
    filter_upwards [ht.eventually hi,hr.eventually (eventually_gt_atTop 0)] with j hj hj'
    exact hypersurface_scale x₀ (h.2.2.2.2 _ hj).1 hj'
  apply hθ.not_ge
  apply density_le_one P x₀ h hi hr hd tails
  intro R hR ε hε
  have hhalf := half_pos hε
  filter_upwards [hf, PlaneProjection.eventual_projection hn hc plane hf R hR _ hhalf]
    with j hj hproj
  obtain ⟨T, short, inj, jac⟩ := hproj
  exact (ProjectedMass.mass_bound h.1 P (blowup F x₀ t₀ (r j)) R _ T hj hR hhalf
    short inj jac).trans_lt (by linarith)

end IndexGeometry.GEO12.TangentFlow

namespace IndexGeometry.GEO12

/-- D04.07. Smooth tangent flows and the shrinker equation. -/
theorem smoothTangentFlow : Specs.IndexGeometry.GEO12.smoothTangentFlow := by
  intro M L m q I F N x₀ t₀ r h hi hr hn hc
  obtain ⟨law,defect,scale⟩ := TangentFlow.smooth_tangent_shrinker x₀ h hi hr hn hc
  refine ⟨law,defect,scale,?_⟩
  intro hq P θ tails hd hθ
  subst q
  exact TangentFlow.exclude_plane P x₀ h hi hr hn hc tails hd hθ

end IndexGeometry.GEO12
