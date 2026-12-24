import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.SimpleIndex
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.RegularJordan
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Metric unitInterval
open scoped Topology

namespace YeChenII

open SimpleIndexSpec
open P202Specs.PlanarRegionTopology (ParameterCircle Plane)
open P202.PlanarRegionComponents (two_sides_of_components planarPart_connected)
open D13Unified.Ch21.IndexProperties (index index_zero_outside_ball)
open D13Unified.Ch21.IndexJump (index_constant_on_preconnected local_index_difference_limit
  index_eq_of_scaled_displacement)

open private toIndexLoop index_eq_winding crossing_of_positive_derivative
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.RegularJordan

/-- Winding is constant on preconnected sets disjoint from the trace. -/
theorem windingNumber_eq_on_preconnected (γ : WindingSpec.Loop ℂ) (U : Set ℂ)
    (hU : IsPreconnected U) (havoids : ∀ a ∈ U, WindingSpec.Avoids γ a)
    {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) :
    WindingSpec.windingNumber γ a (havoids a ha) =
      WindingSpec.windingNumber γ b (havoids b hb) := by
  rw [← index_eq_winding, ← index_eq_winding]
  exact index_constant_on_preconnected (toIndexLoop γ) U hU
    (fun x hx ⟨t, ht⟩ => havoids x hx t ht) a ha b hb

private def circleParametrization (γ : WindingSpec.Loop ℂ) : C(ParameterCircle, ℂ) := by
  let f := IccExtend (zero_le_one : (0 : ℝ) ≤ 1) γ.val
  have h : f 0 = f 1 := by
    simpa [f, IccExtend_left, IccExtend_right] using γ.property.symm
  exact ⟨AddCircle.liftIco 1 0 f, AddCircle.liftIco_zero_continuous h
    γ.val.continuous.Icc_extend'.continuousOn⟩

private theorem circleParametrization_coe (γ : WindingSpec.Loop ℂ) (t : I) :
    circleParametrization γ ((t : ℝ) : ParameterCircle) = γ.val t := by
  rcases t.property.2.lt_or_eq with ht | ht
  · change AddCircle.liftIco 1 0 (IccExtend zero_le_one γ.val) _ = _
    rw [AddCircle.liftIco_zero_coe_apply ⟨t.property.1, ht⟩, IccExtend_val]
  · have ht' : t = 1 := Subtype.ext ht
    subst t
    change circleParametrization γ ((1 : ℝ) : ParameterCircle) = γ.val 1
    rw [AddCircle.coe_period, ← AddCircle.coe_zero, γ.property]
    change AddCircle.liftIco 1 0 (IccExtend zero_le_one γ.val) _ = _
    rw [AddCircle.liftIco_zero_coe_apply (by norm_num : (0 : ℝ) ∈ Ico 0 1), IccExtend_left]
    rfl

private theorem circleParametrization_injective (γ : WindingSpec.Loop ℂ) (hγ : IsJordanLoop γ) :
    Function.Injective (circleParametrization γ) := by
  intro x y hxy
  obtain ⟨s, hs, rfl⟩ := (AddCircle.coe_image_Icc_eq (p := (1 : ℝ)) (a := 0)).superset
    (show x ∈ (univ : Set ParameterCircle) from mem_univ _)
  obtain ⟨t, ht, rfl⟩ := (AddCircle.coe_image_Icc_eq (p := (1 : ℝ)) (a := 0)).superset
    (show y ∈ (univ : Set ParameterCircle) from mem_univ _)
  simp only [zero_add] at hs ht
  have h : γ.val ⟨s, hs⟩ = γ.val ⟨t, ht⟩ := by
    simpa only [← circleParametrization_coe γ ⟨s, hs⟩, ← circleParametrization_coe γ ⟨t, ht⟩]
      using hxy
  rcases hγ ⟨s, hs⟩ ⟨t, ht⟩ h with he | ⟨he, he'⟩ | ⟨he, he'⟩
  · have heq : s = t := congrArg Subtype.val he
    rw [heq]
  · rw [show s = 0 from congrArg Subtype.val he, show t = 1 from congrArg Subtype.val he']
    rw [AddCircle.coe_period, AddCircle.coe_zero]
  · rw [show s = 1 from congrArg Subtype.val he, show t = 0 from congrArg Subtype.val he']
    rw [AddCircle.coe_period, AddCircle.coe_zero]

private theorem circleParametrization_range (γ : WindingSpec.Loop ℂ) :
    range (circleParametrization γ) = range γ.val := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    have hx : x ∈ ((↑) : ℝ → ParameterCircle) '' Icc 0 (0 + 1) := by
      rw [AddCircle.coe_image_Icc_eq]
      trivial
    obtain ⟨t, ht, rfl⟩ := hx
    let s : I := ⟨t, by simpa using ht⟩
    exact ⟨s, (circleParametrization_coe γ s).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, circleParametrization_coe γ t⟩

/-- The two complementary sides are obtained topologically. The embedding
hypothesis here imposes no derivative or corner conditions. -/
private theorem jordan_complement (γ : WindingSpec.Loop ℂ) (hγ : IsJordanLoop γ) :
    ∃ A B : Set ℂ, IsPreconnected A ∧ IsPreconnected B ∧ A ∪ B = (range γ.val)ᶜ := by
  obtain ⟨h⟩ := P202.PlanarRegionTopology.compactificationSphere
  obtain ⟨q⟩ := P202.PlanarRegionTopology.parameterCircleSphere
  let e := jordanComplexCoordinates
  let j : ℂ → P202.Duality.NeighborhoodCohomology.Sphere 2 :=
    fun z => h (e.symm z : OnePoint Plane)
  have hj : Topology.IsEmbedding j := h.isEmbedding.comp
    (OnePoint.isOpenEmbedding_coe.isEmbedding.comp e.symm.toHomeomorph.isEmbedding)
  let f : P202.Duality.NeighborhoodCohomology.Sphere 1 →
      P202.Duality.NeighborhoodCohomology.Sphere 2 :=
    fun z => j (circleParametrization γ (q.symm z))
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hf : Topology.IsEmbedding f :=
    hj.comp (((circleParametrization γ).continuous.isClosedEmbedding
      (circleParametrization_injective γ hγ)).isEmbedding.comp q.symm.isEmbedding)
  obtain ⟨⟨E⟩, hE⟩ := P202.JordanBrouwer.separation 2 (by omega) f hf
  let := P202.JordanBrouwer.sphere_locallyConnected 2
  obtain ⟨A, B, hAo, hBo, hAc, hBc, _, hcover, _, _⟩ :=
    two_sides_of_components (P202.JordanBrouwer.sphere_range_closed hf) E hE
  have hrange : range f = j '' range γ.val := by
    rw [← circleParametrization_range γ]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨q.symm x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨q t, by simp [f]⟩
  have hc (S : Set (P202.Duality.NeighborhoodCohomology.Sphere 2))
      (ho : IsOpen S) (hs : IsConnected S) : IsPreconnected (j ⁻¹' S) :=
    (e.symm.toHomeomorph.isConnected_preimage.mpr (planarPart_connected
      (ho.preimage h.continuous) (h.isConnected_preimage.mpr hs))).isPreconnected
  refine ⟨j ⁻¹' A, j ⁻¹' B, hc A hAo hAc, hc B hBo hBc, ?_⟩
  rw [← preimage_union, hcover, preimage_compl, hrange, preimage_image_eq _ hj.injective]

/-- Horizontal crossing gives two actual nearby off-trace points whose
indices differ by one. The rest of the trace stays away by compactness. -/
private theorem exists_index_jump (α : D13Unified.Ch21.IndexProperties.Loop) (l c r : I)
    (hlc : l < c) (hcr : c < r) (hz : α c = 0)
    (hu : ∀ t : I, α t = 0 → t = c)
    (haxis : ∀ t ∈ Icc l r, (α t).re = 0 → t = c)
    (hl : (α l).re < 0) (hr : 0 < (α r).re) :
    ∃ x y : ℂ, x ∉ range α ∧ y ∉ range α ∧ index α x - index α y = 1 := by
  let K := α '' (Icc 0 l ∪ Icc r 1)
  have hK : IsCompact K := (isCompact_Icc.union isCompact_Icc).image α.map.continuous
  have hzK : (0 : ℂ) ∉ K := by
    rintro ⟨t, ht, he⟩
    have heq := hu t he
    subst t
    rcases ht with ht | ht
    · exact (not_le_of_gt hlc) ht.2
    · exact (not_le_of_gt hcr) ht.1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl 0 hzK
  let pos : ℝ → ℂ := fun s => (s : ℂ) * Complex.I
  let neg : ℝ → ℂ := fun s => -pos s
  have hpoint (s : ℝ) (hs : s ∈ Ioo 0 δ) (z : ℂ) (hzre : z.re = 0) (hzn : z ≠ 0)
      (hzd : ‖z‖ = s) : z ∉ range α := by
    rintro ⟨t, ht⟩
    have hmem : z ∈ ball (0 : ℂ) δ := by
      simpa [mem_ball, dist_zero_right, hzd] using hs.2
    by_cases h : t ∈ Icc l r
    · have ht' : t = c := haxis t h (ht ▸ hzre)
      exact hzn (ht.symm.trans (ht' ▸ hz))
    · apply hball hmem
      refine ⟨t, ?_, ht⟩
      by_cases hlt : t < l
      · exact Or.inl ⟨bot_le, hlt.le⟩
      · exact Or.inr ⟨le_of_not_ge (fun htr => h ⟨le_of_not_gt hlt, htr⟩), le_top⟩
  have hpos (s : ℝ) (hs : s ∈ Ioo 0 δ) : pos s ∉ range α := by
    apply hpoint s hs
    · simp [pos, Complex.mul_re]
    · simp [pos, hs.1.ne']
    · simp [pos, abs_of_pos hs.1]
  have hneg (s : ℝ) (hs : s ∈ Ioo 0 δ) : neg s ∉ range α := by
    apply hpoint s hs
    · simp [neg, pos, Complex.mul_re]
    · simp [neg, pos, hs.1.ne']
    · simp [neg, pos, abs_of_pos hs.1]
  have hconstant (f : ℝ → ℂ) (hf : Continuous f)
      (hav : ∀ s ∈ Ioo 0 δ, f s ∉ range α) {s t : ℝ} (hs : s ∈ Ioo 0 δ) (ht : t ∈ Ioo 0 δ) :
      index α (f s) = index α (f t) :=
    index_constant_on_preconnected α _ (isPreconnected_Ioo.image f hf.continuousOn)
      (by rintro _ ⟨u, hu', rfl⟩; exact hav u hu') _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  let s₀ := δ / 2
  have hs₀ : s₀ ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
  let k := index α (pos s₀) - index α (neg s₀)
  let period := D13Unified.Ch21.IndexProperties.period
  have hj := local_index_difference_limit α l c r hlc hcr hz hu haxis hl hr
  have hevent :
      (fun s : ℝ => (((index α (pos s) - index α (neg s) : ℤ) : ℂ) * period))
        =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => (k : ℂ) * period) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      (show ∀ᶠ s : ℝ in 𝓝 0, s < δ from Iio_mem_nhds hδ).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with s hs hsd
    have hs' : s ∈ Ioo 0 δ := ⟨hs, hsd⟩
    have hpc : Continuous pos := by dsimp [pos]; fun_prop
    have hnc : Continuous neg := hpc.neg
    rw [hconstant pos hpc hpos hs' hs₀, hconstant neg hnc hneg hs' hs₀]
  have hlim : Tendsto (fun _ : ℝ => (k : ℂ) * period) (𝓝[>] 0) (𝓝 period) :=
    hj.congr' hevent
  have he := tendsto_nhds_unique tendsto_const_nhds hlim
  have hk : (k : ℂ) = 1 := mul_right_cancel₀
    D13Unified.Ch21.IndexProperties.period_ne_zero (by simpa using he)
  exact ⟨pos s₀, neg s₀, hpos s₀ hs₀, hneg s₀ hs₀, by exact_mod_cast hk⟩

private theorem index_values_of_jump (γ : WindingSpec.Loop ℂ) (hγ : IsJordanLoop γ)
    {x y : ℂ} (hx : x ∉ range γ.val) (hy : y ∉ range γ.val)
    (hjump : index (toIndexLoop γ) x - index (toIndexLoop γ) y = 1) :
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧
      ∀ z ∉ range γ.val, index (toIndexLoop γ) z = 0 ∨ index (toIndexLoop γ) z = k := by
  let α := toIndexLoop γ
  obtain ⟨A, B, hA, hB, hAB⟩ := jordan_complement γ hγ
  have hAsub : A ⊆ (range α)ᶜ := by
    change A ⊆ (range γ.val)ᶜ
    rw [← hAB]
    exact subset_union_left
  have hBsub : B ⊆ (range α)ᶜ := by
    change B ⊆ (range γ.val)ᶜ
    rw [← hAB]
    exact subset_union_right
  have hneq : index α x ≠ index α y := by
    change index α x - index α y = 1 at hjump
    omega
  have hall : ∀ z ∉ range γ.val, index α z = index α x ∨ index α z = index α y := by
    have hx' : x ∈ A ∪ B := hAB.symm ▸ hx
    have hy' : y ∈ A ∪ B := hAB.symm ▸ hy
    intro z hz
    have hz' : z ∈ A ∪ B := hAB.symm ▸ hz
    rcases hx' with hxA | hxB <;> rcases hy' with hyA | hyB
    · exact (hneq (index_constant_on_preconnected α A hA hAsub x hxA y hyA)).elim
    · rcases hz' with hzA | hzB
      · exact Or.inl (index_constant_on_preconnected α A hA hAsub z hzA x hxA)
      · exact Or.inr (index_constant_on_preconnected α B hB hBsub z hzB y hyB)
    · rcases hz' with hzA | hzB
      · exact Or.inr (index_constant_on_preconnected α A hA hAsub z hzA y hyA)
      · exact Or.inl (index_constant_on_preconnected α B hB hBsub z hzB x hxB)
    · exact (hneq (index_constant_on_preconnected α B hB hBsub x hxB y hyB)).elim
  obtain ⟨R, hR, hfar⟩ := index_zero_outside_ball α
  let z₀ : ℂ := ((R + 1 : ℝ) : ℂ)
  have hz₀ : R < ‖z₀‖ := by
    change R < ‖((R + 1 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < R + 1 by linarith)]
    linarith
  obtain ⟨ha, hz⟩ := hfar z₀ hz₀
  have hza : z₀ ∉ range γ.val := by
    rintro ⟨t, ht⟩
    exact ha t ht
  rcases hall z₀ hza with hzero | hzero
  · have hx0 : index α x = 0 := hzero.symm.trans hz
    have hy1 : index α y = -1 := by
      change index α x - index α y = 1 at hjump
      omega
    exact ⟨-1, Or.inr rfl, fun z hz' => by simpa [hx0, hy1] using hall z hz'⟩
  · have hy0 : index α y = 0 := hzero.symm.trans hz
    have hx1 : index α x = 1 := by
      change index α x - index α y = 1 at hjump
      omega
    exact ⟨1, Or.inl rfl, fun z hz' => by simpa [hx1, hy0, or_comm] using hall z hz'⟩

theorem simpleLoopWinding : simpleLoopWinding_type := by
  intro γ hγ hregular
  obtain ⟨t, ht, f, v, hv, hderiv, hf⟩ := hregular
  let tI : I := ⟨t, ht.1.le, ht.2.le⟩
  let C := v⁻¹
  have hC : C ≠ 0 := inv_ne_zero hv
  let g : ℝ → ℂ := fun s => C * (f s - f t)
  have hg : HasDerivAt g 1 t := by
    simpa [C, hv] using (hderiv.sub_const (f t)).const_mul C
  have hre : HasDerivAt (fun s => (g s).re) 1 t := by
    change HasDerivAt (Complex.reCLM ∘ g) (Complex.reCLM 1) t
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg
  have hgt : g t = 0 := by simp [g]
  obtain ⟨l, r, hl0, hlt, htr, hr1, hl, hr, haxis⟩ :=
    crossing_of_positive_derivative ht hre zero_lt_one (by simp [hgt])
  let lI : I := ⟨l, hl0, by linarith [ht.2]⟩
  let rI : I := ⟨r, by linarith [ht.1], hr1⟩
  let η : WindingSpec.Loop ℂ :=
    ⟨⟨fun s => C * (γ.val s - f t), continuous_const.mul (γ.val.continuous.sub continuous_const)⟩,
      by change C * (γ.val 1 - f t) = C * (γ.val 0 - f t); rw [γ.property]⟩
  let α := toIndexLoop η
  have hα (s : I) : α s = g s := by change C * (γ.val s - f t) = _; rw [← hf s]
  have hη : IsJordanLoop η := by
    intro s u hsu
    have he : γ.val s = γ.val u := sub_left_inj.mp (mul_left_cancel₀ hC hsu)
    exact hγ s u he
  have hz : α tI = 0 := (hα _).trans hgt
  have hu (s : I) (hs : α s = 0) : s = tI := by
    rcases hη s tI (hs.trans hz.symm) with he | ⟨_, he⟩ | ⟨_, he⟩
    · exact he
    · exact (ht.2.ne (congrArg Subtype.val he)).elim
    · exact (ht.1.ne' (congrArg Subtype.val he)).elim
  obtain ⟨x, y, hx, hy, hjump⟩ := exists_index_jump α lI tI rI
    (show lI < tI from hlt) (show tI < rI from htr) hz hu
    (fun s hs hs0 => Subtype.ext (haxis s ⟨hs.1, hs.2⟩ (by simpa [hα] using hs0)))
    (by simpa [hα] using hl) (by simpa [hα] using hr)
  obtain ⟨k, hk, hval⟩ := index_values_of_jump η hη hx hy hjump
  refine ⟨k, hk, fun a ha => ?_⟩
  let b := C * (a - f t)
  have hb : b ∉ range η.val := by
    rintro ⟨s, hs⟩
    exact ha s (sub_left_inj.mp (mul_left_cancel₀ hC hs))
  have heq : index α b = index (toIndexLoop γ) a := by
    apply index_eq_of_scaled_displacement α (toIndexLoop γ) b a C hC ha
    intro s
    change C * (γ.val s - f t) - C * (a - f t) = C * (γ.val s - a)
    ring
  rw [← index_eq_winding, ← heq]
  exact hval b hb

/-- Some smooth piece has nonzero velocity somewhere. Otherwise the path
would be constant on that piece and violate Jordan injectivity. -/
theorem contourLoop_hasRegularPoint (p : D12Complex.PiecewiseC1Path) (hp : p.IsClosed)
    (hs : IsJordanLoop (WindingSpec.contourLoop p hp)) :
    HasRegularPoint (WindingSpec.contourLoop p hp) := by
  let a := p.path.a
  let b := p.path.b
  let L := b - a
  have hab : a < b := by
    by_contra! h
    have he : a = b := le_antisymm p.path.ordered h
    let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hm : (WindingSpec.contourLoop p hp).val m = (WindingSpec.contourLoop p hp).val 0 := by
      change p (a + L * (m : ℝ)) = p (a + L * 0)
      simp [L, he]
    rcases hs m 0 hm with h | ⟨h, _⟩ | ⟨h, _⟩
    · have := congrArg Subtype.val h
      norm_num [m] at this
    · have := congrArg Subtype.val h
      norm_num [m] at this
    · have := congrArg Subtype.val h
      norm_num [m] at this
  have hL : 0 < L := sub_pos.mpr hab
  obtain ⟨P⟩ := p.property
  have hcount : 0 < P.count := by
    by_contra! h
    have hi : (0 : Fin (P.count + 1)) = Fin.last P.count := Fin.ext (by simp; omega)
    exact hab.ne (P.first.symm.trans ((congrArg P.node hi).trans P.last))
  let i : Fin P.count := ⟨0, hcount⟩
  let u := P.node i.castSucc
  let v := P.node i.succ
  have huv : u < v := P.strictMono (by simp)
  have hau : a = u := P.first.symm
  have hvb : v ≤ b := calc
    v ≤ P.node (Fin.last P.count) := P.strictMono.monotone (Fin.le_last _)
    _ = b := P.last
  have hdiff : DifferentiableOn ℝ (fun x : ℝ => p x) (Ioo u v) :=
    ((P.smooth i).differentiableOn (by norm_num)).mono Ioo_subset_Icc_self
  have htime {x : ℝ} (hx : x ∈ Ioo u v) : (x - a) / L ∈ Ioo 0 1 :=
    ⟨div_pos (sub_pos.mpr (hau ▸ hx.1)) hL,
      (div_lt_iff₀ hL).mpr (by
        have hxb : x < b := hx.2.trans_le hvb
        dsimp [L]; linarith)⟩
  have hparam (x : ℝ) : a + L * ((x - a) / L) = x := by
    field_simp [hL.ne']
    ring
  have hn : ∃ x ∈ Ioo u v, deriv (fun s : ℝ => p s) x ≠ 0 := by
    by_contra! h
    obtain ⟨z, hz⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff h
    let x := (2 * u + v) / 3
    let y := (u + 2 * v) / 3
    have hx : x ∈ Ioo u v := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    have hy : y ∈ Ioo u v := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
    let s : I := ⟨(x - a) / L, (htime hx).1.le, (htime hx).2.le⟩
    let t : I := ⟨(y - a) / L, (htime hy).1.le, (htime hy).2.le⟩
    have he : (WindingSpec.contourLoop p hp).val s = (WindingSpec.contourLoop p hp).val t := by
      change p (a + L * ((x - a) / L)) = p (a + L * ((y - a) / L))
      rw [hparam, hparam, hz x hx, hz y hy]
    rcases hs s t he with hst | ⟨hst, _⟩ | ⟨hst, _⟩
    · have hsxy : (x - a) / L = (y - a) / L := congrArg Subtype.val hst
      have heq : x - a = y - a := (div_left_inj' hL.ne').mp hsxy
      dsimp [x, y] at heq
      linarith
    · exact (htime hx).1.ne' (congrArg Subtype.val hst)
    · exact (htime hx).2.ne (congrArg Subtype.val hst)
  obtain ⟨x, hx, hdx⟩ := hn
  let t := (x - a) / L
  let F : ℝ → ℂ := fun s => p (a + L * s)
  have hd : HasDerivAt (fun s : ℝ => p s) (deriv (fun s : ℝ => p s) x) x :=
    (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have htimeDeriv : HasDerivAt (fun s : ℝ => a + L * s) L t := by
    simpa using ((hasDerivAt_id t).const_mul L).const_add a
  refine ⟨t, htime hx, F, L • deriv (fun s : ℝ => p s) x,
    smul_ne_zero hL.ne' hdx, ?_, fun _ => rfl⟩
  exact hd.scomp_of_eq t htimeDeriv (hparam x).symm

/-- Affine normalization of the contour parameter preserves its actual trace. -/
theorem contourLoop_range_eq_trace (p : D12Complex.PiecewiseC1Path) (hp : p.IsClosed) :
    range (WindingSpec.contourLoop p hp).val = p.trace := by
  let a := p.path.a
  let b := p.path.b
  let L := b - a
  have hL : 0 ≤ L := sub_nonneg.mpr p.path.ordered
  ext z
  change (∃ t : I, p (a + L * (t : ℝ)) = z) ↔ z ∈ p '' Icc a b
  constructor
  · rintro ⟨t, rfl⟩
    have hn := mul_nonneg hL t.property.1
    have ht := mul_le_of_le_one_right hL t.property.2
    refine ⟨a + L * (t : ℝ), ⟨by linarith, ?_⟩, rfl⟩
    dsimp [L] at ht
    linarith
  · rintro ⟨x, hx, rfl⟩
    rcases hL.eq_or_lt with he | hl
    · have he' : b = a := sub_eq_zero.mp he.symm
      have hxa : x = a := le_antisymm (he' ▸ hx.2) hx.1
      refine ⟨0, ?_⟩
      simp [← he, hxa]
    · let t : I := ⟨(x - a) / L, div_nonneg (sub_nonneg.mpr hx.1) hl.le,
        (div_le_iff₀ hl).mpr (by dsimp [L]; linarith [hx.2])⟩
      refine ⟨t, congrArg (fun u : ℝ => p u) ?_⟩
      change a + L * ((x - a) / L) = x
      field_simp [hl.ne']
      ring

theorem simpleContourIndex : simpleContourIndex_type := by
  intro p hp hs
  obtain ⟨k, hk, hwind⟩ := simpleLoopWinding (WindingSpec.contourLoop p hp) hs
    (contourLoop_hasRegularPoint p hp hs)
  refine ⟨k, hk, fun a ha => ?_⟩
  rw [windingNumber_contourIndex p hp a ha]
  rcases hwind a ha with h | h <;> simp [h]

theorem simpleAnnulusWinding : simpleAnnulusWinding_type := by
  intro γ hγ hregular c r R hr _ htrace
  have havoids : ∀ a ∈ ball c r, WindingSpec.Avoids γ a := fun a ha t he =>
    (htrace t).2 (he ▸ ha)
  obtain ⟨k, hk, hwind⟩ := simpleLoopWinding γ hγ hregular
  let j := WindingSpec.windingNumber γ c (havoids c (mem_ball_self hr))
  have hj : j = 0 ∨ j = 1 ∨ j = -1 := by
    rcases hwind c (havoids c (mem_ball_self hr)) with h | h
    · exact Or.inl h
    · exact Or.inr (show j = 1 ∨ j = -1 by change j = k at h; rw [h]; exact hk)
  exact ⟨j, hj, fun _ ha _ => windingNumber_eq_on_preconnected γ _ (convex_ball _ _).isPreconnected
    havoids ha (mem_ball_self hr)⟩

/-- Contour-integral form of the annular conclusion, with the hypothesis
on the trace of the original piecewise smooth parametrization. -/
theorem simpleAnnulusContourIndex (p : D12Complex.PiecewiseC1Path) (hp : p.IsClosed)
    (hs : IsJordanLoop (WindingSpec.contourLoop p hp)) (c : ℂ) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (htrace : p.trace ⊆ closedBall c R \ ball c r) :
    ∃ j : ℤ, (j = 0 ∨ j = 1 ∨ j = -1) ∧
      ∀ a ∈ ball c r, p.index a = (j : ℂ) := by
  let γ := WindingSpec.contourLoop p hp
  have hγ (t : I) : γ.val t ∈ closedBall c R \ ball c r := by
    apply htrace
    rw [← contourLoop_range_eq_trace p hp]
    exact ⟨t, rfl⟩
  obtain ⟨j, hj, hwind⟩ := simpleAnnulusWinding γ hs
    (contourLoop_hasRegularPoint p hp hs) c r R hr hrR hγ
  refine ⟨j, hj, fun a ha => ?_⟩
  have hav : WindingSpec.Avoids γ a := fun t h => (hγ t).2 (h ▸ ha)
  rw [windingNumber_contourIndex p hp a hav, hwind a ha hav]

end YeChenII
