import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftMeanCoordinate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_06
noncomputable section
namespace IndexGeometry.GEO12.LiftAveraging.Parameter
open JointExpansions.AN19 Set Filter Topology MeasureTheory
open scoped ContDiff
variable {G : Type} [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {W : Set X} {f : G → X → ℂ}

structure SmoothFamily (W : Set X) (f : G → X → ℂ) : Prop where
  op : IsOpen W
  smooth : ∀ g, ContDiffOn ℝ ∞ (f g) W
  joint : ∀ l, ContinuousOn (fun p : G × X => partials l (f p.1) p.2) (univ ×ˢ W)

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ X] in
lemma SmoothFamily.step (h : SmoothFamily W f) (v : X) :
    SmoothFamily W (fun g x => fderiv ℝ (f g) x v) := by
  refine ⟨h.op,fun g => ((h.smooth g).fderiv_of_isOpen h.op (by simp : ∞ + 1 ≤ ∞)).clm_apply
    contDiffOn_const,fun l => ?_⟩
  simpa only [partials,List.foldr_append,List.foldr_cons,List.foldr_nil] using h.joint (l ++ [v])

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
lemma fixed {Y : Type} [NormedAddCommGroup Y] {F : G → X → Y}
    (h : ContinuousOn (fun p : G × X => F p.1 p.2) (univ ×ˢ W)) {x} (hx : x ∈ W) :
    Integrable (fun g => F g x) μ := by
  have hc : Continuous (fun g => F g x) :=
    h.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨trivial,hx⟩)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [FiniteDimensional ℝ X] in
lemma SmoothFamily.integrable (h : SmoothFamily W f) {x} (hx : x ∈ W) :
    Integrable (fun g => f g x) μ := fixed μ (F := f) (h.joint []) hx

lemma diff_mean (h : SmoothFamily W f) {x} (hx : x ∈ W) :
    HasFDerivAt (fun t => ∫ g, f g t ∂μ) (∫ g, fderiv ℝ (f g) x ∂μ) x ∧
    Integrable (fun g => fderiv ℝ (f g) x) μ := by
  have hc : ContinuousOn (fun p : G × X => fderiv ℝ (f p.1) p.2) (univ ×ˢ W) :=
    continuousOn_clm_apply.mpr fun v => h.joint [v]
  have hi := fixed μ (F := fun g => fderiv ℝ (f g)) hc hx
  obtain ⟨L,hcL,hL,hs⟩ := exists_compact_subset h.op hx
  obtain ⟨C,hC⟩ := (isCompact_univ.prod hcL).exists_bound_of_continuousOn
    (hc.mono (prod_mono (Subset.refl _) hs))
  refine ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun t g => f g t) (F' := fun t g => fderiv ℝ (f g) t)
    (bound := fun _ => C) (mem_interior_iff_mem_nhds.mp hL) ?_ (h.integrable μ hx) hi.aestronglyMeasurable
    (Eventually.of_forall fun g t ht => hC (g,t) ⟨trivial,ht⟩) (integrable_const _) ?_,hi⟩
  · exact Filter.Eventually.mono (h.op.mem_nhds hx) fun t ht => (h.integrable μ ht).aestronglyMeasurable
  · exact Eventually.of_forall fun g t ht =>
      ((h.smooth g).contDiffAt (h.op.mem_nhds (hs ht))).differentiableAt (by simp) |>.hasFDerivAt

lemma mean_step (h : SmoothFamily W f) {x} (hx : x ∈ W) (v : X) :
    fderiv ℝ (fun t => ∫ g, f g t ∂μ) x v = ∫ g, fderiv ℝ (f g) x v ∂μ := by
  obtain ⟨hd,hi⟩ := diff_mean μ h hx
  rw [hd.fderiv,ContinuousLinearMap.integral_apply hi]

lemma mean_smooth (h : SmoothFamily W f) :
    ContDiffOn ℝ ∞ (fun t => ∫ g, f g t ∂μ) W := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x hx => (diff_mean μ h hx).1.continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ]
    refine contDiffOn_succ_of_fderiv_apply (fun x hx =>
      (diff_mean μ h hx).1.differentiableAt.differentiableWithinAt) (by simp) fun v => ?_
    apply (ih (h.step v)).congr
    intro x hx
    rw [fderivWithin_of_isOpen h.op hx]
    exact mean_step μ h hx v

lemma mean_partials (h : SmoothFamily W f) (l : List X) {x} (hx : x ∈ W) :
    partials l (fun t => ∫ g, f g t ∂μ) x = ∫ g, partials l (f g) x ∂μ := by
  induction l generalizing x with
  | nil => rfl
  | cons v l ih =>
    have hl : SmoothFamily W (fun g => partials l (f g)) := by
      clear ih
      induction l with
      | nil => exact h
      | cons u l hu => exact hu.step u
    have eq : partials l (fun t => ∫ g, f g t ∂μ) =ᶠ[𝓝 x] fun t => ∫ g, partials l (f g) t ∂μ :=
      Filter.Eventually.mono (h.op.mem_nhds hx) fun _ ht => ih ht
    change fderiv ℝ (partials l _) x v = _
    rw [eq.fderiv_eq]
    exact mean_step μ hl hx v

open CompactSymbolTransform AmplitudeReduction
variable {n : ℕ} {U : Set (E n)} {m : ℝ} {p : G → Amplitude n}

def UniformAmplitude (U : Set (E n)) (m : ℝ) (p : G → Amplitude n) : Prop :=
  SmoothFamily (U ×ˢ U ×ˢ Set.univ) p ∧
    ∀ K ⊆ U, IsCompact K → ∀ L ⊆ U, IsCompact L → ∀ α γ β : MI n,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ∀ x ∈ K, ∀ y ∈ L, ∀ ξ,
      ‖partials ((coords α).map (fun v => (v, 0, 0)) ++
        (coords γ).map (fun v => (0, v, 0)) ++ (coords β).map (fun v => (0, 0, v)))
        (p g) (x, y, ξ)‖ ≤ C * rho ξ ^ (m - (∑ i, β i : ℕ))

lemma mean_amplitude (ho : IsOpen U) (h : UniformAmplitude U m p) :
    IsAmplitude U m (fun t => ∫ g, p g t ∂μ) := by
  refine ⟨ho,mean_smooth μ h.1,?_⟩
  intro K hK hk L hL hl α γ β
  obtain ⟨C,hC,hb⟩ := h.2 K hK hk L hL hl α γ β
  refine ⟨C,hC,?_⟩
  intro x hx y hy ξ
  rw [mean_partials μ h.1 _ (show (x,y,ξ) ∈ U ×ˢ U ×ˢ Set.univ from ⟨hK hx,hL hy,trivial⟩)]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall fun g => hb g x hx y hy ξ)

omit [FiniteDimensional ℝ X] in
lemma partials_eq {u v : X → ℂ} (l : List X) {x} (h : u =ᶠ[𝓝 x] v) :
    partials l u x = partials l v x := by
  induction l generalizing x with
  | nil => exact h.eq_of_nhds
  | cons d l ih =>
    have he : partials l u =ᶠ[𝓝 x] partials l v := h.eventuallyEq_nhds.mono fun _ ht => ih ht
    exact DFunLike.congr_fun he.fderiv_eq d

lemma amplitude_congr {u v : Amplitude n} (h : IsAmplitude U m u)
    (he : EqOn v u (U ×ˢ U ×ˢ univ)) : IsAmplitude U m v := by
  refine ⟨h.1,h.2.1.congr he,?_⟩
  intro K hK hk L hL hl α γ β
  obtain ⟨C,hC,hb⟩ := h.2.2 K hK hk L hL hl α γ β
  refine ⟨C,hC,?_⟩
  intro x hx y hy ξ
  have he' : v =ᶠ[𝓝 (x,y,ξ)] u :=
    he.eventuallyEq_of_mem ((h.1.prod (h.1.prod isOpen_univ)).mem_nhds ⟨hK hx,hL hy,trivial⟩)
  rw [partials_eq _ he']
  exact hb x hx y hy ξ

theorem mean_classical (ho : IsOpen U) (hp : UniformAmplitude U m p)
    {χ : E n → ℂ} (hχ : SymbolCutoff χ) (b : ℕ → G → Amplitude n)
    (hs : ∀ j, SmoothFamily (U ×ˢ U ×ˢ {ξ | ξ ≠ 0}) (b j))
    (hh : ∀ j g, ∀ x ∈ U, ∀ y ∈ U, ∀ ξ : E n, ξ ≠ 0 → ∀ r : ℝ, 0 < r →
      b j g (x,y,r • ξ) = (r ^ (m - j) : ℝ) • b j g (x,y,ξ))
    (hr : ∀ N : ℕ, 0 < N → UniformAmplitude U (m - N)
      (fun g w => p g w - ∑ j ∈ Finset.range N, χ w.2.2 * b j g w)) :
    ClassicalAmplitude U m (fun w => ∫ g, p g w ∂μ) := by
  refine ⟨mean_amplitude μ ho hp,χ,fun j w => ∫ g, b j g w ∂μ,hχ,?_,?_⟩
  · intro j
    refine ⟨mean_smooth μ (hs j),?_⟩
    intro x hx y hy ξ hξ r hpos
    simp_rw [fun g => hh j g x hx y hy ξ hξ r hpos,integral_smul]
  intro N hN
  apply amplitude_congr (mean_amplitude μ ho (hr N hN))
  intro w hw
  have hi (j) (_ : j ∈ Finset.range N) : Integrable (fun g => χ w.2.2 * b j g w) μ := by
    by_cases hz : w.2.2 = 0
    · have hc : χ 0 = 0 := hχ.2.1.self_of_nhds
      simp [hz,hc]
    exact ((hs j).integrable μ (x := w) ⟨hw.1,hw.2.1,hz⟩).const_mul _
  dsimp only
  rw [integral_sub (hp.1.integrable μ hw) (integrable_finsetSum _ hi),integral_finsetSum _ hi]
  simp only [integral_const_mul]

end IndexGeometry.GEO12.LiftAveraging.Parameter
end

noncomputable section
open JointExpansions.AN19 JointExpansions.AN19.Coordinate Set MeasureTheory TopologicalSpace
open Filter Topology
open scoped ContDiff
namespace IndexGeometry.GEO12.LiftMeanCoordinate
variable {n : ℕ} {U V : Opens (E n)} {F : E n → E n}

lemma moves_exists (hp : Patch V F) (hm : MapsTo F V U) (hi : InjOn F V)
    {a : E n → ℂ} (ha : ContDiffOn ℝ ∞ a V) (v : TestSpace V) :
    ∃ w : TestSpace U, Moves F a v w := by
  classical
  let t := F '' (V : Set _)
  let w := t.indicator (fun y => (a * ⇑v) (Function.invFunOn F V y))
  have eq (x) (hx : x ∈ V) : w (F x) = a x * v x := by
    simp only [w, indicator_of_mem (show F x ∈ t from ⟨x,hx,rfl⟩),
      hi.leftInvOn_invFunOn hx, Pi.mul_apply]
  have hz (y) (hy : y ∉ t) : w y = 0 := indicator_of_notMem hy _
  have hk := v.hasCompactSupport.image_of_continuousOn
    (hp.2.1.continuousOn.mono v.tsupport_subset)
  have hs : tsupport w ⊆ F '' tsupport v := by
    apply closure_minimal _ hk.isClosed
    intro y hy
    change w y ≠ 0 at hy
    obtain ⟨x,hx,rfl⟩ := show y ∈ t from by_contra fun h => hy (hz y h)
    rw [eq x hx] at hy
    exact ⟨x,subset_tsupport v (right_ne_zero_of_mul hy),rfl⟩
  refine ⟨⟨w,?_,hk.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (image_subset_iff.mpr (fun _ hx => hm (v.tsupport_subset hx)))⟩,eq,hz⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ t
  · obtain ⟨x,hx,rfl⟩ := hy
    let e := (LinearMap.equivOfDetNeZero (fderiv ℝ F x).toLinearMap
      (diag_ne hp hx)).toContinuousLinearEquiv
    have hf := hp.2.1.contDiffAt (V.isOpen.mem_nhds hx)
    have hd : HasFDerivAt F e.toContinuousLinearMap x :=
      (hf.differentiableAt (by simp)).hasFDerivAt
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hl := hf.to_localInverse hd hn
    have hv : hf.localInverse hd hn (F x) ∈ V := by rwa [hf.localInverse_apply_image]
    apply (((ha.mul v.contDiff.contDiffOn).contDiffAt (V.isOpen.mem_nhds hv)).comp (F x) hl).congr_of_eventuallyEq
    rw [← (hf.hasStrictFDerivAt' hd hn).map_nhds_eq_of_equiv]
    apply eventually_map.mpr
    filter_upwards [V.isOpen.mem_nhds hx,(hf.hasStrictFDerivAt' hd hn).eventually_left_inverse] with z hze he
    change w (F z) = (a * ⇑v) ((hf.hasStrictFDerivAt' hd hn).localInverse F e x (F z))
    rw [he,eq z hze]; rfl
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp
      (fun h => hy (image_mono v.tsupport_subset (hs h))))

lemma moves_output (hp : Patch V F) (hm : MapsTo F V U) (hi : InjOn F V)
    {c : E n → ℂ} (hc : ContDiffOn ℝ ∞ c V) (v : TestSpace V) :
    ∃ w : TestSpace U, Moves F (fun x => c x / (|(fderiv ℝ F x).det| : ℝ)) v w := by
  apply moves_exists hp hm hi
  have hd := (det_smooth (hp.2.1.fderiv_of_isOpen V.isOpen (m := ∞) (by simp))).abs
    (fun _ hx => diag_ne hp hx)
  simp only [div_eq_mul_inv]
  exact hc.mul ((Complex.ofRealCLM.contDiff.comp_contDiffOn hd).inv
    (fun _ hx => Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (diag_ne hp hx))))

section
variable {G : Type} [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  {T : G → E n → E n} {c b : G → E n → ℂ}

lemma principal_integrable {d a : Sym n} (ha : PrincipalHomogeneous U 1 d a)
    (hp : ∀ g, Patch V (T g)) (hm : ∀ g, MapsTo (T g) V U)
    (ht : Joint V T) (hc : Joint V c) (hb : Joint V b)
    {x ξ : E n} (hx : x ∈ V) (hξ : ξ ≠ 0) :
    Integrable (fun g => c g x * b g x * a (T g x,dualInv (fderiv ℝ (T g) x) ξ)) μ := by
  obtain ⟨χ,q,hq,he⟩ := ha
  have fix {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : G → E n → Y}
      (h : Joint V f) : Continuous (fun g => f g x) :=
    (h []).comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨trivial,hx⟩)
  have hd : Continuous (fun g => fderiv ℝ (T g) x) :=
    continuous_clm_apply.mpr fun v => (ht [v]).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨trivial,hx⟩)
  let η := fun g => dualInv (fderiv ℝ (T g) x) ξ
  have hn (g) : η g ≠ 0 := by
    intro hz
    have e := transpose_dualInv (diag_ne (hp g) hx) ξ
    unfold η at hz
    rw [hz,map_zero] at e
    exact hξ e.symm
  have hi : Continuous (fun g => dualInv (fderiv ℝ (T g) x)) := by
    rw [continuous_iff_continuousAt]
    intro g
    obtain ⟨e,he⟩ := adjoint_equiv _ (diag_ne (hp g) hx)
    have h : ContinuousAt ContinuousLinearMap.inverse (ContinuousLinearMap.adjoint (fderiv ℝ (T g) x)) := by
      rw [← he]
      exact (contDiffAt_map_inverse (n := ∞) _).continuousAt
    exact h.comp (f := fun t => transposeR n (fderiv ℝ (T t) x)) (x := g) ((transposeR n).continuous.comp hd).continuousAt
  have hη : Continuous η := hi.clm_apply continuous_const
  have hq' : Continuous (fun g => a (T g x,η g)) := by
    simp_rw [fun g => he _ (hm g hx) _ (hn g)]
    exact (hq.2.2.1 0).2.continuousOn.comp_continuous ((fix ht).prodMk hη)
      (fun g => ⟨hm g hx,hn g⟩)
  exact (((fix hc).mul (fix hb)).mul hq').integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
end

open Change AmplitudeReduction CompactSymbolTransform

lemma diagonal_ray {p q : Amplitude n} {χ : E n → ℂ} (hχ : SymbolCutoff χ)
    (hq : ∀ x ∈ V, ∀ ξ : E n, ξ ≠ 0 → ∀ r : ℝ, 0 < r →
      q (x,x,r • ξ) = r • q (x,x,ξ))
    (hr : IsAmplitude V 0 (fun w => p w - χ w.2.2 * q w))
    {x ξ : E n} (hx : x ∈ V) (hξ : ξ ≠ 0) :
    Tendsto (ray 1 (fun z => p (z.1,z.1,z.2)) x ξ) atTop (𝓝 (q (x,x,ξ))) := by
  have hs := singleton_subset_iff.mpr (show x ∈ (V : Set _) from hx)
  obtain ⟨C,_,hb⟩ := hr.2.2 _ hs isCompact_singleton _ hs isCompact_singleton 0 0 0
  have h0 : coords (0 : MI n) = [] := by simp [coords]
  have bd (ζ : E n) : ‖p (x,x,ζ) - χ ζ * q (x,x,ζ)‖ ≤ C := by
    simpa [h0,partials] using hb x rfl x rfl ζ
  obtain ⟨R,hR⟩ := hχ.2.2
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have lim : Tendsto (fun r : ℝ => C / r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [eventually_gt_atTop (0 : ℝ),eventually_gt_atTop (R/‖ξ‖)] with r h hl
  have he := hR (r • ξ) (by
    rw [norm_smul,Real.norm_of_nonneg h.le]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hξ)).mp hl)
  have hbd := bd (r • ξ)
  rw [he,one_mul,hq x hx ξ hξ r h] at hbd
  simp only [ray,Real.rpow_one]
  rw [← inv_smul_smul₀ h.ne' (q (x,x,ξ)), ← smul_sub,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr h).le, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hbd (inv_pos.mpr h).le

lemma reduce_mean {p q : Amplitude n} {N A : Kernel V}
    (hp : ClassicalAmplitude V 1 p) (ha : IsAmplitudeKernel p A)
    (hs : IsSmoothingKernel (N - A))
    (hlim : ∀ x ∈ V, ∀ ξ : E n, ξ ≠ 0 →
      Tendsto (ray 1 (fun z => p (z.1,z.1,z.2)) x ξ) atTop (𝓝 (q (x,x,ξ)))) :
    IsClassicalPsi 1 N ∧ ∀ x ∈ V, ∀ ξ : E n, ξ ≠ 0 →
      ∀ z, PrincipalAt N 1 x ξ z ↔ z = q (x,x,ξ) := by
  have ho : SmoothOffDiagonal N := by
    obtain ⟨k,hk,ek,_⟩ := KernelLimit.regular hp.1 ha
    obtain ⟨s,hsm,es⟩ := hs
    refine ⟨s + k,(hsm.mono (fun _ hz => hz.1)).add hk,fun φ hφ => ?_⟩
    have e := es φ
    rw [sub_apply, ek φ hφ] at e
    rw [sub_eq_iff_eq_add.mp e]
    simp only [kernelPairing,Pi.add_apply,add_mul]
    exact (integral_add (pairing_int (kernelDomain V).isOpen hsm φ φ.tsupport_subset)
      (pairing_int (off_open V) hk φ hφ)).symm
  have loc (x) (hx : x ∈ V) : ∃ (W : Opens (E n)) (a : Sym n), x ∈ W ∧
      HasLocalLeftSymbol W 1 N a ∧ ClassicalSymbol W 1 a ∧
      a ∈ LeadingSymbol W 1 (fun z => p (z.1,z.1,z.2)) := by
    obtain ⟨C,hc,hi,hsub⟩ := exists_compact_between (isCompact_singleton (x := x))
      V.isOpen (singleton_subset_iff.mpr hx)
    let W : Opens (E n) := ⟨interior C,isOpen_interior⟩
    have hw : closure (W : Set (E n)) ⊆ C := closure_minimal interior_subset hc.isClosed
    obtain ⟨a,he,hl,hcl⟩ := local_left_of_amplitude (tensorDetermines n) hp.1 ha
      (W := W) (hc.of_isClosed_subset isClosed_closure hw) (hw.trans hsub)
      (fun z => p (z.1,z.1,z.2)) (fun _ _ _ => rfl)
    have eq : restrictK N (le_refl V) = N := by ext φ; rw [restrictK_apply]; rfl
    exact ⟨W,a,hi rfl,left_of_smooth_error (le_refl V) (by rw [eq]; exact hs) he,hcl hp,hl⟩
  have hn : IsClassicalPsi 1 N := by
    refine ⟨psi_of_left ho (fun x hx => ?_),fun x hx => ?_⟩
    · obtain ⟨W,a,hw,he,_⟩ := loc x hx
      exact ⟨W,a,hw,he⟩
    · obtain ⟨W,a,hw,he,hc,_⟩ := loc x hx
      exact ⟨W,hw,a,he,hc⟩
  refine ⟨hn,fun x hx ξ hξ z => ?_⟩
  obtain ⟨W,a,hw,he,_,hl⟩ := loc x hx
  obtain ⟨c,hc⟩ := principal_exists hn hx ξ
  have lim := (ray_small hl.2 hw hξ).add (ray_principal he hw hξ hc)
  rw [zero_add] at lim
  have eq : c = q (x,x,ξ) := by
    apply tendsto_nhds_unique lim
    apply (hlim x hx ξ hξ).congr'
    filter_upwards with r
    simp [ray,smul_sub]
  rw [← eq]
  exact ⟨fun h => h.unique hc hξ,fun h => h.symm ▸ hc⟩

def factor (F : E n → E n) (c b : E n → ℂ) (z : Base n) :=
  c z.1 * b z.2 * (|(fderiv ℝ F z.2).det| : ℝ)

def movedSmooth (F : E n → E n) (c b : E n → ℂ) (k : Base n → ℂ) (z : Base n) :=
  factor F c b z * k (F z.1,F z.2)

variable {c b : E n → ℂ} {v u : TestSpace V} {v' u' : TestSpace U}

/- The two spatial Jacobians come from the product change of variables. The output
Jacobian cancels against the prescribed output test. -/
set_option maxHeartbeats 800000 in
lemma move_pair (hp : Patch V F) (hi : InjOn F V)
    (hv : Moves F (fun x => c x / (|(fderiv ℝ F x).det| : ℝ)) v v')
    (hu : Moves F b u u') (k : Base n → ℂ) :
    kernelPairing k (productTest v' u') = kernelPairing (movedSmooth F c b k) (productTest v u) := by
  let T : Base n → Base n := Prod.map F F
  let D (z : Base n) := (fderiv ℝ F z.1).prodMap (fderiv ℝ F z.2)
  have hf (x) (hx : x ∈ V) := ((hp.2.1.contDiffAt (V.isOpen.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt
  have hd (z) (hz : z ∈ kernelDomain V) :
      HasFDerivWithinAt T (D z) (kernelDomain V) z :=
    (HasFDerivAt.prodMap z (hf _ hz.1) (hf _ hz.2)).hasFDerivWithinAt
  have hin : InjOn T (kernelDomain V) := fun _ hx _ hy he =>
    Prod.ext (hi hx.1 hy.1 (congrArg Prod.fst he)) (hi hx.2 hy.2 (congrArg Prod.snd he))
  let : (volume : Measure (Base n)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure (E n)).prod (volume : Measure (E n))).IsAddHaarMeasure
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure (Base n)) (kernelDomain V).isOpen.measurableSet hd hin
    (fun z => k z * (v' z.1 * u' z.2))
  change (∫ z : Base n, k z * (v' z.1 * u' z.2)) =
    ∫ z : Base n, movedSmooth F c b k z * (v z.1 * u z.2)
  have hz (z : Base n) (h : z ∉ T '' (kernelDomain V : Set _)) : k z * (v' z.1 * u' z.2) = 0 := by
    by_cases h₁ : z.1 ∈ F '' (V : Set _)
    · have h₂ : z.2 ∉ F '' (V : Set _) := by
        rintro ⟨y,hy,ey⟩
        obtain ⟨x,hx,ex⟩ := h₁
        exact h ⟨(x,y),⟨hx,hy⟩,Prod.ext ex ey⟩
      simp [hu.2 _ h₂]
    simp [hv.2 _ h₁]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,hcov,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (f := fun z : Base n => movedSmooth F c b k z * (v z.1 * u z.2))
      (s := (kernelDomain V : Set _)) (by
        intro z h
        have e : v z.1 * u z.2 = 0 := image_eq_zero_of_notMem_tsupport
          (f := ⇑(productTest v u)) (fun hh => h ((productTest v u).tsupport_subset hh))
        rw [e,mul_zero])]
  apply setIntegral_congr_fun (kernelDomain V).isOpen.measurableSet
  intro z hz
  have det : |(D z).det| = |(fderiv ℝ F z.1).det| * |(fderiv ℝ F z.2).det| := by
    change |LinearMap.det ((fderiv ℝ F z.1).toLinearMap.prodMap
      (fderiv ℝ F z.2).toLinearMap)| = _
    rw [LinearMap.det_prodMap,abs_mul]
  have hn : (↑|(fderiv ℝ F z.1).det| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (diag_ne hp hz.1))
  dsimp only [T,Prod.map,movedSmooth,factor]
  rw [det,Complex.real_smul,Complex.ofReal_mul,hv.1 _ hz.1,hu.1 _ hz.2]
  field_simp

def movedAmp (F : E n → E n) (c b : E n → ℂ) (d : Sym n) :=
  weighted F (fun z => c z.1 * b z.2 * density false F z) d

lemma movedAmp_eq (d : Sym n) :
    movedAmp F c b d = transport F (fun z ξ => factor F c b z * d (F z.1,ξ)) := by
  funext w
  simp only [movedAmp,weighted,coord,base,transport,density,jac,factor, Bool.false_eq_true,ite_false]
  ring

lemma move_kernel (hp : Patch V F) (hi : InjOn F V)
    (hv : Moves F (fun x => c x / (|(fderiv ℝ F x).det| : ℝ)) v v')
    (hu : Moves F b u u') {d : Sym n} {A : Kernel U} {B : Kernel V}
    (ha : IsAmplitudeKernel (KernelLimit.left d) A)
    (hb : IsAmplitudeKernel (movedAmp F c b d) B)
    (hd : IsAmplitude V 1 (movedAmp F c b d)) :
    A (productTest v' u') = B (productTest v u) := by
  rw [movedAmp_eq] at hd hb
  obtain ⟨Q,hQ,hl⟩ := controlled_limit hp hd
  have eq := (KernelLimit.distributionLimit hd).unique hb hQ
  subst B
  obtain ⟨χ,hχ⟩ := KernelLimit.exists_cutoff n
  apply tendsto_nhds_unique (ha χ hχ (productTest v' u'))
  apply (hl χ hχ (productTest v u)).1.congr'
  filter_upwards with ε
  rw [move_pair hp hi hv hu]
  congr 1
  funext z
  simp only [original,movedSmooth,cutoffKernel,KernelLimit.left,inverseFourier]
  rw [mul_left_comm (factor F c b z)]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  ring

section Integration
open KernelLimit LiftAveraging.Parameter
variable {G : Type} {p : G → Amplitude n} {m : ℝ}

def CommonBound (V : Opens (E n)) (p : G → Amplitude n) (m : ℝ) :=
  ∀ S ⊆ (kernelDomain V : Set (Coordinate.Base n)), IsCompact S →
    ∃ C : ℝ, ∀ g, ∀ z ∈ S, ∀ ξ, ‖p g (z.1,z.2,ξ)‖ ≤ C * rho ξ ^ m

/- Uniform version of the AN19 Coordinate.uniform_word argument. Here the test is
fixed and the amplitude varies. Integration by parts differentiates either factor. -/
lemma damp (hp : ∀ g, smoothAmp V (p g)) (l : List (Fin n))
    (hg : ∀ t : List (Fin n), t.Sublist l → CommonBound V (fun g => yWord t (p g)) m)
    (φ : KernelTest V) :
    ∃ C : ℝ, ∀ g ξ, ‖(l.map KernelLimit.factor).prod ξ * ∫ z, tested (p g) φ ξ z‖ ≤ C * rho ξ ^ m := by
  induction l using List.reverseRecOn generalizing p φ with
  | nil =>
    obtain ⟨A,ha⟩ := hg [] (by simp) _ φ.tsupport_subset φ.hasCompactSupport
    obtain ⟨B,hb⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
    refine ⟨A * B * volume.real (tsupport φ),fun g ξ => ?_⟩
    simp only [List.map_nil,List.prod_nil,Pi.one_apply,one_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := tsupport φ) (by intro z hz; simp [tested,image_eq_zero_of_notMem_tsupport hz])]
    apply le_trans (norm_setIntegral_le_of_norm_le_const (C := A * rho ξ ^ m * B)
      φ.hasCompactSupport.measure_lt_top ?_) (le_of_eq (by ring))
    intro z hz
    simp only [tested,norm_mul,wave,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact mul_le_mul (ha g z hz ξ) (hb z) (norm_nonneg _) ((norm_nonneg _).trans (ha g z hz ξ))
  | append_singleton l i ih =>
    have sub := fun t (ht : List.Sublist t l) => hg t (ht.trans (List.sublist_append_left _ _))
    obtain ⟨A,ha⟩ := ih hp sub φ
    obtain ⟨B,hb⟩ := ih hp sub (dyTest V i φ)
    have hd : ∀ t : List (Fin n), t.Sublist l →
        CommonBound V (fun g => yWord t (dy i (p g))) m := by
      intro t ht
      simpa [yWord,List.foldr_append] using hg (t ++ [i]) (ht.append_right [i])
    obtain ⟨C,hc⟩ := ih (fun g => smooth_dy (hp g) i) hd φ
    refine ⟨A + B + C,fun g ξ => ?_⟩
    simp only [List.map_append,List.map_singleton,List.prod_append,List.prod_singleton,Pi.mul_apply]
    rw [mul_assoc, KernelLimit.factor, add_mul, one_mul, ← tested_ibp (hp g), add_mul (A+B), add_mul A]
    rw [add_comm (∫ z, tested (dy i (p g)) φ ξ z), ← add_assoc, mul_add, mul_add]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (ha g ξ) (hb g ξ))) (hc g ξ))

variable [TopologicalSpace G]

lemma common_y (hp : UniformAmplitude V m p) (α : MI n) :
    CommonBound V (fun g => yWord (blocks (List.finRange n) α) (p g)) m := by
  intro S hs hc
  obtain ⟨C,_,hC⟩ := hp.2 (Prod.fst '' S)
    (by rintro _ ⟨z,hz,rfl⟩; exact (hs hz).1) (hc.image continuous_fst)
    (Prod.snd '' S) (by rintro _ ⟨z,hz,rfl⟩; exact (hs hz).2)
    (hc.image continuous_snd) 0 α 0
  refine ⟨C, fun g z hz ξ => ?_⟩
  have hx := hC g z.1 ⟨z,hz,rfl⟩ z.2 ⟨z,hz,rfl⟩ ξ
  have hz' : coords (0 : MI n) = [] := by simp [coords]
  unfold yWord blocks
  rw [show dy (n := n) = (fun v f z => fderiv ℝ (f : Amplitude n) z v) ∘
    (fun i : Fin n => ((0 : E n),EuclideanSpace.single i (1 : ℝ),(0 : E n))) from rfl]
  simp only [hz',List.map_nil,List.nil_append,List.append_nil,Pi.zero_apply,
    Finset.sum_const_zero,Nat.cast_zero,sub_zero] at hx
  unfold coords partials at hx
  simp only [List.map_flatMap,List.map_replicate] at hx
  have e := List.foldr_map (g := fun v f z => fderiv ℝ (f : Amplitude n) z v)
    (f := fun i : Fin n => ((0 : E n),EuclideanSpace.single i (1 : ℝ),(0 : E n)))
    (l := blocks (List.finRange n) α) (init := p g)
  simp only [blocks,List.map_flatMap,List.map_replicate] at e
  rw [e] at hx
  exact hx

lemma majorant (hp : UniformAmplitude V m p) (φ : KernelTest V) :
    ∃ B : E n → ℝ, Integrable B ∧ ∀ g ξ, ‖∫ z, tested (p g) φ ξ z‖ ≤ B ξ := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((Module.finrank ℝ (E n) : ℝ) + m)
  obtain ⟨C,hC⟩ := damp (V := V) (p := p) hp.1.smooth (blocks (List.finRange n) (fun _ => k))
    (m := m) (fun t ht => by
      obtain ⟨α,rfl⟩ := sub_blocks _ (List.nodup_finRange n) _ _ ht
      exact common_y hp α) φ
  refine ⟨fun ξ => C * rho ξ ^ (m - (k : ℝ)), (rho_int (by linarith)).const_mul C, ?_⟩
  intro g ξ
  have he := hC g ξ
  rw [blocks_prod, norm_mul, norm_pow] at he
  have hr := rho_pos ξ
  dsimp only
  rw [Real.rpow_sub hr,Real.rpow_natCast, ← mul_div_assoc, le_div_iff₀ (pow_pos hr _), mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (prod_bound ξ) k)
    (norm_nonneg _)) he


lemma continuous_test {Y : Type} [TopologicalSpace Y] {f : Y → Coordinate.Base n → ℂ}
    (h : ContinuousOn (Function.uncurry f) (univ ×ˢ (kernelDomain V : Set (Coordinate.Base n))))
    (φ : KernelTest V) : Continuous (fun w : Y × Coordinate.Base n => f w.1 w.2 * φ w.2) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w.2 ∈ kernelDomain V
  · exact (h.continuousAt ((isOpen_univ.prod (kernelDomain V).isOpen).mem_nhds
      (show w ∈ _ from ⟨trivial,hw⟩))).mul (φ.continuous.comp continuous_snd).continuousAt
  apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt (x := w)
    (notMem_tsupport_iff_eventuallyEq.mp (fun h => hw (φ.tsupport_subset h)))] with z hz
  change φ z.2 = 0 at hz
  simp [hz]

variable [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]

lemma pairing_mean {f : G → Coordinate.Base n → ℂ}
    (h : ContinuousOn (Function.uncurry f) (univ ×ˢ (kernelDomain V : Set (Coordinate.Base n))))
    (φ : KernelTest V) :
    Integrable (fun g => kernelPairing (f g) φ) μ ∧
    (∫ g, kernelPairing (f g) φ ∂μ) = kernelPairing (fun z => ∫ g, f g z ∂μ) φ := by
  have hi : Integrable (Function.uncurry (fun g z => f g z * φ z)) (μ.prod volume) := by
    apply (continuous_test h φ).integrable_of_hasCompactSupport
    apply (isCompact_univ.prod φ.hasCompactSupport).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_univ.prod (isClosed_tsupport _))
    intro w hw
    exact ⟨trivial,subset_tsupport φ (right_ne_zero_of_mul hw)⟩
  refine ⟨hi.integral_prod_left,?_⟩
  exact (integral_integral_swap hi).trans (integral_congr_ae (.of_forall fun z =>
    integral_mul_const (φ z) (fun g => f g z)))

omit [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma tested_joint (hp : UniformAmplitude V m p) (φ : KernelTest V) :
    Continuous (fun w : (G × E n) × Coordinate.Base n => tested (p w.1.1) φ w.1.2 w.2) := by
  let a (s : G × E n) (z : Coordinate.Base n) := wave (z.1 - z.2) s.2 * p s.1 (z.1,z.2,s.2)
  have h : ContinuousOn (Function.uncurry a) (univ ×ˢ (kernelDomain V : Set (Coordinate.Base n))) := by
    have h₁ : Continuous (fun w : (G × E n) × Coordinate.Base n => wave (w.2.1 - w.2.2) w.1.2) := by
      unfold wave dot
      fun_prop
    exact h₁.continuousOn.mul ((hp.1.joint []).comp
      (f := fun w : (G × E n) × Coordinate.Base n => (w.1.1,w.2.1,w.2.2,w.1.2))
      (by fun_prop) (fun _ hw => ⟨trivial,hw.2.1,hw.2.2,trivial⟩))
  simpa only [a,tested,mul_assoc] using continuous_test h φ

omit [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma component_amp (hp : UniformAmplitude V m p) (g : G) : IsAmplitude V m (p g) := by
  refine ⟨V.isOpen,hp.1.smooth g,?_⟩
  intro K hK hk L hL hl α γ β
  obtain ⟨C,hC,hb⟩ := hp.2 K hK hk L hL hl α γ β
  exact ⟨C,hC,hb g⟩

/- Remove the frequency cutoff for each tested kernel using AN19 convergence_of_tested.
The common integrable bound then permits Fubini in frequency and parameter. -/
lemma kernel_mean (hp : UniformAmplitude V m p) {B : G → Kernel V}
    (hb : ∀ g, IsAmplitudeKernel (p g) (B g)) {A : Kernel V}
    (ha : IsAmplitudeKernel (fun w => ∫ g, p g w ∂μ) A) (φ : KernelTest V) :
    Integrable (fun g => B g φ) μ ∧ (∫ g, B g φ ∂μ) = A φ := by
  let J := fun g ξ => ∫ z, tested (p g) φ ξ z
  have hm : StronglyMeasurable (Function.uncurry J) :=
    (tested_joint hp φ).stronglyMeasurable.integral_prod_right'
  obtain ⟨H,hH,he⟩ := majorant hp φ
  have hi : Integrable (Function.uncurry J) (μ.prod volume) :=
    (hH.comp_snd μ).mono' hm.aestronglyMeasurable (.of_forall fun w => he w.1 w.2)
  have hj (g) : Integrable (J g) :=
    hH.mono' (hm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall (he g))
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  have eq (g) : B g φ = coeff n * ∫ ξ, J g ξ :=
    tendsto_nhds_unique (hb g χ hχ φ) (convergence_of_tested (component_amp hp g) φ hχ (hj g))
  simp_rw [eq]
  refine ⟨hi.integral_prod_left.const_mul _,?_⟩
  rw [integral_const_mul,integral_integral_swap hi]
  have e (ξ : E n) : (∫ g, J g ξ ∂μ) =
      ∫ z, tested (fun w => ∫ g, p g w ∂μ) φ ξ z := by
    let a (g : G) (z : Coordinate.Base n) := wave (z.1 - z.2) ξ * p g (z.1,z.2,ξ)
    have h : ContinuousOn (Function.uncurry a) (univ ×ˢ (kernelDomain V : Set (Coordinate.Base n))) := by
      have h₁ : Continuous (fun w : G × Coordinate.Base n => wave (w.2.1 - w.2.2) ξ) := by
        unfold wave dot
        fun_prop
      exact h₁.continuousOn.mul ((hp.1.joint []).comp
        (f := fun w : G × Coordinate.Base n => (w.1,w.2.1,w.2.2,ξ))
        (by fun_prop) (fun _ hw => ⟨trivial,hw.2.1,hw.2.2,trivial⟩))
    simpa only [kernelPairing,a,integral_const_mul,J,tested,mul_assoc,euclideanVolume]
      using! (pairing_mean μ h φ).2
  have hJ := hi.integral_prod_right
  change Integrable (fun ξ => ∫ g, J g ξ ∂μ) at hJ
  simp_rw [e] at hJ ⊢
  exact tendsto_nhds_unique (convergence_of_tested (mean_amplitude μ V.isOpen hp) φ hχ hJ)
    (ha χ hχ φ)
end Integration

open LiftAveraging.Parameter
section Assembly
variable {G : Type} [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  {T : G → E n → E n} {C D : G → E n → ℂ}
  {d d₁ : Sym n} {χ : E n → ℂ} {q : ℕ → Sym n}

/- Combine the distribution and smooth parts and identify the leading term on rays.
The spatial estimates used here are proved below and supplied in averageChange. -/
lemma assemble (L A : Kernel U) (k : Base n → ℂ)
    (ha : IsAmplitudeKernel (KernelLimit.left d) A)
    (he : ∀ φ, (L - A) φ = kernelPairing k φ)
    (hq : ClassicalExpansion U 1 d χ q)
    (hlead : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → d₁ (x,ξ) = q 0 (x,ξ))
    (hp : ∀ g, Patch V (T g)) (hm : ∀ g, MapsTo (T g) V U) (hi : ∀ g, InjOn (T g) V)
    (hc : ∀ g, ContDiffOn ℝ ∞ (C g) V) (hd : ∀ g, ContDiffOn ℝ ∞ (D g) V)
    (jt : Joint V T) (jc : Joint V C) (jd : Joint V D)
    (hk : SmoothFamily (kernelDomain V) (fun g => movedSmooth (T g) (C g) (D g) k))
    (hu : UniformAmplitude V 1 (fun g => movedAmp (T g) (C g) (D g) d))
    (hs : ∀ j, SmoothFamily ((V : Set _) ×ˢ (V : Set _) ×ˢ {ξ : E n | ξ ≠ 0})
      (fun g => movedAmp (T g) (C g) (D g) (q j)))
    (hr : ∀ N : ℕ, 0 < N → UniformAmplitude V (1 - N)
      (fun g w => movedAmp (T g) (C g) (D g) d w -
        ∑ j ∈ Finset.range N, χ w.2.2 * movedAmp (T g) (C g) (D g) (q j) w)) :
    ∃ N : Kernel V, IsClassicalPsi 1 N ∧
      (∀ v u : TestSpace V, ∃ v' u' : G → TestSpace U,
        (∀ g, Moves (T g) (fun x => C g x / (|(fderiv ℝ (T g) x).det| : ℝ)) v (v' g) ∧
          Moves (T g) (D g) u (u' g)) ∧
        Integrable (fun g => L (productTest (v' g) (u' g))) μ ∧
        N (productTest v u) = ∫ g, L (productTest (v' g) (u' g)) ∂μ) ∧
      ∀ x ∈ V, ∀ ξ : E n, ξ ≠ 0 →
        let p := fun g => C g x * D g x * d₁ (T g x, dualInv (fderiv ℝ (T g) x) ξ)
        Integrable p μ ∧ ∀ z, PrincipalAt N 1 x ξ z ↔ z = ∫ g, p g ∂μ := by
  let P := fun g => movedAmp (T g) (C g) (D g) d
  let Q := fun j g => movedAmp (T g) (C g) (D g) (q j)
  let R := fun g => movedSmooth (T g) (C g) (D g) k
  have hom (j : ℕ) (g : G) (x) (hx : x ∈ V) (y) (hy : y ∈ V) (ξ : E n) (hξ : ξ ≠ 0)
      (r : ℝ) (hr : 0 < r) :
      Q j g (x,y,r • ξ) = (r ^ ((1 : ℝ) - j) : ℝ) • Q j g (x,y,ξ) :=
    pull_homogeneous (hp g) (hm g) (hq.2.2.1 j).1
      (fun z => C g z.1 * D g z.2 * density false (T g) z) (z := (x,y)) ⟨hx,hy⟩ hξ hr
  have hcl := mean_classical μ V.isOpen hu hq.2.1 Q hs hom hr
  obtain ⟨B,hB,_⟩ := KernelLimit.distributionLimit hcl.1
  let S := ProperCalculus.smoothKernel V (fun z => ∫ g, R g z ∂μ)
  have hS (φ : KernelTest V) : S φ = kernelPairing (fun z => ∫ g, R g z ∂μ) φ :=
    ProperCalculus.smoothKernel_apply (LiftAveraging.Parameter.mean_smooth μ hk) φ
  have herr : IsSmoothingKernel (B + S - B) := by
    rw [add_sub_cancel_left]
    exact ⟨_,LiftAveraging.Parameter.mean_smooth μ hk,hS⟩
  have hlim : ∀ x ∈ V, ∀ ξ : E n, ξ ≠ 0 →
      Tendsto (ray 1 (fun z => ∫ g, P g (z.1,z.1,z.2) ∂μ) x ξ) atTop
        (𝓝 (∫ g, Q 0 g (x,x,ξ) ∂μ)) := by
    refine fun _ hx₀ _ hξ₀ => diagonal_ray (V := V) (p := fun w => ∫ g, P g w ∂μ)
      (q := fun w => ∫ g, Q 0 g w ∂μ) hq.2.1 ?_ ?_ hx₀ hξ₀
    · intro x hx ξ hξ r hpos
      simp_rw [fun g => hom 0 g x hx x hx ξ hξ r hpos]
      simp [integral_const_mul]
    have h := mean_amplitude μ V.isOpen (hr 1 Nat.one_pos)
    simp only [Nat.cast_one,sub_self,Finset.sum_range_one] at h
    apply amplitude_congr h
    intro w hw
    have hχ : Integrable (fun g => χ w.2.2 * Q 0 g w) μ := by
      by_cases hz : w.2.2 = 0
      · have hc0 : χ 0 = 0 := hq.2.1.2.1.self_of_nhds
        simp [hz,hc0]
      exact ((hs 0).integrable μ (x := w) ⟨hw.1,hw.2.1,hz⟩).const_mul _
    exact (integral_sub (hu.1.integrable μ hw) hχ).trans
      (congrArg (_ - ·) (integral_const_mul _ _)) |>.symm
  obtain ⟨hN,hz⟩ := reduce_mean (q := fun w => ∫ g, Q 0 g w ∂μ) hcl hB herr hlim
  refine ⟨B + S,hN,?_,?_⟩
  · intro v u
    choose v' hv using fun g => moves_output (hp g) (hm g) (hi g) (hc g) v
    choose u' hw using fun g => moves_exists (hp g) (hm g) (hi g) (hd g) u
    choose Y hY using fun g => (KernelLimit.distributionLimit (component_amp hu g)).exists
    have e (g) : L (productTest (v' g) (u' g)) =
        Y g (productTest v u) + kernelPairing (R g) (productTest v u) := by
      have e' := he (productTest (v' g) (u' g))
      change L (productTest (v' g) (u' g)) - A (productTest (v' g) (u' g)) = _ at e'
      rw [move_pair (hp g) (hi g) (hv g) (hw g),
        move_kernel (hp g) (hi g) (hv g) (hw g) ha (hY g) (component_amp hu g)] at e'
      exact (sub_eq_iff_eq_add.mp e').trans (add_comm _ _)
    obtain ⟨i₁,e₁⟩ := kernel_mean μ hu hY hB (productTest v u)
    obtain ⟨i₂,e₂⟩ := pairing_mean μ (f := R) (V := V) (hk.joint []) (productTest v u)
    refine ⟨v',u',fun g => ⟨hv g,hw g⟩,?_⟩
    simp_rw [e]
    refine ⟨i₁.add i₂,?_⟩
    rw [integral_add i₁ i₂,e₁,e₂]
    exact congrArg (B (productTest v u) + ·) (hS (productTest v u))
  · intro x hx ξ hξ
    refine ⟨principal_integrable μ ⟨χ,q,hq,hlead⟩ hp hm jt jc jd hx hξ,fun z => ?_⟩
    rw [hz x hx ξ hξ z]
    apply iff_of_eq
    apply congrArg (z = ·)
    apply integral_congr_ae
    filter_upwards with g
    have hn := diag_ne (hp g) hx
    have hne : dualInv (fderiv ℝ (T g) x) ξ ≠ 0 := by
      intro h
      have e := transpose_dualInv hn ξ
      rw [h,map_zero] at e
      exact hξ e.symm
    have hn' : (↑|(fderiv ℝ (T g) x).det| : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hn)
    simp [Q,movedAmp,weighted,coord,base,density,jac,meanDF_diag,hn',
      hlead _ (hm g hx) _ hne]
end Assembly

section Families
variable {G X Y Z : Type} [TopologicalSpace G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {W : Set X} {O : Set Y} {f : G → X → Y}

def word (l : List X) (f : X → Y) : X → Y :=
  l.foldr (fun v h x => fderiv ℝ h x v) f

structure Reg (W : Set X) (f : G → X → Y) : Prop where
  op : IsOpen W
  smooth : ∀ g, ContDiffOn ℝ ∞ (f g) W
  joint : Joint W f

def Jets (W : Set X) (f : G → X → Y) (k : ℕ) :=
  ∀ l : List X, l.length ≤ k → ContinuousOn
    (fun p : G × X => word l (f p.1) p.2) (univ ×ˢ W)

lemma Reg.jets (h : Reg W f) (k) : Jets W f k := fun l _ => h.joint l

lemma Reg.cont (h : Reg W f) :
    ContinuousOn (fun p : G × X => f p.1 p.2) (univ ×ˢ W) := h.joint []

lemma Reg.step (h : Reg W f) (v : X) : Reg W (fun g x => fderiv ℝ (f g) x v) := by
  refine ⟨h.op,fun g => ((h.smooth g).fderiv_of_isOpen h.op (by simp : ∞ + 1 ≤ ∞)).clm_apply
    contDiffOn_const,fun l => ?_⟩
  simpa only [List.foldr_append,List.foldr_cons,List.foldr_nil] using h.joint (l ++ [v])

lemma Reg.fixed (ho : IsOpen W) {a : X → Y} (ha : ContDiffOn ℝ ∞ a W) :
    Reg W (fun _ : G => a) := by
  have hs (l : List X) : ContDiffOn ℝ ∞ (word l a) W := by
    induction l with
    | nil => exact ha
    | cons v l ih => exact (ih.fderiv_of_isOpen ho (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiffOn_const
  exact ⟨ho,fun _ => ha,fun l => (hs l).continuousOn.comp continuousOn_snd (fun _ h => h.2)⟩

lemma word_congr (l : List X) {a b : X → Y} {x} (h : a =ᶠ[𝓝 x] b) :
    word l a x = word l b x := by
  induction l generalizing x with
  | nil => exact h.eq_of_nhds
  | cons v l ih =>
    have he : word l a =ᶠ[𝓝 x] word l b := h.eventuallyEq_nhds.mono fun _ ht => ih ht
    exact DFunLike.congr_fun he.fderiv_eq v

lemma Jets.congr {k} (h : Jets W f k) (ho : IsOpen W) {b : G → X → Y}
    (e : ∀ g, EqOn (b g) (f g) W) : Jets W b k := by
  intro l hl
  exact (h l hl).congr fun p hp => word_congr l
    ((e p.1).eventuallyEq_of_mem (ho.mem_nhds hp.2))

lemma jets_succ {k} (h : ContinuousOn (fun p : G × X => f p.1 p.2) (univ ×ˢ W))
    (hs : ∀ v, Jets W (fun g x => fderiv ℝ (f g) x v) k) : Jets W f (k+1) := by
  intro l hl
  induction l using List.reverseRecOn with
  | nil => exact h
  | append_singleton l v =>
    simpa only [word,List.foldr_append,List.foldr_cons,List.foldr_nil] using
      hs v l (by simpa using hl)

lemma Jets.step {k} (h : Jets W f (k+1)) (v : X) :
    Jets W (fun g x => fderiv ℝ (f g) x v) k := by
  intro l hl
  simpa only [word,List.foldr_append,List.foldr_cons,List.foldr_nil] using
    h (l ++ [v]) (by simpa using hl)

lemma Jets.pair {k} (h : Jets W f k) {b : G → X → Z} (hb : Jets W b k)
    (ho : IsOpen W) (hf : ∀ g, ContDiffOn ℝ ∞ (f g) W)
    (hd : ∀ g, ContDiffOn ℝ ∞ (b g) W) :
    Jets W (fun g x => (f g x,b g x)) k := by
  have hc : ContinuousOn (fun p : G × X => (f p.1 p.2,b p.1 p.2)) (univ ×ˢ W) :=
    (h [] (by simp)).prodMk (hb [] (by simp))
  induction k generalizing f b with
  | zero =>
    intro l hl
    simp at hl
    subst l
    exact hc
  | succ k ih =>
    apply jets_succ hc
    intro v
    have h₁ := fun g => ((hf g).fderiv_of_isOpen ho (by simp : ∞ + 1 ≤ ∞)).clm_apply
      (contDiffOn_const (c := v))
    have h₂ := fun g => ((hd g).fderiv_of_isOpen ho (by simp : ∞ + 1 ≤ ∞)).clm_apply
      (contDiffOn_const (c := v))
    apply (ih (h.step v) (hb.step v) h₁ h₂
      (((h.step v) [] (by simp)).prodMk ((hb.step v) [] (by simp)))).congr ho
    intro g x hx
    exact DFunLike.congr_fun ((((hf g).contDiffAt (ho.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt.prodMk (((hd g).contDiffAt (ho.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt).fderiv v

lemma Jets.post {k} (h : Jets W f k) (ho : IsOpen W) (hf : ∀ g, ContDiffOn ℝ ∞ (f g) W)
    {a : Y → Z} (hO : IsOpen O) (ha : ContDiffOn ℝ ∞ a O) (hm : ∀ g, MapsTo (f g) W O) :
    Jets W (fun g x => a (f g x)) k := by
  induction k generalizing Y Z with
  | zero =>
    intro l hl
    simp at hl
    subst l
    exact ha.continuousOn.comp (h [] (by simp)) (fun p hp => hm p.1 hp.2)
  | succ k ih =>
    apply jets_succ (ha.continuousOn.comp (h [] (by simp)) (fun p hp => hm p.1 hp.2))
    intro v
    have hl : Jets W f k := fun l h' => h l (by omega)
    have hg := hl.pair (h.step v) ho hf (fun g =>
      ((hf g).fderiv_of_isOpen ho (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiffOn_const)
    have he : ContDiffOn ℝ ∞ (fun z : Y × Y => fderiv ℝ a z.1 z.2) (O ×ˢ univ) :=
      ((ha.fderiv_of_isOpen hO (m := ∞) (by simp)).comp contDiffOn_fst
        (fun _ hz => hz.1)).clm_apply contDiffOn_snd
    apply (ih hg (fun g => (hf g).prodMk
      (((hf g).fderiv_of_isOpen ho (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiffOn_const))
      (hO.prod isOpen_univ) he (fun g x hx => ⟨hm g hx,trivial⟩)).congr ho
    intro g x hx
    exact DFunLike.congr_fun (fderiv_comp x
      ((ha.contDiffAt (hO.mem_nhds (hm g hx))).differentiableAt (by simp))
      (((hf g).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))) v

lemma Reg.pair (h : Reg W f) {b : G → X → Z} (hb : Reg W b) :
    Reg W (fun g x => (f g x,b g x)) :=
  ⟨h.op,fun g => (h.smooth g).prodMk (hb.smooth g),fun l =>
    ((h.jets l.length).pair (hb.jets _) h.op h.smooth hb.smooth) l le_rfl⟩

lemma Reg.post (h : Reg W f) {a : Y → Z} (hO : IsOpen O) (ha : ContDiffOn ℝ ∞ a O)
    (hm : ∀ g, MapsTo (f g) W O) : Reg W (fun g x => a (f g x)) :=
  ⟨h.op,fun g => ha.comp (h.smooth g) (hm g),fun l =>
    ((h.jets l.length).post h.op h.smooth hO ha hm) l le_rfl⟩

lemma Reg.map (h : Reg W f) {a : Y → Z} (ha : ContDiff ℝ ∞ a) :
    Reg W (fun g x => a (f g x)) := h.post isOpen_univ ha.contDiffOn (fun _ _ _ => trivial)

lemma word_map (ho : IsOpen W) (l : List X) (a : Y →L[ℝ] Z) {b : X → Y}
    (hb : ContDiffOn ℝ ∞ b W) : EqOn (word l (a ∘ b)) (a ∘ word l b) W := by
  induction l using List.reverseRecOn generalizing b with
  | nil => exact fun _ _ => rfl
  | append_singleton l v ih =>
    intro x hx
    simp only [word,List.foldr_append,List.foldr_cons,List.foldr_nil]
    have he : (fun y => fderiv ℝ (a ∘ b) y v) =ᶠ[𝓝 x] a ∘ (fun y => fderiv ℝ b y v) := by
      filter_upwards [ho.mem_nhds hx] with y hy
      exact DFunLike.congr_fun (a.hasFDerivAt.comp y
        ((hb.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt).fderiv v
    exact (word_congr l he).trans (ih ((hb.fderiv_of_isOpen ho
      (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiffOn_const) hx)

lemma Reg.deriv [FiniteDimensional ℝ X] (h : Reg W f) :
    Reg W (fun g => fderiv ℝ (f g)) := by
  have hs := fun g => (h.smooth g).fderiv_of_isOpen h.op (m := ∞) (by simp)
  refine ⟨h.op,hs,fun l => continuousOn_clm_apply.mpr fun v => ?_⟩
  exact ((h.step v).jets l.length l le_rfl).congr fun p hp =>
    (word_map h.op l (ContinuousLinearMap.apply ℝ Y v) (hs p.1) hp.2).symm

lemma Reg.comp [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {b : G → Y → Z} (h : Reg O b) (hf : Reg W f) (hm : ∀ g, MapsTo (f g) W O) :
    Reg W (fun g x => b g (f g x)) := by
  refine ⟨hf.op,fun g => (h.smooth g).comp (hf.smooth g) (hm g),?_⟩
  have hc : ContinuousOn (fun p : G × X => b p.1 (f p.1 p.2)) (univ ×ˢ W) :=
    h.cont.comp (continuousOn_fst.prodMk hf.cont) (fun p hp => ⟨trivial,hm p.1 hp.2⟩)
  suffices ∀ k, Jets W (fun g x => b g (f g x)) k from fun l => this l.length l le_rfl
  intro k
  induction k generalizing Z with
  | zero =>
    intro l hl
    simp at hl
    subst l
    exact hc
  | succ k ih =>
    apply jets_succ hc
    intro v
    have j := ih h.deriv (h.deriv.cont.comp (continuousOn_fst.prodMk hf.cont)
      (fun p hp => ⟨trivial,hm p.1 hp.2⟩))
    have hd := fun g => (h.deriv.smooth g).comp (hf.smooth g) (hm g)
    have hj := j.pair ((hf.step v).jets _) hf.op hd (hf.step v).smooth
    apply (hj.post hf.op (fun g => (hd g).prodMk ((hf.step v).smooth g)) isOpen_univ
      (show ContDiffOn ℝ ∞ (fun p : (Y →L[ℝ] Z) × Y => p.1 p.2) univ by fun_prop)
      (fun _ _ _ => trivial)).congr hf.op
    intro g x hx
    exact DFunLike.congr_fun (fderiv_comp x
      (((h.smooth g).contDiffAt (h.op.mem_nhds (hm g hx))).differentiableAt (by simp))
      (((hf.smooth g).contDiffAt (hf.op.mem_nhds hx)).differentiableAt (by simp))) v

lemma Reg.mul {a b : G → X → ℂ} (h : Reg W a) (hb : Reg W b) :
    Reg W (fun g x => a g x * b g x) :=
  (h.pair hb).map (show ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) by fun_prop)

lemma Reg.family {a : G → X → ℂ} (h : Reg W a) : SmoothFamily W a :=
  ⟨h.op,h.smooth,h.joint⟩

end Families

section Geometry
variable {G : Type} [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {T : G → E n → E n}

omit [FiniteDimensional ℝ Y] in
lemma Reg.segment {W : Set X} {O : Set (X × ℝ)} {f : G → X × ℝ → Y}
    (h : Reg O f) (ho : IsOpen W) (hs : W ×ˢ Icc (0 : ℝ) 1 ⊆ O) :
    Reg W (fun g x => ∫ r in Icc (0 : ℝ) 1, f g (x,r)) := by
  refine ⟨ho,fun g => average_smooth ho h.op hs (h.smooth g),?_⟩
  suffices ∀ k, Jets W (fun g x => ∫ r in Icc (0 : ℝ) 1, f g (x,r)) k from
    fun l => this l.length l le_rfl
  intro k
  induction k generalizing f with
  | zero =>
    intro l hl
    simp at hl
    subst l
    intro p hp
    apply ContinuousAt.continuousWithinAt
    obtain ⟨K,hK,hx,hsub⟩ := exists_compact_subset ho hp.2
    obtain ⟨C,hC⟩ := (isCompact_univ.prod (hK.prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).exists_bound_of_continuousOn
      (h.cont.mono (prod_mono (Subset.refl _) ((prod_mono hsub (Subset.refl _)).trans hs)))
    apply tendsto_integral_filter_of_dominated_convergence (F := fun p : G × X => fun r => f p.1 (p.2,r))
      (f := fun r => f p.1 (p.2,r)) (fun _ => C)
    · filter_upwards [continuous_snd.continuousAt (x := p) (ho.mem_nhds hp.2)] with q hq
      exact (slice_int hs (h.smooth q.1) hq).aestronglyMeasurable
    · filter_upwards [continuous_snd.continuousAt (x := p) (mem_interior_iff_mem_nhds.mp hx)] with q hq
      exact (ae_restrict_mem measurableSet_Icc).mono fun r hr => hC (q.1,q.2,r) ⟨trivial,hq,hr⟩
    · exact integrableOn_const isCompact_Icc.measure_ne_top
    · refine (ae_restrict_mem measurableSet_Icc).mono fun r hr => ?_
      have hc := h.cont.continuousAt ((isOpen_univ.prod h.op).mem_nhds
        (show (p.1,p.2,r) ∈ _ from ⟨trivial,hs ⟨hp.2,hr⟩⟩))
      exact hc.comp (f := fun q : G × X => (q.1,q.2,r)) (x := p) (by fun_prop)
  | succ k ih =>
    have h0 := ih h
    apply jets_succ (h0 [] (by simp))
    intro v
    apply (ih (h.step (v,0))).congr ho
    intro g x hx
    dsimp only
    rw [(average_deriv ho h.op hs (h.smooth g) hx).fderiv,
      ContinuousLinearMap.integral_apply (slice_int hs (baseD_smooth h.op (h.smooth g)) hx)]
    rfl

lemma reg_mean [Nonempty G] (hp : ∀ g, Patch V (T g)) (jt : Joint V T) :
    Reg (kernelDomain V) (fun g => meanDF (T g)) := by
  let l := fun w : Base n × ℝ => w.1.2 + w.2 • (w.1.1 - w.1.2)
  have hl : ContDiff ℝ ∞ l := by unfold l; fun_prop
  have ht : Reg (V : Set _) T := ⟨V.isOpen,fun g => (hp g).2.1,jt⟩
  have hs : (kernelDomain V : Set _) ×ˢ Icc (0 : ℝ) 1 ⊆ l ⁻¹' (V : Set _) := by
    intro w hw
    exact segment_mem (hp (Classical.arbitrary G)).1 (z := w.1) hw.1 (by rw [Set.uIcc_of_le zero_le_one]; exact hw.2)
  have hd := ht.deriv.comp (Reg.fixed (V.isOpen.preimage hl.continuous) hl.contDiffOn)
    (fun _ => mapsTo_preimage l (V : Set _))
  unfold meanDF
  simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact hd.segment (kernelDomain V).isOpen hs

variable [Nonempty G]

omit [Nonempty G] [CompactSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ X] in
lemma Reg.absDet {W : Set X} {a : G → X → EndR n} (h : Reg W a)
    (hn : ∀ g x, x ∈ W → (a g x).det ≠ 0) :
    Reg W (fun g x => (↑|(a g x).det| : ℂ)) := by
  have hd : ContDiff ℝ ∞ (fun A : EndR n => A.det) :=
    contDiffOn_univ.mp (det_smooth contDiffOn_id)
  exact ((h.map hd).post (isOpen_ne_fun continuous_id continuous_const)
    (contDiffOn_id.abs (fun _ hx => hx)) hn).map Complex.ofRealCLM.contDiff

structure Geometry (V : Opens (E n)) (T : G → E n → E n) : Prop where
  patch : ∀ g, Patch V (T g)
  reg : Reg (V : Set _) T
  mean : Reg (kernelDomain V) (fun g => meanDF (T g))
  dual : Reg (kernelDomain V) (fun g z => dualInv (meanDF (T g) z))

lemma geometry_of (hp : ∀ g, Patch V (T g)) (jt : Joint V T) : Geometry V T := by
  have h := reg_mean hp jt
  refine ⟨hp,⟨V.isOpen,fun g => (hp g).2.1,jt⟩,h,?_⟩
  have hd : ContDiff ℝ ∞ (fun A : EndR n => A.det) :=
    contDiffOn_univ.mp (det_smooth contDiffOn_id)
  have ho : IsOpen {A : EndR n | A.det ≠ 0} := isOpen_ne_fun hd.continuous continuous_const
  have hi : ContDiffOn ℝ ∞ (dualInv (n := n)) {A : EndR n | A.det ≠ 0} := by
    intro A hA
    obtain ⟨e,he⟩ := adjoint_equiv A hA
    have hc : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (transposeR n A) := by
      change ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (ContinuousLinearMap.adjoint A)
      rw [← he]
      exact contDiffAt_map_inverse _
    exact (hc.comp A (transposeR n).contDiff.contDiffAt).contDiffWithinAt
  exact h.post ho hi (fun g x hx => (hp g).2.2 x hx)
end Geometry

section Spatial
variable {G : Type} [TopologicalSpace G] {T : G → E n → E n}
  {C D : G → E n → ℂ}

lemma Reg.fst {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a : G → E n → Y} (h : Reg (V : Set _) a) :
    Reg (kernelDomain V : Set (Base n)) (fun g z => a g z.1) :=
  h.comp (Reg.fixed (kernelDomain V).isOpen contDiffOn_fst) (fun _ _ hz => hz.1)

lemma Reg.snd {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a : G → E n → Y} (h : Reg (V : Set _) a) :
    Reg (kernelDomain V : Set (Base n)) (fun g z => a g z.2) :=
  h.comp (Reg.fixed (kernelDomain V).isOpen contDiffOn_snd) (fun _ _ hz => hz.2)

lemma Geometry.jacobian (h : Geometry V T) :
    Reg (kernelDomain V : Set (Base n)) (fun g z => (↑|(fderiv ℝ (T g) z.2).det| : ℂ)) :=
  (h.reg.deriv.absDet (fun g _ hx => diag_ne (h.patch g) hx)).snd

lemma Geometry.smooth (h : Geometry V T) (hc : Reg (V : Set _) C) (hd : Reg (V : Set _) D)
    (hm : ∀ g, MapsTo (T g) V U) {k : Base n → ℂ} (hk : ContDiffOn ℝ ∞ k (kernelDomain U)) :
    SmoothFamily (kernelDomain V) (fun g => movedSmooth (T g) (C g) (D g) k) :=
  (((hc.fst.mul hd.snd).mul h.jacobian).mul ((h.reg.fst.pair h.reg.snd).post
    (kernelDomain U).isOpen hk (fun g _ hz => ⟨hm g hz.1,hm g hz.2⟩))).family

def weight (T : G → E n → E n) (C D : G → E n → ℂ) (g : G) (z : Base n) :=
  C g z.1 * D g z.2 * density false (T g) z

lemma Geometry.weight (h : Geometry V T) (hc : Reg (V : Set _) C) (hd : Reg (V : Set _) D) :
    Reg (kernelDomain V) (weight T C D) := by
  have hn := h.mean.absDet (fun g => (h.patch g).2.2)
  have hi : Reg (kernelDomain V) (fun g z => (↑|(meanDF (T g) z).det| : ℂ)⁻¹) :=
    hn.post (isOpen_ne_fun continuous_id continuous_const)
      (contDiffOn_id.inv (fun _ hz => hz)) (fun g z hz =>
        Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr ((h.patch g).2.2 z hz)))
  simpa only [weight,density,jac,Bool.false_eq_true,ite_false,div_eq_mul_inv] using!
    (hc.fst.mul hd.snd).mul (h.jacobian.mul hi)

lemma Geometry.coords (h : Geometry V T) :
    Reg (domain V) (fun g => coord (T g)) := by
  have a := h.reg.comp (Reg.fixed (domain_open V) contDiffOn_fst) (fun _ _ hz => hz.1)
  have b := h.dual.comp (Reg.fixed (domain_open V) (baseL n).contDiff.contDiffOn)
    (fun _ _ hz => ⟨hz.1,hz.2.1⟩)
  exact a.pair ((b.pair (Reg.fixed (domain_open V) (freqL n).contDiff.contDiffOn)).map
    (show ContDiff ℝ ∞ (fun z : EndR n × E n => z.1 z.2) by fun_prop))
end Spatial

section Estimates
open KernelLimit (rho_pos)
variable {G : Type} [TopologicalSpace G] {T : G → E n → E n} {m : ℝ}
  {p : G → Amplitude n}

/- Parameter version of AN19 Coordinate.Order. All generators use a common order
and all spatial coefficients have jointly continuous derivatives. -/
inductive UniformOrder (V : Opens (E n)) (T : G → E n → E n) : ℝ → (G → Amplitude n) → Prop
  | zero (m : ℝ) : UniformOrder V T m 0
  | smooth {c : G → Base n → ℂ} (hc : Reg (kernelDomain V) c) :
      UniformOrder V T 0 (fun g w => c g (base w))
  | linear {L : G → Base n → E n →L[ℝ] ℂ} (hl : Reg (kernelDomain V) L) :
      UniformOrder V T 1 (fun g w => L g (base w) w.2.2)
  | pull {U : Set (E n)} {a : Sym n} {m : ℝ} (hf : ∀ g, MapsTo (T g) V U) (ha : IsSymbol U m a) :
      UniformOrder V T m (fun g => a ∘ coord (T g))
  | add {m : ℝ} {a b} : UniformOrder V T m a → UniformOrder V T m b → UniformOrder V T m (a+b)
  | mul {m k : ℝ} {a b} : UniformOrder V T m a → UniformOrder V T k b → UniformOrder V T (m+k) (a*b)
  | congr {m : ℝ} {a b} : UniformOrder V T m a → (∀ g, EqOn (a g) (b g) (domain V)) →
      UniformOrder V T m b

lemma UniformOrder.single (hp : UniformOrder V T m p) (g : G) :
    Coordinate.Order V (T g) m (p g) := by
  induction hp with
  | zero => exact .zero _
  | smooth h => exact .smooth (h.smooth g)
  | linear h => exact .linear (h.smooth g)
  | pull h ha => exact .pull (h g) ha
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j
  | congr _ e i => exact i.congr (e g)

lemma UniformOrder.sum {ι : Type} (s : Finset ι) {a : ι → G → Amplitude n}
    (ha : ∀ i, UniformOrder V T m (a i)) : UniformOrder V T m (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using UniformOrder.zero (V := V) (T := T) m
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact .add (ha i) ih

lemma uniform_pull (h : Geometry V T) {v : Arg n} {d : ℝ} (hv : Direction v d)
    {W : Set (E n)} {a : Sym n} (hf : ∀ g, MapsTo (T g) V W) (ha : IsSymbol W m a) :
    UniformOrder V T (m-d) (fun g => Dv v (a ∘ coord (T g))) := by
  have fst (i : Fin n) : UniformOrder V T (0-d)
      (fun g w => ((fderiv ℝ (coord (T g)) w v).1 i : ℂ)) := by
    rcases hv with ⟨rfl,_⟩|⟨rfl,he⟩
    · rw [sub_zero]
      apply (UniformOrder.smooth ((h.reg.step v.1).fst.map (evalC i).contDiff)).congr
      intro g w hw
      dsimp only
      rw [coord_deriv (h.patch g) hw]
      rfl
    · apply (UniformOrder.zero _).congr
      intro g w hw
      have hf : v.1 = 0 := congrArg Prod.fst he
      simp [coord_deriv (h.patch g) hw,hf]
  have snd (i : Fin n) : UniformOrder V T (1-d)
      (fun g w => ((fderiv ℝ (coord (T g)) w v).2 i : ℂ)) := by
    rcases hv with ⟨rfl,he⟩|⟨rfl,he⟩
    · rw [sub_zero]
      apply (UniformOrder.linear ((h.dual.step (base v)).map
        (show ContDiff ℝ ∞ (fun A : EndR n => (evalC i).comp A) by fun_prop))).congr
      intro g w hw
      dsimp only
      rw [coord_deriv (h.patch g) hw,he,map_zero,zero_add]
      rfl
    · rw [sub_self]
      apply (UniformOrder.smooth (h.dual.map
        (show ContDiff ℝ ∞ (fun A : EndR n => evalC i (A v.2.2)) by fun_prop))).congr
      intro g w hw
      dsimp only
      rw [coord_deriv (h.patch g) hw,he,map_zero,zero_apply,add_zero]
      rfl
  have ax := UniformOrder.sum Finset.univ fun i =>
    (fst i).mul (UniformOrder.pull hf (deriv_symbols ha i).1)
  have ay := UniformOrder.sum Finset.univ fun i =>
    (snd i).mul (UniformOrder.pull hf (deriv_symbols ha i).2)
  rw [show 0-d+m = m-d by ring] at ax
  rw [show 1-d+(m-1) = m-d by ring] at ay
  apply (ax.add ay).congr
  intro g w hw
  have hm : coord (T g) w ∈ W ×ˢ univ := ⟨hf g hw.1,trivial⟩
  have hd := (ha.2.1.contDiffAt ((ha.1.prod isOpen_univ).mem_nhds hm)).differentiableAt (by simp)
  have hc := ((coord_smooth (h.patch g)).contDiffAt ((domain_open V).mem_nhds hw)).differentiableAt (by simp)
  unfold Dv
  rw [fderiv_comp w hd hc,ContinuousLinearMap.comp_apply,decompose]
  simp only [Pi.add_apply,Finset.sum_apply,Pi.mul_apply,Function.comp_apply]

lemma UniformOrder.derivative (hp : UniformOrder V T m p) (h : Geometry V T)
    {v : Arg n} {d : ℝ} (hv : Direction v d) :
    UniformOrder V T (m-d) (fun g => Dv v (p g)) := by
  have diff {k : ℝ} {a} (ha : UniformOrder V T k a) (g) {w : Arg n} (hw : w ∈ domain V) :=
    (((ha.single g).regular (h.patch g)).contDiffAt ((domain_open V).mem_nhds hw)).differentiableAt (by simp)
  induction hp with
  | zero => apply (UniformOrder.zero _).congr; intro g w hw; simp [Dv]
  | @smooth c hc =>
    have he (g) (w : Arg n) (hw : w ∈ domain V) :
        Dv v (fun y => c g (base y)) w = fderiv ℝ (c g) (base w) (base v) := by
      have hd := ((hc.smooth g).contDiffAt ((kernelDomain V).isOpen.mem_nhds
        (show base w ∈ kernelDomain V from ⟨hw.1,hw.2.1⟩))).differentiableAt (by simp)
      exact DFunLike.congr_fun (hd.hasFDerivAt.comp w (baseL n).hasFDerivAt).fderiv v
    rcases hv with ⟨rfl,_⟩|⟨rfl,hv⟩
    · rw [sub_zero]
      exact (UniformOrder.smooth (hc.step (base v))).congr fun g w hw => (he g w hw).symm
    · apply (UniformOrder.zero _).congr
      intro g w hw
      rw [he g w hw,hv,map_zero]; rfl
  | @linear L hl =>
    rcases hv with ⟨rfl,hv⟩|⟨rfl,hv⟩
    · rw [sub_zero]
      apply (UniformOrder.linear (hl.step (base v))).congr
      intro g w hw
      unfold Dv
      rw [linear_deriv (hl.smooth g) hw,hv,map_zero,zero_add]
    · rw [sub_self]
      apply (UniformOrder.smooth (hl.map (ContinuousLinearMap.apply ℝ ℂ v.2.2).contDiff)).congr
      intro g w hw
      unfold Dv
      rw [linear_deriv (hl.smooth g) hw,hv,map_zero,zero_apply,add_zero]
      rfl
  | pull hf ha => exact uniform_pull h hv hf ha
  | add ha hb ia ib =>
    apply (ia.add ib).congr
    intro g w hw
    simp only [Dv,Pi.add_apply,fderiv_add (diff ha g hw) (diff hb g hw),add_apply]
  | @mul m k a b ha hb ia ib =>
    have ax := ia.mul hb
    have ay := ha.mul ib
    rw [show m-d+k=m+k-d by ring] at ax
    rw [show m+(k-d)=m+k-d by ring] at ay
    apply (ax.add ay).congr
    intro g w hw
    simp [Dv,fderiv_mul (diff ha g hw) (diff hb g hw),mul_comm,add_comm]
  | congr _ he ih =>
    apply ih.congr
    intro g w hw
    exact DFunLike.congr_fun (((he g).eventuallyEq_of_mem
      ((domain_open V).mem_nhds hw)).fderiv (𝕜 := ℝ)).eq_of_nhds v

lemma UniformOrder.word (hp : UniformOrder V T m p) (h : Geometry V T)
    (l : List (Arg n)) {d : ℝ} (hv : ∀ v ∈ l, Direction v d) :
    UniformOrder V T (m - l.length * d) (fun g => partials l (p g)) := by
  induction l with
  | nil => simpa [partials] using hp
  | cons v l ih =>
    have hd := (ih (fun w hw => hv w (by simp [hw]))).derivative h (hv v (by simp))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,
      show m - ((l.length : ℝ) + 1)*d = m-l.length*d-d by ring]
    exact hd

variable [CompactSpace G]

lemma Geometry.compare (h : Geometry V T) {K : Set (Base n)}
    (hs : K ⊆ (kernelDomain V : Set _)) (hk : IsCompact K) (m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ∀ z ∈ K, ∀ ζ, rho (dualInv (meanDF (T g) z) ζ) ^ m ≤ C * rho ζ ^ m := by
  have sub := prod_mono (Subset.refl (univ : Set G)) hs
  obtain ⟨A,hA⟩ := (isCompact_univ.prod hk).exists_bound_of_continuousOn (h.dual.cont.mono sub)
  obtain ⟨B,hB⟩ := (isCompact_univ.prod hk).exists_bound_of_continuousOn
    ((transposeR n).continuous.comp_continuousOn (h.mean.cont.mono sub))
  let C := max 1 (max A B)
  have hc : 1 ≤ C := le_max_left _ _
  have hp := zero_lt_one.trans_le hc
  refine ⟨C ^ |m|,by positivity,fun g z hz ζ => ?_⟩
  let η := dualInv (meanDF (T g) z) ζ
  rcases le_total 0 m with hm | hm
  · rw [abs_of_nonneg hm, ← Real.mul_rpow hp.le (rho_pos ζ).le]
    exact Real.rpow_le_rpow (rho_pos η).le (rho_linear hc
      ((hA (g,z) ⟨trivial,hz⟩).trans ((le_max_left A B).trans (le_max_right _ _))) ζ) hm
  · have hb := rho_linear hc ((hB (g,z) ⟨trivial,hz⟩).trans
      ((le_max_right A B).trans (le_max_right _ _))) η
    change rho (transposeR n (meanDF (T g) z) η) ≤ C * rho η at hb
    rw [show transposeR n (meanDF (T g) z) η = ζ from
      transpose_dualInv ((h.patch g).2.2 z (hs hz)) ζ] at hb
    have he := Real.rpow_le_rpow (rho_pos ζ).le hb (neg_nonneg.mpr hm)
    rw [Real.mul_rpow hp.le (rho_pos η).le, Real.rpow_neg (rho_pos η).le,
      Real.rpow_neg (rho_pos ζ).le] at he
    rw [abs_of_nonpos hm]
    have hη := Real.rpow_pos_of_pos (rho_pos η) m
    have hζ := Real.rpow_pos_of_pos (rho_pos ζ) m
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hζ hη, one_mul] at he
    exact he

lemma UniformOrder.bound (hp : UniformOrder V T m p) (h : Geometry V T) {K : Set (Base n)}
    (hs : K ⊆ (kernelDomain V : Set _)) (hk : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ∀ z ∈ K, ∀ ζ, ‖p g (z.1,z.2,ζ)‖ ≤ C * rho ζ ^ m := by
  have sub := prod_mono (Subset.refl (univ : Set G)) hs
  have compact := (isCompact_univ (X := G)).prod hk
  induction hp with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | smooth hc =>
    obtain ⟨C,hC⟩ := compact.exists_bound_of_continuousOn (hc.cont.mono sub)
    exact ⟨|C|,abs_nonneg _,fun g z hz ζ => by
      simpa [base] using (hC (g,z) ⟨trivial,hz⟩).trans (le_abs_self _)⟩
  | linear hl =>
    obtain ⟨C,hC⟩ := compact.exists_bound_of_continuousOn (hl.cont.mono sub)
    refine ⟨|C|,abs_nonneg _,fun g z hz ζ => ?_⟩
    rw [Real.rpow_one]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      ((hC (g,z) ⟨trivial,hz⟩).trans (le_abs_self _))
      (Real.le_sqrt_of_sq_le (by simp)) (norm_nonneg _) (abs_nonneg _))
  | @pull W a k hf ha =>
    let X := fun w : G × Base n => T w.1 w.2.1
    have hx := compact.image_of_continuousOn (h.reg.fst.cont.mono sub)
    obtain ⟨A,hA,ha'⟩ := ha.2.2 (X '' (univ ×ˢ K))
      (image_subset_iff.mpr fun w hw => hf w.1 (hs hw.2).1) hx 0 0
    have he : coords (0 : MI n) = [] := by simp [coords]
    simp only [mixed,he,partials,List.map_nil,List.nil_append,List.foldr_nil,Pi.zero_apply,
      Finset.sum_const_zero,Nat.cast_zero,sub_zero] at ha'
    obtain ⟨B,hB,hb⟩ := h.compare hs hk k
    refine ⟨A * B,mul_nonneg hA hB,fun g z hz ζ => ?_⟩
    rw [mul_assoc]
    exact (ha' _ ⟨(g,z),⟨trivial,hz⟩,rfl⟩ _).trans (mul_le_mul_of_nonneg_left (hb g z hz ζ) hA)
  | add _ _ ha hb =>
    obtain ⟨A,hA,ha⟩ := ha
    obtain ⟨B,hB,hb⟩ := hb
    refine ⟨A+B,add_nonneg hA hB,fun g z hz ζ => ?_⟩
    simp only [Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ha g z hz ζ) (hb g z hz ζ))
  | mul _ _ ha hb =>
    obtain ⟨A,hA,ha⟩ := ha
    obtain ⟨B,hB,hb⟩ := hb
    refine ⟨A*B,mul_nonneg hA hB,fun g z hz ζ => ?_⟩
    simp only [Pi.mul_apply,norm_mul,Real.rpow_add (rho_pos ζ)]
    rw [mul_mul_mul_comm]
    exact mul_le_mul (ha g z hz ζ) (hb g z hz ζ) (norm_nonneg _) ((norm_nonneg _).trans (ha g z hz ζ))
  | congr _ he ha =>
    obtain ⟨C,hC,ha⟩ := ha
    refine ⟨C,hC,fun g z hz ζ => ?_⟩
    rw [← he g (show (z.1,z.2,ζ) ∈ domain V from ⟨(hs hz).1,(hs hz).2,trivial⟩)]
    exact ha g z hz ζ

lemma UniformOrder.amplitude (hp : UniformOrder V T m p) (h : Geometry V T)
    (hj : SmoothFamily (domain V) p) : UniformAmplitude V m p := by
  refine ⟨hj,?_⟩
  intro K hs hk L ht hl α γ β
  let x := (coords α).map (fun v => (v,(0 : E n),(0 : E n)))
  let y := (coords γ).map (fun v => ((0 : E n),v,(0 : E n)))
  let ξ := (coords β).map (fun v => ((0 : E n),(0 : E n),v))
  have hd := hp.word h ξ (d := 1) (by
    intro v hv
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    exact .inr ⟨rfl,rfl⟩)
  have hh := hd.word h (x ++ y) (d := 0) (by
    intro v hv
    apply Or.inl
    refine ⟨rfl,?_⟩
    rcases List.mem_append.mp hv with hv|hv <;>
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv <;> rfl)
  have he : ξ.length = ∑ i, β i := by
    simp [ξ,coords,List.length_flatMap,← List.sum_toFinset _ (List.nodup_finRange n)]
  simp only [mul_zero,sub_zero,mul_one,he] at hh
  obtain ⟨C,hC,ha⟩ := hh.bound h (prod_mono hs ht) (hk.prod hl)
  refine ⟨C,hC,fun g t ht s hs ζ => ?_⟩
  simpa only [partials,List.foldr_append,x,y,ξ] using ha g (t,s) ⟨ht,hs⟩ ζ

/- At high frequency both cutoffs equal one. On the remaining compact frequency
ball the derivatives divided by the desired weight are bounded by continuity. -/
lemma transfer_high (h : Geometry V T) (hj : Reg (domain V) p)
    {q : G → Amplitude n} (hq : UniformAmplitude V m q) (R : ℝ)
    (he : ∀ g, ∀ w ∈ domain V, R < ‖w.2.2‖ → R < ‖(coord (T g) w).2‖ → p g w = q g w) :
    UniformAmplitude V m p := by
  refine ⟨hj.family,?_⟩
  intro K hs hk L ht hl α γ β
  obtain ⟨C,hC,hb⟩ := hq.2 K hs hk L ht hl α γ β
  let l := (coords α).map (fun v => (v,(0 : E n),(0 : E n))) ++
    (coords γ).map (fun v => ((0 : E n),v,(0 : E n))) ++
    (coords β).map (fun v => ((0 : E n),(0 : E n),v))
  let s := m - (∑ i, β i : ℕ)
  have hc := hj.family.joint l
  have hw : Continuous (fun w : G × Arg n => rho w.2.2.2 ^ s) := by
    have hρ : Continuous (fun w : G × Arg n => rho w.2.2.2) := by unfold rho; fun_prop
    exact hρ.rpow_const fun _ => Or.inl (rho_pos _).ne'
  have hsub : (K ×ˢ L) ⊆ (kernelDomain V : Set _) := prod_mono hs ht
  obtain ⟨A,hA⟩ := (isCompact_univ.prod (hk.prod hl)).exists_bound_of_continuousOn
    ((transposeR n).continuous.comp_continuousOn (h.mean.cont.mono (prod_mono (Subset.refl _) hsub)))
  let M := max R (|A| * |R|)
  obtain ⟨D,hd⟩ := (isCompact_univ.prod (hk.prod (hl.prod
    (isCompact_closedBall (0 : E n) M)))).exists_bound_of_continuousOn
    ((hc.norm.div hw.continuousOn (fun w _ => (Real.rpow_pos_of_pos (rho_pos w.2.2.2) s).ne')).mono
      (prod_mono (Subset.refl _) (prod_mono hs (prod_mono ht (subset_univ _)))))
  refine ⟨max C D,hC.trans (le_max_left _ _),fun g t ht' u hu ζ => ?_⟩
  have hpos := Real.rpow_pos_of_pos (rho_pos ζ) s
  rw [← div_le_iff₀ hpos]
  let w := (t,u,ζ)
  have hm : w ∈ domain V := ⟨hs ht',ht hu,trivial⟩
  by_cases hr : M < ‖ζ‖
  · have hη : R < ‖(coord (T g) w).2‖ := by
      by_contra! hh
      have htζ := (transposeR n (meanDF (T g) (t,u))).le_opNorm ((coord (T g) w).2)
      have eq : transposeR n (meanDF (T g) (t,u)) ((coord (T g) w).2) = ζ :=
        transpose_dualInv ((h.patch g).2.2 (t,u) ⟨hs ht',ht hu⟩) ζ
      rw [eq] at htζ
      exact (not_le.mpr hr) ((htζ.trans (mul_le_mul
        ((hA (g,t,u) ⟨trivial,ht',hu⟩).trans (le_abs_self _)) (hh.trans (le_abs_self _))
        (norm_nonneg _) (abs_nonneg _))).trans (le_max_right _ _))
    have h1 : R < ‖w.2.2‖ := (le_max_left _ _).trans_lt hr
    have h2 := (coord_smooth (h.patch g)).continuousOn.continuousAt ((domain_open V).mem_nhds hm)
    have heq : p g =ᶠ[𝓝 w] q g := by
      have hz : ContinuousAt (fun v : Arg n => ‖v.2.2‖) w := by fun_prop
      filter_upwards [(domain_open V).mem_nhds hm,hz.eventually (lt_mem_nhds h1),
        h2.snd.norm.eventually (lt_mem_nhds hη)] with v hv hv1 hv2
      exact he g v hv hv1 hv2
    change ‖partials l (p g) w‖ / _ ≤ _
    rw [partials_eq l heq]
    exact le_max_of_le_left ((div_le_iff₀ hpos).mpr (hb g t ht' u hu ζ))
  · exact le_max_of_le_right ((le_abs_self _).trans (hd (g,t,u,ζ)
      ⟨trivial,ht',hu,by simpa [Metric.mem_closedBall] using le_of_not_gt hr⟩))
end Estimates

section Expansion
variable {G : Type} [TopologicalSpace G] {T : G → E n → E n}
  {a : G → Base n → ℂ} {d : Sym n} {m : ℝ}

def punctured (V : Opens (E n)) := (V : Set (E n)) ×ˢ (V : Set (E n)) ×ˢ {ξ : E n | ξ ≠ 0}

lemma punctured_open (V : Opens (E n)) : IsOpen (punctured V) :=
  V.isOpen.prod (V.isOpen.prod isOpen_ne)

lemma Reg.restrict {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : G → X → Y} {W O : Set X}
    (h : Reg W f) (ho : IsOpen O) (hs : O ⊆ W) : Reg O f :=
  ⟨ho,fun g => (h.smooth g).mono hs,fun l => (h.joint l).mono (prod_mono (Subset.refl _) hs)⟩

lemma reg_weighted (h : Geometry V T) (ha : Reg (kernelDomain V) a)
    (hm : ∀ g, MapsTo (T g) V U) (hd : IsSymbol U m d) :
    Reg (domain V) (fun g => weighted (T g) (a g) d) :=
  (ha.comp (Reg.fixed (domain_open V) (baseL n).contDiff.contDiffOn)
    (fun _ _ hw => ⟨hw.1,hw.2.1⟩)).mul
    (h.coords.post (U.isOpen.prod isOpen_univ) hd.2.1 (fun g _ hw => ⟨hm g hw.1,trivial⟩))

lemma uniform_weighted [CompactSpace G] (h : Geometry V T) (ha : Reg (kernelDomain V) a)
    (hm : ∀ g, MapsTo (T g) V U) (hd : IsSymbol U m d) :
    UniformAmplitude V m (fun g => weighted (T g) (a g) d) := by
  have ho := (UniformOrder.smooth ha).mul (UniformOrder.pull hm hd)
  rw [zero_add] at ho
  exact ho.amplitude h (reg_weighted h ha hm hd).family

lemma reg_hom (h : Geometry V T) (ha : Reg (kernelDomain V) a)
    (hm : ∀ g, MapsTo (T g) V U) (hd : ContDiffOn ℝ ∞ d ((U : Set _) ×ˢ {ξ | ξ ≠ 0})) :
    Reg (punctured V) (fun g => weighted (T g) (a g) d) := by
  have hco := h.coords.restrict (punctured_open V) (fun _ hw => ⟨hw.1,hw.2.1,trivial⟩)
  refine (ha.comp (Reg.fixed (punctured_open V) (baseL n).contDiff.contDiffOn)
    (fun _ _ hw => ⟨hw.1,hw.2.1⟩)).mul (hco.post (U.isOpen.prod isOpen_ne) hd ?_)
  intro g w hw
  refine ⟨hm g hw.1,?_⟩
  change dualInv (meanDF (T g) (base w)) w.2.2 ≠ 0
  intro hz
  have e := transpose_dualInv ((h.patch g).2.2 (base w) ⟨hw.1,hw.2.1⟩) w.2.2
  rw [hz,map_zero] at e
  exact hw.2.2 e.symm

lemma reg_cut {χ : E n → ℂ} (hc : SymbolCutoff χ) {p : G → Amplitude n}
    (h : Reg (punctured V) p) :
    Reg (domain V) (fun g w => χ w.2.2 * p g w) := by
  let b := fun g (w : Arg n) => χ w.2.2 * p g w
  have hh : Reg (punctured V) b :=
    (Reg.fixed (punctured_open V) (hc.1.comp (freqL n).contDiff).contDiffOn).mul h
  have hz (w : Arg n) (hw : w.2.2 = 0) : ∀ᶠ y in 𝓝 w, ∀ g, b g y = 0 := by
    have ht : Tendsto (fun y : Arg n => y.2.2) (𝓝 w) (𝓝 0) := by
      rw [← hw]
      exact (show Continuous (fun y : Arg n => y.2.2) by fun_prop).continuousAt
    filter_upwards [ht.eventually hc.2.1] with y hy
    simp [b,hy]
  refine ⟨domain_open V,fun g w hw => ?_,fun l => ?_⟩
  · apply ContDiffAt.contDiffWithinAt
    by_cases he : w.2.2 = 0
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        ((hz w he).mono fun _ hy => hy g)
    exact (hh.smooth g).contDiffAt ((punctured_open V).mem_nhds ⟨hw.1,hw.2.1,he⟩)
  · intro z hZ
    apply ContinuousAt.continuousWithinAt
    by_cases he : z.2.2.2 = 0
    · apply (continuousAt_const (y := word l (fun _ => (0 : ℂ)) z.2)).congr_of_eventuallyEq
      have e : ∀ᶠ y in 𝓝 z.2, ∀ g, b g =ᶠ[𝓝 y] (fun _ => 0) :=
        (hz z.2 he).eventually_nhds.mono fun _ hy g => hy.mono fun _ ht => ht g
      filter_upwards [continuous_snd.continuousAt (x := z) e] with y hy
      change ∀ g, b g =ᶠ[𝓝 y.2] (fun _ => 0) at hy
      rw [show word l (fun _ => (0 : ℂ)) z.2 = word l (fun _ => (0 : ℂ)) y.2 by
        induction l using List.reverseRecOn with
        | nil => rfl
        | append_singleton l v ih =>
          simp only [word,List.foldr_append,List.foldr_cons,List.foldr_nil,fderiv_const_apply,
            zero_apply]
          exact ih]
      exact word_congr l (hy y.1)
    exact (hh.joint l).continuousAt ((isOpen_univ.prod (punctured_open V)).mem_nhds
      ⟨trivial,hZ.2.1,hZ.2.2.1,he⟩)

lemma reg_sum (s : Finset ℕ) {p : ℕ → G → Amplitude n}
    (h : ∀ j, Reg (domain V) (p j)) :
    Reg (domain V) (fun g w => ∑ j ∈ s, p j g w) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Reg.fixed (domain_open V) contDiffOn_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((h i).pair ih).map (show ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 + z.2) by fun_prop)

lemma uniform_remainder [CompactSpace G] (h : Geometry V T) (ha : Reg (kernelDomain V) a)
    (hm : ∀ g, MapsTo (T g) V U) {χ : E n → ℂ} {q : ℕ → Sym n}
    (hd : ClassicalExpansion U m d χ q) (N : ℕ) (hn : 0 < N) :
    UniformAmplitude V (m - N) (fun g w => weighted (T g) (a g) d w -
      ∑ j ∈ Finset.range N, χ w.2.2 * weighted (T g) (a g) (q j) w) := by
  obtain ⟨R,hR⟩ := hd.2.1.2.2
  refine transfer_high h ?_ (uniform_weighted h ha hm (hd.2.2.2 N hn)) R ?_
  · have hs := reg_sum (Finset.range N) fun j =>
      reg_cut hd.2.1 (reg_hom h ha hm (hd.2.2.1 j).2)
    exact ((reg_weighted h ha hm hd.1).pair hs).map
      (show ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 - z.2) by fun_prop)
  · intro g w _ hw ht
    simp [weighted,remainderSym,hR _ ht,hR _ hw,mul_sub,Finset.mul_sum]
end Expansion

theorem averageChange : Spec.averageChange := by
  intro n U V L d d₁ _ hL _ hpr G _ _ _ _ _ _ μ _ T C D hp hm hi hc hd jt jc jd
  obtain ⟨_,A,hA,k,hk,he⟩ := hL
  obtain ⟨χ,q,hq,hl⟩ := hpr
  have := nonempty_of_isProbabilityMeasure μ
  have h := geometry_of hp jt
  have cr : Reg (V : Set _) C := ⟨V.isOpen,hc,jc⟩
  have dr : Reg (V : Set _) D := ⟨V.isOpen,hd,jd⟩
  have hw := h.weight cr dr
  exact assemble μ L A k hA he hq hl hp hm hi hc hd jt jc jd
    (h.smooth cr dr hm hk) (uniform_weighted h hw hm hq.1)
    (fun j => (reg_hom h hw hm (hq.2.2.1 j).2).family)
    (uniform_remainder h hw hm hq)

end IndexGeometry.GEO12.LiftMeanCoordinate
end
