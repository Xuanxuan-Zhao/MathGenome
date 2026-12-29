import MathGenome.Internal.FourierSobolev.P102.U2.Young
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.DetectorConstruction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactTransform
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevEmbedding

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LocalMapping
noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.DetectorConstruction
open KernelLimit AmplitudeReduction CompactSymbolTransform
variable {n : ℕ} {U : Opens (E n)} {γ : E n → ℂ}

def full (b : TestSpace U) (γ : E n → ℂ) : Sym n := fun z => b z.1 * γ z.2

def amp (b c : TestSpace U) (γ : E n → ℂ) : Amplitude n :=
  fun w => (b w.1 * c w.2.1) * γ w.2.2

theorem Multiplier.onDomain (h : Multiplier γ) (U : Opens (E n)) :
    IsSymbol U 0 (fun z => γ z.2) :=
  ⟨U.isOpen, h.2.1.mono (Set.prod_mono (Set.subset_univ _) (Set.Subset.refl _)),
   fun K _ => h.2.2 K (Set.subset_univ _)⟩

theorem amp_good (b c : TestSpace U) (h : Multiplier γ) :
    IsAmplitude U 0 (amp b c γ) :=
  scale_amp (b := fun z => b z.1 * c z.2)
    ((b.contDiff.comp contDiff_fst).mul (c.contDiff.comp contDiff_snd))
    (leftAmplitude (h.onDomain U))

theorem hasSymbol (b c : TestSpace U) (h : Multiplier γ)
    (hc : ∀ x ∈ tsupport b, ∀ᶠ y in 𝓝 x, c y = 1)
    {K : Kernel U} (hk : IsAmplitudeKernel (amp b c γ) K)
    (ha : IsSymbol U 0 (full b γ)) : HasLocalLeftSymbol U 0 K (full b γ) := by
  obtain ⟨L,hL,_⟩ := distributionLimit (U := U) (leftAmplitude ha)
  refine ⟨K, ⟨le_rfl, fun _ => rfl⟩, ha, L, hL, ?_⟩
  let d : E n × E n → ℂ := fun z => b z.1 * (c z.2 - 1)
  have hd : ContDiff ℝ ∞ d :=
    (b.contDiff.comp contDiff_fst).mul ((c.contDiff.comp contDiff_snd).sub contDiff_const)
  let p := scaleBase d (left (fun z => γ z.2))
  have hp : IsAmplitude U 0 p := scale_amp hd (leftAmplitude (h.onDomain U))
  apply remove_away (amp_good b c h) hp hk
  · have eq : amp b c γ - p = left (full b γ) := by
      funext w
      change b w.1 * c w.2.1 * γ w.2.2 - b w.1 * (c w.2.1 - 1) * γ w.2.2 = b w.1 * γ w.2.2
      ring
    rw [eq]
    exact hL
  intro x _
  apply notMem_closure_iff_nhdsWithin_eq_bot.mpr
  rw [nhdsWithin, Filter.inf_principal_eq_bot]
  by_cases hx : x ∈ tsupport b
  · filter_upwards [continuous_snd.continuousAt.eventually (hc x hx)] with z hz
    rintro ⟨ξ,hξ⟩
    apply hξ
    change b z.1 * (c z.2 - 1) * γ ξ = 0
    simp [show c z.2 = 1 from hz]
  · filter_upwards [continuous_fst.continuousAt.eventually
      ((isClosed_tsupport b).isOpen_compl.eventually_mem hx)] with z hz
    rintro ⟨ξ,hξ⟩
    apply hξ
    change b z.1 * (c z.2 - 1) * γ ξ = 0
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]

theorem support_bound (b c : TestSpace U) {K : Kernel U}
    (hk : IsAmplitudeKernel (amp b c γ) K) :
    kernelSupport K ⊆ tsupport b ×ˢ tsupport c := by
  have hclosed := (isClosed_tsupport b).prod (isClosed_tsupport c)
  have hs : baseSupport (amp b c γ) ⊆ tsupport b ×ˢ tsupport c := by
    apply closure_minimal _ hclosed
    rintro z ⟨ξ,hξ⟩
    have h : b z.1 * c z.2 ≠ 0 := left_ne_zero_of_mul hξ
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul h)⟩
  intro z hz
  by_contra h
  apply hz.2
  refine Set.mem_sUnion.mpr ⟨(kernelDomain U : Set _) ∩ (tsupport b ×ˢ tsupport c)ᶜ,
    ⟨(kernelDomain U).isOpen.inter hclosed.isOpen_compl, Set.inter_subset_left, ?_⟩, hz.1,h⟩
  intro φ hφ
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  apply tendsto_nhds_unique (hk χ hχ φ)
  have eq (ε : ℝ) : kernelPairing (cutoffKernel (amp b c γ) χ ε) φ = 0 := by
    unfold kernelPairing
    apply integral_eq_zero_of_ae
    filter_upwards with w
    rw [Pi.zero_apply]
    by_cases hw : w ∈ tsupport φ
    · rw [cut_zero (fun hw' => (hφ hw).2 (hs hw')), zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
  simp_rw [eq]
  exact tendsto_const_nhds

theorem proper (b c : TestSpace U) {K : Kernel U}
    (hs : kernelSupport K ⊆ tsupport b ×ˢ tsupport c) : ProperlySupported K := by
  have hcomp : IsCompact (kernelSupport K) := by
    let W := ⋃₀ {W : Set (E n × E n) | IsOpen W ∧
      W ⊆ kernelDomain U ∧ ∀ φ : KernelTest U, tsupport φ ⊆ W → K φ = 0}
    have ho : IsOpen W := isOpen_sUnion fun _ hw => hw.1
    have eq : kernelSupport K = (tsupport b ×ˢ tsupport c) \ W :=
      Set.Subset.antisymm (fun _ hz => ⟨hs hz,hz.2⟩)
        (fun _ hz => ⟨⟨b.tsupport_subset hz.1.1,c.tsupport_subset hz.1.2⟩,hz.2⟩)
    rw [eq]
    exact IsCompact.diff (IsCompact.prod b.hasCompactSupport c.hasCompactSupport) ho
  intro C _ hc
  exact ⟨hcomp.inter_right (hc.isClosed.preimage continuous_fst),
    hcomp.inter_right (hc.isClosed.preimage continuous_snd)⟩

theorem full_symbol (b : TestSpace U) (h : Multiplier γ) :
    IsSymbol U 0 (full b γ) := by
  let p := scaleBase (fun z : E n × E n => b z.1) (left (fun z => γ z.2))
  have hp : IsAmplitude Set.univ 0 p :=
    scale_amp (b := fun z => b z.1) (b.contDiff.comp contDiff_fst)
      (leftAmplitude (U := ⊤) h)
  let L : E n × E n →L[ℝ] E n × E n × E n :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((0 : E n × E n →L[ℝ] E n).prod (ContinuousLinearMap.snd ℝ _ _))
  have e : full b γ = p ∘ L := rfl
  rw [e]
  have sub : ∀ z, L z ∈ (Set.univ ×ˢ Set.univ ×ˢ Set.univ : Set (E n × E n × E n)) :=
    fun _ => ⟨trivial,trivial,trivial⟩
  refine ⟨U.isOpen,hp.2.1.comp L.contDiff.contDiffOn (fun z _ => sub z),?_⟩
  intro K _ hc α β
  obtain ⟨C,hC,hb⟩ := hp.2.2 K (Set.subset_univ _) hc {0}
    (Set.subset_univ _) isCompact_singleton α 0 β
  refine ⟨C,hC,?_⟩
  intro x hx ξ
  specialize hb x hx 0 (Set.mem_singleton _) ξ
  have hz : coords (0 : MI n) = [] := by simp [coords]
  simp only [hz,List.map_nil,List.append_nil] at hb
  unfold mixed
  rw [pull_partials (isOpen_univ.prod (isOpen_univ.prod isOpen_univ)) hp.2.1 L _ _ (sub _)]
  simp only [List.map_append,List.map_map]
  exact hb

theorem partials_vanish {a : Sym n} {z : E n × E n} (h : ∀ᶠ w in 𝓝 z, a w = 0)
    (ds : List (E n × E n)) : partials ds a z = 0 := by
  induction ds generalizing z with
  | nil => exact h.self_of_nhds
  | cons v ds ih =>
    have eq : partials ds a =ᶠ[𝓝 z] fun _ => 0 := h.eventually_nhds.mono fun _ hw => ih hw
    change fderiv ℝ (partials ds a) z v = 0
    rw [eq.fderiv_eq]
    simp

theorem rapid_of_zero {a : Sym n} {H : Set (E n × E n)}
    (ha : IsSymbol U 0 a) (ho : OpenCone U H) (hz : ∀ z ∈ H, a z = 0) :
    RapidOnCone U H a := by
  refine ⟨⟨0,ha⟩,ho,?_⟩
  intro s _ X D _ _ _ hs α β
  refine ⟨0,le_rfl,?_⟩
  intro x hx dir hw t ht
  have hmem := (ho.2 (x,dir) (hs ⟨hx,hw⟩)).2.2 t ht
  have he : ∀ᶠ z in 𝓝 (x,t • dir), a z = 0 := (ho.1.eventually_mem hmem).mono hz
  unfold mixed
  rw [partials_vanish he, norm_zero, zero_mul]

theorem detector_of_cutoffs (b c : TestSpace U) (h : Multiplier γ)
    (q : E n × E n) (G : Set (E n × E n)) (hq : q.1 ∈ U)
    (hb : ∀ᶠ x in 𝓝 q.1, b x = 1)
    (hc : ∀ x ∈ tsupport b, ∀ᶠ y in 𝓝 x, c y = 1)
    (Γ : Set (E n)) (hΓ : JointAnalysis.AN11.IsOpenCone Γ) (hξ : q.2 ∈ Γ)
    (R : ℝ) (hR : 0 < R) (hγ : ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → γ ξ = 1)
    (hG : ∀ x ∈ tsupport b, ∀ ξ, R ≤ ‖ξ‖ → γ ξ ≠ 0 → (x,ξ) ∈ G)
    (hout : ∀ z : E n × E n, z.1 ∈ U → z.2 ≠ 0 → z ∉ G →
      ∃ H, ConicNeighborhood U z H ∧ ∀ w ∈ H, full b γ w = 0) :
    ∃ K : Kernel U, IsAmplitudeKernel (amp b c γ) K ∧ Detects q G K := by
  have hp := amp_good b c h
  obtain ⟨K,hk,_⟩ := distributionLimit (U := U) hp
  have hs := support_bound b c hk
  have ha := full_symbol b h
  have hl := hasSymbol b c h hc hk ha
  obtain ⟨V,hv,ho,hqv⟩ := mem_nhds_iff.mp (inter_mem (U.isOpen.mem_nhds hq) hb)
  have hn : ConicNeighborhood U q (V ×ˢ Γ) := by
    refine ⟨⟨ho.prod hΓ.1,?_⟩,hqv,hξ⟩
    intro z hz
    exact ⟨(hv hz.1).1, fun e => hΓ.2.1 (e ▸ hz.2),
      fun t ht => ⟨hz.1,hΓ.2.2 _ hz.2 t ht⟩⟩
  have he : ∀ z ∈ V ×ˢ Γ, R ≤ ‖z.2‖ → full b γ z = 1 := by
    intro z hz hr
    exact (congrArg₂ (· * ·) (show b z.1 = 1 from (hv hz.1).2) (hγ _ hz.2 hr)).trans (one_mul _)
  refine ⟨K,hk,c,b,γ,Γ,hb,hc,h,hΓ,hξ,⟨R,hR,hγ,hG⟩,hk,hs,
    ⟨⟨?_,fun x hx => ⟨U,hx,K,⟨le_rfl,fun _ => rfl⟩,_,hp,hk⟩⟩,proper b c hs⟩,
    ⟨U,_,hl,ha,_,hn,1,R,one_pos,hR,?_⟩,?_,U,_,_,hl,hn,R,hR,he⟩
  · obtain ⟨k,hk'⟩ := regular hp hk
    exact ⟨k,hk'.1,hk'.2.1⟩
  · intro w hw hr
    simp [he w hw hr]
  · intro z hz
    by_contra hnot
    obtain ⟨H,hH,hh⟩ := hout z hz.1 hz.2.1 hnot
    exact hz.2.2 ⟨U,0,_,H,hl,hH.2,rapid_of_zero ha hH.1 hh⟩

/-- Differentiating the high frequency dilation law on its open domain. -/
theorem ray_derivatives (hg : ContDiff ℝ ∞ γ)
    (hr : ∀ (t : ℝ), 1 ≤ t → ∀ ξ, 2 < ‖ξ‖ → γ (t • ξ) = γ ξ)
    (ds : List (E n)) (t : ℝ) (ht : 1 ≤ t) (ξ : E n) (hx : 2 < ‖ξ‖) :
    t ^ ds.length • partials ds γ (t • ξ) = partials ds γ ξ := by
  induction ds generalizing ξ with
  | nil => simpa [partials] using hr t ht ξ hx
  | cons v ds ih =>
    let L := t • ContinuousLinearMap.id ℝ (E n)
    have e : (t ^ ds.length • (partials ds γ ∘ L)) =ᶠ[𝓝 ξ] partials ds γ :=
      (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono fun y hy => ih y hy
    have hs := contDiffOn_univ.mp (smooth_partials isOpen_univ hg.contDiffOn ds)
    have d := (hs.differentiable (by simp) (L ξ)).hasFDerivAt.comp ξ L.hasFDerivAt
    have eq := (d.const_smul (t ^ ds.length)).fderiv
    change t ^ (v :: ds).length • fderiv ℝ (partials ds γ) (t • ξ) v =
      fderiv ℝ (partials ds γ) ξ v
    rw [← e.fderiv_eq,eq,List.length_cons,pow_succ,mul_smul]
    change _ = t ^ ds.length • fderiv ℝ (partials ds γ) (t • ξ) (t • v)
    rw [map_smul]

theorem multiplier_of_rays (hg : ContDiff ℝ ∞ γ)
    (hr : ∀ (t : ℝ), 1 ≤ t → ∀ ξ, 2 < ‖ξ‖ → γ (t • ξ) = γ ξ) :
    Multiplier γ := by
  let L := ContinuousLinearMap.snd ℝ (E n) (E n)
  refine ⟨isOpen_univ,(hg.comp L.contDiff).contDiffOn,?_⟩
  intro K _ _ α β
  let ds := (coords β).map (fun v => L (0,v))
  let k := ds.length
  have hk : k = ∑ i, β i := by simp [k,ds,coords_len,Bookkeeping.degree]
  have hs := contDiffOn_univ.mp (smooth_partials isOpen_univ hg.contDiffOn ds)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E n) 3).exists_bound_of_continuousOn
    hs.continuous.continuousOn
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  refine ⟨C * 4 ^ k,by positivity,?_⟩
  intro x _ ξ
  have hp : 0 < rho ξ := by unfold rho; positivity
  unfold mixed
  rw [show (fun z : E n × E n => γ z.2) = γ ∘ L from rfl,
    pull_partials isOpen_univ hg.contDiffOn L _ _ (Set.mem_univ _)]
  simp only [List.map_append,List.map_map]
  cases coords α with
  | cons v vs =>
    rw [partials_zero_dir _ _ (by exact List.mem_append.mpr (.inl (List.mem_cons.mpr (.inl rfl)))),
      Pi.zero_apply,norm_zero]
    positivity
  | nil =>
    simp only [List.map_nil,List.nil_append,zero_sub,← hk,Real.rpow_neg hp.le,Real.rpow_natCast]
    change ‖partials ds γ ξ‖ ≤ _
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    by_cases hξ : ‖ξ‖ ≤ 3
    · have hb : rho ξ ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [norm_nonneg ξ]⟩
      exact mul_le_mul (hC ξ (by simpa [Metric.mem_closedBall])) (pow_le_pow_left₀ hp.le hb k)
        (by positivity) hc
    let t := ‖ξ‖ / 3
    have ht : 1 ≤ t := by unfold t; linarith
    have ht' : 0 < t := by linarith
    let y := t⁻¹ • ξ
    have hy : ‖y‖ = 3 := by
      rw [show y = t⁻¹ • ξ from rfl,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ t⁻¹),
        inv_mul_eq_div,div_eq_iff ht'.ne']
      unfold t
      ring
    have hd := ray_derivatives hg hr ds t ht y (by rw [hy]; norm_num)
    rw [show t • y = ξ from smul_inv_smul₀ ht'.ne' ξ] at hd
    have hbound : ‖partials ds γ ξ‖ * t ^ k ≤ C := by
      have h' := hC y (by simp [Metric.mem_closedBall,hy])
      rw [← hd,norm_smul,Real.norm_of_nonneg (by positivity),mul_comm] at h'
      exact h'
    have hb : rho ξ ≤ t * 4 := by
      apply Real.sqrt_le_iff.mpr
      unfold t at *
      constructor <;> nlinarith
    calc
      _ ≤ ‖partials ds γ ξ‖ * (t * 4) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hb k) (norm_nonneg _)
      _ ≤ _ := by rw [mul_pow,← mul_assoc]; exact mul_le_mul_of_nonneg_right hbound (by positivity)

def ray (ξ : E n) := ‖ξ‖⁻¹ • ξ

theorem ray_smul (ξ : E n) {t : ℝ} (ht : 0 < t) : ray (t • ξ) = ray ξ := by
  unfold ray
  rw [norm_smul,Real.norm_of_nonneg ht.le, mul_inv,smul_smul,
    mul_right_comm,inv_mul_cancel₀ ht.ne',one_mul]

theorem ray_smooth {ξ : E n} (hx : ξ ≠ 0) : ContDiffAt ℝ ∞ ray ξ :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

def rays (V : Set (E n)) := {ξ : E n | ξ ≠ 0 ∧ ray ξ ∈ V}

theorem rays_open {V : Set (E n)} (ho : IsOpen V) : JointAnalysis.AN11.IsOpenCone (rays V) := by
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,fun h => h.1 rfl,?_⟩
  · intro ξ h
    exact inter_mem (isOpen_ne.mem_nhds h.1) ((ray_smooth h.1).continuousAt (ho.mem_nhds h.2))
  · intro ξ h t ht
    exact ⟨smul_ne_zero ht.ne' h.1,by rw [ray_smul ξ ht]; exact h.2⟩

theorem product_cone {X V : Set (E n)} (ho : IsOpen X) (hu : X ⊆ U)
    (hv : JointAnalysis.AN11.IsOpenCone V) : OpenCone U (X ×ˢ V) := by
  refine ⟨ho.prod hv.1,?_⟩
  intro z hz
  exact ⟨hu hz.1,fun e => hv.2.1 (e ▸ hz.2),fun t ht => ⟨hz.1,hv.2.2 _ hz.2 t ht⟩⟩

theorem choose_bump {x : E n} {V : Set (E n)} (h : V ∈ 𝓝 x) :
    ∃ b : ContDiffBump x, tsupport b ⊆ V := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  let b : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  refine ⟨b,?_⟩
  rw [b.tsupport_eq]
  exact (Metric.closedBall_subset_ball (show b.rOut < r by change r/2 < r; linarith)).trans hs

theorem angular {x : E n} (a : ContDiffBump x) :
    ∃ γ : E n → ℂ, Multiplier γ ∧ (∀ ξ, γ ξ ≠ 0 → ξ ≠ 0 ∧ ray ξ ∈ tsupport a) ∧
      ∀ ξ ∈ rays (Metric.ball x a.rIn), 2 ≤ ‖ξ‖ → γ ξ = 1 := by
  let d : ContDiffBump (0 : E n) := ⟨1,2,one_pos,one_lt_two⟩
  let g := fun ξ : E n => (1 - (d ξ : ℂ)) * (a (ray ξ) : ℂ)
  have he (ξ : E n) (h : 2 ≤ ‖ξ‖) : g ξ = (a (ray ξ) : ℂ) := by
    have hz : d ξ = 0 := d.zero_of_le_dist (by rw [dist_zero_right]; exact h)
    simp [g,hz]
  refine ⟨g,multiplier_of_rays ?_ ?_,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro ξ
    by_cases hx : ξ = 0
    · subst ξ
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [d.eventuallyEq_one] with y hy
      simp [g,show d y = 1 from hy]
    exact (contDiffAt_const.sub (Complex.ofRealCLM.contDiff.comp d.contDiff).contDiffAt).mul
      ((Complex.ofRealCLM.contDiff.comp a.contDiff).contDiffAt.comp ξ (ray_smooth hx))
  · intro t ht ξ hξ
    have ht' : 0 < t := by linarith
    rw [he _ (by rw [norm_smul,Real.norm_of_nonneg ht'.le]; nlinarith), he ξ hξ.le,ray_smul ξ ht']
  · intro ξ hξ
    constructor
    · rintro rfl
      exact hξ (by simp [g,show d 0 = 1 from d.eventuallyEq_one.self_of_nhds])
    · exact subset_tsupport _ (fun e => hξ (by simp [g,show a (ray ξ) = 0 from e]))
  · intro ξ hξ hr
    rw [he ξ hr,a.one_of_mem_closedBall (Metric.ball_subset_closedBall hξ.2),Complex.ofReal_one]

theorem construct (q : E n × E n) (G : Set (E n × E n)) (hg : ConicNeighborhood U q G)
    (c : TestSpace U) (hc : ∀ᶠ x in 𝓝 q.1, c x = 1)
    (D : Set (E n)) (hd : JointAnalysis.AN11.IsOpenCone D) (hξ : q.2 ∈ D) :
    ∃ (b : TestSpace U) (γ : E n → ℂ) (K : Kernel U), Multiplier γ ∧
      Function.support γ ⊆ D ∧ IsAmplitudeKernel (amp b c γ) K ∧ Detects q G K := by
  obtain ⟨hu,hne,ht⟩ := hg.1.2 q hg.2
  have hpos := inv_pos.mpr (norm_pos_iff.mpr hne)
  obtain ⟨X,hX,V,hV,hs⟩ := mem_nhds_prod_iff.mp (hg.1.1.mem_nhds (ht _ hpos))
  obtain ⟨f,hf⟩ := choose_bump (inter_mem (inter_mem hX (U.isOpen.mem_nhds hu)) hc.eventually_nhds)
  obtain ⟨a,ha⟩ := choose_bump (inter_mem hV (hd.1.mem_nhds (hd.2.2 _ hξ _ hpos)))
  let b : TestSpace U := ⟨fun x => (f x : ℂ),Complex.ofRealCLM.contDiff.comp f.contDiff,
    f.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp),
    fun _ hz => (hf (closure_mono (show Function.support (fun x => (f x : ℂ)) ⊆
      Function.support f from fun x h e => h (by simp [show f x = 0 from e])) hz)).1.2⟩
  have hb : tsupport b ⊆ tsupport f := closure_mono fun x h e =>
    h (by change (f x : ℂ) = 0; simp [show f x = 0 from e])
  obtain ⟨γ,hm,hγ,he⟩ := angular a
  have hin (ξ : E n) (hx : ξ ≠ 0) : ‖ξ‖ • ray ξ = ξ :=
    smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _
  have hprod (x : E n) (hx : x ∈ tsupport b) (ξ : E n) (hn : ξ ≠ 0)
      (hy : ray ξ ∈ tsupport a) : (x,ξ) ∈ G := by
    have h := (hg.1.2 (x,ray ξ) (hs ⟨(hf (hb hx)).1.1,(ha hy).1⟩)).2.2 _ (norm_pos_iff.mpr hn)
    change (x,‖ξ‖ • ray ξ) ∈ G at h
    rwa [hin ξ hn] at h
  have hbg : ∀ᶠ x in 𝓝 q.1, b x = 1 := by
    filter_upwards [f.eventuallyEq_one] with x hx
    exact (congrArg Complex.ofReal hx).trans Complex.ofReal_one
  obtain ⟨K,hk,hdet⟩ := detector_of_cutoffs b c hm q G hu hbg (fun _ hx => (hf (hb hx)).2)
    _ (rays_open Metric.isOpen_ball) ⟨hne,Metric.mem_ball_self a.rIn_pos⟩ 2 (by norm_num) he
    (fun x hx ξ _ hy => hprod x hx ξ (hγ ξ hy).1 (hγ ξ hy).2) (by
      intro z hz hn hout
      by_cases hx : z.1 ∈ tsupport b
      · have hy : ray z.2 ∉ tsupport a := fun hy => hout (hprod _ hx _ hn hy)
        refine ⟨_,⟨product_cone U.isOpen (Set.Subset.refl _) (rays_open
          (isClosed_tsupport a).isOpen_compl),hz,hn,hy⟩,?_⟩
        intro w hw
        have e : γ w.2 = 0 := by_contra fun h => hw.2.2 (hγ _ h).2
        exact mul_eq_zero_of_right _ e
      · refine ⟨_,⟨product_cone (U.isOpen.inter (isClosed_tsupport b).isOpen_compl)
          Set.inter_subset_left (rays_open isOpen_univ),⟨hz,hx⟩,hn,trivial⟩,?_⟩
        intro w hw
        exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hw.1.2) _)
  refine ⟨b,γ,K,hm,?_,hk,hdet⟩
  intro ξ hy
  obtain ⟨hn,haux⟩ := hγ ξ hy
  have H := hd.2.2 _ (ha haux).2 _ (norm_pos_iff.mpr hn)
  change ‖ξ‖ • ray ξ ∈ D at H
  rwa [hin ξ hn] at H

theorem Multiplier.smooth (h : Multiplier γ) : ContDiff ℝ ∞ γ := by
  have H : ContDiff ℝ ∞ (fun z : E n × E n => γ z.2) :=
    contDiffOn_univ.mp (by simpa using h.2.1)
  exact H.comp ((contDiff_const (c := (0 : E n))).prodMk contDiff_id)

theorem Multiplier.bound (h : Multiplier γ) (β : MI n) :
    ∃ C : ℝ, ∀ ξ, ‖partials (coords β) γ ξ‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := h.2.2 {0} (Set.subset_univ _) isCompact_singleton 0 β
  refine ⟨C,fun ξ => ?_⟩
  have H := hb 0 (Set.mem_singleton _) ξ
  let L := ContinuousLinearMap.snd ℝ (E n) (E n)
  unfold mixed at H
  rw [show (fun z : E n × E n => γ z.2) = γ ∘ L from rfl,
    pull_partials isOpen_univ h.smooth.contDiffOn L _ _ (Set.mem_univ _)] at H
  have hz : coords (0 : MI n) = [] := by simp [coords]
  simp only [hz,List.map_nil,List.nil_append,List.map_map,
    show L ∘ (fun v => ((0 : E n),v)) = id from rfl,List.map_id] at H
  exact H.trans (mul_le_of_le_one_right hC (Real.rpow_le_one_of_one_le_of_nonpos
    (Real.one_le_sqrt.mpr (by nlinarith)) (by simp; positivity)))

theorem Multiplier.growth (h : Multiplier γ) : γ.HasTemperateGrowth := by
  refine ⟨h.smooth,fun j => ?_⟩
  have aux (β : MI n) : ∃ C : ℝ, ∀ ξ, ‖iteratedFDeriv ℝ j (partials (coords β) γ) ξ‖ ≤ C := by
    induction j generalizing β with
    | zero => simpa only [norm_iteratedFDeriv_zero] using h.bound β
    | succ j ih =>
      choose C hC using ih
      refine ⟨∑ i, C (inc β i),fun ξ => ?_⟩
      apply (coord_norm (U := ⊤) (smooth_partials isOpen_univ h.smooth.contDiffOn _)
        (Set.mem_univ ξ) j).trans
      apply Finset.sum_le_sum
      intro i _
      have e : (fun y => fderiv ℝ (partials (coords β) γ) y (axis i)) =
          partials (coords (inc β i)) γ :=
        funext fun y => partials_perm isOpen_univ h.smooth.contDiffOn (coords_inc β i) (Set.mem_univ y)
      rw [e]
      exact hC _ _
  obtain ⟨C,hC⟩ := aux 0
  rw [show coords (0 : MI n) = [] by simp [coords]] at hC
  exact ⟨0,C,fun x => by rw [pow_zero,mul_one]; exact hC x⟩

def times (b v : TestSpace U) : TestSpace U :=
  P102.U4.coefficientTestProduct ⟨v,v.contDiff.contDiffOn⟩ b

def sch (v : TestSpace U) : SchwartzTests n :=
  P102.U4.testToSchwartz n ℂ ⟨v,v.contDiff,v.hasCompactSupport,Set.subset_univ _⟩

def transFreq (b v : TestSpace U) (γ : E n → ℂ) : SchwartzTests n :=
  SchwartzMap.smulLeftCLM ℂ γ (inverseFourierSchwartz n (sch (times b v)))

theorem trans_apply (b v : TestSpace U) (h : Multiplier γ) (ξ : E n) :
    transFreq b v γ ξ = γ ξ * inverseFourier (times b v) ξ := by
  unfold transFreq
  rw [SchwartzMap.smulLeftCLM_apply_apply h.growth,TemperedTransform.inverse_apply]
  rfl

theorem kernel_formula (b c : TestSpace U) (h : Multiplier γ) {K : Kernel U}
    (hk : IsAmplitudeKernel (amp b c γ) K) (u v : TestSpace U) :
    kernelAction K u v = testPairing (fourier (times c u)) (transFreq b v γ) := by
  let f := fun ξ => ∫ z, tested (amp b c γ) (kernelTensor v u) ξ z
  have e (ξ : E n) : coeff n * f ξ = fourier (times c u) ξ * transFreq b v γ ξ := by
    rw [trans_apply b v h]
    let B := fun x => wave x ξ * times b v x
    let C := fun y => Complex.exp (-Complex.I * (dot y ξ : ℂ)) * times c u y
    have eq : f ξ = γ ξ * ((∫ x, B x) * ∫ y, C y) := by
      rw [← integral_prod_mul,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      change wave (z.1-z.2) ξ * (b z.1 * c z.2 * γ ξ * (v z.1 * u z.2)) =
        γ ξ * (wave z.1 ξ * (v z.1 * b z.1) *
          (Complex.exp (-Complex.I * (dot z.2 ξ : ℂ)) * (u z.2 * c z.2)))
      unfold wave dot
      rw [inner_sub_left,Complex.ofReal_sub,mul_sub,sub_eq_add_neg,Complex.exp_add,neg_mul]
      ring
    rw [eq]
    have inv : inverseFourier (times b v) ξ = coeff n * ∫ x, B x := by
      unfold inverseFourier coeff euclideanVolume
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      unfold B wave dot
      rw [real_inner_comm]
    rw [inv]
    change _ = (∫ y, C y) * (γ ξ * (coeff n * ∫ x, B x))
    ring
  have hi := (TemperedTransform.l1 (times c u)
    ((times c u).continuous.integrable_of_hasCompactSupport (times c u).hasCompactSupport))
  have hfi : Integrable f := by
    apply (((hi.2.1 (transFreq b v γ)).1).const_mul (coeff n)⁻¹).congr
    filter_upwards with ξ
    have hn : coeff n ≠ 0 := inv_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)))
    rw [← e,inv_mul_cancel_left₀ hn]
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  have ht := tendsto_nhds_unique (hk χ hχ (kernelTensor v u))
    (convergence_of_tested (amp_good b c h) _ hχ hfi)
  unfold kernelAction
  rw [ht,← integral_const_mul]
  exact integral_congr_ae (.of_forall e)

theorem test_ext {u v : TestSpace U} (he : ∀ w : TestSpace U, testPairing u w = testPairing v w) :
    u = v := by
  have e (b : TestSpace U) : (fun x => u x * b x) = (fun x => v x * b x) := by
    have hc (a : TestSpace U) : Continuous (fun x => a x * b x) := a.continuous.mul b.continuous
    apply (Continuous.ae_eq_iff_eq volume (hc u) (hc v)).mp
    apply ae_eq_of_integral_contDiff_smul_eq (hc u).locallyIntegrable (hc v).locallyIntegrable
    intro g hg _
    let w := P102.U4.coefficientTestProduct
      ⟨fun x => (g x : ℂ),(Complex.ofRealCLM.contDiff.comp hg).contDiffOn⟩ b
    have eq (a : TestSpace U) : (∫ x, g x • (a x * b x)) = testPairing a w := by
      apply integral_congr_ae
      filter_upwards with x
      change _ = a x * ((g x : ℂ) * b x)
      rw [Complex.real_smul,mul_left_comm]
    rw [eq,eq,he]
  ext x
  have h1 := congrFun (e u) x
  have h2 := congrFun (e v) x
  by_cases hu : u x = 0
  · have hv : v x * v x = 0 := h2.symm.trans (by simp [hu])
    exact hu.trans (mul_self_eq_zero.mp hv).symm
  exact mul_right_cancel₀ hu h1

theorem dual_formula (b c : TestSpace U) (h : Multiplier γ) {K : Kernel U}
    (hk : IsAmplitudeKernel (amp b c γ) K)
    {A} (ha : LocalMapping.DualAction K A) (u : DistributionSpace U) (v : TestSpace U) :
    A u v = testPairing (localizedFourier u c) (transFreq b v γ) := by
  obtain ⟨S,hS,hs⟩ := ha
  obtain ⟨_,_,T,ht,hf,_⟩ := CompactTransform.localized u c
  rw [hs,← show fourierDual T (transFreq b v γ) = testPairing (localizedFourier u c)
    (transFreq b v γ) from (hf _).2]
  change _ = T (fourierSchwartz n (transFreq b v γ))
  rw [ht]
  apply congrArg u
  apply test_ext
  intro w
  have hi := TemperedTransform.l1 (times c w)
    ((times c w).continuous.integrable_of_hasCompactSupport (times c w).hasCompactSupport)
  rw [← hS,kernel_formula b c h hk]
  refine (hi.2.1 (transFreq b v γ)).2.symm.trans ?_
  refine (hi.1 (fourierSchwartz n (transFreq b v γ))).2.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  change w x * c x * _ = (fourierSchwartz n (transFreq b v γ) x * c x) * w x
  ring

theorem output_formula (b c : TestSpace U) (h : Multiplier γ) {K : Kernel U}
    (hk : IsAmplitudeKernel (amp b c γ) K)
    {A} (ha : LocalMapping.DualAction K A) (u : DistributionSpace U) (v : TestSpace U)
    (η : E n) :
    localizedFourier (A u) v η =
      ∫ ξ, coeff n * fourier (times b v) (η - ξ) * (γ ξ * localizedFourier u c ξ) := by
  obtain ⟨_,_,_,_,_,he,_⟩ := CompactTransform.localized (A u) v
  obtain ⟨e,he,eq⟩ := he η
  let w := P102.U4.coefficientTestProduct e v
  rw [eq,dual_formula b c h hk ha]
  apply integral_congr_ae
  filter_upwards with ξ
  have E : inverseFourier (times b w) ξ = coeff n * fourier (times b v) (η - ξ) := by
    unfold inverseFourier coeff fourier euclideanVolume
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    change Complex.exp (Complex.I * (dot ξ x : ℂ)) * (e.val x * v x * b x) =
      Complex.exp (-Complex.I * (dot x (η - ξ) : ℂ)) * (v x * b x)
    unfold dot
    rw [he,real_inner_comm x ξ,inner_sub_right,Complex.ofReal_sub,mul_sub,
      sub_eq_add_neg,Complex.exp_add,neg_mul,neg_mul,neg_mul,neg_neg]
    unfold dot
    ring
  rw [trans_apply b w h,E]
  ring

theorem norm_weight (s : ℝ) (F : E n → ℂ) (x : E n) :
    ‖sobolevWeight s F x‖ = rho x ^ s * ‖F x‖ := by
  rw [sobolevWeight,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ rho x from Real.sqrt_nonneg _) s)]

theorem local_output (b c : TestSpace U) (h : Multiplier γ) {K : Kernel U}
    (hk : IsAmplitudeKernel (amp b c γ) K)
    {A} (ha : LocalMapping.DualAction K A) (u : DistributionSpace U) (s : ℝ)
    (hm : MemLp (sobolevWeight s (fun ξ => γ ξ * localizedFourier u c ξ)) 2 volume) :
    memLocalSobolev s (A u) := by
  intro v
  let F := fun ξ => γ ξ * localizedFourier u c ξ
  let d := fun z => ‖coeff n‖ * (2 : ℝ) ^ (|s| / 2) * (rho z ^ |s| * ‖fourier (times b v) z‖)
  have hd : Integrable d := (rho_pow_integrable |s| (times b v)).const_mul _
  obtain ⟨hi,hp,_⟩ := P102.U2.Young.young_finite volume (r := 2) le_rfl
    (by norm_num) (by norm_num) (by simp) (by simp)
    (memLp_one_iff_integrable.mpr hd) hm.norm
  obtain ⟨_,_,_,_,_,_,hs,_⟩ := CompactTransform.localized (A u) v
  have hw : Continuous (fun x : E n => rho x ^ s) :=
    Continuous.rpow_const (by unfold rho; fun_prop) (fun x => Or.inl (by unfold rho; positivity))
  apply hp.mono (hw.smul hs.continuous).aestronglyMeasurable
  filter_upwards [hi] with η hη
  change ‖sobolevWeight s (localizedFourier (A u) v) η‖ ≤ _
  rw [norm_weight,output_formula b c h hk ha,← Real.norm_of_nonneg
    (Real.rpow_nonneg (show 0 ≤ rho η from Real.sqrt_nonneg _) s),← norm_smul,← integral_smul]
  apply le_trans _ (le_abs_self _)
  apply norm_integral_le_of_norm_le hη
  filter_upwards with ξ
  change ‖(rho η ^ s : ℝ) • (coeff n * fourier (times b v) (η - ξ) * F ξ)‖ ≤
    d (η - ξ) * ‖sobolevWeight s F ξ‖
  rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ rho η from Real.sqrt_nonneg _) s),norm_weight]
  have hw' := C01_02.weight_add s ξ (η-ξ)
  rw [add_comm ξ,sub_add_cancel] at hw'
  apply (mul_le_mul_of_nonneg_right hw' (norm_nonneg _)).trans
  unfold d
  rw [norm_mul,norm_mul]
  exact le_of_eq (by ring)

theorem support_output (b c : TestSpace U) (h : Multiplier γ) {K : Kernel U}
    (hk : IsAmplitudeKernel (amp b c γ) K)
    {A} (ha : LocalMapping.DualAction K A) (u : DistributionSpace U) :
    relativeSupport (A u) ⊆ tsupport b := by
  intro x hx
  by_contra hn
  apply hx.2
  refine Set.mem_sUnion.mpr ⟨(U : Set _) ∩ (tsupport b)ᶜ,
    ⟨U.isOpen.inter (isClosed_tsupport b).isOpen_compl,Set.inter_subset_left,?_⟩,hx.1,hn⟩
  intro v hv
  rw [dual_formula b c h hk ha]
  have hz : ⇑(times b v) = fun _ => 0 := by
    funext y
    change v y * b y = 0
    by_cases hy : y ∈ tsupport v
    · rw [image_eq_zero_of_notMem_tsupport (hv hy).2,mul_zero]
    rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
  unfold testPairing
  simp [trans_apply b v h,hz,inverseFourier]

theorem multiplier_mem (h : Multiplier γ) {D : Set (E n)} (hd : IsOpen D)
    (hs : Function.support γ ⊆ D) {s : ℝ} {F : E n → ℂ} (hc : Continuous F)
    (hf : weightedSquareFiniteOn s F D) :
    MemLp (sobolevWeight s (fun ξ => γ ξ * F ξ)) 2 volume := by
  obtain ⟨C,hC⟩ := h.bound 0
  rw [show coords (0 : MI n) = [] by simp [coords]] at hC
  have hg : ∀ x, ‖γ x‖ ≤ C := hC
  have hw : Continuous (fun x : E n => rho x ^ s) :=
    Continuous.rpow_const (by unfold rho; fun_prop) (fun x => Or.inl (by unfold rho; positivity))
  have hm : Continuous (sobolevWeight s (fun ξ => γ ξ * F ξ)) := hw.smul (h.smooth.continuous.mul hc)
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  have hi := (integrable_indicator_iff (μ := volume) hd.measurableSet).mpr hf
  apply (hi.const_mul (C^2)).mono' (hm.norm.pow 2).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.pow_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _),norm_weight,norm_mul]
  by_cases hx : x ∈ D
  · rw [Set.indicator_of_mem hx,mul_comm (2:ℝ) s,Real.rpow_mul (show 0 ≤ rho x from Real.sqrt_nonneg _),
      Real.rpow_two,mul_pow,mul_pow]
    calc
      _ = ‖γ x‖ ^ 2 * ((rho x ^ s) ^ 2 * ‖F x‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hg x) _) (by positivity)
  · have e : γ x = 0 := by_contra fun hh => hx (hs hh)
    simp [e,Set.indicator_of_notMem hx]

open private decay decayLp cutoff from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevEmbedding

theorem rapid_square {D : Set (E n)} (hdm : MeasurableSet D) {F : E n → ℂ} (hc : Continuous F)
    (hf : rapidOn F D) (k : ℕ) : weightedSquareFiniteOn k F D := by
  let N := k + n + 1
  obtain ⟨C,hC⟩ := hf N
  have ht : (n : ℝ) < -2 * ((k : ℝ) - N) := by unfold N; push_cast; linarith
  have hd := decayLp ht
  have hi := (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
  have hr : Continuous (fun x : E n => rho x ^ (2 * (k : ℝ))) :=
    Continuous.rpow_const (by unfold rho; fun_prop) (fun x => Or.inl (by unfold rho; positivity))
  apply ((hi.const_mul (C^2)).integrableOn (s := D)).mono'
    (hr.mul (hc.norm.pow 2)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (show MeasurableSet D by assumption)] with x hx
  have hp : 0 < rho x := by unfold rho; positivity
  have he : rho x ^ (k : ℝ) * ‖F x‖ ≤ C * decay ((k : ℝ) - N) x := by
    change _ ≤ C * rho x ^ ((k : ℝ) - N)
    rw [Real.rpow_sub hp,Real.rpow_natCast (rho x) N,← mul_div_assoc,le_div_iff₀ (by positivity),
      mul_assoc,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC x hx) (by positivity)
  simp only [Pi.mul_apply,Pi.pow_apply]
  rw [Real.norm_of_nonneg (by positivity),mul_comm (2:ℝ),Real.rpow_mul hp.le,Real.rpow_two,
    Real.norm_eq_abs,sq_abs,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) he _

theorem sobolev_conditional (mapping : LocalMapping.Expected.mapping) : Expected.sobolev := by
  intro n U s u q G hg hr
  obtain ⟨c,hc,D,hd,hξ,hf⟩ := hr
  obtain ⟨b,γ,K,h,hs,hk,hdet⟩ := construct q G hg c hc D hd hξ
  obtain ⟨_,_,_,_,_,_,hh,_⟩ := CompactTransform.localized u c
  have hp : IsProperPsi 0 K := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hp,_⟩ := hdet
    exact hp
  obtain ⟨A,ha⟩ := (mapping hp).1
  refine ⟨K,hdet,A,ha,?_⟩
  obtain ⟨θ,hθ⟩ := cutoff b.hasCompactSupport b.tsupport_subset
  obtain ⟨_,_,T,hT,hFT,_⟩ := CompactTransform.localized (A u) θ
  have hm := multiplier_mem h hd.1 hs hh.continuous hf
  exact ⟨T,⟨_,local_output b c h hk ha u s hm θ,hFT⟩,θ,
    fun x hx => hθ x (support_output b c h hk ha u hx),hT⟩

theorem smooth_conditional (mapping : LocalMapping.Expected.mapping) : Expected.smooth := by
  intro n U u q G hg hr
  obtain ⟨c,hc,D,hd,hξ,hf⟩ := hr
  obtain ⟨b,γ,K,h,hs,hk,hdet⟩ := construct q G hg c hc D hd hξ
  obtain ⟨_,_,_,_,_,_,hh,_⟩ := CompactTransform.localized u c
  have hp : IsProperPsi 0 K := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hp,_⟩ := hdet
    exact hp
  obtain ⟨A,ha⟩ := (mapping hp).1
  refine ⟨K,hdet,A,ha,SobolevEmbedding.localSmooth _ (fun k => ?_)⟩
  exact local_output b c h hk ha u k (multiplier_mem h hd.1 hs hh.continuous
    (rapid_square hd.1.measurableSet hh.continuous hf k))

theorem Multiplier.uniform (h : Multiplier γ) :
    UniformSymbol (⊤ : Opens (E n)) 0 (fun z => γ z.2) := by
  refine ⟨h.1,h.2.1,?_⟩
  intro α β
  obtain ⟨C,hC,hb⟩ := h.2.2 {0} (Set.subset_univ _) isCompact_singleton α β
  refine ⟨C,hC,?_⟩
  intro x _ ξ
  let L := ContinuousLinearMap.snd ℝ (E n) (E n)
  have e (y : E n) : mixed α β (fun z => γ z.2) (y,ξ) =
      mixed α β (fun z => γ z.2) (0,ξ) := by
    unfold mixed
    rw [show (fun z : E n × E n => γ z.2) = γ ∘ L from rfl,
      pull_partials isOpen_univ h.smooth.contDiffOn L _ _ (Set.mem_univ _),
      pull_partials isOpen_univ h.smooth.contDiffOn L _ (0,ξ) (Set.mem_univ _)]
    rfl
  rw [e]
  exact hb 0 rfl ξ

def disp (γ : E n → ℂ) (x : E n) := limitK (left (fun z => γ z.2)) (x,0)

theorem disp_schwartz (h : Multiplier γ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ k : SchwartzTests n, ∀ x, δ ≤ ‖x‖ → k x = disp γ x := by
  let d : ContDiffBump (0 : E n) := ⟨δ/2,δ,by positivity,by linarith⟩
  let f := fun x => (1 - (d x : ℂ)) * disp γ x
  let L := ContinuousLinearMap.inl ℝ (E n) (E n)
  let p := left (fun z => γ z.2)
  let V := offDiag (⊤ : Opens (E n))
  have ho : IsOpen V := open_offDiag _
  have hm (x : E n) (hx : x ≠ 0) : L x ∈ V := ⟨⟨trivial,trivial⟩,hx⟩
  have hs : ContDiffOn ℝ ∞ (limitK p) V :=
    limit_rule.smooth ((left_family _ 0).1 _ h.uniform)
  have he (x : E n) (hx : δ ≤ ‖x‖) : f x = disp γ x := by
    have e : d x = 0 := d.zero_of_le_dist (by rw [dist_zero_right];exact hx)
    simp [f,e]
  have hf : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [d.eventuallyEq_one] with y hy
      simp [f,show d y = 1 from hy]
    exact (contDiffAt_const.sub (Complex.ofRealCLM.contDiff.comp d.contDiff).contDiffAt).mul
      ((hs.contDiffAt (ho.mem_nhds (hm x hx))).comp x L.contDiff.contDiffAt)
  refine ⟨⟨f,hf,?_⟩,he⟩
  intro N j
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E n) δ).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
  obtain ⟨g,_,hg⟩ := (left_family (⊤ : Opens (E n)) 0).decay N j hδ
  let a : Sym n := fun z => γ z.2
  refine ⟨max (δ ^ N * C) (g a * ∏ _i : Fin j, ‖L‖),fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ δ
  · exact le_max_of_le_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _)
      (hC x (by simpa [Metric.mem_closedBall])) (norm_nonneg _) (by positivity))
  have hz := hm x (norm_pos_iff.mp (hδ.trans (lt_of_not_ge hx)))
  have eq : f =ᶠ[𝓝 x] limitK p ∘ L :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hx))).mono
      fun y hy => he y hy.le
  have op := ho.preimage L.continuous
  have der := L.iteratedFDerivWithin_comp_right hs ho.uniqueDiffOn op.uniqueDiffOn hz
    (i := j) (by simp)
  rw [iteratedFDerivWithin_of_isOpen j op hz,iteratedFDerivWithin_of_isOpen j ho hz] at der
  rw [(eq.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds,der]
  apply le_max_of_le_right
  apply (mul_le_mul_of_nonneg_left
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (by positivity)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have bd := hg a h.uniform (x,0) hz (by simpa using (lt_of_not_ge hx).le)
  simp only [sub_zero] at bd
  exact bd

theorem localized_growth (u : DistributionSpace U) (σ : TestSpace U) :
    (localizedFourier u σ).HasTemperateGrowth := by
  obtain ⟨_,_,_,_,_,_,hs,M,hM⟩ := CompactTransform.localized u σ
  let F := localizedFourier u σ
  have aux (j : ℕ) (l : List (Fin n)) : ∃ C : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ j (P102.U4.partialWord F l) x‖ ≤ C * rho x ^ M := by
    induction j generalizing l with
    | zero =>
      obtain ⟨C,_,hc⟩ := hM l
      exact ⟨C,fun x => by rw [norm_iteratedFDeriv_zero]; exact hc x⟩
    | succ j ih =>
      choose C hC using ih
      refine ⟨∑ i, C (i::l),fun x => ?_⟩
      have ht : ContDiff ℝ ∞ (P102.U4.partialWord F l) := by
        induction l with
        | nil => exact hs
        | cons i l hl =>
          exact (hl.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      apply (coord_norm (U := ⊤) ht.contDiffOn (Set.mem_univ x) j).trans
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      have eq : axis i = P102.U4.coordinateVector n i := by
        simp [axis,P102.U4.coordinateVector,EuclideanSpace.basisFun_apply]
      rw [eq]
      exact hC (i::l) x
  refine ⟨hs,fun j => ?_⟩
  obtain ⟨C,hC⟩ := aux j []
  refine ⟨M,|C|,fun x => (hC x).trans ?_⟩
  have hr : rho x ≤ 1 + ‖x‖ := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [norm_nonneg x]⟩
  exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr _)
    (pow_nonneg (Real.sqrt_nonneg _) _) (abs_nonneg _)

open TemperedTransform
abbrev Whole (n : ℕ) := TestSpace (⊤ : Opens (E n))

theorem inv_pair (g : E n → ℂ) (hg : Integrable g) (ψ : SchwartzTests n) :
    testPairing (inverseFourier g) ψ = testPairing g (inverseFourierSchwartz n ψ) := by
  have h := TemperedTransform.l1 g hg
  exact ((h.2.2 ψ).2).symm.trans (h.1 _).2

set_option maxHeartbeats 500000 in
theorem disp_test (h : Multiplier γ) (τ : Whole n) (hz : (0 : E n) ∉ tsupport τ) :
    testPairing (disp γ) τ = testPairing γ (inverseFourierSchwartz n (sch τ)) := by
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  let L := ContinuousLinearMap.inl ℝ (E n) (E n)
  let p := left (fun z => γ z.2)
  let g (ε : ℝ) := fun ξ => γ ξ * χ (ε • ξ)
  have hg (ε : ℝ) (he : ε ≠ 0) : Integrable (g ε) := by
    have hc : HasCompactSupport (fun ξ : E n => χ (ε • ξ)) :=
      hχ.2.1.comp_homeomorph (Homeomorph.smulOfNeZero ε he)
    have hcont : Continuous (g ε) := h.smooth.continuous.mul (hχ.1.continuous.comp (show Continuous (fun x : E n => ε • x) by fun_prop))
    exact hcont.integrable_of_hasCompactSupport (show HasCompactSupport (g ε) from hc.mul_left)
  have hs : L '' tsupport τ ⊆ offDiag (⊤ : Opens (E n)) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨trivial,trivial⟩,fun e => hz ((show x = 0 from e) ▸ hx)⟩
  have hc := IsCompact.image (show IsCompact (tsupport τ) from τ.hasCompactSupport) L.continuous
  have good := (left_family (⊤ : Opens (E n)) 0).1 _ h.uniform
  have ht := good.uniformK hχ hs hc
  have hu : TendstoUniformlyOn (fun ε => inverseFourier (g ε)) (disp γ)
      (𝓝[>] 0) (tsupport τ) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro r hr
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht r hr] with ε hε
    intro x hx
    have HH := hε (x,0) ⟨x,hx,rfl⟩
    simpa only [disp,g,cutoffKernel,left,sub_zero] using HH
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    ((limit_rule.smooth good).continuousOn.mono hs)
  have ht1 : Tendsto (fun ε => testPairing (inverseFourier (g ε)) τ)
      (𝓝[>] 0) (𝓝 (testPairing (disp γ) τ)) := by
    unfold testPairing euclideanVolume
    apply tendsto_integral_filter_of_dominated_convergence (fun x => (C+1) * ‖τ x‖)
    · filter_upwards [self_mem_nhdsWithin] with ε he
      have hi := (FourierScale.l1 _ (hg ε (ne_of_gt he))).1
      have eq : inverseFourier (g ε) = fun x => coeff n * fourier (g ε) (-x) := by
        funext x
        simp [inverseFourier,coeff,fourier,dot,inner_neg_right]
        apply integral_congr_ae
        filter_upwards with ξ
        rw [real_inner_comm]
      rw [eq]
      exact ((continuous_const.mul (hi.comp continuous_neg)).mul τ.continuous).aestronglyMeasurable
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos] with ε hε
      filter_upwards with x
      by_cases hx : x ∈ tsupport τ
      · rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hh := hε x hx
        rw [dist_eq_norm] at hh
        have bd : ‖disp γ x‖ ≤ C := hC _ ⟨x,hx,rfl⟩
        exact (show ‖inverseFourier (g ε) x‖ ≤ ‖disp γ x‖ + ‖disp γ x - inverseFourier (g ε) x‖
          by simpa using norm_sub_le (disp γ x) (disp γ x - inverseFourier (g ε) x)).trans
            (add_le_add bd hh.le)
      simp [image_eq_zero_of_notMem_tsupport hx]
    · exact (τ.continuous.integrable_of_hasCompactSupport τ.hasCompactSupport).norm.const_mul _
    · filter_upwards with x
      by_cases hx : x ∈ tsupport τ
      · exact (hu.tendsto_at hx).mul tendsto_const_nhds
      simp [image_eq_zero_of_notMem_tsupport hx]
  apply tendsto_nhds_unique ht1
  let v := inverseFourierSchwartz n (sch τ)
  have hi : Integrable (fun ξ => γ ξ * v ξ) := by
    have he : (fun ξ => γ ξ * v ξ) = ⇑(SchwartzMap.smulLeftCLM ℂ γ v) :=
      funext fun ξ => (SchwartzMap.smulLeftCLM_apply_apply h.growth v ξ).symm
    rw [he]
    exact SchwartzMap.integrable _
  apply (remove_cutoff hχ hi).congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  change _ = testPairing (inverseFourier (g ε)) (sch τ)
  rw [inv_pair _ (hg _ (ne_of_gt he))]
  apply integral_congr_ae
  filter_upwards with ξ
  exact mul_right_comm (γ ξ) (v ξ) (χ (ε • ξ))

def response (a : E n → ℂ) (w : SchwartzTests n) :=
  fourierSchwartz n (SchwartzMap.smulLeftCLM ℂ a (inverseFourierSchwartz n w))

theorem response_eq {a : E n → ℂ} (ha : a.HasTemperateGrowth) (w : SchwartzTests n)
    (y : E n) (τ : Whole n) (ht : ∀ x, τ x = w (x + y)) :
    response a w y = testPairing a (inverseFourierSchwartz n (sch τ)) := by
  have eq (ξ : E n) : inverseFourier τ ξ =
      Complex.exp (-Complex.I * (dot ξ y : ℂ)) * inverseFourier w ξ := by
    unfold inverseFourier euclideanVolume
    rw [mul_left_comm]
    congr 1
    rw [← integral_const_mul]
    rw [← integral_add_right_eq_self (fun x => Complex.exp (-Complex.I * (dot ξ y : ℂ)) *
      (Complex.exp (Complex.I * (dot ξ x : ℂ)) * w x)) y]
    apply integral_congr_ae
    filter_upwards with x
    rw [ht]
    unfold dot
    rw [inner_add_right,Complex.ofReal_add,mul_add,Complex.exp_add,
      neg_mul,Complex.exp_neg]
    field_simp
  unfold response
  rw [forward_apply,inverse_apply]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [SchwartzMap.smulLeftCLM_apply_apply ha,inverse_apply]
  change _ = a ξ * inverseFourier τ ξ
  rw [eq,smul_eq_mul,mul_left_comm]

def tailCut (b : Whole n) := fun x => 1 - b x

theorem tail_growth (b : Whole n) : (tailCut b).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const (1 : ℂ)).sub (sch b).hasTemperateGrowth

def mult (a : E n → ℂ) (T : Tempered n) : Tempered n :=
  inverseFourierDual ((fourierDual T).comp (SchwartzMap.smulLeftCLM ℂ a))

theorem tail_equal (h : Multiplier γ) (u : DistributionSpace U) (σ : TestSpace U)
    (b : Whole n) (δ : ℝ) (hδ : 0 < δ)
    (hb : ∀ y ∈ tsupport σ, ∀ x : E n, ‖x‖ < δ → b (x + y) = 1)
    (k : SchwartzTests n) (hk : ∀ x, δ ≤ ‖x‖ → k x = disp γ x)
    (T : Tempered n)
    (ht : ∀ ψ : SchwartzTests n, T ψ =
      u (P102.U4.coefficientTestProduct ⟨ψ,ψ.smooth'.contDiffOn⟩ σ)) :
    ∀ φ : SchwartzTests n, mult γ T (SchwartzMap.smulLeftCLM ℂ (tailCut b) φ) =
      mult (fourier k) T (SchwartzMap.smulLeftCLM ℂ (tailCut b) φ) := by
  let B : SchwartzTests n →L[ℂ] SchwartzTests n := SchwartzMap.smulLeftCLM ℂ (tailCut b)
  have eq : (mult γ T) ∘ B = (mult (fourier k) T) ∘ B := by
    apply (P102.U4.testToSchwartz_denseRange n ℂ).equalizer
      ((mult γ T).continuous.comp B.continuous) ((mult (fourier k) T).continuous.comp B.continuous)
    funext v
    let w := B (sch v)
    have hw (x : E n) : w x = (1 - b x) * v x :=
      SchwartzMap.smulLeftCLM_apply_apply (tail_growth b) (sch v) x
    change T (response γ w) = T (response (fourier k) w)
    rw [ht,ht]
    apply congrArg u
    ext y
    change response γ w y * σ y = response (fourier k) w y * σ y
    by_cases hy : y ∈ tsupport σ
    · have hc : HasCompactSupport w := by
        apply IsCompact.of_isClosed_subset (show IsCompact (tsupport v) from v.hasCompactSupport)
          (isClosed_tsupport _)
        exact closure_mono fun x hx hv => hx (by rw [hw,show v x = 0 from hv,mul_zero])
      let τ : Whole n := ⟨fun x => w (x+y),w.smooth'.comp (contDiff_id.add contDiff_const),
        hc.comp_homeomorph (Homeomorph.addRight y),Set.subset_univ _⟩
      have hz (x : E n) (hx : ‖x‖ < δ) : τ x = 0 := by
        change w (x+y) = 0
        rw [hw,hb y hy x hx,sub_self,zero_mul]
      have h0 : (0 : E n) ∉ tsupport τ := by
        rw [tsupport,notMem_closure_iff_nhdsWithin_eq_bot,nhdsWithin,Filter.inf_principal_eq_bot]
        filter_upwards [Metric.ball_mem_nhds (0 : E n) hδ] with x hx
        exact fun hh => hh (hz x (by simpa [Metric.mem_ball] using hx))
      have hfk : (fourier k).HasTemperateGrowth := by
        rw [← forward_apply]
        exact SchwartzMap.hasTemperateGrowth _
      rw [response_eq h.growth w y τ (fun _ => rfl),response_eq hfk w y τ (fun _ => rfl),
        ← disp_test h τ h0,← inv_pair _ (by rw [← forward_apply];exact SchwartzMap.integrable _),
        (FourierScale.schwartz k).2.2.1]
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      change disp γ x * τ x = k x * τ x
      rcases lt_or_ge ‖x‖ δ with hx|hx
      · simp [hz x hx]
      rw [hk x hx]
    rw [image_eq_zero_of_notMem_tsupport hy,mul_zero,mul_zero]
  exact fun φ => congrFun eq φ

theorem tail_conditional : Expected.tail := by
  intro n U u σ b γ hb h
  obtain ⟨_,_,T,ht,hf,_⟩ := CompactTransform.localized u σ
  refine ⟨mult γ T,?_,?_⟩
  · intro φ
    let v := SchwartzMap.smulLeftCLM ℂ γ φ
    have eq : (fun ξ => γ ξ * localizedFourier u σ ξ * φ ξ) =
        fun ξ => localizedFourier u σ ξ * v ξ := by
      funext ξ
      unfold v
      rw [SchwartzMap.smulLeftCLM_apply_apply h.growth,smul_eq_mul]
      ring
    unfold mult testPairing
    rw [((TemperedTransform.dual n).2.2 _).2,eq]
    exact hf v
  have hs : tsupport σ ⊆ interior {x | b x = 1} := fun x hx => mem_interior_iff_mem_nhds.mpr (hb x hx)
  obtain ⟨δ,hδ,hd⟩ := (show IsCompact (tsupport σ) from σ.hasCompactSupport).exists_cthickening_subset_open
    isOpen_interior hs
  have hb' (y : E n) (hy : y ∈ tsupport σ) (x : E n) (hx : ‖x‖ < δ) : b (x+y) = 1 :=
    (show interior {x | b x = 1} ⊆ {x | b x = 1} from interior_subset) (hd (Metric.mem_cthickening_of_dist_le (x+y) y δ _ hy
      (by rw [dist_eq_norm,add_sub_cancel_right];exact hx.le)))
  obtain ⟨k,hk⟩ := disp_schwartz h δ hδ
  let g := SchwartzMap.smulLeftCLM ℂ (localizedFourier u σ) (fourierSchwartz n k)
  let f := inverseFourierSchwartz n g
  refine ⟨SchwartzMap.smulLeftCLM ℂ (tailCut b) f,fun φ =>
    ⟨SchwartzMap.smulLeftCLM ℂ (tailCut b) φ,fun x =>
      SchwartzMap.smulLeftCLM_apply_apply (tail_growth b) φ x,?_⟩⟩
  rw [tail_equal h u σ b δ hδ hb' k hk T ht]
  have H (ψ : SchwartzTests n) : mult (fourier k) T ψ = testPairing f ψ := by
    let v := inverseFourierSchwartz n ψ
    change fourierDual T (SchwartzMap.smulLeftCLM ℂ (fourier k) v) =
      testPairing (inverseFourierSchwartz n g) ψ
    rw [inverse_apply,inv_pair _ (SchwartzMap.integrable _),(hf _).2]
    apply integral_congr_ae
    filter_upwards with ξ
    have hfk : (fourier k).HasTemperateGrowth := by
      rw [← forward_apply]
      exact SchwartzMap.hasTemperateGrowth _
    unfold g v
    rw [SchwartzMap.smulLeftCLM_apply_apply hfk,SchwartzMap.smulLeftCLM_apply_apply
      (localized_growth u σ),forward_apply,smul_eq_mul,smul_eq_mul,mul_assoc]
  rw [H]
  apply integral_congr_ae
  filter_upwards with x
  rw [SchwartzMap.smulLeftCLM_apply_apply (tail_growth b),SchwartzMap.smulLeftCLM_apply_apply
    (tail_growth b),smul_eq_mul,smul_eq_mul]
  ring

end JointExpansions.AN19.DetectorConstruction

theorem _root_.«JointExpansions».«AN19».«DetectorConstruction».«smooth» : _root_.«JointExpansions».«AN19».«DetectorConstruction».«Expected».«smooth» :=
  @_root_.«JointExpansions».«AN19».«DetectorConstruction».«smooth_conditional» (@_root_.«JointExpansions».«AN19».«LocalMapping».«mapping»)
theorem _root_.«JointExpansions».«AN19».«DetectorConstruction».«sobolev» : _root_.«JointExpansions».«AN19».«DetectorConstruction».«Expected».«sobolev» :=
  @_root_.«JointExpansions».«AN19».«DetectorConstruction».«sobolev_conditional» (@_root_.«JointExpansions».«AN19».«LocalMapping».«mapping»)
theorem _root_.«JointExpansions».«AN19».«DetectorConstruction».«tail» : _root_.«JointExpansions».«AN19».«DetectorConstruction».«Expected».«tail» :=
  @_root_.«JointExpansions».«AN19».«DetectorConstruction».«tail_conditional»
