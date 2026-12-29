import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C01_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactSymbolTransform
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.AmplitudeTaylor
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.AmplitudeClassical
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.AmplitudeReduction
open Bookkeeping KernelLimit CompactSymbolTransform
variable {n : ℕ} {p : Amplitude n}

theorem cut_zero {z : Base n} (hz : z ∉ baseSupport p) (χ : E n → ℂ) (ε : ℝ) :
    cutoffKernel p χ ε z = 0 := by
  have e (ξ : E n) : p (z.1,z.2,ξ) = 0 := by
    by_contra h
    exact hz (subset_closure (show z ∈ {w : Base n | ∃ ξ, p (w.1,w.2,ξ) ≠ 0} from ⟨ξ,h⟩))
  simp [cutoffKernel, inverseFourier, e]

theorem lim_zero {z : Base n} (hz : z ∉ baseSupport p) : limitK p z = 0 := by
  unfold limitK
  simp [cut_zero hz]
  exact tendsto_const_nhds.limUnder_eq

theorem away : Expected.away := by
  intro n U m p K hp hK ha
  have hg := good_of_amp hp
  have hc : IsClosed (baseSupport p) := isClosed_closure
  have off (z : Base n) (hz : z ∈ kernelDomain U) (hs : z ∈ baseSupport p) :
      z ∈ offDiag U := by
    refine ⟨hz, fun e => ha z.1 hz.1 ?_⟩
    exact (show (z.1,z.1) = z from Prod.ext rfl e).symm ▸ hs
  refine ⟨limitK p, ?_, ?_⟩
  · intro z hz
    by_cases hs : z ∈ baseSupport p
    · exact ((limit_rule.smooth hg).contDiffAt
        ((open_offDiag U).mem_nhds (off z hz hs))).contDiffWithinAt
    · have eq : limitK p =ᶠ[𝓝 z] (fun _ => 0) := by
        filter_upwards [hc.isOpen_compl.mem_nhds hs] with w hw using lim_zero hw
      exact (contDiffAt_const.congr_of_eventuallyEq eq).contDiffWithinAt
  intro φ
  let T := tsupport φ ∩ baseSupport p
  have ht : IsCompact T := IsCompact.inter_right φ.hasCompactSupport hc
  have sub : T ⊆ offDiag U := fun z hz => off z (φ.tsupport_subset hz.1) hz.2
  obtain ⟨V,hV,hTV,hVo⟩ := ht.exists_isOpen_closure_subset ((open_offDiag U).mem_nhdsSet.mpr sub)
  obtain ⟨b,hb,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV ht.isClosed hTV
  let f := fun z => (b z : ℂ) * φ z
  have sf : tsupport f ⊆ tsupport φ := closure_mono (fun _ h => right_ne_zero_of_mul h)
  have so : tsupport f ⊆ offDiag U := by
    apply Set.Subset.trans _ hVo
    rw [← hs]
    apply closure_mono
    intro z hz
    change (b z : ℂ) * φ z ≠ 0 at hz
    exact fun h => hz (by simp [show b z = 0 from h])
  let ψ : KernelTest U := ⟨f, (Complex.ofRealCLM.contDiff.comp hb).mul φ.contDiff,
    IsCompact.of_isClosed_subset φ.hasCompactSupport (isClosed_tsupport _) sf,
    sf.trans φ.tsupport_subset⟩
  have same (k : Base n → ℂ) (hk : ∀ z, z ∉ baseSupport p → k z = 0) :
      kernelPairing k φ = kernelPairing k ψ := by
    apply integral_congr_ae
    filter_upwards with z
    change k z * φ z = k z * ((b z : ℂ) * φ z)
    by_cases hz : z ∈ baseSupport p
    · by_cases h : z ∈ tsupport φ
      · simp [(he z).mp ⟨h,hz⟩]
      · simp [image_eq_zero_of_notMem_tsupport h]
    · simp [hk z hz]
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  have e : K φ = K ψ := by
    apply tendsto_nhds_unique (hK χ hχ φ)
    exact (hK χ hχ ψ).congr' (.of_forall fun ε =>
      (same _ (fun _ hz => cut_zero hz χ ε)).symm)
  rw [e, same _ (fun _ hz => lim_zero hz)]
  exact pairing_of_uniform hp hK (limit_rule.smooth hg).continuousOn ψ so hχ
    (hg.uniformK hχ so ψ.hasCompactSupport)

theorem smooth_term (hp : ContDiff ℝ ∞ p) (α : MI n) : ContDiff ℝ ∞ (term α p) := by
  have h (ds : List (Triple n)) : ContDiff ℝ ∞ (partials ds p) :=
    contDiffOn_univ.mp (smooth_partials isOpen_univ hp.contDiffOn ds)
  exact contDiff_const.mul ((h _).comp (show ContDiff ℝ ∞ (fun z : Base n => (z.1,z.1,z.2))
    from contDiff_fst.prodMk (contDiff_fst.prodMk contDiff_snd)))

theorem expansion_of_estimates (he : Expected.estimates) : Expected.expansion := by
  intro n X Y m p hx hy hp N hn
  have hs := (reduction hx hy hp).2.1
  have ha : ContDiff ℝ ∞ (symbol p) := contDiffOn_univ.mp (by simpa using hs.2.1)
  have hb : ContDiff ℝ ∞ p := hp.compactBase.1
  refine ⟨isOpen_univ, ?_, ?_⟩
  · unfold remainder
    simp only [Finset.sum_apply, Pi.sub_def]
    exact (ha.sub (ContDiff.sum (fun i _ => smooth_term hb i))).contDiffOn
  intro K _ _ μ ν
  obtain ⟨d,C,hC,h⟩ := he (m := m) hx hy N hn μ ν
  obtain ⟨M,hM,hb'⟩ := finite_control hx hy hp d
  exact ⟨C * M, mul_nonneg hC hM, fun x _ ξ => h hp hM hb' x ξ⟩

def xy (n : ℕ) : Triple n →L[ℝ] Base n :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

def scaleBase (b : Base n → ℂ) (p : Amplitude n) : Amplitude n :=
  fun w => b (xy n w) * p w

variable {U : Set (E n)} {m : ℝ} {X Y : Set (E n)}

theorem zero_outside (hx : IsCompact X) (hy : IsCompact Y)
    (hs : ∀ x y ξ, p (x,y,ξ) ≠ 0 → x ∈ X ∧ y ∈ Y)
    {z : Triple n} (hz : xy n z ∉ X ×ˢ Y) : p =ᶠ[𝓝 z] 0 := by
  filter_upwards [((hx.isClosed.prod hy.isClosed).isOpen_compl.preimage
    (xy n).continuous).mem_nhds hz] with w hw
  exact Classical.byContradiction fun h => hw (hs _ _ _ h)

theorem partials_congr {z : Triple n} {q : Amplitude n} (h : p =ᶠ[𝓝 z] q)
    (ds : List (Triple n)) : partials ds p z = partials ds q z := by
  induction ds generalizing z with
  | nil => exact h.self_of_nhds
  | cons v ds ih =>
    have e : partials ds p =ᶠ[𝓝 z] partials ds q :=
      h.eventually_nhds.mono fun _ hw => ih hw
    exact congrArg (fun L : Triple n →L[ℝ] ℂ => L v) e.fderiv_eq

theorem extend_supported (hp : IsAmplitude U m p)
    (hx : IsCompact X) (hxu : X ⊆ U) (hy : IsCompact Y) (hyu : Y ⊆ U)
    (hs : ∀ x ∈ U, ∀ y ∈ U, ∀ ξ, p (x,y,ξ) ≠ 0 → x ∈ X ∧ y ∈ Y) :
    Supported X Y m (extend U p) := by
  have h (x y ξ) (hne : extend U p (x,y,ξ) ≠ 0) : x ∈ X ∧ y ∈ Y := by
    by_cases hu : (x,y,ξ) ∈ U ×ˢ U ×ˢ (Set.univ : Set (E n))
    · exact hs x hu.1 y hu.2.1 ξ (by simpa [extend,hu] using hne)
    · exact False.elim (hne (Set.indicator_of_notMem hu _))
  have ho := hp.1.prod (hp.1.prod (isOpen_univ (X := E n)))
  have eq {w : Triple n} (hw : xy n w ∈ X ×ˢ Y) : extend U p =ᶠ[𝓝 w] p := by
    filter_upwards [ho.mem_nhds (show w ∈ U ×ˢ U ×ˢ Set.univ from
      ⟨hxu hw.1,hyu hw.2,trivial⟩)] with t ht using Set.indicator_of_mem ht p
  refine ⟨⟨isOpen_univ, ?_, ?_⟩, h⟩
  · intro w _
    by_cases hw : xy n w ∈ X ×ˢ Y
    · exact ((hp.2.1.contDiffAt (ho.mem_nhds ⟨hxu hw.1,hyu hw.2,trivial⟩)).congr_of_eventuallyEq
        (eq hw)).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (zero_outside hx hy h hw)).contDiffWithinAt
  intro K _ _ L _ _ α γ β
  obtain ⟨C,hC,hb⟩ := hp.2.2 X hxu hx Y hyu hy α γ β
  refine ⟨C,hC,?_⟩
  intro x _ y _ ξ
  by_cases hw : xy n (x,y,ξ) ∈ X ×ˢ Y
  · rw [partials_congr (eq hw)]
    exact hb x hw.1 y hw.2 ξ
  · rw [zero_partials (zero_outside hx hy h hw),norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (rho_pos _).le _)

theorem add_partials {q : Amplitude n} (ho : IsOpen U)
    (hp : ContDiffOn ℝ ∞ p (U ×ˢ U ×ˢ Set.univ))
    (hq : ContDiffOn ℝ ∞ q (U ×ˢ U ×ˢ Set.univ)) (ds : List (Triple n)) :
    Set.EqOn (partials ds (p + q)) (partials ds p + partials ds q) (U ×ˢ U ×ˢ Set.univ) := by
  have h := ho.prod (ho.prod (isOpen_univ (X := E n)))
  induction ds with
  | nil => exact fun _ _ => rfl
  | cons v ds ih =>
    intro w hw
    have hn := h.mem_nhds hw
    change fderiv ℝ (partials ds (p+q)) w v = _
    rw [(ih.eventuallyEq_of_mem hn).fderiv_eq, fderiv_add
      (((smooth_partials h hp ds).contDiffAt hn).differentiableAt (by simp))
      (((smooth_partials h hq ds).contDiffAt hn).differentiableAt (by simp))]
    rfl

def weightBound (X Y : Set (E n)) (s : ℝ) (p : Amplitude n) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ X, ∀ y ∈ Y, ∀ ξ, ‖p (x,y,ξ)‖ ≤ C * rho ξ ^ s

def allBase (X Y : Set (E n)) (s : ℝ) (p : Amplitude n) : Prop :=
  ∀ l : List (Side n), weightBound X Y s (partials (l.map liftDir) p)

theorem scale_smooth {b : Base n → ℂ} (hb : ContDiff ℝ ∞ b)
    {S : Set (Triple n)} (hp : ContDiffOn ℝ ∞ p S) :
    ContDiffOn ℝ ∞ (scaleBase b p) S :=
  (hb.comp (xy n).contDiff).contDiffOn.mul hp

theorem scale_deriv {b : Base n → ℂ} (hb : ContDiff ℝ ∞ b)
    {z : Triple n} (hp : ContDiffAt ℝ ∞ p z) (v : Triple n) :
    fderiv ℝ (scaleBase b p) z v =
      b (xy n z) * fderiv ℝ p z v + fderiv ℝ b (xy n z) (xy n v) * p z := by
  change fderiv ℝ (fun w => (b ∘ xy n) w * p w) z v = _
  rw [fderiv_fun_mul ((hb.comp (xy n).contDiff).differentiable (by simp) z)
    (hp.differentiableAt (by simp)), fderiv_comp z (hb.differentiable (by simp) _)
    ((xy n).differentiable _)]
  simp [mul_comm]

theorem scale_all {b : Base n → ℂ} (ho : IsOpen U)
    (hx : IsCompact X) (hxu : X ⊆ U) (hy : IsCompact Y) (hyu : Y ⊆ U)
    (hb : ContDiff ℝ ∞ b) (hp : ContDiffOn ℝ ∞ p (U ×ˢ U ×ˢ Set.univ))
    (h : allBase X Y m p) : allBase X Y m (scaleBase b p) := by
  have op := ho.prod (ho.prod (isOpen_univ (X := E n)))
  intro l
  induction l using List.reverseRecOn generalizing p b with
  | nil =>
    obtain ⟨C,hC,bc⟩ := h []
    obtain ⟨D,bd⟩ := (hx.prod hy).exists_bound_of_continuousOn hb.continuous.continuousOn
    refine ⟨|D| * C, by positivity, ?_⟩
    intro x ax y ay ξ
    change ‖b (x,y) * p (x,y,ξ)‖ ≤ _
    rw [norm_mul,mul_assoc]
    exact mul_le_mul ((bd (x,y) ⟨ax,ay⟩).trans (le_abs_self _))
      (bc x ax y ay ξ) (norm_nonneg _) (abs_nonneg _)
  | append_singleton l v ih =>
    let q := baseDer v p
    let c := fun z => fderiv ℝ b z (xy n (liftDir v))
    have hq : ContDiffOn ℝ ∞ q (U ×ˢ U ×ˢ Set.univ) :=
      (hp.fderiv_of_isOpen (m := ∞) op (by simp)).clm_apply contDiffOn_const
    have hc : ContDiff ℝ ∞ c :=
      (hb.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have aq : allBase X Y m q := by
      intro k
      simpa only [List.map_append, List.map_singleton, partials, List.foldr_append,
        List.foldr_cons,List.foldr_nil,q,baseDer] using! h (k ++ [v])
    obtain ⟨C,hC,bc⟩ := ih hb hq aq
    obtain ⟨D,hD,bd⟩ := ih hc hp h
    refine ⟨C+D,add_nonneg hC hD,?_⟩
    intro x ax y ay ξ
    have hw : (x,y,ξ) ∈ U ×ˢ U ×ˢ (Set.univ : Set (E n)) := ⟨hxu ax,hyu ay,trivial⟩
    have e : baseDer v (scaleBase b p) =ᶠ[𝓝 (x,y,ξ)] scaleBase b q + scaleBase c p := by
      filter_upwards [op.mem_nhds hw] with z hz using
        scale_deriv hb (hp.contDiffAt (op.mem_nhds hz)) (liftDir v)
    rw [List.map_append, List.map_singleton]
    change ‖partials (l.map liftDir ++ [liftDir v]) _ _‖ ≤ _
    have eq : partials (l.map liftDir ++ [liftDir v]) (scaleBase b p) =
        partials (l.map liftDir) (baseDer v (scaleBase b p)) := by
      unfold partials
      rw [List.foldr_append]
      rfl
    rw [eq, partials_congr e, add_partials ho (scale_smooth hb hq) (scale_smooth hc hp) _ hw,
      Pi.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (bc x ax y ay ξ) (bd x ax y ay ξ))

def freqWord (l : List (E n)) : List (Triple n) := l.map fun v => (0,0,v)

theorem scale_freq {b : Base n → ℂ} (ho : IsOpen U) (hb : ContDiff ℝ ∞ b)
    (hp : ContDiffOn ℝ ∞ p (U ×ˢ U ×ˢ Set.univ)) (l : List (E n)) :
    Set.EqOn (partials (freqWord l) (scaleBase b p))
      (scaleBase b (partials (freqWord l) p)) (U ×ˢ U ×ˢ Set.univ) := by
  have op := ho.prod (ho.prod (isOpen_univ (X := E n)))
  induction l with
  | nil => exact fun _ _ => rfl
  | cons v l ih =>
    intro z hz
    have hn := op.mem_nhds hz
    change fderiv ℝ (partials (freqWord l) (scaleBase b p)) z (0,0,v) = _
    rw [(ih.eventuallyEq_of_mem hn).fderiv_eq,
      scale_deriv hb ((smooth_partials op hp _).contDiffAt hn),
      show xy n (0,0,v) = 0 from rfl, map_zero, zero_mul, add_zero]
    rfl

theorem split_word (l t : List (Triple n)) (p : Amplitude n) :
    partials (l ++ t) p = partials l (partials t p) := by
  simp [partials,List.foldr_append]

theorem scale_amp {b : Base n → ℂ} (hb : ContDiff ℝ ∞ b) (hp : IsAmplitude U m p) :
    IsAmplitude U m (scaleBase b p) := by
  refine ⟨hp.1, scale_smooth hb hp.2.1, ?_⟩
  intro X hxu hx Y hyu hy α γ β
  have op := hp.1.prod (hp.1.prod (isOpen_univ (X := E n)))
  let t := freqWord (coords β)
  have ha : allBase X Y (m - degree β) (partials t p) := by
    intro l
    obtain ⟨a,c,h⟩ := base_perm l
    obtain ⟨C,hC,bc⟩ := hp.2.2 X hxu hx Y hyu hy a c β
    refine ⟨C,hC,?_⟩
    intro x ax y ay ξ
    rw [← split_word,partials_perm op hp.2.1 (h.append_right t)
      (show (x,y,ξ) ∈ U ×ˢ U ×ˢ Set.univ from ⟨hxu ax,hyu ay,trivial⟩)]
    exact bc x ax y ay ξ
  let l : List (Side n) := (blocks (List.finRange n) α).map Sum.inl ++
    (blocks (List.finRange n) γ).map Sum.inr
  have el : l.map liftDir = (coords α).map (fun v => (v,0,0)) ++
      (coords γ).map (fun v => (0,v,0)) := by
    simp [l,blocks,coords,List.map_flatMap,liftDir,unitDir,axis]
  obtain ⟨C,hC,bc⟩ := scale_all hp.1 hx hxu hy hyu hb (smooth_partials op hp.2.1 t) ha l
  refine ⟨C,hC,?_⟩
  intro x ax y ay ξ
  have hw : (x,y,ξ) ∈ U ×ˢ U ×ˢ (Set.univ : Set (E n)) := ⟨hxu ax,hyu ay,trivial⟩
  erw [← el,split_word,partials_congr ((scale_freq hp.1 hb hp.2.1 (coords β)).eventuallyEq_of_mem
    (op.mem_nhds hw))]
  exact bc x ax y ay ξ

theorem scale_supported {b : Base n → ℂ} (hb : ContDiff ℝ ∞ b)
    (hx : IsCompact X) (hu : X ⊆ U) (hs : Function.support b ⊆ X ×ˢ X)
    (hp : IsAmplitude U m p) : Supported X X m (scaleBase b p) := by
  have h (x y ξ) (hne : scaleBase b p (x,y,ξ) ≠ 0) : x ∈ X ∧ y ∈ X :=
    hs (show (x,y) ∈ Function.support b from left_ne_zero_of_mul hne)
  have eq : extend U (scaleBase b p) = scaleBase b p := by
    funext w
    by_cases hw : w ∈ U ×ˢ U ×ˢ (Set.univ : Set (E n))
    · exact Set.indicator_of_mem hw _
    rw [extend,Set.indicator_of_notMem hw]
    exact Eq.symm (Classical.byContradiction fun ne =>
      hw ⟨hu (h _ _ _ ne).1,hu (h _ _ _ ne).2,trivial⟩)
  rw [← eq]
  exact extend_supported (scale_amp hb hp) hx hu hx hu (fun x _ y _ => h x y)

theorem scale_classical {b : Base n → ℂ} (hb : ContDiff ℝ ∞ b)
    (hx : IsCompact X) (hu : X ⊆ U) (hs : Function.support b ⊆ X ×ˢ X)
    (hp : ClassicalAmplitude U m p) : ClassicalAmplitude Set.univ m (scaleBase b p) := by
  obtain ⟨ha,χ,a,hχ,hh,hr⟩ := hp
  refine ⟨(scale_supported hb hx hu hs ha).1,χ,fun j => scaleBase b (a j),hχ,?_,?_⟩
  · intro j
    constructor
    · intro w hw
      by_cases h : xy n w ∈ X ×ˢ X
      · have op := ha.1.prod (ha.1.prod (isOpen_ne_fun continuous_id' (continuous_const (y := (0 : E n)))))
        exact ((scale_smooth hb (hh j).1).contDiffAt
          (op.mem_nhds ⟨hu h.1,hu h.2,hw.2.2⟩)).contDiffWithinAt
      · have e : scaleBase b (a j) =ᶠ[𝓝 w] 0 :=
          zero_outside hx hx (fun x y _ ne =>
            hs (show (x,y) ∈ Function.support b from left_ne_zero_of_mul ne)) h
        exact (contDiffAt_const.congr_of_eventuallyEq e).contDiffWithinAt
    · intro x _ y _ ξ hξ r hr'
      change b (x,y) * a j (x,y,r • ξ) = _ • (b (x,y) * a j (x,y,ξ))
      by_cases h : b (x,y) = 0
      · simp [h]
      have hxy := hs (show (x,y) ∈ Function.support b from h)
      rw [(hh j).2 x (hu hxy.1) y (hu hxy.2) ξ hξ r hr', mul_smul_comm]
  intro N hN
  have h := (scale_supported hb hx hu hs (hr N hN)).1
  convert h using 1
  funext w
  simp only [scaleBase,mul_sub,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem bump (ho : IsOpen U) {S : Set (E n)} (hc : IsCompact S) (hs : S ⊆ U) :
    ∃ (X : Set (E n)) (b : Base n → ℂ), IsCompact X ∧ X ⊆ U ∧ ContDiff ℝ ∞ b ∧
      Function.support b ⊆ X ×ˢ X ∧ ∀ᶠ z in 𝓝ˢ (S ×ˢ S), b z = 1 := by
  obtain ⟨X,hX,hSX,hU⟩ := exists_compact_between hc ho hs
  obtain ⟨Y,hY,hSY,hYX⟩ := exists_compact_between hc isOpen_interior hSX
  obtain ⟨b,hb,_,hbs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_interior.prod isOpen_interior) (hY.prod hY).isClosed (Set.prod_mono hYX hYX)
  refine ⟨X,fun z => (b z : ℂ),hX,hU,Complex.ofRealCLM.contDiff.comp hb,?_,?_⟩
  · intro z hz
    have h : z ∈ Function.support b := fun e => hz (by simp [e])
    rw [hbs] at h
    exact ⟨interior_subset h.1,interior_subset h.2⟩
  · filter_upwards [(isOpen_interior.prod isOpen_interior).mem_nhdsSet.mpr
      (Set.prod_mono hSY hSY)] with z hz
    simp [(he z).mp ⟨interior_subset hz.1,interior_subset hz.2⟩]

theorem localization : Expected.localization := by
  intro n U m p hp S hs hc
  obtain ⟨X,b,hX,hU,hb,hbs,he⟩ := bump hp.1 hc hs
  refine ⟨X, scaleBase b p,hX,hU,scale_supported hb hX hU hbs hp,?_,
    scale_classical hb hX hU hbs⟩
  filter_upwards [he] with z hz
  intro ξ
  change b z * _ = _
  rw [hz,one_mul]

theorem extension : Expected.extension := by
  intro n U X Y m p hp hx hxu hy hyu hs
  refine ⟨extend_supported hp hx hxu hy hyu hs,?_⟩
  intro hc
  obtain ⟨Z,b,hZ,hU,hb,hbs,he⟩ := bump hp.1 (hx.union hy) (Set.union_subset hxu hyu)
  have eq : extend U p = scaleBase b p := by
    funext w
    change extend U p w = b (w.1,w.2.1) * p w
    by_cases hw : w ∈ U ×ˢ U ×ˢ (Set.univ : Set (E n))
    · rw [extend,Set.indicator_of_mem hw]
      by_cases h : p w = 0
      · rw [h,mul_zero]
      have hz := hs w.1 hw.1 w.2.1 hw.2.1 w.2.2 h
      have e : b (w.1,w.2.1) = 1 := subset_of_mem_nhdsSet he
        (show (w.1,w.2.1) ∈ (X ∪ Y) ×ˢ (X ∪ Y) from ⟨Or.inl hz.1,Or.inr hz.2⟩)
      rw [e,one_mul]
    · have e : b (w.1,w.2.1) = 0 := by
        by_contra h
        have hz := hbs (show (w.1,w.2.1) ∈ Function.support b from h)
        exact hw ⟨hU hz.1,hU hz.2,trivial⟩
      rw [extend, Set.indicator_of_notMem hw,e,zero_mul]
  rw [eq]
  exact scale_classical hb hZ hU hbs hc

def yDirs (l : List (Fin n)) := l.map (fun i => liftDir (Sum.inr i))

theorem transform_y (hx : IsCompact X) (hy : IsCompact Y) (hp : CompactBase X Y p)
    (x ξ η : E n) (l : List (Fin n)) :
    (l.map (fun i => (η i : ℂ))).prod * transform p η (x,ξ) =
    (-Complex.I) ^ l.length * transform (partials (yDirs l) p) η (x,ξ) := by
  induction l with
  | nil => simp [yDirs,partials]
  | cons i l ih =>
    have h := transform_factor hx hy (compact_partials hx hy hp (yDirs l)) i x ξ η
    unfold factor at h
    rw [List.map_cons,List.prod_cons,mul_assoc,ih,List.length_cons,pow_succ]
    change _ = _ * transform (dp (liftDir (.inr i)) (partials (yDirs l) p)) η (x,ξ)
    rw [show transform (dp (liftDir (.inr i)) (partials (yDirs l) p)) η (x,ξ) =
        Complex.I * (η i : ℂ) * transform (partials (yDirs l) p) η (x,ξ) by
      linear_combination -h]
    ring_nf
    simp [Complex.I_sq]

theorem monomial_blocks (α : MI n) (η : E n) :
    ((blocks (List.finRange n) α).map (fun i => (η i : ℂ))).prod =
      ∏ i, (η i : ℂ) ^ α i := by
  have e (l : List (Fin n)) : ((blocks l α).map (fun i => (η i : ℂ))).prod =
      (l.map (fun i => (η i : ℂ) ^ α i)).prod := by
    induction l with
    | nil => simp [blocks]
    | cons a l ih =>
      unfold blocks at *
      rw [List.flatMap_cons,List.map_append,List.prod_append,ih]
      simp
  rw [e, ← List.prod_toFinset _ (List.nodup_finRange n),
    show (List.finRange n).toFinset = Finset.univ by ext; simp]

theorem moment (hx : IsCompact X) (hy : IsCompact Y) (hp : CompactBase X Y p)
    (x ξ : E n) (α : MI n) :
    let f := fun η : E n => (∏ i, (η i : ℂ) ^ α i) * transform p η (x,ξ)
    Integrable f ∧ coeff n * (∫ η, f η) =
      (-Complex.I) ^ degree α *
      partials ((coords α).map (fun v => ((0 : E n),v,(0 : E n)))) p (x,x,ξ) := by
  let l := blocks (List.finRange n) α
  let q := partials (yDirs l) p
  obtain ⟨hs,hc⟩ := slice_data hx hy (compact_partials hx hy hp (yDirs l)) x ξ
  let u : Test n := ⟨slice q x ξ,hs,hc,Set.subset_univ _⟩
  have e : (fun η : E n => (∏ i, (η i : ℂ) ^ α i) * transform p η (x,ξ)) =
      fun η => (-Complex.I) ^ l.length * fourier u η := by
    funext η
    rw [← monomial_blocks]
    exact transform_y hx hy hp x ξ η l
  dsimp only
  rw [e]
  refine ⟨(test_fourier_int u).const_mul _,?_⟩
  have h : coeff n * (∫ η, fourier u η) = q (x,x,ξ) := by
    have he : inverseFourier (fourier (slice q x ξ)) 0 = slice q x ξ 0 :=
      congrFun (FourierScale.schwartz (n := n) (hc.toSchwartzMap hs)).2.2.1 0
    simpa [inverseFourier,dot,euclideanVolume,slice,coeff,u] using he
  have hl : l.length = degree α := by
    simp [l,blocks,List.length_flatMap, ← List.sum_toFinset _ (List.nodup_finRange n), degree]
  have hy' : yDirs l = (coords α).map (fun v => ((0 : E n),v,(0 : E n))) := by
    simp [yDirs,l,blocks,coords,List.map_flatMap,liftDir,unitDir,axis]
  rw [integral_const_mul,mul_left_comm,h,hl,← hy']

open AmplitudeTaylor (xidir taylorTerm directions errorIntegrand TaylorBound)
open AmplitudeClassical (diagMap const_partials)

theorem term_integral (hx : IsCompact X) (hy : IsCompact Y) (hp : CompactBase X Y p)
    (ds : List (Base n)) (w : Base n) (α : MI n) :
    Integrable (taylorTerm p ds w α) ∧
    partials ds (term α p) w = coeff n * ∫ η, taylorTerm p ds w α η := by
  let ts := (coords α).map (fun v => ((0 : E n),(0 : E n),v))
  let ys := (coords α).map (fun v => ((0 : E n),v,(0 : E n)))
  let d := (xidir α ++ ds).map diag
  have hq := compact_partials hx hy hp d
  obtain ⟨hi,he⟩ := moment hx hy hq w.1 w.2 α
  unfold taylorTerm
  simp_rw [transform_partials hx hy hp]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,mul_left_comm,he]
  have hs := compact_partials hx hy hp (ts ++ ys)
  let c := (-Complex.I) ^ degree α / ∏ i, (Nat.factorial (α i) : ℂ)
  change partials ds (fun z => c * (partials (ts ++ ys) p ∘ diagMap n) z) w = _
  rw [const_partials _ _ (hs.1.comp (diagMap n).contDiff)]
  dsimp only
  rw [
    pull_partials isOpen_univ hs.1.contDiffOn (diagMap n) ds w (Set.mem_univ _), ← split_word,
    ← split_word]
  have perm : (ds.map (diagMap n) ++ (ts ++ ys)).Perm (ys ++ d) := by
    have ed : d = ts ++ ds.map (diagMap n) := by
      unfold d xidir
      rw [List.map_append,List.map_map]
      rfl
    rw [ed,← List.append_assoc]
    exact (List.perm_append_comm.trans ((List.perm_append_comm).append_left ys))
  rw [partials_perm isOpen_univ hp.1.contDiffOn perm (Set.mem_univ _)]
  change c * partials (ys ++ d) p (w.1,w.1,w.2) = _ * (_ * partials (ys ++ d) p (w.1,w.1,w.2))
  unfold c
  ring

theorem sub_sum_partials (a : Sym n) (s : Finset (MI n)) (f : MI n → Sym n)
    (ha : ContDiff ℝ ∞ a) (hf : ∀ i, ContDiff ℝ ∞ (f i)) (ds : List (Base n)) :
    partials ds (a - ∑ i ∈ s, f i) =
      fun w => partials ds a w - ∑ i ∈ s, partials ds (f i) w := by
  induction ds with
  | nil =>
    funext w
    simp [partials]
  | cons v ds ih =>
    have h {g : Sym n} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (partials ds g) :=
      contDiffOn_univ.mp (smooth_partials isOpen_univ hg.contDiffOn ds)
    funext w
    change fderiv ℝ (partials ds _) w v = _
    rw [ih, fderiv_fun_sub ((h ha).differentiable (by simp) w)
      ((ContDiff.sum (s := s) (fun i _ => h (hf i))).differentiable (by simp) w),
      fderiv_fun_sum (fun i _ => (h (hf i)).differentiable (by simp) w)]
    simp only [sub_apply, sum_apply]
    rfl

theorem remainder_integral (hx : IsCompact X) (hy : IsCompact Y) (hp : Supported X Y m p)
    (N : ℕ) (μ ν : MI n) (x ξ : E n) :
    mixed μ ν (remainder p N) (x,ξ) = coeff n * ∫ η, errorIntegrand p N μ ν x ξ η := by
  have h := differentiate_symbol hx hy hp
  have ht := term_integral hx hy hp.compactBase (directions μ ν) (x,ξ)
  have hi : Integrable (fun η => mixed μ ν (transform p η) (x,ξ+η)) := by
    let b : List (Side n) := (blocks (List.finRange n) μ).map Sum.inl ++
      (blocks (List.finRange n) ν).map Sum.inr
    have e : directions μ ν = b.map unitDir := by
      simp [directions,xidir,b,coords,blocks,List.map_flatMap,unitDir,axis]
    have hc : Continuous (J p b (x,ξ)) := by
      simpa only [Function.comp_def] using (J_smooth hx hy hp.compactBase b).continuous.comp
        (show Continuous (fun η : E n => ((x,ξ),η)) by fun_prop)
    obtain ⟨B,hB,hb⟩ := J_bound hx hy hp b {(x,ξ)} isCompact_singleton
    change Integrable (fun η : E n => partials (directions μ ν) (transform p η) (x,ξ+η))
    rw [e]
    exact hB.mono' hc.aestronglyMeasurable (.of_forall (hb _ (Set.mem_singleton _)))
  have hs (i : MI n) (_ : i ∈ indices n N) := (ht i).1
  unfold errorIntegrand
  rw [integral_sub hi (integrable_finsetSum _ hs), integral_finsetSum _ hs, mul_sub,
    Finset.mul_sum, ← h.2 μ ν x ξ]
  change partials (directions μ ν) (symbol p - ∑ i ∈ indices n N, term i p) (x,ξ) = _
  rw [sub_sum_partials _ _ _ h.1 (smooth_term hp.compactBase.1)]
  exact congrArg (fun z => mixed μ ν (symbol p) (x,ξ) - z)
    (Finset.sum_congr rfl fun i _ => (ht i).2)

theorem estimates_of_taylor (ht : TaylorBound) : Expected.estimates := by
  intro n X Y m hx hy N hn μ ν
  let s := m - N - degree ν
  obtain ⟨L,hL⟩ := exists_nat_gt ((N : ℝ) + |s| + Module.finrank ℝ (E n))
  obtain ⟨d,C,hC,h⟩ := ht (m := m) hx hy N hn μ ν L
  let B := fun η : E n => rho η ^ ((N : ℝ) + |s| - L)
  have hi : Integrable B := rho_int (s := (N : ℝ) + |s| - L) (by linarith)
  have hb : 0 ≤ ∫ η, B η := integral_nonneg fun η => Real.rpow_nonneg (rho_pos η).le _
  refine ⟨d, ‖coeff n‖ * C * (∫ η, B η), by positivity, ?_⟩
  intro p M hp hM hc x ξ
  rw [remainder_integral hx hy hp, norm_mul]
  have he := norm_integral_le_of_norm_le (f := errorIntegrand p N μ ν x ξ)
    (hi.const_mul (C * M * rho ξ ^ s)) (.of_forall (h hp hM hc x ξ))
  rw [integral_const_mul] at he
  exact (mul_le_mul_of_nonneg_left he (norm_nonneg (coeff n))).trans_eq (by unfold s; ring)

theorem estimates : Expected.estimates := estimates_of_taylor AmplitudeTaylor.bound

theorem expansion : Expected.expansion := expansion_of_estimates estimates

theorem classical : Expected.classical := AmplitudeClassical.of_expansion expansion

section LocalAction

variable {Ω : Opens (E n)} {K L : Kernel Ω} {q : Amplitude n} {l : ℝ}

/-- A compact localization acts just like the original amplitude whenever the
two agree on the product of the supports of the output and input tests. -/
theorem localized_action (hK : IsAmplitudeKernel p K)
    (hx : IsCompact X) (hy : IsCompact Y) (hq : Supported X Y m q)
    (u v : TestSpace Ω)
    (he : ∀ x ∈ tsupport v, ∀ y ∈ tsupport u, ∀ ξ, q (x,y,ξ) = p (x,y,ξ)) :
    kernelAction K u v = testPairing (Op (symbol q) u) v := by
  let u' : Test n := ⟨u,u.contDiff,u.hasCompactSupport,Set.subset_univ _⟩
  let v' : Test n := ⟨v,v.contDiff,v.hasCompactSupport,Set.subset_univ _⟩
  obtain ⟨Q,hQ,_⟩ := distributionLimit (U := ⊤) hq.1
  have act := (reduction hx hy hq).2.2.2.2 Q hQ u' v'
  apply Eq.trans _ act
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  apply tendsto_nhds_unique (hK χ hχ (kernelTensor v u))
  apply (hQ χ hχ (kernelTensor v' u')).congr'
  filter_upwards with ε
  apply integral_congr_ae
  filter_upwards with z
  change cutoffKernel q χ ε z * (v z.1 * u z.2) =
    cutoffKernel p χ ε z * (v z.1 * u z.2)
  by_cases h : v z.1 * u z.2 = 0
  · simp [h]
  · have eq := he z.1 (subset_tsupport v (left_ne_zero_of_mul h)) z.2
      (subset_tsupport u (right_ne_zero_of_mul h))
    simp only [cutoffKernel,eq]

private def cutTest (p : Amplitude n) (φ : KernelTest Ω) (χ : E n → ℂ) (ε : ℝ)
    (w : Base n × E n) := tested p φ w.2 w.1 * χ (ε • w.2)

private theorem cutTest_int (hp : IsAmplitude Ω m p) (φ : KernelTest Ω)
    {χ} (hχ : FrequencyCutoff χ) {ε : ℝ} (hε : ε ≠ 0) :
    Integrable (cutTest p φ χ ε) := by
  apply (show Continuous (cutTest p φ χ ε) from
    tested_cut_cont hp φ hχ ε).integrable_of_hasCompactSupport
  have hc : HasCompactSupport (fun ξ : E n => χ (ε • ξ)) :=
    hχ.2.1.comp_homeomorph (Homeomorph.smulOfNeZero ε hε)
  apply HasCompactSupport.of_support_subset_isCompact (IsCompact.prod φ.hasCompactSupport hc)
  intro w hw
  change wave _ _ * (p _ * φ w.1) * χ (ε • w.2) ≠ 0 at hw
  exact ⟨subset_tsupport φ (right_ne_zero_of_mul (right_ne_zero_of_mul
    (left_ne_zero_of_mul hw))),subset_tsupport _ (right_ne_zero_of_mul hw)⟩

private theorem cutTest_pairing (φ : KernelTest Ω) {χ : E n → ℂ} {ε : ℝ}
    (h : Integrable (cutTest p φ χ ε)) :
    kernelPairing (cutoffKernel p χ ε) φ = coeff n * ∫ w, cutTest p φ χ ε w := by
  erw [integral_prod _ h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold cutoffKernel inverseFourier euclideanVolume coeff
  rw [mul_assoc, ← integral_mul_const]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  unfold cutTest tested wave
  ring

theorem kernel_sub (hp : IsAmplitude Ω m p) (hq : IsAmplitude Ω l q)
    (hK : IsAmplitudeKernel p K) (hL : IsAmplitudeKernel q L) :
    IsAmplitudeKernel (p - q) (K - L) := by
  intro χ hχ φ
  apply ((hK χ hχ φ).sub (hL χ hχ φ)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have a := cutTest_int hp φ hχ (ne_of_gt hε)
  have b := cutTest_int hq φ hχ (ne_of_gt hε)
  have eq : cutTest (p - q) φ χ ε = cutTest p φ χ ε - cutTest q φ χ ε := by
    funext w
    simp only [cutTest,tested,Pi.sub_apply,sub_mul,mul_sub]
  have c : Integrable (cutTest (p - q) φ χ ε) := eq.symm ▸ a.sub b
  rw [cutTest_pairing φ a, cutTest_pairing φ b, cutTest_pairing φ c, eq]
  simp only [Pi.sub_apply, integral_sub a b, mul_sub]

/-- Subtracting an amplitude supported away from the diagonal leaves the
operator unchanged modulo a smooth kernel. -/
theorem remove_away (hp : IsAmplitude Ω m p) (hq : IsAmplitude Ω l q)
    (hK : IsAmplitudeKernel p K) (hL : IsAmplitudeKernel (p - q) L)
    (ha : ∀ x ∈ Ω, (x,x) ∉ baseSupport q) : IsSmoothingKernel (K - L) := by
  obtain ⟨Q,hQ,_⟩ := distributionLimit hq
  rw [KernelLimit.unique hL (kernel_sub hp hq hK hQ),sub_sub_cancel]
  exact away hq hQ ha

end LocalAction

end JointExpansions.AN19.AmplitudeReduction
