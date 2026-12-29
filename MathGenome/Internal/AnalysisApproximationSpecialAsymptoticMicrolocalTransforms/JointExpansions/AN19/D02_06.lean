import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D02_06
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D02_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseMass
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FastMass

noncomputable section
open MeasureTheory Filter Topology Asymptotics Set
open scoped ContDiff
open Specs.AN06.Fourier (L2)
namespace JointExpansions.AN19.D02_06
open SemiLocality WeylOscillation
open private separate from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D02_02
open private bump finiteCut infiniteCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SemiLocality
open private away gradSmooth from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseMass
open private small recover from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D02_05
variable {d : ℕ}
set_option maxHeartbeats 800000
open private symBound from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SemiPairing
variable {χ f : E d → ℂ} {ψ : CompactFiber d → ℂ} {u : SemiParam → E d → ℂ}

private lemma bounds (hp : IsProductCutoff χ ψ) :
    Continuous (ψ ∘ finiteFiber) ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ, ‖ψ (finiteFiber ξ)‖ ≤ B := by
  obtain ⟨_,_,a⟩ := factors _ _ hp
  let h : SemiParam := ⟨1,by simp⟩
  obtain ⟨B,hB,b⟩ := symBound a
  exact ⟨(a.1 h).continuous.comp (show Continuous (fun y : E d => ((0 : E d),y)) by fun_prop),
    B,hB,fun ξ => b h (0,ξ)⟩

private lemma identify {v w : L2 d} {g : E d → ℂ} (hw : ⇑w =ᵐ[volume] g)
    (he : ∀ t : SchwartzMap (E d) ℂ, inner ℂ (t.toLp 2 volume) v = l2Pairing g t) :
    v = w := by
  apply separate
  intro t
  change inner ℂ (t.toLp 2 volume) v = inner ℂ (t.toLp 2 volume) w
  rw [he, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw,t.coeFn_toLp 2 volume] with x hx ht
  rw [hx,ht]
  rfl

private lemma productNorm (hp : IsProductCutoff χ ψ) (h : SemiParam)
    (hu : ContDiff ℝ ∞ (u h)) (hk : HasCompactSupport (u h)) :
    let F := semiFourier h (fun x => χ x * u h x)
    MemLp F 2 volume ∧
    ‖productOp χ ψ h (state u h)‖ₑ =
      eLpNorm (fun ξ => ψ (finiteFiber ξ) * F ξ) 2 volume := by
  let v := hk.toSchwartzMap hu
  let w := (hp.2.1.mul_right (f' := u h)).toSchwartzMap (hp.1.mul hu)
  have hm : MemLp (u h) 2 volume := hu.continuous.memLp_of_hasCompactSupport hk
  have e : state u h = v.toLp 2 volume := by
    rw [state,dite_eq_left hm]
    exact Lp.ext (hm.coeFn_toLp.trans (v.coeFn_toLp 2 volume).symm)
  have e' : boundedWeyl h (fun z : Phase d => χ z.1) (v.toLp 2 volume) = w.toLp 2 volume :=
    identify (w.coeFn_toLp 2 volume) (fun t => (factorPairings hp h v t).1)
  obtain ⟨U,hU⟩ := SemiPairing.unitary d h
  have m : MemLp (semiFourier h w) 2 volume :=
    (Lp.memLp _).ae_eq ((hU w (w.memLp 2 volume) w.integrable).1)
  obtain ⟨g,hg⟩ := (FourierScale.schwartz w).1
  have hi : Integrable (semiFourier h w) := by
    unfold semiFourier
    rw [← hg]
    exact (g.integrable.comp_smul (inv_ne_zero h.property.1.ne')).const_mul _
  obtain ⟨hc,B,_,hb⟩ := bounds hp
  let G := fun ξ => ψ (finiteFiber ξ) * semiFourier h w ξ
  have i : Integrable G := hi.bdd_mul hc.aestronglyMeasurable (Eventually.of_forall hb)
  have n : MemLp G 2 volume := m.of_le_mul (c := B) i.aestronglyMeasurable
    (Eventually.of_forall fun ξ => by
      unfold G
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _))
  have p : boundedWeyl h (fun z : Phase d => ψ (finiteFiber z.2)) (w.toLp 2 volume) =
      U.symm n.toLp := identify (hU G n i).2 (fun t => (factorPairings hp h w t).2)
  refine ⟨m,?_⟩
  rw [e,productOp,ContinuousLinearMap.comp_apply,e',p,U.symm.enorm_map,Lp.enorm_toLp]
  rfl

private lemma radial_sep (x : E d) (θ : FiberDirection d) :
    ∃ A ∈ 𝓝 (finiteFiber x), ∃ V ∈ 𝓝 (infiniteFiber θ), Disjoint A V := by
  let R := ‖x‖ + 1
  have hr : 0 < R := by unfold R; positivity
  refine ⟨_,(finiteOpen (isOpen_lt continuous_norm (continuous_const (y := R)))).mem_nhds
    ⟨x,show ‖x‖ < R by unfold R; linarith,rfl⟩,
    _,(radialOpen (isOpen_lt continuous_fst (continuous_const (y := R⁻¹)))).mem_nhds
    ⟨by exact fun e => (by cases e),inv_pos.mpr hr⟩,?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨y,hy,rfl⟩ ⟨hn,hl⟩
  exact (inv_anti₀ (norm_pos_iff.mpr (show y ≠ 0 from fun e => hn (congrArg finiteFiber e)))
    (le_of_lt hy)).not_gt hl

private lemma fiber_sep (q r : CompactFiber d) (hne : q ≠ r) :
    ∃ A ∈ 𝓝 q, ∃ V ∈ 𝓝 r, Disjoint A V := by
  cases q with
  | inl x =>
    cases r with
    | inr θ => exact radial_sep x θ
    | inl y =>
      obtain ⟨A,B,ha,hb,hx,hy,hd⟩ := t2_separation (show x ≠ y from
        fun e => hne (congrArg finiteFiber e))
      refine ⟨_,(finiteOpen ha).mem_nhds ⟨_,hx,rfl⟩,_,(finiteOpen hb).mem_nhds ⟨_,hy,rfl⟩,?_⟩
      exact disjoint_image_of_injective (fun _ _ e => Sum.inl.inj e) hd
  | inr θ =>
    cases r with
    | inl x =>
      obtain ⟨A,ha,B,hb,hd⟩ := radial_sep x θ
      exact ⟨B,hb,A,ha,hd.symm⟩
    | inr η =>
      obtain ⟨A,B,ha,hb,hx,hy,hd⟩ := t2_separation (show θ.val ≠ η.val from
        fun e => hne (congrArg infiniteFiber (Subtype.ext e)))
      exact ⟨_,(radialOpen (ha.preimage continuous_snd)).mem_nhds
        ⟨fun e => (by cases e),hx⟩,_,(radialOpen (hb.preimage continuous_snd)).mem_nhds
        ⟨fun e => (by cases e),hy⟩,
        Set.disjoint_left.mpr fun _ h k => Set.disjoint_left.mp hd h.2 k.2⟩

private lemma cuts {x : E d} {q : CompactFiber d} {A : Set (E d)} {V : Set (CompactFiber d)}
    (ha : A ∈ 𝓝 x) (hv : V ∈ 𝓝 q) :
    ∃ χ ψ, IsProductCutoff χ ψ ∧ χ =ᶠ[𝓝 x] 1 ∧ ψ =ᶠ[𝓝 q] 1 ∧
      tsupport χ ⊆ A ∧ tsupport ψ ⊆ V ∧ tsupport (separated χ ψ) ⊆ A ×ˢ V ∧
      (∀ᶠ w in 𝓝 (x,q), separated χ ψ w = 1) := by
  obtain ⟨χ,hχ,hK,hA,e⟩ := bump ha
  have p : ∃ ψ : CompactFiber d → ℂ, IsRadiallySmooth (fun z : CompactPhase d => ψ z.2) ∧
      ψ =ᶠ[𝓝 q] 1 ∧ tsupport ψ ⊆ V := by
    cases q with
    | inl y => exact finiteCut y hv
    | inr θ => exact infiniteCut θ hv
  obtain ⟨ψ,hψ,g,hV⟩ := p
  refine ⟨χ,ψ,⟨hχ,hK,hψ⟩,e,g,hA,hV,?_,?_⟩
  · apply Subset.trans _ (prod_mono hA hV)
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro z hz
    exact ⟨subset_closure (show χ z.1 ≠ 0 from left_ne_zero_of_mul hz),
      subset_closure (show ψ z.2 ≠ 0 from right_ne_zero_of_mul hz)⟩
  · filter_upwards [continuous_fst.continuousAt.eventually e,
      continuous_snd.continuousAt.eventually g] with z hz hw
    exact (congrArg₂ (· * ·) hz hw).trans (one_mul _)

private lemma approach : Tendsto (fun h : SemiParam => h.val) semiZero (𝓝 0) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds

private lemma positiveMass {v : SemiParam → L2 d} {b : ℝ} (hb : 0 < b)
    (he : ∀ᶠ h in semiZero, b ≤ ‖v h‖) : ¬ IsSemiNegligible v := by
  have : semiZero.NeBot := by
    apply comap_neBot_iff.mpr
    intro t ht
    obtain ⟨r,⟨hr,hr'⟩,hm⟩ := ((eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))).and
        (show ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ t from ht)).exists
    exact ⟨⟨r,hr,le_of_lt hr'⟩,hm⟩
  intro hn
  have h := hn 1 zero_le_one
  simp only [Real.rpow_one] at h
  obtain ⟨i,hi,hi'⟩ := (he.and ((h.trans_tendsto approach).norm.eventually
    (gt_mem_nhds (show ‖(0 : L2 d)‖ < b by simpa)))).exists
  exact hi.not_gt hi'

private lemma regular (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (p : SemiParam → E d → ℝ) (hp : ∀ h, ∀ x ∈ tsupport f, ContDiffAt ℝ ∞ (p h) x)
    (e : ∀ h x, u h x = f x * Complex.exp (Complex.I * (p h x : ℂ))) :
    HasPolynomialL2Growth (state u) ∧
      ∀ h, ContDiff ℝ ∞ (u h) ∧ HasCompactSupport (u h) := by
  have sm (h : SemiParam) : ContDiff ℝ ∞ (u h) ∧ HasCompactSupport (u h) := by
    rw [funext (e h)]
    refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,hk.mul_right⟩
    by_cases hx : x ∈ tsupport f
    · exact hf.contDiffAt.mul (contDiffAt_const.mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp x (hp h x hx))).cexp
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [hy]
  refine ⟨⟨0,IsBigO.of_bound (eLpNorm f 2 volume).toReal ?_⟩,sm⟩
  filter_upwards with h
  have hm : MemLp (u h) 2 volume := (sm h).1.continuous.memLp_of_hasCompactSupport (sm h).2
  have hn := eLpNorm_congr_norm_ae (p := 2) hm.aestronglyMeasurable
    (hf.continuous.aestronglyMeasurable (μ := volume)) (Eventually.of_forall
      (show ∀ x, ‖u h x‖ = ‖f x‖ by intro x; simp [e,Complex.norm_exp]))
  rw [state,dite_eq_left hm]
  change ‖hm.toLp‖ ≤ (eLpNorm f 2 volume).toReal * ‖h.val ^ (-(0 : ℝ))‖
  rw [← toReal_enorm hm.toLp,Lp.enorm_toLp,hn]
  simp


private lemma graph {v : SemiParam → L2 d} (hv : HasPolynomialL2Growth v)
    (f : E d → ℂ) (r : E d → CompactFiber d)
    (hr : ∀ x ∈ tsupport f, ContinuousAt r x)
    (upper : ∀ χ ψ, IsProductCutoff χ ψ →
      (∀ y ∈ tsupport (fun x => χ x * f x), r y ∉ tsupport ψ) →
      IsSemiNegligible (fun h => productOp χ ψ h (v h)))
    (lower : ∀ χ ψ, IsProductCutoff χ ψ →
      (fun x => χ x * f x) ≠ 0 →
      (∀ y ∈ tsupport (fun x => χ x * f x), ψ =ᶠ[𝓝 (r y)] 1) →
      ¬ IsSemiNegligible (fun h => productOp χ ψ h (v h))) :
    semiWavefront v = {z | z.1 ∈ tsupport f ∧ z.2 = r z.1} := by
  ext ⟨x,q⟩
  change _ ↔ x ∈ tsupport f ∧ q = r x
  constructor
  · intro hz
    by_contra hn
    have box : ∃ A ∈ 𝓝 x, ∃ V ∈ 𝓝 q, ∀ y ∈ A, y ∈ tsupport f → r y ∉ V := by
      by_cases hx : x ∈ tsupport f
      · obtain ⟨B,hb,V,hv',hd⟩ := fiber_sep (r x) q (fun e => hn ⟨hx,e.symm⟩)
        exact ⟨_,(hr x hx).preimage_mem_nhds hb,V,hv',fun _ hy _ => disjoint_left.mp hd hy⟩
      · exact ⟨_,(isClosed_tsupport f).isOpen_compl.mem_nhds hx,univ,univ_mem,
          fun _ hy h => (hy h).elim⟩
    obtain ⟨A,ha,V,hv',hd⟩ := box
    obtain ⟨χ,ψ,hp,_,_,hχ,hψ,_,he⟩ := cuts ha hv'
    exact (D02_05.productTest v hv _).mpr ⟨χ,ψ,hp,he,upper χ ψ hp
      (fun y hy e => hd y (hχ (tsupport_mul_subset_left hy))
        (tsupport_mul_subset_right hy) (hψ e))⟩ hz
  · rintro ⟨hx,rfl⟩
    by_contra hn
    obtain ⟨b,hb,he,hn⟩ := not_not.mp hn
    obtain ⟨A,ha,V,hv',hs⟩ := mem_nhds_prod_iff.mp
      (show {y | ∀ᶠ w in 𝓝 y, b w = 1} ∈ 𝓝 (x,r x) from eventually_eventually_nhds.mpr he)
    obtain ⟨_,ψ,hp,_,hψ,_,hsψ,_,_⟩ := cuts ha hv'
    have ht : {y | ψ =ᶠ[𝓝 (r y)] 1} ∈ 𝓝 x :=
      (hr x hx).preimage_mem_nhds (eventually_eventually_nhds.mpr hψ)
    obtain ⟨χ,hχ,hk,hA,e⟩ := bump (inter_mem ha ht)
    have hp' : IsProductCutoff χ ψ := ⟨hχ,hk,hp.2.2⟩
    have hnear : OneNear b (separated χ ψ) := by
      have sub : tsupport (separated χ ψ) ⊆ tsupport χ ×ˢ tsupport ψ := by
        apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
        intro z hz
        exact ⟨subset_closure (show χ z.1 ≠ 0 from left_ne_zero_of_mul hz),
          subset_closure (show ψ z.2 ≠ 0 from right_ne_zero_of_mul hz)⟩
      exact fun z hz => hs ⟨(hA (sub hz).1).1,hsψ (sub hz).2⟩
    have hne : (fun y => χ y * f y) ≠ 0 := by
      intro H
      apply (notMem_tsupport_iff_eventuallyEq.mpr _ : x ∉ tsupport f) hx
      filter_upwards [e] with y hy
      simpa [show χ y = 1 from hy] using congrFun H y
    obtain ⟨_,a,c⟩ := factors χ ψ hp'
    exact lower χ ψ hp' hne (fun _ hy => (hA (tsupport_mul_subset_left hy)).2)
      (recover (small c (small a hn))
        (D02_04.negligible_apply (productAbsorb χ ψ b hp' hb hnear) hv))

theorem wkb : Expected.wkb := by
  intro d f φ hf hk hφ
  obtain ⟨hg,sm⟩ := regular (u := PhaseMass.wave f φ) hf hk (fun h x => φ x / h.val)
    (fun h x hx => (hφ x hx).div_const _) (fun _ _ => rfl)
  refine ⟨hg,graph hg f (fun x => finiteFiber (gradient φ x))
    (fun x hx => finiteContinuous.continuousAt.comp (gradSmooth (hφ x hx)).continuousAt) ?_ ?_⟩
  · intro χ ψ hp he
    let a := fun x => χ x * f x
    have ha : HasCompactSupport a := hp.2.1.mul_right
    have hs : ∀ x ∈ tsupport a, ContDiffAt ℝ ∞ φ x :=
      fun x hx => hφ x (tsupport_mul_subset_right hx)
    obtain ⟨c,hc,hsep⟩ := away ha hs (fun ξ => 1 - ψ (finiteFiber ξ)) (by
      intro x hx
      filter_upwards [finiteContinuous.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp (he x hx))] with ξ hξ
      simp [hξ])
    obtain ⟨hm,B,_,hb⟩ := bounds hp
    intro K _
    obtain ⟨N,hN⟩ := exists_nat_ge K
    obtain ⟨C,hC⟩ := (PhaseMass.localization a φ (hp.1.mul hf) ha hs).2.1
      (ψ ∘ finiteFiber) hm.measurable ⟨B,hb⟩
      ⟨c,hc,fun ξ hξ => hsep ξ (by simpa using hξ)⟩ N
    apply IsBigO.of_bound |C|
    filter_upwards with h
    rw [← toReal_enorm,(productNorm hp h (sm h).1 (sm h).2).2]
    simp only [PhaseMass.wave,← mul_assoc,a,Function.comp_apply] at hC ⊢
    apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC h)).trans
    rw [ENNReal.toReal_ofReal',Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos h.property.1 _)]
    exact max_le ((mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg h.property.1.le N)).trans
      (mul_le_mul_of_nonneg_left (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge h.property.1 h.property.2 hN)
        (abs_nonneg _))) (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg h.property.1.le K))
  · intro χ ψ hp hn he
    obtain ⟨hm,B,_,hb⟩ := bounds hp
    obtain ⟨m,δ,hM,hδ,h⟩ := (PhaseMass.localization _ φ (hp.1.mul hf) hp.2.1.mul_right
      (fun x hx => hφ x (tsupport_mul_subset_right hx))).2.2 hn
      (ψ ∘ finiteFiber) hm.measurable ⟨B,hb⟩
      (fun x hx => finiteContinuous.continuousAt.eventually (he x hx))
    apply positiveMass hM
    filter_upwards [approach.eventually (gt_mem_nhds hδ)] with t ht
    rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _),ofReal_norm,
      (productNorm hp t (sm t).1 (sm t).2).2]
    simpa only [PhaseMass.wave,← mul_assoc,Function.comp_apply] using! h t ht


private lemma massNorm {F : E d → ℂ} (m : MemLp F 2 volume) {s : Set (E d)}
    (hs : MeasurableSet s) :
    eLpNorm (s.indicator F) 2 volume = ENNReal.ofReal (FastMass.mass F s) := by
  have n := m.restrict (s := s)
  have e : (∫ ξ in s, ‖F ξ‖ ^ 2) = ‖n.toLp‖ ^ 2 := by
    rw [← PacketResolution.energy]
    apply integral_congr_ae
    filter_upwards [n.coeFn_toLp] with ξ hξ
    rw [hξ]
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,FastMass.mass,e,
    Real.sqrt_sq (norm_nonneg _),ofReal_norm,Lp.enorm_toLp]

theorem fast : Expected.fast := by
  intro d f η hf hk hη
  obtain ⟨hg,sm⟩ := regular (u := FastMass.wave f η) hf hk
    (fun h x => dot x η / h.val ^ 2) (by intro h x _; exact (contDiffAt_id.inner ℝ contDiffAt_const).div_const _) (fun _ _ => rfl)
  let q := infiniteFiber ⟨‖η‖⁻¹ • η,norm_smul_inv_norm hη⟩
  refine ⟨hg,graph hg f (fun _ => q) (fun _ _ => continuousAt_const) ?_ ?_⟩
  · intro χ ψ hp he
    let a := fun x => χ x * f x
    let F := fun h => semiFourier h (FastMass.wave a η h)
    have eq (h : SemiParam) : MemLp (F h) 2 volume ∧
        ‖productOp χ ψ h (state (FastMass.wave f η) h)‖ₑ =
          eLpNorm (fun ξ => ψ (finiteFiber ξ) * F h ξ) 2 volume := by
      simpa only [F,a,FastMass.wave,← mul_assoc] using! (productNorm hp h (sm h).1 (sm h).2)
    by_cases hn : a = 0
    · intro K _
      apply IsBigO.of_bound 0
      filter_upwards with h
      rw [← toReal_enorm,(eq h).2]
      simp [F,hn,FastMass.wave,semiFourier,fourier]
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
    let U := {p | ψ p = 0}
    have hu : U ∈ 𝓝 q := notMem_tsupport_iff_eventuallyEq.mp
      (he x (subset_closure (show x ∈ Function.support a from hx)))
    obtain ⟨hc,B,hB,hb⟩ := bounds hp
    let s := (finiteFiber ⁻¹' U)ᶜ
    have hs : MeasurableSet s := (isClosed_eq hc (continuous_const (y := 0))).measurableSet.compl
    have htail : IsSemiNegligible (fun h => FastMass.mass (F h) s) :=
      (FastMass.concentration a (hp.1.mul hf) hp.2.1.mul_right η hη U hu).2.1
    intro K hK
    refine IsBigO.trans ?_ (htail K hK)
    apply IsBigO.of_bound B
    filter_upwards with h
    have b : ∀ᵐ ξ ∂volume, ‖ψ (finiteFiber ξ) * F h ξ‖ ≤ B * ‖s.indicator (F h) ξ‖ := by
      filter_upwards with ξ
      by_cases hξ : ξ ∈ s
      · rw [indicator_of_mem hξ,norm_mul]
        exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _)
      · have hz : ψ (finiteFiber ξ) = 0 := not_not.mp hξ
        simp [hz,indicator_of_notMem hξ]
    have H := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hc.aestronglyMeasurable.mul (eq h).1.aestronglyMeasurable) b 2
    rw [massNorm (eq h).1 hs,← ENNReal.ofReal_mul hB] at H
    have hnn : 0 ≤ FastMass.mass (F h) s := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg hnn]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB hnn)).mp
      (by rw [ofReal_norm,(eq h).2]; exact H)
  · intro χ ψ hp hn he
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
    let U := {p | ψ p = 1}
    have hu : U ∈ 𝓝 q := he x (subset_closure hx)
    let s := finiteFiber ⁻¹' U
    have hs : MeasurableSet s := (isClosed_eq (bounds hp).1 (continuous_const (y := 1))).measurableSet
    let a := fun x => χ x * f x
    let F := fun h => semiFourier h (FastMass.wave a η h)
    obtain ⟨b,hb,hb'⟩ := (FastMass.concentration a (hp.1.mul hf) hp.2.1.mul_right η hη U hu).2.2 hn
    apply positiveMass hb
    filter_upwards [hb'] with h hh
    have eq : MemLp (F h) 2 volume ∧
        ‖productOp χ ψ h (state (FastMass.wave f η) h)‖ₑ =
          eLpNorm (fun ξ => ψ (finiteFiber ξ) * F h ξ) 2 volume := by
      simpa only [F,a,FastMass.wave,← mul_assoc] using! (productNorm hp h (sm h).1 (sm h).2)
    apply le_trans hh
    rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _),ofReal_norm,eq.2,
      ← massNorm eq.1 hs]
    apply eLpNorm_mono ((eq.1.indicator hs.nullMeasurableSet).aestronglyMeasurable)
    intro ξ
    by_cases hξ : ξ ∈ s
    · rw [indicator_of_mem hξ,show ψ (finiteFiber ξ) = 1 from hξ,one_mul]
    · simp [indicator_of_notMem hξ]; positivity


theorem signs : Expected.signs := by
  intro f s q hf hk h ε _
  have hs (x : E 1) (hx : x ∈ tsupport f) : ContDiffAt ℝ ∞ s x := by
    obtain ⟨hq,hn,hd⟩ := h x hx
    have ha : ContDiffAt ℝ ∞ (fun y => |q y|) x := by
      apply hq.neg.congr_of_eventuallyEq
      filter_upwards [hq.continuousAt.eventually (gt_mem_nhds hn)] with y hy
      exact abs_of_neg hy
    have hg : ContDiffAt ℝ ∞ (fun y => Real.sqrt |q y| • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x :=
      (ha.sqrt (abs_ne_zero.mpr hn.ne)).smul contDiffAt_const
    apply contDiffAt_infty.mpr
    intro n
    apply ContDiffAt.of_le (n := (n : ℕ∞ω) + 1) _ (by simp)
    apply contDiffAt_succ_iff_hasFDerivAt.mpr
    refine ⟨fun y => InnerProductSpace.toDual ℝ (E 1)
      (Real.sqrt |q y| • EuclideanSpace.single 0 (1 : ℝ)),⟨_,hd,fun y hy => hy.hasFDerivAt⟩,?_⟩
    exact (InnerProductSpace.toDual ℝ (E 1)).contDiff.contDiffAt.comp x
      (contDiffAt_infty.mp hg n)
  rw [(wkb f (fun x => ε * s x) hf hk
    (fun x hx => contDiffAt_const.mul (hs x hx))).2]
  ext z
  apply and_congr_right
  intro hx
  have hd := (((hs z.1 hx).differentiableAt (by simp)).hasFDerivAt.const_mul ε).fderiv
  have e : gradient (fun x => ε * s x) z.1 = ε • gradient s z.1 := by
    unfold gradient
    rw [hd,← map_smul]
  rw [e,(h z.1 hx).2.2.self_of_nhds.gradient,smul_smul]

variable {v w : SemiParam → L2 d}
private lemma weaken {a b : ℝ} (h : b ≤ a)
    (hv : IsBigO semiZero v (fun t => t.val ^ a)) :
    IsBigO semiZero v (fun t => t.val ^ b) := by
  refine hv.trans (IsBigO.of_bound 1 ?_)
  filter_upwards with t
  have hp := t.property.1
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hp _),
    abs_of_pos (Real.rpow_pos_of_pos hp _)]
  exact Real.rpow_le_rpow_of_exponent_ge hp t.property.2 h

private lemma addGrowth (hv : HasPolynomialL2Growth v) (hw : HasPolynomialL2Growth w) :
    HasPolynomialL2Growth (v + w) := by
  obtain ⟨a,ha⟩ := hv
  obtain ⟨b,hb⟩ := hw
  exact ⟨max a b,(weaken (neg_le_neg (le_max_left a b)) ha).add
    (weaken (neg_le_neg (le_max_right a b)) hb)⟩

private lemma absent {z : CompactPhase d} (hv : HasPolynomialL2Growth v)
    (hw : HasPolynomialL2Growth w) (h : z ∉ semiWavefront v) (k : z ∉ semiWavefront w) :
    z ∉ semiWavefront (v + w) ∧ z ∉ semiWavefront (v - w) := by
  obtain ⟨a,ha,ea,na⟩ := not_not.mp h
  obtain ⟨b,hb,eb,nb⟩ := not_not.mp k
  obtain ⟨χ,ψ,hp,e,hs⟩ := cutoffs z {y | ∀ᶠ t in 𝓝 y, a t = 1 ∧ b t = 1}
    (eventually_eventually_nhds.mpr (ea.and eb))
  have hc := (factors χ ψ hp).1
  have A := D02_04.localize v hv _ _ ha hc (fun _ m => (hs m).mono fun _ l => l.1) na
  have B := D02_04.localize w hw _ _ hb hc (fun _ m => (hs m).mono fun _ l => l.2) nb
  constructor
  · refine not_not.mpr ⟨_,hc,e,fun K hK => ?_⟩
    simpa only [Pi.add_apply,map_add] using (A K hK).add (B K hK)
  · refine not_not.mpr ⟨_,hc,e,fun K hK => ?_⟩
    simpa only [Pi.sub_apply,map_sub] using (A K hK).sub (B K hK)

theorem stability : Expected.stability := by
  intro d u v hu h
  have hw : HasPolynomialL2Growth (v - u) := ⟨0,by simpa only [neg_zero] using! h 0 le_rfl⟩
  have hv : HasPolynomialL2Growth v := by simpa using addGrowth hw hu
  refine ⟨hv,?_⟩
  ext z
  have hn : z ∉ semiWavefront (v - u) := by
    obtain ⟨χ,ψ,hp,e,_⟩ := cutoffs z univ univ_mem
    have hc := (factors _ _ hp).1
    exact not_not.mpr ⟨_,hc,e,small (tests _ hc) h⟩
  apply not_iff_not.mp
  constructor
  · intro hz
    simpa using (absent hv hw hz hn).2
  · intro hz
    simpa using (absent hw hu hn hz).1

private def scale (k : ℝ) (v : SemiParam → L2 d) (h : SemiParam) :=
  ((h.val ^ k : ℝ) : ℂ) • v h

private lemma scaleBound (k a : ℝ) (h : IsBigO semiZero v (fun t => t.val ^ a)) :
    IsBigO semiZero (scale k v) (fun t => t.val ^ (k + a)) := by
  obtain ⟨C,_,hc⟩ := h.exists_nonneg
  apply IsBigO.of_bound C
  filter_upwards [hc.bound] with t ht
  have hp := t.property.1
  rw [scale,norm_smul,Complex.norm_real,Real.rpow_add hp,norm_mul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

private lemma scaleNeg (k : ℝ) (h : IsSemiNegligible v) : IsSemiNegligible (scale k v) := by
  intro K hK
  exact weaken (by linarith [neg_le_abs k] : K ≤ k + (K + |k|))
    (scaleBound k _ (h _ (by positivity)))

private lemma scaleWF (k : ℝ) (v : SemiParam → L2 d) :
    semiWavefront (scale k v) = semiWavefront v := by
  have sub (a : ℝ) (w : SemiParam → L2 d) : semiWavefront (scale a w) ⊆ semiWavefront w := by
    intro z hz
    by_contra hn
    obtain ⟨b,hb,e,n⟩ := not_not.mp hn
    apply hz
    refine ⟨_,hb,e,?_⟩
    simpa only [scale,map_smul] using! scaleNeg a n
  apply Subset.antisymm (sub k v)
  have e : scale (-k) (scale k v) = v := by
    funext t
    have hp := t.property.1
    simp only [scale,smul_smul,← Complex.ofReal_mul,← Real.rpow_add hp,neg_add_cancel,
      Real.rpow_zero,Complex.ofReal_one,one_smul]
  simpa only [e] using sub (-k) (scale k v)


theorem finiteError : Expected.finiteError := by
  intro d f g φ hf hk hs hg hl hd k hpos u v
  let w := state (fun _ => g)
  have hw : IsBigO semiZero w (fun t => t.val ^ (0 : ℝ)) := by
    let i : SemiParam := ⟨1,by simp⟩
    apply IsBigO.of_bound ‖w i‖
    filter_upwards with t
    rw [Real.rpow_zero,norm_one,mul_one]
    exact le_rfl
  have hv : IsBigO semiZero v (fun t => t.val ^ k) := by
    simpa only [add_zero] using! scaleBound k 0 hw
  have vg : HasPolynomialL2Growth v := ⟨0,weaken (by simpa using hpos.le) hv⟩
  obtain ⟨hu,eu⟩ := wkb f φ hf hk hs
  have huv := addGrowth hu vg
  have ev : semiWavefront v = {z | z.1 ∈ tsupport g ∧ z.2 = finiteFiber 0} := by
    refine (scaleWF k w).trans ?_
    have e : PhaseMass.wave g (fun _ => 0) = fun _ => g := by
      funext t x
      simp [PhaseMass.wave]
    have h := (wkb g (fun _ => 0) hg hl (fun _ _ => contDiffAt_const)).2
    rw [e] at h
    simpa only [gradient_fun_const] using h
  refine ⟨hv,huv,?_⟩
  rw [← ev]
  ext z
  constructor
  · intro hz
    by_contra hn
    exact (absent hu vg (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))).1 hz
  · have dis : z ∈ semiWavefront u → z ∈ semiWavefront v → False := by
      change z ∈ semiWavefront (state (PhaseMass.wave f φ)) → _
      rw [eu,ev]
      exact fun a b => disjoint_left.mp hd a.1 b.1
    rintro (ha|hb) <;> by_contra hn
    · have H : z ∉ semiWavefront u := by simpa using! (absent huv vg hn (dis ha)).2
      exact H ha
    · have H : z ∉ semiWavefront v := by simpa using! (absent huv hu hn (fun h => dis h hb)).2
      exact H hb

end JointExpansions.AN19.D02_06
