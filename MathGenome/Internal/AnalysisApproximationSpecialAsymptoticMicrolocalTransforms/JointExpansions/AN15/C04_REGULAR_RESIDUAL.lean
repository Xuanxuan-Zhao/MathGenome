import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.Continuation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C04_REGULAR_RESIDUAL
import MathGenome.Internal.ODEDynamics.D13Unified.Ch05.Gronwall

namespace JointExpansions.AN15
open Set MeasureTheory
universe u

private lemma noExit {a ρ : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 a)) (h0 : f 0 < ρ)
    (h : ∀ t ∈ Icc 0 a, (∀ s ∈ Icc 0 t, f s ≤ ρ) → f t < ρ) :
    ∀ t ∈ Icc 0 a, f t ≤ ρ := by
  have hit (t : ℝ) (ht : t ∈ Icc 0 a) (he : ρ ≤ f t) :
      ∃ s ∈ Icc 0 t, f s = ρ :=
    intermediate_value_Icc ht.1 (hc.mono (Icc_subset_Icc le_rfl ht.2)) ⟨h0.le,he⟩
  intro t ht
  by_contra! he
  obtain ⟨s,hs,es⟩ := hit t ht he.le
  obtain ⟨V,hV,eq⟩ := continuousOn_iff_isClosed.mp hc {ρ} isClosed_singleton
  have hk : IsCompact (f ⁻¹' {ρ} ∩ Icc 0 a) := by
    rw [eq, inter_comm]
    exact isCompact_Icc.inter_right hV
  obtain ⟨b,hb,minb⟩ := hk.exists_isLeast ⟨s,es,hs.1,hs.2.trans ht.2⟩
  apply (show f b = ρ from hb.1).not_lt
  apply h b hb.2
  intro r hr
  by_contra! er
  obtain ⟨q,hq,eqr⟩ := hit r ⟨hr.1,hr.2.trans hb.2.2⟩ er.le
  have bq : b ≤ q := minb ⟨eqr,hq.1,hq.2.trans (hr.2.trans hb.2.2)⟩
  exact er.ne (eqr.symm.trans (congrArg f (le_antisymm hq.2 (hr.2.trans bq))))

private lemma kernel_lt {L T d ρ : ℝ} {c : ℝ → ℝ} (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hc : ContinuousOn c (Icc 0 T)) (hn : ∀ s, 0 ≤ c s)
    (h : Real.exp (L*T) * (d + ∫ s in (0 : ℝ)..T, c s) < ρ)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    d * Real.exp (L*t) + (∫ s in (0 : ℝ)..t, Real.exp (L*(t-s)) * c s) < ρ := by
  have ct := hc.mono (Icc_subset_Icc (le_refl 0) ht.2)
  have ck : ContinuousOn (fun s => Real.exp (L*(t-s))) (Icc 0 t) := by fun_prop
  refine lt_of_le_of_lt ?_ h
  rw [mul_add, mul_comm _ d, ← intervalIntegral.integral_const_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL)) hd)
  have cg : ContinuousOn (fun s => Real.exp (L*T) * c s) (Icc 0 T) :=
    continuousOn_const.mul hc
  refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Filter.Eventually.of_forall fun s => mul_nonneg (Real.exp_pos _).le (hn s))
    (cg.intervalIntegrable_of_Icc (ht.1.trans ht.2)))
  apply intervalIntegral.integral_mono_on ht.1 ((ck.mul ct).intervalIntegrable_of_Icc ht.1)
    ((cg.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
  intro s hs
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((sub_le_self t hs.1).trans ht.2) hL)) (hn s)

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma compactTube {T ρ : ℝ} {v : ℝ → E} (hv : ContinuousOn v (Icc 0 T)) :
    IsCompact (closedTube T ρ v) := by
  let K := Icc 0 T ×ˢ Metric.closedBall (0 : E) ρ
  let g := fun p : ℝ × E => (p.1, p.2 + v p.1)
  have cg : ContinuousOn g K := continuousOn_fst.prodMk
    (continuousOn_snd.add (hv.comp continuousOn_fst (fun _ hp => hp.1)))
  have eq : closedTube T ρ v = g '' K := by
    ext p
    constructor
    · rcases p with ⟨t,x⟩
      intro hp
      exact ⟨(t,x-v t),⟨hp.1,by simpa [Metric.mem_closedBall] using hp.2⟩,by simp [g]⟩
    · rintro ⟨⟨s,y⟩,⟨hs,hy⟩,rfl⟩
      exact ⟨hs,by simpa [g,Metric.mem_closedBall] using hy⟩
  rw [eq]
  exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn cg

private lemma errorBound {t L : ℝ} {w dw : ℝ → E} {c : ℝ → ℝ}
    (ht : 0 ≤ t) (hL : 0 ≤ L) (hw : C1OnInterval 0 t w dw)
    (hc : ContinuousOn c (Icc 0 t)) (hn : ∀ s, 0 ≤ c s)
    (hb : ∀ s ∈ Icc 0 t, ‖dw s‖ ≤ L * ‖w s‖ + c s) :
    ‖w t‖ ≤ ‖w 0‖ * Real.exp (L*t) +
      ∫ s in (0 : ℝ)..t, Real.exp (L*(t-s)) * c s := by
  let _ := FiniteDimensional.complete ℝ E
  have cw := C1OnInterval.continuousOn hw
  have hi (r : ℝ) (hr : r ∈ Icc 0 t) :
      ‖w r‖ ≤ ‖w 0‖ + ∫ s in (0 : ℝ)..r, (L * ‖w s‖ + c s) := by
    have sub : Icc 0 r ⊆ Icc 0 t := Icc_subset_Icc le_rfl hr.2
    have idw : IntervalIntegrable dw volume 0 r :=
      (hw.1.mono sub).intervalIntegrable_of_Icc hr.1
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 (cw.mono sub)
      (fun s hs => (hw.2 s (sub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Filter.mem_of_superset (Icc_mem_nhds hs.1 hs.2) sub)) idw
    calc
      ‖w r‖ ≤ ‖w 0‖ + ‖w r - w 0‖ := by
        simpa using norm_add_le (w 0) (w r - w 0)
      _ ≤ _ := by
        rw [← eq]
        apply add_le_add le_rfl
        refine (intervalIntegral.norm_integral_le_integral_norm hr.1).trans ?_
        exact intervalIntegral.integral_mono_on hr.1 idw.norm
          ((((continuousOn_const.mul cw.norm).add hc).mono sub).intervalIntegrable_of_Icc hr.1)
          (fun s hs => hb s (sub hs))
  have hg := D13Unified.Ch05.Gronwall.forward 0 t ‖w 0‖ (fun s => ‖w s‖) (fun _ => L) c
    ht (norm_nonneg _) cw.norm continuousOn_const hc
    (fun s _ => ⟨norm_nonneg _,hL,hn s⟩) hi t (right_mem_Icc.mpr ht)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    mul_comm t L, mul_comm (_ - _) L, mul_comm (c _) (Real.exp _)] using hg

theorem regularResidual : ODE.regularResidualExpected.{u} := by
  intro E _ _ _ Ω T ρ L v dv U F x₀ _ hT hρ hL hv _ hsub hΩ hf lip small
  have cv := C1OnInterval.continuousOn hv
  have center (s : ℝ) : ‖v s - v s‖ ≤ ρ := by simpa using hρ.le
  let c := fun s => ‖residual F v dv s‖
  have cf : ContinuousOn (fun s => F s (v s)) (Icc 0 T) :=
    hf.2.1.comp (continuousOn_id.prodMk cv) (fun s hs => hsub ⟨hs,center s⟩)
  have cc : ContinuousOn c (Icc 0 T) := (hv.1.sub cf).norm
  have cn : ∀ s, 0 ≤ c s := fun _ => norm_nonneg _
  have margin := kernel_lt (d := initialError x₀ v) hL (norm_nonneg _) cc cn small
  have h0 : ‖x₀ - v 0‖ < ρ := by
    simpa [initialError,ODE.initialError] using margin 0 (left_mem_Icc.mpr hT.le)
  obtain ⟨J,x,_,ord,z,sol,_,extend⟩ := continuation T U F x₀ hf
    (hsub ⟨left_mem_Icc.mpr hT.le,h0.le⟩)
  have bound (t : ℝ) (ht : t ∈ Icc 0 T) (jt : t ∈ J)
      (stay : ∀ s ∈ Icc 0 t, ‖x s - v s‖ ≤ ρ) :
      ‖x t - v t‖ ≤ initialError x₀ v * Real.exp (L*t) +
        ∫ s in (0 : ℝ)..t, Real.exp (L*(t-s)) * c s := by
    obtain ⟨⟨_,init,cx⟩,_⟩ := sol t ht jt
    have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have cw : C1OnInterval 0 t (fun s => x s - v s) (fun s => F s (x s) - dv s) :=
      ⟨cx.1.sub (hv.1.mono sub), fun s hs =>
        (cx.2 s hs).sub ((hv.2 s (sub hs)).mono sub)⟩
    unfold initialError ODE.initialError
    rw [← init]
    apply errorBound ht.1 hL cw (cc.mono sub) cn
    intro s hs
    change ‖F s (x s) - dv s‖ ≤ L * ‖x s - v s‖ + ‖dv s - F s (v s)‖
    rw [norm_sub_rev (dv s)]
    have tri := dist_triangle (F s (x s)) (F s (v s)) (dv s)
    simp only [dist_eq_norm] at tri
    exact tri.trans
      (add_le_add (lip s (sub hs) _ _ (stay s hs) (center s)) le_rfl)
  have stay (a : ℝ) (ha : a ∈ Icc 0 T) (ja : a ∈ J) :
      ∀ s ∈ Icc 0 a, ‖x s - v s‖ ≤ ρ := by
    have sx := (sol a ha ja).1
    have sub : Icc 0 a ⊆ Icc 0 T := Icc_subset_Icc le_rfl ha.2
    apply noExit ((C1OnInterval.continuousOn sx.2.2).sub (cv.mono sub)).norm
    · simpa only [Pi.sub_apply, sx.2.1] using h0
    · intro t ht st
      exact (bound t (sub ht) (ord.out z ja ht) st).trans_lt (margin t (sub ht))
  have jT := extend _ (compactTube cv) hsub
    (fun t ht => ⟨ht.1,stay t ht.1 ht.2 t (right_mem_Icc.mpr ht.1.1)⟩)
  have hTT := right_mem_Icc.mpr hT.le
  refine ⟨x,(sol T hTT jT).1,fun t ht => (hΩ ((sol T hTT jT).2 t ht)).2,?_⟩
  intro t ht
  exact bound t ht (ord.out z jT ht) (stay t ht (ord.out z jT ht))

end JointExpansions.AN15
