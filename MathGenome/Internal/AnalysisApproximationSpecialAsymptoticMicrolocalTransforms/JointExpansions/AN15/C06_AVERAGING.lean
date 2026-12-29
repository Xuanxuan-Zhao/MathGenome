import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C06_AVERAGING
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C04_REGULAR_RESIDUAL
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.PeriodicPrimitive
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Topology.MetricSpace.Thickening
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointExpansions.AN15.Averaging
open Set Metric Filter
open scoped Topology
open private kernel_lt from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C04_REGULAR_RESIDUAL
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P T : ℝ} {U : Set E} {f : ℝ → E → E} {d : ℝ → E → E →L[ℝ] E}

omit [NormedSpace ℝ E] in
private lemma jointOn {A : Type} [NormedAddCommGroup A] {q : ℝ → E → A}
    (h : Joint U q) : ContinuousOn (fun p : ℝ × E => q p.1 p.2) (univ ×ˢ U) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact Continuous.comp h (((continuous_snd.comp continuous_subtype_val).subtype_mk
    (fun p : ↥((univ : Set ℝ) ×ˢ U) => p.property.2)).prodMk
    (continuous_fst.comp continuous_subtype_val))

private lemma corrected {a ε : ℝ} {y : ℝ → E}
    (hu : IsOpen U) (hf : Joint U f) (pf : Properties P U f) (pd : Lift P U f d)
    (hy : MapsTo y (Icc 0 a) U)
    (dy : ∀ t ∈ Icc 0 a, HasDerivWithinAt y (ε • mean P f (y t)) (Icc 0 a) t) :
    [FiniteDimensional ℝ E] →
    C1OnInterval 0 a (fun t => y t + ε • primitive P f t (y t))
      (fun t => ε • f t (y t) + ε^2 • primitive P d t (y t) (mean P f (y t))) := by
  intro inst
  have cy : ContinuousOn y (Icc 0 a) := fun t ht => (dy t ht).continuousWithinAt
  have cm : MapsTo (fun t => (t,y t)) (Icc 0 a) (univ ×ˢ U) :=
    fun _ ht => ⟨mem_univ _,hy ht⟩
  have cp := continuousOn_id.prodMk cy
  have hd := jointOn pd.2.1.2.1.1
  constructor
  · exact (((jointOn hf).comp cp cm).const_smul ε).add
      (((hd.comp cp cm).clm_apply (pf.1.comp cy hy)).const_smul (ε^2))
  intro t ht
  have m : univ ×ˢ U ∈ 𝓝 (t,y t) :=
    (isOpen_univ.prod hu).mem_nhds ⟨mem_univ _,hy ht⟩
  let L := ContinuousLinearMap.smulRightL ℝ ℝ E (1 : ℝ →L[ℝ] ℝ)
  have D := hasStrictFDerivAt_uncurry_coprod (u := (t,y t)) (f := primitive P f)
    (f₁ := fun s x => L (f s x - mean P f x)) (f₂ := primitive P d)
    (mem_of_superset m fun p hp => ((pf.2.2.2.1 p.2 hp.2).2 p.1).1.hasFDerivAt)
    (mem_of_superset m fun p hp => pd.2.2.2.1 p.1 p.2 hp.2)
    (L.continuous.continuousAt.comp (((jointOn hf).continuousAt m).sub
      ((pf.1.continuousAt (hu.mem_nhds (hy ht))).comp (f := Prod.snd) (x := (t,y t)) continuousAt_snd)))
    (hd.continuousAt m)
  have h := D.hasFDerivAt.comp_hasDerivWithinAt t
    ((hasDerivAt_id' t).hasDerivWithinAt.prodMk (dy t ht))
  have hh := (dy t ht).add (h.const_smul ε)
  change HasDerivWithinAt _ (ε • mean P f (y t) + ε •
    ((1 : ℝ) • (f t (y t) - mean P f (y t)) +
      primitive P d t (y t) (ε • mean P f (y t)))) _ _ at hh
  rw [map_smul, one_smul] at hh
  rw [smul_add, smul_sub, ← mul_smul, ← add_assoc, add_sub_cancel, ← sq] at hh
  exact hh

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma fieldLip {ε B L : ℝ} {g : ℝ → E → E}
    (hs : Spatial U f d) (he : 0 < ε) (he1 : ε ≤ 1)
    {K : Set E} (hk : Convex ℝ K) (ku : K ⊆ U)
    (bd : ∀ z ∈ K, ∀ t, ‖d t z‖ ≤ B)
    {t : ℝ} (hg : ∀ x ∈ U, ∀ y ∈ U, ‖g t x - g t y‖ ≤ L * ‖x-y‖)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    ‖(ε • f t x + ε^2 • g t x) - (ε • f t y + ε^2 • g t y)‖ ≤
      (ε * (B + |L|)) * ‖x-y‖ := by
  have h := hk.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hs t z (ku hz)).hasFDerivWithinAt) (fun z hz => bd z hz t) hy hx
  rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg he.le, Real.norm_of_nonneg (sq_nonneg ε)]
  have hg' := (hg x (ku hx) y (ku hy)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))
  calc
    _ ≤ ε * (B * ‖x-y‖) + ε * (|L| * ‖x-y‖) :=
      add_le_add (mul_le_mul_of_nonneg_left h he.le)
        (mul_le_mul (pow_le_of_le_one he.le he1 (by decide : (2:ℕ) ≠ 0)) hg'
          (norm_nonneg _) he.le)
    _ = _ := by ring

private lemma relative {ε a L : ℝ} {g : ℝ → E → E}
    (hu : IsOpen U) (hf : Joint U f) (hs : Spatial U f d) (pd : Properties P U d)
    (he : 0 < ε) (he1 : ε ≤ 1)
    (cg : ContinuousOn (fun p : ℝ × E => g p.1 p.2) (Ici 0 ×ˢ U))
    (hg : ∀ t ≥ 0, ∀ x ∈ U, ∀ y ∈ U, ‖g t x - g t y‖ ≤ L * ‖x-y‖) :
    ODE.RelativeField a (Icc 0 a ×ˢ U) (fun t x => ε • f t x + ε^2 • g t x) := by
  refine ⟨⟨univ ×ˢ U,isOpen_univ.prod hu,by ext; simp⟩,
    (((jointOn hf).mono (prod_mono (subset_univ _) (Subset.refl U))).const_smul ε).add
      ((cg.mono (prod_mono Icc_subset_Ici_self (Subset.refl U))).const_smul (ε^2)), ?_⟩
  intro s z hz
  obtain ⟨r,hr,hrU⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hz.2)
  obtain ⟨B,hB⟩ := pd.2.2.2.2.2 _ (isCompact_closedBall z r) hrU
  refine ⟨1,r,ε * (|B| + |L|),one_pos,hr,by positivity,
    prod_mono inter_subset_right (ball_subset_closedBall.trans hrU),?_⟩
  intro t ht x hx y hy
  exact fieldLip hs he he1 (convex_closedBall z r) hrU
    (fun w hw u => ((hB w hw).2 u).1.trans (le_abs_self B)) (hg t ht.2.1)
    (ball_subset_closedBall hx) (ball_subset_closedBall hy)

set_option maxHeartbeats 700000 in
private lemma scaled {ε ρ A D B : ℝ} {F : ℝ → E → E} {v dv : ℝ → E} {z : E}
    (hu : IsOpen U) (ht : 0 ≤ T) (he : 0 < ε) (hr : 0 < ρ) (ha : 0 ≤ A)
    (hv : C1OnInterval 0 (T/ε) v dv)
    (tube : ∀ t ∈ Icc 0 (T/ε), ∀ x, ‖x-v t‖ ≤ ρ → x ∈ U)
    (hf : ODE.RelativeField (T/ε) (Icc 0 (T/ε) ×ˢ U) F)
    (lip : ∀ t ∈ Icc 0 (T/ε), ∀ x y, ‖x-v t‖ ≤ ρ → ‖y-v t‖ ≤ ρ →
      ‖F t x - F t y‖ ≤ ε*A*‖x-y‖)
    (err : ∀ t ∈ Icc 0 (T/ε), ‖dv t - F t (v t)‖ ≤ ε^2*D)
    (init : ‖z-v 0‖ ≤ B*ε)
    (small : (Real.exp (A*T)*(B+T*D)+1)*ε < ρ) :
    ∃ x, SolvesIVP 0 (T/ε) 0 F z x ∧ MapsTo x (Icc 0 (T/ε)) U ∧
      uniformErrorLE 0 (T/ε) x v ((Real.exp (A*T)*(B+T*D)+1)*ε) := by
  rcases ht.eq_or_lt with rfl|ht
  · simp only [zero_div, Icc_self, mul_zero, Real.exp_zero, zero_mul, add_zero, one_mul] at *
    have hz : ‖z-v 0‖ ≤ (B+1)*ε := by linarith
    refine ⟨fun _ => z, ⟨by simp,rfl,?_,?_⟩,
      fun t _ => tube 0 rfl z (hz.trans small.le), ?_⟩
    · rw [Icc_self]
      exact continuousOn_singleton _ _
    · rw [Icc_self]
      exact fun _ _ => hasDerivWithinAt_iff_hasFDerivWithinAt.mpr HasFDerivWithinAt.singleton
    unfold uniformErrorLE ODE.uniformErrorLE
    rw [Icc_self]
    rintro t (rfl : t = 0)
    exact hz
  have hp := div_pos ht he
  have hl := mul_nonneg he.le ha
  have mv : MapsTo v (Icc 0 (T/ε)) U :=
    fun t h => tube t h _ (by simpa using hr.le)
  let c := fun s => ‖residual F v dv s‖
  have cf : ContinuousOn (fun s => F s (v s)) (Icc 0 (T/ε)) :=
    hf.2.1.comp (continuousOn_id.prodMk (C1OnInterval.continuousOn hv))
      (fun s h => ⟨h,mv h⟩)
  have cc : ContinuousOn c (Icc 0 (T/ε)) := (hv.1.sub cf).norm
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (g := fun _ => ε^2*D) hp.le
    (cc.intervalIntegrable_of_Icc hp.le) intervalIntegrable_const err
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  have bound : Real.exp (ε*A*(T/ε)) * (initialError z v + ∫ s in (0:ℝ)..T/ε, c s)
      < (Real.exp (A*T)*(B+T*D)+1)*ε := by
    rw [show ε*A*(T/ε) = A*T by field_simp]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (add_le_add init hi) (Real.exp_pos _).le) ?_
    rw [show T/ε * (ε^2*D) = T*D*ε by field_simp]
    linarith
  obtain ⟨x,hx,mx,bx⟩ := regularResidual U (T/ε) ρ (ε*A) v dv (Icc 0 (T/ε) ×ˢ U) F z hu hp hr hl hv mv
    (fun p h => ⟨h.1,tube _ h.1 _ h.2⟩) (Subset.refl _) hf lip (bound.trans small)
  exact ⟨x,hx,mx,fun t h => (bx t h).trans
    (kernel_lt (d := initialError z v) hl (norm_nonneg _) cc
      (fun _ => norm_nonneg _) bound t h).le⟩

set_option maxHeartbeats 1200000 in
theorem averaging : averagingExpected := by
  intro E _ _ _ P T C₀ U f d g Y hp ht hu hf hd hs hg my hY
  obtain ⟨η,G,L,hη,hg⟩ := hg
  let := FiniteDimensional.complete ℝ E
  have pf := properties hp hf
  have pd := lift hp hu hf hd hs
  have hk := isCompact_Icc.image_of_continuousOn (C1OnInterval.continuousOn hY)
  obtain ⟨r,hr,ku⟩ := hk.exists_cthickening_subset_open hu my.image_subset
  let K := cthickening r (Y '' Icc 0 T)
  obtain ⟨B,bf⟩ := pf.2.2.2.2.2 K hk.cthickening ku
  obtain ⟨M,bd⟩ := pd.2.1.2.2.2.2.2 K hk.cthickening ku
  let A := |M| + |L|
  let H := 2 * P * |B|
  let D := 2 * P * |M| * |B| + |G| + A * H
  let R := Real.exp (A*T) * (|C₀| + T*D) + 1
  have ha : 0 ≤ A := by unfold A; positivity
  have hh : 0 ≤ H := by unfold H; positivity
  have hd0 : 0 ≤ D := by unfold D; positivity
  have hr0 : 0 < R := by unfold R; positivity
  have hc : 0 < R+H := by positivity
  refine ⟨R+H,min η (min 1 (r/2/(R+H))),hc,by positivity,?_⟩
  intro ε hε z hz
  obtain ⟨he,he'⟩ := hε
  obtain ⟨ltη,lt1,ltc⟩ := (lt_min_iff.mp he').imp_right lt_min_iff.mp
  have small := (lt_div_iff₀ hc).mp ltc
  rw [mul_comm,add_mul] at small
  have sh := (le_add_of_nonneg_left (mul_nonneg hr0.le he.le)).trans_lt small
  have sr := (le_add_of_nonneg_right (mul_nonneg hh he.le)).trans_lt small
  obtain ⟨cg,bg⟩ := hg ε ⟨he,ltη⟩
  let F := fun t x => ε • f t x + ε^2 • g t x ε
  let y := fun t => Y (ε*t)
  let v := fun t => y t + ε • primitive P f t (y t)
  let dv := fun t => ε • f t (y t) + ε^2 • primitive P d t (y t) (mean P f (y t))
  have mt : MapsTo (fun t => ε*t) (Icc 0 (T/ε)) (Icc 0 T) := by
    intro t h
    exact ⟨mul_nonneg he.le h.1,by change ε*t ≤ T; rw [mul_comm]; exact (le_div_iff₀ he).mp h.2⟩
  have dy (t) (h : t ∈ Icc 0 (T/ε)) :
      HasDerivWithinAt y (ε • mean P f (y t)) (Icc 0 (T/ε)) t := by
    have de : HasDerivAt (fun t => ε*t) ε t := by
      simpa using (hasDerivAt_id' t).const_mul ε
    exact (hY.2 _ (mt h)).scomp t de.hasDerivWithinAt mt
  have hv : C1OnInterval 0 (T/ε) v dv := corrected hu hf.1 pf pd (my.comp mt) dy
  have sub (t) (h : t ∈ Icc 0 (T/ε)) : closedBall (y t) r ⊆ K :=
    closedBall_subset_cthickening (show y t ∈ Y '' Icc 0 T from ⟨_,mt h,rfl⟩) r
  have cy (t) : y t ∈ closedBall (y t) r := mem_closedBall_self hr.le
  have corr (t) (h : t ∈ Icc 0 (T/ε)) : ‖v t-y t‖ ≤ H*ε := by
    unfold v
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg he.le, mul_comm H]
    exact mul_le_mul_of_nonneg_left (((bf _ (sub t h (cy t))).2 t).2.1.trans
      (mul_le_mul_of_nonneg_left (le_abs_self B) (by positivity))) he.le
  have near (t) (h : t ∈ Icc 0 (T/ε)) (x) (hx : ‖x-v t‖ ≤ r/2) :
      x ∈ closedBall (y t) r := by
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub x (v t) (y t)).trans
      ((add_le_add hx ((corr t h).trans sh.le)).trans (by linarith))
  have lip (t) (h : t ∈ Icc 0 (T/ε)) {x w}
      (hx : x ∈ closedBall (y t) r) (hw : w ∈ closedBall (y t) r) :
      ‖F t x - F t w‖ ≤ ε*A*‖x-w‖ :=
    fieldLip (g := fun s u => g s u ε) hs he lt1.le (convex_closedBall _ _)
      ((sub t h).trans ku) (fun u hu s => ((bd u (sub t h hu)).2 s).1.trans
        (le_abs_self M)) (bg t h.1).2 hx hw
  have err (t) (h : t ∈ Icc 0 (T/ε)) : ‖dv t - F t (v t)‖ ≤ ε^2*D := by
    have hy := sub t h (cy t)
    have h₁ : ‖primitive P d t (y t)‖ ≤ 2*P*|M| :=
      ((bd _ hy).2 t).2.1.trans (mul_le_mul_of_nonneg_left (le_abs_self M) (by positivity))
    have h₂ : ‖mean P f (y t)‖ ≤ |B| := (bf _ hy).1.trans (le_abs_self _)
    have h₃ := ((bg t h.1).1 _ (ku hy)).trans (le_abs_self G)
    have e₁ : ‖dv t - F t (y t)‖ ≤ ε^2*(2*P*|M| * |B| + |G|) := by
      unfold dv F
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
        (((primitive P d t (y t)).le_opNorm _).trans
          (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity))) h₃)) (sq_nonneg ε)
    have e₂ := lip t h (cy t) (near t h (v t) (by simp; positivity))
    rw [norm_sub_rev (y t)] at e₂
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F t (y t)) _).trans
      ((add_le_add e₁ (e₂.trans (mul_le_mul_of_nonneg_left (corr t h)
        (mul_nonneg he.le ha)))).trans ?_)
    unfold D
    exact le_of_eq (by ring)
  have init : ‖z-v 0‖ ≤ |C₀| * ε := by
    simpa [v,y,primitive] using hz.trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) he.le)
  have rel : ODE.RelativeField (T/ε) (Icc 0 (T/ε) ×ˢ U) F :=
    relative (g := fun s u => g s u ε) hu hf.1 hs pd.2.1 he lt1.le cg
      (fun t h => (bg t h).2)
  obtain ⟨x,hx,mx,bx⟩ := scaled hu ht he (half_pos hr) ha hv
    (fun t h u hu => ku (sub t h (near t h u hu))) rel
    (fun t h u w h₁ h₂ => lip t h (near t h u h₁) (near t h w h₂)) err init sr
  refine ⟨x,hx,mx,fun t h => ?_⟩
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (v t) _).trans
    (add_le_add (bx t h) (corr t h))

end JointExpansions.AN15.Averaging
