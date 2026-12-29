import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.RelativePoincare
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
noncomputable section
open Set MeasureTheory ContinuousAlternatingMap Filter
open scoped ContDiff Topology
namespace JointExpansions.AN19.Relative

section Integral
variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B]
  {U : Set E} {V : Set (E × ℂ)} {g : E × ℂ → B}

private def partialX (g : E × ℂ → B) (z : E × ℂ) :=
  (fderiv ℂ g z).comp (ContinuousLinearMap.inl ℂ E ℂ)

omit [ProperSpace E] [NormedSpace ℝ B] in
private lemma partialSmooth (hv : IsOpen V) (hg : ContDiffOn ℂ ∞ g V) :
    ContDiffOn ℂ ∞ (partialX g) V :=
  (hg.fderiv_of_isOpen hv (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_comp contDiffOn_const

omit [NormedSpace ℂ E] [ProperSpace E] [NormedSpace ℂ B] [NormedSpace ℝ B] in
private lemma sliceInt {x : E} (hg : ContinuousOn g V)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, (x,(t : ℂ)) ∈ V) :
    IntegrableOn (fun t : ℝ => g (x,t)) (Ioc 0 1) := by
  have h : ContinuousOn (fun t : ℝ => g (x,t)) (Icc 0 1) :=
    hg.comp (by fun_prop : ContinuousOn (fun t : ℝ => (x,(t : ℂ))) _) hx
  exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma intDeriv (hu : IsOpen U) (hv : IsOpen V)
    (hsub : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x,(t : ℂ)) ∈ V)
    (hg : ContDiffOn ℂ ∞ g V) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, g (y,t))
      (∫ t in (0 : ℝ)..1, partialX g (x,t)) x := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hx)
  have hd := (partialSmooth hv hg).continuousOn
  have hc := hd.comp (f := fun z : E × ℝ => (z.1,(z.2 : ℂ)))
    (s := Metric.closedBall x r ×ˢ Icc 0 1) (by fun_prop)
    (fun z hz => hsub z.1 (hs hz.1) z.2 hz.2)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x r).prod isCompact_Icc).exists_bound_of_continuousOn hc
  simp only [intervalIntegral.integral_of_le zero_le_one]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y (t : ℝ) => g (y,(t : ℂ))) (F' := fun y (t : ℝ) => partialX g (y,(t : ℂ)))
    (bound := fun _ => C) (Metric.closedBall_mem_nhds x hr) ?_
    (sliceInt hg.continuousOn (hsub x hx))
    (sliceInt hd (hsub x hx)).aestronglyMeasurable ?_ ?_ ?_
  · filter_upwards [hu.mem_nhds hx] with y hy
    exact (sliceInt hg.continuousOn (hsub y hy)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
    exact hC (y,t) ⟨hy,Ioc_subset_Icc_self ht⟩
  · exact integrableOn_const (by simp)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
    have h := (hg.differentiableOn (by simp)).differentiableAt
      (hv.mem_nhds (hsub y (hs hy) t (Ioc_subset_Icc_self ht)))
    exact h.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk (hasFDerivAt_const _ _))

private lemma intSmooth (hu : IsOpen U) (hv : IsOpen V)
    (hsub : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x,(t : ℂ)) ∈ V)
    (hg : ContDiffOn ℂ ∞ g V) :
    ContDiffOn ℂ ∞ (fun y => ∫ t in (0 : ℝ)..1, g (y,t)) U := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing B with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (intDeriv hu hv hsub hg hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hu]
    refine ⟨fun x hx => (intDeriv hu hv hsub hg hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (ih (partialSmooth hv hg)).congr fun x hx => (intDeriv hu hv hsub hg hx).fderiv
end Integral

variable {p m k : ℕ} {U : Set (Space p × Space m)}
local notation "X" => Space p × Space m

private def D : (X →L[ℂ] Alt m k) →L[ℂ] Alt m (k+1) :=
  (alternatizeUncurryFinCLM ℂ (Space m) ℂ).comp
    ((ContinuousLinearMap.inr ℂ (Space p) (Space m)).precomp (τ := RingHom.id ℂ) (Alt m k))

private lemma d_eq {a : Form p m k} {x : X} (ha : DifferentiableAt ℂ a x) :
    d a x = D (fderiv ℂ a x) := by
  have hh : HasFDerivAt (fun w : Space m => (x.1,w))
      (ContinuousLinearMap.inr ℂ (Space p) (Space m)) x.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  unfold d extDeriv
  rw [show fderiv ℂ (fun w => a (x.1,w)) x.2 = _ from
    (ha.hasFDerivAt.comp x.2 hh).fderiv]
  rfl

private lemma d_holo (hu : IsOpen U) {a : Form p m k} (ha : Holo U a) :
    Holo U (d a) ∧ EqOn (d (d a)) 0 U := by
  unfold Holo at *
  constructor
  · refine (D.contDiff.comp_contDiffOn (ha.fderiv_of_isOpen hu (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω)))).congr ?_
    exact fun x hx => d_eq ((ha.differentiableOn (by simp)).differentiableAt (hu.mem_nhds hx))
  · intro x hx
    have h : ContDiffAt ℂ ∞ (fun w => a (x.1,w)) x.2 :=
      (ha.contDiffAt (hu.mem_nhds hx)).comp x.2 (by fun_prop : ContDiffAt ℂ ∞ (fun w : Space m => (x.1,w)) x.2)
    exact extDeriv_extDeriv_apply h (by simp)

private def G (a : Form p m (k+1)) (z : X × ℂ) : Alt m k :=
  z.2^k • (a (z.1.1,z.2 • z.1.2)).curryLeft z.1.2

private def V (U : Set X) := {z : X × ℂ | (z.1.1,z.2 • z.1.2) ∈ U}

private lemma vOpen (hu : IsOpen U) : IsOpen (V U) :=
  hu.preimage (by fun_prop : Continuous (fun z : X × ℂ => (z.1.1,z.2 • z.1.2)))

private lemma gSmooth {a : Form p m (k+1)} (ha : Holo U a) :
    ContDiffOn ℂ ∞ (G a) (V U) := by
  have h := ContDiffOn.comp (t := U) (s := V U) (g := a)
    (f := fun z : X × ℂ => (z.1.1,z.2 • z.1.2)) ha (by fun_prop) (fun _ h => h)
  let C : Alt m (k+1) →L[ℂ] Space m →L[ℂ] Alt m k := curryLeftLI.toContinuousLinearMap
  have hc0 : ContDiff ℂ ∞ C := ContinuousLinearMap.contDiff _
  have hc := hc0.comp_contDiffOn h
  have hb := hc.clm_apply (contDiff_snd.comp contDiff_fst).contDiffOn
  exact (contDiffOn_snd.pow k).smul hb

private lemma mapDerivInt {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [CompleteSpace C] [NormedSpace ℝ C]
    (L : (A →L[ℂ] B) →L[ℂ] C) {f : ℝ → A →L[ℂ] B}
    (h : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun t => L (f t)) volume 0 1 ∧
      L (∫ t in (0 : ℝ)..1, f t) = ∫ t in (0 : ℝ)..1, L (f t) :=
  ⟨⟨L.integrable_comp (show Integrable f (volume.restrict _) from h.1),
    L.integrable_comp (show Integrable f (volume.restrict _) from h.2)⟩,
    (L.intervalIntegral_comp_comm h).symm⟩

private lemma dH_int (hu : IsOpen U) (hr : Radial U)
    {a : Form p m (k+1)} (ha : Holo U a) {x : X} (hx : x ∈ U) :
    IntervalIntegrable (fun t : ℝ => D (partialX (G a) (x,t))) volume 0 1 ∧
    d (H a) x = ∫ t in (0 : ℝ)..1, D (partialX (G a) (x,t)) := by
  have hd : HasFDerivAt (H a) (∫ t in (0 : ℝ)..1, partialX (G a) (x,t)) x :=
    intDeriv hu (vOpen hu) hr (gSmooth ha) hx
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (sliceInt (partialSmooth (vOpen hu) (gSmooth ha)).continuousOn (hr x hx))
  rw [d_eq hd.differentiableAt, hd.fderiv]
  exact mapDerivInt D hi

private def insertV (w : Space m) : Alt m (k+1) →L[ℂ] Alt m k :=
  (curryLeftLI (𝕜 := ℂ) (E := Space m) (F := ℂ) (n := k)).toContinuousLinearMap.flip w

private lemma cartan (w : Space m) (L : Space m →L[ℂ] Alt m (k+1)) :
    alternatizeUncurryFin ((insertV w).comp L) +
      (alternatizeUncurryFin L).curryLeft w = L w := by
  ext v
  have he (i : Fin (k+1)) :
      i.succ.removeNth (Matrix.vecCons w v) = Matrix.vecCons w (i.removeNth v) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [Fin.removeNth]
    | succ j => simp [Fin.removeNth, Fin.succ_succAbove_succ]
  simp only [ContinuousAlternatingMap.add_apply, curryLeft_apply_apply, alternatizeUncurryFin_apply,
    Fin.sum_univ_succ (n := k+1), Fin.removeNth_zero, he, Fin.val_zero, pow_zero,
    one_smul, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, Finset.sum_neg_distrib]
  change (∑ i : Fin (k+1), (-1 : ℤ)^i.val • L (v i) (Matrix.vecCons w (i.removeNth v))) +
    (L w v + -_) = _
  abel

private def Lw (a : Form p m k) (x : X) :=
  (fderiv ℂ a x).comp (ContinuousLinearMap.inr ℂ (Space p) (Space m))

private lemma curryDiff {A B E : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (C : A →L[ℂ] E →L[ℂ] B) {f : E → A} {f' : E →L[ℂ] A} {x : E}
    (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y => C (f y) y) (C (f x) + (C.comp f').flip x) x :=
  (C.hasFDerivAt.comp x hf).clm_apply (hasFDerivAt_id _)

private lemma gDerivative {a : Form p m (k+1)} {x : X} {t : ℂ}
    (ha : DifferentiableAt ℂ a (x.1,t • x.2))
    (hg : DifferentiableAt ℂ (G a) (x,t)) :
    (partialX (G a) (x,t)).comp (ContinuousLinearMap.inr ℂ (Space p) (Space m)) =
      t^k • ((a (x.1,t • x.2)).curryLeft +
        t • (insertV x.2).comp (Lw a (x.1,t • x.2))) := by
  let C : Alt m (k+1) →L[ℂ] Space m →L[ℂ] Alt m k := curryLeftLI.toContinuousLinearMap
  have hw := hasFDerivAt_id (𝕜 := ℂ) x.2
  have hp := (hasFDerivAt_const (𝕜 := ℂ) x.1 x.2).prodMk (hw.const_smul t)
  have hc := curryDiff C (ha.hasFDerivAt.comp x.2 hp)
  have hq := ((hasFDerivAt_const (𝕜 := ℂ) x.1 x.2).prodMk hw).prodMk
    (hasFDerivAt_const (𝕜 := ℂ) t x.2)
  have he := (hg.hasFDerivAt.comp x.2 hq).unique (hc.const_smul (t^k))
  refine he.trans ?_
  apply ContinuousLinearMap.ext
  intro v
  change t^k • ((a (x.1,t • x.2)).curryLeft v +
    (fderiv ℂ a (x.1,t • x.2) (0,t • v)).curryLeft x.2) =
    t^k • ((a (x.1,t • x.2)).curryLeft v +
    t • (fderiv ℂ a (x.1,t • x.2) (0,v)).curryLeft x.2)
  rw [show ((0,t • v) : X) = t • ((0,v) : X) by simp, map_smul, curryLeft_smul,
    _root_.smul_apply]

private lemma gIdentity {a : Form p m (k+1)} {x : X} {t : ℂ}
    (ha : DifferentiableAt ℂ a (x.1,t • x.2))
    (hg : DifferentiableAt ℂ (G a) (x,t)) :
    D (partialX (G a) (x,t)) + G (d a) (x,t) =
      t^(k+1) • Lw a (x.1,t • x.2) x.2 +
      (((k+1 : ℕ) : ℂ) * t^k) • a (x.1,t • x.2) := by
  change alternatizeUncurryFin ((partialX (G a) (x,t)).comp
    (ContinuousLinearMap.inr ℂ (Space p) (Space m))) +
      t^(k+1) • (d a (x.1,t • x.2)).curryLeft x.2 = _
  rw [gDerivative ha hg, d_eq ha, alternatizeUncurryFin_smul,
    alternatizeUncurryFin_add, alternatizeUncurryFin_curryLeft,
    alternatizeUncurryFin_smul, smul_add, ← mul_smul, ← pow_succ,
    add_assoc, ← smul_add]
  change _ + t^(k+1) • (_ + (alternatizeUncurryFin (Lw a (x.1,t • x.2))).curryLeft x.2) = _
  rw [cartan, add_comm (t^k • _), mul_comm, mul_smul]
  exact congrArg (fun b : Alt m (k+1) => t^(k+1) • Lw a (x.1,t • x.2) x.2 + t^k • b) (Nat.cast_smul_eq_nsmul ℂ (k+1) _).symm

private lemma lineDeriv {a : Form p m k} {x : X} {t : ℝ}
    (ha : DifferentiableAt ℂ a (x.1,(t : ℂ) • x.2)) :
    HasDerivAt (fun s : ℝ => a (x.1,(s : ℂ) • x.2))
      (Lw a (x.1,(t : ℂ) • x.2) x.2) t := by
  have hw : HasFDerivAt (fun w : Space m => (x.1,w))
      (ContinuousLinearMap.inr ℂ (Space p) (Space m)) ((t : ℂ) • x.2) :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hl := (ha.hasFDerivAt.comp _ hw).comp_hasDerivAt (t : ℂ)
    ((hasDerivAt_id' (t : ℂ)).smul_const x.2)
  rw [one_smul] at hl
  have h := hl.scomp t (hasDerivAt_id' t).ofReal_comp
  rw [Complex.ofReal_one, one_smul] at h
  exact h

private lemma Gint (hr : Radial U) {a : Form p m (k+1)} (ha : Holo U a)
    {x : X} (hx : x ∈ U) :
    IntervalIntegrable (fun t : ℝ => G a (x,t)) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (sliceInt (gSmooth ha).continuousOn (hr x hx))

private lemma homotopy (hu : IsOpen U) (hr : Radial U)
    {a : Form p m (k+1)} (ha : Holo U a) :
    EqOn (d (H a) + H (d a)) a U := by
  intro x hx
  obtain ⟨hi,he⟩ := dH_int hu hr ha hx
  have hj := Gint hr (d_holo hu ha).1 hx
  change d (H a) x + (∫ t in (0 : ℝ)..1, G (d a) (x,t)) = a x
  rw [he, ← intervalIntegral.integral_add hi hj]
  let f := fun s : ℝ => (s : ℂ)^(k+1) • a (x.1,(s : ℂ) • x.2)
  have hf : f 1 - f 0 = a x := by simp [f]; ext v; simp
  refine Eq.trans (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) ?_ (hi.add hj)) hf
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have h := (ContDiffOn.differentiableOn ha (by simp)).differentiableAt (hu.mem_nhds (hr x hx t ht))
  have hg := ((gSmooth ha).differentiableOn (by simp)).differentiableAt
    ((vOpen hu).mem_nhds (show (x,(t : ℂ)) ∈ V U from hr x hx t ht))
  rw [gIdentity h hg]
  have hl := ((hasDerivAt_id' t).ofReal_comp.pow (k+1)).smul (lineDeriv (x := x) h)
  rw [Complex.ofReal_one, mul_one, Nat.add_sub_cancel] at hl
  exact hl

private lemma zeroIdentity (hu : IsOpen U) (hr : Radial U)
    {a : Form p m 0} (ha : Holo U a) :
    EqOn (H (d a)) (fun x => a x - a (x.1,0)) U := by
  intro x hx
  let f := fun s : ℝ => a (x.1,(s : ℂ) • x.2)
  have hf : f 1 - f 0 = a x - a (x.1,0) := by simp [f]
  refine Eq.trans (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) ?_
    (Gint hr (d_holo hu ha).1 hx)) hf
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have h := (ContDiffOn.differentiableOn ha (by simp)).differentiableAt (hu.mem_nhds (hr x hx t ht))
  have he (L : Space m →L[ℂ] Alt m 0) :
      (alternatizeUncurryFin L).curryLeft x.2 = L x.2 := by
    ext v
    simp only [curryLeft_apply_apply, alternatizeUncurryFin_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero]
    exact congrArg (L x.2) (Subsingleton.elim _ _)
  rw [pow_zero, one_smul, d_eq h]
  change HasDerivAt f ((alternatizeUncurryFin (Lw a (x.1,(t : ℂ) • x.2))).curryLeft x.2) t
  rw [he]
  exact lineDeriv (x := x) h

private lemma H_zero (hr : Radial U) {a : Form p m (k+1)} (h : EqOn a 0 U) :
    EqOn (H a) 0 U := by
  intro x hx
  unfold H
  calc
    _ = ∫ _ in (0 : ℝ)..1, (0 : Alt m k) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      dsimp only
      rw [h (hr x hx t ht)]
      change (t : ℂ)^k • (0 : Alt m k) = 0
      ext v
      simp
    _ = _ := by simp

/-- Local complex power series give the joint regularity required below. -/
theorem holo_of_analytic {a : Form p m k} (h : AnalyticOnNhd ℂ a U) : Holo U a :=
  h.contDiffOn_of_completeSpace

theorem relativePoincare : relativePoincareType := by
  intro p m U hu hr
  refine ⟨fun a ha => d_holo hu ha, ?_, ?_⟩
  · intro k a ha
    have he := homotopy hu hr ha
    refine ⟨intSmooth hu (vOpen hu) hr (gSmooth ha), he, ?_⟩
    intro hc x hx
    have hh := he hx
    rw [Pi.add_apply, H_zero hr hc hx, Pi.zero_apply, add_zero] at hh
    exact hh
  · intro a ha
    have he := zeroIdentity hu hr ha
    refine ⟨he, fun hc x hx => sub_eq_zero.mp ((he hx).symm.trans (H_zero hr hc hx)), ?_⟩
    intro hi x hx
    have hh : (fun w => a (x.1,w)) =ᶠ[𝓝 x.2] (fun _ => a (x.1,0)) := by
      have hc : Continuous (fun w : Space m => (x.1,w)) := by fun_prop
      filter_upwards [hc.continuousAt (x := x.2) (hu.mem_nhds hx)] with w hw
      exact hi (x.1,w) hw
    unfold d extDeriv
    rw [hh.fderiv_eq, (hasFDerivAt_const (𝕜 := ℂ) (a (x.1,0)) x.2).fderiv]
    exact map_zero (alternatizeUncurryFinCLM ℂ (Space m) ℂ)

/-- Specialization hypotheses for a centered w-polydisc of arbitrary polyradius,
with any open parameter domain (in particular another polydisc). -/
theorem productPolydisc {P : Set (Space p)} (hP : IsOpen P) (r : Fin m → ℝ) :
    IsOpen (P ×ˢ {w : Space m | ∀ i, ‖w i‖ < r i}) ∧
    Radial (P ×ˢ {w : Space m | ∀ i, ‖w i‖ < r i}) := by
  constructor
  · apply hP.prod
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).norm continuous_const
  · intro x hx t ht
    refine ⟨hx.1, fun i => ?_⟩
    change ‖(t : ℂ) • x.2 i‖ < r i
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) (hx.2 i)

end JointExpansions.AN19.Relative
