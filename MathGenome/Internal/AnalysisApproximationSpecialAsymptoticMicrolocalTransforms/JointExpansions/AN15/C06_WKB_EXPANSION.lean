import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C06_WKB_EXPANSION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.WkbCorrection
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.WkbChart

noncomputable section
open Set
namespace JointExpansions.AN15.WKB
open scoped ContDiff
variable {S : ℝ} {R : ℝ → ℂ} {N : ℕ} {z : ℂ}
local notation "J" => Icc (0 : ℝ) S

private lemma endpoint (hs : 0 < S) (z : ℂ) :
    (if z = -1 then S else 0) ∈ J := by
  split <;> simp [hs.le]

private lemma primitive {p : ℝ} (hp : p ∈ J) {f : ℝ → ℂ}
    (hf : ContinuousOn f J) (x : ℝ) (hx : x ∈ J) :
    HasDerivWithinAt (fun y => ∫ t in p..y, f t) (f x) J x := by
  have h := hp.1.trans hp.2
  let g := fun t => f (projIcc 0 S h t)
  have cg : Continuous g := hf.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun t => (projIcc 0 S h t).property)
  have e : EqOn f g J := fun t ht => by simp [g, projIcc_of_mem h ht]
  have E : EqOn (fun y => ∫ t in p..y, f t) (fun y => ∫ t in p..y, g t) J :=
    fun _ hy => intervalIntegral.integral_congr (e.mono (uIcc_subset_Icc hp hy))
  rw [e hx]
  exact (intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable p x)
    (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt).hasDerivWithinAt.congr
      (fun _ ht => E ht) (E hx)

private lemma smoothDefect (hs : 0 < S) {f : ℝ → ℂ}
    (hr : ContDiffOn ℝ N R J) (hf : ContDiffOn ℝ (↑(N+2) : ℕ∞ω) f J) :
    ContDiffOn ℝ N (defect S R f) J := by
  have u := uniqueDiffOn_Icc hs
  have hd : ContDiffOn ℝ (↑N+1) (derivWithin f J) J :=
    hf.derivWithin u (by push_cast; exact le_rfl)
  exact (hr.mul (hf.of_le (Nat.cast_le.mpr (by omega)))).sub (hd.derivWithin u le_rfl)

private lemma smoothCoeff (hs : 0 < S) (hr : ContDiffOn ℝ N R J)
    (z : ℂ) (j : ℕ) (hj : j ≤ N) :
    ContDiffOn ℝ (↑(N-j+2) : ℕ∞ω) (transportCoeff S R z j) J := by
  induction j with
  | zero => exact contDiffOn_const
  | succ j ih =>
    have hd := smoothDefect hs (hr.of_le (Nat.cast_le.mpr (Nat.sub_le N j)))
      (ih (by omega))
    have hp := primitive (endpoint hs z) (hd.div_const (2*z)).continuousOn
    rw [show N-(j+1)+2 = N-j+1 by omega, Nat.cast_add, Nat.cast_one,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hs)]
    refine ⟨fun x hx => (hp x hx).differentiableWithinAt, fun h => (WithTop.natCast_ne_top _ h).elim,
      (hd.div_const (2*z)).congr ?_⟩
    intro x hx
    exact (hp x hx).derivWithin (uniqueDiffOn_Icc hs x hx)

private lemma recurrence (hs : 0 < S) (hr : ContDiffOn ℝ N R J)
    (hz : z ≠ 0) (j : ℕ) (hj : j ≤ N) (s : ℝ) (hx : s ∈ J) :
    2*z*derivWithin (transportCoeff S R z (j+1)) J s =
      defect S R (transportCoeff S R z j) s := by
  have hd := smoothDefect hs (hr.of_le (Nat.cast_le.mpr (Nat.sub_le N j)))
    (smoothCoeff hs hr z j hj)
  have hp := primitive (endpoint hs z) (hd.div_const (2*z)).continuousOn s hx
  rw [transportCoeff, hp.derivWithin (uniqueDiffOn_Icc hs s hx)]
  field_simp

private def wave (z : ℂ) (h s : ℝ) := Complex.exp (z*s/h)

private lemma waveD (z : ℂ) (h s : ℝ) :
    HasDerivWithinAt (wave z h) (wave z h s * (z/h)) J s := by
  simpa [wave] using!
    ((((hasDerivWithinAt_id s J).ofReal_comp.const_mul z).div_const (h : ℂ)).cexp)

set_option maxHeartbeats 1000000 in
private lemma residual (hs : 0 < S) (hr : ContDiffOn ℝ N R J)
    (hz : z ≠ 0) {h : ℝ} (hh : 0 < h) (n : ℕ) (hn : n ≤ N) :
    let A := transportCoeff S R z
    let V := approxWKB A z h n
    ∃ U : ℝ → ℂ, ∀ s ∈ J, HasDerivWithinAt V (U s) J s ∧
      HasDerivWithinAt U (((z^2/(h : ℂ)^2 + R s)*V s) -
        (h : ℂ)^n * wave z h s * defect S R (A n) s) J s := by
  have h0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  let A := transportCoeff S R z
  let E := wave z h
  let k := z/(h : ℂ)
  induction n with
  | zero =>
    have ev : approxWKB A z h 0 = E := by
      ext s
      simp [approxWKB, A, transportCoeff, E, wave]
    have d0 : derivWithin (A 0) J = 0 := derivWithin_const _ (1 : ℂ)
    have dd0 : derivWithin (derivWithin (A 0) J) J = 0 := by
      rw [d0]; exact derivWithin_const _ (0 : ℂ)
    refine ⟨fun s => E s * k, fun s hx => ?_⟩
    dsimp only
    change HasDerivWithinAt (approxWKB A z h 0) _ _ _ ∧ HasDerivWithinAt _ (_ * approxWKB A z h 0 s -
      _ * E s * defect S R (A 0) s) _ _
    rw [ev, defect, dd0, show A 0 s = 1 from rfl, Pi.zero_apply]
    refine ⟨waveD z h s, ?_⟩
    convert (waveD (S := S) z h s).mul_const k using 1
    dsimp [k, E]
    ring
  | succ n ih =>
    obtain ⟨U,hU⟩ := ih (by omega)
    let f := A (n+1)
    let g := derivWithin f J
    let c := (h : ℂ)^(n+1)
    have hf : ContDiffOn ℝ 2 f J :=
      (smoothCoeff hs hr z (n+1) hn).of_le (by exact_mod_cast (show 2 ≤ N-(n+1)+2 by omega))
    have hg : ContDiffOn ℝ 1 g J := hf.derivWithin (uniqueDiffOn_Icc hs) le_rfl
    have ev : approxWKB A z h (n+1) =
        fun s => approxWKB A z h n s + E s * (c * f s) := by
      funext s
      simp only [approxWKB, Finset.sum_range_succ, mul_add, E, wave, c, f]
    refine ⟨fun s => U s + (E s * k * (c*f s) + E s * (c*g s)), fun s hx => ?_⟩
    have df : HasDerivWithinAt f (g s) J s :=
      (hf.differentiableOn (by norm_num) s hx).hasDerivWithinAt
    have dg := (hg.differentiableOn one_ne_zero s hx).hasDerivWithinAt
    have de : HasDerivWithinAt E (E s * k) J s := waveD z h s
    have recn : 2*z*g s = defect S R (A n) s := recurrence hs hr hz n (by omega) s hx
    dsimp only
    rw [show approxWKB (transportCoeff S R z) z h (n+1) = _ from ev]
    refine ⟨(hU s hx).1.fun_add (de.fun_mul (df.const_mul c)), ?_⟩
    convert (hU s hx).2.fun_add (((de.mul_const k).fun_mul (df.const_mul c)).fun_add
      (de.fun_mul (dg.const_mul c))) using 1
    rw [← recn]
    change _ * (_ + E s * (c * f s)) - c * E s * (R s * f s - derivWithin g J s) = _
    dsimp only [c, k, E]
    rw [pow_succ]
    field_simp
    ring

private lemma regularSolution (hs : 0 < S) {W U P : ℝ → ℂ}
    (hp : ContinuousOn P J)
    (d : ∀ s ∈ J, HasDerivWithinAt W (U s) J s)
    (dd : ∀ s ∈ J, HasDerivWithinAt U (P s * W s) J s) :
    ContDiffOn ℝ 2 W J ∧ ∀ s ∈ J, derivWithin (derivWithin W J) J s = P s * W s := by
  have u := uniqueDiffOn_Icc hs
  have e : EqOn (derivWithin W J) U J := fun s hx => (d s hx).derivWithin (u s hx)
  have d2 : ∀ s ∈ J, HasDerivWithinAt (derivWithin W J) (P s * W s) J s :=
    fun s hx => (dd s hx).congr (fun _ ht => e ht) (e hx)
  have e2 : EqOn (derivWithin (derivWithin W J) J) (fun s => P s * W s) J :=
    fun s hx => (d2 s hx).derivWithin (u s hx)
  have dw : DifferentiableOn ℝ W J := fun s hx => (d s hx).differentiableWithinAt
  refine ⟨?_, e2⟩
  rw [show (2 : ℕ∞ω) = 1+1 from rfl, contDiffOn_succ_iff_derivWithin u]
  refine ⟨dw, by simp, (contDiffOn_one_iff_derivWithin u).mpr ⟨fun s hx =>
    (d2 s hx).differentiableWithinAt, (hp.mul dw.continuousOn).congr e2⟩⟩

private lemma uniformBound (hs : 0 < S) (hr : ContDiffOn ℝ N R J)
    {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, z^2 = σ → ∀ s ∈ J,
      ‖defect S R (transportCoeff S R z N) s‖ ≤ B := by
  obtain ⟨w,hw⟩ : ∃ w : ℂ, w^2 = σ := by
    rcases hσ with rfl|rfl
    · exact ⟨1, one_pow _⟩
    · exact ⟨Complex.I, Complex.I_sq⟩
  have bd := fun z : ℂ => isCompact_Icc.exists_bound_of_continuousOn
    (smoothDefect hs (hr.of_le (Nat.cast_le.mpr (Nat.sub_le N N)))
      (smoothCoeff hs hr z N le_rfl)).continuousOn
  obtain ⟨a,ha⟩ := bd w
  obtain ⟨b,hb⟩ := bd (-w)
  refine ⟨max 1 (max a b), lt_of_lt_of_le zero_lt_one (le_max_left ..), fun z hz s hx => ?_⟩
  apply le_trans _ (le_max_right ..)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hz.trans hw.symm) with rfl|rfl
  · exact le_max_of_le_left (ha s hx)
  · exact le_max_of_le_right (hb s hx)

set_option maxHeartbeats 800000 in
theorem expansion : expansionSpec := by
  intro a b σ q r chartData
  let L := phase a q b
  let I := Icc 0 L
  have hs : 0 < L := chartData.2.2.2.1
  have hσ : (σ : ℂ) = 1 ∨ (σ : ℂ) = -1 := by exact_mod_cast chartData.1
  dsimp only
  intro n hr
  let Q : ℝ → ℂ := fun s => r s
  have hq : ContDiffOn ℝ n Q I := Complex.ofRealCLM.contDiff.comp_contDiffOn hr
  obtain ⟨B,hB,bd⟩ := uniformBound hs hq hσ
  obtain ⟨C,δ,hC,hδ,corr⟩ := wkbCorrection hs Q hq.continuousOn
  refine ⟨C*B, δ, mul_pos hC hB, hδ, fun z hz => ?_⟩
  have hn : z ≠ 0 := by
    intro ez
    rw [ez, zero_pow (by decide : 2 ≠ 0)] at hz
    rcases hσ with e|e <;> simp [e] at hz
  let A := transportCoeff L Q z
  refine ⟨rfl, smoothCoeff hs hq z, fun j hj => ⟨?_, recurrence hs hq hn j hj.le⟩,
    fun h hh hδ' => ?_⟩
  · simp [transportCoeff]
  let V := approxWKB A z h n
  let P := fun s => (σ : ℂ)/(h : ℂ)^2 + Q s
  let F := fun s => (h : ℂ)^n * wave z h s * defect L Q (A n) s
  have cE : ContinuousOn (wave z h) I := fun s _ => (waveD (S := L) z h s).continuousWithinAt
  have cF : ContinuousOn F I := (continuousOn_const.mul cE).mul
    (smoothDefect hs (hq.of_le (Nat.cast_le.mpr (Nat.sub_le n n)))
      (smoothCoeff hs hq z n le_rfl)).continuousOn
  have bF : ∀ s ∈ I, ‖F s‖ ≤ h^n * B * ‖wave z h s‖ := by
    intro s hx
    simp only [F, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    calc
      _ ≤ h^n * ‖wave z h s‖ * B := mul_le_mul_of_nonneg_left (bd z hz s hx)
        (mul_nonneg (pow_nonneg hh.le _) (norm_nonneg _))
      _ = _ := by ring
  obtain ⟨D,Y,d0,y0,dD,dY,est⟩ := corr σ z hσ hz h hh hδ' (h^n*B) F cF bF
  obtain ⟨U,du⟩ := residual hs hq hn hh n le_rfl
  let W := fun s => V s + D s
  let T := fun s => U s + Y s
  have dw : ∀ s ∈ I, HasDerivWithinAt W (T s) I s :=
    fun s hx => (du s hx).1.fun_add (dD.2 s hx)
  have dt : ∀ s ∈ I, HasDerivWithinAt T (P s * W s) I s := by
    intro s hx
    have d := (du s hx).2
    rw [hz] at d
    convert d.fun_add (dY.2 s hx) using 1
    change P s * (V s + D s) = P s * V s - F s + (P s * D s + F s)
    ring
  have cp : ContinuousOn P I := continuousOn_const.add hq.continuousOn
  obtain ⟨smooth,eq⟩ := regularSolution hs cp dw dt
  have ew : EqOn (derivWithin W I) T I :=
    fun s hx => (dw s hx).derivWithin (uniqueDiffOn_Icc hs s hx)
  have ev : EqOn (derivWithin V I) U I :=
    fun s hx => (du s hx).1.derivWithin (uniqueDiffOn_Icc hs s hx)
  let p := if z = -1 then L else 0
  have hp : p ∈ I := endpoint hs z
  refine ⟨W, smooth, ?_, ?_, fun s hx => ⟨eq s hx, ?_⟩⟩
  · exact (congrArg (V p + ·) d0).trans (add_zero _)
  · exact (ew hp).trans (((congrArg (U p + ·) y0).trans (add_zero _)).trans (ev hp).symm)
  · change ‖V s + D s - V s‖ + h * ‖derivWithin W I s - derivWithin V I s‖ ≤ _
    rw [ew hx, ev hx, show T s = U s + Y s from rfl, add_sub_cancel_left, add_sub_cancel_left]
    apply (est s hx).trans
    exact le_of_eq (by ring)

end JointExpansions.AN15.WKB
