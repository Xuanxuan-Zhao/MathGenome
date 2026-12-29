import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.WkbChart
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.WkbCorrection
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C06_WKB_NORMAL_FORM

noncomputable section
namespace JointExpansions.AN15.WKB
open Set ComplexConjugate

variable {K : Type} [RCLike K] [FiniteDimensional ℝ K]
variable {S : ℝ} {P : ℝ → K} {X Y : Column K}

private lemma uniqueSol (hs : 0 < S) (hp : ContinuousOn P (Icc 0 S))
    (hx : Solution S P X) (hy : Solution S P Y)
    (e : X.1 0 = Y.1 0 ∧ X.2 0 = Y.2 0) :
    ∀ t ∈ Icc 0 S, X.1 t = Y.1 t ∧ X.2 t = Y.2 t := by
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hs.le⟩
  obtain ⟨u, _, hu⟩ := secondOrderIVP hs h0 P (fun _ => 0) (fun _ => 0)
    (Y.1 0) (Y.2 0) hp continuousOn_const continuousOn_const
  have aux (Z : Column K) (hz : Solution S P Z)
      (ez : Z.1 0 = Y.1 0 ∧ Z.2 0 = Y.2 0) :
      EqOn (fun t => (Z.1 t, Z.2 t)) u (Icc 0 S) := by
    apply hu
    refine ⟨h0, Prod.ext ez.1 ez.2, ?_, ?_⟩
    · have c1 : ContinuousOn Z.1 (Icc 0 S) := fun t ht => (hz t ht).1.continuousWithinAt
      have c2 : ContinuousOn Z.2 (Icc 0 S) := fun t ht => (hz t ht).2.continuousWithinAt
      simpa using c2.prodMk (hp.mul c1)
    · intro t ht
      simpa using (hz t ht).1.prodMk (hz t ht).2
  intro t ht
  exact Prod.mk.inj ((aux X hx e ht).trans (aux Y hy ⟨rfl,rfl⟩ ht).symm)

private lemma basisOfDet (hs : 0 < S) (hp : ContinuousOn P (Icc 0 S))
    (hx : Solution S P X) (hy : Solution S P Y)
    (hd : X.1 0 * Y.2 0 - X.2 0 * Y.1 0 ≠ 0) : Fundamental S P X Y := by
  refine ⟨hx, hy, ?_⟩
  intro Z hz
  let d := X.1 0 * Y.2 0 - X.2 0 * Y.1 0
  let a := (Z.1 0 * Y.2 0 - Z.2 0 * Y.1 0) / d
  let b := (X.1 0 * Z.2 0 - X.2 0 * Z.1 0) / d
  refine ⟨(a,b), ?_, ?_⟩
  · let U : Column K := (fun t => a * X.1 t + b * Y.1 t, fun t => a * X.2 t + b * Y.2 t)
    have hu : Solution S P U := by
      intro t ht
      refine ⟨((hx t ht).1.const_mul a).add ((hy t ht).1.const_mul b), ?_⟩
      apply (((hx t ht).2.const_mul a).add ((hy t ht).2.const_mul b)).congr_deriv
      dsimp [U]
      ring
    apply uniqueSol hs hp hu hz
    constructor <;> dsimp [U,a,b,d] <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd] <;> ring
  · intro c hc
    obtain ⟨h1,h2⟩ := hc 0 ⟨le_rfl, hs.le⟩
    apply Prod.ext <;> dsimp [a,b,d] <;> rw [← h1, ← h2, eq_div_iff hd] <;> ring

variable {p : ℝ → ℝ} {h C : ℝ} {z : ℂ} {U V : Column ℂ}

private lemma projected (L : ℂ →L[ℝ] K)
    (hu : Solution S (fun t => (p t : ℂ)) U) :
    Solution S (fun t => (p t : K)) (project L U) := by
  intro t ht
  refine ⟨L.hasFDerivAt.comp_hasDerivWithinAt t (hu t ht).1, ?_⟩
  apply (L.hasFDerivAt.comp_hasDerivWithinAt t (hu t ht).2).congr_deriv
  rw [← Complex.real_smul, map_smul, RCLike.real_smul_eq_coe_mul]
  rfl

private lemma dataZero (hu : Leading S h C p z U) (hz : z ≠ -1) :
    U.1 0 = 1 ∧ (h : ℂ) * U.2 0 = z := by
  simpa [hz,bare] using And.intro hu.2.1 hu.2.2.1

private lemma detNe (hs : 0 < S) (hc : C * h < 1)
    (hu : Leading S h C p z U) (hv : Leading S h C p (-z) V)
    (hz : z ≠ -1) (hn : ‖z‖ = 1) :
    U.1 0 * V.2 0 - U.2 0 * V.1 0 ≠ 0 := by
  obtain ⟨ha,hb⟩ := dataZero hu hz
  intro he
  rw [ha, one_mul, sub_eq_zero] at he
  have bound := hv.2.2.2 0 ⟨le_rfl, hs.le⟩
  simp only [bare, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero,
    mul_one, norm_one, he, ← mul_assoc, hb] at bound
  have tri := norm_sub_le (z * V.1 0 - -z) (z * (V.1 0 - 1))
  rw [show z * V.1 0 - -z - z * (V.1 0 - 1) = 2 * z by ring,
    norm_mul, norm_mul, hn, one_mul, mul_one] at tri
  norm_num at tri
  rw [sub_neg_eq_add] at bound
  linarith

private lemma oscillatory (hs : 0 < S) (hp : ContinuousOn p (Icc 0 S))
    (hh : 0 < h)
    (hu : Leading S h C p Complex.I U) (hv : Leading S h C p (-Complex.I) V) :
    (∀ t ∈ Icc 0 S, V.1 t = conj (U.1 t) ∧ V.2 t = conj (U.2 t)) ∧
    Fundamental S p (project Complex.re U) (project Complex.im U) := by
  have hn : Complex.I ≠ -1 := by
    intro e
    have := congrArg Complex.im e
    simp at this
  obtain ⟨ha,hb⟩ := dataZero hu hn
  obtain ⟨ha',hb'⟩ := dataZero hv (by intro e; have := congrArg Complex.im e; simp at this)
  have hnz : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  constructor
  · have cp := Complex.continuous_ofReal.comp_continuousOn hp
    apply uniqueSol hs cp hv.1 (projected Complex.conjCLE.toContinuousLinearMap hu.1)
    change V.1 0 = conj (U.1 0) ∧ V.2 0 = conj (U.2 0)
    refine ⟨by simp [ha,ha'], mul_left_cancel₀ hnz ?_⟩
    simpa [hb'] using (congrArg (conj : ℂ → ℂ) hb).symm
  · apply basisOfDet hs hp (projected Complex.reCLM hu.1) (projected Complex.imCLM hu.1)
    have hi := congrArg Complex.im hb
    simp at hi
    simp [project, ha]
    exact right_ne_zero_of_mul (hi ▸ one_ne_zero : h * (U.2 0).im ≠ 0)

private lemma bareDeriv (h : ℝ) (z : ℂ) (S t : ℝ) :
    HasDerivWithinAt (bare h z) (z / h * bare h z t) (Icc 0 S) t := by
  have dt := (hasDerivWithinAt_id t (Icc 0 S)).ofReal_comp
  apply (((dt.const_mul z).div_const (h : ℂ)).cexp).congr_deriv
  simp [bare, mul_comm]

set_option maxHeartbeats 600000 in
private lemma addBare {σ M : ℝ} {R : ℝ → ℝ} {D B : ℝ → ℂ}
    (hh : 0 < h) (hz : z^2 = (σ : ℂ))
    (d0 : D (if z = -1 then S else 0) = 0)
    (b0 : B (if z = -1 then S else 0) = 0)
    (hd : ODE.C1OnInterval 0 S D B)
    (hb : ODE.C1OnInterval 0 S B (fun t =>
      ((σ : ℂ) / (h : ℂ)^2 + R t) * D t + R t * bare h z t))
    (est : ∀ t ∈ Icc 0 S, ‖D t‖ + h * ‖B t‖ ≤ C * h * M * ‖bare h z t‖) :
    ∃ U, Leading S h (C*M) (fun t => σ / h^2 + R t) z U := by
  have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have scale (t : ℝ) : (h : ℂ) * (z / h * bare h z t) = z * bare h z t := by
    field_simp
  refine ⟨(fun t => D t + bare h z t, fun t => B t + z / h * bare h z t),
    ?_, by simp [d0], by simp [b0,scale], ?_⟩
  · intro t ht
    refine ⟨(hd.2 t ht).add (bareDeriv h z S t), ?_⟩
    apply ((hb.2 t ht).add ((bareDeriv h z S t).const_mul (z / h))).congr_deriv
    dsimp
    push_cast
    rw [← hz]
    ring
  · intro t ht
    simp only [add_sub_cancel_right, mul_add, scale, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hh, mul_right_comm C M h]
    exact est t ht

set_option maxHeartbeats 800000 in
theorem normalForm : normalFormSpec := by
  classical
  intro a b c q hab hc hq hmin
  obtain ⟨σ,R,H⟩ := chart hab hc hq hmin
  refine ⟨σ,R,H,?_⟩
  obtain ⟨sg,_,_,hs,_,_,_,_,_,cr,⟨A,hA⟩,_⟩ := H
  let S := phase a q b
  let M := |A| + 1
  have hm : 0 < M := by unfold M; positivity
  have cR : ContinuousOn (fun t => (R t : ℂ)) (Icc 0 S) :=
    Complex.continuous_ofReal.comp_continuousOn cr
  obtain ⟨C,δ,hC,hδ,corr⟩ := wkbCorrection hs _ cR
  have pos := mul_pos hC hm
  refine ⟨C*M, min δ (1 / (C*M)), pos, lt_min hδ (by positivity), ?_⟩
  intro h hh hsmall
  have small : C*M*h < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ pos).mp (lt_min_iff.mp hsmall).2
  let p := fun t => σ / h^2 + R t
  have cp : ContinuousOn p (Icc 0 S) := continuousOn_const.add cr
  have sign : (σ : ℂ) = 1 ∨ (σ : ℂ) = -1 := by exact_mod_cast sg
  have allRoots (w : ℂ) : ∃ U, w^2 = (σ : ℂ) → Leading S h (C*M) p w U := by
    by_cases hw : w^2 = (σ : ℂ)
    · have ce : ContinuousOn (bare h w) (Icc 0 S) :=
        fun t _ => (bareDeriv h w S t).continuousWithinAt
      have bound (t : ℝ) (ht : t ∈ Icc 0 S) :
          ‖(R t : ℂ) * bare h w t‖ ≤ M * ‖bare h w t‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (hA t ht).trans ((le_abs_self A).trans (le_add_of_nonneg_right zero_le_one))
      obtain ⟨D,B,d0,b0,hd,hb,est⟩ := corr _ w sign hw h hh (lt_min_iff.mp hsmall).1
        M _ (cR.mul ce) bound
      obtain ⟨U,hu⟩ := addBare (C := C) (R := R) (M := M) hh hw d0 b0 hd hb est
      exact ⟨U,fun _ => hu⟩
    · exact ⟨(0,0),fun e => (hw e).elim⟩
  choose W hW using allRoots
  let z := if σ = 1 then (1 : ℂ) else Complex.I
  have hz : z^2 = (σ : ℂ) ∧ z ≠ -1 ∧ ‖z‖ = 1 := by
    rcases sg with rfl | rfl
    · norm_num [z]
    · have hn : Complex.I ≠ -1 := by
        intro e
        have := congrArg Complex.im e
        simp at this
      norm_num [z,hn]
  have hu := hW z hz.1
  have hv := hW (-z) (by rw [neg_sq,hz.1])
  refine ⟨W,hW,basisOfDet hs (Complex.continuous_ofReal.comp_continuousOn cp)
    hu.1 hv.1 (detNe hs small hu hv hz.2.1 hz.2.2), ?_⟩
  intro e
  have ez : z = Complex.I := by norm_num [z,e]
  rw [ez] at hu hv
  exact oscillatory hs cp hh hu hv

end JointExpansions.AN15.WKB
