import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D03_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D02_08
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Eigenframe
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D03_05
noncomputable section
open Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.Operator
namespace FourVolumes.EQ02.D03_06
open Eigenframe D02_08 D03_05 Levinson
open private act diff propagate basisIff from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D02_08
variable {n : ℕ}

private lemma factor : ∀ T t : ℝ, -1 < T → -1 < t →
    Real.exp (∫ u in T..t, 1 / (1 + u)) = (1 + t) / (1 + T) := by
  intro T t hT ht
  have h : 0 < 1 + T := by linarith
  have g : 0 < 1 + t := by linarith
  rw [intervalIntegral.integral_comp_add_left (fun u : ℝ => 1 / u),
    integral_one_div_of_pos h g, Real.exp_log (div_pos g h)]

theorem drift_conditional : Spec.drift := by
  refine ⟨fun T hT => ?_, factor⟩
  have h : Tendsto (fun t : ℝ => 1 + t) atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [eventually_ge_atTop r] with t ht
    linarith
  exact (h.atTop_div_const (show 0 < 1 + T by linarith)).congr'
    ((eventually_gt_atTop (-1 : ℝ)).mono fun t ht => (factor T t hT ht).symm)

private lemma eigen {A S : Mat n} {d : Vec n} {z : ℂ}
    (hs : IsUnit S) (e : A * S = S * diagonal d)
    (hz : Module.End.HasEigenvalue (toLin' A) z) : ∃ i, z = d i := by
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  let w := S⁻¹ *ᵥ v
  have hw : S *ᵥ w = v := by
    rw [show w = S⁻¹ *ᵥ v from rfl, mulVec_mulVec, mul_nonsing_inv S
      ((isUnit_iff_isUnit_det S).mp hs), one_mulVec]
  have eq : diagonal d *ᵥ w = z • w := by
    apply (mulVec_injective_iff_isUnit.mpr hs)
    rw [mulVec_mulVec, ← e, ← mulVec_mulVec, mulVec_smul, hw]
    exact hv.apply_eq_smul
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    have : w = 0 := funext h
    exact hv.2 (by simpa [this] using hw.symm)
  refine ⟨i, mul_right_cancel₀ hi ?_⟩
  simpa [mulVec, dotProduct, diagonal_apply] using congrFun eq.symm i

private lemma shift {L : Fin n → ℝ → ℂ} {k : Fin n} {b T C : ℝ} {J : Set (Fin n)}
    (hc : ∀ j, ContinuousOn (L j) (Ici T)) (hs : Separation L k b C J)
    (ht : b ≤ T) : Separation L k T C J := by
  intro j
  let d := fun t => (L j t - L k t).re
  have hd : ContinuousOn d (Ici T) := Complex.continuous_re.comp_continuousOn ((hc j).sub (hc k))
  have hi (u v : ℝ) (hu : T ≤ u) (hv : T ≤ v) : IntervalIntegrable d volume u v :=
    (hd.mono (ordConnected_Ici.uIcc_subset hu hv)).intervalIntegrable
  constructor
  · intro hj
    obtain ⟨h,g⟩ := (hs j).1 hj
    refine ⟨?_, fun u v hu hv => g u v (ht.trans hu) hv⟩
    obtain ⟨u,hu,hneg⟩ := ((eventually_ge_atTop T).and (h.eventually (eventually_lt_atBot 0))).exists
    have ib : IntervalIntegrable d volume b u := by
      by_contra hn
      exact hneg.ne (intervalIntegral.integral_undef hn)
    apply tendsto_atBot.2
    intro r
    filter_upwards [tendsto_atBot.1 h ((∫ x in b..T, d x) + r), eventually_ge_atTop T]
      with t h1 h2
    have e := intervalIntegral.integral_add_adjacent_intervals (ib.trans (hi u T hu le_rfl))
      (hi T t le_rfl h2)
    exact le_of_add_le_add_left (e.le.trans h1)
  · exact fun hj u v hu hv => (hs j).2 hj u v (ht.trans hu) hv

private def op : Mat n →L[ℂ] Vec n →L[ℂ] Vec n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => (toLin' M).toContinuousLinearMap
    map_add' := by intro A B; ext v i; exact congrFun (add_mulVec A B v) i
    map_smul' := by intro c A; ext v i; exact congrFun (smul_mulVec c A v) i }

private def entries : Mat n →L[ℝ] (Fin n → Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := of.symm
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private def remat (S R : ℝ → Mat n) (t : ℝ) :=
  (S t)⁻¹ * (R t * S t - deriv S t)

local instance : TopologicalSpace.PseudoMetrizableSpace (Mat n) := inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin n → Fin n → ℂ))
set_option maxHeartbeats 900000
private lemma remainder {S V R : ℝ → Mat n} {T C D : ℝ}
    (hs : ∀ t ∈ Ici T, ContDiffAt ℝ 1 S t)
    (hu : ∀ t ∈ Ici T, IsUnit (S t))
    (hb : ∀ t ∈ Ici T, ‖(S t)⁻¹‖ ≤ C)
    (hf : ∀ t ∈ Ici T, ‖S t‖ ≤ D)
    (hd : ∀ t ∈ Ici T, ‖deriv S t‖ ≤ C * ‖deriv V t‖)
    (hv : IntegrableOn (deriv V) (Ici T)) (hr : IntegrableOn R (Ici T)) :
    IntegrableOn (fun t => op (remat S R t)) (Ici T) := by
  have sc : ContinuousOn S (Ici T) := fun t ht => (hs t ht).continuousAt.continuousWithinAt
  have ic : ContinuousOn (fun t => (S t)⁻¹) (Ici T) := by
    intro t ht
    have det := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (hu t ht))
    have inv : ContinuousAt Inv.inv (S t) := continuousAt_matrix_inv _ (by
      simp only [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ det)
    exact (inv.comp (hs t ht).continuousAt).continuousWithinAt
  have dc : ContinuousOn (deriv S) (Ici T) :=
    fun t ht => ((hs t ht).derivWithin (m := 0) (by simp) |>.continuousAt).continuousWithinAt
  have di : IntegrableOn (deriv S) (Ici T) :=
    (hv.norm.const_mul C).mono' (dc.aestronglyMeasurable measurableSet_Ici)
      ((ae_restrict_mem measurableSet_Ici).mono hd)
  have rs : IntegrableOn (fun t => R t * S t) (Ici T) :=
    Integrable.mul_bdd (c := D) hr (sc.aestronglyMeasurable measurableSet_Ici)
      ((ae_restrict_mem measurableSet_Ici).mono hf)
  have rr : IntegrableOn (remat S R) (Ici T) :=
    Integrable.bdd_mul (c := C) (rs.sub di) (ic.aestronglyMeasurable measurableSet_Ici)
      ((ae_restrict_mem measurableSet_Ici).mono hb)
  exact op.integrable_comp rr

private lemma recover {A : Mat n} {V R S : ℝ → Mat n} {L : Fin n → ℝ → ℂ}
    {k : Fin n} {T : ℝ} {P : Mat n} {y : ℝ → Vec n}
    (ss : Tendsto S atTop (𝓝 P))
    (hs : ∀ t ∈ Ici T, ContDiffAt ℝ 1 S t)
    (hu : ∀ t ∈ Ici T, IsUnit (S t))
    (he : ∀ t ∈ Ici T, (A + V t) * S t = S t * diagonal (fun i => L i t))
    (hy : Matched L (fun t => op (remat S R t)) T k y) :
    Leading (fun t => A + V t + R t) P L T T k (fun t => S t *ᵥ y t) := by
  refine ⟨⟨hy.1.1, fun _ _ => trivial, ?_, ?_⟩, ?_⟩
  · intro u v sub
    have sc : ContDiffOn ℝ 1 S (uIcc u v) :=
      fun t ht => (hs t (sub ht)).contDiffWithinAt
    exact ACRules.bilinearAC (act (𝕂 := ℂ) (n := n)) (x := S) (y := y) sc.absolutelyContinuousOnInterval (hy.1.2.2.1 u v sub)
  · filter_upwards [hy.1.2.2.2, ae_restrict_mem measurableSet_Ici] with t ht h
    have dv := diff (act (𝕂 := ℂ) (n := n)) ((hs t h).differentiableAt (by simp)).hasDerivAt ht
    let D := diagonal (fun i => L i t)
    have ce : coefficient L (fun r => op (remat S R r)) t = D + remat S R t := by
      change D + LinearMap.toMatrix' (toLin' (remat S R t)) = _
      simp
    change HasDerivAt (fun r => S r *ᵥ y r)
      (deriv S t *ᵥ y t + S t *ᵥ (coefficient L (fun r => op (remat S R r)) t *ᵥ y t)) t at dv
    rw [ce, mulVec_mulVec, ← add_mulVec, mul_add, show S t * D = _ from (he t h).symm,
      remat, ← mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hu t h)), one_mul,
      show deriv S t + ((A + V t) * S t + (R t * S t - deriv S t)) =
        (A + V t + R t) * S t by simp only [add_mul]; abel, ← mulVec_mulVec] at dv
    exact dv
  · have c : Continuous (fun p : Mat n × Vec n => p.1 *ᵥ p.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    have h := (c.tendsto _).comp (ss.prodMk_nhds hy.2)
    have e : P *ᵥ (fun j => if j = k then 1 else 0) = P.col k := by
      simpa only [show (Pi.single k 1 : Vec n) = (fun j => if j = k then 1 else 0) by ext j; simp [Pi.single_apply]] using mulVec_single_one P k
    simpa only [Function.comp_def, mulVec_smul, e] using h

private lemma interval (a : ℝ) : SolutionInterval (Ici a) :=
  ⟨ordConnected_Ici, a, self_mem_Ici, a+1, (lt_add_one a).le, (lt_add_one a).ne⟩

private lemma extend {B : ℝ → Mat n} {P : Mat n} {L : Fin n → ℝ → ℂ}
    {a T : ℝ} {k : Fin n} {y : ℝ → Vec n}
    (hb : LocallyIntegrableOn (fun t => of.symm (B t)) (Ici a))
    (ht : a ≤ T) (hy : Leading B P L T T k y) :
    ∃ x, Leading B P L a T k x := by
  obtain ⟨x,hx,_⟩ := globalIVP (A := B) (b := fun _ => 0) (interval a) hb
    (locallyIntegrableOn_const _) T ht (y T)
  simp only [add_zero] at hx
  refine ⟨x,hx.1,hy.2.congr' ?_⟩
  have sub : Ici T ⊆ Ici a := Ici_subset_Ici.mpr ht
  have h : ACSolution univ (fun t v => B t *ᵥ v) (Ici T) x :=
    ⟨interval T,fun _ _ => trivial,fun u v huv => hx.1.2.2.1 u v (huv.trans sub),
      ae_mono (Measure.restrict_mono_set _ sub) hx.1.2.2.2⟩
  filter_upwards [eventually_ge_atTop T] with t ht'
  have p := propagate (A := B) (interval T) (hb.mono_set sub) (x := x) h (self_mem_Ici (a := T)) ht'
  have q := propagate (A := B) (interval T) (hb.mono_set sub) (x := y) hy.1 (self_mem_Ici (a := T)) ht'
  rw [p,q,hx.2.2]

private lemma basis {B : ℝ → Mat n} {P : Mat n} {L : Fin n → ℝ → ℂ}
    {a T : ℝ} {x : Fin n → ℝ → Vec n}
    (hb : LocallyIntegrableOn (fun t => of.symm (B t)) (Ici a))
    (hp : IsUnit P) (hx : ∀ k, Leading B P L a T k (x k)) :
    Fundamental (Ici a) B (columns x) := by
  let d := fun (t : ℝ) (k : Fin n) => Complex.exp (-(∫ u in T..t, L k u))
  have lim : Tendsto (fun t => columns x t * diagonal (d t)) atTop (𝓝 P) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simp only [mul_diagonal, mul_comm]
    exact tendsto_pi_nhds.mp (hx j).2 i
  have hd := (continuous_id.matrix_det.tendsto P).comp lim
  obtain ⟨s,hs,hn⟩ := ((eventually_ge_atTop a).and (hd.eventually_ne
    (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det P).mp hp)))).exists
  change (columns x s * diagonal (d s)).det ≠ 0 at hn
  rw [det_mul] at hn
  refine (basisIff (A := B) (interval a) hb (s := s) hs).mpr
    ⟨(isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hn)), ?_⟩
  intro t ht
  ext i j
  exact congrFun (propagate (A := B) (interval a) hb (x := x j) (hx j).1 hs ht) i

theorem slow_conditional (sep : D03_05.Spec.separatedColumn) : Spec.slow := by
  intro n A P μ hm he a V R hv hv0 hvd hr L hl hlv
  let B := fun t => A + V t + R t
  have hb : LocallyIntegrableOn (fun t => of.symm (B t)) (Ici a) := by
    have c : ContinuousOn (fun t => entries (A + V t)) (Ici a) :=
      entries.continuous.comp_continuousOn (continuousOn_const.add hv.continuousOn)
    have r : IntegrableOn (fun t => entries (R t)) (Ici a) := entries.integrable_comp hr
    exact (c.locallyIntegrableOn measurableSet_Ici).add r.locallyIntegrableOn
  obtain ⟨hp,F,G,C,_,_,_,_,h⟩ := exists_frame A P μ hm he
  obtain ⟨ss,gg,hh⟩ := h a V hv hv0
  let S := F ∘ V
  have distinct : ∀ᶠ t in atTop, ∀ i j, L i t = G (V t) j → i = j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    have lt := ((hl i).sub (tendsto_pi_nhds.mp gg j)).eventually_ne
      (sub_ne_zero.mpr (hm.ne hij))
    filter_upwards [lt] with t ht
    exact fun e => (ht (sub_eq_zero.mpr e)).elim
  have bound := ss.norm.eventually (gt_mem_nhds (lt_add_one ‖P‖))
  have tail : ∀ᶠ t in atTop, ContDiffAt ℝ 1 S t ∧ IsUnit (S t) ∧
      ‖(S t)⁻¹‖ ≤ C ∧ ‖S t‖ ≤ ‖P‖ + 1 ∧ ‖deriv S t‖ ≤ C * ‖deriv V t‖ ∧
      (A + V t) * S t = S t * diagonal (fun i => L i t) ∧
      ContinuousAt (G ∘ V) t ∧ (fun i => L i t) = G (V t) := by
    filter_upwards [hh,hlv,distinct,bound] with t h1 h2 h3 h4
    obtain ⟨sc,gc,su,si,eq,sd⟩ := h1
    refine ⟨sc,su,si,le_of_lt h4,sd,?_⟩
    have e : (fun i => L i t) = G (V t) := by
      funext i
      obtain ⟨j,hj⟩ := eigen su eq (h2 i)
      exact hj.trans (congrArg (G (V t)) (h3 i j hj).symm)
    exact ⟨by rw [e]; exact eq, gc.continuousAt, e⟩
  obtain ⟨t₀,h₀⟩ := eventually_atTop.1 tail
  have single : ∀ k, Test L k → ∀ᶠ T in atTop, ∃ x, Leading B P L a T k x := by
    rintro k ⟨b,c,J,hc0,hj⟩
    filter_upwards [eventually_ge_atTop a,eventually_ge_atTop b,eventually_ge_atTop t₀]
      with T ha ht ht₀
    have q (t) (h : t ∈ Ici T) := h₀ t (ht₀.trans h)
    have sc := fun t h => (q t h).1
    have su := fun t h => (q t h).2.1
    have ri := remainder sc su (fun t h => (q t h).2.2.1)
      (fun t h => (q t h).2.2.2.1) (fun t h => (q t h).2.2.2.2.1)
      (hvd.mono_set (Ici_subset_Ici.mpr ha)) (hr.mono_set (Ici_subset_Ici.mpr ha))
    have hc (j) : ContinuousOn (L j) (Ici T) := by
      have gc : ContinuousOn (G ∘ V) (Ici T) :=
        fun t h => (q t h).2.2.2.2.2.2.1.continuousWithinAt
      exact ((continuous_apply j).comp_continuousOn gc).congr
        (fun t h => congrFun (q t h).2.2.2.2.2.2.2 j)
    obtain ⟨y,hy⟩ := sep L _ T hc ri
      k c J hc0 (shift hc hj ht)
    exact extend hb ha (recover ss sc su (fun t h => (q t h).2.2.2.2.2.1) hy)
  refine ⟨single,fun tests => ?_⟩
  filter_upwards [eventually_all.mpr (fun k => single k (tests k))] with T hx
  choose x h using hx
  exact ⟨x,h,basis hb hp h⟩

end FourVolumes.EQ02.D03_06

theorem _root_.«FourVolumes».«EQ02».«D03_06».«drift» : _root_.«FourVolumes».«EQ02».«D03_06».«Spec».«drift» :=
  @_root_.«FourVolumes».«EQ02».«D03_06».«drift_conditional»
theorem _root_.«FourVolumes».«EQ02».«D03_06».«slow» : _root_.«FourVolumes».«EQ02».«D03_06».«Spec».«slow» :=
  @_root_.«FourVolumes».«EQ02».«D03_06».«slow_conditional» (@_root_.«FourVolumes».«EQ02».«D03_05».«separatedColumn»)
