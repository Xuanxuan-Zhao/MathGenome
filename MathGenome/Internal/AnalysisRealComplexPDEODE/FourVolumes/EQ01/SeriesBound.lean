import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SeriesBound
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.FirstRecurrence
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Majorants
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.ScalarGuard
import Mathlib.Analysis.Analytic.Uniqueness

noncomputable section
open Filter Topology MvPowerSeries FourVolumes.EQ01.Series.Spec
open FourVolumes.EQ01.GermTransfer FourVolumes.EQ01.Majorants.Spec
open FourVolumes.EQ01.FirstRecurrence FourVolumes.EQ01.Majorants
open scoped Classical NNReal ENNReal
namespace FourVolumes.EQ01.SeriesBound
open Spec
variable {I D : Type} [Fintype I] [Fintype D] {M R L : ℝ} {d N : ℕ}

lemma fixedTaylor {a b : (D → ℝ) → ℝ} (ha : AnalyticAt ℝ a 0)
    (hb : AnalyticAt ℝ b 0)
    (e : ∀ᶠ y in 𝓝 0, b y = M + R⁻¹ * (a y * b y)) :
    taylor 0 b = C M + C R⁻¹ * (taylor 0 a * taylor 0 b) := by
  have h : b =ᶠ[𝓝 0] (fun _ => M) + (fun _ => R⁻¹) * (a * b) := e
  refine (taylorCongr h).trans ?_
  rw [taylorAdd analyticAt_const (analyticAt_const.mul (ha.mul hb)),
    taylorMul analyticAt_const (ha.mul hb), taylorMul ha hb, taylorConst, taylorConst]

lemma geomFixed (hM : 0 < M) (hR : 0 < R) :
    geometric I M R = C M + C R⁻¹ * ((∑ i : I, X i) * geometric I M R) := by
  let a : (I → ℝ) → ℝ := ∑ i, fun y => y i
  have ea (y) : a y = ∑ i, y i := Finset.sum_apply _ _ _
  let b (y : I → ℝ) := M / (1 - a y / R)
  have hn : ∀ᶠ y : I → ℝ in 𝓝 0, ∑ i, ‖y i‖ < R := by
    have hc : Continuous (fun y : I → ℝ => ∑ i, ‖y i‖) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa))
  have hb : GermTransfer.Spec.Expands 0 b (geometric I M R) := by
    filter_upwards [hn] with y hy
    have hm : Majorized (geometric I M R) (geometric I M R) := fun α =>
      (Real.norm_of_nonneg (geometricNonneg hM hR α)).le
    refine ⟨Majorants.absolute M R hM hR _ hm y hy, ?_⟩
    simpa only [zero_add, b, ea] using Majorants.value M R hM hR y hy
  obtain ⟨ab, eb⟩ := ofExpansion hb
  obtain ⟨aa, et⟩ := taylorSum (x := (0 : I → ℝ)) Finset.univ (fun i y => y i)
    (fun i => (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).analyticAt _)
  simp_rw [taylorProj] at et
  rw [eb, ← et]
  apply fixedTaylor aa ab
  filter_upwards [hn] with y hy
  have h : a y < R := by rw [ea]; exact (le_abs_self _).trans_lt ((norm_sum_le _ _).trans_lt hy)
  have hn' := (sub_pos.mpr ((div_lt_one hR).mpr h)).ne'
  change b y = M + R⁻¹ * (a y * b y)
  unfold b
  field_simp
  ring

/-- Substitute the absolute input series, whose constants vanish, into the
geometric series. Its fixed point identity only uses strictly smaller
indices of the unknown. The corresponding identity for T may contain
nonzero input constants, since all its coefficients are nonnegative. -/
lemma substBound {K : Type} [RCLike K] {f : Scalar I K} {g : I → Scalar D K} {B : I → Scalar D ℝ} {T : Scalar D ℝ}
    (hM : 0 < M) (hR : 0 < R) (hf : Majorized f (geometric I M R))
    (hz : ZeroConstants g) (ht : T = C M + C R⁻¹ * ((∑ i, B i) * T))
    (hn : ∀ α, 0 ≤ coeff α T) (α : D →₀ ℕ) (hg : ∀ i, Below α (g i) (B i)) :
    ‖coeff α (compose f g)‖ ≤ coeff α T := by
  let A : I → Scalar D ℝ := fun i β => ‖coeff β (g i)‖
  have az : ZeroConstants A := by
    intro i
    rw [← coeff_zero_eq_constantCoeff, coeff_apply]
    simp [A, hz i]
  have ha := hasSubst_of_constantCoeff_zero az
  let U := compose (geometric I M R) A
  have hu : U = C M + C R⁻¹ * ((∑ i, A i) * U) := by
    have e := congrArg (subst A) (geomFixed (I := I) hM hR)
    rw [subst_add ha, subst_C, subst_mul ha, subst_C, subst_mul ha] at e
    have es : subst A (∑ i : I, X i : Scalar I ℝ) = ∑ i, A i := by
      rw [← substAlgHom_apply ha, map_sum]
      simp_rw [substAlgHom_X ha]
    rw [es] at e
    exact e
  refine (Majorants.formal α f g _ A hf (fun _ _ _ => le_rfl) hz az α le_rfl).trans ?_
  change coeff α U ≤ coeff α T
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    have e := congrArg (coeff α) hu
    have e' := congrArg (coeff α) ht
    rw [e,e',map_add,map_add,coeff_C_mul,coeff_C_mul,coeff_mul,coeff_mul]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    apply Finset.sum_le_sum
    intro p hp
    have he := Finset.mem_antidiagonal.mp hp
    rw [map_sum,map_sum]
    have hb := le_self_add.trans he.le
    have hs : (∑ i, coeff p.1 (A i)) ≤ ∑ i, coeff p.1 (B i) :=
      Finset.sum_le_sum fun i _ => hg i _ hb
    have hs0 : 0 ≤ ∑ i, coeff p.1 (A i) := Finset.sum_nonneg fun i _ => norm_nonneg (coeff p.1 (g i))
    by_cases ep : p.1 = 0
    · have ze : (∑ i, coeff p.1 (A i)) = 0 := by simp [ep,az]
      rw [ze, zero_mul]
      exact mul_nonneg (hs0.trans hs) (hn _)
    have lt : p.2 < α := by
      refine lt_of_le_of_ne (le_add_self.trans he.le) ?_
      intro eq
      exact ep (add_right_cancel (he.trans (eq.symm.trans (zero_add _).symm)))
    exact mul_le_mul_of_nonneg_left (ih _ lt (fun i β h => hg i β (h.trans lt.le))) hs0
      |>.trans (mul_le_mul_of_nonneg_right hs (hn _))

abbrev Coord (d : ℕ) := Option (Fin d)
def wt (L : ℝ) (j : Coord d) := j.elim L (fun _ => (1 : ℝ))
def lin (d : ℕ) (L : ℝ) : (Coord d → ℝ) →L[ℝ] ℝ :=
  ∑ j, wt L j • ContinuousLinearMap.proj j

lemma lin_apply (y : Coord d → ℝ) : lin d L y = phase L y := by
  simp [lin, Fintype.sum_option, wt, phase]


variable {w : ℝ → ℝ}
lemma anLin (hw : AnalyticAt ℝ w 0) : AnalyticAt ℝ (w ∘ lin d L) 0 :=
  (show AnalyticAt ℝ w (lin d L 0) by simpa).comp ((lin d L).analyticAt _)

lemma dlin (hw : AnalyticAt ℝ w 0) (i : Coord d) :
    diff i (taylor 0 (w ∘ lin d L)) = C (wt L i) * taylor 0 (deriv w ∘ lin d L) := by
  have e : partialAt i (w ∘ lin d L) =ᶠ[𝓝 0]
      (fun _ => wt L i) * (deriv w ∘ lin d L) := by
    have ht : Tendsto (lin d L) (𝓝 0) (𝓝 0) := by
      simpa using ((lin d L).continuous.tendsto 0)
    filter_upwards [ht.eventually hw.eventually_analyticAt] with y hy
    rw [partialAt, (hy.differentiableAt.hasDerivAt.comp_hasFDerivAt y
      (lin d L).hasFDerivAt).fderiv, _root_.smul_apply ]
    cases i <;> simp [lin, Pi.single_apply, mul_comm]
  rw [← taylorDiff (anLin hw), taylorCongr e, taylorMul analyticAt_const (anLin hw.deriv),
    taylorConst]

lemma posLin (hl : 1 ≤ L) (hw : AnalyticAt ℝ w 0)
    (hp : ∀ n, 0 ≤ iteratedDeriv n w 0) (α : Coord d →₀ ℕ) :
    0 ≤ coeff α (taylor 0 (w ∘ lin d L)) := by
  induction α using coeffInduction generalizing w with
  | hz =>
    rw [coeff_zero_eq_constantCoeff, coeffTaylorZero, Function.comp_apply, map_zero]
    simpa using hp 0
  | hs α i ih =>
    have h := ih hw.deriv (fun n => by rw [← iteratedDeriv_succ']; exact hp _)
    have hw' : 0 ≤ wt L i := by
      cases i <;> simp [wt]
      linarith
    have he := congrArg (coeff α) (dlin (L := L) hw i)
    rw [diff, coeff_pderiv, coeff_C_mul] at he
    exact nonneg_of_mul_nonneg_left (he.symm ▸ mul_nonneg hw' h : 0 ≤
      coeff (α + Finsupp.single i 1) (taylor 0 (w ∘ lin d L)) * ((α i : ℝ) + 1)) (by positivity)

def barriers (N d : ℕ) (L : ℝ) (w : ℝ → ℝ) : Args d N → (Coord d → ℝ) → ℝ :=
  Sum.elim (fun j y => wt L j * y j)
    (Sum.elim (fun _ => w ∘ lin d L) (fun _ => deriv w ∘ lin d L))

lemma barAnalytic (hw : AnalyticAt ℝ w 0) (j : Args d N) :
    AnalyticAt ℝ (barriers N d L w j) 0 := by
  rcases j with j | i | p
  · exact analyticAt_const.fun_mul
      ((ContinuousLinearMap.proj j : (Coord d → ℝ) →L[ℝ] ℝ).analyticAt _)
  · exact anLin hw
  · exact anLin hw.deriv

lemma barSum (y : Coord d → ℝ) :
    (∑ j, barriers N d L w j y) =
    lin d L y + N * w (lin d L y) + N * (d : ℝ) * deriv w (lin d L y) := by
  simp [barriers, Fintype.sum_sum_type, lin]
  ring

def B (N d : ℕ) (L : ℝ) (w : ℝ → ℝ) (j : Args d N) := taylor 0 (barriers N d L w j)

lemma guardFixed (hw : AnalyticAt ℝ w 0)
    (he : ∀ᶠ s in 𝓝 (0 : ℝ),
        0 < 1 - (s + N * w s + N * (d : ℝ) * deriv w s) / R ∧
        L * deriv w s = M / (1 - (s + N * w s + N * (d : ℝ) * deriv w s) / R)) :
    let T := diff none (taylor 0 (w ∘ lin d L))
    T = C M + C R⁻¹ * ((∑ j, B N d L w j) * T) := by
  let b := (fun _ : Coord d → ℝ => L) * (deriv w ∘ lin d L)
  have ab : AnalyticAt ℝ b 0 := analyticAt_const.mul (anLin hw.deriv)
  have et : diff none (taylor 0 (w ∘ lin d L)) = taylor 0 b := by
    rw [dlin hw, taylorMul analyticAt_const (anLin hw.deriv), taylorConst]
    rfl
  obtain ⟨aa,ea⟩ := taylorSum Finset.univ (barriers N d L w) (barAnalytic hw)
  dsimp only [B]
  rw [et, ← ea]
  apply fixedTaylor aa ab
  have ht : Tendsto (lin d L) (𝓝 0) (𝓝 0) := by simpa using ((lin d L).continuous.tendsto 0)
  filter_upwards [ht.eventually he] with y hy
  rw [Finset.sum_apply, barSum]
  have eq := (eq_div_iff hy.1.ne').mp hy.2
  simp only [b, Pi.mul_apply, Function.comp_apply]
  rw [← eq]
  ring

variable {K : Type} [RCLike K]

lemma inputBound (hl : 1 ≤ L) (hw : AnalyticAt ℝ w 0) {v : Family d N K} {k : ℕ}
    (h : ∀ i, Through none k (v i) (taylor 0 (w ∘ lin d L))) (j : Args d N) :
    Through none k (inputs v j) (B N d L w j) := by
  rcases j with j | i | ⟨i,j⟩
  · intro α _
    change ‖coeff α (X j : Scalar _ K)‖ ≤ coeff α (taylor 0
      ((fun _ => wt L j) * (fun y : Coord d → ℝ => y j)))
    have aj : AnalyticAt ℝ (fun y : Coord d → ℝ => y j) 0 :=
      (ContinuousLinearMap.proj j : (Coord d → ℝ) →L[ℝ] ℝ).analyticAt _
    rw [taylorMul analyticAt_const aj, taylorConst, taylorProj, coeff_C_mul, coeff_X, coeff_X]
    have hwj : 1 ≤ wt L j := by cases j <;> simp [wt,hl]
    split <;> simp [hwj]
  · exact h i
  · have hs := spatialThrough (i := some j) (by simp) (h i)
    rw [dlin hw, show wt L (some j) = 1 from rfl, map_one, one_mul] at hs
    exact hs

lemma dominate (hM : 0 < M) (hR : 0 < R) (hl : 1 ≤ L) (hw : AnalyticAt ℝ w 0)
    (hp : ∀ n, 0 ≤ iteratedDeriv n w 0)
    (ht : let T := diff none (taylor 0 (w ∘ lin d L))
          T = C M + C R⁻¹ * ((∑ j, B N d L w j) * T))
    {G : FirstRhs d N K} (hg : ∀ i, Majorized (vectorTaylor 0 G i) (geometric _ M R))
    {v : Family d N K} (hv : FirstFormal 0 G 0 v) (i : Fin N) :
    Majorized (v i) (taylor 0 (w ∘ lin d L)) := by
  have ev := (formalIff G v).mp hv
  have hz : TraceZero v := ev ▸ stepZero G v
  let W := taylor 0 (w ∘ lin d L)
  have hn (α) : 0 ≤ coeff α (diff none W) := by
    rw [diff, coeff_pderiv]
    exact mul_nonneg (posLin hl hw hp _) (by positivity)
  have aux (k : ℕ) : ∀ i, Through none k (v i) W := by
    induction k with
    | zero =>
      intro j α h
      rw [hz j α (by omega), norm_zero]
      exact posLin hl hw hp _
    | succ k ih =>
      intro j α h
      by_cases e : α none = 0
      · exact ih j α (by omega)
      obtain ⟨β,rfl⟩ := predIndex α e
      have hk : β none ≤ k := by simpa using h
      have hb := substBound hM hR (hg j) (inputsZero hz) ht hn β
        (fun l => (through_iff ..).mp (inputBound hl hw ih l) β hk)
      have ed : diff none (v j) = compose (vectorTaylor 0 G j) (inputs v) :=
        (congrArg (diff none) (congrFun ev j).symm).trans (primDiff _)
      rw [← ed, diff, diff, coeff_pderiv, coeff_pderiv, norm_mul,
        ← Nat.cast_succ, RCLike.norm_natCast, Nat.cast_succ] at hb
      exact le_of_mul_le_mul_right hb (by positivity)
  exact fun α => aux _ i α le_rfl

variable {r t : ℝ} {a : Scalar D K}

def Good (a : Scalar D K) (r : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t < r → Summable (fun α => ‖coeff α a‖ * t ^ α.degree)

def valAt (a : Scalar D K) (y : D → K) := ∑' α, term (coeff α a) α y

omit [Fintype D] in
lemma goodMono {a : Scalar D ℝ} {b : Scalar D K} (h : Good a r) (hb : Majorized b a) : Good b r := by
  intro t ht hr
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (h t ht hr)
  intro α
  exact mul_le_mul_of_nonneg_right ((hb α).trans (le_abs_self _)) (by positivity)

omit [Fintype D] in
lemma goodDiff (h : Good a r) (i : D) : Good (diff i a) r := by
  intro t ht hr
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  have sp := ht.trans hs
  have hq : ‖t / s‖ < 1 := by rw [Real.norm_of_nonneg (by positivity),div_lt_one sp]; exact hs
  have hsumm := (summable_pow_mul_geometric_of_norm_lt_one 1 hq).add
    (hasSum_geometric_of_norm_lt_one hq).summable
  obtain ⟨C,hC⟩ := hsumm.tendsto_atTop_zero.bddAbove_range
  have hc (n : ℕ) : ((n : ℝ) + 1) * (t / s) ^ n ≤ C := by
    simpa [add_mul] using hC (Set.mem_range_self n)
  have hi : Function.Injective (fun α : D →₀ ℕ => α + Finsupp.single i 1) :=
    fun _ _ e => add_right_cancel e
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (((h s sp hsr).comp_injective hi).mul_right (C / s))
  intro α
  have he : ((α i : ℝ) + 1) * t ^ α.degree ≤ s ^ α.degree * C := by
    have hn : (α i : ℝ) ≤ α.degree := by exact_mod_cast Finsupp.le_degree i α
    have h1 := (mul_le_mul_of_nonneg_right (add_le_add_left hn (1:ℝ))
      (show 0 ≤ (t/s)^α.degree by positivity)).trans (hc α.degree)
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm C] at h1
    exact h1
  simp only [Function.comp_apply, diff, coeff_pderiv, norm_mul,
    map_add, Finsupp.degree_single,
    pow_succ]
  rw [← Nat.cast_succ, RCLike.norm_natCast, Nat.cast_succ, mul_assoc]
  apply (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans
  exact le_of_eq (by field_simp)

lemma normTerm (a : Scalar D K) (α : D →₀ ℕ) (ht : 0 < t) :
    ‖term (coeff α a) α (fun _ => (t : K))‖ = ‖coeff α a‖ * t ^ α.degree := by
  simp [term, norm_mul, norm_pow, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum, abs_of_pos ht]

lemma goodOfAnalytic {f : (D → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ r, 0 < r ∧ Good (taylor 0 f) r := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (analyticExpands hf)
  refine ⟨r,hr,fun t ht ht' => ?_⟩
  have hy : (fun _ : D => t) ∈ Metric.ball (0 : D → ℝ) r := by
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hr]
    intro i
    simpa [abs_of_pos ht]
  exact (h hy).1.congr fun α => normTerm _ α ht

lemma goodSums (h : Good a r) {y : D → K} (hy : y ∈ Metric.ball 0 r) :
    Sums a y (valAt a y) := by
  rw [Metric.mem_ball,dist_zero_right] at hy
  obtain ⟨t,ht,hr⟩ := exists_between hy
  have hp := (norm_nonneg _).trans_lt ht
  have hs : Summable (fun α => ‖term (coeff α a) α y‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (h t hp hr)
    intro α
    rw [term, norm_mul, norm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_) (norm_nonneg _)
    intro i _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm y i).trans ht.le) _
  exact ⟨hs, hs.of_norm.hasSum⟩

lemma goodAnalytic (h : Good a r) : AnalyticOnNhd K (valAt a) (Metric.ball 0 r) := by
  intro y hy
  rw [Metric.mem_ball,dist_zero_right] at hy
  obtain ⟨s,hs,hr⟩ := exists_between hy
  have sp := (norm_nonneg _).trans_lt hs
  let t : ℝ≥0 := ⟨s,sp.le⟩
  have hp : HasFPowerSeriesOnBall (valAt a) (series a) 0 t := by
    refine ⟨radiusBound a t ?_, ENNReal.coe_pos.mpr sp, ?_⟩
    · refine (h s sp hr).congr fun α => ?_
      simpa [t] using! (normTerm a α sp).symm
    intro z hz
    rw [Metric.eball_coe] at hz
    have hu : HasSum (fun α => term (coeff α a) α z) (valAt a z) :=
      (goodSums h (Metric.ball_subset_ball hr.le hz)).2
    rw [zero_add]
    refine ((byDegree hu.summable).mp hu).congr_fun ?_
    intro n
    simpa only [Finset.sum_apply] using (congrFun (seriesDiag a n) z)
  apply hp.analyticOnNhd
  rw [Metric.eball_coe,Metric.mem_ball,dist_zero_right]
  exact hs

lemma goodTaylor (hr : 0 < r) (h : Good a r) : taylor 0 (valAt a) = a := by
  refine (ofExpansion (x := 0) (f := valAt a) (a := a) ?_).2.symm
  filter_upwards [Metric.ball_mem_nhds (0 : D → K) hr] with y hy
  simpa only [zero_add] using! goodSums h hy

lemma germEq {f g : (D → K) → K} (hf : AnalyticAt K f 0) (hg : AnalyticAt K g 0)
    (e : taylor 0 f = taylor 0 g) : f =ᶠ[𝓝 0] g := by
  have h := analyticExpands hf
  rw [e] at h
  filter_upwards [h, analyticExpands hg] with z hz gz
  simpa using hz.2.unique gz.2

lemma ballEq {f g : (D → K) → K} (hr : 0 < r)
    (hf : AnalyticOnNhd K f (Metric.ball 0 r)) (hg : AnalyticOnNhd K g (Metric.ball 0 r))
    (e : taylor 0 f = taylor 0 g) : Set.EqOn f g (Metric.ball 0 r) :=
  have h0 := Metric.mem_ball_self (x := (0 : D → K)) hr
  hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_ball _ _).isPreconnected h0
    (germEq (hf _ h0) (hg _ h0) e)

lemma allDerivs (hr : 0 < r) (h : Good a r) (l : List D) {y : D → K}
    (hy : y ∈ Metric.ball 0 r) :
    Sums (l.foldr diff a) y (l.foldr partialAt (valAt a) y) := by
  have ha : Good (l.foldr diff a) r := by
    induction l with
    | nil => exact h
    | cons i l ih => exact goodDiff ih i
  have he : taylor 0 (l.foldr partialAt (valAt a)) = l.foldr diff a := by
    clear ha
    induction l with
    | nil => exact goodTaylor hr h
    | cons i l ih =>
      rw [List.foldr_cons, List.foldr_cons, taylorDiff
        (analyticFold (goodAnalytic h _ (Metric.mem_ball_self hr)) l), ih]
  rw [ballEq hr (fun z hz => analyticFold (goodAnalytic h z hz) l) (goodAnalytic ha)
    (he.trans (goodTaylor hr ha).symm) hy]
  exact goodSums ha hy

/-- Subtract the constant term of the analytic envelope to obtain a
uniform bound tending to zero for inputs with zero constant term. -/
lemma smallBound {b : (D → ℝ) → ℝ} (hb : AnalyticAt ℝ b 0) (ht : 0 < t) :
    ∀ᶠ y : D → K in 𝓝 0, ∀ a : Scalar D K, constantCoeff a = 0 →
      Majorized a (taylor 0 b) → ‖valAt a y‖ < t := by
  let z (y : D → K) := fun i => ‖y i‖
  have hz : Tendsto z (𝓝 0) (𝓝 0) := by
    have hc : Continuous z := by unfold z; fun_prop
    simpa [z] using! hc.tendsto 0
  have hc : ∀ᶠ y in 𝓝 0, b (z y) - b 0 < t :=
    ((hb.continuousAt.tendsto.comp hz).sub_const (b 0)).eventually
      (gt_mem_nhds (by simpa))
  let A := taylor 0 b
  filter_upwards [hc,hz.eventually (analyticExpands hb)] with y hy hs a ha h
  have hu : HasSum (fun α => term (coeff α A) α (z y)) (b (z y)) := by
    simpa only [zero_add] using! hs.2
  have hv : HasSum (fun α => term (coeff α A) α 0) (b 0) := by
    simpa only [zero_add] using! (analyticExpands hb).self_of_nhds.2
  have hd := hu.sub hv
  have he (α : D →₀ ℕ) : ‖term (coeff α a) α y‖ ≤
      term (coeff α A) α (z y) - term (coeff α A) α 0 := by
    by_cases hα : α = 0
    · simp [hα,term,ha]
    have he : ∃ i, α i ≠ 0 := by
      by_contra! h0
      exact hα (by ext i; exact h0 i)
    obtain ⟨i,hi⟩ := he
    have ep : (∏ j, (0 : D → ℝ) j ^ α j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
    rw [term,term,term, ep, mul_zero, sub_zero,norm_mul,norm_prod]
    simp only [norm_pow,z]
    exact mul_le_mul_of_nonneg_right (h α) (Finset.prod_nonneg fun _ _ => by positivity)
  have hs' := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he hd.summable
  exact lt_of_le_of_lt ((norm_tsum_le_tsum_norm hs').trans
    ((hs'.tsum_le_tsum he hd.summable).trans hd.tsum_eq.le)) hy

lemma geomGood (I : Type) [Fintype I] (hM : 0 < M) (hR : 0 < R) :
    ∃ t, 0 < t ∧ Good (geometric I M R) t := by
  have hc : Continuous (fun s : ℝ => ∑ _i : I, ‖s‖) := by fun_prop
  obtain ⟨t,ht,h⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt (x := 0) |>.eventually (gt_mem_nhds (show (∑ _i : I, ‖(0:ℝ)‖) < R by simpa)))
  refine ⟨t,ht,fun s hs hst => ?_⟩
  have hm : Majorized (geometric I M R) (geometric I M R) := fun α =>
    (Real.norm_of_nonneg (geometricNonneg hM hR α)).le
  exact (Majorants.absolute M R hM hR _ hm (fun _ => s)
    (h (show s ∈ Metric.ball 0 t by simpa [Metric.mem_ball,abs_of_pos hs]))).congr
      (fun α => normTerm _ α hs)

variable {v : Family d N K}
def sol (v : Family d N K) (y : Coord d → K) (i : Fin N) := valAt (v i) y

lemma jetAna (hv : ∀ i, Good (v i) r) {y} (hy : y ∈ Metric.ball 0 r) :
    AnalyticAt K (jet (sol v)) y := by
  apply AnalyticAt.pi (f := fun j z => jet (sol v) z j)
  rintro (j | i | ⟨i,j⟩)
  · exact (ContinuousLinearMap.proj j : (Coord d → K) →L[K] K).analyticAt _
  · exact goodAnalytic (hv i) _ hy
  · exact analyticPartial (goodAnalytic (hv i) _ hy) (some j)

lemma jetTaylor (hr : 0 < r) (hv : ∀ i, Good (v i) r) (j : Args d N) :
    taylor 0 (fun y => jet (sol v) y j) = inputs v j := by
  rcases j with j | i | ⟨i,j⟩
  · exact taylorProj j
  · exact goodTaylor hr (hv i)
  · change taylor 0 (partialAt (some j) (valAt (v i))) = diff (some j) (v i)
    rw [taylorDiff (goodAnalytic (hv i) _ (Metric.mem_ball_self hr)), goodTaylor hr (hv i)]

lemma jetZero (hr : 0 < r) (hv : ∀ i, Good (v i) r) (hz : TraceZero v) :
    jet (sol v) 0 = 0 := by
  funext j
  simpa only [← jetTaylor hr hv j, coeffTaylorZero] using! inputsZero hz j

lemma jetValue (hr : 0 < r) (hv : ∀ i, Good (v i) r) (j : Args d N) {y}
    (hy : y ∈ Metric.ball 0 r) : jet (sol v) y j = valAt (inputs v j) y := by
  have h : AnalyticOnNhd K (fun z => jet (sol v) z j) (Metric.ball 0 r) :=
    fun _ hz => ((ContinuousLinearMap.proj j : (Args d N → K) →L[K] K).analyticAt _).comp
      (jetAna hv hz)
  have ha : Good (inputs v j) r := by
    rcases j with j | i | ⟨i,j⟩
    · intro t ht _
      apply summable_of_ne_finset_zero (s := {Finsupp.single j 1})
      intro α hn
      simp only [Finset.mem_singleton] at hn
      simp [inputs, coeff_X, hn]
    · exact hv i
    · exact goodDiff (hv i) _
  exact ballEq hr h (goodAnalytic ha) ((jetTaylor hr hv j).trans (goodTaylor hr ha).symm) hy

lemma traceValue (hz : TraceZero v) {y : Coord d → K} (hy : y none = 0) :
    sol v y = 0 := by
  funext i
  refine (tsum_congr (g := fun _ => (0:K)) ?_).trans (by simp)
  intro α
  by_cases ha : α none = 0
  · simp [term,hz i α ha]
  have e : (∏ j, y j ^ α j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ none) (by rw [hy,zero_pow ha])
  simp [term,e]

lemma rhsEq (hr : 0 < r) (hv : ∀ i, Good (v i) r) (hz : TraceZero v)
    {G : FirstRhs d N K} (ev : step G v = v) (i : Fin N)
    {f : (Args d N → K) → K} (hf : AnalyticAt K f 0)
    (ef : taylor 0 f = vectorTaylor 0 G i) :
    taylor 0 (partialAt none (valAt (v i))) = taylor 0 (f ∘ jet (sol v)) := by
  have ej := jetZero hr hv hz
  have ha : AnalyticAt K f (jet (sol v) 0) := by rwa [ej]
  have ei : (fun j => taylor 0 (inc 0 (jet (sol v)) j)) = inputs v := by
    funext j
    unfold inc
    simp only [ej, Pi.zero_apply,sub_zero]
    exact jetTaylor hr hv j
  rw [taylorSubst (jetAna hv (Metric.mem_ball_self hr)) ha, ei, ej, ef,
    taylorDiff (goodAnalytic (hv i) _ (Metric.mem_ball_self hr)), goodTaylor hr (hv i)]
  exact (congrArg (diff none) (congrFun ev i).symm).trans (primDiff _)

lemma solved (hr : 0 < r) (hv : ∀ i, Good (v i) r) (hz : TraceZero v)
    {G : FirstRhs d N K} (ev : step G v = v) (hg : AnalyticAt K G 0) :
    FirstSolution 0 G 0 (sol v) := by
  have h0 := Metric.mem_ball_self (x := (0 : Coord d → K)) hr
  have hj := jetAna hv h0
  have e : (fun i : Coord d => i.elim 0 (0 : Fin d → K)) = 0 := by
    funext i
    cases i <;> rfl
  unfold FirstSolution
  dsimp only
  rw [e]
  refine ⟨AnalyticAt.pi (fun i => goodAnalytic (hv i) _ h0),
    Eventually.of_forall (fun _ => traceValue hz rfl), ?_⟩
  apply eventually_all.mpr
  intro i
  have af : AnalyticAt K (fun y => G y i) 0 :=
    ((ContinuousLinearMap.proj i : (Fin N → K) →L[K] K).analyticAt _).comp hg
  have af' : AnalyticAt K (fun y => G y i) (jet (sol v) 0) := by rwa [jetZero hr hv hz]
  have he := germEq (analyticPartial (goodAnalytic (hv i) _ h0) none)
    (af'.comp hj) (rhsEq hr hv hz ev i af rfl)
  filter_upwards [he] with y hy
  have ey : (fun j : Coord d => j.elim (y none) (fun k => y (some k))) = y := by
    funext j
    cases j <;> rfl
  rw [arguments, ey]
  exact hy

lemma rhsSums (hr : 0 < r) (hv : ∀ i, Good (v i) r) (hz : TraceZero v)
    {G : FirstRhs d N K} (ev : step G v = v) (i : Fin N)
    (ht : 0 < t) (hf : Good (vectorTaylor 0 G i) t)
    (hj : Set.MapsTo (jet (sol v)) (Metric.ball 0 r) (Metric.ball 0 t))
    {y} (hy : y ∈ Metric.ball 0 r) :
    Sums (vectorTaylor 0 G i) (jet (sol v) y) (partialAt none (valAt (v i)) y) := by
  have ha : AnalyticOnNhd K (partialAt none (valAt (v i))) (Metric.ball 0 r) :=
    fun _ h => analyticPartial (goodAnalytic (hv i) _ h) _
  have hb := (goodAnalytic hf).comp (fun _ h => jetAna hv h) hj
  have he := rhsEq hr hv hz ev i (goodAnalytic hf _ (Metric.mem_ball_self ht)) (goodTaylor ht hf)
  rw [ballEq hr ha hb he hy]
  exact goodSums hf (hj hy)

theorem bound_over (K : Type) [RCLike K] : Spec.boundOver K := by
  intro M R N d hM hR
  obtain ⟨L,w,hl,hw0,hw,hp,hgap,he⟩ := ScalarGuard.exists_guard M R N d hM hR
  have hn (n : ℕ) : 0 ≤ iteratedDeriv n w 0 :=
    by simpa using (le_div_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mp (hp n)
  obtain ⟨s,hs,hW⟩ := goodOfAnalytic (anLin (L := L) (d := d) hw)
  obtain ⟨t,ht,hF⟩ := geomGood (Args d N) hM hR
  have hsmall := eventually_all.mpr (fun j : Args d N =>
    smallBound (K := K) (barAnalytic (L := L) hw j) ht)
  obtain ⟨q,hq,hb⟩ := Metric.mem_nhds_iff.mp hsmall
  let r := min s q
  have hr : 0 < r := lt_min hs hq
  refine ⟨L,w,r,hl,hw0,hw,hp,hgap,he,hr,?_⟩
  intro G ag hg v hv
  have hdom := dominate hM hR hl hw hn (guardFixed hw he) hg hv
  have ev := (formalIff G v).mp hv
  have hz : TraceZero v := ev ▸ stepZero G v
  have hv' (i) : Good (v i) r := by
    intro u hu hur
    exact goodMono hW (hdom i) u hu (hur.trans_le (min_le_left _ _))
  have hj : Set.MapsTo (jet (sol v)) (Metric.ball 0 r) (Metric.ball 0 t) := by
    intro y hy
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff ht]
    intro j
    rw [jetValue hr hv' j hy]
    exact hb (Metric.ball_subset_ball (min_le_right s q) hy) j _ (inputsZero hz j) fun α =>
      inputBound hl hw (k := α none) (fun i β _ => hdom i β) j α le_rfl
  refine ⟨?_, sol v, solved hr hv' hz ev ag, funext (fun i => goodTaylor hr (hv' i)),
    fun y hy => AnalyticAt.pi (fun i => goodAnalytic (hv' i) y hy), ?_⟩
  · rw [show phase (d := d) L = lin d L from funext fun y => (lin_apply y).symm]
    exact hdom
  intro y hy
  refine ⟨traceValue hz, fun i => ⟨rhsSums hr hv' hz ev i ht (goodMono hF (hg i)) hj hy, ?_⟩⟩
  intro α
  exact allDerivs hr (hv' i) α.toMultiset.toList hy

theorem bound : Spec.boundType := bound_over ℝ

theorem complexBound : Spec.complexBoundType := bound_over ℂ

end FourVolumes.EQ01.SeriesBound
