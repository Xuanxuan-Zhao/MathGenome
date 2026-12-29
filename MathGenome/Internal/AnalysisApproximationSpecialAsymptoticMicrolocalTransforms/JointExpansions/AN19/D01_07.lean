import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D01_07
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D01_06
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace JointExpansions.AN19.Flat.Green.Perturb
open Trace Trace.System
open private graph_ext scaleGraph from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D01_06
variable {n : ℕ}
set_option maxHeartbeats 1000000

private lemma multiplier {a : E (n+1) → ℂ} {r : ℝ}
    (ha : AEStronglyMeasurable a (volumeX n)) (hb : ∀ᵐ x ∂volumeX n, ‖a x‖ ≤ r) :
    ∃ M : L2 n →L[ℂ] L2 n, (∀ f, ⇑(M f) =ᵐ[volumeX n] fun x => a x * f x) ∧
      ∀ f, ‖M f‖ ≤ r * ‖f‖ := by
  have bd (f : L2 n) : ∀ᵐ x ∂volumeX n, ‖a x * f x‖ ≤ r * ‖f x‖ := by
    filter_upwards [hb] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  let m (f : L2 n) := (Lp.memLp f).of_le_mul (ha.mul (Lp.aestronglyMeasurable f)) (bd f)
  let A (f : L2 n) := (m f).toLp (fun x => a x * f x)
  have e (f : L2 n) : ⇑(A f) =ᵐ[volumeX n] fun x => a x * f x := (m f).coeFn_toLp
  have b (f : L2 n) : ‖A f‖ ≤ r * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [e f,bd f] with x hx h
    rw [hx]; exact h
  let B : L2 n →ₗ[ℂ] L2 n := {
    toFun := A
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [e (f+g),e f,e g,Lp.coeFn_add f g,Lp.coeFn_add (A f) (A g)]
        with x h hf hg h₁ h₂
      simp only [h,h₁,h₂,Pi.add_apply,hf,hg,mul_add]
    map_smul' := by
      intro c f
      change A (c • f) = c • A f
      apply Lp.ext
      filter_upwards [e (c • f),e f,Lp.coeFn_smul c f,Lp.coeFn_smul c (A f)]
        with x h hf h₁ h₂
      simp only [h,h₁,h₂,Pi.smul_apply,hf,smul_eq_mul,mul_left_comm] }
  exact ⟨B.mkContinuous r b,e,b⟩

private lemma partial_bound (u : H2 n) (i : Index n) : ‖partialAt u i‖ ≤ h2Norm u := by
  refine le_of_sq_le_sq ?_ (show 0 ≤ h2Norm u from Real.sqrt_nonneg _)
  rw [h2Norm,Real.sq_sqrt (by positivity),h1Norm,Real.sq_sqrt (by positivity)]
  rcases i with _ | (j|⟨⟨j,k⟩,_⟩)
  · exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact le_trans (Finset.single_le_sum (f := fun l => ‖u.val.1.val.2 l‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) (le_add_of_nonneg_left (sq_nonneg _))
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact le_trans (Finset.single_le_sum (f := fun l => ‖u.val.2 j l‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
      (Finset.single_le_sum (f := fun l => ∑ s, ‖u.val.2 l s‖^2)
        (fun _ _ => by positivity) (Finset.mem_univ j))

private lemma elliptic {a : Index n → E (n+1) → ℂ} {r : Index n → ℝ} {ε : ℝ}
    (hb : ∀ i, ∀ᵐ x ∂volumeX n, ‖a i x‖ ≤ r i) (hr : ∑ i, r i < ε)
    (hs : ∀ i, ContDiffOn ℝ ∞ (a i) (X n)) (x) (hx : x ∈ X n) (ξ : E (n+1)) :
    (1 - ε) * ‖ξ‖^2 ≤ ‖ξ‖^2 - ∑ i, (a i x).re * quadratic ξ i := by
  rw [sub_mul,one_mul]
  apply sub_le_sub_left
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr.le (sq_nonneg _))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have he : (fun y => min ‖a i y‖ (r i)) =ᵐ[volumeX n] fun y => ‖a i y‖ :=
    (hb i).mono fun _ hy => min_eq_left hy
  have ho : IsOpen (X n) := isOpen_lt continuous_const (by fun_prop)
  have h := (hs i).continuousOn.norm
  have hi : ‖a i x‖ ≤ r i := min_eq_left_iff.mp
    (Measure.eqOn_open_of_ae_eq (μ := volume) he ho (h.inf (continuousOn_const (c := r i))) h hx)
  have hq : |quadratic ξ i| ≤ ‖ξ‖^2 := by
    rcases i with _ | (j|p)
    · simp [quadratic]
    · simp [quadratic]
    · rw [quadratic,abs_mul,sq]
      exact mul_le_mul (PiLp.norm_apply_le ξ _) (PiLp.norm_apply_le ξ _)
        (abs_nonneg _) (norm_nonneg _)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul ((Complex.abs_re_le_norm _).trans hi) hq (abs_nonneg _)
    ((norm_nonneg _).trans hi)

private lemma neumann (F : L2 n → L2 n) (hsub : ∀ x y, F (x-y) = F x - F y)
    (hscale : ∀ (c : ℂ) x, F (c • x) = c • F x)
    (hb : ∀ x, ‖F x‖ ≤ (1/4 : ℝ) * ‖x‖) :
    Function.Bijective (fun x => x + F x) := by
  let A : L2 n →ₗ[ℂ] L2 n := {
    toFun := F
    map_add' := fun x y => sub_eq_iff_eq_add.mp (by rw [← hsub,add_sub_cancel_right])
    map_smul' := hscale }
  let T := A.mkContinuous (1/4) hb
  have ht : ‖-T‖ < 1 := by
    rw [norm_neg]
    exact lt_of_le_of_lt (A.mkContinuous_norm_le (by norm_num : (0:ℝ) ≤ 1/4) hb) (by norm_num)
  let R := ∑' k : ℕ, (-T)^k
  have hl : R * (1 + T) = 1 := by
    simpa only [sub_neg_eq_add] using geom_series_mul_neg (-T) ht
  have hr : (1 + T) * R = 1 := by
    simpa only [sub_neg_eq_add] using mul_neg_geom_series (-T) ht
  have l (x : L2 n) : R (x + F x) = x :=
    congrArg (fun B : L2 n →L[ℂ] L2 n => B x) hl
  exact ⟨Function.LeftInverse.injective (g := R) l,
    fun x => ⟨R x,congrArg (fun B : L2 n →L[ℂ] L2 n => B x) hr⟩⟩

private lemma zero_mass : boundaryDensity 3 (0 : ySpace n) =ᵐ[volume] 0 := by
  filter_upwards with x
  simp [boundaryDensity]

private lemma stability {Y : Transform n} {d : H2 n → ySpace n}
    (hi : boundaryIso Y 3 d) {C : ℝ} (hc : 1 ≤ C)
    (hinv : ∀ u, h2Norm u^2 ≤ C * (‖weakL u‖^2 + mass 3 (Y (d u))))
    (B : H2 n → L2 n)
    (hsub : ∀ u v, B (subGraph u v) = B u - B v)
    (hscale : ∀ c u, B (scaleGraph c u) = c • B u)
    (hb : ∀ u, ‖B u‖ ≤ 1 / (4*C) * h2Norm u) :
    iso Y d (fun u => weakL u + B u) := by
  obtain ⟨⟨h,hij,hsur⟩,⟨D,hD⟩,hs,hm⟩ := hi
  have inj (u v : H2 n) (e : weakL u = weakL v) (a : d u = d v) : u = v :=
    hij (Prod.ext e (Subtype.ext a))
  have sub (u v : H2 n) : d (subGraph u v) = d u - d v := by
    obtain ⟨w,hw,_,hd⟩ := hs u v
    exact (congrArg d (graph_ext (u := subGraph u v) (v := w) hw.symm)).trans hd
  have sm (c : ℂ) (u : H2 n) :
      weakL (scaleGraph c u) = c • weakL u ∧ d (scaleGraph c u) = c • d u := by
    obtain ⟨w,hw,hl,hd⟩ := hm c u
    rw [graph_ext (u := scaleGraph c u) (v := w) hw.symm]
    exact ⟨hl,hd⟩
  have lift (f : L2 n) (g : Data Y 3) : ∃ u, weakL u = f ∧ d u = g.val := by
    obtain ⟨u,hu⟩ := hsur (f,g)
    exact ⟨u,congrArg Prod.fst hu,congrArg (fun p : L2 n × Data Y 3 => p.2.val) hu⟩
  let z : Data Y 3 := ⟨0,by
    rw [map_zero]
    exact (integrable_zero _ _ _).congr zero_mass.symm⟩
  choose S hS hd using fun f => lift f z
  change ∀ f, d (S f) = 0 at hd
  have cp : 0 < C := by linarith
  have bound (u : H2 n) : 4*C*‖B u‖ ≤ h2Norm u := by
    have e := hb u
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),mul_comm] at e
    exact e
  have small (f : L2 n) : ‖B (S f)‖ ≤ (1/4 : ℝ) * ‖f‖ := by
    have e := hinv (S f)
    have hz : mass 3 (0 : ySpace n) = 0 := integral_eq_zero_of_ae zero_mass
    rw [hS,hd,map_zero,hz,add_zero] at e
    have a : h2Norm (S f) ≤ C * ‖f‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow]
      exact e.trans (mul_le_mul_of_nonneg_right (by nlinarith : C ≤ C^2) (sq_nonneg _))
    apply le_of_mul_le_mul_left _ cp
    nlinarith [bound (S f)]
  have bij := neumann (fun f => B (S f)) (by
    intro f g
    rw [← hsub]
    exact congrArg B (inj _ _ (by rw [weakL_sub,hS,hS,hS]) (by rw [sub,hd,hd,hd,sub_zero])))
    (by
      intro c f
      rw [← hscale]
      exact congrArg B (inj _ _ (by rw [(sm c _).1,hS,hS]) (by rw [(sm c _).2,hd,hd,smul_zero])))
    small
  let P (u : H2 n) := weakL u + B u
  have ps (u v) : P (subGraph u v) = P u - P v := by
    unfold P
    rw [weakL_sub,hsub]
    abel
  refine ⟨⟨h,?_,?_⟩,⟨2*D+2,4*C,?_⟩,fun u v => ⟨subGraph u v,rfl,ps u v,sub u v⟩,
    fun c u => ⟨scaleGraph c u,rfl,?_,(sm c u).2⟩⟩
  · intro u v e
    have ep : P u = P v := congrArg Prod.fst e
    have ed : d u = d v := congrArg (fun p : L2 n × Data Y 3 => p.2.val) e
    let w := subGraph u v
    have ew : S (weakL w) = w := inj _ _ (hS _) (by rw [hd]; unfold w; rw [sub,ed,sub_self])
    have hf : weakL w = 0 := by
      apply bij.1
      change weakL w + B (S (weakL w)) = 0 + B (S 0)
      rw [ew,← show P w = weakL w + B w from rfl,show P w = 0 by rw [show w = _ from rfl,ps,ep,sub_self]]
      have ez := small 0
      simp only [norm_zero,mul_zero] at ez
      rw [norm_eq_zero.mp (le_antisymm ez (norm_nonneg _)),add_zero]
    exact inj u v (sub_eq_zero.mp ((weakL_sub u v).symm.trans hf)) ed
  · rintro ⟨f,g⟩
    obtain ⟨k,_,hk⟩ := lift 0 g
    obtain ⟨x,hx⟩ := bij.2 (P k - f)
    have he : P (S x) = P k - f := by unfold P; rw [hS]; exact hx
    refine ⟨subGraph k (S x),Prod.ext ?_ (Subtype.ext ?_)⟩
    · change P (subGraph k (S x)) = f
      rw [ps,he,sub_sub_cancel]
    · change d (subGraph k (S x)) = g.val
      rw [sub,hk,hd,sub_zero]
  · intro u
    change ‖P u‖^2 + mass 3 (Y (d u)) ≤ _ ∧ h2Norm u^2 ≤ _ * (‖P u‖^2 + mass 3 (Y (d u)))
    have hn := mass_nonneg 3 (Y (d u))
    have a : ‖B u‖ ≤ h2Norm u := by nlinarith [bound u,norm_nonneg (B u)]
    have b : 4*C*‖B u‖^2 ≤ h2Norm u^2 := by
      rw [sq,sq,← mul_assoc]
      exact mul_le_mul (bound u) a (norm_nonneg _) (Real.sqrt_nonneg _)
    have c (x y : L2 n) : ‖x+y‖^2 ≤ 2*‖x‖^2 + 2*‖y‖^2 := by
      nlinarith [sq_nonneg (‖x‖-‖y‖),pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2]
    constructor
    · have e : ‖weakL u‖^2 + mass 3 (Y (d u)) ≤ D * h2Norm u^2 := hD u
      unfold P
      nlinarith [c (weakL u) (B u),pow_le_pow_left₀ (norm_nonneg _) a 2]
    · have e := c (P u) (-B u)
      rw [norm_neg,show P u + -B u = weakL u by simp [P]] at e
      nlinarith [hinv u,mul_le_mul_of_nonneg_left e cp.le,mul_nonneg cp.le hn]
  · simp only [(sm c u).1,hscale,smul_add]

theorem perturbation : Expected.perturbation := by
  intro n
  obtain ⟨Y,A,T,q,d,b,K,hy,hp,_,_,tr,_,_,hi,hs,_⟩ := boundaryInverses n
  obtain ⟨_,_,D,S,_,hr⟩ := hs
  let C := max 1 D
  have hc : 1 ≤ C := le_max_left _ _
  have cp : 0 < C := by linarith
  have inv (u : H2 n) : h2Norm u^2 ≤ C * (‖weakL u‖^2 + mass 3 (Y (d u))) := by
    obtain ⟨h,hij⟩ := hi.1
    let g : Data Y 3 := ⟨d u,h u⟩
    obtain ⟨_,hl,hd,hb⟩ := (hr (weakL u)).2 g
    have e : S (weakL u) g = u := hij.1 (Prod.ext hl (Subtype.ext hd))
    rw [e] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (add_nonneg (sq_nonneg _) (mass_nonneg _ _)))
  refine ⟨Y,d,b,1/(4*C),hy,hp,tr,by positivity,
    (div_lt_iff₀ (by positivity)).mpr (by linarith),?_⟩
  intro a r ha hn hb he
  choose M hm hM using fun i => multiplier (ha i) (hb i)
  refine ⟨⟨M,hm,?_⟩,fun h _ => elliptic hb he h⟩
  apply stability hi hc inv (fun u => ∑ i, M i (partialAt u i))
  · intro u v
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_sub]
    rcases i with _ | (i|i) <;> rfl
  · intro c u
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_smul]
    rcases i with _ | (i|i) <;> rfl
  · intro u
    refine (norm_sum_le _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right he.le (show 0 ≤ h2Norm u from Real.sqrt_nonneg _)))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (hM i _).trans
      (mul_le_mul_of_nonneg_left (partial_bound u i) (hn i))

end JointExpansions.AN19.Flat.Green.Perturb
