import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C06_PERIODIC_JACKSON
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C06_MODULUS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.JacksonOperator
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory
open scoped ENNReal Real
namespace JointExpansions.AN13.Periodic

open private power_bound bounds from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C06_MODULUS
open private contJ from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.JacksonOperator

private lemma shortest (x : Circle) : ∃ h : ℝ, (h : Circle) = x ∧ |h| = ‖x‖ := by
  let t := AddCircle.equivIoc (2 * π) (-π) x
  have ht : |(t : ℝ)| ≤ π := abs_le.mpr ⟨t.property.1.le, by linarith [t.property.2]⟩
  have he : ((t : ℝ) : Circle) = x := AddCircle.coe_equivIoc
  refine ⟨t, he, ?_⟩
  rw [← he, (AddCircle.norm_coe_eq_abs_iff _ (by positivity : 2 * π ≠ 0)).mpr
    (by rw [abs_of_pos (by positivity : 0 < 2 * π)]; linarith)]

set_option maxHeartbeats 600000 in
private lemma averageBound {K E : Type} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
    (T : ℝ → Module.End K E) (ha : ∀ a b, T (a+b) = T a * T b)
    (hi : ∀ h g, ‖T h g‖ = ‖g‖)
    (hc : ∀ a b : ℝ, (a : Circle) = (b : Circle) → T a = T b)
    (f : E) {r s m n : ℕ} {C : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hdeg : n ≤ s * m) (hC : 0 < C) (hj : ∀ x, 0 ≤ jacksonKernel s m x)
    (hmom : (∫ x, jacksonKernel s m x * (1 + m * ‖x‖) ^ r ∂haar) ≤ C) :
    (∫ x : Circle, jacksonKernel s m x * ‖((T (Quotient.out x) - 1)^r) f‖ ∂haar) ≤
      C * (1 + (s : ℝ))^r * (⨆ h : {h : ℝ // |h| ≤ 1 / (n : ℝ)}, ‖((T h - 1)^r) f‖) := by
  let w := fun u : ℝ => ⨆ h : {h : ℝ // |h| ≤ u}, ‖((T h - 1)^r) f‖
  have lower (u h : ℝ) (hu : |h| ≤ u) : ‖((T h - 1)^r) f‖ ≤ w u := by
    refine le_ciSup (f := fun a : {a : ℝ // |a| ≤ u} => ‖((T a - 1)^r) f‖) ?_ ⟨h, hu⟩
    refine ⟨2^r * ‖f‖, ?_⟩
    rintro _ ⟨a, rfl⟩
    refine power_bound _ 2 (by norm_num) ?_ _ _
    intro g
    simpa only [LinearMap.sub_apply, Module.End.one_apply, hi, two_mul] using norm_sub_le (T a g) g
  have hw (u : ℝ) (hu : 0 ≤ u) : 0 ≤ w u :=
    (norm_nonneg _).trans (lower u 0 (by simpa using hu))
  have hiw : Integrable (fun x => jacksonKernel s m x * (1 + m * ‖x‖)^r) haar :=
    ((contJ s m).mul ((continuous_const.add (continuous_const.mul continuous_norm)).pow r)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hratio : 1 / (m : ℝ) / (1 / (n : ℝ)) ≤ s := by
    rw [one_div, one_div, div_inv_eq_mul, inv_mul_eq_div]
    exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hdeg)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (((bounds T ha hi r f (1 / m) (1 / n) (by positivity) (by positivity)).1).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (add_le_add_right hratio 1) r)
        (hw _ (by positivity)))) hC.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hmom (hw _ (by positivity)))
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
    mul_nonneg (hj x) (norm_nonneg _)) (hiw.mul_const _) (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hj x)
  obtain ⟨h, he, hab⟩ := shortest x
  rw [hc _ h ((Quotient.out_eq x).trans he.symm)]
  refine (lower _ h hab.le).trans ?_
  simpa only [one_div, div_inv_eq_mul, mul_comm ‖x‖] using
    (bounds T ha hi r f ‖x‖ (1 / m) (norm_nonneg _) (by positivity)).1

private lemma realMono {a b : ℕ} (h : a ≤ b) : realTrigDegree a ≤ realTrigDegree b := by
  have hs : Set.Icc 1 a ⊆ Set.Icc 1 b := Set.Icc_subset_Icc le_rfl h
  exact Submodule.span_mono (Set.insert_subset_insert (Set.union_subset_union
    (Set.image_mono hs) (Set.image_mono hs)))

private lemma complexMono {a b : ℕ} (h : a ≤ b) : complexTrigDegree a ≤ complexTrigDegree b := by
  have hc : (a : ℤ) ≤ b := by exact_mod_cast h
  exact Submodule.span_mono (Set.image_mono (Set.Icc_subset_Icc (neg_le_neg hc) hc))

private lemma error_le {E : Type} [NormedAddCommGroup E] {S : Set E}
    (f g : E) (hg : g ∈ S) : Metric.infDist f S ≤ ‖f - g‖ := by
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hg

set_option maxHeartbeats 800000 in
theorem periodicJackson : Specs.JointExpansions.AN13.Periodic.periodicJackson := by
  intro r hr
  let s := r + 1
  have hs : r + 1 < 2*s := by unfold s; omega
  obtain ⟨C, hC, hmom⟩ := jacksonMoment r s hr hs
  refine ⟨C * (1 + (s : ℝ))^r, by positivity, ?_⟩
  intro n hn
  let m := n / s + 1
  have hm : 1 ≤ m := Nat.succ_pos _
  have hd : s * (m - 1) ≤ n := by
    simpa [m, Nat.mul_comm] using Nat.div_mul_le_self n s
  have hnm : n ≤ s * m := (Nat.lt_mul_div_succ n (Nat.succ_pos r)).le
  obtain ⟨_, hj, _, _, hmoment⟩ := hmom m hm
  obtain ⟨pc, pr⟩ := jacksonPoly r s m hr hs hm
  constructor
  · intro p hp ht
    have est {K : Type} [RCLike K] (f : XLp K p) (g : XSup K)
        (he : ⇑g = jacksonOperator r s m f) :
        ‖f - ContinuousMap.toLp p haar K g‖ ≤
          C * (1 + (s : ℝ))^r * modulusLp p r f (1 / n) := by
      refine (jacksonLp p r s m hr hs hm f g he).trans
        (averageBound (translateLp (𝕂 := K) p) (translateLp_add p) (norm_translateLp p)
          ?_ f hm hn hnm hC hj hmoment)
      intro a b hab
      apply LinearMap.ext
      intro v
      apply Lp.ext
      exact (translateLp_ae p a v).trans (by rw [hab]; exact (translateLp_ae p b v).symm)
    constructor
    · intro f
      obtain ⟨g, hg, he⟩ := pr f ((Lp.memLp f).integrable hp.out)
      exact (error_le (S := ↑(realTrigDegreeLp p n)) f (ContinuousMap.toLp p haar ℝ g)
        ⟨g, realMono hd hg, rfl⟩).trans (est f g he)
    · intro f
      obtain ⟨g, hg, he⟩ := pc f ((Lp.memLp f).integrable hp.out)
      exact (error_le (S := ↑(complexTrigDegreeLp p n)) f (ContinuousMap.toLp p haar ℂ g)
        ⟨g, complexMono hd hg, rfl⟩).trans (est f g he)
  · have est {K : Type} [RCLike K] (f g : XSup K)
        (he : ⇑g = jacksonOperator r s m f) :
        ‖f - g‖ ≤ C * (1 + (s : ℝ))^r * modulusSup r f (1 / n) := by
      refine (jacksonSup r s m hr hs hm f g he).trans
        (averageBound (translateSup (𝕂 := K)) translateSup_add norm_translateSup
          ?_ f hm hn hnm hC hj hmoment)
      intro a b hab
      ext v x
      simp only [translateSup_apply, hab]
    constructor
    · intro f
      obtain ⟨g, hg, he⟩ := pr f (f.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      exact (error_le (S := ↑(realTrigDegree n)) f g (realMono hd hg)).trans (est f g he)
    · intro f
      obtain ⟨g, hg, he⟩ := pc f (f.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      exact (error_le (S := ↑(complexTrigDegree n)) f g (complexMono hd hg)).trans (est f g he)

end JointExpansions.AN13.Periodic
