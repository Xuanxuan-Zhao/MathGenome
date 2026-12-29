import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C07_08
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C07_03
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C07_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C07_06
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace FourVolumes.EQ01.C07_08
open Forms Metric InnerProductSpace
open private represent from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C07_06

private lemma iso_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (T : E →L[ℝ] F) : Spec.IsIso T ↔ Function.Bijective T := by
  constructor
  · rintro ⟨e, he⟩
    exact he ▸ e.bijective
  · rintro ⟨hi, hs⟩
    exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr hs), rfl⟩

theorem exactTest : Spec.exactTest := by
  intro V Q _ _ _ _ _ _ a b
  let : CompleteSpace (kernel b) := b.isClosed_ker.completeSpace_coe
  rw [iso_iff, iso_iff]
  obtain ⟨_, _, iffB, ran, _⟩ := C07_06.infSup b
  have mult (hb : Function.Surjective b) (f : V →L[ℝ] ℝ)
      (hf : ∀ z : kernel b, f z = 0) : ∃ p, transpose b p = f := by
    obtain ⟨β,hβ,h⟩ := iffB.mpr hb
    change f ∈ (transpose b).range
    rw [ran β hβ h, mem_annihilator]
    exact fun z hz => hf ⟨z,hz⟩
  have test (x : V) (p : Q) (f : V →L[ℝ] ℝ) (h : a x + transpose b p = f)
      (z : kernel b) : a x z = f z := by
    rw [← h, add_apply, transpose_apply,
      show constraint b z = 0 from z.property]
    simp
  constructor
  · rintro ⟨hi, hs⟩
    have hb : Function.Surjective b := by
      intro g
      obtain ⟨x,hx⟩ := hs (0,g)
      exact ⟨x.1, congrArg Prod.snd hx⟩
    refine ⟨hb, ?_, ?_⟩
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro k hk
      change restricted (kernel b) a k = 0 at hk
      obtain ⟨p,hp⟩ := mult hb (-(a k)) fun z => by
        change -(restricted (kernel b) a k z) = 0
        rw [hk]
        simp
      have he : block a b (k,p) = block a b 0 := by
        rw [map_zero, block_apply]
        exact Prod.ext (show a k + transpose b p = 0 by rw [hp, add_neg_cancel]) k.property
      exact Subtype.ext (congrArg Prod.fst (hi he))
    · intro h
      obtain ⟨f,hf,_⟩ := exists_extension_norm_eq (kernel b) h
      obtain ⟨⟨x,p⟩,hx⟩ := hs (f,0)
      exact ⟨⟨x,congrArg Prod.snd hx⟩, ContinuousLinearMap.ext fun z =>
        (test x p f (congrArg Prod.fst hx) z).trans (hf z)⟩
  · rintro ⟨hb, hi, hs⟩
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      rintro ⟨x,p⟩ hx
      change (a x + transpose b p, b x) = (0,0) at hx
      obtain ⟨h,hx⟩ := Prod.mk.inj hx
      let k : kernel b := ⟨x,hx⟩
      have hk : restricted (kernel b) a k = 0 := ContinuousLinearMap.ext (test x p 0 h)
      have he : x = 0 := congrArg Subtype.val (hi (hk.trans (map_zero _).symm))
      subst x
      rw [map_zero, zero_add] at h
      obtain ⟨β,hβ,hl⟩ := iffB.mpr hb
      have hp := hl p
      rw [h,norm_zero] at hp
      exact Prod.ext rfl (norm_eq_zero.mp (le_antisymm
        (nonpos_of_mul_nonpos_right hp hβ) (norm_nonneg _)))
    · rintro ⟨f,g⟩
      obtain ⟨x,hx⟩ := hb g
      obtain ⟨k,hk⟩ := hs ((f - a x).comp (kernel b).subtypeL)
      obtain ⟨p,hp⟩ := mult hb (f - a (x + k)) fun z => by
        have e : a k z = f z - a x z := DFunLike.congr_fun hk z
        rw [map_add, sub_apply, add_apply, e]
        abel
      refine ⟨(x + k,p), ?_⟩
      rw [block_apply]
      change (a (x + k) + transpose b p, b (x + k)) = _
      rw [hp, add_sub_cancel, map_add, hx, show b k = 0 from k.property, add_zero]

private lemma lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (A : Coupling E E)
    (h : 0 < sInf ((fun k => sSup ((fun z => |A k z|) '' sphere 0 1)) '' sphere 0 1)) :
    ∃ β : ℝ, 0 < β ∧ ∀ x, β * ‖x‖ ≤ ‖A x‖ := by
  simp_rw [← Real.norm_eq_abs, ContinuousLinearMap.sSup_sphere_eq_norm] at h
  refine ⟨_, h, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hm : ‖A (‖x‖⁻¹ • x)‖ ∈ (fun k => ‖A k‖) '' sphere 0 1 :=
    ⟨_, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hx), rfl⟩
  have hi := csInf_le ⟨0, by rintro _ ⟨k,_,rfl⟩; exact norm_nonneg _⟩ hm
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    le_inv_mul_iff₀ (norm_pos_iff.mpr hx), mul_comm] at hi
  exact hi

theorem twoSided : Spec.twoSided := by
  intro K _ _ _ _ A
  have hr : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ K) := by
    intro F
    obtain ⟨k,hk,_⟩ := represent F
    exact ⟨k, ContinuousLinearMap.ext hk⟩
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨hp,h₁,h₂,_⟩ := C07_04.optimalBounds hr e
    rw [← he]
    exact ⟨hp.trans_eq h₁.symm, hp.trans_eq h₂.symm⟩
  · rintro ⟨h₁,h₂⟩
    obtain ⟨β,hβ,h⟩ := lower A h₁
    obtain ⟨γ,hγ,g⟩ := lower A.flip h₂
    refine (banachNecasBabuska hr A).mpr ⟨β,hβ,h,fun z hz => ?_⟩
    have he : A.flip z = 0 := ContinuousLinearMap.ext hz
    have hn := g z
    rw [he,norm_zero] at hn
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hn hγ) (norm_nonneg _))

theorem negativeExample : Spec.negativeExample := by
  intro V _ _ _ K _ _
  let a : Coupling V V := -(toDual ℝ V).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨a, fun _ _ => rfl, ⟨(toDual ℝ K).toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.neg ℝ), rfl⟩, ?_⟩
  rintro ⟨α,hα,h⟩
  obtain ⟨k,hk⟩ := exists_ne (0 : K)
  have hh := h k
  change α * ‖k‖ ^ 2 ≤ -inner ℝ k k at hh
  rw [real_inner_self_eq_norm_sq] at hh
  exact (not_lt_of_ge hh) (lt_of_le_of_lt (neg_nonpos.mpr (sq_nonneg _))
    (mul_pos hα (pow_pos (norm_pos_iff.mpr hk) _)))

theorem symmetricEstimate : Spec.symmetricEstimate := by
  intro K _ _ A M δ hd bound symm pos low
  have cs (k z : K) : |A k z| ^ 2 ≤ A k k * A z z := by
    have h : discrim (A z z) (2 * A k z) (A k k) ≤ 0 := by
      apply discrim_le_zero
      intro t
      have h := pos (k + t • z)
      simp only [map_add, map_smul, add_apply, smul_apply,
        smul_eq_mul, symm z k] at h
      linarith only [h]
    rw [sq_abs]
    unfold discrim at h
    linarith only [h]
  have est (k : K) : δ ^ 2 * ‖k‖ ^ 2 ≤ M * A k k := by
    by_cases hk : k = 0
    · simp [hk]
    have hm : 0 ≤ M := by
      have hn := (abs_nonneg _).trans (bound k k)
      have hp := norm_pos_iff.mpr hk
      exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left hn hp) hp
    have hn := mul_nonneg hm (pos k)
    have ha : ‖A k‖ ≤ Real.sqrt (M * A k k) := by
      apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
      intro z
      apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
      rw [Real.norm_eq_abs, ← sq, ← sq, mul_pow, Real.sq_sqrt hn]
      calc
        _ ≤ _ := cs k z
        _ ≤ A k k * (M * ‖z‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bound z z)) (pos k)
        _ = _ := by ring
    rw [← mul_pow]
    exact (Real.le_sqrt (by positivity) hn).mp ((low k).trans ha)
  refine ⟨cs, est, δ ^ 2 / max M 1, by positivity, fun k => ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (A k k)]
  exact (est k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pos k))

end FourVolumes.EQ01.C07_08
