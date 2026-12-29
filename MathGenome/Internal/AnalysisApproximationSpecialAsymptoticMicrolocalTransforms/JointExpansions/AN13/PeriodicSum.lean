import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.PeriodicSum
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C06_MODULUS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.TrigBernstein
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.InverseBlocks
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace JointExpansions.AN13.Periodic
open private diffOp diff_step liftReal lift_mem iter_deriv from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.TrigBernstein
open private power_bound from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C06_MODULUS

variable {K E : Type} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]

private lemma differenceFacts (T : ℝ → Module.End K E)
    (hi : ∀ h x, ‖T h x‖ = ‖x‖) (r : ℕ) (hr : 1 ≤ r) (t : ℝ) (ht : 0 < t) :
    let W := fun x : E => ⨆ h : {h : ℝ // |h| ≤ t}, ‖((T h - 1)^r) x‖
    (∀ x y, W (x+y) ≤ W x + W y) ∧ (∀ x, (∀ h, T h x = x) → W x = 0) := by
  let I := {h : ℝ // |h| ≤ t}
  have : Nonempty I := ⟨0, by simpa using ht.le⟩
  let A := fun h : I => (T h - 1)^r
  have hb (x : E) : BddAbove (Set.range fun h : I => ‖A h x‖) := by
    refine ⟨2^r * ‖x‖, ?_⟩
    rintro _ ⟨h,rfl⟩
    refine power_bound (T h - 1) 2 (by norm_num) ?_ r x
    intro y
    simpa only [LinearMap.sub_apply, Module.End.one_apply, hi, two_mul] using norm_sub_le (T h y) y
  constructor
  · intro x y
    refine ciSup_le fun h => ?_
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (le_ciSup (hb x) h) (le_ciSup (hb y) h))
  · intro x hx
    have hz (h : I) : ‖A h x‖ = 0 := by
      unfold A
      cases r with
      | zero => omega
      | succ j => rw [pow_succ, Module.End.mul_apply, LinearMap.sub_apply,
          Module.End.one_apply, hx, sub_self, map_zero, norm_zero]
    change (⨆ h : I, ‖A h x‖) = 0
    simp only [hz, ciSup_const]

private lemma polynomialBound (r : ℕ) (hr : 1 ≤ r) (t : ℝ) (ht : 0 < t)
    (m : ℕ) (hm : 1 ≤ m) (T : XSup K)
    (L : ℂ →L[ℝ] K) (U : XSup ℂ) (hu : U ∈ complexTrigDegree m)
    (he : ∀ x, L (U x) = T x)
    (D : XSup K) (hd : ∀ x : ℝ, iteratedDeriv r (fun y : ℝ => T (y : Circle)) x = D (x : Circle))
    (hs : ‖D‖ ≤ (10 * (m : ℝ)) ^ r * ‖T‖)
    (hl : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)],
      ‖ContinuousMap.toLp p haar K D‖ ≤ (10 * (m : ℝ)) ^ r * ‖ContinuousMap.toLp p haar K T‖) :
    modulusSup r T t ≤ 10 ^ r * ((m : ℝ) * t) ^ r * ‖T‖ ∧
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)],
      modulusLp p r (ContinuousMap.toLp p haar K T) t ≤
        10 ^ r * ((m : ℝ) * t) ^ r * ‖ContinuousMap.toLp p haar K T‖ := by
  cases m with
  | zero => omega
  | succ m =>
    let G := fun j : ℕ => (diffOp m)^[j] U
    let F : ℕ → XSup K := fun j => ⟨fun x => L (G j x), L.continuous.comp (G j).continuous⟩
    have hg (j : ℕ) : G j ∈ complexTrigDegree (m+1) := by
      induction j with
      | zero => exact hu
      | succ j ih =>
        unfold G
        rw [Function.iterate_succ_apply']
        exact (diff_step m _ ih).1
    have hf (j : ℕ) (_ : j < r) (x : ℝ) :
        HasDerivAt (fun y : ℝ => F j (y : Circle)) (F (j+1) (x : Circle)) x := by
      change HasDerivAt _ (L (((diffOp m)^[j+1] U) (x : Circle))) _
      rw [Function.iterate_succ_apply']
      exact L.hasFDerivAt.comp_hasDerivAt x ((diff_step m _ (hg j)).2 x)
    have h0 : F 0 = T := ContinuousMap.ext he
    have hD : F r = D := by
      apply ContinuousMap.ext
      intro x
      obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
      have hy := iter_deriv L m r U hu y
      simp only [he] at hy
      exact hy.symm.trans (hd y)
    have scale (a b : ℝ) (h : a ≤ (10 * ((m+1 : ℕ) : ℝ)) ^ r * b) :
        t^r * a ≤ 10 ^ r * (((m+1 : ℕ) : ℝ) * t) ^ r * b := by
      apply (mul_le_mul_of_nonneg_left h (pow_nonneg ht.le r)).trans
      rw [mul_pow, mul_pow]
      exact le_of_eq (by ring)
    constructor
    · have h := modulusSup_deriv r hr F hf t ht
      rw [h0,hD] at h
      exact h.trans (scale _ _ hs)
    · intro p _ _
      have h := modulusLp_deriv p r hr F hf t ht
      rw [h0,hD] at h
      exact h.trans (scale _ _ (hl p))

private lemma realSpaces :
    Monotone realTrigDegree ∧ (∀ m, FiniteDimensional ℝ (realTrigDegree m)) ∧
    ∀ T ∈ realTrigDegree 0, ∀ h, translateSup h T = T := by
  refine ⟨?_, fun m => Module.Finite.span_of_finite ℝ
    ((((Set.finite_Icc 1 m).image cosMode).union ((Set.finite_Icc 1 m).image sinMode)).insert 1), ?_⟩
  · intro m n h
    have sub := Set.Icc_subset_Icc (le_refl (1 : ℕ)) h
    exact Submodule.span_mono (Set.insert_subset_insert (Set.union_subset_union
      (Set.image_mono sub) (Set.image_mono sub)))
  · intro T hT h
    induction hT using Submodule.span_induction with
    | mem f hf =>
      simp at hf
      subst f
      rfl
    | zero => exact map_zero _
    | add f g _ _ hf hg => rw [map_add,hf,hg]
    | smul a f _ hf => rw [map_smul,hf]

private lemma complexSpaces :
    Monotone complexTrigDegree ∧ (∀ m, FiniteDimensional ℂ (complexTrigDegree m)) ∧
    ∀ T ∈ complexTrigDegree 0, ∀ h, translateSup h T = T := by
  refine ⟨?_, fun m => Module.Finite.span_of_finite ℂ
    ((Set.finite_Icc (-(m : ℤ)) (m : ℤ)).image mode), ?_⟩
  · intro m n h
    have h' : (m : ℤ) ≤ n := by exact_mod_cast h
    exact Submodule.span_mono (Set.image_mono (Set.Icc_subset_Icc (neg_le_neg h') h'))
  · intro T hT h
    induction hT using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨k,hk,rfl⟩ := hf
      have : k = 0 := by simp at hk; omega
      subst k
      apply ContinuousMap.ext
      intro x
      change fourier 0 (x + (h : Circle)) = fourier 0 x
      rw [fourier_zero,fourier_zero]
    | zero => exact map_zero _
    | add f g _ _ hf hg => rw [map_add,hf,hg]
    | smul a f _ hf => rw [map_smul,hf]

theorem periodicSum : Specs.JointExpansions.AN13.Periodic.periodicSum := by
  intro r hr
  obtain ⟨D,hD,block⟩ := inverseBlocks.{0,0} r hr (10 ^ r) (by positivity)
  refine ⟨D,hD,?_⟩
  intro n hn
  let t := 1 / (n : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have both {A : Type} [RCLike A] (V : ℕ → Submodule A (XSup A))
      (spaces : Monotone V ∧ (∀ m, FiniteDimensional A (V m)) ∧
        ∀ T ∈ V 0, ∀ h, translateSup h T = T)
      (poly : ∀ m : ℕ, 1 ≤ m → ∀ T ∈ V m,
        modulusSup r T t ≤ 10 ^ r * ((m : ℝ) * t) ^ r * ‖T‖ ∧
        ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)],
          modulusLp p r (ContinuousMap.toLp p haar A T) t ≤
            10 ^ r * ((m : ℝ) * t) ^ r * ‖ContinuousMap.toLp p haar A T‖) :
      (∀ f : XSup A, modulusSup r f t ≤ D * t ^ r *
        ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) ^ (r - 1) * Metric.infDist f (V k : Set _)) ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (f : XLp A p),
        modulusLp p r f t ≤ D * t ^ r *
          ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) ^ (r - 1) *
            Metric.infDist f ((V k).map (ContinuousMap.toLp p haar A).toLinearMap : Set _) := by
    obtain ⟨mono,fin,fixed⟩ := spaces
    constructor
    · obtain ⟨add,zero⟩ := differenceFacts (translateSup (𝕂 := A)) norm_translateSup r hr t ht
      exact block V mono fin n hn (fun f => modulusSup r f t) add
        (fun x hx => zero x (fixed x hx))
        (fun x => (modulusSup_bounds r hr x t t ht.le ht).2)
        (fun m hm T hT => (poly m hm T hT).1)
    · intro p _ _
      let L : XSup A →ₗ[A] XLp A p := (ContinuousMap.toLp p haar A).toLinearMap
      obtain ⟨add,zero⟩ := differenceFacts (translateLp (𝕂 := A) p) (norm_translateLp p) r hr t ht
      refine block (fun k => (V k).map L) (fun _ _ h => Submodule.map_mono (mono h))
        (fun k => by have := fin k; exact Module.Finite.map (V k) L)
        n hn (fun f => modulusLp p r f t) add ?_
        (fun x => (modulusLp_bounds p r hr x t t ht.le ht).2) ?_
      · rintro _ ⟨T,hT,rfl⟩
        apply zero
        intro h
        exact (translateLp_toLp p h T).trans (congrArg L (fixed T hT h))
      · rintro m hm _ ⟨T,hT,rfl⟩
        exact (poly m hm T hT).2 p
  have realCase := both realTrigDegree realSpaces (by
    intro m hm T hT
    obtain ⟨G,hg,hs,hl⟩ := realTrigBernstein m r hm hr T hT
    exact polynomialBound r hr t ht m hm T Complex.reCLM (liftReal T)
      (lift_mem m T hT) (fun _ => rfl) G hg hs hl)
  have complexCase := both complexTrigDegree complexSpaces (by
    intro m hm T hT
    obtain ⟨G,hg,hs,hl⟩ := complexTrigBernstein m r hm hr T hT
    exact polynomialBound r hr t ht m hm T (ContinuousLinearMap.id ℝ ℂ) T hT
      (fun _ => rfl) G hg hs hl)
  exact ⟨realCase.1,complexCase.1,fun p _ _ => ⟨realCase.2 p,complexCase.2 p⟩⟩

end JointExpansions.AN13.Periodic
