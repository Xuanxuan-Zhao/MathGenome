import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C04_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.HigherOne
import MathGenome.Internal.FourierSobolev.P102.U4.TestSpace
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

noncomputable section
open TopologicalSpace MeasureTheory Filter P102.U4 WithLp
open scoped Topology ContDiff ENNReal
namespace JointAnalysis.AN11
variable {d m : ℕ} {𝕜 : Type} [RCLike 𝕜] {f : Space d → 𝕜}

private lemma wordCompact (hc : HasCompactSupport f) (l : List (Fin d)) :
    HasCompactSupport (partialWord f l) := by
  induction l with
  | nil => exact hc
  | cons i l ih =>
    exact (ih.fderiv ℝ).comp_left (g := fun A => A (coordinateVector d i)) rfl

private lemma nextPartial (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a : MultiIndex d) (i : Fin d) :
    multiPartial f (i ::ₘ a) =
      fun x => fderiv ℝ (multiPartial f a) x (coordinateVector d i) := by
  change _ = partialWord f (i :: a.sort (· ≤ ·))
  apply partialWord_perm hf
  apply Multiset.coe_eq_coe.mp
  rw [← Multiset.cons_coe]; simp

private lemma lineBound (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (i : Fin d) (x : Fin d → ℝ) :
    ‖f (toLp 2 x)‖ₑ ≤ ∫⁻ t : ℝ, ‖fderiv ℝ f (toLp 2 (Function.update x i t))
        (coordinateVector d i)‖ₑ := by
  let L : ℝ → Space d := fun t => toLp 2 x + (t - x i) • coordinateVector d i
  have E (t : ℝ) : L t = toLp 2 (Function.update x i t) := by
    ext j
    by_cases h : j = i
    · subst j
      simp [L, coordinateVector]
    · simp [L, coordinateVector, h]
  have hl : ContDiff ℝ 1 L := by unfold L; fun_prop
  have hi : Function.LeftInverse (fun z : Space d => z i) L := by
    intro t
    simp [E]
  have hk := hc.comp_isClosedEmbedding (hi.isClosedEmbedding (by fun_prop) hl.continuous)
  have hd : deriv (f ∘ L) = fun t => fderiv ℝ f (toLp 2 (Function.update x i t))
      (coordinateVector d i) := by
    funext t
    have hL : HasDerivAt L (coordinateVector d i) t := by
      simpa only [one_smul] using ((((hasDerivAt_id' t).sub_const (x i)).smul_const
        (coordinateVector d i)).const_add (toLp 2 x))
    rw [← E]
    exact (((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hL).deriv
  have eq := hk.integral_Ioi_deriv_eq ((hf.of_le (by simp)).comp hl) (x i)
  rw [hd, Function.comp_apply, E, Function.update_eq_self] at eq
  rw [← enorm_neg, ← eq]
  exact (enorm_integral_le_lintegral_enorm _).trans
    (lintegral_mono' Measure.restrict_le_self le_rfl)

private lemma marginalBound (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (s : Finset (Fin d)) (x : Fin d → ℝ) :
    ‖f (toLp 2 x)‖ₑ ≤ lmarginal (fun _ : Fin d => (volume : Measure ℝ)) s
      (fun y => ‖multiPartial f s.val (toLp 2 y)‖ₑ) x := by
  induction s using Finset.induction_on with
  | empty => simp [multiPartial, partialWord]
  | @insert i s hi ih =>
    have hm : Measurable (fun y : Fin d → ℝ =>
        ‖multiPartial f (insert i s).val (toLp 2 y)‖ₑ) :=
      ((partialWord_contDiff hf _).continuous.comp (PiLp.continuous_toLp 2 _)).measurable.enorm
    rw [lmarginal_insert' _ hm hi, Finset.insert_val_of_notMem hi, nextPartial hf]
    exact ih.trans (lmarginal_mono (fun y =>
      lineBound (partialWord_contDiff hf _) (wordCompact hc _) i y) x)

theorem mixedBound : Expected.MixedBound := by
  intro d 𝕜 _ f hf hc x
  have h := marginalBound hf hc Finset.univ (ofLp x)
  rw [lmarginal_univ, toLp_ofLp] at h
  have hi := (partialWord_contDiff hf ((Finset.univ : Finset (Fin d)).val.sort (· ≤ ·))).continuous
  have hg := hi.integrable_of_hasCompactSupport (μ := volume) (wordCompact hc _)
  unfold multiPartial
  rw [integral_norm_eq_lintegral_enorm hg.aestronglyMeasurable,
    ← toReal_enorm (f x)]
  apply ENNReal.toReal_mono hg.hasFiniteIntegral.ne
  rw [← (PiLp.volume_preserving_toLp (Fin d)).lintegral_comp hi.measurable.enorm]
  exact h

private abbrev W (d m : ℕ) (𝕜 : Type) [RCLike 𝕜] :=
  Sobolev 𝕜 (⊤ : Opens (Space d)) m 1

private lemma partialBound {φ : WholeTests d 𝕜} {u : W d m 𝕜}
    (hr : RepresentsSobolev φ u) (a : MultiIndex d) (ha : a.card + d ≤ m) (x : Space d) :
    ‖multiPartial φ a x‖ ≤ ‖u‖ := by
  let b := (Finset.univ : Finset (Fin d)).val
  let j : SobolevIndex d m := ⟨b + a, by simp [b, Nat.add_comm d]; omega⟩
  have he : multiPartial (multiPartial φ a) b = multiPartial φ j.val := by
    unfold multiPartial
    rw [← partialWord_append]
    apply partialWord_perm φ.contDiff
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.coe_add]
    simp [j]
  have hb := mixedBound (multiPartial φ a) (partialWord_contDiff φ.contDiff _)
    (wordCompact φ.hasCompactSupport _) x
  rw [show (Finset.univ : Finset (Fin d)).val = b from rfl, he] at hb
  refine hb.trans (le_trans ?_ (show ‖sobolevDerivative u j‖ ≤ ‖u‖ from ?_))
  · rw [L1.norm_eq_integral_norm]
    simp only [Opens.coe_top, Measure.restrict_univ] -- dependent measure
    apply le_of_eq; apply integral_congr_ae
    filter_upwards [hr j] with y hy using congrArg norm hy.symm
  · rw [sobolev_norm]
    exact Finset.single_le_sum (f := fun i => ‖sobolevDerivative u i‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)

private lemma partialSub (φ ψ : WholeTests d 𝕜) (a : MultiIndex d) :
    multiPartial (φ - ψ : WholeTests d 𝕜) a = multiPartial φ a - multiPartial ψ a := by
  unfold multiPartial
  rw [← testPartialWord_coe, ← testPartialWord_coe, ← testPartialWord_coe, map_sub]
  rfl

private lemma repSub {φ ψ : WholeTests d 𝕜} {u v : W d m 𝕜}
    (hu : RepresentsSobolev φ u) (hv : RepresentsSobolev ψ v) :
    RepresentsSobolev (φ - ψ : WholeTests d 𝕜) (u - v) := by
  intro a
  rw [partialSub]
  have h := Lp.coeFn_sub (sobolevDerivative u a) (sobolevDerivative v a)
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  exact h.trans ((hu a).sub (hv a))

private lemma uniformLimit {φ : ℕ → WholeTests d 𝕜} {u : W d m 𝕜} {v : ℕ → W d m 𝕜}
    (hr : ∀ n, RepresentsSobolev (φ n) (v n)) (hv : Tendsto v atTop (𝓝 u))
    (a : MultiIndex d) (ha : a.card + d ≤ m) :
    ∃ g : Space d → 𝕜, TendstoUniformly (fun n => multiPartial (φ n) a) g atTop ∧
      ∀ n x, dist (g x) (multiPartial (φ n) a x) ≤ dist u (v n) := by
  let F := fun n => multiPartial (φ n) a
  have he (x : Space d) (n k : ℕ) : dist (F n x) (F k x) ≤ dist (v n) (v k) := by
    simp only [dist_eq_norm]
    have h := partialBound (repSub (hr n) (hr k)) a ha x
    rw [partialSub] at h
    exact h
  have hc (x : Space d) : CauchySeq (fun n => F n x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq ε hε
    exact ⟨N, fun n hn k hk => (he x n k).trans_lt (hN n hn k hk)⟩
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hc x)
  have hb (n : ℕ) (x : Space d) : dist (g x) (F n x) ≤ dist u (v n) :=
    le_of_tendsto_of_tendsto ((hg x).dist tendsto_const_nhds) (hv.dist tendsto_const_nhds)
      (Eventually.of_forall fun k => he x k n)
  refine ⟨g, Metric.tendstoUniformly_iff.mpr ?_, hb⟩
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with n hn
  exact fun x => (hb n x).trans_lt (by rwa [dist_comm])


private def grad (g : MultiIndex d → Space d → 𝕜) (a : MultiIndex d)
    (x : Space d) : Space d →L[ℝ] 𝕜 :=
  ∑ i : Fin d, ContinuousLinearMap.smulRightL ℝ (Space d) 𝕜
    (EuclideanSpace.proj i) (g (i ::ₘ a) x)

private lemma grad_apply (g : MultiIndex d → Space d → 𝕜) (a : MultiIndex d)
    (x : Space d) (i : Fin d) : grad g a x (coordinateVector d i) = g (i ::ₘ a) x := by
  simp [grad, coordinateVector, PiLp.single_apply, ite_smul]

private lemma opBound (A : Space d →L[ℝ] 𝕜) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ‖A (coordinateVector d i)‖ ≤ r) : ‖A‖ ≤ d * r := by
  apply A.opNorm_le_bound (by positivity)
  intro x
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  calc
    ‖A x‖ = ‖∑ i, (b.repr x) i • A (b i)‖ := by
      conv => lhs; rw [← b.sum_repr x, map_sum]
      simp only [map_smul]
    _ ≤ ∑ _ : Fin d, ‖x‖ * r := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul]
      exact mul_le_mul (by simpa using PiLp.norm_apply_le (b.repr x) i)
        (h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

private lemma limitGrad {φ : ℕ → WholeTests d 𝕜} {u : W d m 𝕜} {v : ℕ → W d m 𝕜}
    (hv : Tendsto v atTop (𝓝 u)) (g : MultiIndex d → Space d → 𝕜)
    (hg : ∀ a : MultiIndex d, a.card + d ≤ m →
      TendstoUniformly (fun n => multiPartial (φ n) a) (g a) atTop ∧
      ∀ n x, dist (g a x) (multiPartial (φ n) a x) ≤ dist u (v n))
    (a : MultiIndex d) (ha : a.card + d < m) (x : Space d) :
    HasFDerivAt (g a) (grad g a x) x := by
  let F := fun n => multiPartial (φ n) a
  have hu : TendstoUniformly (fun n => fderiv ℝ (F n)) (grad g a) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have ht : Tendsto (fun n => (d : ℝ) * dist u (v n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := u) |>.dist hv).const_mul (d : ℝ)
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    intro y
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (opBound _ dist_nonneg ?_) hn
    intro i
    have hi := (hg (i ::ₘ a) (by rw [Multiset.card_cons]; omega)).2 n y
    rw [dist_eq_norm, nextPartial (φ n).contDiff] at hi
    rw [sub_apply, grad_apply]
    exact hi
  exact hasFDerivAt_of_tendstoUniformly hu
    (fun n y => ((partialWord_contDiff (φ n).contDiff (a.sort (· ≤ ·))).differentiable
      (by simp) y).hasFDerivAt) (hg a ha.le).1.tendsto_at x

private lemma limitAE {φ : ℕ → WholeTests d 𝕜} {u : W d m 𝕜} {v : ℕ → W d m 𝕜}
    (hr : ∀ n, RepresentsSobolev (φ n) (v n)) (hv : Tendsto v atTop (𝓝 u))
    (a : SobolevIndex d m) (g : Space d → 𝕜)
    (hg : TendstoUniformly (fun n => multiPartial (φ n) a.val) g atTop) :
    (sobolevDerivative u a : Space d → 𝕜) =ᵐ[volume] g := by
  have ht : Tendsto (fun n => sobolevDerivative (v n) a) atTop (𝓝 (sobolevDerivative u a)) :=
    ((PiLp.proj (𝕜 := 𝕜) 1 (fun _ : SobolevIndex d m => DomainLp 𝕜 (⊤ : Opens (Space d)) 1) a).continuous
      |>.tendsto _).comp (continuous_subtype_val.continuousAt.tendsto.comp hv)
  obtain ⟨s, hs, he⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  simp only [Opens.coe_top, Measure.restrict_univ] at he
  filter_upwards [he, ae_all_iff.mpr (fun n => hr n a)] with x hx hx'
  exact tendsto_nhds_unique hx (((hg.tendsto_at x).comp hs.tendsto_atTop).congr'
    (Eventually.of_forall fun n => (hx' (s n)).symm))

private lemma regularity (g : MultiIndex d → Space d → 𝕜)
    (hc : ∀ a : MultiIndex d, a.card + d ≤ m → Continuous (g a))
    (hd : ∀ a : MultiIndex d, a.card + d < m →
      ∀ x, HasFDerivAt (g a) (grad g a x) x)
    (k : ℕ) (a : MultiIndex d) (ha : a.card + d + k ≤ m) :
    ContDiff ℝ k (g a) := by
  induction k generalizing a with
  | zero => simpa using hc a ha
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    have h := hd a (by omega)
    refine ⟨fun x => (h x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (g a) = grad g a from funext fun x => (h x).fderiv]
    unfold grad
    apply ContDiff.sum
    intro i _
    exact (ContinuousLinearMap.smulRightL ℝ (Space d) 𝕜
      (EuclideanSpace.proj i)).contDiff.comp (ih (i ::ₘ a) (by rw [Multiset.card_cons]; omega))

private lemma identify (g : MultiIndex d → Space d → 𝕜)
    (hd : ∀ a : MultiIndex d, a.card + d < m →
      ∀ x, HasFDerivAt (g a) (grad g a x) x)
    (l : List (Fin d)) (hl : l.length + d ≤ m) :
    partialWord (g 0) l = g l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.length_cons] at hl
    rw [partialWord, ih (by omega), ← Multiset.cons_coe]
    funext x
    rw [(hd l (by rw [Multiset.coe_card]; omega) x).fderiv, grad_apply]

theorem higherOne : Expected.HigherOne := by
  intro d m 𝕜 _ hm u
  obtain ⟨φ, v, hr, hv, _⟩ := sobolev_wholeSpaceDensity m 1 (by simp) u
  choose! g hg using uniformLimit hr hv
  have hc (a : MultiIndex d) (ha : a.card + d ≤ m) : Continuous (g a) :=
    (hg a ha).1.continuous (Frequently.of_forall fun n =>
      (partialWord_contDiff (φ n).contDiff (a.sort (· ≤ ·))).continuous)
  have hb (a : MultiIndex d) (ha : a.card + d ≤ m) (x : Space d) : ‖g a x‖ ≤ ‖u‖ :=
    le_of_tendsto_of_tendsto ((hg a ha).1.tendsto_at x).norm hv.norm
      (Eventually.of_forall fun n => partialBound (hr n) a ha x)
  have hd := limitGrad hv g hg
  refine ⟨g 0, regularity g hc hd (m-d) 0 (by simp; omega), ?_⟩
  intro a ha
  have h : a.val.card + d ≤ m := by omega
  have eq : multiPartial (g 0) a.val = g a.val := by
    rw [multiPartial, identify g hd _ (by rw [Multiset.length_sort]; exact h)]
    simp
  rw [eq]
  refine ⟨limitAE hr hv a _ (hg a.val h).1, hc _ h, ?_, hb _ h, ?_⟩
  · apply (hg a.val h).1.tendsto_of_eventually_tendsto (L := fun _ => 0) _ tendsto_const_nhds
    apply Eventually.of_forall
    intro n
    have hk := wordCompact (φ n).hasCompactSupport (a.val.sort (· ≤ ·))
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hk
    exact hk.tendsto
  · intro hl x y
    have hD := hd a.val (by omega)
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => (hD z).differentiableAt) ?_ (convex_univ) (Set.mem_univ y) (Set.mem_univ x)
    intro z _
    rw [(hD z).fderiv]
    apply opBound _ (norm_nonneg _)
    intro i
    rw [grad_apply]
    exact hb _ (by rw [Multiset.card_cons]; omega) z

end JointAnalysis.AN11
