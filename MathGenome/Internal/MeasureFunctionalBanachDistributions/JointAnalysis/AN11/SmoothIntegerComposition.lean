import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SmoothIntegerComposition
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.VectorSobolev
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_10
import Mathlib.Analysis.Calculus.ContDiff.Comp

noncomputable section
open P102.U4 MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal ContDiff
namespace JointAnalysis.AN11.Composition

variable {d k l m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

lemma partial_eq {f : Space d → ℝ} (hf : ContDiff ℝ m f)
    {a : ℕ} (ha : a ≤ m) (b : Fin a → Fin d) (x : Space d) :
    partialWord f (List.ofFn b) x =
      iteratedFDeriv ℝ a f x (fun j => coordinateVector d (b j)) := by
  induction a generalizing x with
  | zero => simp [partialWord, iteratedFDeriv_zero_apply]
  | succ a ih =>
    rw [List.ofFn_succ]
    have he : partialWord f (List.ofFn (Fin.tail b)) =
        fun y => iteratedFDeriv ℝ a f y (fun j => coordinateVector d (b j.succ)) :=
      funext (ih (by omega) (Fin.tail b))
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ a f) x :=
      (hf.iteratedFDeriv_right (m := 1) (by exact_mod_cast (show 1+a ≤ m by omega))).differentiable one_ne_zero x
    change fderiv ℝ (partialWord f (List.ofFn (Fin.tail b))) x (coordinateVector d (b 0)) = _
    rw [he, fderiv_continuousMultilinear_apply_const hd]
    rfl

lemma sorted (α : MultiIndex d) : ∃ b : Fin α.card → Fin d, List.ofFn b = α.sort (· ≤ ·) := by
  generalize h : α.card = n
  have e : (α.sort (· ≤ ·)).length = n := by simp [h]
  rw [← e]
  exact ⟨_, List.ofFn_get _⟩

lemma partial_cont {f : Space d → ℝ} (hf : ContDiff ℝ m f) (α : SobolevIndex d m) :
    Continuous (multiPartial f α.val) := by
  obtain ⟨b, hb⟩ := sorted α.val
  rw [multiPartial, ← hb, show partialWord f (List.ofFn b) = _ from funext (partial_eq hf α.property b)]
  exact (continuous_eval_const _).comp (hf.continuous_iteratedFDeriv (by exact_mod_cast α.property))

lemma scalar_ae {f : Space d → ℝ} (hf : ContDiff ℝ m f)
    (u : Sobolev ℝ (⊤ : Opens (Space d)) m p)
    (hu : f =ᵐ[volume] sobolevUnderlying u) (α : SobolevIndex d m) :
    multiPartial f α.val =ᵐ[volume] sobolevDerivative u α := by
  have hr : regularDistribution ⊤ (sobolevUnderlying u) = regularDistribution ⊤ f := by
    apply (regular_injectivity d ℝ ⊤ _ _ (domainLp_locallyIntegrable ⊤ p _)
      (hf.continuous.continuousOn.locallyIntegrableOn isOpen_univ.measurableSet)).mpr
    simpa using hu.symm
  have h := sobolev_derivative_distribution ⊤ m p u α
  rw [hr, derivative_classicalCompatibility d ℝ ⊤ α.val f
    (hf.of_le (by exact_mod_cast α.property)).contDiffOn] at h
  simpa using (regular_injectivity d ℝ ⊤ _ _
    ((partial_cont hf α).continuousOn.locallyIntegrableOn isOpen_univ.measurableSet)
    (domainLp_locallyIntegrable ⊤ p (sobolevDerivative u α))).mp h

lemma scalar_exists {f : Space d → ℝ} (hf : ContDiff ℝ m f)
    (h : ∀ α : SobolevIndex d m, MemLp (multiPartial f α.val) p volume) :
    ∃ u : Sobolev ℝ (⊤ : Opens (Space d)) m p, f =ᵐ[volume] sobolevUnderlying u := by
  have hm : MemLp f p (volume.restrict ((⊤ : Opens (Space d)) : Set _)) := by
    simpa [zeroSobolevIndex, multiPartial, partialWord] using h (zeroSobolevIndex d m)
  have hr : regularDistribution ⊤ (hm.toLp f) = regularDistribution ⊤ f :=
    (regular_injectivity d ℝ ⊤ _ _ (domainLp_locallyIntegrable ⊤ p _)
      (hf.continuous.continuousOn.locallyIntegrableOn isOpen_univ.measurableSet)).mpr hm.coeFn_toLp
  have hh : HasSobolevDerivatives ⊤ m p (hm.toLp f) := by
    intro α ha
    have hv : MemLp (multiPartial f α) p (volume.restrict ((⊤ : Opens (Space d)) : Set _)) :=
      by simpa using h ⟨α, ha⟩
    refine ⟨hv.toLp _, ?_⟩
    rw [hr, derivative_classicalCompatibility d ℝ ⊤ α f
      (hf.of_le (by exact_mod_cast ha)).contDiffOn]
    exact (regular_injectivity d ℝ ⊤ _ _
      ((partial_cont hf ⟨α, ha⟩).continuousOn.locallyIntegrableOn isOpen_univ.measurableSet)
      (domainLp_locallyIntegrable ⊤ p _)).mpr hv.coeFn_toLp.symm
  obtain ⟨u, hu⟩ := (sobolev_range (𝕜 := ℝ) ⊤ m p).ge hh
  exact ⟨u, by rw [hu]; simpa using hm.coeFn_toLp.symm⟩

def D {a : ℕ} (f : Space d → Space k) (b : Fin a → Fin d) (x : Space d) :=
  iteratedFDeriv ℝ a f x (fun j => coordinateVector d (b j))

lemma D_cont {a : ℕ} {f : Space d → Space k} (hf : ContDiff ℝ m f)
    (ha : a ≤ m) (b : Fin a → Fin d) : Continuous (D f b) :=
  (continuous_eval_const _).comp (hf.continuous_iteratedFDeriv (by exact_mod_cast ha))

lemma coord_cont {f : Space d → Space k} {n : ℕ∞ω} (hf : ContDiff ℝ n f) (i : Fin k) :
    ContDiff ℝ n (fun x => f x i) :=
  (EuclideanSpace.proj i : Space k →L[ℝ] ℝ).contDiff.comp hf

lemma D_coord {a : ℕ} {f : Space d → Space k} (hf : ContDiff ℝ m f)
    (ha : a ≤ m) (b : Fin a → Fin d) (i : Fin k) (x : Space d) :
    D f b x i = partialWord (fun y => f y i) (List.ofFn b) x := by
  rw [partial_eq (coord_cont hf i) ha]
  change _ = iteratedFDeriv ℝ a ((EuclideanSpace.proj i : Space k →L[ℝ] ℝ) ∘ f) x _
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ hf.contDiffAt (by exact_mod_cast ha)]
  rfl

lemma vnorm (v : Space k) : ‖v‖ ≤ ∑ i, ‖v i‖ := by
  have he : v = ∑ i, PiLp.single 2 i (v i) := by
    ext j
    simp
  simpa only [PiLp.norm_single, ← he] using norm_sum_le Finset.univ (fun i => PiLp.single 2 i (v i))

omit [Fact (1 ≤ p)] in
lemma sum_est {ι E : Type} [NormedAddCommGroup E] {f : Space d → E}
    (hf : AEStronglyMeasurable f volume) (hp : 1 ≤ p)
    (s : Finset ι) (g : ι → Space d → ℝ) (C : ι → ℝ)
    (hC : ∀ i ∈ s, 0 ≤ C i)
    (h : ∀ x, ‖f x‖ ≤ ∑ i ∈ s, g i x)
    (hg : ∀ i ∈ s, eLpNorm (g i) p volume ≤ ENNReal.ofReal (C i)) :
    eLpNorm f p volume ≤ ENNReal.ofReal (∑ i ∈ s, C i) := by
  rw [ENNReal.ofReal_sum_of_nonneg hC]
  exact (eLpNorm_mono_real (g := ∑ i ∈ s, g i) hf (fun x => by
    rw [Finset.sum_apply]; exact h x)).trans
    ((eLpNorm_sum_le hp).trans (Finset.sum_le_sum hg))

lemma holder {ι : Type} (s : Finset ι) (g : ι → Space d → ℝ)
    (hg : ∀ i, Continuous (g i)) (q : ι → ℝ≥0∞) :
    eLpNorm (fun x => ∏ i ∈ s, g i x) (∑ i ∈ s, (q i)⁻¹)⁻¹ volume ≤
      ∏ i ∈ s, eLpNorm (g i) (q i) volume := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
    rw [eLpNorm_exponent_top aestronglyMeasurable_const]
    exact eLpNormEssSup_le_of_ae_enorm_bound (by simp)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    have : (q i).HolderTriple (∑ j ∈ s, (q j)⁻¹)⁻¹
        ((q i)⁻¹ + ∑ j ∈ s, (q j)⁻¹)⁻¹ := ⟨by simp⟩
    have hc : Continuous (fun x => ∏ j ∈ s, g j x) := by fun_prop
    refine le_trans (eLpNorm_le_eLpNorm_mul_eLpNorm (· * ·) 1 continuous_mul
      (hg i).aestronglyMeasurable hc.aestronglyMeasurable
      (by filter_upwards with x; simp) (p := q i) (q := (∑ j ∈ s, (q j)⁻¹)⁻¹)) ?_
    simpa using mul_le_mul_right ih (eLpNorm (g i) (q i) volume)

lemma parts {a : ℕ} (c : OrderedFinpartition a) : ∑ i, c.partSize i = a := by
  simpa [Fintype.card_sigma] using Fintype.card_congr c.equivSigma

lemma prod_est {a : ℕ} (ha : 0 < a) (c : OrderedFinpartition a)
    (g : Fin c.length → Space d → ℝ) (hg : ∀ i, Continuous (g i))
    {P R U : ℝ} (hp : 1 < P) (hR : 0 < R) (hU : 0 ≤ U)
    (C : Fin c.length → ℝ) (hC : ∀ i, 0 ≤ C i)
    (h : ∀ i, eLpNorm (g i) (ENNReal.ofReal (a*P/c.partSize i)) volume ≤
      ENNReal.ofReal (C i * R^(1-(c.partSize i:ℝ)/a) * U^((c.partSize i:ℝ)/a))) :
    eLpNorm (fun x => ∏ i, g i x) (ENNReal.ofReal P) volume ≤
      ENNReal.ofReal ((∏ i, C i) * R^(c.length-1) * U) := by
  have hP := zero_lt_one.trans hp
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  let q := fun i => ENNReal.ofReal (a*P/c.partSize i)
  have hs : ∑ i, (c.partSize i:ℝ) = a := by exact_mod_cast parts c
  have he : (∑ i, (q i)⁻¹)⁻¹ = ENNReal.ofReal P := by
    have eq (i) : (q i)⁻¹ = ENNReal.ofReal ((c.partSize i:ℝ)/(a*P)) := by
      unfold q
      rw [← ENNReal.ofReal_inv_of_pos (by have := c.partSize_pos i; positivity), inv_div]
    simp_rw [eq]
    rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity), ← Finset.sum_div, hs,
      ← ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    field_simp
  have hh := holder Finset.univ g hg q
  rw [he] at hh
  refine hh.trans ((Finset.prod_le_prod (fun i _ => h i)).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_prod_of_nonneg (by intro i _; have := hC i; positivity),
    Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← Real.rpow_sum_of_nonneg hU (by intros; positivity),
    ← Real.rpow_sum_of_nonneg hR.le (by
      intro i _
      exact sub_nonneg.mpr ((div_le_one ha').mpr (by exact_mod_cast c.partSize_le i))),
    Finset.sum_sub_distrib, ← Finset.sum_div, hs, div_self ha'.ne', Real.rpow_one]
  simp
  rw [← Real.rpow_natCast R (c.length-1), Nat.cast_sub (c.length_pos ha), Nat.cast_one] 

def Controlled (a : ℕ) (p : ℝ≥0∞) (U : ℝ) (f : Space d → ℝ) :=
  ∀ α : SobolevIndex d a, eLpNorm (multiPartial f α.val) p volume ≤ ENNReal.ofReal U

lemma interp (d a j : ℕ) (hj : 0 < j) (hja : j ≤ a) (P : ℝ) (hp : 1 < P)
    [Fact (1 ≤ ENNReal.ofReal P)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R U : ℝ), 0 < R → 0 ≤ U → ∀ f : Space d → ℝ,
      ContDiff ℝ ∞ f → (∀ x, ‖f x‖ ≤ R) → Controlled a (ENNReal.ofReal P) U f →
      ∀ b : Fin j → Fin d, eLpNorm (partialWord f (List.ofFn b))
        (ENNReal.ofReal (a*P/j)) volume ≤ ENNReal.ofReal (C * R^(1-(j:ℝ)/a) * U^((j:ℝ)/a)) := by
  have ha := hj.trans_le hja
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have word (f : Space d → ℝ) (hf : ContDiff ℝ ∞ f) (b : Fin j → Fin d) :
      ∃ β : SobolevIndex d a, β.val.card = j ∧
        partialWord f (List.ofFn b) = multiPartial f β.val := by
    refine ⟨⟨List.ofFn b, by simpa⟩, by simp, partialWord_perm hf ?_⟩
    have hh : ((List.ofFn b : Multiset (Fin d)).sort (· ≤ ·)).Perm (List.ofFn b) :=
      Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
    exact hh.symm
  rcases hja.eq_or_lt with eq|hlt
  · refine ⟨1, zero_le_one, ?_⟩
    intro R U hR hU f hf _ hc b
    obtain ⟨β, -, he⟩ := word f hf b
    rw [he, eq, div_self ha'.ne', show (a:ℝ)*P/a = P by field_simp]
    simpa using hc β
  obtain ⟨K, -, hk⟩ := intermediateInterpolation d a j hj hlt P hp
  let s := Finset.univ.filter (fun α : SobolevIndex d a => α.val.card = a)
  let r := (j:ℝ)/a
  have hr : 0 ≤ r := by unfold r; positivity
  have ht : 0 ≤ 1-r := sub_nonneg.mpr ((div_le_one ha').mpr (by exact_mod_cast hlt.le))
  refine ⟨K * (s.card:ℝ)^r, by positivity, ?_⟩
  intro R U hR hU f hf hbound hc b
  obtain ⟨β, hβ, he⟩ := word f hf b
  rw [he]
  have hf' : ContDiff ℝ a f := hf.of_le (by simp)
  obtain ⟨u, hu⟩ := scalar_exists (p := ENNReal.ofReal P) hf' fun α =>
    (hc α).trans_lt ENNReal.ofReal_lt_top
  have hinf : eLpNorm (sobolevUnderlying u : Space d → ℝ) ⊤ volume ≤ ENNReal.ofReal R := by
    rw [← eLpNorm_congr_ae hu, eLpNorm_exponent_top hf.continuous.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ fun x => by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbound x))
  have hu' : MemLp (sobolevUnderlying u : Space d → ℝ) ⊤ volume :=
    hinf.trans_lt ENNReal.ofReal_lt_top
  let G := fun x => ∑ α ∈ s, ‖sobolevDerivative u α x‖
  have hg : eLpNorm G (ENNReal.ofReal P) volume ≤ ENNReal.ofReal (s.card * U) := by
    have hm (α) : MemLp (sobolevDerivative u α : Space d → ℝ) (ENNReal.ofReal P) volume :=
      by simpa using Lp.memLp (sobolevDerivative u α)
    have mg : MemLp G (ENNReal.ofReal P) volume :=
      memLp_finsetSum s (f := fun α x => ‖sobolevDerivative u α x‖) fun i _ => (hm i).norm
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine sum_est mg.aestronglyMeasurable Fact.out s
      (fun α x => ‖sobolevDerivative u α x‖) _ (fun _ _ => hU) (fun x => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ G x from Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    intro i _
    rw [eLpNorm_norm _ (hm i).aestronglyMeasurable, ← eLpNorm_congr_ae (scalar_ae hf' u hu i)]
    exact hc i
  rw [eLpNorm_congr_ae (scalar_ae hf' u hu β)]
  refine (hk u hu' β hβ).trans ((mul_le_mul'
    (mul_le_mul_right (ENNReal.rpow_le_rpow hinf ht) (K : ℝ≥0∞))
    (ENNReal.rpow_le_rpow hg hr)).trans ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg hR.le ht, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hU) hr,
    Real.mul_rpow (Nat.cast_nonneg _) hU, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul K.coe_nonneg,
    ← ENNReal.ofReal_mul (mul_nonneg K.coe_nonneg (Real.rpow_nonneg hR.le _))]
  apply le_of_eq
  unfold r
  congr 1
  ring

lemma vinterp (d k a j : ℕ) (hj : 0 < j) (hja : j ≤ a) (P : ℝ) (hp : 1 < P)
    [Fact (1 ≤ ENNReal.ofReal P)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R U : ℝ), 0 < R → 0 ≤ U → ∀ f : Space d → Space k,
      ContDiff ℝ ∞ f → (∀ x, ‖f x‖ ≤ R) →
      (∀ i, Controlled a (ENNReal.ofReal P) U (fun x => f x i)) →
      ∀ b : Fin j → Fin d, eLpNorm (D f b)
        (ENNReal.ofReal (a*P/j)) volume ≤ ENNReal.ofReal (C * R^(1-(j:ℝ)/a) * U^((j:ℝ)/a)) := by
  obtain ⟨C, hC, h⟩ := interp d a j hj hja P hp
  refine ⟨k*C, mul_nonneg (Nat.cast_nonneg _) hC, ?_⟩
  intro R U hR hU f hf hb hc b
  have hq : 1 ≤ ENNReal.ofReal (a*P/j) := by
    rw [ENNReal.one_le_ofReal, le_div_iff₀ (Nat.cast_pos.mpr hj : (0:ℝ) < j), one_mul]
    exact (show (j:ℝ) ≤ a by exact_mod_cast hja).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hp.le)
  have hf' : ContDiff ℝ j f := hf.of_le (by simp)
  have hh := sum_est (D_cont hf' le_rfl b).aestronglyMeasurable hq Finset.univ
    (fun i x => ‖D f b x i‖) (fun _ => C * R^(1-(j:ℝ)/a) * U^((j:ℝ)/a))
    (fun _ _ => mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hR.le _)) (Real.rpow_nonneg hU _)) (fun x => vnorm _) (by
      intro i _
      simp_rw [D_coord hf' le_rfl]
      rw [eLpNorm_norm _ (partialWord_contDiff (coord_cont hf i) _).continuous.aestronglyMeasurable]
      exact h R U hR hU _ (coord_cont hf i) (fun x => (PiLp.norm_apply_le _ _).trans (hb x)) (hc i) b)
  simpa [mul_assoc] using hh

def M (F : Space k → Space l) (R : ℝ) (r : ℕ) := (derivativeBallSup F r R).toReal
def cost (m : ℕ) (F : Space k → Space l) (R : ℝ) :=
  ∑ i ∈ Finset.range m, R^i * M F R (i+1)

lemma M_le {F : Space k → Space l} (hF : ContDiff ℝ m F) {r : ℕ} (hr : r ≤ m)
    {R : ℝ} {z : Space k} (hz : ‖z‖ ≤ R) :
    ‖iteratedFDeriv ℝ r F z‖ ≤ M F R r := by
  have hz' : z ∈ Metric.closedBall (0 : Space k) R := by simpa using hz
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : Space k) R).exists_isMaxOn ⟨z, hz'⟩
    (hF.continuous_iteratedFDeriv (by exact_mod_cast hr)).norm.continuousOn
  have hfin : derivativeBallSup F r R ≤ ‖iteratedFDeriv ℝ r F y‖ₑ := by
    refine iSup₂_le fun w hw => ?_
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hy hw)
  simpa [M] using ENNReal.toReal_mono (hfin.trans_lt (enorm_lt_top)).ne
    (show ‖iteratedFDeriv ℝ r F z‖ₑ ≤ derivativeBallSup F r R from
      le_iSup₂_of_le z hz' le_rfl)

lemma cost_le (F : Space k → Space l) {R : ℝ} (hR : 0 < R)
    {r : ℕ} (hr : 0 < r) (hrm : r ≤ m) : R^(r-1) * M F R r ≤ cost m F R := by
  have h := Finset.single_le_sum (f := fun i => R^i * M F R (i+1))
    (fun i _ => mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    (Finset.mem_range.mpr (show r-1 < m by omega))
  simpa [Nat.sub_add_cancel hr, cost] using h

lemma chain {a : ℕ} (ha : a ≤ m) {F : Space k → Space l} (hF : ContDiff ℝ m F)
    {f : Space d → Space k} (hf : ContDiff ℝ m f) {R : ℝ} (hb : ∀ x, ‖f x‖ ≤ R)
    (b : Fin a → Fin d) (x : Space d) :
    ‖D (F ∘ f) b x‖ ≤ ∑ c : OrderedFinpartition a, M F R c.length *
      ∏ i, ‖D f (b ∘ c.emb i) x‖ := by
  unfold D
  rw [iteratedFDeriv_comp hF.contDiffAt hf.contDiffAt (by exact_mod_cast ha),
    FormalMultilinearSeries.taylorComp, sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (M_le hF (c.length_le.trans ha) (hb x)) (by positivity))

lemma cost_nonneg (m : ℕ) (F : Space k → Space l) {R : ℝ} (hR : 0 < R) :
    0 ≤ cost m F R :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) ENNReal.toReal_nonneg

set_option maxHeartbeats 600000 in
lemma positive (d k l m a : ℕ) (ha : 0 < a) (ham : a ≤ m) (P : ℝ) (hp : 1 < P)
    [Fact (1 ≤ ENNReal.ofReal P)] :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (R U : ℝ), 0 < R → 0 ≤ U → ∀ (F : Space k → Space l),
      ContDiff ℝ m F → ∀ f : Space d → Space k, ContDiff ℝ ∞ f → (∀ x, ‖f x‖ ≤ R) →
      (∀ i, Controlled a (ENNReal.ofReal P) U (fun x => f x i)) →
      ∀ b : Fin a → Fin d, eLpNorm (D (F ∘ f) b) (ENNReal.ofReal P) volume ≤
        ENNReal.ofReal (A * cost m F R * U) := by
  choose C hC hi using fun (c : OrderedFinpartition a) (i : Fin c.length) =>
    vinterp d k a _ (c.partSize_pos i) (c.partSize_le i) P hp
  let B := fun c => ∏ i, C c i
  have hB (c) : 0 ≤ B c := Finset.prod_nonneg fun i _ => hC c i
  refine ⟨∑ c, B c, Finset.sum_nonneg fun c _ => hB c, ?_⟩
  intro R U hR hU F hF f hf hb hc b
  have hf' : ContDiff ℝ m f := hf.of_le (by simp)
  have hcost := cost_nonneg m F hR
  rw [Finset.sum_mul, Finset.sum_mul]
  refine sum_est (D_cont (hF.comp hf') ham b).aestronglyMeasurable Fact.out (Finset.univ : Finset (OrderedFinpartition a))
    (fun c x => M F R c.length * ∏ i, ‖D f (b ∘ c.emb i) x‖) (fun c => B c * cost m F R * U)
    (fun c _ => mul_nonneg (mul_nonneg (hB c) hcost) hU) (chain ham hF hf' hb b) ?_
  intro c _
  let g := fun (i : Fin c.length) x => ‖D f (b ∘ c.emb i) x‖
  have hg (i) : Continuous (g i) :=
    (D_cont hf' ((c.partSize_le i).trans ham) (b ∘ c.emb i)).norm
  have ht := prod_est ha c g hg hp hR hU (C c) (hC c) (by
    intro i
    unfold g
    rw [eLpNorm_norm _ (D_cont hf' ((c.partSize_le i).trans ham) (b ∘ c.emb i)).aestronglyMeasurable]
    exact hi c i R U hR hU f hf hb hc (b ∘ c.emb i))
  have hM : 0 ≤ M F R c.length := ENNReal.toReal_nonneg
  change eLpNorm (M F R c.length • (fun x => ∏ i, g i x)) _ _ ≤ _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM]
  refine (mul_le_mul_right ht _).trans ?_
  rw [← ENNReal.ofReal_mul hM]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = B c * (R^(c.length-1) * M F R c.length) * U := by unfold B; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (cost_le F hR (c.length_pos ha) (c.length_le.trans ham)) (hB c)) hU

abbrev VS (d k m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  VectorSobolev k (⊤ : Opens (Space d)) m p

lemma input_bound (u : VS d k m p) (α : SobolevIndex d m) :
    eLpNorm (vectorDerivative u α) p volume ≤ ENNReal.ofReal (vectorSobolevNorm u) := by
  have hm : MemLp (vectorDerivative u α) p volume := by simpa using vectorDerivative_memLp u α
  have he : (eLpNorm (vectorDerivative u α) p volume).toReal ≤ vectorSobolevNorm u := by
    simp only [vectorSobolevNorm, Expected.vectorSobolevNormValue, Opens.coe_top,
      Measure.restrict_univ]
    exact Finset.single_le_sum (f := fun β => (eLpNorm (vectorDerivative u β) p volume).toReal) (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ α)
  simpa [ENNReal.ofReal_toReal hm.ne] using ENNReal.ofReal_le_ofReal he

lemma input_control {f : Space d → Space k} (hf : ContDiff ℝ ∞ f) (u : VS d k m p)
    (hu : f =ᵐ[volume] vectorUnderlying u) {a : ℕ} (ha : a ≤ m) (i : Fin k) :
    Controlled a p (vectorSobolevNorm u) (fun x => f x i) := by
  intro α
  let β : SobolevIndex d m := ⟨α.val, α.property.trans ha⟩
  have hf' : ContDiff ℝ m (fun x => f x i) := (coord_cont hf i).of_le (by simp)
  have he := scalar_ae hf' (u i)
    (hu.mono fun x hx => congrArg (fun z : Space k => z i) hx) β
  change eLpNorm (multiPartial (fun x => f x i) β.val) p volume ≤ _
  rw [eLpNorm_congr_ae he]
  exact (eLpNorm_mono (Lp.stronglyMeasurable (sobolevDerivative (u i) β)).aestronglyMeasurable
    (fun x => PiLp.norm_apply_le (vectorDerivative u β x) i)).trans (input_bound u β)

lemma graph {f : Space d → Space k} (hf : ContDiff ℝ m f)
    (A : SobolevIndex d m → ℝ) (hA : ∀ α, 0 ≤ A α)
    (h : ∀ α : SobolevIndex d m, ∀ b : Fin α.val.card → Fin d,
      eLpNorm (D f b) p volume ≤ ENNReal.ofReal (A α)) :
    ∃ v : VS d k m p, f =ᵐ[volume] vectorUnderlying v ∧ vectorSobolevNorm v ≤ ∑ α, A α := by
  choose b hb using fun α : SobolevIndex d m => sorted α.val
  have he (i : Fin k) (α : SobolevIndex d m) :
      multiPartial (fun x => f x i) α.val = fun x => D f (b α) x i := by
    funext x
    rw [D_coord hf α.property, hb]
    rfl
  have hm (i : Fin k) (α : SobolevIndex d m) :
      MemLp (multiPartial (fun x => f x i) α.val) p volume := by
    apply lt_of_le_of_lt _ ((h α (b α)).trans_lt ENNReal.ofReal_lt_top)
    refine eLpNorm_mono (partial_cont (coord_cont hf i) α).aestronglyMeasurable ?_
    rw [he]
    exact fun x => PiLp.norm_apply_le _ _
  choose v hv using fun i => scalar_exists (coord_cont hf i) (hm i)
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hv] with x hx
    ext i
    exact hx i
  simp only [vectorSobolevNorm, Expected.vectorSobolevNormValue, Opens.coe_top, Measure.restrict_univ]
  refine Finset.sum_le_sum fun α _ => ?_
  have hv' (i : Fin k) := scalar_ae (coord_cont hf i) (v i) (hv i) α
  have heq : D f (b α) =ᵐ[volume] vectorDerivative v α := by
    filter_upwards [ae_all_iff.mpr hv'] with x hx
    ext i
    have hi := hx i
    rw [he] at hi
    exact hi
  have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h α (b α))
  rw [eLpNorm_congr_ae heq, ENNReal.toReal_ofReal (hA α)] at hn
  exact hn

lemma range_bound {f : Space d → Space k} (hf : Continuous f) {R : ℝ} (hR : 0 < R)
    (hb : vectorEssSup ⊤ f ≤ ENNReal.ofReal R) (x : Space d) : ‖f x‖ ≤ R := by
  have he : eLpNormEssSup f volume ≤ ENNReal.ofReal R := by
    simpa [vectorEssSup, Expected.vectorEssSupValue] using hb
  have ha : ∀ᵐ y ∂volume, ‖f y‖ ≤ R := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with y hy
    apply (ENNReal.ofReal_le_ofReal_iff hR.le).mp
    rw [ofReal_norm]
    exact hy.trans he
  exact closure_minimal (Set.Subset.refl _) (isClosed_le hf.norm continuous_const)
    (Measure.dense_of_ae ha x)

lemma zero_bound {F : Space k → Space l} (hm : 1 ≤ m) (hF : ContDiff ℝ m F)
    (h0 : F 0 = 0) {R : ℝ} (hR : 0 < R) {z : Space k} (hz : ‖z‖ ≤ R) :
    ‖F z‖ ≤ cost m F R * ‖z‖ := by
  have h1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast hm)
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F)
    (C := cost m F R) (fun x _ => h1.differentiable one_ne_zero x)
    (fun x hx => by
      rw [← norm_iteratedFDeriv_one]
      refine (M_le hF hm (R := R) (by simpa using hx)).trans ?_
      simpa using cost_le F hR one_pos hm)
    (convex_closedBall (0 : Space k) R) (Metric.mem_closedBall_self hR.le)
    (show z ∈ Metric.closedBall (0 : Space k) R by simpa using hz)
  simpa [h0] using h

lemma order_est (d k l m a : ℕ) (hm : 1 ≤ m) (ha : a ≤ m) (P : ℝ) (hp : 1 < P)
    [Fact (1 ≤ ENNReal.ofReal P)] :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (R : ℝ), 0 < R → ∀ (F : Space k → Space l),
      ContDiff ℝ m F → F 0 = 0 → ∀ (u : VS d k m (ENNReal.ofReal P))
      (f : Space d → Space k), ContDiff ℝ ∞ f → f =ᵐ[volume] vectorUnderlying u →
      (∀ x, ‖f x‖ ≤ R) → ∀ b : Fin a → Fin d,
      eLpNorm (D (F ∘ f) b) (ENNReal.ofReal P) volume ≤
        ENNReal.ofReal (A * cost m F R * vectorSobolevNorm u) := by
  rcases Nat.eq_zero_or_pos a with rfl|h
  · refine ⟨1, zero_le_one, ?_⟩
    intro R hR F hF h0 u f hf hu hb b
    have he : D (F ∘ f) b = F ∘ f := by funext x; simp [D]
    rw [he, one_mul, ENNReal.ofReal_mul (cost_nonneg m F hR)]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := f)
      (hF.continuous.comp hf.continuous).aestronglyMeasurable
      (ae_of_all _ fun x => zero_bound hm hF h0 hR (hb x)) _).trans ?_
    rw [eLpNorm_congr_ae hu]
    exact mul_le_mul_right (input_bound u (zeroSobolevIndex d m)) _
  obtain ⟨A, hA, hh⟩ := positive d k l m a h ha P hp
  refine ⟨A, hA, ?_⟩
  intro R hR F hF _ u f hf hu hb b
  exact hh R _ hR (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    F hF f hf hb (input_control hf u hu ha) b

end JointAnalysis.AN11.Composition

namespace JointAnalysis.AN11
open JointAnalysis.AN11.Composition

theorem smoothIntegerComposition : Expected.smoothIntegerComposition := by
  intro d k l m hm P hp
  have : Fact (1 ≤ ENNReal.ofReal P) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  choose A hA hh using fun α : SobolevIndex d m =>
    order_est d k l m α.val.card hm α.property P hp
  have hs : 0 ≤ ∑ α, A α := Finset.sum_nonneg fun α _ => hA α
  refine ⟨(∑ α, A α) + 1, by positivity, ?_⟩
  intro _ R hR F hF h0 u f hf hu hb
  have hc := cost_nonneg m F hR
  have hn : 0 ≤ vectorSobolevNorm u := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  obtain ⟨v, hv, hvn⟩ := graph (p := ENNReal.ofReal P) (hF.comp (hf.of_le (by simp)))
    (fun α => A α * cost m F R * vectorSobolevNorm u)
    (fun α => mul_nonneg (mul_nonneg (hA α) hc) hn)
    (fun α => hh α R hR F hF h0 u f hf hu (range_bound hf.continuous hR hb))
  refine ⟨v, hv, hvn.trans ?_⟩
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) hc) hn

end JointAnalysis.AN11
