import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FixedFiberExpansion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SymbolStationary
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open Complex MeasureTheory Filter
open scoped Real ContDiff Topology
namespace JointExpansions.AN19.FixedFiberExpansion
open JointExpansions.AN15 SymbolStationary

variable {P X F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n e : ℕ}

private lemma sliceBound {f : X → F} (hf : ContDiff ℝ ∞ f)
    (g : P →L[ℝ] X) (hg : ∀ p, ‖g p‖ ≤ ‖p‖) (x : X) (p : P) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun q => f (g q + x)) p‖ ≤
    ‖iteratedFDeriv ℝ j f (g p + x)‖ := by
  change ‖iteratedFDeriv ℝ j ((fun q => f (q+x)) ∘ g) p‖ ≤ _
  rw [g.iteratedFDeriv_comp_right (f := fun q => f (q+x)) (hf.comp (contDiff_id.add contDiff_const)) p (by simp),
    iteratedFDeriv_comp_add_right]
  refine le_trans (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (g.opNorm_le_bound zero_le_one fun p => by simpa using hg p))

private def dp (f : P × X → F) (q : P × X) :=
  (fderiv ℝ f q).comp (ContinuousLinearMap.inl ℝ P X)

private lemma dpData {f : P × X → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dp f) ∧ tsupport (dp f) ⊆ tsupport f := by
  refine ⟨(hf.fderiv_right (by simp)).clm_comp contDiff_const,
    closure_minimal ?_ (isClosed_tsupport _)⟩
  intro q hq
  by_contra h
  exact hq (by simp [dp,fderiv_of_notMem_tsupport ℝ h])

section Integration
variable [MeasureSpace X] [BorelSpace X] [IsFiniteMeasureOnCompacts (volume : Measure X)]
  {f : P × X → F}

omit [NormedSpace ℝ P] [NormedSpace ℝ X] [NormedSpace ℝ F] in
private lemma sliceInt (hf : Continuous f) (hc : HasCompactSupport f) (p : P) :
    Integrable (fun x => f (p,x)) := by
  apply (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_snd)
  exact fun x hx => ⟨(p,x), subset_tsupport f hx, rfl⟩

private lemma diffInt [CompleteSpace F] (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (p : P) :
    HasFDerivAt (fun q => ∫ x, f (q,x)) (∫ x, dp f (p,x)) p := by
  obtain ⟨hd,hs⟩ := dpData hf
  have hk : HasCompactSupport (dp f) := hc.isCompact.of_isClosed_subset isClosed_closure hs
  obtain ⟨C,hC⟩ := hd.continuous.bounded_above_of_compact_support hk
  let T := Prod.snd '' tsupport f
  have ht : IsCompact T := hc.isCompact.image continuous_snd
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun q x => f (q,x))
    (F' := fun q x => dp f (q,x)) (bound := T.indicator fun _ => C)
    (Filter.univ_mem) (.of_forall fun q => (sliceInt hf.continuous hc q).aestronglyMeasurable)
    (sliceInt hf.continuous hc p) (sliceInt hd.continuous hk p).aestronglyMeasurable
    (.of_forall fun x q _ => ?_) ((integrable_indicator_iff ht.measurableSet).mpr
      (integrableOn_const ht.measure_lt_top.ne)) (.of_forall fun x q _ => ?_)
  · by_cases h : x ∈ T
    · rw [Set.indicator_of_mem h]
      exact hC _
    · rw [Set.indicator_of_notMem h, image_eq_zero_of_notMem_tsupport
        (show (q,x) ∉ tsupport (dp f) from fun hh => h ⟨_,hs hh,rfl⟩), norm_zero]
  · exact (hf.differentiable (by simp) (q,x)).hasFDerivAt.comp q (hasFDerivAt_prodMk_left q x)

private lemma smoothInt [CompleteSpace F] (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (fun p => ∫ x, f (p,x)) := by
  rw [contDiff_infty]
  intro j
  induction j generalizing F with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun p => (diffInt hf hc p).continuousAt)
  | succ j ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun p => (diffInt hf hc p).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun p => ∫ x, f (p,x)) = _ from funext fun p => (diffInt hf hc p).fderiv]
    exact ih (dpData hf).1 (hc.isCompact.of_isClosed_subset isClosed_closure (dpData hf).2)
private lemma fiberBound [CompleteSpace F] {T : Set X} (ht : IsCompact T) (j : ℕ) {K : Set P} {f : P × X → F}
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ K ×ˢ T) (hk : IsCompact K)
    (y : P) (C : ℝ)
    (hb : ∀ t ∈ T, ‖iteratedFDeriv ℝ j (fun x => f (x,t)) y‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (fun x => ∫ t, f (x,t)) y‖ ≤ C * volume.real T := by
  have hc : HasCompactSupport f := (hk.prod ht).of_isClosed_subset (isClosed_tsupport _) hs
  induction j generalizing F with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at hb ⊢
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := T) (by
      intro t h
      exact image_eq_zero_of_notMem_tsupport (fun h' => h (hs h').2))]
    exact norm_setIntegral_le_of_norm_le_const ht.measure_lt_top hb
  | succ j ih =>
    obtain ⟨hd,hk'⟩ := dpData hf
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun x => ∫ t, f (x,t)) =
      (fun x => ∫ t, dp f (x,t)) from funext fun x => (diffInt hf hc x).fderiv]
    have sub : tsupport (dp f) ⊆ K ×ˢ T := by
      apply Set.Subset.trans _ hs
      apply closure_minimal _ (isClosed_tsupport _)
      intro p hp
      by_contra h
      exact hp (by simp [dp,fderiv_of_notMem_tsupport ℝ h])
    refine ih hd sub ?_ (hc.isCompact.of_isClosed_subset isClosed_closure hk')
    intro t ht'
    have he : (fun x => dp f (x,t)) = fderiv ℝ (fun x => f (x,t)) := by
      funext x
      exact ((hf.differentiable (by simp) (x,t)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left x t)).fderiv.symm
    rw [he,norm_iteratedFDeriv_fderiv]
    exact hb t ht'
end Integration

private abbrev Rad := Set.Ici (1 : ℝ)
private def chart (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Chart (Rad × P) P where
  R s := s.1
  lower s := s.1.property
  radial _ := false
  path v s t := (s.1,s.2 + t • v)
  interval _ _ := Set.univ
  start := by simp
  mem := by simp
  convex _ _ := convex_univ
  speed _ s _ _ := (hasDerivAt_const _ (s.1.val)).hasDerivWithinAt

private def jet (f : P × E n → ℂ) : List P → P × E n → ℂ
  | [] => f
  | v :: w => fun q => fderiv ℝ (jet f w) q (v,0)

private lemma jetData {f : P × E n → ℂ} (hf : ContDiff ℝ ∞ f) (w : List P) :
    ContDiff ℝ ∞ (jet f w) ∧ tsupport (jet f w) ⊆ tsupport f := by
  induction w with
  | nil => exact ⟨hf,Set.Subset.rfl⟩
  | cons v w ih =>
    refine ⟨(ih.1.fderiv_right (by simp)).clm_apply contDiff_const,
      Set.Subset.trans (closure_minimal ?_ (isClosed_tsupport _)) ih.2⟩
    intro q hq
    by_contra h
    exact hq (by simp [jet,fderiv_of_notMem_tsupport ℝ h])

private lemma amp {f : P × E n → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Amplitude (chart P) (Prod.snd '' tsupport f)
      (fun w s y => jet f w (s.2,y)) := by
  refine ⟨hc.isCompact.image continuous_snd,fun w s =>
    (jetData hf w).1.comp (contDiff_const.prodMk contDiff_id),?_,?_,?_⟩
  · intro w s
    exact closure_minimal (fun y h => ⟨(s.2,y),(jetData hf w).2
      (subset_tsupport _ h),rfl⟩) (hc.isCompact.image continuous_snd).isClosed
  · intro w m
    have hk : HasCompactSupport (jet f w) :=
      hc.isCompact.of_isClosed_subset isClosed_closure (jetData hf w).2
    obtain ⟨B,hB,h⟩ := hk.exists_bound_iteratedFDeriv (jetData hf w).1 m
    refine ⟨B,hB,fun s i hi y _ => ?_⟩
    have a := sliceBound (jetData hf w).1 (ContinuousLinearMap.inr ℝ P (E n))
      (by simp [Prod.norm_def]) (s.2,0) y i
    simp only [ContinuousLinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero] at a
    exact a.trans (h i hi _)
  · intro y w v s t _
    have a : HasDerivAt (fun u : ℝ => (s.2 + u • v,y)) (v,0) t := by
      simpa using (((hasDerivAt_id' t).smul_const v).const_add s.2).prodMk (hasDerivAt_const t y)
    exact (((jetData hf w).1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t a).hasDerivWithinAt


private lemma uniform [FiniteDimensional ℝ P] {ι : Type} {j : ℕ} (g : ι → P [×j]→L[ℝ] ℂ)
    (h : ∀ v, ∃ C : ℝ, ∀ i, ‖g i v‖ ≤ C) : ∃ C : ℝ, ∀ i, ‖g i‖ ≤ C := by
  let := FiniteDimensional.complete ℝ P
  induction j with
  | zero =>
    obtain ⟨C,hC⟩ := h 0
    exact ⟨C,fun i => (g i).curry0_norm.symm.le.trans (hC i)⟩
  | succ j ih =>
    obtain ⟨C,hC⟩ := banach_steinhaus (g := fun i => (g i).curryLeft)
      (fun x => ih (fun i => (g i).curryLeft x) (fun m => h (Fin.cons x m)))
    exact ⟨C,fun i => (g i).curryLeft_norm.symm.le.trans (hC i)⟩

private lemma jetsBound [FiniteDimensional ℝ P] {r : List P → Rad × P → ℂ} (hr : Jets (chart P) r)
    {l : ℕ} (hb : ∀ w, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, ‖r w s‖ ≤ C * ((chart P).R s ^ l)⁻¹)
    (a : ℂ) {g : ℝ → P → ℂ} (hg : ∀ R ≥ 1, ContDiff ℝ ∞ (g R))
    (he : ∀ (R : Rad) p, g R p = a * r [] (R,p)) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R ≥ 1, ∀ p,
      ‖iteratedFDeriv ℝ j (g R) p‖ ≤ C * R ^ (-(l : ℝ)) := by
  have key (k : ℕ) (v : Fin k → P) : ∃ w, ∀ (R : Rad) p,
      iteratedFDeriv ℝ k (g R) p v = a * r w (R,p) := by
    induction k with
    | zero => exact ⟨[],fun R p => by rw [iteratedFDeriv_zero_apply,he]⟩
    | succ k ih =>
      obtain ⟨w,hw⟩ := ih (Fin.tail v)
      refine ⟨v 0 :: w,fun R p => ?_⟩
      have hd : ContDiff ℝ ∞ (iteratedFDeriv ℝ k (g R)) :=
        (hg R R.property).iteratedFDeriv_right (by simp)
      rw [((hd.differentiable (by simp)) p).iteratedFDeriv_succ_apply_left']
      let F := fun q => iteratedFDeriv ℝ k (g R) q (Fin.tail v)
      have df : DifferentiableAt ℝ F p := by
        unfold F
        have := hd.differentiable (by simp) p
        fun_prop
      have line : HasDerivAt (fun t : ℝ => p + t • v 0) (v 0) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (v 0)).const_add p
      have d := (show HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • v 0) by
        simpa using df.hasFDerivAt).comp_hasDerivAt 0 line
      have b := (hasDerivWithinAt_univ.mp (hr w (v 0) (R,p) 0 trivial)).const_mul a
      apply d.unique
      simpa only [Function.comp_def,F,hw,chart,zero_smul,add_zero] using b
  obtain ⟨C,hC⟩ := uniform (fun s : Rad × P => (s.1.val ^ l) • iteratedFDeriv ℝ j (g s.1) s.2)
    (by
      intro v
      obtain ⟨w,hw⟩ := key j v
      obtain ⟨B,_,hB⟩ := hb w
      refine ⟨‖a‖ * B,fun s => ?_⟩
      have hp : 0 < s.1.val := zero_lt_one.trans_le s.1.property
      rw [smul_apply,hw,norm_smul,norm_mul,Real.norm_of_nonneg (by positivity),
        mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [mul_comm,← le_div_iff₀ (by positivity),div_eq_mul_inv]
      exact hB s)
  refine ⟨max C 0,le_max_right _ _,fun R hR p => ?_⟩
  have hp : 0 < R := zero_lt_one.trans_le hR
  rw [Real.rpow_neg hp.le,Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  have h := hC (⟨R,hR⟩,p)
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hp.le _)] at h
  exact h.trans (le_max_left _ _)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev Dom (P : Type) (n e : ℕ) := P × (E n × E e)
private def phase (H : Mat n) (R : ℝ) (y : E n) :=
  exp (I * R * ↑(dot y (H.toEuclideanLin y)) / 2)
private def scale (n : ℕ) (R : ℝ) := (R / (2 * π)) ^ ((n : ℝ) / 2)
private def osc (H : Mat n) (R : ℝ) (f : Dom P n e → ℂ) (q : Dom P n e) :=
  phase H R q.2.1 * f q
private def tr (H : Mat n) (R : ℝ) (f : Dom P n e → ℂ) (p : P) :=
  scale n R • ∫ z : E n × E e, osc H R f (p,z)
private def avg (f : Dom P n e → ℂ) (q : P × E n) :=
  ∫ t : E e, f (q.1,q.2,t)
private def factor (H : Mat n) :=
  exp (I * π * ↑(hessianSignature H) / 4) / ↑(Real.sqrt |H.det|)
private def coeff (H : Mat n) (f : Dom P n e → ℂ) (j : ℕ) (p : P) :=
  factor H * ((I / 2) ^ j / j.factorial *
    quadraticOpIterate H j (fun y => avg f (p,y)) 0)

variable {f : Dom P n e → ℂ} (H : Mat n)

private lemma oscData (R : ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (osc H R f) ∧ tsupport (osc H R f) ⊆ tsupport f := by
  refine ⟨?_,closure_minimal ?_ (isClosed_tsupport _)⟩
  · unfold osc phase dot
    have h : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := ofRealCLM.contDiff
    have hq : ContDiff ℝ ∞ (fun q : Dom P n e => inner ℝ q.2.1 (H.toEuclideanLin q.2.1)) :=
      by apply ContDiff.inner ℝ; · fun_prop
         exact H.toEuclideanLin.toContinuousLinearMap.contDiff.comp (f := fun q : Dom P n e => q.2.1) (by fun_prop)
    fun_prop
  · intro q h
    by_contra hh
    exact h (by simp [osc,image_eq_zero_of_notMem_tsupport hh])

private lemma trSmooth (R : ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (tr H R f) :=
  (smoothInt (oscData H R hf).1 (hc.isCompact.of_isClosed_subset isClosed_closure
    (oscData H R hf).2)).const_smul _

private lemma avgData (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (avg f) ∧ HasCompactSupport (avg f) := by
  let g := fun q : (P × E n) × E e => f (q.1.1,q.1.2,q.2)
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hk : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hc.isCompact.image (f := fun q => ((q.1,q.2.1),q.2.2)) (by fun_prop))
    exact fun q h => ⟨_,subset_tsupport f (show (q.1.1,q.1.2,q.2) ∈ Function.support f from h),rfl⟩
  refine ⟨smoothInt hg hk, HasCompactSupport.intro (hk.isCompact.image continuous_fst) ?_⟩
  intro q h
  change (∫ t, g (q,t)) = 0
  have hz (t) : g (q,t) = 0 := image_eq_zero_of_notMem_tsupport fun hh => h ⟨_,hh,rfl⟩
  simp [hz]

private lemma qSmooth {b : P × E n → ℂ} (hb : ContDiff ℝ ∞ b) (j : ℕ) :
    ContDiff ℝ ∞ (fun q : P × E n => quadraticOpIterate H j (fun y => b (q.1,y)) q.2) := by
  have part {g : P × E n → ℂ} (hg : ContDiff ℝ ∞ g) (k : Fin n) :
      ContDiff ℝ ∞ (fun q : P × E n => coordPartial k (fun y => g (q.1,y)) q.2) := by
    convert (hg.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := ((0 : P),EuclideanSpace.single k (1 : ℝ)))) using 1
    funext q
    unfold coordPartial
    have h := ((hg.differentiable (by simp) (q.1,q.2)).hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).fderiv
    exact congrArg (fun L : E n →L[ℝ] ℂ => L (EuclideanSpace.single k 1)) h
  induction j with
  | zero => exact hb
  | succ j ih =>
    simp only [quadraticOpIterate,Function.iterate_succ_apply',quadraticOp]
    exact ContDiff.sum fun i _ => ContDiff.sum fun k _ =>
      contDiff_const.mul (part (part ih k) i)

private lemma coeffSmooth (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (j : ℕ) :
    ContDiff ℝ ∞ (coeff H f j) :=
  contDiff_const.mul (contDiff_const.mul
    ((qSmooth H (avgData hf hc).1 j).comp (contDiff_id.prodMk contDiff_const)))

private def wt (R : ℝ) (k : ℕ) := R ^ (-(k : ℝ))
private def poly (a : ℕ → P → ℂ) (l : ℕ) (R : ℝ) :=
  ∑ i ∈ Finset.range l, wt R i • a i

private lemma polySmooth {a : ℕ → P → ℂ} (ha : ∀ i, ContDiff ℝ ∞ (a i)) (l : ℕ) (R : ℝ) :
    ContDiff ℝ ∞ (poly a l R) := by
  unfold poly
  rw [show (∑ i ∈ Finset.range l, wt R i • a i) = fun p => ∑ i ∈ Finset.range l, wt R i • a i p by ext; simp]
  exact ContDiff.sum fun i _ => (ha i).const_smul _

private def Est (j l : ℕ) (g : ℝ → P → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ContDiff ℝ ∞ (g R) ∧
    ∀ p, ‖iteratedFDeriv ℝ j (g R) p‖ ≤ C * wt R l

private lemma fixed [FiniteDimensional ℝ P] (hH : H.IsHermitian) (hd : H.det ≠ 0)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (j l : ℕ) :
    Est j l (fun R => tr H R f - poly (coeff H f) l R) := by
  obtain ⟨ha,hk⟩ := avgData hf hc
  obtain ⟨r,hr,hb,he⟩ := SymbolStationary.expansion (amp ha hk) H hH hd l
  have hg (R : ℝ) (_ : R ≥ 1) := (trSmooth H R hf hc).sub
    (polySmooth (coeffSmooth H hf hc) l R)
  suffices h : ∀ (R : Rad) p, (tr H R f - poly (coeff H f) l R) p = factor H * r [] (R,p) by
    obtain ⟨C,hC,hh⟩ := jetsBound hr hb (factor H) hg h j
    exact ⟨C,hC,(eventually_ge_atTop (1 : ℝ)).mono fun R hR => ⟨hg R hR,hh R hR⟩⟩
  intro R p
  have hp : 0 < R.val := zero_lt_one.trans_le R.property
  have hi := sliceInt (oscData H R hf).1.continuous
    (show HasCompactSupport (osc H R f) from hc.isCompact.of_isClosed_subset isClosed_closure
      (oscData H R hf).2) p
  have eq : (∫ z : E n × E e, osc H R f (p,z)) =
      ∫ y, phase H R y * avg f (p,y) := by
    rw [Measure.volume_eq_prod,integral_prod _ hi]
    simp only [osc,avg,integral_const_mul]
  have hs : scale n R * (2 * π / R.val) ^ ((n : ℝ) / 2) = 1 := by
    unfold scale
    rw [← Real.mul_rpow (by positivity) (by positivity),div_mul_div_cancel₀ (by positivity),
      div_self hp.ne',Real.one_rpow]
  have hs' := congrArg Complex.ofReal hs
  rw [ofReal_mul,ofReal_one] at hs'
  have h := he (R,p)
  simp only [chart,jet] at h
  rw [Pi.sub_apply,tr,eq]
  unfold phase
  rw [h,Complex.real_smul,← mul_assoc,show
      (scale n R : ℂ) * ((↑((2 * π / R.val) ^ ((n : ℝ) / 2) : ℝ) *
      exp (I * π * ↑(hessianSignature H) / 4) / ↑(Real.sqrt |H.det|))) = factor H by
        rw [← mul_div_assoc,← mul_assoc,hs',one_mul]; rfl,
      mul_add,add_sub_right_comm,sub_eq_zero.mpr (show _ = poly (coeff H f) l R p from ?_),zero_add]
  rw [Finset.mul_sum,poly,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,wt,Real.rpow_neg hp.le,Real.rpow_natCast,Complex.real_smul,
    ofReal_inv,ofReal_pow,coeff]
  ring

variable {j l : ℕ} {g b : ℝ → P → ℂ}

private lemma Est.add (hg : Est j l g) (hb : Est j l b) :
    Est j l (fun R => g R + b R) := by
  obtain ⟨C,hC,hg⟩ := hg
  obtain ⟨B,hB,hb⟩ := hb
  refine ⟨C+B,add_nonneg hC hB,?_⟩
  filter_upwards [hg,hb] with R h k
  refine ⟨h.1.add k.1,fun p => ?_⟩
  rw [iteratedFDeriv_add_apply (h.1.of_le (by simp)).contDiffAt
    (k.1.of_le (by simp)).contDiffAt,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.2 p) (k.2 p))

private lemma Est.sum (m : ℕ) (u : ℕ → ℝ → P → ℂ) (hu : ∀ i, Est j l (u i)) :
    Est j l (fun R => ∑ i ∈ Finset.range m, u i R) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    refine ⟨0,le_rfl,.of_forall fun R => ⟨contDiff_const,fun p => ?_⟩⟩
    simp
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (hu m)

private lemma Est.weight (i : ℕ) (hg : Est j (l-i) g) :
    Est j l (fun R => wt R i • g R) := by
  obtain ⟨C,hC,hg⟩ := hg
  refine ⟨C,hC,?_⟩
  filter_upwards [hg,eventually_ge_atTop (1:ℝ)] with R h hR
  have hp : 0 < R := zero_lt_one.trans_le hR
  refine ⟨h.1.const_smul (wt R i),fun p => ?_⟩
  rw [iteratedFDeriv_const_smul_apply (h.1.of_le (by simp)).contDiffAt,norm_smul,
    Real.norm_of_nonneg (show 0 ≤ wt R i by unfold wt; positivity)]
  refine (mul_le_mul_of_nonneg_left (h.2 p) (by unfold wt; positivity)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hC
  unfold wt
  rw [← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hR
  have h' : (l : ℝ) ≤ i + ((l-i : ℕ) : ℝ) := by exact_mod_cast (show l ≤ i + (l-i) by omega)
  linarith

private lemma crude (R : ℝ) (hR : 1 ≤ R) {S : Set (Dom P n e)} (hs : IsCompact S)
    (hf : ContDiff ℝ ∞ f) (hk : tsupport f ⊆ S) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ q, ‖iteratedFDeriv ℝ j ((R ^ ((l+n : ℕ) : ℝ)) • f) q‖ ≤ C) (p : P) :
    ‖iteratedFDeriv ℝ j (tr H R f) p‖ ≤
      C * volume.real (Prod.snd '' S) * wt R l := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨ho,hk'⟩ := oscData H R hf
  have hsub : tsupport (osc H R f) ⊆ (Prod.fst '' S) ×ˢ (Prod.snd '' S) :=
    fun q h => ⟨⟨q,hk (hk' h),rfl⟩,⟨q,hk (hk' h),rfl⟩⟩
  have hco : HasCompactSupport (osc H R f) := hs.of_isClosed_subset isClosed_closure (hk'.trans hk)
  have hscale : 0 ≤ scale n R := by unfold scale; positivity
  unfold tr
  rw [iteratedFDeriv_const_smul_apply'
    ((smoothInt ho hco).of_le (by simp)).contDiffAt,norm_smul,Real.norm_of_nonneg hscale]
  have bound (z : E n × E e) (_ : z ∈ Prod.snd '' S) :
      ‖iteratedFDeriv ℝ j (fun x => osc H R f (x,z)) p‖ ≤ C * wt R (l+n) := by
    have ha : ContDiff ℝ ∞ (fun x => f (x,z)) := hf.comp (contDiff_id.prodMk contDiff_const)
    change ‖iteratedFDeriv ℝ j (fun x => phase H R z.1 • f (x,z)) p‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (ha.of_le (by simp)).contDiffAt,norm_smul,
      show ‖phase H R z.1‖ = 1 by simp [phase,Complex.norm_exp,div_ofNat_re],one_mul]
    have a := sliceBound hf (ContinuousLinearMap.inl ℝ P (E n × E e))
      (by simp [Prod.norm_def]) (0,z) p j
    simp only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,zero_add,add_zero] at a
    refine a.trans ?_
    have h := hb (p,z)
    rw [iteratedFDeriv_const_smul_apply (hf.of_le (by simp)).contDiffAt,norm_smul,
      Real.norm_of_nonneg (by positivity)] at h
    rw [wt,Real.rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact h
  refine (mul_le_mul_of_nonneg_left (fiberBound (hs.image continuous_snd) j ho hsub
    (hs.image continuous_fst) p _ bound) hscale).trans ?_
  rw [show scale n R * (C * wt R (l+n) * volume.real (Prod.snd '' S)) =
    C * volume.real (Prod.snd '' S) * (scale n R * wt R (l+n)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hs' : scale n R ≤ R ^ (n : ℝ) := by
    unfold scale
    refine (Real.rpow_le_rpow (by positivity) (div_le_self hp.le ?_) (by positivity :
      0 ≤ (n : ℝ) / 2)).trans (Real.rpow_le_rpow_of_exponent_le hR (by linarith [(Nat.cast_nonneg (α := ℝ) n)]))
    linarith [Real.two_le_pi]
  refine (mul_le_mul_of_nonneg_right hs' (by unfold wt; positivity)).trans_eq ?_
  rw [wt,wt,← Real.rpow_add hp,Nat.cast_add]
  ring_nf

private def diag (a : ℕ → ℕ → P → ℂ) (k : ℕ) :=
  ∑ i ∈ Finset.range (k+1), a i (k-i)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private lemma triangle (a : ℕ → ℕ → P → ℂ) (R : ℝ) (hp : 0 < R)
    (m l : ℕ) (hm : l ≤ m) :
    (∑ i ∈ Finset.range m, wt R i • poly (a i) (l-i) R) = poly (diag a) l R := by
  induction l with
  | zero => simp [poly]
  | succ l ih =>
    have h (i : ℕ) :
        wt R i • poly (a i) (l+1-i) R = wt R i • poly (a i) (l-i) R +
          (if i < l+1 then wt R l • a i (l-i) else 0) := by
      split
      · have hi : i ≤ l := by omega
        rw [show l+1-i = l-i+1 by omega,poly,Finset.sum_range_succ,smul_add,smul_smul,
          show wt R i * wt R (l-i) = wt R l by
            unfold wt
            rw [← Real.rpow_add hp,Nat.cast_sub hi]
            ring_nf]
        rfl
      · simp [show l+1-i = 0 by omega,show l-i = 0 by omega]
    simp_rw [h]
    rw [Finset.sum_add_distrib,ih (by omega)]
    have he : (∑ i ∈ Finset.range m, if i < l+1 then wt R l • a i (l-i) else 0) =
        ∑ i ∈ Finset.range (l+1), wt R l • a i (l-i) := by
      rw [← Finset.sum_filter,show (Finset.range m).filter (fun i => i < l+1) = Finset.range (l+1) by
        ext i; simp; omega]
    have step : poly (diag a) (l+1) R = poly (diag a) l R + wt R l • diag a l := Finset.sum_range_succ _ _
    rw [he,step,diag,Finset.smul_sum]

private lemma trLinear {a : ℕ → Dom P n e → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hk : ∀ i, HasCompactSupport (a i)) (m : ℕ) (R : ℝ) :
    tr H R (f - poly a m R) = tr H R f -
      ∑ i ∈ Finset.range m, wt R i • tr H R (a i) := by
  funext p
  have hi {u : Dom P n e → ℂ} (hu : ContDiff ℝ ∞ u) (h : HasCompactSupport u) :
      Integrable (fun z => osc H R u (p,z)) :=
    sliceInt (oscData H R hu).1.continuous (h.isCompact.of_isClosed_subset isClosed_closure
      (oscData H R hu).2) p
  let g := fun (i : ℕ) (z : E n × E e) => wt R i • osc H R (a i) (p,z)
  have hg (i) (_ : i ∈ Finset.range m) : Integrable (g i) := (hi (ha i) (hk i)).smul (wt R i)
  have eq : (fun z => osc H R (f - poly a m R) (p,z)) =
      fun z => osc H R f (p,z) - ∑ i ∈ Finset.range m, g i z := by
    funext z
    simp [osc,poly,g,Finset.sum_apply,mul_sub,Finset.mul_sum,mul_left_comm]
  simp only [Pi.sub_apply,tr,Finset.sum_apply,Pi.smul_apply]
  rw [eq,integral_sub (hi hf hc) (integrable_finsetSum _ hg),integral_finsetSum _ hg,
    smul_sub,Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw [integral_smul,smul_comm]

/-- The compact fiber is integrated before applying the fixed quadratic formula.
Use extra input terms to absorb the normalization on the variable residual. -/
theorem expansion : Expected.expansion := by
  intro P _ _ _ n e H hH hd A a S hs hA ha hb
  have hc (i) : HasCompactSupport (a i) :=
    hs.of_isClosed_subset isClosed_closure (ha i).2
  have hC (R) (hR : 1 ≤ R) : HasCompactSupport (A R) :=
    hs.of_isClosed_subset isClosed_closure (hA R hR).2
  let d := fun i => coeff H (a i)
  refine ⟨fun R hR => trSmooth H R (hA R hR).1 (hC R hR),diag d,?_,?_,?_⟩
  · intro k
    rw [show diag d k = fun p => ∑ i ∈ Finset.range (k+1), d i (k-i) p by
      funext p; simp [diag,Finset.sum_apply]]
    exact ContDiff.sum fun i _ => coeffSmooth H (ha i).1 (hc i) _
  · intro p
    simp [diag,d,coeff,quadraticOpIterate,avg,factor]
  intro K _ l j
  let m := l+n
  have hres : Est j l (fun R => tr H R (A R - poly a m R)) := by
    obtain ⟨C,hb'⟩ := hb m j
    refine ⟨max C 0 * volume.real (Prod.snd '' S),by positivity,?_⟩
    filter_upwards [hb',eventually_ge_atTop (1 : ℝ)] with R h hR
    have hf := (hA R hR).1.sub (polySmooth (fun i => (ha i).1) m R)
    have hk : tsupport (A R - poly a m R) ⊆ S := by
      apply closure_minimal _ hs.isClosed
      intro q hq
      by_contra h'
      have hz (i) : a i q = 0 := image_eq_zero_of_notMem_tsupport (fun hh => h' ((ha i).2 hh))
      have hz' : A R q = 0 := image_eq_zero_of_notMem_tsupport (fun hh => h' ((hA R hR).2 hh))
      exact hq (by simp [poly,Finset.sum_apply,hz,hz'])
    exact ⟨trSmooth H R hf (hs.of_isClosed_subset isClosed_closure hk),
      crude H R hR hs hf hk (le_max_right C 0) (fun q => (h q).trans (le_max_left C 0))⟩
  have hsum : Est j l (fun R => ∑ i ∈ Finset.range m,
      wt R i • (tr H R (a i) - poly (d i) (l-i) R)) :=
    Est.sum m (fun i R => wt R i • (tr H R (a i) - poly (d i) (l-i) R))
      (fun i => Est.weight i (fixed H hH hd (ha i).1 (hc i) j (l-i)))
  obtain ⟨C,hC',hh⟩ := hres.add hsum
  refine ⟨C,hC',?_⟩
  filter_upwards [hh,eventually_ge_atTop (1 : ℝ)] with R h hR
  have eq : tr H R (A R - poly a m R) + (∑ i ∈ Finset.range m,
      wt R i • (tr H R (a i) - poly (d i) (l-i) R)) = tr H R (A R) - poly (diag d) l R := by
    rw [trLinear H (hA R hR).1 (hC R hR) (fun i => (ha i).1) hc]
    simp only [smul_sub,Finset.sum_sub_distrib]
    rw [triangle d R (zero_lt_one.trans_le hR) m l (Nat.le_add_right _ _)]
    abel
  rw [eq] at h
  exact fun p _ => h.2 p

end JointExpansions.AN19.FixedFiberExpansion
