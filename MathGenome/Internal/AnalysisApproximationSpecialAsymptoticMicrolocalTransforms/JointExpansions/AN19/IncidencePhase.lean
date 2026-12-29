import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.IncidencePhase
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Distributions.ProperSupportConvolution
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_04
noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped Real ContDiff
namespace JointExpansions.AN19.Incidence
open private existsCut zoomSupport from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
open ExpandedFA.Distributions.ProperSupportConvolution (pullbackCLM)
variable {l n d : ℕ}

theorem inversion_conditional : Expected.inversion := by
  intro χ hc v
  let s := v.hasCompactSupport.toSchwartzMap v.contDiff
  obtain ⟨_,⟨g,hg⟩,_,hi,_⟩ := FourierScale.schwartz s
  rw [← hg] at hi
  have hv : (∫ t : E 1, g t) = v 0 := by
    simpa [fourier, dot, euclideanVolume] using! congrFun hi 0
  obtain ⟨B,hB⟩ := hc.2.1.exists_bound_of_continuous hc.1.continuous
  have lim : Tendsto (fun ε : ℝ => ∫ t : E 1, g t * χ (ε • t)) (𝓝[>] 0) (𝓝 (∫ t : E 1, g t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖g t‖ * B)
    · exact Eventually.of_forall fun ε =>
        (g.continuous.mul (hc.1.continuous.comp ((continuous_const (y := ε)).smul continuous_id))).aestronglyMeasurable
    · exact Eventually.of_forall fun ε => ae_of_all _ fun t => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
    · exact g.integrable.norm.mul_const _
    · filter_upwards with t
      have ht : Tendsto (fun ε : ℝ => ε • t) (𝓝[>] 0) (𝓝 0) := by
        simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).smul (tendsto_const_nhds (x := t))
      exact tendsto_const_nhds.congr' ((ht.eventually hc.2.2).mono fun ε h => by simp [h])
  rw [hv] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  let f := fun x t : E 1 => Complex.exp (Complex.I * ↑(t 0 * x 0)) * χ (ε • t) * v x
  have hχ := hc.1.continuous
  have hv' := v.continuous
  have hf : Integrable (Function.uncurry f) (volume.prod volume) := by
    apply Continuous.integrable_of_hasCompactSupport
    · unfold Function.uncurry f
      fun_prop
    apply HasCompactSupport.of_support_subset_isCompact
      (v.hasCompactSupport.isCompact.prod (zoomSupport hc.2.1 (show 0 < ε from hε).ne').isCompact)
    rintro ⟨x,t⟩ h
    change Complex.exp _ * χ (ε • t) * v x ≠ 0 at h
    exact ⟨subset_closure (show v x ≠ 0 from right_ne_zero_of_mul h),
      subset_closure (show χ (ε • t) ≠ 0 from right_ne_zero_of_mul (left_ne_zero_of_mul h))⟩
  unfold delta
  simp only [mul_assoc ((2 * (π : ℂ))⁻¹), ← integral_mul_const, integral_const_mul]
  have he := integral_integral_swap (f := f) hf
  unfold f at he
  rw [he, hg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [inverseFourier, pow_one, euclideanVolume, mul_assoc, ← integral_mul_const]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have hd : dot t x = t 0 * x 0 := by simp [dot,PiLp.inner_apply,RCLike.inner_apply,mul_comm]
  rw [hd, mul_comm (s x)]; rfl

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {U : Set A} {F : A → ℝ}

private def ph (F : A → ℝ) (q : A × E 1) := q.2 0 * F q.1

private lemma nonzero {t : E 1} (h : t ≠ 0) : t 0 ≠ 0 := by
  intro he
  apply h
  ext j
  fin_cases j
  exact he

private lemma crit (ho : IsOpen U) (hs : ContDiffOn ℝ ∞ F U) (j : Fin 1)
    (q : A × E 1) (hq : q.1 ∈ U) : phasePartial (ph F) j q = F q.1 := by
  have h := (hs.contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp)
  let L : A × E 1 →L[ℝ] ℝ := (EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ A _)
  have hd := (L.hasFDerivAt (x := q)).mul (h.hasFDerivAt.comp q (hasFDerivAt_fst))
  unfold phasePartial
  rw [show fderiv ℝ (ph F) q = _ from hd.fderiv]
  fin_cases j
  simp [L]

private lemma nd (ho : IsOpen U) (hs : ContDiffOn ℝ ∞ F U)
    (hr : ∀ z ∈ U, F z = 0 → fderiv ℝ F z ≠ 0) :
    NondegeneratePhase (U ×ˢ {t : E 1 | t ≠ 0}) (ph F) := by
  refine ⟨⟨⟨ho.prod isClosed_singleton.isOpen_compl, fun q hq =>
    ⟨hq.2,fun r hr => ⟨hq.1,smul_ne_zero hr.ne' hq.2⟩⟩⟩,?_,?_⟩,?_⟩
  · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd).contDiffOn).mul
      (hs.comp contDiffOn_fst (fun _ h => h.1))
  · intro q _ r _
    simp [ph,mul_assoc]
  intro q hq
  have hm := hq.1.1
  have he := hr q.1 hm ((crit ho hs 0 q hm).symm.trans (hq.2 0))
  have hf := (hs.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)
  constructor
  · rw [linearIndependent_unique_iff]
    have eq : phasePartial (ph F) default =ᶠ[𝓝 q] F ∘ Prod.fst := by
      filter_upwards [continuousAt_fst.preimage_mem_nhds (ho.mem_nhds hm)] with p hp
      exact crit ho hs _ _ hp
    rw [eq.fderiv_eq, (hf.hasFDerivAt.comp q hasFDerivAt_fst).fderiv]
    intro hz
    apply he
    ext z
    exact DFunLike.congr_fun hz (z,0)
  · change fderiv ℝ (fun y => q.2 0 * F y) q.1 ≠ 0
    rw [(hf.hasFDerivAt.const_mul (q.2 0)).fderiv]
    exact smul_ne_zero (nonzero hq.1.2) he
end
open private partialSmooth from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : A → ℂ}

private lemma smoothPart (hg : ContDiff ℝ ∞ g) (v : List A) :
    ContDiff ℝ ∞ (partials v g) :=
  contDiffOn_univ.mp (partialSmooth isOpen_univ hg.contDiffOn v)

private lemma compactPart (hg : HasCompactSupport g) (v : List A) :
    HasCompactSupport (partials v g) := by
  induction v with
  | nil => exact hg
  | cons a v ih =>
    exact ih.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ a)

private lemma compactSymbol {a : A × E 1 → ℂ} (ha : ContDiff ℝ ∞ a)
    (hk : HasCompactSupport a) (U : Set A) (m : ℝ) : phaseSymbol U m a := by
  refine ⟨ha.contDiffOn,fun K _ _ v w => ?_⟩
  let L := v.map (fun x => (x,(0 : E 1))) ++ w.map (fun t => ((0 : A),t))
  let b := fun q : A × E 1 => (rho q.2) ^ (m - w.length)
  have hp (q) : 0 < b q := by unfold b rho; positivity
  have hc : Continuous b := by
    apply Continuous.rpow_const
    · unfold rho; fun_prop
    · intro q; left; unfold rho; positivity
  obtain ⟨C,hC⟩ := ((compactPart hk L).mul_right (f' := fun q => (b q : ℂ)⁻¹)).exists_bound_of_continuous
    ((smoothPart ha L).continuous.mul ((Complex.continuous_ofReal.comp hc).inv₀ fun q => Complex.ofReal_ne_zero.mpr (hp q).ne'))
  refine ⟨max C 0, le_max_right _ _,fun q _ => ?_⟩
  have h := (hC q).trans (le_max_left C 0)
  simp only [Pi.mul_apply,norm_div,Complex.norm_real, Real.norm_of_nonneg (hp q).le,
    ← div_eq_mul_inv] at h
  exact (div_le_iff₀ (hp q)).mp h

private lemma liftPart (hg : ContDiff ℝ ∞ g) (v : List (A × E 1)) :
    partials v (fun q => g q.1) = fun q => partials (v.map Prod.fst) g q.1 := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    funext q
    change fderiv ℝ (partials v _) q a = _
    rw [ih, show fderiv ℝ (fun p : A × E 1 => partials (v.map Prod.fst) g p.1) q = _ from
      (((smoothPart hg _).differentiable (by simp) q.1).hasFDerivAt.comp q hasFDerivAt_fst).fderiv]
    rfl

private lemma flatSymbol (hg : ContDiff ℝ ∞ g) (U : Set A) :
    phaseSymbol (N := 1) U 0 (fun q => g q.1) := by
  refine ⟨(hg.comp contDiff_fst).contDiffOn,fun K _ hk v w => ?_⟩
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (smoothPart hg v).continuous.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun q hq => ?_⟩
  rw [liftPart hg,List.map_append,List.map_map,List.map_map]
  cases w with
  | nil =>
    simpa [Function.comp_def] using (hC q.1 hq.1).trans (le_max_left C 0)
  | cons t w =>
    have hz : partials (v ++ (0 : A) :: w.map (fun _ => (0 : A))) g = 0 := by
      clear hC
      induction v with
      | nil => funext x; simp [partials]
      | cons x v ih =>
        funext z
        change fderiv ℝ (partials (v ++ _) g) z x = 0
        rw [ih]; simp
    rw [show Prod.fst ∘ (fun x : A => (x,(0 : E 1))) = id from rfl, List.map_id]
    change ‖partials (v ++ (0 : A) :: w.map (fun _ => (0 : A))) g q.1‖ ≤ _
    rw [hz,Pi.zero_apply,norm_zero]
    unfold rho; positivity

private lemma classicalFlat (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) (U : Set A) :
    classicalPhaseAmplitude (N := 1) U 0 (fun q => g q.1) := by
  obtain ⟨χ,hχ⟩ := existsCut 1
  refine ⟨flatSymbol hg U,fun t => 1 - χ t,fun j q => if j = 0 then g q.1 else 0,
    ⟨contDiff_const.sub hχ.1,?_,?_⟩,?_,?_⟩
  · filter_upwards [hχ.2.2] with t ht; simp [ht]
  · obtain ⟨R,hR⟩ := hχ.2.1.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
    exact ⟨R,fun t ht => by dsimp; rw [image_eq_zero_of_notMem_tsupport (fun h => ht.not_ge (hR t h)),sub_zero]⟩
  · intro j
    by_cases h : j = 0
    · subst j; simp; exact (hg.comp contDiff_fst).contDiffOn
    · simp [h,contDiffOn_const]
  intro k h
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_range,h,ite_true]
  simp_rw [show ∀ a b : ℂ, a - (1-b)*a = a*b from fun a b => by ring]
  apply compactSymbol ((hg.comp contDiff_fst).mul (hχ.1.comp contDiff_snd))
  apply HasCompactSupport.of_support_subset_isCompact (hk.isCompact.prod hχ.2.1.isCompact)
  exact fun q hq => ⟨subset_closure (show g q.1 ≠ 0 from left_ne_zero_of_mul hq),
    subset_closure (show χ q.2 ≠ 0 from right_ne_zero_of_mul hq)⟩
end

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {U : Set A} {g : A → ℂ}

private lemma angular (hk : HasCompactSupport g) (hu : tsupport g ⊆ U) :
    angularLocalization (U ×ˢ {t : E 1 | t ≠ 0}) (fun q => g q.1) := by
  refine ⟨_,hk.isCompact.prod (isCompact_sphere (0 : E 1) 1),?_,?_⟩
  · rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨hu hx,fun h => by simp [show t = 0 from h] at ht⟩
  intro q hq hn
  have hs : tsupport (fun p : A × E 1 => g p.1) ⊆ Prod.fst ⁻¹' tsupport g :=
    closure_minimal (fun _ h => subset_closure h) ((isClosed_tsupport _).preimage continuous_fst)
  exact ⟨show q.1 ∈ tsupport g from hs hq,by simp [norm_smul, norm_ne_zero_iff.mpr hn]⟩

private lemma factor (d : ℕ) : phaseFactor d 1 ≠ 0 := by
  unfold phaseFactor; apply Complex.ofReal_ne_zero.mpr; positivity

private def coeff (d : ℕ) (g : A → ℂ) (z : A) :=
  ((2 * (π : ℂ))⁻¹ / phaseFactor d 1) * g z

omit [NormedSpace ℝ A] in
private lemma coeffSupport (d : ℕ) (g : A → ℂ) : tsupport (coeff d g) ⊆ tsupport g :=
  closure_mono fun _ h => right_ne_zero_of_mul h

private lemma cutoff [FiniteDimensional ℝ A] (F : A → ℝ) (g : A → ℂ)
    (χ : E 1 → ℂ) (ε : ℝ) (z : A) :
    phaseCutoffKernel (ph F) (fun q => coeff (Module.finrank ℝ A) g q.1) χ ε z =
      delta χ ε (F z) * g z := by
  unfold phaseCutoffKernel ph coeff delta euclideanVolume
  simp only [← integral_const_mul, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  have hn := factor (Module.finrank ℝ A)
  field_simp
end

private lemma weighted {V : Opens (Z l n)} {F : Z l n → ℝ}
    (hf : ContDiffOn ℝ ∞ F V) (hr : ∀ z ∈ V, F z = 0 → fderiv ℝ F z ≠ 0)
    (g : Z l n → ℂ) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    (hu : tsupport g ⊆ V) :
    ∃ K : TestFunction (⊤ : Opens (Z l n)) ℂ ⊤ →L[ℂ] ℂ,
      ∀ χ, FrequencyCutoff χ → ∀ v : TestFunction (⊤ : Opens (Z l n)) ℂ ⊤,
        Tendsto (fun ε => ∫ z, delta χ ε (F z) * g z * v z) (𝓝[>] 0) (𝓝 (K v)) := by
  let u : E (l+n) ≃ₗᵢ[ℝ] WithLp 2 (Z l n) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℝ))
  let e := u.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ (E l) (E n))
  have he : MeasurePreserving e := (WithLp.volume_preserving_ofLp _ _).comp u.measurePreserving
  let U := e ⁻¹' (V : Set (Z l n))
  have ho : IsOpen U := V.isOpen.preimage e.continuous
  have hs : ContDiffOn ℝ ∞ (F ∘ e) U := hf.comp e.contDiff.contDiffOn (fun _ h => h)
  have hd : ∀ z ∈ U, (F ∘ e) z = 0 → fderiv ℝ (F ∘ e) z ≠ 0 := by
    intro z hz h
    rw [fderiv_comp z ((hf.contDiffAt (V.isOpen.mem_nhds hz)).differentiableAt (by simp))
      e.differentiableAt,ContinuousLinearEquiv.fderiv]
    intro hn
    apply hr _ hz h
    apply ContinuousLinearMap.ext; intro y
    simpa using DFunLike.congr_fun hn (e.symm y)
  let a := coeff (Module.finrank ℝ (E (l+n))) (g ∘ e)
  have ha : ContDiff ℝ ∞ a := contDiff_const.mul (hg.comp e.contDiff)
  have hc : HasCompactSupport a := (hk.comp_homeomorph e.toHomeomorph).isCompact.of_isClosed_subset
    (isClosed_tsupport _) (coeffSupport _ _)
  have haU : tsupport a ⊆ U := (coeffSupport _ _).trans
    (closure_minimal (s := Function.support (g ∘ e)) (t := e ⁻¹' tsupport g)
      (fun _ h => subset_closure h) ((isClosed_tsupport _).preimage e.continuous) |>.trans
        (Set.preimage_mono hu))
  obtain ⟨K,hK,_⟩ := Shells.convergence (U := ⊤) (μ := 0) (a := fun q => a q.1)
    ⟨fun _ _ => ⟨trivial,trivial⟩,nd ho hs hd,angular hc haU,flatSymbol ha _,by simp⟩
  refine ⟨K.comp (pullbackCLM e),fun χ hχ v => (hK χ hχ (pullbackCLM e v)).congr' ?_⟩
  filter_upwards with ε
  simp only [a,cutoff]
  exact he.integral_comp e.toHomeomorph.measurableEmbedding
    (fun z => delta χ ε (F z) * g z * v z)

private lemma pullback {V : Opens (Z l n)} {F : Z l n → ℝ}
    (hf : ContDiffOn ℝ ∞ F V) (hr : ∀ z ∈ V, F z = 0 → fderiv ℝ F z ≠ 0) :
    ∃ D, Pullback V F D := by
  have localLimit (L : Compacts (Z l n)) (hl : (L : Set (Z l n)) ⊆ V) :
      ∃ K : TestFunction (⊤ : Opens (Z l n)) ℂ ⊤ →L[ℂ] ℂ,
        ∀ χ, FrequencyCutoff χ → ∀ v : TestFunction (⊤ : Opens (Z l n)) ℂ ⊤,
          tsupport v ⊆ L →
          Tendsto (fun ε => ∫ z, delta χ ε (F z) * v z) (𝓝[>] 0) (𝓝 (K v)) := by
    obtain ⟨P,hP,hLP,hc⟩ := exists_isOpen_superset_and_isCompact_closure L.isCompact
    obtain ⟨Q,hQ,hLQ,hQV⟩ := L.isCompact.exists_isOpen_closure_subset
      (mem_nhdsSet_iff_forall.mpr fun z hz =>
        inter_mem (V.isOpen.mem_nhds (hl hz)) (hP.mem_nhds (hLP hz)))
    obtain ⟨b,hb,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff
      (n := ⊤) hQ L.isCompact.isClosed hLQ
    have sub : tsupport (Complex.ofRealCLM ∘ b) ⊆ closure Q := by
      rw [← hs]; exact tsupport_comp_subset (map_zero _) b
    have hk := hc.of_isClosed_subset (isClosed_tsupport (Complex.ofRealCLM ∘ b))
      (sub.trans (hQV.trans Set.inter_subset_right) |>.trans subset_closure)
    obtain ⟨K,hK⟩ := weighted hf hr _ (Complex.ofRealCLM.contDiff.comp hb) hk
      (sub.trans (hQV.trans Set.inter_subset_left))
    refine ⟨K,fun χ hχ v hv => (hK χ hχ v).congr' ?_⟩
    filter_upwards with ε
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ tsupport v
    · simp [(he z).mp (hv hz)]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  choose K hK using localLimit
  let val := fun v : TestFunction V ℂ ⊤ =>
    K ⟨tsupport v,v.hasCompactSupport⟩ v.tsupport_subset
      ⟨v,v.contDiff,v.hasCompactSupport,Set.subset_univ _⟩
  have lim (χ) (hχ : FrequencyCutoff χ) (v : TestFunction V ℂ ⊤) :
      Tendsto (fun ε => ∫ z, delta χ ε (F z) * v z) (𝓝[>] 0) (𝓝 (val v)) :=
    hK _ v.tsupport_subset χ hχ ⟨v,v.contDiff,v.hasCompactSupport,Set.subset_univ _⟩
      Set.Subset.rfl
  obtain ⟨χ,hχ⟩ := existsCut 1
  refine ⟨TestFunction.limitCLM ℂ val
    (fun L hl => (K L hl).comp (TestFunction.ofSupportedInCLM ℂ (Set.subset_univ _))) ?_,lim⟩
  intro L hl f
  exact tendsto_nhds_unique (lim χ hχ _) (hK L hl χ hχ
    (TestFunction.ofSupportedIn (Set.subset_univ _) f) f.tsupport_subset)

private lemma derivs {F : Z l n → ℝ} {z : Z l n} (h : DifferentiableAt ℝ F z) :
    dy F z = (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ _ _) ∧
    dx F z = (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ _ _) :=
  ⟨(h.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left z.1 z.2)).fderiv,
   (h.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).fderiv⟩

private lemma localReg {F : Z l n → ℝ} {U : Opens (Z l n)} (hf : ContDiffOn ℝ ∞ F U)
    {z : Z l n} (hz : z ∈ U) (hr : regular F z) :
    z ∈ interior {x | regular F x} := by
  have hs := hf.contDiffAt (U.isOpen.mem_nhds hz)
  apply mem_interior_iff_mem_nhds.mpr
  by_cases he : F z = 0
  · have hc := (hs.fderiv_right (m := ∞) (by simp)).continuousAt
    have hy := hc.clm_comp (continuousAt_const (y := ContinuousLinearMap.inl ℝ (E l) (E n)))
    have hx := hc.clm_comp (continuousAt_const (y := ContinuousLinearMap.inr ℝ (E l) (E n)))
    obtain ⟨h1,h2⟩ := hr he
    obtain ⟨d1,d2⟩ := derivs (hs.differentiableAt (by simp))
    rw [d1] at h1
    rw [d2] at h2
    filter_upwards [hy.eventually_ne h1,hx.eventually_ne h2,U.isOpen.mem_nhds hz] with x a b hx
    obtain ⟨e1,e2⟩ := derivs ((hf.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp))
    exact fun _ => ⟨e1.symm ▸ a,e2.symm ▸ b⟩
  · filter_upwards [hs.continuousAt.eventually_ne he] with x hx
    exact fun h => (hx h).elim

private lemma twist {F : Z l n → ℝ} {V : Opens (Z l n)} (hf : ContDiffOn ℝ ∞ F V) :
    twistedRelation (cone V) (phase F) = relation V F := by
  have eq (q : Z l n × E 1) (hq : q.1 ∈ V) :
      ((q.1.1, fderiv ℝ (fun y => phase F ((y,q.1.2),q.2)) q.1.1),
       (q.1.2, -fderiv ℝ (fun x => phase F ((q.1.1,x),q.2)) q.1.2)) =
      ((q.1.1,q.2 0 • dy F q.1),(q.1.2,-(q.2 0 • dx F q.1))) := by
    have h := ((hf.contDiffAt (V.isOpen.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have hy := h.comp (f := fun y => (y,q.1.2)) q.1.1 (hasFDerivAt_prodMk_left q.1.1 q.1.2)
    have hx := h.comp (f := fun x => (q.1.1,x)) q.1.2 (hasFDerivAt_prodMk_right q.1.1 q.1.2)
    have a := (hy.differentiableAt.hasFDerivAt.const_mul (q.2 0)).fderiv
    have b := (hx.differentiableAt.hasFDerivAt.const_mul (q.2 0)).fderiv
    exact Prod.ext (Prod.ext rfl a) (Prod.ext rfl (congrArg Neg.neg b))
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q.1,hq.1.1,(crit V.isOpen hf 0 q hq.1.1).symm.trans (hq.2 0),q.2 0,
      nonzero hq.1.2,(eq q hq.1.1).symm⟩
  · rintro ⟨z,hz,h,t,ht,rfl⟩
    let u : E 1 := WithLp.toLp 2 (fun _ => t)
    have hu : u ≠ 0 := fun he => ht (congrArg (fun a : E 1 => a 0) he)
    exact ⟨(z,u),⟨⟨hz,hu⟩,fun j => (crit V.isOpen hf j (z,u) hz).trans h⟩,eq (z,u) hz⟩

private lemma ord (l n : ℕ) : phaseOrder (l+n) 1 (order l n) = 0 := by
  simp [phaseOrder,order]

private lemma dim (l n : ℕ) : Module.finrank ℝ (Z l n) = l+n := by
  simp [Z,Module.finrank_prod,E]

private lemma sectionTop (hp : Principal.Expected.principal)
    {Y : Opens (E l)} {X : Opens (E n)} {V : Opens (Z l n)} {F : Z l n → ℝ}
    {g : Z l n → ℂ} {K : RectangleTest Y X →L[ℂ] ℂ}
    (h : productPhaseKernel Y X (cone V) (phase F) (order l n) (amp g) K) :
    ∀ χ W Q, Principal.Chart (U := rectangle Y X) (cone V) (phase F) χ W Q →
      Principal.Section K χ W (Principal.generating Q) (order l n)
        (fun p => Conversion.transition (phase F) (Q p) (amp g (Q p))) := by
  intro χ W Q hQ
  obtain ⟨a,ha,b,c,hb,hc,he⟩ := hp h χ W Q hQ
  refine ⟨b,c,hb,hc,?_⟩
  intro p hW
  have ht := ha _ (hQ.2.2.1 p hW).1.1
  simp only [ord,neg_zero,Real.rpow_zero,one_smul] at ht
  have eq : amp g (Q p) = a (Q p) := tendsto_nhds_unique tendsto_const_nhds ht
  dsimp only
  rw [eq]
  exact he hW

private lemma localSymbol {Y : Opens (E l)} {X : Opens (E n)}
    {V : Opens (Z l n)} {F : Z l n → ℝ} {g : Z l n → ℂ}
    {K : RectangleTest Y X →L[ℂ] ℂ}
    (rep : productPhaseKernel Y X (cone V) (phase F) (order l n) (amp g) K)
    {q : Z l n × E 1} (hq : q ∈ criticalSet (cone V) (phase F))
    (ha : amp g q ≠ 0) : LocalNonzero V F g K q := by
  intro P hP hc hqP
  have : Measure.IsAddHaarMeasure (volume : Measure (Z l n)) :=
    inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure (E l)).prod (volume : Measure (E n))))
  obtain ⟨a₀,ht,_,hl⟩ := Principal.localPrincipal rep
  have lim := ht q hq.1
  simp only [dim,ord,neg_zero,Real.rpow_zero,one_smul] at lim
  have top : amp g q = a₀ q := tendsto_nhds_unique tendsto_const_nhds lim
  obtain ⟨Γ,hΓ,a,L,hL,A,b₀,_,hb,cover,reads,formula⟩ := hl q hq P hP hc hqP
  obtain ⟨p,hp,he⟩ := cover q ⟨hL.2.1,hq.2⟩
  refine ⟨Γ,hΓ,a,L,hL,A,p,hp,he,reads,?_⟩
  intro σ hσ
  have eq := formula σ hσ p hp
  rw [he,hb,← top] at eq
  refine ⟨eq,?_⟩
  rw [eq,Principal.Frame.linear]
  exact mul_ne_zero (A.frame p hp).ne ha

theorem incidence_conditional (hp : Principal.Expected.principal) : Expected.incidence := by
  intro l n Y X F w b c hf hw hk hu hr hb pb hc pc g
  let V : Opens (Z l n) := rectangle Y X ⊓ ⟨interior {z | regular F z},isOpen_interior⟩
  have hv : tsupport w ⊆ V := fun z hz => ⟨hu hz,localReg hf (hu hz) (hr z hz)⟩
  have sub : V ≤ rectangle Y X := inf_le_left
  have reg (z) (hz : z ∈ V) : regular F z := interior_subset hz.2
  have hs : ContDiffOn ℝ ∞ F V := hf.mono sub
  have hn (z) (hz : z ∈ V) (he : F z = 0) : fderiv ℝ F z ≠ 0 := by
    intro h
    apply (reg z hz he).1
    rw [(derivs ((hs.contDiffAt (V.isOpen.mem_nhds hz)).differentiableAt (by simp))).1,h]
    rfl
  have gs : tsupport g ⊆ tsupport w := tsupport_mul_subset_left
  have gk : HasCompactSupport g := hk.isCompact.of_isClosed_subset (isClosed_tsupport _) gs
  have gg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport g
    · have h := hu (gs hz)
      have b' := (hb.contDiffAt (Y.isOpen.mem_nhds h.1)).comp z contDiffAt_fst
      have c' := (hc.contDiffAt (X.isOpen.mem_nhds h.2)).comp z contDiffAt_snd
      have hpos := mul_pos (pb _ h.1) (pc _ h.2)
      exact (hw.contDiffAt ((rectangle Y X).isOpen.mem_nhds h)).mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp z ((b'.mul c').sqrt hpos.ne'))
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)
  obtain ⟨D,hD⟩ := pullback hs hn
  obtain ⟨L,hL⟩ := weighted hs hn g gg gk (gs.trans hv)
  let K : RectangleTest Y X →L[ℂ] ℂ := L.comp (TestFunction.monoCLM ℂ)
  have lim (χ) (hχ : FrequencyCutoff χ) (v : RectangleTest Y X) :
      Tendsto (fun ε => ∫ z, delta χ ε (F z) * g z * v z) (𝓝[>] 0) (𝓝 (K v)) := by
    apply (hL χ hχ (TestFunction.monoCLM ℂ v)).congr'
    filter_upwards with ε
    simp [TestFunction.monoCLM_apply]
  have ka : HasCompactSupport (coeff (l+n) g) :=
    gk.isCompact.of_isClosed_subset (isClosed_tsupport _) (coeffSupport _ _)
  have rep : productPhaseKernel Y X (cone V) (phase F) (order l n) (amp g) K := by
    refine ⟨fun _ h => ⟨sub h.1,trivial⟩,nd V.isOpen hs hn,
      angular ka ((coeffSupport _ _).trans (gs.trans hv)),?_,?_⟩
    · rw [dim,ord]
      exact classicalFlat (contDiff_const.mul gg) ka _
    intro χ hχ v
    apply (lim χ hχ v).congr'
    filter_upwards with ε
    apply integral_congr_ae
    filter_upwards with z
    have h := cutoff F g χ ε z
    rw [dim] at h
    exact congrArg (fun a => a * v z) h.symm
  refine ⟨V,hv,sub,reg,D,K,hD,?_,rep,twist hs,?_,sectionTop hp rep⟩
  · intro v
    let u : TestFunction V ℂ ⊤ := ⟨fun z => g z * v z, gg.mul v.contDiff,
      gk.mul_right,tsupport_mul_subset_left.trans (gs.trans hv)⟩
    refine ⟨u,fun _ => rfl,?_⟩
    obtain ⟨χ,hχ⟩ := existsCut 1
    apply tendsto_nhds_unique (lim χ hχ v)
    apply (hD χ hχ u).congr'
    filter_upwards with ε
    apply integral_congr_ae
    filter_upwards with z
    exact (mul_assoc _ _ _).symm
  intro q hq hne
  have h := sub hq.1.1
  have hpos := mul_pos (pb _ h.1) (pc _ h.2)
  have ha : amp g q ≠ 0 := mul_ne_zero
    (div_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) (factor _))
    (mul_ne_zero hne (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'))
  refine ⟨ha,localSymbol rep hq ha,fun hj => mul_ne_zero (mul_ne_zero ha (Complex.exp_ne_zero _))
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ?_).ne')⟩
  exact inv_pos.mpr (abs_pos.mpr hj)

end JointExpansions.AN19.Incidence

theorem _root_.«JointExpansions».«AN19».«Incidence».«incidence» : _root_.«JointExpansions».«AN19».«Incidence».«Expected».«incidence» :=
  @_root_.«JointExpansions».«AN19».«Incidence».«incidence_conditional» (@_root_.«JointExpansions».«AN19».«Principal».«principal»)
theorem _root_.«JointExpansions».«AN19».«Incidence».«inversion» : _root_.«JointExpansions».«AN19».«Incidence».«Expected».«inversion» :=
  @_root_.«JointExpansions».«AN19».«Incidence».«inversion_conditional»
