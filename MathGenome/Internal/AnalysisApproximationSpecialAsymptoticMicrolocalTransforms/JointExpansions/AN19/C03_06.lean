import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C03_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_03
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_04
noncomputable section
open TopologicalSpace Filter Topology MeasureTheory Set
open scoped ContDiff
namespace JointExpansions.AN19.Divergence
open JointExpansions.AN19.Composition KernelLimit
open private ps rpos from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SummationTail
open private mixedHom from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_03
open private wordFourier invert from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_05
open private pair_ext pair_apply pair_comm times from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
variable {n : ℕ} {U : Opens (E n)} {g : MetricCoeff n} {c : E n → ℂ}
private lemma coeffSmooth (h : Coefficients U g c) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => (g i j x : ℂ)) U :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (h.1 i j)

private lemma expand (h : Coefficients U g c) (u : TestSpace U) {x : E n} (hx : x ∈ U)
    (i j : Fin n) :
    (g i j x : ℂ) * D i (D j u) x + D i (fun t => (g i j t : ℂ)) x * D j u x =
    -dx i (fun t => (g i j t : ℂ) * dx j u t) x := by
  have hd : ContDiff ℝ ∞ (dx j u) :=
    (u.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have dg := ((coeffSmooth h i j).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have du := hd.differentiable (by simp) x
  change _ * (-Complex.I * fderiv ℝ (fun t => -Complex.I * dx j u t) x
    (EuclideanSpace.single i (1:ℝ))) + _ = _
  unfold D
  unfold dx at *
  rw [fderiv_fun_mul (differentiableAt_const _) du,fderiv_fun_mul dg du]
  simp [smul_eq_mul]
  ring_nf
  simp [Complex.I_sq]
  ring

private lemma op_eq (h : Coefficients U g c) (u : TestSpace U) {x : E n} (hx : x ∈ U) :
    Op (full g c) u x = applyTest g c u x := by
  let F (l : List (Fin n)) (ξ : E n) := wave x ξ * fourier (l.foldr D ⇑u) ξ
  have hi (l : List (Fin n)) := invert _ (wordFourier u l).1 (wordFourier u l).2.1 x
  let G (i j : Fin n) (ξ : E n) := (g i j x : ℂ) * F [i,j] ξ +
    D i (fun t => (g i j t : ℂ)) x * F [j] ξ
  have ig (i j : Fin n) : Integrable (G i j) :=
    ((hi [i,j]).2.const_mul _).add ((hi [j]).2.const_mul _)
  have ii (i : Fin n) : Integrable (fun ξ => ∑ j, G i j ξ) :=
    integrable_finsetSum _ (fun j _ => ig i j)
  have e (ξ : E n) : wave x ξ * (full g c (x,ξ) * fourier u ξ) =
      (∑ i, ∑ j, G i j ξ) + c x * F [] ξ := by
    simp only [full,Pi.add_apply,quadratic,linearPart,G,F,(wordFourier u _).2.2,
      List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,add_mul,mul_add,
      Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib]
    rw [← add_assoc]
    congr 1
    <;> repeat' first | apply Finset.sum_congr rfl; intro _ _ | apply congrArg₂ (· + ·)
    all_goals ring
  change coeff n * (∫ ξ, wave x ξ * (full g c (x,ξ) * fourier u ξ)) = _
  simp_rw [e]
  rw [integral_add (integrable_finsetSum _ (fun i _ => ii i)) ((hi []).2.const_mul _),
    integral_finsetSum _ (fun i _ => ii i),integral_const_mul,mul_add,Finset.mul_sum,
    mul_left_comm (coeff n) (c x)]
  unfold applyTest
  congr 1
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => ig i j),Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold G
    rw [integral_add ((hi [i,j]).2.const_mul _) ((hi [j]).2.const_mul _),
      integral_const_mul,integral_const_mul,mul_add,mul_left_comm (coeff n),
      mul_left_comm (coeff n) (D i _ x)]
    exact (congrArg₂ (· + ·) (congrArg ((g i j x : ℂ) * ·) (hi [i,j]).1)
      (congrArg (D i (fun t => (g i j t : ℂ)) x * ·) (hi [j]).1)).trans (expand h u hx i j)
  · exact congrArg (c x * ·) (hi []).1

private lemma homogeneous_order {a : Sym n} {m : ℝ}
    (ha : ContDiffOn ℝ ∞ a ((U : Set _) ×ˢ univ)) (hh : HomogeneousOn U m a) :
    IsSymbol U m a := by
  refine ⟨U.isOpen,ha,?_⟩
  intro K hK hc α β
  have ct : ContinuousOn (mixed α β a) ((U : Set _) ×ˢ univ) :=
    (ps (U.isOpen.prod isOpen_univ) ha _).continuousOn
  obtain ⟨C,hC⟩ := (hc.prod (isCompact_closedBall (0 : E n) 1)).exists_bound_of_continuousOn
    (ct.mono (Set.prod_mono hK (subset_univ _)))
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x hx ξ
  have hp := rpos ξ
  let η := (rho ξ)⁻¹ • ξ
  have hη : η ∈ Metric.closedBall (0 : E n) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    unfold η
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div,div_le_iff₀ hp,one_mul]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have b := (hC (x,η) ⟨hx,hη⟩).trans (le_max_left C 0)
  by_cases hz : ξ = 0
  · subst ξ
    simpa [η,rho] using b
  have eq := mixedHom U.isOpen hh (ha.mono (Set.prod_mono (subset_refl _) (subset_univ _)))
    α β x (hK hx) η (smul_ne_zero (inv_ne_zero hp.ne') hz) _ hp
  rw [show rho ξ • η = ξ from smul_inv_smul₀ hp.ne' ξ] at eq
  rw [eq,norm_smul,Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le,mul_comm]
  exact mul_le_mul_of_nonneg_right b (Real.rpow_pos_of_pos hp _).le

private lemma orders (h : Coefficients U g c) :
    IsSymbol U 2 (quadratic g) ∧ IsSymbol U 1 (linearPart g + fun z => c z.1) := by
  have coord (i : Fin n) : ContDiff ℝ ∞ (fun z : E n × E n => (z.2 i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff.comp contDiff_snd)
  have pull {f : E n → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
      ContDiffOn ℝ ∞ (fun z : E n × E n => f z.1) ((U : Set _) ×ˢ univ) :=
    hf.comp contDiffOn_fst (fun _ hz => hz.1)
  constructor
  · apply homogeneous_order
    · exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        ((pull (coeffSmooth h i j)).mul (coord i).contDiffOn).mul (coord j).contDiffOn
    · intro x _ ξ _ r _
      simp only [quadratic,Real.rpow_two,Complex.real_smul,Finset.mul_sum,PiLp.smul_apply,
        smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
  · apply symbol_add
    · apply homogeneous_order
      · exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
          (pull (contDiffOn_const.mul (((coeffSmooth h i j).fderiv_of_isOpen
            (m := ∞) U.isOpen (by simp)).clm_apply contDiffOn_const))).mul (coord j).contDiffOn
      · intro x _ ξ _ r _
        simp only [linearPart,Real.rpow_one,Complex.real_smul,Finset.mul_sum,PiLp.smul_apply,
          smul_eq_mul,Complex.ofReal_mul]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
    · exact lower_order (homogeneous_order (pull h.2.2.2)
        (m := 0) (by intro x _ ξ _ r _; simp)) zero_le_one

private lemma elliptic (h : Coefficients U g c) (z : E n × E n)
    (hx : z.1 ∈ U) (hz : z.2 ≠ 0) :
    MatrixEllipticAt (r := 1) U 2 (fun w _ _ => full g c w) z := by
  obtain ⟨hq,hl⟩ := orders h
  have ha : IsSymbol U 2 (full g c) := symbol_add hq (lower_order hl (by norm_num))
  have hd : IsSymbol U (2-1) (full g c - quadratic g) := by
    rw [show (2:ℝ)-1 = 1 by norm_num]; simpa [full] using hl
  apply (Conic.perturbation (a := fun w (_ _ : Fin 1) => full g c w)
    (b := fun w _ _ => quadratic g w) (fun _ _ => ha) (fun _ _ => hq) (fun _ _ => hd) z).mpr
  apply Conic.scalar.mp
  obtain ⟨K,hc,hi,hs⟩ := exists_compact_between (isCompact_singleton (x := z.1))
    U.isOpen (singleton_subset_iff.mpr hx)
  obtain ⟨b,hb,he⟩ := h.2.2.1 K hs hc
  refine ⟨hq,interior K ×ˢ {ξ | ξ ≠ 0},⟨⟨isOpen_interior.prod isOpen_ne,?_⟩,
    hi (mem_singleton _),hz⟩,b/2,1,by positivity,zero_lt_one,?_⟩
  · intro w hw
    exact ⟨hs (interior_subset hw.1),hw.2,fun r hr => ⟨hw.1,smul_ne_zero hr.ne' hw.2⟩⟩
  · intro w hw hr
    have eq : quadratic g w = ((∑ i, ∑ j, g i j w.1 * w.2 i * w.2 j : ℝ) : ℂ) := by
      simp [quadratic]
    rw [eq,Complex.norm_real,Real.norm_eq_abs,Real.rpow_two,rho,Real.sq_sqrt (by positivity)]
    apply le_trans _ ((he _ (interior_subset hw.1) w.2).trans (le_abs_self _))
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hr (n := 2)) hb.le]

private lemma local_zero {u : E n → ℂ} {x : E n} (hx : x ∉ tsupport u) :
    applyTest g c u x = 0 := by
  have e (i j : Fin n) : dx i (fun t => (g i j t : ℂ) * dx j u t) x = 0 := by
    have hn : x ∉ tsupport (fun t => (g i j t : ℂ) * dx j u t) :=
      fun h => hx (tsupport_fderiv_apply_subset ℝ _ (tsupport_mul_subset_right h))
    unfold dx at hn ⊢
    rw [fderiv_of_notMem_tsupport ℝ hn]
    rfl
  simp [applyTest,e,image_eq_zero_of_notMem_tsupport hx]

private lemma diagonal {K : Kernel U}
    (he : ∀ v w : TestSpace U, kernelAction K v w = testPairing (applyTest g c v) w)
    (z : E n × E n) (hz : z ∈ kernelSupport K) : z.1 = z.2 := by
  by_contra hn
  obtain ⟨V,W,hV,hW,hx,hy,hd⟩ := t2_separation hn
  have cut (T : Set (E n)) (ho : IsOpen T) (x : E n) (hu : x ∈ U) (ht : x ∈ T) :
      ∃ χ : TestSpace U, tsupport χ ⊆ T ∧ ∀ᶠ y in 𝓝 x, χ y = 1 := by
    let B : Opens (E n) := ⟨(U : Set _) ∩ T,U.isOpen.inter ho⟩
    obtain ⟨χ,hχ⟩ := ProperAction.compact_cutoff (U := B) (isCompact_singleton (x := x))
      (singleton_subset_iff.mpr ⟨hu,ht⟩)
    exact ⟨⟨χ,χ.contDiff,χ.hasCompactSupport,fun _ h => (χ.tsupport_subset h).1⟩,
      fun _ h => (χ.tsupport_subset h).2,hχ x (mem_singleton _)⟩
  obtain ⟨χ,hs,hχ⟩ := cut V hV z.1 hz.1.1 hx
  obtain ⟨ψ,ht,hψ⟩ := cut W hW z.2 hz.1.2 hy
  have hw : weight K (fun w => χ w.1 * ψ w.2)
      ((χ.contDiff.comp contDiff_fst).mul (ψ.contDiff.comp contDiff_snd)) = 0 := by
    apply kernel_ext
    intro u v
    have eq : kernelAction K (times ψ u) (times χ v) = 0 := by
      rw [he]
      apply integral_eq_zero_of_ae
      filter_upwards with x
      by_cases h : x ∈ tsupport (times χ v)
      · have h' : x ∉ tsupport (times ψ u) := fun k =>
          Set.disjoint_left.mp hd (hs (tsupport_mul_subset_right h))
            (ht (tsupport_mul_subset_right k))
        rw [local_zero h',zero_mul]; rfl
      · rw [image_eq_zero_of_notMem_tsupport h,mul_zero]; rfl
    change K _ = 0
    unfold kernelAction at eq
    rw [← eq]
    congr 1
    ext w
    change v w.1 * u w.2 * (χ w.1 * ψ w.2) = v w.1 * χ w.1 * (u w.2 * ψ w.2)
    ring
  apply support_weight hw hz
  filter_upwards [continuous_fst.continuousAt.eventually hχ,
    continuous_snd.continuousAt.eventually hψ] with w a b
  simp [a,b]

private lemma proper_diag {K : Kernel U} (hd : ∀ z ∈ kernelSupport K, z.1 = z.2) :
    ProperlySupported K := by
  intro C hs hc
  have h := ProperAction.compact_support_piece (K := K) (hc.prod hc) (Set.prod_mono hs hs)
  have l : kernelSupport K ∩ Prod.fst ⁻¹' C = kernelSupport K ∩ (C ×ˢ C) := by
    refine Subset.antisymm ?_ (fun _ he => ⟨he.1,he.2.1⟩)
    intro z hz
    exact ⟨hz.1,hz.2,by rw [← hd z hz.1]; exact hz.2⟩
  have r : kernelSupport K ∩ Prod.snd ⁻¹' C = kernelSupport K ∩ (C ×ˢ C) := by
    refine Subset.antisymm ?_ (fun _ he => ⟨he.1,he.2.2⟩)
    intro z hz
    exact ⟨hz.1,by rw [hd z hz.1]; exact hz.2,hz.2⟩
  rw [l,r]
  exact ⟨h,h⟩
open BundleCalculus Regularity
section Chart
variable (U) [Nonempty U]

private def chart : OpenPartialHomeomorph U (E n) :=
  let e := U.openPartialHomeomorphSubtypeCoe ‹_›
  have h : e.target = U := U.openPartialHomeomorphSubtypeCoe_target _
  { e with
    target := U
    map_source' := h ▸ e.map_source'
    map_target' := by rw [← h]; exact e.map_target'
    right_inv' := by rw [← h]; exact e.right_inv'
    open_target := U.isOpen
    continuousOn_invFun := by rw [← h]; exact e.continuousOn_invFun }

private def atlas : SmoothAtlas n where
  Base := U
  Index := Unit
  chart _ := chart U
  cover _ := ⟨(),trivial⟩
  smooth _ _ := contDiffOn_id.congr (fun _ hx => (chart U).right_inv hx.1)

private def line : FrameBundle (atlas U) 1 where
  S _ _ _ := 1
  smooth _ _ _ _ := contDiffOn_const
  unit _ _ _ := rfl
  cocycle _ _ _ _ _ _ := one_mul _

variable {U}
private lemma trans_eq (i j : (atlas U).Index) {x : E n} (hx : x ∈ U) :
    transition (atlas U) i j x = x := (chart U).right_inv hx

private lemma jac_eq (i j : (atlas U).Index) {x : E n} (hx : x ∈ U) :
    absJacobian (transition (atlas U) i j) x = 1 := by
  have e : transition (atlas U) i j =ᶠ[𝓝 x] id :=
    by filter_upwards [U.isOpen.mem_nhds hx] with y hy using trans_eq i j hy
  unfold absJacobian
  rw [e.fderiv_eq,fderiv_id]
  change |LinearMap.det (LinearMap.id : E n →ₗ[ℝ] E n)| = _
  rw [LinearMap.det_id,abs_one]

private def sectionOf (u : DistributionSpace U) : DistributionSection (line U) where
  val _ _ := u
  glue i j a φ h := by
    refine ⟨fun _ => φ,?_,by simp; rfl⟩
    intro b
    funext x
    by_cases hx : x ∈ overlap (atlas U) i j
    · rw [indicator_of_mem hx,trans_eq i j hx.1,jac_eq i j hx.1]
      simp [line,Subsingleton.elim a b]; rfl
    · rw [indicator_of_notMem hx]
      exact image_eq_zero_of_notMem_tsupport (fun h' => hx (h h'))

private def bundleOf (K : Kernel U) : BundleKernel (line U) (line U) where
  val _ _ _ _ := K
  glue i j k l a b φ h := by
    refine ⟨fun _ _ => φ,?_,by simp; rfl⟩
    intro d e
    funext z
    by_cases hz : z ∈ overlap (atlas U) i k ×ˢ overlap (atlas U) j l
    · rw [indicator_of_mem hz,trans_eq i k hz.1.1,trans_eq j l hz.2.1,jac_eq i k hz.1.1]
      simp [line,Subsingleton.elim a d,Subsingleton.elim b e]; rfl
    · rw [indicator_of_notMem hz]
      exact image_eq_zero_of_notMem_tsupport (fun h' => hz (h h'))

private lemma comp_eq (i j : (atlas U).Index) (f : Tests (atlas U) j 1) (a : Fin 1) :
    (fun x => components (line U) i j f x a) = ⇑(f a) := by
  funext x
  unfold components
  by_cases hx : x ∈ overlap (atlas U) j i
  · rw [indicator_of_mem hx,trans_eq j i hx.1]
    exact congrFun (Matrix.one_mulVec _) a
  · rw [indicator_of_notMem hx]
    exact (image_eq_zero_of_notMem_tsupport (f := ⇑(f a))
      (fun h => hx ⟨(f a).tsupport_subset h,trivial⟩)).symm

private lemma act_eq (K : Kernel U) (i j : (atlas U).Index)
    (f : Tests (atlas U) j 1) (v : Tests (atlas U) i 1) :
    bundleKernelAction (bundleOf K) i j f v = kernelAction K (f 0) (v 0) := by
  unfold bundleKernelAction
  simp only [Fin.sum_univ_one]
  rfl

private lemma support_eq (K : Kernel U) (x y : U) :
    (x,y) ∈ bundleKernelSupport (bundleOf K) ↔ (x.val,y.val) ∈ kernelSupport K := by
  constructor
  · intro h
    refine ⟨⟨x.property,y.property⟩,?_⟩
    rintro ⟨W,⟨ho,hs,hz⟩,hw⟩
    exact h ⟨(),(),W,trivial,trivial,ho,hw,hs,fun _ _ => hz⟩
  · intro h
    rintro ⟨i,j,W,_,_,ho,hw,hs,hz⟩
    exact h.2 ⟨W,⟨ho,hs,hz 0 0⟩,hw⟩

private lemma proper_bundle {K : Kernel U} (hk : IsProperPsi 2 K) :
    Proper 2 (bundleOf K) := by
  refine ⟨?_,?_,fun _ _ _ => hk.1⟩
  · let p : U → E n := Subtype.val
    have emb : IsEmbedding (Prod.map p p) :=
      IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
    have proj (C : Set U) (q : U × U → U) (r : E n × E n → E n)
        (eq : ∀ z, r (Prod.map p p z) = p (q z))
        (hc : IsCompact (kernelSupport K ∩ r ⁻¹' (p '' C))) :
        IsCompact (bundleKernelSupport (bundleOf K) ∩ q ⁻¹' C) := by
      apply emb.isCompact_iff.mpr
      have e : Prod.map p p '' (bundleKernelSupport (bundleOf K) ∩ q ⁻¹' C) =
          kernelSupport K ∩ r ⁻¹' (p '' C) := by
        ext z
        constructor
        · rintro ⟨w,⟨hw,ha⟩,rfl⟩
          exact ⟨(support_eq K w.1 w.2).mp hw,q w,ha,(eq w).symm⟩
        · rintro ⟨hz,x,hx,ex⟩
          let w : U × U := (⟨z.1,hz.1.1⟩,⟨z.2,hz.1.2⟩)
          have e' : x = q w := Subtype.ext (ex.trans (eq w))
          exact ⟨w,⟨(support_eq K w.1 w.2).mpr hz,show q w ∈ C from e' ▸ hx⟩,rfl⟩
      exact (congrArg IsCompact e).mpr hc
    have aux (C : Set U) (hc : IsCompact C) := hk.2 (p '' C)
      (by rintro _ ⟨x,_,rfl⟩; exact x.property) (hc.image continuous_subtype_val)
    exact ⟨fun C hc => proj C Prod.fst Prod.fst (fun _ => rfl) (aux C hc).1,
      fun C hc => proj C Prod.snd Prod.snd (fun _ => rfl) (aux C hc).2⟩
  · intro i j a b
    obtain ⟨k,hs,he⟩ := hk.1.1
    have sub : {z : E n × E n | z ∈ kernelDomain U ∧
        (chart U).symm z.1 ≠ (chart U).symm z.2} ⊆
        {z : E n × E n | z ∈ kernelDomain U ∧ z.1 ≠ z.2} :=
      fun _ hz => ⟨hz.1,fun h => hz.2 (congrArg _ h)⟩
    exact ⟨k,hs.mono sub,fun φ h => he φ (h.trans sub)⟩

private lemma backward (act : Regularity.Expected.action) (reg : Regularity.Expected.regularity)
    {K : Kernel U} (hk : IsProperPsi 2 K) (hs : HasLeftSymbol 2 K (full g c))
    (hell : ∀ z : E n × E n, z.1 ∈ U → z.2 ≠ 0 →
      MatrixEllipticAt (r := 1) U 2 (fun w _ _ => full g c w) z)
    (he : ∀ v w : TestSpace U, kernelAction K v w = testPairing (applyTest g c v) w)
    (s : ℝ) (u f : DistributionSpace U) (hf : Solves g c u f) (hm : memLocalSobolev s f)
    (ht : ∀ v : TestSpace U, ∃ w : TestSpace U, ∀ t : TestSpace U,
      testPairing (applyTest g c t) v = testPairing w t) : memLocalSobolev (s+2) u := by
  have hp := proper_bundle hk
  have el (z : PuncturedCotangent (atlas U)) (_ : z.val.1 ∈ (univ : Set (atlas U).Base)) :
      BundleEllipticAt 2 (bundleOf K) z := by
    refine ⟨(),trivial,U,fun w _ _ => full g c w,le_rfl,fun _ _ =>
      ⟨K,⟨le_rfl,fun _ => rfl⟩,hs⟩,?_⟩
    exact hell _ (show (z.val.1 : U).val ∈ U from (z.val.1 : U).property) (z.property () _)
  obtain ⟨y,hy,_⟩ := act hp (sectionOf u)
  have loc : Local univ s y := by
    intro i a φ _
    have ey : y.val i a = f := by
      ext v
      obtain ⟨w,hw⟩ := ht v
      have tr : Transpose (bundleOf K) i (fun _ => v) 1 (fun _ => i) (fun _ _ => w) := by
        intro l t
        rw [act_eq]
        refine (he (t 0) v).trans ((hw (t 0)).trans ?_)
        simp only [Fin.sum_univ_one,comp_eq]
        unfold testPairing
        exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)
      have e := (hy i (fun _ => v)).2 _ _ _ tr
      simp only [Fin.sum_univ_one] at e
      rw [Subsingleton.elim a 0]
      exact e.trans (hf v w hw).symm
    rw [ey]
    exact hm φ
  exact fun φ => ((reg hp univ isOpen_univ el).2 _ _ hy).1 s loc () 0 φ (fun _ _ => trivial)
end Chart

private lemma empty_local (h : ¬Nonempty U) (s : ℝ) (u : DistributionSpace U) :
    memLocalSobolev s u := by
  have e : u = 0 := by
    ext v
    have ev : v = 0 := by
      ext x
      exact image_eq_zero_of_notMem_tsupport (fun hx => h ⟨⟨x,v.tsupport_subset hx⟩⟩)
    rw [ev,map_zero]
    rfl
  subst u
  intro χ
  have ez : localizedFourier (0 : DistributionSpace U) χ = 0 := rfl
  rw [ez]
  have ew : sobolevWeight s (0 : E n → ℂ) = 0 := by
    funext ξ
    exact smul_zero _
  rw [ew]
  exact MemLp.zero

theorem equation_conditional (act : Regularity.Expected.action)
    (reg : Regularity.Expected.regularity) : Expected.equation := by
  intro n U g c h
  obtain ⟨hq,hl⟩ := orders h
  have ha : IsSymbol U 2 (full g c) := symbol_add hq (lower_order hl (by norm_num))
  have hamp := leftAmplitude ha
  obtain ⟨K,hK,_⟩ := distributionLimit hamp
  have he (v w : TestSpace U) :
      kernelAction K v w = testPairing (applyTest g c v) w := by
    rw [agreement ha hK]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport w
    · rw [op_eq h v (w.tsupport_subset hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hd := diagonal he
  obtain ⟨k,hs,ek,_⟩ := KernelLimit.regular hamp hK
  have hp : IsProperPsi 2 K :=
    ⟨⟨⟨k,hs,ek⟩,fun x hx => ⟨U,hx,K,⟨le_rfl,fun _ => rfl⟩,_,hamp,hK⟩⟩,proper_diag hd⟩
  have sym : HasLeftSymbol 2 K (full g c) :=
    ⟨ha,K,hK,0,contDiffOn_const,fun φ => by simp [kernelPairing]⟩
  obtain ⟨⟨A,hA⟩,mapA⟩ := C02_05.sobolev.1 hp
  have hm := (mapA A hA).1
  obtain ⟨S,hS,hAS⟩ := hA
  have ht (v : TestSpace U) : ∃ w : TestSpace U, ∀ t : TestSpace U,
      testPairing (applyTest g c t) v = testPairing w t :=
    ⟨S v,fun t => (he t v).symm.trans (hS t v)⟩
  have unique (u f : DistributionSpace U) (hf : Solves g c u f) : f = A u := by
    ext v
    exact (hf v (S v) (fun t => (he t v).symm.trans (hS t v))).trans (hAS u v).symm
  refine ⟨K,hp,sym,hd,he,ht,?_,?_⟩
  · intro u
    refine ⟨A u,?_,unique u⟩
    intro v w hw
    have ew : S v = w := by
      apply pair_ext
      intro t
      rw [pair_apply,pair_apply,← hS,he,hw]
    rw [hAS,ew]
  · intro s u f hf
    constructor
    · intro hu
      rw [unique u f hf]
      simpa using hm (s+2) u hu
    · intro hy
      by_cases hu : Nonempty U
      · exact backward act reg hp sym (elliptic h) he s u f hf hy ht
      · exact empty_local hu _ _

end JointExpansions.AN19.Divergence

theorem _root_.«JointExpansions».«AN19».«Divergence».«equation» : _root_.«JointExpansions».«AN19».«Divergence».«Expected».«equation» :=
  @_root_.«JointExpansions».«AN19».«Divergence».«equation_conditional» (@_root_.«JointExpansions».«AN19».«Regularity».«action») (@_root_.«JointExpansions».«AN19».«Regularity».«regularity»)
