import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C04_03
import MathGenome.Internal.FourierSobolev.P102.U4.SmoothDistributionPullback
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.DetectorConstruction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C04_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C04_02
import Mathlib.MeasureTheory.Function.Jacobian
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SingularProjection

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.DetectorConverse
noncomputable section
open TopologicalSpace MeasureTheory Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.Detection
open DetectorConstruction
variable {n : ℕ} {U V : Opens (E n)}

lemma wholeCone : JointAnalysis.AN11.IsOpenCone ({0}ᶜ : Set (E n)) :=
  ⟨isClosed_singleton.isOpen_compl, fun h => h rfl, fun _ hx _ ht => smul_ne_zero ht.ne' hx⟩

lemma domain {q : E n × E n} (hx : q.1 ∈ U) (hξ : q.2 ≠ 0) :
    ConicNeighborhood U q ((U : Set _) ×ˢ {0}ᶜ) :=
  ⟨product_cone U.isOpen (Set.Subset.refl _) wholeCone,hx,hξ⟩

lemma facts {K : Kernel U} {q G} (h : Detects q G K) :
    IsProperPsi 0 K ∧ IsCompact (kernelSupport K) ∧ KernelEllipticAt 0 K q := by
  obtain ⟨_,b,_,_,_,_,_,_,_,_,_,hs,hp,he,_⟩ := h
  refine ⟨hp,?_,he⟩
  have hc := (hp.2 _ b.tsupport_subset b.hasCompactSupport).1
  rwa [Set.inter_eq_self_of_subset_left (show kernelSupport K ⊆ Prod.fst ⁻¹' tsupport b
    from fun _ hz => (hs hz).1)] at hc

theorem sobolev_conditional (conv : DetectorConverse.Expected.sobolev) : Expected.sobolev := by
  intro n U s u q hx hξ
  rw [C04_01.notMem_sobolevWavefrontSet_iff s u q hx hξ]
  constructor
  · intro hr
    obtain ⟨K,h,ha⟩ := DetectorConstruction.sobolev s u q _ (domain hx hξ) hr
    exact ⟨K,(facts h).1,(facts h).2.1,(facts h).2.2,ha⟩
  · rintro ⟨K,hp,hc,he,A,ha,hr⟩
    exact conv s u q K hp hc he A ha hr

theorem smooth_conditional (conv : DetectorConverse.Expected.smooth) : Expected.smooth := by
  intro n U u q hx hξ
  rw [C04_01.notMem_smoothWavefrontSet_iff u q hx hξ]
  constructor
  · intro hr
    obtain ⟨K,h,ha⟩ := DetectorConstruction.smooth u q _ (domain hx hξ) hr
    exact ⟨K,(facts h).1,(facts h).2.1,(facts h).2.2,ha⟩
  · rintro ⟨K,hp,hc,he,A,ha,hr⟩
    exact conv u q K hp hc he A ha hr

theorem conic_conditional : Expected.conic := by
  intro n U s u x ξ t ht
  refine ⟨JointAnalysis.AN11.wavefrontSet_conic u x ξ t ht,?_⟩
  constructor
  · rintro ⟨hx,hn,h⟩
    refine ⟨hx,fun e => hn ((congrArg (t • ·) e).trans (smul_zero t)),?_⟩
    rintro ⟨a,ha,G,hg,hi,hw⟩
    exact h ⟨a,ha,G,hg,hg.2.2 _ hi t ht,hw⟩
  · rintro ⟨hx,hn,h⟩
    refine ⟨hx,smul_ne_zero ht.ne' hn,?_⟩
    rintro ⟨a,ha,G,hg,hi,hw⟩
    have hh := hg.2.2 _ hi _ (inv_pos.mpr ht)
    change t⁻¹ • t • ξ ∈ G at hh
    rw [inv_smul_smul₀ ht.ne'] at hh
    exact h ⟨a,ha,G,hg,hh,hw⟩

theorem smoothProjection_conditional : Expected.smoothProjection :=
  fun u => JointAnalysis.AN11.singularProjection u

lemma square_iff (s : ℝ) (u : DistributionSpace U) (χ : TestSpace U) :
    MemLp (sobolevWeight s (localizedFourier u χ)) 2 (euclideanVolume n) ↔
    weightedSquareFiniteOn s (localizedFourier u χ) Set.univ := by
  obtain ⟨_,_,_,_,_,_,hh,_⟩ := CompactTransform.localized u χ
  have hw : Continuous (fun x : E n => rho x ^ s) :=
    Continuous.rpow_const (by unfold rho; fun_prop) (fun x => Or.inl (by unfold rho; positivity))
  have hc : Continuous (sobolevWeight s (localizedFourier u χ)) := hw.smul hh.continuous
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable,
    weightedSquareFiniteOn,integrableOn_univ]
  apply iff_of_eq
  congr 1
  funext x
  rw [norm_weight, mul_pow, mul_comm (2:ℝ) s,
    Real.rpow_mul (show 0 ≤ rho x from Real.sqrt_nonneg _),Real.rpow_two]

lemma shrink_direction {s : ℝ} {u : DistributionSpace U} {x ξ : E n}
    (hr : sobolevRegularAt s u (x,ξ)) :
    ∃ D : Set (E n), JointAnalysis.AN11.IsOpenCone D ∧ ξ ∈ D ∧
    ∃ W ∈ 𝓝 x, ∀ a : TestSpace U, tsupport a ⊆ W →
      weightedSquareFiniteOn s (localizedFourier u a) D := by
  obtain ⟨χ,hχ,G,hg,hi,hw⟩ := hr
  have hn : ξ ≠ 0 := fun e => hg.2.1 (e ▸ hi)
  obtain ⟨b,hb⟩ := choose_bump (hg.1.mem_nhds (hg.2.2 ξ hi _ (inv_pos.mpr (norm_pos_iff.mpr hn))))
  let D := rays (Metric.ball (ray ξ) b.rOut)
  have hd : JointAnalysis.AN11.IsOpenCone D := rays_open Metric.isOpen_ball
  refine ⟨D,hd,⟨hn,Metric.mem_ball_self b.rOut_pos⟩,{y | χ y = 1},hχ,?_⟩
  intro a ha
  obtain ⟨_,_,_,hc⟩ := C04_02.changeCutoff u χ a fun y hy => by
    rw [show χ y = 1 from ha hy]; exact one_ne_zero
  refine (hc G D hg hd.2.2 ?_).1 s hw
  rw [b.tsupport_eq] at hb
  apply Set.Subset.trans _ hb
  apply closure_minimal _ Metric.isClosed_closedBall
  rintro y ⟨hy,hs⟩
  rw [Metric.mem_sphere,dist_zero_right] at hs
  have he := hy.2
  rw [show ray y = y by simp [ray,hs]] at he
  exact Metric.ball_subset_closedBall he

theorem sobolevProjection_conditional : Expected.sobolevProjection := by
  classical
  intro n U s u
  ext x
  constructor
  · rintro ⟨⟨x,ξ⟩,hw,rfl⟩
    refine ⟨hw.1,?_⟩
    rintro ⟨W,hW,hu,hm⟩
    let O : Opens (E n) := ⟨interior W,isOpen_interior⟩
    obtain ⟨b,hb⟩ := ProperAction.compact_cutoff (U := O) isCompact_singleton
      (Set.singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hW))
    let a : TestSpace U := ⟨b,b.contDiff,b.hasCompactSupport,
      b.tsupport_subset.trans (interior_subset.trans hu)⟩
    refine hw.2.2 ⟨a,hb x rfl,_,wholeCone,hw.2.1,?_⟩
    have hf := (square_iff s u a).mp (hm a (b.tsupport_subset.trans interior_subset))
    exact IntegrableOn.mono_set hf (Set.subset_univ _)
  · rintro ⟨hx,hl⟩
    by_contra hn
    apply hl
    let S := Metric.sphere (0 : E n) 1
    have reg (i : S) : sobolevRegularAt s u (x,i.val) := by
      apply (C04_01.notMem_sobolevWavefrontSet_iff s u _ hx ?_).mp
      · exact fun h => hn ⟨_,h,rfl⟩
      · have hi : i.val ∈ Metric.sphere (0 : E n) 1 := i.property
        exact norm_ne_zero_iff.mp (by rw [show ‖i.val‖ = 1 by simp]; norm_num)
    choose D hd hi W hw hm using fun i => shrink_direction (reg i)
    obtain ⟨I,hI⟩ := (isCompact_sphere (0 : E n) 1).elim_finite_subcover D
      (fun i => (hd i).1) (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hi ⟨y,hy⟩⟩)
    refine ⟨(U : Set _) ∩ {y | ∀ i ∈ I, y ∈ W i}, inter_mem (U.isOpen.mem_nhds hx)
      ((eventually_all_finset I).mpr (fun i _ => hw i)),Set.inter_subset_left,?_⟩
    intro a ha
    rw [square_iff]
    have cover : (Set.univ : Set (E n)) ⊆ {0} ∪ ⋃ i ∈ I, D i := by
      intro y _
      by_cases hy : y = 0
      · exact Or.inl hy
      have ht := norm_pos_iff.mpr hy
      have hr : ray y ∈ S := by
        simp [S,ray,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht).le,ht.ne']
      obtain ⟨i,hii,hyi⟩ := Set.mem_iUnion₂.mp (hI hr)
      refine Or.inr (Set.mem_iUnion₂.mpr ⟨i,hii,?_⟩)
      simpa only [ray,smul_inv_smul₀ ht.ne'] using (hd i).2.2 _ hyi _ ht
    apply IntegrableOn.mono_set _ cover
    apply IntegrableOn.union
    · unfold euclideanVolume; exact integrableOn_singleton (hx := isCompact_singleton.measure_lt_top)
    · exact integrableOn_finset_iUnion.mpr fun i hii =>
        hm i a (fun _ hy => (ha hy).2 i hii)
open P102.U4 (SmoothChart)
open Coordinate Change
variable (F : SmoothChart U V)

lemma deriv_id {t : E n} (ht : t ∈ V) :
    (fderiv ℝ F.invFun (F.toFun t)).comp (fderiv ℝ F.toFun t) =
      ContinuousLinearMap.id ℝ (E n) := by
  have hd := (F.inv_hasFDerivAt (F.mapsTo ht)).comp t (F.hasFDerivAt ht)
  have he : id =ᶠ[𝓝 t] F.invFun ∘ F.toFun :=
    (V.isOpen.eventually_mem ht).mono fun y hy => (F.left_inv y hy).symm
  exact (hd.congr_of_eventuallyEq he).unique (hasFDerivAt_id t)

lemma jac_id {t : E n} (ht : t ∈ V) :
    F.inverseJacobian (F.toFun t) * F.symm.inverseJacobian t = 1 := by
  have hd := congrArg ContinuousLinearMap.det (deriv_id F ht)
  change LinearMap.det ((fderiv ℝ F.invFun (F.toFun t)).toLinearMap.comp
    (fderiv ℝ F.toFun t).toLinearMap) = LinearMap.det LinearMap.id at hd
  rw [LinearMap.det_comp, LinearMap.det_id] at hd
  unfold SmoothChart.inverseJacobian
  rw [← abs_mul,show (fderiv ℝ F.invFun (F.toFun t)).det * (fderiv ℝ F.symm.invFun t).det = 1
    from hd,abs_one]

lemma dual_eq {t : E n} (ht : t ∈ V) :
    dualInv (fderiv ℝ F.toFun t) = ContinuousLinearMap.adjoint (fderiv ℝ F.invFun (F.toFun t)) := by
  apply ContinuousLinearMap.inverse_eq
  · rw [← ContinuousLinearMap.adjoint_comp,deriv_id F ht,ContinuousLinearMap.adjoint_id]
  · have h := deriv_id F.symm (F.mapsTo ht)
    change (fderiv ℝ F.toFun (F.invFun (F.toFun t))).comp (fderiv ℝ F.invFun (F.toFun t)) = _ at h
    rw [F.left_inv t ht] at h
    rw [← ContinuousLinearMap.adjoint_comp,h,ContinuousLinearMap.adjoint_id]

lemma dual_id {t : E n} (ht : t ∈ V) (ζ : E n) :
    dualInv (fderiv ℝ F.invFun (F.toFun t)) (dualInv (fderiv ℝ F.toFun t) ζ) = ζ := by
  have he := dual_eq F.symm (F.mapsTo ht)
  change dualInv (fderiv ℝ F.invFun (F.toFun t)) =
    ContinuousLinearMap.adjoint (fderiv ℝ F.toFun (F.invFun (F.toFun t))) at he
  rw [F.left_inv t ht] at he
  rw [he,dual_eq F ht,← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_comp,
    deriv_id F ht,ContinuousLinearMap.adjoint_id]
  rfl

lemma transport_inverse (φ : TestSpace U) :
    F.testTransport (F.symm.testTransport φ) = φ := by
  ext y
  rw [F.testTransport_graph,SmoothChart.transportFunction]
  by_cases hy : y ∈ U
  · rw [Set.indicator_of_mem hy,F.symm.testTransport_graph,SmoothChart.transportFunction,
      Set.indicator_of_mem (F.inv_mapsTo hy),smul_smul,mul_comm,show F.symm.inverseJacobian (F.invFun y) * F.inverseJacobian y = 1 from jac_id F.symm hy,one_smul]
    exact congrArg φ (F.right_inv y hy)
  · rw [Set.indicator_of_notMem hy]
    exact (φ.zero_on_compl hy).symm

lemma pull_eval {u : DistributionSpace U} {v : DistributionSpace V} (h : Pulls F u v)
    (φ : TestSpace V) : v φ = u (F.testTransport φ) := by
  obtain ⟨ψ,he,hv⟩ := h φ
  exact hv.trans (congrArg u (by ext y; exact he y))

lemma pull_inverse {u : DistributionSpace U} {v : DistributionSpace V} (h : Pulls F u v) :
    Pulls F.symm v u := by
  intro φ
  refine ⟨F.symm.testTransport φ,F.symm.testTransport_graph φ,?_⟩
  rw [pull_eval F h,transport_inverse]

lemma pair_transport (a : TestSpace V) (w : TestSpace U) :
    testPairing (F.testTransport a) w =
      ∫ t in (V : Set _), a t * w (F.toFun t) := by
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume
    U.isOpen.measurableSet (fun y hy => (F.inv_hasFDerivAt hy).hasFDerivWithinAt)
    F.symm.injOn (fun t => a t * w (F.toFun t))
  rw [F.inv_image] at hcov
  unfold testPairing euclideanVolume
  rw [hcov,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (U : Set (E n))) (by
    intro x hx
    simp [w.zero_on_compl hx])]
  apply setIntegral_congr_fun U.isOpen.measurableSet
  intro y hy
  dsimp only
  rw [F.testTransport_graph a y]
  simp only [SmoothChart.transportFunction,Set.indicator_of_mem hy,
    F.right_inv y hy,SmoothChart.inverseJacobian,smul_mul_assoc]

def ScalarChange (K : Kernel U) (L : Kernel V) : Prop :=
  ∀ φ : KernelTest V, ∃ ψ : KernelTest U,
    (∀ z ∈ kernelDomain U, ψ z =
      φ (F.invFun z.1,F.invFun z.2) * (F.inverseJacobian z.1 : ℂ)) ∧ L φ = K ψ

lemma input_test (w : TestSpace U) :
    ∃ a : TestSpace V, ∀ t ∈ V, a t = w (F.toFun t) := by
  obtain ⟨b,hb⟩ := ProperAction.compact_cutoff (U := V)
    (w.hasCompactSupport.image_of_continuousOn (F.inv_smooth.continuousOn.mono w.tsupport_subset))
    (Set.image_subset_iff.mpr (fun _ hy => F.inv_mapsTo (w.tsupport_subset hy)))
  refine ⟨P102.U4.coefficientTestProduct ⟨w ∘ F.toFun,w.contDiff.comp_contDiffOn F.smooth⟩ b,?_⟩
  intro t ht
  change w (F.toFun t) * b t = _
  by_cases h : F.toFun t ∈ tsupport w
  · rw [(hb t ⟨_,h,F.left_inv t ht⟩).self_of_nhds,mul_one]
  · rw [image_eq_zero_of_notMem_tsupport h,zero_mul]

lemma action_pull {K : Kernel U} {L : Kernel V} (h : ScalarChange F K L)
    {A B} (ha : LocalMapping.DualAction K A) (hb : LocalMapping.DualAction L B)
    {u : DistributionSpace U} {v : DistributionSpace V} (hp : Pulls F u v) :
    Pulls F (A u) (B v) := by
  obtain ⟨S,hs,hs'⟩ := ha
  obtain ⟨T,ht,ht'⟩ := hb
  intro φ
  refine ⟨F.testTransport φ,F.testTransport_graph φ,?_⟩
  rw [ht',hs',pull_eval F hp]
  apply congrArg u
  apply test_ext
  intro w
  obtain ⟨a,ha⟩ := input_test F w
  have e : testPairing (F.testTransport (T φ)) w = testPairing (T φ) a := by
    rw [pair_transport]
    unfold testPairing euclideanVolume
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (V : Set (E n)))
      (f := fun t => T φ t * a t) (by intro t ht; simp [a.zero_on_compl ht])]
    exact setIntegral_congr_fun V.isOpen.measurableSet fun t ht => by simp [ha t ht]
  rw [e,← ht,← hs]
  obtain ⟨ψ,hψ,he⟩ := h (kernelTensor φ a)
  unfold kernelAction
  rw [he]
  apply congrArg K
  ext z
  by_cases hz : z ∈ kernelDomain U
  · rw [hψ z hz]
    change φ (F.invFun z.1) * a (F.invFun z.2) * _ = F.testTransport φ z.1 * w z.2
    rw [ha _ (F.inv_mapsTo hz.2),F.right_inv _ hz.2,F.testTransport_graph φ z.1,
      SmoothChart.transportFunction,Set.indicator_of_mem hz.1,Complex.real_smul]
    ring
  · exact (ψ.zero_on_compl hz).trans (((kernelTensor (F.testTransport φ) w).zero_on_compl hz).symm)

def inversePair (z : Base n) : Base n := (F.invFun z.1,F.invFun z.2)

lemma compact_change {K : Kernel U} {L : Kernel V} (h : ScalarChange F K L)
    (hc : IsCompact (kernelSupport K)) : IsCompact (kernelSupport L) := by
  have cont (z : Base n) (hz : z ∈ kernelDomain U) : ContinuousAt (inversePair F) z :=
    ((F.inv_hasFDerivAt hz.1).continuousAt.comp continuousAt_fst).prodMk_nhds
      ((F.inv_hasFDerivAt hz.2).continuousAt.comp continuousAt_snd)
  let D := inversePair F '' kernelSupport K
  have hd : IsCompact D := hc.image_of_continuousOn (fun z hz => (cont z hz.1).continuousWithinAt)
  have sub : D ⊆ kernelDomain V := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨F.inv_mapsTo hz.1.1,F.inv_mapsTo hz.1.2⟩
  have incl : kernelSupport L ⊆ D := by
    intro z hz
    by_contra hn
    apply hz.2
    refine Set.mem_sUnion.mpr ⟨(kernelDomain V : Set _) ∩ Dᶜ,
      ⟨(kernelDomain V).isOpen.inter hd.isClosed.isOpen_compl,Set.inter_subset_left,?_⟩,hz.1,hn⟩
    intro φ hφ
    obtain ⟨ψ,hψ,he⟩ := h φ
    rw [he]
    apply ProperAction.vanish
    intro w hw
    have hm : inversePair F w ∉ tsupport φ := fun hh => (hφ hh).2 ⟨w,hw,rfl⟩
    filter_upwards [(kernelDomain U).isOpen.mem_nhds hw.1,
      (cont w hw.1) ((isClosed_tsupport φ).isOpen_compl.mem_nhds hm)] with y hy hny
    rw [hψ y hy,image_eq_zero_of_notMem_tsupport (show (F.invFun y.1,F.invFun y.2) ∉ tsupport φ from hny),zero_mul]
  simpa only [Set.inter_eq_self_of_subset_left incl] using
    ProperAction.compact_support_piece (K := L) hd sub

def cot (z : Base n) : Base n :=
  (F.toFun z.1,dualInv (fderiv ℝ F.toFun z.1) z.2)

lemma cot_cont {z : Base n} (hz : z.1 ∈ V) : ContinuousAt (cot F) z := by
  have hf : ContinuousAt (fun w : Base n => F.toFun w.1) z :=
    (F.hasFDerivAt hz).continuousAt.comp continuousAt_fst
  have hi := (F.inv_smooth.continuousOn_fderiv_of_isOpen U.isOpen (by simp)).continuousAt
    (U.isOpen.mem_nhds (F.mapsTo hz))
  have hh : ContinuousAt (fun w : Base n =>
      ContinuousLinearMap.adjoint (fderiv ℝ F.invFun (F.toFun w.1))) z :=
    ContinuousLinearMap.adjoint.continuous.continuousAt.comp (hi.comp (f := fun w : Base n => F.toFun w.1) hf)
  apply ContinuousAt.congr (hf.prodMk_nhds (hh.clm_apply continuousAt_snd))
  filter_upwards [continuousAt_fst (V.isOpen.mem_nhds hz)] with w hw
  simp only [cot,dual_eq F hw]

lemma elliptic_pull {D : Opens (E n)} (hd : D ≤ V) {t ζ : E n} (ht : t ∈ D)
    {G : Set (Base n)} (hg : OpenCone Set.univ G) (hi : cot F (t,ζ) ∈ G)
    {a b : Sym n} {R : ℝ} (hr : 0 < R) (ha : ∀ z ∈ G, R ≤ ‖z.2‖ → a z = 1)
    (hb : b ∈ LeadingSymbol D 0 (a ∘ cot F)) : EllipticAt D 0 b (t,ζ) := by
  have hn := (hg.2 _ hi).2.1
  obtain ⟨δ,hδ,hlt⟩ := exists_between (show 0 < ‖(cot F (t,ζ)).2‖ / (‖ζ‖ + 1) from
    div_pos (norm_pos_iff.mpr hn) (by positivity))
  rw [lt_div_iff₀ (by positivity)] at hlt
  obtain ⟨K,hK,hint,hsub⟩ := exists_compact_between isCompact_singleton D.isOpen
    (Set.singleton_subset_iff.mpr ht)
  let H := {z : Base n | z.1 ∈ interior K ∧ cot F z ∈ G ∧ δ * ‖z.2‖ < ‖(cot F z).2‖}
  have ho : IsOpen H := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hc := cot_cont F (z := z) (hd (hsub (interior_subset hz.1)))
    exact inter_mem (continuousAt_fst (isOpen_interior.mem_nhds hz.1))
      (inter_mem (hc (hg.1.mem_nhds hz.2.1))
        (Filter.Tendsto.eventually_lt (continuousAt_const.mul continuousAt_snd.norm) hc.snd.norm hz.2.2))
  have hcone : ConicNeighborhood D (t,ζ) H := by
    refine ⟨⟨ho,?_⟩,hint rfl,hi,by dsimp; linarith⟩
    intro z hz
    refine ⟨hsub (interior_subset hz.1),?_,?_⟩
    · intro e
      apply (hg.2 _ hz.2.1).2.1
      simp [cot,e]
    · intro r h
      refine ⟨hz.1,?_,?_⟩
      · simpa only [cot,map_smul] using (hg.2 _ hz.2.1).2.2 r h
      · have hh := mul_lt_mul_of_pos_left hz.2.2 h
        simpa only [cot,map_smul,norm_smul,Real.norm_of_nonneg h.le,mul_left_comm δ r] using hh
  obtain ⟨C,hC,hbound⟩ := hb.2.2.2 K hsub hK 0 0
  refine ⟨hb.1,H,hcone,1/2,max (R / δ) (2*C),by norm_num,
    lt_max_of_lt_left (by positivity),?_⟩
  intro w hw hlarge
  have he := ha _ hw.2.1 (le_trans ((div_le_iff₀ hδ).mp (le_of_max_le_left hlarge))
    (by rw [mul_comm]; exact hw.2.2.le))
  have hh := hbound w.1 (interior_subset hw.1) w.2
  simp only [mixed,show coords (0 : MI n) = [] by simp [coords], List.map_nil,
    List.append_nil,partials,List.foldr_nil,Pi.sub_apply,Function.comp_apply,Pi.zero_apply,Finset.sum_const_zero,
    Nat.cast_zero,sub_zero,zero_sub,Real.rpow_neg_one] at hh
  have hρ : ‖w.2‖ ≤ rho w.2 := Real.le_sqrt_of_sq_le (by linarith)
  have hp : 0 < rho w.2 := by unfold rho; positivity
  have hh' : ‖1 - b w‖ ≤ 1/2 := by
    rw [← he]
    apply le_trans hh
    rw [← div_eq_mul_inv,div_le_iff₀ hp]
    linarith [le_of_max_le_right hlarge]
  rw [Real.rpow_zero,mul_one]
  have hn' := norm_sub_norm_le (1 : ℂ) (b w)
  rw [norm_one] at hn'
  linarith

lemma change_detector (conj : Change.Expected.conjugation)
    {K : Kernel U} {t ζ : E n} (ht : t ∈ V) {G}
    (h : Detects (cot F (t,ζ)) G K) :
    ∃ L : Kernel V, ScalarChange F K L ∧ IsProperPsi 0 L ∧
      IsCompact (kernelSupport L) ∧ KernelEllipticAt 0 L (t,ζ) := by
  obtain ⟨hp,hc,_⟩ := facts h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,W,a,H,ha,hh,R,hr,he⟩ := h
  let I : E n → Mat 1 1 := fun _ => 1
  have hI : Frames V I := ⟨fun _ _ => contDiffOn_const,fun _ _ => by simp [I]⟩
  let M : MatrixKernel U 1 1 := fun _ _ => K
  obtain ⟨⟨L,hL⟩,hs⟩ := conj F hI hI false 0 M (fun _ _ => hp.1)
  have hsc : ScalarChange F K (L 0 0) := by
    intro φ
    obtain ⟨ψ,hψ,hval⟩ := hL 0 0 φ
    refine ⟨ψ 0 0,?_,by simpa [M,Fin.sum_univ_one] using hval⟩
    intro z hz
    simpa [I,Set.indicator_of_mem hz] using congrFun (hψ 0 0) z
  obtain ⟨hpsi,hpr,_,hsy⟩ := hs L hL
  refine ⟨L 0 0,hsc,⟨hpsi 0 0,hpr (fun _ _ => hp.2) 0 0⟩,compact_change F hsc hc,?_⟩
  have hw := (hh.1.2 _ hh.2).1
  obtain ⟨D,b,htd,hd,_,hsym,hlead⟩ := hsy t ht W (fun z _ _ => a z) hw (fun _ _ => ha)
  refine ⟨D,_,hsym 0 0,elliptic_pull F hd htd (G := H) ?_ hh.2 hr he ?_⟩
  · exact ⟨hh.1.1,fun z hz => ⟨Set.mem_univ _,(hh.1.2 z hz).2⟩⟩
  · have e (x : E n) (M : Mat 1 1) : (I x)⁻¹ * M * I x = M := by simp [I]
    let A : Base n → Mat 1 1 := fun z _ _ => a (cot F z)
    have eq : (fun z : Base n => ((I z.1)⁻¹ * A z * I z.1) 0 0) = a ∘ cot F := by
      funext z
      exact congrArg (fun m : Mat 1 1 => m 0 0) (e z.1 (A z))
    rw [← eq]
    exact hlead 0 0

lemma global_output {K : Kernel U} (hc : IsCompact (kernelSupport K))
    {A} (ha : LocalMapping.DualAction K A) (u : DistributionSpace U) (s : ℝ)
    (hm : memLocalSobolev s (A u)) : GlobalHs s (A u) := by
  let D := Prod.fst '' kernelSupport K
  have hd : IsCompact D := hc.image continuous_fst
  have hu : D ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    exact hz.1.1
  obtain ⟨θ,hθ⟩ := ProperAction.compact_cutoff hd hu
  obtain ⟨_,_,T,hT,hFT,_⟩ := CompactTransform.localized (A u) θ
  refine ⟨T,⟨_,hm θ,hFT⟩,θ,?_,hT⟩
  intro x hx
  apply hθ
  by_contra hn
  apply hx.2
  refine Set.mem_sUnion.mpr ⟨(U : Set _) ∩ Dᶜ,
    ⟨U.isOpen.inter hd.isClosed.isOpen_compl,Set.inter_subset_left,?_⟩,hx.1,hn⟩
  intro φ hφ
  obtain ⟨S,hs,he⟩ := ha
  have hz : S φ = 0 := by
    apply test_ext
    intro w
    rw [← hs]
    have hzero : testPairing (0 : TestSpace U) w = 0 := by simp [testPairing]
    rw [hzero]
    apply ProperAction.vanish
    intro z hz
    have hne : z ∉ tsupport (kernelTensor φ w) := fun hh =>
      (hφ ((ProperAction.tensor_support w φ) hh).1).2 ⟨z,hz,rfl⟩
    exact ((isClosed_tsupport _).isOpen_compl.eventually_mem hne).mono
      fun _ hy => image_eq_zero_of_notMem_tsupport hy
  rw [he,hz,map_zero]

lemma transport_estimates (conj : Change.Expected.conjugation) (sob : Change.Expected.sobolev)
    {u : DistributionSpace U} {v : DistributionSpace V} (hp : Pulls F u v)
    {t ζ : E n} (ht : t ∈ V)
    (c : TestSpace U) (hc : ∀ᶠ x in 𝓝 (F.toFun t), c x = 1)
    (D : Set (E n)) (hd : JointAnalysis.AN11.IsOpenCone D) (hi : (cot F (t,ζ)).2 ∈ D) :
    ∃ L : Kernel V, IsProperPsi 0 L ∧ IsCompact (kernelSupport L) ∧
    KernelEllipticAt 0 L (t,ζ) ∧ ∃ B, LocalMapping.DualAction L B ∧
    ∀ s : ℝ, weightedSquareFiniteOn s (localizedFourier u c) D → memLocalSobolev s (B v) := by
  have hne : (cot F (t,ζ)).2 ≠ 0 := fun e => hd.2.1 (e ▸ hi)
  obtain ⟨b,γ,K,h,hs,hk,hdet⟩ := construct (cot F (t,ζ)) _
    (domain (F.mapsTo ht) hne) c hc D hd hi
  obtain ⟨L,hl,hpr,hcomp,hell⟩ := change_detector F conj ht hdet
  obtain ⟨A,ha⟩ := (LocalMapping.mapping (facts hdet).1).1
  obtain ⟨B,hb⟩ := (LocalMapping.mapping hpr).1
  refine ⟨L,hpr,hcomp,hell,B,hb,?_⟩
  intro s hw
  apply ((sob.2 F s).2.2 _ _ (action_pull F hl ha hb hp)).mp
  obtain ⟨_,_,_,_,_,_,hh,_⟩ := CompactTransform.localized u c
  exact local_output b c h hk ha u s (multiplier_mem h hd.1 hs hh.continuous hw)

lemma regular_pull (conj : Change.Expected.conjugation) (sob : Change.Expected.sobolev)
    (cs : DetectorConverse.Expected.smooth) (ch : DetectorConverse.Expected.sobolev)
    {u : DistributionSpace U} {v : DistributionSpace V} (hp : Pulls F u v)
    {t ζ : E n} (ht : t ∈ V) :
    (smoothRegularAt u (cot F (t,ζ)) → smoothRegularAt v (t,ζ)) ∧
    ∀ s : ℝ, sobolevRegularAt s u (cot F (t,ζ)) → sobolevRegularAt s v (t,ζ) := by
  constructor
  · rintro ⟨c,hc,D,hd,hi,hr⟩
    obtain ⟨L,hpr,hcomp,hell,B,hb,hm⟩ := transport_estimates F conj sob hp ht c hc D hd hi
    obtain ⟨_,_,_,_,_,_,hh,_⟩ := CompactTransform.localized u c
    exact cs v _ L hpr hcomp hell B hb (SobolevEmbedding.localSmooth _ fun k =>
      hm _ (rapid_square hd.1.measurableSet hh.continuous hr k))
  · rintro s ⟨c,hc,D,hd,hi,hr⟩
    obtain ⟨L,hpr,hcomp,hell,B,hb,hm⟩ := transport_estimates F conj sob hp ht c hc D hd hi
    exact ch s v _ L hpr hcomp hell B hb (global_output hcomp hb v s (hm s hr))

theorem coordinates_conditional (conj : Change.Expected.conjugation) (sob : Change.Expected.sobolev)
    (cs : DetectorConverse.Expected.smooth) (ch : DetectorConverse.Expected.sobolev) :
    Expected.coordinates := by
  intro n U V F u v hp t ht ζ hn
  let q := cot F (t,ζ)
  have hi : cot F.symm q = (t,ζ) := by
    change (F.invFun (F.toFun t),dualInv (fderiv ℝ F.invFun (F.toFun t))
      (dualInv (fderiv ℝ F.toFun t) ζ)) = _
    rw [dual_id F ht,F.left_inv t ht]
  have hq : q.2 ≠ 0 := by
    intro e
    apply hn
    have hh := congrArg Prod.snd hi
    change dualInv _ q.2 = ζ at hh
    rwa [e,map_zero,eq_comm] at hh
  have hmem : q.1 ∈ U := F.mapsTo ht
  have h := regular_pull F conj sob cs ch hp (ζ := ζ) ht
  have g := regular_pull F.symm conj sob cs ch (pull_inverse F hp) (ζ := q.2) hmem
  rw [Prod.mk.eta,hi] at g
  constructor
  · apply not_iff_not.mp
    change (t,ζ) ∉ smoothWavefrontSet v ↔ q ∉ smoothWavefrontSet u
    rw [C04_01.notMem_smoothWavefrontSet_iff v _ ht hn,
      C04_01.notMem_smoothWavefrontSet_iff u q hmem hq]
    exact ⟨g.1,h.1⟩
  · intro s
    apply not_iff_not.mp
    change (t,ζ) ∉ sobolevWavefrontSet s v ↔ q ∉ sobolevWavefrontSet s u
    rw [C04_01.notMem_sobolevWavefrontSet_iff s v _ ht hn,
      C04_01.notMem_sobolevWavefrontSet_iff s u q hmem hq]
    exact ⟨g.2 s,h.2 s⟩

end JointExpansions.AN19.Detection

theorem _root_.«JointExpansions».«AN19».«Detection».«conic» : _root_.«JointExpansions».«AN19».«Detection».«Expected».«conic» :=
  @_root_.«JointExpansions».«AN19».«Detection».«conic_conditional»
theorem _root_.«JointExpansions».«AN19».«Detection».«coordinates» : _root_.«JointExpansions».«AN19».«Detection».«Expected».«coordinates» :=
  @_root_.«JointExpansions».«AN19».«Detection».«coordinates_conditional» (@_root_.«JointExpansions».«AN19».«Change».«conjugation») (@_root_.«JointExpansions».«AN19».«Change».«sobolev») (@_root_.«JointExpansions».«AN19».«DetectorConverse».«smooth») (@_root_.«JointExpansions».«AN19».«DetectorConverse».«sobolev»)
theorem _root_.«JointExpansions».«AN19».«Detection».«smooth» : _root_.«JointExpansions».«AN19».«Detection».«Expected».«smooth» :=
  @_root_.«JointExpansions».«AN19».«Detection».«smooth_conditional» (@_root_.«JointExpansions».«AN19».«DetectorConverse».«smooth»)
theorem _root_.«JointExpansions».«AN19».«Detection».«smoothProjection» : _root_.«JointExpansions».«AN19».«Detection».«Expected».«smoothProjection» :=
  @_root_.«JointExpansions».«AN19».«Detection».«smoothProjection_conditional»
theorem _root_.«JointExpansions».«AN19».«Detection».«sobolev» : _root_.«JointExpansions».«AN19».«Detection».«Expected».«sobolev» :=
  @_root_.«JointExpansions».«AN19».«Detection».«sobolev_conditional» (@_root_.«JointExpansions».«AN19».«DetectorConverse».«sobolev»)
theorem _root_.«JointExpansions».«AN19».«Detection».«sobolevProjection» : _root_.«JointExpansions».«AN19».«Detection».«Expected».«sobolevProjection» :=
  @_root_.«JointExpansions».«AN19».«Detection».«sobolevProjection_conditional»
