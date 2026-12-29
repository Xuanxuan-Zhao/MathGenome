import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D04_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LineEquator
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_01
noncomputable section
open MeasureTheory Set JointExpansions.AN16 Filter Topology
open scoped ContDiff ComplexConjugate
namespace JointExpansions.AN19.WeightedNormal
open LineEquator LineAdjoint
variable {n k : ℕ}

private theorem visible [NeZero k] (w : Weight (k+1)) (x : E (k+1))
    (v : Direction (k+1)) (e : Frame v) :
    (∫ η, (↑(‖w.W (x,(e η.val).val)‖ ^ 2) : ℂ) ∂surfaceMeasure k) ≠ 0 ↔
    ∃ θ : Direction (k+1), dot θ.val v.val = 0 ∧ w.eval x θ ≠ 0 := by
  let : IsFiniteMeasure (surfaceMeasure k) := (PolarVolume.sphere k).1
  let : (surfaceMeasure k).IsOpenPosMeasure := by
    unfold surfaceMeasure euclideanVolume
    infer_instance
  let θ : Direction k → Direction (k+1) := fun η => ⟨(e η.val).val,
    mem_sphere_zero_iff_norm.mpr ((e.norm_map _).trans (mem_sphere_zero_iff_norm.mp η.property))⟩
  let f := fun η => ‖w.eval x (θ η)‖ ^ 2
  have hc : Continuous f := by
    have ht : Continuous θ := by unfold θ; fun_prop
    exact ((continuousWeight w).comp (continuous_const.prodMk ht)).norm.pow 2
  rw [integral_complex_ofReal, Complex.ofReal_ne_zero]
  change (∫ η, f η ∂surfaceMeasure k) ≠ 0 ↔ _
  constructor
  · contrapose!
    intro h
    have hz (η) : f η = 0 := by
      have he : dot (θ η).val v.val = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (e η.val).property
      simp [f,h _ he]
    simp [hz]
  · rintro ⟨u,hu,hw⟩
    let y : perp v := ⟨u.val, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hu⟩
    let η : Direction k := ⟨e.symm y,mem_sphere_zero_iff_norm.mpr
      ((e.symm.norm_map y).trans (mem_sphere_zero_iff_norm.mp u.property))⟩
    have he : θ η = u := Subtype.ext (congrArg (fun a : perp v => a.val) (e.apply_symm_apply y))
    apply (integral_pos_of_integrable_nonneg_nonzero hc
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun _ => sq_nonneg _) (x := η) ?_).ne'
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (he.symm ▸ hw : w.eval x (θ η) ≠ 0))

private theorem fullCut (hn : 2 ≤ n) (w : Weight n) :
    ∃ χ, TimeCut χ ∧ ∀ x θ t, χ t * amplitude w x θ t = amplitude w x θ t := by
  obtain ⟨S,hS,h⟩ := LineAdjoint.support hn w
  obtain ⟨R,hR,hb⟩ := hS.isBounded.exists_pos_norm_le
  let b : ContDiffBump (0 : ℝ) := ⟨2*R,2*R+1,by positivity,by linarith⟩
  refine ⟨fun t => ↑(b t),⟨Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left Complex.ofReal_zero,?_⟩,?_⟩
  · filter_upwards [b.eventuallyEq_one] with t ht
    simp [ht]
  intro x θ t
  by_cases ha : amplitude w x θ t = 0
  · simp [ha]
  obtain ⟨hx,hy⟩ := h x θ t ha
  have hd := (norm_sub_le (x+t • θ.val) x).trans (add_le_add (hb _ hy) (hb _ hx))
  rw [add_sub_cancel_left,norm_smul,mem_sphere_zero_iff_norm.mp θ.property,mul_one] at hd
  have ht : t ∈ Metric.closedBall (0 : ℝ) b.rIn := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hd.trans_eq (two_mul R).symm
  simp [b.one_of_mem_closedBall ht]

private theorem exactOp [NeZero n] (w : Weight n) {χ : ℝ → ℂ} (hc : TimeCut χ)
    (he : ∀ x θ t, χ t * amplitude w x θ t = amplitude w x θ t)
    (u : TestSpace (n := n) ⊤) : Op (localSymbol w χ) u = normal w u := by
  funext x
  let : IsFiniteMeasure (surfaceMeasure n) := (PolarVolume.sphere n).1
  let μ := (surfaceMeasure n).prod (volume : Measure ℝ)
  let y := fun p : Direction n × ℝ => x + p.2 • p.1.val
  let A := fun p : Direction n × ℝ => χ p.2 * amplitude w x p.1 p.2
  have cy : Continuous y := by unfold y; fun_prop
  have ca : Continuous A := (hc.1.continuous.comp continuous_snd).mul
    ((Complex.continuous_conj.comp ((continuousWeight w).comp
      (continuous_const.prodMk continuous_fst))).mul
        ((continuousWeight w).comp (cy.prodMk continuous_fst)))
  have compact (g : Direction n × ℝ → ℂ) : HasCompactSupport (fun p => A p * g p) := by
    apply HasCompactSupport.intro (isCompact_univ.prod hc.2.1.isCompact)
    intro p hp
    have h : p.2 ∉ tsupport χ := fun h => hp ⟨mem_univ _,h⟩
    simp [A,image_eq_zero_of_notMem_tsupport h]
  have ia : Integrable A μ := ca.integrable_of_hasCompactSupport (by
    simpa using compact (fun _ => 1))
  obtain ⟨g,hg⟩ := (FourierScale.schwartz
    (n := n) (u.hasCompactSupport.toSchwartzMap u.contDiff)).1
  change ⇑g = fourier u at hg
  have ig : Integrable (fourier u) := hg ▸ g.integrable
  have hf := FourierScale.l1 (n := n) u
    (u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport)
  let F := fun (ξ : E n) (p : Direction n × ℝ) =>
    A p * (KernelLimit.wave (y p) ξ * fourier u ξ)
  have hi : Integrable (Function.uncurry F) (volume.prod μ) := by
    refine (ig.norm.mul_prod ia.norm).mono' (Continuous.aestronglyMeasurable ?_) ?_
    · exact (ca.comp continuous_snd).mul ((KernelLimit.wave_cont.comp
        ((cy.comp continuous_snd).prodMk continuous_fst)).mul (hf.1.comp continuous_fst))
    filter_upwards with z
    simp only [Function.uncurry,F,KernelLimit.wave,norm_mul,mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I,one_mul]
    exact le_of_eq (mul_comm _ _)
  let c := ((2 * (Real.pi : ℂ)) ^ n)⁻¹
  calc
    _ = c * ∫ ξ, ∫ p, F ξ p ∂μ := by
      unfold Op inverseFourier euclideanVolume
      congr 1
      apply integral_congr_ae
      filter_upwards [hi.prod_right_ae] with ξ hξ
      unfold μ
      rw [integral_prod (F ξ) hξ]
      unfold localSymbol
      rw [← integral_mul_const, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with θ
      rw [← integral_mul_const, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      dsimp [Function.uncurry,F,A,KernelLimit.wave,y,dot]
      rw [inner_add_left,real_inner_smul_left,Complex.ofReal_add,mul_add,Complex.exp_add]
      ring
    _ = ∫ p, A p * u (y p) ∂μ := by
      rw [integral_integral_swap hi,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with p
      rw [(hf.2.2.2 ig).2 (y p) u.continuous.continuousAt]
      unfold F KernelLimit.wave
      rw [integral_const_mul]
      unfold inverseFourier euclideanVolume c
      ring
    _ = _ := by
      unfold μ
      rw [integral_prod (fun p => A p * u (y p)) ((ca.mul (u.continuous.comp cy)).integrable_of_hasCompactSupport
        (compact (fun p => u (y p))))]
      simp only [A,he,y,normal]

private def testBump {x : E n} (b : ContDiffBump x) : TestSpace (n := n) ⊤ :=
  ⟨fun y => ↑(b y), Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left Complex.ofReal_zero, subset_univ _⟩

private theorem bumpSupport {x : E n} (b : ContDiffBump x) :
    tsupport (testBump b) ⊆ Metric.closedBall x b.rOut := by
  rw [← b.tsupport_eq]
  exact tsupport_comp_subset Complex.ofReal_zero b

open KernelLimit in
private theorem regular_zero {K : Kernel (n := n) ⊤} {S : Set (E n)} (hs : IsCompact S)
    (h : ∀ u v : TestSpace (n := n) ⊤, Disjoint (tsupport v ×ˢ tsupport u) (S ×ˢ S) → kernelAction K u v = 0)
    {g : E n × E n → ℂ} (hg : ContDiffOn ℝ ∞ g (KernelLimit.offDiag (n := n) ⊤))
    (he : ∀ φ : KernelTest (n := n) ⊤, tsupport φ ⊆ KernelLimit.offDiag (n := n) ⊤ → K φ = kernelPairing g φ)
    (z : E n × E n) (hz : z ∈ KernelLimit.offDiag (n := n) ⊤) (hn : z ∉ S ×ˢ S) : g z = 0 := by
  by_contra hne
  let d := conj (g z)
  have pos : 0 < (d * g z).re := by
    unfold d
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    positivity
  have op := open_offDiag (n := n) ⊤
  have c : ContinuousAt (fun p => (d * g p).re) z :=
    Complex.continuous_re.continuousAt.comp (f := fun p => d * g p) (continuousAt_const.mul (hg.continuousOn.continuousAt (op.mem_nhds hz)))
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem (op.mem_nhds hz) ((hs.isClosed.prod hs.isClosed).isOpen_compl.mem_nhds hn))
      (c.eventually (lt_mem_nhds pos)))
  let b (x : E n) : ContDiffBump x := ⟨r/2,r,by positivity,by linarith⟩
  let φ := kernelTensor (testBump (b z.1)) (testBump (b z.2))
  have sb : tsupport (testBump (b z.1)) ×ˢ tsupport (testBump (b z.2)) ⊆
      Metric.closedBall z r := by
    rw [← closedBall_prod_same z.1 z.2]
    exact Set.prod_mono (bumpSupport _) (bumpSupport _)
  have sf : tsupport φ ⊆ Metric.closedBall z r := (ProperAction.tensor_support _ _).trans sb
  have zero : kernelPairing g φ = 0 :=
    (he φ (fun _ hp => (sub (sf hp)).1.1)).symm.trans
      (h _ _ (Set.disjoint_left.mpr fun _ hp => (sub (sb hp)).1.2))
  have cg : Continuous (fun p => g p * φ p) := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ tsupport φ
    · exact (hg.continuousOn.continuousAt (op.mem_nhds (sub (sf hp)).1.1)).mul
        φ.continuous.continuousAt
    apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hp] with q hq
    simp [image_eq_zero_of_notMem_tsupport hq]
  have ig : Integrable (fun p => g p * φ p) :=
    cg.integrable_of_hasCompactSupport (φ.hasCompactSupport.of_isClosed_subset
      (isClosed_tsupport _) tsupport_mul_subset_right)
  let F := fun p => (d * (g p * φ p)).re
  have eq (p) : F p = (d * g p).re * (b z.1 p.1 * b z.2 p.2) := by
    change (d * (g p * ((↑(b z.1 p.1) : ℂ) * ↑(b z.2 p.2)))).re = _
    rw [← Complex.ofReal_mul,← mul_assoc]
    simp [Complex.mul_re]
  have hp : 0 ≤ F := by
    intro p
    by_cases ht : p ∈ tsupport φ
    · rw [eq]
      exact mul_nonneg (le_of_lt (sub (sf ht)).2) (mul_nonneg (b _).nonneg (b _).nonneg)
    simp [F,image_eq_zero_of_notMem_tsupport ht]
  have hpos : F z ≠ 0 := by
    rw [eq,(b z.1).eventuallyEq_one.eq_of_nhds,(b z.2).eventuallyEq_one.eq_of_nhds]
    simpa using pos.ne'
  have hi := ig.const_mul d
  have cf : Continuous F := Complex.continuous_re.comp ((continuous_const (y := d)).mul cg)
  have nz := integral_pos_of_integrable_nonneg_nonzero cf hi.re hp hpos
  have e : (∫ p, F p) = 0 := by
    refine (integral_re hi).trans ?_
    rw [integral_const_mul,show (∫ p, g p * φ p) = 0 from zero,mul_zero,map_zero]
  exact nz.ne' e

open KernelLimit in
private theorem proper (hn : 2 ≤ n) (w : Weight n) (K : Kernel (n := n) ⊤)
    (hsmooth : SmoothOffDiagonal K)
    (act : ∀ u v, kernelAction K u v = testPairing (normal w u) v) :
    ProperlySupported K := by
  obtain ⟨S,hs,h⟩ := LineAdjoint.support hn w
  obtain ⟨g,hg,he⟩ := hsmooth
  have van (u v : TestSpace (n := n) ⊤)
      (hd : Disjoint (tsupport v ×ˢ tsupport u) (S ×ˢ S)) : kernelAction K u v = 0 := by
    rw [act,testPairing]
    apply integral_eq_zero_of_ae
    filter_upwards
    intro x
    by_cases hx : v x = 0
    · simp [hx]
    suffices normal w u x = 0 by simp [this]
    apply integral_eq_zero_of_ae
    filter_upwards
    intro θ
    apply integral_eq_zero_of_ae
    filter_upwards
    intro t
    by_contra H
    exact Set.disjoint_left.mp hd
      (show (x,x+t • θ.val) ∈ tsupport v ×ˢ tsupport u from
        ⟨subset_tsupport _ hx,subset_tsupport _ (right_ne_zero_of_mul H)⟩)
      (h x θ t (left_ne_zero_of_mul H))
  have incl (z) (hz : z ∈ kernelSupport K) : z.1 = z.2 ∨ z ∈ S ×ˢ S := by
    by_contra! H
    let W := offDiag (n := n) ⊤ ∩ (S ×ˢ S)ᶜ
    apply hz.2
    refine mem_sUnion.mpr ⟨W,⟨(open_offDiag _).inter (hs.isClosed.prod hs.isClosed).isOpen_compl,
      fun _ hw => hw.1.1,?_⟩,⟨hz.1,H.1⟩,H.2⟩
    intro φ hφ
    rw [he φ (fun _ hp => (hφ hp).1),kernelPairing]
    apply integral_eq_zero_of_ae
    filter_upwards
    intro p
    by_cases hp : p ∈ tsupport φ
    · rw [regular_zero hs van hg he p (hφ hp).1 (hφ hp).2,zero_mul]; rfl
    rw [show φ p = 0 from image_eq_zero_of_notMem_tsupport hp,mul_zero]; rfl
  intro C _ hc
  have htop : ∀ A : Set (E n × E n), A ⊆ (kernelDomain (n := n) ⊤ : Set _) := fun _ _ _ => ⟨trivial,trivial⟩
  constructor
  · have eq : kernelSupport K ∩ Prod.fst ⁻¹' C = kernelSupport K ∩ C ×ˢ (C ∪ S) := by
      ext z
      refine ⟨fun hz => ⟨hz.1,hz.2,?_⟩,fun hz => ⟨hz.1,hz.2.1⟩⟩
      rcases incl z hz.1 with e|s
      · exact Or.inl (e ▸ (show z.1 ∈ C from hz.2))
      exact Or.inr s.2
    rw [eq]
    exact ProperAction.compact_support_piece (hc.prod (hc.union hs)) (htop _)
  · have eq : kernelSupport K ∩ Prod.snd ⁻¹' C = kernelSupport K ∩ (C ∪ S) ×ˢ C := by
      ext z
      refine ⟨fun hz => ⟨hz.1,?_,hz.2⟩,fun hz => ⟨hz.1,hz.2.2⟩⟩
      rcases incl z hz.1 with e|s
      · exact Or.inl (e.symm ▸ (show z.2 ∈ C from hz.2))
      exact Or.inr s.1
    rw [eq]
    exact ProperAction.compact_support_piece ((hc.union hs).prod hc) (htop _)

theorem visibility_conditional (scalar : Conic.Expected.scalarPrincipal)
    (rep : Conic.Expected.representative) : Expected.visibility := by
  refine ⟨LineAdjoint.hilbert,LineEquator.counting,?_⟩
  intro k hk w
  let : NeZero k := ⟨by omega⟩
  obtain ⟨χ,hχ,hfull⟩ := fullCut (by omega) w
  obtain ⟨κ,a,ha,hformula⟩ := normalExpansion hk w χ hχ
  have hp := KernelLimit.leftAmplitude (U := ⊤) ha.1
  obtain ⟨K,hK,_⟩ := KernelLimit.distributionLimit hp
  obtain ⟨g,hg,he,_⟩ := KernelLimit.regular hp hK
  have off : SmoothOffDiagonal K := ⟨g,hg,he⟩
  have left : HasLeftSymbol (-1) K (localSymbol w χ) := by
    refine ⟨ha.1,K,hK,?_⟩
    rw [sub_self]
    exact ⟨fun _ => 0,contDiffOn_const,fun φ => by simp [kernelPairing]⟩
  have loc : HasLocalLeftSymbol ⊤ (-1) K (localSymbol w χ) :=
    ⟨K,⟨le_rfl,fun _ => rfl⟩,left⟩
  have principal : PrincipalHomogeneous univ (-1) (localSymbol w χ) (a 0) :=
    ⟨κ,a,ha,fun _ _ _ _ => rfl⟩
  have act (u v) : kernelAction K u v = testPairing (normal w u) v := by
    rw [KernelLimit.agreement ha.1 hK,exactOp w hχ hfull]
  refine ⟨χ,K,a 0,hχ,exactOp w hχ hfull,act,
    ⟨⟨off,fun x hx => ⟨⊤,hx,K,⟨le_rfl,fun _ => rfl⟩,_,hp,hK⟩⟩,
      fun x hx => ⟨⊤,hx,_,loc,κ,a,ha⟩⟩,
    proper (by omega) w K off act,left,principal,?_⟩
  intro x v R hR
  refine ⟨fun e => hformula x v e R hR,?_⟩
  obtain ⟨_,_,hf⟩ := frames v
  obtain ⟨e,_⟩ := hf v (Metric.mem_ball_self (by norm_num))
  have hn : R • v.val ≠ 0 := smul_ne_zero hR.ne'
    (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp v.property]; norm_num))
  refine ((rep loc _ trivial).2.trans (scalar principal (x,R • v.val) trivial hn)).trans ?_
  rw [hformula x v e R hR,
    mul_ne_zero_iff,visible w x v e]
  exact and_iff_right (div_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) (Complex.ofReal_ne_zero.mpr hR.ne'))

end JointExpansions.AN19.WeightedNormal

theorem _root_.«JointExpansions».«AN19».«WeightedNormal».«visibility» : _root_.«JointExpansions».«AN19».«WeightedNormal».«Expected».«visibility» :=
  @_root_.«JointExpansions».«AN19».«WeightedNormal».«visibility_conditional» (@_root_.«JointExpansions».«AN19».«Conic».«scalarPrincipal») (@_root_.«JointExpansions».«AN19».«Conic».«representative»)
