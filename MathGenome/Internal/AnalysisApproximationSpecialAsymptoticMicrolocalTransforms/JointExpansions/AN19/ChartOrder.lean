import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ChartOrder
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CoordinateAmplitude

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.ChartOrder
open ChartTransport Coordinate
variable {n q : ℕ} {A : SmoothAtlas n} {i j : A.Index} {D : FrameBundle A q}
  {V : Opens (E n)} {f g : A.Base → ℂ} {K : Kernel (patch A i)} {T : BundleKernel D D}
  {b : Sym n}

private lemma op (A : SmoothAtlas n) (i j : A.Index) : IsOpen (overlap A i j) :=
  (A.chart j).isOpen_inter_preimage_symm (A.chart i).open_source

private lemma back {x : E n} (hx : x ∈ overlap A i j) :
    (A.chart i).symm (transition A i j x) = (A.chart j).symm x :=
  (A.chart i).left_inv hx.2

private lemma maps {x : E n} (hx : x ∈ overlap A i j) :
    transition A i j x ∈ overlap A j i :=
  ⟨(A.chart i).map_source hx.2, show (A.chart i).symm _ ∈ (A.chart j).source by
    rw [back hx]; exact (A.chart j).map_target hx.1⟩

private lemma inv {x : E n} (hx : x ∈ overlap A i j) :
    transition A j i (transition A i j x) = x := by
  unfold transition
  rw [(A.chart i).left_inv hx.2, (A.chart j).right_inv hx.1]

private lemma deriv {x : E n} (hx : x ∈ overlap A i j) :
    HasFDerivAt (transition A i j) (fderiv ℝ (transition A i j) x) x :=
  (((A.smooth i j).contDiffAt ((op A i j).mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt

private lemma cancel {x : E n} (hx : x ∈ overlap A i j) :
    absJacobian (transition A j i) (transition A i j x) *
      absJacobian (transition A i j) x = 1 := by
  have he : transition A j i ∘ transition A i j =ᶠ[𝓝 x] id :=
    ((op A i j).eventually_mem hx).mono fun _ h => inv h
  have e := ((deriv (maps hx)).comp x (deriv hx)).fderiv.symm.trans
    (he.fderiv_eq.trans fderiv_id)
  unfold absJacobian
  rw [← abs_mul, ← LinearMap.det_comp]
  change |LinearMap.det (((fderiv ℝ (transition A j i) (transition A i j x)).comp (fderiv ℝ (transition A i j) x)).toLinearMap)| = 1
  rw [e]
  simp


private lemma changeIntegral (A : SmoothAtlas n) (i j : A.Index)
    (u v : Base n → ℂ)
    (hu : ∀ z, z ∉ overlap A j i ×ˢ overlap A j i → u z = 0)
    (hv : ∀ z, z ∉ overlap A i j ×ˢ overlap A i j → v z = 0)
    (he : ∀ z ∈ overlap A i j ×ˢ overlap A i j,
      ((absJacobian (transition A i j) z.1 * absJacobian (transition A i j) z.2 : ℝ) : ℂ) *
        u (transition A i j z.1, transition A i j z.2) = v z) :
    (∫ z, u z ∂(euclideanVolume n).prod (euclideanVolume n)) =
      ∫ z, v z ∂(euclideanVolume n).prod (euclideanVolume n) := by
  let F := transition A i j
  let G := transition A j i
  let S := overlap A i j ×ˢ overlap A i j
  let H := Prod.map F F
  have hi : Set.LeftInvOn (Prod.map G G) H S :=
    fun _ hz => Prod.ext (inv hz.1) (inv hz.2)
  have im : H '' S = overlap A j i ×ˢ overlap A j i := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨maps hz.1,maps hz.2⟩
    · intro z hz
      exact ⟨(G z.1,G z.2),⟨maps hz.1,maps hz.2⟩,Prod.ext (inv hz.1) (inv hz.2)⟩
  let d := fun z : Base n => (fderiv ℝ F z.1).prodMap (fderiv ℝ F z.2)
  have hd : ∀ z ∈ S, HasFDerivWithinAt H (d z) S z :=
    fun z hz => ((deriv hz.1).prodMap (p := z) (deriv hz.2)).hasFDerivWithinAt
  have hs : MeasurableSet S := ((op A i j).prod (op A i j)).measurableSet
  unfold euclideanVolume
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hu, ← im,
    integral_image_eq_integral_abs_det_fderiv_smul _ hs hd hi.injOn,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hv]
  apply setIntegral_congr_fun hs
  intro z hz
  dsimp only
  rw [Complex.real_smul]
  change ((|LinearMap.det (LinearMap.prodMap (fderiv ℝ F z.1).toLinearMap
    (fderiv ℝ F z.2).toLinearMap)| : ℝ) : ℂ) * _ = _
  rw [LinearMap.det_prodMap, abs_mul]
  exact he z hz

private def factor (D : FrameBundle A q) (i j : A.Index) (f g : A.Base → ℂ)
    (a r : Fin q) (z : Base n) : ℂ :=
  (∑ c, D.S j i (transition A i j z.1) a c * D.S i j z.2 c r) *
    f ((A.chart j).symm z.1) * g ((A.chart j).symm z.2)

private lemma factorSmooth (hw : Weights A i f g) (hs : (V : Set _) ⊆ overlap A i j)
    (a r : Fin q) :
    ContDiffOn ℝ ∞ (factor D i j f g a r) (kernelDomain V) := by
  have h1 : Set.MapsTo Prod.fst (kernelDomain V : Set (Base n)) (overlap A i j) :=
    fun _ hz => hs hz.1
  have h2 : Set.MapsTo Prod.snd (kernelDomain V : Set (Base n)) (overlap A i j) :=
    fun _ hz => hs hz.2
  apply ContDiffOn.mul _ ((hw.2.2.2.2.2 j).comp contDiffOn_snd (fun _ hz => (h2 hz).1))
  apply ContDiffOn.mul _ ((hw.2.2.2.2.1 j).comp contDiffOn_fst (fun _ hz => (h1 hz).1))
  apply ContDiffOn.sum
  intro c _
  exact (((D.smooth j i a c).comp (A.smooth i j) (fun _ h => maps h)).comp
    contDiffOn_fst h1).mul ((D.smooth i j c r).comp contDiffOn_snd h2)

private lemma combined (hl : Lifted D i f g K T) (j : A.Index) (a r : Fin q)
    (φ : KernelTest (patch A j)) :
    ∃ ψ : KernelTest (patch A i), diagonalKernel T j a r φ = K ψ ∧
      (∀ z, z ∉ overlap A j i ×ˢ overlap A j i → ψ z = 0) ∧
      ∀ z ∈ overlap A i j ×ˢ overlap A i j,
        ψ (transition A i j z.1, transition A i j z.2) =
          factor D i j f g a r z * φ z *
            (absJacobian (transition A j i) (transition A i j z.1) : ℂ) := by
  obtain ⟨p,hp,he⟩ := hl j j a r φ
  refine ⟨∑ c, p c c, by rw [map_sum]; exact he, ?_, ?_⟩
  · intro z hz
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun c _ => by rw [hp, Set.indicator_of_notMem hz]
  · intro z hz
    have hm : (transition A i j z.1, transition A i j z.2) ∈ overlap A j i ×ˢ overlap A j i :=
      ⟨maps hz.1,maps hz.2⟩
    rw [FunLike.coe_sum, Finset.sum_apply]
    unfold factor
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    rw [hp, Set.indicator_of_mem hm]
    simp only [inv hz.1, inv hz.2, Prod.mk.eta]
    ring!

private def coeff (F : E n → E n) (w : Base n → ℂ) (b : Sym n) (z : Base n) (ξ : E n) :=
  (w z * (absJacobian F z.2 : ℂ)) * b (F z.1,ξ)

private lemma orig (F : E n → E n) (w : Base n → ℂ) (b : Sym n) (χ ε) (z : Base n) :
    original F (coeff F w b) χ ε z = (w z * (absJacobian F z.2 : ℂ)) *
      cutoffKernel (KernelLimit.left b) χ ε (F z.1,F z.2) := by
  unfold original cutoffKernel inverseFourier
  rw [mul_left_comm (w z * _)]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [coeff, KernelLimit.left]
  ring

private lemma converge (hl : Lifted D i f g K T) (hk : IsAmplitudeKernel (KernelLimit.left b) K)
    (hs : (V : Set _) ⊆ overlap A i j) (a r : Fin q) (χ) (hc : FrequencyCutoff χ)
    (φ : KernelTest V) :
    Tendsto (fun ε => kernelPairing (original (transition A i j)
      (coeff (transition A i j) (factor D i j f g a r) b) χ ε) φ) (𝓝[>] 0)
      (𝓝 (diagonalKernel T j a r (extendKernelTest (fun _ h => (hs h).1) φ))) := by
  obtain ⟨ψ,he,h0,hψ⟩ := combined hl j a r (extendKernelTest (fun _ h => (hs h).1) φ)
  rw [he]
  apply (hk χ hc ψ).congr
  intro ε
  unfold kernelPairing
  apply changeIntegral A i j
  · intro z hz
    exact mul_eq_zero_of_right _ (h0 z hz)
  · intro z hz
    exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun h =>
      hz (Set.prod_mono hs hs (φ.tsupport_subset h))))
  · intro z hz
    rw [hψ z hz, orig, Complex.ofReal_mul]
    have e := congrArg Complex.ofReal (cancel hz.1)
    rw [Complex.ofReal_mul, Complex.ofReal_one] at e
    change _ * (_ * (_ * φ z * _)) = _
    conv_rhs => rw [← mul_one (_ * φ z), ← e]
    ring!

private lemma onOverlap (hw : Weights A i f g) (hl : Lifted D i f g K T)
    (hb : IsSymbol Set.univ 0 b) (hk : IsAmplitudeKernel (KernelLimit.left b) K)
    (a r : Fin q) {x : E n} (hx : x ∈ overlap A i j) :
    ∃ V : Opens (E n), x ∈ V ∧ ∃ L : Kernel V, KernelRestriction (diagonalKernel T j a r) L ∧
      ∃ p, IsAmplitude V 0 p ∧ IsAmplitudeKernel p L := by
  let F := transition A i j
  have hn : (fderiv ℝ F x).det ≠ 0 := by
    have h := right_ne_zero_of_mul_eq_one (cancel hx)
    exact fun e => h (abs_eq_zero.mpr e)
  obtain ⟨W,hxW,hs,hP⟩ := patches (F := F) (op A i j) (A.smooth i j) x hx hn
  let w := factor D i j f g a r
  have ha : IsAmplitude W 0 (transport F (coeff F w b)) := by
    have eq : transport F (coeff F w b) = weighted F (fun z => w z * density false F z) b := by
      funext z
      simp only [transport,coeff,weighted,base,coord,density,jac, Bool.false_eq_true, ite_false,
        absJacobian, ContinuousLinearMap.det]
      ring!
    rw [eq]
    exact (weighted_order (fun _ _ => Set.mem_univ _) ((factorSmooth (D := D) hw hs a r).mul
      (density_smooth hP false)) hb).amplitude hP
  obtain ⟨L,hL,ht⟩ := controlled_limit hP ha
  refine ⟨W,hxW,L,⟨fun _ h => (hs h).1,fun φ => ?_⟩,_,ha,hL⟩
  obtain ⟨χ,hχ⟩ := KernelLimit.exists_cutoff n
  exact tendsto_nhds_unique (converge hl hk hs a r χ hχ φ) (ht χ hχ φ).1

private lemma baseSymbol {u : E n → ℂ} (hu : ContDiffOn ℝ ∞ u (V : Set _)) :
    IsSymbol V 0 (fun z => u z.1) := by
  let L := ContinuousLinearMap.fst ℝ (E n) (E n)
  refine ⟨V.isOpen, hu.comp L.contDiff.contDiffOn (fun _ h => h.1), ?_⟩
  intro X hs hc α β
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    ((KernelLimit.smooth_partials V.isOpen hu (coords α)).continuousOn.mono hs)
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x hx ξ
  unfold mixed
  rw [show (fun z : Base n => u z.1) = u ∘ L from rfl,
    KernelLimit.pull_partials V.isOpen hu L _ _ (hs hx), List.map_append, List.map_map,
    List.map_map]
  cases h : coords β with
  | nil =>
    have e : (∑ i, β i) = 0 := by
      simpa [coords,List.length_flatMap,← List.sum_toFinset _ (List.nodup_finRange n)]
        using congrArg List.length h
    rw [e]
    simp only [List.map_nil, List.append_nil, Nat.cast_zero, sub_zero, Real.rpow_zero, mul_one]
    change ‖partials ((coords α).map id) u x‖ ≤ _
    rw [List.map_id]
    exact (hC x hx).trans (le_max_left _ _)
  | cons v vs =>
    rw [KernelLimit.partials_zero_dir _ _ (by simp only [List.mem_append,List.map_cons]; exact Or.inr (List.mem_cons.mpr (.inl rfl))), Pi.zero_apply, norm_zero]
    exact mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

private lemma offSupport (hl : Lifted D i f g K T) (a r : Fin q)
    {x : E n} (hx : x ∈ patch A j) (ho : (A.chart j).symm x ∉ tsupport f) :
    ∃ V : Opens (E n), x ∈ V ∧ ∃ L : Kernel V, KernelRestriction (diagonalKernel T j a r) L ∧
      ∃ p, IsAmplitude V 0 p ∧ IsAmplitudeKernel p L := by
  let W : Opens (E n) := ⟨_, (A.chart j).isOpen_inter_preimage_symm
    (isClosed_tsupport f).isOpen_compl⟩
  have hs : W ≤ patch A j := fun _ h => h.1
  have ha : IsAmplitude (n := n) W 0 (KernelLimit.left (fun _ => 0)) :=
    KernelLimit.leftAmplitude (baseSymbol (V := W) (u := fun _ => 0) contDiffOn_const)
  refine ⟨W,⟨hx,ho⟩,0,⟨hs,?_⟩,_,ha,?_⟩
  · intro φ
    obtain ⟨ψ,he,h0,hψ⟩ := combined hl j a r (extendKernelTest hs φ)
    have eq : ψ = 0 := by
      apply TestFunction.ext
      intro z
      change ψ z = 0
      by_cases hz : z ∈ overlap A j i ×ˢ overlap A j i
      · let y := (transition A j i z.1, transition A j i z.2)
        have e := hψ y ⟨maps hz.1,maps hz.2⟩
        rw [show (transition A i j y.1,transition A i j y.2) = z from
          Prod.ext (inv hz.1) (inv hz.2)] at e
        rw [e]
        by_cases hy : y ∈ tsupport φ
        · have hf : (A.chart j).symm y.1 ∉ tsupport f := (φ.tsupport_subset hy).1.2
          simp [factor,image_eq_zero_of_notMem_tsupport hf]
        · rw [show extendKernelTest hs φ y = 0 from image_eq_zero_of_notMem_tsupport hy]
          simp
      exact h0 z hz
    rw [he,eq,map_zero]
    rfl
  · intro χ _ φ
    simp [kernelPairing,cutoffKernel,KernelLimit.left,inverseFourier]

private lemma selfTrans {x : E n} (hx : x ∈ patch A i) : transition A i i x = x :=
  (A.chart i).right_inv hx

private lemma selfJac {x : E n} (hx : x ∈ patch A i) : absJacobian (transition A i i) x = 1 := by
  have h : transition A i i =ᶠ[𝓝 x] id :=
    ((patch A i).isOpen.eventually_mem hx).mono fun _ hy => selfTrans hy
  simp [absJacobian,h.fderiv_eq]

private lemma selfOriginal (a r : Fin q) (χ ε) (z : Base n)
    (hx : z.1 ∈ patch A i) (hy : z.2 ∈ patch A i) (hg : g ((A.chart i).symm z.2) = 1) :
    original (transition A i i) (coeff (transition A i i) (factor D i i f g a r) b) χ ε z =
      cutoffKernel (KernelLimit.left (fun t =>
        if a = r then f ((A.chart i).symm t.1) * b t else 0)) χ ε z := by
  unfold original cutoffKernel
  rw [selfTrans hx,selfTrans hy]
  congr 1
  funext ξ
  unfold coeff factor
  rw [selfTrans hx, selfJac hy, D.unit i _ hx, D.unit i _ hy, hg, ← Matrix.mul_apply,
    Matrix.one_mul, Matrix.one_apply]
  by_cases h : a = r <;> simp [KernelLimit.left,h]

private lemma fullSymbol (hw : Weights A i f g) (hl : Lifted D i f g K T)
    (hb : IsSymbol Set.univ 0 b) (hk : IsAmplitudeKernel (KernelLimit.left b) K)
    {x : A.Base} (hx : x ∈ tsupport f) (hg : ∀ᶠ y in 𝓝 x, g y = 1) (a r : Fin q) :
    ∃ V : Opens (E n), A.chart i x ∈ V ∧ HasLocalLeftSymbol V 0 (diagonalKernel T i a r)
      (fun z => if a = r then f ((A.chart i).symm z.1) * b z else 0) := by
  obtain ⟨O,hO,ho,hxO⟩ := mem_nhds_iff.mp hg
  let W : Opens (E n) := ⟨_,(A.chart i).isOpen_inter_preimage_symm ho⟩
  have hs : W ≤ patch A i := fun _ h => h.1
  have hW : (W : Set _) ⊆ overlap A i i :=
    fun _ h => ⟨hs h,(A.chart i).map_target (hs h)⟩
  have hxi := hw.2.1 hx
  have hm : A.chart i x ∈ W :=
    ⟨(A.chart i).map_source hxi, show (A.chart i).symm (A.chart i x) ∈ O by
      rw [(A.chart i).left_inv hxi]; exact hxO⟩
  let s : Sym n := fun z => if a = r then f ((A.chart i).symm z.1) * b z else 0
  have hbW : IsSymbol W 0 b :=
    ⟨W.isOpen,hb.2.1.mono (Set.prod_mono (Set.subset_univ _) (Set.Subset.rfl)),
      fun X _ hc => hb.2.2 X (Set.subset_univ _) hc⟩
  have hS : IsSymbol W 0 s := by
    by_cases h : a = r
    · have hF := baseSymbol (V := W) ((hw.2.2.2.2.1 i).mono hs)
      simpa only [s,h,ite_true,zero_add,Pi.mul_def,Function.comp_def] using
        (C01_02.symbol_rules hF).2.1 hbW
    · simpa only [s,h,ite_false] using (baseSymbol (V := W) (u := fun _ => 0) contDiffOn_const)
  obtain ⟨L,hL,_⟩ := KernelLimit.distributionLimit (KernelLimit.leftAmplitude hS)
  refine ⟨W,hm,L,⟨hs,?_⟩,hS,L,hL,?_⟩
  · intro φ
    obtain ⟨χ,hχ⟩ := KernelLimit.exists_cutoff n
    refine tendsto_nhds_unique (converge hl hk hW a r χ hχ φ) ((hL χ hχ φ).congr ?_)
    intro ε
    unfold kernelPairing
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ tsupport φ
    · obtain ⟨h1,h2⟩ := φ.tsupport_subset hz
      exact congrArg (· * φ z) (selfOriginal (D := D) (f := f) (g := g) (b := b)
        a r χ ε z (hs h1) (hs h2) (hO h2.2)).symm
    · simp [image_eq_zero_of_notMem_tsupport hz]
  · rw [sub_self]
    exact ⟨fun _ => 0,contDiffOn_const,fun φ => by simp [kernelPairing]⟩

theorem order_conditional : Expected.order := by
  intro n q _ A D i f g K T hw hl hd hg b hb hk
  refine ⟨⟨hd,?_⟩,fun x hx => fullSymbol hw hl hb hk hx (hg x hx)⟩
  intro j a r
  constructor
  · obtain ⟨k,hs,he⟩ := hd j j a r
    have sub : KernelLimit.offDiag (patch A j) ⊆
        {z : Base n | z ∈ rectangle (patch A j) (patch A j) ∧
          (A.chart j).symm z.1 ≠ (A.chart j).symm z.2} :=
      fun _ h => ⟨h.1,fun e => h.2 ((A.chart j).symm.injOn h.1.1 h.1.2 e)⟩
    exact ⟨k,hs.mono sub,fun φ hφ => he φ (hφ.trans sub)⟩
  · intro x hx
    by_cases h : (A.chart j).symm x ∈ tsupport f
    · exact onOverlap hw hl hb hk a r (j := j) (x := x) ⟨hx, hw.2.1 h⟩
    · exact offSupport hl a r hx h

end JointExpansions.AN19.ChartOrder

theorem _root_.«JointExpansions».«AN19».«ChartOrder».«order» : _root_.«JointExpansions».«AN19».«ChartOrder».«Expected».«order» :=
  @_root_.«JointExpansions».«AN19».«ChartOrder».«order_conditional»
