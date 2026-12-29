import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.KernelLimit
import Mathlib.Analysis.Calculus.ParametricIntegral
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CoordinateAmplitude
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open MeasureTheory TopologicalSpace Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.Coordinate
variable {n : ℕ} {F : E n → E n} {V : Opens (E n)}

theorem meanDF_diag (F : E n → E n) (t : E n) :
    meanDF F (t,t) = fderiv ℝ F t := by
  simp [meanDF, intervalIntegral.integral_const]

lemma segment_mem {U : Set (E n)} (hc : Convex ℝ U) {z : Base n}
    (hz : z ∈ U ×ˢ U) {r : ℝ} (hr : r ∈ Set.uIcc (0 : ℝ) 1) :
    z.2 + r • (z.1 - z.2) ∈ U := by
  rw [Set.uIcc_of_le zero_le_one] at hr
  convert hc hz.2 hz.1 (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r) using 1
  module

lemma df_path {U : Set (E n)} (ho : IsOpen U) (hc : Convex ℝ U)
    (hf : ContDiffOn ℝ ∞ F U) {z : Base n} (hz : z ∈ U ×ˢ U) :
    ContinuousOn (fun r : ℝ => fderiv ℝ F (z.2 + r • (z.1 - z.2))) (Set.uIcc 0 1) :=
  (hf.continuousOn_fderiv_of_isOpen ho (by simp)).comp
    (by fun_prop : ContinuousOn (fun r : ℝ => z.2 + r • (z.1 - z.2)) _)
    (fun _ h => segment_mem hc hz h)

theorem geometry : Expected.geometry := by
  intro n V F h z hz
  refine ⟨?_, meanDF_diag _ _⟩
  have hc := df_path V.isOpen h.1 h.2.1 (z := z) hz
  unfold meanDF
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable)]
  have hd (r : ℝ) (hr : r ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => F (z.2 + s • (z.1 - z.2)))
        (fderiv ℝ F (z.2 + r • (z.1 - z.2)) (z.1 - z.2)) r := by
    have hm := segment_mem h.1 (z := z) hz hr
    have hf := (h.2.1.contDiffAt (V.isOpen.mem_nhds hm)).differentiableAt (by simp)
    exact hf.hasFDerivAt.comp_hasDerivAt r (by
      simpa using (((hasDerivAt_id' r).smul_const (z.1 - z.2)).const_add z.2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hc.clm_apply continuousOn_const).intervalIntegrable)]
  simp [add_sub_cancel]

theorem patches : Expected.patches := by
  intro n U F ho hf t ht hn
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    (ContinuousLinearMap.continuous_det.continuousAt (x := fderiv ℝ F t))
    _ (abs_pos.mpr hn)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds ht)
    (((hf.continuousOn_fderiv_of_isOpen ho (by simp)).continuousAt
      (ho.mem_nhds ht)).preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hδ))))
  have hs : Metric.ball t r ⊆ U := fun _ hx => (hsub hx).1
  have hv := convex_ball t r
  refine ⟨⟨Metric.ball t r, Metric.isOpen_ball⟩, Metric.mem_ball_self hr, hs, hv,
    hf.mono hs, ?_⟩
  intro z hz
  have hc := df_path Metric.isOpen_ball hv (hf.mono hs) (z := z) hz
  have hb : dist (meanDF F z) (fderiv ℝ F t) < δ := by
    rw [dist_eq_norm]
    have he := intervalIntegral.integral_sub (hc.intervalIntegrable (μ := volume))
      (intervalIntegrable_const (c := fderiv ℝ F t))
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at he
    unfold meanDF
    rw [← he]
    apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ / 2) ?_)
    · simpa using half_lt_self hδ
    intro x hx
    rw [← dist_eq_norm]
    exact le_of_lt ((hsub (segment_mem hv (z := z) hz (Set.uIoc_subset_uIcc hx))).2)
  have ha := hd hb
  intro he
  simp [he] at ha

lemma adjoint_det (A : EndR n) : (ContinuousLinearMap.adjoint A).det = A.det := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  change LinearMap.det (ContinuousLinearMap.adjoint A).toLinearMap = LinearMap.det A.toLinearMap
  rw [← ContinuousLinearMap.adjoint_toLinearMap, ← LinearMap.det_toMatrix b.toBasis,
    LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose, LinearMap.det_toMatrix, star_trivial]

lemma adjoint_equiv (A : EndR n) (h : A.det ≠ 0) :
    ∃ e : E n ≃L[ℝ] E n, e.toContinuousLinearMap = ContinuousLinearMap.adjoint A := by
  have hn : (ContinuousLinearMap.adjoint A).det ≠ 0 := by rwa [adjoint_det]
  exact ⟨(LinearMap.equivOfDetNeZero (ContinuousLinearMap.adjoint A).toLinearMap hn).toContinuousLinearEquiv, rfl⟩

theorem substitution : Expected.substitution := by
  intro n V F h b χ ε z hz
  let A := meanDF F z
  have hn : A.det ≠ 0 := h.2.2 z hz
  obtain ⟨e,he⟩ := adjoint_equiv A hn
  have hi (ξ : E n) : dualInv A (ContinuousLinearMap.adjoint A ξ) = ξ := by
    unfold dualInv
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact e.symm_apply_apply ξ
  have hb : Function.Bijective (ContinuousLinearMap.adjoint A) := by
    rw [← he]
    exact e.bijective
  unfold original changed inverseFourier euclideanVolume
  congr 1
  symm
  rw [← MeasureTheory.setIntegral_univ (μ := volume),
    ← (Set.image_univ.trans hb.2.range_eq), integral_image_eq_integral_abs_det_fderiv_smul volume
      MeasurableSet.univ (fun _ _ => (ContinuousLinearMap.adjoint A).hasFDerivAt.hasFDerivWithinAt)
      hb.1.injOn, MeasureTheory.setIntegral_univ]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [transport, regulator, Prod.mk.eta, dot, ContinuousLinearMap.adjoint_inner_right,
    adjoint_det, (geometry h z hz).1, Complex.real_smul]
  dsimp [A] at hi
  rw [hi]
  have hne : (↑|A.det| : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr hn
  dsimp [A] at hne
  field_simp
  dsimp [A]
  ring

lemma diag_ne (h : Patch V F) {t : E n} (ht : t ∈ V) : (fderiv ℝ F t).det ≠ 0 := by
  rw [← meanDF_diag]
  exact h.2.2 (t,t) ⟨ht,ht⟩

lemma jac_diag (half : Bool) (F : E n → E n) (t : E n) :
    jac half F (t,t) = |(fderiv ℝ F t).det| := by
  cases half <;> simp [jac, ← sq, Real.sqrt_sq_eq_abs]

theorem scalar_diag (h : Patch V F) (a : Sym n) (half : Bool)
    {t : E n} (ht : t ∈ V) (ζ : E n) :
    transport F (scalar half F a) (t,t,ζ) = a (F t, dualInv (fderiv ℝ F t) ζ) := by
  simp only [transport, scalar, jac_diag, meanDF_diag]
  exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (diag_ne h ht)))

theorem frame_diag {p q : ℕ} (h : Patch V F) (a : Base n → Mat p q)
    (T : E n → Mat p p) (S : E n → Mat q q) (half : Bool) (i : Fin p) (j : Fin q)
    {t : E n} (ht : t ∈ V) (ζ : E n) :
    transport F (framed half F a T S i j) (t,t,ζ) =
      ((T t)⁻¹ * a (F t,dualInv (fderiv ℝ F t) ζ) * S t) i j := by
  simp only [transport, framed, jac_diag, meanDF_diag]
  exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (diag_ne h ht)))

section Average
variable {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {D : Set (X × ℝ)} {U : Set X} {g : X × ℝ → W}

def baseD (g : X × ℝ → W) (w : X × ℝ) :=
  (fderiv ℝ g w).comp (ContinuousLinearMap.inl ℝ X ℝ)

omit [FiniteDimensional ℝ X] in
lemma baseD_smooth (ho : IsOpen D) (hg : ContDiffOn ℝ ∞ g D) :
    ContDiffOn ℝ ∞ (baseD g) D :=
  (hg.fderiv_of_isOpen ho (m := ∞) (by simp)).clm_comp contDiffOn_const

omit [FiniteDimensional ℝ X] in
lemma slice_int (hs : U ×ˢ Set.Icc (0 : ℝ) 1 ⊆ D) (hg : ContDiffOn ℝ ∞ g D)
    {x : X} (hx : x ∈ U) : IntegrableOn (fun r => g (x,r)) (Set.Icc (0 : ℝ) 1) :=
  (hg.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ hr => hs ⟨hx,hr⟩)).integrableOn_compact isCompact_Icc

lemma average_deriv (hu : IsOpen U) (ho : IsOpen D) (hs : U ×ˢ Set.Icc (0 : ℝ) 1 ⊆ D)
    (hg : ContDiffOn ℝ ∞ g D) {x : X} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ r in Set.Icc (0 : ℝ) 1, g (y,r))
      (∫ r in Set.Icc (0 : ℝ) 1, baseD g (x,r)) x := by
  obtain ⟨δ,hδ,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hx)
  have hdg := baseD_smooth ho hg
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x δ).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    (hdg.continuousOn.mono ((Set.prod_mono hd (Set.Subset.refl _)).trans hs))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y r => g (y,r)) (F' := fun y r => baseD g (y,r))
    (bound := fun _ => C) (Metric.closedBall_mem_nhds x hδ)
    (Filter.eventually_of_mem (hu.mem_nhds hx) fun y hy => (slice_int hs hg hy).aestronglyMeasurable)
    (slice_int hs hg hx) (slice_int hs hdg hx).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun r hr y hy => hC (y,r) ⟨hy,hr⟩)
    (integrableOn_const isCompact_Icc.measure_ne_top)
    ((ae_restrict_mem measurableSet_Icc).mono fun r hr y hy => ?_)
  have hm : (y,r) ∈ D := hs ⟨hd hy,hr⟩
  exact ((hg.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).prodMk (hasFDerivAt_const r y))

lemma average_smooth (hu : IsOpen U) (ho : IsOpen D) (hs : U ×ˢ Set.Icc (0 : ℝ) 1 ⊆ D)
    (hg : ContDiffOn ℝ ∞ g D) :
    ContDiffOn ℝ ∞ (fun y => ∫ r in Set.Icc (0 : ℝ) 1, g (y,r)) U := by
  apply contDiffOn_infty.mpr
  intro k
  induction k generalizing W with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (average_deriv hu ho hs hg hx).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hu]
    refine ⟨fun x hx => (average_deriv hu ho hs hg hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (ih (baseD_smooth ho hg)).congr fun x hx => (average_deriv hu ho hs hg hx).fderiv
end Average

lemma mean_smooth (h : Patch V F) : ContDiffOn ℝ ∞ (meanDF F) (kernelDomain V) := by
  let l := fun w : Base n × ℝ => w.1.2 + w.2 • (w.1.1 - w.1.2)
  have hl : ContDiff ℝ ∞ l := by unfold l; fun_prop
  have hs : (kernelDomain V : Set _) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ l ⁻¹' (V : Set _) := by
    intro w hw
    exact segment_mem h.1 (z := w.1) hw.1 (by rw [Set.uIcc_of_le zero_le_one]; exact hw.2)
  have hd := (h.2.1.fderiv_of_isOpen V.isOpen (m := ∞) (by simp)).comp
    hl.contDiffOn (Set.mapsTo_preimage l (V : Set _))
  unfold meanDF
  simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact average_smooth (kernelDomain V).isOpen (V.isOpen.preimage hl.continuous) hs hd

def transposeR (n : ℕ) : EndR n →L[ℝ] EndR n :=
  { toFun := ContinuousLinearMap.adjoint
    map_add' := map_add _
    map_smul' := by intro c x; simp
    cont := ContinuousLinearMap.adjoint.continuous }

lemma inv_smooth (h : Patch V F) :
    ContDiffOn ℝ ∞ (fun z => dualInv (meanDF F z)) (kernelDomain V) := by
  intro z hz
  obtain ⟨e,he⟩ := adjoint_equiv _ (h.2.2 z hz)
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (transposeR n (meanDF F z)) := by
    change ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (ContinuousLinearMap.adjoint (meanDF F z))
    rw [← he]
    exact contDiffAt_map_inverse _
  exact (hi.comp z ((transposeR n).contDiff.contDiffAt.comp z
    ((mean_smooth h).contDiffAt ((kernelDomain V).isOpen.mem_nhds hz)))).contDiffWithinAt

lemma slice_bound {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U K : Set (Base n)} {L : Set (E n)} (ho : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    (hl : IsCompact L) {g : Base n × E n → W}
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ Set.univ)) (d : ℕ) :
    ∃ C : ℝ, ∀ z ∈ K, ∀ η ∈ L, ‖iteratedFDeriv ℝ d (fun y => g (y,η)) z‖ ≤ C := by
  induction d generalizing W with
  | zero =>
    obtain ⟨C,hC⟩ := (hk.prod hl).exists_bound_of_continuousOn
      (hg.continuousOn.mono (Set.prod_mono hs (Set.subset_univ L)))
    exact ⟨C,fun z hz η hη => by rw [norm_iteratedFDeriv_zero]; exact hC (z,η) ⟨hz,hη⟩⟩
  | succ d ih =>
    let D := fun w => (fderiv ℝ g w).comp (ContinuousLinearMap.inl ℝ (Base n) (E n))
    have hd : ContDiffOn ℝ ∞ D (U ×ˢ Set.univ) :=
      (hg.fderiv_of_isOpen (ho.prod isOpen_univ) (m := ∞) (by simp)).clm_comp contDiffOn_const
    obtain ⟨C,hC⟩ := ih hd
    refine ⟨C,fun z hz η hη => ?_⟩
    have he : fderiv ℝ (fun y => g (y,η)) =ᶠ[𝓝 z] fun y => D (y,η) := by
      filter_upwards [ho.mem_nhds (hs hz)] with y hy
      have hm : (y,η) ∈ U ×ˢ Set.univ := ⟨hy,trivial⟩
      exact (((hg.contDiffAt ((ho.prod isOpen_univ).mem_nhds hm)).differentiableAt
        (by simp)).hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk (hasFDerivAt_const η y))).fderiv
    rw [← norm_iteratedFDeriv_fderiv, (he.iteratedFDeriv (𝕜 := ℝ) d).eq_of_nhds]
    exact hC z hz η hη

theorem cutoffBounds : Expected.cutoffBounds := by
  intro n V F h χ hc K hs hk d
  let B := fun z => dualInv (meanDF F z)
  let G := fun w : Base n × E n => χ (B w.1 w.2)
  let H := fun w : Base n × E n => transposeR n (meanDF F w.1) w.2
  have hh : ContinuousOn H (K ×ˢ tsupport χ) :=
    ((transposeR n).continuous.comp_continuousOn ((mean_smooth h).continuousOn.comp
      continuousOn_fst (fun _ hw => hs hw.1))).clm_apply continuousOn_snd
  have hl := (hk.prod hc.2.1).image_of_continuousOn hh
  have hg : ContDiffOn ℝ ∞ G ((kernelDomain V : Set _) ×ˢ Set.univ) :=
    hc.1.comp_contDiffOn (((inv_smooth h).comp contDiffOn_fst
      (fun _ hw => hw.1)).clm_apply contDiffOn_snd)
  obtain ⟨C,hC⟩ := slice_bound (kernelDomain V).isOpen hk hs hl hg d
  refine ⟨max C 0,fun ε _ ζ z hz => ?_⟩
  let η := ε • ζ
  have he : regulator F χ ε ζ = fun y => G (y,η) := by
    ext y
    simp [G,B,η,regulator]
  rw [he]
  by_cases hm : B z η ∈ tsupport χ
  · apply le_trans (hC z hz η _) (le_max_left _ _)
    refine ⟨(z,B z η),⟨hz,hm⟩,?_⟩
    obtain ⟨e,he'⟩ := adjoint_equiv _ (h.2.2 z (hs hz))
    change ContinuousLinearMap.adjoint (meanDF F z) (dualInv (meanDF F z) η) = η
    unfold dualInv
    rw [← he', ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply η
  have hb : ContinuousAt (fun y => B y η) z :=
    ((inv_smooth h).continuousOn.continuousAt ((kernelDomain V).isOpen.mem_nhds
      (hs hz))).clm_apply continuousAt_const
  have heq : (fun y => G (y,η)) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hb ((isClosed_tsupport χ).isOpen_compl.mem_nhds hm)] with y hy
    change χ (B y η) = 0
    exact image_eq_zero_of_notMem_tsupport hy
  rw [(heq.iteratedFDeriv (𝕜 := ℝ) d).eq_of_nhds, iteratedFDeriv_zero]
  simp

open KernelLimit
open CompactSymbolTransform (Amplitude)

def Family (V : Opens (E n)) (ψ : E n → KernelTest V) : Prop :=
  ContDiff ℝ ∞ (fun w : Base n × E n => ψ w.2 w.1) ∧
  HasCompactSupport (fun w : Base n × E n => ψ w.2 w.1) ∧
  tsupport (fun w : Base n × E n => ψ w.2 w.1) ⊆ (kernelDomain V : Set _) ×ˢ Set.univ

lemma Family.step {ψ : E n → KernelTest V} (h : Family V ψ) (i : Fin n) :
    Family V (fun η => dyTest V i (ψ η)) := by
  let g := fun w : Base n × E n => ψ w.2 w.1
  let v : Base n := (0,EuclideanSpace.single i 1)
  have he : (fun w : Base n × E n => dyTest V i (ψ w.2) w.1) =
      fun w => fderiv ℝ g w (v,0) := by
    funext w
    rw [dyTest_apply]
    have hd : HasFDerivAt (ψ w.2) ((fderiv ℝ g w).comp
        (ContinuousLinearMap.inl ℝ (Base n) (E n))) w.1 :=
      by
        have ha : HasFDerivAt (fun y : Base n => (y,w.2)) (ContinuousLinearMap.inl ℝ (Base n) (E n)) w.1 :=
          (hasFDerivAt_id (𝕜 := ℝ) w.1).prodMk (hasFDerivAt_const w.2 w.1)
        have hb : HasFDerivAt g (fderiv ℝ g w) (w.1,w.2) := (h.1.differentiable (by simp) w).hasFDerivAt
        exact hb.comp w.1 ha
    rw [hd.fderiv]
    rfl
  unfold Family
  rw [he]
  exact ⟨(h.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    h.2.1.fderiv_apply ℝ _, (tsupport_fderiv_apply_subset ℝ _).trans h.2.2⟩

lemma uniform_word {p : Amplitude n} {m : ℝ} (hp : smoothAmp V p)
    (l : List (Fin n)) (hg : ∀ t : List (Fin n), t.Sublist l → growth V (yWord t p) m)
    {ψ : E n → KernelTest V} (hψ : Family V ψ) :
    ∃ C : ℝ, ∀ η ξ, ‖(l.map factor).prod ξ * ∫ z, tested p (ψ η) ξ z‖ ≤ C * rho ξ ^ m := by
  induction l using List.reverseRecOn generalizing p ψ with
  | nil =>
    let g := fun w : Base n × E n => ψ w.2 w.1
    let K := Prod.fst '' tsupport g
    have hk : IsCompact K := hψ.2.1.image continuous_fst
    have hs : K ⊆ (kernelDomain V : Set _) := by
      rintro _ ⟨w,hw,rfl⟩
      exact (hψ.2.2 hw).1
    obtain ⟨A,ha⟩ := hg [] (by simp) K hs hk
    obtain ⟨B,hb⟩ := hψ.2.1.exists_bound_of_continuous hψ.1.continuous
    refine ⟨A * max B 0 * volume.real K,fun η ξ => ?_⟩
    simp only [List.map_nil,List.prod_nil,Pi.one_apply,one_mul]
    have ht : Function.support (tested p (ψ η) ξ) ⊆ K := by
      intro z hz
      exact ⟨(z,η),subset_tsupport g (right_ne_zero_of_mul (right_ne_zero_of_mul hz)),rfl⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := K) (fun z hz => not_ne_iff.mp (fun h => hz (ht h)))]
    apply le_trans (norm_setIntegral_le_of_norm_le_const (C := A * rho ξ ^ m * max B 0)
      hk.measure_lt_top ?_) (le_of_eq (by ring))
    intro z hz
    simp only [tested, norm_mul, wave, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mul_le_mul (ha z hz ξ) ((hb (z,η)).trans (le_max_left _ _)) (norm_nonneg _)
      ((norm_nonneg _).trans (ha z hz ξ))
  | append_singleton l i ih =>
    obtain ⟨A,ha⟩ := ih hp (fun t ht => hg _ (ht.trans (List.sublist_append_left _ _))) hψ
    obtain ⟨B,hb⟩ := ih hp (fun t ht => hg _ (ht.trans (List.sublist_append_left _ _))) (hψ.step i)
    have hd : ∀ t : List (Fin n), t.Sublist l → growth V (yWord t (dy i p)) m := by
      intro t ht
      simpa [yWord,List.foldr_append] using hg (t ++ [i]) (ht.append_right [i])
    obtain ⟨C,hc⟩ := ih (smooth_dy hp i) hd hψ
    refine ⟨A + B + C,fun η ξ => ?_⟩
    simp only [List.map_append,List.map_singleton,List.prod_append,List.prod_singleton,
      Pi.mul_apply]
    rw [mul_assoc, factor, add_mul, one_mul, ← tested_ibp hp, add_mul (A+B), add_mul A]
    rw [add_comm (∫ z, tested (dy i p) (ψ η) ξ z), ← add_assoc, mul_add, mul_add]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (ha η ξ) (hb η ξ))) (hc η ξ))

lemma family_majorant {p : Amplitude n} {m : ℝ} (hp : IsAmplitude V m p)
    {ψ : E n → KernelTest V} (hψ : Family V ψ) :
    ∃ B : E n → ℝ, Integrable B ∧ ∀ η ξ, ‖∫ z, tested p (ψ η) ξ z‖ ≤ B ξ := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((Module.finrank ℝ (E n) : ℝ) + m)
  obtain ⟨C,hC⟩ := uniform_word hp.2.1 (blocks (List.finRange n) (fun _ => k))
    (m := m) (fun t ht => by
      obtain ⟨α,rfl⟩ := sub_blocks _ (List.nodup_finRange n) _ _ ht
      exact word_growth hp α) hψ
  refine ⟨fun ξ => C * rho ξ ^ (m - (k : ℝ)), (rho_int (by linarith)).const_mul C, ?_⟩
  intro η ξ
  have he := hC η ξ
  rw [blocks_prod, norm_mul, norm_pow] at he
  have hr := rho_pos ξ
  dsimp only
  rw [Real.rpow_sub hr,Real.rpow_natCast, ← mul_div_assoc, le_div_iff₀ (pow_pos hr _), mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (prod_bound ξ) k)
    (norm_nonneg _)) he

lemma regulated_family (h : Patch V F) {χ : E n → ℂ} (hc : FrequencyCutoff χ)
    (φ : KernelTest V) : ∃ ψ : E n → KernelTest V, Family V ψ ∧
      ∀ η z, ψ η z = χ (dualInv (meanDF F z) η) * φ z := by
  let G := fun w : Base n × E n => χ (dualInv (meanDF F w.1) w.2) * φ w.1
  have hg : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w.1 ∈ tsupport φ
    · have ha := (inv_smooth h).contDiffAt ((kernelDomain V).isOpen.mem_nhds
        (φ.tsupport_subset hw))
      exact (hc.1.contDiffAt.comp w ((ha.comp w contDiffAt_fst).clm_apply contDiffAt_snd)).mul
        (φ.contDiff.contDiffAt.comp w contDiffAt_fst)
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [continuousAt_fst.eventually
        ((isClosed_tsupport φ).isOpen_compl.mem_nhds hw)] with y hy
      simp [G,image_eq_zero_of_notMem_tsupport hy]
  have hs (η : E n) : tsupport (fun z => G (z,η)) ⊆ tsupport φ :=
    closure_minimal (fun _ hz => subset_tsupport φ (right_ne_zero_of_mul hz)) (isClosed_tsupport _)
  let ψ : E n → KernelTest V := fun η =>
    ⟨fun z => G (z,η),hg.comp (contDiff_id.prodMk contDiff_const),
      IsCompact.of_isClosed_subset φ.hasCompactSupport (isClosed_tsupport _) (hs η),
      (hs η).trans φ.tsupport_subset⟩
  refine ⟨ψ,⟨hg,?_,?_⟩,fun _ _ => rfl⟩
  · let H := fun w : Base n × E n => (w.1, transposeR n (meanDF F w.1) w.2)
    have hh : ContinuousOn H (tsupport φ ×ˢ tsupport χ) :=
      continuousOn_fst.prodMk (((transposeR n).continuous.comp_continuousOn
        ((mean_smooth h).continuousOn.comp continuousOn_fst
          (fun _ hw => φ.tsupport_subset hw.1))).clm_apply continuousOn_snd)
    apply HasCompactSupport.of_support_subset_isCompact
      ((IsCompact.prod φ.hasCompactSupport hc.2.1).image_of_continuousOn hh)
    intro w hw
    change G w ≠ 0 at hw
    have hm := subset_tsupport φ (right_ne_zero_of_mul hw)
    refine ⟨(w.1,dualInv (meanDF F w.1) w.2),⟨hm,subset_tsupport χ (left_ne_zero_of_mul hw)⟩,?_⟩
    obtain ⟨e,he⟩ := adjoint_equiv _ (h.2.2 w.1 (φ.tsupport_subset hm))
    change (w.1,ContinuousLinearMap.adjoint (meanDF F w.1) (dualInv (meanDF F w.1) w.2)) = w
    unfold dualInv
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact Prod.ext rfl (e.apply_symm_apply w.2)
  · apply Set.Subset.trans _ (Set.prod_mono φ.tsupport_subset (Set.Subset.refl _))
    exact closure_minimal (fun _ hw => ⟨subset_tsupport φ (right_ne_zero_of_mul
      (show G _ ≠ 0 from hw)),trivial⟩) ((isClosed_tsupport φ).prod isClosed_univ)

def integrand (p : Amplitude n) (ψ : E n → KernelTest V) (ε : ℝ) (w : Base n × E n) :=
  tested p (ψ (ε • w.2)) w.2 w.1

lemma integrand_cont {p : Amplitude n} {ψ : E n → KernelTest V}
    (hp : smoothAmp V p) (hψ : Family V ψ) (ε : ℝ) : Continuous (integrand p ψ ε) := by
  let H := fun w : Base n × E n => (w.1,ε • w.2)
  have hh : Continuous H := by unfold H; fun_prop
  let g := fun w : Base n × E n => ψ w.2 w.1
  unfold integrand tested
  apply Continuous.mul (by unfold wave dot; fun_prop)
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : H w ∈ tsupport g
  · have hz := (hψ.2.2 hw).1
    have hm : (w.1.1,w.1.2,w.2) ∈ ((V : Set _) ×ˢ (V : Set _) ×ˢ Set.univ) :=
      ⟨hz.1,hz.2,trivial⟩
    exact ((hp.continuousOn.continuousAt ((V.isOpen.prod (V.isOpen.prod isOpen_univ)).mem_nhds hm)).comp
      (f := fun z : Base n × E n => (z.1.1,z.1.2,z.2)) (by fun_prop)).mul
        (hψ.1.continuous.comp hh).continuousAt
  · apply (continuousAt_const (x := w) (y := (0 : ℂ))).congr
    filter_upwards [hh.continuousAt ((isClosed_tsupport g).isOpen_compl.mem_nhds hw)] with y hy
    have he : g (H y) = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [g,H] at he
    simp [he]

lemma integrand_support {p : Amplitude n} {ψ : E n → KernelTest V}
    (hψ : Family V ψ) {ε : ℝ} (he : ε ≠ 0) : HasCompactSupport (integrand p ψ ε) := by
  let H := (Homeomorph.refl (Base n)).prodCongr (Homeomorph.smulOfNeZero ε he (α := E n))
  apply HasCompactSupport.of_support_subset_isCompact (hψ.2.1.comp_homeomorph H)
  intro w hw
  exact subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul hw))

lemma regulated_swap {p : Amplitude n} (hp : smoothAmp V p)
    {ψ : E n → KernelTest V} (hψ : Family V ψ)
    {χ : E n → ℂ} {φ : KernelTest V}
    (he : ∀ η z, ψ η z = χ (dualInv (meanDF F z) η) * φ z)
    {ε : ℝ} (hε : ε ≠ 0) :
    kernelPairing (changed F p χ ε) φ =
      coeff n * ∫ ξ, ∫ z, tested p (ψ (ε • ξ)) ξ z := by
  let f := fun z ξ => integrand p ψ ε (z,ξ)
  calc
    _ = coeff n * ∫ z, ∫ ξ, f z ξ := by
      rw [← integral_const_mul]
      unfold kernelPairing changed inverseFourier euclideanVolume
      apply integral_congr_ae
      filter_upwards with z
      rw [mul_assoc, ← integral_mul_const]
      congr 1
      apply integral_congr_ae
      filter_upwards with ξ
      simp only [f,integrand,tested,wave,he,map_smul,regulator,mul_assoc]
    _ = _ := congrArg (coeff n * ·)
      (integral_integral_swap_of_hasCompactSupport (f := f)
        (integrand_cont hp hψ ε) (integrand_support hψ hε))

lemma regulated_pointwise {p : Amplitude n} (hp : smoothAmp V p)
    {ψ : E n → KernelTest V} {χ : E n → ℂ} {φ : KernelTest V}
    (hc : FrequencyCutoff χ) (he : ∀ η z, ψ η z = χ (dualInv (meanDF F z) η) * φ z)
    (ξ : E n) : Tendsto (fun ε : ℝ => ∫ z, tested p (ψ (ε • ξ)) ξ z)
      (𝓝[>] 0) (𝓝 (∫ z, tested p φ ξ z)) := by
  obtain ⟨C,hC⟩ := hc.2.1.exists_bound_of_continuous hc.1.continuous
  have eq (ε : ℝ) (z : Base n) :
      tested p (ψ (ε • ξ)) ξ z = tested p φ ξ z * χ (ε • dualInv (meanDF F z) ξ) := by
    simp only [tested,he,map_smul]
    ring
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖tested p φ ξ z‖ * C)
    (.of_forall fun ε => (tested_int hp _ ξ).aestronglyMeasurable)
    (.of_forall fun ε => .of_forall fun z => ?_) ((tested_int hp φ ξ).norm.mul_const C)
    (.of_forall fun z => ?_)
  · rw [eq, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · have ht : Tendsto (fun ε : ℝ => ε • dualInv (meanDF F z) ξ) (𝓝[>] 0) (𝓝 0) := by
      have ht0 : ContinuousAt (fun ε : ℝ => ε • dualInv (meanDF F z) ξ) 0 := by fun_prop
      have ht1 := ht0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa only [zero_smul] using ht1
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually hc.2.2] with ε hε
    simp [eq,hε]

theorem controlled_limit (h : Patch V F) {b : Base n → E n → ℂ} {m : ℝ}
    (hp : IsAmplitude V m (transport F b)) : ControlledLimit V F b := by
  let p := transport F b
  obtain ⟨K,hK,_⟩ := distributionLimit hp
  refine ⟨K,hK,?_⟩
  intro χ hc φ
  obtain ⟨ψ,hψ,he⟩ := regulated_family h hc φ
  obtain ⟨B,hB,hbound⟩ := family_majorant hp hψ
  have hm (ε : ℝ) : AEStronglyMeasurable
      (fun ξ => ∫ z, tested p (ψ (ε • ξ)) ξ z) volume :=
    (integrand_cont hp.2.1 hψ ε).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  have hzero : ψ 0 = φ := by
    ext z
    simp [he,hc.2.2.self_of_nhds]
  have hi : Integrable (fun ξ => ∫ z, tested p φ ξ z) := by
    have h0 := hm 0
    simp only [zero_smul,hzero] at h0
    apply hB.mono' h0
    exact .of_forall fun ξ => by simpa only [hzero] using hbound 0 ξ
  constructor
  · have hk := tendsto_nhds_unique (hK χ hc φ) (convergence_of_tested hp φ hc hi)
    rw [hk]
    have ht : Tendsto (fun ε : ℝ => ∫ ξ, ∫ z, tested p (ψ (ε • ξ)) ξ z)
        (𝓝[>] 0) (𝓝 (∫ ξ, ∫ z, tested p φ ξ z)) :=
      tendsto_integral_filter_of_dominated_convergence B (.of_forall hm)
        (.of_forall fun ε => .of_forall fun ξ => hbound (ε • ξ) ξ) hB
        (.of_forall (regulated_pointwise hp.2.1 hc he))
    apply (ht.const_mul (coeff n)).congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← regulated_swap hp.2.1 hψ he (ne_of_gt hε)]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ tsupport φ
    · rw [substitution h b χ ε z (φ.tsupport_subset hz)]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  · refine ⟨B,hB,fun ε _ ζ => ?_⟩
    apply le_trans (le_of_eq ?_) (hbound (ε • ζ) ζ)
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    simp only [tested,wave,he,map_smul,regulator,mul_assoc]

lemma transpose_dualInv {A : EndR n} (hn : A.det ≠ 0) (ζ : E n) :
    transposeR n A (dualInv A ζ) = ζ := by
  obtain ⟨e,he⟩ := adjoint_equiv _ hn
  change ContinuousLinearMap.adjoint A (dualInv A ζ) = ζ
  unfold dualInv
  rw [← he, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply ζ

lemma rho_linear {A : EndR n} {C : ℝ} (hc : 1 ≤ C) (ha : ‖A‖ ≤ C) (ζ : E n) :
    rho (A ζ) ≤ C * rho ζ := by
  have hc0 : 0 ≤ C := zero_le_one.trans hc
  have hz := (A.le_opNorm ζ).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg ζ))
  have hp := pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hs := pow_le_pow_left₀ zero_le_one hc 2
  unfold rho
  rw [← Real.sqrt_sq hc0, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [mul_pow] at hp
  nlinarith

lemma weight_comparison (h : Patch V F) {K : Set (Base n)}
    (hs : K ⊆ (kernelDomain V : Set _)) (hk : IsCompact K) (m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ ζ, rho (dualInv (meanDF F z) ζ) ^ m ≤ C * rho ζ ^ m := by
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn ((inv_smooth h).continuousOn.mono hs)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    ((transposeR n).continuous.comp_continuousOn ((mean_smooth h).continuousOn.mono hs))
  let C := max 1 (max A B)
  have hc : 1 ≤ C := le_max_left _ _
  have hp : 0 < C := zero_lt_one.trans_le hc
  refine ⟨C ^ |m|,by positivity,fun z hz ζ => ?_⟩
  let η := dualInv (meanDF F z) ζ
  rcases le_total 0 m with hm | hm
  · rw [abs_of_nonneg hm, ← Real.mul_rpow hp.le (rho_pos ζ).le]
    exact Real.rpow_le_rpow (rho_pos η).le (rho_linear hc
      ((hA z hz).trans ((le_max_left A B).trans (le_max_right _ _))) ζ) hm
  · have hb := rho_linear hc ((hB z hz).trans
      ((le_max_right A B).trans (le_max_right _ _))) η
    rw [Function.comp_apply, show transposeR n (meanDF F z) η = ζ from transpose_dualInv (h.2.2 z (hs hz)) ζ] at hb
    have he := Real.rpow_le_rpow (rho_pos ζ).le hb (neg_nonneg.mpr hm)
    rw [Real.mul_rpow hp.le (rho_pos η).le, Real.rpow_neg (rho_pos η).le,
      Real.rpow_neg (rho_pos ζ).le] at he
    rw [abs_of_nonpos hm]
    have hη := Real.rpow_pos_of_pos (rho_pos η) m
    have hζ := Real.rpow_pos_of_pos (rho_pos ζ) m
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hζ hη, one_mul] at he
    exact he

lemma mixed_pull_bound {U : Set (E n)} {a : Sym n} {m : ℝ}
    (h : Patch V F) (hf : Set.MapsTo F V U) (ha : IsSymbol U m a)
    {K : Set (Base n)} (hs : K ⊆ (kernelDomain V : Set _)) (hk : IsCompact K)
    (α β : MI n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ ζ,
      ‖mixed α β a (F z.1,dualInv (meanDF F z) ζ)‖ ≤ C * rho ζ ^ (m - (∑ i, β i : ℕ)) := by
  have hx : Prod.fst '' K ⊆ (V : Set _) := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hs hz).1
  obtain ⟨A,hA,ha'⟩ := ha.2.2 _ (Set.image_subset_iff.mpr (hf.mono_left hx))
    ((hk.image continuous_fst).image_of_continuousOn (h.2.1.continuousOn.mono hx)) α β
  obtain ⟨B,hB,hb⟩ := weight_comparison h hs hk (m - (∑ i, β i : ℕ))
  refine ⟨A * B,mul_nonneg hA hB,fun z hz ζ => ?_⟩
  rw [mul_assoc]
  exact (ha' _ ⟨z.1,⟨z,hz,rfl⟩,rfl⟩ _).trans (mul_le_mul_of_nonneg_left (hb z hz ζ) hA)

lemma pull_homogeneous {U : Set (E n)} {a : Sym n} {m : ℝ}
    (h : Patch V F) (hf : Set.MapsTo F V U) (ha : HomogeneousOn U m a)
    (c : Base n → ℂ) {z : Base n} (hz : z ∈ kernelDomain V)
    {ζ : E n} (hζ : ζ ≠ 0) {r : ℝ} (hr : 0 < r) :
    c z * a (F z.1,dualInv (meanDF F z) (r • ζ)) =
      (r ^ m : ℝ) • (c z * a (F z.1,dualInv (meanDF F z) ζ)) := by
  have hn : dualInv (meanDF F z) ζ ≠ 0 := by
    intro he
    have hh := transpose_dualInv (h.2.2 z hz) ζ
    rw [he,map_zero] at hh
    exact hζ hh.symm
  rw [map_smul,ha _ (hf hz.1) _ hn r hr,mul_smul_comm]

lemma pull_smooth {U : Set (E n)} {a : Sym n}
    (h : Patch V F) (hf : Set.MapsTo F V U)
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ {ξ | ξ ≠ 0})) :
    ContDiffOn ℝ ∞ (fun w : E n × E n × E n =>
      a (F w.1,dualInv (meanDF F (w.1,w.2.1)) w.2.2))
      ((V : Set _) ×ˢ (V : Set _) ×ˢ {ξ | ξ ≠ 0}) := by
  apply ha.comp (f := fun w : E n × E n × E n =>
    (F w.1,dualInv (meanDF F (w.1,w.2.1)) w.2.2))
  · refine (h.2.1.comp contDiffOn_fst (fun _ hw => hw.1)).prodMk ?_
    exact ((inv_smooth h).comp (f := fun w : E n × E n × E n => (w.1,w.2.1))
      (by fun_prop) (fun _ hw => ⟨hw.1,hw.2.1⟩)).clm_apply (by fun_prop)
  · intro w hw
    refine ⟨hf hw.1,?_⟩
    change dualInv (meanDF F (w.1,w.2.1)) w.2.2 ≠ 0
    intro he
    have hh := transpose_dualInv (h.2.2 (w.1,w.2.1) ⟨hw.1,hw.2.1⟩) w.2.2
    rw [he,map_zero] at hh
    exact hw.2.2 hh.symm

abbrev Arg (n : ℕ) := E n × E n × E n
def domain (V : Opens (E n)) := (V : Set (E n)) ×ˢ (V : Set (E n)) ×ˢ (Set.univ : Set (E n))
def base (w : Arg n) : Base n := (w.1,w.2.1)
def coord (F : E n → E n) (w : Arg n) : Base n :=
  (F w.1,dualInv (meanDF F (base w)) w.2.2)

lemma domain_open (V : Opens (E n)) : IsOpen (domain V) :=
  V.isOpen.prod (V.isOpen.prod isOpen_univ)

lemma coord_smooth (h : Patch V F) : ContDiffOn ℝ ∞ (coord F) (domain V) :=
  (h.2.1.comp contDiffOn_fst (fun _ hw => hw.1)).prodMk
    (((inv_smooth h).comp (f := base) (by unfold base; fun_prop)
      (fun _ hw => ⟨hw.1,hw.2.1⟩)).clm_apply (by fun_prop))

/-- Finite expressions generated by the chain rule for a change of coordinates. -/
inductive Order (V : Opens (E n)) (F : E n → E n) : ℝ → Amplitude n → Prop
  | zero (m : ℝ) : Order V F m 0
  | smooth {c : Base n → ℂ} (hc : ContDiffOn ℝ ∞ c (kernelDomain V)) :
      Order V F 0 (fun w => c (base w))
  | linear {L : Base n → E n →L[ℝ] ℂ} (hl : ContDiffOn ℝ ∞ L (kernelDomain V)) :
      Order V F 1 (fun w => L (base w) w.2.2)
  | pull {U : Set (E n)} {a : Sym n} {m : ℝ} (hf : Set.MapsTo F V U) (ha : IsSymbol U m a) :
      Order V F m (a ∘ coord F)
  | add {m : ℝ} {a b : Amplitude n} : Order V F m a → Order V F m b → Order V F m (a+b)
  | mul {m k : ℝ} {a b : Amplitude n} : Order V F m a → Order V F k b → Order V F (m+k) (a*b)
  | congr {m : ℝ} {a b : Amplitude n} : Order V F m a → Set.EqOn a b (domain V) → Order V F m b

variable {m k : ℝ} {p q : Amplitude n}

lemma Order.regular (hp : Order V F m p) (h : Patch V F) : smoothAmp V p := by
  have hb : ContDiffOn ℝ ∞ base (domain V) := by unfold base; fun_prop
  have hs : Set.MapsTo base (domain V) (kernelDomain V) := fun _ hw => ⟨hw.1,hw.2.1⟩
  induction hp with
  | zero => exact contDiffOn_const
  | smooth hc => exact hc.comp hb hs
  | linear hl => exact (hl.comp hb hs).clm_apply (by fun_prop)
  | pull hf ha => exact ha.2.1.comp (coord_smooth h) (fun _ hw => ⟨hf hw.1,trivial⟩)
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb
  | congr _ he ha => exact ha.congr he.symm

lemma Order.bound (hp : Order V F m p) (h : Patch V F) {K : Set (Base n)}
    (hs : K ⊆ (kernelDomain V : Set _)) (hk : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ ζ, ‖p (z.1,z.2,ζ)‖ ≤ C * rho ζ ^ m := by
  induction hp with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | smooth hc =>
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hc.continuousOn.mono hs)
    exact ⟨|C|,abs_nonneg _,fun z hz ζ => by simpa [base] using (hC z hz).trans (le_abs_self _)⟩
  | linear hl =>
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hl.continuousOn.mono hs)
    refine ⟨|C|,abs_nonneg _,fun z hz ζ => ?_⟩
    rw [Real.rpow_one]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((hC z hz).trans (le_abs_self _))
      (Real.le_sqrt_of_sq_le (by simp)) (norm_nonneg _) (abs_nonneg _))
  | pull hf ha =>
    have he : coords (0 : MI n) = [] := by simp [coords,List.flatMap_eq_nil_iff]
    simpa [mixed,he,partials,coord,base] using
      mixed_pull_bound h hf ha hs hk 0 0
  | add _ _ ha hb =>
    obtain ⟨A,hA,ha⟩ := ha
    obtain ⟨B,hB,hb⟩ := hb
    refine ⟨A+B,add_nonneg hA hB,fun z hz ζ => ?_⟩
    rw [Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ha z hz ζ) (hb z hz ζ))
  | mul _ _ ha hb =>
    obtain ⟨A,hA,ha⟩ := ha
    obtain ⟨B,hB,hb⟩ := hb
    refine ⟨A*B,mul_nonneg hA hB,fun z hz ζ => ?_⟩
    rw [Pi.mul_apply,norm_mul,Real.rpow_add (rho_pos ζ),mul_mul_mul_comm]
    exact mul_le_mul (ha z hz ζ) (hb z hz ζ) (norm_nonneg _) ((norm_nonneg _).trans (ha z hz ζ))
  | congr _ he ha =>
    obtain ⟨C,hC,ha⟩ := ha
    refine ⟨C,hC,fun z hz ζ => ?_⟩
    rw [← he (show (z.1,z.2,ζ) ∈ domain V from ⟨(hs hz).1,(hs hz).2,trivial⟩)]
    exact ha z hz ζ

lemma Order.sum {ι : Type} (s : Finset ι) {g : ι → Amplitude n}
    (hg : ∀ i, Order V F m (g i)) : Order V F m (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Order.zero (V := V) (F := F) m
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact .add (hg i) ih

def dx (i : Fin n) (a : Sym n) : Sym n := fun z => fderiv ℝ a z (axis i,0)
def dξ (i : Fin n) (a : Sym n) : Sym n := fun z => fderiv ℝ a z (0,axis i)

lemma deriv_symbols {U : Set (E n)} {a : Sym n} (ha : IsSymbol U m a) (i : Fin n) :
    IsSymbol U m (dx i a) ∧ IsSymbol U (m-1) (dξ i a) := by
  have hx := (C01_02.symbol_rules ha).1 (Pi.single i 1) 0
  have hy := (C01_02.symbol_rules ha).1 0 (Pi.single i 1)
  have e : coords (0 : MI n) = [] := by simp [coords,List.flatMap_eq_nil_iff]
  have d : Bookkeeping.degree (Pi.single i 1) = 1 := by
    simp [Bookkeeping.degree,Pi.single_apply]
  simp only [mixed,e,coords_single,d,List.replicate_one,List.map_cons,List.map_nil,
    List.nil_append,List.append_nil] at hx hy
  exact ⟨by simpa [Bookkeeping.degree,dx,partials] using! hx,by simpa [dξ,partials] using! hy⟩

lemma decompose (a : Sym n) (z v : Base n) :
    fderiv ℝ a z v =
    (∑ i, (v.1 i : ℂ) * dx i a z) + (∑ i, (v.2 i : ℂ) * dξ i a z) := by
  have expand (x : E n) : ∑ i : Fin n, x i • axis i = x := by
    simpa [axis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x
  have eq : v = (∑ i, v.1 i • (axis i,(0 : E n))) + ∑ i, v.2 i • ((0 : E n),axis i) := by
    apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,expand]
  conv_lhs => rw [eq]
  simp only [map_add,map_sum,map_smul,dx,dξ,Complex.real_smul]

def baseL (n : ℕ) : Arg n →L[ℝ] Base n :=
  (ContinuousLinearMap.fst ℝ (E n) (Base n)).prod
    ((ContinuousLinearMap.fst ℝ (E n) (E n)).comp (ContinuousLinearMap.snd ℝ (E n) (Base n)))
def freqL (n : ℕ) : Arg n →L[ℝ] E n :=
  (ContinuousLinearMap.snd ℝ (E n) (E n)).comp (ContinuousLinearMap.snd ℝ (E n) (Base n))

lemma linear_deriv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : Base n → E n →L[ℝ] W} (hl : ContDiffOn ℝ ∞ L (kernelDomain V))
    {w : Arg n} (hw : w ∈ domain V) (v : Arg n) :
    fderiv ℝ (fun y => L (base y) y.2.2) w v =
    L (base w) v.2.2 + fderiv ℝ L (base w) (base v) w.2.2 := by
  have hd := (hl.contDiffAt ((kernelDomain V).isOpen.mem_nhds
    (show base w ∈ kernelDomain V from ⟨hw.1,hw.2.1⟩))).differentiableAt (by simp)
  change fderiv ℝ (fun y => (L ∘ baseL n) y (freqL n y)) w v = _
  rw [fderiv_clm_apply (hd.comp (f := baseL n) w ((baseL n).differentiableAt)) (freqL n).differentiableAt,
    fderiv_comp (f := baseL n) w hd (baseL n).differentiableAt, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.fderiv]
  rfl

def Dv (v : Arg n) (p : Amplitude n) : Amplitude n := fun w => fderiv ℝ p w v
def evalC (i : Fin n) : E n →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj i)

lemma coord_deriv (h : Patch V F) {w : Arg n} (hw : w ∈ domain V) (v : Arg n) :
    fderiv ℝ (coord F) w v =
      (fderiv ℝ F w.1 v.1, dualInv (meanDF F (base w)) v.2.2 +
       fderiv ℝ (fun z => dualInv (meanDF F z)) (base w) (base v) w.2.2) := by
  have ha := (h.2.1.contDiffAt (V.isOpen.mem_nhds hw.1)).differentiableAt (by simp)
  have hb := ((inv_smooth h).contDiffAt ((kernelDomain V).isOpen.mem_nhds
    (show base w ∈ kernelDomain V from ⟨hw.1,hw.2.1⟩))).differentiableAt (by simp)
  have hd := (hb.comp w (baseL n).differentiableAt).clm_apply (freqL n).differentiableAt
  have he := (ha.hasFDerivAt.comp w (ContinuousLinearMap.fst ℝ (E n) (Base n)).hasFDerivAt).prodMk
    hd.hasFDerivAt
  unfold coord
  rw [← linear_deriv (inv_smooth h) hw v]
  exact DFunLike.congr_fun he.fderiv v

def Direction (v : Arg n) (d : ℝ) : Prop :=
  (d = 0 ∧ v.2.2 = 0) ∨ (d = 1 ∧ base v = 0)

lemma first_order (h : Patch V F) {v : Arg n} {d : ℝ} (hv : Direction v d) (i : Fin n) :
    Order V F (0-d) (fun w => ((fderiv ℝ (coord F) w v).1 i : ℂ)) := by
  rcases hv with ⟨rfl,_⟩|⟨rfl,he⟩
  · rw [sub_zero]
    have hx : ContDiffOn ℝ ∞ (fun z : Base n => evalC i (fderiv ℝ F z.1 v.1)) (kernelDomain V) :=
      (evalC i).contDiff.comp_contDiffOn
        (((h.2.1.fderiv_of_isOpen V.isOpen (m := ∞) (by simp)).comp
          contDiffOn_fst (fun _ hz => hz.1)).clm_apply contDiffOn_const)
    apply (Order.smooth hx).congr
    intro w hw
    dsimp only
    rw [coord_deriv h hw]
    rfl
  · apply (Order.zero _).congr
    intro w hw
    have hf : v.1 = 0 := congrArg Prod.fst he
    simp [coord_deriv h hw,hf]

lemma second_order (h : Patch V F) {v : Arg n} {d : ℝ} (hv : Direction v d) (i : Fin n) :
    Order V F (1-d) (fun w => ((fderiv ℝ (coord F) w v).2 i : ℂ)) := by
  let B := fun z => dualInv (meanDF F z)
  rcases hv with ⟨rfl,he⟩|⟨rfl,he⟩
  · rw [sub_zero]
    have hl : ContDiffOn ℝ ∞ (fun z => (evalC i).comp (fderiv ℝ B z (base v))) (kernelDomain V) :=
      contDiffOn_const.clm_comp (((inv_smooth h).fderiv_of_isOpen (kernelDomain V).isOpen
        (m := ∞) (by simp)).clm_apply contDiffOn_const)
    apply (Order.linear hl).congr
    intro w hw
    dsimp only
    rw [coord_deriv h hw,he,map_zero,zero_add]
    rfl
  · rw [sub_self]
    have hc : ContDiffOn ℝ ∞ (fun z => evalC i (B z v.2.2)) (kernelDomain V) :=
      (evalC i).contDiff.comp_contDiffOn ((inv_smooth h).clm_apply contDiffOn_const)
    apply (Order.smooth hc).congr
    intro w hw
    dsimp only
    rw [coord_deriv h hw,he,map_zero,zero_apply,add_zero]
    rfl

lemma pull_deriv {U : Set (E n)} {a : Sym n} (hf : Set.MapsTo F V U) (ha : IsSymbol U m a)
    (h : Patch V F) {v : Arg n} {d : ℝ} (hv : Direction v d) :
    Order V F (m-d) (Dv v (a ∘ coord F)) := by
  have hx (i : Fin n) := (first_order h hv i).mul (Order.pull hf (deriv_symbols ha i).1)
  have hy (i : Fin n) := (second_order h hv i).mul (Order.pull hf (deriv_symbols ha i).2)
  have ax := Order.sum Finset.univ hx
  have ay := Order.sum Finset.univ hy
  rw [show 0-d+m = m-d by ring] at ax
  rw [show 1-d+(m-1) = m-d by ring] at ay
  apply (ax.add ay).congr
  intro w hw
  have hm : coord F w ∈ U ×ˢ Set.univ := ⟨hf hw.1,trivial⟩
  have hd := (ha.2.1.contDiffAt ((ha.1.prod isOpen_univ).mem_nhds hm)).differentiableAt (by simp)
  have hc := ((coord_smooth h).contDiffAt ((domain_open V).mem_nhds hw)).differentiableAt (by simp)
  unfold Dv
  rw [fderiv_comp w hd hc,ContinuousLinearMap.comp_apply,decompose]
  simp only [Pi.add_apply,Finset.sum_apply,Pi.mul_apply,Function.comp_apply]

lemma Order.derivative (hp : Order V F m p) (h : Patch V F)
    {v : Arg n} {d : ℝ} (hv : Direction v d) : Order V F (m-d) (Dv v p) := by
  have diff {k : ℝ} {a : Amplitude n} (ha : Order V F k a) {w : Arg n} (hw : w ∈ domain V) :=
    ((ha.regular h).contDiffAt ((domain_open V).mem_nhds hw)).differentiableAt (by simp)
  induction hp with
  | zero => apply (Order.zero _).congr; intro w hw; simp [Dv]
  | @smooth c hc =>
    have he (w : Arg n) (hw : w ∈ domain V) :
        Dv v (fun y => c (base y)) w = fderiv ℝ c (base w) (base v) := by
      have hd := (hc.contDiffAt ((kernelDomain V).isOpen.mem_nhds
        (show base w ∈ kernelDomain V from ⟨hw.1,hw.2.1⟩))).differentiableAt (by simp)
      exact DFunLike.congr_fun (hd.hasFDerivAt.comp w (baseL n).hasFDerivAt).fderiv v
    rcases hv with ⟨rfl,_⟩|⟨rfl,hv⟩
    · rw [sub_zero]
      exact (Order.smooth ((hc.fderiv_of_isOpen (kernelDomain V).isOpen
        (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := base v)))).congr
          fun w hw => (he w hw).symm
    · apply (Order.zero _).congr
      intro w hw
      rw [he w hw,hv,map_zero]; rfl
  | @linear L hl =>
    rcases hv with ⟨rfl,hv⟩|⟨rfl,hv⟩
    · rw [sub_zero]
      apply (Order.linear ((hl.fderiv_of_isOpen (kernelDomain V).isOpen
        (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := base v)))).congr
      intro w hw
      unfold Dv
      rw [linear_deriv hl hw,hv,map_zero,zero_add]
    · rw [sub_self]
      apply (Order.smooth (hl.clm_apply (contDiffOn_const (c := v.2.2)))).congr
      intro w hw
      unfold Dv
      rw [linear_deriv hl hw,hv,map_zero,zero_apply,add_zero]
  | pull hf ha => exact pull_deriv hf ha h hv
  | add ha hb ia ib =>
    apply (ia.add ib).congr
    intro w hw
    unfold Dv
    rw [fderiv_add (diff ha hw) (diff hb hw)]
    rfl
  | @mul m k a b ha hb ia ib =>
    have ax := ia.mul hb
    have ay := ha.mul ib
    rw [show m-d+k=m+k-d by ring] at ax
    rw [show m+(k-d)=m+k-d by ring] at ay
    apply (ax.add ay).congr
    intro w hw
    unfold Dv
    rw [fderiv_mul (diff ha hw) (diff hb hw)]
    simp [mul_comm,add_comm]
  | congr _ he ih =>
    apply ih.congr
    intro w hw
    exact DFunLike.congr_fun ((he.eventuallyEq_of_mem
      ((domain_open V).mem_nhds hw)).fderiv (𝕜 := ℝ)).eq_of_nhds v

lemma Order.word (hp : Order V F m p) (h : Patch V F) (l : List (Arg n)) {d : ℝ}
    (hv : ∀ v ∈ l, Direction v d) : Order V F (m - l.length * d) (partials l p) := by
  induction l with
  | nil => simpa [partials] using hp
  | cons v l ih =>
    have hd := (ih (fun w hw => hv w (by simp [hw]))).derivative h (hv v (by simp))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,
      show m - ((l.length : ℝ) + 1)*d = m-l.length*d-d by ring]
    exact hd

lemma Order.amplitude (hp : Order V F m p) (h : Patch V F) : IsAmplitude V m p := by
  refine ⟨V.isOpen,hp.regular h,?_⟩
  intro K hs hk L ht hl α γ β
  let x := (coords α).map (fun v => (v,(0 : E n),(0 : E n)))
  let y := (coords γ).map (fun v => ((0 : E n),v,(0 : E n)))
  let ξ := (coords β).map (fun v => ((0 : E n),(0 : E n),v))
  have hd := hp.word h ξ (d := 1) (by
    intro v hv
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    exact .inr ⟨rfl,rfl⟩)
  have hh := hd.word h (x ++ y) (d := 0) (by
    intro v hv
    apply Or.inl
    refine ⟨rfl,?_⟩
    rcases List.mem_append.mp hv with hv|hv <;>
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv <;> rfl)
  have he : ξ.length = ∑ i, β i := by
    simp [ξ,coords,List.length_flatMap,← List.sum_toFinset _ (List.nodup_finRange n)]
  simp only [mul_zero,sub_zero,mul_one,he] at hh
  obtain ⟨C,hC,ha⟩ := hh.bound h (Set.prod_mono hs ht) (hk.prod hl)
  refine ⟨C,hC,fun t ht s hs ζ => ?_⟩
  simpa only [partials,List.foldr_append,x,y,ξ] using ha (t,s) ⟨ht,hs⟩ ζ

section Determinants
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : Set X}

lemma matrix_det_smooth {𝕜 : Type} [RCLike 𝕜] {r : ℕ}
    {A : X → Matrix (Fin r) (Fin r) 𝕜}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) D) :
    ContDiffOn ℝ ∞ (fun x => (A x).det) D := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => ha _ _)

lemma inverse_smooth {r : ℕ} {A : X → Mat r r}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) D)
    (hn : ∀ x ∈ D, (A x).det ≠ 0) (i j : Fin r) :
    ContDiffOn ℝ ∞ (fun x => (A x)⁻¹ i j) D := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((matrix_det_smooth ha).inv hn).mul
  apply matrix_det_smooth
  intro k l
  by_cases he : k = j
  · subst k
    simp
    exact contDiffOn_const
  · simpa [Matrix.updateRow_ne he] using ha k l

lemma det_smooth {A : X → EndR n} (ha : ContDiffOn ℝ ∞ A D) :
    ContDiffOn ℝ ∞ (fun x => (A x).det) D := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let M := fun x => LinearMap.toMatrix b b (A x).toLinearMap
  have he : (fun x => (A x).det) = fun x => (M x).det :=
    funext fun x => (LinearMap.det_toMatrix b (A x).toLinearMap).symm
  rw [he]
  apply matrix_det_smooth
  intro i j
  simp only [M, LinearMap.toMatrix_apply]
  exact (b.coord i).toContinuousLinearMap.contDiff.comp_contDiffOn
    (ha.clm_apply (contDiffOn_const (c := b j)))

end Determinants

def density (half : Bool) (F : E n → E n) (z : Base n) : ℂ :=
  (jac half F z : ℂ) / (|(meanDF F z).det| : ℝ)

lemma density_smooth (h : Patch V F) (half : Bool) :
    ContDiffOn ℝ ∞ (density half F) (kernelDomain V) := by
  have hd := det_smooth (h.2.1.fderiv_of_isOpen V.isOpen (m := ∞) (by simp))
  have ht : ContDiffOn ℝ ∞ (fun z : Base n => (fderiv ℝ F z.1).det) (kernelDomain V) :=
    hd.comp contDiffOn_fst (fun _ hz => hz.1)
  have hs : ContDiffOn ℝ ∞ (fun z : Base n => (fderiv ℝ F z.2).det) (kernelDomain V) :=
    hd.comp contDiffOn_snd (fun _ hz => hz.2)
  have hj : ContDiffOn ℝ ∞ (jac half F) (kernelDomain V) := by
    cases half
    · exact hs.abs fun _ hz => diag_ne h hz.2
    · have hn : ∀ z ∈ (kernelDomain V : Set (Base n)),
          (fderiv ℝ F z.1).det * (fderiv ℝ F z.2).det ≠ 0 :=
        fun _ hz => mul_ne_zero (diag_ne h hz.1) (diag_ne h hz.2)
      exact ((ht.mul hs).abs hn).sqrt fun z hz => abs_ne_zero.mpr (hn z hz)
  have hh := hj.div ((det_smooth (mean_smooth h)).abs h.2.2)
    (fun z hz => abs_ne_zero.mpr (h.2.2 z hz))
  simpa [density,Function.comp_def] using! Complex.ofRealCLM.contDiff.comp_contDiffOn hh

def HighOrder (V : Opens (E n)) (F : E n → E n) (m : ℝ) (p : Amplitude n) : Prop :=
  ∃ q, Order V F m q ∧ ∃ R : ℝ, ∀ w ∈ domain V,
    R < ‖w.2.2‖ → R < ‖(coord F w).2‖ → p w = q w

lemma high_transfer (h : Patch V F) (hp : smoothAmp V p) (hh : HighOrder V F m p) :
    IsAmplitude V m p := by
  obtain ⟨q,hq,R,he⟩ := hh
  refine ⟨V.isOpen,hp,?_⟩
  intro K hs hk L ht hl α γ β
  obtain ⟨C,hC,hb⟩ := (hq.amplitude h).2.2 K hs hk L ht hl α γ β
  let l := (coords α).map (fun v => (v,(0 : E n),(0 : E n))) ++
    (coords γ).map (fun v => ((0 : E n),v,(0 : E n))) ++
    (coords β).map (fun v => ((0 : E n),(0 : E n),v))
  let s := m - (∑ i, β i : ℕ)
  have hc := (smooth_partials (domain_open V) hp l).continuousOn
  have hw : Continuous (fun w : Arg n => rho w.2.2 ^ s) := by
    have hρ : Continuous (fun w : Arg n => rho w.2.2) := by unfold rho; fun_prop
    exact hρ.rpow_const fun _ => Or.inl (rho_pos _).ne'
  have hsub : (K ×ˢ L) ⊆ (kernelDomain V : Set _) := Set.prod_mono hs ht
  obtain ⟨A,hA⟩ := (hk.prod hl).exists_bound_of_continuousOn
    ((transposeR n).continuous.comp_continuousOn ((mean_smooth h).continuousOn.mono hsub))
  let M := max R (|A| * |R|)
  obtain ⟨D,hd⟩ := (hk.prod (hl.prod (isCompact_closedBall (0 : E n) M))).exists_bound_of_continuousOn
    ((hc.norm.div hw.continuousOn (fun w _ => (Real.rpow_pos_of_pos (rho_pos w.2.2) s).ne')).mono
      (Set.prod_mono hs (Set.prod_mono ht (Set.subset_univ _))))
  refine ⟨max C D,hC.trans (le_max_left _ _),fun t ht' u hu ζ => ?_⟩
  have hpos := Real.rpow_pos_of_pos (rho_pos ζ) s
  rw [← div_le_iff₀ hpos]
  let w := (t,u,ζ)
  have hm : w ∈ domain V := ⟨hs ht',ht hu,trivial⟩
  by_cases hr : M < ‖ζ‖
  · have hη : R < ‖(coord F w).2‖ := by
      by_contra! hh
      have htζ := (transposeR n (meanDF F (t,u))).le_opNorm ((coord F w).2)
      have eq : transposeR n (meanDF F (t,u)) ((coord F w).2) = ζ :=
        transpose_dualInv (h.2.2 (t,u) ⟨hs ht',ht hu⟩) ζ
      rw [eq] at htζ
      exact (not_le.mpr hr) ((htζ.trans (mul_le_mul
        ((hA (t,u) ⟨ht',hu⟩).trans (le_abs_self _)) (hh.trans (le_abs_self _))
        (norm_nonneg _) (abs_nonneg _))).trans (le_max_right _ _))
    have h1 : R < ‖w.2.2‖ := (le_max_left _ _).trans_lt hr
    have h2 := (coord_smooth h).continuousOn.continuousAt ((domain_open V).mem_nhds hm)
    have heq : p =ᶠ[𝓝 w] q := by
      have hz : ContinuousAt (fun v : Arg n => ‖v.2.2‖) w := by fun_prop
      filter_upwards [(domain_open V).mem_nhds hm,hz.eventually (lt_mem_nhds h1),
        h2.snd.norm.eventually (lt_mem_nhds hη)] with v hv hv1 hv2
      exact he v hv hv1 hv2
    have ep (ds : List (Arg n)) : partials ds p =ᶠ[𝓝 w] partials ds q := by
      induction ds with
      | nil => exact heq
      | cons v ds ih => exact (ih.fderiv (𝕜 := ℝ)).mono fun _ he => DFunLike.congr_fun he v
    change ‖partials l p w‖ / _ ≤ _
    rw [(ep l).eq_of_nhds]
    exact le_max_of_le_left ((div_le_iff₀ hpos).mpr (hb t ht' u hu ζ))
  · exact le_max_of_le_right ((le_abs_self _).trans (hd (t,u,ζ)
      ⟨ht',hu,by simpa [Metric.mem_closedBall] using le_of_not_gt hr⟩))

def Expansion (V : Opens (E n)) (F : E n → E n) (m : ℝ) (p : Amplitude n) : Prop :=
  ∃ b : ℕ → Amplitude n, (∀ j, ContDiffOn ℝ ∞ (b j)
      ((V : Set _) ×ˢ (V : Set _) ×ˢ {ξ | ξ ≠ 0}) ∧
      ∀ x ∈ V, ∀ y ∈ V, ∀ ξ : E n, ξ ≠ 0 → ∀ r : ℝ, 0 < r →
      b j (x,y,r • ξ) = (r ^ (m - j) : ℝ) • b j (x,y,ξ)) ∧
    ∀ N : ℕ, 0 < N → HighOrder V F (m - N)
      (fun w => p w - ∑ j ∈ Finset.range N, b j w)

lemma Expansion.add (hp : Expansion V F m p) (hq : Expansion V F m q) :
    Expansion V F m (p+q) := by
  obtain ⟨b,hb,hr⟩ := hp
  obtain ⟨c,hc,hs⟩ := hq
  refine ⟨fun j => b j + c j,fun j => ⟨(hb j).1.add (hc j).1,?_⟩,?_⟩
  · intro x hx y hy ξ hξ r hpos
    simp only [Pi.add_apply,(hb j).2 x hx y hy ξ hξ r hpos,(hc j).2 x hx y hy ξ hξ r hpos,
      smul_add]
  · intro N hn
    obtain ⟨u,hu,R,he⟩ := hr N hn
    obtain ⟨v,hv,S,hf⟩ := hs N hn
    refine ⟨u+v,hu.add hv,max R S,fun w hw h1 h2 => ?_⟩
    simp only [Pi.add_apply,Finset.sum_add_distrib]
    have h₁ := he w hw ((le_max_left _ _).trans_lt h1) ((le_max_left _ _).trans_lt h2)
    have h₂ := hf w hw ((le_max_right _ _).trans_lt h1) ((le_max_right _ _).trans_lt h2)
    dsimp only at h₁ h₂
    rw [← h₁,← h₂]
    ring

lemma Expansion.sum {ι : Type} (s : Finset ι) {g : ι → Amplitude n}
    (hg : ∀ i, Expansion V F m (g i)) : Expansion V F m (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨fun _ => 0, fun j => ⟨contDiffOn_const,by simp⟩,fun N hn =>
      ⟨0,.zero _,0,by simp⟩⟩
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (hg i).add ih

def weighted (F : E n → E n) (c : Base n → ℂ) (a : Sym n) : Amplitude n :=
  fun w => c (base w) * a (coord F w)

lemma weighted_order {U : Set (E n)} {a : Sym n} {c : Base n → ℂ}
    (hf : Set.MapsTo F V U) (hc : ContDiffOn ℝ ∞ c (kernelDomain V))
    (ha : IsSymbol U m a) : Order V F m (weighted F c a) := by
  simpa only [zero_add] using! (Order.smooth hc).mul (Order.pull hf ha)

lemma weighted_expansion {U : Set (E n)} {a : Sym n} {c : Base n → ℂ}
    (h : Patch V F) (hf : Set.MapsTo F V U) (hc : ContDiffOn ℝ ∞ c (kernelDomain V))
    (ha : ClassicalSymbol U m a) : Expansion V F m (weighted F c a) := by
  obtain ⟨χ,b,_,hχ,hb,hr⟩ := ha
  refine ⟨fun j => weighted F c (b j),fun j => ⟨?_,?_⟩,?_⟩
  · exact (hc.comp (f := base) (by unfold base; fun_prop) (fun _ hw => ⟨hw.1,hw.2.1⟩)).mul
      (pull_smooth h hf (hb j).2)
  · intro x hx y hy ξ hξ r hpos
    exact pull_homogeneous h hf (hb j).1 c (z := (x,y)) ⟨hx,hy⟩ hξ hpos
  · intro N hn
    obtain ⟨R,hR⟩ := hχ.2.2
    refine ⟨_,weighted_order hf hc (hr N hn),R,fun w _ _ hw => ?_⟩
    simp [weighted,remainderSym,hR _ hw,mul_sub,Finset.mul_sum]

open AmplitudeReduction (ClassicalAmplitude)

lemma Expansion.classical (hp : Expansion V F m p) (h : Patch V F)
    (ha : IsAmplitude V m p) : ClassicalAmplitude V m p := by
  obtain ⟨b,hb,hr⟩ := hp
  obtain ⟨ψ,hψ⟩ := exists_cutoff n
  let χ := fun ζ => 1 - ψ ζ
  obtain ⟨R,hR⟩ := hψ.2.1.isBounded.subset_closedBall (0 : E n)
  have hc : SymbolCutoff χ := by
    refine ⟨contDiff_const.sub hψ.1,?_,R,?_⟩
    · filter_upwards [hψ.2.2] with ζ hζ
      simp [χ,hζ]
    · intro ζ hζ
      have he : ζ ∉ tsupport ψ := fun ht => (not_le.mpr hζ) (by
        simpa [Metric.mem_closedBall] using hR ht)
      simp [χ,image_eq_zero_of_notMem_tsupport he]
  refine ⟨ha,χ,b,hc,hb,fun N hn => high_transfer h ?_ ?_⟩
  · apply ha.2.1.sub
    apply ContDiffOn.sum
    intro j _
    intro w hw
    by_cases hz : w.2.2 = 0
    · apply ContDiffAt.contDiffWithinAt
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      have ht : Tendsto (fun y : Arg n => y.2.2) (𝓝 w) (𝓝 0) := by
        rw [← hz]
        exact (show Continuous (fun y : Arg n => y.2.2) by fun_prop).continuousAt
      filter_upwards [ht.eventually hc.2.1] with y hy
      simp [hy]
    · exact ((hc.1.contDiffAt.comp w (by fun_prop : ContDiffAt ℝ ∞
        (fun y : Arg n => y.2.2) w)).mul ((hb j).1.contDiffAt
          ((V.isOpen.prod (V.isOpen.prod isOpen_ne)).mem_nhds ⟨hw.1,hw.2.1,hz⟩))).contDiffWithinAt
  · obtain ⟨q,hq,S,hs⟩ := hr N hn
    obtain ⟨T,ht⟩ := hc.2.2
    refine ⟨q,hq,max S T,fun w hw h₁ h₂ => ?_⟩
    simpa only [ht _ ((le_max_right _ _).trans_lt h₁),one_mul] using
      hs w hw ((le_max_left _ _).trans_lt h₁) ((le_max_left _ _).trans_lt h₂)

lemma preserved_of_order {b : Base n → E n → ℂ} {cl : Prop} (h : Patch V F)
    (ho : Order V F m (transport F b)) (he : cl → Expansion V F m (transport F b)) :
    Preserved V F m b cl :=
  ⟨ho.amplitude h,fun hc => (he hc).classical h (ho.amplitude h),
    controlled_limit h (ho.amplitude h)⟩

theorem scalarLaw : Expected.scalarLaw := by
  intro n V U F m a h hf ha half
  refine ⟨preserved_of_order h ?_ ?_,fun _ ht ζ => scalar_diag h a half ht ζ⟩
  all_goals
    rw [show transport F (scalar half F a) = weighted F (density half F) a by
      funext w
      simp only [transport,scalar,weighted,density,base,coord]
      ring]
  · exact weighted_order hf (density_smooth h half) ha
  · exact weighted_expansion h hf (density_smooth h half)

theorem frameLaw : Expected.frameLaw := by
  intro n p q V U F m a T S h hf ha hT hS hn half i j
  let c := fun (l : Fin q) (k : Fin p) (z : Base n) =>
    (T z.1)⁻¹ i k * S z.2 l j * density half F z
  have hc (l : Fin q) (k : Fin p) : ContDiffOn ℝ ∞ (c l k) (kernelDomain V) :=
    (((inverse_smooth hT (fun t ht => (hn t ht).1) i k).comp contDiffOn_fst
       (fun _ hz => hz.1)).mul ((hS l j).comp contDiffOn_snd
       (fun _ hz => hz.2))).mul (density_smooth h half)
  have he : transport F (framed half F a T S i j) =
      ∑ l : Fin q, ∑ k : Fin p, weighted F (c l k) (fun z => a z k l) := by
    funext w
    simp only [transport,framed,Matrix.mul_apply,Finset.sum_apply,weighted,c,coord,base,
      density,Finset.sum_mul,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro k _
    ring
  refine ⟨preserved_of_order h ?_ ?_,
    fun _ ht ζ => frame_diag h a T S half i j ht ζ⟩
  · rw [he]
    exact Order.sum _ fun l => Order.sum _ fun k => weighted_order hf (hc l k) (ha k l)
  · intro hcl
    rw [he]
    exact Expansion.sum _ fun l => Expansion.sum _ fun k =>
      weighted_expansion h hf (hc l k) (hcl k l)

end JointExpansions.AN19.Coordinate
