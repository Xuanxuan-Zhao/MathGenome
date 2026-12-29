import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.ProjectionFamily
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactTransform
import MathGenome.Internal.FourierSobolev.P102.U4.RegularDerivatives
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory TopologicalSpace Set Metric
open JointExpansions.AN19
open JointAnalysis.AN11 (compactExtension compactExtension_spec)
open P102.U4 (smoothFunctions_withSeminorms smoothSeminorm_le_iff coordinateVector
  testToSmooth smoothCutoffProduct)
open private splitIntegral phase from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_02
namespace JointExpansions.AN16.ProjectionFamily

variable {n : ℕ}

lemma line_eq (s : ℝ) : line s = s • coordinateVector 1 0 := by
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  simp [hi, line, coordinateVector, EuclideanSpace.basisFun_apply]

def projection (ω : Direction n) : E n →L[ℝ] E 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := project ω
      map_add' := by
        intro x y
        simp [project, line_eq, dot, inner_add_left, add_smul]
      map_smul' := by
        intro r x
        simp [project, line_eq, dot, real_inner_smul_left, mul_smul] }

lemma dot_bound (ω : Direction n) (x : E n) : |dot x ω.val| ≤ ‖x‖ := by
  simpa [dot, norm_eq_of_mem_sphere ω] using abs_real_inner_le_norm x ω.val

lemma smooth_global (φ : Smooth n) : ContDiff ℝ (⊤ : ℕ∞) φ.val :=
  contDiffOn_univ.mp φ.property.1

theorem pullback : Expected.pullback := by
  intro n ω
  let p := projection ω
  let L : Smooth 1 →ₗ[ℂ] Smooth n :=
    { toFun := fun φ => ⟨φ.val ∘ p, ((smooth_global φ).comp p.contDiff).contDiffOn,
        fun x hx => (hx trivial).elim⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨⟨L, ?_⟩, fun _ _ => rfl⟩
  apply WithSeminorms.continuous_of_isBounded smoothFunctions_withSeminorms
    smoothFunctions_withSeminorms
  intro i
  let K : Compacts (E 1) := ⟨p '' i.1.val, i.1.val.isCompact.image p.continuous⟩
  refine ⟨{(⟨K, subset_univ _⟩, i.2)}, 1, ?_⟩
  intro φ
  simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply]
  apply (smoothSeminorm_le_iff i.1.val i.1.property i.2 (L φ) _ (apply_nonneg _ _)).mpr
  intro k hk a x hx
  let c := fun j => dot (coordinateVector n (a j)) ω.val
  have hp (j) : p (coordinateVector n (a j)) = c j • coordinateVector 1 0 :=
    line_eq _
  have hc : ‖∏ j, c j‖ ≤ 1 := by
    rw [Real.norm_eq_abs, Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro j _
    exact (dot_bound ω _).trans (by simp [coordinateVector])
  change ‖iteratedFDeriv ℝ k (φ.val ∘ p) x (fun j => coordinateVector n (a j))‖ ≤ _
  rw [p.iteratedFDeriv_comp_right (smooth_global φ) x (by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hp]
  rw [ContinuousMultilinearMap.map_smul_univ _ c (fun _ => coordinateVector 1 0), norm_smul]
  apply (mul_le_of_le_one_left (norm_nonneg _) hc).trans
  exact (smoothSeminorm_le_iff K (Ω := ⊤) (subset_univ _) i.2 φ _ (apply_nonneg _ _)).mp
    le_rfl k hk (fun _ => 0) (p x) ⟨x, hx, rfl⟩

private lemma projected_support (T : Dist n) (h : IsCompact (relativeSupport T))
    (ω : Direction n) (D : Dist 1) (L : Smooth 1 →L[ℂ] Smooth n)
    (hL : ∀ φ x, (L φ).val x = φ.val (project ω x))
    (hd : ∀ φ, D φ = compactExtension T h (L (testToSmooth ℂ φ))) :
    relativeSupport D ⊆ project ω '' relativeSupport T := by
  have hp : Continuous (project ω) := (projection ω).continuous
  intro s hs
  by_contra hn
  refine P102.U4.notMem_relativeSupport_of_vanishes D
    (h.image hp).isClosed.isOpen_compl (subset_univ _) ?_ hn hs
  intro φ hφ
  obtain ⟨χ,hχ⟩ := P102.U4.exists_supportCutoff T h
  rw [hd]
  refine ((compactExtension_spec T h).2.2 χ hχ _).trans ?_
  refine (P102.U4.supportLocality n ℂ ⊤ T _ 0
    (project ω ⁻¹' (tsupport φ)ᶜ) (isClosed_closure.isOpen_compl.preimage hp)
    (fun x hx hx' => hφ hx' ⟨x,hx,rfl⟩) ?_).trans (map_zero T)
  intro x hx
  change (L (testToSmooth ℂ φ)).val x * χ x = 0
  rw [hL]
  exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _

private lemma slice (T : Dist n) (h : IsCompact (relativeSupport T))
    (ω : Direction n) (D : Dist 1) (k : IsCompact (relativeSupport D))
    (L : Smooth 1 →L[ℂ] Smooth n)
    (hL : ∀ φ x, (L φ).val x = φ.val (project ω x))
    (hd : ∀ φ, compactExtension D k φ = compactExtension T h (L φ)) (σ : ℝ) :
    compactFourier D k (line σ) = compactFourier T h (σ • ω.val) := by
  obtain ⟨_,_,_,_,he,_⟩ := CompactTransform.compact D k
  obtain ⟨_,_,_,_,hg,_⟩ := CompactTransform.compact T h
  obtain ⟨e,he,he'⟩ := he (line σ)
  obtain ⟨g,hg,hg'⟩ := hg (σ • ω.val)
  rw [he',hg',hd]
  apply congrArg (compactExtension T h)
  apply Subtype.ext
  funext x
  rw [hL, he, hg]
  simp [project, dot, line, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Finset.mul_sum, mul_assoc]

theorem family : Expected.family := by
  intro n T h
  choose L hL using fun ω : Direction n => pullback ω
  choose D hd hk using fun ω =>
    JointAnalysis.AN07.smoothDualRestriction ((compactExtension T h).comp (L ω))
  have hs (ω) := projected_support T h ω (D ω) (L ω) (hL ω) (hd ω)
  refine ⟨D, ?_, ?_⟩
  · intro ω
    have he : (compactExtension T h).comp (L ω) = compactExtension (D ω) (hk ω) :=
      (compactExtension_spec (D ω) (hk ω)).2.1 _ (fun φ => (hd ω φ).symm)
    have eq (φ) : compactExtension (D ω) (hk ω) φ = compactExtension T h (L ω φ) :=
      DFunLike.congr_fun he.symm φ
    refine ⟨hk ω, hs ω, ?_, slice T h ω _ (hk ω) _ (hL ω) eq⟩
    exact fun φ => ⟨L ω φ, hL ω φ, eq φ, fun χ hχ =>
      (eq φ).trans ((compactExtension_spec T h).2.2 χ hχ _)⟩
  · obtain ⟨B,hB⟩ := h.exists_bound_of_continuousOn continuous_id.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun ω s h' => ?_⟩
    obtain ⟨x,hx,rfl⟩ := hs ω h'
    exact ⟨dot x ω.val, abs_le.mp ((dot_bound ω x).trans
      ((hB x hx).trans (le_max_left _ _))), rfl⟩

private lemma regular_extension (f : E n → ℂ) (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ (T : Dist n) (h : IsCompact (relativeSupport T)),
      ∀ ψ : Smooth n, compactExtension T h ψ = ∫ x, f x * ψ.val x ∂euclideanVolume n := by
  let T : Dist n := P102.U4.regularDistribution ⊤ f
  have ht (φ : TestSpace (n := n) ⊤) : T φ = ∫ x, f x * φ x := by
    refine (P102.U4.regular_pairing n ℂ ⊤ f
      (hf.continuousOn.locallyIntegrableOn MeasurableSet.univ) φ).trans ?_
    exact setIntegral_univ
  have hs : relativeSupport T ⊆ tsupport f := by
    intro x hx
    by_contra hn
    refine P102.U4.notMem_relativeSupport_of_vanishes T
      (isClosed_tsupport f).isOpen_compl (subset_univ _) ?_ hn hx
    intro φ hφ
    rw [ht]
    have hz : (fun y => f y * φ y) = 0 := by
      funext y
      by_cases hy : y ∈ tsupport φ
      · exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (hφ hy)) _
      · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hy)
    rw [hz]
    exact integral_zero _ _
  have h : IsCompact (relativeSupport T) :=
    IsCompact.of_isClosed_subset hc (isClosed_univ.sdiff (P102.U4.vanishingRegion_isOpen T)) hs
  refine ⟨T,h,fun ψ => ?_⟩
  obtain ⟨b,_,U,hU,_,hb⟩ := P102.U4.cutoff n ⊤ ⟨tsupport f,hc⟩ (subset_univ _)
  let χ : TestSpace (n := n) ⊤ :=
    TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] ℂ) b
  have hχ (x) (hx : x ∈ U) : χ x = 1 := by
    change (b x : ℂ) = 1
    rw [hb x hx, Complex.ofReal_one]
  refine ((compactExtension_spec T h).2.2 χ ⟨U, hs.trans hU, hχ⟩ ψ).trans ?_
  rw [ht]
  apply integral_congr_ae
  filter_upwards [] with x
  change f x * (ψ.val x * χ x) = _
  by_cases hx : x ∈ tsupport f
  · rw [hχ x (hU hx), mul_one]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]

theorem regular : Expected.regular := by
  intro n f hf hc
  obtain ⟨T,h,ht⟩ := regular_extension f hf.continuous hc
  refine ⟨T,h,ht,?_⟩
  intro D hd ω k φ
  obtain ⟨_,_,hp,_⟩ := hd ω
  obtain ⟨ψ,hψ,he,_⟩ := hp φ
  have hi : Integrable (fun x => f x * ψ.val x) :=
    (hf.continuous.mul (smooth_global ψ).continuous).integrable_of_hasCompactSupport
      (hc.mul_right (f' := ψ.val))
  rw [he,ht,splitIntegral ω _ hi]
  unfold offsetVolume R subspaceVolume
  apply integral_congr_ae
  filter_upwards [] with s
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [] with y
  have ha : dot (s • ω.val + y.val) ω.val = s := by
    simpa using phase ω 1 s y
  rw [hψ, project, ha]

end JointExpansions.AN16.ProjectionFamily
