import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Forms
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Manifolds
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

open Set Filter
open scoped ContDiff Manifold Topology TensorProduct

namespace GeoEleven.Forms

open Specs.GeoEleven.Forms

noncomputable section

abbrev Fiber := @FiberValue
abbrev Form := @FormValue
abbrev coefficients := @coefficientsValue
abbrev chartMap := @chartMapValue
abbrev IsSmooth := @IsSmoothValue
abbrev SmoothForm := @SmoothFormValue
abbrev pullback := @pullbackValue
abbrev wedgeFiber := @wedgeFiberValue
abbrev wedge := @wedgeValue
abbrev exteriorDerivative := @exteriorDerivativeValue
abbrev ofFunction := @ofFunctionValue
abbrev toFunction := @toFunctionValue

theorem exteriorDerivative_extension : exteriorDerivative_extensionType := by
  intro E H M V _ _ _ _ _ _ _ I q η x g hg heq
  have hx := mem_extChartAt_target (I := I) x
  have hg' : HasFDerivWithinAt (coefficients I η x) (fderiv ℝ g (extChartAt I x x))
      (extChartAt I x).target (extChartAt I x x) :=
    hg.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq heq.symm
      (heq.self_of_nhdsWithin hx).symm
  unfold exteriorDerivativeValue extDerivWithin extDeriv
  rw [hg'.fderivWithin (uniqueDiffWithinAt_extChartAt_target (I := I) x)]

theorem toFunction_ofFunction : toFunction_ofFunctionType := by
  intro E H M V _ _ _ _ _ _ _ I f
  rfl

theorem ofFunction_toFunction : ofFunction_toFunctionType := by
  intro E H M V _ _ _ _ _ _ _ I η
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg (η x) (Subsingleton.elim Fin.elim0 v)

private theorem smoothExtension_postcomp {E V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : E → V} {s : Set E} {z : E} (g : V →L[ℝ] W)
    (h : HasSmoothExtensionAt f s z) : HasSmoothExtensionAt (g ∘ f) s z := by
  obtain ⟨U, F, hU, hz, hF, heq, heqz⟩ := h
  exact ⟨U, g ∘ F, hU, hz, g.contDiff.comp_contDiffOn hF,
    fun y hy => congrArg g (heq hy), congrArg g heqz⟩

theorem isSmooth_ofFunction_iff : isSmooth_ofFunction_iffType := by
  intro E H M V _ _ _ _ _ _ _ I f
  let e := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E V (Fin 0)).toContinuousLinearEquiv
  have hc (a : M) : coefficients I (ofFunction I f) a = e ∘ (f ∘ (extChartAt I a).symm) := by
    funext z
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  constructor <;> intro h a z hz
  · have he := h a z hz
    change HasSmoothExtensionAt (coefficients I (ofFunction I f) a) _ _ at he
    rw [hc a] at he
    have h' := smoothExtension_postcomp e.symm.toContinuousLinearMap he
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using h'
  · change HasSmoothExtensionAt (coefficients I (ofFunction I f) a) _ _
    rw [hc a]
    exact smoothExtension_postcomp e.toContinuousLinearMap (h a z hz)

theorem isSmooth_ofFunction_iff_contMDiff : isSmooth_ofFunction_iff_contMDiffType := by
  intro E H M V _ _ _ _ _ _ _ I _ _ f
  rw [isSmooth_ofFunction_iff I f]
  constructor
  · intro h x
    have hd := smoothExtensionAt_contDiffWithinAt (h x _ (mem_extChartAt_target x))
    have hs := isOpen_extChartAt_target (I := I) x
    have hza := hs.mem_nhds (mem_extChartAt_target (I := I) x)
    have hloc := hd.contDiffAt hza
    have hcont : ContinuousAt f x := by
      have hcomp := hloc.continuousAt.comp (continuousAt_extChartAt (I := I) x)
      refine hcomp.congr ?_
      filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
      exact congrArg f ((extChartAt I x).left_inv hy)
    apply contMDiffAt_iff.2
    refine ⟨hcont, ?_⟩
    simpa [extChartAt_model_space_eq_id] using hloc.contDiffWithinAt (s := range I)
  · intro h a z hz
    -- On an open chart target, the coordinate function itself is the extension.
    refine ⟨(extChartAt I a).target, _, isOpen_extChartAt_target a, hz, ?_, fun _ _ => rfl, rfl⟩
    intro y hy
    have hys : (extChartAt I a).symm y ∈ (chartAt H a).source := by
      rw [← extChartAt_source I]
      exact (extChartAt I a).map_target hy
    have ht := ((contMDiffAt_iff_of_mem_source (I := I) (I' := 𝓘(ℝ, V)) hys
        (mem_chart_source V (f ((extChartAt I a).symm y)))).1
      (h ((extChartAt I a).symm y))).2
    rw [(extChartAt I a).right_inv hy] at ht
    have ht' : ContDiffAt ℝ ∞ (f ∘ (extChartAt I a).symm) y := by
      simpa [extChartAt_model_space_eq_id, ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ] using ht
    exact ht'.contDiffWithinAt


private theorem wedgeFiber_comp {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {p q : ℕ} (α : F [⋀^Fin p]→L[ℝ] ℝ) (β : F [⋀^Fin q]→L[ℝ] ℝ) (L : E →L[ℝ] F) :
    (wedgeFiber α β).compContinuousLinearMap L =
      wedgeFiber (α.compContinuousLinearMap L) (β.compContinuousLinearMap L) := by
  ext v
  change LinearMap.mul' ℝ ℝ
      ((α.toAlternatingMap.domCoprod β.toAlternatingMap) ((L ∘ v) ∘ finSumFinEquiv)) =
    LinearMap.mul' ℝ ℝ
      (((α.compContinuousLinearMap L).toAlternatingMap.domCoprod
        (β.compContinuousLinearMap L).toAlternatingMap) (v ∘ finSumFinEquiv))
  simp only [AlternatingMap.domCoprod_apply, sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  induction σ using Quotient.inductionOn'
  simp only [AlternatingMap.domCoprod.summand_mk'', _root_.smul_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply]
  rfl

private theorem finiteDimensional_scalarAlternating {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (q : ℕ) :
    FiniteDimensional ℝ (E [⋀^Fin q]→L[ℝ] ℝ) := by
  let L : (E [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin q => E) ℝ :=
    { toFun := fun f => f.toMultilinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective L (fun f g h =>
    ContinuousAlternatingMap.ext fun v =>
      congrArg (fun A : MultilinearMap ℝ (fun _ : Fin q => E) ℝ => A v) h)

private def wedgeFiberBilinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ} :
    (E [⋀^Fin p]→L[ℝ] ℝ) →ₗ[ℝ] (E [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ]
      (E [⋀^Fin (p + q)]→L[ℝ] ℝ) := by
  refine LinearMap.mk₂ ℝ wedgeFiber ?_ ?_ ?_ ?_
  all_goals
    intros
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    simp only [ContinuousAlternatingMap.toAlternatingMap_add,
      ContinuousAlternatingMap.toAlternatingMap_smul]
    change (_ : E [⋀^Fin (p + q)]→ₗ[ℝ] ℝ) = _
    simp only [wedgeFiber, wedgeFiberValue, ← AlternatingMap.domCoprod'_apply,
      ContinuousAlternatingMap.toAlternatingMap_add,
      ContinuousAlternatingMap.toAlternatingMap_smul, TensorProduct.add_tmul,
      TensorProduct.tmul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      map_add, map_smul, AlternatingMap.domDomCongr_add, AlternatingMap.domDomCongr_smul,
      LinearMap.compAlternatingMap_add, LinearMap.compAlternatingMap_smul]

set_option backward.isDefEq.respectTransparency false in
private def wedgeFiberCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p q : ℕ) :
    (E [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ]
      (E [⋀^Fin (p + q)]→L[ℝ] ℝ) :=
  letI := finiteDimensional_scalarAlternating (E := E) p
  letI := finiteDimensional_scalarAlternating (E := E) q
  let lift : ((E [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] (E [⋀^Fin (p + q)]→L[ℝ] ℝ)) →ₗ[ℝ]
      ((E [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin (p + q)]→L[ℝ] ℝ)) :=
    LinearMap.toContinuousLinearMap.toLinearMap
  let L := lift.comp wedgeFiberBilinear
  { toLinearMap := L
    cont := by
      exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ)
        (E := E [⋀^Fin p]→L[ℝ] ℝ)
        (F' := (E [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin (p + q)]→L[ℝ] ℝ)) L }

set_option backward.isDefEq.respectTransparency false in
theorem isSmooth_wedge : isSmooth_wedgeType := by
  intro E H M _ _ _ _ _ _ I p q α β hα hβ a z hz
  obtain ⟨U, A, hU, hzU, hA, hαU, hαz⟩ := hα a z hz
  obtain ⟨W, B, hW, hzW, hB, hβW, hβz⟩ := hβ a z hz
  have hcoef (y : E) :
      coefficients I (wedge I α β) a y =
        wedgeFiber (coefficients I α a y) (coefficients I β a y) := by
    let x := (extChartAt I a).symm y
    exact wedgeFiber_comp (E := E) (F := TangentSpace I x) (α x) (β x)
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I a).symm (range I) y)
  refine ⟨U ∩ W, fun y => wedgeFiber (A y) (B y), hU.inter hW, ⟨hzU, hzW⟩, ?_, ?_, ?_⟩
  · exact (((wedgeFiberCLM (E := E) p q).contDiff.comp_contDiffOn
      (hA.mono inter_subset_left)).clm_apply (hB.mono inter_subset_right))
  · intro y hy
    change wedgeFiber (A y) (B y) = coefficients I (wedge I α β) a y
    rw [hcoef, hαU ⟨hy.1, hy.2.1⟩, hβW ⟨hy.1, hy.2.2⟩]
  · change wedgeFiber (A z) (B z) = coefficients I (wedge I α β) a z
    rw [hcoef, hαz, hβz]


set_option backward.isDefEq.respectTransparency false in
theorem exteriorDerivative_ofFunction : exteriorDerivative_ofFunctionType := by
  intro E H M V _ _ _ _ _ _ _ I _ f x hf v
  let c := extChartAt I x
  let g : E → V := f ∘ c.symm
  have hc : coefficients I (ofFunction I f) x =
      fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (g y) := by
    funext y
    exact ContinuousAlternatingMap.ext fun _ => rfl
  have hchart : mvfderiv I c x (v 0) = v 0 := by
    rw [mvfderiv, mfderiv_extChartAt_self]
    rfl
  have hdf : mvfderiv I f x (v 0) = fderivWithin ℝ g (range I) (c x) (v 0) := by
    rw [mvfderiv, mfderiv, ite_eq_left hf]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id]
    rfl
  change extDerivWithin (coefficients I (ofFunction I f) x) c.target (c x)
    (fun i => mvfderiv I c x (v i)) = _
  rw [hc, extDerivWithin_constOfIsEmpty _ (uniqueDiffWithinAt_extChartAt_target x), hdf]
  change fderivWithin ℝ g c.target (c x) (mvfderiv I c x (v 0)) = _
  rw [hchart, fderivWithin_congr_set extChartAt_target_eventuallyEqSet]


section Pullback

variable {E F H K M N V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [IsManifold I ∞ M] [IsManifold J ∞ N] {q : ℕ}
  {f : M → N} {a : M} {b : N} {z : E}

set_option backward.isDefEq.respectTransparency false in
theorem coefficients_pullback (η : Form (M := N) J q V)
    (hz : z ∈ (extChartAt I a).target)
    (hb : f ((extChartAt I a).symm z) ∈ (extChartAt J b).source)
    (hf : MDifferentiableAt I J f ((extChartAt I a).symm z)) :
    coefficients I (pullback I J f η) a z =
      (coefficients J η b (chartMap I J f a b z)).compContinuousLinearMap
        (fderivWithin ℝ (chartMap I J f a b) (extChartAt I a).target z) := by
  let c := extChartAt I a
  let d := extChartAt J b
  have hbs : f (c.symm z) ∈ (chartAt K b).source := by
    rwa [← extChartAt_source J]
  have hd := mdifferentiableAt_extChartAt (I := J) hbs
  have hci := mdifferentiableWithinAt_extChartAt_symm (I := I) hz
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, E) (range I) z :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (I.uniqueDiffOn z (extChartAt_target_subset_range a hz))
  have hD := mfderiv_comp_mfderivWithin z (hd.comp _ hf) hci hu
  rw [mfderiv_comp _ hd hf] at hD
  change mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, F) (chartMap I J f a b) (range I) z = _ at hD
  rw [mfderivWithin_eq_fderivWithin] at hD
  have hDz : fderivWithin ℝ (chartMap I J f a b) (extChartAt I a).target z =
      (mfderiv J 𝓘(ℝ, F) d (f (c.symm z))).comp
        ((mfderiv I J f (c.symm z)).comp (mfderivWithin 𝓘(ℝ, E) I c.symm (range I) z)) := by
    rw [fderivWithin_congr_set (extChartAt_target_eventuallyEqSet_of_mem hz)]
    change fderivWithin ℝ (chartMap I J f a b) (range I) z = _ at hD
    exact hD
  have hleft : d.symm (chartMap I J f a b z) = f (c.symm z) := d.left_inv hb
  have hinv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := J) hb
  apply ContinuousAlternatingMap.ext
  intro v
  change η (f (c.symm z)) (fun i => mfderiv I J f (c.symm z)
      (mfderivWithin 𝓘(ℝ, E) I c.symm (range I) z (v i))) =
    η (d.symm (chartMap I J f a b z)) (fun i =>
      mfderivWithin 𝓘(ℝ, F) J d.symm (range J) (chartMap I J f a b z)
        (fderivWithin ℝ (chartMap I J f a b) c.target z (v i)))
  rw [hDz]
  have hinv' (w : TangentSpace J (f (c.symm z))) :
      mfderivWithin 𝓘(ℝ, F) J d.symm (range J) (chartMap I J f a b z)
        (mfderiv J 𝓘(ℝ, F) d (f (c.symm z)) w) = w :=
    DFunLike.congr_fun hinv w
  let w : Fin q → TangentSpace J (f (c.symm z)) := fun i =>
    mfderiv I J f (c.symm z) (mfderivWithin 𝓘(ℝ, E) I c.symm (range I) z (v i))
  change η (f (c.symm z)) w = η (d.symm (chartMap I J f a b z)) (fun i =>
    mfderivWithin 𝓘(ℝ, F) J d.symm (range J) (chartMap I J f a b z)
      (mfderiv J 𝓘(ℝ, F) d (f (c.symm z)) (w i)))
  have hw : (fun i => mfderivWithin 𝓘(ℝ, F) J d.symm (range J) (chartMap I J f a b z)
      (mfderiv J 𝓘(ℝ, F) d (f (c.symm z)) (w i))) = w :=
    funext fun i => hinv' (w i)
  rw [hw]
  exact congrArg (fun x : N => η x w) hleft.symm

set_option backward.isDefEq.respectTransparency false in
theorem isSmooth_pullback_of_chartExtensions (η : Form (M := N) J q V)
    (hη : IsSmooth J η) (hf : MDifferentiable I J f)
    (hcharts : ∀ a : M, ∀ z ∈ (extChartAt I a).target,
      HasSmoothExtensionAt (chartMap I J f a (f ((extChartAt I a).symm z)))
        (extChartAt I a).target z) :
    IsSmooth I (pullback I J f η) := by
  intro a z hz
  let c := extChartAt I a
  let b := f (c.symm z)
  let d := extChartAt J b
  let g := chartMap I J f a b
  have hgz : g z ∈ d.target := mem_extChartAt_target b
  obtain ⟨U, G, hU, hzU, hG, hGagree, hGz⟩ := hcharts a z hz
  obtain ⟨W, B, hW, hzW, hB, hBagree, _⟩ := hη b (g z) hgz
  have hsource : IsOpen d.source := by
    rw [extChartAt_source]
    exact (chartAt K b).open_source
  have hpre : (f ∘ c.symm) ⁻¹' d.source ∈ 𝓝 z :=
    ((hf (c.symm z)).continuousAt.comp
      (continuousAt_extChartAt_symm'' hz)) (hsource.mem_nhds (mem_extChartAt_source b))
  obtain ⟨T, hTsub, hT, hzT⟩ := mem_nhds_iff.1 hpre
  let O := (U ∩ G ⁻¹' W) ∩ T
  have hO : IsOpen O := (hG.continuousOn.isOpen_inter_preimage hU hW).inter hT
  have hzO : z ∈ O := ⟨⟨hzU, by change G z ∈ W; rwa [hGz]⟩, hzT⟩
  let A := fun y => (B (G y)).compContinuousLinearMap (fderiv ℝ G y)
  have hA : ContDiffOn ℝ ∞ A O := by
    have hG' : ContDiffOn ℝ ∞ (fderiv ℝ G) O :=
      (hG.fderiv_of_isOpen hU (by simp)).mono (fun _ hy => hy.1.1)
    have hpoly : ContDiff ℝ ∞ (ContinuousAlternatingMap.compContinuousLinearMapCLM :
        (E →L[ℝ] F) → (F [⋀^Fin q]→L[ℝ] V) →L[ℝ] (E [⋀^Fin q]→L[ℝ] V)) :=
      contDiffOn_univ.1 (ContinuousAlternatingMap.cpolynomialOn_compContinuousLinearMapCLM
        univ).contDiffOn
    exact (hpoly.comp_contDiffOn hG').clm_apply ((hB.comp_inter hG).mono inter_subset_left)
  have hagree : EqOn A (coefficients I (pullback I J f η) a) (c.target ∩ O) := by
    intro y hy
    have hb : f (c.symm y) ∈ d.source := hTsub hy.2.2
    have hgy : g y ∈ d.target := d.map_source hb
    have hGy : G y = g y := hGagree ⟨hy.1, hy.2.1.1⟩
    have heq : G =ᶠ[𝓝[c.target] y] g := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hy.2.1.1)] with t ht htU
      exact hGagree ⟨ht, htU⟩
    have hd : DifferentiableAt ℝ G y :=
      (hG.contDiffAt (hU.mem_nhds hy.2.1.1)).differentiableAt (by simp)
    have hdg := (hd.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      heq.symm hGy.symm).fderivWithin (uniqueDiffOn_extChartAt_target a y hy.1)
    have hbw : g y ∈ W := hGy ▸ hy.2.1.2
    change (B (G y)).compContinuousLinearMap (fderiv ℝ G y) = _
    rw [coefficients_pullback η hy.1 hb (hf _), ← hdg, hGy, hBagree ⟨hgy, hbw⟩]
  exact ⟨O, A, hO, hzO, hA, hagree, hagree ⟨hz, hzO⟩⟩

theorem isSmooth_pullback_boundaryless {f : M → N} [I.Boundaryless]
    {η : Form (M := N) J q V} (hη : IsSmooth J η) (hf : ContMDiff I J ∞ f) :
    IsSmooth I (pullback I J f η) := by
  apply isSmooth_pullback_of_chartExtensions η hη (hf.mdifferentiable (by simp))
  intro a z hz
  let c := extChartAt I a
  let b := f (c.symm z)
  let d := extChartAt J b
  have hsource : IsOpen d.source := by
    rw [extChartAt_source]
    exact (chartAt K b).open_source
  let U := c.target ∩ (f ∘ c.symm) ⁻¹' d.source
  have hOn : ContinuousOn (f ∘ c.symm) c.target :=
    hf.continuous.comp_continuousOn (continuousOn_extChartAt_symm a)
  have hU : IsOpen U := hOn.isOpen_inter_preimage (isOpen_extChartAt_target a) hsource
  have hzU : z ∈ U := ⟨hz, mem_extChartAt_source b⟩
  refine ⟨U, chartMap I J f a b, hU, hzU, ?_, fun _ _ => rfl, rfl⟩
  intro y hy
  have ha : c.symm y ∈ (chartAt H a).source := by
    rw [← extChartAt_source I]
    exact c.map_target hy.1
  have hb : f (c.symm y) ∈ (chartAt K b).source := by rw [← extChartAt_source J]; exact hy.2
  have ht := ((contMDiffAt_iff_of_mem_source (I := I) (I' := J) ha hb).1 (hf (c.symm y))).2
  rw [c.right_inv hy.1] at ht
  have ht' : ContDiffAt ℝ ∞ (chartMap I J f a b) y :=
    ht.contDiffAt (by simp [ModelWithCorners.Boundaryless.range_eq_univ])
  exact ht'.contDiffWithinAt


/-- In the ambient-extension convention, the chartwise pullback agrees with the pointwise
pullback and preserves smoothness, including at the boundary. -/
theorem isSmooth_pullback_ambient {f : M → N}
    (hI : HasAmbientSmoothAtlas I M) (hf : AmbientSmooth I J f)
    {η : Form (M := N) J q V} (hη : IsSmooth J η) :
    IsSmooth I (pullback I J f η) := by
  have hmf : ContMDiff I J ∞ f :=
    contMDiffOn_univ.1 (ambientSmoothOn_contMDiffOn hf)
  apply isSmooth_pullback_of_chartExtensions η hη (hmf.mdifferentiable (by simp))
  intro a z hz
  let c := extChartAt I a
  let x := c.symm z
  let d := extChartAt I x
  let e := extChartAt J (f x)
  let t : E → E := d ∘ c.symm
  let g : E → F := chartMap I J f x (f x)
  let S := I.symm ⁻¹' ((chartAt H a).symm ≫ₕ chartAt H x).source ∩ range I
  let R := d.target ∩ d.symm ⁻¹' (univ ∩ f ⁻¹' e.source)
  have hs (y : E) (hy : y ∈ c.target) (hdy : c.symm y ∈ d.source) : y ∈ S := by
    rw [extChartAt_target] at hy
    rw [extChartAt_source] at hdy
    exact ⟨⟨hy.1, hdy⟩, hy.2⟩
  have ht : HasSmoothExtensionAt t S z :=
    hI (chartAt H a) (chartAt H x) (chart_mem_atlas H a) (chart_mem_atlas H x)
      z (hs z hz (mem_extChartAt_source x))
  have hg : HasSmoothExtensionAt g R (t z) := hf.2 x (mem_univ x)
  obtain ⟨U, T, hU, hzU, hT, hTeq, hTz⟩ := ht
  obtain ⟨W, G, hW, hzW, hG, hGeq, _⟩ := hg
  have hc : ContinuousAt c.symm z := continuousAt_extChartAt_symm'' hz
  have hn : (c.symm ⁻¹' d.source ∩ (f ∘ c.symm) ⁻¹' e.source) ∈ 𝓝 z :=
    Filter.inter_mem
      (hc (extChartAt_source_mem_nhds x))
      ((hmf.continuous.continuousAt.comp hc) (extChartAt_source_mem_nhds (f x)))
  obtain ⟨Q, hQsub, hQ, hzQ⟩ := mem_nhds_iff.1 hn
  let O := (U ∩ T ⁻¹' W) ∩ Q
  have hO : IsOpen O := (hT.continuousOn.isOpen_inter_preimage hU hW).inter hQ
  have hzO : z ∈ O := ⟨⟨hzU, by change T z ∈ W; rwa [hTz]⟩, hzQ⟩
  have heq : EqOn (G ∘ T) (chartMap I J f a (f x)) (c.target ∩ O) := by
    intro y hy
    have hyS := hs y hy.1 (hQsub hy.2.2).1
    have hTy : T y = t y := hTeq ⟨hyS, hy.2.1.1⟩
    have hinv : d.symm (t y) = c.symm y := d.left_inv (hQsub hy.2.2).1
    have hty : t y ∈ R := by
      refine ⟨d.map_source (hQsub hy.2.2).1, ?_⟩
      exact ⟨mem_univ _, hinv.symm ▸ (hQsub hy.2.2).2⟩
    have htw : t y ∈ W := hTy ▸ hy.2.1.2
    change G (T y) = e (f (c.symm y))
    rw [hTy, hGeq ⟨hty, htw⟩]
    exact congrArg (e ∘ f) hinv
  exact ⟨O, G ∘ T, hO, hzO, (hG.comp_inter hT).mono inter_subset_left,
    heq, heq ⟨hz, hzO⟩⟩


end Pullback


end

end GeoEleven.Forms
