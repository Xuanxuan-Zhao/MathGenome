import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Forms
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.ExteriorDerivative

open Set Filter
open scoped ContDiff Manifold Topology

namespace GeoEleven.Forms

noncomputable section

variable {E F G H K L M N P V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace L]
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [ChartedSpace H M] [ChartedSpace K N] [ChartedSpace L P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {D : ModelWithCorners ℝ G L}
  [IsManifold I ∞ M] [IsManifold J ∞ N] [IsManifold D ∞ P] {q : ℕ}

/-- Pullback by the identity fixes every form. -/
theorem pullback_id (η : Form (M := M) I q V) :
    pullback I I (id : M → M) η = η := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  change η x (fun i => mfderiv I I id x (v i)) = η x v
  rw [mfderiv_id]
  rfl

/-- Pullback reverses composition by the manifold chain rule. -/
theorem pullback_comp {f : M → N} {g : N → P} (η : Form (M := P) D q V)
    (hf : MDifferentiable I J f) (hg : MDifferentiable J D g) :
    pullback I D (g ∘ f) η = pullback I J f (pullback J D g η) := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  change η (g (f x)) (fun i => mfderiv I D (g ∘ f) x (v i)) =
    η (g (f x)) (fun i => mfderiv J D g (f x) (mfderiv I J f x (v i)))
  rw [mfderiv_comp x (hg (f x)) (hf x)]
  rfl

private theorem extDerivWithin_inter {form : E → E [⋀^Fin q]→L[ℝ] V}
    {s U : Set E} {z : E} (hU : U ∈ 𝓝 z) :
    extDerivWithin form (s ∩ U) z = extDerivWithin form s z := by
  unfold extDerivWithin
  congr 1
  apply fderivWithin_congr_set
  filter_upwards [hU] with w hw
  simp [hw]

/-- Differentiate the coefficient pullback on the overlap of the two charts.
The overlap is relatively open in the source model range. -/
private theorem extDerivWithin_coefficients_pullback {f : M → N}
    {η : Form (M := N) J q V} {a : M} {b : N} {z : E}
    (hf : ContMDiff I J ∞ f) (hη : IsSmooth J η)
    (hz : z ∈ (extChartAt I a).target)
    (hb : f ((extChartAt I a).symm z) ∈ (extChartAt J b).source) :
    extDerivWithin (coefficients I (pullback I J f η) a) (extChartAt I a).target z =
      (extDerivWithin (coefficients J η b) (extChartAt J b).target (chartMap I J f a b z)).compContinuousLinearMap
          (fderivWithin ℝ (chartMap I J f a b) (extChartAt I a).target z) := by
  let c := extChartAt I a
  let d := extChartAt J b
  let g := chartMap I J f a b
  have hpre : (f ∘ c.symm) ⁻¹' d.source ∈ 𝓝 z :=
    (hf.continuous.continuousAt.comp (continuousAt_extChartAt_symm'' hz))
      ((isOpen_extChartAt_source b).mem_nhds hb)
  obtain ⟨U, hUsub, hU, hzU⟩ := mem_nhds_iff.1 hpre
  let S := c.target ∩ U
  have hzS : z ∈ S := ⟨hz, hzU⟩
  have hmaps : MapsTo g S d.target := fun _ hy => d.map_source (hUsub hy.2)
  have hdiff : UniqueDiffOn ℝ S := (uniqueDiffOn_extChartAt_target a).inter hU
  -- Intersecting with an ambient neighborhood preserves interior density at z.
  have hclosure : z ∈ closure (interior S) := by
    rw [show S = c.target ∩ U by rfl, interior_inter, hU.interior_eq]
    apply mem_closure_iff_nhds.2
    intro W hW
    obtain ⟨y, ⟨⟨hyU, hyW⟩, hyc⟩⟩ := mem_closure_iff_nhds.1
      (extChartAt_target_subset_closure_interior hz) (U ∩ W)
      (inter_mem (hU.mem_nhds hzU) hW)
    exact ⟨y, hyW, hyc, hyU⟩
  have ha' : c.symm z ∈ (chartAt H a).source := by
    rw [← extChartAt_source I]
    exact c.map_target hz
  have hb' : f (c.symm z) ∈ (chartAt K b).source := by
    rwa [← extChartAt_source J]
  have hg := ((contMDiffAt_iff_of_mem_source (I := I) (I' := J) ha' hb').1
    (hf (c.symm z))).2
  rw [c.right_inv hz] at hg
  have hgS : ContDiffWithinAt ℝ ∞ g S z := hg.mono
    (fun _ hy => extChartAt_target_subset_range a hy.1)
  have hform : DifferentiableWithinAt ℝ (coefficients J η b) d.target (g z) :=
    (smoothExtensionAt_contDiffWithinAt (hη b (g z) (hmaps hzS))).differentiableWithinAt
      (by simp)
  have hderiv (y : E) (hy : y ∈ U) :
      fderivWithin ℝ g S y = fderivWithin ℝ g c.target y := by
    apply fderivWithin_congr_set
    filter_upwards [hU.mem_nhds hy] with w hw
    simp [S, hw]
  have heq : EqOn (coefficients I (pullback I J f η) a)
      (fun y => (coefficients J η b (g y)).compContinuousLinearMap
        (fderivWithin ℝ g S y)) S := by
    intro y hy
    dsimp only
    rw [hderiv y hy.2]
    exact coefficients_pullback η hy.1 (hUsub hy.2) (hf.mdifferentiable (by simp) _)
  change extDerivWithin _ c.target z = (extDerivWithin _ d.target (g z)).compContinuousLinearMap _
  rw [← extDerivWithin_inter (hU.mem_nhds hzU), extDerivWithin_congr' heq hzS,
    extDerivWithin_pullback hform hgS (by simp) hdiff hclosure hzS hmaps, hderiv z hzU]

private theorem coefficients_exteriorDerivative_center (η : Form (M := M) I q V) (x : M) :
    coefficients I (exteriorDerivative I η) x (extChartAt I x x) =
      extDerivWithin (coefficients I η x) (extChartAt I x).target (extChartAt I x x) := by
  have hx := mem_extChartAt_source (I := I) x
  have hi := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := I) hx
  apply ContinuousAlternatingMap.ext
  intro v
  let c := extChartAt I x
  let A := extDerivWithin (coefficients I η x) c.target (c x)
  change (exteriorDerivative I η (c.symm (c x))) (fun i =>
    mfderivWithin 𝓘(ℝ, E) I c.symm (range I) (c x) (v i)) = A v
  rw [show c.symm (c x) = x from c.left_inv hx]
  change A (fun i => (mvfderiv I c x)
    (mfderivWithin 𝓘(ℝ, E) I c.symm (range I) (c x) (v i))) = A v
  congr 1
  funext i
  exact DFunLike.congr_fun hi (v i)

theorem coefficients_exteriorDerivative {η : Form (M := M) I q V}
    (a : M) (z : E) (hη : IsSmooth I η) (hz : z ∈ (extChartAt I a).target) :
    coefficients I (exteriorDerivative I η) a z =
      extDerivWithin (coefficients I η a) (extChartAt I a).target z := by
  let b := (extChartAt I a).symm z
  have hb : id ((extChartAt I a).symm z) ∈ (extChartAt I b).source :=
    mem_extChartAt_source b
  have h := extDerivWithin_coefficients_pullback (I := I) (J := I) (f := id)
    contMDiff_id hη hz hb
  rw [pullback_id] at h
  rw [← pullback_id (exteriorDerivative I η), coefficients_pullback _ hz hb mdifferentiableAt_id]
  rw [show chartMap I I id a b z = extChartAt I b b from rfl,
    coefficients_exteriorDerivative_center]
  exact h.symm

private theorem extDerivWithin_eq_extDeriv {form g : E → E [⋀^Fin q]→L[ℝ] V}
    {s : Set E} {z : E} (hz : z ∈ s) (hs : UniqueDiffWithinAt ℝ s z)
    (hg : DifferentiableAt ℝ g z) (heq : g =ᶠ[𝓝[s] z] form) :
    extDerivWithin form s z = extDeriv g z := by
  rw [← heq.extDerivWithin_eq_of_mem hz]
  unfold extDerivWithin extDeriv
  rw [hg.hasFDerivAt.hasFDerivWithinAt.fderivWithin hs]

theorem coefficients_exteriorDerivative_extension {η : Form (M := M) I q V}
    (a : M) (z : E) {g : E → E [⋀^Fin q]→L[ℝ] V}
    (hη : IsSmooth I η) (hz : z ∈ (extChartAt I a).target)
    (hg : DifferentiableAt ℝ g z)
    (heq : g =ᶠ[𝓝[(extChartAt I a).target] z] coefficients I η a) :
    coefficients I (exteriorDerivative I η) a z = extDeriv g z := by
  rw [coefficients_exteriorDerivative a z hη hz]
  exact extDerivWithin_eq_extDeriv hz (uniqueDiffOn_extChartAt_target a z hz) hg heq

theorem isSmooth_exteriorDerivative {η : Form (M := M) I q V}
    (hη : IsSmooth I η) : IsSmooth I (exteriorDerivative I η) := by
  intro a z hz
  obtain ⟨U, g, hU, hzU, hg, heq, _⟩ := hη a z hz
  have hgd : ContDiffOn ℝ ∞ (extDeriv g) U :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E V).contDiff.comp_contDiffOn
      (hg.fderiv_of_isOpen hU (by simp))
  have hagree : EqOn (extDeriv g) (coefficients I (exteriorDerivative I η) a)
      ((extChartAt I a).target ∩ U) := by
    intro y hy
    apply Eq.symm
    apply coefficients_exteriorDerivative_extension a y hη hy.1
      ((hg.contDiffAt (hU.mem_nhds hy.2)).differentiableAt (by simp))
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hy.2)] with w hw hwU
    exact heq ⟨hw, hwU⟩
  exact ⟨U, extDeriv g, hU, hzU, hgd, hagree, hagree ⟨hz, hzU⟩⟩

theorem exteriorDerivative_exteriorDerivative {η : Form (M := M) I q V}
    (hη : IsSmooth I η) : exteriorDerivative I (exteriorDerivative I η) = fun _ => 0 := by
  funext x
  let c := extChartAt I x
  have hx : c x ∈ c.target := mem_extChartAt_target x
  have heq : EqOn (coefficients I (exteriorDerivative I η) x)
      (extDerivWithin (coefficients I η x) c.target) c.target :=
    fun z hz => coefficients_exteriorDerivative x z hη hz
  have hsq := extDerivWithin_extDerivWithin_apply
    (smoothExtensionAt_contDiffWithinAt (hη x (c x) hx))
    (by simp) (uniqueDiffOn_extChartAt_target x)
    (extChartAt_target_subset_closure_interior hx) hx
  change (extDerivWithin (coefficients I (exteriorDerivative I η) x) c.target (c x)).compContinuousLinearMap (mvfderiv I c x) = 0
  rw [extDerivWithin_congr' heq hx, hsq]
  rfl

theorem exteriorDerivative_pullback {f : M → N} {η : Form (M := N) J q V}
    (hf : ContMDiff I J ∞ f) (hη : IsSmooth J η) :
    exteriorDerivative I (pullback I J f η) =
      pullback I J f (exteriorDerivative J η) := by
  funext x
  let c := extChartAt I x
  have hx : c x ∈ c.target := mem_extChartAt_target x
  have hb : f (c.symm (c x)) ∈ (extChartAt J (f x)).source := by
    rw [c.left_inv (mem_extChartAt_source x)]
    exact mem_extChartAt_source (f x)
  have h := extDerivWithin_coefficients_pullback hf hη hx hb
  have hpoint : chartMap I J f x (f x) (c x) = extChartAt J (f x) (f x) :=
    congrArg (extChartAt J (f x) ∘ f) (c.left_inv (mem_extChartAt_source x))
  have hc := coefficients_pullback (exteriorDerivative J η) hx hb
    (hf.mdifferentiable (by simp) _)
  rw [hpoint, coefficients_exteriorDerivative_center] at hc
  change (extDerivWithin (coefficients I (pullback I J f η) x) c.target (c x)).compContinuousLinearMap
    (mvfderiv I c x) = _
  rw [h, hpoint, ← hc]
  apply ContinuousAlternatingMap.ext
  intro v
  let β := pullback I J f (exteriorDerivative J η)
  change β (c.symm (c x)) (fun i =>
    mfderivWithin 𝓘(ℝ, E) I c.symm (range I) (c x) (mvfderiv I c x (v i))) = β x v
  rw [c.left_inv (mem_extChartAt_source x)]
  congr 1
  funext i
  exact DFunLike.congr_fun
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I)
      (mem_extChartAt_source x)) (v i)

end
end GeoEleven.Forms
