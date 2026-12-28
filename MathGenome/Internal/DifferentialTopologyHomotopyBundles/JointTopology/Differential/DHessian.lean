import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DHessian
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.Morse
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.FiniteRegularity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace JointTopology.Hessian
open SmoothManifolds FiniteRegularity MorseData Filter Topology Set
open scoped ContDiff
universe u
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {f : M → ℝ} {p : M} {c d : ModelChart n a M}
  {g h : Euclidean n → ℝ}

private lemma germ_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : Euclidean n → E} {A B : Euclidean n →L[ℝ] E}
    (hp : p ∈ c.source) (hu : HasFDerivAt u A (c p).val)
    (hv : HasFDerivAt v B (c p).val)
    (he : (fun q => u (c q).val) =ᶠ[𝓝 p] fun q => v (c q).val) : A = B := by
  obtain ⟨V, hsub, ho, hx⟩ := mem_nhds_iff.mp he
  let s := c.target ∩ c.symm ⁻¹' V
  have hs : IsOpen s := c.symm.isOpen_inter_preimage ho
  have hm : (c p).val ∈ Subtype.val '' s :=
    ⟨c p, ⟨c.map_source hp, show c.symm (c p) ∈ V by rwa [c.left_inv hp]⟩, rfl⟩
  have eq : EqOn u v (Subtype.val '' s) := by
    rintro _ ⟨x,hx',rfl⟩
    have H : u (c (c.symm x)).val = v (c (c.symm x)).val := hsub hx'.2
    rwa [c.right_inv hx'.1] at H
  exact (uniqueDiffOn_modelDomain hs).eq hm hu.hasFDerivWithinAt
    (hv.hasFDerivWithinAt.congr' eq hm)

private lemma smoothAt (hg : IsChartExtension S f p c g) :
    ContDiffAt ℝ ∞ g (c p).val := by
  obtain ⟨_,_,U,ho,hx,hs,_⟩ := hg
  exact hs.contDiffAt (ho.mem_nhds hx)

private lemma nearby (hg : IsChartExtension S f p c g) :
    ∀ᶠ q in 𝓝 p, IsChartExtension S f q c g := by
  obtain ⟨hc,hp,U,ho,hx,hs,he⟩ := hg
  have ht := continuous_subtype_val.continuousAt.comp (c.continuousAt hp)
  filter_upwards [c.open_source.mem_nhds hp, ht.preimage_mem_nhds (ho.mem_nhds hx),
    eventually_eventually_nhds.mpr he] with q hq hu heq
  exact ⟨hc,hq,U,ho,hu,hs,heq⟩

private lemma transport (hg : IsChartExtension S f p c g)
    (hh : IsCriticalChart S f p d h) :
    IsCriticalChart S f p c g ∧
    ∀ v w, chartHessian g (c p).val v w =
      chartHessian h (d p).val (chartDerivative c d id p v) (chartDerivative c d id p w) := by
  obtain ⟨U,ho,hx,F,hF,he⟩ := chartContDiffAt_of_compatible
    (S.smoothStructure.property.1.2 c hg.1 d hh.1.1) hg.2.1 hh.1.2.1
  have base : F (c p).val = (d p).val := he.eq_of_nhds
  have sf : ContDiffAt ℝ ∞ F (c p).val := hF.contDiffAt (ho.mem_nhds hx)
  have sh : ContDiffAt ℝ ∞ h (F (c p).val) := base.symm ▸ smoothAt hh.1
  have df := (sf.differentiableAt (by simp)).hasFDerivAt
  have jac : chartDerivative c d id p = fderiv ℝ F (c p).val :=
    coordinateDerivative_eq c _ p hg.2.1 _ ⟨F,df,he⟩
  have grad : (fun q => fderiv ℝ g (c q).val) =ᶠ[𝓝 p]
      fun q => (fderiv ℝ h (F (c q).val)).comp (fderiv ℝ F (c q).val) := by
    have ht := continuous_subtype_val.continuousAt.comp (c.continuousAt hg.2.1)
    filter_upwards [nearby hg, nearby hh.1, ht.preimage_mem_nhds (ho.mem_nhds hx),
      eventually_eventually_nhds.mpr he] with q hq hq' hu heq
    change (fun y => F (c y).val) =ᶠ[𝓝 q] (fun y => (d y).val) at heq
    have sq : ContDiffAt ℝ ∞ h (F (c q).val) := by
      rw [show F (c q).val = (d q).val from heq.eq_of_nhds]
      exact smoothAt hq'
    have dq := (hF.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)
    exact germ_unique hq.2.1 ((smoothAt hq).differentiableAt (by simp)).hasFDerivAt
      (((sq.differentiableAt (by simp)).hasFDerivAt).comp _ dq.hasFDerivAt)
      (hq.2.2.choose_spec.2.2.2.trans ((heq.fun_comp h).trans hq'.2.2.choose_spec.2.2.2).symm)
  constructor
  · refine ⟨hg, ?_⟩
    rw [grad.eq_of_nhds, base, hh.2]
    rfl
  · have D := (((sh.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp
        _ df).clm_comp ((sf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have eq := germ_unique hg.2.1
      (((smoothAt hg).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt D grad
    intro v w
    unfold chartHessian
    rw [eq, jac]
    simp [base, hh.2]

theorem symmetric : HessianContracts.symmetric.{u} := by
  rintro n a M _ S f p c g H ⟨hc,rfl⟩
  exact (smoothAt hc.1).isSymmSndFDerivAt (by simp)

theorem chartExists : HessianContracts.chartExists.{u} := by
  rintro n a M _ S f p ⟨d,h,hh⟩ c hc hp
  obtain ⟨U,ho,hx,F,hF,he⟩ := chartContDiffAt_of_compatible
    (S.smoothStructure.property.1.2 c hc d hh.1.1) hp hh.1.2.1
  obtain ⟨V,hv,hy,hs,eq⟩ := hh.1.2.2
  refine ⟨h ∘ F, (transport ?_ hh).1⟩
  refine ⟨hc,hp,U ∩ F ⁻¹' V,hF.continuousOn.isOpen_inter_preimage ho hv,⟨hx,?_⟩,
    hs.comp (hF.mono inter_subset_left) (fun _ ht => ht.2), (he.fun_comp h).trans eq⟩
  change F (c p).val ∈ V
  rwa [show F (c p).val = (d p).val from he.eq_of_nhds]

private lemma invariants {H K : Euclidean n →L[ℝ] Euclidean n →L[ℝ] ℝ}
    (e : Euclidean n ≃ₗ[ℝ] Euclidean n) (eq : ∀ v w, H v w = K (e v) (e w)) :
    negativeIndex H ≤ negativeIndex K ∧ (IsNonsingular K → IsNonsingular H) := by
  constructor
  · obtain ⟨V,hV,hneg⟩ := (Morse.negativeIndex_isGreatest H).1
    apply (Morse.negativeIndex_isGreatest K).2
    refine ⟨V.map e.toLinearMap, (e.finrank_map_eq V).trans hV, ?_⟩
    rintro _ ⟨v,hv,rfl⟩ hn
    rw [← show H v v = K (e.toLinearMap v) (e.toLinearMap v) from eq v v]
    exact hneg v hv (fun hz => hn (by rw [hz, map_zero]))
  · intro hk v hv
    apply e.injective
    rw [map_zero]
    apply hk
    intro w
    obtain ⟨u,rfl⟩ := e.surjective w
    rw [← eq, hv]

theorem change : HessianContracts.change.{u} := by
  intro n a M _ S f p c d g h hh hg
  obtain ⟨hc,eq⟩ := transport hg hh
  let T := transitionLinearEquiv ⊤ le_top _ S.smoothStructure.property.1 p
  have h₁ := invariants (T c d hg.1 hh.1.1 hg.2.1 hh.1.2.1)
    (H := chartHessian g (c p).val) (K := chartHessian h (d p).val) eq
  have h₂ := invariants (T d c hh.1.1 hg.1 hh.1.2.1 hg.2.1)
    (H := chartHessian h (d p).val) (K := chartHessian g (c p).val) (transport hh.1 hc).2
  exact ⟨hc,eq,le_antisymm h₁.1 h₂.1,h₂.2,h₁.2⟩

theorem intrinsic : HessianContracts.intrinsic.{u} := by
  rintro n a M _ S f p ⟨d,h,hh⟩
  obtain ⟨F⟩ := fiberModel_exists ⊤ le_top _ S.smoothStructure.property.1 p
  refine ⟨F, ?_⟩
  let := F.group
  let := F.module
  let E := F.coordinates d hh.1.1 hh.1.2.1
  let H := chartHessian h (d p).val
  refine ⟨LinearMap.mk₂ ℝ (fun v w : Tangent S p => H (E v) (E w))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp), ?_, ?_⟩
  · intro v w
    exact symmetric S f p d h H ⟨hh,rfl⟩ (E v) (E w)
  · rintro c g K ⟨hc,rfl⟩ v w
    let C := F.coordinates c hc.1.1 hc.1.2.1
    have tr : ∀ v, E v = chartDerivative c d id p (C v) :=
      fiber_coordinates_change ⊤ le_top _ p F c d hc.1.1 hh.1.1 hc.1.2.1 hh.1.2.1
    change H (E v) (E w) = chartHessian g (c p).val (C v) (C w)
    rw [tr, tr, (transport hc.1 hh).2]

/-- The lower bound for the linearization of the derivative map suffices
to isolate its zero in the ambient space, hence also on the model domain. -/
theorem isolated : HessianContracts.isolated.{u} := by
  rintro n a M _ S f p ⟨c,g,H,⟨hc,rfl⟩,hns⟩
  let L := (chartHessian g (c p).val).toLinearMap
  have hinj : Function.Injective L := by
    intro v w he
    apply sub_eq_zero.mp
    apply hns
    intro z
    have hz : L (v - w) = 0 := by rw [map_sub, he, sub_self]
    exact DFunLike.congr_fun hz z
  obtain ⟨K,_,hk⟩ := L.injective_iff_antilipschitz.mp hinj
  have D := (((smoothAt hc.1).fderiv_right (m := 1) (by simp)).differentiableAt
    (by simp)).hasFDerivAt
  have hne := eventually_nhdsWithin_iff.mp (D.eventually_ne (c := 0) ⟨K,hk⟩)
  have ht := continuous_subtype_val.continuousAt.comp (c.continuousAt hc.1.2.1)
  filter_upwards [nearby hc.1, ht.eventually hne] with q hq hn
  rintro ⟨d,h,hd⟩
  have hz := (transport hq hd).1.2
  apply c.injOn hq.2.1 hc.1.2.1
  apply Subtype.ext
  by_contra hdiff
  exact hn hdiff hz

end JointTopology.Hessian
