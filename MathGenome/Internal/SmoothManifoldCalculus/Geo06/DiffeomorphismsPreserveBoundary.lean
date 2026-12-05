import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DiffeomorphismsPreserveBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.AmbientExtensionDerivatives
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntrinsicBoundary
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-! The derivatives of the inverse chart germs constrain the normal coordinate
at any proposed interior-to-boundary image. -/

namespace Geo06.DiffeomorphismsPreserveBoundary

open Set Filter
open scoped Topology ContDiff
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothAtlases (IsMixedAtlas)
open Specs.Geo06.ManifoldMaps
  (ChartContDiffAtValue ManifoldContDiffAtValue mixedManifoldContDiffAtValue)
open Specs.Geo06.IntrinsicBoundary
  (modelFaceValue mixedIntrinsicBoundaryValue mixedManifoldInteriorValue)
open Specs.Geo06.DiffeomorphismsPreserveBoundary

open private mem_modelFace_iff_not_mem_interior eventually_ambient_of_model
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntrinsicBoundary

private theorem uniqueDiffOn_model (n : ℕ) (a : ModelKind) :
    UniqueDiffOn ℝ (modelSet n a) := by
  have himage : (Subtype.val '' (univ : Set (ModelSpace n a))) = modelSet n a := by
    rw [image_univ, Subtype.range_val]
  rw [← himage]
  exact Geo06.AmbientExtensionDerivatives.uniqueDiffOn_modelDomain (n := n) (kind := a)
    isOpen_univ

/-- The identity on the relative target germ makes the derivative of the
forward ambient extension surjective, even when the target point is on a face. -/
private theorem interior_of_model_inverse {n m : ℕ} {a b : ModelKind}
    (x : ModelSpace n a) (y : ModelSpace m b)
    {F : Euclidean n → Euclidean m} {G : Euclidean m → Euclidean n}
    (hF : DifferentiableAt ℝ F x.val) (hG : DifferentiableAt ℝ G y.val)
    (hFx : F x.val = y.val) (hGy : G y.val = x.val)
    (hFG : (fun z : ModelSpace m b => F (G z.val)) =ᶠ[𝓝 y] Subtype.val)
    (hmap : ∀ᶠ z : ModelSpace n a in 𝓝 x, F z.val ∈ modelSet m b)
    (hx : x.val ∈ interior (modelSet n a)) :
    y.val ∈ interior (modelSet m b) := by
  have hidentity : (F ∘ G) =ᶠ[𝓝[modelSet m b] y.val] id := by
    rw [← map_nhds_subtype_val y]
    exact hFG
  have hF' : DifferentiableAt ℝ F (G y.val) := hGy.symm ▸ hF
  have hcomp := (hF'.hasFDerivAt.comp y.val hG.hasFDerivAt).hasFDerivWithinAt
    (s := modelSet m b)
  have hid := hcomp.congr_of_eventuallyEq hidentity.symm (by simp [hGy, hFx])
  have hlinear : (fderiv ℝ F x.val).comp (fderiv ℝ G y.val) =
      ContinuousLinearMap.id ℝ (Euclidean m) := by
    simpa only [hGy] using (uniqueDiffOn_model m b).eq y.property hid
      (hasFDerivWithinAt_id y.val (modelSet m b))
  have hsurj : Function.Surjective (fderiv ℝ F x.val) :=
    fun z => ⟨fderiv ℝ G y.val z, DFunLike.congr_fun hlinear z⟩
  have hmap' := eventually_ambient_of_model x hx (P := fun z => F z ∈ modelSet m b) hmap
  by_contra hy
  have hface := (mem_modelFace_iff_not_mem_interior y).mpr hy
  cases b with
  | euclidean => exact hface
  | halfSpace =>
    cases m with
    | zero => exact hface
    | succ m =>
      change y.val (Fin.last m) = 0 at hface
      have hmin : IsLocalMin (fun z => F z (Fin.last m)) x.val := by
        filter_upwards [hmap'] with z hz
        change F x.val (Fin.last m) ≤ F z (Fin.last m)
        rw [hFx, hface]
        exact hz
      let last : Euclidean (m + 1) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last m)
      have hzero := hmin.hasFDerivAt_eq_zero (last.hasFDerivAt.comp x.val hF.hasFDerivAt)
      obtain ⟨v, hv⟩ := hsurj (fun _ => 1)
      have hz := DFunLike.congr_fun hzero v
      change (fderiv ℝ F x.val v) (Fin.last m) = 0 at hz
      rw [hv] at hz
      exact one_ne_zero hz

private theorem chart_interior_forward {n m : ℕ} {a b : ModelKind}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {r : ℕ∞} (hr : 1 ≤ r) (e : M ≃ N) (p : M)
    (c : ModelChart n a M) (d : ModelChart m b N)
    (hc : p ∈ c.source) (hd : e p ∈ d.source)
    (he : ContinuousAt e.symm (e p))
    (hcd : ChartContDiffAtValue r c d e p) (hdc : ChartContDiffAtValue r d c e.symm (e p))
    (hp : (c p).val ∈ interior (modelSet n a)) :
    (d (e p)).val ∈ interior (modelSet m b) := by
  obtain ⟨U, hU, hpU, F, hF, heF⟩ := hcd
  obtain ⟨V, hV, hpV, G, hG, heG⟩ := hdc
  have hGy : G (d (e p)).val = (c p).val := by
    simpa only [e.symm_apply_apply] using heG.eq_of_nhds
  have hcTendsto : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
    simpa only [ContinuousAt, c.left_inv hc] using c.symm.continuousAt (c.map_source hc)
  have hdTendsto : Tendsto d.symm (𝓝 (d (e p))) (𝓝 (e p)) := by
    simpa only [ContinuousAt, d.left_inv hd] using d.symm.continuousAt (d.map_source hd)
  have heTendsto : Tendsto (e.symm ∘ d.symm) (𝓝 (d (e p))) (𝓝 p) := by
    simpa only [e.symm_apply_apply] using he.tendsto.comp hdTendsto
  have hFG : (fun z : ModelSpace m b => F (G z.val)) =ᶠ[𝓝 (d (e p))] Subtype.val := by
    filter_upwards [heG.comp_tendsto hdTendsto, heF.comp_tendsto heTendsto,
      d.open_target.mem_nhds (d.map_source hd)] with z hzG hzF hz
    change G (d (d.symm z)).val = (c (e.symm (d.symm z))).val at hzG
    change F (c (e.symm (d.symm z))).val = (d (e (e.symm (d.symm z)))).val at hzF
    rw [e.apply_symm_apply, d.right_inv hz] at hzF
    rw [d.right_inv hz] at hzG
    rw [hzG, hzF]
  have hmap : ∀ᶠ z : ModelSpace n a in 𝓝 (c p), F z.val ∈ modelSet m b := by
    filter_upwards [heF.comp_tendsto hcTendsto, c.open_target.mem_nhds (c.map_source hc)]
      with z hzF hz
    change F (c (c.symm z)).val = (d (e (c.symm z))).val at hzF
    rw [c.right_inv hz] at hzF
    rw [hzF]
    exact (d (e (c.symm z))).property
  have hr₁ : 1 ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  have hr' : (r : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le zero_lt_one hr₁).ne'
  exact interior_of_model_inverse (c p) (d (e p))
    ((hF.contDiffAt (hU.mem_nhds hpU)).differentiableAt hr')
    ((hG.contDiffAt (hV.mem_nhds hpV)).differentiableAt hr') heF.eq_of_nhds hGy hFG hmap hp

private theorem chart_interior_iff {n m : ℕ} {a b : ModelKind}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {r : ℕ∞} (hr : 1 ≤ r) (e : M ≃ N) (p : M)
    (c : ModelChart n a M) (d : ModelChart m b N)
    (hc : p ∈ c.source) (hd : e p ∈ d.source)
    (he : ContinuousAt e p) (hei : ContinuousAt e.symm (e p))
    (hcd : ChartContDiffAtValue r c d e p) (hdc : ChartContDiffAtValue r d c e.symm (e p)) :
    (d (e p)).val ∈ interior (modelSet m b) ↔ (c p).val ∈ interior (modelSet n a) := by
  refine ⟨?_, chart_interior_forward hr e p c d hc hd hei hcd hdc⟩
  have hc' : e.symm (e p) ∈ c.source := by simpa only [e.symm_apply_apply] using hc
  have he' : ContinuousAt e.symm.symm (e.symm (e p)) := by
    simpa only [Equiv.symm_symm, e.symm_apply_apply] using he
  have hcd' : ChartContDiffAtValue r c d e.symm.symm (e.symm (e p)) := by
    simpa only [Equiv.symm_symm, e.symm_apply_apply] using hcd
  simpa only [e.symm_apply_apply] using
    chart_interior_forward hr e.symm (e p) d c hd hc' he' hdc hcd'

private theorem mixed_chart_interior_iff {n m : ℕ} {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] {r : ℕ∞} (hr : 1 ≤ r)
    {A : Set (MixedModelChartValue n M)} {B : Set (MixedModelChartValue m N)}
    (e : M ≃ N) (p : M) (he : mixedManifoldContDiffAtValue r A B e p)
    (hei : mixedManifoldContDiffAtValue r B A e.symm (e p))
    {c : MixedModelChartValue n M} {d : MixedModelChartValue m N}
    (hc : c ∈ A) (hd : d ∈ B) (hpc : p ∈ c.2.source) (hpd : e p ∈ d.2.source) :
    (d.2 (e p)).val ∈ interior (modelSet m d.1) ↔
      (c.2 p).val ∈ interior (modelSet n c.1) :=
  chart_interior_iff hr e p c.2 d.2 hpc hpd he.1 hei.1 (he.2 c hc d hd hpc hpd)
    (hei.2 d hd c hc hpd (by simpa only [e.symm_apply_apply] using hpc))

private theorem mixed_boundary_and_interior {n m : ℕ} {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] {r : ℕ∞} (hr : 1 ≤ r)
    {A : Set (MixedModelChartValue n M)} {B : Set (MixedModelChartValue m N)}
    (hA : IsMixedAtlas A) (hB : IsMixedAtlas B)
    (e : M ≃ N) (p : M) (he : mixedManifoldContDiffAtValue r A B e p)
    (hei : mixedManifoldContDiffAtValue r B A e.symm (e p)) :
    (e p ∈ mixedIntrinsicBoundaryValue B ↔ p ∈ mixedIntrinsicBoundaryValue A) ∧
      (e p ∈ mixedManifoldInteriorValue B ↔ p ∈ mixedManifoldInteriorValue A) := by
  obtain ⟨c₀, hc₀, hpc₀⟩ := hA p
  obtain ⟨d₀, hd₀, hpd₀⟩ := hB (e p)
  have face_iff (c : MixedModelChartValue n M) (d : MixedModelChartValue m N)
      (hc : c ∈ A) (hd : d ∈ B) (hpc : p ∈ c.2.source) (hpd : e p ∈ d.2.source) :
      (d.2 (e p)).val ∈ modelFaceValue m d.1 ↔ (c.2 p).val ∈ modelFaceValue n c.1 := by
    rw [mem_modelFace_iff_not_mem_interior, mem_modelFace_iff_not_mem_interior]
    exact not_congr (mixed_chart_interior_iff hr e p he hei hc hd hpc hpd)
  constructor
  · constructor
    · rintro ⟨d, hd, hpd, hface⟩
      exact ⟨c₀, hc₀, hpc₀, (face_iff c₀ d hc₀ hd hpc₀ hpd).mp hface⟩
    · rintro ⟨c, hc, hpc, hface⟩
      exact ⟨d₀, hd₀, hpd₀, (face_iff c d₀ hc hd₀ hpc hpd₀).mpr hface⟩
  · constructor
    · rintro ⟨d, hd, hpd, hint⟩
      exact ⟨c₀, hc₀, hpc₀, (mixed_chart_interior_iff hr e p he hei hc₀ hd hpc₀ hpd).mp hint⟩
    · rintro ⟨c, hc, hpc, hint⟩
      exact ⟨d₀, hd₀, hpd₀, (mixed_chart_interior_iff hr e p he hei hc hd₀ hpc hpd₀).mpr hint⟩

theorem mixedDiffeomorph_boundary_iff.{u,v} :
    mixedDiffeomorph_boundary_iffType.{u,v} := by
  intro n m M N _ _ r hr A B hA hB e he hei p
  exact (mixed_boundary_and_interior hr hA.1 hB.1 e p (he p) (hei (e p))).1

theorem mixedDiffeomorph_interior_iff.{u,v} :
    mixedDiffeomorph_interior_iffType.{u,v} := by
  intro n m M N _ _ r hr A B hA hB e he hei p
  exact (mixed_boundary_and_interior hr hA.1 hB.1 e p (he p) (hei (e p))).2

private theorem taggedAtlas_covers {n : ℕ} {a : ModelKind} {M : Type*}
    [TopologicalSpace M] {A : Set (ModelChart n a M)}
    (hA : SmoothManifolds.AtlasData.IsAtlas A) :
    IsMixedAtlas ((fun c => (⟨a, c⟩ : MixedModelChartValue n M)) '' A) := by
  intro p
  obtain ⟨c, hc, hp⟩ := hA p
  exact ⟨⟨a, c⟩, mem_image_of_mem _ hc, hp⟩

private theorem taggedAtlas_contDiffAt {n m : ℕ} {a b : ModelKind}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {r : ℕ∞}
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)} {e : M → N} {p : M}
    (he : ManifoldContDiffAtValue r A B e p) :
    mixedManifoldContDiffAtValue r ((fun c => ⟨a, c⟩) '' A)
      ((fun d => ⟨b, d⟩) '' B) e p := by
  refine ⟨he.1, ?_⟩
  rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hpc hpd
  exact he.2 c hc d hd hpc hpd

theorem diffeomorph_boundary_iff.{u,v} : diffeomorph_boundary_iffType.{u,v} := by
  intro n m a b M N _ _ r hr A B hA hB e p
  exact (mixed_boundary_and_interior hr (taggedAtlas_covers hA.1) (taggedAtlas_covers hB.1)
    e.toEquiv p (taggedAtlas_contDiffAt (e.contDiff_toFun p))
    (taggedAtlas_contDiffAt (e.contDiff_invFun (e.toEquiv p)))).1

theorem diffeomorph_interior_iff.{u,v} : diffeomorph_interior_iffType.{u,v} := by
  intro n m a b M N _ _ r hr A B hA hB e p
  exact (mixed_boundary_and_interior hr (taggedAtlas_covers hA.1) (taggedAtlas_covers hB.1)
    e.toEquiv p (taggedAtlas_contDiffAt (e.contDiff_toFun p))
    (taggedAtlas_contDiffAt (e.contDiff_invFun (e.toEquiv p)))).2

end Geo06.DiffeomorphismsPreserveBoundary
