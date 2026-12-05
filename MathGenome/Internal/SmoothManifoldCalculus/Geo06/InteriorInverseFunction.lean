import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.InteriorInverseFunction
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiniteRegularityTangent
namespace Geo06.InteriorInverseFunction

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.FiniteRegularityData
open Specs.Geo06.InteriorInverseFunction
open Specs.Geo06.FiniteRegularityTangent (coordinateDifferential_specType)
open Specs.Geo06.ManifoldMaps (mixedManifoldContDiffAtValue)
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothAtlases (IsMixedContDiffAtlas)
open Set Filter
open scoped Topology ContDiff

universe u v

/-- The interior of a model embeds as an open subset of its ambient space. -/
private noncomputable def modelInteriorChart (n : ℕ) (a : ModelKind) :
    OpenPartialHomeomorph (ModelSpace n a) (Euclidean n) := by
  classical
  let zero : ModelSpace n a :=
    ⟨0, by cases a <;> cases n <;> simp [modelSet, halfSpaceSet]⟩
  let inv : Euclidean n → ModelSpace n a := fun x =>
    if hx : x ∈ modelSet n a then ⟨x, hx⟩ else zero
  have inv_val (x : Euclidean n) (hx : x ∈ interior (modelSet n a)) :
      (inv x).val = x := by simp [inv, interior_subset hx]
  exact {
    toFun := Subtype.val
    invFun := inv
    source := Subtype.val ⁻¹' interior (modelSet n a)
    target := interior (modelSet n a)
    map_source' := fun _ hx => hx
    map_target' := fun x hx => by change (inv x).val ∈ interior (modelSet n a); rwa [inv_val x hx]
    left_inv' := fun x hx => Subtype.ext (inv_val x.val hx)
    right_inv' := inv_val
    open_source := isOpen_interior.preimage continuous_subtype_val
    open_target := isOpen_interior
    continuousOn_toFun := continuous_subtype_val.continuousOn
    continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      (continuousOn_id.congr inv_val) }

private noncomputable def ambientChart {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] (e : ModelChart n a M) :
    OpenPartialHomeomorph M (Euclidean n) :=
  e.trans (modelInteriorChart n a)

/-- At an interior point the chart carries agreement of ambient extensions
on a manifold neighborhood to agreement on a Euclidean neighborhood. -/
private theorem coordinateDerivative_eq_at_interior {m n : ℕ} {a : ModelKind}
    {M : Type u} [TopologicalSpace M] (e : ModelChart m a M) (p : M)
    (hp : p ∈ (ambientChart e).source) (g : M → Euclidean n)
    (L : Euclidean m →L[ℝ] Euclidean n) (hL : HasCoordinateDerivative e g p L) :
    coordinateDerivative e g p = L := by
  classical
  have hex : ∃ K, HasCoordinateDerivative e g p K := ⟨L, hL⟩
  unfold coordinateDerivative
  rw [dite_eq_left hex]
  obtain ⟨F, hF, hFeq⟩ := Classical.choose_spec hex
  obtain ⟨G, hG, hGeq⟩ := hL
  let E := ambientChart e
  have hp' : E p ∈ E.target := E.map_source hp
  have hsymm : ContinuousAt E.symm (E p) := E.symm.continuousAt hp'
  have htendsto : Tendsto E.symm (𝓝 (E p)) (𝓝 p) := by
    simpa only [ContinuousAt, E.left_inv hp] using hsymm
  have hFG := (hFeq.trans hGeq.symm).comp_tendsto htendsto
  have hagree : F =ᶠ[𝓝 (E p)] G := by
    filter_upwards [hFG, E.open_target.mem_nhds hp'] with x hx hx'
    change F (E (E.symm x)) = G (E (E.symm x)) at hx
    simpa only [E.right_inv hx'] using hx
  rw [← hF.fderiv, ← hG.fderiv]
  exact hagree.fderiv_eq

/-- Apply the Euclidean inverse theorem and restrict the inverse to points
whose preimages belong to the open regularity domain with invertible derivative. -/
private theorem euclidean_inverse {m n : ℕ} (r : ℕ∞) (hr : 1 ≤ r)
    (f : Euclidean m → Euclidean n) (U : Set (Euclidean m)) (hU : IsOpen U)
    (hf : ContDiffOn ℝ r f U) (x : Euclidean m) (hx : x ∈ U)
    (L : Euclidean m →L[ℝ] Euclidean n) (hL : HasFDerivAt f L x)
    (hbij : Function.Bijective L) :
    ∃ j : OpenPartialHomeomorph (Euclidean m) (Euclidean n),
      x ∈ j.source ∧ (j : Euclidean m → Euclidean n) = f ∧
      ContDiffOn ℝ r j.symm j.target := by
  let E : Euclidean m ≃L[ℝ] Euclidean n :=
    (LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv
  have hE : (E : Euclidean m →L[ℝ] Euclidean n) = L := by ext y i; rfl
  have hr0 : (r : ℕ∞ω) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr))
  have hfx := hf.contDiffAt (hU.mem_nhds hx)
  have hd : HasFDerivAt f (E : Euclidean m →L[ℝ] Euclidean n) x := hE ▸ hL
  let j₀ := hfx.toOpenPartialHomeomorph f hd hr0
  let W := U ∩ (fderiv ℝ f) ⁻¹' range
    (fun e : Euclidean m ≃L[ℝ] Euclidean n => (e : Euclidean m →L[ℝ] Euclidean n))
  have hW : IsOpen W :=
    (hf.continuousOn_fderiv_of_isOpen hU (by exact_mod_cast hr)).isOpen_inter_preimage
      hU ContinuousLinearEquiv.isOpen
  have hxW : x ∈ W := ⟨hx, E, by simpa only [hE] using hL.fderiv.symm⟩
  let j := j₀.restrOpen W hW
  refine ⟨j, ⟨hfx.mem_toOpenPartialHomeomorph_source hd hr0, hxW⟩, rfl, ?_⟩
  intro y hy
  have hsy := j.map_target hy
  obtain ⟨D, hD⟩ := hsy.2.2
  have hdf : HasFDerivAt f (D : Euclidean m →L[ℝ] Euclidean n) (j.symm y) := by
    change (D : Euclidean m →L[ℝ] Euclidean n) = _ at hD
    rw [hD]
    exact ((hf.contDiffAt (hU.mem_nhds hsy.2.1)).differentiableAt hr0).hasFDerivAt
  exact (j.contDiffAt_symm hy hdf
    (hf.contDiffAt (hU.mem_nhds hsy.2.1))).contDiffWithinAt

theorem mixed_interior_inverse_conditional : mixed_interior_inverseType.{u,v} := by
  intro m n M N _ _ r hr A B hA hB f hf p e d he hd hp hfp hpei hfpei hbij
  let E := ambientChart e.2
  let D := ambientChart d.2
  have hpE : p ∈ E.source := ⟨hp, hpei⟩
  have hfpD : f p ∈ D.source := ⟨hfp, hfpei⟩
  obtain ⟨U, hU, hepU, g, hg, heq⟩ := (hf p).2 e he d hd hp hfp
  have hr0 : (r : ℕ∞ω) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr))
  have hdg := ((hg.contDiffAt (hU.mem_nhds hepU)).differentiableAt hr0).hasFDerivAt
  have hderiv : chartDerivative e.2 d.2 f p = fderiv ℝ g (e.2 p).val :=
    coordinateDerivative_eq_at_interior e.2 p hpE _ _ ⟨g, hdg, heq⟩
  have hgBij : Function.Bijective (fderiv ℝ g (e.2 p).val) := hderiv ▸ hbij
  obtain ⟨j, hpj, hj, hji⟩ := euclidean_inverse r hr g U hU hg (e.2 p).val hepU
    (fderiv ℝ g (e.2 p).val) hdg hgBij
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp
    (heq.and ((hf p).1.preimage_mem_nhds (D.open_source.mem_nhds hfpD)))
  let h₀ := (E.trans j).trans D.symm
  let h := h₀.restrOpen V hV
  have hjp : j (E p) = D (f p) := by
    change j (e.2 p).val = (d.2 (f p)).val
    rw [hj]
    exact heq.eq_of_nhds
  have hph₀ : p ∈ h₀.source := by
    refine ⟨⟨hpE, hpj⟩, ?_⟩
    change j (E p) ∈ D.target
    rw [hjp]
    exact D.map_source hfpD
  have hpH : p ∈ h.source := ⟨hph₀, hpV⟩
  have hforward : EqOn h f h.source := by
    intro x hx
    have hxV := hVsub hx.2
    change D.symm (j (E x)) = f x
    have hgx : j (E x) = D (f x) := by
      change j (e.2 x).val = (d.2 (f x)).val
      rw [hj]
      exact hxV.1
    rw [hgx, D.left_inv hxV.2]
  have htarget_chart (y : N) (hy : y ∈ h.target) : y ∈ D.source := hy.1.1
  have hsource_chart (x : M) (hx : x ∈ h.source) : x ∈ E.source := hx.1.1.1
  have hinv_coords (y : N) (hy : y ∈ h.target) :
      (e.2 (h.symm y)).val = j.symm (d.2 y).val := by
    have hyE : j.symm (D y) ∈ E.target := hy.1.2.2
    change E (E.symm (j.symm (D y))) = j.symm (D y)
    exact E.right_inv hyE
  refine ⟨h, hpH, hforward hpH ▸ h.map_source hpH, ?_, ?_, hforward, (fun x _ => hf x), ?_⟩
  · intro x hx
    exact ⟨e, he, (hsource_chart x hx).1, (hsource_chart x hx).2⟩
  · intro y hy
    exact ⟨d, hd, (htarget_chart y hy).1, (htarget_chart y hy).2⟩
  · apply (Geo06.ManifoldMaps.mixedManifoldContDiffOn_iff_localChartTest
      r B A hB hA h.symm h.target h.open_target h.continuousOn_symm).mpr
    intro y hy
    refine ⟨d, hd, e, he, h.target, h.open_target, hy,
      (fun z hz => (htarget_chart z hz).1),
      (fun z hz => (hsource_chart (h.symm z) (h.map_target hz)).1), ?_⟩
    intro z hz
    refine ⟨j.target, j.open_target, hz.1.2.1, j.symm, hji, ?_⟩
    filter_upwards [h.open_target.mem_nhds hz] with w hw
    exact (hinv_coords w hw).symm

private theorem uniform_isMixedContDiffAtlas {n : ℕ} {a : ModelKind}
    {M : Type u} [TopologicalSpace M] {r : ℕ∞} {A : Set (ModelChart n a M)}
    (hA : IsContDiffAtlas r A) :
    IsMixedContDiffAtlas r ((fun e => (⟨a, e⟩ : MixedModelChartValue n M)) '' A) := by
  refine ⟨?_, ?_⟩
  · intro p
    obtain ⟨e, he, hp⟩ := hA.1 p
    exact ⟨⟨a, e⟩, ⟨e, he, rfl⟩, hp⟩
  · rintro _ ⟨e, he, rfl⟩ _ ⟨d, hd, rfl⟩
    have h := hA.2 e he d hd
    exact ⟨(Geo06.SmoothAtlases.contDiffOnModel_iff_modelMapContDiffOn r _ _).mp h.1,
      (Geo06.SmoothAtlases.contDiffOnModel_iff_modelMapContDiffOn r _ _).mp h.2⟩

private theorem uniform_contDiffAt_iff {m n : ℕ} {a b : ModelKind}
    {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {r : ℕ∞} {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)}
    {f : M → N} {x : M} :
    ManifoldContDiffAt r A B f x ↔
      mixedManifoldContDiffAtValue r
        ((fun e => (⟨a, e⟩ : MixedModelChartValue m M)) '' A)
        ((fun d => (⟨b, d⟩ : MixedModelChartValue n N)) '' B) f x := by
  constructor
  · rintro ⟨hf, hc⟩
    refine ⟨hf, ?_⟩
    rintro _ ⟨e, he, rfl⟩ _ ⟨d, hd, rfl⟩
    exact hc e he d hd
  · rintro ⟨hf, hc⟩
    exact ⟨hf, fun e he d hd => hc ⟨a, e⟩ ⟨e, he, rfl⟩ ⟨b, d⟩ ⟨d, hd, rfl⟩⟩

private theorem contDiffAtlas_one {n : ℕ} {a : ModelKind}
    {M : Type u} [TopologicalSpace M] {r : ℕ∞} {A : Set (ModelChart n a M)}
    (hr : 1 ≤ r) (hA : IsContDiffAtlas r A) : IsContDiffAtlas 1 A := by
  refine ⟨hA.1, fun e he d hd => ?_⟩
  have h := hA.2 e he d hd
  have lower {g : ModelSpace n a → ModelSpace n a} {s : Set (ModelSpace n a)}
      (hg : ContDiffOnModel r g s) : ContDiffOnModel 1 g s := by
    intro x hx
    obtain ⟨U, hU, hxU, F, hF, heq⟩ := hg x hx
    exact ⟨U, hU, hxU, F, hF.of_le (by exact_mod_cast hr), heq⟩
  exact ⟨lower h.1, lower h.2⟩

private theorem manifoldContDiffAt_one {m n : ℕ} {a b : ModelKind}
    {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {r : ℕ∞} {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)}
    {f : M → N} {x : M}
    (hr : 1 ≤ r) (hf : ManifoldContDiffAt r A B f x) :
    ManifoldContDiffAt 1 A B f x := by
  refine ⟨hf.1, fun e he d hd hx hfx => ?_⟩
  obtain ⟨U, hU, hxU, F, hF, heq⟩ := hf.2 e he d hd hx hfx
  exact ⟨U, hU, hxU, F, hF.of_le (by exact_mod_cast hr), heq⟩

theorem interior_inverse_conditional
    (differential_spec : coordinateDifferential_specType.{u,v}) :
    interior_inverseType.{u,v} := by
  intro m n a b M N _ _ r hr A B hA hB A' B' f hf p hpi hfpi S T
  let := S.group; let := S.module; let := T.group; let := T.module
  intro hbij
  obtain ⟨_, ⟨e, he, rfl⟩, hp, hpei⟩ := hpi
  obtain ⟨_, ⟨d, hd, rfl⟩, hfp, hfpei⟩ := hfpi
  have hL := (differential_spec (contDiffAtlas_one hr hA) (contDiffAtlas_one hr hB)
    f p (manifoldContDiffAt_one hr (hf p)) S T).1
  have hcomp := (T.coordinates d hd hfp).bijective.comp
    (hbij.comp (S.coordinates e he hp).symm.bijective)
  have hchart : Function.Bijective (chartDerivative e d f p) := by
    convert hcomp using 1
    ext v
    simp only [Function.comp_apply]
    rw [hL e d he hd hp hfp, LinearEquiv.apply_symm_apply]
  obtain ⟨h, hps, hfpt, hs, ht, hEq, hF, hInv⟩ :=
    mixed_interior_inverse_conditional r hr
      (uniform_isMixedContDiffAtlas hA) (uniform_isMixedContDiffAtlas hB)
      f (fun x => uniform_contDiffAt_iff.mp (hf x))
      p ⟨a, e⟩ ⟨b, d⟩ ⟨e, he, rfl⟩ ⟨d, hd, rfl⟩ hp hfp hpei hfpei hchart
  exact ⟨h, hps, hfpt, hs, ht, hEq,
    (fun x hx => uniform_contDiffAt_iff.mpr (hF x hx)),
    (fun y hy => uniform_contDiffAt_iff.mpr (hInv y hy))⟩

end Geo06.InteriorInverseFunction

universe v8_closure_d972c75b5d459727_u0 v8_closure_d972c75b5d459727_u1
theorem _root_.«Geo06».«InteriorInverseFunction».«interior_inverse» : _root_.«Specs».«Geo06».«InteriorInverseFunction».«interior_inverseType».{v8_closure_d972c75b5d459727_u0, v8_closure_d972c75b5d459727_u1} :=
  @_root_.«Geo06».«InteriorInverseFunction».«interior_inverse_conditional».{v8_closure_d972c75b5d459727_u0, v8_closure_d972c75b5d459727_u1} (@_root_.«Geo06».«FiniteRegularityTangent».«coordinateDifferential_spec».{v8_closure_d972c75b5d459727_u0, v8_closure_d972c75b5d459727_u1})
theorem _root_.«Geo06».«InteriorInverseFunction».«mixed_interior_inverse» : _root_.«Specs».«Geo06».«InteriorInverseFunction».«mixed_interior_inverseType».{v8_closure_d972c75b5d459727_u0, v8_closure_d972c75b5d459727_u1} :=
  @_root_.«Geo06».«InteriorInverseFunction».«mixed_interior_inverse_conditional».{v8_closure_d972c75b5d459727_u0, v8_closure_d972c75b5d459727_u1}
