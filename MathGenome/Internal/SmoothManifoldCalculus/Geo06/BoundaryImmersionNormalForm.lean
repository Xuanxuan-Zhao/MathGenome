import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.BoundaryImmersionNormalForm
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.FiniteRegularity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Projection

namespace Geo06.BoundaryImmersionNormalForm

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.MapData SmoothManifolds.BoundaryData SmoothManifolds.FiniteRegularityData
open Specs.Geo06.BoundaryImmersionNormalForm
open Specs.Geo06.FiniteRegularityTangent (coordinateDifferential)
open Set Filter
open scoped Topology ContDiff

universe u v

private theorem extendLinearInjection {m n : ℕ}
    (L : Euclidean m →L[ℝ] Euclidean n) (hL : Function.Injective L) :
    m ≤ n ∧ ∃ E : (Euclidean m × Euclidean (n - m)) ≃L[ℝ] Euclidean n,
      ∀ x, E (x, 0) = L x := by
  have hmn : m ≤ n := by
    simpa [Euclidean] using LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) hL
  obtain ⟨Q, hQ⟩ := (LinearMap.range L.toLinearMap).exists_isCompl
  let A := LinearEquiv.ofInjective L.toLinearMap hL
  let B := (LinearMap.range L.toLinearMap).prodEquivOfIsCompl Q hQ
  have hdimE (k : ℕ) : Module.finrank ℝ (Euclidean k) = k := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hdim : Module.finrank ℝ Q = n - m := by
    have h := B.finrank_eq
    change Module.finrank ℝ (↥(LinearMap.range L.toLinearMap) × ↥Q) =
      Module.finrank ℝ (Euclidean n) at h
    rw [Module.finrank_prod, ← A.finrank_eq, hdimE m, hdimE n] at h
    omega
  let C : Euclidean (n - m) ≃ₗ[ℝ] Q :=
    LinearEquiv.ofFinrankEq _ _ (by simpa [Euclidean] using hdim.symm)
  refine ⟨hmn, ((LinearEquiv.prodCongr A C).trans B).toContinuousLinearEquiv, ?_⟩
  intro x
  simp [A, B]

/-- A local inverse of the map obtained by adding the complementary variables
gives the ambient coordinates of the inclusion. -/
private theorem straightenEuclidean {m n : ℕ} (r : ℕ∞) (hr : 1 ≤ r)
    {g : Euclidean m → Euclidean n} {U : Set (Euclidean m)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ r g U) {x : Euclidean m} (hx : x ∈ U)
    {L : Euclidean m →L[ℝ] Euclidean n} (hd : HasFDerivAt g L x)
    (hi : Function.Injective L) :
    m ≤ n ∧ ∃ h : OpenPartialHomeomorph (Euclidean n) (Euclidean m × Euclidean (n - m)),
      ContDiffOn ℝ r h h.source ∧ ContDiffOn ℝ r h.symm h.target ∧
      ∃ O : Set (Euclidean m), IsOpen O ∧ x ∈ O ∧
        ∀ u ∈ O, g u ∈ h.source ∧ h (g u) = (u, 0) := by
  obtain ⟨hmn, E, hE⟩ := extendLinearInjection L hi
  let A : Euclidean (n - m) →L[ℝ] Euclidean n :=
    E.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)
  let P := ContinuousLinearMap.fst ℝ (Euclidean m) (Euclidean (n - m))
  let Q := ContinuousLinearMap.snd ℝ (Euclidean m) (Euclidean (n - m))
  let F : Euclidean m × Euclidean (n - m) → Euclidean n := fun z => g (P z) + A (Q z)
  let W := P ⁻¹' U
  let z : Euclidean m × Euclidean (n - m) := (x, 0)
  have hW : IsOpen W := hU.preimage P.continuous
  have hzW : z ∈ W := hx
  have hF : ContDiffOn ℝ r F W :=
    (hg.comp P.contDiff.contDiffOn (fun _ hy => hy)).add
      ((A.contDiff.comp Q.contDiff).contDiffOn)
  have hD : L.comp P + A.comp Q = E.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro y
    change L y.1 + E (0, y.2) = E y
    rw [← hE, ← map_add]
    simp
  have hdF : HasFDerivAt F E.toContinuousLinearMap z := by
    rw [← hD]
    exact (hd.comp z P.hasFDerivAt).add (A.hasFDerivAt.comp z Q.hasFDerivAt)
  have hr' : (1 : ℕ∞ω) ≤ r := by exact_mod_cast hr
  have hr0 : (r : ℕ∞ω) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide) hr')
  have hFz := hF.contDiffAt (hW.mem_nhds hzW)
  let j₀ := hFz.toOpenPartialHomeomorph F hdF hr0
  let W' := W ∩ (fderiv ℝ F) ⁻¹' range
    (fun D : (Euclidean m × Euclidean (n - m)) ≃L[ℝ] Euclidean n => D.toContinuousLinearMap)
  have hW' : IsOpen W' :=
    (hF.continuousOn_fderiv_of_isOpen hW hr').isOpen_inter_preimage hW
      ContinuousLinearEquiv.isOpen
  let j := j₀.restrOpen W' hW'
  have hzj : z ∈ j.source :=
    ⟨hFz.mem_toOpenPartialHomeomorph_source hdF hr0, hzW, E, hdF.fderiv.symm⟩
  have hforward : ContDiffOn ℝ r j j.source := hF.mono (fun _ hy => hy.2.1)
  have hinverse : ContDiffOn ℝ r j.symm j.target := by
    intro y hy
    have hy' := j.map_target hy
    obtain ⟨D, hD⟩ := hy'.2.2
    have hAt := hF.contDiffAt (hW.mem_nhds hy'.2.1)
    have hDeriv : HasFDerivAt j D.toContinuousLinearMap (j.symm y) := by
      change D.toContinuousLinearMap = fderiv ℝ F (j.symm y) at hD
      rw [hD]
      exact (hAt.differentiableAt hr0).hasFDerivAt
    exact (j.contDiffAt_symm hy hDeriv hAt).contDiffWithinAt
  let O := (fun u : Euclidean m => (u, (0 : Euclidean (n - m)))) ⁻¹' j.source
  have hO : IsOpen O := j.open_source.preimage (continuous_id.prodMk continuous_const)
  refine ⟨hmn, j.symm, hinverse, hforward, O, hO, hzj, ?_⟩
  intro u hu
  have hju : j (u, 0) = g u := by
    change g u + A 0 = g u
    simp
  rw [← hju]
  exact ⟨j.map_source hu, j.left_inv hu⟩

/-- The subtype inclusion becomes an ordinary Euclidean chart on the
ambient interior. The point supplies a default for the total Lean inverse. -/
private noncomputable def modelInteriorChart {n : ℕ} {b : ModelKind}
    (q : ModelSpace n b) : OpenPartialHomeomorph (ModelSpace n b) (Euclidean n) := by
  classical
  let inv : Euclidean n → ModelSpace n b :=
    fun y => if h : y ∈ modelSet n b then ⟨y, h⟩ else q
  have hinv : ∀ y ∈ interior (modelSet n b), (inv y).val = y := by
    intro y hy
    simp [inv, interior_subset hy]
  exact {
    toFun := Subtype.val
    invFun := inv
    source := Subtype.val ⁻¹' interior (modelSet n b)
    target := interior (modelSet n b)
    map_source' := fun _ hy => hy
    map_target' := fun y hy => by
      change (inv y).val ∈ interior (modelSet n b)
      rwa [hinv y hy]
    left_inv' := fun y hy => Subtype.ext (hinv y.val hy)
    right_inv' := hinv
    open_source := isOpen_interior.preimage continuous_subtype_val
    open_target := isOpen_interior
    continuousOn_toFun := continuous_subtype_val.continuousOn
    continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      (continuousOn_id.congr hinv) }

private theorem boundaryImmersionInCharts {m n : ℕ} {a b : ModelKind}
    {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    (r : ℕ∞) (hr : 1 ≤ r) {f : M → N} {p : M}
    {e : ModelChart m a M} {d : ModelChart n b N} (hp : p ∈ e.source)
    (hfp : f p ∈ d.source) (hface : (e p).val ∈ modelFace m a)
    (hfpi : (d (f p)).val ∈ interior (modelSet n b))
    (hf : ContinuousAt f p) (hgerm : ChartContDiffAt r e d f p)
    (hinj : Function.Injective (chartDerivative e d f p)) :
    HasBoundaryImmersionCoordinates r f p e d := by
  have ha : a = .halfSpace := by
    cases a with
    | halfSpace => rfl
    | euclidean => simp [modelFace] at hface
  have hm : 0 < m := by
    cases m with
    | zero => simp [ha, modelFace, halfSpaceFace] at hface
    | succ k => exact Nat.succ_pos k
  obtain ⟨U, hU, hpU, g, hg, heq⟩ := hgerm
  have hr0 : (r : ℕ∞ω) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr))
  have hgD := ((hg.contDiffAt (hU.mem_nhds hpU)).differentiableAt hr0).hasFDerivAt
  have hderiv : chartDerivative e d f p = fderiv ℝ g (e p).val :=
    SmoothManifolds.FiniteRegularity.coordinateDerivative_eq e _ p hp _ ⟨g, hgD, heq⟩
  rw [hderiv] at hinj
  obtain ⟨hmn, h, hh, hhs, O, hO, hpO, hform⟩ := straightenEuclidean r hr hU hg hpU hgD hinj
  let D := d.trans (modelInteriorChart (d (f p)))
  let c := D.trans h
  have hfpD : f p ∈ D.source := ⟨hfp, hfpi⟩
  have hfpc : f p ∈ c.source := by
    refine ⟨hfpD, ?_⟩
    change (d (f p)).val ∈ h.source
    rw [← heq.eq_of_nhds]
    exact (hform _ hpO).1
  have hecont : ContinuousAt (fun y => (e y).val) p :=
    continuous_subtype_val.continuousAt.comp (e.continuousAt hp)
  have hnear : ∀ᶠ y in 𝓝 p, y ∈ e.source ∧ f y ∈ c.source ∧
      (e y).val ∈ O ∧ g (e y).val = (d (f y)).val := by
    filter_upwards [e.open_source.mem_nhds hp,
      hf.preimage_mem_nhds (c.open_source.mem_nhds hfpc),
      hecont.preimage_mem_nhds (hO.mem_nhds hpO), heq] with y hy hfy hyO hgy
    exact ⟨hy, hfy, hyO, hgy⟩
  obtain ⟨V, hsub, hV, hpV⟩ := mem_nhds_iff.mp hnear
  refine ⟨hmn, hm, ha, c, hfpc, fun _ hy => hy.1, h, hh, hhs, ?_, ?_,
    V, hV, hpV, fun _ hx => (hsub hx).1, ?_⟩
  · intro y hy
    exact ⟨hy.2, rfl⟩
  · intro y hy
    change h.symm y = D (D.symm (h.symm y))
    exact (D.right_inv hy.2).symm
  · intro x hx
    obtain ⟨_, hfxc, hxO, hgx⟩ := hsub hx
    refine ⟨hfxc, ?_⟩
    change h (d (f x)).val = ((e x).val, 0)
    rw [← hgx]
    exact (hform _ hxO).2

theorem mixed_boundary_immersion_conditional : mixed_boundary_immersionType.{u,v} := by
  intro m n M N _ _ r hr A B _ _ f hf p e d he hd hp hfp hface hfpi hinj
  exact boundaryImmersionInCharts r hr hp hfp hface hfpi (hf p).1
    ((hf p).2 e he d hd hp hfp) hinj

set_option maxHeartbeats 500000 in
theorem boundary_immersion_conditional : boundary_immersionType.{u,v} := by
  intro m n a b M N _ _ r hr A B hA hB A' B' f hf p hbnd hint S T
  let := S.group
  let := S.module
  let := T.group
  let := T.module
  intro hinj
  obtain ⟨_, ⟨e, he, rfl⟩, hp, hface⟩ := hbnd
  obtain ⟨_, ⟨d, hd, rfl⟩, hfp, hfpi⟩ := hint
  obtain ⟨K, hK, _⟩ := SmoothManifolds.FiniteRegularity.coordinateDifferential_exists r hr A B hA hB f hf p S T
  have hcanon : K = coordinateDifferential hA.1 hB.1 f p S T := by
    let e₀ := (hA.1 p).choose
    let d₀ := (hB.1 (f p)).choose
    let he₀ := (hA.1 p).choose_spec.1
    let hd₀ := (hB.1 (f p)).choose_spec.1
    let hp₀ := (hA.1 p).choose_spec.2
    let hfp₀ := (hB.1 (f p)).choose_spec.2
    apply LinearMap.ext
    intro w
    apply (T.coordinates d₀ hd₀ hfp₀).injective
    exact (hK e₀ d₀ he₀ hd₀ hp₀ hfp₀ w).trans
      ((T.coordinates d₀ hd₀ hfp₀).apply_symm_apply _).symm
  rw [← hcanon] at hinj
  have hJac : Function.Injective (chartDerivative e d f p) := by
    intro x y hxy
    let E := S.coordinates e he hp
    let D := T.coordinates d hd hfp
    have hChart (z : Euclidean m) : D (K (E.symm z)) = chartDerivative e d f p z := by
      simpa only [E, E.apply_symm_apply] using hK e d he hd hp hfp (E.symm z)
    exact E.symm.injective (hinj (D.injective ((hChart x).trans (hxy.trans (hChart y).symm))))
  exact ⟨e, he, d, hd, hp, hfp, hface, hfpi,
    boundaryImmersionInCharts r hr hp hfp hface hfpi (hf p).1
      ((hf p).2 e he d hd hp hfp) hJac⟩

end Geo06.BoundaryImmersionNormalForm

universe v8_closure_b1fad99db20e5d1d_u0 v8_closure_b1fad99db20e5d1d_u1
theorem _root_.«Geo06».«BoundaryImmersionNormalForm».«boundary_immersion» : _root_.«Specs».«Geo06».«BoundaryImmersionNormalForm».«boundary_immersionType».{v8_closure_b1fad99db20e5d1d_u0, v8_closure_b1fad99db20e5d1d_u1} :=
  @_root_.«Geo06».«BoundaryImmersionNormalForm».«boundary_immersion_conditional».{v8_closure_b1fad99db20e5d1d_u0, v8_closure_b1fad99db20e5d1d_u1}
theorem _root_.«Geo06».«BoundaryImmersionNormalForm».«mixed_boundary_immersion» : _root_.«Specs».«Geo06».«BoundaryImmersionNormalForm».«mixed_boundary_immersionType».{v8_closure_b1fad99db20e5d1d_u0, v8_closure_b1fad99db20e5d1d_u1} :=
  @_root_.«Geo06».«BoundaryImmersionNormalForm».«mixed_boundary_immersion_conditional».{v8_closure_b1fad99db20e5d1d_u0, v8_closure_b1fad99db20e5d1d_u1}
