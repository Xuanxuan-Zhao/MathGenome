import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.TangentAssociated
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.EquivariantBundles
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.Isotropy

open Bundle Function Set
open scoped ContDiff Manifold
open Specs.GeoEleven.EquivariantBundles Specs.GeoEleven.TangentAssociated

noncomputable section

set_option autoImplicit false

namespace GeoEleven

variable {B M : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace M] [ChartedSpace B M] [IsManifold 𝓘(ℝ, B) ∞ M]

local notation "BI" => 𝓘(ℝ, B)
local notation "T" => TangentBundle BI M
local notation "p" => tangentProj (B := B) (M := M)

private def fiberLinear (b : M) : Fiber p b ≃ₗ[ℝ] B :=
  { toEquiv := fiberCoordinates b
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

section Action

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [mG : IsManifold 𝓘(ℝ, E) ∞ G] [MulAction G M]

omit [IsManifold BI ∞ M] mG in
private theorem smoothSlice (hs : ContMDiffSMul 𝓘(ℝ, E) BI ∞ G M) (g : G) :
    ContMDiff BI BI ∞ (fun x : M => g • x) :=
  hs.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)

private abbrev liftedAction (hs : ContMDiffSMul 𝓘(ℝ, E) BI ∞ G M) : MulAction G T where
  smul g := tangentMap BI BI (fun x : M => g • x)
  one_smul x := by
    change tangentMap BI BI (fun y : M => (1 : G) • y) x = x
    rw [show (fun y : M => (1 : G) • y) = id from funext (one_smul G), tangentMap_id]
    rfl
  mul_smul g h x := by
    change tangentMap BI BI (fun y : M => (g * h) • y) x =
      tangentMap BI BI (fun y : M => g • y) (tangentMap BI BI (fun y : M => h • y) x)
    simp only [mul_smul]
    exact tangentMap_comp_at x ((smoothSlice hs g).mdifferentiable (by simp) (h • x.proj))
      ((smoothSlice hs h).mdifferentiable (by simp) x.proj)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] [T2Space G]
  [SecondCountableTopology G] [T2Space M] [SecondCountableTopology M] in
include mG in
private theorem smoothLiftedAction (hs : ContMDiffSMul 𝓘(ℝ, E) BI ∞ G M) :
    let := liftedAction (B := B) (M := M) (G := G) hs
    ContMDiffSMul 𝓘(ℝ, E) (BI).tangent ∞ G T := by
  let := liftedAction (B := B) (M := M) (G := G) hs
  exact ⟨GeoEleven.contMDiff_tangentMapFamily hs.contMDiff_smul⟩

omit [IsManifold BI ∞ M] mG in
private theorem liftedAction_linear (hs : ContMDiffSMul 𝓘(ℝ, E) BI ∞ G M) (g : G) :
    let := liftedAction (B := B) (M := M) (G := G) hs
    LinearEquivOver (𝕜 := ℝ) p p (g • ·) (g • ·) := by
  dsimp only
  let := liftedAction (B := B) (M := M) (G := G) hs
  intro b
  let d : B →ₗ[ℝ] B := (mfderiv BI BI (fun x : M => g • x) b).toLinearMap
  have app (x : Fiber p b) : ((fiberLinear (g • b)).symm (d (fiberLinear b x))).val =
      g • x.val := by
    rcases x with ⟨⟨b', v⟩, rfl⟩
    rfl
  let L := (fiberLinear (g • b)).symm.toLinearMap.comp (d.comp (fiberLinear b).toLinearMap)
  have hL (x : Fiber p b) : (L x).val = g • x.val := app x
  refine ⟨LinearEquiv.ofBijective L ⟨?_, ?_⟩, hL⟩
  · intro x y hxy
    apply Subtype.ext
    have h := congrArg (fun z : Fiber p (g • b) => g⁻¹ • z.val) hxy
    simpa only [hL, inv_smul_smul] using h
  · intro y
    have hy : p (g⁻¹ • y.val) = b := by
      change g⁻¹ • p y.val = b
      rw [y.property, inv_smul_smul]
    refine ⟨⟨g⁻¹ • y.val, hy⟩, Subtype.ext ?_⟩
    rw [hL]
    exact smul_inv_smul g y.val

end Action

section Charts

open Specs.GeoEleven.BundleCharts
open TopologicalSpace (Opens)
open scoped Bundle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]

local instance : ChartedSpace (B × B) T :=
  inferInstanceAs (ChartedSpace (ModelProd B B) T)

private abbrev tangentTriv (b : M) := trivializationAt B (TangentSpace BI) b

private def tangentChart (b : M) (e : B ≃ₗ[ℝ] V) :
    BundleChart (EB := B) (EP := B × B) (EF := V) p V where
  baseSet := ⟨(tangentTriv b).baseSet, (tangentTriv b).open_baseSet⟩
  chart := (tangentTriv b).toOpenPartialHomeomorph.transHomeomorph
    ((Homeomorph.refl M).prodCongr e.toContinuousLinearEquiv.toHomeomorph)
  source_eq := (tangentTriv b).source_eq
  target_eq := by
    change (fun x : M × V => (x.1, e.symm x.2)) ⁻¹' (tangentTriv b).target = _
    rw [(tangentTriv b).target_eq]
    rfl
  over_base x hx := (tangentTriv b).coe_fst hx
  smooth_toFun := by
    rw [modelWithCornersSelf_prod]
    have he : ContMDiff BI 𝓘(ℝ, V) ∞ (e : B → V) :=
      e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff
    exact (contMDiff_fst.prodMk (he.comp contMDiff_snd)).comp_contMDiffOn
      (tangentTriv b).contMDiffOn
  smooth_invFun := by
    rw [modelWithCornersSelf_prod]
    have he : ContMDiff 𝓘(ℝ, V) BI ∞ (e.symm : V → B) :=
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff
    exact (tangentTriv b).contMDiffOn_symm.comp
      (contMDiff_fst.prodMk (he.comp contMDiff_snd)).contMDiffOn
      (fun _ hx => hx)

private theorem tangentChart_coords (b : M) (e : B ≃ₗ[ℝ] V) (x : M)
    (hx : x ∈ (tangentChart b e).baseSet) :
    ∃ L : Fiber p x ≃ₗ[ℝ] V, ∀ w : Fiber p x, ((tangentChart b e).chart w.val).2 = L w := by
  have hx' : x ∈ (tangentTriv b).baseSet := hx
  let L : B ≃ₗ[ℝ] B := (tangentTriv b).linearEquivAt ℝ x hx'
  refine ⟨((fiberLinear x).trans L).trans e, ?_⟩
  rintro ⟨⟨x', v⟩, rfl⟩
  rfl

end Charts

section Principal

open Specs.GeoEleven.BundleCharts

private theorem principalChangeModel
    {E K B C G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] (H : Subgroup G)
    [ChartedSpace K H] [ChartedSpace B (G ⧸ H)] [ChartedSpace C (G ⧸ H)]
    (hBC : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, C) ∞ (id : G ⧸ H → G ⧸ H))
    (hCB : ContMDiff 𝓘(ℝ, C) 𝓘(ℝ, B) ∞ (id : G ⧸ H → G ⧸ H))
    (hp : Principal (EG := E) (EH := K) (EB := B) H) :
    Principal (EG := E) (EH := K) (EB := C) H := by
  let := Specs.GeoEleven.CosetPrincipal.rightMulAction H
  refine ⟨hBC.comp hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, ?_⟩
  intro b
  obtain ⟨c, hc⟩ := hp.2.2.2.2 b
  have hprodBC : ContMDiff (𝓘(ℝ, B).prod 𝓘(ℝ, K)) (𝓘(ℝ, C).prod 𝓘(ℝ, K))
      ∞ (id : (G ⧸ H) × H → (G ⧸ H) × H) := hBC.prodMap contMDiff_id
  have hprodCB : ContMDiff (𝓘(ℝ, C).prod 𝓘(ℝ, K)) (𝓘(ℝ, B).prod 𝓘(ℝ, K))
      ∞ (id : (G ⧸ H) × H → (G ⧸ H) × H) := hCB.prodMap contMDiff_id
  exact ⟨{ baseSet := c.baseSet
           chart := c.chart
           source_eq := c.source_eq
           target_eq := c.target_eq
           over_base := c.over_base
           smooth_toFun := hprodBC.comp_contMDiffOn c.smooth_toFun
           smooth_invFun := c.smooth_invFun.comp hprodCB.contMDiffOn (fun _ h => h)
           equivariant := c.equivariant }, hc⟩

end Principal

/-- The tangent bundle of a smooth homogeneous quotient is the associated
bundle of the quotient adjoint representation. -/
theorem tangentAssociated : tangentAssociatedType := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ H hH
  obtain ⟨hT2, hSC, A, B, hA, _, c, m, _, hsub, hs, _, _, e, ρ, he, hρ, hinter⟩ :=
    exists_cosetIsotropy (E := E) H hH
  let := hT2
  let := hSC
  let := c
  let := m
  obtain ⟨_, _, K, C, cH, c', _, lH, hinc, m', hsub', hp', _, _, _, _⟩ :=
    cosetPrincipalBundle (E := E) H hH
  let := cH
  let := lH
  let := c'
  let := m'
  -- Carry the principal charts to the quotient atlas used for the isotropy calculation.
  obtain ⟨d, hd⟩ := cosetSmoothStructureUnique H c' c ⟨m', hsub'⟩ ⟨m, hsub⟩
  have hd' (x : G ⧸ H) : d.symm x = x := by
    apply d.injective
    exact (d.apply_symm_apply x).trans (hd x).symm
  have hp : Principal (EG := E) (EH := K) (EB := B) H :=
    principalChangeModel H (d.contMDiff.congr fun x => (hd x).symm)
      (d.symm.contMDiff.congr fun x => (hd' x).symm) hp'
  refine ⟨hT2, hSC, A, B, K, c, cH, m, lH, hA, hinc.1.1, hsub, ?_⟩
  let J := 𝓘(ℝ, B)
  let M := G ⧸ H
  let TB := TangentBundle J M
  let : ChartedSpace (B × B) TB :=
    inferInstanceAs (ChartedSpace (ModelProd B B) (TangentBundle 𝓘(ℝ, B) (G ⧸ H)))
  let : IsClosed (A : Set E) := A.closed_of_finiteDimensional
  let V := E ⧸ A
  let actT : MulAction G TB := liftedAction hs
  let tproj : TB → M := tangentProj
  let o : M := origin H
  let eB : V ≃ₗ[ℝ] B := e.trans (tangentSpaceCastModel (I := J) o).toLinearEquiv
  let ch (x : M) (a : B ≃ₗ[ℝ] V) :
      LinearChart (EB := B) (ET := B × B) (V := V) (𝕜 := ℝ) H tproj :=
    { toBundleChart := tangentChart x a
      coord := tangentChart_coords x a }
  have hbase (x : M) (a : B ≃ₗ[ℝ] V) : x ∈ (ch x a).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt B (TangentSpace J) x
  have hsT : ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, B × B) ∞ G TB := by
    rw [modelWithCornersSelf_prod]
    exact smoothLiftedAction hs
  have hpT : ContMDiff 𝓘(ℝ, B × B) J ∞ tproj := by
    rw [modelWithCornersSelf_prod]
    exact Bundle.contMDiff_proj (TangentSpace J)
  have bT : IsEquivariantBundle (EG := E) (EB := B) (ET := B × B) (V := V) (𝕜 := ℝ) H tproj :=
    ⟨inferInstance, inferInstance, hpT, fun x => ⟨ch x eB.symm, hbase x eB.symm⟩,
      hsT, fun _ _ => rfl, liftedAction_linear hs⟩
  refine ⟨actT, bT, fun _ _ => rfl, e, ρ, he, hρ, hinter, ?_⟩
  have ho : o ∈ (tangentTriv o).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt B (TangentSpace J) o
  -- Normalize the chart at the origin to use the inverse of the quotient differential.
  let L : B ≃ₗ[ℝ] B := (tangentTriv o).linearEquivAt ℝ o ho
  let a : B ≃ₗ[ℝ] V := L.symm.trans eB.symm
  let ec : Fiber tproj o ≃ₗ[ℝ] V := (fiberLinear o).trans eB.symm
  have hchart (w : Fiber tproj o) : ((ch o a).chart w.val).2 = ec w := by
    rcases w with ⟨⟨x, v⟩, hx⟩
    change x = o at hx
    subst x
    change eB.symm (L.symm (L v)) = eB.symm v
    exact congrArg eB.symm (L.symm_apply_apply (show B from v))
  obtain ⟨actV, hActV, hact, CQ, mQ, actQ, addQ, modQ, bQ, hleft, F, hF, hEq, hMk, _⟩ :=
    EquivariantBundles.reconstruct H tproj hp bT hinc.1.1 (ch o a) (hbase o a) ec hchart
  let := actV
  have hAt (v : V) : (ec.symm v).val = (⟨o, e v⟩ : TB) := rfl
  have hAct (h : H) (v : V) : h • v = ρ h v := by
    rw [hact, hAt]
    have hx : tproj ((h : G) • (⟨o, e v⟩ : TB)) = o := subgroup_fixed H h
    rw [hchart ⟨_, hx⟩]
    change eB.symm (mfderiv J J (fun y : M => (h : G) • y) o (e v)) = ρ h v
    rw [← hinter h v]
    exact eB.symm_apply_apply _
  refine ⟨actV, hActV, hAct, CQ, mQ, actQ, addQ, modQ, bQ, hleft, F, hF, hEq, ?_⟩
  intro g v
  exact (hMk g v).trans (congrArg (fun x : TB => g • x) (hAt v))

end GeoEleven
