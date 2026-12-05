import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ControlledBoundaryEvolution
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.BoundaryVelocityCones
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentBundleStructure
import Mathlib.Analysis.Calculus.MeanValue
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.BoundaryTangentFlow
namespace Geo06.ControlledBoundaryEvolution

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.BoundaryData
  SmoothManifolds.MapData SmoothManifolds.PartitionData SmoothManifolds.ProductData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData SmoothManifolds.VectorFieldData
open SmoothManifolds.RegularDomainData (realChart)
open Specs.Geo06.ControlledBoundaryEvolution
open Specs.Geo06.BoundaryTangentFlow
open Specs.Geo06.MaximalSmoothFlow
open Specs.Geo06.MaximalIntegralCurves (IsIntegralCurveOnValue)
open Specs.Geo06.TangentDerivations (ChartGermExtension ChartChangeExtension)
open Set Filter
open scoped Topology

universe u

open private exists_firstNormalCoordinates product_boundary productMapProperty
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
open private atlasChart_compatible from MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDerivations

theorem evolution_product_exists_conditional : evolution_product_existsType.{u} := by
  intro n a M _ S
  let A : Set (ModelChart 1 .euclidean ℝ) := {realChart}
  have hA : IsContDiffAtlas (⊤ : ℕ∞) A := by
    refine ⟨fun s => ⟨realChart, mem_singleton _, mem_univ s⟩, ?_⟩
    intro e he d hd
    obtain rfl : e = realChart := mem_singleton_iff.mp he
    obtain rfl : d = realChart := mem_singleton_iff.mp hd
    constructor <;> intro x hx
    all_goals
      refine ⟨univ, isOpen_univ, mem_univ _, id, contDiffOn_id, ?_⟩
      intro y _ _
      change y.val = (realChart (realChart.symm y)).val
      rw [realChart.right_inv (mem_univ y)]
  let R : SmoothManifold 1 .euclidean ℝ :=
    ⟨⟨inferInstance, inferInstance, A, hA.1⟩,
      ⟨maximalExtension (⊤ : ℕ∞) A, SmoothManifolds.maximalExtension_isMaximal hA⟩⟩
  have hR : realChart ∈ R.smoothStructure.val :=
    SmoothManifolds.subset_maximalExtension hA (mem_singleton _)
  obtain ⟨C, hC⟩ := exists_firstNormalCoordinates n 1 a
  obtain ⟨P, _, hP⟩ := SmoothManifolds.exists_product_smoothManifold S R C
  exact ⟨⟨R, hR, C, hC, P, hP⟩⟩

private theorem complete_of_compact_segments {Q : Type u} [TopologicalSpace Q]
    (F : CurveFamily Q) (hopen : IsOpen (flowDomain F))
    (hzero : ∀ z, 0 ∈ (F.interval z).carrier)
    (hrestart : ∀ z s, s ∈ (F.interval z).carrier →
      (F.interval (F.curve z s)).carrier = {t | s + t ∈ (F.interval z).carrier})
    (hcompact : ∀ z (R : ℝ), ∃ K : Set Q, IsCompact K ∧
      ∀ s ∈ (F.interval z).carrier, |s| ≤ R → F.curve z s ∈ K) :
    flowDomain F = univ := by
  have uniform (K : Set Q) (hK : IsCompact K) :
      ∃ ε > (0 : ℝ), ∀ q ∈ K, ∀ s : ℝ, |s| < ε → s ∈ (F.interval q).carrier := by
    have h : flowDomain F ∈ (𝓝 (0 : ℝ)) ×ˢ (𝓝ˢ K) :=
      hK.mem_prod_nhdsSet_of_forall (l := 𝓝 (0 : ℝ)) fun q _ => by
        rw [← nhds_prod_eq]
        exact hopen.mem_nhds (show ((0 : ℝ), q) ∈ flowDomain F from hzero q)
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp h
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨ε, hε, fun q hq s hs => ?_⟩
    change (s, q) ∈ flowDomain F
    exact hUV ⟨hsub (by simpa [Real.dist_eq] using hs),
      mem_of_mem_nhds ((nhds_le_nhdsSet hq) hV)⟩
  have all (z : Q) : (F.interval z).carrier = univ := by
    let I := (F.interval z).carrier
    have hclosed : IsClosed I := by
      rw [← closure_subset_iff_isClosed]
      intro t ht
      obtain ⟨K, hK, hKseg⟩ := hcompact z (|t| + 1)
      obtain ⟨ε, hε, htime⟩ := uniform K hK
      obtain ⟨s, hs, hdist⟩ := Metric.mem_closure_iff.mp ht (min ε 1) (lt_min hε zero_lt_one)
      rw [Real.dist_eq, lt_min_iff] at hdist
      have hbound : |s| ≤ |t| + 1 := by
        have h := abs_add_le (s - t) t
        rw [sub_add_cancel, abs_sub_comm s t] at h
        linarith [hdist.2]
      have hlocal := htime (F.curve z s) (hKseg s hs hbound) (t - s) hdist.1
      rw [hrestart z s hs] at hlocal
      change s + (t - s) ∈ I at hlocal
      rwa [show s + (t - s) = t by ring] at hlocal
    exact (IsClopen.eq_univ ⟨hclosed, (F.interval z).isOpen⟩ ⟨0, hzero z⟩)
  ext z
  change z.1 ∈ (F.interval z.2).carrier ↔ z ∈ (univ : Set (ℝ × Q))
  rw [all]
  simp

private theorem abs_sub_le_of_derivatives {I : Set ℝ} (hI : Convex ℝ I)
    {f d : ℝ → ℝ} {C : ℝ}
    (hderiv : ∀ s ∈ I, HasDerivAt f (d s) s)
    (hd : ∀ s ∈ I, |d s| ≤ C) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    |f t - f s| ≤ C * |t - s| := by
  simpa only [Real.norm_eq_abs] using
    hI.norm_image_sub_le_of_norm_deriv_le (fun r hr => (hderiv r hr).differentiableAt)
      (fun r hr => by rw [(hderiv r hr).deriv, Real.norm_eq_abs]; exact hd r hr) hs ht

private theorem productChart_mem {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (P : EvolutionProduct S)
    (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val) :
    productChart P.coordinates e realChart ∈ P.manifold.smoothStructure.val := by
  rw [P.atlas_eq]
  apply SmoothManifolds.subset_maximalExtension
    (SmoothManifolds.productAtlas_isContDiffAtlas P.coordinates _ _ _
      S.smoothStructure.property.1 P.line.smoothStructure.property.1)
  exact ⟨e, he, realChart, P.standardLine, rfl⟩

private theorem mem_productChart {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (P : EvolutionProduct S)
    (e : ModelChart n a M) {z : M × ℝ} (hz : z.1 ∈ e.source) :
    z ∈ (productChart P.coordinates e realChart).source := by
  rw [SmoothManifolds.productChart_source]
  exact ⟨hz, mem_univ _⟩

private theorem projected_derivatives {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (P : EvolutionProduct S) (B : TangentBundleStructure S)
    {D : TangentBundleStructure P.manifold}
    {Y : (s : ℝ) → (p : M) → TangentSpace S p} {X : SmoothField D}
    (hlift : IsEvolutionLift P B D Y X)
    {γ : ℝ → M × ℝ} {I : Set ℝ} (hγ : IsIntegralCurveOnValue X I γ)
    (t : ℝ) (ht : t ∈ I) (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
    (hp : (γ t).1 ∈ e.source) :
    HasDerivAt (fun r => (e (γ r).1).val)
      (B.fiberCoordinates.equiv e he (γ t).1 hp (Y (γ t).2 (γ t).1)) t ∧
    HasDerivAt (fun r => (γ r).2) 1 t := by
  let E := productChart P.coordinates e realChart
  obtain ⟨_, hderiv⟩ := hγ.2 t ht E (productChart_mem P e he) (mem_productChart P e hp)
  rw [hlift (γ t) e he hp (productChart_mem P e he) (mem_productChart P e hp)] at hderiv
  have h := P.coordinates.linearEquiv.symm.hasFDerivAt.comp_hasDerivAt t hderiv
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
    Function.comp_def, E, SmoothManifolds.productChart_val] at h
  refine ⟨h.fst, ?_⟩
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  have htime := L.hasFDerivAt.comp_hasDerivAt t h.snd
  exact htime

private theorem scalar_derivative {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (B : TangentBundleStructure S)
    {γ : ℝ → M} {t : ℝ} (hγ : ContinuousAt γ t)
    (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val) (hp : γ t ∈ e.source)
    (v : TangentSpace S (γ t))
    (hderiv : HasDerivAt (fun r => (e (γ r)).val)
      (B.fiberCoordinates.equiv e he (γ t) hp v) t)
    {f : M → ℝ} (hf : ScalarContDiffAt (⊤ : ℕ∞) S.smoothStructure.val f (γ t)) :
    HasDerivAt (fun r => f (γ r)) (v.val (scalarGerm hf)) t := by
  have hc := atlasChart_compatible S (γ t) e he hp
  obtain ⟨G, hG⟩ := Geo06.TangentDerivations.exists_chartGermExtension S (γ t) e hc (scalarGerm hf)
  obtain ⟨xs, _, E, hxs, hEval, _, hAct⟩ :=
    Geo06.TangentDerivations.coordinate_tangent_model_of_compatible_chart S (γ t) e hc
  have hE := Geo06.TangentBundleStructure.chartCoordinates_unique
    (B.fiberCoordinates.isCoordinates e he (γ t) hp) ⟨xs, hxs, hEval⟩
  have hAct := hAct (E v) (scalarGerm hf) G hG
  rw [LinearEquiv.symm_apply_apply] at hAct
  obtain ⟨U, hU, hx, hGU⟩ := hG.1
  have hcomp := ((hGU.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt t hderiv
  rw [hE, ← hAct] at hcomp
  apply hcomp.congr_of_eventuallyEq
  have hgerm : (fun p => G (e p).val) =ᶠ[𝓝 (γ t)] f := Germ.coe_eq.mp hG.2
  exact (show (fun r => G (e (γ r)).val) =ᶠ[𝓝 t] (fun r => f (γ r)) from
    hγ.eventually hgerm).symm


section Lift

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} (P : EvolutionProduct S) (B : TangentBundleStructure S)

private theorem product_maps :
    Specs.Geo06.OpenSubmanifoldsAndProducts.ProductMapProperty.{u,0,u}
      S P.line P.manifold :=
  productMapProperty S P.line P.coordinates P.manifold P.atlas_eq

private theorem time_smooth :
    ScalarSmooth P.manifold.smoothStructure.val (Prod.snd : M × ℝ → ℝ) := by
  intro z
  have hh := (product_maps P).2.1 z
  exact ⟨continuousAt_pi.mpr (fun _ => hh.1),
    fun e he hz => hh.2 e he realChart P.standardLine hz (mem_univ _)⟩

private theorem fiber_evaluation {k : ℕ} {b : ModelKind} {Q : Type u} [TopologicalSpace Q]
    {T : SmoothManifold k b Q} (D : TangentBundleStructure T)
    (e : ModelChart k b Q) (he : e ∈ T.smoothStructure.val) (q : Q) (hq : q ∈ e.source)
    (w : TangentSpace T q) (g : SmoothGerm T q) (L : Euclidean k →L[ℝ] ℝ)
    (hL : Germ.ofFun (fun p => L (e p).val) = g.val) :
    w.val g = L (D.fiberCoordinates.equiv e he q hq w) := by
  obtain ⟨xs, _, E, hxs, hEval, _, hAct⟩ :=
    Geo06.TangentDerivations.coordinate_tangent_model_of_compatible_chart
      T q e (atlasChart_compatible T q e he hq)
  have hE := Geo06.TangentBundleStructure.chartCoordinates_unique
    ⟨xs, hxs, hEval⟩ (D.fiberCoordinates.isCoordinates e he q hq)
  have h := hAct (E w) g L ⟨⟨univ, isOpen_univ, mem_univ _, L.contDiff.contDiffOn⟩, hL⟩
  simpa only [LinearEquiv.symm_apply_apply, ContinuousLinearMap.fderiv, hE] using h

private theorem product_fiber_components (D : TangentBundleStructure P.manifold)
    (z : M × ℝ) (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val) (hz : z.1 ∈ e.source)
    (v : TangentSpace P.manifold z) :
    P.coordinates.linearEquiv.symm
        (D.fiberCoordinates.equiv (productChart P.coordinates e realChart)
          (productChart_mem P e he) z (mem_productChart P e hz) v) =
      (B.fiberCoordinates.equiv e he z.1 hz
        (Specs.Geo06.TangentDifferential.differentialValue P.manifold S Prod.fst
          (product_maps P).1 z v), fun _ => v.val (scalarGerm (time_smooth P z))) := by
  let c := productChart P.coordinates e realChart
  let J := D.fiberCoordinates.equiv c (productChart_mem P e he) z (mem_productChart P e hz)
  let E := B.fiberCoordinates.equiv e he z.1 hz
  let L := Specs.Geo06.TangentDifferential.differentialValue P.manifold S Prod.fst
    (product_maps P).1 z
  let C := P.coordinates.linearEquiv
  change C.symm (J v) = (E (L v), fun _ => v.val (scalarGerm (time_smooth P z)))
  apply Prod.ext
  · funext i
    obtain ⟨xs, hxs, hE⟩ := B.fiberCoordinates.isCoordinates e he z.1 hz
    obtain ⟨g, hg, hval⟩ := Geo06.TangentDifferential.differential_germ_formula
      P.manifold S Prod.fst (product_maps P).1 z (xs i) _ (hxs i).symm
    let A := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Euclidean n) (Euclidean 1)).comp C.symm.toContinuousLinearMap)
    have hAg : Germ.ofFun (fun p => A (c p).val) = g.val := by
      rw [← hg]
      congr 1
      funext q
      simp [A, c, C, SmoothManifolds.productChart_val]
    have hv := fiber_evaluation D c (productChart_mem P e he) z (mem_productChart P e hz) v g A hAg
    change (C.symm (J v)).1 i = E (L v) i
    rw [show E (L v) i = (L v).val (xs i) from hE (L v) i, hval v, hv]
    rfl
  · funext i
    let A := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) i).comp
      ((ContinuousLinearMap.snd ℝ (Euclidean n) (Euclidean 1)).comp C.symm.toContinuousLinearMap)
    have hAg : Germ.ofFun (fun p => A (c p).val) = (scalarGerm (time_smooth P z)).val := by
      change Germ.ofFun (fun p => A (c p).val) = Germ.ofFun Prod.snd
      congr 1
      funext q
      simp [A, c, C, SmoothManifolds.productChart_val, realChart]
    exact (fiber_evaluation D c (productChart_mem P e he) z (mem_productChart P e hz)
      v (scalarGerm (time_smooth P z)) A hAg).symm

private theorem exists_lift (D : TangentBundleStructure P.manifold)
    (Y : (s : ℝ) → (p : M) → TangentSpace S p) (hY : IsSmoothTimeField P B Y) :
    ∃ X : SmoothField D, IsEvolutionLift P B D Y X := by
  classical
  have exists_value (z : M × ℝ) : ∃ v : TangentSpace P.manifold z,
      Specs.Geo06.TangentDifferential.differentialValue P.manifold S Prod.fst
        (product_maps P).1 z v = Y z.2 z.1 ∧ v.val (scalarGerm (time_smooth P z)) = 1 := by
    obtain ⟨e, he, hz⟩ := S.smoothStructure.property.1.1 z.1
    let c := productChart P.coordinates e realChart
    let J := D.fiberCoordinates.equiv c (productChart_mem P e he) z (mem_productChart P e hz)
    let E := B.fiberCoordinates.equiv e he z.1 hz
    let v := J.symm (P.coordinates.linearEquiv (E (Y z.2 z.1), fun _ => 1))
    refine ⟨v, ?_⟩
    have h := product_fiber_components P B D z e he hz v
    change P.coordinates.linearEquiv.symm (J v) = _ at h
    rw [show J v = P.coordinates.linearEquiv (E (Y z.2 z.1), fun _ => 1) from
      J.apply_symm_apply _, ContinuousLinearEquiv.symm_apply_apply] at h
    exact ⟨E.injective (congrArg Prod.fst h).symm,
      (congrFun (congrArg Prod.snd h) (0 : Fin 1)).symm⟩
  choose V hV using exists_value
  have hcoord (z : M × ℝ) (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
      (hz : z.1 ∈ e.source) :
      D.fiberCoordinates.equiv (productChart P.coordinates e realChart)
        (productChart_mem P e he) z (mem_productChart P e hz) (V z) =
          P.coordinates.linearEquiv (B.fiberCoordinates.equiv e he z.1 hz (Y z.2 z.1), fun _ => 1) := by
    apply P.coordinates.linearEquiv.symm.injective
    rw [product_fiber_components P B D z e he hz, ContinuousLinearEquiv.symm_apply_apply,
      (hV z).1, (hV z).2]
  have hsmooth : letI := D.topology
      IsSmoothMap P.manifold D.manifold (fun z => ⟨z, V z⟩) := by
    let _ := D.topology
    intro z
    obtain ⟨e, he, hz⟩ := S.smoothStructure.property.1.1 z.1
    let c := productChart P.coordinates e realChart
    let w₀ : M × ℝ → Euclidean n :=
      fun q => Geo06.TangentBundleStructure.chartFiber B e he ⟨q.1, Y q.2 q.1⟩
    let w : M × ℝ → Euclidean (n + 1) := fun q => P.coordinates.linearEquiv (w₀ q, fun _ => 1)
    have h₀ := Geo06.TangentBundleStructure.chartFiber_smoothAt S B P.manifold
      (fun q => ⟨q.1, Y q.2 q.1⟩) z e he hz (hY z)
    have hw : ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) P.manifold.smoothStructure.val w z := by
      refine ⟨P.coordinates.linearEquiv.continuous.continuousAt.comp
        (h₀.1.prodMk continuousAt_const), ?_⟩
      intro d hd hzD
      obtain ⟨U, hU, hzU, G, hG, hrep⟩ := h₀.2 d hd hzD
      refine ⟨U, hU, hzU, fun x => P.coordinates.linearEquiv (G x, fun _ => 1),
        P.coordinates.linearEquiv.contDiff.comp_contDiffOn (hG.prodMk contDiffOn_const), ?_⟩
      filter_upwards [hrep] with q hq
      change P.coordinates.linearEquiv (G (d q).val, fun _ => 1) =
        P.coordinates.linearEquiv (w₀ q, fun _ => 1)
      rw [show G (d q).val = w₀ q from hq]
    apply Geo06.TangentBundleStructure.lift_smoothAt_of_coeff P.manifold D P.manifold
      (fun q => ⟨q, V q⟩) z c (productChart_mem P e he) (mem_productChart P e hz) w
      (Geo06.ManifoldMaps.manifoldContDiff_id _ _ P.manifold.smoothStructure.property.1 z) hw
    filter_upwards [continuous_fst.continuousAt.eventually_mem (e.open_source.mem_nhds hz)] with q hq
    refine ⟨mem_productChart P e hq, ?_⟩
    change P.coordinates.linearEquiv (w₀ q, fun _ => 1) = _
    rw [show w₀ q = _ from Geo06.TangentBundleStructure.chartFiber_eq S B e he
      ⟨q.1, Y q.2 q.1⟩ hq]
    exact (hcoord q e he hq).symm
  exact ⟨⟨V, hsmooth⟩, fun z e he hz _ _ => hcoord z e he hz⟩

private theorem boundary_product :
    intrinsicBoundary P.manifold = intrinsicBoundary S ×ˢ (univ : Set ℝ) :=
  product_boundary S P.line P.coordinates P.normal P.manifold P.atlas_eq

private theorem lift_tangent (D : TangentBundleStructure P.manifold)
    (Y : (s : ℝ) → (p : M) → TangentSpace S p) (hY : IsTimeFieldTangent B Y)
    (X : SmoothField D) (hX : IsEvolutionLift P B D Y X) : IsTangentToBoundary X := by
  intro z hz d hd hzd
  cases a with
  | euclidean =>
    simp [productKind, FaceTangent]
  | halfSpace =>
    cases n with
    | zero => trivial
    | succ n =>
      have hzS : z.1 ∈ intrinsicBoundary S := by
        rw [boundary_product P] at hz
        exact hz.1
      obtain ⟨e, he, hze⟩ := S.smoothStructure.property.1.1 z.1
      let c := productChart P.coordinates e realChart
      have hc := productChart_mem P e he
      have hzc := mem_productChart P e hze
      have hv := hX z e he hze hc hzc
      have hn := P.normal rfl (Nat.succ_pos n)
        (B.fiberCoordinates.equiv e he z.1 hze (Y z.2 z.1), fun _ => 1)
      have hn₁ : (⟨n + 1 + 1 - 1, by omega⟩ : Fin (n + 1 + 1)) = Fin.last (n + 1) := by
        apply Fin.ext
        simp [Fin.last]
      have hn₂ : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by
        apply Fin.ext
        simp [Fin.last]
      rw [hn₁, hn₂] at hn
      have hnY := hY z.2 z.1 hzS e he hze
      change B.fiberCoordinates.equiv e he z.1 hze (Y z.2 z.1) (Fin.last n) = 0 at hnY
      have hv₀ : D.fiberCoordinates.equiv c hc z hzc (X.val z) (Fin.last (n + 1)) = 0 := by
        rw [hv, hn]
        exact hnY
      obtain ⟨T, hT, _, hnormal⟩ :=
        Geo06.BoundaryVelocityCones.boundary_tangent_identification P.manifold
      let p : intrinsicBoundary P.manifold := ⟨z, hz⟩
      have g₁ := hnormal p c (atlasChart_compatible P.manifold z c hc hzc)
        (D.fiberCoordinates.equiv c hc z hzc) (D.fiberCoordinates.isCoordinates c hc z hzc)
      have g₂ := hnormal p d (atlasChart_compatible P.manifold z d hd hzd)
        (D.fiberCoordinates.equiv d hd z hzd) (D.fiberCoordinates.isCoordinates d hd z hzd)
      exact (g₂.2 (X.val z)).mp ((g₁.2 (X.val z)).mpr hv₀)

end Lift


section Evolution

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} (P : EvolutionProduct S) (B : TangentBundleStructure S)
  {D : TangentBundleStructure P.manifold}
  {Y : (s : ℝ) → (p : M) → TangentSpace S p} {X : SmoothField D}
  (F : CurveFamily (M × ℝ))

private theorem time_on_lifespan (hX : IsEvolutionLift P B D Y X) (hF : IsMaximalFamily X F) :
    ∀ z τ, τ ∈ (F.interval z).carrier → (F.curve z τ).2 = z.2 + τ := by
  intro z τ hτ
  have hI := convex_iff_ordConnected.mpr (F.interval z).ordConnected
  have hderiv (r : ℝ) (hr : r ∈ (F.interval z).carrier) :
      HasDerivAt (fun t => (F.curve z t).2 - t) 0 r := by
    obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 (F.curve z r).1
    obtain ⟨_, h⟩ := projected_derivatives P B hX (hF z).2.2.1 r hr e he hp
    have hsub := h.sub (hasDerivAt_id r)
    rw [sub_self] at hsub
    exact hsub
  have hb := abs_sub_le_of_derivatives (C := 0) hI hderiv (fun _ _ => by simp) (hF z).1 hτ
  rw [show F.curve z 0 = z from (hF z).2.1, sub_zero, zero_mul, abs_nonpos_iff] at hb
  linarith

private theorem exhaustion_on_lifespan (hX : IsEvolutionLift P B D Y X)
    (hF : IsMaximalFamily X F)
    (f : M → ℝ) (hf : ScalarSmooth S.smoothStructure.val f)
    (hbound : ∀ s p, |(Y s p).val (scalarGerm (hf p))| ≤ 1) :
    ∀ z σ τ, σ ∈ (F.interval z).carrier → τ ∈ (F.interval z).carrier →
      |f (F.curve z τ).1 - f (F.curve z σ).1| ≤ |τ - σ| := by
  intro z σ τ hσ hτ
  let γ := F.curve z
  let I := (F.interval z).carrier
  have hγ : IsIntegralCurveOnValue X I γ := (hF z).2.2.1
  have hderiv (r : ℝ) (hr : r ∈ I) :
      HasDerivAt (fun t => f (γ t).1)
        ((Y (γ r).2 (γ r).1).val (scalarGerm (hf (γ r).1))) r := by
    obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 (γ r).1
    have hc : ContinuousAt γ r := (hγ.1 r hr).continuousAt ((F.interval z).isOpen.mem_nhds hr)
    exact scalar_derivative B (continuous_fst.continuousAt.comp hc) e he hp _
      (projected_derivatives P B hX hγ r hr e he hp).1 (hf _)
  simpa only [one_mul] using abs_sub_le_of_derivatives
    (convex_iff_ordConnected.mpr (F.interval z).ordConnected) hderiv
    (fun r _ => hbound (γ r).2 (γ r).1) hσ hτ

private theorem smooth_time_map (hF : ∀ z, FlowSmoothAt P.manifold F z) (s t : ℝ) :
    IsSmoothMap S S (evolve F s t) := by
  intro p
  let j : M → ℝ × (M × ℝ) := fun q => (t - s, (q, s))
  have hj : Continuous j := continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have hcont : ContinuousAt (evolve F s t) p :=
    continuous_fst.continuousAt.comp ((hF (j p)).1.comp hj.continuousAt)
  refine ⟨hcont, ?_⟩
  intro e he d hd hp hdp
  let E := productChart P.coordinates e realChart
  let H := productChart P.coordinates d realChart
  have hpE : (j p).2 ∈ E.source := mem_productChart P e hp
  have hpH : flow F (j p) ∈ H.source := mem_productChart P d hdp
  obtain ⟨U, hU, hzU, G, hG, hrep⟩ := (hF (j p)).2
    E (productChart_mem P e he) H (productChart_mem P d hd) hpE hpH
  let A : Euclidean n → ℝ × Euclidean (n + 1) :=
    fun x => (t - s, P.coordinates.linearEquiv (x, (realChart s).val))
  have hA : ContDiff ℝ (⊤ : ℕ∞) A :=
    contDiff_const.prodMk (P.coordinates.linearEquiv.contDiff.comp
      (contDiff_id.prodMk contDiff_const))
  have hAx (q : M) : A (e q).val = ((j q).1, (E (j q).2).val) := by
    rw [SmoothManifolds.productChart_val]
  let L := (ContinuousLinearMap.fst ℝ (Euclidean n) (Euclidean 1)).comp
    P.coordinates.linearEquiv.symm.toContinuousLinearMap
  refine ⟨A ⁻¹' U, hU.preimage hA.continuous, by rwa [mem_preimage, hAx],
    fun x => L (G (A x)), L.contDiff.comp_contDiffOn
      (hG.comp hA.contDiffOn (fun _ h => h)), ?_⟩
  have hrep' : (fun q => G ((j q).1, (E (j q).2).val)) =ᶠ[𝓝 p]
      (fun q => (H (flow F (j q))).val) :=
    hj.continuousAt.eventually hrep
  filter_upwards [hrep'] with q hq
  rw [hAx, hq, SmoothManifolds.productChart_val]
  simp [L, evolve, flow, j]

private theorem state_constant (hX : IsEvolutionLift P B D Y X)
    (hF : IsMaximalFamily X F)
    (hall : ∀ z t, t ∈ (F.interval z).carrier)
    (z : M × ℝ) (hY : ∀ t, Y (F.curve z t).2 (F.curve z t).1 = 0) :
    ∀ t, (F.curve z t).1 = z.1 := by
  let γ := F.curve z
  have hγ : IsIntegralCurveOnValue X (F.interval z).carrier γ := (hF z).2.2.1
  let g : ℝ → M := fun t => (γ t).1
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun t =>
    continuous_fst.continuousAt.comp ((hγ.1 t (hall z t)).continuousAt
      ((F.interval z).isOpen.mem_nhds (hall z t)))
  have hloc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro r
    obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 (g r)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      ((e.open_source.preimage hg).mem_nhds hp)
    have hderiv (t : ℝ) (ht : t ∈ Metric.ball r ε) :
        HasDerivAt (fun x => (e (g x)).val) 0 t := by
      have h := (projected_derivatives P B hX hγ t (hall z t) e he (hball ht)).1
      rw [hY t, map_zero] at h
      exact h
    filter_upwards [Metric.ball_mem_nhds r hε] with t ht
    have ht' : r ∈ Metric.ball r ε := Metric.mem_ball_self hε
    have hh := (convex_ball r ε).norm_image_sub_le_of_norm_deriv_le
      (fun q hq => (hderiv q hq).differentiableAt)
      (C := 0) (fun q hq => by rw [(hderiv q hq).deriv, norm_zero]) ht' ht
    have h : (e (g t)).val = (e (g r)).val := by
      simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hh
    exact e.injOn (hball ht) hp (Subtype.ext h)
  intro t
  exact (hloc.apply_eq_of_preconnectedSpace t 0).trans
    (congrArg Prod.fst (show F.curve z 0 = z from (hF z).2.1))

end Evolution

theorem controlled_evolution_conditional
    (hexists : Specs.Geo06.BoundaryTangentFlow.maximal_family_existsType.{u})
    (hopenSmooth : Specs.Geo06.BoundaryTangentFlow.domain_open_smoothType.{u})
    (hlaw : Specs.Geo06.BoundaryTangentFlow.lifespan_flow_lawType.{u})
    (hpreserves : preserves_boundary_interiorType.{u}) :
    controlled_evolutionType.{u} := by
  intro n a M _ S P B Y hY htangent f hf _ hsublevel hbound
  obtain ⟨D⟩ := Geo06.TangentBundleStructure.exists_bundle P.manifold
  obtain ⟨X, hX⟩ := exists_lift P B D Y hY
  have hT := lift_tangent P B D Y htangent X hX
  obtain ⟨F, hF⟩ := hexists P.manifold D X hT
  obtain ⟨hOpen, hSmooth⟩ := hopenSmooth P.manifold D X hT F hF
  have restart := hlaw P.manifold D X hT F hF
  have htime := time_on_lifespan P B F hX hF
  have hcontrol := exhaustion_on_lifespan P B F hX hF f hf hbound
  have hcomplete := complete_of_compact_segments F hOpen (fun z => (hF z).1)
      (fun z s hs => (restart z s hs).1) ?_
  swap
  · intro z R
    refine ⟨{p | f p ≤ f z.1 + R} ×ˢ Icc (z.2 - R) (z.2 + R),
      (hsublevel _).prod isCompact_Icc, ?_⟩
    intro t ht hb
    have h := hcontrol z 0 t (hF z).1 ht
    rw [(hF z).2.1, sub_zero] at h
    obtain ⟨htl, htr⟩ := abs_le.mp hb
    refine ⟨?_, ?_⟩
    · change f (F.curve z t).1 ≤ f z.1 + R
      linarith [(abs_le.mp h).2]
    · change z.2 - R ≤ (F.curve z t).2 ∧ (F.curve z t).2 ≤ z.2 + R
      rw [htime z t ht]
      exact ⟨by linarith, by linarith⟩
  have hall (z : M × ℝ) (t : ℝ) : t ∈ (F.interval z).carrier := by
    change (t, z) ∈ flowDomain F
    rw [hcomplete]
    trivial
  have hSmooth' (z : ℝ × (M × ℝ)) : FlowSmoothAt P.manifold F z :=
    hSmooth z (hall z.2 z.1)
  have htime' (z : M × ℝ) (t : ℝ) : (F.curve z t).2 = z.2 + t := htime z t (hall z t)
  have hid (s : ℝ) (p : M) : evolve F s s p = p := by
    unfold evolve
    rw [sub_self, (hF (p, s)).2.1]
  have hcomp (s t v : ℝ) (p : M) :
      evolve F t v (evolve F s t p) = evolve F s v p := by
    have hz : (evolve F s t p, t) = F.curve (p, s) (t - s) := by
      apply Prod.ext
      · rfl
      · rw [htime']; dsimp; ring
    unfold evolve at *
    change (F.curve ((F.curve (p, s) (t - s)).1, t) (v - t)).1 = _
    rw [hz, (restart (p, s) (t - s) (hall _ _)).2 (v - t) (hall _ _)]
    rw [show t - s + (v - t) = v - s by ring]
  refine ⟨D, X, F, hX, hT, hF, hcomplete, hSmooth', htime',
    fun z σ τ => hcontrol z σ τ (hall z σ) (hall z τ), ?_, ?_, hcomp, ?_⟩
  · intro s t
    let e : M ≃ M :=
      ⟨evolve F s t, evolve F t s, fun p => (hcomp s t s p).trans (hid s p),
        fun p => (hcomp t s t p).trans (hid t p)⟩
    exact ⟨⟨e, smooth_time_map P F hSmooth' s t, smooth_time_map P F hSmooth' t s⟩,
      fun _ => rfl, fun _ => rfl⟩
  · rintro s t p rfl
    exact hid s p
  · intro hzero s t p hp
    have hz : (p, s) ∈ intrinsicBoundary P.manifold := by
      rw [boundary_product P]
      exact ⟨hp, mem_univ _⟩
    have hz' (r : ℝ) : (F.curve (p, s) r).1 ∈ intrinsicBoundary S := by
      have h := (hpreserves P.manifold D X hT F hF (p, s) r (hall _ _)).1.mpr hz
      rw [boundary_product P] at h
      exact h.1
    exact state_constant P B F hX hF hall (p, s) (fun r => hzero _ _ (hz' r)) (t - s)

end Geo06.ControlledBoundaryEvolution

universe v8_closure_a6b4f125ef7cab80_u0
theorem _root_.«Geo06».«ControlledBoundaryEvolution».«controlled_evolution» : _root_.«Specs».«Geo06».«ControlledBoundaryEvolution».«controlled_evolutionType».{v8_closure_a6b4f125ef7cab80_u0} :=
  @_root_.«Geo06».«ControlledBoundaryEvolution».«controlled_evolution_conditional».{v8_closure_a6b4f125ef7cab80_u0} (@_root_.«Geo06».«BoundaryTangentFlow».«maximal_family_exists».{v8_closure_a6b4f125ef7cab80_u0}) (@_root_.«Geo06».«BoundaryTangentFlow».«domain_open_smooth».{v8_closure_a6b4f125ef7cab80_u0}) (@_root_.«Geo06».«BoundaryTangentFlow».«lifespan_flow_law».{v8_closure_a6b4f125ef7cab80_u0}) (@_root_.«Geo06».«BoundaryTangentFlow».«preserves_boundary_interior».{v8_closure_a6b4f125ef7cab80_u0})
theorem _root_.«Geo06».«ControlledBoundaryEvolution».«evolution_product_exists» : _root_.«Specs».«Geo06».«ControlledBoundaryEvolution».«evolution_product_existsType».{v8_closure_a6b4f125ef7cab80_u0} :=
  @_root_.«Geo06».«ControlledBoundaryEvolution».«evolution_product_exists_conditional».{v8_closure_a6b4f125ef7cab80_u0}
