import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.GenomeMetrics
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeTangent
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.RiemannianDefs
import Batteries.Tactic.OpenPrivate

open Set Filter Bundle ContinuousLinearMap
open scoped Manifold ContDiff Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.DifferentialData SmoothManifolds.BundleOperationsData
  SmoothManifolds.BundleData SmoothManifolds.TangentBundleData
open GeoEleven.GenomeAtlas GeoEleven.GenomeTangent
open Specs.GeoEleven.GenomeMetrics

namespace GeoEleven.GenomeMetrics

universe u
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

local notation "TS" => SmoothManifolds.TangentData.TangentSpace
local notation "Metric" => P202.MetricData.RiemannianMetric
local notation "pair" => P202.MetricData.pairing
local notation "realize" => P202.MetricData.tangentRealization

variable {E F : Type*} {M N : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  {n m : ℕ} {a : E ≃L[ℝ] Euclidean n} {b : F ≃L[ℝ] Euclidean m}
  {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M} {T : SmoothManifolds.AtlasData.SmoothManifold m .euclidean N}

private theorem chart_mem (hS : Matches a S) {c : OpenPartialHomeomorph M E}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) :
    chart a c ∈ S.smoothStructure.val := by
  rw [hS]
  exact ⟨c, hc, rfl⟩

private theorem smoothOnBase_iff {f : M → ℝ} {U : Set M}
    (hS : Matches a S) (hU : IsOpen U) :
    SmoothOnBase S f U ↔ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f U := by
  constructor
  · intro H p hp
    let c := chartAt E p
    have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := IsManifold.chart_mem_maximalAtlas p
    have hpc : p ∈ c.source := mem_chart_source E p
    obtain ⟨W, hW, hpW, G, hG, heq⟩ :=
      (H p hp).2 (chart a c) (chart_mem hS hc) hpc
    have hcoord : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Euclidean n) ∞ (fun x => a (c x)) p :=
      a.toContinuousLinearMap.contDiff.comp_contMDiffAt (contMDiffAt_of_mem_maximalAtlas hc hpc)
    have hG' : ContDiffAt ℝ ∞ G (a (c p)) := (hG _ hpW).contDiffAt (hW.mem_nhds hpW)
    have hG'' : ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ) ∞ G (a (c p)) :=
      hG'.contMDiffAt
    have hcomp := hG''.comp p hcoord
    exact (hcomp.congr_of_eventuallyEq heq.symm).contMDiffWithinAt
  · intro H p hp
    have hf := (H p hp).contMDiffAt (hU.mem_nhds hp)
    refine ⟨hf.continuousAt, ?_⟩
    rw [hS]
    rintro _ ⟨c, hc, rfl⟩ hpc
    let W := a.symm ⁻¹' (c.target ∩ c.symm ⁻¹' U)
    have hW : IsOpen W := (c.symm.isOpen_inter_preimage hU).preimage a.symm.continuous
    have hpW : a (c p) ∈ W := by
      change a.symm (a (c p)) ∈ c.target ∩ c.symm ⁻¹' U
      rw [a.symm_apply_apply]
      exact ⟨c.map_source hpc, by rw [mem_preimage, c.left_inv hpc]; exact hp⟩
    let G : Euclidean n → ℝ := fun z => f (c.symm (a.symm z))
    refine ⟨W, hW, hpW, G, ?_, ?_⟩
    · intro z hz
      have hz' : a.symm z ∈ c.target ∩ c.symm ⁻¹' U := hz
      have h1 := contMDiffAt_symm_of_mem_maximalAtlas hc hz'.1
      have h2 := (H _ hz'.2).contMDiffAt (hU.mem_nhds hz'.2)
      have h3 := h2.comp (a.symm z) h1
      exact ((contMDiffAt_iff_contDiffAt.mp h3).comp z
        a.symm.toContinuousLinearMap.contDiff.contDiffAt).contDiffWithinAt
    · filter_upwards [c.open_source.mem_nhds hpc] with x hx
      change f (c.symm (a.symm (a (c x)))) = f x
      rw [a.symm_apply_apply, c.left_inv hx]

open private GeoEleven.contMDiffAt_pullbackBilinear from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.RiemannianDefs

private theorem smooth_chartGram {B : TangentBilinearForm (M := M) 𝓘(ℝ, E)}
    (hB : B.Smooth) {c : OpenPartialHomeomorph M E}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (v w : E) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (fun p => B p (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c p) v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c p) w)) c.source := by
  intro p hp
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  let A := inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id c.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm) (c p)
  have hc₁ := contMDiffAt_of_mem_maximalAtlas hc hp
  have hc₂ := contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hp)
  have hA := (hc₂.mfderiv_const (m := ∞) (by simp)).comp p hc₁
  have hA' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞ (fun x => A (c x)) p := hA
  have h := GeoEleven.contMDiffAt_pullbackBilinear hA' (hB p)
  have hv : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun _ : M => v) p := contMDiffAt_const
  have hw : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun _ : M => w) p := contMDiffAt_const
  refine (((h.clm_apply hv).clm_apply hw).congr_of_eventuallyEq ?_).contMDiffWithinAt
  have he : e.baseSet ∈ 𝓝 p := e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _)
  filter_upwards [he, c.open_source.mem_nhds hp] with x hx hxc
  have hcx : c.symm (c x) = x := c.left_inv hxc
  have hAeq : A (c x) = (e.continuousLinearMapAt ℝ x).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c x)) := by
    simp only [A, inTangentCoordinates, inCoordinates, id_eq,
      c.left_inv hp, TangentBundle.symmL_model_space, ContinuousLinearMap.one_def, comp_id]
    exact congrArg (fun y => (e.continuousLinearMapAt ℝ y : E →L[ℝ] E).comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c x) : E →L[ℝ] E)) hcx
  have hcancel (z : E) : e.symmL ℝ x (A (c x) z) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c x) z := by
    rw [hAeq, comp_apply]
    exact e.symmL_continuousLinearMapAt hx _
  change B x _ _ = B x (e.symmL ℝ x (A (c x) v)) (e.symmL ℝ x (A (c x) w))
  rw [hcancel v, hcancel w]

private theorem symmL_chartAt (p x : M) (hx : x ∈ (chartAt E p).source) (v : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ x v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm (chartAt E p x) v := by
  let c := chartAt E p
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  have hxe : x ∈ e.baseSet := hx
  have h1 : e.continuousLinearMapAt ℝ x = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx,
      mfderiv_chartAt_eq_tangentCoordChange hx]
  have hc : c.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) p)).mdifferentiableOn
        (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) p)).mdifferentiableOn
        (by simp)⟩
  have h2 := hc.comp_symm_deriv (c.map_source hx)
  rw [c.left_inv hx, ← h1] at h2
  have hv := DFunLike.congr_fun h2 v
  change e.continuousLinearMapAt ℝ x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c x) v) = v at hv
  change e.symmL ℝ x v = _
  calc
    _ = e.symmL ℝ x (e.continuousLinearMapAt ℝ x
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c x) v)) := congrArg _ hv.symm
    _ = _ := e.symmL_continuousLinearMapAt hxe _


private theorem frameComparison (L : FiberComparison E S)
    (hL : ∀ (c : OpenPartialHomeomorph M E), c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M →
      ∀ p ∈ c.source, ∀ K : TS S p ≃ₗ[ℝ] Euclidean n,
        IsChartCoordinates S p (chart a c) K →
        ∀ v, K (L p v) = a (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c p v))
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hd : chart a c ∈ S.smoothStructure.val) (p : M) (hp : p ∈ c.source) (v : Euclidean n) :
    letI := (realize S).space.topology
    ((realize S).space.bundle.trivialization ⟨chart a c, hd⟩).symm p v =
      L p (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c p) (a.symm v)) := by
  let B := P202.MetricData.tangentStructure S
  let R := realize S
  letI := R.space.topology
  let i : TangentIndex S := ⟨chart a c, hd⟩
  let t := R.space.bundle.trivialization i
  let K := B.fiberCoordinates.equiv i.val i.property p hp
  have hpt : p ∈ t.baseSet := by
    rw [R.space.bundle.trivialization_baseSet, R.baseSet]
    exact hp
  change t.symm p v = _
  apply K.injective
  rw [hL c hc p hp K (B.fiberCoordinates.isCoordinates _ _ _ _)]
  have hc' : c.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hc).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)⟩
  have hderiv := hc'.comp_symm_deriv (c.map_source hp)
  rw [c.left_inv hp] at hderiv
  have hv := DFunLike.congr_fun hderiv (a.symm v)
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c p
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c p) (a.symm v)) = a.symm v at hv
  rw [hv, a.apply_symm_apply, ← R.coordinates i p hp]
  exact congrArg Prod.snd (t.apply_mk_symm hpt v)

private noncomputable def continuousBilin [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap.comp B)

private noncomputable def intrinsicForm (L : FiberComparison E S)
    (B : TangentBilinearForm (M := M) 𝓘(ℝ, E)) (p : M) :
    LinearMap.BilinForm ℝ (TS S p) :=
  LinearMap.mk₂ ℝ (fun v w => B p ((L p).symm v) ((L p).symm w))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

private noncomputable def ordinaryForm [FiniteDimensional ℝ E] (L : FiberComparison E S)
    (B : (p : M) → LinearMap.BilinForm ℝ (TS S p)) :
    TangentBilinearForm (M := M) 𝓘(ℝ, E) := fun p => by
  change E →L[ℝ] E →L[ℝ] ℝ
  let A : E →ₗ[ℝ] TS S p := (L p).toLinearMap
  exact continuousBilin ((B p).compl₁₂ A A)

private theorem metricEquivalenceAux (a : E ≃L[ℝ] Euclidean n)
    (S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M) : metricEquivalenceAt a S := by
  intro hS
  obtain ⟨L, heval, hcoord⟩ := GeoEleven.GenomeTangent.fiberComparison a S hS
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_injective a.toLinearMap a.injective
  let R := realize S
  letI := R.space.topology
  let B := R.space.bundle
  have hframe := frameComparison L hcoord
  let toMetric (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) : Metric S :=
    { form := intrinsicForm L g.inner
      symmetric := fun p v w => g.symm p _ _
      positive := fun p v hv => g.pos p _ (fun h => hv ((L p).symm.injective (h.trans (map_zero _).symm)))
      smooth := by
        intro i j k
        obtain ⟨c, hc, hd⟩ := show i.val ∈ chart a '' IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M
          from hS ▸ i.property
        have hi : (⟨chart a c, chart_mem hS hc⟩ : TangentIndex S) = i := Subtype.ext hd
        subst i
        rw [R.baseSet]
        apply (smoothOnBase_iff hS c.open_source).2
        apply (smooth_chartGram g.smooth hc (a.symm (Pi.single j 1)) (a.symm (Pi.single k 1))).congr
        intro p hp
        change g.inner p
          ((L p).symm ((B.trivialization _).symm p (Pi.single j 1)))
          ((L p).symm ((B.trivialization _).symm p (Pi.single k 1))) = _
        rw [hframe c hc _ p hp, hframe c hc _ p hp]
        simp }
  let fromMetric (G : Metric S) : RiemannianMetricData (M := M) 𝓘(ℝ, E) :=
    { inner := ordinaryForm L G.form
      symm := fun p v w => G.symmetric p _ _
      pos := fun p v hv => G.positive p _ (fun h => hv ((L p).injective (h.trans (map_zero _).symm)))
      smooth := by
        let basis := (Pi.basisFun ℝ (Fin n)).map a.toLinearEquiv.symm
        apply (TangentBilinearForm.smooth_iff_coefficients basis _).2
        intro p j k
        let c := chartAt E p
        have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := IsManifold.chart_mem_maximalAtlas p
        let i : TangentIndex S := ⟨chart a c, chart_mem hS hc⟩
        have h := G.smooth i j k
        rw [R.baseSet] at h
        have hs := (smoothOnBase_iff hS c.open_source).1 h
        have hp : p ∈ c.source := mem_chart_source E p
        refine ((hs p hp).contMDiffAt (c.open_source.mem_nhds hp)).congr_of_eventuallyEq ?_
        filter_upwards [c.open_source.mem_nhds hp] with x hx
        rw [hframe c hc i.property x hx, hframe c hc i.property x hx]
        change G.form x (L x ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ x
          (basis j))) (L x ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ x (basis k))) = _
        rw [symmL_chartAt p x hx, symmL_chartAt p x hx]
        simp [basis, Pi.basisFun_apply, c] }
  let e : RiemannianMetricData (M := M) 𝓘(ℝ, E) ≃ Metric S :=
    { toFun := toMetric
      invFun := fromMetric
      left_inv := by
        intro g
        have hh : (fromMetric (toMetric g)).inner = g.inner := by
          funext p
          ext v w
          change g.inner p ((L p).symm (L p v)) ((L p).symm (L p w)) = _
          simp
        generalize fromMetric (toMetric g) = g' at hh ⊢
        cases g'
        cases g
        cases hh
        rfl
      right_inv := by
        intro G
        have hh : (toMetric (fromMetric G)).form = G.form := by
          funext p
          ext v w
          change G.form p (L p ((L p).symm v)) (L p ((L p).symm w)) = _
          simp
        generalize toMetric (fromMetric G) = G' at hh ⊢
        change SmoothManifolds.BundleMetricData.SmoothFiberMetric B at G G'
        cases G'
        cases G
        cases hh
        rfl }
  refine ⟨L, e, heval, ?_, ?_⟩
  · intro g p v w
    change g.inner p ((L p).symm (L p v)) ((L p).symm (L p w)) = _
    simp
  · intro g c hc hd p hp j k
    change g.inner p
      ((L p).symm ((B.trivialization ⟨chart a c, hd⟩).symm p (Pi.single j 1)))
      ((L p).symm ((B.trivialization ⟨chart a c, hd⟩).symm p (Pi.single k 1))) = _
    rw [hframe c hc hd p hp, hframe c hc hd p hp]
    simp

theorem metricEquivalence : metricEquivalenceType := by
  intro E M _ _ _ _ _ n a S
  exact metricEquivalenceAux a S

private theorem pullbackAux (a : E ≃L[ℝ] Euclidean n) (b : F ≃L[ℝ] Euclidean m)
    (S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M)
    (T : SmoothManifolds.AtlasData.SmoothManifold m .euclidean N) : pullbackAt a b S T := by
  intro hS hT L K hL hK h H hH f hf D hD p v w
  have hn := GeoEleven.GenomeTangent.naturality a b S T hS hT L K hL hK f hf p (D p) (hD p)
  change pair H (f p) (D p (L p v)) (D p (L p w)) =
    h.inner (f p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f p v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f p w)
  rw [hn v, hn w]
  exact hH _ _ _

theorem pullback : pullbackType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ n m a b S T
  exact pullbackAux a b S T

private theorem preservation_iff (hS : Matches a S) (hT : Matches b T)
    (L : FiberComparison E S) (K : FiberComparison F T)
    (hL : ∀ p, Evaluates p (L p)) (hK : ∀ q, Evaluates q (K q))
    {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)} {G : Metric S} (hG : PairingsAgree L g G)
    {h : RiemannianMetricData (M := N) 𝓘(ℝ, F)} {H : Metric T} (hH : PairingsAgree K h H)
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    {D : ∀ p, TS S p →ₗ[ℝ] TS T (f p)} (hD : ∀ p, IsDifferential S T f p (D p)) :
    ((p : M) → pullbackTangentForm f h.inner p = g.inner p) ↔
      P202.MetricData.IsMetricPreserving G H f D := by
  have he := pullbackAux a b S T hS hT L K hL hK h H hH f hf D hD
  constructor
  · intro hg p v w
    obtain ⟨v, rfl⟩ := (L p).surjective v
    obtain ⟨w, rfl⟩ := (L p).surjective w
    change P202.MetricData.pullbackForm H f D p (L p v) (L p w) = _
    rw [he p v w]
    change pullbackTangentForm f h.inner p v w = _
    rw [hg p, hG]
  · intro hg p
    ext v w
    rw [← he p v w, ← hG p v w]
    exact hg p (L p v) (L p w)

private theorem isometryAux (a : E ≃L[ℝ] Euclidean n) (b : F ≃L[ℝ] Euclidean m)
    (S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M)
    (T : SmoothManifolds.AtlasData.SmoothManifold m .euclidean N) : isometryAt a b S T := by
  intro hS hT L K hL hK g G hG h H hH f
  have hforward := (GeoEleven.GenomeAtlas.smoothMaps hS hT (f : M → N)).1
  have hback := (GeoEleven.GenomeAtlas.smoothMaps hT hS (f.symm : N → M)).1
  constructor
  · rintro ⟨⟨φ, hφ⟩, hφf⟩
    change φ.toEquiv = f at hφf
    subst f
    have hf := hforward.mp φ.contMDiff
    let D := SmoothManifolds.differential S T φ hf
    have hD := SmoothManifolds.differential_spec S T φ hf
    exact ⟨hf, hback.mp φ.symm.contMDiff, D, hD,
      (preservation_iff hS hT L K hL hK hG hH φ.contMDiff hD).mp (congrFun hφ)⟩
  · rintro ⟨hf, hfinv, D, hD, hpres⟩
    let φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N :=
      { toEquiv := f
        contMDiff_toFun := hforward.mpr hf
        contMDiff_invFun := hback.mpr hfinv }
    exact ⟨⟨φ, funext ((preservation_iff hS hT L K hL hK hG hH φ.contMDiff hD).mpr hpres)⟩, rfl⟩

theorem isometry : isometryType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ n m a b S T
  exact isometryAux a b S T

private theorem localDiffeomorph_iff (hS : Matches a S) (hT : Matches b T) (f : M → N) :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f ↔
      SmoothManifolds.TensorData.IsLocalDiffeomorphism S T f := by
  have hforward := (GeoEleven.GenomeAtlas.smoothMaps hS hT f).1
  constructor
  · intro hf
    refine ⟨hforward.mp hf.contMDiff, fun p => ?_⟩
    obtain ⟨φ, hp, heq⟩ := hf p
    have hfp : f p ∈ φ.target := heq hp ▸ φ.map_source hp
    refine ⟨φ.symm, (GeoEleven.GenomeAtlas.smoothAt hT hS _ _).mp
      ⟨φ.target, φ.open_target, hfp, φ.contMDiffOn_invFun⟩, ?_, ?_, ?_⟩
    · rw [heq hp]
      exact φ.left_inv hp
    · filter_upwards [φ.open_source.mem_nhds hp] with q hq
      change φ.symm (f q) = q
      rw [heq hq]
      exact φ.left_inv hq
    · filter_upwards [φ.open_target.mem_nhds hfp] with q hq
      change f (φ.symm q) = q
      exact (heq (φ.map_target hq)).trans (φ.right_inv hq)
  · rintro ⟨hf, hinv⟩ p
    have hf' := hforward.mpr hf
    obtain ⟨g, hg, hgp, hleft, hright⟩ := hinv p
    obtain ⟨V₀, hV₀, hpV₀, hg₀⟩ := (GeoEleven.GenomeAtlas.smoothAt hT hS g (f p)).mpr hg
    obtain ⟨U, hUsub, hU, hpU⟩ := mem_nhds_iff.mp (show {x | g (f x) = x} ∈ 𝓝 p from hleft)
    obtain ⟨V', hV'sub, hV', hpV'⟩ := mem_nhds_iff.mp
      (show {y | f (g y) = y} ∈ 𝓝 (f p) from hright)
    let V := V' ∩ V₀
    have hV : IsOpen V := hV'.inter hV₀
    have hgV : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ g V := hg₀.mono inter_subset_right
    let φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞ :=
      { toFun := f
        invFun := g
        source := U ∩ f ⁻¹' V
        target := V ∩ g ⁻¹' U
        map_source' := fun x hx => ⟨hx.2, by
          change g (f x) ∈ U
          rw [show g (f x) = x from hUsub hx.1]
          exact hx.1⟩
        map_target' := fun y hy => ⟨hy.2, by
          change f (g y) ∈ V
          rw [show f (g y) = y from hV'sub hy.1.1]
          exact hy.1⟩
        left_inv' := fun _ hx => hUsub hx.1
        right_inv' := fun _ hy => hV'sub hy.1.1
        open_source := hU.inter (hV.preimage hf'.continuous)
        open_target := hgV.continuousOn.isOpen_inter_preimage hV hU
        contMDiffOn_toFun := hf'.contMDiffOn
        contMDiffOn_invFun := hgV.mono inter_subset_left }
    exact ⟨φ, ⟨hpU, hpV', hpV₀⟩, fun _ _ => rfl⟩

private theorem localIsometryAux (a : E ≃L[ℝ] Euclidean n) (b : F ≃L[ℝ] Euclidean m)
    (S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M)
    (T : SmoothManifolds.AtlasData.SmoothManifold m .euclidean N) : localIsometryAt a b S T := by
  intro hS hT L K hL hK g G hG h H hH f
  have hforward := (GeoEleven.GenomeAtlas.smoothMaps hS hT f).1
  change (IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f univ ∧ _) ↔ _
  rw [← isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ]
  constructor
  · rintro ⟨hf, hmetric⟩
    have hf' := hforward.mp hf.contMDiff
    let D := SmoothManifolds.differential S T f hf'
    have hD := SmoothManifolds.differential_spec S T f hf'
    exact ⟨(localDiffeomorph_iff hS hT f).mp hf, D, hD,
      (preservation_iff hS hT L K hL hK hG hH hf.contMDiff hD).mp
        (fun p => hmetric p (mem_univ p))⟩
  · rintro ⟨hf, D, hD, hmetric⟩
    have hf' := (localDiffeomorph_iff hS hT f).mpr hf
    exact ⟨hf', fun p _ => (preservation_iff hS hT L K hL hK hG hH hf'.contMDiff hD).mpr hmetric p⟩

theorem localIsometry : localIsometryType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ n m a b S T
  exact localIsometryAux a b S T

open private GeoEleven.GenomeTangent.mfderiv_open_val from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeTangent

private theorem restrictionAux (a : E ≃L[ℝ] Euclidean n)
    (S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M) : restrictionAt a S := by
  intro hS L hL g G hG V
  obtain ⟨R, hR, hmax, hmatch⟩ := GeoEleven.GenomeAtlas.restriction hS V
  obtain ⟨K, e, hK, he, _⟩ := metricEquivalenceAux a R hmatch
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : V → M) := contMDiff_subtype_val
  have himm : SmoothImmersion 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : V → M) := by
    refine ⟨hf, fun p => ?_⟩
    rw [show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : V → M) p =
        (ContinuousLinearMap.id ℝ E : E →L[ℝ] E) from GeoEleven.GenomeTangent.mfderiv_open_val V p]
    exact fun _ _ h => h
  obtain ⟨h, hh⟩ := GeoEleven.exists_riemannianMetric_pullback himm g
  have hf' := (GeoEleven.GenomeAtlas.smoothMaps hmatch hS (Subtype.val : V → M)).1.mp hf
  let D := SmoothManifolds.differential R S Subtype.val hf'
  have hD := SmoothManifolds.differential_spec R S Subtype.val hf'
  refine ⟨R, K, h, e h, D, hR, hmax, hmatch, hK, he h, hh, hD, ?_⟩
  intro p
  ext v w
  obtain ⟨v, rfl⟩ := (K p).surjective v
  obtain ⟨w, rfl⟩ := (K p).surjective w
  rw [he h p v w, hh]
  exact (pullbackAux a a R S hmatch hS K L hK hL g G hG Subtype.val hf D hD p v w).symm

theorem restriction : restrictionType := by
  intro E M _ _ _ _ _ n a S
  exact restrictionAux a S

end GeoEleven.GenomeMetrics
