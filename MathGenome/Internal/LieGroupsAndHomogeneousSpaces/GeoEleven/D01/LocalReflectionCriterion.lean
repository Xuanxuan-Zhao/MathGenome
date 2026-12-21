import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.LocalReflectionCriterion
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GenomeCurvature
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NormalCoordinates
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LocalSymmetry
import Batteries.Tactic.OpenPrivate

open Set Filter
open scoped ContDiff Manifold Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.DifferentialData
open P202.MetricData P202.ExponentialData
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs Specs.GeoEleven.GeodesicDefs
open Specs.GeoEleven.LeviCivitaBasic Specs.GeoEleven.GenomeMetrics
open Specs.GeoEleven.NormalCoordinates Specs.GeoEleven.LocalReflectionCriterion
open Specs.Geo0702.Core.Geodesics

namespace GeoEleven.LocalReflectionCriterion

noncomputable section

abbrev HasLocalIsometricReflection : HasLocalIsometricReflectionType :=
  @HasLocalIsometricReflectionValue

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [FiniteDimensional ℝ E]
  {n : ℕ} {a : E ≃L[ℝ] Euclidean n}
  {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M}

local notation "I" => 𝓘(ℝ, E)
local notation "TS" => SmoothManifolds.TangentData.TangentSpace
local notation "Metric" => RiemannianMetricData (M := M) I
local notation "Conn" => AffineConnectionValue (M := M) I
local notation "PD" => PartialDiffeomorph I I E M ∞

open private mdifferentiableAt_rep from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeTangent
open SmoothManifolds.BracketFromFlow (differentialAt_exists localGermPullback localGermPullback_rep)

omit [FiniteDimensional ℝ E] in
private theorem differential_compare (hS : GenomeAtlas.Matches a S)
    (L : FiberComparison E S) (hL : ∀ p, GenomeTangent.Evaluates p (L p))
    {s : M → M} {q : M} (hs : ContMDiffAt I I ∞ s q)
    (hs' : ManifoldSmoothAt S.smoothStructure.val S.smoothStructure.val s q)
    {D : TS S q →ₗ[ℝ] TS S (s q)} (hD : IsDifferential S S s q D)
    (v : TangentSpace I q) :
    D (L q v) = L (s q) (mfderiv I I s q v) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro g
  obtain ⟨f, _, hf⟩ :=
    (SmoothManifolds.mem_smoothGermAlgebra_iff S (s q) g.val).mp g.property
  let k := localGermPullback S S s q hs' g
  have hk : Germ.ofFun (f ∘ s) = k.val :=
    (localGermPullback_rep S S s q hs' g f hf.symm).symm
  change (D (L q v)).val g = (L (s q) (mfderiv I I s q v)).val g
  rw [hD (L q v) g k f hf.symm hk, hL q v k (f ∘ s) hk, hL _ _ g f hf.symm]
  exact mfderiv_comp_apply q (mdifferentiableAt_rep hS g f hf.symm)
    (hs.mdifferentiableAt (by simp)) v

private theorem isometry_compare (hS : GenomeAtlas.Matches a S)
    (L : FiberComparison E S) (hL : ∀ p, GenomeTangent.Evaluates p (L p))
    {g : Metric} {h : P202.MetricData.RiemannianMetric S} (hh : PairingsAgree L g h)
    {s : M → M} {U : Set M} (hU : IsOpen U) :
    (ContMDiffOn I I ∞ s U ∧ ∀ q ∈ U, ∀ v w : TangentSpace I q,
      g.inner (s q) (mfderiv I I s q v) (mfderiv I I s q w) = g.inner q v w) ↔
    (ManifoldSmoothOn S.smoothStructure.val S.smoothStructure.val s U ∧
      ∀ q ∈ U, ∃ D : TS S q →ₗ[ℝ] TS S (s q), IsDifferential S S s q D ∧
        ∀ v w, pairing h (s q) (D v) (D w) = pairing h q v w) := by
  have hs := (GenomeAtlas.smoothMaps hS hS s).2 U hU
  constructor
  · rintro ⟨hs₁, hm⟩
    refine ⟨hs.mp hs₁, fun q hq => ?_⟩
    have hs₂ := hs.mp hs₁ q hq
    obtain ⟨D, hD, _⟩ := differentialAt_exists S S s q hs₂
    refine ⟨D, hD, fun v w => ?_⟩
    obtain ⟨v, rfl⟩ := (L q).surjective v
    obtain ⟨w, rfl⟩ := (L q).surjective w
    have hd := differential_compare hS L hL (hs₁.contMDiffAt (hU.mem_nhds hq)) hs₂ hD
    rw [hd v, hd w, hh, hh, hm q hq]
  · rintro ⟨hs₂, hm⟩
    refine ⟨hs.mpr hs₂, fun q hq v w => ?_⟩
    obtain ⟨D, hD, hDP⟩ := hm q hq
    have hd := differential_compare hS L hL
      ((hs.mpr hs₂).contMDiffAt (hU.mem_nhds hq)) (hs₂ q hq) hD
    rw [← hh (s q), ← hh q, ← hd v, ← hd w, hDP]

open private matchingGeodesicEquations canonical_isMaximal exp_compare from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NormalCoordinates
open private transfer_maximal from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.GeodesicBasic

section
variable [T2Space M] [SecondCountableTopology M]

private theorem exponential_compare (hS : GenomeAtlas.Matches a S)
    (L : FiberComparison E S) (hL : ∀ p, GenomeTangent.Evaluates p (L p))
    {g : Metric} {h : P202.MetricData.RiemannianMetric S} (hh : PairingsAgree L g h)
    {C : Conn} (hC : IsLeviCivitaValue g C) (p : M) (v : TangentSpace I p) :
    let F := riemannianGeodesicFamilyValue h
    (v ∈ geodesicExpDomainValue C p ↔
      (⟨p, L p v⟩ : P202.GeodesicData.Phase S) ∈ exponentialDomain F) ∧
    (v ∈ geodesicExpDomainValue C p → expAt C p v = fiberExponential F p (L p v)) := by
  obtain ⟨K, e, hK, he, hgeo⟩ := matchingGeodesicEquations a S hS
  have hKL : K = L := by
    funext q
    apply LinearEquiv.ext
    intro w
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    obtain ⟨f, hf⟩ := Quotient.exists_rep b.val
    exact (hK q w b f hf).trans (hL q w b f hf).symm
  subst K
  have heq : h = e g := by
    have hform : h.form = (e g).form := by
      funext q
      apply LinearMap.ext
      intro v
      apply LinearMap.ext
      intro w
      obtain ⟨v, rfl⟩ := (L q).surjective v
      obtain ⟨w, rfl⟩ := (L q).surjective w
      exact (hh q v w).trans (he g q v w).symm
    generalize e g = h' at hform ⊢
    cases h
    cases h'
    cases hform
    rfl
  rw [heq]
  let F := riemannianGeodesicFamilyValue (e g)
  have hmax := transfer_maximal L C (leviCivitaConnectionValue (e g))
    (hgeo g C hC) F (canonical_isMaximal (e g))
  have H := exp_compare L C F hmax p v
  exact ⟨H.1, H.2 ∘ H.1.mp⟩

end

private def normalData (g : Metric) (C : Conn) (p : M) (r : ℝ) (b : PD) : Prop :=
  0 < r ∧ b.source = tangentBall g p r ∧ 0 ∈ b.source ∧ b 0 = p ∧
  ∀ v ∈ b.source, (tangentSpaceCastModel I p).symm v ∈ geodesicExpDomainValue C p ∧
    b v = expAt C p ((tangentSpaceCastModel I p).symm v)

private def chartLinear (a : E ≃L[ℝ] Euclidean n) (L : FiberComparison E S)
    (p : M) (K : TS S p ≃ₗ[ℝ] Euclidean n) : E ≃L[ℝ] E :=
  (((tangentSpaceCastModel I p).symm.toLinearEquiv.trans (L p)).trans
    (K.trans a.symm.toLinearEquiv)).toContinuousLinearEquiv

private def chartCoords (a : E ≃L[ℝ] Euclidean n) (L : FiberComparison E S)
    (p : M) (K : TS S p ≃ₗ[ℝ] Euclidean n) : E ≃ₜ ModelSpace n .euclidean :=
  (chartLinear a L p K).toHomeomorph.trans (GenomeAtlas.modelHomeomorph a)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem chartCoords_apply (L : FiberComparison E S) (p : M)
    (K : TS S p ≃ₗ[ℝ] Euclidean n) (v : E) :
    K.symm (chartCoords a L p K v).val = L p ((tangentSpaceCastModel I p).symm v) := by
  change K.symm (a (a.symm (K (L p ((tangentSpaceCastModel I p).symm v))))) = _
  simp

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem chartCoords_zero (L : FiberComparison E S) (p : M)
    (K : TS S p ≃ₗ[ℝ] Euclidean n) : (chartCoords a L p K 0).val = 0 := by
  change a (chartLinear a L p K 0) = 0
  simp

variable [T2Space M] [SecondCountableTopology M] in
private theorem normal_chart_compare (hS : GenomeAtlas.Matches a S)
    (L : FiberComparison E S) (hL : ∀ p, GenomeTangent.Evaluates p (L p))
    {g : Metric} {h : P202.MetricData.RiemannianMetric S} (hh : PairingsAgree L g h)
    {C : Conn} (hC : IsLeviCivitaValue g C)
    {p : M} {r : ℝ} {K : TS S p ≃ₗ[ℝ] Euclidean n}
    {b : PD} {c : ModelChart n .euclidean M}
    (hc : c ∈ S.smoothStructure.val)
    (htarget : ∀ v, chartCoords a L p K v ∈ c.target ↔ v ∈ b.source)
    (hinv : ∀ v, c.symm (chartCoords a L p K v) = b v) :
    normalData g C p r b ↔ IsNormalChart h (riemannianGeodesicFamilyValue h) p K r c := by
  let X := chartCoords a L p K
  let J := (tangentSpaceCastModel I p).symm
  have hcoord (v : E) : K.symm (X v).val = L p (J v) :=
    chartCoords_apply L p K v
  have hball (v : E) : tangentNorm h p (K.symm (X v).val) < r ↔ v ∈ tangentBall g p r := by
    change Real.sqrt (pairing h p (K.symm (X v).val) (K.symm (X v).val)) < r ↔ _
    rw [hcoord, hh]
    rfl
  constructor
  · rintro ⟨hr, hb, h0, hp, hExp⟩
    have h0' := (htarget 0).mpr h0
    have hc0 : c.symm (X 0) = p := (hinv 0).trans hp
    have hp' : p ∈ c.source := hc0 ▸ c.map_target h0'
    refine ⟨hr, hc, hp', ?_, ?_, ?_⟩
    · rw [← hc0, c.right_inv h0']
      exact chartCoords_zero L p K
    · ext x
      obtain ⟨v, rfl⟩ := X.surjective x
      exact (htarget v).trans ((congrArg (v ∈ ·) hb).to_iff.trans (hball v).symm)
    · intro x
      obtain ⟨v, rfl⟩ := X.surjective x
      intro hv
      obtain ⟨hd, he⟩ := hExp v (hb ▸ (hball v).mp hv)
      have H := exponential_compare hS L hL hh hC p (J v)
      rw [hcoord, hinv]
      exact ⟨H.1.mp hd, (H.2 hd).symm.trans he.symm⟩
  · rintro ⟨hr, _, hp, hz, ht, he⟩
    have hz' : c p = X 0 := Subtype.ext (hz.trans (chartCoords_zero L p K).symm)
    have hb (v : E) : v ∈ b.source ↔ v ∈ tangentBall g p r := by
      rw [← htarget v, ht]
      exact hball v
    have hv0 : 0 ∈ b.source := (htarget 0).mp (hz' ▸ c.map_source hp)
    refine ⟨hr, Set.ext hb, hv0, ?_, ?_⟩
    · rw [← hinv, ← hz', c.left_inv hp]
    · intro v hv
      obtain ⟨hd, hx⟩ := he (X v) ((hball v).mpr ((hb v).mp hv))
      rw [hcoord] at hd
      rw [hcoord, hinv] at hx
      have H := exponential_compare hS L hL hh hC p (J v)
      exact ⟨H.1.mpr hd, hx.symm.trans (H.2 (H.1.mpr hd)).symm⟩

private theorem reflection_formula
    (L : FiberComparison E S) {h : P202.MetricData.RiemannianMetric S}
    {p : M} {r : ℝ} {K : TS S p ≃ₗ[ℝ] Euclidean n}
    {b : PD} {c : ModelChart n .euclidean M}
    (hc : IsNormalChart h (riemannianGeodesicFamilyValue h) p K r c)
    (htarget : ∀ v, chartCoords a L p K v ∈ c.target ↔ v ∈ b.source)
    (hinv : ∀ v, c.symm (chartCoords a L p K v) = b v)
    (v : E) (hv : v ∈ b.source) :
    Geo0702.geodesicReflection (riemannianGeodesicFamilyValue h) p K c (b v) = b (-v) := by
  let X := chartCoords a L p K
  let F := riemannianGeodesicFamilyValue h
  have hx : X v ∈ c.target := (htarget v).mpr hv
  have hn : tangentNorm h p (K.symm (X (-v)).val) < r := by
    have ht : X v ∈ {x | tangentNorm h p (K.symm x.val) < r} := hc.2.2.2.2.1 ▸ hx
    change tangentNorm h p (K.symm (X v).val) < r at ht
    rw [chartCoords_apply] at ht ⊢
    rw [map_neg, map_neg, P202.Geometry.SmoothMetrics.tangentNorm_neg]
    exact ht
  change fiberExponential F p (-(K.symm (c (b v)).val)) = b (-v)
  rw [← hinv v, c.right_inv hx]
  have he := (hc.2.2.2.2.2 (X (-v)) hn).2
  rw [chartCoords_apply, map_neg, map_neg, hinv] at he
  rwa [chartCoords_apply]

private theorem same_isometry {g : Metric} {s t : M → M} {U : Set M}
    (hU : IsOpen U) (he : EqOn t s U)
    (hs : ∀ q ∈ U, ∀ v w : TangentSpace I q,
      g.inner (s q) (mfderiv I I s q v) (mfderiv I I s q w) = g.inner q v w) :
    ∀ q ∈ U, ∀ v w : TangentSpace I q,
      g.inner (t q) (mfderiv I I t q v) (mfderiv I I t q w) = g.inner q v w := by
  intro q hq v w
  have hf : t =ᶠ[𝓝 q] s := Filter.mem_of_superset (hU.mem_nhds hq) he
  have hd : (mfderiv I I t q : E →L[ℝ] E) = mfderiv I I s q :=
    hf.mfderiv_eq
  rw [hd, he hq]
  exact hs q hq v w

variable [T2Space M] [SecondCountableTopology M] in
private theorem reflection_compare (hS : GenomeAtlas.Matches a S)
    (L : FiberComparison E S) (hL : ∀ p, GenomeTangent.Evaluates p (L p))
    {g : Metric} {h : P202.MetricData.RiemannianMetric S} (hh : PairingsAgree L g h)
    {C : Conn} (hC : IsLeviCivitaValue g C) (p : M) :
    HasLocalIsometricReflectionValue g C p ↔
      Specs.Geo0702.Holonomy.Reflection.HasLocalIsometricReflectionValue h p := by
  constructor
  · rintro ⟨r, b, s, hr, hb, hz, hp, he, hs, hsmooth, hmetric⟩
    obtain ⟨K, hK⟩ := Geo0701.C0106.orthonormal_exists S h p
    let B := chartLinear a L p K
    let d := b.symm.toOpenPartialHomeomorph.transHomeomorph B.toHomeomorph
    let c := GenomeAtlas.chart a d
    have hd : d ∈ IsManifold.maximalAtlas I ∞ M := by
      apply d.mem_maximalAtlas_of_contMDiffOn
      · exact B.contDiff.contMDiff.comp_contMDiffOn b.contMDiffOn_invFun
      · exact b.contMDiffOn_toFun.comp B.symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
    have hc : c ∈ S.smoothStructure.val := by
      rw [hS]
      exact ⟨d, hd, rfl⟩
    have htarget (v : E) : chartCoords a L p K v ∈ c.target ↔ v ∈ b.source := by
      change B.symm ((GenomeAtlas.modelHomeomorph a).symm
        (GenomeAtlas.modelHomeomorph a (B v))) ∈ b.source ↔ _
      rw [Homeomorph.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
    have hinv (v : E) : c.symm (chartCoords a L p K v) = b v := by
      change b (B.symm ((GenomeAtlas.modelHomeomorph a).symm
        (GenomeAtlas.modelHomeomorph a (B v)))) = _
      rw [Homeomorph.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
    have hc' := (normal_chart_compare hS L hL hh hC hc htarget hinv).mp ⟨hr, hb, hz, hp, he⟩
    let t := Geo0702.geodesicReflection (riemannianGeodesicFamilyValue h) p K c
    have eqOn : EqOn t s b.target := by
      intro q hq
      have hv : b.symm q ∈ b.source := b.toPartialEquiv.map_target hq
      have hq' : b (b.symm q) = q := b.toPartialEquiv.right_inv hq
      calc
        t q = t (b (b.symm q)) := congrArg t hq'.symm
        _ = b (-(b.symm q)) := reflection_formula L hc' htarget hinv _ hv
        _ = s (b (b.symm q)) := (hs _ hv).symm
        _ = s q := congrArg s hq'
    have ⟨hmaps, hinvol, _, _⟩ := Geo0702.geodesicReflection_onNormalBall hc'
    have ⟨hst, hmt⟩ := (isometry_compare hS L hL hh b.open_target).mp
      ⟨hsmooth.congr eqOn, same_isometry b.open_target eqOn hmetric⟩
    exact ⟨K, r, c, hK, hc', hmaps, hinvol, hst, hmt⟩
  · rintro ⟨K, r, c, _, hc, _, _, hs, hm⟩
    have hcMem := hc.2.1
    rw [hS] at hcMem
    obtain ⟨d, hd, rfl⟩ := hcMem
    let c := GenomeAtlas.chart a d
    let B := chartLinear a L p K
    let b : PD :=
      { toPartialEquiv :=
          { toFun := d.symm ∘ B
            invFun := B.symm ∘ d
            source := B ⁻¹' d.target
            target := d.source
            map_source' := fun x hx => d.map_target hx
            map_target' := by
              intro x hx
              simpa only [mem_preimage, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
                using d.map_source hx
            left_inv' := by
              intro x hx
              simp only [Function.comp_apply, d.right_inv (show B x ∈ d.target from hx),
                ContinuousLinearEquiv.symm_apply_apply]
            right_inv' := by
              intro x hx
              simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply, d.left_inv hx] }
        open_source := d.open_target.preimage B.continuous
        open_target := d.open_source
        contMDiffOn_toFun := (contMDiffOn_symm_of_mem_maximalAtlas hd).comp
          B.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
        contMDiffOn_invFun := B.symm.contDiff.contMDiff.comp_contMDiffOn
          (contMDiffOn_of_mem_maximalAtlas hd) }
    have htarget (v : E) : chartCoords a L p K v ∈ c.target ↔ v ∈ b.source := by
      change (GenomeAtlas.modelHomeomorph a).symm (GenomeAtlas.modelHomeomorph a (B v)) ∈
        d.target ↔ B v ∈ d.target
      rw [Homeomorph.symm_apply_apply]
    have hinv (v : E) : c.symm (chartCoords a L p K v) = b v := by
      change d.symm ((GenomeAtlas.modelHomeomorph a).symm
        (GenomeAtlas.modelHomeomorph a (B v))) = d.symm (B v)
      rw [Homeomorph.symm_apply_apply]
    obtain ⟨hr, hb, hz, hp, he⟩ :=
      (normal_chart_compare hS L hL hh hC hc.2.1 htarget hinv).mpr hc
    let s := Geo0702.geodesicReflection (riemannianGeodesicFamilyValue h) p K c
    have ⟨hs', hm'⟩ := (isometry_compare hS L hL hh (s := s) b.open_target).mpr ⟨hs, hm⟩
    exact ⟨r, b, s, hr, hb, hz, hp, he, reflection_formula L hc htarget hinv, hs', hm'⟩

/-- Geodesic reflection is locally isometric at every point exactly when
the curvature of the Levi-Civita connection is parallel. -/
theorem criterion : criterionType := by
  intro E M _ _ _ _ _ _ _ _ g C R hC hR
  obtain ⟨a⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) a
  obtain ⟨L, F, D, e, hL, _, _, he, _, hComp⟩ := GenomeCurvature.comparison a S hS
  obtain ⟨R', hR'⟩ := hComp g C hC
  have eqR := hR'.unique R hR
  subst R
  have hgeo := Geo0702.Holonomy.LocalSymmetry.localSymmetry_iff_parallelCurvature
    (e g) (Specs.Geo0702.Holonomy.PartnerData.riemannianCurvatureValue (e g))
    (Geo0702.riemannianCurvature_spec (e g))
  exact (forall_congr' fun p => reflection_compare hS L hL (he g) hC p).trans
    (hgeo.trans hR'.parallel.symm)

end

end GeoEleven.LocalReflectionCriterion
