import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.NormalCoordinates
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.GeodesicBasic
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.LeviCivitaBasic
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LocalInverse
import Batteries.Tactic.OpenPrivate

open Set Filter
open scoped ContDiff Manifold Topology Bundle
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open SmoothManifolds.MaximalFlowData (CurveFamily flow flowDomain)
open P202.ConnectionData P202.ExponentialData
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.GeodesicDefs
open Specs.GeoEleven.GeodesicBasic Specs.GeoEleven.LeviCivitaBasic
open Specs.GeoEleven.GenomeMetrics Specs.GeoEleven.NormalCoordinates
open Specs.Geo0702.Core.Geodesics

namespace GeoEleven.NormalCoordinates

noncomputable section

set_option maxHeartbeats 1000000

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]

local notation "IE" => 𝓘(ℝ, E)
local notation "TM" => TangentBundle IE M
local notation "MetricData" => RiemannianMetricData (M := M) IE
local notation "Conn" => AffineConnectionValue (M := M) IE
local notation "Phase" => P202.GeodesicData.Phase

open private transferFamily transfer_maximal exponential_iff
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.GeodesicBasic

private theorem matchingGeodesicEquations {n : ℕ} (a : E ≃L[ℝ] Euclidean n)
    (S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M) (hS : GenomeAtlas.Matches a S) :
    ∃ (L : FiberComparison E S) (e : MetricData ≃ P202.MetricData.RiemannianMetric S),
      (∀ p, GenomeTangent.Evaluates p (L p)) ∧ (∀ g, PairingsAgree L g (e g)) ∧
      ∀ (g : MetricData) (C : Conn), IsLeviCivitaValue g C →
        ∀ (γ : ℝ → M) (V : (t : ℝ) → TangentSpace IE (γ t)) (s : Set ℝ), IsOpen s →
          (IsGeodesicOnValue C γ V s ↔
            P202.GeodesicData.IsGeodesicOn S (leviCivitaConnectionValue (e g)) s
              (fun t => ⟨γ t, L (γ t) (V t)⟩)) := by
  obtain ⟨L, F, A, e, hL, hF, hA, he, hLC⟩ := LeviCivitaBasic.canonicalComparison a S hS
  obtain ⟨K, H, D, hK, hH, hD, _, _, hgeo⟩ := GenomeCurveDerivative.comparison a S hS
  have hKL : K = L := by
    funext p
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    obtain ⟨r, hr⟩ := Quotient.exists_rep b.val
    exact (hK p v b r hr).trans (hL p v b r hr).symm
  subst K
  have hHF : H = F := by
    apply LinearEquiv.ext
    intro X
    apply Subtype.ext
    funext p
    exact (hH X p).trans (hF X p).symm
  subst H
  have hDA (C : Conn) : D C = A C := by
    apply P202.Geometry.LeviCivita.connection_ext
    intro X Y p
    obtain ⟨X', rfl⟩ := F.surjective X
    obtain ⟨Y', rfl⟩ := F.surjective Y
    exact congrArg (fun Z => Z.val p) ((hD C X' Y').symm.trans (hA C X' Y'))
  refine ⟨L, e, hL, he, fun g C hC γ V s hs => ?_⟩
  rw [← (hLC g C).mp hC, ← hDA C]
  exact hgeo C γ V s hs

omit [T2Space M] [SecondCountableTopology M] in
private theorem canonical_isMaximal {n : ℕ} {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M}
    (g : P202.MetricData.RiemannianMetric S) :
    P202.GeodesicData.IsMaximalFamily S (leviCivitaConnectionValue g)
      (riemannianGeodesicFamilyValue g) :=
  Classical.choose_spec (Geo0701.C0105.family_exists S (leviCivitaConnectionValue g))

/-- The two maximal geodesic families coincide on their full common time domain. -/
theorem canonicalFamily : canonicalFamilyType := by
  intro E M _ _ _ _ _ _ _ _ n a S hS
  obtain ⟨L, e, hL, he, hgeo⟩ := matchingGeodesicEquations a S hS
  refine ⟨L, e, hL, he, fun g C hC F hF w => ?_⟩
  let G := riemannianGeodesicFamilyValue (e g)
  let Q := GenomeTangent.totalEquiv (E := E) (S := S) L
  have hG := transfer_maximal L C (leviCivitaConnectionValue (e g))
    (hgeo g C hC) G (canonical_isMaximal (e g))
  obtain ⟨ht, hr⟩ := GeodesicBasic.maximal_unique C w (F.interval w)
    ((transferFamily L G).interval w) (F.curve w) ((transferFamily L G).curve w) (hF w) (hG w)
  refine ⟨ht, fun t ht' => ?_⟩
  exact (congrArg Q (hr ht')).trans (Q.apply_symm_apply _)

omit [T2Space M] [SecondCountableTopology M] [FiniteDimensional ℝ E] in
private theorem exp_compare {n : ℕ} {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M}
    (L : FiberComparison E S) (C : Conn) (F : CurveFamily (Phase S))
    (hF : IsMaximalFamilyValue C (transferFamily L F)) (p : M) (v : TangentSpace IE p) :
    (v ∈ geodesicExpDomainValue C p ↔ (⟨p, L p v⟩ : Phase S) ∈ exponentialDomain F) ∧
    ((⟨p, L p v⟩ : Phase S) ∈ exponentialDomain F →
      expAt C p v = fiberExponential F p (L p v)) := by
  have h : v ∈ geodesicExpDomainValue C p ↔
      (⟨p, L p v⟩ : Phase S) ∈ exponentialDomain F := by
    change (∃ q, GeodesicExponentialAtValue C p v q) ↔ _
    simp only [exponential_iff C (transferFamily L F) hF, exists_and_left, exists_eq', and_true]
    rfl
  refine ⟨h, fun hv => ?_⟩
  have hv' := h.mpr hv
  have hend := (exponential_iff C (transferFamily L F) hF p v _).mp (Classical.choose_spec hv')
  rw [expAt, dite_eq_left hv']
  exact hend.2.symm

/-- Each point has an open metric ball on which the fiber exponential is a diffeomorphism. -/
theorem normalBall : normalBallType := by
  intro E M _ _ _ _ _ _ _ _ g C hC p
  obtain ⟨a⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) a
  obtain ⟨L, e, _, he, hgeo⟩ := matchingGeodesicEquations a S hS
  let G := riemannianGeodesicFamilyValue (e g)
  let D := leviCivitaConnectionValue (e g)
  have hG : P202.GeodesicData.IsMaximalFamily S D G := canonical_isMaximal (e g)
  have hmax := transfer_maximal L C D (hgeo g C hC) G hG
  have hD : P202.LeviCivitaData.IsLeviCivita (e g) D :=
    Classical.choose_spec (Geo0701.C0103.exists_unique (e g)).exists
  obtain ⟨K, hK⟩ := Geo0701.C0106.orthonormal_exists S (e g) p
  obtain ⟨r, c, hr, hc, hp, hz, ht, hExp⟩ :=
    Geo0701.C0106.normal_chart_exists S (e g) D hD G hG p K hK
  rw [hS] at hc
  obtain ⟨d, hd, rfl⟩ := hc
  let J := tangentSpaceCastModel 𝓘(ℝ, E) p
  let B : E ≃L[ℝ] E := ((J.symm.toLinearEquiv.trans (L p)).trans
    (K.trans a.symm.toLinearEquiv)).toContinuousLinearEquiv
  let b : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞ :=
    { toPartialEquiv :=
        { toFun := d.symm ∘ B
          invFun := B.symm ∘ d
          source := B ⁻¹' d.target
          target := d.source
          map_source' := fun x hx => d.map_target hx
          map_target' := by intro x hx; simpa only [mem_preimage, Function.comp_apply,
            ContinuousLinearEquiv.apply_symm_apply] using d.map_source hx
          left_inv' := by
            intro x hx
            simp only [Function.comp_apply, d.right_inv (show B x ∈ d.target from hx),
              ContinuousLinearEquiv.symm_apply_apply]
          right_inv' := by intro x hx; simp only [Function.comp_apply,
            ContinuousLinearEquiv.apply_symm_apply, d.left_inv hx] }
      open_source := d.open_target.preimage B.continuous
      open_target := d.open_source
      contMDiffOn_toFun := (contMDiffOn_symm_of_mem_maximalAtlas hd).comp
        B.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
      contMDiffOn_invFun := B.symm.contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas hd) }
  have hmodel (v : E) : K.symm ((GenomeAtlas.modelHomeomorph a (B v)).val) = L p (J.symm v) := by
    change K.symm (a (a.symm (K (L p (J.symm v))))) = _
    simp
  have hradius (v : E) : P202.MetricData.tangentNorm (e g) p
      (K.symm (GenomeAtlas.modelHomeomorph a (B v)).val) =
      Real.sqrt (g.inner p (J.symm v) (J.symm v)) := by
    rw [hmodel, P202.MetricData.tangentNorm]
    exact congrArg Real.sqrt (he g p _ _)
  have hb (v : E) : v ∈ b.source ↔ v ∈ tangentBall g p r := by
    change B v ∈ d.target ↔ _
    let m := GenomeAtlas.modelHomeomorph a
    have hm : m (B v) ∈ (GenomeAtlas.chart a d).target ↔ B v ∈ d.target := by
      change m.symm (m (B v)) ∈ d.target ↔ _
      rw [m.symm_apply_apply]
    rw [← hm, ht]
    change _ < r ↔ _ < r
    rw [hradius]
  have hb0 : 0 ∈ b.source := (hb 0).mpr (by simpa [tangentBall] using hr)
  refine ⟨r, b, hr, Set.ext hb, hb0, ?_, ?_⟩
  · have hp' : p ∈ d.source := hp
    have hz' : d p = 0 := by
      apply a.injective
      rw [map_zero]
      exact hz
    change d.symm (B 0) = p
    rw [map_zero, ← hz', d.left_inv hp']
  · intro v hv
    let x := GenomeAtlas.modelHomeomorph a (B v)
    have hv' : P202.MetricData.tangentNorm (e g) p (K.symm x.val) < r :=
      (hradius v).trans_lt (show _ < r from (hb v).mp hv)
    obtain ⟨hdom, hval⟩ := hExp x hv'
    change (⟨p, K.symm x.val⟩ : Phase S) ∈ exponentialDomain G at hdom
    rw [show K.symm x.val = L p (J.symm v) from hmodel v] at hdom hval
    have h := exp_compare L C G hmax p (J.symm v)
    refine ⟨h.1.mpr hdom, ?_⟩
    change d.symm (B v) = _
    change fiberExponential G p (L p (J.symm v)) =
      d.symm ((GenomeAtlas.modelHomeomorph a).symm x) at hval
    rw [show (GenomeAtlas.modelHomeomorph a).symm x = B v from
      (GenomeAtlas.modelHomeomorph a).symm_apply_apply _] at hval
    exact hval.symm.trans (h.2 hdom).symm

private theorem moving_smooth (C : Conn) :
    IsOpen (expDomain C) ∧ ContMDiffOn (IE).tangent ((IE).prod IE) ∞ (movingExp C) (expDomain C) := by
  obtain ⟨F, hF, hOpen, _, hPos, _⟩ := GeodesicBasic.family_exists C
  let atOne : TM → ℝ × TM := fun w => (1, w)
  have hTime : ContMDiff (IE).tangent (𝓘(ℝ).prod (IE).tangent) ∞ atOne :=
    contMDiff_const.prodMk contMDiff_id
  have hdom (w : TM) : w ∈ expDomain C ↔ atOne w ∈ flowDomain F := by
    cases w with
    | mk p v =>
      change (∃ q, GeodesicExponentialAtValue C p v q) ↔ _
      simp only [exponential_iff C F hF, exists_and_left, exists_eq', and_true]
      rfl
  refine ⟨?_, (Bundle.contMDiff_proj (TangentSpace IE : M → Type _)).contMDiffOn.prodMk ?_⟩
  · have heq : expDomain C = atOne ⁻¹' flowDomain F := Set.ext hdom
    rw [heq]
    exact hOpen.preimage hTime.continuous
  · apply ContMDiffOn.congr (hPos.comp hTime.contMDiffOn (fun w hw => (hdom w).mp hw))
    rintro ⟨p, v⟩ hw
    have hv : v ∈ geodesicExpDomainValue C p := hw
    rw [expAt, dite_eq_left hv]
    exact ((exponential_iff C F hF p v _).mp (Classical.choose_spec hv)).2.symm

open private eval_of_coordinates from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeTangent

omit [T2Space M] [SecondCountableTopology M] [FiniteDimensional ℝ E] in
private theorem chart_deriv_self (p : M) :
    mfderiv IE IE (chartAt E p) p = ContinuousLinearMap.id ℝ E :=
  (hasMFDerivAt_extChartAt (I := IE) (mem_chart_source E p)).mfderiv.symm.trans
    (mfderiv_extChartAt_self (I := IE))

private theorem zero_and_derivative (g : MetricData) (C : Conn)
    (hC : IsLeviCivitaValue g C) (p : M) :
    (⟨p, 0⟩ : TM) ∈ expDomain C ∧ expAt C p 0 = p ∧
    HasFDerivAt (fun v : E => chartAt E p (expAt C p ((tangentSpaceCastModel IE p).symm v)))
      (ContinuousLinearMap.id ℝ E) 0 := by
  obtain ⟨a⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) a
  obtain ⟨L, e, hL, _, hgeo⟩ := matchingGeodesicEquations a S hS
  let G := riemannianGeodesicFamilyValue (e g)
  let D := leviCivitaConnectionValue (e g)
  have hG : P202.GeodesicData.IsMaximalFamily S D G := canonical_isMaximal (e g)
  have hmax := transfer_maximal L C D (hgeo g C hC) G hG
  obtain ⟨h0, hzero⟩ := Geo0701.C0106.zero_section S D G hG p
  have h0' : (⟨p, L p 0⟩ : Phase S) ∈ exponentialDomain G := by simpa only [map_zero] using h0
  have h := exp_compare L C G hmax p 0
  have hp0 : expAt C p 0 = p := (h.2 h0').trans (by simpa only [map_zero] using hzero)
  refine ⟨h.1.mpr h0', hp0, ?_⟩
  let c := chartAt E p
  let d := GenomeAtlas.chart a c
  have hc := IsManifold.chart_mem_maximalAtlas (I := IE) (n := ∞) p
  have hd : d ∈ S.smoothStructure.val := by rw [hS]; exact ⟨c, hc, rfl⟩
  have hp : p ∈ c.source := mem_chart_source E p
  let K := (P202.MetricData.tangentStructure S).fiberCoordinates.equiv d hd p hp
  have hk : ∀ v : E, K (L p ((tangentSpaceCastModel IE p).symm v)) = a v := by
    intro v
    rw [← K.apply_symm_apply (a v)]
    congr 1
    obtain ⟨xs, hxs, hxsCoord⟩ :=
      (P202.MetricData.tangentStructure S).fiberCoordinates.isCoordinates d hd p hp
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    obtain ⟨r, hr⟩ := Quotient.exists_rep b.val
    have hder : mfderiv IE IE c p = ContinuousLinearMap.id ℝ E := chart_deriv_self p
    have hev := eval_of_coordinates a S hS c hc p hp K ⟨xs, hxs, hxsCoord⟩
      ((tangentSpaceCastModel IE p).symm v) b r hr
    rw [hder] at hev
    exact (hL p _ b r hr).trans hev.symm
  have hder := Geo0701.C0106.derivative_zero S D G hG p d hd hp
  change HasFDerivAt (fun x : Euclidean _ => (d (fiberExponential G p (K.symm x))).val)
    (ContinuousLinearMap.id ℝ _) 0 at hder
  have hder' : HasFDerivAt
      (fun x : Euclidean _ => (d (fiberExponential G p (K.symm x))).val)
      (ContinuousLinearMap.id ℝ _) (a (0 : E)) := by
    rwa [map_zero]
  have hin := hder'.comp (0 : E) a.hasFDerivAt
  have hout := a.symm.hasFDerivAt.comp 0 hin
  have hcomp : a.symm.toContinuousLinearMap ∘L
      (ContinuousLinearMap.id ℝ _ ∘L a.toContinuousLinearMap) =
      ContinuousLinearMap.id ℝ E := by ext v; simp
  rw [hcomp] at hout
  obtain ⟨ho, _⟩ := moving_smooth C
  have hmk : ContinuousAt (fun v : E => (⟨p, (tangentSpaceCastModel IE p).symm v⟩ : TM)) 0 :=
    ((FiberBundle.continuous_totalSpaceMk E (TangentSpace IE) p).comp (tangentSpaceCastModel IE p).symm.continuous).continuousAt
  have hevent : ∀ᶠ v : E in 𝓝 0, (⟨p, (tangentSpaceCastModel IE p).symm v⟩ : TM) ∈ expDomain C := by
    apply hmk
    simpa only [map_zero] using ho.mem_nhds (show (⟨p, 0⟩ : TM) ∈ expDomain C from h.1.mpr h0')
  apply hout.congr_of_eventuallyEq
  filter_upwards [hevent] with v hv
  have hl : K.symm (a v) = L p ((tangentSpaceCastModel IE p).symm v) := by rw [← hk, K.symm_apply_apply]
  have hv' := exp_compare L C G hmax p ((tangentSpaceCastModel IE p).symm v)
  change c (expAt C p ((tangentSpaceCastModel IE p).symm v)) =
    a.symm (a (c (fiberExponential G p (K.symm (a v)))))
  rw [hl, hv'.2 (hv'.1.mp hv), a.symm_apply_apply]

open private modelLocalInverse smoothChart from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LocalInverse

private theorem moving_partialDiffeomorph (g : MetricData) (C : Conn)
    (hC : IsLeviCivitaValue g C) (p : M) :
    ∃ b : PartialDiffeomorph (IE).tangent ((IE).prod IE) TM (M × M) ∞,
      (⟨p, 0⟩ : TM) ∈ b.source ∧ b ⟨p, 0⟩ = (p, p) ∧
      b.source ⊆ expDomain C ∧ EqOn b (movingExp C) b.source := by
  have hTM : IsManifold (IE).tangent ∞ TM := inferInstance
  have hMM : IsManifold ((IE).prod IE) ∞ (M × M) := inferInstance
  let : ChartedSpace (E × E) TM := inferInstanceAs (ChartedSpace (ModelProd E E) TM)
  let : ChartedSpace (E × E) (M × M) := inferInstanceAs (ChartedSpace (ModelProd E E) (M × M))
  let w : TM := ⟨p, 0⟩
  let c := chartAt E p
  let k := chartAt (E × E) w
  let d := chartAt (E × E) (p, p)
  let f := movingExp C
  let i : E → TM := fun v => ⟨p, (tangentSpaceCastModel IE p).symm v⟩
  let φ : E × E → E × E := d ∘ f ∘ k.symm
  obtain ⟨hw, hzero, hder⟩ := zero_and_derivative g C hC p
  have hf0 : f w = (p, p) := Prod.ext rfl hzero
  have hd : d = c.prod c := rfl
  have hchart (v : E) : k (i v) = (c p, v) := by
    have h := congrArg (Bundle.TotalSpace.toProd E E)
      (tangentMap_chart (I := IE) (p := w) (q := i v) (mem_chart_source E p))
    rw [Equiv.apply_symm_apply] at h
    change (c p, mfderiv IE IE c p ((tangentSpaceCastModel IE p).symm v)) = k (i v) at h
    rw [chart_deriv_self p] at h
    exact h.symm
  have hx : k w = (c p, 0) := by simpa only [i, map_zero] using hchart 0
  have hsymm (v : E) : k.symm (c p, v) = i v := by
    rw [← hchart, k.left_inv ((TangentBundle.mem_chart_source_iff (i v) w).mpr
      (mem_chart_source E p))]
  obtain ⟨hopen, hsm⟩ := moving_smooth C
  let U := k.target ∩ k.symm ⁻¹' expDomain C ∩ (f ∘ k.symm) ⁻¹' d.source
  have hU₀ : IsOpen (k.target ∩ k.symm ⁻¹' expDomain C) :=
    k.continuousOn_symm.isOpen_inter_preimage k.open_target hopen
  have hU : IsOpen U :=
    (hsm.continuousOn.comp (k.continuousOn_symm.mono inter_subset_left) inter_subset_right)
      |>.isOpen_inter_preimage hU₀ d.open_source
  have hwk : w ∈ k.source := mem_chart_source _ _
  have hkw : k w ∈ U := by
    refine ⟨⟨k.map_source hwk, ?_⟩, ?_⟩
    · change k.symm (k w) ∈ expDomain C
      rwa [k.left_inv hwk]
    · change f (k.symm (k w)) ∈ d.source
      rw [k.left_inv hwk, hf0]
      exact mem_chart_source _ _
  have hModel : 𝓘(ℝ, E × E) = (IE).prod IE := modelWithCornersSelf_prod
  have hTangent : 𝓘(ℝ, E × E) = (IE).tangent := modelWithCornersSelf_prod
  have : IsManifold 𝓘(ℝ, E × E) ∞ TM := by rw [hTangent]; exact hTM
  have : IsManifold 𝓘(ℝ, E × E) ∞ (M × M) := by rw [hModel]; exact hMM
  have hφ : ContDiffOn ℝ ∞ φ U := by
    apply ContMDiffOn.contDiffOn
    have hs : ContMDiffOn 𝓘(ℝ, E × E) 𝓘(ℝ, E × E) ∞ f (expDomain C) := by
      rwa [hTangent]
    exact (contMDiffOn_chart (I := 𝓘(ℝ, E × E)) (x := (p, p))).comp
      (hs.comp ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E × E)) (x := w)).mono
        (fun _ hz => hz.1.1)) (fun _ hz => hz.1.2))
      (fun _ hz => hz.2)
  let A := fderiv ℝ φ (k w)
  have hA : HasFDerivAt φ A (k w) :=
    ((hφ.contDiffAt (hU.mem_nhds hkw)).differentiableAt (by simp)).hasFDerivAt
  -- The first block preserves the base coordinate. The second block is
  -- the identity on vertical vectors, which determines the kernel.
  have hfst : (ContinuousLinearMap.fst ℝ E E).comp A = ContinuousLinearMap.fst ℝ E E := by
    have hf' := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp (k w) hA
    have heq : (fun u : E × E => u.1) =ᶠ[𝓝 (k w)] (fun u => (φ u).1) := by
      filter_upwards [k.open_target.mem_nhds (k.map_source hwk)] with u hu
      change u.1 = (d (f (k.symm u))).1
      rw [hd]
      have eq := congrArg Prod.fst (k.right_inv hu)
      exact eq.symm
    exact (hf'.congr_of_eventuallyEq heq).unique (ContinuousLinearMap.fst ℝ E E).hasFDerivAt
  have hInr : A.comp (ContinuousLinearMap.inr ℝ E E) = ContinuousLinearMap.inr ℝ E E := by
    have hin : HasFDerivAt (fun v : E => (c p, v)) (ContinuousLinearMap.inr ℝ E E) 0 :=
      (hasFDerivAt_const (c p) (0 : E)).prodMk (hasFDerivAt_id (0 : E))
    have hv : HasFDerivAt (fun v : E => (c p, c (expAt C p ((tangentSpaceCastModel IE p).symm v))))
        (ContinuousLinearMap.inr ℝ E E) 0 := (hasFDerivAt_const (c p) (0 : E)).prodMk hder
    have hA' := hx ▸ hA
    have hv' : HasFDerivAt (fun v : E => φ (c p, v)) (ContinuousLinearMap.inr ℝ E E) 0 := by
      convert hv using 1
      funext v
      change d (f (k.symm (c p, v))) = _
      rw [hsymm, hd]
      rfl
    exact (hA'.comp 0 hin).unique hv'
  have hInj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro v hv
    have h1 : v.1 = 0 := by
      have h := congrArg (fun B : (E × E) →L[ℝ] E => B v) hfst
      change (A v).1 = v.1 at h
      simpa only [hv, Prod.fst_zero] using h.symm
    have h2 := congrArg (fun B : E →L[ℝ] (E × E) => B v.2) hInr
    change A (0, v.2) = (0, v.2) at h2
    rw [← h1, Prod.eta, hv] at h2
    exact h2.symm
  obtain ⟨j, hj, hjU, hjf, hji⟩ := modelLocalInverse hU hkw hφ
    ⟨hInj, LinearMap.surjective_of_injective (f := A.toLinearMap) hInj⟩
  let j' : PartialDiffeomorph 𝓘(ℝ, E × E) 𝓘(ℝ, E × E) (E × E) (E × E) ∞ :=
    { toPartialEquiv := j.toPartialEquiv
      open_source := j.open_source
      open_target := j.open_target
      contMDiffOn_toFun := by
        change ContMDiffOn _ _ ∞ (j : E × E → E × E) j.source
        rw [hjf]
        exact (hφ.mono hjU).contMDiffOn
      contMDiffOn_invFun := hji.contMDiffOn }
  let b₀ := ((smoothChart w).trans j').trans (smoothChart (p, p)).symm
  let b : PartialDiffeomorph (IE).tangent ((IE).prod IE) TM (M × M) ∞ :=
    { toPartialEquiv := b₀.toPartialEquiv
      open_source := b₀.open_source
      open_target := b₀.open_target
      contMDiffOn_toFun := by rw [← hTangent, ← hModel]; exact b₀.contMDiffOn_toFun
      contMDiffOn_invFun := by rw [← hTangent, ← hModel]; exact b₀.contMDiffOn_invFun }
  have hj_apply (y : TM) (hy : y ∈ k.source) : j (k y) = d (f y) := by
    rw [hjf]
    change d (f (k.symm (k y))) = _
    rw [k.left_inv hy]
  have hsource : w ∈ b.source := by
    refine ⟨⟨hwk, hj⟩, ?_⟩
    change j (k w) ∈ d.target
    rw [hj_apply w hwk, hf0]
    exact d.map_source (mem_chart_source _ _)
  have hmaps (y : TM) (hy : y ∈ b.source) : y ∈ expDomain C ∧ b y = f y := by
    have hyk : y ∈ k.source := hy.1.1
    have hyU : k y ∈ U := hjU hy.1.2
    have h1 : k.symm (k y) ∈ expDomain C := hyU.1.2
    have h2 : f (k.symm (k y)) ∈ d.source := hyU.2
    rw [k.left_inv hyk] at h1 h2
    refine ⟨h1, ?_⟩
    change d.symm (j (k y)) = f y
    rw [hj_apply y hyk, d.left_inv h2]
  exact ⟨b, hsource, (hmaps w hsource).2.trans hf0, fun y hy => (hmaps y hy).1,
    fun y hy => (hmaps y hy).2⟩

omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
private theorem bilinear_ball_mem_nhds (a : E →L[ℝ] E →L[ℝ] ℝ) {r : ℝ} (hr : 0 < r) :
    {b | ‖b - a‖ < r} ∈ 𝓝 a := by
  have h : Metric.ball a r ∈ 𝓝 a := Metric.ball_mem_nhds a hr
  refine Filter.mem_of_superset h ?_
  intro b hb
  have heq : dist b a = ‖b - a‖ := dist_eq_norm b a
  change ‖b - a‖ < r
  rw [← heq]
  exact hb

omit [T2Space M] [SecondCountableTopology M] in
private theorem uniformBallInOpen (g : MetricData) (p : M) {W : Set TM}
    (hW : IsOpen W) (hpW : (⟨p, 0⟩ : TM) ∈ W) :
    ∃ (U : Set M) (r : ℝ), IsOpen U ∧ p ∈ U ∧ 0 < r ∧
      ∀ q ∈ U, ∀ v ∈ tangentBall g q r, (⟨q, (tangentSpaceCastModel IE q).symm v⟩ : TM) ∈ W := by
  let T := trivializationAt E (TangentSpace IE) p
  have hp : p ∈ T.baseSet := mem_baseSet_trivializationAt E (TangentSpace IE) p
  have htarget (x : M × E) : x ∈ T.toOpenPartialHomeomorph.target ↔ x.1 ∈ T.baseSet := by
    change x ∈ T.target ↔ _
    rw [T.target_eq]
    simp
  have hzero : T.toOpenPartialHomeomorph.symm (p, (0 : E)) = (⟨p, 0⟩ : TM) := by
    rw [T.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) p hp, map_zero]
  have hnear : T.toOpenPartialHomeomorph.symm ⁻¹' W ∈ 𝓝 (p, (0 : E)) :=
    (T.toOpenPartialHomeomorph.symm.continuousAt ((htarget _).mpr hp))
      (hW.mem_nhds (hzero.symm ▸ hpW))
  obtain ⟨V, hV, B, hB, hVB⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.mp hB
  let A := TangentBilinearForm.inFrame g.inner p
  have hA : ContinuousAt A p := (g.smooth p).continuousAt
  have hform (q : M) (hq : q ∈ T.baseSet) (x : E) :
      A q x x = g.inner q ((T.continuousLinearEquivAt ℝ q hq).symm x)
        ((T.continuousLinearEquivAt ℝ q hq).symm x) := by
    change g.inner q (T.symmL ℝ q x) (T.symmL ℝ q x) = _
    rw [T.symm_continuousLinearEquivAt_eq]
  let S := Metric.sphere (0 : E) 1
  have hsphere (x : E) : x ∈ S ↔ ‖x‖ = 1 := by simp [S]
  -- Compactness of the unit sphere bounds the form below at the center.
  -- Continuity in operator norm makes that bound uniform nearby.
  have hnorm : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, δ ≤ A p x x := by
    by_cases hS : S.Nonempty
    · have hcont : Continuous (fun x : E => A p x x) :=
        (A p).continuous.clm_apply continuous_id
      obtain ⟨x, hx, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hS hcont.continuousOn
      refine ⟨A p x x, ?_, fun y hy => hmin hy⟩
      rw [hform p hp]
      apply g.pos p
      intro h
      have hx0 := (T.continuousLinearEquivAt ℝ p hp).symm.injective
        (h.trans (map_zero _).symm)
      simpa [hx0] using (hsphere x).mp hx
    · exact ⟨1, zero_lt_one, fun x hx => (hS ⟨x, hx⟩).elim⟩
  obtain ⟨δ, hδ, hδmin⟩ := hnorm
  have hclose : ∀ᶠ q in 𝓝 p, ‖A q - A p‖ < δ / 2 := by
    exact hA (bilinear_ball_mem_nhds (A p) (half_pos hδ))
  obtain ⟨U, hU, hoU, hpU⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem hV (T.open_baseSet.mem_nhds hp)) hclose :
      (V ∩ T.baseSet) ∩ {q | ‖A q - A p‖ < δ / 2} ∈ 𝓝 p)
  let r := Real.sqrt ((δ / 2) * ε ^ 2)
  have hrarg : 0 < (δ / 2) * ε ^ 2 := mul_pos (half_pos hδ) (pow_pos hε 2)
  refine ⟨U, r, hoU, hpU, Real.sqrt_pos.2 hrarg, ?_⟩
  intro q hq v hv
  have hqB := (hU hq).1.2
  let L := T.continuousLinearEquivAt ℝ q hqB
  let x := L ((tangentSpaceCastModel IE q).symm v)
  have hval : Real.sqrt (A q x x) < r := by
    rw [hform q hqB]
    change Real.sqrt (g.inner q (L.symm x) (L.symm x)) < r
    rw [L.symm_apply_apply]
    exact hv
  have hxε : ‖x‖ < ε := by
    by_contra! hx
    have hx0 : 0 < ‖x‖ := hε.trans_le hx
    let y := ‖x‖⁻¹ • x
    have hy : ‖y‖ = 1 := by simp [y, norm_smul, ne_of_gt hx0]
    have hyx : ‖x‖ • y = x := by simp [y, smul_smul, ne_of_gt hx0]
    have hdiff := ((A q - A p) y).le_opNorm y
    have hdiff' := (A q - A p).le_opNorm y
    rw [hy, mul_one] at hdiff hdiff'
    have hless : ‖A q y y - A p y y‖ < δ / 2 := by
      exact (hdiff.trans hdiff').trans_lt (hU hq).2
    have hylow : δ / 2 ≤ A q y y := by
      have hpmin := hδmin y ((hsphere y).mpr hy)
      rw [Real.norm_eq_abs, abs_lt] at hless
      linarith
    have hscale : A q x x = ‖x‖ ^ 2 * A q y y := by
      conv_lhs => rw [← hyx]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    have hlow : (δ / 2) * ε ^ 2 ≤ A q x x := by
      rw [hscale]
      calc
        (δ / 2) * ε ^ 2 ≤ (δ / 2) * ‖x‖ ^ 2 := by gcongr
        _ ≤ ‖x‖ ^ 2 * A q y y := by rw [mul_comm (δ / 2)]; gcongr
    exact (not_lt_of_ge (Real.sqrt_le_sqrt hlow)) hval
  have hW' := hVB (show (q, x) ∈ V ×ˢ B from
    ⟨(hU hq).1.1, hεB (by simpa [Metric.mem_ball, dist_zero_right] using hxε)⟩)
  change T.toOpenPartialHomeomorph.symm (q, x) ∈ W at hW'
  rw [T.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) q hqB] at hW'
  change (⟨q, L.symm (L ((tangentSpaceCastModel IE q).symm v))⟩ : TM) ∈ W at hW'
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hW'

/-- The moving exponential is locally invertible on a common ball for nearby centers. -/
theorem movingInverse : movingInverseType := by
  intro E M _ _ _ _ _ _ _ _ g C hC p
  obtain ⟨b, hp, hbp, hsub, hEq⟩ := moving_partialDiffeomorph g C hC p
  obtain ⟨U, r, hU, hpU, hr, hballs⟩ := uniformBallInOpen g p b.open_source hp
  exact ⟨b, U, r, hU, hpU, hr, hp, hbp, hsub, hEq, hballs⟩

end
end GeoEleven.NormalCoordinates
