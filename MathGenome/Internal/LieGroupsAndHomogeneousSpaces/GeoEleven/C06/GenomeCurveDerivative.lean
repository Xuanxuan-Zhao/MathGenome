import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.GenomeCurveDerivative
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.GeodesicDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.AffineFrames
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0105
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Batteries.Tactic.OpenPrivate

open Set Filter Module
open scoped ContDiff Manifold Topology
open Specs.GeoEleven.GenomeCurveDerivative
open Specs.GeoEleven.GeodesicDefs Specs.GeoEleven.AffineDefs
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open P202.ConnectionData P202.MetricData

namespace GeoEleven.GenomeCurveDerivative

set_option backward.isDefEq.respectTransparency false

theorem restrict : restrictType := by
  intro E H M _ _ _ _ _ I _ _ C γ V s r t D hrs h
  obtain ⟨w, ⟨A, hA, hAw⟩, U, b, hb, hU, ht, dv, hdv, heq⟩ := h
  exact ⟨w, ⟨A, hA.mono hrs, hAw⟩, U, b, hb, hU, ht, dv,
    fun i => (hdv i).mono hrs, heq⟩

theorem openDomain : openDomainType := by
  intro E H M _ _ _ _ _ I _ _ C γ V s t D hs
  constructor
  · rintro ⟨w, ⟨A, hA, hAw⟩, U, b, hb, hU, ht, dv, hdv, heq⟩
    exact ⟨w, ⟨A, (hA.hasMFDerivAt hs).hasMFDerivWithinAt, hAw⟩, U, b, hb, hU, ht, dv,
      fun i => ((hdv i).hasDerivAt hs).hasDerivWithinAt, heq⟩
  · exact restrict C (subset_univ s)

theorem reparam : reparamType := by
  intro E H M _ _ _ _ _ I _ _ C γ V s r t φ k D h hφ hmaps
  obtain ⟨w, ⟨A, hA, hAw⟩, U, b, hb, hU, ht, dv, hdv, rfl⟩ := h
  let B : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ) (φ t) :=
    ContinuousLinearMap.toSpanSingleton ℝ k
  have hB : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) φ r t B :=
    hφ.hasFDerivWithinAt.hasMFDerivWithinAt
  refine ⟨k • w, ⟨A.comp B, hA.comp t hB hmaps, ?_⟩, U, b, hb, hU, ht,
    fun i => k * dv i, ?_, ?_⟩
  · change A ((1 : ℝ) • k) = k • w
    have heq : A (k • (tangentSpaceCastModel 𝓘(ℝ) (φ t)).symm (1 : ℝ)) = k • w := by
      rw [map_smul, hAw]
    change A ((k : ℝ) • (1 : ℝ)) = k • w at heq
    simpa [smul_eq_mul] using heq
  · intro i
    simpa only [Function.comp_def, mul_comm] using (hdv i).comp t hφ hmaps
  · simp only [frameDerivativeValue, Finset.smul_sum, smul_add, smul_smul, map_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) rfl ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply]
    congr 1
    ring

theorem solutionSmooth : solutionSmoothType := by
  intro n M _ S C F hF w t ht
  have h := (Geo0701.C0105.domain_open_smooth S C F hF).2 (t, w) ht
  let f : ℝ → ℝ × P202.GeodesicData.Phase S := fun z => (z, w)
  have hf : ContinuousAt f t := continuousAt_id.prodMk continuousAt_const
  have hcont := ContinuousAt.comp (f := f) h.1.1 hf
  refine ⟨hcont, ?_⟩
  intro d hd hwd
  obtain ⟨e, he, hw⟩ := (P202.GeodesicData.phaseManifold S).smoothStructure.property.1.1 w
  obtain ⟨U, hU, hpt, G, hG, heq⟩ := h.1.2 e he d hd hw hwd
  have hs : ContDiffAt ℝ ∞ (fun z : ℝ => (z, (e w).val)) t :=
    contDiffAt_id.prodMk contDiffAt_const
  exact ((hG.contDiffAt (hU.mem_nhds hpt)).comp t hs).congr_of_eventuallyEq
    (heq.comp_tendsto hf).symm

section Matching

open GeoEleven.GenomeAtlas GeoEleven.GenomeTangent
open SmoothManifolds.SectionExtension
open SmoothManifolds.BundleData
open P202.Geometry.CurveCovariantDerivative (coefficientsAlong_of_mem)
open P202.CurveConnectionData
open private eval_of_coordinates from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeTangent

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {n : ℕ} {a : E ≃L[ℝ] Euclidean n} {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M}

local notation "IE" => 𝓘(ℝ, E)
local notation "TS" => SmoothManifolds.TangentData.TangentSpace

private theorem velocity_iff (hS : Matches a S)
    (L : ∀ p : M, TangentSpace IE p ≃ₗ[ℝ] TS S p)
    (hL : ∀ p, Evaluates p (L p)) {γ : ℝ → M} {s : Set ℝ} {t : ℝ} (ht : t ∈ s)
    (v : TangentSpace IE (γ t)) :
    HasCurveVelocityWithinAtValue γ s t v ↔ HasVelocityWithinAt S γ s t (L (γ t) v) := by
  let p := γ t
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas IE ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source E p
  have he : chart a c ∈ S.smoothStructure.val := hS.symm ▸ mem_image_of_mem _ hc
  let K := (tangentStructure S).fiberCoordinates.equiv (chart a c) he p hp
  have hkv : K (L p v) = a v := by
    have hid : mfderiv IE IE c p = ContinuousLinearMap.id ℝ E :=
      mfderiv_extChartAt_self (I := IE) (x := p)
    have h := eval_of_coordinates a S hS c hc p hp K
      ((tangentStructure S).fiberCoordinates.isCoordinates _ _ _ _) v
    rw [hid] at h
    have hh : L p v = K.symm (a v) := by
      apply Subtype.ext
      apply LinearMap.ext
      intro g
      have hex : ∃ f, Germ.ofFun f = g.val := g.val.inductionOn fun f => ⟨f, rfl⟩
      obtain ⟨f, hf⟩ := hex
      exact (hL p v g f hf).trans (h g f hf).symm
    rw [hh, LinearEquiv.apply_symm_apply]
  constructor
  · rintro ⟨B, hB, hval⟩
    refine ⟨hB.1, chart a c, he, hp, ?_⟩
    change HasDerivWithinAt (fun z => a (c (γ z))) (K (L p v)) s t
    rw [hkv, ← hval]
    let B₀ : ℝ →L[ℝ] E := (tangentSpaceCastModel IE p).toContinuousLinearMap ∘L
      B ∘L (tangentSpaceCastModel 𝓘(ℝ) t).symm.toContinuousLinearMap
    have hcoord : HasFDerivWithinAt (fun z => c (γ z)) B₀ s t := by
      simpa only [mfld_simps, writtenInExtChartAt, Function.comp_def] using hB.2
    exact a.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hcoord.hasDerivWithinAt
  · intro h
    have hh := P202.Geometry.CurveCovariantDerivative.velocity_coordinates h ht (chart a c) he hp
    change HasDerivWithinAt (fun z => a (c (γ z))) (K (L p v)) s t at hh
    rw [hkv] at hh
    have hcoord : HasDerivWithinAt (fun z => c (γ z)) v s t := by
      have h' := a.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hh
      change HasDerivWithinAt (fun z => a.symm (a (c (γ z)))) (a.symm (a (v : E))) s t at h'
      have heq : a.symm (a (v : E)) = (v : E) := a.symm_apply_apply _
      rw [heq] at h'
      exact h'.congr_of_eventuallyEq_of_mem
        (Eventually.of_forall fun z => (a.symm_apply_apply (c (γ z))).symm) ht
    let B : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace IE p :=
      (tangentSpaceCastModel IE p).symm.toContinuousLinearMap ∘L
        (ContinuousLinearMap.toSpanSingleton ℝ (v : E)) ∘L
          (tangentSpaceCastModel 𝓘(ℝ) t).toContinuousLinearMap
    refine ⟨B, ⟨h.1, ?_⟩, ?_⟩
    · have heq : (tangentSpaceCastModel IE p).toContinuousLinearMap ∘L B ∘L
          (tangentSpaceCastModel 𝓘(ℝ) t).symm.toContinuousLinearMap =
          ContinuousLinearMap.toSpanSingleton ℝ (v : E) := by
        apply ContinuousLinearMap.ext
        intro z
        rfl
      simp only [mfld_simps, writtenInExtChartAt, Function.comp_def]
      change HasFDerivWithinAt (fun z => c (γ z))
        ((tangentSpaceCastModel IE p).toContinuousLinearMap ∘L B ∘L
          (tangentSpaceCastModel 𝓘(ℝ) t).symm.toContinuousLinearMap) s t
      rw [heq]
      exact hcoord.hasFDerivWithinAt
    · change (1 : ℝ) • v = v
      exact one_smul ℝ v

section Frames

variable [FiniteDimensional ℝ E]

variable {S₀ : SmoothManifolds.AtlasData.SmoothManifold (Module.finrank ℝ E) .euclidean M}
  (L : ∀ p : M, TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] TS S₀ p)
  (F : (SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)) ≃ₗ[ℝ] Field S₀)
  (hF : ∀ X p, (F X).val p = L p (X p))
  {U : Set M} {b : Fin (Module.finrank ℝ E) → (SmoothVectorFieldValue (M := M) 𝓘(ℝ, E))} (hb : IsSmoothTangentFrameOnValue b U)
  (hU : IsOpen U)

private noncomputable def transportFrame : LocalFrame (tangentBundle S₀) U hU where
  section_ i p := (F (b i)).val p.val
  basis p := (hb.toBasisAt p.property).map (L p.val)
  basis_eq p i := by simp [hF]
  smooth i := (restrictGlobalSection (F (b i)) U hU).property

omit [FiniteDimensional ℝ E] in
private theorem transportCoeff {γ : ℝ → M} {V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (γ t)}
    {s : Set ℝ} {t : ℝ} (hc : ContinuousWithinAt γ s t) (htU : γ t ∈ U) (i : Fin (Module.finrank ℝ E)) :
    (fun z => coefficientsAlong (transportFrame L F hF hb hU) γ (fun z => L (γ z) (V z)) z i)
      =ᶠ[𝓝[s] t] (fun z => hb.coeff i (γ z) (V z)) := by
  filter_upwards [hc.eventually (hU.mem_nhds htU)] with z hz
  change γ z ∈ U at hz
  rw [coefficientsAlong_of_mem _ _ _ _ hz]
  change ((hb.toBasisAt hz).map (L (γ z))).equivFun (L (γ z) (V z)) i = _
  rw [Basis.map_equivFun]
  simp [Basis.equivFun_apply, IsLocalFrameOn.coeff, hz]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 1000000 in
private theorem transportDerivative
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    (A : Connection (tangentBundle S₀))
    (hcov : ∀ (X Y : (SmoothVectorFieldValue (M := M) 𝓘(ℝ, E))), F (C.cov X Y) = A.cov (F X) (F Y))
    {γ : ℝ → M} (V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (γ t)) (t : ℝ) (hp : γ t ∈ U)
    (w : TangentSpace 𝓘(ℝ, E) (γ t)) (dv : Euclidean (Module.finrank ℝ E)) :
    L (γ t) (frameDerivativeValue C hb w (V t) dv) =
      P202.CurveConnectionData.frameDerivative A (transportFrame L F hF hb hU)
        γ (fun z => L (γ z) (V z)) t hp (L (γ t) w) dv := by
  classical
  let p : U := ⟨γ t, hp⟩
  let B := transportFrame L F hF hb hU
  let K := (B.basis p).equivFun
  let W : (SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)) := ∑ j, hb.coeff j p.val w • b j
  let u : Euclidean (Module.finrank ℝ E) := fun i => hb.coeff i p.val (V t)
  have evalSum (k : Fin (Module.finrank ℝ E) → SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)) :
      (∑ j, k j) p.val = ∑ j, k j p.val := by
    let ev := ContMDiffSection.coeAddHom 𝓘(ℝ, E) E ∞ (TangentSpace (M := M) 𝓘(ℝ, E))
    change ev (∑ j, k j) p.val = ∑ j, ev (k j) p.val
    rw [map_sum, Finset.sum_apply]
  have hW : W p.val = w := by
    let z : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x => if hx : x = p.val then hx ▸ w else 0
    have hz : z p.val = w := by simp [z]
    have h := hb.coeff_sum_eq z hp
    rw [hz] at h
    simpa [W, evalSum, ContMDiffSection.coe_smul] using h.symm
  have hu : coefficientsAlong B γ (fun z => L (γ z) (V z)) t = u := by
    rw [coefficientsAlong_of_mem _ _ _ _ hp]
    ext i
    change ((hb.toBasisAt hp).map (L p.val)).equivFun (L p.val (V t)) i = _
    rw [Basis.map_equivFun]
    simp [u, Basis.equivFun_apply, IsLocalFrameOn.coeff, hp, p]
  have hcol (i j : Fin (Module.finrank ℝ E)) :
      connectionMatrix A B p (L p.val w) i j = K (L p.val (C.cov W (b j) p.val)) i := by
    let g := totalSection (B.section_ j)
    have hg : ∀ᶠ y in 𝓝 p.val, g y = (F (b j)).val y := by
      filter_upwards [hU.mem_nhds p.property] with y hy
      exact totalSection_of_mem (B.section_ j) y hy
    have hh := P202.Geometry.ConnectionForms.pointDerivative_congr (tangentBundle S₀) A
      (F (b j)).val g p.val ⟨F (b j), Eventually.of_forall fun _ => rfl⟩ (hg.mono fun _ hy => hy.symm)
    change K (P202.Geometry.ConnectionForms.pointDerivative A g p.val (L p.val w)) i = _
    have hw' : (F W).val p.val = L p.val w := (hF W p.val).trans (congrArg (L p.val) hW)
    rw [← hh, ← hw',
      P202.Geometry.ConnectionForms.pointDerivative_global (tangentBundle S₀) A,
      ← hcov, hF]
  have hcovW (i : Fin (Module.finrank ℝ E)) : C.cov W (b i) p.val =
      ∑ j, hb.coeff j p.val w • C.cov (b j) (b i) p.val := by
    simp [W, map_sum, ContMDiffSection.coe_smul, evalSum]
  change L p.val (frameDerivativeValue C hb w (V t) dv) =
    K.symm (dv + (connectionMatrix A B p (L p.val w)).mulVec
      (coefficientsAlong B γ (fun z => L (γ z) (V z)) t))
  rw [hu]
  have hKdv : K.symm dv = L p.val (∑ i, dv i • b i p.val) := by
    change (B.basis p).equivFun.symm dv = _
    rw [Basis.equivFun_symm_apply, map_sum]
    simp [B, transportFrame]
  have hmat : (connectionMatrix A B p (L p.val w)).mulVec u =
      K (∑ j, u j • L p.val (C.cov W (b j) p.val)) := by
    ext i
    simp [Matrix.mulVec, dotProduct, hcol, mul_comm, Finset.sum_apply]
  rw [hmat, map_add, hKdv, LinearEquiv.symm_apply_apply]
  simp only [frameDerivativeValue, Finset.sum_add_distrib, map_add, map_sum, map_smul,
    ← hcovW, u]

omit [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] in
private theorem genomeFrameFormula
    {γ : ℝ → M} {V : (z : ℝ) → TS S₀ (γ z)} {s : Set ℝ} {t : ℝ}
    (ht : t ∈ s) (hs : UniqueDiffWithinAt ℝ s t)
    (A : Connection (tangentBundle S₀)) (B : LocalFrame (tangentBundle S₀) U hU) (hp : γ t ∈ U)
    {w : TS S₀ (γ t)} (hw : HasVelocityWithinAt S₀ γ s t w)
    {dv : Euclidean (Module.finrank ℝ E)}
    (hdv : HasDerivWithinAt (coefficientsAlong B γ V) dv s t)
    {D : TS S₀ (γ t)} (hD : P202.CurveConnectionData.HasCovariantDerivativeWithinAt A γ V s t D) :
    D = P202.CurveConnectionData.frameDerivative A B γ V t hp w dv := by
  let f := coefficientsAlong B γ V
  let W := frameFieldAlong B γ f
  have heq : ∀ᶠ z in 𝓝[s] t, W z = V z := by
    filter_upwards [hw.1.eventually (hU.mem_nhds hp)] with z hz
    change γ z ∈ U at hz
    change frameFieldAlong B γ f z = V z
    unfold frameFieldAlong
    rw [dite_eq_left hz]
    change (B.basis ⟨γ z, hz⟩).equivFun.symm (coefficientsAlong B γ V z) = V z
    rw [coefficientsAlong_of_mem _ _ _ _ hz, LinearEquiv.symm_apply_apply]
  have hwD : P202.CurveConnectionData.HasCovariantDerivativeWithinAt A γ W s t D := by
    obtain ⟨v, hv, Q, hQ, c, hq, dc, hdc, hD⟩ := hD
    have hh : coefficientsAlong c γ W =ᶠ[𝓝[s] t] coefficientsAlong c γ V :=
      heq.mono fun z hz => by simp [coefficientsAlong, hz]
    refine ⟨v, hv, Q, hQ, c, hq, dc, hdc.congr_of_eventuallyEq_of_mem hh ht, ?_⟩
    simpa only [P202.CurveConnectionData.frameDerivative, hh.eq_of_nhdsWithin ht] using hD
  exact (P202.Geometry.CurveCovariantDerivative.covariantDerivativeWithin_eq A ht hs hwD).symm.trans
    (Geo0701.C0102.curve_frame_formula (tangentBundle S₀) A B ht hs hp hw hdv)

variable [T2Space M]

include hF in
private theorem derivative_iff
    {a₀ : E ≃L[ℝ] Euclidean (Module.finrank ℝ E)} (hS : Matches a₀ S₀)
    (hL : ∀ p, Evaluates p (L p))
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    (A : Connection (tangentBundle S₀))
    (hcov : ∀ (X Y : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)), F (C.cov X Y) = A.cov (F X) (F Y))
    {γ : ℝ → M} {V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (γ t)} {s : Set ℝ} {t : ℝ}
    (ht : t ∈ s) (hs : UniqueDiffWithinAt ℝ s t) (D : TangentSpace 𝓘(ℝ, E) (γ t)) :
    HasCovariantDerivativeWithinAtValue C γ V s t D ↔
      P202.CurveConnectionData.HasCovariantDerivativeWithinAt A γ
        (fun z => L (γ z) (V z)) s t (L (γ t) D) := by
  constructor
  · rintro ⟨w, hw, U, b, hb, hU, hp, dv, hdv, rfl⟩
    have hv := (velocity_iff hS L hL ht w).mp hw
    let B := transportFrame L F hF hb hU
    have hd : HasDerivWithinAt (coefficientsAlong B γ (fun z => L (γ z) (V z))) dv s t := by
      apply hasDerivWithinAt_pi.mpr
      intro i
      exact (hdv i).congr_of_eventuallyEq_of_mem (transportCoeff L F hF hb hU hv.1 hp i) ht
    exact ⟨L (γ t) w, hv, U, hU, B, hp, dv, hd,
      transportDerivative L F hF hb hU C A hcov V t hp w dv⟩
  · intro hD
    have hD' := hD
    obtain ⟨v, hv, _⟩ := hD'
    let w := (L (γ t)).symm v
    have heq : L (γ t) w = v := LinearEquiv.apply_symm_apply _ _
    have hvel : HasVelocityWithinAt S₀ γ s t (L (γ t) w) := heq.symm ▸ hv
    obtain ⟨U, b, hU, hp, hb⟩ := GeoEleven.exists_smoothTangentFrame (I := 𝓘(ℝ, E)) (γ t)
    let B := transportFrame L F hF hb hU
    obtain ⟨dv, hdv⟩ := P202.Geometry.CurveCovariantDerivative.exists_coefficients_deriv A ht hD B hp
    refine ⟨w, (velocity_iff hS L hL ht w).mpr hvel, U, b, hb, hU, hp, dv, ?_, ?_⟩
    · intro i
      exact ((hasDerivWithinAt_pi.mp hdv) i).congr_of_eventuallyEq_of_mem
        (transportCoeff L F hF hb hU hvel.1 hp i).symm ht
    · apply (L (γ t)).injective
      rw [transportDerivative L F hF hb hU C A hcov V t hp w dv]
      exact genomeFrameFormula hU ht hs A B hp hvel hdv hD

end Frames

end Matching

theorem comparison : comparisonType := by
  intro E M _ _ _ _ _ _ _ _ n a S hS
  have hn : Module.finrank ℝ E = n :=
    a.toLinearEquiv.finrank_eq.trans (by simp [Euclidean])
  subst n
  obtain ⟨L, F, A, hL, hF, hcov, _, _⟩ := GeoEleven.AffineFrames.mathlibFrames.{0, _, _} a S hS
  have hvel := fun γ s t v ht => velocity_iff hS L hL (γ := γ) (s := s) (t := t) ht v
  have hder := fun (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)) γ V s t D ht hs =>
    derivative_iff L F hF hS hL C (A C) (hcov C) (γ := γ) (V := V) (s := s) (t := t) ht hs D
  refine ⟨L, F, A, hL, hF, hcov, hvel, hder, ?_⟩
  intro C γ V s hs
  constructor
  · rintro ⟨hv, hD⟩ t ht
    have hnb := hs.mem_nhds ht
    obtain ⟨B, hB, hBV⟩ := hv t ht
    have h' : HasCurveVelocityWithinAtValue γ univ t (V t) :=
      ⟨B, (hB.hasMFDerivAt hnb).hasMFDerivWithinAt, hBV⟩
    refine ⟨(hvel γ univ t _ (mem_univ t)).mp h', ?_⟩
    simpa only [map_zero] using (hder C γ V univ t 0 (mem_univ t) uniqueDiffWithinAt_univ).mp
      ((openDomain C hnb).mp (hD t ht))
  · intro h
    refine ⟨?_, ?_⟩
    · intro t ht
      obtain ⟨B, hB, hBV⟩ := (hvel γ univ t _ (mem_univ t)).mpr (h t ht).1
      exact ⟨B, hB.mono (subset_univ s), hBV⟩
    · intro t ht
      apply (openDomain C (hs.mem_nhds ht)).mpr
      apply (hder C γ V univ t 0 (mem_univ t) uniqueDiffWithinAt_univ).mpr
      simpa only [map_zero] using (h t ht).2

theorem frameIndependent : frameIndependentType := by
  intro E M _ _ _ _ _ _ _ _ C γ V s t U W b c hb hc hU hW hp hq ht hs w dv dw hw hv hd
  obtain ⟨a⟩ := GeoEleven.GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GeoEleven.GenomeAtlas.toGenome (M := M) a
  obtain ⟨L, F, A, _, _, _, _, hcmp, _⟩ := comparison a S hS
  have h₁ := (hcmp C γ V s t _ ht hs).mp ⟨w, hw, U, b, hb, hU, hp, dv, hv, rfl⟩
  have h₂ := (hcmp C γ V s t _ ht hs).mp ⟨w, hw, W, c, hc, hW, hq, dw, hd, rfl⟩
  exact (L (γ t)).injective (P202.Geometry.CurveCovariantDerivative.covariantDerivative_unique
    (A C) ht hs h₁ h₂)

theorem integralAcceleration : integralAccelerationType := by
  classical
  intro E M _ _ _ _ _ _ _ _ C γ s t X ht hX
  by_cases hs : UniqueDiffWithinAt ℝ s t
  · obtain ⟨a⟩ := GeoEleven.GenomeAtlas.coordinates E
    obtain ⟨S, hS⟩ := GeoEleven.GenomeAtlas.toGenome (M := M) a
    obtain ⟨L, F, A, hL, hF, hcov, hvel, hcmp, _⟩ := comparison a S hS
    have hv := (hvel γ s t (X (γ t)) ht).mp hX
    rw [← hF] at hv
    have h := P202.Geometry.CurveCovariantDerivative.derivative_section_field (A C) (F X) (F X) ht hv
    rw [← hcov C X X, hF] at h
    apply (hcmp C γ (fun z => X (γ z)) s t _ ht hs).mpr
    simpa only [hF] using h
  · rw [uniqueDiffWithinAt_iff_accPt, accPt_principal_iff_nhdsWithin, not_neBot] at hs
    have hset : s = (s \ {t}) ∪ {t} := by
      symm
      exact sdiff_union_of_subset (singleton_subset_iff.mpr ht)
    have hnh : 𝓝[s] t = 𝓝[{t}] t := by
      conv_lhs => rw [hset]
      rw [nhdsWithin_union, hs, bot_sup_eq]
    obtain ⟨U, b, hU, hp, hb⟩ := GeoEleven.exists_smoothTangentFrame (I := 𝓘(ℝ, E)) (γ t)
    let v := X (γ t)
    let K := ∑ i, hb.coeff i (γ t) v •
      ∑ j, hb.coeff j (γ t) v • C.cov (b j) (b i) (γ t)
    let dv (i : Fin (Module.finrank ℝ E)) := hb.coeff i (γ t) (C.cov X X (γ t) - K)
    refine ⟨v, hX, U, b, hb, hU, hp, dv, ?_, ?_⟩
    · intro i
      apply HasDerivWithinAt.mono_of_mem_nhdsWithin (t := {t})
      · exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr HasFDerivWithinAt.singleton
      · rw [hnh]
        exact self_mem_nhdsWithin
    · have hex := hb.coeff_sum_eq
        (fun x => if hx : x = γ t then hx ▸ (C.cov X X (γ t) - K) else 0) hp
      have heq : C.cov X X (γ t) - K = ∑ i, dv i • b i (γ t) := by
        simpa [dv] using hex
      simp only [frameDerivativeValue, Finset.sum_add_distrib]
      change C.cov X X (γ t) = (∑ i, dv i • b i (γ t)) + K
      rw [← heq, sub_add_cancel]

end GeoEleven.GenomeCurveDerivative
