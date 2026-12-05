import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TensorLieDifferentiation
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FlowBracketDerivative
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothMixedTensors
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.TensorLieDerivative
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Lie differentiation of arbitrary smooth mixed tensors. -/
set_option autoImplicit false

namespace Geo06.TensorLieDifferentiation

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.BoundaryData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData SmoothManifolds.VectorFieldData
  SmoothManifolds.TensorData SmoothManifolds.TensorLieData SmoothManifolds.DifferentialData
open Specs.Geo06.TensorLieDifferentiation
open Specs.Geo06.MaximalSmoothFlow (CurveFamily IsMaximalFamily flow flowDomain)
open Specs.Geo06.FlowBracketDerivative (asMathGenomeFamily)
open Set Filter
open scoped Topology
universe u


theorem tensor_smooth_iff : tensor_smooth_iffType.{u} := SmoothManifolds.TensorLieDerivative.tensor_smooth_iff

theorem scalar_tensor : scalar_tensorType.{u} := SmoothManifolds.TensorLieDerivative.scalar_tensor

theorem scalar_tensor_unit : scalar_tensor_unitType.{u} := by
  intro n a M _ S f p
  simp [Specs.Geo06.SmoothMixedTensors.scalarTensorValue, scalarTensorField,
    SmoothManifolds.TensorData.pure, covariantEquiv, PiTensorProduct.isEmptyEquiv_apply_tprod]

theorem vector_tensor : vector_tensorType.{u} := SmoothManifolds.TensorLieDerivative.vector_tensor

theorem covariant_formula : covariant_formulaType.{u} := SmoothManifolds.TensorLieDerivative.covariant_formula

theorem tensor_linearity : tensor_linearityType.{u} := SmoothManifolds.TensorLieDerivative.tensor_linearity

theorem tensor_product : tensor_productType.{u} := SmoothManifolds.TensorLieDerivative.tensor_product

theorem tensor_contraction : tensor_contractionType.{u} := SmoothManifolds.TensorLieDerivative.tensor_contraction

theorem tensor_permutation : tensor_permutationType.{u} := SmoothManifolds.TensorLieDerivative.tensor_permutation

theorem boundary_extension_unique : boundary_extension_uniqueType.{u} :=
  SmoothManifolds.TensorLieDerivative.boundary_extension_unique

theorem boundary_local_extension_unique : boundary_local_extension_uniqueType.{u} := by
  intro n r s a M _ S T U hU A Z
  exact SmoothManifolds.TensorLieDerivative.tensor_eqOn_of_eqOn_interior
    S T.cotangent.tangent T U hU A Z

theorem tensor_flow_contraction : tensor_flow_contractionType.{u} := by
  intro n r s a M _ S B F i j A Z p hA
  apply SmoothManifolds.TensorLieDerivative.flow_derivative_linear_operation B (asMathGenomeFamily F)
    (fun q => contract (TangentSpace S q) i j) ?_ A Z p hA
  intro x y d v
  exact congrArg (fun L => L v) (Geo06.SmoothMixedTensors.contract_natural i j d)

theorem tensor_flow_permutation : tensor_flow_permutationType.{u} := by
  intro n r s a M _ S B F σ τ A Z p hA
  apply SmoothManifolds.TensorLieDerivative.flow_derivative_linear_operation B (asMathGenomeFamily F)
    (fun q => mixedPermute (TangentSpace S q) r s σ τ) ?_ A Z p hA
  intro x y d v
  exact congrArg (fun L => L v) (Geo06.SmoothMixedTensors.mixedPermute_natural r s σ τ d)

private theorem chart_flow_derivative
    {n r s : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (B : TangentBundleStructure S)
    (X : SmoothField B) (hX : Specs.Geo06.BoundaryTangentFlow.IsTangentToBoundary X)
    (A : SmoothTensor B r s) (F : CurveFamily M) (hF : IsMaximalFamily X F)
    (p : M) (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val) (hp : p ∈ e.source) :
    HasFlowDerivative B F A.val (SmoothManifolds.TensorLieDerivative.chartLieSection B X A e he) p := by
  obtain ⟨hD, hsm⟩ := Geo06.BoundaryTangentFlow.domain_open_smooth S B X hX F hF
  exact SmoothManifolds.TensorLieDerivative.chartLieSection_flow_derivative_of_flow B X A (asMathGenomeFamily F)
    hF hD hsm (Geo06.BoundaryTangentFlow.lifespan_flow_law S B X hX F hF) p e he hp

theorem tensor_construction : tensor_constructionType.{u} := by
  intro n a M _ S B X r s A
  obtain ⟨Z, ⟨hZ, _⟩, _⟩ := SmoothManifolds.TensorLieDerivative.tensor_construction S B X r s A
  refine ⟨Z, ⟨hZ, ?_⟩, ?_⟩
  · intro hX F hF p
    obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
    exact SmoothManifolds.TensorLieDerivative.tensor_flow_derivative_congr_value B (asMathGenomeFamily F) A.val
      (SmoothManifolds.TensorLieDerivative.chartLieSection B X A e he) Z.val p
      (SmoothManifolds.TensorLieDerivative.coordinate_lie_eq_chart S B X A Z.val hZ e he p hp).symm
      (chart_flow_derivative B X hX A F hF p e he hp)
  · intro W hW
    have heq := SmoothManifolds.TensorLieDerivative.tensor_coordinate_unique S B X r s A.val W.val Z.val hW.1 hZ
    cases W
    cases Z
    cases heq
    rfl

theorem tensor_boundaryless_flow : tensor_boundaryless_flowType.{u} := by
  intro n a M _ S B hS X r s A Z hZ F hF p
  have hX : Specs.Geo06.BoundaryTangentFlow.IsTangentToBoundary X := by
    intro q hq
    rw [hS] at hq
    exact hq.elim
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  exact SmoothManifolds.TensorLieDerivative.tensor_flow_derivative_congr_value B (asMathGenomeFamily F) A.val
    (SmoothManifolds.TensorLieDerivative.chartLieSection B X A e he) Z.val p
    (SmoothManifolds.TensorLieDerivative.coordinate_lie_eq_chart S B X A Z.val hZ e he p hp).symm
    (chart_flow_derivative B X hX A F hF p e he hp)


section LocalFlow
open Specs.Geo06.MaximalIntegralCurves (IsIntegralCurveOnValue)
open Specs.Geo06.BoundaryTangentFlow (FaceTangent IsTangentToBoundary)
open SmoothManifolds.PartitionData

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {B : TangentBundleStructure S}

/-- A two-sided integral curve through a face has zero normal velocity, by
the local minimum of its nonnegative normal coordinate at time zero. -/
private theorem tangent_of_curve {X : SmoothField B} {q : M}
    {I : Set ℝ} {γ : ℝ → M} (h0 : 0 ∈ I) (hinit : γ 0 = q)
    (hγ : IsIntegralCurveOnValue X I γ) (hq : q ∈ intrinsicBoundary S)
    (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val) (hp : q ∈ e.source) :
    FaceTangent n a (B.fiberCoordinates.equiv e he q hp (X.val q)) := by
  cases n with
  | zero => trivial
  | succ k =>
    cases a with
    | euclidean => trivial
    | halfSpace =>
      have hface := (Geo06.IntrinsicBoundary.intrinsicBoundary_iff_chart S e he q hp).mp hq
      have hsource : γ 0 ∈ e.source := by rw [hinit]; exact hp
      have hd := (hasDerivAt_pi.mp (hγ.2 0 h0 e he hsource).2) (Fin.last k)
      have hmin : IsLocalMin (fun t => (e (γ t)).val (Fin.last k)) 0 := by
        apply Eventually.of_forall
        intro t
        change (e (γ 0)).val (Fin.last k) ≤ (e (γ t)).val (Fin.last k)
        rw [hinit]
        change (e q).val (Fin.last k) = 0 at hface
        rw [hface]
        exact (e (γ t)).property
      have hz := hmin.hasDerivAt_eq_zero hd
      have hrebase (z : M) (h : z = q) (hs : z ∈ e.source) :
          B.fiberCoordinates.equiv e he z hs (X.val z) =
            B.fiberCoordinates.equiv e he q hp (X.val q) := by
        subst z
        rfl
      rwa [hrebase (γ 0) hinit hsource] at hz

/-- Multiply by a bump supported where the field is tangent along the face. -/
private theorem localize_tangent_field (X : SmoothField B) {p : M} {U : Set M}
    (hU : IsOpen U) (hp : p ∈ U)
    (htan : ∀ q ∈ U, q ∈ intrinsicBoundary S →
      ∀ (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val) (hq : q ∈ e.source),
        FaceTangent n a (B.fiberCoordinates.equiv e he q hq (X.val q))) :
    ∃ Y : SmoothField B, IsTangentToBoundary Y ∧ (∀ᶠ q in 𝓝 p, Y.val q = X.val q) := by
  obtain ⟨χ, hχ, _, hχone, hsupport, _⟩ := SmoothManifolds.exists_local_bump S p U hU hp
  let f : GlobalSmooth S := ⟨χ, (SmoothManifolds.mem_globalSmoothAlgebra_iff S χ).mpr hχ⟩
  obtain ⟨Y, hY⟩ := SmoothManifolds.LieBrackets.smooth_field_mul f X
  refine ⟨Y, ?_, ?_⟩
  · intro q hq e he hqe
    have hy : Y.val q = χ q • X.val q := hY q
    rw [hy, map_smul]
    by_cases hu : q ∈ U
    · have hv := htan q hu hq e he hqe
      cases n <;> cases a <;> simp_all [FaceTangent]
    · have hzero : χ q = 0 := Function.notMem_support.mp
        (fun h => hu (hsupport (subset_closure h)))
      rw [hzero, zero_smul]
      cases n <;> cases a <;> simp [FaceTangent]
  · filter_upwards [hχone] with q hq
    simpa [f, hq] using hY q

private theorem integral_congr_field {X Y : SmoothField B} {I : Set ℝ} {γ : ℝ → M}
    (hγ : IsIntegralCurveOnValue X I γ) (hEq : ∀ t ∈ I, X.val (γ t) = Y.val (γ t)) :
    IsIntegralCurveOnValue Y I γ := by
  refine ⟨hγ.1, ?_⟩
  intro t ht e he hte
  rw [← hEq t ht]
  exact hγ.2 t ht e he hte

private theorem short_time_box {p : M} {P : ℝ × M → Prop} (h : ∀ᶠ z in 𝓝 (0, p), P z) :
    ∃ (I : D13Unified.OpenTimeInterval) (V : Set M), 0 ∈ I.carrier ∧ IsOpen V ∧ p ∈ V ∧
      ∀ q ∈ V, ∀ t ∈ I.carrier, P (t, q) := by
  obtain ⟨T, hT, W, hW, hTW⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨l, u, hlu, hTsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hT
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp hW
  let I := D13Unified.OpenTimeInterval.bounded l u (hlu.1.trans hlu.2)
  exact ⟨I, V, hlu, hV, hpV, fun q hq t ht => hTW ⟨hTsub ht, hVsub hq⟩⟩

/-- Local ODE uniqueness identifies any given flow with that of a field
localized to its neighborhood, as germs in the initial state for short times. -/
private theorem local_flow_agrees {X Y : SmoothField B} {F G : CurveFamily M} {p : M}
    (L : LocalFlowAt X F p) (hG : IsMaximalFamily Y G)
    (hYX : ∀ᶠ q in 𝓝 p, Y.val q = X.val q) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ (F.interval p).carrier ∧
      (fun q => F.curve q t) =ᶠ[𝓝 p] (fun q => G.curve q t) := by
  have hc : ContinuousAt (flow F) (0, p) := (L.smooth p L.point_mem 0 L.zero_mem).1
  have hlim : Tendsto (flow F) (𝓝 (0, p)) (𝓝 p) := by
    simpa only [ContinuousAt, flow, L.initial p L.point_mem] using hc
  have hu : ∀ᶠ z in 𝓝 (0, p), Y.val (flow F z) = X.val (flow F z) :=
    hlim.eventually hYX
  have ht : ∀ᶠ z : ℝ × M in 𝓝 (0, p), z.1 ∈ L.time.carrier :=
    continuous_fst.continuousAt.preimage_mem_nhds (L.time.isOpen.mem_nhds L.zero_mem)
  have hq : ∀ᶠ z : ℝ × M in 𝓝 (0, p), z.2 ∈ L.states :=
    continuous_snd.continuousAt.preimage_mem_nhds (L.states_open.mem_nhds L.point_mem)
  obtain ⟨I, V, h0, hV, hpV, hbox⟩ := short_time_box (ht.and (hq.and hu))
  have hagrees (q : M) (hqV : q ∈ V) :
      ∀ t ∈ I.carrier, F.curve q t = G.curve q t := by
    have hqL := (hbox q hqV 0 h0).2.1
    have hI : I.carrier ⊆ L.time.carrier := fun t ht => (hbox q hqV t ht).1
    have hcurve := L.integral q hqL
    have hcurve' : IsIntegralCurveOnValue X I.carrier (F.curve q) :=
      ⟨hcurve.1.mono hI, fun t ht => hcurve.2 t (hI ht)⟩
    have hy := integral_congr_field hcurve' (fun t ht => (hbox q hqV t ht).2.2.symm)
    exact fun t ht => ((hG q).2.2.2 I (F.curve q) h0 (L.initial q hqL) hy).2 ht |>.symm
  filter_upwards [I.isOpen.mem_nhds h0] with t ht
  refine ⟨L.time_subset p L.point_mem (hbox p hpV t ht).1, ?_⟩
  filter_upwards [hV.mem_nhds hpV] with q hq
  exact hagrees q hq t ht

private theorem differential_of_same_germ {f g : M → M} {p : M}
    (h : f =ᶠ[𝓝 p] g) (d : TangentSpace S p ≃ₗ[ℝ] TangentSpace S (f p))
    (hd : IsDifferential S S f p d.toLinearMap) :
    IsDifferential S S g p (h.eq_of_nhds ▸ d :
      TangentSpace S p ≃ₗ[ℝ] TangentSpace S (g p)).toLinearMap := by
  have transport (y : M) (hy : f p = y) (v : TangentSpace S p) (φ : SmoothGerm S y)
      (k : SmoothGerm S p) (r : M → ℝ)
      (hr : Germ.ofFun r = φ.val) (hk : Germ.ofFun (r ∘ g) = k.val) :
      (((hy ▸ d : TangentSpace S p ≃ₗ[ℝ] TangentSpace S y) v).val φ) = v.val k := by
    subst y
    apply hd v φ k r hr
    exact (Germ.coe_eq.mpr (h.fun_comp r)).trans hk
  exact transport (g p) h.eq_of_nhds

private theorem mixedTransport_rebase {r s : ℕ} (A : Field S r s) {p x y : M}
    (h : x = y) (d : TangentSpace S p ≃ₗ[ℝ] TangentSpace S x) :
    mixedTransport r s (h ▸ d : TangentSpace S p ≃ₗ[ℝ] TangentSpace S y) (A y) =
      mixedTransport r s d (A x) := by
  subst y
  rfl

private theorem transfer_time_differentials (B : TangentBundleStructure S) (F G : CurveFamily M) (p : M)
    {r s : ℕ} (A : Field S r s)
    (hG : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ (G.interval p).carrier ∧
      (fun q => F.curve q t) =ᶠ[𝓝 p] (fun q => G.curve q t))
    (d : (t : ℝ) → TangentSpace S p ≃ₗ[ℝ] TangentSpace S (F.curve p t))
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ (F.interval p).carrier ∧
      IsDifferential S S (fun q => F.curve q t) p (d t).toLinearMap) :
    ∃ d' : (t : ℝ) → TangentSpace S p ≃ₗ[ℝ] TangentSpace S (G.curve p t),
      (∀ᶠ t in 𝓝 (0 : ℝ), t ∈ (G.interval p).carrier ∧
        IsDifferential S S (fun q => G.curve q t) p (d' t).toLinearMap) ∧
      (fun t => mixedTransport r s (d' t) (A (G.curve p t))) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => mixedTransport r s (d t) (A (F.curve p t))) := by
  classical
  choose e he hp using S.smoothStructure.property.1.1
  let coords (x : M) := B.fiberCoordinates.equiv (e x) (he x) x (hp x)
  let d' (t : ℝ) : TangentSpace S p ≃ₗ[ℝ] TangentSpace S (G.curve p t) :=
    if h : (fun q => F.curve q t) =ᶠ[𝓝 p] (fun q => G.curve q t) then
      h.eq_of_nhds ▸ d t
    else (coords p).trans (coords (G.curve p t)).symm
  refine ⟨d', ?_, ?_⟩
  · filter_upwards [hG, hd] with t ht hdt
    refine ⟨ht.1, ?_⟩
    simpa only [d', dite_eq_left ht.2] using differential_of_same_germ ht.2 (d t) hdt.2
  · filter_upwards [hG] with t ht
    simpa only [d', dite_eq_left ht.2] using mixedTransport_rebase A ht.2.eq_of_nhds (d t)

/-- The fixed-fiber derivative depends only on the germs of the actual time
maps near time zero and on membership in the recorded intervals there. -/
private theorem flow_derivative_of_same_germ (F G : CurveFamily M) (p : M)
    {r s : ℕ} (A Z : Field S r s)
    (hF : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ (F.interval p).carrier ∧
      (fun q => F.curve q t) =ᶠ[𝓝 p] (fun q => G.curve q t))
    (hG : HasFlowDerivative B G A Z p) :
    HasFlowDerivative B F A Z p := by
  obtain ⟨d, hd, hcalc⟩ := hG
  have hFG : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ (F.interval p).carrier ∧
      (fun q => G.curve q t) =ᶠ[𝓝 p] (fun q => F.curve q t) :=
    hF.mono fun _ ht => ⟨ht.1, ht.2.symm⟩
  obtain ⟨d', hd', _⟩ := transfer_time_differentials B G F p A hFG d hd
  refine ⟨d', hd', ?_⟩
  intro e he c hc hp I J
  have hGF : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ (G.interval p).carrier ∧
      (fun q => F.curve q t) =ᶠ[𝓝 p] (fun q => G.curve q t) :=
    (hF.and hd).mono fun _ ht => ⟨ht.2.1, ht.1.2⟩
  obtain ⟨e', he', hEq⟩ := transfer_time_differentials B F G p A hGF e he
  exact (hcalc e' he' c hc hp I J).congr_of_eventuallyEq
    (hEq.symm.mono fun t ht => congrArg (component B r s c hc p I J) ht)

theorem tensor_local_flow : tensor_local_flowType.{u} := by
  intro n r s a M _ S B X A Z hZ F p L
  obtain ⟨Y, hY, hYX⟩ := localize_tangent_field X L.states_open L.point_mem
    (fun q hq hb e he hqe => tangent_of_curve L.zero_mem (L.initial q hq)
      (L.integral q hq) hb e he hqe)
  obtain ⟨G, hG⟩ := Geo06.BoundaryTangentFlow.maximal_family_exists S B Y hY
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  apply flow_derivative_of_same_germ F G p A.val Z.val (local_flow_agrees L hG hYX)
  apply SmoothManifolds.TensorLieDerivative.tensor_flow_derivative_congr_value
    B (asMathGenomeFamily G) A.val (SmoothManifolds.TensorLieDerivative.chartLieSection B Y A e he)
  · rw [SmoothManifolds.TensorLieDerivative.chartLieSection_eq_of_field_eq_near B Y X A e he p hp hYX]
    exact (SmoothManifolds.TensorLieDerivative.coordinate_lie_eq_chart S B X A Z.val hZ e he p hp).symm
  · exact chart_flow_derivative B Y hY A G hG p e he hp

theorem interior_flow_exists : interior_flow_existsType.{u} := by
  intro n a M _ S B X p hp
  obtain ⟨Y, hY, hYX⟩ := SmoothManifolds.TensorLieDerivative.exists_tangent_field_eq_near_interior B X p hp
  have htan : IsTangentToBoundary Y := hY
  obtain ⟨F, hF⟩ := Geo06.BoundaryTangentFlow.maximal_family_exists S B Y htan
  obtain ⟨hD, hsm⟩ := Geo06.BoundaryTangentFlow.domain_open_smooth S B Y htan F hF
  have hlaw := Geo06.BoundaryTangentFlow.lifespan_flow_law S B Y htan F hF
  have hnear := hYX.and ((SmoothManifolds.isOpen_manifoldInterior S).mem_nhds hp)
  have h0D : (0, p) ∈ flowDomain F := (hF p).1
  have hlim : Tendsto (flow F) (𝓝 (0, p)) (𝓝 p) := by
    simpa only [ContinuousAt, flow, (hF p).2.1] using (hsm (0, p) h0D).1
  have hflow : ∀ᶠ z in 𝓝 (0, p), Y.val (flow F z) = X.val (flow F z) ∧
      flow F z ∈ manifoldInterior S :=
    hlim.eventually hnear
  obtain ⟨I, V, h0, hV, hpV, hbox⟩ := short_time_box
    (Eventually.and (hD.mem_nhds h0D) hflow)
  have htimes (q : M) (hq : q ∈ V) : I.carrier ⊆ (F.interval q).carrier :=
    fun t ht => (hbox q hq t ht).1
  let L : LocalFlowAt X F p :=
    { time := I
      zero_mem := h0
      states := V
      states_open := hV
      point_mem := hpV
      time_subset := htimes
      initial := fun q _ => (hF q).2.1
      integral := fun q hq =>
        let hcurve := (hF q).2.2.1
        integral_congr_field
          ⟨hcurve.1.mono (htimes q hq), fun t ht => hcurve.2 t (htimes q hq ht)⟩
          (fun t ht => (hbox q hq t ht).2.1)
      smooth := fun q hq t ht => hsm (t, q) (htimes q hq ht)
      flow_law := fun q hq s hs t ht => (hlaw q s (htimes q hq hs)).2 t (htimes q hq ht) }
  refine ⟨F, L, ?_, fun q hq t ht => (hbox q hq t ht).2.2⟩
  intro q hq
  simpa only [flow, (hF q).2.1] using (hbox q hq 0 h0).2.2

end LocalFlow

theorem tensor_flow_product : tensor_flow_productType.{u} := by
  intro n r s r' s' a M _ S B F A ZA C ZC p h0 hA hC
  obtain ⟨d₀, hd₀, hcalcA⟩ := hA
  obtain ⟨_, _, hcalcC⟩ := hC
  refine ⟨d₀, hd₀, ?_⟩
  intro d hd e he hp I J
  have hd0 := (hd.self_of_nhds).2
  have pullback_zero {k l : ℕ} (T : Field S k l) :
      mixedTransport k l (d 0) (T (F.curve p 0)) = T p := by
    have h := differential_of_same_germ h0 (d 0) hd0
    exact (mixedTransport_rebase T h0.eq_of_nhds (d 0)).symm.trans
      (SmoothManifolds.TensorLieDerivative.mixedTransport_eq_self_of_identity S id rfl p _ h k l T)
  let K := component B (r + r') (s + s') e he p I J
  let mul := tensorMultiply (TangentSpace S p) r s r' s'
  let pullA (t : ℝ) := mixedTransport r s (d t) (A (F.curve p t))
  let pullC (t : ℝ) := mixedTransport r' s' (d t) (C (F.curve p t))
  have h : HasDerivAt (fun t => K (mul (pullA t) (pullC t)))
      (K (mul (ZA p) (pullC 0)) + K (mul (pullA 0) (ZC p))) 0 :=
    SmoothManifolds.TensorLieDerivative.bilinear_test_hasDerivAt B r s r' s' e he p hp
      pullA pullC (ZA p) (ZC p) 0 (hcalcA d hd e he hp) (hcalcC d hd e he hp) (mul.compr₂ K)
  have h0A : pullA 0 = A p := pullback_zero A
  have h0C : pullC 0 = C p := pullback_zero C
  rw [h0A, h0C, ← map_add] at h
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => congrArg K
    (Geo06.SmoothMixedTensors.tensorMultiply_natural r s r' s' (d t)
      (A (F.curve p t)) (C (F.curve p t)))

end Geo06.TensorLieDifferentiation
