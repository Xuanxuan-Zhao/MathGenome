import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CartanIdentities
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FormContraction
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ExteriorDerivativeLaws
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FlowBracketDerivative
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.VectorFieldLieBracket

/-! Cartan calculus for the intrinsic tangent and exterior bundles. -/

set_option autoImplicit false
noncomputable section

namespace Geo06.CartanIdentities

open SmoothManifolds (ModelKind SmoothManifold)
open SmoothManifolds.BoundaryData SmoothManifolds.TangentBundleData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.VectorFieldData SmoothManifolds.LieBracketData
open Specs.Geo06.CartanIdentities
open Specs.Geo06.ExteriorDerivative (exteriorDerivativeValue)
open Specs.Geo06.FormContraction (contractionValue)
open Specs.Geo06.FlowBracketDerivative (asMathGenomeFamily)
open Set Filter
open scoped Topology

universe u

abbrev lieDerivative : lieDerivativeType.{u} := @lieDerivativeValue.{u}

private theorem exteriorDerivative_agrees {n : ℕ} {a : ModelKind}
    {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    (C : CotangentBundle S) (k : ℕ) (B : FormBundle C k)
    (ω : Field S k) (hω : IsForm B ω) :
    exteriorDerivativeValue C k ω = SmoothManifolds.CartanData.exteriorDerivative C k ω :=
  (SmoothManifolds.CartanResults.exteriorDerivative_eq C k ω _
    (Geo06.ExteriorDerivative.chart_formula C k ω
      (SmoothManifolds.ExteriorDerivativeResults.smooth_regular C k B ω 1 hω))).symm

private theorem lieDerivative_agrees {n : ℕ} {a : ModelKind}
    {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    (C : CotangentBundle S) (B : ∀ k, FormBundle C k) (X : SmoothField C.tangent)
    (k : ℕ) (ω : Field S k) (hω : IsForm (B k) ω) :
    lieDerivativeValue C X k ω = SmoothManifolds.CartanData.lieDerivative C X.val k ω := by
  cases k with
  | zero =>
    change contractionValue C X.val 1 (exteriorDerivativeValue C 0 ω) =
      contractionValue C X.val 1 (SmoothManifolds.CartanData.exteriorDerivative C 0 ω)
    rw [exteriorDerivative_agrees C 0 (B 0) ω hω]
  | succ k =>
    simp only [lieDerivativeValue, SmoothManifolds.CartanData.lieDerivative]
    rw [exteriorDerivative_agrees C k (B k) _ (Geo06.FormContraction.contraction_smooth C B X _ ω hω),
      exteriorDerivative_agrees C (k+1) (B (k+1)) ω hω]

theorem smooth : smoothType.{u} := by
  intro n a M _ S C B X k ω hω
  rw [lieDerivative_agrees C B X k ω hω]
  exact (SmoothManifolds.CartanResults.operators_smooth C B X k ω hω).2.2.2

theorem local_flow : local_flowType.{u} := by
  intro n a M _ S C B X F U hF k ω hω
  rw [lieDerivative_agrees C B X k ω hω]
  exact SmoothManifolds.CartanResults.local_flow C B X (asMathGenomeFamily F) U hF k ω hω

theorem time_differential : time_differentialType.{u} := by
  intro n a M _ S B X F U hF p hp t ht
  exact SmoothManifolds.CartanResults.timeDifferential_spec S (asMathGenomeFamily F) t p
    ((hF.2 p hp).2.2.2 t ht)

theorem tangent_flow : tangent_flowType.{u} := by
  intro n a M _ S C B X h
  have hX : Specs.Geo06.BoundaryTangentFlow.IsTangentToBoundary X := by
    rcases h with hS | hX
    · intro p hp
      rw [hS] at hp
      exact hp.elim
    · exact hX
  obtain ⟨F, hF⟩ := BoundaryTangentFlow.maximal_family_exists S C.tangent X hX
  obtain ⟨hOpen, hSmooth⟩ := BoundaryTangentFlow.domain_open_smooth S C.tangent X hX F hF
  have hLocal : IsLocalFlowOn X F univ := by
    refine ⟨isOpen_univ, fun p _ => ⟨(hF p).1, (hF p).2.1, (hF p).2.2.1, ?_⟩⟩
    exact fun t ht => hSmooth (t, p) ht
  exact ⟨F, hF, hOpen, hLocal, local_flow C B X F univ hLocal⟩

theorem pullback_bracket : pullback_bracketType.{u} := by
  intro n a M _ S B b hb X Y hX F hF
  exact ⟨(FlowBracketDerivative.pullback_boundary S B X hX F hF).1,
    FlowBracketDerivative.boundary_derivative_zero S B b hb X Y hX F hF⟩

theorem commutes_d : commutes_dType.{u} := by
  intro n a M _ S C B X k ω hω
  have hD := (SmoothManifolds.CartanResults.operators_smooth C B X k ω hω).2.1
  rw [exteriorDerivative_agrees C k (B k) ω hω,
    lieDerivative_agrees C B X (k+1) _ hD,
    exteriorDerivative_agrees C k (B k) _ (smooth C B X k ω hω),
    lieDerivative_agrees C B X k ω hω]
  exact SmoothManifolds.CartanResults.lie_commutes_d C B X k ω hω

theorem commutes_contraction : commutes_contractionType.{u} := by
  intro n a M _ S C B b hb X Y k ω hω
  rw [lieDerivative_agrees C B X (k-1) _ (Geo06.FormContraction.contraction_smooth C B Y k ω hω),
    lieDerivative_agrees C B X k ω hω]
  exact SmoothManifolds.CartanResults.lie_commutes_contraction C B b hb X Y k ω hω

theorem commutes_lie : commutes_lieType.{u} := by
  intro n a M _ S C B b hb X Y k ω hω
  rw [lieDerivative_agrees C B X k _ (smooth C B Y k ω hω),
    lieDerivative_agrees C B Y k _ (smooth C B X k ω hω),
    lieDerivative_agrees C B X k ω hω,
    lieDerivative_agrees C B Y k ω hω,
    lieDerivative_agrees C B (b X Y) k ω hω]
  exact SmoothManifolds.CartanResults.lie_commutes_lie C B b hb X Y k ω hω

theorem evaluation : evaluationType.{u} := by
  intro n a M _ S C B b hb X k ω Y hω
  rw [lieDerivative_agrees C B X k ω hω]
  exact SmoothManifolds.CartanResults.lie_evaluation C B b hb X k ω Y hω

theorem contraction_anticomm : Specs.Geo06.FormContraction.contraction_anticommType.{u} :=
  FormContraction.contraction_anticomm

section Interior

open SmoothManifolds.TangentData SmoothManifolds.ModelData
open Specs.Geo06.BoundaryTangentFlow (FaceTangent IsTangentToBoundary)
open Specs.Geo06.MaximalSmoothFlow (CurveFamily flow flowDomain IsMaximalFamily)

private theorem exists_tangent_agreeing_near {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M} {B : TangentBundleStructure S}
    (X : SmoothField B) (p : M) (hp : p ∈ manifoldInterior S) :
    ∃ Y : SmoothField B, IsTangentToBoundary Y ∧ ∀ᶠ q in 𝓝 p, Y.val q = X.val q := by
  obtain ⟨χ, hχ, _, hone, hsupp, _⟩ := SmoothManifolds.exists_local_bump S p
    (manifoldInterior S) (IntrinsicBoundary.isOpen_manifoldInterior S) hp
  let f : GlobalSmooth S := ⟨χ, (SmoothManifolds.mem_globalSmoothAlgebra_iff S χ).mpr hχ⟩
  obtain ⟨Y, hY⟩ := SmoothManifolds.LieBrackets.smooth_field_mul f X
  refine ⟨Y, ?_, ?_⟩
  · intro q hq e he hqe
    have hz : χ q = 0 := by
      by_contra hn
      have hi : q ∈ manifoldInterior S := hsupp (subset_closure hn)
      rw [← IntrinsicBoundary.compl_intrinsicBoundary S] at hi
      exact hi hq
    rw [hY q]
    change FaceTangent n a (B.fiberCoordinates.equiv e he q hqe (χ q • X.val q))
    rw [hz, zero_smul, map_zero]
    cases n <;> cases a <;> simp [FaceTangent]
  · filter_upwards [hone] with q hq
    rw [hY q]
    change χ q • X.val q = X.val q
    rw [hq, one_smul]

/-- The commutator uses only the germs of the two input fields. -/
private theorem bracket_eq_of_eventuallyEq {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M} {B : TangentBundleStructure S}
    (b : SmoothField B → SmoothField B → SmoothField B) (hb : BracketOperation b)
    (X X' Y : SmoothField B) (p : M) (h : ∀ᶠ q in 𝓝 p, X.val q = X'.val q) :
    (b X Y).val p = (b X' Y).val p := by
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  have hc : coefficients B X.val e he =ᶠ[𝓝 p] coefficients B X'.val e he := by
    filter_upwards [h, e.open_source.mem_nhds hp] with q hq hqe
    simp only [SmoothManifolds.LieBrackets.coefficients_eq _ e he q hqe, hq]
  obtain ⟨L, g, hg, hge⟩ := SmoothManifolds.LieBrackets.coordinate_derivative_exists X e he p hp
  obtain ⟨K, hK⟩ := SmoothManifolds.LieBrackets.coordinate_derivative_exists Y e he p hp
  have h₁ := (VectorFieldLieBracket.bracket_coordinates S B b hb X Y).2
    e he p hp L K ⟨g, hg, hge⟩ hK
  have h₂ := (VectorFieldLieBracket.bracket_coordinates S B b hb X' Y).2
    e he p hp L K ⟨g, hg, hge.trans hc⟩ hK
  apply (B.fiberCoordinates.equiv e he p hp).injective
  funext j
  rw [← SmoothManifolds.LieBrackets.coefficients_eq (b X Y).val e he p hp,
    ← SmoothManifolds.LieBrackets.coefficients_eq (b X' Y).val e he p hp,
    h₁ j, h₂ j, hc.eq_of_nhds]

theorem interior_flow : interior_flowType.{u} := by
  intro n a M _ S C B X p hp
  classical
  obtain ⟨Y, hY, hEq⟩ := exists_tangent_agreeing_near X p hp
  obtain ⟨F, hF⟩ := BoundaryTangentFlow.maximal_family_exists S C.tangent Y hY
  obtain ⟨hD, hS⟩ := BoundaryTangentFlow.domain_open_smooth S C.tangent Y hY F hF
  obtain ⟨W, hWsub, hW, hpW⟩ := mem_nhds_iff.mp
    (inter_mem hEq ((IntrinsicBoundary.isOpen_manifoldInterior S).mem_nhds hp))
  have hzero : flow F (0, p) ∈ W := by simpa only [flow, (hF p).2.1] using hpW
  have hbox : ∀ᶠ z in 𝓝 (0, p), z ∈ flowDomain F ∧ flow F z ∈ W :=
    inter_mem (hD.mem_nhds (show (0, p) ∈ flowDomain F from (hF p).1))
      ((hS (0, p) (hF p).1).1.preimage_mem_nhds (hW.mem_nhds hzero))
  obtain ⟨T, hT, V, hV, hTV⟩ := mem_nhds_prod_iff.mp hbox
  obtain ⟨l, r, h0, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hT
  obtain ⟨U, hUsub, hU, hpU⟩ := mem_nhds_iff.mp (inter_mem hV (hW.mem_nhds hpW))
  let I := D13Unified.OpenTimeInterval.bounded l r (h0.1.trans h0.2)
  let G : CurveFamily M := ⟨fun _ => I, F.curve⟩
  have hflow (q : M) (hq : q ∈ U) (t : ℝ) (ht : t ∈ I.carrier) :
      t ∈ (F.interval q).carrier ∧ F.curve q t ∈ W :=
    hTV (a := (t, q)) ⟨hI ht, (hUsub hq).1⟩
  have hLocal : IsLocalFlowOn X G U := by
    refine ⟨hU, fun q hq => ⟨h0, (hF q).2.1, ?_, ?_⟩⟩
    · have hcurve := (hF q).2.2.1
      refine ⟨hcurve.1.mono (fun t ht => (hflow q hq t ht).1), ?_⟩
      intro t ht e he hte
      change F.curve q t ∈ e.source at hte
      change ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (e (F.curve q s)).val) t ∧
        HasDerivAt (fun s => (e (F.curve q s)).val)
          (C.tangent.fiberCoordinates.equiv e he (F.curve q t) hte (X.val (F.curve q t))) t
      rw [← (hWsub (hflow q hq t ht).2).1]
      exact hcurve.2 t (hflow q hq t ht).1 e he hte
    · exact fun t ht => hS (t, q) (hflow q hq t ht).1
  refine ⟨G, U, I, hpU, fun q hq => (hWsub (hUsub hq).2).2, fun _ _ => rfl, hLocal,
    fun q hq t ht => (hWsub (hflow q hq t ht).2).2, ?_, ?_, local_flow C B X G U hLocal⟩
  · intro q hq s hs t ht
    exact (BoundaryTangentFlow.lifespan_flow_law S C.tangent Y hY F hF q s
      (hflow q hq s hs).1).2 t (hflow q hq (s+t) ht).1
  · intro b hb Z q hq
    have hnear : ∀ᶠ r in 𝓝 q, X.val r = Y.val r := by
      filter_upwards [hW.mem_nhds (hUsub hq).2] with r hr
      exact (hWsub hr).1.symm
    have heq := bracket_eq_of_eventuallyEq b hb X Y Z q hnear
    intro e he hqe
    have hder := (pullback_bracket C.tangent b hb Y Z hY F hF).2 q e he hqe
    have hcoeff : coefficients C.tangent (b X Z).val e he q =
        coefficients C.tangent (b Y Z).val e he q := by
      rw [SmoothManifolds.LieBrackets.coefficients_eq _ e he q hqe,
        SmoothManifolds.LieBrackets.coefficients_eq _ e he q hqe, heq]
    change HasDerivAt _ (coefficients C.tangent (b X Z).val e he q) 0
    rw [hcoeff]
    exact hder

end Interior

section BoundaryBracket

open SmoothManifolds.ModelData
open SmoothManifolds.FiniteRegularityData (HasCoordinateDerivative)
open Specs.Geo06.BoundaryTangentFlow (FaceTangent IsTangentToBoundary)

/-- Differentiating the zero normal coefficient along a boundary trajectory. -/
private theorem normal_derivative_along_tangent {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold (n+1) .halfSpace M} {B : TangentBundleStructure S}
    (X Y : SmoothField B) (hX : IsTangentToBoundary X) (hY : IsTangentToBoundary Y)
    (p : M) (hp : p ∈ intrinsicBoundary S) (e : ModelChart (n+1) .halfSpace M)
    (he : e ∈ S.smoothStructure.val) (hpe : p ∈ e.source)
    (K : Euclidean (n+1) →L[ℝ] Euclidean (n+1))
    (hK : HasCoordinateDerivative e (coefficients B Y.val e he) p K) :
    K (B.fiberCoordinates.equiv e he p hpe (X.val p)) (Fin.last n) = 0 := by
  obtain ⟨g, hg, hgreg⟩ := hK
  obtain ⟨F, hF⟩ := BoundaryTangentFlow.maximal_family_exists S B X hX
  let γ := F.curve p
  have h0 : 0 ∈ (F.interval p).carrier := (hF p).1
  have hγ0 : γ 0 = p := (hF p).2.1
  have hγ : ContinuousAt γ 0 :=
    (hF p).2.2.1.1.continuousAt ((F.interval p).isOpen.mem_nhds h0)
  have hγp : Tendsto γ (𝓝 0) (𝓝 p) := hγ0 ▸ hγ
  have hγe : γ 0 ∈ e.source := hγ0 ▸ hpe
  have hvel : HasDerivAt (fun t => (e (γ t)).val)
      (B.fiberCoordinates.equiv e he (γ 0) hγe (X.val (γ 0))) 0 :=
    ((hF p).2.2.1.2 0 h0 e he hγe).2
  have hvel' : HasDerivAt (fun t => (e (γ t)).val)
      (B.fiberCoordinates.equiv e he p hpe (X.val p)) 0 := by
    apply hvel.congr_deriv
    have hpoints : (⟨γ 0, hγe⟩ : e.source) = ⟨p, hpe⟩ := Subtype.ext hγ0
    exact congrArg (fun q : e.source =>
      B.fiberCoordinates.equiv e he q.val q.property (X.val q.val)) hpoints
  have hder' : HasDerivAt (fun t => g (e (γ t)).val)
      (K (B.fiberCoordinates.equiv e he p hpe (X.val p))) 0 := by
    exact (show HasFDerivAt g K (e (γ 0)).val by rwa [hγ0]).comp_hasDerivAt 0 hvel'
  let π : Euclidean (n+1) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last n)
  have hnormal := π.hasFDerivAt.comp_hasDerivAt 0 hder'
  have heq : (fun t => g (e (γ t)).val (Fin.last n)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [hgreg.comp_tendsto hγp, hγp (e.open_source.mem_nhds hpe),
      (F.interval p).isOpen.mem_nhds h0] with t ht hte htI
    have hbd := (BoundaryTangentFlow.preserves_boundary_interior S B X hX F hF p t htI).1.mpr hp
    have hz := hY (γ t) hbd e he hte
    rw [show g (e (γ t)).val = coefficients B Y.val e he (γ t) from ht,
      SmoothManifolds.LieBrackets.coefficients_eq Y.val e he (γ t) hte]
    exact hz
  have hz := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq heq
  exact hnormal.unique hz

theorem bracket_tangent : bracket_tangentType.{u} := by
  intro n a M _ S B b hb X Y hX hY
  cases n with
  | zero => exact fun _ _ _ _ _ => trivial
  | succ n =>
    cases a with
    | euclidean => exact fun _ _ _ _ _ => trivial
    | halfSpace =>
      intro p hp e he hpe
      obtain ⟨L, hL⟩ := SmoothManifolds.LieBrackets.coordinate_derivative_exists X e he p hpe
      obtain ⟨K, hK⟩ := SmoothManifolds.LieBrackets.coordinate_derivative_exists Y e he p hpe
      have h := (VectorFieldLieBracket.bracket_coordinates S B b hb X Y).2
        e he p hpe L K hL hK (Fin.last n)
      change B.fiberCoordinates.equiv e he p hpe ((b X Y).val p) (Fin.last n) = 0
      rw [← SmoothManifolds.LieBrackets.coefficients_eq (b X Y).val e he p hpe, h,
        ← SmoothManifolds.LieBrackets.coordinate_commutator_sum,
        SmoothManifolds.LieBrackets.coefficients_eq X.val e he p hpe,
        SmoothManifolds.LieBrackets.coefficients_eq Y.val e he p hpe]
      change K (B.fiberCoordinates.equiv e he p hpe (X.val p)) (Fin.last n) -
        L (B.fiberCoordinates.equiv e he p hpe (Y.val p)) (Fin.last n) = 0
      rw [normal_derivative_along_tangent X Y hX hY p hp e he hpe K hK,
        normal_derivative_along_tangent Y X hY hX p hp e he hpe L hL, sub_zero]

end BoundaryBracket

end Geo06.CartanIdentities
