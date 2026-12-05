import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FormSupport
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ExteriorDerivative
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMapClasses
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
import Batteries.Tactic.OpenPrivate

/-! Support of pullback and exterior differentiation, and extension by zero. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace Geo06.FormSupport

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.ExteriorDerivativeData SmoothManifolds.FormPullbackData
  Set Filter TopologicalSpace
open Specs.Geo06.FormSupport
open Specs.Geo06.DifferentialForms (supportValue)
open Specs.Geo06.ExteriorDerivative (exteriorDerivativeValue)
open Specs.Geo06.FormPullback (smoothPullbackValue finitePullbackValue TangentComparison)
open Specs.Geo06.TangentDifferential (differentialValue)
open scoped Topology

open private comparison_nonempty from MathGenome.Internal.SmoothManifoldCalculus.Geo06.FormPullback

universe u

abbrev extendByZero : extendByZeroType.{u} := @extendByZeroValue.{u}

theorem support_pullback : support_pullbackType.{u} :=
  SmoothManifolds.ExteriorDerivativeResults.pullback_support

theorem support_smooth_pullback : support_smooth_pullbackType.{u} := by
  intro n m a b M N _ _ S T f hf k ω
  exact support_pullback S T f (continuous_iff_continuousAt.mpr fun p => (hf p).1)
    (differentialValue S T f hf) k ω

theorem support_finite_pullback : support_finite_pullbackType.{u} := by
  intro n m a b M N _ _ S T f hf E F k ω
  exact support_pullback S T f (continuous_iff_continuousAt.mpr fun p => (hf p).1)
    (fun p => Specs.Geo06.FormPullback.finiteDifferential S T f p (E p) (F (f p))) k ω

theorem support_derivative : support_derivativeType.{u} :=
  Geo06.ExteriorDerivative.support

theorem proper_finite_pullback : proper_finite_pullbackType.{u} := by
  classical
  intro n m a b M N _ _ S T C D f hf hproper k ω hω hc
  obtain ⟨η, ⟨hcont, heq, hsmooth⟩, huniq⟩ :=
    Geo06.FormPullback.finite_pullback_exists S T C D f hf k ω hω
  let E (p : M) := Classical.choice (comparison_nonempty S p)
  let F (p : N) := Classical.choice (comparison_nonempty T p)
  have hsupport : supportValue η ⊆ f ⁻¹' supportValue ω :=
    (heq E F).symm ▸ support_finite_pullback S T f hf E F k ω
  exact ⟨η, ⟨hcont, (hproper _ hc).of_isClosed_subset isClosed_closure hsupport,
    heq, hsmooth⟩, fun ξ hξ => huniq ξ ⟨hξ.1, hξ.2.2⟩⟩

theorem proper_smooth_pullback : proper_smooth_pullbackType.{u} := by
  intro n m a b M N _ _ S T C D f hf hproper k ω hc
  refine ⟨(hproper _ hc).of_isClosed_subset isClosed_closure
    (support_smooth_pullback S T f hf k ω),
    Geo06.FormPullback.pullback_continuous_smooth S T C D f hf k ω, ?_⟩
  intro r hω
  exact Geo06.FormPullback.pullback_regular S T C D f hf
    (differentialValue S T f hf) (Geo06.TangentDifferential.differential_spec S T f hf) k r ω hω

theorem closed_embedded_restriction : closed_embedded_restrictionType.{u} := by
  intro n m a b N _ s t S T C D hs hi
  letI : TopologicalSpace s := t
  have hind : Topology.IsInducing (Subtype.val : s → N) := ⟨
    Geo06.ManifoldMapClasses.embeddedInclusion_topology_eq
      S.smoothStructure.val T.smoothStructure.val hi.1⟩
  have hclosed : IsClosed (range (Subtype.val : s → N)) := by
    rwa [Subtype.range_coe]
  exact proper_finite_pullback S T C D Subtype.val hi.2
    (fun _ hK => hind.isCompact_preimage hclosed hK)

section Open

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {U : Opens M} {R : SmoothManifold n a U}

private theorem restricted_chart_mem
    (hR : R.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val U U.isOpen))
    {c : ModelChart n a M} (hc : c ∈ S.smoothStructure.val) (hne : Nonempty U) :
    c.subtypeRestr (s := U) hne ∈ R.smoothStructure.val := by
  rw [hR]
  exact SmoothManifolds.subset_maximalExtension
    (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 U U.isOpen)
    ⟨hne, c, hc, rfl⟩

private theorem open_differential_coordinates
    (hi : IsSmoothMap R S Subtype.val)
    (K : FiberCoordinates R) (H : FiberCoordinates S)
    (c : ModelChart n a M) (hne : Nonempty U) (hc : c ∈ S.smoothStructure.val)
    (hd : c.subtypeRestr (s := U) hne ∈ R.smoothStructure.val)
    (p : U) (hp : p.val ∈ c.source) (hpd : p ∈ (c.subtypeRestr (s := U) hne).source)
    (v : TangentSpace R p) :
    H.equiv c hc p.val hp (differentialValue R S Subtype.val hi p v) =
      K.equiv (c.subtypeRestr (s := U) hne) hd p hpd v := by
  let d := c.subtypeRestr (s := U) hne
  have h := Geo06.TangentDifferential.differential_jacobian R S Subtype.val hi p
    (differentialValue R S Subtype.val hi p)
    (Geo06.TangentDifferential.differential_spec R S Subtype.val hi p)
    d c hd hc hpd hp (K.equiv d hd p hpd) (H.equiv c hc p.val hp)
    (K.isCoordinates d hd p hpd) (H.isCoordinates c hc p.val hp)
    univ id isOpen_univ (mem_univ _) contDiff_id.contDiffOn
    (Filter.Eventually.of_forall fun _ => rfl) v
  simpa only [fderiv_id, ContinuousLinearMap.id_apply] using h

theorem open_tangent : open_tangentType.{u} := by
  intro n a M _ S U R hi hR
  obtain ⟨K⟩ := Geo06.TangentBundleStructure.fiberCoordinates_exists R
  obtain ⟨H⟩ := Geo06.TangentBundleStructure.fiberCoordinates_exists S
  refine Classical.axiomOfChoice (r := fun p (e : TangentSpace R p ≃ₗ[ℝ] TangentSpace S p.val) =>
    e.toLinearMap = differentialValue R S Subtype.val hi p) ?_
  intro p
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p.val
  let d := c.subtypeRestr (s := U) ⟨p⟩
  have hd : d ∈ R.smoothStructure.val := restricted_chart_mem hR hc ⟨p⟩
  have hpd : p ∈ d.source := by simpa only [d, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hp
  refine ⟨(K.equiv d hd p hpd).trans (H.equiv c hc p.val hp).symm, ?_⟩
  apply LinearMap.ext
  intro v
  apply (H.equiv c hc p.val hp).injective
  simpa only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using
    (open_differential_coordinates hi K H c ⟨p⟩ hc hd p hp hpd v).symm

private theorem fiber_pullback_injective {V W : Type u}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (k : ℕ) (e : V ≃ₗ[ℝ] W) :
    Function.Injective (fiberPullback k e.toLinearMap) :=
  exteriorPower.map_injective_field e.dualMap.injective

private theorem extendByZero_inside
    (E : ∀ p : U, TangentSpace R p ≃ₗ[ℝ] TangentSpace S p.val)
    {k : ℕ} (ω : Field R k) (p : U) :
    extendByZeroValue E ω p.val =
      fiberPullback (V := TangentSpace S p.val) (W := TangentSpace R p)
        k (E p).symm.toLinearMap (ω p) := by
  exact dite_eq_left p.property

private theorem extendByZero_outside
    (E : ∀ p : U, TangentSpace R p ≃ₗ[ℝ] TangentSpace S p.val)
    {k : ℕ} (ω : Field R k) {p : M} (hp : p ∉ (U : Set M)) :
    extendByZeroValue E ω p = 0 := by
  exact dite_eq_right hp

private theorem pullback_extendByZero_apply
    (E : ∀ p : U, TangentSpace R p ≃ₗ[ℝ] TangentSpace S p.val)
    {k : ℕ} (ω : Field R k) (p : U) :
    fiberPullback (V := TangentSpace R p) (W := TangentSpace S p.val)
      k (E p).toLinearMap (extendByZeroValue E ω p.val) = ω p := by
  rw [extendByZero_inside E ω p]
  change exteriorPower.map k (E p).toLinearMap.dualMap
    (exteriorPower.map k (E p).symm.toLinearMap.dualMap (ω p)) = ω p
  rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
  have hid : (E p).toLinearMap.dualMap.comp (E p).symm.toLinearMap.dualMap =
      LinearMap.id := by
    ext lam v
    exact congrArg lam ((E p).symm_apply_apply v)
  rw [hid, exteriorPower.map_id]
  rfl

private theorem restrict_extension
    (hi : IsSmoothMap R S Subtype.val)
    (E : ∀ p : U, TangentSpace R p ≃ₗ[ℝ] TangentSpace S p.val)
    (hE : ∀ p, (E p).toLinearMap = differentialValue R S Subtype.val hi p)
    {k : ℕ} (ω : Field R k) :
    smoothPullbackValue R S Subtype.val hi (extendByZeroValue E ω) = ω := by
  funext p
  change fiberPullback (V := TangentSpace R p) (W := TangentSpace S p.val)
    k (differentialValue R S Subtype.val hi p)
    (extendByZeroValue E ω p.val) = ω p
  rw [← hE p]
  exact pullback_extendByZero_apply E ω p

theorem open_restriction_support : open_restriction_supportType.{u} := by
  intro n a M _ S U R hi E hE k ω
  change closure {p : U | smoothPullbackValue R S Subtype.val hi ω p ≠ 0} =
    Subtype.val ⁻¹' closure {p : M | ω p ≠ 0}
  have hnonzero : {p : U | smoothPullbackValue R S Subtype.val hi ω p ≠ 0} =
      Subtype.val ⁻¹' {p : M | ω p ≠ 0} := by
    ext p
    change (fiberPullback (V := TangentSpace R p) (W := TangentSpace S p.val)
      k (differentialValue R S Subtype.val hi p) (ω p.val) ≠ 0) ↔
      ω p.val ≠ 0
    rw [← hE p]
    constructor
    · intro h hz
      exact h (by rw [hz, map_zero])
    · intro h hz
      apply h
      apply exteriorPower.map_injective_field (n := k)
        (f := (E p).toLinearMap.dualMap) (E p).dualMap.injective
      simpa only [fiberPullback, map_zero] using hz
  rw [hnonzero]
  exact (U.isOpen.isOpenMap_subtype_val.preimage_closure_eq_closure_preimage
    continuous_subtype_val _).symm

theorem open_restriction_compact : open_restriction_compactType.{u} := by
  intro n a M _ S U R hi E hE k ω hc
  rwa [open_restriction_support hi E hE k ω]

theorem extension_support : extension_supportType.{u} := by
  classical
  intro n a M _ S U R E k ω hω
  letI : T2Space M := S.topologicalManifold.hausdorff
  have hc : IsCompact (Subtype.val '' supportValue ω : Set M) := hω.image continuous_subtype_val
  have heq : supportValue (extendByZeroValue E ω) = Subtype.val '' supportValue ω := by
    change closure {p : M | extendByZeroValue E ω p ≠ 0} =
      Subtype.val '' closure {p : U | ω p ≠ 0}
    have hnonzero : {p : M | extendByZeroValue E ω p ≠ 0} =
        Subtype.val '' {p : U | ω p ≠ 0} := by
      ext p
      constructor
      · intro hp
        have hpU : p ∈ (U : Set M) := by
          by_contra hn
          exact hp (extendByZero_outside E ω hn)
        refine ⟨⟨p, hpU⟩, ?_, rfl⟩
        intro hn
        exact hp (by rw [extendByZero_inside E ω ⟨p, hpU⟩, hn, map_zero])
      · rintro ⟨q, hq, rfl⟩ hz
        apply hq
        have he := pullback_extendByZero_apply E ω q
        rw [hz, map_zero] at he
        exact he.symm
    rw [hnonzero, ← closure_image_closure continuous_subtype_val]
    exact hc.isClosed.closure_eq
  exact ⟨heq, heq.symm ▸ hc⟩

private theorem open_restriction_coefficients
    (hi : IsSmoothMap R S Subtype.val)
    (C : CotangentBundle S) (D : CotangentBundle R) (k : ℕ) (ω : Field S k)
    (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (hne : Nonempty U)
    (hd : c.subtypeRestr (s := U) hne ∈ R.smoothStructure.val)
    (p : U) (hp : p.val ∈ c.source) (hpd : p ∈ (c.subtypeRestr (s := U) hne).source)
    (I : Index n k) :
    coefficients D k (c.subtypeRestr (s := U) hne) hd
        (smoothPullbackValue R S Subtype.val hi ω) ⟨p, hpd⟩ I =
      coefficients C k c hc ω ⟨p.val, hp⟩ I := by
  let d := c.subtypeRestr (s := U) hne
  let K := D.tangent.fiberCoordinates
  let H := C.tangent.fiberCoordinates
  let L := differentialValue R S Subtype.val hi
  let v (j : Fin k) := (K.equiv d hd p hpd).symm
    (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm I j) 1)
  let w (j : Fin k) := (H.equiv c hc p.val hp).symm
    (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm I j) 1)
  have hvw : (fun j => L p (v j)) = w := by
    funext j
    apply (H.equiv c hc p.val hp).injective
    change H.equiv c hc p.val hp (differentialValue R S Subtype.val hi p (v j)) =
      H.equiv c hc p.val hp (w j)
    rw [open_differential_coordinates hi K H c hne hc hd p hp hpd (v j)]
    simp only [v, w, d, LinearEquiv.apply_symm_apply]
  calc
    _ = evaluate (TangentSpace R p) k
        (smoothPullbackValue R S Subtype.val hi ω p) v :=
      Geo06.DifferentialForms.coefficients_evaluate D k d hd _ ⟨p, hpd⟩ I
    _ = evaluate (TangentSpace S p.val) k (ω p.val) (fun j => L p (v j)) :=
      Geo06.FormPullback.pullback_apply R S Subtype.val L k ω p v
    _ = evaluate (TangentSpace S p.val) k (ω p.val) w := congrArg _ hvw
    _ = _ := (Geo06.DifferentialForms.coefficients_evaluate C k c hc ω ⟨p.val, hp⟩ I).symm

theorem extension_regular : extension_regularType.{u} := by
  classical
  intro n a M _ S U R hi hR E hE C D r k ω hω hcompact c hc p
  let α := extendByZeroValue E ω
  change HasLocalContDiffExtensionAt r (fun q : c.source => (c q.val).val)
    (fun q => coefficients C k c hc α q) p
  by_cases hp : p.val ∈ (U : Set M)
  · let pU : U := ⟨p.val, hp⟩
    let hne : Nonempty U := ⟨pU⟩
    let d := c.subtypeRestr (s := U) hne
    have hd : d ∈ R.smoothStructure.val := restricted_chart_mem hR hc hne
    have hpd : pU ∈ d.source := by
      simpa only [d, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using p.property
    obtain ⟨V, hV, hpV, F, hF, hEq⟩ := hω d hd ⟨pU, hpd⟩
    obtain ⟨W, hW, hpre⟩ : ∃ W : Set (Euclidean n),
        IsOpen W ∧ Subtype.val ⁻¹' W = d.target := isOpen_induced_iff.mp d.open_target
    have hpW : (c p.val).val ∈ W := by
      change d pU ∈ Subtype.val ⁻¹' W
      rw [hpre]
      exact d.map_source hpd
    refine ⟨V ∩ W, hV.inter hW, ⟨hpV, hpW⟩, F, hF.mono inter_subset_left, ?_⟩
    intro q hq
    have hqd : c q.val ∈ d.target := by
      rw [← hpre]
      exact hq.2
    have hqU : q.val ∈ (U : Set M) := by
      have he : (d.symm (c q.val)).val = q.val :=
        (c.subtypeRestr_symm_apply hne hqd).trans (c.left_inv q.property)
      exact he ▸ (d.symm (c q.val)).property
    let qU : U := ⟨q.val, hqU⟩
    have hqsrc : qU ∈ d.source := by
      simpa only [d, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using q.property
    funext I
    calc
      F (c q.val).val I = coefficients D k d hd ω ⟨qU, hqsrc⟩ I :=
        congrFun (hEq ⟨qU, hqsrc⟩ hq.1) I
      _ = coefficients D k d hd (smoothPullbackValue R S Subtype.val hi α) ⟨qU, hqsrc⟩ I := by
        rw [restrict_extension hi E hE ω]
      _ = coefficients C k c hc α q I :=
        open_restriction_coefficients hi C D k α c hc hne hd qU q.property hqsrc I
  · have hs : supportValue α ⊆ (U : Set M) := by
      rw [(extension_support E k ω hcompact).1]
      rintro _ ⟨q, _, rfl⟩
      exact q.property
    have hopen : IsOpen (c.target ∩ c.symm ⁻¹' (supportValue α)ᶜ) :=
      c.isOpen_inter_preimage_symm isClosed_closure.isOpen_compl
    obtain ⟨V, hV, hpre⟩ : ∃ V : Set (Euclidean n),
        IsOpen V ∧ Subtype.val ⁻¹' V = c.target ∩ c.symm ⁻¹' (supportValue α)ᶜ :=
      isOpen_induced_iff.mp hopen
    have hpV : (c p.val).val ∈ V := by
      change c p.val ∈ Subtype.val ⁻¹' V
      rw [hpre]
      exact ⟨c.map_source p.property, by
        change c.symm (c p.val) ∉ supportValue α
        rw [c.left_inv p.property]
        exact fun h => hp (hs h)⟩
    refine ⟨V, hV, hpV, fun _ => 0, contDiffOn_const, ?_⟩
    intro q hq
    have hqt : c q.val ∈ c.target ∩ c.symm ⁻¹' (supportValue α)ᶜ := by
      rw [← hpre]
      exact hq
    have hz : α q.val = 0 := by
      by_contra hne
      have hnot : c.symm (c q.val) ∉ supportValue α := hqt.2
      rw [c.left_inv q.property] at hnot
      exact hnot (subset_closure hne)
    funext I
    simp [coefficients, hz]

theorem extension_continuous : extension_continuousType.{u} := by
  intro n a M _ S U R hi hR E hE C D k ω hω hcompact
  apply (Geo06.DifferentialForms.regular_iff_continuous C k _).mp
  exact extension_regular hi hR E hE C D 0 k ω
    ((Geo06.DifferentialForms.regular_iff_continuous D k ω).mpr hω) hcompact

theorem extension_derivative : extension_derivativeType.{u} := by
  intro n a M _ S U R hi hR E hE C D k ω hω hcompact
  let α := extendByZeroValue E ω
  let β := exteriorDerivativeValue D k ω
  have hα := extension_regular hi hR E hE C D 1 k ω hω hcompact
  have hnat := (Geo06.ExteriorDerivative.c1_naturality D C Subtype.val hi k α hα).2
  rw [restrict_extension hi E hE ω] at hnat
  funext p
  by_cases hp : p ∈ (U : Set M)
  · let q : U := ⟨p, hp⟩
    apply fiber_pullback_injective (V := TangentSpace R q) (W := TangentSpace S p) (k+1) (E q)
    have he := congrFun (restrict_extension hi E hE β) q
    have hd := congrFun hnat q
    exact (show fiberPullback (V := TangentSpace R q) (W := TangentSpace S p) (k+1) (E q).toLinearMap (exteriorDerivativeValue C k α p) =
        β q by simpa only [smoothPullbackValue, pullbackField, ← hE q] using hd).trans
      (show fiberPullback (V := TangentSpace R q) (W := TangentSpace S p) (k+1) (E q).toLinearMap (extendByZeroValue E β p) =
        β q by simpa only [smoothPullbackValue, pullbackField, ← hE q] using he).symm
  · change exteriorDerivativeValue C k α p = extendByZeroValue E β p
    rw [extendByZero_outside E β hp]
    by_contra hz
    have hmem : p ∈ supportValue α := support_derivative C k α hα (subset_closure hz)
    rw [(extension_support E k ω hcompact).1] at hmem
    obtain ⟨q, _, rfl⟩ := hmem
    exact hp q.property

end Open

end Geo06.FormSupport
