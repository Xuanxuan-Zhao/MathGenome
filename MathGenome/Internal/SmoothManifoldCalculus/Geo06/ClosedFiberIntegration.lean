import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ClosedFiberIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothFiberIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamComplex
import Mathlib.MeasureTheory.Integral.Prod
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberIntegralStokes
/-! Conditional deductions for D04.04 from the common intrinsic fiber integral. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
noncomputable section

namespace Geo06.ClosedFiberIntegration

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.MapClassData SmoothManifolds.BoundaryData
  SmoothManifolds.BoundaryRegularLevelData SmoothManifolds.TangentData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.ExteriorDerivativeData SmoothManifolds.OrientationData
  SmoothManifolds.LocalIntegrationData
open Specs.Geo06.ClosedFiberIntegration Specs.Geo06.VerticalBundle
  Specs.Geo06.OrientedFiberIntegral
  Specs.Geo06.FiberIntegralStokes
open Specs.Geo06.CompactFormComplex (compactFormsValue)
open Specs.Geo06.DeRhamComplex (CanonicalCalculus)
open Specs.Geo06.ExteriorDerivative (exteriorDerivativeValue)
open Specs.Geo06.FiberStokesProductCalculus (signedZero signedSmul signedAdd)
open Specs.Geo06.FormPullback (smoothPullbackValue)
open Specs.Geo06.OrientedIntegration (integralValue)
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Set

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

universe u

section

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
  {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}

private theorem boundary_isEmpty (h : intrinsicBoundary S = ∅) :
    IsEmpty (intrinsicBoundary S) :=
  ⟨fun x => by simpa only [h, mem_empty_iff_false] using x.property⟩

private theorem asFiberSubmersion (H : IsClosedFiberSubmersion S T p) :
    IsFiberSubmersion S T p := by
  obtain ⟨D, hD⟩ := SmoothManifolds.BoundaryRegularLevels.natural_boundary_exists S
  haveI := boundary_isEmpty H.source_boundary
  exact ⟨H.base_boundary, H.submersion, ⟨D, hD, fun x => isEmptyElim x⟩, H.proper⟩

private theorem compactForm_regular {C : CotangentBundle S} {A : ∀ j, FormBundle C j}
    {K : CanonicalCalculus C A} {k : ℕ} (ω : compactFormsValue K k) :
    IsRegularField C ⊤ k ω.val.val :=
  (Geo06.DifferentialForms.smooth_iff_regular C k (A k) ω.val.val).mp
    ((K.val.mem_forms k ω.val.val).mp ω.val.property)

private def compactForm {C : CotangentBundle S} {A : ∀ j, FormBundle C j}
    (K : CanonicalCalculus C A) {k : ℕ} {ω : Field S k}
    (hω : IsRegularField C ⊤ k ω) (hc : IsCompact (sectionSupport ω)) :
    compactFormsValue K k :=
  ⟨⟨ω, (K.val.mem_forms k ω).mpr
    ((Geo06.DifferentialForms.smooth_iff_regular C k (A k) ω).mpr hω)⟩, hc⟩

/-- In the projection formula the pulled-back multiplier may have arbitrary
support. The wedge still lies in the compact smooth domain. -/
theorem pullback_wedge_compact (C : CotangentBundle S) (D : CotangentBundle T)
    {j k : ℕ} (β : Field T j) (ω : Field S k)
    (hβ : IsRegularField D ⊤ j β) (hω : IsRegularField C ⊤ k ω)
    (hc : IsCompact (sectionSupport ω)) :
    IsRegularField C ⊤ (j + k) (fieldWedge (smoothPullbackValue S T p hp β) ω) ∧
    IsCompact (sectionSupport (fieldWedge (smoothPullbackValue S T p hp β) ω)) := by
  constructor
  · exact Geo06.DifferentialForms.wedge_regular C ⊤ j k _ ω
      (SmoothManifolds.ExteriorDerivativeResults.pullback_regular S T C D p hp _
        (Geo06.TangentDifferential.differential_spec S T p hp) j ⊤ β hβ) hω
  · apply hc.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro x hx hzero
    apply hx
    change SmoothManifolds.ExteriorData.wedge (V := TangentSpace S x) (k := j) (l := k)
      (smoothPullbackValue S T p hp β x) (ω x) = 0
    rw [hzero, map_zero]

private theorem fiberIntegral_negative (o : VerticalOrientation V) {k : ℕ} (ω : Field S k)
    (h : k < m - n) : fiberIntegral o ω = degreeZero T _ := by
  have hn : ¬ 0 ≤ (k : ℤ) - ((m - n : ℕ) : ℤ) := by omega
  haveI : Subsingleton (DegreeField T ((k : ℤ) - ((m - n : ℕ) : ℤ))) := by
    rw [DegreeField, ite_eq_right hn]
    infer_instance
  exact Subsingleton.elim _ _

private theorem fiberIntegral_empty_source (o : VerticalOrientation V)
    (H : IsFiberSubmersion S T p) [IsEmpty E] {k : ℕ} (ω : Field S k) :
    fiberIntegral o ω = degreeZero T _ := by
  by_cases hs : 0 ≤ (k : ℤ) - ((m - n : ℕ) : ℤ)
  · have hdeg : ((k : ℤ) - ((m - n : ℕ) : ℤ)).toNat + (m - n) = k := by omega
    have hreg : IsRegularField V.source ⊤ _ (hdeg.symm ▸ ω) :=
      fun _ _ x => isEmptyElim x.val
    have hz : fiberIntegralInDegree o (hdeg.symm ▸ ω) = 0 := by
      funext y
      exact Geo06.OrientedFiberIntegral.fiber_integral_empty o H _ hreg y
        ⟨fun x => isEmptyElim x.val⟩
    unfold fiberIntegral
    split
    · simp only [degreeZero, signedZero, dite_eq_left hs]
      exact congrArg (fun f => Eq.mpr (ite_eq_left hs) f) hz
    · contradiction
  · exact fiberIntegral_negative o ω (by omega)

private theorem cast_degreeZero {j j' : ℤ} (h : j = j') :
    (h ▸ degreeZero T j) = degreeZero T j' := by
  cases h
  rfl

private theorem cast_cancel {X Y : Type u} (h : X = Y) (y : Y) :
    Eq.mp h (Eq.mpr h y) = y := by
  cases h
  rfl

private theorem degreeSmul_zero (j : ℤ) (c : ℝ) :
    degreeSmul c (degreeZero T j) = degreeZero T j := by
  by_cases h : 0 ≤ j
  · have he : DegreeField T j = Field T j.toNat := ite_eq_left h
    simp only [degreeSmul, degreeZero, signedSmul, signedZero, dite_eq_left h]
    change Eq.mpr he (c • Eq.mp he (Eq.mpr he 0)) = Eq.mpr he 0
    rw [cast_cancel, smul_zero]
  · simp only [degreeSmul, signedSmul, dite_eq_right h]

private theorem degreeAdd_zero {j : ℤ} (ω : DegreeField T j) :
    degreeAdd ω (degreeZero T j) = ω := by
  by_cases h : 0 ≤ j
  · have he : DegreeField T j = Field T j.toNat := ite_eq_left h
    simp only [degreeAdd, degreeZero, signedAdd, signedZero, dite_eq_left h]
    change Eq.mpr he (Eq.mp he ω + Eq.mp he (Eq.mpr he 0)) = ω
    rw [cast_cancel, add_zero]
    exact cast_cancel he.symm ω
  · haveI : Subsingleton (DegreeField T j) := by
      rw [DegreeField, ite_eq_right h]
      infer_instance
    exact Subsingleton.elim _ _

end

theorem closed_fiber_integral_support_conditional :
    closed_fiber_integral_supportType.{u} := by
  intro m n a b E B _ _ S T p hp V o H l ω hω hc
  have H' := asFiberSubmersion H
  have hs := Geo06.SmoothFiberIntegration.fiber_integral_support o H' ω hω
  exact ⟨Geo06.SmoothFiberIntegration.fiber_integral_smooth o H' ω hω V.target,
    hs.2.1, hs.2.2 hc⟩

theorem compact_fiber_integral_conditional : compact_fiber_integralType.{u} := by
  classical
  intro m n a b E B _ _ S T p hp V o H ES BS K J l
  have H' := asFiberSubmersion H
  let push (ω : compactFormsValue K (l + (m - n))) : compactFormsValue J l :=
    let h := closed_fiber_integral_support_conditional o H
      ω.val.val (compactForm_regular ω) ω.property
    compactForm J h.1 h.2.2
  refine ⟨{
    toFun := push
    map_add' := fun α β => Subtype.ext (Subtype.ext ?_)
    map_smul' := fun c α => Subtype.ext (Subtype.ext ?_) }, fun _ => rfl⟩
  · exact Geo06.SmoothFiberIntegration.fiber_integral_add o H' α.val.val β.val.val
      (compactForm_regular α) (compactForm_regular β)
  · exact Geo06.SmoothFiberIntegration.fiber_integral_smul o H' c α.val.val
      (compactForm_regular α)

theorem closed_fiber_integral_below_rank_conditional : closed_fiber_integral_below_rankType.{u} := by
  intro m n a b E B _ _ S T p hp V o _ ES K k hk
  exact ⟨0, fun ω => ⟨rfl, fiberIntegral_negative o ω.val.val hk⟩⟩

theorem closed_fiber_integral_intrinsic_conditional : closed_fiber_integral_intrinsicType.{u} := by
  intro m n a b E B _ _ S T p hp V o H l ω hω
  exact Geo06.OrientedFiberIntegral.fiber_integral_spec o (asFiberSubmersion H) ω hω

theorem closed_fiber_integral_projection_conditional :
    closed_fiber_integral_projectionType.{u} := by
  intro m n a b E B _ _ S T p hp V o H j l β ω hβ hω _
  exact Geo06.SmoothFiberIntegration.fiber_integral_projection o (asFiberSubmersion H) β ω hβ hω

theorem closed_fiber_integral_projection_below_rank_conditional :
    closed_fiber_integral_projection_below_rankType.{u} := by
  intro m n a b E B _ _ S T p hp V o H j k l β ω hβ hω _ hk h
  exact Geo06.SmoothFiberIntegration.fiber_integral_projection_below_rank o (asFiberSubmersion H)
    β ω hβ hω hk h

theorem closed_fiber_integral_rank_zero_conditional :
    closed_fiber_integral_rank_zeroType.{u} := by
  intro m n a b E B _ _ S T p hp V o H hr l ω hω _
  exact Geo06.OrientedFiberIntegral.fiber_integral_rank_zero o (asFiberSubmersion H) hr ω hω

theorem closed_fiber_integral_commutes_conditional
    (hstokes : fiber_stokesType.{u}) (hzero : fiber_stokes_rank_zeroType.{u}) :
    closed_fiber_integral_commutesType.{u} := by
  intro m n a b E B _ _ S T p hp V o H k ω hω _
  have H' := asFiberSubmersion H
  by_cases hr : 0 < m - n
  · obtain ⟨D, hD⟩ := hstokes o H' H.surjective hr
    haveI := boundary_isEmpty H.source_boundary
    have hboundary := fiberIntegral_empty_source D.orientation D.submersion
      (smoothPullbackValue D.manifold S Subtype.val D.natural.1 ω)
    have he := hD ω hω
    rw [hboundary, cast_degreeZero, degreeSmul_zero, degreeAdd_zero] at he
    exact he
  · exact hzero o H' H.surjective (by omega) ω hω

section TopDegree

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
  {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}

private theorem source_dimension_ge (V : VerticalTangentBundle S T p hp) (x : E) : n ≤ m := by
  obtain ⟨hfin, hm⟩ := Geo06.TangentDerivations.tangent_dimension S x
  haveI := hfin
  have hn := (Geo06.TangentDerivations.tangent_dimension T (p x)).2
  have hs := (V.exact x).2.2
  rw [V.differential_eq x] at hs
  rw [← hm, ← hn]
  exact LinearMap.finrank_le_finrank_of_surjective hs

private theorem base_isEmpty_of_wrong_dimension (V : VerticalTangentBundle S T p hp)
    (H : IsClosedFiberSubmersion S T p)
    (h : ¬ n + (m - n) = m) : IsEmpty B := by
  refine ⟨fun y => ?_⟩
  obtain ⟨x, _⟩ := H.surjective y
  have hle := source_dimension_ge V x
  exact h (by omega)

private theorem topForm_cast {d : ℕ} (ω : CompactTopForm S) (h : m = d)
    (hω : IsRegularField V.source ⊤ m ω.field) :
    IsRegularField V.source ⊤ d (h ▸ ω.field) ∧
      IsCompact (sectionSupport (h ▸ ω.field : Field S d)) := by
  cases h
  exact ⟨hω, ω.compact_support⟩

theorem top_degree_compact
    (o : VerticalOrientation V) (H : IsClosedFiberSubmersion S T p)
    (ω : CompactTopForm S) (hω : IsRegularField V.source ⊤ m ω.field) :
    ∃ β : CompactTopForm T, β.field = topDegreeField o ω.field := by
  classical
  by_cases h : n + (m - n) = m
  · obtain ⟨hr, hc⟩ := topForm_cast ω h.symm hω
    obtain ⟨hr', _, hc'⟩ :=
      closed_fiber_integral_support_conditional o H _ hr hc
    let β : Field T n := fiberIntegralInDegree o (h.symm ▸ ω.field)
    refine ⟨⟨β, ?_, hc'⟩, ?_⟩
    · exact (Geo06.OrientedIntegration.continuous_top_form_iff V.target β).mpr
        (SmoothManifolds.ExteriorDerivativeResults.regular_continuous V.target n ⊤ β hr')
    · simp [β, topDegreeField, h]
  · haveI := base_isEmpty_of_wrong_dimension V H h
    refine ⟨⟨0, fun _ _ _ => continuous_of_discreteTopology, ?_⟩, ?_⟩
    · simp [sectionSupport]
    · simp [topDegreeField, h]

theorem top_degree_integral_empty
    [IsEmpty B] (p : E → B)
    (oB : Orientation T) (oE : Orientation S) (ω : CompactTopForm S)
    (β : CompactTopForm T) :
    integralValue oE ω = integralValue oB β := by
  haveI : IsEmpty E := ⟨fun x => isEmptyElim (p x)⟩
  rw [Geo06.OrientedIntegration.empty_integral S oE (integralValue oE)
    (Geo06.OrientedIntegration.integral_spec oE),
    Geo06.OrientedIntegration.empty_integral T oB (integralValue oB)
      (Geo06.OrientedIntegration.integral_spec oB)]

end TopDegree

open MeasureTheory in
/-- Lebesgue Fubini with the ordered coordinate split used by the base-first
coefficient. This includes zero-dimensional factors. -/
theorem integral_append {n r : ℕ} (f : Euclidean (n + r) → ℝ) (hf : Integrable f) :
    (∫ z, f z) = ∫ x : Euclidean n, ∫ y : Euclidean r, f (Fin.append x y) := by
  let rearrange := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + r) => ℝ)
    (finSumFinEquiv : Fin n ⊕ Fin r ≃ Fin (n + r))
  let uncurry := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin r => ℝ)).symm
  let e := uncurry.trans rearrange
  have hpreserve : MeasurePreserving e :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (n + r) => ℝ)
      (finSumFinEquiv : Fin n ⊕ Fin r ≃ Fin (n + r))).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin r => ℝ))
  have he (x : Euclidean n) (y : Euclidean r) : e (x, y) = Fin.append x y := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [e, uncurry, rearrange, MeasurableEquiv.coe_piCongrLeft,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.piCongrLeft,
        finSumFinEquiv_symm_apply_castAdd]
    · simp [e, uncurry, rearrange, MeasurableEquiv.coe_piCongrLeft,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.piCongrLeft,
        finSumFinEquiv_symm_apply_natAdd]
  calc
    (∫ z, f z) = ∫ q, f (e q) := (hpreserve.integral_comp' f).symm
    _ = ∫ x, ∫ y, f (e (x, y)) :=
      integral_prod (f ∘ e) (hpreserve.integrable_comp_of_integrable hf)
    _ = ∫ x : Euclidean n, ∫ y : Euclidean r, f (Fin.append x y) := by simp only [he]

section Localization

open SmoothManifolds.PartitionData Filter
open scoped Topology

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}

private theorem scalarSmooth_comp (hp : IsSmoothMap S T p) {ρ : B → ℝ}
    (hρ : ScalarSmooth T.smoothStructure.val ρ) :
    ScalarSmooth S.smoothStructure.val (ρ ∘ p) := by
  intro x
  refine ⟨(hρ (p x)).1.comp (hp x).1, ?_⟩
  intro c hc hx
  obtain ⟨d, hd, hy⟩ := T.smoothStructure.property.1.1 (p x)
  exact SmoothManifolds.LocalCoordinateExtension.comp
    (SmoothManifolds.LocalCoordinateExtension.precomp
      (ι := fun y => (d y).val) (f := fun y (_ : Fin 1) => ρ y)
      ((hρ (p x)).2 d hd hy) (hp x).1 rfl)
    ((hp x).2 c hc d hd hx hy)

private theorem regular_weighted {C : CotangentBundle S} {k : ℕ} {ω : Field S k}
    (hω : IsRegularField C ⊤ k ω) {ρ : E → ℝ}
    (hρ : ScalarSmooth S.smoothStructure.val ρ) :
    IsRegularField C ⊤ k (fun x => ρ x • ω x) := by
  intro c hc x
  obtain ⟨U, hU, hxU, F, hF, heF⟩ := hω c hc x
  obtain ⟨W, hW, hxW, G, hG, heG⟩ :=
    ((SmoothManifolds.scalarContDiffAt_iff ⊤ S.smoothStructure.val ρ x.val).mp
      (hρ x.val)).2 c hc x.property
  obtain ⟨O, hOG, hO, hxO⟩ := mem_nhds_iff.mp heG
  obtain ⟨A, hA, hAT⟩ := isOpen_induced_iff.mp (c.symm.isOpen_inter_preimage hO)
  have hxA : (c x.val).val ∈ A := by
    change c x.val ∈ Subtype.val ⁻¹' A
    rw [hAT]
    exact ⟨c.map_source x.property, by
      change c.symm (c x.val) ∈ O
      simpa only [c.left_inv x.property] using hxO⟩
  refine ⟨(W ∩ U) ∩ A, (hW.inter hU).inter hA, ⟨⟨hxW, hxU⟩, hxA⟩,
    fun z => G z • F z, ?_, ?_⟩
  · exact ((hG.mono inter_subset_left).smul (hF.mono inter_subset_right)).mono inter_subset_left
  · intro y hy
    have hyO : y.val ∈ O := by
      have hz : c y.val ∈ c.symm.source ∩ c.symm ⁻¹' O := by
        rw [← hAT]
        exact hy.2
      have hzO : c.symm (c y.val) ∈ O := hz.2
      simpa only [c.left_inv y.property] using hzO
    change G (c y.val).val • F (c y.val).val = _
    have he : G (c y.val).val = ρ y.val := hOG hyO
    rw [heF y hy.1.2, he]
    funext I
    simp [coefficients]

/-- Finite localization by pullbacks of a smooth partition on the base. -/
theorem compact_form_base_localization (hp : IsSmoothMap S T p)
    {C : CotangentBundle S} {A : ∀ k, FormBundle C k} {K : CanonicalCalculus C A}
    {k : ℕ} (ω : compactFormsValue K k) {ι : Type u}
    (U : ι → Set B) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ y, ∃ i, y ∈ U i) :
    ∃ (t : Finset ι) (η : ι → compactFormsValue K k),
      (∀ i, sectionSupport (η i).val.val ⊆ p ⁻¹' U i) ∧ ω = ∑ i ∈ t, η i := by
  classical
  obtain ⟨ρ, hρ, hsub⟩ := SmoothManifolds.exists_smooth_partition T U hU hcover
  have hcont : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).1
  have hpS (i : ι) : sectionSupport (ρ i ∘ p) ⊆ p ⁻¹' sectionSupport (ρ i) := by
    apply closure_minimal _ (isClosed_closure.preimage hcont)
    exact fun x hx => subset_closure hx
  let form (i : ι) : Field S k := fun x => ρ i (p x) • ω.val.val x
  have hS (i : ι) :
      sectionSupport (form i) ⊆ sectionSupport (ρ i ∘ p) ∩ sectionSupport ω.val.val :=
    SmoothManifolds.GlobalIntegrationResults.weight_support S k ω.val.val (ρ i ∘ p)
  let η (i : ι) : compactFormsValue K k :=
    compactForm K (regular_weighted (compactForm_regular ω) (scalarSmooth_comp hp (hρ.1 i)))
      (ω.property.of_isClosed_subset isClosed_closure ((hS i).trans inter_subset_right))
  have hfin := hρ.2.2.1.finite_nonempty_inter_compact (ω.property.image hcont)
  let t := hfin.toFinset
  refine ⟨t, η, fun i => (hS i).trans (inter_subset_left.trans ((hpS i).trans
    (preimage_mono (hsub i)))), ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext x
  simp only [Submodule.coe_sum, Finset.sum_apply]
  change ω.val.val x = ∑ i ∈ t, ρ i (p x) • ω.val.val x
  by_cases hx : ω.val.val x = 0
  · simp [hx]
  · have hidx : Function.support (fun i => ρ i (p x)) ⊆ t := by
      intro i hi
      exact hfin.mem_toFinset.mpr ⟨p x, subset_closure hi, ⟨x, subset_closure hx, rfl⟩⟩
    have hsum : ∑ i ∈ t, ρ i (p x) = 1 := by
      rw [← finsum_eq_sum_of_support_subset _ hidx]
      exact hρ.2.2.2 (p x)
    rw [← Finset.sum_smul, hsum, one_smul]

/-- Linearity reduces a comparison of the pushforward integral with the
source integral to forms supported over a single member of a base cover. -/
theorem linear_integrals_eq_of_base_cover (hp : IsSmoothMap S T p)
    {C : CotangentBundle S} {A : ∀ k, FormBundle C k} {K : CanonicalCalculus C A}
    {k : ℕ} {ι : Type u} (U : ι → Set B) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ y, ∃ i, y ∈ U i) (I J : compactFormsValue K k →ₗ[ℝ] ℝ)
    (hloc : ∀ i (ω : compactFormsValue K k), sectionSupport ω.val.val ⊆ p ⁻¹' U i →
      I ω = J ω) : I = J := by
  apply LinearMap.ext
  intro ω
  obtain ⟨t, η, hη, hsum⟩ := compact_form_base_localization hp ω U hU hcover
  calc
    I ω = I (∑ i ∈ t, η i) := congrArg I hsum
    _ = ∑ i ∈ t, I (η i) := map_sum I η t
    _ = ∑ i ∈ t, J (η i) := Finset.sum_congr rfl fun i _ => hloc i (η i) (hη i)
    _ = J (∑ i ∈ t, η i) := (map_sum J η t).symm
    _ = J ω := congrArg J hsum.symm

private def topFormOfCompactForm {C : CotangentBundle S}
    {A : ∀ k, FormBundle C k} (K : CanonicalCalculus C A)
    {k : ℕ} (htop : k = m) (ω : compactFormsValue K k) : CompactTopForm S := by
  subst k
  exact ⟨ω.val.val, (Geo06.OrientedIntegration.continuous_top_form_iff C ω.val.val).mpr
    (SmoothManifolds.ExteriorDerivativeResults.regular_continuous C m ⊤ ω.val.val
      (compactForm_regular ω)), ω.property⟩

/-- The existing oriented integral on smooth compact forms, with a degree
equality identifying the top degree. -/
def integral_compact_forms (o : Orientation S) {C : CotangentBundle S}
    {A : ∀ k, FormBundle C k} (K : CanonicalCalculus C A)
    {k : ℕ} (htop : k = m) : compactFormsValue K k →ₗ[ℝ] ℝ := by
  subst k
  let form := topFormOfCompactForm K rfl
  have hI := Geo06.OrientedIntegration.integral_spec o
  exact {
    toFun := fun ω => integralValue o (form ω)
    map_add' := fun α β => hI.1 (form α) (form β) (form (α + β)) rfl
    map_smul' := fun t α => hI.2.1 t (form α) (form (t • α)) rfl }

private theorem integral_compact_forms_apply (o : Orientation S) {C : CotangentBundle S}
    {A : ∀ k, FormBundle C k} (K : CanonicalCalculus C A)
    {k : ℕ} (htop : k = m) (ω : compactFormsValue K k) :
    integral_compact_forms o K htop ω = integralValue o (topFormOfCompactForm K htop ω) := by
  subst k
  rfl

/-- Once the equality holds for compact forms supported over each base open
set, it holds on the full compact domain of the pushforward. -/
theorem integral_compact_forms_eq_of_base_cover (hp : IsSmoothMap S T p)
    (oE : Orientation S) (oB : Orientation T)
    {C : CotangentBundle S} {D : CotangentBundle T}
    {A : ∀ k, FormBundle C k} {G : ∀ k, FormBundle D k}
    (K : CanonicalCalculus C A) (J : CanonicalCalculus D G)
    {k : ℕ} (htop : k = m) (push : compactFormsValue K k →ₗ[ℝ] compactFormsValue J n)
    {ι : Type u} (U : ι → Set B) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ y, ∃ i, y ∈ U i)
    (hloc : ∀ i (ω : compactFormsValue K k), sectionSupport ω.val.val ⊆ p ⁻¹' U i →
      integral_compact_forms oE K htop ω = integral_compact_forms oB J rfl (push ω)) :
    ∀ ω, integral_compact_forms oE K htop ω = integral_compact_forms oB J rfl (push ω) := by
  have he := linear_integrals_eq_of_base_cover hp U hU hcover
    (integral_compact_forms oE K htop) ((integral_compact_forms oB J rfl).comp push) hloc
  exact fun ω => DFunLike.congr_fun he ω

end Localization

section LocalIntegral

open SmoothManifolds.TangentBundleData SmoothManifolds.BoundaryOrientationData
open MeasureTheory

variable {m n r : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B}

/-- A signed coordinate comparison suffices on a piece supported in one
total chart and one base chart. -/
theorem integrals_eq_of_signed_coordinates (h : n + r = m)
    (oE : Orientation S) (oB : Orientation T) (ω : CompactTopForm S) (β : CompactTopForm T)
    (sE : SignedCharts S) (sB : SignedCharts T)
    (hsE : RepresentsSignedCharts oE.val sE) (hsB : RepresentsSignedCharts oB.val sB)
    (KE : FiberCoordinates S) (KB : FiberCoordinates T)
    (c : ModelChart m a E) (d : ModelChart n b B)
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (hω : sectionSupport ω.field ⊆ c.source) (hβ : sectionSupport β.field ⊆ d.source)
    (hcoeff : ∀ x : Euclidean n, signedCoordinateCoefficient sB KB d hd β.field x =
      ∫ y : Euclidean r, signedCoordinateCoefficient sE KE c hc ω.field
        (fun i => Fin.append x y (Fin.cast h.symm i))) :
    integralValue oE ω = integralValue oB β := by
  subst m
  rw [(Geo06.OrientedIntegration.integral_spec oE).2.2 sE hsE KE c hc ω hω,
    (Geo06.OrientedIntegration.integral_spec oB).2.2 sB hsB KB d hd β hβ]
  unfold coordinateIntegral
  rw [integral_append _ (Geo06.OrientedIntegration.coordinate_integrable S sE KE c hc ω hω)]
  exact congrArg (fun f : Euclidean n → ℝ => ∫ x, f x)
    (funext fun x => by simpa only [Fin.cast_refl, id_eq] using (hcoeff x).symm)

open scoped Topology in
/-- Coordinate projections and affine fiber slices have their indicated
linear parts as the actual intrinsic differentials. -/
theorem differential_of_affine_coordinates {p : E → B} (hp : IsSmoothMap S T p)
    (KE : FiberCoordinates S) (KB : FiberCoordinates T)
    (c : ModelChart m a E) (d : ModelChart n b B)
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (x : E) (hx : x ∈ c.source) (hy : p x ∈ d.source)
    (A : Euclidean m →L[ℝ] Euclidean n) (z : Euclidean n)
    (he : ∀ᶠ x' in 𝓝 x, A (c x').val + z = (d (p x')).val)
    (v : TangentSpace S x) :
    KB.equiv d hd (p x) hy (Specs.Geo06.TangentDifferential.differentialValue S T p hp x v) =
      A (KE.equiv c hc x hx v) := by
  have hj := Geo06.TangentDifferential.differential_jacobian S T p hp x _
    (Geo06.TangentDifferential.differential_spec S T p hp x)
    c d hc hd hx hy _ _ (KE.isCoordinates c hc x hx) (KB.isCoordinates d hd (p x) hy)
    univ (fun u => A u + z) isOpen_univ (mem_univ _)
    (A.contDiff.add contDiff_const).contDiffOn he v
  have hA : HasFDerivAt (fun u => A u + z) A (c x).val := A.hasFDerivAt.add_const z
  rwa [hA.fderiv] at hj

private theorem castExterior_smul {X : Type u} [AddCommGroup X] [Module ℝ X]
    {k l : ℕ} (h : k = l) (t : ℝ) (v : ⋀[ℝ]^k X) :
    castExterior h (t • v) = t • castExterior h v := by
  cases h
  rfl

private theorem signs_mul_of_positive {X : Type u} [AddCommGroup X] [Module ℝ X]
    (q : Module.Ray ℝ X) (v : X) (s t w : Bool)
    (h : IsPositive q (signValue s • v))
    (h' : IsPositive q ((signValue t * signValue w) • v)) :
    signValue s = signValue t * signValue w := by
  have hneg {z : X} (hp : IsPositive q z) (hn : IsPositive q (-z)) : False :=
    hp.1 (eq_zero_of_sameRay_self_neg ((ray_eq_iff hp.1 hn.1).mp (hp.2.trans hn.2.symm)))
  cases s <;> cases t <;> cases w <;> norm_num [signValue] at h h' ⊢
  all_goals first | exact hneg h h' | exact hneg h' h

/-- The sign of an ordered split frame is the product of its two signs.
Both determinant factors contribute, even when one is in exterior degree zero. -/
theorem base_first_split_sign {p : E → B} {hp : IsSmoothMap S T p}
    {V : VerticalTangentBundle S T p hp} {o : VerticalOrientation V}
    {oB : Orientation T} {oE : Orientation S} (ho : IsBaseFirstOrientation o oB oE)
    (h : n + (m - n) = m) (x : E)
    (L : TangentSpace T (p x) →ₗ[ℝ] TangentSpace S x)
    (hL : ∀ v, Specs.Geo06.TangentDifferential.differentialValue S T p hp x (L v) = v)
    (v : DeterminantLine T (p x))
    (w : ⋀[ℝ]^(m - n) ↥(verticalSpace S T p hp x))
    (sE sB sF : Bool)
    (hB : IsPositive (oB.val (p x)) (signValue sB • v))
    (hF : IsPositive (o.val x) (signValue sF • w))
    (hE : IsPositive (oE.val x) (signValue sE •
      castExterior h (exteriorPower.wedge ℝ (TangentSpace S x) n (m - n)
        (exteriorPower.map n L v)
        (exteriorPower.map (m - n) (verticalSpace S T p hp x).subtype w)))) :
    signValue sE = signValue sB * signValue sF := by
  apply signs_mul_of_positive _ _ sE sB sF hE
  simpa only [map_smul, LinearMap.smul_apply, smul_smul, castExterior_smul, mul_comm (signValue sF) (signValue sB)] using
    ho h x L hL (signValue sB • v) (signValue sF • w) hB hF

open private fiberDifferential_surjective fiber_integral_eq from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral

/-- Fiber contraction is supported on the intersection of the fiber with the
closed support upstairs. -/
theorem fiber_form_support {p : E → B} {hp : IsSmoothMap S T p}
    {V : VerticalTangentBundle S T p hp} {y : B} (G : FiberGeometry V y)
    {l : ℕ} {ω : Field S (l + (m - n))} {v : Fin l → TangentSpace T y}
    {η : Field G.manifold (m - n)} (hη : IsFiberForm G ω v η) :
    sectionSupport η ⊆ Subtype.val ⁻¹' sectionSupport ω := by
  apply closure_minimal _ (isClosed_closure.preimage continuous_subtype_val)
  intro x hx
  apply subset_closure
  intro hzero
  apply hx
  obtain ⟨C, _, _⟩ := Geo06.DifferentialForms.exists_formBundles G.manifold
  apply (Geo06.DifferentialForms.fiber_evaluation_bijective C x (m - n)).injective
  ext w
  choose lift hlift using fun i => fiberDifferential_surjective (V := V) x (v i)
  rw [hη x lift w hlift, hzero]
  simp

/-- If the total support is carried into one fiber chart, the intrinsic
contraction is integrated by that chart's signed coefficient. -/
theorem fiber_integral_in_one_chart {p : E → B} {hp : IsSmoothMap S T p}
    {V : VerticalTangentBundle S T p hp} (o : VerticalOrientation V)
    (H : IsClosedFiberSubmersion S T p)
    {y : B} (G : FiberGeometry V y) {l : ℕ}
    (ω : Field S (l + (m - n))) (hω : IsRegularField V.source ⊤ (l + (m - n)) ω)
    (v : Fin l → TangentSpace T y) (q : Orientation G.manifold) (η : CompactTopForm G.manifold)
    (hq : q.val = fiberRay G o) (hη : IsFiberForm G ω v η.field)
    (s : SignedCharts G.manifold) (hs : RepresentsSignedCharts q.val s)
    (K : FiberCoordinates G.manifold) (c : ModelChart (m - n) a (fiber p y))
    (hc : c ∈ G.manifold.smoothStructure.val)
    (hsupp : Subtype.val ⁻¹' sectionSupport ω ⊆ c.source) :
    evaluate (TangentSpace T y) l (fiberIntegralInDegree o ω y) v =
      coordinateIntegral s K c hc η.field :=
  (fiber_integral_eq (closed_fiber_integral_intrinsic_conditional o H ω hω).1
    G v q η hq hη).trans
    ((Geo06.OrientedIntegration.integral_spec q).2.2 s hs K c hc η
      ((fiber_form_support G hη).trans hsupp))

private theorem wedge_append {X : Type u} [AddCommGroup X] [Module ℝ X]
    {k l : ℕ} (v : Fin k → X) (w : Fin l → X) :
    exteriorPower.wedge ℝ X k l (exteriorPower.ιMulti ℝ k v) (exteriorPower.ιMulti ℝ l w) =
      exteriorPower.ιMulti ℝ (k + l) (Fin.append v w) := by
  apply Subtype.ext
  simp only [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_mul_ιMulti]

private theorem castExterior_ιMulti {X : Type u} [AddCommGroup X] [Module ℝ X]
    {k l : ℕ} (h : k = l) (v : Fin k → X) :
    castExterior h (exteriorPower.ιMulti ℝ k v) =
      exteriorPower.ιMulti ℝ l (fun i => v (Fin.cast h.symm i)) := by
  cases h
  rfl

/-- The pointwise signed coefficient in a frame split into lifted base slots
and fiber slots. The chart comparison uses this before integrating. -/
theorem signed_fiber_form_evaluation {p : E → B} {hp : IsSmoothMap S T p}
    {V : VerticalTangentBundle S T p hp} {o : VerticalOrientation V}
    {oB : Orientation T} {oE : Orientation S} (ho : IsBaseFirstOrientation o oB oE)
    (h : n + (m - n) = m) {y : B} (G : FiberGeometry V y) (x : fiber p y)
    (L : TangentSpace T (p x.val) →ₗ[ℝ] TangentSpace S x.val)
    (hL : ∀ v, Specs.Geo06.TangentDifferential.differentialValue S T p hp x.val (L v) = v)
    (uB : Fin n → TangentSpace T (p x.val)) (v : Fin n → TangentSpace T y)
    (hLift : ∀ i, fiberDifferential (hp := hp) x (L (uB i)) = v i)
    (uF : Fin (m - n) → TangentSpace G.manifold x)
    (ω : Field S (n + (m - n))) (η : Field G.manifold (m - n))
    (hη : IsFiberForm G ω v η) (sE sB sF : Bool)
    (hB : IsPositive (oB.val (p x.val)) (signValue sB • exteriorPower.ιMulti ℝ n uB))
    (hF : IsPositive (o.val x.val)
      (signValue sF • exteriorPower.ιMulti ℝ (m - n) (fun i => G.tangent.equiv x (uF i))))
    (hE : IsPositive (oE.val x.val)
      (signValue sE • exteriorPower.ιMulti ℝ m
        (fun i => Fin.append (fun j => L (uB j)) (fun j => (G.tangent.equiv x (uF j)).val)
          (Fin.cast h.symm i)))) :
    signValue sE * evaluate (TangentSpace S x.val) (n + (m - n)) (ω x.val)
      (Fin.append (fun j => L (uB j)) (fun j => (G.tangent.equiv x (uF j)).val)) =
    signValue sB * (signValue sF * evaluate (TangentSpace G.manifold x) (m - n) (η x) uF) := by
  have hsign := base_first_split_sign ho h x.val L hL
    (exteriorPower.ιMulti ℝ n uB)
    (exteriorPower.ιMulti ℝ (m - n) (fun i => G.tangent.equiv x (uF i)))
    sE sB sF hB hF (by
      simpa only [exteriorPower.map_apply_ιMulti, Function.comp_def, wedge_append,
        castExterior_ιMulti, Submodule.subtype_apply] using hE)
  rw [← hη x (fun j => L (uB j)) uF hLift, hsign, mul_assoc]

end LocalIntegral

section AdaptedCoordinates

open SmoothManifolds.TangentBundleData SmoothManifolds.BoundaryOrientationData
  SmoothManifolds.FormPullbackData
open MeasureTheory
open scoped Topology

private def joinCoordinates {n r m : ℕ} (h : n + r = m)
    (x : Euclidean n) (z : Euclidean r) : Euclidean m :=
  fun i => Fin.append x z (Fin.cast h.symm i)

private def splitCoordinates {n r m : ℕ} (h : n + r = m) :
    Euclidean m ≃L[ℝ] (Euclidean n × Euclidean r) where
  toFun w := (fun i => w (Fin.cast h (Fin.castAdd r i)), fun j => w (Fin.cast h (Fin.natAdd n j)))
  invFun w := joinCoordinates h w.1 w.2
  left_inv w := by
    funext i
    change Fin.append (fun j => w (Fin.cast h (Fin.castAdd r j)))
      (fun j => w (Fin.cast h (Fin.natAdd n j))) (Fin.cast h.symm i) = w i
    rw [Fin.append_castAdd_natAdd (f := fun j => w (Fin.cast h j))]
    change w (Fin.cast h (Fin.cast h.symm i)) = w i
    rw [Fin.cast_cast, Fin.cast_eq_self]
  right_inv w := by ext i <;> simp [joinCoordinates]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (continuous_pi fun _ => continuous_apply _).prodMk
    (continuous_pi fun _ => continuous_apply _)
  continuous_invFun := by
    apply continuous_pi
    intro i
    change Continuous (fun w : Euclidean n × Euclidean r => Fin.append w.1 w.2 (Fin.cast h.symm i))
    generalize Fin.cast h.symm i = j
    refine Fin.addCases (fun t => ?_) (fun t => ?_) j
    · simp only [Fin.append_left]
      exact (continuous_apply (A := fun _ : Fin n => ℝ) t).comp continuous_fst
    · simp only [Fin.append_right]
      exact (continuous_apply (A := fun _ : Fin r => ℝ) t).comp continuous_snd

private theorem splitCoordinates_apply {n r m : ℕ} (h : n + r = m) (w : Euclidean m) :
    splitCoordinates h w =
      (fun i => w (Fin.cast h (Fin.castAdd r i)), fun j => w (Fin.cast h (Fin.natAdd n j))) := rfl

@[simp] private theorem split_joinCoordinates {n r m : ℕ} (h : n + r = m)
    (x : Euclidean n) (z : Euclidean r) :
    splitCoordinates h (joinCoordinates h x z) = (x, z) := by
  simp [splitCoordinates_apply, joinCoordinates]

@[simp] private theorem join_splitCoordinates {n r m : ℕ} (h : n + r = m) (w : Euclidean m) :
    joinCoordinates h (splitCoordinates h w).1 (splitCoordinates h w).2 = w :=
  (splitCoordinates h).injective (split_joinCoordinates h _ _)

private theorem joinCoordinates_base_basis {n r m : ℕ} (h : n + r = m) (i : Fin n) :
    joinCoordinates h (Pi.single i 1) (0 : Euclidean r) =
      Pi.single (Fin.cast h (Fin.castAdd r i)) 1 := by
  apply (splitCoordinates h).injective
  rw [split_joinCoordinates, splitCoordinates_apply]
  ext j <;> simp [Pi.single_apply]
  intro hj
  have hv := congrArg Fin.val hj
  simp at hv
  omega

private theorem joinCoordinates_fiber_basis {n r m : ℕ} (h : n + r = m) (j : Fin r) :
    joinCoordinates h (0 : Euclidean n) (Pi.single j 1) =
      Pi.single (Fin.cast h (Fin.natAdd n j)) 1 := by
  apply (splitCoordinates h).injective
  rw [split_joinCoordinates, splitCoordinates_apply]
  ext i <;> simp [Pi.single_apply]
  intro hi
  have hv := congrArg Fin.val hi
  simp at hv
  omega

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
  {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}

local notation "r" => (m - n)

/-- Two charts in which the actual submersion takes the first coordinates. -/
private structure ProjectionChart (S : SmoothManifold m a E) (T : SmoothManifold n b B)
    (p : E → B) (h : n + r = m) where
  total : ModelChart m a E
  base : ModelChart n b B
  total_mem : total ∈ S.smoothStructure.val
  base_mem : base ∈ T.smoothStructure.val
  mapsTo : MapsTo p total.source base.source
  positive : ∀ x ∈ total.source, ∀ i, 0 < (total x).val i
  coordinates : ∀ x ∈ total.source, (base (p x)).val = (splitCoordinates h (total x).val).1

/-- The chart on the actual fiber is the corresponding coordinate slice. -/
private structure FiberChart {h : n + r = m} (C : ProjectionChart S T p h)
    {y : B} (G : FiberGeometry V y) where
  chart : ModelChart r a (fiber p y)
  chart_mem : chart ∈ G.manifold.smoothStructure.val
  source : chart.source = Subtype.val ⁻¹' C.total.source
  coordinates : ∀ x ∈ chart.source,
    (C.total x.val).val = joinCoordinates h (C.base y).val (chart x).val

private theorem FiberChart.mem_total {h : n + r = m} {C : ProjectionChart S T p h}
    {y : B} {G : FiberGeometry V y} (D : FiberChart C G)
    {x : fiber p y} (hx : x ∈ D.chart.source) : x.val ∈ C.total.source := by
  rw [D.source] at hx
  exact hx

private def changeFormDegree {k l : ℕ} (h : k = l) (ω : Field S k) : Field S l :=
  Eq.rec (motive := fun j _ => Field S j) ω h

private theorem ProjectionChart.differential {h : n + r = m} (C : ProjectionChart S T p h)
    (KE : FiberCoordinates S) (KB : FiberCoordinates T) (x : E) (hx : x ∈ C.total.source)
    (v : TangentSpace S x) :
    KB.equiv C.base C.base_mem (p x) (C.mapsTo hx)
      (Specs.Geo06.TangentDifferential.differentialValue S T p hp x v) =
      (splitCoordinates h (KE.equiv C.total C.total_mem x hx v)).1 := by
  let A := (ContinuousLinearMap.fst ℝ (Euclidean n) (Euclidean r)).comp
    (splitCoordinates h).toContinuousLinearMap
  apply differential_of_affine_coordinates hp KE KB C.total C.base C.total_mem C.base_mem
    x hx (C.mapsTo hx) A 0 ?_ v
  filter_upwards [C.total.open_source.mem_nhds hx] with z hz
  simpa [A] using (C.coordinates z hz).symm

private theorem FiberChart.differential {h : n + r = m} {C : ProjectionChart S T p h}
    {y : B} {G : FiberGeometry V y} (D : FiberChart C G)
    (KE : FiberCoordinates S) (KF : FiberCoordinates G.manifold)
    (x : fiber p y) (hx : x ∈ D.chart.source) (v : TangentSpace G.manifold x) :
    KE.equiv C.total C.total_mem x.val (D.mem_total hx) (G.tangent.equiv x v).val =
      joinCoordinates h 0 (KF.equiv D.chart D.chart_mem x hx v) := by
  let A := (splitCoordinates h).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (Euclidean n) (Euclidean r))
  have hA (z : Euclidean r) : A z = joinCoordinates h 0 z :=
    (splitCoordinates h).injective (by
      change splitCoordinates h ((splitCoordinates h).symm (0, z)) = _
      simp)
  have hEq : ∀ᶠ x' in 𝓝 x, A (D.chart x').val + joinCoordinates h (C.base y).val 0 =
      (C.total x'.val).val := by
    filter_upwards [D.chart.open_source.mem_nhds hx] with z hz
    rw [D.coordinates z hz, hA]
    apply (splitCoordinates h).injective
    simp
  rw [G.tangent.equiv_eq]
  exact (differential_of_affine_coordinates G.tangent.inclusion_smooth KF KE D.chart C.total
    D.chart_mem C.total_mem x hx (D.mem_total hx) A (joinCoordinates h (C.base y).val 0)
    hEq v).trans (hA _)

private def ProjectionChart.horizontalLift {h : n + r = m} (C : ProjectionChart S T p h)
    (KE : FiberCoordinates S) (KB : FiberCoordinates T) {x : E} (hx : x ∈ C.total.source) :
    TangentSpace T (p x) →ₗ[ℝ] TangentSpace S x :=
  (KE.equiv C.total C.total_mem x hx).symm.toLinearMap.comp
    ((splitCoordinates h).symm.toLinearEquiv.toLinearMap.comp
      ((LinearMap.inl ℝ _ _).comp (KB.equiv C.base C.base_mem (p x) (C.mapsTo hx)).toLinearMap))

private theorem ProjectionChart.horizontalLift_apply {h : n + r = m}
    (C : ProjectionChart S T p h) (KE : FiberCoordinates S) (KB : FiberCoordinates T)
    {x : E} (hx : x ∈ C.total.source) (v : TangentSpace T (p x)) :
    KE.equiv C.total C.total_mem x hx (C.horizontalLift KE KB hx v) =
      joinCoordinates h (KB.equiv C.base C.base_mem (p x) (C.mapsTo hx) v) 0 := by
  have hj (w : Euclidean n) :
      (splitCoordinates h).symm (w, (0 : Euclidean r)) = joinCoordinates h w 0 :=
    (splitCoordinates h).injective (by simp)
  simp [horizontalLift, hj]

private theorem ProjectionChart.horizontalLift_rightInverse {h : n + r = m}
    (C : ProjectionChart S T p h) (KE : FiberCoordinates S) (KB : FiberCoordinates T)
    {x : E} (hx : x ∈ C.total.source) (v : TangentSpace T (p x)) :
    Specs.Geo06.TangentDifferential.differentialValue S T p hp x (C.horizontalLift KE KB hx v) = v := by
  apply (KB.equiv C.base C.base_mem (p x) (C.mapsTo hx)).injective
  rw [C.differential KE KB x hx, C.horizontalLift_apply, split_joinCoordinates]

private theorem coordinateFrame_append {h : n + r = m} {C : ProjectionChart S T p h}
    {y : B} {G : FiberGeometry V y} (D : FiberChart C G)
    (KE : FiberCoordinates S) (KB : FiberCoordinates T) (KF : FiberCoordinates G.manifold)
    (x : fiber p y) (hx : x ∈ D.chart.source) :
    Fin.append
      (fun i => C.horizontalLift KE KB (D.mem_total hx)
        ((KB.equiv C.base C.base_mem (p x.val) (C.mapsTo (D.mem_total hx))).symm (Pi.single i 1)))
      (fun i => (G.tangent.equiv x ((KF.equiv D.chart D.chart_mem x hx).symm (Pi.single i 1))).val)
      = fun i => (KE.equiv C.total C.total_mem x.val (D.mem_total hx)).symm
        (Pi.single (Fin.cast h i) 1) := by
  funext i
  apply (KE.equiv C.total C.total_mem x.val (D.mem_total hx)).injective
  rw [LinearEquiv.apply_symm_apply]
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.append_left, C.horizontalLift_apply, LinearEquiv.apply_symm_apply,
      joinCoordinates_base_basis]
  · intro j
    rw [Fin.append_right, D.differential KE KF x hx, LinearEquiv.apply_symm_apply,
      joinCoordinates_fiber_basis]

private theorem topCoefficient_cast {d : ℕ} (h : d = m) (K : FiberCoordinates S)
    (c : ModelChart m a E) (hc : c ∈ S.smoothStructure.val)
    (x : E) (hx : x ∈ c.source) (ω : Field S d) :
    topCoefficient K c hc x hx (changeFormDegree h ω) =
      evaluate (TangentSpace S x) d (ω x)
        (fun i => (K.equiv c hc x hx).symm (Pi.single (Fin.cast h i) 1)) := by
  cases h
  rfl

private theorem positive_exterior_image {X Y : Type u}
    [AddCommGroup X] [AddCommGroup Y] [Module ℝ X] [Module ℝ Y]
    {k : ℕ} (e : X ≃ₗ[ℝ] Y) (q : Module.Ray ℝ (⋀[ℝ]^k Y))
    (t : ℝ) (w : Fin k → X)
    (hs : IsPositive (Module.Ray.map (exteriorEquiv k e.symm) q)
      (t • exteriorPower.ιMulti ℝ k w)) :
    IsPositive q (t • exteriorPower.ιMulti ℝ k (fun i => e (w i))) := by
  let A := exteriorEquiv k e.symm
  let z := t • exteriorPower.ιMulti ℝ k (fun i => e (w i))
  have hAz : A z = t • exteriorPower.ιMulti ℝ k w := by
    change exteriorPower.map k e.symm.toLinearMap
      (t • exteriorPower.ιMulti ℝ k (fun i => e (w i))) = _
    simp [Function.comp_def]
  have hpos : IsPositive (Module.Ray.map A q) (A z) := hAz.symm ▸ hs
  refine ⟨A.map_ne_zero_iff.mp hpos.1, (Module.Ray.map A).injective ?_⟩
  simpa only [Module.Ray.map_apply] using hpos.2

private theorem positive_vertical_frame {y : B} (G : FiberGeometry V y)
    (o : VerticalOrientation V) (x : fiber p y) (t : ℝ) (w : Fin r → TangentSpace G.manifold x)
    (hs : IsPositive (fiberRay G o x) (t • exteriorPower.ιMulti ℝ r w)) :
    IsPositive (o.val x.val)
      (t • exteriorPower.ιMulti ℝ r (fun i => G.tangent.equiv x (w i))) := by
  change IsPositive (Module.Ray.map
    (exteriorEquiv (E := ↥(verticalSpace S T p hp x.val)) (F := TangentSpace G.manifold x)
      r (G.tangent.equiv x).symm) (o.val x.val)) (t • exteriorPower.ιMulti ℝ r w) at hs
  exact @positive_exterior_image (TangentSpace G.manifold x)
    (↥(verticalSpace S T p hp x.val))
    (pointDerivations (germEvaluation G.manifold x)).addCommGroup
    (verticalAddCommGroup S T p hp x.val)
    (pointDerivations (germEvaluation G.manifold x)).module
    (verticalModule S T p hp x.val)
    r (G.tangent.equiv x) (o.val x.val) t w hs

set_option maxHeartbeats 2000000 in
private theorem signed_topCoefficient_projection {h : n + r = m} {C : ProjectionChart S T p h}
    {o : VerticalOrientation V} {oE : Orientation S} {oB : Orientation T}
    (ho : IsBaseFirstOrientation o oB oE)
    (sE : SignedCharts S) (sB : SignedCharts T)
    (hsE : RepresentsSignedCharts oE.val sE) (hsB : RepresentsSignedCharts oB.val sB)
    (KE : FiberCoordinates S) (KB : FiberCoordinates T)
    {y : B} {G : FiberGeometry V y} (D : FiberChart C G)
    (sF : SignedCharts G.manifold) (q : Orientation G.manifold)
    (hq : q.val = fiberRay G o) (hsF : RepresentsSignedCharts q.val sF)
    (KF : FiberCoordinates G.manifold) (hy : y ∈ C.base.source)
    (x : fiber p y) (hx : x ∈ D.chart.source)
    (ω : Field S (n + r)) (η : Field G.manifold r)
    (hη : IsFiberForm G ω (fun i => (KB.equiv C.base C.base_mem y hy).symm (Pi.single i 1)) η) :
    signValue (sE.sign C.total C.total_mem ⟨x.val, D.mem_total hx⟩) *
      topCoefficient KE C.total C.total_mem x.val (D.mem_total hx) (changeFormDegree h ω) =
    signValue (sB.sign C.base C.base_mem ⟨y, hy⟩) *
      (signValue (sF.sign D.chart D.chart_mem ⟨x, hx⟩) *
        topCoefficient KF D.chart D.chart_mem x hx η) := by
  obtain ⟨x, rfl⟩ := x
  let z : fiber p (p x) := ⟨x, rfl⟩
  let uB (i : Fin n) := (KB.equiv C.base C.base_mem (p x) hy).symm (Pi.single i 1)
  let uF (i : Fin r) := (KF.equiv D.chart D.chart_mem z hx).symm (Pi.single i 1)
  let L := C.horizontalLift KE KB (D.mem_total hx)
  have hL : ∀ v, Specs.Geo06.TangentDifferential.differentialValue S T p hp x (L v) = v :=
    C.horizontalLift_rightInverse KE KB (D.mem_total hx)
  have hLift : ∀ i, fiberDifferential (hp := hp) z (L (uB i)) = uB i := fun i => hL (uB i)
  have hframe := coordinateFrame_append D KE KB KF z hx
  have hB := hsB KB C.base C.base_mem ⟨p x, hy⟩
  have hF0 := hsF KF D.chart D.chart_mem ⟨z, hx⟩
  rw [hq] at hF0
  have hF := positive_vertical_frame G o z _ uF (by
    simpa [uF, SmoothManifolds.OrientationData.coordinateVector] using hF0)
  have hE := hsE KE C.total C.total_mem ⟨x, D.mem_total hx⟩
  have hframe' : (fun i => Fin.append (fun j => L (uB j))
      (fun j => (G.tangent.equiv z (uF j)).val) (Fin.cast h.symm i)) =
      (fun i => (KE.equiv C.total C.total_mem x (D.mem_total hx)).symm (Pi.single i 1)) := by
    funext i
    simpa [L, uB, uF] using congrFun hframe (Fin.cast h.symm i)
  have he := signed_fiber_form_evaluation ho h G z L hL uB uB hLift uF ω η hη
    (sE.sign C.total C.total_mem ⟨x, D.mem_total hx⟩) (sB.sign C.base C.base_mem ⟨p x, hy⟩)
    (sF.sign D.chart D.chart_mem ⟨z, hx⟩)
    (by simpa [uB, SmoothManifolds.OrientationData.coordinateVector] using hB) hF
    (by simpa [hframe', SmoothManifolds.OrientationData.coordinateVector] using hE)
  rw [topCoefficient_cast h]
  change signValue _ * evaluate _ _ _ _ =
    signValue _ * (signValue _ * evaluate _ _ _ uF)
  change Fin.append (fun j => L (uB j)) (fun j => (G.tangent.equiv z (uF j)).val) = _ at hframe
  rw [hframe] at he
  exact he


private def chartImage {k : ℕ} {c : ModelKind} {X : Type u} [TopologicalSpace X]
    (d : ModelChart k c X) : Set (Euclidean k) := Subtype.val '' d.target

private theorem chartImage_eq {k : ℕ} {c : ModelKind} {X : Type u} [TopologicalSpace X]
    (d : ModelChart k c X) : chartImage d = (fun x => (d x).val) '' d.source := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨d.symm w, d.map_target hw, congrArg Subtype.val (d.right_inv hw)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨d x, d.map_source hx, rfl⟩

private theorem signedCoefficient_on_chart {k : ℕ} {c : ModelKind} {X : Type u}
    [TopologicalSpace X] {M : SmoothManifold k c X}
    (s : SignedCharts M) (K : FiberCoordinates M) (d : ModelChart k c X)
    (hd : d ∈ M.smoothStructure.val) (ω : Field M k) (x : X) (hx : x ∈ d.source) :
    signedCoordinateCoefficient s K d hd ω (d x).val =
      signValue (s.sign d hd ⟨x, hx⟩) * topCoefficient K d hd x hx ω := by
  unfold signedCoordinateCoefficient extendModel
  rw [dite_eq_left (d x).property]
  change modelSignedCoefficient s K d hd ω (d x) = _
  simp only [modelSignedCoefficient, dite_eq_left (d.map_source hx), d.left_inv hx]

private theorem signedCoefficient_off_chart {k : ℕ} {c : ModelKind} {X : Type u}
    [TopologicalSpace X] {M : SmoothManifold k c X}
    (s : SignedCharts M) (K : FiberCoordinates M) (d : ModelChart k c X)
    (hd : d ∈ M.smoothStructure.val) (ω : Field M k) {z : Euclidean k}
    (hz : z ∉ chartImage d) :
    signedCoordinateCoefficient s K d hd ω z = 0 := by
  by_cases hm : z ∈ modelSet k c
  · have ht : (⟨z, hm⟩ : ModelSpace k c) ∉ d.target := fun h => hz ⟨_, h, rfl⟩
    simp [signedCoordinateCoefficient, extendModel, modelSignedCoefficient, hm, ht]
  · simp [signedCoordinateCoefficient, extendModel, hm]

private theorem FiberChart.target_iff {h : n + r = m} {C : ProjectionChart S T p h}
    {y : B} {G : FiberGeometry V y} (D : FiberChart C G) (hy : y ∈ C.base.source)
    (z : Euclidean r) :
    joinCoordinates h (C.base y).val z ∈ chartImage C.total ↔ z ∈ chartImage D.chart := by
  rw [chartImage_eq, chartImage_eq]
  constructor
  · rintro ⟨x, hx, hxz⟩
    have hxsplit := congrArg (splitCoordinates h) hxz
    rw [split_joinCoordinates] at hxsplit
    have hpx : p x = y := C.base.injOn (C.mapsTo hx) hy (Subtype.ext
      ((C.coordinates x hx).trans (congrArg Prod.fst hxsplit)))
    let w : fiber p y := ⟨x, hpx⟩
    have hw : w ∈ D.chart.source := D.source.symm ▸ hx
    refine ⟨w, hw, ?_⟩
    have hEq := D.coordinates w hw
    change (C.total x).val = _ at hEq
    change splitCoordinates h (C.total x).val = _ at hxsplit
    rw [hEq, split_joinCoordinates] at hxsplit
    exact congrArg Prod.snd hxsplit
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, D.mem_total hx, D.coordinates x hx⟩

private theorem ProjectionChart.outside_base {h : n + r = m} (C : ProjectionChart S T p h)
    {w : Euclidean n} (hw : w ∉ chartImage C.base) (z : Euclidean r) :
    joinCoordinates h w z ∉ chartImage C.total := by
  rw [chartImage_eq] at hw ⊢
  rintro ⟨x, hx, hEq⟩
  have hs := congrArg (splitCoordinates h) hEq
  rw [split_joinCoordinates] at hs
  exact hw ⟨p x, C.mapsTo hx, (C.coordinates x hx).trans (congrArg Prod.fst hs)⟩

private theorem field_cast_cancel {k l : ℕ} (h : k = l) (ω : Field S l) :
    changeFormDegree h (h.symm ▸ ω) = ω := by
  cases h
  rfl

private theorem support_field_cast {k l : ℕ} (h : k = l) (ω : Field S k) :
    sectionSupport (h ▸ ω : Field S l) = sectionSupport ω := by
  cases h
  rfl

set_option maxHeartbeats 3000000 in
private theorem signed_coordinate_projection
    {h : n + r = m} (C : ProjectionChart S T p h)
    (o : VerticalOrientation V) (H : IsClosedFiberSubmersion S T p)
    (oE : Orientation S) (oB : Orientation T) (ho : IsBaseFirstOrientation o oB oE)
    (ω : CompactTopForm S) (hω : IsRegularField V.source ⊤ m ω.field)
    (β : CompactTopForm T) (hβ : β.field = topDegreeField o ω.field)
    (hωC : sectionSupport ω.field ⊆ C.total.source)
    (slice : ∀ {y : B}, y ∈ C.base.source → ∀ G : FiberGeometry V y, Nonempty (FiberChart C G))
    (sE : SignedCharts S) (sB : SignedCharts T)
    (hsE : RepresentsSignedCharts oE.val sE) (hsB : RepresentsSignedCharts oB.val sB)
    (KE : FiberCoordinates S) (KB : FiberCoordinates T) (w : Euclidean n) :
    signedCoordinateCoefficient sB KB C.base C.base_mem β.field w =
      ∫ z : Euclidean r, signedCoordinateCoefficient sE KE C.total C.total_mem ω.field
        (joinCoordinates h w z) := by
  classical
  by_cases hw : w ∈ chartImage C.base
  · rw [chartImage_eq] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    obtain ⟨G⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hp (asFiberSubmersion H) V y
    obtain ⟨D⟩ := slice hy G
    obtain ⟨KF, _, _⟩ := Geo06.DifferentialForms.exists_formBundles G.manifold
    let ω' : Field S (n + r) := h.symm ▸ ω.field
    have hr := (topForm_cast ω h.symm hω).1
    let v (i : Fin n) := (KB.equiv C.base C.base_mem y hy).symm (Pi.single i 1)
    obtain ⟨q, η, hq, hη, _⟩ :=
      (closed_fiber_integral_intrinsic_conditional o H ω' hr).1 y G v
    obtain ⟨sF, hsF, _⟩ := SmoothManifolds.LocalIntegrationResults.orientation_signs G.manifold q
    have hsupp : Subtype.val ⁻¹' sectionSupport ω' ⊆ D.chart.source := by
      rw [D.source, support_field_cast]
      exact preimage_mono hωC
    have hval := fiber_integral_in_one_chart o H G ω' hr v q η hq hη sF hsF
      KF.tangent.fiberCoordinates D.chart D.chart_mem hsupp
    have htop : topCoefficient KB C.base C.base_mem y hy β.field =
        coordinateIntegral sF KF.tangent.fiberCoordinates D.chart D.chart_mem η.field := by
      rw [hβ]
      simp only [topDegreeField, dite_eq_left h]
      exact hval
    rw [signedCoefficient_on_chart sB KB C.base C.base_mem β.field y hy, htop]
    unfold coordinateIntegral
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ chartImage D.chart
    · rw [chartImage_eq] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      rw [← D.coordinates x hx, signedCoefficient_on_chart sE KE C.total C.total_mem ω.field
        x.val (D.mem_total hx), signedCoefficient_on_chart sF KF.tangent.fiberCoordinates D.chart
          D.chart_mem η.field x hx]
      have he := signed_topCoefficient_projection ho sE sB hsE hsB KE KB D sF q hq hsF
        KF.tangent.fiberCoordinates hy x hx ω' η.field hη
      have hc : changeFormDegree h ω' = ω.field := field_cast_cancel h ω.field
      rw [hc] at he
      exact he.symm
    · rw [signedCoefficient_off_chart sF KF.tangent.fiberCoordinates _ D.chart_mem η.field hz,
        mul_zero, signedCoefficient_off_chart sE KE _ C.total_mem ω.field
          (fun h => hz ((D.target_iff hy z).mp h))]
  · rw [signedCoefficient_off_chart sB KB C.base C.base_mem β.field hw]
    have hz (z : Euclidean r) : signedCoordinateCoefficient sE KE C.total C.total_mem ω.field
        (joinCoordinates h w z) = 0 :=
      signedCoefficient_off_chart sE KE _ C.total_mem ω.field (C.outside_base hw z)
    simp [hz]

private theorem integral_eq_of_projection_chart {h : n + r = m} (C : ProjectionChart S T p h)
    (o : VerticalOrientation V) (H : IsClosedFiberSubmersion S T p)
    (oE : Orientation S) (oB : Orientation T) (ho : IsBaseFirstOrientation o oB oE)
    (ω : CompactTopForm S) (hω : IsRegularField V.source ⊤ m ω.field)
    (β : CompactTopForm T) (hβ : β.field = topDegreeField o ω.field)
    (hωC : sectionSupport ω.field ⊆ C.total.source)
    (hβC : sectionSupport β.field ⊆ C.base.source)
    (slice : ∀ {y : B}, y ∈ C.base.source → ∀ G : FiberGeometry V y, Nonempty (FiberChart C G)) :
    integralValue oE ω = integralValue oB β := by
  obtain ⟨sE, hsE, _⟩ := SmoothManifolds.LocalIntegrationResults.orientation_signs S oE
  obtain ⟨sB, hsB, _⟩ := SmoothManifolds.LocalIntegrationResults.orientation_signs T oB
  exact integrals_eq_of_signed_coordinates h oE oB ω β sE sB hsE hsB
    V.source.tangent.fiberCoordinates V.target.tangent.fiberCoordinates C.total C.base
    C.total_mem C.base_mem hωC hβC
    (signed_coordinate_projection C o H oE oB ho ω hω β hβ hωC slice sE sB hsE hsB
      V.source.tangent.fiberCoordinates V.target.tangent.fiberCoordinates)


private theorem positive_mem_model {k : ℕ} {c : ModelKind} {x : Euclidean k}
    (h : ∀ i, 0 < x i) : x ∈ modelSet k c := by
  cases c with
  | euclidean => exact mem_univ _
  | halfSpace =>
    cases k with
    | zero => exact mem_univ _
    | succ k => exact (h (Fin.last k)).le

private theorem positive_mem_modelInterior {k : ℕ} {c : ModelKind} {x : Euclidean k}
    (h : ∀ i, 0 < x i) : x ∈ interior (modelSet k c) := by
  let z : ModelSpace k c := ⟨x, positive_mem_model h⟩
  apply not_not.mp
  intro hn
  have hf := (SmoothManifolds.mem_modelFace_iff_not_mem_interior z).mpr hn
  cases c with
  | euclidean => exact hf
  | halfSpace =>
    cases k with
    | zero => exact hf
    | succ k => exact (h (Fin.last k)).ne' hf

private theorem ProjectionChart.tail_mem_model {h : n + r = m} (C : ProjectionChart S T p h)
    (x : E) (hx : x ∈ C.total.source) : (splitCoordinates h (C.total x).val).2 ∈ modelSet r a :=
  positive_mem_model (fun j => C.positive x hx (Fin.cast h (Fin.natAdd n j)))

private theorem ProjectionChart.ambient_source {h : n + r = m} (C : ProjectionChart S T p h) :
    (SmoothManifolds.InteriorInverse.ambientChart C.total).source = C.total.source := by
  rw [SmoothManifolds.InteriorInverse.ambientChart_source]
  exact inter_eq_left.mpr fun x hx => positive_mem_modelInterior (C.positive x hx)

private theorem exists_slice_homeomorph {h : n + r = m} (C : ProjectionChart S T p h)
    {y : B} (hy : y ∈ C.base.source) (hsurj : Function.Surjective p) :
    ∃ f : ModelChart r a (fiber p y), f.source = Subtype.val ⁻¹' C.total.source ∧
      ∀ x ∈ f.source, (C.total x.val).val = joinCoordinates h (C.base y).val (f x).val := by
  classical
  let e := SmoothManifolds.InteriorInverse.ambientChart C.total
  let s : Set (fiber p y) := Subtype.val ⁻¹' C.total.source
  let j : ModelSpace r a → Euclidean m := fun w => joinCoordinates h (C.base y).val w.val
  have hj' (w : ModelSpace r a) :
      j w = (splitCoordinates h).symm ((C.base y).val, w.val) :=
    (splitCoordinates h).injective (by simp [j])
  have hj : Continuous j := by
    simp only [funext hj']
    exact (splitCoordinates h).symm.continuous.comp (continuous_const.prodMk continuous_subtype_val)
  have hs' (w : ModelSpace r a) (hw : j w ∈ e.target) :
      p (e.symm (j w)) = y := by
    have hx : e.symm (j w) ∈ C.total.source := C.ambient_source ▸ e.map_target hw
    apply C.base.injOn (C.mapsTo hx) hy
    apply Subtype.ext
    rw [C.coordinates _ hx]
    have he : (C.total (e.symm (j w))).val = j w := e.right_inv hw
    rw [he]
    simp [j]
  obtain ⟨x₀, hx₀⟩ := hsurj y
  let f : fiber p y → ModelSpace r a := fun x =>
    if hx : x.val ∈ C.total.source then
      ⟨(splitCoordinates h (C.total x.val).val).2, C.tail_mem_model x.val hx⟩
    else ⟨0, by cases a <;> cases r <;> simp [modelSet, halfSpaceSet]⟩
  have hf (x : fiber p y) (hx : x ∈ s) :
      (f x).val = (splitCoordinates h (C.total x.val).val).2 := by
    change x.val ∈ C.total.source at hx
    simp [f, hx]
  have hfj (x : fiber p y) (hx : x ∈ s) :
      j (f x) = (C.total x.val).val := by
    unfold j
    have hb := C.coordinates x.val hx
    rw [x.property] at hb
    rw [hf x hx, hb]
    exact join_splitCoordinates h _
  let g : ModelSpace r a → fiber p y := fun w =>
    if hw : j w ∈ e.target then ⟨e.symm (j w), hs' w hw⟩ else ⟨x₀, hx₀⟩
  have hg (w : ModelSpace r a) (hw : w ∈ j ⁻¹' e.target) : (g w).val = e.symm (j w) := by
    change j w ∈ e.target at hw
    simp [g, hw]
  have hfe (x : fiber p y) (hx : x ∈ s) : x.val ∈ e.source := C.ambient_source.symm ▸ hx
  let d : ModelChart r a (fiber p y) := {
    toFun := f
    invFun := g
    source := s
    target := j ⁻¹' e.target
    map_source' := fun x hx => by
      change j (f x) ∈ e.target
      rw [hfj x hx]
      exact e.map_source (hfe x hx)
    map_target' := fun w hw => by
      change (g w).val ∈ C.total.source
      rw [hg w hw, ← C.ambient_source]
      exact e.map_target hw
    left_inv' := fun x hx => by
      have hz : f x ∈ j ⁻¹' e.target := by
        change j (f x) ∈ e.target
        rw [hfj x hx]
        exact e.map_source (hfe x hx)
      apply Subtype.ext
      rw [hg _ hz, hfj x hx]
      exact e.left_inv (hfe x hx)
    right_inv' := fun w hw => by
      have hx : g w ∈ s := by
        change (g w).val ∈ C.total.source
        rw [hg w hw, ← C.ambient_source]
        exact e.map_target hw
      apply Subtype.ext
      rw [hf _ hx, hg w hw]
      have he : (C.total (e.symm (j w))).val = j w := e.right_inv hw
      rw [he]
      simp [j]
    open_source := C.total.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage hj
    continuousOn_toFun := by
      apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      have hf' : ContinuousOn (fun x : fiber p y => (splitCoordinates h (C.total x.val).val).2) s :=
        (splitCoordinates h).continuous.snd.comp_continuousOn
          (continuous_subtype_val.comp_continuousOn
            (C.total.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hz => hz)))
      exact hf'.congr hf
    continuousOn_invFun := by
      apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      exact (e.symm.continuousOn.comp hj.continuousOn (fun _ hw => hw)).congr hg }
  exact ⟨d, rfl, fun x hx => (hfj x hx).symm⟩


open SmoothManifolds.SliceData

private theorem chart_mem_of_compatible {k : ℕ} {c : ModelKind} {X : Type u}
    [TopologicalSpace X] (M : SmoothManifold k c X) (d : ModelChart k c X)
    (hd : CompatibleChart M d) : d ∈ M.smoothStructure.val := by
  let A := M.smoothStructure.val
  have hA : IsContDiffAtlas ⊤ (insert d A) := by
    refine ⟨?_, ?_⟩
    · intro x
      obtain ⟨c, hc, hx⟩ := M.smoothStructure.property.1.1 x
      exact ⟨c, mem_insert_of_mem _ hc, hx⟩
    · intro c hc e he
      rcases mem_insert_iff.mp hc with hcd | hc
      · subst c
        rcases mem_insert_iff.mp he with hed | he
        · subst e
          exact SmoothManifolds.contDiffCompatible_of_germs
            (fun x _ _ => SmoothManifolds.LocalCoordinateExtension.self _ _ _)
            (fun x _ _ => SmoothManifolds.LocalCoordinateExtension.self _ _ _)
        · exact SmoothManifolds.contDiffCompatible_of_germs
            (fun x hx hy => (hd e he x hx hy).1) (fun x hy hx => (hd e he x hx hy).2)
      · rcases mem_insert_iff.mp he with hed | he
        · subst e
          exact SmoothManifolds.contDiffCompatible_of_germs
            (fun x hx hy => (hd c hc x hy hx).2) (fun x hy hx => (hd c hc x hy hx).1)
        · exact M.smoothStructure.property.1.2 c hc e he
  have he := M.smoothStructure.property.2 (insert d A) hA (subset_insert d A)
  exact he ▸ mem_insert d A

set_option maxHeartbeats 2000000 in
private theorem slice_homeomorph_mem {h : n + r = m} (C : ProjectionChart S T p h)
    {y : B} (G : FiberGeometry V y) (hs : intrinsicBoundary S = ∅)
    (d : ModelChart r a (fiber p y))
    (hd : d.source = Subtype.val ⁻¹' C.total.source)
    (hcoord : ∀ x ∈ d.source, (C.total x.val).val = joinCoordinates h (C.base y).val (d x).val) :
    d ∈ G.manifold.smoothStructure.val := by
  apply chart_mem_of_compatible
  intro e he x hx heX
  have hxC : x.val ∈ C.total.source := by rw [hd] at hx; exact hx
  let P := (ContinuousLinearMap.snd ℝ (Euclidean n) (Euclidean r)).comp
    (splitCoordinates h).toContinuousLinearMap
  have hP : LocalCoordinateExtension ⊤ (fun z : fiber p y => (C.total z.val).val)
      (fun z => (d z).val) x := by
    refine ⟨univ, isOpen_univ, mem_univ _, P, P.contDiff.contDiffOn, ?_⟩
    filter_upwards [d.open_source.mem_nhds hx] with z hz
    change (splitCoordinates h (C.total z.val).val).2 = _
    rw [hcoord z hz, split_joinCoordinates]
  let A := (splitCoordinates h).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (Euclidean n) (Euclidean r))
  have hA (z : Euclidean r) : A z = joinCoordinates h 0 z :=
    (splitCoordinates h).injective (by
      change splitCoordinates h ((splitCoordinates h).symm (0, z)) = _
      simp)
  have hInto : ChartContDiffAt ⊤ d C.total Subtype.val x := by
    refine ⟨univ, isOpen_univ, mem_univ _, fun z => joinCoordinates h (C.base y).val 0 + A z,
      (contDiff_const.add A.contDiff).contDiffOn, ?_⟩
    filter_upwards [d.open_source.mem_nhds hx] with z hz
    rw [hcoord z hz, hA]
    apply (splitCoordinates h).injective
    simp
  have hinc := G.tangent.inclusion_smooth
  have hi : IsImmersionAt G.manifold S Subtype.val x :=
    (Geo06.ManifoldMapClasses.smooth_tangent_invariants G.manifold S Subtype.val hinc x).2.1.mpr
      (fun v w hEq => (G.tangent.equiv x).injective
        (Subtype.ext (by simpa only [G.tangent.equiv_eq] using hEq)))
  obtain ⟨hkn, e₁, he₁, hx₁, c₁, hc₁, hxC₁, W, hW, hxW, _, hform⟩ :=
    SmoothManifolds.SliceStructures.immersion_coordinates G.manifold S Subtype.val
      hinc x hi (SmoothManifolds.SliceStructures.interior_of_boundary_empty S hs x.val)
  have hmid : LocalCoordinateExtension ⊤ (fun z : fiber p y => (C.total z.val).val)
      (fun z => (c₁ z.val).val) x :=
    SmoothManifolds.LocalCoordinateExtension.precomp
      (ι := fun z : E => (C.total z).val) (f := fun z : E => (c₁ z).val)
      (hc₁ C.total C.total_mem x.val hxC₁ hxC).2 continuous_subtype_val.continuousAt rfl
  have hret : LocalCoordinateExtension ⊤ (fun z : fiber p y => (c₁ z.val).val)
      (fun z => (e₁ z).val) x := by
    refine ⟨univ, isOpen_univ, mem_univ _, sliceProjection hkn,
      (SmoothManifolds.SliceStructures.contDiff_sliceProjection hkn).contDiffOn, ?_⟩
    filter_upwards [hW.mem_nhds hxW] with z hz
    rw [(hform z hz).2, SmoothManifolds.SliceStructures.sliceProjection_embedding]
  exact ⟨SmoothManifolds.LocalCoordinateExtension.comp
      (SmoothManifolds.chartContDiffAt_of_compatible (G.manifold.smoothStructure.property.1.2
        e₁ he₁ e he) hx₁ heX)
      (SmoothManifolds.LocalCoordinateExtension.comp hret
        (SmoothManifolds.LocalCoordinateExtension.comp hmid hInto)),
    SmoothManifolds.LocalCoordinateExtension.comp hP ((hinc x).2 e he C.total C.total_mem heX hxC)⟩

private theorem exists_fiberChart {h : n + r = m} (C : ProjectionChart S T p h)
    (H : IsClosedFiberSubmersion S T p) {y : B} (hy : y ∈ C.base.source)
    (G : FiberGeometry V y) : Nonempty (FiberChart C G) := by
  obtain ⟨d, hsource, hcoord⟩ := exists_slice_homeomorph C hy H.surjective
  exact ⟨⟨d, slice_homeomorph_mem C G H.source_boundary d hsource hcoord, hsource, hcoord⟩⟩


open private compatible_full_coordinates from MathGenome.Internal.SmoothManifoldCalculus.Geo06.RegularLevelSubmanifolds

private theorem positive_chart {k : ℕ} {c : ModelKind} {X : Type u} [TopologicalSpace X]
    (M : SmoothManifold k c X) (e : ModelChart k .euclidean X)
    (he : CompatibleChart M e) (x : X) (hx : x ∈ e.source) (he0 : (e x).val = 0) :
    ∃ d : ModelChart k c X, d ∈ M.smoothStructure.val ∧ x ∈ d.source ∧
      ∀ z ∈ d.source, z ∈ e.source ∧ (d z).val = (e z).val + 1 ∧ ∀ i, 0 < (d z).val i := by
  let e₁ := (SmoothManifolds.InteriorInverse.ambientChart e).transHomeomorph
    (Homeomorph.addRight (1 : Euclidean k))
  let I := SmoothManifolds.InteriorInverse.modelInteriorChart k c
  let P : Set (Euclidean k) := {z | ∀ i, 0 < z i}
  have hP : IsOpen P := by
    have heq : P = ⋂ i : Fin k, (fun z : Euclidean k => z i) ⁻¹' Ioi (0 : ℝ) := by
      ext z
      simp [P]
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i)
  let U := e₁.source ∩ e₁ ⁻¹' P
  have hU : IsOpen U := e₁.isOpen_inter_preimage hP
  let d₀ := e₁.trans I.symm
  let d := d₀.restrOpen U hU
  have hx₁ : x ∈ e₁.source := by
    change x ∈ e.source ∩ (fun z => (e z).val) ⁻¹' interior (modelSet k .euclidean)
    exact ⟨hx, by simp [modelSet]⟩
  have he₁x : e₁ x = 1 := by change (e x).val + 1 = 1; simp [he0]
  have hxU : x ∈ U := ⟨hx₁, fun i => by simp [he₁x]⟩
  have hxd : x ∈ d.source := by
    refine ⟨⟨hx₁, ?_⟩, hxU⟩
    change e₁ x ∈ interior (modelSet k c)
    rw [he₁x]
    exact positive_mem_modelInterior (by simp)
  have hdata (z : X) (hz : z ∈ d.source) :
      z ∈ e.source ∧ (d z).val = (e z).val + 1 ∧ ∀ i, 0 < (d z).val i := by
    have hv : (d z).val = e₁ z := I.right_inv hz.1.2
    exact ⟨hz.1.1.1, hv, hv ▸ hz.2.2⟩
  refine ⟨d, chart_mem_of_compatible M d ?_, hxd, hdata⟩
  intro g hg z hz hzg
  have hze := (hdata z hz).1
  have hde : ChartContDiffAt ⊤ d e id z := by
    refine ⟨univ, isOpen_univ, mem_univ _, fun v => v - 1,
      (contDiff_id.sub contDiff_const).contDiffOn, ?_⟩
    filter_upwards [d.open_source.mem_nhds hz] with w hw
    change (d w).val - 1 = (e w).val
    rw [(hdata w hw).2.1, add_sub_cancel_right]
  have hed : ChartContDiffAt ⊤ e d id z := by
    refine ⟨univ, isOpen_univ, mem_univ _, fun v => v + 1,
      (contDiff_id.add contDiff_const).contDiffOn, ?_⟩
    filter_upwards [d.open_source.mem_nhds hz] with w hw using (hdata w hw).2.1.symm
  exact ⟨SmoothManifolds.LocalCoordinateExtension.comp (he g hg z hze hzg).1 hde,
    SmoothManifolds.LocalCoordinateExtension.comp hed (he g hg z hze hzg).2⟩

set_option maxHeartbeats 2500000 in
private theorem projectionChart_cover (h : n + r = m) (hp : IsSmoothMap S T p)
    (H : IsClosedFiberSubmersion S T p) (x : E) :
    ∃ C : ProjectionChart S T p h, x ∈ C.total.source := by
  obtain ⟨hnm, e, he, d, hd, c, t, hct, _⟩ :=
    Geo06.BoundarySubmersionFibers.interior_submersion_form S T p H.base_boundary hp x
      (by simp [H.source_boundary]) (H.submersion x)
  obtain ⟨hc, ht, hxc, hcx, hpt, htp, hmap, hpr⟩ := hct
  let Lm := (SmoothManifolds.InteriorConstantRank.toL2 m).symm
  let Ln := (SmoothManifolds.InteriorConstantRank.toL2 n).symm
  let C₀ := SmoothManifolds.RegularLevels.chartOfCoordinates c Lm
  let D₀ := SmoothManifolds.RegularLevels.chartOfCoordinates t Ln
  have hC₀ : CompatibleChart S C₀ := by
    intro g hg z hz hzg
    exact (compatible_full_coordinates S.smoothStructure.property.1 he c Lm hc g hg z hzg hz).symm
  have hD₀ : CompatibleChart T D₀ := by
    intro g hg z hz hzg
    exact (compatible_full_coordinates T.smoothStructure.property.1 hd t Ln ht g hg z hzg hz).symm
  have hCx : (C₀ x).val = 0 := by change Lm (c x) = 0; rw [hcx, map_zero]
  have hDx : (D₀ (p x)).val = 0 := by change Ln (t (p x)) = 0; rw [htp, map_zero]
  obtain ⟨C, hC, hxC, hCs⟩ := positive_chart S C₀ hC₀ x hxc hCx
  obtain ⟨D, hD, hxD, hDs⟩ := positive_chart T D₀ hD₀ (p x) hpt hDx
  have hp' : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).1
  let U := p ⁻¹' D.source
  have hU : IsOpen U := D.open_source.preimage hp'
  let Cr := C.restrOpen U hU
  have hCr : Cr ∈ S.smoothStructure.val := by
    apply chart_mem_of_compatible S Cr
    apply SmoothManifolds.SliceStructures.compatibleChart_restrOpen S C _ U hU
    intro e he z hzc hze
    exact ⟨SmoothManifolds.chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 C hC e he)
      hzc hze, SmoothManifolds.chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 e he C hC)
      hze hzc⟩
  refine ⟨⟨Cr, D, hCr, hD, fun z hz => hz.2, fun z hz => (hCs z hz.1).2.2, ?_⟩, ⟨hxC, hxD⟩⟩
  intro z hz
  have hzc : z ∈ c.source := (hCs z hz.1).1
  have hproj := hpr (c z) (c.map_source hzc)
  rw [c.left_inv hzc] at hproj
  rw [(hDs (p z) hz.2).2.1]
  change (D₀ (p z)).val + 1 = (splitCoordinates h (C z).val).1
  rw [(hCs z hz.1).2.1, splitCoordinates_apply]
  funext i
  change t (p z) i + 1 = c z (Fin.cast h (Fin.castAdd r i)) + 1
  have hi := congrArg (fun v : Specs.Geo06.InteriorConstantRank.E n => v i) hproj
  have hlt : i.val < m := i.isLt.trans_le hnm
  change t (p z) i = (if h' : i.val < n ∧ i.val < m then c z ⟨i.val, h'.2⟩ else 0) at hi
  rw [dite_eq_left ⟨i.isLt, hlt⟩] at hi
  exact congrArg (fun v : ℝ => v + 1) hi


private theorem changeFormDegree_inverse {k l : ℕ} (h : k = l) (ω : Field S k) :
    changeFormDegree h.symm (changeFormDegree h ω) = ω := by
  cases h
  rfl

private theorem topFormOfCompactForm_field {C : CotangentBundle S} {A : ∀ k, FormBundle C k}
    {K : CanonicalCalculus C A} {k : ℕ} (h : k = m) (ω : compactFormsValue K k) :
    (topFormOfCompactForm K h ω).field = changeFormDegree h ω.val.val := by
  subst k
  rfl

private theorem topFormOfCompactForm_regular {C : CotangentBundle S} {A : ∀ k, FormBundle C k}
    {K : CanonicalCalculus C A} {k : ℕ} (h : k = m) (ω : compactFormsValue K k) :
    IsRegularField C ⊤ m (topFormOfCompactForm K h ω).field := by
  subst k
  exact compactForm_regular ω

private theorem topFormOfCompactForm_support {C : CotangentBundle S} {A : ∀ k, FormBundle C k}
    {K : CanonicalCalculus C A} {k : ℕ} (h : k = m) (ω : compactFormsValue K k) :
    sectionSupport (topFormOfCompactForm K h ω).field = sectionSupport ω.val.val := by
  subst k
  rfl

private theorem compactTopForm_ext {α β : CompactTopForm S} (h : α.field = β.field) : α = β := by
  cases α
  cases β
  cases h
  rfl

set_option maxHeartbeats 3000000 in
private theorem integral_eq_of_projection_cover
    (o : VerticalOrientation V) (H : IsClosedFiberSubmersion S T p)
    (oB : Orientation T) (oE : Orientation S) (ho : IsBaseFirstOrientation o oB oE)
    (ω : CompactTopForm S) (hω : IsRegularField V.source ⊤ m ω.field)
    (h : n + r = m) {ES : ∀ k, FormBundle V.source k} {BS : ∀ k, FormBundle V.target k}
    (K : CanonicalCalculus V.source ES) (J : CanonicalCalculus V.target BS) :
    ∃ β : CompactTopForm T, β.field = topDegreeField o ω.field ∧
      integralValue oE ω = integralValue oB β := by
  classical
  obtain ⟨push, hpush⟩ := compact_fiber_integral_conditional o H K J n
  choose C hC using projectionChart_cover h hp H
  have hid : IsSmoothMap S S id :=
    Geo06.ManifoldMaps.manifoldContDiff_id _ _ S.smoothStructure.property.1
  let I := integral_compact_forms oE K h
  let Jpush := (integral_compact_forms oB J rfl).comp push
  have hpfield (w : compactFormsValue K (n + r)) :
      (topFormOfCompactForm J rfl (push w)).field = topDegreeField o (topFormOfCompactForm K h w).field := by
    change (push w).val.val = _
    rw [hpush w, topDegreeField, dite_eq_left h]
    change fiberIntegralInDegree o w.val.val =
      fiberIntegralInDegree o (changeFormDegree h.symm (topFormOfCompactForm K h w).field)
    rw [topFormOfCompactForm_field, changeFormDegree_inverse]
  have hglue : I = Jpush := by
    apply linear_integrals_eq_of_base_cover hid (fun x => (C x).total.source)
      (fun x => (C x).total.open_source) (fun x => ⟨x, hC x⟩)
    intro x w hw
    let α := topFormOfCompactForm K h w
    let β := topFormOfCompactForm J rfl (push w)
    have hr := compactForm_regular w
    have hαs : sectionSupport α.field ⊆ (C x).total.source := by
      rw [topFormOfCompactForm_support]
      exact hw
    have hβs : sectionSupport β.field ⊆ (C x).base.source := by
      change sectionSupport (push w).val.val ⊆ _
      rw [hpush w]
      exact (Geo06.SmoothFiberIntegration.fiber_integral_support
        o (asFiberSubmersion H) w.val.val hr).2.1.trans
        (image_subset_iff.mpr fun _ hz => (C x).mapsTo (hw hz))
    simp only [I, Jpush, LinearMap.comp_apply, integral_compact_forms_apply]
    exact integral_eq_of_projection_chart (C x) o H oE oB ho α
      (topFormOfCompactForm_regular h w) β (hpfield w) hαs hβs
      (fun hy G => exists_fiberChart (C x) H hy G)
  obtain ⟨hr, hc⟩ := topForm_cast ω h.symm hω
  let w : compactFormsValue K (n + r) := compactForm K hr hc
  have he : topFormOfCompactForm K h w = ω := by
    apply compactTopForm_ext
    rw [topFormOfCompactForm_field]
    exact field_cast_cancel h ω.field
  refine ⟨topFormOfCompactForm J rfl (push w), ?_, ?_⟩
  · simpa only [he] using hpfield w
  · have hi := DFunLike.congr_fun hglue w
    simpa only [I, Jpush, LinearMap.comp_apply, integral_compact_forms_apply, he] using hi

end AdaptedCoordinates

/-- Top-degree integration over the source is integration of the actual
base-first fiber pushforward over the oriented base. -/
theorem closed_fiber_integral_top_conditional :
    closed_fiber_integral_topType.{u} := by
  classical
  intro m n a b E B _ _ S T p hp V o H oB oE ho ω hω
  by_cases h : n + (m - n) = m
  · choose ES hES using fun k => Geo06.DifferentialForms.exists_formBundle V.source k
    choose BS hBS using fun k => Geo06.DifferentialForms.exists_formBundle V.target k
    obtain ⟨K⟩ := Geo06.DeRhamComplex.calculus_exists V.source ES
    obtain ⟨J⟩ := Geo06.DeRhamComplex.calculus_exists V.target BS
    exact integral_eq_of_projection_cover o H oB oE ho ω hω h K J
  · haveI := base_isEmpty_of_wrong_dimension V H h
    obtain ⟨β, hβ⟩ := top_degree_compact o H ω hω
    exact ⟨β, hβ, top_degree_integral_empty p oB oE ω β⟩


end Geo06.ClosedFiberIntegration

universe v8_closure_36d974178c138949_u0
theorem _root_.«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_below_rank» : _root_.«Specs».«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_below_rankType».{v8_closure_36d974178c138949_u0} :=
  @_root_.«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_below_rank_conditional».{v8_closure_36d974178c138949_u0}
theorem _root_.«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_commutes» : _root_.«Specs».«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_commutesType».{v8_closure_36d974178c138949_u0} :=
  @_root_.«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_commutes_conditional».{v8_closure_36d974178c138949_u0} (@_root_.«Geo06».«FiberIntegralStokes».«fiber_stokes».{v8_closure_36d974178c138949_u0}) (@_root_.«Geo06».«FiberIntegralStokes».«fiber_stokes_rank_zero».{v8_closure_36d974178c138949_u0})
theorem _root_.«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_intrinsic» : _root_.«Specs».«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_intrinsicType».{v8_closure_36d974178c138949_u0} :=
  @_root_.«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_intrinsic_conditional».{v8_closure_36d974178c138949_u0}
theorem _root_.«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_projection» : _root_.«Specs».«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_projectionType».{v8_closure_36d974178c138949_u0} :=
  @_root_.«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_projection_conditional».{v8_closure_36d974178c138949_u0}
theorem _root_.«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_projection_below_rank» : _root_.«Specs».«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_projection_below_rankType».{v8_closure_36d974178c138949_u0} :=
  @_root_.«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_projection_below_rank_conditional».{v8_closure_36d974178c138949_u0}
theorem _root_.«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_rank_zero» : _root_.«Specs».«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_rank_zeroType».{v8_closure_36d974178c138949_u0} :=
  @_root_.«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_rank_zero_conditional».{v8_closure_36d974178c138949_u0}
theorem _root_.«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_support» : _root_.«Specs».«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_supportType».{v8_closure_36d974178c138949_u0} :=
  @_root_.«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_support_conditional».{v8_closure_36d974178c138949_u0}
theorem _root_.«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_top» : _root_.«Specs».«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_topType».{v8_closure_36d974178c138949_u0} :=
  @_root_.«Geo06».«ClosedFiberIntegration».«closed_fiber_integral_top_conditional».{v8_closure_36d974178c138949_u0}
theorem _root_.«Geo06».«ClosedFiberIntegration».«compact_fiber_integral» : _root_.«Specs».«Geo06».«ClosedFiberIntegration».«compact_fiber_integralType».{v8_closure_36d974178c138949_u0} :=
  @_root_.«Geo06».«ClosedFiberIntegration».«compact_fiber_integral_conditional».{v8_closure_36d974178c138949_u0}
