import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ProperMapDegree
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DegreeRegularFiberNeighborhood
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SardOnManifolds
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Degree.RegularFibers

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DegreeIntegralScalar
/-! The signed count identifies the real scalar with an integer for proper
maps, including noncompact and disconnected sources. -/

set_option autoImplicit false

noncomputable section

open scoped Classical BigOperators Topology

namespace Geo06.ProperMapDegree

open Set
open _root_.SmoothManifolds (ModelKind differential_spec)
open _root_.SmoothManifolds.ModelData (sectionSupport)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.ExteriorDerivativeData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.OrientationProductData
  _root_.SmoothManifolds.LocalIntegrationData _root_.SmoothManifolds.MapClassData
  _root_.SmoothManifolds.FormPullbackData _root_.SmoothManifolds.DegreeResults
open _root_.SmoothManifolds.DegreeData (differentialSign)
open Specs.Geo06.ProperMapDegree
open Specs.Geo06.DegreeIntegralScalar
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.FormPullback (smoothPullbackValue)
open Specs.Geo06.OrientedIntegration (integralValue)

universe u

variable {n : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]

/-- Shrink the given evenly covered neighborhood so that each sheet fits in
its prescribed chart and is connected. Express each inverse as a partial
homeomorphism of the original manifolds for signed coordinate substitution. -/
private theorem connected_sheets
    (S : SmoothManifold n a M) (T : SmoothManifold n b N) (f : M → N)
    (hf : IsSmoothMap S T f) (hp : IsProper f)
    (hS : intrinsicBoundary S = ∅) (hT : intrinsicBoundary T = ∅)
    (y : N) (hy : IsRegularValue S T f y)
    (W : Set N) (hW : IsOpen W) (hyW : y ∈ W)
    (A : (f ⁻¹' {y}) → Set M) (hA : ∀ p, IsOpen (A p))
    (hpA : ∀ p, p.val ∈ A p) :
    (f ⁻¹' {y}).Finite ∧
    ∃ (V : Set N) (e : (f ⁻¹' {y}) → OpenPartialHomeomorph M N),
      IsOpen V ∧ y ∈ V ∧ V ⊆ W ∧
      (∀ p, p.val ∈ (e p).source ∧ (e p).target = V ∧
        (e p).source ⊆ A p ∧ IsConnected (e p).source ∧
        EqOn (e p) f (e p).source ∧
        ManifoldSmoothOn T.smoothStructure.val S.smoothStructure.val (e p).symm (e p).target) ∧
      Pairwise (fun p r => Disjoint (e p).source (e r).source) ∧
      f ⁻¹' V = ⋃ p, (e p).source := by
  let := _root_.SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace T.topologicalManifold
  obtain ⟨hfin, V₀, hV₀, hy₀, U, hU, hpU, hdisj, hcover, hsheet⟩ :=
    DegreeRegularFiberNeighborhood.regularFiberNeighborhood S T f hS hT hf hp y hy
  let := hfin.fintype
  have hinj (p : f ⁻¹' {y}) : InjOn f (U p) := by
    obtain ⟨g, hg⟩ := hsheet p
    intro x hx z hz h
    have heq : g.toEquiv ⟨x, hx⟩ = g.toEquiv ⟨z, hz⟩ :=
      Subtype.ext ((hg ⟨x, hx⟩).trans (h.trans (hg ⟨z, hz⟩).symm))
    exact congrArg Subtype.val (g.toEquiv.injective heq)
  choose e₀ hp₀ he₀ _ hs₀ using fun p : f ⁻¹' {y} =>
    regular_point_inverse S T f hf hS hT p.val (hy p.val p.property)
  let e₁ (p : f ⁻¹' {y}) := (e₀ p).restrOpen (U p ∩ A p) ((hU p).inter (hA p))
  have hp₁ (p : f ⁻¹' {y}) : p.val ∈ (e₁ p).source := ⟨hp₀ p, hpU p, hpA p⟩
  have he₁ (p : f ⁻¹' {y}) : EqOn (e₁ p) f (e₁ p).source := fun _ hx => he₀ p hx.1
  have hy₁ (p : f ⁻¹' {y}) : y ∈ (e₁ p).target := by
    have hm := (e₁ p).map_source (hp₁ p)
    rwa [he₁ p (hp₁ p), show f p.val = y from p.property] at hm
  let W₀ := (V₀ ∩ W) ∩ ⋂ p, (e₁ p).target
  have hW₀ : IsOpen W₀ :=
    (hV₀.inter hW).inter (isOpen_iInter_of_finite fun p => (e₁ p).open_target)
  have hyW₀ : y ∈ W₀ := ⟨⟨hy₀, hyW⟩, mem_iInter.mpr hy₁⟩
  let V := connectedComponentIn W₀ y
  have hsub : V ⊆ W₀ := connectedComponentIn_subset W₀ y
  have hV : IsOpen V := hW₀.connectedComponentIn
  have hyV : y ∈ V := mem_connectedComponentIn hyW₀
  let e (p : f ⁻¹' {y}) := (e₁ p).trans (OpenPartialHomeomorph.ofSet V hV)
  have ht (p : f ⁻¹' {y}) : (e p).target = V := by
    change V ∩ id ⁻¹' (e₁ p).target = V
    exact inter_eq_left.mpr (fun _ hz => mem_iInter.mp (hsub hz).2 p)
  have he (p : f ⁻¹' {y}) : EqOn (e p) f (e p).source := fun _ hx => he₁ p hx.1
  have heU (p : f ⁻¹' {y}) : (e p).source ⊆ U p := fun _ hx => hx.1.2.1
  refine ⟨hfin, V, e, hV, hyV, fun _ hz => (hsub hz).1.2, ?_, ?_, ?_⟩
  · intro p
    refine ⟨?_, ht p, fun _ hx => hx.1.2.2, ?_, he p, ?_⟩
    · change p.val ∈ (e₁ p).source ∧ (e₁ p) p.val ∈ V
      exact ⟨hp₁ p, by rwa [he₁ p (hp₁ p), p.property]⟩
    · have hc : IsConnected (e p).target := (ht p).symm ▸
        isConnected_connectedComponentIn_iff.mpr hyW₀
      simpa only [(e p).symm_image_target_eq_source] using
        hc.image (e p).symm (e p).continuousOn_symm
    · intro z hz
      have hm : z ∈ (e₁ p).target := mem_iInter.mp (hsub (ht p ▸ hz)).2 p
      exact hs₀ p z hm.1
  · intro p r hpr
    exact (hdisj hpr).mono (heU p) (heU r)
  · ext x
    constructor
    · intro hx
      have hx₀ : x ∈ f ⁻¹' V₀ := (hsub hx).1.1
      rw [hcover] at hx₀
      obtain ⟨p, hpₓ⟩ := mem_iUnion.mp hx₀
      have htarget : f x ∈ (e p).target := (ht p).symm ▸ hx
      have hback := (e p).map_target htarget
      have hfx : f ((e p).symm (f x)) = f x :=
        (he p hback).symm.trans ((e p).right_inv htarget)
      have hx' : (e p).symm (f x) = x := hinj p (heU p hback) hpₓ hfx
      exact mem_iUnion.mpr ⟨p, hx' ▸ hback⟩
    · intro hx
      obtain ⟨p, hpₓ⟩ := mem_iUnion.mp hx
      have hm := (e p).map_source hpₓ
      rwa [ht p, he p hpₓ] at hm

private def IntegrationScalar {S : SmoothManifold n a M} {T : SmoothManifold n b N}
    (o : Orientation S) (q : Orientation T) (f : M → N)
    (hf : IsSmoothMap S T f) (A : CotangentBundle T) (r : ℝ) : Prop :=
  ∀ η : CompactTopForm T, IsRegularField A ⊤ n η.field →
    ∃ ξ : CompactTopForm S,
      ξ.field = smoothPullbackValue S T f hf η.field ∧
      integralValue o ξ = r * integralValue q η

/-- Integrate an integral-one test form supported in the common target
neighborhood. Each sliced pullback is a signed copy under substitution. -/
private theorem scalar_at_regular_value
    (S : SmoothManifold n a M) (T : SmoothManifold n b N) (f : M → N)
    (hf : IsSmoothMap S T f) (hp : IsProper f)
    (hS : intrinsicBoundary S = ∅) (hT : intrinsicBoundary T = ∅)
    (o : Orientation S) (q : Orientation T)
    (y : N) (hy : IsRegularValue S T f y) :
    ∃ hfin : (f ⁻¹' {y}).Finite,
      ∀ (A : CotangentBundle T) (r : ℝ), IntegrationScalar o q f hf A r →
        r = ((∑ p ∈ hfin.toFinset, differentialSign o q p
          (differentialValue S T f hf p) : ℤ) : ℝ) := by
  obtain ⟨d, hd, hyd⟩ := T.smoothStructure.property.1.1 y
  choose c hc hpc using fun p : f ⁻¹' {y} => S.smoothStructure.property.1.1 p.val
  obtain ⟨hfin, V, e, hV, hyV, hVd, he, hdisj, hpre⟩ :=
    connected_sheets S T f hf hp hS hT y hy d.source d.open_source hyd
      (fun p => (c p).source) (fun p => (c p).open_source) hpc
  let := hfin.fintype
  refine ⟨hfin, ?_⟩
  intro A r hr
  let I := integralValue o
  let J := integralValue q
  have hI := OrientedIntegration.integral_spec o
  have hJ := OrientedIntegration.integral_spec q
  obtain ⟨B⟩ := _root_.SmoothManifolds.ExteriorAlgebraResults.exists_formBundle A n
  obtain ⟨η, hηsm, hηV, hηunit⟩ :=
    _root_.SmoothManifolds.DegreeForms.exists_unit_integral_form T hT q A B J hJ y V hV hyV
  have hηreg : IsRegularField A ⊤ n η.field :=
    (_root_.SmoothManifolds.ExteriorDerivativeResults.smooth_coefficients A n B η.field).mp hηsm
  obtain ⟨ξ, hξ, hscalar⟩ := hr η hηreg
  have hrξ : I ξ = r := by
    change I ξ = r * J η at hscalar
    rwa [hηunit, mul_one] at hscalar
  let L := differentialValue S T f hf
  have hL : ∀ x, _root_.SmoothManifolds.DifferentialData.IsDifferential S T f x (L x) :=
    differential_spec S T f hf
  have hξpull : ξ.field = pullbackField S T f L η.field := hξ
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).1
  have hξsupp : sectionSupport ξ.field ⊆ f ⁻¹' sectionSupport η.field := by
    rw [hξpull]
    exact _root_.SmoothManifolds.GlobalIntegrationResults.pullback_support S T f hcont L n η.field
  have hcover : sectionSupport ξ.field ⊆ ⋃ p, (e p).source := by
    rw [← hpre]
    exact fun _ hx => hηV (hξsupp hx)
  let hclosed := closed_inter_of_disjoint_cover (fun p => (e p).source)
    (fun p => (e p).open_source) hdisj (sectionSupport ξ.field) isClosed_closure hcover
  let α (p : f ⁻¹' {y}) := sliceTopForm ξ (e p).source (e p).open_source (hclosed p)
  let E := differentialEquivExtension S T f L
  have hEeq (p : f ⁻¹' {y}) (x : M) (hx : x ∈ (e p).source) :
      (E x).toLinearMap = L x := by
    obtain ⟨_, _, _, _, hforward, hinverse⟩ := he p
    exact differentialEquivExtension_eq S T f L x
      (local_inverse_differential_bijective S T f (e p) hforward hinverse x hx (L x) (hL x))
  have hslice (p : f ⁻¹' {y}) : I (α p) = (differentialSign o q p.val (L p.val) : ℝ) := by
    obtain ⟨hpp, ht, hcsource, hconn, hforward, _⟩ := he p
    have hdiff (x : M) (hx : x ∈ (e p).source) :
        _root_.SmoothManifolds.DifferentialData.IsDifferential S T f x (E x).toLinearMap := by
      rw [hEeq p x hx]
      exact hL x
    have hsupp : sectionSupport (α p).field ⊆ sectionSupport ξ.field ∩ (e p).source :=
      sliceField_support (e p).source ξ.field (hclosed p)
    have hpull (x : M) (hx : x ∈ (e p).source) :
        (α p).field x = pullbackField S T f (fun z => (E z).toLinearMap) η.field x := by
      change sliceField (e p).source ξ.field x = _
      simp only [sliceField, ite_eq_left hx, hξpull, pullbackField, hEeq p x hx]
    have hηlocal : sectionSupport η.field ⊆ d.source ∩ (e p).target := by
      rw [ht]
      exact fun _ hz => ⟨hVd (hηV hz), hηV hz⟩
    have hsign := orientationSign_eq_on_inverse_sheet S T f hf (e p) hconn o q E hdiff p.val hpp
    have hsub := partial_constant_sign_substitution S T f hf (e p) hforward E hdiff
      (α p) η hpull o q I J hI hJ (c p) d (hc p) hd hcsource
      (hsupp.trans inter_subset_right) (hsupp.trans (inter_subset_left.trans hξsupp))
      hηlocal (orientationSign o q E p.val) hsign
    rw [hηunit, mul_one] at hsub
    have hsignp := differentialSign_eq o q E p.val
    rw [hEeq p p.val hpp] at hsignp
    exact hsub.trans hsignp.symm
  calc
    r = I ξ := hrξ.symm
    _ = ∑ p : f ⁻¹' {y}, I (α p) :=
      integral_disjoint_slices (fun p => (e p).source) (fun p => (e p).open_source)
        hdisj ξ hcover o I hI
    _ = ∑ p : f ⁻¹' {y}, (differentialSign o q p.val (L p.val) : ℝ) :=
      Finset.sum_congr rfl fun p _ => hslice p
    _ = _ := by
      rw [Int.cast_sum]
      exact finite_set_sum _ hfin (fun p => (differentialSign o q p (L p) : ℝ))

private theorem exists_regular_value [Nonempty N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    (f : M → N) (hf : IsSmoothMap S T f) : ∃ y, IsRegularValue S T f y := by
  cases n with
  | zero =>
    obtain ⟨y⟩ := ‹Nonempty N›
    refine ⟨y, ?_⟩
    intro p hp
    by_contra hcrit
    have hm : y ∈ Specs.Geo06.SardOnManifolds.criticalValuesValue S T f := ⟨p, hcrit, hp⟩
    simp only [SardOnManifolds.criticalValues_target_zero S T f hf, mem_empty_iff_false] at hm
  | succ n =>
    exact (SardOnManifolds.regularValues_dense S T f hf (Nat.succ_pos n)).nonempty

private theorem exists_degree_with_fibers (hreal : real_scalar_exists_uniqueType.{u})
    [ConnectedSpace N] (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    (hS : intrinsicBoundary S = ∅) (hT : intrinsicBoundary T = ∅)
    (o : Orientation S) (q : Orientation T) (f : M → N)
    (hf : IsSmoothMap S T f) (hp : IsProper f) :
    ∃ d, IntegralFormula o q f hf d ∧ FiberFormula o q f hf d := by
  obtain ⟨y, hy⟩ := exists_regular_value S T f hf
  obtain ⟨hfin, hsum⟩ := scalar_at_regular_value S T f hf hp hS hT o q y hy
  let d := ∑ p ∈ hfin.toFinset, differentialSign o q p (differentialValue S T f hf p)
  refine ⟨d, ?_, ?_⟩
  · intro A η hη
    obtain ⟨r, hr, _⟩ := hreal S T hS hT o q A f hf hp
    have hrd : r = (d : ℝ) := hsum A r hr
    obtain ⟨ξ, hξ, hI⟩ := hr η hη
    exact ⟨ξ, hξ, hrd ▸ hI⟩
  · intro z hz
    obtain ⟨hzfin, hzsum⟩ := scalar_at_regular_value S T f hf hp hS hT o q z hz
    obtain ⟨A⟩ := _root_.SmoothManifolds.BundleOperations.exists_cotangent T
    obtain ⟨r, hr, _⟩ := hreal S T hS hT o q A f hf hp
    refine ⟨hzfin, Int.cast_injective (α := ℝ) ?_⟩
    exact (hsum A r hr).symm.trans (hzsum A r hr)

private theorem integral_formula_unique (hunit : exists_unit_integralType.{u})
    [ConnectedSpace N] {S : SmoothManifold n a M} {T : SmoothManifold n b N}
    (hT : intrinsicBoundary T = ∅) (o : Orientation S) (q : Orientation T)
    (f : M → N) (hf : IsSmoothMap S T f) {d e : ℤ}
    (hd : IntegralFormula o q f hf d) (he : IntegralFormula o q f hf e) : d = e := by
  obtain ⟨A⟩ := _root_.SmoothManifolds.BundleOperations.exists_cotangent T
  obtain ⟨η, hη, hηunit⟩ := hunit T hT q A
  obtain ⟨ξ, hξ, hdI⟩ := hd A η hη
  obtain ⟨ζ, hζ, heI⟩ := he A η hη
  have heq : ξ = ζ := compactTopForm_ext (hξ.trans hζ.symm)
  rw [hηunit, mul_one, heq] at hdI
  rw [hηunit, mul_one] at heI
  exact Int.cast_injective (α := ℝ) (hdI.symm.trans heI)

noncomputable def degree_conditional : degreeType.{u} := @degreeValue.{u}

theorem degree_exists_unique_conditional (hreal : real_scalar_exists_uniqueType.{u})
    (hunit : exists_unit_integralType.{u}) : degree_exists_uniqueType.{u} := by
  intro n a b M N _ _ _ S T hS hT o q f hf hp
  obtain ⟨d, hd, _⟩ := exists_degree_with_fibers hreal S T hS hT o q f hf hp
  exact ⟨d, hd, fun e he => integral_formula_unique hunit hT o q f hf he hd⟩

theorem degree_spec_conditional (hreal : real_scalar_exists_uniqueType.{u})
    (hunit : exists_unit_integralType.{u}) : degree_specType.{u} := by
  intro n a b M N _ _ _ S T hS hT o q f hf hp
  obtain ⟨d, hd, hfiber⟩ := exists_degree_with_fibers hreal S T hS hT o q f hf hp
  have hdegree : IntegralFormula o q f hf (degreeValue hS hT o q f hf hp) :=
    Classical.epsilon_spec ⟨d, hd⟩
  have heq := integral_formula_unique hunit hT o q f hf hdegree hd
  exact ⟨hdegree, heq.symm ▸ hfiber⟩

end Geo06.ProperMapDegree

universe v8_closure_97444e01d94b0803_u0
noncomputable def _root_.«Geo06».«ProperMapDegree».«degree» : _root_.«Specs».«Geo06».«ProperMapDegree».«degreeType».{v8_closure_97444e01d94b0803_u0} :=
  @_root_.«Geo06».«ProperMapDegree».«degree_conditional».{v8_closure_97444e01d94b0803_u0}
theorem _root_.«Geo06».«ProperMapDegree».«degree_exists_unique» : _root_.«Specs».«Geo06».«ProperMapDegree».«degree_exists_uniqueType».{v8_closure_97444e01d94b0803_u0} :=
  @_root_.«Geo06».«ProperMapDegree».«degree_exists_unique_conditional».{v8_closure_97444e01d94b0803_u0} (@_root_.«Geo06».«DegreeIntegralScalar».«real_scalar_exists_unique».{v8_closure_97444e01d94b0803_u0}) (@_root_.«Geo06».«DegreeIntegralScalar».«exists_unit_integral».{v8_closure_97444e01d94b0803_u0})
theorem _root_.«Geo06».«ProperMapDegree».«degree_spec» : _root_.«Specs».«Geo06».«ProperMapDegree».«degree_specType».{v8_closure_97444e01d94b0803_u0} :=
  @_root_.«Geo06».«ProperMapDegree».«degree_spec_conditional».{v8_closure_97444e01d94b0803_u0} (@_root_.«Geo06».«DegreeIntegralScalar».«real_scalar_exists_unique».{v8_closure_97444e01d94b0803_u0}) (@_root_.«Geo06».«DegreeIntegralScalar».«exists_unit_integral».{v8_closure_97444e01d94b0803_u0})
