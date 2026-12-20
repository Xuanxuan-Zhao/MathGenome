import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.ProjectiveFibre
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Projectivization
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.OrientationClass
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.RealProjectiveRing
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace Geo0702.Spin.ProjectiveFibre

open CategoryTheory
open Specs.Geo0702.Spin.ProjectiveFibre
open P202Specs.RealProjectiveHomology P202Specs.RealProjectiveRing
open P202Specs.CupProduct P202Specs.SingularChains
open P202Specs.CohomologyPairs (ordinaryCochains)

set_option backward.isDefEq.respectTransparency false

theorem standardPowerBasis : StandardPowerBasis := by
  intro μ m x hx
  cases m with
  | zero =>
    refine ⟨?_, (Classical.choice (P202.Cohomology.RealProjectiveRing.completeRing μ).1).above⟩
    intro j hj
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    exact P202.Cohomology.RealProjectiveRing.degreeZeroUnitGenerator 0 _
  | succ m =>
    obtain ⟨G⟩ := (P202.Cohomology.RealProjectiveRing.completeRing μ).2 m
    have hG : G.geometry.ordinaryClass ≠ 0 := by
      exact P202.Cohomology.RealProjectiveRing.hyperplaneOrdinaryNonzero m G.geometry
    have he := P202.Cohomology.RealProjectiveRing.nonzeroCohomologyClassUnique (m+1) 1
      (by omega) x G.geometry.ordinaryClass (hx (by omega)) hG
    rw [he]
    refine ⟨fun j hj => ?_, G.presentation.above⟩
    rw [← G.powers_eq]
    exact G.presentation.generators j hj

section Transfer

open P202.CupProduct (cycleCochainEquiv
  classMap classMap_surjective homologyπ_eq_zero_iff_positive homologyπ_eq_zero_iff_zero)

universe a b
variable {X : TopCat.{a}} {Y : TopCat.{b}}

private def mapSimplex (e : X ≃ₜ Y) (n : ℕ) : Simplex X n ≃ Simplex Y n :=
  (simplexEquiv X n).trans (({
    toFun := fun s => (e : C(X, Y)).comp s
    invFun := fun s => (e.symm : C(Y, X)).comp s
    left_inv := fun s => by
      ext z
      exact e.symm_apply_apply (s z)
    right_inv := fun s => by
      ext z
      exact e.apply_symm_apply (s z)
  } : _ ≃ _).trans (simplexEquiv Y n).symm)

private theorem mapSimplex_face (e : X ≃ₜ Y) (n : ℕ) (i : Fin (n+2))
    (s : Simplex X (n+1)) :
    mapSimplex e n (face i s) = face i (mapSimplex e (n+1) s) := by
  apply (simplexEquiv Y n).injective
  simp only [mapSimplex, Equiv.trans_apply, Equiv.apply_symm_apply,
    P202.SingularChains.simplexEquiv_face]
  rfl

private theorem mapSimplex_interval (e : X ≃ₜ Y) {n : ℕ} (s : Simplex X n)
    (j k : ℕ) (h : j+k ≤ n) :
    mapSimplex e k (P202Specs.AlexanderWhitney.interval s j k h) =
      P202Specs.AlexanderWhitney.interval (mapSimplex e n s) j k h := by
  apply (simplexEquiv Y k).injective
  simp only [mapSimplex, Equiv.trans_apply, Equiv.apply_symm_apply,
    P202.AlexanderWhitney.interval_continuous]
  rfl

/-- Change the universe of cochains by precomposing on the singular basis. -/
private def cochainTransfer (e : X ≃ₜ Y) (n : ℕ) : Cochain F₂ Y n ≃ₗ[F₂] Cochain F₂ X n :=
  let L := Finsupp.mapDomain.linearEquiv F₂ F₂ (mapSimplex e n)
  { toFun := fun c => c.comp L.toLinearMap
    invFun := fun c => c.comp L.symm.toLinearMap
    left_inv := fun c => LinearMap.ext fun s => congrArg c (L.apply_symm_apply s)
    right_inv := fun c => LinearMap.ext fun s => congrArg c (L.symm_apply_apply s)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private theorem cochainTransfer_single (e : X ≃ₜ Y) (n : ℕ) (c : Cochain F₂ Y n)
    (s : Simplex X n) :
    cochainTransfer e n c (Finsupp.single s 1) = c (Finsupp.single (mapSimplex e n s) 1) := by
  change c (Finsupp.mapDomain (mapSimplex e n) (Finsupp.single s 1)) = _
  rw [Finsupp.mapDomain_single]

private theorem cochainTransfer_delta (e : X ≃ₜ Y) (n : ℕ) (c : Cochain F₂ Y n) :
    cochainTransfer e (n+1) (delta F₂ Y n c) =
      delta F₂ X n (cochainTransfer e n c) := by
  apply (Finsupp.basisSingleOne : Module.Basis _ F₂ (Chains F₂ X (n+1))).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne, cochainTransfer_single, delta,
    LinearMap.lcomp_apply, chainBoundary]
  erw [P202.SingularChains.boundary_single F₂ F₂ Y, P202.SingularChains.boundary_single F₂ F₂ X]
  simp only [map_sum, map_zsmul, cochainTransfer_single, mapSimplex_face]

private theorem cochainTransfer_cup (e : X ≃ₜ Y) (p q : ℕ)
    (c : Cochain F₂ Y p) (d : Cochain F₂ Y q) :
    cochainTransfer e (p+q) (cup F₂ Y p q c d) =
      cup F₂ X p q (cochainTransfer e p c) (cochainTransfer e q d) := by
  apply (Finsupp.basisSingleOne : Module.Basis _ F₂ (Chains F₂ X (p+q))).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne, cochainTransfer_single,
    (P202.CupProduct.cochainLaws F₂).1, mapSimplex_interval]

private theorem cochainTransfer_one (e : X ≃ₜ Y) :
    cochainTransfer e 0 (oneCochain F₂ Y) = oneCochain F₂ X := by
  apply (Finsupp.basisSingleOne : Module.Basis _ F₂ (Chains F₂ X 0)).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne, cochainTransfer_single]
  simp [oneCochain, augmentationLinear, sumCoefficients]

private def transferredCycles (e : X ≃ₜ Y) (n : ℕ) :
    (ordinaryCochains F₂ F₂ Y).cycles (n : ℤ) ≃ₗ[F₂]
      (ordinaryCochains F₂ F₂ X).cycles (n : ℤ) :=
  (cycleCochainEquiv F₂ Y n).trans
    (((cochainTransfer e n).submoduleMap (delta F₂ Y n).ker).trans
      ((LinearEquiv.ofEq _ _ (by
        ext c
        constructor
        · rintro ⟨d, hd, rfl⟩
          change delta F₂ X n (cochainTransfer e n d) = 0
          rw [← cochainTransfer_delta, show delta F₂ Y n d = 0 from hd, map_zero]
        · intro hc
          refine ⟨(cochainTransfer e n).symm c, ?_, (cochainTransfer e n).apply_symm_apply c⟩
          apply (cochainTransfer e (n+1)).injective
          rw [cochainTransfer_delta, LinearEquiv.apply_symm_apply, map_zero]
          exact hc)).trans (cycleCochainEquiv F₂ X n).symm))

private theorem transferredCycles_value (e : X ≃ₜ Y) (n : ℕ)
    (c : (ordinaryCochains F₂ F₂ Y).cycles (n : ℤ)) :
    cocycleValue F₂ X n (transferredCycles e n c) =
      cochainTransfer e n (cocycleValue F₂ Y n c) := by
  change ((cycleCochainEquiv F₂ X n) (transferredCycles e n c)).val = _
  simp only [transferredCycles, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- Precomposition carries coboundaries to coboundaries in both directions. -/
private theorem transferredCycles_class_eq_zero (e : X ≃ₜ Y) (n : ℕ)
    (c : (ordinaryCochains F₂ F₂ Y).cycles (n : ℤ)) :
    classMap F₂ X n (transferredCycles e n c) = 0 ↔ classMap F₂ Y n c = 0 := by
  cases n with
  | zero =>
    change (ordinaryCochains F₂ F₂ X).homologyπ 0 (transferredCycles e 0 c) = 0 ↔
      (ordinaryCochains F₂ F₂ Y).homologyπ 0 c = 0
    rw [homologyπ_eq_zero_iff_zero, homologyπ_eq_zero_iff_zero,
      map_eq_zero_iff _ (transferredCycles e 0).injective]
  | succ n =>
    rw [homologyπ_eq_zero_iff_positive, homologyπ_eq_zero_iff_positive, transferredCycles_value]
    constructor
    · rintro ⟨d, hd⟩
      refine ⟨(cochainTransfer e n).symm d, (cochainTransfer e (n+1)).injective ?_⟩
      rw [cochainTransfer_delta, LinearEquiv.apply_symm_apply, hd]
    · rintro ⟨d, hd⟩
      exact ⟨cochainTransfer e n d, by rw [← cochainTransfer_delta, hd]⟩

private def transferredClassMap (e : X ≃ₜ Y) (n : ℕ) : H F₂ Y n →ₗ[F₂] H F₂ X n :=
  (classMap F₂ Y n).liftOfSurjective (classMap_surjective F₂ Y n)
    ⟨(classMap F₂ X n).comp (transferredCycles e n).toLinearMap, fun c hc =>
      (transferredCycles_class_eq_zero e n c).2 hc⟩

private theorem transferredClassMap_rep (e : X ≃ₜ Y) (n : ℕ)
    (c : (ordinaryCochains F₂ F₂ Y).cycles (n : ℤ)) :
    transferredClassMap e n (classMap F₂ Y n c) = classMap F₂ X n (transferredCycles e n c) := by
  simp [transferredClassMap]

private def transferredClass (e : X ≃ₜ Y) (n : ℕ) : H F₂ Y n ≃ₗ[F₂] H F₂ X n :=
  LinearEquiv.ofBijective (transferredClassMap e n) (by
    constructor
    · apply (LinearMap.ker_eq_bot).mp
      rw [LinearMap.ker_eq_bot']
      intro a ha
      obtain ⟨c, rfl⟩ := classMap_surjective F₂ Y n a
      rw [transferredClassMap_rep] at ha
      exact (transferredCycles_class_eq_zero e n c).1 ha
    · intro a
      obtain ⟨c, rfl⟩ := classMap_surjective F₂ X n a
      obtain ⟨d, rfl⟩ := (transferredCycles e n).surjective c
      exact ⟨classMap F₂ Y n d, transferredClassMap_rep e n d⟩)

private theorem transferredClass_rep (e : X ≃ₜ Y) (n : ℕ)
    (c : (ordinaryCochains F₂ F₂ Y).cycles (n : ℤ)) :
    transferredClass e n (classMap F₂ Y n c) =
      classMap F₂ X n (transferredCycles e n c) :=
  transferredClassMap_rep e n c

private theorem transferredClass_power (e : X ≃ₜ Y) (C : CohomologyRing F₂ X)
    (D : CohomologyRing F₂ Y) (x : H F₂ Y 1) (n : ℕ) :
    transferredClass e n (cupPower D x n) =
      cupPower C (transferredClass e 1 x) n := by
  induction n with
  | zero =>
    let := C.gradedRing
    let := D.gradedRing
    obtain ⟨c, hc, hec⟩ := C.unit_represents
    obtain ⟨d, hd, hed⟩ := D.unit_represents
    change transferredClass e 0 (GradedMonoid.GOne.one : H F₂ Y 0) =
      (GradedMonoid.GOne.one : H F₂ X 0)
    rw [hec, hed]
    change transferredClass e 0 (classMap F₂ Y 0 d) = classMap F₂ X 0 c
    rw [transferredClass_rep]
    congr 1
    apply P202.CupProduct.cocycleValue_injective
    rw [transferredCycles_value, hd, hc, cochainTransfer_one]
  | succ n ih =>
    change transferredClass e (n+1) (D.product n 1 (cupPower D x n) x) = _
    rw [cupPower, ← ih]
    obtain ⟨c, hc⟩ := classMap_surjective F₂ Y n (cupPower D x n)
    obtain ⟨d, hd⟩ := classMap_surjective F₂ Y 1 x
    rw [← hc, ← hd, transferredClass_rep, transferredClass_rep]
    obtain ⟨cd, hcd, hprod⟩ := D.represents n 1 c d
    obtain ⟨cd', hcd', hprod'⟩ :=
      C.represents n 1 (transferredCycles e n c) (transferredCycles e 1 d)
    rw [hprod, hprod', transferredClass_rep]
    congr 1
    apply P202.CupProduct.cocycleValue_injective
    rw [transferredCycles_value, hcd, hcd', cochainTransfer_cup,
      transferredCycles_value, transferredCycles_value]

end Transfer

section Geometry

open Bundle Set
open SmoothManifolds.ModelData (Euclidean)
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.Lines (Sign signBit liftTransitions frameCore
  FramePrincipalType FramePrincipalFormula dual)
open Specs.Geo0702.Spin.OrientationClass (w1)
open scoped unitInterval

open private chartLinear chartLinear_apply chartLinear_symm same_line_unit
  continuous_base continuous_unit_base sphereChart sphereChart_fst sphereChart_antipodal
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Projectivization
open private signBit_neg sign_cases from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines

universe u v w
variable {M : Type u} [TopologicalSpace M] {ι : Type v} {E : M → Type w}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
  (B : MetricBundle m ι E)

private theorem continuous_sameFibrePairing {A : Type*} [TopologicalSpace A]
    (a : A → TotalSpace (Euclidean (m + 1)) E) (b : ∀ x, E (a x).proj)
    (ha : Continuous a)
    (hb : Continuous (fun x => (TotalSpace.mk (a x).proj (b x) :
      TotalSpace (Euclidean (m + 1)) E))) :
    Continuous (fun x => B.metric (a x).proj (b x) (a x).2) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨i, hi⟩ := B.covers (a x).proj
  let R := (fun x => (a x).proj) ⁻¹' (B.chart i).baseSet
  have hopen : IsOpen R := (B.chart i).open_baseSet.preimage
    ((continuous_base B).comp ha)
  refine (ContinuousOn.continuousAt (s := R) ?_ (hopen.mem_nhds hi))
  rw [continuousOn_iff_continuous_domRestrict]
  let a' := fun p : R => a p.val
  let b' := fun p : R => (TotalSpace.mk (a p.val).proj (b p.val) :
    TotalSpace (Euclidean (m + 1)) E)
  have hac := (B.chart i).continuousOn.comp_continuous (ha.comp continuous_subtype_val)
    (fun p : R => (B.chart i).mem_source.mpr p.2)
  have hbc := (B.chart i).continuousOn.comp_continuous (hb.comp continuous_subtype_val)
    (fun p : R => (B.chart i).mem_source.mpr p.2)
  have hbase : Continuous (fun p : R => (⟨(a p.val).proj, p.2⟩ : (B.chart i).baseSet)) :=
    ((continuous_base B).comp
      (ha.comp continuous_subtype_val)).subtype_mk _
  have H := (B.continuousMetric i).comp (hbase.prodMk (hbc.snd.prodMk hac.snd))
  convert H using 1
  funext p
  change B.metric (a p.val).proj (b p.val) (a p.val).2 =
    B.metric (a p.val).proj
      ((B.chart i).symm (a p.val).proj ((B.chart i) (b' p)).2)
      ((B.chart i).symm (a p.val).proj ((B.chart i) (a' p)).2)
  rw [← chartLinear_apply B i (b' p) p.2, ← chartLinear_apply B i (a' p) p.2]
  change B.metric (a p.val).proj (b p.val) (a p.val).2 =
    B.metric (a p.val).proj
      ((B.chart i).symm _ (chartLinear B i _ p.2 (b p.val)))
      ((B.chart i).symm _ (chartLinear B i _ p.2 (a p.val).2))
  rw [← chartLinear_symm B i _ p.2, ← chartLinear_symm B i _ p.2,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

variable {κ : Type (max u v w)} (T : B.TautologicalPresentation κ)

private theorem vector_or_neg_frame (p : B.UnitVectors) (j : κ)
    (hj : B.quotient p ∈ T.transitions.baseSet j) :
    let b := (T.frame j ⟨B.quotient p, hj⟩).val
    p.val.2 = b ∨ p.val.2 = -b := by
  dsimp only
  let b := T.frame j ⟨B.quotient p, hj⟩
  have hb : B.metric p.val.proj b.val b.val = 1 := T.unit j ⟨B.quotient p, hj⟩
  have hspan := Geo0702.Spin.Projectivization.tautological_at_quotient B p
  have hmem : b.val ∈ ℝ ∙ p.val.2 := hspan ▸ b.property
  have hne : b.val ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hb
    exact zero_ne_one hb
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
  have hr0 : r ≠ 0 := fun hz => hne (by rw [← hr, hz, zero_smul])
  apply same_line_unit B p.val.proj p.2 hb
  rw [← hr, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hr0)]

private def frameSign (p : B.UnitVectors) (j : κ)
    (hj : B.quotient p ∈ T.transitions.baseSet j) : Sign :=
  let b := (T.frame j ⟨B.quotient p, hj⟩).val
  ⟨B.metric p.val.proj b p.val.2, by
    have hb : B.metric p.val.proj b b = 1 := T.unit j ⟨B.quotient p, hj⟩
    change B.metric p.val.proj b p.val.2 ∈ Metric.sphere (0 : ℝ) 1
    rcases vector_or_neg_frame B T p j hj with hp | hp
    · rw [hp, hb]; simp
    · rw [hp, map_neg, hb]; simp⟩

private theorem frameSign_change (p : B.UnitVectors) (i j : κ)
    (hi : B.quotient p ∈ T.transitions.baseSet i) (hj : B.quotient p ∈ T.transitions.baseSet j) :
    frameSign B T p j hj = T.transitions.g j i (B.quotient p) * frameSign B T p i hi := by
  apply Subtype.ext
  have he := congrArg Subtype.val (T.change_frame j i (B.quotient p) hj hi)
  have hv (g : Sign) : ((g : ℝ) * g) = 1 := by
    rcases sign_cases g with rfl | rfl <;> norm_num
  let g := T.transitions.g j i (B.quotient p)
  have hh : (frameSign B T p i hi : ℝ) = (g : ℝ) * frameSign B T p j hj := by
    change B.metric _ (T.frame i ⟨B.quotient p, hi⟩).val p.val.2 = _
    rw [he, Submodule.coe_smul, map_smul]
    rfl
  change (frameSign B T p j hj : ℝ) = (g : ℝ) * (frameSign B T p i hi : ℝ)
  rw [hh, ← mul_assoc, hv, one_mul]

private abbrev Frames := (frameCore (liftTransitions T.transitions)).TotalSpace

/-- Express a geometric unit vector in the glued unit-frame bundle. -/
private def toFrames (p : B.UnitVectors) : Frames B T :=
  let i := (T.transitions.covers (B.quotient p)).choose
  let hi := (T.transitions.covers (B.quotient p)).choose_spec
  ⟨B.quotient p, ULift.up (frameSign B T p i hi)⟩

private theorem continuous_toFrames : Continuous (toFrames B T) := by
  let Z := frameCore (liftTransitions T.transitions)
  let := Z.toTopologicalSpace
  have hq := (Geo0702.Spin.Projectivization.openQuotient B).continuous
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨j, hj⟩ := T.transitions.covers (B.quotient p)
  let U := B.quotient ⁻¹' T.transitions.baseSet j
  have hU : IsOpen U := (T.transitions.isOpen_baseSet j).preimage hq
  refine ContinuousOn.continuousAt (s := U) ?_ (hU.mem_nhds hj)
  rw [continuousOn_iff_continuous_domRestrict]
  let q : U → T.transitions.baseSet j := fun z => ⟨B.quotient z.val, z.2⟩
  have hqc : Continuous q := (hq.comp continuous_subtype_val).subtype_mk _
  let s : U → Sign := fun z => frameSign B T z.val j z.2
  have hs : Continuous s := by
    apply continuous_induced_rng.mpr
    apply continuous_sameFibrePairing B (fun z : U => z.val.val)
      (fun z => (T.frame j (q z)).val)
    · exact continuous_subtype_val.comp continuous_subtype_val
    · letI := B.subbundleTopology B.tautological
      have hc := (T.continuous_frame j).comp hqc
      exact (continuous_induced_rng.mp hc).snd
  let e := (Z.localTriv j).preimageHomeomorph (Subset.rfl)
  have H : Continuous (fun z : U => (e.symm (q z, ULift.up (s z))).val) :=
    continuous_subtype_val.comp (e.symm.continuous.comp
      (hqc.prodMk ((Homeomorph.ulift.symm.continuous).comp hs)))
  convert H using 1
  funext z
  let p' : ↥(TotalSpace.proj ⁻¹' (Z.localTriv j).baseSet) := ⟨toFrames B T z.val, z.2⟩
  have hE : e p' = (q z, ULift.up (s z)) := by
    apply Prod.ext
    · rfl
    · change ULift.up (T.transitions.g j (Z.indexAt (B.quotient z.val)) (B.quotient z.val) *
          frameSign B T z.val (Z.indexAt (B.quotient z.val)) (Z.mem_baseSet_at _)) = _
      exact congrArg ULift.up (frameSign_change B T z.val _ j _ z.2).symm
  exact congrArg Subtype.val (e.toEquiv.eq_symm_apply.mpr hE)

private theorem toFrames_antipodal (p : B.UnitVectors) :
    toFrames B T (B.antipodal p) =
      ⟨(toFrames B T p).proj,
        (show ULift.{max u w} Sign from (toFrames B T p).2) * ULift.up (-1 : Sign)⟩ := by
  have hq : B.quotient (B.antipodal p) = B.quotient p := Quotient.sound (Or.inr rfl)
  let f (l : B.Space) : E (B.projection l) :=
    (T.frame (T.transitions.covers l).choose ⟨l, (T.transitions.covers l).choose_spec⟩).val
  have he (l l' : B.Space) (h : l = l') : HEq (f l) (f l') := by cases h; rfl
  have hf : f (B.quotient (B.antipodal p)) = f (B.quotient p) :=
    eq_of_heq (he _ _ hq)
  have hh : (frameSign B T (B.antipodal p) (T.transitions.covers _).choose
      (T.transitions.covers _).choose_spec : ℝ) =
      -(frameSign B T p (T.transitions.covers _).choose (T.transitions.covers _).choose_spec : ℝ) := by
    change B.metric p.val.proj (f (B.quotient (B.antipodal p))) (-p.val.2) =
      -(B.metric p.val.proj (f (B.quotient p)) p.val.2)
    rw [hf, map_neg]
  have hsign : (ULift.up (frameSign B T (B.antipodal p) (T.transitions.covers _).choose
      (T.transitions.covers _).choose_spec) : ULift.{max u w} Sign) =
      ULift.up (frameSign B T p (T.transitions.covers _).choose
        (T.transitions.covers _).choose_spec) * ULift.up (-1 : Sign) := by
    apply ULift.ext
    apply Subtype.ext
    exact hh.trans (mul_neg_one _).symm
  change (⟨B.quotient (B.antipodal p), _⟩ : Frames B T) = ⟨B.quotient p, _⟩
  exact congrArg₂ (fun l (g : ULift.{max u w} Sign) => (⟨l, g⟩ : Frames B T)) hq hsign

open P202Specs.SpheresDisks (sphere)
open Specs.Geo0702.Core.Principal (PullbackTotal)

/-- The first two Euclidean coordinates give a semicircle in each positive-dimensional unit fibre. -/
private theorem fibre_antipodal_path (y : M) (hm : 0 < m) :
    ∃ s : C(unitInterval, B.UnitVectors), (∀ t, (s t).val.proj = y) ∧
      s 1 = B.antipodal (s 0) := by
  obtain ⟨i, hi⟩ := B.covers y
  let e := sphereChart B i
  let p : (B.chart i).baseSet := ⟨y, hi⟩
  let j : Fin (m+1) := ⟨1, by omega⟩
  have h0j : (0 : Fin (m+1)) ≠ j := fun he => by
    have h := congrArg Fin.val he
    simp [j] at h
  let a (t : unitInterval) := Real.cos (Real.pi * (t : ℝ))
  let b (t : unitInterval) := Real.sin (Real.pi * (t : ℝ))
  let x (t : unitInterval) : EuclideanSpace ℝ (Fin (m+1)) :=
    EuclideanSpace.single 0 (a t) + EuclideanSpace.single j (b t)
  have hx (t : unitInterval) : x t ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      ← real_inner_self_eq_norm_sq]
    simp only [x, inner_add_left, inner_add_right, EuclideanSpace.inner_single_left,
      RCLike.conj_to_real, PiLp.single_apply, ite_eq_right h0j,
      ite_eq_right h0j.symm, mul_zero, zero_add, add_zero, one_pow]
    simpa [sq, add_comm] using Real.sin_sq_add_cos_sq (Real.pi * (t : ℝ))
  have hsingle (k : Fin (m+1)) (g : unitInterval → ℝ) (hg : Continuous g) :
      Continuous (fun t => EuclideanSpace.single k (g t)) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro l
    by_cases h : l = k
    · subst l
      simpa using hg
    · simpa [Pi.single_eq_of_ne h] using (continuous_const : Continuous (fun _ : unitInterval => (0 : ℝ)))
  have hxc : Continuous x := (hsingle 0 a (Real.continuous_cos.comp
    (continuous_const.mul continuous_subtype_val))).add (hsingle j b (Real.continuous_sin.comp
    (continuous_const.mul continuous_subtype_val)))
  let v : C(unitInterval, sphere m) := ⟨fun t => ⟨x t, hx t⟩, hxc.subtype_mk _⟩
  have hv : v 1 = P202Specs.RealProjectiveHomology.antipodal m (v 0) := by
    apply Subtype.ext
    change x 1 = -x 0
    ext k
    simp [x, a, b, PiLp.single_apply, apply_ite]
  let f : C(sphere m, B.UnitVectors) :=
    ⟨fun v => (e.symm (p, v)).val, continuous_subtype_val.comp
      (e.symm.continuous.comp (continuous_const.prodMk continuous_id))⟩
  have hbase (a : sphere m) : (f a).val.proj = y := by
    have h := sphereChart_fst B i (f a) (e.symm (p, a)).2
    rw [show (⟨f a, (e.symm (p, a)).2⟩ : _) = e.symm (p, a) from rfl,
      e.apply_symm_apply] at h
    exact h.symm
  refine ⟨f.comp v, fun t => hbase _, ?_⟩
  change f (v 1) = B.antipodal (f (v 0))
  rw [hv]
  apply Eq.symm
  have hf := sphereChart_antipodal B i (f (v 0)) (e.symm (p, v 0)).2
  change e ⟨B.antipodal (f (v 0)), (e.symm (p, v 0)).2⟩ =
    ((e (e.symm (p, v 0))).1,
      P202Specs.RealProjectiveHomology.antipodal m (e (e.symm (p, v 0))).2) at hf
  rw [e.apply_symm_apply] at hf
  exact congrArg Subtype.val (e.toEquiv.eq_symm_apply.mpr hf)

private theorem fibreClass_ne_zero
    (D : FramePrincipalType (liftTransitions (dual T.transitions)))
    (hD : FramePrincipalFormula (liftTransitions (dual T.transitions)) D)
    (y : M) (hm : 0 < m) : fibreClass B T D y ≠ 0 := by
  obtain ⟨A, hA⟩ := Geo0702.Spin.Lines.realizeFrames (liftTransitions T.transitions)
  let Z := frameCore (liftTransitions T.transitions)
  let := Z.toTopologicalSpace
  let i : C(Fibre B y, B.Space) := ⟨Subtype.val, continuous_subtype_val⟩
  let Q := Specs.Geo0702.Core.Principal.pullback A i i.continuous
  let F : C(PullbackTotal A i, Frames B T) :=
    ⟨fun p => p.val.2, continuous_snd.comp continuous_subtype_val⟩
  have hn := Geo0702.Spin.OrientationClass.natural i A Q F
    (fun p => p.property.symm) (fun _ _ => rfl)
  have hdual := Geo0702.Spin.OrientationClass.dual T.transitions A D hA hD
  have hclass : fibreClass B T D y = w1 Q :=
    (congrArg (hPullback F₂ (fibreInclusion B y) 1) hdual).trans hn.symm
  rw [hclass]
  obtain ⟨s, hs, hend⟩ := fibre_antipodal_path B y hm
  let l : C(unitInterval, Fibre B y) :=
    ⟨fun t => ⟨B.quotient (s t), hs t⟩,
      ((Geo0702.Spin.Projectivization.openQuotient B).continuous.comp s.continuous).subtype_mk _⟩
  have hl : l 0 = l 1 := by
    apply Subtype.ext
    change B.quotient (s 0) = B.quotient (s 1)
    rw [hend]
    exact (Quotient.sound (Or.inr rfl :
      B.antipodal (s 0) = s 0 ∨ B.antipodal (s 0) = B.antipodal (s 0))).symm
  let L : C(unitInterval, PullbackTotal A i) :=
    ⟨fun t => ⟨(l t, toFrames B T (s t)), (hA.1 (toFrames B T (s t))).symm⟩,
      (l.continuous.prodMk ((continuous_toFrames B T).comp s.continuous)).subtype_mk _⟩
  let g : ULift.{max u w} Sign := ULift.up (-1 : Sign)
  have hL : L 1 = Q.action.act (L 0) g := by
    apply Subtype.ext
    apply Prod.ext hl.symm
    change toFrames B T (s 1) = A.action.act (toFrames B T (s 0)) g
    rw [hend, toFrames_antipodal B T, hA.2.1]
  obtain ⟨z, -, hz⟩ := Geo0702.Spin.OrientationClass.loopEvaluation Q l hl L rfl g hL
  intro h
  rw [h, map_zero, LinearMap.zero_apply] at hz
  exact zero_ne_one (hz.trans signBit_neg)

theorem fibrePowerBasis : FibrePowerBasis.{u,v,w} := by
  intro M _ ι E _ _ m _ B κ T D hD y μ
  let P := TopCat.of (Fibre B y)
  let C := μ.ring P
  let e : P ≃ₜ projective m := Geo0702.Spin.Projectivization.fiberHomeomorphism B y
  obtain ⟨ν⟩ := P202.CupProduct.cohomologyRing.{0,0} F₂
  let u := fibreClass B T D y
  let x := (transferredClass e 1).symm u
  have hx : 0 < m → x ≠ 0 := fun hm h => by
    apply fibreClass_ne_zero B T D hD y hm
    exact ((transferredClass e 1).apply_symm_apply u).symm.trans
      ((congrArg (transferredClass e 1) h).trans (map_zero _))
  have ⟨gen, above⟩ := standardPowerBasis ν m x hx
  have hpow (n : ℕ) :
      transferredClass e n (cupPower (ν.ring (projective m)) x n) = cupPower C u n := by
    rw [transferredClass_power, show transferredClass e 1 x = u from
      (transferredClass e 1).apply_symm_apply u]
  refine ⟨fun n hn => ?_, fun n hn a => ?_⟩
  · have H := (transferredClass e n).bijective.comp (gen n hn)
    convert H using 1
    funext r
    rw [Function.comp_apply, map_smul, hpow]
  · obtain ⟨a', rfl⟩ := (transferredClass e n).surjective a
    rw [above n hn a', map_zero]

end Geometry

end Geo0702.Spin.ProjectiveFibre
