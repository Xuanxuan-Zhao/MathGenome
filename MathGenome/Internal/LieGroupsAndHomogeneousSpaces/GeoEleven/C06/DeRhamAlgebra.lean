import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.DeRhamAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.ExteriorAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.SmoothActions
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Batteries.Tactic.OpenPrivate

open Set
open scoped ContDiff Manifold
open Specs.GeoEleven.DeRhamAlgebra

namespace GeoEleven.DeRhamAlgebra

open GeoEleven.Forms
open Specs.GeoEleven.Forms (exteriorDerivativeValue pullbackValue coefficientsValue)

noncomputable section

private theorem sigma_eq_of_cast {A : ℕ → Type*} {i j : ℕ} (h : i = j)
    {a : A i} {b : A j} (e : h ▸ a = b) :
    (⟨i, a⟩ : GradedMonoid A) = ⟨j, b⟩ := by
  cases h
  cases e
  rfl

private def gradedRingOf {A : ℕ → Type*} [∀ q, AddCommGroup (A q)]
    [∀ q, Module ℝ (A q)] (unit : A 0)
    (prod : ∀ {p q}, A p →ₗ[ℝ] A q →ₗ[ℝ] A (p + q))
    (hleft : ∀ {p} (x : A p), (Nat.zero_add p ▸ prod unit x) = x)
    (hright : ∀ {p} (x : A p), prod x unit = x)
    (hassoc : ∀ {p q r} (x : A p) (y : A q) (z : A r),
      (Nat.add_assoc p q r ▸ prod (prod x y) z) = prod x (prod y z)) :
    DirectSum.GRing A := by
  letI : GradedMonoid.GOne A := ⟨unit⟩
  letI : GradedMonoid.GMul A := ⟨fun a b => prod a b⟩
  exact {
  one := unit
  mul x y := prod x y
  one_mul a := sigma_eq_of_cast (Nat.zero_add a.1) (hleft a.2)
  mul_one a := sigma_eq_of_cast (Nat.add_zero a.1) (hright a.2)
  mul_assoc a b c := sigma_eq_of_cast (Nat.add_assoc a.1 b.1 c.1) (hassoc a.2 b.2 c.2)
  mul_zero x := map_zero (prod x)
  zero_mul y := LinearMap.map_zero₂ prod y
  mul_add x y z := map_add (prod x) y z
  add_mul x y z := LinearMap.map_add₂ prod x y z
  natCast n := n • unit
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ _
  intCast n := n • unit
  intCast_ofNat n := natCast_zsmul _ _
  intCast_negSucc_ofNat n := negSucc_zsmul _ _ }

private def gradedAlgebraOf {A : ℕ → Type*} [∀ q, AddCommGroup (A q)]
    [∀ q, Module ℝ (A q)] [DirectSum.GRing A]
    (prod : ∀ {p q}, A p →ₗ[ℝ] A q →ₗ[ℝ] A (p + q))
    (hmul : ∀ {p q} (a : A p) (b : A q), GradedMonoid.GMul.mul (A := A) a b = prod a b) :
    DirectSum.GAlgebra ℝ A := by
  let u := GradedMonoid.GOne.one (A := A)
  have hl (r : ℝ) (x : GradedMonoid A) :
      (GradedMonoid.mk 0 (r • u) : GradedMonoid A) * x = r • ((1 : GradedMonoid A) * x) := by
    rcases x with ⟨i, x⟩
    change GradedMonoid.mk (0 + i) (GradedMonoid.GMul.mul (A := A) (r • u) x) =
      GradedMonoid.mk (0 + i) (r • GradedMonoid.GMul.mul (A := A) u x)
    simp only [hmul, LinearMap.map_smul₂]
  have hr (r : ℝ) (x : GradedMonoid A) :
      x * (GradedMonoid.mk 0 (r • u) : GradedMonoid A) = r • (x * 1) := by
    rcases x with ⟨i, x⟩
    change GradedMonoid.mk (i + 0) (GradedMonoid.GMul.mul (A := A) x (r • u)) =
      GradedMonoid.mk (i + 0) (r • GradedMonoid.GMul.mul (A := A) x u)
    simp only [hmul, map_smul]
  refine {
    toFun := { toFun := fun r => r • u, map_zero' := zero_smul _ _, map_add' := fun r s => add_smul r s u }
    map_one := one_smul _ _
    map_mul := fun r s => ?_
    commutes := fun r x => by
      change GradedMonoid.mk 0 (r • u) * x = x * GradedMonoid.mk 0 (r • u)
      rw [hl, hr, one_mul, mul_one]
    smul_def := fun r x => by
      change r • x = GradedMonoid.mk 0 (r • u) * x
      rw [hl, one_mul] }
  change (GradedMonoid.mk 0 ((r * s) • u) : GradedMonoid A) =
    (GradedMonoid.mk 0 (r • u) : GradedMonoid A) * GradedMonoid.mk 0 (s • u)
  rw [hl, one_mul, mul_smul]
  rfl

section Forms

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

local notation "Ω" => Form (M := M) I
local notation "dR" => exteriorDerivativeValue I
local notation "w" => wedge I

private theorem pullback_add {q} (f : M → M) (a b : Ω q ℝ) :
    pullbackValue I I f (a + b) = pullbackValue I I f a + pullbackValue I I f b := rfl

private theorem pullback_smul {q} (f : M → M) (r : ℝ) (a : Ω q ℝ) :
    pullbackValue I I f (r • a) = r • pullbackValue I I f a := rfl

private theorem smooth_zero {q} : IsSmooth I (0 : Ω q ℝ) := by
  intro x z hz
  refine ⟨univ, 0, isOpen_univ, mem_univ _, contDiff_const.contDiffOn, ?_, rfl⟩
  intro t ht
  rfl

private theorem smooth_add {q} {a b : Ω q ℝ} (ha : IsSmooth I a) (hb : IsSmooth I b) :
    IsSmooth I (a + b) := by
  intro x z hz
  obtain ⟨U, A, hU, hUz, hA, hAe, hAz⟩ := ha x z hz
  obtain ⟨V, B, hV, hVz, hB, hBe, hBz⟩ := hb x z hz
  refine ⟨U ∩ V, A + B, hU.inter hV, ⟨hUz, hVz⟩, ?_, ?_, ?_⟩
  · exact (hA.mono inter_subset_left).add (hB.mono inter_subset_right)
  · intro t ht
    change A t + B t = coefficients I a x t + coefficients I b x t
    rw [hAe ⟨ht.1, ht.2.1⟩, hBe ⟨ht.1, ht.2.2⟩]
  · change A z + B z = coefficients I a x z + coefficients I b x z
    rw [hAz, hBz]

private theorem smooth_smul {q} (r : ℝ) {a : Ω q ℝ} (ha : IsSmooth I a) :
    IsSmooth I (r • a) := by
  intro x z hz
  obtain ⟨U, A, hU, hUz, hA, hAe, hAz⟩ := ha x z hz
  refine ⟨U, r • A, hU, hUz, hA.const_smul r, ?_, ?_⟩
  · intro t ht
    change r • A t = r • coefficients I a x t
    rw [hAe ht]
  · change r • A z = r • coefficients I a x z
    rw [hAz]

private def fixedForms (S : Set (M → M)) (q : ℕ) : Submodule ℝ (Ω q ℝ) where
  carrier := {a | IsFixedSmooth I S a}
  zero_mem' := ⟨smooth_zero I, fun _ _ => rfl⟩
  add_mem' := fun {a b} ha hb => ⟨smooth_add I ha.1 hb.1, fun f hf => by
    rw [pullback_add, ha.2 f hf, hb.2 f hf]⟩
  smul_mem' := fun r {a} ha => ⟨smooth_smul I r ha.1, fun f hf => by
    rw [pullback_smul, ha.2 f hf]⟩

private theorem fixedForms_mem {S : Set (M → M)} {q} (a : fixedForms I S q) :
    IsFixedSmooth I S a.val := a.property

open private wedgeFiberBilinear from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Forms

private def wedgeLinear (p q : ℕ) : Ω p ℝ →ₗ[ℝ] Ω q ℝ →ₗ[ℝ] Ω (p + q) ℝ := by
  refine LinearMap.mk₂ ℝ w ?_ ?_ ?_ ?_
  · intro a b c
    funext x
    letI := Specs.GeoEleven.Manifolds.tangentNormedAddCommGroupValue I x
    letI := Specs.GeoEleven.Manifolds.tangentNormedSpaceValue I x
    exact LinearMap.map_add₂ (wedgeFiberBilinear (E := TangentSpace I x)) (a x) (b x) (c x)
  · intro r a b
    funext x
    letI := Specs.GeoEleven.Manifolds.tangentNormedAddCommGroupValue I x
    letI := Specs.GeoEleven.Manifolds.tangentNormedSpaceValue I x
    exact LinearMap.map_smul₂ (wedgeFiberBilinear (E := TangentSpace I x)) r (a x) (b x)
  · intro a b c
    funext x
    letI := Specs.GeoEleven.Manifolds.tangentNormedAddCommGroupValue I x
    letI := Specs.GeoEleven.Manifolds.tangentNormedSpaceValue I x
    exact map_add (wedgeFiberBilinear (E := TangentSpace I x) (a x)) (b x) (c x)
  · intro r a b
    funext x
    letI := Specs.GeoEleven.Manifolds.tangentNormedAddCommGroupValue I x
    letI := Specs.GeoEleven.Manifolds.tangentNormedSpaceValue I x
    exact map_smul (wedgeFiberBilinear (E := TangentSpace I x) (a x)) r (b x)

private theorem regrade_zero {p q : ℕ} (h : p = q) :
    ExteriorAlgebra.regrade I h (0 : Ω p ℝ) = 0 := by
  cases h
  rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

private def fixedUnit (S : Set (M → M)) : fixedForms I S 0 :=
  ⟨formUnit I, ExteriorAlgebra.isSmooth_unit I, fun f hf => by
    funext x
    ext v
    rfl⟩

private def fixedWedge (S : Set (M → M)) {p q : ℕ} :
    fixedForms I S p →ₗ[ℝ] fixedForms I S q →ₗ[ℝ] fixedForms I S (p + q) := by
  refine LinearMap.mk₂ ℝ (fun a b => ⟨w a.val b.val, ?_⟩) ?_ ?_ ?_ ?_
  · refine ⟨ExteriorAlgebra.wedge_smooth I _ _ (fixedForms_mem I a).1 (fixedForms_mem I b).1,
      fun f hf => ?_⟩
    rw [ExteriorAlgebra.pullback_wedge I I, (fixedForms_mem I a).2 f hf, (fixedForms_mem I b).2 f hf]
  all_goals
    intros
    apply Subtype.ext
  · exact LinearMap.map_add₂ (wedgeLinear I p q) _ _ _
  · exact LinearMap.map_smul₂ (wedgeLinear I p q) _ _ _
  · exact map_add (wedgeLinear I p q _) _ _
  · exact map_smul (wedgeLinear I p q _) _ _

private theorem d_add {q} {a b : Ω q ℝ} (ha : IsSmooth I a) (hb : IsSmooth I b) :
    dR (a + b) = dR a + dR b := by
  funext x
  let c := extChartAt I x
  have hx : c x ∈ c.target := mem_extChartAt_target x
  have hA := (smoothExtensionAt_contDiffWithinAt (ha x (c x) hx)).differentiableWithinAt
    (by simp)
  have hB := (smoothExtensionAt_contDiffWithinAt (hb x (c x) hx)).differentiableWithinAt
    (by simp)
  unfold exteriorDerivativeValue
  rw [show coefficientsValue I (a + b) x = coefficientsValue I a x + coefficientsValue I b x from rfl,
    extDerivWithin_add (uniqueDiffOn_extChartAt_target x _ hx) hA hB]
  rfl

private theorem d_smul {q} (r : ℝ) (a : Ω q ℝ) : dR (r • a) = r • dR a := by
  funext x
  unfold exteriorDerivativeValue
  rw [show coefficientsValue I (r • a) x = r • coefficientsValue I a x from rfl,
    extDerivWithin_smul r _ (uniqueDiffOn_extChartAt_target x _ (mem_extChartAt_target x))]
  rfl

private def fixedD (S : Set (M → M)) (hS : ∀ f ∈ S, ContMDiff I I ∞ f) (q : ℕ) :
    fixedForms I S q →ₗ[ℝ] fixedForms I S (q + 1) := by
  refine {
    toFun := fun a => ⟨dR a.val, ?_⟩
    map_add' := fun a b => Subtype.ext (d_add I (fixedForms_mem I a).1 (fixedForms_mem I b).1)
    map_smul' := fun r a => Subtype.ext (d_smul I r a.val) }
  refine ⟨GeoEleven.Forms.isSmooth_exteriorDerivative (fixedForms_mem I a).1, fun f hf => ?_⟩
  change pullback I I f (dR a.val) = dR a.val
  rw [← GeoEleven.Forms.exteriorDerivative_pullback (hS f hf) (fixedForms_mem I a).1]
  exact congrArg (dR) ((fixedForms_mem I a).2 f hf).symm |>.symm

private theorem val_cast_fixed {S : Set (M → M)} {p q : ℕ} (h : p = q)
    (a : fixedForms I S p) : (h ▸ a : fixedForms I S q).val =
      ExteriorAlgebra.regrade I h a.val := by
  cases h
  rfl

private def formGradedRing (S : Set (M → M)) : DirectSum.GRing (fun q => fixedForms I S q) :=
  gradedRingOf (A := fun q => fixedForms I S q) (fixedUnit I S) (fun {_ _} => fixedWedge I S)
    (fun {p} a => Subtype.ext ((val_cast_fixed I (Nat.zero_add p) _).trans (ExteriorAlgebra.one_wedge I _)))
    (fun a => Subtype.ext (ExteriorAlgebra.wedge_one I a.val))
    (fun {p q r} a b c => Subtype.ext
      ((val_cast_fixed I (Nat.add_assoc p q r) _).trans (ExteriorAlgebra.wedge_assoc I a.val b.val c.val)))

private def formComplex (S : Set (M → M)) (hS : ∀ f ∈ S, ContMDiff I I ∞ f) :
    FormComplex I S where
  forms := fixedForms I S
  mem_forms := fun _ => Iff.rfl
  d := fixedD I S hS
  d_apply := fun _ => rfl
  d_sq := fun a => Subtype.ext (GeoEleven.Forms.exteriorDerivative_exteriorDerivative
    (fixedForms_mem I a).1)
  gradedRing := formGradedRing I S
  gradedAlgebra := by
    letI := formGradedRing I S
    exact gradedAlgebraOf (fun {_ _} => fixedWedge I S) (fun _ _ => rfl)
  one_eq := rfl
  mul_eq := fun _ _ => rfl

section Cohomology

variable {S : Set (M → M)} (C : FormComplex I S)

private theorem form_smooth {q} (a : C.forms q) : IsSmooth I a.val :=
  ((C.mem_forms a.val).1 a.property).1

private theorem cycle_closed {q} (a : C.cycles q) : dR a.val.val = 0 := by
  rw [← C.d_apply]
  exact congrArg Subtype.val a.property

private def asCycle {q} (a : C.forms q) (ha : dR a.val = 0) : C.cycles q :=
  ⟨a, Subtype.ext ((C.d_apply a).trans ha)⟩

private def formsWedge {p q} (a : C.forms p) (b : C.forms q) : C.forms (p + q) :=
  letI := C.gradedRing
  GradedMonoid.GMul.mul (A := fun q => C.forms q) a b

private theorem formsWedge_val {p q} (a : C.forms p) (b : C.forms q) :
    (formsWedge I C a b).val = w a.val b.val := C.mul_eq a b

private def cyclesWedge {p q} : C.cycles p →ₗ[ℝ] C.cycles q →ₗ[ℝ] C.cycles (p + q) := by
  refine LinearMap.mk₂ ℝ (fun a b => asCycle I C (formsWedge I C a.val b.val) ?_) ?_ ?_ ?_ ?_
  · rw [formsWedge_val, ExteriorAlgebra.exteriorDerivative_wedge I _ _
      (form_smooth I C a.val) (form_smooth I C b.val), cycle_closed I C a, cycle_closed I C b]
    change ExteriorAlgebra.regrade I _ (wedgeLinear I (p + 1) q 0 b.val.val) +
        (-1 : ℝ) ^ p • wedgeLinear I p (q + 1) a.val.val 0 = 0
    simp only [map_zero, smul_zero, add_zero]
    exact regrade_zero I _
  all_goals
    intros
    apply Subtype.ext
    apply Subtype.ext
    simp only [asCycle, formsWedge_val, Submodule.coe_add, Submodule.coe_smul]
  · exact LinearMap.map_add₂ (wedgeLinear I p q) _ _ _
  · exact LinearMap.map_smul₂ (wedgeLinear I p q) _ _ _
  · exact map_add (wedgeLinear I p q _) _ _
  · exact map_smul (wedgeLinear I p q _) _ _

private theorem cyclesWedge_val {p q} (a : C.cycles p) (b : C.cycles q) :
    (cyclesWedge I C a b).val.val = w a.val.val b.val.val := formsWedge_val I C a.val b.val

private def cyclesUnit : C.cycles 0 := by
  letI := C.gradedRing
  refine asCycle I C (GradedMonoid.GOne.one (A := fun q => C.forms q)) ?_
  rw [C.one_eq]
  change dR (ofFunction I (fun _ : M => 1)) = _
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [GeoEleven.Forms.exteriorDerivative_ofFunction I (mdifferentiableAt_const : _), mvfderiv_const]
  rfl

private theorem cyclesUnit_val : (cyclesUnit I C).val.val = formUnit I := C.one_eq

private theorem exact_iff {q : ℕ} (a : C.cycles (q + 1)) :
    a ∈ C.boundaries (q + 1) ↔ ∃ b : C.forms q, dR b.val = a.val.val := by
  change (∃ b : C.forms q, (⟨C.d q b, C.d_sq b⟩ : C.cycles (q + 1)) = a) ↔ _
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, (C.d_apply b).symm.trans (congrArg (fun c : C.cycles (q + 1) => c.val.val) hb)⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, Subtype.ext (Subtype.ext ((C.d_apply b).trans hb))⟩

private theorem exact_wedge {p q} (a : C.cycles p) (b : C.cycles q)
    (ha : a ∈ C.boundaries p) : cyclesWedge I C a b ∈ C.boundaries (p + q) := by
  cases p with
  | zero =>
    have ha' : a = 0 := ha
    rw [ha', LinearMap.map_zero₂]
    exact Submodule.zero_mem _
  | succ p =>
    obtain ⟨u, hu⟩ := (exact_iff I C a).1 ha
    let h : (p + 1) + q = (p + q) + 1 := by omega
    have hr : (h ▸ cyclesWedge I C a b : C.cycles ((p + q) + 1)) ∈ C.boundaries ((p + q) + 1) := by
      apply (exact_iff I C _).2
      refine ⟨formsWedge I C u b.val, ?_⟩
      have hv {r s} (e : r = s) (γ : C.cycles r) :
          (e ▸ γ : C.cycles s).val.val = ExteriorAlgebra.regrade I e γ.val.val := by
        cases e
        rfl
      rw [formsWedge_val, hv, cyclesWedge_val,
        ExteriorAlgebra.exteriorDerivative_wedge I _ _ (form_smooth I C u) (form_smooth I C b.val),
        cycle_closed I C b, hu]
      change _ + (-1 : ℝ) ^ p • wedgeLinear I p (q + 1) u.val 0 = _
      simp only [map_zero, smul_zero, add_zero]
    have back {r s : ℕ} (e : r = s) (γ : C.cycles r)
        (hγ : (e ▸ γ : C.cycles s) ∈ C.boundaries s) : γ ∈ C.boundaries r := by
      cases e
      exact hγ
    exact back h _ hr

private theorem wedge_exact {p q} (a : C.cycles p) (b : C.cycles q)
    (hb : b ∈ C.boundaries q) : cyclesWedge I C a b ∈ C.boundaries (p + q) := by
  cases q with
  | zero =>
    have hb' : b = 0 := hb
    rw [hb', map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨u, hu⟩ := (exact_iff I C b).1 hb
    apply (exact_iff I C _).2
    refine ⟨((-1 : ℝ) ^ p) • formsWedge I C a.val u, ?_⟩
    change dR (((-1 : ℝ) ^ p) • (formsWedge I C a.val u).val) = _
    rw [d_smul, formsWedge_val, cyclesWedge_val, ← hu,
      ExteriorAlgebra.exteriorDerivative_wedge I _ _ (form_smooth I C a.val) (form_smooth I C u),
      cycle_closed I C a]
    change (-1 : ℝ) ^ p • (ExteriorAlgebra.regrade I _ (wedgeLinear I (p + 1) q 0 u.val) +
      (-1 : ℝ) ^ p • w a.val.val (dR u.val)) = _
    simp only [LinearMap.map_zero₂]
    rw [regrade_zero, zero_add, smul_smul, ← mul_pow]
    simp


private theorem quotient_mk_surj {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ V) : Function.Surjective (QuotientGrade.mk W) :=
  W.mkQ_surjective

private def quotientBilinear {U V Z : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup Z] [Module ℝ U] [Module ℝ V] [Module ℝ Z]
    (B : U →ₗ[ℝ] V →ₗ[ℝ] Z) (U₀ : Submodule ℝ U) (V₀ : Submodule ℝ V) (Z₀ : Submodule ℝ Z)
    (hl : ∀ a ∈ U₀, ∀ b, B a b ∈ Z₀) (hr : ∀ b ∈ V₀, ∀ a, B a b ∈ Z₀) :
    QuotientGrade U₀ →ₗ[ℝ] QuotientGrade V₀ →ₗ[ℝ] QuotientGrade Z₀ := by
  let L : U →ₗ[ℝ] V →ₗ[ℝ] (Z ⧸ Z₀) := B.compr₂ Z₀.mkQ
  refine LinearMap.liftQ₂ U₀ V₀ L ?_ ?_
  · intro a ha
    apply LinearMap.mem_ker.2
    ext b
    exact (Submodule.Quotient.mk_eq_zero Z₀).2 (hl a ha b)
  · intro b hb
    apply LinearMap.mem_ker.2
    ext a
    exact (Submodule.Quotient.mk_eq_zero Z₀).2 (hr b hb a)

private def cohomologyWedge {p q} : C.Cohomology p →ₗ[ℝ] C.Cohomology q →ₗ[ℝ]
    C.Cohomology (p + q) := by
  exact @quotientBilinear ↥(C.cycles p) ↥(C.cycles q) ↥(C.cycles (p + q))
    (C.cycles p).addCommGroup (C.cycles q).addCommGroup (C.cycles (p + q)).addCommGroup
    (C.cycles p).module (C.cycles q).module (C.cycles (p + q)).module
    (cyclesWedge I C) (C.boundaries p) (C.boundaries q) (C.boundaries (p + q))
    (fun a ha b => exact_wedge I C a b ha) (fun b hb a => wedge_exact I C a b hb)

private theorem cohomologyWedge_mk {p q} (a : C.cycles p) (b : C.cycles q) :
    cohomologyWedge I C (C.classOf a) (C.classOf b) = C.classOf (cyclesWedge I C a b) := rfl

private theorem classOf_surjective (q : ℕ) : Function.Surjective (C.classOf (q := q)) :=
  @quotient_mk_surj ↥(C.cycles q) (C.cycles q).addCommGroup (C.cycles q).module (C.boundaries q)

private theorem cast_classOf {p q : ℕ} (h : p = q) (a : C.cycles p) :
    (h ▸ C.classOf a : C.Cohomology q) = C.classOf (h ▸ a) := by
  cases h
  rfl

private theorem cast_cycles_val {p q : ℕ} (h : p = q) (a : C.cycles p) :
    (h ▸ a : C.cycles q).val.val = ExteriorAlgebra.regrade I h a.val.val := by
  cases h
  rfl

private def cohomologyRing : DirectSum.GRing C.Cohomology :=
  gradedRingOf (C.classOf (cyclesUnit I C)) (fun {_ _} => cohomologyWedge I C)
    (by
      intro p x
      obtain ⟨a, rfl⟩ := classOf_surjective I C p x
      rw [cohomologyWedge_mk, cast_classOf]
      congr 1
      apply Subtype.ext
      apply Subtype.ext
      rw [cast_cycles_val, cyclesWedge_val, cyclesUnit_val]
      exact ExteriorAlgebra.one_wedge I _)
    (by
      intro p x
      obtain ⟨a, rfl⟩ := classOf_surjective I C p x
      rw [cohomologyWedge_mk]
      congr 1
      apply Subtype.ext
      apply Subtype.ext
      rw [cyclesWedge_val, cyclesUnit_val]
      exact ExteriorAlgebra.wedge_one I _)
    (by
      intro p q r x y z
      obtain ⟨a, rfl⟩ := classOf_surjective I C p x
      obtain ⟨b, rfl⟩ := classOf_surjective I C q y
      obtain ⟨c, rfl⟩ := classOf_surjective I C r z
      simp only [cohomologyWedge_mk, cast_classOf]
      congr 1
      apply Subtype.ext
      apply Subtype.ext
      simp only [cast_cycles_val, cyclesWedge_val]
      exact ExteriorAlgebra.wedge_assoc I _ _ _)

private def cohomologyAlgebra : CohomologyAlgebra C where
  gradedRing := cohomologyRing I C
  gradedAlgebra := by
    letI := cohomologyRing I C
    exact gradedAlgebraOf (fun {_ _} => cohomologyWedge I C) (fun _ _ => rfl)
  one_eq := ⟨cyclesUnit I C, cyclesUnit_val I C, rfl⟩
  mul_eq a b := ⟨cyclesWedge I C a b, cyclesWedge_val I C a b, rfl⟩
end Cohomology

section Inclusion

variable {S T : Set (M → M)} (C : FormComplex I S) (D : FormComplex I T)
  (hTS : T ⊆ S)

private def formsInclusion (q : ℕ) : C.forms q →ₗ[ℝ] D.forms q where
  toFun a := ⟨a.val, (D.mem_forms a.val).2
    ⟨form_smooth I C a, fun f hf => ((C.mem_forms a.val).1 a.property).2 f (hTS hf)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem formsInclusion_chain (q : ℕ) (a : C.forms q) :
    formsInclusion I C D hTS (q + 1) (C.d q a) = D.d q (formsInclusion I C D hTS q a) := by
  apply Subtype.ext
  exact (C.d_apply a).trans (D.d_apply (formsInclusion I C D hTS q a)).symm

private def cyclesInclusion (q : ℕ) : C.cycles q →ₗ[ℝ] D.cycles q where
  toFun a := asCycle I D (formsInclusion I C D hTS q a.val) (cycle_closed I C a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem cyclesInclusion_boundary (q : ℕ) :
    C.boundaries q ≤ (D.boundaries q).comap (cyclesInclusion I C D hTS q) := by
  intro a ha
  cases q with
  | zero =>
    have ha' : a = 0 := ha
    subst a
    change cyclesInclusion I C D hTS 0 0 ∈ D.boundaries 0
    rw [map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨b, hb⟩ := (exact_iff I C a).1 ha
    change cyclesInclusion I C D hTS (q + 1) a ∈ D.boundaries (q + 1)
    exact (exact_iff I D _).2 ⟨formsInclusion I C D hTS q b, hb⟩

private def quotientMap {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (f : U →ₗ[ℝ] V) (P : Submodule ℝ U) (Q : Submodule ℝ V)
    (h : P ≤ Q.comap f) : QuotientGrade P →ₗ[ℝ] QuotientGrade Q :=
  P.mapQ Q f h

private def gradesInclusion (q : ℕ) : C.Cohomology q →ₗ[ℝ] D.Cohomology q :=
  @quotientMap ↥(C.cycles q) ↥(D.cycles q)
    (C.cycles q).addCommGroup (D.cycles q).addCommGroup (C.cycles q).module (D.cycles q).module
    (cyclesInclusion I C D hTS q) (C.boundaries q) (D.boundaries q)
    (cyclesInclusion_boundary I C D hTS q)

private theorem gradesInclusion_mk {q : ℕ} (a : C.cycles q) :
    gradesInclusion I C D hTS q (C.classOf a) =
      D.classOf (cyclesInclusion I C D hTS q a) := rfl

private theorem gradesInclusion_one :
    gradesInclusion I C D hTS 0 (C.classOf (cyclesUnit I C)) =
      D.classOf (cyclesUnit I D) := by
  rw [gradesInclusion_mk]
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  exact (cyclesUnit_val I C).trans (cyclesUnit_val I D).symm

set_option maxHeartbeats 400000 in
private theorem gradesInclusion_wedge {p q : ℕ} (a : C.Cohomology p) (b : C.Cohomology q) :
    (gradesInclusion I C D hTS (p + q)).toFun
      (((cohomologyWedge I C (p := p) (q := q)).toFun a).toFun b) =
    (((cohomologyWedge I D (p := p) (q := q)).toFun
      ((gradesInclusion I C D hTS p).toFun a)).toFun ((gradesInclusion I C D hTS q).toFun b)) := by
  obtain ⟨x, hx⟩ := classOf_surjective I C p a
  obtain ⟨y, hy⟩ := classOf_surjective I C q b
  rw [← hx, ← hy]
  change gradesInclusion I C D hTS (p + q) (cohomologyWedge I C (C.classOf x) (C.classOf y)) =
    cohomologyWedge I D (gradesInclusion I C D hTS p (C.classOf x))
      (gradesInclusion I C D hTS q (C.classOf y))
  rw [cohomologyWedge_mk I C x y, gradesInclusion_mk I C D hTS,
    gradesInclusion_mk I C D hTS x, gradesInclusion_mk I C D hTS y, cohomologyWedge_mk]
  apply congrArg (D.classOf (q := p + q))
  apply Subtype.ext
  apply Subtype.ext
  let x' := cyclesInclusion I C D hTS p x
  let y' := cyclesInclusion I C D hTS q y
  change (cyclesWedge I C x y).val.val = (cyclesWedge I D x' y').val.val
  rw [cyclesWedge_val I C x y, cyclesWedge_val I D x' y']
  rfl

private def makeInclusion :
    Inclusion C D (cohomologyAlgebra I C) (cohomologyAlgebra I D) := by
  letI : DirectSum.GRing C.Cohomology := (cohomologyAlgebra I C).gradedRing
  letI : DirectSum.GRing D.Cohomology := (cohomologyAlgebra I D).gradedRing
  letI : DirectSum.GAlgebra ℝ C.Cohomology := (cohomologyAlgebra I C).gradedAlgebra
  letI : DirectSum.GAlgebra ℝ D.Cohomology := (cohomologyAlgebra I D).gradedAlgebra
  let f := fun q => (DirectSum.lof ℝ ℕ D.Cohomology q).comp (gradesInclusion I C D hTS q)
  have hone : f 0 (GradedMonoid.GOne.one (A := C.Cohomology)) = 1 := by
    change DirectSum.of D.Cohomology 0 (gradesInclusion I C D hTS 0 (C.classOf (cyclesUnit I C))) =
      DirectSum.of D.Cohomology 0 (D.classOf (cyclesUnit I D))
    rw [gradesInclusion_one]
  have hmul {p q} (a : C.Cohomology p) (b : C.Cohomology q) :
      f (p + q) (GradedMonoid.GMul.mul (A := C.Cohomology) a b) = f p a * f q b := by
    change DirectSum.of D.Cohomology (p + q)
        (gradesInclusion I C D hTS (p + q) (cohomologyWedge I C a b)) =
      DirectSum.of D.Cohomology p (gradesInclusion I C D hTS p a) *
        DirectSum.of D.Cohomology q (gradesInclusion I C D hTS q b)
    rw [DirectSum.of_mul_of]
    exact congrArg (DirectSum.of D.Cohomology (p + q)) (gradesInclusion_wedge I C D hTS a b)
  refine {
    forms := formsInclusion I C D hTS
    forms_eq := fun _ _ => rfl
    chain := formsInclusion_chain I C D hTS
    grades := gradesInclusion I C D hTS
    grades_eq := fun q a => ⟨cyclesInclusion I C D hTS q a, rfl, rfl⟩
    algebraMap := DirectSum.toAlgebra ℝ C.Cohomology f hone hmul
    algebraMap_apply := ?_ }
  intro q x
  exact DirectSum.toSemiring_of (fun n => (f n).toAddMonoidHom) hone @hmul q x

end Inclusion
end Forms

theorem exists_deRhamAlgebra : exists_deRhamAlgebraType := by
  intro E F H G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I _ _
  let C := formComplex I (actionMaps (M := M) G) (fun f hf => by
    obtain ⟨g, rfl⟩ := hf
    exact ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, E)) (I' := I) g)
  let D := formComplex I (∅ : Set (M → M)) (fun _ h => h.elim)
  exact ⟨⟨D, C, cohomologyAlgebra I D, cohomologyAlgebra I C,
    makeInclusion I C D (empty_subset _)⟩⟩

end

end GeoEleven.DeRhamAlgebra
