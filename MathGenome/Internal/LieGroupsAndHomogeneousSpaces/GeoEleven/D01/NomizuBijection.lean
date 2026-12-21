import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.NomizuBijection
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NomizuConstruction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ConnectionDifference
import Batteries.Tactic.OpenPrivate

open Function Module
open scoped ContDiff Manifold

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

noncomputable section

namespace GeoEleven.NomizuBijection

open Specs.GeoEleven.NomizuBijection Specs.GeoEleven.NomizuConstruction
  Specs.GeoEleven.ReductiveDefs Specs.GeoEleven.AffineDefs
  Specs.GeoEleven.ConnectionDifference Specs.GeoEleven.TensorFields

open private contractLinear eq_of_dual_eq extendField extendField_apply pullback_apply
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ConnectionDifference
open private frame_action frame_change frame_origin from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NomizuConstruction

variable {B Q : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace Q] [ChartedSpace B Q] [IsManifold 𝓘(ℝ, B) ∞ Q]

local notation "J" => 𝓘(ℝ, B)

private abbrev differential (f : Q ≃ₘ^∞⟮J, J⟯ Q) (x : Q) :=
  (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv

/-- An invariant tensor of type (1,2), read as a bilinear map, intertwines
the tangent action at the source and target of each translation. -/
private theorem contract_transport (f : Q ≃ₘ^∞⟮J, J⟯ Q)
    (T : TensorFieldValue 1 2 B Q) (hf : tensorPullbackValue f T = T)
    (x : Q) (u v : TangentSpace J x) :
    contractValue (T (f x)) (differential f x u) (differential f x v) =
      differential f x (contractValue (T x) u v) := by
  apply eq_of_dual_eq
  intro l
  have hl := congrArg (fun S : TensorFieldValue 1 2 B Q =>
    S x (arguments ((differential f x).dualMap l) u v)) hf
  rw [pullback_apply] at hl
  have he : (differential f x).symm.dualMap ((differential f x).dualMap l) = l := by
    ext z
    exact congrArg l ((differential f x).apply_symm_apply z)
  rw [he] at hl
  rw [ConnectionDifference.contract_apply]
  exact hl.trans (ConnectionDifference.contract_apply (T x) ((differential f x).dualMap l) u v).symm

private theorem cov_sub_eq_contract
    {A C : AffineConnectionValue (M := Q) J} {T : TensorFieldValue 1 2 B Q}
    (hT : RepresentsDifferenceValue A C T)
    (X Y : SmoothVectorFieldValue (M := Q) J) (x : Q) :
    A.cov X Y x - C.cov X Y x = contractValue (T x) (X x) (Y x) := by
  apply eq_of_dual_eq
  intro l
  rw [ConnectionDifference.contract_apply, hT X Y x l]

section Coset

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {H : Subgroup G} [ChartedSpace B (G ⧸ H)] [IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H)]

local notation "I" => 𝓘(ℝ, E)
local notation "π" => (QuotientGroup.mk : G → G ⧸ H)
local notation "o" => (π (1 : G))
local notation "F" => (frameValue (E := E) (H := H) (B := B))

variable (P : ReductivePresentationValue (E := E) H)
  (hs : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue (E := E) (G := G) (M := G ⧸ H) 𝓘(ℝ, B))
  (hb : ∀ g : G, Bijective (fun v : P.m => frameValue (E := E) (H := H) (B := B) g v.val))

private abbrev baseFrame : P.m ≃ₗ[ℝ] TangentSpace J o :=
  LinearEquiv.ofBijective ((F 1).toLinearMap.comp P.m.subtype) (hb 1)

private theorem baseFrame_isotropy (hπ : ContMDiff I J ∞ π) (h : H) (v : P.m) :
    baseFrame P hb (adjointOnComplementValue P h v) =
      differential (leftActionValue (E := E) hs (h : G)) o (baseFrame P hb v) := by
  change (show B from F 1 (adjointOnComplementValue P h v)) =
    (show B from mfderiv J J (fun x : G ⧸ H => (h : G) • x) o (F 1 v))
  have hi := frame_change (B := B) hπ (h : G) h⁻¹ v.val
  have hc : (h : G) * (↑h⁻¹ : G) = 1 := by simp
  have hi' : (show B from F 1 (adjointOnComplementValue P h v)) = (show B from F h v) := by
    have hh := eq_of_heq hi
    change (show B from F ((h : G) * (↑h⁻¹ : G))
      (Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) (↑(h⁻¹)⁻¹ : G) v.val)) =
      (show B from F h v) at hh
    rw [inv_inv] at hh
    exact (congrArg (fun k : G => (show B from F k (adjointOnComplementValue P h v))) hc).symm.trans hh
  have ha := frame_action (B := B) hπ hs (h : G) 1 v.val
  change (show B from F ((h : G) * 1) v) = _ at ha
  exact hi'.trans ((congrArg (fun k : G => (show B from F k v)) (mul_one (h : G))).symm.trans ha)

private abbrev Parameters :=
  {α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m // EquivariantValue P α}

private abbrev Connections :=
  {A : AffineConnectionValue (M := G ⧸ H) J //
    InvariantAffineConnectionValue (leftActionValue (E := E) hs) A}

private theorem realizes_sub_at_base {α : Parameters P}
    {A C : AffineConnectionValue (M := G ⧸ H) J}
    (hA : RealizesValue P α.val hs hb A) (hC : RealizesValue P 0 hs hb C)
    (X Y : SmoothVectorFieldValue (M := G ⧸ H) 𝓘(ℝ, B)) :
    A.cov X Y o - C.cov X Y o =
      baseFrame P hb (α.val ((baseFrame P hb).symm (X o)) ((baseFrame P hb).symm (Y o))) := by
  let v := (baseFrame P hb).symm (X o)
  let w : G → P.m := fun k => coordinatesValue P k (hb k) (Y (π k))
  let u := mfderiv I I (Specs.GeoEleven.LieGroups.leftTranslationValue (1 : G)) 1 v.val
  have hu : mfderiv I J π (1 : G) u = X o := (baseFrame P hb).apply_symm_apply _
  rw [hA.2.1 1 u X Y hu, hC.2.1 1 u X Y hu]
  let z : GroupLieAlgebra I G := mfderiv I I (fun k => (show E from (w k).val)) 1 u
  let a : GroupLieAlgebra I G := Specs.GeoEleven.InfinitesimalAdjoint.adValue (E := E) (G := G)
    (projHValue P (Specs.GeoEleven.MaurerForm.maurerFormValue (E := E) (1 : G) (fun _ => u))).val
    (w 1).val
  have hm : Specs.GeoEleven.MaurerForm.maurerFormValue (E := E) (1 : G) (fun _ => u) = v.val :=
    (GeoEleven.maurerForm_leftFrame (E := E) (1 : G)).1 v.val
  have hp : projMValue P (Specs.GeoEleven.MaurerForm.maurerFormValue
      (E := E) (1 : G) (fun _ => u)) = v := by
    rw [hm]
    exact Submodule.projectionOnto_apply_left _ _
  change F 1 (z + (a + (α.val _ (w 1)).val)) -
    F 1 (z + (a + ((0 : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m) _ (w 1)).val)) =
    F 1 (α.val v (w 1)).val
  rw [hp]
  simp only [LinearMap.zero_apply, Submodule.coe_zero, add_zero, ← add_assoc, map_add,
    add_sub_cancel_left]

variable [T2Space (G ⧸ H)]

private theorem parameter_base (α : Parameters P)
    {A C : AffineConnectionValue (M := G ⧸ H) J}
    (hA : RealizesValue P α.val hs hb A) (hC : RealizesValue P 0 hs hb C)
    {T : TensorFieldValue 1 2 B (G ⧸ H)} (hT : RepresentsDifferenceValue A C T)
    (v w : P.m) :
    contractValue (T o) (baseFrame P hb v) (baseFrame P hb w) = baseFrame P hb (α.val v w) := by
  let X := extendField o (baseFrame P hb v)
  let Y := extendField o (baseFrame P hb w)
  have h := (cov_sub_eq_contract hT X Y o).symm.trans
    (realizes_sub_at_base P hs hb hA hC X Y)
  simpa only [X, Y, extendField_apply, LinearEquiv.symm_apply_apply] using h

variable [SecondCountableTopology (G ⧸ H)]

/-- A difference tensor of invariant connections is recovered from its value
at the identity coset by the differential of left translation. -/
private theorem invariant_difference_transport
    (A C : Connections hs) {T : TensorFieldValue 1 2 B (G ⧸ H)}
    (hT : RepresentsDifferenceValue A.val C.val T) (g : G)
    (u v : TangentSpace J o) :
    let f := leftActionValue (E := E) hs g
    contractValue (T (f o)) (differential f o u) (differential f o v) =
      differential f o (contractValue (T o) u v) := by
  dsimp only
  exact contract_transport _ T
    (ConnectionDifference.difference_natural _ A.val C.val A.val C.val T T
      (A.property g) (C.property g) hT hT) o u v

private theorem classifies_connections
    (hπ : ContMDiff I J ∞ π)
    (conn : Parameters P → Connections hs)
    (hconn : ∀ α, RealizesValue P α.val hs hb (conn α).val) :
    ∃ e : Parameters P ≃ Connections hs,
      (∀ α, e α = conn α) ∧
      ∀ (A : Connections hs) (T : TensorFieldValue 1 2 B (G ⧸ H)),
        RepresentsDifferenceValue A.val (conn (zeroParameter P)).val T →
        ∀ v w, baseFrame P hb ((e.symm A).val v w) =
          contractValue (T o) (baseFrame P hb v) (baseFrame P hb w) := by
  let C := conn (zeroParameter P)
  have hC : RealizesValue P 0 hs hb C.val := hconn (zeroParameter P)
  have hbase (α : Parameters P) (T : TensorFieldValue 1 2 B (G ⧸ H))
      (hT : RepresentsDifferenceValue (conn α).val C.val T) (v w : P.m) :=
    parameter_base P hs hb α (hconn α) hC hT v w
  have hinj : Injective conn := by
    intro α β h
    obtain ⟨T, hT, _⟩ := ConnectionDifference.difference (conn α).val C.val
    have hT' : RepresentsDifferenceValue (conn β).val C.val T.val := h ▸ hT
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    exact (baseFrame P hb).injective ((hbase α T.val hT v w).symm.trans (hbase β T.val hT' v w))
  have hsurj : Surjective conn := by
    intro A
    obtain ⟨T, hT, _⟩ := ConnectionDifference.difference A.val C.val
    let e := baseFrame P hb
    let b := contractLinear (T.val o)
    let α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m :=
      (b.compl₁₂ e.toLinearMap e.toLinearMap).compr₂ e.symm.toLinearMap
    have hα (v w : P.m) : e (α v w) = contractValue (T.val o) (e v) (e w) :=
      e.apply_symm_apply _
    have hinv : EquivariantValue P α := by
      intro h v w
      apply e.injective
      rw [hα, baseFrame_isotropy P hs hb hπ h v, baseFrame_isotropy P hs hb hπ h w,
        baseFrame_isotropy P hs hb hπ h (α v w), hα]
      have hh := invariant_difference_transport hs A C hT (h : G) (e v) (e w)
      have ho : leftActionValue (E := E) hs (h : G) o = o := by
        change π ((h : G) * 1) = π 1
        rw [mul_one, ← one_mul (h : G), QuotientGroup.mk_mul_of_mem _ h.property]
      change contractValue (T.val (leftActionValue (E := E) hs (h : G) o))
        (differential (leftActionValue (E := E) hs (h : G)) o (e v))
        (differential (leftActionValue (E := E) hs (h : G)) o (e w)) = _ at hh
      rwa [ho] at hh
    let p : Parameters P := ⟨α, hinv⟩
    obtain ⟨S, hS, _⟩ := ConnectionDifference.difference (conn p).val C.val
    have hsame (u v : TangentSpace J o) :
        contractValue (S.val o) u v = contractValue (T.val o) u v := by
      obtain ⟨v', rfl⟩ := e.surjective u
      obtain ⟨w', rfl⟩ := e.surjective v
      exact (hbase p S.val hS v' w').trans (hα v' w')
    refine ⟨p, Subtype.ext ?_⟩
    have heval (X Y : SmoothVectorFieldValue (M := G ⧸ H) 𝓘(ℝ, B)) (x : G ⧸ H) :
        (conn p).val.cov X Y x = A.val.cov X Y x := by
      obtain ⟨g, rfl⟩ : ∃ g : G, leftActionValue (E := E) hs g o = x := by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
        exact ⟨g, congrArg π (mul_one g)⟩
      let d := differential (leftActionValue (E := E) hs g) o
      obtain ⟨u, hu⟩ := d.surjective (X (leftActionValue (E := E) hs g o))
      obtain ⟨v, hv⟩ := d.surjective (Y (leftActionValue (E := E) hs g o))
      apply (sub_left_inj (a := C.val.cov X Y (leftActionValue (E := E) hs g o))).mp
      rw [cov_sub_eq_contract hS, cov_sub_eq_contract hT, ← hu, ← hv]
      exact (invariant_difference_transport hs (conn p) C hS g u v).trans
        ((congrArg d (hsame u v)).trans (invariant_difference_transport hs A C hT g u v).symm)
    cases hc : (conn p).val with
    | mk cov₁ h₁ k₁ =>
      cases hA : A.val with
      | mk cov₂ h₂ k₂ =>
        have hcov : cov₁ = cov₂ := by
          apply LinearMap.ext
          intro X
          apply LinearMap.ext
          intro Y
          apply ContMDiffSection.ext
          intro x
          simpa only [hc, hA] using heval X Y x
        subst cov₂
        rfl
  let e := Equiv.ofBijective conn ⟨hinj, hsurj⟩
  refine ⟨e, fun _ => rfl, ?_⟩
  intro A T hT v w
  have he : conn (e.symm A) = A := e.apply_symm_apply A
  exact (hbase (e.symm A) T (he.symm ▸ hT) v w).symm

end Coset

/-- Nomizu's bijection uses the full stabilizer and the canonical zero-parameter
connection on the smooth coset manifold. -/
theorem nomizuBijection : nomizuBijectionType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H P
  obtain ⟨hT2, hSC, B, _, chartQ, _, mQ, _, _, hsub, hs, hb, conn, hconn⟩ :=
    GeoEleven.NomizuConstruction.nomizuConstruction (E := E) H P
  let := hT2
  let := hSC
  let := chartQ
  let := mQ
  let c : Parameters P → Connections hs := fun α => ⟨conn α, (hconn α).1.1⟩
  obtain ⟨e, he, hparam⟩ := classifies_connections P hs hb hsub.1 c (fun α => (hconn α).1)
  refine ⟨hT2, hSC, B, chartQ, mQ, hsub, hs, hb, baseFrame P hb, ?_, e, ?_, ?_⟩
  · intro v
    change frameValue (B := B) (1 : G) v.val = _
    rw [frame_origin]
  · intro α
    rw [he α]
    exact (hconn α).1
  · intro A T hT
    rw [he (zeroParameter P)] at hT
    exact hparam A T.val hT

end GeoEleven.NomizuBijection
