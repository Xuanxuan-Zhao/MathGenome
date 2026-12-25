import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Two
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Dilations
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Coordinates
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_02_RightChart
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_A02
import Mathlib.Algebra.Field.ULift
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.ProjectivePlane

open scoped IsMulCommutative
open private isoSymm isoTrans completionIso from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Two

universe u v w k

private theorem threePointsPerLine_of_no_two (P : ProjectivePlane.{u, v}) (H : P.Line)
    (h : ∀ l : (P.deleteLine H).Line,
      Nat.card {p : (P.deleteLine H).Point // (P.deleteLine H).Incident p l} ≠ 2) :
    PencilDilationSpec.ThreePointsPerLine P H := by
  classical
  intro l
  obtain ⟨a, b, hab, ha, hb⟩ := P.deleteLine_hasTwoPoints H l
  by_cases hc : ∃ c : (P.deleteLine H).Point,
      a ≠ c ∧ b ≠ c ∧ (P.deleteLine H).Incident c l
  · obtain ⟨c, hac, hbc, hc⟩ := hc
    exact ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩
  · exfalso
    apply h l
    apply Nat.card_eq_two_iff.mpr
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, fun he => hab (congrArg Subtype.val he), ?_⟩
    ext ⟨p, hp⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    by_cases hpa : p = a
    · exact Or.inl (Subtype.ext hpa)
    · by_cases hpb : p = b
      · exact Or.inr (Subtype.ext hpb)
      · exact (hc ⟨p, Ne.symm hpa, Ne.symm hpb, hp⟩).elim

private noncomputable def rightCoordinateIso {K : Type k} {D : Type w}
    [DivisionRing K] [DivisionRing D] (e : K ≃+* Dᵐᵒᵖ) :
    IncidenceIso (CoordinatePlane.incidence K (Fin 3 → K))
      (CoordinatePlane.incidence Dᵐᵒᵖ (Fin 3 → D)) := by
  letI : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  letI : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv_symm e
  let f : K ≃ D := e.toEquiv.trans MulOpposite.opEquiv.symm
  let g : (Fin 3 → K) ≃ₛₗ[e.toRingHom] (Fin 3 → D) :=
    { Equiv.piCongrRight (fun _ => f) with
      map_add' := fun x y => by
        funext i
        exact congrArg MulOpposite.unop (map_add e (x i) (y i))
      map_smul' := fun a x => by
        funext i
        exact congrArg MulOpposite.unop (map_mul e a (x i)) }
  exact CoordinatePlane.mapIso g

section Chart

variable {K : Type k} {V : Type w} [DivisionRing K] [AddCommGroup V] [Module K V]

private abbrev splitPlane (h : Module.finrank K (K × V) = 3) :=
  CoordinatePlane.plane h

private noncomputable def splitInfinity (h : Module.finrank K (K × V) = 3)
    (hV : Module.finrank K V = 2) : (splitPlane h).Line :=
  ⟨RightChart.infinity, by
    let e : V ≃ₗ[K] (RightChart.infinity : Submodule K (K × V)) :=
      { toFun := fun x => ⟨(0, x), rfl⟩
        invFun := fun x => x.val.2
        left_inv := fun _ => rfl
        right_inv := fun x => Subtype.ext (Prod.ext x.property.symm rfl)
        map_add' := fun _ _ => Subtype.ext (Prod.ext (zero_add (0 : K)).symm rfl)
        map_smul' := fun a x => Subtype.ext (Prod.ext (mul_zero a).symm rfl) }
    exact e.finrank_eq.symm.trans hV⟩

/-- An affine point chart identifying each join with its vector affine line
extends to the full projective model. -/
private noncomputable def extendAffineChart (P : ProjectivePlane.{u, v}) (H : P.Line)
    (h : Module.finrank K (K × V) = 3) (hV : Module.finrank K V = 2)
    (τ : (P.deleteLine H).Point ≃ V)
    (hτ : ∀ (x y z : (P.deleteLine H).Point) (hxy : x ≠ y),
      (P.deleteLineAffine H).Incident z ((P.deleteLineAffine H).join hxy) ↔
        τ z ∈ RightChart.affineLine (K := K) (τ x) (τ y - τ x)) :
    IncidenceIso P.toIncidenceStructure (CoordinatePlane.incidence K (K × V)) := by
  classical
  let A := P.deleteLineAffine H
  let Q := splitPlane h
  let I := splitInfinity h hV
  let B := Q.deleteLineAffine I
  obtain ⟨hinj, hrange⟩ := RightChart.finite_chart K V
  let pt (x : V) : B.Point :=
    ⟨RightChart.finitePoint (K := K) x, fun hx =>
      (Set.ext_iff.mp hrange _).mp ⟨x, rfl⟩ hx⟩
  have hpt : Function.Bijective pt := by
    refine ⟨fun _ _ he => hinj (congrArg Subtype.val he), ?_⟩
    intro p
    obtain ⟨x, hx⟩ := (Set.ext_iff.mp hrange p.val).mpr p.property
    exact ⟨x, Subtype.ext hx⟩
  let e := τ.trans (Equiv.ofBijective pt hpt)
  have chartJoin (x y z : A.Point) (hxy : x ≠ y) :
      B.Incident (e z) (B.join (e.injective.ne hxy)) ↔
        A.Incident z (A.join hxy) := by
    let d := τ y - τ x
    have hd : d ≠ 0 := sub_ne_zero.mpr (τ.injective.ne hxy.symm)
    let L : Q.Line := ⟨RightChart.lineClosure (τ x) d, RightChart.lineClosure_isLine _ _ hd⟩
    let l : B.Line := ⟨L, fun he =>
      (RightChart.line_meeting_chart L.val L.property).2
        ⟨τ x, d, hd, rfl⟩ (le_of_eq (congrArg Subtype.val he))⟩
    have htrace (p : A.Point) :
        B.Incident (e p) l ↔ τ p ∈ RightChart.affineLine (K := K) (τ x) d := by
      change τ p ∈ RightChart.trace (RightChart.lineClosure (τ x) d) ↔ _
      rw [RightChart.trace_lineClosure]
    have hl : l = B.join (e.injective.ne hxy) :=
      (B.toIncidenceStructure.join_eq_iff B.unique_join (e.injective.ne hxy) l).2
        ⟨(htrace x).2 ⟨0, by simp⟩, (htrace y).2 ⟨1, by simp [d]⟩⟩
    rw [← hl, htrace]
    exact (hτ x y z hxy).symm
  have lineImage (l : A.Line) :
      ∃ m : B.Line, ∀ z : A.Point, B.Incident (e z) m ↔ A.Incident z l := by
    obtain ⟨x, y, hxy, hx, hy⟩ := P.deleteLine_hasTwoPoints H l
    have hl := (A.toIncidenceStructure.join_eq_iff A.unique_join hxy l).2 ⟨hx, hy⟩
    exact ⟨B.join (e.injective.ne hxy), fun z => hl.symm ▸ chartJoin x y z hxy⟩
  choose line hline using lineImage
  have hlineBij : Function.Bijective line := by
    constructor
    · intro l m he
      obtain ⟨x, y, hxy, hx, hy⟩ := P.deleteLine_hasTwoPoints H l
      have hj := A.toIncidenceStructure.join_eq_iff A.unique_join hxy
      exact ((hj l).2 ⟨hx, hy⟩).trans
        ((hj m).2 ⟨(hline m x).1 (he ▸ (hline l x).2 hx),
          (hline m y).1 (he ▸ (hline l y).2 hy)⟩).symm
    · intro m
      obtain ⟨p, q, hpq, hp, hq⟩ := Q.deleteLine_hasTwoPoints I m
      obtain ⟨x, rfl⟩ := e.surjective p
      obtain ⟨y, rfl⟩ := e.surjective q
      have hxy : x ≠ y := fun he => hpq (congrArg e he)
      let l := A.join hxy
      have hl := (A.toIncidenceStructure.join_eq_iff A.unique_join hxy l).1 rfl
      have hj := B.toIncidenceStructure.join_eq_iff B.unique_join hpq
      have hImage := (hj (line l)).2 ⟨(hline l x).2 hl.1, (hline l y).2 hl.2⟩
      exact ⟨l, hImage.trans ((hj m).2 ⟨hp, hq⟩).symm⟩
  let ea : IncidenceIso A.toIncidenceStructure B.toIncidenceStructure :=
    ⟨e, Equiv.ofBijective line hlineBij, fun z l => hline l z⟩
  exact isoTrans (isoSymm (P.deletionCompletionIso H))
    (isoTrans (completionIso ea) (Q.deletionCompletionIso I))

end Chart

/-- The forward Desargues condition suffices for coordinatization by a
division ring with right homogeneous coordinates. -/
theorem desarguesian_coordinatization :
    DesarguesianCoordinatizationSpec.coordinatization.{u, v} := by
  classical
  intro P hD
  obtain ⟨a, b, c, d, hab, _⟩ := P.exists_quadrangle
  let H := P.join hab.1
  let A := P.deleteLineAffine H
  by_cases h2 : ∃ l : (P.deleteLine H).Line,
      Nat.card {p : (P.deleteLine H).Point // (P.deleteLine H).Incident p l} = 2
  · obtain ⟨l, hl⟩ := h2
    obtain ⟨_, _, _, _, ⟨e⟩⟩ := twoPointDeletion P H l hl
    let D := ULift.{u} (ZMod 2)
    let r : ZMod 2 ≃+* Dᵐᵒᵖ :=
      ULift.ringEquiv.symm.trans (RingEquiv.toOpposite D)
    exact ⟨D, inferInstance, ⟨isoTrans e
      (isoTrans (isoSymm (CoordinatePlane.fieldIso (ZMod 2))) (rightCoordinateIso r))⟩⟩
  have h3 := threePointsPerLine_of_no_two P H (fun l hl => h2 ⟨l, hl⟩)
  have hTrans (x y : A.Point) (hxy : x ≠ y) :
      ∃ t : Equiv.Perm A.Point, A.IsDilation t ∧ (∀ z : A.Point, z ≠ t z) ∧ t x = y := by
    obtain ⟨f, hf, hxy', hmove⟩ := P.exists_fixedPointFree_dilation H hD h3 hxy
    exact ⟨f, hf, hmove, hxy'⟩
  obtain ⟨O, _, _, _⟩ := A.exists_triangle
  have hr : CoordinateSpec.RadialTransitivity A O := by
    intro l X Y hOl hXl hYl hXO hYO
    have hl : l = A.join hXO.symm :=
      (A.toIncidenceStructure.join_eq_iff A.unique_join hXO.symm l).2 ⟨hOl, hXl⟩
    have hYjoin : A.Incident Y (A.join hXO.symm) :=
      (congrArg (fun m => A.Incident Y m) hl).mp hYl
    exact P.exists_dilation_fixing_center H hD h3 hXO.symm hYO.symm hYjoin
  let := A.translationGroup_isMulCommutative hTrans
  let Td := A.directionTranslationGroup
  let K := ScalarSpec.scalars Td
  let V := Additive A.translationGroup
  have hReg := A.regularDirections hTrans
  let : DivisionRing K := ScalarSpec.divisionRing hReg
  let : Module K V := CoordinateSpec.evaluationModule Td
  obtain ⟨τ, _, hτ⟩ := CoordinateSpec.affine_line_coordinates A A.translationGroup Td hReg O hr
  obtain ⟨_, _, basis, _⟩ := CoordinateSpec.basis_in_directions A A.translationGroup Td hReg O hr
  let b : Module.Basis (Fin 2) K V := basis
  let := Module.Finite.of_basis b
  have hV : Module.finrank K V = 2 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hKV : Module.finrank K (K × V) = 3 := by
    rw [Module.finrank_prod, Module.finrank_self, hV]
  have haff (x y z : A.Point) (hxy : x ≠ y) :
      A.Incident z (A.join hxy) ↔ τ z ∈ RightChart.affineLine (K := K) (τ x) (τ y - τ x) := by
    rw [hτ x y z hxy]
    exact ⟨fun ⟨a, ha⟩ => ⟨a.unop, ha⟩, fun ⟨a, ha⟩ => ⟨MulOpposite.op a, ha⟩⟩
  let e := extendAffineChart P H hKV hV τ haff
  let f : (K × V) ≃ₗ[K] (Fin 3 → K) :=
    ((LinearEquiv.refl K K).prodCongr b.equivFun).trans
      (Fin.consLinearEquiv K (fun _ : Fin 3 => K))
  exact ⟨Kᵐᵒᵖ, inferInstance, ⟨isoTrans e
    (isoTrans (CoordinatePlane.mapIso f) (rightCoordinateIso (RingEquiv.opOp K)))⟩⟩

end JointGeometry.ProjectivePlane
