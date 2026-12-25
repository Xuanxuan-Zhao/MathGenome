import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_CoordinatePlane
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Incidence
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_01
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! Projective planes of three-dimensional vector spaces and their coordinate changes. -/

namespace JointGeometry.CoordinatePlane

open Module

universe u v

/-- The points, lines, and incidence determined by the vector subspaces. -/
abbrev incidence := CoordinatePlaneSpec.incidence

section Plane

variable {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]

private theorem uniqueJoins [FiniteDimensional K V] : (incidence K V).HasUniqueJoins := by
  intro p q hpq
  obtain ⟨_, L, ⟨hL, hp, hq⟩, unique⟩ := Projective.line_through_points p q hpq
  refine ⟨⟨L, hL⟩, ⟨hp, hq⟩, ?_⟩
  rintro ⟨M, hM⟩ ⟨hp', hq'⟩
  exact Subtype.ext (unique M ⟨hM, hp', hq'⟩)

private theorem uniqueMeets [FiniteDimensional K V] (hV : finrank K V = 3) :
    (incidence K V).HasUniqueMeets := by
  intro L M hLM
  obtain ⟨p, hp⟩ := Projective.point_of_plane_lines hV L.val M.val L.property M.property
    (fun h => hLM (Subtype.ext h))
  have characterization (q : Projectivization K V) :
      ((incidence K V).Incident q L ∧ (incidence K V).Incident q M) ↔ q = p := by
    change q ∈ Projective.pointSet L.val ∩ Projective.pointSet M.val ↔ q = p
    rw [hp]
    rfl
  exact ⟨p, (characterization p).mpr rfl, fun q hq => (characterization q).mp hq⟩

private theorem basisSum_coordinate (b : Basis (Fin 3) K V) (i : Fin 3) :
    b.equivFun (b 0 + b 1 + b 2) i = 1 := by
  fin_cases i <;> simp [Pi.add_apply]

private theorem basisSum_ne_zero (b : Basis (Fin 3) K V) : b 0 + b 1 + b 2 ≠ 0 := by
  intro h
  have h' := basisSum_coordinate b 0
  rw [h, map_zero] at h'
  exact one_ne_zero h'.symm

/-- The three basis points and the point of their sum form a quadrangle. -/
theorem basis_quadrangle (b : Basis (Fin 3) K V) :
    (incidence K V).Quadrangle
      (Projectivization.mk K (b 0) (b.ne_zero 0))
      (Projectivization.mk K (b 1) (b.ne_zero 1))
      (Projectivization.mk K (b 2) (b.ne_zero 2))
      (Projectivization.mk K (b 0 + b 1 + b 2) (basisSum_ne_zero b)) := by
  let p (i : Fin 3) := Projectivization.mk K (b i) (b.ne_zero i)
  let s := b 0 + b 1 + b 2
  let q := Projectivization.mk K s (basisSum_ne_zero b)
  change (incidence K V).Quadrangle (p 0) (p 1) (p 2) q
  have distinct {i j : Fin 3} (hij : i ≠ j) : p i ≠ p j := by
    intro h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
    have hc := congrArg (fun x => b.equivFun x i) ha
    simp [Pi.smul_apply, Basis.equivFun_self, Ne.symm hij] at hc
  have distinctSum (i j : Fin 3) (hij : i ≠ j) : p i ≠ q := by
    intro h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h.symm
    have hc := congrArg (fun x => b.equivFun x j) ha
    simp [Pi.smul_apply, hij, s, basisSum_coordinate] at hc
  have axisMem (i : Fin 3) (l : (incidence K V).Line) :
      (incidence K V).Incident (p i) l → b i ∈ l.val :=
    (Projective.mem_pointSet_mk l.val _ _).mp
  have sumMem (l : (incidence K V).Line) :
      (incidence K V).Incident q l → s ∈ l.val :=
    (Projective.mem_pointSet_mk l.val _ _).mp
  have impossible (l : (incidence K V).Line)
      (h0 : b 0 ∈ l.val) (h1 : b 1 ∈ l.val) (h2 : b 2 ∈ l.val) : False := by
    have hspan : Submodule.span K (Set.range b) ≤ l.val := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    rw [b.span_eq] at hspan
    have hrank := l.property
    rw [top_le_iff.mp hspan, finrank_top, finrank_eq_card_basis b] at hrank
    exact (by decide : Fintype.card (Fin 3) ≠ 2) hrank
  have h01 := distinct (i := 0) (j := 1) (by decide)
  have h02 := distinct (i := 0) (j := 2) (by decide)
  have h12 := distinct (i := 1) (j := 2) (by decide)
  have h0q := distinctSum 0 1 (by decide)
  have h1q := distinctSum 1 2 (by decide)
  have h2q := distinctSum 2 0 (by decide)
  refine ⟨⟨h01, h02, h12, ?_⟩, ⟨h01, h0q, h1q, ?_⟩,
    ⟨h02, h0q, h2q, ?_⟩, ⟨h12, h1q, h2q, ?_⟩⟩
  · rintro ⟨l, h0, h1, h2⟩
    exact impossible l (axisMem 0 l h0) (axisMem 1 l h1) (axisMem 2 l h2)
  · rintro ⟨l, h0, h1, hq⟩
    have h := l.val.sub_mem (sumMem l hq) (l.val.add_mem (axisMem 0 l h0) (axisMem 1 l h1))
    rw [show s - (b 0 + b 1) = b 2 by dsimp [s]; abel] at h
    exact impossible l (axisMem 0 l h0) (axisMem 1 l h1) h
  · rintro ⟨l, h0, h2, hq⟩
    have h := l.val.sub_mem (sumMem l hq) (l.val.add_mem (axisMem 0 l h0) (axisMem 2 l h2))
    rw [show s - (b 0 + b 2) = b 1 by dsimp [s]; abel] at h
    exact impossible l (axisMem 0 l h0) h (axisMem 2 l h2)
  · rintro ⟨l, h1, h2, hq⟩
    have h := l.val.sub_mem (sumMem l hq) (l.val.add_mem (axisMem 1 l h1) (axisMem 2 l h2))
    rw [show s - (b 1 + b 2) = b 0 by dsimp [s]; abel] at h
    exact impossible l h (axisMem 1 l h1) (axisMem 2 l h2)

/-- The projective plane of a vector space of vector dimension three. -/
def plane (hV : finrank K V = 3) : ProjectivePlane.{v, v} :=
  haveI := Module.finite_of_finrank_eq_succ hV
  ProjectivePlane.ofAxioms (incidence K V) uniqueJoins (uniqueMeets hV)
    (let b := Module.finBasisOfFinrankEq K V hV
     ⟨_, _, _, _, basis_quadrangle b⟩)

theorem realizes_plane : CoordinatePlaneSpec.realizesPlane := by
  intro K V _ _ _ hV
  exact ⟨plane hV, rfl⟩

end Plane

section Coordinates

open MulOpposite

private def rightScalarEquiv (D : Type*) [DivisionRing D] : Dᵐᵒᵖ ≃ₗ[Dᵐᵒᵖ] D where
  toEquiv := opEquiv.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The standard basis of the right coordinate three-space. -/
noncomputable def rightBasis (D : Type*) [DivisionRing D] : Basis (Fin 3) Dᵐᵒᵖ (Fin 3 → D) :=
  (Pi.basisFun Dᵐᵒᵖ (Fin 3)).map (LinearEquiv.piCongrRight fun _ => rightScalarEquiv D)

@[simp] theorem rightBasis_apply (D : Type*) [DivisionRing D] (i : Fin 3) :
    rightBasis D i = Pi.single i 1 := by
  classical
  ext j
  simp only [rightBasis, Basis.map_apply, Pi.basisFun_apply, LinearEquiv.piCongrRight_apply]
  by_cases h : i = j
  · subst j
    simp [rightScalarEquiv]
  · simp [Pi.single_eq_of_ne (Ne.symm h), rightScalarEquiv]

/-- The usual plane over a division ring, with right homogeneous coordinates. -/
def rightPlane (D : Type*) [DivisionRing D] : ProjectivePlane :=
  plane (by simpa using finrank_eq_card_basis (rightBasis D))

theorem right_realizes_plane : CoordinatePlaneSpec.rightRealizesPlane := by
  intro D _
  exact ⟨rightPlane D, rfl⟩

/-- The usual plane over a field with its ordinary coordinate module. -/
def fieldPlane (F : Type*) [Field F] : ProjectivePlane :=
  plane (K := F) (V := Fin 3 → F) (by simp)

theorem field_realizes_plane : CoordinatePlaneSpec.fieldRealizesPlane := by
  intro F _
  exact ⟨fieldPlane F, rfl⟩

private theorem mk_congr {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (h : x = y) :
    Projectivization.mk K x hx = Projectivization.mk K y hy := by
  subst y
  rfl

theorem right_quadrangle : CoordinatePlaneSpec.rightQuadrangle := by
  intro D _
  have hs : rightBasis D 0 + rightBasis D 1 + rightBasis D 2 = fun _ => (1 : D) := by
    ext j
    fin_cases j <;> simp [Pi.add_apply]
  have h := basis_quadrangle (rightBasis D)
  rw [mk_congr _ _ (rightBasis_apply D 0), mk_congr _ _ (rightBasis_apply D 1),
      mk_congr _ _ (rightBasis_apply D 2), mk_congr _ _ hs] at h
  exact h

end Coordinates

section Transport

variable {K L V W : Type*} [DivisionRing K] [DivisionRing L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
  {σ : K →+* L} {τ : L →+* K} [RingHomInvPair σ τ] [RingHomInvPair τ σ]

private theorem semilinear_finrank (e : V ≃ₛₗ[σ] W) : finrank K V = finrank L W := by
  classical
  let b := Module.Free.chooseBasis K V
  let c : Basis _ L W := Basis.mk
    (b.linearIndependent.map_of_surjective_injectiveₛ σ e.toLinearMap.toAddMonoidHom
      (RingHomSurjective.is_surjective (σ := σ)) e.injective e.map_smulₛₗ)
    (by
      change ⊤ ≤ Submodule.span L (Set.range (e ∘ b))
      rw [Set.range_comp]
      change ⊤ ≤ Submodule.span L (e.toLinearMap '' Set.range b)
      rw [← Submodule.map_span e.toLinearMap, b.span_eq, Submodule.map_top,
        LinearMap.range_eq_top.mpr e.surjective])
  rw [finrank_eq_nat_card_basis b, finrank_eq_nat_card_basis c]

private theorem map_finrank (e : V ≃ₛₗ[σ] W) (S : Submodule K V) :
    finrank L (S.map e.toLinearMap) = finrank K S :=
  (semilinear_finrank (e.submoduleMap S)).symm

private theorem projective_map_bijective (e : V ≃ₛₗ[σ] W) :
    Function.Bijective (Projectivization.map e.toLinearMap e.injective) := by
  refine ⟨Projectivization.map_injective e.toLinearMap e.injective, ?_⟩
  intro p
  induction p using Projectivization.ind with
  | h w hw =>
    have hv : e.symm w ≠ 0 := map_zero e.symm ▸ e.symm.injective.ne hw
    exact ⟨Projectivization.mk K (e.symm w) hv, by
      simp [Projectivization.map_mk]⟩

private theorem semilinear_submodule (e : V ≃ₛₗ[σ] W) (p : Projectivization K V) :
    (Projectivization.map e.toLinearMap e.injective p).submodule =
      p.submodule.map e.toLinearMap := by
  induction p using Projectivization.ind with
  | h x hx =>
    simp only [Projectivization.map_mk, Projectivization.submodule_mk,
      Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]

/-- A semilinear equivalence induces an incidence isomorphism by direct image. -/
noncomputable def mapIso (e : V ≃ₛₗ[σ] W) :
    IncidenceIso (incidence K V) (incidence L W) := by
  let f := Equiv.ofBijective _ (projective_map_bijective e)
  let g := Submodule.orderIsoMapComap e
  let g' : (incidence K V).Line ≃ (incidence L W).Line :=
    g.toEquiv.subtypeEquiv fun S => (map_finrank e S).symm ▸ Iff.rfl
  refine IncidenceIso.ofEquivs _ _ f g' fun p l => ?_
  change (Projectivization.map e.toLinearMap e.injective p).submodule ≤
    l.val.map e.toLinearMap ↔ p.submodule ≤ l.val
  rw [semilinear_submodule, Submodule.map_le_map_iff_of_injective e.injective]

theorem linear_compatibility : CoordinatePlaneSpec.linearCompatibility := by
  intro K V W _ _ _ _ _ e
  exact ⟨mapIso e, fun _ => rfl, fun _ => rfl⟩

end Transport

section Field

local instance (F : Type*) [Field F] :
    RingHomInvPair (RingEquiv.toOpposite F).toRingHom
      (RingEquiv.toOpposite F).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite F)

local instance (F : Type*) [Field F] :
    RingHomInvPair (RingEquiv.toOpposite F).symm.toRingHom
      (RingEquiv.toOpposite F).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite F)

/-- The identity on coordinate vectors induces the isomorphism with the right model. -/
noncomputable def fieldIso (F : Type*) [Field F] :
    IncidenceIso (incidence F (Fin 3 → F)) (incidence Fᵐᵒᵖ (Fin 3 → F)) :=
  mapIso (Projective.fieldCoordinateEquiv F (Fin 3))

theorem field_compatibility : CoordinatePlaneSpec.fieldCompatibility := by
  intro F _
  refine ⟨fieldIso F, fun _ => rfl, fun l v => ?_⟩
  change v ∈ l.val.map (Projective.fieldCoordinateEquiv F (Fin 3)).toLinearMap ↔ v ∈ l.val
  rw [Submodule.mem_map]
  change (∃ x ∈ l.val, x = v) ↔ v ∈ l.val
  exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hv => ⟨v, hv, rfl⟩⟩

end Field

end JointGeometry.CoordinatePlane
