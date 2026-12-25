import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Space
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_CoordinatePlane
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_05_Embed
import Mathlib.LinearAlgebra.Pi

namespace JointGeometry.CoordinateSpace

open Module

abbrev incidence := CoordinateSpaceSpec.incidence

section VectorSpace

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

private theorem mk_submodule_le (U : Submodule K V) (x : V) (hx : x ≠ 0) :
    (Projectivization.mk K x hx).submodule ≤ U ↔ x ∈ U := by
  rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]

/-- The projective points of a subspace, identified with the ambient points it contains. -/
private noncomputable def pointEquiv (U : Submodule K V) :
    Projectivization K U ≃ {p : Projectivization K V // p.submodule ≤ U} := by
  let f := Projectivization.map U.subtype (show Function.Injective U.subtype from
    Subtype.val_injective)
  have hmap (p : Projectivization K U) : (f p).submodule ≤ U := by
    induction p using Projectivization.ind with
    | h x hx =>
      rw [show f (Projectivization.mk K x hx) = _ from
        Projectivization.map_mk U.subtype Subtype.val_injective x hx]
      exact (mk_submodule_le U x.val _).2 x.property
  refine Equiv.ofBijective (fun p => ⟨f p, hmap p⟩) ⟨?_, ?_⟩
  · intro p q h
    exact Projectivization.map_injective U.subtype Subtype.val_injective (congrArg Subtype.val h)
  · rintro ⟨p, hp⟩
    induction p using Projectivization.ind with
    | h x hx =>
      let y : U := ⟨x, (mk_submodule_le U x hx).1 hp⟩
      have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
      exact ⟨Projectivization.mk K y hy, Subtype.ext rfl⟩

/-- Subspace inclusion identifies the intrinsic coordinate plane with the
full point and line incidence inherited from the ambient space. -/
noncomputable def planeIso (π : (incidence K V).Plane) :
    IncidenceIso (CoordinatePlane.incidence K π.val) ((incidence K V).planeIncidence π) := by
  let U := π.val
  let g₀ : {L : Submodule K U // finrank K L = 2} ≃
      {L : Set.Iic U // finrank K L.val = 2} :=
    (U.mapIic).toEquiv.subtypeEquiv fun L => by
      change finrank K L = 2 ↔ finrank K (L.map U.subtype) = 2
      rw [Submodule.finrank_map_subtype_eq]
  let g : (CoordinatePlane.incidence K U).Line ≃ ((incidence K V).planeIncidence π).Line :=
    g₀.trans
      { toFun := fun ⟨⟨L, hLU⟩, hL⟩ => ⟨⟨L, hL⟩, hLU⟩
        invFun := fun ⟨⟨L, hL⟩, hLU⟩ => ⟨⟨L, hLU⟩, hL⟩
        left_inv := by rintro ⟨⟨L, hLU⟩, hL⟩; rfl
        right_inv := by rintro ⟨⟨L, hL⟩, hLU⟩; rfl }
  refine ⟨pointEquiv U, g, ?_⟩
  intro p L
  induction p using Projectivization.ind with
  | h x hx =>
    have hinj : Function.Injective U.subtype := Subtype.val_injective
    change (Projectivization.map U.subtype hinj (Projectivization.mk K x hx)).submodule ≤
      L.val.map U.subtype ↔ (Projectivization.mk K x hx).submodule ≤ L.val
    rw [Projectivization.map_mk, mk_submodule_le, mk_submodule_le, Submodule.mem_map]
    exact ⟨fun ⟨y, hy, he⟩ => hinj he ▸ hy, fun hxL => ⟨x, hxL, rfl⟩⟩

private theorem three_points (L : (incidence K V).Line) :
    ∃ a b c : Projectivization K V,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        a.submodule ≤ L.val ∧ b.submodule ≤ L.val ∧ c.submodule ≤ L.val := by
  have := Module.finite_of_finrank_eq_succ L.property
  let b := Module.finBasisOfFinrankEq K L.val L.property
  let s := b 0 + b 1
  have hs (i : Fin 2) : b.equivFun s i = 1 := by
    fin_cases i <;> simp [s, Pi.add_apply]
  have hs0 : s ≠ 0 := by
    intro h
    have he := hs 0
    rw [h, map_zero] at he
    exact zero_ne_one he
  let a := Projectivization.mk K (b 0) (b.ne_zero 0)
  let c := Projectivization.mk K (b 1) (b.ne_zero 1)
  let d := Projectivization.mk K s hs0
  have hac : a ≠ c := by
    intro h
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 h
    have he := congrArg (fun x => b.equivFun x 0) ht
    simp [Pi.smul_apply] at he
  have had : a ≠ d := by
    intro h
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 h.symm
    have he := congrArg (fun x => b.equivFun x 1) ht
    simp [Pi.smul_apply, hs] at he
  have hcd : c ≠ d := by
    intro h
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 h.symm
    have he := congrArg (fun x => b.equivFun x 0) ht
    simp [Pi.smul_apply, hs] at he
  let e := pointEquiv L.val
  exact ⟨(e a).val, (e c).val, (e d).val,
    fun h => hac (e.injective (Subtype.ext h)),
    fun h => had (e.injective (Subtype.ext h)),
    fun h => hcd (e.injective (Subtype.ext h)),
    (e a).property, (e c).property, (e d).property⟩

private theorem exists_point_le (U : Submodule K V) (h : U ≠ ⊥) :
    ∃ p : Projectivization K V, p.submodule ≤ U := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨Projectivization.mk K x hx0, (mk_submodule_le U x hx0).2 hx⟩

private theorem plane_unique_meet (π : (incidence K V).Plane) :
    ((incidence K V).planeIncidence π).HasUniqueMeets := by
  let P := CoordinatePlane.plane (K := K) π.property
  let e := planeIso π
  intro l m hlm
  obtain ⟨l', rfl⟩ := e.lineEquiv.surjective l
  obtain ⟨m', rfl⟩ := e.lineEquiv.surjective m
  obtain ⟨p, ⟨hp, hq⟩, hu⟩ := P.unique_meet (fun h => hlm (congrArg e.lineEquiv h))
  refine ⟨e.pointEquiv p, ⟨(e.incident_iff p l').2 hp, (e.incident_iff p m').2 hq⟩, ?_⟩
  intro q hq
  obtain ⟨q, rfl⟩ := e.pointEquiv.surjective q
  exact congrArg e.pointEquiv (hu q ⟨(e.incident_iff q l').1 hq.1, (e.incident_iff q m').1 hq.2⟩)

private theorem plane_quadrangle (π : (incidence K V).Plane) :
    ∃ a b c d : ((incidence K V).planeIncidence π).Point,
      ((incidence K V).planeIncidence π).Quadrangle a b c d := by
  let P := CoordinatePlane.plane (K := K) π.property
  let e := planeIso π
  have map_triangle {a b c : P.Point} (h : P.toIncidenceStructure.Triangle a b c) :
      ((incidence K V).planeIncidence π).Triangle
        (e.pointEquiv a) (e.pointEquiv b) (e.pointEquiv c) :=
    ⟨e.pointEquiv.injective.ne h.1, e.pointEquiv.injective.ne h.2.1,
      e.pointEquiv.injective.ne h.2.2.1,
      fun hcol => h.2.2.2 ((e.collinear_iff a b c).1 hcol)⟩
  obtain ⟨a, b, c, d, h1, h2, h3, h4⟩ := P.exists_quadrangle
  exact ⟨e.pointEquiv a, e.pointEquiv b, e.pointEquiv c, e.pointEquiv d,
    map_triangle h1, map_triangle h2, map_triangle h3, map_triangle h4⟩

variable [FiniteDimensional K V]

private theorem unique_join : (incidence K V).toIncidenceStructure.HasUniqueJoins := by
  intro p q hpq
  obtain ⟨_, L, ⟨hL, hp, hq⟩, hu⟩ := Projective.line_through_points p q hpq
  exact ⟨⟨L, hL⟩, ⟨hp, hq⟩, fun M hM => Subtype.ext (hu M.val ⟨M.property, hM⟩)⟩

private theorem join_in_plane {a b : (incidence K V).Point} {L : (incidence K V).Line}
    {π : (incidence K V).Plane} (hab : a ≠ b)
    (ha : a.submodule ≤ L.val) (hb : b.submodule ≤ L.val)
    (haπ : a.submodule ≤ π.val) (hbπ : b.submodule ≤ π.val) : L.val ≤ π.val := by
  have h := (Projective.line_through_points a b hab).1
  have he := Submodule.eq_of_le_of_finrank_le (sup_le ha hb) (L.property.trans_le h.ge)
  exact he ▸ sup_le haπ hbπ

private theorem unique_plane {a b c : (incidence K V).Point}
    (ht : (incidence K V).toIncidenceStructure.Triangle a b c) :
    ∃! π : (incidence K V).Plane, a.submodule ≤ π.val ∧ b.submodule ≤ π.val ∧
      c.submodule ≤ π.val := by
  let L := a.submodule ⊔ b.submodule
  have hL : finrank K L = 2 := (Projective.line_through_points a b ht.1).1
  have hnot : ¬ c.submodule ≤ L := fun hc =>
    ht.2.2.2 ⟨⟨L, hL⟩, le_sup_left, le_sup_right, hc⟩
  have hinf : c.submodule ⊓ L = ⊥ := by
    have hlt : c.submodule ⊓ L < c.submodule :=
      lt_of_le_of_ne inf_le_left fun h => hnot (h ▸ inf_le_right)
    have hr := Submodule.finrank_lt_finrank_of_lt hlt
    rw [Projectivization.finrank_submodule] at hr
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hr := Submodule.finrank_sup_add_finrank_inf_eq c.submodule L
  rw [hinf, finrank_bot, Projectivization.finrank_submodule, hL, add_zero] at hr
  refine ⟨⟨c.submodule ⊔ L, hr⟩, ⟨le_sup_left.trans le_sup_right,
    le_sup_right.trans le_sup_right, le_sup_left⟩, ?_⟩
  intro π hπ
  exact Subtype.ext (Submodule.eq_of_le_of_finrank_le (sup_le hπ.2.2 (sup_le hπ.1 hπ.2.1))
    (π.property.trans_le hr.ge)).symm

private theorem outside_point (hV : finrank K V = 4) (π : (incidence K V).Plane) :
    ∃ p : Projectivization K V, ¬ p.submodule ≤ π.val := by
  have hlt : finrank K π.val < finrank K V := by rw [π.property, hV]; decide
  obtain ⟨x, hx⟩ := Submodule.exists_of_finrank_lt π.val hlt
  have hnot : x ∉ π.val := by simpa using hx (1 : K) one_ne_zero
  have hx0 : x ≠ 0 := fun h => hnot (h ▸ π.val.zero_mem)
  exact ⟨Projectivization.mk K x hx0, fun h => hnot ((mk_submodule_le π.val x hx0).1 h)⟩

private theorem planes_intersect (hV : finrank K V = 4) {π σ : (incidence K V).Plane}
    (hne : π ≠ σ) :
    ∃ L : (incidence K V).Line, ∀ p : Projectivization K V,
      p.submodule ≤ L.val ↔ p.submodule ≤ π.val ∧ p.submodule ≤ σ.val := by
  have hlt : π.val < π.val ⊔ σ.val :=
    lt_of_le_of_ne le_sup_left (fun he => hne (Subtype.ext
      (Submodule.eq_of_le_of_finrank_le (he ▸ le_sup_right) (π.property.trans_le σ.property.ge)).symm))
  have hmin := Submodule.finrank_lt_finrank_of_lt hlt
  have hmax := Submodule.finrank_le (π.val ⊔ σ.val)
  have hr := Submodule.finrank_sup_add_finrank_inf_eq π.val σ.val
  rw [π.property] at hmin
  rw [hV] at hmax
  rw [π.property, σ.property] at hr
  exact ⟨⟨π.val ⊓ σ.val, by omega⟩, fun _ => le_inf_iff⟩

private theorem line_meets_plane (hV : finrank K V = 4)
    (L : (incidence K V).Line) (π : (incidence K V).Plane) :
    ∃ p : Projectivization K V, p.submodule ≤ L.val ∧ p.submodule ≤ π.val := by
  have hmax := Submodule.finrank_le (L.val ⊔ π.val)
  have hr := Submodule.finrank_sup_add_finrank_inf_eq L.val π.val
  rw [hV] at hmax
  rw [L.property, π.property] at hr
  obtain ⟨p, hp⟩ := exists_point_le (L.val ⊓ π.val) (fun h => by
    rw [h, finrank_bot] at hr
    omega)
  exact ⟨p, le_inf_iff.mp hp⟩

/-- The projective space of a four-dimensional vector space. -/
def space (hV : finrank K V = 4) (π₀ : (incidence K V).Plane) : ProjectiveSpace3 :=
  { toSpaceIncidence := incidence K V
    unique_join := unique_join
    three_points := three_points
    point_in_plane := fun h₁ h₂ => h₁.trans h₂
    join_in_plane := join_in_plane
    plane_unique_meet := plane_unique_meet
    plane_quadrangle := plane_quadrangle
    plane_exists := ⟨π₀⟩
    unique_plane := unique_plane
    outside_point := outside_point hV
    planes_intersect := planes_intersect hV
    line_meets_plane := line_meets_plane hV }

end VectorSpace

section RightCoordinates

private theorem right_finrank (D : Type*) [DivisionRing D] (n : ℕ) :
    finrank Dᵐᵒᵖ (Fin n → D) = n := by
  let e : Dᵐᵒᵖ ≃ₗ[Dᵐᵒᵖ] D :=
    { toEquiv := MulOpposite.opEquiv.symm
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← (LinearEquiv.piCongrRight (fun _ : Fin n => e)).finrank_eq, Module.finrank_pi,
    Fintype.card_fin]

/-- Inserting a zero first coordinate identifies the right three-space with
the kernel of the first coordinate projection of the right four-space. -/
private def zeroHeadEquiv (D : Type*) [DivisionRing D] :
    (Fin 3 → D) ≃ₗ[Dᵐᵒᵖ]
      (LinearMap.proj (R := Dᵐᵒᵖ) (φ := fun _ : Fin 4 => D) 0).ker where
  toFun x := ⟨Fin.cons 0 x, by simp⟩
  invFun x := Fin.tail x.val
  left_inv x := Fin.tail_cons _ _
  right_inv x := by
    apply Subtype.ext
    have hx : x.val 0 = 0 := x.property
    change Fin.cons 0 (Fin.tail x.val) = x.val
    rw [← hx, Fin.cons_self_tail]
  map_add' x y := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Pi.add_apply]
  map_smul' c x := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Pi.smul_apply]

theorem right_embeds : CoordinateSpaceSpec.rightEmbeds := by
  intro D _ P hP
  let e := zeroHeadEquiv D
  let π : (incidence Dᵐᵒᵖ (Fin 4 → D)).Plane :=
    ⟨_, e.finrank_eq.symm.trans (right_finrank D 3)⟩
  have := Module.finite_of_finrank_eq_succ (right_finrank D 4)
  let S := space (right_finrank D 4) π
  let f : IncidenceIso P.toIncidenceStructure (CoordinatePlane.incidence Dᵐᵒᵖ π.val) :=
    hP.symm ▸ CoordinatePlane.mapIso e
  let g := planeIso π
  let iso : IncidenceIso P.toIncidenceStructure (S.planeIncidence π) :=
    ⟨f.pointEquiv.trans g.pointEquiv, f.lineEquiv.trans g.lineEquiv,
      fun p l => (g.incident_iff (f.pointEquiv p) (f.lineEquiv l)).trans (f.incident_iff p l)⟩
  exact ⟨S, ⟨π, iso⟩, rfl, rfl⟩

end RightCoordinates

end JointGeometry.CoordinateSpace
