import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Abelian
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_A02_Scalars

namespace JointGeometry

open scoped IsMulCommutative

universe u v

set_option linter.checkUnivs false in
abbrev directionEndomorphismRing : ScalarSpec.endomorphismRingType.{u, v} :=
  ScalarSpec.endomorphismRingValue

namespace ScalarSpec

open private incident_join from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Onto
open private eq_of_parallel_of_incident from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Regular

namespace RegularDirections

variable {A : AffinePlane.{u, v}} {T : Subgroup (Equiv.Perm A.Point)}
  {Td : A.Direction → Subgroup T}
  (h : RegularDirections A T Td)

include h

private theorem eval_bijective (O : A.Point) :
    Function.Bijective (fun t : Additive T => t.toMul • O) := by
  constructor
  · intro t s he
    obtain ⟨r, _, hr⟩ := h.regular O (t.toMul • O)
    exact (hr t.toMul rfl).trans (hr s.toMul he.symm).symm
  · intro X
    obtain ⟨t, ht, _⟩ := h.regular O X
    exact ⟨Additive.ofMul t, ht⟩

private theorem mem_direction_of_moves {t : Additive T} {X Y : A.Point}
    (hXY : X ≠ Y) (ht : t.toMul • X = Y) :
    t ∈ (Td (A.direction (A.join hXY))).toAddSubgroup := by
  have htrans := (h.translation t.toMul.val).1 t.toMul.property
  change t.toMul.val X = Y at ht
  subst Y
  exact (h.directional (A.join hXY) t.toMul).2
    ⟨htrans, fun Z hZ =>
      AffinePlane.IsTranslation.displacements_parallel A _ htrans Z X hZ hXY⟩

private theorem parallel_of_mem_direction {l : A.Line} {t : Additive T} {X Y : A.Point}
    (hXY : X ≠ Y) (ht : t.toMul • X = Y)
    (hmem : t ∈ (Td (A.direction l)).toAddSubgroup) :
    A.toIncidenceStructure.Parallel (A.join hXY) l := by
  change t.toMul.val X = Y at ht
  subst Y
  exact ((h.directional l t.toMul).1 hmem).2 X hXY

private theorem nonzero_has_direction {t : Additive T} (ht : t ≠ 0) (O : A.Point) :
    ∃ d, t ∈ (Td d).toAddSubgroup := by
  have hne : O ≠ t.toMul • O :=
    fun he => ht ((h.eval_bijective O).1 he.symm)
  exact ⟨A.direction (A.join hne), h.mem_direction_of_moves hne rfl⟩

private theorem exists_outside_direction (d : A.Direction) :
    ∃ t : Additive T, t ∉ (Td d).toAddSubgroup := by
  induction d using Quot.inductionOn with
  | _ l =>
    change ∃ t : Additive T, t ∉ (Td (A.direction l)).toAddSubgroup
    obtain ⟨X, _, _, hX, _⟩ := A.exists_two_points_on_line l
    obtain ⟨Y, hY⟩ : ∃ Y : A.Point, ¬ A.Incident Y l := by
      by_contra! hall
      obtain ⟨a, b, c, _, _, _, htriangle⟩ := A.exists_triangle
      exact htriangle ⟨l, hall a, hall b, hall c⟩
    obtain ⟨t, ht, _⟩ := h.regular X Y
    have hXY : X ≠ Y := fun he => hY (he ▸ hX)
    change t.val X = Y at ht
    refine ⟨Additive.ofMul t, fun hmem => hY ?_⟩
    have hdir := (h.directional l t).1 hmem
    have hm : X ≠ t.val X := fun he => hXY (he.trans ht)
    have hj := incident_join A hm
    have heq := eq_of_parallel_of_incident A (hdir.2 X hm) hj.1 hX
    exact ht ▸ heq ▸ hj.2

private theorem eq_zero_of_distinct_directions {d e : A.Direction} {t : Additive T}
    (hne : d ≠ e) (hd : t ∈ (Td d).toAddSubgroup) (he : t ∈ (Td e).toAddSubgroup) :
    t = 0 := by
  have hsep : ∀ {x : T}, x ∈ Td d → x ∈ Td e → x = 1 :=
    Subgroup.disjoint_def.mp (h.disjoint d e hne)
  exact hsep (show t.toMul ∈ Td d from hd) (show t.toMul ∈ Td e from he)

variable [IsMulCommutative T]

private theorem scalar_injective (O : A.Point) {k : scalars Td} (hk : k ≠ 0) :
    Function.Injective k.val := by
  have kernel : ∀ t : Additive T, k.val t = 0 → t = 0 := by
    intro t hkt
    by_contra ht
    obtain ⟨d, hd⟩ := h.nonzero_has_direction ht O
    have kills_outside (u : Additive T) (hu : u ∉ (Td d).toAddSubgroup) : k.val u = 0 := by
      have hu0 : u ≠ 0 := fun he => hu (he.symm ▸ (Td d).toAddSubgroup.zero_mem)
      obtain ⟨e, he⟩ := h.nonzero_has_direction hu0 O
      have hde : d ≠ e := fun hde => hu (hde.symm ▸ he)
      have hsum : t + u ∉ (Td e).toAddSubgroup := by
        intro htu
        have hte : t ∈ (Td e).toAddSubgroup := by
          simpa only [add_sub_cancel_right] using (Td e).toAddSubgroup.sub_mem htu he
        exact ht (h.eq_zero_of_distinct_directions hde hd hte)
      have hsum0 : t + u ≠ 0 := fun heq => hsum (heq.symm ▸ (Td e).toAddSubgroup.zero_mem)
      obtain ⟨f, hf⟩ := h.nonzero_has_direction hsum0 O
      have hef : e ≠ f := fun hef => hsum (hef.symm ▸ hf)
      have hkf := k.property f (t + u) hf
      rw [map_add, hkt, zero_add] at hkf
      exact h.eq_zero_of_distinct_directions hef (k.property e u he) hkf
    obtain ⟨u, hu⟩ := h.exists_outside_direction d
    have hall (z : Additive T) : k.val z = 0 := by
      by_cases hz : z ∈ (Td d).toAddSubgroup
      · have hzu : z + u ∉ (Td d).toAddSubgroup := by
          intro hmem
          apply hu
          simpa only [add_sub_cancel_left] using (Td d).toAddSubgroup.sub_mem hmem hz
        simpa only [map_add, kills_outside u hu, add_zero] using kills_outside (z + u) hzu
      · exact kills_outside z hz
    apply hk
    apply Subtype.ext
    exact AddMonoidHom.ext hall
  intro x y hxy
  apply sub_eq_zero.mp
  exact kernel (x - y) (by rw [map_sub, hxy, sub_self])

end RegularDirections

variable {A : AffinePlane.{u, v}} {T : Subgroup (Equiv.Perm A.Point)}
  {Td : A.Direction → Subgroup T} [IsMulCommutative T]

omit [IsMulCommutative T] in
private theorem difference_moves (x y : Additive T) (O : A.Point) :
    (y - x).toMul • (x.toMul • O) = y.toMul • O := by
  change (y.toMul / x.toMul) • (x.toMul • O) = y.toMul • O
  rw [div_eq_mul_inv, mul_smul, inv_smul_smul]

/-- Evaluation of a nonzero scalar at an origin, in translation coordinates. -/
theorem nonzero_scalar_point_map : scalarPointMap.{u, v} := by
  intro A T _ Td h O k hk
  let ev := Equiv.ofBijective (fun t : Additive T => t.toMul • O) (h.eval_bijective O)
  let f := fun X : A.Point => ev (k.val (ev.symm X))
  have hf : Function.Injective f :=
    ev.injective.comp ((h.scalar_injective O hk).comp ev.symm.injective)
  have hdir : A.PreservesJoinDirections f hf := by
    intro X Y hXY
    let x := ev.symm X
    let y := ev.symm Y
    have hX : x.toMul • O = X := ev.apply_symm_apply X
    have hY : y.toMul • O = Y := ev.apply_symm_apply Y
    have hmove : (y - x).toMul • X = Y := by
      rw [← hX, ← hY]
      exact difference_moves x y O
    have hmem := k.property _ _ (h.mem_direction_of_moves hXY hmove)
    rw [map_sub] at hmem
    have hout : (k.val y - k.val x).toMul • f X = f Y :=
      difference_moves (k.val x) (k.val y) O
    exact A.parallel_equivalence.symm (h.parallel_of_mem_direction (hf.ne hXY) hout hmem)
  refine ⟨f, hf, ?_, hdir, A.surjective_of_preservesJoinDirections f hf hdir⟩
  intro t
  change ev (k.val (ev.symm (ev (Additive.ofMul t)))) = _
  rw [ev.symm_apply_apply]
  rfl

/-- The inverse of a nonzero scalar preserves the same direction subgroups. -/
theorem nonzero_scalar_inverse : scalarInverse.{u, v} := by
  intro A T _ Td h k hk
  obtain ⟨O, _, _, _⟩ := A.exists_triangle
  obtain ⟨f, _, hf, _, honto⟩ := nonzero_scalar_point_map A T Td h O k hk
  have hinj := h.scalar_injective O hk
  have hbij : Function.Bijective k.val := ⟨hinj, fun t => by
    obtain ⟨X, hX⟩ := honto (t.toMul • O)
    obtain ⟨u, hu⟩ := (h.eval_bijective O).2 X
    refine ⟨u, (h.eval_bijective O).1 ?_⟩
    exact (hf u.toMul).symm.trans ((congrArg f hu).trans hX)⟩
  let e := AddEquiv.ofBijective k.val hbij
  have hpres (d : A.Direction) (x : Additive T) (hx : k.val x ∈ (Td d).toAddSubgroup) :
      x ∈ (Td d).toAddSubgroup := by
    by_cases hx0 : x = 0
    · exact hx0.symm ▸ (Td d).toAddSubgroup.zero_mem
    obtain ⟨d', hd'⟩ := h.nonzero_has_direction hx0 O
    by_cases heq : d' = d
    · exact heq ▸ hd'
    have hk0 := h.eq_zero_of_distinct_directions heq (k.property _ _ hd') hx
    exact (hx0 (hinj (hk0.trans (map_zero k.val).symm))).elim
  let μ : scalars Td := ⟨e.symm.toAddMonoidHom, fun d y hy =>
    hpres d (e.symm y) ((e.apply_symm_apply y).symm ▸ hy)⟩
  refine ⟨hbij, μ, ?_, ?_⟩
  · apply Subtype.ext
    exact AddMonoidHom.ext e.apply_symm_apply
  · apply Subtype.ext
    exact AddMonoidHom.ext e.symm_apply_apply

/-- The scalar division ring with the operations inherited from the endomorphism ring. -/
noncomputable abbrev divisionRing (h : RegularDirections A T Td) : DivisionRing (scalars Td) := by
  classical
  letI : Nontrivial (scalars Td) := by
    obtain ⟨a, b, _, hab, _, _, _⟩ := A.exists_triangle
    obtain ⟨t, ht, _⟩ := h.regular a b
    refine ⟨⟨1, 0, fun he => ?_⟩⟩
    have hzero : t = 1 := congrArg (fun k : scalars Td => (k.val (Additive.ofMul t)).toMul) he
    exact hab ((one_smul T a).symm.trans (hzero ▸ ht))
  apply DivisionRing.ofIsUnitOrEqZero
  intro k
  by_cases hk : k = 0
  · exact Or.inr hk
  obtain ⟨_, μ, hkm, hmk⟩ := nonzero_scalar_inverse A T Td h k hk
  exact Or.inl ⟨⟨k, μ, hkm, hmk⟩, rfl⟩

theorem exists_scalarDivisionRing : scalarDivisionRing.{u, v} := by
  intro A T _ Td h
  exact ⟨divisionRing h, rfl⟩

end ScalarSpec

namespace AffinePlane

/-- The canonical regular translation group and its direction classes. -/
theorem regularDirections (A : AffinePlane.{u, v})
    (h : ∀ (X Y : A.Point), X ≠ Y →
      ∃ t : Equiv.Perm A.Point, A.IsDilation t ∧ (∀ Z : A.Point, Z ≠ t Z) ∧ t X = Y) :
    ScalarSpec.RegularDirections A A.translationGroup A.directionTranslationGroup :=
  ⟨A.mem_translationGroup, A.existsUnique_translation_smul h, A.mem_directionTranslationGroup,
    A.disjoint_directionTranslationGroups⟩

/-- Scalars of an affine plane whose translations act transitively. -/
abbrev TranslationScalars (A : AffinePlane.{u, v}) [IsMulCommutative A.translationGroup] :=
  ScalarSpec.scalars A.directionTranslationGroup

/-- The scalar division ring for the canonical translation group. -/
noncomputable abbrev translationScalarDivisionRing (A : AffinePlane.{u, v})
    (h : ∀ (X Y : A.Point), X ≠ Y →
      ∃ t : Equiv.Perm A.Point, A.IsDilation t ∧ (∀ Z : A.Point, Z ≠ t Z) ∧ t X = Y) :
    letI := A.translationGroup_isMulCommutative h
    DivisionRing A.TranslationScalars :=
  letI := A.translationGroup_isMulCommutative h
  ScalarSpec.divisionRing (A.regularDirections h)

end AffinePlane

end JointGeometry
