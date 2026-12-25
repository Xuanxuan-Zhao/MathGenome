import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_03_Forward
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_03

namespace JointGeometry.Desargues

private theorem join_eq_iff {P : ProjectivePlane} {a b : P.Point} (h : a ≠ b) (L : P.Line) :
    L = P.join h ↔ P.Incident a L ∧ P.Incident b L :=
  P.toIncidenceStructure.join_eq_iff P.unique_join h L

private theorem onJoin {P : ProjectivePlane} {a b : P.Point} (h : a ≠ b) :
    P.Incident a (P.join h) ∧ P.Incident b (P.join h) :=
  (join_eq_iff h _).mp rfl

section Reversal

universe p l q m

variable {P : ProjectivePlane.{p, l}} {Q : ProjectivePlane.{q, m}}
  {f : P.Line → Q.Point} {g : P.Point → Q.Line}
  (incident : ∀ p L, Q.Incident (f L) (g p) ↔ P.Incident p L)

include incident

private theorem dualJoin {L M : P.Line} {p : P.Point}
    (h : f L ≠ f M) (hpL : P.Incident p L) (hpM : P.Incident p M) :
    g p = Q.join h :=
  (join_eq_iff h _).mpr ⟨(incident p L).mpr hpL, (incident p M).mpr hpM⟩

private theorem dualTriangle (hf : Function.Injective f) (hg : Function.Surjective g)
    {a b c : P.Point} (h : P.toIncidenceStructure.Triangle a b c) :
    Q.toIncidenceStructure.Triangle (f (P.join h.2.2.1)) (f (P.join h.2.1))
      (f (P.join h.1)) := by
  have hab := onJoin h.1
  have hac := onJoin h.2.1
  have hbc := onJoin h.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he
    have e := hf he
    exact h.2.2.2 ⟨P.join h.2.1, hac.1, e ▸ hbc.1, hac.2⟩
  · intro he
    have e := hf he
    exact h.2.2.2 ⟨P.join h.1, hab.1, hab.2, e ▸ hbc.2⟩
  · intro he
    have e := hf he
    exact h.2.2.2 ⟨P.join h.1, hab.1, hab.2, e ▸ hac.2⟩
  · rintro ⟨L, hbc', hac', hab'⟩
    obtain ⟨p, rfl⟩ := hg L
    have hpbc := (incident p _).mp hbc'
    have hpac := (incident p _).mp hac'
    have hpab := (incident p _).mp hab'
    have hne : P.join h.2.1 ≠ P.join h.1 := fun he =>
      h.2.2.2 ⟨P.join h.1, hab.1, hab.2, he ▸ hac.2⟩
    have hpa : p = a :=
      ((P.meet_eq_iff hne p).mpr ⟨hpac, hpab⟩).trans
        ((P.meet_eq_iff hne a).mpr ⟨hac.1, hab.1⟩).symm
    exact h.2.2.2 ⟨P.join h.2.2.1, hpa ▸ hpbc, hbc.1, hbc.2⟩

private theorem converse_of_reversal (hf : Function.Injective f) (hgi : Function.Injective g)
    (hgs : Function.Surjective g) (hQ : Q.Desarguesian)
    (C : DesarguesConfiguration P) (hC : ConfigurationSpec.converseHypothesesValue C) :
    ∃ o : P.Point, C.PerspectiveFrom o := by
  -- The forward theorem in the dual allows its center to be a vertex.
  obtain ⟨_, _, _, axis, h12, h13, h23, _⟩ := hC
  have hA := dualTriangle incident hf hgs C.triangleA
  have hB := dualTriangle incident hf hgs C.triangleB
  have joinA12 := dualJoin incident hA.1 (onJoin C.triangleA.2.2.1).2
    (onJoin C.triangleA.2.1).2
  have joinA13 := dualJoin incident hA.2.1 (onJoin C.triangleA.2.2.1).1
    (onJoin C.triangleA.1).2
  have joinA23 := dualJoin incident hA.2.2.1 (onJoin C.triangleA.2.1).1
    (onJoin C.triangleA.1).1
  have joinB12 := dualJoin incident hB.1 (onJoin C.triangleB.2.2.1).2
    (onJoin C.triangleB.2.1).2
  have joinB13 := dualJoin incident hB.2.1 (onJoin C.triangleB.2.2.1).1
    (onJoin C.triangleB.1).2
  have joinB23 := dualJoin incident hB.2.2.1 (onJoin C.triangleB.2.1).1
    (onJoin C.triangleB.1).1
  -- Label each dual vertex by the primal vertex opposite its side.
  let T : DesarguesConfiguration Q :=
    { a₁ := f (P.join C.triangleA.2.2.1)
      a₂ := f (P.join C.triangleA.2.1)
      a₃ := f (P.join C.triangleA.1)
      b₁ := f (P.join C.triangleB.2.2.1)
      b₂ := f (P.join C.triangleB.2.1)
      b₃ := f (P.join C.triangleB.1)
      triangleA := hA
      triangleB := hB
      distinct₁ := fun e => C.sides23_ne (hf e)
      distinct₂ := fun e => C.sides13_ne (hf e)
      distinct₃ := fun e => C.sides12_ne (hf e)
      sides12_ne := fun e => C.distinct₃ (hgi (joinA12.trans (e.trans joinB12.symm)))
      sides13_ne := fun e => C.distinct₂ (hgi (joinA13.trans (e.trans joinB13.symm)))
      sides23_ne := fun e => C.distinct₁ (hgi (joinA23.trans (e.trans joinB23.symm))) }
  have dualPerspective {L M : P.Line} (hne : L ≠ M) (hd : f L ≠ f M)
      (hAxis : P.Incident (P.meet hne) axis) : Q.Incident (f axis) (Q.join hd) := by
    have hm := (P.meet_eq_iff hne (P.meet hne)).mp rfl
    rw [← dualJoin incident hd hm.1 hm.2]
    exact (incident _ _).mpr hAxis
  obtain ⟨L, hm12, hm13, hm23⟩ := hQ T
    ⟨f axis, dualPerspective C.sides23_ne T.distinct₁ h23,
      dualPerspective C.sides13_ne T.distinct₂ h13,
      dualPerspective C.sides12_ne T.distinct₃ h12⟩
  obtain ⟨o, rfl⟩ := hgs L
  have dualMeet {a b : P.Point} (hab : a ≠ b) {L M : Q.Line}
      (hne : L ≠ M) (hL : g a = L) (hM : g b = M) :
      f (P.join hab) = Q.meet hne := by
    have hp := onJoin hab
    refine (Q.meet_eq_iff hne _).mpr ?_
    rw [← hL, ← hM]
    exact ⟨(incident _ _).mpr hp.1, (incident _ _).mpr hp.2⟩
  change Q.Incident (Q.meet T.sides12_ne) (g o) at hm12
  change Q.Incident (Q.meet T.sides13_ne) (g o) at hm13
  change Q.Incident (Q.meet T.sides23_ne) (g o) at hm23
  rw [← dualMeet C.distinct₃ T.sides12_ne joinA12 joinB12] at hm12
  rw [← dualMeet C.distinct₂ T.sides13_ne joinA13 joinB13] at hm13
  rw [← dualMeet C.distinct₁ T.sides23_ne joinA23 joinB23] at hm23
  exact ⟨o, (incident _ _).mp hm23, (incident _ _).mp hm13, (incident _ _).mp hm12⟩

end Reversal

/-- The converse of Desargues for every projective plane coordinatized over a division ring. -/
theorem converse : DesarguesSpec.converse := by
  classical
  intro D V _ _ _ hV P e
  let := Module.finite_of_finrank_eq_succ hV
  let W := ProjectiveDual.RightDual D V
  have hW : Module.finrank D W = 3 := ProjectiveDual.finrank_dual.trans hV
  let Q := CoordinatePlane.plane hW
  let coord := CoordinatePlaneSpec.incidence Dᵐᵒᵖ V
  let f₀ (L : coord.Line) : Q.Point :=
    ((ProjectiveDuality.plane_line_point hV).1 L.val L.property).exists.choose
  have hf₀ (L : coord.Line) : (f₀ L).submodule = ProjectiveDual.annihilator L.val :=
    ((ProjectiveDuality.plane_line_point hV).1 L.val L.property).exists.choose_spec
  let g₀ (p : coord.Point) : Q.Line :=
    ⟨ProjectiveDual.annihilator p.submodule, (ProjectiveDuality.plane_point_line hV).1 p⟩
  have hAnn := ProjectiveDuality.annihilator_bijective (D := D) (V := V)
  have hfi : Function.Injective f₀ := by
    intro L M h
    apply Subtype.ext
    exact hAnn.injective ((hf₀ L).symm.trans ((congrArg Projectivization.submodule h).trans (hf₀ M)))
  have hgi : Function.Injective g₀ := by
    intro p q h
    exact Projectivization.submodule_injective (hAnn.injective (congrArg Subtype.val h))
  have hgs : Function.Surjective g₀ := by
    intro L
    obtain ⟨p, hp, _⟩ := (ProjectiveDuality.plane_point_line hV).2 L.val L.property
    exact ⟨p, Subtype.ext hp⟩
  refine converse_of_reversal
    (f := f₀ ∘ e.lineEquiv) (g := g₀ ∘ e.pointEquiv) ?_
    (hfi.comp e.lineEquiv.injective) (hgi.comp e.pointEquiv.injective)
    (hgs.comp e.pointEquiv.surjective) (CoordinatePlane.desarguesian hW)
  intro p L
  exact (ProjectiveDuality.incidence_dual (e.pointEquiv p) (f₀ (e.lineEquiv L))
    (e.lineEquiv L).val (hf₀ (e.lineEquiv L))).symm.trans (e.incident_iff p L)

/-- In projective three-space, corresponding side intersections lie on the planes' common line. -/
theorem spatial : DesarguesSpec.spatial := by
  intro D V _ _ _ hV A B hA hB hne a b _ _ hpoints _ _
  let := Module.finite_of_finrank_eq_succ hV
  change Module.finrank Dᵐᵒᵖ A = 3 at hA
  change Module.finrank Dᵐᵒᵖ B = 3 at hB
  have hlt : A < A ⊔ B := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro he
    have hBA : B ≤ A := he ▸ le_sup_right
    exact hne (Submodule.eq_of_le_of_finrank_eq hBA (hB.trans hA.symm)).symm
  have hlow := Submodule.finrank_lt_finrank_of_lt hlt
  have hhigh := Submodule.finrank_le (A ⊔ B)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq A B
  constructor
  · change Module.finrank Dᵐᵒᵖ ↥(A ⊓ B) = 2
    omega
  · intro i j _ x hxA hxB
    exact le_inf (hxA.trans (sup_le (hpoints i).1 (hpoints j).1))
      (hxB.trans (sup_le (hpoints i).2 (hpoints j).2))

end JointGeometry.Desargues
