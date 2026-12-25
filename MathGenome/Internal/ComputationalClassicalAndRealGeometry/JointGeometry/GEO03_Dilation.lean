import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Incidence
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Dilation

namespace JointGeometry

universe u v

namespace ProjectivePlane

variable (P : ProjectivePlane.{u, v})

/-- The lines other than the deleted line that pass through the pencil center. -/
def PencilLine (H : P.Line) (J : P.Point) : Type v :=
  {l : (P.deleteLine H).Line // P.Incident J l.val}

/-- Ordinary membership on a pencil line, with the center omitted. -/
def pencilPoint (H : P.Line) (J : P.Point) (l : P.PencilLine H J)
    (X : (P.deleteLine H).Point) : Prop :=
  P.Incident X.val l.val.val ∧ X.val ≠ J

/-- At an ideal center the pencil is the entire parallel class of each of its lines. -/
theorem mem_idealPencil_iff_parallel (H : P.Line) (J : P.Point)
    (hJ : P.Incident J H) (l : P.PencilLine H J) (m : (P.deleteLine H).Line) :
    P.Incident J m.val ↔ (P.deleteLine H).Parallel m l.val := by
  classical
  by_cases hml : m = l.val
  · subst m
    exact ⟨fun _ => Or.inl rfl, fun _ => l.property⟩
  have hml' : m.val ≠ l.val.val := fun h => hml (Subtype.ext h)
  constructor
  · intro hJm
    refine Or.inr ?_
    rintro ⟨X, hXm, hXl⟩
    have hXeq := (P.meet_eq_iff hml' X.val).2 ⟨hXm, hXl⟩
    have hJeq := (P.meet_eq_iff hml' J).2 ⟨hJm, l.property⟩
    exact X.property ((hXeq.trans hJeq.symm).symm ▸ hJ)
  · intro h
    rcases h with heq | hdisjoint
    · exact (hml heq).elim
    let X := P.meet hml'
    have hX := (P.meet_eq_iff hml' X).1 rfl
    have hXH : P.Incident X H := by
      by_contra h_off
      exact hdisjoint ⟨⟨X, h_off⟩, hX⟩
    have hXeq := (P.meet_eq_iff l.val.property X).2 ⟨hX.2, hXH⟩
    have hJeq := (P.meet_eq_iff l.val.property J).2 ⟨l.property, hJ⟩
    exact (hXeq.trans hJeq.symm) ▸ hX.1

/-- The pencil partitions the ordinary points other than the center. -/
theorem existsUnique_pencilLine (H : P.Line) (J : P.Point) (X : (P.deleteLine H).Point)
    (hXJ : X.val ≠ J) : ∃! l : P.PencilLine H J, P.pencilPoint H J l X := by
  have hj := P.toIncidenceStructure.join_eq_iff P.unique_join hXJ
  have hjInc := (hj (P.join hXJ)).1 rfl
  have hLine : P.join hXJ ≠ H := by
    intro hEq
    apply X.property
    exact (congrArg (fun l : P.Line => P.Incident X.val l) hEq).mp hjInc.1
  refine ⟨⟨⟨P.join hXJ, hLine⟩, hjInc.2⟩, ⟨hjInc.1, hXJ⟩, ?_⟩
  intro l h
  exact Subtype.ext (Subtype.ext ((hj l.val.val).2 ⟨h.1, l.property⟩))

end ProjectivePlane

namespace AffinePlane

variable (A : AffinePlane.{u, v})

/-- An injective point map preserves the direction of every join of distinct points. -/
def PreservesJoinDirections (f : A.Point → A.Point) (hf : Function.Injective f) : Prop :=
  ∀ ⦃X Y : A.Point⦄ (h : X ≠ Y),
    A.toIncidenceStructure.Parallel (A.join h) (A.join (fun he => h (hf he)))

/-- A dilation is a direction-preserving bijection of the affine points. -/
def IsDilation (f : A.Point ≃ A.Point) : Prop :=
  A.PreservesJoinDirections f f.injective

/-- A translation is the identity or a dilation with no fixed points. -/
def IsTranslation (t : A.Point ≃ A.Point) : Prop :=
  A.IsDilation t ∧ (t = Equiv.refl A.Point ∨ ∀ X : A.Point, X ≠ t X)

/-- Direction is specified by a representative line. The condition applies to
every nontrivial displacement, so the identity belongs to each direction. -/
def IsTranslationOfDirection (d : A.Line) (t : A.Point ≃ A.Point) : Prop :=
  A.IsTranslation t ∧
    ∀ (X : A.Point) (h : X ≠ t X), A.toIncidenceStructure.Parallel (A.join h) d

private theorem parallel_symm {l m : A.Line} (h : A.toIncidenceStructure.Parallel l m) :
    A.toIncidenceStructure.Parallel m l := by
  rcases h with heq | hdisjoint
  · exact Or.inl heq.symm
  · exact Or.inr (fun ⟨X, hXm, hXl⟩ => hdisjoint ⟨X, hXl, hXm⟩)

theorem IsDilation.symm {f : A.Point ≃ A.Point} (hf : A.IsDilation f) :
    A.IsDilation f.symm := by
  intro X Y h
  obtain ⟨x, rfl⟩ := f.surjective X
  obtain ⟨y, rfl⟩ := f.surjective Y
  have hxy : x ≠ y := fun he => h (congrArg f he)
  have hpar := A.parallel_symm (hf hxy)
  simpa only [Equiv.symm_apply_apply] using hpar

private theorem eq_of_incident_parallel {X : A.Point} {l m : A.Line}
    (hXl : A.Incident X l) (hXm : A.Incident X m)
    (h : A.toIncidenceStructure.Parallel l m) : l = m := by
  rcases h with heq | hdisjoint
  · exact heq
  · exact (hdisjoint ⟨X, hXl, hXm⟩).elim

private theorem existsUnique_parallel_through (l : A.Line) (X : A.Point) :
    ∃! m : A.Line, A.Incident X m ∧ A.toIncidenceStructure.Parallel m l := by
  classical
  by_cases hX : A.Incident X l
  · exact ⟨l, ⟨hX, Or.inl rfl⟩, fun _ h => A.eq_of_incident_parallel h.1 hX h.2⟩
  · exact A.unique_parallel l X hX

theorem IsDilation.maps_line {f : A.Point ≃ A.Point} (hf : A.IsDilation f) (l : A.Line) :
    ∃ m : A.Line, A.toIncidenceStructure.Parallel l m ∧
      ∀ X : A.Point, A.Incident (f X) m ↔ A.Incident X l := by
  classical
  by_cases h : ∃ O : A.Point, A.Incident O l
  · obtain ⟨O, hOl⟩ := h
    obtain ⟨m, ⟨hOm, hml⟩, hm⟩ := A.existsUnique_parallel_through l (f O)
    obtain ⟨n, _, hn⟩ := A.existsUnique_parallel_through m O
    have hnl := hn l ⟨hOl, A.parallel_symm hml⟩
    refine ⟨m, A.parallel_symm hml, fun X => ?_⟩
    by_cases hOX : O = X
    · subst X
      exact iff_of_true hOm hOl
    let hfOX : f O ≠ f X := fun he => hOX (f.injective he)
    have joinChar := A.toIncidenceStructure.join_eq_iff A.unique_join hOX
    have mapJoinChar := A.toIncidenceStructure.join_eq_iff A.unique_join hfOX
    have hjoin := (joinChar (A.join hOX)).1 rfl
    have hmapJoin := (mapJoinChar (A.join hfOX)).1 rfl
    have hpar := hf hOX
    constructor
    · intro hXm
      have heq : m = A.join hfOX := (mapJoinChar m).2 ⟨hOm, hXm⟩
      have hjm : A.toIncidenceStructure.Parallel (A.join hOX) m := heq.symm ▸ hpar
      exact (joinChar l).1 (hnl.trans (hn (A.join hOX) ⟨hjoin.1, hjm⟩).symm) |>.2
    · intro hXl
      have heq : l = A.join hOX := (joinChar l).2 ⟨hOl, hXl⟩
      have hjl : A.toIncidenceStructure.Parallel (A.join hfOX) l :=
        heq.symm ▸ A.parallel_symm hpar
      exact (mapJoinChar m).1 (hm (A.join hfOX) ⟨hmapJoin.1, hjl⟩).symm |>.2
  · exact ⟨l, Or.inl rfl, fun X =>
      iff_of_false (fun hX => h ⟨f X, hX⟩) (fun hX => h ⟨X, hX⟩)⟩

theorem isTranslationOfDirection_refl (d : A.Line) :
    A.IsTranslationOfDirection d (Equiv.refl A.Point) := by
  refine ⟨⟨fun _ _ _ => Or.inl rfl, Or.inl rfl⟩, ?_⟩
  exact fun _ h => (h rfl).elim

end AffinePlane
end JointGeometry
