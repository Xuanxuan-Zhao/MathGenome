import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_9
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Subdivision

noncomputable section
namespace IndexGeometry.TOP08
open CategoryTheory Geometry StructureSetSpec
open scoped ContDiff

abbrev SimpleMarking : MarkingType := Marking
abbrev SameStructure : RelationType := @related
abbrev SimpleStructureSet : ClassesType := classes
abbrev structureClass : ProjectType := @project
abbrev identityClass : PointType := point

private theorem pushComp {n : ℕ} (A B D : Oriented n)
    (f : C(A.space,B.space)) (g : C(B.space,D.space)) :
    (H n).map (TopCat.ofHom (g.comp f)) A.fundamental =
      (H n).map (TopCat.ofHom g) ((H n).map (TopCat.ofHom f) A.fundamental) := by
  change (H n).map (TopCat.ofHom f ≫ TopCat.ofHom g) A.fundamental = _
  rw [(H n).map_comp]
  rfl

private theorem relatedEquivalence (X : Target) : Equivalence (related (X := X)) := by
  constructor
  · intro a
    exact ⟨Diffeomorph.refl _ _ _,
      idPositive a.source, ContinuousMap.Homotopic.refl a.f⟩
  · rintro a b ⟨u, hu, h⟩
    refine ⟨u.symm, ?_, ?_⟩
    · unfold positive at *
      have he : (underlying u.symm).comp (underlying u) = ContinuousMap.id _ :=
        ContinuousMap.ext fun x => u.symm_apply_apply x
      rw [← hu, ← pushComp a.source b.source a.source, he]
      exact idPositive a.source
    · have h' := h.symm.comp (ContinuousMap.Homotopic.refl (underlying u.symm))
      have he : (b.f.comp (underlying u)).comp (underlying u.symm) = b.f :=
        ContinuousMap.ext fun x => congrArg b.f (u.apply_symm_apply x)
      rwa [he] at h'
  · rintro a b c ⟨u, hu, h⟩ ⟨v, hv, k⟩
    refine ⟨u.trans v, ?_, (k.comp (ContinuousMap.Homotopic.refl (underlying u))).trans h⟩
    unfold positive at hu
    change (H X.n).map (TopCat.ofHom ((underlying v).comp (underlying u)))
      a.source.fundamental = c.source.fundamental
    rw [pushComp a.source b.source c.source, hu]
    exact hv

theorem structureClass_eq_iff : equality := by
  intro X a b
  let s : Setoid (Marking X) := ⟨related, relatedEquivalence X⟩
  exact ⟨fun h => Quotient.exact (s := s) (a := a) (b := b) h, Quot.sound⟩

theorem identitySimple : hasIdentity := by
  intro X
  let M := X.manifold.space
  let : CompactSpace M := X.manifold.closed.1
  have he : Subdivision.Ends M ∅ := ⟨Set.empty_subset _, isClopen_empty⟩
  obtain ⟨P⟩ := Subdivision.existence M ∅ he
  exact ⟨P, P, (Subdivision.independence he P P).1⟩

/-- The distinguished class [X, id], with simplicity supplied by triangulation independence. -/
def structureBasepoint (X : Target) : SimpleStructureSet X :=
  identityClass X (identitySimple X)

end IndexGeometry.TOP08
