import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.MinimumDividingArcConsistency
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances.Walks
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.MultipleRestrictions

namespace TopicsUA.CSP.TableInstance

open UniversalAlgebra
open Strong (relationProjection relation_multiple_steps)
open Strong.SurjectivePreimagesSpec (relationRestriction)

private theorem arcConsistentCap_iff {X : Type*} {D : X → Type*} {I : TableInstance D}
    (U : ∀ x, Set (D x)) :
    I.ArcConsistentCap U ↔ ∀ k : I.Index, ((I.table k).cap U).Subdirect := by
  have table_cap (k : (I.cap U).Index) :
      (I.cap U).table k = (I.table ⟨k.val, by simpa [capSpec] using k.isLt⟩).cap U := by
    simp [table, capSpec, List.get_eq_getElem]
  constructor
  · intro h k
    let l : (I.cap U).Index := ⟨k.val, by simpa only [capSpec, List.length_map] using k.isLt⟩
    have hl := h l
    rw [table_cap l] at hl
    exact hl
  · intro h k
    rw [table_cap k]
    exact h _

/-- Minimal caps of one multiple dividing type preserve arc consistency
provided every table still has a row. -/
theorem minimumDividingArcConsistency :
    MinimumDividingArcConsistencySpec.minimumDividingArcConsistency := by
  classical
  intro X D n I
  let _ := I.finiteDomain
  intro A U V t hCompatible hAmbient hStrong hArcU hFree hMinimal
  by_cases hEmpty : ∃ k : I.toTableInstance.Index, ((I.table k).cap V).rows = ∅
  · exact Or.inl hEmpty
  right
  apply (arcConsistentCap_iff V).mpr
  intro k
  let T := I.table k
  have hU := (arcConsistentCap_iff U).mp hArcU k
  have hV : (T.cap V).rows.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (fun h => hEmpty ⟨k, h⟩)
  apply (T.cap V).subdirect_iff.mpr
  intro i a
  have hClosed : IsSubuniverse (Algebra.pi (fun j : T.scope => A j.val)) T.rows :=
    hCompatible k
  have hSurj (j : T.scope) : Function.Surjective (relationProjection hClosed j) := by
    intro b
    obtain ⟨r, hr, eq⟩ := T.subdirect_iff.mp (hAmbient k) j b
    exact ⟨⟨r, hr⟩, eq⟩
  let parent := relationRestriction (R := T.rows) (fun j => U j.val)
  let cut := relationRestriction (R := T.rows) (fun j => V j.val)
  have hParentImage : relationProjection hClosed i '' parent = U i.val := by
    ext b
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hr i
    · intro hb
      obtain ⟨r, hr, eq⟩ := (T.cap U).subdirect_iff.mp hU i ⟨b, hb⟩
      exact ⟨⟨fun j => (r j).val, hr⟩, fun j => (r j).property, congrArg Subtype.val eq⟩
  have chain := (hStrong i.val).some
  have hParent : parent.Nonempty := by
    apply Set.Nonempty.of_image (f := relationProjection hClosed i)
    rw [hParentImage]
    exact chain.last ▸ (chain.subalgebra (Fin.last chain.length)).2
  have hCut : cut.Nonempty := by
    obtain ⟨r, hr⟩ := hV
    exact ⟨⟨fun j => (r j).val, hr⟩, fun j => (r j).property⟩
  have hStep := (relation_multiple_steps hClosed (fun j => U j.val) (fun j => V j.val)
    (t := t) chain.ambient.2.1.1 hSurj (fun j => hStrong j.val)
    (fun j => (hMinimal j.val).2.1) hParent hCut).2 i
  change (∀ hB : IsSubuniverse (A i.val) (relationProjection hClosed i '' parent),
      Strong.StepsSpec.sFree () hB) →
    Strong.StepsSpec.isWeakStep (M := A i.val) () (.multiple t)
      (relationProjection hClosed i '' cut) (relationProjection hClosed i '' parent) at hStep
  rw [hParentImage] at hStep
  have hSubset : relationProjection hClosed i '' cut ⊆ V i.val := by
    rintro b ⟨r, hr, rfl⟩
    exact hr i
  have hFull := (hMinimal i.val).2.2 _ (hCut.image _) (hStep (hFree i.val)) hSubset
  have ha : a.val ∈ relationProjection hClosed i '' cut := hFull.symm ▸ a.property
  obtain ⟨r, hr, eq⟩ := ha
  exact ⟨fun j => ⟨r.val j, hr j⟩, r.property, Subtype.ext eq⟩

end TopicsUA.CSP.TableInstance
