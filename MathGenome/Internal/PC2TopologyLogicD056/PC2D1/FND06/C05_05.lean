import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C05_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RetainedCompacta
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C05_04

namespace PC2D1.FND06.C05_05
open Spaces TopologicalSpace Set
universe u v

theorem arseninKunugui : Expected.arseninKunugui.{u,v} := by
  intro X Y _ _ _ _ _ _ P hp hc
  obtain ⟨R, hm, hk, hcov⟩ := RetainedCompacta.cover P hp hc
  have blocks := fun e => C05_04.compactSections (R e) (hm e) (hk e)
  constructor
  · refine ⟨fun e x => ⟨sectionAt (R e) x, hk e x⟩, fun e => (blocks e).1, ?_⟩
    intro x
    ext y
    change (x,y) ∈ P ↔ y ∈ ⋃ e, sectionAt (R e) x
    simp only [hcov, mem_iUnion, sectionAt, mem_setOf_eq]
  -- Keep the first nonempty compact section at each point of the projection.
  let D := fun e => dom (R e)
  let Q := ⋃ e, R e ∩ Prod.fst ⁻¹' disjointed D e
  have mq : MeasurableSet Q := MeasurableSet.iUnion fun e =>
    (hm e).inter ((MeasurableSet.disjointed (fun i => (blocks i).2.1) e).preimage measurable_fst)
  have sub : Q ⊆ P := by
    intro p h
    obtain ⟨e, he, _⟩ := mem_iUnion.mp h
    rw [hcov]
    exact mem_iUnion.mpr ⟨e, he⟩
  have first (x : X) (hx : x ∈ dom P) : ∃ e, x ∈ disjointed D e := by
    obtain ⟨y, hy⟩ := hx
    change (x,y) ∈ P at hy
    rw [hcov] at hy
    obtain ⟨e, he⟩ := mem_iUnion.mp hy
    apply mem_iUnion.mp
    rw [iUnion_disjointed]
    exact mem_iUnion.mpr ⟨e, y, he⟩
  have fiber (x : X) (e : ℕ) (he : x ∈ disjointed D e) :
      sectionAt Q x = sectionAt (R e) x := by
    ext y
    constructor
    · intro hy
      obtain ⟨j, hj, hx⟩ := mem_iUnion.mp (show (x,y) ∈ Q from hy)
      have eq : j = e := by
        by_contra h
        exact Set.disjoint_left.mp (disjoint_disjointed D h) hx he
      subst j
      exact hj
    · intro hy
      exact mem_iUnion.mpr ⟨e, hy, he⟩
  have eq : dom Q = dom P := by
    apply Subset.antisymm
    · rintro x ⟨y, hy⟩
      exact ⟨y, sub hy⟩
    · intro x hx
      obtain ⟨e, he⟩ := first x hx
      change (sectionAt Q x).Nonempty
      rw [fiber x e he]
      exact disjointed_subset D e he
  have kq : ∀ x, IsCompact (sectionAt Q x) := by
    intro x
    by_cases hx : x ∈ dom P
    · obtain ⟨e, he⟩ := first x hx
      rw [fiber x e he]
      exact hk e x
    · rw [← eq] at hx
      rw [Set.not_nonempty_iff_eq_empty.mp (show ¬ (sectionAt Q x).Nonempty from hx)]
      exact isCompact_empty
  obtain ⟨_, hd, sel⟩ := C05_04.compactSections Q mq kq
  rw [eq] at hd sel
  obtain ⟨f, mf, mg, sg, unique⟩ := sel
  refine ⟨hd, f, mf, mg, sg.trans sub, ?_⟩
  rw [eq] at unique
  exact unique

end PC2D1.FND06.C05_05
