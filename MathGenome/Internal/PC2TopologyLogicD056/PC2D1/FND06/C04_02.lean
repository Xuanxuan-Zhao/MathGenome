import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C04_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C04_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C05_03

namespace PC2D1.FND06.C04_02
open C04_01 Spaces Set
universe u

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

theorem representatives (E : Setoid X)
    (hb : MeasurableSet {p : X × X | E.r p.1 p.2})
    (hc : ∀ x, {y | E.r x y}.Countable) :
    (Smooth E ↔ ∃ T : Set X, MeasurableSet T ∧ ∀ x, ∃! y, y ∈ T ∧ E.r x y) ∧
    (Smooth E ↔ ∃ s : X → X, Measurable s ∧
      (∀ x y, E.r x y → s x = s y) ∧ ∀ x, E.r (s x) x) := by
  have sel : Smooth E ↔ ∃ s : X → X, Measurable s ∧
      (∀ x y, E.r x y → s x = s y) ∧ ∀ x, E.r (s x) x := by
    constructor
    · rintro ⟨Z, m, b, f, hf, he⟩
      have fibers (z : Z) : (f ⁻¹' {z}).Countable := by
        by_cases hz : z ∈ range f
        · obtain ⟨x, rfl⟩ := hz
          exact (hc x).mono fun y hy => (he x y).mpr ((show f y = f x from hy).symm)
        · exact countable_empty.mono fun y hy => (hz ⟨y, hy⟩).elim
      obtain ⟨_, g, hg, hinv⟩ := C05_03.rightInverse f hf fibers
      refine ⟨g ∘ rangeFactorization f, hg.comp hf.rangeFactorization, ?_, ?_⟩
      · intro x y h
        exact congrArg g (Subtype.ext ((he x y).mp h))
      · intro x
        exact (he _ x).mpr (hinv (rangeFactorization f x))
    · rintro ⟨s, hs, hconst, hr⟩
      apply smooth_of_invariant E s hs
      intro x y
      refine ⟨hconst x y, fun h => E.iseqv.trans (E.iseqv.symm (hr x)) ?_⟩
      rw [h]
      exact hr y
  refine ⟨sel.trans ?_, sel⟩
  constructor
  · rintro ⟨s, hs, hconst, hr⟩
    refine ⟨{x | s x = x}, measurableSet_eq_fun hs measurable_id, fun x =>
      ⟨s x, ⟨hconst _ _ (hr x), E.iseqv.symm (hr x)⟩, ?_⟩⟩
    rintro y ⟨hy, hxy⟩
    exact (show s y = y from hy).symm.trans (hconst x y hxy).symm
  · rintro ⟨T, ht, hu⟩
    let P := {p : X × X | E.r p.1 p.2 ∧ p.2 ∈ T}
    have hp : MeasurableSet P := hb.inter (ht.preimage measurable_snd)
    have hd (x : X) : x ∈ dom P := by
      obtain ⟨y, hyt, hxy⟩ := (hu x).exists
      exact ⟨y, hxy, hyt⟩
    obtain ⟨_, g, hg, hgraph⟩ := C05_03.uniformization P hp
      (fun x => (hc x).mono fun _ hy => hy.1)
    let d : X → dom P := fun x => ⟨x, hd x⟩
    have hrep (x : X) : E.r x (g (d x)) ∧ g (d x) ∈ T := hgraph (d x)
    have hm : Measurable d := measurable_id.subtype_mk
    refine ⟨g ∘ d, hg.comp hm, ?_, fun x => E.iseqv.symm (hrep x).1⟩
    intro x y hxy
    exact (hu x).unique ⟨(hrep x).2, (hrep x).1⟩
      ⟨(hrep y).2, E.iseqv.trans hxy (hrep y).1⟩

end PC2D1.FND06.C04_02
