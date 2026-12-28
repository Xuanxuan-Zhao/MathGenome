import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.D02_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.D02_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.C05_04
import Mathlib.Order.Bounds.OrderIso

universe u v

namespace JointFoundations.FND01.D02_05

variable {F : Type u} {G : Type v}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field G] [LinearOrder G] [IsStrictOrderedRing G]

theorem comparisonLUB (hf : HasSuprema F) (hg : HasSuprema G)
    (e : F ≃+*o G) (x : F) : IsLUB ((Rat.castHom G) '' lowerCut x) (e x) := by
  let A : D := ⟨lowerCut x, CutImage.lowerCut_isRatCut (C05_04.naturalsUnbounded hf) x⟩
  obtain ⟨y, _, hy, hu⟩ := CutImage.lowerCut_inverse hg A
  have he : lowerCut (e x) = A.val := by
    apply Set.ext
    intro q
    change (q : G) < e x ↔ (q : F) < x
    rw [← map_ratCast e q]
    exact e.toOrderIso.lt_iff_lt
  rw [hu (e x) he]
  exact hy

theorem properties (hf : HasSuprema F) (hg : HasSuprema G)
    (e : F ≃+*o G) : Specs.comparisonProperties e := by
  refine ⟨?_, map_ratCast e, comparisonLUB hf hg e, ?_⟩
  · intro f
    exact OrderRingIso.ext fun x =>
      (comparisonLUB hf hg f x).unique (comparisonLUB hf hg e x)
  · intro S _ _ a ha
    exact e.toOrderIso.isLUB_image'.mpr ha

/-- Use the two cut maps for the same Dedekind structure. Passing through
the Cauchy model lets the source and target live in independent universes. -/
private theorem toCauchy (hf : HasSuprema F) : Nonempty (F ≃+*o ℝ) := by
  obtain ⟨f, o, _, _, _, _, _, _, _, _, _, _, _, _, ⟨k, _⟩, allFields⟩ :=
    D02_04.dedekind_model.{u}
  obtain ⟨e, _⟩ := allFields F (C05_04.naturalsUnbounded hf) hf
  let : Field D := f
  let : LE D := o.toLE
  exact ⟨e.trans k.symm⟩

theorem uniqueComparison (F : Type u) (G : Type v)
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field G] [LinearOrder G] [IsStrictOrderedRing G]
    (hf : HasSuprema F) (hg : HasSuprema G) :
    ∃ e : F ≃+*o G, Specs.comparisonProperties e := by
  obtain ⟨a⟩ := toCauchy hf
  obtain ⟨b⟩ := toCauchy hg
  exact ⟨a.trans b.symm, properties hf hg _⟩

theorem cauchyDedekind : Specs.cauchyDedekind := by
  obtain ⟨f, o, h, ord, hs, un, z, one, mono, rat, add, neg, mul, inv, ⟨e, he⟩, _⟩ :=
    D02_04.dedekind_model.{0}
  exact ⟨D02_03.has_suprema, f, o, h, ord, hs, un, z, one, mono, rat, add, neg, mul,
    inv, e, he, @properties ℝ D _ _ _ f o h D02_03.has_suprema hs e⟩

end JointFoundations.FND01.D02_05
