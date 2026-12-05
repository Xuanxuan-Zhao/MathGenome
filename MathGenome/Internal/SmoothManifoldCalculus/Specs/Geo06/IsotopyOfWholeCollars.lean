import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrdinaryBoundaryCollar

/-! The whole-collar isotopy clause of GEO-06 D01.01. -/
namespace Specs.Geo06.IsotopyOfWholeCollars

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.CollarData Set

universe u

/-- An isotopy on the entire collar source. Each slice is a smooth collar
onto an open neighborhood of the whole boundary and fixes the boundary at
collar time zero. Joint smoothness uses the product coordinates, with ambient
extensions also at the time faces and corners. -/
def collar_isotopyType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (c₀ c₁ : SmoothCollar S),
    ∃ C : Icc (0 : ℝ) 1 → SmoothCollar S,
      Continuous (fun z : CollarSource S × Icc (0 : ℝ) 1 => ((C z.2).toHomeomorph z.1).val) ∧
      (∀ (e d : ModelChart n a M), e ∈ S.smoothStructure.val → d ∈ S.smoothStructure.val →
        ∀ z : CollarSource S × Icc (0 : ℝ) 1, z.1.1.val ∈ e.source →
          ((C z.2).toHomeomorph z.1).val ∈ d.source →
          LocalCoordinateExtension (⊤ : ℕ∞)
            (fun w : CollarSource S × Icc (0 : ℝ) 1 =>
              Fin.snoc (collarCoordinates e w.1) w.2.val)
            (fun w => (d ((C w.2).toHomeomorph w.1).val).val) z) ∧
      (∀ x, ((C ⟨0, by simp⟩).toHomeomorph x).val = (c₀.toHomeomorph x).val) ∧
      (∀ x, ((C ⟨1, by simp⟩).toHomeomorph x).val = (c₁.toHomeomorph x).val)

end Specs.Geo06.IsotopyOfWholeCollars
