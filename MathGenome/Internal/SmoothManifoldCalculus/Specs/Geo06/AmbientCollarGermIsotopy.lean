import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrdinaryBoundaryCollar

/-! The ambient isotopy of collar germs in GEO-06 D01.01. -/
namespace Specs.Geo06.AmbientCollarGermIsotopy

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.CollarData Set

universe u

/-- The smooth family of ambient diffeomorphisms is defined on the closed
parameter interval, with local ambient extensions at all faces. The width
uses the face coordinates of each original boundary chart. -/
def ambient_collar_germ_isotopyType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (c₀ c₁ : SmoothCollar S),
    ∃ (Φ : Icc (0 : ℝ) 1 → Diffeomorph S.smoothStructure.val S.smoothStructure.val)
      (ε : intrinsicBoundary S → ℝ),
      Continuous (fun z : M × Icc (0 : ℝ) 1 => (Φ z.2).toEquiv z.1) ∧
      (∀ (e d : ModelChart n a M), e ∈ S.smoothStructure.val → d ∈ S.smoothStructure.val →
        ∀ z : M × Icc (0 : ℝ) 1, z.1 ∈ e.source → (Φ z.2).toEquiv z.1 ∈ d.source →
        LocalCoordinateExtension (⊤ : ℕ∞)
          (fun w : M × Icc (0 : ℝ) 1 => Fin.snoc (e w.1).val w.2.val)
          (fun w => (d ((Φ w.2).toEquiv w.1)).val) z) ∧
      (∀ p, (Φ ⟨0, by simp⟩).toEquiv p = p) ∧
      (∀ s, ∀ p ∈ intrinsicBoundary S, (Φ s).toEquiv p = p) ∧
      Continuous ε ∧
      (∀ q, ε q ∈ Ioo (0 : ℝ) 1) ∧
      (∀ (e : ModelChart n a M), e ∈ S.smoothStructure.val →
        ∀ q : intrinsicBoundary S, q.val ∈ e.source →
        LocalCoordinateExtension (⊤ : ℕ∞)
          (fun p : intrinsicBoundary S => Fin.init (collarCoordinates e (p, timeZero)))
          (fun p (_ : Fin 1) => ε p) q) ∧
      ∀ (q : intrinsicBoundary S) (t : CollarTime), t.val < ε q →
        (Φ ⟨1, by simp⟩).toEquiv (c₀.toHomeomorph (q, t)).val =
          (c₁.toHomeomorph (q, t)).val

end Specs.Geo06.AmbientCollarGermIsotopy
