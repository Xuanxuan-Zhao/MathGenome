import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrdinaryBoundaryCollar

/-! The parameterized collar germ in the proof of GEO-06 D01.01. The real
parameter is the second product factor on both sides. The coordinate tests
use the given boundary and ambient charts and the actual real parameter. -/

namespace Specs.Geo06.CollarIsotopyTracks

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.CollarData Set

universe u

def HasCollarTracks {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (c₀ c₁ : SmoothCollar S) : Prop :=
    ∃ (A : Set (CollarSource S × ℝ)) (V : Set (M × ℝ)),
      IsOpen A ∧ IsOpen V ∧
      (∀ (q : intrinsicBoundary S) (s : ℝ), ((q, timeZero), s) ∈ A) ∧
      intrinsicBoundary S ×ˢ (univ : Set ℝ) ⊆ V ∧
      ∃ H : A ≃ₜ V,
        (∀ x : A, (H x).val.2 = x.val.2) ∧
        (∀ (q : intrinsicBoundary S) (s : ℝ) (hs : ((q, timeZero), s) ∈ A),
          (H ⟨((q, timeZero), s), hs⟩).val = (q.val, s)) ∧
        (∀ x : A, x.val.2 = 0 →
          (H x).val.1 = (c₀.toHomeomorph x.val.1).val) ∧
        (∀ x : A, x.val.2 = 1 →
          (H x).val.1 = (c₁.toHomeomorph x.val.1).val) ∧
        (∀ (e d : ModelChart n a M),
          e ∈ S.smoothStructure.val → d ∈ S.smoothStructure.val →
          ∀ x : A, x.val.1.1.val ∈ e.source → (H x).val.1 ∈ d.source →
            LocalCoordinateExtension (⊤ : ℕ∞)
              (fun y : A => Fin.snoc (collarCoordinates e y.val.1) y.val.2)
              (fun y : A => Fin.snoc (d (H y).val.1).val (H y).val.2) x) ∧
        ∀ (d e : ModelChart n a M),
          d ∈ S.smoothStructure.val → e ∈ S.smoothStructure.val →
          ∀ y : V, y.val.1 ∈ d.source → (H.symm y).val.1.1.val ∈ e.source →
            LocalCoordinateExtension (⊤ : ℕ∞)
              (fun z : V => Fin.snoc (d z.val.1).val z.val.2)
              (fun z : V => Fin.snoc (collarCoordinates e (H.symm z).val.1)
                (H.symm z).val.2) y

def collar_tracksType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (c₀ c₁ : SmoothCollar S), HasCollarTracks S c₀ c₁

end Specs.Geo06.CollarIsotopyTracks
