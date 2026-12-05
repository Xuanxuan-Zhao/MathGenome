import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothBundleGluing
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.Frames

/-! The coefficient test and frame characterization of triviality in GEO-06 C02.06(b). -/

namespace Specs.Geo06.SmoothBundleSections

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.FrameData Bundle Set

universe u v w

/-- Test a section on any open subspace using all its scalar coefficients in
the given smooth frame. The section carries no prior continuity hypothesis. -/
abbrev smooth_section_iff_coefficientsType :=
  Specs.SmoothManifolds.Ch05.Frames.smooth_section_iff_coefficientsType.{u,v,w}

abbrev smoothlyTrivial_iff_globalFrameType :=
  Specs.SmoothManifolds.Ch05.Frames.smoothlyTrivial_iff_globalFrameType.{u,v,w}

/-- The trivialization associated to a frame takes its actual coefficients. -/
abbrev globalFrame_trivializationType :=
  Specs.SmoothManifolds.Ch05.Frames.globalFrame_trivializationType.{u,v,w}

/-- The frame associated to a trivialization pulls back its standard basis. -/
abbrev trivialization_globalFrameType :=
  Specs.SmoothManifolds.Ch05.Frames.trivialization_globalFrameType.{u,v,w}

/-- Rank-zero fibers contain just zero. The empty frame is smooth and gives a
trivialization, and the zero section is the unique smooth global section. -/
def rankZeroType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean 0) E)]
    (B : SmoothVectorBundle S 0 ι E),
    (∀ p (v : E p), v = 0) ∧ Nonempty (LocalFrame B univ isOpen_univ) ∧
    SmoothlyTrivial B ∧
    ∃! s : (p : M) → E p,
      IsSmoothMap S B.totalManifold
        (fun p => (⟨p, s p⟩ : TotalSpace (Euclidean 0) E))

end Specs.Geo06.SmoothBundleSections
