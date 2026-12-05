import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothBundleSections
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.SectionExtension

/-! The supported extension of sections in GEO-06 C02.06(b). -/

namespace Specs.Geo06.SupportedBundleSectionExtension

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.SectionExtensionData Bundle Set

universe u v w

/-- A prescribed section on a closed set, with smooth extensions on actual
open neighborhoods of its points, admits a global smooth extension with closed
support in any given open neighborhood of the set. -/
def supported_extensionType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (A : Set M), IsClosed A →
    ∀ s : (p : A) → E p.val, LocallyExtendable B A univ s →
    ∀ U : Set M, IsOpen U → A ⊆ U →
    ∃ t : (p : M) → E p, SmoothSection B t ∧
      (∀ p : A, t p.val = s p) ∧ sectionSupport t ⊆ U

/-- Each member of a smooth local frame is the restriction near any chosen
point of a global smooth section supported inside the frame domain. -/
def frame_member_extensionType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E)
    (U : Set M) (hU : IsOpen U) (b : LocalFrame B U hU) (p : U) (j : Fin r),
    ∃ t : (q : M) → E q, SmoothSection B t ∧ sectionSupport t ⊆ U ∧
      ∃ V : Set M, IsOpen V ∧ p.val ∈ V ∧ V ⊆ U ∧
        ∀ (q : U), q.val ∈ V → t q.val = b.section_ j q

end Specs.Geo06.SupportedBundleSectionExtension
