import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerIntegration

/-! GEO-06 D01.05, for the iterated resolved face space with its sheet topology. -/

set_option autoImplicit false

namespace Specs.Geo06.SecondResolvedBoundary

open Filter
open scoped Topology
open SmoothManifolds.CornerData SmoothManifolds.CornerOrientationData
  SmoothManifolds.CornerStokesData
open Specs.Geo06.CornerForms
open Specs.Geo06.CornerIntegration

universe u

/-- The base point and the first germ are stored together as a point of the
first resolved boundary. The second germ is at the same base point. -/
abbrev OrderedFaces {n : ℕ} {M : Type u} [TopologicalSpace M] (S : CornerManifold n M) :=
  Σ q : ResolvedFaceSpace S, {g : LocalFaceGerm S q.1 // g ≠ q.2}

def interchange {n : ℕ} {M : Type u} [TopologicalSpace M] {S : CornerManifold n M} :
    OrderedFaces S → OrderedFaces S
  | ⟨⟨p, g⟩, ⟨h, hne⟩⟩ => ⟨⟨p, h⟩, ⟨g, Ne.symm hne⟩⟩

/-- The second germ in the iterated boundary is the restriction to the first
sheet of the second germ downstairs. -/
def IdentifiesFaces {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 1) M} {T : CornerManifold n (ResolvedFaceSpace S)}
    (h : Continuous (faceProjection S))
    (E : OrderedFaces S ≃ ResolvedFaceSpace T) : Prop :=
  ∀ t : OrderedFaces S, ∃ a : LocalFaceGerm T t.1,
    E t = ⟨t.1, a⟩ ∧
    a.val = t.2.val.val.compTendsto (faceProjection S) (h.tendsto t.1)

def second_resolved_boundaryType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : CornerManifold (n + 2) M) (o : CornerOrientation S),
    ∃ (T : CornerManifold (n + 1) (ResolvedFaceSpace S)) (b : CornerOrientation T)
      (U : CornerManifold n (ResolvedFaceSpace T)) (d : CornerOrientation U),
      IsResolvedOrientation o b ∧ IsResolvedOrientation b d ∧
      ∃ (h : Continuous (faceProjection S))
        (E : OrderedFaces S ≃ ResolvedFaceSpace T) (F : ResolvedFaceSpace T ≃ₜ ResolvedFaceSpace T),
        let j := faceProjection S ∘ faceProjection T
        IdentifiesFaces h E ∧ (∀ E', IdentifiesFaces h E' → E' = E) ∧
        (∀ t, F (E t) = E (interchange t)) ∧
        Function.Involutive F ∧ (∀ q, F q ≠ q) ∧ j ∘ F = j ∧
        CornerMapContDiff ⊤ U U F ∧ IsDiffeomorphismSignValue d d F (fun _ => false) ∧
        IsProperMap j ∧ CornerMapContDiff ⊤ U S j ∧
        ∀ η : Form S n, IsContinuousForm η → IsCompact (formSupport η) →
          ∃ α : CompactTopForm U, IsPullback j η α.form ∧ integralValue d α = 0

def second_resolved_boundary_emptyType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (_hn : n < 2)
    (S : CornerManifold n M),
    Nonempty (CornerManifold (n - 1) (ResolvedFaceSpace S)) ∧
    ∀ T : CornerManifold (n - 1) (ResolvedFaceSpace S), IsEmpty (ResolvedFaceSpace T)

end Specs.Geo06.SecondResolvedBoundary
