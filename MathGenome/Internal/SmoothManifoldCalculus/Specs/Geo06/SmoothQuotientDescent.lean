import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldMaps
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.SmoothDescent
import Mathlib.Topology.Maps.Basic

/-! GEO-06 C06.03 for general surjections with smooth local sections.
The section domains carry the actual restricted atlases. -/

namespace Specs.Geo06.SmoothQuotientDescent

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.SmoothDescentData
open Topology

universe u v w

def HasSmoothLocalSectionsType :=
  {m n : ℕ} → {a b : ModelKind} → {M : Type u} → {N : Type v} →
  [TopologicalSpace M] → [TopologicalSpace N] →
  SmoothManifold m a M → SmoothManifold n b N → (M → N) → Prop

def HasSmoothLocalSectionsValue : HasSmoothLocalSectionsType.{u,v} :=
  @HasSmoothLocalSections.{u,v}

/-- A surjective smooth map with local smooth right inverses has the quotient topology. -/
def quotientType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (q : M → N),
    Function.Surjective q → IsSmoothMap S T q → HasSmoothLocalSectionsValue S T q →
    IsQuotientMap q

/-- The unique smooth factor of a smooth map constant on the fibers of the given surjection. -/
def descentType : Prop :=
  ∀ {m n p : ℕ} {a b c : ModelKind} {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N)
    (R : SmoothManifold p c P) (q : M → N),
    Function.Surjective q → IsSmoothMap S T q → HasSmoothLocalSectionsValue S T q →
    ∀ h : M → P, IsSmoothMap S R h →
      (∀ x x', q x = q x' → h x = h x') →
      ∃! hbar : N → P, IsSmoothMap T R hbar ∧ hbar ∘ q = h

/-- The unique diffeomorphism induced by two surjections with the same fibers,
with the intertwining identities in both directions. -/
def sameFibers_diffeomorphType : Prop :=
  ∀ {m n p : ℕ} {a b c : ModelKind} {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N)
    (R : SmoothManifold p c P) (q₁ : M → N) (q₂ : M → P),
    Function.Surjective q₁ → Function.Surjective q₂ →
    IsSmoothMap S T q₁ → IsSmoothMap S R q₂ →
    HasSmoothLocalSectionsValue S T q₁ → HasSmoothLocalSectionsValue S R q₂ →
    (∀ x x', q₁ x = q₁ x' ↔ q₂ x = q₂ x') →
    ∃ e : Diffeomorph T.smoothStructure.val R.smoothStructure.val,
      e.toEquiv ∘ q₁ = q₂ ∧ e.toEquiv.symm ∘ q₂ = q₁ ∧
      ∀ d : Diffeomorph T.smoothStructure.val R.smoothStructure.val,
        d.toEquiv ∘ q₁ = q₂ → d = e

end Specs.Geo06.SmoothQuotientDescent
