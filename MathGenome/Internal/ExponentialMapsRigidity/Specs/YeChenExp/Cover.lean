import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry
import Mathlib.Topology.Homotopy.Lifting

open Function Set
open scoped ContinuousMap unitInterval

namespace Specs.YeChenExp.Cover

open Geometry

universe u v w
section Topology

def path_lifting_type : Prop :=
  ∀ {E : Type u} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace B] {p : E → B},
  IsCoveringMap p → ∀ (γ : C(unitInterval, B)) (e : E), p e = γ 0 →
    ∃! Γ : C(unitInterval, E), Γ 0 = e ∧ p ∘ Γ = γ

def homotopy_lifting_type : Prop :=
  ∀ {E : Type u} {B : Type v} {A : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace A] {p : E → B},
  IsCoveringMap p → ∀ (H : C(unitInterval × A, B)) (f : C(A, E)),
    (∀ a, p (f a) = H (0, a)) →
      ∃! L : C(unitInterval × A, E), (∀ a, L (0, a) = f a) ∧ p ∘ L = H

def lifted_endpoints_type : Prop :=
  ∀ {E : Type u} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace B] {p : E → B},
  IsCoveringMap p → ∀ (H : C(unitInterval × unitInterval, B))
    (L : C(unitInterval × unitInterval, E)), p ∘ L = H →
    (∀ s, H (1, s) = H (1, 0)) → ∀ s, L (1, s) = L (1, 0)

/-- Arbitrarily small open simply connected neighborhoods. -/
def SimplyConnectedBasis (B : Type v) [TopologicalSpace B] : Prop :=
  ∀ x (V : Set B), IsOpen V → x ∈ V →
    ∃ D : Set B, IsOpen D ∧ x ∈ D ∧ D ⊆ V ∧ IsSimplyConnected D

def covering_comp_type : Prop :=
  ∀ {E : Type u} {B : Type v} {A : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace A] {p : E → B} {q : B → A},
  SimplyConnectedBasis A → IsCoveringMap p → IsCoveringMap q → IsCoveringMap (q ∘ p)

def covering_component_type : Prop :=
  ∀ {E : Type u} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace B] {p : E → B},
  SimplyConnectedBasis B → IsCoveringMap p → ∀ D : Set B, IsOpen D → IsConnected D →
    ∀ e : E, p e ∈ D →
      ∃ h : MapsTo p (connectedComponentIn (p ⁻¹' D) e) D,
        Surjective (h.restrict p _ _) ∧ IsCoveringMap (h.restrict p _ _)

end Topology

section Charts

/-- Charts cover the space, are open coordinate homeomorphisms, and their
changes of coordinate are complex differentiable on overlaps. -/
def ComplexAtlas {X : Type} [TopologicalSpace X] (C : Set (PartialEquiv X ℂ)) : Prop :=
  (∀ x, ∃ c ∈ C, x ∈ c.source) ∧
  (∀ c ∈ C, IsOpen c.source ∧ IsOpen c.target ∧
    ContinuousOn c c.source ∧ ContinuousOn c.symm c.target) ∧
  ∀ c ∈ C, ∀ d ∈ C, ∀ z ∈ c.target ∩ c.symm ⁻¹' d.source,
    DifferentiableAt ℂ (d ∘ c.symm) z

def plane_atlas_type : Prop := ComplexAtlas planeCharts

def sphere_atlas_type : Prop := ComplexAtlas sphereCharts

def holomorphic_lift_type : Prop :=
  ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {CX : Set (PartialEquiv X ℂ)} {CY : Set (PartialEquiv Y ℂ)} {CZ : Set (PartialEquiv Z ℂ)},
  ComplexAtlas CX → ComplexAtlas CY → ComplexAtlas CZ →
  ∀ {D : Set X} {U : Set Y} {V : Set Z} {p : Y → Z} {f : X → Z} {g : X → Y},
    IsHolomorphicCover CY CZ U V p → HolomorphicInChartsOn CX CZ D f →
    ContinuousOn g D → MapsTo g D U → EqOn (p ∘ g) f D → HolomorphicInChartsOn CX CY D g

def lift_unique_type : Prop :=
  ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {CY : Set (PartialEquiv Y ℂ)} {CZ : Set (PartialEquiv Z ℂ)},
  ∀ {D : Set X} {U : Set Y} {V : Set Z} {p : Y → Z} {f : X → Z}
    {g k : X → Y} {a : X},
    IsHolomorphicCover CY CZ U V p → IsPreconnected D →
    ContinuousOn g D → MapsTo g D U → ContinuousOn k D → MapsTo k D U →
    EqOn (p ∘ g) f D → EqOn (p ∘ k) f D → a ∈ D → g a = k a → EqOn g k D

def pointed_holomorphic_lift_type : Prop :=
  ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {CX : Set (PartialEquiv X ℂ)} {CY : Set (PartialEquiv Y ℂ)} {CZ : Set (PartialEquiv Z ℂ)},
  ComplexAtlas CX → ComplexAtlas CY → ComplexAtlas CZ →
  ∀ {D : Set X} {U : Set Y} {V : Set Z} {p : Y → Z} {f : X → Z} {a : X} {e : Y},
    IsSimplyConnected D → IsHolomorphicCover CY CZ U V p →
    HolomorphicInChartsOn CX CZ D f → MapsTo f D V → a ∈ D → e ∈ U → p e = f a →
    ∃ g : X → Y, HolomorphicInChartsOn CX CY D g ∧ MapsTo g D U ∧ g a = e ∧
      EqOn (p ∘ g) f D ∧
      ∀ k : X → Y, ContinuousOn k D → MapsTo k D U → k a = e →
        EqOn (p ∘ k) f D → EqOn k g D

def holomorphic_sheet_type : Prop :=
  ∀ {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {CY : Set (PartialEquiv Y ℂ)} {CZ : Set (PartialEquiv Z ℂ)},
  ComplexAtlas CY → ComplexAtlas CZ →
  ∀ {D V : Set Z} {U : Set Y} {p : Y → Z} {a : Z} {e : Y},
    IsHolomorphicCover CY CZ U V p → IsOpen D → IsSimplyConnected D → D ⊆ V →
    a ∈ D → e ∈ U → p e = a →
    ∃ (W : Set Y) (g : Z → Y),
      IsOpen W ∧ W ⊆ U ∧ g a = e ∧ HolomorphicInChartsOn CZ CY D g ∧
      MapsTo g D W ∧ MapsTo p W D ∧ LeftInvOn g p W ∧ RightInvOn g p D

def holomorphic_cover_restrict_type : Prop :=
  ∀ {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {CY : Set (PartialEquiv Y ℂ)} {CZ : Set (PartialEquiv Z ℂ)},
  ComplexAtlas CY → ComplexAtlas CZ →
  ∀ {D V : Set Z} {U : Set Y} {p : Y → Z},
    IsHolomorphicCover CY CZ U V p → IsOpen D → D ⊆ V →
    IsHolomorphicCover CY CZ (U ∩ p ⁻¹' D) D p

def holomorphic_cover_component_type : Prop :=
  ∀ {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {CY : Set (PartialEquiv Y ℂ)} {CZ : Set (PartialEquiv Z ℂ)},
  ComplexAtlas CY → ComplexAtlas CZ →
  ∀ {D V : Set Z} {U : Set Y} {p : Y → Z} {e : Y},
    IsHolomorphicCover CY CZ U V p → IsOpen D → IsConnected D → D ⊆ V →
    e ∈ U → p e ∈ D →
    IsHolomorphicCover CY CZ (connectedComponentIn (U ∩ p ⁻¹' D) e) D p

def holomorphic_cover_comp_type : Prop :=
  ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {CX : Set (PartialEquiv X ℂ)} {CY : Set (PartialEquiv Y ℂ)} {CZ : Set (PartialEquiv Z ℂ)},
  ComplexAtlas CX → ComplexAtlas CY → ComplexAtlas CZ →
  ∀ {D : Set X} {U : Set Y} {V : Set Z} {p : X → Y} {q : Y → Z},
    IsHolomorphicCover CX CY D U p → IsHolomorphicCover CY CZ U V q →
    IsHolomorphicCover CX CZ D V (q ∘ p)

def pointed_cover_equivalence_type : Prop :=
  ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {CX : Set (PartialEquiv X ℂ)} {CY : Set (PartialEquiv Y ℂ)} {CZ : Set (PartialEquiv Z ℂ)},
  ComplexAtlas CX → ComplexAtlas CY → ComplexAtlas CZ →
  ∀ {U : Set X} {W : Set Y} {V : Set Z} {p : X → Z} {q : Y → Z} {a : X} {b : Y},
    IsSimplyConnected U → IsSimplyConnected W →
    IsHolomorphicCover CX CZ U V p → IsHolomorphicCover CY CZ W V q →
    a ∈ U → b ∈ W → p a = q b →
    ∃ (g : X → Y) (k : Y → X),
      HolomorphicInChartsOn CX CY U g ∧ HolomorphicInChartsOn CY CX W k ∧
      MapsTo g U W ∧ MapsTo k W U ∧ g a = b ∧ k b = a ∧
      LeftInvOn k g U ∧ RightInvOn k g W ∧ EqOn (q ∘ g) p U ∧ EqOn (p ∘ k) q W ∧
      ∀ g' : X → Y, ContinuousOn g' U → MapsTo g' U W → g' a = b →
        EqOn (q ∘ g') p U → EqOn g' g U

/-- Each component over a simply connected open subdomain is one whole inverse sheet. -/
def holomorphic_component_sheet_type : Prop :=
  ∀ {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {CY : Set (PartialEquiv Y ℂ)} {CZ : Set (PartialEquiv Z ℂ)},
  ComplexAtlas CY → ComplexAtlas CZ →
  ∀ {D V : Set Z} {U : Set Y} {p : Y → Z} {e : Y},
    IsHolomorphicCover CY CZ U V p → IsOpen D → IsSimplyConnected D → D ⊆ V →
    e ∈ U → p e ∈ D →
    let W := connectedComponentIn (U ∩ p ⁻¹' D) e
    ∃ g : Z → Y,
      IsOpen W ∧ HolomorphicInChartsOn CZ CY D g ∧ g (p e) = e ∧
      MapsTo g D W ∧ MapsTo p W D ∧ LeftInvOn g p W ∧ RightInvOn g p D

end Charts
def plane_holomorphic_iff_type : Prop :=
  ∀ (U : Set ℂ) (f : ℂ → ℂ),
    HolomorphicInChartsOn planeCharts planeCharts U f ↔ D12Complex.HolomorphicOn U f

/-- A noncritical holomorphic surjective covering has the inverse regularity
required by the shared planar covering interface. -/
def plane_cover_of_noncritical_type : Prop :=
  ∀ {U V : Set ℂ} {p : ℂ → ℂ},
    IsOpen V → D12Complex.ConformalOn U p → ∀ h : MapsTo p U V,
    Surjective (h.restrict p U V) → IsCoveringMap (h.restrict p U V) →
    PlaneHolomorphicCover U V p

end Specs.YeChenExp.Cover
