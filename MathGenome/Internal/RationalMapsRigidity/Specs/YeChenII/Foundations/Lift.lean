import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Coverdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Germs
import Mathlib.Topology.Homotopy.Lifting

open Function Set
open scoped ContinuousMap

namespace YeChenII.LiftSpec

open GermSpec CoverdefsSpec

/-- A topological cover with all fibers nonempty. -/
def SurjectiveCover {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) : Prop := Surjective p ∧ IsCoveringMap p

/-- The four shared holomorphic covering notions expressed using the common chart model. -/
def HolomorphicCover {E B : Model} (U : Set E.Point) (V : Set B.Point)
    (p : E.Point → B.Point) : Prop :=
  Holomorphic U p ∧ IsOpen V ∧ IsSurjectiveCoveringOn U V p ∧
    HasHolomorphicLocalInverses (Holomorphic (M := B) (N := E)) U V p

def pointed_lift_type : Prop :=
  ∀ {E B A : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace A]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] {p : E → B},
    SurjectiveCover p → ∀ (f : C(A, B)) (a : A) (e : E), p e = f a →
      ∃! g : C(A, E), g a = e ∧ p ∘ g = f

def holomorphic_lift_type : Prop :=
  ∀ {A E B : Model} {D : Set A.Point} {U : Set E.Point} {V : Set B.Point}
    {p : E.Point → B.Point} {f : A.Point → B.Point} {g : A.Point → E.Point},
    HolomorphicCover U V p → Holomorphic D f → ContinuousOn g D →
    MapsTo g D U → EqOn (p ∘ g) f D → Holomorphic D g

/-- The lift is unique on the source domain, regardless of the chosen total extension. -/
def pointed_holomorphic_lift_type : Prop :=
  ∀ {A E B : Model} {D : Set A.Point} {U : Set E.Point} {V : Set B.Point}
    {p : E.Point → B.Point} {f : A.Point → B.Point} {a : A.Point} {e : E.Point},
    IsSimplyConnected D → HolomorphicCover U V p → Holomorphic D f → MapsTo f D V →
    a ∈ D → e ∈ U → p e = f a →
    ∃ g : A.Point → E.Point, Holomorphic D g ∧ MapsTo g D U ∧ g a = e ∧
      EqOn (p ∘ g) f D ∧
      ∀ g' : A.Point → E.Point, ContinuousOn g' D → MapsTo g' D U → g' a = e →
        EqOn (p ∘ g') f D → EqOn g' g D

/-- A simply connected open part of the base has a holomorphic sheet through each
prescribed point of its preimage. -/
def holomorphic_sheet_type : Prop :=
  ∀ {E B : Model} {D V : Set B.Point} {U : Set E.Point} {p : E.Point → B.Point}
    {a : B.Point} {e : E.Point},
    HolomorphicCover U V p → IsOpen D → IsSimplyConnected D → D ⊆ V →
    a ∈ D → e ∈ U → p e = a →
    ∃ (W : Set E.Point) (g : B.Point → E.Point),
      IsOpen W ∧ W ⊆ U ∧ g a = e ∧ Holomorphic D g ∧
      MapsTo g D W ∧ MapsTo p W D ∧ LeftInvOn g p W ∧ RightInvOn g p D

/-- A deck homeomorphism of a holomorphic cover and its inverse are holomorphic
on the domain, expressed using total representatives of the subtype maps. -/
def holomorphic_deck_type : Prop :=
  ∀ {E B : Model} {U : Set E.Point} {V : Set B.Point} {p : E.Point → B.Point},
    HolomorphicCover U V p → ∀ h : U ≃ₜ U, (∀ x : U, p (h x).val = p x.val) →
    ∃ g k : E.Point → E.Point, Holomorphic U g ∧ Holomorphic U k ∧
      (∀ x : U, g x = (h x).val) ∧ (∀ x : U, k x = (h.symm x).val)

def unitDisk_simplyConnected_type : Prop :=
  IsSimplyConnected DiskSpec.unitDisk

/-- The entire cover over a simply connected base splits as a product with a discrete fiber. -/
def split_cover_type : Prop :=
  ∀ {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    [SimplyConnectedSpace B] [LocallyPathConnectedSpace B] {p : E → B},
    SurjectiveCover p → ∀ b : B, DiscreteTopology (p ⁻¹' {b}) ∧
      ∃ H : E ≃ₜ B × (p ⁻¹' {b}), ∀ e, (H e).1 = p e

def disk_splitting_type : Prop :=
  ∀ {E : Type} [TopologicalSpace E] {p : E → DiskSpec.unitDisk},
    SurjectiveCover p → ∀ b : DiskSpec.unitDisk, DiscreteTopology (p ⁻¹' {b}) ∧
      ∃ H : E ≃ₜ DiskSpec.unitDisk × (p ⁻¹' {b}), ∀ e, (H e).1 = p e

/-- The deck group of a universal cover acts freely and transitively on each fiber. -/
def deck_existsUnique_type : Prop :=
  ∀ {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → B},
    SurjectiveCover p → ∀ e e' : E, p e = p e' →
      ∃! h : E ≃ₜ E, h e = e' ∧ p ∘ h = p

def nonnull_projected_loop_type : Prop :=
  ∀ {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    (hp : SurjectiveCover p) {e : E} (γ : Path e e),
    ¬ γ.Homotopic (Path.refl e) →
      ¬ (γ.map hp.2.continuous).Homotopic (Path.refl (p e))

/-- Each point has arbitrarily small open simply connected neighborhoods. -/
def HasSimplyConnectedNeighborhoodBasis (B : Type*) [TopologicalSpace B] : Prop :=
  ∀ (b : B) (W : Set B), IsOpen W → b ∈ W →
    ∃ D : Set B, IsOpen D ∧ b ∈ D ∧ D ⊆ W ∧ IsSimplyConnected D

def domain_neighborhood_basis_type : Prop :=
  ∀ {M : Model} {U : Set M.Point}, IsOpen U → HasSimplyConnectedNeighborhoodBasis U

def cover_comp_type : Prop :=
  ∀ {E B C : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace C]
    [LocallyPathConnectedSpace C] {p : E → B} {q : B → C},
    HasSimplyConnectedNeighborhoodBasis C → SurjectiveCover p → SurjectiveCover q →
      SurjectiveCover (q ∘ p)

def holomorphic_cover_comp_type : Prop :=
  ∀ {A E B : Model} {D : Set A.Point} {U : Set E.Point} {V : Set B.Point}
    {p : A.Point → E.Point} {q : E.Point → B.Point},
    HolomorphicCover D U p → HolomorphicCover U V q → HolomorphicCover D V (q ∘ p)

end YeChenII.LiftSpec
