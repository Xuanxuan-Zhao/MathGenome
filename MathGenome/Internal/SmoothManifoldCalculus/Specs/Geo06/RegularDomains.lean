import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.EmbeddedSubmanifoldSlices
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.RegularDomains

/-! Regular domains and regular sublevels, GEO-06 C06.05. -/

namespace Specs.Geo06.RegularDomains

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.RegularDomainData
open Specs.Geo06.EmbeddedSubmanifoldSlices (asMixed)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue mixedManifoldInteriorValue)
open Specs.Geo06.ManifoldMapClasses
  (IsEmbeddedInclusionValue IsContDiffEmbeddedInclusionValue IsRegularValueValue)
open Set

universe u

/-- The given full-dimensional inclusion is a C¹ embedding with closed image.
The domain carries the subspace topology. -/
def IsRegularDomainValue {n : ℕ} {a b : ModelKind} {M : Type u}
    [TopologicalSpace M] (D : Set M)
    (A : Set (ModelChart n a D)) (B : Set (ModelChart n b M)) : Prop :=
  IsClosed D ∧ IsEmbeddedInclusionValue A B

abbrev IsRegularDomainType := type_of% @IsRegularDomainValue

def regular_domain_topologyType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M : Type u}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    (D : Set M) {A : Set (ModelChart n a D)} {B : Set (ModelChart n b M)},
    IsContDiffAtlas 1 A → IsContDiffAtlas 1 B →
    mixedIntrinsicBoundaryValue (asMixed B) = ∅ →
    IsRegularDomainValue D A B →
    (Subtype.val : D → M) '' mixedManifoldInteriorValue (asMixed A) = interior D ∧
      (Subtype.val : D → M) '' mixedIntrinsicBoundaryValue (asMixed A) = frontier D

/-- The regularity of the real-valued map and its regular value are measured
in the ordinary global scalar chart. The output is on the actual sublevel. -/
def regular_sublevelType : Prop :=
  ∀ {n : ℕ} {b : ModelKind} {M : Type u}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    (r : ℕ∞), 1 ≤ r →
    ∀ {B : Set (ModelChart n b M)} (f : M → ℝ),
    IsContDiffAtlas r B → mixedIntrinsicBoundaryValue (asMixed B) = ∅ →
    ManifoldContDiff r B {realChart} f → IsRegularValueValue B {realChart} f 0 →
    ∃ A : Set (ModelChart n .halfSpace (sublevel f)),
      IsMaximalContDiffAtlas r A ∧
      IsContDiffEmbeddedInclusionValue A B r ∧ IsRegularDomainValue (sublevel f) A B ∧
      (Subtype.val : sublevel f → M) '' mixedManifoldInteriorValue (asMixed A) =
        {x | f x < 0} ∧
      (Subtype.val : sublevel f → M) '' mixedIntrinsicBoundaryValue (asMixed A) =
        f ⁻¹' {0} ∧
      interior (sublevel f) = {x | f x < 0} ∧ frontier (sublevel f) = f ⁻¹' {0}

/-- The smooth version supplies the smooth structure and given-inclusion
embedding used by classical Stokes. -/
abbrev smooth_regular_sublevelType : Prop :=
  Specs.SmoothManifolds.Ch03.RegularDomains.regular_sublevelType.{u}

end Specs.Geo06.RegularDomains
