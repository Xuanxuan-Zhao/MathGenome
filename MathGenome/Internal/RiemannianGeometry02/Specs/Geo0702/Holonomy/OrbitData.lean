import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.MaximalFlow

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.OrbitData

open _root_.SmoothManifolds
open AtlasData MapData TangentData TangentBundleData VectorFieldData MaximalFlowData
open DifferentialData Set
open scoped Topology

universe u v
variable {n : ℕ} {P : Type u} [TopologicalSpace P]

/-- The smooth structure induced on the actual open domain of a generating field. -/
noncomputable def openManifold (S : AtlasData.SmoothManifold n .euclidean P)
    (U : TopologicalSpace.Opens P) : AtlasData.SmoothManifold n .euclidean U :=
  (exists_openSubset_smoothManifold S U U.isOpen).choose

theorem openManifold_atlas (S : AtlasData.SmoothManifold n .euclidean P)
    (U : TopologicalSpace.Opens P) :
    (openManifold S U).smoothStructure.val =
      AtlasData.maximalExtension (⊤ : ℕ∞) (MapData.openSubsetAtlas S.smoothStructure.val U U.isOpen) :=
  (exists_openSubset_smoothManifold S U U.isOpen).choose_spec.2.1

theorem openManifold_inclusion (S : AtlasData.SmoothManifold n .euclidean P)
    (U : TopologicalSpace.Opens P) : MapData.IsSmoothMap (openManifold S U) S Subtype.val :=
  (exists_openSubset_smoothManifold S U U.isOpen).choose_spec.2.2

structure LocalField (S : AtlasData.SmoothManifold n .euclidean P) where
  domain : TopologicalSpace.Opens P
  bundle : TangentBundleStructure (openManifold S domain)
  field : SmoothField bundle

variable {S : AtlasData.SmoothManifold n .euclidean P} {ι : Type v}

noncomputable def maximalFlow (X : LocalField S) : CurveFamily X.domain :=
  (MaximalFlow.maximal_family_exists (openManifold S X.domain) X.bundle X.field).choose

theorem maximalFlow_isMaximal (X : LocalField S) : IsMaximalFamily X.field (maximalFlow X) :=
  (MaximalFlow.maximal_family_exists (openManifold S X.domain) X.bundle X.field).choose_spec

/-- Ambient joint domain of the flow, including the initial point's open-set condition. -/
noncomputable def flowDomain (X : LocalField S) : Set (ℝ × P) :=
  (fun z : ℝ × X.domain => (z.1, z.2.val)) '' MaximalFlowData.flowDomain (maximalFlow X)

/-- A total representative whose values are used only on the actual flow domain. -/
noncomputable def flowValue (X : LocalField S) (t : ℝ) (p : P) : P := by
  classical
  exact if hp : p ∈ X.domain then ((maximalFlow X).curve ⟨p, hp⟩ t).val else p

abbrev Word (ι : Type v) := List (ι × ℝ)

/-- Read the word in order of traversal. -/
noncomputable def endpoint (X : ι → LocalField S) : Word ι → P → P
  | [], p => p
  | (i, t) :: w, p => endpoint X w (flowValue (X i) t p)

noncomputable def admissible (X : ι → LocalField S) : Word ι → P → Prop
  | [], _ => True
  | (i, t) :: w, p => (t, p) ∈ flowDomain (X i) ∧ admissible X w (flowValue (X i) t p)

def inverseWord (w : Word ι) : Word ι :=
  w.reverse.map fun (i, t) => (i, -t)

/-- Evaluation of a fixed index word with one free real parameter per letter. -/
def timedWord (indices : List ι) (times : Fin indices.length → ℝ) : Word ι :=
  List.ofFn fun j => (indices.get j, times j)

noncomputable def endpointMap (X : ι → LocalField S) (indices : List ι) (p : P) :
    {t : Fin indices.length → ℝ // admissible X (timedWord indices t) p} → P :=
  fun t => endpoint X (timedWord indices t.val) p

/-- The partial diffeomorphism of a fixed word and its inverse have their full domains. -/
def FixedWordDiffeomorphism (X : ι → LocalField S) (w : Word ι) : Prop :=
  ∃ h : OpenPartialHomeomorph P P,
    h.source = {p | admissible X w p} ∧
    h.target = {q | admissible X (inverseWord w) q} ∧
    EqOn h (endpoint X w) h.source ∧
    EqOn h.symm (endpoint X (inverseWord w)) h.target ∧
    MapData.ManifoldSmoothOn S.smoothStructure.val S.smoothStructure.val (endpoint X w) h.source ∧
    MapData.ManifoldSmoothOn S.smoothStructure.val S.smoothStructure.val
      (endpoint X (inverseWord w)) h.target

noncomputable def orbit (X : ι → LocalField S) (u : P) : Set P :=
  {q | ∃ w : Word ι, admissible X w u ∧ endpoint X w u = q}

/-- Push a source vector first into the ambient tangent space by the open
inclusion and then along the word. The empty word includes the original fields. -/
noncomputable def pushedValues (X : ι → LocalField S) (q : P) : Set (TangentData.TangentSpace S q) :=
  {v | ∃ (i : ι) (p : (X i).domain) (w : Word ι)
      (L : TangentData.TangentSpace S p.val →ₗ[ℝ] TangentData.TangentSpace S (endpoint X w p.val))
      (h : endpoint X w p.val = q),
    admissible X w p.val ∧ IsDifferential S S (endpoint X w) p.val L ∧
    v = h ▸ L (differential (openManifold S (X i).domain) S Subtype.val
      (openManifold_inclusion S (X i).domain) p ((X i).field.val p))}

noncomputable def distribution (X : ι → LocalField S) (q : P) : Submodule ℝ (TangentData.TangentSpace S q) :=
  Submodule.span ℝ (pushedValues X q)

def WordDiffeomorphismType : Prop :=
  ∀ {n : ℕ} {P : Type u} [TopologicalSpace P] {S : AtlasData.SmoothManifold n .euclidean P}
    {ι : Type v} [Countable ι] (X : ι → LocalField S) (w : Word ι), FixedWordDiffeomorphism X w

def WordDifferentialType : Prop :=
  ∀ {n : ℕ} {P : Type u} [TopologicalSpace P] {S : AtlasData.SmoothManifold n .euclidean P}
    {ι : Type v} [Countable ι] (X : ι → LocalField S) (w : Word ι) (p : P),
      admissible X w p →
      ∃! L : TangentData.TangentSpace S p →ₗ[ℝ] TangentData.TangentSpace S (endpoint X w p),
        IsDifferential S S (endpoint X w) p L

section BindingTypes
set_option linter.checkUnivs false

def openManifoldType := type_of% (@openManifold)
def LocalFieldType := type_of% (@LocalField.{u})
def LocalFieldValue : LocalFieldType.{u} := @LocalField.{u}
def maximalFlowType := type_of% (@maximalFlow)
def flowDomainType := type_of% (@flowDomain)
def flowValueType := type_of% (@flowValue)
def WordType := type_of% (@Word)
def endpointType := type_of% (@endpoint.{u,v})
def admissibleType := type_of% (@admissible.{u,v})
def inverseWordType := type_of% (@inverseWord)
def timedWordType := type_of% (@timedWord)
def endpointMapType := type_of% (@endpointMap)
def FixedWordDiffeomorphismType := type_of% (@FixedWordDiffeomorphism)
def orbitType := type_of% (@orbit)
def pushedValuesType := type_of% (@pushedValues)
def distributionType := type_of% (@distribution)

end BindingTypes

end Specs.Geo0702.Holonomy.OrbitData
