import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.OrbitPlaques

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.OrbitAtlas

open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.MapData Set
open OrbitData OrbitPlaques
open scoped Filter

universe u v

variable {n : ℕ} {P : Type u} [TopologicalSpace P]
  {S : SmoothManifold n .euclidean P} {ι : Type v}

/-- Smoothness in plaque coordinates, with all letter times and the starting
point allowed to vary simultaneously. -/
def LocalWordCoordinates : Prop :=
  ∀ {n : ℕ} {P : Type u} [TopologicalSpace P]
    {S : SmoothManifold n .euclidean P} {ι : Type v} [Countable ι]
    (X : ι → LocalField S) (indices : List ι)
    {p q : P} {k l : ℕ} (A : Plaque X p k) (B : Plaque X q l)
    {t : Fin indices.length → ℝ} {a : Euclidean k} {b : Euclidean l},
    a ∈ A.domain → b ∈ B.domain →
    admissible X (timedWord indices t) (A.param X a) →
    endpoint X (timedWord indices t) (A.param X a) = B.param X b →
    ∃ (U : Set ((Fin indices.length → ℝ) × Euclidean k))
      (g : ((Fin indices.length → ℝ) × Euclidean k) → Euclidean l),
      IsOpen U ∧ (t, a) ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) g U ∧ g (t, a) = b ∧
      ∀ z ∈ U, z.2 ∈ A.domain ∧ admissible X (timedWord indices z.1) (A.param X z.2) ∧
        g z ∈ B.domain ∧ endpoint X (timedWord indices z.1) (A.param X z.2) = B.param X (g z)

/-- The orbit uses its own topology on the same point set, with the plaque
charts inside its maximal smooth atlas. The chart inverse supplies the local
word parameters through its defining plaque. -/
structure Atlas (X : ι → LocalField S) (base : P) where
  topology : TopologicalSpace (orbit X base)
  open_iff : ∀ U : Set (orbit X base),
    @IsOpen (orbit X base) topology U ↔
      ∀ (q : orbit X base) (B : Plaque X q.val (Module.finrank ℝ (distribution X base))),
        IsOpen (B.domain ∩ B.param X ⁻¹' (Subtype.val '' U))
  manifold : @SmoothManifold (Module.finrank ℝ (distribution X base)) .euclidean
    (orbit X base) topology
  connected : @ConnectedSpace (orbit X base) topology
  inclusion_smooth : @IsSmoothMap _ _ .euclidean .euclidean _ _ topology _
    manifold S Subtype.val
  inclusion_tangent : ∀ y : orbit X base,
    letI := topology
    let L := differential manifold S Subtype.val inclusion_smooth y
    Function.Injective L ∧ LinearMap.range L = distribution X y.val
  plaque_chart : ∀ (q : orbit X base) (B : Plaque X q.val (Module.finrank ℝ (distribution X base))),
    letI := topology
    ∃ c : ModelChart (Module.finrank ℝ (distribution X base)) .euclidean (orbit X base),
      c ∈ manifold.smoothStructure.val ∧
      c.target = Subtype.val ⁻¹' B.domain ∧
      ∀ t ∈ c.target, (c.symm t).val = B.param X t.val
  centered_chart : ∀ q : orbit X base,
    ∃ B : Plaque X q.val (Module.finrank ℝ (distribution X base)), B.param X 0 = q.val
  word_domain_open : ∀ indices : List ι,
    letI := topology
    IsOpen {z : (Fin indices.length → ℝ) × orbit X base |
      admissible X (timedWord indices z.1) z.2.val}
  word_smooth : ∀ indices : List ι,
    letI := topology
    let A := {z : (Fin indices.length → ℝ) × orbit X base |
      admissible X (timedWord indices z.1) z.2.val}
    ∃ f : A → orbit X base,
      (∀ z : A, (f z).val = endpoint X (timedWord indices z.val.1) z.val.2.val) ∧
      Continuous f ∧
      ∀ z : A, ∃ c ∈ manifold.smoothStructure.val, ∃ d ∈ manifold.smoothStructure.val,
        z.val.2 ∈ c.source ∧ f z ∈ d.source ∧
        ∃ U : Set ((Fin indices.length → ℝ) × Euclidean (Module.finrank ℝ (distribution X base))),
          IsOpen U ∧ (z.val.1, (c z.val.2).val) ∈ U ∧
          ∃ g, ContDiffOn ℝ (⊤ : ℕ∞) g U ∧
            (fun w : A => g (w.val.1, (c w.val.2).val)) =ᶠ[nhds z]
              (fun w : A => (d (f w)).val)

/-- Existence for the actual orbit of every point of a countable family of
local fields, including zero-dimensional orbits. -/
def OrbitAtlasExists : Prop :=
  ∀ {n : ℕ} {P : Type u} [TopologicalSpace P]
    {S : SmoothManifold n .euclidean P} {ι : Type v} [Countable ι]
    (X : ι → LocalField S) (base : P), Nonempty (Atlas X base)

end Specs.Geo0702.Holonomy.OrbitAtlas
