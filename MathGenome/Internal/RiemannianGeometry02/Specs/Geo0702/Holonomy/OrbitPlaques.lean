import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.OrbitData

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.OrbitPlaques

open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.DifferentialData Set
open OrbitData

universe u v
variable {n : ℕ} {P : Type u} [TopologicalSpace P]
  {S : SmoothManifold n .euclidean P} {ι : Type v}

/-- The fixed parts of each block conjugate the generating flow with its one free time. -/
def conjugateBlocks : (blocks : List (ι × Word ι)) → (Fin blocks.length → ℝ) → Word ι
  | [], _ => []
  | (i, w) :: rest, t => inverseWord w ++ [(i, t 0)] ++ w ++
      conjugateBlocks rest (fun j => t j.succ)

def DistributionInvariant : Prop :=
  ∀ {n : ℕ} {P : Type u} [TopologicalSpace P] {S : SmoothManifold n .euclidean P}
    {ι : Type v} [Countable ι] (X : ι → LocalField S)
    (w : Word ι) (p : P), admissible X w p →
    ∀ L : TangentSpace S p →ₗ[ℝ] TangentSpace S (endpoint X w p),
      IsDifferential S S (endpoint X w) p L →
      Submodule.map L (distribution X p) = distribution X (endpoint X w p)

def OrbitRankConstant : Prop :=
  ∀ {n : ℕ} {P : Type u} [TopologicalSpace P] {S : SmoothManifold n .euclidean P}
    {ι : Type v} [Countable ι] (X : ι → LocalField S) {p q : P},
      q ∈ orbit X p → Module.finrank ℝ (distribution X p) = Module.finrank ℝ (distribution X q)

/-- A plaque is an embedded, full-rank parametrized piece of the orbit. The
single ambient chart expresses ordinary smoothness of the parametrization. -/
structure Plaque (X : ι → LocalField S) (q : P) (k : ℕ) where
  domain : Set (Euclidean k)
  isOpen_domain : IsOpen domain
  zero_mem : 0 ∈ domain
  indexWord : List ι
  times : Euclidean k → (Fin indexWord.length → ℝ)
  smooth_times : ContDiffOn ℝ (⊤ : ℕ∞) times domain
  isAdmissible : ∀ t ∈ domain, admissible X (timedWord indexWord (times t)) q
  center : endpoint X (timedWord indexWord (times 0)) q = q
  chart : ModelChart n .euclidean P
  chart_mem : chart ∈ S.smoothStructure.val
  mapsTo_chart : ∀ t ∈ domain, endpoint X (timedWord indexWord (times t)) q ∈ chart.source
  smooth_coordinates : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun t => (chart (endpoint X (timedWord indexWord (times t)) q)).val) domain
  embedded : Topology.IsEmbedding
    (fun t : domain => endpoint X (timedWord indexWord (times t.val)) q)
  tangent_image : ∀ t ∈ domain,
    let p := endpoint X (timedWord indexWord (times t)) q
    ∃ E : TangentSpace S p ≃ₗ[ℝ] Euclidean n, IsChartCoordinates S p chart E ∧
      let A := fderiv ℝ (fun s => (chart (endpoint X (timedWord indexWord (times s)) q)).val) t
      Function.Injective A ∧ LinearMap.range A.toLinearMap = Submodule.map E.toLinearMap (distribution X p)

noncomputable def Plaque.param (X : ι → LocalField S) {q : P} {k : ℕ} (B : Plaque X q k)
    (t : Euclidean k) : P :=
  endpoint X (timedWord B.indexWord (B.times t)) q

/-- There is such a plaque through each point, obtained by composing small
conjugated flows. At zero, its time-coordinate vectors realize a basis of D. -/
def PlaqueExists : Prop :=
  ∀ {n : ℕ} {P : Type u} [TopologicalSpace P] {S : SmoothManifold n .euclidean P}
    {ι : Type v} [Countable ι] (X : ι → LocalField S) (q : P),
    ∃ (blocks : List (ι × Word ι)) (B : Plaque X q blocks.length),
      (∀ t ∈ B.domain, timedWord B.indexWord (B.times t) = conjugateBlocks blocks t) ∧
      ∃ (b : Module.Basis (Fin blocks.length) ℝ (distribution X q)),
        ∀ j, ∃ (p : (X (blocks.get j).1).domain)
          (L : TangentSpace S p.val →ₗ[ℝ] TangentSpace S (endpoint X (blocks.get j).2 p.val))
          (h : endpoint X (blocks.get j).2 p.val = q),
          admissible X (blocks.get j).2 p.val ∧
          IsDifferential S S (endpoint X (blocks.get j).2) p.val L ∧
          (b j).val = h ▸ L (differential (openManifold S (X (blocks.get j).1).domain)
            S Subtype.val (openManifold_inclusion S (X (blocks.get j).1).domain) p
              ((X (blocks.get j).1).field.val p))

/-- At any intersection the plaques agree on relatively open neighborhoods of
the two parameters, with smooth changes of parameter in both directions. -/
def PlaqueCommonGerm : Prop :=
  ∀ {n : ℕ} {P : Type u} [TopologicalSpace P] {S : SmoothManifold n .euclidean P}
    {ι : Type v} [Countable ι] (X : ι → LocalField S)
    {p q : P} {k l : ℕ} (A : Plaque X p k) (B : Plaque X q l)
    {s : Euclidean k} {t : Euclidean l},
    s ∈ A.domain → t ∈ B.domain → A.param X s = B.param X t →
    ∃ h : OpenPartialHomeomorph (Euclidean k) (Euclidean l),
      h.source ⊆ A.domain ∧ h.target ⊆ B.domain ∧ s ∈ h.source ∧ h s = t ∧
      ContDiffOn ℝ (⊤ : ℕ∞) h h.source ∧ ContDiffOn ℝ (⊤ : ℕ∞) h.symm h.target ∧
      ∀ z ∈ h.source, A.param X z = B.param X (h z)

end Specs.Geo0702.Holonomy.OrbitPlaques
