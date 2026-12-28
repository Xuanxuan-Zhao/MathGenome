import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BParallel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BInduced

namespace JointTopology.Bundles.C5_2
open SmoothManifolds ModelData Specs.Geo0702.Core.Principal
open BParallel ConnectionCharts Induced Set FormData
open scoped Topology
noncomputable section
universe u v
variable {n d r : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G]
  [Group G] [TopologicalSpace P] {S : Manifold n .euclidean M}
  {L : Manifold d .euclidean G} {H : LieStructure L}
  (T : Line.{u}) {B : SmoothPrincipalBundle S L H P} (ω : PrincipalConnection B)
  {ι : Type v} (C : Cover B ι) (R : Rep L r)

/-- In local coordinates the constant column w in the moving frame is
r(g)w. Differentiate the matrix of columns before applying it to w. -/
def Equation (i : ι) (a : Time → C.U i) (ha : IsSmooth T.T (base C i) a)
    (g : Time → G) (hg : IsSmooth T.T L g) (t : Time.{u}) : Prop :=
  ∀ v : TangentData.TangentSpace T.T t, ∀ w : Fin r → ℝ,
    (val₁ (md (Induced.pull g hg R.entries)) t v).mulVec w +
    (val₁ (induced R (localForm B ω (C.s i))) (a t)
      (differential T.T _ a ha t v)).mulVec
        ((val₀ R.entries (g t)).mulVec w) = 0

def Solves (y : ℝ → P) :=
  Pieces fun a b => ∃ f : Time → P, IsSmooth T.T B.totalManifold f ∧
    EqOn y (fun t => f ⟨t⟩) (Icc a b) ∧ ∀ t ∈ Ioo a b,
      (∃ (i : ι) (c : Time → C.U i) (g : Time → G),
        IsSmooth T.T (base C i) c ∧ IsSmooth T.T L g ∧
        (fun u => B.action.act ((C.s i).toFun (c u)) (g u)) =ᶠ[𝓝 (⟨t⟩ : Time)] f) ∧
      ∀ (i : ι) (c : Time → C.U i) (g : Time → G)
        (hc : IsSmooth T.T (base C i) c) (hg : IsSmooth T.T L g),
        (fun u => B.action.act ((C.s i).toFun (c u)) (g u)) =ᶠ[𝓝 (⟨t⟩ : Time)] f →
        Equation T ω C R i c hc g hg ⟨t⟩

/-- Endpoint fibers in arbitrary frames p,q. The rule for every g,h
expresses independence of representatives under [pg,w] = [p,r(g)w]. -/
def associatedType : Prop :=
  ∀ {n d r : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G]
    [Group G] [TopologicalSpace P] {S : Manifold n .euclidean M}
    {L : Manifold d .euclidean G} {H : LieStructure L}
    (T : Line.{u}) (B : SmoothPrincipalBundle S L H P) (ω : PrincipalConnection B)
    {ι : Type v} (C : Cover B ι) (R : Rep L r) (x : ℝ → M) (a b : ℝ),
    (∀ y, Lift T B ω x y a b → Solves T ω C R y a b) ∧
    (PathOn T S x a b → ∀ p q, B.proj p = x a → B.proj q = x b →
      ∃! F : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ), ∀ g h,
        Transport T B ω x a b (B.action.act p g) (B.action.act q h) →
        ∀ w, F ((val₀ R.entries g).mulVec w) = (val₀ R.entries h).mulVec w)

def resultType : Prop :=
  lineType.{u} ∧ parallelType.{u} ∧ glueType.{u,v} ∧ gaugeType.{u} ∧
  associatedType.{u,v} ∧ sumType.{u} ∧ complexType.{u}
end
end JointTopology.Bundles.C5_2
