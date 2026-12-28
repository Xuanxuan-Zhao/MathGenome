import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BMaurer
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.PrincipalDifferential

namespace JointTopology.Bundles.ConnectionCharts
open SmoothManifolds SmoothManifolds.ModelData Specs.Geo0702.Core.Principal
open Specs.Geo0702.Holonomy.PrincipalDifferential FormData
noncomputable section
universe u v
local notation "TS" => TangentData.TangentSpace
variable {n m d : ℕ} {M N G P Q : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace G] [Group G] [TopologicalSpace P] [TopologicalSpace Q]
  {S : Manifold n .euclidean M} {T : Manifold m .euclidean N}
  {L : Manifold d .euclidean G} {H : LieStructure L}

def ev (A : LieForm S L 1) (p : M) : TS S p →ₗ[ℝ] PrincipalLieAlgebra L :=
  (principalLieCoordinates L).symm.toLinearMap.comp
    (LinearMap.pi fun i =>
      (AlternatingMap.ofSubsingleton ℝ (TS S p) ℝ (0 : Fin 1)).symm
        (ExteriorData.evaluate (TS S p) 1 ((A i).val p)))

def theta (H : LieStructure L) (g : G) : TS L g →ₗ[ℝ] PrincipalLieAlgebra L :=
  (Eq.rec (motive := fun y _ => TS L (g⁻¹ * g) →ₗ[ℝ] TS L y) LinearMap.id
    (inv_mul_cancel g)).comp
    (differential L L (fun y => g⁻¹ * y) (LieBrackets.left_translation_smooth H g⁻¹) g)

variable (B : SmoothPrincipalBundle S L H P)

/-- t=1 gives principal connections, t=0 horizontal equivariant one-forms. -/
def Laws (t : ℝ) (ω : PrincipalForm B 1) : Prop :=
  (∀ p ξ, principalOneForm B ω p (principalFundamental B p ξ) = t • ξ) ∧
  ∀ p g v, principalOneForm B ω (B.action.act p g) (principalRightDifferential B g p v) =
    principalAdjoint H g⁻¹ (principalOneForm B ω p v)

structure Cover (I : Type v) where
  U : I → Set M
  op : ∀ i, IsOpen (U i)
  covers : ∀ x, ∃ i, x ∈ U i
  s : ∀ i, LocalSection B (U i) (op i)

variable {B} {I : Type v} (C : Cover B I)
abbrev base (i : I) := openManifold S (C.U i) (C.op i)
abbrev Family := ∀ i, LieForm (base C i) L 1

def restrict (ω : PrincipalForm B 1) : Family C :=
  fun i => vectorPullback (C.s i).toFun (C.s i).smooth ω

/-- The overlap law, tested after smooth parametrization of the overlap.
At t=0 this is the local-coordinate presentation of adjoint-bundle one-forms. -/
def Compatible (t : ℝ) (A : Family C) : Prop :=
  ∀ (i j : I) {k : ℕ} {X : Type u} [TopologicalSpace X] (R : Manifold k .euclidean X)
    (a : X → C.U i) (b : X → C.U j) (g : X → G)
    (ha : IsSmooth R (base C i) a) (hb : IsSmooth R (base C j) b) (hg : IsSmooth R L g),
    (∀ x, (C.s j).toFun (b x) = B.action.act ((C.s i).toFun (a x)) (g x)) →
    ∀ x v, ev (A j) (b x) (differential R _ b hb x v) =
      principalAdjoint H (g x)⁻¹ (ev (A i) (a x) (differential R _ a ha x v)) +
      t • theta H (g x) (differential R L g hg x v)
def chartType : Prop :=
  ∀ {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    {H : LieStructure L} (B : SmoothPrincipalBundle S L H P),
  ∀ (t : ℝ) (ω : PrincipalForm B 1), Laws B t ω →
    ∀ {m : ℕ} {N : Type u} [TopologicalSpace N] (T : Manifold m .euclidean N)
      (σ : N → P) (hσ : IsSmooth T B.totalManifold σ) (g : N → G) (hg : IsSmooth T L g),
      ∀ x v, principalOneForm B ω (B.action.act (σ x) (g x))
        (differential T _ _ (smoothChangeOfSection B σ hσ g hg) x v) =
          principalAdjoint H (g x)⁻¹ (principalOneForm B ω (σ x) (differential T _ σ hσ x v)) +
          t • theta H (g x) (differential T L g hg x v)

def gluingType : Prop :=
  ∀ {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    {H : LieStructure L} (B : SmoothPrincipalBundle S L H P),
  ∀ {I : Type v} (C : Cover B I) (t : ℝ),
    (∀ ω, Laws B t ω → Compatible C t (restrict C ω)) ∧
    ∀ A, Compatible C t A → ∃! ω, Laws B t ω ∧ restrict C ω = A

def connectionType : Prop :=
  ∀ {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    {H : LieStructure L} (B : SmoothPrincipalBundle S L H P),
  ∀ {I : Type v} (C : Cover B I),
    (∀ ω : PrincipalConnection B, Compatible C 1 (fun i => localForm B ω (C.s i))) ∧
    ∀ A, Compatible C 1 A → ∃! ω : PrincipalConnection B, ∀ i, localForm B ω (C.s i) = A i

def pullType : Prop :=
  ∀ {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    {H : LieStructure L} (B : SmoothPrincipalBundle S L H P),
  ∀ {m : ℕ} {N Q : Type u} [TopologicalSpace N] [TopologicalSpace Q]
    {T : Manifold m .euclidean N} (D : SmoothPrincipalBundle T L H Q)
    (f : Q → P) (hf : IsSmooth D.totalManifold B.totalManifold f),
    (∀ q g, f (D.action.act q g) = B.action.act (f q) g) →
    ∀ ω : PrincipalConnection B, ∃ η : PrincipalConnection D,
      η.form = vectorPullback f hf ω.form

end
end JointTopology.Bundles.ConnectionCharts
