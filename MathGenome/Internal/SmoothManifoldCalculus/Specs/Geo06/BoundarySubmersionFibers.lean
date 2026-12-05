import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.InteriorConstantRank
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.VerticalBundle

/-! Local normal forms and fibers for D02.06. -/
namespace Specs.Geo06.BoundarySubmersionFibers

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.MapClassData _root_.SmoothManifolds.BoundaryRegularLevelData
  _root_.SmoothManifolds.FiniteRegularityData
open Specs.Geo06.RegularLevelSubmanifolds (fiber CompatibleChart)
open Specs.Geo06.InteriorConstantRank (RankCoordinates LevelSlice)
open Specs.Geo06.VerticalBundle (VerticalTangentBundle FiberTangentIdentification)
open Set

universe u v w

/-- At an interior point, centered smooth coordinates exhibit the map as
projection onto the first target-dimensional block. -/
def interior_submersion_formType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (p : M → N),
    intrinsicBoundary T = ∅ → IsSmoothMap S T p →
    ∀ x ∉ intrinsicBoundary S, IsSubmersionAt S T p x →
      n ≤ m ∧
      ∃ e ∈ S.smoothStructure.val, ∃ d ∈ T.smoothStructure.val, ∃ c t,
        RankCoordinates ⊤ e d p x n c t ∧ LevelSlice n p x c

/-- In boundary coordinates the tangential Jacobian is onto and the
straightened map has the original last (inward) coordinate. The first block
is the target coordinate difference, so its zero set is the exact local fiber. -/
def boundary_submersion_formType : Prop :=
  ∀ {n k : ℕ} {b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold ((n + k) + 1) .halfSpace M) (T : SmoothManifold n b N)
    (D : SmoothManifold (n + k) .euclidean (intrinsicBoundary S)),
    IsNaturalBoundaryStructure S D →
    ∀ (p : M → N), IsSmoothMap S T p → ∀ x : intrinsicBoundary S,
    IsSubmersionAt D T (fun q => p q.val) x →
    ∀ e ∈ S.smoothStructure.val, ∀ d ∈ T.smoothStructure.val,
      x.val ∈ e.source → p x.val ∈ d.source →
      Function.Surjective
        (fun v : Euclidean (n + k) => chartDerivative e d p x.val (Fin.snoc v 0)) ∧
      ∃ c : ModelChart ((n + k) + 1) .halfSpace M,
        CompatibleChart ⊤ S.smoothStructure.val c ∧ x.val ∈ c.source ∧
        c.source ⊆ e.source ∧ MapsTo p c.source d.source ∧
        ∀ z ∈ c.source,
          (c z).val (Fin.last (n + k)) = (e z).val (Fin.last (n + k)) ∧
          (∀ i : Fin n, (c z).val (Fin.castSucc (Fin.castAdd k i)) =
            ((d (p z)).val - (d (p x.val)).val) i) ∧
          (z ∈ fiber p (p x.val) ↔
            ∀ i : Fin n, (c z).val (Fin.castSucc (Fin.castAdd k i)) = 0)

/-- Smoothness of a map into the exact fiber is detected by its composition
with the inclusion. This also characterizes its smooth structure by the
identity maps between any two such structures. -/
def HasFiberSmoothnessTest {m n : ℕ} {a : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] (S : SmoothManifold m a M) (p : M → N) (y : N)
    (R : SmoothManifold (m - n) a (fiber p y)) : Prop :=
  ∀ {l : ℕ} {c : ModelKind} {P : Type w} [TopologicalSpace P]
    (Q : SmoothManifold l c P) (g : P → fiber p y),
    IsSmoothMap Q R g ↔ IsSmoothMap Q S (fun z => (g z).val)



/-- A fiber with its subspace topology has an embedded smooth structure.
The tangent identification uses the given vertical bundle and the actual
differential of the inclusion, in both smooth directions. -/
def boundary_fibersType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (p : M → N),
    intrinsicBoundary T = ∅ → ∀ hp : IsSmoothMap S T p, IsSubmersion S T p →
    ∀ (D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S)),
      IsNaturalBoundaryStructure S D → IsSubmersion D T (fun q => p q.val) →
    ∀ (V : VerticalTangentBundle S T p hp) (y : N),
      IsClosed (fiber p y) ∧
      (IsProper p → IsCompact (fiber p y)) ∧
      ((fiber p y).Nonempty → (m - n) + n = m) ∧
      ∃ R : SmoothManifold (m - n) a (fiber p y),
        IsSmoothEmbedding R S Subtype.val ∧
        intrinsicBoundary R = Subtype.val ⁻¹' intrinsicBoundary S ∧
        (m = n → intrinsicBoundary R = ∅) ∧
        HasFiberSmoothnessTest.{u,u,w} S p y R ∧
        Nonempty (FiberTangentIdentification S T p hp V y R)

end Specs.Geo06.BoundarySubmersionFibers
