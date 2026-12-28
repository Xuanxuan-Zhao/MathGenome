import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DNoMax
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DHandleBlock
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Flow
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DSard

namespace JointTopology.Escape
open SmoothManifolds MorseData HandleBlock HandleData TangentData TangentBundleData
  VectorFieldData BundleOperationsData MaximalFlowData Filter Topology Set
noncomputable section
universe u
variable {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold m a M} {h : M → ℝ}

structure Patch (S : Manifold m a M) (h : M → ℝ) (p : M) where
  k : ℕ
  l : ℕ
  dim : k + l = m
  pos : 0 < l
  model : LocalModel S h p k l
  U : Set M
  openU : IsOpen U
  center : p ∈ U
  sub : U ⊆ model.e.source

def Patch.plane {p : M} (P : Patch S h p) : Set M :=
  {x | x ∈ P.U ∧ (P.model.e x).2 = 0}

def bounded (h : M → ℝ) (F : CurveFamily M) : Set M :=
  {x | ∃ b, ∀ t : ℝ, 0 ≤ t → h (F.curve x t) ≤ b}

structure Ascent (S : Manifold m a M) (h : M → ℝ) where
  E : Manifold m .euclidean M
  same : IsDiffeomorphism S E id
  B : TangentBundleStructure E
  R : TangentRealization B
  g : BundleDefs.RiemannianMetric R
  grad : ∀ x, TangentSpace E x
  dh : letI := R.space.topology
       ∀ x, ∃ H : SmoothGerm E x, H.val = Germ.ofFun h ∧
    ∀ v : TangentSpace E x, g.form x (grad x) v = v.val H
  X : SmoothField B
  normalized : letI := R.space.topology
               ∀ x, X.val x = (1 + g.form x (grad x) (grad x))⁻¹ • grad x
  patch : ∀ p : {x // IsCritical S h x}, Patch S h p.val
  locallyFinite : LocallyFinite (fun p => (patch p).U)
  disjoint : Pairwise (fun p q => Disjoint (patch p).U (patch q).U)
  flat : letI := R.space.topology
         ∀ p, let P := patch p
    ∀ x ∈ P.U,
      ∃ (A : Fin P.k → SmoothGerm E x) (C : Fin P.l → SmoothGerm E x),
      (∀ i, (A i).val = Germ.ofFun (fun y => (P.model.e y).1 i)) ∧
      (∀ i, (C i).val = Germ.ofFun (fun y => (P.model.e y).2 i)) ∧
      ∀ v w : TangentSpace E x, g.form x v w =
        (∑ i, v.val (A i) * w.val (A i)) + ∑ i, v.val (C i) * w.val (C i)
  F : CurveFamily M
  maximal : IsMaximalFamily X F

def Conclusions (D : Ascent S h) : Prop :=
  (∀ x, (D.F.interval x).carrier = univ) ∧
  (∀ x t, ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ (d = 0 ↔ IsCritical S h (D.F.curve x t)) ∧
    HasDerivAt (fun s => h (D.F.curve x s)) d t) ∧
  (∀ x ∈ bounded h D.F, ∃ p : {x // IsCritical S h x},
    Tendsto (D.F.curve x) atTop (𝓝 p.val) ∧
    ∃ n : ℕ, D.F.curve x n ∈ (D.patch p).plane) ∧
  SardData.IsNull S (bounded h D.F) ∧
  ∀ x, SardData.IsNull S (range (D.F.curve x))

def escapeType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : Manifold m a M), IsBoundaryless S → 2 ≤ m → ¬ IsCompact (univ : Set M) →
    ∃ h : M → ℝ, IsMorse S h ∧ BddBelow (range h) ∧ IsProper h ∧
      (∀ r, IsCompact (sublevel h r)) ∧ (∀ x, ¬ IsLocalMax h x) ∧
      ∃ D : Ascent S h, Conclusions D
end
end JointTopology.Escape
