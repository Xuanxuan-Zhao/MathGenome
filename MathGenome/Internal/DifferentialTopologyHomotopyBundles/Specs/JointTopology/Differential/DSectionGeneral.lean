import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DSubbundles
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDoubles

noncomputable section
namespace JointTopology.SectionData
set_option maxHeartbeats 1500000
open SmoothManifolds ModelData BundleData BundleOperationsData Filter Topology
universe u
variable {m r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold m a M} {E : M → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  (D : SmoothVectorBundle S r M E)

/-- Surjectivity of the vertical derivative at every zero, in a local frame. -/
def Regular (s : ∀ x, E x) : Prop :=
  ∀ x, s x = 0 → ∃ i, x ∈ D.baseSet i ∧
    ∃ c ∈ S.smoothStructure.val, x ∈ c.source ∧
    ∃ F : Euclidean m → Euclidean r, ContDiffAt ℝ (⊤ : ℕ∞) F (c x).val ∧
      (fun y => F (c y).val) =ᶠ[𝓝 x] (fun y => (D.trivialization i ⟨y,s y⟩).2) ∧
      Function.Surjective (fderiv ℝ F (c x).val)

/-- Local product coordinates on the cylinder, with a smooth extension in
real time. The derivative here includes the time direction even on the ends. -/
def Cylinder (H : ℝ → ∀ x, E x) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, ∃ i, x ∈ D.baseSet i ∧
    ∃ c ∈ S.smoothStructure.val, x ∈ c.source ∧
    ∃ F : ℝ × Euclidean m → Euclidean r, ContDiffAt ℝ (⊤ : ℕ∞) F (t,(c x).val) ∧
      (fun z : ℝ × M => F (z.1,(c z.2).val)) =ᶠ[𝓝 (t,x)]
        (fun z => (D.trivialization i ⟨z.2,H z.1 z.2⟩).2) ∧
      (H t x = 0 → Function.Surjective (fderiv ℝ F (t,(c x).val)))

def Relative (p q : ∀ x, E x) (H : ℝ → ∀ x, E x) : Prop :=
  Cylinder D H ∧ (∃ δ : ℝ, 0 < δ ∧ (∀ t ≤ δ, H t = p) ∧ (∀ t ≥ 1-δ, H t = q)) ∧
  Regular D (H 0) ∧ Regular D (H 1) ∧
  {x | H 0 x = 0} = {x | p x = 0} ∧ {x | H 1 x = 0} = {x | q x = 0}

variable {N : Type u} [TopologicalSpace N] {T : Manifold (m+m) .euclidean N}
  {f : M → N} (B : NormalBundle S T f)

def normal :=
  letI := B.ambientRealization.space.topology
  letI := B.pullback.space.topology
  letI := B.quotient.topology
  (⟨B.quotient.topology,B.quotient.bundle⟩ :
    BundleSpace S ((m+m)-m) M (BundleDefs.NormalFiber B))

/-- A global Cartesian chart permits lifted copies of Euclidean space. -/
def project (e : TangentIndex T) (he : e.val.source = Set.univ)
    (w : Euclidean (m+m)) (x : M) : BundleDefs.NormalFiber B x :=
  (QuotientData.quotientProjection (E := fun p => TangentData.TangentSpace T (f p)) (fun p => LinearMap.range (B.differential p)) x)
    ((B.ambientTangent.fiberCoordinates.equiv e.val e.property (f x)
      (by rw [he]; trivial)).symm w)

def generalType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold (m+m) .euclidean N) (f : M → N),
    2 ≤ m → IsClosedManifold S → IsSmoothImmersion S T f →
    ∀ (B : NormalBundle S T f) (e : TangentIndex T) (he : e.val.source = Set.univ),
    letI := (normal B).topology
    let D := (normal B).bundle
    (∃ w, BundleDefs.IsSmoothSection D (project B e he w) ∧
      Regular D (project B e he w) ∧ {x | project B e he w x = 0}.Finite) ∧
    ∀ p q : BundleDefs.NormalSection B, Regular D p.val → Regular D q.val →
      ∃ (u ρ : ℝ → ℝ) (w : Euclidean (m+m)),
        ContDiff ℝ (⊤ : ℕ∞) u ∧ ContDiff ℝ (⊤ : ℕ∞) ρ ∧
        (∀ t, u t ∈ Set.Icc (0 : ℝ) 1 ∧ ρ t = u t * (1-u t)) ∧
        (∃ δ : ℝ, 0 < δ ∧ (∀ t ≤ δ, u t = 0) ∧ (∀ t ≥ 1-δ, u t = 1)) ∧
        Relative D p.val q.val (fun t x =>
          (1-u t) • p.val x + u t • q.val x + ρ t • project B e he w x)
end JointTopology.SectionData
