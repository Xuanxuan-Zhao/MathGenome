import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DSmoothBundle

/-! Chapter 8, tubes. The embedding need not be closed. Both maps have
open domains, so even an empty center needs no global retraction. -/
namespace JointTopology.TubeData
open SmoothManifolds ModelData MapData BundleData BundleMetricData Bundle
noncomputable section
universe u v w z

variable {n m r : ℕ} {a b : ModelKind}
  {A : Type u} {M : Type v} [TopologicalSpace A] [TopologicalSpace M]
  {S : Manifold n a A} {T : Manifold m b M}
  {ι : Type w} {E : A → Type z}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

/-- At each point test smoothness of a representative on the ambient
space. Its values outside the open domain are irrelevant and may be
filled in with the value at the test point. -/
def SmoothOnOpen (X : Manifold n a A) (Y : Manifold m b M)
    (U : Set A) (f : U → M) : Prop :=
  ∀ x : U, ∃ F : A → M, ManifoldContDiffAt ⊤ X.smoothStructure.val
    Y.smoothStructure.val F x.val ∧ ∀ y : U, F y.val = f y

def normSq (g : SmoothFiberMetric B) (p : TotalSpace (Euclidean r) E) : ℝ :=
  g.form p.proj p.2 p.2

def disk (g : SmoothFiberMetric B) (s : A → ℝ) : Set (TotalSpace (Euclidean r) E) :=
  {p | normSq g p < (s p.proj)^2}

structure Tube (X : Manifold n a A) (Y : Manifold m b M) (i : A → M)
    {D : SmoothVectorBundle X r ι E} (g : SmoothFiberMetric D) where
  center : IsBoundaryless X
  ambient : IsBoundaryless Y
  embedded : IsSmoothEmbedding X Y i
  radius : A → ℝ
  positive : ∀ x, 0 < radius x
  open_disk : IsOpen (disk g radius)
  domain : Set M
  open_domain : IsOpen domain
  chart : disk g radius ≃ₜ domain
  forward : SmoothOnOpen D.totalManifold Y (disk g radius) (fun p => (chart p).val)
  backward : SmoothOnOpen Y D.totalManifold domain (fun y => (chart.symm y).val)
  zero : ∀ x, ∀ h : (⟨x, 0⟩ : TotalSpace (Euclidean r) E) ∈ disk g radius,
    (chart ⟨⟨x, 0⟩, h⟩).val = i x

variable {i : A → M} {g : SmoothFiberMetric B} (t : Tube S T i g)

def Tube.pi (y : t.domain) : A := (t.chart.symm y).val.proj

def Tube.rho (y : t.domain) : ℝ := normSq g (t.chart.symm y).val

def containsCenter : Prop :=
  ∀ {n m r : ℕ} {a b : ModelKind}
    {A : Type u} {M : Type v} [TopologicalSpace A] [TopologicalSpace M]
    {S : Manifold n a A} {T : Manifold m b M}
    {ι : Type w} {E : A → Type z}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} {i : A → M} {g : SmoothFiberMetric B}
    (t : Tube S T i g), Set.range i ⊆ t.domain ∧
    ∀ x, ∀ h : i x ∈ t.domain, t.pi ⟨i x,h⟩ = x ∧ t.rho ⟨i x,h⟩ = 0

/-- Restrict to any smaller open disk, with the actual inverse coordinates
unchanged and the domain cut out by the new radial inequality. -/
def restriction : Prop :=
  ∀ {n m r : ℕ} {a b : ModelKind}
    {A : Type u} {M : Type v} [TopologicalSpace A] [TopologicalSpace M]
    {S : Manifold n a A} {T : Manifold m b M}
    {ι : Type w} {E : A → Type z}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} {i : A → M} {g : SmoothFiberMetric B}
    (t : Tube S T i g) (s : A → ℝ), (∀ x, 0 < s x) → s ≤ t.radius →
    IsOpen (disk g s) →
    ∃ q : Tube S T i g, q.radius = s ∧
      (∀ y : M, y ∈ q.domain ↔ ∃ h : y ∈ t.domain,
        t.rho ⟨y,h⟩ < (s (t.pi ⟨y,h⟩))^2) ∧
      ∀ (y : q.domain) (h : y.val ∈ t.domain),
        (q.chart.symm y).val = (t.chart.symm ⟨y.val,h⟩).val ∧
        q.pi y = t.pi ⟨y.val,h⟩ ∧ q.rho y = t.rho ⟨y.val,h⟩

end
end JointTopology.TubeData

namespace JointTopology.TubeContracts
noncomputable section
universe u v w z
def SmoothOnOpenType := type_of% (@TubeData.SmoothOnOpen.{u,v})
def SmoothOnOpenValue : SmoothOnOpenType.{u,v} := @TubeData.SmoothOnOpen.{u,v}
def normSqType := type_of% (@TubeData.normSq.{u,w,z})
def normSqValue : normSqType.{u,w,z} := @TubeData.normSq.{u,w,z}
def diskType := type_of% (@TubeData.disk.{u,w,z})
def diskValue : diskType.{u,w,z} := @TubeData.disk.{u,w,z}
def TubeType := type_of% (@TubeData.Tube.{u,v,w,z})
def TubeValue : TubeType.{u,v,w,z} := @TubeData.Tube.{u,v,w,z}
def piType := type_of% (@TubeData.Tube.pi.{u,v,w,z})
def piValue : piType.{u,v,w,z} := @TubeData.Tube.pi.{u,v,w,z}
def rhoType := type_of% (@TubeData.Tube.rho.{u,v,w,z})
def rhoValue : rhoType.{u,v,w,z} := @TubeData.Tube.rho.{u,v,w,z}
end
end JointTopology.TubeContracts
