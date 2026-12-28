import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_20
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SAffineLift

namespace JointTopology.OverStep
open Whitney Control ControlOver AmbientTubes DifferentRank SourceRank SmoothManifolds
  ModelData FiniteRegularityData BundleData Set Filter Topology
noncomputable section
universe u v w z a b c d
variable {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n k M} {R : Manifold m l N}
  {X : Set M} {Y : Set N} {ι : Type w} {κ : Type z}
  {D : Stratification S X ι} {E : Stratification R Y κ}
  {g : X → Y} (G : Along D E g)
  (U : FullSystem.{u,w,a,b} D) (T : FullSystem.{v,z,c,d} E)
  (ξ : Fields E) (η : Fields D)

def Push (j : ι) (x : (D.piece j).carrier) (v : Tangent (D.piece j).smooth x) : Prop :=
  ∀ e, ∀ ae : e ∈ (D.piece j).smooth.smoothStructure.val,
  ∀ f, ∀ af : f ∈ (E.piece (G.star j)).smooth.smoothStructure.val,
  ∀ (he : x ∈ e.source) (hf : G.restr j x ∈ f.source),
    ∃ u, tangentClass _ x e ae he u = v ∧
      tangentClass _ _ f af hf (chartDerivative e f (G.restr j) x u) =
        ξ (G.star j) (G.restr j x)

def EqAt (i j : ι) (x : (D.piece j).carrier) (v : Tangent (D.piece j).smooth x) : Prop :=
  ∃ h : x.val ∈ (allTubes D U i).tube.domain,
    PairDerivative (B := D.piece j) (allTubes D U i) x h fun L src tgt =>
      ∃ u, src u = v ∧ tgt (L u).1 = η i ((allTubes D U i).tube.pi ⟨_,h⟩) ∧
        (G.star i = G.star j → (L u).2 = 0)

def Prior (r : ℕ) (O : ι → Set M) : Prop :=
  (∀ i, IsOpen (O i) ∧ (D.piece i).carrier ⊆ O i) ∧
  ∀ j, (D.piece j).dim < r →
    SmoothField (D.piece j).smooth (η j) ∧ (∀ x, Push G ξ j x (η j x)) ∧
    ∀ i, Incident X (D.piece i) (D.piece j) →
      ∀ x : (D.piece j).carrier, x.val ∈ O i → EqAt G U η i j x (η j x)

def Target (V : κ → Set N) : Prop :=
  (∀ i, SmoothField (E.piece i).smooth (ξ i)) ∧
  ∀ i, IsOpen (V i) ∧ (E.piece i).carrier ⊆ V i ∧
    ∃ sub : V i ⊆ (allTubes E T i).tube.domain,
    ∀ j, Incident Y (E.piece i) (E.piece j) →
      ∀ (x : (E.piece j).carrier) (h : x.val ∈ V i),
      PairDerivative (B := E.piece j) (allTubes E T i) x (sub h) fun L src tgt =>
        ∃ v, src v = ξ j x ∧ tgt (L v).1 = ξ i ((allTubes E T i).tube.pi ⟨_,sub h⟩) ∧
          (L v).2 = 0

def Buffers (f : M → N) (O : ι → Set M) (V : κ → Set N) (W C : ι → Set M) : Prop :=
  (∀ i, IsOpen (W i) ∧ W i ⊆ O i ∧ W i ⊆ (allTubes D U i).tube.domain ∧
    MapsTo f (W i) (V (G.star i)) ∧ (D.piece i).carrier ⊆ interior (C i) ∧
    C i ⊆ W i ∧ closure (C i) \ (closure (D.piece i).carrier \ (D.piece i).carrier) ⊆ C i) ∧
  ∀ i j, (i ≠ j → ¬ Incident X (D.piece i) (D.piece j) →
    Disjoint (W i) (closure (D.piece j).carrier) ∧
    (¬ Incident X (D.piece j) (D.piece i) → Disjoint (W i) (W j))) ∧
  (Incident X (D.piece i) (D.piece j) →
    (∀ x ∈ C i ∩ C j, (retract (allTubes D U j) x).val ∈ W i) ∧
    ∀ x : (D.piece j).carrier, x.val ∈ W i →
      rankAt (D.piece i) (D.piece j) (E.piece (G.star i)) (E.piece (G.star j))
        (G.restr i) (G.restr j) (allTubes D U i) (allTubes E T (G.star i)) x ∧
      (G.star i = G.star j →
      radialRankAt (D.piece i) (D.piece j) (E.piece (G.star i)) (E.piece (G.star j))
        (G.restr i) (G.restr j) (allTubes D U i) (allTubes E T (G.star i)) x))

def Patch (C : ι → Set M) (j : ι) (x : (D.piece j).carrier) : Prop :=
  ∃ e ∈ (D.piece j).smooth.smoothStructure.val,
    ∃ P : Set (D.piece j).carrier, IsOpen P ∧ x ∈ P ∧
    ∃ s : (D.piece j).carrier → Euclidean (D.piece j).dim,
      SmoothOnBase (D.piece j).smooth s P ∧
      ∀ y ∈ P, ∃ h : y ∈ e.source, ∃ ae : e ∈ (D.piece j).smooth.smoothStructure.val,
        let v := tangentClass _ y e ae h (s y)
        Push G ξ j y v ∧ ∀ i, (D.piece i).dim < (D.piece j).dim →
          (x.val ∈ C i → EqAt G U η i j y v) ∧ (x.val ∉ C i → y.val ∉ C i)

def statement : Prop :=
  ∀ {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold n k M} {R : Manifold m l N}
    {X : Set M} {Y : Set N} {ι : Type w} {κ : Type z} [Finite ι] [Finite κ]
    (D : Stratification S X ι) (E : Stratification R Y κ)
    (f : M → N) (hf : MapsTo f X Y) (G : Along D E (MapsTo.restrict f X Y hf))
    (U : FullSystem.{u,w,a,b} D) (T : FullSystem.{v,z,c,d} E),
    Continuous f → IsWhitney D → CompatibleOver D E U T G →
    (∀ i, MapClassData.IsSubmersion (D.piece i).smooth (E.piece (G.star i)).smooth (G.restr i)) →
    (∀ i j, Incident X (D.piece i) (D.piece j) →
      ∀ x : (D.piece i).carrier, ∀ e ∈ S.smoothStructure.val, x.val ∈ e.source →
      ConditionAf e (D.piece i) (D.piece j) (E.piece (G.star i)) (E.piece (G.star j))
        (G.restr i) (G.restr j) x) →
    ∀ (ξ : Fields E) (η : Fields D) (r : ℕ) (O : ι → Set M) (V : κ → Set N),
      Target T ξ V → Prior G U ξ η r O →
      ∃ W C, Buffers G U T f O V W C ∧
        ∀ j, (D.piece j).dim = r → ∀ x, Patch G U ξ η C j x
end
end JointTopology.OverStep
