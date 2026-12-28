import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSourceFactor
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STubeProblem
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_A1

namespace JointTopology.SourceStage
open Whitney Control AmbientTubes TubeData SmoothManifolds ModelData MapData DifferentRank
noncomputable section
universe u v r w z b t
variable {n m : ℕ} {k l : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n k M} {R : Manifold m l N}
  {X : Set M} {Y : Set N} {ι : Type v} {κ : Type r}

def localMap (S : Manifold n k M) (R : Manifold m l N) (h : IsBoundaryless R)
    (O : Set M) (ho : IsOpen O) (f : M → N)
    (hf : ∀ x ∈ O, ManifoldContDiffAt ⊤ S.smoothStructure.val R.smoothStructure.val f x) :
    LocalMap.{u,u} S :=
  ⟨N,m,l,R,h,O,ho,fun x => f x.val,fun x => ⟨f,hf _ x.property,fun _ => rfl⟩⟩

def radius {A : Stratum S} (U : StratumTube.{u,w,z} A) (x : M) : ℝ := by
  classical
  exact if h : x ∈ U.tube.domain then U.tube.rho ⟨_,h⟩ else 0

def Constraint {A : Stratum S} (U : StratumTube.{u,w,z} A) (same : Prop)
    (O : Set M) (L : LocalMap.{u,u} S) : Prop :=
  (same → ∃ (P : Manifold (A.dim+1) .euclidean (A.carrier × ℝ)), ∃ h ho hf,
    L = localMap S P h O ho (fun x => (retract U x, radius U x)) hf) ∧
  (¬ same → ∃ ho hf, L = localMap S A.smooth A.noBoundary O ho (retract U) hf)

def statement : Prop :=
  ∀ {n m : ℕ} {k l : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold n k M} {R : Manifold m l N}
    {X : Set M} {Y : Set N} {ι : Type v} {κ : Type r} [Finite ι] [Finite κ]
    (D : Stratification S X ι) (E : Stratification R Y κ)
    (g : M → N) (a : ι → κ) (s : ∀ i, (D.piece i).carrier → (E.piece (a i)).carrier),
    IsClosed X → IsWhitney D → IsSmooth S R g →
    (∀ i x, (s i x).val = g x.val) →
    (∀ i, IsSmooth (D.piece i).smooth (E.piece (a i)).smooth (s i)) →
    (∀ i, MapClassData.IsSubmersion (D.piece i).smooth (E.piece (a i)).smooth (s i)) →
    (∀ i j, Incident X (D.piece i) (D.piece j) →
      ∀ x : (D.piece i).carrier, ∀ c ∈ S.smoothStructure.val, x.val ∈ c.source →
        ConditionAf c (D.piece i) (D.piece j) (E.piece (a i)) (E.piece (a j)) (s i) (s j) x) →
    ∀ (T : FullSystem.{u,r,b,t} E), ProjectionCommutes E T →
    ∀ (d : ℕ) (I : Set ι), (∀ i, i ∈ I ↔ (D.piece i).dim < d) →
    ∀ (U : ∀ i : I, StratumTube.{u,w,z} (D.piece i)),
    (∀ i, Set.MapsTo g (U i).tube.domain (allTubes E T (a i)).tube.domain) →
    (∀ i x, x ∈ (U i).tube.domain →
      g (retract (U i) x).val = (retract (allTubes E T (a i)) (g x)).val) →
    (∀ i j : I, Incident X (D.piece i) (D.piece j) →
      ∀ x, x ∈ (U i).tube.domain → x ∈ (U j).tube.domain →
      (retract (U j) x).val ∈ (U i).tube.domain →
      retract (U i) (retract (U j) x).val = retract (U i) x ∧
      (a i = a j → radius (U i) (retract (U j) x).val = radius (U i) x)) →
    ∃ O C : I → Set M,
      (∀ i, IsOpen (O i) ∧ O i ⊆ (U i).tube.domain ∧
        (D.piece i).carrier ⊆ interior (C i) ∧ C i ⊆ O i ∧
        closure (C i) \ (closure (D.piece i).carrier \ (D.piece i).carrier) ⊆ C i ∧
        ∀ j, i.val ≠ j → ¬ Incident X (D.piece i) (D.piece j) →
          Disjoint (O i) (D.piece j).carrier) ∧
      (∀ i j : I, i ≠ j → ¬ Incident X (D.piece i) (D.piece j) →
        ¬ Incident X (D.piece j) (D.piece i) → Disjoint (O i) (O j)) ∧
      (∀ i j : I, Incident X (D.piece i) (D.piece j) →
        ∀ x ∈ C i ∩ C j, (retract (U j) x).val ∈ O i) ∧
      (∀ i : I, ∀ j, Incident X (D.piece i) (D.piece j) →
        ∀ x : (D.piece j).carrier, x.val ∈ O i →
          (a i = a j → ∃ h, TubeSubmersionAt (D.piece i) (D.piece j) (U i).tube x h) ∧
          (a i ≠ a j → rankAt _ _ _ _ (s i) (s j) (U i) (allTubes E T (a i)) x)) ∧
      ∀ j, (D.piece j).dim = d →
        let J := {i : I // Incident X (D.piece i) (D.piece j)}
        ∃ P : TubeProblem.{u,u,u,u,u,v} (D.piece j).smooth S Subtype.val J,
          (∃ ho hf, P.H = localMap S (E.piece (a j)).smooth (E.piece (a j)).noBoundary
            (g ⁻¹' (allTubes E T (a j)).tube.domain) ho (retract (allTubes E T (a j)) ∘ g) hf) ∧
          ∀ i : J, P.C i = C i.val ∧
            Constraint (U i.val) (a i.val = a j) (O i.val) (P.constraint i)
end
end JointTopology.SourceStage
