import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SAmbientTubes
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STubeProblem

namespace JointTopology.TargetStage
open Whitney Control SmoothManifolds ModelData AmbientTubes TubeData
noncomputable section
universe u v w z t
variable {n m : ℕ} {k l : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {X : Set M} {ι : Type v}
  {P : Type t} [TopologicalSpace P]

def below (D : Stratification S X ι) (d : ℕ) : Set ι :=
  {i | (D.piece i).dim < d}

def Shrinks {A : Stratum S} (q r : StratumTube.{u,w,z} A) : Prop :=
  q.tube.domain ⊆ r.tube.domain ∧
  ∀ y : q.tube.domain, ∀ h : y.val ∈ r.tube.domain,
    q.tube.pi y = r.tube.pi ⟨y.val,h⟩ ∧ q.tube.rho y = r.tube.rho ⟨y.val,h⟩

def base (Q : Manifold m l P) (hq : IsBoundaryless Q) (f : M → P)
    (hf : IsSmooth S Q f) : LocalMap S :=
  ⟨P, m, l, Q, hq, Set.univ, isOpen_univ, fun y => f y.val,
    fun y => ⟨f,hf y.val,fun _ => rfl⟩⟩

/-- The real coordinate is represented in ℝ¹. -/
def pair {A : Stratum S} (q : StratumTube.{u,w,z} A) (y : q.tube.domain) :
    A.carrier × Euclidean 1 := (q.tube.pi y, fun _ => q.tube.rho y)

def IsPair {A : Stratum S} (q : StratumTube.{u,w,z} A) (G : LocalMap.{u,u} S) : Prop :=
  ∃ (R : Manifold (A.dim + 1) .euclidean (A.carrier × Euclidean 1))
    (hr : IsBoundaryless R) (hs : SmoothOnOpen S R q.tube.domain (pair q)),
    G = ⟨_, _, _, R, hr, q.tube.domain, q.tube.open_domain, pair q, hs⟩

def stageSpec : Prop :=
  ∀ {n m : ℕ} {k l : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {X : Set M} {ι : Type v} [Finite ι]
    (D : Stratification S X ι), IsClosed X → IsWhitney D →
    ∀ {P : Type t} [TopologicalSpace P] (Q : Manifold m l P) (hq : IsBoundaryless Q)
      (f : M → P) (hf : IsSmooth S Q f),
    (∀ i, MapClassData.IsSubmersion (D.piece i).smooth Q (fun x => f x.val)) →
    ∀ (d : ℕ) (T : PartialSystem.{u,v,w,z} D (below D d)),
    Preserves D T f → ProjectionCommutes D T → RadiusCommutes D T →
    ∃ (U : PartialSystem.{u,v,w,z} D (below D d)) (C : below D d → Set M)
      (G : below D d → LocalMap.{u,u} S),
      (∀ i hi, Shrinks (U i hi) (T i hi)) ∧
      Preserves D U f ∧ ProjectionCommutes D U ∧ RadiusCommutes D U ∧
      Incidence D U ∧ Rank D U ∧
      (∀ i : below D d, (D.piece i).carrier ⊆ interior (C i) ∧
        C i ⊆ (U i i.property).tube.domain ∧ IsPair (U i i.property) (G i)) ∧
      (∀ i j : below D d, i ≠ j → ∀ x ∈ C i ∩ C j,
        Incident X (D.piece i) (D.piece j) ∨ Incident X (D.piece j) (D.piece i)) ∧
      (∀ i j : below D d, Incident X (D.piece i) (D.piece j) →
        ∀ y : (U j j.property).tube.domain, y.val ∈ C i ∩ C j →
          ((U j j.property).tube.pi y).val ∈ (U i i.property).tube.domain) ∧
      ∀ s, (D.piece s).dim = d →
        ∃ p : TubeProblem.{u,u,t,0,u,v} (D.piece s).smooth S Subtype.val (below D d),
          p.H = base Q hq f hf ∧ p.C = C ∧ p.constraint = G

end
end JointTopology.TargetStage
