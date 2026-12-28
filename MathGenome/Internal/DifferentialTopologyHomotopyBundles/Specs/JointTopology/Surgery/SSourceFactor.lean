import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDifferentRank
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C1_8

namespace JointTopology.SourceFactor
open Whitney Control DifferentRank SmoothManifolds ModelData MapData FiniteRegularityData Filter Topology
noncomputable section
universe u v w z b t
variable {n m : ℕ} {k l : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n k M} {R : Manifold m l N}
  {A B : Stratum S} {P Q : Stratum R}

abbrev overlap (Q : Stratum R) (V : StratumTube.{u,b,t} P) : Set Q.carrier :=
  {y | y.val ∈ V.tube.domain}

abbrev baseMap (Q : Stratum R) (V : StratumTube.{u,b,t} P) (y : overlap Q V) :=
  retract V y.val.val

/-- Total representatives are used only on a neighborhood of x. -/
def LocalFactor (B : Stratum S) (g : M → N) (r : A.carrier → P.carrier)
    (U : StratumTube.{u,w,z} A) (V : StratumTube.{u,b,t} P)
    (W : StratumTube.{u,b,t} Q) (x : B.carrier) : Prop :=
  ∃ (D : Manifold Q.dim Q.kind (overlap Q V))
    (T : Manifold (Q.dim+A.dim) .euclidean (overlap Q V × A.carrier))
    (C : Manifold (Q.dim+A.dim-P.dim) .euclidean (FiberProduct.locus (baseMap Q V) r)),
    IsBoundaryless D ∧ IsSmoothEmbedding D Q.smooth Subtype.val ∧
    IsSmooth D P.smooth (baseMap Q V) ∧ Diagonal.Product D A.smooth T ∧
    IsBoundaryless C ∧ IsSmoothEmbedding C T Subtype.val ∧
    FiberProduct.tangentFormula D A.smooth P.smooth (baseMap Q V) r T C ∧
    IsSmooth C Q.smooth (fun p => p.val.1.val) ∧ IsSmooth C A.smooth (fun p => p.val.2) ∧
    ∃ F : M → FiberProduct.locus (baseMap Q V) r,
      (∀ᶠ p in 𝓝 x.val, p ∈ U.tube.domain ∧ g p ∈ V.tube.domain ∧ g p ∈ W.tube.domain ∧
        ManifoldContDiffAt ⊤ S.smoothStructure.val C.smoothStructure.val F p ∧
        (F p).val.1.val = retract W (g p) ∧ (F p).val.2 = retract U p ∧
        retract V (retract W (g p)).val = retract V (g p) ∧
        retract V (g p) = r (retract U p)) ∧
      ∃ d ∈ C.smoothStructure.val, F x.val ∈ d.source ∧
        Function.Surjective (chartDerivative (chart B x) d (F ∘ Subtype.val) x)

/-- Index just the finitely many higher pieces with strictly higher image.
Only the relevant instances of projection commutation and Thom's test are used. -/
def statement : Prop :=
  ∀ {n m : ℕ} {k l : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold n k M} {R : Manifold m l N} {ι : Type v} [Finite ι]
    (A : Stratum S) (P : Stratum R) (B : ι → Stratum S) (Q : ι → Stratum R)
    (g : M → N) (r : A.carrier → P.carrier) (s : ∀ i, (B i).carrier → (Q i).carrier),
    IsSmooth S R g → (∀ x, (r x).val = g x.val) → (∀ i x, (s i x).val = g x.val) →
    IsSmooth A.smooth P.smooth r → (∀ i, IsSmooth (B i).smooth (Q i).smooth (s i)) →
    MapClassData.IsSubmersion A.smooth P.smooth r →
    (∀ i, MapClassData.IsSubmersion (B i).smooth (Q i).smooth (s i)) →
    (∀ i (a : A.carrier), ∀ c ∈ S.smoothStructure.val, a.val ∈ c.source →
      ConditionAf c A (B i) P (Q i) r (s i) a) →
    ∀ (U : StratumTube.{u,w,z} A) (V : StratumTube.{u,b,t} P)
      (W : ∀ i, StratumTube.{u,b,t} (Q i)),
    Set.MapsTo g U.tube.domain V.tube.domain →
    (∀ p (h : p ∈ U.tube.domain) (q : g p ∈ V.tube.domain),
      g (U.tube.pi ⟨_,h⟩).val = (V.tube.pi ⟨_,q⟩).val) →
    (∀ i y (h : y ∈ V.tube.domain) (j : y ∈ (W i).tube.domain)
      (e : ((W i).tube.pi ⟨_,j⟩).val ∈ V.tube.domain),
      V.tube.pi ⟨_,e⟩ = V.tube.pi ⟨_,h⟩) →
    ∃ O : Set M, IsOpen O ∧ A.carrier ⊆ O ∧ O ⊆ U.tube.domain ∧
      ∀ i (x : (B i).carrier), x.val ∈ O →
        rankAt A (B i) P (Q i) r (s i) U V x ∧ LocalFactor (B i) g r U V (W i) x
end
end JointTopology.SourceFactor
