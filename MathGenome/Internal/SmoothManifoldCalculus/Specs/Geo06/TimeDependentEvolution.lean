import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.Evolution

/-! The maximal evolution assertion of GEO-06 C03.06. The time coordinate
of every solution interval is absolute. We use the shared intrinsic tangent
spaces with Euclidean charts for a boundaryless manifold. -/
namespace Specs.Geo06.TimeDependentEvolution

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.EvolutionData Set

universe u

/-- Existence over all permitted initial time–state points. -/
def maximal_family_existsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (B : TangentBundleStructure S)
    (J : Set ℝ), IsOpen J → OrdConnected J →
    ∀ (Ω : Set (ℝ × M)), IsOpen Ω → (∀ z ∈ Ω, z.1 ∈ J) →
    ∀ X : SmoothTimeDependentField B Ω,
      ∃ F : EvolutionFamily Ω, IsMaximalFamily X F

/-- Uniqueness of the maximal intervals and of the states on those intervals. -/
def maximal_uniqueType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (B : TangentBundleStructure S)
    (Ω : Set (ℝ × M)) (X : SmoothTimeDependentField B Ω)
    (F G : EvolutionFamily Ω), IsMaximalFamily X F → IsMaximalFamily X G →
    ∀ z, (F.interval z).carrier = (G.interval z).carrier ∧
      EqOn (F.curve z) (G.curve z) (F.interval z).carrier

/-- Openness and smoothness are joint in terminal time, initial time and state. -/
def domain_open_smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (B : TangentBundleStructure S)
    (Ω : Set (ℝ × M)), IsOpen Ω →
    ∀ (X : SmoothTimeDependentField B Ω) (F : EvolutionFamily Ω), IsMaximalFamily X F →
      IsOpen (evolutionDomain F) ∧
      (∀ z : Ω, (z.val.1, z.val) ∈ evolutionDomain F) ∧
      ∀ q ∈ evolutionDomain F, EvolutionSmoothAt S F q

/-- Restarting preserves the absolute interval and translates the elapsed interval. -/
def restartType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (B : TangentBundleStructure S)
    (Ω : Set (ℝ × M)) (X : SmoothTimeDependentField B Ω)
    (F : EvolutionFamily Ω), IsMaximalFamily X F → HasRestartLaw F

/-- The two fixed-time maps are inverse diffeomorphisms on their actual domains. -/
def time_diffeomorphType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (B : TangentBundleStructure S)
    (Ω : Set (ℝ × M)), IsOpen Ω →
    ∀ (X : SmoothTimeDependentField B Ω) (F : EvolutionFamily Ω), IsMaximalFamily X F →
      HasTimeDiffeomorphs S F

/-- A maximal family includes its initial values, graph condition and equation,
and compares with every solution through the same initial data. -/
def evolution_existsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (B : TangentBundleStructure S)
    (J : Set ℝ), IsOpen J → OrdConnected J →
    ∀ (Ω : Set (ℝ × M)), IsOpen Ω → (∀ z ∈ Ω, z.1 ∈ J) →
    ∀ X : SmoothTimeDependentField B Ω,
    ∃ F : EvolutionFamily Ω, IsMaximalFamily X F ∧
      IsOpen (evolutionDomain F) ∧
      (∀ z : Ω, (z.val.1, z.val) ∈ evolutionDomain F) ∧
      (∀ q ∈ evolutionDomain F, EvolutionSmoothAt S F q) ∧
      HasRestartLaw F ∧ HasTimeDiffeomorphs S F ∧
      ∀ G : EvolutionFamily Ω, IsMaximalFamily X G →
        evolutionDomain G = evolutionDomain F ∧ EqOn (evolution G) (evolution F) (evolutionDomain F)

/-- On any intrinsically boundaryless manifold, the same state space and
smooth structure admit Euclidean charts. The smooth identity maps express
equivalence of the presentations, so the result in those charts applies to
every smooth field along the state projection. -/
def evolution_exists_on_boundarylessType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M), intrinsicBoundary S = ∅ →
    ∃ E : SmoothManifold n .euclidean M,
      IsSmoothMap S E id ∧ IsSmoothMap E S id ∧ Nonempty (TangentBundleStructure E) ∧
      ∀ (B : TangentBundleStructure E)
        (J : Set ℝ), IsOpen J → OrdConnected J →
        ∀ (Ω : Set (ℝ × M)), IsOpen Ω → (∀ z ∈ Ω, z.1 ∈ J) →
        ∀ X : SmoothTimeDependentField B Ω,
        ∃ F : EvolutionFamily Ω, IsMaximalFamily X F ∧
          IsOpen (evolutionDomain F) ∧
          (∀ z : Ω, (z.val.1, z.val) ∈ evolutionDomain F) ∧
          (∀ q ∈ evolutionDomain F, EvolutionSmoothAt E F q) ∧
          HasRestartLaw F ∧ HasTimeDiffeomorphs E F ∧
          ∀ G : EvolutionFamily Ω, IsMaximalFamily X G →
            evolutionDomain G = evolutionDomain F ∧
              EqOn (evolution G) (evolution F) (evolutionDomain F)

end Specs.Geo06.TimeDependentEvolution
