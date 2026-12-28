import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch08.DistributionTests
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BForms
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLieAtlas
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.MaurerForm
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.Exponential

open scoped Manifold ContDiff
open SmoothManifolds.ModelData Specs.Geo0702.Core.Principal
open GeoEleven.GenomeAtlas GeoEleven.GenomeTangent
open Specs.GeoEleven.MaurerForm Specs.GeoEleven.Exponential
namespace JointTopology.Bundles.BMaurer
noncomputable section
universe u
local notation "TS" => SmoothManifolds.TangentData.TangentSpace
variable {n d : ℕ} {G M P : Type u} [Group G] [TopologicalSpace G]
  [TopologicalSpace M] [TopologicalSpace P] {L : Manifold d .euclidean G}
  {S : Manifold n .euclidean M} {H : LieStructure L}
  (B : SmoothData.SmoothPrincipalBundle S L H P)

def vertical (p : P) := LinearMap.ker (SmoothManifolds.differential
  B.totalManifold S B.proj B.smooth_proj p)

def verticalType : Prop :=
  ∀ {n d : ℕ} {G M P : Type u} [Group G] [TopologicalSpace G]
  [TopologicalSpace M] [TopologicalSpace P] {L : Manifold d .euclidean G}
  {S : Manifold n .euclidean M} {H : LieStructure L}
  (B : SmoothData.SmoothPrincipalBundle S L H P),
  ∀ p, Function.Injective (principalFundamental B p) ∧
    LinearMap.range (principalFundamental B p) = vertical B p

/-- Smoothness of the projection along C tested in the global vertical
frame. Its coefficients are smooth scalar one-forms. -/
def smoothComplement (C : ∀ p, Submodule ℝ (TS B.totalManifold p)) : Prop :=
  (∀ p, IsCompl (vertical B p) (C p)) ∧
  ∃ α : PrincipalForm B 1, ∀ p v,
    v - principalFundamental B p (principalOneForm B α p v) ∈ C p

def invariant (C : ∀ p, Submodule ℝ (TS B.totalManifold p)) : Prop :=
  ∀ p g v, v ∈ C p → principalRightDifferential B g p v ∈ C (B.action.act p g)

def horizontalType : Prop :=
  ∀ {n d : ℕ} {G M P : Type u} [Group G] [TopologicalSpace G]
  [TopologicalSpace M] [TopologicalSpace P] {L : Manifold d .euclidean G}
  {S : Manifold n .euclidean M} {H : LieStructure L}
  (B : SmoothData.SmoothPrincipalBundle S L H P),
  (∀ conn : PrincipalConnection B, smoothComplement B (horizontalSpace B conn) ∧
    invariant B (horizontalSpace B conn)) ∧
  ∀ C, smoothComplement B C → invariant B C →
    ∃ conn : PrincipalConnection B, horizontalSpace B conn = C ∧
      ∀ p v ξ, principalOneForm B conn.form p v = ξ ↔ v - principalFundamental B p ξ ∈ C p

def distributionType : Prop :=
  ∀ {n d : ℕ} {G M P : Type u} [Group G] [TopologicalSpace G]
  [TopologicalSpace M] [TopologicalSpace P] {L : Manifold d .euclidean G}
  {S : Manifold n .euclidean M} {H : LieStructure L}
  (B : SmoothData.SmoothPrincipalBundle S L H P),
  let K := Specs.Geo0702.Euler.ExteriorCalculus.cotangentValue B.totalManifold
  (∀ conn : PrincipalConnection B,
    ∃ D : SmoothManifolds.DistributionData.SmoothDistribution K n,
      D.fiber = horizontalSpace B conn) ∧
  ∀ D : SmoothManifolds.DistributionData.SmoothDistribution K n,
    (∀ p, IsCompl (vertical B p) (D.fiber p)) → smoothComplement B D.fiber

section Atlas

def groupType : Prop :=
  ∀ {d : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
   {L : Manifold d .euclidean G} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
 (H : LieStructure L) (a : E ≃L[ℝ] Euclidean d)
    (K : ∀ g : G, TangentSpace 𝓘(ℝ, E) g ≃ₗ[ℝ] TS L g),
  Matches a L → (∀ g, Evaluates g (K g)) →
  let θ (g : G) (v : TangentSpace 𝓘(ℝ, E) g) := K 1 (maurerFormValue (E := E) g (fun _ => v))
  Specs.GeoEleven.Forms.IsSmoothValue 𝓘(ℝ, E) (maurerFormValue (G := G)) ∧
  (∀ g v, θ g v =
    (show g⁻¹ * g = 1 by simp) ▸
      (SmoothManifolds.differential L L (fun x => g⁻¹ * x)
        (SmoothManifolds.LieBrackets.left_translation_smooth H g⁻¹) g (K g v))) ∧
  (∀ g h u, θ (g*h) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x => x*h) g u) =
    principalAdjoint H h⁻¹ (θ g u)) ∧
  (∀ g h (u : TangentSpace 𝓘(ℝ, E) g) (v : TangentSpace 𝓘(ℝ, E) h),
    θ (g*h) (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun z : G × G => z.1*z.2) (g,h) (u,v)) =
      principalAdjoint H h⁻¹ (θ g u) + θ h v) ∧
  (letI := FiniteDimensional.complete ℝ E
   ∃ A : G →* (E →L[ℝ] E)ˣ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞ A ∧
     (∀ g (v : TangentSpace 𝓘(ℝ, E) (1 : G)), K 1 ((A g : E →L[ℝ] E) v) =
        principalAdjoint H g (K 1 v)) ∧
     ∀ X Y : GroupLieAlgebra 𝓘(ℝ, E) G,
       K 1 ((show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) A (1 : G) X) Y) =
         principalLieBracket H (K 1 X) (K 1 Y))

def orbitType : Prop :=
  ∀ {n d : ℕ} {G M P : Type u} [Group G] [TopologicalSpace G]
  [TopologicalSpace M] [TopologicalSpace P] {L : Manifold d .euclidean G}
  {S : Manifold n .euclidean M} {H : LieStructure L}
  (B : SmoothData.SmoothPrincipalBundle S L H P) {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [T2Space P] [SecondCountableTopology P] [ChartedSpace F P] [IsManifold 𝓘(ℝ, F) ∞ P]
  (a : E ≃L[ℝ] Euclidean d) (b : F ≃L[ℝ] Euclidean (n+d))
    (K : ∀ g : G, TangentSpace 𝓘(ℝ, E) g ≃ₗ[ℝ] TS L g)
    (D : ∀ p : P, TangentSpace 𝓘(ℝ, F) p ≃ₗ[ℝ] TS B.totalManifold p),
  Matches a L → Matches b B.totalManifold → (∀ g, Evaluates g (K g)) →
  (∀ p, Evaluates p (D p)) →
  ∀ X : TangentSpace 𝓘(ℝ, E) (1 : G),
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞ (fun p : P => (⟨p,
      (D p).symm (principalFundamental B p (K 1 X))⟩ : TangentBundle 𝓘(ℝ, F) P)) ∧
    ∀ p, let c := fun t : ℝ => B.action.act p (expValue (t • X))
         c 0 = p ∧ ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ c ∧
          D p (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) c 0 (1 : ℝ)) = principalFundamental B p (K 1 X)
end Atlas
end
end JointTopology.Bundles.BMaurer
