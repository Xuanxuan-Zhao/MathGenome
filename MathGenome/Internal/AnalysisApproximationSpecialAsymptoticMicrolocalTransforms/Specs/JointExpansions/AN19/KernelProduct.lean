import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ProductTransport
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.KernelPairing

noncomputable section
open TopologicalSpace JointAnalysis.AN07
open JointAnalysis.AN11.Expected (IsPullbackLimit ProductLimit wavefrontSetZeroValue)
open P102.U4 (SmoothChart SmoothCoefficient distributionMultiplier restrictDistribution)
namespace JointExpansions.AN19.KernelProduct

variable {n m : ℕ} {U : Opens (E n)} {V : Opens (E m)}

def projY (n m : ℕ) (z : E (n+m)) := (splitCoords n m z).2

def Exclusion (K : DistributionSpace (productOpen U V)) (u : DistributionSpace V) : Prop :=
  ∀ z η, (projY n m z, η) ∈ smoothWavefrontSet u →
    (z, concat (0 : E n) (-η)) ∉ smoothWavefrontSet K

def Graph (K : DistributionSpace (productOpen U V)) (u : DistributionSpace V)
    (v w : DistributionSpace (productOpen U V)) : Prop :=
  IsPullbackLimit (projY n m) u v ∧ ProductLimit K v w

def Expected.construct : Prop :=
  ∀ {n m : ℕ} {U : Opens (E n)} {V : Opens (E m)}
    (K : DistributionSpace (productOpen U V)) (u : DistributionSpace V), Exclusion K u →
    ∃ v w : DistributionSpace (productOpen U V), Graph K u v w ∧
      (∀ v' w', Graph K u v' w' → v' = v ∧ w' = w) ∧
      (∀ φ : TestSpace (productOpen U V), ∃ ψ : TestSpace V,
        (∀ y, ψ y = ∫ x : E n, φ (concat x y)) ∧ v φ = u ψ) ∧
      relativeSupport v = (productOpen U V : Set _) ∩ projY n m ⁻¹' relativeSupport u ∧
      (∀ z ζ, (z,ζ) ∈ smoothWavefrontSet v →
        ∃ η, (projY n m z,η) ∈ smoothWavefrontSet u ∧ concat (0 : E n) η = ζ) ∧
      ProductTransport.Compatible K v ∧
      relativeSupport w ⊆ relativeSupport K ∩ projY n m ⁻¹' relativeSupport u ∧
      ∀ z ζ, (z,ζ) ∈ smoothWavefrontSet w → ζ ≠ 0 ∧
        ∃ ξ η, (z,ξ) ∈ wavefrontSetZeroValue K ∧
          (projY n m z,η) ∈ wavefrontSetZeroValue u ∧ ξ + concat (0 : E n) η = ζ

/-- Overlap law for any pair of product charts. The coefficient on the
old overlap can in particular be the input density change expressed in
old coordinates. The scalar pullback of u needs no such factor. -/
def Expected.glue : Prop :=
  ∀ {n m : ℕ} {U U' : Opens (E n)} {V V' : Opens (E m)}
    {W W' : Opens (E (n+m))} {B B' : Opens (E m)}
    (i : W ≤ productOpen U V) (i' : W' ≤ productOpen U' V')
    (j : B ≤ V) (j' : B' ≤ V')
    (F : SmoothChart W W') (G : SmoothChart B B')
    (a : SmoothCoefficient ℂ W),
    Set.MapsTo (projY n m) W B → Set.MapsTo (projY n m) W' B' →
    (∀ z ∈ W', projY n m (F.toFun z) = G.toFun (projY n m z)) →
    ∀ (K v w : DistributionSpace (productOpen U V)) (u : DistributionSpace V)
      (K' v' w' : DistributionSpace (productOpen U' V')) (u' : DistributionSpace V'),
    Exclusion K u → Graph K u v w → Graph K' u' v' w' →
    restrictDistribution i' K' = (distributionMultiplier a (restrictDistribution i K)).comp F.testTransport →
    restrictDistribution j' u' = (restrictDistribution j u).comp G.testTransport →
    restrictDistribution i' v' = (restrictDistribution i v).comp F.testTransport ∧
    restrictDistribution i' w' = (distributionMultiplier a (restrictDistribution i w)).comp F.testTransport

end JointExpansions.AN19.KernelProduct
