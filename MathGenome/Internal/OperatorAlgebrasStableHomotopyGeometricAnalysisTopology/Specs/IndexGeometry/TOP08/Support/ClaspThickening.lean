import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Clasp

noncomputable section
open scoped Manifold ContDiff Topology
open Filter
namespace IndexGeometry.TOP08.ClaspThickeningSpec
open ClaspSpec

abbrev Block (L : Level) := Fin L.S.dim → ℝ
abbrev Box (L : Level) := Block L × Block L × ℝ
abbrev Change (L : Level) := Block L ≃ₗ[ℝ] Block L
variable {L : Level}

def axis (L : Level) (z : ℝ) : Box L := (0,0,z)

def Germ (γ : ℝ → L.M) (b : Box L → L.M) (t : ℝ) : Prop :=
  (∀ᶠ x in 𝓝 (axis L t), ContMDiffAt 𝓘(ℝ,Box L) L.M.model ∞ b x ∧
    Function.Bijective (mfderiv 𝓘(ℝ,Box L) L.M.model b x)) ∧
  (b ∘ axis L) =ᶠ[𝓝 t] γ

def Extension (γ : ℝ → L.M) (b₀ b₁ e : Box L → L.M) (D E : Change L) : Prop :=
  ContMDiff 𝓘(ℝ,Box L) L.M.model ∞ e ∧
  (∀ t ∈ Set.Icc (-1 : ℝ) 1, e (axis L t) = γ t ∧
    Function.Bijective (mfderiv 𝓘(ℝ,Box L) L.M.model e (axis L t))) ∧
  e =ᶠ[𝓝 (axis L 1)] b₁ ∧
  e =ᶠ[𝓝 (axis L 0)] fun x => b₀ (D x.1,E x.2.1,x.2.2)

def thicken : Prop :=
  ∀ (L : Level) (γ : ℝ → L.M) (b₀ b₁ : Box L → L.M),
    ContMDiff 𝓘(ℝ,ℝ) L.M.model ∞ γ →
    (∀ t, γ t ∈ L.M.model.interior L.M) →
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, Function.Injective (mfderiv 𝓘(ℝ,ℝ) L.M.model γ t)) →
    Germ (L := L) γ b₀ 0 → Germ (L := L) γ b₁ 1 →
    ∃ (e e' : Box L → L.M) (D E D' E' : Change L),
      Extension (L := L) γ b₀ b₁ e D E ∧ Extension (L := L) γ b₀ b₁ e' D' E' ∧
      LinearMap.det E.toLinearMap * LinearMap.det E'.toLinearMap < 0

end IndexGeometry.TOP08.ClaspThickeningSpec
