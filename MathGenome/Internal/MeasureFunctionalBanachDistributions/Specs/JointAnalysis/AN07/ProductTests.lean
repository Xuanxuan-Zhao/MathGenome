import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Tests

noncomputable section
open TopologicalSpace P102.U4
namespace JointAnalysis.AN07

variable {a b : ℕ}

/-- Split after the first a coordinates. Its inverse concatenates the two blocks. -/
abbrev splitCoords (a b : ℕ) : Space (a+b) ≃L[ℝ] Space a × Space b :=
  EuclideanSpace.finAddEquivProd

def productOpen (U : Opens (Space a)) (V : Opens (Space b)) : Opens (Space (a+b)) :=
  ⟨splitCoords a b ⁻¹' ((U : Set _) ×ˢ (V : Set _)),
   (U.isOpen.prod V.isOpen).preimage (splitCoords a b).continuous⟩

def productCompact (K : Compacts (Space a)) (L : Compacts (Space b)) :
    Compacts (Space (a+b)) :=
  ⟨splitCoords a b ⁻¹' ((K : Set _) ×ˢ (L : Set _)),
   (splitCoords a b).toHomeomorph.isCompact_preimage.mpr (K.isCompact.prod L.isCompact)⟩

def productIndex (α : MultiIndex a) (β : MultiIndex b) : MultiIndex (a+b) :=
  α.map (Fin.castAdd b) + β.map (Fin.natAdd a)

namespace Expected

def ProductTests : Prop :=
  ∀ (a b : ℕ) (𝕜 : Type) [RCLike 𝕜] (U : Opens (Space a)) (V : Opens (Space b)),
  ∃ T : TestSpace 𝕜 U →ₗ[𝕜] TestSpace 𝕜 V →ₗ[𝕜] TestSpace 𝕜 (productOpen U V),
  ∀ f g,
    (∀ z, T f g z = f (splitCoords a b z).1 * g (splitCoords a b z).2) ∧
    tsupport (T f g) ⊆ splitCoords a b ⁻¹' (tsupport f ×ˢ tsupport g) ∧
    ∀ (α : MultiIndex a) (β : MultiIndex b) z,
      multiPartial (T f g) (productIndex α β) z =
        multiPartial f α (splitCoords a b z).1 * multiPartial g β (splitCoords a b z).2

def ProductStages : Prop :=
  ∀ (a b : ℕ) (𝕜 : Type) [RCLike 𝕜] (K : Compacts (Space a)) (L : Compacts (Space b)),
  ∃ T : FixedSupport a 𝕜 K →ₗ[𝕜] FixedSupport b 𝕜 L →ₗ[𝕜]
      FixedSupport (a+b) 𝕜 (productCompact K L),
  ∀ f g,
    (∀ z, T f g z = f (splitCoords a b z).1 * g (splitCoords a b z).2) ∧
    ∀ m, coordinateSupSeminorm 𝕜 (productCompact K L) m (T f g) ≤
      coordinateSupSeminorm 𝕜 K m f * coordinateSupSeminorm 𝕜 L m g

end Expected
end JointAnalysis.AN07
