import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_SkeletalPages

/-! The additive tensor identification of the second skeletal page. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.MultiplicativePages (reindex)
open scoped TensorProduct

universe u

namespace JointGeometry.PathSerre.TensorSpecs

open JointGeometry.PathSerre.Specs
open JointGeometry.PathSerre.SkeletalSpecs
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂ HasHomotopyGroups)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open JointGeometry.FilteredPages.Specs (object)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {B : BasedCW.{u}} {F : Filtration (pathCochains B)}

/-- The linear equivalences in the second page, with a separate fiber degree
in each tensor product. -/
abbrev AdditiveSecondPage (D : F03Specs.PageData F) :=
  ∀ p q : ℕ, (HC F₂ B.space p ⊗[F₂] HC F₂ (fiber B) q) ≃ₗ[F₂]
    object D 2 p ((p + q : ℕ) : ℤ)

/-- The tensor identification uses the geometric cell coordinates. A closed
base cochain in step p supplies its cellular coefficient on every p-disk.
Multiplying those coefficients by the chosen fiber class gives the E₁ cycle
whose class is the prescribed simple tensor in E₂. -/
def AdditiveSecondPageNormalized (D : F03Specs.PageData F) (C : PageCohomology.Data F D)
    (L : LayerComparison (endpoint B) F)
    (E : AdditiveSecondPage D) : Prop :=
  ∃ (G : Filtration (Cochains B.space)) (L₀ : LayerComparison (𝟙 B.space) G)
    (g : ∀ p : ℕ, HR F₂ (disk p) p)
    (l : ∀ (p : ℕ) (i : Cell B p), diskProduct B p ⟶ layer (endpoint B) p),
    IsSkeletal (𝟙 B.space) G ∧
    (∀ p, g p ≠ 0) ∧
    (∀ p i, IsDiskLift B p i (l p i)) ∧
    ∀ (p q : ℕ) (a : (G.step p).cycles (p : ℤ)) (b : HC F₂ (fiber B) q),
      let totalDegree := ((p + q : ℕ) : ℤ)
      let S := PageCohomology.shortComplex F D 1 (by omega)
        ((p : ℤ) - 1) (totalDegree - 1)
      let baseClass := (HomologicalComplex.homologyMap (G.inclusion p) p)
        ((G.step p).homologyπ p a)
      let baseLayer := (HomologicalComplex.homologyMap (G.projection p ≫ (L₀.iso p).hom) p)
        ((G.step p).homologyπ p a)
      ∃ z : S.cycles,
        (C.nextIso 1 (by omega) ((p : ℤ) - 1) (totalDegree - 1)).inv (S.homologyπ z) =
          reindex (object D 2) (by omega) (by omega) (E p q (baseClass ⊗ₜ[F₂] b)) ∧
        ∀ (i : Cell B p) (w : H F₂ (fiber B) q),
          let x := reindex (object D 1) (by omega) (by omega) (S.iCycles z)
          let x₁ := ((C.firstIso p totalDegree) ≪≫
            (HomologicalComplex.homologyFunctor _ _ totalDegree).mapIso (L.iso p)).hom x
          layerEval (layer (endpoint B) p) totalDegree x₁
              (cellProbe B p q (g p) (l p i) w) =
            layerEval (layer (𝟙 B.space) p) p baseLayer
              ((relativeHomologyFunctor F₂ p).map (characteristic B p i) (g p)) *
                fiberEval B q b w

/-- Normalization for the additive family gives the parent's normalization
whenever a product structure is supplied on that family. -/
theorem normalized_secondPage {D : F03Specs.PageData F} {C : PageCohomology.Data F D}
    {L : LayerComparison (endpoint B) F}
    {P : JointGeometry.FilteredPages.Specs.FilteredPairing F F F}
    {M : JointGeometry.FilteredPages.Specs.PagePairing P D D D}
    {E : SecondPage D P M}
    (h : AdditiveSecondPageNormalized D C L E.iso) :
    SecondPageNormalized D C L P M E := h

namespace Expected

/-- Compute the second page of the actual endpoint filtration through its
cell coordinates. Finite dimensionality is used separately in each fiber
degree. -/
def additiveSecondPage : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (B : BasedCW.{u}), HasHomotopyGroups (n + 1) B →
    (∀ q : ℕ, FiniteDimensional F₂ (HC F₂ (fiber B) q)) →
    ∀ (D : F03Specs.PageData (skeletalFiltration (endpoint B)))
      (C : PageCohomology.Data (skeletalFiltration (endpoint B)) D),
      ∃ E : AdditiveSecondPage D,
        AdditiveSecondPageNormalized D C (skeletalLayerComparison (endpoint B)) E

end Expected
end JointGeometry.PathSerre.TensorSpecs
