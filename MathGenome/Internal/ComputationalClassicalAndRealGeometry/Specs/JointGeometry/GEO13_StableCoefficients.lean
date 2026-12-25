import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CellularSpectrum
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EM
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.UniversalCoefficients
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.LinearAlgebra.FreeModule.ModN

/-! Stable ordinary coefficients and their cellular comparisons. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open JointGeometry.Spectra.Specs
open JointGeometry.CellularSpectrum.Specs (CellBoundedBelow cellularComplex skeletonToSpectrum)
open JointGeometry.StableChains.Specs
  (FilteredCW assembledChains chainsDiagram homology integralHomology modTwoHomology)

universe u

namespace JointGeometry.StableCoefficients.Specs

abbrev F₂ := ZMod 2

abbrev ModTwoCochains (E : FilteredCW.{u}) :=
  P202Specs.UniversalCoefficientsCohomology.dualChain F₂ F₂ (cellularComplex F₂ E)

/-- The given point-set spectrum with its compactly generated weak Hausdorff topology. -/
abbrev convenient (E : Spectrum.{u}) (h : ∀ n, IsCGWH (E.stage n)) :
    ConvenientSpectrum.{u} := ⟨E, h⟩

abbrev resTwo : ModuleCat.{u} F₂ ⥤ ModuleCat.{u} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom F₂)

abbrev integralCoefficients (C : ChainComplex (ModuleCat.{u} ℤ) ℤ) :
    ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℤ) :=
  ShortComplex.cokernelSequence ((2 : ℤ) • (𝟙 C))

abbrev resTwoChains :=
  resTwo.{u}.mapHomologicalComplex (ComplexShape.down ℤ)

open P202Specs.SingularChains in
/-- Coordinates of a regraded stage in the augmented singular complex.
Index zero is the augmentation term and index `a + 1` is the simplex
module of dimension `a`. -/
def stageChainIso (R : Type) [CommRing R] (E : Spectrum.{u}) (n a : ℕ) :
    ((chainsDiagram R E).obj n).X (-1 + (a : ℤ) - n) ≅
      (augmentedShifted R R (E.stage n).space).X a := by
  let A := augmentedShifted R R (E.stage n).space
  change (A.extend (degreeEmbedding (-1))).X (-1 + (a : ℤ) - n + n) ≅ A.X a
  exact A.extendXIso (degreeEmbedding (-1)) (by
    change -1 + (a : ℤ) = -1 + (a : ℤ) - n + n
    omega)

open P202Specs.SingularChains in
/-- Reduction in each simplex coordinate and in the augmentation term.
Below the augmentation term both chain groups are zero. Naturality of
`ρ` uses the actual regraded prism transitions. -/
def IsSimplexReduction (E : Spectrum.{u})
    (ρ : chainsDiagram ℤ E ⟶ chainsDiagram F₂ E ⋙ resTwoChains) : Prop :=
  (∀ (n : ℕ) (x : ULift.{u} ℤ),
    let f := (stageChainIso ℤ E n 0).inv ≫ (ρ.app n).f (-1 + (0 : ℤ) - n) ≫
      resTwo.map (stageChainIso F₂ E n 0).hom
    (show ULift.{u} F₂ from f x).down = (x.down : F₂)) ∧
  ∀ (n a : ℕ) (x : Simplex (E.stage n).space a →₀ ℤ) (σ : Simplex (E.stage n).space a),
    let f := (stageChainIso ℤ E n (a + 1)).inv ≫
      (ρ.app n).f (-1 + ((a + 1 : ℕ) : ℤ) - n) ≫
      resTwo.map (stageChainIso F₂ E n (a + 1)).hom
    (show Simplex (E.stage n).space a →₀ F₂ from f x) σ = (x σ : F₂)

/-- The canonical map from the colimit of stage homologies to the
homology of the assembled complex. -/
def homologyToAssembled (R : Type) [CommRing R] (E : Spectrum.{u}) (q : ℤ) :
    homology R E q ⟶ (assembledChains R E).homology q :=
  colimit.desc _ ((homologyFunctor _ _ q).mapCocone (colimit.cocone (chainsDiagram R E)))

namespace Expected

/-- The homology of the integral cellular complex computes stabilized integral homology. -/
def integralComparison : Prop :=
  ∀ (E : FilteredCW.{u}), CellBoundedBelow E → ∀ q : ℤ,
    Nonempty ((cellularComplex ℤ E).homology q ≅ integralHomology E.spectrum q)

/-- Restriction to the actual skeleton stabilizes represented cohomology
through degree `k - 1`, so degree `q` uses the `(q + 1)`-skeleton. -/
def skeletalConvergence : Prop :=
  ∀ (D : EM.Specs.Family.{u}) (E : FilteredCW.{u}), CellBoundedBelow E →
    ∀ (hE : ∀ n, IsCGWH (E.spectrum.stage n)) (q k : ℤ),
      ∀ (hK : ∀ n, IsCGWH ((E.skeleton k).stage n)), q + 1 ≤ k →
      Function.Bijective (StableExact.Specs.restriction
        (E := convenient (E.skeleton k) hK) (F := convenient E.spectrum hE)
        ⟨skeletonToSpectrum E k⟩ (EM.Specs.spectrum D) q)

/-- Cellular cochains are unrestricted linear functionals on cellular chains,
including when a cell degree has infinitely many cells. -/
def representedComparison : Prop :=
  ∃ p : Preadditive (stableCategory.{u}), letI := p
    ∀ (D : EM.Specs.Family.{u}) (E : FilteredCW.{u}), CellBoundedBelow E →
      ∀ (hE : ∀ n, IsCGWH (E.spectrum.stage n)) (q : ℤ),
        Nonempty (StableExact.Specs.Cohomology (convenient E.spectrum hE)
          (EM.Specs.spectrum D) q ≃+ (ModTwoCochains E).homology q)

/-- Evaluation on cycles gives field duality for the actual dual of the
mod-two cellular complex. The homology comparison transports this to the
dual of stable mod-two homology. -/
def fieldDuality : Prop :=
  ∀ (E : FilteredCW.{u}), CellBoundedBelow E →
    ∀ q : ℤ, ∃ e : (cellularComplex F₂ E).homology q ≅ modTwoHomology E.spectrum q,
      Function.Bijective (fun a : (ModTwoCochains E).homology q =>
        (P202Specs.UniversalCoefficients.evaluation F₂ F₂ (cellularComplex F₂ E) q a).comp
          e.inv.hom)

/-- The short exact coefficient sequence on integral cellular chains, and its
transport to stable ordinary homology. The middle arrow is reduction modulo
two and the last arrow is the connecting map of that sequence. -/
def coefficientSequence : Prop :=
  ∀ (E : FilteredCW.{u}), CellBoundedBelow E →
    let C := cellularComplex ℤ E
    let S := integralCoefficients C
    ∃ (_h : S.ShortExact)
      (e : ∀ q : ℤ, C.homology q ≅ integralHomology E.spectrum q)
      (m : ∀ q : ℤ, S.X₃.homology q ≅ resTwo.obj (modTwoHomology E.spectrum q)),
      ∀ q : ℤ,
        let r := (e q).inv ≫ homologyMap S.g q ≫ (m q).hom
        let δ := (m q).inv ≫ _h.δ q (q - 1) (by change q - 1 + 1 = q; omega) ≫
          (e (q - 1)).hom
        ∃ j : ModN (integralHomology E.spectrum q) 2 →ₗ[F₂] modTwoHomology E.spectrum q,
          Function.Injective j ∧ (∀ x, j (ModN.mkQ 2 x) = r x) ∧
          Function.Exact r δ ∧
          Function.Exact δ ((2 : ℤ) • (𝟙 (integralHomology E.spectrum (q - 1))))

/-- Integral comparison for every filtered CW spectrum, in every integer degree. -/
def integralComparisonUnrestricted : Prop :=
  ∀ (E : FilteredCW.{u}) (q : ℤ),
    Nonempty ((cellularComplex ℤ E).homology q ≅ integralHomology E.spectrum q)

/-- The actual skeletal restriction is bijective in each degree up to `k - 1`. -/
def skeletalConvergenceUnrestricted : Prop :=
  ∀ (D : EM.Specs.Family.{u}) (E : FilteredCW.{u})
    (hE : ∀ n, IsCGWH (E.spectrum.stage n)) (q k : ℤ)
    (hK : ∀ n, IsCGWH ((E.skeleton k).stage n)), q + 1 ≤ k →
    Function.Bijective (StableExact.Specs.restriction
      (E := convenient (E.skeleton k) hK) (F := convenient E.spectrum hE)
      ⟨skeletonToSpectrum E k⟩ (EM.Specs.spectrum D) q)

/-- Represented mod-two cohomology is computed by full cellular cochains,
with arbitrary stable cell dimensions and arbitrary cell sets. -/
def representedComparisonUnrestricted : Prop :=
  ∃ p : Preadditive (stableCategory.{u}), letI := p
    ∀ (D : EM.Specs.Family.{u}) (E : FilteredCW.{u})
      (hE : ∀ n, IsCGWH (E.spectrum.stage n)) (q : ℤ),
      Nonempty (StableExact.Specs.Cohomology (convenient E.spectrum hE)
        (EM.Specs.spectrum D) q ≃+ (ModTwoCochains E).homology q)

/-- Evaluation on cellular cycles identifies their dual cohomology with
the full linear dual of stable mod-two homology in every degree. -/
def fieldDualityUnrestricted : Prop :=
  ∀ (E : FilteredCW.{u}) (q : ℤ),
    ∃ e : (cellularComplex F₂ E).homology q ≅ modTwoHomology E.spectrum q,
      Function.Bijective (fun a : (ModTwoCochains E).homology q =>
        (P202Specs.UniversalCoefficients.evaluation F₂ F₂ (cellularComplex F₂ E) q a).comp
          e.inv.hom)

/-- The duality used on the connective cofiber, stated on the convenient
spectrum itself with connectivity expressed by stable homotopy groups. -/
def representedStableDuality : Prop :=
  ∃ p : Preadditive (stableCategory.{u}), letI := p
    ∀ (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u}),
      (∀ k : ℤ, k < 0 → Subsingleton (stablePi E.obj k)) →
      ∀ q : ℤ, Nonempty (StableExact.Specs.Cohomology E (EM.Specs.spectrum D) q ≃+
        (modTwoHomology E.obj q →ₗ[F₂] F₂))

/-- The coefficient sequence on actual stable ordinary homology. The chain
map is assembled from simplex-wise reduction, and its homology map and
connecting map use the canonical comparisons with the colimits of stage
homologies. This applies directly to the point-set spectrum underlying a
convenient cofiber. -/
def stableCoefficientSequence : Prop :=
  ∀ E : Spectrum.{u},
    ∃ ρ : chainsDiagram ℤ E ⟶ chainsDiagram F₂ E ⋙ resTwoChains,
      IsSimplexReduction E ρ ∧
      let C := assembledChains ℤ E
      let D := assembledChains F₂ E
      let rC : C ⟶ resTwoChains.obj D :=
        colimMap ρ ≫ colimit.desc _ (resTwoChains.mapCocone (colimit.cocone (chainsDiagram F₂ E)))
      ∃ hz : ((2 : ℤ) • 𝟙 C) ≫ rC = 0,
        let S := ShortComplex.mk ((2 : ℤ) • 𝟙 C) rC hz
        ∃ hs : S.ShortExact,
          ∃ (e : ∀ q : ℤ, integralHomology E q ≅ C.homology q)
            (m : ∀ q : ℤ, modTwoHomology E q ≅ D.homology q),
            (∀ q, (e q).hom = homologyToAssembled ℤ E q) ∧
            (∀ q, (m q).hom = homologyToAssembled F₂ E q) ∧
            ∀ q : ℤ,
              let b := ((D.sc q).mapHomologyIso resTwo) ≪≫ resTwo.mapIso (m q).symm
              let r := (e q).hom ≫ homologyMap S.g q ≫ b.hom
              let δ := b.inv ≫ hs.δ q (q - 1) (by change q - 1 + 1 = q; omega) ≫
                (e (q - 1)).inv
              ∃ j : ModN (integralHomology E q) 2 →ₗ[F₂] modTwoHomology E q,
                Function.Injective j ∧ (∀ x, j (ModN.mkQ 2 x) = r x) ∧
                Function.Exact ((2 : ℤ) • (𝟙 (integralHomology E q))) r ∧
                Function.Exact r δ ∧
                Function.Exact δ ((2 : ℤ) • (𝟙 (integralHomology E (q - 1))))

end Expected
end JointGeometry.StableCoefficients.Specs
