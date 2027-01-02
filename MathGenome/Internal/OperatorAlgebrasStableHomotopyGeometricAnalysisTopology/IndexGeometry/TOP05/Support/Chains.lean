import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Chains

noncomputable section
open CategoryTheory P202.Cellular P202Specs.CellularChains
open P202Specs.SingularChains P202Specs.RelativeSingularChains
namespace IndexGeometry.TOP05

/- Keep the same chain objects and differentials in downstream statements. -/
abbrev tensorChains : Chains.tensorChainsType := @Chains.tensorChains
abbrev homCochains : Chains.homCochainsType := @Chains.homCochains
abbrev integralChains : Chains.integralChainsType := @Chains.integralChains
abbrev cellularIntegral : Chains.cellularIntegralType := @Chains.cellularIntegral
abbrev relativeCellularIntegral : Chains.relativeCellularIntegralType := @Chains.relativeCellularIntegral
abbrev cellCoordinates : Chains.cellCoordinatesType := @Chains.cellCoordinates
abbrev incidenceDegree : Chains.incidenceDegreeType := @Chains.incidenceDegree
abbrev relativeChains : Chains.relativeChainsType := @Chains.relativeChains
abbrev relativeHomology : Chains.relativeHomologyType := @Chains.relativeHomology
abbrev relativeCochains : Chains.relativeCochainsType := @Chains.relativeCochains
abbrev relativeCohomology : Chains.relativeCohomologyType := @Chains.relativeCohomology
abbrev singularChains : Chains.singularChainsType := @Chains.singularChains
abbrev singularHomology : Chains.singularHomologyType := @Chains.singularHomology
abbrev singularCochains : Chains.singularCochainsType := @Chains.singularCochains
abbrev singularCohomology : Chains.singularCohomologyType := @Chains.singularCohomology
abbrev reducedChains : Chains.reducedChainsType := @Chains.reducedChains
abbrev reducedHomology : Chains.reducedHomologyType := @Chains.reducedHomology
abbrev reducedCochains : Chains.reducedCochainsType := @Chains.reducedCochains
abbrev reducedCohomology : Chains.reducedCohomologyType := @Chains.reducedCohomology
abbrev cellularChains : Chains.cellularChainsType := @Chains.cellularChains
abbrev cellularHomology : Chains.cellularHomologyType := @Chains.cellularHomology
abbrev cellularCochains : Chains.cellularCochainsType := @Chains.cellularCochains
abbrev cellularCohomology : Chains.cellularCohomologyType := @Chains.cellularCohomology
abbrev relativeCellularChains : Chains.relativeCellularChainsType := @Chains.relativeCellularChains
abbrev relativeCellularHomology : Chains.relativeCellularHomologyType := @Chains.relativeCellularHomology
abbrev relativeCellularCochains : Chains.relativeCellularCochainsType := @Chains.relativeCellularCochains
abbrev relativeCellularCohomology : Chains.relativeCellularCohomologyType := @Chains.relativeCellularCohomology

theorem integralBoundary_single (X : TopCat) (n : ℕ) (s : Simplex X (n+1)) :
    boundary ℤ ℤ X n (Finsupp.single s 1) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • Finsupp.single (face i s) 1 :=
  P202.SingularChains.boundary_single ℤ ℤ X n s 1

theorem skeletalConnecting (P : Pair) (n : ℕ) :
    pairConnecting ℤ ℤ P n =
      P202Specs.ChainLES.connecting (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P)
        ((n+1 : ℕ) : ℤ) (n : ℤ) (by simp) :=
  pairConnecting_eq ℤ ℤ P n _

variable (X : Type*) [TopologicalSpace X] [CWStructure X]

theorem characteristicCell (n : ℕ) (c : Cell X n) (m : ℤ) :
    cellCoordinates X n
      ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (characteristicPairMap n c)
        (Chains.diskOrientation n m)) = Finsupp.single c m :=
  P202.Homology.orientedCellEquiv_characteristic X ℤ ℤ n (Chains.diskOrientation n) c m

theorem cellularBoundary_incidence (n : ℕ) (a : Cell X (n+1) →₀ ℤ) (e : Cell X n) :
    cellCoordinates X n (differential X ℤ ℤ n ((cellCoordinates X (n+1)).symm a)) e =
      ∑ c ∈ a.support, a c * incidenceDegree X n c e := by
  let L := (Finsupp.lapply e : (Cell X n →₀ ℤ) →ₗ[ℤ] ℤ).comp
    ((cellCoordinates X n).toLinearMap.comp
      ((differential X ℤ ℤ n).hom.comp (cellCoordinates X (n+1)).symm.toLinearMap))
  change L a = ∑ c ∈ a.support, a c * L (Finsupp.single c 1)
  have h : ∑ c ∈ a.support, a c • (Finsupp.single c 1 : Cell X (n+1) →₀ ℤ) = a := by
    simpa [Finsupp.sum] using a.sum_single
  conv => lhs; rw [← h, map_sum]
  simp only [map_smul, smul_eq_mul]

end IndexGeometry.TOP05
