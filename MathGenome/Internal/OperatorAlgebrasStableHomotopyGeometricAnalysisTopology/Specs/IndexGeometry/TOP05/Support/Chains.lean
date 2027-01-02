import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Spaces
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularChains
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeObstructionStages

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open P202.Cellular P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.CellularChains P202.Homology
open KTheoryFoundations.RelativeObstructionStages
open scoped TensorProduct
universe u v
namespace IndexGeometry.TOP05.Chains

set_option backward.isDefEq.respectTransparency false

abbrev tensorChainsType := ChainComplex (ModuleCat.{u} ℤ) ℤ →
  ∀ A : Type v, [AddCommGroup A] → ChainComplex (ModuleCat.{max u v} ℤ) ℤ

def tensorChains : tensorChainsType.{u,v} := fun K A _ => {
  X := fun i => ModuleCat.of ℤ (K.X i ⊗[ℤ] A)
  d := fun i j => ModuleCat.ofHom ((K.d i j).hom.rTensor A)
  shape := by
    intro i j h
    rw [K.shape i j h, ModuleCat.hom_zero, LinearMap.rTensor_zero]
    rfl
  d_comp_d' := by
    intro i j k _ _
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h : ((K.d j k).hom.rTensor A).comp ((K.d i j).hom.rTensor A) = 0 := by
      rw [← LinearMap.rTensor_comp, ← ModuleCat.hom_comp, K.d_comp_d,
        ModuleCat.hom_zero, LinearMap.rTensor_zero]
    have hx := DFunLike.congr_fun h x
    exact hx
}

abbrev homCochainsType := ChainComplex (ModuleCat.{u} ℤ) ℤ →
  ∀ A : Type v, [AddCommGroup A] → CochainComplex (ModuleCat.{max u v} ℤ) ℤ

def homCochains : homCochainsType.{u,v} := fun K A _ => {
  X := fun i => ModuleCat.of ℤ (K.X i →ₗ[ℤ] A)
  d := fun i j => ModuleCat.ofHom ((K.d j i).hom.lcomp ℤ A)
  shape := by
    intro i j h
    rw [K.shape j i h]
    ext f x
    change f (0 : K.X i) = 0
    exact map_zero f
  d_comp_d' := by
    intro i j k _ _
    ext f x
    change f ((K.d k j ≫ K.d j i) x) = 0
    rw [K.d_comp_d]
    exact map_zero f
}

abbrev integralChainsType := Pair.{u} → ChainComplex (ModuleCat.{u} ℤ) ℤ

abbrev integralChains : integralChainsType.{u} := ordinary ℤ ℤ

abbrev cellularIntegralType := ∀ X : Type u, [TopologicalSpace X] → [CWStructure X] →
  ChainComplex (ModuleCat.{u} ℤ) ℤ

abbrev cellularIntegral : cellularIntegralType.{u} := fun X _ _ =>
  (cellularComplex X ℤ ℤ).extend (degreeEmbedding 0)

def cellInclusion {X : Type u} [TopologicalSpace X] [CWStructure X] (B : Subcomplex X) :
    letI := subcomplexCWStructure B
    CellularMap B X := by
  letI := subcomplexCWStructure B
  refine ⟨⟨Subtype.val, continuous_subtype_val⟩, ?_⟩
  intro k x hx
  simp only [skeletonLT, Set.mem_iUnion] at hx ⊢
  obtain ⟨j, hj, c, z, hz⟩ := hx
  exact ⟨j, hj, (show B.cells j from c).val, z, congrArg Subtype.val hz⟩

abbrev relativeCellularIntegralType := ∀ X : Type u, [TopologicalSpace X] → [CWStructure X] →
  Subcomplex X → ChainComplex (ModuleCat.{u} ℤ) ℤ

def relativeCellularIntegral : relativeCellularIntegralType.{u} := fun _ _ _ B =>
  letI := subcomplexCWStructure B
  (cokernel (cellularChainMap ℤ ℤ (cellInclusion B))).extend (degreeEmbedding 0)

/-- Each characteristic disk carries a chosen integral fundamental class. -/
def diskOrientation (n : ℕ) :
    ℤ ≃ₗ[ℤ] relativeHomology ℤ ℤ (referenceDiskPair.{u} n) (n : ℤ) :=
  (Classical.choice ((DiskBridge.referenceDiskHomology.{0,0,u} ℤ ℤ n n).1 rfl)).symm

abbrev cellCoordinatesType := ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] (n : ℕ),
  chainGroup X ℤ ℤ n ≃ₗ[ℤ] (Cell X n →₀ ℤ)

def cellCoordinates : cellCoordinatesType.{u} := fun X _ _ n =>
  orientedCellEquiv X ℤ ℤ n (diskOrientation n)

abbrev incidenceDegreeType := ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] (n : ℕ),
  Cell X (n+1) → Cell X n → ℤ

/-- Degree in the target summand after the connecting map and skeletal projection.
For edges this gives the signed endpoint coefficient. -/
def incidenceDegree : incidenceDegreeType.{u} := fun X _ _ n c e =>
  cellCoordinates X n (differential X ℤ ℤ n
    ((cellCoordinates X (n+1)).symm (Finsupp.single c 1))) e
-- Coefficient models

abbrev relativeChainsType := Pair.{u} →
  ∀ A : Type v, [AddCommGroup A] → ChainComplex (ModuleCat.{max u v} ℤ) ℤ

abbrev relativeChains : relativeChainsType.{u,v} := fun P =>
  tensorChains (integralChains P)

abbrev relativeHomologyType := Pair.{u} →
  ∀ A : Type v, [AddCommGroup A] → ℤ → ModuleCat.{max u v} ℤ

abbrev relativeHomology : relativeHomologyType.{u,v} := fun P A _ n =>
  (relativeChains P A).homology n

abbrev relativeCochainsType := Pair.{u} →
  ∀ A : Type v, [AddCommGroup A] → CochainComplex (ModuleCat.{max u v} ℤ) ℤ

abbrev relativeCochains : relativeCochainsType.{u,v} := fun P =>
  homCochains (integralChains P)

abbrev relativeCohomologyType := Pair.{u} →
  ∀ A : Type v, [AddCommGroup A] → ℤ → ModuleCat.{max u v} ℤ

abbrev relativeCohomology : relativeCohomologyType.{u,v} := fun P A _ n =>
  (relativeCochains P A).homology n

abbrev singularChainsType := TopCat.{u} →
  ∀ A : Type v, [AddCommGroup A] → ChainComplex (ModuleCat.{max u v} ℤ) ℤ

abbrev singularChains : singularChainsType.{u,v} := fun X =>
  tensorChains (ordinaryComplex ℤ ℤ X)

abbrev singularHomologyType := TopCat.{u} →
  ∀ A : Type v, [AddCommGroup A] → ℤ → ModuleCat.{max u v} ℤ

abbrev singularHomology : singularHomologyType.{u,v} := fun X A _ n =>
  (singularChains X A).homology n

abbrev singularCochainsType := TopCat.{u} →
  ∀ A : Type v, [AddCommGroup A] → CochainComplex (ModuleCat.{max u v} ℤ) ℤ

abbrev singularCochains : singularCochainsType.{u,v} := fun X =>
  homCochains (ordinaryComplex ℤ ℤ X)

abbrev singularCohomologyType := TopCat.{u} →
  ∀ A : Type v, [AddCommGroup A] → ℤ → ModuleCat.{max u v} ℤ

abbrev singularCohomology : singularCohomologyType.{u,v} := fun X A _ n =>
  (singularCochains X A).homology n

abbrev reducedChainsType := BasedSpace.{u} →
  ∀ A : Type v, [AddCommGroup A] → ChainComplex (ModuleCat.{max u v} ℤ) ℤ

abbrev reducedChains : reducedChainsType.{u,v} := fun X =>
  tensorChains (integralChains ⟨X.space, {X.point}⟩)

abbrev reducedHomologyType := BasedSpace.{u} →
  ∀ A : Type v, [AddCommGroup A] → ℤ → ModuleCat.{max u v} ℤ

abbrev reducedHomology : reducedHomologyType.{u,v} := fun X A _ n =>
  (reducedChains X A).homology n

abbrev reducedCochainsType := BasedSpace.{u} →
  ∀ A : Type v, [AddCommGroup A] → CochainComplex (ModuleCat.{max u v} ℤ) ℤ

abbrev reducedCochains : reducedCochainsType.{u,v} := fun X =>
  homCochains (integralChains ⟨X.space, {X.point}⟩)

abbrev reducedCohomologyType := BasedSpace.{u} →
  ∀ A : Type v, [AddCommGroup A] → ℤ → ModuleCat.{max u v} ℤ

abbrev reducedCohomology : reducedCohomologyType.{u,v} := fun X A _ n =>
  (reducedCochains X A).homology n

abbrev cellularChainsType := ∀ X : Type u, [TopologicalSpace X] → [CWStructure X] →
  ∀ A : Type v, [AddCommGroup A] → ChainComplex (ModuleCat.{max u v} ℤ) ℤ

abbrev cellularChains : cellularChainsType.{u,v} := fun X _ _ =>
  tensorChains (cellularIntegral X)

abbrev cellularHomologyType := ∀ X : Type u, [TopologicalSpace X] → [CWStructure X] →
  ∀ A : Type v, [AddCommGroup A] → ℤ → ModuleCat.{max u v} ℤ

abbrev cellularHomology : cellularHomologyType.{u,v} := fun X _ _ A _ n =>
  (cellularChains X A).homology n

abbrev cellularCochainsType := ∀ X : Type u, [TopologicalSpace X] → [CWStructure X] →
  ∀ A : Type v, [AddCommGroup A] → CochainComplex (ModuleCat.{max u v} ℤ) ℤ

abbrev cellularCochains : cellularCochainsType.{u,v} := fun X _ _ =>
  homCochains (cellularIntegral X)

abbrev cellularCohomologyType := ∀ X : Type u, [TopologicalSpace X] → [CWStructure X] →
  ∀ A : Type v, [AddCommGroup A] → ℤ → ModuleCat.{max u v} ℤ

abbrev cellularCohomology : cellularCohomologyType.{u,v} := fun X _ _ A _ n =>
  (cellularCochains X A).homology n

abbrev relativeCellularChainsType := ∀ X : Type u, [TopologicalSpace X] → [CWStructure X] → Subcomplex X →
  ∀ A : Type v, [AddCommGroup A] → ChainComplex (ModuleCat.{max u v} ℤ) ℤ

abbrev relativeCellularChains : relativeCellularChainsType.{u,v} := fun X _ _ B =>
  tensorChains (relativeCellularIntegral X B)

abbrev relativeCellularHomologyType := ∀ X : Type u, [TopologicalSpace X] → [CWStructure X] → Subcomplex X →
  ∀ A : Type v, [AddCommGroup A] → ℤ → ModuleCat.{max u v} ℤ

abbrev relativeCellularHomology : relativeCellularHomologyType.{u,v} := fun X _ _ B A _ n =>
  (relativeCellularChains X B A).homology n

abbrev relativeCellularCochainsType := ∀ X : Type u, [TopologicalSpace X] → [CWStructure X] → Subcomplex X →
  ∀ A : Type v, [AddCommGroup A] → CochainComplex (ModuleCat.{max u v} ℤ) ℤ

abbrev relativeCellularCochains : relativeCellularCochainsType.{u,v} := fun X _ _ B =>
  homCochains (relativeCellularIntegral X B)

abbrev relativeCellularCohomologyType := ∀ X : Type u, [TopologicalSpace X] → [CWStructure X] → Subcomplex X →
  ∀ A : Type v, [AddCommGroup A] → ℤ → ModuleCat.{max u v} ℤ

abbrev relativeCellularCohomology : relativeCellularCohomologyType.{u,v} := fun X _ _ B A _ n =>
  (relativeCellularCochains X B A).homology n

end IndexGeometry.TOP05.Chains
