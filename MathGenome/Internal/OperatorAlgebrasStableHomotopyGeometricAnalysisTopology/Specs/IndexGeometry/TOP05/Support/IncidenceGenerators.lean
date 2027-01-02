import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.IncidenceSuspension
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCubeSphere

noncomputable section
open CategoryTheory HomologicalComplex JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointTopology.Homotopy
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202.Cellular
open P202Specs.CellularChains
universe u
namespace IndexGeometry.TOP05.IncidenceIntegral
open OrdinarySpec IncidenceSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

abbrev basePair (Y : BasedSpace.{u}) : Pair.{u} := ⟨Y.space,{Y.point}⟩
abbrev sphStage (n : ℕ) := sphereSpectrum.{u}.stage n
def diskSphere (n : ℕ) : C(Disk n,sphStage.{u} n) :=
  (sphereIdentityLoop n).val.comp
    ⟨(HCubeSphere.disk n).choose.symm,(HCubeSphere.disk n).choose.symm.continuous⟩

variable {B F : FinCW.{u}}

lemma skUpper (B : FinCW) (n : ℕ) : sk B n = skeletonLT B.X (n+1) := by
  unfold sk
  rw [show ((n : ℤ)+1).toNat = n+1 by omega]

def intoSk (B : FinCW) (n : ℕ) : C((skeletalPair B.X n).space, ↥(sk B n)) :=
  ⟨fun x => ⟨x.val,(skUpper B n).ge x.property⟩, continuous_subtype_val.subtype_mk _⟩

def layerPair (G : Geometry B) (n : ℕ) :
    skeletalPair B.X n ⟶ basePair (G.L n).obj.val where
  map := TopCat.ofHom ⟨fun x => (G.L n).atPt (intoSk B n x),
    (G.L n).q.hom.continuous.comp (continuous_inl.comp (intoSk B n).continuous)⟩
  mapsTo := by
    intro x hx
    apply ((G.L n).base _).mpr
    rw [show sk B (n-1) = skeletonLT B.X n by simp [sk]]
    exact hx

structure LayerComparison where
  disk : ∀ n, referenceDiskPair.{u} n ⟶ basePair (sphStage n)
  disk_eq : ∀ n z, (disk n).map z = diskSphere n z.down
  gen : ∀ n, ℤ ≃+ R n (sphStage.{u} n)
  orientation : ∀ n a, gen n a = homologyMap (relativeMap sing (disk n)) (n : ℤ)
    (Chains.diskOrientation n a)
  layer : ∀ {B : FinCW.{u}} (G : Geometry B) (n : ℕ),
    chainGroup B.X ℤ ℤ n ≃+ R n (G.L n).obj.val
  quotient : ∀ {B : FinCW.{u}} (G : Geometry B) (n : ℕ) x,
    layer G n x = homologyMap (relativeMap sing (layerPair G n)) (n : ℤ) x
  natural : ∀ {B F : FinCW.{u}} {G : Geometry B} {K : Geometry F}
    {f : CellularMap B.X F.X} (m : Induced G K f) (n : ℕ) x,
    layer K n (cellularDegreeMap ℤ ℤ f n x) = Rmap n (m.l n) (layer G n x)
  inclusion : ∀ {B : FinCW.{u}} (G : Geometry B) (n : ℕ) (i : Cell B.X n)
    (a : BasedMap (sphStage n) (G.L n).obj.val),
    (∀ z, a (diskSphere n z) = (layerPair G n).map ((characteristicPairMap n i).map ⟨z⟩)) →
    layer G n ((Chains.cellCoordinates B.X n).symm (Finsupp.single i 1)) =
      Rmap n a (gen n 1)
  projection : ∀ {B : FinCW.{u}} (G : Geometry B) (n : ℕ)
    (a : Cell B.X n → BasedMap (sphStage n) (G.L n).obj.val)
    (j : Cell B.X n) (b : BasedMap (G.L n).obj.val (sphStage n)),
    (∀ i z, a i (diskSphere n z) = (layerPair G n).map ((characteristicPairMap n i).map ⟨z⟩)) →
    (∀ z, b (a j z) = z) → (∀ i, i ≠ j → ∀ z, b (a i z) = (sphStage n).point) →
    ∀ x, Rmap n b (layer G n x) = gen n (Chains.cellCoordinates B.X n x j)

def layerExistence : Prop := Nonempty LayerComparison.{u}
end IndexGeometry.TOP05.IncidenceIntegral
