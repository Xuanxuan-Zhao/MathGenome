import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.IncidenceGenerators

noncomputable section
open CategoryTheory HomologicalComplex JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointTopology.Homotopy.HDiskClass.Spec
open P202.Cellular P202Specs.CellularChains
universe u
namespace IndexGeometry.TOP05.IncidenceIntegral
open OrdinarySpec Cohomology IncidenceSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {B : FinCW.{u}}
def RepresentsEdge (G : Geometry B) (n : ℕ)
    (e : BasedMap (G.L (↑(n+1 : ℕ))).obj.val (suspension (G.L n).obj.val)) : Prop :=
  let p := -(↑(n+1 : ℕ) : ℤ)
  ∃ a : BasedMap (G.L (-p)).obj.val (suspension (G.L (-(p+1))).obj.val),
    HEq a e ∧ a.hom.HomotopicRel
      ((suspMap (G.ho (p+1)).g).comp
        ((collapse (G.ho p).f).comp (G.ho p).cone.toCone)).hom {(G.L (-p)).obj.val.point}

def signedBoundary : Prop :=
  ∀ (D : LayerComparison.{u}) (T : IntegralSuspension.{u})
    {B : FinCW.{u}} (G : Geometry B) (n : ℕ)
    (e : BasedMap (G.L (↑(n+1 : ℕ))).obj.val (suspension (G.L n).obj.val)),
    RepresentsEdge G n e → ∀ x,
    Rmap (n+1) e (D.layer G (n+1) x) =
      -T.σ n (G.L n).obj (D.layer G n (differential B.X ℤ ℤ n x))

def signedDegrees : Prop :=
  ∃ ε : ℕ → ℤˣ, ∀ {B : FinCW.{u}} (G : Geometry B) (n : ℕ)
    (e : BasedMap (G.L (↑(n+1 : ℕ))).obj.val (suspension (G.L n).obj.val)),
    RepresentsEdge G n e →
    ∀ (i : Cell B.X (n+1)) (j : Cell B.X n)
    (c : BasedMap (sphStage (n+1)) (G.L (↑(n+1 : ℕ))).obj.val)
    (a : Cell B.X n → BasedMap (sphStage n) (G.L n).obj.val)
    (b : BasedMap (G.L n).obj.val (sphStage n)),
    (∀ z, c (diskSphere (n+1) z) =
      (layerPair G (n+1)).map ((characteristicPairMap (n+1) i).map ⟨z⟩)) →
    (∀ k z, a k (diskSphere n z) =
      (layerPair G n).map ((characteristicPairMap n k).map ⟨z⟩)) →
    (∀ z, b (a j z) = z) → (∀ k, k ≠ j → ∀ z, b (a k z) = (sphStage n).point) →
    ∀ d : (H (n+3)).obj (sphStage.{u} (n+3)).space ≃+ ℤ,
    let f := (suspMap b).comp (e.comp c)
    d ((H (n+3)).map (TopCat.ofHom (suspMap (suspMap f)).hom) (d.symm 1)) * (ε n : ℤ) =
      Chains.incidenceDegree B.X n i j * (ε (n+1) : ℤ)
end IndexGeometry.TOP05.IncidenceIntegral
