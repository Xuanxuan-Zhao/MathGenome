import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Incidence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SphereDegree

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex JointGeometry.Spectra.Specs
open JointTopology.Homotopy.HDiskClass.Spec
open JointGeometry.StableExact.Specs
set_option maxHeartbeats 1200000
universe u
namespace IndexGeometry.TOP05.IncidenceIntegral
open OrdinarySpec Cohomology IncidenceSpec

abbrev R (n : ℕ) (Y : BasedSpace.{u}) := (red Y).homology (n : ℤ)
abbrev Rmap (n : ℕ) {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    R n X ⟶ R n Y := homologyMap (push f) (n : ℤ)

abbrev rel {X Y : BasedSpace.{u}} (f : BasedMap X Y) :=
  ShortComplex.cokernelSequence (push f)

abbrev delta {S : ShortComplex Ch.{u}} (h : S.ShortExact) (n : ℕ) :=
  h.δ (↑(n+1 : ℕ) : ℤ) (n : ℤ) (by simp)

structure IntegralSuspension where
  σ : ∀ (n : ℕ) (X : CW.{u}), R n X.val ≃+ R (n+1) (suspension X.val)
  natural : ∀ (n : ℕ) {X Y : CW.{u}} (f : BasedMap X.val Y.val) (x : R n X.val),
    σ n Y (Rmap n f x) = Rmap (n+1) (suspMap f) (σ n X x)
  positive : ∀ (X : CW.{u}), let S := coneSeq (BasedMap.id X.val)
    ∃ (h : S.ShortExact) (q : S.X₃ ⟶ red (suspension X.val)),
      S.g ≫ q = push (collapse (BasedMap.id X.val)) ∧
      ∀ n x, σ n X (delta h n x) = homologyMap q (↑(n+1 : ℕ) : ℤ) x
  triangle : ∀ {A B C : CW.{u}} (t : Triangle A B C)
    (h : (rel t.f).ShortExact) (q : (rel t.f).X₃ ⟶ red C.val),
    (rel t.f).g ≫ q = push t.g → ∀ (n : ℕ) x,
      Rmap (n+1) ((collapse t.f).comp t.cone.toCone)
        (homologyMap q (↑(n+1 : ℕ) : ℤ) x) = -σ n A (delta h n x)

def existence : Prop := Nonempty IntegralSuspension.{u}

def sphereComparison : Prop :=
  ∀ (n : ℕ) (f : BasedMap (sphereSpectrum.{u}.stage n) (sphereSpectrum.stage n))
    (e : (H (n+2)).obj (sphereSpectrum.{u}.stage (n+2)).space ≃+ ℤ)
    (x : R n (sphereSpectrum.stage n)),
    Rmap n f x = e ((H (n+2)).map (TopCat.ofHom (suspMap (suspMap f)).hom)
      (e.symm 1)) • x
end IndexGeometry.TOP05.IncidenceIntegral
