import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.LineClasses
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveRing

noncomputable section
open CategoryTheory JointTopology JointTopology.Bundles Projective LineSpaces
open P202Specs.CupProduct P202Specs.ComplexProjectiveRing ProjectiveRingSpec P202.Cellular
open scoped DirectSum
namespace IndexGeometry.TOP05.ComplexProjectiveSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

abbrev limitSpace := TopCat.of (Infinite ℂ)

def stage (n : ℕ) : C(Lines ℂ n, Infinite ℂ) :=
  ⟨Grass.extendPlane le_top, continuous_iSup_rng (i := n+1) continuous_coinduced_rng⟩

abbrev restrict (n k : ℕ) := hPullback ℤ (TopCat.ofHom (stage n)) k

def finitePresentation (μ : NaturalCohomologyRing.{0,0} ℤ) (n : ℕ)
    (v : H ℤ (X ℂ n) 2) : Prop :=
  letI := (μ.ring (X ℂ n)).gradedRing
  (∃ e : P202.ComplexProjective.Space n ≃ₜ Lines ℂ n, ComplexMap n e ∧
    GeometricGenerator n (μ.ring _) (hPullback ℤ (forward e) 2 v)) ∧
  (∃ a : truncatedPolynomial n ≃+* HStar ℤ (X ℂ n),
    a (polynomialClass n Polynomial.X) = DirectSum.of _ 2 v) ∧
  (DirectSum.of _ 2 v)^(n+1) = 0 ∧
  ∀ i, i ≤ n → ∃ b : H ℤ (X ℂ n) (2*i),
    Function.Bijective (fun z : ℤ => z • b) ∧
    (DirectSum.of _ 2 v)^i = DirectSum.of _ (2*i) b

def infinitePresentation (μ : NaturalCohomologyRing.{0,0} ℤ)
    (v : H ℤ limitSpace 2) : Prop :=
  letI := (μ.ring limitSpace).gradedRing
  ∀ i : ℕ, Subsingleton (H ℤ limitSpace (2*i+1)) ∧
    ∃ b : H ℤ limitSpace (2*i), Function.Bijective (fun z : ℤ => z • b) ∧
      (DirectSum.of _ 2 v)^i = DirectSum.of _ (2*i) b

def calculation : Prop :=
  Nonempty (NaturalCohomologyRing.{0,0} ℤ) ∧
  Nonempty (Grass.Schubert.Model ℂ 1) ∧
  (∀ n k, k ≤ 2*n → Function.Bijective (restrict n k)) ∧
  ∃ (a : H ℤ limitSpace 2) (c : LineClass.Classifier ℂ ℤ 2),
    LineClass.Classifies a c ∧ LineClass.AdditiveLaws c ∧
    (∃ g, fundamental g ∧ eval (restrict 1 2 (-a)) g = 1) ∧
    (∀ T : VBundle ℂ (Infinite ℂ), LineClass.Taut T → ∀ h : T.rank = 1,
      ∃ d : T.dual.rank = 1, (∀ [CWStructure (Infinite ℂ)], c T.dual d = -a) ∧
        ∀ n [CWStructure (Lines ℂ n)], c (T.dual.pullback (stage n)) d = restrict n 2 (-a)) ∧
    (∀ n m (h : n ≤ m), ∃ f : C(Lines ℂ n, Lines ℂ m),
      (∀ x, f x = inclusion h x) ∧
      hPullback ℤ (TopCat.ofHom f) 2 (restrict m 2 (-a)) = restrict n 2 (-a) ∧
      ∀ k, k ≤ 2*n → Function.Bijective (hPullback ℤ (TopCat.ofHom f) k)) ∧
    ∀ μ : NaturalCohomologyRing.{0,0} ℤ,
      (∀ n, finitePresentation μ n (restrict n 2 (-a))) ∧ infinitePresentation μ (-a)

end IndexGeometry.TOP05.ComplexProjectiveSpec
