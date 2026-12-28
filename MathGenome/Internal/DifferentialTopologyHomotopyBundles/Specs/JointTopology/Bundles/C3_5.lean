import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BCPTangent
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveRing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_16
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

noncomputable section
namespace JointTopology.ProjectiveTangent
open Bundles.Projective
open scoped ComplexConjugate ContDiff
def radiusSq (p : ℂ × ℝ) := Complex.normSq p.1 + p.2 ^ 2
def ball : Set (ℂ × ℝ) := {p | radiusSq p ≤ 1}
def surface : Set (ℂ × ℝ) := {p | radiusSq p = 1}
def reflect (p : ℂ × ℝ) : ℂ × ℝ := (conj p.1,-p.2)
def stereo (p : ℂ × ℝ) : ℂ := p.1 / ((1 - p.2 : ℝ) : ℂ)
def param (z : ℂ) : ℂ × ℝ :=
  ((2 / (1 + Complex.normSq z) : ℝ) • z, 1 - 2 / (1 + Complex.normSq z))

/-- The two affine charts agree with the two stereographic coordinates.
The conjugation on the opposite plane gives the holomorphic overlap 1/z. -/
def sphereType : Prop :=
  frontier ball = surface ∧ ContDiff ℝ ∞ param ∧ ContDiff ℝ ∞ (reflect ∘ param) ∧
  ContDiffOn ℝ ∞ stereo {p | p.2 ≠ 1} ∧ ContDiffOn ℝ ∞ (stereo ∘ reflect) {p | p.2 ≠ -1} ∧
  (∀ z, param z ∈ surface ∧ stereo (param z) = z) ∧
  ∃ (G : Geometry ℂ 1 2) (e : surface ≃ Lines ℂ 1),
    ∀ p : surface,
      (e p ∈ domain 0 ↔ p.val.2 ≠ 1) ∧
      (e p ∈ domain 1 ↔ p.val.2 ≠ -1) ∧
      (p.val.2 ≠ 1 → G.coords.symm (G.chart 0 (e p)).val 0 = stereo p.val ∧
        param (stereo p.val) = p.val) ∧
      (p.val.2 ≠ -1 → G.coords.symm (G.chart 1 (e p)).val 0 = stereo (reflect p.val) ∧
        reflect (param (stereo (reflect p.val))) = p.val)
end JointTopology.ProjectiveTangent

namespace JointTopology.ProjectiveTangent
open CategoryTheory Bundles.Projective Characteristic P202Specs P202Specs.CupProduct
open SmoothManifolds.TangentBundleData SmoothManifolds.TangentData
open P202Specs.ComplexProjectiveRing P202Specs.CohomologyPairs P202Specs.SingularChains
open scoped Bundle
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- Agreement with intrinsic tangent coordinates on the entire affine cover. -/
def ModelsTangent {m : ℕ} (T : VBundle ℂ (CP.X m)) : Prop :=
  T.rank = m ∧ ∃ (G : Geometry ℂ m (m*2)) (B : TangentBundleStructure G.model)
    (e : ∀ p, TangentSpace G.model p ≃ₗ[ℝ] T.underlyingReal.E p)
    (a : T.F ≃ₗ[ℂ] CP.Z m),
    ∀ i, ∃ t : Bundle.Trivialization T.F (Bundle.TotalSpace.proj (E := T.E)),
      t.IsLinear ℂ ∧ t.baseSet = (G.chart i).source ∧
      ∀ p (hp : p ∈ (G.chart i).source) v,
        a (t ⟨p,e p v⟩).2 = G.coords.symm (B.fiberCoordinates.equiv _ (G.smooth i) p hp v)

def ModelsDual {m : ℕ} (D : VBundle ℂ (CP.X m)) : Prop :=
  D.rank = 1 ∧ ∃ d : ProjectiveRingSpec.Dual D.underlyingReal,
    ∀ p (c : ℂ) (v : D.E p), d.identify p (c • v) = c • d.identify p v

abbrev space (m : ℕ) := TopCat.of (CP.X m)
abbrev totalCh {Y : Type} [TopologicalSpace Y] (μ : NaturalCohomologyRing.{0,0} ℤ)
    (T : VBundle ℂ Y) := total μ (d := 2) (fun z => (z 0 : ℂ) + Complex.I * z 1) T

def unstableType : Prop := ∀ {Y : Type} [TopologicalSpace Y] (T : VBundle ℝ Y),
  let V := T.sum (VBundle.trivial ℝ Y 1)
  ∃ s : ∀ y, V.E y, Continuous (fun y => (⟨y,s y⟩ : V.Total)) ∧ (∀ y, s y ≠ 0) ∧
    ∀ (O : BOrientationSpec.Orientation V) (h : 0 < V.rank), EulerSpec.integralEuler V O h = 0

def classesType : Prop := ∀ (m : ℕ) (μ : NaturalCohomologyRing.{0,0} ℤ)
    (ν : NaturalCohomologyRing.{0,0} (ZMod 2)),
  letI := (μ.ring (space m)).gradedRing
  letI := (ν.ring (space m)).gradedRing
  ∃ (T D : VBundle ℂ (CP.X m)), ModelsTangent T ∧ ModelsDual D ∧
    let u := chern μ D 1
    let U := DirectSum.of (H ℤ (space m)) 2 u
    ∃ (v : H (ZMod 2) (space m) 2) (b : H ℤ (space m) (2*m))
      (a : truncatedPolynomial m ≃+* HStar ℤ (space m))
      (e : P202.ComplexProjective.Space m ≃ₜ CP.X m) (F : ComplexFundamentalData m),
      ProjectiveRingSpec.ComplexMap m e ∧ a (polynomialClass m Polynomial.X) = U ∧
      (∀ f, ProjectiveFormula.Rep u f → ProjectiveFormula.Rep v (fun s => (f s : ZMod 2))) ∧
      U^m = DirectSum.of _ (2*m) b ∧
      let eval := fun x : H ℤ (space m) (2*m) =>
        UniversalCoefficientsCohomology.evaluation ℤ ℤ (ordinaryComplex ℤ ℤ (space m))
          ((2*m : ℕ) : ℤ) x ((homologyFunctor ℤ ℤ ((2*m : ℕ) : ℤ)).map
            (ProjectiveRingSpec.forward e) F.fundamental)
      eval b = 1 ∧ totalCh μ T = (1+U)^(m+1) ∧
      total ν (d := 1) (fun z => z 0) T.underlyingReal =
        (1+DirectSum.of _ 2 v)^(m+1) ∧
      (∀ C : Complexification T.underlyingReal,
        totalCh μ C.W = (1-U^2)^(m+1) ∧
        ∀ i, DirectSum.of _ (4*i) (pontryaginValue μ C i) =
          (m+1).choose i • U^(2*i)) ∧
      (∃ (h : T.underlyingReal.rank = 2*m) (hT : T.rank = m),
        (∀ k : T.underlyingReal.rank = 0, ZeroTop T.underlyingReal k (by omega) ((m+1) • b)) ∧
        ∀ hr : 0 < T.underlyingReal.rank, ∀ O : BOrientationSpec.Orientation T.underlyingReal,
          ∃ φ : O.system ⟶ LocalSystems.constant (space m) (ModuleCat.of ℤ ℤ),
            (∀ x t, ComplexFrame T (by omega) x t →
              ∀ g, LinearSignSpec.Oriented ℤ t 1 g → φ.app ⟨x⟩ (O.fiber x g) = (1 : ℤ)) ∧
            ReadsTop T.underlyingReal h hr O φ ((m+1) • b)) ∧
      eval ((m+1) • b) = (m+1 : ℤ) ∧ (m = 1 → eval ((m+1) • b) = 2)
end JointTopology.ProjectiveTangent
