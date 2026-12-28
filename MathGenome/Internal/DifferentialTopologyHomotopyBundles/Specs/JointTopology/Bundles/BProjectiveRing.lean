import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLineValue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGrassCW
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.RealProjectiveRing
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.ComplexProjectiveRing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory P202Specs P202Specs.CupProduct P202Specs.CohomologyPairs
open scoped DirectSum
namespace JointTopology.ProjectiveRingSpec
open Bundles.Projective DiskSpec LinearSignSpec
universe u
abbrev X (K : Type) [RCLike K] (n : ℕ) := TopCat.of (Lines K n)
abbrev forward {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    TopCat.of A ⟶ TopCat.of B := (TopCat.isoOfHomeo e).hom

def RealMap (n : ℕ) (e : RealProjectiveHomology.Space n ≃ₜ Lines ℝ n) :=
  ∀ x, (e (RealProjectiveHomology.quotientMap n x)).space =
    Submodule.span ℝ {pad (n := n) (fun i => x.val i)}

def ComplexMap (n : ℕ) (e : P202.ComplexProjective.Space n ≃ₜ Lines ℂ n) :=
  ∀ v, (e (P202.ComplexProjective.quotientMap n v)).space = Submodule.span ℂ {pad v.val}

open RealProjectiveRing in
def realType : Prop := ∀ (μ : NaturalCohomologyRing.{0,0} (ZMod 2)) (n : ℕ)
    (e : RealProjectiveHomology.Space n ≃ₜ Lines ℝ n), RealMap n e →
  letI := (μ.ring (X ℝ n)).gradedRing
  letI := (μ.ring (X ℝ n)).algebra
  ∃ (v : H (ZMod 2) (X ℝ n) 1)
    (a : TruncatedPolynomial (ZMod 2) n ≃ₐ[ZMod 2] HStar (ZMod 2) (X ℝ n)),
    a (variableClass (ZMod 2) n) = DirectSum.of _ 1 v ∧
    (DirectSum.of _ 1 v)^(n+1) = 0 ∧
    (∀ i, i ≤ n → Function.Bijective (fun r : ZMod 2 => r • cupPower (μ.ring _) v i)) ∧
    ∃ F : FundamentalData n, kronecker _ n
      (hPullback (ZMod 2) (forward e) n (cupPower (μ.ring _) v n)) F.fundamental = 1

open ComplexProjectiveRing in
def complexType : Prop := ∀ (μ : NaturalCohomologyRing.{0,0} ℤ) (n : ℕ)
    (e : P202.ComplexProjective.Space n ≃ₜ Lines ℂ n), ComplexMap n e →
  letI := (μ.ring (X ℂ n)).gradedRing
  ∃ (v : H ℤ (X ℂ n) 2) (a : truncatedPolynomial n ≃+* HStar ℤ (X ℂ n)),
    GeometricGenerator n (μ.ring _) (hPullback ℤ (forward e) 2 v) ∧
    a (polynomialClass n Polynomial.X) = DirectSum.of _ 2 v ∧
    (DirectSum.of _ 2 v)^(n+1) = 0 ∧
    ∀ i, i ≤ n → ∃ b : H ℤ (X ℂ n) (2*i),
      Function.Bijective (fun z : ℤ => z • b) ∧
      (DirectSum.of _ 2 v)^i = DirectSum.of _ (2*i) b

def Rep {R : Type u} [CommRing R] {Y : TopCat.{0}} {d : ℕ}
    (v : H R Y d) (f : SingularChains.Simplex Y d → R) : Prop :=
  ∃ a : (ordinaryCochains R R Y).cycles (d : ℤ),
    (ordinaryCochains R R Y).homologyπ (d : ℤ) a = v ∧
    ∀ s, cocycleValue R Y d a (Finsupp.single s 1) = f s

def coefficientsType : Prop := ∀ (n : ℕ) (v : H ℤ (X ℂ n) 2)
    (C : CohomologyRing ℤ (X ℂ n)),
  (letI := C.gradedRing
   ∀ i, i ≤ n → ∃ b : H ℤ (X ℂ n) (2*i), Function.Bijective (fun z : ℤ => z • b) ∧
      (DirectSum.of _ 2 v)^i = DirectSum.of _ (2*i) b) →
  ∀ (R : Type u) [CommRing R] (D : CohomologyRing R (X ℂ n)),
  letI := D.gradedRing
  ∃ w : H R (X ℂ n) 2, (∀ f, Rep v f → Rep w (fun s => (f s : R))) ∧
    Function.Bijective (fun c : Fin (n+1) → R =>
      ∑ i, c i • (DirectSum.of _ 2 w)^(i.val))

/-- Coordinate functionals give local frames of the actual dual line. -/
structure Dual {K : Type} [RCLike K] {n : ℕ} (V : VBundle ℝ (Lines K n)) where
  identify : ∀ p : Lines K n, V.E p ≃+ (p.space →ₗ[K] K)
  scalar : ∀ p (t : ℝ) v, identify p (t • v) = (RCLike.ofReal t : K) • identify p v
  coord : Fin (n+1) → ∀ p : Lines K n, K → V.E p
  formula : ∀ i p t v, identify p (coord i p t) v = t * v.val i.val
  cont : ∀ i, Continuous (fun z : Lines K n × K => (⟨z.1, coord i z.1 z.2⟩ : V.Total))

open EulerSpec LocalSystems Top03Specs.LocalSingular
attribute [-instance] AddCommGroup.toIntModule

structure Data (K R : Type) [RCLike K] [CommRing R] (n d : ℕ)
    (std : E d → K) where
  V : VBundle ℝ (Lines K n)
  rank : V.rank = d
  pos : 0 < V.rank
  dual : Dual V
  O : BOrientationSpec.Orientation V
  φ : O.system ⟶ constant (X K n) (ModuleCat.of ℤ R)
  normalized : ∀ i p, p ∈ domain i → ∃ b : BOrientationSpec.Frame V p,
    (∀ z, b z = dual.coord i p (std (rank ▸ z))) ∧
    ∀ g, Oriented ℤ b 1 g → φ.app ⟨p⟩ (O.fiber p g) = (1 : R)

def Matches {K R : Type} [RCLike K] [CommRing R] {n d : ℕ} {std : E d → K}
    (D : Data K R n d std) (v : H R (X K n) d) : Prop :=
  ∀ a : ThomSpec.cycles ℤ (base (Lines K n)) D.O.system D.V.rank,
    Submodule.Quotient.mk a = integralEuler D.V D.O D.pos →
    Rep (d := D.V.rank) (D.rank.symm ▸ v)
      (fun s => D.φ.app ⟨vertex s 0⟩ (a.val.val s))

abbrev RealData (n : ℕ) := Data ℝ (ZMod 2) n 1 (fun z => z 0)
abbrev ComplexData (n : ℕ) := Data ℂ ℤ n 2 (fun z => (z 0 : ℂ) + Complex.I * z 1)

def realEulerType : Prop := ∀ n, Nonempty (RealData n) ∧
  ∀ (D : RealData n) (v : H (ZMod 2) (X ℝ n) 1),
    (0 < n → Function.Bijective (fun r : ZMod 2 => r • v)) → Matches D v

def complexEulerType : Prop := ∀ n, Nonempty (ComplexData n) ∧
  ∀ (D : ComplexData n) (v : H ℤ (X ℂ n) 2)
    (e : P202.ComplexProjective.Space n ≃ₜ Lines ℂ n), ComplexMap n e →
    ∀ C, ComplexProjectiveRing.GeometricGenerator n C (hPullback ℤ (forward e) 2 v) →
    Matches D v

open ComplexProjectiveRing RelativeSingularChains LocalOrientation in
def positiveType : Prop := ∀ n (F : ComplexFundamentalData n),
  ∃ A : DiskSpec.punctured (2*n) ⟶ localPair (P202.ComplexProjective.Space n) (projectiveOrigin n),
    (∀ z : E (2*n), A.map z = P202.ComplexProjective.affineChart n n le_rfl
      (fun j => (z ⟨2*j.val, by omega⟩ : ℂ) + Complex.I * z ⟨2*j.val+1, by omega⟩)) ∧
    ∃ g, Oriented ℤ (ContinuousLinearEquiv.refl ℝ (E (2*n))) 1 g ∧
      (relativeHomologyFunctor ℤ ℤ (2*n : ℕ)).map A g = F.orientation.val (projectiveOrigin n)

open P202.Cellular Bundles.Grass Bundles.Grass.Schubert in
def cellsType : Prop := ∀ (K : Type) [RCLike K],
  ∃ cw : ∀ n, CWStructure (Lines K n),
    letI : ∀ n, CWStructure (Lines K n) := cw
    ∃ l : ∀ n, (Σ d, Cell (Lines K n) d) ≃ Fin (n+1),
      (∀ n d c, d = Module.finrank ℝ K * (l n ⟨d,c⟩).val) ∧
      ∀ n m (h : n ≤ m) d (c : Cell (Lines K n) d),
        ∃ b : Cell (Lines K m) d, (l m ⟨d,b⟩).val = (l n ⟨d,c⟩).val ∧
          ∀ z, inclusion h (characteristic _ d c z) = characteristic _ d b z
end JointTopology.ProjectiveRingSpec
