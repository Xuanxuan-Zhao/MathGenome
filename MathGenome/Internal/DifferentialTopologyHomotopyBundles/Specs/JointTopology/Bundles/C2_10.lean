import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveRing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_1
import Mathlib.Algebra.Polynomial.Div

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory P202Specs P202Specs.CupProduct P202Specs.CohomologyPairs
open scoped DirectSum
namespace JointTopology.ProjectiveFormula
open Bundles.Frames DiskSpec LinearSignSpec EulerSpec LocalSystems
universe u w
variable {K R : Type} [RCLike K] [CommRing R] {X : Type w} [TopologicalSpace X]
  (V : VBundle K X) {d : ℕ}

abbrev P := TopCat.of (Projective V)
abbrev Projection (π : P V ⟶ TopCat.of X) := ∀ p : Projective V, π p = p.base

/-- A real model of the dual tautological bundle. Evaluation is continuous
on the fibre product with the tautological line. The ordered frame on K
determines the normalization of the coefficient morphism. -/
structure DualData (R : Type) [CommRing R] (std : E d → K) where
  W : VBundle ℝ (Projective V)
  rank : W.rank = d
  pos : 0 < W.rank
  identify : ∀ p : Projective V, W.E p ≃+ (p.line.val →ₗ[K] K)
  scalar : ∀ p (t : ℝ) v, identify p (t • v) = (RCLike.ofReal t : K) • identify p v
  evaluation : Continuous (fun z : {z : W.Total × Tautological V // z.1.1 = z.2.base} =>
    identify z.val.2.base (z.property ▸ z.val.1.2) z.val.2.vector)
  O : BOrientationSpec.Orientation W
  φ : O.system ⟶ constant (P V) (ModuleCat.of ℤ R)
  normalized : ∀ p, ∃ (b : BOrientationSpec.Frame W p) (l : p.line.val →ₗ[K] K),
    l ≠ 0 ∧ (∀ z, identify p (b z) = std (rank ▸ z) • l) ∧
    ∀ g, Oriented ℤ b 1 g → φ.app ⟨p⟩ (O.fiber p g) = (1 : R)

def Rep {S : Type u} [CommRing S] {Y : TopCat.{w}} {n : ℕ}
    (v : H S Y n) (f : SingularChains.Simplex Y n → S) : Prop :=
  ∃ a : (ordinaryCochains S S Y).cycles (n : ℤ),
    (ordinaryCochains S S Y).homologyπ (n : ℤ) a = v ∧
    ∀ s, cocycleValue S Y n a (Finsupp.single s 1) = f s

attribute [-instance] AddCommGroup.toIntModule in
def Euler (std : E d → K) (v : H R (P V) d) : Prop :=
  Nonempty (DualData V R std) ∧
  ∀ (D : DualData V R std) (a : ThomSpec.cycles ℤ (base (Projective V)) D.O.system D.W.rank),
    Submodule.Quotient.mk a = integralEuler D.W D.O D.pos →
    Rep (n := D.W.rank) (D.rank.symm ▸ v)
      (fun s => D.φ.app ⟨Top03Specs.LocalSingular.vertex s 0⟩ (a.val.val s))

section Algebra
variable {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (x : B) (r : ℕ)
def expand (a : Fin r → A) := ∑ i, f (a i) * x ^ i.val

def relation (a : Fin r → A) := Polynomial.X ^ r +
  ∑ i, Polynomial.C (a i) * Polynomial.X ^ i.val

def Presentation (a : Fin r → A) : Prop :=
  (∀ b, Commute b x) ∧ ∃ e : Polynomial A →+* B,
    (∀ c, e (Polynomial.C c) = f c) ∧ e Polynomial.X = x ∧
    Function.Surjective e ∧ ∀ p, e p = 0 ↔ relation r a ∣ p
end Algebra

def BasisLaw {S : Type u} [CommRing S] (π : P V ⟶ TopCat.of X)
    (μ : NaturalCohomologyRing.{u,w} S) (v : H S (P V) d) : Prop :=
  letI := (μ.ring (TopCat.of X)).gradedRing
  letI := (μ.ring (TopCat.of X)).algebra
  letI := (μ.ring (P V)).gradedRing
  letI := (μ.ring (P V)).algebra
  Function.Bijective (expand (μ.pullback π).toRingHom (DirectSum.of _ d v) V.rank)

/-- Index j is the exponent of the variable, hence the coefficient is a_(r-j). -/
abbrev Coeff (R : Type) [CommRing R] (d : ℕ) :=
  ∀ j : Fin V.rank, H R (TopCat.of X) (d * (V.rank - j.val))

def liftCoeff (a : Coeff V R d) (j : Fin V.rank) : HStar R (TopCat.of X) :=
  DirectSum.of _ _ (a j)

def Equation (π : P V ⟶ TopCat.of X) (μ : NaturalCohomologyRing.{0,w} R)
    (v : H R (P V) d) (a : Coeff V R d) : Prop :=
  letI := (μ.ring (TopCat.of X)).gradedRing
  letI := (μ.ring (TopCat.of X)).algebra
  letI := (μ.ring (P V)).gradedRing
  letI := (μ.ring (P V)).algebra
  let x := DirectSum.of (H R (P V)) d v
  x ^ V.rank + expand (μ.pullback π).toRingHom x V.rank (liftCoeff V a) = 0

def Formula (R : Type) [CommRing R] (std : E d → K) : Prop :=
  ∃ π : P V ⟶ TopCat.of X, Projection V π ∧
  (V.rank = 0 → IsEmpty (Projective V)) ∧
  ∃ v : H R (P V) d, Euler V std v ∧
  ∀ μ : NaturalCohomologyRing.{0,w} R,
    letI := (μ.ring (TopCat.of X)).gradedRing
    letI := (μ.ring (TopCat.of X)).algebra
    letI := (μ.ring (P V)).gradedRing
    letI := (μ.ring (P V)).algebra
    BasisLaw V π μ v ∧ ∃ a : Coeff V R d, Equation V π μ v a ∧
      (∀ b, Equation V π μ v b → b = a) ∧
      Presentation (μ.pullback π).toRingHom (DirectSum.of _ d v) V.rank (liftCoeff V a) ∧
      ∀ (Y : Type w) [TopologicalSpace Y] (g : C(Y,X))
        (q : P (V.pullback g) ⟶ TopCat.of Y), Projection (V.pullback g) q →
        ∀ z : H R (P (V.pullback g)) d, Euler (V.pullback g) std z →
        Equation (V.pullback g) q μ z (fun j =>
          hPullback R (TopCat.ofHom g) _ (a j))

def realType : Prop := ∀ (X : Type w) [TopologicalSpace X] (V : VBundle ℝ X),
  Formula V (ZMod 2) (d := 1) (fun z => z 0)

def complexType : Prop := ∀ (X : Type w) [TopologicalSpace X] (V : VBundle ℂ X),
  Formula V ℤ (d := 2) (fun z => (z 0 : ℂ) + Complex.I * z 1)

def changeType : Prop := ∀ (X : Type w) [TopologicalSpace X] (V : VBundle ℂ X)
    (S : Type u) [CommRing S],
  ∃ (π : P V ⟶ TopCat.of X), Projection V π ∧
  ∃ (v : H ℤ (P V) 2) (z : H S (P V) 2),
    Euler V (fun t => (t 0 : ℂ) + Complex.I * t 1) v ∧
    (∀ f, Rep v f → Rep z (fun s => (f s : S))) ∧
    ∀ μ : NaturalCohomologyRing.{u,w} S, BasisLaw V π μ z
end JointTopology.ProjectiveFormula
