import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.RealProjectiveRing
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Algebra.Field.ZMod

noncomputable section
open CategoryTheory P202Specs.SpheresDisks P202Specs.RealProjectiveHomology
open P202Specs.RealProjectiveRing P202Specs.CupProduct P202Specs.SingularChains
open P202Specs.CohomologyPairs
namespace IndexGeometry.TOP05.RealProjectiveSpec

abbrev F := ZMod 2

/-- Weak direct limit with the quotient topology from the disjoint union. -/
inductive Step : (Σ n, ↥(sphere n)) → (Σ n, ↥(sphere n)) → Prop where
  | extend (n m : ℕ) (h : n ≤ m) (x : sphere n) :
    Step ⟨n,x⟩ ⟨m,standardSphereInclusion n m h x⟩

abbrev E := Quot Step
def stage (n : ℕ) : C(sphere n, E) :=
  ⟨fun x => Quot.mk Step ⟨n,x⟩, continuous_quot_mk.comp continuous_sigmaMk⟩

inductive Orbit : E → E → Prop where
  | flip (n : ℕ) (x : sphere n) : Orbit (stage n x) (stage n (antipodal n x))

abbrev B := Quot Orbit
abbrev RP := TopCat.of B
def projection : TopCat.of E ⟶ RP :=
  TopCat.ofHom ⟨Quot.mk Orbit, continuous_quot_mk⟩

def inclusion (n : ℕ) : projective n ⟶ RP :=
  TopCat.ofHom {
    toFun := Quotient.lift (fun x => projection (stage n x)) (by
      intro x y h
      rcases h with h | h
      · rw [Subtype.ext h]
      · have e : x = antipodal n y := Subtype.ext h
        rw [e]
        exact (Quot.sound (Orbit.flip n y)).symm)
    continuous_toFun := by apply continuous_quot_lift; exact (projection.hom.continuous.comp (stage n).continuous) }

def classifyingSpace : Prop :=
  ContractibleSpace E ∧ IsCoveringMap projection ∧
  ∀ n (x : sphere n), stage n x ≠ stage n (antipodal n x) ∧
    ∀ y : E, projection y = inclusion n (quotientMap n x) ↔
      y = stage n x ∨ y = stage n (antipodal n x)

/-- The characteristic homomorphism on loops is the change of sheet. -/
def Detects {X Y : TopCat.{0}} (p : Y ⟶ X) (u : H F X 1) : Prop :=
  ∃ a : (ordinaryCochains F F X).cycles 1,
    (ordinaryCochains F F X).homologyπ 1 a = u ∧
    ∀ s : Simplex Y 1, let t : Simplex X 1 := (TopCat.toSSet.map p).app _ s
      face 0 t = face 1 t →
        (cocycleValue F X 1 a (Finsupp.single t 1) = 0 ↔ face 0 s = face 1 s)

def cellular : Prop := P202Specs.RealProjectiveHomology.Expected.cellularModel

def stableRestriction : Prop :=
  ∀ n k : ℕ, k ≤ n → Function.Bijective (hPullback F (inclusion n) k)

def universalClass : Prop :=
  ∃ x : H F RP 1, Detects projection x ∧
    (∀ n, Detects (quotientMap n) (hPullback F (inclusion n) 1 x)) ∧
    ∀ n, 1 ≤ n → hPullback F (inclusion n) 1 x ≠ 0

def finiteRing : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,0} F) (n : ℕ) (u : H F (projective n) 1),
    (1 ≤ n → u ≠ 0) →
    ∃ P : Presentation n (μ.ring (projective n)), P.powers = cupPower (μ.ring _) u

def calculation : Prop :=
  ∀ μ : NaturalCohomologyRing.{0,0} F,
    letI := (μ.ring RP).gradedRing
    letI := (μ.ring RP).algebra
    ∃ (x : H F RP 1) (e : Polynomial F ≃ₐ[F] HStar F RP),
      Detects projection x ∧
      (∀ k, e (Polynomial.X ^ k) = DirectSum.of _ k (cupPower (μ.ring RP) x k)) ∧
      (∀ k, Function.Bijective (fun r : F => r • cupPower (μ.ring RP) x k)) ∧
      ∀ n, Detects (quotientMap n) (hPullback F (inclusion n) 1 x) ∧
        ∃ P : Presentation n (μ.ring (projective n)),
          ∀ k, hPullback F (inclusion n) k (cupPower (μ.ring RP) x k) = P.powers k

end IndexGeometry.TOP05.RealProjectiveSpec
