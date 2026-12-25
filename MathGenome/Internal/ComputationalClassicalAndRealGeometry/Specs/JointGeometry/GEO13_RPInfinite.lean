import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EMSpaces
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CohomologyRing
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.RealProjectiveRing
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees
import Mathlib.Topology.Covering.Deck

/-! The weak union of the coordinate spheres and its real projective quotient. -/
noncomputable section

open CategoryTheory Topology
open scoped DirectSum

namespace JointGeometry.RPInfinite.Specs

open P202Specs.SpheresDisks (sphere)
open P202Specs.RealProjectiveHomology (projective quotientMap)
open P202Specs.RealProjectiveRing (standardInclusion cupPower)
open P202Specs.CupProduct (H HStar hPullback)
open JointGeometry.Spectra.Specs (BasedSpace BasedCW BasedMap based)
open JointGeometry.EMSpaces.Specs (F₂ HasHomotopyGroups Represents)
open JointGeometry.SpaceCofibers.Specs (HasBasedInverse)

/-- Extension of a finite unit vector by zero. -/
def coordinates (n : ℕ) (x : sphere n) (i : ℕ) : ℝ :=
  if h : i < n + 1 then x.val ⟨i, h⟩ else 0

/-- The union of the coordinate unit spheres as a set of sequences. -/
def Sphere := {v : ℕ → ℝ // ∃ (n : ℕ) (x : sphere n), coordinates n x = v}

def sphereStage (n : ℕ) (x : sphere n) : Sphere :=
  ⟨coordinates n x, n, x, rfl⟩

instance : TopologicalSpace Sphere :=
  ⨆ n : ℕ, TopologicalSpace.coinduced (sphereStage n) inferInstance

lemma continuous_sphereStage (n : ℕ) : Continuous (sphereStage n) :=
  continuous_iff_coinduced_le.mpr (le_iSup (fun m : ℕ =>
    TopologicalSpace.coinduced (sphereStage m) inferInstance) n)

def antipode (x : Sphere) : Sphere :=
  ⟨-x.val, by
    obtain ⟨n, a, ha⟩ := x.property
    refine ⟨n, P202Specs.RealProjectiveHomology.antipodal n a, ?_⟩
    rw [← ha]
    funext i
    by_cases h : i < n + 1 <;>
      simp [coordinates, h, P202Specs.RealProjectiveHomology.antipodal]⟩

def antipodalSetoid : Setoid Sphere where
  r x y := x.val = y.val ∨ x.val = -y.val
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      rintro x y (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, neg_neg])
    trans := by
      rintro x y z (h | h) (k | k)
      · exact Or.inl (h.trans k)
      · exact Or.inr (h.trans k)
      · exact Or.inr (by rw [h, k])
      · exact Or.inl (by rw [h, k, neg_neg]) }

abbrev Projective := Quotient antipodalSetoid
abbrev space : TopCat := TopCat.of Projective

def projection : Sphere → Projective := Quotient.mk antipodalSetoid

/-- Standard finite subspaces induced by the very same antipodal quotient. -/
def stage (n : ℕ) : projective n ⟶ space :=
  TopCat.ofHom ⟨Quotient.map (sphereStage n) (by
    intro x y h
    change x.val = y.val ∨ x.val = -y.val at h
    change coordinates n x = coordinates n y ∨ coordinates n x = -coordinates n y
    rcases h with h | h
    · exact Or.inl (congrArg (coordinates n) (Subtype.ext h))
    · right
      funext i
      by_cases hi : i < n + 1 <;> simp [coordinates, hi, h]), by
    apply continuous_quot_lift
    exact continuous_quot_mk.comp (continuous_sphereStage n)⟩

def spherePoint : Sphere :=
  sphereStage 0 ⟨EuclideanSpace.single (0 : Fin 1) (1 : ℝ), by simp⟩

def basedProjective : BasedSpace := based Projective (projection spherePoint)

abbrev μ := JointGeometry.CohomologyRing.Specs.naturalRing.{0}

/-- The degree-one comparison dual to the canonical augmented-to-ordinary
singular chain map. -/
def toReduced (X : TopCat.{0}) :
    Homology.Specs.HC F₂ X 1 ⟶ Homology.Specs.reducedHC F₂ X 1 :=
  HomologicalComplex.homologyMap
    ((P202Specs.CohomologyPairs.dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map
      (P202.Homology.CellularDegrees.PositiveComparison.reducedToOrdinary F₂ F₂ X).op) 1

namespace Expected

/-- The antipodal map is the universal double cover, with its actual deck group. -/
def universalDoubleCover : Prop :=
  IsCoveringMap projection ∧ ContractibleSpace Sphere ∧
    Nonempty (deck projection ≃* Multiplicative F₂)

/-- The geometric model with its specified point is a K(F₂,1), and compares
by a based homotopy equivalence to the representing CW stage. -/
def identifiesKOne : Prop :=
  ∃ L : BasedCW.{0}, L.toBasedSpace = basedProjective ∧ HasHomotopyGroups 1 L ∧
    ∀ (K : BasedCW.{0}) (ι : Homology.Specs.reducedHC F₂ K.space 1),
      HasHomotopyGroups 1 K → Represents 1 K ι →
      ∃ f : BasedMap L.toBasedSpace K.toBasedSpace, HasBasedInverse f

/-- The finite rings are the actual singular cup rings on the quotients. -/
def finitePresentation : Prop :=
  ∀ n : ℕ, Nonempty (P202Specs.RealProjectiveRing.Presentation n (μ.ring (projective n)))

/-- Compatibility, identification with the finite subspaces, and stabilization
of restriction in each cohomology degree. -/
def skeletalComparison : Prop :=
  (∀ n, IsEmbedding (stage n)) ∧
  (∀ n m (h : n ≤ m), standardInclusion n m h ≫ stage m = stage n) ∧
  (∀ m n : ℕ, n ≤ m → Function.Bijective (hPullback F₂ (stage m) n))

/-- The full graded singular ring is polynomial, with the degree-one
generator restricting to the generators of every positive finite stage. -/
def polynomialPresentation : Prop :=
  letI := (μ.ring space).gradedRing
  letI := (μ.ring space).algebra
  ∃ (u : H F₂ space 1) (e : Polynomial F₂ ≃ₐ[F₂] HStar F₂ space),
    (∀ n : ℕ, e (Polynomial.X ^ n) =
      DirectSum.of (H F₂ space) n (cupPower (μ.ring space) u n)) ∧
    ∀ m n : ℕ, n ≤ m →
      Function.Bijective (fun r : F₂ =>
        r • hPullback F₂ (stage m) n (cupPower (μ.ring space) u n))

/-- The polynomial generator on a representing stage is its fundamental
class under the canonical comparison between ordinary and reduced cohomology. -/
def fundamentalPresentation : Prop :=
  ∀ (K : BasedCW.{0}) (ι : Homology.Specs.reducedHC F₂ K.space 1),
    HasHomotopyGroups 1 K → Represents 1 K ι →
    letI := (μ.ring K.space).gradedRing
    letI := (μ.ring K.space).algebra
    ∃ (u : H F₂ K.space 1) (e : Polynomial F₂ ≃ₐ[F₂] HStar F₂ K.space),
      toReduced K.space u = ι ∧
      ∀ n : ℕ, e (Polynomial.X ^ n) =
        DirectSum.of (H F₂ K.space) n (cupPower (μ.ring K.space) u n)

end Expected
end JointGeometry.RPInfinite.Specs
