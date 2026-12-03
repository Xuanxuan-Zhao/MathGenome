import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.RelativeDiskHomotopy
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.GoodPairQuotient

/-! Relative Hurewicz in the first possible nonzero degree. The relative
group is the homotopy group one degree lower of the homotopy fiber of the
inclusion. Uncurrying supplies the relative disk that defines its Hurewicz map. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Set
open scoped unitInterval Topology

universe u
namespace KTheoryFoundations.RelativeHurewiczSpec

open TopologyModelSpec
open P202.Cellular
open P202Specs.RelativeSingularChains
open P202Specs.GoodPairQuotient

abbrev H (P : SpacePair.{u}) (j : ℤ) := (relativeIntegralHomology j).obj P
abbrev absoluteH (X : TopCat.{u}) (j : ℤ) := (integralHomology j).obj X

def cwPair {X : TopCat.{u}} [CWStructure X] (A : Subcomplex X) : SpacePair.{u} :=
  ⟨X, A.carrier⟩

abbrev pointedInclusion := @RelativeDiskHomotopySpec.pointedInclusion
abbrev RelativeFiber := @RelativeDiskHomotopySpec.RelativeFiber
abbrev relativeBasepoint := @RelativeDiskHomotopySpec.relativeBasepoint
abbrev RelativePi := @RelativeDiskHomotopySpec.RelativePi
abbrev RelativeLoop := @RelativeDiskHomotopySpec.RelativeLoop
abbrev prismPair := RelativeDiskHomotopySpec.prismPair
abbrev relativeDisk := @RelativeDiskHomotopySpec.relativeDisk

/-- An orientation of the reference disk is a choice of generator in its
top relative integral homology, expressed as a linear equivalence. -/
abbrev DiskOrientation (n : ℕ) :=
  ℤ ≃ₗ[ℤ] H (prismPair.{u} (n + 1)) ((n + 2 : ℕ) : ℤ)

def relativeHurewicz : Prop :=
  ∀ n : ℕ, ∃ o : DiskOrientation.{u} n,
    ∀ (X : TopCat.{u}) [CWStructure X] (A : Subcomplex X)
      (a : (cwPair A).sub) [SimplyConnectedSpace X] [SimplyConnectedSpace (cwPair A).sub],
      (∀ k < n, Subsingleton (RelativePi k a)) →
      (∀ j : ℤ, j < ((n + 2 : ℕ) : ℤ) → IsZero (H (cwPair A) j)) ∧
      ∃ e : RelativePi n a ≃* Multiplicative (H (cwPair A) ((n + 2 : ℕ) : ℤ)),
        ∀ g : RelativeLoop n a, e (Quotient.mk _ g) = Multiplicative.ofAdd
          ((relativeIntegralHomology ((n + 2 : ℕ) : ℤ)).map (relativeDisk g) (o 1))

/-- The sphere model obtained by collapsing the boundary of the unit cube. -/
def cubePair (n : ℕ) : SpacePair.{u} where
  space := TopCat.of (ULift.{u} (I^Fin n))
  subspace := {z | z.down ∈ Cube.boundary (Fin n)}

abbrev sphereTwo : TopCat.{u} := quotientSpace (cubePair 2)

def sphereBasepoint : sphereTwo.{u} :=
  quotientProjection (cubePair 2) (ULift.up fun _ ↦ 0)

def sphereRepresentative {X : TopCat.{u}} {x : X} (g : ↥(GenLoop (Fin 2) X x)) :
    sphereTwo.{u} ⟶ X :=
  TopCat.ofHom
    { toFun := Quotient.lift (fun z : (cubePair 2).space ↦ g z.down) (by
        intro a b h
        change a = b ∨ (a.down ∈ Cube.boundary (Fin 2) ∧ b.down ∈ Cube.boundary (Fin 2)) at h
        rcases h with rfl | ⟨ha, hb⟩
        · rfl
        · exact (GenLoop.boundary g _ ha).trans (GenLoop.boundary g _ hb).symm)
      continuous_toFun := continuous_quot_lift _ (g.val.continuous.comp Homeomorph.ulift.continuous) }

abbrev SphereOrientation :=
  ℤ ≃ₗ[ℤ] absoluteH sphereTwo.{u} 2

/-- The degree-two absolute map is natural and uses the fundamental class
of the based sphere represented by the cube. -/
def degreeTwoHurewicz : Prop :=
  ∃ o : SphereOrientation.{u},
    ∃ e : ∀ (X : TopCat.{u}) [CWStructure X] [SimplyConnectedSpace X] (x : X),
      PiSucc 1 x ≃* Multiplicative (absoluteH X 2),
      (∀ (X : TopCat.{u}) [CWStructure X] [SimplyConnectedSpace X] (x : X)
        (g : ↥(GenLoop (Fin 2) X x)),
        e X x (Quotient.mk _ g) =
          Multiplicative.ofAdd ((integralHomology 2).map (sphereRepresentative g) (o 1))) ∧
      (∀ (X Y : TopCat.{u}) [CWStructure X] [CWStructure Y]
        [SimplyConnectedSpace X] [SimplyConnectedSpace Y] {x : X} {y : Y}
        (f : BasedMap x y) (a : PiSucc 1 x),
        e Y y (piSuccMap 1 f a) =
          Multiplicative.ofAdd ((integralHomology 2).map (TopCat.ofHom f.map)
            (Multiplicative.toAdd (e X x a))))

/-- SC02, with the actual two-dimensional sphere and its fixed orientation. -/
def sphereRepresentatives : Prop :=
  let S : TopCat.{u} := TopCat.of (ULift.{u} (Sphere 3))
  ∃ s : S, ∃ o : ℤ ≃ₗ[ℤ] absoluteH S 2,
    ∀ (X : TopCat.{u}) [CWStructure X] [SimplyConnectedSpace X] (x : X)
      (z : absoluteH X 2),
      ∃ f : BasedMap s x, (integralHomology 2).map (TopCat.ofHom f.map) (o 1) = z

/-- The induced maps are the fixed integral singular-homology maps and the
fixed weak equivalence from the shared topology models. -/
def simplyConnectedHomologyWhitehead : Prop :=
  ∀ (X Y : TopCat.{u}) [CWStructure X] [CWStructure Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] (f : X ⟶ Y),
    (∀ j : ℤ, IsIso ((integralHomology j).map f)) →
    IsWeakEquivalence f.hom

end KTheoryFoundations.RelativeHurewiczSpec
