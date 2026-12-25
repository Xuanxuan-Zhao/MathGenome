import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.AlexanderDuality
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cartan

noncomputable section

open CategoryTheory Opposite AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.MultiplicativePages (reindex)
open scoped TensorProduct

universe u

namespace JointGeometry.Transgression.Specs

open Spectra.Specs (BasedCW BasedMap suspension)
open EMSpaces.Specs (F₂ HasHomotopyGroups loops loopAdjoint IsSuspensionComparison)
open Homology.Specs
open PathLayers.Specs (pathSpace endpoint fiber stage)
open PathSerre.Specs (Cochains pathCochains IsSkeletal LayerComparison SecondPage
  SecondPageNormalized FirstQuadrant cochainRestriction)
open FilteredPages.Specs (classOf)
open Squares.Specs (AbsoluteFamily RelativeFamily ReducedFamily Laws)
open HigherDiagonals.Specs (Operation Coherent IsAlexanderWhitney)
open SpaceCofibers.Specs (HasBasedInverse pullback PairConnecting)
open P202Specs.CohomologyPairs (relativeToAbsolute)

abbrev basePair (B : BasedCW.{u}) : Pair.{u} := Cartan.Specs.pointPair B.toBasedSpace

def pathPair (B : BasedCW.{u}) : Pair.{u} :=
  ⟨pathSpace B, (endpoint B) ⁻¹' {B.point}⟩

def endpointPair (B : BasedCW.{u}) : pathPair B ⟶ basePair B :=
  ⟨endpoint B, fun _ hx => hx⟩

def loopToSubspace (B : BasedCW.{u}) : fiber B ⟶ (pathPair B).sub :=
  TopCat.ofHom ⟨fun x => ⟨⟨x.toContinuousMap, x.source⟩, x.target⟩,
    (continuous_induced_dom (f := fun x : Path B.point B.point => x.toContinuousMap)).subtype_mk _ |>.subtype_mk _⟩

def pairToAbsolute (P : Pair.{u}) (k : ℤ) : HCR F₂ P k ⟶ HC F₂ P.space k :=
  HomologicalComplex.homologyMap (relativeToAbsolute F₂ F₂ P) k

abbrev ordinaryToReduced (X : TopCat.{u}) (k : ℤ) :=
  HomologicalComplex.homologyMap (P202.AlexanderDuality.ordinaryToReducedCochains F₂ X) k

/-- The relative identity, with the two endpoint fibers represented as subspaces.
The base class is the absolute image of the class relative to the basepoint. -/
def PairIdentity (B : BasedCW.{u}) (d : ℕ) (x : HC F₂ (fiber B) d)
    (y : HC F₂ B.space (d+1 : ℤ)) : Prop :=
  ∃ (a : HC F₂ (pathPair B).sub d) (b : HCR F₂ (basePair B) (d+1 : ℤ)),
    (cohomologyFunctor F₂ d).map (loopToSubspace B).op a = x ∧
    pairToAbsolute (basePair B) (d+1) b = y ∧
    (relativeCohomologyFunctor F₂ (d+1 : ℤ)).map (endpointPair B).op b =
      PairConnecting F₂ (pathPair B) (P202.CohomologyPairs.short_exact F₂ F₂ (pathPair B)) d a

/-- Iterated squares in the source order. The head is applied to the result
of applying the tail. Base and fiber degrees differ by one throughout. -/
inductive SquarePair (A : AbsoluteFamily.{u}) (B : BasedCW.{u})
    {n : ℕ} (x : HC F₂ (fiber B) n) (y : HC F₂ B.space (n+1 : ℤ)) :
    (I : List ℕ) → (d : ℕ) → HC F₂ (fiber B) d → HC F₂ B.space (d+1 : ℤ) → Prop
  | start : SquarePair A B x y [] n x y
  | sq {I d a b} (h : SquarePair A B x y I d a b) (j : ℕ) :
      SquarePair A B x y (j :: I) (d+j) (A (fiber B) d j a)
        (cast (congrArg (fun k : ℤ => (HC F₂ B.space k : Type u))
          (by push_cast; omega : (((d+1)+j : ℕ) : ℤ) = ((d+j : ℕ) : ℤ)+1))
          (A B.space (d+1) j (cast (by push_cast; rfl) b)))

def cohomologyUnit (X : TopCat.{u}) : HC F₂ X 0 :=
  letI := (JointGeometry.CohomologyRing.Specs.naturalRing.ring X).gradedRing
  GradedMonoid.GOne.one (A := P202Specs.CupProduct.H F₂ X)

/-- The same ambient cochain represents the indicated class on a page. -/
def RepresentsOnPage {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    (D : F03Specs.PageData F) (r p k : ℤ) (a : (pathCochains B).X k)
    (x : FilteredPages.Specs.object D r p k) : Prop :=
  ∃ z : (FilteredPage.almost F r p k : ModuleCat F₂),
    (FilteredPage.almost F r p k).arrow z = a ∧ classOf D r p k z = x

/-- One corrected cochain represents the fiber class through page d+1.
Its coboundary comes from a closed base cochain in filtration d+1 and
represents the image of the base class on every page. -/
def Realizes {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    {D : F03Specs.PageData F} {P : FilteredPages.Specs.FilteredPairing F F F}
    {M : FilteredPages.Specs.PagePairing P D D D}
    (E : SecondPage D P M) (d : ℕ) (x : HC F₂ (fiber B) d)
    (y : HC F₂ B.space (d+1 : ℤ)) : Prop :=
  ∃ (a : (pathCochains B).X (d : ℤ))
    (b : (Cochains B.space).cycles ((d : ℤ)+1))
    (ξ : ∀ r : ℤ, FilteredPages.Specs.object D r 0 d)
    (η : ∀ r : ℤ, FilteredPages.Specs.object D r ((d : ℤ)+1) ((d : ℤ)+1)),
    let b₀ := (Cochains B.space).iCycles ((d : ℤ)+1) b
    let b₁ := ((cochains F₂).map (endpoint B).op).f ((d : ℤ)+1) b₀
    (Cochains B.space).homologyπ ((d : ℤ)+1) b = y ∧
    (cochainRestriction (𝟙 B.space) ((d : ℤ)+1)).f ((d : ℤ)+1) b₀ = 0 ∧
    (pathCochains B).d d ((d : ℤ)+1) a = b₁ ∧
    ξ 2 = reindex (FilteredPages.Specs.object D 2) rfl (by push_cast; omega)
      (E.iso 0 d (cohomologyUnit B.space ⊗ₜ[F₂] x)) ∧
    η 2 = reindex (FilteredPages.Specs.object D 2) (by push_cast; omega) (by push_cast; omega)
      (E.iso (d+1) 0
        (cast (by push_cast; rfl) y ⊗ₜ[F₂] cohomologyUnit (fiber B))) ∧
    (∀ r, 2 ≤ r → r ≤ (d : ℤ)+1 → RepresentsOnPage D r 0 d a (ξ r)) ∧
    (∀ r, 2 ≤ r → RepresentsOnPage D r ((d : ℤ)+1) ((d : ℤ)+1) b₁ (η r)) ∧
    (∀ r (hr : 2 ≤ r), r < (d : ℤ)+1 → D.differential r (by omega) 0 d (ξ r) = 0) ∧
    reindex (FilteredPages.Specs.object D ((d : ℤ)+1)) (zero_add _) rfl
      (D.differential ((d : ℤ)+1) (by omega) 0 d (ξ ((d : ℤ)+1))) = η ((d : ℤ)+1)

namespace Expected

/-- Fundamental classes related by the calibrated suspension map satisfy
the actual relative identity for the path fibration, as do their iterated squares. -/
def pairIdentity : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (K B : BasedCW.{u})
    (s : reducedHC F₂ K.space n ≅ reducedHC F₂ (suspension K.toBasedSpace).space ((n : ℤ)+1))
    (f : BasedMap (suspension K.toBasedSpace) B.toBasedSpace)
    (a : HC F₂ K.space n) (x : HC F₂ (fiber B) n) (y : HC F₂ B.space ((n : ℤ)+1)),
    HasHomotopyGroups n K → HasHomotopyGroups (n+1) B →
    IsSuspensionComparison K n s → HasBasedInverse (loopAdjoint f) →
    (cohomologyFunctor F₂ n).map (TopCat.ofHom (loopAdjoint f).hom).op x = a →
    pullback F₂ ((n : ℤ)+1) f (ordinaryToReduced B.space ((n : ℤ)+1) y) =
      s.hom (ordinaryToReduced K.space n a) →
    ∀ (T : ∀ i, Operation.{u} i) (A : AbsoluteFamily.{u})
      (R : RelativeFamily.{u}) (U : ReducedFamily.{u}),
    Coherent T → IsAlexanderWhitney (T 0) → Laws T A R U →
    ∀ I d x' y', SquarePair A B x y I d x' y' → PairIdentity B d x' y'

/-- The relative criterion realizes the spectral-sequence differential on the
normalized pages of the finite-type path fibration. -/
def transgression : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (B : BasedCW.{u}), HasHomotopyGroups (n+1) B →
    (∀ q : ℕ, FiniteDimensional F₂ (HC F₂ (fiber B) q)) →
    ∃ (F : Filtration (pathCochains B)) (D : F03Specs.PageData F)
      (C : PageCohomology.Data F D) (L : LayerComparison (endpoint B) F)
      (P : FilteredPages.Specs.FilteredPairing F F F) (M : FilteredPages.Specs.PagePairing P D D D)
      (E : SecondPage D P M),
      IsSkeletal (endpoint B) F ∧ FirstQuadrant D ∧ SecondPageNormalized D C L P M E ∧
      ∀ (d : ℕ), 1 ≤ d → ∀ x y, PairIdentity B d x y → Realizes E d x y

end Expected
end JointGeometry.Transgression.Specs
