import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.IsomorphismAcyclicCycles
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.IsomorphismComplexTerms
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Batteries.Tactic.OpenPrivate

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject Topology

universe u v u' v'

namespace KTheoryFoundations.Specs.C10BoundedHomotopy

open BoundedComplexes Waldhausen.ConnectiveSpectrumSpec TopologyModelSpec
open C10Terms (ExactIsoModel TermSpectrumEquivalence)
open CycleSpec (CycleSpectrumProduct)
open private identityExact from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.ConnectiveSpectrum

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem piSuccMap_comp {X : Type u} {Y : Type v} {Z : Type u'} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {x : X} {y : Y} {z : Z}
    (f : BasedMap x y) (g : BasedMap y z) (n : ℕ) :
    piSuccMap n (g.comp f) = (piSuccMap n g).comp (piSuccMap n f) := by
  ext a
  refine Quotient.inductionOn a fun p => ?_
  rfl

private theorem piSuccMap_congr_map {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} {f g : BasedMap x y} (h : f.map = g.map) (n : ℕ) :
    piSuccMap n f = piSuccMap n g := by
  cases f
  cases g
  cases h
  rfl


section

variable [RelativeSModels.{u}]

def positiveHomotopyGroup (r n : ℕ) : WaldhausenCat.{u} ⥤ GrpCat.{u} where
  obj C := GrpCat.of (PiSucc n (spectrumBasepoint C (r + 1)))
  map f := GrpCat.ofHom (piSuccMap n (spectrumMap f (r + 1)))
  map_id C := by
    ext a
    refine Quotient.inductionOn a fun p => ?_
    change Quotient.mk _ (P202Specs.Topology.cubeMap _ p) = Quotient.mk _ p
    congr 1
    ext z
    change (iteratedRealization (r + 1)).map (𝟙 C) (p z) = p z
    rw [(iteratedRealization (r + 1)).map_id]
    rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    exact (piSuccMap_congr_map (by
      change ((iteratedRealization (r + 1)).map (f ≫ g)).hom =
        (((iteratedRealization (r + 1)).map f) ≫ ((iteratedRealization (r + 1)).map g)).hom
      rw [(iteratedRealization (r + 1)).map_comp]) n).trans
        (piSuccMap_comp _ _ n)

end

abbrev groupMap [RelativeSModels.{u}] (r n : ℕ) {C D : WaldhausenCat.{u}}
    (F : C.carrier ⥤ D.carrier) (hF : Exact C.waldhausen D.waldhausen F) :=
  (positiveHomotopyGroup r n).map (normalizedExact F hF)

abbrev additiveHomotopyGroup [RelativeSModels.{u}] (r n : ℕ) (C : WaldhausenCat.{u}) :=
  Additive (PiSucc (n + 1) (spectrumBasepoint C (r + 1)))

abbrev addGroupMap [RelativeSModels.{u}] (r n : ℕ) {C D : WaldhausenCat.{u}} (f : C ⟶ D) :
    additiveHomotopyGroup r n C →+ additiveHomotopyGroup r n D :=
  ((positiveHomotopyGroup r (n + 1)).map f).hom.toAdditive

private def degreeSign (j : ℤ) : ℤ := if Even j then 1 else -1


/-- The cycle inclusion on degree-indexed group coordinates. A cycle in degree
`j` contributes to terms in degrees `j - 1` and `j`. -/
def cycleIncidence (G : Type*) [AddCommGroup G] : (ℤ →₀ G) →+ (ℤ →₀ G) :=
  AddMonoidHom.id _ + (Finsupp.domCongr (Equiv.subRight (1 : ℤ))).toAddMonoidHom

/-- The alternating-sum homomorphism on degree-indexed group coordinates. -/
def eulerSum (G : Type*) [AddCommGroup G] : (ℤ →₀ G) →+ G :=
  Finsupp.liftAddHom (fun j =>
    { toFun := fun x => degreeSign j • x
      map_zero' := smul_zero _
      map_add' := smul_add _ })

/-- The iterated nerve is independent of the witness of the prescribed relative models. -/
def IteratedNerveEqOfRelativeModels : Prop :=
  ∀ (M M' : RelativeSModels.{u}) (r : ℕ), @iteratedNerve.{u} M r = @iteratedNerve.{u} M' r

/-- The level spaces are independent of the witness of the prescribed relative models. -/
def SpectrumSpaceEqOfRelativeModels : Prop :=
  ∀ (M M' : RelativeSModels.{u}) (C : WaldhausenCat.{u}) (r : ℕ),
    @spectrumSpace.{u} M C r = @spectrumSpace.{u} M' C r

def PositiveHomotopyGroupMapNormalized : Prop :=
  ∀ [RelativeSModels.{u}] (S : WaldhausenSpectrumStructure.{u})
    (_ : StableSpectrumLaws S) {C D : WaldhausenCat.{u}} (f : C ⟶ D) (r n : ℕ),
    (positiveHomotopyGroup r n).map (normalizedExact f.functor f.exactness) =
      (positiveHomotopyGroup r n).map f

def GroupMapComp : Prop :=
  ∀ [RelativeSModels.{u}] (S : WaldhausenSpectrumStructure.{u}) (_ : StableSpectrumLaws S)
    (r n : ℕ) {C D T : WaldhausenCat.{u}} (F : C.carrier ⥤ D.carrier) (G : D.carrier ⥤ T.carrier)
    (hF : Exact C.waldhausen D.waldhausen F) (hG : Exact D.waldhausen T.waldhausen G),
    groupMap r n (C := C) (D := T) (F ⋙ G) (Waldhausen.SConstructionSpec.exactComposite hF hG) =
      groupMap r n (C := C) (D := D) F hF ≫ groupMap r n (C := D) (D := T) G hG

def DegreeZeroBijectiveOfEulerPresentation : Prop :=
  ∀ (G : Type u) [AddCommGroup G] {H : Type v} [AddCommGroup H]
    (f : (ℤ →₀ G) →+ H), Function.Surjective f → f.ker = (cycleIncidence G).range →
    Function.Bijective (fun x => f (Finsupp.single 0 x))

/-- The actual homotopy group maps in the bounded localization calculation.
The inclusion of the acyclic complexes is injective with the prescribed incidence
range in term coordinates. Placement at zero inserts the degree-zero coordinate. -/
def BoundedComplexHomotopyPresentation : Prop :=
  TermSpectrumEquivalence.{u,u',v'} → CycleSpectrumProduct.{u,u',v'} →
  ∀ [RelativeSModels.{u}]
    {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i),
    letI := h.additive
    ∀ (W : Waldhausen.WaldhausenStructure E), ExactIsoModel D W →
    ∀ (U : Waldhausen.WaldhausenStructure (BoundedAcyclic i)),
      U.cofibrations = cofibrations D ∧ U.weakEquivalences = BoundedComplexes.v →
    ∀ (V : Waldhausen.WaldhausenStructure (Bounded i)),
      V.cofibrations = cofibrations D ∧ V.weakEquivalences = BoundedComplexes.v →
    ∀ (a : WaldhausenCat.of U ⟶ WaldhausenCat.of V),
      a.functor = ObjectProperty.ιOfLE
        (show objects i none true ≤ objects i none false from fun X hX => ⟨hX.1, by simp⟩) →
    ∃ (h₀ : Exact W V (single i none 0 trivial))
      (hEval : ∀ j : ℤ, Exact V W (evaluation i none false j)),
      ∀ r n : ℕ,
        let GW := additiveHomotopyGroup r n (WaldhausenCat.of W)
        let GV := additiveHomotopyGroup r n (WaldhausenCat.of V)
        let ι := addGroupMap r n a
        ∃ e : GV ≃+ (ℤ →₀ GW),
          (∀ x j, e x j =
            addGroupMap r n
              (normalizedExact (C := WaldhausenCat.of V) (D := WaldhausenCat.of W)
                (evaluation i none false j) (hEval j)) x) ∧
          Function.Injective ι ∧
          (e.toAddMonoidHom.comp ι).range = (cycleIncidence GW).range ∧
          (∀ x, e (addGroupMap r n
            (normalizedExact (C := WaldhausenCat.of W) (D := WaldhausenCat.of V)
              (single i none 0 trivial) h₀) x) = Finsupp.single 0 x)

def cycleIncidenceType := type_of% (@cycleIncidence)

def eulerSumType := type_of% (@eulerSum)

def positiveHomotopyGroupType := type_of% (@positiveHomotopyGroup)

def groupMapType := type_of% (@groupMap)

def additiveHomotopyGroupType := type_of% (@additiveHomotopyGroup)

def addGroupMapType := type_of% (@addGroupMap)

end

end KTheoryFoundations.Specs.C10BoundedHomotopy
