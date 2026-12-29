import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Manifold
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Germs
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.Ideal.Span

noncomputable section
open CategoryTheory TopologicalSpace Opposite Filter Topology
universe u
namespace FourVolumes.AN05

variable {X Y : TopCat.{u}} {n m : ℕ}

abbrev analyticStalk (R : Rings X) (x : X) := TopCat.Presheaf.stalk R.obj x

/-- The scalar maps are compatible with all restrictions. -/
structure LocalComplexSheaf (X : TopCat.{u}) where
  ring : Rings X
  comm : ∀ (U : Opens X) (a b : Scalars ring U), a * b = b * a
  scalar : ∀ U : Opens X, ℂ →+* Scalars ring U
  natural : ∀ {U V : Opens X} (i : V ⟶ U) (c : ℂ),
    ring.obj.map i.op (scalar U c) = scalar V c
  localRing : ∀ x : X, IsLocalRing (analyticStalk ring x)

def ambientGerm (f : Cn n → ℂ) {V : Set (Cn n)} (ho : IsOpen V)
    (hf : HolomorphicOn f V) (z : Cn n) (hz : z ∈ V) : germRing z :=
  ⟨(f : Germ (𝓝 z) ℂ), f, ⟨V, ho, hz, hf⟩, rfl⟩

/-- A chart gives the quotient on stalks. The last field requires the projections
to be a sheaf map in the étalé description, i.e. to take ambient local sections
to local sections. Surjectivity here is only stalkwise. -/
structure AnalyticChart (O : LocalComplexSheaf X) (n : ℕ) where
  domain : Opens X
  coord : domain → Cn n
  embedding : IsEmbedding coord
  ambient : Opens (Cn n)
  count : ℕ
  eqn : Fin count → Cn n → ℂ
  holo : ∀ i, HolomorphicOn (eqn i) ambient
  image : Set.range coord = {z | z ∈ ambient ∧ ∀ i, eqn i z = 0}
  inside : ∀ x, coord x ∈ ambient
  proj : ∀ x : domain, germRing (coord x) →+* analyticStalk O.ring x.val
  onto : ∀ x, Function.Surjective (proj x)
  kernel : ∀ x g, proj x g = 0 ↔ g ∈ Ideal.span (Set.range fun i =>
    ambientGerm (eqn i) ambient.isOpen (holo i) (coord x) (inside x))
  constants : ∀ (x : domain) (c : ℂ) (g : germRing (coord x)),
    g.val = ((fun _ : Cn n => c) : Germ (𝓝 (coord x)) ℂ) →
      proj x g = TopCat.Presheaf.germ O.ring.obj domain x.val x.property (O.scalar domain c)
  sections : ∀ (V : Opens (Cn n)) (f : Cn n → ℂ) (hf : HolomorphicOn f V)
    (x : domain), coord x ∈ V →
      ∃ (W : Opens X) (h : W ≤ domain) (s : Scalars O.ring W), x.val ∈ W ∧
        ∀ y : W, ∃ hy : coord ⟨y.val,h y.property⟩ ∈ V,
          TopCat.Presheaf.germ O.ring.obj W y.val y.property s =
            proj ⟨y.val,h y.property⟩ (ambientGerm f V.isOpen hf _ hy)

structure ComplexSpace (X : TopCat.{u}) extends LocalComplexSheaf X where
  hausdorff : T2Space X
  cover : ∀ x : X, ∃ n, ∃ e : AnalyticChart toLocalComplexSheaf n, x ∈ e.domain

variable (A : ComplexSpace X) (B : ComplexSpace Y)

def SpaceReduced : Prop := ∀ x : X, IsReduced (analyticStalk A.ring x)

def RegularOfDimension (x : X) (d : ℕ) : Prop :=
  ∃ e : AnalyticChart A.toLocalComplexSheaf d, x ∈ e.domain ∧ e.count = 0

def RegularPoint (x : X) : Prop := ∃ d, RegularOfDimension A x d

def analyticPullback (f : X ⟶ Y) (q : B.ring ⟶ directImage f A.ring) (x : X) :
    analyticStalk B.ring (f x) ⟶ analyticStalk A.ring x :=
  (TopCat.Presheaf.stalkFunctor RingCat (f x)).map q.hom ≫
    TopCat.Presheaf.stalkPushforward RingCat f A.ring.obj x

/-- One ambient representative works throughout a neighborhood and induces the
specified pullback on *all* germs. In particular every element of the defining
ideal upstairs pulls back into the defining ideal of the source chart. -/
def LocallyRepresented (f : X ⟶ Y) (q : B.ring ⟶ directImage f A.ring)
    (e : AnalyticChart A.toLocalComplexSheaf n)
    (d : AnalyticChart B.toLocalComplexSheaf m) (x : e.domain) : Prop :=
  ∃ (V : Set (Cn n)) (F : Cn n → Cn m), e.coord x ∈ V ∧ V ⊆ e.ambient ∧
    HolomorphicMapOn F V ∧ Set.MapsTo F V d.ambient ∧
    ∀ y : e.domain, e.coord y ∈ V → ∃ h : f y.val ∈ d.domain,
      F (e.coord y) = d.coord ⟨f y.val,h⟩ ∧
      ∀ (g : Cn m → ℂ) (b : germRing (d.coord ⟨f y.val,h⟩)),
        b.val = (g : Germ (𝓝 (d.coord ⟨f y.val,h⟩)) ℂ) →
        ∃ a : germRing (e.coord y), a.val = (g ∘ F : Germ (𝓝 (e.coord y)) ℂ) ∧
          e.proj y a = analyticPullback A B f q y.val (d.proj ⟨f y.val,h⟩ b)

structure HolomorphicMorphism where
  map : X ⟶ Y
  pull : B.ring ⟶ directImage map A.ring
  scalar : ∀ (U : Opens Y) (c : ℂ),
    pull.hom.app (op U) (B.scalar U c) = A.scalar ((Opens.map map).obj U) c
  localMap : ∀ (x : X) (b : analyticStalk B.ring (map x)),
    IsUnit (analyticPullback A B map pull x b) → IsUnit b
  representative : ∀ x : X, ∃ (n m : ℕ) (e : AnalyticChart A.toLocalComplexSheaf n)
    (d : AnalyticChart B.toLocalComplexSheaf m) (h : x ∈ e.domain),
      LocallyRepresented A B map pull e d ⟨x,h⟩

variable {A B}

def ClosedImmersion (f : HolomorphicMorphism A B) : Prop :=
  IsClosedEmbedding f.map ∧ ∃ (J : Modules B.ring) (i : J ⟶ SheafOfModules.unit B.ring),
    coherent J ∧ ringQuotient J i f.pull

def FiniteHolomorphic (f : HolomorphicMorphism A B) : Prop :=
  (∀ K : Set Y, IsCompact K → IsCompact (f.map ⁻¹' K)) ∧
    ∀ y : Y, Set.Finite {x : X | f.map x = y}

variable (A)

/-- Zero in the residue field, allowing nonzero nilpotent germs. -/
def VanishesAt {U : Opens X} (s : Scalars A.ring U) (x : U) : Prop :=
  ¬ IsUnit (TopCat.Presheaf.germ A.ring.obj U x.val x.property s)

def SpaceAnalyticSubset (Z : Set X) : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ (k : ℕ) (s : Fin k → Scalars A.ring U),
    ∀ y : U, y.val ∈ Z ↔ ∀ i, VanishesAt A (s i) y

def VanishingIdeal (Z : Set X) (J : Modules A.ring)
    (i : J ⟶ SheafOfModules.unit A.ring) : Prop :=
  idealInclusion J i ∧ ∀ (U : Opens X) (s : Scalars A.ring U),
    (∃ t : Sections J U, i.val.app (op U) t = s) ↔
      ∀ x : U, x.val ∈ Z → VanishesAt A s x

def ReducedSubspace (Z : Set X) (f : HolomorphicMorphism B A) : Prop :=
  IsClosedEmbedding f.map ∧ Set.range f.map = Z ∧
    ∃ (J : Modules A.ring) (i : J ⟶ SheafOfModules.unit A.ring),
      VanishingIdeal A Z J i ∧ ringQuotient J i f.pull

def ManifoldVanishingIdeal {M : ComplexAtlas X} (O : HolomorphicRingSheaf M)
    (Z : Set X) (J : Modules O.ring) (i : J ⟶ SheafOfModules.unit O.ring) : Prop :=
  idealInclusion J i ∧ ∀ (U : Opens X) (s : Scalars O.ring U),
    (∃ t : Sections J U, i.val.app (op U) t = s) ↔
      ∀ x : U, x.val ∈ Z → O.eval U s x = 0

namespace Expected
def analyticStalkType := type_of% (@analyticStalk.{u})
def LocalComplexSheafType := type_of% (@LocalComplexSheaf.{u})
def LocalComplexSheafValue := @LocalComplexSheaf.{u}
def ambientGermType := type_of% (@ambientGerm)
def AnalyticChartType := type_of% (@AnalyticChart.{u})
def AnalyticChartValue := @AnalyticChart.{u}
def ComplexSpaceType := type_of% (@ComplexSpace.{u})
def ComplexSpaceValue := @ComplexSpace.{u}
def SpaceReducedType := type_of% (@SpaceReduced.{u})
def RegularOfDimensionType := type_of% (@RegularOfDimension.{u})
def RegularPointType := type_of% (@RegularPoint.{u})
def analyticPullbackType := type_of% (@analyticPullback.{u})
def LocallyRepresentedType := type_of% (@LocallyRepresented.{u})
def HolomorphicMorphismType := type_of% (@HolomorphicMorphism.{u})
def HolomorphicMorphismValue := @HolomorphicMorphism.{u}
def ClosedImmersionType := type_of% (@ClosedImmersion.{u})
def FiniteHolomorphicType := type_of% (@FiniteHolomorphic.{u})
def VanishesAtType := type_of% (@VanishesAt.{u})
def SpaceAnalyticSubsetType := type_of% (@SpaceAnalyticSubset.{u})
def VanishingIdealType := type_of% (@VanishingIdeal.{u})
def ReducedSubspaceType := type_of% (@ReducedSubspace.{u})
def ManifoldVanishingIdealType := type_of% (@ManifoldVanishingIdeal.{u})
end Expected
end FourVolumes.AN05
