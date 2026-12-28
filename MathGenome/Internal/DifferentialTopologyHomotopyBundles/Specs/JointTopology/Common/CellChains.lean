import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CellQuotients
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.CellularDegrees

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202.Cellular P202Specs.RelativeSingularChains P202Specs.CellularChains
open P202Specs.SingularChains P202Specs.CellularDegrees
open JointTopology.CellQuotients
universe u v w
namespace JointTopology.CellChains
variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] (A : Subcomplex X) (B : Subcomplex Y)
variable (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]

def lower (n : ℕ) : (layer A n).sub ⟶ TopCat.of (stage A n) :=
  TopCat.ofHom ⟨fun x => ⟨x.val.val,x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

abbrev group (n : ℕ) := relativeHomology R M (layer A n) (n : ℤ)

def boundary (n : ℕ) : group A R M (n+1) ⟶ group A R M n :=
  pairConnecting R M (layer A (n+1)) n ≫
    (homologyFunctor R M (n : ℤ)).map (lower A (n+1)) ≫
    homologyMap (projection (ordinaryFunctor R M) (layer A n)) (n : ℤ)

lemma square (n : ℕ) : boundary A R M (n+1) ≫ boundary A R M n = 0 := by
  simp only [boundary, Category.assoc]
  rw [← Category.assoc (homologyMap (projection (ordinaryFunctor R M)
    (layer A (n+1))) ((n+1 : ℕ) : ℤ)), projection_pairConnecting]
  simp

def complex : ChainComplex (ModuleCat.{max v w} R) ℕ :=
  ChainComplex.of (group A R M) (boundary A R M) (square A R M)

def fromSkeleton (n : ℕ) : skeletalPair X n ⟶ layer A n :=
  ⟨TopCat.ofHom ⟨fun x => ⟨x.val, Or.inr x.property⟩, continuous_subtype_val.subtype_mk _⟩,
    fun _ h => Or.inr h⟩

abbrev quotientMap (n : ℕ) := (relativeHomologyFunctor R M (n : ℤ)).map (fromSkeleton A n)

variable (f : CellularMap X Y) (h : Set.MapsTo f.map A.carrier B.carrier)
include h in
lemma preserves (m : ℕ) : Set.MapsTo f.map (stage A m) (stage B m) :=
  fun _ hx => Or.imp (fun ha => h ha) (fun hs => f.skeletal m hs) hx

def onLayer (n : ℕ) : layer A n ⟶ layer B n :=
  ⟨TopCat.ofHom ⟨fun x => ⟨f.map x.val, preserves A B f h _ x.property⟩,
    (f.map.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun _ hx => preserves A B f h n hx⟩

def total : Pair.{w} := ⟨TopCat.of X,A.carrier⟩
def onTotal : total A ⟶ total B := ⟨TopCat.ofHom f.map, h⟩

namespace Expected
def absolute : Prop :=
  P202Specs.CellularChains.Expected.formulas.{u,v,w} ∧
  P202Specs.CellularChains.Expected.maps.{u,v,w} ∧
  P202Specs.CellularComparison.Expected.comparison.{u,v,w} ∧
  P202Specs.CellularDegrees.Expected.chartDataExist.{u,v,w} ∧
  P202Specs.CellularDegrees.Expected.geometricBoundaryFormula.{u,v,w} ∧
  Nonempty IntervalParametrization ∧
  P202Specs.CellularDegrees.Expected.intervalCellBoundary.{u,v,w}

def complexType := ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] (_ : Subcomplex X)
  (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M],
  ChainComplex (ModuleCat.{max v w} R) ℕ

/-- Relative columns are the absolute attaching-degree and endpoint columns
projected along the cells in A. The quotient commutes with the boundary. -/
def columns : Prop :=
  ∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    {X : Type w} [TopologicalSpace X] [CWStructure X] (A : Subcomplex X) (n : ℕ),
    (∃ Q : cellularComplex X R M ⟶ complex A R M, ∀ j, Q.f j = quotientMap A R M j) ∧
    Nonempty (M ≃ₗ[R] relativeHomology R M (referenceDiskPair.{w} n) (n : ℤ)) ∧
    ∃ e : group A R M n ≃ₗ[R]
        (Index A n →₀ relativeHomology R M (referenceDiskPair.{w} n) (n : ℤ)),
      ∀ (c : Cell X n) a, e (quotientMap A R M n (cellClass X R M n c a)) =
        open Classical in
        if hc : c ∈ A.cells n then 0 else Finsupp.single ⟨c,hc⟩ a

def comparison : Prop :=
  ∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M],
    ∃ e : ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] (A : Subcomplex X) (n : ℕ),
      (complex A R M).homology n ≅ relativeHomology R M (total A) (n : ℤ),
    ∀ {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
      (A : Subcomplex X) (B : Subcomplex Y) (f : CellularMap X Y)
      (h : Set.MapsTo f.map A.carrier B.carrier),
      ∃ F : complex A R M ⟶ complex B R M,
        (∀ n, F.f n = (relativeHomologyFunctor R M (n : ℤ)).map (onLayer A B f h n)) ∧
        ∀ n, homologyMap F n ≫ (e B n).hom =
          (e A n).hom ≫ (relativeHomologyFunctor R M (n : ℤ)).map (onTotal A B f h)
end Expected
end JointTopology.CellChains
