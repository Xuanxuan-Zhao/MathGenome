import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreCellularPages
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PD

noncomputable section
namespace IndexGeometry.TOP08.CollapseCap
open CategoryTheory P202.Cellular CellPages JointTopology.CellComparison
open P202Specs.SingularChains P202Specs.AlexanderWhitney P202Specs.RelativeSingularChains
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped TensorProduct Classical
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : TopCat.{u}} [CWStructure X] {G : Ab.{u}} {j d n : ℕ}

abbrev capProjection (X : TopCat.{u}) [CWStructure X] (k : ℕ) :
    Chains ℤ X k →ₗ[ℤ] (Sing (emptyPair X)).X k :=
  ((projection (chainFunctor ℤ ℤ) ⟨X,(emptyPair X).carrier⟩).f k).hom

def productCap (e : j+d=n) (v : (Sing (emptyPair X)).X j →+ G) :
    Chains ℤ (productSpace X X) n →ₗ[ℤ] G ⊗[ℤ] (Sing (emptyPair X)).X d :=
  (TensorProduct.map ((v.comp (capProjection X j).toAddMonoidHom).toIntLinearMap) (capProjection X d)).comp
    ((LinearMap.proj (R := ℤ) (φ := fun i : Diagonal n =>
      Summand ℤ X X i.val.1 i.val.2) ⟨(j,d),e⟩).comp (aw ℤ X X n))

namespace DiagonalSpec
def capType := ∀ {X : TopCat.{u}} [CWStructure X] {G : Ab.{u}} {j d n : ℕ},
  j+d=n → ((Sing (emptyPair X)).X j →+ G) →
    Chains ℤ (productSpace X X) n →ₗ[ℤ] G ⊗[ℤ] (Sing (emptyPair X)).X d
abbrev capValue := @productCap.{u}

def boundaryType : Prop :=
  ∀ {X : TopCat.{u}} [CWStructure X] {G : Ab.{u}} {j d n : ℕ}
    (e : j+d=n) (v : (Sing (emptyPair X)).X j →+ G),
    coD (Sing (emptyPair X)) G j (j+1) v = 0 →
    ∀ b, productCap e v (boundary ℤ ℤ (productSpace X X) n b) ∈
      (chD (Sing (emptyPair X)) G (d+1) d).range

def comparisonType : Prop :=
  ∀ {X W : TopCat.{u}} [CWStructure X] {G : Ab.{u}} {j d n : ℕ}
    (e : j+d=n) (v : (Sing (emptyPair X)).X j →+ G),
    coD (Sing (emptyPair X)) G j (j+1) v = 0 →
    ∀ (f d₂ d₁ : C(W,X)), f.Homotopy d₂ → f.Homotopy d₁ →
    ∀ (c : PDSpec.cycles (X := W) ∅ n) (w : PDSpec.cycles (X := X) ∅ n)
      (ε : ℤˣ) (hc : ((chainMap ℤ ℤ (TopCat.ofHom f)).f n).hom c.val ∈
        PDSpec.cycles (X := X) ∅ n),
    PDSpec.cls ⟨_,hc⟩ = (ε : ℤ) • PDSpec.cls w →
    productCap e v (((chainMap ℤ ℤ (TopCat.ofHom (d₂.prodMk d₁))).f n).hom c.val) -
      (ε : ℤ) • (∑ s ∈ w.val.support, w.val s •
        (v (capProjection X j (Finsupp.single (interval s 0 j (by omega)) 1)) ⊗ₜ[ℤ]
          capProjection X d (Finsupp.single (interval s j d e.le) 1))) ∈
      (chD (Sing (emptyPair X)) G (d+1) d).range
end DiagonalSpec
end IndexGeometry.TOP08.CollapseCap
