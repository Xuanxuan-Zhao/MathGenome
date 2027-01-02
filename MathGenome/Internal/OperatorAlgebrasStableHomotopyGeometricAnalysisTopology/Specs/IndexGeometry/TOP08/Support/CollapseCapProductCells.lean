import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseCapDiagonal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseComparison
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGrassCW

noncomputable section
namespace IndexGeometry.TOP08.CollapseCap
open CategoryTheory HomologicalComplex P202.Cellular CellPages JointTopology.CellComparison
open P202Specs.SingularChains P202Specs.AlexanderWhitney P202Specs.RelativeSingularChains
open P202Specs.CellularChains KTheoryFoundations.EquivariantPrismChainsSpec CollapseComparison
open scoped TensorProduct Classical
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {X : TopCat.{u}} [CWStructure X] {j d n : ℕ}
namespace ProductSpec

abbrev Labels (X : TopCat.{u}) [CWStructure X] := Σ i, Cell X i
abbrev Rect (X : TopCat.{u}) [CWStructure X] (n : ℕ) :=
  {z : Labels X × Labels X // n = z.1.1 + z.2.1}

def parametrization (a : Rect X n) : C(Disk n,X × X) :=
  let h := (JointTopology.Bundles.Grass.Schubert.disk_product a.property).choose
  ((characteristic X _ a.val.1.2).prodMap (characteristic X _ a.val.2.2)).comp
    ⟨h.symm,h.symm.continuous⟩

@[instance_reducible] def rectangles (X : TopCat.{u}) [CWStructure X] :
    CellStructure (X × X) where
  Cell := Rect X
  characteristic _ := parametrization

local instance : CellStructure (X × X) := rectangles X
abbrev layer (X : TopCat.{u}) [CWStructure X] (n : ℕ) := skeletalPair (X × X) n
abbrev Rel (X : TopCat.{u}) [CWStructure X] (n : ℕ) :=
  relativeHomology ℤ ℤ (layer X n) (n : ℤ)

def Chart (a : Rect X n) (f : referenceDiskPair.{u} n ⟶ layer X n) : Prop :=
  ∀ t, (f.map t).val = parametrization a t.down

def Reads (ω : ∀ k, DiskOrientation.{u} k) (B : Rel X n ≃ₗ[ℤ] (Rect X n →₀ ℤ)) : Prop :=
  ∀ a : Rect X n, ∃ f, Chart a f ∧ ∀ m : ℤ,
    B ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map f (ω n m)) = Finsupp.single a m

def coords (ω : ∀ k, DiskOrientation.{u} k) : Rel X n →ₗ[ℤ] (Rect X n →₀ ℤ) :=
  if h : ∃ B : Rel X n ≃ₗ[ℤ] (Rect X n →₀ ℤ), Reads ω B then h.choose.toLinearMap else 0

abbrev K (W : TopCat.{u}) := ordinaryComplex ℤ ℤ W
def Represents (c : PDSpec.cycles (X := sk X n) ∅ n)
    (z : (K (sk X n)).cycles (n : ℤ)) : Prop :=
  (ordinaryNonnegativeIso ℤ ℤ (sk X n) n).hom.hom
    (((K (sk X n)).iCycles (n : ℤ)).hom z) = c.val

def Lifted (d₁ d₂ : C(sk X n,X)) (f : C(sk X n,(layer X n).space)) : Prop :=
  ∀ x, (f x).val = (d₂ x,d₁ x)

def relativeImage (f : C(sk X n,(layer X n).space)) (z : (K (sk X n)).cycles (n : ℤ)) :
    Rel X n :=
  homologyMap ((ordinaryFunctor ℤ ℤ).map (TopCat.ofHom f) ≫
    projection (ordinaryFunctor ℤ ℤ) (layer X n)) (n : ℤ)
      (((K (sk X n)).homologyπ (n : ℤ)).hom z)

def imageClass (d₁ d₂ : C(sk X n,X)) (c : PDSpec.cycles (X := sk X n) ∅ n) : Rel X n :=
  if h : ∃ f, Lifted d₁ d₂ f then
    if k : ∃ z, Represents c z then relativeImage h.choose k.choose else 0
  else 0

def rect (e : j+d=n) (a : CellAt X j) (b : CellAt X d) : Rect X n :=
  ⟨(⟨j,a.val⟩,⟨d,b.val⟩),e.symm⟩
end ProductSpec

open ProductSpec
def productDegrees (ω : ∀ k, DiskOrientation.{u} k) (e : j+d=n)
    (d₁ d₂ : C(sk X n,X)) (c : PDSpec.cycles (X := sk X n) ∅ n)
    (a : CellAt X j) (b : CellAt X d) : ℤ :=
  coords ω (imageClass d₁ d₂ c) (rect e a b)

namespace ProductSpec
def degreesType := ∀ {X : TopCat.{u}} [CWStructure X] {j d n : ℕ},
  (∀ k, DiskOrientation.{u} k) → j+d=n → C(sk X n,X) → C(sk X n,X) →
  PDSpec.cycles (X := sk X n) ∅ n → CellAt X j → CellAt X d → ℤ
abbrev degreesValue := @productDegrees.{u}

def diskType : Prop :=
  ∀ {X : TopCat.{u}} [CWStructure X] [Finite (Σ k, Cell X k)] (n : ℕ)
    (ω : ∀ k, DiskOrientation.{u} k),
    (∃ B : Rel X n ≃ₗ[ℤ] (Rect X n →₀ ℤ), Reads ω B ∧ coords ω = B.toLinearMap) ∧
    ∀ (a : Rect X n) f, Chart a f → ∀ m : ℤ,
      coords ω ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map f (ω n m)) = Finsupp.single a m

def imageType : Prop :=
  ∀ {X : TopCat.{u}} [CWStructure X] [Finite (Σ k, Cell X k)] {n : ℕ}
    (d₁ d₂ : C(sk X n,X)), productSkeleton d₁ d₂ n →
    ∀ c : PDSpec.cycles (X := sk X n) ∅ n,
    ∃ f z, Lifted d₁ d₂ f ∧ Represents c z ∧ imageClass d₁ d₂ c = relativeImage f z

def cellList (X : TopCat.{u}) [CWStructure X] [Finite (Σ k, Cell X k)] (j : ℕ) :
    Fintype (CellAt X j) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun i : CellAt X j => (⟨j,i.val⟩ : Σ k, Cell X k))
    (fun _ _ h => Subtype.ext (eq_of_heq (Sigma.mk.inj h).2)))

def formulaType : Prop :=
  ∀ {X : TopCat.{u}} [CWStructure X] [Finite (Σ k, Cell X k)] {j d n : ℕ}
    (ω : ∀ k, DiskOrientation.{u} k) (e : j+d=n),
    ∃ ε : ℤˣ, ∀ (E : HomotopyEquiv (CCell (emptyPair X)) (Sing (emptyPair X))),
    Filtered E.hom → ∀ (d₁ d₂ : C(sk X n,X)), productSkeleton d₁ d₂ n →
    ∀ (c : PDSpec.cycles (X := sk X n) ∅ n) (G : Ab.{u})
      (v : (CCell (emptyPair X)).X j →+ G), coD (CCell (emptyPair X)) G j (j+1) v = 0 →
    letI := cellList X j
    letI := cellList X d
    (∑ a : CellAt X j, ∑ b : CellAt X d, productDegrees ω e d₁ d₂ c a b •
      (v (DeckSpec.diskClass (emptyPair X) j a (ω j)) ⊗ₜ[ℤ]
        (E.hom.f d).hom (DeckSpec.diskClass (emptyPair X) d b (ω d)))) -
      (ε : ℤ) • productCap e (v.comp (E.inv.f j).hom.toAddMonoidHom)
        (((chainMap ℤ ℤ (TopCat.ofHom (d₂.prodMk d₁))).f n).hom c.val) ∈
      (chD (Sing (emptyPair X)) G (d+1) d).range
end ProductSpec
end IndexGeometry.TOP08.CollapseCap
