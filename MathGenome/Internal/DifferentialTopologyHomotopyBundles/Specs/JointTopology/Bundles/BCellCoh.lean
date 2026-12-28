import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CellComparison

noncomputable section
open CategoryTheory HomologicalComplex
open P202.Cellular P202Specs.RelativeSingularChains P202Specs.CellularChains
open P202Specs.SingularChains P202Specs.CohomologyPairs
open JointTopology.CellQuotients JointTopology.CellChains JointTopology.CellComparison
open P202Specs.RelativeFundamentalClass.Triple
universe v w
namespace JointTopology.BCellCoh
variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] (A : Subcomplex X) (B : Subcomplex Y)

def trivialAction : Action (Multiplicative (ZMod 1)) A where
  act _ := CellularMap.id X
  one _ := rfl
  mul _ _ _ := rfl
  stable _ _ h := h
  perm _ _ := Equiv.refl _
  transport _ _ _ _ := rfl
  free _ _ _ _ := Subsingleton.elim _ _

abbrev cells := (CCell A).extend (degreeEmbedding 0)
abbrev chains := ordinary ℤ ℤ (total A)
abbrev atNat (K : ChainComplex (ModuleCat.{w} ℤ) ℕ) (n : ℕ) :=
  K.extendXIso (degreeEmbedding 0) (i := n) (i' := (n : ℤ))
    (by change (0 : ℤ) + n = n; omega)

structure Model where
  p : Comparison (trivialAction A)
  bridge : (Sing A).extend (degreeEmbedding 0) ≅ chains A
  agrees : ∀ n : ℕ, bridge.hom.f (n : ℤ) =
    (atNat (Sing A) n).hom ≫ (ordinaryDegreeIso ℤ ℤ (total A) n).inv

variable {A B}
abbrev compare (m : Model A) : cells A ⟶ chains A :=
  extendMap m.p.e.hom (degreeEmbedding 0) ≫ m.bridge.hom

variable (M : Type v) [AddCommGroup M]
abbrev cellular (A : Subcomplex X) :=
  P202Specs.UniversalCoefficientsCohomology.dualChain ℤ M (cells A)
abbrev pull {C D : ChainComplex (ModuleCat.{w} ℤ) ℤ} (f : C ⟶ D) :=
  (dualComplexFunctor ℤ M (.down ℤ)).map f.op
abbrev comparison (m : Model A) (q : ℤ) :
    relativeCohomology ℤ M (total A) q ⟶ (cellular M A).homology q :=
  homologyMap (pull M (compare m)) q

abbrev projLayer (A : Subcomplex X) (n : ℕ) : stagePair A (n+1) ⟶ layer A n :=
  tripleProjection (show (stagePair A (n+1)).subspace ⊆ (layer A n).subspace from
    fun _ hx => Or.inl hx)
abbrev rel := relativeFunctor (ordinaryFunctor ℤ ℤ : TopCat.{w} ⥤ _)

namespace Expected
def models : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] (A : Subcomplex X), Nonempty (Model A)

def isomorphism : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] {A : Subcomplex X} (m : Model A),
    (∃ e : HomotopyEquiv (cells A) (chains A), e.hom = compare m) ∧
    ∀ (M : Type v) [AddCommGroup M] (q : ℤ), IsIso (comparison M m q)

def natural : Prop :=
  ∀ {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    {A : Subcomplex X} {B : Subcomplex Y} (m : Model A) (k : Model B)
    (f : CellularMap X Y) (h : Set.MapsTo f.map A.carrier B.carrier),
    ∃ F : CCell A ⟶ CCell B, (∀ n, F.f n = layerPush A B f h n) ∧
    ∀ (M N : Type v) [AddCommGroup M] [AddCommGroup N] (g : M →ₗ[ℤ] N) (q : ℤ),
      let change := P202Specs.UniversalCoefficientsCohomology.coefficientMap ℤ M N
      homologyMap (pull M (rel.map (onTotal A B f h)) ≫ change (chains A) g) q ≫
        comparison N m q =
      comparison M k q ≫ homologyMap (pull M (extendMap F (degreeEmbedding 0)) ≫
        change (cells A) g) q

/-- A skeletal relative cocycle is a functional on chains modulo boundaries.
When restriction factors through this cocycle, the cellular representative
evaluates on a disk by pulling the cocycle back along its characteristic map. -/
def disks : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] {A : Subcomplex X} (m : Model A)
    (M : Type v) [AddCommGroup M] (n : ℕ)
    (a : (chains A).X (n : ℤ) →ₗ[ℤ] M)
    (b : (ordinary ℤ ℤ (layer A n)).opcycles (n : ℤ) →ₗ[ℤ] M),
    (∀ x, a ((rel.map (toUnion A (n+1))).f (n : ℤ) x) =
      b ((ordinary ℤ ℤ (layer A n)).pOpcycles (n : ℤ)
        ((rel.map (projLayer A n)).f (n : ℤ) x))) →
    ∀ (c : Index A n) (z : relativeHomology ℤ ℤ (referenceDiskPair.{w} n) (n : ℤ)),
      a ((compare m).f (n : ℤ) ((atNat (CCell A) n).inv
        (homologyMap (rel.map (diskMap A n c)) (n : ℤ) z))) =
      b (opcyclesMap (rel.map (diskMap A n c)) (n : ℤ)
        ((ordinary ℤ ℤ (referenceDiskPair.{w} n)).homologyι (n : ℤ) z))
end Expected
end JointTopology.BCellCoh
