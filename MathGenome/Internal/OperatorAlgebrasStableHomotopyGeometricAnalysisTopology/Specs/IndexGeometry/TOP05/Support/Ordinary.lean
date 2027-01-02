import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Chains
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Homology
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.UniversalCoefficientsHomology
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open JointGeometry.Spectra.Specs P202.Cellular P202Specs.CellularChains P202.Homology
open JointTopology.Homology
open KTheoryFoundations.RelativeObstructionStages
universe u v
namespace IndexGeometry.TOP05.OrdinarySpec

abbrev Ch := ChainComplex (ModuleCat.{u} ℤ) ℤ
abbrev sing := ordinaryFunctor.{0,0,u} ℤ ℤ
abbrev cov (A : Type v) [AddCommGroup A] :=
  (P202Specs.UniversalCoefficientsHomology.tensorFunctor.{0,v,u} ℤ A).mapHomologicalComplex
    (ComplexShape.down ℤ)
abbrev contra (A : Type v) [AddCommGroup A] :=
  P202Specs.CohomologyPairs.dualComplexFunctor.{0,v,u,0} ℤ A (ComplexShape.down ℤ)

def models : Prop :=
  ∀ (K : Ch.{u}) (A : Type v) [AddCommGroup A],
    (cov A).obj K = Chains.tensorChains K A ∧
    (contra A).obj (op K) = Chains.homCochains K A

def Both (S : ShortComplex Ch.{u}) (A : Type v) [AddCommGroup A] : Prop :=
  LongSequence (S.map (cov A)) ∧ LongSequence (S.op.map (contra A))

def pairs : Prop :=
  ∀ (P : Pair.{u}) (A : Type v) [AddCommGroup A], Both (sequence sing P) A

def isoOnGroups {K L : Ch.{u}} (f : K ⟶ L) (A : Type v) [AddCommGroup A] : Prop :=
  QuasiIso ((cov A).map f) ∧ QuasiIso ((contra A).map f.op)

def excision : Prop :=
  ∀ (D : P202Specs.Excision.Data.{u}) (A : Type v) [AddCommGroup A],
    isoOnGroups (relativeMap sing D.inclusion) A

def invariant {K L : Ch.{u}} (f g : K ⟶ L) (A : Type v) [AddCommGroup A] : Prop :=
  ∀ n : ℤ, homologyMap ((cov A).map f) n = homologyMap ((cov A).map g) n ∧
    homologyMap ((contra A).map f.op) n = homologyMap ((contra A).map g.op) n

def homotopy : Prop :=
  ∀ (A : Type v) [AddCommGroup A],
    (∀ {X Y : TopCat.{u}} {f g : X ⟶ Y}, TopCat.Homotopy f g →
      invariant (sing.map f) (sing.map g) A) ∧
    ∀ {P Q : Pair.{u}} {f g : P ⟶ Q}, P202Specs.PrismHomotopy.PairHomotopy f g →
      invariant (relativeMap sing f) (relativeMap sing g) A

abbrev red (X : BasedSpace.{u}) : Ch := Chains.integralChains ⟨X.space,{X.point}⟩
def push {X Y : BasedSpace.{u}} (f : BasedMap X Y) : red X ⟶ red Y :=
  relativeMap sing (P := ⟨X.space,{X.point}⟩) (Q := ⟨Y.space,{Y.point}⟩)
    ⟨TopCat.ofHom f.hom, by rintro _ rfl; exact f.point_eq⟩

def wedges : Prop :=
  ∀ {J : Type u} (X : J → BasedSpace.{u}), (∀ i, Nonempty (Spaces.basedCells (X i))) →
    ∀ (A : Type v) [AddCommGroup A] (n : ℤ),
      IsIso (Sigma.desc (fun i => homologyMap ((cov A).map (push (wedgeInclusion X i))) n)) ∧
      IsIso (Pi.lift (fun i => homologyMap ((contra A).map (push (wedgeInclusion X i)).op) n))

abbrev coneSeq {X Y : BasedSpace.{u}} (f : BasedMap X Y) :=
  ShortComplex.cokernelSequence (push (coneInclusion f))

def cones : Prop :=
  ∀ {X Y : BasedSpace.{u}} (f : BasedMap X Y),
    Nonempty (Spaces.basedCells X) → Nonempty (Spaces.basedCells Y) →
    ∃ (p : BasedMap (mappingCone f) (suspension X))
      (q : (coneSeq f).X₃ ⟶ red (suspension X)),
      CofiberSpec.Boundary f p ∧ (coneSeq f).g ≫ q = push p ∧
      ∀ (A : Type v) [AddCommGroup A], Both (coneSeq f) A ∧ isoOnGroups q A

open P202Specs.ChainLES

/-- Maps of cofibers, including the map from the cone of the identity
which identifies each connecting morphism with suspension followed by f. -/
def coneMaps : Prop :=
  ∀ {X Y X' Y' : BasedSpace.{u}} (f : BasedMap X Y) (g : BasedMap X' Y')
    (a : BasedMap X X') (b : BasedMap Y Y'), (∀ x, b (f x) = g (a x)) →
    ∃ (c : BasedMap (mappingCone f) (mappingCone g)) (φ : coneSeq f ⟶ coneSeq g),
      (∀ y, c (coneInclusion f y) = coneInclusion g (b y)) ∧
      (∀ t x, c (coneCylinder f (t,x)) = coneCylinder g (t,a x)) ∧
      φ.τ₁ = push b ∧ φ.τ₂ = push c ∧
      ∀ (p : BasedMap (mappingCone f) (suspension X))
        (p' : BasedMap (mappingCone g) (suspension X'))
        (q : (coneSeq f).X₃ ⟶ red (suspension X))
        (q' : (coneSeq g).X₃ ⟶ red (suspension X')),
        CofiberSpec.Boundary f p → CofiberSpec.Boundary g p' →
        (coneSeq f).g ≫ q = push p → (coneSeq g).g ≫ q' = push p' →
        φ.τ₃ ≫ q' = q ≫ push (suspMap a)

def suspensionIso : Prop :=
  ∀ (X : BasedSpace.{u}), Nonempty (Spaces.basedCells X) →
    ∀ (A : Type v) [AddCommGroup A],
    let S := coneSeq (BasedMap.id X)
    ∃ (h : DegreewiseShortExact (S.map (cov A)))
      (k : DegreewiseShortExact (S.op.map (contra A))),
      ∀ n : ℤ, IsIso (connecting h (n+1) n (by simp)) ∧
        IsIso (connecting k n (n+1) (by simp))

def Compare {S T : ShortComplex Ch.{u}} (φ : S ⟶ T) (A : Type v) [AddCommGroup A] : Prop :=
  Both S A ∧ Both T A ∧ isoOnGroups φ.τ₁ A ∧ isoOnGroups φ.τ₂ A ∧ isoOnGroups φ.τ₃ A

def Natural {S T : ShortComplex Ch.{u}} (φ ψ : S ⟶ T) : Prop :=
  Nonempty (Homotopy φ.τ₁ ψ.τ₁) ∧ Nonempty (Homotopy φ.τ₂ ψ.τ₂) ∧
    Nonempty (Homotopy φ.τ₃ ψ.τ₃)

abbrev normChains :=
  SSet.normalizedChainComplexFunctorObj (ModuleCat.of.{u} ℤ (ULift.{u} ℤ)) ⋙
    (degreeEmbedding 0).extendFunctor _
abbrev realizeChains := SSet.toTop.{u} ⋙ sing

def simplicial : Prop :=
  ∃ e : normChains.{u} ⟶ realizeChains,
    ∀ {B X : SSet.{u}} (i : B ⟶ X) [Mono i],
      ∃ φ : ShortComplex.cokernelSequence (normChains.map i) ⟶
        ShortComplex.cokernelSequence (realizeChains.map i),
        φ.τ₁ = e.app B ∧ φ.τ₂ = e.app X ∧
        ∀ (A : Type v) [AddCommGroup A], Compare φ A

variable {X Y : Type u} [TopologicalSpace X] [CWStructure X]
  [TopologicalSpace Y] [CWStructure Y]

abbrev cellSeq (B : Subcomplex X) :=
  letI := subcomplexCWStructure B
  (ShortComplex.cokernelSequence (cellularChainMap ℤ ℤ (Chains.cellInclusion B))).map
    ((degreeEmbedding 0).extendFunctor _)

abbrev spacePair (B : Subcomplex X) : Pair := ⟨TopCat.of X,B.carrier⟩

def cellular : Prop :=
  ∃ e : ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (B : Subcomplex X),
    cellSeq B ⟶ sequence sing (spacePair B),
    (∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (B : Subcomplex X)
        (A : Type v) [AddCommGroup A], Compare (e B) A) ∧
    ∀ {X Y : Type u} [TopologicalSpace X] [CWStructure X] [TopologicalSpace Y]
      [CWStructure Y] (B : Subcomplex X) (D : Subcomplex Y) (f : CellularMap X Y)
      (h : Set.MapsTo f.map B.carrier D.carrier),
      letI := subcomplexCWStructure B
      letI := subcomplexCWStructure D
      ∃ (r : CellularMap B D) (ψ : cellSeq B ⟶ cellSeq D),
        (∀ b, (r.map b).val = f.map b.val) ∧
        ψ.τ₁ = extendMap (cellularChainMap ℤ ℤ r) (degreeEmbedding 0) ∧
        ψ.τ₂ = extendMap (cellularChainMap ℤ ℤ f) (degreeEmbedding 0) ∧
        Natural (ψ ≫ e D) (e B ≫ sequenceMap sing ⟨TopCat.ofHom f.map,h⟩)

def incidence : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] (n : ℕ)
    (z : Cell X (n+1) →₀ ℤ) (b : Cell X n),
    Chains.cellCoordinates X n (differential X ℤ ℤ n
      ((Chains.cellCoordinates X (n+1)).symm z)) b =
        z.sum fun c a => a * Chains.incidenceDegree X n c b

end IndexGeometry.TOP05.OrdinarySpec
