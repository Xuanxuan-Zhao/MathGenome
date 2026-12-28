import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.ThomLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DCup

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory HomologicalComplex
open scoped TensorProduct
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open P202Specs.LocalOrientation P202Specs.CompactOrientation
open P202Specs.AlexanderWhitney P202Specs.EilenbergZilber
open P202Specs.RelativeCupProduct P202Specs.CapProducts
open P202Specs.UniversalCoefficientsCohomology (evaluation)
namespace JointTopology.ThomCap
universe u
variable (R : Type u) [CommRing R]

abbrev Hrel (P : Pair.{0}) (k : ℕ) := relativeHomology R R P (k : ℤ)
abbrev ev (P : Pair.{0}) (k : ℕ) := evaluation R R (ordinary R R P) (k : ℤ)
abbrev box (P Q : Pair.{0}) := EZSpec.sides P.space Q.space P.subspace Q.subspace
def fst (P Q : Pair.{0}) : (box P Q).leftPair ⟶ P :=
  ⟨firstProjection _ _, fun _ h => h⟩
def snd (P Q : Pair.{0}) : (box P Q).rightPair ⟶ Q :=
  ⟨secondProjection _ _, fun _ h => h⟩
def slice (P Q : Pair.{0}) (y : Q.space) : P ⟶ (box P Q).leftPair :=
  ⟨TopCat.ofHom ⟨fun x => (x,y),continuous_id.prodMk continuous_const⟩,fun _ h => h⟩

def Rep (P : Pair.{0}) (k : ℕ) (a : Chains R P.space k) (x : Hrel R P k) : Prop :=
  ∃ z : (ordinary R R P).cycles (k : ℤ),
    (ordinary R R P).iCycles _ z = DiskSpec.rel R P a ∧
    (ordinary R R P).homologyπ _ z = x

/-- Normal-first product orientation in relative Eilenberg-Zilber coordinates.
AW on the sum quotient sends the local class to the tensor of the two
generators, modulo tensor boundaries and the two sides. -/
def Ordered (P Q : Pair.{0}) (r k : ℕ) (x : Hrel R P r) (y : Hrel R Q k)
    (w : Hrel R (box P Q).unionPair (r+k)) : Prop :=
  let B := box P Q
  ∃ (a : Chains R P.space r) (b : Chains R Q.space k)
    (c : Chains R B.space (r+k)) (z : (sumQuotient R B).cycles ((r+k : ℕ) : ℤ)),
    Rep R P r a x ∧ Rep R Q k b y ∧
    (sumQuotient R B).iCycles _ z = (sumProjection R B).f _
      ((ordinaryNonnegativeIso R R B.space (r+k)).inv c) ∧
    homologyMap (sumToUnion R B) _ ((sumQuotient R B).homologyπ _ z) = w ∧
    ∃ (d : Total R P.space Q.space (r+k+1))
      (e : Total R P.space Q.space (r+k)),
      e ∈ tensorPair R P.space Q.space P.subspace Q.subspace (r+k) ∧
      aw R P.space Q.space (r+k) c =
        (show Total R P.space Q.space (r+k) from Pi.single ⟨(r,k),rfl⟩ (a ⊗ₜ[R] b)) +
        totalBoundary R P.space Q.space (r+k) d + e

variable {S : Type} [TopologicalSpace S] {V : TopCat.{0}}
abbrev supports (A : Set V) (π : V ⟶ TopCat.of S) (s : S) : TwoSubspaces :=
  ⟨V,Aᶜ,{v | π v ≠ s}⟩
def base (A : Set V) (π : V ⟶ TopCat.of S) (s : S) :
    (supports A π s).rightPair ⟶ localPair S s := ⟨π,fun _ h => h⟩

/-- Local product charts for a tube. The normal orientation is specified
by the positive fiber test for u and the ordered product with the base.
Only the local values of the relative ambient class are needed. -/
def NormalFirst (A : Set V) (π : V ⟶ TopCat.of S) (r k : ℕ)
    (o : LocalChoice R k S) (u : HR R ⟨V,Aᶜ⟩ r) (μ : Hrel R ⟨V,Aᶜ⟩ (r+k)) : Prop :=
  ∀ s : S, let T := supports A π s
    ∃ (P Q : Pair.{0}) (j : (box P Q).Map T) (g : Q ⟶ localPair S s)
      (q : Q.space) (x : Hrel R P r) (y : Hrel R Q k)
      (w : Hrel R (box P Q).unionPair (r+k)),
      (box P Q).IsOpen ∧
      ContinuousMap.Homotopic (ContinuousMap.id Q.space) (ContinuousMap.const _ q) ∧
      j.rightMap ≫ base A π s = snd P Q ≫ g ∧
      ev R P r (relativePullback R (slice P Q q ≫ j.leftMap) r u) x = 1 ∧
      (relativeHomologyFunctor R R (k : ℤ)).map g y = o s ∧
      Ordered R P Q r k x y w ∧
      (relativeHomologyFunctor R R ((r+k : ℕ) : ℤ)).map j.unionMap w =
        (relativeHomologyFunctor R R ((r+k : ℕ) : ℤ)).map
          (DCupSpec.weaken V (Set.subset_union_left (s := T.left) (t := T.right))) μ

def projectionType : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (r k : ℕ) (S : Type) [TopologicalSpace S] [CompactSpace S]
    (M : P202Specs.LocalOrientation.Manifold k S) (o : P202Specs.LocalOrientation.Orientation R M)
    (F : homology R R (TopCat.of S) k),
    HasLocalValues R o.val Set.univ (absoluteToSupported R S k F) →
    ∀ (V : TopCat.{0}) (A : Set V), IsClosed A → ∀ (π : V ⟶ TopCat.of S)
      (u : HR R ⟨V,Aᶜ⟩ r) (μ : Hrel R ⟨V,Aᶜ⟩ (r+k)), NormalFirst R A π r k o.val u μ →
    ∀ d : PairProducts.{u,0} R,
      (homologyFunctor R R (k : ℤ)).map π
        (DCupSpec.shiftH R _ (by omega : ((r+k : ℕ) : ℤ)-r=(k : ℤ))
          (d.relative ⟨V,Aᶜ⟩ r ((r+k : ℕ) : ℤ) (u ⊗ₜ[R] μ))) = F

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.BundleOperationsData
  SmoothManifolds.AbstractTubularData P202Specs.ThomClass
open OrientationSpec LinearSignSpec DiskSpec
attribute [local instance] normalTopology

def chartValue {n : ℕ} {X : Type} [TopologicalSpace X] (c : Chart n X)
    (p : c.source) (s : ℤˣ) (z : LocalGroup R X p.val n) : Prop :=
  ∃ a : Hrel R (chartLocalPair c p) n,
    (relativeHomologyFunctor R R n).map (chartInclusion c p) a = z ∧
    Oriented R (frame n) s ((relativeHomologyFunctor R R n).map (centered c p) a)

def upFrame {r m : ℕ} (B : E r ≃L[ℝ] Euclidean m) :
    punctured r ⟶ modelPair.{0} m :=
  ⟨TopCat.ofHom ⟨fun v => ULift.up (B v),continuous_uliftUp.comp B.continuous⟩,
   fun _ h e => h (B.injective (e.trans B.map_zero.symm))⟩

variable {r k : ℕ} {Y : Type} [TopologicalSpace Y]
  {T : SmoothManifold k .euclidean S} {U : SmoothManifold (r+k) .euclidean Y}
  {i : S → Y} (N : NormalBundle T U i) (K : TubularNeighborhood N)

def tubeSet : Set K.target := Subtype.val ⁻¹' Set.range i
def tubeIn : (⟨TopCat.of K.target,(tubeSet N K)ᶜ⟩ : Pair) ⟶ ambientPair i :=
  ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,fun _ h => h⟩
def tubeProj : TopCat.of K.target ⟶ TopCat.of S :=
  TopCat.ofHom ⟨fun v => (K.homeomorph.symm v).val.proj,
    (continuous_iff_continuousAt.mpr fun z => ((normalBundle N).projection_smooth z).1).comp
      (continuous_subtype_val.comp K.homeomorph.symm.continuous)⟩

/-- Pointwise determinant convention in signed coordinates. B is the normal
frame. L lifts the quotient basis. A has the lifted columns first and the
inclusion differential last. The signed scalar rule also works for empty
blocks. In characteristic two both signs represent the same generator. -/
def normalSigns (o : LocalChoice R k S) (O : LocalChoice R (r+k) Y)
    (ν : P202Specs.ThomClass.Orientation R N r) : Prop :=
  ∀ p : S, ∃ (a : S) (ha : p ∈ (normalBundle N).baseSet a)
    (c : Chart k S) (_ : c ∈ T.smoothStructure.val) (hp : p ∈ c.source)
    (d : Chart (r+k) Y) (hd : d ∈ U.smoothStructure.val) (hi : i p ∈ d.source)
    (L : Euclidean (r+k-k) →L[ℝ] Euclidean (r+k))
    (B : E r ≃L[ℝ] Euclidean (r+k-k)) (A : E (r+k) ≃L[ℝ] Euclidean (r+k))
    (s t b : ℤˣ) (g : HR R (modelPair.{0} (r+k-k)) r),
    HasFDerivAt (fun v => (d (fiberImage N K a p ha v)).val) L 0 ∧
    (∀ v, (LinearMap.range (N.differential p)).mkQ
      ((N.ambientTangent.fiberCoordinates.equiv d hd (i p) hi).symm (L v)) =
        (fiberLinearCoordinates N a p ha).symm v) ∧
    (∀ x : E r, ∀ y : E k, A ((joinLocal r k).map (x,y)) =
      L (B x) + SmoothManifolds.FiniteRegularityData.chartDerivative c d i p (frame k y)) ∧
    chartValue R c ⟨p,hp⟩ s (o p) ∧ chartValue R d ⟨i p,hi⟩ t (O (i p)) ∧
    b.val * s.val * sign (A.trans (frame (r+k)).symm) = t.val ∧
    relativePullback R (fiberCoordinates N a p ha) r g = ν.generator p ∧
    ∀ x, Oriented R (ContinuousLinearEquiv.refl ℝ (E r)) b x →
      ev R (punctured r) r (relativePullback R (upFrame B) r g) x = 1

def geometricType : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (r k : ℕ) (S Y : Type) [TopologicalSpace S] [TopologicalSpace Y]
    [CompactSpace S] [CompactSpace Y] (T : SmoothManifold k .euclidean S)
    (U : SmoothManifold (r+k) .euclidean Y) (i : S → Y),
    SmoothManifolds.MapClassData.IsSmoothEmbedding T U i →
    ∀ (N : NormalBundle T U i) (K : TubularNeighborhood N), NormalCompatible N K →
    ∀ (o : P202Specs.LocalOrientation.Orientation R (forgetSmooth T))
      (O : P202Specs.LocalOrientation.Orientation R (forgetSmooth U))
      (ν : P202Specs.ThomClass.Orientation R N r), normalSigns R N K o.val O.val ν →
    ∀ (F : homology R R (TopCat.of S) k) (G : homology R R (TopCat.of Y) ((r+k : ℕ) : ℤ)),
    HasLocalValues R o.val Set.univ (absoluteToSupported R S k F) →
    HasLocalValues R O.val Set.univ (absoluteToSupported R Y (r+k) G) →
    ∀ (u : HR R (ambientPair i) r), ThomSpec.embedded R N ν u →
    ∀ μ : Hrel R ⟨TopCat.of K.target,(tubeSet N K)ᶜ⟩ (r+k),
    (relativeHomologyFunctor R R ((r+k : ℕ) : ℤ)).map (tubeIn N K) μ =
      (relativeHomologyFunctor R R ((r+k : ℕ) : ℤ)).map
        (supportMap (Set.subset_univ (Set.range i))) (absoluteToSupported R Y (r+k) G) →
    NormalFirst R (tubeSet N K) (tubeProj N K) r k o.val
      (relativePullback R (tubeIn N K) r u) μ ∧
    ∀ d : PairProducts.{u,0} R,
      (homologyFunctor R R (k : ℤ)).map (tubeProj N K)
        (DCupSpec.shiftH R _ (by omega : ((r+k : ℕ) : ℤ)-r=(k : ℤ))
          (d.relative ⟨TopCat.of K.target,(tubeSet N K)ᶜ⟩ r ((r+k : ℕ) : ℤ)
            (relativePullback R (tubeIn N K) r u ⊗ₜ[R] μ))) = F
end JointTopology.ThomCap
