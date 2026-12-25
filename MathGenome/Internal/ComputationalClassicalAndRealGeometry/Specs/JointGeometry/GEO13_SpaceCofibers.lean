import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Homology
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CellularApproximation
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.GoodPairQuotient

noncomputable section

open Set CategoryTheory CategoryTheory.Limits Opposite
open scoped unitInterval
open JointGeometry.Spectra.Specs
open JointGeometry.Homology.Specs

universe u v r

namespace JointGeometry.SpaceCofibers.Specs

abbrev cells (X : BasedCW.{u}) := X.cells

attribute [local instance] cells
local instance (X : BasedCW.{u}) : T2Space X.toBasedSpace := X.hausdorff

abbrev Subcomplex (X : BasedCW.{u}) :=
  Topology.CWComplex.Subcomplex (Set.univ : Set X.toBasedSpace)

abbrev skeleton (X : BasedCW.{u}) (n : ℕ) : Set X.toBasedSpace :=
  Topology.CWComplex.skeleton (Set.univ : Set X.toBasedSpace) n

def IsCellularOn {X : BasedCW.{u}} {Y : BasedCW.{v}}
    (f : X.toBasedSpace → Y.toBasedSpace) (S : Set X.toBasedSpace) : Prop :=
  ∀ n : ℕ, MapsTo f (S ∩ skeleton X n) (skeleton Y n)

/-- A CW subcomplex containing the distinguished vertex. -/
structure BasedPair (X : BasedCW.{u}) where
  subcomplex : Subcomplex X
  point_mem : X.point ∈ subcomplex

def subspace {X : BasedCW.{u}} (A : BasedPair X) : BasedSpace.{u} :=
  based (A.subcomplex : Set X.toBasedSpace) ⟨X.point, A.point_mem⟩

def inclusion {X : BasedCW.{u}} (A : BasedPair X) :
    BasedMap (subspace A) X.toBasedSpace :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩, rfl⟩

def subspaceMap {X Y : BasedCW.{u}} {A : BasedPair X} {B : BasedPair Y}
    (f : BasedMap X.toBasedSpace Y.toBasedSpace) (h : MapsTo f A.subcomplex B.subcomplex) :
    BasedMap (subspace A) (subspace B) :=
  ⟨⟨fun x => ⟨f x.val, h x.property⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩, Subtype.ext f.point_eq⟩

def pair {X : BasedCW.{u}} (A : BasedPair X) : Pair.{u} :=
  ⟨X.space, A.subcomplex⟩

open P202Specs.GoodPairQuotient in
def quotient {X : BasedCW.{u}} (A : BasedPair X) : BasedSpace.{u} :=
  ⟨quotientSpace (pair A), quotientProjection (pair A) X.point⟩

open P202Specs.GoodPairQuotient in
def quotientMap {X : BasedCW.{u}} (A : BasedPair X) :
    BasedMap X.toBasedSpace (quotient A) :=
  ⟨(quotientProjection (pair A)).hom, rfl⟩

def collapseCone {X : BasedCW.{u}} (A : BasedPair X) :
    BasedMap (mappingCone (inclusion A)) (quotient A) where
  hom := ⟨Quot.lift (Sum.elim (quotientMap A) (fun _ => (quotient A).point)) (by
    intro a b hab
    cases hab with
    | bottom x =>
      exact Quotient.sound (Or.inr ⟨A.point_mem, x.property⟩)
    | top | base => rfl),
    continuous_quot_lift _ (continuous_sum_dom.mpr
      ⟨(quotientMap A).hom.continuous, continuous_const⟩)⟩
  point_eq := rfl

def coneBoundary {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    BasedMap (mappingCone f) (suspension X) where
  hom := ⟨Quot.lift (Sum.elim (fun _ => (suspension X).point)
      (fun p => suspMk X p.1 p.2)) (by
        intro a b hab
        cases hab with
        | bottom => exact suspMk_eq_point (Or.inl rfl)
        | top => exact suspMk_eq_point (Or.inr (Or.inl rfl))
        | base => exact suspMk_eq_point (Or.inr (Or.inr rfl))),
    continuous_quot_lift _ (continuous_sum_dom.mpr ⟨continuous_const, continuous_suspMk X⟩)⟩
  point_eq := rfl

/-- The map of cofibers induced by an actual commutative square. -/
def coneMap {X Y X' Y' : BasedSpace.{u}}
    (f : BasedMap X Y) (f' : BasedMap X' Y')
    (a : BasedMap X X') (b : BasedMap Y Y') (h : ∀ x : X, b (f x) = f' (a x)) :
    BasedMap (mappingCone f) (mappingCone f') where
  hom := ⟨Quot.lift (Sum.elim (fun y => coneInclusion f' (b y))
      (fun p => coneCylinder f' (p.1, a p.2))) (by
        intro v w hw
        cases hw with
        | bottom x =>
          exact (coneCylinder_zero f' (a x)).trans (congrArg (coneInclusion f') (h x).symm)
        | top x =>
          exact (coneCylinder_one f' (a x)).trans
            (congrArg (coneInclusion f') b.point_eq).symm
        | base t =>
          exact ((congrArg (fun z => coneCylinder f' (t, z)) a.point_eq).trans
            (coneCylinder_point f' t)).trans
              (congrArg (coneInclusion f') b.point_eq).symm),
    continuous_quot_lift _ (continuous_sum_dom.mpr
      ⟨(coneInclusion f').hom.continuous.comp b.hom.continuous,
        (coneCylinder f').continuous.comp
          (continuous_fst.prodMk (a.hom.continuous.comp continuous_snd))⟩)⟩
  point_eq := (congrArg (coneInclusion f') b.point_eq).trans (coneInclusion f').point_eq

def HasBasedInverse {X Y : BasedSpace.{u}} (f : BasedMap X Y) : Prop :=
  ∃ g : BasedMap Y X,
    (g.comp f).hom.HomotopicRel (BasedMap.id X).hom {X.point} ∧
    (f.comp g).hom.HomotopicRel (BasedMap.id Y).hom {Y.point}

def IsExactAt {X Y Z : BasedSpace.{u}} (f : BasedMap X Y) (g : BasedMap Y Z) : Prop :=
  ∀ (T : BasedSpace.{u}) (a : BasedMap Y T),
    (a.comp f).hom.HomotopicRel (BasedMap.const X T).hom {X.point} ↔
      ∃ b : BasedMap Z T, (b.comp g).hom.HomotopicRel a.hom {Y.point}

def iteratedSuspension (X : BasedSpace.{u}) : ℕ → BasedSpace.{u}
  | 0 => X
  | n+1 => suspension (iteratedSuspension X n)

def iteratedSuspMap {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    (n : ℕ) → BasedMap (iteratedSuspension X n) (iteratedSuspension Y n)
  | 0 => f
  | n+1 => suspMap (iteratedSuspMap f n)

def skeletonInclusion (X : BasedCW.{u}) (n : ℕ) :
    TopCat.of (skeleton X n) ⟶ X.space :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

def pullback (R : Type r) [CommRing R] (n : ℤ) {X Y : BasedSpace.{u}}
    (f : BasedMap X Y) : reducedHC R Y.space n ⟶ reducedHC R X.space n :=
  (reducedCohomologyFunctor R n).map (TopCat.ofHom f.hom).op

open P202Specs.CohomologyPairs P202Specs.ChainLES in
def PairConnecting (R : Type r) [CommRing R]
    (P : Pair.{u}) (h : DegreewiseShortExact (cochainSequence R R P)) (k : ℤ) :
    HC R P.sub k ⟶ HCR R P (k + 1) :=
  connecting h k (k + 1) (by simp)

open P202Specs.CohomologyPairs P202Specs.ChainLES in
def ConnectsNaturally (R : Type r) [CommRing R] : Prop :=
  ∀ {P Q : Pair.{u}} (f : P ⟶ Q)
    (hP : DegreewiseShortExact (cochainSequence R R P))
    (hQ : DegreewiseShortExact (cochainSequence R R Q)) (k : ℤ),
    (cohomologyFunctor R k).map f.restrict.op ≫ PairConnecting R P hP k =
      PairConnecting R Q hQ k ≫ (JointGeometry.Homology.Specs.relativeCohomologyFunctor R (k + 1)).map f.op

open P202Specs.RelativeSingularChains P202Specs.SingularChains
  P202Specs.CohomologyPairs in
def reducedPairSequence (R : Type r) [CommRing R] (P : JointGeometry.Homology.Specs.Pair.{u}) :
    ShortComplex (CochainComplex (ModuleCat.{max r u} R) ℤ) :=
  let F := dualComplexFunctor R R (ComplexShape.down ℤ)
  have : F.PreservesZeroMorphisms := inferInstanceAs ((dualComplexFunctor R R (ComplexShape.down ℤ)).PreservesZeroMorphisms)
  let S := sequence (reducedFunctor R R) P
  ShortComplex.mk (F.map S.g.op) (F.map S.f.op) (by
    have hh := F.congr_map (congrArg Quiver.Hom.op S.zero)
    rw [op_zero, Functor.map_zero] at hh
    change F.map (S.f ≫ S.g).op = 0 at hh
    exact (F.map_comp S.g.op S.f.op).symm.trans hh)

namespace Expected

def cellularApproximation : Prop :=
  ∀ {X : BasedCW.{u}} {Y : BasedCW.{v}} (A : BasedPair X)
    (f : X.toBasedSpace → Y.toBasedSpace) (hf : Continuous f)
    (_hpoint : f X.point = Y.point),
    IsCellularOn f A.subcomplex →
    ∃ g : C(X.toBasedSpace, Y.toBasedSpace), g X.point = Y.point ∧
      IsCellularOn g univ ∧
      (⟨f, hf⟩ : C(X.toBasedSpace, Y.toBasedSpace)).HomotopicRel g A.subcomplex

def compactMapFiniteSkeleton : Prop :=
  ∀ {D : Type v} [TopologicalSpace D] [CompactSpace D] (X : BasedCW.{u})
    (f : C(D, X.toBasedSpace)),
    ∃ n : ℕ, range f ⊆ skeleton X n

def skeletalCohomology : Prop :=
  ∀ (R : Type r) [CommRing R] (X : BasedCW.{u}) (k n : ℕ), k + 1 ≤ n →
    IsIso ((reducedCohomologyFunctor R (k : ℤ)).map (skeletonInclusion X n).op)

def quotientHomotopyEquivalence : Prop :=
  ∀ {X : BasedCW.{u}} (A : BasedPair X), HasBasedInverse (collapseCone A)

def quotientCohomology : Prop :=
  ∀ (R : Type r) [CommRing R] {X : BasedCW.{u}} (A : BasedPair X) (k : ℤ),
    IsIso ((relativeCohomologyFunctor R k).map
      (P202Specs.GoodPairQuotient.quotientPairMap (pair A)).op)

def mappingConeExact : Prop :=
  ∀ {X Y : BasedSpace.{u}} (f : BasedMap X Y), IsExactAt f (coneInclusion f)

def mappingConeBoundaryExact : Prop :=
  ∀ {X Y : BasedSpace.{u}} (f : BasedMap X Y), IsExactAt (coneInclusion f) (coneBoundary f)

def suspensionExact : Prop :=
  ∀ {X Y : BasedSpace.{u}} (f : BasedMap X Y), IsExactAt (coneBoundary f) (suspMap f)

/-- All terms of the Puppe sequence in the mapping-cone model. -/
def puppeExact : Prop :=
  ∀ {X Y : BasedSpace.{u}} (f : BasedMap X Y) (n : ℕ),
    IsExactAt (iteratedSuspMap f n) (iteratedSuspMap (coneInclusion f) n) ∧
    IsExactAt (iteratedSuspMap (coneInclusion f) n) (iteratedSuspMap (coneBoundary f) n) ∧
    IsExactAt (iteratedSuspMap (coneBoundary f) n) (iteratedSuspMap (suspMap f) n)

open P202Specs.GoodPairQuotient in
def reducedQuotientIdentification : Prop :=
  ∀ (R : Type r) [CommRing R] {X : BasedCW.{u}} (A : BasedPair X) (k : ℤ),
    ∃ e : reducedHC R (quotient A).space k ≅ reducedHCR R (pair A) k,
      HomologicalComplex.homologyMap
        ((P202Specs.CohomologyPairs.dualComplexFunctor R R (ComplexShape.down ℤ)).map
          (P202Specs.RelativeSingularChains.projection (P202Specs.SingularChains.reducedFunctor R R) (quotientPair (pair A))).op) k ≫
          e.hom = (reducedRelativeCohomologyFunctor R k).map (quotientPairMap (pair A)).op

def puppeNaturality : Prop :=
  ∀ {X Y X' Y' : BasedSpace.{u}}
    (f : BasedMap X Y) (f' : BasedMap X' Y')
    (a : BasedMap X X') (b : BasedMap Y Y') (h : ∀ x : X, b (f x) = f' (a x)),
    (coneMap f f' a b h).comp (coneInclusion f) = (coneInclusion f').comp b ∧
    (coneBoundary f').comp (coneMap f f' a b h) = (suspMap a).comp (coneBoundary f) ∧
    (suspMap b).comp (suspMap f) = (suspMap f').comp (suspMap a)

def suspensionCohomology : Prop :=
  ∀ (R : Type r) [CommRing R],
    ∃ e : ∀ (X : BasedCW.{u}) (k : ℤ),
      reducedHC R X.space k ≅ reducedHC R (suspension X.toBasedSpace).space (k + 1),
      ∀ {X Y : BasedCW.{u}} (f : BasedMap X.toBasedSpace Y.toBasedSpace) (k : ℤ),
        pullback R k f ≫ (e X k).hom =
          (e Y k).hom ≫ pullback R (k + 1) (suspMap f)

def subcomplexSuspension : Prop :=
  ∀ (R : Type r) [CommRing R],
    ∃ e : ∀ {X : BasedCW.{u}} (A : BasedPair X) (k : ℤ),
      reducedHC R (subspace A).space k ≅ reducedHC R (suspension (subspace A)).space (k+1),
      ∀ {X Y : BasedCW.{u}} (A : BasedPair X) (B : BasedPair Y)
        (f : BasedMap X.toBasedSpace Y.toBasedSpace) (h : MapsTo f A.subcomplex B.subcomplex) (k : ℤ),
        pullback R k (subspaceMap f h) ≫ (e A k).hom =
          (e B k).hom ≫ pullback R (k+1) (suspMap (subspaceMap f h))

open P202Specs.ChainLES in
def reducedPairLongExact : Prop :=
  ∀ (R : Type r) [CommRing R],
    ∃ h : ∀ P : Pair.{u}, DegreewiseShortExact (reducedPairSequence R P),
      (∀ (P : Pair.{u}) (k : ℤ), (segment (h P) k (k+1) (by simp)).Exact) ∧
      ∀ {P Q : Pair.{u}} (f : P ⟶ Q) (k : ℤ),
        (reducedCohomologyFunctor R k).map f.restrict.op ≫
          connecting (h P) k (k+1) (by simp) =
        connecting (h Q) k (k+1) (by simp) ≫
          (reducedRelativeCohomologyFunctor R (k+1)).map f.op

open P202Specs.ChainLES P202Specs.GoodPairQuotient in
/-- The pair boundary with the positive cochain convention is suspension
followed by pullback along the connecting arrow of the quotient cofiber sequence. -/
def connectingThroughCofiber : Prop :=
  ∃ d : ∀ {X : BasedCW.{u}} (A : BasedPair X),
      BasedMap (quotient A) (suspension (subspace A)),
    (∀ {X : BasedCW.{u}} (A : BasedPair X),
      ((d A).comp (collapseCone A)).hom.HomotopicRel
        (coneBoundary (inclusion A)).hom {(mappingCone (inclusion A)).point}) ∧
    ∀ (R : Type r) [CommRing R],
      ∃ e : ∀ {X : BasedCW.{u}} (A : BasedPair X) (k : ℤ),
          reducedHC R (subspace A).space k ≅
            reducedHC R (suspension (subspace A)).space (k+1),
        (∀ {X Y : BasedCW.{u}} (A : BasedPair X) (B : BasedPair Y)
          (f : BasedMap X.toBasedSpace Y.toBasedSpace)
          (hf : MapsTo f A.subcomplex B.subcomplex) (k : ℤ),
          pullback R k (subspaceMap f hf) ≫ (e A k).hom =
            (e B k).hom ≫ pullback R (k+1) (suspMap (subspaceMap f hf))) ∧
        ∀ {X : BasedCW.{u}} (A : BasedPair X)
          (h : DegreewiseShortExact (reducedPairSequence R (pair A))) (k : ℤ),
          ∃ q : reducedHC R (quotient A).space (k+1) ≅ reducedHCR R (pair A) (k+1),
            HomologicalComplex.homologyMap
              ((P202Specs.CohomologyPairs.dualComplexFunctor R R (ComplexShape.down ℤ)).map
                (P202Specs.RelativeSingularChains.projection
                  (P202Specs.SingularChains.reducedFunctor R R)
                  (quotientPair (pair A))).op) (k+1) ≫ q.hom =
                (reducedRelativeCohomologyFunctor R (k+1)).map (quotientPairMap (pair A)).op ∧
            (e A k).hom ≫ pullback R (k+1) (d A) ≫ q.hom =
              connecting h k (k+1) (by simp)

open P202Specs.ChainLES in
def contractiblePairConnecting : Prop :=
  ∀ (R : Type r) [CommRing R] (P : Pair.{u}) [ContractibleSpace P.space]
    (h : DegreewiseShortExact (reducedPairSequence R P)) (k : ℤ),
    IsIso (connecting h k (k+1) (by simp))

def connectingNatural : Prop :=
  ∀ (R : Type r) [CommRing R], ConnectsNaturally.{u,r} R

end Expected
end JointGeometry.SpaceCofibers.Specs
