import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.LocalSingularComplexes
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.OrientationSignSystem
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.SingularSimplexLifts

/-! The two integral sheet sequences on absolute and relative singular complexes. -/

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Top03Specs.OrientationSheetExactSequences

universe u

open P202Specs.LocalOrientation (Manifold IntegralCover IntegralFiber)
open P202Specs.SingularChains (Simplex ordinaryComplex ordinaryFunctor ordinaryNonnegativeIso)
open P202Specs.RelativeSingularChains (Pair PairMap)
open P202Specs.ChainLES (DegreewiseShortExact)

open P202Specs

abbrev Chains := ChainComplex (ModuleCat.{u} ℤ) ℤ
abbrev Cochains := CochainComplex (ModuleCat.{u} ℤ) ℤ

/-- The signed injection, projection, transfer, and signed quotient. -/
structure SheetMaps (O E B : Chains.{u}) where
  i : O ⟶ E
  p : E ⟶ B
  t : B ⟶ E
  s : E ⟶ O
  ip : i ≫ p = 0
  ts : t ≫ s = 0

namespace SheetMaps

variable {O E B O' E' B' : Chains.{u}}

def first (D : SheetMaps O E B) : ShortComplex Chains := ShortComplex.mk D.i D.p D.ip
def second (D : SheetMaps O E B) : ShortComplex Chains := ShortComplex.mk D.t D.s D.ts

def Split (D : SheetMaps O E B) : Prop :=
  ∀ q : ℤ, Nonempty ((D.first.map (HomologicalComplex.eval _ _ q)).Splitting) ∧
    Nonempty ((D.second.map (HomologicalComplex.eval _ _ q)).Splitting)

def Commutes (D : SheetMaps O E B) (D' : SheetMaps O' E' B')
    (o : O ⟶ O') (e : E ⟶ E') (b : B ⟶ B') : Prop :=
  D.i ≫ e = o ≫ D'.i ∧ D.p ≫ b = e ≫ D'.p ∧
  D.t ≫ e = b ≫ D'.t ∧ D.s ≫ o = e ≫ D'.s

end SheetMaps

abbrev orientation {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M) :
    LocalSystem.{u,u} (TopCat.of M) :=
  OrientationSignSystem.system A

abbrev coverSpace {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M) :=
  TopCat.of (IntegralCover A)

abbrev basePair {M : Type u} [TopologicalSpace M] (S : Set M) : Pair.{u} :=
  ⟨TopCat.of M, S⟩

abbrev coverPair {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M) (S : Set M) :
    Pair.{u} :=
  ⟨coverSpace A, OrientationSignSystem.projection A ⁻¹' S⟩

abbrev ordinaryBasis {X : TopCat.{u}} {q : ℕ} (σ : Simplex X q) :
    (ordinaryComplex ℤ ℤ X).X (q : ℤ) :=
  (ordinaryNonnegativeIso ℤ ℤ X q).inv (Finsupp.single σ 1)

abbrev twistedBasis {X : TopCat.{u}} (L : LocalSystem.{u,u} X) {q : ℕ}
    (σ : Simplex X q) (v : LocalSingular.Fiber L σ) : (LocalSingular.chains L).X (q : ℤ) :=
  (LocalSingular.chainDegree L q).inv (LocalSingular.generator L σ v)

def IsSignedLift {n q : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M)
    (σ : Simplex (TopCat.of M) q) (g : IntegralFiber A (LocalSingular.vertex σ 0))
    (τ : Simplex (coverSpace A) q) : Prop :=
  Top03.SingularSimplexLifts.IsLift (OrientationSignSystem.projection A) σ τ ∧ Top03.SingularSimplexLifts.vertex τ 0 = ⟨LocalSingular.vertex σ 0, g⟩

/-- Absolute arrows and their values in the actual singular chain coordinates. -/
structure AbsoluteData {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M) where
  fiberId : ∀ x, LocalSystem.fiber (orientation A) x = OrientationSignSystem.fiber n x
  projectionContinuous : Continuous (OrientationSignSystem.projection A)
  maps : SheetMaps (LocalSingular.chains (orientation A)) (ordinaryComplex ℤ ℤ (coverSpace A))
    (ordinaryComplex ℤ ℤ (TopCat.of M))
  projection_eq : maps.p = (ordinaryFunctor ℤ ℤ).map
    (TopCat.ofHom ⟨OrientationSignSystem.projection A, projectionContinuous⟩)
  existsSignedLift : ∀ (q : ℕ) (σ : Simplex (TopCat.of M) q)
    (g : IntegralFiber A (LocalSingular.vertex σ 0)), ∃! τ, IsSignedLift A σ g τ
  simplexFormula : ∀ (q : ℕ) (σ : Simplex (TopCat.of M) q)
    (g : IntegralFiber A (LocalSingular.vertex σ 0)) (τpos τneg : Simplex (coverSpace A) q),
    IsSignedLift A σ g τpos → IsSignedLift A σ (OrientationSignSystem.negGenerator g) τneg →
    let c := twistedBasis (orientation A) σ ((OrientationSignSystem.fiberIso A _ (fiberId _)).symm g.val)
    maps.i.f (q : ℤ) c = ordinaryBasis τpos - ordinaryBasis τneg ∧
    maps.p.f (q : ℤ) (ordinaryBasis τpos) = ordinaryBasis σ ∧
    maps.p.f (q : ℤ) (ordinaryBasis τneg) = ordinaryBasis σ ∧
    maps.t.f (q : ℤ) (ordinaryBasis σ) = ordinaryBasis τpos + ordinaryBasis τneg ∧
    maps.s.f (q : ℤ) (ordinaryBasis τpos) = c ∧
    maps.s.f (q : ℤ) (ordinaryBasis τneg) = -c
  split : maps.Split

/-- Relative arrows on the actual cokernels, fixed by the absolute arrows. -/
structure RelativeData {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}
    (D : AbsoluteData A) (S : Set M) where
  maps : SheetMaps (LocalSingular.relativeChains (basePair S) (orientation A))
    (RelativeSingularChains.ordinary ℤ ℤ (coverPair A S)) (RelativeSingularChains.ordinary ℤ ℤ (basePair S))
  quotient : D.maps.Commutes maps (LocalSingular.chainProjection (basePair S) (orientation A))
    (RelativeSingularChains.projection (ordinaryFunctor ℤ ℤ) (coverPair A S))
    (RelativeSingularChains.projection (ordinaryFunctor ℤ ℤ) (basePair S))
  split : maps.Split

abbrev dualFunctor : (Chains.{u})ᵒᵖ ⥤ Cochains.{u} := CohomologyPairs.dualComplexFunctor.{0,0,u,0} ℤ ℤ (ComplexShape.down ℤ)
abbrev dual (K : Chains.{u}) : Cochains.{u} := dualFunctor.obj (op K)
abbrev dualMap {K L : Chains.{u}} (f : K ⟶ L) : dual L ⟶ dual K := dualFunctor.map f.op

section DualMaps

variable {O E B : Chains.{u}} {F : Cochains.{u}}

abbrev pStar (D : SheetMaps O E B) : dual B ⟶ dual E := dualMap D.p
abbrev iStar (D : SheetMaps O E B) (J : F ≅ dual O) : dual E ⟶ F :=
  dualMap D.i ≫ J.inv
abbrev sStar (D : SheetMaps O E B) (J : F ≅ dual O) : F ⟶ dual E :=
  J.hom ≫ dualMap D.s
abbrev tStar (D : SheetMaps O E B) : dual E ⟶ dual B := dualMap D.t

def dualFirst (D : SheetMaps O E B) (J : F ≅ dual O) : ShortComplex Cochains :=
  ShortComplex.mk (pStar D) (iStar D J) (by
    change dualMap D.p ≫ dualMap D.i ≫ J.inv = 0
    rw [← Category.assoc, ← Functor.map_comp, ← op_comp, D.ip, op_zero, Functor.map_zero,
      zero_comp])

def dualSecond (D : SheetMaps O E B) (J : F ≅ dual O) : ShortComplex Cochains :=
  ShortComplex.mk (sStar D J) (tStar D) (by
    change (J.hom ≫ dualMap D.s) ≫ dualMap D.t = 0
    rw [Category.assoc, ← Functor.map_comp, ← op_comp, D.ts, op_zero, Functor.map_zero,
      comp_zero])

end DualMaps

/-- The absolute orientation cochain to dual-chain isomorphism uses the pairing
on every simplex. Its being a cochain map includes reverse transport. -/
structure AbsoluteDuality {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}
    (D : AbsoluteData A) where
  pairingIso : LocalSingular.cochains (orientation A) ≅ dual (LocalSingular.chains (orientation A))
  evaluate : ∀ (q : ℕ) (σ : Simplex (TopCat.of M) q)
    (a : (LocalSingular.cochains (orientation A)).X (q : ℤ)) (v : LocalSingular.Fiber (orientation A) σ),
    (show (LocalSingular.chains (orientation A)).X (q : ℤ) →ₗ[ℤ] ℤ from
      pairingIso.hom.f (q : ℤ) a)
      (twistedBasis (orientation A) σ v) =
      let e := OrientationSignSystem.fiberIso A (LocalSingular.vertex σ 0) (D.fiberId _)
      OrientationSignSystem.pairing n (LocalSingular.vertex σ 0)
        (e ((LocalSingular.cochainDegree (orientation A) q).hom a σ) ⊗ₜ[ℤ] e v)
  firstExact : DegreewiseShortExact (dualFirst D.maps pairingIso)
  secondExact : DegreewiseShortExact (dualSecond D.maps pairingIso)

/-- The relative pairing is the restriction of the absolute pairing to the
cochains vanishing on subspace simplices and descends to the chain quotient. -/
structure RelativeDuality {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}
    {D : AbsoluteData A} (J : AbsoluteDuality D) {S : Set M} (R : RelativeData D S) where
  pairingIso : LocalSingular.relativeCochains (basePair S) (orientation A) ≅
    dual (LocalSingular.relativeChains (basePair S) (orientation A))
  restriction : LocalSingular.cochainInclusion (basePair S) (orientation A) ≫ J.pairingIso.hom =
    pairingIso.hom ≫ dualMap (LocalSingular.chainProjection (basePair S) (orientation A))
  firstExact : DegreewiseShortExact (dualFirst R.maps pairingIso)
  secondExact : DegreewiseShortExact (dualSecond R.maps pairingIso)

/-- A continuous map of orientation covers over a continuous base map which
preserves the involutions. There is no condition of local invertibility. -/
structure CoverMap {n n' : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (A : Manifold n M) (A' : Manifold n' N) where
  base : TopCat.of M ⟶ TopCat.of N
  cover : coverSpace A ⟶ coverSpace A'
  over : ∀ z, OrientationSignSystem.projection A' (cover z) = base (OrientationSignSystem.projection A z)
  swap : ∀ z, cover (OrientationSignSystem.sheetSwap A z) = OrientationSignSystem.sheetSwap A' (cover z)

namespace CoverMap

variable {n n' : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {A : Manifold n M} {A' : Manifold n' N}

def baseMap (f : CoverMap A A') {S : Set M} {S' : Set N} (h : Set.MapsTo f.base S S') :
    basePair S ⟶ basePair S' :=
  ⟨f.base, h⟩

def coverMap (f : CoverMap A A') {S : Set M} {S' : Set N} (h : Set.MapsTo f.base S S') :
    coverPair A S ⟶ coverPair A' S' :=
  ⟨f.cover, fun z hz ↦ show OrientationSignSystem.projection A' (f.cover z) ∈ S' from (f.over z).symm ▸ h hz⟩

/-- The coefficient map is the linear extension of the map of signed lifts. -/
def Induces (f : CoverMap A A') (D : AbsoluteData A) (D' : AbsoluteData A')
    (η : orientation A ⟶ LocalSingular.pullback f.base (orientation A')) : Prop :=
  ∀ (x : M) (g : IntegralFiber A x) (g' : IntegralFiber A' (f.base x)),
    f.cover ⟨x, g⟩ = ⟨f.base x, g'⟩ →
    OrientationSignSystem.fiberIso A' (f.base x) (D'.fiberId _) (LocalSystem.homApp η x
      ((OrientationSignSystem.fiberIso A x (D.fiberId x)).symm g.val)) = g'.val

abbrev twistedMap (f : CoverMap A A')
    (η : orientation A ⟶ LocalSingular.pullback f.base (orientation A')) :
    LocalSingular.chains (orientation A) ⟶ LocalSingular.chains (orientation A') :=
  LocalSingular.chainsCoeff η ≫ LocalSingular.chainsPostcompose f.base (orientation A')

end CoverMap

namespace Expected

def absolute : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    (A : Manifold n M), Nonempty (AbsoluteData A)

def relative : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}
    (D : AbsoluteData A) (S : Set M), Nonempty (RelativeData D S)

def absoluteDuality : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}
    (D : AbsoluteData A), Nonempty (AbsoluteDuality D)

def relativeDuality : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}
    {D : AbsoluteData A} (J : AbsoluteDuality D) {S : Set M} (R : RelativeData D S),
      Nonempty (RelativeDuality J R)

/-- This includes the quotient maps for nested subspaces by taking the two
continuous maps to be identities. -/
def naturality : Prop :=
  ∀ {n n' : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {A : Manifold n M} {A' : Manifold n' N}
    (D : AbsoluteData A) (D' : AbsoluteData A') (f : CoverMap A A'),
    ∃ η : orientation A ⟶ LocalSingular.pullback f.base (orientation A'),
      f.Induces D D' η ∧
      D.maps.Commutes D'.maps (f.twistedMap η)
        ((ordinaryFunctor ℤ ℤ).map f.cover) ((ordinaryFunctor ℤ ℤ).map f.base) ∧
      ∀ {S : Set M} {S' : Set N} (h : Set.MapsTo f.base S S')
        (R : RelativeData D S) (R' : RelativeData D' S'),
        ∃ r : LocalSingular.relativeChains (basePair S) (orientation A) ⟶
            LocalSingular.relativeChains (basePair S') (orientation A'),
          LocalSingular.chainProjection (basePair S) (orientation A) ≫ r =
            f.twistedMap η ≫ LocalSingular.chainProjection (basePair S') (orientation A') ∧
          R.maps.Commutes R'.maps r (RelativeSingularChains.relativeMap (ordinaryFunctor ℤ ℤ) (f.coverMap h))
            (RelativeSingularChains.relativeMap (ordinaryFunctor ℤ ℤ) (f.baseMap h))

end Expected
end Top03Specs.OrientationSheetExactSequences
