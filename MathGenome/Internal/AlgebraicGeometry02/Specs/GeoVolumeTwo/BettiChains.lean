import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Products.TopologicalKunneth
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Products.RelativeCupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.CapProducts
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.Excision
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.SimplicialRelativeParametrizations

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex
open scoped TensorProduct DirectSum
open P202Specs P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.CohomologyPairs P202Specs.AlexanderWhitney P202Specs.RelativeCupProduct
namespace GeoVolumeTwo.Betti
universe w

abbrev H (P : Pair.{w}) (n : ℤ) := relativeHomology ℚ ℚ P n
abbrev HC (P : Pair.{w}) (n : ℕ) := HR ℚ P n
abbrev push {P Q : Pair.{w}} (f : P ⟶ Q) (n : ℤ) :=
  ((relativeHomologyFunctor ℚ ℚ n).map f).hom
abbrev pull {P Q : Pair.{w}} (f : P ⟶ Q) (n : ℕ) := relativePullback ℚ f n

def exactPairs : Prop :=
  ordinaryLESType.{0,0,w} ℚ ℚ ∧ CohomologyPairs.Expected.longExact.{0,0,w} ℚ ℚ

def excision : Prop := ∀ D : Excision.Data.{w},
  QuasiIso (relativeMap (ordinaryFunctor ℚ ℚ) D.inclusion) ∧
  ∀ n : ℤ, IsIso ((relativeCohomologyFunctor ℚ ℚ n).map D.inclusion.op)

def chainLaws : Prop :=
  CupProduct.CochainLaws.{0,w} ℚ ∧
  CapProducts.formula_type.{0,w} ∧ CapProducts.pairing_type.{0,w} ∧
  CapProducts.ordinaryBoundary_type.{0,w} ∧ CapProducts.ordinaryNaturality_type.{0,w} ∧
  CapProducts.zeroAbove_type.{0,w} ∧
  Nonempty (CapProducts.PairProducts.{0,w} ℚ) ∧
  Nonempty (CupProduct.NaturalCohomologyRing.{0,w} ℚ) ∧
  Nonempty (NaturalRelativeCupProduct.{0,w} ℚ)

def fieldKunneth : Prop :=
  ∃ (P : TopologicalKunneth.Models.{0,w} ℚ)
    (T : P103.Specs.Ch11.ExtTorDefinitions.TorMaps.{0,w,w} ℚ 1)
    (s : TopologicalKunneth.NaturalSequence ℚ P T),
    ∀ X Y n, Function.Bijective (s.α X Y n)

open P202.Cellular P202Specs.RelativeParametrizations.Simplicial

def Polyhedral (P : Pair.{w}) : Prop :=
  ∃ (m : ℕ) (K : AbstractSimplicialComplex (Fin m)) (A : Subcomplex K)
    (e : P.space ≃ₜ K.Realization), P.subspace = e ⁻¹' A.carrier K

def Compatible (D : TwoSubspaces.{w}) : Prop :=
  ∃ (m : ℕ) (K : AbstractSimplicialComplex (Fin m)) (A B : Subcomplex K)
    (e : D.space ≃ₜ K.Realization),
    D.left = e ⁻¹' A.carrier K ∧ D.right = e ⁻¹' B.carrier K

def box (P Q : Pair.{w}) : TwoSubspaces.{w} :=
  ⟨productSpace P.space Q.space, (firstProjection P.space Q.space) ⁻¹' P.subspace,
    (secondProjection P.space Q.space) ⁻¹' Q.subspace⟩

def Excisive (D : TwoSubspaces.{w}) : Prop :=
  QuasiIso (sumToUnion ℚ D) ∧ QuasiIso (unionComparison ℚ D)

def openComparison : Prop := ∀ D : TwoSubspaces.{w}, D.IsOpen → Excisive D
def finiteComparison : Prop :=
  (∀ D : TwoSubspaces.{w}, Compatible D → Excisive D) ∧
  ∀ P Q : Pair.{w}, Polyhedral P → Polyhedral Q → Excisive (box P Q)

def Represents (P : Pair.{w}) (n : ℕ) (c : Chains ℚ P.space n) (x : H P n) : Prop :=
  ∃ z : (ordinary ℚ ℚ P).cycles (n : ℤ),
    (projection (ordinaryFunctor ℚ ℚ) P).f (n : ℤ)
      ((ordinaryNonnegativeIso ℚ ℚ P.space n).inv c) = (ordinary ℚ ℚ P).iCycles _ z ∧
    (ordinary ℚ ℚ P).homologyπ _ z = x

/-- Mixed cap uses representatives modulo the sum of the two subcomplexes. -/
structure Mixed where
  cap : ∀ D : TwoSubspaces.{w}, Excisive D → ∀ (p : ℕ) (q : ℤ),
    HC D.leftPair p →ₗ[ℚ] H D.unionPair q →ₗ[ℚ] H D.rightPair (q-p)
  represents : ∀ D h (p : ℕ) (q : ℤ) (a : (relativeCochains ℚ ℚ D.leftPair).cycles (p : ℤ))
      (z : (sumQuotient ℚ D).cycles q) (c : (ordinaryComplex ℚ ℚ D.space).X q),
    (sumProjection ℚ D).f q c = (sumQuotient ℚ D).iCycles q z →
    ∃ v : (ordinary ℚ ℚ D.rightPair).cycles (q-p),
      (ordinary ℚ ℚ D.rightPair).iCycles _ v =
        (projection (ordinaryFunctor ℚ ℚ) D.rightPair).f (q-p)
          (CapProducts.cap ℚ D.space p q (relativeCocycleValue ℚ D.leftPair p a) c) ∧
      cap D h p q ((relativeCochains ℚ ℚ D.leftPair).homologyπ _ a)
        (homologyMap (sumToUnion ℚ D) q ((sumQuotient ℚ D).homologyπ _ z)) =
        (ordinary ℚ ℚ D.rightPair).homologyπ _ v
  natural : ∀ {D E} h k (f : TwoSubspaces.Map D E) (p : ℕ) (q : ℤ) a x,
    push f.rightMap (q-p) (cap D h p q (pull f.leftMap p a) x) =
      cap E k p q a (push f.unionMap q x)

def mixedProducts : Prop := Nonempty Mixed.{w}

def boxMap {P P' Q Q' : Pair.{w}} (f : P ⟶ P') (g : Q ⟶ Q') :
    (box P Q).unionPair ⟶ (box P' Q').unionPair :=
  ⟨productMap f.map g.map, fun _ h => h.elim
    (fun a => Or.inl (f.mapsTo a)) (fun b => Or.inr (g.mapsTo b))⟩

abbrev HDiag (P Q : Pair.{w}) (n : ℕ) :=
  ⨁ i : Diagonal n, H P i.val.1 ⊗[ℚ] H Q i.val.2
abbrev CDiag (P Q : Pair.{w}) (n : ℕ) :=
  ⨁ i : Diagonal n, HC P i.val.1 ⊗[ℚ] HC Q i.val.2

structure Cross where
  hom : ∀ (P Q : Pair.{w}) (n : ℕ), HDiag P Q n →ₗ[ℚ] H (box P Q).unionPair n
  bijective : ∀ P Q, Excisive (box P Q) → ∀ n, Function.Bijective (hom P Q n)
  shuffle : ∀ P Q (p q : ℕ) c d x y, Represents P p c x → Represents Q q d y →
    Represents (box P Q).unionPair (p+q)
      (ShuffleModel.shuffleComponent ℚ P.space Q.space p q (c ⊗ₜ[ℚ] d))
      (hom P Q (p+q) (DirectSum.lof ℚ _ _ (⟨(p,q),rfl⟩ : Diagonal (p+q)) (x ⊗ₜ[ℚ] y)))
  natural : ∀ {P P' Q Q'} (f : P ⟶ P') (g : Q ⟶ Q') (n : ℕ) x,
    push (boxMap f g) n (hom P Q n x) =
      hom P' Q' n (DirectSum.lmap (fun i : Diagonal n =>
        TensorProduct.map (push f i.val.1) (push g i.val.2)) x)

def first (P Q : Pair.{w}) : (box P Q).leftPair ⟶ P :=
  ⟨firstProjection P.space Q.space, fun _ h => h⟩
def second (P Q : Pair.{w}) : (box P Q).rightPair ⟶ Q :=
  ⟨secondProjection P.space Q.space, fun _ h => h⟩

structure RelativeCup where
  cup : ∀ D : TwoSubspaces.{w}, Excisive D → ∀ p q : ℕ,
    HC D.leftPair p →ₗ[ℚ] HC D.rightPair q →ₗ[ℚ] HC D.unionPair (p+q)
  represents : ∀ D h (p q : ℕ)
      (a : (relativeCochains ℚ ℚ D.leftPair).cycles (p : ℤ))
      (b : (relativeCochains ℚ ℚ D.rightPair).cycles (q : ℤ)),
    ∃ c : (sumCochains ℚ D).cycles ((p+q : ℕ) : ℤ),
      sumCocycleValue ℚ D (p+q) c = CupProduct.cup ℚ D.space p q
        (relativeCocycleValue ℚ D.leftPair p a) (relativeCocycleValue ℚ D.rightPair q b) ∧
      homologyMap (unionComparison ℚ D) ((p+q : ℕ) : ℤ)
        (cup D h p q ((relativeCochains ℚ ℚ D.leftPair).homologyπ _ a)
          ((relativeCochains ℚ ℚ D.rightPair).homologyπ _ b)) =
        (sumCochains ℚ D).homologyπ _ c
  natural : ∀ {D E} h k (f : TwoSubspaces.Map D E) p q a b,
    pull f.unionMap (p+q) (cup E k p q a b) =
      cup D h p q (pull f.leftMap p a) (pull f.rightMap q b)

def relativeProducts : Prop := Nonempty RelativeCup.{w}

def relativeKunneth : Prop := Nonempty Cross.{w} ∧
  ∀ (C : RelativeCup.{w}) (P Q : Pair.{w}), Polyhedral P → Polyhedral Q →
    ∀ (h : Excisive (box P Q)) (n : ℕ),
    ∃ e : CDiag P Q n ≃ₗ[ℚ] HC (box P Q).unionPair n,
      ∀ (p q : ℕ) (hpq : p+q=n) (a : HC P p) (b : HC Q q),
        e (DirectSum.lof ℚ _ _ (⟨(p,q),hpq⟩ : Diagonal n) (a ⊗ₜ[ℚ] b)) =
          (hpq ▸ C.cup (box P Q) h p q (pull (first P Q) p a) (pull (second P Q) q b) :
            HC (box P Q).unionPair n)

def cross (C : Cross.{w}) (P Q : Pair.{w}) (p q : ℕ) (x : H P p) (y : H Q q) :=
  C.hom P Q (p+q) (DirectSum.lof ℚ _ _ (⟨(p,q),rfl⟩ : Diagonal (p+q)) (x ⊗ₜ[ℚ] y))

def act (A : CapProducts.PairProducts.{0,w} ℚ) (P : Pair.{w}) (p k : ℕ)
    (a : CupProduct.H ℚ P.space p) (x : H P (p+k : ℕ)) : H P k :=
  (show ((p+k : ℕ) : ℤ) - p = k by omega) ▸ A.absolute P p (p+k : ℕ) (a ⊗ₜ[ℚ] x)

def capCup : Prop := ∀ (A : CapProducts.PairProducts.{0,w} ℚ)
    (R : CupProduct.NaturalCohomologyRing.{0,w} ℚ) (P : Pair.{w}) (p q : ℕ) (n : ℤ)
    (a : CupProduct.H ℚ P.space p) (b : CupProduct.H ℚ P.space q) (x : H P n),
  HEq (A.absolute P (p+q) n ((R.ring P.space).product p q a b ⊗ₜ[ℚ] x))
    (A.absolute P q (n-p) (b ⊗ₜ[ℚ] A.absolute P p n (a ⊗ₜ[ℚ] x)))

def capCross : Prop := ∀ (A : CapProducts.PairProducts.{0,w} ℚ)
    (R : CupProduct.NaturalCohomologyRing.{0,w} ℚ) (C : Cross.{w})
    (P Q : Pair.{w}) (p q k l : ℕ) (a : CupProduct.H ℚ P.space p)
    (b : CupProduct.H ℚ Q.space q) (x : H P (p+k : ℕ)) (y : H Q (q+l : ℕ)),
  HEq (A.absolute (box P Q).unionPair (p+q) ((p+k+(q+l) : ℕ) : ℤ)
    ((R.ring (productSpace P.space Q.space)).product p q
      (CupProduct.hPullback ℚ (firstProjection P.space Q.space) p a)
      (CupProduct.hPullback ℚ (secondProjection P.space Q.space) q b) ⊗ₜ[ℚ]
        cross C P Q (p+k) (q+l) x y))
    (((-1 : ℚ)^(q*k)) • cross C P Q k l (act A P p k a x) (act A Q q l b y))

end GeoVolumeTwo.Betti
