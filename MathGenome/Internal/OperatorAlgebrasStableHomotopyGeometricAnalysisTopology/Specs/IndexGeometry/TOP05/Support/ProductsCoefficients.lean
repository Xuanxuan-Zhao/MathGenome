import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Products
import Mathlib.Algebra.Module.TransferInstance

noncomputable section
open CategoryTheory HomologicalComplex Opposite
open scoped TensorProduct
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.RelativeCupProduct (TwoSubspaces)
open Top03Specs.HomologyCrossProduct
open Top03.Products.Expected (productSubspaces)
universe u w v
namespace IndexGeometry.TOP05.ScalarSpec
open ProductSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R : Type u) [CommRing R]

def times : R →ₗ[ℤ] R →ₗ[ℤ] R :=
  LinearMap.mul ℤ R

/-- Transported module structures are local to a comparison. -/
def tensor {A : Type v} {B : Type w} [AddCommGroup A] [AddCommGroup B]
    {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : A ≃+ M) (f : B ≃+ N) :
    letI := e.module R
    letI := f.module R
    (A ⊗[R] B) ≃ₗ[R] (M ⊗[R] N) :=
  letI := e.module R
  letI := f.module R
  TensorProduct.congr (e.linearEquiv R) (f.linearEquiv R)

def tensorLaw : Prop :=
  ∀ {A : Type v} {B : Type w} [AddCommGroup A] [AddCommGroup B]
    {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : A ≃+ M) (f : B ≃+ N) (x : A) (y : B),
    letI := e.module R
    letI := f.module R
    tensor R e f (x ⊗ₜ[R] y) = e x ⊗ₜ[R] f y

abbrev Native := ChainComplex (ModuleCat.{max u w} R) ℤ
abbrev dual (L : Native.{u,w} R) := P202Specs.UniversalCoefficients.dualChain R R L

structure Model (K : OrdinarySpec.Ch.{w}) (L : Native.{u,w} R) where
  chain (i : ℤ) : (Chains.tensorChains K R).X i ≃+ L.X i
  cochain (i : ℤ) : (Chains.homCochains K R).X i ≃+ (dual R L).X i
  hom (i : ℤ) : (Chains.tensorChains K R).homology i ≃+ L.homology i
  coh (i : ℤ) : (Chains.homCochains K R).homology i ≃+ (dual R L).homology i
  boundary (i j : ℤ) (x) :
    chain j ((Chains.tensorChains K R).d i j x) = L.d i j (chain i x)
  coboundary (i j : ℤ) (a) :
    cochain j ((Chains.homCochains K R).d i j a) = (dual R L).d i j (cochain i a)
  pure (i : ℤ) (a) (x : K.X i) (r : R) :
    (show L.X i →ₗ[R] R from cochain i a) (chain i (x ⊗ₜ[ℤ] r)) =
      (show K.X i →ₗ[ℤ] R from a) x * r
  cycles (i : ℤ) (x : (Chains.tensorChains K R).cycles i) :
    ∃ y : L.cycles i, L.iCycles i y = chain i ((Chains.tensorChains K R).iCycles i x) ∧
      hom i ((Chains.tensorChains K R).homologyπ i x) = L.homologyπ i y
  cocycles (i : ℤ) (a : (Chains.homCochains K R).cycles i) :
    ∃ b : (dual R L).cycles i,
      (dual R L).iCycles i b = cochain i ((Chains.homCochains K R).iCycles i a) ∧
      coh i ((Chains.homCochains K R).homologyπ i a) = (dual R L).homologyπ i b
  evaluation (i : ℤ) (a : (Chains.homCochains K R).cycles i)
      (x : (Chains.tensorChains K R).cycles i) :
    P202Specs.UniversalCoefficients.evaluation R R L i
      (coh i ((Chains.homCochains K R).homologyπ i a))
      (hom i ((Chains.tensorChains K R).homologyπ i x)) =
    (TensorProduct.lift ((times R).comp
      (show K.X i →ₗ[ℤ] R from (Chains.homCochains K R).iCycles i a)))
      ((Chains.tensorChains K R).iCycles i x)

def push {K K' : OrdinarySpec.Ch.{w}} (f : K ⟶ K') :
    Chains.tensorChains K R ⟶ Chains.tensorChains K' R where
  f i := ModuleCat.ofHom ((f.f i).hom.rTensor R)
  comm' i j _ := by
    apply ModuleCat.hom_ext
    have he : ((f.f j).hom.rTensor R).comp ((K.d i j).hom.rTensor R) =
      ((K'.d i j).hom.rTensor R).comp ((f.f i).hom.rTensor R) := by
      rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, ← ModuleCat.hom_comp,
        ← ModuleCat.hom_comp, f.comm]
    apply LinearMap.ext
    intro x
    exact (DFunLike.congr_fun he x).symm

def Natural {K K' : OrdinarySpec.Ch.{w}} {L L' : Native.{u,w} R}
    (e : Model R K L) (e' : Model R K' L') (f : K ⟶ K') (g : L ⟶ L') : Prop :=
  ∀ i : ℤ,
    (∀ x, e'.chain i ((push R f).f i x) = g.f i (e.chain i x)) ∧
    (∀ x, e'.hom i (homologyMap (push R f) i x) =
      homologyMap g i (e.hom i x)) ∧
    (∀ a, e.coh i (homologyMap ((OrdinarySpec.contra R).map f.op) i a) =
      homologyMap ((P202Specs.CohomologyPairs.dualComplexFunctor R R
        (ComplexShape.down ℤ)).map g.op) i (e'.coh i a))

/-- Reduced groups use the pair consisting of the space and its basepoint,
exactly as in TOP05.Chains. -/
structure Comparison where
  abs (X : TopCat.{w}) : Model R (ordinaryComplex ℤ ℤ X) (ordinaryComplex R R X)
  rel (P : Pair.{w}) : Model R (Chains.integralChains P) (ordinary R R P)
  generator (X : TopCat.{w}) (n : ℕ) (s : Simplex X n) (r : R) :
    (abs X).chain n ((ordinaryNonnegativeIso ℤ ℤ X n).inv
      (Finsupp.single s 1) ⊗ₜ[ℤ] r) =
      (ordinaryNonnegativeIso R R X n).inv (Finsupp.single s r)
  space {X Y : TopCat.{w}} (f : X ⟶ Y) :
    Natural R (abs X) (abs Y) (OrdinarySpec.sing.map f) ((ordinaryFunctor R R).map f)
  pair {P Q : Pair.{w}} (f : P ⟶ Q) :
    Natural R (rel P) (rel Q) (relativeMap OrdinarySpec.sing f)
      (relativeMap (ordinaryFunctor R R) f)
  quotient (P : Pair.{w}) :
    Natural R (abs P.space) (rel P) (projection OrdinarySpec.sing P)
      (projection (ordinaryFunctor R R) P)

abbrev Comparison.red (e : Comparison.{u,w} R) (X : JointGeometry.Spectra.Specs.BasedSpace.{w}) :
    Model R (OrdinarySpec.red X) (ordinary R R ⟨X.space,{X.point}⟩) :=
  e.rel ⟨X.space,{X.point}⟩

open P202Specs.RelativeCupProduct (forget)
open JointGeometry.Homology.Specs (relativeCup cohomologyCross homologyCross)

def Cups (e : Comparison.{u,w} R) : Prop :=
  ∀ (P : TwoSubspaces.{w}) (h : P.IsOpen) (p q : ℕ) (μ : CupOp P R R R p q),
    RepresentsCup P (times R) p q μ → ∀ x y,
    let a := (e.rel P.leftPair).coh p x
    let b := (e.rel P.rightPair).coh q y
    let c := (e.rel P.unionPair).coh ((p+q : ℕ) : ℤ) (μ x y)
    c = relativeCup R P h p q (a ⊗ₜ[R] b) ∧
    forget R P.unionPair (p+q) c = JointGeometry.Homology.Specs.cup R P.space p q
      (forget R P.leftPair p a) (forget R P.rightPair q b)

def Crosses (e : Comparison.{u,w} R) : Prop :=
  ∀ (P Q : Pair.{w}) (h : IsOpen P.subspace) (k : IsOpen Q.subspace)
    (p q : ℕ) (μ : CrossOp P Q R R R p q),
    RepresentsCross P Q (times R) p q μ → ∀ x y,
    let a := (e.rel P).coh p x
    let b := (e.rel Q).coh q y
    let c := (e.rel (unionPair P Q)).coh ((p+q : ℕ) : ℤ) (μ x y)
    c = Top03Specs.CohomologyCrossProduct.product R P Q h k p q (a ⊗ₜ[R] b) ∧
    forget R (unionPair P Q) (p+q) c = cohomologyCross R P.space Q.space p q
      (forget R P p a) (forget R Q q b)

def Shuffles (e : Comparison.{u,w} R) : Prop :=
  ∀ (P Q : Pair.{w}) (p q : ℕ) (μ : HomologyOp P Q R R R p q),
    RepresentsShuffle P Q (times R) p q μ →
    (∀ x y, (e.rel (boxPair P Q)).hom ((p+q : ℕ) : ℤ) (μ x y) =
      homologyCrossProduct R P Q p q ((e.rel P).hom p x ⊗ₜ[R] (e.rel Q).hom q y)) ∧
    ∀ x y, (e.rel (boxPair P Q)).hom ((p+q : ℕ) : ℤ)
      (μ (((e.rel P).hom p).symm <| absoluteToRelative R P p x)
        (((e.rel Q).hom q).symm <| absoluteToRelative R Q q y)) =
      absoluteToRelative R (unionPair P Q) (p+q)
        (homologyCross R P.space Q.space p q (x ⊗ₜ[R] y))

def scalarComparison : Prop :=
  ProductSpec.comparison.{u,w} → ∀ (S : Type u) [CommRing S],
    ∃ e : Comparison.{u,w} S, Cups S e ∧ Crosses S e ∧ Shuffles S e

def tensorCompatibility : Prop := ∀ (S : Type u) [CommRing S], tensorLaw.{u,w,v} S

end IndexGeometry.TOP05.ScalarSpec
