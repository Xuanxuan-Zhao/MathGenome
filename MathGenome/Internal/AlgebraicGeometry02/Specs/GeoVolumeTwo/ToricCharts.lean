import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TOR01
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GroupData
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section
open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory Opposite
open MonObj GrpObj ModObj MonoidalCategory
open scoped CategoryTheory.Obj TensorProduct
universe u
namespace GeoVolumeTwo.Toric

variable (k : Type u) [Field k] {N : Type u} [AddCommGroup N]
  {σ τ : Set (RealSpace N)}

abbrev chartRing (σ : Set (RealSpace N)) := MonoidRing k (chartMonoid σ)
abbrev chartSpec (σ : Set (RealSpace N)) := Spec (CommRingCat.of (chartRing k σ))
abbrev torus (N : Type u) [AddCommGroup N] : SchemeOverRing k :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (Laurent k (Character N)))))
abbrev chartOver (σ : Set (RealSpace N)) : SchemeOverRing k :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (chartRing k σ))))

def restrictRing (h : τ ⊆ σ) : chartRing k σ →ₐ[k] chartRing k τ :=
  AddMonoidAlgebra.mapDomainAlgHom k k (AddSubmonoid.inclusion
    (show chartMonoid σ ≤ chartMonoid τ from fun _ hm x hx => hm x (h hx)))

def faceMap (h : τ ⊆ σ) : chartSpec k τ ⟶ chartSpec k σ :=
  Spec.map (CommRingCat.ofHom (restrictRing k h).toRingHom)

def overlapMap (σ τ : Set (RealSpace N)) :
    chartRing k σ ⊗[k] chartRing k τ →ₐ[k] chartRing k (σ ∩ τ) :=
  Algebra.TensorProduct.lift (restrictRing k Set.inter_subset_left)
    (restrictRing k Set.inter_subset_right) (fun _ _ => Commute.all _ _)

structure Atlas (Δ : Set (Set (RealSpace N))) where
  fan : IsFan Δ
  X : SchemeOverRing k
  j : ∀ σ ∈ Δ, chartSpec k σ ⟶ X.left
  over : ∀ σ h, j σ h ≫ X.hom = (chartOver k σ).hom
  immersion : ∀ σ h, IsOpenImmersion (j σ h)
  covers : ∀ x : X.left, ∃ σ, ∃ h : σ ∈ Δ, x ∈ Set.range (j σ h)
  restrict : ∀ σ h τ ht (e : τ ⊆ σ), faceMap k e ≫ j σ h = j τ ht
  overlap : ∀ σ h τ ht, Set.range (j σ h) ∩ Set.range (j τ ht) =
    Set.range (j (σ ∩ τ) (fan.2.1.2.2.1 σ h _ (fan.2.1.2.2.2 σ h τ ht).1))

variable {k} {Δ : Set (Set (RealSpace N))}

def readChar {A : CommRingCat.{u}} {Z : Scheme.{u}} (p : Z ⟶ Spec A) (a : A) :
    Γ(Z, ⊤) := ((ΓSpec.adjunction.homEquiv Z (op A)).symm p).unop.hom a

structure Model (k : Type u) [Field k] (Δ : Set (Set (RealSpace N))) extends Atlas k Δ where
  separated : IsSeparated X.hom
  integral : AlgebraicGeometry.IsIntegral X.left
  normal : ∀ x : X.left, IsIntegrallyClosed (X.left.presheaf.stalk x)
  finiteType : LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom
  embedding : torus k N ⟶ X
  openT : IsOpenImmersion embedding.left
  dense : DenseRange embedding.left
  onChart : ∀ σ h, Spec.map (CommRingCat.ofHom (inclusion k (chartMonoid σ)).toRingHom) ≫
    j σ h = embedding.left
  group : GrpObj (torus k N)
  action : letI := group; ModObj (torus k N) X
  translation : letI := group; letI := action
    ∀ (Z : SchemeOverRing k) (g t : Z ⟶ torus k N),
      lift g (t ≫ embedding) ≫ leftMap (torus k N) X = (g * t) ≫ embedding
  coaction : letI := group; letI := action
    ∀ σ h (Z : SchemeOverRing k) (g : Z ⟶ torus k N) (x : Z ⟶ chartOver k σ),
    ∃ y : Z ⟶ chartOver k σ,
      y.left ≫ j σ h = (lift g (x ≫ Over.homMk (j σ h) (over σ h)) ≫
        leftMap (torus k N) X).left ∧
      ∀ m : chartMonoid σ, readChar y.left (AddMonoidAlgebra.single m (1:k)) =
        readChar g.left (chi k m.val) * readChar x.left (AddMonoidAlgebra.single m (1:k))
  split : letI := group
    ∀ {n : ℕ} (b : Module.Basis (Fin n) ℤ (Character N)),
    ∃ π : Fin n → (torus k N ⟶ gm (Spec (CommRingCat.of k))),
      ∀ (Z : SchemeOverRing k),
      Function.Bijective (fun g : Z ⟶ torus k N => fun i => g ≫ π i) ∧
      (∀ g i, (gmEquiv Z (g ≫ π i)).val = readChar g.left (chi k (b i))) ∧
      ∀ (g t : Z ⟶ torus k N) i, (g * t) ≫ π i = (g ≫ π i) * (t ≫ π i)

variable {l : Type u} [Field l] {P : Type u} [AddCommGroup P]
  {Θ : Set (Set (RealSpace P))}

/-- Simultaneous extension of coefficients and change of fan. -/
def Induced (A : Model k Δ) (B : Model l Θ) (a : l →+* k) (f : N →ₗ[ℤ] P)
    (p : A.X.left ⟶ B.X.left) : Prop :=
  Compatible f Δ Θ ∧ p ≫ B.X.hom = A.X.hom ≫ Spec.map (CommRingCat.ofHom a) ∧
  (∀ σ h τ ht, Set.MapsTo (realMap f) σ τ →
    ∃ r : chartRing l τ →+* chartRing k σ,
      (∀ (m : chartMonoid τ) (c : l), ∃ hm : m.val.comp f ∈ chartMonoid σ,
        r (AddMonoidAlgebra.single m c) = AddMonoidAlgebra.single ⟨m.val.comp f,hm⟩ (a c)) ∧
      A.j σ h ≫ p = Spec.map (CommRingCat.ofHom r) ≫ B.j τ ht) ∧
  letI := A.group
  letI := B.group
  letI := A.action
  letI := B.action
  let t := Spec.map (CommRingCat.ofHom ((AddMonoidAlgebra.mapDomainRingHom k
    (Module.Dual.transpose f).toAddMonoidHom).comp (AddMonoidAlgebra.mapRingHom (Character P) a)))
  A.embedding.left ≫ p = t ≫ B.embedding.left ∧
  ∀ (Z : SchemeOverRing k) (W : SchemeOverRing l) (e : Z.left ⟶ W.left)
    (g : Z ⟶ torus k N) (g' : W ⟶ torus l P), g.left ≫ t = e ≫ g'.left →
    (∀ (x : Z ⟶ A.X) (y : W ⟶ B.X), x.left ≫ p = e ≫ y.left →
      (lift g x ≫ leftMap _ A.X).left ≫ p = e ≫ (lift g' y ≫ leftMap _ B.X).left) ∧
    ∀ (s : Z ⟶ torus k N) (s' : W ⟶ torus l P), s.left ≫ t = e ≫ s'.left →
      (g * s).left ≫ t = e ≫ (g' * s').left

end GeoVolumeTwo.Toric

namespace GeoVolumeTwo.ToricChartsSpec
open Toric
variable {k l r : Type u} [Field k] [Field l] [Field r]
  {N P Q : Type u} [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
  {Δ Δ' : Set (Set (RealSpace N))} {Θ : Set (Set (RealSpace P))}
  {Λ : Set (Set (RealSpace Q))}

def surjection : Prop :=
  ∀ (k : Type u) [Field k] {N : Type u} [AddCommGroup N], IsLattice N →
    ∀ {σ τ : Set (RealSpace N)}, IsCone σ → IsCone τ →
    FaceOf (σ ∩ τ) σ → FaceOf (σ ∩ τ) τ → Function.Surjective (overlapMap k σ τ)

def glue : Prop :=
  ∀ (k : Type u) [Field k] {N : Type u} [AddCommGroup N]
    {Δ : Set (Set (RealSpace N))}, IsFan Δ → Nonempty (Atlas k Δ)

def construction : Prop :=
  ∀ (k : Type u) [Field k] {N : Type u} [AddCommGroup N]
    {Δ : Set (Set (RealSpace N))}, IsFan Δ → Nonempty (Model k Δ)

def maps : Prop :=
  ∀ {k l : Type u} [Field k] [Field l] {N P : Type u} [AddCommGroup N] [AddCommGroup P]
    {Δ : Set (Set (RealSpace N))} {Θ : Set (Set (RealSpace P))}
    (A : Model k Δ) (B : Model l Θ) (a : l →+* k) (f : N →ₗ[ℤ] P),
    Compatible f Δ Θ → ∃! p, Induced A B a f p

def identity : Prop :=
  ∀ {k : Type u} [Field k] {N : Type u} [AddCommGroup N] {Δ : Set (Set (RealSpace N))}
    (A : Model k Δ), Induced A A (RingHom.id k) LinearMap.id (𝟙 A.X.left)

def composition : Prop :=
  ∀ {k l r : Type u} [Field k] [Field l] [Field r]
    {N P Q : Type u} [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
    {Δ : Set (Set (RealSpace N))} {Θ : Set (Set (RealSpace P))}
    {Λ : Set (Set (RealSpace Q))}
    (A : Model k Δ) (B : Model l Θ) (C : Model r Λ)
    (a : l →+* k) (b : r →+* l) (f : N →ₗ[ℤ] P) (g : P →ₗ[ℤ] Q) (p q),
    Induced A B a f p → Induced B C b g q → Induced A C (a.comp b) (g.comp f) (p ≫ q)

def subfan : Prop :=
  ∀ {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    {Δ Δ' : Set (Set (RealSpace N))} (A : Model k Δ) (B : Model k Δ'), Δ ⊆ Δ' →
    ∃ p, Induced A B (RingHom.id k) LinearMap.id p ∧ IsOpenImmersion p

def extension : Prop :=
  ∀ {k l : Type u} [Field k] [Field l] {N : Type u} [AddCommGroup N]
    {Δ : Set (Set (RealSpace N))} (A : Model k Δ) (B : Model l Δ) (a : l →+* k),
    ∃ p, Induced A B a LinearMap.id p ∧
      IsPullback p A.X.hom B.X.hom (Spec.map (CommRingCat.ofHom a))

end GeoVolumeTwo.ToricChartsSpec
