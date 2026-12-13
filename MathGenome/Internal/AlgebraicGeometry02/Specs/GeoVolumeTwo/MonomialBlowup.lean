import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TOR01
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.BlowupOfIdeal

noncomputable section
namespace GeoVolumeTwo.MonomialSpec
open Toric AddMonoidAlgebra Specs.SchemeFoundations.BlowupOfIdeal
universe u v t
variable {N : Type u} [AddCommGroup N] {σ : Set (RealSpace N)} {r : ℕ}
  (m : Fin r → chartMonoid σ) (i j : Fin r)

def diff : Character N := (m j).val - (m i).val

def region : Set (RealSpace N) :=
  {x ∈ σ | ∀ j, 0 ≤ extendCharacter N (diff m i j) x}

def raw : AddSubmonoid (Character N) :=
  AddSubmonoid.closure ((chartMonoid σ : Set (Character N)) ∪ Set.range (diff m i))

variable (k : Type v) [Field k]
def gen : MonoidRing k (chartMonoid σ) := single (m i) 1

def center := Ideal.span (Set.range (fun j => gen m j k))

def geometry : Prop :=
  ∀ {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ : Set (RealSpace N)}, IsCone σ →
  ∀ {r : ℕ} (m : Fin r → chartMonoid σ) (i : Fin r),
    (∀ x ∈ σ, ∃ j, x ∈ region m j) ∧ IsCone (region m i) ∧
    (∀ a, a ∈ chartMonoid (region m i) ↔ ∃ n : ℕ, 0 < n ∧ n • a ∈ raw m i) ∧
    (∀ a : Character N, ∃ b ∈ raw m i, ∃ c ∈ raw m i, a = b - c)

def ordinary : Prop :=
  ∀ {N : Type u} [AddCommGroup N] {σ : Set (RealSpace N)}
    {r : ℕ} (m : Fin r → chartMonoid σ) (i : Fin r) (k : Type v) [Field k],
    let A := MonoidRing k (chartMonoid σ)
    let B := chartAlgebra (center m k) (gen m i k)
    ∃ F : B →+* Laurent k (Character N), Function.Injective F ∧
      F.comp (algebraMap A B) = (inclusion k (chartMonoid σ)).toRingHom ∧
      Set.range F = Set.range (inclusion k (raw m i))

def normalization : Prop :=
  ∀ {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ : Set (RealSpace N)}, IsCone σ →
  ∀ {r : ℕ} (m : Fin r → chartMonoid σ) (i : Fin r) (k : Type v) [Field k]
    (K : Type t) [Field K] [Algebra (Laurent k (Character N)) K]
    [IsFractionRing (Laurent k (Character N)) K],
    let A := MonoidRing k (raw m i)
    let S := chartMonoid (region m i)
    let G := algebraMap (Laurent k (Character N)) K
    letI := (G.comp (inclusion k (raw m i)).toRingHom).toAlgebra
    IsFractionRing A K ∧ IsIntegrallyClosed (MonoidRing k S) ∧
    ∀ z : K, IsIntegral A z ↔ ∃ f : MonoidRing k S, G (inclusion k S f) = z

def Localizes (σ τ : Set (RealSpace N)) (a : Character N) : Prop :=
  ∃ h : chartMonoid σ ≤ chartMonoid τ, ∃ ha : a ∈ chartMonoid σ,
    letI := (mapDomainAlgHom k k (AddSubmonoid.inclusion h)).toRingHom.toAlgebra
    IsLocalization.Away (single (⟨a,ha⟩ : chartMonoid σ) (1:k)) (MonoidRing k (chartMonoid τ))

def gluing : Prop :=
  ∀ {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ : Set (RealSpace N)}, IsCone σ →
  ∀ {r : ℕ} (m : Fin r → chartMonoid σ) (i : Fin r) (k : Type v) [Field k],
    let δ := region m i
    (∃ h : chartMonoid σ ≤ chartMonoid δ,
      let f := (mapDomainAlgHom k k (AddSubmonoid.inclusion h)).toRingHom
      f (gen m i k) ≠ 0 ∧ (center m k).map f = Ideal.span {f (gen m i k)} ∧
      ∀ j, ∃ ha : diff m i j ∈ chartMonoid δ,
        f (gen m j k) = single (⟨diff m i j,ha⟩ : chartMonoid δ) (1:k) * f (gen m i k)) ∧
    (∀ j, Localizes k δ (δ ∩ region m j) (diff m i j)) ∧
    (∀ j l, chi k (diff m i j) * chi k (diff m j l) = chi k (diff m i l)) ∧
    (∀ τ, FaceOf τ σ → τ ⊆ δ →
      τ ∩ δ = τ ∧ ∃ e, Localizes k σ τ e ∧
        ∀ j, Localizes k (region m j) (τ ∩ region m j) e ∧
          Localizes k τ (τ ∩ region m j) (diff m i j))
end GeoVolumeTwo.MonomialSpec
