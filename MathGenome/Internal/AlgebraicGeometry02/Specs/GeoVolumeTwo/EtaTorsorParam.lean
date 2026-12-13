import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaBundleMatrix
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaHomParam
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTorsor
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Smooth.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo
open Specs.SchemeFoundations.RelativeProjectiveSpace
open scoped TensorProduct
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.EtaTorsorParam
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Local rings of the parameter and of Z, and the finite module of the algebra. -/
def fiberFlatness : Prop :=
  ∀ (A B N : Type u) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Module.Flat A B] [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    [Module.Finite B N] [Module.Flat A N],
    let I := (IsLocalRing.maximalIdeal A).map (algebraMap A B)
    Module.Flat (B ⧸ I) (N ⧸ I • (⊤ : Submodule B N)) → Module.Flat B N

variable {R : CommRingCat.{u}}
abbrev P (R : CommRingCat.{u}) := EtaBundleMatrix.line R
abbrev Charts (R : CommRingCat.{u}) := StandardCharts (Spec R) 1
abbrev Coeff (r s : ℕ) (T : Scheme.{u}) := Fin r → Fin s → Fin 2 → Γ(T, ⊤)

variable {r s : ℕ} {C : Charts R} {Z : Over (P R).left} {M : Type u} [Group M]

/-- Affine tests of the standard charts, including tests on overlaps. -/
structure Probe (C : Charts R) where
  V : Scheme.{u}
  affine : IsAffine V
  p : V ⟶ (P R).left
  i : Fin 2
  inside : ⊤ ≤ p ⁻¹ᵁ C.opens i

namespace Probe
variable (D : Probe C)
abbrev ring := Γ(D.V, ⊤)
def coord (k : Fin 2) : D.ring := D.p.appLE _ ⊤ D.inside (C.coord D.i k)
abbrev overBase : Over (Spec R) := Over.mk (D.p ≫ (P R).hom)
abbrev alg (Z : Over (P R).left) := Γ(pullback Z.hom D.p, ⊤)
def rel (a : Coeff r s D.V) : (Fin s → D.ring) →ₗ[D.ring] (Fin r → D.ring) :=
  Matrix.mulVecLin (fun j l => ∑ k, a j l k * D.coord k : Matrix (Fin r) (Fin s) D.ring)
abbrev E (a : Coeff r s D.V) := (Fin r → D.ring) ⧸ LinearMap.range (D.rel a)
def Full (a : Coeff r s D.V) : Prop :=
  ∃ d : (Fin r → D.ring) →ₗ[D.ring] (Fin s → D.ring), ∀ b, d (D.rel a b) = b
end Probe

/-- Operations in the trivialization xᵢ^(-e) of the negative twist. -/
structure Data (Z : Over (P R).left) (M : Type u) (r s : ℕ) (D : Probe C) where
  a : Coeff r s D.V
  mul : D.E a →ₗ[D.ring] D.E a →ₗ[D.ring] D.E a
  one : D.E a
  str : D.alg Z →+ D.E a
  linear : ∀ (b : D.ring) c, str ((pullback.snd Z.hom D.p).appTop b * c) = b • str c
  act : M → D.E a →ₗ[D.ring] D.E a

namespace Data
variable {D F : Probe C} (d : Data Z M r s D)

def Laws : Prop :=
  (∀ x y, d.mul x y = d.mul y x) ∧
  (∀ x y z, d.mul (d.mul x y) z = d.mul x (d.mul y z)) ∧
  (∀ x, d.mul d.one x = x) ∧ d.str 1 = d.one ∧
  (∀ x y, d.str (x*y) = d.mul (d.str x) (d.str y)) ∧
  (∀ m c, d.act m (d.str c) = d.str c) ∧
  (∀ m x y, d.act m (d.mul x y) = d.mul (d.act m x) (d.act m y)) ∧
  (∀ x, d.act 1 x = x) ∧ ∀ m n x, d.act (m*n) x = d.act m (d.act n x)

/-- Finite étale faithfully flat and the canonical shear isomorphism,
on the actual presented module with its specified operations. -/
def Torsor : Prop :=
  ∃ (B : CommRingCat.{u}) (_ : Algebra (D.alg Z) B) (b : D.E d.a ≃+ B)
    (ρ : M → B →ₐ[D.alg Z] B),
    (∀ x y, b (d.mul x y) = b x * b y) ∧ b d.one = 1 ∧
    (∀ c, b (d.str c) = algebraMap (D.alg Z) B c) ∧
    (∀ m x, b (d.act m x) = ρ m (b x)) ∧
    Module.Finite (D.alg Z) B ∧ Module.FaithfullyFlat (D.alg Z) B ∧
    Algebra.Etale (D.alg Z) B ∧
    ∃ e : (B ⊗[D.alg Z] B) ≃ₐ[D.alg Z] (M → B),
      ∀ x y m, e (x ⊗ₜ[D.alg Z] y) m = x * ρ m y

def Compatible (e : ℤ) (d' : Data Z M r s F) (f : F.V ⟶ D.V) (h : f ≫ D.p = F.p) : Prop :=
  let g := pullback.lift (pullback.fst Z.hom F.p) (pullback.snd Z.hom F.p ≫ f)
    (show pullback.fst Z.hom F.p ≫ Z.hom = _ by rw [Category.assoc, h, pullback.condition])
  ∃ (u : F.ringˣ) (L : D.E d.a →+ F.E d'.a),
    (u : F.ring) = F.coord D.i ∧
    (∀ v : Fin r → D.ring, L (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (fun j => (↑(u ^ e) : F.ring) * f.appTop (v j))) ∧
    L d.one = d'.one ∧ (∀ x y, L (d.mul x y) = d'.mul (L x) (L y)) ∧
    (∀ c, L (d.str c) = d'.str (g.appTop c)) ∧
    ∀ m x, L (d.act m x) = d'.act m (L x)
end Data

variable {T Y : Over (Spec R)}

def coeffPull {U V : Scheme.{u}} (f : U ⟶ V) (a : Coeff r s V) : Coeff r s U :=
  fun j l k => f.appTop (a j l k)

def Rank (C : Charts R) (T : Over (Spec R)) (a : Coeff r s T.left) : Prop :=
  ∀ (D : Probe C) (t : D.overBase ⟶ T), D.Full (coeffPull t.left a)

abbrev Values (C : Charts R) (Z : Over (P R).left) (M : Type u) (r s : ℕ)
    (T : Over (Spec R)) :=
  ∀ D : Probe C, (D.overBase ⟶ T) → Data Z M r s D

def restrict (d : Values C Z M r s Y) (f : T ⟶ Y) : Values C Z M r s T :=
  fun D t => d D (t ≫ f)

def Raw (e : ℤ) (T : Over (Spec R)) (a : Coeff r s T.left)
    (d : Values C Z M r s T) : Prop :=
  (∀ D t, (d D t).a = coeffPull t.left a) ∧
  ∀ D F (t : D.overBase ⟶ T) (v : F.overBase ⟶ T) (f : F.V ⟶ D.V)
    (h : f ≫ D.p = F.p), f ≫ t.left = v.left → (d D t).Compatible e (d F v) f h

def Equations (d : Values C Z M r s T) : Prop := ∀ D t, (d D t).Laws
def Good (d : Values C Z M r s T) : Prop := ∀ D t, (d D t).Torsor

def Factors (f : T ⟶ Y) {W : Over (Spec R)} (j : W ⟶ Y) : Prop :=
  ∃ l : T ⟶ W, l ≫ j = f

def FT {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  LocallyOfFiniteType f ∧ QuasiCompact f

/-- Successive representing spaces. Pullback of operations is evaluated on
all affine chart tests by composition, also for nonaffine parameter tests. -/
structure Space (C : Charts R) (Z : Over (P R).left) (M : Type u) [Group M]
    (e : ℤ) (r s : ℕ) where
  A : Over (Spec R)
  matrix : Coeff r s A.left
  coordinates : ∀ (T : Over (Spec R)), Function.Bijective
    (fun f : T ⟶ A => coeffPull f.left matrix)
  U : Over (Spec R)
  i : U ⟶ A
  rankOpen : IsOpenImmersion i.left
  rankTest : ∀ (T : Over (Spec R)) (f : T ⟶ A),
    Factors f i ↔ Rank C T (coeffPull f.left matrix)
  H : Over (Spec R)
  p : H ⟶ U
  affine : IsAffineHom p.left
  finiteType : FT p.left
  ops : Values C Z M r s H
  valid : ∀ (T : Over (Spec R)) (g : T ⟶ H),
    Raw e T (coeffPull (g ≫ p ≫ i).left matrix) (restrict ops g)
  raw : ∀ (T : Over (Spec R)) (f : T ⟶ U) (d : Values C Z M r s T),
    Raw e T (coeffPull (f ≫ i).left matrix) d ↔
      ∃! g : T ⟶ H, g ≫ p = f ∧ restrict ops g = d
  B : Over (Spec R)
  j : B ⟶ H
  closed : IsClosedImmersion j.left
  laws : ∀ (T : Over (Spec R)) (g : T ⟶ H), Factors g j ↔ Equations (restrict ops g)
  W : Over (Spec R)
  k : W ⟶ B
  torsorOpen : IsOpenImmersion k.left
  torsors : ∀ (T : Over (Spec R)) (f : T ⟶ B),
    Factors f k ↔ Good (restrict ops (f ≫ j))
  ft : FT W.hom

def parameter : Prop :=
  ∀ (R : CommRingCat.{u}) [IsLocalRing R] [IsNoetherianRing R] (C : Charts R)
    (Z : Over (P R).left), IsFinite Z.hom → Flat Z.hom → LocallyOfFinitePresentation Z.hom →
    ∀ (M : Type u) [Group M] [Finite M] (e : ℤ) (r s : ℕ), Nonempty (Space C Z M e r s)

end Specs.GeoVolumeTwo.EtaTorsorParam
