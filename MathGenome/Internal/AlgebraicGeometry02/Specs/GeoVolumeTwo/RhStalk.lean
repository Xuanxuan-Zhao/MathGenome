import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhBlocks
import Mathlib.LinearAlgebra.Finsupp.LSum

noncomputable section
namespace GeoVolumeTwo.RhStalk
open RhBlocks Module
variable (X Y : ModuleCat.{0} ℂ)

/-- Vector-valued convergent power series, as finite sums of scalar
series of positive radius times vectors (the Cauchy growth criterion). -/
def series : Submodule ℂ (ℕ → X) :=
  Submodule.span ℂ {u | ∃ (f : ℕ → ℂ) (x : X) (C R : ℝ),
    0 ≤ C ∧ 1 ≤ R ∧ (∀ n, ‖f n‖ ≤ C * R ^ n) ∧ u = fun n => f n • x}

abbrev Germ := ↥(series X)
abbrev Parts := ℕ →₀ Y
abbrev Sections := Germ X × Parts Y

/-- Tensor presentation over C[z]. At each grade take analytic multiples,
balancing multiplication by z against the arrow to the next grade.
Positive grades are generated freely from grade zero. -/
def AnalyticExtension (b : Y →ₗ[ℂ] X) : Prop :=
  ∃ (Z : Germ Y →ₗ[ℂ] Germ Y) (B : Germ Y →ₗ[ℂ] Germ X)
    (L : ℕ → Germ Y →ₗ[ℂ] Sections X Y),
    (∀ f, (Z f).val 0 = 0 ∧ ∀ n, (Z f).val (n+1) = f.val n) ∧
    (∀ f n, (B f).val n = b (f.val n)) ∧
    (∀ n (f : Germ Y), (∀ k : ℕ, 0 < k → f.val k = 0) →
      L n f = (0, Finsupp.single n (f.val 0))) ∧
    (∀ f, L 0 (Z f) = (B f, 0)) ∧
    (∀ n f, L (n+1) (Z f) = L n f) ∧
    ∀ (T : ModuleCat.{0} ℂ) (p : Germ X →ₗ[ℂ] T) (q : ℕ → Germ Y →ₗ[ℂ] T),
      (∀ f, q 0 (Z f) = p (B f)) → (∀ n f, q (n+1) (Z f) = q n f) →
      ∃! h : Sections X Y →ₗ[ℂ] T, (∀ f, h (f,0) = p f) ∧ ∀ n f, h (L n f) = q n f

/-- Index n denotes weight n+1 in the upper tail and -n-1 in the
principal part. The one-form indices are shifted down one in dz,
or unchanged in dz/z. The central weight is recorded separately. -/
abbrev Term (A : ModuleCat.{0} ℂ) := A × Sections X Y

variable {X Y}
def step (N : End ℂ X) (c : ℂ) (x : X) := c • x + N x

def Differential {A B : ModuleCat.{0} ℂ} (a : A →ₗ[ℂ] B)
    (P : End ℂ X) (Q : End ℂ Y) (α : ℂ)
    (s : Term X Y A) (t : Term X Y B) : Prop :=
  t.1 = a s.1 ∧
  (∀ n : ℕ, t.2.1.val n = step (X := X) P (α+n+1) (s.2.1.val n)) ∧
  ∀ n : ℕ, t.2.2 n = step (X := Y) Q (α-n-1) (s.2.2 n)

/-- The canonical projection and inclusion split off the central
two-term complex in degrees -1,0 with contractible complement. -/
def Reduces {A B : ModuleCat.{0} ℂ} (a : A →ₗ[ℂ] B)
    (P : End ℂ X) (Q : End ℂ Y) (α : ℂ) : Prop :=
  ∃ d : Term X Y A →ₗ[ℂ] Term X Y B,
    (∀ s, Differential (X := X) (Y := Y) (A := A) (B := B) a P Q α s (d s)) ∧
    (∀ x, d (x,0) = (a x,0)) ∧
    Function.Bijective (fun r : Sections X Y => (d (0,r)).2)

def Localizes (D : Diagram) : Prop :=
  ∃ (f : Term D.U D.W D.U →ₗ[ℂ] Term D.U D.U D.U)
    (g : Term D.U D.W D.W →ₗ[ℂ] Term D.U D.U D.U),
    (∀ s, (f s).1 = s.1 ∧ (f s).2.1 = s.2.1 ∧ ∀ n, (f s).2.2 n = D.b (s.2.2 n)) ∧
    (∀ t, (g t).1 = D.b t.1 ∧ (g t).2.1 = t.2.1 ∧ ∀ n, (g t).2.2 n = D.b (t.2.2 n)) ∧
    ∀ s t, Differential (X := D.U) (Y := D.W) (A := D.U) (B := D.W)
      D.a (D.b.comp D.a) (D.a.comp D.b) 0 s t →
      Differential (X := D.U) (Y := D.U) (A := D.U) (B := D.U)
        (D.b.comp D.a) (D.b.comp D.a) (D.b.comp D.a) 0 (f s) (g t)
end GeoVolumeTwo.RhStalk

namespace Specs.GeoVolumeTwo.RhStalk
open _root_.GeoVolumeTwo.RhStalk _root_.GeoVolumeTwo.RhBlocks Module

def analytic : Prop := ∀ (X Y : ModuleCat.{0} ℂ) (b : Y →ₗ[ℂ] X), AnalyticExtension X Y b

def integer : Prop := ∀ D : Diagram,
  Reduces (X := D.U) (Y := D.W) (A := D.U) (B := D.W)
    D.a (D.b.comp D.a) (D.a.comp D.b) 0 ∧
  Reduces (X := D.U) (Y := D.U) (A := D.U) (B := D.U)
    (D.b.comp D.a) (D.b.comp D.a) (D.b.comp D.a) 0 ∧ Localizes D

def nonintegral : Prop := ∀ (D : Diagram) (α : Index),
  let V := D.V α
  ∃ d : Term V V V →ₗ[ℂ] Term V V V, Function.Bijective d ∧
    ∀ s, Differential (X := V) (Y := V) (A := V) (B := V)
      (α.val • (LinearMap.id : End ℂ V) + D.N α) (D.N α) (D.N α) α.val s (d s)
end Specs.GeoVolumeTwo.RhStalk

namespace GeoVolumeTwo.RhStalk
open Module
variable (X Y : ModuleCat.{0} ℂ)

/-- In the dz frame a form has its distinguished coefficient at -1.
When b is the identity this is the same indexing as multiplying the
coefficient by z and using dz/z. -/
def Coordinates : Prop :=
  ∃ (s : Sections X Y ≃ₗ[ℂ] Term X Y X) (t : Sections X Y ≃ₗ[ℂ] Term X Y Y),
    (∀ v, (s v).1 = v.1.val 0 ∧ (∀ n, (s v).2.1.val n = v.1.val (n+1)) ∧
      (s v).2.2 = v.2) ∧
    (∀ v, (t v).1 = v.2 0 ∧ (t v).2.1 = v.1 ∧ ∀ n, (t v).2.2 n = v.2 (n+1))

/-- Spencer differential on the Taylor normal form. For an analytic
multiple f of grade zero the result is f' plus the analytic multiple
a(f) of grade -1, reduced across b by Taylor subtraction. -/
def Leibniz (a : X →ₗ[ℂ] Y) (b : Y →ₗ[ℂ] X)
    (P : End ℂ X) (Q : End ℂ Y) (α : ℂ) : Prop :=
  ∃ d : Sections X Y →ₗ[ℂ] Sections X Y,
    (∀ f : Germ X, ((d (f,0)).2 = Finsupp.single 0 (a (f.val 0))) ∧
      ∀ n : ℕ, (d (f,0)).1.val n = ((n:ℂ)+1) • f.val (n+1) + b (a (f.val (n+1)))) ∧
    (∀ n : ℕ, ∀ w : Y, d (0,Finsupp.single n w) =
      (0,Finsupp.single (n+1) ((-(n:ℂ)-1) • w + a (b w)))) ∧
    ∀ v, (d v).2 0 = a (v.1.val 0) ∧
      (∀ n : ℕ, (d v).1.val n = step (X := X) P (α+n+1) (v.1.val (n+1))) ∧
      ∀ n : ℕ, (d v).2 (n+1) = step (X := Y) Q (α-n-1) (v.2 n)
end GeoVolumeTwo.RhStalk

namespace Specs.GeoVolumeTwo.RhStalk
open _root_.GeoVolumeTwo.RhStalk _root_.GeoVolumeTwo.RhBlocks Module

def spencer : Prop :=
  (∀ X Y, Coordinates X Y) ∧
  (∀ D : Diagram, Leibniz D.U D.W D.a D.b (D.b.comp D.a) (D.a.comp D.b) 0) ∧
  ∀ (X : ModuleCat.{0} ℂ) (N : End ℂ X) (α : ℂ),
    Leibniz X X (α • (LinearMap.id : End ℂ X) + N) LinearMap.id N N α
end Specs.GeoVolumeTwo.RhStalk

namespace GeoVolumeTwo.RhStalk
open Module Filter Topology
abbrev CLine := ModuleCat.of ℂ ℂ
abbrev ScalarSeries := Germ CLine

def Taylor (f : ℂ → ℂ) (c : ScalarSeries) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => z^n * (c.val n : ℂ)) (f z)

/-- The holomorphic local ring as a complex vector space with coordinate
action and derivation. Representatives agree on some neighbourhood of zero. -/
def TaylorChart (Z D : End ℂ ScalarSeries) : Prop :=
  (∀ f, AnalyticAt ℂ f 0 ↔ ∃ c, Taylor f c) ∧
  (∀ c, ∃ f, Taylor f c) ∧
  (∀ f g c e, Taylor f c → Taylor g e → (c = e ↔ f =ᶠ[𝓝 0] g)) ∧
  (∀ f g c e, Taylor f c → Taylor g e → Taylor (f+g) (c+e)) ∧
  (∀ (r : ℂ) f c, Taylor f c → Taylor (r • f) (r • c)) ∧
  (∀ f c, Taylor f c → Taylor (fun z => z * f z) (Z c) ∧ Taylor (deriv f) (D c)) ∧
  (∀ c, (Z c).val 0 = 0 ∧ ∀ n, (Z c).val (n+1) = c.val n) ∧
  ∀ c (n : ℕ), (D c).val n = ((n:ℂ)+1) • c.val (n+1)

variable (X Y : ModuleCat.{0} ℂ)
abbrev Pairing (T : Type) [AddCommGroup T] [Module ℂ T] :=
  ScalarSeries →ₗ[ℂ] X →ₗ[ℂ] T

/-- The positive free part is the tensor of genuine holomorphic germs
with the grade-zero vector space. -/
def FreeGerms (p : Pairing X (Germ X)) : Prop :=
  (∀ c x n, (p c x).val n = (c.val n : ℂ) • x) ∧
  ∀ (T : ModuleCat.{0} ℂ) (q : Pairing X T),
    ∃! h : Germ X →ₗ[ℂ] T, ∀ c x, h (p c x) = q c x

/-- Scalar extension by generators and relations over C[z]. Positive
powers are absorbed into the grade-zero germ. The remaining generators
are all negative weights. -/
def BlockStalk (b : Y →ₗ[ℂ] X) (Z : End ℂ ScalarSeries)
    (p : Pairing X (Sections X Y)) (q : ℕ → Pairing Y (Sections X Y)) : Prop :=
  (∀ c y, q 0 (Z c) y = p c (b y)) ∧
  (∀ n c y, q (n+1) (Z c) y = q n c y) ∧
  ∀ (T : ModuleCat.{0} ℂ) (u : Pairing X T) (v : ℕ → Pairing Y T),
    (∀ c y, v 0 (Z c) y = u c (b y)) → (∀ n c y, v (n+1) (Z c) y = v n c y) →
    ∃! h : Sections X Y →ₗ[ℂ] T, (∀ c x, h (p c x) = u c x) ∧
      ∀ n c y, h (q n c y) = v n c y

def AtZero (a : X →ₗ[ℂ] Y) (b : Y →ₗ[ℂ] X)
    (Z D : End ℂ ScalarSeries) (p : Pairing X (Sections X Y))
    (q : ℕ → Pairing Y (Sections X Y)) : Prop :=
  BlockStalk X Y b Z p q ∧
  ∃ d : End ℂ (Sections X Y),
    (∀ c x, d (p c x) = p (D c) x + q 0 c (a x)) ∧
    (∀ (n : ℕ) c y, d (q n c y) =
      q n (D c) y + q (n+1) c ((-(n:ℂ)-1) • y + a (b y))) ∧
    ∀ v, (d v).2 0 = a (v.1.val 0) ∧
      (∀ n : ℕ, (d v).1.val n = ((n:ℂ)+1) • v.1.val (n+1) + b (a (v.1.val (n+1)))) ∧
      ∀ n : ℕ, (d v).2 (n+1) = (-(n:ℂ)-1) • v.2 n + a (b (v.2 n))
end GeoVolumeTwo.RhStalk

namespace Specs.GeoVolumeTwo.RhStalk
open _root_.GeoVolumeTwo.RhStalk Module

def comparison : Prop :=
  ∃ Z D, TaylorChart Z D ∧
  ∀ (X Y : ModuleCat.{0} ℂ), FiniteDimensional ℂ X → FiniteDimensional ℂ Y →
    ∀ (a : X →ₗ[ℂ] Y) (b : Y →ₗ[ℂ] X),
    ∃ p q r s, AtZero X Y a b Z D p q ∧ AtZero X X (b.comp a) LinearMap.id Z D r s ∧
      let l : Sections X Y →ₗ[ℂ] Sections X X :=
        LinearMap.prodMap LinearMap.id (Finsupp.mapRange.linearMap b)
      (∀ c x, l (p c x) = r c x) ∧ ∀ n c y, l (q n c y) = s n c (b y)
end Specs.GeoVolumeTwo.RhStalk
