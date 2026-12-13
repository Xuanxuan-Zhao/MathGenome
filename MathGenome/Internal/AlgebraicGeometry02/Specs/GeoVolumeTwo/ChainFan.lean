import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.StarProjective
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricSmooth
import Mathlib.Algebra.MvPolynomial.CommRing

noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped AlgebraicGeometry
namespace GeoVolumeTwo.Chain
open Toric
universe u

abbrev N := ULift.{u} (ℤ × ℤ)
def v (i : ℕ) : N := ⟨(1,i)⟩
def m (a b : ℤ) : Character N where
  toFun x := a*x.down.1 + b*x.down.2
  map_add' x y := by change a*(x.down.1+y.down.1)+b*(x.down.2+y.down.2) = _; ring
  map_smul' c x := by
    change a*(c*x.down.1)+b*(c*x.down.2) = c*(a*x.down.1+b*x.down.2)
    ring

def sector (i j : ℕ) := positiveSpan ![v.{u} i, v j]
def plane (i : ℕ) := sector.{u} i (i+1)
def base (r : ℕ) := {S | FaceOf S (sector.{u} 0 r)}
def chain (r : ℕ) := {S | ∃ i < r, FaceOf S (plane.{u} i)}

variable (k : Type u) [Field k]
abbrev R (r : ℕ) := chartRing k (sector.{u} 0 r)
abbrev U (i : ℕ) := chartRing k (plane.{u} i)
abbrev P := MvPolynomial (Fin 3) k

def Presentation (r : ℕ) (f : P k →ₐ[k] R k r) : Prop :=
  let inc := inclusion k (chartMonoid (sector.{u} 0 r))
  inc (f (X 0)) = chi k (m 0 1) ∧
  inc (f (X 1)) = chi k (m r (-1)) ∧
  inc (f (X 2)) = chi k (m 1 0) ∧
  Function.Surjective f ∧
  RingHom.ker f = Ideal.span {X 0 * X 1 - X 2 ^ r}

structure Coordinates (i : ℕ) where
  e : MvPolynomial (Fin 2) k ≃ₐ[k] U k i
  first : inclusion k _ (e (X 0)) = chi k (m (i+1) (-1))
  second : inclusion k _ (e (X 1)) = chi k (m (-(i:ℤ)) 1)

variable {k}
def Coordinates.a {i} (c : Coordinates k i) := c.e (X 0)
def Coordinates.b {i} (c : Coordinates k i) := c.e (X 1)

def principal {S T : Set (RealSpace N.{u})} (h : T ⊆ S) (x : chartRing k S) : Prop :=
  Set.range (faceMap k h) = (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum (chartRing k S)))

/-- Affine descent description. Component j (0 < j < r) has equation b on
chart j-1, a on chart j, and 1 elsewhere. The overlap localizes at a on
the left and b on the right, with reciprocal parameters on the axes.
The fibre equations cut out b, ab, a on the first, middle and last planes.
Thus the crossings are precisely the pairs i,i+1 at the plane origins. -/
def AxisCharts (r : ℕ) (f : P k →ₐ[k] R k r) (c : ∀ i, Coordinates k i) : Prop :=
  (∀ i < r, ∃ h : plane.{u} i ⊆ sector 0 r,
    let g := (restrictRing k h).comp f
    let a := (c i).a
    let b := (c i).b
    g (X 0) = a^i*b^(i+1) ∧ g (X 1) = a^(r-i)*b^(r-(i+1)) ∧ g (X 2) = a*b ∧
    Ideal.span {g (X 0), g (X 1), g (X 2)} =
      Ideal.span {if i = 0 then b else if i+1 = r then a else a*b}) ∧
  (∀ i, i+1 < r →
    let L := plane.{u} i
    let H := plane.{u} (i+1)
    let l : L ∩ H ⊆ L := Set.inter_subset_left
    let h : L ∩ H ⊆ H := Set.inter_subset_right
    L ∩ H = ray (v (i+1)) ∧ principal l (c i).a ∧ principal h (c (i+1)).b ∧
    restrictRing k l (c i).a * restrictRing k h (c (i+1)).b = 1 ∧
    restrictRing k h (c (i+1)).a = restrictRing k l ((c i).a^2*(c i).b)) ∧
  ∀ i j, i+1 < j → j < r →
    plane.{u} i ∩ plane j = {0} ∧
    principal (T := plane.{u} i ∩ plane j) Set.inter_subset_left ((c i).a*(c i).b) ∧
    principal (T := plane.{u} i ∩ plane j) Set.inter_subset_right ((c j).a*(c j).b)

def Resolution (r : ℕ) (f : P k →ₐ[k] R k r) : Prop :=
  ∃ (A : Model k (chain.{u} r)) (B : Model k (base.{u} r))
    (p : A.X.left ⟶ B.X.left),
    Induced A B (RingHom.id k) LinearMap.id p ∧ Smooth A.X.hom ∧
    IsProper p ∧ (∀ V : B.X.left.affineOpens, ClassicallyProjective (p ∣_ V.1)) ∧
    (∃ s, IsIso (B.j (sector 0 r) s)) ∧
    (∀ x : A.X.left, ∃ i < r, ∃ s, x ∈ Set.range (A.j (plane i) s)) ∧
    ∀ i : Fin 2, let T := ray (v.{u} (if i = 0 then 0 else r))
      ∃ (h : T ⊆ sector 0 r) (s : T ∈ chain r) (t : T ∈ base r),
        principal h (f (X (Fin.castSucc i))) ∧ IsPullback (A.j T s) (𝟙 (chartSpec k T)) p (B.j T t)

end GeoVolumeTwo.Chain

namespace Specs.GeoVolumeTwo.ChainFan
open _root_.GeoVolumeTwo.Chain _root_.GeoVolumeTwo.Toric
universe u
def presentation : Prop := ∀ (k : Type u) [Field k] (r : ℕ), 2 ≤ r →
  ∃ f, Presentation k r f
def resolution : Prop := ∀ (k : Type u) [Field k] (r : ℕ), 2 ≤ r →
  StarSequence (base.{u} r) (chain r) ∧
  ∃ f, Presentation k r f ∧ Resolution r f ∧ ∃ c, AxisCharts r f c
end Specs.GeoVolumeTwo.ChainFan
