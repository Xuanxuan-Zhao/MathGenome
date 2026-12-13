import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GitInterior
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GitProj
import Mathlib.FieldTheory.IsAlgClosed.Basic

open LinearAlgebraicGroups
open scoped TensorProduct
noncomputable section
universe u
namespace GeoVolumeTwo.GIT04
open Toric GitInterior GitWeights MvPolynomial

def tests : Prop :=
  ∀ {k M V : Type u} [Field k] [IsAlgClosed k] [AddCommGroup M] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V], IsLattice M →
    ∀ ρ : RightComodule k (MonoidAlgebra k (Multiplicative M)) V,
    ∃ (I : Type u) (_ : Fintype I) (b : Module.Basis I k V) (w : I → M),
      (∀ i, ρ.coaction (b i) = b i ⊗ₜ[k] MonoidAlgebra.of k _ (Multiplicative.ofAdd (w i))) ∧
      ∀ v : V, v ≠ 0 →
        (semistable w (AlgHom.id k _) (b.repr v) ↔
          (0 : RealSpace M) ∈ convexHull ℝ (active w (b.repr v))) ∧
        (stable w (AlgHom.id k _) (b.repr v) ↔ inside w (b.repr v))

inductive Axis : Type u
  | minus | mid | plus
  deriving DecidableEq
open Axis
instance : Fintype Axis.{u} := ⟨{minus,mid,plus}, by intro i; cases i <;> simp⟩
abbrev L := ULift.{u} ℤ
def w : Axis.{u} → L.{u}
  | minus => -1
  | mid => 0
  | plus => 1

variable {k : Type u} [Field k]
abbrev Plane (k : Type u) := Axis.{u} → k
abbrev Forms (k : Type u) [Field k] := MvPolynomial Axis.{u} k
abbrev Binary (k : Type u) [Field k] := MvPolynomial Bool k
def triple (a b c : k) : Plane k
  | minus => a
  | mid => b
  | plus => c
def pair (a b : k) : Bool → k
  | false => a
  | true => b
def Q (x : Plane k) := pair (x mid ^ 2) (x minus * x plus)
def domain (x : Plane k) := x mid ≠ 0 ∨ x minus * x plus ≠ 0
def same (x y : Plane k) := Q x false * Q y true = Q y false * Q x true
def sub (r : ℕ) : Binary k →ₐ[k] Forms k :=
  aeval (pair (X mid ^ r) (X minus * X plus))

def rings : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k],
    Function.Injective (sub (k := k) 1) ∧ Function.Injective (sub (k := k) 2) ∧
    (∀ p : Forms k, fixed w (AlgHom.id k _) p ↔ ∃ f, sub 1 f = p) ∧
    (∀ n (p : Forms k), p.IsHomogeneous (2*n) ∧ fixed w (AlgHom.id k _) p ↔
      ∃ f : Binary k, f.IsHomogeneous n ∧ sub 2 f = p) ∧
    ∀ f : Binary k, ∀ x, eval x (sub 2 f) = eval (Q x) f

/-- A closed invariant set relative to the semistable domain, in homogeneous coordinates. -/
def ClosedFamily (W : Set (Plane k)) : Prop :=
  (∀ x ∈ W, domain x) ∧
  (∀ x ∈ W, ∀ y, inOrbit w x y → y ∈ W) ∧
  ∀ y, domain y → (∀ (n : ℕ) (p : Forms k), p.IsHomogeneous n →
    (∀ x ∈ W, eval x p = 0) → eval y p = 0) → y ∈ W

def imageAt (W : Set (Plane k)) (a b : k) :=
  ∃ x ∈ W, Q x false * b = a * Q x true

/-- On D₊(f), a regular function has the form g/f^r with deg g = r deg f.
The coaction equality for the pulled-back fraction is written after clearing
denominators. The last clause reflects equality of fractions. -/
def chart (f : Binary k) (d : ℕ) : Prop :=
  let F := sub 2 f
  F ≠ 0 ∧ F.IsHomogeneous (2*d) ∧ fixed w (AlgHom.id k _) F ∧
  (∀ x, eval x F ≠ 0 ↔ domain x ∧ eval (Q x) f ≠ 0) ∧
  (∀ (r : ℕ) (p : Forms k), p.IsHomogeneous (2*(r*d)) →
    (translate w (AlgHom.id k _) p * MonoidAlgebra.single 1 (F^r) =
      MonoidAlgebra.single 1 p * (translate w (AlgHom.id k _) F)^r ↔
    ∃ g : Binary k, g.IsHomogeneous (r*d) ∧ sub 2 g = p)) ∧
  ∀ (r s : ℕ) (g h : Binary k),
    sub 2 g * F^s = sub 2 h * F^r ↔ g * f^s = h * f^r

/-- The two standard affine charts of P¹ have coordinates b/a and a/b.
Closed subsets of each affine line are finite or the whole chart. -/
def quotient : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k],
    (∀ x : Plane k, (semistable w (AlgHom.id k _) x ↔ domain x) ∧
      (domain x ↔ Q x ≠ 0) ∧
      (x ≠ 0 → (stable w (AlgHom.id k _) x ↔ x minus * x plus ≠ 0))) ∧
    (∀ a b : k, a ≠ 0 ∨ b ≠ 0 → ∃ x : Plane k, domain x ∧ Q x = pair a b) ∧
    (∀ x y : Plane k, domain x → inOrbit w x y → domain y ∧ same x y) ∧
    (∀ (d : ℕ) (f : Binary k), 0 < d → f ≠ 0 → f.IsHomogeneous d → chart f d) ∧
    (∀ W : Set (Plane k), ClosedFamily W →
      ({t | imageAt W 1 t}.Finite ∨ ∀ t, imageAt W 1 t) ∧
      ({t | imageAt W t 1}.Finite ∨ ∀ t, imageAt W t 1)) ∧
    ∀ W Z : Set (Plane k), ClosedFamily W → ClosedFamily Z → Disjoint W Z →
      ∀ a b : k, a ≠ 0 ∨ b ≠ 0 → imageAt W a b → ¬ imageAt Z a b

def fibers : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k],
    (∀ x y : Plane k, x minus * x plus ≠ 0 → domain y →
      (same x y ↔ inOrbit w x y)) ∧
    (∀ x : Plane k, domain x →
      (same x (triple 0 1 0) ↔ x minus * x plus = 0) ∧
      (x minus * x plus = 0 → specializes w x (triple 0 1 0) ∧
        (inOrbit w x (triple 0 1 0) ↔ x minus = 0 ∧ x plus = 0))) ∧
    ∀ y : Plane k, domain y → specializes w (triple 0 1 0) y → inOrbit w (triple 0 1 0) y

/-- The three possible supports in the exceptional fiber distinguish its orbits. -/
def exceptional : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (x y : Plane k),
    x mid ≠ 0 → y mid ≠ 0 → x minus * x plus = 0 → y minus * y plus = 0 →
    (inOrbit w x y ↔ ∀ i, y i = 0 ↔ x i = 0)

section Schemes
open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev planeGrading (k : Type u) [Field k] := homogeneousSubmodule Axis.{u} k
abbrev lineGrading (k : Type u) [Field k] := homogeneousSubmodule Bool k

/-- The semistable open for the specified linearization on the plane. -/
def ssOpen (k : Type u) [Field k] : (Proj (planeGrading k)).Opens :=
  ⨆ (d : ℕ) (_ : 0 < d) (f : Forms k) (_ : f.IsHomogeneous d)
    (_ : fixed w (AlgHom.id k _) f), Proj.basicOpen (planeGrading k) f

def ssPlane (k : Type u) [Field k] : SchemeOverRing k :=
  Over.mk ((ssOpen k).ι ≫ Proj.toSpecZero (planeGrading k) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (planeGrading k 0))))

def binaryProj (k : Type u) [Field k] : SchemeOverRing k :=
  Over.mk (Proj.toSpecZero (lineGrading k) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (lineGrading k 0))))

abbrev torus (k : Type u) [Field k] : Grp (SchemeOverRing k) :=
  ⟨gm (Spec (.of k))⟩

/-- The section xⱼ/xᵢ on the i-th standard affine open. -/
def coordRatio (k : Type u) [Field k] (i j : Axis.{u}) :
    Γ(Proj (planeGrading k), Proj.basicOpen (planeGrading k) (X i)) :=
  Proj.awayToSection (planeGrading k) (X i)
    (Away.mk (planeGrading k) (d := 1) (isHomogeneous_X k i) 1 (X j)
      (by simpa using isHomogeneous_X k j))

/-- On any test scheme mapping into the i-th chart, the left action
preserves that chart and multiplies xⱼ/xᵢ by t^(wⱼ-wᵢ). -/
def weightAction [ModObj (torus k).X (ssPlane k)] : Prop :=
  ∀ (T : SchemeOverRing k) (g : T ⟶ (torus k).X) (x : T ⟶ ssPlane k) (i : Axis.{u}),
    let a := x.left ≫ (ssOpen k).ι
    let b := (lift g x ≫ leftMap (torus k).X (ssPlane k)).left ≫ (ssOpen k).ι
    let U := Proj.basicOpen (planeGrading k) (X i)
    ∀ h : ⊤ ≤ a ⁻¹ᵁ U, ∃ h' : ⊤ ≤ b ⁻¹ᵁ U, ∀ j : Axis.{u},
      b.appLE U ⊤ h' (coordRatio k i j) =
        (gmEquiv T g ^ ((w j).down - (w i).down)).val * a.appLE U ⊤ h (coordRatio k i j)

/-- For every positive-degree homogeneous f, the full inverse image of
D₊(f) is D₊(f(x₀²,x₋x₊)) in the domain. The pullback of g/f^r is
the corresponding fraction under the same quadratic substitution. -/
def quadraticPullback (p : ssPlane k ⟶ binaryProj k) : Prop :=
  ∀ (d : ℕ) (_ : 0 < d) (f : Binary k) (_ : f ≠ 0) (hf : f ∈ lineGrading k d),
    let V := Proj.basicOpen (lineGrading k) f
    let U := Proj.basicOpen (planeGrading k) (sub 2 f)
    let j := (ssOpen k).ι
    ∃ (h : j ⁻¹ᵁ U = p.left ⁻¹ᵁ V) (hF : sub 2 f ∈ planeGrading k (2 * d)),
      ∀ (r : ℕ) (g : Binary k) (hg : g ∈ lineGrading k (r • d)),
      ∃ hG : sub 2 g ∈ planeGrading k (r • (2 * d)),
        p.left.appLE V (j ⁻¹ᵁ U) h.le
            (Proj.awayToSection (lineGrading k) f (Away.mk (lineGrading k) hf r g hg)) =
          j.app U (Proj.awayToSection (planeGrading k) (sub 2 f)
            (Away.mk (planeGrading k) hF r (sub 2 g) hG))

/-- The action and the quotient morphism are constructed together.
GitProj.universal includes GIT.goodQuotient for this very action and map. -/
def schemeQuotient : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k],
    ssOpen k = Proj.basicOpen (planeGrading k) (X mid ^ 2) ⊔
      Proj.basicOpen (planeGrading k) (X minus * X plus) ∧
    ∃ (_ : ModObj (torus k).X (ssPlane k)) (p : ssPlane k ⟶ binaryProj k),
      weightAction (k := k) ∧ quadraticPullback p ∧ GitProj.universal (torus k) p
end Schemes

end GeoVolumeTwo.GIT04
