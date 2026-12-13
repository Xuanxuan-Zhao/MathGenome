import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ModuleData
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Koszul
import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.Affine.KoszulZeroLocus

noncomputable section
open CategoryTheory AlgebraicGeometry DerivedFormalization AdvCommAlg.Koszul
open Specs.DerivedFormalization.Affine.KoszulZeroLocus
open Specs.DerivedFormalization.Affine.TensorResolutionComparison
open scoped TensorProduct
universe u
namespace GeoVolumeTwo.DgZero
variable {k : Type u} [Field k] [CharZero k]

/-- Affine coordinates of the dual bundle and the evaluation by the section. -/
structure Chart (k : Type u) [Field k] where
  R : CommAlgCat.{u} k
  r : ℕ
  f : Fin r → R

namespace Chart
variable (C : Chart k)
abbrev a := List.ofFn C.f
abbrev V := Fin C.a.length → C.R
abbrev L := ExteriorAlgebra C.R C.V
abbrev I := listIdeal C.a
abbrev Q := C.R ⧸ C.I
abbrev Z := ExteriorAlgebra C.Q (C.Q ⊗[C.R] C.V)
abbrev reduce : C.L →+* C.Z := (exteriorScalarMap C.Q).toRingHom
abbrev form := listForm C.a
abbrev d := contraction C.form
abbrev coeff := algebraMap C.R C.L
abbrev gen := ExteriorAlgebra.ι C.R (M := C.V)

abbrev total : Chart k := ⟨polynomial C.R C.r, C.r, MvPolynomial.X⟩
def b : Module.Basis (Fin C.r) C.R C.V :=
  (Pi.basisFun C.R _).reindex (finCongr List.length_ofFn)
def mult (P : KoszulAlgebra C.R C.f) : Prop :=
  let t := fun (n : ℕ) (x : P.obj.complex.X (-(n : ℤ))) =>
    ((koszulCochainTermIso C.a n).hom (P.cochain.hom.f (-(n : ℤ)) x)).val
  (∀ a : C.R, t 0 (P.base.chainMap.f 0 a) = C.coeff a) ∧
  (∀ i, t 1 (P.generator i) = C.gen (C.b i)) ∧
  ∀ (m n : ℕ) (x : P.obj.complex.X (-(m : ℤ))) (y : P.obj.complex.X (-(n : ℤ))),
    t (m+n) (P.obj.mul _ _ _ (by omega) x y) = t m x * t n y

def truncation : Prop :=
  LinearMap.range C.form = C.I ∧
  (∀ x : Koszul.Power C.a 0, Koszul.eps C.a x = 0 ↔
    ∃ y, differential C.form 0 y = x) ∧ Function.Surjective (Koszul.eps C.a)

/-- Restriction in each degree along the closed immersion, including its product
via the whole exterior algebra base change and its vanishing differential. -/
def restriction : Prop :=
  Function.Surjective C.reduce ∧
  (∀ x : C.L, C.reduce (C.d x) = 0) ∧
  (∀ n (z : C.Q ⊗[C.R] Koszul.Power C.a (n+1)),
    (differential C.form n).baseChange C.Q z = 0) ∧
  ∀ n, ∃ e : C.Q ⊗[C.R] Koszul.Power C.a n ≃ₗ[C.Q] ⋀[C.Q]^n (C.Q ⊗[C.R] C.V),
    ∀ x : Koszul.Power C.a n, (e (1 ⊗ₜ[C.R] x)).val = C.reduce x.val
end Chart

/-- A vector bundle with section in affine basis coordinates. Repeated opens
allow different frames. The dual transitions are linear isomorphisms after
scalar extension. Only vector transitions are part of the input. -/
structure Atlas (X : SchemeOverRing k) where
  J : Type u
  U : J → X.left.Opens
  affine : ∀ i, IsAffineOpen (U i)
  basis : ∀ (W : X.left.Opens) (x : X.left), x ∈ W → ∃ i, x ∈ U i ∧ U i ≤ W
  c : J → Chart k
  coord : ∀ i, (c i).R ≃+* Γ(X.left, U i)
  over : ∀ i (a : k), coord i (algebraMap k (c i).R a) =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appTop ≫
      X.left.presheaf.map (homOfLE (show U i ≤ ⊤ from le_top)).op) a
  ρ : ∀ {i j}, U j ≤ U i → ((c i).R →+* (c j).R)
  res : ∀ {i j} (h : U j ≤ U i) x, coord j (ρ h x) =
    X.left.presheaf.map (homOfLE h).op (coord i x)
  v : ∀ {i j}, U j ≤ U i → (c i).V → (c j).V
  linear : ∀ {i j} (h : U j ≤ U i), letI := (ρ h).toAlgebra
    ∃ e : (c j).R ⊗[(c i).R] (c i).V ≃ₗ[(c j).R] (c j).V,
      ∀ x, e (1 ⊗ₜ[(c i).R] x) = v h x
  section_eq : ∀ {i j} (h : U j ≤ U i) x, (c j).form (v h x) = ρ h ((c i).form x)
  id : ∀ i x, v (i := i) (j := i) le_rfl x = x
  comp : ∀ {i j l} (h : U j ≤ U i) (g : U l ≤ U j) x, v g (v h x) = v (g.trans h) x

variable {X : SchemeOverRing k} (A : Atlas X)

/-- A quasi-coherent dg algebra presented on an affine basis. The tensor
isomorphisms for each inclusion are the cartesian module condition.
The reduced algebra has the induced restrictions, determined on lifts. -/
structure Descent (A : Atlas X) where
  map : ∀ {i j}, A.U j ≤ A.U i → ((A.c i).L →+* (A.c j).L)
  scalar : ∀ {i j} (h : A.U j ≤ A.U i) a,
    map h ((A.c i).coeff a) = (A.c j).coeff (A.ρ h a)
  generator : ∀ {i j} (h : A.U j ≤ A.U i) x,
    map h ((A.c i).gen x) = (A.c j).gen (A.v h x)
  graded : ∀ {i j} (h : A.U j ≤ A.U i) (n : ℕ), letI := (A.ρ h).toAlgebra
    ∃ e : (A.c j).R ⊗[(A.c i).R] Koszul.Power (A.c i).a n ≃ₗ[(A.c j).R]
        Koszul.Power (A.c j).a n, ∀ x : Koszul.Power (A.c i).a n,
      (e (1 ⊗ₜ[(A.c i).R] x)).val = map h x.val
  chain : ∀ {i j} (h : A.U j ≤ A.U i) x, (A.c j).d (map h x) = map h ((A.c i).d x)
  id : ∀ i x, map (i := i) (j := i) le_rfl x = x
  comp : ∀ {i j l} (h : A.U j ≤ A.U i) (g : A.U l ≤ A.U j) x,
    map g (map h x) = map (g.trans h) x
  ideal : ∀ {i j} (h : A.U j ≤ A.U i), Ideal.map (A.ρ h) (A.c i).I = (A.c j).I
  red : ∀ {i j}, A.U j ≤ A.U i → ((A.c i).Z →+* (A.c j).Z)
  natural : ∀ {i j} (h : A.U j ≤ A.U i) x,
    red h ((A.c i).reduce x) = (A.c j).reduce (map h x)
  red_id : ∀ i x, red (i := i) (j := i) le_rfl x = x
  red_comp : ∀ {i j l} (h : A.U j ≤ A.U i) (g : A.U l ≤ A.U j) x,
    red g (red h x) = red (g.trans h) x

def Locally (p : Chart k → Prop) : Prop :=
  ∀ x : X.left, ∃ i, x ∈ A.U i ∧ p (A.c i)

def regular (C : Chart k) : Prop := RingTheory.Sequence.IsRegular C.R C.a ∨ C.I = ⊤

namespace Chart
variable (C : Chart k)
abbrev ev : C.total.R →+* C.R := MvPolynomial.eval C.f
abbrev origin : C.total.R →+* C.R := MvPolynomial.eval (fun _ => 0)
def extend : C.V →ₗ[C.R] (Fin C.total.a.length → MvPolynomial (Fin C.r) C.R) :=
  C.b.constr C.R C.total.b

/-- Maps in the exterior presentation. -/
structure Arrow (D : Chart k) (ρ : C.R →+* D.R) where
  map : C.L →+* D.L
  scalar : ∀ a, map (C.coeff a) = D.coeff (ρ a)
  vector : ∀ x, ∃ y, map (C.gen x) = D.gen y
  chain : ∀ x, D.d (map x) = map (C.d x)

def image (P : KoszulAlgebra C.R C.f) (n : ℕ) (x : P.obj.complex.X (-(n : ℤ))) : C.L :=
  ((koszulCochainTermIso C.a n).hom (P.cochain.hom.f (-(n : ℤ)) x)).val

open DerivedFormalization.Affine.NonpositiveCDGA in
abbrev evalMap : ordinary C.total.R ⟶ ordinary C.R := DerivedFormalization.Affine.NonpositiveCDGA.ordinaryMap
  (CommAlgCat.ofHom ((MvPolynomial.aeval C.f).restrictScalars k))

/-- In each degree the pullback arrow in the exterior diagram is precisely
the canonical left inclusion followed by the tensor comparison. -/
def tensorPull {T : Specs.DerivedFormalization.Affine.Tensor.ModuleTensor.{u,u} k}
    (S : CoproductModel T) (H : PolynomialResolution C.R C.r)
    (P : KoszulAlgebra C.R C.f) : Prop :=
  ∃ e : S.tensor H.koszul.base C.evalMap ≅ P.obj,
    S.inr H.koszul.base C.evalMap ≫ e.hom = P.base ∧
    (∀ i, e.hom.chainMap.f (-1)
      ((S.inl H.koszul.base C.evalMap).chainMap.f (-1) (H.koszul.generator i)) = P.generator i) ∧
    ∀ f : C.total.Arrow C C.ev, (∀ x, f.map (C.total.gen (C.extend x)) = C.gen x) →
      ∀ n x, f.map (C.total.image H.koszul n x) =
        C.image P n (((S.inl H.koszul.base C.evalMap) ≫ e.hom).chainMap.f (-(n : ℤ)) x)

def comparison {T : Specs.DerivedFormalization.Affine.Tensor.ModuleTensor.{u,u} k}
    (S : CoproductModel T) (F : PolynomialResolution (CommAlgCat.of k k) C.r) : Prop :=
  ∃ P : KoszulAlgebra C.R C.f, C.mult P ∧ P.WedgeDifferential ∧
    TensorComparison S F.koszul (polynomialMap (CommAlgCat.of k k) (_root_.AlgEquiv.refl) C.R C.f) P ∧
    (∃ H : PolynomialResolution C.R C.r,
      C.total.mult H.koszul ∧ C.tensorPull S H P) ∧
    (RingTheory.Sequence.IsRegular C.R C.a →
      DerivedFormalization.Affine.NonpositiveCDGA.IsQuasiIso P.augmentation ∧
      ∃ D : KoszulAlgebra (quotientAlg C.R C.f) (fun _ : Fin C.r => 0),
        TensorComparison S P (quotientMap C.R C.f) D ∧ ∀ i j, D.obj.complex.d i j = 0)

end Chart

/-- The two vertical maps are the resolved section pullbacks in the
multiplicative cochain coordinates of the tensor comparisons. -/
structure Diagram (D : Descent A) where
  pull : ∀ i, (A.c i).total.Arrow (A.c i) (A.c i).ev
  pull_gen : ∀ i x, (pull i).map ((A.c i).total.gen ((A.c i).extend x)) = (A.c i).gen x
  poly : ∀ {i j}, A.U j ≤ A.U i → ((A.c i).total.R →+* (A.c j).total.R)
  constants : ∀ {i j} (h : A.U j ≤ A.U i) a,
    poly h (MvPolynomial.C a) = MvPolynomial.C (A.ρ h a)
  linear_vars : ∀ {i j} (h : A.U j ≤ A.U i) x,
    poly h ((A.c i).total.form ((A.c i).extend x)) =
      (A.c j).total.form ((A.c j).extend (A.v h x))
  zero : ∀ {i j} (h : A.U j ≤ A.U i) p,
    (A.c j).origin (poly h p) = A.ρ h ((A.c i).origin p)
  eval_eq : ∀ {i j} (h : A.U j ≤ A.U i) p,
    (A.c j).ev (poly h p) = A.ρ h ((A.c i).ev p)
  lift : ∀ {i j} (h : A.U j ≤ A.U i), (A.c i).total.Arrow (A.c j).total (poly h)
  lift_gen : ∀ {i j} (h : A.U j ≤ A.U i) x,
    (lift h).map ((A.c i).total.gen ((A.c i).extend x)) =
      (A.c j).total.gen ((A.c j).extend (A.v h x))
  square : ∀ {i j} (h : A.U j ≤ A.U i) z,
    (pull j).map ((lift h).map z) = D.map h ((pull i).map z)
  lift_id : ∀ i z, (lift (i:=i) (j:=i) le_rfl).map z = z
  lift_comp : ∀ {i j l} (h : A.U j ≤ A.U i) (g : A.U l ≤ A.U j) z,
    (lift g).map ((lift h).map z) = (lift (g.trans h)).map z

/-- A local frame of E including its coordinates on smaller opens. -/
structure Frame {Y : Scheme.{u}} (E : Y.Modules) where
  U : Y.Opens
  affine : IsAffineOpen U
  r : ℕ
  e : ∀ {V}, V ≤ U → (Γ(E, V) ≃ₗ[Γ(Y, V)] (Fin r → Γ(Y, V)))
  nat : ∀ {V W} (h : V ≤ U) (g : W ≤ V) x a,
    e (g.trans h) (E.presheaf.map (homOfLE g).op x) a =
      Y.presheaf.map (homOfLE g).op (e h x a)

def Frame.values {Y : Scheme.{u}} {E : Y.Modules} (i : Frame E) (s : Γ(E, ⊤)) :=
  i.e le_rfl (E.presheaf.map (homOfLE (show i.U ≤ ⊤ from le_top)).op s)

def LocalRegular (E : X.left.Modules) (s : Γ(E, ⊤)) : Prop :=
  ∀ x : X.left, ∃ i : Frame E, x ∈ i.U ∧
    (RingTheory.Sequence.IsRegular Γ(X.left, i.U) (List.ofFn (i.values s)) ∨
     listIdeal (List.ofFn (i.values s)) = ⊤)

def Realizes (E : X.left.Modules) (s : Γ(E, ⊤)) : Prop :=
  (∃ d : ∀ i, (A.c i).V ≃ Module.Dual Γ(X.left, A.U i) Γ(E, A.U i),
    (∀ i x y, d i (x + y) = d i x + d i y) ∧
    (∀ i a x, d i (a • x) = A.coord i a • d i x) ∧
    (∀ i x, d i x (E.presheaf.map (homOfLE le_top).op s) = A.coord i ((A.c i).form x)) ∧
    ∀ {i j} (h : A.U j ≤ A.U i) x y,
      d j (A.v h x) (E.presheaf.map (homOfLE h).op y) =
        X.left.presheaf.map (homOfLE h).op (d i x y)) ∧
  (LocalRegular (X:=X) E s → Locally A regular)

namespace Specs
def globalModel : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k],
  ∃ (T : Specs.DerivedFormalization.Affine.Tensor.ModuleTensor.{u,u} k)
    (S : CoproductModel T) (F : ∀ r, PolynomialResolution (CommAlgCat.of k k) r),
    ∀ (X : SchemeOverRing k),
      (∀ (E : X.left.Modules), IsFiniteLocallyFree E → ∀ s : Γ(E, ⊤),
        ∃ A : Atlas X, Realizes A E s) ∧
      ∀ A : Atlas X,
      (∃ D : Descent A, Nonempty (Diagram A D)) ∧
      (∀ i, (A.c i).comparison S (F (A.c i).r) ∧
        (A.c i).truncation ∧ (A.c i).restriction) ∧
      (Locally A regular → Locally A fun C => QuasiIso (koszulCochainAugmentation C.a))
end Specs
end GeoVolumeTwo.DgZero
