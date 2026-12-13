import Mathlib.RingTheory.Regular.Flat
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Koszul
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Koszul.RedundantGenerators
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Koszul.Resolution
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Topology.Sheaves.LocalPredicate

noncomputable section
open AlgebraicGeometry CategoryTheory AdvCommAlg.Koszul
open scoped TensorProduct
universe u
namespace GeoVolumeTwo.DgSelf
variable {A : Type u} [CommRing A] {I : Ideal A}

/-- Regular coordinates for the *given* ideal. -/
structure Frame (I : Ideal A) where
  a : List A
  reg : RingTheory.Sequence.IsRegular A a
  span : listIdeal a = I

abbrev Vec (a : List A) := Fin a.length → A
abbrev Reduced (F : Frame I) := (A ⧸ I) ⊗[A] Vec F.a
abbrev T (F : Frame I) (n : ℕ) := ⋀[A ⧸ I]^n (Reduced F)
abbrev C (I : Ideal A) (n : ℕ) := ⋀[A ⧸ I]^n I.Cotangent

def eqn (F : Frame I) (x : Vec F.a) : I :=
  ⟨listForm F.a x, F.span.le (listForm_mem F.a x)⟩

theorem canLift (F : Frame I) (r : I) : ∃ x, listForm F.a x = r.val := by
  change r.val ∈ LinearMap.range (listForm F.a)
  rw [listForm_range, F.span]
  exact r.property

def cycle (F : Frame I) (r : I) : Reduced F :=
  (1 : A ⧸ I) ⊗ₜ[A] (canLift F r).choose

/-- The connecting map computed by lifting a degree-one cycle, applying
the first Koszul differential, and reducing in I/I². -/
def Boundary (F : Frame I) (e : Reduced F ≃ₗ[A ⧸ I] I.Cotangent) : Prop :=
  ∀ x : Vec F.a, e ((1 : A ⧸ I) ⊗ₜ[A] x) = I.toCotangent (eqn F x)

def Graded (F : Frame I) (e : Reduced F ≃ₗ[A ⧸ I] I.Cotangent) : Prop :=
  (∀ n, Function.Bijective (exteriorPower.map n e.toLinearMap)) ∧
  (∀ p q (x : T F p) (y : T F q),
    exteriorPower.map (p+q) e.toLinearMap (exteriorPower.wedge _ _ p q x y) =
      exteriorPower.wedge _ _ p q (exteriorPower.map p e.toLinearMap x)
        (exteriorPower.map q e.toLinearMap y)) ∧
  ∀ n (r : Fin n → I), exteriorPower.map n e.toLinearMap
    (exteriorPower.ιMulti (A ⧸ I) n (cycle F ∘ r)) =
      exteriorPower.ιMulti (A ⧸ I) n (I.toCotangent ∘ r)

def calculation : Prop :=
  ∀ {A : Type u} [CommRing A] {I : Ideal A} (F : Frame I),
    Koszul.Resolution F.a ∧
    (∀ n, coefficientDifferential (A ⧸ I) F.a n = 0) ∧
    (∀ n, Nonempty (T F n ≃ₗ[A]
      ((quotientTorFunctor I n).obj (ModuleCat.of A (A ⧸ I))))) ∧
    (∀ p q (x : Koszul.Power F.a p) (y : Koszul.Power F.a q) (b c : A ⧸ I),
      exteriorPowerScalarEquiv (A ⧸ I) (p+q)
        ((b*c) ⊗ₜ[A] exteriorPower.wedge A _ p q x y) =
      exteriorPower.wedge (A ⧸ I) _ p q
        (exteriorPowerScalarEquiv (A ⧸ I) p (b ⊗ₜ[A] x))
        (exteriorPowerScalarEquiv (A ⧸ I) q (c ⊗ₜ[A] y))) ∧
    (∃! e, Boundary F e) ∧ ∀ e, Boundary F e → Graded F e

variable {Z X : Scheme.{u}} (i : Z ⟶ X)
abbrev J (z : Z) := RingHom.ker (i.stalkMap z).hom
abbrev Frames := ∀ z : Z, Frame (J i z)

/-- Local equations on affine neighbourhoods generating the ideal sheaf
at the points of Z. Only the equality at the chosen point is needed. -/
def localEquations : Prop :=
  ∀ z : Z, ∃ (U : X.Opens) (hz : i z ∈ U) (_ : IsAffineOpen U) (a : List Γ(X,U)),
    RingTheory.Sequence.IsRegular Γ(X,U) a ∧
      listIdeal (a.map (X.presheaf.germ U (i z) hz).hom) = J i z

def localization : Prop :=
  ∀ {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i],
    localEquations i → Nonempty (Frames i)

-- Sheaves on Z described by locally representable families of stalk elements.
-- A local expression is a sum of wedges with coefficients on a common
-- ambient neighbourhood. Each factor is a section vanishing on Z.
def expressions (M : ∀ z : Z, Type u) [∀ z, AddCommGroup (M z)]
    [∀ z, Module (_ ⧸ J i z) (M z)] (g : ∀ z, J i z → M z) (n : ℕ) :
    TopCat.PrelocalPredicate (X := Z.toTopCat) (fun z => ↥(⋀[_ ⧸ J i z]^n (M z))) where
  pred {U} s := ∃ (V : X.Opens) (h : ∀ z : U, i z.val ∈ V)
      (m : ℕ) (b : Fin m → Γ(X,V)) (r : Fin m → Fin n → Γ(X,V))
      (hr : ∀ (z : U) j k, X.presheaf.germ V (i z.val) (h z) (r j k) ∈ J i z.val),
    ∀ z : U, s z = ∑ j, Ideal.Quotient.mk (J i z.val)
      (X.presheaf.germ V (i z.val) (h z) (b j)) •
        exteriorPower.ιMulti (_ ⧸ J i z.val) n
          (fun k => g z.val ⟨X.presheaf.germ V (i z.val) (h z) (r j k), hr z j k⟩)
  res := by
    rintro U V f s ⟨W,h,m,b,r,hr,hs⟩
    exact ⟨W,fun z => h (f z),m,b,r,fun z => hr (f z),fun z => hs (f z)⟩

def torCharts (F : Frames i) := expressions i (fun z => Reduced (F z)) (fun z => cycle (F z))
def conormalCharts := expressions i (fun z => (J i z).Cotangent) (fun z => (J i z).toCotangent)

def torSheaf (F : Frames i) (n : ℕ) := TopCat.subsheafToTypes (torCharts i F n).sheafify
def conormalSheaf (n : ℕ) := TopCat.subsheafToTypes (conormalCharts i n).sheafify

def identification : Prop :=
  ∀ {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (F : Frames i),
    ∃ e : ∀ z, Reduced (F z) ≃ₗ[_ ⧸ J i z] (J i z).Cotangent,
      (∀ z, Boundary (F z) (e z) ∧ Graded (F z) (e z)) ∧
      ∀ n, ∃ φ : (torSheaf i F n).obj ≅ (conormalSheaf i n).obj,
        ∀ (U : Z.Opens) (s : (torSheaf i F n).obj.obj (.op U)) (z : U),
          (φ.hom.app (.op U) s).val z =
            exteriorPower.map n (e z.val).toLinearMap (s.val z)

/-- A regular affine presentation of the immersion on V. -/
structure Chart (V : X.Opens) where
  affine : IsAffineOpen V
  I : Ideal Γ(X,V)
  frame : Frame I
  ideal (z : Z) (h : i z ∈ V) :
    I.map (X.presheaf.germ V (i z) h).hom = J i z

variable {i} {V : X.Opens}
namespace Chart
variable (D : Chart i V)
abbrev B := Γ(X,V) ⧸ D.I
def send (z : Z) (h : i z ∈ V) (r : D.I) : J i z :=
  ⟨X.presheaf.germ V (i z) h r.val, D.ideal z h ▸
    Ideal.mem_map_of_mem (X.presheaf.germ V (i z) h).hom r.property⟩

def residue (z : Z) (h : i z ∈ V) : D.B →+* (_ ⧸ J i z) :=
  Ideal.quotientMap _ (X.presheaf.germ V (i z) h).hom
    (fun r hr => (D.send z h ⟨r,hr⟩).property)

/-- The scalar extension of the entire reduced Koszul term (zero differential). -/
abbrev Transport (F : Frames i) (z : Z) (h : i z ∈ V) (n : ℕ) :=
  letI := (D.residue z h).toAlgebra
  ((_ ⧸ J i z) ⊗[D.B] T D.frame n) ≃ₗ[_ ⧸ J i z] T (F z) n

def atPoint {F : Frames i} {z : Z} {h : i z ∈ V} {n : ℕ}
    (f : D.Transport F z h n) (x : T D.frame n) : T (F z) n :=
  letI := (D.residue z h).toAlgebra
  f ((1 : _ ⧸ J i z) ⊗ₜ[D.B] x)

def Compatible (F : Frames i) (z : Z) (h : i z ∈ V)
    (f : ∀ n, D.Transport F z h n) : Prop :=
  (∀ n (r : Fin n → D.I),
    D.atPoint (F := F) (f n) (exteriorPower.ιMulti D.B n (cycle D.frame ∘ r)) =
      exteriorPower.ιMulti (_ ⧸ J i z) n (cycle (F z) ∘ D.send z h ∘ r)) ∧
  ∀ p q (x : T D.frame p) (y : T D.frame q),
    D.atPoint (F := F) (f (p+q)) (exteriorPower.wedge D.B _ p q x y) =
      exteriorPower.wedge _ _ p q (D.atPoint (F := F) (f p) x) (D.atPoint (F := F) (f q) y)

/-- Local sections of the module associated to T on the chart, in the
scalar extended fibers. Allow arbitrary module elements with local coefficients.
Restriction just restricts families. -/
def associated (F : Frames i) (f : ∀ z h n, D.Transport F z h n) (n : ℕ)
    (U : Z.Opens) (hu : ∀ z : U, i z.val ∈ V) (s : ∀ z : U, T (F z.val) n) : Prop :=
  ∀ z : U, ∃ (W : Z.Opens) (_ : z.val ∈ W) (j : W ⟶ U)
    (P : X.Opens) (hp : ∀ w : W, i w.val ∈ P)
    (m : ℕ) (b : Fin m → Γ(X,P)) (x : Fin m → T D.frame n),
    ∀ w : W, s (j w) = ∑ k, Ideal.Quotient.mk (J i w.val)
      (X.presheaf.germ P (i w.val) (hp w) (b k)) •
        D.atPoint (F := F) (f w.val (hu (j w)) n) (x k)
end Chart

def comparison : Prop :=
  ∀ {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (F : Frames i)
    (V : X.Opens) (D : Chart i V),
    ∃ f : ∀ z h n, D.Transport F z h n,
      (∀ z h, D.Compatible F z h (f z h)) ∧
      ∀ n (U : Z.Opens) (hu : ∀ z : U, i z.val ∈ V) (s : ∀ z : U, T (F z.val) n),
        (torCharts i F n).sheafify.pred s ↔ D.associated F f n U hu s
end GeoVolumeTwo.DgSelf
