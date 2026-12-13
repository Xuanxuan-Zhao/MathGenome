import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopSpencer
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SpencerHomComparison
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Filter Topology
namespace GeoVolumeTwo.HorizontalComparison
open Analytification Differential AnalyticD Spencer SpencerHomComparison
set_option backward.isDefEq.respectTransparency false

abbrev Coord (n : ℕ) := Fin n → ℂ

/-- Linear initial value problem with holomorphic parameters and initial values. -/
def Transport : Prop :=
  ∀ (m r : ℕ) (p : Coord m) (t : ℂ)
    (A : Coord m × ℂ → Coord r →L[ℂ] Coord r) (g : Coord m → Coord r),
    AnalyticAt ℂ A (p,t) → AnalyticAt ℂ g p →
    ∃ f : Coord m × ℂ → Coord r, AnalyticAt ℂ f (p,t) ∧
      (∀ᶠ y in 𝓝 p, f (y,t) = g y) ∧
      ∀ᶠ z in 𝓝 (p,t), HasDerivAt (fun s => f (z.1,s)) (A z (f z)) z.2

def Poincare : Prop :=
  ∀ (n : ℕ) (p : Coord n),
    (∀ f : Coord n → ℂ, AnalyticAt ℂ f p →
      (∀ᶠ z in 𝓝 p, fderiv ℂ f z = 0) → ∀ᶠ z in 𝓝 p, f z = f p) ∧
    ∀ (q : ℕ) (w : Coord n → Coord n [⋀^Fin (q+1)]→L[ℂ] ℂ),
      AnalyticAt ℂ w p → (∀ᶠ z in 𝓝 p, extDeriv w z = 0) →
      ∃ v : Coord n → Coord n [⋀^Fin q]→L[ℂ] ℂ, AnalyticAt ℂ v p ∧
        ∀ᶠ z in 𝓝 p, extDeriv v z = w z

variable {T : TopCat.{0}} {O : Functions T} {E : OModule O}

def Parallel (c : Connection E) (U : Opens T) (s : Sec E.F U) : Prop :=
  ∀ V (h : V ≤ U) (P : Operator O V), VectorField P →
    c.nabla P (restrict E.F h s) = 0

def Framed (c : Connection E) : Prop :=
  ∀ x : T, ∃ U : Opens T, x ∈ U ∧ ∃ r : ℕ, ∃ b : Fin r → Sec E.F U,
    (∀ i, Parallel c U (b i)) ∧ ∀ V (h : V ≤ U),
      Function.Bijective (fun a : Fin r → Sec O.F V =>
        ∑ i, E.mul (a i) (restrict E.F h (b i)))

def Frames : Prop :=
  ∀ (X : Space) [Fact (good X)], SmoothVariety X →
    ∀ (B : AnalyticFunctor) (O : Functions (An X)), Holomorphic X B O →
    ∀ E : OModule O, Bundle E → ∀ c : Connection E, Flat c → Framed c

variable {A M : DModule O}

/-- Interface for the internal dual. The pairing is evaluated pointwise,
with values in locally constant complex functions. -/
abbrev Func (H : Sh T) (U : Opens T) :=
  ∀ W : Set.Iic U, Sec H W.val →ₗ[ℂ] (W.val → ℂ)

def Functional (H : Sh T) (U : Opens T) (f : Func H U) : Prop :=
  ∀ V (h : V ≤ U) (s : Sec H V), IsLocallyConstant (f ⟨V,h⟩ s) ∧
    ∀ W (k : W ≤ V) (x : W), f ⟨W,k.trans h⟩ (restrict H k s) x =
      f ⟨V,h⟩ s ⟨x.val,k x.property⟩

def Duality (H : Represents A M) (L : Represents M A) (i : A.F ≅ O.F) : Prop :=
  ∃ e : ∀ U, Sec L.F U →ₗ[ℂ] Func H.F U,
    (∀ U, Function.Injective (e U)) ∧
    (∀ U f, f ∈ Set.range (e U) ↔ Functional H.F U f) ∧
    ∀ U s (W : Set.Iic U) t,
      e U s W t = O.ev W.val (i.hom.hom.app (op W.val)
        (L.e U s W (H.e W.val t ⟨W.val, show W.val ≤ W.val from le_rfl⟩
          (i.inv.hom.app (op W.val) (O.one W.val)))))

def SectionsComparison (A M : DModule O) (c : Connection M.toOModule)
    (H : Represents A M) (L : Represents M A) : Prop :=
  LocalSystem H.F ∧ LocalSystem L.F ∧
  ∃ i : A.F ≅ O.F, (∀ {U} (P : Operator O U), DifferentialOperator P →
    ∀ s : Sec A.F U, i.hom.hom.app (op U) (A.act P s) =
      P ⟨U,show U ≤ U from le_rfl⟩ (i.hom.hom.app (op U) s)) ∧
    Duality H L i ∧ ∃ j : H.F ⟶ M.F, Mono j ∧
      (∀ U s, j.hom.app (op U) s = H.e U s ⟨U,show U ≤ U from le_rfl⟩
        (i.inv.hom.app (op U) (O.one U))) ∧
      ∀ U s, s ∈ Set.range (j.hom.app (op U)) ↔ Parallel c U s

abbrev single (F : Sh T) := (CochainComplex.singleFunctor (Sh T) 0).obj F
abbrev atZero (F : Sh T) :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 F).inv
abbrev shift (n : ℕ) (F : Sh T) := (DerivedCategory.Q.obj (single F))⟦(n : ℤ)⟧

/-- Canonical comparison, simultaneous for all injective resolutions. On
sections it is postcomposition with the augmentation. -/
structure Model (A : DModule O) (R : Resolution M) where
  C : CochainComplex (Sh T) ℤ
  e : ∀ i, Represents A (R.term i)
  ident : ∀ i, C.X i ≅ (e i).F
  diff : ∀ i j U s (W : Set.Iic U) t,
    (e j).e U ((ident j).hom.hom.app (op U) ((C.d i j).hom.app (op U) s)) W t =
      ((R.iso i).inv ≫ R.I.d i j ≫ (R.iso j).hom).hom.app (op W.val)
        ((e i).e U ((ident i).hom.hom.app (op U) s) W t)

abbrev aug (R : Resolution M) := atZero M.F ≫ R.aug.f 0 ≫ (R.iso 0).hom

def Canonical (H : Represents A M) {R : Resolution M} (K : Model A R)
    (u : single H.F ⟶ K.C) : Prop :=
  ∀ U s (W : Set.Iic U) t,
    (K.e 0).e U ((atZero H.F ≫ u.f 0 ≫ (K.ident 0).hom).hom.app (op U) s) W t =
      (aug R).hom.app (op W.val) (H.e U s W t)

def Computes (H : Represents A M) : Prop :=
  ∀ R : Resolution M, ∃ K : Model A R, HomComplex A R K.C ∧
    ∃ u : single H.F ⟶ K.C, Canonical H K u ∧ QuasiIso u

/-- The comparison square for precomposition and postcomposition.
Only the degree-zero component of the lift is needed. -/
def Naturality : Prop :=
  ∀ {T : TopCat.{0}} {O : Functions T} {A M A' M' : DModule O}
    (H : Represents A M) (H' : Represents A' M') {R : Resolution M} {R' : Resolution M'}
    (K : Model A R) (K' : Model A' R') (u : single H.F ⟶ K.C) (u' : single H'.F ⟶ K'.C),
    Canonical H K u → Canonical H' K' u' →
    ∀ (a : A'.F ⟶ A.F) (b : M.F ⟶ M'.F) (l : (R.term 0).F ⟶ (R'.term 0).F),
    aug R ≫ l = b ≫ aug R' →
    ∀ (f : H.F ⟶ H'.F) (g : K.C ⟶ K'.C),
    (∀ U s (W : Set.Iic U) t, H'.e U (f.hom.app (op U) s) W t =
      b.hom.app (op W.val) (H.e U s W (a.hom.app (op W.val) t))) →
    (∀ U s (W : Set.Iic U) t, (K'.e 0).e U
      ((g.f 0 ≫ (K'.ident 0).hom).hom.app (op U) s) W t =
      l.hom.app (op W.val) ((K.e 0).e U ((K.ident 0).hom.hom.app (op U) s) W
        (a.hom.app (op W.val) t))) →
    u ≫ g = (CochainComplex.singleFunctor (Sh T) 0).map f ≫ u'

def ComparisonAt (n : ℕ) (M : DModule O) : Prop :=
  ∃ (A : DModule O) (c : Connection M.toOModule) (H : Represents A M) (L : Represents M A),
    StructureModule A ∧ Induces M c ∧ Flat c ∧ Framed c ∧
    SectionsComparison A M c H L ∧ Computes H ∧ Computes L ∧
    ∀ P : D T, (DR n M P ↔ Nonempty (shift n H.F ≅ P)) ∧
      (Sol n M P ↔ Nonempty (shift n L.F ≅ P))

def AnalyticComparison : Prop :=
  ∀ (X : Space) [Fact (good X)] (n : ℕ), SmoothVariety X →
    SmoothOfRelativeDimension n X.hom → ∀ (B : AnalyticFunctor) (O : Functions (An X)),
    Holomorphic X B O → ∀ M : DModule O, Bundle M.toOModule → ComparisonAt n M

def AlgebraicComparison : Prop :=
  ∀ (X : Space) [Fact (good X)] (n : ℕ), SmoothVariety X →
    SmoothOfRelativeDimension n X.hom → ∀ A : LeftModule X, IsFiniteLocallyFree A.M →
    (∃ (O : Functions (An X)) (M : DModule O), Analytifies n A M) ∧
    ∀ (O : Functions (An X)) (M : DModule O), Analytifies n A M →
      Bundle M.toOModule ∧ ComparisonAt n M

end GeoVolumeTwo.HorizontalComparison
