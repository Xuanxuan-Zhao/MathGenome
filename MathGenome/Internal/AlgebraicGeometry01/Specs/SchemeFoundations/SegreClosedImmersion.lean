import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RepresentableProjectivePoints
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.SegreClosedImmersion

open RelativeProjectiveSpace RepresentableProjectivePoints
open _root_.SchemeFoundations.LineBundleSpecs

noncomputable section

def dimension (m n : ℕ) : ℕ := (m + 1) * (n + 1) - 1

abbrev Row (m : ℕ) := Fin (m + 1)
abbrev Col (n : ℕ) := Fin (n + 1)

def index (m n : ℕ) : Row m × Col n ≃ Fin (dimension m n + 1) :=
  finProdFinEquiv.trans (finCongr (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))))

abbrev ChartIndex {m n : ℕ} (p : Row m × Col n) :=
  ULift.{u} (CoordinateIndices (index m n p))

abbrev ProductIndex {m n : ℕ} (p : Row m × Col n) :=
  ULift.{u} (CoordinateIndices p.1) ⊕ ULift.{u} (CoordinateIndices p.2)

variable {m n : ℕ} (p : Row m × Col n)
variable (A : Type u) [CommRing A]

def z (q : Row m × Col n) : MvPolynomial (ChartIndex.{u} p) A :=
  if h : index m n q = index m n p then 1 else X (ULift.up ⟨index m n q, h⟩)

def x (i : Row m) : MvPolynomial (ProductIndex.{u} p) A :=
  if h : i = p.1 then 1 else X (.inl (ULift.up ⟨i, h⟩))

def y (j : Col n) : MvPolynomial (ProductIndex.{u} p) A :=
  if h : j = p.2 then 1 else X (.inr (ULift.up ⟨j, h⟩))

def chartHom : MvPolynomial (ChartIndex.{u} p) A →ₐ[A]
    MvPolynomial (ProductIndex.{u} p) A :=
  aeval fun k => x p A ((index m n).symm k.down.val).1 *
    y p A ((index m n).symm k.down.val).2

def pivotIdeal : Ideal (MvPolynomial (ChartIndex.{u} p) A) :=
  Ideal.span (Set.range fun q : Row m × Col n =>
    z p A q - z p A (q.1, p.2) * z p A (p.1, q.2))

def minorsIdeal : Ideal (MvPolynomial (ChartIndex.{u} p) A) :=
  Ideal.span (Set.range fun q : (Row m × Col n) × (Row m × Col n) =>
    z p A q.1 * z p A q.2 - z p A (q.1.1, q.2.2) * z p A (q.2.1, q.1.2))

def ChartAlgebraStatement : Prop :=
  ∀ {m n : ℕ} (p : Row m × Col n) (A : Type u) [CommRing A],
    (∀ q, chartHom p A (z p A q) = x p A q.1 * y p A q.2) ∧
    Function.Surjective (chartHom p A) ∧
    RingHom.ker (chartHom p A).toRingHom = pivotIdeal p A ∧
    pivotIdeal p A = minorsIdeal p A

variable {S : Scheme.{u}}

abbrev product (S : Scheme.{u}) (m n : ℕ) : Over S :=
  Over.mk (pullback.fst (projectiveSpace S m).hom (projectiveSpace S n).hom ≫
    (projectiveSpace S m).hom)

abbrev pr₁ (S : Scheme.{u}) (m n : ℕ) : (product S m n).left ⟶ (projectiveSpace S m).left :=
  pullback.fst _ _

abbrev pr₂ (S : Scheme.{u}) (m n : ℕ) : (product S m n).left ⟶ (projectiveSpace S n).left :=
  pullback.snd _ _

variable (C : StandardCharts S m) (D : StandardCharts S n)
variable (E : StandardCharts S (dimension m n))

def productOpen : (product S m n).left.Opens :=
  pr₁ S m n ⁻¹ᵁ C.opens p.1 ⊓ pr₂ S m n ⁻¹ᵁ D.opens p.2

/-- The product chart and the pullback of every ratio on that chart. -/
def HasSegreCharts (f : product S m n ⟶ projectiveSpace S (dimension m n)) : Prop :=
  ∀ p : Row m × Col n, ∃ h : productOpen p C D = f.left ⁻¹ᵁ E.opens (index m n p),
    ∀ q : Row m × Col n,
      f.left.appLE (E.opens (index m n p)) (productOpen p C D) h.le
          (E.coord (index m n p) (index m n q)) =
        (pr₁ S m n).appLE (C.opens p.1) (productOpen p C D) inf_le_left (C.coord p.1 q.1) *
        (pr₂ S m n).appLE (D.opens p.2) (productOpen p C D) inf_le_right (D.coord p.2 q.2)

def IsProductTuple (a : Tuple (projectiveSpace S m).left m)
    (b : Tuple (projectiveSpace S n).left n)
    (c : Tuple (product S m n).left (dimension m n)) : Prop :=
  let L := (Scheme.Modules.pullback (pr₁ S m n)).obj a.line.val
  let M := (Scheme.Modules.pullback (pr₂ S m n)).obj b.line.val
  ∃ e : tensor L M ≅ c.line.val,
    ∀ q : Row m × Col n, e.hom.app ⊤
      (tensorSection L M ⊤ (pullSection (pr₁ S m n) (a.sectionAt q.1))
        (pullSection (pr₂ S m n) (b.sectionAt q.2))) =
      c.sectionAt (index m n q)

def ConstructionStatement : Prop :=
  ∀ {S : Scheme.{u}} {m n : ℕ} (C : StandardCharts S m) (D : StandardCharts S n)
    (E : StandardCharts S (dimension m n)),
    ∃ (a : Tuple (projectiveSpace S m).left m) (b : Tuple (projectiveSpace S n).left n)
      (c : Tuple (product S m n).left (dimension m n))
      (f : product S m n ⟶ projectiveSpace S (dimension m n)),
      IsUniversal C a ∧ IsUniversal D b ∧ IsProductTuple a b c ∧
      HasChartCoordinates E c f ∧ HasSegreCharts C D E f

/-- The restriction to any standard chart over an affine base is the spectrum
of the polynomial substitution. The coordinates identify the affine models. -/
def AffineChartStatement : Prop :=
  ∀ (A : CommRingCat.{u}) {m n : ℕ} (C : StandardCharts (Spec A) m)
    (D : StandardCharts (Spec A) n) (E : StandardCharts (Spec A) (dimension m n))
    (f : product (Spec A) m n ⟶ projectiveSpace (Spec A) (dimension m n)),
    HasSegreCharts C D E f →
    ∀ p : Row m × Col n,
      ∃ (h : productOpen p C D = f.left ⁻¹ᵁ E.opens (index m n p))
        (e : (E.opens (index m n p)).toScheme ≅ Spec (.of (MvPolynomial (ChartIndex.{u} p) A)))
        (d : (productOpen p C D).toScheme ≅ Spec (.of (MvPolynomial (ProductIndex.{u} p) A))),
        f.left.resLE _ _ h.le ≫ e.hom = d.hom ≫ Spec.map (CommRingCat.ofHom (chartHom p A).toRingHom) ∧
        (∀ q, (e.inv.appTop ((E.opens (index m n p)).topIso.inv
            (E.coord (index m n p) (index m n q)))) = (Scheme.ΓSpecIso _).inv (z p A q)) ∧
        (∀ i, d.inv.appTop ((productOpen p C D).topIso.inv
            ((pr₁ (Spec A) m n).appLE _ _ inf_le_left (C.coord p.1 i))) =
          (Scheme.ΓSpecIso _).inv (x p A i)) ∧
        (∀ j, d.inv.appTop ((productOpen p C D).topIso.inv
            ((pr₂ (Spec A) m n).appLE _ _ inf_le_right (D.coord p.2 j))) =
          (Scheme.ΓSpecIso _).inv (y p A j)) ∧
        (∀ hAff : IsAffineOpen (E.opens (index m n p)),
          f.left.ker.ideal ⟨_, hAff⟩ = (minorsIdeal p A).map
            (((Scheme.ΓSpecIso _).inv ≫ e.hom.appTop ≫
              (E.opens (index m n p)).topIso.hom).hom))

def ClosedImmersionStatement : Prop :=
  ∀ {S : Scheme.{u}} {m n : ℕ} (C : StandardCharts S m) (D : StandardCharts S n)
    (E : StandardCharts S (dimension m n))
    (f : product S m n ⟶ projectiveSpace S (dimension m n)),
    HasSegreCharts C D E f → IsClosedImmersion f.left

def IsChartComparison {T : Scheme.{u}} {r : ℕ} (b : T ⟶ S)
    (F : StandardCharts S r) (G : StandardCharts T r)
    (g : (projectiveSpace T r).left ⟶ (projectiveSpace S r).left) : Prop :=
  IsPullback g (projectiveSpace T r).hom (projectiveSpace S r).hom b ∧
    ∀ i, ∃ h : G.opens i = g ⁻¹ᵁ F.opens i,
      ∀ k, g.appLE (F.opens i) (G.opens i) h.le (F.coord i k) = G.coord i k

/-- The canonical projective-space comparisons carry the Segre map over a
new base to the pullback of the original Segre map over the old target. -/
def BaseChangeStatement : Prop :=
  ∀ {S T : Scheme.{u}} (b : T ⟶ S) {m n : ℕ}
    (C : StandardCharts S m) (D : StandardCharts S n) (E : StandardCharts S (dimension m n))
    (C' : StandardCharts T m) (D' : StandardCharts T n) (E' : StandardCharts T (dimension m n))
    (f : product S m n ⟶ projectiveSpace S (dimension m n))
    (f' : product T m n ⟶ projectiveSpace T (dimension m n)),
    HasSegreCharts C D E f → HasSegreCharts C' D' E' f' →
    ∃ (g₁ : (projectiveSpace T m).left ⟶ (projectiveSpace S m).left)
      (g₂ : (projectiveSpace T n).left ⟶ (projectiveSpace S n).left)
      (g₃ : (projectiveSpace T (dimension m n)).left ⟶ (projectiveSpace S (dimension m n)).left)
      (g : (product T m n).left ⟶ (product S m n).left),
      IsChartComparison b C C' g₁ ∧ IsChartComparison b D D' g₂ ∧ IsChartComparison b E E' g₃ ∧
      g ≫ pr₁ S m n = pr₁ T m n ≫ g₁ ∧
      g ≫ pr₂ S m n = pr₂ T m n ≫ g₂ ∧ IsPullback g f'.left f.left g₃

/-- The kernel sheaf gives the closed image and restricts to the dehomogenized
minor ideal on every standard chart over an affine open of the base. -/
def ImageStatement : Prop :=
  ∀ {S : Scheme.{u}} {m n : ℕ} (C : StandardCharts S m) (D : StandardCharts S n)
    (E : StandardCharts S (dimension m n))
    (f : product S m n ⟶ projectiveSpace S (dimension m n)), HasSegreCharts C D E f →
    (∃ e : (product S m n).left ≅ f.left.ker.subscheme, e.hom ≫ f.left.ker.subschemeι = f.left) ∧
    ∀ (A : CommRingCat.{u}) (b : Spec A ⟶ S) [IsOpenImmersion b]
      (C' : StandardCharts (Spec A) m) (D' : StandardCharts (Spec A) n)
      (E' : StandardCharts (Spec A) (dimension m n)),
      ∃ (f' : product (Spec A) m n ⟶ projectiveSpace (Spec A) (dimension m n))
        (g : (product (Spec A) m n).left ⟶ (product S m n).left)
        (t : (projectiveSpace (Spec A) (dimension m n)).left ⟶ (projectiveSpace S (dimension m n)).left)
        (ht : IsOpenImmersion t),
        HasSegreCharts C' D' E' f' ∧ IsChartComparison b E E' t ∧ IsPullback g f'.left f.left t ∧
        ∀ p : Row m × Col n,
          letI := ht
          let U := E'.opens (index m n p)
          ∃ (hU : IsAffineOpen U)
            (e : U.toScheme ≅ Spec (.of (MvPolynomial (ChartIndex.{u} p) A))),
            (∀ q, e.inv.appTop (U.topIso.inv (E'.coord (index m n p) (index m n q))) =
                (Scheme.ΓSpecIso _).inv (z p A q)) ∧
            (f.left.ker.ideal ⟨t ''ᵁ U, hU.image_of_isOpenImmersion t⟩).comap
                (t.appIso U).inv.hom =
              (minorsIdeal p A).map (((Scheme.ΓSpecIso _).inv ≫ e.hom.appTop ≫ U.topIso.hom).hom)

end

end Specs.SchemeFoundations.SegreClosedImmersion
