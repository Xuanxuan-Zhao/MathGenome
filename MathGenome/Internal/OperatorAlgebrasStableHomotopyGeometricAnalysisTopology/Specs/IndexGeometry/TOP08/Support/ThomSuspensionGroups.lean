import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThomFamilies

noncomputable section
open JointGeometry.Spectra.Specs IndexGeometry.TOP05 CategoryTheory
open scoped unitInterval
namespace IndexGeometry.TOP08.ThomSuspensionSpec
open ThomFamily
universe u
variable {A B X Y : TopCat.{u}} {p : C(A,X)} {q : C(B,Y)}

def stage (p : C(A,X)) : ℕ → BasedSpace.{u}
  | 0 => space p
  | j+1 => suspension (stage p j)

def act (s : Square p q) : ∀ j, BasedMap (stage p j) (stage q j)
  | 0 => s.map
  | j+1 => suspMap (act s j)

def family (p : C(A,X)) : ℕ → Sectioned X
  | 0 => fibreCone p
  | j+1 => (family p j).suspend

/-- The new interval is outermost at each step. -/
structure Models (p : C(A,X)) where
  e : ∀ j, (family p j).reduced ≃ₜ stage p j
  point : ∀ j, e j (family p j).reduced.point = (stage p j).point
  center : ∀ x, e 0 ((fibreCone p).collapse (centre p x)) = coneInclusion (plusMap p) (.inl x)
  radial : ∀ t a, e 0 ((fibreCone p).collapse (radius p (t,a))) =
    coneCylinder (plusMap p) (t,.inl a)
  step : ∀ j t z, e (j+1) ((family p j).suspend.collapse ((family p j).latitude (t,z))) =
    suspMk _ t (e j ((family p j).collapse z))

def Models.map (m : Models p) (j : ℕ) : BasedMap (family p j).reduced (stage p j) :=
  ⟨⟨m.e j,(m.e j).continuous⟩,m.point j⟩

structure System where
  step : ∀ {A X : TopCat.{u}} (p : C(A,X)) (j : ℕ) (n : ℤ),
    R (stage p (j+1)) (n+1) ≅ R (stage p j) n
  natural : ∀ {A B X Y : TopCat.{u}} {p : C(A,X)} {q : C(B,Y)}
    (s : Square p q) j n, push (act s (j+1)) (n+1) ≫ (step q j n).hom =
      (step p j n).hom ≫ push (act s j) n

def shift (D : System.{u}) (p : C(A,X)) (n : ℤ) :
    ∀ j : ℕ, R (stage p j) (n+j) ≅ R (space p) n
  | 0 => eqToIso (congrArg (R (space p)) (by simp : n + (↑(0 : ℕ) : ℤ) = n))
  | j+1 => eqToIso (congrArg (R (stage p (j+1)))
      (show n + ((j+1 : ℕ) : ℤ) = n+j+1 by omega)) ≪≫
      D.step p j (n+j) ≪≫ shift D p n j

def suspensionGroups : Prop :=
  ∃ D : System.{u}, (∀ {A B X Y : TopCat.{u}} {p : C(A,X)} {q : C(B,Y)}
    (s : Square p q) (j : ℕ) (n : ℤ), push (act s j) (n+j) ≫ (shift D q n j).hom =
      (shift D p n j).hom ≫ push s.map n) ∧
    (ThomFamilySpec.quotientCone.{u} → ThomFamilySpec.quotientSuspension.{u} →
      ∀ {A X : TopCat.{u}} (p : C(A,X)), ∃ m : Models p, ∀ j n,
        IsIso (push (m.map j) (n+j) ≫ (shift D p n j).hom))

abbrev Thom (k : ℕ) := ∀ (P : Oriented.{u} k) (i : ℤ), R (space P.proj) (i+k) ≅ H P.base i

def positive {k : ℕ} (P Q : Oriented.{u} k) (s : Square P.proj Q.proj) :=
  ∀ x, push (OnFibre s x).map k ≫ (Q.orientation.localIso (s.base x)).hom =
    (P.orientation.localIso x).hom

def orientedShift (D : System.{u}) {k : ℕ} (P : Oriented.{u} k) (x : P.base) (j : ℕ) :=
  shift D (atPoint P.proj x) k j ≪≫ P.orientation.localIso x

/-- Rank k+j in left-associated integer degrees. For oriented stable collapses
restrict to even k and even j, keeping the order on both sides. -/
def stabilizedComparison : Prop :=
  ThomFamilySpec.thom.{u} →
  ∀ D : System.{u}, ∀ k : ℕ, ∃ T : Thom.{u} k, ∀ j : ℕ,
    let U := fun (P : Oriented.{u} k) (i : ℤ) => shift D P.proj (i+k) j ≪≫ T P i
    (∀ (P : Oriented.{u} k) (x : P.base),
      push (act (includePoint P.proj x) j) (0 + (k : ℤ) + j) ≫ (U P 0).hom =
        eqToHom (congrArg (R (stage (atPoint P.proj x) j))
          (show 0 + (k : ℤ) + j = k + (j : ℤ) by simp)) ≫
        (orientedShift D P x j).hom ≫ forward (includePoint P.proj x).base 0) ∧
    (∀ (P Q : Oriented.{u} k) (s : Square P.proj Q.proj), positive P Q s →
      (∀ x, push (act (OnFibre s x) j) ((k : ℤ)+j) ≫
        (orientedShift D Q (s.base x) j).hom = (orientedShift D P x j).hom) ∧
      ∀ i : ℤ, push (act s j) (i+k+j) ≫ (U Q i).hom = (U P i).hom ≫ forward s.base i) ∧
    ∀ (P : Oriented.{u} k) (x y : P.base) (v : Square (atPoint P.proj x) (atPoint P.proj y)),
      push v.map k ≫ (P.orientation.localIso y).hom = (P.orientation.localIso x).hom →
      push (act v j) ((k : ℤ)+j) ≫ (orientedShift D P y j).hom = (orientedShift D P x j).hom

end IndexGeometry.TOP08.ThomSuspensionSpec
