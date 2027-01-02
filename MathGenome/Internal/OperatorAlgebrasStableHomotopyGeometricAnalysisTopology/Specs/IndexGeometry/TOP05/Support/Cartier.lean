import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Lazard
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

noncomputable section
namespace IndexGeometry.TOP05.Lazard.Cartier
universe u
open PowerSeries

def denominators (p : ℕ) : Submonoid Ring where
  carrier := {x | ∃ n : ℕ, p.Coprime n ∧ (n : Ring) = x}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨m,hm,rfl⟩ ⟨n,hn,rfl⟩
    exact ⟨m*n,hm.mul_right hn, Nat.cast_mul _ _⟩

def L (p : ℕ) := Localization (denominators p)
instance (p : ℕ) : CommRing (L p) := inferInstanceAs (CommRing (Localization (denominators p)))
instance (p : ℕ) : Algebra Ring (L p) := inferInstanceAs (Algebra Ring (Localization (denominators p)))
instance (p : ℕ) : IsLocalization (denominators p) (L p) :=
  inferInstanceAs (IsLocalization (denominators p) (Localization (denominators p)))
def law (p : ℕ) := MvPowerSeries.map (algebraMap Ring (L p)) universalSeries

variable {A : Type u} [CommRing A]
def localAt (p : ℕ) (A : Type u) [CommRing A] := ∀ n : ℕ, p.Coprime n → IsUnit (n : A)

def plus (F : Binary A) (x y : PowerSeries A) : PowerSeries A :=
  MvPowerSeries.subst ![x,y] F

def fold (F : Binary A) (x : ℕ → PowerSeries A) : ℕ → PowerSeries A
  | 0 => 0
  | n+1 => plus F (fold F x n) (x n)

/-- The q-fold multiple of b equals the sum of the rotations of a
in the cyclotomic extension. -/
def rootEquation (F : Binary A) (q : ℕ) (a b : PowerSeries A) : Prop :=
  let B := AdjoinRoot (Polynomial.cyclotomic q A)
  let i := algebraMap A B
  let z := AdjoinRoot.root (Polynomial.cyclotomic q A)
  let G := MvPowerSeries.map i F
  fold G (fun _ => map i b) q =
    fold G (fun j => (map i a).subst ((z^j) • (X : PowerSeries B))) q

structure Data (p : ℕ) where
  chart : L p →+* Coordinates ℚ
  avg : ℕ → PowerSeries (L p)
  g : PowerSeries (L p)
  f : PowerSeries (L p)
  e : L p →+* L p

variable {p : ℕ}
def typical (D : Data p) (h : L p →+* A) :=
  ∀ q : ℕ, q.Prime → q ≠ p → map h (D.avg q) = 0

def part (D : Data p) (sign : ℤ) (N : ℕ) :=
  fold (law p) (fun q => if p.Coprime q ∧ ArithmeticFunction.moebius q = sign
    then D.avg q else 0) (N+1)

def retained (p : ℕ) : PowerSeries (Coordinates ℚ) := by
  classical
  exact mk fun n => if ∃ i : ℕ, n = p^i then coeff n logarithm else 0

structure Construction (D : Data p) : Prop where
  chart_inj : Function.Injective D.chart
  chart_spec : IsLogChart (D.chart.comp (algebraMap Ring (L p)))
  avg_one : D.avg 1 = X
  order : ∀ q, p.Coprime q → ∀ n < q, coeff n (D.avg q) = 0
  roots : ∀ q r, p.Coprime q → p.Coprime r → Nat.Coprime q r →
    rootEquation (law p) q (D.avg r) (D.avg (q*r))
  log_avg : ∀ q, p.Coprime q → ∀ n, coeff n (logarithm.subst (map D.chart (D.avg q))) =
    if q ∣ n then coeff n logarithm else 0
  /-- Move the negative summands to the left in the formal group. -/
  mobius : ∀ n N : ℕ, n ≤ N →
    coeff n (plus (law p) D.g (part D (-1) N)) = coeff n (part D 1 N)
  zero_g : constantCoeff D.g = 0
  linear : coeff 1 D.g = 1
  zero_f : constantCoeff D.f = 0
  inverse_left : D.g.subst D.f = X
  inverse_right : D.f.subst D.g = X
  strict_iso : D.g.subst (MvPowerSeries.map D.e (law p)) =
    MvPowerSeries.subst ![D.g.subst (MvPowerSeries.X (0 : Fin 2)),
      D.g.subst (MvPowerSeries.X (1 : Fin 2))] (law p)
  log_g : logarithm.subst (map D.chart D.g) = retained p
  log_f : (retained p).subst (map D.chart D.f) = logarithm

structure Represents (D : Data p) : Prop where
  coprime : ∀ {A : Type u} [CommRing A] (h : L p →+* A) (q r : ℕ),
    p.Coprime q → p.Coprime r → q.Coprime r → map h (D.avg r) = 0 →
      map h (D.avg (q*r)) = 0
  identity : ∀ {A : Type u} [CommRing A] (h : L p →+* A), typical D h → map h D.g = X
  idem : D.e.comp D.e = D.e
  fixed : ∀ {A : Type u} [CommRing A] (h : L p →+* A), typical D h ↔ h.comp D.e = h
  factor : ∀ {A : Type u} [CommRing A] (h : L p →+* A),
    typical D h ↔ ∃! k : D.e.range →+* A, k.comp D.e.rangeRestrict = h
  classify : ∀ {A : Type u} [CommRing A], localAt p A → ∀ F : Binary A,
    IsLaw F ↔ ∃! h : L p →+* A, MvPowerSeries.map h (law p) = F

def cartierType : Prop := ∀ p : ℕ, p.Prime → ∃ D : Data p, Construction D ∧ Represents.{u} D
end IndexGeometry.TOP05.Lazard.Cartier
