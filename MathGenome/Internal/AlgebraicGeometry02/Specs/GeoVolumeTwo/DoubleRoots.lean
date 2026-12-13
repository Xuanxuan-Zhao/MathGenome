import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DoubleCharts
open IsLocalRing MvPowerSeries GeoVolumeTwo.DoubleCharts
universe u
noncomputable section
namespace GeoVolumeTwo.DoubleRoots
variable {k : Type u} [Field k]
local notation "t" => (X (0 : Fin 3) : S k)
local notation "x" => (X (1 : Fin 3) : S k)
local notation "z" => (X (2 : Fin 3) : S k)
local notation "m" => maximalIdeal (S k)

structure Cubic (k : Type u) where
  a : k
  b : k
  c : k
  d : k

def Cubic.eval (H : Cubic k) (p q : S k) :=
  C H.a*p^3 + C H.b*p^2*q + C H.c*p*q^2 + C H.d*q^3
def Cubic.nz (H : Cubic k) := H.a ≠ 0 ∨ H.b ≠ 0 ∨ H.c ≠ 0 ∨ H.d ≠ 0
def Jet (f : S k) (H : Cubic k) :=
  ∃ u ∈ m^2, f - z^2 - H.eval t x - z*u ∈ m^4

inductive Dir (k : Type u)
  | finite (r : k)
  | infinity

def center (H : Cubic k) : Dir k → Cubic k
  | .finite r => ⟨H.a+H.b*r+H.c*r^2+H.d*r^3, H.b+2*H.c*r+3*H.d*r^2, H.c+3*H.d*r,H.d⟩
  | .infinity => ⟨H.d,H.c,H.b,H.a⟩

def ChartAt (f g : S k) (i : Dir k) :=
  ∃ F : S k →ₐ[k] S k, F z = t*z ∧
    (match i with
    | .finite r => F t = t ∧ F x = t*(C r+x)
    | .infinity => F t = t*x ∧ F x = t) ∧ F f = t^2*g

def Shift (g h : S k) :=
  ∃ (r : k) (F : S k →ₐ[k] S k), F t = t ∧ F x = x ∧ F z = z+C r*t ∧ F g = h

def Normal (g : S k) :=
  ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsIntegrallyClosed R)
    (j : S k →+* R), j g = 0 ∧ j t ≠ 0 ∧ ¬ j t ∣ j z

def Step (f h : S k) (i : Dir k) :=
  ∃ g, ChartAt f g i ∧ Normal g ∧ Shift g h ∧ h - z^2 ∈ m^3

def Stable (i : ℕ → Dir k) := ∃ N, ∀ n ≥ N, i n ≠ .infinity

end GeoVolumeTwo.DoubleRoots
open GeoVolumeTwo.DoubleRoots
namespace Specs.GeoVolumeTwo.DoubleRoots
variable (k : Type u) [Field k]
local notation "t" => (X (0 : Fin 3) : S k)
local notation "x" => (X (1 : Fin 3) : S k)
local notation "z" => (X (2 : Fin 3) : S k)
local notation "m" => maximalIdeal (S k)

def normalChartAt : Prop := ∀ (g : S k), g ∈ m^2 →
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (j : S k →+* R),
    Function.Surjective j → RingHom.ker j = Ideal.span {g} → Normal g

def existenceAt : Prop := ∀ f : S k, f - z^2 ∈ m^3 → ∃ H, Jet f H

def restrictionAt : Prop := ∀ (f g : S k) (H : Cubic k) (i : Dir k),
  Jet f H → ChartAt f g i →
  (∃ U V : S k, g = z^2+t*((center H i).eval 1 x + z*U+t*V)) ∧
  (Normal g → H.nz) ∧ (g ∈ m^2 → (center H i).a = 0)

def normalizeAt : Prop := ∀ (g U V : S k) (H : Cubic k),
  g = z^2+t*(H.eval 1 x + z*U+t*V) → g ∈ m^2 →
  ∃ q : Quad k, Leading q g ∧ q.b = H.b ∧ q.d = 0 ∧ q.l = 1 ∧
    (q.square → H.b = 0 ∧ ∃ h, Shift g h ∧ h - z^2 ∈ m^3)

def transitionAt : Prop := ∀ (f h : S k) (H : Cubic k) (i : Dir k),
  Jet f H → Step f h i →
  H.nz ∧ (center H i).a = 0 ∧ (center H i).b = 0 ∧
  ∃ b c : k, Jet h ⟨c,b,(center H i).c,0⟩ ∧
    ((center H i).c = 0 → b = 0 →
      (∀ g, ChartAt h g .infinity → g - z^2 ∈ m^3 ∧ Jet g ⟨0,(center H i).d,0,0⟩) ∧
      (∀ w, Step h w .infinity → Jet w ⟨0,(center H i).d,0,0⟩))

def uniqueAt : Prop := ∀ (H : Cubic k), H.nz → ∀ i j,
  (center H i).a = 0 → (center H i).b = 0 →
  (center H j).a = 0 → (center H j).b = 0 → i = j

def tailAt : Prop := ∀ (f : ℕ → S k) (i : ℕ → Dir k),
  f 0 - z^2 ∈ m^3 → (∀ n, Step (f n) (f (n+1)) (i n)) → Stable i

def nonsquareTailAt [IsAlgClosed k] : Prop :=
  ∀ (q : ℕ → Quad k) (g : ℕ → S k) (i : ℕ → Dir k),
  ¬ (q 0).square → (∀ u v, (q 0).singular 0 u v → u = 0 ∧ v = 0) →
  (∀ n, match i n with
    | .infinity => ∃ u v, (q n).singular 0 u v ∧ (u ≠ 0 ∨ v ≠ 0)
    | .finite a => ∃ b, Transition (q n) a b (g n) ∧
        (q (n+1)).d = (q n).d ∧ (q (n+1)).e = (q n).e ∧ (q (n+1)).l = (q n).l) →
  ∀ n, i n ≠ .infinity
def normalChart : Prop := ∀ (k : Type u) [Field k], normalChartAt k
def existence : Prop := ∀ (k : Type u) [Field k], existenceAt k
def restriction : Prop := ∀ (k : Type u) [Field k], restrictionAt k
def normalize : Prop := ∀ (k : Type u) [Field k], normalizeAt k
def transition : Prop := ∀ (k : Type u) [Field k], transitionAt k
def unique : Prop := ∀ (k : Type u) [Field k], uniqueAt k
def tail : Prop := ∀ (k : Type u) [Field k], tailAt k
def nonsquareTail : Prop := ∀ (k : Type u) [Field k] [IsAlgClosed k], nonsquareTailAt k
end Specs.GeoVolumeTwo.DoubleRoots
