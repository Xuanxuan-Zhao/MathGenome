import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Transverse
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
namespace FourVolumes.EQ01.D01_01.Spec
open Spatial.Spec Transverse.Spec Filter Topology
open scoped ContDiff

abbrev Mat (N : ℕ) := Vec N →L[ℝ] Vec N
abbrev Word (n : ℕ) := List (Option (Fin n))
abbrev System (n N : ℕ) := List ((Chart n → Mat N) × Word n)
variable {n N : ℕ}

def flat (g : Space n → ℝ) (y : Chart n) : Chart n := (y.1,y.2 - g y.1)
def back (g : Space n → ℝ) (y : Chart n) : Chart n := (y.1,y.2 + g y.1)
def axis : Option (Fin n) → Chart n
| none => T n
| some i => X i

def partials (w : Word n) (u : Chart n → Vec N) :=
  w.foldr (fun i v => D (axis i) v) u

def act (u : Chart n → Vec N) (y : Chart n) : System n N → Vec N
| [] => 0
| (A,w)::P => A y (partials w u y) + act u y P

def coeff (r : ℕ∞ω) (y : Chart n) (m : ℕ) : System n N → Prop
| [] => True
| (A,w)::P => Reg r y A ∧ w.length ≤ m ∧ coeff r y m P

/-- Components of d(z-g(x)) in the original coordinates. -/
def nu (g : Space n → ℝ) : Option (Fin n) → Chart n → ℝ
| none => fun _ => 1
| some i => fun y => -D (e i) g y.1

def power (g : Space n → ℝ) : Word n → Chart n → ℝ
| [] => 1
| i::w => nu g i * power g w

/-- Principal coefficient with the common Fourier factor i^m removed. -/
def lead (g : Space n → ℝ) (m : ℕ) : System n N → Chart n → Mat N
| [] => 0
| (A,w)::P => (if w.length = m then power g w • (A ∘ back g) else 0) + lead g m P

inductive Expr (n N : ℕ)
| src (f : Chart n → Vec N)
| atom (l : ℕ) (w : List (Fin n))
| add (s t : Expr n N)
| app (A : Chart n → Mat N) (s : Expr n N)

def Valid (r : ℕ∞ω) (q : Chart n) (m : ℕ) : Expr n N → Prop
| .src f => Reg r q f
| .atom l w => l < m ∧ w.length + l ≤ m
| .add s t => Valid r q m s ∧ Valid r q m t
| .app A s => Reg r q A ∧ Valid r q m s

def eval (u : Chart n → Vec N) (y : Chart n) : Expr n N → Vec N
| .src f => f y
| .atom l w => w.foldr (fun i v => D (X i) v) ((D (T n))^[l] u) y
| .add s t => eval u y s + eval u y t
| .app A s => A y (eval u y s)

def atZero (d : Data n N) : Expr n N → Space n → Vec N
| .src f => tr f
| .atom l w => tang w (d l)
| .add s t => atZero d s + atZero d t
| .app A s => fun x => A (x,0) (atZero d s x)

def dt : Expr n N → Expr n N
| .src f => .src (D (T n) f)
| .atom l w => .atom (l+1) w
| .add s t => .add (dt s) (dt t)
| .app A s => .add (.app (D (T n) A) s) (.app A (dt s))

/-- d j represents the coefficient of t^j/j!. -/
def Formal (p : Space n) (m : ℕ) (s : Expr n N) (d : Data n N) :=
  ∀ k, d (m+k) =ᶠ[𝓝 p] atZero d (dt^[k] s)

def Result : Prop := Conversion ∧
  ∀ (n N m : ℕ), 1 ≤ m → ∀ (r : ℕ∞ω), ∞ ≤ r → ∀ (p : Space n)
    (g : Space n → ℝ) (P : System n N) (f : Chart n → Vec N),
    Reg r p g → coeff r (p,g p) m P → Reg r (p,g p) f →
    IsUnit (lead g m P (p,0)) →
    Reg r (p,g p) (flat g) ∧ Reg r (p,0) (back g) ∧
    (∀ y, flat g (back g y) = y ∧ back g (flat g y) = y) ∧
    Reg r (p,0) (fun y => Ring.inverse (lead g m P y)) ∧
    ∃ s : Expr n N, Valid r (p,0) m s ∧
      (∀ u : Chart n → Vec N, Reg ∞ (p,0) u → ∀ᶠ y in 𝓝 (p,0),
        act (u ∘ flat g) (back g y) P = f (back g y) ↔
          (D (T n))^[m] u y = eval u y s) ∧
      (∀ d, Regular r p m d → ∃ v, Agree p m v d ∧ (∀ j, Reg r p (v j)) ∧ Formal p m s v) ∧
      (∀ d v, Agree p m d v → Formal p m s d → Formal p m s v →
        ∀ j, d j =ᶠ[𝓝 p] v j) ∧
      ∀ k, Valid r (p,0) (m+k) (dt^[k] s) ∧
        (∀ d, Regular r p (m+k) d → Reg r p (atZero d (dt^[k] s))) ∧
        ∀ d v, Agree p (m+k) d v →
          atZero d (dt^[k] s) =ᶠ[𝓝 p] atZero v (dt^[k] s)

/- Complex systems in real graph coordinates. -/
abbrev CVec (N : ℕ) := Fin N → ℂ
abbrev CData (n N : ℕ) := ℕ → Space n → CVec N
def Cnormal (u : Chart n → CVec N) : CData n N := fun j => tr ((D (T n))^[j] u)

def Cfield (b : Chart n → ℝ) (a : Fin n → Chart n → ℝ)
    (u : Chart n → CVec N) : Chart n → CVec N :=
  b • D (T n) u + ∑ i, a i • D (X i) u

def Ctang (w : List (Fin n)) (f : Space n → CVec N) :=
  w.foldr (fun i g => D (e i) g) f

def Clower (d : CData n N) : Row n → Space n → CVec N
| .zero => 0
| .term c l w => tr c • Ctang w (d l)
| .add s t => Clower d s + Clower d t

def Cforward (b : Chart n → ℝ) (R : ℕ → Row n) (d : CData n N) : CData n N :=
  fun j => (tr b ^ j) • d j + Clower d (R j)

def CAgree (p : Space n) (m : ℕ) (d g : CData n N) :=
  ∀ j < m, d j =ᶠ[𝓝 p] g j

def CRegular (r : ℕ∞ω) (p : Space n) (m : ℕ) (d : CData n N) :=
  ∀ j < m, Reg r p (d j)

/-- r = ∞ for smooth germs, r = ω for real analytic germs. -/
def CConversion : Prop :=
  ∀ (n N : ℕ) (r : ℕ∞ω), ∞ ≤ r → ∀ (p : Space n)
    (b : Chart n → ℝ) (a : Fin n → Chart n → ℝ),
    Reg r (p,0) b → (∀ i, Reg r (p,0) (a i)) → b (p,0) ≠ 0 →
    ∃ R : ℕ → Row n, (∀ j, Good r (p,0) j (R j)) ∧
      (∀ u : Chart n → CVec N, Reg ∞ (p,0) u → ∀ j,
        tr ((Cfield b a)^[j] u) =ᶠ[𝓝 p] Cforward b R (Cnormal u) j) ∧
      ∀ m, (∀ d : CData n N, CRegular r p m d → CRegular r p m (Cforward b R d)) ∧
        (∀ d g : CData n N, CAgree p m (Cforward b R d) (Cforward b R g) ↔ CAgree p m d g) ∧
        (∀ g : CData n N, CRegular r p m g →
          ∃ d, CRegular r p m d ∧ CAgree p m (Cforward b R d) g)
abbrev CMat (N : ℕ) := CVec N →L[ℂ] CVec N
abbrev CSystem (n N : ℕ) := List ((Chart n → CMat N) × Word n)
def Cpartials (w : Word n) (u : Chart n → CVec N) :=
  w.foldr (fun i v => D (axis i) v) u

def Cact (u : Chart n → CVec N) (y : Chart n) : CSystem n N → CVec N
| [] => 0
| (A,w)::P => A y (Cpartials w u y) + Cact u y P

def Ccoeff (r : ℕ∞ω) (y : Chart n) (m : ℕ) : CSystem n N → Prop
| [] => True
| (A,w)::P => Reg r y A ∧ w.length ≤ m ∧ Ccoeff r y m P

/-- Principal coefficient with the common Fourier factor i^m removed. -/
def Clead (g : Space n → ℝ) (m : ℕ) : CSystem n N → Chart n → CMat N
| [] => 0
| (A,w)::P => (if w.length = m then power g w • (A ∘ back g) else 0) + Clead g m P

inductive CExpr (n N : ℕ)
| src (f : Chart n → CVec N)
| atom (l : ℕ) (w : List (Fin n))
| add (s t : CExpr n N)
| app (A : Chart n → CMat N) (s : CExpr n N)

def CValid (r : ℕ∞ω) (q : Chart n) (m : ℕ) : CExpr n N → Prop
| .src f => Reg r q f
| .atom l w => l < m ∧ w.length + l ≤ m
| .add s t => CValid r q m s ∧ CValid r q m t
| .app A s => Reg r q A ∧ CValid r q m s

def Ceval (u : Chart n → CVec N) (y : Chart n) : CExpr n N → CVec N
| .src f => f y
| .atom l w => w.foldr (fun i v => D (X i) v) ((D (T n))^[l] u) y
| .add s t => Ceval u y s + Ceval u y t
| .app A s => A y (Ceval u y s)

def CatZero (d : CData n N) : CExpr n N → Space n → CVec N
| .src f => tr f
| .atom l w => Ctang w (d l)
| .add s t => CatZero d s + CatZero d t
| .app A s => fun x => A (x,0) (CatZero d s x)

def Cdt : CExpr n N → CExpr n N
| .src f => .src (D (T n) f)
| .atom l w => .atom (l+1) w
| .add s t => .add (Cdt s) (Cdt t)
| .app A s => .add (.app (D (T n) A) s) (.app A (Cdt s))

/-- d j represents the coefficient of t^j/j!. -/
def CFormal (p : Space n) (m : ℕ) (s : CExpr n N) (d : CData n N) :=
  ∀ k, d (m+k) =ᶠ[𝓝 p] CatZero d (Cdt^[k] s)

def CResult : Prop := CConversion ∧
  ∀ (n N m : ℕ), 1 ≤ m → ∀ (r : ℕ∞ω), ∞ ≤ r → ∀ (p : Space n)
    (g : Space n → ℝ) (P : CSystem n N) (f : Chart n → CVec N),
    Reg r p g → Ccoeff r (p,g p) m P → Reg r (p,g p) f →
    IsUnit (Clead g m P (p,0)) →
    Reg r (p,g p) (flat g) ∧ Reg r (p,0) (back g) ∧
    (∀ y, flat g (back g y) = y ∧ back g (flat g y) = y) ∧
    Reg r (p,0) (fun y => Ring.inverse (Clead g m P y)) ∧
    ∃ s : CExpr n N, CValid r (p,0) m s ∧
      (∀ u : Chart n → CVec N, Reg ∞ (p,0) u → ∀ᶠ y in 𝓝 (p,0),
        Cact (u ∘ flat g) (back g y) P = f (back g y) ↔
          (D (T n))^[m] u y = Ceval u y s) ∧
      (∀ d, CRegular r p m d → ∃ v, CAgree p m v d ∧ (∀ j, Reg r p (v j)) ∧ CFormal p m s v) ∧
      (∀ d v, CAgree p m d v → CFormal p m s d → CFormal p m s v →
        ∀ j, d j =ᶠ[𝓝 p] v j) ∧
      ∀ k, CValid r (p,0) (m+k) (Cdt^[k] s) ∧
        (∀ d, CRegular r p (m+k) d → Reg r p (CatZero d (Cdt^[k] s))) ∧
        ∀ d v, CAgree p (m+k) d v →
          CatZero d (Cdt^[k] s) =ᶠ[𝓝 p] CatZero v (Cdt^[k] s)
end FourVolumes.EQ01.D01_01.Spec
