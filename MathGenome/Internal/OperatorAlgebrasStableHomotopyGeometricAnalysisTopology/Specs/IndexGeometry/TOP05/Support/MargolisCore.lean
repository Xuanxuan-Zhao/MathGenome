import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MargolisLine

noncomputable section
namespace IndexGeometry.TOP05.MargolisLine
open MargolisLineSpec
variable {p : ℕ} {A : Steenrod p} {M : Representation A}
def Tests (M : Representation A) (D : ℕ) : Prop :=
  ∀ i : Op p, ∀ r : ℕ,
    ((p*i.1 < 2*D ∧ ∃ s t : ℕ, s < t ∧ i.2.val = (List.replicate (p^s) t, []) ∧ r = p) ∨
     (i.1 < D ∧ p ≠ 2 ∧ (∃ t, i.2.val = ([],[t])) ∧ r = 2)) →
    LinearMap.ker (M.act (basis p i)) =
      LinearMap.range ((M.act (basis p i)) ^ (r-1))


def Exhaustion : Prop :=
  ∀ p : ℕ, p.Prime → ∀ A : Steenrod p, ∀ k, ∃ B, FiniteHopf A B ∧ Covers B k

def Freeness : Prop :=
  ∀ p : ℕ, p.Prime → ∀ A : Steenrod p, ∀ B, FiniteHopf A B → FreeOver A B

def Resolutions : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (A : Steenrod p) (M : Representation A),
    Finite M.I → Nonempty (Minimal M)

def FiniteStage : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (A : Steenrod p) (M : Representation A), Finite M.I →
    ∀ D : ℕ, 0 < D → Tests M D → ∀ B, FiniteHopf A B → Covers B D → FreeOver A B →
    ∀ R : Minimal M, ∃ a : ℤ, ∀ s : ℕ, ∀ t : ℤ, t < (D:ℤ)*s + a →
      ∀ f, Cycle R B s t f → Boundary R B t s f


namespace Resolution
open scoped Classical
open Submodule
variable {I J G : Type}

abbrev lin {W : Type} [AddCommGroup W] [Module (ZMod p) W] (u : I → W) :=
  Finsupp.linearCombination (ZMod p) u


def part (M : Representation A) (t : ℤ) : V M →ₗ[ZMod p] V M :=
  lin fun i => if M.deg i = t then basis p i else 0


end Resolution
namespace Restriction
open Resolution
variable (A : Steenrod p)
abbrev regular : Representation A where
  I := Op p
  deg i := i.1
  act := A.mul
  unit v := (A.unit v).1
  assoc := A.assoc
  graded i j k h := by rw [A.graded i j k h, Nat.cast_add]


variable {A}
abbrev Square (p : ℕ) := Vec p (Op p × Op p)

def tensor (x y : Alg p) : Square p :=
  lin (p := p) (fun i => lin (p := p) (fun j => basis p (i,j)) y) x

def cross (A : Steenrod p) (r s : Op p × Op p) : Square p :=
  ((-1 : ZMod p)^(r.2.1*s.1.1)) •
    tensor (A.mul (basis p r.1) (basis p s.1)) (A.mul (basis p r.2) (basis p s.2))

/-- Only the counit, support, and product rules of the diagonal are needed. -/
structure Diagonal (A : Steenrod p) where
  delta : Alg p →ₗ[ZMod p] Square p
  counitRight : ∀ c r, (delta (basis p c) - basis p (c,oneOp p)) r ≠ 0 →
    0 < r.2.1 ∧ r.2.2.val.1.Sublist c.2.val.1 ∧ r.2.2.val.2.Sublist c.2.val.2
  counitLeft : ∀ i s, (delta (basis p i) - basis p (oneOp p,i)) s ≠ 0 → 0 < s.1.1
  product : ∀ c i, delta (A.mul (basis p c) (basis p i)) =
    lin (p := p) (fun r => lin (p := p) (cross A r) (delta (basis p i))) (delta (basis p c))


end Restriction
open Restriction
def CartanDiagonal : Prop := ∀ p : ℕ, p.Prime → ∀ A : Steenrod p, Nonempty (Diagonal A)


namespace Cartan
open UniversalHomologySpec MilnorConvolutionSpec
open scoped Classical
def splitLin (p : ℕ) (w : Word) : (Word → Word → ZMod p) →ₗ[ZMod p] ZMod p where
  toFun := splitSum p w
  map_add' f g := by
    induction w generalizing f g with
    | nil => rfl
    | cons i w ih =>
      cases i with
      | zero =>
        simp only [splitSum,Pi.add_apply,mul_add]
        split
        · simp
        erw [ih (fun a b => f (0::a) b) (fun a b => g (0::a) b),
          ih (fun a b => (-1)^weight p a * f a (0::b)) (fun a b => (-1)^weight p a * g a (0::b))]
        abel
      | succ i =>
        simp only [splitSum,Pi.add_apply,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t _
        exact ih (fun a b => f (takePower t.1 a) (takePower t.2 b))
          (fun a b => g (takePower t.1 a) (takePower t.2 b))
  map_smul' c f := by
    simp only [RingHom.id_apply]
    induction w generalizing f with
    | nil => rfl
    | cons i w ih =>
      cases i with
      | zero =>
        simp only [splitSum,Pi.smul_apply,smul_eq_mul, mul_left_comm _ c]
        split
        · simp
        rw [mul_add]
        exact congrArg₂ (· + ·) (ih (fun a b => f (0::a) b))
          (ih (fun a b => (-1)^weight p a * f a (0::b)))
      | succ i =>
        simp only [splitSum,Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro t _
        exact ih (fun a b => f (takePower t.1 a) (takePower t.2 b))

def C (p : ℕ) : Fn p →ₗ[ZMod p] Fn p →ₗ[ZMod p] Fn p :=
  LinearMap.mk₂ (ZMod p) (convolution p)
    (by intro f g h; funext w; simp only [convolution,Pi.add_apply,add_mul]
        exact map_add (splitLin p w) (fun a b => f a * h b) (fun a b => g a * h b))
    (by intro c f h; funext w; simp only [convolution,Pi.smul_apply,smul_eq_mul,mul_assoc]
        exact map_smul (splitLin p w) c (fun a b => f a * h b))
    (by intro f g h; funext w; simp only [convolution,Pi.add_apply,mul_add]
        exact map_add (splitLin p w) (fun a b => f a * g b) (fun a b => f a * h b))
    (by intro c f h; funext w; simp only [convolution,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c]
        exact map_smul (splitLin p w) c (fun a b => f a * h b))


abbrev ev (i : Op p) := test p i.2.val

def divides (i j : Op p) : Prop :=
  i.2.val.1.Sublist j.2.val.1 ∧ i.2.val.2.Sublist j.2.val.2


end Cartan
namespace Tor
open Resolution
open LinearMap (range ker)
variable {N : Representation A}

/-- The subspace B⁺M. -/
def pos (M : Representation A) (B : Set (Op p)) :=
  Submodule.span (ZMod p) {x : V M | ∃ i ∈ B, 0 < i.1 ∧ ∃ v, M.act (basis p i) v = x}

/-- Projection to the degree t summand of indecomposables. -/
def project (M : Representation A) (B : Set (Op p)) (t : ℤ) :=
  (pos M B).mkQ.comp (part M t)


def q (R : Minimal M) (B : Set (Op p)) (s : ℕ) (t : ℤ) :=
  project (R.P s).toRepresentation B t

def cycles (R : Minimal M) (B : Set (Op p)) (t : ℤ) :
    ∀ s, Submodule (ZMod p) (V (R.P s).toRepresentation)
  | 0 => ⊤
  | s+1 => ker ((q R B s t).comp (R.d s).f)

def ZeroAt (R : Minimal M) (B : Set (Op p)) (s : ℕ) (t : ℤ) :=
  cycles R B t s ≤ range (R.d s).f ⊔ ker (q R B s t)


end Tor
def FiniteTor : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (A : Steenrod p) (M : Representation A), Finite M.I →
    ∀ D : ℕ, 0 < D → Tests M D → ∀ B, FiniteHopf A B → Covers B D → FreeOver A B →
    ∀ R : Minimal M, ∃ a : ℤ, ∀ s : ℕ, ∀ t : ℤ, t < (D:ℤ)*s + a → Tor.ZeroAt R B s t


variable {R : Minimal M}
namespace Periodic
open LinearMap (ker range)
open Resolution
variable {n : ℕ} {e f : ℤ}
abbrev Chain (R : Minimal M) (s : ℕ) := V (R.P s).toRepresentation
abbrev Layer (R : Minimal M) := ∀ s : ℕ, ℤ → Submodule (ZMod p) (Chain R s)
def red (R : Minimal M) (B : Set (Op p)) : Layer R :=
  fun s t => ker (Tor.q R B s t)

def closed (U : Layer R) (t : ℤ) : ∀ s, Chain R s → Prop
  | 0, _ => True
  | s+1, v => (R.d s).f v ∈ U s t

def bad (U : Layer R) (s : ℕ) (t : ℤ) (v : Chain R s) : Prop :=
  closed U t s v ∧ ∀ w, v - (R.d s).f w ∉ U s t

def EmptyAt (U : Layer R) (s : ℕ) (t : ℤ) := ∀ v, ¬ bad U s t v


variable {U H I : Layer R}

/-- Termwise exact sequence I → U → H on quotients, shifted by e.
The injection from chains modulo I to chains modulo U is induced by x.
The projection from chains modulo U to chains modulo H is the identity. -/
structure Step (U H I : Layer R) (e : ℤ) where
  x : ∀ s, Chain R s →ₗ[ZMod p] Chain R s
  commute : ∀ s v, (R.d s).f (x (s+1) v) = x s ((R.d s).f v)
  stable : ∀ s t v, v ∈ U (s+1) t → (R.d s).f v ∈ U s t
  pre : ∀ s t v, x s v ∈ U s (t+e) ↔ v ∈ I s t
  image : ∀ s t, H s t = U s t ⊔ range (x s)


def Line (U : Layer R) (D : ℤ) : Prop :=
  ∃ c : ℤ, ∀ s : ℕ, ∀ t : ℤ, 2*t < D*s+c → EmptyAt U s t

structure Extension (U H : Layer R) (e f : ℤ) where
  middle : Layer R
  first : Step U H middle e
  second : Step U middle H f

namespace Extension
variable (E : Extension U H e f) {D : ℤ}

/-- An iterated preimage under the two connecting maps, written entirely
on chains. For x of height r the shifts are |x| and (r-1)|x|. -/
def tower : ℕ → ∀ (s : ℕ), ℤ → Chain R s → Prop
  | 0, s, t, v => bad H s t v
  | k+1, s, t, v => ∃ (w : Chain R (s+1)) (z : Chain R (s+2)),
      (R.d s).f w - E.second.x s v ∈ U s (t+f) ∧
      (R.d (s+1)).f z - E.first.x (s+1) w ∈ U (s+1) (t+f+e) ∧
      tower k (s+2) (t+f+e) z

def Conilpotent : Prop := ∀ s t v, bad H s t v → ∃ n, ¬ E.tower n s t v


end Extension
def op (M : Representation A) (i : Op p) (k : ℕ) : Module.End (ZMod p) (V M) :=
  M.act (basis p i) ^ k

def shift (i : Op p) (k : ℕ) : ℤ := k * (i.1:ℤ)


def augmented (M : Representation A) (B : Set (Op p)) (i : Op p) (k : ℕ) :=
  Tor.pos M B ⊔ range (op M i k)

def plus (R : Minimal M) (B : Set (Op p)) (i : Op p) (k : ℕ) : Layer R :=
  fun s t => red R B s t ⊔ range (op (R.P s).toRepresentation i k)


def ExactPair (M : Representation A) (B : Set (Op p)) (i : Op p) (k l : ℕ) : Prop :=
  ∀ v, op M i k v ∈ Tor.pos M B ↔ v ∈ augmented M B i l


structure Cyclic (A : Steenrod p) (B C : Set (Op p)) (i : Op p) (l : ℕ) : Prop where
  generated : Tor.pos (regular A) C = augmented (regular A) B i 1
  left : ExactPair (regular A) B i 1 l
  right : ExactPair (regular A) B i l 1


def Acyclic (U : Layer R) : Prop := ∀ s t, EmptyAt U (s+1) t


end Periodic
namespace Exterior
open Cartan
def rest (B : Set (Op p)) (x : Op p) := {i ∈ B | ¬ divides x i}

structure Bottom (A : Steenrod p) (B : Set (Op p)) (x : Op p) : Prop where
  hopf : FiniteHopf A B
  mem : x ∈ B
  pos : 0 < x.1
  least : ∀ j ∈ B, 0 < j.1 → x.1 ≤ j.1
  dual : C p (ev x) (ev x) = 0


end Exterior
end IndexGeometry.TOP05.MargolisLine

namespace IndexGeometry.TOP05.MargolisCoreSpec
open MargolisLineSpec MargolisLine MargolisLine.Periodic MargolisLine.Exterior
open LinearMap (range ker)

def reduction : Prop := FiniteTor → MargolisLineSpec.result
def stage : Prop := FiniteTor → FiniteStage
def assembly : Prop := FiniteStage → MargolisLineSpec.result
def free : Prop := CartanDiagonal → Freeness

def base : Prop :=
  ∀ {p : ℕ} {A : Steenrod p} {M : Representation A} {B : Set (Op p)}
    (R : Minimal M), (∀ i ∈ B, i.1 = 0) → Acyclic (red R B)

def exterior : Prop :=
  ∀ {p : ℕ} {A : Steenrod p} {M : Representation A}, p.Prime →
    ∀ (R : Minimal M) {i : Op p}, 0 < i.1 → FiniteHopf A {oneOp p,i} →
    ker (M.act (basis p i)) = range (M.act (basis p i)) → Acyclic (red R {oneOp p,i})

def bottom : Prop :=
  ∀ {p : ℕ} {A : Steenrod p} {B : Set (Op p)} [Fact p.Prime] {x : Op p},
    Bottom A B x → FiniteHopf A (rest B x)

def extensionExists : Prop :=
  ∀ {p : ℕ} {A : Steenrod p} {M : Representation A} {B C : Set (Op p)}
    (R : Minimal M) {i : Op p} {l : ℕ}, Cyclic A B C i l →
    ∃ E : Extension (red R B) (red R C) (shift i 1) (shift i l),
      E.middle = MargolisLine.Periodic.plus R B i l ∧
      (∀ s, E.first.x s = op (R.P s).toRepresentation i 1) ∧
      (∀ s, E.second.x s = op (R.P s).toRepresentation i l)

def acyclic : Prop :=
  ∀ {p : ℕ} {A : Steenrod p} {M : Representation A} {R : Minimal M}
    {B : Set (Op p)}, Finite M.I → Acyclic (red R B) → ∀ D : ℤ, Line (red R B) D

def tor : Prop :=
  ∀ {p : ℕ} {A : Steenrod p} {M : Representation A} {R : Minimal M}
    {B : Set (Op p)}, ∀ {D : ℕ}, Line (red R B) (2*(D:ℤ)) →
      ∃ a : ℤ, ∀ s : ℕ, ∀ t : ℤ, t < (D:ℤ)*s + a → Tor.ZeroAt R B s t

def relative : Prop :=
  ∀ {p : ℕ} {A : Steenrod p} {M : Representation A} {R : Minimal M}
    {B : Set (Op p)}, ∀ {C : Set (Op p)}, p.Prime → FiniteHopf A C → B ⊆ C →
      ∀ {D : ℤ}, (∀ b ∈ C, b ∉ B → D ≤ 2*(b.1:ℤ)) → Line (red R B) D → Line (red R C) D

def cyclic : Prop :=
  ∀ {p : ℕ} {A : Steenrod p} {M : Representation A} {R : Minimal M}
    {B : Set (Op p)}, ∀ {C : Set (Op p)} {i : Op p} {l : ℕ}, Cyclic A B C i l →
      Acyclic (red R B) → ExactPair M B i 1 l → Acyclic (red R C)

def high : Prop :=
  ∀ {p : ℕ} {A : Steenrod p} {M : Representation A} {R : Minimal M}
    {e f : ℤ} {U H : Layer R} (E : Extension U H e f) {D : ℤ},
    Line U D → D ≤ e+f → Line H D

def low : Prop :=
  ∀ {p : ℕ} {A : Steenrod p} {M : Representation A} {R : Minimal M}
    {e f : ℤ} {U H : Layer R} (E : Extension U H e f) {D : ℤ},
    Line U D → e+f ≤ D → E.Conilpotent → Line H D

def conilpotent : Prop :=
  ∀ {p : ℕ} {A : Steenrod p} {M : Representation A} {R : Minimal M}
    {e f : ℤ} {U H : Layer R} (E : Extension U H e f) {D : ℤ},
    Line H D → e+f < D → E.Conilpotent

end IndexGeometry.TOP05.MargolisCoreSpec
