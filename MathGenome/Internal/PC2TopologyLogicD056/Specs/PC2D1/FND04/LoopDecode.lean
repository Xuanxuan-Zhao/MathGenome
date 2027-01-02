import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D03_03
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D03_06

namespace PC2D1.FND04.TheoryT.LoopDecode
open Expr Syntax Judgment PathOps IntSet CircleRules IdToEquiv D03_06

def pathsTo (x : Expr) := ident S b x
def loops := pathsTo b
def append (p q : Expr) := cat S b b b p q
def backwards := inv S b b loop
def powers (z q n : Expr) := natRec loops z (append (var 0) q) n
def body (m : Expr) := cases nat nat loops (powers (refl S b) loop (var 0))
  (powers backwards backwards (var 0)) m
def L := lam Z loops (body (var 0))
def power (n : Expr) := ev Z loops L n
def fiber (c x : Expr) := el (ev S univ c x)
def motive (c : Expr) := arr (fiber (up 1 c) (var 0)) (pathsTo (var 0))
def enc (c x p : Expr) := tr S (family c) b x p (pos zero)
def dec (c q : Expr) := sectionTerm (motive c) L q
def value (c d x n : Expr) :=
  ev (fiber c x) (pathsTo x) (app S (motive c) d x) n

namespace Expected
def signed : Prop := ∀ {R Γ}, Includes R → Provable R (valid Γ) →
  Provable R (tm Γ L (arr Z loops)) ∧
  Provable R (tmEq Γ (power (pos zero)) (refl S b) loops) ∧
  Provable R (tmEq Γ (power (neg zero)) backwards loops) ∧
  (∀ {n}, Provable R (tm Γ n nat) →
    Provable R (tmEq Γ (power (pos (succ n))) (append (power (pos n)) loop) loops) ∧
    Provable R (tmEq Γ (power (neg (succ n))) (append (power (neg n)) backwards) loops)) ∧
  ∀ {m}, Provable R (tm Γ m Z) →
    ∃ w, Provable R (tm Γ w (ident loops (power (ev Z Z forward m)) (append (power m) loop)))

def transport : Prop := ∀ {R Γ c x y p u}, Includes R → Provable R (valid Γ) →
  Provable R (tm Γ c (arr S univ)) → Provable R (tm Γ x S) → Provable R (tm Γ y S) →
  Provable R (tm Γ p (ident S x y)) → Provable R (tm Γ u (arr (fiber c x) (pathsTo x))) →
  ∀ {n}, Provable R (tm Γ n (fiber c y)) →
    ∃ w, Provable R (tm Γ w (ident (pathsTo y)
      (ev (fiber c y) (pathsTo y) (tr S (motive c) x y p u) n)
      (cat S b x y (ev (fiber c x) (pathsTo x) u
        (tr S (family c) y x (inv S x y p) n)) p)))

def decoding : Prop := ∀ {R Γ u}, Includes R → Provable R (valid Γ) →
  Provable R (tm Γ u univalence) →
  ∃ r, Provable R (tm Γ r (codePath zCode zCode)) ∧
    let c := recursor univ zCode r
    Provable R (tm Γ c (arr S univ)) ∧ Provable R (tmEq Γ (ev S univ c b) zCode univ) ∧
    Provable R (tyEq Γ (fiber c b) Z) ∧
    (∀ {n}, Provable R (tm Γ n Z) →
      (∃ w, Provable R (tm Γ w (ident Z (tr S (family c) b b loop n) (ev Z Z forward n)))) ∧
      (∃ w, Provable R (tm Γ w (ident Z (tr S (family c) b b backwards n) (ev Z Z backward n))))) ∧
    ∃ q, Provable R (tm Γ q (over (motive c) L)) ∧
      Provable R (tm Γ (dec c q) (pi S (motive c))) ∧
      Provable R (tmEq Γ (app S (motive c) (dec c q) b) L (arr Z loops)) ∧
      ∀ {x p}, Provable R (tm Γ x S) → Provable R (tm Γ p (pathsTo x)) →
        Provable R (tm Γ (enc c x p) (fiber c x)) ∧
        ∃ w, Provable R (tm Γ w (ident (pathsTo x) (value c (dec c q) x (enc c x p)) p))
end Expected
end PC2D1.FND04.TheoryT.LoopDecode
