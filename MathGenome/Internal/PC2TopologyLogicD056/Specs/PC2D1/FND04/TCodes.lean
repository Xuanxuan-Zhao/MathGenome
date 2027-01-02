import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TheoryT
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SetOperations

universe u
namespace PC2D1.FND04.TCodes
open TheoryT JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Reflection (D)

structure Alphabet (M : Type u) where
  nil : M
  p : M → M → M

variable {M : Type u}
def Realizes (E : M → M → Prop) (c : Alphabet M) :=
  (∀ x, ¬ E x c.nil) ∧ ∀ x y, kuratowski E x y (c.p x y)

namespace Alphabet
variable (c : Alphabet M)
def n : Nat → M
  | 0 => c.nil
  | i+1 => c.p c.nil (n i)
def seq (l : List M) := l.foldr c.p c.nil
def tag (i : Nat) (l : List M) := c.p (c.n i) (c.seq l)
def v (i : M) := c.tag 0 [i]
def atom (i : M) := c.tag 1 [i]
def join (x y : M) := c.tag 2 [x,y]
def scope (x : M) := c.tag 3 [x]
def someC (x : M) := c.p x c.nil
def valid (g : M) := c.tag 0 [g]
def has (g t a : M) := c.tag 1 [g,t,a]
def eqJ (g t r a : M) := c.tag 2 [g,t,r,a]
def arg (g t a : M) := c.seq [g,t,a]

def encHead : Head → M
  | .pi => c.n 0
  | .sigma => c.n 1
  | .tree => c.n 2
  | .lam => c.n 3
  | .app => c.n 4
  | .pair => c.n 5
  | .fst => c.n 6
  | .snd => c.n 7
  | .ident => c.n 8
  | .refl => c.n 9
  | .based => c.n 10
  | .void => c.n 11
  | .unit => c.n 12
  | .star => c.n 13
  | .plus => c.n 14
  | .left => c.n 15
  | .right => c.n 16
  | .nat => c.n 17
  | .zero => c.n 18
  | .succ => c.n 19
  | .abort => c.n 20
  | .unitRec => c.n 21
  | .cases => c.n 22
  | .natRec => c.n 23
  | .sup => c.n 24
  | .treeRec => c.n 25
  | .univ => c.n 26
  | .el => c.n 27
  | .cVoid => c.n 28
  | .cUnit => c.n 29
  | .cNat => c.n 30
  | .cPlus => c.n 31
  | .cPi => c.n 32
  | .cSigma => c.n 33
  | .cTree => c.n 34
  | .cId => c.n 35
  | .extra i => c.p (c.n 1) (c.n i)
def smallHead : Head → Prop
  | .pi | .sigma | .lam | .app | .pair | .fst | .snd | .ident | .refl | .based | .univ | .el | .cPi | .cSigma | .cId => True
  | _ => False
def encLaw : Law → M
  | .beta => c.n 0
  | .eta => c.n 1
  | .first => c.n 2
  | .second => c.n 3
  | .pairEta => c.n 4
  | .basedRefl => c.n 5
  | .atStar => c.n 6
  | .left => c.n 7
  | .right => c.n 8
  | .atZero => c.n 9
  | .atSucc => c.n 10
  | .atSup => c.n 11
  | .cVoid => c.n 12
  | .cUnit => c.n 13
  | .cNat => c.n 14
  | .cPlus => c.n 15
  | .cPi => c.n 16
  | .cSigma => c.n 17
  | .cTree => c.n 18
  | .cId => c.n 19
def smallLaw : Law → Prop
  | .beta | .eta | .first | .second | .pairEta | .basedRefl | .cPi | .cSigma | .cId => True
  | _ => False
def expr : Expr → M
  | .var i => c.v (c.n i)
  | .atom h => c.atom (c.encHead h)
  | .join t u => c.join (expr t) (expr u)
  | .scope t => c.scope (expr t)
def ctx (g : Ctx) := c.seq (g.map c.expr)
def opt (a : Option Expr) := a.elim c.nil (fun t => c.someC (c.expr t))
def args (xs : List Arg) := c.seq (xs.map fun a => c.arg (c.ctx a.localCtx) (c.expr a.expr) (c.opt a.classifier))
def jud : Judgment → M
  | .valid g => c.valid (c.ctx g)
  | .has g t a => c.has (c.ctx g) (c.expr t) (c.opt a)
  | .equal g t r a => c.eqJ (c.ctx g) (c.expr t) (c.expr r) (c.opt a)

-- Environments for substitution. An empty replacement list shifts by k.
def shift (k : M) := c.tag 0 [k]
def lift (s : M) := c.tag 1 [s]
def repl (k l : M) := c.tag 2 [k,l]
def lifts (k : Nat) (s : M) := Nat.repeat c.lift k s
def full := c.nil
def small := c.n 1
def run (m e j : M) := c.tag 0 [m,e,j]
def applyS (s i x : M) := c.tag 1 [s,i,x]
def sub (s x y : M) := c.tag 2 [s,x,y]
def get (g i a : M) := c.tag 3 [g,i,a]
def append (a b d : M) := c.tag 4 [a,b,d]
def form (m h xs t a : M) := c.tag 5 [m,h,xs,t,a]
def law (m h xs t u a : M) := c.tag 6 [m,h,xs,t,u,a]
def checks (m e g xs : M) := c.tag 7 [m,e,g,xs]
def comparisons (m e g xs ys : M) := c.tag 8 [m,e,g,xs,ys]
def ok (e : M) := c.tag 9 [e]
def typed (e g d xs : M) := c.tag 10 [e,g,d,xs]
def same (e g d xs ys : M) := c.tag 11 [e,g,d,xs,ys]
def call (i xs t : M) := c.tag 12 [i,xs,t]
def specialize (a xs b : M) := c.tag 13 [a,xs,b]
def allowed (m : M) := c.tag 14 [m]
def sizeOfList (l i : M) := c.tag 15 [l,i]
def decl (d t a : M) := c.seq [d,t,a]
def instanceOf (x l y : M) := c.sub (c.repl c.nil l) x y

/-- Finite Horn table. Every argument is an internal set. Lists at the
outermost level of a clause give the fixed arity of that rule. -/
inductive Clause : M → List M → Prop where
  | fullMode : Clause (c.allowed c.full) []
  | smallMode : Clause (c.allowed c.small) []
  | shiftZero (i : M) : Clause (c.applyS (c.shift c.nil) i (c.v i)) []
  | shiftNext (i k j : M) : Clause (c.applyS (c.shift (c.p c.nil k)) i (c.v (c.p c.nil j)))
      [c.applyS (c.shift k) i (c.v j)]
  | liftZero (s : M) : Clause (c.applyS (c.lift s) c.nil (c.v c.nil)) []
  | liftNext (s i x y : M) : Clause (c.applyS (c.lift s) (c.p c.nil i) y)
      [c.applyS s i x, c.sub (c.shift (c.n 1)) x y]
  | tail (k i x : M) : Clause (c.applyS (c.repl k c.nil) i x) [c.applyS (c.shift k) i x]
  | first (k x l : M) : Clause (c.applyS (c.repl k (c.p x l)) c.nil x) []
  | next (k x l i y : M) : Clause (c.applyS (c.repl k (c.p x l)) (c.p c.nil i) y)
      [c.applyS (c.repl k l) i y]
  | var (s i x : M) : Clause (c.sub s (c.v i) x) [c.applyS s i x]
  | atom (s i : M) : Clause (c.sub s (c.atom i) (c.atom i)) []
  | join (s x y a b : M) : Clause (c.sub s (c.join x y) (c.join a b)) [c.sub s x a,c.sub s y b]
  | scope (s x y : M) : Clause (c.sub s (c.scope x) (c.scope y)) [c.sub (c.lift s) x y]
  | head (x l : M) : Clause (c.get (c.p x l) c.nil x) []
  | tailGet (x l i y : M) : Clause (c.get (c.p x l) (c.p c.nil i) y) [c.get l i y]
  | nilAppend (l : M) : Clause (c.append c.nil l l) []
  | consAppend (x l r t : M) : Clause (c.append (c.p x l) r (c.p x t)) [c.append l r t]
  | nilCheck (m e g : M) : Clause (c.checks m e g c.nil) []
  | consCheck (m e g d t a xs b : M) : Clause (c.checks m e g (c.p (c.arg d t a) xs))
      [c.append d g b,c.run m e (c.has b t a),c.checks m e g xs]
  | nilCmp (m e g : M) : Clause (c.comparisons m e g c.nil c.nil) []
  | consCmp (m e g d t a xs f u b ys r : M) :
      Clause (c.comparisons m e g (c.p (c.arg d t a) xs) (c.p (c.arg f u b) ys))
      [c.append d g r,c.run m e (c.eqJ r t u a),c.comparisons m e g xs ys]
  | empty (m e : M) : Clause (c.run m e (c.valid c.nil)) [c.allowed m,c.ok e]
  | extend (m e g a : M) : Clause (c.run m e (c.valid (c.p a g)))
      [c.run m e (c.valid g),c.run m e (c.has g a c.nil)]
  | lookup (m e g i a b : M) : Clause (c.run m e (c.has g (c.v i) (c.someC b)))
      [c.run m e (c.valid g),c.get g i a,c.sub (c.shift (c.p c.nil i)) a b]
  | formation (m e g h xs t a : M) : Clause (c.run m e (c.has g t a))
      [c.form m h xs t a,c.run m e (c.valid g),c.checks m e g xs]
  | reflexive (m e g t a : M) : Clause (c.run m e (c.eqJ g t t a)) [c.run m e (c.has g t a)]
  | symmetric (m e g t u a : M) : Clause (c.run m e (c.eqJ g u t a)) [c.run m e (c.eqJ g t u a)]
  | transitive (m e g t u v a : M) : Clause (c.run m e (c.eqJ g t v a))
      [c.run m e (c.eqJ g t u a),c.run m e (c.eqJ g u v a)]
  | convert (m e g t a b : M) : Clause (c.run m e (c.has g t (c.someC b)))
      [c.run m e (c.has g t (c.someC a)),c.run m e (c.eqJ g a b c.nil)]
  | convertEq (m e g t u a b : M) : Clause (c.run m e (c.eqJ g t u (c.someC b)))
      [c.run m e (c.eqJ g t u (c.someC a)),c.run m e (c.eqJ g a b c.nil)]
  | congr (m e g h xs ys t u a b : M) : Clause (c.run m e (c.eqJ g t u a))
      [c.form m h xs t a,c.form m h ys u b,c.run m e (c.valid g),
       c.checks m e g xs,c.checks m e g ys,c.comparisons m e g xs ys]
  | compute (m e g h xs t u a : M) : Clause (c.run m e (c.eqJ g t u a))
      [c.law m h xs t u a,c.run m e (c.valid g),c.checks m e g xs]
  | noDefs : Clause (c.ok c.nil) []
  | addDef (e d t a : M) : Clause (c.ok (c.p (c.decl d t a) e))
      [c.ok e,c.run c.full e (c.valid d),c.run c.full e (c.has d t a)]
  | lenZero : Clause (c.sizeOfList c.nil c.nil) []
  | lenNext (x l i : M) : Clause (c.sizeOfList (c.p x l) (c.p c.nil i)) [c.sizeOfList l i]
  | callNil (i : M) : Clause (c.call i c.nil (c.atom (c.p (c.n 1) i))) []
  | callCons (i x l t : M) : Clause (c.call i (c.p x l) (c.join t x)) [c.call i l t]
  | typeSpec (xs : M) : Clause (c.specialize c.nil xs c.nil) []
  | termSpec (a xs b : M) : Clause (c.specialize (c.someC a) xs (c.someC b)) [c.instanceOf a xs b]
  | typedNil (e g : M) : Clause (c.typed e g c.nil c.nil) [c.run c.full e (c.valid g)]
  | typedCons (e g d a xs x b : M) : Clause (c.typed e g (c.p a d) (c.p x xs))
      [c.typed e g d xs,c.run c.full e (c.has d a c.nil),c.instanceOf a xs b,
       c.run c.full e (c.has g x (c.someC b))]
  | sameNil (e g : M) : Clause (c.same e g c.nil c.nil c.nil) [c.run c.full e (c.valid g)]
  | sameCons (e g d a xs ys x y b f : M) : Clause (c.same e g (c.p a d) (c.p x xs) (c.p y ys))
      [c.same e g d xs ys,c.run c.full e (c.has d a c.nil),c.instanceOf a xs b,c.instanceOf a ys f,
       c.run c.full e (c.has g x (c.someC b)),c.run c.full e (c.has g y (c.someC f)),
       c.run c.full e (c.eqJ g x y (c.someC b))]
  | alias (e g l r d t a i xs u b : M) : Clause (c.run c.full e (c.has g u b))
      [c.ok e,c.append l (c.p (c.decl d t a) r) e,c.sizeOfList r i,
       c.typed e g d xs,c.call i xs u,c.specialize a xs b]
  | unfoldAlias (e g l r d t a i xs u b v : M) : Clause (c.run c.full e (c.eqJ g u v b))
      [c.ok e,c.append l (c.p (c.decl d t a) r) e,c.sizeOfList r i,
       c.typed e g d xs,c.call i xs u,c.specialize a xs b,c.instanceOf t xs v]
  | compareAlias (e g l r d t a i xs ys u v b : M) : Clause (c.run c.full e (c.eqJ g u v b))
      [c.ok e,c.append l (c.p (c.decl d t a) r) e,c.sizeOfList r i,
       c.same e g d xs ys,c.call i xs u,c.call i ys v,c.specialize a xs b]

  | form_pi (mode A B : M) : Clause (c.form mode (c.encHead .pi) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq [A]) B c.nil)]) (c.join (c.join (c.atom (c.encHead .pi)) A) (c.scope B)) c.nil)
      []
  | form_sigma (mode A B : M) : Clause (c.form mode (c.encHead .sigma) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq [A]) B c.nil)]) (c.join (c.join (c.atom (c.encHead .sigma)) A) (c.scope B)) c.nil)
      []
  | form_tree (A B : M) : Clause (c.form c.full (c.encHead .tree) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq [A]) B c.nil)]) (c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B)) c.nil)
      []
  | form_lam (mode A B b : M) : Clause (c.form mode (c.encHead .lam) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq [A]) B c.nil),(c.arg (c.seq [A]) b (c.someC B))]) (c.join (c.join (c.join (c.atom (c.encHead .lam)) A) (c.scope B)) (c.scope b)) (c.someC (c.join (c.join (c.atom (c.encHead .pi)) A) (c.scope B))))
      []
  | form_app (mode A B f a out0 : M) : Clause (c.form mode (c.encHead .app) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq [A]) B c.nil),(c.arg (c.seq []) f (c.someC (c.join (c.join (c.atom (c.encHead .pi)) A) (c.scope B)))),(c.arg (c.seq []) a (c.someC A))]) (c.join (c.join (c.join (c.join (c.atom (c.encHead .app)) A) (c.scope B)) f) a) (c.someC out0))
      [c.sub (c.repl c.nil (c.seq [a])) B out0]
  | form_pair (mode A B a b out0 : M) : Clause (c.form mode (c.encHead .pair) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq [A]) B c.nil),(c.arg (c.seq []) a (c.someC A)),(c.arg (c.seq []) b (c.someC out0))]) (c.join (c.join (c.join (c.join (c.atom (c.encHead .pair)) A) (c.scope B)) a) b) (c.someC (c.join (c.join (c.atom (c.encHead .sigma)) A) (c.scope B))))
      [c.sub (c.repl c.nil (c.seq [a])) B out0]
  | form_fst (mode A B v : M) : Clause (c.form mode (c.encHead .fst) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq [A]) B c.nil),(c.arg (c.seq []) v (c.someC (c.join (c.join (c.atom (c.encHead .sigma)) A) (c.scope B))))]) (c.join (c.join (c.join (c.atom (c.encHead .fst)) A) (c.scope B)) v) (c.someC A))
      []
  | form_snd (mode A B v out0 : M) : Clause (c.form mode (c.encHead .snd) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq [A]) B c.nil),(c.arg (c.seq []) v (c.someC (c.join (c.join (c.atom (c.encHead .sigma)) A) (c.scope B))))]) (c.join (c.join (c.join (c.atom (c.encHead .snd)) A) (c.scope B)) v) (c.someC out0))
      [c.sub (c.repl c.nil (c.seq [(c.join (c.join (c.join (c.atom (c.encHead .fst)) A) (c.scope B)) v)])) B out0]
  | form_ident (mode A a b : M) : Clause (c.form mode (c.encHead .ident) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq []) a (c.someC A)),(c.arg (c.seq []) b (c.someC A))]) (c.join (c.join (c.join (c.atom (c.encHead .ident)) A) a) b) c.nil)
      []
  | form_refl (mode A a : M) : Clause (c.form mode (c.encHead .refl) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq []) a (c.someC A))]) (c.join (c.join (c.atom (c.encHead .refl)) A) a) (c.someC (c.join (c.join (c.join (c.atom (c.encHead .ident)) A) a) a)))
      []
  | form_based (mode A a D d b q out0 out1 out2 out3 : M) : Clause (c.form mode (c.encHead .based) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq []) a (c.someC A)),(c.arg (c.seq [(c.join (c.join (c.join (c.atom (c.encHead .ident)) out0) out1) (c.v (c.n 0))),A]) D c.nil),(c.arg (c.seq []) d (c.someC out2)),(c.arg (c.seq []) b (c.someC A)),(c.arg (c.seq []) q (c.someC (c.join (c.join (c.join (c.atom (c.encHead .ident)) A) a) b)))]) (c.join (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .based)) A) a) (c.scope (c.scope D))) d) b) q) (c.someC out3))
      [c.sub (c.shift (c.n 1)) A out0,
       c.sub (c.shift (c.n 1)) a out1,
       c.sub (c.repl c.nil (c.seq [(c.join (c.join (c.atom (c.encHead .refl)) A) a),a])) D out2,
       c.sub (c.repl c.nil (c.seq [q,b])) D out3]
  | form_void : Clause (c.form c.full (c.encHead .void) (c.seq []) (c.atom (c.encHead .void)) c.nil)
      []
  | form_unit : Clause (c.form c.full (c.encHead .unit) (c.seq []) (c.atom (c.encHead .unit)) c.nil)
      []
  | form_nat : Clause (c.form c.full (c.encHead .nat) (c.seq []) (c.atom (c.encHead .nat)) c.nil)
      []
  | form_univ (mode : M) : Clause (c.form mode (c.encHead .univ) (c.seq []) (c.atom (c.encHead .univ)) c.nil)
      []
  | form_star : Clause (c.form c.full (c.encHead .star) (c.seq []) (c.atom (c.encHead .star)) (c.someC (c.atom (c.encHead .unit))))
      []
  | form_plus (A B : M) : Clause (c.form c.full (c.encHead .plus) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq []) B c.nil)]) (c.join (c.join (c.atom (c.encHead .plus)) A) B) c.nil)
      []
  | form_left (A B a : M) : Clause (c.form c.full (c.encHead .left) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq []) B c.nil),(c.arg (c.seq []) a (c.someC A))]) (c.join (c.join (c.join (c.atom (c.encHead .left)) A) B) a) (c.someC (c.join (c.join (c.atom (c.encHead .plus)) A) B)))
      []
  | form_right (A B b : M) : Clause (c.form c.full (c.encHead .right) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq []) B c.nil),(c.arg (c.seq []) b (c.someC B))]) (c.join (c.join (c.join (c.atom (c.encHead .right)) A) B) b) (c.someC (c.join (c.join (c.atom (c.encHead .plus)) A) B)))
      []
  | form_zero : Clause (c.form c.full (c.encHead .zero) (c.seq []) (c.atom (c.encHead .zero)) (c.someC (c.atom (c.encHead .nat))))
      []
  | form_succ (n : M) : Clause (c.form c.full (c.encHead .succ) (c.seq [(c.arg (c.seq []) n (c.someC (c.atom (c.encHead .nat))))]) (c.join (c.atom (c.encHead .succ)) n) (c.someC (c.atom (c.encHead .nat))))
      []
  | form_abort (D t out0 : M) : Clause (c.form c.full (c.encHead .abort) (c.seq [(c.arg (c.seq [(c.atom (c.encHead .void))]) D c.nil),(c.arg (c.seq []) t (c.someC (c.atom (c.encHead .void))))]) (c.join (c.join (c.atom (c.encHead .abort)) (c.scope D)) t) (c.someC out0))
      [c.sub (c.repl c.nil (c.seq [t])) D out0]
  | form_unitRec (D d t out0 out1 : M) : Clause (c.form c.full (c.encHead .unitRec) (c.seq [(c.arg (c.seq [(c.atom (c.encHead .unit))]) D c.nil),(c.arg (c.seq []) d (c.someC out0)),(c.arg (c.seq []) t (c.someC (c.atom (c.encHead .unit))))]) (c.join (c.join (c.join (c.atom (c.encHead .unitRec)) (c.scope D)) d) t) (c.someC out1))
      [c.sub (c.repl c.nil (c.seq [(c.atom (c.encHead .star))])) D out0,
       c.sub (c.repl c.nil (c.seq [t])) D out1]
  | form_cases (A B D l r t out0 out1 out2 out3 out4 : M) : Clause (c.form c.full (c.encHead .cases) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq []) B c.nil),(c.arg (c.seq [(c.join (c.join (c.atom (c.encHead .plus)) A) B)]) D c.nil),(c.arg (c.seq [A]) l (c.someC out2)),(c.arg (c.seq [B]) r (c.someC out3)),(c.arg (c.seq []) t (c.someC (c.join (c.join (c.atom (c.encHead .plus)) A) B)))]) (c.join (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .cases)) A) B) (c.scope D)) (c.scope l)) (c.scope r)) t) (c.someC out4))
      [c.sub (c.shift (c.n 1)) A out0,
       c.sub (c.shift (c.n 1)) B out1,
       c.sub (c.repl (c.n 1) (c.p (c.join (c.join (c.join (c.atom (c.encHead .left)) out0) out1) (c.v (c.n 0))) c.nil)) D out2,
       c.sub (c.repl (c.n 1) (c.p (c.join (c.join (c.join (c.atom (c.encHead .right)) out0) out1) (c.v (c.n 0))) c.nil)) D out3,
       c.sub (c.repl c.nil (c.seq [t])) D out4]
  | form_natRec (D z s t out0 out1 out2 : M) : Clause (c.form c.full (c.encHead .natRec) (c.seq [(c.arg (c.seq [(c.atom (c.encHead .nat))]) D c.nil),(c.arg (c.seq []) z (c.someC out0)),(c.arg (c.seq [D,(c.atom (c.encHead .nat))]) s (c.someC out1)),(c.arg (c.seq []) t (c.someC (c.atom (c.encHead .nat))))]) (c.join (c.join (c.join (c.join (c.atom (c.encHead .natRec)) (c.scope D)) z) (c.scope (c.scope s))) t) (c.someC out2))
      [c.sub (c.repl c.nil (c.seq [(c.atom (c.encHead .zero))])) D out0,
       c.sub (c.repl (c.n 2) (c.p (c.join (c.atom (c.encHead .succ)) (c.v (c.n 1))) c.nil)) D out1,
       c.sub (c.repl c.nil (c.seq [t])) D out2]
  | form_el (mode a : M) : Clause (c.form mode (c.encHead .el) (c.seq [(c.arg (c.seq []) a (c.someC (c.atom (c.encHead .univ))))]) (c.join (c.atom (c.encHead .el)) a) c.nil)
      []
  | form_cVoid : Clause (c.form c.full (c.encHead .cVoid) (c.seq []) (c.atom (c.encHead .cVoid)) (c.someC (c.atom (c.encHead .univ))))
      []
  | form_cUnit : Clause (c.form c.full (c.encHead .cUnit) (c.seq []) (c.atom (c.encHead .cUnit)) (c.someC (c.atom (c.encHead .univ))))
      []
  | form_cNat : Clause (c.form c.full (c.encHead .cNat) (c.seq []) (c.atom (c.encHead .cNat)) (c.someC (c.atom (c.encHead .univ))))
      []
  | form_cPlus (a b : M) : Clause (c.form c.full (c.encHead .cPlus) (c.seq [(c.arg (c.seq []) a (c.someC (c.atom (c.encHead .univ)))),(c.arg (c.seq []) b (c.someC (c.atom (c.encHead .univ))))]) (c.join (c.join (c.atom (c.encHead .cPlus)) a) b) (c.someC (c.atom (c.encHead .univ))))
      []
  | form_cPi (mode a b : M) : Clause (c.form mode (c.encHead .cPi) (c.seq [(c.arg (c.seq []) a (c.someC (c.atom (c.encHead .univ)))),(c.arg (c.seq [(c.join (c.atom (c.encHead .el)) a)]) b (c.someC (c.atom (c.encHead .univ))))]) (c.join (c.join (c.atom (c.encHead .cPi)) a) (c.scope b)) (c.someC (c.atom (c.encHead .univ))))
      []
  | form_cSigma (mode a b : M) : Clause (c.form mode (c.encHead .cSigma) (c.seq [(c.arg (c.seq []) a (c.someC (c.atom (c.encHead .univ)))),(c.arg (c.seq [(c.join (c.atom (c.encHead .el)) a)]) b (c.someC (c.atom (c.encHead .univ))))]) (c.join (c.join (c.atom (c.encHead .cSigma)) a) (c.scope b)) (c.someC (c.atom (c.encHead .univ))))
      []
  | form_cTree (a b : M) : Clause (c.form c.full (c.encHead .cTree) (c.seq [(c.arg (c.seq []) a (c.someC (c.atom (c.encHead .univ)))),(c.arg (c.seq [(c.join (c.atom (c.encHead .el)) a)]) b (c.someC (c.atom (c.encHead .univ))))]) (c.join (c.join (c.atom (c.encHead .cTree)) a) (c.scope b)) (c.someC (c.atom (c.encHead .univ))))
      []
  | form_cId (mode a u v : M) : Clause (c.form mode (c.encHead .cId) (c.seq [(c.arg (c.seq []) a (c.someC (c.atom (c.encHead .univ)))),(c.arg (c.seq []) u (c.someC (c.join (c.atom (c.encHead .el)) a))),(c.arg (c.seq []) v (c.someC (c.join (c.atom (c.encHead .el)) a)))]) (c.join (c.join (c.join (c.atom (c.encHead .cId)) a) u) v) (c.someC (c.atom (c.encHead .univ))))
      []
  | form_sup (A B a f out0 out1 : M) : Clause (c.form c.full (c.encHead .sup) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq [A]) B c.nil),(c.arg (c.seq []) a (c.someC A)),(c.arg (c.seq []) f (c.someC (c.join (c.join (c.atom (c.encHead .pi)) out0) (c.scope out1))))]) (c.join (c.join (c.join (c.join (c.atom (c.encHead .sup)) A) (c.scope B)) a) f) (c.someC (c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B))))
      [c.sub (c.repl c.nil (c.seq [a])) B out0,
       c.sub (c.shift (c.n 1)) (c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B)) out1]
  | form_treeRec (A B D d w out0 out1 out2 out3 out4 out5 out6 out7 out8 out9 : M) : Clause (c.form c.full (c.encHead .treeRec) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq [A]) B c.nil),(c.arg (c.seq [(c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B))]) D c.nil),(c.arg (c.seq [(c.join (c.join (c.atom (c.encHead .pi)) out0) (c.scope out3)),(c.join (c.join (c.atom (c.encHead .pi)) B) (c.scope out5)),A]) d (c.someC out8)),(c.arg (c.seq []) w (c.someC (c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B))))]) (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .treeRec)) A) (c.scope B)) (c.scope D)) (c.scope (c.scope (c.scope d)))) w) (c.someC out9))
      [c.sub (c.shift (c.n 1)) B out0,
       c.sub (c.shift (c.n 2)) B out1,
       c.sub (c.shift (c.n 4)) (c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B)) out2,
       c.sub (c.repl (c.n 3) (c.p (c.join (c.join (c.join (c.join (c.atom (c.encHead .app)) out1) (c.scope out2)) (c.v (c.n 1))) (c.v (c.n 0))) c.nil)) D out3,
       c.sub (c.shift (c.n 1)) (c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B)) out4,
       c.sub (c.shift (c.n 1)) out4 out5,
       c.sub (c.shift (c.n 3)) A out6,
       c.sub (c.lifts 1 (c.shift (c.n 3))) B out7,
       c.sub (c.repl (c.n 3) (c.p (c.join (c.join (c.join (c.join (c.atom (c.encHead .sup)) out6) (c.scope out7)) (c.v (c.n 2))) (c.v (c.n 1))) c.nil)) D out8,
       c.sub (c.repl c.nil (c.seq [w])) D out9]
  | law_beta (mode A B b a out0 out1 : M) : Clause (c.law mode (c.encLaw .beta) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq [A]) B c.nil),(c.arg (c.seq [A]) b (c.someC B)),(c.arg (c.seq []) a (c.someC A))]) (c.join (c.join (c.join (c.join (c.atom (c.encHead .app)) A) (c.scope B)) (c.join (c.join (c.join (c.atom (c.encHead .lam)) A) (c.scope B)) (c.scope b))) a) out0 (c.someC out1))
      [c.sub (c.repl c.nil (c.seq [a])) b out0,
       c.sub (c.repl c.nil (c.seq [a])) B out1]
  | law_eta (mode A B f out0 out1 out2 : M) : Clause (c.law mode (c.encLaw .eta) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq [A]) B c.nil),(c.arg (c.seq []) f (c.someC (c.join (c.join (c.atom (c.encHead .pi)) A) (c.scope B))))]) (c.join (c.join (c.join (c.atom (c.encHead .lam)) A) (c.scope B)) (c.scope (c.join (c.join (c.join (c.join (c.atom (c.encHead .app)) out0) (c.scope out1)) out2) (c.v (c.n 0))))) f (c.someC (c.join (c.join (c.atom (c.encHead .pi)) A) (c.scope B))))
      [c.sub (c.shift (c.n 1)) A out0,
       c.sub (c.lifts 1 (c.shift (c.n 1))) B out1,
       c.sub (c.shift (c.n 1)) f out2]
  | law_first (mode A B a b out0 : M) : Clause (c.law mode (c.encLaw .first) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq [A]) B c.nil),(c.arg (c.seq []) a (c.someC A)),(c.arg (c.seq []) b (c.someC out0))]) (c.join (c.join (c.join (c.atom (c.encHead .fst)) A) (c.scope B)) (c.join (c.join (c.join (c.join (c.atom (c.encHead .pair)) A) (c.scope B)) a) b)) a (c.someC A))
      [c.sub (c.repl c.nil (c.seq [a])) B out0]
  | law_second (mode A B a b out0 : M) : Clause (c.law mode (c.encLaw .second) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq [A]) B c.nil),(c.arg (c.seq []) a (c.someC A)),(c.arg (c.seq []) b (c.someC out0))]) (c.join (c.join (c.join (c.atom (c.encHead .snd)) A) (c.scope B)) (c.join (c.join (c.join (c.join (c.atom (c.encHead .pair)) A) (c.scope B)) a) b)) b (c.someC out0))
      [c.sub (c.repl c.nil (c.seq [a])) B out0]
  | law_pairEta (mode A B v : M) : Clause (c.law mode (c.encLaw .pairEta) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq [A]) B c.nil),(c.arg (c.seq []) v (c.someC (c.join (c.join (c.atom (c.encHead .sigma)) A) (c.scope B))))]) (c.join (c.join (c.join (c.join (c.atom (c.encHead .pair)) A) (c.scope B)) (c.join (c.join (c.join (c.atom (c.encHead .fst)) A) (c.scope B)) v)) (c.join (c.join (c.join (c.atom (c.encHead .snd)) A) (c.scope B)) v)) v (c.someC (c.join (c.join (c.atom (c.encHead .sigma)) A) (c.scope B))))
      []
  | law_basedRefl (mode A a D d out0 out1 out2 : M) : Clause (c.law mode (c.encLaw .basedRefl) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq []) a (c.someC A)),(c.arg (c.seq [(c.join (c.join (c.join (c.atom (c.encHead .ident)) out0) out1) (c.v (c.n 0))),A]) D c.nil),(c.arg (c.seq []) d (c.someC out2))]) (c.join (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .based)) A) a) (c.scope (c.scope D))) d) a) (c.join (c.join (c.atom (c.encHead .refl)) A) a)) d (c.someC out2))
      [c.sub (c.shift (c.n 1)) A out0,
       c.sub (c.shift (c.n 1)) a out1,
       c.sub (c.repl c.nil (c.seq [(c.join (c.join (c.atom (c.encHead .refl)) A) a),a])) D out2]
  | law_atStar (D d out0 : M) : Clause (c.law c.full (c.encLaw .atStar) (c.seq [(c.arg (c.seq [(c.atom (c.encHead .unit))]) D c.nil),(c.arg (c.seq []) d (c.someC out0))]) (c.join (c.join (c.join (c.atom (c.encHead .unitRec)) (c.scope D)) d) (c.atom (c.encHead .star))) d (c.someC out0))
      [c.sub (c.repl c.nil (c.seq [(c.atom (c.encHead .star))])) D out0]
  | law_left (A B D l r a out0 out1 out2 out3 out4 out5 : M) : Clause (c.law c.full (c.encLaw .left) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq []) B c.nil),(c.arg (c.seq [(c.join (c.join (c.atom (c.encHead .plus)) A) B)]) D c.nil),(c.arg (c.seq [A]) l (c.someC out2)),(c.arg (c.seq [B]) r (c.someC out3)),(c.arg (c.seq []) a (c.someC A))]) (c.join (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .cases)) A) B) (c.scope D)) (c.scope l)) (c.scope r)) (c.join (c.join (c.join (c.atom (c.encHead .left)) A) B) a)) out4 (c.someC out5))
      [c.sub (c.shift (c.n 1)) A out0,
       c.sub (c.shift (c.n 1)) B out1,
       c.sub (c.repl (c.n 1) (c.p (c.join (c.join (c.join (c.atom (c.encHead .left)) out0) out1) (c.v (c.n 0))) c.nil)) D out2,
       c.sub (c.repl (c.n 1) (c.p (c.join (c.join (c.join (c.atom (c.encHead .right)) out0) out1) (c.v (c.n 0))) c.nil)) D out3,
       c.sub (c.repl c.nil (c.seq [a])) l out4,
       c.sub (c.repl c.nil (c.seq [(c.join (c.join (c.join (c.atom (c.encHead .left)) A) B) a)])) D out5]
  | law_right (A B D l r b out0 out1 out2 out3 out4 out5 : M) : Clause (c.law c.full (c.encLaw .right) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq []) B c.nil),(c.arg (c.seq [(c.join (c.join (c.atom (c.encHead .plus)) A) B)]) D c.nil),(c.arg (c.seq [A]) l (c.someC out2)),(c.arg (c.seq [B]) r (c.someC out3)),(c.arg (c.seq []) b (c.someC B))]) (c.join (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .cases)) A) B) (c.scope D)) (c.scope l)) (c.scope r)) (c.join (c.join (c.join (c.atom (c.encHead .right)) A) B) b)) out4 (c.someC out5))
      [c.sub (c.shift (c.n 1)) A out0,
       c.sub (c.shift (c.n 1)) B out1,
       c.sub (c.repl (c.n 1) (c.p (c.join (c.join (c.join (c.atom (c.encHead .left)) out0) out1) (c.v (c.n 0))) c.nil)) D out2,
       c.sub (c.repl (c.n 1) (c.p (c.join (c.join (c.join (c.atom (c.encHead .right)) out0) out1) (c.v (c.n 0))) c.nil)) D out3,
       c.sub (c.repl c.nil (c.seq [b])) r out4,
       c.sub (c.repl c.nil (c.seq [(c.join (c.join (c.join (c.atom (c.encHead .right)) A) B) b)])) D out5]
  | law_atZero (D z s out0 out1 : M) : Clause (c.law c.full (c.encLaw .atZero) (c.seq [(c.arg (c.seq [(c.atom (c.encHead .nat))]) D c.nil),(c.arg (c.seq []) z (c.someC out0)),(c.arg (c.seq [D,(c.atom (c.encHead .nat))]) s (c.someC out1))]) (c.join (c.join (c.join (c.join (c.atom (c.encHead .natRec)) (c.scope D)) z) (c.scope (c.scope s))) (c.atom (c.encHead .zero))) z (c.someC out0))
      [c.sub (c.repl c.nil (c.seq [(c.atom (c.encHead .zero))])) D out0,
       c.sub (c.repl (c.n 2) (c.p (c.join (c.atom (c.encHead .succ)) (c.v (c.n 1))) c.nil)) D out1]
  | law_atSucc (D z s n out0 out1 out2 out3 : M) : Clause (c.law c.full (c.encLaw .atSucc) (c.seq [(c.arg (c.seq [(c.atom (c.encHead .nat))]) D c.nil),(c.arg (c.seq []) z (c.someC out0)),(c.arg (c.seq [D,(c.atom (c.encHead .nat))]) s (c.someC out1)),(c.arg (c.seq []) n (c.someC (c.atom (c.encHead .nat))))]) (c.join (c.join (c.join (c.join (c.atom (c.encHead .natRec)) (c.scope D)) z) (c.scope (c.scope s))) (c.join (c.atom (c.encHead .succ)) n)) out2 (c.someC out3))
      [c.sub (c.repl c.nil (c.seq [(c.atom (c.encHead .zero))])) D out0,
       c.sub (c.repl (c.n 2) (c.p (c.join (c.atom (c.encHead .succ)) (c.v (c.n 1))) c.nil)) D out1,
       c.sub (c.repl c.nil (c.seq [(c.join (c.join (c.join (c.join (c.atom (c.encHead .natRec)) (c.scope D)) z) (c.scope (c.scope s))) n),n])) s out2,
       c.sub (c.repl c.nil (c.seq [(c.join (c.atom (c.encHead .succ)) n)])) D out3]
  | law_atSup (A B D d a f out0 out1 out2 out3 out4 out5 out6 out7 out8 out9 out10 out11 out12 out13 out14 out15 out16 out17 out18 out19 : M) : Clause (c.law c.full (c.encLaw .atSup) (c.seq [(c.arg (c.seq []) A c.nil),(c.arg (c.seq [A]) B c.nil),(c.arg (c.seq [(c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B))]) D c.nil),(c.arg (c.seq [(c.join (c.join (c.atom (c.encHead .pi)) out0) (c.scope out3)),(c.join (c.join (c.atom (c.encHead .pi)) B) (c.scope out5)),A]) d (c.someC out8)),(c.arg (c.seq []) a (c.someC A)),(c.arg (c.seq []) f (c.someC (c.join (c.join (c.atom (c.encHead .pi)) out9) (c.scope out4))))]) (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .treeRec)) A) (c.scope B)) (c.scope D)) (c.scope (c.scope (c.scope d)))) (c.join (c.join (c.join (c.join (c.atom (c.encHead .sup)) A) (c.scope B)) a) f)) out18 (c.someC out19))
      [c.sub (c.shift (c.n 1)) B out0,
       c.sub (c.shift (c.n 2)) B out1,
       c.sub (c.shift (c.n 4)) (c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B)) out2,
       c.sub (c.repl (c.n 3) (c.p (c.join (c.join (c.join (c.join (c.atom (c.encHead .app)) out1) (c.scope out2)) (c.v (c.n 1))) (c.v (c.n 0))) c.nil)) D out3,
       c.sub (c.shift (c.n 1)) (c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B)) out4,
       c.sub (c.shift (c.n 1)) out4 out5,
       c.sub (c.shift (c.n 3)) A out6,
       c.sub (c.lifts 1 (c.shift (c.n 3))) B out7,
       c.sub (c.repl (c.n 3) (c.p (c.join (c.join (c.join (c.join (c.atom (c.encHead .sup)) out6) (c.scope out7)) (c.v (c.n 2))) (c.v (c.n 1))) c.nil)) D out8,
       c.sub (c.repl c.nil (c.seq [a])) B out9,
       c.sub (c.shift (c.n 1)) out9 out10,
       c.sub (c.shift (c.n 2)) (c.join (c.join (c.atom (c.encHead .tree)) A) (c.scope B)) out11,
       c.sub (c.shift (c.n 1)) f out12,
       c.sub (c.repl (c.n 1) (c.p (c.join (c.join (c.join (c.join (c.atom (c.encHead .app)) out10) (c.scope out11)) out12) (c.v (c.n 0))) c.nil)) D out13,
       c.sub (c.shift (c.n 1)) A out14,
       c.sub (c.lifts 1 (c.shift (c.n 1))) B out15,
       c.sub (c.lifts 1 (c.shift (c.n 1))) D out16,
       c.sub (c.lifts 3 (c.shift (c.n 1))) d out17,
       c.sub (c.repl c.nil (c.seq [(c.join (c.join (c.join (c.atom (c.encHead .lam)) out9) (c.scope out13)) (c.scope (c.join (c.join (c.join (c.join (c.join (c.atom (c.encHead .treeRec)) out14) (c.scope out15)) (c.scope out16)) (c.scope (c.scope (c.scope out17)))) (c.join (c.join (c.join (c.join (c.atom (c.encHead .app)) out10) (c.scope out11)) out12) (c.v (c.n 0)))))),f,a])) d out18,
       c.sub (c.repl c.nil (c.seq [(c.join (c.join (c.join (c.join (c.atom (c.encHead .sup)) A) (c.scope B)) a) f)])) D out19]
  | law_cVoid : Clause (c.law c.full (c.encLaw .cVoid) (c.seq []) (c.join (c.atom (c.encHead .el)) (c.atom (c.encHead .cVoid))) (c.atom (c.encHead .void)) c.nil)
      []
  | law_cUnit : Clause (c.law c.full (c.encLaw .cUnit) (c.seq []) (c.join (c.atom (c.encHead .el)) (c.atom (c.encHead .cUnit))) (c.atom (c.encHead .unit)) c.nil)
      []
  | law_cNat : Clause (c.law c.full (c.encLaw .cNat) (c.seq []) (c.join (c.atom (c.encHead .el)) (c.atom (c.encHead .cNat))) (c.atom (c.encHead .nat)) c.nil)
      []
  | law_cPlus (a b : M) : Clause (c.law c.full (c.encLaw .cPlus) (c.seq [(c.arg (c.seq []) a (c.someC (c.atom (c.encHead .univ)))),(c.arg (c.seq []) b (c.someC (c.atom (c.encHead .univ))))]) (c.join (c.atom (c.encHead .el)) (c.join (c.join (c.atom (c.encHead .cPlus)) a) b)) (c.join (c.join (c.atom (c.encHead .plus)) (c.join (c.atom (c.encHead .el)) a)) (c.join (c.atom (c.encHead .el)) b)) c.nil)
      []
  | law_cPi (mode a b : M) : Clause (c.law mode (c.encLaw .cPi) (c.seq [(c.arg (c.seq []) a (c.someC (c.atom (c.encHead .univ)))),(c.arg (c.seq [(c.join (c.atom (c.encHead .el)) a)]) b (c.someC (c.atom (c.encHead .univ))))]) (c.join (c.atom (c.encHead .el)) (c.join (c.join (c.atom (c.encHead .cPi)) a) (c.scope b))) (c.join (c.join (c.atom (c.encHead .pi)) (c.join (c.atom (c.encHead .el)) a)) (c.scope (c.join (c.atom (c.encHead .el)) b))) c.nil)
      []
  | law_cSigma (mode a b : M) : Clause (c.law mode (c.encLaw .cSigma) (c.seq [(c.arg (c.seq []) a (c.someC (c.atom (c.encHead .univ)))),(c.arg (c.seq [(c.join (c.atom (c.encHead .el)) a)]) b (c.someC (c.atom (c.encHead .univ))))]) (c.join (c.atom (c.encHead .el)) (c.join (c.join (c.atom (c.encHead .cSigma)) a) (c.scope b))) (c.join (c.join (c.atom (c.encHead .sigma)) (c.join (c.atom (c.encHead .el)) a)) (c.scope (c.join (c.atom (c.encHead .el)) b))) c.nil)
      []
  | law_cTree (a b : M) : Clause (c.law c.full (c.encLaw .cTree) (c.seq [(c.arg (c.seq []) a (c.someC (c.atom (c.encHead .univ)))),(c.arg (c.seq [(c.join (c.atom (c.encHead .el)) a)]) b (c.someC (c.atom (c.encHead .univ))))]) (c.join (c.atom (c.encHead .el)) (c.join (c.join (c.atom (c.encHead .cTree)) a) (c.scope b))) (c.join (c.join (c.atom (c.encHead .tree)) (c.join (c.atom (c.encHead .el)) a)) (c.scope (c.join (c.atom (c.encHead .el)) b))) c.nil)
      []
  | law_cId (mode a u v : M) : Clause (c.law mode (c.encLaw .cId) (c.seq [(c.arg (c.seq []) a (c.someC (c.atom (c.encHead .univ)))),(c.arg (c.seq []) u (c.someC (c.join (c.atom (c.encHead .el)) a))),(c.arg (c.seq []) v (c.someC (c.join (c.atom (c.encHead .el)) a)))]) (c.join (c.atom (c.encHead .el)) (c.join (c.join (c.join (c.atom (c.encHead .cId)) a) u) v)) (c.join (c.join (c.join (c.atom (c.encHead .ident)) (c.join (c.atom (c.encHead .el)) a)) u) v) c.nil)
      []

/-- Ordinary finite inference in the table. -/
inductive FiniteProof : M → Prop where
  | step {x ps} : c.Clause x ps → (∀ y ∈ ps, FiniteProof y) → FiniteProof x

/-- Child entries carry the child conclusion and its ordered list of subproofs. -/
def Node (x : M) (P : M → Prop) :=
  ∃ (j : M) (ps : List (M × M)), c.Clause j (ps.map Prod.fst) ∧
    x = c.p j (c.seq (ps.map fun q => c.p q.1 q.2)) ∧
    ∀ q ∈ ps, P (c.p q.1 q.2)

/-- Every nonempty marked part of the support admits a checked node
with all children in the unmarked part. The clause fixes the list
length, so the list quantifier in Node is a finite case distinction. -/
def Support (E : M → M → Prop) (S : M) :=
  ∀ B, (∃ x, E x S ∧ E x B) →
    ∃ x, E x S ∧ E x B ∧ c.Node x (fun y => E y S ∧ ¬ E y B)
def Checked (E : M → M → Prop) (x : M) :=
  ∃ S, E x S ∧ c.Support E S
def Accepted (E : M → M → Prop) (j : M) :=
  ∃ l, c.Checked E (c.p j l)

def fragment : Rules where
  formation := smallHead
  computation := smallLaw
  extension := fun _ _ => False

end Alphabet

structure Definition where
  telescope : Ctx
  body : Expr
  classifier : Option Expr

abbrev Env := List Definition
def invoke (i : Nat) (xs : List Expr) :=
  xs.foldr (fun x t => Expr.join t x) (.atom (.extra i))

-- Component judgments are listed from the newest to the oldest.
inductive Actual (g : Ctx) : Ctx → List Expr → List Judgment → Prop where
  | nil : Actual g [] [] [.valid g]
  | cons {d xs ps a x} : Actual g d xs ps →
      Actual g (a::d) (x::xs) (ty d a :: tm g x (inst a xs) :: ps)

inductive Parallel (g : Ctx) : Ctx → List Expr → List Expr → List Judgment → Prop where
  | nil : Parallel g [] [] [] [.valid g]
  | cons {d xs ys ps a x y} : Parallel g d xs ys ps →
      Parallel g (a::d) (x::xs) (y::ys)
        (ty d a :: tm g x (inst a xs) :: tm g y (inst a ys) :: tmEq g x y (inst a xs) :: ps)

inductive Extra (e : Env) : List Judgment → Judgment → Prop where
  | useDef {l r d g xs ps} : e = l ++ d :: r → Actual g d.telescope xs ps →
      Extra e ps (.has g (invoke r.length xs) (d.classifier.map fun a => inst a xs))
  | unfoldDef {l r d g xs ps} : e = l ++ d :: r → Actual g d.telescope xs ps →
      Extra e ps (.equal g (invoke r.length xs) (inst d.body xs) (d.classifier.map fun a => inst a xs))
  | congrDef {l r d g xs ys ps} : e = l ++ d :: r → Parallel g d.telescope xs ys ps →
      Extra e ps (.equal g (invoke r.length xs) (invoke r.length ys) (d.classifier.map fun a => inst a xs))

def extended (e : Env) : Rules := { base with extension := Extra e }
inductive Good : Env → Prop where
  | nil : Good []
  | cons {e} (d : Definition) : Good e → Provable (extended e) (.valid d.telescope) →
      Provable (extended e) (.has d.telescope d.body d.classifier) → Good (d::e)

namespace Alphabet
variable (c : Alphabet M)
def defs (e : Env) := c.seq (e.map fun d => c.decl (c.ctx d.telescope) (c.expr d.body) (c.opt d.classifier))
def Faithful :=
  (∀ i j a b, c.p i j = c.p a b → i = a ∧ j = b) ∧
  (∀ i j, c.p i j ≠ c.nil) ∧ Function.Injective c.expr ∧ Function.Injective c.jud
end Alphabet

namespace Expected
open Alphabet
def coding : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
  (∃ c, Realizes E c) ∧ ∀ c, Realizes E c → c.Faithful

def induction : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ (c : Alphabet M) (P : M → Prop), D E (fun s : Unit → M => P (s ())) →
    (∀ x, c.Node x P → P x) → ∀ x, c.Checked E x → P x

def assembly : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ (c : Alphabet M) (j ps), c.Clause j ps → (∀ x ∈ ps, c.Accepted E x) → c.Accepted E j

def substitution : Prop := ∀ {M : Type u} (c : Alphabet M) (t : Expr),
  (∀ k n, c.FiniteProof (c.sub (c.lifts k (c.shift (c.n n))) (c.expr t) (c.expr (under k n t)))) ∧
  ∀ k xs, c.FiniteProof (c.sub (c.repl (c.n k) (c.ctx xs)) (c.expr t) (c.expr (subst (env k xs) t)))

def tables : Prop := ∀ {M : Type u} (c : Alphabet M) (m : M),
  (∀ h xs t a, Form h xs t a → (m = c.full ∨ smallHead h) →
    c.FiniteProof (c.form m (c.encHead h) (c.args xs) (c.expr t) (c.opt a))) ∧
  ∀ h xs t r a, Compute h xs t r a → (m = c.full ∨ smallLaw h) →
    c.FiniteProof (c.law m (c.encLaw h) (c.args xs) (c.expr t) (c.expr r) (c.opt a))

def adequacy : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ (c : Alphabet M),
  (∀ j, T j → c.Accepted E (c.run c.full c.nil (c.jud j))) ∧
  (∀ j, Provable fragment j → c.Accepted E (c.run c.small c.nil (c.jud j))) ∧
  ∀ e, Good e → c.Accepted E (c.ok (c.defs e)) ∧
    ∀ j, Provable (extended e) j → c.Accepted E (c.run c.full (c.defs e) (c.jud j))

/-- Exact local verification, with a fixed bound on the number of
premises even in a nonstandard model. The largest clause is W computation. -/
def verification : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ c : Alphabet M, Realizes E c →
    (∀ j ps, c.Clause j ps → ps.length ≤ 20) ∧
    (∀ x, c.Checked E x ↔ c.Node x (c.Checked E)) ∧
    (∀ j, c.Accepted E j ↔ ∃ ps, c.Clause j ps ∧ ∀ y ∈ ps, c.Accepted E y) ∧
    ∀ (P : M → Prop), D E (fun s : Unit → M => P (s ())) →
      (∀ j ps, c.Clause j ps → (∀ y ∈ ps, P y) → P j) →
      ∀ j, c.Accepted E j → P j
end Expected
end PC2D1.FND04.TCodes

