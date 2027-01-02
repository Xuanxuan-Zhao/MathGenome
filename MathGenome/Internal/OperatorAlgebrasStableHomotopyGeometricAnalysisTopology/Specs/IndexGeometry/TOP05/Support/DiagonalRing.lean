import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Symmetric

noncomputable section
open CategoryTheory Opposite
open scoped Simplicial
namespace IndexGeometry.TOP05.DiagonalSpec
open PermutationSpec SymmetricSpec

abbrev E (a b : ℕ) := Fin a ≃ Fin b
abbrev V (R : Sim) (a : ℕ) (q : Deg) := (R.level a).obj.obj q
abbrev T (q : Deg) := Fin 3 → Edge q
abbrev Args (k : ℕ) (q : Deg) := Fin k → T q
def endpt (q : Deg) (i : Fin 2) : Edge q :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋1⦌ i)
def bad {q : Deg} (s : T q) := ∃ j i, s j = endpt q i
def res {p q : Deg} (f : p ⟶ q) (s : T p) : T q :=
  fun i => (Δ[1] : SSet.{0}).map f (s i)

structure ClassMap (R : Sim) where
  val : ∀ q, T q → V R 1 q
  base : ∀ q s, bad s → val q s = (R.level 1).pt q
  nat : ∀ {p q} (f : p ⟶ q) s, (R.level 1).obj.map f (val p s) = val q (res f s)

/-- Simplices of the based internal hom, using the smash universal property
on triples of edges. At k = 0 there is no vanishing condition. -/
@[ext] structure Level (R : Sim) (k : ℕ) (p : Deg) where
  ev : ∀ q, (p ⟶ q) → Args k q → V R (k+k) q
  base : ∀ q f s, (∃ i, bad (s i)) → ev q f s = (R.level (k+k)).pt q
  nat : ∀ {q r} (f : p ⟶ q) (g : q ⟶ r) s,
    (R.level (k+k)).obj.map g (ev q f s) = ev r (f ≫ g) (res g ∘ s)

variable {R : Sim} {a b c d : ℕ} {p q : Deg}
def rest (f : p ⟶ q) (y : Level R a p) : Level R a q where
  ev _ g := y.ev _ (f ≫ g)
  base _ g := y.base _ (f ≫ g)
  nat g h s := by rw [y.nat, Category.assoc]

def pt (R : Sim) (a : ℕ) (p : Deg) : Level R a p where
  ev q _ _ := (R.level _).pt q
  base := by intros; rfl
  nat _ g _ := (R.level _).nat g

def block (e : E a c) (f : E b d) : E (a+b) (c+d) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e f).trans finSumFinEquiv)

def shuffle (a b c d : ℕ) : E ((a+b)+(c+d)) ((a+c)+(b+d)) :=
    (finSumFinEquiv.symm.trans
      ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
        ((Equiv.sumSumSumComm _ _ _ _).trans
          ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv))))

def power (r : SymRing R) (x : ClassMap R) (q : Deg) :
    ∀ k, Args k q → V R k q :=
  Nat.rec (motive := fun k => Args k q → V R k q) (fun _ => r.one q)
    (fun n ih s => r.pair q n 1 (ih (s ∘ Fin.castSucc)) (x.val q (s (Fin.last n))))

def susp (r : SymRing R) (q : Deg) (s : Edge q) : V R 1 q :=
  R.act ⟨_,.susp s⟩ (r.one q)

/-- Schwede I, Definition 1.3, in based simplicial sets. The degree-one
unit gives the structure maps by right multiplication (Remark 1.6). -/
structure Data (R : Sim) where
  act : ∀ {a b p}, E a b → Level R a p → Level R b p
  mul : ∀ {a b p}, Level R a p → Level R b p → Level R (a+b) p
  one : ∀ p, Level R 0 p
  unit : ∀ p, Edge p → Level R 1 p
  loc : ∀ {a p}, V R a p → Level R a p

structure Laws (r : SymRing R) (x : ClassMap R) (L : Data R) : Prop where
  restId : ∀ {a p} (y : Level R a p), rest (𝟙 p) y = y
  restComp : ∀ {a p q t} (f : p ⟶ q) (g : q ⟶ t) (y : Level R a p), rest g (rest f y) = rest (f ≫ g) y
  action : ∀ {a b p} (e : E a b) (y : Level R a p) q f s,
    (L.act e y).ev q f s = R.act (perm q (block e e)) (y.ev q f (s ∘ e))
  product : ∀ {a b p} (y : Level R a p) (z : Level R b p) q f s,
    (L.mul y z).ev q f s = R.act (perm q (shuffle a a b b))
      (r.pair q _ _ (y.ev q f (s ∘ Fin.castAdd b)) (z.ev q f (s ∘ Fin.natAdd a)))
  formula : ∀ {a p} (y : V R a p) q (f : p ⟶ q) s,
    (L.loc y).ev q f s = r.pair q a a (power r x q a s) ((R.level a).obj.map f y)
  id : ∀ {a p} (y : Level R a p), L.act (Equiv.refl _) y = y
  comp : ∀ {a b c p} (e : E a b) (f : E b c) (y : Level R a p),
    L.act f (L.act e y) = L.act (e.trans f) y
  actNat : ∀ {a b p q} (f : p ⟶ q) (e : E a b) (y : Level R a p),
    rest f (L.act e y) = L.act e (rest f y)
  actPt : ∀ {a b p} (e : E a b), L.act e (pt R a p) = pt R b p
  mulNat : ∀ {a b p q} (f : p ⟶ q) (y : Level R a p) (z : Level R b p),
    rest f (L.mul y z) = L.mul (rest f y) (rest f z)
  left : ∀ {a b p} (y : Level R b p), L.mul (pt R a p) y = pt R _ p
  right : ∀ {a b p} (y : Level R a p), L.mul y (pt R b p) = pt R _ p
  equiv : ∀ {a b c d p} (e : E a c) (f : E b d) (y : Level R a p) (z : Level R b p),
    L.mul (L.act e y) (L.act f z) = L.act (block e f) (L.mul y z)
  oneNat : ∀ {p q} (f : p ⟶ q), rest f (L.one p) = L.one q
  rightUnit : ∀ {a p} (y : Level R a p), L.mul y (L.one p) = y
  leftUnit : ∀ {a p} (y : Level R a p), L.mul (L.one p) y = L.act (swapBlocks 0 a) y
  assoc : ∀ {a b c p} (y : Level R a p) (z : Level R b p) (w : Level R c p),
    L.mul (L.mul y z) w = L.act (finCongr (Nat.add_assoc a b c).symm) (L.mul y (L.mul z w))
  switch : ∀ {a b p} (y : Level R a p) (z : Level R b p),
    L.mul y z = L.act (swapBlocks a b) (L.mul z y)
  unitNat : ∀ {p q} (f : p ⟶ q) s, rest f (L.unit p s) = L.unit q ((Δ[1] : SSet.{0}).map f s)
  ends : ∀ p i, L.unit p (endpt p i) = pt R 1 p
  locNat : ∀ {a p q} (f : p ⟶ q) (y : V R a p), rest f (L.loc y) = L.loc ((R.level a).obj.map f y)
  locPt : ∀ a p, L.loc ((R.level a).pt p) = pt R a p
  locAct : ∀ {a b p} (e : E a b) (y : V R a p), L.loc (R.act (perm p e) y) = L.act e (L.loc y)
  locMul : ∀ {a b p} (y : V R a p) (z : V R b p),
    L.loc (r.pair p a b y z) = L.mul (L.loc y) (L.loc z)
  locOne : ∀ p, L.loc (r.one p) = L.one p
  locUnit : ∀ p s, L.loc (susp r p s) = L.unit p s
  stepMap : ∀ {a p} (s : Edge p) (y : V R a p), L.loc (R.act ⟨_,.susp s⟩ y) =
    L.act (finRotate (a+1)) (L.mul (L.loc y) (L.unit p s))

def result : Prop := ∀ (R : Sim) (r : SymRing R) (x : ClassMap R), ∃ L, Laws r x L

end IndexGeometry.TOP05.DiagonalSpec
