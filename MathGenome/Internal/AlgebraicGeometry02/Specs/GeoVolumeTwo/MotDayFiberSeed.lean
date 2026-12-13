import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayFiberFaces
open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial
noncomputable section
universe v
namespace GeoVolumeTwo.MotDayFiberRectification.Frames
open Mot MotDay.Core Cone Initial Matching MotDayPowerTransport MotDay.Operations
variable {n m : SimplexCategory} {C : SSet.{v}} [C.Quasicategory]
  {D : SymmetricMonoidal.{v}} {c : Coordinates D C} {x : Chain.{v} n}
  {P : Partial c x}

namespace Seed
abbrev last (n : SimplexCategory) : Mot.Index n := Fin.last n.len
abbrev composite (x : Chain.{v} n) : Fin (x.obj 0).size → Option (Fin (x.obj (last n)).size) :=
  x.map (homOfLE (Fin.zero_le (last n)))
abbrev right (x : Chain.{v} n) : Piece.{v} n := (prismEnd Comparison.Base 1).app _ x
lemma fits (x : Chain.{v} n) : Fits x (right x) (𝟙 _) := fun _ _ _ => rfl
abbrev shiftOp (n : SimplexCategory) : n ⟶ ⦋n.len+1⦌ :=
  SimplexCategory.mkHom ⟨Fin.succ,fun _ _ h => Fin.succ_le_succ_iff.mpr h⟩
abbrev test (x : Chain.{v} n) (o : Fin (x.obj (last n)).size) :=
  Tests.prepend x (Bridge.inclusion (composite x) o)
end Seed
open Seed
structure Seed (P : Partial c x) (F : Faces P) where
  Y : Cone.Simplex.{v} n
  objects : ∀ i, (Y.ob i).val = power C (x.obj i).size
  act : ∀ {i j : Mot.Index n} {l} {s : Mot.Flag n l}, Admissible i j s →
    Family l (power C (x.obj i).size) (power C (x.obj j).size)
  read : ∀ {i j l s} (h : Admissible i j (s : Mot.Flag n l)), HEq (Y.act i j l s h) (act h)
  known : ∀ {i j l s} (h : Admissible i j (s : Mot.Flag n l)) d, act h = F.act (fits x) h d
  invariant : ∀ {i j l s} (h : Admissible i j (s : Mot.Flag n l)) (u : i ≤ j) o,
    Bridge.Invariant (x.map (homOfLE u)) o (act h ≫ entry C _ o)
  projections : n.len = 1 → ∀ p (i : Fin p) (a : ⦋1⦌ ⟶ n), Function.Surjective a.toOrderHom →
    pull x a = (nerve.edgeMk (inert.{v+1} p i)).edge →
    HEq (edgeFunctor (Y.restrict a)) (collect fun _ : Fin 1 => entry C p i)
  long : ∀ o {l} {s : Mot.Flag ⦋n.len+1⦌ l}, Admissible 0 (last n).succ s →
    Family l (power C (arity (composite x) o)) C
  core : ∀ o {l s} (h : Admissible 0 (last n).succ (s : Mot.Flag ⦋n.len+1⦌ l)), CoreFamily (long o h)
  natural : ∀ o {l s} (h : Admissible 0 (last n).succ (s : Mot.Flag ⦋n.len+1⦌ l))
    {q} (a : q ⟶ l) (g : Admissible 0 (last n).succ (s ∘ a.toOrderHom)),
    long o g = (stdSimplex.map a ▷ _) ≫ long o h
  prescribed : ∀ o (e : Fits x (test x o) (lower n)) {l s}
    (h : Admissible 0 (last n).succ (s : Mot.Flag ⦋n.len+1⦌ l)) d,
    long o h = F.act e h d ≫ entry C _ o
  cut : ∀ o (e : Fits x (test x o) (lower n)) (j : Mot.Index n) {l s t u}
    (h : Admissible 0 j.succ (s : Mot.Flag ⦋n.len+1⦌ l))
    (g : Admissible j (last n) (t : Mot.Flag n l)) (w : Admissible 0 (last n).succ u) d,
    (∀ r, u r = s r ∪ imageFlag (shiftOp n) t r) →
    ∀ y, run (long o w) y = run (act g ≫ entry C _ o) (run (F.act e h d) y)
  first : ∀ o {l s t u}
    (h : Admissible 0 (0 : Mot.Index n).succ (s : Mot.Flag ⦋n.len+1⦌ l))
    (g : Admissible 0 (last n) (t : Mot.Flag n l)) (w : Admissible 0 (last n).succ u),
    (∀ r, u r = s r ∪ imageFlag (shiftOp n) t r) →
    ∀ y, run (long o w) y = run (act g ≫ entry C _ o)
      ((Bridge.mixedEdge c (Bridge.inclusion (composite x) o)).app _ y)

def Expected.seed : Prop :=
  ∀ (C : SSet.{v}) [C.Quasicategory] (D : SymmetricMonoidal.{v}) (c : Coordinates D C),
    Strict c → ∀ k (x : Chain.{v} ⦋k⦌), (∀ Q, x ≠ Constant.chain Q ⦋k⦌) →
      ∀ (P : Partial c x) (F : Faces P), Nonempty (Seed P F)
end GeoVolumeTwo.MotDayFiberRectification.Frames
