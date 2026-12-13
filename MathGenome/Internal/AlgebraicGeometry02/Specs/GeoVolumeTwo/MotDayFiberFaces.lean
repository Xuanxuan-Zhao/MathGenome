import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayFiberFrames

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial
noncomputable section
universe v
namespace GeoVolumeTwo.MotDayFiberRectification.Frames
open Mot Cone Initial Matching MotDayPowerTransport MotDay.Operations
variable {n m l : SimplexCategory} {C : SSet.{v}} [C.Quasicategory]
  {D : SymmetricMonoidal.{v}} {c : Coordinates D C} {x : Chain.{v} n}

def Domain (z : Piece.{v} m) (α : m ⟶ n) (s : Mot.Flag m l) : Prop :=
  ∃ r : m ⟶ m, (∀ t, ∀ b ∈ s t, r.toOrderHom b = b) ∧
    Known (Prism.map r.op z) (r ≫ α)

structure Faces (P : Partial c x) where
  act : ∀ {m} {z : Piece.{v} m} {α : m ⟶ n}, Fits x z α →
    ∀ {i j : Mot.Index m} {l} {s : Mot.Flag m l}, Admissible i j s → Domain z α s →
      Family l (power C (z.1.obj i).size) (power C (z.1.obj j).size)
  prescribed : ∀ {m} {z : Piece.{v} m} {α : m ⟶ n} (e : Fits x z α)
    {i j l s} (h : Admissible i j (s : Mot.Flag m l)) (d : Domain z α s)
    (r : m ⟶ m), (∀ t, ∀ b ∈ s t, r.toOrderHom b = b) →
    ∀ k, HEq (act e h d) ((P.get _ _ _ (e.pre r) k).act i j l s h)
  inv : ∀ {m} {z : Piece.{v} m} {α : m ⟶ n} (e : Fits x z α)
    {i j l s} (h : Admissible i j (s : Mot.Flag m l)) d, CoreFamily (act e h d)
  natural : ∀ {m} {z : Piece.{v} m} {α : m ⟶ n} (e : Fits x z α)
    {i j l s} (h : Admissible i j (s : Mot.Flag m l)) d {q} (a : q ⟶ l)
    (g : Admissible i j (s ∘ a.toOrderHom)) b,
    act e g b = (stdSimplex.map a ▷ _) ≫ act e h d
  unit : ∀ {m} {z : Piece.{v} m} {α : m ⟶ n} (e : Fits x z α)
    {i l s} (h : Admissible i i (s : Mot.Flag m l)) d, (∀ t, s t = {i}) →
    ∀ y, run (act e h d) y = y
  comp : ∀ {m} {z : Piece.{v} m} {α : m ⟶ n} (e : Fits x z α)
    {i j k l s t u} (h : Admissible i j (s : Mot.Flag m l)) (g : Admissible j k t)
    (w : Admissible i k u) d b a, (∀ r, u r = s r ∪ t r) →
    ∀ y, run (act e w a) y = run (act e g b) (run (act e h d) y)
  labels : ∀ {m} {z : Piece.{v} m} {α β : m ⟶ n} (e : Fits x z α) (f : Fits x z β),
    Agree z α β → ∀ {i j l s} (h : Admissible i j (s : Mot.Flag m l)) d b,
    act e h d = act f h b
  restrict : ∀ {m} {z : Piece.{v} m} {α : m ⟶ n} (e : Fits x z α)
    {q} (a : q ⟶ m) {i j l s} (h : Admissible i j (s : Mot.Flag q l)) d b,
    act (e.pre a) h d = act e (admissible_image a h) b
  compare : ∀ {m} {z w : Piece.{v} m} {α : m ⟶ n} (e : Fits x z α) (f : Fits x w α)
    {a}, Cut (stdSimplex.asOrderHom z.2) a → Cut (stdSimplex.asOrderHom w.2) a →
    ∀ {i j}, i ≤ a → a < j → ∀ {o p}, Live.Linked z w a j o p →
    ∀ {l s} (h : Admissible i j (s : Mot.Flag m l)) d b,
    HEq (act e h d ≫ entry C _ o) (act f h b ≫ entry C _ p)
  invariant : ∀ {m} {z : Piece.{v} m} {α : m ⟶ n} (e : Fits x z α)
    {i j l s} (h : Admissible i j (s : Mot.Flag m l)) d, OnRight z i →
    ∀ (u : i ≤ j) o, Bridge.Invariant (z.1.map (homOfLE u)) o (act e h d ≫ entry C _ o)

def Expected.faces : Prop :=
  ∀ (C : SSet.{v}) [C.Quasicategory] (D : SymmetricMonoidal.{v}) (c : Coordinates D C),
    Strict c → ∀ k (x : Chain.{v} ⦋k⦌), (∀ Q, x ≠ Constant.chain Q ⦋k⦌) →
      ∀ P : Partial c x, Nonempty (Faces P)
end GeoVolumeTwo.MotDayFiberRectification.Frames
