import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayStrongTransitions

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Long
open Opposite
open Mot SSet Transitions
variable {n l : SimplexCategory} {T U : SSet.{v+1}}
abbrev cell (n : SimplexCategory) := CoherentSimplex SSet.Quasicategory.{v} true n
abbrev panel (h : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}) :=
  uncurry (uncurry h)

def tile (h : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}) (x : base.obj (op n))
    (t : n ⟶ ⦋2⦌) (z : T.obj (op n)) : cell.{v} n :=
  (panel h).app _ (x,stdSimplex.objEquiv.symm t,z)

end GeoVolumeTwo.MotDay.Restriction.Relative.Long
namespace GeoVolumeTwo.MotDay.Restriction.Relative.Interpolation
open Opposite Mot SSet
variable {n l m : SimplexCategory} {i j k : Index n}

/-- A moving coherent simplex, with time in the universe of the hom objects. -/
structure Track (n : SimplexCategory) where
  ob : Index n → { X : SSet.{v} // X.Quasicategory }
  act : ∀ (i j : Index n) (m : SimplexCategory) (s : Flag n m), Admissible i j s →
    (Index m →o Fin 2) → Mot.Family m (ob i).val (ob j).val
  inv : ∀ i j m s h u, CoreFamily (act i j m s h u)
  natural : ∀ i j m s h u (l : SimplexCategory) (a : l ⟶ m)
    (g : Admissible i j (s ∘ a.toOrderHom)),
    act i j l _ g (u.comp a.toOrderHom) = (stdSimplex.map a ▷ _) ≫ act i j m s h u
  unit : ∀ i m s h u x, run (act i i m s h u) x = x
  comp : ∀ i j k m s t r h g d u, (∀ b, r b = s b ∪ t b) →
    ∀ x, run (act i k m r d u) x = run (act j k m t g u) (run (act i j m s h u) x)

abbrev Cell (n : SimplexCategory) := CoherentSimplex SSet.Quasicategory.{v} true n

def Track.restrict (X : Track.{v} n) (a : l ⟶ n) : Track.{v} l where
  ob i := X.ob (a.toOrderHom i)
  act _ _ _ s h := X.act _ _ _ (imageFlag a s) (admissible_image a h)
  inv _ _ _ _ h := X.inv _ _ _ _ (admissible_image a h)
  natural _ _ _ _ h u _ b g := X.natural _ _ _ _ (admissible_image a h) u _ b (admissible_image a g)
  unit _ _ _ h := X.unit _ _ _ (admissible_image a h)
  comp _ _ _ _ _ _ _ h g d u e :=
    X.comp _ _ _ _ _ _ _ (admissible_image a h) (admissible_image a g)
      (admissible_image a d) u (fun b => by simp [imageFlag, e b, Set.image_union])

def Track.atTime (X : Track.{v} n) (b : Fin 2) : Cell.{v} n where
  ob := X.ob
  act i j m s h := X.act i j m s h (OrderHom.const _ b)
  inv _ _ _ _ _ _ := X.inv _ _ _ _ _ _
  natural i j m s h l a g := X.natural i j m s h (OrderHom.const _ b) l a g
  unit i m s h _ := X.unit i m s h _
  comp i j k m s t r h g d := X.comp i j k m s t r h g d _

def Track.Still (X : Track.{v} n) (i j : Index n) : Prop :=
  ∀ m s h u w, X.act i j m s h u = X.act i j m s h w

def Track.Stable (X : Track.{v} n) (t : n ⟶ ⦋2⦌) : Prop :=
  ∀ i j, (t.toOrderHom j < 2 ∨ ¬ t.toOrderHom i < 2) → X.Still i j

open Opposite Mot SSet Transitions Long
variable {T U : SSet.{v+1}} {n l : SimplexCategory}
  {a b : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}}

structure Motion (T : SSet.{v+1}) where
  track : ∀ {n : SimplexCategory}, base.obj (op n) → (n ⟶ ⦋2⦌) → T.obj (op n) → Track.{v} n
  stable : ∀ {n} (x : base.obj (op n)) t z, (track x t z).Stable t
  natural : ∀ {n l} (x : base.obj (op n)) t z (α : l ⟶ n),
    (track x t z).restrict α = track (base.map α.op x) (α ≫ t) (T.map α.op z)

variable (M : Motion.{v} T)

def Motion.Starts (a : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}) (c : Fin 2) : Prop :=
  ∀ (n : SimplexCategory) (x : base.obj (op n)) t z, (M.track x t z).atTime c = tile a x t z

def Motion.FixedSide (c : Fin 3) : Prop :=
  ∀ (n : SimplexCategory) (x : base.obj (op n)) (s : n ⟶ ⦋1⦌) z i j,
    (M.track x (s ≫ SimplexCategory.δ c) z).Still i j

def Motion.FixedOver (f : U ⟶ T) : Prop :=
  ∀ (n : SimplexCategory) (x : base.obj (op n)) t (z : U.obj (op n)) i j,
    (M.track x t (f.app _ z)).Still i j

def Connect (a b : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}) (f : U ⟶ T) : Prop :=
  ∃ M : Motion.{v} T, M.Starts a 0 ∧ M.Starts b 1 ∧ M.FixedSide 1 ∧ M.FixedOver f


open Mot.SmallCategories Core

abbrev Actions (ob : Index n → {X : SSet.{v} // X.Quasicategory}) :=
  ∀ i j : Index n, flags i j ⊗ Δ[1] ⟶ (core (Mapping (ob i).val (ob j).val)).toSSet

def readAction {A B : SSet.{v}} {i j : Index n}
    (f : flags i j ⊗ Δ[1] ⟶ (core (Mapping A B)).toSSet)
    {m : SimplexCategory} {s : Flag n m} (h : Admissible i j s)
    (u : Index m →o Fin 2) : Mot.Family m A B :=
  family (f.app (op m) (ULift.up (⟨s,h⟩ : {s : Flag n m // Admissible i j s}),
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk u))).val

variable {ob : Index n → {X : SSet.{v} // X.Quasicategory}}

def Unital (f : Actions ob) : Prop :=
  ∀ i m (s : Flag n m) (h : Admissible i i s) u x, run (readAction (f i i) h u) x = x

def Composable (f : Actions ob) : Prop :=
  ∀ i j k m (s t r : Flag n m) (h : Admissible i j s) (g : Admissible j k t)
    (d : Admissible i k r) u, (∀ b, r b = s b ∪ t b) →
      ∀ x, run (readAction (f i k) d u) x =
        run (readAction (f j k) g u) (run (readAction (f i j) h u) x)

def flagImage (α : l ⟶ n) (i j : Index l) :
    flags.{v} i j ⟶ flags (α.toOrderHom i) (α.toOrderHom j) where
  app _ := ↾fun s => ULift.up ⟨imageFlag α s.down.val, admissible_image α s.down.property⟩
  naturality := by intros; rfl

def Actions.pull (f : Actions ob) (α : l ⟶ n) : Actions (fun i => ob (α.toOrderHom i)) :=
  fun i j => (flagImage α i j ▷ Δ[1]) ≫ f _ _

/-- Equality at every simplex of the product, allowing for the object assignment. -/
def Recovers (X : Track.{v} n) (f : Actions ob) : Prop :=
  X.ob = ob ∧ ∀ (i j : Index n) (m : SimplexCategory)
    (s : (flags.{v} i j).obj (op m)) (u : (Δ[1] : SSet.{v}).obj (op m)),
    HEq (encode (X.act i j m _ s.down.property (stdSimplex.asOrderHom u)))
      ((f i j).app _ (s,u)).val

def Expected.assemble : Prop :=
  ∀ {n : SimplexCategory} {ob : Index n → {X : SSet.{v} // X.Quasicategory}}
    (f : Actions ob), Unital f → Composable f →
    ∃ X : Track.{v} n, Recovers X f ∧
      ∀ {l : SimplexCategory} (α : l ⟶ n), Recovers (X.restrict α) (f.pull α)

def Expected.connectRealize : Prop :=
  ∀ {T U : SSet.{v+1}} {a b : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}} {f : U ⟶ T},
    Connect a b f →
    ∃ H : T ⊗ Δ[1] ⟶ Mapping Δ[2] Monoidal.Ambient.{v},
      ι₀ ≫ H = a ∧ ι₁ ≫ H = b ∧ (f ▷ Δ[1]) ≫ H = fst _ _ ≫ f ≫ a ∧
      H ≫ edgeRestriction _ 2 = fst _ _ ≫ a ≫ edgeRestriction _ 2 ∧
      H ≫ edgeRestriction _ 1 = fst _ _ ≫ a ≫ edgeRestriction _ 1
end GeoVolumeTwo.MotDay.Restriction.Relative.Interpolation
