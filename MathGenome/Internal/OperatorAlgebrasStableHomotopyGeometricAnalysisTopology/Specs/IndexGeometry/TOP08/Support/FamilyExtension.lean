import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OrderedFamilies

noncomputable section
open CategoryTheory Limits HomotopicalAlgebra Opposite SSet
open MonoidalCategory CartesianMonoidalCategory SSet.modelCategoryQuillen
open scoped Simplicial
namespace IndexGeometry.TOP08.Extension
open Ordered
set_option backward.isDefEq.respectTransparency false

variable {A B X Y T : Base}

def OverHomotopy (p : X ⟶ B) (q : Y ⟶ B) (f g : X ⟶ Y) : Prop :=
  ∃ H : X ⊗ Δ[1] ⟶ Y, ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧ H ≫ q = fst _ _ ≫ p

def Equivalence (e : X ⟶ Y) : Prop :=
  ∃ d : Y ⟶ X, Nonempty (SSet.Homotopy (e ≫ d) (𝟙 X)) ∧
    Nonempty (SSet.Homotopy (d ≫ e) (𝟙 Y))

/-- A comparison over u, tested on the actual vertex fibres. -/
def Fibrewise (u : A ⟶ B) (p : X ⟶ A) (q : Y ⟶ B) (e : X ⟶ Y) : Prop :=
  ∃ w : e ≫ q = p ≫ u, ∀ a : Δ[0] ⟶ A,
    Equivalence (pullback.lift (pullback.fst a p) (pullback.snd a p ≫ e)
      (f := a ≫ u) (g := q) (by rw [Category.assoc, pullback.condition_assoc,
        w]))

def Inverse : Prop :=
  ∀ (B X Y : Base) (p : X ⟶ B) (q : Y ⟶ B) (e : X ⟶ Y),
    Fibration p → Fibration q → Fibrewise (𝟙 B) p q e →
    ∃ d : Y ⟶ X, d ≫ p = q ∧ OverHomotopy p p (e ≫ d) (𝟙 X) ∧
      OverHomotopy q q (d ≫ e) (𝟙 Y)

structure LiftOrders (p : X ⟶ B) where
  lt : ∀ i, X.obj i → X.obj i → Prop
  wo : ∀ i b, IsWellOrder {x // p.app i x = b} (fun x y => lt i x.val y.val)

def SmallLifts (p : X ⟶ B) : Prop := ∀ i b, Small.{0} {x // p.app i x = b}

def Extend : Prop :=
  ∀ (A B X Y : Base) (u : A ⟶ B) [Mono u] (p : X ⟶ A) (q : Y ⟶ B)
    (e : X ⟶ Y), Fibration p → Fibration q → Fibrewise u p q e →
    ∃ (Z : Base) (r : Z ⟶ B) (j : X ⟶ Z) (v : Z ⟶ Y),
      IsPullback p j u r ∧ j ≫ v = e ∧ Fibration r ∧ Fibrewise (𝟙 B) r q v ∧
      (SmallLifts p → SmallLifts q → SmallLifts r) ∧
      ∀ o : LiftOrders p, ∃ t : LiftOrders r, ∀ i x y, p.app i x = p.app i y →
        (t.lt i (j.app i x) (j.app i y) ↔ o.lt i x y)

variable {r : Rank} {E : Base}

/-- Realization of a universal ordered family by a projection. -/
def Universal (π : E ⟶ BG r) : Prop :=
  Fibration π ∧ ∃ U : Family r (BG r),
    (∀ (X : Base) (D : Family r X), ∃! f : X ⟶ BG r, pull U f = D) ∧
    ∃ e : ∀ i, E.obj i ≃ (Σ x, Set.Iio (U.val.size i x)),
      (∀ i a, π.app i a = (e i a).1) ∧
      ∀ {i j} (g : i ⟶ j) a, (e j (E.map g a)).2.val =
        U.val.act g (e i a).1 (e i a).2.val

def Realization : Prop := ∀ r : Rank, ∃ (E : Base) (π : E ⟶ BG r), Universal π

def Horns : Prop := ∀ r : Rank, KanComplex (BG r)

variable {π : E ⟶ BG r} {f g : B ⟶ BG r}

def incl (π : E ⟶ BG r) {a : A ⟶ BG r} {b : B ⟶ BG r}
    (u : A ⟶ B) (h : u ≫ b = a) : pullback a π ⟶ pullback b π :=
  pullback.lift (pullback.fst a π ≫ u) (pullback.snd a π)
    (by rw [Category.assoc, h, pullback.condition])

abbrev Comp (π : E ⟶ BG r) (f : B ⟶ BG r) := pullback f π ⟶ E

def IsComparison (e : Comp π f) (g : B ⟶ BG r) : Prop :=
  Fibrewise g (pullback.fst f π) π e

structure Track (f g : B ⟶ BG r) where
  map : B ⊗ Δ[1] ⟶ BG r
  start : ι₀ ≫ map = f
  finish : ι₁ ≫ map = g

def Transport (P : Track f g) (t : Comp π P.map) : Prop :=
  IsComparison t (fst _ _ ≫ g) ∧ incl π ι₁ P.finish ≫ t = pullback.snd g π

def bottom (P : Track f g) (t : Comp π P.map) : Comp π f :=
  incl π ι₀ P.start ≫ t

def Track.restrict (P : Track f g) (u : A ⟶ B) : Track (u ≫ f) (u ≫ g) where
  map := u ▷ Δ[1] ≫ P.map
  start := by rw [← Category.assoc, ι₀_comp, Category.assoc, P.start]
  finish := by rw [← Category.assoc, ι₁_comp, Category.assoc, P.finish]

def restrictComp (e : Comp π f) (u : A ⟶ B) : Comp π (u ≫ f) :=
  incl π u rfl ≫ e

/-- Homotopy over the specified target, constant on the indicated subobject. -/
def Rel {W : Base} (e d : Comp π f) (g : B ⟶ BG r) (j : W ⟶ pullback f π) : Prop :=
  ∃ H : pullback f π ⊗ Δ[1] ⟶ E, ι₀ ≫ H = e ∧ ι₁ ≫ H = d ∧
    H ≫ π = fst _ _ ≫ pullback.fst f π ≫ g ∧ j ▷ Δ[1] ≫ H = fst _ _ ≫ j ≫ e

def Transports : Prop :=
  ∀ (r : Rank) (E : Base) (π : E ⟶ BG r), Universal π →
  ∀ (B : Base) (f g : B ⟶ BG r) (P : Track f g),
    (∃ t : Comp π P.map, Transport P t) ∧
    (∀ t : Comp π P.map, Transport P t → IsComparison (bottom P t) g) ∧
    (∀ t d : Comp π P.map, Transport P t → Transport P d →
      Rel t d (fst _ _ ≫ g) (incl π ι₁ P.finish)) ∧
    ∀ (A : Base) (u : A ⟶ B) [Mono u] (a : Comp π (P.restrict u).map),
      Transport (P.restrict u) a →
      ∃ t : Comp π P.map, Transport P t ∧ restrictComp t (u ▷ Δ[1]) = a

def Paths : Prop :=
  ∀ (r : Rank) (E : Base) (π : E ⟶ BG r), Universal π →
  ∀ (B : Base) (f g : B ⟶ BG r) (e : Comp π f), IsComparison e g →
    (∃ (P : Track f g) (t : Comp π P.map), Transport P t ∧ bottom P t = e) ∧
    ∀ (A : Base) (u : A ⟶ B) [Mono u] (R : Track (u ≫ f) (u ≫ g))
      (a : Comp π R.map), Transport R a → bottom R a = restrictComp e u →
      ∃ (P : Track f g) (t : Comp π P.map), Transport P t ∧ bottom P t = e ∧
        ∃ h : u ▷ Δ[1] ≫ P.map = R.map, incl π _ h ≫ t = a

def Square (P Q : Track f g) (u : A ⟶ B) : Prop :=
  ∃ H : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ BG r,
    ι₀ ≫ H = P.map ∧ ι₁ ≫ H = Q.map ∧
    (ι₀ : B ⟶ B ⊗ Δ[1]) ▷ Δ[1] ≫ H = fst _ _ ≫ f ∧
    (ι₁ : B ⟶ B ⊗ Δ[1]) ▷ Δ[1] ≫ H = fst _ _ ≫ g ∧
    (u ▷ Δ[1]) ▷ Δ[1] ≫ H = fst _ _ ≫ (P.restrict u).map

/-- Both directions on classes, with prescribed path and transport over A.
Taking A empty leaves just the two endpoint conditions. -/
def Squares : Prop :=
  ∀ (r : Rank) (E : Base) (π : E ⟶ BG r), Universal π →
  ∀ (B : Base) (f g : B ⟶ BG r) (P Q : Track f g)
    (t : Comp π P.map) (d : Comp π Q.map), Transport P t → Transport Q d →
  ∀ (A : Base) (u : A ⟶ B) [Mono u]
    (h : u ▷ Δ[1] ≫ Q.map = (P.restrict u).map),
    incl π _ h ≫ d = restrictComp t (u ▷ Δ[1]) →
    (Square P Q u ↔ Rel (bottom P t) (bottom Q d) g (incl π u rfl))

end IndexGeometry.TOP08.Extension
