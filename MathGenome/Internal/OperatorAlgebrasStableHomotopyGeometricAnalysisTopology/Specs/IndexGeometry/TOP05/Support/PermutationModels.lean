import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Quillen
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

noncomputable section
open CategoryTheory Opposite Convexity JointGeometry.Spectra.Specs
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.PermutationSpec
open OrthogonalSpec ConvolutionSpec
universe u

abbrev Deg := SimplexCategoryᵒᵖ
abbrev D (q : Deg) := StdSimplex ℝ (Fin (q.unop.len+1))
open scoped Simplicial in
abbrev Edge (q : Deg) := (Δ[1] : SSet.{0}).obj q
def time {q : Deg} (s : Edge q) : C(D q,I) :=
  (⟨_, Homeomorph.ulift.continuous⟩ : C(TopCat.I.{0},I)).comp (TopCat.toSSetObjEquiv TopCat.I q (SSet.stdSimplex.toSSetObjI.app q s))
def step (n : ℕ) {q : Deg} (s : Edge q) : C(D q,J n (n+1)) :=
  ⟨_, (continuous_circle n).comp (time s).continuous⟩

/-- Concrete simplicial indexing spaces inside Sing J. A nonconstant
coordinate is the affine simplex of Δ[1] with both ends sent to infinity.
Composition and block sum put such coordinates on the unused slots. -/
inductive Generated : ∀ {q : Deg} {m n : ℕ}, C(D q,J m n) → Prop where
  | zero {q : Deg} {m n : ℕ} : Generated (q := q) (ContinuousMap.const _ (∞ : J m n))
  | identArrow {q : Deg} {n : ℕ} : Generated (q := q) (ContinuousMap.const _ (unit n))
  | perm {q : Deg} {m n : ℕ} (e : Fin m ≃ Fin n) :
      Generated (q := q) (ContinuousMap.const _ (OnePoint.some
        (⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).toLinearIsometry,
          0, by simp⟩ : Total m n)))
  | susp {q : Deg} {n : ℕ} (s : Edge q) : Generated (step n s)
  | comp {q : Deg} {a b c : ℕ} {i : C(D q,J a b)} {j : C(D q,J b c)}
      (hi : Generated i) (hj : Generated j) (h : Continuous fun t => compose (j t) (i t)) :
      Generated (q := q) ⟨_, h⟩
  | sum {q : Deg} {a b c d : ℕ} {i : C(D q,J a b)} {j : C(D q,J c d)}
      (hi : Generated i) (hj : Generated j) (h : Continuous fun t => directSum (i t) (j t)) :
      Generated (q := q) ⟨_, h⟩
  | pull {p q : Deg} {m n : ℕ} (f : p ⟶ q) {i : C(D p,J m n)} (hi : Generated i) :
      Generated (q := q) (i.comp ⟨StdSimplex.map f.unop, by fun_prop⟩)

abbrev Arrow (q : Deg) (m n : ℕ) := {i : C(D q,J m n) // Generated i}
def pull {p q : Deg} (f : p ⟶ q) {m n} (i : Arrow p m n) : Arrow q m n :=
  ⟨_, .pull f i.property⟩

structure Based where
  obj : SSet.{u}
  pt : ∀ q, obj.obj q
  nat : ∀ {p q} (f : p ⟶ q), obj.map f (pt p) = pt q

structure SimSpec where
  level : ℕ → Based.{u}
  act : ∀ {q m n}, Arrow q m n → (level m).obj.obj q → (level n).obj.obj q
  nat : ∀ {p q m n} (f : p ⟶ q) (i : Arrow p m n) x,
    (level n).obj.map f (act i x) = act (pull f i) ((level m).obj.map f x)
  zero : ∀ {q m n} (x : (level m).obj.obj q),
    act (n := n) ⟨_, .zero⟩ x = (level n).pt q
  base : ∀ {q m n} (i : Arrow q m n), act i ((level m).pt q) = (level n).pt q
  ident : ∀ {q n} (x : (level n).obj.obj q), act ⟨_, .identArrow⟩ x = x
  comp : ∀ {q a b c} (i : Arrow q a b) (j : Arrow q b c) (k : Arrow q a c),
    (∀ t, k.val t = compose (j.val t) (i.val t)) → ∀ x, act k x = act j (act i x)

@[ext] structure Hom (X Y : SimSpec.{u}) where
  app : ∀ n, (X.level n).obj ⟶ (Y.level n).obj
  pt : ∀ n q, (app n).app q ((X.level n).pt q) = (Y.level n).pt q
  nat : ∀ {q m n} (i : Arrow q m n) x, (app n).app q (X.act i x) =
    Y.act i ((app m).app q x)

instance : Category SimSpec.{u} where
  Hom := Hom
  id _ := ⟨fun _ => 𝟙 _, by intros; rfl, by intros; rfl⟩
  comp f g := ⟨fun n => f.app n ≫ g.app n, by
    intro n q
    simp [f.pt,g.pt], by
    intro q m n i x
    simp [f.nat,g.nat]⟩

open JointTopology.Homotopy
def weak {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  HPi.Spec.weakEquivalence (SSet.toTop.map f).hom

def levelWeak : MorphismProperty SimSpec.{u} := fun _ _ f =>
  ∀ n, weak ((show Hom _ _ from f).app n)

open scoped Simplicial
structure LoopSimplex (Y : Based.{u}) (p : Deg) where
  eval : ∀ (q : Deg), (p ⟶ q) → Edge q → Y.obj.obj q
  ends : ∀ q f (i : Fin 2), eval q f
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋1⦌ i)) = Y.pt q
  nat : ∀ {q r} (g : q ⟶ r) f s,
    Y.obj.map g (eval q f s) = eval r (f ≫ g) ((Δ[1] : SSet.{0}).map g s)

def omega (X : SimSpec.{u}) : Prop :=
  (∀ n, SSet.KanComplex (X.level n).obj) ∧
  ∀ n, ∃ (L : SSet.{u}) (e : ∀ p, L.obj p ≃ LoopSimplex (X.level (n+1)) p)
    (a : (X.level n).obj ⟶ L), weak a ∧
    (∀ p q (f : p ⟶ q) x r g s, (e q (L.map f x)).eval r g s =
      (e p x).eval r (f ≫ g) s) ∧
    ∀ p x q f s, (e p (a.app p x)).eval q f s =
      X.act ⟨_, .susp s⟩ ((X.level n).obj.map f x)

/-- Derived maps computed in the localization at level equivalences. -/
def stable : MorphismProperty SimSpec.{u} := fun _ Y f =>
  ∀ Z, omega Z → Function.Bijective
    (fun h : levelWeak.Q.obj Y ⟶ levelWeak.Q.obj Z => levelWeak.Q.map f ≫ h)

def loc : Prop := stable.{u}.Q.IsLocalization stable ∧ levelWeak.{u} ≤ stable

abbrev sing (A : BasedSpace.{u}) := TopCat.toSSet.obj (TopCat.of A)
def ev {A : BasedSpace.{u}} {q : Deg} (x : (sing A).obj q) : C(D q,A) :=
  TopCat.toSSetObjEquiv (TopCat.of A) q x
def pack {A : BasedSpace.{u}} {q : Deg} (x : C(D q,A)) : (sing A).obj q :=
  (TopCat.toSSetObjEquiv (TopCat.of A) q).symm x

def singularLevel (A : BasedSpace.{u}) : Based.{u} where
  obj := sing A
  pt _ := pack (ContinuousMap.const _ A.point)
  nat _ := rfl

def singular (X : Sp.{u}) : SimSpec.{u} where
  level n := singularLevel (X.val.level n)
  act := fun {q m n} i x => pack (A := X.val.level n)
    ⟨_, (X.property.continuous m n).comp
      (i.val.continuous.prodMk (ev (A := X.val.level m) x).continuous)⟩
  nat _ _ _ := rfl
  zero := by
    intro q m n x
    apply (TopCat.toSSetObjEquiv (TopCat.of (X.val.level n)) q).injective
    ext t
    exact X.property.infinity m n _
  base := by
    intro q m n i
    apply (TopCat.toSSetObjEquiv (TopCat.of (X.val.level n)) q).injective
    ext t
    exact X.property.based (i.val t)
  ident := by
    intro q n x
    apply (TopCat.toSSetObjEquiv (TopCat.of (X.val.level n)) q).injective
    ext t
    exact X.property.identity n _
  comp := by
    intro q a b c i j k h x
    apply (TopCat.toSSetObjEquiv (TopCat.of (X.val.level c)) q).injective
    ext t
    exact (congrArg (fun z => X.val.act z (ev (A := X.val.level a) x t)) (h t)).trans
      (X.property.composition _ _ _)

def U : Sp.{u} ⥤ SimSpec.{u} where
  obj := singular
  map {X Y} f := (show Hom (singular X) (singular Y) from
    { app := fun n => TopCat.toSSet.map (TopCat.ofHom ((show Map X Y from f).level n).hom)
      pt := by
        intro n q
        apply (TopCat.toSSetObjEquiv (TopCat.of (Y.val.level n)) q).injective
        ext t
        exact ((show Map X Y from f).level n).point_eq
      nat := by
        intro q m n i x
        apply (TopCat.toSSetObjEquiv (TopCat.of (Y.val.level n)) q).injective
        ext t
        exact (show Map X Y from f).natural (i.val t) _ })
  map_id _ := rfl
  map_comp _ _ := rfl

def permutation {a b : ℕ} (e : Fin a ≃ Fin b) : J a b :=
  OnePoint.some ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).toLinearIsometry,0,by simp⟩

def perm {a b : ℕ} (q : Deg) (e : Fin a ≃ Fin b) : Arrow q a b :=
  ⟨ContinuousMap.const _ (permutation e), .perm e⟩

def swapBlocks (a b : ℕ) : Fin (b+a) ≃ Fin (a+b) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)

structure ProductMap (A B C : SimSpec.{u}) where
  pair : ∀ q a b, (A.level a).obj.obj q → (B.level b).obj.obj q → (C.level (a+b)).obj.obj q
  simpNat : ∀ {p q : Deg} (f : p ⟶ q) a b x y,
    (C.level (a+b)).obj.map f (pair p a b x y) =
      pair q a b ((A.level a).obj.map f x) ((B.level b).obj.map f y)
  left : ∀ q a b y, pair q a b ((A.level a).pt q) y = (C.level (a+b)).pt q
  right : ∀ q a b x, pair q a b x ((B.level b).pt q) = (C.level (a+b)).pt q
  nat : ∀ {q a b c d} (i : Arrow q a c) (j : Arrow q b d) (k : Arrow q (a+b) (c+d)),
    (∀ t, k.val t = directSum (i.val t) (j.val t)) → ∀ x y,
    pair q c d (A.act i x) (B.act j y) = C.act k (pair q a b x y)

structure OrthRing (A : Sp.{u}) extends Pairing A A A where
  one : A.val.level 0
  rightUnit : ∀ a x, pair a 0 x one = x
  assoc : ∀ a b c x y z, pair (a+b) c (pair a b x y) z =
    A.val.act (permutation (finCongr (Nat.add_assoc a b c).symm)) (pair a (b+c) x (pair b c y z))
  comm : ∀ a b x y, pair a b x y =
    A.val.act (permutation (swapBlocks a b)) (pair b a y x)

structure SymRing (A : SimSpec.{u}) extends ProductMap A A A where
  one : ∀ q, (A.level 0).obj.obj q
  oneNat : ∀ {p q} (f : p ⟶ q), (A.level 0).obj.map f (one p) = one q
  rightUnit : ∀ q a x, pair q a 0 x (one q) = x
  assoc : ∀ q a b c x y z, pair q (a+b) c (pair q a b x y) z =
    A.act (perm q (finCongr (Nat.add_assoc a b c).symm)) (pair q a (b+c) x (pair q b c y z))
  comm : ∀ q a b x y, pair q a b x y =
    A.act (perm q (swapBlocks a b)) (pair q b a y x)

def strict : Prop :=
  ∀ (A : Sp.{u}) (r : OrthRing A), ∃ s : SymRing (singular A),
    (∀ q t, ev (A := A.val.level 0) (s.one q) t = r.one) ∧
    ∀ q a b x y t, ev (A := A.val.level (a+b)) (s.pair q a b x y) t =
      r.pair a b (ev (A := A.val.level a) x t) (ev (A := A.val.level b) y t)

def universalPair {A B C : SimSpec.{u}} (p : ProductMap A B C) : Prop :=
  ∀ (T : SimSpec.{u}) (r : ProductMap A B T), ∃! f : C ⟶ T,
    ∀ q a b x y, ((show Hom _ _ from f).app (a+b)).app q (p.pair q a b x y) =
      r.pair q a b x y

def trivial : MorphismProperty SimSpec.{u} := fun _ _ f =>
  ∀ n k, HasLiftingProperty ∂Δ[k].ι ((show Hom _ _ from f).app n)

def cofibrant (A : SimSpec.{u}) : Prop :=
  ∀ {B C : SimSpec.{u}} (p : B ⟶ C), trivial p → ∀ f : A ⟶ C, ∃ g : A ⟶ B, g ≫ p = f

def sphere (S : SimSpec.{u}) : Prop :=
  ∃ e : ∀ q, (S.level 0).obj.obj q,
    (∀ p q (f : p ⟶ q), (S.level 0).obj.map f (e p) = e q) ∧
    ∀ q n, Function.Bijective (fun i : Arrow q 0 n => S.act i (e q))

/-- On cofibrant inputs the smash comparison is the one induced by the
adjunction unit on universal pairings. This pins down its action on
generators, including the order of coordinates. -/
def smashComparison (P : SimSpec.{u} ⥤ Sp.{u}) (adj : P ⊣ U) : Prop :=
  (∃ S : SimSpec.{u}, sphere S ∧ cofibrant S ∧
    ∃ e : ∀ n, homSpace.{u} 0 n ≃ₜ (P.obj S).val.level n,
      (∀ n, e n ⟨∞⟩ = ((P.obj S).val.level n).point) ∧
      ∀ m n (j : J m n) k, (P.obj S).val.act j (e m ⟨k⟩) = e n ⟨compose j k⟩) ∧
  ∀ A B, cofibrant A → cofibrant B →
    ∃ (C : SimSpec.{u}) (p : ProductMap A B C), universalPair p ∧ cofibrant C ∧
    ∃ d : Day (P.obj A) (P.obj B) (P.obj C), ∀ q a b x y t,
      ev (A := (P.obj C).val.level (a+b))
        (((show Hom _ _ from adj.unit.app C).app (a+b)).app q (p.pair q a b x y)) t =
      d.p a b
        (ev (A := (P.obj A).val.level a) (((show Hom _ _ from adj.unit.app A).app a).app q x) t)
        (ev (A := (P.obj B).val.level b) (((show Hom _ _ from adj.unit.app B).app b).app q y) t)

abbrev W := StableModelSpec.stable restriction.{u}

/-- The left adjoint of singular restriction is realization followed by
orthogonal prolongation, specified by its universal property. -/
def comparison : Prop :=
  (∀ A : Sp.{u}, ∀ n, SSet.KanComplex ((singular A).level n).obj) ∧
  (∀ {A B : Sp.{u}} (f : A ⟶ B), W f ↔ stable (U.map f)) ∧
  ∃ (P : SimSpec.{u} ⥤ Sp.{u}) (adj : P ⊣ U)
    (Q : SimSpec.{u} ⥤ SimSpec.{u}) (q : Q ⟶ 𝟭 _)
    (E : stable.{u}.Localization ≌ W.{u}.Localization),
    (∀ X, cofibrant (Q.obj X) ∧ trivial (q.app X) ∧ levelWeak (q.app X)) ∧
    (∀ X, cofibrant X →
      (∃ O, Nonempty (Limits.IsInitial O) ∧ ∃ i : O ⟶ P.obj X, LevelSpec.cof LevelSpec.orth i) ∧
      stable (adj.unit.app X)) ∧
    Nonempty (stable.Q ⋙ E.functor ≅ Q ⋙ P ⋙ W.Q) ∧
    Nonempty (W.Q ⋙ E.inverse ≅ U ⋙ stable.Q) ∧
    smashComparison P adj

end IndexGeometry.TOP05.PermutationSpec
