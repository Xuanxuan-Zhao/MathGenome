import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMonoidal
import Mathlib.Data.Fin.Tuple.Basic

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.Day
open GeoVolumeTwo.MotYonedaFree.Transport

variable {A B : SSet.{v}}

def Separately (t : A ⊗ A ⟶ B) : Prop :=
  ∀ x : Vertex A,
    Relations.Preserves.{v,u} (lift (SSet.const x) (𝟙 A) ≫ t) ∧
    Relations.Preserves.{v,u} (lift (𝟙 A) (SSet.const x) ≫ t)

/-- Read the binary operation via a choice of inverse to the inert comparison. -/
def Tensor (F : SymmetricMonoidal.{v}) (t : value F.val 1 ⊗ value F.val 1 ⟶ value F.val 1) : Prop :=
  ∃ s : value F.val 1 ⊗ value F.val 1 ⟶ value F.val 2,
    NaturallyEquivalent (s ≫ projection F.val 2 0) (fst _ _) ∧
    NaturallyEquivalent (s ≫ projection F.val 2 1) (snd _ _) ∧
    NaturallyEquivalent (s ≫ Monoidal.fold F.val) t

def Compatible (F : SymmetricMonoidal.{v}) : Prop :=
  ∃ t, Tensor F t ∧ Separately.{u,v} t

abbrev strong (F G : SymmetricMonoidal.{v}) :=
  mappingSpace (Named F.val) (Named G.val)

variable {F G : SymmetricMonoidal.{v}}

/-- The component at arity one of a map of Segal diagrams. -/
def component (a : Vertex (strong F G)) (f : value F.val 1 ⟶ value G.val 1) : Prop :=
  Monoidal.Realizes
    (SSet.yonedaEquiv (unname ((forgetEndpoints _ _).app _ a) ≫ Monoidal.ev)) f

def leftMaps (F G : SymmetricMonoidal.{v}) : (strong F G).Subcomplex where
  obj n := { x | ∀ a : n ⟶ Opposite.op ⦋0⦌, ∃ f,
    component (F := F) (G := G) ((strong F G).map a x) f ∧ Relations.Preserves.{v,u} f }
  map := by
    intro n m f x hx a
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact hx _

/-- Composition with j on the full space of cocontinuous strong maps,
including all homotopies, via a family of triangles in the diagram category. -/
def Universal (j : Vertex (strong F G)) : Prop :=
  ∀ E : SymmetricMonoidal.{v}, Presentable.{v,u} (value E.val 1) → Compatible.{u,v} E →
    ∃ (p : (leftMaps.{u,v} G E).toSSet ⟶ strong F E)
      (h : (leftMaps.{u,v} G E).toSSet ⟶ Mapping Δ[2] Monoidal.Ambient.{v}),
      WeakEquivalence p ∧ h ≫ edgeRestriction _ 2 = SSet.const ((forgetEndpoints _ _).app _ j) ∧
      h ≫ edgeRestriction _ 0 = (leftMaps.{u,v} G E).ι ≫ forgetEndpoints _ _ ∧
      h ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _

end GeoVolumeTwo.Mot.Day

open Opposite
namespace GeoVolumeTwo.MotDay
open Mot Mot.Yoneda Mot.Day MotYonedaFree.Transport

variable {X P E T : SSet.{v}}

abbrev left (P E : SSet.{v}) := (colimitFunctors.{u,v} P E).toSSet
abbrev restrict (y : X ⟶ P) (E : SSet.{v}) :=
  (colimitFunctors.{u,v} P E).ι ≫ (MonoidalClosed.pre y).app E

def LinearFirst (a : P ⊗ T ⟶ E) : Prop :=
  ∀ t : Vertex T, Relations.Preserves.{v,u} (lift (𝟙 P) (SSet.const t) ≫ a)

/-- A list of input variables with a parameter on the right. -/
def inputs (P T : SSet.{v}) : ℕ → SSet.{v}
  | 0 => T
  | n+1 => P ⊗ inputs P T n

abbrev raised (B : SSet.{u+1}) := SSet.uliftFunctor.{v,u+1}.obj B

namespace Operations
variable {X P T U E A : SSet.{v}}

def Separate (P T E : SSet.{v}) : ∀ n, (inputs P T n ⟶ E) → Prop
  | 0, _ => True
  | n+1, a => LinearFirst.{u,v} (P := P) (T := inputs P T n) a ∧
      ∀ p : Vertex P, Separate P T E n (lift (SSet.const p) (𝟙 _) ≫ a)

def tuple (y : X ⟶ P) (n : ℕ) : power X n ⟶ power P n where
  app k := ↾fun t i => y.app k (t i)
  naturality := by
    intro l k f
    ext x
    funext i
    exact NatTrans.naturality_apply y f (x i)

def unpack (P T : SSet.{v}) (n : ℕ) :
    power P (n+1) ⊗ T ⟶ P ⊗ (power P n ⊗ T) where
  app _ := ↾fun x => (x.1 0,fun i => x.1 i.succ,x.2)
  naturality _ _ _ := rfl

def pack (P T : SSet.{v}) (n : ℕ) :
    P ⊗ (power P n ⊗ T) ⟶ power P (n+1) ⊗ T where
  app _ := ↾fun x => (Fin.cons (α := fun _ => _) x.1 x.2.1,x.2.2)
  naturality := by
    intro l k f
    apply ConcreteCategory.hom_ext
    intro t
    apply Prod.ext
    · funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · rfl
    · rfl

def coordinates (P T : SSet.{v}) : ∀ n, power P n ⊗ T ≅ inputs P T n
  | 0 => {
      hom := snd (power P 0) T
      inv := { app _ := ↾fun t => (fun i => Fin.elim0 i,t)
               naturality := by
                 intro k l f
                 apply ConcreteCategory.hom_ext
                 intro t
                 exact Prod.ext (funext fun i => Fin.elim0 i) rfl }
      hom_inv_id := by
        apply NatTrans.ext
        funext k
        apply ConcreteCategory.hom_ext
        intro t
        exact Prod.ext (funext fun i => Fin.elim0 i) rfl
      inv_hom_id := rfl }
  | n+1 => Iso.trans
      (show power P (n+1) ⊗ T ≅ P ⊗ (power P n ⊗ T) from
        { hom := unpack P T n
          inv := pack P T n
          hom_inv_id := by
            apply NatTrans.ext
            funext k
            apply ConcreteCategory.hom_ext
            intro t
            apply Prod.ext
            · funext i
              exact Fin.cases rfl (fun _ => rfl) i
            · rfl
          inv_hom_id := by rfl })
      (whiskerLeftIso P (coordinates P T n))

def readOp (n : ℕ) (f : T ⟶ Mapping (power P n) E) : inputs P T n ⟶ E :=
  (coordinates P T n).inv ≫ uncurry f

def admissible (P E : SSet.{v}) (n : ℕ) (x : Vertex (Mapping (power P n) E)) : Prop :=
  Separate.{u,v} P (𝟙_ SSet) E n (readOp n (SSet.const x))

abbrev operations (P E : SSet.{v}) (n : ℕ) :=
  MotYonedaFree.fullPart (Mapping (power P n) E) (admissible.{u,v} P E n)

def restriction (y : X ⟶ P) (E : SSet.{v}) (n : ℕ) :
    (operations.{u,v} P E n).toSSet ⟶ Mapping (power X n) E :=
  (operations.{u,v} P E n).ι ≫ (MonoidalClosed.pre (tuple y n)).app E

def entry (X : SSet.{v}) (n : ℕ) (i : Fin n) : power X n ⟶ X where
  app _ := ↾fun f => f i
  naturality _ _ _ := rfl

def collect {n : ℕ} (f : Fin n → (A ⟶ E)) : A ⟶ power E n where
  app m := ↾fun x i => (f i).app m x
  naturality := by
    intro m k a
    ext x
    funext i
    exact NatTrans.naturality_apply (f i) a x

end Operations
end GeoVolumeTwo.MotDay

namespace GeoVolumeTwo.MotDay.Core
open Mot Mot.SmallCategories SSet SSet.HomotopyCategory
variable {A B T U : SSet.{v}}

def induced (p : A ⟶ B) : (core A).toSSet ⟶ (core B).toSSet where
  app m := ↾fun x => ⟨p.app m x.val, by
    intro i
    rw [← NatTrans.naturality_apply]
    let e := Edge.mk' (A.map i.op x.val)
    have : IsIso (homMk e) := x.property i
    have aux {a b : Vertex B} (d : Edge a b) : IsIso (homMk d) → invertible d.edge := by
      obtain ⟨z,r,t⟩ := d
      subst a b
      exact id
    apply aux (e.map p)
    rw [← mapHomotopyCategory_map_homMk]
    exact (mapHomotopyCategory p).map_isIso (homMk e)⟩
  naturality := by
    intro n m i
    ext x
    apply Subtype.ext
    exact NatTrans.naturality_apply p i x.val

def family {m : SimplexCategory} (x : (Mapping A B).obj (op m)) : Mot.Family m A B :=
  (β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm x)

lemma family_natural {m l : SimplexCategory} (x : (Mapping A B).obj (op m))
    (a : l ⟶ m) : family ((Mapping A B).map a.op x) =
      (stdSimplex.map a ▷ A) ≫ family x := by
  have k : SSet.yonedaEquiv.symm ((Mapping A B).map a.op x) =
      stdSimplex.map a ≫ SSet.yonedaEquiv.symm x := by
    apply SSet.yonedaEquiv.injective
    rw [← SSet.yonedaEquiv_naturality,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rw [family,family,k,uncurry_natural_left,← Category.assoc,← Category.assoc,
    BraidedCategory.braiding_naturality_left]

def encode {m : SimplexCategory} (f : Mot.Family m A B) : (Mapping A B).obj (op m) :=
  SSet.yonedaEquiv (curry ((β_ _ _).hom ≫ f))

lemma family_encode {m : SimplexCategory} (f : Mot.Family m A B) :
    family (encode f) = f := by
  rw [family,encode,Equiv.symm_apply_apply,uncurry_curry,← Category.assoc,
    SymmetricCategory.symmetry,Category.id_comp]

lemma encode_family {m : SimplexCategory} (x : (Mapping A B).obj (op m)) :
    encode (family x) = x := by
  rw [encode,family,← Category.assoc,SymmetricCategory.symmetry,Category.id_comp,
    curry_uncurry,Equiv.apply_symm_apply]

variable {n : SimplexCategory} {i j : Index n}

def flags (i j : Index n) : SSet.{v} where
  obj m := ULift.{v} {s : Flag n m.unop // Admissible i j s}
  map a := ↾fun x => ⟨⟨x.down.val ∘ a.unop.toOrderHom,
    x.down.property.1.comp a.unop.toOrderHom.monotone,fun t => x.down.property.2 _⟩⟩
  map_id := by intros; rfl
  map_comp := by intros; rfl

def action (f : flags i j ⟶ (core (Mapping A B)).toSSet)
    {m : SimplexCategory} {s : Flag n m} (h : Admissible i j s) : Mot.Family m A B :=
  family (f.app _ (ULift.up (⟨s,h⟩ : {s : Flag n m // Admissible i j s}))).val

/-- Data already prescribed by lower-dimensional faces or by composition. -/
def Fixed (i j : Index n) {m : SimplexCategory} (s : Flag n m) : Prop :=
  i = j ∨ (∃ k, k < i) ∨ (∃ k, j < k) ∨
    ∃ k, i < k ∧ k < j ∧ ((∀ t, k ∉ s t) ∨ (∀ t, k ∈ s t))

def fixedFlags (i j : Index n) : (flags.{v} i j).Subcomplex where
  obj m := {s | Fixed i j s.down.val}
  map := by
    intro m l a s h
    rcases h with h|h|h|⟨k,hk,hj,h|h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨k,hk,hj,Or.inl fun t => h _⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨k,hk,hj,Or.inr fun t => h _⟩))

def fixedAction (f : (fixedFlags i j).toSSet ⟶ (core (Mapping A B)).toSSet)
    {m : SimplexCategory} {s : Flag n m} (h : Admissible i j s) (w : Fixed i j s) :
    Mot.Family m A B :=
  family (f.app _ ⟨ULift.up (⟨s,h⟩ : {s : Flag n m // Admissible i j s}),w⟩).val

structure Partial {P : SSet.{v} → Prop} (ob : Index n → { X // P X }) where
  f : ∀ i j, (fixedFlags i j).toSSet ⟶ (core (Mapping (ob i).val (ob j).val)).toSSet
  unit : ∀ i m (s : Flag n m) (h : Admissible i i s) x,
    run (fixedAction (f i i) h (Or.inl rfl)) x = x
  comp : ∀ i j k (a : i < j) (b : j < k) m (s t r : Flag n m)
    (h : Admissible i j s) (g : Admissible j k t) (d : Admissible i k r)
    (e : ∀ l, r l = s l ∪ t l) x,
    run (fixedAction (f i k) d (Or.inr (Or.inr (Or.inr
      ⟨j,a,b,Or.inr fun l => by rw [e]; exact Or.inl (h.2 l).2.1⟩)))) x =
    run (fixedAction (f j k) g (Or.inr (Or.inl ⟨i,a⟩)))
      (run (fixedAction (f i j) h (Or.inr (Or.inr (Or.inl ⟨k,b⟩)))) x)

end GeoVolumeTwo.MotDay.Core

namespace GeoVolumeTwo.MotDay.Core
open Mot Mot.SmallCategories SSet SSet.HomotopyCategory Operations
variable {A B T : SSet.{v}} {k : ℕ}

lemma powerQuasi (B : SSet.{v}) [B.Quasicategory] (k : ℕ) : (power B k).Quasicategory where
  hornFilling' n i a l r := by
    choose x h using fun j => Quasicategory.hornFilling l r (a ≫ entry B k j)
    refine ⟨collect x,?_⟩
    ext m y
    funext j
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (h j) m) y

/-- Bundle the underlying maps before testing invertibility in the core. -/
def combineMap (f : Fin k → (T ⟶ (core (Mapping A B)).toSSet)) :
    T ⟶ Mapping A (power B k) where
  app m := ↾fun x => encode (collect fun i => family ((f i).app m x).val)
  naturality := by
    intro m l a
    ext x
    apply Function.LeftInverse.injective (@encode_family A (power B k) l.unop)
    change family (encode _) = family ((Mapping _ _).map a (encode _))
    rw [family_encode]
    refine Eq.trans ?_ (family_natural (encode (collect fun i => family ((f i).app m x).val)) a.unop).symm
    rw [family_encode]
    refine (congrArg collect (show (fun i => family ((f i).app l (T.map a x)).val) =
      (fun i => (stdSimplex.map a.unop ▷ A) ≫ family ((f i).app m x).val) from ?_)).trans rfl
    funext i
    rw [NatTrans.naturality_apply]
    exact family_natural ((f i).app m x).val a.unop

variable {r : ℕ}

abbrev block (φ : Fin r → Option (Fin k)) (i : Fin k) := {j // φ j = some i}
abbrev arity (φ : Fin r → Option (Fin k)) (i : Fin k) := Fintype.card (block φ i)

def select (A : SSet.{v}) (φ : Fin r → Option (Fin k)) (i : Fin k) :
    power A r ⟶ power A (arity φ i) :=
  collect fun j => entry A r ((Fintype.equivFin (block φ i)).symm j).val

def bundleMap (φ : Fin r → Option (Fin k))
    (f : ∀ i, T ⟶ (core (Mapping (power A (arity φ i)) B)).toSSet) :
    T ⟶ Mapping (power A r) (power B k) :=
  combineMap fun i => f i ≫ induced ((MonoidalClosed.pre (select A φ i)).app B)

abbrev slots (A B : SSet.{v}) (φ : Fin r → Option (Fin k)) (i : Fin k) :=
  (core (operations.{u,v} A B (arity φ i)).toSSet).toSSet

def realizeMap (φ : Fin r → Option (Fin k))
    (f : ∀ i, T ⟶ slots.{u,v} A B φ i) :
    T ⟶ Mapping (power A r) (power B k) :=
  bundleMap φ fun i => f i ≫ induced (operations.{u,v} A B (arity φ i)).ι

end GeoVolumeTwo.MotDay.Core

namespace GeoVolumeTwo.MotDay.Core
open Mot Mot.SmallCategories Mot.Yoneda MotYonedaFree Operations

variable {n : SimplexCategory}

def powers (A : SSet.{v}) [A.Quasicategory] (r : Index n → ℕ)
    (i : Index n) : { X : SSet.{v} // X.Quasicategory } :=
  ⟨power A (r i),powerQuasi _ _⟩

variable {i j : Index n}

def actionMap (f : flags i j ⟶ Mapping A B)
    {m : SimplexCategory} {s : Flag n m} (h : Admissible i j s) : Mot.Family m A B :=
  family (f.app _ (ULift.up (⟨s,h⟩ : {s : Flag n m // Admissible i j s})))

end GeoVolumeTwo.MotDay.Core

namespace GeoVolumeTwo.MotDay.Operations
open Mot MotYonedaFree.Transport
variable {P E : SSet.{v}} {n : ℕ}

def Linear (f : power P n ⟶ E) : Prop :=
  ∀ (i : Fin n) (a : P ⟶ power P n), a ≫ entry P n i = 𝟙 P →
    (∀ j, j ≠ i → ∃ x : Vertex P, a ≫ entry P n j = SSet.const x) →
    Relations.Preserves.{v,u} (a ≫ f)

variable {B : SSet.{v}} {k : ℕ}

def reindex (P : SSet.{v}) (ι : Fin k → Fin n) : power P n ⟶ power P k :=
  collect fun j => entry P n (ι j)

end GeoVolumeTwo.MotDay.Operations

namespace GeoVolumeTwo.MotDay.Expected
open Mot Mot.Yoneda Mot.SmallCategories MotYonedaFree Operations Core

def trivial : Prop :=
  ∀ {X P E : SSet.{v}} [E.Quasicategory] (hc : HasSmallColimits.{v,u} E)
    (y : X ⟶ P) (hd : dense.{u,v} y)
    (ht : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      Mot.Kan.Trivial (restrict.{u,v} y D)) (n : ℕ),
    Mot.Kan.Trivial (restriction.{u,v} y E n)

def presheafHypotheses : Prop :=
  ∀ {B : SSet.{u+1}} [B.Quasicategory] (hs : Small.{u} B.N)
    (y : B ⟶ presheaves B) (hr : represents y) (hf : fullyFaithful y) (hd : dense.{u,u+1} y),
    (raised.{u,v} (presheaves B)).Quasicategory ∧
    HasSmallColimits.{_,u} (raised.{u,v} (presheaves B)) ∧
    dense.{u,_} (inclusion.{u,v} y) ∧
    (∀ (D : SSet.{max (u+1) v}) [D.Quasicategory], HasSmallColimits.{_,u} D →
      Mot.Kan.Trivial (restrict.{u,_} (inclusion.{u,v} y) D))

/-- Equalities of core maps are tested after the monic inclusion into the
ambient mapping simplicial set. All input and lifted slots are core valued. -/
def extendTransitions : Prop :=
  ∀ {n : SimplexCategory} {X A : SSet.{v}} [A.Quasicategory] (hc : HasSmallColimits.{v,u} A)
    (y : X ⟶ A) (hd : dense.{u,v} y)
    (ht : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      Mot.Kan.Trivial (restrict.{u,v} y D))
    (r : Index n → ℕ) (φ : ∀ i j, Fin (r i) → Option (Fin (r j)))
    (p : Partial (powers A r))
    (a : ∀ i j o, (fixedFlags i j).toSSet ⟶ slots.{u,v} A A (φ i j) o)
    (b : ∀ i j o, flags i j ⟶ (core (Mapping (power X (arity (φ i j) o)) A)).toSSet)
    (ha : ∀ i j, realizeMap (φ i j) (a i j) = p.f i j ≫ (core _).ι)
    (sq : ∀ i j o, CommSq (a i j o) (fixedFlags i j).ι
      (induced (restriction.{u,v} y A (arity (φ i j) o))) (b i j o)),
    ∃ (d : ∀ i j o, flags i j ⟶ slots.{u,v} A A (φ i j) o)
      (Z : CoherentSimplex SSet.Quasicategory true n),
      Z.ob = powers A r ∧
      (∀ i j o, (fixedFlags i j).ι ≫ d i j o = a i j o) ∧
      (∀ i j o, d i j o ≫ induced (restriction.{u,v} y A (arity (φ i j) o)) = b i j o) ∧
      (∀ i j, realizeMap (φ i j) (d i j) ≫
        (MonoidalClosed.pre (tuple y (r i))).app (power A (r j)) =
        bundleMap (φ i j) (b i j)) ∧
      (∀ i j m (s : Flag n m) (h : Admissible i j s),
        HEq (Z.act i j m s h) (actionMap (realizeMap (φ i j) (d i j)) h))

def linear_substitution : Prop :=
  ∀ {P E : SSet.{v}} {n : ℕ} {B : SSet.{v}} {k : ℕ} (s : Fin k → ℕ) (ι : ∀ j, Fin (s j) → Fin n)
    (inj : ∀ j, Function.Injective (ι j))
    (disj : ∀ j l, j ≠ l → ∀ a b, ι j a ≠ ι l b)
    (cover : ∀ i, ∃ j a, ι j a = i)
    {f : ∀ j, power P (s j) ⟶ B} (hf : ∀ j, Linear.{u,v} (f j))
    {g : power B k ⟶ E} (hg : Linear.{u,v} g),
    Linear.{u,v} (collect (fun j => reindex P (ι j) ≫ f j) ≫ g)

end GeoVolumeTwo.MotDay.Expected
