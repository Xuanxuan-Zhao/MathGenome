import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.EZ
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CupCap
noncomputable section
open CategoryTheory Opposite Classical
open scoped TensorProduct Simplicial
open JointTopology.LocalSystems
open P202Specs.SingularChains (Simplex face simplexEquiv chainMap)
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.AlexanderWhitney P202Specs.ShuffleModel
open Top03Specs.LocalSingular (realize initial straightPath vertex postcompose)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
namespace JointTopology.BLocalEZ
universe u v w
variable {R : Type u} [CommRing R] {X X' Y Y' : TopCat.{w}} {n m k j : ℕ}

abbrev D (n : ℕ) := TopCat.of (ULift.{w} (Top03Specs.LocalSingular.Domain (op ⦋n⦌)))
def unitS (n : ℕ) : Simplex (D.{w} n) n :=
  (simplexEquiv _ _).symm ⟨ULift.up, continuous_uliftUp⟩
def plot (r : Simplex Y j) : D.{w} j ⟶ Y :=
  TopCat.ofHom ⟨fun x => realize r x.down, (realize r).continuous.comp continuous_uliftDown⟩
abbrev sub (s : Simplex X k) (r : Simplex (D.{w} k) j) :=
  postcompose (plot s) r

variable (L : System.{u,v} R X)
def tr (s : Simplex X k) (r : Simplex (D.{w} k) j) :
    Fiber L s ≃ₗ[R] Fiber L (sub s r) :=
  (L.mapIso ((Groupoid.isoEquivHom _ _).symm
    ((FundamentalGroupoid.map (realize s)).map (FundamentalGroupoid.fromPath
      ⟦straightPath (initial (op ⦋k⦌)) (realize r (initial (op ⦋j⦌))).down⟧)))).toLinearEquiv

structure Model where
  C : TopCat.{w} → TopCat.{w} → ModuleCat.{w} ℤ
  map : ∀ {U U' V V' : TopCat.{w}}, (U ⟶ U') → (V ⟶ V') → (C U V ⟶ C U' V')

def P (n : ℕ) : Model.{w} where
  C U V := ModuleCat.of ℤ (P202Specs.SingularChains.Chains ℤ (productSpace U V) n)
  map f g := (chainMap ℤ ℤ (productMap f g)).f n

def T (n : ℕ) : Model.{w} where
  C U V := ModuleCat.of ℤ (Total ℤ U V n)
  map f g := ModuleCat.ofHom (totalMap ℤ f g n)

structure Op (B E : Model.{w}) where
  app : ∀ U V, B.C U V →ₗ[ℤ] E.C U V
  nat : ∀ {U U' V V'} (f : U ⟶ U') (g : V ⟶ V') z,
    app U' V' (B.map f g z) = E.map f g (app U V z)

variable (A : Set Y) (B : Model.{w})
abbrev Forms := (k : ℕ) → (s : Simplex X k) → B.C (D k) Y →ₗ[ℤ] Fiber L s

/-- Forms in the trivializations over all singular base simplices.
The second equation kills precisely the chains from the fiber subspace. -/
def sections : Submodule R (Forms L (Y := Y) B) where
  carrier := {c | (∀ k (s : Simplex X k) j (r : Simplex (D.{w} k) j) z,
      c k s (B.map (plot r) (𝟙 Y) z) = (tr L s r).symm (c j (sub s r) z)) ∧
    ∀ k (s : Simplex X k) z,
      c k s (B.map (𝟙 _) (P202Specs.EilenbergZilber.subspaceInclusion Y A) z) = 0}
  zero_mem' := by constructor <;> intros <;> simp
  add_mem' := by
    intro a b ha hb
    constructor
    · intros; simp only [Pi.add_apply, LinearMap.add_apply, ha.1, hb.1, map_add]
    · intros; simp only [Pi.add_apply, LinearMap.add_apply, ha.2, hb.2, add_zero]
  smul_mem' := by
    intro t a ha
    constructor
    · intros; simp only [Pi.smul_apply, LinearMap.smul_apply, ha.1, map_smul]
    · intros; simp only [Pi.smul_apply, LinearMap.smul_apply, ha.2, smul_zero]

abbrev Sec := ↥(sections L A B)

variable {B} {E : Model.{w}}
def dual (o : Op B E) : Sec L A E →ₗ[R] Sec L A B where
  toFun c := ⟨fun k s => (c.val k s).comp (o.app _ _), by
    constructor
    · intros; simp only [LinearMap.comp_apply, o.nat, c.property.1]
    · intros; simp only [LinearMap.comp_apply, o.nat, c.property.2]⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def pairS (s : Simplex X n) (t : Simplex Y n) : Simplex (productSpace X Y) n :=
  (simplexEquiv _ _).symm ((realize s).prodMk (realize t))

def gen (i : Diagonal n) (r : Simplex X i.val.1) (t : Simplex Y i.val.2) :
    Total ℤ X Y n := Pi.single i (Finsupp.single r 1 ⊗ₜ[ℤ] Finsupp.single t 1)

abbrev prodPair : Pair.{w} := ⟨productSpace X Y, {z | z.2 ∈ A}⟩
abbrev coeff (Y : TopCat.{w}) := pullback (firstProjection X Y) L

def evalP (c : Sec L A (P n)) : Cochain (coeff L Y) n :=
  fun s => c.val n (postcompose (firstProjection X Y) s)
    (Finsupp.single (pairS (unitS n) (postcompose (secondProjection X Y) s)) 1)

/-- Values on free fiber generators. Vanishing on A gives Hom from the relative quotient. -/
abbrev Values (Y : TopCat.{w}) (n : ℕ) :=
  (i : Diagonal n) → (s : Simplex X i.val.1) → Simplex Y i.val.2 → Fiber L s

def evalT (c : Sec L A (T n)) : Values L Y n :=
  fun i s t => c.val _ s (gen i (unitS _) t)

def relT (a : Values L Y n) := ∀ i s t, inside ⟨Y,A⟩ t → a i s t = 0

structure Data where
  dp : ∀ n, Op (P.{w} (n+1)) (P n)
  dt : ∀ n, Op (T.{w} (n+1)) (T n)
  a : ∀ n, Op (P.{w} n) (T n)
  b : ∀ n, Op (T.{w} n) (P n)
  h : P202Specs.EilenbergZilber.ProductHomotopy.{0,w} ℤ
  l : P202Specs.EilenbergZilber.TensorHomotopy.{0,w} ℤ
  hp : ∀ n, Op (P.{w} n) (P (n+1))
  ht : ∀ n, Op (T.{w} n) (T (n+1))
  dp_eq : ∀ n X Y, (dp n).app X Y = P202Specs.SingularChains.boundary ℤ ℤ (productSpace X Y) n
  dt_eq : ∀ n X Y, (dt n).app X Y = totalBoundary ℤ X Y n
  a_eq : ∀ n X Y, (a n).app X Y = aw ℤ X Y n
  b_eq : ∀ n X Y, (b n).app X Y = shuffle ℤ X Y n
  hp_eq : ∀ n X Y, (hp n).app X Y = h.hom X Y n
  ht_eq : ∀ n X Y, (ht n).app X Y = l.hom X Y n

def homLaw (M : ℕ → Model.{w}) (d : ∀ n, Op (M (n+1)) (M n))
    (h : ∀ n, Op (M n) (M (n+1))) (f : ∀ n, Sec L A (M n) → Sec L A (M n)) : Prop :=
  (∀ c, f 0 c - c = dual L A (h 0) (dual L A (d 0) c)) ∧
  ∀ n c, f (n+1) c - c = dual L A (h (n+1)) (dual L A (d (n+1)) c) +
    dual L A (d n) (dual L A (h n) c)

def laws (e : Data.{w}) : Prop :=
  (∀ n c, dual L A (e.dt (n+1)) (dual L A (e.dt n) c) = 0) ∧
  (∀ n c, dual L A (e.dp n) (dual L A (e.a n) c) =
    dual L A (e.a (n+1)) (dual L A (e.dt n) c)) ∧
  (∀ n c, dual L A (e.dt n) (dual L A (e.b n) c) =
    dual L A (e.b (n+1)) (dual L A (e.dp n) c)) ∧
  homLaw L A P e.dp e.hp (fun n c => dual L A (e.a n) (dual L A (e.b n) c)) ∧
  homLaw L A T e.dt e.ht (fun n c => dual L A (e.b n) (dual L A (e.a n) c))

def coordinates (e : Data.{w}) : Prop :=
  ∀ n, Function.Injective (evalP L A (n := n)) ∧
    Set.range (evalP L A (n := n)) = (vanishing (prodPair (X := X) A) (coeff L Y) n : Set _) ∧
    Function.Injective (evalT L A (n := n)) ∧
    Set.range (evalT L A (n := n)) = {a | relT L A a} ∧
    ∀ c, evalP L A (dual L A (e.dp n) c) = coboundary (coeff L Y) n (evalP L A c)

def cross (p q : ℕ) (a : Cochain L p) (b : Simplex Y q → R) : Values L Y (p+q) :=
  Pi.single (⟨(p,q),rfl⟩ : Diagonal (p+q)) (fun s t => b t • a s)

def cupLaw (e : Data.{w}) : Prop := ∀ p q (a : Cochain L p) (b : Simplex Y q → R),
  (∀ t, inside ⟨Y,A⟩ t → b t = 0) →
  ∃ c : Sec L A (T (p+q)), evalT L A c = cross L p q a b ∧
    ∀ s, evalP L A (dual L A (e.a (p+q)) c) s =
      b (interval (postcompose (secondProjection X Y) s) p q le_rfl) •
      CupCapSpec.readFace a (intervalInclusion 0 p (p+q) (by omega))
        (postcompose (firstProjection X Y) s)

def Good (M : Model.{w}) : Prop :=
  ∀ {U U' U'' V V' V'' : TopCat.{w}} (f : U ⟶ U') (f' : U' ⟶ U'')
    (g : V ⟶ V') (g' : V' ⟶ V'') z,
    M.map f' g' (M.map f g z) = M.map (f ≫ f') (g ≫ g') z

def naturalType : Prop :=
  (∀ n, Good (P.{w} n) ∧ Good (T.{w} n)) ∧
  ∀ (R : Type u) [CommRing R] {X X' Y Y' : TopCat.{w}}
    (L : System.{u,v} R X) (K : System.{u,v} R X') (A : Set Y) (A' : Set Y')
    (f : X ⟶ X') (g : Y ⟶ Y') (_ : Set.MapsTo g A A') (η : pullback f K ⟶ L),
    ∃ pullSec : ∀ B : Model.{w}, Good B → Sec K A' B →ₗ[R] Sec L A B,
      (∀ B h c k s z, (pullSec B h c).val k s z =
        η.app ⟨vertex s 0⟩ (c.val k (postcompose f s) (B.map (𝟙 _) g z))) ∧
      ∀ B E h h' (o : Op B E) c, pullSec B h (dual K A' o c) = dual L A o (pullSec E h' c)

def result : Prop :=
  ∃ e : Data.{w}, ∀ (R : Type u) [CommRing R] {X Y : TopCat.{w}}
    (L : System.{u,v} R X) (A : Set Y), coordinates L A e ∧ laws L A e ∧ cupLaw L A e
end JointTopology.BLocalEZ
