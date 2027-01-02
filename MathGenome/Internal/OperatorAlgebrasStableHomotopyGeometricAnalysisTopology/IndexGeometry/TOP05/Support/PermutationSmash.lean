import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PermutationSmash
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Convolution
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.PermutationSmash
open OrthogonalSpec PermutationSpec
universe u
set_option maxHeartbeats 800000
variable {q r s : Deg} {a b c d n m : ℕ}
abbrev El (X : SimSpec.{u}) (a : ℕ) (q : Deg) := (X.level a).obj.obj q
abbrev idA (q : Deg) (a : ℕ) : Arrow q a a := ⟨_,.identArrow⟩
abbrev zeroA (q : Deg) (a b : ℕ) : Arrow q a b := ⟨_,.zero⟩
def mult (i : Arrow q b c) (j : Arrow q a b) : Arrow q a c :=
  ⟨_, .comp j.property i.property (Enriched.compC.comp
    (i.val.continuous.prodMk j.val.continuous))⟩
def block (i : Arrow q a c) (j : Arrow q b d) : Arrow q (a+b) (c+d) :=
  ⟨_, .sum i.property j.property (Enriched.dsC.comp
    (i.val.continuous.prodMk j.val.continuous))⟩

variable (A B : SimSpec.{u})
inductive Term (n : ℕ) (q : Deg) : Type u
| base
| gen {a b : ℕ} (i : Arrow q (a+b) n) (x : El A a q) (y : El B b q)

variable {A B} {T X Y : SimSpec.{u}}
def eval (p : ProductMap A B T) : Term A B n q → El T n q
| .base => (T.level n).pt q
| .gen i x y => T.act i (p.pair q _ _ x y)

/-- Identify terms when every pairing agrees on their evaluations. Quantifying
over targets in Prop keeps the quotient small. The resulting canonical pairing
itself belongs to this class, and every generator is an action on its image. -/
def Rel (x y : Term A B n q) := ∀ (T : SimSpec.{u}) (p : ProductMap A B T), eval p x = eval p y
abbrev At (A B : SimSpec.{u}) (n : ℕ) (q : Deg) := Quot (@Rel q n A B)
def mk (t : Term A B n q) : At A B n q := Quot.mk _ t
def run (p : ProductMap A B T) : At A B n q → El T n q :=
  Quot.lift (eval p) (fun _ _ h => h T p)
theorem detect {x y : At A B n q} (h : ∀ T (p : ProductMap A B T), run p x = run p y) :
    x = y := by
  induction x using Quot.inductionOn
  induction y using Quot.inductionOn
  exact Quot.sound h

def reindex (f : q ⟶ r) : Term A B n q → Term A B n r
| .base => .base
| .gen i x y => .gen (pull f i) ((A.level _).obj.map f x) ((B.level _).obj.map f y)
theorem evalRe (p : ProductMap A B T) (f : q ⟶ r) (t : Term A B n q) :
    eval p (reindex f t) = (T.level n).obj.map f (eval p t) := by
  cases t with
  | base => exact ((T.level n).nat f).symm
  | gen => simp only [eval,reindex,T.nat,p.simpNat]
def re (f : q ⟶ r) : At A B n q → At A B n r :=
  Quot.lift (fun t => mk (reindex f t)) (by
    intro x y h
    apply Quot.sound
    intro T p
    rw [evalRe,evalRe,h T p])
theorem runRe (p : ProductMap A B T) (f : q ⟶ r) (x : At A B n q) :
    run p (re f x) = (T.level n).obj.map f (run p x) := by
  induction x using Quot.inductionOn with | _ t => exact evalRe p f t

def post (j : Arrow q m n) : Term A B m q → Term A B n q
| .base => .base
| .gen i x y => .gen (mult j i) x y
theorem evalPost (p : ProductMap A B T) (j : Arrow q m n) (t : Term A B m q) :
    eval p (post j t) = T.act j (eval p t) := by
  cases t with
  | base => exact (T.base j).symm
  | gen i x y => exact T.comp i j _ (fun _ => rfl) _
def act (j : Arrow q m n) : At A B m q → At A B n q :=
  Quot.lift (fun t => mk (post j t)) (by
    intro x y h
    apply Quot.sound
    intro T p
    rw [evalPost,evalPost,h T p])
theorem runAct (p : ProductMap A B T) (j : Arrow q m n) (x : At A B m q) :
    run p (act j x) = T.act j (run p x) := by
  induction x using Quot.inductionOn with | _ t => exact evalPost p j t
variable (A B)
abbrev level (n : ℕ) : Based.{u} where
  obj := {
    obj := At A B n
    map := fun f => ↾(re f)
    map_id := by
      intro q
      apply ConcreteCategory.hom_ext
      intro x
      apply detect
      intro T p
      change run p (re (𝟙 q) x) = run p x
      rw [runRe,CategoryTheory.Functor.map_id]
      rfl
    map_comp := by
      intro q r s f g
      apply ConcreteCategory.hom_ext
      intro x
      apply detect
      intro T p
      change run p (re (f ≫ g) x) = run p (re g (re f x))
      rw [runRe,runRe,runRe,Functor.map_comp]
      rfl }
  pt _ := mk .base
  nat _ := rfl

abbrev smash : SimSpec.{u} where
  level := level A B
  act := fun i => act i
  nat := by
    intro q r a b f i x
    apply detect
    intro T p
    change run p (re f (act i x)) = run p (act _ (re f x))
    rw [runRe,runAct,runAct,runRe,T.nat]
  zero := by
    intro q a b x
    apply detect
    intro T p
    rw [runAct,T.zero]
    rfl
  base _ := rfl
  ident := by
    intro q n x
    apply detect
    intro T p
    rw [runAct,T.ident]
  comp := by
    intro q a b c i j k h x
    apply detect
    intro T p
    rw [runAct,runAct,runAct,T.comp i j k h]

variable {A B}
def gen (q : Deg) (a b : ℕ) (x : El A a q) (y : El B b q) : At A B (a+b) q :=
  mk (.gen (idA q _) x y)
theorem runGen (p : ProductMap A B T) (x : El A a q) (y : El B b q) :
    run p (gen q a b x y) = p.pair q a b x y := T.ident _
def pairing (A B : SimSpec.{u}) : ProductMap A B (smash A B) where
  pair := gen
  simpNat _ _ _ _ _ := rfl
  left := by
    intro q a b y
    apply detect
    intro T p
    rw [runGen,p.left]
    rfl
  right := by
    intro q a b x
    apply detect
    intro T p
    rw [runGen,p.right]
    rfl
  nat := by
    intro q a b c d i j k h x y
    apply detect
    intro T p
    change run p (gen q c d _ _) = run p (act k (gen q a b x y))
    rw [runAct,runGen,runGen,p.nat i j k h]

def descend (p : ProductMap A B T) : Hom (smash A B) T where
  app n := {
    app q := ↾(run p)
    naturality := by
      intro q r f
      apply ConcreteCategory.hom_ext
      intro x
      exact runRe p f x }
  pt _ _ := rfl
  nat i x := runAct p i x

theorem universal (A B : SimSpec.{u}) : universalPair (pairing A B) := by
  intro T p
  refine ⟨descend p, fun _ _ _ x y => runGen p x y, ?_⟩
  intro g hg
  apply Hom.ext
  funext n
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro z
  change At A B n q at z
  induction z using Quot.inductionOn with
  | _ t =>
    cases t with
    | base => exact (show Hom _ _ from g).pt n q
    | @gen a b i x y =>
      have e : mult i (idA q _) = i :=
        Subtype.ext (ContinuousMap.ext fun t => compose_unit (i.val t))
      have h := (show Hom _ _ from g).nat i ((pairing A B).pair q a b x y)
      have h' : (smash A B).act i ((pairing A B).pair q a b x y) =
          mk (.gen i x y) := congrArg (fun j => mk (.gen j x y)) e
      rw [h',hg] at h
      exact h

abbrev res (X : SimSpec.{u}) (f : q ⟶ r) {n} (x : El X n q) : El X n r :=
  (X.level n).obj.map f x
abbrev pt (X : SimSpec.{u}) (n : ℕ) (q : Deg) := (X.level n).pt q
abbrev atH (p : Hom X Y) {n q} (x : El X n q) : El Y n q := (p.app n).app q x
theorem resH (p : Hom X Y) (f : q ⟶ r) (x : El X n q) :
    atH p (res X f x) = res Y f (atH p x) :=
  ConcreteCategory.congr_hom ((p.app n).naturality f) x

theorem blocks (X : SimSpec.{u}) (i : Arrow q a c) (j : Arrow q b d)
    (x : El X (a+b) q) :
    X.act (block (idA q c) j) (X.act (block i (idA q b)) x) = X.act (block i j) x := by
  symm
  apply X.comp
  intro t
  change directSum _ _ = compose (directSum (unit c) (j.val t)) (directSum (i.val t) (unit b))
  rw [Convolution.interchange,unit_compose,compose_unit]
theorem blocks' (X : SimSpec.{u}) (i : Arrow q a c) (j : Arrow q b d)
    (x : El X (a+b) q) :
    X.act (block i (idA q d)) (X.act (block (idA q a) j) x) = X.act (block i j) x := by
  symm
  apply X.comp
  intro t
  change directSum _ _ = compose (directSum (i.val t) (unit d)) (directSum (unit a) (j.val t))
  rw [Convolution.interchange,unit_compose,compose_unit]

/-- A simplex of the internal hom at level a. The argument f ranges over
all simplicial operators out of q, so restriction acts by precomposition. -/
@[ext] structure Sec (B X : SimSpec.{u}) (a : ℕ) (q : Deg) where
  val : ∀ {r : Deg}, (q ⟶ r) → ∀ {b}, El B b r → El X (a+b) r
  base : ∀ {r} (f : q ⟶ r) b, val f (pt B b r) = pt X (a+b) r
  nat : ∀ {r s} (f : q ⟶ r) (g : r ⟶ s) {b} (y : El B b r),
    res X g (val f y) = val (f ≫ g) (res B g y)
  action : ∀ {r} (f : q ⟶ r) {b d} (j : Arrow r b d) y,
    val f (B.act j y) = X.act (block (idA r a) j) (val f y)

def restrict (f : q ⟶ r) (z : Sec B X a q) : Sec B X a r where
  val g _ y := z.val (f ≫ g) y
  base g b := z.base _ b
  nat g h _ y := by rw [z.nat,Category.assoc]
  action g _ _ j y := z.action _ j y

def move (i : Arrow q a c) (z : Sec B X a q) : Sec B X c q where
  val f _ y := X.act (block (pull f i) (idA _ _)) (z.val f y)
  base f b := by rw [z.base,X.base]
  nat f g _ y := by
    have h : pull g (pull f i) = pull (f ≫ g) i :=
      Subtype.ext (ContinuousMap.ext fun t => congrArg i.val (Convexity.StdSimplex.map_comp t g.unop f.unop).symm)
    unfold res
    rw [X.nat,show pull g (block (pull f i) (idA _ _)) =
      block (pull g (pull f i)) (idA _ _) from rfl,h]
    exact congrArg (X.act _) (z.nat f g y)
  action f _ _ j y := by rw [z.action,blocks,blocks']

abbrev secLevel (B X : SimSpec.{u}) (a : ℕ) : Based.{u} where
  obj := {
    obj := Sec B X a
    map := fun f => ↾(restrict f)
    map_id := by
      intro q
      apply ConcreteCategory.hom_ext
      intro z
      apply Sec.ext
      funext r f b y
      exact congrArg (fun g => z.val g y) (Category.id_comp f)
    map_comp := by
      intro q r s f g
      apply ConcreteCategory.hom_ext
      intro z
      apply Sec.ext
      funext t h b y
      exact congrArg (fun l => z.val l y) (Category.assoc f g h) }
  pt q := {
    val := fun {_} _ {_} _ => pt X _ _
    base := by intros; rfl
    nat := fun _ g _ _ => (X.level _).nat g
    action := fun _ _ _ j _ => (X.base _).symm }
  nat _ := rfl

abbrev internal (B X : SimSpec.{u}) : SimSpec.{u} where
  level := secLevel B X
  act := fun i => move i
  nat := by
    intro q r a c f i z
    apply Sec.ext
    funext s g b y
    have h : pull (f ≫ g) i = pull g (pull f i) :=
      Subtype.ext (ContinuousMap.ext fun t => congrArg i.val (Convexity.StdSimplex.map_comp t g.unop f.unop))
    exact congrArg (fun k => X.act (block k (idA s b)) (z.val (f ≫ g) y)) h
  zero := by
    intro q a c z
    apply Sec.ext
    funext r f b y
    have e : block (zeroA r a c) (idA r b) = zeroA r _ _ :=
      Subtype.ext (ContinuousMap.ext fun _ => Convolution.dsBase (OnePoint.infty : J a c) (unit b) (.inl rfl))
    exact (congrArg (fun k => X.act k (z.val f y)) e).trans (X.zero _)
  base := by
    intro q a c i
    apply Sec.ext
    funext r f b y
    exact X.base _
  ident := by
    intro q a z
    apply Sec.ext
    funext r f b y
    have e : block (idA r a) (idA r b) = idA r _ :=
      Subtype.ext (ContinuousMap.ext fun _ => Convolution.dsUnit _ _)
    exact (congrArg (fun k => X.act k (z.val f y)) e).trans (X.ident _)
  comp := by
    intro q a c d i j k h z
    apply Sec.ext
    funext r f b y
    apply X.comp (block (pull f i) (idA r b)) (block (pull f j) (idA r b))
      (block (pull f k) (idA r b)) _ (z.val f y)
    intro t
    change directSum (k.val _) (unit b) = compose (directSum (j.val _) (unit b)) (directSum (i.val _) (unit b))
    rw [h,Convolution.interchange,unit_compose]

def mapSec (B : SimSpec.{u}) (p : Hom X Y) : Hom (internal B X) (internal B Y) where
  app a := {
    app q := ↾fun z => (show Sec B Y a q from {
      val := fun f _ y => atH p (z.val f y)
      base := by intros; rw [z.base]; exact p.pt _ _
      nat := by intros; rw [← resH,z.nat]
      action := by intros; rw [z.action]; exact p.nat _ _ })
    naturality := by intros; rfl }
  pt := by
    intro n q
    apply Sec.ext
    funext r f b y
    exact p.pt _ _
  nat := by
    intro q a c i z
    apply Sec.ext
    funext r f b y
    exact p.nat _ _

def curry (p : ProductMap A B X) : Hom A (internal B X) where
  app a := {
    app q := ↾fun x => (show Sec B X a q from {
      val := fun {r} f b y => p.pair r a b (res A f x) y
      base := fun _ _ => p.right _ _ _ _
      nat := by
        intro r s f g b y
        unfold res
        rw [p.simpNat,Functor.map_comp]
        rfl
      action := by
        intro r f b d j y
        have h := p.nat (idA r a) j (block (idA r a) j) (fun _ => rfl) (res A f x) y
        rw [A.ident] at h
        exact h })
    naturality := by
      intro q r f
      apply ConcreteCategory.hom_ext
      intro x
      apply Sec.ext
      funext s g b y
      exact congrArg (fun w => p.pair s a b w y)
        (show res A g (res A f x) = res A (f ≫ g) x by unfold res; rw [Functor.map_comp]; rfl) }
  pt := by
    intro a q
    apply Sec.ext
    funext r f b y
    exact (congrArg (fun w => p.pair r a b w y) ((A.level a).nat f)).trans (p.left _ _ _ _)
  nat := by
    intro q a c i x
    apply Sec.ext
    funext r f b y
    change p.pair r c b (res A f (A.act i x)) y =
      X.act (block (pull f i) (idA r b)) (p.pair r a b (res A f x) y)
    have h := p.nat (pull f i) (idA r b) (block (pull f i) (idA r b)) (fun _ => rfl) (res A f x) y
    rw [B.ident] at h
    unfold res
    rw [A.nat]
    exact h

def uncurry (g : Hom A (internal B X)) : ProductMap A B X where
  pair q _ _ x y := (atH g x).val (𝟙 q) y
  simpNat := by
    intro q r f a b x y
    have h := (atH g x).nat (𝟙 q) f y
    rw [Category.id_comp] at h
    refine h.trans ?_
    change _ = (atH g (res A f x)).val (𝟙 r) _
    rw [resH]
    exact congrArg (fun l => (atH g x).val l (res B f y)) (Category.comp_id f).symm
  left := by
    intro q a b y
    exact congrArg (fun z : Sec B X a q => z.val (𝟙 q) y) (g.pt a q)
  right := fun q a b x => (atH g x).base _ _
  nat := by
    intro q a b c d i j k h x y
    have e : k = block i j := Subtype.ext (ContinuousMap.ext h)
    subst k
    have e' : pull (𝟙 q) i = i :=
      Subtype.ext (ContinuousMap.ext fun t => congrArg i.val (Convexity.StdSimplex.map_id t))
    unfold atH
    rw [g.nat]
    change (move i (atH g x)).val _ _ = _
    rw [Sec.action]
    change X.act _ (X.act (block (pull (𝟙 q) i) (idA q b)) _) = _
    rw [e',blocks]

variable {K D : SSet.{u}} {L : K.Subcomplex}
/-- A family in Y parametrized by K with a specified lift to X on L.
The level shift by a uses the second block for the spectrum action. -/
@[ext] structure Box (p : Hom X Y) (a : ℕ) {K : SSet.{u}} (L : K.Subcomplex)
    (b : ℕ) (q : Deg) where
  lo : ∀ {r}, (q ⟶ r) → K.obj r → El Y (a+b) r
  hi : ∀ {r}, (q ⟶ r) → (x : K.obj r) → x ∈ L.obj r → El X (a+b) r
  ln : ∀ {r s} (f : q ⟶ r) (g : r ⟶ s) x, res Y g (lo f x) = lo (f ≫ g) (K.map g x)
  hn : ∀ {r s} (f : q ⟶ r) (g : r ⟶ s) x h, res X g (hi f x h) =
    hi (f ≫ g) (K.map g x) (L.map g h)
  eq : ∀ {r} (f : q ⟶ r) x h, atH p (hi f x h) = lo f x

variable {p : Hom X Y}
def boxRes (f : q ⟶ r) (z : Box p a L b q) : Box p a L b r where
  lo g := z.lo (f ≫ g)
  hi g := z.hi (f ≫ g)
  ln g h x := by rw [z.ln,Category.assoc]
  hn g h x hx := by rw [z.hn,Category.assoc]
  eq g := z.eq _

def boxAct (i : Arrow q b d) (z : Box p a L b q) : Box p a L d q where
  lo f x := Y.act (block (idA _ a) (pull f i)) (z.lo f x)
  hi f x h := X.act (block (idA _ a) (pull f i)) (z.hi f x h)
  ln f g x := by
    have e : pull g (pull f i) = pull (f ≫ g) i :=
      Subtype.ext (ContinuousMap.ext fun t => congrArg i.val (Convexity.StdSimplex.map_comp t g.unop f.unop).symm)
    unfold res
    rw [Y.nat, show pull g (block (idA _ a) (pull f i)) =
      block (idA _ a) (pull g (pull f i)) from rfl,e]
    exact congrArg (Y.act _) (z.ln f g x)
  hn f g x hx := by
    have e : pull g (pull f i) = pull (f ≫ g) i :=
      Subtype.ext (ContinuousMap.ext fun t => congrArg i.val (Convexity.StdSimplex.map_comp t g.unop f.unop).symm)
    unfold res
    rw [X.nat, show pull g (block (idA _ a) (pull f i)) =
      block (idA _ a) (pull g (pull f i)) from rfl,e]
    exact congrArg (X.act _) (z.hn f g x hx)
  eq f x h := (p.nat _ _).trans (congrArg (Y.act _) (z.eq f x h))

abbrev boxLevel (p : Hom X Y) (a : ℕ) (L : K.Subcomplex) (b : ℕ) : Based.{u} where
  obj := {
    obj := Box p a L b
    map := fun f => ↾(boxRes f)
    map_id := by
      intro q
      apply ConcreteCategory.hom_ext
      intro z
      apply Box.ext
      · funext r f
        exact congrArg (fun g => z.lo g) (Category.id_comp f)
      · funext r f
        exact congrArg (fun g => z.hi g) (Category.id_comp f)
    map_comp := by
      intro q r s f g
      apply ConcreteCategory.hom_ext
      intro z
      apply Box.ext
      · funext t h
        exact congrArg (fun l => z.lo l) (Category.assoc f g h)
      · funext t h
        exact congrArg (fun l => z.hi l) (Category.assoc f g h) }
  pt q := {
    lo := fun _ _ => pt Y _ _
    hi := fun _ _ _ => pt X _ _
    ln := fun _ g _ => (Y.level _).nat g
    hn := fun _ g _ _ => (X.level _).nat g
    eq := fun _ _ _ => p.pt _ _ }
  nat _ := rfl

abbrev boxes (p : Hom X Y) (a : ℕ) (L : K.Subcomplex) : SimSpec.{u} where
  level := boxLevel p a L
  act := fun i => boxAct i
  nat := by
    intro q r b d f i z
    have e {s} (g : r ⟶ s) : pull (f ≫ g) i = pull g (pull f i) :=
      Subtype.ext (ContinuousMap.ext fun t => congrArg i.val (Convexity.StdSimplex.map_comp t g.unop f.unop))
    apply Box.ext
    · funext s g x
      exact congrArg (fun k => Y.act (block (idA s a) k) (z.lo (f ≫ g) x)) (e g)
    · funext s g x h
      exact congrArg (fun k => X.act (block (idA s a) k) (z.hi (f ≫ g) x h)) (e g)
  zero := by
    intro q b d z
    have e (r) : block (idA r a) (zeroA r b d) = zeroA r _ _ :=
      Subtype.ext (ContinuousMap.ext fun _ => Convolution.dsBase (unit a) (OnePoint.infty : J b d) (.inr rfl))
    apply Box.ext
    · funext r f x
      exact (congrArg (fun k => Y.act k (z.lo f x)) (e r)).trans (Y.zero _)
    · funext r f x h
      exact (congrArg (fun k => X.act k (z.hi f x h)) (e r)).trans (X.zero _)
  base := by
    intro q b d i
    apply Box.ext
    · funext r f x
      exact Y.base _
    · funext r f x h
      exact X.base _
  ident := by
    intro q b z
    have e (r) : block (idA r a) (idA r b) = idA r _ :=
      Subtype.ext (ContinuousMap.ext fun _ => Convolution.dsUnit _ _)
    apply Box.ext
    · funext r f x
      exact (congrArg (fun k => Y.act k (z.lo f x)) (e r)).trans (Y.ident _)
    · funext r f x h
      exact (congrArg (fun k => X.act k (z.hi f x h)) (e r)).trans (X.ident _)
  comp := by
    intro q b c d i j k h z
    have e {r} (f : q ⟶ r) (t) : (block (idA r a) (pull f k)).val t =
        compose ((block (idA r a) (pull f j)).val t) ((block (idA r a) (pull f i)).val t) := by
      change directSum (unit a) (k.val _) = compose (directSum (unit a) (j.val _)) (directSum (unit a) (i.val _))
      rw [h,Convolution.interchange,unit_compose]
    apply Box.ext
    · funext r f x
      exact Y.comp _ _ _ (e f) (z.lo f x)
    · funext r f x hx
      exact X.comp _ _ _ (e f) (z.hi f x hx)

abbrev full (p : Hom X Y) (a : ℕ) (K : SSet.{u}) := boxes p a (⊤ : K.Subcomplex)
def forgetBox (p : Hom X Y) (a : ℕ) (L : K.Subcomplex) : Hom (full p a K) (boxes p a L) where
  app b := {
    app q := ↾fun z => (show Box p a L b q from {
      lo := z.lo
      hi := fun f x _ => z.hi f x trivial
      ln := z.ln
      hn := fun f g x _ => z.hn f g x trivial
      eq := fun f x _ => z.eq f x trivial })
    naturality := by intros; rfl }
  pt _ _ := rfl
  nat _ _ := rfl

abbrev prod (D K : SSet.{u}) : SSet.{u} where
  obj q := D.obj q × K.obj q
  map f := ↾fun z => (D.map f z.1,K.map f z.2)
  map_id := by
    intro q
    rw [D.map_id,K.map_id]
    rfl
  map_comp := by
    intro q r s f g
    rw [D.map_comp,K.map_comp]
    rfl

def sides (R : D.Subcomplex) (L : K.Subcomplex) : (prod D K).Subcomplex where
  obj q := {z | z.1 ∈ R.obj q ∨ z.2 ∈ L.obj q}
  map f _ h := h.imp (fun e => R.map f e) (fun e => L.map f e)

abbrev BL (p : Hom X Y) (a : ℕ) (L : K.Subcomplex) (b : ℕ) := (boxLevel p a L b).obj
theorem boxNat (v : D ⟶ BL p a L b) (f : q ⟶ r) (z : D.obj q) :
    boxRes f (v.app q z) = v.app r (D.map f z) :=
  (ConcreteCategory.congr_hom (v.naturality f) z).symm

theorem loNat (v : D ⟶ BL p a L b) (f : q ⟶ r) (z : D.obj q) (x : K.obj q) :
    res Y f ((v.app q z).lo (𝟙 q) x) =
      (v.app r (D.map f z)).lo (𝟙 r) (K.map f x) := by
  rw [← boxNat,Box.ln]
  simp only [boxRes,Category.id_comp,Category.comp_id]

theorem hiNat (v : D ⟶ BL p a L b) (f : q ⟶ r) (z : D.obj q) (x : K.obj q) (h : x ∈ L.obj q) :
    res X f ((v.app q z).hi (𝟙 q) x h) =
      (v.app r (D.map f z)).hi (𝟙 r) (K.map f x) (L.map f h) := by
  rw [← boxNat,Box.hn]
  simp only [boxRes,Category.id_comp,Category.comp_id]

theorem allMono (hp : PermutationSpec.trivial (show X ⟶ Y from p)) (n : ℕ)
    {D : SSet.{u}} (S : D.Subcomplex) : HasLiftingProperty S.ι (p.app n) := by
  have h : (MorphismProperty.monomorphisms SSet.{u}).rlp (p.app n) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨k⟩
    exact hp n k
  exact h _ (MorphismProperty.monomorphisms.infer_property _)

/-- Extend a partial family by gluing on (R × K) ∪ (D × L).
The inclusion of this union into D × K is a simplicial monomorphism. -/
theorem boxLift (hp : PermutationSpec.trivial (show X ⟶ Y from p))
    (a b : ℕ) (L : K.Subcomplex) (R : D.Subcomplex) :
    HasLiftingProperty R.ι ((forgetBox p a L).app b) := by
  classical
  constructor
  intro u v sq
  change (R : SSet) ⟶ BL p a (⊤ : K.Subcomplex) b at u
  change D ⟶ BL p a L b at v
  have compat (q) (z : D.obj q) (hz : z ∈ R.obj q) :
      atH (forgetBox p a L) (u.app q ⟨z,hz⟩) = v.app q z :=
    ConcreteCategory.congr_hom (congrArg (fun w => NatTrans.app w q) sq.w) ⟨z,hz⟩
  let glue (q) (z : D.obj q) (x : K.obj q) (h : z ∈ R.obj q ∨ x ∈ L.obj q) : El X (a+b) q :=
    if hz : z ∈ R.obj q then (u.app q ⟨z,hz⟩).hi (𝟙 q) x trivial
    else (v.app q z).hi (𝟙 q) x (h.resolve_left hz)
  have gl (q) (z : D.obj q) x h (hz : z ∈ R.obj q) :
      glue q z x h = (u.app q ⟨z,hz⟩).hi (𝟙 q) x trivial := dite_eq_left hz
  have gr (q) (z : D.obj q) x h (hx : x ∈ L.obj q) :
      glue q z x h = (v.app q z).hi (𝟙 q) x hx := by
    by_cases hz : z ∈ R.obj q
    · rw [gl _ _ _ h hz,← compat q z hz]
      rfl
    · exact dite_eq_right hz
  let top : (sides R L : SSet) ⟶ (X.level (a+b)).obj := {
    app q := ↾fun z => glue q z.val.1 z.val.2 z.property
    naturality := by
      intro q r f
      apply ConcreteCategory.hom_ext
      rintro ⟨⟨z,x⟩,h⟩
      change glue r (D.map f z) (K.map f x) ((sides R L).map f h) = res X f (glue q z x h)
      change z ∈ R.obj q ∨ x ∈ L.obj q at h
      rcases h with hz|hx
      · rw [gl _ _ _ (.inl hz) hz,gl _ _ _ (.inl (R.map f hz)) (R.map f hz)]
        exact (hiNat u f ⟨z,hz⟩ x trivial).symm
      · rw [gr _ _ _ (.inr hx) hx,gr _ _ _ (.inr (L.map f hx)) (L.map f hx)]
        exact (hiNat v f z x hx).symm }
  let bot : prod D K ⟶ (Y.level (a+b)).obj := {
    app q := ↾fun z => (v.app q z.1).lo (𝟙 q) z.2
    naturality := by
      intro q r f
      apply ConcreteCategory.hom_ext
      intro z
      exact (loNat v f z.1 z.2).symm }
  have sq' : CommSq top (sides R L).ι (p.app (a+b)) bot := by
    constructor
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨z,x⟩,h⟩
    change atH p (glue q z x h) = (v.app q z).lo (𝟙 q) x
    change z ∈ R.obj q ∨ x ∈ L.obj q at h
    rcases h with hz|hx
    · erw [gl _ _ _ (.inl hz) hz,Box.eq,← compat q z hz]
      rfl
    · rw [gr _ _ _ (.inr hx) hx,Box.eq]
  have := allMono hp (a+b) (sides R L)
  let w := sq'.lift
  have wl (q) (z : D.obj q) x (h : z ∈ R.obj q ∨ x ∈ L.obj q) :
      w.app q (z,x) = glue q z x h :=
    ConcreteCategory.congr_hom (congrArg (fun t => NatTrans.app t q) sq'.fac_left) ⟨(z,x),h⟩
  let l : D ⟶ BL p a (⊤ : K.Subcomplex) b := {
    app q := ↾fun z => (show Box p a ⊤ b q from {
      lo := (v.app q z).lo
      hi := fun {r} f x _ => w.app r (D.map f z,x)
      ln := (v.app q z).ln
      hn := by
        intro r s f g x hx
        rw [D.map_comp]
        exact (ConcreteCategory.congr_hom (w.naturality g) (show (prod D K).obj r from (D.map f z,x))).symm
      eq := by
        intro r f x hx
        have e : atH p (w.app r (D.map f z,x)) = (v.app r (D.map f z)).lo (𝟙 r) x :=
          congrArg (fun t : prod D K ⟶ (Y.level (a+b)).obj => t.app r (D.map f z,x)) sq'.fac_right
        rw [e,← boxNat]
        simp only [boxRes,Category.comp_id] })
    naturality := by
      intro q r f
      apply ConcreteCategory.hom_ext
      intro z
      apply Box.ext
      · exact congrArg (@Box.lo _ _ _ _ _ L b r) (boxNat v f z).symm
      · funext s g x hx
        change w.app s (D.map g (D.map f z),x) = w.app s (D.map (f ≫ g) z,x)
        rw [D.map_comp]
        rfl }
  refine ⟨⟨l,?_,?_⟩⟩
  · apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    rintro ⟨z,hz⟩
    apply Box.ext
    · exact congrArg (@Box.lo _ _ _ _ _ L b q) (compat q z hz).symm
    · funext r f x hx
      change w.app r (D.map f z,x) = (u.app q ⟨z,hz⟩).hi f x _
      rw [wl _ _ _ (.inl (R.map f hz)),gl _ _ _ (.inl (R.map f hz)) (R.map f hz)]
      have e := boxNat u f ⟨z,hz⟩
      change boxRes f _ = u.app r ⟨D.map f z,R.map f hz⟩ at e
      rw [← e]
      simp only [boxRes,Category.comp_id]
  · apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro z
    apply Box.ext
    · rfl
    · funext r f x hx
      change w.app r (D.map f z,x) = (v.app q z).hi f x hx
      rw [wl _ _ _ (.inr hx),gr _ _ _ (.inr hx) hx,← boxNat]
      simp only [boxRes,Category.comp_id]

abbrev SL (B X : SimSpec.{u}) (a : ℕ) := (secLevel B X a).obj

theorem secNat (v : K ⟶ SL B Y a) (f : q ⟶ r) (x : K.obj q) :
    restrict f (v.app q x) = v.app r (K.map f x) :=
  (ConcreteCategory.congr_hom (v.naturality f) x).symm

theorem secEval (v : K ⟶ SL B Y a) (f : q ⟶ r) (x : K.obj q) (y : El B b r) :
    (v.app r (K.map f x)).val (𝟙 r) y = (v.app q x).val f y := by
  rw [← secNat]
  simp only [restrict,Category.comp_id]

theorem secRes (v : K ⟶ SL B Y a) (f : q ⟶ r) (g : r ⟶ s) (x : K.obj r) (y : El B b q) :
    res Y g ((v.app r x).val (𝟙 r) (res B f y)) =
      (v.app s (K.map g x)).val (𝟙 s) (res B (f ≫ g) y) := by
  rw [Sec.nat,Category.id_comp,secEval]
  unfold res
  rw [(B.level b).obj.map_comp]
  rfl

/-- Transpose the square into a map from B to the spectrum of partial
families, lift by cofibrancy of B, and evaluate to recover a diagonal. -/
theorem secLift (hB : cofibrant B) (hp : PermutationSpec.trivial (show X ⟶ Y from p))
    (a : ℕ) (L : K.Subcomplex) :
    HasLiftingProperty L.ι ((mapSec B p).app a) := by
  constructor
  intro u v sq
  change (L : SSet) ⟶ SL B X a at u
  change K ⟶ SL B Y a at v
  have compat (q) (x : K.obj q) (hx : x ∈ L.obj q) :
      atH (mapSec B p) (u.app q ⟨x,hx⟩) = v.app q x :=
    ConcreteCategory.congr_hom (congrArg (fun w => NatTrans.app w q) sq.w) ⟨x,hx⟩
  let t : Hom B (boxes p a L) := {
    app b := {
      app q := ↾fun y => (show Box p a L b q from {
        lo := fun {r} f x => (v.app r x).val (𝟙 r) (res B f y)
        hi := fun {r} f x h => (u.app r ⟨x,h⟩).val (𝟙 r) (res B f y)
        ln := fun f g x => secRes v f g x y
        hn := fun f g x h => secRes u f g ⟨x,h⟩ y
        eq := by
          intro r f x hx
          rw [← compat r x hx]
          rfl })
      naturality := by
        intro q r f
        apply ConcreteCategory.hom_ext
        intro y
        apply Box.ext
        · funext s g x
          change (v.app s x).val _ (res B g (res B f y)) =
            (v.app s x).val _ (res B (f ≫ g) y)
          unfold res
          rw [(B.level b).obj.map_comp]
          rfl
        · funext s g x h
          change (u.app s ⟨x,h⟩).val _ (res B g (res B f y)) =
            (u.app s ⟨x,h⟩).val _ (res B (f ≫ g) y)
          unfold res
          rw [(B.level b).obj.map_comp]
          rfl }
    pt := by
      intro b q
      apply Box.ext
      · funext r f x
        exact (congrArg (fun y => (v.app r x).val (𝟙 r) y) ((B.level b).nat f)).trans (Sec.base _ _ _)
      · funext r f x h
        exact (congrArg (fun y => (u.app r ⟨x,h⟩).val (𝟙 r) y) ((B.level b).nat f)).trans (Sec.base _ _ _)
    nat := by
      intro q b d j y
      apply Box.ext
      · funext r f x
        exact (congrArg (fun w => (v.app r x).val (𝟙 r) w) (B.nat f j y)).trans (Sec.action _ _ _ _)
      · funext r f x h
        exact (congrArg (fun w => (u.app r ⟨x,h⟩).val (𝟙 r) w) (B.nat f j y)).trans (Sec.action _ _ _ _) }
  have ht : PermutationSpec.trivial (show full p a K ⟶ boxes p a L from forgetBox p a L) :=
    fun b n => boxLift hp a b L (SSet.boundary n)
  obtain ⟨g,hg⟩ := hB _ ht t
  let w : Hom B (full p a K) := g
  have e {b r} (y : El B b r) : atH (forgetBox p a L) (atH w y) = atH t y :=
    congrArg (fun k : B ⟶ boxes p a L => atH (show Hom _ _ from k) y) hg
  let l : K ⟶ SL B X a := {
    app q := ↾fun x => (show Sec B X a q from {
      val := fun {r} f _ y => (atH w y).hi (𝟙 r) (K.map f x) trivial
      base := by
        intro r f b
        exact congrArg (fun z : Box p a (⊤ : K.Subcomplex) b r => z.hi (𝟙 r) (K.map f x) trivial)
          (w.pt b r)
      nat := by
        intro r s f g b y
        rw [K.map_comp]
        exact hiNat (w.app b) g y (K.map f x) trivial
      action := by
        intro r f b d j y
        have eq : pull (𝟙 r) j = j :=
          Subtype.ext (ContinuousMap.ext fun t => congrArg j.val (Convexity.StdSimplex.map_id t))
        refine (congrArg (fun z : Box p a (⊤ : K.Subcomplex) d r => z.hi (𝟙 r) (K.map f x) trivial)
          (w.nat j y)).trans ?_
        exact congrArg (fun k => X.act (block (idA r a) k) ((atH w y).hi (𝟙 r) (K.map f x) trivial)) eq })
    naturality := by
      intro q r f
      apply ConcreteCategory.hom_ext
      intro x
      apply Sec.ext
      funext s g b y
      exact congrArg (fun z => (atH w y).hi (𝟙 s) z trivial)
        (show K.map g (K.map f x) = K.map (f ≫ g) x by rw [K.map_comp]; rfl) }
  refine ⟨⟨l,?_,?_⟩⟩
  · apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    rintro ⟨x,hx⟩
    apply Sec.ext
    funext r f b y
    refine (congrArg (fun z : Box p a L b r => z.hi (𝟙 r) (K.map f x) (L.map f hx)) (e y)).trans ?_
    have ey : res B (𝟙 r) y = y := by unfold res; rw [(B.level b).obj.map_id]; rfl
    exact (congrArg (fun z => (u.app r ⟨K.map f x,L.map f hx⟩).val (𝟙 r) z) ey).trans
      (secEval u f ⟨x,hx⟩ y)
  · apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro x
    apply Sec.ext
    funext r f b y
    refine ((atH w y).eq (𝟙 r) (K.map f x) trivial).trans ?_
    refine (congrArg (fun z : Box p a L b r => z.lo (𝟙 r) (K.map f x)) (e y)).trans ?_
    have ey : res B (𝟙 r) y = y := by unfold res; rw [(B.level b).obj.map_id]; rfl
    exact (congrArg (fun z => (v.app r (K.map f x)).val (𝟙 r) z) ey).trans (secEval v f x y)

/-- Apply the lifting test for A to the internal hom map, then use
the universal pairing to turn the lifted pairing into a spectrum map. -/
theorem cofibrantOfUniversal {C : SimSpec.{u}} (i : ProductMap A B C)
    (hi : universalPair i) (hA : cofibrant A) (hB : cofibrant B) : cofibrant C := by
  intro X Y p hp f
  let F : Hom C Y := f
  let P : Hom X Y := p
  let r : ProductMap A B Y := {
    pair := fun q a b x y => atH F (i.pair q a b x y)
    simpNat := by
      intro q s g a b x y
      exact (resH F g _).symm.trans (congrArg (fun w => atH F w) (i.simpNat g a b x y))
    left := by
      intro q a b y
      rw [i.left]
      exact F.pt _ _
    right := by
      intro q a b x
      rw [i.right]
      exact F.pt _ _
    nat := by
      intro q a b c d j k l h x y
      rw [i.nat j k l h]
      exact F.nat _ _ }
  have ht : PermutationSpec.trivial (show internal B X ⟶ internal B Y from mapSec B P) :=
    fun a n => secLift (p := P) hB hp a (SSet.boundary n)
  obtain ⟨g,hg⟩ := hA _ ht (curry r)
  let G : Hom A (internal B X) := g
  obtain ⟨l,hl,_⟩ := hi X (uncurry G)
  refine ⟨l,(hi Y r).unique ?_ (show ∀ q a b x y, atH F (i.pair q a b x y) =
    r.pair q a b x y from fun _ _ _ _ _ => rfl)⟩
  intro q a b x y
  change atH P (atH (show Hom C X from l) (i.pair q a b x y)) = _
  refine (congrArg (fun z => atH P z) (hl q a b x y)).trans ?_
  have e := congrArg (fun k : A ⟶ internal B Y =>
    (atH (show Hom _ _ from k) x).val (𝟙 q) y) hg
  have ex : res A (𝟙 q) x = x := by unfold res; rw [(A.level a).obj.map_id]; rfl
  exact e.trans (congrArg (fun z => r.pair q a b z y) ex)

theorem existsCofibrant (A B : SimSpec.{u}) (hA : cofibrant A) (hB : cofibrant B) :
    ∃ (C : SimSpec.{u}) (p : ProductMap A B C), universalPair p ∧ cofibrant C :=
  ⟨smash A B, pairing A B, universal A B, cofibrantOfUniversal _ (universal A B) hA hB⟩

end IndexGeometry.TOP05.PermutationSmash
