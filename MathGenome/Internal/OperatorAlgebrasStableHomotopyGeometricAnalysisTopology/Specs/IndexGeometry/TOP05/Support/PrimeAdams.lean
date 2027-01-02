import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Cobar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PrimeComplete
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.TowerLimit
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open CategoryTheory MonoidalCategory
universe u
namespace IndexGeometry.TOP05.PrimeAdamsSpec
open TheoriesSpec AdamsSpec AdamsCompletionSpec TowerSpec TowerSpec.Multiplication
open TowerLimitSpec CobarSpec Couples PrimeCompleteSpec
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {P : Presentation.{u}} {p : Nat.Primes} {E X : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {D : Resolution F X}

/-- The operations are stable maps between shifts of the representing
spectrum. Their action is composition. In right homology coordinates
insert the unit next to Y and then pair the first two factors with f.
Taking Y = E also gives the multiplication of operations. -/
def Cooperations (P : Presentation.{u}) (p : Nat.Primes) (E : Ho.{u})
    (R : StableRing P E) : Prop :=
  (∀ j, Finite (Gamma P E j) ∧ (∀ x : Gamma P E j, p.val • x = 0) ∧
    (j ≤ 0 → Subsingleton (AdamsSpec.counit P E R j).hom.ker)) ∧
  (letI := P.derived
   letI := P.braiding
   letI : MonObj E := R
   ∃ (_ : Preadditive Ho.{u}) (S : SphereSystem P),
     (∀ j Y, ∃ e : (S.S j ⟶ Y) ≃+ group Y j, ∀ f, e f = (homotopy j).map f (S.a j)) ∧
     (∀ (n : ℤ), ∃ c : (S.S n ⟶ S.S n ⊗ E) ≃+ ZMod p.val,
       ∃ dual : ∀ Y : Ho.{u}, (Y ⟶ S.S n ⊗ E) ≃+ ((S.S n ⟶ Y ⊗ E) →+ ZMod p.val),
         (∀ Y f x, dual Y f x = c (x ≫ RightBasisSpec.extend E f)) ∧
         ∀ Y i (f : Y ⟶ S.S i ⊗ E) (g : S.S i ⊗ E ⟶ S.S n ⊗ E) x,
           dual Y (f ≫ g) x = dual _ g (x ≫
             ((ρ_ Y).inv ≫ Y ◁ MonObj.one) ▷ E ≫ RightBasisSpec.extend E f ▷ E)) ∧
     Groupoid E ∧ RightBasisSpec.Kunneth E S.S E ∧
     ∃ (I : Type u) (d : I → ℤ) (b : ∀ i, S.S (d i) ⟶ E ⊗ E),
       RightBasisSpec.Basis E S.S d b)

abbrev C (R : StableRing P E) (X : Ho.{u}) (s : ℕ) (t : ℤ) :=
  normalized P E R X s t

/-- Evaluation against the graded dual. The duals are taken in each
internal degree separately. -/
def eval (p : Nat.Primes) (V : Type u) [AddCommGroup V] :
    V →+ ((V →+ ZMod p.val) →+ ZMod p.val) where
  toFun x := { toFun := fun f => f x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  map_zero' := by ext f; exact map_zero f
  map_add' := by intros; ext f; exact map_add f _ _

def reindex {V : Data D} (I : Identification V) (s : ℕ) (n t : ℤ) (h : t = s-n) :
    V.cpl.E s n ≃+ C R X s t := by
  subst t
  exact I.iso s n

/-- The normalized cobar model for comodule Ext. The page is presented
as the quotient of the kernel by exactly the preceding differential's image.
The transposed differential on the graded dual is the reduced bar boundary.
Evaluation identifies cochains on that bar model with the original cochains. -/
structure ExtPage (p : Nat.Primes) (V : Data D) where
  d : ∀ s t, C R X s t →+ C R X (s+1) t
  formula : ∀ s t x, (d s t x).val = differential P E R X s t x.val
  square : ∀ s t x, d (s+1) t (d s t x) = 0
  finite : ∀ s t, Finite (C R X s t)
  dual : ∀ s t, Function.Bijective (eval p (C R X s t))
  bar : ∀ s t, (C R X (s+1) t →+ ZMod p.val) →+ (C R X s t →+ ZMod p.val)
  transpose : ∀ s t f x, bar s t f x = f (d s t x)
  cls : ∀ (s : ℕ) (t : ℤ), (d s t).ker →+ (V.pages.page 1 s (s-t)).G
  identification : Identification V
  representative : ∀ s t (x : (d s t).ker),
    ∃ (a : V.cpl.E s (s-t)) (ha : Z V.cpl 1 s (s-t) a),
      reindex identification s (s-t) t (by omega) a = x.val ∧ cls s t x = (V.pages.page 1 s (s-t)).cls a ha
  surj : ∀ s t, Function.Surjective (cls s t)
  initial : ∀ t, Function.Injective (cls 0 t)
  exact : ∀ s t x, cls (s+1) t x = 0 ↔ x.val ∈ (d s t).range

/-- Bar chains in balanced coordinates are degreewise duals of
normalized words. Apply graded Hom into the coefficient field in degree t.
The same quotient presentation computes the module page. -/
abbrev BarHom (p : Nat.Primes) (A : Type u) [AddCommGroup A] :=
  (A →+ ZMod p.val) →+ ZMod p.val

variable {V : Data D}

def barD (A : ExtPage p V) (s : ℕ) (t : ℤ) :
    BarHom p (C R X s t) →+ BarHom p (C R X (s+1) t) where
  toFun f := f.comp (A.bar s t)
  map_zero' := rfl
  map_add' _ _ := rfl

def BarPage (A : ExtPage p V) : Prop :=
  (∀ s t x, barD A s t (eval p _ x) = eval p _ (A.d s t x)) ∧
  ∃ q : ∀ s t, (barD A s t).ker →+ (V.pages.page 1 s (s-t)).G,
    (∀ s t, Function.Surjective (q s t)) ∧
    (∀ t, Function.Injective (q 0 t)) ∧
    (∀ s t x, q (s+1) t x = 0 ↔ x.val ∈ (barD A s t).range) ∧
    ∀ s t (x : (A.d s t).ker) (y : (barD A s t).ker),
      y.val = eval p _ x.val → q s t y = A.cls s t x

/-- The operation ringoid has objects H[i] and composition as product.
A letter from i to t contributes internal degree t-i. -/
abbrev shiftH (E : Ho.{u}) (S : SphereSystem P) (t : ℤ) := smash P E (S.S t)

def prolong (R : StableRing P E) {Y Z : Ho.{u}} (f : Y ⟶ smash P E Z) :
    smash P E Y ⟶ smash P E Z :=
  letI := P.derived
  letI : MonObj E := R
  E ◁ f ≫ contract E Z

def cons (R : StableRing P E) {Y Z W : Ho.{u}} (g : smash P E Z ⟶ W)
    (f : Y ⟶ smash P E Z) := prolong R f ≫ g

section
variable [Preadditive Ho.{u}] (S : SphereSystem P)
abbrev Chains (E : Ho.{u}) (X : Ho.{u}) (s : ℕ) (t : ℤ) :=
  power P E X s ⟶ shiftH E S t

/-- Universal property of the graded tensor of operations with the
preceding chains, tested against the field (a cogenerator). -/
def FreeStep (R : StableRing P E) (p : Nat.Primes) (X : Ho.{u}) (s : ℕ) (t : ℤ) : Prop :=
  (∀ i (g g' : shiftH E S i ⟶ shiftH E S t) (f f' : Chains S E X s i),
    cons R (g+g') f = cons R g f + cons R g' f ∧
    cons R g (f+f') = cons R g f + cons R g f') ∧
  ∀ l : ∀ i, (shiftH E S i ⟶ shiftH E S t) →+ Chains S E X s i →+ ZMod p.val,
    ∃! a : Chains S E X (s+1) t →+ ZMod p.val, ∀ i g f, a (cons R (Z := S.S i) g f) = l i g f

/-- Normalized bar cochains vanish on strings containing an identity. -/
def Reduced (R : StableRing P E) (p : Nat.Primes) (X : Ho.{u}) :
    (s : ℕ) → (t : ℤ) → (Chains S E X s t →+ ZMod p.val) → Prop
  | 0, _, _ => True
  | n+1, t, a =>
    (∀ f : Chains S E X n t, a (cons R (𝟙 _) f) = 0) ∧
    ∀ i (g : shiftH E S i ⟶ shiftH E S t),
      ∃ b : Chains S E X n i →+ ZMod p.val, (∀ f, b f = a (cons R g f)) ∧
        Reduced R p X n i b

/-- Perfect pairings in each degree. At Y = H[i] the left side is
shifted Γ, at Y = X it is the coefficient comodule. -/
def test (R : StableRing P E) (p : Nat.Primes)
    (z : ∀ t, group (shiftH E S t) t ≃+ ZMod p.val)
    (Y : Ho.{u}) (t : ℤ) (x : group (smash P E Y) t) (f : Y ⟶ shiftH E S t) :=
  z t ((homotopy t).map (prolong R f) x)

/-- Graded cobar and bar models in dual coordinates (Goerss, Remark 2.1).
The shifted cooperation groups pair with operations. In these coordinates
the coproduct and coefficient coaction are transposes of composition.
FreeStep presents the full bar tensors, Reduced removes identities, and w
identifies their normalized dual with the cochains used by cls. -/
def WordModel (A : ExtPage p V) : Prop :=
  ∃ z : ∀ t, group (shiftH E S t) t ≃+ ZMod p.val,
  (∀ i t, Nonempty (group (smash P E (shiftH E S i)) t ≃+ Gamma P E (t-i)) ∧
    (i ≠ t → Subsingleton (group (shiftH E S i) t))) ∧
  (∀ Y t, ∃ e : (Y ⟶ shiftH E S t) ≃+ (group (smash P E Y) t →+ ZMod p.val),
    ∀ f x, e f x = test S R p z Y t x f) ∧
  (∀ s t, Finite (group (power P E X (s+1)) t) ∧ FreeStep S R p X s t) ∧
  (letI := P.derived
   letI : MonObj E := R
   ∀ Y i t (g : shiftH E S i ⟶ shiftH E S t) (f : Y ⟶ shiftH E S i)
     (x : group (smash P E Y) t),
     test S R p z _ t ((homotopy t).map (middle E Y) x) (cons R g f) =
       test S R p z Y t x (f ≫ g)) ∧
  ∃ w : ∀ s t, group (power P E X (s+1)) t ≃+ (Chains S E X s t →+ ZMod p.val),
    (∀ s t x f, w s t x f = test S R p z _ t x f) ∧
    (∀ s t (x : group (cobarObject P E X s) t),
      x ∈ C R X s t ↔ Reduced S R p X s t
        (w s t ((homotopy t).map (identify P E X s).hom x))) ∧
    -- The first face acts on the shifted field. The others multiply
    -- consecutive operations, ending with the module action.
    (∀ s t (x : C R X s t) i (g : shiftH E S i ⟶ shiftH E S t) (f : Chains S E X s i),
      let y := (homotopy t).map (identify P E X s).hom x.val
      w (s+1) t ((homotopy t).map (identify P E X (s+1)).hom (A.d s t x).val) (cons R g f) =
        z t ((homotopy t).map g ((homotopy t).map (prolong R f) y)) -
        ∑ j : Fin (s+1), (-1 : ℤ)^j.val • w s t y (face P E R X s j ≫ cons R g f)) ∧
    (∀ i t (g : shiftH E S i ⟶ shiftH E S t) (f : X ⟶ shiftH E S i),
      face P E R X 0 0 ≫ cons R g f = f ≫ g) ∧
    (∀ s i t (g : shiftH E S i ⟶ shiftH E S t) (f : Chains S E X (s+1) i),
      face P E R X (s+1) 0 ≫ cons R g f = f ≫ g ∧
      ∀ j : Fin (s+1), face P E R X (s+1) j.succ ≫ cons R g f =
        cons R g (face P E R X s j ≫ f))
end

def AlgebraicPage (A : ExtPage p V) : Prop :=
  ∃ (_ : Preadditive Ho.{u}) (S : SphereSystem P), WordModel S A

def Calculation (p : Nat.Primes) (V : Data D) (U : Symbols V) : Prop :=
  (∃ A : ExtPage p V, BarPage A) ∧
  (∃ b : ℤ, ∀ (s : ℕ) (t : ℤ), t < b+s → Subsingleton (C R X s t)) ∧
  FiniteLayers F X ∧ (∀ s j, Finite (group (V.quot.obj s) j)) ∧
  Milnor V.lim ∧ StrongConvergence V.lim ∧ Identifies p V.lim.compare ∧
  (∀ (s : ℕ) (n : ℤ), ∃ N : ℕ, ∀ r ≥ N, ∃ h : s ≤ r,
    (∀ a, Z V.cpl r s n a ↔ ∀ k, Z V.cpl k s n a) ∧
    (∀ a, B V.cpl r s n a ↔ ∃ k, B V.cpl k s n a) ∧
    Function.Bijective (U.symbol s r n h)) ∧
  ∃ (W : Moore P p X) (N : AdamsCompletionSpec.Limit W) (a : N.target ≅ V.lim.target),
    W.vanishes ∧ Identifies p N.compare ∧
    ∀ s, N.compare ≫ a.hom ≫ V.res s = V.quot.q s

def result : Prop :=
  ∀ (P : Presentation.{u}) (p : Nat.Primes) (E : Ho.{u}) (R : StableRing P E),
    ModPrime p E → StableComm P E R →
    Cooperations P p E R ∧ ∀ X : Ho.{u}, Input P X →
      ∃ (F : Fiber P R) (_ : IsIso F.loc) (D : Resolution F X)
        (V : Data D) (U : Symbols V) (J : Degrees P),
        Calculation p V U ∧ (∀ A : ExtPage p V, AlgebraicPage A) ∧ ∀ m : smash P X X ⟶ X, Nonempty (Pairing V V V J m U U U)
end IndexGeometry.TOP05.PrimeAdamsSpec
