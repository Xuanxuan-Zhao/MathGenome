import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_11
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result2_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RightBasis
import Mathlib.Data.ZMod.Basic

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ModOperationsSpec
open EMRepresentSpec TheoriesSpec Cohomology IndexGeometry.TOP05.Sequential
universe u
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

section Universal
variable (A B : Type u) [AddCommGroup A] [AddCommGroup B] (k l : ℕ)

/-- Input and output start at k and l, so l-k can be negative.
The full operation starts at k = max 0 (k-l), with earlier outputs zero. -/
abbrev Values := ∀ n : ℕ, ∀ X : BasedSpace.{u}, Nonempty (Spaces.basedCells X) →
  H X A (k+n) → H X B (l+n)

def Stable (t : Values A B k l) : Prop :=
  (∀ n X Y hx hy (f : BasedMap X Y) a,
    t n X hx (pullH f A _ a) = pullH f B _ (t n Y hy a)) ∧
  ∀ n X hx hs a b, Suspended a b →
    Suspended (t n X hx a) (t (n+1) (suspension X) hs b)

abbrev Universal := ∀ n : ℕ, H (K A (k+n)) B (l+n)

def Compatible (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB A))
    (v : Universal A B k l) : Prop :=
  ∀ n, Suspended (v n) (pullH (sigma A h (k+n)) B _ (v (n+1)))

def classification : Prop :=
  ∀ ι : Family.{u}, Represents ι → SuspensionLaw ι →
  ∀ (A B : Type u) [AddCommGroup A] [AddCommGroup B] (k l : ℕ)
    (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB A))
    (c : ∀ m, Nonempty (Spaces.basedCells (K A m))),
  let eval := fun t : Values A B k l => fun n => t n _ (c _) (ι A (k+n))
  (∀ t, Stable A B k l t → Compatible A B k l h (eval t)) ∧
    ∀ v, Compatible A B k l h v →
      ∃! t, Stable A B k l t ∧ eval t = v
end Universal

section Algebra
variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C] [SymmetricCategory C]
  (E : C) [MonObj E] {X Y T U : C}

/-- Kronecker evaluation, with the coefficient factor first in homology. -/
def evalMap (f : X ⟶ T ⊗ E) : E ⊗ X ⟶ T ⊗ E :=
  (β_ E X).hom ≫ RightBasisSpec.extend E f

def coact (X : C) : E ⊗ X ⟶ E ⊗ E ⊗ X :=
  E ◁ ((λ_ X).inv ≫ MonObj.one (X := E) ▷ X)

def composeOp (a : E ⟶ U ⊗ E) (b : X ⟶ T ⊗ E) : X ⟶ (T ⊗ U) ⊗ E :=
  b ≫ T ◁ a ≫ (α_ T U E).inv

def contract (a : E ⟶ U ⊗ E) (b : X ⟶ T ⊗ E) :
    E ⊗ E ⊗ X ⟶ (T ⊗ U) ⊗ E :=
  E ◁ evalMap E b ≫ (α_ E T E).inv ≫ (β_ E T).hom ▷ E ≫
    (α_ T E E).hom ≫ T ◁ evalMap E a ≫ (α_ T U E).inv

def cross (f : X ⟶ T ⊗ E) (g : Y ⟶ U ⊗ E) : X ⊗ Y ⟶ (T ⊗ U) ⊗ E :=
  (f ⊗ₘ g) ≫ tensorμ T E U E ≫ (T ⊗ U) ◁ MonObj.mul

def homCross (X Y : C) : (E ⊗ X) ⊗ E ⊗ Y ⟶ E ⊗ X ⊗ Y :=
  tensorμ E X E Y ≫ MonObj.mul ▷ (X ⊗ Y)

def identities : Prop :=
  (∀ (X T U : C) (a : E ⟶ U ⊗ E) (b : X ⟶ T ⊗ E),
    evalMap E (composeOp E a b) = coact E X ≫ contract E a b) ∧
  ∀ (X Y T U : C) (f : X ⟶ T ⊗ E) (g : Y ⟶ U ⊗ E),
    homCross E X Y ≫ evalMap E (cross E f g) =
      cross E (evalMap E f) (evalMap E g)
end Algebra

section
variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] (E : C) [MonObj E] (S : ℤ → C) (F : Type u) [AddCommGroup F]

/-- The additive dual over a prime field is its linear dual. The same pairing
works on every spectrum, so shifts can also be placed on the source. -/
def Duality : Prop :=
  (∀ X, RightBasisSpec.Kunneth E S X) ∧
  ∀ j, ∃ c : (S j ⟶ S j ⊗ E) ≃+ F,
    (∀ i, i ≠ j → Subsingleton (S i ⟶ S j ⊗ E)) ∧
    ∀ X, ∃ d : (X ⟶ S j ⊗ E) ≃+ ((S j ⟶ E ⊗ X) →+ F),
      ∀ f x, d f x = c (x ≫ evalMap E f)
end

open ExactSpec OrdinarySpectrumSpec
abbrev field (p : ℕ) := ULift.{u} (ZMod p)
abbrev underlying (P : Presentation.{u}) (X : SequentialSpectrum.{u}) :=
  P.comparison.functor.obj (localizeSpectrum.obj X)

def realization (P : Presentation.{u}) [Preadditive Ho.{u}] (p : ℕ)
    (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (field.{u} p)))
    (ι : Family.{u}) (S : ℤ → Ho.{u}) : Prop :=
  letI := P.derived
  let A := field.{u} p
  let R := OrthogonalSpec.restrict (EMSpec.HSp h)
  let E := underlying P R
  let D := fun X : CW.{u} => underlying P (suspensionSpectrumOf (space X))
  ∃ (s : ∀ n : ℕ, underlying P (levelShift n R) ≅ S n ⊗ E)
    (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{u})) A n ≃+ (D X ⟶ S n ⊗ E))
    (m : ∀ (n : ℕ) (j : ℤ) (r : ℕ), (n : ℤ) + j = r → ((S n ⊗ S j) ≅ S r)),
    (∀ n (X : CW.{u}) (f : BasedMap X.val (K A n)),
      e n X (ev ι f) = P.comparison.functor.map (extend X n R f) ≫ (s n).hom) ∧
    ∃ w : ∀ k l : ℕ, (E ⟶ S ((l : ℤ) - k) ⊗ E) ≃ {t : Values A A k l // Stable A A k l t},
      (∀ k l a n (X : CW.{u}) x,
          e (l+n) X ((w k l a).val n X.val X.property.2 x) =
            composeOp E a (e (k+n) X x) ≫ (m (k+n) ((l : ℤ) - k) (l+n) (by omega)).hom ▷ E) ∧
      ∀ k l r : ℕ, ∃ t : S ((l : ℤ) - k) ⊗ S ((r : ℤ) - l) ≅ S ((r : ℤ) - k),
        ∀ a b n X hx x,
          (w k r (composeOp E a b ≫ t.hom ▷ E)).val n X hx x =
            (w l r a).val n X hx ((w k l b).val n X hx x)

open OrthogonalComparison OrthogonalSpec ConvolutionSpec HomotopicalAlgebra in
def derivedProduct (P : Presentation.{u}) (p : ℕ)
    (h : IsSpectrum (LinearizeSpec.HB (field.{u} p)))
    (R : StableRing P (underlying P (restrict (EMSpec.HSp h)))) : Prop :=
  letI := P.model
  letI := P.strict
  letI := P.closedCof
  letI := P.derived
  letI := P.braiding
  letI := P.descent
  let H₀ := EMSpec.HSp h
  let F := CofibrantObject.ι ⋙ orthQ.{u}
  ∃ (z : orthQ ⋙ P.comparison.inverse ≅ restriction ⋙ localizeSpectrum)
    (Q : CofibrantObject Sp.{u}) (q : Q.obj ⟶ H₀) (_ : orthWeak q)
    (μ : H₀ ⊗ H₀ ⟶ H₀) (b : Pairing H₀ H₀ H₀),
    EMSpec.represents h h (· * ·) b ∧
    (∀ i j x y, (show Map _ _ from μ).level _ ((P.d H₀ H₀).p i j x y) = b.pair i j x y) ∧
    let e := P.comparison.counitIso.inv.app (orthQ.obj H₀) ≫
      P.comparison.functor.map (z.hom.app H₀)
    let f := orthQ.map q ≫ e
    (f ⊗ₘ f) ≫ R.mul = Functor.LaxMonoidal.μ F Q Q ≫ orthQ.map ((q ⊗ₘ q) ≫ μ) ≫ e

def result : Prop :=
  ∃ ι : Family.{u}, Normalized ι ∧ Represents ι ∧ SuspensionLaw ι ∧ Products ι ∧
  ∀ p : ℕ, Nat.Prime p →
  ∃ (P : Presentation.{u}) (_ : Preadditive Ho.{u})
    (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (field.{u} p))),
    letI := P.derived
    letI := P.braiding
    let E := underlying P (OrthogonalSpec.restrict (EMSpec.HSp h))
    ∃ (R : MonObj E) (_ : IsCommMonObj E) (S : ℤ → Ho.{u})
      (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X),
      (∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) ∧
      (∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j))) ∧
      Nonempty (S 0 ≅ 𝟙_ Ho.{u}) ∧
      derivedProduct P p h R ∧ realization P p h ι S ∧ Duality E S (field.{u} p) ∧ identities E

section Orientation
open SmashSpec ProductSpec
open scoped unitInterval
variable {X Y : BasedSpace.{u}} {A B C : Type u}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {n m : ℕ}

/-- Ordinary reduced external product through the relative pair and the smash quotient. -/
def Exterior (b : A →ₗ[ℤ] B →ₗ[ℤ] C) (x : H X A n) (y : H Y B m)
    (z : H (smash X Y) C (n+m)) : Prop :=
  ∃ (w : Chains.relativeCohomology (fat X Y) C (n+m : ℕ))
    (μ : CrossOp (thick X) (thick Y) A B C n m),
    RepresentsCross _ _ b n m μ ∧
    hPull (downProd X Y) C (n+m) w =
      μ (hPull (down X) A n x) (hPull (down Y) B m y) ∧
    hPull (forgetK X Y) C (n+m) w = hPull (collapse X Y) C (n+m) z

/-- Moving the circle past a class in degree n. -/
def RightSuspended (x : H X A n) (y : H (suspension X) A (n+1)) : Prop :=
  Suspended x ((-1 : ℤ)^n • y)

abbrev Integers := ULift.{u} ℤ

def circleComparison (ι : Family.{u}) : Prop :=
  ∃ (v : BasedMap (LinearizeSpec.S 1) (K Integers.{u} 1)),
    (∀ x, v x = symb Integers 1 x 1) ∧
    ∀ X : BasedSpace.{u}, Nonempty (Spaces.basedCells X) →
    ∃ j : BasedMap (suspension X) (smash X (LinearizeSpec.S 1)),
      (∀ t : I, ∀ x, j (suspMk X t x) = SpaceBridge.smashPoint _ _ x
        (ULift.up (OrthogonalSpec.compose (OrthogonalSpec.circle 0 t) (OrthogonalSpec.unit 0)))) ∧
      ∀ (A : Type u) [AddCommGroup A], ∃ b : A →ₗ[ℤ] Integers.{u} →ₗ[ℤ] A,
        (∀ a z, b a z = z.down • a) ∧
        ∀ n (x : H X A n) y, RightSuspended x y ↔
          ∃ z, Exterior b x (ev ι v) z ∧ pullH j A (n+1) z = y

def orient : ℕ → ℤ
  | 0 => 1
  | n+1 => (-1 : ℤ)^n * orient n

variable (A B : Type u) [AddCommGroup A] [AddCommGroup B] (k l : ℕ)
def RightStable (t : Values A B k l) : Prop :=
  (∀ n X Y hx hy (f : BasedMap X Y) a,
    t n X hx (pullH f A _ a) = pullH f B _ (t n Y hy a)) ∧
  ∀ n X hx hs a b, RightSuspended a b →
    RightSuspended (t n X hx a) (t (n+1) (suspension X) hs b)

def RightCompatible (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB A))
    (v : Universal A B k l) : Prop :=
  ∀ n, RightSuspended (v n) (pullH (sigma A h (k+n)) B _ (v (n+1)))

def turn (t : Values A B k l) : Values A B k l :=
  fun n X hx x => orient (l+n) • t n X hx (orient (k+n) • x)

def transfer : Prop :=
  (∀ (A B : Type u) [AddCommGroup A] [AddCommGroup B] (k l : ℕ) (t : Values A B k l),
    turn A B k l (turn A B k l t) = t ∧
    (RightStable A B k l (turn A B k l t) ↔ Stable A B k l t)) ∧
  (∀ (A B C : Type u) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (k l r : ℕ) (t : Values A B k l) (u : Values B C l r),
      turn A C k r (fun n X h x => u n X h (t n X h x)) =
        fun n X h x => turn B C l r u n X h (turn A B k l t n X h x)) ∧
  ∀ ι : Family.{u}, Represents ι → SuspensionLaw ι →
  ∀ (A B : Type u) [AddCommGroup A] [AddCommGroup B] (k l : ℕ)
    (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB A))
    (c : ∀ m, Nonempty (Spaces.basedCells (K A m))),
  let eval := fun t : Values A B k l => fun n => t n _ (c _) (orient (k+n) • ι A (k+n))
  (∀ t, RightStable A B k l t → RightCompatible A B k l h (eval t)) ∧
    ∀ v, RightCompatible A B k l h v →
      ∃! t, RightStable A B k l t ∧ eval t = v
end Orientation

section Cartan
variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C] [SymmetricCategory C]
  {T U V X E : C}

def shifted (m : T ⊗ U ≅ V) (x : X ⟶ U ⊗ E) : T ⊗ X ⟶ V ⊗ E :=
  T ◁ x ≫ (α_ _ _ _).inv ≫ m.hom ▷ E

abbrev Grades (S : ℤ → C) :=
  ∀ (n : ℕ) (j : ℤ) (r : ℕ), (n : ℤ) + j = r → (S n ⊗ S j ≅ S r)

def plus (S : ℤ → C) (m : Grades S) (n r : ℕ) :=
  m n ((r : ℤ) - n) r (by omega)

def sumIso (S : ℤ → C) (m : Grades S) (n r : ℕ) :=
  m n r (n+r) (by omega)

/-- The two shifts in the first variable are combined before the operation. -/
def totalIso (S : ℤ → C) (m : Grades S) (n l r : ℕ) :=
  ((tensorRight (S ((r : ℤ) - ↑(n+l : ℕ)))).mapIso (sumIso S m n l)) ≪≫
    plus S m (n+l) r

variable [Preadditive C] (E : C) [MonObj E] (S : ℤ → C) (m : Grades S) (p : ℕ)
  (ι : Family.{u})

abbrev Operations (E : C) (S : ℤ → C) (A : Type u) [AddCommGroup A] :=
  ∀ k l : ℕ, (E ⟶ S ((l : ℤ) - k) ⊗ E) ≃ {t : Values A A k l // Stable A A k l t}

def applyRight (w : Operations E S (field.{u} p)) (n r : ℕ)
    (a : E ⟶ S ((r : ℤ) - n) ⊗ E) :=
  turn _ _ n r (w n r a).val 0

/-- Given arbitrary homogeneous cooperations x and y, one additive functional
computes both sides of any ordinary external Cartan identity. On an operated
product it gives evaluation on the product in H_*H. On a product of operated
classes it gives the external product of the two evaluations. All shifts are
displayed. The factors c, fixed before choosing x and y, convert the chosen
sphere coordinates to ordinary product coordinates. -/
def Cartan (w : Operations E S (field.{u} p)) : Prop :=
  let A := field.{u} p
  let b := LinearMap.mul ℤ A
  ∃ c : ℕ → ℕ → ℤ, (∀ n l, (c n l : ZMod p) ≠ 0) ∧
    ∀ (i j : ℤ) (x : S i ⟶ E ⊗ E) (y : S j ⟶ E ⊗ E) (N : ℕ),
    ∃ (n l : ℕ) (_ : N ≤ n) (_ : N ≤ l)
      (hn : Nonempty (Spaces.basedCells (K A n))) (hl : Nonempty (Spaces.basedCells (K A l)))
      (hz : Nonempty (Spaces.basedCells (smash (K A n) (K A l))))
      (Φ : ∀ r : ℕ, H (smash (K A n) (K A l)) A r →+
        ((S n ⊗ S i) ⊗ S l ⊗ S j ⟶ S r ⊗ E)),
      let u := orient n • ι A n
      let v := orient l • ι A l
      (∃ z, Exterior b u v z) ∧
      (∀ z, Exterior b u v z → ∀ r a,
        Φ r (applyRight E S p w (n+l) r a _ hz z) =
          c n l • (tensorμ (S n) (S i) (S l) (S j) ≫
            shifted (totalIso S m n l r)
              ((x ⊗ₘ y) ≫ homCross E E E ≫ E ◁ MonObj.mul ≫ evalMap E a))) ∧
      ∀ r s a d, let f := applyRight E S p w n r a _ hn u
                 let g := applyRight E S p w l s d _ hl v
                 (∃ z, Exterior b f g z) ∧
                 ∀ z, Exterior b f g z →
                   Φ (r+s) z = c r s • (cross E
                     (shifted (plus S m n r) (x ≫ evalMap E a))
                     (shifted (plus S m l s) (y ≫ evalMap E d)) ≫ (sumIso S m r s).hom ▷ E)
end Cartan

def productRealization (P : Presentation.{u}) [Preadditive Ho.{u}] (p : ℕ)
    (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (field.{u} p)))
    (ι : Family.{u}) (S : ℤ → Ho.{u})
    (R₀ : StableRing P (underlying P (OrthogonalSpec.restrict (EMSpec.HSp h)))) : Prop :=
  letI := P.derived
  letI := P.braiding
  let A := field.{u} p
  let R := OrthogonalSpec.restrict (EMSpec.HSp h)
  let E := underlying P R
  let D := fun X : CW.{u} => underlying P (suspensionSpectrumOf (space X))
  letI : MonObj E := R₀
  ∃ (s : ∀ n : ℕ, underlying P (levelShift n R) ≅ S n ⊗ E)
    (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{u})) A n ≃+ (D X ⟶ S n ⊗ E))
    (m : ∀ (n : ℕ) (j : ℤ) (r : ℕ), (n : ℤ) + j = r → ((S n ⊗ S j) ≅ S r)),
    (∀ n (X : CW.{u}) (f : BasedMap X.val (K A n)),
      e n X (ev ι f) = P.comparison.functor.map (extend X n R f) ≫ (s n).hom) ∧
    ∃ w : ∀ k l : ℕ, (E ⟶ S ((l : ℤ) - k) ⊗ E) ≃ {t : Values A A k l // Stable A A k l t},
      (∀ k l a n (X : CW.{u}) x,
          e (l+n) X ((w k l a).val n X.val X.property.2 x) =
            composeOp E a (e (k+n) X x) ≫ (m (k+n) ((l : ℤ) - k) (l+n) (by omega)).hom ▷ E) ∧
      Cartan E S m p ι w ∧
      ∀ k l r : ℕ, ∃ t : S ((l : ℤ) - k) ⊗ S ((r : ℤ) - l) ≅ S ((r : ℤ) - k),
        ∀ a b n X hx x,
          (w k r (composeOp E a b ≫ t.hom ▷ E)).val n X hx x =
            (w l r a).val n X hx ((w k l b).val n X hx x)

def fullResult : Prop :=
  ∃ ι : Family.{u}, Normalized ι ∧ Represents ι ∧ SuspensionLaw ι ∧ Products ι ∧ circleComparison ι ∧
  ∀ p : ℕ, Nat.Prime p →
  ∃ (P : Presentation.{u}) (_ : Preadditive Ho.{u})
    (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (field.{u} p))),
    letI := P.derived
    letI := P.braiding
    let E := underlying P (OrthogonalSpec.restrict (EMSpec.HSp h))
    ∃ (R : MonObj E) (_ : IsCommMonObj E) (S : ℤ → Ho.{u})
      (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X),
      (∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) ∧
      (∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j))) ∧
      Nonempty (S 0 ≅ 𝟙_ Ho.{u}) ∧
      derivedProduct P p h R ∧ productRealization P p h ι S R ∧ Duality E S (field.{u} p) ∧ identities E
end IndexGeometry.TOP05.ModOperationsSpec
