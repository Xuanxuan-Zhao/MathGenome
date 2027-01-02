import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.TowerSpheres
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RightBasis

noncomputable section
open CategoryTheory MonoidalCategory
universe u
namespace IndexGeometry.TOP05.CobarSpec
open TheoriesSpec AdamsSpec TowerSpec RightBasisSpec
set_option maxHeartbeats 1800000

section
variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C] (E : C) [MonObj E]
def front (Y : C) : Y ⟶ E ⊗ Y := (λ_ Y).inv ≫ MonObj.one ▷ Y
def middle (Y : C) := E ◁ front E Y
def contract (Y : C) : E ⊗ E ⊗ Y ⟶ E ⊗ Y :=
  (α_ E E Y).inv ≫ (MonObj.mul (X := E)) ▷ Y

/-- Comodule equations before applying the graded functor. For Y = E
these include both counit equations (with the right one below) and
coassociativity. The action on E ∧ Y multiplies the first two factors. -/
structure Coaction (Y : C) : Prop where
  counital : middle E Y ≫ contract E Y = 𝟙 _
  associative : middle E Y ≫ middle E (E ⊗ Y) = middle E Y ≫ E ◁ middle E Y
  linear : contract E Y ≫ middle E Y = E ◁ middle E Y ≫ contract E (E ⊗ Y)

variable [SymmetricCategory C]
/-- Equations on representing spectra, so they hold on all sphere
coordinates. In the inverse laws fold the two outer factors onto
the middle one after reversing one edge. -/
structure Groupoid : Prop where
  leftRing : IsMonHom (RightBasisSpec.etaL E)
  rightRing : IsMonHom (RightBasisSpec.etaR E)
  identityRing : IsMonHom (MonObj.mul (X := E))
  compositionRing : IsMonHom (middle E E)
  inverseRing : IsMonHom (β_ E E).hom
  leftId : RightBasisSpec.etaL E ≫ MonObj.mul = 𝟙 _
  rightId : RightBasisSpec.etaR E ≫ MonObj.mul = 𝟙 _
  source : RightBasisSpec.etaL E ≫ middle E E =
    RightBasisSpec.etaL E ≫ E ◁ RightBasisSpec.etaL E
  target : RightBasisSpec.etaR E ≫ middle E E =
    RightBasisSpec.etaR E ≫ front E (E ⊗ E)
  rightCounit : middle E E ≫ E ◁ MonObj.mul = 𝟙 _
  comodule : ∀ Y, Coaction E Y
  swap : RightBasisSpec.etaL E ≫ (β_ E E).hom = RightBasisSpec.etaR E
  involutive : (β_ E E).hom ≫ (β_ E E).hom = 𝟙 _
  inverseLeft : middle E E ≫ (α_ E E E).inv ≫
    ((β_ E E).hom ▷ E) ≫ (α_ E E E).hom ≫ E ◁ MonObj.mul =
    MonObj.mul ≫ RightBasisSpec.etaR E
  inverseRight : middle E E ≫ E ◁ (β_ E E).hom ≫ contract E E =
    MonObj.mul ≫ RightBasisSpec.etaL E
end

/-- Use shifted coefficients as in RightBasis. Composition of sphere
coordinates uses the ordered smash via split and the indicated multiplication.
A right basis alone suffices. -/
def algebra : Prop :=
  ∀ P : Presentation.{u}, letI := P.derived
    letI := P.braiding
    ∃ (_ : Preadditive Ho.{u}) (S : SphereSystem P)
      (e : ∀ j X, (S.S j ⟶ X) ≃+ group X j),
      (∀ j X f, e j X f = (homotopy j).map f (S.a j)) ∧
      (∀ Y : Ho.{u}, (tensorRight Y).Additive) ∧
      (∀ Y : Ho.{u}, (tensorLeft Y).Additive) ∧
      (∀ i j, (S.split i j (i+j) rfl).hom ≫ (β_ (S.S i) (S.S j)).hom =
        Products.sign (i*j) (S.split j i (i+j) (by omega)).hom) ∧
      ∀ E : Ho.{u}, ∀ [MonObj E] [IsCommMonObj E],
        Groupoid E ∧ Comparison E S.S E

variable (P : Presentation.{u}) (E : Ho.{u}) (R : StableRing P E)
def power (X : Ho.{u}) : ℕ → Ho.{u}
  | 0 => X
  | s+1 => smash P E (power X s)

def face (X : Ho.{u}) : (n : ℕ) → Fin (n+1) →
    (power P E X n ⟶ power P E X (n+1))
  | n, ⟨0,_⟩ => insert P R _
  | n+1, ⟨i+1,h⟩ => by
    letI := P.derived
    exact E ◁ face X n ⟨i, Nat.lt_of_succ_lt_succ h⟩

def identify (X : Ho.{u}) (s : ℕ) : cobarObject P E X s ≅ power P E X (s+1) :=
  eqToIso (by induction s with
    | zero => rfl
    | succ s ih => rw [cobarObject, power, ih])

def differential (X : Ho.{u}) (s : ℕ) (t : ℤ) :=
  ∑ i : Fin (s+2), (-1 : ℤ) ^ i.val •
    ((homotopy t).map ((identify P E X s).hom ≫ face P E R X (s+1) i ≫
      (identify P E X (s+1)).inv)).hom

variable {P E R} {F : Fiber P R} {X : Ho.{u}} {D : Resolution F X}
open Multiplication
structure Identification (V : Data D) where
  iso : ∀ (p : ℕ) (n : ℤ), V.cpl.E p n ≃+ normalized P E R X p (p-n)
  initial : ∀ (n : ℤ) x, (iso 0 n x).val =
    (homotopy (0-n)).map (𝟙 (layer F X 0)) (by rw [zero_sub]; exact x)
  chain : ∀ (p : ℕ) (n : ℤ) x,
    (homotopy (p-n)).map (𝟙 (cobarObject P E X (p+1)))
      (by rw [show (p:ℤ)-n = ((p+1:ℕ):ℤ)-(n+1) by omega]
          exact (iso (p+1) (n+1) (Couples.j V.cpl (p+1:ℕ) (n+1)
            (Couples.k V.cpl p n x))).val) =
      differential P E R X p (p-n) (iso p n x).val

def resolution : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X : Ho.{u}} (D : Resolution F X),
    ∃ V : Data D, Nonempty (Identification V)

def degreeZero : Prop :=
  ∀ (P : Presentation.{u}) (E : Ho.{u}) (R : StableRing P E) (t : ℤ) (x : A E t),
    letI := P.derived
    differential P E R (sphere P) 0 t ((homotopy t).map (ρ_ E).inv x) =
      (homotopy t).map (E ◁ (ρ_ E).inv)
        (AdamsSpec.etaR P E R t x - AdamsSpec.etaL P E R t x)

def attach (F : Fiber P R) : (p : ℕ) → power P E E p ⟶ cobarObject P E F.U p
  | 0 => by
    letI := P.derived
    exact (ρ_ E).inv ≫ E ◁ F.loc
  | p+1 => by
    letI := P.derived
    exact E ◁ attach F p

/-- Join the last vertex of the first string to the first of the second. -/
def concatenate (P : Presentation.{u}) (E : Ho.{u}) (R : StableRing P E) :
    (p q : ℕ) → smash P (power P E E p) (power P E E q) ⟶ power P E E (p+q)
  | 0, 0 => by
    letI := P.derived
    letI : MonObj E := R
    exact MonObj.mul (X := E)
  | 0, q+1 => by
    letI := P.derived
    letI : MonObj E := R
    rw [zero_add]
    exact contract E (power P E E q)
  | p+1, q => by
    letI := P.derived
    rw [Nat.succ_add]
    exact (α_ E (power P E E p) (power P E E q)).hom ≫ E ◁ concatenate P E R p q

def sphereProduct : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}, StableComm P E R →
    ∀ F : Fiber P R, letI := P.derived
      letI := F.idempotent
      (∀ p, IsIso (attach F p)) ∧
      ∃ (D : Resolution F F.U) (V : Data D) (I : Identification V)
        (J : Degrees P) (U : Symbols V)
        (B : Pairing V V V J (inv (right P F.loc F.U) ≫ (λ_ F.U).hom) U U U),
        ∀ (p q : ℕ) (n l : ℤ) x y
          (f : J.S (p-n) ⟶ power P E E p) (g : J.S (q-l) ⟶ power P E E q),
          (I.iso p n x).val = (homotopy _).map (f ≫ attach F p) (J.a _) →
          (I.iso q l y).val = (homotopy _).map (g ≫ attach F q) (J.a _) →
          (I.iso (p+q) (n+l) (B.raw p q n l (p+q:ℕ) (n+l) (by omega) rfl x y)).val =
            Products.sign ((p-n)*q) ((homotopy _).map
              ((J.split (p-n) (q-l) ((p+q:ℕ)-(n+l):ℤ) (by omega)).hom ≫
               (f ⊗ₘ g) ≫ concatenate P E R p q ≫ attach F (p+q)) (J.a _))
end IndexGeometry.TOP05.CobarSpec
