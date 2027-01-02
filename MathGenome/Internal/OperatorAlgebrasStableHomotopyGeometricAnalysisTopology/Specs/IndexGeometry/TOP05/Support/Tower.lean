import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Adams
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ExactCouple
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Triangles

noncomputable section
open CategoryTheory JointGeometry.StableExact.Specs JointGeometry.Spectra.Specs AdvancedHomologicalAlgebra
namespace IndexGeometry.TOP05.TowerSpec
open TheoriesSpec AdamsSpec Sequential Couples
universe u
set_option maxHeartbeats 1000000

variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {X : Ho.{u}} (D : Resolution F X)

abbrev HS := JointGeometry.StableExcision.Specs.Expected.stableSuspensionComparison.{u}
abbrev seq (P : Presentation.{u}) := localizeSpectrum ⋙ P.comparison.functor

structure Cone {A B C : Ho.{u}} (P : Presentation.{u}) (f : A ⟶ B) (g : B ⟶ C) where
  U : SequentialSpectrum.{u}
  V : SequentialSpectrum.{u}
  w : U ⟶ V
  a : A ≅ (seq P).obj U
  b : B ≅ (seq P).obj V
  c : C ≅ (seq P).obj (convenientMappingCofiber w)
  left : f ≫ b.hom = a.hom ≫ (seq P).map w
  right : g ≫ c.hom = b.hom ≫ (seq P).map (convenientCofiberInclusion w)

structure Models where
  hs : HS.{u}
  e : ∀ j, seq P ⋙ homotopy j ≅ stableGroupFunctor j
  cone : ∀ s, Cone P (step F X s (D.localStage s)) (insert P R (stage F X s))

def delta {A B C : Ho.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (W : Cone P f g) (hs : HS.{u}) (e : ∀ j, seq P ⋙ homotopy j ≅ stableGroupFunctor j)
    (l j : ℤ) (h : l = j+1) : group C l ⟶ group A j := by
  subst l
  exact ((homotopy (j+1)).mapIso W.c ≪≫ (e _).app _).hom ≫
    (stablePiMap (convenientBoundary W.w).hom (j+1) ≫ (hs.choose W.U.obj j).inv) ≫
    ((homotopy j).mapIso W.a ≪≫ (e _).app _).inv

variable {D} (M : Models D)
def base (F : Fiber P R) (X : Ho.{u}) (p n : ℤ) := group (stage F X p.toNat) (-n)
def term (F : Fiber P R) (X : Ho.{u}) (p n : ℤ) : Ab.{u} :=
  match p with
  | .ofNat s => group (layer F X s) (-n)
  | .negSucc _ => AddCommGrpCat.of (ULift.{u} (Fin 1))

variable (D) in
def lower (p n : ℤ) : base F X (p+1) n ⟶ base F X p n := by
  cases p with
  | ofNat s => exact (homotopy (-n)).map (step F X s (D.localStage s))
  | negSucc s => exact eqToHom (by unfold base; rw [show (Int.negSucc s + 1).toNat = (Int.negSucc s).toNat by omega])

def project (F : Fiber P R) (X : Ho.{u}) (p n : ℤ) : base F X p n ⟶ term F X p n := by
  cases p with
  | ofNat s => exact (homotopy (-n)).map (insert P R (stage F X s))
  | negSucc _ => exact 0

def connect (p n : ℤ) : term F X p n ⟶ base F X (p+1) (n+1) := by
  cases p with
  | ofNat s => exact delta (M.cone s) M.hs M.e (-n) (-(n+1)) (by omega)
  | negSucc _ => exact 0

structure Laws : Prop where
  ij : ∀ p n, ExactPair (lower D p n) (project F X p n)
  jk : ∀ p n, ExactPair (project F X p n) (connect M p n)
  ki : ∀ p n, ExactPair (connect M p n) (lower D p (n+1))

def shifted (F : Fiber P R) (X : Ho.{u}) (p q n : ℤ) (h : q = p) :
    base F X p n ⟶ term F X q n := h.symm ▸ project F X p n

def couple (h : Laws M) : Couple.{u} :=
  have hi : ∀ p q n (e : q = p), ExactPair (lower D p n) (shifted F X p q n e) := by
    intro p q n e
    subst q
    exact h.ij p n
  have hj : ∀ p q n (e : q = p), ExactPair (shifted F X p q n e) (connect M q n) := by
    intro p q n e
    subst q
    exact h.jk p n
  ExactCouple.ofComponents (base F X) (term F X) (lower D)
    (fun p n => shifted F X p (p+0) n (add_zero p))
    (connect M) (fun p n => hi p _ n _) (fun p n => hj p _ n _) h.ki

def construction : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X : Ho.{u}} (D : Resolution F X),
    ∃ (M : Models D) (h : Laws M), Nonempty (Sequence (couple M h))

/-- Page index a means r=a+1. Total cohomological degree is s-t. -/
def grading : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X : Ho.{u}} {D : Resolution F X}
    (M : Models D) (h : Laws M) (S : Sequence (couple M h)) (s : ℕ) (t : ℤ),
    Nonempty (E₁ F X s t ≃+ (S.page 0 s (s-t)).G) ∧
    ∀ a : ℕ, let b := destination (a+1) s t
      (b.1 : ℤ) - b.2 = (s : ℤ) - t + 1 ∧
      ∃ e : (b.1 : ℤ) = (s : ℤ)+1+a, ∀ x hx z hz,
        Arrow (couple M h) a s b.1 (s-t) x z →
        S.d a s b.1 (s-t) e ((S.page a s (s-t)).cls x hx) =
          (S.page a b.1 (s-t+1)).cls z hz
def cones : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X : Ho.{u}} (D : Resolution F X),
    ∃ (Y : ℕ → Ho.{u}) (q : ∀ s, X ⟶ Y s), ∀ s, Triangle P (toInput D s) (q s)

def geometry : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    (F : Fiber P R) (X : Ho.{u}), IsIso (right P F.loc X) →
    ∃ (D : Resolution F X) (T : Quotients D), Nonempty (Completion T)

open MonoidalCategory in
def stageProduct : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X Y Z : Ho.{u}} (D : Resolution F X)
    (G : Resolution F Y) (H : Resolution F Z),
    letI := P.derived
    ∀ (m : X ⊗ Y ⟶ Z) (s t : ℕ),
      ∃ w : stage F X s ⊗ stage F Y t ⟶ stage F Z (s+t),
        w ≫ toInput H (s+t) = (toInput D s ⊗ₘ toInput G t) ≫ m

def comparison : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X : Ho.{u}} {D : Resolution F X}
    (T : Quotients D) [add : Preadditive Ho.{u}]
    (B : Ho.{u}) (pr : ∀ s, B ⟶ T.obj s),
    (∀ (Y : Ho.{u}) (f : ∀ s, Y ⟶ T.obj s), ∃! g : Y ⟶ B, ∀ s, g ≫ pr s = f s) →
    ∃ diff : B ⟶ B, (∀ s, diff ≫ pr s = pr s - pr (s+1) ≫ T.down s) ∧
      ∀ (A : Ho.{u}) (i : A ⟶ B), Triangle P i diff →
        ∃ x : X ⟶ A, ∀ s, x ≫ i ≫ pr s = T.q s


def fibers : Prop :=
  ∀ {B C : Ho.{u}} (P : Presentation.{u}) (g : B ⟶ C),
    ∃ (A : Ho.{u}) (f : A ⟶ B), Triangle P f g

def completion : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X : Ho.{u}} {D : Resolution F X}
    (T : Quotients D), Nonempty (Completion T)
def quotients : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X : Ho.{u}} (D : Resolution F X), Nonempty (Quotients D)

def unitResolution : Prop :=
  ∀ (P : Presentation.{u}) {E : Ho.{u}} (R : StableRing P E) (X : Ho.{u}),
    ∃ F : Fiber P R, IsIso F.loc ∧
      ∃ (D : Resolution F X) (T : Quotients D), Nonempty (Completion T) ∧
        ∃ (M : Models D) (h : Laws M), Nonempty (Sequence (couple M h))


def Universal (S : Ho.{u}) (j : ℤ) (a : group S j) : Prop :=
  ∀ X : Ho.{u}, Function.Bijective (fun f : S ⟶ X => (homotopy j).map f a)

def sphereTests : Prop :=
  ∀ (P : Presentation.{u}) (j : ℤ),
    ∃ (S : SequentialSpectrum.{u}) (_ : S.obj = sphereSpectrum)
      (a : group ((seq P).obj (convenientShift j S)) j),
      Universal _ j a

/- On classes from the input, the product represented by smashing two sphere maps
respects the kernel filtration. This holds for any test class on the smashed spheres,
in particular for a generator in the sum of the two degrees. -/
open MonoidalCategory in
def filtered : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X Y Z : Ho.{u}} {D : Resolution F X}
    {G : Resolution F Y} {H : Resolution F Z}
    {U : Quotients D} {V : Quotients G} {W : Quotients H}
    (L : Completion U) (N : Completion V) (O : Completion W),
    letI := P.derived
    ∀ {A B : Ho.{u}} (m : X ⊗ Y ⟶ Z) (s t : ℕ) (i j : ℤ)
      (a : group A i) (b : group B j), Universal A i a → Universal B j b →
      ∀ (f : A ⟶ X) (g : B ⟶ Y),
      (homotopy i).map (f ≫ L.compare) a ∈ filtration L i s →
      (homotopy j).map (g ≫ N.compare) b ∈ filtration N j t →
      ∀ w : group (A ⊗ B) (i+j),
        (homotopy (i+j)).map ((f ⊗ₘ g) ≫ m ≫ O.compare) w ∈ filtration O (i+j) (s+t)

open MonoidalCategory in
def multiplyLayers {P : Presentation.{u}} {E : Ho.{u}} (R : StableRing P E)
    {A B C : Ho.{u}} (w : smash P A B ⟶ C) :
    smash P (smash P E A) (smash P E B) ⟶ smash P E C :=
  letI := P.derived
  letI := P.braiding
  letI : MonObj E := R
  tensorμ E A E B ≫ (MonObj.mul ⊗ₘ w)

open MonoidalCategory in
def leadingPairing : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X Y Z : Ho.{u}} (D : Resolution F X)
    (G : Resolution F Y) (H : Resolution F Z),
    letI := P.derived
    ∀ (m : X ⊗ Y ⟶ Z) (s t : ℕ),
      ∃ w : stage F X s ⊗ stage F Y t ⟶ stage F Z (s+t),
        w ≫ toInput H (s+t) = (toInput D s ⊗ₘ toInput G t) ≫ m ∧
        (insert P R (stage F X s) ⊗ₘ insert P R (stage F Y t)) ≫
          multiplyLayers R (A := stage F X s) (B := stage F Y t) w =
          w ≫ insert P R (stage F Z (s+t))

namespace Products
variable {C D T : Couple.{u}}
abbrev Layers (C D T : Couple.{u}) :=
  ∀ (p q n m a b : ℤ), a = p+q → b = n+m → (C.E p n →+ D.E q m →+ T.E a b)

def sign (n : ℤ) {G : Type u} [AddCommGroup G] (x : G) := if Even n then x else -x

/-- A compatibility condition on representatives. Only one choice of the
three lifts through the towers is required for each pair of cycles. -/
def Lifts (M : Layers C D T) : Prop :=
  ∀ (t : ℕ) (p q n m a b i₁ i₂ c : ℤ) (ha : a = p+q) (hb : b = n+m)
    (_ : i₁ = p+1+t) (_ : i₂ = q+1+t) (_ : c = a+1+t)
    (x : C.E p n) (y : D.E q m), Z C t p n x → Z D t q m y →
    ∃ (w : C.D i₁ (n+1)) (v : D.D i₂ (m+1)) (z : T.D c (b+1)),
      Down C (n+1) (p+1) i₁ w (k C p n x) ∧
      Down D (m+1) (q+1) i₂ v (k D q m y) ∧
      Down T (b+1) (a+1) c z (k T a b (M p q n m a b ha hb x y)) ∧
      j T c (b+1) z =
        M i₁ q (n+1) m c (b+1) (by omega) (by omega) (j C i₁ (n+1) w) y +
        sign n (M p i₂ n (m+1) c (b+1) (by omega) (by omega) x (j D i₂ (m+1) v))

variable (S : Sequence C) (U : Sequence D) (V : Sequence T)
structure Product (M : Layers C D T) (t : ℕ) where
  mul : ∀ (p q n m a b : ℤ), a = p+q → b = n+m →
    ((S.page t p n).G →+ (U.page t q m).G →+ (V.page t a b).G)
  reps : ∀ p q n m a b ha hb x y hx hy, ∃ h,
    mul p q n m a b ha hb ((S.page t p n).cls x hx) ((U.page t q m).cls y hy) =
      (V.page t a b).cls (M p q n m a b ha hb x y) h

variable {S U V} {M : Layers C D T} {t : ℕ}
def Leibniz (P : Product S U V M t) : Prop :=
  ∀ (p q n m a b i₁ i₂ c : ℤ) (ha : a = p+q) (hb : b = n+m)
    (hi : i₁ = p+1+t) (hj : i₂ = q+1+t) (hc : c = a+1+t)
    (x : (S.page t p n).G) (y : (U.page t q m).G),
    V.d t a c b hc (P.mul p q n m a b ha hb x y) =
      P.mul i₁ q (n+1) m c (b+1) (by omega) (by omega) (S.d t p i₁ n hi x) y +
      sign n (P.mul p i₂ n (m+1) c (b+1) (by omega) (by omega) x (U.d t q i₂ m hj y))
end Products

def productDescent : Prop :=
  ∀ {C D T : Couple.{u}} (S : Sequence C) (U : Sequence D) (V : Sequence T)
    (M : Products.Layers C D T), Products.Lifts M →
    ∀ t, ∃ P : Products.Product S U V M t, Products.Leibniz P

/-- Symbols of filtered input classes on each sufficiently late page.
The image need not exhaust the page without a convergence hypothesis. -/
def symbols : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X : Ho.{u}} {D : Resolution F X} {M : Models D}
    (h : Laws M) (S : Sequence (couple M h)) (s t : ℕ) (n : ℤ), s ≤ t →
    ∃ σ : ((homotopy (-n)).map (toInput D s)).hom.range →+ (S.page t s n).G,
      (∀ x, σ x = 0 ↔ x.val ∈ ((homotopy (-n)).map (toInput D (s+1))).hom.range) ∧
      ∀ (y : group (stage F X s) (-n)), ∃ hy,
        σ ⟨_,y,rfl⟩ = (S.page t s n).cls (j (couple M h) s n y) hy


/- On classes coming from stages, the layer multiplication represents the
filtered input product. Beyond the incoming boundary range its class agrees with another symbol
exactly when the difference has one higher filtration. -/
open MonoidalCategory in
def productSymbols : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X Y W : Ho.{u}} (D : Resolution F X)
    (G : Resolution F Y) (H : Resolution F W) {M : Models H}
    (h : Laws M) (V : Sequence (couple M h)),
    letI := P.derived
    ∀ (m : X ⊗ Y ⟶ W) (s t : ℕ),
      ∃ w : stage F X s ⊗ stage F Y t ⟶ stage F W (s+t),
        w ≫ toInput H (s+t) = (toInput D s ⊗ₘ toInput G t) ≫ m ∧
        ∀ {A B : Ho.{u}} (x : A ⟶ stage F X s) (y : B ⟶ stage F Y t)
          (n : ℤ) (a : group (A ⊗ B) (-n)) (r : ℕ),
          let z := (homotopy (-n)).map (((x ≫ insert P R (stage F X s)) ⊗ₘ
            (y ≫ insert P R (stage F Y t))) ≫
            multiplyLayers R (A := stage F X s) (B := stage F Y t) w) a
          let u := (homotopy (-n)).map (((x ≫ toInput D s) ⊗ₘ (y ≫ toInput G t)) ≫ m) a
          ∃ hz, s+t ≤ r → ∀ b : group (stage F W (s+t)) (-n), ∃ hb,
            ((V.page r (s+t : ℕ) n).cls z hz =
              (V.page r (s+t : ℕ) n).cls (j (couple M h) (s+t : ℕ) n b) hb ↔
            u - (homotopy (-n)).map (toInput H (s+t)) b ∈
              ((homotopy (-n)).map (toInput H (s+t+1))).hom.range)


/- Evaluation of a smash of sphere representatives, bilinear for every
test class, in particular for a generator in the sum degree. -/
open MonoidalCategory in
def smashPairings : Prop :=
  ∀ (P : Presentation.{u}), letI := P.derived
    ∀ {A B X Y W : Ho.{u}} {i j k : ℤ} {a : group A i} {b : group B j},
      Universal A i a → Universal B j b →
      ∀ (m : X ⊗ Y ⟶ W) (z : group (A ⊗ B) k),
        ∃ μ : group X i →+ group Y j →+ group W k, ∀ (f : A ⟶ X) (g : B ⟶ Y),
          μ ((homotopy i).map f a) ((homotopy j).map g b) =
            (homotopy k).map ((f ⊗ₘ g) ≫ m) z

namespace Graded
variable {X Y W : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup W]
abbrev Piece (A A' : AddSubgroup X) := A ⧸ A'.comap A.subtype
def symbol (A A' : AddSubgroup X) : A →+ Piece A A' := QuotientAddGroup.mk' _

variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {Z : Ho.{u}}
def image (D : Resolution F Z) (i : ℤ) (s : ℕ) : AddSubgroup (group Z i) :=
  ((homotopy i).map (toInput D s)).hom.range
abbrev gr (D : Resolution F Z) (i : ℤ) (s : ℕ) :=
  Piece (image D i s) (image D i (s+1))
abbrev cls (D : Resolution F Z) (i : ℤ) (s : ℕ) :=
  symbol (image D i s) (image D i (s+1))
end Graded

open Graded MonoidalCategory in
def gradedPairings : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X Y W : Ho.{u}} (D : Resolution F X)
    (G : Resolution F Y) (H : Resolution F W),
    letI := P.derived
    ∀ {A B : Ho.{u}} {i j k : ℤ} {a : group A i} {b : group B j},
      Universal A i a → Universal B j b →
      ∀ (m : X ⊗ Y ⟶ W) (z : group (A ⊗ B) k),
        ∃ μ : group X i →+ group Y j →+ group W k,
          (∀ (f : A ⟶ X) (g : B ⟶ Y),
            μ ((homotopy i).map f a) ((homotopy j).map g b) =
              (homotopy k).map ((f ⊗ₘ g) ≫ m) z) ∧
          ∀ s t, ∃ ν : gr D i s →+ gr G j t →+ gr H k (s+t),
            ∀ (x : image D i s) (y : image G j t), ∃ h : μ x y ∈ image H k (s+t),
              ν (cls D i s x) (cls G j t y) = cls H k (s+t) ⟨_,h⟩

/-! Multiplication on a single system of resolutions. The same model,
quotients and pages are used at every occurrence of a given resolution. -/
namespace Multiplication
open Graded Products MonoidalCategory
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {X Y W : Ho.{u}} {D : Resolution F X}
  {G : Resolution F Y} {H : Resolution F W}

/-- Universal classes, with the coherent splittings used for smash products. -/
structure Degrees (P : Presentation.{u}) where
  S : ℤ → Ho.{u}
  a : ∀ i, group (S i) i
  universal : ∀ i, Universal (S i) i (a i)
  zero : S 0 ≅ sphere P
  split : ∀ i j k : ℤ, k = i+j → (S k ≅ smash P (S i) (S j))
  left : letI := P.derived; ∀ i, (split 0 i i (by omega)).hom ≫ zero.hom ▷ S i = (λ_ (S i)).inv
  right : letI := P.derived; ∀ i, (split i 0 i (by omega)).hom ≫ S i ◁ zero.hom = (ρ_ (S i)).inv
  assoc : letI := P.derived; ∀ i j k,
    (split (i+j) k (i+j+k) rfl).hom ≫ (split i j (i+j) rfl).hom ▷ S k ≫
      (α_ (S i) (S j) (S k)).hom =
    (split i (j+k) (i+j+k) (by omega)).hom ≫ S i ◁ (split j k (j+k) rfl).hom

def Degrees.test (J : Degrees P) (n l : ℤ) :
    group (smash P (J.S (-n)) (J.S (-l))) (-(n+l)) :=
  (homotopy _).map (J.split (-n) (-l) (-(n+l)) (by omega)).hom (J.a _)

structure Data (D : Resolution F X) where
  model : Models D
  laws : Laws model
  pages : Sequence (couple model laws)
  quot : Quotients D
  lim : Completion quot

variable (A : Data D) (B' : Data G) (C : Data H)
abbrev Data.cpl := couple A.model A.laws
abbrev Data.res (s : ℕ) := A.lim.into ≫ A.lim.pr s
abbrev Data.piece (s : ℕ) (n : ℤ) := Piece (filtration A.lim (-n) s) (filtration A.lim (-n) (s+1))
abbrev Data.cls (s : ℕ) (n : ℤ) := symbol (filtration A.lim (-n) s) (filtration A.lim (-n) (s+1))

def Detects (p : ℕ) (n : ℤ) (x : group A.lim.target (-n)) (a : A.cpl.E p n) : Prop :=
  (homotopy (-n)).map (A.quot.incl p) a = (homotopy (-n)).map (A.res (p+1)) x

/-- The cycle and boundary description identifies the limiting subquotient
inside each page past the last possible incoming differential. -/
structure Symbols where
  cycles : ∀ (p t : ℕ) (n : ℤ) (a : A.cpl.E p n),
    Z A.cpl t p n a ↔ ∃ w, (homotopy (-n)).map (AdamsSpec.descend A.quot (p+1) t) w =
      (homotopy (-n)).map (A.quot.incl p) a
  boundaries : ∀ (p t : ℕ) (n : ℤ), p ≤ t → ∀ a : A.cpl.E p n,
    B A.cpl t p n a ↔ (homotopy (-n)).map (A.quot.incl p) a = 0
  symbol : ∀ (p t : ℕ) (n : ℤ), p ≤ t → (A.piece p n →+ (A.pages.page t p n).G)
  inj : ∀ p t n h, Function.Injective (symbol p t n h)
  representatives : ∀ (p : ℕ) (n : ℤ) (x : filtration A.lim (-n) p),
    ∃ a, Detects A p n x a ∧ ∀ t, Z A.cpl t p n a
  formula : ∀ p t n h (x : filtration A.lim (-n) p) a, Detects A p n x a →
    ∃ ha, symbol p t n h (A.cls p n x) = (A.pages.page t p n).cls a ha
  onto : StrongConvergence A.lim → ∀ (p t : ℕ) (n : ℤ) (h : p ≤ t)
    (a : A.cpl.E p n) (ha : ∀ r, Z A.cpl r p n a),
    ∃ x, symbol p t n h x = (A.pages.page t p n).cls a (ha t)

variable (J : Degrees P) (m : smash P X Y ⟶ W)
  (U : Symbols A) (V : Symbols B') (Z' : Symbols C)

/-- Pair the resolutions, quotient towers, homotopy limits, exact-couple
pages and associated graded groups with the same sphere convention. -/
structure Pairing where
  w : ∀ p q, smash P (stage F X p) (stage F Y q) ⟶ stage F W (p+q)
  layerMap : ∀ p q, smash P (layer F X p) (layer F Y q) ⟶ layer F W (p+q)
  over : letI := P.derived; ∀ p q, w p q ≫ toInput H (p+q) =
    (toInput D p ⊗ₘ toInput G q) ≫ m
  left : letI := P.derived; ∀ p q, step F X p (D.localStage p) ▷ stage F Y q ≫ w p q =
    w (p+1) q ≫ eqToHom (by rw [Nat.succ_add]) ≫ step F W (p+q) (H.localStage _)
  right : letI := P.derived; ∀ p q, stage F X p ◁ step F Y q (G.localStage q) ≫ w p q =
    w p (q+1) ≫ step F W (p+q) (H.localStage _)
  square : letI := P.derived; ∀ p q,
    (insert P R (stage F X p) ⊗ₘ insert P R (stage F Y q)) ≫ layerMap p q =
      w p q ≫ insert P R (stage F W (p+q))
  first : layerMap 0 0 = multiplyLayers R (A := X) (B := Y) (C := W) m
  raw : Layers A.cpl B'.cpl C.cpl
  onLayers : letI := P.derived
             ∀ (p q : ℕ) (n l : ℤ) (f : J.S (-n) ⟶ layer F X p) (g : J.S (-l) ⟶ layer F Y q),
               raw p q n l (p+q : ℕ) (n+l) (by omega) rfl
                 ((homotopy _).map f (J.a _)) ((homotopy _).map g (J.a _)) =
               (homotopy _).map ((f ⊗ₘ g) ≫ layerMap p q) (J.test n l)
  pages : ∀ r, Product A.pages B'.pages C.pages raw r
  derivation : ∀ r, Leibniz (pages r)
  quotient : ∀ p, smash P (A.quot.obj p) (B'.quot.obj p) ⟶ C.quot.obj p
  under : letI := P.derived; ∀ p,
    (A.quot.q p ⊗ₘ B'.quot.q p) ≫ quotient p = m ≫ C.quot.q p
  transition : letI := P.derived; ∀ p,
    quotient (p+1) ≫ C.quot.down p = (A.quot.down p ⊗ₘ B'.quot.down p) ≫ quotient p
  completed : smash P A.lim.target B'.lim.target ⟶ C.lim.target
  restrict : letI := P.derived; ∀ p,
    completed ≫ C.res p = (A.res p ⊗ₘ B'.res p) ≫ quotient p
  mul : ∀ n l : ℤ, group A.lim.target (-n) →+ group B'.lim.target (-l) →+
    group C.lim.target (-(n+l))
  eval : letI := P.derived
         ∀ n l (f : J.S (-n) ⟶ A.lim.target) (g : J.S (-l) ⟶ B'.lim.target),
           mul n l ((homotopy _).map f (J.a _)) ((homotopy _).map g (J.a _)) =
             (homotopy _).map ((f ⊗ₘ g) ≫ completed) (J.test n l)
  closed : ∀ p q n l (x : filtration A.lim (-n) p) (y : filtration B'.lim (-l) q),
    mul n l x y ∈ filtration C.lim (-(n+l)) (p+q)
  graded : ∀ p q n l, A.piece p n →+ B'.piece q l →+ C.piece (p+q) (n+l)
  filtered : ∀ p q n l x y, graded p q n l (A.cls p n x) (B'.cls q l y) =
    C.cls (p+q) (n+l) ⟨_,closed p q n l x y⟩
  compatible : ∀ (p q : ℕ) n l r (h : p+q ≤ r) x y,
    (pages r).mul p q n l (p+q : ℕ) (n+l) (by omega) rfl
      (U.symbol p r n (by omega) x) (V.symbol q r l (by omega) y) =
        Z'.symbol (p+q) r (n+l) h (graded p q n l x y)

end Multiplication

open Multiplication in
def multiplicative : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E} (F : Fiber P R),
    ∃ (J : Degrees P) (A : ∀ X (D : Resolution F X), Data D)
      (U : ∀ X D, Symbols (A X D)),
    ∀ {X Y W : Ho.{u}} (D : Resolution F X) (G : Resolution F Y)
      (H : Resolution F W) (m : smash P X Y ⟶ W),
      Nonempty (Pairing (A X D) (A Y G) (A W H) J m (U X D) (U Y G) (U W H))

open MonoidalCategory Multiplication in
def sphereMultiplication : Prop :=
  ∀ (P : Presentation.{u}) {E : Ho.{u}} (R : StableRing P E),
    letI := P.derived
    ∃ (F : Fiber P R) (_ : IsIso F.loc) (D : Resolution F (sphere P))
      (J : Degrees P) (A : Data D) (U : Symbols A),
      Nonempty (Pairing A A A J (λ_ (sphere P)).hom U U U)


open MonoidalCategory Multiplication

/-- Reassociation of the powers of the unit fiber, for both the ordinary
and the localized unit. The second tower can have any local input. -/
def powers : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X Y : Ho.{u}} (D : Resolution F X) (G : Resolution F Y)
    (l : sphere P ⟶ X) (h : IsIso (right P l Y)) (p q : ℕ),
    letI := P.derived
    ∃ c : stage F X p ⊗ stage F Y q ≅ stage F Y (p+q),
      c.hom ≫ toInput G (p+q) = (toInput D p ⊗ₘ toInput G q) ≫ @inv _ _ _ _ (right P l Y) h ≫ (λ_ Y).hom

def localSphereMultiplication : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E} (F : Fiber P R),
    letI := P.derived
    letI := F.idempotent
    ∃ (D : Resolution F F.U) (J : Degrees P) (A : Data D) (U : Symbols A),
      Nonempty (Pairing A A A J (inv (right P F.loc F.U) ≫ (λ_ F.U).hom) U U U)

/-- On representatives from the input any lift of the smash product
over m, in particular reassociation for the sphere, computes the same
leading term. The product on the completion extends the input product
on all restrictions, and hence on homotopy when the target is separated. -/
def inputProducts : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X Y W : Ho.{u}} {D : Resolution F X}
    {G : Resolution F Y} {H : Resolution F W}
    {A : Data D} {B : Data G} {C : Data H} {J : Degrees P} {m : smash P X Y ⟶ W}
    {U : Symbols A} {V : Symbols B} {T : Symbols C} (M : Pairing A B C J m U V T),
    letI := P.derived
    (∀ p, (A.lim.compare ⊗ₘ B.lim.compare) ≫ M.completed ≫ C.res p =
      m ≫ C.lim.compare ≫ C.res p) ∧
    ((∀ i (x : group C.lim.target i), (∀ s, x ∈ filtration C.lim i s) → x = 0) →
      ∀ n l (f : J.S (-n) ⟶ X) (g : J.S (-l) ⟶ Y),
        M.mul n l ((homotopy _).map (f ≫ A.lim.compare) (J.a _))
          ((homotopy _).map (g ≫ B.lim.compare) (J.a _)) =
          (homotopy _).map ((f ⊗ₘ g) ≫ m ≫ C.lim.compare) (J.test n l)) ∧
    ∀ (p q r : ℕ) (_ : p+q ≤ r)
      (w : stage F X p ⊗ stage F Y q ⟶ stage F W (p+q)),
      w ≫ toInput H (p+q) = (toInput D p ⊗ₘ toInput G q) ≫ m →
      ∀ (n l : ℤ) (f : J.S (-n) ⟶ stage F X p) (g : J.S (-l) ⟶ stage F Y q),
      ∃ hx hy hz, (M.pages r).mul p q n l (p+q : ℕ) (n+l) (by omega) rfl
        ((A.pages.page r p n).cls (j A.cpl p n ((homotopy _).map f (J.a _))) hx)
        ((B.pages.page r q l).cls (j B.cpl q l ((homotopy _).map g (J.a _))) hy) =
        (C.pages.page r (p+q : ℕ) (n+l)).cls
          (j C.cpl (p+q : ℕ) (n+l) ((homotopy _).map ((f ⊗ₘ g) ≫ w) (J.test n l))) hz
end IndexGeometry.TOP05.TowerSpec
