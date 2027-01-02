import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Tower
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
namespace IndexGeometry.TOP05.TowerRealizationSpec
open TheoriesSpec AdamsSpec TowerSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec Sequential
universe u
open private reflectionMap from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
set_option maxHeartbeats 1200000

variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {X Y W : Ho.{u}} {D : Resolution F X}
  {G : Resolution F Y} {H : Resolution F W}

def down (D : Resolution F X) (s : ℕ) := step F X s (D.localStage s)

structure Pair (D : Resolution F X) (G : Resolution F Y) (H : Resolution F W)
    (m : smash P X Y ⟶ W) where
  w : ∀ s t, smash P (stage F X s) (stage F Y t) ⟶ stage F W (s+t)
  q : ∀ s t, smash P (layer F X s) (layer F Y t) ⟶ layer F W (s+t)
  over : letI := P.derived
         ∀ s t, w s t ≫ toInput H (s+t) = (toInput D s ⊗ₘ toInput G t) ≫ m
  left : letI := P.derived
         ∀ s t, (down D s ▷ stage F Y t) ≫ w s t =
           w (s+1) t ≫ eqToHom (by rw [Nat.succ_add]) ≫ down H (s+t)
  right : letI := P.derived
          ∀ s t, (stage F X s ◁ down G t) ≫ w s t = w s (t+1) ≫ down H (s+t)
  square : letI := P.derived
           ∀ s t, (insert P R (stage F X s) ⊗ₘ insert P R (stage F Y t)) ≫ q s t =
             w s t ≫ insert P R (stage F W (s+t))
  initial : q 0 0 = multiplyLayers R (A := X) (B := Y) (C := W) m

def cofObj (P : Presentation.{u}) (A : Sp.{u}) := letI := P.model; IsCofibrant A

def tensorComparison (P : Presentation.{u}) {A B : Sp.{u}}
    (a : cofObj P A) (b : cofObj P B) :
    smash P (orthQ.obj A) (orthQ.obj B) ≅ orthQ.obj (letI := P.strict; A ⊗ B) :=
  letI := P.model
  letI := P.strict
  letI := P.sym
  letI := P.closedCof
  letI := P.derived
  letI := P.braiding
  letI := P.descent
  Functor.Monoidal.μIso (CofibrantObject.ι ⋙ orthQ) ⟨A,a⟩ ⟨B,b⟩

def piIso (j : ℤ) : orthQ.{u} ⋙ homotopy j ≅ restriction ⋙ stableGroupFunctor j :=
  Localization.fac _ (show orthWeak.IsInvertedBy (restriction ⋙ stableGroupFunctor j)
    from fun _ _ _ h => h j) orthQ

/-- Collapse the entire cone cylinder to the base point. -/
structure Collapse {A B C : Sp.{u}} (i : A ⟶ B) (p : B ⟶ C) where
  c : convenientMappingCofiber (restriction.map i) ⟶ restriction.obj C
  inc : convenientCofiberInclusion (restriction.map i) ≫ c = restriction.map p
  cyl : ∀ n t x, c.hom.level n
    (reflectionMap _ <|
      coneCylinder ((restriction.map i).hom.level n) (t,x)) =
      ((restriction.obj C).obj.stage n).point
  iso : ∀ j, IsIso (stablePiMap c.hom j)

structure Window (M : Models D) (N : ℕ) where
  A : ℕ → Sp.{u}
  i : ∀ s, A (s+1) ⟶ A s
  a : ∀ s, orthQ.obj (A s) ≅ stage F X s
  cof : ∀ s, cofObj P (A s)
  arrow : ∀ s, s < N → orthQ.map (i s) ≫ (a s).hom = (a (s+1)).hom ≫ down D s
  B : ℕ → Sp.{u}
  p : ∀ s, A s ⟶ B s
  b : ∀ s, orthQ.obj (B s) ≅ layer F X s
  cofB : ∀ s, cofObj P (B s)
  quotient : letI := P.model
             ∀ s, s < N → SmashSpec.cofiber (i s) (p s)
  proj : ∀ s, s < N → orthQ.map (p s) ≫ (b s).hom =
    (a s).hom ≫ insert P R (stage F X s)
  collapse : ∀ s, s < N → Collapse (i s) (p s)
  boundary : ∀ s (h : s < N) (j : ℤ),
    stablePiMap (collapse s h).c.hom (j+1) ≫ ((piIso (j+1)).app (B s)).inv ≫
      (homotopy (j+1)).map (b s).hom ≫ delta (M.cone s) M.hs M.e (j+1) j rfl =
    stablePiMap (convenientBoundary (restriction.map (i s))).hom (j+1) ≫
      (M.hs.choose (restriction.obj (A (s+1))).obj j).inv ≫
      ((piIso j).app (A (s+1))).inv ≫ (homotopy j).map (a (s+1)).hom

variable {m : smash P X Y ⟶ W} {M : Models D} {L : Models G} {K : Models H}

/-- The total filtration is truncated after N. Only inequalities inside
the truncation impose equations on the extensions of these families. -/
structure Strict (T : Pair D G H m) (N : ℕ)
    (U : Window M N) (V : Window L N) (Z : Window K N) where
  f : letI := P.strict
      ∀ s t, U.A s ⊗ V.A t ⟶ Z.A (s+t)
  g : letI := P.strict
      ∀ s t, U.B s ⊗ V.B t ⟶ Z.B (s+t)
  fst : letI := P.strict
        ∀ s t, s+t < N → (U.i s ▷ V.A t) ≫ f s t =
          f (s+1) t ≫ eqToHom (by rw [Nat.succ_add]) ≫ Z.i (s+t)
  snd : letI := P.strict
        ∀ s t, s+t < N → (U.A s ◁ V.i t) ≫ f s t = f s (t+1) ≫ Z.i (s+t)
  quot : letI := P.strict
         ∀ s t, s+t < N → (U.p s ⊗ₘ V.p t) ≫ g s t = f s t ≫ Z.p (s+t)
  stages : letI := P.derived
           ∀ s t, s+t ≤ N → (tensorComparison P (U.cof s) (V.cof t)).hom ≫
             orthQ.map (f s t) ≫ (Z.a (s+t)).hom =
             ((U.a s).hom ⊗ₘ (V.a t).hom) ≫ T.w s t
  layers : letI := P.derived
           ∀ s t, s+t < N → (tensorComparison P (U.cofB s) (V.cofB t)).hom ≫
             orthQ.map (g s t) ≫ (Z.b (s+t)).hom =
             ((U.b s).hom ⊗ₘ (V.b t).hom) ≫ T.q s t

structure RealizedPairing (M : Models D) (L : Models G) (K : Models H)
    (m : smash P X Y ⟶ W) extends Pair D G H m where
  windows : ∀ N, ∃ (U : Window M N) (V : Window L N) (Z : Window K N),
    Nonempty (Strict toPair N U V Z)

def preserves : Prop :=
  ∀ {P : Presentation.{u}} {A B C : Ho.{u}} {f : A ⟶ B} {g : B ⟶ C},
    Triangle P f g → ∀ X, Triangle P (right P f X) (right P g X)

def realization : Prop :=
  construction.{u} → stageProduct.{u} → leadingPairing.{u} → preserves.{u} →
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E} (F : Fiber P R),
  ∃ A : ∀ (X : Ho.{u}) (D : Resolution F X), Models D,
    (∀ X D, Laws (A X D)) ∧
    ∀ {X Y W : Ho.{u}} (D : Resolution F X) (G : Resolution F Y)
      (H : Resolution F W) (m : smash P X Y ⟶ W),
      Nonempty (RealizedPairing (A X D) (A Y G) (A W H) m)

end IndexGeometry.TOP05.TowerRealizationSpec
