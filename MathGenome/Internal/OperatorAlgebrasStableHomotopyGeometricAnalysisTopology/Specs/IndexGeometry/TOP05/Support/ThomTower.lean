import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ClassicalGroups
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomLevels
import Mathlib.Data.List.OfFn

noncomputable section
namespace IndexGeometry.TOP05.ThomTowerSpec
open ClassicalGroups P202Specs.Topology JointTopology.Homotopy

abbrev G (n : ℕ) := SU ℂ n
abbrev base (n : ℕ) := origin ℂ n
abbrev Loops (n : ℕ) := Path (base n) (base n)

scoped instance matrixFirst (n : ℕ) : FirstCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℂ))

def columns : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ (j : PointedMap _ _ (base k) (base (k+1))) (p : C(G (k+1), ↥(Column ℂ k))),
      (∀ a, (j.map a).val.val = block a.val 1) ∧
      (∀ z i, (p z).val i = z.val.val i (Fin.last k)) ∧
      C1_5.Spec.IsSerreFibration p ∧
      Topology.IsEmbedding j.map ∧ Set.range j.map = {z | p z = p (base (k+1))} ∧
      StableRange j (2*k+1)

def first : Prop := Subsingleton (Loops 1)

/-- The strict fiber of the loop projection, with its compact-open topology. -/
abbrev FiberLoops {k : ℕ} (p : C(G (k+1), ↥(Column ℂ k))) :=
  {γ : Loops (k+1) // γ.map p.continuous = Path.refl (p (base (k+1)))}

def loopFiber : Prop :=
  ∀ (k : ℕ) (j : PointedMap _ _ (base k) (base (k+1)))
    (p : C(G (k+1), ↥(Column ℂ k))),
    Topology.IsEmbedding j.map → Set.range j.map = {z | p z = p (base (k+1))} →
    Continuous (fun γ : Loops (k+1) => γ.map p.continuous) ∧
    ∃ e : Loops k ≃ₜ FiberLoops p, (∀ γ t, (e γ).val t = j.map (γ t)) ∧
      ∀ γ δ, (e (γ.trans δ)).val = (e γ).val.trans (e δ).val

open JointGeometry.Spectra.Specs
open scoped OnePoint Classical

variable {A : Type} {i : ℕ}

def reduceWord (x : Fin i → OnePoint A) :=
  (List.ofFn x).filter (fun a => decide (a ≠ ∞))

def sameWord (x y : Fin i → OnePoint A) := reduceWord x = reduceWord y

abbrev James (A : Type) (i : ℕ) := Quot (@sameWord A i)

def wordLength : James A i → ℕ :=
  Quot.lift (fun x => (reduceWord x).length) (fun _ _ h => congrArg List.length h)

abbrev Layer (A : Type) (i : ℕ) :=
  Quot (collapseRel (fun z : James A i => wordLength z ≠ i))

def cell (x : Fin i → OnePoint A) : Layer A i := Quot.mk _ (Quot.mk _ x)

/-- The James layer for a sphere modeled as the compactification of a
real coordinate space. The open cell retains the order of the letters. -/
def jamesLayer : Prop :=
  ∀ (A : Type) [TopologicalSpace A] [T2Space A] [LocallyCompactSpace A]
    (i : ℕ), 0 < i →
    ∃ e : Layer A i ≃ₜ OnePoint (Fin i → A),
      e (cell (fun _ => ∞)) = ∞ ∧
      ∀ x : Fin i → A, e (cell (fun j => OnePoint.some (x j))) = OnePoint.some x


def stages : Prop :=
  ∀ (A : Type) [TopologicalSpace A] (i : ℕ),
    ∃ j : C(James A i, James A (i+1)), Function.Injective j ∧
      (∀ x, j (Quot.mk _ x) = Quot.mk _ (Fin.cons ∞ x)) ∧
      Set.range j = {z | wordLength z ≠ i+1}

open scoped unitInterval
open ThomLevels

abbrev Coord (k : ℕ) := Fin (2*k) → ℝ
abbrev Target (k : ℕ) := ↥(Column ℂ k)

def duration (w : OnePoint A → ℝ) : List (OnePoint A) → ℝ
  | [] => 0
  | x :: xs => w x + duration w xs

/-- Trace the ordered suspension meridians, returning to the pole at each seam.
Time is measured before rescaling the whole word to the unit interval. -/
def traceWord [TopologicalSpace A] (w : OnePoint A → ℝ) :
    List (OnePoint A) → ℝ → suspension (compactify A)
  | [], _ => (suspension (compactify A)).point
  | x :: xs, t =>
    if h : 0 < t ∧ t < w x then
      suspMk (compactify A)
        ⟨t / w x, (div_pos h.1 (h.1.trans h.2)).le,
          ((div_lt_one (h.1.trans h.2)).mpr h.2).le⟩ x
    else traceWord w xs (t - w x)

/-- A choice of the suspension coordinates and the compatible maps on all
finite reduced products. -/
structure JamesMaps (k : ℕ) (b : Target k) where
  axis : suspension (compactify (Coord k)) ≃ₜ Target k
  pole : axis (suspension (compactify (Coord k))).point = b
  weight : C(OnePoint (Coord k), ℝ)
  zero : weight ∞ = 0
  pos : ∀ x, x ≠ ∞ → 0 < weight x
  run : ∀ i, C(James (Coord k) i, Path b b)
  formula : ∀ i (x : Fin i → OnePoint (Coord k)) (t : I),
    run i (Quot.mk _ x) t =
      axis (traceWord weight (reduceWord x) (t.val * duration weight (reduceWord x)))
  embedding : ∀ i, Topology.IsClosedEmbedding (run i)
  compatible : ∀ i (x : Fin i → OnePoint (Coord k)),
    run (i+1) (Quot.mk _ (Fin.cons ∞ x)) = run i (Quot.mk _ x)

def jamesMaps : Prop := ∀ k : ℕ, ∀ b : Target k, Nonempty (JamesMaps k b)


def loopMap {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (p : C(E,B)) (e : E) :
    C(Path e e, Path (p e) (p e)) :=
  ⟨fun γ => γ.map p.continuous, Path.continuous_uncurry_iff.mp
    (p.continuous.comp (continuous_fst.eval continuous_snd))⟩

/-- The disk lifting tests for Serre fibrations, in ordinary compact-open spaces. -/
def diskLifts {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (p : C(E,B)) : Prop :=
  ∀ m : ℕ, C1_5.Spec.HasHomotopyLiftingProperty p (Fin m → I)

def loopLifts : Prop :=
  ∀ {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (p : C(E,B)),
    diskLifts p → ∀ e : E, diskLifts (loopMap p e)

abbrev Pull {k : ℕ} (p : C(G (k+1), Target k)) (J : JamesMaps k (p (base (k+1)))) (i : ℕ) :=
  {z : James (Coord k) i × Loops (k+1) // J.run i z.1 = loopMap p (base (k+1)) z.2}

def leftProjection {k : ℕ} (p : C(G (k+1), Target k)) (J : JamesMaps k (p (base (k+1)))) (i : ℕ) :
    C(Pull p J i, James (Coord k) i) :=
  ⟨fun z => z.val.1,continuous_subtype_val.fst⟩

def pullbackTower : Prop :=
  ∀ (k : ℕ) (j : PointedMap _ _ (base k) (base (k+1)))
    (p : C(G (k+1), Target k)), C1_5.Spec.IsSerreFibration p →
    Topology.IsEmbedding j.map → Set.range j.map = {z | p z = p (base (k+1))} →
    ∀ J : JamesMaps k (p (base (k+1))),
      (∃ e : Loops k ≃ₜ Pull p J 0, ∀ γ t, (e γ).val.2 t = j.map (γ t)) ∧
      ∀ i, diskLifts (leftProjection p J i) ∧
        Topology.IsClosedEmbedding (fun z : Pull p J i => z.val.2) ∧
        ∃ u : C(Pull p J i, Pull p J (i+1)), Topology.IsClosedEmbedding u ∧
          (∀ z, (u z).val.2 = z.val.2) ∧
          Set.range u = {z | wordLength z.val.1 ≠ i+1}


abbrev Disk (d : ℕ) := Fin d → I
def rim {d : ℕ} (x : Disk d) := ∃ a, x a = 0 ∨ x a = 1

/-- Cubical model of the suspension of a space with a disjoint basepoint. -/
abbrev SuspPlus (d : ℕ) (X : Type) :=
  Quot (collapseRel (fun z : Disk d × X => rim z.1))

abbrev PullLayer {k : ℕ} (p : C(G (k+1), Target k)) (J : JamesMaps k (p (base (k+1)))) (i : ℕ) :=
  Quot (collapseRel (fun z : Pull p J i => wordLength z.val.1 ≠ i))

def cells : Prop :=
  ∀ k i : ℕ, 0 < k → 0 < i →
    ∃ a : C(Disk (i*(2*k)),James (Coord k) i), Function.Surjective a ∧
      (∀ x, wordLength (a x) ≠ i ↔ rim x) ∧
      (∀ x y, ¬rim x → a x = a y → x = y) ∧ a 0 = Quot.mk _ (fun _ => ∞)

def pullLayers : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (j : PointedMap _ _ (base k) (base (k+1)))
    (p : C(G (k+1), Target k)), C1_5.Spec.IsSerreFibration p →
    (∀ z i, (p z).val i = z.val.val i (Fin.last k)) →
    Topology.IsEmbedding j.map → Set.range j.map = {z | p z = p (base (k+1))} →
    ∀ (J : JamesMaps k (p (base (k+1)))) (i : ℕ), 0 < i →
    ∃ (a : C(Disk (i*(2*k)), James (Coord k) i))
      (f : C(Disk (i*(2*k)) × Loops k, Pull p J i))
      (e : SuspPlus (i*(2*k)) (Loops k) ≃ₜ PullLayer p J i),
      Topology.IsQuotientMap f ∧
      (∀ x, wordLength (a x) ≠ i ↔ rim x) ∧
      (∀ x γ, (f (x,γ)).val.1 = a x) ∧
      (∀ γ t, (f (0,γ)).val.2 t = j.map (γ t)) ∧
      (∀ z, e (Quot.mk _ z) = Quot.mk _ (f z)) ∧
      (∃ R : C(Pull p J i × I, Pull p J i × I),
        (∀ z, (R z).2 = 0 ∨ wordLength (R z).1.val.1 ≠ i) ∧
        ∀ z, z.2 = 0 ∨ wordLength z.1.val.1 ≠ i → R z = z) ∧
      ∃ H : C((Disk (i*(2*k)) × Loops k) × I, Loops (k+1)),
        (∀ z, H (z,1) = (f z).val.2) ∧
        (∀ z t, H (z,0) t = j.map (z.2 t)) ∧
        ∀ γ s t, H ((0,γ),s) t = j.map (γ t)


namespace Bott
open BottSpec BundleKSpec Products FamilyLoopsSpec

variable {X : Type} [TopologicalSpace X] {E F : PlaneBundle ℂ X}

/-- The coefficient of the positive Bott class in the bundle clutched
from infinity to zero. This uses the original clutching and tensor operations. -/
def HasIndex [CompactSpace X] [T2Space X] (f : LoopIso E) (a : K0 X) : Prop :=
  ∀ (D : PlaneBundle ℂ (X × S2)), clutched E f D →
    ∀ (t : Binary.{0}), TensorRing t →
    ∀ (p : K0 X →+ K0 (X × S2)) (r : K0 S2 →+ K0 (X × S2)),
      BundleGroup.Pulls ContinuousMap.fst p → BundleGroup.Pulls ContinuousMap.snd r →
      ofBundle D = p (ofBundle E) + t _ (p a) (r beta)

def BlockLoop (f : LoopIso E) (g : LoopIso F) (h : LoopIso (E.sum F)) : Prop :=
  ∀ x w u v, action h x w (PencilSpec.coords E F x (u,v)) =
    PencilSpec.coords E F x (action f x w u, action g x w v)

def Padding (f : LoopIso E) (F : PlaneBundle ℂ X) (h : LoopIso (E.sum F)) : Prop :=
  ∀ x w u v, action h x w (PencilSpec.coords E F x (u,v)) =
    PencilSpec.coords E F x (action f x w u, v)

/-- Add identity loops on the opposite bundle and on a common trivial
bundle before comparing normalized clutching functions over the base. -/
def StablePath (f : LoopIso E) (g : LoopIso F) : Prop :=
  ∃ (r : ℕ) (a : LoopIso (E.sum F)) (b : LoopIso (F.sum E))
    (u : LoopIso ((E.sum F).sum (.trivial ℂ X r)))
    (v : LoopIso ((F.sum E).sum (.trivial ℂ X r))),
    Padding f F a ∧ Padding g E b ∧ Padding a _ u ∧ Padding b _ v ∧
    ∃ e : ((E.sum F).sum (.trivial ℂ X r)).Iso ((F.sum E).sum (.trivial ℂ X r)),
      PathOf (action u) (conjugate e v) true

def classification : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
    (∀ (E : PlaneBundle ℂ X) (f : LoopIso E), ∃! a, HasIndex f a) ∧
    (∀ a : K0 X, ∃ (n : ℕ) (f : LoopIso (.trivial ℂ X n)), normalized _ f ∧ HasIndex f a) ∧
    ∀ (E F : PlaneBundle ℂ X) (f : LoopIso E) (g : LoopIso F) (a b : K0 X),
      HasIndex f a → HasIndex g b →
      (∃ h, BlockLoop f g h ∧ HasIndex h (a+b)) ∧
      (normalized E f → normalized F g → (a = b ↔ StablePath f g))

def naturality : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (h : C(Y,X)) (q : K0 X →+ K0 Y), BundleGroup.Pulls h q →
    ∀ (E : PlaneBundle ℂ X) (f : LoopIso E) (a : K0 X), HasIndex f a →
    ∃ g : LoopIso (E.pullback h), (∀ y w, action g y w = action f (h y) w) ∧
      HasIndex g (q a)

def composition : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (E : PlaneBundle ℂ X) (f g h : LoopIso E) (a b : K0 X),
    HasIndex f a → HasIndex g b →
    (∀ x w v, action h x w v = action f x w (action g x w v)) → HasIndex h (a+b)


open scoped Real

def circleParam (t : I) : Circle := Circle.exp (t.val * (2 * π))

/-- Clutch a family of special unitary matrices around the positive equator. -/
def SUIndex [CompactSpace X] [T2Space X] {k : ℕ} (f : C(X,Loops k)) (a : K0 X) : Prop :=
  ∃ g : LoopIso (.trivial ℂ X k), normalized _ g ∧
    (∀ x t v, action g x (circleParam t) v = (f x t).val.val.mulVec v) ∧ HasIndex g a

def comparison : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (k : ℕ)
    (f : C(X,Loops k)), (∃! a, SUIndex f a) ∧
    ∀ a, SUIndex f a →
      (∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
         (h : C(Y,X)) (q : K0 X →+ K0 Y), BundleGroup.Pulls h q → SUIndex (f.comp h) (q a)) ∧
      (∀ g : C(X,Loops k), f.Homotopic g → SUIndex g a) ∧
      (∀ (g h : C(X,Loops k)) b, SUIndex g b →
        (∀ x t, (h x t).val = (f x t).val * (g x t).val) → SUIndex h (a+b)) ∧
      (∀ (m : ℕ) (g : C(X,Loops m)) (h : C(X,Loops (k+m))) b, SUIndex g b →
        (∀ x t, (h x t).val.val = (Matrix.fromBlocks (f x t).val.val 0 0
          (g x t).val.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) →
        SUIndex h (a+b)) ∧
      (∀ h : C(X,Loops (k+1)), (∀ x t, (h x t).val.val = block (f x t).val 1) → SUIndex h a)

def rankZero : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (k : ℕ)
    (f : C(X,Loops k)) (a : K0 X), SUIndex f a →
    ∀ (x : X) (q : K0 X →+ K0 Unit), BundleGroup.Pulls (ContinuousMap.const Unit x) q → q a = 0

end Bott
end IndexGeometry.TOP05.ThomTowerSpec
