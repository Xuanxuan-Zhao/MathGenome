import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomProducts

noncomputable section
open CategoryTheory MonoidalCategory
open scoped unitInterval
namespace IndexGeometry.TOP05.ThomFunctor
open BottSpaceSpec ThomFunctorSpec ThomTowerSpec

variable {B : BU} (M : Realization B) (F : BottSystem B)
variable (k : ℕ)
namespace Exterior

variable {X : Type} [TopologicalSpace X] [T2Space X]

def sliceAt (Y : Type) [TopologicalSpace Y] (t : I) : C(Y,I × Y) :=
  ⟨fun x => (t,x),continuous_const.prodMk continuous_id⟩
abbrev pathBase (f : C(I × X,B.Space)) : Base B := ⟨I × X,f⟩
abbrev atTime (f : C(I × X,B.Space)) (t : I) : Base B := ⟨X,f.comp (sliceAt X t)⟩
def face (f : C(I × X,B.Space)) (t : I) : Over (atTime f t) (pathBase f) :=
  ⟨sliceAt X t,fun _ => rfl⟩

def leftPath (P : Base B) : C(I × Unit × P.X,B.Space) :=
  ⟨fun z => F.left (z.1,P.f z.2.2),by fun_prop⟩
def rightPath (P : Base B) : C(I × P.X × Unit,B.Space) :=
  ⟨fun z => F.right (z.1,P.f z.2.1),by fun_prop⟩

def leftStart (P : Base B) : Over (box F (point B) P) (pathBase (leftPath F P)) :=
  ⟨sliceAt _ 0,fun x => (F.units.1 _).1⟩
def rightStart (P : Base B) : Over (box F P (point B)) (pathBase (rightPath F P)) :=
  ⟨sliceAt _ 0,fun x => (F.units.1 _).2.1⟩
def leftEnd (P : Base B) : Over (atTime (leftPath F P) 1) P :=
  ⟨.snd,fun x => (F.units.1 _).2.2.1.symm⟩
def rightEnd (P : Base B) : Over (atTime (rightPath F P) 1) P :=
  ⟨.fst,fun x => (F.units.1 _).2.2.2.symm⟩

def assocPath (P Q R : Base B) : C(I × P.X × Q.X × R.X,B.Space) :=
  ⟨fun z => F.associator (z.1,P.f z.2.1,Q.f z.2.2.1,R.f z.2.2.2),by fun_prop⟩

def assocLeft (P Q R : Base B) :
    Over (box F (box F P Q) R) (pathBase (assocPath F P Q R)) :=
  ⟨⟨fun z => (0,z.1.1,z.1.2,z.2),by fun_prop⟩,fun z => (F.assoc.1 _ _ _).1⟩

def assocRight (P Q R : Base B) :
    Over (box F P (box F Q R)) (pathBase (assocPath F P Q R)) :=
  ⟨sliceAt _ 1,fun z => (F.assoc.1 _ _ _).2⟩

variable (e : H ≌ SH) [MonoidalCategory SH]
local notation "T" => (fun P => e.functor.obj (M.T P))

/-- Geometric comparison diagrams before transport along the loop homotopy. -/
structure Comparison where
  unit : 𝟙_ SH ≅ T (point B)
  ext : ∀ P Q, T P ⊗ T Q ≅ T (box F P Q)
  natural : ∀ {P Q R S} (u : Over P Q) (v : Over R S),
    (e.functor.map (M.arrow u) ⊗ₘ e.functor.map (M.arrow v)) ≫ (ext Q S).hom =
    (ext P R).hom ≫ e.functor.map (M.arrow (boxMap F u v))
  left : ∀ P (a : M.T (pathBase (leftPath F P)) ⟶ M.T P),
    M.arrow (face (leftPath F P) 1) ≫ a = M.arrow (leftEnd F P) →
    (unit.hom ▷ T P) ≫ (ext _ _).hom ≫ e.functor.map (M.arrow (leftStart F P) ≫ a) =
      (λ_ _).hom
  right : ∀ P (a : M.T (pathBase (rightPath F P)) ⟶ M.T P),
    M.arrow (face (rightPath F P) 1) ≫ a = M.arrow (rightEnd F P) →
    (T P ◁ unit.hom) ≫ (ext _ _).hom ≫ e.functor.map (M.arrow (rightStart F P) ≫ a) =
      (ρ_ _).hom
  assoc : ∀ P Q R,
    ((ext P Q).hom ▷ T R) ≫ (ext _ _).hom ≫ e.functor.map (M.arrow (assocLeft F P Q R)) =
    (α_ _ _ _).hom ≫ (T P ◁ (ext Q R).hom) ≫ (ext _ _).hom ≫
      e.functor.map (M.arrow (assocRight F P Q R))

def reduction : Prop :=
  ∀ {B : BU} (M : Realization B) (F : BottSystem B) (e : H ≌ SH)
    [MonoidalCategory SH] (c : Comparison M F e), M.Invariance →
    ∃ p : Products F M e, p.unit = c.unit ∧ p.external = c.ext

end Exterior
end IndexGeometry.TOP05.ThomFunctor
namespace IndexGeometry.TOP05.ThomFunctor.Block
open JointGeometry.Spectra.Specs JointTopology.Bundles.Grass JointTopology.Bundles.Frames
open Topology TopologicalSpace ThomLevels ThomFunctorSpec BottSpaceSpec
variable {B : BU} {P Q : Base B} {A : Utower} {r s : ℕ}
variable {R : ThomRingSpec.Ring A} {z : C(P.X × Q.X,B.Space)}

abbrev target (P Q : Base B) (z : C(P.X × Q.X,B.Space)) : Base B := ⟨P.X × Q.X,z⟩

/-- A rankwise condition on the classifying map, before comparing it
to a representative of the stable sum. -/
def Compatible (R : ThomRingSpec.Ring A) (P Q : Base B) (r s : ℕ)
    (z : C(P.X × Q.X,B.Space)) :=
  ∀ x y a b, Supports P A r x a → Supports Q A s y b →
    Supports (target P Q z) A (r+s) (x,y) (R.mul r s a b)

def At (P : Base B) (x : P.X) {r N : ℕ} (a : Frame ℂ r N) :=
  P.f x = B.tower.inc r (extendPlane le_top (spanMap a))

/-- The witness can depend on the two parameters. There is no assumption
of a continuous frame choice or of a global ambient dimension. -/
def Placed (R : ThomRingSpec.Ring A) (P Q : Base B) (r s : ℕ)
    (z : C(P.X × Q.X,B.Space)) :=
  ∀ x y, ∃ (N M L : ℕ) (a : Frame ℂ r N) (b : Frame ℂ s M)
    (c : Frame ℂ (r+s) L) (i : Fin (N+M) ↪ Fin L),
    At P x a ∧ At Q y b ∧ At (target P Q z) (x,y) c ∧ joined i a b c ∧
    ∀ v w, R.mul r s (A.rep a v) (A.rep b w) = A.rep c (Fin.append v w)

abbrev source (P Q : Base B) (A : Utower) (r s : ℕ) :=
  smash (level P A r) (level Q A s)

def Presented (P : Base B) (r : ℕ) :=
  ∃ (N : ℕ) (f : C(P.X,Plane ℂ r ↑N)), ∀ x, P.f x = B.tower.inc r (extendPlane le_top (f x))

section Restriction
variable {P' Q' : Base B} (u : Over P' P) (v : Over Q' Q)

def onPair : C(P'.X × Q'.X,P.X × Q.X) :=
  ⟨fun t => (u.g t.1,v.g t.2),(u.g.continuous.comp continuous_fst).prodMk
    (v.g.continuous.comp continuous_snd)⟩

def mapTarget (z : C(P.X × Q.X,B.Space)) :
    Over (target P' Q' (z.comp (onPair u v))) (target P Q z) :=
  ⟨onPair u v,fun _ => rfl⟩

end Restriction
section Transport
open Exterior
variable {F : BottSystem B} (M : Realization B) (w : M.Invariance)
    (D : ContinuousMap.Homotopy z (box F P Q).f)

def firstFace : Over (target P Q z) (pathBase D.toContinuousMap) :=
  ⟨sliceAt _ 0,D.map_zero_left⟩

def lastFace : Over (box F P Q) (pathBase D.toContinuousMap) :=
  ⟨sliceAt _ 1,D.map_one_left⟩

variable {P' Q' : Base B} (u : Over P' P) (v : Over Q' Q)

def restrictSum : ContinuousMap.Homotopy (z.comp (onPair u v)) (box F P' Q').f where
  toFun x := D (x.1,onPair u v x.2)
  continuous_toFun := D.continuous.comp
    (continuous_fst.prodMk ((onPair u v).continuous.comp continuous_snd))
  map_zero_left x := D.map_zero_left _
  map_one_left x := (D.map_one_left _).trans ((boxMap F u v).over x)

end Transport
abbrev twice (X : BasedSpace.{0}) := suspension (suspension X)
def insert (X : BasedSpace.{0}) (t u : I) (v : X) : twice X :=
  suspMk _ t (suspMk X u v)

abbrev Times := ℕ → I × I

/-- Structure coordinates are supplied from innermost to outermost. -/
def raiseBy (D : RankModel P A) (r : ℕ) (t : Times) (x : level P A r) :
    (i : ℕ) → level P A (r+i)
  | 0 => x
  | i+1 => D.d (r+i) (insert _ (t i).1 (t i).2 (raiseBy D r t x i))

abbrev Family (M : Realization B) (P Q : Base B) (r s : ℕ)
    (z : C(P.X × Q.X,B.Space)) :=
  ∀ i j : ℕ, BasedMap (source P Q M.A (r+i) (s+j))
    (level (target P Q z) M.A (r+s+j+i))

/-- New left coordinates are outermost. Thus an added right line passes
through the left factor and lies inside all the added left lines. -/
def Ordered (M : Realization B) (R : ThomRingSpec.Ring M.A)
    (P Q : Base B) (r s : ℕ) (z : C(P.X × Q.X,B.Space))
    (f : Family M P Q r s z) : Prop :=
  (∀ i j, ThomRealizationSpec.viaHomeo (f i j)) ∧
  (∀ x y a b (ha : Supports P M.A r x a) (hb : Supports Q M.A s y b),
    ∃ hc, f 0 0 (pairClass (X := level P M.A r) (Y := level Q M.A s)
      (mk P M.A r x a ha) (mk Q M.A s y b hb)) =
      mk (target P Q z) M.A (r+s) (x,y) (R.mul r s a b) hc) ∧
  ∀ i j t u x y, f i j (pairClass (X := level P M.A (r+i)) (Y := level Q M.A (s+j))
    (raiseBy (M.obj P) r t x i) (raiseBy (M.obj Q) s u y j)) =
    raiseBy (M.obj (target P Q z)) (r+s+j) t
      (raiseBy (M.obj (target P Q z)) (r+s) u
        (f 0 0 (pairClass (X := level P M.A r) (Y := level Q M.A s) x y)) j) i

def actsAt {S T : Base B} (u : Over S T) (a : BasedMap (level S A r) (level T A r)) :=
  ∀ x y h, ∃ h', a (mk S A r x y h) = mk T A r (u.g x) y h'

def ComparisonAt (M : Realization B) (F : BottSystem B) (R : ThomRingSpec.Ring M.A)
    (P Q : Base B) (r s : ℕ) : Prop :=
  ∃ (z : C(P.X × Q.X,B.Space)) (D : ContinuousMap.Homotopy z (box F P Q).f)
    (f : Family M P Q r s z) (e : M.T (target P Q z) ≅ M.T (box F P Q)),
    Presented P r ∧ Presented Q s ∧ Presented (target P Q z) (r+s) ∧
    Placed R P Q r s z ∧ Ordered M R P Q r s z f ∧
    e.hom ≫ M.arrow (lastFace D) = M.arrow (firstFace D) ∧
    ∀ {S T : Base B} (u : Over S P) (v : Over T Q),
      let z' := z.comp (onPair u v)
      ∃ (g : Family M S T r s z') (k : M.T (target S T z') ≅ M.T (box F S T)),
        Placed R S T r s z' ∧ Presented (target S T z') (r+s) ∧
        Ordered M R S T r s z' g ∧
        k.hom ≫ M.arrow (lastFace (restrictSum D u v)) =
          M.arrow (firstFace (restrictSum D u v)) ∧
        M.arrow (mapTarget u v z) ≫ e.hom = k.hom ≫ M.arrow (boxMap F u v) ∧
        ∀ i j (a : BasedMap (level S M.A (r+i)) (level P M.A (r+i)))
          (b : BasedMap (level T M.A (s+j)) (level Q M.A (s+j)))
          (c : BasedMap (level (target S T z') M.A (r+s+j+i))
            (level (target P Q z) M.A (r+s+j+i))),
          actsAt u a → actsAt v b → actsAt (mapTarget u v z) c →
          ∀ x y, c (g i j (pairClass (X := level S M.A (r+i)) (Y := level T M.A (s+j)) x y)) =
            f i j (pairClass (X := level P M.A (r+i)) (Y := level Q M.A (s+j)) (a x) (b y))

def stabilizedSpec : Prop :=
  ∀ {B : BU} (F : BottSystem B) (M : Realization B), M.Invariance →
    letI : T2Space B.Space := B.tower.cw.hausdorff
    ∃ (R : ThomRingSpec.Ring M.A)
        (d : ∀ r, BasedMap (suspension (suspension (M.A.level r))) (M.A.level (r+1)))
        (E : Sequential.SequentialSpectrum.{0}),
        M.A.finiteReduction ∧ M.A.blocks ∧ ThomRingSpec.comparison R ∧
        ThomRingSpec.swapHomotopy R ∧ interleaves M.A.level d E ∧
        (∀ r (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ x,
          d r (suspMk _ t (suspMk _ u x)) = ThomRingSpec.shift R r ⟨chart t, chart u⟩ x) ∧
        Nonempty (M.T (universal B) ≅ L.obj E) ∧
      ∀ P Q : Base B, (CompactSpace P.X ∨ ∃ r, Presented P r) →
        (CompactSpace Q.X ∨ ∃ s, Presented Q s) →
        ∃ r s, ComparisonAt M F R P Q r s

end IndexGeometry.TOP05.ThomFunctor.Block
