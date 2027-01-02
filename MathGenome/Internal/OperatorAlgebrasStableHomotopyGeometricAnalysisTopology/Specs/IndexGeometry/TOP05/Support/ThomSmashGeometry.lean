import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomSpanRectification

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
open scoped OnePoint
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec
open Block ThomLevels
open JointTopology.Homotopy
variable {B : BU} (F : BottSystem B) (M : Realization B)
open EnrichedSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {P Q : Base B}
namespace Filtration
open Set Topology JointTopology.Bundles
noncomputable abbrev Index := TelescopeSpec.J.{0}

/-- One exhaustion for every base, so that over-maps preserve stage numbers. -/
structure Exhaustion (B : BU) where
  sets : Index → Set B.Space
  mono : Monotone sets
  compact : ∀ i, IsCompact (sets i)
  captures : ∀ K : Set B.Space, IsCompact K → ∃ i, K ⊆ sets i

variable (E : Exhaustion B)

noncomputable def part (P : Base B) (i : Index) : Base B :=
  ⟨↥(P.f ⁻¹' E.sets i),⟨fun x => P.f x.val,P.f.continuous.comp continuous_subtype_val⟩⟩

noncomputable def inc (P : Base B) (i : Index) : Over (part E P i) P :=
  ⟨⟨Subtype.val,continuous_subtype_val⟩,fun _ => rfl⟩

noncomputable def push (u : Over P Q) (i : Index) : Over (part E P i) (part E Q i) :=
  ⟨⟨fun x => ⟨u.g x.val,show Q.f (u.g x.val) ∈ E.sets i by rw [u.over]; exact x.property⟩,
    (u.g.continuous.comp continuous_subtype_val).subtype_mk _⟩,fun x => u.over x.val⟩

noncomputable def grow (P : Base B) {i j : Index} (h : i ≤ j) : Over (part E P i) (part E P j) :=
  ⟨⟨fun x => ⟨x.val,E.mono h x.property⟩,continuous_subtype_val.subtype_mk _⟩,fun _ => rfl⟩

namespace Reedy
def compactBase (i : Index) : Base B := by
  letI : T2Space B.Space := B.tower.cw.hausdorff
  exact ⟨↥(E.sets i),⟨Subtype.val,continuous_subtype_val⟩⟩

def classify (P : Base B) (i : Index) : Over (part E P i) (compactBase E i) :=
  ⟨⟨fun x => ⟨P.f x.val,x.property⟩,(P.f.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun _ => rfl⟩

/-- Simultaneous ranks and paths on the compact parameter images, independent of
the two variable bases. -/
structure ChartsAt (R : ThomRingSpec.Ring M.A) where
  rank : Index → ℕ
  increasing : StrictMono rank
  pres : ∀ i, Presented (compactBase E i) (rank i)
  z : ∀ i, C((compactBase E i).X × (compactBase E i).X,B.Space)
  placed : ∀ i, Placed R (compactBase E i) (compactBase E i) (rank i) (rank i) (z i)
  sum : ∀ i, Presented (target (compactBase E i) (compactBase E i) (z i)) (rank i + rank i)
  path : ∀ i, ContinuousMap.Homotopy (z i) (box F (compactBase E i) (compactBase E i)).f

end Reedy
end Filtration
open Filtration Filtration.Reedy
variable (E : Exhaustion B)
namespace OrderedSmash
abbrev W := Sequential.stableEquivalences.{0}
abbrev Chain := Spans.Chain Seq.{0} W
abbrev loc := (Spans.pointwise W).Q

def castSpace {X Y : BasedSpace.{0}} (e : X = Y) : BasedMap X Y := by
  subst Y
  exact BasedMap.id _

def up (X : Seq.{0}) (r : ℕ) (t : Times) (x : X.obj.stage (2*r)) :
    (k : ℕ) → X.obj.stage (2*(r+k))
  | 0 => x
  | k+1 =>
    let m := 2*(r+k)
    castSpace (congrArg X.obj.stage (show m+1+1 = 2*(r+(k+1)) by unfold m; omega))
      (X.obj.structureMap (m+1)
        (suspMap (X.obj.structureMap m) (Block.insert _ (t k).1 (t k).2 (up X r t x k))))

def evenMap (u : Over P Q) (r : ℕ) := (M.formula u r).choose

abbrev pair (P Q : Base B) (r : ℕ) :=
  pairClass (X := level P M.A r) (Y := level Q M.A r)

structure FreePair (P Q : Base B) (r : ℕ) (X : Seq.{0}) where
  cg : IsCGWH (Block.source P Q M.A r r)
  gen : BasedMap (Block.source P Q M.A r r) (X.obj.stage (2*(r+r)))
  free : SeqFree X (2*(r+r)) ⟨_,cg⟩ gen

def Acts {P' Q' : Base B} {r : ℕ} {X Y : Seq.{0}}
    (a : FreePair M P Q r X) (b : FreePair M P' Q' r Y)
    (u : Over P P') (v : Over Q Q') (f : X ⟶ Y) : Prop :=
  ∀ x y, f.hom.level _ (a.gen (pair M P Q r x y)) =
    b.gen (pair M P' Q' r (evenMap M u r x) (evenMap M v r y))

def Back {a b : ℕ} {X Y : Seq.{0}} (i : FreePair M P Q a X)
    (j : FreePair M P Q b Y) (f : Y ⟶ X) : Prop :=
  ∀ (k : ℕ) (h : a+k = b) (t u : Times) x y,
    f.hom.level _ (j.gen (castSpace (congrArg (fun r => Block.source P Q M.A r r) h)
      (pair M P Q (a+k) (raiseBy (M.obj P) a t x k) (raiseBy (M.obj Q) a u y k)))) =
    castSpace (congrArg X.obj.stage (show 2*(a+a+k+k) = 2*(b+b) by omega))
      (up X (a+a+k) t (up X (a+a) u (i.gen (pair M P Q a x y)) k) k)

theorem leNext (n : ℕ) : (⟨n⟩ : Index) ≤ ⟨n+1⟩ := Nat.le_succ n
end OrderedSmash
open OrderedSmash

structure OrderedSmash (r : Index → ℕ) where
  increasing : StrictMono r
  pres : ∀ i, Presented (compactBase E i) (r i)
  chain : Base B → Base B → OrderedSmash.Chain
  node : ∀ P Q n, FreePair M (part E P ⟨n⟩) (part E Q ⟨n⟩) (r ⟨n⟩) ((chain P Q).node n)
  edge : ∀ P Q n, FreePair M (part E P ⟨n⟩) (part E Q ⟨n⟩) (r ⟨n+1⟩) ((chain P Q).edge n)
  forth : ∀ P Q n, Acts M (edge P Q n) (node P Q (n+1))
    (grow E P (leNext n)) (grow E Q (leNext n)) ((chain P Q).forth n)
  back : ∀ P Q n, Back M (node P Q n) (edge P Q n) ((chain P Q).back n)
  map : ∀ {P Q S T}, Over P S → Over Q T → (chain P Q ⟶ chain S T)
  onNode : ∀ {P Q S T} (u : Over P S) (v : Over Q T) n,
    Acts M (node P Q n) (node S T n) (push E u ⟨n⟩) (push E v ⟨n⟩) ((map u v).node n)
  onEdge : ∀ {P Q S T} (u : Over P S) (v : Over Q T) n,
    Acts M (edge P Q n) (edge S T n) (push E u ⟨n⟩) (push E v ⟨n⟩) ((map u v).edge n)
  identity : ∀ P Q, map (Over.id P) (Over.id Q) = 𝟙 _
  comp : ∀ {P Q S T U V} (u : Over P S) (v : Over Q T) (w : Over S U) (l : Over T V),
    map (u.thenMap w) (v.thenMap l) = map u v ≫ map w l

namespace OrderedSmash
def stableId (X : Seq.{0}) : OrderedSmash.W (𝟙 X) := by
  intro j
  change IsIso ((Sequential.stableGroupFunctor j).map (𝟙 X))
  rw [CategoryTheory.Functor.map_id]
  infer_instance

def boxes (P Q : Base B) : OrderedSmash.Chain where
  node n := (M.obj (box F (part E P ⟨n⟩) (part E Q ⟨n⟩))).E
  edge n := (M.obj (box F (part E P ⟨n⟩) (part E Q ⟨n⟩))).E
  back _ := 𝟙 _
  forth n := M.map (boxMap F (grow E P (leNext n)) (grow E Q (leNext n)))
  weak _ := stableId _

def boxesMap {S T : Base B} (u : Over P S) (v : Over Q T) :
    boxes F M E P Q ⟶ boxes F M E S T where
  node n := M.map (boxMap F (push E u ⟨n⟩) (push E v ⟨n⟩))
  edge n := M.map (boxMap F (push E u ⟨n⟩) (push E v ⟨n⟩))
  back _ := by simp [boxes]
  forth n := by
    simp only [boxes, ← M.compose]
    rfl

def Formula {r : ℕ} {X : Seq.{0}} (i : FreePair M P Q r X)
    (R : ThomRingSpec.Ring M.A) {z : C(P.X × Q.X,B.Space)}
    (d : ContinuousMap.Homotopy z (box F P Q).f)
    (e : L.obj X ⟶ M.T (box F P Q)) : Prop :=
  ∃ (a : BasedMap (Block.source P Q M.A r r) (level (target P Q z) M.A (r+r)))
    (f : X ⟶ (M.obj (target P Q z)).E),
    (∀ x y v w (hv : Supports P M.A r x v) (hw : Supports Q M.A r y w),
      ∃ h, a (pair M P Q r (ThomFunctorSpec.mk P M.A r x v hv) (ThomFunctorSpec.mk Q M.A r y w hw)) =
        ThomFunctorSpec.mk (target P Q z) M.A (r+r) (x,y) (R.mul r r v w) h) ∧
    (f.hom.level (2*(r+r))).comp i.gen =
      (castSpace ((M.obj (target P Q z)).stages (r+r)).1.symm).comp a ∧
    e ≫ M.arrow (lastFace d) = L.map f ≫ M.arrow (firstFace d)

structure Geometry {R : ThomRingSpec.Ring M.A} (c : ChartsAt F M E R)
    (X : OrderedSmash M E c.rank) where
  iso : ∀ P Q, loc.obj (X.chain P Q) ≅ loc.obj (boxes F M E P Q)
  natural : ∀ {P Q S T} (u : Over P S) (v : Over Q T),
    loc.map (X.map u v) ≫ (iso S T).hom = (iso P Q).hom ≫ loc.map (boxesMap F M E u v)
  formula : ∀ P Q n, Formula F M (X.node P Q n) R
    (restrictSum (c.path ⟨n⟩) (classify E P ⟨n⟩) (classify E Q ⟨n⟩))
    ((Spans.ev OrderedSmash.W n).map (iso P Q).hom)
end OrderedSmash

def smashGeometrySpec : Prop :=
  ∀ {B : BU} (F : BottSystem B) (M : Realization B), M.Invariance →
    ∀ E : Exhaustion B, ∃ (R : ThomRingSpec.Ring M.A) (c : ChartsAt F M E R)
      (X : OrderedSmash M E c.rank), ThomRingSpec.comparison R ∧
      ThomRingSpec.swapHomotopy R ∧ Nonempty (OrderedSmash.Geometry F M E c X)

end IndexGeometry.TOP05.ThomFunctor.Exterior
