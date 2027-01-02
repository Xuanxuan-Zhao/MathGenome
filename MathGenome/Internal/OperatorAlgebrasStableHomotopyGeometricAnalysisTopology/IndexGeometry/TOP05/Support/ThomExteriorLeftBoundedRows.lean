import Mathlib.CategoryTheory.Limits.Comma
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorLeftBoundedCorrection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftJointLifts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorLeftBoundedRows
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftNormalizedLifts
import Batteries.Tactic.OpenPrivate
open private IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DiagramComparison.Transfer.vanish_tail from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftNormalizedLifts
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec CellularFiltration
open JointGeometry.StableModels.SuspensionGeometry.Specs
open TelescopeSpec (next)
local notation "I₀" => Filtration.Index
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe v
variable {B : BU} (M : Realization B) (F : BottSystem B) (w : M.Invariance)
  [p : Preadditive H] {J : Type v} (G : J → Object B)

abbrev Witnesses := ∀ a, Witness M F w (G a).base

def entries (z : Witnesses M F w G) (i : I₀) : Values M G i.down :=
  fun a => (z a).x i

variable {a b : J} (u : Arrow (G a) (G b))

abbrev SuspMaps (a b : J) := ∀ i, (suspLayers M (G a).base).obj i ⟶ M.T (G b).base

def discrepancy (z : Witnesses M F w G) : SuspMaps M G a b :=
  fun i => (z a).y i ≫ M.arrow u.mor - suspLayerMap M u.mor u.cell i ≫ (z b).y i

def relGap (z : Witnesses M F w G) (i : I₀) : rel (layerCone M (G a).base) i ⟶ M.T (G b).base :=
  (z a).x i ≫ M.arrow u.mor - induced _ _ _ _ (layer_square M u.mor u.cell) i ≫ (z b).x i

theorem discrepancy_boundary (z : Witnesses M F w G) (i : I₀) :
    bd (layerCone M (G a).base) i ≫ discrepancy M F w G u z i =
      relGap M F w G u z i -
        advance (layerCone M (G a).base) i ≫ relGap M F w G u z (next i) := by
  have d := induced_bd ((layers (G a).base).cone M) ((layers (G b).base).cone M) (fun j => M.map (onLayer u.mor u.cell j)) (M.map u.mor) (layer_square M u.mor u.cell) i
  have c := induced_comm ((layers (G a).base).cone M) ((layers (G b).base).cone M) (fun j => M.map (onLayer u.mor u.cell j)) (M.map u.mor) (layer_square M u.mor u.cell) (layer_step M u.mor u.cell) i
  unfold discrepancy relGap suspLayerMap layerCone
  rw [Preadditive.comp_sub,← Category.assoc,(z a).diff,← Category.assoc (bd _ _),d,
    Category.assoc (induced _ _ _ _ _ _),(z b).diff,Preadditive.sub_comp,Preadditive.comp_sub,
    ← Category.assoc (induced _ _ _ _ _ _),c,Preadditive.comp_sub,Category.assoc,Category.assoc]
  abel

/-- Every solution of the arrow's Milnor equation recovers the same
discrepancy on relative cofibers, including at the initial stage. -/
theorem primitive_boundary (z : Witnesses M F w G) (t : SuspMaps M G a b)
    (ht : TelescopeSpec.delta (suspLayers M (G a).base) (M.T (G b).base) t =
      discrepancy M F w G u z) (i : I₀) :
    bd (layerCone M (G a).base) i ≫ t i = relGap M F w G u z i := by
  let c := layerCone M (G a).base
  let g : ∀ j : I₀, rel c j ⟶ M.T (G b).base := fun j => relGap M F w G u z j
  apply sub_eq_zero.mp
  refine relative_vanish c ((layers (G a).base).telescope M) (suspended M (layers (G a).base))
    (advance c) (advance_spec c) (fun j => bd c j ≫ t j - g j) ?_ i
  intro j
  have h := discrepancy_boundary M F w G u z j
  rw [← ht] at h
  change bd c j ≫ (t j - (suspLayers M (G a).base).map (TelescopeSpec.step j) ≫ t (next j)) =
    g j - advance c j ≫ g (next j) at h
  rw [Preadditive.comp_sub,← Category.assoc,← (advance_spec c j).2,Category.assoc] at h
  rw [Preadditive.comp_sub]
  rw [sub_eq_iff_eq_add.mp h]
  abel

def Extends (i : I₀) (t : (suspLayers M (G a).base).obj i ⟶ M.T (G b).base) : Prop :=
  ∃ r : (suspensionFunctor ⋙ L).obj (layerCone M (G a).base).pt ⟶ M.T (G b).base,
    (suspensionFunctor ⋙ L).map ((layerCone M (G a).base).ι.app i) ≫ r = t

theorem extends_iff (i : I₀) (t : (suspLayers M (G a).base).obj i ⟶ M.T (G b).base) :
    Extends M G (a := a) (b := b) i t ↔ bd (layerCone M (G a).base) i ≫ t = 0 :=
  (((Triangles.exactness p ((layerCone M (G a).base).ι.app i)).2.2 (M.T (G b).base)).1 t).symm

theorem gap_zero_iff (z : Witnesses M F w G) (i : I₀) :
    relGap M F w G u z i = 0 ↔
    ∃ t : SuspMaps M G a b, TelescopeSpec.delta (suspLayers M (G a).base) (M.T (G b).base) t =
      discrepancy M F w G u z ∧ Extends M G (a := a) (b := b) i (t i) := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := cellular_natural M F w u.mor u.cell (z a) (z b)
    exact ⟨t,ht,(extends_iff M G i _).mpr ((primitive_boundary M F w G u z t ht i).trans h)⟩
  · rintro ⟨t,ht,e⟩
    exact (primitive_boundary M F w G u z t ht i).symm.trans ((extends_iff M G i _).mp e)

theorem coherent_iff_extends (z : Witnesses M F w G) :
    (∀ i, Coherent M G (entries M F w G z i)) ↔
    ∀ a b (u : Arrow (G a) (G b)) i,
      Extends M G (a := a) (b := b) i (discrepancy M F w G u z i) := by
  have eq (a b) (v : Arrow (G a) (G b)) (i : I₀) :
      relGap M F w G v z i = 0 ↔
        entries M F w G z i a ≫ M.arrow v.mor =
          coneMap M v i.down ≫ entries M F w G z i b :=
    sub_eq_zero
  constructor
  · intro h a b v i
    rw [extends_iff,discrepancy_boundary,(eq a b v i).mpr (h i a b v),
      (eq a b v (next i)).mpr (h _ a b v),comp_zero,sub_self]
  · intro h i a b v
    apply (eq a b v i).mp
    refine relative_vanish (layerCone M (G a).base) ((layers (G a).base).telescope M)
      (suspended M (layers (G a).base)) (advance _) (advance_spec _)
      (relGap M F w G v z) ?_ i
    intro j
    have hj := (extends_iff M G j _).mp (h a b v j)
    rw [discrepancy_boundary] at hj
    exact (sub_eq_zero.mp hj).symm

theorem witnesses_of_lifts (x : ∀ n : ℕ, Values M G n)
    (hx : ∀ n, Lifts M F w G (x n)) :
    ∃ z : Witnesses M F w G, ∀ i : I₀, entries M F w G z i = x i.down := by
  have ex (a : J) : ∃ t : Witness M F w (G a).base, ∀ i : I₀, t.x i = x i.down a := by
    obtain ⟨y,hy,_⟩ := relative_delta (layerCone M (G a).base)
      ((layers (G a).base).telescope M) (suspended M (layers (G a).base))
      (advance _) (advance_spec _) (defect M F w (G a).base)
      (fun i => x i.down a) (fun i => hx i.down a)
    exact ⟨⟨_,y,fun i => hx i.down a,hy⟩,fun i => rfl⟩
  choose z hz using ex
  exact ⟨z,fun i => funext fun a => hz a i⟩

theorem change_representative (a : J) (z z' : Witness M F w (G a).base) :
    ∃ t : SuspMaps M G a a,
      TelescopeSpec.delta (suspLayers M (G a).base) (M.T (G a).base) t = z.y - z'.y := by
  refine (delta_test (layerCone M (G a).base) ((layers (G a).base).telescope M)
    (suspended M (layers (G a).base)) (advance _) (advance_spec _)
    (0 : M.T (G a).base ⟶ M.T (G a).base) (fun i => z.x i - z'.x i)
    ?_ (z.y - z'.y) ?_).mp rfl
  · intro i
    rw [Preadditive.comp_sub,z.lift,z'.lift,sub_self]
  · intro i
    rw [Pi.sub_apply,Preadditive.comp_sub,z.diff,z'.diff,Preadditive.comp_sub]
    abel

theorem realize_representative (a : J) (z : Witness M F w (G a).base)
    (y t : SuspMaps M G a a)
    (h : TelescopeSpec.delta (suspLayers M (G a).base) (M.T (G a).base) t = z.y - y) :
    ∃ z' : Witness M F w (G a).base, z'.y = y := by
  let c := layerCone M (G a).base
  refine ⟨⟨fun i => z.x i - bd c i ≫ t i,y,?_,?_⟩,rfl⟩
  · intro i
    have hz : inc c i ≫ bd c i ≫ t i = 0 :=
      (((Triangles.exactness p (c.ι.app i)).2.1 _).1 _).mpr ⟨t i,rfl⟩
    rw [Preadditive.comp_sub,z.lift,hz,sub_zero]
  · intro i
    have e := congrFun h i
    change t i - (suspLayers M (G a).base).map (TelescopeSpec.step i) ≫ t (next i) =
      z.y i - y i at e
    have ey : y i = z.y i - (t i - (suspLayers M (G a).base).map (TelescopeSpec.step i) ≫ t (next i)) := by rw [e,sub_sub_cancel]
    rw [ey,Preadditive.comp_sub,z.diff,Preadditive.comp_sub,← Category.assoc (bd _ _),
      ← (advance_spec c i).2,Category.assoc,Preadditive.comp_sub]
    abel

def NaturalRepresentatives (z : Witnesses M F w G) : Prop :=
  ∃ y : ∀ a, SuspMaps M G a a,
    (∀ a, ∃ t, TelescopeSpec.delta (suspLayers M (G a).base) (M.T (G a).base) t =
      (z a).y - y a) ∧
    ∀ a b (u : Arrow (G a) (G b)) i, Extends M G (a := a) (b := b) i
      (y a i ≫ M.arrow u.mor - suspLayerMap M u.mor u.cell i ≫ y b i)

theorem stages_iff_representatives (z : Witnesses M F w G) :
    (∀ n : ℕ, ∃ x : Values M G n, Coherent M G x ∧ Lifts M F w G x) ↔
      NaturalRepresentatives M F w G z := by
  constructor
  · intro h
    choose x cx lx using h
    obtain ⟨z',e⟩ := witnesses_of_lifts M F w G x lx
    exact ⟨fun a => (z' a).y,fun a => change_representative M F w G a (z a) (z' a),
      (coherent_iff_extends M F w G z').mp (fun i => by rw [e]; exact cx _)⟩
  · rintro ⟨y,hy,ey⟩
    choose t ht using hy
    choose z' e using fun a => realize_representative M F w G a (z a) (y a) (t a) (ht a)
    have co := (coherent_iff_extends M F w G z').mpr (by
      intro a b v i
      unfold discrepancy
      rw [e,e]
      exact ey a b v i)
    intro n
    exact ⟨entries M F w G z' ⟨n⟩,co ⟨n⟩,fun a => (z' a).lift ⟨n⟩⟩

open UnitDescent.Restrictions

/-- No bounded initial set of indices obstructs natural representatives,
even when all objects and arrows are imposed simultaneously. -/
theorem normalize_prefix (z : Witnesses M F w G) (N : ℕ) :
    ∃ z' : Witnesses M F w G, (∀ a, ∃ t, TelescopeSpec.delta (suspLayers M (G a).base)
        (M.T (G a).base) t = (z a).y - (z' a).y) ∧
      ∀ a (i : I₀), i.down < N → (z' a).y i = 0 := by
  have ex (a : J) : ∃ q : Witness M F w (G a).base, ∀ i : I₀, i.down < N → q.y i = 0 := by
    let D := suspLayers M (G a).base
    let Z := M.T (G a).base
    let b : ∀ i, atStage D Z i := fun i => (z a).y ⟨i⟩
    let t : SuspMaps M G a a :=
      fun i => if h : i.down ≤ N then back D Z b h 0 else 0
    let y := (z a).y - TelescopeSpec.delta D Z t
    obtain ⟨q,hq⟩ := realize_representative M F w G a (z a) y t (by
      change _ = (z a).y - ((z a).y - TelescopeSpec.delta D Z t)
      rw [sub_sub_cancel])
    refine ⟨q,?_⟩
    rintro ⟨i⟩ (hi : i+1 ≤ N)
    rw [hq]
    change b i - (t ⟨i⟩ - transition D (Nat.le_succ i) ≫ t ⟨i+1⟩) = 0
    rw [show t ⟨i⟩ = back D Z b (Nat.le_of_succ_le hi) 0 from dite_eq_left _,
        show t ⟨i+1⟩ = back D Z b hi 0 from dite_eq_left _]
    apply sub_eq_zero.mpr
    symm
    apply sub_eq_iff_eq_add.mpr
    exact Nat.decreasingInduction_succ_left (motive := fun n _ => atStage D Z n)
      (fun n _ v => b n + transition D (Nat.le_succ n) ≫ v) 0 hi _
  choose z' hz using ex
  exact ⟨z',fun a => change_representative M F w G a (z a) (z' a),hz⟩

theorem connected_reduction :
    (∀ n : ℕ, ∃ x : Values M (connectedFamily B) n, Coherent M (connectedFamily B) x ∧
      Lifts M F w (connectedFamily B) x) ↔
    ∀ z : Witnesses M F w (connectedFamily B), NaturalRepresentatives M F w (connectedFamily B) z := by
  constructor
  · exact fun h z => (stages_iff_representatives M F w _ z).mp h
  · intro h
    let z : Witnesses M F w (connectedFamily B) := fun a =>
      Classical.choice (witness_exists M F w (connectedFamily B a).base (connectedFamily B a).cell)
    exact (stages_iff_representatives M F w _ z).mpr (h z)

/-- Choose primitives separately on arrows. No compatibility of these
choices under composition is needed. -/
abbrev Primitives := ∀ a b, Arrow (G a) (G b) → SuspMaps M G a b

def Solves (z : Witnesses M F w G) (t : Primitives M G) : Prop :=
  ∀ a b (v : Arrow (G a) (G b)),
    TelescopeSpec.delta (suspLayers M (G a).base) (M.T (G b).base) (t a b v) =
      discrepancy M F w G v z

theorem primitives_exist (z : Witnesses M F w G) : ∃ t, Solves M F w G z t := by
  choose t ht using fun a b (v : Arrow (G a) (G b)) =>
    cellular_natural M F w v.mor v.cell (z a) (z b)
  exact ⟨t,ht⟩

abbrev VertexMaps (i : I₀) := ∀ a, (suspLayers M (G a).base).obj i ⟶ M.T (G a).base

def corrected (z : Witnesses M F w G) (i : I₀) (r : VertexMaps M G i) :
    Values M G i.down :=
  fun a => (z a).x i - bd (layerCone M (G a).base) i ≫ r a

theorem corrected_lifts (z : Witnesses M F w G) (i : I₀) (r : VertexMaps M G i) :
    Lifts M F w G (corrected M F w G z i r) := by
  intro a
  let c := layerCone M (G a).base
  have hz : inc c i ≫ bd c i ≫ r a = 0 :=
    (((Triangles.exactness p (c.ι.app i)).2.1 _).1 _).mpr ⟨r a,rfl⟩
  change inc c i ≫ ((z a).x i - bd c i ≫ r a) = _
  rw [Preadditive.comp_sub,(z a).lift,hz,sub_zero]

theorem corrected_coherent_iff (z : Witnesses M F w G) (t : Primitives M G)
    (ht : Solves M F w G z t) (i : I₀) (r : VertexMaps M G i) :
    Coherent M G (corrected M F w G z i r) ↔
      ∀ a b (v : Arrow (G a) (G b)), Extends M G (a := a) (b := b) i
        (t a b v i - (r a ≫ M.arrow v.mor - suspLayerMap M v.mor v.cell i ≫ r b)) := by
  unfold Coherent
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun v => ?_
  have d := induced_bd ((layers (G a).base).cone M) ((layers (G b).base).cone M)
    (fun j => M.map (onLayer v.mor v.cell j)) (M.map v.mor) (layer_square M v.mor v.cell) i
  rw [extends_iff,Preadditive.comp_sub,primitive_boundary M F w G v z _ (ht a b v),
    Preadditive.comp_sub,← Category.assoc (bd _ _) (suspLayerMap _ _ _ _)]
  unfold relGap suspLayerMap corrected coneMap layerCone
  rw [d,← sub_eq_zero]
  simp only [Preadditive.sub_comp,Preadditive.comp_sub,Category.assoc]
  constructor <;> intro h <;> rw [← h] <;> abel

/-- A fixed-stage test using only the values at that stage of arbitrary
arrow primitives. Only the vertex maps must be chosen simultaneously. -/
theorem stage_iff_extensions (z : Witnesses M F w G) (t : Primitives M G)
    (ht : Solves M F w G z t) (n : ℕ) :
    (∃ x : Values M G n, Coherent M G x ∧ Lifts M F w G x) ↔
    ∃ r : VertexMaps M G ⟨n⟩, ∀ a b (v : Arrow (G a) (G b)),
      Extends M G (a := a) (b := b) ⟨n⟩
        (t a b v ⟨n⟩ - (r a ≫ M.arrow v.mor - suspLayerMap M v.mor v.cell ⟨n⟩ ≫ r b)) := by
  constructor
  · rintro ⟨x,cx,lx⟩
    have ex (a : J) : ∃ r, bd (layerCone M (G a).base) ⟨n⟩ ≫ r =
        (z a).x ⟨n⟩ - (show rel (layerCone M (G a).base) ⟨n⟩ ⟶ M.T (G a).base from x a) := by
      apply (((Triangles.exactness p ((layerCone M (G a).base).ι.app ⟨n⟩)).2.1 _).1 _).mp
      change inc (layerCone M (G a).base) ⟨n⟩ ≫ _ = 0
      rw [Preadditive.comp_sub,(z a).lift,lx a,sub_self]
    choose r hr using ex
    refine ⟨r,(corrected_coherent_iff M F w G z t ht ⟨n⟩ r).mp ?_⟩
    have e : corrected M F w G z ⟨n⟩ r = x := by
      funext a
      unfold corrected
      rw [hr,sub_sub_cancel]
    rw [e]
    exact cx
  · rintro ⟨r,hr⟩
    exact ⟨_,(corrected_coherent_iff M F w G z t ht ⟨n⟩ r).mpr hr,
      corrected_lifts M F w G z ⟨n⟩ r⟩

namespace Correction
open Filtration UnitDescent FilteredTrace JointGeometry.StableModels.Specs
variable (z : JointFamily M F w) (j : I₀) (hj : Reedy.Covered (construction F M w).exhaustion (point B) j)
    (n : ℕ) (h : patches B n ⊆ (construction F M w).exhaustion.sets j)

def tuple : Values M G n := fun a =>
  Support.compare M (construction F M w).exhaustion j n h (G a) ≫ z.d j hj (G a).base

theorem tuple_lifts : Lifts M F w G (tuple M F w G z j hj n h) := by
  intro a
  rw [tuple,← Category.assoc,Support.compare_inc,z.lift]

/-- The same middle map works for both factorizations. -/
theorem middle {X Y : Object B} (v : Arrow X Y) :
    let k := z.d j hj X.base ≫ M.arrow v.mor -
      Support.partMap M (construction F M w).exhaustion j v ≫ z.d j hj Y.base
    (∃ s, bd (Support.partCone M (construction F M w).exhaustion X.base) j ≫ s = k) ∧
    (∃ t, t ≫ M.arrow (Filtration.inc (construction F M w).exhaustion Y.base j) = k) := by
  dsimp only
  constructor
  · apply (((Triangles.exactness p ((Support.partCone M (construction F M w).exhaustion X.base).ι.app j)).2.1 _).1 _).mp
    change RelativeTower.inc (Support.partCone M (construction F M w).exhaustion X.base) j ≫ _ = 0
    rw [Preadditive.comp_sub,← Category.assoc,z.lift,← Category.assoc,Support.partMap_inc,
      Category.assoc,z.lift,defect_natural,sub_self]
  · apply (((Triangles.exactness p (M.map (Filtration.inc (construction F M w).exhaustion Y.base j))).1 _).2 _).mp
    change _ ≫ RelativeTower.inc (Support.partCone M (construction F M w).exhaustion Y.base) j = 0
    rw [Preadditive.sub_comp,Category.assoc,← Support.partMap_inc,
      Category.assoc,sub_eq_zero]
    have eq := z.natural j hj v.mor
    exact eq

theorem factors {a b : J} (v : Arrow (G a) (G b)) :
    ∃ s t, gap M G (tuple M F w G z j hj n h) v =
        Support.throughPart M (construction F M w).exhaustion j n h (G a) ≫ s ∧
      gap M G (tuple M F w G z j hj n h) v =
        Support.compare M (construction F M w).exhaustion j n h (G a) ≫ t ≫ M.arrow (Filtration.inc (construction F M w).exhaustion (G b).base j) := by
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := middle M F w z j hj v
  have cmp : Support.compare M (construction F M w).exhaustion j n h (G a) ≫ bd (Support.partCone M (construction F M w).exhaustion (G a).base) j =
      Support.throughPart M (construction F M w).exhaustion j n h (G a) := by
    unfold Support.compare bd Support.throughPart
    rw [← L.map_comp,onCone_bd,L.map_comp]
    rfl
  refine ⟨s,t,?_,?_⟩
  · rw [← cmp,Category.assoc,hs]
    unfold gap tuple
    rw [Preadditive.comp_sub,Category.assoc,← Category.assoc (coneMap _ _ _),
      Support.compare_natural,Category.assoc]
  · rw [ht]
    unfold gap tuple
    rw [Preadditive.comp_sub,Category.assoc,← Category.assoc (coneMap _ _ _),
      Support.compare_natural,Category.assoc]


variable (x : ∀ i, Values M G i)

/-- Integral affine combinations of restrictions from the indicated tail. -/
inductive Tail (i k : ℕ) : Values M G i → Prop
  | basic (m : ℕ) (e : i ≤ m) (l : k ≤ m) : Tail i k (restrict M G e (x m))
  | combine {r s t} : Tail i k r → Tail i k s → Tail i k t → Tail i k (r - s + t)

theorem tail_lifts (hx : ∀ i, Lifts M F w G (x i)) {i k} {r : Values M G i}
    (hr : Tail M G x i k r) : Lifts M F w G r := by
  induction hr with
  | basic m e _ => exact restrict_lifts M F w G e (hx m)
  | combine _ _ _ a b c =>
    intro d
    rw [Pi.add_apply,Pi.sub_apply,Preadditive.comp_add,Preadditive.comp_sub,
      a d,b d,c d,sub_self,zero_add]

theorem tail_up {i k : ℕ} (e : i+1 ≤ k) {r : Values M G i}
    (hr : Tail M G x i k r) :
    ∃ s, Tail M G x (i+1) k s ∧ restrict M G (Nat.le_succ i) s = r := by
  induction hr with
  | basic m h l => exact ⟨_,.basic m (e.trans l) l,restrict_twice M G _ _ _⟩
  | combine _ _ _ a b c =>
    obtain ⟨r,hr,rfl⟩ := a
    obtain ⟨s,hs,rfl⟩ := b
    obtain ⟨t,ht,rfl⟩ := c
    refine ⟨_,.combine hr hs ht,?_⟩
    funext d
    simp only [restrict,Pi.add_apply,Pi.sub_apply,Preadditive.comp_add,Preadditive.comp_sub]

def Same {i} (r s : Values M G i) : Prop :=
  ∀ a b (v : Arrow (G a) (G b)), gap M G r v = gap M G s v

/-- At each fixed height only the individual generators have to be
reproduced, and only up to equality of their arrow gaps. -/
def Recurrent : Prop :=
  ∀ i : ℕ, ∃ j : ℕ, ∀ m (e : i ≤ m), j ≤ m →
    ∀ k, ∃ s, Tail M G x i k s ∧ Same M G (restrict M G e (x m)) s

theorem tail_replace {i j}
    (hj : ∀ m (e : i ≤ m), j ≤ m →
      ∀ k, ∃ s, Tail M G x i k s ∧ Same M G (restrict M G e (x m)) s)
    {r : Values M G i} (hr : Tail M G x i j r) (k : ℕ) :
    ∃ s, Tail M G x i k s ∧ Same M G r s := by
  have calcGap (r s t : Values M G i) (a b) (v : Arrow (G a) (G b)) :
      gap M G (r - s + t) v = gap M G r v - gap M G s v + gap M G t v := by
    simp only [gap,Pi.add_apply,Pi.sub_apply,Preadditive.comp_add,Preadditive.comp_sub,
      Preadditive.add_comp,Preadditive.sub_comp]
    abel
  induction hr with
  | basic m e l => exact hj m e l k
  | combine _ _ _ a b c =>
    obtain ⟨r,hr,er⟩ := a
    obtain ⟨s,hs,es⟩ := b
    obtain ⟨t,ht,et⟩ := c
    refine ⟨_,.combine hr hs ht,?_⟩
    intro d f v
    rw [calcGap,calcGap,er d f v,es d f v,et d f v]

theorem of_recurrent (hx : ∀ i, Lifts M F w G (x i)) (hr : Recurrent M G x) :
    ∃ y : ∀ n, Values M G n, (∀ n, Null M G (y n)) ∧
      ∀ n a b (v : Arrow (G a) (G b)),
        gap M G (x n - y n) v =
          gap M G (restrict M G (Nat.le_succ n) (x (n+1) - y (n+1))) v := by
  choose j hj using hr
  let R (i : ℕ) := {r // Tail M G x i (j i) r}
  have up (i : ℕ) (r : R i) :
      ∃ s : R (i+1), Same M G r.val (restrict M G (Nat.le_succ i) s.val) := by
    let k := max (i+1) (j (i+1))
    obtain ⟨t,ht,et⟩ := tail_replace M G x (hj i) r.property k
    obtain ⟨s,hs,es⟩ := tail_up M G x (le_max_left _ _) ht
    have hs' : Tail M G x (i+1) (j (i+1)) s := by
      clear es et ht
      induction hs with
      | basic m e l => exact .basic m e ((le_max_right _ _).trans l)
      | combine _ _ _ a b c => exact .combine a b c
    exact ⟨⟨s,hs'⟩,es.symm ▸ et⟩
  choose f hf using up
  let start : R 0 := ⟨_,.basic (j 0) (Nat.zero_le _) le_rfl⟩
  let r : ∀ i, R i := Nat.rec start f
  refine ⟨fun i => x i - (r i).val,?_,?_⟩
  · intro i a
    dsimp only
    rw [Pi.sub_apply,Preadditive.comp_sub,hx i a,
      tail_lifts M F w G x hx (r i).property a,sub_self]
  · intro i a b v
    rw [sub_sub_cancel,sub_sub_cancel]
    exact hf i (r i) a b v


omit p in
/-- One may search for a recurrent sequence independently of all the
prescribed joint lifts. Changes between lifts belong to the boundary kernel. -/

theorem reduce_to_recurrence
    (recurrence : ∀ (B : BU) (F : BottSystem B) (M : Realization B)
      (w : M.Invariance) [Preadditive H],
      let G := connectedFamily B
      ∃ x : ∀ n, Values M G n, (∀ n, Lifts M F w G (x n)) ∧ Recurrent M G x) :
    bounded_gap_stepsSpec := by
  intro B F M w p z G E i hi h x
  obtain ⟨q,hq,rq⟩ := recurrence B F M w
  obtain ⟨t,ht,et⟩ := of_recurrent M F w G q hq rq
  have hx (n : ℕ) : Lifts M F w G (x n) :=
    tuple_lifts M F w G z (i n) (hi n) n (h n)
  refine ⟨fun n => x n - (q n - t n),?_,?_⟩
  · intro n a
    dsimp only
    rw [Pi.sub_apply,Pi.sub_apply,Preadditive.comp_sub,Preadditive.comp_sub,
      hx n a,hq n a,ht n a,sub_zero,sub_self]
  · intro n a b v
    dsimp only
    rw [sub_sub_cancel,sub_sub_cancel]
    exact et n a b v

/-- Postcomposition by a natural family annihilating the bounded
inclusions removes all gaps, without changing the source comparison. -/
theorem postcompose (u : ∀ a, M.T (G a).base ⟶ M.T (G a).base)
    (nat : ∀ a b (v : Arrow (G a) (G b)), u a ≫ M.arrow v.mor = M.arrow v.mor ≫ u b)
    (zero : ∀ a, M.arrow (Filtration.inc (construction F M w).exhaustion (G a).base j) ≫
      u a = 0) :
    Coherent M G (i := n) (fun a => tuple M F w G z j hj n h a ≫ u a) := by
  intro a b v
  obtain ⟨_,t,_,ht⟩ := factors M F w G z j hj n h v
  have eq := congrArg (fun k => k ≫ u b) ht
  dsimp only [gap] at eq
  rw [Preadditive.sub_comp,Category.assoc,Category.assoc,Category.assoc,Category.assoc,
    zero,comp_zero,comp_zero,sub_eq_zero] at eq
  rw [Category.assoc,nat]
  exact eq

theorem post_defect :
    Coherent M G (i := n) (fun a => tuple M F w G z j hj n h a ≫ defect M F w (G a).base) := by
  apply postcompose
  · intro a b v
    exact (defect_natural M F w v.mor).symm
  intro a
  rw [← z.lift j hj,← Category.assoc]
  have e : M.arrow (Filtration.inc (construction F M w).exhaustion (G a).base j) ≫
      RelativeTower.inc (Support.partCone M (construction F M w).exhaustion (G a).base) j = 0 := by
    apply (((Triangles.exactness p (M.map (Filtration.inc (construction F M w).exhaustion
      (G a).base j))).1 _).2 _).mpr
    exact ⟨𝟙 _,Category.id_comp _⟩
  rw [e,zero_comp]

end Correction
end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.Correction
open BottSpaceSpec ThomFunctorSpec CellularFiltration Filtration UnitDescent FilteredTrace
open JointGeometry.Spectra.Specs JointGeometry.StableModels.Specs
open DiagramComparison.Transfer
open TelescopeSpec (next)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
local notation "I₀" => Filtration.Index
variable {B : BU} (M : Realization B) [p : Preadditive H]

omit p in
private theorem cone_eq {U V U' V' : ConvenientSpectrum.{0}} {f : U ⟶ V} {g : U' ⟶ V'}
    {a b : U ⟶ U'} {c d : V ⟶ V'}
    {r : f ≫ c = a ≫ g} {s : f ≫ d = b ≫ g}
    (e : a = b) (l : c = d) : onCone a c r = onCone b d s := by
  cases e
  cases l
  rfl

variable (E : Exhaustion B) (i : I₀) (n : ℕ) (h : patches B n ⊆ E.sets i)
  (X : Object B)

theorem compare_grow :
    Support.compare M E i n h X ≫ advance (Support.partCone M E X.base) i =
      Support.compare M E (next i) n (h.trans (E.mono (leOfHom (TelescopeSpec.step i)))) X := by
  unfold Support.compare advance
  rw [← L.map_comp,onCone_comp]
  apply congrArg L.map
  apply cone_eq
  · change M.map _ ≫ M.map (grow E X.base (leOfHom (TelescopeSpec.step i))) = _
    rw [← M.compose]
    rfl
  · exact Category.id_comp _

theorem compare_layer (h' : patches B (n+1) ⊆ E.sets i) :
    (seq M X).map (homOfLE (Nat.le_succ n)) ≫ Support.compare M E i (n+1) h' X =
      Support.compare M E i n h X := by
  rw [seq_step]
  unfold Support.compare advance
  rw [← L.map_comp,onCone_comp]
  apply congrArg L.map
  apply cone_eq
  · change M.map ((layers X.base).step (leOfHom (TelescopeSpec.step ⟨n⟩))) ≫ M.map _ = _
    rw [← M.compose]
    rfl
  · exact Category.id_comp _

variable {M} {F : BottSystem B} {w : M.Invariance} {z : JointFamily M F w}
    (hz : Computes M F w z)
local notation "C₀" => construction F M w
include hz

/-- After projection off any larger part the tuple agrees with the
canonical relative action computed directly there. -/
theorem project_later (hi : Reedy.Covered (construction F M w).exhaustion (point B) i)
    (hn : patches B n ⊆ (construction F M w).exhaustion.sets i)
    (k : ℕ) (e : i.down ≤ k) :
    Support.compare M (C₀).exhaustion i n hn X ≫ z.d i hi X.base ≫ projectTo M F w ⟨k⟩ X.base =
      DiagramComparison.Transfer.projected M F w ⟨k⟩
        (fun x => (C₀).exhaustion.mono (show i ≤ ⟨k⟩ from e) (hi x))
        n (hn.trans ((C₀).exhaustion.mono (show i ≤ ⟨k⟩ from e))) X := by
  induction k,e using Nat.le_induction with
  | base =>
    change _ ≫ z.d i hi X.base ≫ projectTo M F w i X.base = _
    rw [hz]
    rfl
  | succ k e ih =>
    let a := Support.partCone M (C₀).exhaustion X.base
    have hk : Reedy.Covered (C₀).exhaustion (point B) ⟨k⟩ :=
      fun x => (C₀).exhaustion.mono (show i ≤ ⟨k⟩ from e) (hi x)
    have hk' : Reedy.Covered (C₀).exhaustion (point B) (next ⟨k⟩) :=
      fun x => (C₀).exhaustion.mono (leOfHom (TelescopeSpec.step ⟨k⟩)) (hk x)
    have q : projectTo M F w ⟨k+1⟩ X.base =
        projectTo M F w ⟨k⟩ X.base ≫ advance a ⟨k⟩ := (advance_spec a ⟨k⟩).1.symm
    rw [q,← Category.assoc (z.d _ _ _),← Category.assoc,ih]
    unfold DiagramComparison.Transfer.projected
    rw [Category.assoc,← relativeDefect_step ⟨k⟩ X.base M F w hk hk',
      ← Category.assoc,compare_grow]
    rfl

universe v
variable {J : Type v} (G : J → Object B)
    (l : ℕ → I₀)
    (hl : ∀ n, Reedy.Covered (construction F M w).exhaustion (point B) (l n))
    (hp : ∀ n, patches B n ⊆ (construction F M w).exhaustion.sets (l n))

theorem adjacent (a : J) (k : I₀) (e : l n ≤ k) (e' : l (n+1) ≤ k) :
    let x := fun m => tuple M F w G z (l m) (hl m) m (hp m)
    SupportedMap M (C₀).exhaustion k (G a).base
      ((x n - restrict M G (Nat.le_succ n) (x (n+1))) a) := by
  dsimp only
  rw [supported_iff M F w _ _ _]
  simp only [tuple,restrict,Pi.sub_apply,Preadditive.sub_comp,Category.assoc]
  rw [project_later (l n) n (G a) hz (hl n) (hp n) k.down e,
    project_later (l (n+1)) (n+1) (G a) hz (hl (n+1)) (hp (n+1)) k.down e']
  unfold DiagramComparison.Transfer.projected
  rw [← Category.assoc,compare_layer M (C₀).exhaustion k n
    ((hp n).trans ((C₀).exhaustion.mono e)) (G a) ((hp (n+1)).trans ((C₀).exhaustion.mono e')),
    sub_self]

omit hz in
include hl in
/-- Replace the prescribed tuples by lifts whose arrow and stage errors
have bounded targets. No nesting of the supplied indices is required. -/
theorem normalize (q : ∀ j, Values M G j) (hq : ∀ j, Lifts M F w G (q j)) :
    ∃ y : ∀ j, Values M G j, (∀ j, Null M G (y j)) ∧
      let x := fun j => q j - y j
      (∀ j, Lifts M F w G (x j)) ∧
      (∀ j a (E : Exhaustion B), ∃ t, x j a = t ≫ M.arrow (fold E (G a).base)) ∧
      (∀ j a b (v : Arrow (G a) (G b)), ∃ s t,
        gap M G (x j) v = Support.throughPart M (C₀).exhaustion (l j) j (hp j) (G a) ≫ s ∧
        gap M G (x j) v = Support.compare M (C₀).exhaustion (l j) j (hp j) (G a) ≫ t ≫
          M.arrow (Filtration.inc (C₀).exhaustion (G b).base (l j))) ∧
      ∀ j a, SupportedMap M (C₀).exhaustion (max (l j) (l (j+1))) (G a).base
        ((x j - restrict M G (Nat.le_succ j) (x (j+1))) a) := by
  obtain ⟨z,hz⟩ := has_computing_family M F w
  let x := fun j => tuple M F w G z (l j) (hl j) j (hp j)
  have hx (j) : Lifts M F w G (x j) := tuple_lifts M F w G z _ _ _ _
  refine ⟨fun j => q j - x j,?_,?_⟩
  · intro j a
    dsimp only
    rw [Pi.sub_apply,Preadditive.comp_sub,hq j a,hx j a,sub_self]
  simp only [sub_sub_cancel]
  refine ⟨hx,?_,?_,?_⟩
  · intro j a E
    obtain ⟨t,ht⟩ := lift_fold (l j) (G a).base (hl j) hz E
    refine ⟨Support.compare M (C₀).exhaustion (l j) j (hp j) (G a) ≫ t,?_⟩
    rw [Category.assoc,ht]
    rfl
  · intro j a b v
    exact factors M F w G z (l j) (hl j) j (hp j) v
  · intro j a
    exact adjacent j hz G l hl hp a _ (le_max_left _ _) (le_max_right _ _)

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.Correction

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.Correction
open BottSpaceSpec ThomFunctorSpec CellularFiltration Filtration UnitDescent
open JointGeometry.Spectra.Specs JointGeometry.StableModels.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
open TelescopeSpec (next)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
local notation "I₀" => Filtration.Index

variable {B : BU} (M : Realization B) [p : Preadditive H] (X : Object B)

private def indexDown : I₀ ⥤ ℕ :=
  (show Monotone (ULift.down : I₀ → ℕ) from fun _ _ h => h).functor

/-- Every telescope of the relative tower has zero total object. -/
theorem relative_total_zero (c : Cocone (indexDown ⋙ seq M X))
    (hc : TelescopeSpec.Tel _ c) : IsIso (0 : c.pt ⟶ c.pt) := by
  have hv : ∀ i, c.ι.app i = 0 := by
    apply relative_vanish (layerCone M X.base) ((layers X.base).telescope M)
      (suspended M (layers X.base)) (advance _) (advance_spec _)
    intro i
    rw [← seq_step M X i.down]
    exact c.w (TelescopeSpec.step i)
  apply Telescope.detect
  intro j
  obtain ⟨h⟩ := Telescope.piColimit hc j
  have e : (Triangles.P j).map (0 : c.pt ⟶ c.pt) = 𝟙 _ := by
    apply h.hom_ext
    intro i
    change (Triangles.P j).map (c.ι.app i) ≫ _ = (Triangles.P j).map (c.ι.app i) ≫ _
    erw [Category.comp_id,← Functor.map_comp,hv,zero_comp]
  rw [e]
  infer_instance

/-- Arbitrary relative difference data admit a unique primitive.
No condition on the target spectrum is used. -/
theorem relative_primitive {Z : H} (t : ∀ n, (seq M X).obj n ⟶ Z) :
    ∃! x : ∀ n, (seq M X).obj n ⟶ Z, ∀ n,
      x n - (seq M X).map (homOfLE (Nat.le_succ n)) ≫ x (n+1) = t n := by
  let D := indexDown ⋙ seq M X
  obtain ⟨c,hc⟩ := Telescope.existence D
  have := relative_total_zero M X c hc
  obtain ⟨S,hS,_⟩ := Triangles.suspensionEquivalence.{0}
  obtain ⟨l,inj,_⟩ := Telescope.milnor S hS D c hc Z
  let b : ∀ i, D.obj i ⟶ Z := fun i => t i.down
  have mem : b ∈ (TelescopeSpec.delta D Z).range := by
    rw [← QuotientAddGroup.eq_zero_iff]
    apply inj
    rw [← cancel_epi (0 : c.pt ⟶ c.pt),zero_comp,zero_comp]
  obtain ⟨x,hx⟩ := mem
  let r : ∀ n, (seq M X).obj n ⟶ Z := fun n => x ⟨n⟩
  have hr (n) : r n - (seq M X).map (homOfLE (Nat.le_succ n)) ≫ r (n+1) = t n :=
    congrFun hx ⟨n⟩
  refine ⟨r,hr,?_⟩
  intro y hy
  have hv := relative_vanish (layerCone M X.base) ((layers X.base).telescope M)
    (suspended M (layers X.base)) (advance _) (advance_spec _)
    (fun i => y i.down - r i.down) (by
      rintro ⟨n⟩
      change advance _ ⟨n⟩ ≫ (y (n+1) - r (n+1)) = y n - r n
      rw [← seq_step M X n,Preadditive.comp_sub,sub_eq_iff_eq_add.mp (hy n),
        sub_eq_iff_eq_add.mp (hr n)]
      abel)
  exact funext fun n => sub_eq_zero.mp (hv ⟨n⟩)

abbrev Terms (Z : H) := ∀ n, (seq M X).obj n ⟶ Z
variable {Z W : H}

def difference (r : Terms M X Z) : Terms M X Z :=
  fun n => r n - (seq M X).map (homOfLE (Nat.le_succ n)) ≫ r (n+1)

def primitive (t : Terms M X Z) : Terms M X Z :=
  (relative_primitive M X t).choose

theorem difference_primitive (t : Terms M X Z) : difference M X (primitive M X t) = t :=
  funext (relative_primitive M X t).choose_spec.1

theorem primitive_eq (t r : Terms M X Z) (e : difference M X r = t) :
    primitive M X t = r :=
  ((relative_primitive M X t).choose_spec.2 r (congrFun e)).symm

theorem primitive_post (t : Terms M X Z) (u : Z ⟶ W) :
    primitive M X (fun i => t i ≫ u) = fun i => primitive M X t i ≫ u := by
  apply primitive_eq
  funext n
  have e := congrFun (difference_primitive M X t) n
  unfold difference at *
  rw [← Category.assoc _ (primitive _ _ _ _),← Preadditive.sub_comp,e]

theorem primitive_sub (t s : Terms M X Z) :
    primitive M X (t - s) = primitive M X t - primitive M X s := by
  apply primitive_eq
  have e (a b : Terms M X Z) :
      difference M X (a - b) = difference M X a - difference M X b := by
    funext n
    simp only [difference,Pi.sub_apply,Preadditive.comp_sub]
    abel
  rw [e,difference_primitive,difference_primitive]

/-- The obstruction is evaluated at just the initial projection. -/
def total (t : Terms M X Z) : M.T X.base ⟶ Z :=
  inc (layerCone M X.base) ⟨0⟩ ≫ primitive M X t 0

theorem total_at (t : Terms M X Z)
    (ht : ∀ n, inc (layerCone M X.base) ⟨n⟩ ≫ t n = 0) (n : ℕ) :
    inc (layerCone M X.base) ⟨n⟩ ≫ primitive M X t n = total M X t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ht n
    rw [← congrFun (difference_primitive M X t) n,difference,Preadditive.comp_sub,
      ih,← Category.assoc,seq_inc,sub_eq_zero] at h
    exact h.symm

theorem total_sub (t s : Terms M X Z) :
    total M X (t - s) = total M X t - total M X s := by
  rw [total,primitive_sub,Pi.sub_apply,Preadditive.comp_sub]
  rfl

theorem total_post (t : Terms M X Z) (u : Z ⟶ W) :
    total M X (fun i => t i ≫ u) = total M X t ≫ u := by
  rw [total,primitive_post,total,Category.assoc]

universe v
variable {J : Type v} (G : J → Object B) (F : BottSystem B) (w : M.Invariance)

abbrev Rows := ∀ n, Values M G n

def diff (x : Rows M G) : Rows M G :=
  fun n => x n - restrict M G (Nat.le_succ n) (x (n+1))

def integrate (t : Rows M G) : Rows M G :=
  fun n a => primitive M (G a) (fun j => t j a) n

def value (t : Rows M G) (a : J) : M.T (G a).base ⟶ M.T (G a).base :=
  total M (G a) (fun j => t j a)

theorem diff_integrate (t : Rows M G) : diff M G (integrate M G t) = t := by
  funext n a
  exact congrFun (difference_primitive M (G a) (fun j => t j a)) n

theorem value_diff (x : Rows M G) (a : J) :
    value M G (diff M G x) a = inc (layerCone M (G a).base) ⟨0⟩ ≫ x 0 a := by
  change total M (G a) (difference M (G a) (fun j => x j a)) = _
  rw [total,primitive_eq _ _ _ (fun j => x j a) rfl]

theorem diff_null (x : Rows M G) (hx : ∀ i, Lifts M F w G (x i)) (i : ℕ) :
    Null M G (diff M G x i) := by
  intro a
  rw [diff,Pi.sub_apply,Preadditive.comp_sub,hx i a,
    restrict_lifts M F w G (Nat.le_succ i) (hx _) a,sub_self]

theorem integrated_lifts (t : Rows M G) (ht : ∀ n, Null M G (t n))
    (hv : ∀ a, value M G t a = defect M F w (G a).base) (n : ℕ) :
    Lifts M F w G (integrate M G t n) := by
  intro a
  exact (total_at M (G a) (fun j => t j a) (fun j => ht j a) n).trans (hv a)

theorem same_iff (x : Rows M G) (i : ℕ) :
    Same M G (x i) (restrict M G (Nat.le_succ i) (x (i+1))) ↔
      Coherent M G (diff M G x i) := by
  unfold Same Coherent
  apply forall_congr'
  intro a
  apply forall_congr'
  intro b
  apply forall_congr'
  intro u
  rw [gap,gap,diff,Pi.sub_apply,Pi.sub_apply,Preadditive.sub_comp,Preadditive.comp_sub]
  constructor <;> intro e <;> rw [sub_eq_iff_eq_add.mp e] <;> abel

/-- The terms can be chosen independently at each height, with no adjacent
equalities required. Their values on the total spectra must be prescribed. -/
def Represents (t : Rows M G) : Prop :=
  (∀ n, Null M G (t n)) ∧ ∀ a, value M G t a = defect M F w (G a).base

theorem correction_iff (x : Rows M G) (hx : ∀ n, Lifts M F w G (x n)) :
    (∃ y : Rows M G, (∀ n, Null M G (y n)) ∧
      ∀ n, Same M G (x n - y n) (restrict M G (Nat.le_succ n) (x (n+1) - y (n+1)))) ↔
    ∃ t : Rows M G, Represents M G F w t ∧ ∀ n, Coherent M G (t n) := by
  constructor
  · rintro ⟨y,hy,he⟩
    have l (i) : Lifts M F w G ((x-y) i) := by
      intro a
      rw [Pi.sub_apply,Pi.sub_apply,Preadditive.comp_sub,hx i a,hy i a,sub_zero]
    refine ⟨diff M G (x-y),⟨diff_null M G F w _ l,?_⟩,fun i =>
      (same_iff M G (x-y) i).mp (he i)⟩
    exact fun a => (value_diff M G (x-y) a).trans (l 0 a)
  · rintro ⟨t,⟨ht,hv⟩,hc⟩
    let r := integrate M G t
    refine ⟨x-r,?_,?_⟩
    · intro i a
      rw [Pi.sub_apply,Pi.sub_apply,Preadditive.comp_sub,hx i a]
      exact sub_eq_zero.mpr (integrated_lifts M G F w t ht hv i a).symm
    · intro i
      rw [Pi.sub_apply,Pi.sub_apply,sub_sub_cancel,sub_sub_cancel]
      apply (same_iff M G r i).mpr
      unfold r
      rw [diff_integrate]
      exact hc i

open DiagramComparison.Transfer FilteredTrace

/-- The fixed comparison gives a representative whose terms land in
specified bounded parts, including for nonmonotone index choices. -/
theorem bounded_representation (l : ℕ → I₀)
    (hl : ∀ n, Reedy.Covered (construction F M w).exhaustion (point B) (l n))
    (hp : ∀ n, patches B n ⊆ (construction F M w).exhaustion.sets (l n)) :
    ∃ t : Rows M G, Represents M G F w t ∧
      ∀ n a, SupportedMap M (construction F M w).exhaustion (max (l n) (l (n+1)))
        (G a).base (t n a) := by
  obtain ⟨z,hz⟩ := has_computing_family M F w
  let x := fun n => tuple M F w G z (l n) (hl n) n (hp n)
  have hx (n) : Lifts M F w G (x n) := tuple_lifts M F w G z _ _ _ _
  exact ⟨diff M G x,⟨diff_null M G F w x hx,fun a => (value_diff M G x a).trans (hx 0 a)⟩,
    fun n a => adjacent n hz G l hl hp a _ (le_max_left _ _) (le_max_right _ _)⟩


omit p in
/-- Exact criterion with the original quantifiers. The common value is fixed
independently of the prescribed family, even though its representation
can use the pairing and all of its choices. -/
theorem representation_iff :
    bounded_gap_stepsSpec ↔
      ∀ (B : BU) (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H],
        let G := connectedFamily B
        ∃ t : Rows M G, Represents M G F w t ∧ ∀ n, Coherent M G (t n) := by
  constructor
  · intro h B F M w p G
    obtain ⟨z⟩ := joint_lifts B F M w
    let E := (construction F M w).exhaustion
    have ex (n) : ∃ j, Reedy.Covered E (point B) j ∧ patches B n ⊆ E.sets j := by
      obtain ⟨j,hj⟩ := E.captures _ ((compact_patches B n).union
        (isCompact_singleton (x := B.pt)))
      exact ⟨j,fun _ => hj (.inr (Set.mem_singleton _)),fun _ e => hj (.inl e)⟩
    choose i hi hp using ex
    let x : Rows M G := fun n => tuple M F w G z (i n) (hi n) n (hp n)
    exact (correction_iff M G F w x (fun n => tuple_lifts M F w G z _ _ _ _)).mp
      (h B F M w z i hi hp)
  · intro h B F M w p z G E i hi hp x
    exact (correction_iff M G F w x (fun n => tuple_lifts M F w G z (i n) (hi n) n (hp n))).mpr
      (h B F M w)

/-- A variation that disappears on each fixed source stage after a
possibly stage-dependent cutoff contributes zero to the total. -/
theorem locally_finite_zero (t : Terms M X Z)
    (hn : ∀ i, inc (layerCone M X.base) ⟨i⟩ ≫ t i = 0)
    (hf : ∀ i, ∃ k, ∀ j (h : i ≤ j), k ≤ j →
      (seq M X).map (homOfLE h) ≫ t j = 0) : total M X t = 0 := by
  let r := primitive M X t
  have step (j) : r j - (seq M X).map (homOfLE (Nat.le_succ j)) ≫ r (j+1) = t j :=
    congrFun (difference_primitive M X t) j
  choose k hk using hf
  have stable (i j) (e : i ≤ j) (l : k i ≤ j) (m : ℕ) (a : j ≤ m) :
      (seq M X).map (homOfLE e) ≫ r j =
        (seq M X).map (homOfLE (e.trans a)) ≫ r m := by
    induction m,a using Nat.le_induction with
    | base => rfl
    | succ m a ih =>
      have h := hk i m (e.trans a) (l.trans a)
      rw [← step m,Preadditive.comp_sub,← Category.assoc,← Functor.map_comp,sub_eq_zero] at h
      exact ih.trans h
  let m (i : ℕ) := max i (k i)
  have em (i) : i ≤ m i := le_max_left _ _
  have lm (i) : k i ≤ m i := le_max_right _ _
  let s (i) := (seq M X).map (homOfLE (em i)) ≫ r (m i)
  have hs (i) : advance (layerCone M X.base) ⟨i⟩ ≫ s (i+1) = s i := by
    let j := max (m i) (m (i+1))
    unfold s
    rw [← seq_step M X i,stable (i+1) _ (em (i+1)) (lm (i+1)) j (le_max_right _ _),
      stable i _ (em i) (lm i) j (le_max_left _ _),← Category.assoc,← Functor.map_comp]
    rfl
  have hv := relative_vanish (layerCone M X.base) ((layers X.base).telescope M)
    (suspended M (layers X.base)) (advance _) (advance_spec _)
    (fun i => s i.down) (fun i => hs i.down) ⟨0⟩
  have e := total_at M X t hn (m 0)
  change s 0 = 0 at hv
  unfold s at hv
  rw [← e,← seq_inc M X (em 0),Category.assoc,hv,comp_zero]


/-- Restriction may discard different finite prefixes for different
vertices. The discarded terms need not be coherent. -/
theorem represents_of_eventual (t u : Rows M G) (ht : Represents M G F w t)
    (hu : ∀ n, Null M G (u n))
    (e : ∀ a i, ∃ k, ∀ j (h : i ≤ j), k ≤ j →
      restrict M G h (t j) a = restrict M G h (u j) a) :
    Represents M G F w u := by
  refine ⟨hu,fun a => ?_⟩
  let r : Terms M (G a) (M.T (G a).base) := fun j => t j a
  let s : Terms M (G a) (M.T (G a).base) := fun j => u j a
  have eq : total M (G a) (r-s) = 0 := by
    apply locally_finite_zero
    · intro j
      unfold r s
      rw [Pi.sub_apply,Preadditive.comp_sub,ht.1 j a,hu j a,sub_self]
    · intro i
      obtain ⟨k,hk⟩ := e a i
      refine ⟨k,fun j h l => ?_⟩
      rw [Pi.sub_apply,Preadditive.comp_sub,sub_eq_zero]
      exact hk j h l
  rw [total_sub,sub_eq_zero] at eq
  exact eq.symm.trans (ht.2 a)

/-- Lift the entire primitive through one disjoint union. Each successive
difference then lands in just one summand. -/
def slot (E : Exhaustion B) (P : Base B) (k : I₀) :
    ThomFunctorSpec.Over (part E P k) (family E P) :=
  ⟨⟨fun x => ⟨k,x⟩,continuous_sigmaMk (σ := fun j => (part E P j).X) (i := k)⟩,fun _ => rfl⟩

theorem separate (E : Exhaustion B) (t : Terms M X (M.T X.base)) (k : ℕ → I₀)
    (h : ∀ n, SupportedMap M E (k n) X.base (t n)) :
    ∃ r : Terms M X (M.T (family E X.base)),
      (∀ n, r n ≫ M.arrow (fold E X.base) = primitive M X t n) ∧
      (∀ n, ∃ u, difference M X r n = u ≫ M.arrow (slot E X.base (k n))) ∧
      (∀ (Y : H) (v : M.T (family E X.base) ⟶ Y) (m : ℕ),
        (∀ n, m ≤ n → M.arrow (slot E X.base (k n)) ≫ v = 0) → r m ≫ v = 0) := by
  choose s hs using h
  let b : Terms M X (M.T (family E X.base)) :=
    fun n => s n ≫ M.arrow (slot E X.base (k n))
  have hb : (fun n => b n ≫ M.arrow (fold E X.base)) = t := by
    funext n
    unfold b
    rw [Category.assoc,Realization.arrow,Realization.arrow,← L.map_comp,← M.compose]
    exact hs n
  refine ⟨primitive M X b,?_,?_,?_⟩
  · intro n
    exact congrFun ((primitive_post M X b (M.arrow (fold E X.base))).symm.trans
      (congrArg (primitive M X) hb)) n
  · intro n
    rw [difference_primitive]
    exact ⟨s n,rfl⟩
  intro Y v m hv
  let r : Terms M X Y := fun j => primitive M X b j ≫ v
  have hr (j : ℕ) (l : m ≤ j) :
      (seq M X).map (homOfLE (Nat.le_succ j)) ≫ r (j+1) = r j := by
    have e := congrFun (difference_primitive M X b) j
    have d := congrArg (fun f => f ≫ v) e
    unfold difference b at d
    rw [Preadditive.sub_comp,Category.assoc,Category.assoc,hv j l,comp_zero,sub_eq_zero] at d
    exact d.symm
  let a := layerCone M X.base
  exact IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DiagramComparison.Transfer.vanish_tail (advance a)
    (relative_vanish a ((layers X.base).telescope M) (suspended M (layers X.base))
      (advance a) (advance_spec a)) m (fun i _ => r i.down)
      (fun i e => by rw [← seq_step M X i.down]; exact hr i.down e) ⟨m⟩ le_rfl

/-- The stage corrections may be sought after separately placing every
difference in the indicated summand. Only their folded values matter. -/
theorem lifted_rows (l : ℕ → I₀)
    (hl : ∀ n, Reedy.Covered (construction F M w).exhaustion (point B) (l n))
    (hp : ∀ n, patches B n ⊆ (construction F M w).exhaustion.sets (l n)) :
    let E := (construction F M w).exhaustion
    let k := fun n => max (l n) (l (n+1))
    ∃ r : ∀ a, Terms M (G a) (M.T (family E (G a).base)),
      (∀ n a, ∃ u, difference M (G a) (r a) n = u ≫ M.arrow (slot E (G a).base (k n))) ∧
      (∀ a (Y : H) (v : M.T (family E (G a).base) ⟶ Y) (m : ℕ),
        (∀ n, m ≤ n → M.arrow (slot E (G a).base (k n)) ≫ v = 0) → r a m ≫ v = 0) ∧
      (∀ n, Lifts M F w G (fun a => r a n ≫ M.arrow (fold E (G a).base)) (i := n)) ∧
      Represents M G F w (fun n a =>
        difference M (G a) (r a) n ≫ M.arrow (fold E (G a).base)) := by
  intro E k
  obtain ⟨t,ht,hb⟩ := bounded_representation M G F w l hl hp
  choose r hr dr tr using fun a => separate M (G a) E (fun n => t n a) k (fun n => hb n a)
  refine ⟨r,fun n a => dr a n,tr,?_,?_⟩
  · intro n a
    dsimp only
    rw [hr]
    exact integrated_lifts M G F w t ht.1 ht.2 n a
  · have e : (fun n a => difference M (G a) (r a) n ≫ M.arrow (fold E (G a).base)) = t := by
      funext n a
      rw [difference,Preadditive.sub_comp,Category.assoc,hr,hr]
      exact congrFun (difference_primitive M (G a) (fun j => t j a)) n
    rw [e]
    exact ht

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.Correction

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec CellularFiltration Filtration UnitDescent FilteredTrace
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open TelescopeSpec (next)
open Correction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
local notation "I₀" => Filtration.Index
variable {B : BU} {F : BottSystem B} {M : Realization B} {w : M.Invariance}
  [p : Preadditive H] {z : JointFamily M F w}

/-- Accumulate the successive errors at a fixed source layer, transporting
the previous error along the inclusion of parts at each step. -/
private theorem bounded_vertical (hz : NormalizedFamily z) (X : Object B) (n : ℕ)
    (i : I₀) (hi : Reedy.Covered (construction F M w).exhaustion (point B) i) (hp : patches B n ⊆ (construction F M w).exhaustion.sets i)
    (k : ℕ) (e : i.down ≤ k) :
    ∃ s : (seq M X).obj n ⟶ M.T (part (construction F M w).exhaustion X.base ⟨k⟩),
      RelativeTower.inc (layerCone M X.base) ⟨n⟩ ≫ s = 0 ∧
      Support.compare M (construction F M w).exhaustion i n hp X ≫ z.d i hi X.base -
        Support.compare M (construction F M w).exhaustion ⟨k⟩ n (hp.trans (((construction F M w).exhaustion).mono (show i ≤ ⟨k⟩ from e))) X ≫
          z.d ⟨k⟩ (fun x => ((construction F M w).exhaustion).mono (show i ≤ ⟨k⟩ from e) (hi x)) X.base =
        s ≫ M.arrow (Filtration.inc (construction F M w).exhaustion X.base ⟨k⟩) := by
  induction k,e using Nat.le_induction with
  | base =>
    refine ⟨0,comp_zero,?_⟩
    rw [zero_comp]
    exact sub_self _
  | succ k e ih =>
    obtain ⟨s,hs,ds⟩ := ih
    let j : I₀ := ⟨k⟩
    let u := grow (construction F M w).exhaustion X.base (leOfHom (TelescopeSpec.step j))
    have hu : M.arrow u ≫ M.arrow (Filtration.inc (construction F M w).exhaustion X.base (next j)) =
        M.arrow (Filtration.inc (construction F M w).exhaustion X.base j) := by
      unfold Realization.arrow
      rw [← L.map_comp,← M.compose]
      rfl
    have hj : Reedy.Covered (construction F M w).exhaustion (point B) j :=
      fun x => ((construction F M w).exhaustion).mono (show i ≤ j from e) (hi x)
    have hj' : Reedy.Covered (construction F M w).exhaustion (point B) (next j) :=
      fun x => ((construction F M w).exhaustion).mono (leOfHom (TelescopeSpec.step j)) (hj x)
    have h := hp.trans (((construction F M w).exhaustion).mono (show i ≤ j from e))
    let c := Support.partCone M (construction F M w).exhaustion X.base
    obtain ⟨t,ht⟩ := hz.1 j hj hj' X.base
    have ht0 : RelativeTower.inc c j ≫ bd c j ≫ t = 0 :=
      (((Triangles.exactness p (c.ι.app j)).2.1 _).1 _).mpr ⟨t,rfl⟩
    refine ⟨s ≫ M.arrow u + Support.compare M (construction F M w).exhaustion j n h X ≫ bd c j ≫ t,?_,?_⟩
    · rw [Preadditive.comp_add,← Category.assoc,hs,zero_comp,← Category.assoc,
        Support.compare_inc,ht0,add_zero]
    · have step := congrArg (fun f => Support.compare M (construction F M w).exhaustion j n h X ≫ f) ht
      rw [Preadditive.comp_sub,← Category.assoc,compare_grow] at step
      erw [Preadditive.add_comp,Category.assoc,hu,Category.assoc,Category.assoc,
        ← step,← ds,sub_add_sub_cancel]
      rfl

omit p in
theorem bounded_null_rows (B : BU) (F : BottSystem B) (M : Realization B)
    (w : M.Invariance) [Preadditive H] :
    let G := connectedFamily B
    let E := (construction F M w).exhaustion
    ∃ (z : JointFamily M F w) (l : ℕ → Filtration.Index)
      (hl : ∀ n, Reedy.Covered E (point B) (l n)) (hp : ∀ n, patches B n ⊆ E.sets (l n)),
      let x : ∀ n, Values M G n := fun n a =>
        Support.compare M E (l n) n (hp n) (G a) ≫ z.d (l n) (hl n) (G a).base
      NormalizedFamily z ∧ Monotone l ∧ (∀ n, Lifts M F w G (x n)) ∧
      (∃ s : ∀ n a, (seq M (G a)).obj n ⟶ M.T (part E (G a).base (l (n+1))),
        ∀ n a, RelativeTower.inc (layerCone M (G a).base) ⟨n⟩ ≫ s n a = 0 ∧
          (x n - restrict M G (Nat.le_succ n) (x (n+1))) a =
            s n a ≫ M.arrow (Filtration.inc E (G a).base (l (n+1)))) ∧
      ∀ n a b (v : Arrow (G a) (G b)), ∃ r,
        gap M G (x n) v = bd (layerCone M (G a).base) ⟨n⟩ ≫
          (suspensionFunctor ⋙ L).map (M.map (Support.fromLayer E (l n) n (hp n) (G a))) ≫
          r ≫ M.arrow (Filtration.inc E (G b).base (l n)) := by
  intro G E
  obtain ⟨z,hz⟩ := normalized_joint_lifts B F M w
  have ex (n : ℕ) : ∃ j, Reedy.Covered E (point B) j ∧ patches B n ⊆ E.sets j := by
    obtain ⟨j,hj⟩ := E.captures _ ((compact_patches B n).union
      (isCompact_singleton (x := B.pt)))
    exact ⟨j,fun _ => hj (.inr (Set.mem_singleton _)),fun _ e => hj (.inl e)⟩
  choose i hi h using ex
  let l : ℕ → I₀ := Nat.rec (i 0) (fun n k => max k (i (n+1)))
  have le (n) : i n ≤ l n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right (l n) _
  have mono : Monotone l := monotone_nat_of_le_succ fun n => le_max_left (l n) (i (n+1))
  have hl (n) : Reedy.Covered E (point B) (l n) := fun x => E.mono (le n) (hi n x)
  have hp (n) : patches B n ⊆ E.sets (l n) := (h n).trans (E.mono (le n))
  refine ⟨z,l,hl,hp,hz,mono,fun n => tuple_lifts M F w G z (l n) (hl n) n (hp n),?_,?_⟩
  · have adj (n : ℕ) (a) := bounded_vertical hz (G a) n (l n) (hl n) (hp n)
      (l (n+1)).down (mono (Nat.le_succ n))
    choose s hs ds using adj
    refine ⟨s,fun n a => ⟨hs n a,?_⟩⟩
    simp only [Pi.sub_apply,restrict]
    rw [← Category.assoc,compare_layer M E (l (n+1)) n
      ((hp n).trans (E.mono (mono (Nat.le_succ n)))) (G a) (hp (n+1))]
    exact ds n a
  · intro n a b v
    obtain ⟨r,hr⟩ := hz.2 (l n) (hl n) v.mor
    refine ⟨r,?_⟩
    have eq := congrArg (fun f => Support.compare M E (l n) n (hp n) (G a) ≫ f) hr
    rw [Preadditive.comp_sub,← Category.assoc,← Category.assoc,
      ← Category.assoc] at eq
    have cmp : Support.compare M E (l n) n (hp n) (G a) ≫
        bd (Support.partCone M E (G a).base) (l n) =
        Support.throughPart M E (l n) n (hp n) (G a) := by
      unfold Support.compare bd Support.throughPart
      rw [← L.map_comp,onCone_bd,L.map_comp]
      rfl
    rw [cmp,Support.throughPart,Category.assoc (bd _ _)] at eq
    unfold gap
    rw [← Category.assoc (coneMap M v n),Support.compare_natural]
    exact eq

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
