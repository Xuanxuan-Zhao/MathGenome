import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HObChange
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HObClosed
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HObNatural
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_7

noncomputable section
universe u v w
namespace JointTopology.Homotopy.C3_10.Spec
open CategoryTheory HomologicalComplex P202.Cellular P202Specs.Topology
open HObCo.Spec HObChange.Spec HCellularCover HCover.Spec C1_5.Spec HCG.Spec
open JointTopology.CellChains
open JointTopology.CellQuotients (diskMap)
open JointTopology.Incidence (H)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] {A : Subcomplex X} {D : Subcomplex Y}
  {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  {f : C(X,B)} {p : C(E,B)} {r : ℕ}

abbrev Points (f : C(X,B)) (p : C(E,B)) := ∀ x, HTransport.Spec.Fiber p (f x)

def coeff (L : System f p r) (a : Points f p) : LocalSystems.integral.{u,w} X where
  obj x := ModuleCat.of ℤ (M r (a x.as))
  map {x y} g := ModuleCat.ofHom (L.T g (a x.as) (a y.as)).toAddMonoidHom.toIntLinearMap
  map_id x := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact DFunLike.congr_fun (L.unit x.as (a x.as)) z
  map_comp {x y z} g h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    exact DFunLike.congr_fun (L.comp g h (a x.as) (a y.as) (a z.as)) t

def induced (L : System f p r) (g : CellularMap Y X) : System (f.comp g.map) p r where
  T γ := L.T (γ.map g.map)
  unit x := L.unit (g.map x)
  comp {x y z} γ δ := by
    have h : (γ.trans δ).map g.map = (γ.map g.map).trans (δ.map g.map) :=
      (FundamentalGroupoid.map g.map).map_comp
        (FundamentalGroupoid.fromPath γ) (FundamentalGroupoid.fromPath δ)
    rw [h]
    exact L.comp _ _
  computes γ k hk := L.computes (γ.map g.map.continuous) k hk

variable {b : X} [CWStructure (Total b)] {R : Lifted A b} {L : System f p r}
  {a : Points f p} (W : C3_7.Model R (coeff L a))

abbrev Ori := HCellularCover.Orientation
def Reads (m : ℕ) (e : Ori.{w} m) (z : W.dual.X m)
    (o : Values A b (a b) r m) : Prop :=
  ∀ c : RelCell A m, ∀ g : Pi1 X b, let i := R.label m (c,g)
    (W.h m z).val ((H m).map (diskMap R.sub m i) (e 1)) =
      o c ⟨characteristic (Total b) m i.val,R.projects m c g⟩

/-- A singular cohomology class corresponding to the specified cellular cycle. -/
def ClassOf (m : ℕ) (z : W.dual.X m) (α : W.co.homology m) : Prop :=
  ∃ t : W.dual.cycles m, W.dual.iCycles m t = z ∧
    homologyMap W.hom.hom m α = W.dual.homologyπ m t

def Realizes (Q : HObChange.Spec.Orientation (r+2)) (e : Ori.{w} (r+3))
    (s : LiftOn f p (stage A (r+3))) (z : W.dual.X (r+3)) : Prop :=
  ∃ o : Values A b (a b) r (r+3), IsObstruction L Q s o ∧ Reads W _ e z o

def Result (Q : HObChange.Spec.Orientation (r+2)) (e : Ori.{w} (r+3)) : Prop :=
  (∀ s : LiftOn f p A.carrier, ∃ t : LiftOn f p (stage A (r+3)), Extends s t) ∧
  (∀ s : LiftOn f p (stage A (r+3)), ∃ z, Realizes W Q e s z) ∧
  (∀ s z, Realizes W Q e s z →
    W.dual.d (r+3) (r+4) z = 0 ∧
    ((∃ t : LiftOn f p (stage A (r+4)), Extends s t) ↔ z = 0) ∧
    ∃! α, ClassOf W (r+3) z α) ∧
  (∃ d : Ori.{w} (r+2),
    (∀ v : Values A b (a b) r (r+2), Equivariant L v ↔ ∃! y, Reads W _ d y v) ∧
    (∀ s t : LiftOn f p (stage A (r+3)), Agree t s →
      ∃ v : Values A b (a b) r (r+2), Difference L Q t s v) ∧
    (∀ s t v, Difference L Q t s v → ∀ y, Reads W _ d y v →
      ∀ z' z, Realizes W Q e t z' → Realizes W Q e s z →
        z' - z = W.dual.d (r+2) (r+3) y) ∧
    (∀ s y, ∃ t v, Difference L Q t s v ∧ Reads W _ d y v)) ∧
  ∀ s₀ : LiftOn f p A.carrier, ∃ α : W.co.homology (r+3),
    (∀ s z, Extends s₀ s → Realizes W Q e s z → ClassOf W _ z α) ∧
    (α = 0 ↔ ∃ t : LiftOn f p (stage A (r+4)), Extends s₀ t)

def primary : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [Generated E] [Generated B] (f : C(X,B)) (p : C(E,B)), IsHurewiczFibration.{u,v,u} p →
    ∀ r : ℕ, (∀ y, ConnectedThrough (HTransport.Spec.Fiber p y) (r+2)) →
    Nonempty (System f p r) ∧ Nonempty (Points f p) ∧ Nonempty (HObChange.Spec.Orientation (r+2)) ∧
    Nonempty (Ori.{w} (r+3)) ∧
    ∀ (L : System f p r) (a : Points f p) (A : Subcomplex X) (b : X),
    (∃ _ : CWStructure (Total b), Nonempty (Lifted A b)) ∧
    ∀ [CWStructure (Total b)] (R : Lifted A b), ∃ W : C3_7.Model R (coeff L a),
      ∀ Q e, Result W Q e

def natural : Prop :=
  ∀ {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] [ConnectedSpace X] [ConnectedSpace Y]
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [Generated E] [Generated B] (f : C(X,B)) (p : C(E,B)), IsHurewiczFibration.{u,v,u} p →
    ∀ r : ℕ, (∀ y, ConnectedThrough (HTransport.Spec.Fiber p y) (r+2)) →
    ∀ (L : System f p r) (a : Points f p) (A : Subcomplex X) (D : Subcomplex Y)
      (g : CellularMap Y X) (h : Set.MapsTo g.map D.carrier A.carrier)
      (b : X) (c : Y) [CWStructure (Total b)] [CWStructure (Total c)]
      (R : Lifted A b) (S : Lifted D c) (W : C3_7.Model R (coeff L a))
      (U : C3_7.Model S (coeff (induced L g) (fun y => a (g.map y)))),
    ∃ k : W.co ⟶ U.co,
      (∀ n z, U.z n (k.f n z) = LocalSystems.relativePull (onTotal D A g h)
        (K := coeff L a) (𝟙 _) n (W.z n z)) ∧
      ∀ Q e s z z' α, Realizes W Q e s z → Realizes U Q e (HObNatural.Spec.pull g h s) z' →
        ClassOf W _ z α → ClassOf U _ z' (homologyMap k (r+3) α)

def point : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    (A : Subcomplex X) {E : Type u} [TopologicalSpace E] [CWStructure E]
    (r : ℕ), ConnectedThrough E (r+2) →
    let f := ContinuousMap.const X ()
    let p := ContinuousMap.const E ()
    ∃ _ : Generated E, IsHurewiczFibration.{u,0,u} p ∧
      (∀ y, ConnectedThrough (HTransport.Spec.Fiber p y) (r+2)) ∧
      ∀ s : C(↥A.carrier,E), ∃ t : LiftOn f p A.carrier, t.map = s ∧
        ∀ m, (∃ z : LiftOn f p (stage A m), Extends t z) ↔
          ∃ z : C(↥(stage A m),E), ∀ x : A.carrier, z ⟨x.val,Or.inl x.property⟩ = s x
end JointTopology.Homotopy.C3_10.Spec
