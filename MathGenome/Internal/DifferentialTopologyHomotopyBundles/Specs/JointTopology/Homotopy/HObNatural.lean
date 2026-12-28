import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HObCo
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HIncSum

noncomputable section
open scoped unitInterval
universe u v w
namespace JointTopology.Homotopy.HObNatural.Spec
open P202.Cellular P202Specs.Topology P202Specs.CellularChains
open P202Specs.SpheresDisks (diskPair)
open JointTopology.Incidence HObCo.Spec HCG.Spec C1_5.Spec

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] {A : Subcomplex X} {D : Subcomplex Y}
  {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  {f : C(Y,B)} {p : C(E,B)} {r m : ℕ}

def pull (g : CellularMap X Y) (h : Set.MapsTo g.map A.carrier D.carrier)
    (s : LiftOn f p (stage D m)) : LiftOn (f.comp g.map) p (stage A m) :=
  let j : C(↥(stage A m),↥(stage D m)) :=
    ⟨fun x => ⟨g.map x.val, Or.imp (fun ha => h ha) (fun hx => g.skeletal m hx) x.property⟩,
      (g.map.continuous.comp continuous_subtype_val).subtype_mk _⟩
  ⟨s.map.comp j, fun x => s.over (j x)⟩

/-- A value at the cell center before changing to a sheet's base fiber. -/
def Value {Z : Type w} [TopologicalSpace Z] [CWStructure Z] {U : Subcomplex Z}
    {b : C(Z,B)} (s : LiftOn b p (stage U (r+3)))
    (q : C(UnitCube (r+2),↥(Sphere (r+3)))) (c : Cell Z (r+3))
    (y : HTransport.Spec.Fiber p (b (characteristic Z _ c (center _)))) (v : M r y) : Prop :=
  ∃ k, Transported (b.comp (characteristic Z _ c)) (attaching s c) k ∧
    ∃ i : CubeMap (r+2) y, i.val = k.comp q ∧ v = Additive.ofMul (cubeClass i)

structure Column (D : Subcomplex Y) (d : C(Disk m,Y)) where
  G : C(Disk m × I,Y)
  n : ℕ
  disks : Family (diskPair m) m n
  cell : Fin n → RelCell D m
  sign : Fin n → ℤ
  start : ∀ x, G (x,0) = d x
  fixed : ∀ x : Disk m, ‖x.val‖ = 1 → ∀ t, G (x,t) = d x
  layer : ∀ z, G z ∈ stage D (m+1)
  rest : ∀ x ∈ disks.rest, G (x,1) ∈ stage D m
  onDisk : ∀ i z, G (disks.param i z,1) = characteristic Y m (cell i).val z
  unitSign : ∀ i, sign i = 1 ∨ sign i = -1
  oriented : Oriented.{u} disks sign (LinearEquiv.refl ℤ _)

def columns : Prop :=
  ∀ {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    (D : Subcomplex Y) (g : CellularMap X Y) (r : ℕ) (c : Cell X (r+3)),
    Nonempty (Column.{u,w} D (g.map.comp (characteristic X _ c)))

/-- Evaluate the cellular pullback on each relative cell. Paths go from
the inner centers back to the original center in the full prism. -/
def natural : Prop :=
  ∀ {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    [ConnectedSpace X] [ConnectedSpace Y] {E : Type u} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace B] [Generated E] [Generated B]
    (f : C(Y,B)) (p : C(E,B)), IsHurewiczFibration.{u,v,u} p →
  ∀ r : ℕ, (∀ y, ConnectedThrough (HTransport.Spec.Fiber p y) (r+2)) →
  ∀ (L : System f p r) (A : Subcomplex X) (D : Subcomplex Y)
    (g : CellularMap X Y) (h : Set.MapsTo g.map A.carrier D.carrier)
    (s : LiftOn f p (stage D (r+3)))
    (q : C(UnitCube (r+2),↥(Sphere (r+3)))) (pole : ↥(Sphere (r+3))),
    Topology.IsQuotientMap q → (∀ t, q t = pole ↔ t ∈ CubeBoundary (r+2)) →
    (∀ t z, q t = q z → t = z ∨ q t = pole) →
  ∀ c : RelCell A (r+3), let d := g.map.comp (characteristic X _ c.val)
  ∀ (C₀ : Column.{u,w} D d)
    (a : HTransport.Spec.Fiber p (f (d (center _)))) (v : M r a), Value (pull g h s) q c.val a v →
  ∀ (b : ∀ i, HTransport.Spec.Fiber p (f (characteristic Y _ (C₀.cell i).val (center _))))
    (z : ∀ i, M r (b i)), (∀ i, Value s q (C₀.cell i).val (b i) (z i)) →
  ∀ (γ : ∀ i, Path (characteristic Y _ (C₀.cell i).val (center _)) (d (center _))),
    (∀ i, ∃ δ : Path (C₀.disks.param i (center _), (1 : I)) (center (r+3), (0 : I)),
      ∀ t, γ i t = C₀.G (δ t)) →
    v = ∑ i, C₀.sign i • L.T (Path.Homotopic.Quotient.mk (γ i)) (b i) a (z i)

end JointTopology.Homotopy.HObNatural.Spec
