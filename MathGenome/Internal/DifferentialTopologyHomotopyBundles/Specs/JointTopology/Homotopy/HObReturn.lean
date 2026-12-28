import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HObChange

noncomputable section
open scoped unitInterval
universe u v w
namespace JointTopology.Homotopy.HObReturn.Spec
open P202.Cellular P202Specs.Topology SubgroupCover HCG HCG.Spec HTransport.Spec C1_5.Spec
open HObCo.Spec HObChange.Spec
set_option backward.isDefEq.respectTransparency false
variable {X : Type w} [TopologicalSpace X] [CWStructure X]
  {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  {f : C(X,B)} {p : C(E,B)} {A : Subcomplex X} {b x : X} {m : ℕ}

abbrev tip (G : C(↥(Sphere m) × I,HCover.Spec.Total b)) (z : ↥(Sphere m)) :=
  endpoint ⊥ (G (z,1))

structure Return (f : C(X,B)) (p : C(E,B)) (g : PathClass b x)
    (G : C(↥(Sphere m) × I,HCover.Spec.Total b)) where
  run : ∀ z e, p e = f (tip G z) → HTransport.Spec.Fiber p (f x)
  tip_cont : Continuous (tip G)
  small : ∀ {Z : Type} [TopologicalSpace Z] [CompactlyGeneratedSpace Z]
    (z : C(Z,↥(Sphere m))) (e : C(Z,E)) (h : ∀ i, p (e i) = f (tip G (z i))),
    Continuous fun i => run (z i) (e i) (h i)
  joint : ∀ {Z : Type u} [TopologicalSpace Z] [CompactlyGeneratedSpace Z]
    (z : C(Z,↥(Sphere m))) (e : C(Z,E)) (h : ∀ i, p (e i) = f (tip G (z i))),
    Continuous fun i => run (z i) (e i) (h i)
  along : ∀ z, ∃ (γ : Path (tip G z) x)
    (k : C(HTransport.Spec.Fiber p (f (tip G z)),HTransport.Spec.Fiber p (f x))),
    (∀ y, k y = run z (val y) (forgetK y).property) ∧ Along p (γ.map f.continuous) k ∧
    ∀ α : PathClass b (tip G z), G (z,1) = mkClass ⊥ α →
      α.trans (Path.Homotopic.Quotient.mk γ) = g

variable {g : PathClass b x} {G : C(↥(Sphere m) × I,HCover.Spec.Total b)}
def eval (R : Return f p g G) (hs : ∀ z, endpoint ⊥ (G z) ∈ stage A m)
    (s : LiftOn f p (stage A m)) : C(↥(Sphere m),HTransport.Spec.Fiber p (f x)) :=
  ⟨fun z => R.run z _ (s.over ⟨tip G z,hs (z,1)⟩),
   R.small (ContinuousMap.id _) (s.map.comp ⟨fun z => ⟨tip G z,hs (z,1)⟩,R.tip_cont.subtype_mk (fun z => hs (z,1))⟩)
     (fun z => s.over ⟨_,hs (z,1)⟩)⟩

theorem eval_apply (R : Return f p g G) (hs : ∀ z, endpoint ⊥ (G z) ∈ stage A m)
    (s : LiftOn f p (stage A m)) (z) :
    eval R hs s z = R.run z _ (s.over ⟨tip G z,hs (z,1)⟩) := rfl

def returnTransport : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [Generated E] [Generated B] (f : C(X,B)) (p : C(E,B)), IsHurewiczFibration.{u,v,u} p →
    ∀ r : ℕ, (∀ y, ConnectedThrough (HTransport.Spec.Fiber p y) (r+2)) →
    ∀ (L : System f p r) (A : Subcomplex X) (b : X) (a : HTransport.Spec.Fiber p (f b))
      (Q : Orientation (r+2)) (c : RelCell A (r+3)) (l : Sheet b c.val)
      (g : PathClass b (characteristic X _ c.val (HObCo.Spec.center _))),
      l.val (HObCo.Spec.center _) = mkClass ⊥ g →
    ∀ (G : C(↥(Sphere (r+3)) × I,HCover.Spec.Total b)),
      (∀ z, G (z,0) = l.val (boundaryInclusion _ z)) →
    ∀ hs : ∀ z, endpoint ⊥ (G z) ∈ stage A (r+3),
    ∃ R : Return f p g G, ∀ (s : LiftOn f p (stage A (r+3))) o, IsObstruction L Q s o →
      let k := eval R hs s
      L.T g a (k Q.pole) (o c l) = Additive.ofMul (cubeClass
        (⟨k.comp Q.q,fun t ht => congrArg k ((Q.boundary t).2 ht)⟩ : CubeMap (r+2) (k Q.pole)))

end JointTopology.Homotopy.HObReturn.Spec
