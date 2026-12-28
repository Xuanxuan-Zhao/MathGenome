import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCWCylinder

noncomputable section
open P202.Cellular Set Topology
open scoped unitInterval
universe u
namespace JointTopology.Homotopy.HConeCollapse
open HCG HCG.Spec HReplacements.Spec HCWQuotient HCWCylinder

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def InverseAt (x : X) (q : C(X,Y)) (r : C(Y,X)) : Prop :=
  r (q x) = x ∧ (r.comp q).HomotopicRel (ContinuousMap.id X) {x} ∧
    (q.comp r).HomotopicRel (ContinuousMap.id Y) {q x}

abbrev sp (x a : X) (t : I) := suspensionPoint x (forgetK.symm (a,t))
abbrev cp (x a : X) (t : I) := conePoint x (forgetK.symm (a,t))
abbrev jMap {x : X} {y : Y} (f : basedMap x y) : basedMap y (mappingConeTarget f y) :=
  ⟨⟨mappingConeTarget f, continuous_quot_mk.comp continuous_inr⟩,rfl⟩

def Boundary {x : X} {y : Y} (f : basedMap x y) (p : C(mappingCone f,suspension x)) : Prop :=
  Presents (range (mappingConeTarget f)) p ∧
  (∀ b, p (mappingConeTarget f b) = sp x x 1) ∧
  ∀ a t, p (mappingConeCone f (cp x a t)) = sp x a t

def Spec.collapse : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X]
    (A : Subcomplex X) (a : A),
    (ContinuousMap.id ↥A).HomotopicRel (ContinuousMap.const _ a) {a} →
    ∀ q : C(X,Y), Presents A.carrier q → ∃ r, InverseAt a.val q r

def Spec.inclusion : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    {x : X} {y : Y} (f : basedMap x y), IsCellular f.val → x ∈ skeleton X 0 → Part f.val →
    ∃ q : C(mappingCone f, Collapse (range f.val)),
      Presents (range (mappingConeCone f)) q ∧
      (∀ b, q (mappingConeTarget f b) = proj (range f.val) b) ∧
      ∃ r, InverseAt (mappingConeTarget f y) q r

def Spec.iterated : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    {x : X} {y : Y} (f : basedMap x y), IsCellular f.val → x ∈ skeleton X 0 →
    let j := jMap f
    ∃ (p : C(mappingCone f,suspension x)) (d : C(mappingCone j,suspension y))
      (q : C(mappingCone j,suspension x)) (m : C(suspension x,suspension y)),
      Boundary f p ∧ Boundary j d ∧ Presents (range (mappingConeCone j)) q ∧
      (∀ b, q (mappingConeTarget j b) = p b) ∧
      (∀ a t, m (sp x a t) = sp y (f.val a) (σ t)) ∧
      (∃ r, InverseAt (mappingConeTarget j (mappingConeTarget f y)) q r) ∧
      ∀ r, InverseAt (mappingConeTarget j (mappingConeTarget f y)) q r →
        (d.comp r).HomotopicRel m {sp x x 1}

end JointTopology.Homotopy.HConeCollapse
