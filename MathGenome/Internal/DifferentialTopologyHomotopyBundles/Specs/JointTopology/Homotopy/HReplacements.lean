import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCG

noncomputable section
universe u
namespace JointTopology.Homotopy.HReplacements.Spec
open JointTopology.Homotopy.HCG HCG.Spec
set_option linter.unusedVariables false
open scoped unitInterval

/-- Generators for attaching a space along two maps from the same source.
The quotient takes their equivalence closure. -/
inductive Glue {A D E : Type u} (i : A → D) (j : A → E) :
    D ⊕ E → D ⊕ E → Prop where
  | identify (a : A) : Glue i j (.inl (i a)) (.inr (j a))

def cylinderType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)), Type u

abbrev cylinder {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : Type u :=
  Quot (Glue (fun a : X => (forgetK (X := X × I)).symm (a, 1)) (⇑f))

def cylinderPointType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)), kProd X I → cylinder f

abbrev cylinderPoint {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : kProd X I → cylinder f :=
  fun z => Quot.mk _ (.inl z)

def cylinderInType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)), X → cylinder f

abbrev cylinderIn {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : X → cylinder f :=
  fun a => cylinderPoint f (forgetK.symm (a, 0))

def cylinderTargetType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)), Y → cylinder f

abbrev cylinderTarget {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : Y → cylinder f :=
  fun b => Quot.mk _ (.inr b)

def cylinderProjType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)), cylinder f → Y

abbrev cylinderProj {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : cylinder f → Y :=
  Quot.lift (Sum.elim (fun z : kProd X I => f (forgetK z).1) id)
    (by intro a b h; cases h; rfl)

def mappingPathType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)), Type u

abbrev mappingPath {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : Type u :=
  K {z : X × pathSpace Y // (forgetK z.2) 0 = f z.1}

def pathSourceType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)), mappingPath f → X

abbrev pathSource {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : mappingPath f → X :=
  fun z => (forgetK z).val.1

def pathProjType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)), mappingPath f → Y

abbrev pathProj {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : mappingPath f → Y :=
  fun z => (forgetK (forgetK z).val.2) 1

def constantPathType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)), X → mappingPath f

abbrev constantPath {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : X → mappingPath f :=
  fun a => forgetK.symm ⟨(a, forgetK.symm (ContinuousMap.const I (f a))), rfl⟩

def hofibType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (v : Y), Type u

abbrev hofib {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (v : Y) : Type u :=
  kSubspace {z : mappingPath f | pathProj f z = v}

def reducedCylinderType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} (f : basedMap x y), Type u

abbrev reducedCylinder {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} (f : basedMap x y) : Type u :=
  Quot (fun a b : cylinder f.val =>
    (∃ t : I, a = cylinderPoint f.val (forgetK.symm (x, t))) ∧ b = cylinderTarget f.val y)

def reduceCylinderType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} (f : basedMap x y), cylinder f.val → reducedCylinder f

abbrev reduceCylinder {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} (f : basedMap x y) : cylinder f.val → reducedCylinder f :=
  Quot.mk _

def reducedInType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} (f : basedMap x y), X → reducedCylinder f

abbrev reducedIn {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} (f : basedMap x y) : X → reducedCylinder f :=
  reduceCylinder f ∘ cylinderIn f.val

def reducedTargetType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} (f : basedMap x y), Y → reducedCylinder f

abbrev reducedTarget {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} (f : basedMap x y) : Y → reducedCylinder f :=
  reduceCylinder f ∘ cylinderTarget f.val

def reducedProjType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} (f : basedMap x y), reducedCylinder f → Y

abbrev reducedProj {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} (f : basedMap x y) : reducedCylinder f → Y :=
  Quot.lift (cylinderProj f.val) (by
    rintro a b ⟨⟨t, rfl⟩, rfl⟩
    exact f.property)

def reducedConeType := ∀ {X : Type u} [TopologicalSpace X] (x : X), Type u

abbrev reducedCone {X : Type u} [TopologicalSpace X] (x : X) : Type u :=
  Quot (fun a b : kProd X I =>
    ((forgetK a).2 = 1 ∨ (forgetK a).1 = x) ∧ b = forgetK.symm (x, 1))

def conePointType := ∀ {X : Type u} [TopologicalSpace X] (x : X), kProd X I → reducedCone x

abbrev conePoint {X : Type u} [TopologicalSpace X] (x : X) : kProd X I → reducedCone x :=
  Quot.mk _

def suspensionType := ∀ {X : Type u} [TopologicalSpace X] (x : X), Type u

abbrev suspension {X : Type u} [TopologicalSpace X] (x : X) : Type u :=
  Quot (fun a b : kProd X I =>
    ((forgetK a).2 = 0 ∨ (forgetK a).2 = 1 ∨ (forgetK a).1 = x) ∧ b = forgetK.symm (x, 1))

def suspensionPointType := ∀ {X : Type u} [TopologicalSpace X] (x : X), kProd X I → suspension x

abbrev suspensionPoint {X : Type u} [TopologicalSpace X] (x : X) : kProd X I → suspension x :=
  Quot.mk _

def coneBaseType := ∀ {X : Type u} [TopologicalSpace X] (x : X), X → reducedCone x

abbrev coneBase {X : Type u} [TopologicalSpace X] (x : X) : X → reducedCone x :=
  fun a => conePoint x (forgetK.symm (a, 0))

def mappingConeType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} (f : basedMap x y), Type u

abbrev mappingCone {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} (f : basedMap x y) : Type u :=
  Quot (Glue (coneBase x) (⇑f.val))

def mappingConeTargetType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} (f : basedMap x y), Y → mappingCone f

abbrev mappingConeTarget {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} (f : basedMap x y) : Y → mappingCone f :=
  fun b => Quot.mk _ (.inr b)

def mappingConeConeType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} (f : basedMap x y), reducedCone x → mappingCone f

abbrev mappingConeCone {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} (f : basedMap x y) : reducedCone x → mappingCone f :=
  fun c => Quot.mk _ (.inl c)

end JointTopology.Homotopy.HReplacements.Spec
