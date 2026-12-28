import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HReplacements
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCG

noncomputable section
universe u
namespace JointTopology.Homotopy.HReplacements
open JointTopology.Homotopy.HCG
open scoped unitInterval

abbrev cylinder := @Spec.cylinder

abbrev cylinderPoint := @Spec.cylinderPoint

abbrev cylinderIn := @Spec.cylinderIn

abbrev cylinderTarget := @Spec.cylinderTarget

abbrev cylinderProj := @Spec.cylinderProj

abbrev mappingPath := @Spec.mappingPath

abbrev pathSource := @Spec.pathSource

abbrev pathProj := @Spec.pathProj

abbrev constantPath := @Spec.constantPath

abbrev hofib := @Spec.hofib

abbrev reducedCylinder := @Spec.reducedCylinder

abbrev reduceCylinder := @Spec.reduceCylinder

abbrev reducedIn := @Spec.reducedIn

abbrev reducedTarget := @Spec.reducedTarget

abbrev reducedProj := @Spec.reducedProj

abbrev reducedCone := @Spec.reducedCone

abbrev conePoint := @Spec.conePoint

abbrev suspension := @Spec.suspension

abbrev suspensionPoint := @Spec.suspensionPoint

abbrev coneBase := @Spec.coneBase

abbrev mappingCone := @Spec.mappingCone

abbrev mappingConeTarget := @Spec.mappingConeTarget

abbrev mappingConeCone := @Spec.mappingConeCone

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem continuous_forgetK : Continuous (forgetK (X := X)) :=
  continuous_from_compactlyGenerated (id : X → X) fun _ g => g.continuous

/-- A map out of a generated space lifts continuously to the probe topology. -/
theorem continuous_toK [CompactlyGeneratedSpace X] {g : X → Y} (hg : Continuous g) :
    Continuous (fun a => forgetK.symm (g a)) := by
  apply continuous_from_uCompactlyGeneratedSpace.{u}
  intro S h
  let ev : (Σ i : (T : CompHaus.{u}) × C(T, Y), i.1) → K Y :=
    fun p => forgetK.symm (p.1.2 p.2)
  have hev : Continuous ev := continuous_coinduced_rng
  exact (continuous_sigma_iff.mp hev) ⟨S, ⟨g ∘ h, hg.comp h.continuous⟩⟩

variable (f : C(X, Y))

theorem continuous_cylinderPoint : Continuous (cylinderPoint f) :=
  continuous_quot_mk.comp continuous_inl

theorem continuous_cylinderIn [CompactlyGeneratedSpace X] : Continuous (cylinderIn f) :=
  (continuous_cylinderPoint f).comp
    (continuous_toK (continuous_id.prodMk (continuous_const (y := (0 : I)))))

theorem continuous_cylinderTarget : Continuous (cylinderTarget f) :=
  continuous_quot_mk.comp continuous_inr

theorem continuous_cylinderProj : Continuous (cylinderProj f) := by
  unfold cylinderProj Spec.cylinderProj
  apply continuous_quot_lift
  exact (f.continuous.comp continuous_forgetK.fst).sumElim continuous_id

theorem continuous_pathSource : Continuous (pathSource f) :=
  (continuous_subtype_val.comp continuous_forgetK).fst

theorem continuous_pathProj : Continuous (pathProj f) := by
  unfold pathProj Spec.pathProj
  exact (continuous_eval_const (1 : I)).comp
    (continuous_forgetK.comp (continuous_subtype_val.comp continuous_forgetK).snd)

theorem continuous_constantPath [CompactlyGeneratedSpace X] : Continuous (constantPath f) := by
  unfold constantPath Spec.constantPath
  apply continuous_toK
  apply Continuous.subtype_mk
  exact continuous_id.prodMk (continuous_toK (ContinuousMap.continuous_const'.comp f.continuous))

theorem cylinder_attach (a : X) :
    cylinderPoint f (forgetK.symm (a, 1)) = cylinderTarget f (f a) :=
  Quot.sound (Spec.Glue.identify a)

@[simp] theorem cylinder_factor (a : X) : cylinderProj f (cylinderIn f a) = f a := rfl
@[simp] theorem cylinder_retract (b : Y) : cylinderProj f (cylinderTarget f b) = b := rfl
@[simp] theorem path_factor (a : X) : pathProj f (constantPath f a) = f a := rfl
@[simp] theorem path_retract (a : X) : pathSource f (constantPath f a) = a := rfl

variable {x : X} {y : Y} (g : basedMap x y)

theorem continuous_reduceCylinder : Continuous (reduceCylinder g) := continuous_quot_mk

theorem continuous_reducedIn [CompactlyGeneratedSpace X] : Continuous (reducedIn g) :=
  (continuous_reduceCylinder g).comp (continuous_cylinderIn g.val)

theorem continuous_reducedTarget : Continuous (reducedTarget g) :=
  (continuous_reduceCylinder g).comp (continuous_cylinderTarget g.val)

theorem continuous_reducedProj : Continuous (reducedProj g) :=
  continuous_quot_lift _ (continuous_cylinderProj g.val)

theorem reduced_track (t : I) :
    reduceCylinder g (cylinderPoint g.val (forgetK.symm (x, t))) = reducedTarget g y :=
  Quot.sound ⟨⟨t, rfl⟩, rfl⟩

@[simp] theorem reduced_factor (a : X) : reducedProj g (reducedIn g a) = g.val a := rfl
@[simp] theorem reduced_retract (b : Y) : reducedProj g (reducedTarget g b) = b := rfl

theorem continuous_mappingConeTarget : Continuous (mappingConeTarget g) :=
  continuous_quot_mk.comp continuous_inr

theorem continuous_mappingConeCone : Continuous (mappingConeCone g) :=
  continuous_quot_mk.comp continuous_inl

theorem mappingCone_attach (a : X) :
    mappingConeCone g (coneBase x a) = mappingConeTarget g (g.val a) :=
  Quot.sound (Spec.Glue.identify a)

variable (x)

theorem continuous_conePoint : Continuous (conePoint x) := continuous_quot_mk

theorem continuous_coneBase [CompactlyGeneratedSpace X] : Continuous (coneBase x) :=
  (continuous_conePoint x).comp
    (continuous_toK (continuous_id.prodMk (continuous_const (y := (0 : I)))))

theorem continuous_suspensionPoint : Continuous (suspensionPoint x) := continuous_quot_mk

end JointTopology.Homotopy.HReplacements
