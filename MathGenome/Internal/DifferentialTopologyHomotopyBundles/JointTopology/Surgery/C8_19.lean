import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_19

/-! TOP02-8.19. Control over a stratified map. -/
namespace JointTopology.Surgery.C8_19
open JointTopology.ControlOverContracts
noncomputable section
universe u v w z a b c d

abbrev Along : AlongType.{u,v,w,z} := @JointTopology.ControlOver.Along.{u,v,w,z}

abbrev CompatibleOver : CompatibleOverType.{u,v,w,z,a,b,c,d} :=
  @JointTopology.ControlOver.CompatibleOver.{u,v,w,z,a,b,c,d}

abbrev AmbientCompatibleOver : AmbientCompatibleOverType.{u,v,w,z,a,b,c,d} :=
  @JointTopology.ControlOver.AmbientCompatibleOver.{u,v,w,z,a,b,c,d}

abbrev Related : RelatedType.{u,v,w,z} := @JointTopology.ControlOver.Related.{u,v,w,z}

abbrev ControlledOver : ControlledOverType.{u,v,w,z,a,b,c,d} :=
  @JointTopology.ControlOver.ControlledOver.{u,v,w,z,a,b,c,d}

end
end JointTopology.Surgery.C8_19

namespace JointTopology.ControlOver
open Whitney AmbientTubes SmoothManifolds ModelData
universe u v w z a b c d

variable {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n k M} {R : Manifold m l N}
  {X : Set M} {Y : Set N} {ι : Type w} {κ : Type z}
  {D : Stratification S X ι} {E : Stratification R Y κ}

/-- The weaker map hypotheses in 8-A5 already provide the restrictions. -/
noncomputable def Along.ofContinuous {g : X → Y}
    (h : IsContinuousStratumwiseSmooth D E g) : Along D E g where
  star i := (h.2 i).choose
  restr i := (h.2 i).choose_spec.choose
  agrees i := (h.2 i).choose_spec.choose_spec.1
  smooth i := (h.2 i).choose_spec.choose_spec.2

noncomputable def Along.ofStratified {g : M → N} (hg : Set.MapsTo g X Y)
    (h : IsStratifiedMap D E g) : Along D E (hg.restrict g X Y) where
  star i := (h.2 i).choose
  restr i := (h.2 i).choose_spec.choose
  agrees i := (h.2 i).choose_spec.choose_spec.1
  smooth i := (h.2 i).choose_spec.choose_spec.2.1

/-- Restrict the ambient equations of 8-A4 to the stratified sets. -/
theorem AmbientCompatibleOver.onSet {U : FullSystem.{u,w,a,b} D}
    {T : FullSystem.{v,z,c,d} E} {g : M → N} {hg : Set.MapsTo g X Y}
    {G : Along D E (hg.restrict g X Y)}
    (h : AmbientCompatibleOver D E U T g hg G) : CompatibleOver D E U T G := by
  constructor
  · intro i x ha q
    exact h.1 i x.val ha q
  · intro i j hij x ha hb hp
    exact ⟨h.2.1 i (Set.mem_univ i) j (Set.mem_univ j) hij x.val ha hb hp,
      fun eq => h.2.2 i j hij eq x.val ha hb hp⟩

end JointTopology.ControlOver
