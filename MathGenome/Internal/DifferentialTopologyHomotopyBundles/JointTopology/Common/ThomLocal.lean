import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.ThomLocal
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.RealProjectiveRing

noncomputable section
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
  P202Specs.ThomClass SmoothManifolds.AtlasData SmoothManifolds.MapClassData
  SmoothManifolds.BundleOperationsData SmoothManifolds.AbstractTubularData
  P202.ThomClass JointTopology.ThomLocalSpec
attribute [local instance] normalTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
namespace JointTopology.ThomLocal
universe u v

theorem assemble : assembleType.{u,v} := by
  intro R _ m n d P M _ _ T S i N D
  let F := relativeCohomologyFunctor R R d
  let b := fun p => F.map (fiberCoordinates N (D.a p) p (D.sub p (D.mem p))).op (D.g p)
  have hb : ∀ p, Function.Bijective (fun r : R => r • b p) := by
    intro p
    let e := fiberCoordinatesIso N (D.a p) p (D.sub p (D.mem p))
    have h : (fun r : R => r • b p) = (F.map e.hom.op) ∘ (fun r : R => r • D.g p) := by
      funext r
      exact (map_smul (F.map e.hom.op).hom r (D.g p)).symm
    rw [h]
    exact (ConcreteCategory.bijective_of_isIso (F.map e.hom.op)).comp (D.generates p)
  refine ⟨⟨b,hb,?_⟩, fun p x h => D.agree p x x h (D.mem x)⟩
  intro p
  exact ⟨D.a p,D.U p,D.opened p,D.mem p,D.sub p,D.g p,
    fun q h => D.agree p q q h (D.mem q)⟩

open P202.Cohomology.RealProjectiveRing.ModTwoOrientation in
theorem modTwo : modTwoType.{u} := by
  intro m n d P M _ _ T S i N hr
  exact ⟨orientationWithRank N d hr, trivial, fun o _ => orientation_unique N d o _⟩

lemma pull_comp (R : Type v) [CommRing R] (q : ℤ) {A B C : Pair.{u}}
    (j : A ⟶ B) (f : B ⟶ C) (c : relativeCohomology R R C q) :
    (relativeCohomologyFunctor R R q).map (j ≫ f).op c =
      (relativeCohomologyFunctor R R q).map j.op
        ((relativeCohomologyFunctor R R q).map f.op c) := by
  rw [op_comp, Functor.map_comp]
  rfl

theorem disk : diskType.{u,v} := by
  intro R _ m n d P M _ _ T S i N o c
  constructor
  · intro h K hk a p hp ρ _ hρ
    dsimp only
    rw [pull_comp, pull_comp, h K hk p]
  intro h K hk p
  obtain ⟨a,hp⟩ := (normalBundle N).covers p
  obtain ⟨ε,he,hball⟩ := exists_fiberBall_in_tubularDomain N K a p hp
  let ρ := ε / 2
  have hr : 0 < ρ := half_pos he
  have hd : ∀ z ∈ ThomSpec.normalDisk N a p hp ρ, z.val ∈ K.domain :=
    fun z hz => hball z (lt_of_le_of_lt hz (half_lt_self he))
  let j := ThomSpec.normalIn N K a p hp ρ hd
  let k : fiberBallPair N a p hp ρ ⟶ ThomSpec.normalPair N a p hp ρ :=
    { map := TopCat.ofHom ⟨fun z => ⟨z.val, le_of_lt (show ‖(P202Specs.ThomClass.fiberChart N a p hp z.val).down‖ < ρ from z.property)⟩,
        continuous_subtype_val.subtype_mk _⟩
      mapsTo := fun _ hz => hz }
  let F := relativeCohomologyFunctor R R d
  have : IsIso (F.map (k ≫ j).op) :=
    fiberBallToSlice_isIso N K a p hp ρ hr (fun z hz => hd z (show ‖(P202Specs.ThomClass.fiberChart N a p hp z).down‖ ≤ ρ from hz.le)) R d
  have hh := h K hk a p hp ρ hr hd
  dsimp only at hh
  rw [pull_comp, pull_comp] at hh
  apply (ConcreteCategory.bijective_of_isIso (F.map (k ≫ j).op)).injective
  rw [op_comp, F.map_comp]
  exact congrArg (fun z => F.map k.op z) hh

theorem normalized : normalizedType.{u,v} := by
  intro R _ m n d P M _ _ _ T S i hi N hr o
  obtain ⟨hK,c,hc,hu⟩ := P202.ThomClass.exists_unique R m n d P M T S i hi N hr o
  exact ⟨hK,c,(disk R N o c).mp hc,fun y hy => hu y ((disk R N o y).mpr hy)⟩

theorem product : productType.{u,v} := by
  intro R _ m n d P M _ _ T S i N o c hc K hk a p hp g hg X x hX B j f hf
  obtain ⟨H⟩ := hX
  let s := sectionAt X B x
  let π := proj X B
  have Hf : P202Specs.PrismHomotopy.PairHomotopy f (π ≫ s ≫ f) :=
    { homotopy := {
        toFun := fun tz => f.map (H (tz.1,tz.2.1),tz.2.2)
        continuous_toFun := f.map.hom.continuous.comp
          ((H.continuous.comp (continuous_fst.prodMk (continuous_snd.fst))).prodMk
            continuous_snd.snd)
        map_zero_left := by
          intro z
          change f.map (H (0,z.1),z.2) = f.map z
          exact congrArg (fun y : X => f.map (y,z.2)) (H.map_zero_left z.1)
        map_one_left := by
          intro z
          change f.map (H (1,z.1),z.2) = f.map (x,z.2)
          exact congrArg (fun y : X => f.map (y,z.2)) (H.map_one_left z.1) }
      preserves := fun t z => f.mapsTo (show (H (t,z.val.1),z.val.2) ∈
        (prodPair X B).subspace from z.property) }
  have he := (P202.CohomologyPairs.homotopy_invariant R R).2 Hf d
  have hv := (disk R N o c).mpr hc K hk p
  change sectionAt X B x ≫ f = _ at hf
  dsimp only [π,s] at he
  rw [he, hf, pull_comp, pull_comp, hv, ← hg]
  simp only [pull_comp]

end JointTopology.ThomLocal
