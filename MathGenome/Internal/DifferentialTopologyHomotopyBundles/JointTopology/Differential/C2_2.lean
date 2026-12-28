import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DChartSign
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory Filter Topology HomologicalComplex
open P202Specs.LocalOrientation P202Specs.RelativeSingularChains
open JointTopology.DiskSpec JointTopology.LinearSignSpec JointTopology.ChartSignSpec
namespace JointTopology.LocalDegree
open private smaller smallerIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DChartSign
universe u
variable (R : Type u) [CommRing R]
variable {n : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [T1Space M] {x : M} {y : N}

lemma paramIso (p : Chart n x) (B : Patch (E n)) (h : B.carrier ⊆ p.e.source) :
    IsIso ((relativeHomologyFunctor R R (n : ℤ)).map (p.param B h)) := by
  let U := p.e '' B.carrier
  have ho : IsOpen U := (p.e.isOpen_image_iff_of_subset_source h).mpr B.isOpen
  have hx : x ∈ U := ⟨0,B.origin,p.center⟩
  let D : P202Specs.Excision.Data.{0} := {
    pair := localPair M x
    removed := Uᶜ
    subset := fun _ h' e => h' (e.symm ▸ hx)
    closure_subset := by
      change closure (Uᶜ) ⊆ interior {z : M | z ≠ x}
      have op : IsOpen {z : M | z ≠ x} := isClosed_singleton.isOpen_compl
      rw [ho.isClosed_compl.closure_eq, op.interior_eq]
      exact fun _ h' e => h' (e.symm ▸ hx) }
  have mem (z : B.cut.excised.space) : z.val ∈ B.carrier := not_not.mp z.property
  have back (z : D.excised.space) : z.val ∈ p.e.target ∧ p.e.symm z.val ∈ B.carrier := by
    obtain ⟨a,ha,eq⟩ := (show z.val ∈ U from not_not.mp z.property)
    rw [← eq,p.e.left_inv (h ha)]
    exact ⟨p.e.map_source (h ha),ha⟩
  let i : B.cut.excised ⟶ D.excised := {
    map := TopCat.ofHom ⟨fun z => ⟨p.e z.val, not_not.mpr (show p.e z.val ∈ U from
      ⟨_,mem z,rfl⟩)⟩, (p.param B h).map.hom.continuous.subtype_mk _⟩
    mapsTo := fun z hz => (p.param B h).mapsTo hz }
  let j : D.excised ⟶ B.cut.excised := {
    map := TopCat.ofHom ⟨fun z => ⟨p.e.symm z.val,not_not.mpr (back z).2⟩,
      (p.e.symm.continuousOn.comp_continuous continuous_subtype_val
        (fun z : D.excised.space => (back z).1)).subtype_mk _⟩
    mapsTo := by
      intro z hz eq
      change p.e.symm z.val = 0 at eq
      exact hz ((p.e.right_inv (back z).1).symm.trans ((congrArg p.e eq).trans p.center)) }
  have : IsIso i := ⟨j,by
    apply PairMap.ext
    ext z
    exact Subtype.ext (p.e.left_inv (h (mem z))),by
    apply PairMap.ext
    ext z
    exact Subtype.ext (p.e.right_inv (back z).1)⟩
  let F := relativeHomologyFunctor R R (n : ℤ)
  have : IsIso (F.map D.inclusion) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp
      ((quasiIso_iff _).mp (JointTopology.Singular.ordinaryExcision R D) (n : ℤ))
  change IsIso (F.map (i ≫ D.inclusion))
  rw [Functor.map_comp]
  infer_instance

private lemma gen_iff {X Y : ModuleCat.{u} R} (i : X ⟶ Y) [IsIso i] (a : X) :
    IsGenerator R (i a) ↔ IsGenerator R a := by
  have hi : Function.Bijective i :=
    ⟨(ModuleCat.mono_iff_injective i).mp inferInstance,
     (ModuleCat.epi_iff_surjective i).mp inferInstance⟩
  unfold IsGenerator
  simpa only [Function.comp_def,map_smul] using hi.of_comp_iff' (fun r : R => r • a)

theorem generator : generator_type.{u} := by
  intro R _ n M _ _ x p s
  let F := relativeHomologyFunctor R R (n : ℤ)
  let i := F.map p.domain.cut.inclusion
  let j := F.map (p.param p.domain Set.Subset.rfl)
  have : IsIso i := DChartSign.patchIso R p.domain n
  have : IsIso j := paramIso R p _ _
  obtain ⟨a,⟨ha,hg⟩,_⟩ := DLinearSign.generators R n (E n) (frame n) s
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective i).mp inferInstance a
  refine ⟨j z,⟨⟨z,ha,rfl⟩,(gen_iff R j z).mpr ((gen_iff R i z).mp hg)⟩,?_⟩
  rintro _ ⟨⟨w,hw,rfl⟩,_⟩
  have he : w = z := (ModuleCat.mono_iff_injective i).mp inferInstance
    ((DLinearSign.oriented_eq R _ _ hw).trans (DLinearSign.oriented_eq R _ _ ha).symm)
  rw [he]

theorem localDegree : degree_type.{u} := by
  intro R _ n M N _ _ _ _ x y p q g hxy cg A hf F
  let f := fun z => q.e.symm (g (p.e z))
  have ht : ∀ᶠ z in 𝓝 (0 : E n), g (p.e z) ∈ q.e.target := by
    have c : ContinuousAt (fun z => g (p.e z)) 0 :=
      ContinuousAt.comp (f := p.e) (by rw [p.center]; exact cg) (p.e.continuousAt p.mem)
    apply c.eventually
    apply q.e.open_target.mem_nhds
    change g (p.e 0) ∈ q.e.target
    rw [p.center,hxy.trans q.center.symm]
    exact q.e.map_source q.mem
  constructor
  · have hu : ∀ᶠ z in 𝓝 (0 : E n), z ∈ p.e.source := p.e.open_source.mem_nhds p.mem
    obtain ⟨r,hr,_,_,_,hs,_,k,_,hk,_⟩ := DChartSign.scaling _ _ f A hf _ (hu.and ht)
    let B := ballPatch (E n) r hr
    have im (z : B.cut.excised.space) : g (p.e z.val) ∈ q.e.target :=
      (hs (not_not.mp z.property)).2
    have mem (z : B.cut.excised.space) : k.map z ∈ q.domain.carrier := by
      rw [hk]
      exact q.e.map_target (im z)
    let l : B.cut.excised ⟶ q.domain.cut.excised := {
      map := TopCat.ofHom ⟨fun z => ⟨k.map z,not_not.mpr (mem z)⟩,
        k.map.hom.continuous.subtype_mk _⟩
      mapsTo := fun _ hz => k.mapsTo hz }
    refine ⟨B,fun _ hz => (hs hz).1,l ≫ q.param q.domain Set.Subset.rfl,?_⟩
    intro z
    change q.e (k.map z) = _
    rw [hk]
    exact q.e.right_inv (im z)
  intro B h k hk
  let i := F.map (p.param B h)
  have hi : IsIso i := paramIso R p B h
  let L := inv i ≫ F.map k
  have eq : i ≫ L = F.map k := by simp [L]
  refine ⟨hi,L,⟨eq,?_⟩,fun L' hL => (cancel_epi i).mp (hL.1.trans eq.symm)⟩
  rintro s t _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  let j := smaller (B := B) (U := p.domain) h
  have : IsIso (F.map j) := smallerIso R (B := B) (U := p.domain) h n
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (F.map j)).mp inferInstance a
  rw [← ModuleCat.comp_apply, ← Functor.map_comp] at ha
  have act := DChartSign.transition R n _ _ f A hf B q.domain N y k
    (q.param q.domain Set.Subset.rfl) (by
      filter_upwards [ht] with w hw
      intro a ea b eb
      rw [hk,ea]
      change g (p.e w) = q.e b.val
      rw [eb]
      exact (q.e.right_inv hw).symm)
    (frame n) (frame n) s t z b ha hb
  have e : L (F.map (p.param p.domain Set.Subset.rfl) (F.map j z)) = F.map k z := by
    rw [← ModuleCat.comp_apply (F.map j), ← Functor.map_comp]
    change L (i z) = _
    rw [← ModuleCat.comp_apply,eq]
  rw [e]
  exact act
end JointTopology.LocalDegree
