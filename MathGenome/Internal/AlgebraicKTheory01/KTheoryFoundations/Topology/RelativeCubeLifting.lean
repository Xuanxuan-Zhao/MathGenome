import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.RelativeCubeLifting
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Models
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.WhiteheadDiskReplacement

/-! The relative cubical homotopy lifting criterion for weak equivalences. -/

noncomputable section

open Set Topology P202Specs.Topology
open P202.Cellular (Disk Sphere boundaryInclusion)
open P202.Topology
open scoped unitInterval

universe u v

namespace KTheoryFoundations.Topology.RelativeCubeLifting

abbrev HasLift := @RelativeCubeLiftingSpec.HasLift

variable {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]

private theorem hasLift_of_weakEquivalence (f : C(A, B)) (hf : IsWeakEquivalence f) :
    HasLift f := by
  intro n u v huv
  let e := DiskCylinder.cube n
  let d := cellularDiskHomeomorph n
  let S : Set (MappingCylinder.Space f) := range (MappingCylinder.bottom f)
  let i : A ≃ₜ S := (MappingCylinder.bottom_closedEmbedding f).isEmbedding.toHomeomorph
  have hS : IsWeakHomotopyEquivalenceInclusion S := by
    have hbottom := MappingCylinder.bottom_weakHomotopyEquivalence f
      ((whiteheadCompatibility f).mp hf)
    have he : (MappingCylinder.bottom f).comp (i.symm : C(S, A)) = subspaceInclusion S := by
      ext z
      exact congrArg Subtype.val (i.apply_symm_apply z)
    change IsWeakHomotopyEquivalence (subspaceInclusion S)
    rw [← he]
    exact weakHomotopyEquivalence_comp (i.symm : C(S, A)) (MappingCylinder.bottom f)
      (homeomorph_weakHomotopyEquivalence i.symm) hbottom
  let bd (z : Sphere n) : CubeBoundary n :=
    ⟨e (boundaryInclusion n z), (DiskCylinder.cube_boundary n _).mpr
      (by
        change ‖z.val‖ = 1
        simpa only [Metric.mem_sphere, dist_zero_right] using z.property)⟩
  have hbd : Continuous bd :=
    (e.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  let F : C(Disk n, MappingCylinder.Space f) :=
    (MappingCylinder.top f).comp (v.comp (e : C(Disk n, UnitCube n)))
  let Hboundary : C(Sphere n × I, MappingCylinder.Space f) :=
    ⟨fun p ↦ MappingCylinder.cylinder f (u (bd p.1), σ p.2),
      (MappingCylinder.cylinder f).continuous.comp
        ((u.continuous.comp (hbd.comp continuous_fst)).prodMk
          (unitInterval.continuous_symm.comp continuous_snd))⟩
  obtain ⟨H, Hzero, Hside⟩ := diskCylinderExtension n F Hboundary (by
    intro z
    change MappingCylinder.cylinder f (u (bd z), σ 0) =
      MappingCylinder.top f (v (e (boundaryInclusion n z)))
    rw [unitInterval.symm_zero, MappingCylinder.cylinder_one, huv (bd z)])
  have Hside_one (z : Sphere n) :
      H (boundaryInclusion n z, 1) = MappingCylinder.bottom f (u (bd z)) := by
    rw [Hside]
    change MappingCylinder.cylinder f (u (bd z), σ 1) = _
    rw [unitInterval.symm_one]
    rfl
  let D : RelativeDiskMap n S :=
    ⟨⟨fun z ↦ H (d.symm z, 1),
        H.continuous.comp (d.symm.continuous.prodMk continuous_const)⟩, by
      intro z hz
      let y : Sphere n := ⟨z.val, by
        change ‖z.val‖ = 1 at hz
        simpa only [Metric.mem_sphere, dist_zero_right] using hz⟩
      change H (boundaryInclusion n y, 1) ∈ S
      rw [Hside_one]
      exact ⟨u (bd y), rfl⟩⟩
  obtain ⟨g, ⟨K⟩⟩ := diskReplacement _ S hS n D
  let q : C(UnitCube n, ClosedDisk n) := ((e.symm.trans d) : UnitCube n ≃ₜ ClosedDisk n)
  let w : C(UnitCube n, A) := (i.symm : C(S, A)).comp (g.comp q)
  have hq (z : UnitCube n) : d.symm (q z) = e.symm z :=
    d.symm_apply_apply _
  have hqb (z : UnitCube n) (hz : z ∈ CubeBoundary n) : q z ∈ DiskBoundary n := by
    change ‖(e.symm z).val‖ = 1
    apply (DiskCylinder.cube_boundary n _).mp
    simpa only [e, Homeomorph.apply_symm_apply] using hz
  have hw (z : UnitCube n) : MappingCylinder.bottom f (w z) = (g (q z)).val :=
    congrArg Subtype.val (i.apply_symm_apply (g (q z)))
  have Hcube_side (z : CubeBoundary n) (t : I) :
      H (e.symm z, t) = MappingCylinder.cylinder f (u z, σ t) := by
    have hz := hqb z z.property
    change ‖(e.symm z).val‖ = 1 at hz
    let y : Sphere n := ⟨(e.symm z).val, by
      simpa only [Metric.mem_sphere, dist_zero_right] using hz⟩
    have ey : bd y = z := Subtype.ext (e.apply_symm_apply z)
    change H (boundaryInclusion n y, t) = _
    rw [Hside]
    change MappingCylinder.cylinder f (u (bd y), σ t) = _
    rw [ey]
  have hKzero (z : UnitCube n) : K (0, q z) = H (e.symm z, 1) :=
    (K.apply_zero _).trans (congrArg (fun y ↦ H (y, 1)) (hq z))
  have hKone (z : UnitCube n) : K (1, q z) = MappingCylinder.bottom f (w z) :=
    (K.apply_one _).trans (hw z).symm
  refine ⟨w, ?_, ?_⟩
  · intro z
    apply (MappingCylinder.bottom_closedEmbedding f).isEmbedding.injective
    calc
      _ = K (1, q z) := (hKone z).symm
      _ = K (0, q z) := (K.eq_fst 1 (hqb z z.property)).trans (K.eq_fst 0 (hqb z z.property)).symm
      _ = H (e.symm z, 1) := hKzero z
      _ = _ := by rw [Hcube_side, unitInterval.symm_one]; rfl
  let r := MappingCylinder.retract f
  let mid : C(UnitCube n, B) :=
    ⟨fun z ↦ r (H (e.symm z, 1)),
      r.continuous.comp (H.continuous.comp (e.symm.continuous.prodMk continuous_const))⟩
  let L : v.HomotopyRel mid (CubeBoundary n) :=
    { toFun := fun p ↦ r (H (e.symm p.2, p.1))
      continuous_toFun := r.continuous.comp (H.continuous.comp
        ((e.symm.continuous.comp continuous_snd).prodMk continuous_fst))
      map_zero_left := by
        intro z
        change r (H (e.symm z, 0)) = v z
        rw [Hzero]
        change r (MappingCylinder.top f (v (e (e.symm z)))) = v z
        rw [MappingCylinder.retract_top, e.apply_symm_apply]
      map_one_left := fun _ ↦ rfl
      prop' := by
        intro t z hz
        change r (H (e.symm z, t)) = v z
        rw [Hcube_side ⟨z, hz⟩, MappingCylinder.retract_cylinder]
        exact huv ⟨z, hz⟩ }
  let R : mid.HomotopyRel (f.comp w) (CubeBoundary n) :=
    { toFun := fun p ↦ r (K (p.1, q p.2))
      continuous_toFun := r.continuous.comp (K.continuous.comp
        (continuous_fst.prodMk (q.continuous.comp continuous_snd)))
      map_zero_left := fun z ↦ congrArg r (hKzero z)
      map_one_left := fun z ↦ congrArg r (hKone z)
      prop' := by
        intro t z hz
        exact congrArg r ((K.eq_fst t (hqb z hz)).trans
          ((K.apply_zero (q z)).symm.trans (hKzero z))) }
  exact ⟨L.trans R⟩

private theorem isClosed_cubeBoundary (n : ℕ) : IsClosed (CubeBoundary n) := by
  have he : CubeBoundary n =
      ⋃ i : Fin n, {z : UnitCube n | z i = 0} ∪ {z : UnitCube n | z i = 1} := by
    ext z
    simp [Cube.boundary]
  rw [he]
  exact isClosed_iUnion_of_finite fun i ↦
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

private theorem prismBoundaryMap {n : ℕ} (a b : C(UnitCube n, A))
    (hab : ∀ z ∈ CubeBoundary n, a z = b z) :
    ∃ u : C(↥(CubeBoundary (n + 1)), A),
      (∀ z : CubeBoundary (n + 1),
        (DiskCylinder.cubeSucc n z).1 ∈ CubeBoundary n ∨ (DiskCylinder.cubeSucc n z).2 = 0 →
        u z = a (DiskCylinder.cubeSucc n z).1) ∧
      (∀ z : CubeBoundary (n + 1), (DiskCylinder.cubeSucc n z).2 = 1 →
        u z = b (DiskCylinder.cubeSucc n z).1) := by
  let e := DiskCylinder.cubeSucc n
  let sideAndBottom : Set (UnitCube (n + 1)) :=
    {z | (e z).1 ∈ CubeBoundary n ∨ (e z).2 = 0}
  let top : Set (UnitCube (n + 1)) := {z | (e z).2 = 1}
  have hs : IsClosed sideAndBottom :=
    ((isClosed_cubeBoundary n).preimage (continuous_fst.comp e.continuous)).union
      (isClosed_eq (continuous_snd.comp e.continuous) continuous_const)
  have ht : IsClosed top := isClosed_eq (continuous_snd.comp e.continuous) continuous_const
  let first : C(UnitCube (n + 1), UnitCube n) :=
    ContinuousMap.fst.comp (e : C(UnitCube (n + 1), UnitCube n × I))
  obtain ⟨g, hgs, hgt⟩ := exists_closed_pasting sideAndBottom top hs ht
    ((a.comp first).restrict sideAndBottom) ((b.comp first).restrict top) (by
      intro z hz ht
      change a (e z).1 = b (e z).1
      rcases hz with hz | hz
      · exact hab _ hz
      · exact (zero_ne_one (hz.symm.trans ht)).elim)
  have hmem (z : CubeBoundary (n + 1)) : z.val ∈ sideAndBottom ∪ top := by
    rcases (DiskCylinder.cubeSucc_boundary n z).mp z.property with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  let inc : C(↥(CubeBoundary (n + 1)), ↥(sideAndBottom ∪ top)) :=
    ⟨fun z ↦ ⟨z.val, hmem z⟩, continuous_subtype_val.subtype_mk hmem⟩
  exact ⟨g.comp inc, fun z hz ↦ hgs z hz, fun z hz ↦ hgt z hz⟩

/-- A lift on the entire boundary of the prism recovers a homotopy in the source. -/
private theorem homotopyRel_of_hasLift {f : C(A, B)} (hf : HasLift f) {n : ℕ}
    {a b : C(UnitCube n, A)} (hab : ∀ z ∈ CubeBoundary n, a z = b z)
    (H : (f.comp a).HomotopyRel (f.comp b) (CubeBoundary n)) :
    Nonempty (a.HomotopyRel b (CubeBoundary n)) := by
  obtain ⟨u, hu₀, hu₁⟩ := prismBoundaryMap a b hab
  let e := DiskCylinder.cubeSucc n
  let v : C(UnitCube (n + 1), B) :=
    H.toContinuousMap.comp (ContinuousMap.prodSwap.comp
      (e : C(UnitCube (n + 1), UnitCube n × I)))
  have huv (z : CubeBoundary (n + 1)) : f (u z) = v z := by
    change f (u z) = H ((e z).2, (e z).1)
    rcases (DiskCylinder.cubeSucc_boundary n z).mp z.property with hs | h₀ | h₁
    · rw [hu₀ z (Or.inl hs)]
      exact (H.eq_fst _ hs).symm
    · rw [hu₀ z (Or.inr h₀)]
      change (f.comp a) (e z).1 = H ((e z).2, (e z).1)
      rw [h₀, H.apply_zero]
    · rw [hu₁ z h₁]
      change (f.comp b) (e z).1 = H ((e z).2, (e z).1)
      rw [h₁, H.apply_one]
  obtain ⟨w, hw, _⟩ := hf (n + 1) u v huv
  have hzero (z : UnitCube n) :
      e.symm (z, 0) ∈ CubeBoundary (n + 1) := by
    rw [DiskCylinder.cubeSucc_boundary]
    exact Or.inr (Or.inl rfl)
  have hone (z : UnitCube n) :
      e.symm (z, 1) ∈ CubeBoundary (n + 1) := by
    rw [DiskCylinder.cubeSucc_boundary]
    exact Or.inr (Or.inr rfl)
  have hside (z : UnitCube n) (t : I) (hz : z ∈ CubeBoundary n) :
      e.symm (z, t) ∈ CubeBoundary (n + 1) := by
    rw [DiskCylinder.cubeSucc_boundary]
    exact Or.inl hz
  exact ⟨{
    toFun := fun p ↦ w (e.symm (p.2, p.1))
    continuous_toFun := w.continuous.comp (e.symm.continuous.comp
      (continuous_snd.prodMk continuous_fst))
    map_zero_left := fun z ↦ (hw ⟨_, hzero z⟩).trans (hu₀ ⟨_, hzero z⟩ (Or.inr rfl))
    map_one_left := fun z ↦ (hw ⟨_, hone z⟩).trans (hu₁ ⟨_, hone z⟩ rfl)
    prop' := fun t z hz ↦ (hw ⟨_, hside z t hz⟩).trans
      (hu₀ ⟨_, hside z t hz⟩ (Or.inl hz)) }⟩

private theorem not_mem_cubeBoundary_zero (z : UnitCube 0) : z ∉ CubeBoundary 0 :=
  fun ⟨i, _⟩ ↦ Fin.elim0 i

private theorem bijective_piZeroMap_of_hasLift {f : C(A, B)} (hf : HasLift f) :
    Function.Bijective (piZeroMap f) := by
  let z : UnitCube 0 := fun i ↦ Fin.elim0 i
  constructor
  · intro c₀ c₁ hc
    obtain ⟨x₀, rfl⟩ := ZerothHomotopy.mk_surjective c₀
    obtain ⟨x₁, rfl⟩ := ZerothHomotopy.mk_surjective c₁
    have hc' : ZerothHomotopy.mk (f x₀) = ZerothHomotopy.mk (f x₁) := hc
    obtain ⟨p⟩ : Joined (f x₀) (f x₁) := Quotient.exact hc'
    let a : C(UnitCube 0, A) := ContinuousMap.const _ x₀
    let b : C(UnitCube 0, A) := ContinuousMap.const _ x₁
    let H : (f.comp a).HomotopyRel (f.comp b) (CubeBoundary 0) :=
      { toFun := fun p' ↦ p p'.1
        continuous_toFun := p.continuous.comp continuous_fst
        map_zero_left := fun _ ↦ p.source
        map_one_left := fun _ ↦ p.target
        prop' := fun _ z hz ↦ (not_mem_cubeBoundary_zero z hz).elim }
    obtain ⟨K⟩ := homotopyRel_of_hasLift hf
      (fun z hz ↦ (not_mem_cubeBoundary_zero z hz).elim) H
    exact ZerothHomotopy.sound
      ⟨⟨fun t ↦ K (t, z), K.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        K.apply_zero z, K.apply_one z⟩
  · intro c
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective c
    let u : C(↥(CubeBoundary 0), A) :=
      ⟨fun z ↦ (not_mem_cubeBoundary_zero z z.property).elim,
        continuous_iff_continuousAt.mpr (fun z ↦ (not_mem_cubeBoundary_zero z z.property).elim)⟩
    obtain ⟨w, _, ⟨H⟩⟩ := hf 0 u (ContinuousMap.const _ y)
      (fun z ↦ (not_mem_cubeBoundary_zero z z.property).elim)
    exact ⟨ZerothHomotopy.mk (w z), (ZerothHomotopy.sound
      ⟨⟨fun t ↦ H (t, z), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        H.apply_zero z, H.apply_one z⟩).symm⟩

private theorem bijective_piSuccMap_of_hasLift {f : C(A, B)} (hf : HasLift f)
    (n : ℕ) (x : A) : Function.Bijective (piSuccMap n (⟨f, rfl⟩ : BasedMap x (f x))) := by
  let f₀ : BasedMap x (f x) := ⟨f, rfl⟩
  constructor
  · intro ca cb eqImage
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective ca
    obtain ⟨b, rfl⟩ := Quotient.mk_surjective cb
    have eqCubes : (Quotient.mk _ (cubeMap f₀ a) : PiSucc n (f x)) =
        Quotient.mk _ (cubeMap f₀ b) := eqImage
    obtain ⟨H⟩ : GenLoop.Homotopic (cubeMap f₀ a) (cubeMap f₀ b) := Quotient.exact eqCubes
    exact Quotient.sound (homotopyRel_of_hasLift hf
      (fun z hz ↦ (GenLoop.boundary a z hz).trans (GenLoop.boundary b z hz).symm) H)
  · intro c
    obtain ⟨v, rfl⟩ := Quotient.mk_surjective c
    obtain ⟨w, hw, H⟩ := hf (n + 1) (ContinuousMap.const _ x) v.val
      (fun z ↦ (GenLoop.boundary v z z.property).symm)
    let b : CubeMap (n + 1) x := ⟨w, fun z hz ↦ hw ⟨z, hz⟩⟩
    refine ⟨Quotient.mk _ b, ?_⟩
    exact (Quotient.sound (s := GenLoop.Homotopic.setoid _ _)
      (show GenLoop.Homotopic v (cubeMap f₀ b) from H)).symm

/-- A weak equivalence is precisely a map with relative lifts up to homotopy for all cubes. -/
theorem weakEquivalence_iff_hasRelativeCubeLifting {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    IsWeakEquivalence f ↔ HasLift f :=
  ⟨hasLift_of_weakEquivalence f,
    fun h ↦ ⟨bijective_piZeroMap_of_hasLift h, bijective_piSuccMap_of_hasLift h⟩⟩

end KTheoryFoundations.Topology.RelativeCubeLifting
