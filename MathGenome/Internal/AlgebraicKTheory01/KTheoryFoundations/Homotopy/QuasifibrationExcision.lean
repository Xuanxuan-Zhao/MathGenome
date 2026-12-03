import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Models
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.QuasifibrationExcision
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead

/-!
# Excision for quasifibrations

A relative disk test in the path fiber is subdivided using a Lebesgue number.
Local quasifibration gives a weak lifting comparison on each time slab.
The lifted path family reaches a single distinguished neighborhood of the endpoint.
-/

noncomputable section

open scoped unitInterval Topology

namespace KTheoryFoundations.Homotopy

open TopologyModelSpec
open KTheoryFoundations.Topology (whiteheadCompatibility)

abbrev StrictFiber := @QuasifibrationExcisionSpec.StrictFiber
abbrev strictFiberInclusion := @QuasifibrationExcisionSpec.strictFiberInclusion
abbrev IsQuasifibration := @QuasifibrationExcisionSpec.IsQuasifibration
abbrev restrictProjection := @QuasifibrationExcisionSpec.restrictProjection

section RelativeDisks

open P202.Cellular
open P202.Topology (cellularDiskHomeomorph diskCylinderExtension)
open P202Specs.Topology (subspaceInclusion)
open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The relative homotopy lifting property against all sphere inclusions.
The lift has the prescribed boundary, and the comparison homotopy fixes it. -/
def HasRelativeDiskLifting (f : C(X, Y)) : Prop :=
  ∀ (n : ℕ) (a : C(Sphere n, X)) (b : C(Disk n, Y)),
    ∀ (_ : ∀ z, f (a z) = b (boundaryInclusion n z)),
    ∃ c : C(Disk n, X), (∀ z, c (boundaryInclusion n z) = a z) ∧
      b.HomotopicRel (f.comp c) (range (boundaryInclusion n))

set_option backward.isDefEq.respectTransparency false in
/-- Disk replacement in the mapping cylinder gives relative homotopy lifting
for a weak equivalence of arbitrary spaces. -/
theorem hasRelativeDiskLifting_of_weakEquivalence (f : C(X, Y))
    (hf : IsWeakEquivalence f) : HasRelativeDiskLifting f := by
  intro n a b h
  let M := P202.Topology.MappingCylinder.Space f
  let j := P202.Topology.MappingCylinder.bottom f
  let k := P202.Topology.MappingCylinder.top f
  let r := P202.Topology.MappingCylinder.retract f
  let V : C(X × I, M) := P202.Topology.MappingCylinder.cylinder f
  let S := range j
  let e : X ≃ₜ S := (P202.Topology.MappingCylinder.bottom_closedEmbedding f).isEmbedding.toHomeomorph
  have hi : j.comp (e.symm : C(S, X)) = subspaceInclusion S := by
    ext z
    exact congrArg Subtype.val (e.apply_symm_apply z)
  have hweak : P202Specs.Topology.IsWeakHomotopyEquivalenceInclusion S := by
    change P202Specs.Topology.IsWeakHomotopyEquivalence (subspaceInclusion S)
    rw [← hi]
    exact P202.Topology.weakHomotopyEquivalence_comp _ _
      (P202.Topology.homeomorph_weakHomotopyEquivalence e.symm)
      (P202.Topology.MappingCylinder.bottom_weakHomotopyEquivalence f
        ((whiteheadCompatibility f).mp hf))
  let boundarySlide : C(Sphere n × I, M) :=
    V.comp ⟨fun z ↦ (a z.1, unitInterval.symm z.2),
      (a.continuous.comp continuous_fst).prodMk (unitInterval.continuous_symm.comp continuous_snd)⟩
  have hs₀ (z : Sphere n) : boundarySlide (z, 0) = (k.comp b) (boundaryInclusion n z) := by
    change V (a z, unitInterval.symm 0) = k (b (boundaryInclusion n z))
    rw [unitInterval.symm_zero, ← h z]
    exact P202.Topology.MappingCylinder.cylinder_one f _
  obtain ⟨D, hD₀, hDs⟩ := diskCylinderExtension n (k.comp b) boundarySlide hs₀
  let D₁ : C(Disk n, M) := D.comp ⟨fun z ↦ (z, 1), continuous_id.prodMk continuous_const⟩
  have hD₁ (z : Sphere n) : D₁ (boundaryInclusion n z) = j (a z) := by
    change D (boundaryInclusion n z, 1) = _
    rw [hDs]
    change V (a z, unitInterval.symm 1) = _
    rw [unitInterval.symm_one]
    rfl
  let eD := cellularDiskHomeomorph n
  let A : P202Specs.Topology.RelativeDiskMap n S :=
    ⟨D₁.comp (eD.symm : C(P202Specs.Topology.ClosedDisk n, Disk n)), by
      intro z hz
      let s : Sphere n := ⟨z.val, by
        simpa only [Metric.mem_sphere, dist_zero_right] using
          (show ‖z.val‖ = 1 from hz)⟩
      have ez : eD.symm z = boundaryInclusion n s := rfl
      exact ⟨a s, (show D₁ (eD.symm z) = j (a s) from ez ▸ hD₁ s).symm⟩⟩
  obtain ⟨c₁, ⟨H⟩⟩ := P202.Topology.diskReplacement M S hweak n A
  let c := (e.symm : C(S, X)).comp (c₁.comp (eD : C(Disk n, P202Specs.Topology.ClosedDisk n)))
  have memBoundary (z : Sphere n) : eD (boundaryInclusion n z) ∈ P202Specs.Topology.DiskBoundary n := by
    change ‖z.val‖ = 1
    simpa only [Metric.mem_sphere, dist_zero_right] using z.property
  have hA (z : Disk n) : A.val (eD z) = D₁ z := by
    change D₁ (eD.symm (eD z)) = D₁ z
    rw [eD.symm_apply_apply]
  have hjc (z : Disk n) : H (1, eD z) = j (c z) := by
    rw [H.apply_one]
    change (c₁ (eD z)).val = (j.comp (e.symm : C(S, X))) (c₁ (eD z))
    rw [hi]
    rfl
  have hca (z : Sphere n) : c (boundaryInclusion n z) = a z := by
    apply P202.Topology.MappingCylinder.bottom_injective f
    rw [← hjc, H.eq_fst _ (memBoundary z), hA, hD₁]
  let pre : b.HomotopyRel (r.comp D₁) (range (boundaryInclusion n)) :=
    { toFun := fun p ↦ r (D (p.2, p.1))
      continuous_toFun := r.continuous.comp (D.continuous.comp (continuous_snd.prodMk continuous_fst))
      map_zero_left := fun z ↦ by
        change r (D (z, 0)) = b z
        rw [hD₀]
        rfl
      map_one_left := fun _ ↦ rfl
      prop' := by
        intro t z hz
        obtain ⟨s, rfl⟩ := hz
        change r (D (boundaryInclusion n s, t)) = b (boundaryInclusion n s)
        rw [hDs]
        exact h s }
  let post : (r.comp D₁).HomotopyRel (f.comp c) (range (boundaryInclusion n)) :=
    { toFun := fun p ↦ r (H (p.1, eD p.2))
      continuous_toFun := r.continuous.comp (H.continuous.comp
        (continuous_fst.prodMk (eD.continuous.comp continuous_snd)))
      map_zero_left := fun z ↦ by
        change r (H (0, eD z)) = r (D₁ z)
        rw [H.apply_zero, hA]
      map_one_left := fun z ↦ by
        change r (H (1, eD z)) = f (c z)
        rw [hjc]
        rfl
      prop' := by
        intro t z hz
        obtain ⟨s, rfl⟩ := hz
        change r (H (t, eD (boundaryInclusion n s))) = r (D₁ (boundaryInclusion n s))
        rw [H.eq_fst _ (memBoundary s), hA] }
  exact ⟨c, hca, ⟨pre.trans post⟩⟩

end RelativeDisks

section CylinderDisks

open P202.Cellular
open P202.Topology (exists_closed_pasting)
open P202.Topology.DiskCylinder
open Set

private def diskWall (n : ℕ) : Set (Disk n × I) :=
  ({z | ‖z.1.val‖ = 1} ∪ {z | z.2 = 0}) ∪ {z | z.2 = 1}

private def diskSide {n : ℕ} (z : Sphere n) (t : I) : diskWall n :=
  ⟨(boundaryInclusion n z, t), Or.inl (Or.inl (by
    change ‖z.val‖ = 1
    simpa only [Metric.mem_sphere, dist_zero_right] using z.property))⟩

private def diskBottom {n : ℕ} (z : Disk n) : diskWall n :=
  ⟨(z, 0), Or.inl (Or.inr rfl)⟩

private def diskTop {n : ℕ} (z : Disk n) : diskWall n :=
  ⟨(z, 1), Or.inr rfl⟩

private def sphereToDiskWall (n : ℕ) : C(Sphere (n + 1), diskWall n) :=
  ⟨fun s ↦ ⟨parametrization n (boundaryInclusion (n + 1) s), by
    have hs := (parametrization_boundary n (boundaryInclusion (n + 1) s)).mp
      (show ‖s.val‖ = 1 from by
        simpa only [Metric.mem_sphere, dist_zero_right] using s.property)
    exact hs.elim (fun h ↦ Or.inl (Or.inl h))
      (fun h ↦ h.elim (fun h ↦ Or.inl (Or.inr h)) Or.inr)⟩,
    ((parametrization n).continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩

private def diskWallToSphere (n : ℕ) (p : diskWall n) : Sphere (n + 1) :=
  ⟨((parametrization n).symm p.val).val, by
    rw [Metric.mem_sphere, dist_zero_right, parametrization_boundary,
      (parametrization n).apply_symm_apply]
    rcases p.property with (hs | h₀) | h₁
    · exact Or.inl hs
    · exact Or.inr (Or.inl h₀)
    · exact Or.inr (Or.inr h₁)⟩

private theorem sphereToDiskWall_diskWallToSphere (n : ℕ) (p : diskWall n) :
    sphereToDiskWall n (diskWallToSphere n p) = p :=
  Subtype.ext ((parametrization n).apply_symm_apply p.val)

set_option backward.isDefEq.respectTransparency false in
/-- Paste a boundary map on a round disk times an interval from its two
ends and its side, provided the given maps agree on their intersections. -/
private theorem exists_diskWallMap {Z : Type*} [TopologicalSpace Z] {n : ℕ}
    (lo hi : C(Disk n, Z)) (side : C(Sphere n × I, Z))
    (hlo : ∀ s, side (s, 0) = lo (boundaryInclusion n s))
    (hhi : ∀ s, side (s, 1) = hi (boundaryInclusion n s)) :
    ∃ wall : C(diskWall n, Z),
      (∀ p, wall (diskBottom p) = lo p) ∧ (∀ p, wall (diskTop p) = hi p) ∧
        ∀ s t, wall (diskSide s t) = side (s, t) := by
  let S : Set (Disk n × I) := {p | ‖p.1.val‖ = 1}
  let B : Set (Disk n × I) := {p | p.2 = 0}
  let T : Set (Disk n × I) := {p | p.2 = 1}
  have hS : IsClosed S := isClosed_eq ((continuous_subtype_val.comp continuous_fst).norm)
    continuous_const
  have hB : IsClosed B := isClosed_eq continuous_snd continuous_const
  have hT : IsClosed T := isClosed_eq continuous_snd continuous_const
  let boundaryPoint (p : S) : Sphere n := ⟨p.val.1.val, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact p.property⟩
  let sMap : C(S, Z) :=
    side.comp ⟨fun p ↦ (boundaryPoint p, p.val.2),
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)⟩
  let bMap : C(B, Z) := lo.comp ⟨fun p ↦ p.val.1, continuous_fst.comp continuous_subtype_val⟩
  let tMap : C(T, Z) := hi.comp ⟨fun p ↦ p.val.1, continuous_fst.comp continuous_subtype_val⟩
  obtain ⟨L, hLs, hLb⟩ := exists_closed_pasting S B hS hB sMap bMap (by
    intro p hs hb
    change p.2 = 0 at hb
    change side (boundaryPoint ⟨p, hs⟩, p.2) = lo p.1
    rw [hb, hlo]
    rfl)
  obtain ⟨W, hWL, hWT⟩ := exists_closed_pasting (S ∪ B) T (hS.union hB) hT L tMap (by
    intro p hL ht
    change p.2 = 1 at ht
    rcases hL with hs | hb
    · rw [hLs]
      change side (boundaryPoint ⟨p, hs⟩, p.2) = hi p.1
      rw [ht, hhi]
      rfl
    · change p.2 = 0 at hb
      exact (zero_ne_one (hb.symm.trans ht)).elim)
  refine ⟨W, ?_, ?_, ?_⟩
  · intro p
    change W ⟨(p, 0), Or.inl (Or.inr rfl)⟩ = _
    exact (hWL (p, 0) (Or.inr rfl)).trans (hLb (p, 0) rfl)
  · intro p
    change W ⟨(p, 1), Or.inr rfl⟩ = _
    exact hWT (p, 1) rfl
  · intro s t
    have hs : (boundaryInclusion n s, t) ∈ S := by
      change ‖s.val‖ = 1
      simpa only [Metric.mem_sphere, dist_zero_right] using s.property
    exact (hWL _ (Or.inl hs)).trans (hLs _ hs)

end CylinderDisks

section DiskLiftingHomotopyGroups

open P202.Cellular
open P202.Topology.DiskCylinder
open P202Specs.Topology (cubeMap)
open scoped _root_.Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private def sphereOfCubeBoundary {n : ℕ} (z : I^(Fin n)) (hz : z ∈ Cube.boundary (Fin n)) :
    Sphere n :=
  ⟨((cube n).symm z).val, by
    rw [Metric.mem_sphere, dist_zero_right, ← cube_boundary]
    simpa using hz⟩

private theorem boundaryInclusion_sphereOfCubeBoundary {n : ℕ}
    (z : I^(Fin n)) (hz : z ∈ Cube.boundary (Fin n)) :
    boundaryInclusion n (sphereOfCubeBoundary z hz) = (cube n).symm z := rfl

private theorem cube_boundaryInclusion {n : ℕ} (z : Sphere n) :
    cube n (boundaryInclusion n z) ∈ Cube.boundary (Fin n) := by
  rw [cube_boundary]
  change ‖z.val‖ = 1
  simpa only [Metric.mem_sphere, dist_zero_right] using z.property

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Relative lifting of disks gives both injectivity and surjectivity on all
positive homotopy groups. The extra interval in a homotopy is the cylinder
coordinate in an actual disk of one higher dimension. -/
theorem piSuccMap_bijective_of_relativeDiskLifting (f : C(X, Y))
    (hf : HasRelativeDiskLifting f) (n : ℕ) (x : X) :
    Function.Bijective (piSuccMap n (⟨f, rfl⟩ : BasedMap x (f x))) := by
  let d := n + 1
  let f₀ : BasedMap x (f x) := ⟨f, rfl⟩
  constructor
  · rintro ⟨p⟩ ⟨q⟩ h
    change Quotient.mk _ (cubeMap f₀ p) = Quotient.mk _ (cubeMap f₀ q) at h
    obtain ⟨H⟩ : GenLoop.Homotopic (cubeMap f₀ p) (cubeMap f₀ q) := Quotient.exact h
    let pD : C(Disk d, X) := p.val.comp (cube d : C(Disk d, I^(Fin d)))
    let qD : C(Disk d, X) := q.val.comp (cube d : C(Disk d, I^(Fin d)))
    obtain ⟨W, hW₀, hW₁, hWs⟩ := exists_diskWallMap pD qD
      (ContinuousMap.const (Sphere d × I) x)
      (fun s ↦ (GenLoop.boundary p _ (cube_boundaryInclusion s)).symm)
      (fun s ↦ (GenLoop.boundary q _ (cube_boundaryInclusion s)).symm)
    let e := parametrization d
    let J : C(Disk d × I, Y) :=
      H.toContinuousMap.comp ⟨fun z ↦ (z.2, cube d z.1),
        continuous_snd.prodMk ((cube d).continuous.comp continuous_fst)⟩
    let B := J.comp (e : C(Disk (d + 1), Disk d × I))
    have he (z : diskWall d) : f (W z) = J z.val := by
      rcases z with ⟨⟨z, t⟩, hz⟩
      rcases hz with (hs | ht) | ht
      · let s : Sphere d := ⟨z.val, by rwa [Metric.mem_sphere, dist_zero_right]⟩
        change f (W (diskSide s t)) = H (t, cube d (boundaryInclusion d s))
        rw [hWs, H.eq_fst _ (cube_boundaryInclusion s)]
        exact (congrArg f (GenLoop.boundary p _ (cube_boundaryInclusion s))).symm
      · change t = 0 at ht
        subst t
        change f (W (diskBottom z)) = H (0, cube d z)
        rw [hW₀, H.apply_zero]
        rfl
      · change t = 1 at ht
        subst t
        change f (W (diskTop z)) = H (1, cube d z)
        rw [hW₁, H.apply_one]
        rfl
    obtain ⟨L, hL, _⟩ := hf (d + 1) (W.comp (sphereToDiskWall d)) B
      (fun s ↦ he (sphereToDiskWall d s))
    have hL' (z : diskWall d) : L (e.symm z.val) = W z := by
      change L (boundaryInclusion (d + 1) (diskWallToSphere d z)) = W z
      rw [hL]
      change W (sphereToDiskWall d (diskWallToSphere d z)) = W z
      rw [sphereToDiskWall_diskWallToSphere]
    let K : C(I × (I^(Fin d)), X) :=
      L.comp ⟨fun z ↦ e.symm ((cube d).symm z.2, z.1), e.continuous_invFun.comp
        (((cube d).continuous_invFun.comp continuous_snd).prodMk continuous_fst)⟩
    apply Quotient.sound
    change GenLoop.Homotopic p q
    refine ⟨{ toContinuousMap := K
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro z
      change L (e.symm ((cube d).symm z, 0)) = p z
      rw [show L (e.symm ((cube d).symm z, 0)) = W (diskBottom ((cube d).symm z)) from hL' (diskBottom ((cube d).symm z)),
        hW₀]
      change p (cube d ((cube d).symm z)) = p z
      rw [(cube d).apply_symm_apply]
    · intro z
      change L (e.symm ((cube d).symm z, 1)) = q z
      rw [show L (e.symm ((cube d).symm z, 1)) = W (diskTop ((cube d).symm z)) from hL' (diskTop ((cube d).symm z)),
        hW₁]
      change q (cube d ((cube d).symm z)) = q z
      rw [(cube d).apply_symm_apply]
    · intro t z hz
      let s := sphereOfCubeBoundary z hz
      change L (e.symm ((cube d).symm z, t)) = p z
      rw [show L (e.symm ((cube d).symm z, t)) = W (diskSide s t) from hL' (diskSide s t), hWs]
      exact (GenLoop.boundary p z hz).symm
  · rintro ⟨q⟩
    let B : C(Disk d, Y) := q.val.comp (cube d : C(Disk d, I^(Fin d)))
    obtain ⟨L, hL, ⟨H⟩⟩ := hf d (ContinuousMap.const (Sphere d) x) B
      (fun s ↦ (GenLoop.boundary q _ (cube_boundaryInclusion s)).symm)
    let p : GenLoop (Fin d) X x :=
      ⟨L.comp ((cube d).symm : C(I^(Fin d), Disk d)), fun z hz ↦ hL (sphereOfCubeBoundary z hz)⟩
    refine ⟨Quotient.mk _ p, Quotient.sound ?_⟩
    change GenLoop.Homotopic (cubeMap f₀ p) q
    apply GenLoop.Homotopic.symm
    refine ⟨{ toFun := fun z ↦ H (z.1, (cube d).symm z.2)
              continuous_toFun := H.continuous.comp
                (continuous_fst.prodMk ((cube d).continuous_invFun.comp continuous_snd))
              map_zero_left := ?_
              map_one_left := fun z ↦ H.apply_one ((cube d).symm z)
              prop' := ?_ }⟩
    · intro z
      rw [H.apply_zero]
      change q (cube d ((cube d).symm z)) = q z
      rw [(cube d).apply_symm_apply]
    · intro t z hz
      have hmem : (cube d).symm z ∈ Set.range (boundaryInclusion d) :=
        ⟨sphereOfCubeBoundary z hz, rfl⟩
      change H (t, (cube d).symm z) = q z
      rw [H.eq_fst _ hmem]
      change q (cube d ((cube d).symm z)) = q z
      rw [(cube d).apply_symm_apply]

end DiskLiftingHomotopyGroups

section RelativeDiskComponents

open P202.Cellular
open P202.Topology.DiskCylinder

private theorem diskWall_cases {n : ℕ} (P : diskWall n → Prop)
    (hS : ∀ s t, P (diskSide s t)) (hB : ∀ z, P (diskBottom z))
    (hT : ∀ z, P (diskTop z)) (z : diskWall n) : P z := by
  obtain ⟨⟨z, t⟩, hz⟩ := z
  rcases hz with (hs | ht) | ht
  · let s : Sphere n := ⟨z.val, by rwa [Metric.mem_sphere, dist_zero_right]⟩
    exact hS s t
  · change t = 0 at ht
    subst t
    exact hB z
  · change t = 1 at ht
    subst t
    exact hT z

private instance : IsEmpty (Sphere 0) :=
  ⟨fun z ↦ by
    have hz := z.property
    rw [Metric.mem_sphere, dist_zero_right, Subsingleton.elim z.val 0, norm_zero] at hz
    exact zero_ne_one hz⟩

private def diskZeroPoint : Disk 0 :=
  ⟨0, by simp⟩

set_option backward.isDefEq.respectTransparency false in
/-- Relative lifting in dimensions zero and one gives a bijection on path
components. -/
theorem piZeroMap_bijective_of_relativeDiskLifting {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (hf : HasRelativeDiskLifting f) : Function.Bijective (piZeroMap f) := by
  constructor
  · intro P Q h
    obtain ⟨p, rfl⟩ := ZerothHomotopy.mk_surjective P
    obtain ⟨q, rfl⟩ := ZerothHomotopy.mk_surjective Q
    change ZerothHomotopy.mk (f p) = ZerothHomotopy.mk (f q) at h
    obtain ⟨c⟩ : Joined (f p) (f q) := Quotient.exact h
    obtain ⟨W, hW₀, hW₁, _⟩ := exists_diskWallMap (ContinuousMap.const (Disk 0) p)
      (ContinuousMap.const (Disk 0) q)
      ⟨fun z ↦ isEmptyElim z.1, continuous_of_discreteTopology⟩
      (fun w ↦ isEmptyElim w) (fun w ↦ isEmptyElim w)
    let e := parametrization 0
    let B := c.toContinuousMap.comp (ContinuousMap.snd.comp (e : C(Disk 1, Disk 0 × I)))
    have hW (z : diskWall 0) : f (W z) = c z.val.2 := by
      apply diskWall_cases (fun z ↦ f (W z) = c z.val.2) (fun w ↦ isEmptyElim w) _ _ z
      · intro z
        change f (W (diskBottom z)) = c 0
        rw [hW₀, c.source]
        rfl
      · intro z
        change f (W (diskTop z)) = c 1
        rw [hW₁, c.target]
        rfl
    obtain ⟨L, hL, _⟩ := hf 1 (W.comp (sphereToDiskWall 0)) B
      (fun w ↦ hW (sphereToDiskWall 0 w))
    have hL' (z : diskWall 0) : L (e.symm z.val) = W z := by
      change L (boundaryInclusion 1 (diskWallToSphere 0 z)) = _
      rw [hL]
      change W (sphereToDiskWall 0 (diskWallToSphere 0 z)) = _
      rw [sphereToDiskWall_diskWallToSphere]
    refine ZerothHomotopy.sound
      ⟨⟨fun t ↦ L (e.symm (diskZeroPoint, t)),
        L.continuous.comp (e.continuous_invFun.comp (continuous_const.prodMk continuous_id))⟩,
        (hL' (diskBottom diskZeroPoint)).trans (hW₀ diskZeroPoint),
        (hL' (diskTop diskZeroPoint)).trans (hW₁ diskZeroPoint)⟩
  · intro Q
    obtain ⟨q, rfl⟩ := ZerothHomotopy.mk_surjective Q
    obtain ⟨L, _, ⟨H⟩⟩ := hf 0
      ⟨isEmptyElim, continuous_of_discreteTopology⟩ (ContinuousMap.const (Disk 0) q)
      (fun w ↦ isEmptyElim w)
    exact ⟨ZerothHomotopy.mk (L diskZeroPoint), (ZerothHomotopy.sound (H.evalAt diskZeroPoint)).symm⟩

/-- Relative disk lifting detects weak equivalences of arbitrary spaces. -/
theorem isWeakEquivalence_of_relativeDiskLifting {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (hf : HasRelativeDiskLifting f) :
    IsWeakEquivalence f :=
  ⟨piZeroMap_bijective_of_relativeDiskLifting f hf,
    piSuccMap_bijective_of_relativeDiskLifting f hf⟩

end RelativeDiskComponents


section PathFamilies

open P202.Cellular
open P202.Topology (diskCylinderExtension)
open P202.Topology.DiskCylinder

variable {Y : Type*} [TopologicalSpace Y]

set_option backward.isDefEq.respectTransparency false in
/-- Extend a homotopy of a continuous path family with both endpoints and the
path family on the boundary prescribed. -/
private theorem extendPathFamily (n : ℕ) (p : C(Disk n, C(I, Y)))
    (s q : C(I × Disk n, Y)) (b : C(I × Sphere n, C(I, Y)))
    (hs₀ : ∀ z, s (0, z) = p z 0) (hq₀ : ∀ z, q (0, z) = p z 1)
    (hb₀ : ∀ w, b (0, w) = p (boundaryInclusion n w))
    (hbs : ∀ w t, b (t, w) 0 = s (t, boundaryInclusion n w))
    (hbq : ∀ w t, b (t, w) 1 = q (t, boundaryInclusion n w)) :
    ∃ G : C(I × Disk n, C(I, Y)),
      (∀ z, G (0, z) = p z) ∧ (∀ t z, G (t, z) 0 = s (t, z)) ∧
        (∀ t z, G (t, z) 1 = q (t, z)) ∧
        ∀ (w : Sphere n) t, G (t, boundaryInclusion n w) = b (t, w) := by
  let e := parametrization n
  let L : C(Disk n, C(I, Y)) :=
    (s.comp ⟨fun z : Disk n × I ↦ (z.2, z.1), continuous_snd.prodMk continuous_fst⟩).curry
  let U : C(Disk n, C(I, Y)) :=
    (q.comp ⟨fun z : Disk n × I ↦ (z.2, z.1), continuous_snd.prodMk continuous_fst⟩).curry
  let S : C(Sphere n × I, C(I, Y)) :=
    (b.uncurry.comp ⟨fun z : (Sphere n × I) × I ↦ ((z.2, z.1.1), z.1.2),
      by fun_prop⟩).curry
  obtain ⟨W, hW₀, hW₁, hWs⟩ := exists_diskWallMap L U S
    (fun w ↦ ContinuousMap.ext fun t ↦ hbs w t)
    (fun w ↦ ContinuousMap.ext fun t ↦ hbq w t)
  let wall := sphereToDiskWall n
  let Q : C(Sphere (n + 1) × I, Y) := (W.comp wall).uncurry
  let P : C(Disk (n + 1), Y) := p.uncurry.comp (e : C(Disk (n + 1), Disk n × I))
  have hW (z : diskWall n) : W z 0 = p z.val.1 z.val.2 := by
    apply diskWall_cases (fun z ↦ W z 0 = p z.val.1 z.val.2) _ _ _ z
    · intro w t
      rw [hWs]
      exact DFunLike.congr_fun (hb₀ w) t
    · intro z
      rw [hW₀]
      exact hs₀ z
    · intro z
      rw [hW₁]
      exact hq₀ z
  obtain ⟨D, hD₀, hDs⟩ := diskCylinderExtension (n + 1) P Q
    (fun w ↦ hW (wall w))
  let G : C(I × Disk n, C(I, Y)) :=
    (D.comp ⟨fun z : (I × Disk n) × I ↦ (e.symm (z.1.2, z.2), z.1.1),
      (e.continuous_invFun.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_fst.comp continuous_fst)⟩).curry
  have hG (z : diskWall n) (t : I) : D (e.symm z.val, t) = W z t := by
    change D (boundaryInclusion (n + 1) (diskWallToSphere n z), t) = _
    rw [hDs]
    change W (wall (diskWallToSphere n z)) t = _
    rw [sphereToDiskWall_diskWallToSphere]
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro z
    ext r
    change D (e.symm (z, r), 0) = p z r
    rw [hD₀]
    change p.uncurry (e (e.symm (z, r))) = _
    rw [e.apply_symm_apply]
    rfl
  · intro t z
    change D (e.symm (z, 0), t) = s (t, z)
    rw [show D (e.symm (z, 0), t) = W (diskBottom z) t from hG (diskBottom z) t, hW₀]
    rfl
  · intro t z
    change D (e.symm (z, 1), t) = q (t, z)
    rw [show D (e.symm (z, 1), t) = W (diskTop z) t from hG (diskTop z) t, hW₁]
    rfl
  · intro w t
    ext r
    change D (e.symm (boundaryInclusion n w, r), t) = b (t, w) r
    rw [show D (e.symm (boundaryInclusion n w, r), t) = W (diskSide w r) t from
      hG (diskSide w r) t, hWs]
    rfl

end PathFamilies

section WeakEquivalence

open P202Specs.Topology
open P202.Topology (componentMap_comp higherComponents higherInduced_comp cubeClass_surjective)
open P202.Topology.CubeCollar

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private theorem weakEquivalence_comp (f : C(X, Y)) (g : C(Y, Z))
    (hf : IsWeakEquivalence f) (hg : IsWeakEquivalence g) : IsWeakEquivalence (g.comp f) :=
  (whiteheadCompatibility _).mpr (P202.Topology.weakHomotopyEquivalence_comp f g
    ((whiteheadCompatibility _).mp hf) ((whiteheadCompatibility _).mp hg))

private theorem weakEquivalence_homeomorph (e : X ≃ₜ Y) :
    IsWeakEquivalence (e : C(X, Y)) :=
  (whiteheadCompatibility _).mpr (P202.Topology.homeomorph_weakHomotopyEquivalence e)

private theorem weakEquivalence_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    IsWeakEquivalence e.toFun := by
  apply (whiteheadCompatibility _).mpr
  constructor
  · have h₁ := higherComponents.2 _ _ _ _ e.left_inv
    have h₂ := higherComponents.2 _ _ _ _ e.right_inv
    simp only [componentMap_comp, P202.Topology.componentMap_id] at h₁ h₂
    have hleft : Function.LeftInverse (componentMap e.invFun) (componentMap e.toFun) :=
      congrFun h₁
    have hright : Function.RightInverse (componentMap e.invFun) (componentMap e.toFun) :=
      congrFun h₂
    exact ⟨hleft.injective, hright.surjective⟩
  · intro n x
    let f₀ : PointedMap X Y x (e.toFun x) := ⟨e.toFun, rfl⟩
    let g₀ : PointedMap Y X (e.toFun x) (e.invFun (e.toFun x)) := ⟨e.invFun, rfl⟩
    let f₁ : PointedMap X Y (e.invFun (e.toFun x))
      (e.toFun (e.invFun (e.toFun x))) := ⟨e.toFun, rfl⟩
    have h₁ : IsWeakHomotopyEquivalence (e.invFun.comp e.toFun) :=
      P202.Topology.weakHomotopyEquivalence_of_homotopic e.left_inv.symm
        (P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl X))
    have h₂ : IsWeakHomotopyEquivalence (e.toFun.comp e.invFun) :=
      P202.Topology.weakHomotopyEquivalence_of_homotopic e.right_inv.symm
        (P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl Y))
    have c₁ := h₁.2 n x
    have c₂ := h₂.2 n (e.toFun x)
    change Function.Bijective (higherInduced n (g₀.comp f₀)) at c₁
    change Function.Bijective (higherInduced n (f₁.comp g₀)) at c₂
    rw [higherInduced_comp, MonoidHom.coe_comp] at c₁ c₂
    exact c₁.of_comp_left c₂.1.of_comp

private theorem transport_natural (g : C(Y, Z)) {x y : Y} (d : Path x y) (n : ℕ) :
    let g₀ : PointedMap Y Z x (g x) := ⟨g, rfl⟩
    let g₁ : PointedMap Y Z y (g y) := ⟨g, rfl⟩
    ⇑(higherInduced n g₁) ∘ equiv d =
      ⇑(equiv (d.map g.continuous)) ∘ higherInduced n g₀ := by
  dsimp only
  funext q
  obtain ⟨a, rfl⟩ := cubeClass_surjective q
  let g₀ : PointedMap Y Z x (g x) := ⟨g, rfl⟩
  let g₁ : PointedMap Y Z y (g y) := ⟨g, rfl⟩
  let H := lift d a
  let K : MovingCubeHomotopy (d.map g.continuous) (cubeMap g₀ a) (cubeMap g₁ (cube d a)) := {
    toContinuousMap := g.comp H.toContinuousMap
    map_zero_left z := congrArg g (H.apply_zero z)
    map_one_left z := congrArg g (H.apply_one z)
    boundary t z hz := congrArg g (H.boundary t z hz) }
  exact (class_eq_of_moving K).symm

private theorem weakEquivalence_cancel_left (f : C(X, Y)) (g : C(Y, Z))
    (hf₀ : IsWeakEquivalence f) (h₀ : IsWeakEquivalence (g.comp f)) : IsWeakEquivalence g := by
  have hf := (whiteheadCompatibility _).mp hf₀
  have h := (whiteheadCompatibility _).mp h₀
  apply (whiteheadCompatibility _).mpr
  refine ⟨(hf.1.of_comp_iff (componentMap g)).mp (by simpa only [componentMap_comp] using h.1), ?_⟩
  intro n y
  obtain ⟨x, hx⟩ := hf.1.2 (ZerothHomotopy.mk y)
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
  have hx' : ZerothHomotopy.mk (f x) = ZerothHomotopy.mk y := hx
  obtain ⟨d⟩ : Joined (f x) y := Quotient.exact hx'
  let f₀ : PointedMap X Y x (f x) := ⟨f, rfl⟩
  let g₀ : PointedMap Y Z (f x) (g (f x)) := ⟨g, rfl⟩
  let g₁ : PointedMap Y Z y (g y) := ⟨g, rfl⟩
  have hfg := h.2 n x
  change Function.Bijective (higherInduced n (g₀.comp f₀)) at hfg
  rw [higherInduced_comp, MonoidHom.coe_comp] at hfg
  have hg₀ := ((hf.2 n x).of_comp_iff (higherInduced n g₀)).mp hfg
  change Function.Bijective (higherInduced n g₁)
  apply ((equiv (n := n) d).bijective.of_comp_iff (higherInduced n g₁)).mp
  rw [transport_natural]
  exact (equiv (n := n) (d.map g.continuous)).bijective.comp hg₀

end WeakEquivalence

section NestedRestrictions

open Set

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

private def subspaceMap {T : Type*} [TopologicalSpace T] {S U : Set T} (h : S ⊆ U) :
    C(S, U) :=
  ⟨fun x ↦ ⟨x.val, h x.property⟩, continuous_subtype_val.subtype_mk _⟩

set_option backward.isDefEq.respectTransparency false in
private def strictFiberRestrictHomeomorph (p : C(E, B)) (U : Set B) (y : U) :
    StrictFiber (restrictProjection p U) y ≃ₜ StrictFiber p y.val := by
  let F := StrictFiber (restrictProjection p U) y
  let G := StrictFiber p y.val
  have hU (x : G) : p x.val ∈ U := by
    rw [x.property]
    exact y.property
  let f : C(F, G) := ⟨fun x ↦ ⟨x.val.val, congrArg (fun q : U ↦ q.val) x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let g : C(G, F) := ⟨fun x ↦ ⟨⟨x.val, hU x⟩, Subtype.ext x.property⟩,
    (continuous_subtype_val.subtype_mk hU).subtype_mk _⟩
  exact {
    toFun := f
    invFun := g
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := f.continuous
    continuous_invFun := g.continuous }

/-- Inclusion of actual path fibers for a nested pair of base subspaces. -/
private def restrictFiberMap (p : C(E, B)) {W U : Set B} (h : W ⊆ U) (w : W) :
    C(HomotopyFiber (restrictProjection p W) w,
      HomotopyFiber (restrictProjection p U) (subspaceMap h w)) :=
  fiberMap (f := restrictProjection p W) (g := restrictProjection p U)
    (subspaceMap fun _ hx ↦ h hx) (subspaceMap h) rfl w

set_option backward.isDefEq.respectTransparency false in
private theorem restrictFiberMap_weakEquivalence (p : C(E, B)) {W U : Set B} (h : W ⊆ U)
    (hqW : IsQuasifibration (restrictProjection p W))
    (hqU : IsQuasifibration (restrictProjection p U)) (w : W) :
    IsWeakEquivalence (restrictFiberMap p h w) := by
  let j := strictFiberInclusion (restrictProjection p W) w
  let k := strictFiberInclusion (restrictProjection p U) (subspaceMap h w)
  let eW := strictFiberRestrictHomeomorph p W w
  let eU := strictFiberRestrictHomeomorph p U (subspaceMap h w)
  let e := eW.trans eU.symm
  have he : (restrictFiberMap p h w).comp j = k.comp (e : C(_, _)) := by
    ext x : 1
    apply Subtype.ext
    exact Prod.ext rfl (ContinuousMap.ext fun _ ↦ rfl)
  apply weakEquivalence_cancel_left j _ (hqW w)
  rw [he]
  exact weakEquivalence_comp _ _ (weakEquivalence_homeomorph e) (hqU _)

end NestedRestrictions

section PathPullback

open Set

variable {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]

private abbrev PathPullback (f : C(X, Y)) (g : C(T, Y)) :=
  { z : T × (X × C(I, Y)) // z.2.2 0 = f z.2.1 ∧ z.2.2 1 = g z.1 }

private def pathPullbackFamily {S : Type*} [TopologicalSpace S] {f : C(X, Y)} {g : C(T, Y)}
    (t : C(S, T)) (x : C(S, X)) (γ : C(S, C(I, Y)))
    (h₀ : ∀ s, γ s 0 = f (x s)) (h₁ : ∀ s, γ s 1 = g (t s)) : C(S, PathPullback f g) :=
  ⟨fun s ↦ ⟨(t s, x s, γ s), h₀ s, h₁ s⟩,
    (t.continuous.prodMk (x.continuous.prodMk γ.continuous)).subtype_mk _⟩

private def pullbackBase (f : C(X, Y)) (g : C(T, Y)) : C(PathPullback f g, T) :=
  ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩

private def pullbackPoint (f : C(X, Y)) (g : C(T, Y)) : C(PathPullback f g, X) :=
  ⟨fun z ↦ z.val.2.1, continuous_fst.comp (continuous_snd.comp continuous_subtype_val)⟩

private def pullbackPath (f : C(X, Y)) (g : C(T, Y)) : C(PathPullback f g, C(I, Y)) :=
  ⟨fun z ↦ z.val.2.2, continuous_snd.comp (continuous_snd.comp continuous_subtype_val)⟩

private def pathFiberPath (f : C(X, Y)) (y : Y) : C(HomotopyFiber f y, C(I, Y)) :=
  ⟨fun z ↦ z.val.2, continuous_snd.comp continuous_subtype_val⟩

private def pathFiberFamily {S : Type*} [TopologicalSpace S] {f : C(X, Y)} {y : Y}
    (x : C(S, X)) (γ : C(S, C(I, Y)))
    (h₀ : ∀ s, γ s 0 = f (x s)) (h₁ : ∀ s, γ s 1 = y) :
    C(S, HomotopyFiber f y) :=
  ⟨fun s ↦ ⟨(x s, γ s), h₀ s, h₁ s⟩, (x.continuous.prodMk γ.continuous).subtype_mk _⟩

private def fiberAt (f : C(X, Y)) (g : C(T, Y)) (c : T) :
    C(HomotopyFiber f (g c), PathPullback f g) :=
  pathPullbackFamily (ContinuousMap.const _ c) (fiberProjection f (g c)) (pathFiberPath f (g c))
    (fun z ↦ z.property.1) (fun z ↦ z.property.2)

set_option backward.isDefEq.respectTransparency false in
/-- Extend a family of paths along the initial segment of an endpoint homotopy.
The added segment has length zero at time zero. -/
private theorem appendPathFamily (γ : C(T, C(I, Y))) (H : C(I × T, Y))
    (h : ∀ z, γ z 1 = H (0, z)) :
    ∃ L : C(I × T, C(I, Y)), (∀ z, L (0, z) = γ z) ∧
      (∀ t z, L (t, z) 0 = γ z 0) ∧ (∀ t z, L (t, z) 1 = H (t, z)) := by
  let P : ℝ → I := projIcc 0 1 zero_le_one
  have hP : Continuous P := continuous_projIcc
  let d (z : (I × T) × I) : ℝ := (1 + (z.1.1 : ℝ)) * z.2
  have hdc : Continuous d := by unfold d; fun_prop
  have hP₀ : P 0 = 0 := projIcc_of_mem _ (by norm_num)
  have hP₁ : P 1 = 1 := projIcc_of_mem _ (by norm_num)
  let L : C(I × T, C(I, Y)) :=
    (⟨fun z ↦ if d z ≤ 1 then γ z.1.2 (P (d z)) else H (P (d z - 1), z.1.2), by
      apply continuous_if_le hdc continuous_const
      · exact (continuous_eval.comp
          ((γ.continuous.comp (continuous_snd.comp continuous_fst)).prodMk
            (hP.comp hdc))).continuousOn
      · exact (H.continuous.comp
          ((hP.comp (hdc.sub continuous_const)).prodMk
            (continuous_snd.comp continuous_fst))).continuousOn
      · intro z hz
        rw [hz, sub_self, hP₀, hP₁]
        exact h z.1.2⟩ : C((I × T) × I, Y)).curry
  refine ⟨L, ?_, ?_, ?_⟩
  · intro z
    ext t
    change (if d ((0, z), t) ≤ 1 then γ z (P (d ((0, z), t)))
      else H (P (d ((0, z), t) - 1), z)) = γ z t
    have hd : d ((0, z), t) = (t : ℝ) := by simp [d]
    rw [hd, ite_eq_left t.property.2, show P t = t from projIcc_of_mem _ t.property]
  · intro t z
    change (if d ((t, z), 0) ≤ 1 then γ z (P (d ((t, z), 0)))
      else H (P (d ((t, z), 0) - 1), z)) = γ z 0
    have hd : d ((t, z), 0) = 0 := by simp [d]
    rw [hd, ite_eq_left zero_le_one, hP₀]
  · intro t z
    change (if d ((t, z), 1) ≤ 1 then γ z (P (d ((t, z), 1)))
      else H (P (d ((t, z), 1) - 1), z)) = H (t, z)
    have hd : d ((t, z), 1) = 1 + (t : ℝ) := by simp [d]
    rw [hd]
    by_cases ht : t = 0
    · subst t
      rw [show ((0 : I) : ℝ) = 0 from rfl, add_zero, ite_eq_left le_rfl, hP₁]
      exact h z
    · have ht' : ¬ 1 + (t : ℝ) ≤ 1 := by
        have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1
          (fun h ↦ ht (Subtype.ext h.symm))
        linarith
      rw [ite_eq_right ht', add_sub_cancel_left, show P t = t from projIcc_of_mem _ t.property]

set_option backward.isDefEq.respectTransparency false in
private theorem fiberAt_weakEquivalence (f : C(X, Y)) (g : C(T, Y)) (c : T)
    (H : (ContinuousMap.id T).Homotopy (ContinuousMap.const T c)) (hc : ∀ t, H (t, c) = c) :
    IsWeakEquivalence (fiberAt f g c) := by
  let S := PathPullback f g
  let H' : C(I × S, Y) :=
    g.comp (H.toContinuousMap.comp (ContinuousMap.fst.prodMk
      ((pullbackBase f g).comp ContinuousMap.snd)))
  obtain ⟨L, hL₀, hLs, hLt⟩ := appendPathFamily (pullbackPath f g) H' (fun z ↦ by
    change z.val.2.2 1 = g (H (0, z.val.1))
    rw [H.apply_zero]
    exact z.property.2)
  let last : C(S, I × S) := (ContinuousMap.const S 1).prodMk (ContinuousMap.id S)
  let r : C(S, HomotopyFiber f (g c)) :=
    pathFiberFamily (pullbackPoint f g) (L.comp last)
      (fun z ↦ (hLs 1 z).trans z.property.1)
      (fun z ↦ (hLt 1 z).trans (congrArg g (H.apply_one z.val.1)))
  let L' : C(I × S, S) :=
    pathPullbackFamily (H.toContinuousMap.comp (ContinuousMap.fst.prodMk
      ((pullbackBase f g).comp ContinuousMap.snd))) ((pullbackPoint f g).comp ContinuousMap.snd)
      L (fun z ↦ (hLs z.1 z.2).trans z.2.property.1) (fun z ↦ hLt z.1 z.2)
  let j := fiberAt f g c
  let R : C(I × HomotopyFiber f (g c), HomotopyFiber f (g c)) :=
    pathFiberFamily ((fiberProjection f (g c)).comp ContinuousMap.snd)
      (L.comp (ContinuousMap.fst.prodMk (j.comp ContinuousMap.snd)))
      (fun z ↦ (hLs z.1 (j z.2)).trans z.2.property.1)
      (fun z ↦ (hLt z.1 (j z.2)).trans (congrArg g (hc z.1)))
  refine weakEquivalence_of_homotopyEquiv ⟨j, r, ?_, ?_⟩
  · apply ContinuousMap.Homotopic.symm
    exact ⟨{ toContinuousMap := R
             map_zero_left := fun z ↦ Subtype.ext (Prod.ext rfl (hL₀ (j z)))
             map_one_left := fun _ ↦ rfl }⟩
  · apply ContinuousMap.Homotopic.symm
    exact ⟨{ toContinuousMap := L'
             map_zero_left := fun z ↦ Subtype.ext (Prod.ext (H.apply_zero z.val.1)
                (Prod.ext rfl (hL₀ z)))
             map_one_left := fun z ↦ Subtype.ext (Prod.ext (H.apply_one z.val.1) rfl) }⟩

end PathPullback

section PathPullbackComparison

open P202.Cellular

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

private def diskCenter (n : ℕ) : Disk n := ⟨0, by simp⟩

private def diskContract (n : ℕ) :
    (ContinuousMap.id (Disk n)).Homotopy (ContinuousMap.const (Disk n) (diskCenter n)) where
  toFun z := ⟨(1 - (z.1 : ℝ)) • z.2.val, by
    have hz := z.2.property
    simp only [Metric.mem_closedBall, dist_zero_right] at hz ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr z.1.property.2)]
    have h₀ := z.1.property.1
    have h₁ := z.1.property.2
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hz)]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  map_zero_left z := by ext : 1; simp
  map_one_left z := by ext : 1; simp [diskCenter]

private def restrictPullback (p : C(E, B)) {W U : Set B} (h : W ⊆ U)
    {T : Type*} [TopologicalSpace T] (g : C(T, W)) :
    C(PathPullback (restrictProjection p W) g,
      PathPullback (restrictProjection p U) ((subspaceMap h).comp g)) :=
  pathPullbackFamily (pullbackBase _ _)
    ((subspaceMap (S := p ⁻¹' W) (U := p ⁻¹' U) fun _ hx ↦ h hx).comp (pullbackPoint _ _))
    ((⟨(subspaceMap h).comp, ContinuousMap.continuous_postcomp (subspaceMap h)⟩ :
      C(C(I, W), C(I, U))).comp (pullbackPath _ _))
    (fun z ↦ congrArg (subspaceMap h) z.property.1)
    (fun z ↦ congrArg (subspaceMap h) z.property.2)

set_option backward.isDefEq.respectTransparency false in
private theorem restrictPullback_weakEquivalence (p : C(E, B)) {W U : Set B} (h : W ⊆ U)
    (hqW : IsQuasifibration (restrictProjection p W))
    (hqU : IsQuasifibration (restrictProjection p U)) (n : ℕ) (g : C(Disk n, W)) :
    IsWeakEquivalence (restrictPullback p h g) := by
  let jW := fiberAt (restrictProjection p W) g (diskCenter n)
  let jU := fiberAt (restrictProjection p U) ((subspaceMap h).comp g) (diskCenter n)
  have fixed (t : I) : diskContract n (t, diskCenter n) = diskCenter n := by
    apply Subtype.ext
    exact smul_zero _
  have hW : IsWeakEquivalence jW := fiberAt_weakEquivalence _ _ _ (diskContract n) fixed
  have hU : IsWeakEquivalence jU := fiberAt_weakEquivalence _ _ _ (diskContract n) fixed
  apply weakEquivalence_cancel_left jW _ hW
  change IsWeakEquivalence (jU.comp (restrictFiberMap p h (g (diskCenter n))))
  exact weakEquivalence_comp _ _ (restrictFiberMap_weakEquivalence p h hqW hqU _) hU

end PathPullbackComparison

section Grid

open Set

private structure GridSegment (m : ℕ) where
  lo : Fin (m + 2)
  hi : Fin (m + 2)
  le : lo ≤ hi
  width : hi.val ≤ lo.val + 1

private instance (m : ℕ) : Finite (GridSegment m) :=
  Finite.of_injective (fun s ↦ (s.lo, s.hi)) (by
    intro a b h
    cases a
    cases b
    cases Prod.ext_iff.mp h with
    | intro hl hh =>
      dsimp at hl hh
      subst_vars
      rfl)

private def gridNode (m : ℕ) (k : Fin (m + 2)) : I :=
  ⟨(k.val : ℝ) / (m + 1), by positivity, by
    rw [div_le_one (by positivity)]
    exact_mod_cast (show k.val ≤ m + 1 by omega)⟩

private theorem gridNode_strictMono (m : ℕ) : StrictMono (gridNode m) := by
  intro i j hij
  change (i.val : ℝ) / (m + 1) < (j.val : ℝ) / (m + 1)
  exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity)

private def GridSegment.region {m : ℕ} (s : GridSegment m) : Set I :=
  Icc (gridNode m s.lo) (gridNode m s.hi)

private theorem GridSegment.isClosed_region {m : ℕ} (s : GridSegment m) :
    IsClosed s.region := isClosed_Icc

private theorem GridSegment.lo_mem_region {m : ℕ} (s : GridSegment m) :
    gridNode m s.lo ∈ s.region := ⟨le_rfl, (gridNode_strictMono m).monotone s.le⟩

private theorem GridSegment.hi_mem_region {m : ℕ} (s : GridSegment m) :
    gridNode m s.hi ∈ s.region := ⟨(gridNode_strictMono m).monotone s.le, le_rfl⟩

private def GridSegment.edge (m : ℕ) (k : Fin (m + 1)) : GridSegment m :=
  ⟨k.castSucc, k.succ, by exact Nat.le_succ _, le_rfl⟩

private theorem GridSegment.edge_covers (m : ℕ) (x : I) :
    ∃ k : Fin (m + 1), x ∈ (GridSegment.edge m k).region := by
  let r : ℝ := (x : ℝ) * (m + 1)
  have hr₀ : 0 ≤ r := mul_nonneg x.property.1 (by positivity)
  have hr₁ : r ≤ m + 1 := mul_le_of_le_one_left (by positivity) x.property.2
  let k : ℕ := min ⌊r⌋₊ m
  have hk₀ : (k : ℝ) ≤ r :=
    (by exact_mod_cast min_le_left ⌊r⌋₊ m : (k : ℝ) ≤ (⌊r⌋₊ : ℝ)).trans (Nat.floor_le hr₀)
  have hk₁ : r ≤ (k + 1 : ℝ) := by
    dsimp [k]
    rcases le_total ⌊r⌋₊ m with h | h
    · rw [min_eq_left h]
      exact (Nat.lt_floor_add_one r).le
    · rw [min_eq_right h]
      exact hr₁
  refine ⟨⟨k, Nat.lt_succ_of_le (min_le_right _ _)⟩, ?_⟩
  change (k : ℝ) / (m + 1) ≤ (x : ℝ) ∧
    (x : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (m + 1)
  exact ⟨(div_le_iff₀ (by positivity)).2 hk₀,
    (le_div_iff₀ (by positivity)).2 (by simpa [r, Nat.cast_add] using hk₁)⟩

private theorem GridSegment.dist_le {m : ℕ} {s : GridSegment m} {x y : I}
    (hx : x ∈ s.region) (hy : y ∈ s.region) : dist x y ≤ 1 / (m + 1 : ℝ) := by
  change |(x : ℝ) - (y : ℝ)| ≤ _
  change (s.lo.val : ℝ) / (m + 1) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (s.hi.val : ℝ) / (m + 1) at hx
  change (s.lo.val : ℝ) / (m + 1) ≤ (y : ℝ) ∧ (y : ℝ) ≤ (s.hi.val : ℝ) / (m + 1) at hy
  have hw : (s.hi.val : ℝ) ≤ s.lo.val + 1 := by exact_mod_cast s.width
  have h : (s.hi.val : ℝ) / (m + 1) ≤ (s.lo.val : ℝ) / (m + 1) + 1 / (m + 1) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hw (by positivity)
  exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private def GridSegment.meet {m : ℕ} (s t : GridSegment m) (h : (s.region ∩ t.region).Nonempty) :
    GridSegment m where
  lo := max s.lo t.lo
  hi := min s.hi t.hi
  le := by
    obtain ⟨x, hs, ht⟩ := h
    apply max_le_iff.mpr
    exact ⟨le_min s.le ((gridNode_strictMono m).le_iff_le.mp (hs.1.trans ht.2)),
      le_min ((gridNode_strictMono m).le_iff_le.mp (ht.1.trans hs.2)) t.le⟩
  width := by
    have h₁ : (min s.hi t.hi).val ≤ s.hi.val := min_le_left s.hi t.hi
    have h₂ : s.lo.val ≤ (max s.lo t.lo).val := le_max_left s.lo t.lo
    change (min s.hi t.hi).val ≤ (max s.lo t.lo).val + 1
    exact h₁.trans (s.width.trans (Nat.add_le_add_right h₂ 1))

private theorem GridSegment.meet_region {m : ℕ} (s t : GridSegment m)
    (h : (s.region ∩ t.region).Nonempty) : (s.meet t h).region = s.region ∩ t.region := by
  ext x
  change gridNode m (max s.lo t.lo) ≤ x ∧ x ≤ gridNode m (min s.hi t.hi) ↔
    (gridNode m s.lo ≤ x ∧ x ≤ gridNode m s.hi) ∧ (gridNode m t.lo ≤ x ∧ x ≤ gridNode m t.hi)
  rw [(gridNode_strictMono m).monotone.map_max, (gridNode_strictMono m).monotone.map_min,
    max_le_iff, le_min_iff]
  tauto

private theorem GridSegment.region_subset_iff {m : ℕ} (s t : GridSegment m) :
    s.region ⊆ t.region ↔ t.lo ≤ s.lo ∧ s.hi ≤ t.hi := by
  constructor
  · intro h
    exact ⟨(gridNode_strictMono m).le_iff_le.mp (h s.lo_mem_region).1,
      (gridNode_strictMono m).le_iff_le.mp (h s.hi_mem_region).2⟩
  · rintro ⟨hl, hh⟩ x hx
    exact ⟨((gridNode_strictMono m).monotone hl).trans hx.1,
      hx.2.trans ((gridNode_strictMono m).monotone hh)⟩

private theorem GridSegment.degenerate_of_ne {m : ℕ} {s t : GridSegment m}
    (h : s.region ⊆ t.region) (hne : s ≠ t) : s.lo = s.hi := by
  have h' := (s.region_subset_iff t).1 h
  have hs := s.le
  have ht := t.width
  have h₁ : t.lo.val ≤ s.lo.val := h'.1
  have h₂ : s.hi.val ≤ t.hi.val := h'.2
  apply Fin.ext
  by_contra hbad
  have hl : s.lo = t.lo := Fin.ext (by omega)
  have hh : s.hi = t.hi := Fin.ext (by omega)
  exact hne (by cases s; cases t; simp_all)

private abbrev GridBox (m : ℕ) (ι : Type*) := ι → GridSegment m

private def boxRegion {m : ℕ} {ι : Type*} (b : GridBox m ι) : Set (ι → I) :=
  {x | ∀ i, x i ∈ (b i).region}

private theorem boxRegion_isClosed {m : ℕ} {ι : Type*} (b : GridBox m ι) :
    IsClosed (boxRegion b) := by
  rw [show boxRegion b = ⋂ i, (fun x : ι → I ↦ x i) ⁻¹' (b i).region by ext; simp [boxRegion]]
  exact isClosed_iInter fun i ↦ (b i).isClosed_region.preimage (continuous_apply i)

private theorem boxRegion_covers {m : ℕ} {ι : Type*} (x : ι → I) :
    ∃ b : GridBox m ι, x ∈ boxRegion b := by
  choose k hk using fun i ↦ GridSegment.edge_covers m (x i)
  exact ⟨fun i ↦ GridSegment.edge m (k i), hk⟩

private def boxMeet {m : ℕ} {ι : Type*} (b d : GridBox m ι)
    (h : (boxRegion b ∩ boxRegion d).Nonempty) : GridBox m ι :=
  fun i ↦ (b i).meet (d i) (by obtain ⟨x, hx, hy⟩ := h; exact ⟨x i, hx i, hy i⟩)

private theorem boxMeet_region {m : ℕ} {ι : Type*} (b d : GridBox m ι)
    (h : (boxRegion b ∩ boxRegion d).Nonempty) :
    boxRegion (boxMeet b d h) = boxRegion b ∩ boxRegion d := by
  ext x
  change (∀ i, x i ∈ (boxMeet b d h i).region) ↔
    (∀ i, x i ∈ (b i).region) ∧ (∀ i, x i ∈ (d i).region)
  simp only [boxMeet, GridSegment.meet_region, mem_inter_iff, forall_and]

end Grid

section PathConcatenation

open Set Filter

variable {T Y Z : Type*} [TopologicalSpace T] [TopologicalSpace Y] [TopologicalSpace Z]

private def clampInterval : ℝ → I := projIcc 0 1 zero_le_one

private theorem clampInterval_at (t : I) : clampInterval t = t :=
  projIcc_of_mem _ t.property

private theorem clampInterval_zero : clampInterval (0 : ℝ) = (0 : I) :=
  clampInterval_at 0

private theorem clampInterval_one : clampInterval (1 : ℝ) = (1 : I) :=
  clampInterval_at 1

private def pathConcatenationValue (γ η : C(I, Y)) (d t : I) : Y :=
  let r : ℝ := (1 + (d : ℝ)) * t
  if r ≤ 1 then γ (clampInterval r) else η (clampInterval ((r - 1) / d.val))

private theorem pathConcatenationValue_zero (γ η : C(I, Y)) (d : I) :
    pathConcatenationValue γ η d 0 = γ 0 := by
  simp [pathConcatenationValue, clampInterval_zero]

private theorem pathConcatenationValue_one (γ η : C(I, Y)) (d : I)
    (h : d = 0 → η 1 = γ 1) : pathConcatenationValue γ η d 1 = η 1 := by
  by_cases hd : d = 0
  · simp [hd, pathConcatenationValue, clampInterval_one, h hd]
  · have hdpos : 0 < (d : ℝ) := lt_of_le_of_ne d.property.1
      (fun h ↦ hd (Subtype.ext h.symm))
    have hr : ¬ 1 + (d : ℝ) ≤ 1 := by linarith
    simp [pathConcatenationValue, hr, hdpos.ne', clampInterval_one]

private theorem pathConcatenationValue_stationary (γ η : C(I, Y)) (t : I) :
    pathConcatenationValue γ η 0 t = γ t := by
  simp [pathConcatenationValue, t.property.2, clampInterval_at t]

set_option backward.isDefEq.respectTransparency false in
/-- Concatenate continuous families of paths with a variable second length.
At a zero length the second path is constant and the first path is unchanged. -/
private def concatenatePathFamilies (γ η : C(T, C(I, Y))) (d : C(T, I))
    (h : ∀ x, γ x 1 = η x 0) (hd : ∀ x, d x = 0 → ∀ t, η x t = η x 0) :
    C(T, C(I, Y)) := by
  let r (z : T × I) : ℝ := (1 + (d z.1 : ℝ)) * z.2
  have hr : Continuous r := by unfold r; fun_prop
  let s (z : T × I) : I := clampInterval ((r z - 1) / (d z.1 : ℝ))
  have hp : Continuous clampInterval := continuous_projIcc
  have h₁ : Continuous (fun z : T × I ↦ γ z.1 (clampInterval (r z))) :=
    continuous_eval.comp ((γ.continuous.comp continuous_fst).prodMk (hp.comp hr))
  have h₂ : Continuous (fun z : T × I ↦ η z.1 (s z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : d z.1 = 0
    · rw [ContinuousAt, tendsto_nhds]
      intro O ho hmem
      have hm : MapsTo (η z.1) univ O := fun t _ ↦ by
        rw [hd z.1 hz t, ← hd z.1 hz (s z)]
        exact hmem
      have hn : {f : C(I, Y) | MapsTo f univ O} ∈ nhds (η z.1) :=
        ContinuousMap.eventually_mapsTo isCompact_univ ho hm
      have he := (η.continuous.comp continuous_fst).continuousAt (x := z) hn
      filter_upwards [he] with z' hz'
      exact hz' (mem_univ (s z'))
    · have hz' : (d z.1 : ℝ) ≠ 0 := fun e ↦ hz (Subtype.ext e)
      have hs : ContinuousAt s z := hp.continuousAt.comp
        (((hr.sub continuous_const).continuousAt).div
          ((continuous_subtype_val.comp (d.continuous.comp continuous_fst)).continuousAt) hz')
      exact continuous_eval.continuousAt.comp ((η.continuous.comp continuous_fst).continuousAt.prodMk hs)
  let G : C(T × I, Y) := ⟨fun z ↦ pathConcatenationValue (γ z.1) (η z.1) (d z.1) z.2, by
    apply continuous_if_le hr continuous_const h₁.continuousOn h₂.continuousOn
    intro z hz
    change γ z.1 (clampInterval (r z)) = η z.1 (clampInterval ((r z - 1) / (d z.1 : ℝ)))
    rw [hz, sub_self, zero_div, clampInterval_zero, clampInterval_one]
    exact h z.1⟩
  exact G.curry

end PathConcatenation

section RelativeSection

open P202.Cellular

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- The distance from a round disk's boundary, measured radially. -/
private def radialGauge (n : ℕ) : C(Disk n, I) :=
  ⟨fun z ↦ ⟨1 - ‖z.val‖, by
    have hz := z.property
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact sub_nonneg.mpr hz, by linarith [norm_nonneg z.val]⟩, by
    apply Continuous.subtype_mk
    fun_prop⟩

private theorem radialGauge_boundary (n : ℕ) (z : Sphere n) :
    radialGauge n (boundaryInclusion n z) = 0 := by
  apply Subtype.ext
  change 1 - ‖z.val‖ = 0
  have hz := z.property
  rw [Metric.mem_sphere, dist_zero_right] at hz
  rw [hz, sub_self]

private def intervalMul (a b : I) : I :=
  ⟨(a : ℝ) * b, mul_nonneg a.property.1 b.property.1,
    (mul_le_of_le_one_left b.property.1 a.property.2).trans b.property.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- For a varying endpoint on a disk, the nested path-fiber comparison
has relative disk lifting through families keeping the endpoints prescribed. -/
private theorem restrictPullback_sectionLifting (p : C(E, B)) {W U : Set B} (h : W ⊆ U)
    (hqW : IsQuasifibration (restrictProjection p W))
    (hqU : IsQuasifibration (restrictProjection p U))
    (n : ℕ) (g : C(Disk n, W))
    (a : C(Sphere n, PathPullback (restrictProjection p W) g))
    (b : C(Disk n, PathPullback (restrictProjection p U) ((subspaceMap h).comp g)))
    (ha : ∀ w, restrictPullback p h g (a w) = b (boundaryInclusion n w))
    (hb : ∀ z, (b z).val.1 = z) :
    ∃ c : C(Disk n, PathPullback (restrictProjection p W) g),
      (∀ z, (c z).val.1 = z) ∧
      (∀ w, c (boundaryInclusion n w) = a w) ∧
      ∃ H : b.HomotopyRel ((restrictPullback p h g).comp c) (Set.range (boundaryInclusion n)),
        ∀ t z, (H (t, z)).val.1 = z := by
  let f := restrictProjection p W
  let f' := restrictProjection p U
  let j := subspaceMap h
  let g' := j.comp g
  let k := restrictPullback p h g
  obtain ⟨c, hc, ⟨H⟩⟩ := hasRelativeDiskLifting_of_weakEquivalence k
    (restrictPullback_weakEquivalence p h hqW hqU n g) n a b ha
  let eta : C(I × Disk n, C(I, W)) := (⟨fun v ↦
    g (H (Set.Icc.convexComb v.1.1 0 v.2, v.1.2)).val.1, by
      refine g.continuous.comp ((pullbackBase f' g').continuous.comp
        (H.continuous.comp ?_))
      exact (Set.Icc.continuous_convexComb_prod.comp
        ((continuous_fst.comp continuous_fst).prodMk
          (continuous_const.prodMk continuous_snd))).prodMk
            (continuous_snd.comp continuous_fst)⟩ :
    C((I × Disk n) × I, W)).curry
  let d : C(I × Disk n, I) :=
    ⟨fun v ↦ intervalMul v.1 (radialGauge n v.2), by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp ((radialGauge n).continuous.comp continuous_snd))⟩
  have hd0 (z : Disk n) : d (0, z) = 0 := Subtype.ext (zero_mul _)
  have hds (t : I) (w : Sphere n) : d (t, boundaryInclusion n w) = 0 := by
    change intervalMul t (radialGauge n (boundaryInclusion n w)) = 0
    rw [radialGauge_boundary]
    exact Subtype.ext (mul_zero _)
  have hHη (v : I × Disk n) : eta v 0 = g (H v).val.1 := by
    change g (H (Set.Icc.convexComb v.1 0 0, v.2)).val.1 = _
    rw [Set.Icc.convexComb_zero]
  have hηt (v : I × Disk n) : eta v 1 = g v.2 := by
    change g (H (Set.Icc.convexComb v.1 0 1, v.2)).val.1 = _
    rw [Set.Icc.convexComb_one, H.apply_zero, hb]
  have hηstat (v : I × Disk n) (hv : d v = 0) (s : I) : eta v s = eta v 0 := by
    have he : (v.1 : ℝ) * (1 - ‖v.2.val‖) = 0 := congrArg Subtype.val hv
    rcases mul_eq_zero.mp he with h₀ | h₁
    · have hx : v.1 = 0 := Subtype.ext h₀
      change g (H (Set.Icc.convexComb v.1 0 s, v.2)).val.1 =
        g (H (Set.Icc.convexComb v.1 0 0, v.2)).val.1
      rw [hx, Set.Icc.convexComb_eq, Set.Icc.convexComb_eq]
    · have hz : ‖v.2.val‖ = 1 := by linarith
      have hz' : v.2 ∈ Set.range (boundaryInclusion n) := by
        refine ⟨⟨v.2.val, ?_⟩, Subtype.ext rfl⟩
        rwa [Metric.mem_sphere, dist_zero_right]
      change g (H (Set.Icc.convexComb v.1 0 s, v.2)).val.1 =
        g (H (Set.Icc.convexComb v.1 0 0, v.2)).val.1
      rw [H.eq_fst _ hz', H.eq_fst _ hz']
  let eta' : C(I × Disk n, C(I, U)) :=
    (⟨j.comp, ContinuousMap.continuous_postcomp j⟩ : C(C(I, W), C(I, U))).comp eta
  let gamma := (pullbackPath f' g').comp H.toContinuousMap
  let L := concatenatePathFamilies gamma eta' d
    (fun v ↦ (H v).property.2.trans (congrArg j (hHη v)).symm)
    (fun v hv t ↦ congrArg j (hηstat v hv t))
  let top : C(Disk n, I × Disk n) := (ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)
  let Lc := concatenatePathFamilies ((pullbackPath f g).comp c) (eta.comp top) (d.comp top)
    (fun z ↦ by
      change (c z).val.2.2 1 = eta (1, z) 0
      rw [hHη, H.apply_one]
      exact (c z).property.2)
    (fun z hz s ↦ hηstat (1, z) hz s)
  let c' : C(Disk n, PathPullback f g) := pathPullbackFamily (ContinuousMap.id _)
    ((pullbackPoint f g).comp c) Lc
    (fun z ↦ (pathConcatenationValue_zero _ _ _).trans (c z).property.1)
    (fun z ↦ (pathConcatenationValue_one _ _ _ (fun hz ↦ by
      exact (hηstat (1, z) hz 1).trans ((c z).property.2.trans (by
        rw [hHη, H.apply_one]
        rfl)).symm)).trans (hηt (1, z)))
  let J : C(I × Disk n, PathPullback f' g') := pathPullbackFamily ContinuousMap.snd
    ((pullbackPoint f' g').comp H.toContinuousMap) L
    (fun v ↦ (pathConcatenationValue_zero _ _ _).trans (H v).property.1)
    (fun v ↦ (pathConcatenationValue_one _ _ _ (fun hv ↦
      (congrArg j (hηstat v hv 1)).trans ((H v).property.2.trans
        (congrArg j (hHη v)).symm).symm)).trans (congrArg j (hηt v)))
  have stationary (t : I) (z : Disk n) (hdz : d (t, z) = 0) : L (t, z) = (H (t, z)).val.2.2 := by
    apply ContinuousMap.ext
    intro s
    change pathConcatenationValue (gamma (t, z)) (eta' (t, z)) (d (t, z)) s = _
    rw [hdz, pathConcatenationValue_stationary]
    rfl
  refine ⟨c', fun _ ↦ rfl, ?_, ?_⟩
  · intro w
    have hbase : (a w).val.1 = boundaryInclusion n w :=
      (congrArg (fun v : PathPullback f' g' ↦ v.val.1) (ha w)).trans (hb _)
    apply Subtype.ext
    refine Prod.ext hbase.symm (Prod.ext ?_ ?_)
    · change (c (boundaryInclusion n w)).val.2.1 = (a w).val.2.1
      rw [hc]
    · apply ContinuousMap.ext
      intro s
      change pathConcatenationValue ((c (boundaryInclusion n w)).val.2.2)
        (eta (1, boundaryInclusion n w)) (d (1, boundaryInclusion n w)) s = _
      rw [hds, pathConcatenationValue_stationary, hc]
  · refine ⟨{ toContinuousMap := J
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }, fun _ _ ↦ rfl⟩
    · intro z
      apply Subtype.ext
      refine Prod.ext (hb z).symm (Prod.ext ?_ ?_)
      · change (H (0, z)).val.2.1 = (b z).val.2.1
        rw [H.apply_zero]
      · exact (stationary 0 z (hd0 z)).trans
          (congrArg (fun v : PathPullback f' g' ↦ v.val.2.2) (H.apply_zero z))
    · intro z
      apply Subtype.ext
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · change (H (1, z)).val.2.1 = (k (c z)).val.2.1
        rw [H.apply_one]
        rfl
      · apply ContinuousMap.ext
        intro s
        change pathConcatenationValue ((H (1, z)).val.2.2) (eta' (1, z)) (d (1, z)) s =
          j (pathConcatenationValue ((c z).val.2.2) (eta (1, z)) (d (1, z)) s)
        rw [H.apply_one]
        simp only [pathConcatenationValue]
        split_ifs <;> rfl
    · rintro t _ ⟨w, rfl⟩
      apply Subtype.ext
      refine Prod.ext (hb _).symm (Prod.ext ?_ ?_)
      · change (H (t, boundaryInclusion n w)).val.2.1 = (b _).val.2.1
        rw [H.eq_fst _ ⟨w, rfl⟩]
      · exact (stationary t _ (hds t w)).trans (congrArg
          (fun v : PathPullback f' g' ↦ v.val.2.2) (H.eq_fst t ⟨w, rfl⟩))

end RelativeSection

section GridCharts

open Set P202.Cellular P202.Topology.DiskCylinder

private def GridSegment.interiorCoordinate {m : ℕ} (s : GridSegment m) :=
  s.lo < s.hi

private def boxBoundary {m : ℕ} {ι : Type*} (b : GridBox m ι) : Set (ι → I) :=
  { x | ∃ i, (b i).interiorCoordinate ∧
      (x i = gridNode m (b i).lo ∨ x i = gridNode m (b i).hi) }

private theorem gridSegment_region_le_of_subset {m : ℕ} {s t : GridSegment m}
    (h : s.region ⊆ t.region) : s.interiorCoordinate → t.interiorCoordinate := by
  intro hs
  obtain ⟨hl, hh⟩ := (s.region_subset_iff t).mp h
  exact lt_of_le_of_lt hl (hs.trans_le hh)

private theorem boxRegion_subset_iff {m : ℕ} {ι : Type*} (b c : GridBox m ι) :
    boxRegion b ⊆ boxRegion c ↔ ∀ i, (b i).region ⊆ (c i).region := by
  constructor
  · classical
    intro h i x hx
    let z : ι → I := Function.update (fun j ↦ gridNode m (b j).lo) i x
    have hz : z ∈ boxRegion b := by
      intro j
      by_cases hj : j = i
      · subst j
        simpa [z] using hx
      · simpa [z, Function.update_of_ne hj] using (b j).lo_mem_region
    simpa [z] using h hz i
  · exact fun h x hx i ↦ h i (hx i)

private theorem boxRegion_subset_boundary {m : ℕ} {ι : Type*} {b c : GridBox m ι}
    (h : boxRegion b ⊆ boxRegion c) (hne : b ≠ c) : boxRegion b ⊆ boxBoundary c := by
  classical
  have hi : ∃ i, b i ≠ c i := by
    by_contra! nh
    exact hne (funext nh)
  obtain ⟨i, hi⟩ := hi
  have hsub := (boxRegion_subset_iff b c).mp h i
  have he := GridSegment.degenerate_of_ne hsub hi
  have hc := ((b i).region_subset_iff (c i)).mp hsub
  have hb₁ : (c i).lo.val ≤ (b i).lo.val := hc.1
  have hb₂ : (b i).hi.val ≤ (c i).hi.val := hc.2
  have hb₃ : (c i).hi.val ≤ (c i).lo.val + 1 := (c i).width
  have hb₄ : (b i).lo.val = (b i).hi.val := congrArg Fin.val he
  have hstrict : (c i).interiorCoordinate := by
    change (c i).lo.val < (c i).hi.val
    by_contra hn
    have hl : (b i).lo = (c i).lo := Fin.ext (by omega)
    have hr : (b i).hi = (c i).hi := Fin.ext (by omega)
    exact hi (by generalize b i = d at *; generalize c i = e at *; cases d; cases e; simp_all)
  have hout : (b i).lo = (c i).lo ∨ (b i).lo = (c i).hi := by
    by_cases h₁ : (b i).lo = (c i).lo
    · exact Or.inl h₁
    · have h₂ : (b i).lo.val ≠ (c i).lo.val := fun eq ↦ h₁ (Fin.ext eq)
      exact Or.inr (Fin.ext (by omega))
  intro x hx
  have ev : x i = gridNode m (b i).lo := le_antisymm ((he ▸ (hx i).2)) (hx i).1
  exact ⟨i, hstrict, hout.imp (fun h₀ ↦ ev.trans (congrArg _ h₀))
    (fun h₁ ↦ ev.trans (congrArg _ h₁))⟩

private noncomputable def boxDimension {m : ℕ} {ι : Type*} [Fintype ι] (b : GridBox m ι) : ℕ :=
  letI : Fintype {i // (b i).interiorCoordinate} := Fintype.ofFinite _
  Fintype.card {i // (b i).interiorCoordinate}

private theorem boxDimension_lt {m : ℕ} {ι : Type*} [Fintype ι] {b c : GridBox m ι}
    (h : boxRegion b ⊆ boxRegion c) (hne : b ≠ c) :
    boxDimension b < boxDimension c := by
  classical
  let s (d : GridBox m ι) := {i // (d i).interiorCoordinate}
  let f : s b → s c := fun i ↦ ⟨i.val, gridSegment_region_le_of_subset
    ((boxRegion_subset_iff b c).mp h i.val) i.property⟩
  let : Fintype (s b) := Fintype.ofFinite _
  let : Fintype (s c) := Fintype.ofFinite _
  change Fintype.card (s b) < Fintype.card (s c)
  apply Fintype.card_lt_of_injective_not_surjective f (fun _ _ eq ↦ Subtype.ext (congrArg (fun z : s c ↦ z.val) eq))
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ c i := by
    by_contra! hn
    exact hne (funext hn)
  have hsub := (boxRegion_subset_iff b c).mp h i
  have hdeg := GridSegment.degenerate_of_ne hsub hi
  have hc := ((b i).region_subset_iff (c i)).mp hsub
  have hstrict : (c i).interiorCoordinate := by
    have hb₁ : (c i).lo.val ≤ (b i).lo.val := hc.1
    have hb₂ : (b i).hi.val ≤ (c i).hi.val := hc.2
    have hb₄ : (b i).lo.val = (b i).hi.val := congrArg Fin.val hdeg
    change (c i).lo.val < (c i).hi.val
    by_contra hn
    have hl : (b i).lo = (c i).lo := Fin.ext (by omega)
    have hr : (b i).hi = (c i).hi := Fin.ext (by omega)
    exact hi (by generalize b i = d at *; generalize c i = e at *; cases d; cases e; simp_all)
  intro hs
  obtain ⟨j, hj⟩ := hs ⟨i, hstrict⟩
  have hv : j.val = i := congrArg Subtype.val hj
  exact (ne_of_lt (show (b j.val).lo < (b j.val).hi from j.property)) (by simpa [hv] using hdeg)

private def gridSegmentRealHomeomorph {m : ℕ} (s : GridSegment m) :
    s.region ≃ₜ Set.Icc ((gridNode m s.lo : I) : ℝ) ((gridNode m s.hi : I) : ℝ) where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x :=
    ⟨⟨x.val, (gridNode m s.lo).property.1.trans x.property.1,
      x.property.2.trans (gridNode m s.hi).property.2⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private def gridSegmentChart {m : ℕ} (s : GridSegment m) (h : s.interiorCoordinate) :
    I ≃ₜ s.region :=
  (iccHomeoI ((gridNode m s.lo : I) : ℝ) ((gridNode m s.hi : I) : ℝ)
    (show ((gridNode m s.lo : I) : ℝ) < ((gridNode m s.hi : I) : ℝ) from
      (gridNode_strictMono m) h)).symm.trans (gridSegmentRealHomeomorph s).symm

private theorem gridSegmentChart_zero {m : ℕ} (s : GridSegment m) (h : s.interiorCoordinate) :
    (gridSegmentChart s h 0).val = gridNode m s.lo := by
  apply Subtype.ext
  change (_ - _) * (0 : ℝ) + _ = _
  ring

private theorem gridSegmentChart_one {m : ℕ} (s : GridSegment m) (h : s.interiorCoordinate) :
    (gridSegmentChart s h 1).val = gridNode m s.hi := by
  apply Subtype.ext
  change (_ - _) * (1 : ℝ) + _ = _
  ring

private def boxChart {m : ℕ} {ι : Type*} [Fintype ι] (b : GridBox m ι) :
    (Fin (boxDimension b) → I) ≃ₜ boxRegion b := by
  classical
  letI : Fintype {i // (b i).interiorCoordinate} := Fintype.ofFinite _
  let e : {i // (b i).interiorCoordinate} ≃ Fin (boxDimension b) := Fintype.equivFin _
  let f (x : Fin (boxDimension b) → I) : boxRegion b :=
    ⟨fun i ↦ if h : (b i).interiorCoordinate then (gridSegmentChart (b i) h (x (e ⟨i, h⟩))).val
      else gridNode m (b i).lo,
      fun i ↦ by dsimp only
                 split_ifs with h
                 · exact (gridSegmentChart (b i) h (x (e ⟨i, h⟩))).property
                 · exact (b i).lo_mem_region⟩
  let g (x : boxRegion b) (j : Fin (boxDimension b)) : I :=
    (gridSegmentChart (b (e.symm j).val) (e.symm j).property).symm
      ⟨x.val (e.symm j).val, x.property (e.symm j).val⟩
  refine {
    toFun := f
    invFun := g
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro x
    funext j
    simp [g, f, (e.symm j).property]
  · intro x
    apply Subtype.ext
    funext i
    by_cases hi : (b i).interiorCoordinate
    · simp only [f, g, dite_eq_left hi]
      rw [Equiv.symm_apply_apply]
      exact congrArg (fun v : (b i).region ↦ v.val)
        ((gridSegmentChart (b i) hi).apply_symm_apply ⟨x.val i, x.property i⟩)
    · have he : (b i).lo = (b i).hi := le_antisymm (b i).le (le_of_not_gt hi)
      change (if h : (b i).interiorCoordinate then _ else _) = _
      rw [dite_eq_right hi]
      apply le_antisymm (x.property i).1
      exact (x.property i).2.trans (le_of_eq (congrArg _ he.symm))
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    by_cases hi : (b i).interiorCoordinate
    · simpa only [f, dite_eq_left hi, Function.comp_def] using continuous_subtype_val.comp
        ((gridSegmentChart (b i) hi).continuous.comp (continuous_apply (e ⟨i, hi⟩)))
    · simpa only [f, dite_eq_right hi] using continuous_const
  · apply continuous_pi
    intro j
    exact (gridSegmentChart (b (e.symm j).val) (e.symm j).property).symm.continuous.comp
      (((continuous_apply _).comp continuous_subtype_val).subtype_mk _)

end GridCharts

section CellExtension

open Set P202.Cellular P202.Topology.DiskCylinder
open P202.Topology (diskCylinderExtension)

variable {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]

private abbrev PathDatum (X Y : Type*) [TopologicalSpace Y] := X × C(I, Y)

private def IsSection (p : C(X, Y)) {T : Type*} (F : T → Y)
    (L : T → PathDatum X Y) : Prop :=
  ∀ z, (L z).2 0 = p (L z).1 ∧ (L z).2 1 = F z

private def productSwap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] : C(X × Y, Y × X) :=
  ContinuousMap.snd.prodMk ContinuousMap.fst

private def diskEnd {n : ℕ} (t : I) : C(Disk n, Disk n × I) :=
  (ContinuousMap.id _).prodMk (ContinuousMap.const _ t)

private def diskSideMap (n : ℕ) : C(Sphere n × I, Disk n × I) :=
  ⟨fun z ↦ (boundaryInclusion n z.1, z.2),
    (continuous_subtype_val.subtype_mk _ |>.comp continuous_fst).prodMk continuous_snd⟩

set_option backward.isDefEq.respectTransparency false in
private theorem extendSection (p : C(X, Y)) (n : ℕ) (F : C(Disk n × I, Y))
    (a : C(Disk n, PathDatum X Y)) (b : C(Sphere n × I, PathDatum X Y))
    (ha : IsSection p (F.comp (diskEnd 0)) a)
    (hb : IsSection p (F.comp (diskSideMap n)) b)
    (hab : ∀ w, b (w, 0) = a (boundaryInclusion n w)) :
    ∃ L : C(Disk n × I, PathDatum X Y), IsSection p F L ∧
      (∀ z, L (z, 0) = a z) ∧ ∀ w t, L (boundaryInclusion n w, t) = b (w, t) := by
  obtain ⟨e, he₀, hes⟩ := diskCylinderExtension n (ContinuousMap.fst.comp a)
    (ContinuousMap.fst.comp b) (fun w ↦ congrArg Prod.fst (hab w))
  obtain ⟨γ, hγ₀, hγs, hγt, hγb⟩ := extendPathFamily n
    (ContinuousMap.snd.comp a) (p.comp (e.comp productSwap)) (F.comp productSwap)
    ((ContinuousMap.snd.comp b).comp productSwap)
    (fun z ↦ by
      change p (e (z, 0)) = (a z).2 0
      rw [he₀]
      exact (ha z).1.symm)
    (fun z ↦ (ha z).2.symm) (fun w ↦ congrArg Prod.snd (hab w))
    (fun w t ↦ by
      change (b (w, t)).2 0 = p (e (boundaryInclusion n w, t))
      rw [hes]
      exact (hb _).1) (fun w t ↦ (hb (w, t)).2)
  exact ⟨e.prodMk (γ.comp productSwap),
    fun z ↦ ⟨hγs z.2 z.1, hγt z.2 z.1⟩,
    fun z ↦ Prod.ext (he₀ z) (hγ₀ z),
    fun w t ↦ Prod.ext (hes w t) (hγb w t)⟩

private def datumInclusion (p : C(X, Y)) {W U : Set Y} (h : W ⊆ U) :
    C(PathDatum (p ⁻¹' W) W, PathDatum (p ⁻¹' U) U) :=
  ((subspaceMap (S := p ⁻¹' W) (U := p ⁻¹' U) fun _ hx ↦ h hx).comp
    ContinuousMap.fst).prodMk
      ((⟨(subspaceMap h).comp, ContinuousMap.continuous_postcomp (subspaceMap h)⟩ :
        C(C(I, W), C(I, U))).comp ContinuousMap.snd)

private def diskWallOutput {n : ℕ} (f : C(Disk n × I, T)) :
    C(diskWall n, T) := f.comp ⟨Subtype.val, continuous_subtype_val⟩

private def diskWallProjection (n : ℕ) : C(diskWall n, Disk n × I) :=
  ⟨Subtype.val, continuous_subtype_val⟩

set_option backward.isDefEq.respectTransparency false in
private theorem extendSectionWithTop (p : C(X, Y)) {W U : Set Y} (h : W ⊆ U)
    (hqW : IsQuasifibration (restrictProjection p W))
    (hqU : IsQuasifibration (restrictProjection p U))
    (n : ℕ) (F : C(Disk n × I, U)) (G : C(Disk n, W))
    (hG : ∀ z, F (z, 1) = subspaceMap h (G z))
    (a : C(Disk n, PathDatum (p ⁻¹' U) U))
    (b : C(Sphere n × I, PathDatum (p ⁻¹' U) U))
    (bW : C(Sphere n, PathDatum (p ⁻¹' W) W))
    (ha : IsSection (restrictProjection p U) (F.comp (diskEnd 0)) a)
    (hb : IsSection (restrictProjection p U) (F.comp (diskSideMap n)) b)
    (hbW : IsSection (restrictProjection p W) (G ∘ boundaryInclusion n) bW)
    (hab : ∀ w, b (w, 0) = a (boundaryInclusion n w))
    (hbUW : ∀ w, datumInclusion p h (bW w) = b (w, 1)) :
    ∃ L : C(Disk n × I, PathDatum (p ⁻¹' U) U),
      IsSection (restrictProjection p U) F L ∧
      (∀ z, L (z, 0) = a z) ∧ (∀ w t, L (boundaryInclusion n w, t) = b (w, t)) ∧
      ∃ L₁ : C(Disk n, PathDatum (p ⁻¹' W) W), ∀ z, datumInclusion p h (L₁ z) = L (z, 1) := by
  let f := restrictProjection p W
  let f' := restrictProjection p U
  let G' := (subspaceMap h).comp G
  obtain ⟨L, hL, hL₀, hLs⟩ := extendSection f' n F a b ha hb hab
  let i : C(Sphere n, Disk n) := ⟨boundaryInclusion n, continuous_subtype_val.subtype_mk _⟩
  let c := pathPullbackFamily (f := f) (g := G) i (ContinuousMap.fst.comp bW)
    (ContinuousMap.snd.comp bW) (fun w ↦ (hbW w).1) (fun w ↦ (hbW w).2)
  let d := pathPullbackFamily (f := f') (g := G') (ContinuousMap.id _)
    (ContinuousMap.fst.comp (L.comp (diskEnd 1)))
    (ContinuousMap.snd.comp (L.comp (diskEnd 1)))
    (fun z ↦ (hL (z, 1)).1) (fun z ↦ (hL (z, 1)).2.trans (hG z))
  have hcd (w : Sphere n) : restrictPullback p h G (c w) = d (boundaryInclusion n w) := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change datumInclusion p h (bW w) = L (boundaryInclusion n w, 1)
    rw [hbUW, hLs]
  obtain ⟨e, _, _, H, hH⟩ := restrictPullback_sectionLifting p h hqW hqU n G c d hcd (fun _ ↦ rfl)
  let topH : C(Disk n, C(I, PathDatum (p ⁻¹' U) U)) :=
    (((pullbackPoint f' G').prodMk (pullbackPath f' G')).comp
      (H.toContinuousMap.comp productSwap)).curry
  let bottomH : C(Disk n, C(I, PathDatum (p ⁻¹' U) U)) :=
    (a.comp ContinuousMap.fst : C(Disk n × I, PathDatum (p ⁻¹' U) U)).curry
  let sideH : C(Sphere n × I, C(I, PathDatum (p ⁻¹' U) U)) :=
    (b.comp ContinuousMap.fst : C((Sphere n × I) × I, PathDatum (p ⁻¹' U) U)).curry
  obtain ⟨Q, hQ₀, hQ₁, hQs⟩ := exists_diskWallMap bottomH topH sideH
    (fun w ↦ ContinuousMap.ext fun _ ↦ hab w)
    (fun w ↦ ContinuousMap.ext fun t ↦ by
      change b (w, 1) =
        ((H (t, boundaryInclusion n w)).val.2.1, (H (t, boundaryInclusion n w)).val.2.2)
      rw [H.eq_fst _ ⟨w, rfl⟩, ← hLs]
      rfl)
  let E := parametrization n
  let wall := sphereToDiskWall n
  let F' := F.comp (E : C(Disk (n + 1), Disk n × I))
  let aps := L.comp (E : C(Disk (n + 1), Disk n × I))
  let bps : C(Sphere (n + 1) × I, PathDatum (p ⁻¹' U) U) := (Q.comp wall).uncurry
  have hQ (v : diskWall n) (t : I) : (Q v t).2 0 = f' (Q v t).1 ∧
      (Q v t).2 1 = F v.val := by
    apply diskWall_cases (fun v ↦ (Q v t).2 0 = f' (Q v t).1 ∧ (Q v t).2 1 = F v.val)
      _ _ _ v
    · intro w u
      rw [hQs]
      exact hb (w, u)
    · intro z
      rw [hQ₀]
      exact ha z
    · intro z
      rw [hQ₁]
      exact ⟨(H (t, z)).property.1, by
        change (H (t, z)).val.2.2 1 = F (z, 1)
        rw [(H (t, z)).property.2, hH, hG]
        rfl⟩
  have hQinit (v : diskWall n) : Q v 0 = L v.val := by
    apply diskWall_cases (fun v ↦ Q v 0 = L v.val) _ _ _ v
    · intro w u
      rw [hQs]
      exact (hLs w u).symm
    · intro z
      rw [hQ₀]
      exact (hL₀ z).symm
    · intro z
      rw [hQ₁]
      change ((H (0, z)).val.2.1, (H (0, z)).val.2.2) = L (z, 1)
      rw [H.apply_zero]
      rfl
  obtain ⟨N, hN, _, hNs⟩ := extendSection f' (n + 1) (F'.comp ContinuousMap.fst) aps bps
    (fun z ↦ hL (E z)) (fun z ↦ hQ (wall z.1) z.2) (fun w ↦ hQinit (wall w))
  let N₁ : C(Disk n × I, PathDatum (p ⁻¹' U) U) :=
    N.comp ((E.symm : C(Disk n × I, Disk (n + 1))).prodMk (ContinuousMap.const _ 1))
  have hNwall (v : diskWall n) : N₁ v.val = Q v 1 := by
    change N (boundaryInclusion (n + 1) (diskWallToSphere n v), 1) = _
    rw [hNs]
    change Q (wall (diskWallToSphere n v)) 1 = _
    rw [sphereToDiskWall_diskWallToSphere]
  refine ⟨N₁, ?_, ?_, ?_, ?_⟩
  · intro z
    refine ⟨(hN (E.symm z, 1)).1, ?_⟩
    have hh := (hN (E.symm z, 1)).2
    change (N₁ z).2 1 = F (E (E.symm z)) at hh
    rwa [E.apply_symm_apply] at hh
  · intro z
    change N₁ (diskBottom z).val = _
    rw [hNwall, hQ₀]
    rfl
  · intro w t
    change N₁ (diskSide w t).val = _
    rw [hNwall, hQs]
    rfl
  · refine ⟨((pullbackPoint f G).prodMk (pullbackPath f G)).comp e, fun z ↦ ?_⟩
    change _ = N₁ (diskTop z).val
    rw [hNwall, hQ₁]
    change _ = ((H (1, z)).val.2.1, (H (1, z)).val.2.2)
    rw [H.apply_one]
    rfl

end CellExtension

section GridGeometry

open Set P202.Cellular P202.Topology.DiskCylinder

private theorem boxChart_boundary {m : ℕ} {ι : Type*} [Fintype ι] (b : GridBox m ι)
    (x : Fin (boxDimension b) → I) :
    (boxChart b x).val ∈ boxBoundary b ↔ x ∈ Cube.boundary (Fin (boxDimension b)) := by
  classical
  let : Fintype {i // (b i).interiorCoordinate} := Fintype.ofFinite _
  let e : {i // (b i).interiorCoordinate} ≃ Fin (boxDimension b) := Fintype.equivFin _
  have hev (i : ι) (hi : (b i).interiorCoordinate) :
      (boxChart b x).val i = (gridSegmentChart (b i) hi (x (e ⟨i, hi⟩))).val := by
    change (if h : (b i).interiorCoordinate then _ else _) = _
    rw [dite_eq_left hi]
  constructor
  · rintro ⟨i, hi, hx⟩
    refine ⟨e ⟨i, hi⟩, ?_⟩
    rw [hev i hi, ← gridSegmentChart_zero (b i) hi, ← gridSegmentChart_one (b i) hi] at hx
    exact hx.imp (fun h ↦ (gridSegmentChart (b i) hi).injective (Subtype.ext h))
      (fun h ↦ (gridSegmentChart (b i) hi).injective (Subtype.ext h))
  · rintro ⟨j, hj⟩
    let i := e.symm j
    refine ⟨i.val, i.property, ?_⟩
    rw [hev i.val i.property, show e i = j from e.apply_symm_apply j]
    rcases (show x j = 0 ∨ x j = 1 from hj) with h | h
    · exact Or.inl (h ▸ gridSegmentChart_zero (b i.val) i.property)
    · exact Or.inr (h ▸ gridSegmentChart_one (b i.val) i.property)

private def boxDisk {m : ℕ} {ι : Type*} [Fintype ι] (b : GridBox m ι) :
    Disk (boxDimension b) ≃ₜ boxRegion b := (cube _).trans (boxChart b)

private theorem boxDisk_boundary {m : ℕ} {ι : Type*} [Fintype ι] (b : GridBox m ι)
    (z : Disk (boxDimension b)) : (boxDisk b z).val ∈ boxBoundary b ↔ ‖z.val‖ = 1 := by
  exact (boxChart_boundary b (cube _ z)).trans (cube_boundary _ z)

private theorem boxBoundary_face {m : ℕ} {ι : Type*} [Fintype ι]
    {b : GridBox m ι} {x : ι → I} (hx : x ∈ boxRegion b) (h : x ∈ boxBoundary b) :
    ∃ c : GridBox m ι, x ∈ boxRegion c ∧ boxRegion c ⊆ boxRegion b ∧
      boxDimension c < boxDimension b := by
  classical
  obtain ⟨i, hi, h⟩ := h
  obtain ⟨k, hk₁, hk₂, hxk⟩ : ∃ k, (b i).lo ≤ k ∧ k ≤ (b i).hi ∧ x i = gridNode m k :=
    h.elim (fun e ↦ ⟨(b i).lo, le_rfl, (b i).le, e⟩)
      (fun e ↦ ⟨(b i).hi, (b i).le, le_rfl, e⟩)
  let v : GridSegment m := ⟨k, k, le_rfl, Nat.le_succ _⟩
  let c := Function.update b i v
  have hsub : boxRegion c ⊆ boxRegion b := by
    apply (boxRegion_subset_iff _ _).mpr
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [c, Function.update_self] using
        (v.region_subset_iff (b i)).mpr ⟨hk₁, hk₂⟩
    · simp [c, Function.update_of_ne hj]
  refine ⟨c, ?_, hsub, boxDimension_lt hsub ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simp only [c, Function.update_self, hxk]
      exact v.lo_mem_region
    · simpa only [c, Function.update_of_ne hj] using hx j
  · intro e
    have ev : v = b i := by simpa [c] using congrFun e i
    have : v.lo < v.hi := ev ▸ hi
    exact (lt_irrefl _ this)

private theorem boxRegion_outer {m : ℕ} {ι : Type*} {b : GridBox m ι} {x : ι → I}
    (hx : x ∈ boxRegion b) (ho : x ∈ Cube.boundary ι) :
    x ∈ boxBoundary b ∨ boxRegion b ⊆ Cube.boundary ι := by
  obtain ⟨i, hi⟩ := ho
  by_cases ha : (b i).interiorCoordinate
  · left
    exact ⟨i, ha, hi.imp
      (fun h ↦ h.trans (le_antisymm (h ▸ (hx i).1) (by exact (gridNode m (b i).lo).property.1)).symm)
      (fun h ↦ h.trans (le_antisymm (by exact (gridNode m (b i).hi).property.2)
        (h ▸ (hx i).2)).symm)⟩
  · right
    have he : (b i).lo = (b i).hi := le_antisymm (b i).le (le_of_not_gt ha)
    intro z hz
    have ex (w : ι → I) (hw : w ∈ boxRegion b) : w i = gridNode m (b i).lo :=
      le_antisymm (he ▸ (hw i).2) (hw i).1
    exact ⟨i, hi.imp ((ex z hz |>.trans (ex x hx).symm).trans)
      ((ex z hz |>.trans (ex x hx).symm).trans)⟩

private theorem boxBoundary_isClosed (ι : Type*) [Fintype ι] :
    IsClosed (Cube.boundary ι) := by
  rw [show Cube.boundary ι = ⋃ i, {x : ι → I | x i = 0} ∪ {x | x i = 1} by
    ext x; simp [Cube.boundary]]
  exact (locallyFinite_of_finite _).isClosed_iUnion fun i ↦
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

private theorem boxRegion_dist_le {m : ℕ} {ι : Type*} [Fintype ι] {b : GridBox m ι}
    {x y : ι → I} (hx : x ∈ boxRegion b) (hy : y ∈ boxRegion b) :
    dist x y ≤ 1 / (m + 1 : ℝ) :=
  (dist_pi_le_iff (by positivity)).2 fun i ↦ GridSegment.dist_le (hx i) (hy i)

private theorem exists_fine_grid {ι : Type*} [Fintype ι] {B : Type*} [TopologicalSpace B]
    (F : C((ι → I) × I, B)) {U V : Set B} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) :
    ∃ m, ∀ (b : GridBox m ι) (k : Fin (m + 1)),
      MapsTo F (boxRegion b ×ˢ (GridSegment.edge m k).region) U ∨
      MapsTo F (boxRegion b ×ˢ (GridSegment.edge m k).region) V := by
  let cover : Bool → Set ((ι → I) × I) := fun a ↦ F ⁻¹' (if a then U else V)
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun a ↦ F.continuous.isOpen_preimage _ (by cases a <;> assumption))
    (show univ ⊆ ⋃ a, cover a by
      intro z _
      have hz : F z ∈ U ∪ V := hUV ▸ mem_univ _
      exact hz.elim (fun hu ↦ mem_iUnion.mpr ⟨true, hu⟩) (fun hv ↦ mem_iUnion.mpr ⟨false, hv⟩))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m, ?_⟩
  intro b k
  let S := boxRegion b ×ˢ (GridSegment.edge m k).region
  let z : (ι → I) × I := (fun i ↦ gridNode m (b i).lo, gridNode m (GridSegment.edge m k).lo)
  have hz : z ∈ S := ⟨fun i ↦ (b i).lo_mem_region, (GridSegment.edge m k).lo_mem_region⟩
  obtain ⟨a, ha⟩ := hball z (mem_univ _)
  have hin : S ⊆ cover a := by
    intro w hw
    apply ha
    apply lt_of_le_of_lt _ hm
    rw [Prod.dist_eq, max_le_iff]
    exact ⟨boxRegion_dist_le hw.1 hz.1, GridSegment.dist_le hw.2 hz.2⟩
  cases a
  · exact Or.inr hin
  · exact Or.inl hin

end GridGeometry

section CellExtensionInBase

open Set P202.Cellular

variable {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]

private def PathSupported (u : Set Y) (a : PathDatum X Y) : Prop :=
  ∀ s, a.2 s ∈ u

private def restrictDatum (p : C(X, Y)) (U : Set Y) (a : C(T, PathDatum X Y))
    (ha : ∀ z, (a z).2 0 = p (a z).1) (hu : ∀ z, PathSupported U (a z)) :
    C(T, PathDatum (p ⁻¹' U) U) :=
  (⟨fun z ↦ ⟨(a z).1, show p (a z).1 ∈ U from ha z ▸ hu z 0⟩,
    (continuous_fst.comp a.continuous).subtype_mk _⟩ : C(T, p ⁻¹' U)).prodMk
    ((⟨fun z : T × I ↦ ⟨(a z.1).2 z.2, hu z.1 z.2⟩,
      (ContinuousMap.snd.comp a).uncurry.continuous.subtype_mk _⟩ : C(T × I, U)).curry)

private def forgetDatum (p : C(X, Y)) (U : Set Y) :
    C(PathDatum (p ⁻¹' U) U, PathDatum X Y) :=
  ((⟨Subtype.val, continuous_subtype_val⟩ : C(p ⁻¹' U, X)).comp ContinuousMap.fst).prodMk
    ((⟨(⟨Subtype.val, continuous_subtype_val⟩ : C(U, Y)).comp,
      ContinuousMap.continuous_postcomp _⟩ : C(C(I, U), C(I, Y))).comp ContinuousMap.snd)

set_option backward.isDefEq.respectTransparency false in
private theorem extendSectionWithSupport (p : C(X, Y)) {W U : Set Y} (h : W ⊆ U)
    (hqW : IsQuasifibration (restrictProjection p W))
    (hqU : IsQuasifibration (restrictProjection p U))
    (n : ℕ) (F : C(Disk n × I, Y))
    (hF : ∀ z, F z ∈ U) (hG : ∀ z, F (z, 1) ∈ W)
    (a : C(Disk n, PathDatum X Y)) (b : C(Sphere n × I, PathDatum X Y))
    (ha : IsSection p (F.comp (diskEnd 0)) a)
    (hb : IsSection p (F.comp (diskSideMap n)) b)
    (hab : ∀ w, b (w, 0) = a (boundaryInclusion n w))
    (haU : ∀ z, PathSupported U (a z)) (hbU : ∀ z, PathSupported U (b z))
    (hbW : ∀ w, PathSupported W (b (w, 1))) :
    ∃ L : C(Disk n × I, PathDatum X Y),
      IsSection p F L ∧ (∀ z, L (z, 0) = a z) ∧
      (∀ w t, L (boundaryInclusion n w, t) = b (w, t)) ∧
      (∀ z, PathSupported U (L z)) ∧ ∀ z, PathSupported W (L (z, 1)) := by
  let F' : C(Disk n × I, U) := ⟨fun z ↦ ⟨F z, hF z⟩, F.continuous.subtype_mk _⟩
  let G' : C(Disk n, W) := ⟨fun z ↦ ⟨F (z, 1), hG z⟩,
    ((F.comp (diskEnd 1)).continuous).subtype_mk _⟩
  let a' := restrictDatum p U a (fun z ↦ (ha z).1) haU
  let b' := restrictDatum p U b (fun z ↦ (hb z).1) hbU
  let top : C(Sphere n, Sphere n × I) := (ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)
  let bW := restrictDatum p W (b.comp top) (fun z ↦ (hb (z, 1)).1) hbW
  have hab' (w : Sphere n) : b' (w, 0) = a' (boundaryInclusion n w) := by
    refine Prod.ext (Subtype.ext (congrArg Prod.fst (hab w))) ?_
    apply ContinuousMap.ext
    intro s
    apply Subtype.ext
    exact congrArg (fun d : PathDatum X Y ↦ d.2 s) (hab w)
  obtain ⟨L, hL, hL₀, hLs, L₁, hL₁⟩ := extendSectionWithTop p h hqW hqU n F' G'
    (fun _ ↦ rfl) a' b' bW
    (fun z ↦ ⟨Subtype.ext (ha z).1, Subtype.ext (ha z).2⟩)
    (fun z ↦ ⟨Subtype.ext (hb z).1, Subtype.ext (hb z).2⟩)
    (fun w ↦ ⟨Subtype.ext (hb (w, 1)).1, Subtype.ext (hb (w, 1)).2⟩)
    hab' (fun _ ↦ rfl)
  let L' := (forgetDatum p U).comp L
  refine ⟨L', ?_, ?_, ?_, fun z s ↦ ((L z).2 s).property, ?_⟩
  · intro z
    exact ⟨congrArg Subtype.val (hL z).1, congrArg Subtype.val (hL z).2⟩
  · intro z
    change forgetDatum p U (L (z, 0)) = a z
    rw [hL₀]
    rfl
  · intro w t
    change forgetDatum p U (L (boundaryInclusion n w, t)) = b (w, t)
    rw [hLs]
    rfl
  · intro z s
    change ((L (z, 1)).2 s).val ∈ W
    rw [← hL₁]
    exact ((L₁ z).2 s).property

end CellExtensionInBase

section Gluing

open Set

variable {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z]

private def spatialInclusion (S : Set A) : C(S × I, A × I) :=
  ((⟨Subtype.val, continuous_subtype_val⟩ : C(S, A)).comp ContinuousMap.fst).prodMk
    ContinuousMap.snd

private def cylinderInclusion {S R : Set A} (h : S ⊆ R) : C(S × I, R × I) :=
  ((subspaceMap h).comp ContinuousMap.fst).prodMk ContinuousMap.snd

private theorem pasteSpatialFamily {ι : Type*} [Finite ι] (S : Set A) (D : ι → Set A)
    (hD : ∀ i, IsClosed (D i)) (cover : ∀ x ∈ S, ∃ i, x ∈ D i)
    (f : ∀ i, C(D i × I, Z))
    (agree : ∀ i j x (hi : x ∈ D i) (hj : x ∈ D j) t,
      f i (⟨x, hi⟩, t) = f j (⟨x, hj⟩, t)) :
    ∃ L : C(S × I, Z), ∀ i x (hx : x ∈ S) (hi : x ∈ D i) t,
      L (⟨x, hx⟩, t) = f i (⟨x, hi⟩, t) := by
  let Cx (i : ι) : Set (S × I) := {z | z.1.val ∈ D i}
  let f' (i : ι) : C(Cx i, Z) := (f i).comp
    ⟨fun z ↦ (⟨z.val.1.val, z.property⟩, z.val.2),
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
        |>.prodMk (continuous_snd.comp continuous_subtype_val)⟩
  have hC : ⋃ i, Cx i = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    obtain ⟨i, hi⟩ := cover z.1.val z.1.property
    exact mem_iUnion.mpr ⟨i, hi⟩
  have hEq (i j : ι) (z : S × I) (hi : z ∈ Cx i) (hj : z ∈ Cx j) :
      f' i ⟨z, hi⟩ = f' j ⟨z, hj⟩ := agree i j z.1.val hi hj z.2
  let L := liftCover Cx (fun i ↦ f' i) hEq hC
  have hL (i : ι) (z : S × I) (hz : z ∈ Cx i) : L z = f' i ⟨z, hz⟩ :=
    liftCover_of_mem hz
  refine ⟨⟨L, ?_⟩, fun i x hx hi t ↦ hL i (⟨x, hx⟩, t) hi⟩
  apply (locallyFinite_of_finite Cx).continuous hC
  · exact fun i ↦ (hD i).preimage (continuous_subtype_val.comp continuous_fst)
  · intro i
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (f' i).continuous.congr (fun z ↦ (hL i z.val z.property).symm)

end Gluing

section SlabGeometry

open Set

variable {ι : Type*} [Fintype ι] {m : ℕ}

private def gridSkeleton (m : ℕ) (ι : Type*) [Fintype ι] (k : ℕ) : Set (ι → I) :=
  Cube.boundary ι ∪ ⋃ b : {b : GridBox m ι // boxDimension b < k}, boxRegion b.val

private theorem gridSkeleton_isClosed (m : ℕ) (ι : Type*) [Fintype ι] (k : ℕ) :
    IsClosed (gridSkeleton m ι k) :=
  (boxBoundary_isClosed ι).union ((locallyFinite_of_finite _).isClosed_iUnion
    (fun b ↦ boxRegion_isClosed b.val))

private theorem box_mem_gridSkeleton {k : ℕ} {b : GridBox m ι} (h : boxDimension b < k) :
    boxRegion b ⊆ gridSkeleton m ι k :=
  fun _ hx ↦ Or.inr (mem_iUnion.mpr ⟨⟨b, h⟩, hx⟩)

private theorem boxBoundary_mem_gridSkeleton {b : GridBox m ι} {x : ι → I}
    (hx : x ∈ boxRegion b) (hb : x ∈ boxBoundary b) :
    x ∈ gridSkeleton m ι (boxDimension b) := by
  obtain ⟨c, hc, _, hlt⟩ := boxBoundary_face hx hb
  exact box_mem_gridSkeleton hlt hc

/-- A point of the old skeleton on a new box is on its boundary unless the
whole box is in the exterior boundary, where the lift is already specified. -/
private theorem box_overlaps_gridSkeleton {b : GridBox m ι} {x : ι → I}
    (hx : x ∈ boxRegion b) (h : x ∈ gridSkeleton m ι (boxDimension b))
    (hne : ¬ boxRegion b ⊆ Cube.boundary ι) : x ∈ boxBoundary b := by
  rcases h with ho | ho
  · exact (boxRegion_outer hx ho).resolve_right hne
  · obtain ⟨⟨c, hlt⟩, hc⟩ := mem_iUnion.mp ho
    let d := boxMeet b c ⟨x, hx, hc⟩
    have he : boxRegion d = boxRegion b ∩ boxRegion c := boxMeet_region b c _
    have hn : d ≠ b := by
      intro hh
      have hsub : boxRegion b ⊆ boxRegion c := by
        rw [← hh, he]
        exact inter_subset_right
      have hnc : b ≠ c := fun e ↦ by
        change boxDimension c < boxDimension b at hlt
        exact (lt_irrefl _ (e ▸ hlt))
      exact (not_lt_of_ge (le_of_lt hlt)) (boxDimension_lt hsub hnc)
    apply boxRegion_subset_boundary (b := d) (c := b) (by rw [he]; exact inter_subset_left) hn
    exact he ▸ ⟨hx, hc⟩

/-- A point of a box away from its boundary lies in another box only when the
first box is a face of the second. -/
private theorem box_subset_of_overlaps_interior {b c : GridBox m ι} {x : ι → I}
    (hx : x ∈ boxRegion b) (hy : x ∈ boxRegion c) (hb : x ∉ boxBoundary b) :
    boxRegion b ⊆ boxRegion c := by
  let d := boxMeet b c ⟨x, hx, hy⟩
  have he : boxRegion d = boxRegion b ∩ boxRegion c := boxMeet_region b c _
  by_cases hd : d = b
  · rw [← hd, he]
    exact inter_subset_right
  · exact (hb (boxRegion_subset_boundary
      (show boxRegion d ⊆ boxRegion b by rw [he]; exact inter_subset_left) hd
      (he ▸ ⟨hx, hy⟩))).elim

private theorem box_sameDimension_overlap {b c : GridBox m ι} {x : ι → I}
    (hbc : b ≠ c) (hd : boxDimension b = boxDimension c)
    (hb : x ∈ boxRegion b) (hc : x ∈ boxRegion c) :
    x ∈ boxBoundary b := by
  by_contra hn
  have hsub := box_subset_of_overlaps_interior hb hc hn
  exact (ne_of_lt (boxDimension_lt hsub hbc)) hd

end SlabGeometry

section Slab

open Set P202.Cellular P202.Topology.DiskCylinder

variable {ι : Type*} [Fintype ι] {m : ℕ}
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private def coverPatch (U V : Set Y) (a b : Prop) : Set Y :=
  {y | (a → y ∈ U) ∧ (b → y ∈ V)}

private theorem quasifibration_coverPatch (p : C(X, Y)) {U V : Set Y} {a b : Prop}
    (hab : a ∨ b) (hU : IsQuasifibration (restrictProjection p U))
    (hV : IsQuasifibration (restrictProjection p V))
    (hUV : IsQuasifibration (restrictProjection p (U ∩ V))) :
    IsQuasifibration (restrictProjection p (coverPatch U V a b)) := by
  by_cases ha : a <;> by_cases hb : b
  · rwa [show coverPatch U V a b = U ∩ V by ext; simp [coverPatch, ha, hb]]
  · rwa [show coverPatch U V a b = U by ext; simp [coverPatch, ha, hb]]
  · rwa [show coverPatch U V a b = V by ext; simp [coverPatch, ha, hb]]
  · exact (hab.elim ha hb).elim

private def slabFits (F : C((ι → I) × I, Y)) (U : Set Y) (b : GridBox m ι) : Prop :=
  ∀ x ∈ boxRegion b, ∀ t, F (x, t) ∈ U

private def slabTopFits (F : C((ι → I) × I, Y)) (U : Set Y) (b : GridBox m ι) : Prop :=
  ∀ x ∈ boxRegion b, F (x, 1) ∈ U

private def slabPatch (F : C((ι → I) × I, Y)) (U V : Set Y) (b : GridBox m ι) : Set Y :=
  coverPatch U V (slabFits F U b) (slabFits F V b)

private def slabTopPatch (F : C((ι → I) × I, Y)) (U V : Set Y) (b : GridBox m ι) : Set Y :=
  coverPatch U V (slabTopFits F U b) (slabTopFits F V b)

omit [Fintype ι] in
private theorem slabPatch_mono {F : C((ι → I) × I, Y)} {U V : Set Y} {b c : GridBox m ι}
    (h : boxRegion b ⊆ boxRegion c) : slabPatch F U V b ⊆ slabPatch F U V c :=
  fun _ hy ↦ ⟨fun hu ↦ hy.1 (fun x hx t ↦ hu x (h hx) t),
    fun hv ↦ hy.2 (fun x hx t ↦ hv x (h hx) t)⟩

omit [Fintype ι] in
private theorem slabTopPatch_mono {F : C((ι → I) × I, Y)} {U V : Set Y} {b c : GridBox m ι}
    (h : boxRegion b ⊆ boxRegion c) : slabTopPatch F U V b ⊆ slabTopPatch F U V c :=
  fun _ hy ↦ ⟨fun hu ↦ hy.1 (fun x hx ↦ hu x (h hx)),
    fun hv ↦ hy.2 (fun x hx ↦ hv x (h hx))⟩

private structure SlabExtension (m : ℕ) (p : C(X, Y)) (U V : Set Y)
    (F : C((ι → I) × I, Y)) (a : C((ι → I), PathDatum X Y)) (S : Set (ι → I)) where
  lift : C(S × I, PathDatum X Y)
  section_property : IsSection p (F.comp (spatialInclusion S)) lift
  bottom : ∀ x : S, lift (x, 0) = a x.val
  fixed : ∀ (x : S), x.val ∈ Cube.boundary ι → ∀ t, lift (x, t) = a x.val
  supported : ∀ (b : GridBox m ι) (x : S), x.val ∈ boxRegion b →
    ∀ t, PathSupported (slabPatch F U V b) (lift (x, t))
  top_supported : ∀ (b : GridBox m ι) (x : S), x.val ∈ boxRegion b →
    PathSupported (slabTopPatch F U V b) (lift (x, 1))

set_option backward.isDefEq.respectTransparency false in
private theorem extendSlab_onBox (p : C(X, Y)) {U V : Set Y}
    (hU : IsQuasifibration (restrictProjection p U))
    (hV : IsQuasifibration (restrictProjection p V))
    (hUV : IsQuasifibration (restrictProjection p (U ∩ V)))
    (F : C((ι → I) × I, Y)) (a : C((ι → I), PathDatum X Y))
    (ha : IsSection p (fun x ↦ F (x, 0)) a)
    (haS : ∀ b : GridBox m ι, ∀ x ∈ boxRegion b, PathSupported (slabPatch F U V b) (a x))
    (b : GridBox m ι) (hcover : slabFits F U b ∨ slabFits F V b)
    (k : ℕ) (hk : boxDimension b = k)
    (old : SlabExtension m p U V F a (gridSkeleton m ι k)) :
    ∃ L : C(boxRegion b × I, PathDatum X Y),
      IsSection p (F.comp (spatialInclusion _)) L ∧
      (∀ x : boxRegion b, L (x, 0) = a x.val) ∧
      (∀ (x : boxRegion b) (hx : x.val ∈ gridSkeleton m ι k) t,
        L (x, t) = old.lift (⟨x.val, hx⟩, t)) ∧
      (∀ z, PathSupported (slabPatch F U V b) (L z)) ∧
      ∀ x, PathSupported (slabTopPatch F U V b) (L (x, 1)) := by
  classical
  subst k
  let S := gridSkeleton m ι (boxDimension b)
  by_cases he : boxRegion b ⊆ Cube.boundary ι
  · let j : boxRegion b ⊆ S := fun _ hx ↦ Or.inl (he hx)
    exact ⟨old.lift.comp (cylinderInclusion j), fun z ↦ old.section_property ((cylinderInclusion j) z),
      fun x ↦ old.bottom ⟨x.val, j x.property⟩, fun _ _ _ ↦ rfl,
      fun z ↦ old.supported b ⟨z.1.val, j z.1.property⟩ z.1.property z.2,
      fun x ↦ old.top_supported b ⟨x.val, j x.property⟩ x.property⟩
  let n := boxDimension b
  let e := boxDisk b
  let chart : C(Disk n, (ι → I)) := ⟨fun z ↦ (e z).val, continuous_subtype_val.comp e.continuous⟩
  let chartCylinder : C(Disk n × I, (ι → I) × I) :=
    (chart.comp ContinuousMap.fst).prodMk ContinuousMap.snd
  have hSide (w : Sphere n) : chart (boundaryInclusion n w) ∈ S := by
    apply boxBoundary_mem_gridSkeleton (e (boundaryInclusion n w)).property
    apply (boxDisk_boundary b (boundaryInclusion n w)).mpr
    change ‖w.val‖ = 1
    simpa only [Metric.mem_sphere, dist_zero_right] using w.property
  let jSide : C(Sphere n, S) :=
    ⟨fun w ↦ ⟨chart (boundaryInclusion n w), hSide w⟩,
      (chart.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  let jCylinder : C(Sphere n × I, S × I) :=
    (jSide.comp ContinuousMap.fst).prodMk ContinuousMap.snd
  have hTopCover : slabTopFits F U b ∨ slabTopFits F V b :=
    hcover.imp (fun h x hx ↦ h x hx 1) (fun h x hx ↦ h x hx 1)
  obtain ⟨D, hD, hD₀, hDside, hDU, hDW⟩ := extendSectionWithSupport p
    (show slabTopPatch F U V b ⊆ slabPatch F U V b from
      fun _ hy ↦ ⟨fun hu ↦ hy.1 (fun x hx ↦ hu x hx 1),
        fun hv ↦ hy.2 (fun x hx ↦ hv x hx 1)⟩)
    (quasifibration_coverPatch p hTopCover hU hV hUV)
    (quasifibration_coverPatch p hcover hU hV hUV) n (F.comp chartCylinder)
    (fun z ↦ ⟨fun hu ↦ hu _ (e z.1).property z.2, fun hv ↦ hv _ (e z.1).property z.2⟩)
    (fun z ↦ ⟨fun hu ↦ hu _ (e z).property, fun hv ↦ hv _ (e z).property⟩)
    (a.comp chart) (old.lift.comp jCylinder)
    (fun z ↦ ha (chart z)) (fun z ↦ old.section_property (jCylinder z))
    (fun w ↦ old.bottom (jSide w))
    (fun z ↦ haS b _ (e z).property)
    (fun z ↦ old.supported b (jSide z.1) (e (boundaryInclusion n z.1)).property z.2)
    (fun w ↦ old.top_supported b (jSide w) (e (boundaryInclusion n w)).property)
  let D' := D.comp (((e.symm : C(boxRegion b, Disk n)).comp ContinuousMap.fst).prodMk ContinuousMap.snd)
  refine ⟨D', ?_, ?_, ?_, fun z ↦ hDU (e.symm z.1, z.2), fun z ↦ hDW (e.symm z)⟩
  · intro z
    refine ⟨(hD (e.symm z.1, z.2)).1, ?_⟩
    have ht := (hD (e.symm z.1, z.2)).2
    change (D' z).2 1 = F ((e (e.symm z.1)).val, z.2) at ht
    rwa [e.apply_symm_apply] at ht
  · intro z
    change D (e.symm z, 0) = a z.val
    rw [hD₀]
    change a (e (e.symm z)).val = _
    rw [e.apply_symm_apply]
  · intro z hz t
    have hbd : z.val ∈ boxBoundary b := box_overlaps_gridSkeleton z.property hz he
    have hn : ‖(e.symm z).val‖ = 1 := (boxDisk_boundary b (e.symm z)).mp (by
      change (e (e.symm z)).val ∈ boxBoundary b
      rwa [e.apply_symm_apply])
    let w : Sphere n := ⟨(e.symm z).val, by rwa [Metric.mem_sphere, dist_zero_right]⟩
    have hwe : boundaryInclusion n w = e.symm z := rfl
    have hj : jSide w = ⟨z.val, hz⟩ := by
      apply Subtype.ext
      change (e (boundaryInclusion n w)).val = _
      rw [hwe, e.apply_symm_apply]
    change D (e.symm z, t) = _
    rw [← hwe, hDside]
    change old.lift (jSide w, t) = _
    rw [hj]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem extendSlab_skeleton (p : C(X, Y)) {U V : Set Y}
    (hU : IsQuasifibration (restrictProjection p U))
    (hV : IsQuasifibration (restrictProjection p V))
    (hUV : IsQuasifibration (restrictProjection p (U ∩ V)))
    (F : C((ι → I) × I, Y)) (a : C((ι → I), PathDatum X Y))
    (ha : IsSection p (fun x ↦ F (x, 0)) a)
    (haS : ∀ b : GridBox m ι, ∀ x ∈ boxRegion b, PathSupported (slabPatch F U V b) (a x))
    (hSide : ∀ x ∈ Cube.boundary ι, ∀ t s, (a x).2 s = F (x, t))
    (hcover : ∀ b : GridBox m ι, slabFits F U b ∨ slabFits F V b) (k : ℕ) :
    Nonempty (SlabExtension m p U V F a (gridSkeleton m ι k)) := by
  classical
  induction k with
  | zero =>
    have he : gridSkeleton m ι 0 = Cube.boundary ι := by
      ext z
      simp [gridSkeleton]
    rw [he]
    refine ⟨{
      lift := a.comp ((⟨Subtype.val, continuous_subtype_val⟩ : C(Cube.boundary ι, (ι → I))).comp
        ContinuousMap.fst)
      section_property := fun z ↦ ⟨(ha z.1.val).1, hSide z.1.val z.1.property z.2 1⟩
      bottom := fun _ ↦ rfl
      fixed := fun _ _ _ ↦ rfl
      supported := fun b z hz t s ↦ ⟨fun hu ↦ by
        change (a z.val).2 s ∈ U
        rw [hSide z.val z.property t s]
        exact hu _ hz t,
        fun hv ↦ by
          change (a z.val).2 s ∈ V
          rw [hSide z.val z.property t s]
          exact hv _ hz t⟩
      top_supported := fun b z hz s ↦ ⟨fun hu ↦ by
        change (a z.val).2 s ∈ U
        rw [hSide z.val z.property 1 s]
        exact hu _ hz,
        fun hv ↦ by
          change (a z.val).2 s ∈ V
          rw [hSide z.val z.property 1 s]
          exact hv _ hz⟩ }⟩
  | succ k ih =>
    obtain ⟨old⟩ := ih
    let R := gridSkeleton m ι k
    let S := gridSkeleton m ι (k + 1)
    let T := {b : GridBox m ι // boxDimension b = k}
    have hold : R ⊆ S := by
      intro z hz
      rcases hz with hz | hz
      · exact Or.inl hz
      · obtain ⟨⟨b, hb⟩, hzb⟩ := mem_iUnion.mp hz
        exact box_mem_gridSkeleton (hb.trans (Nat.lt_succ_self _)) hzb
    have hOldSide (b : T) {x : ι → I} (hx : x ∈ boxRegion b.val) (hb : x ∈ boxBoundary b.val) :
        x ∈ R := by
      change x ∈ gridSkeleton m ι k
      rw [← b.property]
      exact boxBoundary_mem_gridSkeleton hx hb
    have hxcover (x : ι → I) (hx : x ∈ S) : x ∈ R ∨ ∃ b : T, x ∈ boxRegion b.val := by
      rcases hx with hx | hx
      · exact Or.inl (Or.inl hx)
      · obtain ⟨⟨b, hb⟩, hxb⟩ := mem_iUnion.mp hx
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hlt | he
        · exact Or.inl (box_mem_gridSkeleton hlt hxb)
        · exact Or.inr ⟨⟨b, he⟩, hxb⟩
    have hex (b : T) := extendSlab_onBox p hU hV hUV F a ha haS b.val (hcover b.val)
      k b.property old
    choose cell cellSection cellBottom hAgree cellSupp cellTop using hex
    let cover : Unit ⊕ T → Set (ι → I) := Sum.elim (fun _ ↦ R) (fun b ↦ boxRegion b.val)
    let maps : ∀ j, C(cover j × I, PathDatum X Y)
      | .inl _ => old.lift
      | .inr b => cell b
    have hcl (j : Unit ⊕ T) : IsClosed (cover j) := by
      cases j with
      | inl => exact gridSkeleton_isClosed m ι k
      | inr b => exact boxRegion_isClosed b.val
    have hcov (x : ι → I) (hx : x ∈ S) : ∃ i, x ∈ cover i := by
      exact (hxcover x hx).elim (fun h ↦ ⟨Sum.inl (), h⟩)
        (fun ⟨b, h⟩ ↦ ⟨Sum.inr b, h⟩)
    have hcompat (i j : Unit ⊕ T) (x : ι → I) (hi : x ∈ cover i) (hj : x ∈ cover j) (t : I) :
        maps i (⟨x, hi⟩, t) = maps j (⟨x, hj⟩, t) := by
      cases i with
      | inl i =>
        cases j with
        | inl j => rfl
        | inr b => exact (hAgree b ⟨x, hj⟩ hi t).symm
      | inr b =>
        cases j with
        | inl j => exact hAgree b ⟨x, hi⟩ hj t
        | inr c =>
          by_cases he : b = c
          · subst c
            rfl
          · have hr : x ∈ R := hOldSide b hi (box_sameDimension_overlap
                (fun e ↦ he (Subtype.ext e)) (b.property.trans c.property.symm) hi hj)
            exact (hAgree b ⟨x, hi⟩ hr t).trans (hAgree c ⟨x, hj⟩ hr t).symm
    obtain ⟨L, hL⟩ := pasteSpatialFamily S cover hcl hcov maps hcompat
    have hLold (x : S) (hx : x.val ∈ R) (t : I) :
        L (x, t) = old.lift (⟨x.val, hx⟩, t) :=
      hL (Sum.inl ()) x.val x.property hx t
    have hLcell (b : T) (x : S) (hx : x.val ∈ boxRegion b.val) (t : I) :
        L (x, t) = cell b (⟨x.val, hx⟩, t) :=
      hL (Sum.inr b) x.val x.property hx t
    refine ⟨⟨L, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rintro ⟨x, t⟩
      rcases hxcover x.val x.property with hx | ⟨b, hx⟩
      · rw [show L (x, t) = _ from hLold x hx t]
        exact old.section_property (⟨x.val, hx⟩, t)
      · rw [hLcell b x hx t]
        exact cellSection b (⟨x.val, hx⟩, t)
    · intro x
      rcases hxcover x.val x.property with hx | ⟨b, hx⟩
      · rw [hLold x hx 0]
        exact old.bottom ⟨x.val, hx⟩
      · rw [hLcell b x hx 0]
        exact cellBottom b ⟨x.val, hx⟩
    · intro x hx t
      rw [hLold x (Or.inl hx) t]
      exact old.fixed ⟨x.val, Or.inl hx⟩ hx t
    · intro c x hc t
      by_cases hx : x.val ∈ R
      · rw [hLold x hx t]
        exact old.supported c ⟨x.val, hx⟩ hc t
      · obtain ⟨b, hb⟩ := (hxcover _ x.property).resolve_left hx
        have hsub := box_subset_of_overlaps_interior hb hc (fun h ↦ hx (hOldSide b hb h))
        rw [hLcell b x hb t]
        exact fun s ↦ slabPatch_mono hsub (cellSupp b (⟨x.val, hb⟩, t) s)
    · intro c x hc
      by_cases hx : x.val ∈ R
      · rw [hLold x hx 1]
        exact old.top_supported c ⟨x.val, hx⟩ hc
      · obtain ⟨b, hb⟩ := (hxcover _ x.property).resolve_left hx
        have hsub := box_subset_of_overlaps_interior hb hc (fun h ↦ hx (hOldSide b hb h))
        rw [hLcell b x hb 1]
        exact fun s ↦ slabTopPatch_mono hsub (cellTop b ⟨x.val, hb⟩ s)

end Slab

section SlabLifting

open Set

variable {ι : Type*} [Fintype ι] {m : ℕ}
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem extendSlab (p : C(X, Y)) {U V : Set Y}
    (hU : IsQuasifibration (restrictProjection p U))
    (hV : IsQuasifibration (restrictProjection p V))
    (hUV : IsQuasifibration (restrictProjection p (U ∩ V)))
    (F : C((ι → I) × I, Y)) (a : C((ι → I), PathDatum X Y))
    (ha : IsSection p (fun x ↦ F (x, 0)) a)
    (haS : ∀ b : GridBox m ι, ∀ x ∈ boxRegion b, PathSupported (slabPatch F U V b) (a x))
    (hSide : ∀ x ∈ Cube.boundary ι, ∀ t s, (a x).2 s = F (x, t))
    (hcover : ∀ b : GridBox m ι, slabFits F U b ∨ slabFits F V b) :
    ∃ L : C((ι → I) × I, PathDatum X Y), IsSection p F L ∧
      (∀ x, L (x, 0) = a x) ∧
      (∀ x ∈ Cube.boundary ι, ∀ t, L (x, t) = a x) ∧
      ∀ (b : GridBox m ι) x, x ∈ boxRegion b → PathSupported (slabTopPatch F U V b) (L (x, 1)) := by
  classical
  let : Fintype (GridBox m ι) := Fintype.ofFinite _
  let k := (Finset.univ.sup (boxDimension (m := m) (ι := ι))) + 1
  let S := gridSkeleton m ι k
  have hS (x : ι → I) : x ∈ S := by
    obtain ⟨b, hb⟩ := boxRegion_covers (m := m) x
    exact box_mem_gridSkeleton (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ b))) hb
  obtain ⟨L⟩ := extendSlab_skeleton p hU hV hUV F a ha haS hSide hcover k
  let j : C(((ι → I) × I), S × I) :=
    (⟨fun x ↦ ⟨x, hS x⟩, continuous_id.subtype_mk _⟩ : C((ι → I), S)).comp
      ContinuousMap.fst |>.prodMk ContinuousMap.snd
  exact ⟨L.lift.comp j, fun z ↦ L.section_property (j z), fun x ↦ L.bottom ⟨x, hS x⟩,
    fun x hx t ↦ L.fixed ⟨x, hS x⟩ hx t, fun b x hx ↦ L.top_supported b ⟨x, hS x⟩ hx⟩

private theorem gridNode_first (m : ℕ) : gridNode m 0 = 0 := by
  apply Subtype.ext
  simp [gridNode]

private theorem gridNode_last (m : ℕ) : gridNode m (Fin.last (m + 1)) = 1 := by
  apply Subtype.ext
  change ((m + 1 : ℕ) : ℝ) / (m + 1) = (1 : ℝ)
  rw [Nat.cast_add, Nat.cast_one, div_self (by positivity)]

private def slabTime (m : ℕ) (k : Fin (m + 1)) : C(I, I) :=
  let b := GridSegment.edge m k
  let h : b.interiorCoordinate := Nat.lt_succ_self _
  (⟨Subtype.val, continuous_subtype_val⟩ : C(b.region, I)).comp (gridSegmentChart b h : C(I, b.region))

private theorem slabTime_zero (m : ℕ) (k : Fin (m + 1)) : slabTime m k 0 = gridNode m k.castSucc :=
  gridSegmentChart_zero _ (Nat.lt_succ_self _)

private theorem slabTime_one (m : ℕ) (k : Fin (m + 1)) : slabTime m k 1 = gridNode m k.succ :=
  gridSegmentChart_one _ (Nat.lt_succ_self _)

private theorem slabTime_mem (m : ℕ) (k : Fin (m + 1)) (t : I) :
    slabTime m k t ∈ (GridSegment.edge m k).region := (gridSegmentChart _ (Nat.lt_succ_self _) t).property

end SlabLifting

section FinishPath

open Set

variable {T A X Y : Type*} [TopologicalSpace T] [TopologicalSpace A]
  [TopologicalSpace X] [TopologicalSpace Y]

private def remainingPath (F : C(A × I, Y)) (q : C(T, A × I)) : C(T, C(I, Y)) :=
  (F.comp ⟨fun z : T × I ↦ ((q z.1).1, Icc.convexComb (q z.1).2 1 z.2),
    (continuous_fst.comp (q.continuous.comp continuous_fst)).prodMk
      (Icc.continuous_convexComb_prod.comp
        ((continuous_snd.comp (q.continuous.comp continuous_fst)).prodMk
          (continuous_const.prodMk continuous_snd)))⟩).curry

private theorem remainingPath_zero (F : C(A × I, Y)) (q : C(T, A × I)) (x : T) :
    remainingPath F q x 0 = F (q x) := by
  change F ((q x).1, Icc.convexComb (q x).2 1 0) = _
  rw [Icc.convexComb_zero]

private theorem remainingPath_one (F : C(A × I, Y)) (q : C(T, A × I)) (x : T) :
    remainingPath F q x 1 = F ((q x).1, 1) := by
  change F ((q x).1, Icc.convexComb (q x).2 1 1) = _
  rw [Icc.convexComb_one]

private def finishPathSection (p : C(X, Y)) (y : Y) (F : C(A × I, Y))
    (hF : ∀ z, F (z, 1) = y) (q : C(T, A × I)) (a : C(T, PathDatum X Y))
    (ha : IsSection p (F.comp q) a) : C(T, HomotopyFiber p y) := by
  let eta := remainingPath F q
  let gamma := ContinuousMap.snd.comp a
  let gamma' := concatenatePathFamilies gamma eta (ContinuousMap.const _ 1)
    (fun x ↦ (ha x).2.trans (remainingPath_zero F q x).symm)
    (fun _ bad _ ↦ (one_ne_zero bad).elim)
  exact pathFiberFamily (ContinuousMap.fst.comp a) gamma'
    (fun x ↦ (pathConcatenationValue_zero _ _ _).trans (ha x).1)
    (fun x ↦ (pathConcatenationValue_one _ _ _ (fun bad ↦ (one_ne_zero bad).elim)).trans
      ((remainingPath_one F q x).trans (hF (q x).1)))

private theorem finishPathSection_eq {T' : Type*} [TopologicalSpace T']
    (p : C(X, Y)) (y : Y) (F : C(A × I, Y)) (hF : ∀ z, F (z, 1) = y)
    (q : C(T, A × I)) (a : C(T, PathDatum X Y)) (ha : IsSection p (F.comp q) a)
    (q' : C(T', A × I)) (a' : C(T', PathDatum X Y)) (ha' : IsSection p (F.comp q') a')
    (x : T) (x' : T') (hq : q x = q' x') (he : a x = a' x') :
    finishPathSection p y F hF q a ha x = finishPathSection p y F hF q' a' ha' x' := by
  apply Subtype.ext
  refine Prod.ext (show (a x).1 = (a' x').1 from congrArg Prod.fst he)
    (ContinuousMap.ext fun s ↦ ?_)
  change pathConcatenationValue (a x).2 (remainingPath F q x) 1 s =
    pathConcatenationValue (a' x').2 (remainingPath F q' x') 1 s
  have hp : remainingPath F q x = remainingPath F q' x' := by
    ext t
    change F ((q x).1, Icc.convexComb (q x).2 1 t) =
      F ((q' x').1, Icc.convexComb (q' x').2 1 t)
    rw [hq]
  rw [hp, he]

private theorem finishPathSection_eq_const
    (p : C(X, Y)) (y : Y) (F : C(A × I, Y)) (hF : ∀ z, F (z, 1) = y)
    (q : C(T, A × I)) (a : C(T, PathDatum X Y)) (ha : IsSection p (F.comp q) a)
    (x : T) (h₁ : ∀ s, (a x).2 s = y) (h₂ : ∀ t, F ((q x).1, t) = y) (s : I) :
    (finishPathSection p y F hF q a ha x).val.2 s = y := by
  change pathConcatenationValue (a x).2 (remainingPath F q x) 1 s = _
  simp only [pathConcatenationValue]
  split_ifs
  · exact h₁ _
  · exact h₂ _

private theorem finishPathSection_supported_end
    (p : C(X, Y)) (y : Y) (F : C(A × I, Y)) (hF : ∀ z, F (z, 1) = y)
    (q : C(T, A × I)) (a : C(T, PathDatum X Y)) (ha : IsSection p (F.comp q) a)
    (x : T) (hq : (q x).2 = 1) {U : Set Y} (hy : y ∈ U)
    (h₁ : PathSupported U (a x)) :
    PathSupported U (finishPathSection p y F hF q a ha x).val := by
  intro s
  change pathConcatenationValue (a x).2 (remainingPath F q x) 1 s ∈ U
  simp only [pathConcatenationValue]
  split_ifs
  · exact h₁ _
  · change F ((q x).1, Icc.convexComb (q x).2 1 _) ∈ U
    rw [hq, Icc.convexComb_eq, hF]
    exact hy

private def fiberStartSection (p : C(X, Y)) (y : Y) (b : C(T, HomotopyFiber p y)) :
    C(T, PathDatum X Y) :=
  (fiberProjection p y |>.comp b).prodMk
    ((p.comp ((fiberProjection p y).comp b)).comp ContinuousMap.fst : C(T × I, Y)).curry

private def fixedTime (t : I) : C(A, A × I) :=
  (ContinuousMap.id _).prodMk (ContinuousMap.const _ t)

private theorem fiberStartSection_homotopic (p : C(X, Y)) (y : Y) (b : C(T, HomotopyFiber p y))
    (S : Set T) (hS : ∀ z ∈ S, ∀ t, (b z).val.2 t = y) :
    let F := ((pathFiberPath p y).comp b).uncurry
    let a := fiberStartSection p y b
    let ha : IsSection p (F.comp (fixedTime 0)) a := fun z ↦ ⟨rfl, (b z).property.1.symm⟩
    b.HomotopicRel (finishPathSection p y F (fun z ↦ (b z).property.2)
      (fixedTime 0) a ha) S := by
  dsimp only
  let R (s : I) := clampInterval (2 * (s : ℝ) - 1)
  have hR : Continuous R := continuous_projIcc.comp (by fun_prop)
  have hR₀ : R 0 = 0 := by
    change clampInterval (2 * (0 : ℝ) - 1) = 0
    apply Subtype.ext
    simp [clampInterval, Set.projIcc]
  have hR₁ : R 1 = 1 := by
    have h : 2 * (1 : ℝ) - 1 = 1 := by norm_num
    change clampInterval (2 * (1 : ℝ) - 1) = 1
    rw [h, clampInterval_one]
  let K : C(I × T, C(I, Y)) := (⟨fun z : (I × T) × I ↦
      (b z.1.2).val.2 (Icc.convexComb z.2 (R z.2) z.1.1), by
    exact continuous_eval.comp
      ((((pathFiberPath p y).comp b).continuous.comp (continuous_snd.comp continuous_fst)).prodMk
        (Icc.continuous_convexComb_prod.comp
          (continuous_snd.prodMk ((hR.comp continuous_snd).prodMk
            (continuous_fst.comp continuous_fst)))))⟩ : C((I × T) × I, Y)).curry
  let H := pathFiberFamily (((fiberProjection p y).comp b).comp ContinuousMap.snd) K
    (fun z ↦ by
      change (b z.2).val.2 (Icc.convexComb 0 (R 0) z.1) = _
      rw [hR₀, Icc.convexComb_eq]
      exact (b z.2).property.1)
    (fun z ↦ by
      change (b z.2).val.2 (Icc.convexComb 1 (R 1) z.1) = y
      rw [hR₁, Icc.convexComb_eq]
      exact (b z.2).property.2)
  refine ⟨{ toContinuousMap := H
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro x
    apply Subtype.ext
    refine Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_)
    change (b x).val.2 (Icc.convexComb t (R t) 0) = (b x).val.2 t
    rw [Icc.convexComb_zero]
  · intro x
    apply Subtype.ext
    refine Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_)
    change (b x).val.2 (Icc.convexComb t (R t) 1) = _
    rw [Icc.convexComb_one]
    change (b x).val.2 (R t) =
      pathConcatenationValue (ContinuousMap.const I (p (b x).val.1))
        (remainingPath ((pathFiberPath p y).comp b).uncurry (fixedTime 0) x) 1 t
    simp only [pathConcatenationValue]
    split_ifs with h
    · have hr : R t = 0 := by
        have h' : 2 * (t : ℝ) - 1 ≤ 0 := by
          change (1 + (1 : ℝ)) * (t : ℝ) ≤ 1 at h
          linarith
        exact projIcc_of_le_left zero_le_one h'
      rw [hr]
      exact (b x).property.1
    · change (b x).val.2 (R t) =
        (b x).val.2 (Icc.convexComb 0 1 (clampInterval (((1 + (1 : ℝ)) * t - 1) / 1)))
      rw [Icc.convexComb_zero_one, div_one]
      have he : (1 + (1 : ℝ)) * t - 1 = 2 * t - 1 := by ring
      rw [he]
  · intro t x hx
    apply Subtype.ext
    refine Prod.ext rfl (ContinuousMap.ext fun s ↦ ?_)
    exact (hS x hx _).trans (hS x hx s).symm

end FinishPath

section Sweep

open Set

variable {ι : Type*} [Fintype ι]
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- Move a disk of paths into paths supported in a neighborhood of their
common terminal point, preserving the constant paths on its boundary. -/
private theorem compressPaths (p : C(X, Y)) {U V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hqU : IsQuasifibration (restrictProjection p U))
    (hqV : IsQuasifibration (restrictProjection p V))
    (hqUV : IsQuasifibration (restrictProjection p (U ∩ V)))
    (y : Y) (b : C((ι → I), HomotopyFiber p y))
    (hS : ∀ x ∈ Cube.boundary ι, ∀ t, (b x).val.2 t = y) :
    ∃ b' : C((ι → I), HomotopyFiber p y), b.HomotopicRel b' (Cube.boundary ι) ∧
      (y ∈ U → ∀ x, PathSupported U (b' x).val) ∧ (y ∈ V → ∀ x, PathSupported V (b' x).val) := by
  let Q := ι → I
  let F : C(Q × I, Y) := ((pathFiberPath p y).comp b).uncurry
  have hF (x : Q) : F (x, 1) = y := (b x).property.2
  let init := fiberStartSection p y b
  have hinit (x : Q) (s : I) : (init x).2 s = F (x, 0) := (b x).property.1.symm
  obtain ⟨m, hm⟩ := exists_fine_grid F hU hV hUV
  let patch (t : I) (c : GridBox m ι) : Set Y :=
    coverPatch U V (∀ x ∈ boxRegion c, F (x, t) ∈ U) (∀ x ∈ boxRegion c, F (x, t) ∈ V)
  let State (t : I) : Prop :=
    ∃ (a : C(Q, PathDatum X Y)) (ha : IsSection p (F.comp (fixedTime t)) a),
      (∀ (c : GridBox m ι) x, x ∈ boxRegion c → PathSupported (patch t c) (a x)) ∧
      (∀ x ∈ Cube.boundary ι, a x = init x) ∧
      b.HomotopicRel (finishPathSection p y F hF (fixedTime t) a ha) (Cube.boundary ι)
  have hStates (k : Fin (m + 2)) : State (gridNode m k) := by
    induction k using Fin.induction with
    | zero =>
      rw [gridNode_first]
      refine ⟨init, fun x ↦ ⟨rfl, hinit x 0⟩, ?_, fun _ _ ↦ rfl, ?_⟩
      · intro c x hx s
        have he := hinit x s
        exact ⟨fun hu ↦ he ▸ hu x hx, fun hv ↦ he ▸ hv x hx⟩
      · exact fiberStartSection_homotopic p y b (Cube.boundary ι) hS
    | succ k ih =>
      obtain ⟨a, ha, haS, hafixed, haH⟩ := ih
      let time := slabTime m k
      let track : C(Q × I, Q × I) := ContinuousMap.fst.prodMk (time.comp ContinuousMap.snd)
      let F' := F.comp track
      have h₀ (x : Q) : F' (x, 0) = F (x, gridNode m k.castSucc) :=
        congrArg (fun t ↦ F (x, t)) (slabTime_zero m k)
      have h₁ (x : Q) : F' (x, 1) = F (x, gridNode m k.succ) :=
        congrArg (fun t ↦ F (x, t)) (slabTime_one m k)
      have hA : IsSection p (fun x ↦ F' (x, 0)) a :=
        fun x ↦ ⟨(ha x).1, (ha x).2.trans (h₀ x).symm⟩
      have hAS (c : GridBox m ι) (x : Q) (hx : x ∈ boxRegion c) :
          PathSupported (slabPatch F' U V c) (a x) := by
        intro s
        exact ⟨fun hu ↦ (haS c x hx s).1 (fun z hz ↦ h₀ z ▸ hu z hz 0),
          fun hv ↦ (haS c x hx s).2 (fun z hz ↦ h₀ z ▸ hv z hz 0)⟩
      have hside (x : Q) (hx : x ∈ Cube.boundary ι) (t s : I) : (a x).2 s = F' (x, t) := by
        rw [hafixed x hx, hinit]
        exact (hS x hx 0).trans (hS x hx (time t)).symm
      have hcover (c : GridBox m ι) : slabFits F' U c ∨ slabFits F' V c :=
        (hm c k).imp (fun h x hx t ↦ h ⟨hx, slabTime_mem m k t⟩)
          (fun h x hx t ↦ h ⟨hx, slabTime_mem m k t⟩)
      obtain ⟨L, hL, hL₀, hLs, hLt⟩ := extendSlab p hqU hqV hqUV F' a hA hAS hside hcover
      let a' := L.comp (fixedTime 1)
      have ha' : IsSection p (F.comp (fixedTime (gridNode m k.succ))) a' :=
        fun x ↦ ⟨(hL (x, 1)).1, (hL (x, 1)).2.trans (h₁ x)⟩
      have htop (c : GridBox m ι) (x : Q) (hx : x ∈ boxRegion c) :
          PathSupported (patch (gridNode m k.succ) c) (a' x) := by
        intro s
        exact ⟨fun hu ↦ (hLt c x hx s).1 (fun z hz ↦ (h₁ z).symm ▸ hu z hz),
          fun hv ↦ (hLt c x hx s).2 (fun z hz ↦ (h₁ z).symm ▸ hv z hz)⟩
      have hafixed' (x : Q) (hx : x ∈ Cube.boundary ι) : a' x = init x :=
        (hLs x hx 1).trans (hafixed x hx)
      let aH := L.comp (productSwap : C(I × Q, Q × I))
      let qH := track.comp (productSwap : C(I × Q, Q × I))
      have hAH : IsSection p (F.comp qH) aH := fun z ↦ hL (z.2, z.1)
      let K := finishPathSection p y F hF qH aH hAH
      have hK :
          (finishPathSection p y F hF (fixedTime (gridNode m k.castSucc)) a ha).HomotopicRel
            (finishPathSection p y F hF (fixedTime (gridNode m k.succ)) a' ha') (Cube.boundary ι) := by
        refine ⟨{ toContinuousMap := K
                  map_zero_left := ?_
                  map_one_left := ?_
                  prop' := ?_ }⟩
        · intro x
          apply finishPathSection_eq
          · exact Prod.ext rfl (slabTime_zero m k)
          · exact hL₀ x
        · intro x
          apply finishPathSection_eq
          · exact Prod.ext rfl (slabTime_one m k)
          · rfl
        · intro t x hx
          apply Subtype.ext
          refine Prod.ext (show (L (x, t)).1 = (a x).1 from congrArg Prod.fst (hLs x hx t))
            (ContinuousMap.ext fun s ↦ ?_)
          have hc : ∀ v, (a x).2 v = y :=
            fun v ↦ (congrArg (fun a : PathDatum X Y ↦ a.2 v) (hafixed x hx)).trans
              ((hinit x v).trans (hS x hx 0))
          exact (finishPathSection_eq_const p y F hF qH aH hAH (t, x)
            (fun v ↦ (congrArg (fun a : PathDatum X Y ↦ a.2 v) (hLs x hx t)).trans (hc v))
            (hS x hx) s).trans
              (finishPathSection_eq_const p y F hF (fixedTime _) a ha x hc (hS x hx) s).symm
      exact ⟨a', ha', htop, hafixed', haH.trans hK⟩
  have hLast := hStates (Fin.last (m + 1))
  rw [gridNode_last] at hLast
  obtain ⟨a, ha, haS, _, haH⟩ := hLast
  refine ⟨finishPathSection p y F hF (fixedTime 1) a ha, haH, ?_, ?_⟩
  · intro hy x
    obtain ⟨c, hc⟩ := boxRegion_covers (m := m) x
    exact finishPathSection_supported_end p y F hF (fixedTime 1) a ha x rfl hy
      (fun s ↦ (haS c x hc s).1 (fun z _ ↦ hF z ▸ hy))
  · intro hy x
    obtain ⟨c, hc⟩ := boxRegion_covers (m := m) x
    exact finishPathSection_supported_end p y F hF (fixedTime 1) a ha x rfl hy
      (fun s ↦ (haS c x hc s).2 (fun z _ ↦ hF z ▸ hy))

end Sweep

section Excision

open Set P202.Cellular P202.Topology.DiskCylinder

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

set_option backward.isDefEq.respectTransparency false in
private theorem liftSupportedDisk (p : C(X, Y)) (U : Set Y)
    (hq : IsQuasifibration (restrictProjection p U)) (y : Y) (hy : y ∈ U)
    (n : ℕ) (a : C(Sphere n, StrictFiber p y)) (b : C(Disk n, HomotopyFiber p y))
    (hab : ∀ z, strictFiberInclusion p y (a z) = b (boundaryInclusion n z))
    (hS : ∀ x, PathSupported U (b x).val) :
    ∃ c : C(Disk n, StrictFiber p y), (∀ z, c (boundaryInclusion n z) = a z) ∧
      b.HomotopicRel ((strictFiberInclusion p y).comp c) (range (boundaryInclusion n)) := by
  let q := restrictProjection p U
  let w : U := ⟨y, hy⟩
  let j := strictFiberInclusion p y
  let j' := strictFiberInclusion q w
  let e := strictFiberRestrictHomeomorph p U w
  let datum := ((fiberProjection p y).comp b).prodMk ((pathFiberPath p y).comp b)
  let d := restrictDatum p U datum (fun z ↦ (b z).property.1) hS
  let b' := pathFiberFamily (f := q) (y := w) (ContinuousMap.fst.comp d)
    (ContinuousMap.snd.comp d)
    (fun z ↦ Subtype.ext (b z).property.1) (fun z ↦ Subtype.ext (b z).property.2)
  let a' := (e.symm : C(StrictFiber p y, StrictFiber q w)).comp a
  have hab' (z : Sphere n) : j' (a' z) = b' (boundaryInclusion n z) := by
    apply Subtype.ext
    refine Prod.ext (Subtype.ext ?_) (ContinuousMap.ext fun s ↦ Subtype.ext ?_)
    · exact congrArg (fun f : HomotopyFiber p y ↦ f.val.1) (hab z)
    · exact congrArg (fun f : HomotopyFiber p y ↦ f.val.2 s) (hab z)
  obtain ⟨c, hc, H⟩ := hasRelativeDiskLifting_of_weakEquivalence j' (hq w) n a' b' hab'
  let upX : C(p ⁻¹' U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let upY : C(U, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let k := fiberMap (f := q) (g := p) upX upY rfl w
  have hb' : k.comp b' = b := rfl
  have hj' : k.comp j' = j.comp (e : C(StrictFiber q w, StrictFiber p y)) := rfl
  refine ⟨(e : C(StrictFiber q w, StrictFiber p y)).comp c, ?_, ?_⟩
  · intro z
    change e (c (boundaryInclusion n z)) = a z
    rw [hc]
    exact e.apply_symm_apply (a z)
  · have HH := H.comp_continuousMap k
    have he : k.comp (j'.comp c) = j.comp ((e : C(StrictFiber q w, StrictFiber p y)).comp c) := by
      rw [← ContinuousMap.comp_assoc, hj', ContinuousMap.comp_assoc]
    rwa [hb', he] at HH

set_option backward.isDefEq.respectTransparency false in
/-- An open cover by two quasifibration restrictions whose intersection is
also a quasifibration detects the quasifibration condition on the full map. -/
theorem isQuasifibration_of_openCover {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (U V : Set B) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hqU : IsQuasifibration (restrictProjection p U))
    (hqV : IsQuasifibration (restrictProjection p V))
    (hqUV : IsQuasifibration (restrictProjection p (U ∩ V))) :
    IsQuasifibration p := by
  intro y
  apply isWeakEquivalence_of_relativeDiskLifting
  intro n a b hab
  let e := cube n
  let b₀ := b.comp (e.symm : C((Fin n → I), Disk n))
  have hSphere (w : Sphere n) : e (boundaryInclusion n w) ∈ Cube.boundary (Fin n) := cube_boundary n _ |>.mpr (by
    change ‖w.val‖ = 1
    simpa only [Metric.mem_sphere, dist_zero_right] using w.property)
  have hSide (x : Fin n → I) (hx : x ∈ Cube.boundary (Fin n)) (t : I) :
      (b₀ x).val.2 t = y := by
    have hm : ‖(e.symm x).val‖ = 1 := (cube_boundary n (e.symm x)).mp (by
      change e (e.symm x) ∈ Cube.boundary (Fin n)
      rwa [e.apply_symm_apply])
    let w : Sphere n := ⟨(e.symm x).val, by rwa [Metric.mem_sphere, dist_zero_right]⟩
    change (b (boundaryInclusion n w)).val.2 t = y
    rw [← hab]
    rfl
  obtain ⟨b₁, H, h₁U, h₁V⟩ := compressPaths p hU hV hUV hqU hqV hqUV y b₀ hSide
  let d := b₁.comp (e : C(Disk n, (Fin n → I)))
  have hd (w : Sphere n) : strictFiberInclusion p y (a w) = d (boundaryInclusion n w) := by
    have hb := H.fst_eq_snd (hSphere w)
    change b (e.symm (e (boundaryInclusion n w))) = d (boundaryInclusion n w) at hb
    rw [e.symm_apply_apply] at hb
    exact (hab w).trans hb
  have hpre : b.HomotopicRel d (range (boundaryInclusion n)) := by
    obtain ⟨H⟩ := H
    refine ⟨{ toFun := fun z ↦ H (z.1, e z.2)
              continuous_toFun := H.continuous.comp
                (continuous_fst.prodMk (e.continuous.comp continuous_snd))
              map_zero_left := ?_
              map_one_left := fun z ↦ H.apply_one (e z)
              prop' := ?_ }⟩
    · intro z
      rw [H.apply_zero]
      change b (e.symm (e z)) = b z
      rw [e.symm_apply_apply]
    · rintro t _ ⟨w, rfl⟩
      change H (t, e (boundaryInclusion n w)) = b (boundaryInclusion n w)
      rw [H.eq_fst t (hSphere w)]
      change b (e.symm (e (boundaryInclusion n w))) = _
      rw [e.symm_apply_apply]
  have hy : y ∈ U ∪ V := hUV ▸ mem_univ _
  obtain ⟨c, hc, H'⟩ : ∃ c : C(Disk n, StrictFiber p y),
      (∀ z, c (boundaryInclusion n z) = a z) ∧
        d.HomotopicRel ((strictFiberInclusion p y).comp c) (range (boundaryInclusion n)) :=
    hy.elim (fun hu ↦ liftSupportedDisk p U hqU y hu n a d hd (fun z ↦ h₁U hu (e z)))
      (fun hv ↦ liftSupportedDisk p V hqV y hv n a d hd (fun z ↦ h₁V hv (e z)))
  exact ⟨c, hc, hpre.trans H'⟩

end Excision

end KTheoryFoundations.Homotopy
