import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.CoherentDiagramRestriction
import Mathlib.Topology.Subpath
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial unitInterval

universe u v w

namespace KTheoryFoundations.CoherentDiagramRestriction

open KTheoryFoundations.Topology CoherentDiagramRestrictionSpec
open TopologyModelSpec (whiteheadCompatibility)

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

section PathFamilyLifting

open P202.Cellular
open P202.Topology (diskCylinderExtension)
open P202.Topology.DiskCylinder

variable {Y : Type*} [TopologicalSpace Y]

private theorem diskWall_cases {n : ℕ} (P : diskWall n → Prop)
    (hS : ∀ s t, P (diskSide s t)) (hB : ∀ z, P (diskBottom z))
    (hT : ∀ z, P (diskTop z)) (z : diskWall n) : P z := by
  rcases z with ⟨⟨z, t⟩, hz⟩
  rcases hz with (hs | ht) | ht
  · let s : Sphere n := ⟨z.val, by
      rw [Metric.mem_sphere, dist_zero_right]
      exact hs⟩
    exact hS s t
  · change t = 0 at ht
    subst t
    exact hB z
  · change t = 1 at ht
    subst t
    exact hT z

set_option backward.isDefEq.respectTransparency false in
/-- A path family whose target is fixed can lift a homotopy of the source
endpoints, with the entire family fixed on the boundary of the parameter disk. -/
private theorem extendPathFamily (n : ℕ) (p : C(Disk n, C(I, Y)))
    (s : C(I × Disk n, Y)) (y : Y)
    (hs₀ : ∀ z, s (0, z) = p z 0) (hp₁ : ∀ z, p z 1 = y)
    (hstat : ∀ (w : Sphere n) t, s (t, boundaryInclusion n w) = p (boundaryInclusion n w) 0) :
    ∃ G : C(I × Disk n, C(I, Y)),
      (∀ z, G (0, z) = p z) ∧ (∀ t z, G (t, z) 0 = s (t, z)) ∧
        (∀ t z, G (t, z) 1 = y) ∧
        ∀ (w : Sphere n) t, G (t, boundaryInclusion n w) = p (boundaryInclusion n w) := by
  let e := parametrization n
  let L : C(Disk n, C(I, Y)) :=
    (s.comp ⟨fun z : Disk n × I ↦ (z.2, z.1), continuous_snd.prodMk continuous_fst⟩).curry
  let U := ContinuousMap.const (Disk n) (ContinuousMap.const I y)
  let S : C(Sphere n × I, C(I, Y)) :=
    ⟨fun z ↦ ContinuousMap.const I (p (boundaryInclusion n z.1) z.2), by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact p.uncurry.continuous.comp
        (((continuous_subtype_val.subtype_mk _).comp
          (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst))⟩
  obtain ⟨W, hW₀, hW₁, hWs⟩ := exists_diskWallMap L U S
    (fun w ↦ ContinuousMap.ext fun t ↦ (hstat w t).symm)
    (fun w ↦ ContinuousMap.ext fun _ ↦ hp₁ (boundaryInclusion n w))
  let wall := sphereToDiskWall n
  let Q : C(Sphere (n + 1) × I, Y) := (W.comp wall).uncurry
  let P : C(Disk (n + 1), Y) := p.uncurry.comp (e : C(Disk (n + 1), Disk n × I))
  have hW (z : diskWall n) : W z 0 = p z.val.1 z.val.2 := by
    apply diskWall_cases (fun z ↦ W z 0 = p z.val.1 z.val.2) _ _ _ z
    · intro w t
      rw [hWs]
      rfl
    · intro z
      rw [hW₀]
      exact hs₀ z
    · intro z
      rw [hW₁]
      exact (hp₁ z).symm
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
    change D (e.symm (z, 1), t) = y
    rw [show D (e.symm (z, 1), t) = W (diskTop z) t from hG (diskTop z) t, hW₁]
    rfl
  · intro w t
    ext r
    change D (e.symm (boundaryInclusion n w, r), t) = p (boundaryInclusion n w) r
    rw [show D (e.symm (boundaryInclusion n w, r), t) = W (diskSide w r) t from
      hG (diskSide w r) t, hWs]
    rfl

end PathFamilyLifting

section RelativeDiskComponents

open P202.Cellular
open P202.Topology.DiskCylinder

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

section FiberLifting

open P202.Cellular
open P202.Topology.DiskCylinder

variable {X Y X' Y' : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
  {f : C(X, Y)} {g : C(X', Y')} (a : C(X, X')) (b : C(Y, Y'))
  (h : b.comp f = g.comp a) (y : Y)

private def fiberPathCoordinate {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (y : Y) : C(HomotopyFiber f y, C(I, Y)) :=
  ⟨fun z ↦ z.val.2, continuous_snd.comp continuous_subtype_val⟩

private def fiberFamily {T : Type*} [TopologicalSpace T] {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} {y : Y}
    (x : C(T, X)) (p : C(T, C(I, Y))) (h₀ : ∀ t, p t 0 = f (x t))
    (h₁ : ∀ t, p t 1 = y) : C(T, HomotopyFiber f y) :=
  ⟨fun t ↦ ⟨(x t, p t), h₀ t, h₁ t⟩, (x.continuous.prodMk p.continuous).subtype_mk _⟩

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compare fibers by lifting the first coordinate on a disk and the path
coordinate on the cylinder over that disk, both relative to the boundary. -/
theorem hasRelativeDiskLifting_fiberMap
    (ha : HasRelativeDiskLifting a) (hb : HasRelativeDiskLifting b) :
    HasRelativeDiskLifting (fiberMap a b h y) := by
  intro n u v huv
  let F := fiberMap a b h y
  let p := (fiberProjection f y).comp u
  let q := (fiberProjection g (b y)).comp v
  let vPath := (fiberPathCoordinate g (b y)).comp v
  have comm (x : X) : b (f x) = g (a x) := DFunLike.congr_fun h x
  have hboundary (z : Sphere n) : a (p z) = q (boundaryInclusion n z) :=
    congrArg (fun w : HomotopyFiber g (b y) ↦ w.val.1) (huv z)
  obtain ⟨c, hc, ⟨H⟩⟩ := ha n p q hboundary
  obtain ⟨G, hG₀, hGsrc, hGtgt, hGs⟩ := extendPathFamily n vPath (g.comp H.toContinuousMap) (b y)
    (fun z ↦ by
      change g (H (0, z)) = (v z).val.2 0
      rw [H.apply_zero]
      exact (v z).property.1.symm)
    (fun z ↦ (v z).property.2)
    (fun w t ↦ by
      change g (H (t, boundaryInclusion n w)) = (v (boundaryInclusion n w)).val.2 0
      rw [H.eq_fst _ ⟨w, rfl⟩]
      exact (v _).property.1.symm)
  let v₁Path : C(Disk n, C(I, Y')) :=
    G.comp ⟨fun z ↦ (1, z), continuous_const.prodMk continuous_id⟩
  have hv₁src (z : Disk n) : v₁Path z 0 = g (a (c z)) := by
    change G (1, z) 0 = _
    rw [hGsrc]
    exact congrArg g (H.apply_one z)
  let v₁ := fiberFamily (a.comp c) v₁Path hv₁src (hGtgt 1)
  let first := fiberFamily H.toContinuousMap G (fun z ↦ hGsrc z.1 z.2)
    (fun z ↦ hGtgt z.1 z.2)
  let pre : v.HomotopyRel v₁ (Set.range (boundaryInclusion n)) :=
    { toContinuousMap := first
      map_zero_left := fun z ↦ Subtype.ext (Prod.ext (H.apply_zero z) (hG₀ z))
      map_one_left := fun z ↦ Subtype.ext (Prod.ext (H.apply_one z) rfl)
      prop' := by
        rintro t _ ⟨w, rfl⟩
        exact Subtype.ext (Prod.ext (H.eq_fst _ ⟨w, rfl⟩) (hGs w t)) }
  let uPath := (fiberPathCoordinate f y).comp u
  obtain ⟨W, hW₀, hW₁, hWs⟩ := exists_diskWallMap (f.comp c)
    (ContinuousMap.const (Disk n) y) uPath.uncurry
    (fun w ↦ by
      change (u w).val.2 0 = f (c (boundaryInclusion n w))
      rw [hc]
      exact (u w).property.1)
    (fun w ↦ (u w).property.2)
  let e := parametrization n
  let B := v₁Path.uncurry.comp (e : C(Disk (n + 1), Disk n × I))
  have hW (z : diskWall n) : b (W z) = v₁Path z.val.1 z.val.2 := by
    apply diskWall_cases (fun z ↦ b (W z) = v₁Path z.val.1 z.val.2) _ _ _ z
    · intro w t
      rw [hWs]
      change b ((u w).val.2 t) = G (1, boundaryInclusion n w) t
      rw [hGs]
      exact congrArg (fun z : HomotopyFiber g (b y) ↦ z.val.2 t) (huv w)
    · intro z
      change b (W (diskBottom z)) = v₁Path z 0
      rw [hW₀, hv₁src]
      exact comm _
    · intro z
      change b (W (diskTop z)) = G (1, z) 1
      rw [hW₁, hGtgt]
      rfl
  obtain ⟨L, hL, ⟨V⟩⟩ := hb (n + 1) (W.comp (sphereToDiskWall n)) B
    (fun w ↦ hW (sphereToDiskWall n w))
  have hL' (z : diskWall n) : L (e.symm z.val) = W z := by
    change L (boundaryInclusion (n + 1) (diskWallToSphere n z)) = _
    rw [hL]
    change W (sphereToDiskWall n (diskWallToSphere n z)) = _
    rw [sphereToDiskWall_diskWallToSphere]
  let dPath : C(Disk n, C(I, Y)) :=
    (L.comp (e.symm : C(Disk n × I, Disk (n + 1)))).curry
  have hd₀ (z : Disk n) : dPath z 0 = f (c z) := (hL' (diskBottom z)).trans (hW₀ z)
  have hd₁ (z : Disk n) : dPath z 1 = y := (hL' (diskTop z)).trans (hW₁ z)
  let d := fiberFamily c dPath hd₀ hd₁
  have hd (w : Sphere n) : d (boundaryInclusion n w) = u w := by
    apply Subtype.ext
    refine Prod.ext (hc w) (ContinuousMap.ext fun t ↦ ?_)
    exact (hL' (diskSide w t)).trans (hWs w t)
  let R : C(I × Disk n, C(I, Y')) :=
    (V.toContinuousMap.comp ⟨fun z : (I × Disk n) × I ↦ (z.1.1, e.symm (z.1.2, z.2)),
      (continuous_fst.comp continuous_fst).prodMk (e.continuous_invFun.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩).curry
  have hB (z : Disk n × I) : B (e.symm z) = v₁Path z.1 z.2 := by
    change v₁Path.uncurry (e (e.symm z)) = _
    rw [e.apply_symm_apply]
    rfl
  have hR (z : diskWall n) (t : I) : V (t, e.symm z.val) = v₁Path z.val.1 z.val.2 := by
    have hm : e.symm z.val ∈ Set.range (boundaryInclusion (n + 1)) :=
      ⟨diskWallToSphere n z, rfl⟩
    exact (V.eq_fst t hm).trans (hB z.val)
  let second := fiberFamily ((a.comp c).comp ContinuousMap.snd) R
    (fun z ↦ (hR (diskBottom z.2) z.1).trans (hv₁src z.2))
    (fun z ↦ (hR (diskTop z.2) z.1).trans (hGtgt 1 z.2))
  let post : v₁.HomotopyRel (F.comp d) (Set.range (boundaryInclusion n)) :=
    { toContinuousMap := second
      map_zero_left := fun z ↦ Subtype.ext (Prod.ext rfl
        (ContinuousMap.ext fun t ↦ (V.apply_zero _).trans (hB (z, t))))
      map_one_left := fun z ↦ Subtype.ext (Prod.ext rfl
        (ContinuousMap.ext fun t ↦ V.apply_one (e.symm (z, t))))
      prop' := by
        rintro t _ ⟨w, rfl⟩
        exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s ↦ hR (diskSide w s) t)) }
  exact ⟨d, hd, ⟨pre.trans post⟩⟩

/-- A map of commuting arrows which is a weak equivalence on sources and
targets induces weak equivalences of their actual path homotopy fibers. -/
theorem isWeakEquivalence_fiberMap (ha : IsWeakEquivalence a) (hb : IsWeakEquivalence b) :
    IsWeakEquivalence (fiberMap a b h y) :=
  isWeakEquivalence_of_relativeDiskLifting _
    (hasRelativeDiskLifting_fiberMap a b h y
      (hasRelativeDiskLifting_of_weakEquivalence a ha)
      (hasRelativeDiskLifting_of_weakEquivalence b hb))

end FiberLifting

private theorem isWeakEquivalence_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (a : C(X, Y)) (b : C(Y, Z))
    (ha : IsWeakEquivalence a) (hb : IsWeakEquivalence b) : IsWeakEquivalence (b.comp a) :=
  (whiteheadCompatibility _).2 (P202.Topology.weakHomotopyEquivalence_comp a b
    ((whiteheadCompatibility _).1 ha) ((whiteheadCompatibility _).1 hb))

section BasepointTransport

open private homotopyEquivalence_isWeakEquivalence weakHomotopyEquivalence_of_precomp
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {y z : Y}

/-- Concatenate the path coordinate with a prescribed path of basepoints. -/
def transportFiber (q : Path y z) : C(HomotopyFiber f y, HomotopyFiber f z) :=
  fiberFamily (fiberProjection f y)
    ⟨fun p ↦ ((fiberPath p).trans q).toContinuousMap, by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact Path.trans_continuous_family (fun p ↦ fiberPath p)
        (continuous_eval.comp (((fiberPathCoordinate f y).continuous.comp continuous_fst).prodMk
          continuous_snd)) (fun _ ↦ q) (q.continuous.comp continuous_snd)⟩
    (fun p ↦ ((fiberPath p).trans q).source) (fun p ↦ ((fiberPath p).trans q).target)

set_option backward.isDefEq.respectTransparency false in
private theorem transportFiber_refl :
    (transportFiber (f := f) (Path.refl y)).Homotopic (ContinuousMap.id _) := by
  let R (t : I) : I := ⟨Path.Homotopy.transReflReparamAux t, Path.Homotopy.transReflReparamAux_mem_I t⟩
  have hR : Continuous R := Path.Homotopy.continuous_transReflReparamAux.subtype_mk _
  have hR₀ : R 0 = 0 := Subtype.ext Path.Homotopy.transReflReparamAux_zero
  have hR₁ : R 1 = 1 := Subtype.ext Path.Homotopy.transReflReparamAux_one
  let H : C(I × HomotopyFiber f y, C(I, Y)) :=
    (ContinuousMap.comp (⟨Function.uncurry fun (p : C(I, Y)) (t : I) ↦ p t, continuous_eval⟩ :
      C(C(I, Y) × I, Y))
      ⟨fun q : (I × HomotopyFiber f y) × I ↦
        (q.1.2.val.2, Set.Icc.convexComb (R q.2) q.2 q.1.1),
        ((fiberPathCoordinate f y).continuous.comp (continuous_snd.comp continuous_fst)).prodMk
          (Set.Icc.continuous_convexComb_prod.comp
            ((hR.comp continuous_snd).prodMk (continuous_snd.prodMk
              (continuous_fst.comp continuous_fst))))⟩).curry
  let Q := fiberFamily ((fiberProjection f y).comp ContinuousMap.snd) H
    (fun p ↦ by
      change p.2.val.2 (Set.Icc.convexComb (R 0) 0 p.1) = f p.2.val.1
      rw [hR₀, Set.Icc.convexComb_eq]
      exact p.2.property.1)
    (fun p ↦ by
      change p.2.val.2 (Set.Icc.convexComb (R 1) 1 p.1) = y
      rw [hR₁, Set.Icc.convexComb_eq]
      exact p.2.property.2)
  refine ⟨{ toContinuousMap := Q, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro p
    refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_))
    change p.val.2 (Set.Icc.convexComb (R t) t 0) = ((fiberPath p).trans (Path.refl y)) t
    rw [Set.Icc.convexComb_zero, Path.Homotopy.trans_refl_reparam]
    rfl
  · intro p
    refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_))
    exact congrArg p.val.2 (Set.Icc.convexComb_one _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem transportFiber_backtrack (q : Path y z) :
    ((transportFiber (f := f) q.symm).comp (transportFiber q)).Homotopic (ContinuousMap.id _) := by
  let d (t : I) : Path y (q t) := (q.subpath 0 t).cast q.source.symm rfl
  let H : C(I × HomotopyFiber f y, C(I, Y)) :=
    ⟨fun p ↦ (((fiberPath p.2).trans (d p.1)).trans (d p.1).symm).toContinuousMap, by
      apply ContinuousMap.continuous_of_continuous_uncurry
      refine Path.trans_continuous_family (fun p : I × HomotopyFiber f y ↦
        (fiberPath p.2).trans (d p.1)) ?_ (fun p ↦ (d p.1).symm) ?_
      · refine Path.trans_continuous_family (fun p : I × HomotopyFiber f y ↦ fiberPath p.2) ?_
          (fun p ↦ d p.1) ?_
        · exact continuous_eval.comp (((fiberPathCoordinate f y).continuous.comp
            (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
        · exact q.subpath_continuous_family.comp
            (continuous_const.prodMk ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      · exact q.subpath_continuous_family.comp (continuous_const.prodMk
          ((continuous_fst.comp continuous_fst).prodMk
            (unitInterval.continuous_symm.comp continuous_snd)))⟩
  let Q := fiberFamily ((fiberProjection f y).comp ContinuousMap.snd) H
    (fun p ↦ (((fiberPath p.2).trans (d p.1)).trans (d p.1).symm).source)
    (fun p ↦ (((fiberPath p.2).trans (d p.1)).trans (d p.1).symm).target)
  let r : C(HomotopyFiber f y, HomotopyFiber f y) := transportFiber (Path.refl y)
  have h₀ : d 0 = (Path.refl y).cast rfl q.source := by
    ext t
    simp [d, q.source]
  have h₁ : d 1 = q.cast rfl q.target := by
    ext t
    simp [d]
  have hs : (r.comp r).Homotopic ((transportFiber (f := f) q.symm).comp (transportFiber q)) := by
    refine ⟨{ toContinuousMap := Q, map_zero_left := ?_, map_one_left := ?_ }⟩
    · intro p
      refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_))
      change (((fiberPath p).trans (d 0)).trans (d 0).symm) t =
        (((fiberPath p).trans (Path.refl y)).trans (Path.refl y)) t
      simp only [h₀, Path.trans_apply, Path.cast_coe, Path.symm_apply, Function.comp_apply,
        Path.refl_apply]
    · intro p
      refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_))
      change (((fiberPath p).trans (d 1)).trans (d 1).symm) t =
        (((fiberPath p).trans q).trans q.symm) t
      simp only [h₁, Path.trans_apply, Path.cast_coe, Path.symm_apply, Function.comp_apply]
  exact hs.symm.trans (by
    have hr : r.Homotopic (ContinuousMap.id _) := transportFiber_refl
    simpa only [ContinuousMap.id_comp] using hr.comp hr)

/-- Basepoint transport is an actual homotopy equivalence of path fibers. -/
def transportFiberEquiv (q : Path y z) :
    ContinuousMap.HomotopyEquiv (HomotopyFiber f y) (HomotopyFiber f z) where
  toFun := transportFiber q
  invFun := transportFiber q.symm
  left_inv := transportFiber_backtrack q
  right_inv := by simpa only [Path.symm_symm] using transportFiber_backtrack (f := f) q.symm

/-- Changing the basepoint along a path preserves the fiber comparison
condition for any commuting square. -/
theorem isWeakEquivalence_fiberMap_iff_of_joined
    {X' Y' : Type*} [TopologicalSpace X'] [TopologicalSpace Y']
    {g : C(X', Y')} (a : C(X, X')) (b : C(Y, Y'))
    (h : b.comp f = g.comp a) (q : Path y z) :
    IsWeakEquivalence (fiberMap a b h y) ↔ IsWeakEquivalence (fiberMap a b h z) := by
  have nat {y z : Y} (q : Path y z) :
      (transportFiber (f := g) (q.map b.continuous)).comp (fiberMap a b h y) =
        (fiberMap a b h z).comp (transportFiber q) := by
    ext p : 1
    apply Subtype.ext
    refine Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_)
    change ((fiberPath (fiberMap a b h y p)).trans (q.map b.continuous)) t =
      b (((fiberPath p).trans q) t)
    simp only [Path.trans_apply, Path.map_coe, Function.comp_apply]
    split_ifs <;> rfl
  have imp {y z : Y} (q : Path y z) (hp : IsWeakEquivalence (fiberMap a b h y)) :
      IsWeakEquivalence (fiberMap a b h z) := by
    have hsrc : IsWeakEquivalence (transportFiber (f := f) q) :=
      homotopyEquivalence_isWeakEquivalence (transportFiberEquiv (f := f) q)
    have htgt : IsWeakEquivalence (transportFiber (f := g) (q.map b.continuous)) :=
      homotopyEquivalence_isWeakEquivalence (transportFiberEquiv (f := g) (q.map b.continuous))
    have hc := isWeakEquivalence_comp _ _ hp htgt
    rw [nat q] at hc
    exact (whiteheadCompatibility _).2 (weakHomotopyEquivalence_of_precomp _ _
      ((whiteheadCompatibility _).1 hsrc) ((whiteheadCompatibility _).1 hc))
  exact ⟨imp q, imp q.symm⟩

end BasepointTransport

section CoherentSimplexSlices

open private representableSum from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

variable {S : SSet.{u}}

private abbrev chartBase (X : CoherentSpaceDiagram S) (k : SimplexCategoryᵒᵖ)
    (x : X.obj.left.obj k) : SimplexIndex S :=
  ULiftHom.objUp (op (S.elementsMk k (X.obj.hom.app k x)))

private theorem chart_pullback (X : CoherentSpaceDiagram S) (k : SimplexCategoryᵒᵖ)
    (i : SimplexIndex S) :
    IsPullback ((pullback.fst ((indexSimplexAugmentation S).app i.objDown) X.obj.hom).app k)
      (((coherentSimplexAugmentation S X).app i.objDown).app k)
      (((indexSimplexAugmentation S).app i.objDown).app k) (X.obj.hom.app k) :=
  (IsPullback.of_hasPullback _ _).map ((evaluation _ _).obj k)

set_option backward.isDefEq.respectTransparency false in
private def chartPoint (X : CoherentSpaceDiagram S) (k : SimplexCategoryᵒᵖ)
    (i : SimplexIndex S) (z : ((simplexRestrictions X).obj i).obj k) :
    (representableSum (chartBase X k)).obj i := by
  let x := ((coherentSimplexAugmentation S X).app i.objDown).app k z
  let t := (pullback.fst ((indexSimplexAugmentation S).app i.objDown) X.obj.hom).app k z
  have he : S.map (SSet.stdSimplex.objEquiv t).op i.objDown.unop.val = X.obj.hom.app k x :=
    ConcreteCategory.congr_hom (chart_pullback X k i).w z
  exact ⟨x, ULift.up (Functor.Elements.homMk (SSet.stdSimplex.objEquiv t).op he).op⟩

set_option backward.isDefEq.respectTransparency false in
private theorem chartPoint_bijective (X : CoherentSpaceDiagram S) (k : SimplexCategoryᵒᵖ)
    (i : SimplexIndex S) : Function.Bijective (chartPoint X k i) := by
  constructor
  · intro z w h
    apply Types.ext_of_isPullback (chart_pullback X k i)
    · apply SSet.stdSimplex.objEquiv.injective
      exact congrArg (fun q : (representableSum (chartBase X k)).obj i ↦
        (show k.unop ⟶ i.objDown.unop.obj.unop from q.2.down.unop.hom.unop)) h
    · exact congrArg Sigma.fst h
  · rintro ⟨x, m⟩
    let t := SSet.stdSimplex.objEquiv.symm m.down.unop.hom.unop
    have ht : (((indexSimplexAugmentation S).app i.objDown).app k) t =
        X.obj.hom.app k x := m.down.unop.map_val
    obtain ⟨z, h₁, h₂⟩ := Types.exists_of_isPullback (chart_pullback X k i) t x ht
    refine ⟨z, Sigma.ext h₂ ?_⟩
    have hm : (chartPoint X k i z).2.down.unop.hom =
        m.down.unop.hom := by
      change (SSet.stdSimplex.objEquiv
        ((pullback.fst ((indexSimplexAugmentation S).app i.objDown) X.obj.hom).app k z)).op =
        m.down.unop.hom
      rw [h₁]
      exact congrArg Quiver.Hom.op (Equiv.apply_symm_apply SSet.stdSimplex.objEquiv m.down.unop.hom.unop)
    change (chartPoint X k i z).1 = x at h₂
    generalize chartPoint X k i z = q at h₂ hm ⊢
    obtain ⟨x', m'⟩ := q
    change x' = x at h₂
    subst x'
    exact heq_of_eq (ULift.ext (Quiver.Hom.unop_inj (Functor.Elements.hom_ext hm)))

set_option backward.isDefEq.respectTransparency false in
/-- In each simplicial degree, the strict diagram of restrictions is a
coproduct of covariant representables, indexed by simplices of the total space.
Each label originates at the simplex of the index to which it projects. -/
private def simplexRestrictionsSliceIso (X : CoherentSpaceDiagram S) (k : SimplexCategoryᵒᵖ) :
    (simplexRestrictions X).flip.obj k ≅ representableSum (chartBase X k) :=
  NatIso.ofComponents (fun i ↦ (Equiv.ofBijective (chartPoint X k i)
    (chartPoint_bijective X k i)).toIso) (by
      intro i j a
      apply ConcreteCategory.hom_ext
      intro z
      symm
      change (⟨(chartPoint X k i z).1, (chartPoint X k i z).2 ≫ a⟩ :
          (representableSum (chartBase X k)).obj j) =
        chartPoint X k j (((simplexRestrictions X).map a).app k z)
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
        (coherentSimplexDiagram_map_fst S X a.down) k) z
      have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
        (coherentSimplexDiagram_map_snd S X a.down) k) z
      have hval : (chartPoint X k i z).1 =
          (chartPoint X k j (((simplexRestrictions X).map a).app k z)).1 := h₂.symm
      refine Sigma.ext hval ?_
      have hm : ((chartPoint X k i z).2 ≫ a).down.unop.hom =
          (chartPoint X k j (((simplexRestrictions X).map a).app k z)).2.down.unop.hom := by
        let t := (pullback.fst ((indexSimplexAugmentation S).app i.objDown) X.obj.hom).app k z
        change a.down.unop.hom ≫ (SSet.stdSimplex.objEquiv t).op =
          (SSet.stdSimplex.objEquiv
            ((pullback.fst ((indexSimplexAugmentation S).app j.objDown) X.obj.hom).app k
              (((simplexRestrictions X).map a).app k z))).op
        change _ = (SSet.stdSimplex.objEquiv _).op
        rw [show (pullback.fst ((indexSimplexAugmentation S).app j.objDown) X.obj.hom).app k
          (((simplexRestrictions X).map a).app k z) =
          (SSet.stdSimplex.map a.down.unop.hom.unop).app k t from h₁]
        rw [← show SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv t ≫ a.down.unop.hom.unop) =
          (SSet.stdSimplex.map a.down.unop.hom.unop).app k t from
          (SSet.stdSimplex.objEquiv_symm_comp _ _).trans
            (congrArg _ (Equiv.symm_apply_apply _ _))]
        rw [Equiv.apply_symm_apply]
        rfl
      generalize chartPoint X k i z = p at hval hm ⊢
      generalize chartPoint X k j (((simplexRestrictions X).map a).app k z) = q at hval hm ⊢
      obtain ⟨x, m⟩ := p
      obtain ⟨x', m'⟩ := q
      change x = x' at hval
      subst x'
      exact heq_of_eq (ULift.ext (Quiver.Hom.unop_inj (Functor.Elements.hom_ext hm))))

end CoherentSimplexSlices

section CoherentSimplexTotal

open HomotopyColimitSpec (initialArrow realizationIntegrand realizeDegrees replacementSetSummand
  replacementSetOperator)
open private representableSumLabel representableSumSection representableSumContraction
  replacementSliceMap replacementSliceMap_isIso nerveLabelMap nerveLabelMap_weakEquivalence
  iteratedRealization_weakEquivalence_of_flipped iteratedRealization_preserves_degreewise_weakEquivalences
  iteratedRealizationInterchangeIso iteratedRealization flipBisimplicial
  realizedReplacementIso realizedReplacementSimplicialIso realizedReplacementDegreeIso_ι
  realizeDegreesConstantIso constantRealizationIso constantRealizationProjection weakEquivalence_comp
  isoHom_isWeakEquivalence weakEquivalence_of_precomp
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

variable {S : SSet.{u}}

private abbrev chartAugmentation (X : CoherentSpaceDiagram S) :
    simplexRestrictions X ⟶ (Functor.const (SimplexIndex S)).obj X.obj.left :=
  Functor.whiskerLeft ULiftHom.down (coherentSimplexAugmentation S X)

set_option backward.isDefEq.respectTransparency false in
private def replacementAugmentation (X : CoherentSpaceDiagram S) :
    simplicialSetReplacement.{u,u,u} (simplexRestrictions X) ⟶
      (Functor.const SimplexCategoryᵒᵖ).obj X.obj.left where
  app n := Sigma.desc fun c ↦ (chartAugmentation X).app c.left
  naturality n m g := by
    apply Sigma.hom_ext
    intro c
    let F := simplexRestrictions X
    let a := chartAugmentation X
    change Sigma.ι (replacementSetSummand.{u,u,u} F n) c ≫ replacementSetOperator.{u,u,u} F g ≫
        Sigma.desc (fun b ↦ a.app b.left) = Sigma.ι _ c ≫ Sigma.desc _ ≫ 𝟙 _
    simpa only [replacementSetOperator, Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc,
      Category.comp_id] using (a.naturality (initialArrow g c)).trans (Category.comp_id _)

private theorem replacementAugmentation_ι (X : CoherentSpaceDiagram S)
    {n : SimplexCategoryᵒᵖ} (c : (nerve (SimplexIndex S)).obj n) :
    Sigma.ι (replacementSetSummand.{u,u,u} (simplexRestrictions X) n) c ≫
      (replacementAugmentation X).app n = (chartAugmentation X).app c.left :=
  Sigma.ι_comp_desc _ _

set_option backward.isDefEq.respectTransparency false in
private theorem replacementAugmentation_onSlices (X : CoherentSpaceDiagram S)
    (k : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (realization.map ((flipBisimplicial.map (replacementAugmentation X)).app k)).hom := by
  let F := simplexRestrictions X
  let base := chartBase X k
  let e := (simplexRestrictionsSliceIso X k).symm
  let nerveIso := nerveFunctor.mapIso (Functor.elementsFunctor.mapIso e)
  have : IsIso (replacementSliceMap.{u,u,u} F k) := replacementSliceMap_isIso.{u,u,u} F k
  let J := nerveIso ≪≫ asIso (replacementSliceMap.{u,u,u} F k)
  let a := (flipBisimplicial.map (replacementAugmentation X)).app k
  have h : J.hom ≫ a = nerveLabelMap (representableSumLabel base) := by
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro c
    let b : (nerve (F.flip.obj k).Elements).obj n := c ⋙ e.hom.mapElements
    let r : (nerve (SimplexIndex S)).obj n := b ⋙ Functor.Elements.π (F.flip.obj k)
    change ((Sigma.ι (replacementSetSummand.{u,u,u} F n) r ≫
        (replacementAugmentation X).app n).app k) b.left.val = c.left.val.1
    rw [replacementAugmentation_ι]
    have hi := ConcreteCategory.congr_hom (e.hom_inv_id_app c.left.obj) c.left.val
    exact congrArg Sigma.fst hi
  apply weakEquivalence_of_precomp (realization.map J.hom) _ (isoHom_isWeakEquivalence (realization.mapIso J))
  rw [← realization.map_comp, h]
  exact nerveLabelMap_weakEquivalence (representableSumLabel base) (representableSumSection base)
    (fun _ ↦ rfl) (representableSumContraction base)

set_option backward.isDefEq.respectTransparency false in
private theorem coherentSimplexTotalMap_factor (X : CoherentSpaceDiagram S) :
    coherentSimplexTotalMap X =
      (realizedReplacementIso.{u,u,u} (simplexRestrictions X)).hom ≫
        iteratedRealization.map (replacementAugmentation X) ≫
        ((realizeSimplicialSpaceFunctor.mapIso (realizeDegreesConstantIso X.obj.left)) ≪≫
          (constantRealizationIso (realization.obj X.obj.left)).symm).hom := by
  let F := simplexRestrictions X
  let R := simplicialReplacement.{u,u,u} (F ⋙ realization)
  let T := (Functor.const SimplexCategoryᵒᵖ).obj (realization.obj X.obj.left)
  let j := (realizedReplacementSimplicialIso.{u,u,u} F).hom
  let g := realizeDegrees.map (replacementAugmentation X)
  let q := (realizeDegreesConstantIso X.obj.left).hom
  change coend.desc (F := realizationIntegrand R) _ _ = realizeSimplicialSpaceFunctor.map j ≫
    realizeSimplicialSpaceFunctor.map g ≫ realizeSimplicialSpaceFunctor.map q ≫
      constantRealizationProjection (realization.obj X.obj.left)
  rw [← Category.assoc, ← Category.assoc, ← realizeSimplicialSpaceFunctor.map_comp,
    ← realizeSimplicialSpaceFunctor.map_comp]
  apply coend.hom_ext
  intro n
  change coend.ι (realizationIntegrand R) n ≫ coend.desc (F := realizationIntegrand R) _ _ =
    realizationInclusion R n ≫ realizeSimplicialSpaceFunctor.map ((j ≫ g) ≫ q) ≫
      constantRealizationProjection (realization.obj X.obj.left)
  rw [coend.ι_desc, ← Category.assoc, HomotopyColimitSpec.realizationInclusion_naturality, Category.assoc]
  change _ = _ ≫ coend.ι (realizationIntegrand T) n ≫
    coend.desc (F := realizationIntegrand T) _ _
  rw [coend.ι_desc]
  ext ⟨⟨c, x⟩, t⟩ : 1
  change realization.map ((chartAugmentation X).app c.left) x =
    realization.map ((replacementAugmentation X).app (op n)) (j.app (op n) ⟨c, x⟩)
  have h := ConcreteCategory.congr_hom (realizedReplacementDegreeIso_ι.{u,u,u} F c) x
  change j.app (op n) ⟨c, x⟩ = realization.map (Sigma.ι (replacementSetSummand.{u,u,u} F (op n)) c) x at h
  rw [h]
  let i := Sigma.ι (replacementSetSummand.{u,u,u} F (op n)) c
  let a := (replacementAugmentation X).app (op n)
  exact ((congrArg (fun f : F.obj c.left ⟶ X.obj.left ↦ realization.map f x)
    (replacementAugmentation_ι X c).symm).trans
      (ConcreteCategory.congr_hom (realization.map_comp i a) x))

/-- In each vertical degree the inverse image of a label in the replacement
is the nerve of an undercategory with an initial object. -/
theorem coherentSimplexTotal_weakEquivalence : coherentSimplexTotalWeakEquivalence.{u} := by
  intro S X
  rw [coherentSimplexTotalMap_factor]
  apply weakEquivalence_comp _ _ (isoHom_isWeakEquivalence (realizedReplacementIso _))
  apply weakEquivalence_comp _ _
  · exact iteratedRealization_weakEquivalence_of_flipped iteratedRealization_preserves_degreewise_weakEquivalences
      iteratedRealizationInterchangeIso _ (replacementAugmentation_onSlices X)
  · exact isoHom_isWeakEquivalence
      (realizeSimplicialSpaceFunctor.mapIso (realizeDegreesConstantIso X.obj.left) ≪≫
        (constantRealizationIso (realization.obj X.obj.left)).symm)

set_option backward.isDefEq.respectTransparency false in
theorem coherentSimplexTotal_naturality : coherentSimplexTotalNaturality.{u} := by
  intro S X Y α
  let F := realizedRestrictions X
  let G := realizedRestrictions Y
  let a := realizedRestrictionMap α
  let R := realizationIntegrand (simplicialReplacement.{u,u,u} F)
  let Q := realizationIntegrand (simplicialReplacement.{u,u,u} G)
  let β : R ⟶ Q := HomotopyColimitSpec.realizationIntegrandMap (HomotopyColimitSpec.replacementMap a)
  change coend.map β ≫ coherentSimplexTotalMap Y =
    coherentSimplexTotalMap X ≫ realization.map α.hom.left
  unfold coherentSimplexTotalMap
  apply coend.hom_ext
  intro n
  rw [coend.ι_map_assoc, coend.ι_desc, coend.ι_desc_assoc]
  ext ⟨⟨c, x⟩, t⟩ : 1
  let g := (coherentSimplexMap S α).app c.left.objDown
  let aX := (chartAugmentation X).app c.left
  let aY := (chartAugmentation Y).app c.left
  have h : g ≫ aY = aX ≫ α.hom.left := coherentSimplexComponent_snd S α c.left.objDown
  change realization.map aY (realization.map g x) = realization.map α.hom.left (realization.map aX x)
  exact ConcreteCategory.congr_hom ((realization.map_comp _ _).symm.trans
    ((congrArg realization.map h).trans (realization.map_comp _ _))) x

set_option backward.isDefEq.respectTransparency false in
private theorem coherentSimplexTotal_onStage (X : CoherentSpaceDiagram S) (i : SimplexIndex S) :
    homotopyColimitInclusion.{u,u,u} (realizedRestrictions X) i ≫ coherentSimplexTotalMap X =
      realization.map ((chartAugmentation X).app i) := by
  change (HomotopyColimitSpec.stageEntry _ i ≫ realizationInclusion _ ⦋0⦌) ≫
    coherentSimplexTotalMap X = _
  unfold coherentSimplexTotalMap
  rw [Category.assoc]
  let R := realizationIntegrand (simplicialReplacement.{u,u,u} (realizedRestrictions X))
  change HomotopyColimitSpec.stageEntry.{u,u,u} _ i ≫ coend.ι R ⦋0⦌ ≫
    coend.desc (F := R) _ _ = _
  rw [coend.ι_desc]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem coherentSimplexTotal_onVertices : coherentSimplexTotalOnVertices.{u} := by
  intro S X s
  rw [coherentSimplexTotal_onStage]
  change realization.map (pullbackSymmetry X.obj.hom (SSet.yonedaEquiv.symm s)).hom ≫
    realization.map (pullback.snd (SSet.yonedaEquiv.symm s) X.obj.hom) =
      realization.map (pullback.fst X.obj.hom (SSet.yonedaEquiv.symm s))
  rw [← Functor.map_comp, pullbackSymmetry_hom_comp_snd]

set_option backward.isDefEq.respectTransparency false in
theorem coherentSimplexVertex_naturality : coherentSimplexVertexNaturality.{u} := by
  intro S X Y α s
  let e : (Δ[0] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm s
  let i := vertexIndex s
  let f := (coherentSimplexMap S α).app i.objDown
  let g := coherentStageMap α s
  have gfst : g ≫ pullback.fst Y.obj.hom e = pullback.fst X.obj.hom e ≫ α.hom.left :=
    pullback.lift_fst _ _ _
  have gsnd : g ≫ pullback.snd Y.obj.hom e = pullback.snd X.obj.hom e :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have ffst : f ≫ pullback.fst e Y.obj.hom = pullback.fst e X.obj.hom :=
    coherentSimplexComponent_fst S α i.objDown
  have fsnd : f ≫ pullback.snd e Y.obj.hom = pullback.snd e X.obj.hom ≫ α.hom.left :=
    coherentSimplexComponent_snd S α i.objDown
  change realization.map g ≫ realization.map (pullbackSymmetry Y.obj.hom e).hom =
    realization.map (pullbackSymmetry X.obj.hom e).hom ≫ realization.map f
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, pullbackSymmetry_hom_comp_fst, gsnd, ffst]
  · simp only [Category.assoc, pullbackSymmetry_hom_comp_snd, gfst, fsnd,
      pullbackSymmetry_hom_comp_snd_assoc]

end CoherentSimplexTotal

section TerminalSimplexVertex

open private terminalFiber_simplicialDeformation homotopyEquivalence_isWeakEquivalence
  isoHom_isWeakEquivalence weakEquivalence_comp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit
open MonoidalCategory

private theorem leftFibration_comp_iso {E S T : SSet.{u}}
    (p : E ⟶ S) (e : S ≅ T) (hp : IsLeftFibration p) : IsLeftFibration (p ≫ e.hom) := by
  intro n i hi
  have := hp n i hi
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- A left fibration restricted to a standard simplex retracts up to
homotopy to the fiber at its terminal vertex. -/
theorem coherentTerminalSimplexInclusion_weakEquivalence (n : ℕ)
    (X : CoherentSpaceDiagram (Δ[n] : SSet.{u})) :
    IsWeakEquivalence (coherentHomotopyColimitInclusion X
      (SSet.stdSimplex.obj₀Equiv.symm (Fin.last n))).hom := by
  let e := SSet.stdSimplex.isoNerve.{u} n
  let d : ULift.{u} (Fin (n + 1)) := ULift.up (Fin.last n)
  let hd : IsTerminal d := IsTerminal.ofUniqueHom
    (fun a ↦ homOfLE (show a.down ≤ Fin.last n from Fin.le_last _))
    (fun _ _ ↦ Subsingleton.elim _ _)
  let p := X.obj.hom ≫ e.hom
  let s := SSet.stdSimplex.obj₀Equiv.symm (Fin.last n)
  let vs : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.yonedaEquiv.symm s
  let vd : (Δ[0] : SSet.{u}) ⟶ nerve (ULift.{u} (Fin (n + 1))) :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₀ d)
  have hv : vs ≫ e.hom = vd := by
    change SSet.yonedaEquiv.symm s ≫ e.hom = _
    rw [SSet.yonedaEquiv_symm_comp]
    apply congrArg SSet.yonedaEquiv.symm
    apply ComposableArrows.ext₀
    rfl
  have pb : IsPullback (pullback.fst X.obj.hom vs) (pullback.snd X.obj.hom vs) p vd :=
    (IsPullback.of_hasPullback X.obj.hom vs).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e
      (by simp) (by simp) (by simp [p]) (by simpa only [Iso.refl_hom, Category.id_comp] using hv)
  obtain ⟨r, H, hir, h₀, h₁⟩ :=
    terminalFiber_simplicialDeformation hd p (leftFibration_comp_iso _ _ X.property)
  let i := pullback.fst p vd
  have hleft : realization.map i ≫ realization.map r = 𝟙 _ := by
    rw [← realization.map_comp, hir, realization.map_id]
  have hright := (simplicialCylinderHomotopy H h₀ h₁).symm
  rw [realization.map_comp, realization.map_id] at hright
  have hwi : IsWeakEquivalence (realization.map i).hom := by
    refine homotopyEquivalence_isWeakEquivalence
      ⟨(realization.map i).hom, (realization.map r).hom, ?_, hright⟩
    change (realization.map i ≫ realization.map r).hom.Homotopic _
    rw [hleft]
    exact ContinuousMap.Homotopic.refl _
  change IsWeakEquivalence (realization.map (pullback.fst X.obj.hom vs)).hom
  rw [← pb.isoPullback_hom_fst, realization.map_comp]
  exact weakEquivalence_comp _ _ (isoHom_isWeakEquivalence (realization.mapIso pb.isoPullback)) hwi

end TerminalSimplexVertex

section CartesianSquares

open private weakHomotopyEquivalence_of_precomp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

variable {A₀ A₁ A₂ B₀ B₁ B₂ : TopCat.{u}}
variable {f₀ : A₀ ⟶ B₀} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂}
variable {a₀ : A₀ ⟶ A₁} {a₁ : A₁ ⟶ A₂} {b₀ : B₀ ⟶ B₁} {b₁ : B₁ ⟶ B₂}

private def squareFiberMap (s : CommSq a₀ f₀ f₁ b₀) (y : B₀) :
    C(HomotopyFiber f₀.hom y, HomotopyFiber f₁.hom (b₀ y)) :=
  fiberMap a₀.hom b₀.hom (congrArg TopCat.Hom.hom s.w.symm) y

/-- A commuting square of spaces is homotopy cartesian when its induced
map on the path homotopy fibers is a weak equivalence at every point. -/
def IsHomotopyCartesian (s : CommSq a₀ f₀ f₁ b₀) : Prop :=
  ∀ y, IsWeakEquivalence (squareFiberMap s y)

private theorem cartesian_congr {a' : A₀ ⟶ A₁} {b' : B₀ ⟶ B₁}
    (s : CommSq a₀ f₀ f₁ b₀) (t : CommSq a' f₀ f₁ b') (ha : a₀ = a') (hb : b₀ = b') :
    IsHomotopyCartesian s ↔ IsHomotopyCartesian t := by
  subst a'
  subst b'
  rfl

private theorem squareFiberMap_comp (s : CommSq a₀ f₀ f₁ b₀)
    (t : CommSq a₁ f₁ f₂ b₁) (y : B₀) :
    squareFiberMap (s.horiz_comp t) y =
      (squareFiberMap t (b₀ y)).comp (squareFiberMap s y) := by
  ext p : 1
  rfl

theorem isHomotopyCartesian_of_weakEquivalences (s : CommSq a₀ f₀ f₁ b₀)
    (ha : IsWeakEquivalence a₀.hom) (hb : IsWeakEquivalence b₀.hom) :
    IsHomotopyCartesian s :=
  fun y ↦ isWeakEquivalence_fiberMap _ _ (congrArg TopCat.Hom.hom s.w.symm) y ha hb

theorem isHomotopyCartesian_horiz_comp (s : CommSq a₀ f₀ f₁ b₀) (t : CommSq a₁ f₁ f₂ b₁)
    (hs : IsHomotopyCartesian s) (ht : IsHomotopyCartesian t) :
    IsHomotopyCartesian (s.horiz_comp t) := by
  intro y
  rw [squareFiberMap_comp s t y]
  exact isWeakEquivalence_comp _ _ (hs y) (ht (b₀ y))

theorem isHomotopyCartesian_of_horiz_comp_right
    (s : CommSq a₀ f₀ f₁ b₀) (t : CommSq a₁ f₁ f₂ b₁)
    (hst : IsHomotopyCartesian (s.horiz_comp t)) (ht : IsHomotopyCartesian t) :
    IsHomotopyCartesian s := by
  intro y
  have h := hst y
  rw [squareFiberMap_comp s t y] at h
  exact (whiteheadCompatibility _).2 (P202.Topology.weakHomotopyEquivalence_of_comp _ _
    ((whiteheadCompatibility _).1 (ht (b₀ y))) ((whiteheadCompatibility _).1 h))

/-- A cartesian square can be canceled on the left if its base map is
surjective on path components. This suffices to test the remaining
square at points coming from the first base. -/
theorem isHomotopyCartesian_of_horiz_comp_left
    (s : CommSq a₀ f₀ f₁ b₀) (t : CommSq a₁ f₁ f₂ b₁)
    (hst : IsHomotopyCartesian (s.horiz_comp t)) (hs : IsHomotopyCartesian s)
    (hb : Function.Surjective (piZeroMap b₀.hom)) : IsHomotopyCartesian t := by
  intro y
  obtain ⟨q, hq⟩ := hb (ZerothHomotopy.mk y)
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective q
  obtain ⟨p⟩ : Joined (b₀ x) y := Quotient.exact hq
  have h := hst x
  rw [squareFiberMap_comp s t x] at h
  have hw : IsWeakEquivalence (squareFiberMap t (b₀ x)) :=
    (whiteheadCompatibility _).2 (weakHomotopyEquivalence_of_precomp _ _
      ((whiteheadCompatibility _).1 (hs x)) ((whiteheadCompatibility _).1 h))
  exact (isWeakEquivalence_fiberMap_iff_of_joined a₁.hom b₁.hom
    (congrArg TopCat.Hom.hom t.w.symm) p).1 hw

end CartesianSquares

section PullbackRestrictions

open private isoHom_isWeakEquivalence weakEquivalence_of_precomp
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

variable {A B C S : SSet.{u}} {X Y : CoherentSpaceDiagram S}

private abbrev restrictionComponent (α : X ⟶ Y) (e : A ⟶ S) :
    pullback X.obj.hom e ⟶ pullback Y.obj.hom e :=
  (restrictCoherentMap e α).hom.left

private theorem restrictionComponent_fst (α : X ⟶ Y) (e : A ⟶ S) :
    restrictionComponent α e ≫ pullback.fst Y.obj.hom e =
      pullback.fst X.obj.hom e ≫ α.hom.left :=
  pullback.lift_fst _ _ _

private theorem restrictionComponent_snd (α : X ⟶ Y) (e : A ⟶ S) :
    restrictionComponent α e ≫ pullback.snd Y.obj.hom e = pullback.snd X.obj.hom e :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- The map of restrictions induced by a map of their bases over the index. -/
private def restrictionAlong (X : CoherentSpaceDiagram S) {d : A ⟶ S} {e : B ⟶ S}
    (g : A ⟶ B) (h : g ≫ e = d) : pullback X.obj.hom d ⟶ pullback X.obj.hom e :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g) (by
    rw [Category.assoc, h, pullback.condition])

@[reassoc]
private theorem restrictionAlong_fst (X : CoherentSpaceDiagram S) {d : A ⟶ S} {e : B ⟶ S}
    (g : A ⟶ B) (h : g ≫ e = d) :
    restrictionAlong X g h ≫ pullback.fst X.obj.hom e = pullback.fst X.obj.hom d :=
  pullback.lift_fst _ _ _

@[reassoc]
private theorem restrictionAlong_snd (X : CoherentSpaceDiagram S) {d : A ⟶ S} {e : B ⟶ S}
    (g : A ⟶ B) (h : g ≫ e = d) :
    restrictionAlong X g h ≫ pullback.snd X.obj.hom e = pullback.snd X.obj.hom d ≫ g :=
  pullback.lift_snd _ _ _

private theorem restrictionAlong_comp (X : CoherentSpaceDiagram S)
    {d : A ⟶ S} {e : B ⟶ S} {k : C ⟶ S} {g : A ⟶ B} {l : B ⟶ C}
    (hg : g ≫ e = d) (hl : l ≫ k = e) (hgl : (g ≫ l) ≫ k = d) :
    restrictionAlong X g hg ≫ restrictionAlong X l hl = restrictionAlong X (g ≫ l) hgl := by
  apply pullback.hom_ext
  · rw [Category.assoc, restrictionAlong_fst, restrictionAlong_fst, restrictionAlong_fst]
  · rw [Category.assoc, restrictionAlong_snd, restrictionAlong_snd_assoc, restrictionAlong_snd]

private theorem restrictionAlong_naturality (α : X ⟶ Y)
    {d : A ⟶ S} {e : B ⟶ S} (g : A ⟶ B) (h : g ≫ e = d) :
    restrictionAlong X g h ≫ restrictionComponent α e =
      restrictionComponent α d ≫ restrictionAlong Y g h := by
  apply pullback.hom_ext
  · simp only [Category.assoc, restrictionAlong_fst, restrictionAlong_fst_assoc,
      restrictionComponent_fst]
  · simp only [Category.assoc, restrictionAlong_snd, restrictionComponent_snd,
      reassoc_of% restrictionComponent_snd]

private theorem restrictionSquare (α : X ⟶ Y)
    {d : A ⟶ S} {e : B ⟶ S} (g : A ⟶ B) (h : g ≫ e = d) :
    CommSq (realization.map (restrictionAlong X g h)) (realization.map (restrictionComponent α d))
      (realization.map (restrictionComponent α e)) (realization.map (restrictionAlong Y g h)) :=
  ⟨(realization.map_comp _ _).symm.trans
    ((congrArg realization.map (restrictionAlong_naturality α g h)).trans
      (realization.map_comp _ _))⟩

private theorem restrictionCartesian_comp_iff (α : X ⟶ Y)
    {d : A ⟶ S} {e : B ⟶ S} {k : C ⟶ S} {g : A ⟶ B} {l : B ⟶ C}
    (hg : g ≫ e = d) (hl : l ≫ k = e) (hgl : (g ≫ l) ≫ k = d) :
    IsHomotopyCartesian (restrictionSquare α (g ≫ l) hgl) ↔
      IsHomotopyCartesian ((restrictionSquare α g hg).horiz_comp (restrictionSquare α l hl)) := by
  have hx := congrArg realization.map (restrictionAlong_comp X hg hl hgl)
  have hy := congrArg realization.map (restrictionAlong_comp Y hg hl hgl)
  rw [realization.map_comp] at hx hy
  exact cartesian_congr _ _ hx.symm hy.symm

variable (X) in
private theorem restrictionPullback (g : A ⟶ B) (e : B ⟶ S) :
    IsPullback (pullback.fst (pullback.snd X.obj.hom e) g ≫ pullback.fst X.obj.hom e)
      (pullback.snd (pullback.snd X.obj.hom e) g) X.obj.hom (g ≫ e) :=
  (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)

private abbrev restrictionPullbackIso (X : CoherentSpaceDiagram S) (g : A ⟶ B) (e : B ⟶ S) :=
  (restrictionPullback X g e).isoPullback

private theorem restrictionPullbackIso_along (X : CoherentSpaceDiagram S) (g : A ⟶ B) (e : B ⟶ S) :
    (restrictionPullbackIso X g e).hom ≫ restrictionAlong X g (rfl : g ≫ e = g ≫ e) =
      pullback.fst (pullback.snd X.obj.hom e) g := by
  apply pullback.hom_ext
  · rw [Category.assoc, restrictionAlong_fst]
    exact IsPullback.isoPullback_hom_fst (restrictionPullback X g e)
  · rw [Category.assoc, restrictionAlong_snd, IsPullback.isoPullback_hom_snd_assoc]
    exact pullback.condition.symm

set_option backward.isDefEq.respectTransparency false in
private theorem restrictionPullbackIso_naturality (α : X ⟶ Y)
    (g : A ⟶ B) (e : B ⟶ S) :
    restrictionComponent (restrictCoherentMap e α) g ≫ (restrictionPullbackIso Y g e).hom =
      (restrictionPullbackIso X g e).hom ≫ restrictionComponent α (g ≫ e) := by
  let γ := restrictCoherentMap e α
  let px := pullback.snd X.obj.hom e
  let py := pullback.snd Y.obj.hom e
  have nf : restrictionComponent γ g ≫ pullback.fst py g =
      pullback.fst px g ≫ restrictionComponent α e := restrictionComponent_fst γ g
  have ns : restrictionComponent γ g ≫ pullback.snd py g = pullback.snd px g :=
    restrictionComponent_snd γ g
  have xf : (restrictionPullbackIso X g e).hom ≫ pullback.fst X.obj.hom (g ≫ e) =
      pullback.fst px g ≫ pullback.fst X.obj.hom e :=
    IsPullback.isoPullback_hom_fst (restrictionPullback X g e)
  have yf : (restrictionPullbackIso Y g e).hom ≫ pullback.fst Y.obj.hom (g ≫ e) =
      pullback.fst py g ≫ pullback.fst Y.obj.hom e :=
    IsPullback.isoPullback_hom_fst (restrictionPullback Y g e)
  have xs : (restrictionPullbackIso X g e).hom ≫ pullback.snd X.obj.hom (g ≫ e) =
      pullback.snd px g := IsPullback.isoPullback_hom_snd (restrictionPullback X g e)
  have ys : (restrictionPullbackIso Y g e).hom ≫ pullback.snd Y.obj.hom (g ≫ e) =
      pullback.snd py g := IsPullback.isoPullback_hom_snd (restrictionPullback Y g e)
  apply pullback.hom_ext
  · change (restrictionComponent γ g ≫ (restrictionPullbackIso Y g e).hom) ≫
        pullback.fst Y.obj.hom (g ≫ e) =
      ((restrictionPullbackIso X g e).hom ≫ restrictionComponent α (g ≫ e)) ≫
        pullback.fst Y.obj.hom (g ≫ e)
    simp only [Category.assoc, yf, restrictionComponent_fst, (reassoc_of% nf),
      (reassoc_of% xf)]
  · change (restrictionComponent γ g ≫ (restrictionPullbackIso Y g e).hom) ≫
        pullback.snd Y.obj.hom (g ≫ e) =
      ((restrictionPullbackIso X g e).hom ≫ restrictionComponent α (g ≫ e)) ≫
        pullback.snd Y.obj.hom (g ≫ e)
    simp only [Category.assoc, ys, restrictionComponent_snd, ns, xs]

set_option backward.isDefEq.respectTransparency false in
private theorem restrictionAlong_vertex_weakEquivalence {n : ℕ} (e : (Δ[n] : SSet.{u}) ⟶ S)
    (X : CoherentSpaceDiagram S)
    (g : (Δ[0] : SSet.{u}) ⟶ Δ[n])
    (hg : SSet.yonedaEquiv g = SSet.stdSimplex.obj₀Equiv.symm (Fin.last n)) :
    IsWeakEquivalence (realization.map (restrictionAlong X g (rfl : g ≫ e = g ≫ e))).hom := by
  have h := coherentTerminalSimplexInclusion_weakEquivalence n (restrictCoherentDiagram e X)
  have hg' := SSet.yonedaEquiv.symm_apply_eq.mpr hg.symm
  change IsWeakEquivalence
    (realization.map (pullback.fst (pullback.snd X.obj.hom e)
      (SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (Fin.last n))))).hom at h
  rw [hg'] at h
  have he := congrArg realization.map (restrictionPullbackIso_along X g e)
  rw [realization.map_comp] at he
  apply weakEquivalence_of_precomp (realization.map (restrictionPullbackIso X g e).hom) _
    (isoHom_isWeakEquivalence (realization.mapIso (restrictionPullbackIso X g e)))
  rw [he]
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem restrictionAlong_edgeVertex_cartesian (α : X ⟶ Y)
    (hα : HasCoherentCartesianTransitions α) (e : (Δ[1] : SSet.{u}) ⟶ S)
    (g : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :
    IsHomotopyCartesian (restrictionSquare α g (rfl : g ≫ e = g ≫ e)) := by
  obtain ⟨t, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
  let g : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.yonedaEquiv.symm t
  let γ := restrictCoherentMap e α
  let nested : CommSq
      (realization.map (pullback.fst (pullback.snd X.obj.hom e) g))
      (realization.map (restrictionComponent γ g))
      (realization.map (restrictionComponent α e))
      (realization.map (pullback.fst (pullback.snd Y.obj.hom e) g)) :=
    ⟨by
      rw [← realization.map_comp, ← realization.map_comp]
      exact congrArg realization.map (restrictionComponent_fst γ g).symm⟩
  have hnested : IsHomotopyCartesian nested := hα e t
  let ix := realization.mapIso (restrictionPullbackIso X g e)
  let iy := realization.mapIso (restrictionPullbackIso Y g e)
  let isoSquare : CommSq ix.hom (realization.map (restrictionComponent γ g))
      (realization.map (restrictionComponent α (g ≫ e))) iy.hom :=
    ⟨by
      change realization.map _ ≫ realization.map _ = realization.map _ ≫ realization.map _
      rw [← realization.map_comp, ← realization.map_comp]
      exact congrArg realization.map (restrictionPullbackIso_naturality α g e).symm⟩
  have hiso : IsHomotopyCartesian isoSquare :=
    isHomotopyCartesian_of_weakEquivalences isoSquare
      (isoHom_isWeakEquivalence ix) (isoHom_isWeakEquivalence iy)
  apply isHomotopyCartesian_of_horiz_comp_left isoSquare _ _ hiso
    (isoHom_isWeakEquivalence iy).1.2
  have hx := congrArg realization.map (restrictionPullbackIso_along X g e)
  have hy := congrArg realization.map (restrictionPullbackIso_along Y g e)
  rw [realization.map_comp] at hx hy
  exact (cartesian_congr _ nested hx hy).2 hnested

private theorem vertexOfSimplexMap {n : ℕ} (f : ⦋0⦌ ⟶ ⦋n⦌) :
    SSet.yonedaEquiv (SSet.stdSimplex.{u}.map f) =
      SSet.stdSimplex.obj₀Equiv.symm (f.toOrderHom 0) := by
  rw [SSet.yonedaEquiv_map]
  apply (SSet.stdSimplex.obj₀Equiv.{u} (n := n)).injective
  exact (Equiv.apply_symm_apply (SSet.stdSimplex.obj₀Equiv.{u} (n := n)) (f.toOrderHom 0)).symm

/-- Each vertex joins the terminal vertex by an edge. The edge and full
simplex have the same weak homotopy type via their common terminal stage. -/
private theorem restrictionAlong_vertex_cartesian (α : X ⟶ Y)
    (hα : HasCoherentCartesianTransitions α) {n : ℕ} (e : (Δ[n] : SSet.{u}) ⟶ S)
    (f : ⦋0⦌ ⟶ ⦋n⦌) :
    IsHomotopyCartesian (restrictionSquare α (SSet.stdSimplex.map f)
      (rfl : SSet.stdSimplex.map f ≫ e = _)) := by
  let edge := SimplexCategory.mkOfLe (f.toOrderHom 0) (Fin.last n) (Fin.le_last _)
  let v := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
  let w := SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)
  let g := SSet.stdSimplex.{u}.map edge
  let a := SSet.stdSimplex.{u}.map v
  let b := SSet.stdSimplex.{u}.map w
  have hf : a ≫ g = SSet.stdSimplex.{u}.map f := by
    rw [← SSet.stdSimplex.map_comp]
    exact congrArg SSet.stdSimplex.map (SimplexCategory.Hom.ext_zero_left _ _ rfl)
  have hw : SSet.yonedaEquiv b = SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1) :=
    vertexOfSimplexMap w
  have hwg : SSet.yonedaEquiv (b ≫ g) = SSet.stdSimplex.obj₀Equiv.symm (Fin.last n) := by
    rw [← SSet.stdSimplex.map_comp, vertexOfSimplexMap]
    rfl
  have he (T : CoherentSpaceDiagram S) :
      IsWeakEquivalence (realization.map (restrictionAlong T g (rfl : g ≫ e = _))).hom := by
    apply weakEquivalence_of_precomp
      (realization.map (restrictionAlong T b (rfl : b ≫ (g ≫ e) = _))) _
      (restrictionAlong_vertex_weakEquivalence (g ≫ e) T b hw)
    have hh : (b ≫ g) ≫ e = b ≫ (g ≫ e) := Category.assoc _ _ _
    rw [← realization.map_comp, restrictionAlong_comp T rfl rfl hh]
    have h (d : (Δ[0] : SSet.{u}) ⟶ S) (hd : (b ≫ g) ≫ e = d) :
        IsWeakEquivalence (realization.map (restrictionAlong T (b ≫ g) hd)).hom := by
      subst d
      exact restrictionAlong_vertex_weakEquivalence e T (b ≫ g) hwg
    exact h _ hh
  have ha := restrictionAlong_edgeVertex_cartesian α hα (g ≫ e) a
  have hg := isHomotopyCartesian_of_weakEquivalences (restrictionSquare α g (rfl : g ≫ e = _))
    (he X) (he Y)
  have hcomp := isHomotopyCartesian_horiz_comp _ _ ha hg
  have hh : (a ≫ g) ≫ e = a ≫ (g ≫ e) := Category.assoc _ _ _
  have ht := (restrictionCartesian_comp_iff α rfl rfl hh).2 hcomp
  let P (l : (Δ[0] : SSet.{u}) ⟶ Δ[n]) : Prop :=
    IsHomotopyCartesian (restrictionSquare α l (rfl : l ≫ e = _))
  have h (d : (Δ[0] : SSet.{u}) ⟶ S) (hd : (a ≫ g) ≫ e = d)
      (hc : IsHomotopyCartesian (restrictionSquare α (a ≫ g) hd)) : P (a ≫ g) := by
    subst d
    exact hc
  exact (congrArg P hf).mp (h _ hh ht)

/-- To test a simplex operator, precompose with the terminal vertex of the
source. Its weak equivalence onto the source restriction hits every component. -/
private theorem restrictionAlong_simplex_cartesian (α : X ⟶ Y)
    (hα : HasCoherentCartesianTransitions α) {m n : ℕ}
    {d : (Δ[m] : SSet.{u}) ⟶ S} {e : (Δ[n] : SSet.{u}) ⟶ S}
    (f : ⦋m⦌ ⟶ ⦋n⦌) (h : SSet.stdSimplex.map f ≫ e = d) :
    IsHomotopyCartesian (restrictionSquare α (SSet.stdSimplex.map f) h) := by
  let w := SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)
  let b := SSet.stdSimplex.{u}.map w
  let g := SSet.stdSimplex.{u}.map f
  have ht := restrictionAlong_vertex_cartesian α hα d w
  have hw := restrictionAlong_vertex_weakEquivalence d Y b (vertexOfSimplexMap w)
  apply isHomotopyCartesian_of_horiz_comp_left _ _ _ ht hw.1.2
  have hh : (b ≫ g) ≫ e = b ≫ d := by rw [Category.assoc, h]
  apply (restrictionCartesian_comp_iff α rfl h hh).1
  have hc (k : (Δ[0] : SSet.{u}) ⟶ S) (hk : (b ≫ g) ≫ e = k) :
      IsHomotopyCartesian (restrictionSquare α (b ≫ g) hk) := by
    subst k
    let P (l : (Δ[0] : SSet.{u}) ⟶ Δ[n]) : Prop :=
      IsHomotopyCartesian (restrictionSquare α l (rfl : l ≫ e = _))
    have hmap : SSet.stdSimplex.map (w ≫ f) = b ≫ g := SSet.stdSimplex.map_comp _ _
    exact (congrArg P hmap).mp (restrictionAlong_vertex_cartesian α hα e (w ≫ f))
  exact hc _ hh

end PullbackRestrictions

variable {S : SSet.{u}} {X Y : CoherentSpaceDiagram S}

private abbrev representingMap (i : SimplexIndex S) :=
  (indexSimplexAugmentation S).app i.objDown

set_option backward.isDefEq.respectTransparency false in
private theorem restrictionSymmetry_naturality (α : X ⟶ Y) (i : SimplexIndex S) :
    restrictionComponent α (representingMap i) ≫
      (pullbackSymmetry Y.obj.hom (representingMap i)).hom =
    (pullbackSymmetry X.obj.hom (representingMap i)).hom ≫
      (coherentSimplexMap S α).app i.objDown := by
  have hf : (coherentSimplexMap S α).app i.objDown ≫
      pullback.fst (representingMap i) Y.obj.hom = pullback.fst (representingMap i) X.obj.hom :=
    coherentSimplexComponent_fst S α i.objDown
  have hs : (coherentSimplexMap S α).app i.objDown ≫
      pullback.snd (representingMap i) Y.obj.hom =
        pullback.snd (representingMap i) X.obj.hom ≫ α.hom.left :=
    coherentSimplexComponent_snd S α i.objDown
  apply pullback.hom_ext
  · simp only [Category.assoc, pullbackSymmetry_hom_comp_fst, restrictionComponent_snd, hf]
  · simp only [Category.assoc, pullbackSymmetry_hom_comp_snd, restrictionComponent_fst,
      hs, pullbackSymmetry_hom_comp_snd_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem restrictionSymmetry_along (X : CoherentSpaceDiagram S)
    {i j : SimplexIndex S} (a : i ⟶ j)
    (h : (indexSimplexDiagram S).map a.down ≫ representingMap j = representingMap i) :
    restrictionAlong X ((indexSimplexDiagram S).map a.down) h ≫
      (pullbackSymmetry X.obj.hom (representingMap j)).hom =
    (pullbackSymmetry X.obj.hom (representingMap i)).hom ≫
      (coherentSimplexDiagram S X).map a.down := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullbackSymmetry_hom_comp_fst, restrictionAlong_snd,
      coherentSimplexDiagram_map_fst, pullbackSymmetry_hom_comp_fst_assoc]
  · simp only [Category.assoc, pullbackSymmetry_hom_comp_snd,
      restrictionAlong_fst, coherentSimplexDiagram_map_snd]

open private isoHom_isWeakEquivalence from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

set_option backward.isDefEq.respectTransparency false in
private theorem restrictionSymmetrySquare (α : X ⟶ Y) (i : SimplexIndex S) :
    CommSq (realization.mapIso (pullbackSymmetry X.obj.hom (representingMap i))).hom
      (realization.map (restrictionComponent α (representingMap i)))
      ((realizedRestrictionMap α).app i)
      (realization.mapIso (pullbackSymmetry Y.obj.hom (representingMap i))).hom :=
  ⟨by
    change realization.map _ ≫ realization.map _ = realization.map _ ≫ realization.map _
    rw [← realization.map_comp, ← realization.map_comp]
    exact congrArg realization.map (restrictionSymmetry_naturality α i).symm⟩

private theorem restrictionSymmetrySquare_cartesian (α : X ⟶ Y) (i : SimplexIndex S) :
    IsHomotopyCartesian (restrictionSymmetrySquare α i) :=
  isHomotopyCartesian_of_weakEquivalences _
    (isoHom_isWeakEquivalence (realization.mapIso (pullbackSymmetry X.obj.hom (representingMap i))))
    (isoHom_isWeakEquivalence (realization.mapIso (pullbackSymmetry Y.obj.hom (representingMap i))))

set_option backward.isDefEq.respectTransparency false in
/-- The coherent edge hypothesis tests the genuine path fiber maps of
every arrow of the strict diagram, at all points of its source base. -/
theorem realizedRestrictions_cartesian : realizedRestrictionsCartesian.{u} := by
  intro S X Y α hα i j a
  let β := realizedRestrictionMap α
  let g := (indexSimplexDiagram S).map a.down
  have h : g ≫ representingMap j = representingMap i :=
    ((indexSimplexAugmentation S).naturality a.down).trans (Category.comp_id _)
  have hCart : IsHomotopyCartesian (restrictionSquare α g h) :=
    restrictionAlong_simplex_cartesian α hα a.down.unop.hom.unop h
  let sq : CommSq ((realizedRestrictions X).map a) (β.app i) (β.app j)
      ((realizedRestrictions Y).map a) := ⟨β.naturality a⟩
  have hPasted := isHomotopyCartesian_horiz_comp _ _ hCart (restrictionSymmetrySquare_cartesian α j)
  have hX := congrArg realization.map (restrictionSymmetry_along X a h)
  have hY := congrArg realization.map (restrictionSymmetry_along Y a h)
  rw [realization.map_comp, realization.map_comp] at hX hY
  have hComp : IsHomotopyCartesian ((restrictionSymmetrySquare α i).horiz_comp sq) := by
    have hTop :
        realization.map (restrictionAlong X g h) ≫
            (realization.mapIso (pullbackSymmetry X.obj.hom (representingMap j))).hom =
          (realization.mapIso (pullbackSymmetry X.obj.hom (representingMap i))).hom ≫
            (realizedRestrictions X).map a := hX
    have hBottom :
        realization.map (restrictionAlong Y g h) ≫
            (realization.mapIso (pullbackSymmetry Y.obj.hom (representingMap j))).hom =
          (realization.mapIso (pullbackSymmetry Y.obj.hom (representingMap i))).hom ≫
            (realizedRestrictions Y).map a := hY
    exact (cartesian_congr _ _ hTop hBottom).1 hPasted
  have hSq := isHomotopyCartesian_of_horiz_comp_left _ sq hComp
    (restrictionSymmetrySquare_cartesian α i)
    (isoHom_isWeakEquivalence
      (realization.mapIso (pullbackSymmetry Y.obj.hom (representingMap i)))).1.2
  exact hSq

end KTheoryFoundations.CoherentDiagramRestriction
