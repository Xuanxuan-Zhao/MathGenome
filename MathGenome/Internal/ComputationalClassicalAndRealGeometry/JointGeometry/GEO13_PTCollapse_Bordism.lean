import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PTCollapse_Bordism
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PTCollapse_SlabTube
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse_Closed
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse_NeatEnds
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse_SlabTube
namespace JointGeometry.PTCollapse.Bordism

open JointGeometry.PTCollapse.Specs
open JointGeometry.Smooth JointGeometry.UniversalBundle JointGeometry.Spectra.Specs
open JointGeometry.MO.Specs
open _root_.Specs.JointGeometry.GEO13_Bordism (HasBordism onePiece)
open SmoothManifolds.ModelData (Euclidean)
open SmoothManifolds.EuclideanTubularData (normalAddition)
open Matrix Set Topology
open scoped unitInterval

open private onePieceDiffeomorph tube continuous_squaredLength abs_coordinate_le
  continuous_finiteDiskClass universalDiskClass_boundary cubePoint_boundary ClosedDisk
  inclusionNormalMap length_snoc from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse_Closed
open private hasBordism_changeEnds from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup
open private finiteToUniversal_pushDisk_castLE coordinateMatrix pushDisk includeDisk_eq_pushDisk
  coordinate_mulVec_range coordinate_mulVec_outside from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO

noncomputable section

private def leading {p q : ℕ} (h : p ≤ q) (v : Euclidean q) : Euclidean p :=
  v ∘ Fin.castLE h

private theorem stabilizeWithNormals {d n m : ℕ} (maps : StructureMaps)
    (hm : UsesLineStabilization maps) (hn : tailStart (d : ℤ) ≤ n) (h : n ≤ m)
    (E : Embedded d n) (f : CubicalLoop (d + n) (thomStage n))
    (hf : IsEmbeddedCollapse E f) :
    ∃ (F : Embedded d m) (e : JointGeometry.Smooth.Diffeomorph E.manifold F.manifold)
      (g : CubicalLoop (d + m) (thomStage m)),
      IsEmbeddedCollapse F g ∧ stableClass maps (hn.trans h) g = stableClass maps hn f ∧
      (∀ x : E.carrier, ∀ i : Fin (d + m),
        (e.toEquiv x).val i = if hi : i.val < d + n then x.val ⟨i.val, hi⟩ else 0) ∧
      ∀ (x : E.carrier) (v : Euclidean (d + m)),
        v ∈ normalFiber F.manifold Subtype.val (e.toEquiv x) ↔
          leading (Nat.add_le_add_left h d) v ∈ normalFiber E.manifold Subtype.val x := by
  induction m, h using Nat.le_induction with
  | base =>
    have hd := SmoothManifolds.manifoldContDiff_id ⊤ E.manifold.smoothStructure.val
      E.manifold.smoothStructure.property.1
    refine ⟨E, ⟨Equiv.refl _, hd, hd⟩, f, hf, rfl, ?_, ?_⟩
    · intro x i
      change x.val i = _
      rw [dite_eq_left i.isLt]
    · intro x v
      rfl
  | succ m h ih =>
    obtain ⟨F, e, g, hg, hgf, he, hN⟩ := ih
    obtain ⟨F', hF'⟩ := Closed.zeroStabilization_exists F
    obtain ⟨g', hg'⟩ := Closed.gaussCollapseExists F'
    have hg' := Closed.gaussCollapse_isEmbeddedCollapse hg'
    have hhom := Closed.stabilization maps hm hF' hg hg'
    obtain ⟨_, e', he'⟩ := hF'
    let D : JointGeometry.Smooth.Diffeomorph E.manifold F'.manifold :=
      ⟨e.toEquiv.trans e'.toEquiv,
        SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ F.manifold.smoothStructure.property.1.1
          _ _ e.contDiff_toFun e'.contDiff_toFun,
        SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ F.manifold.smoothStructure.property.1.1
          _ _ e'.contDiff_invFun e.contDiff_invFun⟩
    refine ⟨F', D, g', hg', ?_, ?_, ?_⟩
    · exact (Closed.stableClass_of_homotopic maps _ hhom).symm.trans
        ((Closed.stableClass_suspension maps (hn.trans h) g).trans hgf)
    · intro x i
      change (e'.toEquiv (e.toEquiv x)).val i = _
      rw [he']
      change (Fin.snoc (e.toEquiv x).val (0 : ℝ) : Euclidean (d + m + 1)) i = _
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · rw [Fin.snoc_castSucc]
        exact he x j
      · have hlast : ¬ (Fin.last (d + m)).val < d + n := by
          simp only [Fin.val_last]
          omega
        split
        · exact False.elim (hlast ‹_›)
        · exact Fin.snoc_last (α := fun _ => ℝ) _ _
    · intro x v
      change v ∈ normalFiber F'.manifold Subtype.val (e'.toEquiv (e.toEquiv x)) ↔ _
      rw [Closed.normalFiber_appendZero e' he', hN]
      rfl

/-- Turn the iterated coordinate extension into the block coordinates of the slab
embedding. The last ambient coordinate is kept separate from both blocks. -/
private def horizontalCast {p q : ℕ} (h : p = q) (v : Euclidean p) : Euclidean q :=
  v ∘ Fin.cast h.symm

@[simp] private theorem horizontalCast_rfl {q : ℕ} (v : Euclidean q) :
    horizontalCast rfl v = v := by funext i; rfl

private theorem padded_end {d n k : ℕ} {E : Embedded d n} {F : Embedded d (n + k)}
    (e : JointGeometry.Smooth.Diffeomorph E.manifold F.manifold)
    (he : ∀ x : E.carrier, ∀ i : Fin (d + (n + k)),
      (e.toEquiv x).val i = if hi : i.val < d + n then x.val ⟨i.val, hi⟩ else 0)
    (hN : ∀ (x : E.carrier) (v : Euclidean (d + (n + k))),
      v ∈ normalFiber F.manifold Subtype.val (e.toEquiv x) ↔
        leading (by omega : d + n ≤ d + (n + k)) v ∈ normalFiber E.manifold Subtype.val x) :
    let hq := (Nat.add_assoc d n k).symm
    (∀ x : E.carrier, horizontalCast hq (e.toEquiv x).val =
      Fin.append x.val (0 : Euclidean k)) ∧
    ∀ (x : E.carrier) (v : Euclidean (d + (n + k))),
      v ∈ normalFiber F.manifold Subtype.val (e.toEquiv x) ↔
        ∃ w : Euclidean (d + n), ∃ b : Euclidean k,
          w ∈ normalFiber E.manifold Subtype.val x ∧
          horizontalCast hq v = Fin.append w b := by
  dsimp only
  constructor
  · intro x
    funext i
    simp only [horizontalCast, Function.comp_apply, he, Fin.val_cast]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, dite_eq_left (show (Fin.castAdd k j).val < d + n from j.isLt)]
      rfl
    · rw [Fin.append_right, dite_eq_right (show ¬ (Fin.natAdd (d + n) j).val < d + n by
        simp [Fin.val_natAdd])]
      rfl
  · intro x v
    rw [hN]
    constructor
    · intro hv
      refine ⟨_, (horizontalCast (Nat.add_assoc d n k).symm v) ∘ Fin.natAdd (d + n), hv, ?_⟩
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        rfl
      · rw [Fin.append_right]
        rfl
    · rintro ⟨w, b, hw, heq⟩
      convert hw using 1
      funext j
      have hj := congrFun heq (Fin.castAdd k j)
      rw [Fin.append_left] at hj
      exact hj


private abbrev FiberTotal {W : Type} {q : ℕ} (N : W → Submodule ℝ (Euclidean q)) :=
  {z : W × Euclidean q // z.2 ∈ N z.1}

private abbrev SlabDisk {W : Type} {q : ℕ} (N : W → Submodule ℝ (Euclidean q)) (r : ℝ) :=
  {z : FiberTotal N // squaredLength z.val.2 ≤ r ^ 2}

private abbrev SlabOpenDisk {W : Type} {q : ℕ} (N : W → Submodule ℝ (Euclidean q)) (r : ℝ) :=
  {z : FiberTotal N // squaredLength z.val.2 < r ^ 2}

private theorem slabDisk_compact {W : Type} [TopologicalSpace W] [CompactSpace W]
    {n q : ℕ} (G : C(W, Grassmannian n q)) {N : W → Submodule ℝ (Euclidean q)}
    (hG : ∀ p, plane (G p) = N p) {r : ℝ} (hr : 0 ≤ r) : CompactSpace (SlabDisk N r) := by
  let K : Set (W × Euclidean q) :=
    {z | (G z.1).val *ᵥ z.2 = z.2} ∩ {z | squaredLength z.2 ≤ r ^ 2}
  have hK : IsClosed K := (isClosed_eq
    ((continuous_subtype_val.comp (G.continuous.comp continuous_fst)).matrix_mulVec continuous_snd)
    continuous_snd).inter (isClosed_le (continuous_squaredLength.comp continuous_snd) continuous_const)
  have hc : IsCompact K := (isCompact_univ.prod (isCompact_closedBall (0 : Euclidean q) r))
    |>.of_isClosed_subset hK fun z hz => by
      refine ⟨mem_univ _, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr]
      intro i
      simpa only [Real.norm_eq_abs] using abs_coordinate_le hr hz.2 i
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let f (z : K) : SlabDisk N r := ⟨⟨z.val, by
    rw [← hG, memPlane]
    exact z.property.1⟩, z.property.2⟩
  have hs : Function.Surjective f := by
    intro z
    refine ⟨⟨z.val.val, ?_, z.property⟩, rfl⟩
    change (G z.val.val.1).val *ᵥ z.val.val.2 = z.val.val.2
    rw [← memPlane, hG]
    exact z.val.property
  exact ⟨hs.range_eq ▸ isCompact_range ((continuous_subtype_val.subtype_mk _).subtype_mk _)⟩

private def slabPayload {W : Type} [TopologicalSpace W] {s q : ℕ}
    (G : C(W, Grassmannian s q)) {N : W → Submodule ℝ (Euclidean q)}
    (hG : ∀ p, plane (G p) = N p) {r : ℝ} (hr : 0 < r) (z : SlabDisk N r) :
    Disk s (Fin q) :=
  ⟨⟨(G z.val.val.1, r⁻¹ • z.val.val.2), by
      apply (memPlane _ _).mp
      rw [hG]
      exact (N _).smul_mem _ z.val.property⟩, by
    change squaredLength (r⁻¹ • z.val.val.2) ≤ 1
    rw [squaredLength_smul, inv_pow, ← div_eq_inv_mul]
    exact (div_le_one (sq_pos_of_pos hr)).mpr z.property⟩

private theorem continuous_slabPayload {W : Type} [TopologicalSpace W] {s q : ℕ}
    {G : C(W, Grassmannian s q)} {N : W → Submodule ℝ (Euclidean q)}
    (hG : ∀ p, plane (G p) = N p) {r : ℝ} (hr : 0 < r) :
    Continuous (slabPayload G hG hr) := by
  have hz : Continuous (fun z : SlabDisk N r => z.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((G.continuous.comp (continuous_fst.comp hz)).prodMk
    ((show Continuous (fun _ : SlabDisk N r => r⁻¹) from continuous_const).smul
      (continuous_snd.comp hz))).subtype_mk _ |>.subtype_mk _

private theorem coordinate_snoc {q : ℕ} (v : Euclidean q) :
    (coordinateMatrix (Fin.castLEEmb (Nat.le_succ q))).val *ᵥ v = Fin.snoc v 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    apply coordinate_mulVec_outside
    rintro ⟨j, hj⟩
    have h := congrArg Fin.val hj
    change j.val = q at h
    omega
  · rw [Fin.snoc_castSucc]
    exact coordinate_mulVec_range (Fin.castLEEmb (Nat.le_succ q)) v j

private theorem plane_pushDisk {s q Q : ℕ} (A : IsometricEmbedding q Q)
    (p : Disk s (Fin q)) (v : Euclidean Q) :
    v ∈ plane (pushDisk A p).val.val.1 ↔
      ∃ w ∈ plane p.val.val.1, v = A.val *ᵥ w := by
  let P := p.val.val.1
  constructor
  · intro hv
    have he := (memPlane _ _).mp hv
    change (A.val * P.val * A.valᵀ) *ᵥ v = v at he
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at he
    exact ⟨P.val *ᵥ (A.valᵀ *ᵥ v), ⟨_, rfl⟩, he.symm⟩
  · rintro ⟨w, hw, rfl⟩
    apply (memPlane _ _).mpr
    change (A.val * P.val * A.valᵀ) *ᵥ (A.val *ᵥ w) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ A.valᵀ,
      A.property, Matrix.one_mulVec, (memPlane _ _).mp hw]

private structure SlabEnd {d s q : ℕ} (E : Embedded d s) {W : Type}
    (hq : d + s = q) (j : W → Euclidean (q + 1)) (N : W → Submodule ℝ (Euclidean (q + 1)))
    (t : I) where
  base : E.carrier → W
  locus : ∀ p, j p (Fin.last q) = t.val ↔ ∃ x, base x = p
  position : ∀ x, j (base x) = Fin.snoc (horizontalCast hq x.val) t.val
  normals : ∀ x v, v ∈ N (base x) ↔
    ∃ w ∈ normalFiber E.manifold Subtype.val x, v = Fin.snoc (horizontalCast hq w) 0

private def slabAdd {W : Type} {q : ℕ} (j : W → Euclidean (q + 1))
    {N : W → Submodule ℝ (Euclidean (q + 1))} (z : FiberTotal N) : Euclidean (q + 1) :=
  j z.val.1 + z.val.2

private def slabPoint {q : ℕ} (v : Euclidean (q + 1)) (hv : v (Fin.last q) ∈ Icc (0 : ℝ) 1) :
    I × Euclidean q :=
  (⟨v (Fin.last q), hv⟩, Fin.init v)

private theorem init_add_snoc {q : ℕ} (x v : Euclidean q) (t : ℝ) :
    Fin.init (Fin.snoc x t + Fin.snoc v 0 : Euclidean (q + 1)) = x + v := by
  funext i
  simp [Fin.init, Pi.add_apply]

private theorem slab_end_collapse {d s : ℕ} {E : Embedded d s} {W : Type} [TopologicalSpace W]
    {j : W → Euclidean (d + s + 1)} {N : W → Submodule ℝ (Euclidean (d + s + 1))} {t : I}
    (e : SlabEnd E rfl j N t) (G : C(W, Grassmannian s (d + s + 1)))
    (hG : ∀ p, plane (G p) = N p) {r L : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hrt : r < (tube E).radius)
    (a : C(SlabDisk N r, I × Euclidean (d + s)))
    (ha : ∀ z, (a z).1.val = slabAdd j z.val (Fin.last (d + s)) ∧
      (a z).2 = Fin.init (slabAdd j z.val))
    (hheight : ∀ z : SlabDisk N r, (a z).1 = t → j z.val.val.1 (Fin.last (d + s)) = t.val)
    (hbound : ∀ z i, |(a z).2 i| < L)
    (U : Set (I × Euclidean (d + s))) (hU : ∀ z : SlabDisk N r,
      squaredLength z.val.val.2 < r ^ 2 → a z ∈ U) :
    ∃ f : CubicalLoop (d + s) (thomStage s), IsEmbeddedCollapse E f ∧
      (∀ x z, a z = (t, cubePoint L x) →
        finiteToUniversalThom s (d + s + 1) (diskClass onSphere (slabPayload G hG hr z)) = f x) ∧
      ∀ x, (t, cubePoint L x) ∉ U → f x = (thomStage s).point := by
  let lift (z : ClosedDisk E r) : SlabDisk N r :=
    ⟨⟨(e.base z.val.val.1, Fin.snoc z.val.val.2 0),
      (e.normals _ _).mpr ⟨_, z.val.property, rfl⟩⟩, by
        change squaredLength (Fin.snoc z.val.val.2 0) ≤ r ^ 2
        simpa only [length_snoc, zero_pow (by decide : 2 ≠ 0), add_zero] using z.property⟩
  have hadd (z : ClosedDisk E r) : a (lift z) = (t, normalAddition E.manifold Subtype.val z.val) := by
    apply Prod.ext
    · apply Subtype.ext
      rw [(ha _).1]
      change (j (e.base z.val.val.1) + Fin.snoc z.val.val.2 0 : Euclidean (d + s + 1)) (Fin.last (d + s)) = t.val
      rw [e.position]
      simp [Pi.add_apply]
    · rw [(ha _).2]
      change Fin.init (j (e.base z.val.val.1) + Fin.snoc z.val.val.2 0) = _
      rw [e.position]
      exact init_add_snoc _ _ _
  let P : Placement E := ⟨tube E, r, hr, hrt, L, hL, fun z hz i => by
    have h := hbound (lift ⟨z, hz⟩) i
    rwa [hadd] at h⟩
  obtain ⟨Ge⟩ := Closed.gaussMapExists E
  let A := inclusionNormalMap Ge
  obtain ⟨f, hf⟩ := Closed.collapseExists P A
  refine ⟨f, ⟨Ge, P, d + s, A, hf⟩, ?_, ?_⟩
  · intro x z hz
    obtain ⟨u, hu⟩ := (e.locus _).mp (hheight z (congrArg Prod.fst hz))
    obtain ⟨v, hv, hvz⟩ := (e.normals u z.val.val.2).mp (hu ▸ z.val.property)
    have hl : squaredLength z.val.val.2 = squaredLength v := by
      rw [hvz, length_snoc]
      simp
    let y : ClosedDisk E r := ⟨⟨(u, v), hv⟩, hl ▸ z.property⟩
    have hy : lift y = z := Subtype.ext (Subtype.ext (Prod.ext hu hvz.symm))
    have hxy : cubePoint L x = normalAddition E.manifold Subtype.val y.val := by
      rw [← hy, hadd] at hz
      exact (congrArg Prod.snd hz).symm
    obtain ⟨p, hp, hpv, hfval⟩ := hf.1 x y.val y.property hxy
    have hfix : (Ge.toContinuousMap u).val *ᵥ v = v :=
      (memPlane _ _).mp ((Ge.plane_eq u).symm ▸ hv)
    change p.val.val.1 = Ge.toContinuousMap u at hp
    change p.val.val.2 = r⁻¹ • ((Ge.toContinuousMap u).val *ᵥ v) at hpv
    rw [hfix] at hpv
    -- The end plane is the leading-coordinate inclusion of the end Gauss plane.
    have hdisk : slabPayload G hG hr z = includeDisk s (d + s) p := by
      rw [includeDisk_eq_pushDisk]
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · change G z.val.val.1 = (pushDisk _ p).val.val.1
        apply projector_ext_of_plane
        ext w
        rw [hG, ← hu, e.normals, plane_pushDisk, hp, Ge.plane_eq]
        simp only [coordinate_snoc, horizontalCast_rfl]
      · change r⁻¹ • z.val.val.2 = _ *ᵥ p.val.val.2
        rw [hpv, Matrix.mulVec_smul, coordinate_snoc, hvz]
        rfl
    rw [hdisk, includeDisk_eq_pushDisk, finiteToUniversal_pushDisk_castLE, hfval]
  · intro x hx
    apply hf.2 x
    rintro ⟨z, hz, hz'⟩
    let w := lift ⟨z, hz.le⟩
    have hw := hU w (by
      change squaredLength (Fin.snoc z.val.2 0) < r ^ 2
      simpa [length_snoc] using hz)
    apply hx
    rwa [hadd, ← hz'] at hw

private theorem compare_ends {d s q : ℕ} {E F : Embedded d s} {W : Type}
    [TopologicalSpace W] [CompactSpace W] (hq : d + s = q)
    {j : W → Euclidean (q + 1)} {N : W → Submodule ℝ (Euclidean (q + 1))}
    (e₀ : SlabEnd E hq j N 0) (e₁ : SlabEnd F hq j N 1)
    (G : C(W, Grassmannian s (q + 1))) (hG : ∀ p, plane (G p) = N p)
    {R : ℝ} (hR : 0 < R) (hRE : R < (tube E).radius) (hRF : R < (tube F).radius)
    (hI : ∀ z : SlabOpenDisk N R, slabAdd j z.val (Fin.last q) ∈ Icc (0 : ℝ) 1)
    (hEmb : IsOpenEmbedding (fun z : SlabOpenDisk N R => slabPoint (slabAdd j z.val) (hI z)))
    (hEnd : ∀ (z : SlabOpenDisk N R) (t : ℝ), t ∈ ({0, 1} : Set ℝ) →
      (slabAdd j z.val (Fin.last q) = t ↔ j z.val.val.1 (Fin.last q) = t)) :
    ∃ (f g : CubicalLoop (d + s) (thomStage s)),
      IsEmbeddedCollapse E f ∧ IsEmbeddedCollapse F g ∧ GenLoop.Homotopic f g := by
  subst q
  -- The closed disk stays inside the larger open tube.
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  have hsq := (sq_lt_sq₀ hr.le hR.le).mpr hrR
  let incl (z : SlabDisk N r) : SlabOpenDisk N R := ⟨z.val, z.property.trans_lt hsq⟩
  let J (z : SlabOpenDisk N R) := slabPoint (slabAdd j z.val) (hI z)
  let a : C(SlabDisk N r, I × Euclidean (d + s)) :=
    ⟨J ∘ incl, hEmb.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have haj : Function.Injective a := fun x y h => Subtype.ext (congrArg (fun z : SlabOpenDisk N R => z.val) (hEmb.injective h))
  have ha (z : SlabDisk N r) :
      (a z).1.val = slabAdd j z.val (Fin.last (d + s)) ∧
      (a z).2 = Fin.init (slabAdd j z.val) := ⟨rfl, rfl⟩
  let V : Set (SlabOpenDisk N R) := {z | squaredLength z.val.val.2 < r ^ 2}
  let U := J '' V
  have hU : IsOpen U := hEmb.isOpenMap _ (isOpen_lt
    (continuous_squaredLength.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_subtype_val))) continuous_const)
  have hUrange : U ⊆ range a := by
    rintro x ⟨z, hz, rfl⟩
    exact ⟨⟨z.val, hz.le⟩, rfl⟩
  have hinside (z : SlabDisk N r) (hz : squaredLength z.val.val.2 < r ^ 2) : a z ∈ U :=
    ⟨incl z, hz, rfl⟩
  let : CompactSpace (SlabDisk N r) := slabDisk_compact G hG hr.le
  let b : C(SlabDisk N r, thomStage s) :=
    ⟨fun z => finiteToUniversalThom s (d + s + 1) (diskClass onSphere (slabPayload G hG hr z)),
      ((continuousThomInclusion s (d + s + 1)).2.comp
        (continuous_finiteDiskClass s (d + s + 1))).comp (continuous_slabPayload hG hr)⟩
  have hb (z : SlabDisk N r) (hz : a z ∉ U) : b z = (thomStage s).point := by
    have he : squaredLength z.val.val.2 = r ^ 2 :=
      z.property.antisymm (le_of_not_gt (fun hv => hz (hinside z hv)))
    apply universalDiskClass_boundary
    change squaredLength (r⁻¹ • z.val.val.2) = 1
    rw [squaredLength_smul, he, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
  obtain ⟨B, hB⟩ := (isCompact_range (continuous_snd.comp a.continuous)).isBounded.subset_closedBall
    (0 : Euclidean (d + s))
  let L := max B 0 + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hbound (z : SlabDisk N r) (i : Fin (d + s)) : |(a z).2 i| < L := by
    have hn : ‖(a z).2‖ ≤ B := by
      simpa only [Metric.mem_closedBall, dist_zero_right, Function.comp_apply] using
        hB (mem_range_self z)
    exact ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (a z).2 i).trans hn).trans_lt
      ((le_max_left B 0).trans_lt (lt_add_one _))
  have hheight (t : I) (ht : t.val ∈ ({0, 1} : Set ℝ))
      (z : SlabDisk N r) (hz : (a z).1 = t) : j z.val.val.1 (Fin.last (d + s)) = t.val :=
    (hEnd (incl z) t.val ht).mp (congrArg Subtype.val hz)
  obtain ⟨f, hf, hf₁, hf₂⟩ := slab_end_collapse e₀ G hG hr hL (hrR.trans hRE) a ha
    (hheight 0 (by simp)) hbound U hinside
  obtain ⟨g, hg, hg₁, hg₂⟩ := slab_end_collapse e₁ G hG hr hL (hrR.trans hRF) a ha
    (hheight 1 (by simp)) hbound U hinside
  refine ⟨f, g, hf, hg, Closed.homotopic_of_slab_disk L a haj U hU hUrange b hb ?_ hf₁ hg₁ hf₂ hg₂⟩
  intro t x hx htx
  obtain ⟨z, hz⟩ := hUrange htx
  obtain ⟨i, hi⟩ := cubePoint_boundary hL hx
  have hi' := hbound z i
  rw [hz, hi] at hi'
  exact (lt_irrefl _ hi')

open SmoothManifolds.CollarData (timeZero)

private def make_end {d n k : ℕ} {E : Embedded d n} {F : Embedded d (n + k)}
    {W : Type} {j : W → Euclidean (d + n + k + 1)} {N : W → Submodule ℝ (Euclidean (d + n + k + 1))}
    (t : I) (p : E.carrier → W)
    (hloc : ∀ y, j y (Fin.last (d + n + k)) = t.val ↔ ∃ x, p x = y)
    (hpos : ∀ x, j (p x) = Fin.snoc (Fin.append x.val (0 : Euclidean k)) t.val)
    (hnorm : ∀ x v, v ∈ N (p x) ↔
      ∃ w : Euclidean (d + n), ∃ b : Euclidean k,
        w ∈ normalFiber E.manifold Subtype.val x ∧ v = Fin.snoc (Fin.append w b) 0)
    (e : JointGeometry.Smooth.Diffeomorph E.manifold F.manifold)
    (he : ∀ x : E.carrier, ∀ i : Fin (d + (n + k)),
      (e.toEquiv x).val i = if hi : i.val < d + n then x.val ⟨i.val, hi⟩ else 0)
    (hN : ∀ (x : E.carrier) (v : Euclidean (d + (n + k))),
      v ∈ normalFiber F.manifold Subtype.val (e.toEquiv x) ↔
        leading (by omega : d + n ≤ d + (n + k)) v ∈ normalFiber E.manifold Subtype.val x) :
    SlabEnd F (Nat.add_assoc d n k).symm j N t := by
  obtain ⟨he', hN'⟩ := padded_end e he hN
  refine ⟨p ∘ e.toEquiv.symm, ?_, ?_, ?_⟩
  · intro y
    rw [hloc]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e.toEquiv x, by simp⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e.toEquiv.symm x, rfl⟩
  · intro x
    obtain ⟨y, rfl⟩ := e.toEquiv.surjective x
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, he'] using hpos y
  · intro x v
    obtain ⟨x, rfl⟩ := e.toEquiv.surjective x
    simp only [Function.comp_apply, Equiv.symm_apply_apply, hnorm]
    constructor
    · rintro ⟨w, b, hw, rfl⟩
      let v : Euclidean (d + (n + k)) := horizontalCast (Nat.add_assoc d n k) (Fin.append w b)
      have hv : horizontalCast (Nat.add_assoc d n k).symm v = Fin.append w b := by
        funext i
        rfl
      exact ⟨v, (hN' _ _).mpr ⟨w, b, hw, hv⟩, by rw [hv]⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨v, b, hv, heq⟩ := (hN' _ _).mp hw
      exact ⟨v, b, hv, by rw [heq]⟩

/-- The slab tube supplies the geometric input for the bordism comparison. -/
theorem bordismInvariance_conditional :
    SlabTube.Specs.neat_normal_diskType → Specs.bordismInvarianceType := by
  intro hTube d n m maps hm hn hm' E F hbord f g hf hg
  let s := max n m
  have hns : n ≤ s := le_max_left _ _
  have hms : m ≤ s := le_max_right _ _
  have hs : tailStart (d : ℤ) ≤ s := hn.trans hns
  obtain ⟨E₀, e₀, f₀, hf₀, hff₀, _⟩ := Closed.stabilizeTo maps hm hn hns E f hf
  obtain ⟨F₀, e₁, g₀, hg₀, hgg₀, _⟩ := Closed.stabilizeTo maps hm hm' hms F g hg
  have hb := hasBordism_changeEnds hbord (onePieceDiffeomorph e₀) (onePieceDiffeomorph e₁)
  obtain ⟨W, τ, kind, S, hc, B, H, k, T, c, ε, j, hB, hT, hj, hε, hε', hI,
    h₀, h₁, hp₀, hp₁, hsm₀, hsm₁⟩ := NeatEnds.neat_bordism_of_embedded_ends E₀ F₀ hb
  let : TopologicalSpace W := τ
  let : CompactSpace W := hc
  let J : SlabTube.Specs.NeatSlab E₀ F₀ S k :=
    ⟨B, hB, H, hsm₀.2.2.1, hsm₁.2.2.1, T, hT, j, hj, c, ε, hε, hε', hI, h₀, h₁, hp₀, hp₁⟩
  obtain ⟨G, hG, δ, hδ, _, hN₀, hN₁, hDisk⟩ := hTube J
  have hsk : s ≤ s + k := Nat.le_add_right _ _
  obtain ⟨E₁, a₀, f₁, hf₁, hff₁, ha₀, haN₀⟩ := stabilizeWithNormals maps hm hs hsk E₀ f₀ hf₀
  obtain ⟨F₁, a₁, g₁, hg₁, hgg₁, ha₁, haN₁⟩ := stabilizeWithNormals maps hm hs hsk F₀ g₀ hg₀
  let N := normalFiber S j
  let p₀ (x : E₀.carrier) : W := (H (.inl x)).val
  let p₁ (x : F₀.carrier) : W := (H (.inr x)).val
  have c₀ (x : E₀.carrier) : (c.toHomeomorph (H (.inl x), timeZero)).val = p₀ x :=
    c.zero_section _
  have c₁ (x : F₀.carrier) : (c.toHomeomorph (H (.inr x), timeZero)).val = p₁ x :=
    c.zero_section _
  have he₀ : SlabEnd E₁ (Nat.add_assoc d s k).symm j N 0 := by
    refine make_end 0 p₀ h₀ (fun x => ?_) (fun x v => ?_) a₀ ha₀ haN₀
    · have h := hp₀ x timeZero hε
      rw [c₀] at h
      exact h
    · have h := hN₀ x timeZero hδ v
      change v ∈ N (c.toHomeomorph (H (.inl x), timeZero)).val ↔ _ at h
      rwa [c₀] at h
  have he₁ : SlabEnd F₁ (Nat.add_assoc d s k).symm j N 1 := by
    refine make_end 1 p₁ h₁ (fun x => ?_) (fun x v => ?_) a₁ ha₁ haN₁
    · have h := hp₁ x timeZero hε
      rw [c₁, show 1 - timeZero.val = (1 : ℝ) by simp [timeZero]] at h
      exact h
    · have h := hN₁ x timeZero hδ v
      change v ∈ N (c.toHomeomorph (H (.inr x), timeZero)).val ↔ _ at h
      rwa [c₁] at h
  let R := min (tube E₁).radius (tube F₁).radius
  have hR : 0 < R := lt_min (tube E₁).positive (tube F₁).positive
  obtain ⟨r, hr, hrR, hz, hop, hend⟩ := hDisk R hR
  obtain ⟨a, b, ha, hb, hab⟩ := compare_ends (Nat.add_assoc d s k).symm
    he₀ he₁ G hG hr (hrR.trans_le (min_le_left _ _)) (hrR.trans_le (min_le_right _ _))
    hz hop hend
  calc
    stableClass maps hn f = stableClass maps hs f₀ := hff₀.symm
    _ = stableClass maps (hs.trans hsk) f₁ := hff₁.symm
    _ = stableClass maps (hs.trans hsk) a :=
      Closed.stableClass_of_homotopic maps _ (Closed.tubeAndNormalIndependence hf₁ ha)
    _ = stableClass maps (hs.trans hsk) b := Closed.stableClass_of_homotopic maps _ hab
    _ = stableClass maps (hs.trans hsk) g₁ :=
      Closed.stableClass_of_homotopic maps _ (Closed.tubeAndNormalIndependence hb hg₁)
    _ = stableClass maps hs g₀ := hgg₁
    _ = stableClass maps hm' g := hgg₀

end

end JointGeometry.PTCollapse.Bordism

theorem _root_.«JointGeometry».«PTCollapse».«Bordism».«bordismInvariance» : _root_.«JointGeometry».«PTCollapse».«Bordism».«Specs».«bordismInvarianceType» :=
  @_root_.«JointGeometry».«PTCollapse».«Bordism».«bordismInvariance_conditional» (@_root_.«JointGeometry».«PTCollapse».«SlabTube».«neat_normal_disk»)
