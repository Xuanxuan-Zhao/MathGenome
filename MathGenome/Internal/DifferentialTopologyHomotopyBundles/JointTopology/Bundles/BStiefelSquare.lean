import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BStiefelSquare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BStiefelConn
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMarkedDisk
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.Stages.Connecting
open JointTopology.Homotopy C1_8.Spec C1_2.Spec HRel.Spec HMarkedDisk.Spec
open P202Specs.Topology P202.Cellular EulerOb CategoryTheory DiskDegree
open scoped unitInterval
open private collapse from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMarkedDisk
open private movePi from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {N j n : ℕ}

/-- In cyclic coordinates it suffices to test the image of one generator. -/
private lemma evenImage {G H : Type} [Group G] [Group H]
    (a : G ≃* Multiplicative ℤ) (b : H ≃* Multiplicative ℤ)
    (f : G →* H) (q : G) (hq : (a q).toAdd = 1)
    (hf : Even (b (f q)).toAdd) (z : G) : ∃ w, f z = w ^ (2 : ℕ) := by
  obtain ⟨k,hk⟩ := hf
  have eq : f q = b.symm (Multiplicative.ofAdd k) ^ (2 : ℕ) := by
    apply b.injective
    rw [pow_two,map_mul,b.apply_symm_apply]
    exact Multiplicative.toAdd.injective hk
  have hz : z = q ^ (a z).toAdd := by
    apply a.injective
    rw [map_zpow]
    apply Multiplicative.toAdd.injective
    simp [hq]
  refine ⟨(b.symm (Multiplicative.ofAdd k)) ^ (a z).toAdd, ?_⟩
  conv => lhs; rw [hz,map_zpow,eq]
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

private lemma higherSquare (m : ℕ) (p : S (m+3)) (g : C(S (m+3),S (m+3)))
    (d : ℤ) (hd : Degree g d) (he : Even d) (z : HigherPi (m+2) _ p) :
    ∃ w, higherInduced (m+1) (show PointedMap _ _ p (g p) from ⟨g,rfl⟩) z = w ^ (2 : ℕ) := by
  obtain ⟨⟨q,hq⟩,h⟩ := EulerOb.higher m p
  obtain ⟨a,ha⟩ := h q hq p
  obtain ⟨b,hb⟩ := h q hq (g p)
  apply evenImage (AddEquiv.toMultiplicativeRight a) (AddEquiv.toMultiplicativeRight b) _ (cubeClass q)
  · have hi : Degree (ContinuousMap.id (S (m+3))) 1 := by
      intro t
      change (B (m+3)).map (𝟙 _) t = _
      rw [CategoryTheory.Functor.map_id,one_smul]
      rfl
    exact Degree.unique (by omega) (ha ⟨ContinuousMap.id _,rfl⟩) hi
  · exact (Degree.unique (by omega) hd (hb ⟨g,rfl⟩)) ▸ he

/-- Rotate the parametrization to start at p. The normalized winding of its
image is the degree of the composite, hence even. -/
private lemma circleSquare (p : S 2) (g : C(S 2,S 2))
    (d : ℤ) (hd : Degree g d) (he : Even d) (z : HigherPi 1 _ p) :
    ∃ w, higherInduced 0 (show PointedMap _ _ p (g p) from ⟨g,rfl⟩) z = w ^ (2 : ℕ) := by
  obtain ⟨e,w,ht,hw,deg⟩ := EulerOb.circle
  let E (x : S 2) := e.trans (Homeomorph.divRight (e x))
  have hE (x : S 2) : E x x = 1 := div_self' _
  let a (x : S 2) := ((movePi 0 (E x) (hE x)).trans (higherPiOneEquiv 1)).trans w
  let R : C(S 2,S 2) := (asContinuous (E p).symm).comp (asContinuous e)
  have hR : R (Loop.positive 0) = p :=
    (E p).symm_apply_eq.mpr ((ht 0).trans (BCircle.Spec.turn.source.trans (hE p).symm))
  let l : Path p p := (Loop.around R).cast hR.symm hR.symm
  let q : CubeMap 1 p := (genLoopEquivOfUnique (Fin 1)).symm l
  have hq (t : I) : genLoopEquivOfUnique (Fin 1) q t = R (Loop.positive t) :=
    congrArg (fun k : Path p p => k t) ((genLoopEquivOfUnique (Fin 1)).apply_symm_apply l)
  have value (x : S 2) (b : CubeMap 1 x) :
      a x (cubeClass b) = w (loopClass (((genLoopEquivOfUnique (Fin 1) b).map
        (E x).continuous).cast (hE x).symm (hE x).symm)) := by
    let f : PointedMap _ _ x (1 : Circle) := ⟨asContinuous (E x),hE x⟩
    exact congrArg (fun k : Path (1 : Circle) 1 => w (loopClass k))
      (P202.Topology.cubeMap_one_loop f b)
  let f : PointedMap _ _ p (g p) := ⟨g,rfl⟩
  refine evenImage (a p) (a (g p)) (higherInduced 0 f) (cubeClass q) ?_ ?_ z
  · rw [value]
    have eq : ((genLoopEquivOfUnique (Fin 1) q).map (E p).continuous).cast
        (hE p).symm (hE p).symm = BCircle.Spec.turn := by
      apply Path.ext
      funext t
      change E p (genLoopEquivOfUnique (Fin 1) q t) = _
      rw [hq]
      exact ((E p).apply_symm_apply _).trans (ht t)
    rw [eq]
    apply Int.cast_injective (α := ℝ)
    rw [hw BCircle.Spec.turn ⟨fun t => t, continuous_subtype_val⟩ (fun _ => rfl) rfl]
    simp
  · change Even (a (g p) (cubeClass (cubeMap f q))).toAdd
    rw [value]
    let b := (asContinuous e).comp (g.comp R)
    have eq : ((genLoopEquivOfUnique (Fin 1) (cubeMap f q)).map (E (g p)).continuous).cast
        (hE (g p)).symm (hE (g p)).symm = BCircle.Spec.normalize (Loop.around b) := by
      rw [P202.Topology.cubeMap_one_loop]
      apply Path.ext
      funext t
      change e (g (genLoopEquivOfUnique (Fin 1) q t)) / e (g p) =
        e (g (R (Loop.positive t))) / e (g (R (Loop.positive 0)))
      rw [hq,hR]
    rw [eq]
    obtain ⟨k,hk⟩ : ∃ k, Degree R k := ⟨_,deg R⟩
    have hc : Degree (g.comp R) (d*k) := by
      intro v
      change (B 2).map (TopCat.ofHom R ≫ TopCat.ofHom g) v = _
      rw [Functor.map_comp,ModuleCat.comp_apply,hd,hk,mul_smul]
    exact (Degree.unique (by decide) hc (deg (g.comp R))) ▸ he.mul_right k

private lemma sphereSquare (p : S (n+2)) (g : C(S (n+2),S (n+2)))
    (d : ℤ) (hd : Degree g d) (he : Even d) (z : HigherPi (n+1) _ p) :
    ∃ w, higherInduced n (show PointedMap _ _ p (g p) from ⟨g,rfl⟩) z = w ^ (2 : ℕ) := by
  cases n with
  | zero => exact circleSquare p g d hd he z
  | succ m => exact higherSquare m p g d hd he z

set_option synthInstance.maxHeartbeats 200000 in
private lemma radialMap (x : V ℝ N (j+1)) (A : DiskSpec.E n →ₗ[ℝ] Ambient ℝ N)
    (h : Spans (drop x) A) :
    ∃ r : C(S n,F drop x), ∀ (v : S n) (y : F drop x),
      Ray (A v.val) (last y.val) → r v = y := by
  let a (v : S n) := A v.val
  have ne (v) : a v ≠ 0 := by
    intro e
    have hz : v.val = 0 := h.1 (e.trans A.map_zero.symm)
    have hv := mem_sphere_zero_iff_norm.mp v.property
    simp [hz] at hv
  let b (v : S n) : UnitComplement (drop x) :=
    ⟨‖a v‖⁻¹ • a v, by simp [norm_smul,ne v], by
      intro i
      rw [inner_smul_right, (h.2 (a v)).mp ⟨v.val,rfl⟩ i,mul_zero]⟩
  have ha : Continuous a := A.continuous_of_finiteDimensional.comp continuous_subtype_val
  have hb : Continuous b :=
    ((ha.norm.inv₀ fun v => norm_ne_zero_iff.mpr (ne v)).smul ha).subtype_mk _
  refine ⟨⟨fun v => (fiberHomeo (drop x)).symm (b v),
    (fiberHomeo (drop x)).symm.continuous.comp hb⟩, ?_⟩
  rintro v y ⟨t,ht,eq⟩
  have ht' : t = ‖a v‖⁻¹ := by
    have hn : t * ‖a v‖ = 1 := by
      rw [← Real.norm_of_nonneg ht.le, ← norm_smul]
      exact (congrArg norm eq).trans (last_mem y.val).1
    exact eq_inv_of_mul_eq_one_left hn
  apply (fiberHomeo (drop x)).symm_apply_eq.mpr
  exact Subtype.ext (ht' ▸ eq : ‖a v‖⁻¹ • a v = last y.val)

/-- Contract the fixed faces inside themselves. At the endpoint the moving top
face is a based cube on the rim, and postcomposition preserves its class. -/
private lemma faceFactor (x : V ℝ N (j+1)) (D : Chart (n+1)) (hd : good D)
    (u : relativeCube (n+1) (F drop x) (pt drop x)) (r : C(S (n+2),F drop x))
    (h : ∀ z, (r z).val = HMarkedDisk.Spec.forget D u (boundaryInclusion _ z)) :
    ∃ (p : S (n+2)) (q : CubeMap (n+1) p) (hp : r p = pt drop x),
      cubeClass (topFace u) =
        higherInduced n (show PointedMap _ _ p (pt drop x) from ⟨r,hp⟩) (cubeClass q) := by
  obtain ⟨L,h0,_,side,bd,h1⟩ := collapse (n+1)
  let p : S (n+2) := ⟨(D 0).val,(hd 0).mpr (.inl (.inr rfl))⟩
  have eval (y : Box (n+1)) (hy : (D y).val ∈ Sphere (n+2)) :
      (r ⟨(D y).val,hy⟩).val = u.val y := by
    rw [h]
    change u.val (D.symm (D y)) = _
    rw [D.symm_apply_apply]
  have hp : r p = pt drop x :=
    Subtype.ext ((eval 0 p.property).trans (u.property.1 0 (.inr rfl)))
  let M : C(I × UnitCube (n+1),S (n+2)) :=
    ⟨fun z => ⟨(D (L ((z.2,1),z.1))).val,
      (hd _).mpr (bd z.1 (z.2,1) (.inr rfl))⟩, by
      apply Continuous.subtype_mk
      fun_prop⟩
  let q : CubeMap (n+1) p :=
    ⟨⟨fun z => M (1,z), M.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun z hz => Subtype.ext (congrArg (fun y => (D y).val) (h1 (z,1) (.inl hz)))⟩
  refine ⟨p,q,hp,?_⟩
  let f : PointedMap _ _ p (pt drop x) := ⟨r,hp⟩
  apply (P202.Topology.higherClassEquality _ _ _ (topFace u) (cubeMap f q)).mpr
  refine ⟨{ toFun := fun z => r (M z)
            continuous_toFun := r.continuous.comp M.continuous
            map_zero_left := ?_
            map_one_left := fun _ => rfl
            prop' := ?_ }⟩
  · intro z
    apply Subtype.ext
    exact (eval _ (M (0,z)).property).trans (congrArg u.val (h0 (z,1)))
  · intro t z hz
    apply Subtype.ext
    exact (eval _ (M (t,z)).property).trans ((u.property.1 _ (side t (z,1) (.inl hz))).trans
      (u.property.1 (z,1) (.inl hz)).symm)

theorem faceSquareTheorem : faceSquareType := by
  rintro N j n x D hd u A d hs ⟨g,hg,h⟩ he
  obtain ⟨r,hr⟩ := radialMap x (A (D 0)) hs
  have rimEq (z : S (n+2)) :
      (r (g z)).val = HMarkedDisk.Spec.forget D u (boundaryInclusion _ z) := by
    have m := (HMarkedDisk.comparison _ D hd _ _ _).1 u
    let y : F drop x := ⟨_,m.2 (show boundaryInclusion _ z ∈ HMarkedDisk.Spec.rim (n+1)
      from z.property)⟩
    exact congrArg Subtype.val (hr (g z) y (h z))
  obtain ⟨p,q,hp,eq⟩ := faceFactor x D hd u (r.comp g) rimEq
  let f : PointedMap _ _ p (g p) := ⟨g,rfl⟩
  let k : PointedMap _ _ (g p) (pt drop x) := ⟨r,hp⟩
  obtain ⟨w,hw⟩ := sphereSquare p g (-d) hg he.neg (cubeClass q)
  refine ⟨higherInduced n k w, eq.trans ?_⟩
  change higherInduced n k (higherInduced n f (cubeClass q)) = _
  rw [← map_pow, ← hw]

end JointTopology.Bundles.Stages.Connecting
