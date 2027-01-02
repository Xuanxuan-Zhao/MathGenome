import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BStiefelConn
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSOFundamental
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BHigherCover
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ClassicalGroups
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BQuaternion
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_6
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Complement
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleK
noncomputable section
namespace IndexGeometry.TOP05.ClassicalGroups
open JointTopology.Bundles.Clutch P202Specs.Topology Matrix
variable {K : Type} [RCLike K] {n : ℕ}

private theorem scalar_one : (!![(1 : K)]) = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp

theorem block_mem (a : U K n) (d : K) (hd : d * star d = 1) :
    block a d ∈ unitaryGroup (Fin (n+1)) K := by
  apply submatrix_equiv_mem_unitary.mpr
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose,
    fromBlocks_multiply]
  have he : (!![d]) * (!![d])ᴴ = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
    exact hd
  rw [he]
  simp only [← star_eq_conjTranspose, a.property.2, conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, fromBlocks_one]

theorem inclusion : inclusionType := by
  intro K _ n
  refine ⟨⟨⟨fun a => ⟨block a 1, block_mem a 1 (by simp)⟩, ?_⟩, ?_⟩, fun _ => rfl⟩
  · apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    simp only [block, submatrix_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
      simp [fromBlocks]
    exact continuous_subtype_val.matrix_elem _ _
    all_goals exact continuous_const
  · apply Subtype.ext
    change block (1 : U K n) 1 = 1
    simp [block, scalar_one, fromBlocks_one]


theorem block_det (a : U K n) (d : K) : (block a d).det = a.val.det * d := by
  rw [block, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_fin_one]
  rfl

theorem det_sign (a : U ℝ n) : a.val.det = 1 ∨ a.val.det = -1 := by
  rw [← sq_eq_one_iff, sq]
  simpa using (Matrix.det_of_mem_unitary a.property).2

theorem joined_det {a b : U ℝ n} (h : Joined a b) : a.val.det = b.val.det := by
  have aux : ∀ u v : U ℝ n, Joined u v → u.val.det = -1 → v.val.det = 1 → False := by
    intro u v huv hu hv
    have hc : Continuous (fun a : U ℝ n => a.val.det) := continuous_subtype_val.matrix_det
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ 1 by exact zero_le_one)
      (hc.comp huv.somePath.continuous).continuousOn (show (0 : ℝ) ∈ Set.Icc
        (huv.somePath 0).val.det (huv.somePath 1).val.det by simp [hu,hv])
    change (huv.somePath t).val.det = 0 at ht
    exact (Matrix.UnitaryGroup.det_isUnit _).ne_zero ht
  rcases det_sign a with ha | ha <;> rcases det_sign b with hb | hb
  · exact ha.trans hb.symm
  · exact (aux b a h.symm hb ha).elim
  · exact (aux a b h ha hb).elim
  · exact ha.trans hb.symm

open Submodule
private abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
private def mat : (V n ≃ₗᵢ[ℝ] V n) ≃* U ℝ n :=
  Unitary.linearIsometryEquiv.symm.trans
    (Unitary.mapEquiv ⟨Matrix.toEuclideanCLM.symm.toMulEquiv, (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm.map_star'⟩).toMulEquiv

private def reflMat (v : V n) := mat (ℝ ∙ v)ᗮ.reflection

private theorem refl_cont :
    Continuous (fun v : {v : V n // v ≠ 0} => reflMat v.val) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  change Continuous (fun v : {v : V n // v ≠ 0} =>
    LinearMap.toMatrixOrthonormal e (ℝ ∙ v.val)ᗮ.reflection.toLinearMap i j)
  simp only [LinearMap.toMatrixOrthonormal_apply_apply]
  change Continuous (fun v : {v : V n // v ≠ 0} => inner ℝ (e i) ((ℝ ∙ v.val)ᗮ.reflection (e j)))
  simp only [
    reflection_orthogonal_apply, reflection_singleton_apply, RCLike.ofReal_real_eq_id, id_eq]
  fun_prop (disch := simp)

private theorem two_paths (hn : 1 < n) (w : V n) (hw : w ≠ 0) (a : U ℝ n) :
    Joined a 1 ∨ Joined a (reflMat w) := by
  obtain ⟨l, hlen, hl⟩ := (mat.symm a).reflections_generate_dim
  rw [← mat.apply_symm_apply a, hl]
  clear hl hlen
  induction l with
  | nil => left; simp; exact Joined.refl _
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    by_cases hv : v = 0
    · have e : (ℝ ∙ v)ᗮ.reflection = 1 := by
        apply LinearIsometryEquiv.ext
        intro x
        exact (reflection_eq_self_iff x).mpr (by simp [hv])
      rw [e, map_one, one_mul]
      exact ih
    have hc := isPathConnected_compl_singleton_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (show 1 < Module.finrank ℝ (V n) by simpa [V])) (0 : V n)
    have h : Joined (reflMat v) (reflMat w) :=
      (hc.joinedIn v hv w hw).joined_subtype.map refl_cont
    rcases ih with h'|h'
    · right
      simpa only [mul_one] using! h.mul h'
    · left
      have he : reflMat w * reflMat w = 1 := by
        rw [reflMat, ← map_mul, reflection_mul_reflection, map_one]
      simpa only [he] using! h.mul h'

theorem components : componentsType := by
  intro n hn
  obtain _ | n := n
  · omega
  let neg : U ℝ (n+1) := ⟨block 1 (-1), block_mem 1 _ (by simp)⟩
  have hneg : neg.val.det = -1 := by simp [neg, block_det]
  refine ⟨fun a b => ⟨joined_det, fun h => ?_⟩, det_sign, neg, hneg⟩
  by_cases hn' : n = 0
  · subst n
    have e : a = b := by
      apply Subtype.ext
      ext i j
      fin_cases i
      fin_cases j
      simpa [det_fin_one] using h
    exact e ▸ Joined.refl _
  let w : V (n+1) := EuclideanSpace.single 0 1
  have hw : w ≠ 0 := by simp [w]
  have htwo := two_paths (show 1 < n+1 by omega) w hw
  have hdet : (reflMat w).val.det = -1 := by
    rcases htwo neg with e|e
    · have := joined_det e
      norm_num [hneg] at this
    · exact (joined_det e).symm.trans hneg
  rcases htwo a with ha|ha <;> rcases htwo b with hb|hb
  · exact ha.trans hb.symm
  · rw [joined_det ha, joined_det hb, hdet] at h; norm_num at h
  · rw [joined_det ha, joined_det hb, hdet] at h; norm_num at h
  · exact ha.trans hb.symm

theorem block_mul (a b : U K n) (x y : K) :
    block a x * block b y = block (a*b) (x*y) := by
  have h : (!![x]) * (!![y]) = (!![x*y]) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
  unfold block
  rw [submatrix_mul_equiv, fromBlocks_multiply, h]
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
  rfl

theorem block_conj (a : U ℝ n) (c : U ℝ (n+1)) (d : ℝ) (hc : c.val = block a d)
    (i : Inc ℝ n) (hi : Standard i) (x : U ℝ n) :
    c⁻¹ * i.map x * c = i.map (a⁻¹ * x * a) := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Subtype.ext
  change (i.map x).val * c.val = c.val * (i.map _).val
  rw [hc, hi, hi, block_mul, block_mul, one_mul, mul_one]
  group

theorem reflection : reflectionType := by
  intro n a
  let d := a.val.det⁻¹
  have hd : d * star d = 1 := by
    rcases det_sign a with h|h <;> simp [d,h]
  let c : U ℝ (n+1) := ⟨block a d, block_mem a d hd⟩
  have hc : Joined 1 c := by
    apply ((components (n+1) (by omega)).1 1 c).mpr
    change (1 : Matrix (Fin (n+1)) _ ℝ).det = (block a d).det
    rw [block_det, det_one, mul_inv_cancel₀ (Matrix.UnitaryGroup.det_isUnit a).ne_zero]
  refine ⟨c, rfl, hc, ?_⟩
  intro i hi r b g
  let p := hc.somePath
  refine ⟨{ toFun := fun z => (p z.1)⁻¹ * i.map (g.map z.2) * p z.1
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro x
    simp only [p, Path.source, inv_one, one_mul, mul_one]
    rfl
  · intro x
    simp only [p, Path.target]
    exact block_conj a c d rfl i hi _
  · rintro t x (rfl : x = b)
    change (p t)⁻¹ * i.map (g.map x) * p t = i.map (g.map x)
    rw [g.point, i.point, mul_one, inv_mul_cancel]

open Specs.Geo0702.Core.Principal
section
variable {G E F : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace E] [TopologicalSpace F] {r : ℕ} {b : Rim (r+1)}
  {B : PrincipalBundle G (Sphere (r+1)) E} {D : PrincipalBundle G (Sphere (r+1)) F}
  {p : E} {q : F} {g h : Transition b G}

private theorem orbit_criterion {X : Type} {L : Transition b G → X}
    {A : X → PathComponents G → X} (o : Orbits L A) (hg : Presents B p g.map b)
    (hh : Presents D q h.map b) :
    Nonempty (PrincipalIso D B) ↔ ∃ a : G, Nonempty (((conjMap a).comp g).BasedHomotopy h) := by
  obtain ⟨_, he, ha, _, _, ho⟩ := o
  rw [ho B D p q g h hg hh]
  constructor
  · rintro ⟨a,ha'⟩
    obtain ⟨u,rfl⟩ := ZerothHomotopy.mk_surjective a
    exact ⟨u, (he _ _).mp ((ha g u).trans ha'.symm)⟩
  · rintro ⟨a,h'⟩
    exact ⟨_, ((he _ _).mpr h').symm.trans (ha g a)⟩

theorem unframed_criterion (hg : Presents B p g.map b) (hh : Presents D q h.map b) :
    Nonempty (PrincipalIso D B) ↔ ∃ a : G, Nonempty (((conjMap a).comp g).BasedHomotopy h) := by
  cases r with
  | zero =>
    obtain ⟨_,_,_,o⟩ := circle b G
    exact orbit_criterion o hg hh
  | succ k =>
    obtain ⟨_,_,_,_,_,_,_,_,o⟩ := higher k b G
    exact orbit_criterion o hg hh
end

theorem stable_unframed {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {r : ℕ} {b : Rim (r+1)}
    {B : PrincipalBundle (U ℝ n) (Sphere (r+1)) E}
    {D : PrincipalBundle (U ℝ n) (Sphere (r+1)) F}
    {p : E} {q : F} {g h : T ℝ b n}
    (hg : Presents B p g.map b) (hh : Presents D q h.map b)
    (e : Nonempty (PrincipalIso D B)) (i : Inc ℝ n) (hi : Standard i) :
    Nonempty ((i.comp g).BasedHomotopy (i.comp h)) := by
  obtain ⟨a,ha⟩ := (unframed_criterion hg hh).mp e
  obtain ⟨_,_,_,H⟩ := reflection n a
  exact ContinuousMap.HomotopicRel.trans (H i hi _ b g)
    (ContinuousMap.HomotopicRel.comp_continuousMap ha i.map)

open Specs.GeoEleven.MatrixModels Specs.GeoEleven.QuaternionAction
open scoped Matrix.Norms.Operator

def rotationHomeo (n : ℕ) : ↥(SOValue n) ≃ₜ SU ℝ n where
  toFun a := ⟨⟨a.val.val, by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    exact ((GeoEleven.MatrixModels.mem_SO a.val).mp a.property).1⟩,
    ((GeoEleven.MatrixModels.mem_SO a.val).mp a.property).2⟩
  invFun a := ⟨⟨a.val.val, star a.val.val, a.val.property.2, a.val.property.1⟩, by
    apply (GeoEleven.MatrixModels.mem_SO _).mpr
    refine ⟨?_, a.property⟩
    change a.val.valᵀ * a.val.val = 1
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact a.val.property.1⟩
  left_inv _ := Subtype.ext (Units.ext rfl)
  right_inv _ := rfl
  continuous_toFun := ((GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding
    (SOValue n)).continuous.subtype_mk _).subtype_mk _
  continuous_invFun := (GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding
    (SOValue n)).continuous_iff.mpr (continuous_subtype_val.comp continuous_subtype_val)

set_option maxHeartbeats 800000 in
theorem cover : coverType := by
  obtain ⟨_,_,_,_,_,p,_,hv,_,hc,hs,hk,_⟩ :=
    JointTopology.Bundles.BQuaternion.quaternionCover
  let e := rotationHomeo 3
  refine ⟨⟨e ∘ p, e.continuous.comp hc.continuous⟩, hc.homeomorph_comp e,
    e.surjective.comp hs, ?_, ?_⟩
  · intro a b
    change e (p a) = e (p b) ↔ _
    rw [e.injective.eq_iff, ← inv_mul_eq_one, ← map_inv, ← map_mul, hk]
    change a.val⁻¹ * b.val = 1 ∨ a.val⁻¹ * b.val = -1 ↔ _
    rw [inv_mul_eq_iff_eq_mul₀, inv_mul_eq_iff_eq_mul₀]
    · simp only [mul_one, mul_neg, eq_comm (a := b.val) (b := a.val)]
      exact or_congr Iff.rfl (by constructor <;> intro h <;> rw [h, neg_neg])
    all_goals exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp a.property]; norm_num)
  · intro a v
    have eq : imaginaryCoordinates (imag v) = v := by
      funext i
      fin_cases i <;> rfl
    have h := hv a (imag v) rfl
    rw [eq] at h
    exact h

open JointTopology.Bundles JointTopology.Bundles.Rotations JointTopology.Homotopy
open private project fiberEquiv bundle serreOfBundle embed from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSOFundamental

private theorem piTwo_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y)
    (hx : Subsingleton (HigherPi 2 X x)) : Subsingleton (HigherPi 2 Y y) := by
  subst y
  let f : PointedMap X Y x (e x) := ⟨⟨e,e.continuous⟩,rfl⟩
  let g : PointedMap Y X (e x) x := ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_apply x⟩
  have hr : f.comp g = PointedMap.id (e x) := by
    have ext : ∀ u v : PointedMap Y Y (e x) (e x), u.map = v.map → u = v := by
      rintro ⟨_,_⟩ ⟨_,_⟩ h
      congr
    exact ext _ _ (ContinuousMap.ext e.apply_symm_apply)
  have H := P202.Topology.higherInduced_comp 1 g f
  rw [hr,P202.Topology.higherInduced_id] at H
  have surj : Function.Surjective (higherInduced 1 f) :=
    fun z => ⟨_, DFunLike.congr_fun H.symm z⟩
  exact surj.subsingleton

set_option maxHeartbeats 800000 in
theorem rotation_piTwo (n : ℕ) (hn : 3 ≤ n) : Subsingleton (HigherPi 2 (Rot n) 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨_,_,_,_,_,p,_,_,_,hc,hs,_,_⟩ := BQuaternion.quaternionCover
    let f : PointedMap SpOne (Rot 3) 1 1 := ⟨⟨p,hc.continuous⟩,map_one p⟩
    have hf : P202Specs.Topology.Covering f.map :=
      (P202.Topology.coveringBridge _ _ _).mpr ⟨hc,hs⟩
    obtain ⟨_,_,_,_,hv⟩ := HSphereConn.sphere 3 (by omega)
    let e := Specs.GeoEleven.SU2Sphere.unitQuaternionSphereValue
    have h : Subsingleton (HigherPi 2 SpOne 1) :=
      piTwo_homeo e.symm (e.symm_apply_apply 1) (hv 1 (by omega) _)
    exact (BHigherCover.higher f hf 0).2.subsingleton
  | succ n hn ih =>
    obtain ⟨P,h,hP⟩ := bundle hn
    have hp : C1_5.Spec.IsSerreFibration (project n) := by
      rw [show project n = (⟨P.proj,P.continuous_proj⟩ : C(Rot (n+1),Base n)) from
        ContinuousMap.ext (congrFun h.symm)]
      exact serreOfBundle hP
    obtain ⟨_,_,_,_,hv⟩ := HSphereConn.sphere n (by omega)
    obtain ⟨L,_,_,_,_,_,_,hran,_,_,_,_⟩ := C1_8.sequence _ hp 1
    have hf := piTwo_homeo (fiberEquiv n)
      (show fiberEquiv n 1 = C1_8.Spec.pt (project n) 1 from Subtype.ext (map_one (embed n))) ih
    have surj : Function.Surjective
        (higherInduced 1 (C1_4.Spec.incl (C1_8.Spec.pt (project n) 1))) :=
      fun a => (hran 1 a).2 ((hv 1 (by omega) _).elim _ _)
    exact surj.subsingleton

open private rimHomeo from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_6

private theorem special_values {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (f : C(X,U ℝ n)) (b : X) (hb : f b = 1) (x : X) : (f x).val.det = 1 := by
  have h := joined_det ((PathConnectedSpace.joined x b).map f.continuous)
  simpa [hb] using h

private noncomputable def rotMap (n : ℕ) : PointedMap (Rot n) (U ℝ n) 1 1 :=
  ⟨⟨fun a => (rotationHomeo n a).val, continuous_subtype_val.comp (rotationHomeo n).continuous⟩,rfl⟩

private theorem rotMap_inj : Function.Injective (rotMap n).map :=
  Subtype.val_injective.comp (rotationHomeo n).injective

private theorem liftSpecial {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (f : C(X,U ℝ n)) (b : X) (hb : f b = 1) :
    ∃ k : C(X, Rot n), ∀ x, (rotMap n).map (k x) = f x := by
  let s : C(X,SU ℝ n) :=
    ⟨fun x => ⟨f x,special_values f b hb x⟩, f.continuous.subtype_mk _⟩
  refine ⟨⟨_, (rotationHomeo n).symm.continuous.comp s.continuous⟩, fun x => ?_⟩
  exact congrArg Subtype.val ((rotationHomeo n).apply_symm_apply (s x))

theorem transitionClasses (r : ℕ) (b : Rim (r+2)) (n : ℕ) :
    ∃ L : T ℝ b n → HigherPi (r+1) (Rot n) 1,
      Function.Surjective L ∧ ∀ g h, L g = L h ↔ Nonempty (g.BasedHomotopy h) := by
  obtain ⟨_,_,_,hc,_⟩ := HSphereConn.sphere (r+1) (by omega)
  have : PathConnectedSpace (P202.Cellular.Sphere (r+2)) := hc (by omega)
  have : PathConnectedSpace (Rim (r+2)) := (rimHomeo _).pathConnectedSpace
  have lift (g : T ℝ b n) : ∃ k : Transition b (Rot n), (rotMap n).map.comp k.map = g.map := by
    obtain ⟨k,hk⟩ := liftSpecial g.map b g.point
    exact ⟨⟨k,rotMap_inj ((hk b).trans g.point)⟩,ContinuousMap.ext hk⟩
  choose k hk using lift
  obtain ⟨_,F,_,_,_,_,_,_,surj,eq,_⟩ := higher r b (Rot n)
  refine ⟨fun g => cubeClass (F (k g)), ?_, ?_⟩
  · intro x
    obtain ⟨z,rfl⟩ := surj x
    have he : k ((rotMap n).comp z) = z := by
      have ext : ∀ u v : Transition b (Rot n), u.map = v.map → u = v := by
        rintro ⟨_,_⟩ ⟨_,_⟩ h
        congr
      apply ext
      exact ContinuousMap.ext fun t => rotMap_inj (DFunLike.congr_fun (hk ((rotMap n).comp z)) t)
    exact ⟨_,congrArg (fun u => cubeClass (F u)) he⟩
  · intro g h
    rw [eq]
    constructor
    · intro H
      have ht := ContinuousMap.HomotopicRel.comp_continuousMap H (rotMap n).map
      rw [hk,hk] at ht
      exact ht
    · rintro ⟨H⟩
      have : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
        ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0,le_rfl,zero_le_one⟩)
      obtain ⟨l,hl⟩ := liftSpecial H.toContinuousMap (0,b)
        ((H.map_zero_left b).trans g.point)
      refine ⟨{ toFun := l
                continuous_toFun := l.continuous
                map_zero_left := fun x => rotMap_inj ?_
                map_one_left := fun x => rotMap_inj ?_
                prop' := ?_ }⟩
      · exact (hl _).trans ((H.map_zero_left x).trans (DFunLike.congr_fun (hk g) x).symm)
      · exact (hl _).trans ((H.map_one_left x).trans (DFunLike.congr_fun (hk h) x).symm)
      · intro t x hx
        exact rotMap_inj ((hl (t,x)).trans ((H.prop' t x hx).trans
          (DFunLike.congr_fun (hk g) x).symm))

private def trivialT {r : ℕ} {b : Rim r} : T ℝ b n := ⟨1,rfl⟩

private theorem product_cancel {r : ℕ} {b : Rim r} (g h : T ℝ b n) :
    Nonempty ((product g h).BasedHomotopy g) ↔ Nonempty (h.BasedHomotopy trivialT) := by
  constructor
  · rintro ⟨H⟩
    refine ⟨{ toFun := fun z => (g.map z.2)⁻¹ * H z
              continuous_toFun := by fun_prop
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro x
      exact (congrArg ((g.map x)⁻¹ * ·) (H.map_zero_left x)).trans (inv_mul_cancel_left _ _)
    · intro x
      exact (congrArg ((g.map x)⁻¹ * ·) (H.map_one_left x)).trans (inv_mul_cancel _)
    · intro t x hx
      change (g.map x)⁻¹ * H (t,x) = h.map x
      rw [show H (t,x) = (product g h).map x from H.prop' t x hx]
      exact inv_mul_cancel_left _ _
  · rintro ⟨H⟩
    refine ⟨{ toFun := fun z => g.map z.2 * H z
              continuous_toFun := by fun_prop
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro x
      exact congrArg (g.map x * ·) (H.map_zero_left x)
    · intro x
      exact (congrArg (g.map x * ·) (H.map_one_left x)).trans (mul_one _)
    · intro t x hx
      exact congrArg (g.map x * ·) (H.prop' t x hx)

private theorem two_rule : ∀ a b c d : ZMod 2,
    (a = b ↔ c = d) → a - d = (b - d) + (c - d) := by decide

theorem low : lowType := by
  intro n hn
  constructor
  · intro b
    obtain ⟨L,surj,eq⟩ := transitionClasses 0 b n
    obtain ⟨_,⟨e⟩⟩ := Rotations.fundamental n hn
    let f := ((higherPiOneEquiv (1 : Rot n)).trans e).toEquiv.trans
      (Multiplicative.toAdd : Multiplicative (ZMod 2) ≃ ZMod 2)
    let u := f (L trivialT)
    refine ⟨fun g => f (L g) - u, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨g,hg⟩ := f.surjective.comp surj (x + u)
      exact ⟨g,(congrArg (· - u) hg).trans (add_sub_cancel_right _ _)⟩
    · intro g h
      apply two_rule
      unfold u
      rw [f.injective.eq_iff,f.injective.eq_iff,eq,eq,product_cancel]
    · intro g h
      rw [sub_left_inj,f.injective.eq_iff,eq]
  · intro b g h
    obtain ⟨L,_,eq⟩ := transitionClasses 1 b n
    exact (eq g h).mp ((rotation_piTwo n hn).elim _ _)

open private pullCube pull_surjective pull_homotopy from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_1
open C1_8.Spec C1_4.Spec
section Stability
variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
    {x : X} {y : Y} (i : PointedMap X Y x y)

private theorem positive_range (r d : ℕ) (b : Rim (r+2))
    (hs : r+1 < d → Function.Surjective (higherInduced r i))
    (hi : r+2 < d → Function.Injective (higherInduced r i)) :
    (r+1 < d → ∀ h : PointedMap _ Y b y, ∃ g : PointedMap _ X b x,
      Nonempty ((i.comp g).BasedHomotopy h)) ∧
    (r+2 < d → ∀ g h : PointedMap _ X b x,
      Nonempty ((i.comp g).BasedHomotopy (i.comp h)) → Nonempty (g.BasedHomotopy h)) := by
  obtain ⟨q,_,_,hq,hb,hf,_⟩ := higher r b (U ℝ 1)
  have eq {Z : Type} [TopologicalSpace Z] {z : Z} (g h : PointedMap _ Z b z) :
      cubeClass (pullCube hb g) = cubeClass (pullCube hb h) ↔ Nonempty (g.BasedHomotopy h) :=
    (P202.Topology.higherClassEquality _ _ _ _ _).trans (pull_homotopy hq hb hf g h)
  constructor
  · intro hd h
    obtain ⟨v,hv⟩ := hs hd (cubeClass (pullCube hb h))
    obtain ⟨g,rfl⟩ := P202.Topology.cubeClass_surjective.comp (pull_surjective hq hb hf) v
    exact ⟨g,(eq _ _).mp hv⟩
  · intro hd g h H
    exact (eq _ _).mp (hi hd ((eq _ _).mpr H))

private theorem zero_range (d : ℕ) (b : Rim 1)
    (hs : 0 < d → ∀ z, ∃ w, Joined (i.map w) z)
    (hi : 1 < d → ∀ w z, Joined (i.map w) (i.map z) → Joined w z) :
    (0 < d → ∀ h : PointedMap _ Y b y, ∃ g : PointedMap _ X b x,
      Nonempty ((i.comp g).BasedHomotopy h)) ∧
    (1 < d → ∀ g h : PointedMap _ X b x,
      Nonempty ((i.comp g).BasedHomotopy (i.comp h)) → Nonempty (g.BasedHomotopy h)) := by
  classical
  obtain ⟨c,hc,all,_⟩ := circle b (U ℝ 1)
  have : Finite (Rim 1) := Finite.of_surjective (fun j : Bool => if j then b else c)
    (fun z => (all z).elim (fun h => ⟨true,h.symm⟩) (fun h => ⟨false,h.symm⟩))
  have : DiscreteTopology (Rim 1) := inferInstance
  have lift {Z : Type} [TopologicalSpace Z] {z : Z} (g h : PointedMap _ Z b z)
      (H : Joined (g.map c) (h.map c)) : Nonempty (g.BasedHomotopy h) := by
    let p := H.somePath
    refine ⟨{ toFun := fun a => if a.2 = b then z else p a.1
              continuous_toFun := ?_
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · exact continuous_const.if (by
        rw [show {a : unitInterval × Rim 1 | a.2 = b} = Prod.snd ⁻¹' {b} from rfl,
          (IsClopen.preimage (isClopen_discrete _) continuous_snd).frontier_eq]
        simp) (p.continuous.comp continuous_fst)
    · intro a
      rcases all a with rfl|rfl <;> simp [p,hc,g.point]
    · intro a
      rcases all a with rfl|rfl <;> simp [p,hc,h.point]
    · intro t a ha
      obtain rfl : a = b := ha
      simp [g.point]
  constructor
  · intro hd h
    obtain ⟨w,hw⟩ := hs hd (h.map c)
    let g : PointedMap _ X b x := ⟨⟨fun a => if a = b then x else w,
      continuous_of_discreteTopology⟩,by simp⟩
    refine ⟨g,lift _ _ ?_⟩
    change Joined (i.map (if c = b then x else w)) _
    rwa [ite_eq_right hc]
  · rintro hd g h ⟨H⟩
    exact lift g h (hi hd _ _ ⟨H.evalAt c⟩)

theorem fiber_stable_range [CompactlyGeneratedSpace Y] [CompactlyGeneratedSpace B]
    (p : C(Y,B)) (hp : C1_5.Spec.IsSerreFibration p) (y : Y)
    (d : ℕ) (hb : HSphereConn.Spec.ConnectedBelow d B) :
    StableRange (incl (pt p y)) d := by
  intro j b
  obtain ⟨L,_,_,_,_,_,hker,hran,_,_,_,hcomp⟩ := C1_8.sequence p hp y
  cases j with
  | succ r =>
    apply positive_range
    · intro hd a
      exact (hran r a).mpr ((hb.2.2 r hd _).elim _ _)
    · intro hd
      apply (injective_iff_map_eq_one _).mpr
      intro a ha
      obtain ⟨v,hv⟩ := (hker r a).mpr ha
      obtain ⟨w,hw⟩ := (hker r 1).mpr (map_one _)
      exact hv.symm.trans ((congrArg _ ((hb.2.2 (r+1) hd _).elim v w)).trans hw)
  | zero =>
    apply zero_range
    · intro hd z
      have hc := (pathConnectedSpace_iff_zerothHomotopy.mp (hb.2.1 hd)).2
      obtain ⟨a,ha⟩ := (hcomp (ZerothHomotopy.mk z)).mpr (hc.elim _ _)
      obtain ⟨w,rfl⟩ := ZerothHomotopy.mk_surjective a
      exact ⟨w,Quotient.exact ha⟩
    · intro hd w z hz
      obtain ⟨M,_,_,_,_,_,_,_,_,_,hk,_⟩ := C1_8.sequence p hp w.val
      let z' : F p w.val := ⟨z.val,z.property.trans w.property.symm⟩
      obtain ⟨a,ha⟩ := (hk (ZerothHomotopy.mk z')).mpr (Quotient.sound hz.symm)
      obtain ⟨c,hc⟩ := (hk (ZerothHomotopy.mk (pt p w.val))).mpr rfl
      have he := hc.symm.trans ((congrArg _ ((hb.2.2 0 hd _).elim c a)).trans ha)
      let f : F p w.val → F p y := fun t => ⟨t.val,t.property.trans w.property⟩
      have cf : Continuous f := continuous_subtype_val.subtype_mk _
      exact (show Joined (pt p w.val) z' from Quotient.exact he).map cf

theorem stable_of_fiber [CompactlyGeneratedSpace Y] [CompactlyGeneratedSpace B]
    (p : C(Y,B)) (hp : C1_5.Spec.IsSerreFibration p)
    (d : ℕ) (hb : HSphereConn.Spec.ConnectedBelow d B)
    (e : X ≃ₜ F p y) (he : ∀ z, (e z).val = i.map z) : StableRange i d := by
  have he' : e x = pt p y := Subtype.ext ((he x).trans i.point)
  let u : PointedMap X _ x (pt p y) := ⟨⟨e,e.continuous⟩,he'⟩
  let v : PointedMap _ X (pt p y) x :=
    ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr he'.symm⟩
  have aux {r : ℕ} {b : Rim r} (g : PointedMap _ X b x) :
      ((incl (pt p y)).comp (u.comp g)).map = (i.comp g).map :=
    ContinuousMap.ext fun t => he _
  have back {r : ℕ} {b : Rim r} (g : PointedMap _ X b x) :
      v.map.comp (u.comp g).map = g.map := ContinuousMap.ext fun t => e.symm_apply_apply _
  intro j b
  obtain ⟨hs,hi⟩ := fiber_stable_range p hp y d hb j b
  constructor
  · intro hj h
    obtain ⟨g,hg⟩ := hs hj h
    refine ⟨v.comp g, ?_⟩
    have eq : (i.comp (v.comp g)).map = ((incl (pt p y)).comp g).map := by
      apply ContinuousMap.ext
      intro t
      exact (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply (g.map t)))
    change ContinuousMap.HomotopicRel _ _ _
    rw [eq]
    exact hg
  · intro hj g h H
    have ht : Nonempty (((incl (pt p y)).comp (u.comp g)).BasedHomotopy
        ((incl (pt p y)).comp (u.comp h))) := by
      unfold PointedMap.BasedHomotopy
      rw [aux,aux]
      exact H
    have h' := ContinuousMap.HomotopicRel.comp_continuousMap (hi hj _ _ ht) v.map
    rw [back,back] at h'
    exact h'
end Stability

section Columns
open scoped ComplexConjugate
private abbrev A (K : Type) [RCLike K] (m : ℕ) := EuclideanSpace K (Fin m)
private def pole (K : Type) [RCLike K] (n : ℕ) : A K (n+1) :=
  EuclideanSpace.single (Fin.last n) 1

private theorem pole_norm : ‖pole K n‖ = 1 := by simp [pole]

private def column (K : Type) [RCLike K] (n : ℕ) :
    C(U K (n+1), ↥(Column K n)) where
  toFun a := ⟨WithLp.toLp 2 (fun i => a.val i (Fin.last n)), by
    rw [mem_sphere_zero_iff_norm]
    suffices ∀ v : A K (n+1), inner K v v = 1 → ‖v‖ = 1 by
      apply this
      have ht := congrArg (fun M : Matrix (Fin (n+1)) _ K => M (Fin.last n) (Fin.last n))
        (mem_unitaryGroup_iff'.mp a.property)
      simp only [PiLp.inner_apply, RCLike.inner_apply]
      simpa [Matrix.mul_apply,star_eq_conjTranspose, mul_comm] using ht
    intro v hv
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at hv
    have hv' : ‖v‖ ^ 2 = 1 := RCLike.ofReal_injective (K := K) (hv.trans RCLike.ofReal_one.symm)
    nlinarith [norm_nonneg v]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (PiLp.continuous_toLp 2 _).comp ?_
    exact continuous_pi fun i => continuous_subtype_val.matrix_elem _ _

private theorem col_apply (a : U K (n+1)) (i : Fin (n+1)) :
    (column K n a).val i = a.val i (Fin.last n) := rfl

private theorem col_mul (a b : U K (n+1)) :
    (column K n (a*b)).val.ofLp = a.val.mulVec (column K n b).val.ofLp := rfl

private theorem col_fiber (a : U K (n+1)) :
    column K n a = column K n 1 ↔ ∃ b : U K n, a.val = block b 1 := by
  have ap (g : U K (n+1)) (j) : (column K n g).val j = g.val j (Fin.last n) :=
    col_apply g j
  constructor
  · intro h
    have hi : column K n a⁻¹ = column K n 1 := by
      apply Subtype.ext
      calc
        _ = (column K n (a⁻¹ * 1)).val := by rw [mul_one]
        _ = (column K n (a⁻¹ * a)).val := by apply WithLp.ofLp_injective; rw [col_mul,col_mul,h]
        _ = _ := by rw [inv_mul_cancel]
    have row (j : Fin n) : a.val (Fin.last n) j.castSucc = 0 := by
      have ht := congrArg (fun z : ↥(Column K n) => z.val j.castSucc) hi
      change (column K n a⁻¹).val j.castSucc = (column K n 1).val j.castSucc at ht
      rw [ap,ap] at ht
      change star (a.val (Fin.last n) j.castSucc) = (1 : Matrix (Fin (n+1)) _ K) _ _ at ht
      simpa [Matrix.one_apply] using ht
    have col (j : Fin (n+1)) : a.val j (Fin.last n) =
        (1 : Matrix (Fin (n+1)) _ K) j (Fin.last n) := by rw [← ap,h,ap]; rfl
    let B := a.val.submatrix Fin.castSucc Fin.castSucc
    have unit : B ∈ U K n := by
      rw [mem_unitaryGroup_iff',star_eq_conjTranspose]
      ext i j
      have ht := congrArg (fun M : Matrix (Fin (n+1)) _ K => M i.castSucc j.castSucc)
        (mem_unitaryGroup_iff'.mp a.property)
      simpa [B,Matrix.mul_apply,Fin.sum_univ_castSucc,star_eq_conjTranspose,row,Matrix.one_apply]
        using ht
    refine ⟨⟨B,unit⟩,?_⟩
    ext i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp [block, B, col, row]
  · rintro ⟨b,h⟩
    apply Subtype.ext
    ext j
    rw [ap,ap,h]
    cases j using Fin.lastCases <;> simp [block]

open JointTopology.Bundles.Stages
private theorem col_sections (v : ↥(Column K n)) :
    ∃ V : Set ↥(Column K n), IsOpen V ∧ v ∈ V ∧
      ∃ s : C(↥V,U K (n+1)), ∀ y, column K n (s y) = y.val := by
  let e := pole K n
  have he : inner K e e = 1 := by rw [inner_self_eq_norm_sq_to_K]; simp [e,pole_norm]
  obtain ⟨a,ha,hn⟩ : ∃ a : K, (a = 1 ∨ a = -1) ∧ inner K (e - a • v.val) e ≠ 0 := by
    by_cases h : inner K (e - (1 : K) • v.val) e = 0
    · refine ⟨-1,Or.inr rfl,?_⟩
      simp only [one_smul,neg_smul,sub_neg_eq_add,inner_sub_left,inner_add_left,he] at h ⊢
      rw [← sub_eq_zero.mp h]; norm_num
    · exact ⟨1,Or.inl rfl,h⟩
  let u (y : ↥(Column K n)) := e - a • y.val
  let c y := inner K (u y) e
  let V := {y | c y ≠ 0}
  have cu : Continuous u := by unfold u; fun_prop
  have cc : Continuous c := cu.inner continuous_const
  refine ⟨V,isOpen_ne_fun cc continuous_const,hn,?_⟩
  let b := EuclideanSpace.basisFun (Fin (n+1)) K
  let f (y : V) (w : A K (n+1)) := a • twist (u y.val) (c y.val) w
  have hf (y : V) (w z : A K (n+1)) : inner K (f y w) (f y z) = inner K w z := by
    have hu : inner K (u y.val) (u y.val) = c y.val + conj (c y.val) := by
      have hy : inner K (a • y.val.val) (a • y.val.val) = 1 := by
        rw [inner_self_eq_norm_sq_to_K,norm_smul,mem_sphere_zero_iff_norm.mp y.val.property]
        rcases ha with rfl|rfl <;> simp
      unfold c
      rw [inner_conj_symm]
      simp only [u,inner_sub_left,inner_sub_right,he,hy]
      ring
    unfold f
    rw [inner_smul_left,inner_smul_right,twist_inner hu y.property]
    rcases ha with rfl|rfl <;> simp
  let M (y : V) := Matrix.of fun i j => f y (b j) i
  have hm (y : V) : M y ∈ U K (n+1) := by
    rw [mem_unitaryGroup_iff',star_eq_conjTranspose]
    ext i j
    have h := (hf y (b i) (b j)).trans (orthonormal_iff_ite.mp b.orthonormal i j)
    simp only [PiLp.inner_apply,RCLike.inner_apply] at h
    simpa [M,Matrix.mul_apply,Matrix.one_apply,mul_comm] using h
  refine ⟨⟨fun y => ⟨M y,hm y⟩,?_⟩,?_⟩
  · apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    have hc : Continuous (fun y : V => f y (b j)) := by
      unfold f JointTopology.Bundles.Stages.twist
      fun_prop (disch := exact fun y => y.property)
    exact (PiLp.continuous_apply 2 _ i).comp hc
  · intro y
    have hit : f y e = y.val.val := by
      change a • (e - (c y.val / c y.val) • u y.val) = _
      rw [div_self y.property,one_smul,show u y.val = e - a • y.val.val from rfl,sub_sub_cancel]
      rcases ha with rfl|rfl <;> simp
    apply Subtype.ext
    ext i
    change f y (b (Fin.last n)) i = _
    rw [show b (Fin.last n) = e from EuclideanSpace.basisFun_apply _ _ _, hit]

open private principalOfSections from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSOFundamental
open JointTopology.Bundles JointTopology.Homotopy C1_8.Spec
private theorem embed_standard (i : Inc K n) (hi : Standard i) : Topology.IsEmbedding i.map := by
  let minor (g : U K (n+1)) := g.val.submatrix Fin.castSucc Fin.castSucc
  have cm : Continuous minor :=
    continuous_matrix fun _ _ => continuous_subtype_val.matrix_elem _ _
  apply Topology.IsEmbedding.of_comp i.map.continuous cm
  have h : minor ∘ i.map = Subtype.val := by
    funext g
    ext j k
    simp [minor,hi g,block]
  rw [h]
  exact Topology.IsEmbedding.subtypeVal

private theorem col_range (i : Inc K n) (hi : Standard i) :
    Set.range i.map = F (column K n) 1 := by
  ext a
  change (∃ b, i.map b = a) ↔ column K n a = column K n 1
  rw [col_fiber]
  exact exists_congr fun b => by rw [← hi,Subtype.val_inj,eq_comm]

local instance matrixCountable : FirstCountableTopology (Matrix (Fin n) (Fin n) K) :=
  inferInstanceAs (FirstCountableTopology (Fin n → Fin n → K))

private theorem col_serre (i : Inc K n) (hi : Standard i) :
    C1_5.Spec.IsSerreFibration (column K n) := by
  let j : U K n →* U K (n+1) :=
    { toFun := i.map, map_one' := i.point
      map_mul' := fun a b => by
        apply Subtype.ext
        change (i.map _).val = (i.map a).val * (i.map b).val
        rw [hi,hi,hi,block_mul,one_mul] }
  let e := (embed_standard i hi).toHomeomorph.trans (Homeomorph.setCongr (col_range i hi))
  have act (a : U K (n+1)) (b : U K n) :
      column K n (a*j b) = column K n a := by
    have h : column K n (j b) = column K n 1 := (col_fiber _).mpr ⟨b,hi b⟩
    apply Subtype.ext
    apply WithLp.ofLp_injective
    rw [col_mul,h,← col_mul,mul_one]
  have diff (a b : U K (n+1)) (h : column K n a = column K n b) :
      column K n (a⁻¹*b) = column K n 1 := by
    apply Subtype.ext
    apply WithLp.ofLp_injective
    rw [col_mul,← h,← col_mul,inv_mul_cancel]
  obtain ⟨P,h,hP⟩ := principalOfSections (column K n) j e (fun _ => rfl) act diff col_sections
  have H : C1_5.Spec.IsSerreFibration (⟨P.proj,P.continuous_proj⟩ : C(U K (n+1), ↥(Column K n))) := JointTopology.Covering.serre (JointTopology.Covering.principal.{0,0} P hP).1.2.2
  rwa [show (⟨P.proj,P.continuous_proj⟩ : C(U K (n+1), ↥(Column K n))) = column K n from
    ContinuousMap.ext (congrFun h)] at H

private theorem column_conn (d : ℕ) (h : Module.finrank ℝ K * (n+1) = d+1) :
    HSphereConn.Spec.ConnectedBelow d ↥(Column K n) := by
  obtain ⟨e,he⟩ := realModel K (A K (n+1))
    (show Module.finrank ℝ K * Module.finrank K (A K (n+1)) = d+1 by simpa [A])
  apply transfer (e.subtype (fun v => show v ∈ Column K n ↔
    e v ∈ P202.Cellular.Sphere (d+1) by simp [Column,P202.Cellular.Sphere,he])) (sphereConn d)

private theorem unitary_stable (d : ℕ) (h : Module.finrank ℝ K * (n+1) = d+1)
    (i : Inc K n) (hi : Standard i) : LastColumn i id ∧ StableRange i d := by
  refine ⟨⟨column K n, col_apply, col_sections, embed_standard i hi,col_range i hi⟩,?_⟩
  exact stable_of_fiber i _ (col_serre i hi) d (column_conn d h)
    ((embed_standard i hi).toHomeomorph.trans (Homeomorph.setCongr (col_range i hi)))
    (fun _ => rfl)

private def retractSO (a : U ℝ n) (ha : a.val.det = -1) :
    PointedMap _ _ (1 : U ℝ n) (origin ℝ n) := by
  have hc : Continuous (fun x : U ℝ n => x.val.det) := continuous_subtype_val.matrix_det
  have ho : IsClopen {x : U ℝ n | x.val.det = 1} := by
    refine ⟨isClosed_eq hc continuous_const,?_⟩
    have eq : {x : U ℝ n | x.val.det = 1} = {x : U ℝ n | 0 < x.val.det} := by
      ext x
      rcases det_sign x with h|h <;> norm_num [h]
    rw [eq]
    exact isOpen_lt continuous_const hc
  refine ⟨⟨fun x => ⟨if x.val.det = 1 then x else x * a,?_⟩,?_⟩,?_⟩
  · split
    · assumption
    · rename_i hx
      change (x.val * a.val).det = 1
      rw [det_mul,ha,(det_sign x).resolve_left hx]
      simp
  · apply Continuous.subtype_mk
    apply Continuous.if _ continuous_id (continuous_id.mul continuous_const)
    rw [ho.frontier_eq]
    simp
  · apply Subtype.ext
    exact ite_eq_left (show (1 : U ℝ n).val.det = 1 from Matrix.det_one)

private theorem retract_fixed (a : U ℝ n) (ha : a.val.det = -1) (x : SU ℝ n) :
    (retractSO a ha).map x.val = x := Subtype.ext (ite_eq_left x.property)

private theorem special_stable (hn : 1 ≤ n) (i : Inc ℝ n) (hi : Standard i)
    (hs : StableRange i n) :
    ∃ j : PointedMap _ _ (origin ℝ n) (origin ℝ (n+1)),
      (∀ a, (j.map a).val.val = block a.val 1) ∧
      LastColumn j Subtype.val ∧ StableRange j n := by
  have det (x : U ℝ n) : (i.map x).val.det = x.val.det := by rw [hi,block_det,mul_one]
  have mul (x y : U ℝ n) : i.map (x*y) = i.map x * i.map y := by
    apply Subtype.ext
    change (i.map _).val = (i.map x).val * (i.map y).val
    rw [hi,hi,hi,block_mul,one_mul]
  let j : PointedMap _ _ (origin ℝ n) (origin ℝ (n+1)) :=
    ⟨⟨fun a => ⟨i.map a.val,(det a.val).trans a.property⟩,
      (i.map.continuous.comp continuous_subtype_val).subtype_mk _⟩,Subtype.ext i.point⟩
  obtain ⟨a,ha⟩ := (components n hn).2.2
  have ha' := (det a).trans ha
  let r := retractSO a ha
  let s := retractSO (i.map a) ha'
  have comm (x : U ℝ n) : s.map (i.map x) = j.map (r.map x) := by
    apply Subtype.ext
    change (if (i.map x).val.det = 1 then i.map x else i.map x * i.map a) =
      i.map (if x.val.det = 1 then x else x * a)
    rw [det]
    split <;> simp [mul]
  let p : C(SU ℝ (n+1), ↥(Column ℝ n)) :=
    ⟨_, (column ℝ n).continuous.comp continuous_subtype_val⟩
  have ps (x : U ℝ (n+1)) : p (s.map x) = column ℝ n x := by
    change column ℝ n (if x.val.det = 1 then x else x * i.map a) = _
    split
    · rfl
    · have hc : column ℝ n (i.map a) = column ℝ n 1 := (col_fiber _).mpr ⟨a,hi a⟩
      apply Subtype.ext
      apply WithLp.ofLp_injective
      rw [col_mul,hc,← col_mul,mul_one]
  refine ⟨j,fun x => hi x.val,⟨p,fun _ _ => rfl,?_,?_,?_⟩,?_⟩
  · intro v
    obtain ⟨V,ho,hv,t,ht⟩ := col_sections v
    exact ⟨V,ho,hv,s.map.comp t,fun z => (ps _).trans (ht z)⟩
  · exact Topology.IsEmbedding.of_comp j.map.continuous continuous_subtype_val
      ((embed_standard i hi).comp Topology.IsEmbedding.subtypeVal)
  · ext z
    change (∃ w, j.map w = z) ↔ column ℝ n z.val = column ℝ n 1
    rw [col_fiber]
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨w.val,hi w.val⟩
    · rintro ⟨w,hw⟩
      have e : i.map w = z.val := Subtype.ext ((hi w).trans hw.symm)
      exact ⟨⟨w,(det w).symm.trans ((congrArg (fun t : U ℝ (n+1) => t.val.det) e).trans
        z.property)⟩,Subtype.ext e⟩
  · intro k b
    let u : PointedMap _ _ (origin ℝ n) (1 : U ℝ n) := ⟨⟨_,continuous_subtype_val⟩,rfl⟩
    let v : PointedMap _ _ (origin ℝ (n+1)) (1 : U ℝ (n+1)) := ⟨⟨_,continuous_subtype_val⟩,rfl⟩
    constructor
    · intro hk h
      obtain ⟨g,hg⟩ := (hs k b).1 hk (v.comp h)
      have H := ContinuousMap.HomotopicRel.comp_continuousMap hg s.map
      rw [show s.map.comp (i.comp g).map = (j.comp (r.comp g)).map from
            ContinuousMap.ext (fun _ => comm _),
          show s.map.comp (v.comp h).map = h.map from
            ContinuousMap.ext (fun _ => retract_fixed _ ha' _)] at H
      exact ⟨_,H⟩
    · intro hk g h H
      have ht := (hs k b).2 hk (u.comp g) (u.comp h)
        (ContinuousMap.HomotopicRel.comp_continuousMap H v.map)
      have H' := ContinuousMap.HomotopicRel.comp_continuousMap ht r.map
      rw [show r.map.comp (u.comp g).map = g.map from ContinuousMap.ext (fun _ => retract_fixed _ ha _),
          show r.map.comp (u.comp h).map = h.map from ContinuousMap.ext (fun _ => retract_fixed _ ha _)] at H'
      exact H'

theorem stability : stabilityType := by
  intro n hn
  have real : ∀ i : Inc ℝ n, Standard i → LastColumn i id ∧ StableRange i n :=
    unitary_stable n (by simp)
  obtain ⟨i,hi⟩ := inclusion ℝ n
  refine ⟨real,unitary_stable _ ?_,special_stable hn i hi (real i hi).2⟩
  rw [Complex.finrank_real_complex]
  omega

theorem unitary_joined (n : ℕ) (a : U ℂ n) : Joined 1 a := by
  induction n with
  | zero =>
    have e : a = 1 := Subtype.ext (Matrix.ext fun i => Fin.elim0 i)
    rw [e]
  | succ n ih =>
    obtain ⟨i,hi⟩ := inclusion ℂ n
    have hc := column_conn (K := ℂ) (n := n) (2*n+1)
      (by rw [Complex.finrank_real_complex]; omega)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hcomp⟩ := C1_8.sequence _ (col_serre i hi) 1
    obtain ⟨z,hz⟩ := (hcomp (ZerothHomotopy.mk a)).mpr
      ((pathConnectedSpace_iff_zerothHomotopy.mp (hc.2.1 (by omega))).2.elim _ _)
    obtain ⟨w,rfl⟩ := ZerothHomotopy.mk_surjective z
    have hw : Joined w.val a := Quotient.exact hz
    obtain ⟨b,hb⟩ := (show w.val ∈ Set.range i.map by rw [col_range i hi]; exact w.property)
    have h := (ih b).map i.map.continuous
    rw [i.point,hb] at h
    exact h.trans hw
end Columns

section
open JointTopology.Bundles.Clutch
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {r : ℕ} {b : Rim (r+1)}

theorem complex_unframed
    {B : PrincipalBundle (U ℂ n) (Sphere (r+1)) E}
    {D : PrincipalBundle (U ℂ n) (Sphere (r+1)) F}
    {p : E} {q : F} {g h : T ℂ b n}
    (hg : Presents B p g.map b) (hh : Presents D q h.map b) :
    Nonempty (PrincipalIso D B) ↔ Nonempty (g.BasedHomotopy h) := by
  constructor
  · intro e
    obtain ⟨a,ha⟩ := (unframed_criterion hg hh).mp e
    let P := (unitary_joined n a).somePath
    refine ContinuousMap.HomotopicRel.trans ?_ ha
    refine ⟨{ toFun := fun z => (P z.1)⁻¹ * g.map z.2 * P z.1
              continuous_toFun := by fun_prop
              map_zero_left := by simp [P]
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro x
      simp only [P,Path.target]
      rfl
    · intro t x hx
      obtain rfl : x = b := hx
      change (P t)⁻¹ * g.map x * P t = g.map x
      rw [g.point,mul_one,inv_mul_cancel]
  · intro H
    exact ⟨(((framed (by omega) b (U ℂ n)).2.2 B D p q g h hg hh).mpr H).choose⟩

theorem real_unframed (hn : r+2 ≤ n)
    {B : PrincipalBundle (U ℝ n) (Sphere (r+1)) E}
    {D : PrincipalBundle (U ℝ n) (Sphere (r+1)) F}
    {p : E} {q : F} {g h : T ℝ b n}
    (hg : Presents B p g.map b) (hh : Presents D q h.map b) :
    Nonempty (PrincipalIso D B) ↔ Nonempty (g.BasedHomotopy h) := by
  constructor
  · intro e
    obtain ⟨i,hi⟩ := inclusion ℝ n
    exact (((stability n (by omega)).1 i hi).2 r b).2 (by omega) g h
      (stable_unframed hg hh e i hi)
  · intro H
    exact ⟨(((framed (by omega) b (U ℝ n)).2.2 B D p q g h hg hh).mpr H).choose⟩
end
section Gluing
open JointTopology
variable {r : ℕ} {b : Rim r} (g : T K b n)
private def linearAction (a : U K n) : (Fin n → K) →L[K] (Fin n → K) :=
  (Matrix.toLin' a.val).toContinuousLinearMap

private theorem action_cont : Continuous (linearAction (K := K) (n := n)) := by
  let f : Matrix (Fin n) (Fin n) K →ₗ[K] ((Fin n → K) →L[K] (Fin n → K)) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap
  exact f.continuous_of_finiteDimensional.comp continuous_subtype_val

private theorem change_cont (i j : Bool) :
    ContinuousOn (changeG g.map i j) (patch i ∩ patch j) := by
  have h := (core g.map).continuousOn_coordChange i j
  have hc := h.comp (f := fun x => (x,1)) (continuous_id.prodMk continuous_const).continuousOn
    (s := patch i ∩ patch j) (fun x hx => ⟨hx,trivial⟩)
  exact hc.congr fun x _ => (mul_one _).symm

private abbrev Lv (r n : ℕ) := Level (ContinuousMap.const (Sphere r) n) n
private def planeCore : VectorBundleCore K (Lv r n) (Fin n → K) Bool where
  baseSet i := Subtype.val ⁻¹' patch i
  isOpen_baseSet i := ((core g.map).isOpen_baseSet i).preimage continuous_subtype_val
  indexAt x := (core g.map).indexAt x.val
  mem_baseSet_at x := (core g.map).mem_baseSet_at x.val
  coordChange i j x := linearAction (changeG g.map i j x.val)
  continuousOn_coordChange i j := action_cont.comp_continuousOn
    ((change_cont g i j).comp continuous_subtype_val.continuousOn (fun _ h => h))
  coordChange_self i x _ v := by
    change (changeG g.map i i x.val).val.mulVec v = v
    simp [changeG]
  coordChange_comp i j k x _ v := by
    change (changeG g.map j k x.val).val.mulVec
      ((changeG g.map i j x.val).val.mulVec v) = (changeG g.map i k x.val).val.mulVec v
    rw [Matrix.mulVec_mulVec]
    have e : changeG g.map j k x.val * changeG g.map i j x.val = changeG g.map i k x.val := by
      cases i <;> cases j <;> cases k <;> simp [changeG]
    exact congrArg (fun a : U K n => a.val.mulVec v) e

private def planePart : JointTopology.VBundle K (Lv r n) where
  F := Fin n → K
  E := (planeCore g).Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup (Fin n → K))
  smulE := fun _ => inferInstanceAs (ContinuousSMul K (Fin n → K))

def gluedPlane : PlaneBundle K (Sphere r) where
  rank := ContinuousMap.const _ n
  part m := if h : n = m then
      h ▸ planePart g
    else JointTopology.VBundle.trivial K _ m
  dimension m := by
    split
    · subst m
      change Module.finrank K (Fin n → K) = n
      simp
    · change Module.finrank K (Fin m → K) = m
      simp

private theorem of_piece (E : PlaneBundle K (Sphere r))
    (hr : E.rank = ContinuousMap.const _ n)
    (h : HEq (E.part n) (planePart g)) : Glued g E := by
  obtain ⟨rank,part,dim⟩ := E
  change rank = _ at hr
  subst rank
  let D := part n
  have he : D = planePart g := eq_of_heq h
  suffices ∀ V : JointTopology.VBundle K (Lv r n), V = planePart g →
      ∃ f : ∀ i : Bool, ∀ x : ↥(half (n := r) i), (Fin n → K) ≃ₗ[K] V.E ⟨x.val,rfl⟩,
        (∀ i, Continuous (fun p : ↥(half (n := r) i) × (Fin n → K) =>
          (⟨⟨p.1.val,rfl⟩, f i p.1 p.2⟩ : V.Total))) ∧
        ∀ x v, f false (edge false x) v = f true (edge true x) ((g.map x).val.mulVec v) by
    obtain ⟨f,hf,ht⟩ := this D he
    exact ⟨f, fun i => continuous_sigmaMk.comp (hf i),ht⟩
  intro V heV
  subst V
  let Z := planeCore g
  let diskFrame (i : Bool) (x : ↥(half (n := r) i)) : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    let w : Lv r n := ⟨x.val,rfl⟩
    let j := Z.indexAt w
    have hi : w ∈ Z.baseSet i := inside i x.property
    have hj : w ∈ Z.baseSet j := Z.mem_baseSet_at _
    { toLinearMap := (Z.coordChange i j w).toLinearMap
      invFun := Z.coordChange j i w
      left_inv := fun u => (Z.coordChange_comp i j i w ⟨⟨hi,hj⟩,hi⟩ u).trans
        (Z.coordChange_self i w hi u)
      right_inv := fun u => (Z.coordChange_comp j i j w ⟨⟨hj,hi⟩,hj⟩ u).trans
        (Z.coordChange_self j w hj u) }
  refine ⟨diskFrame,?_,?_⟩
  · intro i
    let f : ↥(half (n := r) i) × (Fin n → K) → Lv r n × (Fin n → K) :=
      fun z => (⟨z.1.val,rfl⟩,z.2)
    have cf : Continuous f :=
      (continuous_fst.subtype_val.subtype_mk _).prodMk continuous_snd
    let T := ((planeCore g).localTriv i).toOpenPartialHomeomorph
    have c := T.continuousOn_symm.comp_continuous cf
      (fun z => (planeCore g).mem_localTriv_target i (f z) |>.mpr (inside i z.1.property))
    exact c
  · intro x v
    let w : Lv r n := ⟨x.val,rfl⟩
    let Z := planeCore g
    have hf : w ∈ Z.baseSet false := inside false (edge false x).property
    have ht : w ∈ Z.baseSet true := inside true (edge true x).property
    have he : Z.coordChange false true w v = (g.map x).val.mulVec v := by
      change (changeG g.map false true x.val).val.mulVec v = _
      simp [changeG,ext_eq]
    rw [← he]
    exact (Z.coordChange_comp false true (Z.indexAt w) w
      ⟨⟨hf,ht⟩,Z.mem_baseSet_at w⟩ v).symm

theorem gluedPlane_glued : Glued g (gluedPlane g) := by
  apply of_piece g _ rfl
  simp [gluedPlane]
  rfl

open BundleKSpec
def clutchClass : red K b := by
  refine ⟨ofBundle (gluedPlane g) - ofBundle (.trivial K _ n),?_⟩
  change evaluation K b.val (ofBundle (gluedPlane g) - ofBundle (.trivial K _ n)) = 0
  rw [map_sub,sub_eq_zero]
  change rankAt K b.val (ofBundle (gluedPlane g)) • ofBundle (.trivial K Unit 1) =
    rankAt K b.val (ofBundle (.trivial K _ n)) • ofBundle (.trivial K Unit 1)
  rfl

theorem glued_rank {E : PlaneBundle K (Sphere r)} (h : Glued g E) (x : Sphere r) :
    E.rank x = n := by
  obtain ⟨f,_,_⟩ := h
  obtain ⟨i,hi⟩ : ∃ i, x ∈ half i := by
    rcases le_total x.val.2 0 with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let e := (f i ⟨x,hi⟩).trans (VectorBundle.continuousLinearEquivAt K
    (E.part (E.rank x)).F (E.part (E.rank x)).E ⟨x,rfl⟩).toLinearEquiv
  exact (E.dimension _).symm.trans (e.finrank_eq.symm.trans (by simp))

end Gluing
end IndexGeometry.TOP05.ClassicalGroups
end

noncomputable section
namespace IndexGeometry.TOP05.ClassicalGroups
open JointTopology.Bundles.Clutch P202Specs.Topology Matrix
open Transport BundleKSpec
variable {K : Type} [RCLike K] {n r : ℕ} {b : Rim r}
set_option maxHeartbeats 800000

theorem sphereCompact (r : ℕ) : CompactSpace (Sphere r) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : Horizontal r × ℝ) 1).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) ?_
  rintro ⟨v,t⟩ (h : ‖v‖ ^ 2 + t ^ 2 = 1)
  simp only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_eq_abs,
    abs_le]
  constructor
  · nlinarith [sq_nonneg t]
  · constructor <;> nlinarith [sq_nonneg ‖v‖]

open private gram from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjection
variable {X : Type} [TopologicalSpace X]

private theorem recover_coords {N : ℕ} (A : ∀ _ : X, (Fin n → K) →ₗ[K] (Fin N → K))
    (ha : ∀ v, Continuous fun x => A x v) (hin : ∀ x, Function.Injective (A x))
    (v : X → Fin n → K) (hv : Continuous fun x => A x (v x)) : Continuous v := by
  let M x := LinearMap.toMatrix' (A x)
  have cm : Continuous M := continuous_matrix fun i j =>
    (continuous_apply i).comp (ha (Pi.single j 1))
  have hm (x) (w) : (M x).mulVec w = A x w := by simp [M]
  have hu (x) : IsUnit ((M x)ᴴ * M x).det :=
    gram (by simp_rw [show (M x).mulVec = A x from funext (hm x)]; exact hin x)
  have ci : Continuous (fun x => ((M x)ᴴ * M x)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    refine (continuousAt_matrix_inv ((M x)ᴴ * M x) ?_).comp (f := fun y => (M y)ᴴ * M y)
      (cm.matrix_conjTranspose.matrix_mul cm).continuousAt
    simp only [funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (hu x).ne_zero
  refine (ci.matrix_mulVec (cm.matrix_conjTranspose.matrix_mulVec hv)).congr fun x => ?_
  rw [← hm, mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,nonsing_inv_mul _ (hu x),one_mulVec]

variable {Z : Type} [TopologicalSpace Z]

theorem frame_inverse [CompactSpace X] [T2Space X] (E : PlaneBundle K X)
    (x : Z → X) (f : ∀ z, (Fin n → K) ≃ₗ[K] E.Fiber (x z))
    (hf : ∀ v, Continuous fun z => E.point (x z) (f z v))
    (v : ∀ z, E.Fiber (x z)) (hv : Continuous fun z => E.point (x z) (v z)) :
    Continuous fun z => (f z).symm (v z) := by
  obtain ⟨_,_,N,_,_,h⟩ := Complement.compact E
  choose j _ hj _ left _ using h
  let J (p : E.Total) := j p.1 p.2.1 p.2.2
  have cj : Continuous J := continuous_sigma_iff.mpr hj
  let A z := (j (E.rank (x z)) ⟨x z,rfl⟩).comp (f z).toLinearMap
  refine recover_coords A (fun w => cj.comp (hf w)) (fun z =>
    (Function.LeftInverse.injective (left _ _)).comp (f z).injective) _ ?_
  refine (cj.comp hv).congr fun z => ?_
  simp [A,J,PlaneBundle.point]

abbrev Cap (r : ℕ) (i : Bool) := ↥(half (n := r) i)
abbrev DiskFrame (E : PlaneBundle K (Sphere r)) (n : ℕ) :=
  ∀ i : Bool, ∀ x : Cap r i, (Fin n → K) ≃ₗ[K] E.Fiber x.val

variable {E F : PlaneBundle K (Sphere r)}

def RegularFrame (f : DiskFrame E n) : Prop :=
  ∀ i, Continuous fun p : Cap r i × (Fin n → K) => E.point p.1.val (f i p.1 p.2)

theorem RegularFrame.eval {f : DiskFrame E n} (hf : RegularFrame f)
    {i : Bool} {x : Z → Cap r i} (hx : Continuous x)
    {w : Z → Fin n → K} (hw : Continuous w) :
    Continuous fun z => E.point (x z).val (f i (x z) (w z)) :=
  (hf i).comp (hx.prodMk hw)

theorem RegularFrame.coords {f : DiskFrame E n} (hf : RegularFrame f)
    {i : Bool} {x : Z → Cap r i} (hx : Continuous x)
    (v : ∀ z, E.Fiber (x z).val) (hv : Continuous fun z => E.point (x z).val (v z)) :
    Continuous fun z => (f i (x z)).symm (v z) := by
  let := sphereCompact r
  exact frame_inverse E (fun z => (x z).val) (fun z => f i (x z))
    (fun _ => hf.eval hx continuous_const) v hv

private theorem frame_map_cont {f : DiskFrame E n} {k : DiskFrame F n}
    (hf : RegularFrame f) (hk : RegularFrame k)
    (e : ∀ x, E.Fiber x ≃ₗ[K] F.Fiber x)
    (he : ∀ i (x : Cap r i) v, e x.val (f i x v) = k i x v) :
    Continuous fun p : E.Total => F.point (E.proj p) (e _ (E.vector p)) := by
  let D i := E.proj ⁻¹' half i
  have hc (i : Bool) : ContinuousOn
      (fun p : E.Total => F.point (E.proj p) (e _ (E.vector p))) (D i) := by
    let x : D i → Cap r i := fun p => ⟨E.proj p.val,p.property⟩
    have hx : Continuous x := ((proj_cont E).comp continuous_subtype_val).subtype_mk _
    have c := hf.coords hx (fun p => E.vector p.val) ((taut E).comp continuous_subtype_val)
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hk.eval hx c).congr fun p => ?_
    rw [← he, LinearEquiv.apply_symm_apply]
    rfl
  have cov : D false ∪ D true = Set.univ :=
    Set.eq_univ_of_forall fun p => le_total (E.proj p).val.2 0
  rw [← continuousOn_univ,← cov]
  exact (hc false).union_of_isClosed (hc true)
    (isClosed_le (proj_cont E).subtype_val.snd continuous_const)
    (isClosed_le continuous_const (proj_cont E).subtype_val.snd)

theorem same_gluing {g : T K b n} (h : Glued g E) (h' : Glued g F) :
    Nonempty (E.Iso F) := by
  obtain ⟨f,hf,tf⟩ := h
  obtain ⟨k,hk,tk⟩ := h'
  let e (x : Sphere r) := (f (side x) ⟨x,side_mem x⟩).symm.trans (k (side x) ⟨x,side_mem x⟩)
  have he (i : Bool) (x : Cap r i) (v) : e x.val (f i x v) = k i x v := by
    have aux (j : Bool) (y : Cap r j) (hy : side y.val = j) (w) :
        e y.val (f j y w) = k j y w := by
      have ht (l : Bool) (hl : y.val ∈ half l) (eq : l = j) :
          k l ⟨y.val,hl⟩ ((f l ⟨y.val,hl⟩).symm (f j y w)) = k j y w := by
        subst l
        simp
      exact ht _ _ hy
    by_cases hi : side x.val = i
    · exact aux _ x hi v
    cases i with
    | true => exact (hi (by simp [side, show 0 ≤ x.val.val.2 from x.property])).elim
    | false =>
      have hz : x.val.val.2 = 0 := le_antisymm x.property (by simpa [side] using hi)
      let y : Rim r := ⟨x.val,hz⟩
      change e y.val (f false (edge false y) v) = k false (edge false y) v
      rw [tf,tk]
      exact aux true (edge true y) (by simp [side,edge,y,hz]) _
  exact ⟨⟨⟨fun x => (e x).toLinearMap,frame_map_cont hf hk e he⟩,
    ⟨fun x => (e x).symm.toLinearMap,frame_map_cont hk hf (fun x => (e x).symm)
      (fun i x v => (e x.val).symm_apply_eq.mpr (he i x v).symm)⟩,
    fun x => (e x).symm_apply_apply,fun x => (e x).apply_symm_apply⟩⟩

open private extendGauge from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_6

theorem change_gluing {g h : T K b n} (hg : Glued g E) (H : Nonempty (g.BasedHomotopy h)) :
    Glued h E := by
  obtain ⟨f,hf,t⟩ := hg
  obtain ⟨u,hu⟩ := extendGauge H.some
  let a : ∀ i, C(Cap r i,U K n)
    | true => 1
    | false => u
  refine ⟨fun i x => (UnitaryGroup.toLinearEquiv (a i x)).trans (f i x),?_,?_⟩
  · intro i
    exact (hf i).comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp ((a i).continuous.comp continuous_fst)).matrix_mulVec
        continuous_snd))
  · intro x v
    change f false (edge false x) ((u (edge false x)).val.mulVec v) =
      f true (edge true x) ((1 : Matrix (Fin n) _ K).mulVec ((h.map x).val.mulVec v))
    rw [one_mulVec,t,hu,mulVec_mulVec]
    exact congrArg (fun c : U K n => f true (edge true x) (c.val.mulVec v))
      (mul_inv_cancel_left _ _)

theorem clutch_value {g : T K b n} (hg : Glued g E) :
    (clutchClass g).val = ofBundle E - ofBundle (.trivial K _ n) := by
  obtain ⟨e⟩ := same_gluing (gluedPlane_glued g) hg
  have he : ofBundle (gluedPlane g) = ofBundle E := Quotient.sound (Rel.iso e)
  exact congrArg (· - ofBundle (.trivial K _ n)) he

theorem clutch_homotopy {g h : T K b n} (H : Nonempty (g.BasedHomotopy h)) :
    clutchClass g = clutchClass h :=
  Subtype.ext (clutch_value (change_gluing (gluedPlane_glued g) H)).symm

def neutral (K : Type) [RCLike K] (b : Rim r) (n : ℕ) : T K b n := ⟨1,rfl⟩

theorem trivial_glued (K : Type) [RCLike K] (b : Rim r) (n : ℕ) :
    Glued (neutral K b n) (.trivial K _ n) := by
  refine ⟨fun _ _ => LinearEquiv.refl K _,?_,?_⟩
  · intro i
    let D := Level (ContinuousMap.const (Sphere r) n) n
    let e := Bundle.Trivial.homeomorphProd D (Fin n → K)
    have c : Continuous (fun p : Cap r i × (Fin n → K) => (⟨p.1.val,rfl⟩ : D)) :=
      continuous_fst.subtype_val.subtype_mk _
    exact continuous_sigmaMk.comp (e.symm.continuous.comp (c.prodMk continuous_snd))
  · intro x v
    exact (one_mulVec v).symm

theorem clutch_zero : clutchClass (neutral K b n) = 0 := by
  apply Subtype.ext
  exact (clutch_value (trivial_glued K b n)).trans (sub_self _)

section Sums
open PlaneBundle PlaneBundle.Assembly Bundle
open scoped Topology Bundle
variable {I : Type} [TopologicalSpace I] [DiscreteTopology I]

/-- Include a fixed rank piece in the assembled total space. -/
private theorem piece_cont (a : C(X,I)) (D : ∀ i, JointTopology.VBundle K (Level a i)) (i : I) :
    Continuous (fun p : (D i).Total => (⟨(D i).rank,
      ⟨⟨p.1.val,congrArg (fun j => (D j).rank) p.1.property⟩,
        coordinates (D i) _ rfl (VectorBundle.continuousLinearEquivAt K (D i).F
          (D i).E p.1 p.2)⟩⟩ : (assemble a D).Total)) := by
  let N := (D i).rank
  let C := Assembly.core a D N
  let y (x : Level a i) : Base a D N := ⟨x.val,congrArg (fun j => (D j).rank) x.property⟩
  let L x := VectorBundle.continuousLinearEquivAt K (D i).F (D i).E x
  let e := coordinates (D i) N rfl
  let f (p : (D i).Total) : C.TotalSpace := ⟨y p.1,e (L p.1 p.2)⟩
  suffices Continuous f from continuous_sigmaMk.comp this
  apply continuous_iff_continuousAt.mpr
  intro p
  have cp := FiberBundle.continuous_proj (D i).F (D i).E
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨((continuous_subtype_val.comp cp).subtype_mk _).continuousAt,?_⟩
  let t := chart (D i) p.1
  have ht : p ∈ t.source := t.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  have hc := e.continuous.continuousAt.comp (t.continuousAt ht).snd
  have idx (z : Level a i) : C.indexAt (y z) = ⟨i,⟨z,rfl⟩⟩ := by
    obtain ⟨z,h⟩ := z
    subst i
    rfl
  refine hc.congr ?_
  filter_upwards [t.open_source.mem_nhds ht] with q hq
  change e (t q).2 = C.coordChange (C.indexAt (y q.1)) (C.indexAt (y p.1)) (y q.1)
    (e (L q.1 q.2))
  rw [idx,idx]
  change _ = transition a D N _ _ _ _
  rw [same a D N _ _ _ q.1.property]
  change _ = e (((chart (D i) q.1).coordChangeL K t q.1) (e.symm (e (L q.1 q.2))))
  have h := t.mem_source.mp hq
  rw [e.symm_apply_apply,← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _
    ⟨FiberBundle.mem_baseSet_trivializationAt _ _ _,h⟩]
  change _ = e (t.continuousLinearEquivAt K _ h ((L q.1).symm (L q.1 q.2)))
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

def sumFiber (A B : PlaneBundle K X) (x : X) :
    (A.Fiber x × B.Fiber x) ≃ₗ[K] (A.sum B).Fiber x :=
  (fiberEquiv (A.rank.prodMk B.rank) (fun j => (jointLeft A B j).sum (jointRight A B j))
    x).toLinearEquiv

theorem sum_point_cont (A B : PlaneBundle K X) (x : Z → X) (hx : Continuous x)
    (v : ∀ z, A.Fiber (x z)) (w : ∀ z, B.Fiber (x z))
    (hv : Continuous fun z => A.point (x z) (v z))
    (hw : Continuous fun z => B.point (x z) (w z))
    {m : ℕ} (ha : ∀ z, A.rank (x z) = n) (hb : ∀ z, B.rank (x z) = m) :
    Continuous fun z => (A.sum B).point (x z) (sumFiber A B (x z) (v z,w z)) := by
  let a := A.rank.prodMk B.rank
  let D j := (jointLeft A B j).sum (jointRight A B j)
  let y : Z → Level a (n,m) := fun z => ⟨x z,Prod.ext (ha z) (hb z)⟩
  have cy : Continuous y := hx.subtype_mk _
  let l : Level a (n,m) → Level A.rank n := fun p => ⟨p.val,congrArg Prod.fst p.property⟩
  let k : Level a (n,m) → Level B.rank m := fun p => ⟨p.val,congrArg Prod.snd p.property⟩
  let s : Z → (D (n,m)).Total := fun z => ⟨y z,
    atLevel A n (l (y z)) (v z),atLevel B m (k (y z)) (w z)⟩
  have cs : Continuous s := by
    apply (FiberBundle.Prod.isInducing_diag (jointLeft A B (n,m)).F (jointLeft A B (n,m)).E
      (jointRight A B (n,m)).F (jointRight A B (n,m)).E).continuous_iff.mpr
    apply Continuous.prodMk
    · exact (inducing_pullbackTotalSpaceEmbedding (A.part n).F (A.part n).E l).continuous_iff.mpr
        (cy.prodMk ((level_cont A _ (l ∘ y) v).mp hv))
    · exact (inducing_pullbackTotalSpaceEmbedding (B.part m).F (B.part m).E k).continuous_iff.mpr
        (cy.prodMk ((level_cont B _ (k ∘ y) w).mp hw))
  refine ((piece_cont a D (n,m)).comp cs).congr fun z => ?_
  dsimp only [Function.comp_apply,s,y,l,k]
  generalize ha z = h₁
  generalize hb z = h₂
  subst n m
  rfl
end Sums

variable {m : ℕ}

def diagU (a : U K n) (c : U K m) : U K (n+m) :=
  ⟨(fromBlocks a.val 0 0 c.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm, by
    apply submatrix_equiv_mem_unitary.mpr
    rw [mem_unitaryGroup_iff,star_eq_conjTranspose,fromBlocks_conjTranspose,fromBlocks_multiply]
    simp only [← star_eq_conjTranspose,a.property.2,c.property.2,conjTranspose_zero,
      Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,fromBlocks_one]⟩

@[simp] theorem diagU_one : diagU (1 : U K n) (1 : U K m) = 1 := by
  apply Subtype.ext
  simp [diagU,fromBlocks_one]

theorem diagU_mul (a c : U K n) (d e : U K m) :
    diagU (a*c) (d*e) = diagU a d * diagU c e := by
  apply Subtype.ext
  simp only [diagU,UnitaryGroup.mul_val,submatrix_mul_equiv,fromBlocks_multiply,
    Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]

def diagT (g : T K b n) (h : T K b m) : T K b (n+m) where
  map := ⟨fun x => diagU (g.map x) (h.map x), by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    simp only [submatrix_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
      simp only [fromBlocks,of_apply]
    · exact (continuous_subtype_val.comp g.map.continuous).matrix_elem _ _
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_subtype_val.comp h.map.continuous).matrix_elem _ _⟩
  point := by change diagU (g.map b) (h.map b) = _; rw [g.point,h.point,diagU_one]

def splitVec (K : Type) [RCLike K] (n m : ℕ) :
    (Fin (n+m) → K) ≃ₗ[K] (Fin n → K) × (Fin m → K) :=
  let e : (Fin (n+m) → K) ≃ₗ[K] (Fin n ⊕ Fin m → K) :=
    { toFun := fun v => v ∘ finSumFinEquiv
      invFun := fun v => v ∘ finSumFinEquiv.symm
      left_inv := by intro v; ext i; simp
      right_inv := by intro v; ext i; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.trans (LinearEquiv.sumArrowLequivProdArrow _ _ _ _)

theorem diag_action (a : U K n) (c : U K m) (v : Fin (n+m) → K) :
    splitVec K n m ((diagU a c).val.mulVec v) =
      (a.val.mulVec (splitVec K n m v).1,c.val.mulVec (splitVec K n m v).2) := by
  simp only [diagU,submatrix_mulVec_equiv,fromBlocks_mulVec,zero_mulVec,add_zero,zero_add]
  apply Prod.ext
  · funext i
    change (_ ∘ finSumFinEquiv.symm) (finSumFinEquiv (Sum.inl i)) = _
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    rfl
  · funext i
    change (_ ∘ finSumFinEquiv.symm) (finSumFinEquiv (Sum.inr i)) = _
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    rfl

theorem sum_glued {g : T K b n} {h : T K b m} (hg : Glued g E) (hh : Glued h F) :
    Glued (diagT g h) (E.sum F) := by
  have re := glued_rank g hg
  have rf := glued_rank h hh
  obtain ⟨f,hf,tf⟩ := hg
  obtain ⟨k,hk,tk⟩ := hh
  refine ⟨fun i x => (splitVec K n m).trans
    (((f i x).prodCongr (k i x)).trans (sumFiber E F x.val)),?_,?_⟩
  · intro i
    have cs : Continuous fun p : Cap r i × (Fin (n+m) → K) => splitVec K n m p.2 :=
      (splitVec K n m).toLinearMap.continuous_of_finiteDimensional.comp continuous_snd
    exact sum_point_cont E F _ continuous_fst.subtype_val _ _
      (RegularFrame.eval (f := f) hf continuous_fst cs.fst)
      (RegularFrame.eval (f := k) hk continuous_fst cs.snd) (fun _ => re _) (fun _ => rf _)
  · intro x v
    simp only [LinearEquiv.trans_apply,LinearEquiv.prodCongr_apply,tf,tk]
    change _ = sumFiber E F x.val (_, _)
    rw [show (diagT g h).map x = diagU (g.map x) (h.map x) from rfl,diag_action]
    rfl

private theorem t_ext {g h : T K b n} (e : ∀ x, g.map x = h.map x) : g = h := by
  cases g
  cases h
  congr 1
  exact ContinuousMap.ext e

theorem diag_neutral : diagT (neutral K b n) (neutral K b m) = neutral K b (n+m) :=
  t_ext fun _ => diagU_one

theorem bundle_sum (A B : PlaneBundle K X) :
    ofBundle (A.sum B) = ofBundle A + ofBundle B := Quotient.sound (Rel.sum A B)

theorem trivial_sum (K : Type) [RCLike K] (b : Rim r) (n m : ℕ) :
    ofBundle (.trivial K (Sphere r) (n+m)) =
      ofBundle (.trivial K (Sphere r) n) + ofBundle (.trivial K (Sphere r) m) := by
  have h := sum_glued (trivial_glued K b n) (trivial_glued K b m)
  rw [diag_neutral] at h
  obtain ⟨e⟩ := same_gluing (trivial_glued _ _ _) h
  rw [← bundle_sum]
  exact Quotient.sound (Rel.iso e)

theorem clutch_diag (g : T K b n) (h : T K b m) :
    clutchClass (diagT g h) = clutchClass g + clutchClass h := by
  apply Subtype.ext
  change (clutchClass (diagT g h)).val =
    (ofBundle (gluedPlane g) - ofBundle (.trivial K _ n)) +
    (ofBundle (gluedPlane h) - ofBundle (.trivial K _ m))
  rw [clutch_value (sum_glued (gluedPlane_glued g) (gluedPlane_glued h)),
    bundle_sum,trivial_sum K b]
  abel

theorem diag_inc (i : Inc K n) (hi : Standard i) (g : T K b n) :
    i.comp g = diagT g (neutral K b 1) := by
  apply t_ext
  intro x
  apply Subtype.ext
  change (i.map (g.map x)).val = (diagU (g.map x) 1).val
  have h : (!![(1 : K)]) = 1 := by
    ext j k
    fin_cases j
    fin_cases k
    simp
  rw [hi, block, h]
  rfl

theorem clutch_inc (i : Inc K n) (hi : Standard i) (g : T K b n) :
    clutchClass (i.comp g) = clutchClass g := by
  rw [diag_inc i hi,clutch_diag,clutch_zero,add_zero]

def swapU (K : Type) [RCLike K] (n : ℕ) : U K (n+n) :=
  ⟨(fromBlocks 0 (1 : Matrix (Fin n) (Fin n) K) 1 0).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm, by
    apply submatrix_equiv_mem_unitary.mpr
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose,fromBlocks_conjTranspose,fromBlocks_multiply]
    simp [fromBlocks_one]⟩

theorem swap_conj (a : U K n) :
    (swapU K n)⁻¹ * diagU 1 a * swapU K n = diagU a 1 := by
  rw [mul_assoc,inv_mul_eq_iff_eq_mul]
  apply Subtype.ext
  simp only [UnitaryGroup.mul_val,swapU,diagU,UnitaryGroup.one_val,submatrix_mul_equiv,
    fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,Matrix.one_mul,
    Matrix.mul_one]

theorem inc_product (i : Inc K n) (hi : Standard i) (g h : T K b n) :
    i.comp (product g h) = product (i.comp g) (i.comp h) := by
  rw [diag_inc i hi,diag_inc i hi,diag_inc i hi]
  apply t_ext
  intro x
  change diagU (g.map x * h.map x) 1 = diagU _ 1 * diagU _ 1
  rw [← diagU_mul,one_mul]

private theorem multiply_homotopy (g : T K b n) {h k : T K b n}
    (H : Nonempty (h.BasedHomotopy k)) :
    Nonempty ((product g h).BasedHomotopy (product g k)) := by
  obtain ⟨H⟩ := H
  exact ⟨{ toFun := fun z => g.map z.2 * H z
           continuous_toFun := by fun_prop
           map_zero_left := fun x => congrArg (g.map x * ·) (H.map_zero_left x)
           map_one_left := fun x => congrArg (g.map x * ·) (H.map_one_left x)
           prop' := fun t x hx => congrArg (g.map x * ·) (H.prop' t x hx) }⟩

def StableConjugation (K : Type) [RCLike K] : Prop :=
  ∀ {n r : ℕ} {b : Rim r} (a : U K n) (g : T K b n) (i : Inc K n), Standard i →
    Nonempty ((i.comp g).BasedHomotopy (i.comp ((conjMap a).comp g)))

theorem stable_real : StableConjugation ℝ := by
  intro n r b a g i hi
  obtain ⟨_,_,_,h⟩ := reflection n a
  exact h i hi r b g

theorem stable_complex : StableConjugation ℂ := by
  intro n r b a g i _
  let P := (unitary_joined n a).somePath
  have H : Nonempty (g.BasedHomotopy ((conjMap a).comp g)) := by
    refine ⟨{ toFun := fun z => (P z.1)⁻¹ * g.map z.2 * P z.1
              continuous_toFun := by fun_prop
              map_zero_left := by simp [P]
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro x
      simp only [P,Path.target]
      rfl
    · intro t x hx
      obtain rfl : x = b := hx
      change (P t)⁻¹ * g.map x * P t = g.map x
      rw [g.point,mul_one,inv_mul_cancel]
  exact ContinuousMap.HomotopicRel.comp_continuousMap H i.map

theorem clutch_product (hc : StableConjugation K) (g h : T K b n) :
    clutchClass (product g h) = clutchClass g + clutchClass h := by
  let o := neutral K b n
  let a := diagT g o
  let c := diagT o h
  let d := diagT h o
  have ac : product a c = diagT g h := by
    apply t_ext
    intro x
    change diagU (g.map x) 1 * diagU 1 (h.map x) = _
    rw [← diagU_mul,mul_one,one_mul]
    rfl
  have ad : product a d = diagT (product g h) o := by
    apply t_ext
    intro x
    change diagU (g.map x) 1 * diagU (h.map x) 1 = _
    rw [← diagU_mul,one_mul]
    rfl
  have cd : (conjMap (swapU K n)).comp c = d :=
    t_ext fun x => swap_conj (h.map x)
  obtain ⟨i,hi⟩ := inclusion K (n+n)
  have H := hc (swapU K n) c i hi
  rw [cd] at H
  have he := clutch_homotopy (multiply_homotopy (i.comp a) H)
  rw [← inc_product i hi, ← inc_product i hi,clutch_inc i hi,clutch_inc i hi,
    ac,ad,clutch_diag,clutch_diag,show clutchClass o = 0 from clutch_zero,add_zero] at he
  exact he.symm

end IndexGeometry.TOP05.ClassicalGroups
end

noncomputable section
namespace IndexGeometry.TOP05.ClassicalGroups
open JointTopology.Bundles.Clutch P202Specs.Topology Matrix
open Transport BundleKSpec
variable {K : Type} [RCLike K] {n r : ℕ} {b : Rim r}
set_option maxHeartbeats 800000
open JointTopology.Bundles.Frames JointTopology.Bundles.FrameEquivalence
open private segmentCap segCont seg0 seg1 from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_6

theorem sphere_rank (E : PlaneBundle K (Sphere r)) (b : Rim r) (x : Sphere r) :
    E.rank x = E.rank b.val := by
  let i := side x
  let y : Cap r i := ⟨x,side_mem _⟩
  let p := fun t : unitInterval => (segmentCap (edge i b) y t).val
  have cp : Continuous p :=
    continuous_subtype_val.comp ((segCont _).comp (continuous_const.prodMk continuous_id))
  have eq := PreconnectedSpace.constant inferInstance (E.rank.continuous.comp cp)
    (x := 1) (y := 0)
  simpa only [Function.comp_apply,p,seg1,seg0] using! eq

def isoMatrix (a : isometryGroup K n) : U K n :=
  ⟨LinearMap.toMatrix' a.val.toLinearMap, by
    rw [mem_unitaryGroup_iff',star_eq_conjTranspose]
    ext i j
    have h := a.property (Pi.single i 1) (Pi.single j 1)
    simpa [Matrix.mul_apply,LinearMap.toMatrix'_apply,pairing,Pi.single_apply,Matrix.one_apply,
      eq_comm] using h⟩

theorem isoMatrix_cont : Continuous (isoMatrix (K := K) (n := n)) := by
  apply Continuous.subtype_mk
  exact (continuous_induced_dom (f := fun g : GeneralLinear K n =>
    LinearMap.toMatrix' g.toLinearMap)).comp continuous_subtype_val

theorem isoMatrix_apply (a : isometryGroup K n) (v) :
    (isoMatrix a).val.mulVec v = a.val v := by simp [isoMatrix]

def VectorGlued (g : T K b n) (V : JointTopology.VBundle K (Sphere r)) : Prop :=
  ∃ f : ∀ i : Bool, ∀ x : Cap r i, (Fin n → K) ≃ₗ[K] V.E x.val,
    (∀ i, Continuous fun p : Cap r i × (Fin n → K) =>
      (⟨p.1.val,f i p.1 p.2⟩ : V.Total)) ∧
    ∀ x v, f false (edge false x) v = f true (edge true x) ((g.map x).val.mulVec v)

theorem vector_glued (b : Rim r) (hr : 1 ≤ r) (V : JointTopology.VBundle K (Sphere r)) :
    ∃ g : T K b V.rank, VectorGlued g V := by
  let := sphereCompact r
  obtain ⟨m⟩ := Complement.metric V
  obtain ⟨B,_,_,L,_⟩ := (frameEquivalence K).2 V |>.2 m
  let := B.group_topology
  obtain ⟨⟨p,hp⟩,recov⟩ := (framed hr b (isometryGroup K V.rank)).1 _ B
  obtain ⟨g,S,_,glue⟩ := recov p hp
  let h : T K b V.rank :=
    ⟨⟨_,isoMatrix_cont.comp g.map.continuous⟩, by
      change isoMatrix (g.map b) = _
      rw [g.point]
      apply Subtype.ext
      change LinearMap.toMatrix' (LinearMap.id : Module.End K (Fin V.rank → K)) = 1
      simp⟩
  choose f hf _ using fun i x => L.linear x.val (S.s i x) (S.proj i x)
  refine ⟨h,f,?_,?_⟩
  · intro i
    exact (L.cont.comp (((S.s i).continuous.comp continuous_fst).prodMk continuous_snd)).congr
      fun p => hf i p.1 p.2
  · intro x v
    apply Bundle.TotalSpace.mk_injective (F := V.F) x.val
    refine (hf false (edge false x) v).symm.trans (Eq.trans ?_ (hf true (edge true x) _))
    rw [← glue,L.act]
    change _ = L.ev _ ((isoMatrix (g.map x)).val.mulVec v)
    rw [isoMatrix_apply]
    rfl

theorem every_glued (b : Rim r) (hr : 1 ≤ r) (E : PlaneBundle K (Sphere r)) :
    ∃ n, ∃ g : T K b n, Glued g E := by
  let n := E.rank b.val
  let x : C(Sphere r,Level E.rank n) :=
    ⟨fun z => ⟨z,sphere_rank E b z⟩,continuous_id.subtype_mk _⟩
  let V := (E.part n).pullback x
  obtain ⟨g,f,hf,tf⟩ := vector_glued b hr V
  refine ⟨V.rank,g,fun i z => (f i z).trans (atLevel E n (x z.val)).symm,?_,?_⟩
  · intro i
    let y := fun p : Cap r i × (Fin V.rank → K) => x p.1.val
    refine (level_cont E n y _).mpr ?_
    have h := (Pullback.continuous_lift (E.part n).F (E.part n).E x).comp (hf i)
    refine h.congr fun p => ?_
    change (⟨y p,f i p.1 p.2⟩ : (E.part n).Total) =
      ⟨y p,atLevel E n (y p) ((atLevel E n (y p)).symm (f i p.1 p.2))⟩
    exact congrArg (fun v => (⟨y p,v⟩ : (E.part n).Total))
      ((atLevel E n (y p)).apply_symm_apply _).symm
  · intro z v
    exact congrArg (atLevel E n (x z.val)).symm (tf z v)

variable {j d : ℕ}
def StableAt (K : Type) [RCLike K] (j d : ℕ) (b : Rim (j+1)) : Prop :=
  ∀ n, d ≤ n → ∀ i : Inc K n, Standard i →
    (∀ h : T K b (n+1), ∃ g : T K b n, Nonempty ((i.comp g).BasedHomotopy h)) ∧
    (∀ g h : T K b n, Nonempty ((i.comp g).BasedHomotopy (i.comp h)) →
      Nonempty (g.BasedHomotopy h))

theorem real_range (b : Rim (j+1)) : StableAt ℝ j (j+2) b := by
  intro n hn i hi
  obtain ⟨s,t⟩ := ((stability n (by omega)).1 i hi).2 j b
  exact ⟨s (by omega),t (by omega)⟩

theorem complex_range (b : Rim (j+1)) : StableAt ℂ j (j/2+1) b := by
  intro n hn i hi
  obtain ⟨s,t⟩ := ((stability n (by omega)).2.1 i hi).2 j b
  exact ⟨s (by omega),t (by omega)⟩

theorem lift_class {b : Rim (j+1)} (hs : StableAt K j d b)
    (hn : d ≤ n) {m : ℕ} (g : T K b m) :
    ∃ h : T K b n, clutchClass h = clutchClass g := by
  rcases le_total m n with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨diagT g (neutral K b k),by rw [clutch_diag,clutch_zero,add_zero]⟩
  · induction m, h using Nat.le_induction with
    | base => exact ⟨g,rfl⟩
    | succ l hl ih =>
      obtain ⟨i,hi⟩ := inclusion K l
      obtain ⟨u,hu⟩ := (hs l (hn.trans hl) i hi).1 g
      obtain ⟨t,ht⟩ := ih u
      exact ⟨t,ht.trans ((clutch_inc i hi u).symm.trans (clutch_homotopy hu))⟩

theorem reduced_pair (z : red K b) :
    ∃ E F : PlaneBundle K (Sphere r), E.rank b.val = F.rank b.val ∧
      z.val = ofBundle E - ofBundle F := by
  obtain ⟨z,hz⟩ := z
  obtain ⟨⟨E,F⟩,rfl⟩ := Quotient.mk_surjective
    (show BundleKSpec.Group K (Sphere r) from z)
  refine ⟨E,F,?_,?_⟩
  · change virtualRank b.val (E,F) • ofBundle (.trivial K Unit 1) = 0 at hz
    have h := congrArg (rankAt K ()) hz
    rw [map_zsmul,map_zero] at h
    have ht : rankAt K () (ofBundle (.trivial K Unit 1)) = 1 := by
      change (↑(1 : ℕ) : ℤ) - ↑(0 : ℕ) = 1
      simp
    rw [ht,zsmul_eq_mul,mul_one] at h
    change (E.rank b.val : ℤ) - F.rank b.val = 0 at h
    exact_mod_cast sub_eq_zero.mp h
  · rw [sub_eq_add_neg]
    exact Quotient.sound (Rel.diff E F)

def inverseT (g : T K b n) : T K b n := ⟨g.map⁻¹,by simp [g.point]⟩

theorem clutch_inv (hc : StableConjugation K) (g : T K b n) :
    clutchClass (inverseT g) = -clutchClass g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← clutch_product hc]
  have e : product (inverseT g) g = neutral K b n := by
    cases g
    simp [product,inverseT,neutral]
  rw [e,clutch_zero]

theorem clutch_surjective {b : Rim (j+1)} (hc : StableConjugation K)
    (hs : StableAt K j d b) (hn : d ≤ n) :
    Function.Surjective (clutchClass : T K b n → red K b) := by
  intro z
  obtain ⟨E,F,he,hz⟩ := reduced_pair z
  obtain ⟨m,g,hg⟩ := every_glued b (by omega) E
  obtain ⟨l,h,hh⟩ := every_glued b (by omega) F
  rw [glued_rank g hg,glued_rank h hh] at he
  subst l
  obtain ⟨u,hu⟩ := lift_class hs hn (product g (inverseT h))
  refine ⟨u,?_⟩
  rw [hu,clutch_product hc,clutch_inv hc,← sub_eq_add_neg]
  apply Subtype.ext
  change (clutchClass g).val - (clutchClass h).val = z.val
  rw [clutch_value hg,clutch_value hh,hz]
  abel

end IndexGeometry.TOP05.ClassicalGroups
end

noncomputable section
namespace IndexGeometry.TOP05.ClassicalGroups
open JointTopology.Bundles.Clutch P202Specs.Topology Matrix
open Transport BundleKSpec
variable {K : Type} [RCLike K] {n r : ℕ} {b : Rim r}
set_option maxHeartbeats 900000
section Polar
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
local notation "M" => Matrix (Fin n) (Fin n) K

private theorem abs_unit {A : M} (h : IsUnit A) : IsUnit (CFC.abs A) := by
  have hu := h.star.mul h
  rw [← CFC.abs_mul_abs] at hu
  exact isUnit_of_mul_isUnit_left hu

private theorem polar_eq {A : M} (h : IsUnit A) : A * (CFC.abs A)⁻¹ * CFC.abs A = A := by
  rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (abs_unit h)),
    Matrix.mul_one]

def polar (A : M) (h : IsUnit A) : U K n :=
  ⟨A * (CFC.abs A)⁻¹,by
    rw [mem_unitaryGroup_iff']
    apply (abs_unit h).mul_right_cancel
    apply (abs_unit h).star.mul_left_cancel
    rw [Matrix.mul_assoc,polar_eq h,← Matrix.mul_assoc,← star_mul,polar_eq h,Matrix.one_mul,
      (CFC.abs_nonneg A).isSelfAdjoint.star_eq,CFC.abs_mul_abs]⟩

theorem continuous_polar {Y : Type} [TopologicalSpace Y] (A : Y → M)
    (hu : ∀ y, IsUnit (A y)) (hc : Continuous A) :
    Continuous fun y => polar (A y) (hu y) := by
  let : NormedAlgebra ℝ M := { (inferInstance : Algebra ℝ M) with
    norm_smul_le := fun a x => by rw [RCLike.real_smul_eq_coe_smul (K := K), norm_smul]; simp }
  have c : Continuous (CFC.abs : M → M) := CFC.continuous_abs (A := M)
  apply Continuous.subtype_mk
  apply hc.matrix_mul
  apply continuous_iff_continuousAt.mpr
  intro y
  exact (JointTopology.Bundles.Frames.inv_at
    ((isUnit_iff_isUnit_det _).mp (abs_unit (hu y)))).comp (f := fun z => CFC.abs (A z)) (c.comp hc).continuousAt

theorem polar_intertwines {A B : M} (ha : IsUnit A) (hb : IsUnit B)
    (u v : U K n) (e : A * u.val = v.val * B) :
    polar A ha * u = v * polar B hb := by
  have absB : CFC.abs B = star u.val * CFC.abs A * u.val := by
    apply CFC.sqrt_unique _ (star_left_conjugate_nonneg (CFC.abs_nonneg _) _)
    calc
      _ = star u.val * CFC.abs A * (u.val * star u.val) * CFC.abs A * u.val := by
        simp only [Matrix.mul_assoc]
      _ = star u.val * (CFC.abs A * CFC.abs A) * u.val := by
        rw [u.property.2,Matrix.mul_one,Matrix.mul_assoc (star _)]
      _ = star (A * u.val) * (A * u.val) := by
        rw [CFC.abs_mul_abs,star_mul]; simp only [Matrix.mul_assoc]
      _ = star B * B := by
        rw [e,star_mul,Matrix.mul_assoc,← Matrix.mul_assoc (star v.val),v.property.1,Matrix.one_mul]
  have comm : u.val * CFC.abs B = CFC.abs A * u.val := by
    rw [absB, ← Matrix.mul_assoc,← Matrix.mul_assoc,u.property.2,Matrix.one_mul]
  apply Subtype.ext
  apply (abs_unit hb).mul_right_cancel
  change (A * (CFC.abs A)⁻¹) * u.val * CFC.abs B = v.val * (B * (CFC.abs B)⁻¹) * CFC.abs B
  rw [Matrix.mul_assoc,comm,← Matrix.mul_assoc,polar_eq ha,Matrix.mul_assoc v.val,polar_eq hb,e]
end Polar

open private fromGauge from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_6
variable {E F : PlaneBundle K (Sphere r)}
theorem iso_gauge {g h : T K b n} (hg : Glued g E) (hh : Glued h F) (e : E.Iso F) :
    Gauge b g.map h.map false := by
  obtain ⟨f,hf,tf⟩ := hg
  obtain ⟨k,hk,tk⟩ := hh
  let p := fiberIso e
  let a (i : Bool) (x : Cap r i) := (k i x).trans ((p x.val).symm.trans (f i x).symm)
  let A (i : Bool) (x : Cap r i) := LinearMap.toMatrix' (a i x).toLinearMap
  have app (i x v) : (A i x).mulVec v = a i x v := by simp [A]
  have hu (i x) : IsUnit (A i x) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    rw [show (A i x).mulVec = a i x from funext (app i x)]
    exact (a i x).injective
  have ca (i) : Continuous (A i) := by
    apply continuous_matrix
    intro l j
    let v : Fin n → K := Pi.single j 1
    have ck : Continuous (fun x : Cap r i => F.point x.val (k i x v)) :=
      (hk i).comp (continuous_id.prodMk continuous_const)
    have ct := hom_cont e.inv _ _ ck
    exact (continuous_apply l).comp ((show RegularFrame f from hf).coords
      (x := fun x : Cap r i => x) continuous_id _ ct)
  have eq (x : Rim r) :
      A true (edge true x) * (h.map x).val = (g.map x).val * A false (edge false x) := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,app,app]
    apply (f true (edge true x)).injective
    rw [← tf]
    simp only [a,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,tk]
    exact ((f false (edge false x)).apply_symm_apply _).symm
  let u : ∀ i : Bool, C(Cap r i,U K n) := fun i =>
    ⟨_,continuous_polar (A i) (hu i) (ca i)⟩
  have comm (x : Rim r) :
      u true (edge true x) * h.map x = g.map x * u false (edge false x) :=
    polar_intertwines (hu _ _) (hu _ _) _ _ (eq x)
  refine ⟨u,?_,by simp,?_⟩
  · simpa [g.point,h.point] using comm b
  · intro x
    rw [mul_assoc,eq_inv_mul_iff_mul_eq]
    exact comm x

theorem iso_after_step (hc : StableConjugation K) {g h : T K b n}
    (hg : Glued g E) (hh : Glued h F) (e : E.Iso F) (i : Inc K n) (hi : Standard i) :
    Nonempty ((i.comp g).BasedHomotopy (i.comp h)) := by
  obtain ⟨a,_,ha⟩ := fromGauge (g := g) (h := h) (iso_gauge hg hh e)
  exact ContinuousMap.HomotopicRel.trans (hc a g i hi)
    (ContinuousMap.HomotopicRel.comp_continuousMap ha i.map)

end IndexGeometry.TOP05.ClassicalGroups
end

noncomputable section
namespace IndexGeometry.TOP05.ClassicalGroups
open JointTopology.Bundles.Clutch P202Specs.Topology Matrix
open Transport BundleKSpec
variable {K : Type} [RCLike K] {n r m : ℕ} {b : Rim r}

def homSetoid (K : Type) [RCLike K] (b : Rim r) (n : ℕ) : Setoid (T K b n) :=
  ⟨fun g h => Nonempty (g.BasedHomotopy h),
    fun _ => ContinuousMap.HomotopicRel.refl _,
    fun H => ContinuousMap.HomotopicRel.symm H,
    fun H J => ContinuousMap.HomotopicRel.trans H J⟩

def Classes (K : Type) [RCLike K] (b : Rim r) (n : ℕ) := Quotient (homSetoid K b n)
def cls (g : T K b n) : Classes K b n := Quotient.mk _ g
theorem cls_eq {g h : T K b n} : cls g = cls h ↔ Nonempty (g.BasedHomotopy h) :=
  Quotient.eq

instance : Zero (Classes K b n) := ⟨cls (neutral K b n)⟩
instance : Add (Classes K b n) := ⟨Quotient.map₂ product (by
  rintro g g' ⟨H⟩ h h' ⟨J⟩
  exact ⟨{ toFun := fun z => H z * J z
           continuous_toFun := by fun_prop
           map_zero_left := fun x => congrArg₂ (· * ·) (H.map_zero_left x) (J.map_zero_left x)
           map_one_left := fun x => congrArg₂ (· * ·) (H.map_one_left x) (J.map_one_left x)
           prop' := fun t x hx => congrArg₂ (· * ·) (H.prop' t x hx) (J.prop' t x hx) }⟩)⟩
instance : Neg (Classes K b n) := ⟨Quotient.map inverseT (by
  rintro g g' ⟨H⟩
  exact ⟨{ toFun := fun z => (H z)⁻¹
           continuous_toFun := by fun_prop
           map_zero_left := fun x => congrArg Inv.inv (H.map_zero_left x)
           map_one_left := fun x => congrArg Inv.inv (H.map_one_left x)
           prop' := fun t x hx => congrArg Inv.inv (H.prop' t x hx) }⟩)⟩

instance classesGroup : AddGroup (Classes K b n) where
  add_assoc := by
    rintro ⟨g⟩ ⟨h⟩ ⟨k⟩
    exact congrArg cls (show product (product g h) k = product g (product h k) from
      t_ext fun x => mul_assoc (g.map x) (h.map x) (k.map x))
  zero_add := by
    rintro ⟨g⟩
    exact congrArg cls (show product (neutral K b n) g = g from t_ext fun x => one_mul (g.map x))
  add_zero := by
    rintro ⟨g⟩
    exact congrArg cls (show product g (neutral K b n) = g from t_ext fun x => mul_one (g.map x))
  neg_add_cancel := by
    rintro ⟨g⟩
    exact congrArg cls (show product (inverseT g) g = neutral K b n from
      t_ext fun x => inv_mul_cancel (g.map x))
  nsmul := nsmulRec
  zsmul := zsmulRec

def step (K : Type) [RCLike K] (n : ℕ) := (inclusion K n).choose
theorem step_std : Standard (step K n) := (inclusion K n).choose_spec

def push (K : Type) [RCLike K] (b : Rim r) (n : ℕ) : Classes K b n →+ Classes K b (n+1) where
  toFun := Quotient.map ((step K n).comp ·) (fun _ _ H =>
    ContinuousMap.HomotopicRel.comp_continuousMap H (step K n).map)
  map_zero' := congrArg cls (show (step K n).comp (neutral K b n) = neutral K b (n+1) from
    t_ext fun _ => (step K n).point)
  map_add' := by
    rintro ⟨g⟩ ⟨h⟩
    exact congrArg cls (inc_product _ step_std g h)

variable {j d N : ℕ}
theorem push_bij {b : Rim (j+1)} (hs : StableAt K j d b) (hn : d ≤ n) :
    Function.Bijective (push K b n) := by
  obtain ⟨s,t⟩ := hs n hn _ step_std
  constructor
  · rintro ⟨g⟩ ⟨h⟩ e
    exact cls_eq.mpr (t g h (cls_eq.mp e))
  · rintro ⟨h⟩
    obtain ⟨g,hg⟩ := s h
    exact ⟨cls g,cls_eq.mpr hg⟩

def raiseClass (K : Type) [RCLike K] (b : Rim r) (h : n ≤ N) :
    Classes K b n →+ Classes K b N :=
  Nat.leRec (motive := fun k _ => Classes K b n →+ Classes K b k)
    (.id _) (fun {_} _ f => (push K b _).comp f) h

theorem raise_step (h : n+1 ≤ N) (x : Classes K b n) :
    raiseClass K b h (push K b n x) = raiseClass K b (Nat.le_of_succ_le h) x := by
  induction N,h using Nat.le_induction with
  | base =>
    unfold raiseClass
    rw [Nat.leRec_self,Nat.leRec_succ _ _ (le_refl n),Nat.leRec_self]
    rfl
  | succ k hk ih =>
    unfold raiseClass at *
    rw [Nat.leRec_succ _ _ hk,Nat.leRec_succ _ _ (Nat.le_of_succ_le hk)]
    simp only [AddMonoidHom.comp_apply,ih]

variable {b : Rim (j+1)} (hs : StableAt K j d b) (hd : d ≤ N)
def lowerClass (hs : StableAt K j d b) (hd : d ≤ N) (h : N ≤ n) :
    Classes K b n →+ Classes K b N :=
  Nat.leRec (motive := fun k _ => Classes K b k →+ Classes K b N)
    (.id _) (fun {k} hk f => f.comp (AddEquiv.ofBijective (push K b k)
      (push_bij hs (hd.trans hk))).symm.toAddMonoidHom) h

def code (hs : StableAt K j d b) (hd : d ≤ N) (n : ℕ) : Classes K b n →+ Classes K b N :=
  if h : n ≤ N then raiseClass K b h else lowerClass hs hd (by omega)

theorem code_self (x : Classes K b N) : code hs hd N x = x := by
  rw [code,dite_eq_left le_rfl,raiseClass,Nat.leRec_self]; rfl

theorem code_step (x : Classes K b n) : code hs hd (n+1) (push K b n x) = code hs hd n x := by
  by_cases h : n+1 ≤ N
  · rw [code,dite_eq_left h,code,dite_eq_left (Nat.le_of_succ_le h),raise_step]
  have hn : N ≤ n := by omega
  rw [code,dite_eq_right h,lowerClass,Nat.leRec_succ _ _ hn,AddMonoidHom.comp_apply]
  let e := AddEquiv.ofBijective (push K b n) (push_bij hs (hd.trans hn))
  change lowerClass hs hd hn (e.symm (e x)) = _
  rw [e.symm_apply_apply]
  rcases hn.eq_or_lt with rfl|lt
  · rw [code_self,lowerClass,Nat.leRec_self]; rfl
  · rw [code,dite_eq_right (not_le.mpr lt)]

end IndexGeometry.TOP05.ClassicalGroups
end

noncomputable section
namespace IndexGeometry.TOP05.ClassicalGroups
open JointTopology.Bundles.Clutch P202Specs.Topology Matrix
open Transport BundleKSpec
variable {K : Type} [RCLike K] {n m j d N : ℕ} {b : Rim (j+1)}
variable (hs : StableAt K j d b) (hd : d ≤ N) (hc : StableConjugation K)

theorem code_eq {g h : T K b n}
    (H : Nonempty (((step K n).comp g).BasedHomotopy ((step K n).comp h))) :
    code hs hd n (cls g) = code hs hd n (cls h) := by
  rw [← code_step hs hd (cls g),← code_step hs hd (cls h)]
  exact congrArg _ (cls_eq.mpr H)

include hc in
theorem code_perm (g : T K b n) (h : T K b m) (e : Fin n ≃ Fin m)
    (he : ∀ x, (g.map x).val = (h.map x).val.submatrix e e) :
    code hs hd n (cls g) = code hs hd m (cls h) := by
  have en : n = m := by simpa using Fintype.card_congr e
  subst m
  let i := Equiv.refl (Fin n)
  let c : U K n := ⟨(1 : Matrix (Fin n) (Fin n) K).submatrix i e,
    submatrix_equiv_mem_unitary.mpr (by simp)⟩
  have eq : (conjMap c).comp h = g := by
    apply t_ext
    intro x
    change c⁻¹ * h.map x * c = _
    rw [mul_assoc,inv_mul_eq_iff_eq_mul]
    apply Subtype.ext
    rw [UnitaryGroup.mul_val,UnitaryGroup.mul_val,he]
    change (h.map x).val.submatrix i i * (1 : Matrix (Fin n) (Fin n) K).submatrix i e =
      (1 : Matrix (Fin n) (Fin n) K).submatrix i e * (h.map x).val.submatrix e e
    rw [submatrix_mul_equiv,submatrix_mul_equiv,Matrix.mul_one,Matrix.one_mul]
  rw [← eq]
  exact (code_eq hs hd (hc c h _ step_std)).symm

include hc in
theorem code_swap (g : T K b n) (h : T K b m) :
    code hs hd _ (cls (diagT g h)) = code hs hd _ (cls (diagT h g)) := by
  apply code_perm hs hd hc _ _ (finSumFinEquiv.symm.trans
    ((Equiv.sumComm _ _).trans finSumFinEquiv))
  intro x
  change (diagU (g.map x) (h.map x)).val =
    (diagU (h.map x) (g.map x)).val.submatrix _ _
  simp only [diagU,submatrix_submatrix,Function.comp_def,Equiv.trans_apply,
    Equiv.symm_apply_apply,Equiv.sumComm_apply]
  rw [← fromBlocks_submatrix_sum_swap_sum_swap (h.map x).val 0 0 (g.map x).val]
  rfl

theorem pad_zero (a : U K n) : diagU a (1 : U K 0) = a := by
  apply Subtype.ext
  ext i k
  change (diagU a (1 : U K 0)).val (i.castAdd 0) (k.castAdd 0) = _
  simp only [diagU,submatrix_apply,finSumFinEquiv_symm_apply_castAdd]
  simp

theorem pad_succ (a : U K n) :
    diagU a (1 : U K (m+1)) = diagU (diagU a (1 : U K m)) (1 : U K 1) := by
  apply Subtype.ext
  ext i k
  refine Fin.lastCases ?_ (fun u => ?_) i <;>
    refine Fin.lastCases ?_ (fun v => ?_) k
  · change (diagU a (1 : U K (m+1))).val (Fin.natAdd n (Fin.last m))
      (Fin.natAdd n (Fin.last m)) = _
    simp only [diagU,submatrix_apply,
      finSumFinEquiv_symm_apply_natAdd]
    simp
  · refine Fin.addCases (fun p => ?_) (fun p => ?_) v
    · change (diagU a (1 : U K (m+1))).val (Fin.natAdd n (Fin.last m)) (p.castAdd (m+1)) = _
      simp only [diagU,submatrix_apply,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_castSucc,
        finSumFinEquiv_symm_apply_natAdd]
      simp
    · change (diagU a (1 : U K (m+1))).val (Fin.natAdd n (Fin.last m)) (Fin.natAdd n p.castSucc) = _
      simp only [diagU,submatrix_apply,finSumFinEquiv_symm_apply_castSucc,
        finSumFinEquiv_symm_apply_natAdd]
      simp [Matrix.one_apply]
      exact (Fin.castSucc_ne_last p).symm
  · refine Fin.addCases (fun p => ?_) (fun p => ?_) u
    · change (diagU a (1 : U K (m+1))).val (p.castAdd (m+1)) (Fin.natAdd n (Fin.last m)) = _
      simp only [diagU,submatrix_apply,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_castSucc,
        finSumFinEquiv_symm_apply_natAdd]
      simp
    · change (diagU a (1 : U K (m+1))).val (Fin.natAdd n p.castSucc) (Fin.natAdd n (Fin.last m)) = _
      simp only [diagU,submatrix_apply,finSumFinEquiv_symm_apply_castSucc,
        finSumFinEquiv_symm_apply_natAdd]
      simp
  · refine Fin.addCases (fun p => ?_) (fun p => ?_) u <;>
      refine Fin.addCases (fun q => ?_) (fun q => ?_) v
    · change (diagU a (1 : U K (m+1))).val (p.castAdd (m+1)) (q.castAdd (m+1)) = _
      simp only [diagU,submatrix_apply,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_castSucc]
      simp
    · change (diagU a (1 : U K (m+1))).val (p.castAdd (m+1)) (Fin.natAdd n q.castSucc) = _
      simp only [diagU,submatrix_apply,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_castSucc,
        finSumFinEquiv_symm_apply_natAdd]
      simp
    · change (diagU a (1 : U K (m+1))).val (Fin.natAdd n p.castSucc) (q.castAdd (m+1)) = _
      simp only [diagU,submatrix_apply,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_castSucc,
        finSumFinEquiv_symm_apply_natAdd]
      simp
    · change (diagU a (1 : U K (m+1))).val (Fin.natAdd n p.castSucc) (Fin.natAdd n q.castSucc) = _
      simp only [diagU,submatrix_apply,finSumFinEquiv_symm_apply_castSucc,
        finSumFinEquiv_symm_apply_natAdd]
      simp [Matrix.one_apply]

theorem code_pad (g : T K b n) (m : ℕ) :
    code hs hd _ (cls (diagT g (neutral K b m))) = code hs hd n (cls g) := by
  induction m with
  | zero =>
    rw [show diagT g (neutral K b 0) = g from t_ext fun x => pad_zero (g.map x)]
    rfl
  | succ m ih =>
    have he : diagT g (neutral K b (m+1)) =
        (step K (n+m)).comp (diagT g (neutral K b m)) := by
      rw [diag_inc _ step_std]
      exact t_ext fun x => pad_succ (g.map x)
    rw [he]
    exact (code_step hs hd (cls (diagT g (neutral K b m)))).trans ih

include hc in
theorem code_diag (g : T K b n) (h : T K b m) :
    code hs hd _ (cls (diagT g h)) = code hs hd n (cls g) + code hs hd m (cls h) := by
  have e : diagT g h = product (diagT g (neutral K b m)) (diagT (neutral K b n) h) := by
    apply t_ext
    intro x
    change diagU (g.map x) (h.map x) = diagU (g.map x) 1 * diagU 1 (h.map x)
    rw [← diagU_mul,mul_one,one_mul]
  rw [e]
  change code hs hd _ (cls (diagT g (neutral K b m)) + cls (diagT (neutral K b n) h)) = _
  rw [map_add,code_pad,code_swap hs hd hc,code_pad]

include hc in
theorem code_iso {E F : PlaneBundle K (Sphere (j+1))} {g : T K b n} {h : T K b m}
    (hg : Glued g E) (hh : Glued h F) (e : E.Iso F) :
    code hs hd n (cls g) = code hs hd m (cls h) := by
  have eq := rank_iso e b.val
  rw [glued_rank g hg,glued_rank h hh] at eq
  subst m
  exact code_eq hs hd (iso_after_step hc hg hh e _ step_std)

include hc hs hd in
theorem clutch_injective (g h : T K b N) (e : clutchClass g = clutchClass h) :
    Nonempty (g.BasedHomotopy h) := by
  have comm (x y : Classes K b N) : x + y = y + x := by
    obtain ⟨a⟩ := x
    obtain ⟨c⟩ := y
    have eq := code_swap hs hd hc a c
    rw [code_diag hs hd hc,code_diag hs hd hc,code_self,code_self] at eq
    exact eq
  letI : AddCommGroup (Classes K b N) := { classesGroup with add_comm := comm }
  let X := Sphere (j+1)
  choose k f hf using (every_glued (K := K) b (by omega))
  let A : PlaneBundle K X → Classes K b N := fun E => code hs hd _ (cls (f E))
  have iso : ∀ {E F : PlaneBundle K X}, E.Iso F → A E = A F :=
    fun {E F} i => code_iso hs hd hc (hf E) (hf F) i
  have valA {E : PlaneBundle K X} {l : ℕ} {u : T K b l} (hu : Glued u E) :
      A E = code hs hd l (cls u) :=
    code_iso hs hd hc (hf E) hu (same_gluing hu hu).some
  have sumA (E F : PlaneBundle K X) : A (E.sum F) = A E + A F :=
    (valA (sum_glued (hf E) (hf F))).trans (code_diag hs hd hc _ _)
  have trivA : A (.trivial K X 0) = 0 :=
    (valA (trivial_glued K b 0)).trans (map_zero (code hs hd 0))
  obtain ⟨L,hL,_⟩ := BundleK.universal A iso sumA trivA
  have eq : ofBundle (gluedPlane g) - ofBundle (.trivial K _ N) =
      ofBundle (gluedPlane h) - ofBundle (.trivial K _ N) := congrArg Subtype.val e
  have he := congrArg L (sub_left_inj.mp eq)
  rw [hL,hL,valA (gluedPlane_glued g),valA (gluedPlane_glued h),
    code_self,code_self] at he
  exact cls_eq.mp he

include hc hs in
theorem clutching_of_range : Clutching K j d b := by
  refine ⟨fun _ g => clutchClass g,?_,fun _ => clutch_product hc,
    fun _ _ _ => clutch_homotopy,fun _ => clutch_inc,?_⟩
  · exact fun _ g => ⟨⟨_,gluedPlane_glued g⟩,fun _ => clutch_value⟩
  · intro k hk
    exact ⟨clutch_surjective hc hs hk,clutch_injective hs hk hc⟩

theorem clutching : clutchingType := fun _ b =>
  ⟨clutching_of_range (real_range b) stable_real,
   clutching_of_range (complex_range b) stable_complex⟩

end IndexGeometry.TOP05.ClassicalGroups
end
