import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSOFundamental
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BQuaternion
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BNumerable
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSphereConn
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MatrixModels
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section
namespace JointTopology.Bundles.Rotations
open Specs.GeoEleven.MatrixModels Specs.Geo0702.Core.Principal
open P202Specs.Topology JointTopology.Homotopy
open scoped Matrix.Norms.Operator Matrix Quaternion InnerProductSpace
open Specs.GeoEleven.QuaternionMatrices
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

private abbrev Two (X : Type) [TopologicalSpace X] (x : X) :=
  Nonempty (Pi1 X x ≃* Multiplicative (ZMod 2))

private theorem rankThree : PathConnectedSpace (Rot 3) ∧ Two (Rot 3) 1 := by
  obtain ⟨_,hs,_,_,_,p,_,_,_,hc,hp,hk,_⟩ := BQuaternion.quaternionCover
  refine ⟨hp.pathConnectedSpace hc.continuous, ?_⟩
  have hd : IsDiscrete (p.ker : Set UnitQuaternion) := isDiscrete_iff_discreteTopology.mpr (hc 1).1
  have hq := (hc.isQuotientMap hp).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hd
  let e := hq.fundamentalGroupEquiv (x := 1) ⟨1,map_one p⟩
  have hk2 : Nat.card p.ker = 2 := by
    let m : UnitQuaternion := ⟨-1, by simp⟩
    let a : p.ker := ⟨m,(hk m).2 (.inr rfl)⟩
    refine (Nat.card_eq_two_iff' 1).mpr ⟨a, ?_, ?_⟩
    · intro h
      have hh : (-1 : ℍ) = 1 := congrArg (fun z : p.ker => z.val.val) h
      have bad : (-1 : ℝ) = 1 := congrArg (fun q : ℍ => q.re) hh
      norm_num at bad
    · intro b hb
      rcases (hk b.val).mp b.property with h|h
      · exact (hb (Subtype.ext (Subtype.ext h))).elim
      · exact Subtype.ext (Subtype.ext h)
  refine ⟨mulEquivOfPrimeCardEq (p := 2) ?_ ?_⟩
  · exact (Nat.card_congr (MulOpposite.opEquiv.symm.trans
      (e.toEquiv.trans MulOpposite.opEquiv.symm))).trans hk2
  · change Nat.card (ZMod 2) = 2
    rw [Nat.card_eq_fintype_card, ZMod.card]

open C1_8.Spec C1_4.Spec

private theorem lowSequence {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    [CompactlyGeneratedSpace E] [CompactlyGeneratedSpace B]
    (p : C(E,B)) (hp : C1_5.Spec.IsSerreFibration p) (e : E)
    [PathConnectedSpace B] (h₁ : Subsingleton (HigherPi 1 B (p e)))
    (h₂ : Subsingleton (HigherPi 2 B (p e))) :
    Function.Bijective (higherInduced 0 (incl (pt p e))) ∧
    (PathConnectedSpace (F p e) → PathConnectedSpace E) := by
  obtain ⟨L,_,_,_,_,_,hker,hran,_,_,_,hcomp⟩ := C1_8.sequence p hp e
  refine ⟨⟨?_,fun a => (hran 0 a).2 (h₁.elim _ _)⟩,?_⟩
  · apply (injective_iff_map_eq_one _).2
    intro a ha
    obtain ⟨b,hb⟩ := (hker 0 a).2 ha
    obtain ⟨c,hc⟩ := (hker 0 1).2 (map_one _)
    exact hb.symm.trans ((congrArg _ (h₂.elim b c)).trans hc)
  · intro hf
    have sur : Function.Surjective (componentMap (incl (pt p e)).map) :=
      fun a => (hcomp a).2 (Subsingleton.elim _ _)
    exact pathConnectedSpace_iff_zerothHomotopy.mpr
      ⟨⟨ZerothHomotopy.mk e⟩,sur.subsingleton⟩

private theorem pointExt {X : Type} [TopologicalSpace X] {x : X} {f g : PointedMap X X x x} (h : f.map = g.map) : f = g := by
  cases f; cases g; congr

private theorem transportTwo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (e : X ≃ₜ Y) (he : e x = y) (h : Two X x) : Two Y y := by
  let f : PointedMap X Y x y := ⟨⟨e,e.continuous⟩,he⟩
  let g : PointedMap Y X y x := ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr he.symm⟩
  have l : g.comp f = PointedMap.id x := by
    apply pointExt
    exact ContinuousMap.ext e.symm_apply_apply
  have r : f.comp g = PointedMap.id y := by
    apply pointExt
    exact ContinuousMap.ext e.apply_symm_apply
  have bij : Function.Bijective (higherInduced 0 g) := by
    have a := P202.Topology.higherInduced_comp 0 f g
    have b := P202.Topology.higherInduced_comp 0 g f
    rw [l,P202.Topology.higherInduced_id] at a
    rw [r,P202.Topology.higherInduced_id] at b
    exact ⟨Function.LeftInverse.injective (g := higherInduced 0 f)
      (fun z => DFunLike.congr_fun b.symm z),fun z => ⟨_,DFunLike.congr_fun a.symm z⟩⟩
  exact ⟨(higherPiOneEquiv y).symm.trans ((MulEquiv.ofBijective _ bij).trans
    ((higherPiOneEquiv x).trans h.some))⟩

private theorem principalOfSections {G H X : Type} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (p : C(G,X)) (j : H →* G) (e : H ≃ₜ F p 1) (ej : ∀ h, (e h).val = j h)
    (act : ∀ g h, p (g * j h) = p g)
    (diff : ∀ g k, p g = p k → p (g⁻¹ * k) = p 1)
    (sec : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ s : C(U,G), ∀ y, p (s y) = y.val) :
    ∃ P : PrincipalBundle H X G, P.proj = p ∧ NumerablePrincipal P := by
  let A : RightAction H G :=
    ⟨fun g h => g * j h, by simp, fun g h k => by simp [mul_assoc]⟩
  have cj : Continuous j := by
    rw [show (j : H → G) = fun h => (e h).val from funext fun h => (ej h).symm]
    exact continuous_subtype_val.comp e.continuous
  have charts (x : X) : ∃ c : PrincipalChart p A, x ∈ c.baseSet := by
    obtain ⟨U,ho,hx,s,hs⟩ := sec x
    let D := p ⁻¹' U
    let b : D → U := fun z => ⟨p z.val,z.property⟩
    have cb : Continuous b := (p.continuous.comp continuous_subtype_val).subtype_mk _
    let d : D → F p 1 := fun z => ⟨(s (b z))⁻¹ * z.val,diff _ _ (hs (b z))⟩
    let a : D → H := fun z => e.symm (d z)
    have ca : Continuous a := e.symm.continuous.comp
      ((s.continuous.comp cb).inv.mul continuous_subtype_val |>.subtype_mk _)
    have ja (z : D) : j (a z) = (s (b z))⁻¹ * z.val :=
      (ej _).symm.trans (congrArg Subtype.val (e.apply_symm_apply (d z)))
    let t : U × H → D := fun z => ⟨s z.1 * j z.2,show p _ ∈ U by
      rw [act,hs]; exact z.1.property⟩
    have bt (z : U × H) : b (t z) = z.1 := Subtype.ext ((act _ _).trans (hs _))
    have inj : Function.Injective j := fun h k eq => e.injective
      (Subtype.ext ((ej h).trans (eq.trans (ej k).symm)))
    let T : D ≃ₜ U × H := {
      toFun := fun z => (b z,a z)
      invFun := t
      continuous_toFun := cb.prodMk ca
      continuous_invFun := ((s.continuous.comp continuous_fst).mul
        (cj.comp continuous_snd)).subtype_mk _
      left_inv := fun z => Subtype.ext (show s (b z) * j (a z) = z.val by rw [ja,mul_inv_cancel_left])
      right_inv := fun z => Prod.ext (bt z) (inj (show j (a (t z)) = j z.2 by
        rw [ja,bt]; exact inv_mul_cancel_left _ _)) }
    refine ⟨⟨U,ho,T,fun _ => rfl,?_⟩,hx⟩
    intro z h hz
    let w : D := ⟨z.val * j h,hz⟩
    have bw : b w = b z := Subtype.ext (act _ _)
    change a w = a z * h
    apply inj
    rw [map_mul,ja,ja,bw,mul_assoc]
  choose c hc using charts
  let P : PrincipalBundle H X G :=
    ⟨inferInstance,p,p.continuous,A,continuous_fst.mul (cj.comp continuous_snd),
      act,Set.univ,fun x => ⟨c x,trivial,hc x⟩⟩
  exact ⟨P,rfl,X,fun x => (c x).baseSet,
    paracompactNumerable _ (fun x => (c x).isOpen_baseSet) (fun x => ⟨x,hc x⟩),
    fun x => ⟨c x,rfl⟩⟩

variable {n : ℕ}
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
private def mat (g : Rot n) : Mat n := g.val.val
private theorem matInj : Function.Injective (@mat n) :=
  fun _ _ h => Subtype.ext (Units.ext h)
private theorem matEmb : Topology.IsEmbedding (@mat n) :=
  GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding (SOValue n)
private theorem orth (g : Rot n) : (mat g)ᵀ * mat g = 1 ∧ (mat g).det = 1 :=
  (GeoEleven.MatrixModels.mem_SO _).mp g.property
private def make (A : Mat n) (h : Aᵀ * A = 1) (d : A.det = 1) : Rot n :=
  ⟨⟨A,Aᵀ,mul_eq_one_comm.mp h,h⟩,(GeoEleven.MatrixModels.mem_SO _).mpr ⟨h,d⟩⟩

private def col (g : Rot (n+1)) : V (n+1) :=
  WithLp.toLp 2 (fun i => mat g i (Fin.last n))

private def project (n : ℕ) : C(Rot (n+1), Base n) where
  toFun g := ⟨col g,by
    rw [Metric.mem_sphere,dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq,one_pow]
    simpa [Matrix.mul_apply,sq,col] using
      congrArg (fun A : Mat (n+1) => A (Fin.last n) (Fin.last n)) (orth g).1⟩
  continuous_toFun := ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => matEmb.continuous.matrix_elem i (Fin.last n))).subtype_mk _

private def block (A : Mat n) : Mat (n+1) :=
  Matrix.of (Fin.snoc (α := fun _ => Fin (n+1) → ℝ)
    (fun i => Fin.snoc (α := fun _ => ℝ) (A i) 0)
    (Fin.snoc (α := fun _ => ℝ) (fun _ => 0) 1))

@[simp] private theorem block_cc (A : Mat n) (i j : Fin n) :
    block A i.castSucc j.castSucc = A i j := by simp [block]
@[simp] private theorem block_cl (A : Mat n) (i : Fin n) :
    block A i.castSucc (Fin.last n) = 0 := by simp [block]
@[simp] private theorem block_lc (A : Mat n) (i : Fin n) :
    block A (Fin.last n) i.castSucc = 0 := by simp [block]
@[simp] private theorem block_ll (A : Mat n) :
    block A (Fin.last n) (Fin.last n) = 1 := by simp [block]

private theorem block_one : block (1 : Mat n) = 1 := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [Matrix.one_apply,Ne.symm (Fin.castSucc_ne_last _)]

private theorem block_mul (A B : Mat n) : block (A * B) = block A * block B := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

private theorem block_trans (A : Mat n) : block Aᵀ = (block A)ᵀ := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp

private theorem block_det (A : Mat n) : (block A).det = A.det := by
  have sub : (block A).submatrix Fin.castSucc Fin.castSucc = A := by ext; simp
  rw [Matrix.det_succ_column _ (Fin.last n),Fin.sum_univ_castSucc]
  simp [Fin.succAbove_last,sub,pow_add,← mul_pow]

private def embed (n : ℕ) : Rot n →* Rot (n+1) where
  toFun g := make (block (mat g))
    (by rw [← block_trans,← block_mul,(orth g).1,block_one])
    ((block_det _).trans (orth g).2)
  map_one' := matInj block_one
  map_mul' g h := matInj (block_mul (mat g) (mat h))

private theorem project_mul (g : Rot (n+1)) (h : Rot n) :
    project n (g * embed n h) = project n g := by
  apply Subtype.ext
  ext i
  change (mat g * block (mat h)) i (Fin.last n) = mat g i (Fin.last n)
  simp [Matrix.mul_apply,Fin.sum_univ_castSucc]

private theorem project_diff (g k : Rot (n+1)) (h : project n g = project n k) :
    project n (g⁻¹ * k) = project n 1 := by
  have eq (i) : mat k i (Fin.last n) = mat g i (Fin.last n) :=
    congrArg (fun x : Base n => x.val i) h.symm
  rw [← inv_mul_cancel g]
  apply Subtype.ext
  ext i
  change (mat g⁻¹ * mat k) i (Fin.last n) = (mat g⁻¹ * mat g) i (Fin.last n)
  simp only [Matrix.mul_apply,eq]

private def minor (g : Rot (n+1)) : Mat n := (mat g).submatrix Fin.castSucc Fin.castSucc

private theorem block_minor (g : F (project n) 1) : block (minor g.val) = mat g.val := by
  have last (i) : mat g.val i (Fin.last n) = (1 : Mat (n+1)) i (Fin.last n) :=
    congrArg (fun x : Base n => x.val i) g.property
  have row (j : Fin n) : mat g.val (Fin.last n) j.castSucc = 0 := by
    have h := congrArg (fun A : Mat (n+1) => A (Fin.last n) j.castSucc) (orth g.val).1
    simpa [Matrix.mul_apply, Fin.sum_univ_castSucc,last,Matrix.one_apply,
      Ne.symm (Fin.castSucc_ne_last _)] using h
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [minor,row,last]

private def restrictRot (g : F (project n) 1) : Rot n :=
  make (minor g.val) (by
    have h := (orth g.val).1
    rw [← block_minor g,← block_trans,← block_mul] at h
    ext i j
    simpa [Matrix.one_apply] using
      congrArg (fun A : Mat (n+1) => A i.castSucc j.castSucc) h)
    (by rw [← block_det,block_minor]; exact (orth g.val).2)

private def fiberEquiv (n : ℕ) : Rot n ≃ₜ F (project n) 1 where
  toFun h := ⟨embed n h,by change project n (embed n h) = project n 1; simpa only [one_mul] using project_mul 1 h⟩
  invFun := restrictRot
  left_inv h := by
    apply matInj
    ext i j
    exact block_cc _ _ _
  right_inv g := Subtype.ext (matInj (block_minor g))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply matEmb.isInducing.continuous_iff.mpr
    change Continuous (fun h : Rot n => block (mat h))
    apply continuous_matrix
    intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp only [block_cc,block_ll,block_cl,block_lc] <;>
      first | exact continuous_const | exact matEmb.continuous.matrix_elem _ _
  continuous_invFun := by
    apply matEmb.isInducing.continuous_iff.mpr
    exact continuous_matrix fun i j =>
      (matEmb.continuous.comp continuous_subtype_val).matrix_elem i.castSucc j.castSucc

open scoped RealInnerProductSpace
open Submodule

private def reflect (v : V n) := (ℝ ∙ v)ᗮ.reflection
private theorem reflect_det (v : V n) (h : v ≠ 0) :
    LinearMap.det (reflect v).toLinearMap = -1 := by
  rw [reflect,det_reflection,orthogonal_orthogonal,finrank_span_singleton h,pow_one]

private def coord (f : V n ≃ₗᵢ[ℝ] V n) : Mat n :=
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  LinearMap.toMatrix b.toBasis b.toBasis f.toLinearMap

private theorem coord_apply (f : V n ≃ₗᵢ[ℝ] V n) (i j : Fin n) :
    coord f i j = f (EuclideanSpace.single j 1) i := by
  simp [coord,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply]

private theorem coord_orth (f : V n ≃ₗᵢ[ℝ] V n) : (coord f)ᵀ * coord f = 1 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h : (coord f)ᴴ * coord f = 1 := (f.toMatrix_mem_unitaryGroup b b).1
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

private theorem contReflect {X : Type} [TopologicalSpace X] (u : X → V n)
    (hu : Continuous u) (hn : ∀ x, u x ≠ 0) (v : V n) :
    Continuous (fun x => reflect (u x) v) := by
  simp only [reflect,reflection_orthogonal_apply,reflection_singleton_apply]
  have hd := (hu.inner (continuous_const (y := v))).div (hu.norm.pow 2)
    (fun x => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hn x)))
  exact ((hd.smul hu).const_smul (2 : ℕ) |>.sub continuous_const).neg

private def north (n : ℕ) : V (n+1) := EuclideanSpace.single (Fin.last n) 1
private theorem north_norm : ‖north n‖ = 1 := by simp [north,EuclideanSpace.single]

private theorem intermediate (hn : 3 ≤ n) (x : Base n) :
    ∃ w : V (n+1), ‖w‖ = 1 ∧ north n ≠ w ∧ w ≠ x.val := by
  let i := (⟨0,by omega⟩ : Fin n).castSucc
  let a : V (n+1) := EuclideanSpace.single i 1
  have ha : ‖a‖ = 1 := by simp [a,EuclideanSpace.single]
  have hz : a (Fin.last n) = 0 := by
    simp [a,i,EuclideanSpace.single,PiLp.single_apply,show n ≠ 0 by omega]
  have ho : north n (Fin.last n) = 1 := by simp [north,EuclideanSpace.single]
  by_cases h : a = x.val
  · refine ⟨-a,by rw [norm_neg,ha],fun he => ?_,fun he => ?_⟩
    · rw [he,PiLp.neg_apply,hz] at ho
      norm_num at ho
    · rw [← h] at he
      have bad := congrArg (fun y : V (n+1) => y i) he
      norm_num [a,EuclideanSpace.single] at bad
  · refine ⟨a,ha,fun he => ?_,h⟩
    rw [he,hz] at ho
    norm_num at ho

/-- Reflect the last basis vector to a fixed intermediate point, then
reflect that point to the variable target. Both normals stay nonzero. -/
private theorem sections (hn : 3 ≤ n) (x : Base n) :
    ∃ U : Set (Base n), IsOpen U ∧ x ∈ U ∧ ∃ s : C(U,Rot (n+1)),
      ∀ y, project n (s y) = y.val := by
  obtain ⟨w,hw,hnw,hx⟩ := intermediate hn x
  let U : Set (Base n) := {y | w ≠ y.val}
  refine ⟨U,isOpen_ne_fun continuous_const continuous_subtype_val,hx,?_⟩
  let u (y : U) := w - y.val.val
  have hu : Continuous u := continuous_const.sub (continuous_subtype_val.comp continuous_subtype_val)
  have nz (y : U) : u y ≠ 0 := sub_ne_zero.mpr y.property
  let a := reflect (north n - w)
  let f (y : U) := a.trans (reflect (u y))
  have det (y : U) : (coord (f y)).det = 1 := by
    rw [coord,LinearMap.det_toMatrix]
    change LinearMap.det ((reflect (u y)).toLinearMap.comp a.toLinearMap) = 1
    rw [LinearMap.det_comp,reflect_det _ (nz y),reflect_det _ (sub_ne_zero.mpr hnw)]
    norm_num
  let s (y : U) := make (coord (f y)) (coord_orth _) (det y)
  have cs : Continuous s := by
    apply matEmb.isInducing.continuous_iff.mpr
    change Continuous (fun y => coord (f y))
    apply continuous_matrix
    intro i j
    simp only [coord_apply]
    exact (EuclideanSpace.proj i).continuous.comp
      (contReflect u hu nz (a (EuclideanSpace.single j 1)))
  refine ⟨⟨s,cs⟩,fun y => ?_⟩
  have hy : ‖y.val.val‖ = 1 := by
    simp [Metric.mem_sphere]
  have hit : f y (north n) = y.val.val := by
    change (reflect (w - y.val.val)) (reflect (north n - w) (north n)) = _
    rw [reflect,reflect,reflection_sub (north_norm.trans hw.symm),
      reflection_sub (hw.trans hy.symm)]
  apply Subtype.ext
  ext i
  change coord (f y) i (Fin.last n) = y.val.val i
  rw [coord_apply]
  exact congrArg (fun v : V (n+1) => v i) hit

private theorem bundle (hn : 3 ≤ n) :
    ∃ P : PrincipalBundle (Rot n) (Base n) (Rot (n+1)),
      P.proj = project n ∧ NumerablePrincipal P :=
  principalOfSections (project n) (embed n) (fiberEquiv n) (fun _ => rfl)
    project_mul project_diff (sections hn)

private theorem serreOfBundle {P : PrincipalBundle (Rot n) (Base n) (Rot (n+1))}
    (hP : NumerablePrincipal P) :
    C1_5.Spec.IsSerreFibration (⟨P.proj,P.continuous_proj⟩ : C(Rot (n+1),Base n)) :=
  Covering.serre (Covering.principal.{0,0} P hP).1.2.2

private theorem stability (hn : 3 ≤ n) :
    Function.Bijective (higherInduced 0 (incl (pt (project n) 1))) ∧
    (PathConnectedSpace (F (project n) 1) → PathConnectedSpace (Rot (n+1))) := by
  obtain ⟨P,h,hP⟩ := bundle hn
  have hp : C1_5.Spec.IsSerreFibration (project n) := by
    rw [show project n = (⟨P.proj,P.continuous_proj⟩ : C(Rot (n+1),Base n)) from
      ContinuousMap.ext (congrFun h.symm)]
    exact serreOfBundle hP
  obtain ⟨_,_,_,hc,hv⟩ := HSphereConn.sphere n (by omega)
  have : PathConnectedSpace (Base n) := hc (by omega)
  exact lowSequence _ hp 1 (hv 0 (by omega) _) (hv 1 (by omega) _)

theorem lastVector : lastVectorType := by
  intro n hn
  obtain ⟨_,_,_,_,hv⟩ := HSphereConn.sphere n (by omega)
  obtain ⟨P,h,hP⟩ := bundle hn
  refine ⟨fun x => ⟨hv 0 (by omega) x,hv 1 (by omega) x⟩,P,?_,hP,serreOfBundle hP,?_⟩
  · intro g i
    rw [h]
    rfl
  · rw [show (⟨P.proj,P.continuous_proj⟩ : C(Rot (n+1),Base n)) = project n from
      ContinuousMap.ext (congrFun h)]
    exact (stability hn).1

theorem fundamental : fundamentalType := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => exact rankThree
  | succ n hn ih =>
    obtain ⟨hc,ht⟩ := ih
    obtain ⟨bij,conn⟩ := stability hn
    have he : fiberEquiv n 1 = pt (project n) 1 := Subtype.ext (map_one (embed n))
    have hf := transportTwo (fiberEquiv n) he ht
    refine ⟨conn (fiberEquiv n).pathConnectedSpace,?_⟩
    exact ⟨(higherPiOneEquiv (1 : Rot (n+1))).symm.trans
      ((MulEquiv.ofBijective _ bij).symm.trans ((higherPiOneEquiv _).trans hf.some))⟩

end JointTopology.Bundles.Rotations
