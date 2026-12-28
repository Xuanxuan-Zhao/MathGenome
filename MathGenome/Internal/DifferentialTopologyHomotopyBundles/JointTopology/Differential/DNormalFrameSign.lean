import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSectionGeneral
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.QuotientBundles
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DNormalFrameSign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDoubles
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.MetricVolume
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.NormalFrame
open SmoothManifolds BundleData BundleOperationsData OrientationData SectionData
  Filter Topology Module DoubleData Matrix OrientationResults
open private blocks from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDoubles
universe u v w
set_option maxHeartbeats 450000
variable {m : ℕ}

theorem realSign_mul (x y : ℝ) : Real.sign (x*y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with hx|rfl|hx <;> rcases lt_trichotomy y 0 with hy|rfl|hy <;>
    simp_all [Real.sign_of_neg, Real.sign_of_pos, mul_neg_of_neg_of_pos,
      mul_neg_of_pos_of_neg, mul_pos_of_neg_of_neg]

section
variable {V : Type v} {W : Type w} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]
  (b d : Basis (Fin (m+m)) ℝ W) (p : Basis (Fin m) ℝ V) (A L : V →ₗ[ℝ] W)

theorem leftBlocks (C : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (P Q : Block m) : C * joinFrames P Q = joinFrames (C * P) (C * Q) := by
  ext i j
  cases j <;> simp [joinFrames, Matrix.mul_apply]

theorem ambientChange :
    zeroSign (b.reindex finSumFinEquiv.symm) p A L =
    Real.sign (b.det d) * zeroSign (d.reindex finSumFinEquiv.symm) p A L := by
  let e := b.reindex finSumFinEquiv.symm
  let g := d.reindex finSumFinEquiv.symm
  have h := Matrix.det_mul (e.toMatrix g)
    (joinFrames (LinearMap.toMatrix p g A) (LinearMap.toMatrix p g L))
  rw [leftBlocks, basis_toMatrix_mul_linearMap_toMatrix,
    basis_toMatrix_mul_linearMap_toMatrix, ← Basis.det_apply] at h
  have hd : e.det g = b.det d := by
    unfold e g
    rw [Basis.det_reindex]
    simp [Function.comp_def]
  rw [hd] at h
  exact (congrArg Real.sign h).trans (realSign_mul _ _)

theorem liftChange (e : Basis (Fin m ⊕ Fin m) ℝ W) (G : V →ₗ[ℝ] V) :
    zeroSign e p A (L.comp G) = zeroSign e p A L * Real.sign G.det := by
  have h := Matrix.det_mul (joinFrames (LinearMap.toMatrix p e A) (LinearMap.toMatrix p e L))
    (fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) (0 : Matrix (Fin m) (Fin m) ℝ)
      (0 : Matrix (Fin m) (Fin m) ℝ) (LinearMap.toMatrix p p G))
  rw [blocks, det_fromBlocks_zero₂₁, Matrix.mul_one, Matrix.mul_zero, Matrix.mul_zero,
    add_zero, zero_add, ← LinearMap.toMatrix_comp p p e, Matrix.det_one, one_mul,
    LinearMap.det_toMatrix] at h
  exact (congrArg Real.sign h).trans (realSign_mul _ _)

include p in
theorem liftExists {Q : Type w} [AddCommMonoid Q] [Module ℝ Q]
    (P : W →ₗ[ℝ] Q) (hp : Function.Surjective P) (D : V →ₗ[ℝ] Q) :
    ∃ L : V →ₗ[ℝ] W, P.comp L = D := by
  choose g hg using fun i => hp (D (p i))
  refine ⟨p.constr ℝ g, p.ext ?_⟩
  intro i
  simp [hg]

theorem zeroUnit (e : Basis (Fin m ⊕ Fin m) ℝ W)
    (ha : Function.Injective A)
    (hl : Function.Bijective ((LinearMap.range A).mkQ.comp L)) :
    zeroSign e p A L = -1 ∨ zeroSign e p A L = 1 := by
  let Q := (LinearMap.range A).mkQ
  have qa (v : V) : Q (A v) = 0 := by
    apply Submodule.Quotient.mk_eq_zero _ |>.mpr
    exact ⟨v,rfl⟩
  have bij : Function.Bijective (A.coprod L) := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨v,w⟩ h
      change A v + L w = 0 at h
      have hq := congrArg Q h
      rw [map_add,qa,zero_add,map_zero] at hq
      have hw : w = 0 := hl.1 (hq.trans (map_zero _).symm)
      subst w
      rw [map_zero,add_zero] at h
      exact Prod.ext (ha (h.trans (map_zero _).symm)) rfl
    · intro y
      obtain ⟨w,hw⟩ := hl.2 (Q y)
      have hy : y - L w ∈ LinearMap.range A := by
        rw [← Submodule.ker_mkQ (LinearMap.range A), LinearMap.mem_ker,map_sub,sub_eq_zero]
        exact hw.symm
      obtain ⟨v,hv⟩ := hy
      exact ⟨(v,w), (congrArg (· + L w) hv).trans (sub_add_cancel _ _)⟩
  let q := (p.prod p).map (LinearEquiv.ofBijective _ bij)
  have mat : joinFrames (LinearMap.toMatrix p e A) (LinearMap.toMatrix p e L) = e.toMatrix q := by
    ext i j
    cases j <;> simp [q,joinFrames,LinearMap.toMatrix_apply,Basis.toMatrix_apply,
      LinearMap.coprod_apply]
  unfold zeroSign orderedSign
  rw [mat,← Basis.det_apply]
  exact Real.sign_apply_eq_of_ne_zero _ (e.isUnit_det q).ne_zero
end

section
variable {V : Type v} {W : Type w} {Q : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Q] [Module ℝ Q]
  (P : W →ₗ[ℝ] Q) (A : V →ₗ[ℝ] W) (h : LinearMap.ker P = LinearMap.range A)
  (e : Basis (Fin m ⊕ Fin m) ℝ W) (p q : Basis (Fin m) ℝ V)
  (L K : V →ₗ[ℝ] W)
include h
theorem zeroSign_eq_of_projection_eq (he : P.comp L = P.comp K) :
    zeroSign e p A L = zeroSign e q A K := by
  refine DDoubles.independent e p q A L K ?_
  ext v
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← sub_eq_zero,← map_sub,
    ← LinearMap.mem_ker,Submodule.ker_mkQ,← h,LinearMap.mem_ker]
  rw [map_sub,sub_eq_zero]
  exact DFunLike.congr_fun he v

theorem zeroSign_unit_of_bijective_projection (ha : Function.Injective A) (hl : Function.Bijective (P.comp L)) :
    zeroSign e p A L = -1 ∨ zeroSign e p A L = 1 := by
  refine zeroUnit p A L e ha ?_
  constructor
  · intro v w hv
    apply hl.1
    change P (L v) = P (L w)
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker,h,← Submodule.ker_mkQ (LinearMap.range A),
      LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact hv
  · intro y
    obtain ⟨w,rfl⟩ := (LinearMap.range A).mkQ_surjective y
    obtain ⟨v,hv⟩ := hl.2 (P w)
    refine ⟨v,?_⟩
    rw [LinearMap.comp_apply,← sub_eq_zero,← map_sub,← LinearMap.mem_ker,
      Submodule.ker_mkQ,← h,LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact hv
end

variable {a : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold (m+m) .euclidean N} {f : M → N}
  (B : NormalBundle S T f) (o : DetData.SmoothOrientation T)
  (c : TangentIndex S) (i x : M)

private theorem chartPositive (hm : 2 ≤ m) (e : TangentIndex T)
    (he : e.val.source = Set.univ) (y : N) :
    let K := B.ambientTangent.fiberCoordinates
    let z : e.val.source := ⟨y,by rw [he]; trivial⟩
    let b := (Pi.basisFun ℝ (Fin (m+m))).map (K.equiv e.val e.property y z.property).symm
    ∃ d, positive o y d ∧ b.det d = signValue (chartSign K o.val e.val e.property z) := by
  dsimp only
  let K := B.ambientTangent.fiberCoordinates
  let z : e.val.source := ⟨y,by rw [he]; trivial⟩
  let b := (Pi.basisFun ℝ (Fin (m+m))).map (K.equiv e.val e.property y z.property).symm
  let s := signValue (chartSign K o.val e.val e.property z)
  have hs : IsPositive (o.val y) (s • exteriorPower.ιMulti ℝ (m+m) b) := by
    simp only [b,Basis.coe_map,Function.comp_def]
    exact
      chartSign_represents K K o.val e.val e.property z
  let k : Fin (m+m) := ⟨0,by omega⟩
  let w : Fin (m+m) → ℝ := Function.update 1 k s
  have hw : ∀ i, IsUnit (w i) := by
    intro j
    by_cases hj : j = k
    · subst j
      simp [w,s,signValue_ne_zero]
    · simp [w,hj]
  have hd : b.det (b.isUnitSMul hw) = s := by
    rw [Basis.det_isUnitSMul (M := TangentSpace T y) b hw]
    unfold w
    rw [Finset.prod_update_of_mem (Finset.mem_univ k)]
    simp
  refine ⟨b.isUnitSMul hw,?_,hd⟩
  unfold positive
  rw [MetricVolumeResults.wedge_basis_expansion b,hd]
  exact hs

def proj (B : NormalBundle S T f) (x : M) :=
  QuotientData.quotientProjection (E := fun p => TangentData.TangentSpace T (f p))
    (fun p => LinearMap.range (B.differential p)) x

theorem sur : Function.Surjective (proj B x) := by
  unfold proj
  exact QuotientBundles.quotientProjection_surjective _ _

theorem ker : LinearMap.ker (proj B x) = LinearMap.range (B.differential x) := by
  unfold proj
  exact QuotientBundles.quotientProjection_kernel _ _

theorem standardLift (hc : x ∈ c.val.source) (hi : x ∈ domain B i) :
   ∃ L : TangentSpace S x →ₗ[ℝ] TangentSpace T (f x), (proj B x).comp L = (standard B c i x hc hi).toLinearMap :=
  liftExists (V := TangentSpace S x) (W := TangentSpace T (f x)) (Q := BundleDefs.NormalFiber B x)
    ((Pi.basisFun ℝ (Fin m)).map (coord c x hc).symm) (proj B x) (sur B x)
    (standard B c i x hc hi).toLinearMap

theorem frameWitness (hm : 2 ≤ m) (e : TangentIndex T)
    (he : e.val.source = Set.univ) (hc : x ∈ c.val.source) (hi : x ∈ domain B i) :
    Witness B o c i x (frameSign B o c i x) := by
  have h : ∃ s, Witness B o c i x s := by
    obtain ⟨b,hb,_⟩ := chartPositive B o hm e he (f x)
    obtain ⟨L,hL⟩ := standardLift B c i x hc hi
    exact ⟨_,hc,hi,b,L,hb,hL,rfl⟩
  rw [frameSign,dite_eq_left h]
  exact h.choose_spec

open private spanning FrameFamily from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSectionGeneral
private theorem normalMatrix (e : TangentIndex T) (he : e.val.source = Set.univ)
    (hi : x ∈ domain B i) :
    ∃ A : M → Euclidean (m+m) →L[ℝ] Euclidean m, ContinuousAt A x ∧
      ∀ y (hy : y ∈ domain B i) v,
        A y v = fiber B i y hy (project B e he v y) := by
  let := (normal B).topology
  obtain ⟨A,hA⟩ := spanning B e he
  refine ⟨fun y => (rankEquiv m).toContinuousLinearMap.comp (A i y),
    continuousAt_const.clm_comp (hA i x hi).1.1,?_⟩
  intro y hy v
  rw [ContinuousLinearMap.comp_apply,(hA i y hy).2.2 v,
      ← (normal B).bundle.fiberCoordinates_apply i y hy]
  rfl

theorem coord_eq (K : TangentBundleData.FiberCoordinates S) (hc : x ∈ c.val.source) :
    coord c x hc = K.equiv c.val c.property x hc :=
  TangentBundle.chartCoordinates_unique
    ⟨coordinateGerm S x c.val c.property hc, fun _ => rfl, fun _ _ => rfl⟩
    (K.isCoordinates c.val c.property x hc)

theorem jacobian (K : TangentBundleData.FiberCoordinates S)
    (d : TangentIndex S) (hc : x ∈ c.val.source) (hd : x ∈ d.val.source)
    (U : Set (Euclidean m)) (F : Euclidean m → Euclidean m)
    (hU : IsOpen U) (hx : (c.val x).val ∈ U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (h : (fun y => F (c.val y).val) =ᶠ[𝓝 x] (fun y => (d.val y).val)) :
    ((coord c x hc).symm.trans (coord d x hd)).toLinearMap.det =
      (fderiv ℝ F (c.val x).val).toLinearMap.det := by
  rw [coord_eq c x K hc, coord_eq d x K hd]
  exact OrientationResults.transition_jacobian S K c.val d.val c.property d.property
    ⟨x,hc,hd⟩ U F hU hx hF h

private theorem near_sign {X : Type*} [TopologicalSpace X] {x : X} {g : X → ℝ}
    (hg : ContinuousAt g x) (hx : g x ≠ 0) :
    ∀ᶠ y in 𝓝 x, Real.sign (g y) = Real.sign (g x) := by
  rcases lt_or_gt_of_ne hx with h|h
  · filter_upwards [hg.eventually (gt_mem_nhds h)] with y hy
    rw [Real.sign_of_neg hy,Real.sign_of_neg h]
  · filter_upwards [hg.eventually (lt_mem_nhds h)] with y hy
    rw [Real.sign_of_pos hy,Real.sign_of_pos h]

open ConstantRankData ConstantRankBundles
def ambient (e : TangentIndex T) (he : e.val.source = Set.univ) :=
  B.ambientTangent.fiberCoordinates.equiv e.val e.property (f x) (by rw [he]; trivial)

private theorem tangentMatrix (e : TangentIndex T) (he : e.val.source = Set.univ)
    (hc : x ∈ c.val.source) :
    ∃ A : M → Euclidean m →L[ℝ] Euclidean (m+m), ContinuousAt A x ∧
      ∀ y (hy : y ∈ c.val.source) v,
        A y v = ambient B y e he (B.differential y ((coord c y hy).symm v)) := by
  let := B.ambientRealization.space.topology
  let := B.sourceRealization.space.topology
  let := B.pullback.space.topology
  let D := B.sourceRealization.space.bundle
  let P := B.pullback.space.bundle
  let F : ConstantRankData.SmoothBundleMorphism D P := ⟨B.differential,B.differential_smooth⟩
  have ha (y : M) : f y ∈ B.ambientRealization.space.bundle.baseSet e := by
    rw [B.ambientRealization.baseSet,he]; trivial
  have hx (y : M) : y ∈ P.baseSet e := by
    unfold P
    rw [B.pullback.baseSet]
    exact ha y
  have hd (y : M) (hy : y ∈ c.val.source) : y ∈ D.baseSet c := by
    unfold D
    rwa [B.sourceRealization.baseSet]
  refine ⟨morphismMatrix D P F c e,
    (morphismMatrix_smoothAt D P F c e x (hd x hc) (hx x)).1,?_⟩
  intro y hy v
  have hD : D.fiberCoordinates c y (hd y hy) = coord c y hy := by
    rw [coord_eq c y B.sourceTangent.fiberCoordinates hy]
    ext w : 1
    exact B.sourceRealization.coordinates c y hy w
  have hP : P.fiberCoordinates e y (hx y) = ambient B y e he := by
    ext w : 1
    exact (B.pullback.coordinates e y (ha y) w).trans
      (B.ambientRealization.coordinates e (f y) (by rw [he]; trivial) w)
  rw [morphismMatrix_apply D P F c e y (hd y hy) (hx y),hD,hP]

private theorem local_from_comparison {X : Type*} [TopologicalSpace X] {x : X}
    {s g k a : X → ℝ} (hg : ContinuousAt g x) (hk : ContinuousAt k x)
    (hs : s x ≠ 0) (ha : ∀ᶠ y in 𝓝 x, a y = a x) (ha0 : a x ≠ 0)
    (hk0 : k x ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, Real.sign (g y) = a y * (s y * Real.sign (k y))) :
    ∀ᶠ y in 𝓝 x, s y = s x := by
  have hk' := mt Real.sign_eq_zero_iff.mp hk0
  have hx := h.self_of_nhds
  have hg0 : g x ≠ 0 := fun he => by
    rw [he,Real.sign_zero] at hx
    exact (mul_ne_zero ha0 (mul_ne_zero hs hk')) hx.symm
  filter_upwards [ha,h,near_sign hg hg0,near_sign hk hk0] with y hay hy hgy hky
  rw [hay,hgy,hky,hx] at hy
  exact (mul_right_cancel₀ hk' (mul_left_cancel₀ ha0 hy)).symm

private theorem jointContinuous {X : Type*} [TopologicalSpace X] (x : X)
    (A : X → Euclidean m →L[ℝ] Euclidean (m+m)) (h : ContinuousAt A x)
    (L : Euclidean m →ₗ[ℝ] Euclidean (m+m)) :
    ContinuousAt (fun y => (joinFrames (m := m)
      (of fun i j => A y ((Pi.basisFun ℝ (Fin m)) j) (finSumFinEquiv i))
      (of fun i j => L ((Pi.basisFun ℝ (Fin m)) j) (finSumFinEquiv i))).det) x := by
  let g := fun y => joinFrames (m := m)
      (of fun i j => A y ((Pi.basisFun ℝ (Fin m)) j) (finSumFinEquiv i))
      (of fun i j => L ((Pi.basisFun ℝ (Fin m)) j) (finSumFinEquiv i))
  refine (continuous_id.matrix_det.continuousAt (x := g x)).comp (f := g) ?_
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  rintro (j|j)
  · exact (continuousAt_pi.mp (h.clm_apply continuousAt_const)) (finSumFinEquiv i)
  · exact continuousAt_const

private theorem ambientPositive (p : Basis (Fin m) ℝ (TangentSpace S x))
    (b d : Basis (Fin (m+m)) ℝ (TangentSpace T (f x)))
    (L : TangentSpace S x →ₗ[ℝ] TangentSpace T (f x))
    (hb : positive o (f x) b) (hd : positive o (f x) d) :
    zeroSign (m := m) (V := TangentSpace S x) (W := TangentSpace T (f x))
      (b.reindex finSumFinEquiv.symm) p (B.differential x) L =
    zeroSign (m := m) (V := TangentSpace S x) (W := TangentSpace T (f x))
      (d.reindex finSumFinEquiv.symm) p (B.differential x) L := by
  unfold positive at hb hd
  have hp : 0 < b.det d := by
    rw [← hb.2, positive_iff_pos_smul] at hd
    obtain ⟨t,ht,h⟩ := hd
    rw [MetricVolumeResults.wedge_basis_expansion b] at h
    exact (smul_left_injective ℝ hb.1 h).symm ▸ ht
  rw [ambientChange (m := m) (V := TangentSpace S x) (W := TangentSpace T (f x)) b d,
    Real.sign_of_pos hp,one_mul]

private theorem ambientLocallyConstant (hf : IsSmoothImmersion S T f)
    (e : TangentIndex T) (he : e.val.source = Set.univ) :
    let a := fun y => signValue (chartSign B.ambientTangent.fiberCoordinates o.val
      e.val e.property ⟨f y, by rw [he]; trivial⟩)
    ∀ᶠ y in 𝓝 x, a y = a x := by
  let g : M → e.val.source := fun y => ⟨f y,by rw [he]; trivial⟩
  have hg : ContinuousAt g x := ((show Continuous f from continuous_iff_continuousAt.mpr (fun y => (hf.1 y).1)).subtype_mk _).continuousAt
  have h := chartSign_locallyConstant B.ambientTangent.fiberCoordinates o.val
    o.property e.val e.property
  filter_upwards [hg.eventually (h.eventually_eq (g x))] with y hy
  exact congrArg signValue hy

private theorem detContinuous {X : Type*} [TopologicalSpace X] (x : X)
    (A : X → Euclidean (m+m) →L[ℝ] Euclidean m) (h : ContinuousAt A x)
    (L : Euclidean m →ₗ[ℝ] Euclidean (m+m)) :
    ContinuousAt (fun y => ((A y).toLinearMap.comp L).det) x := by
  let g := fun y => LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin m))
    ((A y).toLinearMap.comp L)
  simp_rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin m))]
  refine (continuous_id.matrix_det.continuousAt (x := g x)).comp (f := g) ?_
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  simp only [g,LinearMap.toMatrix_apply,Pi.basisFun_repr,LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe]
  exact (continuousAt_pi.mp (h.clm_apply continuousAt_const)) i
private theorem kerCoord (hi : x ∈ domain B i) :
    LinearMap.ker ((fiber B i x hi).toLinearMap.comp (proj B x)) = LinearMap.range (B.differential x) :=
  (LinearMap.ker_comp_of_ker_eq_bot _ (fiber B i x hi).ker).trans (ker B x)

-- Avoid unfolding the germ algebra while comparing tangent module instances.
set_option backward.isDefEq.respectTransparency false

private theorem uniqueWitness {s t : ℝ} (hs : Witness B o c i x s)
    (ht : Witness B o c i x t) : s = t := by
  obtain ⟨hc,hi,b,L,hb,hl,hsign⟩ := hs
  rewrite [← hsign]
  obtain ⟨_,_,d,K,hd,hk,htsign⟩ := ht
  rewrite [← htsign]
  rewrite [ambientPositive B o x _ b d _ hb hd]
  exact @zeroSign_eq_of_projection_eq m (TangentSpace S x) (TangentSpace T (f x)) (Euclidean m)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    ((fiber B i x hi).toLinearMap.comp (proj B x)) (B.differential x) (kerCoord B i x hi)
    _ _ _ L K (by
    rw [LinearMap.comp_assoc,LinearMap.comp_assoc]
    exact congrArg (fun G => (fiber B i x hi).toLinearMap.comp G) (hl.trans hk.symm))

private theorem witnessUnit {s : ℝ} (hs : Witness B o c i x s) : s = -1 ∨ s = 1 := by
  obtain ⟨hc,hi,b,L,hb,hl,hsign⟩ := hs
  rewrite [← hsign]
  refine @zeroSign_unit_of_bijective_projection m (TangentSpace S x) (TangentSpace T (f x)) (Euclidean m)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    ((fiber B i x hi).toLinearMap.comp (proj B x)) (B.differential x) (kerCoord B i x hi)
    _ ((Pi.basisFun ℝ (Fin m)).map (coord c x hc).symm) L (B.injective x) (by
    rw [LinearMap.comp_assoc]
    unfold proj
    rw [hl]
    exact (fiber B i x hi).bijective.comp (standard B c i x hc hi).bijective)

private theorem relativeDet {V : Type v} [AddCommGroup V] [Module ℝ V]
    {Q : Type w} [AddCommMonoid Q] [Module ℝ Q]
    (C : V ≃ₗ[ℝ] Euclidean m) (I : Q ≃ₗ[ℝ] Euclidean m) (D : V →ₗ[ℝ] Q) :
    LinearMap.det ((C.trans I.symm).symm.toLinearMap.comp D) =
      LinearMap.det (I.toLinearMap.comp (D.comp C.symm.toLinearMap)) := by
  rw [← LinearMap.det_conj ((C.trans I.symm).symm.toLinearMap.comp D) C]
  congr 1
  ext v
  simp

private theorem compareLift {s : ℝ} (hs : Witness B o c i x s)
    (hc : x ∈ c.val.source) (hi : x ∈ domain B i)
    (D : TangentSpace S x →ₗ[ℝ] BundleDefs.NormalFiber B x)
    (L : TangentSpace S x →ₗ[ℝ] TangentSpace T (f x))
    (p : Basis (Fin m) ℝ (TangentSpace S x))
    (b : Basis (Fin (m+m)) ℝ (TangentSpace T (f x)))
    (hl : (QuotientData.quotientProjection (E := fun p => TangentData.TangentSpace T (f p))
      (fun p => LinearMap.range (B.differential p)) x).comp L = D)
    (hb : positive o (f x) b) :
    DoubleData.zeroSign (m := m) (V := TangentSpace S x) (W := TangentSpace T (f x))
      (b.reindex finSumFinEquiv.symm) p (B.differential x) L = s * Real.sign
        ((fiber B i x hi).toLinearMap.comp (D.comp (coord c x hc).symm.toLinearMap)).det := by
  obtain ⟨_,_,d,K,hd,hk,hsign⟩ := hs
  rewrite [← hsign]
  let G := (standard B c i x hc hi).symm.toLinearMap.comp D
  let P := QuotientData.quotientProjection (E := fun p => TangentData.TangentSpace T (f p))
    (fun p => LinearMap.range (B.differential p)) x
  have he : P.comp L = P.comp (K.comp G) := by
    rw [← LinearMap.comp_assoc]
    exact hl.trans (by
      change D = ((QuotientData.quotientProjection (E := fun p => TangentData.TangentSpace T (f p))
        (fun p => LinearMap.range (B.differential p)) x).comp K).comp G
      rw [hk]
      ext v
      simp [G])
  rewrite [ambientPositive B o x _ b d _ hb hd]
  refine (@zeroSign_eq_of_projection_eq m (TangentSpace S x) (TangentSpace T (f x)) (Euclidean m)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    ((fiber B i x hi).toLinearMap.comp (proj B x)) (B.differential x) (kerCoord B i x hi)
    _ p ((Pi.basisFun ℝ (Fin m)).map (coord c x hc).symm)
    L (K.comp G) (by
      rewrite [LinearMap.comp_assoc,LinearMap.comp_assoc]
      exact congrArg (fun D => (fiber B i x hi).toLinearMap.comp D) he)).trans ?_
  rw [liftChange (V := TangentSpace S x) (W := TangentSpace T (f x)), ← relativeDet (V := TangentSpace S x) (Q := BundleDefs.NormalFiber B x)]
  rfl

private theorem changeFrames {s t : ℝ} (hs : Witness B o c i x s)
    (hc : x ∈ c.val.source) (hi : x ∈ domain B i)
    (d : TangentIndex S) (j : M) (ht : Witness B o d j x t)
    (hd : x ∈ d.val.source) (hj : x ∈ domain B j) :
    t = s * Real.sign ((coord c x hc).symm.trans (coord d x hd)).toLinearMap.det *
        Real.sign ((fiber B i x hi).symm.trans (fiber B j x hj)).toLinearMap.det := by
  obtain ⟨_,_,b,L,hb,hl,rfl⟩ := ht
  refine (compareLift B o c i x hs hc hi _ L _ b hl hb).trans ?_
  let P := (coord c x hc).symm.trans (coord d x hd)
  let R := (fiber B i x hi).symm.trans (fiber B j x hj)
  change s * Real.sign (R.symm.toLinearMap.comp P.toLinearMap).det =
    s * Real.sign P.toLinearMap.det * Real.sign R.toLinearMap.det
  have hr : R.symm.toLinearMap.det = R.toLinearMap.det⁻¹ :=
    eq_inv_of_mul_eq_one_left (LinearEquiv.det_symm_mul_det R)
  rw [LinearMap.det_comp,hr,realSign_mul,Real.sign_inv,mul_comm _ (Real.sign P.toLinearMap.det),
    mul_assoc]

def constantType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold (m+m) .euclidean N} {f : M → N},
    2 ≤ m → IsClosedManifold S → IsSmoothImmersion S T f →
    ∀ (B : NormalBundle S T f) (e : TangentIndex T), e.val.source = Set.univ →
    ∀ (o : DetData.SmoothOrientation T) (c : TangentIndex S) (i x : M),
      x ∈ c.val.source → x ∈ domain B i →
      ∀ᶠ y in 𝓝 x, frameSign B o c i y = frameSign B o c i x

theorem laws_of_constant (h : constantType.{u}) : lawsType.{u} := by
  intro m a M N _ _ S T f hm hS hf B e he o c i x hc hi
  have hw := frameWitness B o c i x hm e he hc hi
  refine ⟨hw, fun _ hs => uniqueWitness B o c i x hs hw, witnessUnit B o c i x hw,
    h hm hS hf B e he o c i x hc hi, ?_, ?_⟩
  · intro d j hd hj
    exact changeFrames B o c i x hw hc hi d j (frameWitness B o d j x hm e he hd hj) hd hj
  · intro D L p b _ hl hb
    exact compareLift B o c i x hw hc hi D L p b hl hb

set_option maxHeartbeats 1100000 in
/-- A fixed right inverse at x gives a continuous family of ambient lifts.
Its projected determinant is one at x and remains nonzero nearby. -/
private theorem constant : constantType.{u} := by
  intro m a M N _ _ S T f hm _ hf B e he o c i x hc hi
  obtain ⟨A,ha,hA⟩ := tangentMatrix B c x e he hc
  obtain ⟨Q,hq,hQ⟩ := normalMatrix B i x e he hi
  have hw := frameWitness B o c i x hm e he hc hi
  have hs : frameSign B o c i x ≠ 0 := by
    rcases witnessUnit B o c i x hw with h|h <;> simp [h]
  have surQ : Function.Surjective (Q x) := by
    intro v
    obtain ⟨w,hw⟩ := (fiber B i x hi).surjective v
    obtain ⟨z,hz⟩ := sur B x w
    refine ⟨ambient B x e he z,?_⟩
    rw [hQ x hi]
    change fiber B i x hi (proj B x ((ambient B x e he).symm (ambient B x e he z))) = v
    rw [LinearEquiv.symm_apply_apply,hz,hw]
  obtain ⟨L,hL⟩ := liftExists (Pi.basisFun ℝ (Fin m)) (Q x).toLinearMap surQ LinearMap.id
  refine local_from_comparison (jointContinuous x A ha L) (detContinuous x Q hq L)
    hs (ambientLocallyConstant B o x hf e he) (signValue_ne_zero _) ?_ ?_
  · rw [hL,LinearMap.det_id]
    exact one_ne_zero
  let := (normal B).topology
  have ho : IsOpen (domain B i) := by
    change IsOpen ((normal B).bundle.baseSet i)
    rw [← (normal B).bundle.trivialization_baseSet i]
    exact ((normal B).bundle.trivialization i).open_baseSet
  filter_upwards [ho.eventually_mem hi,c.val.open_source.eventually_mem hc] with y hy hcy
  let C := coord c y hcy
  let E := ambient B y e he
  let p := (Pi.basisFun ℝ (Fin m)).map C.symm
  let b := (Pi.basisFun ℝ (Fin (m+m))).map E.symm
  let R := E.symm.toLinearMap.comp (L.comp C.toLinearMap)
  obtain ⟨d,hd,hdet⟩ := chartPositive B o hm e he (f y)
  have hmat : LinearMap.toMatrix p (b.reindex finSumFinEquiv.symm) (B.differential y) =
      Matrix.of fun k j => A y ((Pi.basisFun ℝ (Fin m)) j) (finSumFinEquiv k) := by
    ext k j
    simp [p,b,LinearMap.toMatrix_apply,Basis.repr_reindex,hA y hcy,E,C]
  have hr : LinearMap.toMatrix p (b.reindex finSumFinEquiv.symm) R =
      Matrix.of fun k j => L ((Pi.basisFun ℝ (Fin m)) j) (finSumFinEquiv k) := by
    ext k j
    simp [p,b,R,LinearMap.toMatrix_apply,Basis.repr_reindex]
  have hdq : (fiber B i y hy).toLinearMap.comp
      (((proj B y).comp R).comp C.symm.toLinearMap) = (Q y).toLinearMap.comp L := by
    apply LinearMap.ext
    intro v
    change fiber B i y hy (proj B y (R (C.symm v))) = Q y (L v)
    rw [hQ y hy]
    simp only [R,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    rfl
  rewrite [← hmat,← hr]
  refine (@ambientChange m (TangentSpace S y) (TangentSpace T (f y)) inferInstance inferInstance inferInstance inferInstance
    b d p (B.differential y) R).trans ?_
  change b.det d = signValue (chartSign B.ambientTangent.fiberCoordinates o.val e.val e.property ⟨f y,by rw [he]; trivial⟩) at hdet
  have hsign : Real.sign (b.det d) = b.det d := by
    rw [hdet]
    unfold signValue
    split <;> simp [Real.sign_neg]
  rw [hsign,hdet,←hdq]
  exact congrArg (fun t => signValue (chartSign B.ambientTangent.fiberCoordinates o.val e.val e.property ⟨f y, by rw [he]; trivial⟩) * t)
    (compareLift B o c i y (frameWitness B o c i y hm e he hcy hy)
    hcy hy _ R p d rfl hd)

theorem laws : lawsType.{u} := laws_of_constant constant
end JointTopology.NormalFrame
