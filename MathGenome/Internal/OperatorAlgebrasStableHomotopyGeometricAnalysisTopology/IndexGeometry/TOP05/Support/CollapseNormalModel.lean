import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CollapseNormalModel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMetric
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BNumerable
import Mathlib.LinearAlgebra.Projection

noncomputable section
namespace IndexGeometry.TOP05.NormalModel
open JointTopology JointTopology.Bundles PlaneBundle Set Bundle Topology Filter
open SmoothManifolds.ModelData SmoothManifolds.BundleData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {X : Type} [TopologicalSpace X]
section Model
variable {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace (TotalSpace F E)]
  (e : X → Trivialization F (TotalSpace.proj (F := F) (E := E)))
  [∀ a, (e a).IsLinear ℝ] (mem : ∀ x, x ∈ (e x).baseSet)

def smoothCore : VectorBundleCore ℝ X F X where
  baseSet a := (e a).baseSet
  isOpen_baseSet a := (e a).open_baseSet
  indexAt := id
  mem_baseSet_at := mem
  coordChange a b x := ((e a).coordChangeL ℝ (e b) x).toContinuousLinearMap
  coordChange_self a x hx v := by
    change (e a).coordChangeL ℝ (e a) x v = v
    rw [Trivialization.coe_coordChangeL _ _ ⟨hx,hx⟩]
    exact (e a |>.linearEquivAt ℝ x hx).apply_symm_apply v
  coordChange_comp a b c x hx v := by
    simp only [ContinuousLinearEquiv.coe_coe]
    rw [Trivialization.coe_coordChangeL _ _ ⟨hx.1.2,hx.2⟩,
      Trivialization.coe_coordChangeL _ _ hx.1,
      Trivialization.coe_coordChangeL _ _ ⟨hx.1.1,hx.2⟩]
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  continuousOn_coordChange a b := by
    apply continuousOn_clm_apply.mpr
    intro v
    let g : X → X × F := fun x => (x,v)
    have cg : Continuous g := continuous_id.prodMk continuous_const
    have h : MapsTo g ((e a).baseSet ∩ (e b).baseSet) (e a).target :=
      fun _ hx => (e a).mem_target.mpr hx.1
    refine ((e b).continuousOn.comp ((e a).toOpenPartialHomeomorph.continuousOn_symm.comp cg.continuousOn h) ?_).snd.congr ?_
    · intro x hx
      rw [Function.comp_apply, show g x = (x,v) from rfl, ← (e a).mk_symm hx.1]
      exact (e b).mem_source.mpr hx.2
    · intro x hx
      exact Trivialization.coordChangeL_apply' (R := ℝ) (e a) (e b) hx v

def smoothPart : VBundle ℝ X where
  F := F
  E := (smoothCore e mem).Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup F)
  smulE := fun _ => inferInstanceAs (ContinuousSMul ℝ F)

def inFrame (x : X) : E x ≃ₗ[ℝ] (smoothPart e mem).E x :=
  (e x).linearEquivAt ℝ x (mem x)

lemma frame_eq (x a : X) (h : x ∈ (e a).baseSet) (v : E x) :
    (PlaneBundle.chart (smoothPart e mem) a ⟨x,inFrame e mem x v⟩).2 =
    (e a ⟨x,v⟩).2 := by
  change (e x).coordChangeL ℝ (e a) x ((e x).linearEquivAt ℝ x (mem x) v) = _
  rw [Trivialization.coe_coordChangeL _ _ ⟨mem x,h⟩,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  rfl

def framed : TotalSpace F E ≃ₜ (smoothPart e mem).Total where
  toFun z := ⟨z.proj,inFrame e mem z.proj z.snd⟩
  invFun z := ⟨z.proj,(inFrame e mem z.proj).symm z.snd⟩
  left_inv := by rintro ⟨x,v⟩; simp
  right_inv := by rintro ⟨x,v⟩; simp
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨x,v⟩
    have h := ((e x).tendsto_nhds_iff (f := id) ((e x).mem_source.mpr
      (show (⟨x,v⟩ : TotalSpace F E).proj ∈ _ from mem x))).mp tendsto_id
    apply ((chart (smoothPart e mem) x).tendsto_nhds_iff (z := ⟨x,inFrame e mem x v⟩)
      ((chart _ _).mem_source.mpr (mem x))).mpr
    refine ⟨h.1, ?_⟩
    rw [frame_eq e mem x x (mem x)]
    exact h.2.congr' ((h.1.eventually ((e x).open_baseSet.mem_nhds (mem x))).mono
      fun z hz => (frame_eq e mem z.proj x hz z.snd).symm)
  continuous_invFun := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨x,v⟩
    let c := chart (smoothPart e mem) x
    have h := (c.tendsto_nhds_iff (f := id) (c.mem_source.mpr
      (show (⟨x,v⟩ : (smoothPart e mem).Total).proj ∈ _ from mem x))).mp tendsto_id
    apply ((e x).tendsto_nhds_iff (z := ⟨x,(inFrame e mem x).symm v⟩) ((e x).mem_source.mpr (mem x))).mpr
    have eq (y : X) (hy : y ∈ (e x).baseSet) (w : (smoothPart e mem).E y) :
        (e x ⟨y,(inFrame e mem y).symm w⟩).2 = (c ⟨y,w⟩).2 := by
      rw [← frame_eq e mem y x hy,LinearEquiv.apply_symm_apply]
    refine ⟨h.1, ?_⟩
    rw [eq x (mem x)]
    exact h.2.congr' ((h.1.eventually ((e x).open_baseSet.mem_nhds (mem x))).mono
      fun z hz => (eq z.proj hz z.snd).symm)
end Model

abbrev stratum (X : Type) [TopologicalSpace X] (k : ℕ) :=
  Level (ContinuousMap.const X k) k

def inc (X : Type) [TopologicalSpace X] (k : ℕ) : C(stratum X k,X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

def restrictHomeo (D : VBundle ℝ X) (k : ℕ) :
    D.Total ≃ₜ (D.pullback (inc X k)).Total where
  toFun z := ⟨⟨z.proj,rfl⟩,z.snd⟩
  invFun z := ⟨z.proj.val,z.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply (inducing_pullbackTotalSpaceEmbedding D.F D.E (inc X k : _ → _)).continuous_iff.mpr
    exact ((FiberBundle.continuous_proj D.F D.E).subtype_mk _).prodMk continuous_id
  continuous_invFun := Pullback.continuous_lift D.F D.E (inc X k : _ → _)

lemma metrics [T2Space X] [CompactSpace X] (V : PlaneBundle ℝ X) : Nonempty V.Metric := by
  refine ⟨fun n => Classical.choice ?_⟩
  let : CompactSpace (Level V.rank n) :=
    isCompact_iff_compactSpace.mp (isClosed_eq V.rank.continuous continuous_const).isCompact
  let D := V.part n
  apply exists_bundleMetric D
  let c := trivializationAt D.F D.E
  exact ⟨_,fun x => (c x).baseSet,paracompactNumerable _
    (fun x => (c x).open_baseSet)
    (fun x => ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩),
    fun x => ⟨c x,inferInstance,rfl⟩⟩

variable {k : ℕ} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean k) E)]

lemma packageModel [T2Space X] (D : VBundle ℝ X) (hd : D.rank = k)
    (l : ∀ x, E x ≃ₗ[ℝ] D.E x)
    (u : TotalSpace (Euclidean k) E ≃ₜ D.Total)
    (hu : ∀ x v, u ⟨x,v⟩ = ⟨x,l x v⟩) : Nonempty (NormalModel k E) := by
  let P : ∀ n, VBundle ℝ (Level (ContinuousMap.const X k) n) :=
    fun n => if h : k = n then h ▸ D.pullback (inc X k) else VBundle.trivial ℝ _ n
  have he : P k = D.pullback (inc X k) := by simp [P]
  have aux (W : VBundle ℝ (stratum X k)) (hw : W = D.pullback (inc X k)) :
      ∃ (j : ∀ x : X, E x ≃ₗ[ℝ] W.E ⟨x,rfl⟩)
        (t : TotalSpace (Euclidean k) E ≃ₜ W.Total),
        ∀ x v, t ⟨x,v⟩ = ⟨⟨x,rfl⟩,j x v⟩ := by
    subst W
    refine ⟨l,u.trans (restrictHomeo D k),fun x v => ?_⟩
    rw [Homeomorph.trans_apply,hu]
    rfl
  obtain ⟨j,t,ht⟩ := aux _ he
  let V : PlaneBundle ℝ X := {
    rank := ContinuousMap.const X k
    part := P
    dimension := by
      intro n
      by_cases h : k = n
      · subst n
        rw [he]
        exact hd
      · simp only [P,dite_eq_right h]
        change Module.finrank ℝ (Fin n → ℝ) = n
        simp }
  let i : (P k).Total → V.Total := @Sigma.mk ℕ (fun n => (P n).Total) k
  have hi : IsHomeomorph i := by
    refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨IsEmbedding.sigmaMk,?_⟩
    rintro ⟨n,⟨⟨x,h⟩,v⟩⟩
    change k = n at h
    subst n
    exact ⟨⟨⟨x,rfl⟩,v⟩,rfl⟩
  refine ⟨V,fun _ => rfl,j,t.trans (hi.homeomorph i),?_,fun _ => metrics V⟩
  intro x v
  rw [Homeomorph.trans_apply,ht]
  rfl

theorem smooth : NormalModelSpec.smooth := by
  intro n k a X ι _ S E _ _ _ B
  let := S.topologicalManifold.hausdorff
  choose i hi using B.covers
  let e := fun x => B.trivialization (i x)
  let : ∀ x, (e x).IsLinear ℝ := fun x => B.linear (i x)
  have mem (x : X) : x ∈ (e x).baseSet := by
    dsimp [e]
    rw [B.trivialization_baseSet]
    exact hi x
  refine packageModel (smoothPart e mem) ?_ (inFrame e mem) (framed e mem) (fun _ _ => rfl)
  change Module.finrank ℝ (Fin k → ℝ) = k
  simp

theorem laws : NormalModelSpec.laws := by
  intro k X _ E _ _ _ M x
  constructor
  · rw [M.formula,map_zero]
  · intro t v
    rw [M.formula,map_smul]

open Specs.Geo0702.Focal.FocalData in
theorem exponential : NormalModelSpec.exponential := by
  intro n m X Y _ _ S T f g h D
  let := (normalBundle D).topology
  obtain ⟨M⟩ := smooth (normalBundle D).bundle
  refine ⟨M, fun x => ?_⟩
  let := (Specs.Geo0702.Immersion.ImmersionData.ambientBundle D.immersion).space.topology
  have hc := D.geometry.splitting.orthogonal.complementary x
  refine ⟨(Submodule.quotientEquivOfIsCompl _ _ hc).trans (M.fiber x),fun v => ?_⟩
  rw [M.formula,LinearEquiv.trans_apply,Submodule.quotientEquivOfIsCompl_apply_mk_right]

open Specs.Geo06.TubularParametrizations in
theorem collared : NormalModelSpec.collared := by
  intro n m a b Y _ s S T N
  let := normalTopology N
  obtain ⟨M⟩ := smooth (normalBundle N)
  exact ⟨M,fun x w => M.formula x (normalProjection N x w)⟩

end IndexGeometry.TOP05.NormalModel
