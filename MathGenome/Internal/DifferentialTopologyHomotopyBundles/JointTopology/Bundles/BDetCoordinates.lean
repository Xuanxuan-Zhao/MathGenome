import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BDetCoordinates
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDetDiagonal
import Mathlib.Topology.Instances.Matrix

noncomputable section
open Bundle
namespace JointTopology.Characteristic.DetCoordinates
open BOrientationSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
universe w

private lemma detContinuous {Z : Type w} [TopologicalSpace Z] {n : ℕ}
    (f : Z → ((Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)))
    (h : ∀ v j, Continuous (fun z => f z v j)) :
    Continuous (fun z => (LinearEquiv.det (f z)).val) := by
  simp only [LinearEquiv.coe_det, ← LinearMap.det_toMatrix']
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [LinearMap.toMatrix'_apply]
  exact h _ i

private lemma frameContinuous {X Y Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (D : VBundle ℝ X) (p : C(Y,X)) (d : Chart D)
    (q : Z → Y) (cq : Continuous q) (h : ∀ z, p (q z) ∈ d.val.baseSet)
    (v : DiskSpec.E D.rank) :
    Continuous (fun z => (⟨q z, frame D d (p (q z)) (h z) v⟩ : (D.pullback p).Total)) := by
  apply (inducing_pullbackTotalSpaceEmbedding D.F D.E (p : Y → X)).continuous_iff.mpr
  refine cq.prodMk ?_
  have hc := d.val.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
    ((p.continuous.comp cq).prodMk (continuous_const (y := model D v)))
    (fun z => d.val.mem_target.mpr (h z))
  apply hc.congr
  intro z
  exact (d.val.mk_symm (h z) (model D v)).symm

theorem coordinates :
  ∀ {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (D : VBundle ℝ X) (A S : LineCore D), DetAndOrientation D A S →
    ∀ (p : C(Y,X)) (L : Fin (D.pullback p).rank → VBundle ℝ Y),
    LineSplitting (D.pullback p) L →
    ∀ (b : ∀ j, (L j).F ≃L[ℝ] ℝ) (U : Y → Set Y),
    (∀ i, IsOpen (U i)) → (∀ i, i ∈ U i) →
    (∀ i x, x ∈ U i → p x ∈ (A.indexAt (p i)).val.baseSet) →
    (∀ j i x, x ∈ U i → x ∈ (trivializationAt (L j).F (L j).E i).baseSet) →
    let M := (lineOfCore D A).pullback p
    let t := fun j i => trivializationAt (L j).F (L j).E i
    let a := fun j i k x => b j ((t j i).coordChangeL ℝ (t j k) x ((b j).symm 1))
    ∃ c : ∀ i x, x ∈ U i → M.E x ≃ₗ[ℝ] ℝ,
      (∀ i k x (hi : x ∈ U i) (hk : x ∈ U k) (v : M.E x),
        (∏ j, a j i k x) * c i x hi v = c k x hk v) ∧
      ∀ i, Continuous (fun z : {z : M.Total // z.1 ∈ U i} =>
        c i z.val.1 z.property z.val.2) := by
  intro X Y _ _ D A S h p L l b U _ho _hm hd ht M t a
  let d := fun i => A.indexAt (p i)
  have ha (i x : Y) (hx : x ∈ U i) : p x ∈ A.baseSet (d i) := by
    rw [(h.1 (d i)).1]
    exact hd i x hx
  let e (j : Fin (D.pullback p).rank) (i x : Y) (hx : x ∈ U i) :=
    ((t j i).continuousLinearEquivAt ℝ x (ht j i x hx)).trans (b j)
  let f (i x : Y) (hx : x ∈ U i) := frame D (d i) (p x) (hd i x hx)
  let T (i x : Y) (hx : x ∈ U i) : DiskSpec.E D.rank ≃ₗ[ℝ] (Fin D.rank → ℝ) :=
    (f i x hx).toLinearEquiv.trans ((l.coord x).trans
      (LinearEquiv.piCongrRight fun j => (e j i x hx).toLinearEquiv))
  let B := (EuclideanSpace.equiv (Fin D.rank) ℝ).symm.toLinearEquiv
  let r (i x : Y) (hx : x ∈ U i) := LinearEquiv.det (B.trans (T i x hx))
  let u (i x : Y) (hx : x ∈ U i) : M.E x ≃ₗ[ℝ] ℝ :=
    ((A.localTriv (d i)).continuousLinearEquivAt ℝ (p x) (ha i x hx)).toLinearEquiv
  refine ⟨fun i x hx => (u i x hx).trans (LinearEquiv.smulOfUnit (r i x hx)), ?_, ?_⟩
  · intro i k x hi hk v
    let g := ((f i x hi).trans (f k x hk).symm).toLinearEquiv
    have diag (w : DiskSpec.E D.rank) (j : Fin D.rank) :
        T k x hk (g w) j = a j i k x * T i x hi w j := by
      have fg : f k x hk (g w) = f i x hi w :=
        (f k x hk).apply_symm_apply _
      change e j k x hk (l.coord x (f k x hk (g w)) j) =
        a j i k x * e j i x hi (l.coord x (f i x hi w) j)
      rw [fg]
      let y := l.coord x (f i x hi w) j
      have ea : a j i k x = e j k x hk ((e j i x hi).symm 1) := by
        unfold a
        rw [Trivialization.coordChangeL_apply (t j i) (t j k) ⟨ht j i x hi, ht j k x hk⟩]
        rfl
      have ey : e j i x hi y • (e j i x hi).symm 1 = y := by
        apply (e j i x hi).injective
        simp
      rw [ea, mul_comm, ← smul_eq_mul, ← map_smul, ey]
    have eq := DetDiagonal.change (T i x hi) (T k x hk) g B (fun j => a j i k x) diag
    have eu : (LinearEquiv.det g).val * u i x hi v = u k x hk v := by
      have ch := (h.2 (d i) (d k) (p x) ⟨hd i x hi, hd k x hk⟩).1
      exact (ch (u i x hi v)).symm.trans
        (A.coordChange_comp (A.indexAt (p x)) (d i) (d k) (p x)
          ⟨⟨A.mem_baseSet_at _, ha i x hi⟩, ha k x hk⟩ v)
    change (∏ j, a j i k x) * ((r i x hi).val * u i x hi v) =
      (r k x hk).val * u k x hk v
    rw [← mul_assoc]
    refine (congrArg (fun s : ℝ => s * u i x hi v) eq).trans ?_
    rw [mul_assoc, eu]
  · intro i
    let Z := {z : M.Total // z.1 ∈ U i}
    let q := fun z : Z => z.val.1
    have cq : Continuous q := (FiberBundle.continuous_proj M.F M.E).comp continuous_subtype_val
    have cr : Continuous (fun z : Z => (r i (q z) z.property).val) := by
      apply detContinuous (fun z : Z => B.trans (T i (q z) z.property))
      intro v j
      have cf := frameContinuous D p (d i) q cq (fun z => hd i (q z) z.property) (B v)
      have cl := (l.continuous j).comp cf
      exact (b j).continuous.comp ((t j i).continuousOn.comp_continuous cl
        (fun z => (t j i).mem_source.mpr (ht j i (q z) z.property))).snd
    have cu : Continuous (fun z : Z => u i (q z) z.property z.val.2) := by
      have cl : Continuous (fun z : Z => (⟨p (q z), z.val.2⟩ : A.TotalSpace)) :=
        (Pullback.continuous_lift ℝ A.Fiber (p : Y → X)).comp continuous_subtype_val
      exact ((A.localTriv (d i)).continuousOn.comp_continuous cl
        (fun z => (A.mem_localTriv_source (d i) _).mpr (ha i (q z) z.property))).snd
    exact cr.mul cu

end JointTopology.Characteristic.DetCoordinates
