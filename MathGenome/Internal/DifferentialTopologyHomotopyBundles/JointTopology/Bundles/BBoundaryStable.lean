import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BBoundaryStable
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Tangent
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.Collar
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.BoundaryRegularLevels
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.Boundary

noncomputable section
namespace JointTopology.BoundaryStable
open SmoothManifolds TangentBundleData BoundaryOrientationData
  OrientationData DifferentialData FrameData BundleOperationsData
universe u

private theorem split {E F : Type u} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (N : F) (q : F →ₗ[ℝ] ℝ)
    (hi : Function.Injective L) (hr : ∀ v, v ∈ LinearMap.range L ↔ q v = 0)
    (hn : q N ≠ 0) :
    ∃ e : (E × ℝ) ≃ₗ[ℝ] F, ∀ v t, e (v,t) = L v + t • N := by
  let A := L.coprod (LinearMap.toSpanSingleton ℝ F N)
  have ha (v : E) (t : ℝ) : A (v,t) = L v + t • N := rfl
  have hq (v : E) (t : ℝ) : q (A (v,t)) = t * q N := by
    rw [ha, map_add, map_smul, (hr _).mp ⟨v,rfl⟩, zero_add, smul_eq_mul]
  have hb : Function.Bijective A := by
    constructor
    · rintro ⟨x,t⟩ ⟨y,s⟩ h
      have ht := congrArg q h
      rw [hq,hq] at ht
      have he := mul_right_cancel₀ hn ht
      subst s
      rw [ha,ha] at h
      exact Prod.ext (hi (add_right_cancel h)) rfl
    · intro z
      let t := q z / q N
      have hz : z - t • N ∈ LinearMap.range L := by
        rw [hr, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn, sub_self]
      obtain ⟨x,hx⟩ := hz
      exact ⟨(x,t), by rw [ha,hx,sub_add_cancel]⟩
  exact ⟨LinearEquiv.ofBijective A hb, ha⟩

set_option maxHeartbeats 1600000 in
theorem stable : stableType.{u} := by
  intro n a M _ S
  obtain ⟨B₀,h₀⟩ := BoundaryRegularLevels.natural_boundary_exists S
  refine ⟨⟨B₀,h₀⟩, ?_⟩
  intro B hb U V
  obtain ⟨R⟩ := TangentResults.tangent.2 B U
  obtain ⟨Q⟩ := TangentResults.tangent.2 S V
  let := R.space.topology
  let := Q.space.topology
  obtain ⟨L,hL,hm,_⟩ := TangentResults.differential R Q Subtype.val hb.1
  have orient (N : ∀ p : boundary S, TangentData.TangentSpace S p.val)
      (ho : ∀ p, IsOutward S p (N p))
      (e : ∀ p : boundary S, (TangentData.TangentSpace B p × ℝ) ≃ₗ[ℝ] TangentData.TangentSpace S p.val)
      (he : ∀ p v t, e p (v,t) = L p v + t • N p) (o : Orientation S) :
      ∃ b : Orientation B, IsInducedOrientation o b ∧
        ∀ p η, IsPositive (b.val p) η ↔
          IsPositive (o.val p.val) (normalWedge (L p) (e p (0,1)) η) := by
    obtain ⟨b,⟨h,_⟩,_⟩ := (BoundaryOrientations.boundary_orientation S o).2 B hb
    refine ⟨b,h,fun p η => ?_⟩
    rw [he, map_zero, zero_add, one_smul]
    exact h p (L p) (hL p) _ (ho p) η
  cases a with
  | euclidean =>
    have empty (p : boundary S) : False := by
      have h := p.property
      change p.val ∈ SmoothManifolds.intrinsicBoundary S at h
      rw [intrinsicBoundary_euclidean S] at h
      exact h
    let N : ∀ p : boundary S, TangentData.TangentSpace S p.val := fun _ => 0
    let e : ∀ p : boundary S, (TangentData.TangentSpace B p × ℝ) ≃ₗ[ℝ] TangentData.TangentSpace S p.val :=
      fun p => (empty p).elim
    exact ⟨L,N,e,hL,fun p => (empty p).elim,fun p => (empty p).elim,
      fun _ _ => ⟨0,fun p => (empty p).elim⟩,
      orient N (fun p => (empty p).elim) e (fun p => (empty p).elim)⟩
  | halfSpace =>
    let := V.topology
    obtain ⟨X,hX⟩ := Collars.exists_inward_field S V
    let N : ∀ p : boundary S, TangentData.TangentSpace S p.val := fun p => -X.val p.val
    have ho (p : boundary S) : IsOutward S p (N p) := by
      obtain ⟨c,hc,hp⟩ := S.smoothStructure.property.1.1 p.val
      refine ⟨c,hc,hp,V.fiberCoordinates.equiv c hc p.val hp,
        V.fiberCoordinates.isCoordinates c hc p.val hp,?_⟩
      unfold N
      erw [neg_neg (X.val p.val)]
      exact hX p c hc hp
    have hs (p : boundary S) :
        ∃ e : (TangentData.TangentSpace B p × ℝ) ≃ₗ[ℝ] TangentData.TangentSpace S p.val,
          ∀ v t, e (v,t) = L p v + t • N p := by
      obtain ⟨c,hc,hp⟩ := S.smoothStructure.property.1.1 p.val
      let E := V.fiberCoordinates.equiv c hc p.val hp
      obtain ⟨hi,hr⟩ := boundary_inclusion_image S B hb p c hc hp (L p) (hL p)
        E (V.fiberCoordinates.isCoordinates c hc p.val hp)
      refine split (E := TangentData.TangentSpace B p) (F := TangentData.TangentSpace S p.val) (L p) (N p) ((LinearMap.proj (Fin.last n)).comp E.toLinearMap) hi hr ?_
      change E (-X.val p.val) (Fin.last n) ≠ 0
      erw [map_neg E (X.val p.val),Pi.neg_apply]
      exact neg_ne_zero.mpr (hX p c hc hp).ne'
    choose e he using hs
    refine ⟨L,N,e,hL,ho,he,?_,orient N ho e he⟩
    intro i j
    let C (p : boundary S) (k : Fin n) :=
      (Q.space.bundle.trivialization j ⟨p.val, L p
        ((R.space.bundle.trivialization i).symm p (Pi.single k 1))⟩).2
    let Y (x : M) := (Q.space.bundle.trivialization j ⟨x,X.val x⟩).2
    let A (p : boundary S) : (Euclidean n × ℝ) →L[ℝ] Euclidean (n+1) :=
      (QuotientBundles.columnOperator (C p)).comp (ContinuousLinearMap.fst ℝ _ _) +
        (ContinuousLinearMap.snd ℝ _ ℝ).smulRight (-Y p.val)
    refine ⟨A,?_⟩
    intro p hi hj
    have hi' : p ∈ R.space.bundle.baseSet i := by rwa [R.baseSet]
    have hj' : p.val ∈ Q.space.bundle.baseSet j := by rwa [Q.baseSet]
    have hc : VectorSmoothAt B.smoothStructure.val
        (fun x => QuotientBundles.columnOperator (C x)) p :=
      BundleOperations.columnOperator_smooth (fun k => hm.2 i j k p ⟨hi',hj'⟩)
    have hy : VectorSmoothAt S.smoothStructure.val Y p.val := by
      have ht := manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ V.manifold.smoothStructure.property.1.1
        (fun x => (⟨x,X.val x⟩ : TangentBundleData.TotalSpace S))
        (fun z => (⟨z.1,z.2⟩ : Bundle.TotalSpace (Euclidean (n+1)) (TangentData.TangentSpace S)))
        X.smooth Q.smooth_from_original
      exact (Frames.trivializationCoordinates_smoothAt Q.space.bundle j
        ⟨p.val,X.val p.val⟩ hj').comp (g := fun x => ⟨x,X.val x⟩) (x := p.val)
          Q.space.bundle.totalManifold.smoothStructure.property.1.1 (ht p.val)
    have hy' := hy.comp (g := Subtype.val) (x := p) S.smoothStructure.property.1.1 (hb.1 p)
    have ha : VectorSmoothAt B.smoothStructure.val A p :=
      (hc.prod hy').postcomp (h := fun z => z.1.comp (ContinuousLinearMap.fst ℝ _ ℝ) +
        (ContinuousLinearMap.snd ℝ _ ℝ).smulRight (-z.2))
        ((contDiff_fst.clm_comp contDiff_const).add (contDiff_const.smulRight contDiff_snd.neg))
    let D := U.fiberCoordinates.equiv i.val i.property p hi
    let G := V.fiberCoordinates.equiv j.val j.property p.val hj
    have heq (v : TangentData.TangentSpace B p) (t : ℝ) : A p (D v,t) = G (e p (v,t)) := by
      have hd : R.space.bundle.fiberCoordinates i p hi' = D := by
        ext1 w
        exact R.coordinates i p hi w
      have hv : v = ∑ k : Fin n, D v k • D.symm (Pi.single k 1) := by
        simpa using (congrArg D.symm ((Pi.basisFun ℝ (Fin n)).sum_equivFun (D v))).symm
      have hC (k : Fin n) : C p k = G (L p (D.symm (Pi.single k 1))) := by
        unfold C
        rw [Q.coordinates j p.val hj, ← hd]
        rfl
      change QuotientBundles.columnOperator (C p) (D v) + t • (-Y p.val) = _
      rw [he,map_add,map_smul,QuotientBundles.columnOperator_apply]
      congr 1
      · conv_rhs => rw [hv]
        simp only [map_sum,map_smul,hC]
      · unfold Y N
        rw [Q.coordinates j p.val hj]
        exact congrArg (fun w : Euclidean (n+1) => t • w) (map_neg G (X.val p.val)).symm
    refine ⟨ha,ha.inverse ?_,heq⟩
    let H := ((D.symm.prodCongr (LinearEquiv.refl ℝ ℝ)).trans (e p)).trans G
    have heA : A p = H.toContinuousLinearEquiv.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      rintro ⟨w,t⟩
      change A p (w,t) = G (e p (D.symm w,t))
      simpa only [LinearEquiv.apply_symm_apply] using heq (D.symm w) t
    rw [heA]
    exact ContinuousLinearMap.isInvertible_equiv

end JointTopology.BoundaryStable
