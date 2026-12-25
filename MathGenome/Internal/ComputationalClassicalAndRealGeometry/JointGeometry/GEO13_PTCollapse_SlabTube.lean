import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PTCollapse_SlabTube
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse_Closed
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Tube
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.PTCollapse.SlabTube

open JointGeometry.Smooth JointGeometry.UniversalBundle
open Matrix Set Topology

noncomputable section

open scoped ContDiff unitInterval
open Filter
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData (Euclidean ModelChart)
open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.FiniteRegularityData (chartDerivative coordinateDerivative)
open SmoothManifolds.FiniteRegularity (exists_smooth_chart_coordinates smooth_jacobian_coordinateDerivative)
open SmoothManifolds.EuclideanTubular (finrank_add_finrank_dotOrthogonal isCompl_dotOrthogonal)
open SmoothManifolds.EuclideanTubular.NormalFrames
open SmoothManifolds.EuclideanTubularData (dotOrthogonal)
open private gram_invertible from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Tube

private theorem embeddedTangent_eq_chart {a : ModelKind} {m q : ℕ} {X : Type} [TopologicalSpace X]
    (S : Manifold m a X) (T : Manifold q .euclidean (Euclidean q))
    (hT : euclideanChart q ∈ T.smoothStructure.val) {j : X → Euclidean q}
    (hj : IsSmoothMap S T j) (p : X)
    (e : ModelChart m a X) (he : e ∈ S.smoothStructure.val) (hp : p ∈ e.source) :
    ambientTangent S j p = LinearMap.range (coordinateDerivative e j p).toLinearMap := by
  obtain ⟨L, hL, _⟩ := SmoothManifolds.differential_exists S T j hj p
  obtain ⟨A, hA⟩ := exists_smooth_chart_coordinates S p e he hp
  obtain ⟨B, hB⟩ := exists_smooth_chart_coordinates T (j p) (euclideanChart q) hT (mem_univ _)
  rw [ambientTangentEqDifferential S T hT j hj p L B hL hB]
  have h (v : Tangent S p) := smooth_jacobian_coordinateDerivative S T j hj p L hL
    e (euclideanChart q) he hT hp (mem_univ _) A B hA hB v
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨A v, (h v).symm⟩
  · rintro ⟨v, rfl⟩
    refine ⟨A.symm v, ?_⟩
    change B (L (A.symm v)) = chartDerivative e (euclideanChart q) j p v
    rw [h, A.apply_symm_apply]

private theorem embeddedLocalDerivative {a : ModelKind} {m q : ℕ} {X : Type} [TopologicalSpace X]
    (S : Manifold m a X) (T : Manifold q .euclidean (Euclidean q))
    (hT : euclideanChart q ∈ T.smoothStructure.val) {j : X → Euclidean q}
    (hj : IsSmoothEmbedding S T j) (p : X) (e : ModelChart m a X)
    (he : e ∈ S.smoothStructure.val) (hp : p ∈ e.source) :
    ∃ (U : Set (Euclidean m)) (F : Euclidean m → Euclidean q) (V : Set X),
      IsOpen U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U ∧ IsOpen V ∧ p ∈ V ∧ V ⊆ e.source ∧
      MapsTo (fun x => (e x).val) V U ∧ EqOn (fun x => F (e x).val) j V ∧
      ∀ x ∈ V, let D := fderiv ℝ F (e x).val
        Function.Injective D ∧ LinearMap.range D.toLinearMap = ambientTangent S j x := by
  obtain ⟨U, F, V, hU, hF, hV, hpV, hVe, hVU, hEq, hD⟩ :=
    coordinateDerivative_local_extension e j p hp ((hj.1 p).2 e he (euclideanChart q) hT hp (mem_univ _))
  have hj1 := SmoothManifolds.manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ j (by simp) hj.1
  refine ⟨U, F, V, hU, hF, hV, hpV, hVe, hVU, hEq, ?_⟩
  intro x hx
  have hd : coordinateDerivative e j x = fderiv ℝ F (e x).val := hD hx
  dsimp only
  rw [← hd]
  exact ⟨(SmoothManifolds.MapClasses.chart_invariants S T j hj1 x e (euclideanChart q)
    he hT (hVe hx) (mem_univ _)).2.1.mp (hj.2.2.1 x),
    (embeddedTangent_eq_chart S T hT hj.1 x e he (hVe hx)).symm⟩

private def orthogonalNormalProjection {q : ℕ} (P : Submodule ℝ (Euclidean q)) :
    Euclidean q →L[ℝ] Euclidean q :=
  ((dotOrthogonal P).projection P (isCompl_dotOrthogonal P).symm).toContinuousLinearMap

private theorem normalProj_mem {q : ℕ} (P : Submodule ℝ (Euclidean q)) (v : Euclidean q) :
    orthogonalNormalProjection P v ∈ dotOrthogonal P :=
  Submodule.projection_apply_mem _ _

private theorem normalProj_fixed {q : ℕ} (P : Submodule ℝ (Euclidean q)) {v : Euclidean q}
    (hv : v ∈ dotOrthogonal P) : orthogonalNormalProjection P v = v :=
  Submodule.projection_apply_left _ ⟨v, hv⟩

private theorem normalProj_zero {q : ℕ} (P : Submodule ℝ (Euclidean q)) {v : Euclidean q}
    (hv : v ∈ P) : orthogonalNormalProjection P v = 0 :=
  Submodule.projection_apply_right _ ⟨v, hv⟩

private theorem normalProj_gram {q m : ℕ} (D : Euclidean m →L[ℝ] Euclidean q)
    (hi : Function.Injective D) (v : Euclidean q) :
    orthogonalNormalProjection (LinearMap.range D.toLinearMap) v =
      v - D (((transpose m q D).comp D).inverse (transpose m q D v)) := by
  let A := (transpose m q D).comp D
  let u := A.inverse (transpose m q D v)
  let P := LinearMap.range D.toLinearMap
  have hv : v - D u ∈ dotOrthogonal P := by
    rintro w ⟨z, rfl⟩
    change dotProduct (v - D u) (D z) = 0
    rw [sub_dotProduct, ← dot_transpose m q D v z, ← dot_transpose m q D (D u) z]
    change dotProduct (transpose m q D v) z - dotProduct (A u) z = 0
    rw [(gram_invertible D hi).self_apply_inverse, sub_self]
  have hDu : D u ∈ P := ⟨u, rfl⟩
  have h := normalProj_fixed P hv
  rw [map_sub, normalProj_zero P hDu, sub_zero] at h
  exact h

private theorem continuous_normalProj {a : ModelKind} {m q : ℕ} {X : Type} [TopologicalSpace X]
    (S : Manifold m a X) (T : Manifold q .euclidean (Euclidean q))
    (hT : euclideanChart q ∈ T.smoothStructure.val) {j : X → Euclidean q}
    (hj : IsSmoothEmbedding S T j) (v : Euclidean q) :
    Continuous fun x => orthogonalNormalProjection (ambientTangent S j x) v := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨U, F, V, hU, hF, hV, hpV, _, hVU, _, hD⟩ :=
    embeddedLocalDerivative S T hT hj p e he hp
  let D := fderiv ℝ F
  let A := fun x => (transpose m q (D x)).comp (D x)
  have hDD : ContDiffOn ℝ (⊤ : ℕ∞) D U := hF.fderiv_of_isOpen hU (by simp)
  have hcD : ContinuousAt D (e p).val :=
    hDD.continuousOn.continuousAt (hU.mem_nhds (hVU hpV))
  have hcTr : ContinuousAt (fun x => transpose m q (D x)) (e p).val :=
    (transpose m q).continuous.continuousAt.comp hcD
  have hcA : ContinuousAt A (e p).val := hcTr.clm_comp hcD
  have hAinv : (A (e p).val).IsInvertible := gram_invertible (D (e p).val) (hD p hpV).1
  have hcInv : ContinuousAt (fun x => (A x).inverse) (e p).val :=
    ContinuousAt.comp (f := A) (g := ContinuousLinearMap.inverse)
      (hAinv.contDiffAt_map_inverse (n := ⊤)).continuousAt hcA
  let G := fun x => v - D x ((A x).inverse (transpose m q (D x) v))
  have hc : ContinuousAt G (e p).val :=
    continuousAt_const.sub (hcD.clm_apply (hcInv.clm_apply (hcTr.clm_apply continuousAt_const)))
  have heC : ContinuousAt (fun x : X => (e x).val) p :=
    ContinuousAt.comp (f := e) (g := Subtype.val)
      continuous_subtype_val.continuousAt (e.continuousAt hp)
  refine (ContinuousAt.comp (f := fun x : X => (e x).val) (g := G) hc heC).congr ?_
  filter_upwards [hV.mem_nhds hpV] with x hx
  rw [← (hD x hx).2]
  exact (normalProj_gram _ (hD x hx).1 v).symm

private theorem normalProj_pair {q : ℕ} (P : Submodule ℝ (Euclidean q)) (v w : Euclidean q) :
    dotProduct (orthogonalNormalProjection P v) w =
      dotProduct v (orthogonalNormalProjection P w) := by
  let N := dotOrthogonal P
  let H := P.prodEquivOfIsCompl N (isCompl_dotOrthogonal P)
  let G := orthogonalNormalProjection P
  have hsplit (u : Euclidean q) : u = (H.symm u).1.val + (H.symm u).2.val :=
    (H.apply_symm_apply u).symm
  have hG (u : Euclidean q) : G u = (H.symm u).2.val := by
    calc
      G u = G ((H.symm u).1.val + (H.symm u).2.val) := congrArg G (hsplit u)
      _ = (H.symm u).2.val := by
        rw [map_add, normalProj_zero P (H.symm u).1.property,
          normalProj_fixed P (H.symm u).2.property, zero_add]
  have hv : dotProduct (H.symm v).2.val (H.symm w).1.val = 0 :=
    (H.symm v).2.property _ (H.symm w).1.property
  have hw : dotProduct (H.symm v).1.val (H.symm w).2.val = 0 := by
    rw [dotProduct_comm]
    exact (H.symm w).2.property _ (H.symm v).1.property
  change dotProduct (G v) w = dotProduct v (G w)
  rw [hG v, hG w]
  calc
    _ = dotProduct (H.symm v).2.val (H.symm w).2.val := by
      conv_lhs => rw [hsplit w]
      rw [dotProduct_add, hv, zero_add]
    _ = _ := by
      conv_rhs => rw [hsplit v]
      rw [add_dotProduct, hw, zero_add]

private theorem ambientTangent_rank {a : ModelKind} {m q : ℕ} {W : Type} [TopologicalSpace W]
    (S : Manifold m a W) (T : Manifold q .euclidean (Euclidean q))
    (hT : euclideanChart q ∈ T.smoothStructure.val) {j : W → Euclidean q}
    (hj : IsSmoothEmbedding S T j) (x : W) :
    Module.finrank ℝ (ambientTangent S j x) = m := by
  obtain ⟨e, he, hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨_, _, _, _, _, _, hxV, _, _, _, hD⟩ :=
    embeddedLocalDerivative S T hT hj x e he hx
  rw [← (hD x hxV).2, LinearMap.finrank_range_of_inj (hD x hxV).1]
  simp [Euclidean]

private theorem normalFiber_rank {a : ModelKind} {m q : ℕ} {W : Type} [TopologicalSpace W]
    (S : Manifold m a W) (T : Manifold q .euclidean (Euclidean q))
    (hT : euclideanChart q ∈ T.smoothStructure.val) {j : W → Euclidean q}
    (hj : IsSmoothEmbedding S T j) (x : W) :
    Module.finrank ℝ (normalFiber S j x) + m = q := by
  have hc := finrank_add_finrank_dotOrthogonal (ambientTangent S j x)
  rw [ambientTangent_rank S T hT hj x] at hc
  exact (Nat.add_comm ..).trans hc

/-- The Gauss map uses the orthogonal projection to the full embedded normal
space, including over the intrinsic boundary. -/
private theorem gauss_of_embedding {a : ModelKind} {m q c : ℕ} {W : Type} [TopologicalSpace W]
    (S : Manifold m a W) (T : Manifold q .euclidean (Euclidean q))
    (hT : euclideanChart q ∈ T.smoothStructure.val) {j : W → Euclidean q}
    (hj : IsSmoothEmbedding S T j) (hdim : c + m = q) :
    ∃ G : C(W, Grassmannian c q), ∀ x, plane (G x) = normalFiber S j x := by
  let P := fun x : W => ambientTangent S j x
  let A := fun x : W => orthogonalNormalProjection (P x)
  let M := fun x : W => LinearMap.toMatrix' (A x).toLinearMap
  have hM (x : W) (v : Euclidean q) : M x *ᵥ v = A x v := by
    change (M x).toLin' v = _
    simp [M]
  have hsym (x : W) : (M x)ᵀ = M x := by
    ext i l
    have h := normalProj_pair (P x) (Pi.single i 1) (Pi.single l 1)
    simpa [M, A, LinearMap.toMatrix'_apply, Matrix.transpose_apply,
      dotProduct_single, single_dotProduct] using h
  have hidem (x : W) : M x * M x = M x := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul]
    apply LinearMap.ext
    intro v
    change M x *ᵥ (M x *ᵥ v) = M x *ᵥ v
    simp only [hM]
    exact normalProj_fixed (P x) (normalProj_mem (P x) v)
  have hrange (x : W) : LinearMap.range (A x).toLinearMap = normalFiber S j x := by
    ext v
    exact ⟨by rintro ⟨w, rfl⟩; exact normalProj_mem (P x) w,
      fun h => ⟨v, normalProj_fixed (P x) h⟩⟩
  have htrace (x : W) : (M x).trace = (c : ℝ) := by
    have he : (M x).toLin' = (A x).toLinearMap := by simp [M]
    have h : IsIdempotentElem (M x).toLin' := by
      change (M x).toLin' ∘ₗ (M x).toLin' = _
      rw [← Matrix.toLin'_mul, hidem x]
    have ht := ((LinearMap.isProj_range_iff_isIdempotentElem _).2 h).trace (R := ℝ)
    rw [Matrix.trace_toLin'_eq, he, hrange] at ht
    have hr := normalFiber_rank S T hT hj x
    rw [show Module.finrank ℝ (normalFiber S j x) = c by omega] at ht
    exact ht
  refine ⟨⟨fun x => ⟨M x, hsym x, hidem x, htrace x⟩, ?_⟩, ?_⟩
  · apply Continuous.subtype_mk
    apply continuous_matrix
    intro i l
    simp only [M, LinearMap.toMatrix'_apply]
    exact (continuous_apply i).comp (continuous_normalProj S T hT hj _)
  · intro x
    ext v
    rw [JointGeometry.UniversalBundle.memPlane]
    change M x *ᵥ v = v ↔ _
    rw [hM]
    exact ⟨fun he => he ▸ normalProj_mem (P x) v, normalProj_fixed (P x)⟩

open SmoothManifolds.ModelData (modelSet)
open SmoothManifolds.BoundaryData (intrinsicBoundary)
open JointGeometry.PTCollapse.SlabTube.Specs

open private euclideanInteriorChart euclideanInteriorChart_source euclideanInteriorChart_val
  from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products

set_option maxHeartbeats 800000 in
private theorem local_addition_interior {a : ModelKind} {m q : ℕ} {W : Type} [TopologicalSpace W]
    (S : Manifold m a W) (T : Manifold q .euclidean (Euclidean q))
    (hT : euclideanChart q ∈ T.smoothStructure.val) {j : W → Euclidean q}
    (hj : IsSmoothEmbedding S T j) (p : W) (hp : p ∉ intrinsicBoundary S) :
    ∃ V : Set (NormalTotal S j), IsOpen V ∧
      (⟨(p, 0), (normalFiber S j p).zero_mem⟩ : NormalTotal S j) ∈ V ∧
      IsOpenEmbedding (V.domRestrict (fun z => j z.val.1 + z.val.2)) := by
  obtain ⟨e, he, hpe⟩ := S.smoothStructure.property.1.1 p
  let e' := euclideanInteriorChart e
  have hpe' : p ∈ e'.source := by
    rw [euclideanInteriorChart_source]
    refine ⟨hpe, ?_⟩
    by_contra hn
    exact hp ((SmoothManifolds.intrinsicBoundary_iff_chart S e he p hpe).mpr
      ((SmoothManifolds.mem_modelFace_iff_not_mem_interior (e p)).mpr hn))
  obtain ⟨U, F, V, hU, hF, hV, hpV, hVe, hVU, hEq, hD⟩ :=
    embeddedLocalDerivative S T hT hj p e he hpe
  let x := (e p).val
  let D := fderiv ℝ F
  obtain ⟨O, hO, hOU, hxO, B, K, hB, hK, hBK⟩ :=
    exists_local_normal_frames hU D (hF.fderiv_of_isOpen hU (by simp))
      x (hVU hpV) (hD p hpV).1
  let H := fun z : Euclidean m × Euclidean (q - m) => F z.1 + B z.1 z.2
  have hDF : HasFDerivAt F (D x) x :=
    (hF.contDiffAt (hU.mem_nhds (hVU hpV))).differentiableAt (by simp) |>.hasFDerivAt
  have hCB : ContDiffAt ℝ (⊤ : ℕ∞) B x := hB.contDiffAt (hO.mem_nhds hxO)
  have hDH : HasFDerivAt H ((D x).coprod (B x)) (x, 0) :=
    (hDF.comp (x, (0 : Euclidean (q - m))) (hasFDerivAt_fst (𝕜 := ℝ))).add
      (hasFDerivAt_varying_linear_zero (hCB.differentiableAt (by simp)))
  have hCH : ContDiffAt ℝ (⊤ : ℕ∞) H (x, 0) := by
    exact (ContDiffAt.comp (f := Prod.fst) (g := F) (x, (0 : Euclidean (q - m)))
      (hF.contDiffAt (hU.mem_nhds (hVU hpV))) contDiffAt_fst).add
      ((ContDiffAt.comp (f := Prod.fst) (g := B) (x, (0 : Euclidean (q - m)))
        hCB contDiffAt_fst).clm_apply contDiffAt_snd)
  have hcompl : IsCompl (LinearMap.range (D x).toLinearMap)
      (LinearMap.range (B x).toLinearMap) := by
    rw [(hBK x hxO).1]
    exact isCompl_dotOrthogonal _
  let L := (LinearEquiv.prodCongr
    (LinearEquiv.ofInjective (D x).toLinearMap (hD p hpV).1)
    (LinearEquiv.ofInjective (B x).toLinearMap (fun u v huv => by
      have hh : K x (B x u) = K x (B x v) := congrArg (K x) huv
      rw [(hBK x hxO).2.1, (hBK x hxO).2.1] at hh
      exact hh))).trans
    ((LinearMap.range (D x).toLinearMap).prodEquivOfIsCompl
      (LinearMap.range (B x).toLinearMap) hcompl)
  have hL : L.toContinuousLinearEquiv.toContinuousLinearMap = (D x).coprod (B x) := by
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    rfl
  let h := hCH.toOpenPartialHomeomorph H (f' := L.toContinuousLinearEquiv)
    (hL ▸ hDH) (by simp)
  have hh : (x, 0) ∈ h.source :=
    hCH.mem_toOpenPartialHomeomorph_source (hL ▸ hDH) (by simp)
  let A : Set W := V ∩ (e'.source ∩ {y | (e' y).val ∈ O})
  have hA : IsOpen A := hV.inter (e'.isOpen_inter_preimage (hO.preimage continuous_subtype_val))
  have hpA : p ∈ A := ⟨hpV, hpe', hxO⟩
  let eA := e'.restrOpen A hA
  have heA : eA.source = A :=
    (e'.restrOpen_source A hA).trans (inter_eq_right.mpr (fun _ hy => hy.2.1))
  have hbase : IsOpenEmbedding (fun y : A => (e' y.val).val) := by
    have hh := ((show IsOpen (modelSet m .euclidean) from isOpen_univ).isOpenEmbedding_subtypeVal).comp
      eA.isOpenEmbedding_restrict
    rw [heA] at hh
    exact hh
  let base := hbase.toHomeomorph
  let N := {z : NormalTotal S j | z.val.1 ∈ A}
  have hN : IsOpen N := hA.preimage (continuous_fst.comp continuous_subtype_val)
  have hBK' (y : A) :
      LinearMap.range (B (e' y.val).val).toLinearMap = normalFiber S j y.val ∧
      (∀ u, K (e' y.val).val (B (e' y.val).val u) = u) ∧
      ∀ v ∈ normalFiber S j y.val, B (e' y.val).val (K (e' y.val).val v) = v := by
    have hb := hBK _ y.property.2.2
    rw [euclideanInteriorChart_val, (hD y.val y.property.1).2] at hb
    exact hb
  let aBase : N → A := fun z => ⟨z.val.val.1, z.property⟩
  have haBase : Continuous aBase :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  let aVector : N → Euclidean q := fun z => z.val.val.2
  have haVector : Continuous aVector :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  let chart : N ≃ₜ (range (fun y : A => (e' y.val).val) × Euclidean (q - m)) := {
    toFun := fun z => (base (aBase z), K (base (aBase z)).val (aVector z))
    invFun := fun z =>
      let y := base.symm z.1
      ⟨⟨(y.val, B z.1.val z.2), by
        rw [← (hBK' y).1]
        exact ⟨z.2, by change B (base y).val z.2 = _; rw [base.apply_symm_apply]⟩⟩, y.property⟩
    left_inv := by
      intro z
      apply Subtype.ext
      apply Subtype.ext
      change ((base.symm (base (aBase z))).val,
        B (base (aBase z)).val (K (base (aBase z)).val (aVector z))) = z.val.val
      rw [base.symm_apply_apply]
      exact Prod.ext rfl ((hBK' (aBase z)).2.2 _ z.val.property)
    right_inv := by
      rintro ⟨y, u⟩
      change (base (base.symm y), K (base (base.symm y)).val (B y.val u)) = _
      rw [base.apply_symm_apply]
      apply congrArg (fun w => (y, w))
      have he : (e' (base.symm y).val).val = y.val := congrArg Subtype.val (base.apply_symm_apply y)
      simpa only [he] using (hBK' (base.symm y)).2.1 u
    continuous_toFun := by
      have hc := base.continuous.comp haBase
      refine hc.prodMk ((hK.continuousOn.comp_continuous (continuous_subtype_val.comp hc) ?_).clm_apply haVector)
      exact fun z => (aBase z).property.2.2
    continuous_invFun := by
      have hc : Continuous (fun z : range (fun y : A => (e' y.val).val) × Euclidean (q - m) =>
          (base.symm z.1).val) :=
        continuous_subtype_val.comp (base.symm.continuous.comp continuous_fst)
      have hc' : Continuous (fun z : range (fun y : A => (e' y.val).val) × Euclidean (q - m) =>
          z.1.val) := continuous_subtype_val.comp continuous_fst
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact hc.prodMk ((hB.continuousOn.comp_continuous hc' (by
        rintro ⟨⟨_, y, rfl⟩, u⟩
        exact y.property.2.2)).clm_apply continuous_snd)
  }
  let coordinates : N → Euclidean m × Euclidean (q - m) := fun z =>
    ((chart z).1.val, (chart z).2)
  have hcoord : IsOpenEmbedding coordinates :=
    ((hbase.isOpen_range.isOpenEmbedding_subtypeVal).prodMap IsOpenEmbedding.id).comp
      chart.isOpenEmbedding
  let Z : Set N := coordinates ⁻¹' h.source
  have hZ : IsOpen Z := h.open_source.preimage hcoord.continuous
  let U' : Set (NormalTotal S j) := Subtype.val '' Z
  have hU' : IsOpen U' := hN.isOpenMap_subtype_val Z hZ
  let z : NormalTotal S j := ⟨(p, 0), (normalFiber S j p).zero_mem⟩
  have hz : (⟨z, hpA⟩ : N) ∈ Z := by
    change (x, K x 0) ∈ h.source
    rw [map_zero]
    exact hh
  refine ⟨U', hU', ⟨⟨z, hpA⟩, hz, rfl⟩, ?_⟩
  let into : U' → N := fun y => ⟨y.val, by obtain ⟨u, _, hu⟩ := y.property; exact hu ▸ u.property⟩
  have hi : IsOpenEmbedding into := by
    apply IsOpenEmbedding.of_comp into hN.isOpenEmbedding_subtypeVal
    exact hU'.isOpenEmbedding_subtypeVal
  let loc : U' → h.source := fun y => ⟨coordinates (into y), by
    obtain ⟨u, hu, heq⟩ := y.property
    have he' : into y = u := Subtype.ext heq.symm
    exact he' ▸ hu⟩
  have hl : IsOpenEmbedding loc := by
    apply IsOpenEmbedding.of_comp loc h.open_source.isOpenEmbedding_subtypeVal
    exact hcoord.comp hi
  convert h.isOpenEmbedding_restrict.comp hl using 1
  funext y
  change j y.val.val.1 + y.val.val.2 =
    F (e' y.val.val.1).val + B (e' y.val.val.1).val (K (e' y.val.val.1).val y.val.val.2)
  have hf : F (e y.val.val.1).val = j y.val.val.1 := hEq (into y).property.1
  rw [euclideanInteriorChart_val, hf]
  exact congrArg (j y.val.val.1 + ·)
    ((hBK' (aBase (into y))).2.2 _ y.val.property).symm

/-- An ambient differentiable parametrization through a smooth embedded
manifold has derivative in its full tangent, even with a one-sided domain. -/
private theorem derivative_range_of_local_lift {a : ModelKind} {m q : ℕ}
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {W : Type} [TopologicalSpace W] (S : Manifold m a W)
    (T : Manifold q .euclidean (Euclidean q))
    (hT : euclideanChart q ∈ T.smoothStructure.val)
    {j : W → Euclidean q} (hj : IsSmoothEmbedding S T j)
    {s : Set P} {u : P} (hu : u ∈ s)
    (hs : UniqueDiffWithinAt ℝ s u)
    (g : P → W) (hg : ContinuousWithinAt g s u)
    (f : P → Euclidean q) (F' : P →L[ℝ] Euclidean q)
    (hf : HasFDerivAt f F' u) (heq : f =ᶠ[𝓝[s] u] j ∘ g) :
    LinearMap.range F'.toLinearMap ≤ ambientTangent S j (g u) := by
  obtain ⟨e, he, hpe⟩ := S.smoothStructure.property.1.1 (g u)
  obtain ⟨U, F, V, hU, hF, hV, hpV, _, hVU, hEq, hD⟩ :=
    embeddedLocalDerivative S T hT hj (g u) e he hpe
  let x := (e (g u)).val
  let D := fderiv ℝ F x
  obtain ⟨L₀, hL₀⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hD (g u) hpV).1)
  let L := L₀.toContinuousLinearMap
  have hL (v : Euclidean m) : L (D v) = v := LinearMap.congr_fun hL₀ v
  let B : Euclidean m → Euclidean m := fun y => L (F y)
  have hB : ContDiffAt ℝ (⊤ : ℕ∞) B x :=
    L.contDiff.contDiffAt.comp x (hF.contDiffAt (hU.mem_nhds (hVU hpV)))
  have hF' : HasFDerivAt F D x :=
    ((hF.contDiffAt (hU.mem_nhds (hVU hpV))).differentiableAt (by simp)).hasFDerivAt
  have hder : HasFDerivAt B (ContinuousLinearEquiv.refl ℝ (Euclidean m)).toContinuousLinearMap x := by
    have he : L.comp D = (ContinuousLinearEquiv.refl ℝ (Euclidean m)).toContinuousLinearMap :=
      ContinuousLinearMap.ext hL
    exact he ▸ L.hasFDerivAt.comp x hF'
  let inv := hB.localInverse hder (by simp)
  have hinv : ContDiffAt ℝ (⊤ : ℕ∞) inv (B x) := hB.to_localInverse hder (by simp)
  have hleft : inv (B x) = x := hB.localInverse_apply_image hder (by simp)
  have hf0 : f u = j (g u) := heq.eq_of_nhdsWithin hu
  have hBx : B x = L (f u) := by
    change L (F x) = L (f u)
    rw [hf0]
    exact congrArg L (hEq hpV)
  let G : P → Euclidean m := fun w => inv (L (f w))
  have hG : G u = x := by dsimp [G]; rw [← hBx, hleft]
  have hGdiff : DifferentiableAt ℝ G u := by
    have hh : DifferentiableAt ℝ inv (L (f u)) :=
      (hBx ▸ hinv).differentiableAt (by simp)
    exact hh.comp u (L.differentiableAt.comp u hf.differentiableAt)
  have hFG : F ∘ G =ᶠ[𝓝[s] u] f := by
    let h := hB.toOpenPartialHomeomorph B hder (by simp)
    have hx : x ∈ h.source := hB.mem_toOpenPartialHomeomorph_source hder (by simp)
    have hc : ContinuousWithinAt (fun z => (e (g z)).val) s u :=
      (continuous_subtype_val.continuousAt.comp (e.continuousAt hpe)).comp_continuousWithinAt hg
    filter_upwards [heq, hg (hV.mem_nhds hpV), hc (h.open_source.mem_nhds hx)] with w hw hwV hwx
    have hew : F (e (g w)).val = j (g w) := hEq hwV
    have hBW : L (f w) = B (e (g w)).val := by
      change L (f w) = L (F (e (g w)).val)
      rw [hw, hew]
      rfl
    have hw' : inv (B (e (g w)).val) = (e (g w)).val := h.left_inv hwx
    change F (inv (L (f w))) = f w
    rw [hBW, hw', hew, hw]
    rfl
  have hcomp := (hG.symm ▸ hF' : HasFDerivAt F D (G u)).comp u hGdiff.hasFDerivAt
  have hs' := (hcomp.hasFDerivWithinAt.congr_of_eventuallyEq hFG.symm
    (by rw [Function.comp_apply, hG, hf0]; exact (hEq hpV).symm)).fderivWithin hs
  have hd : F' = D.comp (fderiv ℝ G u) :=
    (hf.hasFDerivWithinAt.fderivWithin hs).symm.trans hs'
  rw [hd, ← (hD (g u) hpV).2]
  rintro v ⟨w, rfl⟩
  exact ⟨fderiv ℝ G u w, rfl⟩

open scoped unitInterval

private def slabCoordinates {q : ℕ} (v : Euclidean (q + 1)) : I × Euclidean q :=
  (projIcc 0 1 zero_le_one (v (Fin.last q)), Fin.init v)

private theorem continuous_slabCoordinates {q : ℕ} : Continuous (slabCoordinates (q := q)) := by
  exact (continuous_projIcc.comp (continuous_apply _)).prodMk
    (continuous_pi fun i => continuous_apply i.castSucc)

private theorem slabCoordinates_embedding {q : ℕ}
    (U : Set (Euclidean (q + 1))) (hU : ∀ v ∈ U, v (Fin.last q) ∈ Icc 0 1) :
    IsEmbedding (U.domRestrict (slabCoordinates (q := q))) := by
  let inv : I × Euclidean q → Euclidean (q + 1) := fun u => Fin.snoc u.2 u.1.val
  have hi : Continuous inv := by
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa [inv, Function.comp_def] using (continuous_subtype_val.comp continuous_fst :
        Continuous (fun u : I × Euclidean q => u.1.val))
    · simpa [inv, Function.comp_def] using ((continuous_apply i).comp continuous_snd :
        Continuous (fun u : I × Euclidean q => u.2 i))
  have hh : inv ∘ U.domRestrict slabCoordinates = Subtype.val := by
    funext v
    simp only [Function.comp_apply, domRestrict_apply, inv, slabCoordinates]
    rw [projIcc_of_mem _ (hU v.val v.property), Fin.snoc_init_self]
  apply IsEmbedding.of_comp (continuous_slabCoordinates.comp continuous_subtype_val) hi
  change IsEmbedding (inv ∘ U.domRestrict slabCoordinates)
  rw [hh]
  exact IsEmbedding.subtypeVal

private theorem coordinate_sq_le {q : ℕ} (v : Euclidean q) (i : Fin q) :
    (v i)^2 ≤ squaredLength v :=
  Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

/-- Shrink once for local invertibility and once to keep every normal
displacement over the interior away from the faces of the slab. -/
private theorem uniform_slab_addition {X : Type} [TopologicalSpace X] [CompactSpace X]
    {q : ℕ} (N : X → Submodule ℝ (Euclidean (q + 1))) (j : X → Euclidean (q + 1))
    (hj : IsEmbedding j) (hheight : ∀ x, j x (Fin.last q) ∈ Icc 0 1)
    (A : Set X) (hA : IsOpen A)
    (hnear : ∀ x, j x (Fin.last q) = 0 ∨ j x (Fin.last q) = 1 → x ∈ A)
    (hflat : ∀ x ∈ A, ∀ v ∈ N x, v (Fin.last q) = 0)
    (hloc : ∀ x : X, ∃ U : Set {z : X × Euclidean (q + 1) // z.2 ∈ N z.1},
      IsOpen U ∧ ⟨(x, 0), (N x).zero_mem⟩ ∈ U ∧
      IsOpenEmbedding (U.domRestrict (fun z => slabCoordinates (j z.val.1 + z.val.2))))
    (R : ℝ) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧
      let D := {z : {p : X × Euclidean (q + 1) // p.2 ∈ N p.1} |
        squaredLength z.val.2 < r ^ 2}
      let add := fun z : D => j z.val.val.1 + z.val.val.2
      ∃ h : ∀ z : D, add z (Fin.last q) ∈ Icc 0 1,
        IsOpenEmbedding (fun z : D =>
          ((⟨add z (Fin.last q), h z⟩ : I), Fin.init (add z))) ∧
        ∀ z : D, ∀ t ∈ ({0, 1} : Set ℝ),
          add z (Fin.last q) = t ↔ j z.val.val.1 (Fin.last q) = t := by
  let D := {z : X × Euclidean (q + 1) // z.2 ∈ N z.1}
  let F : D → I × Euclidean q := fun z => slabCoordinates (j z.val.1 + z.val.2)
  have hF : Continuous F := continuous_slabCoordinates.comp
    (((hj.continuous.comp continuous_fst).add continuous_snd).comp continuous_subtype_val)
  have hz : IsEmbedding (fun x : X => F ⟨(x, 0), (N x).zero_mem⟩) := by
    have hh := (slabCoordinates_embedding (range j)
      (by rintro _ ⟨x, rfl⟩; exact hheight x)).comp hj.toHomeomorph.isEmbedding
    simpa [F, Function.comp_def] using hh
  obtain ⟨ρ, hρ, hdisk⟩ := Closed.uniform_normal_disk_of_local N F hF hz hloc
  let O : Set (X × Euclidean (q + 1)) :=
    (A ×ˢ univ) ∪ {z | (j z.1 + z.2) (Fin.last q) ∈ Ioo 0 1}
  have hO : IsOpen O := (hA.prod isOpen_univ).union
    (isOpen_Ioo.preimage ((continuous_apply _).comp
      ((hj.continuous.comp continuous_fst).add continuous_snd)))
  have hzero : (univ : Set X) ×ˢ ({0} : Set (Euclidean (q + 1))) ⊆ O := by
    rintro ⟨x, v⟩ ⟨_, hv⟩
    have hv' : v = 0 := hv
    subst v
    by_cases hx : j x (Fin.last q) = 0 ∨ j x (Fin.last q) = 1
    · exact Or.inl ⟨hnear x hx, mem_univ _⟩
    · have h := hheight x
      have ha := lt_of_le_of_ne h.1 (Ne.symm (not_or.mp hx).1)
      have hb := lt_of_le_of_ne h.2 (not_or.mp hx).2
      refine Or.inr ?_
      change (j x + 0) (Fin.last q) ∈ Ioo 0 1
      rw [add_zero]
      exact ⟨ha, hb⟩
  obtain ⟨C, B, _, hB, hC, hB₀, hCB⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hO hzero
  obtain ⟨s, hs, hsB⟩ := Metric.isOpen_iff.mp hB 0 (hB₀ (mem_singleton _))
  let r := min (R / 2) (min ρ s)
  have hr : 0 < r := lt_min (half_pos hR) (lt_min hρ hs)
  have hrρ : r ≤ ρ := (min_le_right ..).trans (min_le_left ..)
  have hrs : r ≤ s := (min_le_right ..).trans (min_le_right ..)
  let U : Set D := {z | squaredLength z.val.2 < r^2}
  have hlen : Continuous (squaredLength (ι := Fin (q + 1))) := by
    unfold squaredLength
    fun_prop
  have hU : IsOpen U := isOpen_lt (hlen.comp
    (continuous_snd.comp continuous_subtype_val)) continuous_const
  have hUO (z : U) : z.val.val ∈ O := by
    apply hCB
    refine ⟨hC (mem_univ _), hsB ?_⟩
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hs]
    intro i
    rw [Real.norm_eq_abs]
    apply (sq_lt_sq₀ (abs_nonneg _) hs.le).mp
    rw [sq_abs]
    exact ((coordinate_sq_le z.val.val.2 i).trans_lt z.property).trans_le
      (by nlinarith)
  have hmem (z : U) : (j z.val.val.1 + z.val.val.2) (Fin.last q) ∈ Icc 0 1 := by
    rcases hUO z with h | h
    · change j z.val.val.1 (Fin.last q) + z.val.val.2 (Fin.last q) ∈ Icc 0 1
      rw [hflat _ h.1 _ z.val.property, add_zero]
      exact hheight _
    · exact Ioo_subset_Icc_self h
  refine ⟨r, hr, (min_le_left ..).trans_lt (half_lt_self hR), hmem, ?_, ?_⟩
  · let V : Set D := {z | squaredLength z.val.2 < ρ^2}
    have hSub : U ⊆ V := fun z hz =>
      (show squaredLength z.val.2 < r ^ 2 from hz).trans_le (by nlinarith)
    let inc : U → V := fun z => ⟨z.val, hSub z.property⟩
    have hi : IsOpenEmbedding inc := by
      apply IsOpenEmbedding.of_comp inc (g := (Subtype.val : V → D))
        ((isOpen_lt (hlen.comp
          (continuous_snd.comp continuous_subtype_val)) continuous_const).isOpenEmbedding_subtypeVal)
      exact hU.isOpenEmbedding_subtypeVal
    convert hdisk.comp hi using 1
    funext z
    change (_, _) = slabCoordinates (j z.val.val.1 + z.val.val.2)
    have he := projIcc_of_mem (a := (0 : ℝ)) (b := 1) zero_le_one (hmem z)
    exact Prod.ext he.symm rfl
  · intro z t ht
    rcases hUO z with h | h
    · change j z.val.val.1 (Fin.last q) + z.val.val.2 (Fin.last q) = t ↔ _
      rw [hflat _ h.1 _ z.val.property, add_zero]
    · by_cases hzA : z.val.val.1 ∈ A
      · change j z.val.val.1 (Fin.last q) + z.val.val.2 (Fin.last q) = t ↔ _
        rw [hflat _ hzA _ z.val.property, add_zero]
      · rcases (show t = 0 ∨ t = 1 by simpa using ht) with rfl | rfl
        · exact iff_of_false (ne_of_gt h.1) (fun he => hzA (hnear _ (Or.inl he)))
        · exact iff_of_false (ne_of_lt h.2) (fun he => hzA (hnear _ (Or.inr he)))

open SmoothManifolds.CollarData (SmoothCollar CollarTime)

/-- Insert horizontal coordinates and height into the ambient space, leaving
the extra horizontal coordinates zero. -/
private def collarLinear {q k : ℕ} : (Euclidean q × ℝ) →L[ℝ] Euclidean (q + k + 1) :=
  (show (Euclidean q × ℝ) →ₗ[ℝ] Euclidean (q + k + 1) from {
    toFun := fun z => Fin.snoc (Fin.append z.1 (0 : Euclidean k)) z.2
    map_add' := by
      intro u v
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp only [Fin.snoc_castSucc, Pi.add_apply]
        exact Fin.addCases (fun i => by simp) (fun i => by simp) i
    map_smul' := by
      intro c u
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp only [Fin.snoc_castSucc, Pi.smul_apply]
        exact Fin.addCases (fun i => by simp) (fun i => by simp) i
  }).toContinuousLinearMap

private theorem collarLinear_apply {q k : ℕ} (w : Euclidean q) (v : ℝ) :
    collarLinear (k := k) (w, v) = Fin.snoc (Fin.append w (0 : Euclidean k)) v := rfl

open JointGeometry.PTCollapse.Specs (Embedded)

set_option maxHeartbeats 1000000 in
/-- The full normal of the prescribed product has no height component.
The derivative calculation uses a one-sided parameter domain at time zero. -/
private theorem normal_on_collar {d n k : ℕ} {a : ModelKind} {W : Type} [TopologicalSpace W]
    {S : Manifold (d + 1) a W} {T : Manifold (d + n + k + 1) .euclidean _}
    (hT : euclideanChart (d + n + k + 1) ∈ T.smoothStructure.val)
    {j : W → Euclidean (d + n + k + 1)} (hj : IsSmoothEmbedding S T j)
    (E : Embedded d n) (c : SmoothCollar S)
    (b : E.carrier → boundary S) (hb : Continuous b) {ε sgn τ : ℝ}
    (hε : ε < 1) (hsgn : sgn ≠ 0)
    (hprod : ∀ (x : E.carrier) (u : CollarTime), u.val < ε →
      j (c.toHomeomorph (b x, u)).val = Fin.snoc (Fin.append x.val (0 : Euclidean k)) (sgn * u.val + τ))
    (x : E.carrier) (u : CollarTime) (hu : u.val < ε)
    (v : Euclidean (d + n + k + 1)) :
    v ∈ normalFiber S j (c.toHomeomorph (b x, u)).val ↔
      ∃ (w : Euclidean (d + n)) (h : Euclidean k),
        w ∈ normalFiber E.manifold Subtype.val x ∧ v = Fin.snoc (Fin.append w h) 0 := by
  obtain ⟨e, he, hxe⟩ := E.manifold.smoothStructure.property.1.1 x
  obtain ⟨U, F, V, hU, hF, hV, hxV, hVe, hVU, hEq, hD⟩ :=
    embeddedLocalDerivative E.manifold E.ambient E.standard E.embedding x e he hxe
  let e' := e.restrOpen V hV
  have he' : e'.source = V := inter_eq_right.mpr hVe
  let y := (e x).val
  let D := fderiv ℝ F y
  let A := Subtype.val '' e'.target
  have hA : IsOpen A :=
    (show IsOpen (modelSet d .euclidean) from isOpen_univ).isOpenMap_subtype_val _ e'.open_target
  have hxA : y ∈ A := ⟨e' x, e'.map_source (he'.symm ▸ hxV), rfl⟩
  let B : Set ℝ := Ico 0 ε
  let s : Set (Euclidean d × ℝ) := A ×ˢ B
  let z := (y, u.val)
  have hz : z ∈ s := ⟨hxA, u.property.1, hu⟩
  let point : Euclidean d → E.carrier := fun w => e'.symm ⟨w, mem_univ _⟩
  let tm : ℝ → CollarTime := fun t =>
    if h : t ∈ Ico (0 : ℝ) 1 then ⟨t, h⟩ else SmoothManifolds.CollarData.timeZero
  have htm (t : ℝ) (ht : t ∈ B) : (tm t).val = t :=
    congrArg Subtype.val (dite_eq_left (show t ∈ Ico (0 : ℝ) 1 from ⟨ht.1, ht.2.trans hε⟩))
  let g : Euclidean d × ℝ → W := fun w => (c.toHomeomorph (b (point w.1), tm w.2)).val
  have hpoint : ContinuousOn point A := by
    apply e'.symm.continuousOn.comp
      ((continuous_id.subtype_mk (fun _ => mem_univ _)).continuousOn)
    rintro _ ⟨w, hw, rfl⟩
    exact hw
  have htime : ContinuousOn tm B := by
    apply IsInducing.subtypeVal.continuousOn_iff.mpr
    exact continuous_id.continuousOn.congr htm
  have hg : ContinuousWithinAt g s z := by
    apply ContinuousAt.comp_continuousWithinAt
      (f := fun w : Euclidean d × ℝ => (b (point w.1), tm w.2))
      (g := fun a => (c.toHomeomorph a).val)
      (continuous_subtype_val.comp c.toHomeomorph.continuous).continuousAt
    apply ContinuousOn.continuousWithinAt _ hz
    exact (hb.comp_continuousOn (hpoint.comp continuous_fst.continuousOn (fun _ h => h.1))).prodMk
      (htime.comp continuous_snd.continuousOn (fun _ h => h.2))
  have hgz : g z = (c.toHomeomorph (b x, u)).val := by
    have hx : point y = x := e'.left_inv (he'.symm ▸ hxV)
    have ht : tm u.val = u := Subtype.ext (htm _ hz.2)
    simp [g, z, hx, ht]
  let f : Euclidean d × ℝ → Euclidean (d + n + k + 1) :=
    fun w => collarLinear (F w.1, sgn * w.2 + τ)
  let P : (Euclidean d × ℝ) →L[ℝ] (Euclidean (d + n) × ℝ) :=
    (D.comp (ContinuousLinearMap.fst ℝ (Euclidean d) ℝ)).prod
      (sgn • ContinuousLinearMap.snd ℝ (Euclidean d) ℝ)
  have hf : HasFDerivAt f (collarLinear.comp P) z := by
    have ha : HasFDerivAt F D y :=
      ((hF.contDiffAt (hU.mem_nhds (hVU hxV))).differentiableAt (by simp)).hasFDerivAt
    exact collarLinear.hasFDerivAt.comp z
      ((ha.comp z (hasFDerivAt_fst (𝕜 := ℝ))).prodMk
        (((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_smul sgn).add_const τ))
  have hfe : EqOn f (j ∘ g) s := by
    intro w hw
    obtain ⟨w₀, hw₀, heq⟩ := hw.1
    have hp : point w.1 = e'.symm w₀ := by
      change e'.symm ⟨w.1, _⟩ = e'.symm w₀
      exact congrArg e'.symm (Subtype.ext heq.symm)
    have hpV : point w.1 ∈ V := by rw [hp, ← he']; exact e'.map_target hw₀
    have hcoord : (e (point w.1)).val = w.1 := by
      rw [hp]
      change (e' (e'.symm w₀)).val = _
      rw [e'.right_inv hw₀]
      exact heq
    have hh : (tm w.2).val = w.2 := htm _ hw.2
    have hFv : F w.1 = (point w.1).val :=
      (congrArg F hcoord).symm.trans (hEq hpV)
    change collarLinear (F w.1, sgn * w.2 + τ) =
      j (c.toHomeomorph (b (point w.1), tm w.2)).val
    rw [hprod _ _ (hh.symm ▸ hw.2.2), hh, hFv, collarLinear_apply]
  have hs : UniqueDiffWithinAt ℝ s z :=
    (hA.uniqueDiffOn _ hxA).prod (uniqueDiffOn_Ico 0 ε _ hz.2)
  have hle := derivative_range_of_local_lift S T hT hj hz hs g hg f _ hf hfe.eventuallyEq_nhdsWithin
  rw [hgz] at hle
  have hPi (w : Euclidean d × ℝ) :
      (collarLinear.comp P) w = Fin.snoc (Fin.append (D w.1) (0 : Euclidean k)) (sgn * w.2) := rfl
  have hinj : Function.Injective ((collarLinear (k := k)).comp P) := by
    intro w w' heq
    rw [hPi, hPi] at heq
    have ha : D w.1 = D w'.1 := by
      funext i
      simpa using congrFun heq (Fin.castAdd k i).castSucc
    have hb : sgn * w.2 = sgn * w'.2 := by
      simpa using congrFun heq (Fin.last (d + n + k))
    exact Prod.ext ((hD x hxV).1 ha) (mul_left_cancel₀ hsgn hb)
  have hr : LinearMap.range (collarLinear.comp P).toLinearMap =
      ambientTangent S j (c.toHomeomorph (b x, u)).val := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [ambientTangent_rank S T hT hj, LinearMap.finrank_range_of_inj hinj]
    simp [Euclidean, Module.finrank_prod]
  let horiz : Euclidean (d + n) := fun i => v (Fin.castAdd k i).castSucc
  let extra : Euclidean k := fun i => v (Fin.natAdd (d + n) i).castSucc
  let ht := v (Fin.last (d + n + k))
  have hv : v = Fin.snoc (Fin.append horiz extra) ht := by
    change v = Fin.snoc (Fin.append (fun i => (Fin.init v) (Fin.castAdd k i))
      (fun i => (Fin.init v) (Fin.natAdd (d + n) i))) ht
    rw [Fin.append_castAdd_natAdd, Fin.snoc_init_self]
  have hdot (w : Euclidean d × ℝ) :
      dotProduct v ((collarLinear.comp P) w) = dotProduct horiz (D w.1) + ht * (sgn * w.2) := by
    rw [hPi, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_add]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.append_left, Fin.append_right,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rfl
  change v ∈ dotOrthogonal _ ↔ _
  rw [← hr]
  constructor
  · intro hn
    have hheight : ht = 0 := by
      have hh := hn _ ⟨(0, 1), rfl⟩
      change dotProduct v ((collarLinear (k := k)).comp P (0, 1)) = 0 at hh
      rw [hdot] at hh
      simpa [hsgn] using hh
    have hh : horiz ∈ normalFiber E.manifold Subtype.val x := by
      change horiz ∈ dotOrthogonal (ambientTangent E.manifold Subtype.val x)
      rw [← (hD x hxV).2]
      rintro _ ⟨w, rfl⟩
      have h := hn _ ⟨(w, 0), rfl⟩
      change dotProduct v ((collarLinear (k := k)).comp P (w, 0)) = 0 at h
      rw [hdot] at h
      simpa using h
    exact ⟨horiz, extra, hh, hheight ▸ hv⟩
  · rintro ⟨w, b, hw, hv'⟩ _ ⟨z', rfl⟩
    have hh : horiz = w := by funext i; simp [horiz, hv']
    have hh' : ht = 0 := by simp [ht, hv']
    change dotProduct v ((collarLinear (k := k)).comp P z') = 0
    rw [hdot, hh, hh', zero_mul, add_zero]
    apply hw
    rw [← (hD x hxV).2]
    exact ⟨z'.1, rfl⟩

private def horizontalConcat (q k : ℕ) : (Euclidean q × Euclidean k) ≃ₜ Euclidean (q + k) where
  toFun p := Fin.append p.1 p.2
  invFun v := (fun i => v (Fin.castAdd k i), fun i => v (Fin.natAdd q i))
  left_inv := by intro p; simp
  right_inv := by intro v; exact Fin.append_castAdd_natAdd
  continuous_toFun := by
    apply continuous_pi
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro i; simpa [Function.comp_def] using ((continuous_apply i).comp continuous_fst :
        Continuous (fun p : Euclidean q × Euclidean k => p.1 i))
    · intro i; simpa [Function.comp_def] using ((continuous_apply i).comp continuous_snd :
        Continuous (fun p : Euclidean q × Euclidean k => p.2 i))
  continuous_invFun := (continuous_pi fun i => continuous_apply (Fin.castAdd k i)).prodMk
    (continuous_pi fun i => continuous_apply (Fin.natAdd q i))

open _root_.Specs.JointGeometry.GEO13_Tube (UniformTube normalDisk)

set_option maxHeartbeats 800000 in
private theorem local_addition_on_product {d n k : ℕ} {a : ModelKind} {W P : Type}
    [TopologicalSpace W] [TopologicalSpace P] {S : Manifold (d + 1) a W}
    (j : W → Euclidean (d + n + k + 1)) (E : Embedded d n)
    (b : P × E.carrier → W) (hb : IsOpenEmbedding b)
    (h : P → I) (hh : IsOpenEmbedding h)
    (hprod : ∀ p, j (b p) = Fin.snoc (Fin.append p.2.val (0 : Euclidean k)) (h p.1).val)
    (hnormal : ∀ p v, v ∈ normalFiber S j (b p) ↔
      ∃ w : Euclidean (d + n), ∃ c : Euclidean k,
        w ∈ normalFiber E.manifold Subtype.val p.2 ∧ v = Fin.snoc (Fin.append w c) 0)
    (p : P × E.carrier) :
    ∃ U : Set (NormalTotal S j), IsOpen U ∧
      (⟨(b p, 0), (normalFiber S j (b p)).zero_mem⟩ : NormalTotal S j) ∈ U ∧
      IsOpenEmbedding (U.domRestrict (fun z => slabCoordinates (j z.val.1 + z.val.2))) := by
  let V := {z : NormalTotal S j | z.val.1 ∈ range b}
  have hV : IsOpen V := hb.isOpen_range.preimage (continuous_fst.comp continuous_subtype_val)
  let B := hb.toHomeomorph
  let base : V → P × E.carrier := fun z => B.symm ⟨z.val.val.1, z.property⟩
  have hbase : Continuous base :=
    B.symm.continuous.comp
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
  have hbbase (z : V) : b (base z) = z.val.val.1 :=
    congrArg Subtype.val (B.apply_symm_apply _)
  let vec : V → Euclidean (d + n + k + 1) := fun z => z.val.val.2
  have hvec : Continuous vec :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  let w₁ : V → Euclidean (d + n) := fun z i => vec z (Fin.castAdd k i).castSucc
  let w₂ : V → Euclidean k := fun z i => vec z (Fin.natAdd (d + n) i).castSucc
  have hw₁ : Continuous w₁ := continuous_pi fun i =>
    (continuous_apply (Fin.castAdd k i).castSucc).comp hvec
  have hw₂ : Continuous w₂ := continuous_pi fun i =>
    (continuous_apply (Fin.natAdd (d + n) i).castSucc).comp hvec
  have hcoeff (z : V) :
      w₁ z ∈ normalFiber E.manifold Subtype.val (base z).2 ∧
      vec z = Fin.snoc (Fin.append (w₁ z) (w₂ z)) 0 := by
    have hz : vec z ∈ normalFiber S j (b (base z)) := hbbase z ▸ z.val.property
    obtain ⟨w, c, hw, he⟩ := (hnormal (base z) (vec z)).1 hz
    have h₁ : w₁ z = w := by funext i; simp [w₁, he]
    have h₂ : w₂ z = c := by funext i; simp only [w₂, he, Fin.snoc_castSucc, Fin.append_right]
    rw [h₁, h₂]
    exact ⟨hw, he⟩
  let nd (z : V) : NormalTotal E.manifold Subtype.val :=
    ⟨((base z).2, w₁ z), (hcoeff z).1⟩
  have hnd : Continuous nd := (hbase.snd.prodMk hw₁).subtype_mk _
  let chart : V ≃ₜ (P × (NormalTotal E.manifold Subtype.val × Euclidean k)) := {
    toFun := fun z => ((base z).1, nd z, w₂ z)
    invFun := fun y =>
      ⟨⟨(b (y.1, y.2.1.val.1), Fin.snoc (Fin.append y.2.1.val.2 y.2.2) 0),
        (hnormal (y.1, y.2.1.val.1) _).2 ⟨_, _, y.2.1.property, rfl⟩⟩,
        ⟨_, rfl⟩⟩
    left_inv := by
      intro z
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext (hbbase z) (hcoeff z).2.symm
    right_inv := by
      rintro ⟨t, u, w⟩
      let r : V := ⟨⟨(b (t, u.val.1), Fin.snoc (Fin.append u.val.2 w) 0),
        (hnormal (t, u.val.1) _).2 ⟨_, _, u.property, rfl⟩⟩, ⟨_, rfl⟩⟩
      change ((base r).1, nd r, w₂ r) = (t, u, w)
      have he : base r = (t, u.val.1) := B.symm_apply_apply _
      have hw₁' : w₁ r = u.val.2 := by
        funext i
        change @Fin.snoc (d + n + k) (fun _ => ℝ) (Fin.append u.val.2 w) 0 (Fin.castAdd k i).castSucc = _
        simp only [Fin.snoc_castSucc, Fin.append_left]
      have hw₂' : w₂ r = w := by
        funext i
        change @Fin.snoc (d + n + k) (fun _ => ℝ) (Fin.append u.val.2 w) 0 (Fin.natAdd (d + n) i).castSucc = _
        simp only [Fin.snoc_castSucc, Fin.append_right]
      have hu : nd r = u := Subtype.ext (Prod.ext (congrArg Prod.snd he) hw₁')
      have ht : (base r).1 = t := congrArg (fun y : P × E.carrier => y.1) he
      rw [ht, hu, hw₂']
    continuous_toFun := hbase.fst.prodMk (hnd.prodMk hw₂)
    continuous_invFun := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      refine (hb.continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))).prodMk ?_
      apply continuous_pi
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using (continuous_const : Continuous (fun _ : P ×
          (NormalTotal E.manifold Subtype.val × Euclidean k) => (0 : ℝ)))
      · simp only [Fin.snoc_castSucc]
        refine Fin.addCases ?_ ?_ i
        · intro i
          simp only [Fin.append_left]
          exact (continuous_apply i).comp (continuous_snd.comp
            (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
        · intro i
          simp only [Fin.append_right]
          exact (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  }
  obtain ⟨T⟩ := JointGeometry.Tube.uniformTube E.manifold E.compact E.ambient E.standard E.embedding
  let O : Set V := {z | nd z ∈ normalDisk E.manifold T.radius}
  have hO : IsOpen O := T.openDisk.preimage hnd
  let U : Set (NormalTotal S j) := Subtype.val '' O
  have hU : IsOpen U := hV.isOpenMap_subtype_val _ hO
  let z : NormalTotal S j := ⟨(b p, 0), (normalFiber S j (b p)).zero_mem⟩
  have hzV : z ∈ V := ⟨p, rfl⟩
  have hzO : (⟨z, hzV⟩ : V) ∈ O := by
    change dotProduct (w₁ ⟨z, hzV⟩) (w₁ ⟨z, hzV⟩) < T.radius ^ 2
    have hw : w₁ ⟨z, hzV⟩ = 0 := rfl
    rw [hw, zero_dotProduct]
    exact pow_pos T.positive _
  let inc : U → V := fun z => ⟨z.val, by obtain ⟨y, _, hy⟩ := z.property; exact hy ▸ y.property⟩
  have hinc : IsOpenEmbedding inc :=
    IsOpenEmbedding.of_comp inc hV.isOpenEmbedding_subtypeVal hU.isOpenEmbedding_subtypeVal
  let loc : U → P × (normalDisk E.manifold T.radius × Euclidean k) := fun z =>
    ((chart (inc z)).1, ⟨nd (inc z), by
      obtain ⟨y, hy, he⟩ := z.property
      have h : inc z = y := Subtype.ext he.symm
      exact h ▸ hy⟩, w₂ (inc z))
  have hloc : IsOpenEmbedding loc := by
    let incl : P × (normalDisk E.manifold T.radius × Euclidean k) →
        P × (NormalTotal E.manifold Subtype.val × Euclidean k) :=
      fun y => (y.1, y.2.1.val, y.2.2)
    have hi : IsOpenEmbedding incl :=
      IsOpenEmbedding.id.prodMap (T.openDisk.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
    exact IsOpenEmbedding.of_comp loc hi (chart.isOpenEmbedding.comp hinc)
  have htube : IsOpenEmbedding (fun y : normalDisk E.manifold T.radius => (T.addition y).val) :=
    T.openNeighborhood.isOpenEmbedding_subtypeVal.comp T.addition.isOpenEmbedding
  have hopen : IsOpenEmbedding (fun y : P × (normalDisk E.manifold T.radius × Euclidean k) =>
      (h y.1, horizontalConcat (d + n) k ((T.addition y.2.1).val, y.2.2))) :=
    (hh.prodMap ((horizontalConcat (d + n) k).isOpenEmbedding.comp
      (htube.prodMap IsOpenEmbedding.id)))
  refine ⟨U, hU, ⟨⟨z, hzV⟩, hzO, rfl⟩, ?_⟩
  convert hopen.comp hloc using 1
  funext y
  have hy := hprod (base (inc y))
  rw [hbbase] at hy
  have hv := (hcoeff (inc y)).2
  change slabCoordinates (j y.val.val.1 + y.val.val.2) = (_, _)
  change y.val.val.2 = _ at hv
  change j y.val.val.1 = _ at hy
  rw [hy, hv]
  have hsum : Fin.snoc (Fin.append (base (inc y)).2.val (0 : Euclidean k)) (h (base (inc y)).1).val +
      Fin.snoc (Fin.append (w₁ (inc y)) (w₂ (inc y))) 0 =
      @Fin.snoc (d + n + k) (fun _ => ℝ)
        (Fin.append ((base (inc y)).2.val + w₁ (inc y)) (w₂ (inc y))) (h (base (inc y)).1).val := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · simp only [Pi.add_apply, Fin.snoc_castSucc]
      exact Fin.addCases (fun i => by simp) (fun i => by simp) i
  rw [hsum]
  unfold slabCoordinates
  simp only [Fin.snoc_last, Fin.init_snoc, projIcc_val]
  apply congrArg (fun w => (h (base (inc y)).1, Fin.append w (w₂ (inc y))))
  exact (T.addition_eq (loc y).2.1).symm

private theorem openEmbedding_slabCoordinates_comp {P : Type} [TopologicalSpace P]
    {q : ℕ} {f : P → Euclidean (q + 1)} (hf : IsOpenEmbedding f)
    (hmem : ∀ p, f p (Fin.last q) ∈ Icc 0 1) :
    IsOpenEmbedding (slabCoordinates ∘ f) := by
  let inv : I × Euclidean q → Euclidean (q + 1) := fun u => Fin.snoc u.2 u.1.val
  have hi : Continuous inv := by
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa [inv, Function.comp_def] using (continuous_subtype_val.comp continuous_fst :
        Continuous (fun u : I × Euclidean q => u.1.val))
    · simpa [inv, Function.comp_def] using ((continuous_apply i).comp continuous_snd :
        Continuous (fun u : I × Euclidean q => u.2 i))
  have he (p : P) : inv (slabCoordinates (f p)) = f p := by
    dsimp only [inv, slabCoordinates]
    rw [projIcc_of_mem _ (hmem p), Fin.snoc_init_self]
  have hh (u : I × Euclidean q) : slabCoordinates (inv u) = u := by
    simp [slabCoordinates, inv, projIcc_val]
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_slabCoordinates.comp hf.continuous)
    (fun p p' h => hf.injective ((he p).symm.trans ((congrArg inv h).trans (he p')))) ?_
  intro V hV
  have eq : (slabCoordinates ∘ f) '' V = inv ⁻¹' (f '' V) := by
    ext u
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (he p).symm⟩
    · rintro ⟨p, hp, h⟩
      exact ⟨p, hp, (congrArg slabCoordinates h).trans (hh u)⟩
  rw [eq]
  exact (hf.isOpenMap _ hV).preimage hi

private theorem local_addition_interior_in_slab {a : ModelKind} {m q : ℕ}
    {W : Type} [TopologicalSpace W] (S : Manifold m a W)
    (T : Manifold (q + 1) .euclidean (Euclidean (q + 1)))
    (hT : euclideanChart (q + 1) ∈ T.smoothStructure.val)
    {j : W → Euclidean (q + 1)} (hj : IsSmoothEmbedding S T j)
    (p : W) (hp : p ∉ intrinsicBoundary S) (ht : j p (Fin.last q) ∈ Ioo (0 : ℝ) 1) :
    ∃ V : Set (NormalTotal S j), IsOpen V ∧
      (⟨(p, 0), (normalFiber S j p).zero_mem⟩ : NormalTotal S j) ∈ V ∧
      IsOpenEmbedding (V.domRestrict (fun z => slabCoordinates (j z.val.1 + z.val.2))) := by
  obtain ⟨U, hU, hpU, he⟩ := local_addition_interior S T hT hj p hp
  let F : NormalTotal S j → Euclidean (q + 1) := fun z => j z.val.1 + z.val.2
  have hjc : Continuous j := continuous_iff_continuousAt.mpr fun x => (hj.1 x).1
  have hF : Continuous F := ((hjc.comp continuous_fst).add continuous_snd).comp
    continuous_subtype_val
  let V := U ∩ {z | F z (Fin.last q) ∈ Ioo 0 1}
  have hV : IsOpen V := hU.inter (isOpen_Ioo.preimage ((continuous_apply _).comp hF))
  have hpV : (⟨(p, 0), (normalFiber S j p).zero_mem⟩ : NormalTotal S j) ∈ V := by
    refine ⟨hpU, ?_⟩
    change (j p + 0) (Fin.last q) ∈ Ioo 0 1
    rwa [add_zero]
  let inc : V → U := fun z => ⟨z.val, z.property.1⟩
  have hinc : IsOpenEmbedding inc :=
    IsOpenEmbedding.of_comp inc hU.isOpenEmbedding_subtypeVal hV.isOpenEmbedding_subtypeVal
  exact ⟨V, hV, hpV, openEmbedding_slabCoordinates_comp (he.comp hinc)
    (fun z => Ioo_subset_Icc_self z.property.2)⟩

private abbrev ShortTime (δ : ℝ) := {u : CollarTime // u.val < δ}

private def shortHeight (δ : ℝ) (hδ : δ < 1) (u : ShortTime δ) : I :=
  ⟨u.val.val, u.val.property.1, (u.property.trans hδ).le⟩

private theorem shortHeight_openEmbedding {δ : ℝ} (hδ : δ < 1) :
    IsOpenEmbedding (shortHeight δ hδ) := by
  let U : Set I := {u | u.val < δ}
  have hU : IsOpen U := isOpen_lt continuous_subtype_val continuous_const
  let h : ShortTime δ ≃ₜ U := {
    toFun := fun u => ⟨shortHeight δ hδ u, u.property⟩
    invFun := fun u => ⟨⟨u.val.val, u.val.property.1, u.property.trans hδ⟩, u.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _
  }
  exact hU.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

private def shortCollar {a : ModelKind} {m : ℕ} {W X : Type}
    [TopologicalSpace W] {S : Manifold m a W} (c : SmoothCollar S)
    (b : X → boundary S) (δ : ℝ) (p : ShortTime δ × X) : W :=
  (c.toHomeomorph (b p.2, p.1.val)).val

private theorem shortCollar_openEmbedding {a : ModelKind} {m : ℕ} {W X : Type}
    [TopologicalSpace W] [TopologicalSpace X] {S : Manifold m a W} (c : SmoothCollar S)
    (b : X → boundary S) (hb : IsOpenEmbedding b) (δ : ℝ) :
    IsOpenEmbedding (shortCollar c b δ) :=
  (c.isOpen_neighborhood.isOpenEmbedding_subtypeVal.comp c.toHomeomorph.isOpenEmbedding).comp
    ((hb.prodMap ((isOpen_lt continuous_subtype_val continuous_const :
      IsOpen {u : CollarTime | u.val < δ}).isOpenEmbedding_subtypeVal)).comp
      (Homeomorph.prodComm _ _).isOpenEmbedding)

set_option maxHeartbeats 1000000 in
/-- The normal-addition tube of a neatly embedded compact bordism. -/
theorem neat_normal_disk : neat_normal_diskType := by
  intro d n k E F W _ _ a S J
  obtain ⟨G, hG⟩ := gauss_of_embedding S J.ambient J.standard J.smoothEmbedding
    (by omega : n + k + (d + 1) = d + n + k + 1)
  let δ := J.width / 2
  have hδ : 0 < δ := half_pos J.width_pos
  have hδw : δ < J.width := half_lt_self J.width_pos
  have hδ1 : δ < 1 := hδw.trans J.width_lt
  let b₀ : E.carrier → boundary S := J.ends ∘ Sum.inl
  let b₁ : F.carrier → boundary S := J.ends ∘ Sum.inr
  have hb₀ : IsOpenEmbedding b₀ := J.ends.isOpenEmbedding.comp IsOpenEmbedding.inl
  have hb₁ : IsOpenEmbedding b₁ := J.ends.isOpenEmbedding.comp IsOpenEmbedding.inr
  have hn₀ (x : E.carrier) (u : CollarTime) (hu : u.val < δ) (v : Euclidean (d+n+k+1)) :
      v ∈ normalFiber S J.embedding (J.collar.toHomeomorph (b₀ x, u)).val ↔
        ∃ w : Euclidean (d + n), ∃ h : Euclidean k,
          w ∈ normalFiber E.manifold Subtype.val x ∧ v = Fin.snoc (Fin.append w h) 0 :=
    normal_on_collar J.standard J.smoothEmbedding E J.collar b₀ hb₀.continuous
      (sgn := 1) (τ := 0) J.width_lt one_ne_zero
      (by intro x u hu; simpa [b₀] using J.left_product x u hu) x u (hu.trans hδw) v
  have hn₁ (x : F.carrier) (u : CollarTime) (hu : u.val < δ) (v : Euclidean (d+n+k+1)) :
      v ∈ normalFiber S J.embedding (J.collar.toHomeomorph (b₁ x, u)).val ↔
        ∃ w : Euclidean (d + n), ∃ h : Euclidean k,
          w ∈ normalFiber F.manifold Subtype.val x ∧ v = Fin.snoc (Fin.append w h) 0 :=
    normal_on_collar J.standard J.smoothEmbedding F J.collar b₁ hb₁.continuous
      (sgn := -1) (τ := 1) J.width_lt (by norm_num)
      (by intro x u hu; simpa [b₁, sub_eq_add_neg, add_comm] using J.right_product x u hu)
      x u (hu.trans hδw) v
  refine ⟨G, hG, δ, hδ, hδw, hn₀, hn₁, ?_⟩
  let A₀ := shortCollar J.collar b₀ δ
  let A₁ := shortCollar J.collar b₁ δ
  have hA₀ := shortCollar_openEmbedding J.collar b₀ hb₀ δ
  have hA₁ := shortCollar_openEmbedding J.collar b₁ hb₁ δ
  let A := range A₀ ∪ range A₁
  have hA : IsOpen A := hA₀.isOpen_range.union hA₁.isOpen_range
  let z₀ : ShortTime δ := ⟨SmoothManifolds.CollarData.timeZero, hδ⟩
  have he₀ (x : E.carrier) : A₀ (z₀, x) = (b₀ x).val := J.collar.zero_section _
  have he₁ (x : F.carrier) : A₁ (z₀, x) = (b₁ x).val := J.collar.zero_section _
  have hnear (p : W) :
      J.embedding p (Fin.last (d + n + k)) = 0 ∨
        J.embedding p (Fin.last (d + n + k)) = 1 → p ∈ A := by
    rintro (h | h)
    · obtain ⟨x, rfl⟩ := (J.height_zero p).mp h
      exact Or.inl ⟨(z₀, x), he₀ x⟩
    · obtain ⟨x, rfl⟩ := (J.height_one p).mp h
      exact Or.inr ⟨(z₀, x), he₁ x⟩
  have hflat (p : W) (hp : p ∈ A) (v : Euclidean (d+n+k+1))
      (hv : v ∈ normalFiber S J.embedding p) : v (Fin.last (d+n+k)) = 0 := by
    rcases hp with ⟨⟨u, x⟩, rfl⟩ | ⟨⟨u, x⟩, rfl⟩
    · obtain ⟨w, b, _, rfl⟩ := (hn₀ x u.val u.property v).1 hv
      simp
    · obtain ⟨w, b, _, rfl⟩ := (hn₁ x u.val u.property v).1 hv
      simp
  intro R hR
  have hj : IsEmbedding J.embedding := by
    obtain ⟨h, hh⟩ := J.smoothEmbedding.2.2.2
    have hEq : (Subtype.val : range J.embedding → _) ∘ h = J.embedding := funext hh
    rw [← hEq]
    exact IsEmbedding.subtypeVal.comp h.isEmbedding
  apply uniform_slab_addition (normalFiber S J.embedding) J.embedding hj
    J.height_mem A hA hnear hflat _ R hR
  intro p
  by_cases p₀ : J.embedding p (Fin.last (d+n+k)) = 0
  · obtain ⟨x, rfl⟩ := (J.height_zero p).mp p₀
    rw [← (show A₀ (z₀, x) = (J.ends (.inl x)).val from he₀ x)]
    exact local_addition_on_product J.embedding E A₀ hA₀
      (shortHeight δ hδ1) (shortHeight_openEmbedding hδ1)
      (fun (u, x) => J.left_product x u.val (u.property.trans hδw))
      (fun (u, x) v => hn₀ x u.val u.property v) (z₀, x)
  by_cases p₁ : J.embedding p (Fin.last (d+n+k)) = 1
  · obtain ⟨x, rfl⟩ := (J.height_one p).mp p₁
    rw [← (show A₁ (z₀, x) = (J.ends (.inr x)).val from he₁ x)]
    exact local_addition_on_product J.embedding F A₁ hA₁
      (unitInterval.symm ∘ shortHeight δ hδ1)
      (unitInterval.symmHomeomorph.isOpenEmbedding.comp (shortHeight_openEmbedding hδ1))
      (fun (u, x) => J.right_product x u.val (u.property.trans hδw))
      (fun (u, x) v => hn₁ x u.val u.property v) (z₀, x)
  have hp : p ∉ boundary S := by
    intro hp
    obtain ⟨x | x, hx⟩ := J.ends.surjective ⟨p, hp⟩
    · exact p₀ ((J.height_zero p).mpr ⟨x, congrArg Subtype.val hx⟩)
    · exact p₁ ((J.height_one p).mpr ⟨x, congrArg Subtype.val hx⟩)
  exact local_addition_interior_in_slab S J.ambient J.standard J.smoothEmbedding p hp
    ⟨lt_of_le_of_ne (J.height_mem p).1 (Ne.symm p₀),
      lt_of_le_of_ne (J.height_mem p).2 p₁⟩

end

end JointGeometry.PTCollapse.SlabTube
