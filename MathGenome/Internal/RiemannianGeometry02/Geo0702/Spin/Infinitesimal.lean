import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Infinitesimal
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.UnitaryAction
import Batteries.Tactic.OpenPrivate

/-! The differential of the spin representation in the standard orthonormal
frame. The identity chart recovers a spin velocity from its matrix velocity
via the inverse Cayley map. The lifted rotations determine the differential
on a basis. Differentiating the group identities then gives the adjoint,
Lie bracket, and Clifford multiplication identities. -/

noncomputable section

namespace Geo0702.Spin.Infinitesimal

open SpinCoverSpec SpinModuleSpec UnitaryActionSpec InfinitesimalSpec
open Specs.Geo0702.Core.OrthogonalGroup
open SmoothManifolds.ModelData Matrix Set Filter
open scoped ContDiff Matrix.Norms.Elementwise Topology InnerProductSpace

open private smooth_uncayley det_two_ne_zero orthogonal_velocity
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.OrthogonalGroup

def bivector : BType := InfinitesimalSpec.bivector

private theorem bivector_apply {n m : ℕ} (K : Fin n → Fin n → ℝ) :
    bivector n m K = (1 / 4 : ℝ) • ∑ a, ∑ b,
      K b a • (cOp n m (axis n a) * cOp n m (axis n b)) := by
  unfold bivector InfinitesimalSpec.bivector
  change ((1 / 4 : ℝ) • (∑ a : Fin n, ∑ b : Fin n,
    (LinearMap.proj a ∘ₗ (LinearMap.proj b : (Fin n → Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)).smulRight
      (cOp n m (axis n a) * cOp n m (axis n b))) : (Fin n → Fin n → ℝ) →ₗ[ℝ] Operator m) K = _
  rw [LinearMap.smul_apply]
  congr 1
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [LinearMap.sum_apply]
  rfl

section Chart

variable {n m : ℕ} {hn : 2 ≤ n} {e : FrameEquiv n} {A : FrameAtlas n}
    (S : CoverAtlas hn e A)

private abbrev modelPoint (x : Coord n) : ModelSpace (dim n) .euclidean := ⟨x, mem_univ x⟩

private abbrev matrixChart (x : Coord n) : Mat n :=
  (frameCover hn e (inIdentityChart S x)).val

private theorem chart_base : inIdentityChart S (identityCoords S) = 1 :=
  (S.chart 1).left_inv (S.center 1)

private theorem target_near : ∀ᶠ x in 𝓝 (identityCoords S), modelPoint x ∈ (S.chart 1).target :=
  (continuous_id.subtype_mk (fun x : Coord n => mem_univ x)).continuousAt.eventually
    ((S.chart 1).open_target.eventually_mem ((S.chart 1).map_source (S.center 1)))

private theorem chart_continuous : ContinuousAt (inIdentityChart S) (identityCoords S) :=
  ((S.chart 1).continuousAt_symm ((S.chart 1).map_source (S.center 1))).comp_of_eq
    (continuous_id.subtype_mk (fun x : Coord n => mem_univ x)).continuousAt rfl

private theorem matrixChart_smooth :
    ContDiffAt ℝ ∞ (matrixChart S) (identityCoords S) := by
  have ht : (A.chart 1 1) ∈ (A.chart 1).target := (A.chart 1).map_source (A.center 1)
  have hc : S.chart 1 1 = A.chart 1 1 := by
    simpa only [map_one] using S.cover_coord 1 1 (S.center 1)
  have h := A.inclusion_smooth 1 _ ht
  rw [← hc] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [target_near S] with x hx
  have hs := (S.chart 1).map_target hx
  have hf := S.cover_source 1 (inIdentityChart S x) hs
  have hq := S.cover_coord 1 (inIdentityChart S x) hs
  simp only [map_one] at hf hq
  change (S.chart 1) ((S.chart 1).symm (modelPoint x)) = _ at hq
  rw [(S.chart 1).right_inv hx] at hq
  change (frameCover hn e (inIdentityChart S x)).val =
    ((A.chart 1).symm (modelPoint x)).val
  rw [hq, (A.chart 1).left_inv hf]

private theorem matrixChart_derivative :
    HasFDerivAt (matrixChart S) (coverDerivative S) (identityCoords S) :=
  ((matrixChart_smooth S).differentiableAt (by norm_num)).hasFDerivAt

private theorem actionChart_derivative (ρ : Representation n m) (h : SmoothInCoverCharts S ρ) :
    HasFDerivAt (fun x => (ρ (inIdentityChart S x) : Operator m))
      (actionDerivative S ρ) (identityCoords S) :=
  ((h 1 _ ((S.chart 1).map_source (S.center 1))).differentiableAt (by norm_num)).hasFDerivAt

private theorem coordinateExtension :
    ∃ F : Mat n → Coord n, DifferentiableAt ℝ F 1 ∧
      ∀ u ∈ (S.chart 1).source, F (frameCover hn e u).val = (S.chart 1 u).val := by
  obtain ⟨P, hP⟩ := A.skewCoordinates.symm.toLinearMap.exists_extend
  let F := fun Q : Mat n => P (uncayley Q)
  have hd : ContDiffAt ℝ ∞ (uncayley : Mat n → Mat n) 1 :=
    smooth_uncayley contDiffAt_id (by simpa only [id_eq, one_add_one_eq_two] using det_two_ne_zero n)
  refine ⟨F, ((P.toContinuousLinearMap.contDiff.contDiffAt.comp 1 hd).differentiableAt
    (by norm_num)), ?_⟩
  intro u hu
  have hs := S.cover_source 1 u hu
  have hc := S.cover_coord 1 u hu
  simp only [map_one] at hs hc
  have h := A.coord 1 (frameCover hn e u) hs
  change ((A.skewCoordinates ((A.chart 1 (frameCover hn e u)).val) : Skew n) : Mat n) = _ at h
  simp only [Submonoid.coe_one, Matrix.transpose_one, Matrix.one_mul] at h
  rw [← hc] at h
  unfold F
  rw [← h]
  exact (LinearMap.congr_fun hP _).trans (A.skewCoordinates.symm_apply_apply _)

private def chartLine (x : Coord n) (t : ℝ) : Coord n := identityCoords S + t • x

private theorem chartLine_zero (x : Coord n) : chartLine S x 0 = identityCoords S := by
  simp [chartLine]

private theorem chartLine_derivative (x : Coord n) : HasDerivAt (chartLine S x) x 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add (identityCoords S)
  rw [one_smul] at h
  exact h

private theorem cover_velocity (x : Coord n) :
    HasDerivAt (fun t => matrixChart S (chartLine S x t)) (coverDerivative S x) 0 :=
  (matrixChart_derivative S).comp_hasDerivAt_of_eq 0 (chartLine_derivative S x) (chartLine_zero S x).symm

private theorem cover_velocity_skew (x : Coord n) :
    (coverDerivative S x)ᵀ = -coverDerivative S x := by
  apply orthogonal_velocity (c := fun t => matrixChart S (chartLine S x t))
  · simp [matrixChart, chartLine_zero, chart_base]
  · exact cover_velocity S x
  · exact Filter.Eventually.of_forall fun t =>
      (Matrix.mem_specialOrthogonalGroup_iff.mp
        (frameCover hn e (inIdentityChart S (chartLine S x t))).property).1

private theorem cover_injective : Function.Injective (coverDerivative S) := by
  obtain ⟨F, hF, hFcoord⟩ := coordinateExtension S
  have h0 : matrixChart S (identityCoords S) = 1 := by simp [matrixChart, chart_base]
  have hF' : HasFDerivAt F (fderiv ℝ F 1) (matrixChart S (identityCoords S)) :=
    h0.symm ▸ hF.hasFDerivAt
  have hd := hF'.comp (identityCoords S) (matrixChart_derivative S)
  have he : (fun x => F (matrixChart S x)) =ᶠ[𝓝 (identityCoords S)] id := by
    filter_upwards [target_near S] with x hx
    change F (frameCover hn e (inIdentityChart S x)).val = x
    exact (hFcoord _ ((S.chart 1).map_target hx)).trans
      (congrArg Subtype.val ((S.chart 1).right_inv hx))
  have hh := (hd.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id (identityCoords S))
  intro x y hxy
  have ef (z : Coord n) : fderiv ℝ F 1 (coverDerivative S z) = z :=
    ContinuousLinearMap.ext_iff.mp hh z
  exact (ef x).symm.trans ((congrArg (fderiv ℝ F 1) hxy).trans (ef y))

/-- Differentiate a continuous curve by recovering its spin coordinates from
the ambient matrix coordinates of its image. -/
private theorem curve_coordinates {γ : ℝ → SpinGroup n} {K : Mat n}
    (h0 : γ 0 = 1) (hc : ContinuousAt γ 0)
    (hK : HasDerivAt (fun t => (frameCover hn e (γ t)).val) K 0) :
    ∃ x : Coord n, coverDerivative S x = K ∧
      ∀ {m : ℕ} (ρ : Representation n m), SmoothInCoverCharts S ρ →
        HasDerivAt (fun t => (ρ (γ t) : Operator m)) (actionDerivative S ρ x) 0 := by
  obtain ⟨F, hF, hFcoord⟩ := coordinateExtension S
  let g := fun t => F (frameCover hn e (γ t)).val
  have hmat : (frameCover hn e (γ 0)).val = 1 := by simp [h0]
  have hg0 : g 0 = identityCoords S := by
    exact (hFcoord (γ 0) (h0 ▸ S.center 1)).trans (by rw [h0]; rfl)
  have hg := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hK hmat.symm
  change HasDerivAt g (fderiv ℝ F 1 K) 0 at hg
  have he : (fun t => inIdentityChart S (g t)) =ᶠ[𝓝 (0 : ℝ)] γ := by
    have hs : γ 0 ∈ (S.chart 1).source := h0 ▸ S.center 1
    filter_upwards [hc.eventually ((S.chart 1).open_source.eventually_mem hs)] with t ht
    simpa only [inIdentityChart, g, hFcoord (γ t) ht] using (S.chart 1).left_inv ht
  refine ⟨fderiv ℝ F 1 K, ?_, ?_⟩
  · have hd := (matrixChart_derivative S).comp_hasDerivAt_of_eq 0 hg hg0.symm
    exact (hd.congr_of_eventuallyEq (he.mono fun _ ht => congrArg (fun s => (frameCover hn e s).val) ht.symm)).unique hK
  · intro m ρ hρ
    have hd := (actionChart_derivative S ρ hρ).comp_hasDerivAt_of_eq 0 hg hg0.symm
    exact hd.congr_of_eventuallyEq (he.mono fun _ ht => congrArg (fun s => (ρ s : Operator m)) ht.symm)

end Chart

theorem planeDerivative : PlaneDerivative := by
  intro n m ρ ⟨π, hπ, hρ⟩ p lift hlift
  let E := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Spinors m)
  let L : CliffordSpec.Cl n →ₗ[ℝ] Operator m :=
    (E.toLinearEquiv.toLinearMap.restrictScalars ℝ).comp π.toLinearMap
  have hval (t : ℝ) : (ρ (lift t) : Operator m) =
      Real.cos (t / 2) • 1 + Real.sin (t / 2) •
        (cOp n m (axis n p.val.1) * cOp n m (axis n p.val.2)) := by
    calc
      (ρ (lift t) : Operator m) = L (CliffordSpec.spinVal (lift t)) :=
        congrArg E (hρ (lift t))
      _ = _ := by
        rw [hlift, map_add, map_smul, map_smul]
        change Real.cos (t / 2) • E (π 1) + Real.sin (t / 2) • E (π (_ * _)) = _
        rw [map_one, map_one, map_mul, map_mul, hπ, hπ]
        rfl
  have ht := (hasDerivAt_id (0 : ℝ)).div_const 2
  have hcos := (Real.hasDerivAt_cos ((0 : ℝ) / 2)).comp 0 ht
  have hsin := (Real.hasDerivAt_sin ((0 : ℝ) / 2)).comp 0 ht
  simp only [id_eq, zero_div, Real.cos_zero, Real.sin_zero, neg_zero, zero_mul, one_mul] at hcos hsin
  rw [show (fun t => (ρ (lift t) : Operator m)) = _ from funext hval]
  let T := cOp n m (axis n p.val.1) * cOp n m (axis n p.val.2)
  have hh := (hcos.smul_const (1 : Operator m)).add (hsin.smul_const T)
  refine hh.congr_deriv ?_
  change (0 : ℝ) • (1 : Operator m) + (1 / 2 : ℝ) • T = (1 / 2 : ℝ) • T
  exact (congrArg (· + (1 / 2 : ℝ) • T) (zero_smul ℝ (1 : Operator m))).trans (zero_add _)

private theorem on_plane {n : ℕ} {hn : 2 ≤ n} {e : FrameEquiv n} {A : FrameAtlas n}
    (S : CoverAtlas hn e A) (he : IsFrameEquiv e) (p : Plane n) :
    ∃ x : Coord n, coverDerivative S x = planeGenerator p ∧
      ∀ {m : ℕ} (ρ : Representation n m), ExtendsClifford ρ → SmoothInCoverCharts S ρ →
        actionDerivative S ρ x = (1 / 2 : ℝ) •
          (cOp n m (axis n p.val.1) * cOp n m (axis n p.val.2)) := by
  obtain ⟨lift, hc, h0, hval, hmat⟩ := Geo0702.Spin.planeLifts n hn p
  have hd : HasDerivAt (fun t => (frameCover hn e (lift t)).val) (planeGenerator p) 0 := by
    have eq (t : ℝ) : (frameCover hn e (lift t)).val = rotate p t :=
      (he _).trans (hmat t)
    rw [funext eq]
    exact (Geo0702.OrthogonalGroup.planeRotation n p).2.2
  obtain ⟨x, hx, h⟩ := curve_coordinates S h0 hc.continuousAt hd
  refine ⟨x, hx, ?_⟩
  intro m ρ hρ hs
  exact (h ρ hs).unique (planeDerivative ρ hρ p lift hval)

private def coverSkew {n : ℕ} {hn : 2 ≤ n} {e : FrameEquiv n} {A : FrameAtlas n}
    (S : CoverAtlas hn e A) : Coord n →ₗ[ℝ] Skew n :=
  (coverDerivative S).toLinearMap.codRestrict _
    (fun x => (LieAlgebra.Orthogonal.mem_so _ ℝ _).mpr (cover_velocity_skew S x))

private theorem cover_surjective {n : ℕ} {hn : 2 ≤ n} {e : FrameEquiv n} {A : FrameAtlas n}
    (S : CoverAtlas hn e A) : Function.Surjective (coverSkew S) := by
  have hi : Function.Injective (coverSkew S) :=
    fun x y h => cover_injective S (congrArg Subtype.val h)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (LinearEquiv.finrank_eq A.skewCoordinates)).mp hi

theorem coverTangent : CoverTangent := by
  intro n hn e A S
  refine ⟨cover_injective S, Set.ext fun K => ⟨?_, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    exact cover_velocity_skew S x
  · intro h
    obtain ⟨x, hx⟩ := cover_surjective S ⟨K, (LieAlgebra.Orthogonal.mem_so _ ℝ _).mpr h⟩
    exact ⟨x, congrArg Subtype.val hx⟩

private theorem bivector_single {n m : ℕ} (i j : Fin n) :
    bivector n m (Matrix.single i j 1) =
      (1 / 4 : ℝ) • (cOp n m (axis n j) * cOp n m (axis n i)) := by
  classical
  refine (bivector_apply (n := n) (m := m) (Matrix.single i j 1)).trans ?_
  congr 1
  have hz (T : Operator m) : (0 : ℝ) • T = 0 := zero_smul ℝ T
  simp [Matrix.single_apply, ite_and, ite_smul, hz]

open private axis_inner from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCover

private theorem bivector_plane {n m : ℕ} {ρ : Representation n m} (hρ : ExtendsClifford ρ)
    (p : Plane n) :
    bivector n m (planeGenerator p) = (1 / 2 : ℝ) •
      (cOp n m (axis n p.val.1) * cOp n m (axis n p.val.2)) := by
  obtain ⟨π, hπ, _⟩ := hρ
  let E := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Spinors m)
  let u := axis n p.val.1
  let v := axis n p.val.2
  have h := Geo0702.Spin.ι_anticommutator n u v
  have hi : ⟪u, v⟫_ℝ = 0 := by simp [u, v, axis_inner, ne_of_gt p.property]
  rw [hi, mul_zero, map_zero] at h
  have ha := congrArg (fun z => E (π z)) h
  simp only [map_add, map_mul, hπ, map_zero] at ha
  change cOp n m u * cOp n m v + cOp n m v * cOp n m u = 0 at ha
  rw [planeGenerator, map_sub, bivector_single, bivector_single]
  change (1 / 4 : ℝ) • (cOp n m u * cOp n m v) -
    (1 / 4 : ℝ) • (cOp n m v * cOp n m u) = _
  rw [show cOp n m v * cOp n m u = -(cOp n m u * cOp n m v) by
    exact eq_neg_of_add_eq_zero_right ha]
  have hq (T : Operator m) : (1 / 4 : ℝ) • T - (1 / 4 : ℝ) • (-T) =
      (1 / 2 : ℝ) • T := by
    rw [smul_neg, sub_neg_eq_add]
    exact (add_smul (1 / 4 : ℝ) (1 / 4 : ℝ) T).symm.trans
      (congrArg (fun r : ℝ => r • T) (by norm_num))
  exact hq _

theorem differential : Differential := by
  intro n m hn e A S ρ he hρ hs
  let E := LinearEquiv.ofBijective (coverSkew S)
    ⟨fun x y h => cover_injective S (congrArg Subtype.val h), cover_surjective S⟩
  obtain ⟨b, hb⟩ := Geo0702.OrthogonalGroup.planeBasis n
  let dS := b.map E.symm
  have h : (actionDerivative S ρ).toLinearMap =
      (bivector n m).comp (coverDerivative S).toLinearMap := by
    apply dS.ext
    intro p
    obtain ⟨x, hx, hdx⟩ := on_plane S he p
    have hx' : coverDerivative S (dS p) = planeGenerator p := by
      change ((E (E.symm (b p)) : Skew n) : Mat n) = _
      rw [E.apply_symm_apply, hb]
    have hp := cover_injective S (hx'.trans hx.symm)
    change actionDerivative S ρ (dS p) = bivector n m (coverDerivative S (dS p))
    rw [hp, hx, bivector_plane hρ]
    exact hdx ρ hρ hs
  exact LinearMap.congr_fun h

section Velocities

variable {n m : ℕ} {hn : 2 ≤ n} {e : FrameEquiv n} {A : FrameAtlas n}
    (S : CoverAtlas hn e A) (ρ : Representation n m)
    (he : IsFrameEquiv e) (hρ : ExtendsClifford ρ) (hs : SmoothInCoverCharts S ρ)

private abbrev qMat (s : SpinGroup n) : Mat n := (frameCover hn e s).val
private abbrev rep (s : SpinGroup n) : Operator m := ρ s

include S he hρ hs in
private theorem derivative_from_matrix {γ : ℝ → SpinGroup n} {K : Mat n}
    (h0 : γ 0 = 1) (hc : ContinuousAt γ 0)
    (hd : HasDerivAt (fun t => qMat (e := e) (hn := hn) (γ t)) K 0) :
    HasDerivAt (fun t => rep ρ (γ t)) (bivector n m K) 0 := by
  obtain ⟨x, hx, h⟩ := curve_coordinates S h0 hc hd
  have H := h ρ hs
  rw [differential S ρ he hρ hs x, hx] at H
  exact H

include S in
private theorem realize_velocity (K : Mat n) (hK : Kᵀ = -K) :
    ∃ γ : ℝ → SpinGroup n, γ 0 = 1 ∧ ContinuousAt γ 0 ∧
      HasDerivAt (fun t => qMat (e := e) (hn := hn) (γ t)) K 0 := by
  have hr : K ∈ Set.range (coverDerivative S) := (coverTangent S).2.symm ▸ hK
  obtain ⟨x, rfl⟩ := hr
  refine ⟨fun t => inIdentityChart S (chartLine S x t), ?_, ?_, cover_velocity S x⟩
  · exact (congrArg (inIdentityChart S) (chartLine_zero S x)).trans (chart_base S)
  · exact (chart_continuous S).comp_of_eq (chartLine_derivative S x).continuousAt (chartLine_zero S x)

private theorem transpose_cover (s : SpinGroup n) :
    (qMat (e := e) (hn := hn) s)ᵀ = qMat (e := e) (hn := hn) s⁻¹ := by
  let g := frameCover hn e s
  have ho := (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).1
  have h := (Matrix.mem_orthogonalGroup_iff' _ _).mp ho
  calc
    g.valᵀ = (g.valᵀ * g.val) * (g⁻¹).val := by
      rw [mul_assoc]
      change g.valᵀ = g.valᵀ * (g * g⁻¹).val
      simp
    _ = (g⁻¹).val := by rw [h, one_mul]
    _ = _ := congrArg Subtype.val ((frameCover hn e).map_inv s).symm

private theorem inverse_matrix_velocity {γ : ℝ → SpinGroup n} {K : Mat n}
    (hK : Kᵀ = -K) (hd : HasDerivAt (fun t => qMat (e := e) (hn := hn) (γ t)) K 0) :
    HasDerivAt (fun t => qMat (e := e) (hn := hn) (γ t)⁻¹) (-K) 0 := by
  let L := (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have h := L.hasFDerivAt.comp_hasDerivAt _ hd
  change HasDerivAt (fun t => (qMat (e := e) (hn := hn) (γ t))ᵀ) Kᵀ 0 at h
  simpa only [transpose_cover, hK] using h

private theorem matrix_mul_deriv {f g : ℝ → Mat n} {a b : Mat n}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) :
    HasDerivAt (fun t => f t * g t) (f 0 * b + a * g 0) 0 :=
  (LinearMap.mul ℝ (Mat n)).toContinuousBilinearMap.hasDerivAt_of_bilinear (fun _ => hf) (fun _ => hg)

private theorem op_mul_deriv {f g : ℝ → Operator m} {a b : Operator m}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) :
    HasDerivAt (fun t => f t * g t) (f 0 * b + a * g 0) 0 := by
  have hh := hf.mul hg
  exact hh.congr_deriv (add_comm _ _)

theorem equivariance : Equivariance := by
  intro n m hn e A S ρ he hρ hs s K hK
  obtain ⟨γ, γ0, γc, γd⟩ := realize_velocity S K hK
  let δ := fun t => s * γ t * s⁻¹
  have δ0 : δ 0 = 1 := by simp [δ, γ0]
  have δc : ContinuousAt δ 0 :=
    S.mul_continuous.continuousAt.comp
      ((S.mul_continuous.continuousAt.comp (continuousAt_const.prodMk γc)).prodMk continuousAt_const)
  have δd : HasDerivAt (fun t => qMat (e := e) (hn := hn) (δ t))
      (qMat (e := e) (hn := hn) s * K * qMat (e := e) (hn := hn) s⁻¹) 0 := by
    have h := matrix_mul_deriv (matrix_mul_deriv (hasDerivAt_const (0 : ℝ)
      (qMat (e := e) (hn := hn) s)) γd) (hasDerivAt_const 0 (qMat (e := e) (hn := hn) s⁻¹))
    simpa only [δ, qMat, map_mul, Submonoid.coe_mul, mul_zero, zero_mul, add_zero, zero_add] using h
  have dδ := derivative_from_matrix S ρ he hρ hs δ0 δc δd
  have dγ := derivative_from_matrix S ρ he hρ hs γ0 γc γd
  have dconj := op_mul_deriv (op_mul_deriv (hasDerivAt_const (0 : ℝ) (rep ρ s)) dγ)
    (hasDerivAt_const 0 (rep ρ s⁻¹))
  apply dδ.unique
  have hd : HasDerivAt (fun t => rep ρ (δ t))
      (rep ρ s * bivector n m K * rep ρ s⁻¹) 0 := by
    simpa only [δ, rep, map_mul, Submonoid.coe_mul, mul_zero, zero_mul, add_zero, zero_add] using dconj
  exact hd

include S he hρ hs in
private theorem inverse_action_velocity {γ : ℝ → SpinGroup n} {K : Mat n}
    (γ0 : γ 0 = 1) (γc : ContinuousAt γ 0) (hK : Kᵀ = -K)
    (γd : HasDerivAt (fun t => qMat (e := e) (hn := hn) (γ t)) K 0) :
    HasDerivAt (fun t => rep ρ (γ t)⁻¹) (-bivector n m K) 0 := by
  have h := derivative_from_matrix S ρ he hρ hs
    (γ := fun t => (γ t)⁻¹) (by simp [γ0]) (S.inv_continuous.continuousAt.comp γc)
    (inverse_matrix_velocity hK γd)
  rw [map_neg] at h
  exact h

private theorem op_conjugation_velocity {f g : ℝ → Operator m} {a : Operator m}
    (h0 : f 0 = 1) (h1 : g 0 = 1) (hf : HasDerivAt f a 0) (hg : HasDerivAt g (-a) 0)
    (L : Operator m) : HasDerivAt (fun t => f t * L * g t) (a * L - L * a) 0 := by
  have hh := op_mul_deriv (op_mul_deriv hf (hasDerivAt_const 0 L)) hg
  have h : HasDerivAt (fun t => f t * L * g t) _ 0 := hh
  rw [h0, h1, mul_zero, zero_add, one_mul, mul_one] at h
  refine h.congr_deriv ?_
  calc
    L * -a + a * L = -(L * a) + a * L :=
      congrArg (· + a * L) (mul_neg L a)
    _ = a * L - L * a := (add_comm _ _).trans (sub_eq_add_neg _ _).symm

end Velocities

private theorem unitaryCoverData (n m : ℕ) (hn : 2 ≤ n) (h : n = 2 * m ∨ n = 2 * m + 1) :
    ∃ (e : FrameEquiv n) (A : FrameAtlas n) (S : CoverAtlas hn e A)
      (ρ : Representation n m), IsFrameEquiv e ∧ ExtendsClifford ρ ∧ SmoothInCoverCharts S ρ ∧
        ∀ s v, rep ρ s * cOp n m v * rep ρ s⁻¹ = cOp n m ((SpinActionSpec.q n hn s).val v) := by
  obtain ⟨e, he⟩ := Geo0702.Spin.frameIdentification n
  obtain ⟨A, ⟨S⟩, _, _⟩ := Geo0702.Spin.smoothDoubleCover n hn e he
  obtain ⟨π, hπ, ρ, hρ, hs, hEquiv⟩ := Geo0702.Spin.unitaryAction n m hn h
  refine ⟨e, A, S, ρ, he, ⟨π, hπ, hρ⟩, hs e A S, ?_⟩
  intro s v
  let E := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Spinors m)
  have h := congrArg E (hEquiv s v)
  rw [← map_inv ρ s] at h
  simp only [map_mul] at h
  exact h

theorem skewAdjoint : SkewAdjoint := by
  intro n m hn hm K hK
  obtain ⟨e, A, S, ρ, he, hρ, hs, _⟩ := unitaryCoverData n m hn hm
  obtain ⟨γ, γ0, γc, γd⟩ := realize_velocity S K hK
  have hγ := derivative_from_matrix S ρ he hρ hs γ0 γc γd
  have hγi := inverse_action_velocity S ρ he hρ hs γ0 γc hK γd
  let : FiniteDimensional ℝ (Operator m) := Module.Finite.trans ℂ _
  let L : Operator m →L[ℝ] Operator m := (starLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have h := L.hasFDerivAt.comp_hasDerivAt 0 hγ
  change HasDerivAt (fun t => star (rep ρ (γ t))) (star (bivector n m K)) 0 at h
  apply h.unique
  have heq (t : ℝ) : star (rep ρ (γ t)) = rep ρ (γ t)⁻¹ := by
    change (↑(star (ρ (γ t))) : Operator m) = _
    rw [Unitary.star_eq_inv]
    exact congrArg Subtype.val (map_inv ρ (γ t)).symm
  rwa [funext heq]

theorem bracket : Bracket := by
  intro n m hn hm K L hK hL
  obtain ⟨e, A, S, ρ, he, hρ, hs, _⟩ := unitaryCoverData n m hn hm
  obtain ⟨γ, γ0, γc, γd⟩ := realize_velocity S K hK
  have hγ := derivative_from_matrix S ρ he hρ hs γ0 γc γd
  have hγi := inverse_action_velocity S ρ he hρ hs γ0 γc hK γd
  have hm := matrix_mul_deriv (matrix_mul_deriv γd (hasDerivAt_const 0 L)) (inverse_matrix_velocity hK γd)
  have hm' : HasDerivAt (fun t => qMat (e := e) (hn := hn) (γ t) * L *
      qMat (e := e) (hn := hn) (γ t)⁻¹) (K * L - L * K) 0 := by
    have h := hm.congr_deriv (by
      change qMat (e := e) (hn := hn) (γ 0) * L * -K +
        (qMat (e := e) (hn := hn) (γ 0) * 0 + K * L) *
          qMat (e := e) (hn := hn) (γ 0)⁻¹ = K * L - L * K
      simp only [γ0, qMat, inv_one, map_one, Submonoid.coe_one, mul_zero, zero_add, one_mul,
        mul_one, mul_neg]
      exact (add_comm _ _).trans (sub_eq_add_neg _ _).symm)
    exact h
  have hb := (bivector n m).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hm'
  have h0 : (fun t => rep ρ (γ t)) 0 = 1 := by simp [γ0, rep]
  have h1 : (fun t => rep ρ (γ t)⁻¹) 0 = 1 := by simp [γ0, rep]
  have hr := op_conjugation_velocity h0 h1 hγ hγi (bivector n m L)
  change (InfinitesimalSpec.bivector n m) (K * L - L * K) = _
  apply hb.unique
  exact hr.congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun t => equivariance S ρ he hρ hs (γ t) L hL)

open private matrixCoordinates matrixCoordinates_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCover

private theorem matrixEnd_frame {n : ℕ} {hn : 2 ≤ n} {e : FrameEquiv n}
    (he : IsFrameEquiv e) (s : SpinGroup n) :
    matrixEnd n (qMat (e := e) (hn := hn) s) = (SpinActionSpec.q n hn s).val.toLinearMap := by
  change (matrixCoordinates n).symm _ = _
  apply (matrixCoordinates n).injective
  rw [(matrixCoordinates n).apply_symm_apply]
  exact (he _).trans (Matrix.ext fun i j => (matrixCoordinates_apply _ i j).symm)

theorem cliffordCompatibility : CliffordCompatibility := by
  intro n m hn hm K hK v
  obtain ⟨e, A, S, ρ, he, hρ, hs, hGroup⟩ := unitaryCoverData n m hn hm
  obtain ⟨γ, γ0, γc, γd⟩ := realize_velocity S K hK
  have hγ := derivative_from_matrix S ρ he hρ hs γ0 γc γd
  have hγi := inverse_action_velocity S ρ he hρ hs γ0 γc hK γd
  have h0 : (fun t => rep ρ (γ t)) 0 = 1 := by simp [γ0, rep]
  have h1 : (fun t => rep ρ (γ t)⁻¹) 0 = 1 := by simp [γ0, rep]
  have hr := op_conjugation_velocity h0 h1 hγ hγi (cOp n m v)
  let E := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Spinors m)
  let c : V n →ₗ[ℝ] Operator m :=
    (E.toLinearEquiv.toLinearMap.restrictScalars ℝ).comp (action n m)
  let F : Mat n →L[ℝ] Operator m :=
    (c.comp ((LinearMap.applyₗ (R := ℝ) v).comp (matrixEnd n).toLinearMap)).toContinuousLinearMap
  have hd := F.hasFDerivAt.comp_hasDerivAt 0 γd
  change HasDerivAt (fun t => cOp n m (matrixEnd n (qMat (e := e) (hn := hn) (γ t)) v))
    (cOp n m (matrixEnd n K v)) 0 at hd
  apply hr.unique
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
    change rep ρ (γ t) * cOp n m v * rep ρ (γ t)⁻¹ =
      cOp n m (matrixEnd n (qMat (e := e) (hn := hn) (γ t)) v)
    rw [matrixEnd_frame he]
    exact hGroup (γ t) v)

end Geo0702.Spin.Infinitesimal
