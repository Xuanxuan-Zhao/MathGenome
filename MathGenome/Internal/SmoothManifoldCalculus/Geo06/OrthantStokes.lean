import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrthantStokes
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Corners.Stokes

/-! Coordinate Stokes on closed orthants (GEO-06 D01.04). -/

set_option autoImplicit false

noncomputable section

namespace Geo06.OrthantStokes

open Specs.Geo06.OrthantStokes
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.LocalStokesData
  _root_.SmoothManifolds.CornerData _root_.SmoothManifolds.CornerStokesData
  _root_.SmoothManifolds.CornerOrientationData _root_.SmoothManifolds.OrientationData
  MeasureTheory Set Filter
open scoped BigOperators Topology Classical

theorem local_orthant_stokes : local_orthant_stokesType :=
  SmoothManifolds.CornerStokesResults.local_orthant_stokes

theorem face_pullback_coefficient : face_pullback_coefficientType := by
  intro n positive ω i y
  rw [SmoothManifolds.CornerStokesResults.faceInsertion_frame]
  simp only [orthantBoundaryCoefficient, faceSign, mul_assoc]

theorem outward_first_sign : outward_first_signType := by
  intro n i
  exact SmoothManifolds.CornerFaceOrientations.coordinate_face_sign i (frame (n+1))

theorem coordinate_derivative_integral : coordinate_derivative_integralType := by
  intro n k ω i hω hs
  let H := orthantSet (n+1) k
  let a := signedOmittedCoefficient ω i
  let f (j : Fin (n+1)) : Euclidean (n+1) → ℝ := if j = i then a else fun _ => 0
  have ha : ContDiffOn ℝ 1 a H := by
    exact contDiffOn_const.mul
      ((ContinuousAlternatingMap.apply ℝ (Euclidean (n+1)) ℝ
        (i.removeNth (frame (n+1)))).contDiff.comp_contDiffOn
          (SmoothManifolds.LocalStokesResults.localExtensions_contDiffOn hω))
  have hf (j : Fin (n+1)) : ContDiffOn ℝ 1 (f j) H := by
    by_cases hj : j = i
    · simpa [f, hj] using ha
    · simp [f, hj, contDiffOn_const]
  obtain ⟨K, hK, hKH, hzero⟩ :=
    SmoothManifolds.LocalStokesResults.relative_support_image H ω hs
  have hfzero (j : Fin (n+1)) (x : Euclidean (n+1)) (hx : x ∈ H) (hxK : x ∉ K) :
      f j x = 0 := by
    by_cases hj : j = i <;> simp [f, hj, a, signedOmittedCoefficient, hzero x hx hxK]
  obtain ⟨hint, _, heq⟩ :=
    SmoothManifolds.CornerStokesResults.orthant_divergence k f hf K hK hKH hfzero
  have hbulk :
      (fun x => ∑ j, fderivWithin ℝ (f j) (orthantSet (n+1) k) x (frame (n+1) j)) =
        fun x => fderivWithin ℝ a H x (frame (n+1) i) := by
    funext x
    rw [Finset.sum_eq_single i]
    · simp [f, H]
    · intro j _ hj
      simp [f, hj, fderivWithin_const_apply]
    · simp
  rw [hbulk] at hint heq
  refine ⟨hint, heq.trans ?_⟩
  rw [Finset.sum_eq_single i]
  · simp [f, a]
  · intro j _ hj
    simp [f, hj]
  · simp

theorem oriented_orthant_stokes : oriented_orthant_stokesType := by
  intro n k positive ω hω hs
  rw [integral_const_mul, (local_orthant_stokes n k ω hω hs).2.2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < k.val <;> simp [hi, integral_const_mul]

theorem zero_extension : zero_extensionType := by
  intro d r k U hU ω hω hcompact
  let W : CoordinateForm d r := fun x =>
    if hx : x ∈ orthantSet d k then
      if hu : (⟨x, hx⟩ : Orthant d k) ∈ U then ω ⟨⟨x, hx⟩, hu⟩ else 0
    else 0
  change LocallyContDiffOn 1 (orthantSet d k) (fun x => W x.val) ∧
    HasCompactSupport (fun x : Orthant d k => W x.val) ∧
    ∀ x : Orthant d k, x ∉ U → W =ᶠ[𝓝 x.val] (fun _ => 0)
  let K : Set (Orthant d k) := Subtype.val '' tsupport ω
  have hK : IsCompact K := hcompact.image continuous_subtype_val
  have hKU : K ⊆ U := by
    rintro _ ⟨q, _, rfl⟩
    exact q.property
  have hsupport : Function.support W ⊆ Subtype.val '' K := by
    intro x hx
    by_cases hxH : x ∈ orthantSet d k
    · by_cases hxU : (⟨x, hxH⟩ : Orthant d k) ∈ U
      · refine ⟨⟨x, hxH⟩, ⟨⟨⟨x, hxH⟩, hxU⟩, subset_tsupport ω ?_, rfl⟩, rfl⟩
        simpa only [Function.mem_support, W, hxH, dite_true, hxU] using hx
      · exact (hx (by simp only [W, hxH, dite_true, hxU, dite_false])).elim
    · exact (hx (by simp only [W, hxH, dite_false])).elim
  have hoff (x : Orthant d k) (hx : x ∉ U) : x.val ∉ Subtype.val '' K := by
    rintro ⟨y, hy, hyx⟩
    exact hx ((Subtype.ext hyx : y = x) ▸ hKU hy)
  have hcomplement : IsOpen (Subtype.val '' K)ᶜ :=
    (hK.image continuous_subtype_val).isClosed.isOpen_compl
  have hvanishes (x : Euclidean d) (hx : x ∈ (Subtype.val '' K)ᶜ) : W x = 0 :=
    Function.notMem_support.mp (fun hn => hx (hsupport hn))
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ U
    · obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp hU
      have hxV : x.val ∈ V := by
        change x ∈ Subtype.val ⁻¹' V
        rwa [hVU]
      obtain ⟨O, hO, hxO, g, hg, heq⟩ := hω ⟨x, hx⟩
      refine ⟨O ∩ V, hO.inter hV, ⟨hxO, hxV⟩, g, hg.mono inter_subset_left, ?_⟩
      intro y hy
      have hyU : y ∈ U := by
        rw [← hVU]
        exact hy.2
      simpa only [W, y.property, dite_true, hyU] using heq ⟨y, hyU⟩ hy.1
    · exact ⟨(Subtype.val '' K)ᶜ, hcomplement, hoff x hx, fun _ => 0,
        contDiffOn_const, fun y hy => (hvanishes y.val hy).symm⟩
  · apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro x hx
    obtain ⟨y, hy, heq⟩ := hsupport hx
    exact (Subtype.ext heq : y = x) ▸ hy
  · intro x hx
    filter_upwards [hcomplement.mem_nhds (hoff x hx)] with y hy
    exact hvanishes y hy

end Geo06.OrthantStokes
