import MathGenome.Internal.RiemannianGeometry02.Geo0702.Curvature.BasicKoszul
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Curvature.C0609
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SmoothMetrics

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Geo0702.C0609

open SmoothManifolds (differential ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
open P202.Geometry
open Geo0702.SubmersionData Geo0702.BasicKoszul Specs.Geo0702.Curvature.C0609
open Filter
open scoped Topology

universe u

variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
  {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens N}

open private pair_related differential_horizontalProjection localCov_eq_of_representatives
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Curvature.BasicKoszul

private noncomputable def covField (C : Connection (tangentBundle S))
    (X Y : LocalTangentField S U) : LocalTangentField S U :=
  ⟨localCov C X.val Y.val, localCov_isLocalField C X Y⟩

private theorem curvature_local (C : Connection (tangentBundle S))
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    (X Y Z : LocalTangentField S U) (p : U) :
    R.val p (X.val p) (Y.val p) (Z.val p) =
      localCov C X.val (localCov C Y.val Z.val) p +
      -localCov C Y.val (localCov C X.val Z.val) p +
      -localCov C (localLieBracket X Y).val Z.val p := by
  obtain ⟨A, hA⟩ := localTangentField_exists_representative X p p.property
  obtain ⟨B, hB⟩ := localTangentField_exists_representative Y p p.property
  obtain ⟨E, hE⟩ := localTangentField_exists_representative Z p p.property
  have hBE : ∀ᶠ q in 𝓝 (p : M), (C.cov B E).val q = (covField C Y Z).val q := by
    filter_upwards [hB.eventually_nhds, hE.eventually_nhds] with q hb he
    exact (localCov_eq_of_representatives C Y Z q B E hb he).symm
  have hAE : ∀ᶠ q in 𝓝 (p : M), (C.cov A E).val q = (covField C X Z).val q := by
    filter_upwards [hA.eventually_nhds, hE.eventually_nhds] with q ha he
    exact (localCov_eq_of_representatives C X Z q A E ha he).symm
  have hAB : ∀ᶠ q in 𝓝 (p : M), (P202.TorsionMetricData.bracket A B).val q =
      (localLieBracket X Y).val q := by
    filter_upwards [U.isOpen.mem_nhds p.property, hA.eventually_nhds, hB.eventually_nhds]
      with q hq ha hb
    exact (localLieBracket_eq_of_eventuallyEq X Y q hq A B ha hb).symm
  change _ = localCov C X.val (covField C Y Z).val p +
    -localCov C Y.val (covField C X Z).val p + -localCov C (localLieBracket X Y).val Z.val p
  have ha : A.val p = X.val p :=
    mem_of_mem_nhds (x := (p : M)) (s := {q | A.val q = X.val q}) hA
  have hb : B.val p = Y.val p :=
    mem_of_mem_nhds (x := (p : M)) (s := {q | B.val q = Y.val q}) hB
  have he : E.val p = Z.val p :=
    mem_of_mem_nhds (x := (p : M)) (s := {q | E.val q = Z.val q}) hE
  rw [← ha, ← hb, ← he, hR A B E p,
    localCov_eq_of_representatives C X (covField C Y Z) p A (C.cov B E) hA hBE,
    localCov_eq_of_representatives C Y (covField C X Z) p B (C.cov A E) hB hAE,
    localCov_eq_of_representatives C (localLieBracket X Y) Z p _ E hAB hE]
  simp only [curvature, ConnectionForms.section_add_apply, ConnectionForms.section_smul_apply,
    neg_one_smul]

section Projections

variable (hf : IsSmoothMap S T f)
  (hs : ∀ p, Function.Surjective (differential S T f hf p))
include hs

private noncomputable def horizontalPart (W : LocalTangentField S U) :
    LocalTangentField S U :=
  ⟨fun q => horizontalProjection g hf q (W.val q), (smooth_projections hf hs W).2⟩

private noncomputable def verticalPart (W : LocalTangentField S U) :
    LocalTangentField S U :=
  ⟨fun q => verticalProjection g hf q (W.val q), (smooth_projections hf hs W).1⟩

private theorem part_sum (W : LocalTangentField S U) (q : M) :
    (horizontalPart (g := g) hf hs W).val q + (verticalPart (g := g) hf hs W).val q = W.val q :=
  (add_comm _ _).trans (verticalProjection_add_horizontalProjection g hf q (W.val q))

private theorem cov_split_section (C : Connection (tangentBundle S))
    (X W : LocalTangentField S U) (p : U) :
    localCov C X.val W.val p =
      localCov C X.val (horizontalPart (g := g) hf hs W).val p +
      localCov C X.val (verticalPart (g := g) hf hs W).val p := by
  rw [← ConnectionForms.localCov_add_section (tangentBundle S) C _ _ _ p
    (localTangentField_exists_representative X p p.property)
    (localTangentField_exists_representative (horizontalPart (g := g) hf hs W) p p.property)
    (localTangentField_exists_representative (verticalPart (g := g) hf hs W) p p.property)]
  exact ConnectionForms.localCov_congr (tangentBundle S) C _ _ _ _ p
    (localTangentField_exists_representative X p p.property)
    (localTangentField_exists_representative W p p.property)
    (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun q => (part_sum (g := g) hf hs W q).symm)

private theorem cov_split_field (C : Connection (tangentBundle S))
    (W Y : LocalTangentField S U) (p : U) :
    localCov C W.val Y.val p =
      localCov C (horizontalPart (g := g) hf hs W).val Y.val p +
      localCov C (verticalPart (g := g) hf hs W).val Y.val p := by
  rw [← ConnectionForms.localCov_add_field (tangentBundle S) C _ _ _ p
    (localTangentField_exists_representative (horizontalPart (g := g) hf hs W) p p.property)
    (localTangentField_exists_representative (verticalPart (g := g) hf hs W) p p.property)
    (localTangentField_exists_representative Y p p.property)]
  exact ConnectionForms.localCov_congr (tangentBundle S) C _ _ _ _ p
    (localTangentField_exists_representative W p p.property)
    (localTangentField_exists_representative Y p p.property)
    (Eventually.of_forall fun q => (part_sum (g := g) hf hs W q).symm)
    (Eventually.of_forall fun _ => rfl)

private theorem cov_pair_basic
    (hi : ∀ (p : M) (v w : horizontalSpace g hf p),
      pairing h (f p) (differential S T f hf p v) (differential S T f hf p w) = pairing g p v w)
    (C : Connection (tangentBundle S)) (D : Connection (tangentBundle T))
    (hC : IsLeviCivita g C) (hD : IsLeviCivita h D)
    (X Y W : LocalTangentField S U) (X₀ Y₀ W₀ : LocalTangentField T V)
    (hX : IsBasicHorizontalLift g hf X X₀) (hY : IsBasicHorizontalLift g hf Y Y₀)
    (hW : IsBasicHorizontalLift g hf W W₀) (p : U) :
    pairing g p (localCov C X.val Y.val p) (W.val p) =
      pairing h (f p) (localCov D X₀.val Y₀.val (f p)) (W₀.val (f p)) := by
  rw [pair_related hf hi p _ (hW.2 p p.property).1, (hW.2 p p.property).2,
    ← differential_horizontalProjection (g := g) hf p (localCov C X.val Y.val p),
    horizontal_covariant_derivative hf hs hi C D hC hD X Y X₀ Y₀ hX hY p p.property]

end Projections

private theorem orthonormal_pair_independent
    {E : Type u} [AddCommGroup E] [Module ℝ E] (B : LinearMap.BilinForm ℝ E)
    (x y : E) (hxx : B x x = 1) (hyy : B y y = 1) (hxy : B x y = 0) :
    LinearIndependent ℝ ![x, y] := by
  apply linearIndependent_fin2.mpr
  change y ≠ 0 ∧ ∀ a : ℝ, a • y ≠ x
  constructor
  · intro hy
    simp [hy] at hyy
  · intro a ha
    have hz : B x (a • y) = B x x := congrArg (B x) ha
    rw [(B x).map_smul, smul_eq_mul, hxy, mul_zero, hxx] at hz
    exact zero_ne_one hz

set_option maxHeartbeats 450000 in
/-- O'Neill's horizontal sectional curvature formula for local basic fields. -/
theorem horizontal_sectional_curvature : HorizontalSectionalCurvature.{u} := by
  intro n m M N _ _ S T f g h hf hs hi C D R Q hC hD hR hQ U V X Y X₀ Y₀ hX hY p
    hxx hyy hxy
  have hx₀ := (hX.2 p p.property).2
  have hy₀ := (hY.2 p p.property).2
  have hxx₀ : pairing h (f p) (X₀.val (f p)) (X₀.val (f p)) = 1 := by
    rw [← hx₀]
    exact (hi p ⟨_, (hX.2 p p.property).1⟩ ⟨_, (hX.2 p p.property).1⟩).trans hxx
  have hyy₀ : pairing h (f p) (Y₀.val (f p)) (Y₀.val (f p)) = 1 := by
    rw [← hy₀]
    exact (hi p ⟨_, (hY.2 p p.property).1⟩ ⟨_, (hY.2 p p.property).1⟩).trans hyy
  have hxy₀ : pairing h (f p) (X₀.val (f p)) (Y₀.val (f p)) = 0 := by
    rw [← hx₀, ← hy₀]
    exact (hi p ⟨_, (hX.2 p p.property).1⟩ ⟨_, (hY.2 p p.property).1⟩).trans hxy
  dsimp only
  rw [hx₀, hy₀]
  have ip : LinearIndependent ℝ ![X.val p, Y.val p] :=
    orthonormal_pair_independent (E := TangentSpace S (p : M))
      (pairing g p) (X.val p) (Y.val p) hxx hyy hxy
  have jp : LinearIndependent ℝ ![X₀.val (f p), Y₀.val (f p)] :=
    orthonormal_pair_independent (E := TangentSpace T (f p))
      (pairing h (f p)) (X₀.val (f p)) (Y₀.val (f p)) hxx₀ hyy₀ hxy₀
  refine ⟨ip, jp, ?_⟩
  let p₀ : V := ⟨f p, hX.1 p.property⟩
  rw [sectionalCurvature, sectionalCurvature, hxx, hyy, hxy, hxx₀, hyy₀, hxy₀]
  simp only [mul_one, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, div_one]
  unfold curvatureForm
  rw [curvature_local C R hR X Y Y p, curvature_local D Q hQ X₀ Y₀ Y₀ p₀,
    SmoothMetrics.tangentNorm_sq]
  let H := horizontalPart (g := g) (U := U) hf hs
  let W := verticalPart (g := g) (U := U) hf hs
  let B := localLieBracket X Y
  let B₀ := localLieBracket X₀ Y₀
  let A := oneillA g hf X Y p
  have hHYY : IsBasicHorizontalLift g hf (H (covField C Y Y)) (covField D Y₀ Y₀) :=
    horizontal_covariant_derivative_lift hf hs hi C D hC hD Y Y Y₀ Y₀ hY hY
  have hHXY : IsBasicHorizontalLift g hf (H (covField C X Y)) (covField D X₀ Y₀) :=
    horizontal_covariant_derivative_lift hf hs hi C D hC hD X Y X₀ Y₀ hX hY
  have hHB : IsBasicHorizontalLift g hf (H B) B₀ := by
    refine ⟨hX.1, fun q hq => ⟨horizontalProjection_mem g hf q _, ?_⟩⟩
    change differential S T f hf q (horizontalProjection g hf q (B.val q)) = B₀.val (f q)
    rw [differential_horizontalProjection hf q]
    exact related_bracket hf X Y X₀ Y₀ hX.1
      (fun r hr => (hX.2 r hr).2) (fun r hr => (hY.2 r hr).2) q hq
  have hvert (Z : LocalTangentField S U) (q : M) (_ : q ∈ U) :
      (W Z).val q ∈ verticalSpace hf q := verticalProjection_mem g hf q _
  have hskew : Specs.Geo0702.Curvature.SubmersionData.oneillAValue g hf Y X p = -A :=
    oneill_skew hf Y X p
  have hB : (W B).val p = (2 : ℝ) • A := by
    change verticalProjection g hf p (B.val p) =
      (2 : ℝ) • ((1 / 2 : ℝ) • verticalProjection g hf p (B.val p))
    rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  have hzero : pairing g p ((W (covField C Y Y)).val p) (oneillA g hf X X p) = 0 := by
    let L := pairing g p ((W (covField C Y Y)).val p)
    have he := congrArg L (oneill_skew (g := g) hf X X p)
    rw [LinearMap.map_neg (R := ℝ) (S := ℝ) (M := TangentSpace S (p : M))
      (M₂ := ℝ) L _] at he
    change L (oneillA g hf X X p) = 0
    linarith only [he]
  -- The first term has zero vertical correction by skew-symmetry.
  have h1 : pairing g p (localCov C X.val (covField C Y Y).val p) (X.val p) =
      pairing h (f p) (localCov D X₀.val (covField D Y₀ Y₀).val (f p)) (X₀.val (f p)) := by
    rw [cov_split_section (g := g) hf hs C X (covField C Y Y) p,
      LinearMap.BilinForm.add_left (R := ℝ) (M := TangentSpace S (p : M))]
    rw [cov_pair_basic hf hs hi C D hC hD X (H (covField C Y Y)) X X₀ (covField D Y₀ Y₀) X₀
        hX hHYY hX p,
      (mixed_covariant_derivatives hf hs hi C hC (W (covField C Y Y)) X X X₀ X₀
        (hvert _) hX hX p).1, hzero, neg_zero, add_zero]
  -- The vertical derivative contributes the squared norm of A before subtraction.
  have h2 : pairing g p (localCov C Y.val (covField C X Y).val p) (X.val p) =
      pairing h (f p) (localCov D Y₀.val (covField D X₀ Y₀).val (f p)) (X₀.val (f p)) +
        pairing g p A A := by
    rw [cov_split_section (g := g) hf hs C Y (covField C X Y) p,
      LinearMap.BilinForm.add_left (R := ℝ) (M := TangentSpace S (p : M))]
    rw [cov_pair_basic hf hs hi C D hC hD Y (H (covField C X Y)) X Y₀ (covField D X₀ Y₀) X₀
        hY hHXY hX p,
      (mixed_covariant_derivatives hf hs hi C hC (W (covField C X Y)) X Y X₀ Y₀
        (hvert _) hX hY p).1]
    have hw : (W (covField C X Y)).val p = A :=
      vertical_covariant_derivative hf hs hi C hC X Y X₀ Y₀ hX hY p
    rw [hw, hskew, LinearMap.BilinForm.neg_right (R₁ := ℝ) (M₁ := TangentSpace S (p : M)),
      neg_neg]
  -- The vertical bracket is twice A.
  have h3 : pairing g p (localCov C B.val Y.val p) (X.val p) =
      pairing h (f p) (localCov D B₀.val Y₀.val (f p)) (X₀.val (f p)) +
        2 * pairing g p A A := by
    rw [cov_split_field (g := g) hf hs C B Y p,
      LinearMap.BilinForm.add_left (R := ℝ) (M := TangentSpace S (p : M))]
    rw [cov_pair_basic hf hs hi C D hC hD (H B) Y X B₀ Y₀ X₀ hHB hY hX p,
      (mixed_covariant_derivatives hf hs hi C hC (W B) X Y X₀ Y₀
        (hvert _) hX hY p).2, hB, hskew, LinearMap.BilinForm.neg_right (R₁ := ℝ) (M₁ := TangentSpace S (p : M)),
      neg_neg,
      LinearMap.BilinForm.smul_left (R := ℝ) (M := TangentSpace S (p : M))]
  change pairing h (f p) (localCov D X₀.val (covField D Y₀ Y₀).val (f p) +
      -localCov D Y₀.val (covField D X₀ Y₀).val (f p) + -localCov D B₀.val Y₀.val (f p))
      (X₀.val (f p)) =
    pairing g p (localCov C X.val (covField C Y Y).val p +
      -localCov C Y.val (covField C X Y).val p + -localCov C B.val Y.val p) (X.val p) +
      3 * pairing g p A A
  simp only [LinearMap.BilinForm.add_left (R := ℝ) (M := TangentSpace S (p : M)),
    LinearMap.BilinForm.add_left (R := ℝ) (M := TangentSpace T (f p)),
    LinearMap.BilinForm.neg_left (R₁ := ℝ) (M₁ := TangentSpace S (p : M)),
    LinearMap.BilinForm.neg_left (R₁ := ℝ) (M₁ := TangentSpace T (f p))]
  rw [h1, h2, h3]
  ring

end Geo0702.C0609
