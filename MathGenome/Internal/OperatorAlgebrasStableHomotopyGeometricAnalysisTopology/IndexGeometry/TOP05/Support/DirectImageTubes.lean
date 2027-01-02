import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.DirectImageTubes
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.IndexNormal
import Mathlib.Topology.MetricSpace.Thickening
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Pencil
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Koszul
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Complement
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12 Topology Set
namespace IndexGeometry.TOP05.DirectImageTubes
open IndexNormalSpec DirectImageSpec
variable {M : Manifold} {n : ℕ} {i : M → V n}

def radius (i : M → V n) (z : TM M) := ‖(di i z).2‖

theorem radius_cont (hi : Embedded i) : Continuous (radius i) :=
  (IndexNormal.smooth_di hi).continuous.snd.norm

theorem diskCompact (hc : Closed M) (hi : Embedded i) :
    IsCompact {z : TM M | radius i z ≤ 1} := by
  let : CompactSpace M := hc.1
  have h := (IndexNormal.proper hc hi).isCompact_preimage
    ((isCompact_range hi.1.continuous).prod (isCompact_closedBall (0 : V n) 1))
  apply h.of_isClosed_subset (isClosed_le (radius_cont hi) continuous_const)
  intro z hz
  exact ⟨⟨z.1,rfl⟩, by rw [Metric.mem_closedBall, dist_zero_right]; exact hz⟩

abbrev diskPair (hc : Closed M) (hi : Embedded i) : ProductSpec.Pair where
  space := {z : TM M // radius i z ≤ 1}
  haus := by
    let : T2Space (TM M) := (IndexNormal.closedEmbedding hc hi).isEmbedding.t2Space
    infer_instance
  compact := isCompact_iff_compactSpace.mp (diskCompact hc hi)
  sub := {x | radius i x.val = 1}
  closed := isClosed_eq ((radius_cont hi).comp continuous_subtype_val) continuous_const

def dil (a : ℝ) (z : TM M) : TM M := ⟨z.1,a • z.2⟩

lemma radius_dil (a : ℝ) (ha : 0 < a) (z : TM M) :
    radius i (dil a z) = a * radius i z := by
  exact (congrArg norm ((D i z.1).map_smul a z.2)).trans
    ((norm_smul a (D i z.1 z.2)).trans (by rw [Real.norm_of_nonneg ha.le]; rfl))

lemma dil_cont (hc : Closed M) (hi : Embedded i) {X : Type} [TopologicalSpace X]
    {a : X → ℝ} {z : X → TM M} (ha : Continuous a) (hz : Continuous z) :
    Continuous (fun x => dil (a x) (z x)) := by
  apply (IndexNormal.closedEmbedding hc hi).isEmbedding.continuous_iff.mpr
  have h := (IndexNormal.smooth_di hi).continuous.comp hz
  refine (h.fst.prodMk (ha.smul h.snd)).congr fun x => ?_
  exact Prod.ext rfl ((D i (z x).1).map_smul (a x) (z x).2).symm

lemma radius_nn (i : M → V n) (z : TM M) : 0 ≤ radius i z := norm_nonneg _

def pack (i : M → V n) (z : TM M) := dil (1 + radius i z)⁻¹ z
def unpack (i : M → V n) (z : TM M) := dil (1 - radius i z)⁻¹ z

lemma margin (i : M → V n) (z : TM M) :
    1 - radius i (pack i z) = (1 + radius i z)⁻¹ := by
  have h := radius_nn i z
  unfold pack
  rw [radius_dil _ (by positivity)]
  field_simp
  ring

lemma unpack_pack (i : M → V n) (z : TM M) : unpack i (pack i z) = z := by
  unfold unpack
  rw [margin, inv_inv]
  have h := radius_nn i z
  exact congrArg (fun u : Tangent M z.1 => (⟨z.1,u⟩ : TM M))
    (smul_inv_smul₀ (show 1 + radius i z ≠ 0 by positivity) (z.2 : Tangent M z.1))

lemma pack_unpack (z : TM M) (h : radius i z < 1) : pack i (unpack i z) = z := by
  have hp := sub_pos.mpr h
  have e : 1 + radius i (unpack i z) = (1 - radius i z)⁻¹ := by
    unfold unpack
    rw [radius_dil _ (inv_pos.mpr hp)]
    field_simp
    ring
  unfold pack
  rw [e, inv_inv]
  exact congrArg (fun u : Tangent M z.1 => (⟨z.1,u⟩ : TM M))
    (smul_inv_smul₀ hp.ne' (z.2 : Tangent M z.1))

lemma pack_lt (i : M → V n) (z : TM M) : radius i (pack i z) < 1 := by
  apply sub_pos.mp
  rw [margin]
  have h := radius_nn i z
  positivity

def diskHomeo (hc : Closed M) (hi : Embedded i) :
    TM M ≃ₜ Inside (diskPair hc hi) where
  toFun z := ⟨⟨pack i z,(pack_lt i z).le⟩,(pack_lt i z).ne⟩
  invFun x := unpack i x.val.val
  left_inv := unpack_pack i
  right_inv x := Subtype.ext (Subtype.ext (pack_unpack _ (lt_of_le_of_ne x.val.property x.property)))
  continuous_toFun := by
    have c : Continuous (pack i) := dil_cont hc hi
      (((continuous_const (y := (1 : ℝ))).add (radius_cont hi)).inv₀ (fun z => (add_pos_of_pos_of_nonneg zero_lt_one (radius_nn i z)).ne'))
      continuous_id
    exact (c.subtype_mk _).subtype_mk _
  continuous_invFun := by
    have c : Continuous (fun x : Inside (diskPair hc hi) => (x.val.val : TM M)) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact dil_cont hc hi (((continuous_const (y := (1 : ℝ))).sub ((radius_cont hi).comp c)).inv₀
      (fun x => (sub_pos.mpr (lt_of_le_of_ne x.val.property x.property)).ne')) c

def diskIncl (hc : Closed M) (hi : Embedded i) : TM M → (diskPair hc hi).space :=
  Subtype.val ∘ diskHomeo hc hi

lemma diskIncl_open (hc : Closed M) (hi : Embedded i) :
    IsOpenEmbedding (diskIncl hc hi) :=
  (diskPair hc hi).closed.isOpen_compl.isOpenEmbedding_subtypeVal.comp
    (diskHomeo hc hi).isOpenEmbedding

lemma diskIncl_range (hc : Closed M) (hi : Embedded i) :
    range (diskIncl hc hi) = (diskPair hc hi).subᶜ := by
  rw [diskIncl, range_comp, (diskHomeo hc hi).surjective.range_eq, image_univ]
  exact Subtype.range_val

open scoped InnerProductSpace
abbrev tan (i : M → V n) (x : M) := LinearMap.range (D i x)
abbrev perp (i : M → V n) (x : M) := (tan i x)ᗮ
abbrev NN (i : M → V n) (x : M) := perp i x × perp i x

def normalQuot (i : M → V n) (x : M) : perp i x ≃ₗ[ℝ] Normal i x :=
  ((tan i x).quotientEquivOfIsCompl _ (tan i x).isCompl_orthogonal).symm

def correction (i : M → V n) (C : TM M → EndV n) (z : TM M) : EndV n :=
  (perp i z.1).starProjection.comp (C z)

def lift (i : M → V n) (C : TM M → EndV n) (z : TM M) :
    NN i z.1 →ₗ[ℝ] Ambient n where
  toFun p := (p.1.val, p.2.val + correction i C z p.1.val)
  map_add' := by
    intro x y
    ext <;> simp [map_add] <;> abel
  map_smul' := by
    intro a x
    simp [smul_add]

lemma shear_lift (C : TM M → EndV n) (z : TM M) (p : NN i z.1) :
    shear i C z (lift i C z p) = (normalQuot i z.1 p.1,normalQuot i z.1 p.2) := by
  refine Prod.ext rfl ?_
  let q := (tan i z.1).mkQ
  change q (p.2.val + correction i C z p.1.val - C z p.1.val) = q p.2.val
  have h : q (C z p.1.val - correction i C z p.1.val) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    simpa only [correction, ContinuousLinearMap.comp_apply, perp, Submodule.orthogonal_orthogonal] using
      (Submodule.sub_starProjection_mem_orthogonal (K := perp i z.1) (C z p.1.val))
  rw [show p.2.val + correction i C z p.1.val - C z p.1.val =
      p.2.val - (C z p.1.val - correction i C z p.1.val) by abel, map_sub,h,sub_zero]

lemma shear_bijective (C : TM M → EndV n) (z : TM M) :
    Function.Bijective (fun p => shear i C z (lift i C z p)) := by
  simp_rw [shear_lift]
  exact ((normalQuot i z.1).prodCongr (normalQuot i z.1)).bijective

lemma shear_complex (C : TM M → EndV n) (z : TM M) (p : NN i z.1) :
    shear i C z (lift i C z (rot p)) = rot (shear i C z (lift i C z p)) := by
  simp [shear_lift,rot]

def coords (i : M → V n) (C : TM M → EndV n) (z : TM M) (p : NN i z.1) :=
  di i z + lift i C z p

theorem thin_coords (hi : Embedded i) {C : TM M → EndV n} (hC : Splitting i C)
    {K : Set (TM M)} (hK : IsCompact K) {U : Set (Ambient n)} (hU : IsOpen U)
    (hKU : di i '' K ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K, ∀ p : NN i z.1, ‖p‖ < ε → coords i C z p ∈ U := by
  obtain ⟨δ,hδ,hs⟩ := (hK.image (IndexNormal.smooth_di hi).continuous).exists_thickening_subset_open hU hKU
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn hC.1.continuous.continuousOn
  let B := max b 0
  have hn : 0 ≤ B := le_max_right _ _
  have hp : 0 < 1 + B := by positivity
  refine ⟨δ / (1 + B), by positivity, ?_⟩
  intro z hz p h
  apply hs
  apply Metric.mem_thickening_iff.mpr
  refine ⟨di i z,⟨z,hz,rfl⟩,?_⟩
  rw [coords, dist_eq_norm, add_sub_cancel_left]
  have h₁ : ‖p.1.val‖ ≤ ‖p‖ := norm_fst_le p
  have h₂ : ‖p.2.val‖ ≤ ‖p‖ := norm_snd_le p
  have hc : ‖correction i C z p.1.val‖ ≤ B * ‖p‖ :=
    ((perp i z.1).norm_starProjection_apply_le _).trans
      (((C z).le_opNorm _).trans (mul_le_mul ((hb z hz).trans (le_max_left _ _)) h₁
        (norm_nonneg _) hn))
  apply lt_of_le_of_lt _ ((lt_div_iff₀ hp).mp h)
  change max ‖p.1.val‖ ‖p.2.val + correction i C z p.1.val‖ ≤ _
  have hnn := mul_nonneg hn (norm_nonneg p)
  exact max_le (by nlinarith) ((norm_add_le _ _).trans (by nlinarith))

lemma recover (C : TM M → EndV n) (z : TM M) (p : NN i z.1) :
    (tan i z.1).starProjection (coords i C z p).2 = (di i z).2 := by
  have ha : (di i z).2 ∈ tan i z.1 := ⟨z.2,rfl⟩
  have hb : (lift i C z p).2 ∈ perp i z.1 :=
    Submodule.add_mem _ p.2.property ((perp i z.1).orthogonalProjectionOnto (C z p.1.val)).property
  change (tan i z.1).starProjection ((di i z).2 + (lift i C z p).2) = _
  exact Submodule.eq_starProjection_of_mem_orthogonal' ha hb rfl

lemma coords_unique (hi : Embedded i) (C : TM M → EndV n)
    {z y : TM M} (p : NN i z.1) (q : NN i y.1)
    (hb : z.1 = y.1) (h : coords i C z p = coords i C y q) :
    z = y ∧ (p.1.val,p.2.val) = (q.1.val,q.2.val) := by
  have he : (di i z).2 = (di i y).2 := by
    rw [← recover C z p, ← recover C y q, h, hb]
  obtain ⟨x,v⟩ := z
  obtain ⟨a,w⟩ := y
  change x = a at hb
  subst a
  have hv : v = w := hi.2.1 x he
  subst w
  have hq : p = q := (shear_bijective (i := i) C (⟨x,v⟩ : TM M)).injective
    (congrArg (shear i C ⟨x,v⟩) (add_left_cancel h))
  subst q
  exact ⟨rfl,rfl⟩

section Radial
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] [MulAction ℝ X] [ContinuousSMul ℝ X]

/-- Positive homogeneous radius, also usable on a total space. -/
structure Gauge (X : Type) [TopologicalSpace X] [MulAction ℝ X] where
  r : X → ℝ
  cont : Continuous r
  nn : ∀ x, 0 ≤ r x
  hom : ∀ (a : ℝ), 0 ≤ a → ∀ x, r (a • x) = a * r x

namespace Gauge
variable (R S : Gauge X)
abbrev Ball := {x : X // R.r x < 1}

def factor (t : ℝ) (x : X) := (1 - t * R.r x + t * S.r x)⁻¹

lemma pos (t : I) (x : R.Ball) : 0 < 1 - t.val * R.r x + t.val * S.r x :=
  add_pos_of_pos_of_nonneg
    (sub_pos.mpr ((mul_le_of_le_one_left (R.nn _) t.property.2).trans_lt x.property))
    (mul_nonneg t.property.1 (S.nn _))

theorem continuous_factor :
    Continuous (fun p : I × R.Ball => factor R S p.1.val p.2.val) := by
  have ht : Continuous (fun p : I × R.Ball => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun p : I × R.Ball => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact ((continuous_const.sub (ht.mul (R.cont.comp hx))).add
    (ht.mul (S.cont.comp hx))).inv₀ (fun p => (pos R S p.1 p.2).ne')

def changeRadius (x : R.Ball) : S.Ball :=
  ⟨factor R S 1 x.val • x.val, by
    have h := pos R S 1 x
    change 0 < 1 - 1 * R.r x.val + 1 * S.r x.val at h
    rw [factor, S.hom _ (inv_pos.mpr h).le, inv_mul_lt_iff₀ h]
    linarith [x.property]⟩

theorem inverse (x : R.Ball) : changeRadius S R (changeRadius R S x) = x := by
  have h := pos R S 1 x
  change 0 < 1 - 1 * R.r x.val + 1 * S.r x.val at h
  have e : factor S R 1 (factor R S 1 x.val • x.val) =
      1 - 1 * R.r x.val + 1 * S.r x.val := by
    unfold factor
    rw [S.hom _ (inv_pos.mpr h).le, R.hom _ (inv_pos.mpr h).le]
    apply inv_eq_of_mul_eq_one_right
    simp only [one_mul] at h ⊢
    field_simp
    ring
  apply Subtype.ext
  change factor S R 1 (factor R S 1 x.val • x.val) • (factor R S 1 x.val • x.val) = x.val
  rw [e]
  exact smul_inv_smul₀ h.ne' _

lemma continuous_change : Continuous (changeRadius R S) := by
  have hf : Continuous (fun x : R.Ball => factor R S 1 x.val) :=
    (continuous_factor R S).comp ((continuous_const (y := (1 : I))).prodMk continuous_id)
  exact (hf.smul continuous_subtype_val).subtype_mk _

def homeo : R.Ball ≃ₜ S.Ball where
  toFun := changeRadius R S
  invFun := changeRadius S R
  left_inv := inverse R S
  right_inv := inverse S R
  continuous_toFun := continuous_change R S
  continuous_invFun := continuous_change S R

lemma expansion (t : I) (x w : R.Ball) (h : w.val = t.val • x.val) :
    (homeo R S w).val = t.val • factor R S t.val x.val • x.val := by
  change factor R S 1 w.val • w.val = _
  unfold factor
  rw [h, R.hom _ t.property.1, S.hom _ t.property.1, one_mul, one_mul, smul_comm]


def scaled (x : R.Ball) (t : I) : X := factor R S t.val x.val • x.val

lemma scaled_zero (x : R.Ball) : scaled R S x 0 = x.val := by
  simp [scaled,factor]

lemma continuous_scaled :
    Continuous (fun p : I × R.Ball => scaled R S p.2 p.1) :=
  (continuous_factor R S).smul (continuous_subtype_val.comp continuous_snd)

end Gauge
end Radial

open ContinuousLinearMap Filter
open scoped RealInnerProductSpace

def reflectOp (P : EndV n) := P + ContinuousLinearMap.adjoint P - ContinuousLinearMap.id ℝ (V n)

lemma invertible_reflectOp (P : EndV n) (h : ∀ v, P (P v) = P v) :
    (reflectOp P).IsInvertible := by
  have hin : Function.Injective (reflectOp P) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change P v + ContinuousLinearMap.adjoint P v - v = 0 at hv
    have he : ContinuousLinearMap.adjoint P v = v - P v :=
      eq_sub_of_add_eq' (sub_eq_zero.mp hv)
    have hz : ContinuousLinearMap.adjoint P v = 0 := by
      apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
      rw [ContinuousLinearMap.adjoint_inner_left, he, map_sub, h, sub_self, inner_zero_right]
    have hp : P v = v := (sub_eq_zero.mp (he.symm.trans hz)).symm
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    calc
      ⟪v,v⟫ = ⟪v,P v⟫ := by rw [hp]
      _ = 0 := by rw [← ContinuousLinearMap.adjoint_inner_left, hz, inner_zero_left]
  let e := LinearEquiv.ofBijective (reflectOp P).toLinearMap
    ⟨hin,LinearMap.surjective_of_injective hin⟩
  exact ⟨e.toContinuousLinearEquiv,rfl⟩

lemma projection_formula (P : EndV n) (W : Submodule ℝ (V n))
    (hm : ∀ v, P v ∈ W) (hf : ∀ v ∈ W, P v = v) :
    W.starProjection = (reflectOp P).inverse.comp (ContinuousLinearMap.adjoint P) := by
  have hin := invertible_reflectOp P (fun v => hf _ (hm v))
  ext v : 1
  symm
  apply hin.inverse_apply_eq.mpr
  symm
  change P (W.starProjection v) + ContinuousLinearMap.adjoint P (W.starProjection v)
    - W.starProjection v = ContinuousLinearMap.adjoint P v
  rw [hf _ (W.starProjection_apply_mem v), add_sub_cancel_left]
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  exact (sub_eq_zero.mp (by
    rw [← inner_sub_left]
    exact (Submodule.mem_orthogonal' W _).mp
      (Submodule.sub_starProjection_mem_orthogonal v) _ (hm w))).symm

open IndexNormal
theorem projection_smooth (hi : Embedded i) :
    ContMDiff M.model 𝓘(ℝ, EndV n) ∞ (fun x => (tan i x).starProjection) := by
  intro x
  obtain ⟨B,hB⟩ := localLeft hi x
  let P := fun y => (A i x y).comp (B y)
  have hx : x ∈ (chartTM x).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have cp : ContMDiffAt M.model 𝓘(ℝ, EndV n) ∞ P x :=
    (smoothA hi x x hx).clm_comp hB.self_of_nhds.1
  have ca : ContMDiffAt M.model 𝓘(ℝ, EndV n) ∞ (fun y => ContinuousLinearMap.adjoint (P y)) x :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp x cp
  have cr : ContMDiffAt M.model 𝓘(ℝ, EndV n) ∞ (fun y => reflectOp (P y)) x :=
    (cp.add ca).sub contMDiffAt_const
  have hin : (reflectOp (P x)).IsInvertible := by
    apply invertible_reflectOp
    intro v
    change A i x x (B x (A i x x (B x v))) = A i x x (B x v)
    rw [hB.self_of_nhds.2]
  have ci : ContMDiffAt M.model 𝓘(ℝ, EndV n) ∞ (fun y => (reflectOp (P y)).inverse) x :=
    (hin.contDiffAt_map_inverse (n := ∞)).contMDiffAt.comp x cr
  apply (ci.clm_comp ca).congr_of_eventuallyEq
  filter_upwards [hB, (chartTM x).open_baseSet.mem_nhds hx] with y hy hye
  apply projection_formula
  · intro v
    exact ⟨(chartTM x).symmL ℝ y (B y v),rfl⟩
  · rintro _ ⟨v,rfl⟩
    let w := (chartTM x).continuousLinearMapAt ℝ y v
    have he : A i x y w = D i y v := by
      change D i y ((chartTM x).symmL ℝ y ((chartTM x).continuousLinearMapAt ℝ y v)) = _
      rw [(chartTM x).symmL_continuousLinearMapAt hye]
    rw [← he]
    change A i x y (B y (A i x y w)) = _
    rw [hy.2]

theorem projection_cont (hi : Embedded i) :
    Continuous (fun x => (tan i x).starProjection) := (projection_smooth hi).continuous

theorem perp_cont (hi : Embedded i) :
    Continuous (fun x => (perp i x).starProjection) := by
  simp only [perp, Submodule.starProjection_orthogonal]
  exact continuous_const.sub (projection_cont hi)

theorem correction_cont (hi : Embedded i) {C : TM M → EndV n} (hC : Splitting i C) :
    Continuous (correction i C) := by
  have hb : Continuous (fun z : TM M => z.1) :=
    hi.2.2.continuous_iff.mpr (IndexNormal.smooth_di hi).continuous.fst
  exact ((perp_cont hi).comp hb).clm_comp hC.1.continuous


section Inverse
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

def augmented (f : F → G) (b : F → G →L[ℝ] F) (p : F × G) :=
  (b p.1 p.2, f p.1 + p.2)

theorem augmented_local {f : F → G} {b : F → G →L[ℝ] F} {x : F}
    (hf : ContDiffAt ℝ ∞ f x) (hb : ContDiffAt ℝ ∞ b x)
    (hin : ∀ v, b x (fderiv ℝ f x v) = 0 → v = 0) :
    ∃ e : OpenPartialHomeomorph (F × G) (F × G),
      (x,0) ∈ e.source ∧ ∀ p, e p = augmented f b p := by
  let a := (x,(0 : G))
  have hf' := (hf.hasStrictFDerivAt (by simp)).comp a
    (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := a))
  have hb' := (hb.hasStrictFDerivAt (by simp)).comp a
    (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := a))
  have hv := hasStrictFDerivAt_snd (𝕜 := ℝ) (p := a)
  let L := ((b x).comp (ContinuousLinearMap.snd ℝ F G)).prod
    (((fderiv ℝ f x).comp (ContinuousLinearMap.fst ℝ F G)) + ContinuousLinearMap.snd ℝ F G)
  have hd : HasStrictFDerivAt (augmented f b) L a := by
    simpa only [a, map_zero, add_zero] using! (hb'.clm_apply hv).prodMk (hf'.add hv)
  have hl : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,v⟩ h
    have h₁ : b x v = 0 := congrArg Prod.fst h
    have h₂ : fderiv ℝ f x u + v = 0 := congrArg Prod.snd h
    have hu := hin u (by simpa [map_add,h₁] using congrArg (b x) h₂)
    subst u
    simp only [map_zero,zero_add] at h₂
    subst v
    rfl
  let e := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hl,LinearMap.surjective_of_injective hl⟩).toContinuousLinearEquiv
  have h : HasStrictFDerivAt (augmented f b) e.toContinuousLinearMap a := hd
  exact ⟨h.toOpenPartialHomeomorph _, h.mem_toOpenPartialHomeomorph_source, fun _ => rfl⟩
end Inverse

theorem normalEquation (hi : Embedded i) (x : M) :
    ∃ B : M → V n →L[ℝ] IndexNormal.E M,
      ContMDiffAt M.model 𝓘(ℝ, V n →L[ℝ] IndexNormal.E M) ∞ B x ∧
      ∀ᶠ y in 𝓝 x, ∀ v, B y v = 0 ↔ v ∈ perp i y := by
  obtain ⟨B,hB⟩ := localLeft hi x
  refine ⟨fun y => (B y).comp (tan i y).starProjection,
    hB.self_of_nhds.1.clm_comp ((projection_smooth hi) x), ?_⟩
  have hx : x ∈ (chartTM x).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  filter_upwards [hB, (chartTM x).open_baseSet.mem_nhds hx] with y hy hye v
  rw [perp, ← (tan i y).starProjection_apply_eq_zero_iff, ContinuousLinearMap.comp_apply]
  obtain ⟨w,hw⟩ := (tan i y).starProjection_apply_mem v
  let u := (chartTM x).continuousLinearMapAt ℝ y w
  have he : A i x y u = (tan i y).starProjection v := by
    change D i y ((chartTM x).symmL ℝ y ((chartTM x).continuousLinearMapAt ℝ y w)) = _
    rwa [(chartTM x).symmL_continuousLinearMapAt hye]
  rw [← he]
  exact ⟨fun h => by rw [hy.2] at h; rw [h,map_zero], fun h => by rw [h,map_zero]⟩

lemma inChart {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hc : Closed M) {f : M → Y} {x : M} (h : ContMDiffAt M.model 𝓘(ℝ,Y) ∞ f x) :
    ContDiffAt ℝ ∞ (f ∘ (extChartAt M.model x).symm) (extChartAt M.model x x) := by
  let : BoundarylessManifold M.model M := ModelWithCorners.Boundaryless.of_boundary_eq_empty hc.2
  exact (contMDiffAt_iff.mp h).2.contDiffAt
    (range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint)

lemma derChart (hc : Closed M) (hi : Embedded i) (x : M) (v : IndexNormal.E M) :
    fderiv ℝ (i ∘ (extChartAt M.model x).symm) (extChartAt M.model x x) v = D i x v := by
  let : BoundarylessManifold M.model M := ModelWithCorners.Boundaryless.of_boundary_eq_empty hc.2
  have h : MDifferentiableAt M.model 𝓘(ℝ,V n) i x := hi.1.mdifferentiable (by simp) x
  unfold D mfderiv
  rw [ite_eq_left h, fderivWithin_of_mem_nhds
    (range_mem_nhds_isInteriorPoint (BoundarylessManifold.isInteriorPoint (x := x)))]
  rfl

def normalSet (i : M → V n) : Set (M × V n) := {p | p.2 ∈ perp i p.1}
def baseAdd (i : M → V n) (p : M × V n) := i p.1 + p.2

lemma baseAdd_cont (hi : Embedded i) : Continuous (baseAdd i) :=
  (hi.1.continuous.comp continuous_fst).add continuous_snd

def OpenAtNormal (i : M → V n) (p : M × V n) : Prop :=
  ∀ U ∈ 𝓝 p, baseAdd i '' (U ∩ normalSet i) ∈ 𝓝 (baseAdd i p)

set_option maxHeartbeats 1000000 in
theorem localNormal (hc : Closed M) (hi : Embedded i) (x : M) :
    ∃ U ∈ 𝓝 (x,(0 : V n)), InjOn (baseAdd i) (U ∩ normalSet i) ∧
      ∀ p ∈ U ∩ normalSet i, OpenAtNormal i p := by
  obtain ⟨B,hB,hker⟩ := normalEquation hi x
  let c := extChartAt M.model x
  have hl : c.symm (c x) = x := c.left_inv (mem_extChartAt_source _)
  have hin : ∀ v, B (c.symm (c x)) (fderiv ℝ (i ∘ c.symm) (c x) v) = 0 → v = 0 := by
    intro v hv
    rw [hl, derChart hc hi, hker.self_of_nhds] at hv
    have hz : D i x v = 0 :=
      Submodule.disjoint_def.mp (tan i x).isCompl_orthogonal.disjoint _ ⟨v,rfl⟩ hv
    exact hi.2.1 x (hz.trans (map_zero _).symm)
  obtain ⟨e,he,heq⟩ := augmented_local (inChart hc (hi.1 x)) (inChart hc hB) hin
  let j := fun y : V n => ((0 : IndexNormal.E M),y)
  let a := fun p : M × V n => (c p.1,p.2)
  let d := fun q : IndexNormal.E M × V n => (c.symm q.1,q.2)
  let s := d ∘ e.symm ∘ j
  have cj : Continuous j := continuous_const.prodMk continuous_id
  have hright : ∀ᶠ y in 𝓝 (i x), s y ∈ normalSet i ∧ baseAdd i (s y) = y ∧ ContinuousAt s y := by
    have h0 : e (c x,0) = j (i x) := by
      rw [heq]; change (B (c.symm (c x)) 0, i (c.symm (c x)) + 0) = (0,i x); rw [hl,map_zero,add_zero]
    have ht : j (i x) ∈ e.target := h0 ▸ e.map_source he
    have hs : e.symm (j (i x)) = (c x,0) := by rw [← h0,e.left_inv he]
    have ce : ContinuousAt (e.symm ∘ j) (i x) := (e.symm.continuousAt ht).comp cj.continuousAt
    have ct : ∀ᶠ y in 𝓝 (i x), (e.symm (j y)).1 ∈ c.target := by
      apply ce.fst.preimage_mem_nhds
      simp only [Function.comp_apply,hs]
      let : BoundarylessManifold M.model M := ModelWithCorners.Boundaryless.of_boundary_eq_empty hc.2
      exact mem_interior_iff_mem_nhds.mp (M.model.isInteriorPoint_iff.mp
        BoundarylessManifold.isInteriorPoint)
    have cb : Tendsto (fun y => c.symm (e.symm (j y)).1) (𝓝 (i x)) (𝓝 x) := by
      have t : Tendsto (fun y => (e.symm (j y)).1) (𝓝 (i x)) (𝓝 (c x)) := by
        simpa only [ContinuousAt,Function.comp_apply,hs] using ce.fst
      simpa only [hl] using! (show ContinuousAt c.symm (c x) from continuousAt_extChartAt_symm x).tendsto.comp t
    filter_upwards [cj.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ht),ct,
      cb.eventually hker] with y hy hty hk
    have eq := e.right_inv (show j y ∈ e.target from hy)
    rw [heq] at eq
    have cy : ContinuousAt (e.symm ∘ j) y := (e.symm.continuousAt hy).comp cj.continuousAt
    refine ⟨(hk _).mp (congrArg Prod.fst eq),congrArg Prod.snd eq,?_⟩
    exact ((continuousAt_extChartAt_symm'' hty).comp (f := fun y => (e.symm (j y)).1) cy.fst).prodMk cy.snd
  have hleft : ∀ᶠ p in 𝓝 (x,(0 : V n)), p ∈ normalSet i → s (baseAdd i p) = p := by
    have ca : ContinuousAt a (x,0) :=
      (((show ContinuousAt c x from continuousAt_extChartAt x)).comp (f := Prod.fst) continuousAt_fst).prodMk continuousAt_snd
    filter_upwards [ca.preimage_mem_nhds (e.open_source.mem_nhds he),
      continuousAt_fst.preimage_mem_nhds (extChartAt_source_mem_nhds (I := M.model) x),
      (continuousAt_fst.tendsto.eventually hker)] with p hp hc' hk hn
    have hlp : c.symm (c p.1) = p.1 := c.left_inv hc'
    have eq : e (a p) = j (baseAdd i p) := by
      rw [heq]
      change (B (c.symm (c p.1)) p.2,i (c.symm (c p.1)) + p.2) = (0,i p.1 + p.2)
      rw [hlp,(hk p.2).mpr hn]
    change d (e.symm (j (baseAdd i p))) = p
    rw [← eq,e.left_inv hp]
    exact Prod.ext hlp rfl
  obtain ⟨W,hW,ho,hx⟩ := mem_nhds_iff.mp hright
  have hw : baseAdd i (x,0) ∈ W := by simpa [baseAdd] using hx
  refine ⟨_, inter_mem hleft ((baseAdd_cont hi).continuousAt.preimage_mem_nhds
    (ho.mem_nhds hw)), ?_, ?_⟩
  · intro p hp q hq heq'
    exact (hp.1.1 hp.2).symm.trans ((congrArg s heq').trans (hq.1.1 hq.2))
  · intro p hp U hU
    have hs := hp.1.1 hp.2
    have hr := hW hp.1.2
    have hu : U ∈ 𝓝 (s (baseAdd i p)) := by rwa [hs]
    filter_upwards [ho.mem_nhds hp.1.2, hr.2.2.preimage_mem_nhds hu] with y hy hsy
    exact ⟨s y,⟨hsy,(hW hy).1⟩,(hW hy).2.1⟩

def BaseDomain (i : M → V n) (r : ℝ) := {p : M × V n | p ∈ normalSet i ∧ ‖p.2‖ < r}

theorem baseTube (hc : Closed M) (hi : Embedded i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ≤ ε,
      IsOpenEmbedding (fun p : BaseDomain i r => baseAdd i p.val) := by
  let : CompactSpace M := hc.1
  let a := fun z : (M × M) × Ambient n => (z.1.1,z.2.1)
  let b := fun z : (M × M) × Ambient n => (z.1.2,z.2.2)
  have ca : Continuous a := continuous_fst.fst.prodMk continuous_snd.fst
  have cb : Continuous b := continuous_fst.snd.prodMk continuous_snd.snd
  let D := {z | a z ∈ normalSet i → b z ∈ normalSet i →
    baseAdd i (a z) = baseAdd i (b z) → a z = b z ∧ OpenAtNormal i (a z)}
  have hD : (univ : Set (M × M)) ×ˢ ({0} : Set (Ambient n)) ⊆ interior D := by
    rintro ⟨⟨x,y⟩,w⟩ ⟨_,hw⟩
    change w = 0 at hw
    subst w
    apply mem_interior_iff_mem_nhds.mpr
    by_cases he : x = y
    · subst y
      obtain ⟨U,hU,hj,ho⟩ := localNormal hc hi x
      filter_upwards [ca.continuousAt.preimage_mem_nhds hU,
        cb.continuousAt.preimage_mem_nhds hU] with z ha hb h₁ h₂ h₃
      exact ⟨hj ⟨ha,h₁⟩ ⟨hb,h₂⟩ h₃,ho _ ⟨ha,h₁⟩⟩
    · have hn : baseAdd i (x,0) ≠ baseAdd i (y,0) := by
        simpa only [baseAdd,add_zero] using hi.2.2.injective.ne he
      have hop := isOpen_ne_fun ((baseAdd_cont hi).comp ca) ((baseAdd_cont hi).comp cb)
      filter_upwards [hop.mem_nhds hn] with z hz _ _ heq
      exact False.elim (hz heq)
  obtain ⟨U,W,_,ho,hu,hw,sub⟩ := generalized_tube_lemma
    isCompact_univ isCompact_singleton isOpen_interior hD
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp ho _ (hw (mem_singleton _))
  refine ⟨ε,hε,?_⟩
  intro r hr
  have uniq (p q : BaseDomain i r) (he : baseAdd i p.val = baseAdd i q.val) :
      p.val = q.val ∧ OpenAtNormal i p.val := by
    have ht : (p.val.2,q.val.2) ∈ W := by
      apply hs
      rw [Metric.mem_ball,dist_zero_right]
      exact max_lt (p.property.2.trans_le hr) (q.property.2.trans_le hr)
    have hh : ((p.val.1,q.val.1),p.val.2,q.val.2) ∈ D :=
      interior_subset (sub ⟨hu (mem_univ _),ht⟩)
    exact hh p.property.1 q.property.1 he
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((baseAdd_cont hi).comp continuous_subtype_val)
    (fun p q he => Subtype.ext (uniq p q he).1) ?_
  intro S hS
  obtain ⟨T,hT,rfl⟩ := isOpen_induced_iff.mp hS
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p,hp,rfl⟩
  have h := (uniq p p rfl).2 (T ∩ {z : M × V n | ‖z.2‖ < r})
    (inter_mem (hT.mem_nhds hp) ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds p.property.2))
  refine mem_of_superset h ?_
  rintro _ ⟨q,⟨⟨hq,hrq⟩,hn⟩,rfl⟩
  exact ⟨⟨q,hn,hrq⟩,hq,rfl⟩

abbrev TotalN (i : M → V n) :=
  {p : TM M × Ambient n // p.2.1 ∈ perp i p.1.1 ∧ p.2.2 ∈ perp i p.1.1}

def normalPair (p : TotalN i) : NN i p.val.1.1 :=
  (⟨_,p.property.1⟩,⟨_,p.property.2⟩)

def place (C : TM M → EndV n) (p : TotalN i) : Ambient n :=
  coords i C p.val.1 (normalPair p)

theorem place_cont (hi : Embedded i) {C : TM M → EndV n} (hC : Splitting i C) :
    Continuous (place (i := i) C) := by
  have c : Continuous (fun p : TotalN i => p.val.1) := continuous_subtype_val.fst
  have d : Continuous (fun p : TotalN i => p.val.2) := continuous_subtype_val.snd
  exact ((smooth_di hi).continuous.comp c).add (d.fst.prodMk
    (d.snd.add (((correction_cont hi hC).comp c).clm_apply d.fst)))

def tangentPart (i : M → V n) (x : M) (w : V n) : TM M :=
  ⟨x, Classical.choose ((tan i x).starProjection_apply_mem w : (tan i x).starProjection w ∈
    LinearMap.range (D i x))⟩

lemma tangentPart_di (x : M) (w : V n) :
    (di i (tangentPart i x w)).2 = (tan i x).starProjection w :=
  Classical.choose_spec ((tan i x).starProjection_apply_mem w : (tan i x).starProjection w ∈
    LinearMap.range (D i x))

theorem tangentPart_cont (hc : Closed M) (hi : Embedded i) :
    Continuous (Function.uncurry (tangentPart i)) := by
  apply (closedEmbedding hc hi).isEmbedding.continuous_iff.mpr
  exact ((hi.1.continuous.comp continuous_fst).prodMk
    (((projection_cont hi).comp continuous_fst).clm_apply continuous_snd)).congr
      fun p => Prod.ext rfl (tangentPart_di p.1 p.2).symm

def separate (C : TM M → EndV n) (p : TotalN i) : normalSet i × V n :=
  (⟨(p.val.1.1,p.val.2.1),p.property.1⟩,(place C p).2)

def assemble (C : TM M → EndV n) (p : normalSet i × V n) : TotalN i :=
  let z := tangentPart i p.1.val.1 p.2
  ⟨(z,p.1.val.2,p.2 - (tan i p.1.val.1).starProjection p.2 - correction i C z p.1.val.2),
    p.1.property, (perp i p.1.val.1).sub_mem (Submodule.sub_starProjection_mem_orthogonal _)
      ((perp i p.1.val.1).starProjection_apply_mem _)⟩

theorem separate_assemble (C : TM M → EndV n) (p : normalSet i × V n) :
    separate C (assemble C p) = p := by
  refine Prod.ext rfl ?_
  let z := tangentPart i p.1.val.1 p.2
  change (di i z).2 + (p.2 - (tan i p.1.val.1).starProjection p.2 -
    correction i C z p.1.val.2 + correction i C z p.1.val.2) = p.2
  rw [sub_add_cancel,show (di i z).2 = _ from tangentPart_di p.1.val.1 p.2]
  abel

theorem separate_inj (hi : Embedded i) (C : TM M → EndV n) :
    Function.Injective (separate (i := i) C) := by
  intro p q h
  have e : (p.val.1.1,p.val.2.1) = (q.val.1.1,q.val.2.1) :=
    congrArg (fun a : normalSet i × V n => a.1.val) h
  have he : place C p = place C q := Prod.ext (congrArg (baseAdd i) e) (congrArg (fun a : normalSet i × V n => a.2) h)
  have r := coords_unique hi C (normalPair p) (normalPair q) (congrArg Prod.fst e) he
  exact Subtype.ext (Prod.ext r.1 r.2)

def separateHomeo (hc : Closed M) (hi : Embedded i) {C : TM M → EndV n}
    (hC : Splitting i C) : TotalN i ≃ₜ normalSet i × V n where
  toFun := separate C
  invFun := assemble C
  left_inv p := separate_inj hi C (separate_assemble C _)
  right_inv := separate_assemble C
  continuous_toFun := by
    have cb : Continuous (fun z : TM M => z.1) :=
      hi.2.2.continuous_iff.mpr (smooth_di hi).continuous.fst
    exact (((cb.comp continuous_subtype_val.fst).prodMk continuous_subtype_val.snd.fst).subtype_mk
      _).prodMk (place_cont hi hC).snd
  continuous_invFun := by
    have cb : Continuous (fun p : normalSet i × V n => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have cz := (tangentPart_cont hc hi).comp (cb.fst.prodMk continuous_snd)
    exact (cz.prodMk (cb.snd.prodMk
      ((continuous_snd.sub (((projection_cont hi).comp cb.fst).clm_apply continuous_snd)).sub
        (((correction_cont hi hC).comp cz).clm_apply cb.snd)))).subtype_mk _

theorem open_of_embedding_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : X → Y) {g : Y → Z} (hg : IsEmbedding g)
    (h : IsOpenEmbedding (g ∘ f)) : IsOpenEmbedding f := by
  refine ⟨.of_comp (hg.continuous_iff.mpr h.continuous) hg.continuous h.isEmbedding, ?_⟩
  have ho := h.isOpen_range.preimage hg.continuous
  rw [range_comp] at ho
  simpa only [Set.preimage_image_eq _ hg.injective] using ho

theorem place_open (hc : Closed M) (hi : Embedded i) {C : TM M → EndV n}
    (hC : Splitting i C) {r : ℝ}
    (ht : IsOpenEmbedding (fun p : BaseDomain i r => baseAdd i p.val))
    {X : Type} [TopologicalSpace X] {f : X → TotalN i}
    (hf : IsOpenEmbedding f) (hr : ∀ x, ‖(f x).val.2.1‖ < r) :
    IsOpenEmbedding (place C ∘ f) := by
  let l : X → BaseDomain i r × V n := fun x =>
    (⟨((f x).val.1.1,(f x).val.2.1),(f x).property.1,hr x⟩,(place C (f x)).2)
  let j : BaseDomain i r → normalSet i := fun p => ⟨p.val,p.property.1⟩
  have hj : IsEmbedding j := .of_comp (continuous_subtype_val.subtype_mk _)
    continuous_subtype_val IsEmbedding.subtypeVal
  have hl : IsOpenEmbedding l := open_of_embedding_comp l (hj.prodMap IsEmbedding.id)
    ((separateHomeo hc hi hC).isOpenEmbedding.comp hf)
  exact (ht.prodMap IsOpenEmbedding.id).comp hl

abbrev CV (n : ℕ) := Pencil.Std n

def splitC (n : ℕ) : CV n ≃ₗ[ℝ] Ambient n where
  toFun z := (WithLp.toLp 2 (fun j => (z j).re), WithLp.toLp 2 (fun j => (z j).im))
  invFun p j := (p.1 j : ℂ) + Complex.I * (p.2 j : ℂ)
  left_inv z := by funext j; change (↑(z j).re + Complex.I * ↑(z j).im : ℂ) = z j; rw [mul_comm,Complex.re_add_im]
  right_inv p := by ext j <;> simp
  map_add' := by intros; ext j <;> simp
  map_smul' := by intros; ext j <;> simp

lemma splitC_mul (a : ℂ) (v : CV n) :
    splitC n (a • v) =
      (a.re • (splitC n v).1 - a.im • (splitC n v).2,
       a.re • (splitC n v).2 + a.im • (splitC n v).1) := by
  ext j <;> simp [splitC,Complex.mul_re,Complex.mul_im]

def complexify (P : EndV n) : Pencil.Op n :=
  LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := CV n) (F' := CV n)
    { toFun := fun v => (splitC n).symm (P (splitC n v).1,P (splitC n v).2)
      map_add' := by
        intro u v
        apply (splitC n).injective
        simp
      map_smul' := by
        intro a v
        apply (splitC n).injective
        simp only [RingHom.id_apply, splitC_mul, LinearEquiv.apply_symm_apply,
          map_add,map_sub,map_smul] }

lemma complexify_split (P : EndV n) (v : CV n) :
    splitC n (complexify P v) = (P (splitC n v).1,P (splitC n v).2) :=
  (splitC n).apply_symm_apply _

lemma complexify_cont : Continuous (complexify (n := n)) := by
  apply continuous_clm_apply.mpr
  intro v
  have c (v : V n) : Continuous (fun P : EndV n => P v) := continuous_id.clm_apply continuous_const
  exact (splitC n).symm.toContinuousLinearEquiv.continuous.comp
    ((c (splitC n v).1).prodMk (c (splitC n v).2))

variable {X : Type} [TopologicalSpace X]

def doubleProjection (hi : Embedded i) (a : C(X,M)) : Pencil.ProjectionData X n where
  A x := complexify (perp i (a x)).starProjection
  cont := complexify_cont.comp ((perp_cont hi).comp a.continuous)
  idem x := by
    ext v : 1
    let P := (perp i (a x)).starProjection
    change complexify P (complexify P v) = complexify P v
    apply (splitC n).injective
    rw [complexify_split,complexify_split]
    exact Prod.ext (Submodule.starProjection_eq_self_iff.mpr
      ((perp i (a x)).starProjection_apply_mem _))
      (Submodule.starProjection_eq_self_iff.mpr ((perp i (a x)).starProjection_apply_mem _))

structure Realization (i : M → V n) (a : C(X,M)) where
  bundle : PlaneBundle ℂ X
  embedding : Pencil.Embedding bundle n
  realizes : ∀ x v, embedding.i x (embedding.r x v) = complexify (perp i (a x)).starProjection v

def realize (hi : Embedded i) (a : C(X,M)) : Realization i a where
  bundle := (doubleProjection hi a).bundle
  embedding := (doubleProjection hi a).embedding
  realizes := (doubleProjection hi a).realizes

section Double
variable {a : C(X,M)} (R : Realization i a)

def readFiber (x : X) : R.bundle.Fiber x →ₗ[ℝ] Ambient n :=
  (splitC n).toLinearMap.comp ((R.embedding.i x).restrictScalars ℝ)

lemma read_write (x : X) (p : Ambient n) :
    readFiber R x (R.embedding.r x ((splitC n).symm p)) =
      ((perp i (a x)).starProjection p.1,(perp i (a x)).starProjection p.2) := by
  change splitC n (R.embedding.i x (R.embedding.r x _)) = _
  rw [R.realizes]
  exact (complexify_split _ _).trans (by rw [LinearEquiv.apply_symm_apply])

lemma read_mem (x : X) (v : R.bundle.Fiber x) :
    (readFiber R x v).1 ∈ perp i (a x) ∧ (readFiber R x v).2 ∈ perp i (a x) := by
  have he := read_write R x (readFiber R x v)
  have hh : (splitC n).symm (readFiber R x v) = R.embedding.i x v := (splitC n).symm_apply_apply _
  rw [hh,R.embedding.left] at he
  exact ⟨Submodule.starProjection_eq_self_iff.mp (congrArg Prod.fst he.symm),
    Submodule.starProjection_eq_self_iff.mp (congrArg Prod.snd he.symm)⟩

def readEquiv (x : X) : R.bundle.Fiber x ≃ₗ[ℝ] NN i (a x) where
  toFun v := (⟨_,(read_mem R x v).1⟩,⟨_,(read_mem R x v).2⟩)
  invFun p := R.embedding.r x ((splitC n).symm (p.1.val,p.2.val))
  left_inv v := by
    change R.embedding.r x ((splitC n).symm (splitC n (R.embedding.i x v))) = v
    rw [LinearEquiv.symm_apply_apply,R.embedding.left]
  right_inv p := by
    have h := read_write R x (p.1.val,p.2.val)
    rw [Submodule.starProjection_eq_self_iff.mpr p.1.property,
        Submodule.starProjection_eq_self_iff.mpr p.2.property] at h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  map_add' u v := by
    have h := map_add (readFiber R x) u v
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  map_smul' t v := by
    have h := map_smul (readFiber R x) t v
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

lemma read_rot (x : X) (v : R.bundle.Fiber x) :
    readEquiv R x (Complex.I • v) = rot (readEquiv R x v) := by
  have h : readFiber R x (Complex.I • v) = rot (readFiber R x v) := by
    change splitC n (R.embedding.i x (Complex.I • v)) = rot (splitC n (R.embedding.i x v))
    rw [map_smul,splitC_mul]
    simp [rot]
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
end Double

instance normalAction : MulAction ℝ (TotalN i) where
  smul t p := ⟨(p.val.1,t • p.val.2), (perp i _).smul_mem t p.property.1,
    (perp i _).smul_mem t p.property.2⟩
  one_smul p := Subtype.ext (Prod.ext rfl (one_smul ℝ p.val.2))
  mul_smul a b p := Subtype.ext (Prod.ext rfl (mul_smul a b p.val.2))

instance normalContinuous : ContinuousSMul ℝ (TotalN i) where
  continuous_smul := by
    have c : Continuous (fun p : ℝ × TotalN i => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact (c.fst.prodMk (continuous_fst.smul c.snd)).subtype_mk _

def smallGauge (i : M → V n) {r : ℝ} (hr : 0 < r) : Gauge (TotalN i) where
  r p := ‖p.val.2‖ / r
  cont := continuous_subtype_val.snd.norm.div_const _
  nn p := div_nonneg (norm_nonneg _) hr.le
  hom t ht p := by
    change ‖t • p.val.2‖ / r = _
    rw [norm_smul, Real.norm_of_nonneg ht,mul_div_assoc]

lemma small_lt {r : ℝ} (hr : 0 < r) (p : (smallGauge i hr).Ball) :
    ‖p.val.val.2‖ < r := by
  simpa only [one_mul] using (div_lt_iff₀ hr).mp p.property

def diskFoot (hc : Closed M) (hi : Embedded i) : C((diskPair hc hi).space,M) where
  toFun x := x.val.1
  continuous_toFun := by
    have hb : Continuous (fun z : TM M => z.1) :=
      hi.2.2.continuous_iff.mpr (smooth_di hi).continuous.fst
    exact hb.comp continuous_subtype_val

open ThomIsoSpec
lemma put_cont {Y : Type} [TopologicalSpace Y] {F : PlaneBundle ℂ X}
    (J : Pencil.Embedding F n) {b : Y → X} {v : Y → CV n}
    (hb : Continuous b) (hv : Continuous v) :
    Continuous (fun y => F.point (b y) (J.r (b y) (v y))) :=
  J.cr.comp (hb.prodMk hv)

section Realize
set_option maxHeartbeats 450000
variable {hc : Closed M} {hi : Embedded i} (R : Realization i (diskFoot hc hi))
local notation "inc" => diskIncl hc hi

def writeN (p : TotalN i) : R.bundle.Total :=
  R.bundle.point (inc p.val.1) (R.embedding.r (inc p.val.1) ((splitC n).symm p.val.2))

lemma write_cont : Continuous (writeN R) := by
  have hb : Continuous (fun p : TotalN i => inc p.val.1) :=
    (diskIncl_open hc hi).continuous.comp continuous_subtype_val.fst
  have hv : Continuous (fun p : TotalN i => (splitC n).symm p.val.2) :=
    (splitC n).symm.toContinuousLinearEquiv.continuous.comp continuous_subtype_val.snd
  exact put_cont (F := R.bundle) R.embedding hb hv

lemma write_scale (p : TotalN i) (t : ℝ) :
    writeN R (t • p) = KoszulSpec.scale R.bundle t (writeN R p) := by
  change R.bundle.point (inc p.val.1) (R.embedding.r _ ((splitC n).symm (t • p.val.2))) =
    R.bundle.point (inc p.val.1) ((t : ℂ) • R.embedding.r _ ((splitC n).symm p.val.2))
  rw [map_smul, ← Complex.coe_smul, map_smul]

def hermGauge (g : R.bundle.Metric) : Gauge (TotalN i) where
  r p := Real.sqrt (Thom.normSq R.bundle g (writeN R p))
  cont := ((Koszul.norm_cont R.bundle g).comp (write_cont R)).sqrt
  nn _ := Real.sqrt_nonneg _
  hom t ht p := by
    rw [write_scale,Koszul.norm_scale,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht]

variable {R} {g : R.bundle.Metric} (A : Data (diskPair hc hi) R.bundle g)

def readN (u : Inside (relative A)) : TotalN i :=
  let p := u.val.val
  let x := R.bundle.proj p
  ⟨(unpack i x.val,readFiber R x (R.bundle.vector p)),read_mem R x (R.bundle.vector p)⟩

lemma read_cont : Continuous (readN A) := by
  have cp : Continuous (fun u : Inside (relative A) => (u.val.val : R.bundle.Total)) :=
    continuous_subtype_val.comp continuous_subtype_val
  let b : Inside (relative A) → Inside (diskPair hc hi) := fun u =>
    ⟨R.bundle.proj u.val.val,fun h => u.property (.inr h)⟩
  have cb : Continuous b := ((Transport.proj_cont R.bundle).comp cp).subtype_mk _
  exact (((diskHomeo hc hi).symm.continuous.comp cb).prodMk
    ((splitC n).toContinuousLinearEquiv.continuous.comp
      (R.embedding.ci.comp cp))).subtype_mk _

lemma read_point (u : Inside (relative A)) (z : TM M) (v : R.bundle.Fiber (inc z))
    (h : u.val.val = R.bundle.point (inc z) v) :
    (readN A u).val = (z,readFiber R (inc z) v) := by
  change (unpack i (R.bundle.proj u.val.val).val,
    readFiber R (R.bundle.proj u.val.val) (R.bundle.vector u.val.val)) = _
  rw [h]
  exact Prod.ext (unpack_pack i z) rfl

lemma exists_point (u : Inside (relative A)) :
    ∃ (z : TM M) (v : R.bundle.Fiber (inc z)), u.val.val = R.bundle.point (inc z) v := by
  have hx : R.bundle.proj u.val.val ∈ range (inc) := by
    rw [diskIncl_range]
    exact fun h => u.property (.inr h)
  obtain ⟨z,hz⟩ := hx
  refine ⟨z,?_⟩
  rw [hz]
  exact ⟨_,(Transport.point_vector R.bundle u.val.val).symm⟩

lemma write_read (u : Inside (relative A)) :
    writeN R (readN A u) = u.val.val := by
  obtain ⟨z,v,h⟩ := exists_point A u
  let p : TotalN i := ⟨(z,readFiber R (inc z) v),read_mem R (inc z) v⟩
  have he : readN A u = p := Subtype.ext (read_point A u z v h)
  refine (congrArg (writeN R) he).trans (Eq.trans ?_ h.symm)
  refine congrArg (R.bundle.point (inc z)) (show R.embedding.r (inc z) ((splitC n).symm (readFiber R (inc z) v)) = v from ?_)
  change R.embedding.r (inc z) ((splitC n).symm (splitC n (R.embedding.i (inc z) v))) = v
  rw [LinearEquiv.symm_apply_apply,R.embedding.left]

lemma gauge_lt (p : TotalN i) :
    (hermGauge R g).r p < 1 ↔ Thom.normSq R.bundle g (writeN R p) < 1 := by
  change Real.sqrt _ < 1 ↔ _
  rw [Real.sqrt_lt' zero_lt_one,one_pow]

def readBall (u : Inside (relative A)) : (hermGauge R g).Ball :=
  ⟨readN A u, by
    rw [gauge_lt, write_read]
    exact lt_of_le_of_ne u.val.property (fun h => u.property (.inl h))⟩

def writeBall (p : (hermGauge R g).Ball) : Inside (relative A) :=
  let h := (gauge_lt p.val).mp p.property
  ⟨⟨writeN R p.val,h.le⟩,fun e => e.elim h.ne ((diskHomeo hc hi p.val.val.1).property)⟩

lemma read_write_ball (p : (hermGauge R g).Ball) :
    readBall A (writeBall A p) = p := by
  apply Subtype.ext
  apply Subtype.ext
  change (readN A (writeBall A p)).val = p.val.val
  rw [read_point A _ p.val.val.1
    (R.embedding.r (inc p.val.val.1) ((splitC n).symm p.val.val.2)) rfl]
  refine Prod.ext rfl ?_
  exact (read_write R (inc p.val.val.1) p.val.val.2).trans
    (Prod.ext (Submodule.starProjection_eq_self_iff.mpr p.val.property.1)
      (Submodule.starProjection_eq_self_iff.mpr p.val.property.2))

def normalHomeo : Inside (relative A) ≃ₜ (hermGauge R g).Ball where
  toFun := readBall A
  invFun := writeBall A
  left_inv u := Subtype.ext (Subtype.ext (write_read A u))
  right_inv := read_write_ball A
  continuous_toFun := (read_cont A).subtype_mk _
  continuous_invFun := (((write_cont R).comp continuous_subtype_val).subtype_mk _).subtype_mk _

open scoped unitInterval
variable {C : TM M → EndV n}

def displacement (C : TM M → EndV n) (p : TotalN i) :=
  lift i C p.val.1 (normalPair p)

lemma disp_cont (hi : Embedded i) (hC : Splitting i C) :
    Continuous (displacement (i := i) C) := by
  have d : Continuous (fun p : TotalN i => p.val.2) := continuous_subtype_val.snd
  exact d.fst.prodMk (d.snd.add (((correction_cont hi hC).comp
    continuous_subtype_val.fst).clm_apply d.fst))

lemma place_scale (C : TM M → EndV n) (t : ℝ) (p : TotalN i) :
    place C (t • p) = di i p.val.1 + t • displacement C p := by
  change di i p.val.1 + lift i C p.val.1 (t • normalPair p) = _
  rw [map_smul]; rfl

def fiberPoint (z : TM M) (v : R.bundle.Fiber (inc z)) : TotalN i :=
  ⟨(z,readFiber R (inc z) v), read_mem R (inc z) v⟩

lemma read_scaled (z : TM M) (v : R.bundle.Fiber (inc z))
    (u w : Inside (relative A)) (t : I)
    (hu : u.val.val = R.bundle.point (inc z) v)
    (hw : w.val.val = R.bundle.point (inc z) ((t.val : ℂ) • v)) :
    readN A w = t.val • readN A u := by
  apply Subtype.ext
  change (readN A w).val = ((readN A u).val.1, t.val • (readN A u).val.2)
  rw [read_point A w _ _ hw, read_point A u _ _ hu]
  refine Prod.ext rfl ?_
  change readFiber R (inc z) ((t.val : ℂ) • v) = t.val • readFiber R (inc z) v
  exact map_smul (readFiber R (inc z)) t.val v

section Directions
variable (R)
def normalDir (C : TM M → EndV n) (z : TM M) :
    R.bundle.Fiber (inc z) →ₗ[ℝ] Ambient n :=
  (lift i C z).comp (readEquiv R (inc z)).toLinearMap

lemma normalDir_bij (C : TM M → EndV n) (z : TM M) :
    Function.Bijective (fun v => shear i C z (normalDir R C z v)) :=
  (shear_bijective C z).comp (readEquiv R (inc z)).bijective

lemma normalDir_complex (C : TM M → EndV n) (z : TM M)
    (v : R.bundle.Fiber (inc z)) :
    shear i C z (normalDir R C z (Complex.I • v)) =
      rot (shear i C z (normalDir R C z v)) := by
  change shear i C z (lift i C z (readEquiv R (inc z) (Complex.I • v))) = _
  rw [read_rot]
  exact shear_complex C z _
end Directions

variable (S : Gauge (TotalN i))

def rawTube (u : Inside (relative A)) : TotalN i :=
  (Gauge.homeo (hermGauge R g) S (normalHomeo A u)).val

theorem raw_open : IsOpenEmbedding (rawTube A S) :=
  (isOpen_lt S.cont (continuous_const (y := (1 : ℝ)))).isOpenEmbedding_subtypeVal.comp
    ((Gauge.homeo (hermGauge R g) S).isOpenEmbedding.comp (normalHomeo A).isOpenEmbedding)

def expanded (t : I) (u : Inside (relative A)) : TotalN i :=
  Gauge.scaled (hermGauge R g) S (normalHomeo A u) t

theorem expanded_cont : Continuous (Function.uncurry (expanded A S)) :=
  (Gauge.continuous_scaled (hermGauge R g) S).comp
    (continuous_fst.prodMk ((normalHomeo A).continuous.comp continuous_snd))

lemma expanded_zero (u : Inside (relative A)) : expanded A S 0 u = readN A u :=
  Gauge.scaled_zero _ _ _

lemma expanded_base (t : I) (u : Inside (relative A)) :
    (expanded A S t u).val.1 = (readN A u).val.1 := rfl

lemma raw_base (u : Inside (relative A)) :
    (rawTube A S u).val.1 = (readN A u).val.1 := rfl

def makeTube (hC : Splitting i C)
    (ht : IsOpenEmbedding (place C ∘ rawTube A S)) : Tube i C where
  P := diskPair hc hi
  j := inc
  opened := diskIncl_open hc hi
  image := diskIncl_range hc hi
  E := R.bundle
  g := g
  A := A
  k := place C ∘ rawTube A S
  tube := ht
  L := normalDir R C
  normal := normalDir_bij R C
  complex := normalDir_complex R C
  expansion := by
    refine ⟨⟨displacement C ∘ Function.uncurry (expanded A S),
      (disp_cont hi hC).comp (expanded_cont A S)⟩,?_⟩
    intro z v u hu
    constructor
    · change displacement C (expanded A S 0 u) = _
      have he : readN A u = fiberPoint z v := Subtype.ext (read_point A u z v hu)
      rw [expanded_zero,he]
      rfl
    · intro t w hw
      have he : rawTube A S w = t.val • expanded A S t u :=
        Gauge.expansion _ _ t (normalHomeo A u) (normalHomeo A w)
          (read_scaled A z v u w t hu hw)
      change place C (rawTube A S w) = di i z + t.val • displacement C (expanded A S t u)
      rw [he,place_scale,expanded_base,read_point A u z v hu]

lemma makeTube_disk (hC : Splitting i C) (ht : IsOpenEmbedding (place C ∘ rawTube A S)) :
    DiskBase (makeTube A S hC ht) :=
  ⟨Homeomorph.refl _,fun _ => rfl, fun _ => Iff.rfl⟩

lemma makeTube_thin (hC : Splitting i C) (ht : IsOpenEmbedding (place C ∘ rawTube A S))
    {K : Set (TM M)} {U : Set (Ambient n)}
    (h : ∀ p : S.Ball, p.val.val.1 ∈ K → place C p.val ∈ U) :
    Thin (makeTube A S hC ht) K U := by
  intro u hu
  change Inside (relative A) at u
  obtain ⟨z,hz,he⟩ := hu
  apply h (Gauge.homeo (hermGauge R g) S (normalHomeo A u))
  change (rawTube A S u).val.1 ∈ K
  obtain ⟨y,v,hy⟩ := exists_point A u
  rw [raw_base,read_point A u y v hy]
  change inc z = R.bundle.proj u.val.val at he
  rw [hy] at he
  have eq : z = y := (diskIncl_open hc hi).injective he
  exact eq ▸ hz

end Realize

set_option maxHeartbeats 1400000 in
theorem tubes : DirectImageSpec.Tubes := by
  intro M n i hc hi C hC K hK U hU hKU
  obtain ⟨ε,hε,hb⟩ := baseTube hc hi
  obtain ⟨δ,hδ,hd⟩ := thin_coords hi hC hK hU hKU
  let r := min ε δ
  have hr : 0 < r := lt_min hε hδ
  let S := smallGauge i hr
  let R := realize hi (diskFoot hc hi)
  let F := R.bundle
  let : T2Space (diskPair hc hi).space := (diskPair hc hi).haus
  let : CompactSpace (diskPair hc hi).space := (diskPair hc hi).compact
  obtain ⟨_,g,_⟩ := Complement.compact F
  obtain ⟨c,t,b,⟨m⟩,_⟩ := Koszul.bundle F g
  let A : Data (diskPair hc hi) F g := ⟨c,t,b,m⟩
  have ht : IsOpenEmbedding (place C ∘ rawTube A S) := by
    apply place_open hc hi hC (hb r (min_le_left _ _)) (raw_open A S)
    intro x
    let p := Gauge.homeo (hermGauge R g) S (normalHomeo A x)
    exact (norm_fst_le p.val.val.2).trans_lt (small_lt hr p)
  refine ⟨makeTube A S hC ht,makeTube_disk A S hC ht,makeTube_thin A S hC ht ?_⟩
  intro p hp
  exact hd p.val.val.1 hp (normalPair p.val) ((small_lt hr p).trans_le (min_le_right _ _))

end IndexGeometry.TOP05.DirectImageTubes
