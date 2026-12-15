import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApMaurerCartan
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApVectorFields

open Filter Function Set VectorField
open scoped Manifold ContDiff Topology

namespace OrdinaryV89.ApMaurerCartan

noncomputable section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G]

local notation "𝓘G" => 𝓘(ℝ, E)
local notation "P" => (ℝ × ℝ)
local notation "J" => 𝓘(ℝ, P)
local notation "𝔤" => GroupLieAlgebra 𝓘G G

abbrev leftVelocity (z : P → G) (v : P) (p : P) : 𝔤 :=
  ApMaurerCartanSpec.leftVelocity z v p

variable [LieGroup 𝓘(ℝ, E) ∞ G]

private lemma smooth_chart_inverse {x : G} {y : E}
    (hy : y ∈ (extChartAt 𝓘G x).target) :
    ContMDiffAt 𝓘G 𝓘G ∞ (extChartAt 𝓘G x).symm y := by
  simpa [modelWithCornersSelf_coe, contMDiffWithinAt_univ] using
    (contMDiffWithinAt_extChartAt_symm_range (n := ∞) x hy)

private def chartDifference (x : G) (q : E × E) : E :=
  extChartAt 𝓘G (1 : G) (((extChartAt 𝓘G x).symm q.1)⁻¹ * (extChartAt 𝓘G x).symm q.2)

private def chartForm (x : G) (y : E) : E →L[ℝ] E :=
  (fderiv ℝ (chartDifference x) (y, y)).comp (ContinuousLinearMap.inr ℝ E E)

private lemma smooth_chartDifference {x : G} {y : E} (hy : y ∈ (extChartAt 𝓘G x).target) :
    ContDiffAt ℝ ∞ (chartDifference x) (y, y) := by
  have h := smooth_chart_inverse hy
  have hm : ContMDiffAt ((𝓘G).prod 𝓘G) 𝓘G ∞
      (fun q : E × E ↦ ((extChartAt 𝓘G x).symm q.1)⁻¹ * (extChartAt 𝓘G x).symm q.2)
      (y, y) := ((h.comp (y, y) contMDiffAt_fst).inv).mul (h.comp (y, y) contMDiffAt_snd)
  have hc : ContMDiffAt 𝓘G 𝓘G ∞ (extChartAt 𝓘G (1 : G))
      (((extChartAt 𝓘G x).symm y)⁻¹ * (extChartAt 𝓘G x).symm y) := by
    rw [inv_mul_cancel]
    exact contMDiffAt_extChartAt
  have hh : ContMDiffAt ((𝓘G).prod 𝓘G) 𝓘G ∞ (chartDifference x) (y, y) := hc.comp (y, y) hm
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
  exact hh.contDiffAt

private lemma differentiable_chartForm (x : G) :
    DifferentiableAt ℝ (chartForm x) (extChartAt 𝓘G x x) := by
  have h := smooth_chartDifference (mem_extChartAt_target (I := 𝓘G) x)
  have hdiag : ContDiffAt ℝ ∞ (fun y : E ↦ (y, y)) (extChartAt 𝓘G x x) := by fun_prop
  have hD : ContDiffAt ℝ ∞ (fun y : E ↦ fderiv ℝ (chartDifference x) (y, y))
      (extChartAt 𝓘G x x) := (h.fderiv_right (m := ∞) (by simp)).comp (f := fun y : E ↦ (y, y)) _ hdiag
  exact (hD.differentiableAt (by simp)).clm_comp (differentiableAt_const _)

set_option backward.isDefEq.respectTransparency false in
private lemma chartForm_eq {x : G} {y : E} (hy : y ∈ (extChartAt 𝓘G x).target) :
    chartForm x y = (ApVectorFields.leftTrivialization ((extChartAt 𝓘G x).symm y)).comp
      (mfderiv 𝓘G 𝓘G (extChartAt 𝓘G x).symm y) := by
  let c := extChartAt 𝓘G x
  let c₁ := extChartAt 𝓘G (1 : G)
  let l : G → G := fun g ↦ (c.symm y)⁻¹ * g
  have hs : MDifferentiableAt 𝓘G 𝓘G c.symm y :=
    (smooth_chart_inverse hy).mdifferentiableAt (by simp)
  have hl : MDifferentiableAt 𝓘G 𝓘G l (c.symm y) := by
    apply ContMDiffAt.mdifferentiableAt (n := ∞) _ (by simp)
    exact contMDiffAt_const.mul contMDiffAt_id
  have hly : l (c.symm y) = 1 := inv_mul_cancel _
  have hc : MDifferentiableAt 𝓘G 𝓘G c₁ (l (c.symm y)) := by
    rw [hly]
    exact contMDiffAt_extChartAt.mdifferentiableAt (n := ∞) (by simp)
  have hslice : fderiv ℝ (fun w : E ↦ chartDifference x (y, w)) y = chartForm x y := by
    have h := ((smooth_chartDifference hy).differentiableAt (by simp)).hasFDerivAt.comp y
      ((hasFDerivAt_const y y).prodMk (hasFDerivAt_id y))
    exact h.fderiv
  have he : mfderiv 𝓘G 𝓘G (fun w : E ↦ chartDifference x (y, w)) y =
      fderiv ℝ (fun w : E ↦ chartDifference x (y, w)) y := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [← hslice, ← he]
  change mfderiv 𝓘G 𝓘G ((c₁ ∘ l) ∘ c.symm) y = _
  rw [mfderiv_comp y (hc.comp _ hl) hs, mfderiv_comp (c.symm y) hc hl,
    hly, mfderiv_extChartAt_self, ContinuousLinearMap.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma chartForm_on_frame [FiniteDimensional ℝ E] (x : G) (a b : 𝔤) :
    let y := extChartAt 𝓘G x x
    fderiv ℝ (chartForm x) y (mulInvariantVectorField a x) (mulInvariantVectorField b x) -
      fderiv ℝ (chartForm x) y (mulInvariantVectorField b x) (mulInvariantVectorField a x) =
        -⁅a, b⁆ := by
  dsimp only
  let c := extChartAt 𝓘G x
  let y := c x
  let V (v : 𝔤) : E → E := mpullback 𝓘G 𝓘G c.symm (mulInvariantVectorField v)
  have hr : range (𝓘G : E → E) = univ := by simp [modelWithCornersSelf_coe]
  have inv_deriv (w : E) (hw : w ∈ c.target) :
      (mfderiv 𝓘G 𝓘G c.symm w).IsInvertible := by
    rw [← mfderivWithin_univ, ← hr]
    exact isInvertible_mfderivWithin_extChartAt_symm hw
  have frame_at (v : 𝔤) : V v y = mulInvariantVectorField v x := by
    change (mfderiv 𝓘G 𝓘G c.symm (c x)).inverse (mulInvariantVectorField v (c.symm (c x))) = _
    rw [c.left_inv (mem_extChartAt_source x), ← mfderivWithin_univ, ← hr]
    exact mfderivWithin_extChartAt_symm_inverse_apply (mulInvariantVectorField v x)
  have frame_diff (v : 𝔤) : DifferentiableAt ℝ (V v) y := by
    have : LieGroup 𝓘G (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    have hy : y ∈ c.target := mem_extChartAt_target x
    have hV := contMDiffAt_mulInvariantVectorField (g := c.symm y) v
    have h := hV.mpullback_vectorField_preimage
      (smooth_chart_inverse hy) (inv_deriv _ hy) (by simp)
    exact (contMDiffAt_vectorSpace_iff_contDiffAt.mp h).differentiableAt (by simp)
  have frame_const (v : 𝔤) : (fun w ↦ chartForm x w (V v w)) =ᶠ[𝓝 y] fun _ ↦ (v : E) := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘G) x] with w hw
    rw [chartForm_eq hw]
    change ApVectorFields.leftTrivialization (c.symm w)
      (mfderiv 𝓘G 𝓘G c.symm w
        ((mfderiv 𝓘G 𝓘G c.symm w).inverse (mulInvariantVectorField v (c.symm w)))) = v
    rw [(inv_deriv _ hw).self_apply_inverse]
    exact ApVectorFields.leftTrivializationFrame (c.symm w) v
  have deriv_frame (v w : 𝔤) :
      fderiv ℝ (chartForm x) y (V v y) (V w y) =
        -(chartForm x y (fderiv ℝ (V w) y (V v y))) := by
    have he := (frame_const w).fderiv_eq (𝕜 := ℝ)
    have hzero : fderiv ℝ (fun _ : E ↦ (w : E)) y = 0 :=
      (hasFDerivAt_const (w : E) y).fderiv
    rw [fderiv_clm_apply (differentiable_chartForm x) (frame_diff w), hzero] at he
    have h := DFunLike.congr_fun he (V v y)
    change chartForm x y (fderiv ℝ (V w) y (V v y)) +
      fderiv ℝ (chartForm x) y (V v y) (V w y) = 0 at h
    exact eq_neg_of_add_eq_zero_right h
  have hbr := ApVectorFields.bracketInCoordinates (mulInvariantVectorField a)
    (mulInvariantVectorField b) x
  dsimp only at hbr
  rw [mfderiv_extChartAt_self] at hbr
  change mlieBracket 𝓘G (mulInvariantVectorField a) (mulInvariantVectorField b) x =
    fderiv ℝ (V b) y (V a y) - fderiv ℝ (V a) y (V b y) at hbr
  have hy : y ∈ c.target := mem_extChartAt_target x
  have hB : chartForm x y = ApVectorFields.leftTrivialization (I := 𝓘G) x := by
    rw [chartForm_eq hy]
    change (ApVectorFields.leftTrivialization (I := 𝓘G) (c.symm (c x))).comp
      (mfderiv 𝓘G 𝓘G c.symm (c x)) = _
    rw [c.left_inv (mem_extChartAt_source x), ← mfderivWithin_univ, ← hr,
      mfderivWithin_range_extChartAt_symm, ContinuousLinearMap.comp_id]
  change fderiv ℝ (chartForm x) y (mulInvariantVectorField a x) (mulInvariantVectorField b x) -
    fderiv ℝ (chartForm x) y (mulInvariantVectorField b x) (mulInvariantVectorField a x) = _
  rw [← frame_at a, ← frame_at b, deriv_frame, deriv_frame]
  calc
    _ = -chartForm x y (fderiv ℝ (V b) y (V a y) - fderiv ℝ (V a) y (V b y)) := by
      rw [map_sub]
      abel
    _ = -⁅a, b⁆ := by
      rw [← hbr, hB, (ApVectorFields.invariantBracket a b).2.2]
      exact congrArg Neg.neg (ApVectorFields.leftTrivializationFrame x ⁅a, b⁆)

set_option backward.isDefEq.respectTransparency false in
private lemma invariant_leftVelocity (x : G) (v : TangentSpace 𝓘G x) :
    mulInvariantVectorField (ApVectorFields.leftTrivialization x v) x = v := by
  let L : G → G := fun g ↦ x * g
  let L' : G → G := fun g ↦ x⁻¹ * g
  have hL : MDifferentiable 𝓘G 𝓘G L :=
    (contMDiff_mul_left (I := 𝓘G) (n := ∞)).mdifferentiable (by simp)
  have hL' : MDifferentiable 𝓘G 𝓘G L' :=
    (contMDiff_mul_left (I := 𝓘G) (n := ∞)).mdifferentiable (by simp)
  have h := mfderiv_comp x (hL (L' x)) (hL' x)
  have hid : L ∘ L' = id := by funext g; simp [L, L']
  have hx : L' x = 1 := inv_mul_cancel _
  rw [hid, mfderiv_id, hx] at h
  exact (DFunLike.congr_fun h v).symm

set_option backward.isDefEq.respectTransparency false in
private lemma velocity_in_chart {z : P → G} {p : P} (hz : ContMDiffAt J 𝓘G ∞ z p)
    (v : P) :
    let x := z p
    let f := extChartAt 𝓘G x ∘ z
    leftVelocity z v =ᶠ[𝓝 p] fun q ↦ chartForm x (f q) (fderiv ℝ f q v) := by
  dsimp only
  let x := z p
  let c := extChartAt 𝓘G x
  let f := c ∘ z
  have hf : ContDiffAt ℝ ∞ f p := (contMDiffAt_extChartAt.comp p hz).contDiffAt
  have hsource : ∀ᶠ q in 𝓝 p, z q ∈ c.source :=
    hz.continuousAt (extChartAt_source_mem_nhds (I := 𝓘G) x)
  have hinv : c.symm ∘ f =ᶠ[𝓝 p] z := hsource.mono fun q hq ↦ c.left_inv hq
  have hnear : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 1 f q :=
    (hf.of_le (by simp)).eventually (by simp)
  filter_upwards [hsource, hnear, hinv.eventually_nhds] with q hq hdf heq
  have ht : f q ∈ c.target := c.map_source hq
  have he : c.symm ∘ f =ᶠ[𝓝 q] z := heq
  have hh : mfderiv J 𝓘G z q = (mfderiv 𝓘G 𝓘G c.symm (f q)).comp (fderiv ℝ f q) := by
    have hh' : (mfderiv J 𝓘G (c.symm ∘ f) q : P →L[ℝ] E) = mfderiv J 𝓘G z q := by
      rw [he.mfderiv_eq (I := J) (I' := 𝓘G)]
      rfl
    rw [← hh',
      mfderiv_comp q ((smooth_chart_inverse ht).mdifferentiableAt (by simp))
        (hdf.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    rfl
  change leftVelocity z v q = chartForm x (f q) (fderiv ℝ f q v)
  rw [chartForm_eq ht]
  change ApVectorFields.leftTrivialization (z q) (mfderiv J 𝓘G z q v) =
    (ApVectorFields.leftTrivialization (c.symm (c (z q)))).comp
      (mfderiv 𝓘G 𝓘G c.symm (f q)) (fderiv ℝ f q v)
  rw [c.left_inv hq, hh]
  rfl

private lemma differentiate_surface_form {f : P → E} {p : P}
    (hf : ContDiffAt ℝ ∞ f p) {B : E → E →L[ℝ] E}
    (hB : DifferentiableAt ℝ B (f p)) (v w : P) :
    fderiv ℝ (fun q ↦ B (f q) (fderiv ℝ f q w)) p v -
      fderiv ℝ (fun q ↦ B (f q) (fderiv ℝ f q v)) p w =
    fderiv ℝ B (f p) (fderiv ℝ f p v) (fderiv ℝ f p w) -
      fderiv ℝ B (f p) (fderiv ℝ f p w) (fderiv ℝ f p v) := by
  have hD := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hd := hf.differentiableAt (by simp)
  have hcomp : DifferentiableAt ℝ (B ∘ f) p := hB.comp p hd
  have hpartial (u : P) : DifferentiableAt ℝ (fun q ↦ fderiv ℝ f q u) p :=
    hD.clm_apply (differentiableAt_const u)
  have hpartialD (u r : P) :
      fderiv ℝ (fun q ↦ fderiv ℝ f q u) p r = fderiv ℝ (fderiv ℝ f) p r u := by
    rw [fderiv_clm_apply hD (differentiableAt_const u)]
    simp
  change fderiv ℝ (fun q ↦ (B ∘ f) q (fderiv ℝ f q w)) p v -
    fderiv ℝ (fun q ↦ (B ∘ f) q (fderiv ℝ f q v)) p w = _
  rw [fderiv_clm_apply hcomp (hpartial w), fderiv_clm_apply hcomp (hpartial v),
    fderiv_comp p hB hd]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, Function.comp_apply, hpartialD]
  rw [hf.isSymmSndFDerivAt (by simp) v w]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- Left-trivialized partial derivatives of a smooth surface satisfy the Maurer–Cartan
identity, with the bracket expanded in any finite left-invariant frame. -/
theorem surfaceIdentity : ApMaurerCartanSpec.surfaceIdentityExpected := by
  intro E G _ _ _ _ _ _ _ ι _ e z p hz
  have : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  dsimp only
  let v : P := (1, 0)
  let w : P := (0, 1)
  let a := leftVelocity (E := E) z v
  let b := leftVelocity (E := E) z w
  let x := z p
  let c := extChartAt 𝓘(ℝ, E) x
  let f := c ∘ z
  have hf : ContDiffAt ℝ ∞ f p := (contMDiffAt_extChartAt.comp p hz).contDiffAt
  have hDf : fderiv ℝ f p = mfderiv J 𝓘(ℝ, E) z p := by
    have h := mfderiv_comp p
      ((contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (x := x) (n := ∞)).mdifferentiableAt (by simp))
      (hz.mdifferentiableAt (by simp))
    rw [mfderiv_extChartAt_self, ContinuousLinearMap.id_comp, mfderiv_eq_fderiv] at h
    exact h
  have hframe (u : P) :
      mulInvariantVectorField (leftVelocity (E := E) z u p) x = fderiv ℝ f p u := by
    rw [hDf]
    exact invariant_leftVelocity x (mfderiv J 𝓘(ℝ, E) z p u)
  have hEq : fderiv ℝ b p v - fderiv ℝ a p w = -⁅a p, b p⁆ := by
    have hvel (u : P) :
        (fderiv ℝ (leftVelocity (E := E) z u) p : P →L[ℝ] E) =
          fderiv ℝ (fun q ↦ chartForm x (f q) (fderiv ℝ f q u)) p :=
      (velocity_in_chart hz u).fderiv_eq (𝕜 := ℝ)
    change (fderiv ℝ b p : P →L[ℝ] E) v - (fderiv ℝ a p : P →L[ℝ] E) w = _
    rw [hvel w, hvel v, differentiate_surface_form hf (differentiable_chartForm x) v w]
    rw [← hframe v, ← hframe w]
    exact chartForm_on_frame x (a p) (b p)

  have hLie (u t : GroupLieAlgebra 𝓘(ℝ, E) G) :
      ApVectorFieldsSpec.leftTrivialization x
        (mlieBracket 𝓘(ℝ, E) (mulInvariantVectorField u) (mulInvariantVectorField t) x) = ⁅u, t⁆ := by
    rw [(ApVectorFields.invariantBracket u t).2.2]
    exact ApVectorFields.leftTrivializationFrame x ⁅u, t⁆
  have hSum :
      (∑ i, ∑ j, (e.repr (a p) i * e.repr (b p) j) •
        ApVectorFieldsSpec.leftTrivialization x
          (mlieBracket 𝓘(ℝ, E) (mulInvariantVectorField (e i)) (mulInvariantVectorField (e j)) x)) =
          ⁅a p, b p⁆ := by
    simp_rw [hLie]
    calc
      _ = ⁅∑ i, e.repr (a p) i • e i, ∑ j, e.repr (b p) j • e j⁆ := by
        rw [sum_lie_sum (L := GroupLieAlgebra 𝓘(ℝ, E) G)
          (M := GroupLieAlgebra 𝓘(ℝ, E) G) Finset.univ Finset.univ]
        simp only [smul_lie, lie_smul, ← mul_smul, mul_comm]
      _ = _ := by rw [e.sum_repr, e.sum_repr]
  exact ⟨hEq.trans (congrArg Neg.neg hSum).symm, congrArg Neg.neg hSum⟩

end

end OrdinaryV89.ApMaurerCartan
