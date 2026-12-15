import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApInverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

open Set Filter
open scoped Topology NNReal ENat

namespace OrdinaryV89.ApInverse

theorem localInverse : Specs.OrdinaryV89.ApInverse.LocalInverse := by
  intro E F _ _ _ _ _ U f x₀ n A hU hx₀ hn hf hA
  have hOne : 1 ≤ n := ENat.one_le_iff_ne_zero_withTop.mpr hn
  have hf₀ := (hf x₀ hx₀).contDiffAt (hU.mem_nhds hx₀)
  let e₀ := hf₀.toOpenPartialHomeomorph f hA hn
  have hx₀e : x₀ ∈ e₀.source := hf₀.mem_toOpenPartialHomeomorph_source hA hn
  have hy₀e : f x₀ ∈ e₀.target := e₀.map_source hx₀e
  have hInv₀ : e₀.symm (f x₀) = x₀ := e₀.left_inv hx₀e
  have hg₀ : ContDiffAt ℝ n e₀.symm (f x₀) :=
    e₀.contDiffAt_symm hy₀e (by rw [hInv₀]; exact hA) (by rw [hInv₀]; exact hf₀)
  obtain ⟨K, S, hS, hLipF⟩ := (hf₀.of_le hOne).exists_lipschitzOnWith
  obtain ⟨L, T, hT, hLipG⟩ := (hg₀.of_le hOne).exists_lipschitzOnWith
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨s, hs, hsT⟩ := Metric.mem_nhds_iff.mp hT
  let Dset := Set.range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F)
  let W := U ∩ fderiv ℝ f ⁻¹' Dset
  have hW : IsOpen W :=
    (hf.continuousOn_fderiv_of_isOpen hU hOne).isOpen_inter_preimage hU
      ContinuousLinearEquiv.isOpen
  have hxW : x₀ ∈ W := ⟨hx₀, ⟨A, hA.fderiv.symm⟩⟩
  let R := (W ∩ Metric.ball x₀ r) ∩ (e₀.source ∩ e₀ ⁻¹' Metric.ball (f x₀) s)
  have hR : IsOpen R :=
    (hW.inter Metric.isOpen_ball).inter (e₀.isOpen_inter_preimage Metric.isOpen_ball)
  let e := e₀.restrOpen R hR
  have hx₀' : x₀ ∈ e.source :=
    ⟨hx₀e, ⟨⟨hxW, Metric.mem_ball_self hr⟩, ⟨hx₀e, Metric.mem_ball_self hs⟩⟩⟩
  have hSource (x : E) (hx : x ∈ e.source) : x ∈ W ∧ x ∈ S ∧ e x ∈ T := by
    change x ∈ e₀.source ∩ R at hx
    exact ⟨hx.2.1.1, hrS hx.2.1.2, hsT hx.2.2.2⟩
  have hData (y : F) (hy : y ∈ e.target) :
      ∃ D : E ≃L[ℝ] F,
        HasFDerivAt f (D : E →L[ℝ] F) (e.symm y) ∧
        ContDiffAt ℝ n e.symm y ∧ HasFDerivAt e.symm (D.symm : F →L[ℝ] E) y := by
    have h := (hSource _ (e.map_target hy)).1
    obtain ⟨D, hD⟩ := h.2
    have hfn := (hf _ h.1).contDiffAt (hU.mem_nhds h.1)
    have hder : HasFDerivAt f (D : E →L[ℝ] F) (e.symm y) := by
      rw [hD]
      exact (hfn.differentiableAt hn).hasFDerivAt
    exact ⟨D, hder, e.contDiffAt_symm hy hder hfn, e.hasFDerivAt_symm hy hder⟩
  refine ⟨e, rfl, hx₀', fun x hx => (hSource x hx).1.1, ?_, ?_, K, L, ?_, ?_⟩
  · intro y hy
    obtain ⟨_, _, h, _⟩ := hData y hy
    exact h.contDiffWithinAt
  · intro y hy
    obtain ⟨D, h, _, h'⟩ := hData y hy
    exact ⟨D, h, h'⟩
  · exact hLipF.mono fun x hx => (hSource x hx).2.1
  · apply hLipG.mono
    intro y hy
    rw [← e.right_inv hy]
    exact (hSource _ (e.map_target hy)).2.2

theorem normalizedRadius : Specs.OrdinaryV89.ApInverse.NormalizedRadius := by
  intro E _ _ U f hU h₀ hf _ hId
  have hc := ((hf 0 h₀).contDiffAt (hU.mem_nhds h₀)).continuousAt_fderiv one_ne_zero
  have hClose : ∀ᶠ x in 𝓝 (0 : E), fderiv ℝ f x ∈ Metric.ball (ContinuousLinearMap.id ℝ E) (1 / 2) :=
    hc (by rw [hId.fderiv]; exact Metric.ball_mem_nhds _ (by norm_num))
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hU.mem_nhds h₀) hClose)
  refine ⟨r, hr, fun x hx => (hsub hx).1, fun x hx => ?_⟩
  have h : fderiv ℝ f x ∈ Metric.ball (ContinuousLinearMap.id ℝ E) (1 / 2) := (hsub hx).2
  simpa only [dist_eq_norm] using (Metric.mem_ball.mp h).le

theorem normalizedIteration : Specs.OrdinaryV89.ApInverse.NormalizedIteration := by
  classical
  intro E _ _ _ U f r n hU hn hf hfZero _ hr hball hBound
  let B := Metric.closedBall (0 : E) r
  let V := Metric.ball (0 : E) (r / 2)
  have hAt (x : E) (hx : x ∈ B) : ContDiffAt ℝ n f x :=
    (hf x (hball hx)).contDiffAt (hU.mem_nhds (hball hx))
  have hLip : LipschitzOnWith (1 / 2) (fun x => x - f x) B := by
    apply (convex_closedBall (0 : E) r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun x => ContinuousLinearMap.id ℝ E - fderiv ℝ f x)
    · intro x hx
      exact (hasFDerivAt_id x |>.sub ((hAt x hx).differentiableAt hn).hasFDerivAt).hasFDerivWithinAt
    · intro x hx
      have h := hBound x hx
      apply NNReal.coe_le_coe.mp
      simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, coe_nnnorm, norm_sub_rev] using h
  have hZero : (0 : E) ∈ B := Metric.mem_closedBall_self hr.le
  have hNorm (x : E) (hx : x ∈ B) : ‖x - f x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
    simpa [dist_eq_norm, hfZero] using hLip.dist_le_mul x hx 0 hZero
  have hCompare (x z : E) (hx : x ∈ B) (hz : z ∈ B) :
      ‖x - z‖ ≤ 2 * ‖f x - f z‖ := by
    have h := hLip.dist_le_mul x hx z hz
    rw [dist_eq_norm, dist_eq_norm] at h
    have hsum : ‖x - z‖ ≤ ‖(x - f x) - (z - f z)‖ + ‖f x - f z‖ := by
      calc
        ‖x - z‖ = ‖((x - f x) - (z - f z)) + (f x - f z)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    change ‖(x - f x) - (z - f z)‖ ≤ (1 / 2 : ℝ) * ‖x - z‖ at h
    linarith
  have hUnique (x z : E) (hx : x ∈ B) (hz : z ∈ B) (heq : f x = f z) : x = z := by
    have h := hCompare x z hx hz
    rw [heq, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  let : CompleteSpace B := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  let : Nonempty B := ⟨⟨0, hZero⟩⟩
  let step (y z : E) := z - f z + y
  have hMaps (y : E) (hy : y ∈ V) : MapsTo (step y) B (Metric.ball (0 : E) r) := by
    intro x hx
    have hx' : ‖x‖ ≤ r := by simpa [B, dist_eq_norm] using hx
    have hy' : ‖y‖ < r / 2 := by simpa [V, dist_eq_norm] using hy
    have h := norm_add_le (x - f x) y
    change ‖step y x‖ ≤ ‖x - f x‖ + ‖y‖ at h
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hNorm x hx]
  let stepB (y : E) (hy : y ∈ V) (x : B) : B :=
    ⟨step y x, Metric.ball_subset_closedBall (hMaps y hy x.2)⟩
  have hContract (y : E) (hy : y ∈ V) : ContractingWith (1 / 2) (stepB y hy) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    change dist (step y x) (step y z) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist (x : E) z
    simpa [step, dist_eq_norm, add_sub_add_right_eq_sub] using hLip.dist_le_mul x x.2 z z.2
  let g (y : E) : E := if hy : y ∈ V then ↑((hContract y hy).fixedPoint (stepB y hy)) else 0
  have hValue (y : E) (hy : y ∈ V) :
      g y = ↑((hContract y hy).fixedPoint (stepB y hy)) := dite_eq_left hy
  have hSolve (y : E) (hy : y ∈ V) : g y ∈ Metric.ball (0 : E) r ∧ f (g y) = y := by
    let a := (hContract y hy).fixedPoint (stepB y hy)
    have heq : step y a = (a : E) :=
      congrArg Subtype.val (hContract y hy).fixedPoint_isFixedPt
    rw [hValue y hy]
    refine ⟨heq ▸ hMaps y hy a.2, ?_⟩
    exact sub_eq_zero.mp (by
      calc
        f (a : E) - y = (a : E) - step y a := by dsimp [step]; abel
        _ = 0 := by rw [heq, sub_self])
  have hG : LipschitzOnWith 2 g V := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro y hy z hz
    have h := hCompare (g y) (g z) (Metric.ball_subset_closedBall (hSolve y hy).1)
      (Metric.ball_subset_closedBall (hSolve z hz).1)
    simpa only [(hSolve y hy).2, (hSolve z hz).2, NNReal.coe_ofNat] using h
  let S := Metric.ball (0 : E) r ∩ f ⁻¹' V
  have hS : IsOpen S :=
    (hf.continuousOn.mono (Metric.ball_subset_closedBall.trans hball)).isOpen_inter_preimage
      Metric.isOpen_ball Metric.isOpen_ball
  let e : OpenPartialHomeomorph E E :=
    { toFun := f
      invFun := g
      source := S
      target := V
      map_source' := fun {_} hx => hx.2
      map_target' := fun {y} hy => ⟨(hSolve y hy).1, by
        change f (g y) ∈ V
        rw [(hSolve y hy).2]
        exact hy⟩
      left_inv' := fun {_} hx =>
        (hUnique _ _ (Metric.ball_subset_closedBall hx.1)
          (Metric.ball_subset_closedBall (hSolve _ hx.2).1) (hSolve _ hx.2).2.symm).symm
      right_inv' := fun {_} hy => (hSolve _ hy).2
      continuousOn_toFun := hf.continuousOn.mono fun _ hx =>
        hball (Metric.ball_subset_closedBall hx.1)
      continuousOn_invFun := hG.continuousOn
      open_source := hS
      open_target := Metric.isOpen_ball }
  have hDiff (y : E) (hy : y ∈ V) :
      ∃ D : E ≃L[ℝ] E, HasFDerivAt f (D : E →L[ℝ] E) (g y) ∧
        HasFDerivAt g (D.symm : E →L[ℝ] E) y ∧ ContDiffAt ℝ n g y := by
    have hgy := Metric.ball_subset_closedBall (hSolve y hy).1
    have hUnit : IsUnit (fderiv ℝ f (g y)) := by
      have hSmall : ‖(1 : E →L[ℝ] E) - fderiv ℝ f (g y)‖ < 1 := by
        rw [norm_sub_rev]
        exact (hBound _ hgy).trans_lt (by norm_num)
      simpa using IsUnit.one_sub_of_norm_lt_one hSmall
    obtain ⟨u, hu⟩ := hUnit
    let D := ContinuousLinearEquiv.unitsEquiv ℝ E u
    have hd : HasFDerivAt f (D : E →L[ℝ] E) (g y) := by
      change HasFDerivAt f (↑u : E →L[ℝ] E) (g y)
      rw [hu]
      exact ((hAt _ hgy).differentiableAt hn).hasFDerivAt
    exact ⟨D, hd, e.hasFDerivAt_symm hy hd, e.contDiffAt_symm hy hd (hAt _ hgy)⟩
  refine ⟨hLip, g, hG, ?_, ?_⟩
  · intro y hy
    obtain ⟨_, _, _, h⟩ := hDiff y hy
    exact h.contDiffWithinAt
  · intro y hy
    have ⟨hgy, heq⟩ := hSolve y hy
    refine ⟨hgy, heq, fun x hx he => hUnique x (g y) hx (Metric.ball_subset_closedBall hgy)
      (he.trans heq.symm), ?_, ?_⟩
    · obtain ⟨D, hd, hd', _⟩ := hDiff y hy
      exact ⟨D, hd, hd'⟩
    · intro x hx
      let a : B := ⟨x, hx⟩
      let t := stepB y hy
      have hIter (k : ℕ) : ↑(t^[k] a) = (step y)^[k] x := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          change step y (↑(t^[k] a)) = _
          rw [ih]
      refine ⟨fun k => hIter k ▸ (t^[k] a).2, ?_, ?_⟩
      · have hv := (continuous_subtype_val.tendsto ((hContract y hy).fixedPoint t)).comp
          ((hContract y hy).tendsto_iterate_fixedPoint a)
        change Tendsto (fun k => ↑(t^[k] a) : ℕ → E) atTop
          (𝓝 (↑((hContract y hy).fixedPoint (stepB y hy)) : E)) at hv
        rw [← hValue y hy] at hv
        simpa only [hIter] using hv
      · intro k
        have hb := (hContract y hy).toLipschitzWith.dist_iterate_succ_le_geometric a k
        change dist (↑(t^[k] a) : E) (↑(t^[k+1] a) : E) ≤
          dist (a : E) (↑(t a) : E) * ((1 / 2 : ℝ≥0) : ℝ)^k at hb
        have ht : (↑(t a) : E) = step y x := rfl
        rw [mul_comm] at hb
        simpa only [hIter, ht, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hb

theorem implicitFunction :
    Specs.OrdinaryV89.ApInverse.ImplicitFunction := by
  intro E F G _ _ _ _ _ _ _ _ U f p n D B hU hp hn hf hD hB
  let A := D.comp (ContinuousLinearMap.inl ℝ E F)
  have hProd (x : E) (y : F) : D (x, y) = A x + B y := by
    have hy : D (0, y) = B y := DFunLike.congr_fun hB y
    rw [← hy]
    change D (x, y) = D (x, 0) + D (0, y)
    rw [← map_add]
    simp
  let L : (E × F) ≃L[ℝ] (E × G) :=
    { toFun := fun x => (x.1, D x)
      invFun := fun y => (y.1, B.symm (y.2 - A y.1))
      left_inv := by
        intro x
        have hx : D x = A x.1 + B x.2 := hProd x.1 x.2
        simp [hx]
      right_inv := by
        intro y
        refine Prod.ext (by rfl) ?_
        change D (y.1, B.symm (y.2 - A y.1)) = y.2
        rw [hProd, B.apply_symm_apply]
        abel
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let H : E × F → E × G := fun x => (x.1, f x)
  have hH : ContDiffOn ℝ n H U := contDiff_fst.contDiffOn.prodMk hf
  have hL : HasFDerivAt H (L : (E × F) →L[ℝ] E × G) p :=
    hasFDerivAt_fst.prodMk hD
  obtain ⟨e, he, hpe, heU, hg, _, _⟩ := localInverse hU hp hn hH hL
  have heH (x : E × F) : e x = H x := congrFun he x
  refine ⟨e.source, e.target, fun q => (e.symm q).2, e.open_source, e.open_target, hpe,
    ?_, heU, contDiff_snd.comp_contDiffOn hg, ?_, ?_⟩
  · rw [← show e p = (p.1, f p) from heH p]
    exact e.map_source hpe
  · intro q hq
    have hEq : H (e.symm q) = q := (heH _).symm.trans (e.right_inv hq)
    have hfst : (e.symm q).1 = q.1 := congrArg Prod.fst hEq
    have hp' : (q.1, (e.symm q).2) = e.symm q := Prod.ext hfst.symm rfl
    rw [hp']
    exact ⟨e.map_target hq, congrArg Prod.snd hEq⟩
  · intro x hx
    change H x ∈ e.target ∧ (e.symm (H x)).2 = x.2
    rw [← heH]
    exact ⟨e.map_source hx, congrArg Prod.snd (e.left_inv hx)⟩

end OrdinaryV89.ApInverse
