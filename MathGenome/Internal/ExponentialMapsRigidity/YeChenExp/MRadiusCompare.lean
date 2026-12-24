import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRadiusCompare
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRecordHeight
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRecordNormal
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHalfInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CShrink
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRecordHeight
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRecordNormal
noncomputable section

open Filter Function Metric Set D12Complex
open scoped ENNReal Topology

namespace YeChenExp

private theorem returnMin_antitone (c : ℂ) : Antitone (b c) := by
  intro m n hmn
  apply Finset.le_inf
  intro j hj
  exact Finset.inf_le (f := fun k => ENNReal.ofReal ‖a c k‖)
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hmn⟩)

private theorem returnMin_le {c : ℂ} {j n : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    b c n ≤ ENNReal.ofReal ‖a c j‖ :=
  Finset.inf_le (f := fun k => ENNReal.ofReal ‖a c k‖) (Finset.mem_Icc.mpr ⟨hj, hjn⟩)

private theorem returnMin_finite {c : ℂ} {n : ℕ} (hn : 1 ≤ n) : b c n ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (returnMin_le (c := c) le_rfl hn)

private theorem returnMin_attained (c : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ j, 1 ≤ j ∧ j ≤ n ∧ b c n = ENNReal.ofReal ‖a c j‖ := by
  obtain ⟨j, hj, hle⟩ := (Finset.inf_le_iff (lt_top_iff_ne_top.mpr (returnMin_finite (c := c) hn))).mp
    (le_refl (b c n))
  obtain ⟨hj₁, hjn⟩ := Finset.mem_Icc.mp hj
  exact ⟨j, hj₁, hjn, le_antisymm (returnMin_le hj₁ hjn) hle⟩

private theorem returnMin_toReal_pos {c : ℂ} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    0 < (b c n).toReal :=
  ENNReal.toReal_pos (ne_of_gt (b_pos hc n)) (returnMin_finite hn)

private theorem nextStrictRecord {c : ℂ} (hc : c ≠ 0) (hrec : Recurs c)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ p, N < p ∧ Specs.YeChenExp.MRegime.StrictRecord c p ∧
      b c (p - 1) = b c N ∧ b c p = ENNReal.ofReal ‖a c p‖ := by
  classical
  have hex : ∃ p, b c p < b c N :=
    ((tendsto_order.mp hrec).2 (b c N) (b_pos hc N)).exists
  let p := Nat.find hex
  have hp : b c p < b c N := Nat.find_spec hex
  have hNp : N < p := by
    by_contra! h
    exact (not_lt_of_ge (returnMin_antitone c h)) hp
  have hprev : b c (p - 1) = b c N := by
    apply le_antisymm (returnMin_antitone c (by omega))
    by_contra! h
    have := Nat.find_min' hex h
    omega
  obtain ⟨j, hj₁, hjp, hjval⟩ := returnMin_attained c (show 1 ≤ p by omega)
  have hj : j = p := by
    by_contra hne
    have hle : b c (p - 1) ≤ ENNReal.ofReal ‖a c j‖ := returnMin_le hj₁ (by omega)
    rw [← hjval, hprev] at hle
    exact (not_lt_of_ge hle) hp
  subst j
  exact ⟨p, hNp, ⟨by omega, by
    change ENNReal.ofReal ‖a c p‖ < b c (p - 1)
    rwa [← hjval, hprev]⟩, hprev, hjval⟩

private theorem centralRiemann {c : ℂ} {Γ : Set ℂ} (hΓ : PuzzleBoundary c Γ)
    (havoid : CentralOrbitAvoids c Γ) (n : ℕ) :
    IsRiemannComponent (centralPiece c Γ n) 0 := by
  obtain ⟨hdom, hsc, hproper⟩ :=
    puzzlePiece_domain (z := 0) hΓ (havoid n)
  exact isRiemannComponent_of_domain hdom.2.1 hsc hproper (mem_connectedComponentIn (havoid n))

private theorem central_quarter {c : ℂ} {Γ : Set ℂ} (hΓ : PuzzleBoundary c Γ)
    (havoid : CentralOrbitAvoids c Γ) (n : ℕ) :
    ball (0 : ℂ) (centralRadius c Γ n / 4) ⊆ centralPiece c Γ n := by
  let V := centralPiece c Γ n
  have hV := centralRiemann hΓ havoid n
  obtain ⟨_, hp, hψ0, _⟩ := normalized_riemann_pair hV
  let ψ := (normalizedRiemannPair V 0).1
  have hUniv : UnivalentOn unitDisk ψ := ⟨hp.1, hp.2.2.2.2.1.injOn⟩
  have hR : centralRadius c Γ n = ‖deriv ψ 0‖ := conformalRadius_eq_norm_deriv hV hp hψ0
  have hquarter := quarter ψ 0 1 zero_lt_one hUniv
  rw [show ψ 0 = 0 from hψ0, one_mul, ← hR] at hquarter
  exact hquarter.trans (hp.2.2.1.image_subset.trans (connectedComponentIn_subset _ _))

private theorem centralRadius_of_ball_subset {c : ℂ} {Γ : Set ℂ} (hΓ : PuzzleBoundary c Γ)
    (havoid : CentralOrbitAvoids c Γ) {n : ℕ} {r : ℝ}
    (h : ball (0 : ℂ) r ⊆ centralPiece c Γ n) :
    r ≤ centralRadius c Γ n := by
  obtain ⟨hdom, hsc, hproper⟩ :=
    puzzlePiece_domain (z := 0) hΓ (havoid n)
  have h0 : (0 : ℂ) ∈ centralPiece c Γ n := mem_connectedComponentIn (havoid n)
  have hb : r ≤ infDist 0 (centralPiece c Γ n)ᶜ := by
    apply (le_infDist (nonempty_compl.2 hproper)).mpr
    intro y hy
    apply le_of_not_gt
    intro hdist
    exact hy (h (by simpa only [mem_ball, dist_comm] using hdist))
  have hopen : IsOpen (centralPiece c Γ n) := hdom.2.1
  have hfront : frontier (centralPiece c Γ n) ⊆ (centralPiece c Γ n)ᶜ := by
    rw [frontier, hopen.interior_eq]
    exact sdiff_subset_compl _ _
  obtain ⟨y, hy, _⟩ := exists_mem_frontier_infDist_compl_eq_dist h0 hproper
  exact hb.trans ((infDist_le_infDist_of_subset hfront ⟨y, hy⟩).trans
    (conformalRadius_boundary_bounds hdom.2.1 hsc hproper h0).1)

private theorem strictRecord_iterate_bound
    (hNormal : Specs.YeChenExp.MRecordNormal.record_normal_type)
    {c : ℂ} {μ : ℂ → ℂ} (hc : c ≠ 0) (hreg : Specs.YeChenExp.MRegime.MRegime c μ) :
    ∃ k : ℝ, 0 < k ∧ ∀ p, Specs.YeChenExp.MRegime.StrictRecord c p →
      b c p = ENNReal.ofReal ‖a c p‖ →
      MapsTo ((f c)^[p]) (ball (0 : ℂ) (k * (b c p).toReal))
        (ball (0 : ℂ) (2 * (b c p).toReal)) := by
  obtain ⟨δ, η, hδ, _, hη, _, hnormal⟩ := hNormal c μ hreg
  refine ⟨δ * η, mul_pos hδ hη, ?_⟩
  intro p hp hpval w hw
  let s := (b c p).toReal
  have hs : 0 < s := returnMin_toReal_pos hc hp.1
  have hsval : s = ‖a c p‖ := by simp [s, hpval]
  let z := w / (↑(δ * s) : ℂ)
  have hδs := mul_pos hδ hs
  have hden : (↑(δ * s) : ℂ) ≠ 0 := by exact_mod_cast hδs.ne'
  have hz : z ∈ ball (0 : ℂ) η := by
    rw [mem_ball_zero_iff]
    change ‖w / (↑(δ * s) : ℂ)‖ < η
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδs.le, div_lt_iff₀ hδs]
    have hw' : ‖w‖ < δ * η * s := mem_ball_zero_iff.mp hw
    convert hw' using 1
    ring
  have hwz : (↑(δ * s) : ℂ) * z = w := by
    dsimp [z]
    field_simp
  have hh := hnormal p hp p hp.1 le_rfl z hz
  change ‖(f c)^[p] ((↑(δ * s) : ℂ) * z) / a c p - 1‖ < 1 / 2 at hh
  rw [hwz] at hh
  have hn : ‖(f c)^[p] w / a c p‖ < 2 := by
    have htri := norm_add_le ((f c)^[p] w / a c p - 1) 1
    rw [sub_add_cancel, norm_one] at htri
    linarith
  rw [norm_div, ← hsval, div_lt_iff₀ hs] at hn
  exact mem_ball_zero_iff.mpr hn

private theorem strictRecord_radius_lower
    {c : ℂ} {Γ : Set ℂ} (hΓ : PuzzleBoundary c Γ)
    (havoid : CentralOrbitAvoids c Γ) {k : ℝ} (hk : 0 < k)
    {p : ℕ} (hp : 1 ≤ p)
    (hmap : MapsTo ((f c)^[p]) (ball (0 : ℂ) (k * (b c p).toReal))
        (ball (0 : ℂ) (2 * (b c p).toReal)))
    (hsmall : 2 * (b c p).toReal < centralRadius c Γ 0 / 4) :
    k * (b c p).toReal ≤ centralRadius c Γ p := by
  apply centralRadius_of_ball_subset hΓ havoid
  apply (convex_ball _ _).isPreconnected.subset_connectedComponentIn
    (mem_ball_self (mul_pos hk (returnMin_toReal_pos hΓ.1 hp)))
  intro w hw
  have hV := central_quarter hΓ havoid 0
    (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp (hmap hw)).trans hsmall))
  change (f c)^[p] w ∉ Γ
  have hoff := connectedComponentIn_subset _ _ hV
  change (f c)^[0] ((f c)^[p] w) ∉ Γ at hoff
  simpa only [iterate_zero, id_eq] using hoff

open private ball_riemann from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green

private theorem norm_bound_of_green {c : ℂ} {Γ : Set ℂ} (hΓ : PuzzleBoundary c Γ)
    (havoid : CentralOrbitAvoids c Γ) {n : ℕ} {z : ℂ} (hz : z ≠ 0)
    {C : ℝ} (hC : 0 ≤ C)
    (h : z ∈ centralPiece c Γ n → planeGreen (centralPiece c Γ n) 0 z ≤ C) :
    centralRadius c Γ n ≤ (4 * Real.exp C) * ‖z‖ := by
  let R := centralRadius c Γ n
  have hR : 0 < R := conformalRadius_pos (centralRiemann hΓ havoid n)
  have hR4 : 0 < R / 4 := by positivity
  have he := Real.exp_le_exp.mpr hC
  rw [Real.exp_zero] at he
  by_cases hzball : z ∈ ball (0 : ℂ) (R / 4)
  · have hmono := planeGreen_mono (y := z)
      (ball_riemann hR4 (mem_ball_self hR4)) (centralRiemann hΓ havoid n)
      (central_quarter hΓ havoid n)
    have hlog := hmono.trans (h (central_quarter hΓ havoid n hzball))
    change Specs.YeChenExp.Green.planeGreen (Specs.YeChenExp.Base.disk 0 (R / 4)) 0 z ≤ C at hlog
    rw [planeGreen_disk hR4 (mem_ball_self hR4) hzball] at hlog
    simp only [sub_self, zero_div, star_zero, zero_mul, sub_zero, div_one,
      norm_div, Complex.norm_real, Real.norm_of_nonneg hR4.le] at hlog
    have hq : 0 < ‖z‖ / (R / 4) := div_pos (norm_pos_iff.mpr hz) hR4
    have hq' := Real.exp_le_exp.mpr (show -C ≤ Real.log (‖z‖ / (R / 4)) by linarith)
    rw [Real.exp_log hq, Real.exp_neg, le_div_iff₀ hR4, inv_mul_eq_div,
      div_le_iff₀ (Real.exp_pos C)] at hq'
    change R ≤ _
    linarith
  · rw [mem_ball_zero_iff, not_lt] at hzball
    change R ≤ _
    calc
      R ≤ 4 * ‖z‖ := by linarith
      _ ≤ (4 * Real.exp C) * ‖z‖ := by gcongr; linarith

private theorem iterate_small_on_sphere {c : ℂ} (hc : c ≠ 0) {p : ℕ} (hp : 1 ≤ p)
    {r : ℝ} (hr : ‖a c p‖ < r) :
    ∃ x ∈ sphere (0 : ℂ) r, ‖(f c)^[p] x‖ ≤ r := by
  by_contra! h
  have hr₀ : 0 < r := (norm_nonneg _).trans_lt hr
  have hd : Differentiable ℂ (fun z => ((f c)^[p] z)⁻¹) :=
    fun z => ((hasDerivAt_iterate c p z).differentiableAt).inv (iterate_ne_zero hc hp z)
  have hbound : ‖((f c)^[p] (0 : ℂ))⁻¹‖ ≤ r⁻¹ := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hd.differentiableOn.diffContOnCl_ball subset_rfl) _ (subset_closure (mem_ball_self hr₀))
    intro x hx
    rw [frontier_ball (0 : ℂ) (ne_of_gt hr₀)] at hx
    rw [norm_inv]
    exact inv_anti₀ hr₀ (h x hx).le
  rw [norm_inv] at hbound
  exact (not_le_of_gt (inv_strictAnti₀
    (norm_pos_iff.mpr (iterate_ne_zero hc hp 0)) hr)) hbound

private theorem radius_upper
    (hHeight : Specs.YeChenExp.MRecordHeight.record_height_bound_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} (hreg : Specs.YeChenExp.MRegime.MRegime c μ)
    (hΓ : PuzzleBoundary c Γ) (hanti : Antitone (centralRadius c Γ)) :
    ∃ U : ℝ, 0 < U ∧ ∀ N, 1 ≤ N → centralRadius c Γ N ≤ U * (b c N).toReal := by
  classical
  obtain ⟨C, hC, hheight⟩ := hHeight c μ Γ hreg hΓ
  have havo := recurs_centralOrbitAvoids hΓ hreg.2
  have hexp : 1 ≤ Real.exp C := by simpa using Real.exp_le_exp.mpr hC.le
  refine ⟨8 * Real.exp C, by positivity, ?_⟩
  intro N hN
  let r := 2 * (b c N).toReal
  have hr : 0 < r := mul_pos (by norm_num) (returnMin_toReal_pos hΓ.1 hN)
  by_cases hsmall : r < centralRadius c Γ N / 4
  · obtain ⟨p, hp, hpN, hpval⟩ := returnMin_attained c hN
    have hpval' : (b c N).toReal = ‖a c p‖ := by simp [hpval]
    obtain ⟨x, hx, hret⟩ := iterate_small_on_sphere hΓ.1 hp (r := r) (by
      dsimp [r] at hr ⊢
      linarith)
    have hxnorm : ‖x‖ = r := mem_sphere_zero_iff_norm.mp hx
    have hxne : x ≠ 0 := norm_pos_iff.mp (hxnorm ▸ hr)
    have hex : ∃ q, 1 ≤ q ∧ ‖(f c)^[q] x‖ ≤ r := ⟨p, hp, hret⟩
    -- The first return to the closed disk makes the source a record mark.
    let q := Nat.find hex
    obtain ⟨hq, hqr⟩ := Nat.find_spec hex
    have hqp : q ≤ p := Nat.find_min' hex ⟨hp, hret⟩
    have hqN : q ≤ N := hqp.trans hpN
    have hxV : x ∈ centralPiece c Γ q :=
      central_quarter hΓ havo q (mem_ball_zero_iff.mpr
        (hxnorm.trans_lt (hsmall.trans_le (div_le_div_of_nonneg_right (hanti hqN) (by norm_num)))))
    have hAdm : PuzzleAdmissible c Γ x q 0 := by
      apply (puzzleAdmissible_iff c Γ x q 0).mpr
      have h : (f c)^[q] x ∉ Γ := connectedComponentIn_subset _ _ hxV
      change (f c)^[q - 0] x ∉ (f c)^[0 + 0] ⁻¹' Γ
      simpa only [Nat.sub_zero, Nat.zero_add, iterate_zero, preimage_id] using h
    have hterminal : 0 < ‖lagPoint c x q 0‖ := by
      change 0 < ‖(f c)^[q - 0] x‖
      rw [Nat.sub_zero]
      exact norm_pos_iff.mpr (iterate_ne_zero hΓ.1 hq x)
    have hmin (i : ℕ) (hi : i ≤ q) (_ : lagPoint c x q i ≠ 0) :
        ‖lagPoint c x q 0‖ ≤ ‖lagPoint c x q i‖ := by
      change ‖(f c)^[q] x‖ ≤ ‖(f c)^[q - i] x‖
      rcases Nat.eq_zero_or_pos i with rfl | hi₀
      · simp
      by_cases heq : i = q
      · simpa [heq, hxnorm] using hqr
      have hpos : 1 ≤ q - i := by omega
      refine hqr.trans (le_of_not_ge ?_)
      intro hle
      have hfind : q ≤ q - i := Nat.find_min' hex ⟨hpos, hle⟩
      omega
    have hlag : Specs.YeChenExp.CPuzzleDef.lagPoint c x q q = x := by
      change (f c)^[q - q] x = x
      simp
    have hbound := hheight x q 0 hAdm hterminal hmin q hq le_rfl (by rwa [hlag])
    have heq : lagPiece c Γ x q 0 q = centralPiece c Γ q := by
      change puzzlePiece c Γ (0 + q) (lagPoint c x q q) = _
      rw [zero_add]
      change puzzlePiece c Γ q (Specs.YeChenExp.CPuzzleDef.lagPoint c x q q) = _
      rw [hlag]
      exact (connectedComponentIn_eq hxV).symm
    change green (lagPiece c Γ x q 0 q) 0 (Specs.YeChenExp.CPuzzleDef.lagPoint c x q q) ≤ _ at hbound
    rw [heq, hlag] at hbound
    have hscale := norm_bound_of_green hΓ havo hxne hC.le
      (fun _ : x ∈ centralPiece c Γ q =>
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal hC.le))
    calc
      centralRadius c Γ N ≤ centralRadius c Γ q := hanti hqN
      _ ≤ (4 * Real.exp C) * ‖x‖ := hscale
      _ = (8 * Real.exp C) * (b c N).toReal := by rw [hxnorm]; dsimp [r]; ring
  · have hle : centralRadius c Γ N ≤ 8 * (b c N).toReal := by
      dsimp [r] at hsmall
      linarith
    exact hle.trans (by gcongr; linarith)

private theorem strictRecord_previous_bound
    {c : ℂ} {Γ : Set ℂ} (hΓ : PuzzleBoundary c Γ) (havo : CentralOrbitAvoids c Γ)
    {k U : ℝ} (hk : 0 < k) (hU : 0 < U)
    (hupper : ∀ N, 1 ≤ N → centralRadius c Γ N ≤ U * (b c N).toReal)
    (hnormal : ∀ p, Specs.YeChenExp.MRegime.StrictRecord c p →
      b c p = ENNReal.ofReal ‖a c p‖ →
      MapsTo ((f c)^[p]) (ball (0 : ℂ) (k * (b c p).toReal))
        (ball (0 : ℂ) (2 * (b c p).toReal))) :
    ∃ A : ℝ, 0 < A ∧ ∀ p, 2 ≤ p → Specs.YeChenExp.MRegime.StrictRecord c p →
      b c p = ENNReal.ofReal ‖a c p‖ →
      (b c (p - 1)).toReal ≤ A * (b c p).toReal := by
  let B := (b c 1).toReal
  let R := centralRadius c Γ 0 / 4
  have hB : 0 < B := returnMin_toReal_pos hΓ.1 le_rfl
  have hR : 0 < R := div_pos (conformalRadius_pos (centralRiemann hΓ havo 0)) (by norm_num)
  let D := max 1 (B / R)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let E := Real.exp (16 * U / k)
  have hE : 0 < E := Real.exp_pos _
  have hE₁ : 1 ≤ E := by
    dsimp [E]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  refine ⟨D * E, mul_pos hD hE, ?_⟩
  intro p hp₂ hp hpval
  let s := (b c p).toReal
  let t := (b c (p - 1)).toReal
  let M := min t R
  have hs : 0 < s := returnMin_toReal_pos hΓ.1 hp.1
  have ht : 0 < t := returnMin_toReal_pos hΓ.1 (by omega)
  have hM : 0 < M := lt_min ht hR
  have hst : s = ‖a c p‖ := by simp [s, hpval]
  have htB : t ≤ B := ENNReal.toReal_mono (returnMin_finite le_rfl)
    (returnMin_antitone c (by omega))
  have htM : t ≤ D * M := by
    by_cases h : t ≤ R
    · change t ≤ D * min t R
      rw [min_eq_left h]
      simpa using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (B / R)) ht.le
    · change t ≤ D * min t R
      rw [min_eq_right (le_of_not_ge h)]
      have h := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (B / R)) hR.le
      rw [div_mul_cancel₀ _ hR.ne'] at h
      exact htB.trans h
  suffices hMs : M ≤ E * s by
    exact htM.trans ((mul_le_mul_of_nonneg_left hMs hD.le).trans_eq (mul_assoc D E s).symm)
  by_cases hsmall : s < M
  swap
  · exact (le_of_not_gt hsmall).trans (by simpa using mul_le_mul_of_nonneg_right hE₁ hs.le)
  let w := a c (p - 1)
  have hstep : ∀ z, (f c)^[p] z = f c ((f c)^[p - 1] z) := by
    intro z
    conv_lhs => rw [← Nat.sub_add_cancel hp.1]
    exact iterate_succ_apply' _ _ _
  have hfw : f c w = a c p := (hstep 0).symm
  have hw : w ∈ returnHalfPlane c M := by
    apply (mem_returnHalfPlane_iff hΓ.1 hM).mpr
    change ‖f c w‖ < M
    rwa [hfw, ← hst]
  have hMprev : ENNReal.ofReal M ≤ b c (p - 1) := by
    have h := ENNReal.ofReal_le_ofReal (min_le_left t R)
    rwa [ENNReal.ofReal_toReal (returnMin_finite (by omega : 1 ≤ p - 1))] at h
  obtain ⟨g, hg, _, _⟩ := exists_halfPlaneInverse hΓ.1 hM hp.1 hMprev hw
    (rfl : (f c)^[p - 1] 0 = w)
  -- The disk in the inverse branch domain has radius log (M / s).
  let d := Real.log (M / ‖c‖) - w.re
  have hd : 0 < d := sub_pos.mpr hw
  have hdlog : d = Real.log (M / s) := by
    have hc := norm_pos_iff.mpr hΓ.1
    have hh : s = ‖c‖ * Real.exp w.re := by rw [hst, ← hfw, f, norm_mul, Complex.norm_exp]
    dsimp [d]
    rw [hh, Real.log_div hM.ne' (mul_pos hc (Real.exp_pos _)).ne',
      Real.log_div hM.ne' hc.ne', Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hball : ball w d ⊆ returnHalfPlane c M := by
    intro z hz
    have hz' := mem_ball.mp hz
    rw [dist_eq_norm] at hz'
    have hle := Complex.re_le_norm (z - w)
    rw [Complex.sub_re] at hle
    change z.re < Real.log (M / ‖c‖)
    dsimp [d] at hz'
    linarith
  have hgDiff : HasDerivAt g (deriv g w) w :=
    (hg.2.2.1.1.2 w hw).hasDerivAt
  have hleft : (f c)^[p - 1] ∘ g =ᶠ[𝓝 w] id :=
    mem_of_superset (ball_mem_nhds w hd) fun z hz => hg.2.2.2 (hball hz)
  have hprod : deriv ((f c)^[p - 1]) 0 * deriv g w = 1 := by
    have houter : HasDerivAt ((f c)^[p - 1]) (deriv ((f c)^[p - 1]) 0) (g w) := by
      rw [hg.2.1]
      exact (hasDerivAt_iterate c (p - 1) 0).differentiableAt.hasDerivAt
    exact ((houter.comp w hgDiff).congr_of_eventuallyEq hleft.symm).unique (hasDerivAt_id w)
  have hprodNorm : ‖deriv ((f c)^[p - 1]) 0‖ * ‖deriv g w‖ = 1 := by
    simpa only [norm_mul, norm_one] using congrArg norm hprod
  have hderiv :
      ‖deriv ((f c)^[p - 1]) 0‖ ≤ 4 / (k * s) := by
    let r := k * s / 2
    have hr : 0 < r := by dsimp [r]; positivity
    have hrks : r < k * s := by dsimp [r]; exact half_lt_self (mul_pos hk hs)
    have hDiff : Differentiable ℂ ((f c)^[p]) :=
      fun z => (hasDerivAt_iterate c p z).differentiableAt
    have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      (hDiff.differentiableOn.diffContOnCl_ball subset_rfl) (C := 2 * s) (c := (0 : ℂ))
      (fun z hz => (mem_ball_zero_iff.mp (hnormal p hp hpval
        (mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).trans_lt hrks)))).le)
    have heq : deriv ((f c)^[p]) 0 = a c p * deriv ((f c)^[p - 1]) 0 := by
      have h := (hasDerivAt_f c w).comp 0 (hasDerivAt_iterate c (p - 1) 0).differentiableAt.hasDerivAt
      change HasDerivAt (f c ∘ (f c)^[p - 1]) _ 0 at h
      rw [hfw] at h
      rw [show f c ∘ (f c)^[p - 1] = (f c)^[p] from (funext hstep).symm] at h
      exact h.deriv
    rw [heq, norm_mul, ← hst] at hC
    have hC' := (le_div_iff₀ hr).mp hC
    apply (le_div_iff₀ (mul_pos hk hs)).mpr
    apply (mul_le_mul_iff_left₀ hs).mp
    calc
      (‖deriv ((f c)^[p - 1]) 0‖ * (k * s)) * s =
          2 * ((s * ‖deriv ((f c)^[p - 1]) 0‖) * r) := by dsimp [r]; ring
      _ ≤ 2 * (2 * s) := mul_le_mul_of_nonneg_left hC' (by norm_num)
      _ = 4 * s := by ring
  have himage : g '' ball w d ⊆ centralPiece c Γ p := by
    apply ((convex_ball w d).isPreconnected.image g
      ((fun z hz => (hg.2.2.1.1.2 z (hball hz)).continuousAt.continuousWithinAt) :
        ContinuousOn g (ball w d))).subset_connectedComponentIn
    · exact ⟨w, mem_ball_self hd, hg.2.1⟩
    · rintro _ ⟨z, hz, rfl⟩
      have h := (mem_returnHalfPlane_iff hΓ.1 hM).mp (hball hz)
      have hgz : (f c)^[p] (g z) = f c z := by
        rw [hstep]
        exact congrArg (f c) (hg.2.2.2 (hball hz))
      have hzV := central_quarter hΓ havo 0
        (mem_ball_zero_iff.mpr (h.trans_le (min_le_right t R)))
      have hnot := connectedComponentIn_subset _ _ hzV
      change (f c)^[0] (f c z) ∉ Γ at hnot
      change (f c)^[p] (g z) ∉ Γ
      rw [hgz]
      simpa only [iterate_zero, id_eq] using hnot
  have hquarter := quarter g w d hd
    ⟨⟨isOpen_ball, fun z hz => hg.2.2.1.1.2 z (hball hz)⟩, hg.2.2.1.2.mono hball⟩
  rw [hg.2.1] at hquarter
  have hrad := centralRadius_of_ball_subset hΓ havo (hquarter.trans himage)
  have hsrad : d * ‖deriv g w‖ / 4 ≤ U * s := hrad.trans (hupper p hp.1)
  have hnorm : k * s / 4 ≤ ‖deriv g w‖ := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    have h := mul_le_mul_of_nonneg_right hderiv (norm_nonneg (deriv g w))
    rw [hprodNorm] at h
    have := (le_div_iff₀ (mul_pos hk hs)).mp (calc
      1 ≤ (4 / (k * s)) * ‖deriv g w‖ := h
      _ = (4 * ‖deriv g w‖) / (k * s) := by ring)
    linarith
  have hlog : d ≤ 16 * U / k := by
    apply (le_div_iff₀ hk).mpr
    apply (mul_le_mul_iff_left₀ hs).mp
    calc
      d * k * s = 16 * ((d * (k * s / 4)) / 4) := by ring
      _ ≤ 16 * ((d * ‖deriv g w‖) / 4) := by gcongr
      _ ≤ 16 * (U * s) := by gcongr
      _ = (16 * U) * s := by ring
  have h := Real.exp_le_exp.mpr hlog
  rw [hdlog, Real.exp_log (div_pos hM hs)] at h
  exact (div_le_iff₀ hs).mp h

private theorem radius_lower_of_adjacent
    {c : ℂ} {Γ : Set ℂ} (hrec : Recurs c)
    (hΓ : PuzzleBoundary c Γ) (hanti : Antitone (centralRadius c Γ))
    {k : ℝ} (hk : 0 < k)
    (hnormal : ∀ p, Specs.YeChenExp.MRegime.StrictRecord c p →
      b c p = ENNReal.ofReal ‖a c p‖ →
      MapsTo ((f c)^[p]) (ball (0 : ℂ) (k * (b c p).toReal))
        (ball (0 : ℂ) (2 * (b c p).toReal)))
    {A : ℝ} (hA : 0 < A) (hadj : ∀ p, 2 ≤ p → Specs.YeChenExp.MRegime.StrictRecord c p →
      b c p = ENNReal.ofReal ‖a c p‖ →
      (b c (p - 1)).toReal ≤ A * (b c p).toReal) :
    ∃ L : ℝ, 0 < L ∧ ∀ N, 1 ≤ N → L * (b c N).toReal ≤ centralRadius c Γ N := by
  have havo := recurs_centralOrbitAvoids hΓ hrec
  have hR0 : 0 < centralRadius c Γ 0 := conformalRadius_pos (centralRiemann hΓ havo 0)
  have hb₁ : 0 < (b c 1).toReal := returnMin_toReal_pos hΓ.1 le_rfl
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.mp hrec).2
    (ENNReal.ofReal (centralRadius c Γ 0 / 8)) (ENNReal.ofReal_pos.mpr (by positivity)))
  let L₀ := centralRadius c Γ K / (b c 1).toReal
  have hL₀ : 0 < L₀ := div_pos (conformalRadius_pos (centralRiemann hΓ havo K)) hb₁
  refine ⟨min (k / A) L₀, lt_min (div_pos hk hA) hL₀, ?_⟩
  intro N hN
  have hbN : 0 < (b c N).toReal := returnMin_toReal_pos hΓ.1 hN
  by_cases hKN : K ≤ N
  · obtain ⟨p, hNp, hp, hprev, hpval⟩ := nextStrictRecord hΓ.1 hrec hN
    have hsmall := hK p (hKN.trans hNp.le)
    have hsmall' := ENNReal.toReal_lt_toReal (returnMin_finite hp.1) ENNReal.ofReal_ne_top |>.mpr hsmall
    rw [ENNReal.toReal_ofReal (by positivity)] at hsmall'
    have hrad := strictRecord_radius_lower hΓ havo hk hp.1 (hnormal p hp hpval) (by linarith)
    have hbound := hadj p (by omega) hp hpval
    rw [hprev] at hbound
    calc
      min (k / A) L₀ * (b c N).toReal ≤ (k / A) * (b c N).toReal :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hbN.le
      _ ≤ k * (b c p).toReal := by
        calc
          _ ≤ (k / A) * (A * (b c p).toReal) :=
            mul_le_mul_of_nonneg_left hbound (div_pos hk hA).le
          _ = _ := by field_simp
      _ ≤ centralRadius c Γ p := hrad
      _ ≤ centralRadius c Γ N := hanti hNp.le
  · have hbn1 := ENNReal.toReal_mono (returnMin_finite (c := c) le_rfl)
      (returnMin_antitone c hN)
    calc
      min (k / A) L₀ * (b c N).toReal ≤ L₀ * (b c N).toReal :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hbN.le
      _ ≤ L₀ * (b c 1).toReal := mul_le_mul_of_nonneg_left hbn1 hL₀.le
      _ = centralRadius c Γ K := by dsimp [L₀]; field_simp
      _ ≤ centralRadius c Γ N := hanti (by omega)

/-- The central radius comparison from the record height and normality bounds. -/
theorem radius_compare_conditional
    (hHeight : Specs.YeChenExp.MRecordHeight.record_height_bound_type)
    (hNormal : Specs.YeChenExp.MRecordNormal.record_normal_type) :
    Specs.YeChenExp.MRadiusCompare.radius_compare_type := by
  intro c μ Γ hreg hΓ
  have hJ : (0 : ℂ) ∈ J c := by
    change (0 : ℂ) ∈ Specs.YeChenExp.Julia.J c
    rw [hreg.1.2.1]
    exact mem_univ _
  have hanti := (centralRadius_tendsto_zero hΓ hJ (recurs_centralOrbitAvoids hΓ hreg.2)).1
  obtain ⟨U, hU, hupper⟩ := radius_upper hHeight hreg hΓ hanti
  obtain ⟨k, hk, hnormal⟩ := strictRecord_iterate_bound hNormal hΓ.1 hreg
  obtain ⟨A, hA, hadj⟩ := strictRecord_previous_bound hΓ
    (recurs_centralOrbitAvoids hΓ hreg.2) hk hU hupper hnormal
  obtain ⟨L, hL, hlower⟩ := radius_lower_of_adjacent hreg.2 hΓ hanti hk hnormal hA hadj
  exact ⟨L, U, hL, hU, fun N hN => ⟨hlower N hN, hupper N hN⟩⟩

end YeChenExp

theorem _root_.«YeChenExp».«radius_compare» : _root_.«Specs».«YeChenExp».«MRadiusCompare».«radius_compare_type» :=
  @_root_.«YeChenExp».«radius_compare_conditional» (@_root_.«YeChenExp».«record_height_bound») (@_root_.«YeChenExp».«record_normal»)
