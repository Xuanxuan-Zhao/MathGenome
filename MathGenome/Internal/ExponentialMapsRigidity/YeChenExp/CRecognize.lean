import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CRecognize
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CActive
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CForward

open Filter Function Metric Set
open scoped Topology

namespace YeChenExp

open private restrict_history identify_of_close_returns from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CForward

private theorem scaled_displacement {e : ℝ} (he : 0 < e) (g : ℂ → ℂ) (z : ℂ) :
    ‖g ((e : ℂ) * z) / (e : ℂ) - z‖ =
      ‖g ((e : ℂ) * z) - (e : ℂ) * z‖ / e := by
  rw [div_sub' (Complex.ofReal_ne_zero.mpr he.ne'), norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos he]

private theorem eventually_displacement {ι : Type} {l : Filter ι} {e : ι → ℝ}
    {g : ι → ℂ → ℂ} {s R : ℝ}
    (he : ∀ᶠ i in l, 0 < e i) (hRs : R < s)
    (hlim : Specs.YeChenExp.Limits.CompactConvergesOn l
      (fun _ => Specs.YeChenExp.Base.disk 0 s) (Specs.YeChenExp.Base.disk 0 s)
      (fun i z => g i ((e i : ℂ) * z) / (e i : ℂ)) id)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ z ∈ ball (0 : ℂ) (R * e i), ‖g i z - z‖ ≤ ε * e i := by
  have hcompact := (hlim (isCompact_closedBall 0 R) (closedBall_subset_ball hRs)).2
  filter_upwards [he, Metric.tendstoUniformlyOn_iff.mp hcompact ε hε] with i hei hclose
  intro z hz
  have hne : (e i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hei.ne'
  let w := z / (e i : ℂ)
  have hw : w ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall, dist_zero_right]
    dsimp [w]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hei]
    rw [mem_ball, dist_zero_right] at hz
    exact (div_le_iff₀ hei).mpr hz.le
  have hwz : (e i : ℂ) * w = z := mul_div_cancel₀ _ hne
  have h := hclose w hw
  rw [dist_comm, dist_eq_norm, id_eq, scaled_displacement hei, hwz] at h
  exact ((div_lt_iff₀ hei).mp h).le

private theorem conjugated_iterate (c : ℂ) (τ : ℂ ≃ᵃ[ℂ] ℂ) (j : ℕ) :
    (conjugatedMap τ (Specs.YeChenExp.Exp.f c))^[j] =
      Specs.YeChenExp.CWidthDef.affineForwardIterate c j τ τ.symm := by
  have h : Semiconj (⇑τ.symm) (Specs.YeChenExp.Exp.f c)
      (conjugatedMap τ (Specs.YeChenExp.Exp.f c)) := by
    intro z
    simp [conjugatedMap, Specs.YeChenExp.CHistoryDef.conjugatedMap]
  funext z
  change (conjugatedMap τ (Specs.YeChenExp.Exp.f c))^[j] z =
    τ.symm ((Specs.YeChenExp.Exp.f c)^[j] (τ z))
  simpa only [AffineEquiv.symm_apply_apply] using (h.iterate_right j (τ z)).symm

private theorem period_of_intersection {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m I d : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hadm : PuzzleAdmissible c Γ x q m)
    (hI : PuzzleActive c Γ x q m I) (hd : 1 ≤ d) (hdI : d < I)
    (hy : lagPoint c x q I ∈ lagPiece c Γ x q m (I - d)) :
    lagPiece c Γ x q m (I - d) = centralPiece c Γ (m + (I - d)) ∧
      leastPeriod c Γ (m + I) ≤ d := by
  have hprefix := PuzzleActive.centralPrefix hΓ hadm hI
  have hIcentral := (puzzleActive_iff hI.1 (hadm I hI.1)).mp hI
  have hmem : lagPoint c x q I ∈ centralPiece c Γ (m + I) := by
    change lagPoint c x q I ∈ Specs.YeChenExp.CPuzzleDef.centralPiece c Γ (m + I)
    rw [← hIcentral]
    exact mem_connectedComponentIn (hadm I hI.1)
  have hsub : centralPiece c Γ (m + I) ⊆ centralPiece c Γ (m + (I - d)) :=
    puzzlePiece_nested hΓ (by omega)
      ⟨0, mem_connectedComponentIn (hprefix _ le_rfl),
        mem_connectedComponentIn (hprefix _ (by omega))⟩
  have heq : lagPiece c Γ x q m (I - d) = centralPiece c Γ (m + (I - d)) :=
    (connectedComponentIn_eq hy).trans (connectedComponentIn_eq (hsub hmem)).symm
  have hjq : I - d ≤ q := (Nat.sub_le I d).trans hI.1
  have hpred := (puzzleActive_iff hjq (hadm _ hjq)).mpr heq
  have ha := (activeLag_predecessor hΓ hadm hI hd hdI.le).2.2.mp hpred
  have hn : 1 ≤ m + I := by omega
  have hperiod : PuzzlePeriod c Γ (m + I) d :=
    ⟨hd, by omega, by simpa only [show m + I - d = m + (I - d) by omega] using ha⟩
  exact ⟨heq, (leastPeriod_spec c Γ (m + I) hn (fun j hj => hprefix j (by omega))).2.2 d hperiod⟩

theorem recognize_shorter_inverse_branch :
    Specs.YeChenExp.CRecognize.recognize_shorter_inverse_branch_type := by
  intro ι l c Γ x q m I D d e τ h r rD H A scaled hΓ hr hrD hdata hlimD hshort
  let P := fun i => conjugatedMap (τ i) (Specs.YeChenExp.Exp.f c)
  have he : ∀ᶠ i in l, 0 < e i := hdata.mono fun _ hi => hi.1
  have hAc (i : ι) : A i (d i) = (P i)^[d i] := (conjugated_iterate c (τ i) (d i)).symm
  have hshort' : ∃ s > 0,
      Specs.YeChenExp.Limits.CompactConvergesOn l
        (fun _ => Specs.YeChenExp.Base.disk 0 s) (Specs.YeChenExp.Base.disk 0 s)
        (fun i => scaled i (H i (d i))) id ∨
      ((∀ᶠ i in l, d i ≤ D i) ∧
        Specs.YeChenExp.Limits.CompactConvergesOn l
          (fun _ => Specs.YeChenExp.Base.disk 0 s) (Specs.YeChenExp.Base.disk 0 s)
          (fun i => scaled i ((P i)^[d i])) id) := by
    rcases hshort with ⟨s, hs, hlim⟩ | ⟨hle, s, hs, hlim⟩
    · exact ⟨s, hs, Or.inl hlim⟩
    · exact ⟨s, hs, Or.inr ⟨hle, by simpa only [hAc] using hlim⟩⟩
  obtain ⟨s, hs, hlim⟩ := hshort'
  let R := min r (min rD s) / 2
  have hR : 0 < R := div_pos (lt_min hr (lt_min hrD hs)) (by norm_num)
  have hRle : R ≤ min r (min rD s) := by
    have := lt_min hr (lt_min hrD hs)
    dsimp [R]
    linarith
  have hRr : R ≤ r := hRle.trans (min_le_left _ _)
  have hRrD : R < rD := by
    have hle : min r (min rD s) ≤ rD := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [R]
    linarith
  have hRs : R < s := by
    have hle : min r (min rD s) ≤ s := (min_le_right _ _).trans (min_le_right _ _)
    dsimp [R]
    linarith
  have hanalytic (ε : ℝ) (hε : 0 < ε) (hεR : ε ≤ R / 400) :
      ∀ᶠ i in l,
        (∀ z ∈ ball 0 (R * e i / 4), ‖H i (d i) z - z‖ ≤ ε * e i) ∧
        ∀ j ≤ I i - d i,
          EqOn (h i (j + d i)) (h i j ∘ H i (d i)) (ball 0 (R * e i / 8)) := by
    have hshortBounds : ∀ᶠ i in l,
        (∀ z ∈ ball 0 (R * e i), ‖H i (d i) z - z‖ ≤ ε * e i) ∨
        (d i ≤ D i ∧ ∀ z ∈ ball 0 (R * e i), ‖(P i)^[d i] z - z‖ ≤ ε * e i) := by
      rcases hlim with hinv | ⟨hle, hforw⟩
      · exact (eventually_displacement he hRs hinv hε).mono fun _ hi => Or.inl hi
      · filter_upwards [hle, eventually_displacement he hRs hforw hε] with i hi hb
        exact Or.inr ⟨hi, hb⟩
    filter_upwards [hdata, eventually_displacement he hRrD hlimD hε, hshortBounds]
      with i hi hcloseD hcloseShort
    obtain ⟨hei, _, _, _, hD, hd, hdI, hhist, _, hshift⟩ := hi
    have hfull := affineInverseHistory_normalize _ _ _ _ _ hhist
    have hnorm := restrict_history hfull (s := R * e i) (mul_pos hR hei)
      (mul_le_mul_of_nonneg_right hRr hei.le)
    have hshift' (j : ℕ) (hj : j ≤ I i) :
        H i (j + D i) =ᶠ[𝓝 0] H i j ∘ H i (D i) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) (mul_pos hrD hei)] with z hz
      exact congrArg (⇑(τ i).symm) (hshift j hj hz)
    have hδ : ε * e i ≤ R * e i / 400 := by
      calc
        ε * e i ≤ (R / 400) * e i := mul_le_mul_of_nonneg_right hεR hei.le
        _ = R * e i / 400 := by ring
    have hrad : 0 < R * e i := mul_pos hR hei
    have hresult :
        (∀ z ∈ ball 0 (R * e i / 4), ‖H i (d i) z - z‖ ≤ ε * e i) ∧
        ∀ j ≤ I i - d i,
          EqOn (H i (j + d i)) (H i j ∘ H i (d i)) (ball 0 (R * e i / 8)) := by
      rcases hcloseShort with hclose | ⟨hdD, hclose⟩
      · have hprop := propagate_second_lag (P i) 0 (R * e i) (I i) (D i) (d i)
          (H i) hnorm hD hshift' hd hdI.le
          (fun z hz => (hclose z hz).trans (by linarith))
          (fun z hz => (hcloseD z hz).trans (by linarith))
        exact ⟨fun z hz => hclose z (ball_subset_ball (by linarith) hz),
          fun j hj => (hprop j (by omega)).mono (ball_subset_ball (by linarith))⟩
      · obtain ⟨_, _, hclose', hprop⟩ :=
          identify_of_close_returns hnorm hshift' hd hdD hdI.le hδ hcloseD hclose
        refine ⟨hclose', fun j hj => ?_⟩
        rw [show R * e i / 8 = (R * e i / 4) / 2 by ring]
        exact hprop j (by omega)
    refine ⟨hresult.1, fun j hj z hz => ?_⟩
    exact (τ i).symm.injective (hresult.2 j hj hz)
  have hsmall : 0 < R / 8 := by positivity
  refine ⟨R / 8, hsmall, ?_, ?_⟩
  · intro K _ hK
    refine ⟨Eventually.of_forall (fun _ => hK), ?_⟩
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    let ε := min (δ / 2) (R / 400)
    filter_upwards [he, hanalytic ε (lt_min (by positivity) (by positivity)) (min_le_right _ _)]
      with i hei hb
    intro z hz
    have hz' := hK hz
    change z ∈ ball (0 : ℂ) (R / 8) at hz'
    rw [mem_ball, dist_zero_right] at hz'
    have hball : (e i : ℂ) * z ∈ ball (0 : ℂ) (R * e i / 4) := by
      rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hei]
      calc
        e i * ‖z‖ < e i * (R / 8) := mul_lt_mul_of_pos_left hz' hei
        _ ≤ R * e i / 4 := by nlinarith [mul_pos hei hR]
    change dist (id z) (H i (d i) ((e i : ℂ) * z) / (e i : ℂ)) < δ
    rw [dist_comm, dist_eq_norm, id_eq, scaled_displacement hei]
    exact ((div_le_iff₀ hei).mpr (hb.1 _ hball)).trans_lt
      ((min_le_left _ _).trans_lt (by linarith))
  · filter_upwards [hdata, hanalytic (R / 400) (by positivity) le_rfl] with i hi hb
    obtain ⟨hei, hadm, hI, _, _, hd, hdI, _, hmarks, _⟩ := hi
    have hrad : 0 < R * e i := mul_pos hR hei
    have hIdent := hb.2 (I i - d i) le_rfl (mem_ball_self (by linarith : 0 < R * e i / 8))
    have hH0 : H i (d i) 0 ∈ ball 0 (r * e i) := by
      have hbound := hb.1 0 (mem_ball_self (by linarith : 0 < R * e i / 4))
      rw [sub_zero] at hbound
      rw [mem_ball, dist_zero_right]
      calc
        ‖H i (d i) 0‖ ≤ R / 400 * e i := hbound
        _ < R * e i := mul_lt_mul_of_pos_right (by linarith) hei
        _ ≤ r * e i := mul_le_mul_of_nonneg_right hRr hei.le
    have hy := (hmarks (I i - d i) (by omega)).2 hH0
    change h i (I i - d i + d i) 0 = h i (I i - d i) (H i (d i) 0) at hIdent
    rw [Nat.sub_add_cancel hdI.le, (hmarks (I i) (by omega)).1] at hIdent
    rw [← hIdent] at hy
    refine ⟨?_, period_of_intersection hΓ hadm hI hd hdI hy⟩
    simpa only [Specs.YeChenExp.Base.disk, show R / 8 * e i = R * e i / 8 by ring] using hb.2

end YeChenExp
