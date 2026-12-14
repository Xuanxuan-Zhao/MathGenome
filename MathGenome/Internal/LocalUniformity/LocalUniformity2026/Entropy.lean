import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Entropy

open Filter Set
open scoped ENat NNReal

namespace LocalUniformity

namespace Entropy

noncomputable section

abbrev orbitDistance := @LocalUniformity.orbitDistance
abbrev orbitBall := @LocalUniformity.orbitBall
abbrev orbitBallCoverNumber := @LocalUniformity.orbitBallCoverNumber
abbrev joinedCover := @LocalUniformity.joinedCover
abbrev joinedCoverNumber := @LocalUniformity.joinedCoverNumber
abbrev SubexponentialCoverGrowth := LocalUniformity.SubexponentialCoverGrowth
abbrev HasZeroOpenCoverEntropy := @LocalUniformity.HasZeroOpenCoverEntropy
abbrev HasZeroOrbitBallEntropy := @LocalUniformity.HasZeroOrbitBallEntropy

end
end Entropy

section Metric

variable {Y : Type*} [MetricSpace Y]

theorem mem_orbitBall (T : Y → Y) (J : ℕ) {δ : ℝ} (hδ : 0 < δ) (x y : Y) :
    y ∈ orbitBall T J δ x ↔ ∀ j < J, dist ((T^[j]) y) ((T^[j]) x) < δ := by
  let r : ℝ≥0 := ⟨δ, hδ.le⟩
  have hr : ⊥ < r := hδ
  change ((Finset.range J).sup (fun j => nndist ((T^[j]) x) ((T^[j]) y))) < r ↔ _
  rw [Finset.sup_lt_iff hr]
  simp only [Finset.mem_range]
  change (∀ j < J, dist ((T^[j]) x) ((T^[j]) y) < δ) ↔ _
  simp only [dist_comm]

private theorem orbitBallCoverNumber_eq (T : Y → Y) (δ : ℝ) (hδ : 0 < δ) (J : ℕ) :
    orbitBallCoverNumber T δ J =
      Dynamics.coverMincard T univ {p : Y × Y | dist p.1 p.2 < δ} J := by
  have cover_iff (s : Finset Y) :
      ((univ : Set Y) ⊆ ⋃ x ∈ s, orbitBall T J δ x) ↔
        Dynamics.IsDynCoverOf T univ {p : Y × Y | dist p.1 p.2 < δ} J s := by
    simp only [subset_def, mem_iUnion, exists_prop, Dynamics.IsDynCoverOf, SetRel.IsCover,
      Finset.mem_coe, Dynamics.mem_dynEntourage, mem_ofPred_eq, mem_orbitBall T J hδ]
  simp only [orbitBallCoverNumber, Dynamics.coverMincard, cover_iff]

theorem exists_min_orbitBallCover [CompactSpace Y] (T : Y → Y) (δ : ℝ) (hδ : 0 < δ) (J : ℕ) :
    ∃ s : Finset Y, (univ : Set Y) ⊆ ⋃ x ∈ s, orbitBall T J δ x ∧
      (s.card : ℕ∞) = orbitBallCoverNumber T δ J := by
  rw [orbitBallCoverNumber_eq T δ hδ J]
  let U : SetRel Y Y := {p : Y × Y | dist p.1 p.2 < δ}
  have hU := (Metric.uniformity_basis_dist (α := Y)).mem_of_mem hδ
  have hfin := Dynamics.coverMincard_finite_of_isCompact_invariant
    (T := T) (U := U) isCompact_univ (mapsTo_univ T univ) hU J
  obtain ⟨s, hs, hmin⟩ := (Dynamics.coverMincard_finite_iff T univ U J).mp hfin
  refine ⟨s, ?_, hmin⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := hs hy
  exact mem_iUnion₂.2 ⟨x, hx, (mem_orbitBall T J hδ x y).2 (Dynamics.mem_dynEntourage.1 hxy)⟩

private theorem joinedSubcover_of_orbitBallCover (T : Y → Y) (A : Finset (Set Y))
    {δ : ℝ} (hδ : 0 < δ)
    (hLeb : ∀ x : Y, ∃ U ∈ A, Metric.ball x δ ⊆ U) (J : ℕ)
    (s : Finset Y) (hs : (univ : Set Y) ⊆ ⋃ x ∈ s, orbitBall T J δ x) :
    ∃ t : Finset (Set Y), (↑t : Set (Set Y)) ⊆ joinedCover T A J ∧
      (univ : Set Y) ⊆ ⋃₀ (↑t : Set (Set Y)) ∧ t.card ≤ s.card := by
  classical
  have h (x : Y) : ∃ B ∈ joinedCover T A J, orbitBall T J δ x ⊆ B := by
    have hj (j : Fin J) : ∃ U : {U : Set Y // U ∈ A}, Metric.ball ((T^[j.val]) x) δ ⊆ U.val := by
      obtain ⟨U, hU, hsub⟩ := hLeb ((T^[j.val]) x)
      exact ⟨⟨U, hU⟩, hsub⟩
    choose w hw using hj
    refine ⟨_, mem_range_self w, fun y hy => mem_iInter.2 fun j => ?_⟩
    exact hw j ((mem_orbitBall T J hδ x y).1 hy j j.isLt)
  choose B hB hsub using h
  refine ⟨s.image B, ?_, ?_, Finset.card_image_le⟩
  · intro W hW
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hW
    exact hB x
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hs hy)
    exact mem_sUnion.2 ⟨B x, Finset.mem_image_of_mem B hx, hsub x hyx⟩

theorem exists_min_joinedSubcover [CompactSpace Y] (T : Y → Y) (A : Finset (Set Y))
    (hopen : ∀ U ∈ A, IsOpen U) (hA : (univ : Set Y) ⊆ ⋃₀ (↑A : Set (Set Y))) (J : ℕ) :
    ∃ s : Finset (Set Y), (↑s : Set (Set Y)) ⊆ joinedCover T A J ∧
      (univ : Set Y) ⊆ ⋃₀ (↑s : Set (Set Y)) ∧ (s.card : ℕ∞) = joinedCoverNumber T A J := by
  obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ hopen hA
  obtain ⟨s, hs, _⟩ := exists_min_orbitBallCover T δ hδ J
  obtain ⟨t, ht, hcover, _⟩ :=
    joinedSubcover_of_orbitBallCover T A hδ (fun x => hLeb x (mem_univ x)) J s hs
  let P (t : Finset (Set Y)) := (↑t : Set (Set Y)) ⊆ joinedCover T A J ∧
    (univ : Set Y) ⊆ ⋃₀ (↑t : Set (Set Y))
  have : Nonempty {t // P t} := ⟨⟨t, ht, hcover⟩⟩
  obtain ⟨m, hm⟩ := ENat.exists_eq_iInf (fun m : {t // P t} => (m.val.card : ℕ∞))
  refine ⟨m.val, m.property.1, m.property.2, ?_⟩
  change (m.val.card : ℕ∞) = ⨅ t, ⨅ (_ : P t), (t.card : ℕ∞)
  rw [iInf_subtype']
  exact hm

private theorem subexponentialCoverGrowth_mono {N M : ℕ → ℕ∞}
    (h : ∀ J, N J ≤ M J) (hM : SubexponentialCoverGrowth M) : SubexponentialCoverGrowth N :=
  fun ε hε => (hM ε hε).mono fun J hJ => (ENat.toENNReal_mono (h J)).trans hJ

private theorem orbitBallCover_of_joinedSubcover [Nonempty Y] (T : Y → Y)
    (A : Finset (Set Y)) (δ : ℝ) (hδ : 0 < δ)
    (hsmall : ∀ U ∈ A, ∀ x ∈ U, ∀ y ∈ U, dist y x < δ)
    (J : ℕ) (s : Finset (Set Y)) (hs : (↑s : Set (Set Y)) ⊆ joinedCover T A J)
    (hcover : (univ : Set Y) ⊆ ⋃₀ (↑s : Set (Set Y))) :
    orbitBallCoverNumber T δ J ≤ s.card := by
  classical
  let center (B : Set Y) := if h : B.Nonempty then h.choose else Classical.arbitrary Y
  have hcenter {B : Set Y} (h : B.Nonempty) : center B ∈ B := by
    simpa only [center, dite_eq_left h] using h.choose_spec
  refine (iInf₂_le (s.image center) ?_).trans (by exact_mod_cast Finset.card_image_le)
  intro y hy
  obtain ⟨B, hB, hyB⟩ := mem_sUnion.1 (hcover hy)
  have hcB := hcenter ⟨y, hyB⟩
  refine mem_iUnion₂.2 ⟨center B, Finset.mem_image_of_mem center hB, ?_⟩
  obtain ⟨w, rfl⟩ := hs hB
  refine (mem_orbitBall T J hδ _ _).2 fun j hj => ?_
  exact hsmall (w ⟨j, hj⟩).val (w ⟨j, hj⟩).property _ (mem_iInter.1 hcB ⟨j, hj⟩)
    _ (mem_iInter.1 hyB ⟨j, hj⟩)

theorem orbitBallEntropy_iff_openCoverEntropy [CompactSpace Y] [Nonempty Y]
    (T : Y → Y) (_hT : Continuous T) :
    HasZeroOrbitBallEntropy T ↔ HasZeroOpenCoverEntropy T := by
  classical
  constructor
  · intro h A hopen hA
    obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ hopen hA
    refine subexponentialCoverGrowth_mono (fun J => ?_) (h δ hδ)
    obtain ⟨s, hs, hmin⟩ := exists_min_orbitBallCover T δ hδ J
    obtain ⟨t, ht, hcover, hcard⟩ :=
      joinedSubcover_of_orbitBallCover T A hδ (fun x => hLeb x (mem_univ x)) J s hs
    rw [← hmin]
    exact (iInf₂_le t ⟨ht, hcover⟩).trans (by exact_mod_cast hcard)
  · intro h δ hδ
    have hr : 0 < δ / 2 := half_pos hδ
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (fun x : Y => Metric.ball x (δ / 2)) (fun _ => Metric.isOpen_ball)
      (fun y _ => mem_iUnion.2 ⟨y, Metric.mem_ball_self hr⟩)
    let A := s.image fun x => Metric.ball x (δ / 2)
    have hopen : ∀ U ∈ A, IsOpen U := by
      intro U hU
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hU
      exact Metric.isOpen_ball
    have hA : (univ : Set Y) ⊆ ⋃₀ (↑A : Set (Set Y)) := by
      intro y hy
      obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hs hy)
      exact mem_sUnion.2 ⟨_, Finset.mem_image_of_mem _ hx, hxy⟩
    have hsmall : ∀ U ∈ A, ∀ x ∈ U, ∀ y ∈ U, dist y x < δ := by
      intro U hU x hx y hy
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hU
      have hyz := Metric.mem_ball.1 hy
      have hzx := dist_comm x z ▸ Metric.mem_ball.1 hx
      exact (dist_triangle y z x).trans_lt ((add_lt_add hyz hzx).trans_le (add_halves δ).le)
    refine subexponentialCoverGrowth_mono (fun J => ?_) (h A hopen hA)
    obtain ⟨t, ht, hcover, hmin⟩ := exists_min_joinedSubcover T A hopen hA J
    rw [← hmin]
    exact orbitBallCover_of_joinedSubcover T A δ hδ hsmall J t ht hcover

private theorem subexponentialCoverGrowth_iff (N : ℕ → ℕ∞) :
    SubexponentialCoverGrowth N ↔ ExpGrowth.expGrowthSup (fun J => (N J).toENNReal) ≤ 0 := by
  have h_exp (ε : ℝ) (J : ℕ) :
      EReal.exp ((ε : EReal) * (J : EReal)) = ENNReal.ofReal (Real.exp (ε * J)) := by
    rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]
  constructor
  · intro h
    by_contra! hpos
    obtain ⟨ε, hε, hlt⟩ := EReal.lt_iff_exists_real_btwn.1 hpos
    exact hlt.not_ge (Eventually.expGrowthSup_le ((h ε (by exact_mod_cast hε)).mono
      fun J hJ => (h_exp ε J).symm ▸ hJ))
  · intro h ε hε
    exact ((ExpGrowth.expGrowthSup_le_iff.1 h) ε (by exact_mod_cast hε)).mono
      fun J hJ => (h_exp ε J) ▸ hJ

theorem orbitBallEntropy_iff_coverEntropy [CompactSpace Y] [Nonempty Y]
    (T : Y → Y) (_hT : Continuous T) :
    HasZeroOrbitBallEntropy T ↔ Dynamics.coverEntropy T univ = 0 := by
  rw [le_antisymm_iff, and_iff_left (Dynamics.coverEntropy_nonneg T univ_nonempty),
    Dynamics.coverEntropy_eq_iSup_basis Metric.uniformity_basis_dist]
  unfold HasZeroOrbitBallEntropy
  rw [iSup₂_le_iff]
  refine forall₂_congr fun δ hδ => ?_
  rw [subexponentialCoverGrowth_iff, Dynamics.coverEntropyEntourage]
  simp only [orbitBallCoverNumber_eq T δ hδ]

end Metric
end LocalUniformity
