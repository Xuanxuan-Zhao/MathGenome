import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrGrowth
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiGrowthBlock
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiGrowthLate
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist

noncomputable section

open Set Function Filter
open scoped ENNReal Topology

namespace YeChenII

open DiskSpec CoverdefsSpec DegreeDefsSpec GermSpec MetricSpec RadiusSpec
open RatdefsSpec HistorySpec HiGrowthEarlySpec HiGrowthLateSpec HiGrowthBlockSpec
open TrGrowthSpec

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private thicknessData from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
open private iterate_holomorphic iterate_contract iterate_mark displacement component_of_bounded
  distance_triangle chain_in_disk from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiGrowthBlock
open private sphereSphericalDeriv_id from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.History
open private ratDerivNonneg image_distance_le from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios
open private lift_distance_witness from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Metric
open private cover_mapsTo from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius

namespace FinalWidth

attribute [local instance] sphericalSpace

private theorem mark_mem_julia {d : ℕ} {f : Rat d} (h : LevelHistory f)
    (i : Fin (h.length + 1)) : h.mark i ∈ DynSpec.juliaSet f := by
  change (f.val^[h.length - i.val]) h.source ∈ DynSpec.juliaSet f
  generalize h.length - i.val = k
  induction k with
  | zero => exact h.source_mem_julia
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (f.val^[k]) h.source ∈ f.val ⁻¹' DynSpec.juliaSet f
    rwa [juliaSet_preimage]

private theorem radii_shrink {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (data : LevelHistorySequence f u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in LimitSpec.freeFilter u, ∀ i, |(data.history n).radius i| < ε := by
  obtain ⟨k, hk⟩ := data.uniform_decay ε hε
  filter_upwards [data.base_tendsto.eventually_ge_atTop k] with n hn
  intro i
  exact hk n _ (hn.trans (Nat.le_add_right _ _)) _ (mark_mem_julia (data.history n) i)

private def backward {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (data : LevelHistorySequence f u) (hd : 2 ≤ d) (n : ℕ) :
    BackwardHistory f (data.history n).level (data.history n).length where
  degree_ge_two := hd
  system := LevelHistorySequence.history_system data n
  mark := (data.history n).mark
  mem_level := LevelHistory.mark_mem_level (data.history n)
  terminal_mem_julia := mark_mem_julia (data.history n) 0
  step := LevelHistory.mark_step (data.history n)

private theorem iterate_derivative {d : ℕ} (f : Rat d) (m : ℕ) (x : S) :
    0 ≤ sphereSphericalDeriv (ratIterate f m) x := by
  obtain ⟨g, hg⟩ := rat_iterate f m
  change 0 ≤ sphereSphericalDeriv (RatdefsSpec.ratIterate f m) x
  rw [← hg]
  exact ratDerivNonneg g x

private theorem iterate_derivative_mul {d : ℕ} (f : Rat d) {k j : ℕ} (hkj : k ≤ j)
    (x : S) :
    sphereSphericalDeriv (ratIterate f j) x =
      sphereSphericalDeriv (ratIterate f k) (ratIterate f (j-k) x) *
        sphereSphericalDeriv (ratIterate f (j-k)) x := by
  have h := Germs.derivative_norm_comp (M := .sphere) (N := .sphere) (P := .sphere) (iterate_holomorphic f (j-k))
    (iterate_holomorphic f k) (mapsTo_univ _ _) (mem_univ x)
  change sphereSphericalDeriv ((f.val^[k]) ∘ (f.val^[j-k])) x = _ at h
  rwa [← Function.iterate_add, Nat.add_sub_of_le hkj] at h

private theorem assemble {N : ℕ} (E : Finset ℕ) (P : (j : ℕ) → j ≤ N → ℕ → Prop)
    (start : P 0 (Nat.zero_le _) 0)
    (block : ∀ {k j t} (hj : j ≤ N) (hkj : k ≤ j),
      (∀ i ∈ E, k ≤ i → j ≤ i) → P k (hkj.trans hj) t → P j hj (t + 1))
    (step : ∀ {i t} (hi : i + 1 ≤ N), i ∈ E →
      P i (by omega) t → P (i+1) hi (t+1)) :
    ∀ j (hj : j ≤ N), P j hj (2 * (E.filter (· < j)).card + 1) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    let F := E.filter (· < j)
    change P j hj (2 * F.card + 1)
    by_cases hf : F.Nonempty
    · let i := F.max' hf
      have himem : i ∈ F := Finset.max'_mem F hf
      have ⟨hiE, hij⟩ := Finset.mem_filter.mp himem
      have hiN : i+1 ≤ N := by omega
      have hsplit : F = insert i (E.filter (· < i)) := by
        ext a
        simp only [F, Finset.mem_filter, Finset.mem_insert]
        constructor
        · intro ha
          have hai : a ≤ i := Finset.le_max' F a (Finset.mem_filter.mpr ha)
          rcases lt_or_eq_of_le hai with h | h
          · exact Or.inr ⟨ha.1, h⟩
          · exact Or.inl h
        · rintro (rfl | ⟨ha, hai⟩)
          · exact ⟨hiE, hij⟩
          · exact ⟨ha, hai.trans hij⟩
      have hcard : F.card = (E.filter (· < i)).card + 1 := by
        rw [hsplit, Finset.card_insert_of_notMem (by simp)]
      have htail : ∀ a ∈ E, i+1 ≤ a → j ≤ a := by
        intro a ha hia
        by_contra hn
        have hle : a ≤ i := Finset.le_max' F a (Finset.mem_filter.mpr ⟨ha, by omega⟩)
        omega
      have hresult := block hj (Nat.succ_le_of_lt hij) htail
        (step hiN hiE (ih i hij (by omega)))
      convert hresult using 1
      omega
    · have hempty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hf
      have hclean : ∀ i ∈ E, 0 ≤ i → j ≤ i := by
        intro i hi _
        by_contra hn
        have : i ∈ F := Finset.mem_filter.mpr ⟨hi, by omega⟩
        exact hf ⟨i, this⟩
      simpa [hempty] using block hj (Nat.zero_le _) hclean start

private def levelFamily {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (data : LevelHistorySequence f u) : Set (Set S) :=
  range fun p : ℕ × ℕ => LeveldefsSpec.levelDomain f (data.history p.1).seed p.2

private theorem level_mem {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (data : LevelHistorySequence f u) (n i : ℕ) :
    (data.history n).level i ∈ levelFamily data :=
  ⟨(n, (data.history n).base + i), rfl⟩

private theorem derivative_comparison {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    {u : FreeUltrafilter} (data : LevelHistorySequence f u) {η ε D : ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hD : 0 ≤ D) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ n m s, HasHistoryClearance (backward data hd n) η ε m s →
        ∀ z : S, hyperbolicDistance ((data.history n).level (data.history n).length)
          (data.history n).source z ≤ ENNReal.ofReal D →
          sphereSphericalDeriv (ratIterate f (data.history n).length) z ≤
            C * sphereSphericalDeriv (ratIterate f (data.history n).length) (data.history n).source := by
  classical
  let D₁ := D + 4
  have hD₁ : 0 ≤ D₁ := by dsimp [D₁]; positivity
  let 𝒰 := levelFamily data
  have h𝒰 : IsUniformlyThick 𝒰 := data.uniform_thickness
  obtain ⟨l, hl, geom⟩ := thicknessData h𝒰
  obtain ⟨_, b, _, hb, hbds⟩ := h𝒰.2
  obtain ⟨K₁, early⟩ := historyEarlyExceptionalCount f 𝒰 h𝒰 η ε D₁ hη hε hD₁
  obtain ⟨K₂, late⟩ := historyLateExceptionalCount f 𝒰 h𝒰 η ε D₁ hη hε hD₁
  obtain ⟨a, ha, clearance⟩ := historyCriticalClearance f 𝒰 h𝒰 η ε hη hε
  let L := b * (Real.exp (D / l) - 1)
  have hL : 0 ≤ L := mul_nonneg hb.le (by
    rw [sub_nonneg, ← Real.exp_zero]
    exact Real.exp_monotone (div_nonneg hD hl.le))
  obtain ⟨A, hA, cmpStep⟩ := ratDerivativeBoundAtScale f hd a L ha hL
  obtain ⟨_, _, B, _, _, hB, cmpBlock⟩ := hiGrowthBlock data D D₁ hD (by dsimp [D₁]; linarith)
  let Q := max A B
  have hQ : 1 ≤ Q := hB.trans (le_max_right _ _)
  refine ⟨Q ^ (2 * (K₁ + K₂) + 1), one_le_pow₀ hQ, ?_⟩
  intro n m s hclear z hz
  let h := data.history n
  let H := backward data hd n
  have hU : range h.level ⊆ 𝒰 := by
    rintro _ ⟨i, rfl⟩
    exact level_mem data n i
  have hyp (i : ℕ) := (geom _ (level_mem data n i)).1
  have hmark (i : Fin (h.length+1)) := LevelHistory.mark_mem_level h i
  let Early := Finset.univ.filter (IsEarlyExceptionalHistoryStep H D₁ m)
  let Late := Finset.univ.filter (IsLateExceptionalHistoryStep H D₁ m)
  let E := (Early ∪ Late).image (Fin.val : Fin h.length → ℕ)
  have hE : E.card ≤ K₁ + K₂ := by
    have hcard₁ : Early.card ≤ K₁ := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using early H hU m s hclear
    have hcard₂ : Late.card ≤ K₂ := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using late H hU m s hclear
    exact Finset.card_image_le.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hcard₁ hcard₂))
  have exceptional_mem {i : Fin h.length} {c : HistoryCriticalPoint f}
      (hc : IsExceptionalHistoryLabel H D₁ i c) : i.val ∈ E := by
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_union.mpr ?_, rfl⟩
    rcases lt_or_ge (i.succ.val : ℕ∞) (m c) with ht | ht
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc, ht⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc, ht⟩)
  let time (j : ℕ) (hj : j ≤ h.length) : Fin (h.length+1) := ⟨j, by omega⟩
  let y (j : ℕ) := ratIterate f (h.length - j) z
  have y_top : y h.length = z := by
    change (f.val^[h.length - h.length]) z = z
    simp
  have mark_top : h.mark (Fin.last h.length) = h.source := by
    simp [HiLevelSequenceSpec.LevelHistory.mark, RatdefsSpec.ratIterate]
  have hy {k j : ℕ} (hkj : k ≤ j) (hj : j ≤ h.length) :
      ratIterate f (j-k) (y j) = y k := by
    change (f.val^[j-k]) ((f.val^[h.length-j]) z) = _
    rw [← Function.iterate_add_apply, show j-k+(h.length-j) = h.length-k by omega]
    rfl
  have near (j : ℕ) (hj : j ≤ h.length) :
      hyperbolicDistance (h.level j) (h.mark (time j hj)) (y j) ≤ ENNReal.ofReal D := by
    have hz' : hyperbolicDistance (h.level h.length) (h.mark (Fin.last h.length)) z ≤
        ENNReal.ofReal D := by rw [mark_top]; exact hz
    have hzU : z ∈ h.level h.length :=
      connectedComponentIn_subset _ _ (component_of_bounded hz')
    have hc := iterate_contract h hj (hyp j) (hyp h.length)
      _ (hmark (Fin.last h.length)) _ hzU
    have hm := iterate_mark h (i := time j hj) (j := Fin.last h.length) hj
    change ratIterate f (h.length-j) (h.mark (Fin.last h.length)) = _ at hm
    rw [hm] at hc
    exact hc.trans hz'
  let P (j : ℕ) (hj : j ≤ h.length) (t : ℕ) : Prop :=
    sphereSphericalDeriv (ratIterate f j) (y j) ≤
      Q ^ t * sphereSphericalDeriv (ratIterate f j) (h.mark (time j hj))
  have combine {k j t : ℕ} (hj : j ≤ h.length) (hkj : k ≤ j)
      (hp : P k (hkj.trans hj) t)
      (hs : sphereSphericalDeriv (ratIterate f (j-k)) (y j) ≤
        Q * sphereSphericalDeriv (ratIterate f (j-k)) (h.mark (time j hj))) :
      P j hj (t+1) := by
    have hm := iterate_mark h (i := time k (hkj.trans hj)) (j := time j hj) hkj
    change ratIterate f (j-k) (h.mark (time j hj)) = _ at hm
    dsimp [P] at hp ⊢
    rw [iterate_derivative_mul f hkj (y j), hy hkj hj,
      iterate_derivative_mul f hkj (h.mark (time j hj)), hm]
    calc
      _ ≤ (Q ^ t * sphereSphericalDeriv (ratIterate f k) (h.mark (time k (hkj.trans hj)))) *
          (Q * sphereSphericalDeriv (ratIterate f (j-k)) (h.mark (time j hj))) :=
        mul_le_mul hp hs (iterate_derivative f _ _) (mul_nonneg (pow_nonneg (zero_le_one.trans hQ) _) (iterate_derivative f _ _))
      _ = _ := by rw [pow_succ]; ring
  have hall := assemble E P (by
    dsimp [P]
    simp only [pow_zero, one_mul]
    change DiskSpec.sphereSphericalDeriv id (y 0) ≤
      DiskSpec.sphereSphericalDeriv id (h.mark (time 0 (Nat.zero_le h.length)))
    rw [sphereSphericalDeriv_id, sphereSphericalDeriv_id]) (by
      intro k j t hj hkj hno hp
      apply combine hj hkj hp
      have hblock : IsNonexceptionalBlock h (time k (hkj.trans hj)) (time j hj) D₁ := by
        intro p hkp hpj c hc
        by_contra! hdist
        have hpN : 0 < p.val ∧ p.val ≤ h.length := by
          change k < p.val at hkp
          change p.val ≤ j at hpj
          omega
        let i : Fin h.length := ⟨p.val - 1, by omega⟩
        have hi : i.succ = p := Fin.ext (by change p.val - 1 + 1 = p.val; omega)
        have hlab : IsExceptionalHistoryLabel H D₁ i ⟨c, mem_univ _, hc.2⟩ := by
          change c ∈ h.level i.succ.val ∧
            hyperbolicDistance (h.level i.succ.val) (h.mark i.succ) c ≤ ENNReal.ofReal D₁
          rw [hi]
          exact ⟨hc.1, hdist⟩
        have hb := hno i.val (exceptional_mem hlab) (by
          change k < p.val at hkp
          change k ≤ p.val - 1
          omega)
        change p.val ≤ j at hpj
        change j ≤ p.val - 1 at hb
        omega
      exact ((cmpBlock n (time k (hkj.trans hj)) (time j hj) hkj hblock).2 _ (near j hj)).2.2.1.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (iterate_derivative f _ _))) (by
      intro i t hi _ hp
      apply combine hi (Nat.le_succ _) hp
      let j := time (i+1) hi
      have hdist := displacement hl (hyp (i+1)) (geom _ (level_mem data n (i+1))).2.1
        (fun x hx => ⟨(geom _ (level_mem data n (i+1))).2.2 x hx,
          (hbds _ (level_mem data n (i+1))).2 x hx |>.2⟩)
        (hmark j) hD (near (i+1) hi)
      obtain ⟨π, hπ⟩ := (hyp (i+1)).2 _ (hmark j)
      have hr : 0 < h.radius j := (pointedDiskCover_radius (M := .sphere) hπ).2
      have hcl := clearance H hU m s hclear j (by change 1 ≤ i+1; omega)
      rw [show i+1-i = 1 by omega]
      change sphereSphericalDeriv f.val (y (i+1)) ≤ Q * sphereSphericalDeriv f.val (h.mark j)
      exact (cmpStep _ _ _ hr hcl hdist).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (ratDerivNonneg f _)))
  have hend := hall h.length le_rfl
  have hbound := (Finset.card_filter_le E (· < h.length)).trans hE
  change sphereSphericalDeriv (ratIterate f h.length) (y h.length) ≤ _ at hend
  have htime : time h.length le_rfl = Fin.last h.length := Fin.ext rfl
  simp only [htime, y_top, mark_top] at hend
  exact hend.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ (by omega))
    (iterate_derivative f _ _))

/-- Project a subdivided radial segment in the universal cover. The short
spherical geodesics between consecutive points stay in the larger hyperbolic
ball, where the derivative bound can be used. -/
private theorem image_bound {𝒰 : Set (Set S)} (h𝒰 : IsUniformlyThick 𝒰)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ M : ℝ, 0 < M ∧
      ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ z : S,
        hyperbolicDistance U x z ≤ ENNReal.ofReal D →
        ∀ (F : S → S) (T : ℝ), 0 ≤ T → SphereHolomorphicOn univ F →
          (∀ w, hyperbolicDistance U x w ≤ ENNReal.ofReal (D+1) →
            sphereSphericalDeriv F w ≤ T) →
          sphericalDist (F z) (F x) ≤ M * coveringRadius U x * T := by
  obtain ⟨l, hl, geom⟩ := thicknessData h𝒰
  obtain ⟨_, b, _, hb, hbds⟩ := h𝒰.2
  obtain ⟨κ₀, J, hκ₀, hJ, small⟩ := thick_smallBall h𝒰
  obtain ⟨A, hA, rad⟩ := thick_radiusComparable h𝒰 D hD
  let κ := min κ₀ (1 / J)
  have hκ : 0 < κ := lt_min hκ₀ (by positivity)
  have hκJ : J * κ ≤ 1 := by
    calc
      _ ≤ J * (1 / J) := mul_le_mul_of_nonneg_left (min_le_right _ _) hJ.le
      _ = 1 := by field_simp
  have ht : Tendsto (fun s : ℝ => b * (Real.exp (s / l) - 1)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => b * (Real.exp (s / l) - 1)) :=
      continuous_const.mul ((Real.continuous_exp.comp (continuous_id.div_const l)).sub continuous_const)
    simpa using hc.continuousAt (x := 0).tendsto
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp (ht.eventually_lt_const hκ)
  let e := δ / 2
  have he : 0 < e := by positivity
  have hsmall : b * (Real.exp (e / l) - 1) < κ :=
    hδ' (by rw [Real.dist_eq, sub_zero, abs_of_pos he]; dsimp [e]; linarith)
  obtain ⟨N, hN, subdivide⟩ := chain_in_disk D hD e he
  refine ⟨(N : ℝ) * (κ * A), by positivity, ?_⟩
  intro U hU x hx z hz F T hT hF hder
  have hyp := (geom U hU).1
  have comp := (geom U hU).2.1
  obtain ⟨π, hπ⟩ := hyp.2 x hx
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self one_pos
  obtain ⟨w, hw, hdistw⟩ := (lift_distance_witness distance_lift (M := .sphere)
    hπ ⟨0,hzero⟩ (component_of_bounded hz)).1
  have hwd : SchwarzSpec.diskDistance 0 w ≤ D := by
    change hyperbolicDistance U (π 0) z = _ at hdistw
    rw [hπ.2.2] at hdistw
    exact (ENNReal.ofReal_le_ofReal_iff hD).mp (hdistw ▸ hz)
  obtain ⟨a, ha0, haN, ha, hstep⟩ := subdivide w w.property hwd
  have hmap : MapsTo π unitDisk (connectedComponentIn U x) :=
    cover_mapsTo (M := .plane) (N := .sphere) hπ.2.1
  have hc {v w : ℂ} (hv : v ∈ unitDisk) (hw : w ∈ unitDisk) :
      hyperbolicDistance U (π v) (π w) ≤ ENNReal.ofReal (SchwarzSpec.diskDistance v w) :=
    (lift_distance_witness distance_lift (M := .sphere) hπ ⟨v,hv⟩ (hmap hw)).2 ⟨w,hw⟩ rfl
  let p (i : ℕ) := π (a i)
  have hp0 : p 0 = x := by dsimp [p]; rw [ha0, hπ.2.2]
  have hpN : p N = z := by dsimp [p]; rw [haN]; exact hw
  have hpdist (i : ℕ) (hi : i ≤ N) : hyperbolicDistance U x (p i) ≤ ENNReal.ofReal D := by
    rw [← hπ.2.2]
    exact (hc hzero (ha i hi).1).trans (ENNReal.ofReal_le_ofReal (ha i hi).2)
  have step (i : ℕ) (hi : i < N) :
      dist (F (p i)) (F (p (i+1))) ≤ κ * A * coveringRadius U x * T := by
    have hpU := connectedComponentIn_subset _ _ (hmap (ha i hi.le).1)
    have hrpos : 0 < coveringRadius U (p i) := by
      obtain ⟨π', hπ'⟩ := hyp.2 _ hpU
      exact (pointedDiskCover_radius (M := .sphere) hπ').2
    have hradius := (rad U hU x hx (p i) hpU (hpdist i hi.le)).2
    have hclose := (hc (ha i hi.le).1 (ha (i+1) hi).1).trans
      (ENNReal.ofReal_le_ofReal (hstep i hi).le)
    have hd := displacement hl hyp comp (fun v hv =>
      ⟨(geom U hU).2.2 v hv, (hbds U hU).2 v hv |>.2⟩) hpU he.le hclose
    have hsphere : dist (p i) (p (i+1)) < κ * coveringRadius U (p i) := by
      rw [sphericalSpace_dist]
      exact hd.trans_lt (mul_lt_mul_of_pos_right hsmall hrpos)
    obtain ⟨hsub, hball⟩ := small U hU (p i) hpU κ hκ (min_le_left _ _)
    have hlocal (w : S) (hw : dist (p i) w ≤ dist (p i) (p (i+1))) :
        sphereSphericalDeriv F w ≤ T := by
      have hwball : w ∈ sphericalDisk (p i) (κ * coveringRadius U (p i)) := by
        change sphericalDist (p i) w < _
        rw [← sphericalSpace_dist]
        exact hw.trans_lt hsphere
      have hpball : p i ∈ sphericalDisk (p i) (κ * coveringRadius U (p i)) := by
        change sphericalDist (p i) (p i) < _
        rw [← sphericalSpace_dist, dist_self]
        exact mul_pos hκ hrpos
      have hwcomp := hsub hwball
      have hpcomp := component_of_bounded (hpdist i hi.le)
      rw [← connectedComponentIn_eq hpcomp] at hwcomp
      have htri := (distance_triangle hyp hx hpcomp hwcomp).trans
        (add_le_add (hpdist i hi.le) ((hball _ hpball _ hwball).trans
          (ENNReal.ofReal_le_ofReal hκJ)))
      rw [← ENNReal.ofReal_add hD zero_le_one] at htri
      exact hder w htri
    have himg := image_distance_le hF hlocal
    calc
      _ ≤ T * dist (p i) (p (i+1)) := himg
      _ ≤ T * (κ * coveringRadius U (p i)) := mul_le_mul_of_nonneg_left hsphere.le hT
      _ ≤ T * (κ * (A * coveringRadius U x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hradius hκ.le) hT
      _ = _ := by ring
  let C := κ * A * coveringRadius U x * T
  have walk (i : ℕ) (hi : i ≤ N) : dist (F (p i)) (F (p 0)) ≤ (i : ℝ) * C := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        _ ≤ dist (F (p (i+1))) (F (p i)) + dist (F (p i)) (F (p 0)) :=
          dist_triangle _ _ _
        _ ≤ C + (i : ℝ) * C := by
          rw [dist_comm (F (p (i+1))) (F (p i))]
          exact add_le_add (step i (by omega)) (ih (by omega))
        _ = _ := by push_cast; ring
  have hfinal := walk N le_rfl
  rw [hp0, hpN, sphericalSpace_dist] at hfinal
  exact hfinal.trans_eq (by dsimp [C]; ring)

end FinalWidth

theorem trGrowth : trGrowth_type := by
  intro d f hd u data η ε D hη hε hD
  obtain ⟨Q, hQ, hcompare⟩ := FinalWidth.derivative_comparison f hd data hη hε
    (show 0 ≤ D + 1 by positivity)
  have h𝒰 : IsUniformlyThick (FinalWidth.levelFamily data) := data.uniform_thickness
  obtain ⟨M, hM, hdist⟩ := FinalWidth.image_bound h𝒰 hD
  refine ⟨max Q (M * Q), (zero_lt_one.trans_le hQ).trans_le (le_max_left _ _), ?_⟩
  intro n m s h hclear z hz
  have hc : HasHistoryClearance (FinalWidth.backward data hd n) η ε m s := ⟨hη, hε, hclear⟩
  let F := ratIterate f h.length
  have hB : ∀ w, hyperbolicDistance (h.level h.length) h.source w ≤ ENNReal.ofReal (D+1) →
      sphereSphericalDeriv F w ≤ Q * sphereSphericalDeriv F h.source :=
    hcompare n m s hc
  have hnonneg := FinalWidth.iterate_derivative f h.length h.source
  refine ⟨(hB z (hz.trans (ENNReal.ofReal_le_ofReal (by linarith)))).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hnonneg), ?_⟩
  have hv : h.source ∈ h.level h.length := h.source_mem_level
  have hb := hdist _ (FinalWidth.level_mem data n h.length) h.source hv z hz F _
    (mul_nonneg (zero_le_one.trans hQ) hnonneg) (iterate_holomorphic f h.length) hB
  change sphericalDist (F z) (F h.source) ≤
    M * coveringRadius (h.level h.length) h.source * (Q * sphereSphericalDeriv F h.source) at hb
  have hx : F h.source = h.mark 0 := by
    change F h.source = RatdefsSpec.ratIterate f (h.length - 0) h.source
    rw [Nat.sub_zero]
    rfl
  rw [hx] at hb
  have hw : h.width (Fin.last h.length) =
      coveringRadius (h.level h.length) h.source * sphereSphericalDeriv F h.source := by
    have hm : h.mark (Fin.last h.length) = h.source := by
      simp [HiLevelSequenceSpec.LevelHistory.mark, RatdefsSpec.ratIterate]
    change coveringRadius (h.level h.length) (h.mark (Fin.last h.length)) *
      sphereSphericalDeriv F (h.mark (Fin.last h.length)) = _
    rw [hm]
  have hwidth : 0 ≤ h.width (Fin.last h.length) := by
    obtain ⟨π, hπ⟩ := ((thicknessData h𝒰).choose_spec.2 _ (FinalWidth.level_mem data n h.length)).1.2 _ hv
    rw [hw]
    exact mul_nonneg (pointedDiskCover_radius (M := .sphere) hπ).2.le hnonneg
  calc
    _ ≤ M * coveringRadius (h.level h.length) h.source * (Q * sphereSphericalDeriv F h.source) := hb
    _ = M * Q * h.width (Fin.last h.length) := by rw [hw]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hwidth

end YeChenII
