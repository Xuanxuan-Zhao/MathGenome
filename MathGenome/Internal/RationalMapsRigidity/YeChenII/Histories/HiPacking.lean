import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiPacking
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbLocal
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiNoTrap

noncomputable section

namespace YeChenII

open Set Function DiskSpec CoverdefsSpec RatdefsSpec HistorySpec HiPackingSpec

open private sphericalDist_triangle sphericalDist_comm from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private iterate_mem_of_preimage from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Julia
open private iterate_holomorphic history_mark_iterate thick_compl_nonempty
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios
open private history_segment_mark from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbLocal

private theorem separatedCenters (P : Finset S) {r : ℝ} (hr : 0 < r) :
    ∃ Q ⊆ P,
      (∀ x ∈ P, ∃ y ∈ Q, DiskSpec.sphericalDist x y < r) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → r ≤ DiskSpec.sphericalDist x y) := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | @insert x P hx ih =>
    obtain ⟨Q, hQP, hcover, hsep⟩ := ih
    by_cases h : ∃ y ∈ Q, DiskSpec.sphericalDist x y < r
    · refine ⟨Q, hQP.trans (Finset.subset_insert _ _), ?_, hsep⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact h
      · exact hcover z hz
    · push Not at h
      refine ⟨insert x Q, Finset.insert_subset_insert _ hQP, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · let : MetricSpace S := sphericalSpace
          refine ⟨z, Finset.mem_insert_self _ _, ?_⟩
          have hzero : DiskSpec.sphericalDist z z = 0 :=
            (sphericalSpace_dist z z).symm.trans (dist_self z)
          rwa [hzero]
        · obtain ⟨y, hy, hzy⟩ := hcover z hz
          exact ⟨y, Finset.mem_insert_of_mem hy, hzy⟩
      · intro z hz w hw hzw
        rcases Finset.mem_insert.mp hz with rfl | hzQ <;>
          rcases Finset.mem_insert.mp hw with rfl | hwQ
        · exact (hzw rfl).elim
        · exact h w hwQ
        · rw [sphericalDist_comm]
          exact h z hzQ
        · exact hsep z hzQ w hwQ hzw

private theorem labelsOfCover {X : Type*} {K : ℕ} (Q : Finset S) (hK : Q.card ≤ K)
    (p : X → S) {r : ℝ} (hcover : ∀ x, ∃ y ∈ Q, DiskSpec.sphericalDist (p x) y < r) :
    ∃ label : X → Fin K, ∀ x y, label x = label y → DiskSpec.sphericalDist (p x) (p y) < 2 * r := by
  classical
  choose c hc hdist using hcover
  let e := Fintype.equivFin (↥Q)
  let label : X → Fin K := fun x =>
    Fin.castLE (by simpa using hK) (e ⟨c x, hc x⟩)
  refine ⟨label, ?_⟩
  intro x y hxy
  have he : c x = c y := congrArg Subtype.val
    (e.injective (Fin.castLE_injective _ hxy))
  have ht := sphericalDist_triangle (p x) (c x) (p y)
  rw [sphericalDist_comm (c x) (p y)] at ht
  have hy := hdist y
  rw [← he] at hy
  linarith only [ht, hdist x, hy]

private theorem boundedSphericalCells (C θ : ℝ) (hC : 0 < C) (hθ : 0 < θ) :
    ∃ K : ℕ, ∀ (y : S) (s : ℝ), 0 < s →
      ∀ (X : Type) [Fintype X] (p : X → S),
        (∀ x, DiskSpec.sphericalDist y (p x) ≤ C * s) →
        ∃ label : X → Fin K, ∀ x z, label x = label z →
          DiskSpec.sphericalDist (p x) (p z) ≤ θ * s := by
  classical
  let : MetricSpace S := sphericalSpace
  let L : ℝ := C + 1 + θ / 4
  have hL : 0 < L := by dsimp [L]; positivity
  let s₀ := (Real.pi / 2) / L
  have hs₀ : 0 < s₀ := by dsimp [s₀]; positivity
  obtain ⟨Q₀, _, hfin, hcover⟩ := finite_cover_balls_of_compact
    (isCompact_univ : IsCompact (univ : Set S)) (e := θ * s₀ / 2) (by positivity)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((Real.pi ^ 2 / 4) * (L / (θ / 4)) ^ 2)
  refine ⟨max hfin.toFinset.card K₀, ?_⟩
  intro y s hs X _ p hp
  -- Below the cutoff, the disjoint packing disks fit in a ball of radius at most π/2.
  by_cases hsmall : s ≤ s₀
  · let P := Finset.univ.image p
    let r := θ * s / 2
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨Q, hQP, hcov, hsep⟩ := separatedCenters P hr
    have hR : 0 ≤ (C + 1) * s := by positivity
    have hlim : (C + 1) * s + θ * s / 4 ≤ Real.pi / 2 := by
      have h := (le_div_iff₀ hL).mp hsmall
      dsimp [L] at h
      linarith only [h]
    have hball : ∀ z ∈ Q, z ∈ DiskSpec.sphericalDisk y ((C + 1) * s) := by
      intro z hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hQP hz)
      change DiskSpec.sphericalDist y (p x) < (C + 1) * s
      linarith [hp x]
    have hpack := sphericalPacking y ((C + 1) * s) (θ * s / 4) Q
      (by positivity) hR hlim hball (fun z hz w hw hzw => by
        have hh := hsep z hz w hw hzw
        dsimp [r] at hh
        linarith only [hh])
    have heq : ((C + 1) * s + θ * s / 4) / (θ * s / 4) = L / (θ / 4) := by
      dsimp [L]
      field_simp
    rw [heq] at hpack
    have hQ : Q.card ≤ K₀ := by exact_mod_cast (hpack.trans hK₀.le)
    obtain ⟨label, hl⟩ := labelsOfCover Q (hQ.trans (le_max_right _ _)) p
      (fun x => hcov (p x) (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩))
    refine ⟨label, fun x z he => ?_⟩
    have hh := hl x z he
    dsimp [r] at hh
    linarith only [hh]
  · -- Above the cutoff, the fixed cover of the whole sphere suffices.
    have hcov (x : X) : ∃ z ∈ hfin.toFinset, DiskSpec.sphericalDist (p x) z < θ * s₀ / 2 := by
      have hx := hcover (mem_univ (p x))
      simp only [mem_iUnion] at hx
      obtain ⟨z, hz, hx⟩ := hx
      exact ⟨z, hfin.mem_toFinset.mpr hz, by
        simpa only [Metric.mem_ball, sphericalSpace_dist] using hx⟩
    obtain ⟨label, hl⟩ := labelsOfCover hfin.toFinset (le_max_left _ _) p hcov
    refine ⟨label, fun x z he => (hl x z he).le.trans ?_⟩
    calc
      2 * (θ * s₀ / 2) = θ * s₀ := by ring
      _ ≤ θ * s := mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) hθ.le

private theorem segmentDerivative {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (hw : ∀ i, 0 < historyWidth h i)
    (hρ : ∀ i, 0 < historyRadius h i) (i j : Fin (N + 1)) (hij : i ≤ j) :
    DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f (j.val - i.val)) (h.mark j) =
      (historyWidth h j / historyWidth h i) * (historyRadius h i / historyRadius h j) := by
  have hm : RatdefsSpec.ratIterate f (j.val - i.val) (h.mark j) = h.mark i := by
    convert history_segment_mark h j (j.val - i.val) (Nat.sub_le _ _) using 2
    apply Fin.ext
    have : i.val ≤ j.val := hij
    simp [Nat.sub_sub_self this]
  have hchain := Germs.derivative_norm_comp (iterate_holomorphic f (j.val - i.val))
    (iterate_holomorphic f i.val) (mapsTo_univ _ _) (mem_univ (h.mark j))
  change DiskSpec.sphereSphericalDeriv (f.val^[i.val] ∘ f.val^[j.val - i.val]) (h.mark j) =
    DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f i.val) (RatdefsSpec.ratIterate f (j.val - i.val) (h.mark j)) *
      DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f (j.val - i.val)) (h.mark j) at hchain
  have htime : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij
  rw [← iterate_add, htime, hm] at hchain
  change DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f j.val) (h.mark j) = _ at hchain
  have he : historyWidth h j * historyRadius h i =
      DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f (j.val - i.val)) (h.mark j) *
        (historyWidth h i * historyRadius h j) := by
    simp only [YeChenII.historyWidth, HistorySpec.historyWidth]
    rw [hchain]
    ring
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (hw i).ne' (hρ j).ne')]
  exact he.symm

@[inherit_doc HiPackingSpec.historyPacking_type]
theorem historyPacking : historyPacking_type := by
  classical
  intro d f F hF η ε C a b hη hε hC ha hb
  obtain ⟨β, κ, a₀, c, A, M, L, hβ, hκ, ha₀, hc, hA, hM, hL, hlocal⟩ :=
    historyLocalEstimates f F hF η ε hη hε
  let θ := κ * a / 8
  let q := a / (4 * A * b)
  have hθ : 0 < θ := div_pos (mul_pos hκ.1 ha) (by norm_num)
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨K, hcells⟩ := boundedSphericalCells C θ hC hθ
  refine ⟨K, θ, q, hθ, hq, ?_⟩
  intro N U h hU m u hclear
  obtain ⟨hw, _, _, I, hdisks, _, _, _⟩ := hlocal h hU m u hclear
  have hρ (i : Fin (N + 1)) : 0 < historyRadius h i := (hdisks i i le_rfl).1
  refine ⟨segmentDerivative h hw hρ, ?_⟩
  intro y s hs J hJ
  obtain ⟨cell, hdiam⟩ := hcells y s hs (↥J) (fun i => h.mark i.val)
    (fun i => (hJ i.val i.property).1)
  refine ⟨cell, fun i j hij => ⟨hdiam i j hij, ?_⟩⟩
  intro hlt
  have hjulia : h.mark j.val ∈ DynSpec.juliaSet f :=
    (iterate_mem_of_preimage (juliaSet_preimage f) j.val.val (h.mark j.val)).mp
      (by
        change RatdefsSpec.ratIterate f j.val.val (h.mark j.val) ∈ DynSpec.juliaSet f
        rw [history_mark_iterate]
        exact h.terminal_mem_julia)
  have hsmall : DiskSpec.sphericalDist (h.mark i.val) (h.mark j.val) ≤ θ * s := hdiam i j hij
  -- The closed trapping ball is strictly inside the forward distortion disk.
  let r := κ * a * s / 2
  have hr : 0 < r := div_pos (mul_pos (mul_pos hκ.1 ha) hs) (by norm_num)
  let B := {z : S | DiskSpec.sphericalDist (h.mark j.val) z ≤ r}
  obtain ⟨_, _, hsub, _, _, hbound, _, _⟩ := hdisks j.val i.val hlt.le
  have hB : B ⊆ DiskSpec.sphericalDisk (h.mark j.val) (κ * historyRadius h j.val) := by
    intro z hz
    change DiskSpec.sphericalDist (h.mark j.val) z ≤ r at hz
    change DiskSpec.sphericalDist (h.mark j.val) z < κ * historyRadius h j.val
    have hle := mul_le_mul_of_nonneg_left (hJ j.val j.property).2.1 hκ.1.le
    dsimp [r] at hz hr
    linarith only [hz, hle, hr]
  have hproper : B ≠ univ := by
    obtain ⟨z, hz⟩ := thick_compl_nonempty hF (hU (mem_range_self j.val.val))
    intro he
    exact hz (hsub (hB (he.symm ▸ mem_univ z)))
  by_contra! hbad
  have hm : 0 < j.val.val - i.val.val := Nat.sub_pos_of_lt hlt
  apply noTrap_sphericalBall f h.degree_ge_two hm hjulia hr hproper
  intro z hz
  have him := hbound.2.2 (mem_image_of_mem _ (hB hz))
  change DiskSpec.sphericalDist (h.mark i.val) (RatdefsSpec.ratIterate f (j.val.val - i.val.val) z) <
    A * κ * (historyRadius h j.val *
      DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f (j.val.val - i.val.val)) (h.mark j.val)) at him
  rw [segmentDerivative h hw hρ i.val j.val hlt.le] at him
  have he : historyRadius h j.val *
      (historyWidth h j.val / historyWidth h i.val *
        (historyRadius h i.val / historyRadius h j.val)) =
      (historyWidth h j.val / historyWidth h i.val) * historyRadius h i.val := by
    field_simp [(hρ j.val).ne']
  rw [he] at him
  have hscale : A * κ * ((historyWidth h j.val / historyWidth h i.val) *
      historyRadius h i.val) ≤ κ * a * s / 4 := by
    have hprod := (mul_lt_mul_of_pos_right hbad (hρ i.val)).le.trans
      (mul_le_mul_of_nonneg_left (hJ i.val i.property).2.2 hq.le)
    calc
      _ ≤ A * κ * (q * (b * s)) :=
        mul_le_mul_of_nonneg_left hprod (mul_nonneg hA.le hκ.1.le)
      _ = _ := by dsimp [q]; field_simp [hA.ne', hb.ne']
  have ht := sphericalDist_triangle (h.mark j.val) (h.mark i.val)
    (RatdefsSpec.ratIterate f (j.val.val - i.val.val) z)
  rw [sphericalDist_comm (h.mark j.val) (h.mark i.val)] at ht
  change DiskSpec.sphericalDist (h.mark j.val) (RatdefsSpec.ratIterate f (j.val.val - i.val.val) z) < r
  dsimp [θ] at hsmall
  dsimp [r] at hr ⊢
  linarith only [ht, hsmall, him, hscale, hr]

end YeChenII
