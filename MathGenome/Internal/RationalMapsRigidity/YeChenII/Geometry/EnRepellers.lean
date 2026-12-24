import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnRepellers
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.RepellerBranches
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.RepellerCodes
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

open Set Filter Function MeasureTheory
open scoped Topology NNReal ENNReal MeasureTheory

noncomputable section

namespace YeChenII.Geometry.EnRepellers

open DiskSpec (S disk sphereFinite sphericalDist)
open RatdefsSpec (Rat ratIterate)
open DynSpec (juliaSet forwardOrbit)
open CoverdefsSpec (IsUniformlyPerfect)
open RepellerCodesSpec (codedSet SphericalLengthZero)
open D12Complex (SphereCoordinate sphereCoordinate)
open D12Complex.Mobius
open GermSpec (chart chosenChart coordinateMap)
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private chart_open chart_continuous analytic_germ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private iterate_holo iterate_cont from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract
open private chart_bounds contraction_of_deriv from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.RepellerCodes

attribute [local instance] sphericalSpace

private theorem dist_eq_spherical (x y : S) : dist x y = DiskSpec.sphericalDist x y :=
  sphericalSpace_dist x y

private theorem chart_mobius (c : SphereCoordinate) :
    ∃ P : S → S, IsMobiusTransformation P ∧
      ∀ z : ℂ, (sphereCoordinate c).symm z = P (sphereFinite z) := by
  cases c with
  | finite =>
    refine ⟨id, ⟨1, by simp [Regular], mobiusMap_one.symm⟩, fun _ => rfl⟩
  | reciprocal =>
    let M : Coefficients := !![0, 1; 1, 0]
    refine ⟨mobiusMap M, ⟨M, by norm_num [M, Regular, Matrix.det_fin_two], rfl⟩, ?_⟩
    intro z
    change D12Complex.infinityParametrization z = _
    by_cases hz : z = 0
    · subst z
      simp [D12Complex.infinityParametrization, sphereFinite, D12Complex.sphereFinite, DiskSpec.sphereFinite, mobiusMap, M, spherePair]
    · simp [D12Complex.infinityParametrization, sphereFinite, D12Complex.sphereFinite, DiskSpec.sphereFinite, mobiusMap, M, spherePair, hz, one_div]

/-- Analyticity gives local Lipschitz bounds in sphere charts, and compactness makes
them global. -/
private theorem iterate_lipschitz {d : ℕ} (f : Rat d) (n : ℕ) :
    ∃ L : ℝ≥0, LipschitzWith L (ratIterate f n) := by
  let F := ratIterate f n
  have hF : Continuous F := iterate_cont f n
  have hlo : LocallyLipschitzOn (univ : Set S) F := by
    intro x _
    let c := chosenChart .sphere x
    let e := chosenChart .sphere (F x)
    have hc : x ∈ (chart c).source := Germs.chart_valid .sphere x
    have he : F x ∈ (chart e).source := Germs.chart_valid .sphere (F x)
    let G := coordinateMap c e F
    have hG : AnalyticAt ℂ G (chart c x) :=
      analytic_germ.mp (((Germs.holomorphic_iff univ F).mp (iterate_holo f n)).2
        x (mem_univ x) |>.2 c e hc he)
    obtain ⟨L, W, hW, hWL⟩ := hG.hasStrictFDerivAt.exists_lipschitzOnWith
    obtain ⟨P, hP, hPchart⟩ := chart_mobius c
    obtain ⟨Q, hQ, hQchart⟩ := chart_mobius e
    obtain ⟨_, _, l, _, hl, _, hPbounds⟩ :=
      chart_bounds P hP (chart c x) 1 one_pos
    obtain ⟨_, _, _, U, _, hU, hQbounds⟩ :=
      chart_bounds Q hQ (chart e (F x)) 1 one_pos
    let A := (chart c).source ∩ (chart c) ⁻¹' (W ∩ Metric.closedBall (chart c x) 1)
    let B := (chart e).source ∩ (chart e) ⁻¹' Metric.closedBall (chart e (F x)) 1
    have hA : A ∈ 𝓝 x :=
      inter_mem ((chart_open c).mem_nhds hc)
        ((chart_continuous c hc).preimage_mem_nhds
          (inter_mem hW (Metric.closedBall_mem_nhds _ one_pos)))
    have hB : B ∈ 𝓝 (F x) :=
      inter_mem ((chart_open e).mem_nhds he)
        ((chart_continuous e he).preimage_mem_nhds (Metric.closedBall_mem_nhds _ one_pos))
    refine ⟨⟨U * (L : ℝ) / l, by positivity⟩, A ∩ F ⁻¹' B, ?_, ?_⟩
    · simpa using inter_mem hA (hF.continuousAt.preimage_mem_nhds hB)
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have hPc (v : S) (hv : v ∈ A) : P (sphereFinite (chart c v)) = v := by
      rw [← hPchart]
      exact (chart c).left_inv hv.1
    have hQe (v : S) (hv : v ∈ B) : Q (sphereFinite (chart e v)) = v := by
      rw [← hQchart]
      exact (chart e).left_inv hv.1
    have hp := (hPbounds _ hy.1.2.2 _ hz.1.2.2).1
    have hq := (hQbounds _ hy.2.2 _ hz.2.2).2
    change l * dist (chart c y) (chart c z) ≤
      sphericalDist (P (sphereFinite (chart c y))) (P (sphereFinite (chart c z))) at hp
    change sphericalDist (Q (sphereFinite (chart e (F y)))) (Q (sphereFinite (chart e (F z)))) ≤
      U * dist (chart e (F y)) (chart e (F z)) at hq
    rw [hPc y hy.1, hPc z hz.1, ← sphericalSpace_dist] at hp
    rw [hQe (F y) hy.2, hQe (F z) hz.2, ← sphericalSpace_dist] at hq
    have hGval (v : S) (hv : v ∈ A) : G (chart c v) = chart e (F v) := by
      change chart e (F ((chart c).symm (chart c v))) = _
      rw [(chart c).left_inv hv.1]
    have hL := hWL.dist_le_mul _ hy.1.2.1 _ hz.1.2.1
    rw [hGval y hy.1, hGval z hz.1] at hL
    calc
      _ ≤ U * dist (chart e (F y)) (chart e (F z)) := hq
      _ ≤ U * ((L : ℝ) * dist (chart c y) (chart c z)) :=
        mul_le_mul_of_nonneg_left hL hU.le
      _ = (U * (L : ℝ) / l) * (l * dist (chart c y) (chart c z)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  obtain ⟨L, hL⟩ := hlo.exists_lipschitzOnWith_of_compact isCompact_univ
  exact ⟨L, lipschitzOnWith_univ.mp hL⟩

private theorem uniformPerfect_image {T : Set S} (hT : IsUniformlyPerfect {T})
    {F : S → S} {L : ℝ≥0} (hF : LipschitzWith L F)
    {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hback : ∀ x ∈ T, ∀ y ∈ T, dist x y < δ → dist x y ≤ C * dist (F x) (F y)) :
    IsUniformlyPerfect {F '' T} := by
  obtain ⟨θ, r₀, hθ, hr₀, h⟩ := hT
  obtain ⟨hc, hann⟩ := h T (mem_singleton T)
  let M : ℝ := (L : ℝ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨θ / (M * C), M * min r₀ δ, by positivity, by positivity, ?_⟩
  intro A hA
  rw [mem_singleton_iff] at hA
  subst A
  refine ⟨hc.image hF.continuous, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ r hr hrr
  have hscale := (div_lt_iff₀ hM).2 (by rwa [mul_comm])
  obtain ⟨y, hy, hlo, hhi⟩ :=
    hann x hx (r / M) (by positivity) (hscale.trans_le (min_le_left _ _))
  rw [← dist_eq_spherical] at hlo hhi
  have hnear := hhi.trans_lt (hscale.trans_le (min_le_right _ _))
  refine ⟨F y, mem_image_of_mem _ hy, ?_, ?_⟩
  · rw [← dist_eq_spherical]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (mul_pos hM hC)).2
    calc
      θ * r = M * (θ * (r / M)) := by field_simp
      _ ≤ M * (C * dist (F x) (F y)) :=
        mul_le_mul_of_nonneg_left (hlo.trans (hback x hx y hy hnear)) hM.le
      _ = _ := by ring
  · rw [← dist_eq_spherical]
    calc
      _ ≤ (L : ℝ) * dist x y := hF.dist_le_mul _ _
      _ ≤ M * dist x y := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) dist_nonneg
      _ ≤ M * (r / M) := mul_le_mul_of_nonneg_left hhi hM.le
      _ = r := by field_simp

private theorem uniformPerfect_union {T U : Set S}
    (hT : IsUniformlyPerfect {T}) (hU : IsUniformlyPerfect {U}) :
    IsUniformlyPerfect {T ∪ U} := by
  obtain ⟨θ, r, hθ, hr, ht⟩ := hT
  obtain ⟨η, s, hη, hs, hu⟩ := hU
  obtain ⟨htc, ht⟩ := ht T (mem_singleton T)
  obtain ⟨huc, hu⟩ := hu U (mem_singleton U)
  refine ⟨min θ η, min r s, lt_min hθ hη, lt_min hr hs, ?_⟩
  intro A hA
  rw [mem_singleton_iff] at hA
  subst A
  refine ⟨htc.union huc, fun x hx t ht₀ htt => ?_⟩
  rcases hx with hx | hx
  · obtain ⟨y, hy, hlo, hhi⟩ := ht x hx t ht₀ (htt.trans_le (min_le_left _ _))
    exact ⟨y, Or.inl hy, (mul_le_mul_of_nonneg_right (min_le_left _ _) ht₀.le).trans hlo, hhi⟩
  · obtain ⟨y, hy, hlo, hhi⟩ := hu x hx t ht₀ (htt.trans_le (min_le_right _ _))
    exact ⟨y, Or.inr hy, (mul_le_mul_of_nonneg_right (min_le_right _ _) ht₀.le).trans hlo, hhi⟩

private theorem uniformPerfect_iUnion_fin {N : ℕ} (T : Fin N → Set S)
    (hT : ∀ i, IsUniformlyPerfect {T i}) : IsUniformlyPerfect {⋃ i, T i} := by
  induction N with
  | zero => exact ⟨1, 1, one_pos, one_pos, by simp⟩
  | succ N ih =>
    have heq : (⋃ i, T i) = T 0 ∪ ⋃ i : Fin N, T i.succ := by
      ext x
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hi⟩
        exact Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j, h⟩) i hi
      · rintro (h | ⟨i, hi⟩)
        · exact ⟨0, h⟩
        · exact ⟨i.succ, hi⟩
    rw [heq]
    exact uniformPerfect_union (hT 0) (ih (fun i => T i.succ) (fun i => hT i.succ))

private theorem perfect_of_uniformPerfect {T : Set S} (hT : IsUniformlyPerfect {T}) :
    Perfect T := by
  obtain ⟨θ, r₀, hθ, hr₀, h⟩ := hT
  obtain ⟨hc, h⟩ := h T (mem_singleton T)
  refine ⟨hc.isClosed, preperfect_iff_nhds.mpr ?_⟩
  intro x hx V hV
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hV
  let t := min (r / 2) (r₀ / 2)
  have ht : 0 < t := lt_min (half_pos hr) (half_pos hr₀)
  obtain ⟨y, hy, hlo, hhi⟩ :=
    h x hx t ht ((min_le_right _ _).trans_lt (half_lt_self hr₀))
  rw [← dist_eq_spherical, dist_comm] at hlo hhi
  exact ⟨y, ⟨hsub (hhi.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))), hy⟩,
    dist_pos.mp ((mul_pos hθ ht).trans_le hlo)⟩

private theorem null_iff {T : Set S} :
    SphericalLengthZero T ↔ μH[1] T = 0 := by
  constructor
  · rintro ⟨m, hmTop, hmDist, h⟩
    have hdist : @dist S m.toDist = @dist S sphericalSpace.toDist :=
      funext fun x => funext fun y => (hmDist x y).trans (dist_eq_spherical x y).symm
    have hstruct (p q : Dist S) (hpq : @dist S p = @dist S q) : p = q := by
      cases p
      cases q
      cases hpq
      rfl
    have hm : m = sphericalSpace := MetricSpace.ext (hstruct _ _ hdist)
    subst m
    exact h
  · intro h
    exact ⟨sphericalSpace, rfl, sphericalSpace_dist, h⟩

private theorem totallyDisconnected_of_null {T : Set S} (hT : μH[1] T = 0) :
    IsTotallyDisconnected T := by
  intro A hA hAc x hx y hy
  by_contra hxy
  let F : S → ℝ := dist x
  have hF : LipschitzWith 1 F := lipschitzWith_iff_dist_le_mul.mpr fun p q => by
    simpa only [F, Real.dist_eq, NNReal.coe_one, one_mul, dist_comm x] using abs_dist_sub_le p q x
  have hnull : μH[1] (F '' A) = 0 :=
    le_antisymm ((hF.hausdorffMeasure_image_le zero_le_one A).trans (by
      rw [measure_mono_null hA hT, mul_zero])) bot_le
  have hinterval : Icc 0 (dist x y) ⊆ F '' A :=
    (hAc.image F hF.continuous.continuousOn).Icc_subset
      (by simpa [F] using mem_image_of_mem F hx) (mem_image_of_mem F hy)
  have hz := measure_mono_null hinterval hnull
  rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero] at hz
  exact hxy (dist_eq_zero.mp (le_antisymm hz dist_nonneg))


private theorem uniformPerfect_phases {d N : ℕ} (f : Rat d)
    {P : S → S} (hP : IsMobiusTransformation P) {a : ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) {g : Fin 2 → ℂ → ℂ}
    (hu : ∀ i, DiskSpec.UnivalentOn (disk a R) (g i))
    (hg : ∀ i, MapsTo (g i) (Metric.closedBall a r) (Metric.ball a r))
    (hdis : Disjoint (g 0 '' Metric.closedBall a r) (g 1 '' Metric.closedBall a r))
    (hder : ∀ i, ∀ z ∈ Metric.closedBall a r, ‖deriv (g i) z‖ < 1 / 4)
    (hret : ∀ i, ∀ z ∈ disk a R, ratIterate f N (P (sphereFinite (g i z))) =
      P (sphereFinite z))
    {T : Set S} (hT : IsUniformlyPerfect {T})
    (hsub : T ⊆ (P ∘ sphereFinite) ''
      (g 0 '' Metric.closedBall a r ∪ g 1 '' Metric.closedBall a r)) :
    ∀ j ≤ N, IsUniformlyPerfect {ratIterate f j '' T} := by
  let X := P ∘ sphereFinite
  let D := Metric.closedBall a r
  let A (i : Fin 2) := X '' (g i '' D)
  obtain ⟨hXc, hXi, l, U, hl, hU, hX⟩ := chart_bounds P hP a r hr
  have hcon (i : Fin 2) : LipschitzOnWith (1 / 4) (g i) D :=
    contraction_of_deriv hrR (hu i) (hder i)
  have hc (i : Fin 2) : IsCompact (A i) :=
    ((isCompact_closedBall a r).image_of_continuousOn (hcon i).continuousOn).image hXc
  have hd : Disjoint (A 0) (A 1) := Set.disjoint_image_of_injective hXi hdis
  obtain ⟨δ, hδ, hgap⟩ := Metric.exists_pos_forall_lt_edist (hc 0) (hc 1).isClosed hd
  have hsep : ∀ x ∈ A 0, ∀ y ∈ A 1, (δ : ℝ) < dist x y := by
    intro x hx y hy
    simpa only [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist]
      using hgap x hx y hy
  have hun : T ⊆ A 0 ∪ A 1 := by simpa only [A, image_union] using hsub
  -- A pair at distance less than the gap lies in one branch. On that branch
  -- the return map recovers the two preimages in the original disk.
  have hsame (i : Fin 2) : ∀ x ∈ A i, ∀ y ∈ A i,
      dist x y ≤ (U / l) * dist (ratIterate f N x) (ratIterate f N y) := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hzd := Metric.ball_subset_closedBall ((hg i) hz)
    have hwd := Metric.ball_subset_closedBall ((hg i) hw)
    have hhi := (hX _ hzd _ hwd).2
    have hlo := (hX z hz w hw).1
    have hgz := hret i z (Metric.closedBall_subset_ball hrR hz)
    have hgw := hret i w (Metric.closedBall_subset_ball hrR hw)
    change ratIterate f N (X (g i z)) = X z at hgz
    change ratIterate f N (X (g i w)) = X w at hgw
    rw [hgz, hgw]
    rw [← dist_eq_spherical] at hhi hlo
    have hcon' := (hcon i).dist_le_mul z hz w hw
    have hle : dist (g i z) (g i w) ≤ dist z w := hcon'.trans (by
      norm_num
      linarith [dist_nonneg (x := z) (y := w)])
    calc
      _ ≤ U * dist (g i z) (g i w) := hhi
      _ ≤ U * dist z w := mul_le_mul_of_nonneg_left hle hU.le
      _ = (U / l) * (l * dist z w) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
  intro j hj
  obtain ⟨L, hL⟩ := iterate_lipschitz f j
  obtain ⟨B, hB⟩ := iterate_lipschitz f (N - j)
  have hcomp : ratIterate f N = ratIterate f (N - j) ∘ ratIterate f j := by
    conv_lhs => rw [← Nat.sub_add_cancel hj]
    exact Function.iterate_add f.val (N - j) j
  apply uniformPerfect_image hT hL (C := U / l * ((B : ℝ) + 1))
    (δ := (δ : ℝ)) (by positivity) (by exact_mod_cast hδ)
  intro x hx y hy hxy
  have hdist : dist x y ≤ (U / l) * dist (ratIterate f N x) (ratIterate f N y) := by
    rcases hun hx with hx | hx <;> rcases hun hy with hy | hy
    · exact hsame 0 x hx y hy
    · exact ((hsep x hx y hy).not_gt hxy).elim
    · exact ((hsep y hy x hx).not_gt (dist_comm x y ▸ hxy)).elim
    · exact hsame 1 x hx y hy
  have hbound := hB.dist_le_mul (ratIterate f j x) (ratIterate f j y)
  rw [hcomp] at hdist
  calc
    _ ≤ (U / l) * dist (ratIterate f (N - j) (ratIterate f j x))
        (ratIterate f (N - j) (ratIterate f j y)) := hdist
    _ ≤ (U / l) * ((B : ℝ) * dist (ratIterate f j x) (ratIterate f j y)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr
      linarith

private theorem image_phase_union {α : Type*} {F : α → α} {T : Set α} {N : ℕ}
    (hN : 0 < N) (h : F^[N] '' T = T) :
    F '' (⋃ j : Fin N, F^[j.val] '' T) = ⋃ j : Fin N, F^[j.val] '' T := by
  rw [image_iUnion]
  have hstep (j : ℕ) : F '' (F^[j] '' T) = F^[j + 1] '' T := by
    rw [image_image, Function.iterate_succ']
    rfl
  simp only [hstep]
  apply Subset.antisymm
  · apply iUnion_subset
    intro j
    by_cases hj : j.val + 1 < N
    · exact subset_iUnion (fun i : Fin N => F^[i.val] '' T) ⟨j.val + 1, hj⟩
    · have hj' : j.val + 1 = N := by omega
      rw [hj', h]
      simpa using
        (subset_iUnion (fun i : Fin N => F^[i.val] '' T) (⟨0, hN⟩ : Fin N))
  · apply iUnion_subset
    intro j
    by_cases hj : j.val = 0
    · have he : (N - 1) + 1 = N := by omega
      have hs := subset_iUnion (fun i : Fin N => F^[i.val + 1] '' T)
        (⟨N - 1, by omega⟩ : Fin N)
      simpa only [hj, iterate_zero, image_id, he, h] using hs
    · have he : j.val - 1 + 1 = j.val := by omega
      have hs := subset_iUnion (fun i : Fin N => F^[i.val + 1] '' T)
        (⟨j.val - 1, by omega⟩ : Fin N)
      simpa only [he] using hs

theorem enRepellers : EnRepellersSpec.enRepellers_type := by
  classical
  intro d f hd K hK hKJ hforw E hE
  obtain ⟨b, hb, limit, E', hE', _, hlim, N, c, a, r, R, g₀, g₁,
      hN, hr, hrR, htarget, hdis, hbranches⟩ :=
    contractingInverseBranches f hd K hK hKJ hforw hE.toFinset
  let g : Fin 2 → ℂ → ℂ := fun i => if i = 0 then g₀ else g₁
  let D := Metric.closedBall a r
  obtain ⟨P, hP, hPc⟩ := chart_mobius c
  let X := P ∘ sphereFinite
  have hret (i : Fin 2) (z : ℂ) (hz : z ∈ disk a R) :
      ratIterate f N (X (g i z)) = X z := by
    change RatdefsSpec.ratIterate f N (P (sphereFinite (g i z))) = P (sphereFinite z)
    rw [← hPc, ← hPc]
    exact (hbranches i).2.2.1 hz
  have hu (i : Fin 2) : DiskSpec.UnivalentOn (disk a R) (g i) := by
    refine ⟨⟨Metric.isOpen_ball, fun z hz => ?_⟩, ?_⟩
    · exact (show AnalyticOnNhd ℂ (g i) (disk a R) from (hbranches i).1)
        z hz |>.differentiableAt
    · intro z hz w hw he
      have he' : X z = X w := (hret i z hz).symm.trans (he ▸ hret i w hw)
      apply (sphereCoordinate c).symm.injOn (htarget hz) (htarget hw)
      simpa [X, hPc] using he'
  have hg (i : Fin 2) : MapsTo (g i) D (Metric.ball a r) := (hbranches i).2.2.2.2.1
  have hder (i : Fin 2) : ∀ z ∈ D, ‖deriv (g i) z‖ < 1 / 4 := (hbranches i).2.2.2.2.2.1
  have hgdis : Disjoint (g 0 '' D) (g 1 '' D) := by simpa [g, D] using hdis
  let T := X '' codedSet g D
  obtain ⟨hTne, hTc, hTsub, hTinv, hTnull, hTJ, hTup⟩ :=
    repellerCodes f hd hN P hP a r R hr hrR g hu hg hgdis hder hret
  change T.Nonempty at hTne
  change IsCompact T at hTc
  change T ⊆ X '' (g 0 '' D ∪ g 1 '' D) at hTsub
  change ratIterate f N '' T = T at hTinv
  change SphericalLengthZero T at hTnull
  change T ⊆ juliaSet f at hTJ
  change IsUniformlyPerfect {T} at hTup
  let H := ⋃ j : Fin N, ratIterate f j.val '' T
  have hTH : T ⊆ H := by
    have hzero : ratIterate f (0 : ℕ) = id := rfl
    have hh : ratIterate f (⟨0, hN⟩ : Fin N).val '' T ⊆ H :=
      subset_iUnion (fun j : Fin N => ratIterate f j.val '' T) ⟨0, hN⟩
    change ratIterate f 0 '' T ⊆ H at hh
    simpa only [hzero, image_id] using hh
  have hHinv : f.val '' H = H := image_phase_union hN hTinv
  have hHc : IsCompact H := isCompact_iUnion fun j => hTc.image (iterate_cont f j.val)
  have hJf : MapsTo f.val (juliaSet f) (juliaSet f) := by
    intro x hx
    change x ∈ f.val ⁻¹' DynSpec.juliaSet f
    rw [juliaSet_preimage f]
    exact hx
  have hHJ : H ⊆ juliaSet f :=
    iUnion_subset fun j => (hJf.iterate j.val).mono_left hTJ |>.image_subset
  have havoid : Disjoint H (K ∪ E') := by
    apply Set.disjoint_left.mpr
    rintro x hx hx'
    obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨w, hw, rfl⟩ := hTsub hy
    rcases hw with hw | hw
    · obtain ⟨z, hz, rfl⟩ := hw
      exact Set.disjoint_left.mp ((hbranches 0).2.2.2.2.2.2 j.val j.isLt)
        ⟨z, hz, by
          change RatdefsSpec.ratIterate f j.val ((sphereCoordinate c).symm (g _ z)) =
            RatdefsSpec.ratIterate f j.val (P (sphereFinite (g _ z)))
          rw [hPc]⟩ hx'
    · obtain ⟨z, hz, rfl⟩ := hw
      exact Set.disjoint_left.mp ((hbranches 1).2.2.2.2.2.2 j.val j.isLt)
        ⟨z, hz, by
          change RatdefsSpec.ratIterate f j.val ((sphereCoordinate c).symm (g _ z)) =
            RatdefsSpec.ratIterate f j.val (P (sphereFinite (g _ z)))
          rw [hPc]⟩ hx'
  have horbit (x : S)
      (hx : x ∈ ((↑hE.toFinset : Set S) ∪ DegreeDefsSpec.criticalSet univ f.val ∪ {b})) :
      Disjoint H (forwardOrbit f x) := by
    apply Set.disjoint_left.mpr
    rintro _ hy ⟨k, rfl⟩
    -- All sufficiently late terms of the selected subsequence follow the
    -- alleged hit, so forward invariance and closedness force its limit into H.
    obtain ⟨n, hn, ht⟩ := hlim x hx
    have hfor : MapsTo f.val H H := fun y hy => hHinv ▸ mem_image_of_mem f.val hy
    have hevent : ∀ᶠ i in atTop, ratIterate f (n i) x ∈ H := by
      filter_upwards [hn.tendsto_atTop (eventually_ge_atTop k)] with i hi
      change f.val^[n i] x ∈ H
      have he : f.val^[n i] x = f.val^[n i - k] (f.val^[k] x) := by
        conv_lhs => rw [← Nat.sub_add_cancel hi, Function.iterate_add, Function.comp_apply]
      rw [he]
      exact hfor.iterate (n i - k) hy
    exact Set.disjoint_left.mp havoid (hHc.isClosed.mem_of_tendsto ht hevent)
      (Or.inr (hE' ▸ mem_image_of_mem limit hx))
  have hbnot : b ∉ H := by
    have hbLabel : b ∈ (↑hE.toFinset : Set S) ∪ DegreeDefsSpec.criticalSet univ f.val ∪ {b} :=
      Or.inr (mem_singleton b)
    exact fun hbH => Set.disjoint_left.mp (horbit b hbLabel) hbH ⟨0, rfl⟩
  have hHup : IsUniformlyPerfect {H} :=
    uniformPerfect_iUnion_fin _ fun j =>
      uniformPerfect_phases f hP hr hrR hu hg hgdis hder hret hTup hTsub j.val j.isLt.le
  have hHnull : μH[1] H = 0 := by
    apply measure_iUnion_null
    intro j
    obtain ⟨L, hL⟩ := iterate_lipschitz f j.val
    refine le_antisymm ((hL.hausdorffMeasure_image_le zero_le_one T).trans ?_) zero_le
    rw [null_iff.mp hTnull, mul_zero]
  exact ⟨H, hTne.mono hTH, hHc, ssubset_iff_subset_ne.mpr ⟨hHJ, fun h => hbnot (h ▸ hb)⟩,
    hHup, null_iff.mpr hHnull, hHinv, havoid.mono_right subset_union_left,
    fun x hx => horbit x (Or.inl (Or.inl (hE.mem_toFinset.mpr hx))),
    perfect_of_uniformPerfect hHup, totallyDisconnected_of_null hHnull⟩

end YeChenII.Geometry.EnRepellers
