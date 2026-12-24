import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.DenseOrbit
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.PeriodicDensity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.MetricSpace.Contracting

open Filter Function Metric Set
open scoped NNReal Topology

noncomputable section

namespace YeChenExp

private theorem strictDeriv_iterate (c : ℂ) (n : ℕ) (x : ℂ) :
    HasStrictDerivAt ((f c)^[n]) (multiplier c n x) x := by
  have hf : ContDiff ℂ 1 (f c) := contDiff_const.mul Complex.contDiff_exp
  have hs : ContDiff ℂ 1 ((f c)^[n]) := by
    induction n with
    | zero => exact contDiff_id
    | succ n ih =>
      rw [iterate_succ']
      exact hf.comp ih
  exact hs.hasStrictDerivAt one_ne_zero

private theorem iterate_inverse_on_ball {c x y : ℂ} {n : ℕ}
    (hc : c ≠ 0) (hxy : (f c)^[n] x = y)
    {K : ℝ≥0} (hK : ‖(multiplier c n x)⁻¹‖₊ < K) :
    ∃ g : ℂ → ℂ, ∃ r > 0, g y = x ∧
      (∀ z ∈ ball y r, (f c)^[n] (g z) = z) ∧ LipschitzOnWith K g (ball y r) := by
  have hd := strictDeriv_iterate c n x
  have hne : multiplier c n x ≠ 0 := (iterate_conformal hc n).2 x (mem_univ x)
  let g := hd.localInverse _ _ _ hne
  have hright : ∀ᶠ z in 𝓝 y, (f c)^[n] (g z) = z := hxy ▸ hd.eventually_right_inverse hne
  have hleft := hd.eventually_left_inverse hne
  have hgy : g y = x := hxy ▸ hleft.self_of_nhds
  have hg : HasStrictDerivAt g (multiplier c n x)⁻¹ y := hxy ▸ hd.to_localInverse hne
  have hK' : ‖(ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (multiplier c n x)⁻¹)‖₊ < K := by simpa using hK
  obtain ⟨s, hs, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K hK'
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hright hs)
  exact ⟨g, r, hr, hgy, fun z hz => (hsub hz).1, hLip.mono fun z hz => (hsub hz).2⟩

private theorem repelling_of_local_inverse {c x : ℂ} {N : ℕ}
    (hc : c ≠ 0) (hN : 0 < N) {H : ℂ → ℂ} {S : Set ℂ} {K : ℝ≥0}
    (hS : S ∈ 𝓝 x) (hK : K < 1) (hfix : H x = x)
    (hright : ∀ y ∈ S, (f c)^[N] (H y) = y) (hLip : LipschitzOnWith K H S) :
    Repelling c N x := by
  have hx := mem_of_mem_nhds hS
  have hFx : (f c)^[N] x = x := by simpa only [hfix] using hright x hx
  have hd := strictDeriv_iterate c N x
  have hne : multiplier c N x ≠ 0 := (iterate_conformal hc N).2 x (mem_univ x)
  let G := hd.localInverse _ _ _ hne
  have hleft : ∀ᶠ y in 𝓝 x, G ((f c)^[N] y) = y := hd.eventually_left_inverse hne
  have hcont : ContinuousAt H x := hLip.continuousOn.continuousAt hS
  have hH : Tendsto H (𝓝 x) (𝓝 x) := by simpa only [hfix] using (hcont.tendsto)
  -- The contracting right inverse agrees locally with the inverse function theorem branch.
  have heq : H =ᶠ[𝓝 x] G := by
    filter_upwards [hH.eventually hleft, hS] with y hy hys
    change G ((f c)^[N] (H y)) = H y at hy
    rw [hright y hys] at hy
    exact hy.symm
  have hG₀ : HasDerivAt G (multiplier c N x)⁻¹ ((f c)^[N] x) :=
    (hd.to_localInverse hne).hasDerivAt
  rw [hFx] at hG₀
  have hHder := hG₀.congr_of_eventuallyEq heq
  have hbound := norm_deriv_le_of_lipschitzOn hS hLip
  rw [hHder.deriv, norm_inv] at hbound
  have hlt : ‖multiplier c N x‖⁻¹ < 1 := hbound.trans_lt (by exact_mod_cast hK)
  exact ⟨⟨hN, hFx⟩, (inv_lt_one₀ (norm_pos_iff.mpr hne)).mp hlt⟩

private theorem repelling_near_preimage {c p w : ℂ} {n : ℕ} (hc : c ≠ 0)
    (hp : Repelling c 1 p) (hwp : (f c)^[n] w = p) (hw : w ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ ball w ε, ∃ N : ℕ, Repelling c N x := by
  let F := f c
  have hpinv : ‖(multiplier c 1 p)⁻¹‖₊ < 1 := by
    exact_mod_cast (show ‖(multiplier c 1 p)⁻¹‖ < 1 by
      rw [norm_inv]
      exact (inv_lt_one₀ (by linarith [hp.2])).mpr hp.2)
  obtain ⟨q, hq, hq1⟩ := exists_between hpinv
  obtain ⟨L, rL, hrL, hLp, hLinv, hLlip⟩ :=
    iterate_inverse_on_ball hc hp.1.2 hq
  obtain ⟨A, hA⟩ := exists_gt ‖(multiplier c n w)⁻¹‖₊
  obtain ⟨g, rg, hrg, hgp, hginv, hglip⟩ := iterate_inverse_on_ball hc hwp hA
  let R := min rL rg
  have hR : 0 < R := lt_min hrL hrg
  let B := ball p R
  have hBp : p ∈ B := mem_ball_self hR
  have hBL : B ⊆ ball p rL := ball_subset_ball (min_le_left _ _)
  have hBg : B ⊆ ball p rg := ball_subset_ball (min_le_right _ _)
  have hLmaps : MapsTo L B B := by
    intro y hy
    have hdist := hLlip.dist_le_mul y (hBL hy) p (hBL hBp)
    rw [hLp] at hdist
    have hqle : (q : ℝ) ≤ 1 := by exact_mod_cast hq1.le
    exact mem_ball.mpr (hdist.trans_lt
      ((mul_le_of_le_one_left dist_nonneg hqle).trans_lt (mem_ball.mp hy)))
  have hLright {y : ℂ} (hy : y ∈ B) : F (L y) = y := by
    simpa [F] using hLinv y (hBL hy)
  have hIterLip (j : ℕ) : LipschitzOnWith (q ^ j) (L^[j]) B := by
    induction j with
    | zero => simpa using (LipschitzWith.id.lipschitzOnWith : LipschitzOnWith 1 id B)
    | succ j ih =>
      rw [iterate_succ, pow_succ]
      exact ih.comp (hLlip.mono hBL) hLmaps
  have hIterInv (j : ℕ) {y : ℂ} (hy : y ∈ B) : F^[j] (L^[j] y) = y := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterate_succ_apply F, iterate_succ_apply' L,
        hLright (hLmaps.iterate j hy)]
      exact ih
  -- Find a return from the contraction disk to the prescribed preimage.
  have hpJ := repelling_mem_julia c hc 1 p hp
  have hwImage : w ∈ ⋃ m : ℕ, F^[m + 1] '' B := by
    change w ∈ ⋃ m : ℕ, (f c)^[m + 1] '' disk p R
    have heq : (⋃ m : ℕ, (f c)^[m + 1] '' disk p R) = ({0} : Set ℂ)ᶜ :=
      forward_images_disk_eq_punctured c hc p R ⟨p, hBp, hpJ⟩
    rw [heq]
    exact hw
  obtain ⟨m, v, hv, hvw⟩ := mem_iUnion.mp hwImage
  obtain ⟨C, hC⟩ := exists_gt ‖(multiplier c (m + 1) v)⁻¹‖₊
  obtain ⟨k, rk, hrk, hkw, hkinv, hklip⟩ := iterate_inverse_on_ball hc hvw hC
  have hkNear : k ⁻¹' B ∈ 𝓝 w := by
    have hcont := hklip.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hrk))
    exact hcont.preimage_mem_nhds (isOpen_ball.mem_nhds (hkw.symm ▸ hv))
  obtain ⟨d₀, hd₀, hD₀⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hkNear (isOpen_ball.mem_nhds (mem_ball_self (lt_min hrk hε))))
  let d := d₀ / 2
  let S := closedBall w d
  have hd : 0 < d := half_pos hd₀
  have hSsub : S ⊆ ball w d₀ := closedBall_subset_ball (half_lt_self hd₀)
  have hkMap : MapsTo k S B := fun y hy => (hD₀ (hSsub hy)).1
  have hSk : S ⊆ ball w rk := fun y hy =>
    ball_subset_ball (min_le_left _ _) (hD₀ (hSsub hy)).2
  have hSε : S ⊆ ball w ε := fun y hy =>
    ball_subset_ball (min_le_right _ _) (hD₀ (hSsub hy)).2
  -- The middle iterate reduces both the image radius and the Lipschitz constant.
  have hpow : Tendsto (fun j : ℕ => (q : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one q.coe_nonneg (by exact_mod_cast hq1)
  have hsmall : ∀ᶠ j : ℕ in atTop, (A : ℝ) * (q : ℝ) ^ j * R < d := by
    have hlim := (tendsto_const_nhds (x := (A : ℝ))).mul hpow |>.mul
      (tendsto_const_nhds (x := R))
    exact (by simpa using hlim : Tendsto (fun j : ℕ => (A : ℝ) * (q : ℝ) ^ j * R)
      atTop (𝓝 0)).eventually_lt_const hd
  have hcontract : ∀ᶠ j : ℕ in atTop, (A : ℝ) * ((q : ℝ) ^ j * C) < 1 := by
    have hlim := (tendsto_const_nhds (x := (A : ℝ))).mul
      (hpow.mul (tendsto_const_nhds (x := (C : ℝ))))
    exact (by simpa using hlim : Tendsto (fun j : ℕ => (A : ℝ) * ((q : ℝ) ^ j * C))
      atTop (𝓝 0)).eventually_lt_const zero_lt_one
  obtain ⟨j, hj, hj'⟩ := (hsmall.and hcontract).exists
  let H := g ∘ (L^[j]) ∘ k
  have hLjp : (L^[j]) p = p := (show IsFixedPt L p from hLp).iterate j
  have hHimage : MapsTo H S (ball w d) := by
    intro y hy
    have hky := hkMap hy
    have hdist := (hIterLip j).dist_le_mul (k y) hky p hBp
    rw [hLjp] at hdist
    have hgdist := hglip.dist_le_mul ((L^[j]) (k y)) (hBg (hLmaps.iterate j hky)) p (hBg hBp)
    rw [hgp] at hgdist
    have hbound : dist (H y) w ≤ (A : ℝ) * (q : ℝ) ^ j * R := by
      calc
        _ ≤ (A : ℝ) * dist ((L^[j]) (k y)) p := hgdist
        _ ≤ (A : ℝ) * ((q : ℝ) ^ j * R) := by
          gcongr
          exact hdist.trans (by
            simpa using mul_le_mul_of_nonneg_left (mem_ball.mp hky).le
              (pow_nonneg q.coe_nonneg j))
        _ = _ := (mul_assoc _ _ _).symm
    exact mem_ball.mpr (hbound.trans_lt hj)
  have hHmap : MapsTo H S S := fun y hy => ball_subset_closedBall (hHimage hy)
  have hHLip : LipschitzOnWith (A * (q ^ j * C)) H S :=
    (hglip.mono hBg).comp ((hIterLip j).comp (hklip.mono hSk) hkMap)
      ((hLmaps.iterate j).comp hkMap)
  have hcon : A * (q ^ j * C) < 1 := by exact_mod_cast hj'
  obtain ⟨x, hx, hfix, _, _⟩ := ContractingWith.exists_fixedPoint'
    (isClosed_closedBall.isComplete : IsComplete S) hHmap
    ⟨hcon, hHLip.mapsToRestrict hHmap⟩ (mem_closedBall_self hd.le) (edist_ne_top _ _)
  let N := (m + 1) + j + n
  have hright : ∀ y ∈ S, F^[N] (H y) = y := by
    intro y hy
    have hky := hkMap hy
    change F^[(m + 1) + j + n] (g ((L^[j]) (k y))) = y
    rw [iterate_add_apply, hginv _ (hBg (hLmaps.iterate j hky)),
      iterate_add_apply, hIterInv j hky, hkinv _ (hSk hy)]
  have hxint : x ∈ ball w d := (show H x = x from hfix) ▸ hHimage hx
  exact ⟨x, hSε hx, N, repelling_of_local_inverse hc (by dsimp [N]; omega)
    (closedBall_mem_nhds_of_mem hxint) hcon hfix hright hHLip⟩

theorem repelling_periodic_dense : Specs.YeChenExp.PeriodicDensity.repelling_periodic_dense_type := by
  intro c hc
  change closure {z | ∃ p : ℕ, Repelling c p z} = J c
  apply Subset.antisymm
  · exact closure_minimal (fun z ⟨p, hp⟩ => repelling_mem_julia c hc p z hp)
      (julia_isClosed c)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, p, _, _, _, hp, hpa⟩ :=
      two_bands hc (∅ : Set ℂ) isCompact_empty
    obtain ⟨_, hzero, _, hdense⟩ := backward_orbit_properties hc hp hpa
    change closure (backwardOrbit c p) = J c at hdense
    rw [← hdense]
    apply closure_minimal _ isClosed_closure
    intro w hw
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := mem_backwardOrbit.mp hw
    obtain ⟨x, hx, N, hN⟩ :=
      repelling_near_preimage hc hp hn
        (fun h => hzero (h ▸ hw)) hε
    exact ⟨x, ⟨N, hN⟩, dist_comm x w ▸ hx⟩

theorem periodic_point_in_julia_disk :
    Specs.YeChenExp.PeriodicDensity.periodic_point_in_julia_disk_type := by
  intro c hc w r hmeet
  obtain ⟨z, hz, hzJ⟩ := hmeet
  have hclosure : z ∈ closure {z | ∃ p : ℕ, Repelling c p z} :=
    (repelling_periodic_dense hc).symm ▸ hzJ
  obtain ⟨x, hx, p, hp⟩ :=
    mem_closure_iff.mp hclosure (disk w r) isOpen_ball hz
  exact ⟨x, hx, p, hp.1⟩

theorem dense_finite_repelling_cycles :
    Specs.YeChenExp.PeriodicDensity.dense_finite_repelling_cycles_type := by
  classical
  intro c hc hJ
  change ∃ Z : ℕ → Finset ℂ, Monotone Z ∧
    (∀ n, 2 ≤ (Z n).card ∧
      ∃ C : Finset (ℕ × ℂ), (∀ q ∈ C, Repelling c q.1 q.2) ∧
        (↑(Z n) : Set ℂ) = ⋃ q ∈ C, cycle c q.1 q.2) ∧
    Dense (⋃ n, (↑(Z n) : Set ℂ))
  let P := {z | ∃ p : ℕ, Repelling c p z}
  have hP : Dense P := dense_iff_closure_eq.mpr ((repelling_periodic_dense hc).trans hJ)
  have hcount : P.Countable := (eventually_periodic_countable hc).mono (by
    rintro z ⟨p, hp⟩
    exact ⟨0, p, hp.1⟩)
  obtain ⟨u, hu⟩ := hP.nonempty
  have hopen : IsOpen ({u} : Set ℂ)ᶜ := isClosed_singleton.isOpen_compl
  have hnon : ({u} : Set ℂ)ᶜ.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne u
    exact ⟨v, hv⟩
  obtain ⟨v, hvu, hv⟩ := hP.inter_open_nonempty _ hopen hnon
  obtain ⟨e, he⟩ := hcount.exists_surjective ⟨u, hu⟩
  choose p hp using fun i => (e i).property
  obtain ⟨pu, hpu⟩ := hu
  obtain ⟨pv, hpv⟩ := hv
  let C (n : ℕ) : Finset (ℕ × ℂ) :=
    {(pu, u), (pv, v)} ∪ (Finset.range n).image fun i => (p i, (e i : ℂ))
  let orbit (q : ℕ × ℂ) : Finset ℂ := (finite_range (fun i : Fin q.1 =>
    (f c)^[i.val] q.2)).toFinset
  let Z (n : ℕ) := (C n).biUnion orbit
  have hC : Monotone C := fun _ _ hnm =>
    Finset.union_subset_union (fun _ h => h)
      (Finset.image_subset_image (Finset.range_mono hnm))
  have hrep (n : ℕ) : ∀ q ∈ C n, Repelling c q.1 q.2 := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hpu
      · rw [Finset.mem_singleton.mp hq]
        exact hpv
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      exact hp i
  have hcenter (n : ℕ) {q : ℕ × ℂ} (hq : q ∈ C n) : q.2 ∈ Z n := by
    refine Finset.mem_biUnion.mpr ⟨q, hq, (Finite.mem_toFinset _).mpr ?_⟩
    exact ⟨⟨0, (hrep n q hq).1.1⟩, rfl⟩
  refine ⟨Z, fun _ _ hnm => Finset.biUnion_subset_biUnion_of_subset_left orbit (hC hnm),
    fun n => ⟨?_, C n, hrep n, ?_⟩, hP.mono ?_⟩
  · exact Finset.Nontrivial.two_le_card
      ⟨v, hcenter n (q := (pv, v)) (Finset.mem_union_left _ (by simp)),
        u, hcenter n (q := (pu, u)) (Finset.mem_union_left _ (by simp)), hvu⟩
  · ext x
    simp [Z, orbit, cycle]
  · intro x hx
    obtain ⟨i, hi⟩ := he ⟨x, hx⟩
    have hxi : (e i : ℂ) = x := congrArg Subtype.val hi
    rw [← hxi]
    refine mem_iUnion.mpr ⟨i + 1, hcenter (i + 1) (q := (p i, e i)) ?_⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i), rfl⟩)

end YeChenExp
