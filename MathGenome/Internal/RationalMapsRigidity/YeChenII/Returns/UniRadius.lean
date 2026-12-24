import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.UniRadius
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtRadiusDef
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch20.PunctureCompletion
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Set Function GermSpec
open private rat_componentwiseNonconstant from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram

private theorem finite_source_iff (p : S) :
    p ∈ finiteChart.source ↔ p ≠ sphereInfty := Iff.rfl

private theorem finite_source_coe (z : ℂ) : sphereFinite z ∈ finiteChart.source :=
  OnePoint.coe_ne_infty z

private theorem iterate_holomorphic {d : ℕ} (f : Rat d) (n : ℕ) :
    Holomorphic (M := .sphere) (N := .sphere) univ (ratIterate f n) := by
  obtain ⟨g, hg⟩ := rat_iterate f n
  change g.val = ratIterate f n at hg
  rw [← hg]
  exact rat_holomorphic g

private theorem iterate_nonconstant {d : ℕ} (f : Rat d) (n : ℕ) :
    ComponentwiseNonconstant univ (ratIterate f n) := by
  obtain ⟨g, hg⟩ := rat_iterate f n
  change g.val = ratIterate f n at hg
  rw [← hg]
  exact rat_componentwiseNonconstant g

private theorem finite_iterate_holomorphic {d : ℕ} (f : Rat d) (n : ℕ) {U : Set ℂ}
    (hU : IsOpen U) (hfin : MapsTo (ratIterate f n ∘ sphereFinite) U finiteChart.source) :
    HolomorphicOn U (finiteChart ∘ ratIterate f n ∘ sphereFinite) := by
  refine ⟨hU, fun z hz => ?_⟩
  obtain ⟨V, hzV, hV⟩ := ((Germs.holomorphic_iff
    (M := .sphere) (N := .sphere) univ (ratIterate f n)).mp
    (iterate_holomorphic f n)).2 _ (mem_univ _) |>.2
      .finite .finite (finite_source_coe z) (hfin hz)
  exact hV.2 z hzV

private theorem critical_free_on_disk {d : ℕ} {f : Rat d} {h : ℕ} {z : ℂ} {r : ℝ}
    (hr : r ∈ iterateUnivalenceRadii f h z) {w : ℂ} (hw : w ∈ disk z r) :
    sphereFinite w ∉ criticalSet univ (ratIterate f h) := by
  have hD := (Germs.derivative_order (M := .sphere) (N := .sphere)
    (c := .finite) (d := .finite) (x := sphereFinite w)
    (iterate_holomorphic f h) (iterate_nonconstant f h)
    (mem_univ _) (finite_source_coe w) (hr.2.1 hw)).2
  have hne := D12Complex.Ch20.PunctureCompletion.deriv_ne_zero_of_injOn
    hr.2.2.1 hr.2.2.2 hw
  exact fun hc => hne (hD.mp hc)

private theorem local_degree_positive {d : ℕ} (f : Rat d) (p : S) :
    1 ≤ localDegree f.val p := by
  obtain ⟨_, _, _, _, _, hpos, _⟩ := Germs.power_normal_form
    (chosenChart .sphere p) (chosenChart .sphere (f.val p)) (rat_holomorphic f)
    (rat_componentwiseNonconstant f) (mem_univ p) (Germs.chart_valid .sphere p)
    (Germs.chart_valid .sphere (f.val p))
  exact hpos

private theorem critical_at_iterate_of_orbit {d : ℕ} (f : Rat d) {h a : ℕ} {p : S}
    (ha : a < h) (hc : ratIterate f a p ∈ criticalSet univ f.val) :
    p ∈ criticalSet univ (ratIterate f h) := by
  change p ∈ univ ∧ 1 < localDegree (ratIterate f h) p
  refine ⟨mem_univ _, ?_⟩
  change 1 < DegreeDefsSpec.localDegree (RatdefsSpec.ratIterate f h) p
  rw [rat_iterate_localDegree f h p]
  exact lt_of_lt_of_le hc.2 (Finset.single_le_prod
    (fun j _ => local_degree_positive f (ratIterate f j p)) (Finset.mem_range.mpr ha))

theorem exists_finite_critical : UniRadiusSpec.exists_finite_critical_type := by
  intro d f hd
  obtain ⟨p, q, hpq, hp, hq⟩ := rat_exists_two_critical hd f
  rcases D12Complex.sphere_eq_infty_or_finite p with h | ⟨c, rfl⟩
  · rcases D12Complex.sphere_eq_infty_or_finite q with h' | ⟨c, rfl⟩
    · exact (hpq (h.trans h'.symm)).elim
    · exact ⟨c, hq⟩
  · exact ⟨c, hp⟩

private theorem admissible_le_dist_critical {d : ℕ} {f : Rat d} {h : ℕ} (hh : 1 ≤ h)
    {z c : ℂ} {r : ℝ} (hr : r ∈ iterateUnivalenceRadii f h z)
    (hc : sphereFinite c ∈ criticalSet univ f.val) : r ≤ dist z c := by
  by_contra! hcr
  have hcd : c ∈ disk z r := by
    change dist c z < r
    rwa [dist_comm]
  have hic := critical_at_iterate_of_orbit f (a := 0) (p := sphereFinite c)
    (Nat.zero_lt_of_lt hh) hc
  exact critical_free_on_disk hr hcd hic

theorem iterateUnivalenceRadii_bddAbove :
    UniRadiusSpec.iterateUnivalenceRadii_bddAbove_type := by
  intro d f h hd hh z
  obtain ⟨c, hc⟩ := exists_finite_critical f hd
  exact ⟨dist z c, fun _ hr => admissible_le_dist_critical hh hr hc⟩

private theorem admissible_center {d : ℕ} {f : Rat d} {h : ℕ} {z : ℂ} {r : ℝ}
    (hr : r ∈ iterateUnivalenceRadii f h z) :
    ratIterate f h (sphereFinite z) ≠ sphereInfty ∧
      sphereFinite z ∉ criticalSet univ (ratIterate f h) := by
  have hz : z ∈ disk z r := Metric.mem_ball_self hr.1
  exact ⟨(finite_source_iff _).mp (hr.2.1 hz), critical_free_on_disk hr hz⟩

private theorem radius_eq_sSup {d : ℕ} (f : Rat d) (h : ℕ) (hd : 2 ≤ d)
    (hi : sphereInfty ∈ criticalSet univ f.val) (hh : 1 ≤ h) (z : ℂ) :
    iterateUnivalenceRadius f h hd hi hh z = sSup (iterateUnivalenceRadii f h z) := by
  classical
  unfold iterateUnivalenceRadius
  split
  · rename_i hbad
    have hempty : iterateUnivalenceRadii f h z = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨hp, hc⟩ := admissible_center hr
      exact hbad.elim hp hc
    rw [hempty, Real.sSup_empty]
  · rfl

private theorem admissible_nonempty {d : ℕ} (f : Rat d) (h : ℕ) (z : ℂ)
    (hp : ratIterate f h (sphereFinite z) ≠ sphereInfty)
    (hc : sphereFinite z ∉ criticalSet univ (ratIterate f h)) :
    (iterateUnivalenceRadii f h z).Nonempty := by
  let F := ratIterate f h
  have hF := iterate_holomorphic f h
  have hdeg : localDegree F (sphereFinite z) = 1 := by
    obtain ⟨g, hg⟩ := rat_iterate f h
    have hpos : 1 ≤ localDegree F (sphereFinite z) := by
      change 1 ≤ DegreeDefsSpec.localDegree (RatdefsSpec.ratIterate f h) (sphereFinite z)
      rw [← hg]
      exact local_degree_positive g (sphereFinite z)
    have hle : ¬ 1 < localDegree F (sphereFinite z) := fun hl => hc ⟨mem_univ _, hl⟩
    exact le_antisymm (Nat.le_of_not_gt hle) hpos
  obtain ⟨W, V, g, hzW, _, _, hW, _, _, _, hleft, _⟩ :=
    Germs.local_inverse hF (mem_univ (sphereFinite z)) hdeg
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun x =>
    (((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ F).mp hF).2 x (mem_univ x)).1
  have hopen : IsOpen (sphereFinite ⁻¹' W ∩ (F ∘ sphereFinite) ⁻¹' finiteChart.source) :=
    (hW.1.preimage D12Complex.continuous_sphereFinite).inter
      (D12Complex.finiteChart_homeomorph.1.preimage (hcont.comp D12Complex.continuous_sphereFinite))
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen z ⟨hzW, (finite_source_iff _).mpr hp⟩
  have hfin : MapsTo (F ∘ sphereFinite) (disk z r) finiteChart.source :=
    fun _ hy => (hsub hy).2
  refine ⟨r, hr, hfin, finite_iterate_holomorphic f h Metric.isOpen_ball hfin, ?_⟩
  intro a ha b hb hab
  exact D12Complex.sphereFinite_injective
    (hleft.injOn (hsub ha).1 (hsub hb).1 (finiteChart.injOn (hfin ha) (hfin hb) hab))

theorem iterateUnivalenceRadius_nonneg : UniRadiusSpec.iterateUnivalenceRadius_nonneg_type := by
  intro d f h hd hi hh z
  change sphereInfty ∈ criticalSet univ f.val at hi
  change 0 ≤ iterateUnivalenceRadius f h hd hi hh z
  rw [radius_eq_sSup]
  by_cases hs : (iterateUnivalenceRadii f h z).Nonempty
  · obtain ⟨r, hr⟩ := hs
    exact hr.1.le.trans (le_csSup (iterateUnivalenceRadii_bddAbove f h hd hh z) hr)
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Real.sSup_empty]

theorem iterateUnivalenceRadius_pos_iff : UniRadiusSpec.iterateUnivalenceRadius_pos_iff_type := by
  intro d f h hd hi hh z
  change sphereInfty ∈ criticalSet univ f.val at hi
  change 0 < iterateUnivalenceRadius f h hd hi hh z ↔
    ratIterate f h (sphereFinite z) ≠ sphereInfty ∧
      sphereFinite z ∉ criticalSet univ (ratIterate f h)
  rw [radius_eq_sSup]
  constructor
  · intro hpos
    by_cases hs : (iterateUnivalenceRadii f h z).Nonempty
    · obtain ⟨r, hr⟩ := hs
      exact admissible_center hr
    · rw [Set.not_nonempty_iff_eq_empty.mp hs, Real.sSup_empty] at hpos
      exact (lt_irrefl _ hpos).elim
  · rintro ⟨hp, hc⟩
    obtain ⟨r, hr⟩ := admissible_nonempty f h z hp hc
    exact hr.1.trans_le (le_csSup (iterateUnivalenceRadii_bddAbove f h hd hh z) hr)

theorem iterateUnivalenceRadius_le_dist_critical :
    UniRadiusSpec.iterateUnivalenceRadius_le_dist_critical_type := by
  intro d f h hd hi hh z c hc
  change sphereInfty ∈ criticalSet univ f.val at hi
  change iterateUnivalenceRadius f h hd hi hh z ≤ dist z c
  rw [radius_eq_sSup]
  by_cases hs : (iterateUnivalenceRadii f h z).Nonempty
  · exact csSup_le hs fun _ hr => admissible_le_dist_critical hh hr hc
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Real.sSup_empty]
    exact dist_nonneg

private theorem radius_le_add_dist {d : ℕ} (f : Rat d) (h : ℕ) (hd : 2 ≤ d)
    (hi : sphereInfty ∈ criticalSet univ f.val) (hh : 1 ≤ h) (z w : ℂ) :
    iterateUnivalenceRadius f h hd hi hh z ≤ iterateUnivalenceRadius f h hd hi hh w + dist z w := by
  rw [radius_eq_sSup f h hd hi hh z]
  by_cases hs : (iterateUnivalenceRadii f h z).Nonempty
  · apply csSup_le hs
    intro r hr
    by_cases hdist : r ≤ dist z w
    · exact hdist.trans (le_add_of_nonneg_left (iterateUnivalenceRadius_nonneg f h hd hi hh w))
    · have hsub : disk w (r - dist z w) ⊆ disk z r := by
        intro x hx
        change dist x w < r - dist z w at hx
        change dist x z < r
        have ht := dist_triangle x w z
        rw [dist_comm w z] at ht
        linarith
      have hwr : r - dist z w ∈ iterateUnivalenceRadii f h w :=
        ⟨sub_pos.mpr (lt_of_not_ge hdist), hr.2.1.mono_left hsub,
          ⟨⟨Metric.isOpen_ball, fun x hx => hr.2.2.1.2 x (hsub hx)⟩, hr.2.2.2.mono hsub⟩⟩
      have hle : r - dist z w ≤ iterateUnivalenceRadius f h hd hi hh w := by
        rw [radius_eq_sSup]
        exact le_csSup (iterateUnivalenceRadii_bddAbove f h hd hh w) hwr
      exact sub_le_iff_le_add.mp hle
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Real.sSup_empty]
    exact add_nonneg (iterateUnivalenceRadius_nonneg f h hd hi hh w) dist_nonneg

theorem iterateUnivalenceRadius_lipschitz : UniRadiusSpec.iterateUnivalenceRadius_lipschitz_type := by
  intro d f h hd hi hh
  exact LipschitzWith.of_le_add (radius_le_add_dist f h hd hi hh)

theorem ratIterate_prefix_univalent : UniRadiusSpec.ratIterate_prefix_univalent_type := by
  intro d f h hi z r hr a ha
  have hfin : MapsTo (ratIterate f a ∘ sphereFinite) (disk z r) finiteChart.source := by
    intro x hx
    apply (finite_source_iff _).mpr
    intro hp
    have hcrit := critical_free_on_disk hr hx
    rcases lt_or_eq_of_le ha with hlt | rfl
    · apply hcrit (critical_at_iterate_of_orbit f hlt ?_)
      change ratIterate f a (sphereFinite x) = sphereInfty at hp
      rw [hp]
      exact hi
    · exact (finite_source_iff _).mp (hr.2.1 hx) hp
  refine ⟨hfin, finite_iterate_holomorphic f a Metric.isOpen_ball hfin, ?_⟩
  intro x hx y hy heq
  apply hr.2.2.2 hx hy
  have he := finiteChart.injOn (hfin hx) (hfin hy) heq
  have hsplit : ratIterate f h = ratIterate f (h - a) ∘ ratIterate f a := by
    change f.val^[h] = f.val^[h - a] ∘ f.val^[a]
    rw [← Function.iterate_add, Nat.sub_add_cancel ha]
  change finiteChart (ratIterate f h (sphereFinite x)) =
    finiteChart (ratIterate f h (sphereFinite y))
  rw [hsplit]
  exact congrArg (finiteChart ∘ ratIterate f (h - a)) he

private theorem radius_admissible {d : ℕ} (f : Rat d) (h : ℕ) (hd : 2 ≤ d)
    (hi : sphereInfty ∈ criticalSet univ f.val) (hh : 1 ≤ h) (z : ℂ)
    (hpos : 0 < iterateUnivalenceRadius f h hd hi hh z) :
    iterateUnivalenceRadius f h hd hi hh z ∈ iterateUnivalenceRadii f h z := by
  let R := iterateUnivalenceRadius f h hd hi hh z
  have hgood := (iterateUnivalenceRadius_pos_iff f h hd hi hh z).mp hpos
  have hlocal (s : ℝ) (hs : s < R) : ∃ r ∈ iterateUnivalenceRadii f h z, s < r := by
    apply exists_lt_of_lt_csSup (admissible_nonempty f h z hgood.1 hgood.2)
    rwa [← radius_eq_sSup f h hd hi hh z]
  have hfin : MapsTo (ratIterate f h ∘ sphereFinite) (disk z R) finiteChart.source := by
    intro x hx
    obtain ⟨r, hr, hxr⟩ := hlocal (dist x z) hx
    exact hr.2.1 hxr
  refine ⟨hpos, hfin, finite_iterate_holomorphic f h Metric.isOpen_ball hfin, ?_⟩
  intro x hx y hy heq
  obtain ⟨r, hr, hxy⟩ := hlocal (max (dist x z) (dist y z)) (max_lt hx hy)
  exact hr.2.2.2 ((le_max_left _ _).trans_lt hxy) ((le_max_right _ _).trans_lt hxy) heq

theorem iterateUnivalenceRadius_prefix_univalent :
    UniRadiusSpec.iterateUnivalenceRadius_prefix_univalent_type := by
  intro d f h hd hi hh z
  dsimp only
  intro hpos a ha
  exact ratIterate_prefix_univalent f h hi z _ (radius_admissible f h hd hi hh z hpos) a ha

end YeChenII
