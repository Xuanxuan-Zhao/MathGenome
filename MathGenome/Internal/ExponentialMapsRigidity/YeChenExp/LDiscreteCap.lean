import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LDiscreteCap
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAutomorphism

noncomputable section

namespace YeChenExp.LDiscreteCap

open Set Metric Topology D12Complex D12Complex.HalfplaneAutomorphisms Aut MAutomorphism
open scoped Topology
local notation "ℍ" => D12Complex.upperHalfPlane

private theorem chart_cap {B : Set ℂ} {p q P m : ℂ → ℂ}
    (hpq : BiholomorphicPair 𝔻 B p q) (hP : EqOn P p 𝔻) (hm : Continuous m)
    {H : Subgroup (Aut 𝔻)} (hdisc : DiscreteTopology H)
    (hform : ∀ f ∈ H, ∃ a : ℂ, EqOn (p ∘ toPlaneMap f)
      (fun z => p z + a * m (p z)) 𝔻)
    {ξ : ℂ} (hc : ContinuousAt P ξ) (hn : m (P ξ) ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      ∀ f ∈ H, f ≠ 1 →
        Disjoint (toPlaneMap f '' (𝔻 ∩ disk ξ s)) (𝔻 ∩ disk ξ s) := by
  obtain ⟨E, hE, hEi, hchart⟩ := chart_conjugacy hpq
  -- Use complex-valued continuous maps so every parameter defines a map in the same space.
  let inc : C(B, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  let j : Aut B → C(B, ℂ) := fun f => inc.comp (toContinuousMap f)
  have hj : IsEmbedding j :=
    (ContinuousMap.isEmbedding_postcomp inc IsEmbedding.subtypeVal).comp isEmbedding_toContinuousMap
  let k : H → C(B, ℂ) := fun f => j (E f)
  let e : Aut 𝔻 ≃ₜ Aut B := ⟨E.toEquiv, hE, hEi⟩
  have hEm : IsEmbedding E := e.isEmbedding
  have hk : IsEmbedding k := hj.comp (hEm.comp IsEmbedding.subtypeVal)
  have hopen := (discrete_iff_isolated_one H).mp hdisc
  obtain ⟨V, hV, hVk⟩ := hk.isInducing.isOpen_iff.mp hopen
  let F : ℂ → C(B, ℂ) := fun a =>
    ⟨fun w => (w : ℂ) + a * m w,
      continuous_subtype_val.add (continuous_const.mul (hm.comp continuous_subtype_val))⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_subtype_val.comp continuous_snd).add
      (continuous_fst.mul (hm.comp (continuous_subtype_val.comp continuous_snd)))
  have hF0 : F 0 = k 1 := by
    ext w
    simp only [F, k, j, inc, ContinuousMap.coe_mk, ContinuousMap.comp_apply,
      Subgroup.coe_one, map_one, toContinuousMap_apply, one_apply_subtype, zero_mul, add_zero]
  have h0V : F 0 ∈ V := by
    rw [hF0]
    exact (Set.ext_iff.mp hVk 1).mpr (by simp)
  -- A collision determines the parameter, which tends to zero as both points approach ξ.
  let A : ℂ × ℂ → ℂ := fun xy => (P xy.2 - P xy.1) / m (P xy.1)
  have hA : ContinuousAt A (ξ, ξ) :=
    ((hc.comp continuous_snd.continuousAt).sub (hc.comp continuous_fst.continuousAt)).div
      (hm.continuousAt.comp (hc.comp continuous_fst.continuousAt)) hn
  have hAV : ∀ᶠ xy in 𝓝 (ξ, ξ), F (A xy) ∈ V := by
    apply (hF.continuousAt.comp hA).preimage_mem_nhds
    simpa [A] using hV.mem_nhds h0V
  have hNZ : ∀ᶠ xy in 𝓝 (ξ, ξ), m (P xy.1) ≠ 0 :=
    (hm.continuousAt.comp (hc.comp continuous_fst.continuousAt)).preimage_mem_nhds
      (isClosed_singleton.isOpen_compl.mem_nhds hn)
  obtain ⟨r, hr, hrA⟩ := Metric.mem_nhds_iff.mp (hAV.and hNZ)
  refine ⟨min r (1 / 2), lt_min hr (by norm_num), (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro f hf hf1
  refine Set.disjoint_left.mpr ?_
  rintro w ⟨z, hz, rfl⟩ hw
  obtain ⟨a, ha⟩ := hform f hf
  have he : EqOn (toPlaneMap (E f)) (fun w => w + a * m w) B :=
    (hchart f _).mp ha
  have hFa : F a = k ⟨f, hf⟩ := by
    ext u
    exact ((toPlaneMap_apply_coe (E f) u).symm.trans (he u.property)).symm
  have hsmall : (z, toPlaneMap f z) ∈ ball (ξ, ξ) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(show dist z ξ < min r (1 / 2) from hz.2).trans_le (min_le_left _ _),
      (show dist (toPlaneMap f z) ξ < min r (1 / 2) from hw.2).trans_le (min_le_left _ _)⟩
  obtain ⟨haV, hnonzero⟩ := hrA hsmall
  change m (P z) ≠ 0 at hnonzero
  rw [hP hz.1] at hnonzero
  have hcoeff : A (z, toPlaneMap f z) = a := by
    dsimp [A]
    rw [hP hz.1, hP hw.1, show p (toPlaneMap f z) = p z + a * m (p z) from ha hz.1,
      add_sub_cancel_left, mul_div_cancel_right₀ _ hnonzero]
  rw [hcoeff] at haV
  rw [hFa] at haV
  have hh : (⟨f, hf⟩ : H) = 1 := (Set.ext_iff.mp hVk ⟨f, hf⟩).mp haV
  exact hf1 (congrArg Subtype.val hh)

private theorem disk_chart_extension {p q : ℂ → ℂ} (hpq : BiholomorphicPair 𝔻 𝔻 p q) :
    ∃ P : ℂ → ℂ, EqOn P p 𝔻 ∧ (∀ ξ ∈ T, ContinuousAt P ξ ∧ P ξ ≠ 0) ∧ InjOn P T := by
  obtain ⟨⟨a, u⟩, ⟨ha, hu, h⟩, _⟩ := DiskAutomorphisms.classification p ⟨q, hpq⟩
  have han : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  let P : ℂ → ℂ := fun z => u * ((z - a) / (1 - star a * z))
  have hu0 : u ≠ 0 := by
    intro e
    simp [e] at hu
  have norm_boundary {z : ℂ} (hz : z ∈ T) : ‖z‖ = 1 :=
    mem_sphere_zero_iff_norm.mp hz
  have small {z : ℂ} (hz : ‖z‖ = 1) : ‖star a * z‖ < 1 := by
    rwa [norm_mul, norm_star, hz, mul_one]
  have den {z : ℂ} (hz : z ∈ T) : 1 - star a * z ≠ 0 := by
    intro e
    have hlt := small (norm_boundary hz)
    rw [← sub_eq_zero.mp e, norm_one] at hlt
    exact (lt_irrefl _ hlt)
  refine ⟨P, h.symm, ?_, ?_⟩
  · intro z hz
    have hnum : z - a ≠ 0 := by
      intro e
      have he := sub_eq_zero.mp e
      rw [← he, norm_boundary hz] at han
      exact (lt_irrefl _ han)
    exact ⟨continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (den hz)),
      mul_ne_zero hu0 (div_ne_zero hnum (den hz))⟩
  · intro x hx y hy he
    have he' := mul_left_cancel₀ hu0 he
    change (x - a) / (1 - star a * x) = (y - a) / (1 - star a * y) at he'
    have hprod := (div_eq_div_iff (den hx) (den hy)).mp he'
    have hcancel : (1 - star a * a) * (x - y) = 0 := by
      linear_combination hprod
    have hne : 1 - star a * a ≠ 0 := by
      intro e
      have hn : ‖star a * a‖ < 1 := by
        rw [norm_mul, norm_star]
        calc
          ‖a‖ * ‖a‖ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right han.le (norm_nonneg _)
          _ < 1 := by simpa
      rw [← sub_eq_zero.mp e, norm_one] at hn
      exact (lt_irrefl _ hn)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left hne)

private theorem halfplane_chart_extension {p q : ℂ → ℂ}
    (hpq : BiholomorphicPair 𝔻 ℍ p q) :
    ∃ P F : ℂ → ℂ, EqOn P p 𝔻 ∧ InjOn F T ∧
      (∀ ξ ∈ T, F ξ ≠ 1 → ContinuousAt P ξ) ∧
      (∀ ξ : ℂ, F ξ ≠ 1 → F ξ ≠ -1 → P ξ ≠ 0) := by
  -- First extend the disk chart, then use inverse Cayley away from its pole.
  have hC : BiholomorphicPair ℍ 𝔻 cayley cayleyInverse := by
    have h : BiholomorphicPair ℍ D12Complex.unitDisk cayley cayleyInverse :=
      ElementaryMaps.cayley_biholomorphicPair
    rwa [unitDisk_eq_ball] at h
  obtain ⟨F, hF, hc, hi⟩ := disk_chart_extension (pair_comp hpq hC)
  refine ⟨cayleyInverse ∘ F, F, ?_, hi, ?_, ?_⟩
  · intro z hz
    rw [Function.comp_apply, hF hz]
    exact ElementaryMaps.cayley_left_inverse (hpq.2.2.1 hz)
  · intro ξ hξ h1
    have hh := (hc ξ hξ).1
    exact (continuousAt_const.mul (continuousAt_const.add hh)).div
      (continuousAt_const.sub hh) (sub_ne_zero.mpr (Ne.symm h1))
  · intro ξ h1 hm1
    change Complex.I * (1 + F ξ) / (1 - F ξ) ≠ 0
    exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (by
      intro h
      apply hm1
      linear_combination h)) (sub_ne_zero.mpr (Ne.symm h1))

private theorem boundary_exceptions {F : ℂ → ℂ} (hi : InjOn F T) (V : Finset ℂ) :
    ∃ S : Finset ℂ, S.card ≤ V.card ∧ ∀ ξ : ℂ, ξ ∈ S ↔ ξ ∈ T ∧ F ξ ∈ V := by
  let A : Set ℂ := {ξ | ξ ∈ T ∧ F ξ ∈ V}
  have hm : MapsTo F A (↑V : Set ℂ) := fun _ h => h.2
  have hAi : InjOn F A := fun _ hx _ hy e => hi hx.1 hy.1 e
  have hAf : A.Finite := Finite.of_injOn hm hAi V.finite_toSet
  exact ⟨hAf.toFinset, Finset.card_le_card_of_injOn F
    (by simpa only [Finite.coe_toFinset]) (by simpa only [Finite.coe_toFinset]),
    fun _ => Finite.mem_toFinset _⟩

theorem discrete_abelian_displaced_cap :
    Specs.YeChenExp.LDiscreteCap.discrete_abelian_displaced_cap_type := by
  classical
  intro H hd hcomm
  by_cases h : ∃ D ∈ H, D ≠ 1
  swap
  · refine ⟨∅, by simp, by simp, fun ξ hξ hS => ⟨1 / 2, by norm_num, by norm_num, ?_⟩⟩
    exact fun f hf hf1 => (h ⟨f, hf, hf1⟩).elim
  obtain ⟨D, hD, hD1⟩ := h
  rcases disk_normal_forms D hD1 with
    ⟨p, q, u, hpq, hu, hu1, hnormal⟩ |
    ⟨p, q, b, hpq, hb, hnormal⟩ |
    ⟨p, q, r, hpq, hr, hr1, hnormal⟩
  · obtain ⟨P, hP, hPξ, _⟩ := disk_chart_extension hpq
    obtain ⟨E, _, _, hE⟩ := chart_conjugacy hpq
    refine ⟨∅, by simp, by simp, fun ξ hξ _ => ?_⟩
    exact chart_cap hpq hP continuous_id hd (by
      intro f hf
      obtain ⟨v, _, hv⟩ := (elliptic_centralizer (E D) (E f) u hu hu1
        ((hE D _).mp hnormal)).mp ((hcomm f hf D hD).map E)
      refine ⟨v - 1, (hE f (fun w => w + (v - 1) * w)).mpr ?_⟩
      intro z hz
      rw [hv hz]
      dsimp
      ring) (hPξ ξ hξ).1 (hPξ ξ hξ).2
  · obtain ⟨P, F, hP, hi, hPc, _⟩ := halfplane_chart_extension hpq
    obtain ⟨S, hSc, hS⟩ := boundary_exceptions hi {1}
    obtain ⟨E, _, _, hE⟩ := chart_conjugacy hpq
    refine ⟨S, fun ξ hξ => ((hS ξ).mp hξ).1, hSc.trans (by simp), fun ξ hξ hξS => ?_⟩
    have hξ1 : F ξ ≠ 1 := fun e => hξS ((hS ξ).mpr ⟨hξ, by simp [e]⟩)
    exact chart_cap hpq hP (continuous_const (y := (1 : ℂ))) hd (by
      intro f hf
      obtain ⟨a, ha⟩ := (parabolic_centralizer (E D) (E f) b hb
        ((hE D _).mp hnormal)).mp ((hcomm f hf D hD).map E)
      refine ⟨(a : ℂ), (hE f (fun w => w + (a : ℂ) * 1)).mpr ?_⟩
      intro z hz
      simpa only [mul_one] using ha hz) (hPc ξ hξ hξ1) one_ne_zero
  · obtain ⟨P, F, hP, hi, hPc, hPne⟩ := halfplane_chart_extension hpq
    obtain ⟨S, hSc, hS⟩ := boundary_exceptions hi {1, -1}
    obtain ⟨E, _, _, hE⟩ := chart_conjugacy hpq
    refine ⟨S, fun ξ hξ => ((hS ξ).mp hξ).1, hSc.trans ?_, fun ξ hξ hξS => ?_⟩
    · exact (Finset.card_insert_le _ _).trans (by simp)
    have hξ1 : F ξ ≠ 1 := fun e => hξS ((hS ξ).mpr ⟨hξ, by simp [e]⟩)
    have hξn : F ξ ≠ -1 := fun e => hξS ((hS ξ).mpr ⟨hξ, by simp [e]⟩)
    exact chart_cap hpq hP continuous_id hd (by
      intro f hf
      obtain ⟨a, _, ha⟩ := (hyperbolic_centralizer (E D) (E f) r hr hr1
        ((hE D _).mp hnormal)).mp ((hcomm f hf D hD).map E)
      refine ⟨(a : ℂ) - 1, (hE f (fun w => w + ((a : ℂ) - 1) * w)).mpr ?_⟩
      intro z hz
      rw [ha hz]
      dsimp
      ring) (hPc ξ hξ hξ1) (hPne ξ hξ1 hξn)

end YeChenExp.LDiscreteCap
