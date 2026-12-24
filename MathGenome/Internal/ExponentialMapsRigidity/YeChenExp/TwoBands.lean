import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.TwoBands
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.HighFixed
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzleDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Planar
import Mathlib.Analysis.Normed.Group.Bounded

noncomputable section

open Filter Function Set D12Complex
open scoped Topology

namespace YeChenExp

def highBandBoundary := Specs.YeChenExp.TwoBands.highBandBoundary

private def withInfinity (A : Set ℂ) : Set (OnePoint ℂ) :=
  insert OnePoint.infty (OnePoint.some '' A)

private theorem finite_mem_withInfinity {A : Set ℂ} {z : ℂ} :
    OnePoint.some z ∈ withInfinity A ↔ z ∈ A := by
  simp [withInfinity, OnePoint.coe_ne_infty]

private theorem withInfinity_band (k : ℤ) :
    IsCompact (withInfinity (highFixedBand k)) ∧ IsConnected (withInfinity (highFixedBand k)) := by
  let Q := highFixedBand k
  obtain ⟨hclosed, hconvex⟩ := highFixedBand_closed_convex k
  have hinf : (OnePoint.infty : OnePoint ℂ) ∈ withInfinity Q := mem_insert _ _
  have hclosed' : IsClosed (withInfinity Q) := by
    apply (OnePoint.isClosed_iff_of_mem hinf).2
    convert hclosed using 1
    ext z
    exact finite_mem_withInfinity
  have hlim : (OnePoint.infty : OnePoint ℂ) ∈ closure (OnePoint.some '' Q) := by
    let ray : ℝ → ℂ := fun t => ⟨t, 2 * Real.pi * (k : ℝ)⟩
    have hnorm : Tendsto (fun t => ‖ray t‖) atTop atTop :=
      tendsto_atTop_mono (fun t => Complex.re_le_norm (ray t)) tendsto_id
    have hray : Tendsto ray atTop (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_norm_atTop_iff_cobounded.mp hnorm
    apply mem_closure_of_tendsto (OnePoint.tendsto_coe_infty.comp hray)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact ⟨ray t, ⟨ht, by simp [ray, Real.pi_pos.le]⟩, rfl⟩
  have heq : closure (OnePoint.some '' Q) = withInfinity Q :=
    (closure_minimal (subset_insert _ _) hclosed').antisymm
      (insert_subset hlim subset_closure)
  refine ⟨hclosed'.isCompact, ?_⟩
  rw [← heq]
  exact ((hconvex.isConnected ⟨⟨1, 2 * Real.pi * (k : ℝ)⟩,  le_rfl,
    by simp [Real.pi_pos.le]⟩).image _ OnePoint.continuous_coe.continuousOn).closure

private theorem branch_continuous_withInfinity (c : ℂ) (k : ℤ) :
    ContinuousOn (OnePoint.map (highFixedBranch c k)) (withInfinity (highFixedBand k)) := by
  let L := highFixedBranch c k
  intro z hz
  apply ContinuousAt.continuousWithinAt
  induction z using OnePoint.rec with
  | infty =>
    apply OnePoint.continuousAt_infty'.2
    refine OnePoint.tendsto_coe_infty.comp ?_
    change Tendsto L (coclosedCompact ℂ) (coclosedCompact ℂ)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    have hlog : Tendsto (fun z : ℂ => Real.log ‖z‖) (Bornology.cobounded ℂ) atTop :=
      Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop
    apply tendsto_atTop.2
    intro R
    filter_upwards [hlog.eventually_ge_atTop (R + (Complex.log c).re)] with z hz
    calc
      R ≤ (L z).re := by
        change R ≤ (Complex.log z - Complex.log c +
          (k : ℂ) * (2 * Real.pi * Complex.I)).re
        simpa [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.log_re,
          sub_eq_add_neg, add_comm] using (le_sub_iff_add_le.mpr hz)
      _ ≤ ‖L z‖ := Complex.re_le_norm _
  | coe z =>
    apply OnePoint.continuousAt_coe.mpr
    have hzQ := finite_mem_withInfinity.mp hz
    have hpos : 0 < z.re := lt_of_lt_of_le zero_lt_one hzQ.1
    have hlog := continuousAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl hpos))
    have hL : ContinuousAt L z := (hlog.sub continuousAt_const).add continuousAt_const
    exact OnePoint.continuous_coe.continuousAt.comp hL

private theorem branch_image_withInfinity (L : ℂ → ℂ) (A : Set ℂ) :
    OnePoint.map L '' withInfinity A = withInfinity (L '' A) := by
  rw [withInfinity, image_insert_eq, image_image, withInfinity, image_image]
  rfl

private theorem compact_connected_boundary {c : ℂ} {k : ℤ}
    (hL : MapsTo (highFixedBranch c k) (highFixedBand k) (highFixedBand k)) :
    IsCompact (withInfinity (highBandBoundary c k)) ∧
      IsConnected (withInfinity (highBandBoundary c k)) := by
  let L := highFixedBranch c k
  let Q := highFixedBand k
  let A : ℕ → Set ℂ := fun n => L^[n] '' Q
  let E : ℕ → Set (OnePoint ℂ) := fun n => withInfinity (A n)
  have hAQ (n : ℕ) : A n ⊆ Q := (hL.iterate n).image_subset
  have hAnt : Antitone E := antitone_nat_of_succ_le fun n =>
    insert_subset_insert (image_mono (show A (n + 1) ⊆ A n by
      have h : L^[n] '' (L '' Q) ⊆ L^[n] '' Q := image_mono hL.image_subset
      simpa only [A, iterate_succ, image_image, comp_apply] using h))
  have hE (n : ℕ) : IsCompact (E n) ∧ IsConnected (E n) := by
    induction n with
    | zero => simpa [E, A, Q] using withInfinity_band k
    | succ n ih =>
      have hsucc : E (n + 1) = OnePoint.map L '' E n := by
        simp only [E, branch_image_withInfinity, A, iterate_succ', image_image, comp_apply]
      have hcont : ContinuousOn (OnePoint.map L) (E n) :=
        (branch_continuous_withInfinity c k).mono (insert_subset_insert (image_mono (hAQ n)))
      rw [hsucc]
      exact ⟨ih.1.image_of_continuousOn hcont, ih.2.image _ hcont⟩
  have heq : (⋂ n, E n) = withInfinity (highBandBoundary c k) := by
    ext z
    induction z using OnePoint.rec with
    | infty => simp [E, withInfinity]
    | coe z =>
      simp only [mem_iInter, E, finite_mem_withInfinity]
      change (∀ n, z ∈ A n) ↔ z ∈ ⋂ n, A n
      exact mem_iInter.symm
  rw [← heq]
  exact nested_compact_connected_intersection E hAnt (fun n => (hE n).1) (fun n => (hE n).2)

theorem high_band_boundaries : Specs.YeChenExp.TwoBands.high_band_boundaries_type := by
  intro c hc
  obtain ⟨K, hK, hall⟩ := high_fixed_points hc
  refine ⟨K, hK, fun k hk => ?_⟩
  obtain ⟨hinv, _, hL, _, p, hpQ, hpL, hpf, hpim, _, hprep⟩ := hall k hk
  let Q := highFixedBand k
  let L := highFixedBranch c k
  let Γ := highBandBoundary c k
  have hΓ : Γ = ⋂ n : ℕ, L^[n] '' Q := rfl
  have hsub : Γ ⊆ Q := by
    rw [hΓ]
    intro z hz
    simpa using mem_iInter.mp hz 0
  have hf : MapsTo (f c) Γ Γ := by
    rw [hΓ]
    intro z hz
    refine mem_iInter.mpr fun n => ?_
    obtain ⟨w, hw, hwz⟩ := mem_iInter.mp hz (n + 1)
    rw [iterate_succ_apply'] at hwz
    exact ⟨w, hw, (hinv _ (hL.iterate n hw)).1.symm.trans (congrArg (f c) hwz)⟩
  obtain ⟨hcompact, hconnected⟩ := compact_connected_boundary hL
  have hpre : OnePoint.some ⁻¹' withInfinity Γ = Γ :=
    Set.ext fun _ => finite_mem_withInfinity
  have hclosed : IsClosed Γ := by
    rw [← hpre]
    exact hcompact.isClosed.preimage OnePoint.continuous_coe
  have hsimp (z : ℂ) (hz : z ∈ Γᶜ) :
      IsSimplyConnected (connectedComponentIn Γᶜ z) := by
    have heq : sphereFinite ⁻¹' (withInfinity Γ)ᶜ = Γᶜ := congrArg compl hpre
    rw [← heq] at hz ⊢
    exact (spherical_continuum_planeComponent (withInfinity Γ) hcompact hconnected
      (mem_insert _ _) z hz).2
  have hpΓ : p ∈ Γ := by
    rw [hΓ]
    exact mem_iInter.mpr fun n => ⟨p, hpQ, iterate_fixed hpL n⟩
  exact ⟨hsub, hclosed, hf, hcompact, hconnected, hsimp, p, hpΓ, hpL, hpf, hpim, hprep⟩

private theorem band_height {k : ℤ} {z : ℂ} (hz : z ∈ highFixedBand k) :
    2 * Real.pi * (k : ℝ) - 2 * Real.pi ≤ z.im ∧
      z.im ≤ 2 * Real.pi * (k : ℝ) + 2 * Real.pi := by
  have h := abs_le.mp hz.2
  constructor <;> linarith [h.1, h.2]

theorem two_bands : Specs.YeChenExp.TwoBands.two_bands_type := by
  intro c hc S hS
  obtain ⟨K, hK, hall⟩ := high_band_boundaries hc
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  obtain ⟨k, hk⟩ := exists_int_gt (max (K : ℝ) (1 + R / (2 * Real.pi)))
  have hkK : K ≤ k := by exact_mod_cast ((le_max_left _ _).trans_lt hk).le
  have hkR : R < 2 * Real.pi * (k : ℝ) - 2 * Real.pi := by
    have h : 1 + R / (2 * Real.pi) < (k : ℝ) := (le_max_right _ _).trans_lt hk
    have h' := (div_lt_iff₀ (show 0 < 2 * Real.pi by positivity)).mp
      (show R / (2 * Real.pi) < (k : ℝ) - 1 by linarith)
    linarith
  let l : ℤ := k + 3
  have hlK : K ≤ l := by dsimp [l]; omega
  have hgap : 2 * Real.pi * (k : ℝ) + 2 * Real.pi <
      2 * Real.pi * (l : ℝ) - 2 * Real.pi := by
    push_cast [l]
    linarith [Real.pi_pos]
  obtain ⟨hsk, hck, hfk, _, _, hsimk, p, hp, _, hpf, hpim, hpr⟩ := hall k hkK
  obtain ⟨hsl, hcl, hfl, _, _, hsiml, q, hq, _, hqf, hqim, hqr⟩ := hall l hlK
  have hd : Disjoint (highBandBoundary c k) (highBandBoundary c l) := by
    refine disjoint_left.mpr fun z hzk hzl => ?_
    exact (not_lt_of_ge ((band_height (hsl hzl)).1.trans (band_height (hsk hzk)).2)) hgap
  refine ⟨k, l, hK.trans hkK, le_rfl, ?_, hd, ?_⟩
  · intro z hz w hw
    have hzR := (Complex.im_le_norm z).trans (hR z hz)
    rcases hw with hw | hw
    · exact (hzR.trans_lt hkR).trans_le (band_height hw).1
    · have hwlo := (band_height hw).1
      exact (hzR.trans_lt hkR).trans_le (by linarith only [hgap, hwlo, Real.pi_pos])
  have hchoose : CentralOrbitAvoids c (highBandBoundary c k) ∨
      CentralOrbitAvoids c (highBandBoundary c l) := by
    by_contra! h
    change (¬ ∀ j, a c j ∉ highBandBoundary c k) ∧
      (¬ ∀ j, a c j ∉ highBandBoundary c l) at h
    push Not at h
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := h
    have ha (i j : ℕ) : a c (i + j) = (f c)^[i] (a c j) :=
      iterate_add_apply (f c) i j 0
    have hkm : a c (n + m) ∈ highBandBoundary c k := by
      rw [ha]
      exact hfk.iterate n hm
    have hln : a c (n + m) ∈ highBandBoundary c l := by
      rw [Nat.add_comm, ha]
      exact hfl.iterate m hn
    exact disjoint_left.mp hd hkm hln
  rcases hchoose with hkavoid | hlavoid
  · exact ⟨k, by simp, ⟨hc, ⟨p, hp⟩, hck, hfk, hkavoid 0, hsimk⟩, hkavoid,
      p, hp, hpf, hpim, hpr, fun ⟨j, hj⟩ => hkavoid j (hj.symm ▸ hp)⟩
  · exact ⟨l, by simp, ⟨hc, ⟨q, hq⟩, hcl, hfl, hlavoid 0, hsiml⟩, hlavoid,
      q, hq, hqf, hqim, hqr, fun ⟨j, hj⟩ => hlavoid j (hj.symm ▸ hq)⟩

end YeChenExp
