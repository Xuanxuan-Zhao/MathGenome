import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_NOETHERIAN
import Mathlib.Analysis.InnerProductSpace.Basic
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D03_LOCAL_ANALYTIC
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CoverConnected
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.OrdinarySheets
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.AnalyticPaths
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.DimensionDrop
noncomputable section
open Filter Topology Set Metric
universe u
namespace FourVolumes.AN05

theorem localAnalyticPaths_conditional (h : Expected.complexSpaceLocallyPathConnected.{u}) :
    Expected.localAnalyticPaths.{u} := h

theorem localAnalyticDimension_conditional (h : Expected.dimensionDrop) :
    Expected.localAnalyticDimension := h

namespace LocalMaximum
open Sheets
open private Sheets.discConnected from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CoverConnected
open private BoundedExtension.dense BoundedExtension.openDiff from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_BOUNDED_EXTENSION
variable {n d : ℕ} {P : Ideal (Rn n)} {b : ProjectionBase P d}

private lemma strictSum (s : Finset (Cn n)) (f : Cn n → ℂ) (c : ℂ)
    (h : ∀ x ∈ s, ‖f x‖ ≤ ‖c‖) (e : ∑ x ∈ s, f x = s.card • c) :
    ∀ x ∈ s, f x = c := by
  intro x hx
  by_contra ne
  have lt : ‖f x + c‖ < ‖c‖ + ‖c‖ := by
    have hp := parallelogram_law_with_norm ℝ (f x) c
    have hd := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
    nlinarith [sq_le_sq' ((neg_nonpos.mpr (norm_nonneg c)).trans (norm_nonneg (f x))) (h x hx),
      norm_nonneg (f x + c), norm_nonneg c]
  have H : ‖∑ y ∈ s, (f y + c)‖ < ∑ _y ∈ s, (‖c‖ + ‖c‖) :=
    (norm_sum_le _ _).trans_lt (Finset.sum_lt_sum
      (fun y hy => (norm_add_le _ _).trans (add_le_add_left (h y hy) _)) ⟨x,hx,lt⟩)
  rw [Finset.sum_add_distrib,e,Finset.sum_const,Finset.sum_const,← smul_add,
    nsmul_eq_mul, norm_mul, Complex.norm_natCast, show c + c = (2 : ℂ) * c by ring, norm_mul] at H
  simp only [Complex.norm_ofNat,nsmul_eq_mul] at H
  linarith

private lemma traceMax {D E : Set (Cn d)} (h0 : 0 ∈ D) (hc : IsConnected D)
    (ha : IsAnalyticSubset D E) (hn : ∀ x ∈ D, ¬ connectedComponentIn D x ⊆ E)
    (t : Cn d → ℂ) (ht : HolomorphicOn t (D \ E)) (c : ℂ)
    (hb : ∀ z ∈ D \ E, ‖t z‖ ≤ ‖c‖) (hl : Tendsto t (𝓝[D \ E] 0) (𝓝 c)) :
    ∀ z ∈ D \ E, t z = c := by
  obtain ⟨F,hF,e,_⟩ := boundedExtension ha hn ht
    (fun _ _ => ⟨‖c‖,eventually_mem_nhdsWithin.mono hb⟩)
  have hcont := (powerDifferentiable hF).continuousOn
  have de := BoundedExtension.dense ha hn
  have : (𝓝[D \ E] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (de h0)
  have eq : F 0 = c := tendsto_nhds_unique ((hcont 0 h0).mono sdiff_subset)
    (hl.congr' (eventually_mem_nhdsWithin.mono fun _ h => (e h).symm))
  have bound : ∀ z ∈ D, ‖F z‖ ≤ ‖c‖ := by
    intro z hz
    have : (𝓝[D \ E] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (de hz)
    apply le_of_tendsto ((hcont z hz).mono (sdiff_subset : D \ E ⊆ D)).norm
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    rw [e hy]
    exact hb y hy
  have hm : IsLocalMaxOn (fun z => ‖F z‖) D 0 :=
    eventually_mem_nhdsWithin.mono fun y hy => (bound y hy).trans_eq (congrArg norm eq.symm)
  exact fun z hz => (e hz).symm.trans ((maximumModulus ha.1 hc hF h0 hm z hz.1).trans eq)

set_option maxHeartbeats 900000 in
private lemma sheetsMax (a : ProjectionData b) {c : Fin n → ℂ} {k : ℕ}
    {g : Fin k → Cn n → ℂ} {r : Trans n d → ℝ} {s : Polyradius d}
    (H : Adapted a c g r s) {f : Cn n → ℂ}
    (hf : DifferentiableAt ℂ f 0)
    (hb : ∀ x ∈ (base b ⁻¹' polydisc 0 s ∩ tube b r) ∩ locus g,
      DifferentiableAt ℂ f x ∧ ‖f x‖ ≤ ‖f 0‖) :
    ∀ x ∈ (base b ⁻¹' polydisc 0 s ∩ tube b r) ∩ locus g,
      rep (projectionDelta a.Q) (base b x) ≠ 0 → f x = f 0 := by
  classical
  let D := polydisc 0 s
  let δ := rep (projectionDelta a.Q)
  let E := {z | z ∈ D ∧ δ z = 0}
  let O := D \ E
  let Y := (base b ⁻¹' D ∩ tube b r) ∩ locus g
  obtain ⟨_,hδ,_,_,hw,_,fin,_,sheets⟩ := H
  have hd := Sheets.discConnected s
  have h0 : 0 ∈ D := GermSeries.discZero s
  have op : IsOpen D := GermSeries.discOpen s
  have ha : IsAnalyticSubset D E := by
    refine ⟨op,fun _ h => h.1,fun z hz => ⟨D,op,hz,Subset.rfl,1,fun _ => δ,fun _ => hδ,?_⟩⟩
    exact fun y hy => ⟨fun h _ => h.2, fun h => ⟨hy,h 0⟩⟩
  have hn : ∀ x ∈ D, ¬ connectedComponentIn D x ⊆ E := by
    intro x hx HZ
    have e := (hd.isPreconnected.subset_connectedComponentIn hx (Subset.rfl : D ⊆ D)).trans HZ
    apply a.nonzero
    apply Subtype.ext
    rw [← (projectionDelta a.Q).property.choose_spec.2]
    exact Germ.coe_eq.mpr (show δ =ᶠ[𝓝 0] (fun _ => 0) from
      (op.eventually_mem h0).mono fun z hz => (e hz).2)
  let L (z : Cn d) := if h : z ∈ D then (fin z h).toFinset else ∅
  have mem {y} (hy : y ∈ O) {x} : x ∈ L y ↔ x ∈ Y ∧ base b x = y := by
    simp only [L,dite_eq_left hy.1,Finite.mem_toFinset]; rfl
  let t (y) := ∑ x ∈ L y, f x
  have loc (z) (hz : z ∈ O) : ∃ p : Fin a.q → Cn d → Cn n,
      (∀ i, DifferentiableAt ℂ (p i) z) ∧
      ∀ᶠ y in 𝓝 z, Function.Injective (fun i => p i y) ∧
        L y = Finset.univ.image (fun i => p i y) := by
    obtain ⟨V,hzV,sub,p,hp,he⟩ := (sheets z hz.1 (fun h => hz.2 ⟨hz.1,h⟩)).2
    have hv := (hp ⟨0,a.positive⟩).1.mem_nhds hzV
    refine ⟨p,fun i => differentiableAt_pi.mpr fun j =>
      (powerDifferentiable ((hp i).2 j)).differentiableAt hv,?_⟩
    filter_upwards [hv] with y hy
    have oy : y ∈ O := ⟨(sub hy).1,fun h => (sub hy).2 h.2⟩
    refine ⟨(he y hy).1,?_⟩
    ext x
    rw [mem oy,Finset.mem_image]
    simpa [Set.mem_range,Y,D] using (Set.ext_iff.mp (he y hy).2 x).symm
  have card (z) (hz : z ∈ O) : (L z).card = a.q := by
    obtain ⟨p,_,h⟩ := loc z hz
    rw [h.self_of_nhds.2,Finset.card_image_of_injective _ h.self_of_nhds.1]
    simp
  have eqsum (y) (p : Fin a.q → Cn d → Cn n)
      (h : Function.Injective (fun i => p i y) ∧ L y = Finset.univ.image (fun i => p i y)) :
      t y = ∑ i, f (p i y) := by
    unfold t
    rw [h.2,Finset.sum_image h.1.injOn]
  have ht : HolomorphicOn t O := by
    apply (holomorphicIff (BoundedExtension.openDiff ha)).2
    intro z hz
    obtain ⟨p,hp,h⟩ := loc z hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.congr_of_eventuallyEq (f := fun y => ∑ i, f (p i y))
    · apply DifferentiableAt.fun_sum
      intro i _
      have hi : p i z ∈ L z := by rw [h.self_of_nhds.2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      exact (hb _ ((mem hz).mp hi).1).1.comp z (hp i)
    · exact h.mono fun y => eqsum y p
  have bound (z) (hz : z ∈ O) : ‖t z‖ ≤ ‖a.q • f 0‖ := by
    apply (norm_sum_le _ _).trans
    have h := Finset.sum_le_sum (s := L z) (f := fun x => ‖f x‖) (g := fun _ => ‖f 0‖)
      (fun x hx => (hb x ((mem hz).mp hx).1).2)
    simpa [card z hz,nsmul_eq_mul] using h
  choose! p _ hp using loc
  have hi (i : Fin a.q) : ∀ᶠ z in 𝓝[O] 0, p z i z ∈ Y ∧ base b (p z i z) = z := by
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    apply (mem hz).mp
    rw [(hp z hz).self_of_nhds.2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have lim (i : Fin a.q) : Tendsto (fun z => f (p z i z)) (𝓝[O] 0) (𝓝 (f 0)) := by
    apply hf.continuousAt.tendsto.comp (f := fun z => p z i z)
    apply Sheets.to_zero a
    · exact (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ((hi i).mono fun _ h => h.2.symm)
    · exact fun j => (hi i).mono fun _ h => ((hw _ h.1).2 j).1
  have hl : Tendsto t (𝓝[O] 0) (𝓝 (a.q • f 0)) := by
    have h := tendsto_finsetSum Finset.univ (fun i _ => lim i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin] at h
    exact h.congr' (eventually_mem_nhdsWithin.mono fun z hz =>
      (eqsum z (p z) (hp z hz).self_of_nhds).symm)
  intro x hx hδx
  have ho : base b x ∈ O := ⟨hx.1.1,fun h => hδx h.2⟩
  have e := traceMax h0 hd ha hn t ht _ bound hl _ ho
  exact strictSum (L (base b x)) f (f 0) (fun _ h => (hb _ ((mem ho).mp h).1).2)
    (by rw [card _ ho]; exact e) x ((mem ho).mpr ⟨hx,rfl⟩)

private lemma ultraPrime (l : Ultrafilter (Cn n))
    (h : Tendsto id (l : Filter (Cn n)) (𝓝 0)) :
    (RingHom.ker (along h)).IsPrime := by
  refine ⟨RingHom.ker_ne_top _,?_⟩
  intro x y he
  simp only [RingHom.mem_ker,map_mul,along_rep] at he ⊢
  have H : ∀ᶠ z in (l : Filter (Cn n)), rep x z * rep y z = 0 :=
    Germ.coe_eq.mp (show ((fun z => rep x z * rep y z) : Germ (l : Filter (Cn n)) ℂ) =
      ((fun _ : Cn n => (0 : ℂ)) : Germ (l : Filter (Cn n)) ℂ) from he)
  exact (Ultrafilter.eventually_or.mp (H.mono fun _ hz => mul_eq_zero.mp hz)).imp
    (fun h => Germ.coe_eq.mpr h) (fun h => Germ.coe_eq.mpr h)

private lemma locusTransfer {k : ℕ} (G : Fin k → Rn n) (hG : Ideal.span (range G) = P)
    {u : Cn n → ℂ} {v : Rn n} (hv : v ∈ P)
    (e : v.val = (u : Germ (𝓝 (0 : Cn n)) ℂ)) :
    ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ locus (rep ∘ G) → u z = 0 := by
  let l := 𝓝 (0 : Cn n) ⊓ 𝓟 (locus (rep ∘ G))
  have h : Tendsto id l (𝓝 0) := tendsto_id.mono_left inf_le_left
  have sub : P ≤ RingHom.ker (along h) := by
    rw [← hG,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    change (G i).val.compTendsto id h = 0
    rw [← rep_eq (G i)]
    exact Germ.coe_eq.mpr (eventually_inf_principal.mpr (Eventually.of_forall fun x hx => hx i))
  have E : v.val.compTendsto id h = 0 := sub hv
  rw [e] at E
  exact eventually_inf_principal.mp (Germ.coe_eq.mp
    (show (u : Germ l ℂ) = ((fun _ : Cn n => (0 : ℂ)) : Germ l ℂ) from E))

/- A filter of counterexamples selects a prime without needing a choice
of local branch representatives. Injectivity on the base ensures that the
discriminant is nonzero along this filter. -/
set_option maxHeartbeats 800000 in
private lemma ultraMax (l : Ultrafilter (Cn n)) (hl : (l : Filter (Cn n)) ≤ 𝓝 0)
    {f : Cn n → ℂ} (hf : ∀ᶠ z in 𝓝 (0 : Cn n), DifferentiableAt ℂ f z)
    {m : ℕ} (u : Fin m → Cn n → ℂ) (hu : ∀ i, ∃ v : Rn n,
      v.val = (u i : Germ (𝓝 (0 : Cn n)) ℂ))
    (hz : ∀ i, ∀ᶠ z in (l : Filter (Cn n)), u i z = 0)
    (hm : ∀ᶠ z in 𝓝 (0 : Cn n), (∀ i, u i z = 0) → ‖f z‖ ≤ ‖f 0‖) :
    ∀ᶠ z in (l : Filter (Cn n)), f z = f 0 := by
  have h : Tendsto id (l : Filter (Cn n)) (𝓝 0) := tendsto_id.mono_left hl
  let P := RingHom.ker (along h)
  have : P.IsPrime := ultraPrime l h
  obtain ⟨d,b,⟨a⟩⟩ := finiteProjectionAlgebra P
  obtain ⟨k,G,hG⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (germNoetherian n P)
  let g := rep ∘ G
  have vanish : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ i, z ∈ locus g → u i z = 0 := by
    apply eventually_all.mpr
    intro i
    obtain ⟨v,e⟩ := hu i
    apply locusTransfer G (P := P) hG _ e
    change v.val.compTendsto id h = 0
    rw [e]
    exact Germ.coe_eq.mpr (hz i)
  have hits : ∀ᶠ z in (l : Filter (Cn n)), z ∈ locus g := by
    apply eventually_all.mpr
    intro i
    have hi : G i ∈ P := by rw [← hG]; exact Submodule.subset_span (mem_range_self _)
    change (G i).val.compTendsto id h = 0 at hi
    rw [← rep_eq (G i)] at hi
    exact Germ.coe_eq.mp hi
  have nz : ∀ᶠ z in (l : Filter (Cn n)), rep (projectionDelta a.Q) (base b z) ≠ 0 := by
    apply Ultrafilter.eventually_not.mpr
    intro he
    have hk : b.pull (projectionDelta a.Q) ∈ P := by
      change (b.pull (projectionDelta a.Q)).val.compTendsto id h = 0
      rw [b.pull_eq _ _ (rep_eq _).symm]
      exact Germ.coe_eq.mpr he
    exact a.nonzero (b.injective ((Ideal.Quotient.eq_zero_iff_mem.mpr hk).trans (map_zero _).symm))
  have hsym : Tendsto b.coords.symm (𝓝 0) (𝓝 0) := by
    have L : Continuous b.coords.symm := b.coords.symm.toContinuousLinearEquiv.continuous
    simpa only [map_zero] using L.tendsto 0
  obtain ⟨ρ,hρ,Hρ⟩ := Metric.mem_nhds_iff.mp (hsym.eventually (hf.and (hm.and vanish)))
  obtain ⟨c,t,ht,he⟩ := a.linearForm
  obtain ⟨ε,hε,Hε⟩ := (ordinarySheets a c t ht he G g hG (fun i => (rep_eq _).symm)).2
  let r : Trans n d → ℝ := fun _ => min ρ ε / 2
  have hr (i) : 0 < r i ∧ r i < min ρ ε := ⟨half_pos (lt_min hρ hε),half_lt_self (lt_min hρ hε)⟩
  obtain ⟨η,hη,Hη⟩ := Hε r (fun i => ⟨(hr i).1, (lt_min_iff.mp (hr i).2).2⟩)
  let s : Polyradius d := ⟨fun _ => min ρ η / 2, fun _ => half_pos (lt_min hρ hη)⟩
  have hs (j) : s.val j < min ρ η := half_lt_self (lt_min hρ hη)
  have A := Hη s (fun j => (lt_min_iff.mp (hs j)).2)
  have hb : ∀ x ∈ (base b ⁻¹' polydisc 0 s ∩ tube b r) ∩ locus g,
      DifferentiableAt ℂ f x ∧ ‖f x‖ ≤ ‖f 0‖ := by
    intro x hx
    have H := Hρ (small_coords (b := b) (s := s) hρ (fun j => (lt_min_iff.mp (hs j)).1)
      hx.1.1 (fun i => (hx.1.2 i).trans (lt_min_iff.mp (hr i).2).1))
    change DifferentiableAt ℂ f (b.coords.symm (b.coords x)) ∧ ((∀ i, u i (b.coords.symm (b.coords x)) = 0) → ‖f (b.coords.symm (b.coords x))‖ ≤ ‖f 0‖) ∧ (∀ i, b.coords.symm (b.coords x) ∈ locus g → u i (b.coords.symm (b.coords x)) = 0) at H
    rw [LinearEquiv.symm_apply_apply] at H
    exact ⟨H.1,H.2.1 (fun i => H.2.2 i hx.2)⟩
  have ho := ((GermSeries.discOpen s).preimage (base_diff b).continuous).inter
    (tube_open (b := b) r)
  have h0 : 0 ∈ base b ⁻¹' polydisc 0 s ∩ tube b r := by
    have ez : base b 0 = 0 := by ext; simp [base]
    exact ⟨show base b 0 ∈ polydisc 0 s from ez.symm ▸ GermSeries.discZero s,
      fun i => by simpa using (hr i).1⟩
  filter_upwards [hits,nz,(ho.eventually_mem h0).filter_mono hl] with z hz hn hy
  exact sheetsMax a A hf.self_of_nhds hb z ⟨hy,hz⟩ hn

end LocalMaximum

theorem analyticSubsetMaximum_conditional : Expected.analyticSubsetMaximum := by
  intro n U Z a f ha haz hf hm
  obtain ⟨V,ho,hav,sub,m,g,hg,hZ⟩ := ha.2.2 a (ha.2.1 haz)
  let T := fun z : Cn n => z + a
  have ht : Differentiable ℂ T := differentiable_id.add_const a
  have et : T 0 = a := zero_add a
  have ht0 : Tendsto T (𝓝 0) (𝓝 a) := et ▸ ht.continuous.tendsto 0
  have hv := ht0.eventually (ho.eventually_mem hav)
  have hd : ∀ᶠ z in 𝓝 (0 : Cn n), DifferentiableAt ℂ (f ∘ T) z :=
    hv.mono fun z h => ((powerDifferentiable hf).differentiableAt
      (ha.1.mem_nhds (sub h))).comp z (ht z)
  have hu (i) : ∃ v : Rn n, v.val = (g i ∘ T : Germ (𝓝 (0 : Cn n)) ℂ) := by
    have op := ho.preimage ht.continuous
    have hh := (holomorphicIff op).2 ((powerDifferentiable (hg i)).comp ht.differentiableOn
      (mapsTo_preimage T V))
    exact ⟨ambientGerm _ op hh 0 hv.self_of_nhds,rfl⟩
  have hb : ∀ᶠ z in 𝓝 (0 : Cn n), (∀ i, g i (T z) = 0) → ‖f (T z)‖ ≤ ‖f (T 0)‖ := by
    rw [et]
    have hm' : ∀ᶠ y in 𝓝 a, y ∈ Z → ‖f y‖ ≤ ‖f a‖ := eventually_nhdsWithin_iff.mp hm
    exact (hv.and (ht0.eventually hm')).mono fun z h e => h.2 ((hZ _ h.1).mpr e)
  have H : ∀ᶠ z in 𝓝 (0 : Cn n), T z ∈ Z → f (T z) = f (T 0) := by
    by_contra bad
    let S := {z | ¬ (T z ∈ Z → f (T z) = f (T 0))}
    have hfreq : ∃ᶠ z in 𝓝 (0 : Cn n), z ∈ S := not_eventually.mp bad
    have := frequently_mem_iff_neBot.mp hfreq
    let l := Ultrafilter.of (𝓝 0 ⊓ 𝓟 S)
    have hl : (l : Filter (Cn n)) ≤ 𝓝 0 ⊓ 𝓟 S := Ultrafilter.of_le _
    have hs : ∀ᶠ z in (l : Filter (Cn n)), z ∈ S := (le_principal_iff.mp (hl.trans inf_le_right))
    have hz (i) : ∀ᶠ z in (l : Filter (Cn n)), g i (T z) = 0 := by
      filter_upwards [hs,hv.filter_mono (hl.trans inf_le_left)] with z h hV
      exact (hZ _ hV).mp (Classical.byContradiction fun hn => h fun H => (hn H).elim) i
    have e := LocalMaximum.ultraMax l (hl.trans inf_le_left) hd (fun i => g i ∘ T) hu hz hb
    obtain ⟨z,hz',he⟩ := (hs.and e).exists
    exact hz' fun _ => he
  have hs : Tendsto (fun z => z - a) (𝓝 a) (𝓝 0) := by
    simpa using (show Continuous (fun z : Cn n => z - a) by fun_prop).tendsto a
  apply eventually_nhdsWithin_iff.mpr
  simpa [T] using hs.eventually H

theorem spaceMaximum_conditional : Expected.spaceMaximum.{u} := by
  rintro X A f x ⟨n,e,h,U,g,ho,hu,hg,he⟩ hm
  let p : e.domain := ⟨x,h⟩
  let V := U ∩ (e.ambient : Set (Cn n))
  have op : IsOpen V := ho.inter e.ambient.isOpen
  have hv : e.coord p ∈ V := ⟨hu,e.inside p⟩
  have H : IsAnalyticSubset V (V ∩ range e.coord) := by
    refine ⟨op,inter_subset_left,fun z hz => ⟨V,op,hz,Subset.rfl,e.count,e.eqn,?_,?_⟩⟩
    · exact fun i => (holomorphicIff op).2 ((powerDifferentiable (e.holo i)).mono inter_subset_right)
    · intro y hy
      rw [e.image]
      exact ⟨fun h => h.2.2,fun h => ⟨hy,hy.2,h⟩⟩
  have em : map (fun y : e.domain => y.val) (𝓝 p) = 𝓝 x :=
    e.domain.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq p
  have ec : map e.coord (𝓝 p) = 𝓝[V ∩ range e.coord] (e.coord p) := by
    rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (op.mem_nhds hv))]
    exact e.embedding.map_nhds_eq p
  have hm' : ∀ᶠ y in 𝓝 p, ‖f y.val‖ ≤ ‖f x‖ := by
    apply (eventually_map (m := fun y : e.domain => y.val) (P := fun y => ‖f y‖ ≤ ‖f x‖)).mp
    rw [em]
    exact hm
  have eq : f x = g (e.coord p) := he.self_of_nhds
  have maxg : IsLocalMaxOn (fun z => ‖g z‖) (V ∩ range e.coord) (e.coord p) := by
    unfold IsLocalMaxOn IsMaxFilter
    rw [← ec]
    apply eventually_map.mpr
    filter_upwards [hm',he] with y hy ey
    rwa [← ey,← eq]
  have L := analyticSubsetMaximum_conditional H ⟨hv,mem_range_self p⟩
    ((holomorphicIff op).2 ((powerDifferentiable hg).mono inter_subset_left)) maxg
  rw [← ec] at L
  rw [← em]
  exact eventually_map.mpr ((he.and (eventually_map.mp L)).mono fun _ hy =>
    hy.1.trans (hy.2.trans eq.symm))

theorem compactReducedConstant_conditional : Expected.compactReducedConstant.{u} := by
  intro X _ _ A _ f hf
  have cont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨n,e,h,U,g,ho,hu,hg,he⟩ := hf x
    let p : e.domain := ⟨x,h⟩
    have em : map (fun y : e.domain => y.val) (𝓝 p) = 𝓝 x :=
      e.domain.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq p
    have eq : f x = g (e.coord p) := he.self_of_nhds
    change Tendsto f (𝓝 x) (𝓝 (f x))
    rw [eq,← em,tendsto_map'_iff]
    exact (((powerDifferentiable hg).differentiableAt (ho.mem_nhds hu)).continuousAt.tendsto.comp
      (e.embedding.continuous.tendsto p)).congr' (he.mono fun _ h => h.symm)
  obtain ⟨x,_,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cont.norm.continuousOn
  have closed : IsClosed {y | f y = f x} := isClosed_eq cont continuous_const
  have op : IsOpen {y | f y = f x} := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    change f y = f x at hy
    have hmy : IsLocalMax (fun z => ‖f z‖) y :=
      Eventually.of_forall fun z => (hm (mem_univ z)).trans_eq (congrArg norm hy.symm)
    exact (spaceMaximum_conditional A f y (hf y) hmy).mono fun _ h => h.trans hy
  have all := IsClopen.eq_univ (show IsClopen {y | f y = f x} from ⟨closed,op⟩) ⟨x,rfl⟩
  exact ⟨f x, fun y => show y ∈ {y | f y = f x} from all.symm ▸ mem_univ y⟩

end FourVolumes.AN05

universe v8_closure_dfc1946e96110c16_u0
theorem _root_.«FourVolumes».«AN05».«analyticSubsetMaximum» : _root_.«FourVolumes».«AN05».«Expected».«analyticSubsetMaximum» :=
  @_root_.«FourVolumes».«AN05».«analyticSubsetMaximum_conditional»
theorem _root_.«FourVolumes».«AN05».«compactReducedConstant» : _root_.«FourVolumes».«AN05».«Expected».«compactReducedConstant».{v8_closure_dfc1946e96110c16_u0} :=
  @_root_.«FourVolumes».«AN05».«compactReducedConstant_conditional».{v8_closure_dfc1946e96110c16_u0}
theorem _root_.«FourVolumes».«AN05».«localAnalyticDimension» : _root_.«FourVolumes».«AN05».«Expected».«localAnalyticDimension» :=
  @_root_.«FourVolumes».«AN05».«localAnalyticDimension_conditional» (@_root_.«FourVolumes».«AN05».«dimensionDrop»)
theorem _root_.«FourVolumes».«AN05».«localAnalyticPaths» : _root_.«FourVolumes».«AN05».«Expected».«localAnalyticPaths».{v8_closure_dfc1946e96110c16_u0} :=
  @_root_.«FourVolumes».«AN05».«localAnalyticPaths_conditional».{v8_closure_dfc1946e96110c16_u0} (@_root_.«FourVolumes».«AN05».«complexSpaceLocallyPathConnected».{v8_closure_dfc1946e96110c16_u0})
theorem _root_.«FourVolumes».«AN05».«spaceMaximum» : _root_.«FourVolumes».«AN05».«Expected».«spaceMaximum».{v8_closure_dfc1946e96110c16_u0} :=
  @_root_.«FourVolumes».«AN05».«spaceMaximum_conditional».{v8_closure_dfc1946e96110c16_u0}
