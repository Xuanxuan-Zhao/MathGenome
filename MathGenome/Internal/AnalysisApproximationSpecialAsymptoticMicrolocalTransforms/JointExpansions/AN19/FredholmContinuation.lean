import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FredholmContinuation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.InitialResolvent
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C02_07
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Topology ContinuousLinearMap
namespace JointExpansions.AN19
namespace FredholmContinuation
open private expansion from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.FredholmPole

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

private lemma analyticFactor {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N]
    [CompleteSpace N] {a : ℂ} {A : ℂ → Y →L[ℂ] X} (ha : AnalyticAt ℂ A a)
    (C : X →L[ℂ] N) (n : ℕ) :
    AnalyticAt ℂ (fun z => (z-a)^n • C.comp (A z)) a := by
  obtain ⟨u,hu,ho,hau⟩ := mem_nhds_iff.mp ha.eventually_analyticAt
  have h : DifferentiableOn ℂ A u := fun z hz => (hu hz).differentiableAt.differentiableWithinAt
  have h' : DifferentiableOn ℂ (fun z => (z-a)^n) u :=
    (differentiableOn_id.sub (differentiableOn_const _)).pow _
  exact (h'.smul ((differentiableOn_const C).clm_comp h)).analyticOnNhd ho a hau

private lemma product {a : ℂ} (L : X →L[ℂ] Y) (A : ℂ → Y →L[ℂ] X)
    (ha : AnalyticAt ℂ A a) (H : ℂ → X →L[ℂ] X) (hh : AnalyticAt ℂ H a)
    (m : ℕ) (c : ℕ → X →L[ℂ] X) (hc : ∀ k < m, FiniteDimensional ℂ (c k).range)
    (s : Finset ℕ) (hs : s ⊆ Finset.range m) :
    ∃ (d : ℕ → Y →L[ℂ] Y) (J : ℂ → Y →L[ℂ] Y),
      AnalyticAt ℂ J a ∧ (∀ k < m, FiniteDimensional ℂ (d k).range) ∧
      ∀ z : ℂ, z ≠ a →
        L.comp ((H z + ∑ k ∈ s, ((z-a)^(k+1))⁻¹ • c k).comp (A z)) =
          J z + ∑ k ∈ Finset.range m, ((z-a)^(k+1))⁻¹ • d k := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun z => L.comp ((H z).comp (A z)), ?_, ?_, by simp⟩
    swap
    · intro k _
      change FiniteDimensional ℂ (LinearMap.range (0 : Y →ₗ[ℂ] Y))
      rw [LinearMap.range_zero]
      infer_instance
    obtain ⟨u,hu,ho,hau⟩ := mem_nhds_iff.mp (hh.eventually_analyticAt.and ha.eventually_analyticAt)
    have h₁ : DifferentiableOn ℂ H u := fun z hz =>
      (hu hz).1.differentiableAt.differentiableWithinAt
    have h₂ : DifferentiableOn ℂ A u := fun z hz =>
      (hu hz).2.differentiableAt.differentiableWithinAt
    exact ((differentiableOn_const L).clm_comp (h₁.clm_comp h₂)).analyticOnNhd ho a hau
  | @insert i s hi ih =>
    obtain ⟨d,J,hJ,hd,e⟩ := ih (Finset.Subset.trans (Finset.subset_insert i s) hs)
    have il := Finset.mem_range.mp (hs (Finset.mem_insert_self i s))
    have := hc i il
    let P := L.comp (c i).range.subtypeL
    let Q := fun z => ((z-a)^(m-(i+1))) • (c i).rangeRestrict.comp (A z)
    have : CompleteSpace (c i).range := FiniteDimensional.complete ℂ _
    have hQ : AnalyticAt ℂ Q a := analyticFactor ha (c i).rangeRestrict _
    obtain ⟨b,G,hG,hb,g⟩ := expansion (a := a) m (fun _ => P) Q analyticAt_const hQ
    refine ⟨d+b,J+G,hJ.add hG,?_,?_⟩
    · intro k hk
      have := hd k hk
      have := hb k hk
      apply Submodule.finiteDimensional_of_le (S₂ := (d k).range ⊔ (b k).range)
      exact LinearMap.range_add_le (d k).toLinearMap (b k).toLinearMap
    intro z hz
    have hpow : ((z-a)^m)⁻¹ * (z-a)^(m-(i+1)) = ((z-a)^(i+1))⁻¹ := by
      rw [mul_comm, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ (sub_ne_zero.mpr hz)),
        mul_comm, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hz)),
        ← pow_add, Nat.sub_add_cancel il]
    have hg := g z hz
    unfold Q at hg
    rw [comp_smul, smul_smul, hpow] at hg
    change ((z-a)^(i+1))⁻¹ • L.comp ((c i).comp (A z)) = _ at hg
    rw [Finset.sum_insert hi, add_comm (_ • c i), ← add_assoc, add_comp, comp_add,
      smul_comp, comp_smul, e z hz, hg, Pi.add_apply]
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
    abel

private lemma sandwich (G : ℂ → X →L[ℂ] X) (hg : finitePrincipalParts G)
    (L : X →L[ℂ] Y) (A : ℂ → Y →L[ℂ] X) (ha : AnalyticOnNhd ℂ A Set.univ) :
    finitePrincipalParts (fun z => L.comp ((G z).comp (A z))) := by
  suffices h : ∀ a : ℂ, ∃ (m : ℕ) (d : ℕ → Y →L[ℂ] Y) (J : ℂ → Y →L[ℂ] Y),
      AnalyticAt ℂ J a ∧ (∀ k < m, FiniteDimensional ℂ (d k).range) ∧
      ∀ᶠ z in 𝓝[≠] a, L.comp ((G z).comp (A z)) = J z +
        ∑ k ∈ Finset.range m, ((z - a) ^ (k+1))⁻¹ • d k by
    refine ⟨fun a _ => ?_,h⟩
    obtain ⟨m,d,J,hJ,_,e⟩ := h a
    let P : ℕ → ℂ → Y →L[ℂ] Y := fun k z => ((z-a)^(k+1))⁻¹ • d k
    have hp (k : ℕ) : MeromorphicAt (P k) a := by
      have hu : AnalyticAt ℂ (fun z => (z-a)^(k+1)) a :=
        (analyticAt_id.sub analyticAt_const).pow _
      exact hu.meromorphicAt.inv.smul (MeromorphicAt.const _ _)
    have hs : MeromorphicAt (∑ k ∈ Finset.range m, P k) a :=
      MeromorphicAt.sum fun k _ => hp k
    apply (hJ.meromorphicAt.add hs).congr
    filter_upwards [e] with z hz
    rw [Pi.add_apply, Finset.sum_apply]
    exact hz.symm
  intro a
  obtain ⟨m,c,H,hh,hc,e⟩ := hg.2 a
  obtain ⟨d,J,hJ,hd,g⟩ := product L A (ha a trivial) H hh m c hc _ (Finset.Subset.refl _)
  refine ⟨m,d,J,hJ,hd,?_⟩
  filter_upwards [e, self_mem_nhdsWithin] with z hz hne
  rw [hz,g z hne]

private lemma fredholm (K : ℂ → X →L[ℂ] X) (M : X →L[ℂ] X)
    (ha : AnalyticOnNhd ℂ K Set.univ) (hc : ∀ z, IsCompactOperator (K z))
    (hu : ∃ z, IsUnit (1 + K z * M)) :
    finitePrincipalParts (fun z => Ring.inverse (1 + K z * M)) := by
  have hd : DifferentiableOn ℂ (fun z => -(K z * M)) Set.univ :=
    (ha.differentiableOn.clm_comp (differentiableOn_const M)).neg
  have h := FourVolumeAnalysis.AN09.C02_07.alternative Set.univ isOpen_univ
    isPreconnected_univ _ hd (fun z _ => ((hc z).comp_clm M).neg)
  simp only [sub_neg_eq_add] at h
  obtain ⟨b,hb⟩ := hu
  rcases h with h | ⟨_,han,hm,hp⟩
  · exact (h b trivial hb).elim
  refine ⟨hm,fun a => ?_⟩
  by_cases h : IsUnit (1 + K a * M)
  · exact ⟨0,0,_,han a ⟨trivial,h⟩,by simp,by simp⟩
  exact (hp a trivial h).2.2

private lemma restriction (B : Set (E 3)) :
    ∃ R : spaceL2 →L[ℂ] restrictedL2 B, ∀ f, ⇑(R f) =ᵐ[volume.restrict B] ⇑f := by
  let r : spaceL2 → restrictedL2 B := fun f => ((Lp.memLp f).restrict B).toLp _
  have hr (f : spaceL2) : ⇑(r f) =ᵐ[volume.restrict B] ⇑f :=
    ((Lp.memLp f).restrict B).coeFn_toLp
  let T : spaceL2 →ₗ[ℂ] restrictedL2 B := {
    toFun := r
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [hr (f+g), ae_restrict_of_ae (Lp.coeFn_add f g),
        Lp.coeFn_add (r f) (r g), hr f, hr g] with x h1 h2 h3 h4 h5
      simp only [h1,h2,h3,Pi.add_apply,h4,h5]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [hr (c • f), ae_restrict_of_ae (Lp.coeFn_smul c f),
        Lp.coeFn_smul c (r f), hr f] with x h1 h2 h3 h4
      simp only [RingHom.id_apply,h1,h2,h3,Pi.smul_apply,h4] }
  refine ⟨T.mkContinuous 1 ?_, hr⟩
  intro f
  change ‖r f‖ ≤ _
  rw [one_mul,Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (hr f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

private lemma extension {B : Set (E 3)} (hb : MeasurableSet B) :
    ∃ L : restrictedL2 B →L[ℂ] spaceL2, ∀ f, ⇑(L f) =ᵐ[volume] B.indicator (⇑f) := by
  have hm (f : restrictedL2 B) : MemLp (B.indicator (⇑f)) 2 volume :=
    (memLp_indicator_iff_restrict hb.nullMeasurableSet).mpr (Lp.memLp f)
  let r : restrictedL2 B → spaceL2 := fun f => (hm f).toLp _
  have hr (f : restrictedL2 B) : ⇑(r f) =ᵐ[volume] B.indicator (⇑f) := (hm f).coeFn_toLp
  let T : restrictedL2 B →ₗ[ℂ] spaceL2 := {
    toFun := r
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [hr (f+g), (ae_restrict_iff' hb).mp (Lp.coeFn_add f g),
        Lp.coeFn_add (r f) (r g), hr f, hr g] with x h1 h2 h3 h4 h5
      rw [h1,h3,Pi.add_apply,h4,h5]
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,Set.indicator_of_mem hx,h2 hx,Pi.add_apply]
      · simp [hx]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [hr (c • f), (ae_restrict_iff' hb).mp (Lp.coeFn_smul c f),
        Lp.coeFn_smul c (r f), hr f] with x h1 h2 h3 h4
      by_cases hx : x ∈ B <;> simp [h1,h3,h4,hx,h2] }
  refine ⟨T.mkContinuous 1 ?_, hr⟩
  intro f
  change ‖r f‖ ≤ _
  rw [one_mul,Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (hr f),
    eLpNorm_indicator_eq_eLpNorm_restrict hb.nullMeasurableSet]

end FredholmContinuation
open FredholmContinuation
open private mult from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.InitialResolvent

theorem fredholmContinuation : Expected.fredholmContinuation := by
  intro B hb hbd V hv hC hs χ hχ hχs
  obtain ⟨g,T,_,_,_,hk,hc,ha⟩ := outgoingFreeGreen.2.1 B hb hbd
  let K := fun z => T (g z)
  obtain ⟨M,hm,hi⟩ := initialResolvent B hb hbd V hv hC hs
  obtain ⟨D,hd⟩ := restriction B
  obtain ⟨E,he⟩ := extension hb
  obtain ⟨C,hcχ⟩ := mult volume χ hχ
  let R := D.comp C
  let L := C.comp E
  have hr (f : spaceL2) : ∀ᵐ x ∂volume.restrict B, R f x = χ x * f x :=
    (hd (C f)).trans (ae_restrict_of_ae (hcχ f))
  have hl (f : restrictedL2 B) : ∀ᵐ x ∂volume, L f x = χ x * f x := by
    filter_upwards [hcχ (E f),he f,hχs] with x h1 h2 h3
    change C (E f) x = _
    rw [h1,h2]
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
    · rw [h3 hx,zero_mul,zero_mul]
  have hu : ∃ z, IsUnit (1 + K z * M) := by
    obtain ⟨τ,hτ⟩ := hi.exists
    obtain ⟨z,_,S,_,hS⟩ := hτ.exists
    obtain ⟨u,hu,_⟩ := (hS (K z) (hk z)).2
    exact ⟨z,u,hu⟩
  have hg := fredholm K M ha hc hu
  have hA : AnalyticOnNhd ℂ (fun z => (K z).comp R) Set.univ :=
    (ha.differentiableOn.clm_comp (differentiableOn_const R)).analyticOnNhd isOpen_univ
  refine ⟨K,M,R,L,hk,ha,hm,hr,hl,hg,sandwich _ hg L _ hA,?_⟩
  filter_upwards [hi] with τ hτ
  filter_upwards [hτ] with z hz
  obtain ⟨S,hS,hsol⟩ := hz.2
  obtain ⟨u,hu,heq⟩ := (hsol (K z) (hk z)).2
  refine ⟨⟨u,hu⟩,S,hS,?_⟩
  intro f p hp
  have hp' : ⇑p =ᵐ[volume] B.indicator (⇑(R f)) := by
    filter_upwards [hp,(ae_restrict_iff' hb).mp (hr f),hχs] with x h1 h2 h3
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx,h1,h2 hx]
    · rw [Set.indicator_of_notMem hx,h1,h3 hx,zero_mul]
  change ∀ᵐ x ∂volume, L (Ring.inverse (1 + K z * M) (K z (R f))) x = _
  rw [← hu,Ring.inverse_unit]
  filter_upwards [hl ((↑(u⁻¹) : restrictedL2 B →L[ℂ] restrictedL2 B) (K z (R f))),
    (ae_restrict_iff' hb).mp (heq (R f) p hp'),hχs] with x h1 h2 h3
  rw [h1]
  by_cases hx : x ∈ B
  · rw [h2 hx]
  · rw [h3 hx,zero_mul,zero_mul]

end JointExpansions.AN19
