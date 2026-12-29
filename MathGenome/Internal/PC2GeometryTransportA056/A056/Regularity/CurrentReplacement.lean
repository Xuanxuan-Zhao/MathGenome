import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.CurrentReplacement
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C05_CONE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C05_CURRENTS
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

noncomputable section
open MeasureTheory Metric Set TopologicalSpace Filter
open scoped ENNReal
namespace A056.CurrentReplacement
variable {N : ℕ} {m : ℤ} {T : AmbientCurrent N m}

private lemma save {R S : AmbientCurrent N m} {x : E N} {r L : ℝ}
    (hm : 1 ≤ m) (hr : 0 < r) (α : AmbientTest N m) (ha : ∀ y, ‖α y‖ ≤ 1)
    (hd : ∀ y, ‖formD ⊤ m α y‖ ≤ L) (hsmall : r * L ≤ 1/8)
    (hf : currentMass R < ∞) (hs : currentMass S ≤ currentMass R / 2)
    (hb : currentBoundary S = currentBoundary R)
    (hR : ∀ β : AmbientTest N m, tsupport β ⊆ (closedBall x r)ᶜ → R β = 0)
    (hS : currentSupport S ⊆ closedBall x r) :
    R α ≤ 3 / 4 * (currentMass R).toReal := by
  have sf : currentMass S < ∞ := hs.trans_lt (ENNReal.div_lt_top hf.ne (by norm_num))
  have sb := ENNReal.toReal_mono (ENNReal.div_lt_top hf.ne (by norm_num : (2:ℝ≥0∞) ≠ 0)).ne hs
  norm_num [ENNReal.toReal_div] at sb
  have supp : currentSupport (R - S) ⊆ closedBall x r := by
    intro y hy
    by_contra hn
    apply hy.2 ⟨_,isClosed_closedBall.isOpen_compl⟩ hn
    intro β hβ
    have z : S β = S 0 := SmoothPush.congr_on sf fun z hz =>
      image_eq_zero_of_notMem_tsupport (fun ht => hβ ht (hS hz))
    rw [sub_apply,hR β hβ,z,map_zero,sub_zero]
  have bd : currentBoundary (R - S) = 0 := by
    change currentBoundary R - currentBoundary S = 0
    rw [hb,sub_self]
  have mass : currentMass (R - S) ≤ ENNReal.ofReal (2 * (currentMass R).toReal) := by
    refine iSup_le fun β => iSup_le fun _ => iSup_le fun h => ENNReal.ofReal_le_ofReal ?_
    simp_rw [comass_eq_norm] at h
    refine (le_abs_self _).trans ((norm_sub_le (R β) (S β)).trans ?_)
    linarith [SmoothPush.estimate hf β (C := 1) (fun y _ => h y),
      SmoothPush.estimate sf β (C := 1) (fun y _ => h y), ENNReal.toReal_nonneg (a := currentMass R)]
  have fin := mass.trans_lt ENNReal.ofReal_lt_top
  have hc : CompactNormal (R - S) := by
    refine ⟨(isCompact_closedBall x r).of_isClosed_subset (SmoothPush.closedSupport _) supp,fin,?_⟩
    rw [bd]
    exact SmoothPush.massFinite 0 (by simp)
  obtain ⟨P,hp,_,he,hmass,_⟩ := Cone.filling (by omega) hr.le hc supp bd (by omega)
  have bound := SmoothPush.estimate hp.2.1 (formD ⊤ m α) (C := L) (fun y _ => hd y)
  rw [he,sub_apply,Real.norm_eq_abs] at bound
  have tmp := ENNReal.toReal_mono ENNReal.ofReal_ne_top mass
  rw [ENNReal.toReal_ofReal (by positivity)] at tmp
  have ml : (currentMass P).toReal ≤ r * (2 * (currentMass R).toReal) :=
    hmass.trans ((div_le_self (by positivity) (by exact_mod_cast (show (1:ℤ) ≤ m + 1 by omega))).trans
      (mul_le_mul_of_nonneg_left tmp hr.le))
  have ll := (norm_nonneg _).trans (hd 0)
  have sa := SmoothPush.estimate sf α (C := 1) (fun y _ => ha y)
  rw [Real.norm_eq_abs] at sa
  linarith [le_abs_self (S α), le_abs_self (R α - S α), mul_le_mul_of_nonneg_left ml ll,
    mul_le_mul_of_nonneg_right hsmall (ENNReal.toReal_nonneg (a := currentMass R))]

private lemma cover (μ ν : Measure (E N)) [IsFiniteMeasure μ] (A : Set (E N))
    (h : ∀ x ∈ A, ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧
      μ (closedBall x r) ≤ 4 * ν (closedBall x r)) : μ A ≤ 4 * ν univ := by
  let f (x : E N) := {r | μ (closedBall x r) ≤ 4 * ν (closedBall x r)}
  have hf : ∀ x ∈ A, ∀ δ > 0, (f x ∩ Ioo 0 δ).Nonempty := by
    intro x hx δ hd
    obtain ⟨r,hr,hr',he⟩ := h x hx δ hd
    exact ⟨r,he,hr,hr'⟩
  obtain ⟨t,r,ht,_,hg,hc,hd⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae μ f A hf (fun _ => 1) (by intros; exact one_pos)
  let := ht.to_subtype
  let B (i : t) := closedBall i.val (r i.val)
  have hd' : Pairwise (Function.onFun Disjoint B) :=
    fun i j hij => hd i.property j.property (fun e => hij (Subtype.ext e))
  have hb : ∀ i, MeasurableSet (B i) := fun _ => measurableSet_closedBall
  calc
    μ A ≤ μ (⋃ i, B i) := by apply measure_mono_ae; rw [ae_le_set,iUnion_subtype]; exact hc
    _ = ∑' i, μ (B i) := measure_iUnion hd' hb
    _ ≤ ∑' i, 4 * ν (B i) := ENNReal.tsum_le_tsum fun i => (hg i i.property).1
    _ = 4 * ν (⋃ i, B i) := by rw [ENNReal.tsum_mul_left,measure_iUnion hd' hb]
    _ ≤ _ := mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) bot_le

private lemma deficit (hT : HasLocallyFiniteMass T) (ht : currentMass T < ∞)
    (α : AmbientTest N m) (ha : ∀ y, ‖α y‖ ≤ 1) (hne : T α ≠ 0) :
    ∃ ν : Measure (E N), ν univ = ENNReal.ofReal ((currentMass T).toReal - T α) ∧
      ∀ B : Set (E N), ∀ hb : MeasurableSet B,
      ν B = ENNReal.ofReal ((((currentMeasure T hT).map Subtype.val) B).toReal -
        restrictCurrent T hT B hb α) := by
  obtain ⟨⟨ρ,hρ,_⟩,he,hm⟩ := CurrentMeasure.representation T hT
  have hu : currentMass T = ρ.variation univ := by
    rw [currentMass,hm,he ρ hρ]
    rfl
  have : IsFiniteMeasure ρ.variation := ⟨hu ▸ ht⟩
  obtain ⟨_,τ,hτ,hn,hp,htest⟩ := id hρ
  let g : ↥(⊤ : Opens (E N)) → ℝ := fun x => τ x (α x)
  have hi : Integrable g ρ.variation := by
    by_contra hh
    exact hne ((htest α).trans (integral_undef hh))
  have hpos : ∀ᵐ x ∂ρ.variation, 0 ≤ 1 - g x := by
    filter_upwards [hn] with x hx
    rw [massNorm_eq_norm] at hx
    apply sub_nonneg.mpr
    refine (le_abs_self _).trans (((τ x).le_opNorm (α x)).trans ?_)
    rw [hx,one_mul]
    exact ha _
  let ν := (ρ.variation.withDensity (fun x => ENNReal.ofReal (1 - g x))).map Subtype.val
  have eq (B : Set (E N)) (hb : MeasurableSet B) :
      ν B = ENNReal.ofReal ((((currentMeasure T hT).map Subtype.val) B).toReal -
        restrictCurrent T hT B hb α) := by
    have hh := hb.preimage (measurable_subtype_coe (p := fun x : E N => x ∈ (⊤ : Opens (E N))))
    rw [CurrentMeasure.restriction_apply hT hρ hτ hn hp hb,he ρ hρ,
        Measure.map_apply measurable_subtype_coe hb]
    rw [Measure.map_apply measurable_subtype_coe hb,withDensity_apply _ hh,
      ← ofReal_integral_eq_lintegral_ofReal (f := fun x => 1 - g x) (μ := ρ.variation.restrict (Subtype.val ⁻¹' B)) ((integrable_const (1 : ℝ)).sub hi.integrableOn)
        (ae_restrict_of_ae hpos), integral_sub (integrable_const _) hi.integrableOn,
      setIntegral_const,smul_eq_mul,mul_one]
    rfl
  refine ⟨ν,?_,eq⟩
  rw [eq univ MeasurableSet.univ,CurrentMeasure.restriction_of_support_subset hT
    MeasurableSet.univ (subset_univ _), Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    preimage_univ,he ρ hρ,hu]

theorem null : CurrentReplacementSpec.null := by
  intro N m T hm hc _ hT μ A _ h
  have ht := hc.2.1
  have hu : μ univ = currentMass T := by
    unfold μ currentMass
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      (CurrentMeasure.representation T hT).2.2]
    rfl
  have : IsFiniteMeasure μ := ⟨hu.symm ▸ ht⟩
  have hA := measure_ne_top μ A
  have hle : (μ A).toReal ≤ (currentMass T).toReal :=
    ENNReal.toReal_mono ht.ne ((measure_mono (subset_univ A)).trans_eq hu)
  have nonneg := ENNReal.toReal_nonneg (a := μ A)
  suffices main : currentMass T ≤ ENNReal.ofReal ((currentMass T).toReal - (μ A).toReal / 4) by
    have := (ENNReal.le_ofReal_iff_toReal_le ht.ne (by linarith)).mp main
    exact (ENNReal.toReal_eq_zero_iff _).mp (by linarith) |>.resolve_right hA
  refine iSup_le fun α => iSup_le fun _ => iSup_le fun ha => ENNReal.ofReal_le_ofReal ?_
  simp_rw [comass_eq_norm] at ha
  by_cases hz : T α = 0
  · linarith
  obtain ⟨ν,hν,he⟩ := deficit hT ht α ha hz
  obtain ⟨L,hd⟩ := (formD ⊤ m α).hasCompactSupport.exists_bound_of_continuous
    (formD ⊤ m α).continuous
  have hl := (norm_nonneg _).trans (hd 0)
  have bound : μ A ≤ 4 * ν univ := by
    apply cover
    intro x hx δ hδ
    obtain ⟨r,hr,hr',hs,S,_,hsupp,hb,hmass⟩ :=
      h x hx (min δ ((1/8)/(L+1))) (lt_min hδ (by positivity))
    refine ⟨r,hr,(lt_min_iff.mp hr').1,?_⟩
    have small := (lt_div_iff₀ (by positivity : 0 < L + 1)).mp (lt_min_iff.mp hr').2
    let R := restrictCurrent T hT (ball x r) measurableSet_ball
    obtain ⟨hR,hμ⟩ := (CurrentMeasure.restriction T hT _ (measurableSet_ball (x := x) (ε := r))).2
    have eq : currentMass R = μ (ball x r) := by
      unfold currentMass R μ
      rw [(CurrentMeasure.representation _ hR).2.2,hμ,
        Measure.map_apply measurable_subtype_coe measurableSet_ball]
      exact Measure.restrict_apply_univ _
    have supp : ∀ β : AmbientTest N m, tsupport β ⊆ (closedBall x r)ᶜ → R β = 0 := by
      intro β hβ
      refine (CurrentMeasure.restriction_congr hT measurableSet_ball (α := β) (β := 0) ?_).trans
        (map_zero _)
      intro y hy
      exact image_eq_zero_of_notMem_tsupport fun ht => hβ ht (ball_subset_closedBall hy)
    have localBound := save hm hr α ha hd (by linarith) (R := R)
      (by rw [eq]; exact measure_lt_top _ _) (by rw [eq]; exact hmass) hb supp hsupp
    rw [eq] at localBound
    refine (measure_mono_ae (μ := μ) (t := ball x r)
      (ae_le_set.mpr (by rw [closedBall_sdiff_ball]; exact hs))).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (measure_mono ball_subset_closedBall) bot_le)
    rw [he _ measurableSet_ball]
    change μ (ball x r) ≤ 4 * ENNReal.ofReal ((μ (ball x r)).toReal - R α)
    have hp := ENNReal.toReal_nonneg (a := μ (ball x r))
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith)]
    norm_num
    linarith
  rw [hν] at bound
  have b := ENNReal.toReal_mono (by finiteness) bound
  have a := SmoothPush.estimate ht α (C := 1) fun y _ => ha y
  rw [Real.norm_eq_abs] at a
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith [le_abs_self (T α)])] at b
  norm_num at b
  linarith

end A056.CurrentReplacement
