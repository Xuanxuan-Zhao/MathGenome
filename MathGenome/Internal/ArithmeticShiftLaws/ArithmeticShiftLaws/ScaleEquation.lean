import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleEquation
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RotatedScale
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueLimits
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Residues
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PartialDilations
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal BigOperators Classical

namespace ArithmeticShiftLaws.ScaleEquation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CoreSpec ResidueSpecs PartialDilationsSpec RetainedModuleSpec RotatedScaleSpec
open ScaleEquationSpec
open private probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

theorem primeRotationExtraction : primeRotationExtractionStatement := by
  intro A _ _ W D G t
  let rows (i : ℕ) (p : Nat.Primes) := rotationPhase D G t i p
  obtain ⟨χ, φ, hφ, hχ⟩ := CompactSpace.tendsto_subseq rows
  exact ⟨φ, χ, hφ, fun p => (continuous_apply p).continuousAt.tendsto.comp hχ⟩

theorem rotationBound : rotationBoundStatement := by
  intro A _ _ W D G m b
  let coords : A →ₗ[ℂ] (Fin m → ℂ) := b.equivFun.toLinearMap
  let K := ∑ j : Retained D G, ‖coords (D.idempotent j.val : A)‖
  have bound (v : Torus D G) :
      ‖coords (embed D G (scalarUnits D G v) : A)‖ ≤ K := by
    rw [show (embed D G (scalarUnits D G v) : A) =
        ∑ j : Retained D G, (v j : ℂ) • (D.idempotent j.val : A) by
      exact_mod_cast RotatedScale.scalarUnitsEmbed D G v, map_sum]
    calc
      ‖∑ j : Retained D G, coords ((v j : ℂ) • (D.idempotent j.val : A))‖
          ≤ ∑ j : Retained D G, ‖coords ((v j : ℂ) • (D.idempotent j.val : A))‖ :=
        norm_sum_le _ _
      _ = K := by
        simp [K, map_smul, norm_smul]
  refine ⟨K, fun t i n => ⟨bound (rotationPhase D G t i n), ?_⟩⟩
  change ‖coords (embed D G ↑((scalarUnits D G (rotationPhase D G t i n))⁻¹) : A)‖ ≤ K
  rw [← map_inv]
  exact bound ((rotationPhase D G t i n)⁻¹)

private theorem empiricalMarginal {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}
    {V : ℕ → A} {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (t : ℕ → Retained D G → ℝ) (μ : ProbabilityMeasure (Space × Coordinates m r))
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop)
    (hμ : Tendsto (empirical b N L t) atTop (𝓝 μ)) :
    (μ : Measure (Space × Coordinates m r)).fst = (residuePositionLawValue : Measure Space) := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ continuous_fst
  simp only [empirical, probability_map_comp _ (measurable_of_countable _) measurable_fst,
    Function.comp_def] at h
  have hm := tendsto_nhds_unique h (ResidueLimits.residuePosition N hN)
  have he := congrArg ProbabilityMeasure.toMeasure hm
  rwa [ProbabilityMeasure.toMeasure_map] at he

/-- The continuous mapping theorem in the form needed for maps that are
continuous off a null set of valuation and cutoff exceptions. -/
private theorem mapWeak {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μi : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (hμ : Tendsto μi atTop (𝓝 μ)) (F : X → Y) (hF : Measurable F)
    (ha : ∀ᵐ x ∂(μ : Measure X), ContinuousAt F x) :
    Tendsto (fun i => (μi i).map F) atTop (𝓝 (μ.map F)) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  have he : interior (F ⁻¹' U) =ᵐ[(μ : Measure X)] F ⁻¹' U := by
    filter_upwards [ha] with x hx
    exact propext ⟨fun h => interior_subset h, fun h =>
      mem_interior_iff_mem_nhds.mpr (hx (hU.mem_nhds h))⟩
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hF hU.measurableSet]
  rw [← he.measure_eq]
  exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ isOpen_interior).trans
    (liminf_le_liminf (Eventually.of_forall fun i => measure_mono interior_subset))

private theorem conditionalTransport {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [StandardBorelSpace Y] [Nonempty Y] (ν : Measure X) [IsFiniteMeasure ν]
    (ρ : Kernel X Y) [IsMarkovKernel ρ] {S R : Set X} {T U : X → X}
    (hS : MeasurableSet S) (hR : MeasurableSet R)
    (hT : MeasurePreserving T (ν.restrict S) (ν.restrict R))
    (hU : Measurable U) (hUT : LeftInvOn U T S)
    (g : X × Y → Y) (hg : Measurable g)
    (hjoint : Measure.map (fun x : X × Y => (T x.1, g x))
        ((ν ⊗ₘ ρ).restrict (Prod.fst ⁻¹' S)) =
      (ν ⊗ₘ ρ).restrict (Prod.fst ⁻¹' R)) :
    ∀ᵐ x ∂ν.restrict S, ρ (T x) = Measure.map (fun y => g (x, y)) (ρ x) := by
  let η := (Kernel.id ⊗ₖ ρ.prodMkLeft X).map g
  have hη (x : X) : η x = Measure.map (fun y => g (x, y)) (ρ x) := by
    rw [Kernel.map_apply _ hg, Kernel.compProd_apply_eq_compProd_sectR, Kernel.sectR_prodMkLeft, Kernel.id_apply]
    ext s hs
    rw [Measure.map_apply hg hs, Measure.dirac_compProd_apply (hg hs),
      Measure.map_apply (show Measurable (fun y => g (x, y)) from
        hg.comp measurable_prodMk_left) hs]
    rfl
  have hrestrict (B : Set X) (hB : MeasurableSet B) :
      (ν ⊗ₘ ρ).restrict (Prod.fst ⁻¹' B) = ν.restrict B ⊗ₘ ρ := by
    ext s hs
    rw [Measure.restrict_apply hs, Measure.compProd_apply (hs.inter (measurable_fst hB)),
      Measure.compProd_apply hs, ← lintegral_indicator hB]
    apply lintegral_congr
    intro x
    have hh : Prod.mk x ⁻¹' Prod.fst ⁻¹' B = if x ∈ B then (univ : Set Y) else ∅ := by
      ext y
      by_cases hx : x ∈ B <;> simp [hx]
    by_cases hx : x ∈ B <;> simp [hx, Set.preimage_inter, hh]
  rw [hrestrict S hS, hrestrict R hR] at hjoint
  let ρT := ρ.comap T hT.measurable
  have hex : (ν.restrict S) ⊗ₘ η = (ν.restrict S) ⊗ₘ ρT := by
    have hback := congrArg (Measure.map (fun x : X × Y => (U x.1, x.2))) hjoint
    have hu : Measurable (fun x : X × Y => (U x.1, x.2)) :=
      (hU.comp measurable_fst).prodMk measurable_snd
    have ht : Measurable (fun x : X × Y => (T x.1, g x)) :=
      (hT.measurable.comp measurable_fst).prodMk hg
    rw [Measure.map_map hu ht] at hback
    have ha : ∀ᵐ x ∂((ν.restrict S) ⊗ₘ ρ), x.1 ∈ S := by
      apply (ae_map_iff measurable_fst.aemeasurable hS).mp
      change ∀ᵐ x ∂(((ν.restrict S) ⊗ₘ ρ).fst), x ∈ S
      rw [Measure.fst_compProd]
      exact ae_restrict_mem hS
    rw [Measure.map_congr (show (fun x : X × Y => (U x.1, x.2)) ∘
        (fun x : X × Y => (T x.1, g x)) =ᵐ[((ν.restrict S) ⊗ₘ ρ)]
        (fun x => (x.1, g x)) by
      filter_upwards [ha] with x hx
      exact Prod.ext (hUT hx) rfl)] at hback
    ext s hs
    rw [Measure.compProd_apply hs, Measure.compProd_apply hs]
    have hleft := congrArg (fun μ : Measure (X × Y) => μ s) hback
    rw [Measure.map_apply (measurable_fst.prodMk hg) hs,
      Measure.map_apply hu hs, Measure.compProd_apply,
      Measure.compProd_apply] at hleft
    · rw [← hT.map_eq, lintegral_map] at hleft
      · refine Eq.trans ?_ (hleft.trans ?_)
        · apply lintegral_congr
          intro x
          rw [hη, Measure.map_apply
            (show Measurable (fun y => g (x, y)) from hg.comp measurable_prodMk_left)
            (measurable_prodMk_left hs)]
          rfl
        · apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem hS] with x hx
          change ρ (T x) (Prod.mk (T x) ⁻¹' (fun z : X × Y => (U z.1, z.2)) ⁻¹' s) =
            ρ (T x) (Prod.mk x ⁻¹' s)
          congr 1
          ext y
          change (U (T x), y) ∈ s ↔ (x, y) ∈ s
          rw [hUT hx]
      · exact Kernel.measurable_kernel_prodMk_left (hu hs)
      · exact hT.measurable
    · exact hu hs
    · exact (measurable_fst.prodMk hg) hs
  let joint := (ν.restrict S) ⊗ₘ ρT
  have hJointFst : joint.fst = ν.restrict S := Measure.fst_compProd _ _
  have h₁ := eq_condKernel_of_measure_eq_compProd (ρ := joint) ρT (by rw [hJointFst])
  have h₂ := eq_condKernel_of_measure_eq_compProd (ρ := joint) η (by rw [hJointFst]; exact hex.symm)
  rw [hJointFst] at h₁ h₂
  filter_upwards [h₁, h₂] with x hx hy
  exact (hx.trans hy.symm).trans (hη x)


private theorem primePowerRatio {B : Type*} [CommGroup B] (f : ℕ → B)
    (hf : IsMultiplicative f) (c d q : ℕ) (hc : c ≠ 0) (hd : d ≠ 0) (hq : q ≠ 0) :
    f (c * q) * (f (d * q))⁻¹ =
      ∏ p ∈ (c * d).primeFactors,
        f (p ^ (c * q).factorization p) * (f (p ^ (d * q).factorization p))⁻¹ := by
  let P := (c * d).primeFactors ∪ (c * q).primeFactors ∪ (d * q).primeFactors
  have expand (n : ℕ) (hn : n ≠ 0) (hsub : n.primeFactors ⊆ P) :
      f n = ∏ p ∈ P, f (p ^ n.factorization p) := by
    rw [Nat.multiplicative_factorization f (fun a b hab => ?_) hf.1 hn]
    · apply Finset.prod_subset hsub
      intro p _ hp
      have hz : n.factorization p = 0 := by
        simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using hp
      simp [hz, hf.1]
    · rcases eq_or_ne a 0 with rfl | ha
      · simp_all [hf.1]
      rcases eq_or_ne b 0 with rfl | hb
      · simp_all [hf.1]
      exact hf.2 _ _ (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) hab
  rw [expand (c * q) (mul_ne_zero hc hq)
    (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left),
    expand (d * q) (mul_ne_zero hd hq) Finset.subset_union_right,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  symm
  apply Finset.prod_subset (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
  intro p _ hp
  rw [Nat.primeFactors_mul hc hd] at hp
  have hpc : c.factorization p = 0 := by
    have h : p ∉ c.primeFactors := fun h => hp (Finset.mem_union_left _ h)
    simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using h
  have hpd : d.factorization p = 0 := by
    have h : p ∉ d.primeFactors := fun h => hp (Finset.mem_union_right _ h)
    simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using h
  rw [Nat.factorization_mul hc hq, Nat.factorization_mul hd hq,
    Finsupp.add_apply, Finsupp.add_apply, hpc, hpd, zero_add, mul_inv_cancel]

private def sampleBase (N n : ℕ) : Space :=
  ((n : profiniteIntValue), (n : ℝ) / (N : ℝ))

private theorem sampleDivides (d n : ℕ) [NeZero d] :
    dividesValue d (sampleBase 1 n).1 ↔ d ∣ n := by
  change residueValue d (n : profiniteIntValue) = 0 ↔ _
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

private theorem sampleDilation (N c d n : ℕ) [NeZero d] (h : d ∣ n) :
    dilation c d (sampleBase N n) = sampleBase N (c * (n / d)) := by
  classical
  obtain ⟨q, rfl⟩ := h
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne d))]
  have hd : dividesValue d (sampleBase N (d * q)).1 :=
    (sampleDivides d (d * q)).mpr (dvd_mul_right _ _)
  apply Prod.ext
  · change (if h : dividesValue d (sampleBase N (d * q)).1 then
        ResidueQuotientSpec.rescale c d ⟨_, h⟩ else 0) = _
    rw [dite_eq_left hd]
    simpa [sampleBase, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne d))] using
      ResidueQuotient.rescaleNat c d (d * q) (dvd_mul_right d q)
  · change ((c : ℝ) / (d : ℝ)) * (((d * q : ℕ) : ℝ) / (N : ℝ)) = _ / (N : ℝ)
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
    push_cast
    field_simp

private theorem sampleBijection (N : ℕ+) (c d : ℕ) [NeZero c] [NeZero d] :
    BijOn (fun n : ℕ => c * (n / d))
      {n | n ∈ Set.Icc 1 (N : ℕ) ∧ sampleBase N n ∈ domain c d 1}
      {n | n ∈ Set.Icc 1 (N : ℕ) ∧ sampleBase N n ∈ PartialDilationsSpec.range c d 1} := by
  let S := {n | n ∈ Set.Icc 1 (N : ℕ) ∧ sampleBase N n ∈ domain c d 1}
  let R := {n | n ∈ Set.Icc 1 (N : ℕ) ∧ sampleBase N n ∈ PartialDilationsSpec.range c d 1}
  have hI {n : ℕ} (h0 : 0 < (sampleBase N n).2) (h1 : (sampleBase N n).2 < 1) :
      n ∈ Set.Icc 1 (N : ℕ) := by
    have hN : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.pos
    change 0 < (n : ℝ) / (N : ℕ) at h0
    change (n : ℝ) / (N : ℕ) < 1 at h1
    have hn : (0 : ℝ) < n := (div_pos_iff_of_pos_right hN).mp h0
    have hn' : (n : ℝ) < (N : ℕ) := by simpa using (div_lt_iff₀ hN).mp h1
    exact ⟨by exact_mod_cast hn, by exact_mod_cast hn'.le⟩
  have h := PartialDilations.finiteDilation c d 1 zero_lt_one
  have hinj : Function.Injective (sampleBase (N : ℕ)) := by
    intro a b he
    have hN : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.pos
    have ha : (a : ℝ) / (N : ℕ) = (b : ℝ) / (N : ℕ) := congrArg Prod.snd he
    exact_mod_cast (div_left_inj' hN.ne').mp ha
  have hf : MapsTo (fun n : ℕ => c * (n / d)) S R := by
    intro n hn
    have hz := (sampleDivides d n).mp hn.2.1
    have hr := h.1.mapsTo hn.2
    rw [sampleDilation N c d n hz] at hr
    exact ⟨hI hr.2.1 hr.2.2.1, hr⟩
  have hg : MapsTo (fun n : ℕ => d * (n / c)) R S := by
    intro n hn
    have hz := (sampleDivides c n).mp hn.2.1
    obtain ⟨x, hx, he⟩ := h.1.surjOn hn.2
    have hh := h.2.1.1 hx
    rw [he, sampleDilation N d c n hz] at hh
    have hs := hh.symm ▸ hx
    exact ⟨hI hs.2.1 hs.2.2.1, hs⟩
  refine InvOn.bijOn ?_ hf hg
  constructor
  · intro n hn
    have hfn := hf hn
    apply hinj
    rw [← sampleDilation N d c _ ((sampleDivides c _).mp hfn.2.1),
      ← sampleDilation N c d n ((sampleDivides d n).mp hn.2.1)]
    exact h.2.1.1 hn.2
  · intro n hn
    have hgn := hg hn
    apply hinj
    rw [← sampleDilation N c d _ ((sampleDivides d _).mp hgn.2.1),
      ← sampleDilation N d c n ((sampleDivides c n).mp hn.2.1)]
    exact h.2.1.2 hn.2

private theorem prefixMass (N : ℕ+) (S : Set ℕ) :
    (uniformPrefix N N.pos : Measure ℕ) S =
      ((((Finset.Icc 1 (N : ℕ)).filter (· ∈ S)).card : ℕ) : ℝ≥0∞) / (N : ℕ) := by
  let s := Finset.Icc 1 (N : ℕ)
  let t := s.filter (· ∈ S)
  change uniformOn (Set.Icc 1 (N : ℕ)) S = _
  have ht : Set.Icc 1 (N : ℕ) ∩ S = (t : Set ℕ) := by ext n; simp [s, t]
  rw [← uniformOn_inter_self (Set.finite_Icc _ _), ht,
    ← Finset.coe_Icc, uniformOn_apply_finset]
  have hsub : s ∩ t = t := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  change (((s ∩ t).card : ℕ) : ℝ≥0∞) / (s.card : ℝ≥0∞) = _
  simp only [hsub, s, Nat.card_Icc, Nat.add_sub_cancel]
  congr 2

private theorem prefixRestrictedMap {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (N : ℕ+) (x : ℕ → X) (y : ℕ → Y) (F : X → Y) (hF : Measurable F)
    {S : Set X} {R : Set Y} (hS : MeasurableSet S) (hR : MeasurableSet R)
    (f : ℕ → ℕ)
    (hf : BijOn f {n | n ∈ Set.Icc 1 (N : ℕ) ∧ x n ∈ S}
      {n | n ∈ Set.Icc 1 (N : ℕ) ∧ y n ∈ R})
    (hxy : ∀ n ∈ {n | n ∈ Set.Icc 1 (N : ℕ) ∧ x n ∈ S}, F (x n) = y (f n)) :
    Measure.map F (((uniformPrefix N N.pos).map x : Measure X).restrict S) =
      ((uniformPrefix N N.pos).map y : Measure Y).restrict R := by
  ext s hs
  simp only [Measure.map_apply hF hs, Measure.restrict_apply (hF hs), Measure.restrict_apply hs,
    ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_of_countable x) ((hF hs).inter hS),
    Measure.map_apply (measurable_of_countable y) (hs.inter hR), prefixMass]
  congr 2
  let P := (Finset.Icc 1 (N : ℕ)).filter (· ∈ x ⁻¹' (F ⁻¹' s ∩ S))
  let Q := (Finset.Icc 1 (N : ℕ)).filter (· ∈ y ⁻¹' (s ∩ R))
  convert_to P.card = Q.card using 2
  have hP {n} (hn : n ∈ P) : n ∈ {n | n ∈ Set.Icc 1 (N : ℕ) ∧ x n ∈ S} := by
    obtain ⟨hI, _, hS'⟩ := Finset.mem_filter.mp hn
    exact ⟨Finset.mem_Icc.mp hI, hS'⟩
  apply Finset.card_bij (fun n _ => f n)
  · intro n hn
    have hfn := hf.mapsTo (hP hn)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hfn.1,
      ⟨hxy n (hP hn) ▸ (Finset.mem_filter.mp hn).2.1, hfn.2⟩⟩
  · intro n hn m hm he
    exact hf.injOn (hP hn) (hP hm) he
  · intro n hn
    obtain ⟨hnI, hns, hnR⟩ := Finset.mem_filter.mp hn
    obtain ⟨k, hk, he⟩ := hf.surjOn (show n ∈
        {n | n ∈ Set.Icc 1 (N : ℕ) ∧ y n ∈ R} from ⟨Finset.mem_Icc.mp hnI, hnR⟩)
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hk.1, ?_, hk.2⟩, he⟩
    change F (x k) ∈ s
    rwa [hxy k hk, he]

private def mask {X Y : Type} (S : Set X) (F : X → Y) (y₀ : Y) (x : X) : Bool × Y := by
  classical
  exact if x ∈ S then (true, F x) else (false, y₀)

private theorem measurableMask {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {S : Set X} {F : X → Y} {y₀ : Y} (hS : MeasurableSet S) (hF : Measurable F) :
    Measurable (mask S F y₀) := by
  classical
  exact (measurable_const.prodMk hF).ite hS measurable_const

private theorem continuousMask {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {F : X → Y} {y₀ : Y} {x : X}
    (h : x ∉ frontier S) (hF : x ∈ S → ContinuousAt F x) :
    ContinuousAt (mask S F y₀) x := by
  classical
  by_cases hx : x ∈ S
  · have hi : x ∈ interior S := by
      exact (not_and.mp h) (subset_closure hx) |> not_not.mp
    refine ((continuousAt_const : ContinuousAt (fun _ : X => true) x).prodMk (hF hx)).congr ?_
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with a ha
    simp [mask, ha]
  · have hi : x ∈ interior Sᶜ := by
      rw [interior_compl]
      exact fun hc => h ⟨hc, fun hi => hx (interior_subset hi)⟩
    refine (continuousAt_const : ContinuousAt (fun _ : X => (false, y₀)) x).congr ?_
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with a ha
    exact (ite_eq_right ha).symm

private theorem maskMap {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {S : Set X} {F : X → Y} {y₀ : Y}
    (hS : MeasurableSet S) (hF : Measurable F) (s : Set (Bool × Y)) (hs : MeasurableSet s) :
    Measure.map (mask S F y₀) μ s =
      (Measure.map F (μ.restrict S)) (Prod.mk true ⁻¹' s) +
        if (false, y₀) ∈ s then μ Sᶜ else 0 := by
  classical
  rw [Measure.map_apply (measurableMask hS hF) hs,
    Measure.map_apply hF (measurable_prodMk_left hs), Measure.restrict_apply (hF (measurable_prodMk_left hs))]
  by_cases h : (false, y₀) ∈ s
  · rw [ite_eq_left h, ← measure_union (Disjoint.mono_left Set.inter_subset_right disjoint_compl_right)
      hS.compl]
    congr 1
    ext x
    by_cases hx : x ∈ S <;> simp [mask, hx, h]
  · rw [ite_eq_right h, add_zero]
    congr 1
    ext x
    by_cases hx : x ∈ S <;> simp [mask, hx, h]


private theorem mapProdDirac {X P : Type} [MeasurableSpace X] [MeasurableSpace P]
    [MeasurableSingletonClass P] (μ : ProbabilityMeasure X) (p : P) :
    μ.prod (diracProba p) = μ.map (fun x => (x, p)) := by
  apply Subtype.ext
  exact Measure.prod_dirac p

private theorem mapWithConstant {X P Y : Type} [MeasurableSpace X] [MeasurableSpace P]
    [MeasurableSpace Y] (μ : ProbabilityMeasure X) (p : P) {F : X × P → Y}
    (hF : Measurable F) :
    (μ.map (fun x => (x, p))).map F = μ.map (fun x => F (x, p)) :=
  probability_map_comp μ (measurable_id.prodMk measurable_const) hF

private theorem restrictedMapLimit {X P : Type} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace P] [PolishSpace P]
    [MeasurableSpace P] [BorelSpace P] (μi : ℕ → ProbabilityMeasure X)
    (μ : ProbabilityMeasure X) (hμ : Tendsto μi atTop (𝓝 μ))
    (pi : ℕ → P) (p : P) (hp : Tendsto pi atTop (𝓝 p))
    {S R : Set X} (hS : MeasurableSet S) (hR : MeasurableSet R)
    (F : X × P → X) (hF : Measurable F) (x₀ : X)
    (hSa : ∀ᵐ x ∂(μ : Measure X), x ∉ frontier S)
    (hRa : ∀ᵐ x ∂(μ : Measure X), x ∉ frontier R)
    (hFa : ∀ᵐ x ∂(μ : Measure X), x ∈ S → ContinuousAt F (x, p))
    (hrow : ∀ i, Measure.map (fun x => F (x, pi i)) ((μi i : Measure X).restrict S) =
      (μi i : Measure X).restrict R) :
    Measure.map (fun x => F (x, p)) ((μ : Measure X).restrict S) =
      (μ : Measure X).restrict R := by
  let Fp (q : P) := fun x : X => F (x, q)
  let U := mask (Prod.fst ⁻¹' S) F x₀
  let V := mask R id x₀
  have hu : Measurable U := measurableMask (measurable_fst hS) hF
  have hv : Measurable V := measurableMask hR measurable_id
  have ht : Tendsto (fun i => (μi i).prod (diracProba (pi i))) atTop
      (𝓝 (μ.prod (diracProba p))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (hμ.prodMk_nhds (continuous_diracProba.continuousAt.tendsto.comp hp))
  have hua : ∀ᵐ w ∂(μ.prod (diracProba p) : Measure (X × P)), ContinuousAt U w := by
    rw [mapProdDirac, ProbabilityMeasure.toMeasure_map]
    letI : PseudoMetricSpace (Bool × X) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
    apply (ae_map_iff (measurable_id.prodMk measurable_const).aemeasurable
      (measurableSet_of_continuousAt U)).mpr
    filter_upwards [hSa, hFa] with x hx hfx
    apply continuousMask
    · exact fun hb => hx (continuous_fst.frontier_preimage_subset S hb)
    · exact hfx
  have hva : ∀ᵐ x ∂(μ : Measure X), ContinuousAt V x := by
    filter_upwards [hRa] with x hx
    exact continuousMask hx (fun _ => continuousAt_id)
  have hlu := mapWeak _ _ ht U hu hua
  have hlv := mapWeak _ _ hμ V hv hva
  simp only [mapProdDirac, mapWithConstant _ _ hu] at hlu
  have hf (q : P) : Measurable (Fp q) := hF.comp (measurable_id.prodMk measurable_const)
  have hrow' (i : ℕ) : (μi i).map (mask S (Fp (pi i)) x₀) = (μi i).map V := by
    apply Subtype.ext
    ext s hs
    change Measure.map (mask S (Fp (pi i)) x₀) (μi i : Measure X) s =
      Measure.map V (μi i : Measure X) s
    rw [maskMap _ hS (hf _) s hs, maskMap _ hR measurable_id s hs, Measure.map_id, hrow i]
    have hm := congrArg (fun ν : Measure X => ν univ) (hrow i)
    rw [Measure.map_apply (hf _) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ] at hm
    have hc : (μi i : Measure X) Sᶜ = (μi i : Measure X) Rᶜ := by
      rw [prob_compl_eq_one_sub hS, prob_compl_eq_one_sub hR, hm]
    rw [hc]
  change Tendsto (fun i => (μi i).map (mask S (Fp (pi i)) x₀)) atTop
    (𝓝 (μ.map (mask S (Fp p) x₀))) at hlu
  simp only [hrow'] at hlu
  have he := congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hlu hlv)
  ext s hs
  have h := congrArg (fun ν : Measure (Bool × X) => ν ({true} ×ˢ s)) he
  have hbox : MeasurableSet ({true} ×ˢ s) := (measurableSet_singleton true).prod hs
  simpa [ProbabilityMeasure.toMeasure_map, maskMap _ hS (hf p) _ hbox,
    maskMap _ hR measurable_id _ hbox, V, Measure.map_id] using h

private theorem divisibleClopen (d : ℕ) [NeZero d] :
    IsClopen {z : profiniteIntValue | dividesValue d z} :=
  OrdinaryV89.ProfiniteInt.isClopen_residue_fiber d 0

open private dilation_eq residueMap residueMap_apply from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PartialDilations

private theorem continuousDilation (c d : ℕ) [NeZero d] : Continuous (dilation c d) := by
  change Continuous (PartialDilations.dilation c d)
  rw [dilation_eq]
  apply Continuous.prodMap _ (continuous_const.mul continuous_id)
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : dividesValue d z
  · let S := {z : profiniteIntValue | dividesValue d z}
    have hc : ContinuousOn (residueMap c d) S := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (ResidueQuotient.rescaleContinuous c d).congr
        (fun x => (residueMap_apply c d x.property).symm)
    exact (hc z hz).continuousAt ((divisibleClopen d).2.mem_nhds hz)
  · let S := {z : profiniteIntValue | dividesValue d z}ᶜ
    have hc : ContinuousOn (residueMap c d) S := by
      have h₀ : ContinuousOn (fun _ : profiniteIntValue => (0 : profiniteIntValue)) S :=
        continuousOn_const
      apply h₀.congr
      intro w hw
      exact dite_eq_right hw
    exact (hc z hz).continuousAt ((divisibleClopen d).1.isOpen_compl.mem_nhds hz)

private theorem nullWindowFrontier (d : ℕ) [NeZero d] (a b : ℝ) :
    (residuePositionLawValue : Measure Space)
      (frontier ({z | dividesValue d z} ×ˢ (Ioi 0 ∩ Iio a ∩ Iio b))) = 0 := by
  letI : IsProbabilityMeasure positionMeasureValue :=
    ⟨by simp [positionMeasureValue]⟩
  rw [frontier_prod_eq]
  simp only [(divisibleClopen d).frontier_eq, empty_prod, union_empty]
  change (haarValue.prod positionMeasureValue) (_ ×ˢ _) = 0
  rw [Measure.prod_prod]
  have h : positionMeasureValue (frontier (Ioi (0 : ℝ) ∩ Iio a ∩ Iio b)) = 0 := by
    apply le_antisymm _ bot_le
    calc
      _ ≤ positionMeasureValue ((frontier (Ioi 0) ∪ frontier (Iio a)) ∪ frontier (Iio b)) :=
        measure_mono ((frontier_inter_subset _ _).trans (union_subset
          (inter_subset_left.trans ((frontier_inter_subset _ _).trans
            (union_subset (inter_subset_left.trans (subset_union_left.trans subset_union_left))
              (inter_subset_right.trans (subset_union_right.trans subset_union_left)))))
          (inter_subset_right.trans subset_union_right)))
      _ = 0 := by
        rw [frontier_Ioi, frontier_Iio, frontier_Iio]
        apply measure_union_null _ (by simp [positionMeasureValue])
        exact measure_union_null (by simp [positionMeasureValue]) (by simp [positionMeasureValue])
  rw [h, mul_zero]


section Coordinates

variable {A : Type*} [CommRing A] [Algebra ℂ A] {W : Subalgebra ℂ A}
  {D : LocalFactorDecomposition W} {G : ℕ → W} {V : ℕ → A} {m r : ℕ}

private theorem coordinateAction_eval (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V))
    (a : (B D G)ˣ) (ξ : E D G V r) :
    coordinateAction b act a (fun i => ξ (b i)) = fun i => ξ (act (a : B D G) (b i)) := by
  funext i
  simp only [coordinateAction, ← map_smul, ← map_sum, b.sum_repr]

open private embed_scalars from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RetainedModule

private theorem continuousScalarAction (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (a : (B D G)ˣ) :
    Continuous (fun x : Torus D G × Coordinates m r =>
      coordinateAction b act (a * scalarUnits D G x.1) x.2) := by
  let e (j : Retained D G) : B D G :=
    fun k => algebraMap ℂ _ (if k = j then 1 else 0)
  have he (j : Retained D G) : embed D G (e j) = D.idempotent j.val := by
    calc
      embed D G (e j) = ∑ k : Retained D G, (if k = j then (1 : ℂ) else 0) •
          D.idempotent k.val := embed_scalars D G _
      _ = _ := by simp
  have hm (x y : B D G) : (embed D G (x * y) : A) =
      (embed D G x : A) * (embed D G y : A) :=
    congrArg (fun w : W => (w : A)) (RetainedModule.embed_mul D G x y)
  have hexpan (v : Torus D G) (x : M D G V) :
      act ((a * scalarUnits D G v : (B D G)ˣ) : B D G) x =
        ∑ j : Retained D G, (v j : ℂ) • act ((a : B D G) * e j) x := by
    apply Subtype.ext
    rw [hact, Units.val_mul, hm]
    rw [show (embed D G (scalarUnits D G v) : A) =
        ∑ j : Retained D G, (v j : ℂ) • (D.idempotent j.val : A) by
      exact_mod_cast RotatedScale.scalarUnitsEmbed D G v]
    simp only [Submodule.coe_sum, Submodule.coe_smul, hact, hm, he, Finset.mul_sum, mul_smul_comm]
  have hexp (v : Torus D G) (i j : Fin m) :
      b.repr (act ((a * scalarUnits D G v : (B D G)ˣ) : B D G) (b i)) j =
        ∑ k : Retained D G, (v k : ℂ) * b.repr (act ((a : B D G) * e k) (b i)) j := by
    rw [hexpan, map_sum, Finsupp.finsetSum_apply]
    simp
  apply continuous_pi fun i => continuous_pi fun l => ?_
  simp only [coordinateAction, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hexp]
  exact continuous_finsetSum _ fun j _ =>
    (continuous_finsetSum _ fun k _ =>
      (continuous_subtype_val.comp ((continuous_apply k).comp continuous_fst)).mul
        continuous_const).mul ((continuous_apply l).comp ((continuous_apply j).comp continuous_snd))

private theorem exactObservationRatio (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (hH : ∀ n, IsUnit (H D G n)) (i n k : ℕ) :
    coordinateAction b act
      ((hH k).unit * (rotation D G t i k)⁻¹ *
        ((hH n).unit * (rotation D G t i n)⁻¹)⁻¹)
      (fun j => rotatedObservation D G V L t i n (b j)) =
      fun j => rotatedObservation D G V L t i k (b j) := by
  rw [coordinateAction_eval]
  funext j
  let u (n : ℕ) := (hH n).unit * (rotation D G t i n)⁻¹
  change L i ((act (↑(u k * (u n)⁻¹) : B D G) (b j) : A) *
      (embed D G (H D G n * ↑((rotation D G t i n)⁻¹)) : A)) = _
  rw [hact, mul_assoc, ← Subalgebra.coe_mul, ← RetainedModule.embed_mul]
  have hu (s : ℕ) : (u s : B D G) = H D G s * ↑((rotation D G t i s)⁻¹) := by simp [u]
  rw [← hu n, ← Units.val_mul, inv_mul_cancel_right, hu k]
  rfl

private theorem exactMultiplier (hG : IsMultiplicative G)
    (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1)
    (t : ℕ → Retained D G → ℝ) (i c d n : ℕ) [NeZero c] [NeZero d]
    (hn : 0 < n) (hd : d ∣ n) :
    let k := c * (n / d)
    UnitCocycleSpec.rescalingMultiplier (primePowerLabels D G hH hOne
      (fun p => rotationPhase D G t i p)) c d (n : profiniteIntValue) =
      (hH k).unit * (rotation D G t i k)⁻¹ *
        ((hH n).unit * (rotation D G t i n)⁻¹)⁻¹ := by
  dsimp only
  let f (s : ℕ) := (hH s).unit * (rotation D G t i s)⁻¹
  have hrot := RotatedScale.rotationMultiplicative D G t i
  have hHm := (RetainedModule.split W D G hG).1
  have hf : IsMultiplicative f := by
    constructor
    · apply Units.ext
      simp [f, hOne, hrot.1]
    · intro a b ha hb hab
      have he : (hH (a * b)).unit = (hH a).unit * (hH b).unit := by
        apply Units.ext
        simpa using hHm.2 a b ha hb hab
      simp only [f, he, hrot.2 a b ha hb, mul_inv_rev]
      ac_rfl
  have hpow (p : Nat.Primes) (k : ℕ) :
      (primePowerLabels D G hH hOne (fun p => rotationPhase D G t i p)).val p k =
        f (p.val ^ k) := by
    have he (k : ℕ) : rotation D G t i (p.val ^ k) = (rotation D G t i p) ^ k := by
      induction k with
      | zero => simp [hrot.1]
      | succ k ih => rw [pow_succ, hrot.2 _ _ (pow_pos p.property.pos _) p.property.pos, ih, pow_succ]
    change _ * (rotation D G t i p)⁻¹ ^ k = _ * (rotation D G t i (p.val ^ k))⁻¹
    rw [he, inv_pow]
  obtain ⟨q, rfl⟩ := hd
  have hq : q ≠ 0 := fun he => by simp [he] at hn
  have hd' : d ≠ 0 := NeZero.ne d
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd')]
  have hz : (dilation c d (((d * q : ℕ) : profiniteIntValue), 0)).1 =
      ((c * q : ℕ) : profiniteIntValue) := by
    have he := congrArg Prod.fst (sampleDilation 1 c d (d * q) (dvd_mul_right d q))
    change residueMap c d ((d * q : ℕ) : profiniteIntValue) = _ at he ⊢
    simpa only [sampleBase, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd')] using he
  unfold UnitCocycleSpec.rescalingMultiplier
  dsimp only
  rw [hz]
  have hval (p : Nat.Primes) (n : ℕ) :
      valuationValue p (n : profiniteIntValue) = n.factorization p.val :=
    ComplexShiftLimits.ResidueSampling.valuationNatCast p n
  simp only [hpow, hval]
  exact (Finset.prod_subtype_of_mem _ (fun _ h => Nat.prime_of_mem_primeFactors h)).trans
    (primePowerRatio f hf c d q (NeZero.ne c) hd' hq).symm


private abbrev dilationPrimes (c d : ℕ) : Finset Nat.Primes :=
  (c * d).primeFactors.subtype Nat.Prime

private def dilationExponents (c d : ℕ) [NeZero d] (z : profiniteIntValue) :
    dilationPrimes c d → ℕ × ℕ :=
  fun p => (valuationValue p.val (dilation c d (z, 0)).1, valuationValue p.val z)

private def actionOnExponents (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V))
    (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1)
    {s : Finset Nat.Primes} (k : s → ℕ × ℕ)
    (x : (Nat.Primes → Torus D G) × Coordinates m r) : Coordinates m r :=
  let labels := primePowerLabels D G hH hOne x.1
  coordinateAction b act
    (∏ p : s, labels.val p.val (k p).1 * (labels.val p.val (k p).2)⁻¹) x.2

private theorem continuousActionOnExponents (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1)
    {s : Finset Nat.Primes} (k : s → ℕ × ℕ) :
    Continuous (actionOnExponents (r := r) b act hH hOne k) := by
  let U (p : s) (i : ℕ) := (hH (p.val.val ^ i)).unit
  let a := ∏ p : s, U p (k p).1 * (U p (k p).2)⁻¹
  let v (χ : Nat.Primes → Torus D G) : Torus D G :=
    ∏ p : s, (χ p.val)⁻¹ ^ (k p).1 * (χ p.val) ^ (k p).2
  have he (χ : Nat.Primes → Torus D G) :
      (∏ p : s, (primePowerLabels D G hH hOne χ).val p.val (k p).1 *
        ((primePowerLabels D G hH hOne χ).val p.val (k p).2)⁻¹)
        = a * scalarUnits D G (v χ) := by
    simp only [a, v, map_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    simp only [primePowerLabels, U, map_mul, map_pow, map_inv, mul_inv_rev, inv_pow, inv_inv]
    simp only [mul_assoc]
    rw [mul_comm ((scalarUnits D G (χ p.val)) ^ (k p).2)
      ((hH (p.val.val ^ (k p).2)).unit)⁻¹,
      mul_left_comm (((scalarUnits D G (χ p.val)) ^ (k p).1)⁻¹)
        ((hH (p.val.val ^ (k p).2)).unit)⁻¹]
  have hv : Continuous v :=
    continuous_finsetProd _ fun p _ =>
      (((continuous_apply p.val).inv).pow (k p).1).mul ((continuous_apply p.val).pow (k p).2)
  apply ((continuousScalarAction (r := r) b act hact a).comp
    ((hv.comp continuous_fst).prodMk continuous_snd)).congr
  intro x
  exact congrArg (fun a' => coordinateAction b act a' x.2) (he x.1).symm

private theorem actionOnExponents_eq (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V))
    (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1)
    (c d : ℕ) [NeZero d] (χ : Nat.Primes → Torus D G)
    (z : profiniteIntValue) (y : Coordinates m r) :
    actionOnExponents b act hH hOne (dilationExponents c d z) (χ, y) =
      coordinateAction b act (UnitCocycleSpec.rescalingMultiplier
        (primePowerLabels D G hH hOne χ) c d z) y := by
  unfold actionOnExponents UnitCocycleSpec.rescalingMultiplier
  dsimp only [dilationExponents]
  let f (p : Nat.Primes) := (primePowerLabels D G hH hOne χ).val p
    (valuationValue p (dilation c d (z, 0)).1) *
      ((primePowerLabels D G hH hOne χ).val p (valuationValue p z))⁻¹
  exact congrArg (fun a => coordinateAction b act a y)
    (Finset.prod_coe_sort (dilationPrimes c d) f)

private theorem exponentReading (c d : ℕ) [NeZero d] :
    Measurable (dilationExponents c d) := by
  apply Measurable.of_eval
  intro p
  exact ((ComplexShiftLimits.measurableValuation p.val).comp
    (continuousDilation c d).measurable.fst |>.comp (measurable_id.prodMk measurable_const)).prodMk
    (ComplexShiftLimits.measurableValuation p.val)

open private valuation_continuousAt from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

private theorem exponentContinuousAt (c d : ℕ) [NeZero c] [NeZero d]
    (z : profiniteIntValue) (hz : dividesValue d z) (hnz : ∀ p : Nat.Primes, z p ≠ 0) :
    ContinuousAt (dilationExponents c d) z := by
  have hf : Continuous (fun w : profiniteIntValue => (dilation c d (w, 0)).1) :=
    (continuousDilation c d).fst.comp (continuous_id.prodMk continuous_const)
  apply continuousAt_pi.mpr
  intro p
  have hnew : ((dilation c d (z, 0)).1) p.val ≠ 0 := by
    change (residueMap c d z) p.val ≠ 0
    rw [residueMap_apply c d hz]
    exact ResidueQuotient.rescaleNonzero c d ⟨z, hz⟩ p.val (hnz p.val)
  exact ((valuation_continuousAt p.val _ (by
      rw [ComplexShiftLimits.extendedValuationOfNonzero p.val _ hnew]
      exact WithTop.coe_ne_top)).comp hf.continuousAt).prodMk
    (valuation_continuousAt p.val z (by
      rw [ComplexShiftLimits.extendedValuationOfNonzero p.val _ (hnz p.val)]
      exact WithTop.coe_ne_top))

private theorem measureRestrictWindow (S : Set Space)
    (hwin : S ⊆ univ ×ˢ Ioo (0 : ℝ) 1) :
    (residuePositionLawValue : Measure Space).restrict S = ambientMeasure.restrict S := by
  have hpos : positionMeasureValue = volume.restrict (Ioo (0 : ℝ) 1) := positionMeasureOpen
  change (haarValue.prod positionMeasureValue).restrict S = _
  have hp : haarValue.prod (volume.restrict (Ioo (0 : ℝ) 1)) =
      ambientMeasure.restrict (univ ×ˢ Ioo 0 1) := by
    change _ = (haarValue.prod volume).restrict _
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hpos, hp, Measure.restrict_restrict_of_subset hwin]

private theorem windowData (c d : ℕ) [NeZero c] [NeZero d] :
    let S := domain c d 1
    let R := PartialDilationsSpec.range c d 1
    MeasurableSet S ∧ MeasurableSet R ∧
    (residuePositionLawValue : Measure Space) (frontier S) = 0 ∧
    (residuePositionLawValue : Measure Space) (frontier R) = 0 ∧
    (residuePositionLawValue : Measure Space).restrict S = ambientMeasure.restrict S ∧
    (residuePositionLawValue : Measure Space).restrict R = ambientMeasure.restrict R := by
  dsimp only
  have hr : 0 < ratio c d := by
    have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
    have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    exact div_pos hc hd
  have hS : domain c d 1 = {z | dividesValue d z} ×ˢ
      (Ioi 0 ∩ Iio 1 ∩ Iio (1 / ratio c d)) := by
    ext x
    have he := (lt_div_iff₀ hr (a := x.2) (b := (1 : ℝ))).symm
    simp only [domain, mem_prod, mem_ofPred_eq, mem_inter_iff, mem_Ioi, mem_Iio,
      and_assoc, he, mul_comm (ratio c d)]
  have hR : PartialDilationsSpec.range c d 1 = {z | dividesValue c z} ×ˢ
      (Ioi 0 ∩ Iio 1 ∩ Iio (ratio c d)) := by
    ext x
    simp [PartialDilationsSpec.range, and_assoc]
  have hs : MeasurableSet (domain c d 1) := by
    rw [hS]
    exact (divisibleClopen d).1.measurableSet.prod
      ((measurableSet_Ioi.inter measurableSet_Iio).inter measurableSet_Iio)
  have hrr : MeasurableSet (PartialDilationsSpec.range c d 1) := by
    rw [hR]
    exact (divisibleClopen c).1.measurableSet.prod
      ((measurableSet_Ioi.inter measurableSet_Iio).inter measurableSet_Iio)
  exact ⟨hs, hrr,
    hS.symm ▸ nullWindowFrontier d 1 (1 / ratio c d),
    hR.symm ▸ nullWindowFrontier c 1 (ratio c d),
    measureRestrictWindow _ (fun _ hx => ⟨mem_univ _, hx.2.1, hx.2.2.1⟩),
    measureRestrictWindow _ (fun _ hx => ⟨mem_univ _, hx.2.1, hx.2.2.1⟩)⟩

end Coordinates

set_option maxHeartbeats 1500000 in
theorem rescalingEquation : rescalingEquationStatement := by
  intro A _ _ _ V hV Q hQ W hW D G hG hGval m r b act hact N L t χ μ hN hχ hμ
  dsimp only
  have hMarginal := empiricalMarginal b N L t μ hN hμ
  let joint : Measure (Space × Coordinates m r) := μ
  have hsplit := RetainedModule.split W D G hG
  let hH := hsplit.2.2.1
  let hOne := hsplit.1.1
  refine ⟨hMarginal, ⟨joint.condKernel, inferInstance, by
    change joint.fst ⊗ₘ joint.condKernel = joint
    exact joint.disintegrate joint.condKernel⟩,
    hH, hOne, ?_⟩
  intro ρ _ hρ c d _ _ _
  let S := domain c d 1
  let R := PartialDilationsSpec.range c d 1
  let T := dilation c d
  let Y := Coordinates m r
  let P := Nat.Primes → Torus D G
  let χi (i : ℕ) (p : Nat.Primes) := rotationPhase D G t i p
  let reading (x : (Space × Y) × P) : (dilationPrimes c d → ℕ × ℕ) × (P × Y) :=
    (dilationExponents c d x.1.1.1, (x.2, x.1.2))
  let evaluate (x : (dilationPrimes c d → ℕ × ℕ) × (P × Y)) : Y :=
    actionOnExponents b act hH hOne x.1 x.2
  let g := evaluate ∘ reading
  let F (x : (Space × Y) × P) : Space × Y := (T x.1.1, g x)
  have hT := PartialDilations.finiteDilation c d 1 zero_lt_one
  obtain ⟨hS, hR, hSn, hRn, hSr, hRr⟩ := windowData c d
  have hreading : Measurable reading :=
    ((exponentReading c d).comp measurable_fst.fst.fst).prodMk
      (measurable_snd.prodMk measurable_fst.snd)
  have heval : Continuous evaluate :=
    continuous_prod_of_discrete_left.mpr
      (fun k => continuousActionOnExponents b act hact hH hOne k)
  have hg : Measurable g :=
    (show Measurable evaluate from measurable_from_prod_countable_right
      (fun k => (continuousActionOnExponents b act hact hH hOne k).measurable)).comp hreading
  have hF : Measurable F := (hT.2.2.measurable.comp measurable_fst.fst).prodMk hg
  have ha : ∀ᵐ x ∂joint, ∀ p : Nat.Primes, x.1.1 p ≠ 0 := by
    let nz (z : profiniteIntValue) := ∀ p : Nat.Primes, z p ≠ 0
    have hpt : joint.fst.map Prod.fst = haarValue := by
      change ((μ : Measure (Space × Y)).fst).map Prod.fst = haarValue
      rw [hMarginal]
      haveI : IsProbabilityMeasure positionMeasureValue := ⟨by simp [positionMeasureValue]⟩
      change (haarValue.prod positionMeasureValue).map Prod.fst = _
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hz : ∀ᵐ z ∂joint.fst.map Prod.fst, nz z := by
      rw [hpt]
      exact ResidueQuotient.coordinatesNonzero
    have hx : ∀ᵐ x ∂joint.fst, nz x.1 :=
      ae_of_ae_map (p := nz) measurable_fst.aemeasurable hz
    exact ae_of_ae_map (p := fun x : Space => nz x.1) measurable_fst.aemeasurable hx
  have hFa : ∀ᵐ x ∂joint, x.1 ∈ S → ContinuousAt F (x, χ) := by
    filter_upwards [ha] with x hx hSx
    let zOf (w : (Space × Y) × P) : profiniteIntValue := w.1.1.1
    have hz : Continuous zOf := continuous_fst.fst.fst
    have he : ContinuousAt (dilationExponents c d) (zOf (x, χ)) :=
      exponentContinuousAt c d x.1.1 hSx.1 hx
    have hk : ContinuousAt (fun w => dilationExponents c d (zOf w)) (x, χ) :=
      ContinuousAt.comp' (f := zOf) (x := (x, χ)) he hz.continuousAt
    have hread : ContinuousAt reading (x, χ) :=
      hk.prodMk (continuous_snd.prodMk continuous_fst.snd).continuousAt
    exact ((continuousDilation c d).comp continuous_fst.fst).continuousAt.prodMk
      (heval.continuousAt.comp hread)
  have hnull (U : Set Space) (hU : (residuePositionLawValue : Measure Space) (frontier U) = 0) :
      ∀ᵐ x ∂joint, x ∉ frontier (Prod.fst ⁻¹' U : Set (Space × Y)) := by
    have hb : ∀ᵐ x ∂joint.fst, x ∉ frontier U := by
      rw [show joint.fst = _ from hMarginal, ae_iff]
      simpa using hU
    have hb' := ae_of_ae_map measurable_fst.aemeasurable hb
    filter_upwards [hb'] with x hx
    exact fun hz => hx (continuous_fst.frontier_preimage_subset U hz)
  have hrow (i : ℕ) :
      Measure.map (fun x => F (x, χi i))
        ((empirical b N L t i : Measure (Space × Y)).restrict (Prod.fst ⁻¹' S)) =
      (empirical b N L t i : Measure (Space × Y)).restrict (Prod.fst ⁻¹' R) := by
    let sample (n : ℕ) : Space × Y :=
      (sampleBase (N i) n, fun j => rotatedObservation D G V L t i n (b j))
    apply prefixRestrictedMap (N i) sample sample _ (hF.comp (measurable_id.prodMk measurable_const))
      (measurable_fst hS) (measurable_fst hR) _ (sampleBijection (N i) c d)
    intro n hn
    have hd : d ∣ n := (sampleDivides d n).mp hn.2.1
    have hn' : 0 < n := hn.1.1
    apply Prod.ext (sampleDilation (N i) c d n hd)
    change actionOnExponents b act hH hOne (dilationExponents c d (n : profiniteIntValue))
      (χi i, fun j => rotatedObservation D G V L t i n (b j)) = _
    rw [actionOnExponents_eq, exactMultiplier hG hH hOne t i c d n hn' hd]
    exact exactObservationRatio b act hact L t hH i n (c * (n / d))
  have hjoint := restrictedMapLimit (empirical b N L t) μ hμ χi χ
    (tendsto_pi_nhds.mpr hχ) (measurable_fst hS) (measurable_fst hR)
    F hF ((0, 0), 0) (hnull S hSn) (hnull R hRn) hFa hrow
  let ν := (residuePositionLawValue : Measure Space)
  have hpres : MeasurePreserving T (ν.restrict S) (ν.restrict R) := by
    rw [hSr, hRr]
    exact hT.2.2
  have hdis : ν ⊗ₘ ρ = joint := by
    change (residuePositionLawValue : Measure Space) ⊗ₘ ρ = (μ : Measure (Space × Y))
    rw [← hMarginal]
    exact hρ
  change Measure.map (fun x : Space × Y => F (x, χ)) (joint.restrict (Prod.fst ⁻¹' S)) =
    joint.restrict (Prod.fst ⁻¹' R) at hjoint
  rw [← hdis] at hjoint
  have hkernel := conditionalTransport ν ρ hS hR hpres
    (continuousDilation d c).measurable hT.2.1.1
    (fun x => g (x, χ)) (hg.comp (measurable_id.prodMk measurable_const)) hjoint
  change ∀ᵐ x ∂(residuePositionLawValue : Measure Space).restrict S, _ at hkernel
  rw [hSr] at hkernel
  filter_upwards [hkernel] with x hx
  rw [hx]
  congr 1
  funext y
  exact actionOnExponents_eq b act hH hOne c d χ x.1 y

end
end ArithmeticShiftLaws.ScaleEquation
