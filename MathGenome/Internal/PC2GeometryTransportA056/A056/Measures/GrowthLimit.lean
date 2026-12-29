import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.GrowthLimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.DyadicFlow
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau

noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal
namespace A056.Dyadic
variable {n : ℕ} {K : Set (E n)} {s : ℝ}

private lemma level {μ : Measure (E n)} {r : ℝ} (j : ℕ) (Q : Cube n)
    (h : Fits μ s j Q) (small : Q.side * (1/2 : ℝ)^j < 2*r) (lo : r ≤ Q.side) :
    ∃ S : Set (Cube n), Q.region ⊆ ⋃ P ∈ S, P.region ∧
      (∀ P ∈ S, r ≤ P.side ∧ P.side < 2*r ∧ μ P.region ≤ P.capacity s ∧
        ∀ i, Q.base i ≤ P.base i ∧ P.base i + P.side ≤ Q.base i + Q.side) ∧
      ∀ P ∈ S, ∀ R ∈ S, (∀ i, |P.base i - R.base i| < r) → P = R := by
  induction j generalizing Q with
  | zero =>
    rw [pow_zero, mul_one] at small
    refine ⟨{Q}, by simp, ?_, by simp⟩
    rintro P (rfl : P = Q)
    exact ⟨lo, small, h, fun _ => ⟨le_rfl, le_rfl⟩⟩
  | succ j ih =>
    rw [Fits] at h
    by_cases stop : Q.side < 2*r
    · refine ⟨{Q}, by simp, ?_, by simp⟩
      rintro P (rfl : P = Q)
      exact ⟨lo, stop, h.1, fun _ => ⟨le_rfl, le_rfl⟩⟩
    have step (u : Fin n → Bool) := ih (Q.child u) (h.2 u)
      (by simp only [Cube.child]; rw [pow_succ] at small; convert small using 1; ring)
      (by simp only [Cube.child]; linarith)
    choose S cov good sep using step
    refine ⟨⋃ u, S u, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨u, hu⟩ := mem_iUnion.mp (Q.cover hy)
      obtain ⟨P,hp,hy⟩ := mem_iUnion₂.mp (cov u hu)
      exact mem_iUnion₂.mpr ⟨P,mem_iUnion.mpr ⟨u,hp⟩,hy⟩
    · intro P hp
      obtain ⟨u,hu⟩ := mem_iUnion.mp hp
      obtain ⟨a,b,c,d⟩ := good u P hu
      refine ⟨a,b,c,fun i => ?_⟩
      specialize d i
      have := Q.pos
      simp only [Cube.child] at d
      split at d <;> constructor <;> linarith
    · intro P hp R hr close
      obtain ⟨u,hu⟩ := mem_iUnion.mp hp
      obtain ⟨v,hv⟩ := mem_iUnion.mp hr
      obtain ⟨a,_,_,d⟩ := good u P hu
      obtain ⟨b,_,_,e⟩ := good v R hv
      have eq : u = v := by
        funext i
        specialize d i
        specialize e i
        have hc := abs_lt.mp (close i)
        cases f : u i <;> cases g : v i <;> try rfl
        all_goals simp only [Cube.child, f, g, Bool.false_eq_true, ↓reduceIte] at d e
        all_goals exfalso; linarith
      subst v
      exact sep u P hu R hv close

private lemma ball_estimate {μ : Measure (E n)} (hs : 0 < s) {r : ℝ} (hr : 0 < r)
    (x : E n) (j : ℕ) (Q : Cube n) (fit : Fits μ s j Q)
    (small : Q.side * (1/2 : ℝ)^j < 2*r) (lo : r ≤ Q.side)
    (supp : μ Q.regionᶜ = 0) :
    μ (ball x r) ≤ (4 : ℝ≥0∞)^n * ENNReal.ofReal (2*r)^s := by
  classical
  obtain ⟨S,cov,good,sep⟩ := level j Q fit small lo
  let T := {P : Cube n | P ∈ S ∧ (P.region ∩ ball x r).Nonempty}
  let z (P : T) (i : Fin n) := (P.val.base i - x i + 3*r) / r
  have bounds (P : T) (i : Fin n) : 0 ≤ z P i ∧ z P i < 4 := by
    obtain ⟨y,hy,hb⟩ := P.property.2
    have d := (PiLp.dist_apply_le y x i).trans_lt (mem_ball.mp hb)
    rw [Real.dist_eq, abs_lt] at d
    have a := (good _ P.property.1).2.1
    unfold z
    constructor
    · exact div_nonneg (by linarith [hy i]) hr.le
    · rw [div_lt_iff₀ hr]; linarith [hy i]
  let code (P : T) (i : Fin n) : Fin 4 :=
    ⟨⌊z P i⌋₊, (Nat.floor_lt (bounds P i).1).mpr (by norm_num; exact (bounds P i).2)⟩
  have inj : Function.Injective code := by
    intro P R he
    apply Subtype.ext
    apply sep _ P.property.1 _ R.property.1
    intro i
    have eq : ⌊z P i⌋₊ = ⌊z R i⌋₊ := congrArg Fin.val (congrFun he i)
    have h : |z P i - z R i| < 1 := by
      have a := Nat.floor_le (bounds P i).1
      have b := Nat.lt_floor_add_one (z P i)
      rw [eq] at a b
      rw [abs_lt]
      constructor <;> linarith [Nat.floor_le (bounds R i).1, Nat.lt_floor_add_one (z R i)]
    unfold z at h
    rw [← sub_div, abs_div, abs_of_pos hr, div_lt_iff₀ hr, one_mul] at h
    convert h using 2
    ring
  let : Finite T := Finite.of_injective code inj
  let := Fintype.ofFinite T
  have card : Fintype.card T ≤ 4^n := by
    simpa using Fintype.card_le_of_injective code inj
  have sub : ball x r ⊆ (⋃ P : T, P.val.region) ∪ Q.regionᶜ := by
    intro y hy
    by_cases h : y ∈ Q.region
    · obtain ⟨P,hp,hq⟩ := mem_iUnion₂.mp (cov h)
      exact Or.inl (mem_iUnion.mpr ⟨⟨P,hp,y,hq,hy⟩,hq⟩)
    exact Or.inr h
  apply (measure_mono sub).trans
  apply (measure_union_le _ _).trans
  rw [supp, add_zero]
  apply (measure_iUnion_fintype_le μ _).trans
  calc
    _ ≤ ∑ _P : T, ENNReal.ofReal (2*r)^s := by
      refine Finset.sum_le_sum fun P _ => ?_
      have a := good _ P.property.1
      exact a.2.2.1.trans (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal a.2.1.le) hs.le)
    _ = (Fintype.card T : ℝ≥0∞) * ENNReal.ofReal (2*r)^s := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_left (by exact_mod_cast card) _

private lemma mass_limit {ι : Type*} {L : Filter ι} {ν : FiniteMeasure (E n)}
    {μ : ι → FiniteMeasure (E n)} (h : Tendsto μ L (𝓝 ν)) :
    Tendsto (fun j => (μ j : Measure (E n)) univ) L (𝓝 ((ν : Measure (E n)) univ)) := by
  simpa only [FiniteMeasure.ennreal_mass] using ENNReal.tendsto_coe.mpr h.mass

private lemma open_bound {ι : Type*} {L : Filter ι} [L.NeBot] {ν : FiniteMeasure (E n)}
    {μ : ι → FiniteMeasure (E n)} (h : Tendsto μ L (𝓝 ν))
    {U : Set (E n)} (ho : IsOpen U) {b : ℝ≥0∞}
    (hb : ∀ᶠ j in L, (μ j : Measure (E n)) U ≤ b) :
    (ν : Measure (E n)) U ≤ b := by
  apply ENNReal.le_of_add_le_add_right (measure_ne_top (ν : Measure (E n)) Uᶜ)
  rw [measure_add_measure_compl ho.measurableSet, ← (mass_limit h).limsup_eq]
  have he : ∀ᶠ j in L, (μ j : Measure (E n)) univ ≤ b + (μ j : Measure (E n)) Uᶜ := by
    filter_upwards [hb] with j hj
    rw [← measure_add_measure_compl ho.measurableSet]
    exact add_le_add_left hj _
  apply (limsup_le_limsup he).trans
  rw [limsup_const_add L (fun j => (μ j : Measure (E n)) Uᶜ) b
    (by isBoundedDefault) (by isBoundedDefault)]
  exact add_le_add_right
    (FiniteMeasure.limsup_measure_closed_le_of_tendsto h ho.isClosed_compl) _

theorem growthLimit (n : ℕ) (s : ℝ) (hs : 0 < s) (_hsn : s ≤ n)
    (K : Set (E n)) (hK : IsCompact K) (h : 0 < H s K) :
    ∃ ν : Measure (E n), IsFiniteMeasure ν ∧ ν ≠ 0 ∧ ν Kᶜ = 0 ∧
      ∀ x : E n, ∀ r : ℝ, 0 < r →
        ν (ball x r) ≤ (4 : ℝ≥0∞) ^ n * ENNReal.ofReal (2 * r) ^ s := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_ball 0
  let Q : Cube n := ⟨fun _ => -(|R|+1), 2*(|R|+1), by positivity⟩
  have hq : K ⊆ Q.region := by
    intro y hy i
    have d := (PiLp.dist_apply_le y (0 : E n) i).trans_lt (mem_ball.mp (hR hy))
    simp only [Real.dist_eq, PiLp.zero_apply, sub_zero, abs_lt] at d
    simp only [Q]
    constructor <;> linarith [le_abs_self R]
  choose m hm using fun j : ℕ => construct (K := K) hs j Q
  have fin := cap_fin hs Q
  let μ : ℕ → FiniteMeasure (E n) := fun j =>
    ⟨m j, ⟨lt_of_le_of_lt (hm j).2.1 (lt_top_iff_ne_top.mpr fin)⟩⟩
  have supp (j : ℕ) : m j Kᶜ = 0 := by
    obtain ⟨F,_,hf,hz⟩ := (hm j).1
    exact measure_mono_null (compl_subset_compl.mpr (hf.trans inter_subset_left)) hz
  have mem (j : ℕ) : μ j ∈ {ν : FiniteMeasure (E n) |
      ν.mass ≤ (Q.capacity s).toNNReal ∧ ν Kᶜ = 0} :=
    ⟨ENNReal.toNNReal_mono fin (hm j).2.1, (FiniteMeasure.null_iff_toMeasure_null _ _).mpr (supp j)⟩
  obtain ⟨ν,hν,hc⟩ :=
    (isCompact_setOfPred_finiteMeasure_le_of_isCompact (Q.capacity s).toNNReal hK
    ).exists_mapClusterPt_of_frequently (l := atTop) (f := μ) (Eventually.of_forall mem).frequently
  let L := 𝓝 ν ⊓ Filter.map μ atTop
  haveI : L.NeBot := hc
  have lim : Tendsto id L (𝓝 ν) := tendsto_id.mono_left inf_le_left
  refine ⟨ν, inferInstance, ?_, (FiniteMeasure.null_iff_toMeasure_null _ _).mp hν.2, ?_⟩
  · have cfin : (n : ℝ≥0∞) ^ (s/2) ≠ ∞ :=
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by finiteness)).ne
    have lb : raw s n K ≤ (n : ℝ≥0∞) ^ (s/2) * (ν : Measure (E n)) univ := by
      apply ge_of_tendsto (ENNReal.Tendsto.const_mul (mass_limit lim) (Or.inr cfin))
      apply Eventually.filter_mono (show L ≤ Filter.map μ atTop from inf_le_right)
      rw [eventually_map]
      refine Eventually.of_forall fun j => ?_
      have a := (hm j).2.2.2.2
      rwa [inter_eq_self_of_subset_left hq] at a
    intro hz
    rw [hz, Measure.coe_zero, Pi.zero_apply, mul_zero] at lb
    exact (raw_pos hs h).not_ge lb
  · intro x r hr
    apply open_bound lim isOpen_ball
    apply Eventually.filter_mono (show L ≤ Filter.map μ atTop from inf_le_right)
    rw [eventually_map]
    have t := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul Q.side
    rw [mul_zero] at t
    filter_upwards [t.eventually (gt_mem_nhds (show 0 < 2*r by positivity))] with j hj
    change m j (ball x r) ≤ _
    by_cases lo : r ≤ Q.side
    · exact ball_estimate hs hr x j Q (hm j).2.2.2.1 hj lo
        (measure_mono_null (compl_subset_compl.mpr hq) (supp j))
    apply ((measure_mono (subset_univ _) : m j (ball x r) ≤ m j univ).trans (hm j).2.1).trans
    rw [Cube.capacity]
    apply (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (show Q.side ≤ 2*r by linarith)) hs.le).trans
    exact le_mul_of_one_le_left' (one_le_pow₀ (by norm_num))

end A056.Dyadic
