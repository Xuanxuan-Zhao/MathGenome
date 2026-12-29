import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D03_STRATA
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.NearMaximumTube
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D03_SPINE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D03_TUBE_DIMENSION
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
namespace A056.Varifold
open private properties from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.UpperDensityLimit

variable {N m k : ℕ} {U : Set (E N)}

private lemma strataLimit (A : Set (E N))
    (h : ∀ δ : ℝ, 0 < δ → δ < 1/16 →
      dimH A ≤ ENNReal.ofReal ((k : ℝ) + Real.log (16 ^ N) / |Real.log (4 * δ)|)) :
    dimH A ≤ (k : ℝ≥0∞) := by
  have ht : Tendsto (fun δ : ℝ => 4 * δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (continuousAt_id (x := (0 : ℝ))) (s := Ioi 0)).const_mul (4 : ℝ)
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact mul_pos (show (0 : ℝ) < 4 by norm_num) (show 0 < δ from hδ)
  have hl : Tendsto (fun δ : ℝ => |Real.log (4 * δ)|) (𝓝[>] 0) atTop :=
    tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht)
  have he : Tendsto (fun δ : ℝ => Real.log (16 ^ N) / |Real.log (4 * δ)|)
      (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.div_atTop hl
  have hb := ENNReal.tendsto_ofReal (he.const_add (k : ℝ))
  rw [add_zero, ENNReal.ofReal_natCast] at hb
  apply ge_of_tendsto hb
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1/16 by norm_num))] with δ hδ hsmall
  exact h δ hδ hsmall

private lemma projTube {a x : E N} {r δ : ℝ} (hr : 0 < r)
    (P : Submodule ℝ (E N)) (hP : Module.finrank ℝ P = k)
    (hz : ∃ z ∈ P, dist (η a r x) z < δ) :
    ‖perpProj (⟨P.starProjection, isStarProjection_starProjection,
      by rw [P.range_starProjection, hP]⟩ : G N k) (x - a)‖ < δ * r := by
  obtain ⟨z, hz, hd⟩ := hz
  have h : ‖η a r x - P.starProjection (η a r x)‖ < δ := by
    rw [P.starProjection_minimal]
    rw [dist_eq_norm] at hd
    exact lt_of_le_of_lt (ciInf_le (f := fun w : P => ‖η a r x - w.val‖) ⟨0, by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩ (⟨z,hz⟩ : P)) hd
  rw [η, map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    inv_mul_lt_iff₀ hr, mul_comm] at h
  exact h

theorem strata : StrataSpec.statement := by
  intro N m U V hm hi H hH p hp hloc
  have bound : ∀ k : ℕ, k ≤ m → dimH (V.stratum k) ≤ (k : ℝ≥0∞) := by
    intro k hk
    apply strataLimit
    intro δ hδ hs
    let e := fun j : ℕ => 1 / ((j : ℝ) + 1)
    have he (j : ℕ) : 0 < e j := by unfold e; positivity
    let A := fun j n : ℕ => {a : E N |
      V.theta a < ∞ ∧
      (n : ℝ) * e j ≤ (V.theta a).toReal ∧
      (V.theta a).toReal < (n : ℝ) * e j + e j ∧
      ∀ r : ℝ, 0 < r → r ≤ e j →
        ∃ P : Submodule ℝ (E N), Module.finrank ℝ P = k ∧
          ∀ x ∈ ball a r, V.theta a - ENNReal.ofReal (e j) ≤ V.theta x →
            ∃ z ∈ P, dist (η a r x) z < δ}
    have cover : V.stratum k ⊆ ⋃ j, ⋃ n, A j n := by
      intro a ha
      obtain ⟨ε,hε,ht⟩ := nearMaximumTube V hm hi H hH p hp hloc k hk a ha δ hδ
      obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
      have hj' : e j ≤ ε := hj.le
      let t := (V.theta a).toReal
      let n := ⌊t / e j⌋₊
      refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨n, ?_, ?_, ?_, ?_⟩⟩
      · obtain ⟨b,_,rfl⟩ := ha.1
        obtain ⟨q,R,hq,had,hL⟩ := Blowup.finiteExponent hH hm hp hloc b
        have hb := Blowup.localBound hH hq had
          (ENNReal.ofReal_toReal hL.eLpNorm_ne_top).symm.le ENNReal.toReal_nonneg
        exact (properties hb).1.2
      · exact (le_div_iff₀ (he j)).mp (Nat.floor_le (div_nonneg ENNReal.toReal_nonneg (he j).le))
      · have hu := (div_lt_iff₀ (he j)).mp (Nat.lt_floor_add_one (t / e j))
        rwa [add_mul, one_mul] at hu
      · intro r hr hre
        obtain ⟨P,hP,hx⟩ := ht r hr (hre.trans hj')
        exact ⟨P,hP,fun x hxb hθ => hx x hxb
          ((tsub_le_tsub_left (ENNReal.ofReal_le_ofReal hj') _).trans hθ)⟩
    refine (dimH_mono cover).trans ?_
    simp only [dimH_iUnion, iSup_le_iff]
    intro j n
    apply tubeDimension (A j n) (he j) hδ hs
    rintro a ⟨ha,_,hua,ht⟩ r hr hre
    obtain ⟨P,hP,hx⟩ := ht r hr hre
    refine ⟨a, ⟨P.starProjection, isStarProjection_starProjection,
      by rw [P.range_starProjection, hP]⟩, ?_⟩
    rintro x ⟨⟨hf,hl,_,_⟩,hxb⟩
    apply projTube hr P hP
    apply hx x hxb
    apply tsub_le_iff_right.mpr
    have hle := ENNReal.ofReal_le_ofReal (hua.le.trans (add_le_add_left hl (e j)))
    rwa [ENNReal.ofReal_toReal ha.ne, ENNReal.ofReal_add ENNReal.toReal_nonneg (he j).le,
      ENNReal.ofReal_toReal hf.ne] at hle
  refine ⟨bound, (dimH_mono ?_).trans (bound (m-1) (Nat.sub_le _ _))⟩
  rintro a ⟨⟨b,hb,rfl⟩,hn⟩
  refine ⟨⟨b,hb,rfl⟩, ?_⟩
  intro C hc
  obtain ⟨_,r,hr,ht,hlim⟩ := hc.1
  obtain ⟨φ,D,hφ,hd,hne,hstat,hint,hcone,_⟩ :=
    (tangentCone V hm hi H hH p hp hloc b hb r hr ht).1
  have eq : D = C := by
    have : LocallyCompactSpace (univ : Set (E N)) := isOpen_univ.locallyCompactSpace
    have : CompactSpace (G N m) := plane_compact N m
    have : D.val.Regular := D.property.2.2.2.2.1
    have : C.val.Regular := C.property.2.2.2.2.1
    apply Subtype.ext
    exact Measure.ext_of_integral_eq_on_compactlySupported fun f =>
      tendsto_nhds_unique (hd.2 f) ((hlim.2 f).comp hφ.tendsto_atTop)
  subst D
  obtain ⟨L,hL,hle,_,_,hiff⟩ := (spine_splitting C hm hne hstat hint hcone).2
  rw [← hL, Submodule.span_eq]
  have hne' : Module.finrank ℝ L ≠ m := fun h => hn ⟨C,hc,hiff.mp h⟩
  omega

end A056.Varifold
