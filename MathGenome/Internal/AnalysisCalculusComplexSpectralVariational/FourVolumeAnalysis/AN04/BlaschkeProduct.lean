import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.BlaschkeProduct
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.BlaschkeZeros
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.BlaschkeProducts

noncomputable section
namespace FourVolumeAnalysis.AN04.BlaschkeProduct
open HardySpec BlaschkeZerosSpec ExpandedFA.PartIV.BlaschkeProducts

variable {p : ℝ} {f : Disk → ℂ}

private lemma inside (i : Occurrence f) : point i ∈ disk := i.1.property.1

theorem countable (hf : f ∈ Hp p) (hn : f ≠ 0) : Countable (Occurrence f) :=
  countable_of_summable_deficits (@point f) inside (BlaschkeZeros.blaschke hf hn)

theorem convergence (hf : f ∈ Hp p) (hn : f ≠ 0) :
    HasProdLocallyUniformlyOn (fun i : Occurrence f => factor (point i)) (B f) disk :=
  family_convergence _ (@point f) inside (BlaschkeZeros.blaschke hf hn)

theorem holomorphic (hf : f ∈ Hp p) (hn : f ≠ 0) : DifferentiableOn ℂ (B f) disk :=
  family_holomorphic _ (@point f) inside (BlaschkeZeros.blaschke hf hn)

theorem bound (hf : f ∈ Hp p) (hn : f ≠ 0) (z : ℂ) (hz : z ∈ disk) : ‖B f z‖ ≤ 1 :=
  family_norm_le_one (@point f) inside (BlaschkeZeros.blaschke hf hn) hz

private lemma fiberCard (hf : f ∈ Hp p) (z : ℂ) (hz : z ∈ disk) :
    Nat.card {i : Occurrence f // point i = z} = (analyticOrderAt (extend f) z).toNat := by
  by_cases h : extend f z = 0
  · let e : Fin (analyticOrderAt (extend f) z).toNat → {i : Occurrence f // point i = z} :=
      fun n => ⟨⟨⟨z, hz, h⟩, n⟩, rfl⟩
    have hb : Function.Bijective e := by
      constructor
      · intro n m he
        exact Fin.ext (congrArg (fun i : {i : Occurrence f // point i = z} => i.val.2.val) he)
      · rintro ⟨⟨⟨w, hw⟩, n⟩, he⟩
        change w = z at he
        subst w
        exact ⟨n, rfl⟩
    rw [Nat.card_congr (Equiv.ofBijective e hb).symm, Nat.card_fin]
  · have ha := (DifferentiableOn.analyticOnNhd hf.2.1 Metric.isOpen_ball) z hz
    let : IsEmpty {i : Occurrence f // point i = z} := ⟨fun i =>
      h (i.property ▸ (show extend f (point i.val) = 0 from i.val.1.property.2))⟩
    rw [ha.analyticOrderAt_eq_zero.mpr h, Nat.card_of_isEmpty]
    rfl

theorem orders (hf : f ∈ Hp p) (hn : f ≠ 0) (z : ℂ) (hz : z ∈ disk) :
    analyticOrderAt (B f) z = analyticOrderAt (extend f) z := by
  unfold B
  rw [family_order (@point f) inside (BlaschkeZeros.blaschke hf hn) hz, fiberCard hf z hz]
  exact ENat.natCast_toNat (BlaschkeZeros.finiteOrder hf hn z hz)

theorem enumeration (hf : f ∈ Hp p) (hn : f ≠ 0)
    {ι : Type} (e : ι ≃ {i : Occurrence f // point i ≠ 0}) (z : ℂ) (hz : z ∈ disk) :
    B f z = z ^ (analyticOrderAt (extend f) 0).toNat *
      ∏' j, factor (point (e j).val) z := by
  classical
  have h0 : (0 : ℂ) ∈ disk := (mem_disk_iff _).mpr (by simp)
  have hs := BlaschkeZeros.blaschke hf hn
  let fin := finite_fiber (@point f) inside hs h0
  let s := fin.toFinset
  have hm (i : Occurrence f) : i ∈ s ↔ point i = 0 := by simp [s]
  have hc : s.card = (analyticOrderAt (extend f) 0).toNat :=
    (Nat.card_eq_card_finite_toFinset fin).symm.trans (fiberCard hf 0 h0)
  unfold B
  rw [family_split (@point f) inside hs s hz, ← hc]
  congr 1
  · exact Finset.prod_eq_pow_card (fun i hi => by rw [(hm i).mp hi]; simp [factor])
  · let d : ι ≃ {i : Occurrence f // i ∉ s} :=
      e.trans (Equiv.subtypeEquivRight (fun i => (hm i).not.symm))
    exact (d.tprod_eq (fun i => factor (point i.val) z)).symm

end FourVolumeAnalysis.AN04.BlaschkeProduct
