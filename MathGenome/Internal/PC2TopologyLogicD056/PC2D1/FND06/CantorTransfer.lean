import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CantorTransfer
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_04
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Probability.ProductMeasure

namespace PC2D1.FND06.CantorTransfer
open PC2D1.FND05.SequenceTrees Projective Set MeasureTheory Filter
open scoped ENNReal Topology
universe u

theorem borel_copy : Expected.borel_copy.{u} := by
  intro X _ _ _ _ A hA
  obtain ⟨c, hc, _⟩ := C01_02.cantor_embedding X
  let b : Cantor → Baire := fun x i => (x i).toNat
  have hb : Continuous b :=
    continuous_pi fun i => (continuous_of_discreteTopology (f := Bool.toNat)).comp
      (continuous_apply i)
  have hi : Function.Injective b := by
    intro x y h
    funext i
    have e : (x i).toNat = (y i).toNat := congrFun h i
    cases hx : x i <;> cases hy : y i <;> simp_all only [Bool.toNat_true, Bool.toNat_false,
      Nat.one_ne_zero, Nat.zero_ne_one]
  let f := b ∘ c
  have hf : MeasurableEmbedding f :=
    (hb.measurable.comp hc.measurable).measurableEmbedding (hi.comp hc.injective)
  refine ⟨f, hf, hf.measurableSet_range, ?_⟩
  let G : Set (Baire × X) := {p | p.1 = f p.2}
  have hm : MeasurableSet G := measurableSet_eq_fun measurable_fst
    (hf.measurable.comp measurable_snd)
  have hG : sigma 2 G :=
    (D01_01.promotion 1 (A := G) (Or.inl (C02_01.analytic_of_borel hm))).1
  have he : f '' A = Prod.fst '' (G ∩ Prod.snd ⁻¹' A) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(f x,x), ⟨rfl,hx⟩,rfl⟩
    · rintro ⟨⟨z,x⟩, ⟨hz,hx⟩, rfl⟩
      exact ⟨x,hx,Eq.symm hz⟩
  rw [he]
  apply D01_01.sigma_projection
  rw [Set.inter_eq_iInter]
  apply D01_01.sigma_iInter
  intro i
  cases i
  · exact D01_01.sigma_preimage 2 measurable_snd hA
  · exact hG

private noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true

private instance : IsProbabilityMeasure coin := by
  constructor
  simpa [coin, div_eq_mul_inv] using ENNReal.add_halves 1

private theorem coin_mass (b : Bool) : coin {b} = 2⁻¹ := by
  cases b <;> simp [coin]

private noncomputable def fair : Measure Cantor := Measure.infinitePi (fun _ : ℕ => coin)

private instance : IsProbabilityMeasure fair := by unfold fair; infer_instance

private instance : NullSingletonClass fair := by
  constructor
  intro x
  apply le_antisymm _ bot_le
  apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.one_half_lt_one)
  refine Eventually.of_forall fun n => ?_
  have hs : ({x} : Set Cantor) ⊆ Set.pi (↑(Finset.range n) : Set ℕ) (fun i => {x i}) := by
    rintro y (rfl : y = x) i _
    rfl
  apply (measure_mono (μ := fair) hs).trans
  unfold fair
  rw [Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton (x i))]
  simp [coin_mass]

/-- Work in the Cantor parametrization of the copy, so that the transported
probability pulls back to the original fair-coin product measure. -/
theorem transfer : Expected.transfer.{u} := by
  intro X _ _ _ _ A f hf g hg hsub
  choose d hd he using fun x => hsub (mem_range_self x)
  have hcomp : f ∘ d = g := funext he
  have hm : Measurable d := hf.measurable_comp_iff.mp (hcomp.symm ▸ hg.continuous.measurable)
  have hi : Function.Injective d := by
    intro x y h
    apply hg.injective
    rw [← he x, ← he y, h]
  letI : PolishSpace Cantor := (hg.continuous.isClosedEmbedding hg.injective).polishSpace
  obtain ⟨K, hK, hloss, hc⟩ := lusinCompact fair d hm.nullMeasurable 1 zero_lt_one
  have hpos : 0 < fair K := by
    apply pos_of_ne_zero
    intro hz
    rw [measure_compl hK.measurableSet (measure_ne_top _ _), hz, tsub_zero,
      measure_univ] at hloss
    exact lt_irrefl _ hloss
  have hu : ¬ K.Countable := fun h => hpos.ne' (h.measure_zero fair)
  obtain ⟨k, hk, hkc, hki⟩ := hK.isClosed.exists_nat_bool_injection_of_not_countable hu
  have hcont : Continuous (d ∘ k) := hc.comp_continuous hkc fun x => hk (mem_range_self x)
  refine ⟨d ∘ k, (hcont.isClosedEmbedding (hi.comp hki)).isEmbedding, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hd (k x)

end PC2D1.FND06.CantorTransfer
