import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApResidueLaws
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidues
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApPadic
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApCrt
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApSampling

open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal BigOperators

namespace OrdinaryV89.ApResidueLaws

open ApResidueLawsSpec ProfiniteInt

noncomputable section

theorem compactMetrizable : compactMetrizableStatement :=
  ⟨inferInstance, inferInstance⟩

private def allResidues : ProfiniteInt →+* ((q : Modulus) → ZMod q.val) :=
  RingHom.pi fun q => ProfiniteInt.residue q.val

private theorem continuous_allResidues : Continuous allResidues :=
  continuous_pi fun q => continuous_residue q.val

private theorem injective_allResidues : Function.Injective allResidues := by
  intro x y h
  apply ext_of_residue
  intro q hq
  exact congrFun h ⟨q, hq.out⟩

theorem compatibleRing : compatibleRingStatement := by
  let f := allResidues.codRestrict compatibleSystems
    (fun z m n h => residue_compatible m.val n.val h z)
  have he : Function.Bijective f := by
    refine ⟨fun x y h => injective_allResidues (congrArg Subtype.val h), ?_⟩
    intro r
    obtain ⟨z, hz, _⟩ := existsUnique_of_compatible
      (fun q [hq : NeZero q] => r.val ⟨q, hq.out⟩)
      (fun m n hm hn h => r.property ⟨m, hm.out⟩ ⟨n, hn.out⟩ h)
    exact ⟨z, Subtype.ext (funext fun q => hz q.val)⟩
  let e := RingEquiv.ofBijective f he
  have hc : Continuous e := continuous_allResidues.subtype_mk _
  have hi : Continuous e.symm :=
    (hc.isClosedEmbedding e.injective).isEmbedding.continuous_iff.mpr (by
      have hcomp : e ∘ e.symm = id := funext e.apply_symm_apply
      rw [hcomp]
      exact continuous_id)
  exact ⟨e, hc, hi, fun _ _ => rfl⟩

private theorem fiber_subset_of_mem_nhds {x : ProfiniteInt} {U : Set ProfiniteInt}
    (hU : U ∈ 𝓝 x) :
    ∃ q : Modulus, ProfiniteInt.residue q.val ⁻¹' {ProfiniteInt.residue q.val x} ⊆ U := by
  classical
  have hind := (continuous_allResidues.isClosedEmbedding injective_allResidues).isEmbedding.isInducing
  rw [hind.nhds_eq_comap, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_pi] at hV
  simp only [nhds_discrete] at hV
  obtain ⟨I, hI, hIV⟩ := (Filter.hasBasis_pi_pure (allResidues x)).mem_iff.mp hV
  let q : Modulus := ⟨∏ i ∈ hI.toFinset, i.val,
    Finset.prod_ne_zero_iff.mpr fun i _ => i.property⟩
  refine ⟨q, fun y hy => hVU (hIV fun i hi => ?_)⟩
  have hd : i.val ∣ q.val := Finset.dvd_prod_of_mem Subtype.val (hI.mem_toFinset.mpr hi)
  have : NeZero q.val := ⟨q.property⟩
  exact (residue_compatible i.val q.val hd y).symm.trans <|
    (congrArg (ZMod.castHom hd (ZMod i.val)) hy).trans
      (residue_compatible i.val q.val hd x)

private def residueSets : Set (Set ProfiniteInt) :=
  {U | ∃ (q : Modulus) (A : Set (ZMod q.val)), U = ProfiniteInt.residue q.val ⁻¹' A}

private theorem residueSets_basis : IsTopologicalBasis residueSets := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨q, A, rfl⟩
    exact (isOpen_discrete A).preimage (continuous_residue q.val)
  · intro x U hx ho
    obtain ⟨q, hq⟩ := fiber_subset_of_mem_nhds (ho.mem_nhds hx)
    exact ⟨_, ⟨q, {ProfiniteInt.residue q.val x}, rfl⟩, rfl, hq⟩

theorem integerDense : integerDenseStatement := by
  constructor
  · intro a b h
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    exact ApPadic.integerEmbedding p.val (congrFun h p)
  · apply residueSets_basis.dense_iff.mpr
    rintro U ⟨q, A, rfl⟩ ⟨x, hx⟩
    let r := ProfiniteInt.residue q.val x
    let k : ℤ := r.val
    refine ⟨(k : ProfiniteInt), ?_, ⟨k, rfl⟩⟩
    change ProfiniteInt.residue q.val (k : ProfiniteInt) ∈ A
    rwa [map_intCast, show (k : ZMod q.val) = r by
      exact (Int.cast_natCast r.val).trans (ZMod.natCast_zmod_val r)]

private theorem residueSets_pi : IsPiSystem residueSets := by
  rintro _ ⟨m, A, rfl⟩ _ ⟨n, B, rfl⟩ _
  let q : Modulus := ⟨m.val * n.val, mul_ne_zero m.property n.property⟩
  have hm : m.val ∣ q.val := dvd_mul_right _ _
  have hn : n.val ∣ q.val := dvd_mul_left _ _
  refine ⟨q, (ZMod.castHom hm (ZMod m.val)) ⁻¹' A ∩
      (ZMod.castHom hn (ZMod n.val)) ⁻¹' B, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_preimage, residue_compatible]

theorem haarCharacterization : haarCharacterizationStatement := by
  refine ⟨haar_probability, inferInstance, fun μ => ⟨?_, ?_⟩⟩
  · rintro rfl
    exact haar_residue_mass
  · intro h
    have h1 := h 1 0
    have hu : μ univ = 1 := by
      simpa only [show {z : ProfiniteInt | ProfiniteInt.residue 1 z = 0} = univ from
        Set.eq_univ_of_forall fun z => one_divides z, Nat.cast_one, inv_one] using h1
    let : IsProbabilityMeasure μ := ⟨hu⟩
    apply ext_of_generate_finite residueSets
      (BorelSpace.measurable_eq.trans residueSets_basis.borel_eq_generateFrom)
      residueSets_pi _ (by simp)
    rintro _ ⟨q, A, rfl⟩
    have hmap : μ.map (ProfiniteInt.residue q.val) = haar.map (ProfiniteInt.residue q.val) := by
      apply Measure.ext_of_singleton
      intro r
      rw [Measure.map_apply (continuous_residue q.val).measurable (measurableSet_singleton r),
        Measure.map_apply (continuous_residue q.val).measurable (measurableSet_singleton r)]
      exact (h q.val r).trans (haar_residue_mass q.val r).symm
    have hA : MeasurableSet A := (isOpen_discrete A).measurableSet
    rw [← Measure.map_apply (continuous_residue q.val).measurable hA, hmap,
      Measure.map_apply (continuous_residue q.val).measurable hA]

private theorem residue_map_singleton (q : ℕ) [NeZero q] (r : ZMod q) :
    (haar.map (ProfiniteInt.residue q)) {r} = (q : ℝ≥0∞)⁻¹ := by
  rw [Measure.map_apply (continuous_residue q).measurable (measurableSet_singleton r)]
  exact haar_residue_mass q r

theorem coprimeResidues : coprimeResiduesStatement := by
  classical
  intro ι _ m hm hcop
  let M := ∏ i, m i
  let : NeZero M := ⟨Finset.prod_ne_zero_iff.mpr fun i _ => NeZero.ne (m i)⟩
  obtain ⟨e, he, _⟩ := ApCrt.coprimeCoordinates m (fun i => Nat.pos_of_ne_zero (NeZero.ne (m i))) hcop
  have hreduce (i : ι) (z : ProfiniteInt) :
      e (ProfiniteInt.residue M z) i = ProfiniteInt.residue (m i) z := by
    have hd : m i ∣ M := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    have hc (r : ZMod M) : e r i = ZMod.castHom hd (ZMod (m i)) r := by
      let k : ℤ := r.val
      have hk : (k : ZMod M) = r :=
        (Int.cast_natCast r.val).trans (ZMod.natCast_zmod_val r)
      rw [← hk, he, map_intCast]
    rw [hc, residue_compatible]
  have hm' (i : ι) : Measurable (ProfiniteInt.residue (m i)) :=
    (continuous_residue (m i)).measurable
  refine ⟨(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm' i).aemeasurable)).mpr ?_,
    fun i => residue_map_singleton (m i)⟩
  apply Measure.ext_of_singleton
  intro r
  have hpre : (fun z (i : ι) => ProfiniteInt.residue (m i) z) ⁻¹' {r} =
      ProfiniteInt.residue M ⁻¹' {e.symm r} := by
    ext z
    change (fun i => ProfiniteInt.residue (m i) z) = r ↔ ProfiniteInt.residue M z = e.symm r
    rw [show (fun i => ProfiniteInt.residue (m i) z) = e (ProfiniteInt.residue M z) from
      funext (fun i => (hreduce i z).symm)]
    exact e.toEquiv.eq_symm_apply.symm
  rw [Measure.map_apply (Measurable.of_eval hm') (measurableSet_singleton r), hpre,
    Measure.pi_singleton]
  change haar {z | ProfiniteInt.residue M z = e.symm r} = _
  rw [haar_residue_mass M]
  simp_rw [residue_map_singleton]
  rw [show (M : ℝ≥0∞) = ∏ i, (m i : ℝ≥0∞) by exact Nat.cast_prod _ _]
  exact ENNReal.prod_inv_distrib (fun _ _ j _ _ => Or.inr (ENNReal.natCast_ne_top (m j)))

theorem coordinateLaws : coordinateLawsStatement := by
  exact ⟨iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id),
    Measure.infinitePi_map_eval _⟩

theorem digitSampling : digitSamplingStatement := by
  classical
  let μ := Specs.OrdinaryV89.ApSampling.unitLaw
  have hs := ApSampling.independentPrimeDigits
  change ∃ X : (i : Nat.Primes × ℕ) → ℝ → Fin i.1.val,
    (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧
    ∀ i (a : Fin i.1.val), (μ.map (X i)) {a} = ENNReal.ofReal (1 / (i.1.val : ℝ)) at hs
  obtain ⟨X, hm, hi, hu⟩ := hs
  choose e he hl using fun p : Nat.Primes => ApPadic.digitLawHaar p.val
  have hmass (i : Nat.Primes × ℕ) (a : Fin i.1.val) :
      (μ.map (X i)) {a} = (i.1.val : ℝ≥0∞)⁻¹ := by
    rw [hu, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr i.1.property.pos)]
    simp
  let ν (p : Nat.Primes) : Measure (Fin p.val) := uniformOn univ
  have hν (p : Nat.Primes) : IsProbabilityMeasure (ν p) := by
    let : NeZero p.val := ⟨p.property.ne_zero⟩
    change IsProbabilityMeasure (uniformOn (univ : Set (Fin p.val)))
    infer_instance
  have hmap (p : Nat.Primes) (n : ℕ) : μ.map (X (p, n)) = ν p := by
    apply Measure.ext_of_singleton
    intro a
    rw [hmass]
    let : NeZero p.val := ⟨p.property.ne_zero⟩
    simp [ν, uniformOn_univ]
  let Y (i : Σ _ : Nat.Primes, ℕ) : ℝ → Fin i.1.val := X (i.1, i.2)
  have hiY : iIndepFun Y μ := hi.precomp (Equiv.sigmaEquivProd Nat.Primes ℕ).injective
  have hY : μ.map (fun x i => Y i x) = Measure.infinitePi (fun i => ν i.1) :=
    (hiY.map_fun_eq_infinitePi_map (fun i => hm (i.1, i.2))).trans
      (congrArg Measure.infinitePi (funext fun i => hmap i.1 i.2))
  let c := MeasurableEquiv.piCurry (fun (p : Nat.Primes) (_ : ℕ) => Fin p.val)
  have hcurried : μ.map (fun x p n => X (p, n) x) =
      Measure.infinitePi (fun p : Nat.Primes => ApPadicSpec.digitLaw p.val) := by
    change μ.map (c ∘ fun x i => Y i x) = _
    rw [← Measure.map_map c.measurable (Measurable.of_eval fun i => hm (i.1, i.2)),
      hY, Measure.infinitePi_map_piCurry (fun p _ => ν p)]
    rfl
  let d : ℝ → (p : Nat.Primes) → ℕ → Fin p.val := fun x p n => X (p, n) x
  have hd : Measurable d := Measurable.of_eval fun p =>
    Measurable.of_eval fun n => hm (p, n)
  let g : ((p : Nat.Primes) → ℕ → Fin p.val) → ProfiniteInt := fun w p => e p (w p)
  have hg : Measurable g := Measurable.of_eval fun p => (e p).measurable.comp (measurable_pi_apply p)
  refine ⟨X, e, hm, hi, hmass, he, ⟨hg.comp hd, ?_⟩⟩
  change μ.map (g ∘ d) = haar
  rw [← Measure.map_map hg hd, hcurried]
  have (p : Nat.Primes) : IsProbabilityMeasure (ApPadicSpec.digitLaw p.val) := by
    change IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => ν p)
    infer_instance
  rw [Measure.infinitePi_map_pi _ (f := fun p => e p) fun p => (e p).measurable]
  exact congrArg Measure.infinitePi (funext hl)

theorem localInvariance : localInvarianceStatement := by
  intro p hp t u
  let μ := LocalUniformity.Compatible.haar p
  refine ⟨⟨(continuous_const.add continuous_id).measurable, ApPadic.haarTranslation p t⟩, ?_⟩
  have hf : Measurable (fun z : ℤ_[p] => (u : ℤ_[p]) * z) :=
    (continuous_const.mul continuous_id).measurable
  refine ⟨hf, ApPadic.haarUnique p _ fun a r => ?_⟩
  let R := LocalUniformity.Compatible.residue p a
  let v := Units.map R.toMonoidHom u
  have hm : MeasurableSet (R ⁻¹' {r}) :=
    (measurableSet_singleton r).preimage
      (LocalUniformity.Compatible.Results.residue_continuous p a).measurable
  rw [Measure.map_apply hf hm]
  have hpre : (fun z : ℤ_[p] => (u : ℤ_[p]) * z) ⁻¹' (R ⁻¹' {r}) =
      R ⁻¹' {(↑v⁻¹ : ZMod (p ^ a)) * r} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, map_mul]
    exact v.eq_inv_mul_iff_mul_eq.symm
  rw [hpre]
  exact ApPadic.cylinderMass p a _

private theorem productInvariance {ι : Type} (p : ι → Nat.Primes)
    (t : (i : ι) → PrimeIntegers (p i)) (u : ((i : ι) → PrimeIntegers (p i))ˣ) :
    let μ := Measure.infinitePi fun i => LocalUniformity.Compatible.haar (p i).val
    MeasurePreserving (fun z => t + z) μ μ ∧
    MeasurePreserving (fun z => (u : (i : ι) → PrimeIntegers (p i)) * z) μ μ := by
  let ν (i : ι) := LocalUniformity.Compatible.haar (p i).val
  let f (i : ι) (x : PrimeIntegers (p i)) := t i + x
  let g (i : ι) (x : PrimeIntegers (p i)) := (u : (i : ι) → PrimeIntegers (p i)) i * x
  have h (i : ι) := localInvariance (p i).val (t i) (Units.map (Pi.evalRingHom _ i).toMonoidHom u)
  have hf (i : ι) : MeasurePreserving (f i) (ν i) (ν i) := (h i).1
  have hg (i : ι) : MeasurePreserving (g i) (ν i) (ν i) := (h i).2
  exact ⟨⟨Measurable.of_eval fun i => (hf i).measurable.comp (measurable_pi_apply i),
    (Measure.infinitePi_map_pi ν fun i => (hf i).measurable).trans
      (congrArg Measure.infinitePi (funext fun i => (hf i).map_eq))⟩,
    ⟨Measurable.of_eval fun i => (hg i).measurable.comp (measurable_pi_apply i),
    (Measure.infinitePi_map_pi ν fun i => (hg i).measurable).trans
      (congrArg Measure.infinitePi (funext fun i => (hg i).map_eq))⟩⟩

theorem profiniteInvariance : profiniteInvarianceStatement :=
  fun t u => productInvariance id t u

theorem retainedInvariance : retainedInvarianceStatement := by
  intro S t u
  have h := productInvariance (Subtype.val : S → Nat.Primes) t u
  refine ⟨⟨Measurable.of_eval fun p => measurable_pi_apply p.val,
    Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective⟩, h.1, h.2, ?_⟩
  intro k hk
  have hu : IsUnit (k : RetainedIntegers S) :=
    Pi.isUnit_iff.mpr fun p => by
      change IsUnit (k : PrimeIntegers p.val)
      by_contra h
      exact hk p (PadicInt.norm_intCast_lt_one_iff.mp (PadicInt.not_isUnit_iff.mp h))
  obtain ⟨v, hv⟩ := hu
  rw [← hv]
  exact (productInvariance (Subtype.val : S → Nat.Primes) t v).2

end
end OrdinaryV89.ApResidueLaws
