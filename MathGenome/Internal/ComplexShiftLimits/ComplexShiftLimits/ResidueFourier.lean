import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueFourier
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueHaar
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Metrizable.Basic

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexInnerProductSpace

namespace ComplexShiftLimits.ResidueFourier

open ResidueSpec ResidueFourierSpec
open OrdinaryV89.ProfiniteInt (continuous_residue residue_compatible residue_at_prime_power
  haar_residue_mass crt crt_apply primeIndex primePower_dvd residue_primePower)

noncomputable section

private theorem project_surjective (d : Depth) : Function.Surjective (project d) :=
  fun z => by
    obtain ⟨x, hx⟩ := z.property
    exact ⟨x, Subtype.ext hx⟩

private theorem continuous_project (d : Depth) : Continuous (project d) :=
  (continuous_pi fun q : Modulus d => continuous_residue q.val).subtype_mk _

private theorem continuous_finiteResidue {d : Depth} (q : Modulus d) :
    Continuous (finiteResidue q) :=
  (continuous_apply q).comp continuous_subtype_val

private theorem project_quotient (d : Depth) : IsQuotientMap (project d) :=
  IsQuotientMap.of_surjective_continuous (project_surjective d) (continuous_project d)

instance (d : Depth) : CompactSpace (Residues d) :=
  ⟨by rw [← (project_surjective d).range_eq]; exact isCompact_range (continuous_project d)⟩

instance (d : Depth) : IsProbabilityMeasure (haar d) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_project d).measurable.aemeasurable).2
    inferInstance

instance (d : Depth) : (haar d).IsAddHaarMeasure :=
  Measure.isAddHaarMeasure_map residueHaar (project d) (continuous_project d)
    (project_surjective d) (by rw [Filter.cocompact_eq_bot]; exact Filter.tendsto_bot)

private theorem finiteResidue_surjective {d : Depth} (q : Modulus d) :
    Function.Surjective (finiteResidue q) := by
  intro a
  refine ⟨project d (a.val : ProfiniteInt), ?_⟩
  change residue q.val (a.val : ProfiniteInt) = _
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem finiteResidueLaws : finiteResidueLawsStatement := by
  intro d q
  refine ⟨finiteResidue_surjective q, fun a => ?_⟩
  rw [haar, Measure.map_map (continuous_finiteResidue q).measurable
    (continuous_project d).measurable]
  change (residueHaar.map (residue q.val)) {a} = _
  rw [Measure.map_apply (continuous_residue q.val).measurable (measurableSet_singleton a)]
  exact haar_residue_mass q.val a

private def oneModulus (d : Depth) : Modulus d := ⟨1, by simp⟩

private def lcmModulus {d : Depth} (a b : Modulus d) : Modulus d :=
  ⟨a.val.lcm b.val, Nat.lcm_ne_zero a.property.1 b.property.1, fun p e he => by
    rw [Nat.factorization_lcm a.property.1 b.property.1]
    exact sup_le (a.property.2 p e he) (b.property.2 p e he)⟩

private theorem commonModulus {d : Depth} (s : Finset (Modulus d)) :
    ∃ q : Modulus d, ∀ r ∈ s, r.val ∣ q.val := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨oneModulus d, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨lcmModulus a q, fun r hr => ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact Nat.dvd_lcm_left ..
    · exact (hq _ hr).trans (Nat.dvd_lcm_right ..)

private theorem finiteResidue_compatible {d : Depth} {r q : Modulus d}
    (h : r.val ∣ q.val) (z : Residues d) :
    ZMod.castHom h (ZMod r.val) (finiteResidue q z) = finiteResidue r z := by
  obtain ⟨x, rfl⟩ := project_surjective d z
  exact residue_compatible r.val q.val h x

private theorem cylinder_nhds {d : Depth} {z : Residues d} {U : Set (Residues d)}
    (hU : U ∈ 𝓝 z) :
    ∃ q : Modulus d, ∀ x, finiteResidue q x = finiteResidue q z → x ∈ U := by
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).1 hU
  rw [nhds_pi] at hV
  obtain ⟨s, t, ht, htV⟩ := Filter.mem_pi'.mp hV
  obtain ⟨q, hq⟩ := commonModulus s
  refine ⟨q, fun x hx => hVU (htV (fun r hr => ?_))⟩
  change finiteResidue r x ∈ t r
  rw [← finiteResidue_compatible (hq r hr) x, hx, finiteResidue_compatible (hq r hr)]
  exact mem_of_mem_nhds (ht r)

private theorem circle_eq_one_of_small_powers (z : Circle)
    (h : ∀ n : ℕ, z ^ n ∈ Circle.centeredArc (Real.pi / 2)) : z = 1 := by
  have hp := Real.pi_pos
  have hs : ∀ k : ℕ, ∀ n : ℕ,
      z ^ n ∈ Circle.centeredArc (Real.pi * (1 / 2 : ℝ) ^ (k + 1)) := by
    intro k
    induction k with
    | zero => simpa [div_eq_mul_inv] using h
    | succ k ih =>
      intro n
      have hle : Real.pi * (1 / 2 : ℝ) ^ (k + 1) ≤ Real.pi :=
        mul_le_of_le_one_right hp.le (pow_le_one₀ (by norm_num) (by norm_num))
      have hh := Circle.mem_centeredArc_div (n := 2) hle (h n)
        (by rw [← pow_mul]; exact ih (n * 2))
      simpa only [Nat.cast_ofNat, pow_succ, ← mul_assoc, div_eq_mul_inv, one_div, mul_one] using hh
  have ha : |Complex.arg (z : ℂ)| = 0 := by
    by_contra hne
    have hpos : 0 < |Complex.arg (z : ℂ)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hpos hp) (by norm_num : (1 / 2 : ℝ) < 1)
    have hle : Real.pi * (1 / 2 : ℝ) ^ (k + 1) ≤ Real.pi :=
      mul_le_of_le_one_right hp.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hc := (Circle.mem_centeredArc hle).1 (hs k 1)
    rw [pow_one] at hc
    have hk' : Real.pi * (1 / 2 : ℝ) ^ k < |Complex.arg (z : ℂ)| := by
      rw [mul_comm]
      exact (lt_div_iff₀ hp).mp hk
    rw [pow_succ, ← mul_assoc] at hc
    linarith
  rw [← Circle.exp_arg z, abs_eq_zero.mp ha, Circle.exp_zero]

private theorem arc_mem_nhds : Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (1 : Circle) := by
  have hc : ContinuousAt (fun z : Circle => Complex.arg (z : ℂ)) 1 :=
    (Complex.continuousAt_arg (x := ((1 : Circle) : ℂ)) (by simp)).comp
      continuous_subtype_val.continuousAt
  have h := hc.abs (Iio_mem_nhds (show |Complex.arg ((1 : Circle) : ℂ)| < Real.pi / 2 by
    simp [Real.pi_pos]))
  change (fun z : Circle => |Complex.arg (z : ℂ)|) ⁻¹' Iio (Real.pi / 2) ∈ 𝓝 _ at h
  convert h using 1
  ext z
  exact Circle.mem_centeredArc (by linarith [Real.pi_pos])

theorem characterFactor : characterFactorStatement := by
  intro d χ
  have hu : {x | χ.val x ∈ Circle.centeredArc (Real.pi / 2)} ∈ 𝓝 (0 : Residues d) := by
    apply χ.property.continuousAt
    simpa only [AddChar.map_zero_eq_one] using arc_mem_nhds
  obtain ⟨q, hq⟩ := cylinder_nhds hu
  have hk (x : Residues d) (hx : finiteResidue q x = 0) : χ.val x = 1 := by
    apply circle_eq_one_of_small_powers
    intro n
    rw [← AddChar.map_nsmul_eq_pow]
    exact hq _ (by rw [map_nsmul, hx, nsmul_zero, map_zero])
  have hsame (x y : Residues d) (h : finiteResidue q x = finiteResidue q y) :
      χ.val x = χ.val y := by
    have hs := hk (x - y) (by rw [map_sub, h, sub_self])
    rwa [AddChar.map_sub_eq_div, div_eq_one] at hs
  choose g hg using finiteResidue_surjective q
  let ψ : AddChar (ZMod q.val) Circle :=
    { toFun := fun a => χ.val (g a)
      map_zero_eq_one' := (hsame _ 0 (by rw [hg, map_zero])).trans χ.val.map_zero_eq_one
      map_add_eq_mul' := fun a b => (hsame _ (g a + g b) (by rw [hg, map_add, hg, hg])).trans
        (χ.val.map_add_eq_mul _ _) }
  exact ⟨q, ψ, DFunLike.ext _ _ fun x => hsame _ _ (hg _).symm⟩

theorem characterOrder : characterOrderStatement := by
  intro d χ
  obtain ⟨q, ψ, hψ⟩ := characterFactor d χ
  refine ⟨q.val, Nat.pos_of_ne_zero q.property.1, fun x => ?_⟩
  rw [hψ, AddChar.compAddMonoidHom_apply, ← AddChar.map_nsmul_eq_pow]
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]

theorem multiplier : multiplierStatement := by
  intro d
  have hd : DenseRange (fun n : ℤ => n • allOnes d) := by
    convert ((project_surjective d).denseRange.comp ResidueHaar.integerDense.2
      (continuous_project d)) using 1
    funext n
    change n • project d (diagonal 1) = project d (diagonal n)
    rw [← map_zsmul]
    congr 1
    change n • (1 : ProfiniteInt) = (n : ProfiniteInt)
    exact zsmul_one n
  refine ⟨hd, fun χ x => by rw [AddChar.map_add_eq_mul, mul_comm], fun χ ψ h => ?_⟩
  change χ.val (allOnes d) = ψ.val (allOnes d) at h
  apply Subtype.ext
  apply DFunLike.ext
  intro x
  have hc : IsClosed {x | χ.val x = ψ.val x} := isClosed_eq χ.property ψ.property
  have hr : range (fun n : ℤ => n • allOnes d) ⊆ {x | χ.val x = ψ.val x} := by
    rintro _ ⟨n, rfl⟩
    change χ.val (n • allOnes d) = ψ.val (n • allOnes d)
    rw [AddChar.map_zsmul_eq_zpow, AddChar.map_zsmul_eq_zpow, h]
  exact closure_minimal hr hc (hd x)


private def localVector (d : Depth) : ProfiniteInt →+ (∀ p, LocalFactor p (d p)) where
  toFun z p := localProject p (d p) (z p)
  map_zero' := funext fun p => by
    change localProject p (d p) 0 = 0
    generalize d p = e
    cases e <;> simp [localProject]
  map_add' x y := funext fun p => by
    change localProject p (d p) (x p + y p) = _ + _
    show localProject p (d p) (x p + y p) =
      localProject p (d p) (x p) + localProject p (d p) (y p)
    generalize d p = e
    cases e <;> simp [localProject]

private instance (p : Nat.Primes) (e : Option ℕ) : T2Space (LocalFactor p e) := by
  cases e <;> unfold LocalFactor <;> infer_instance

private theorem continuous_localProject (p : Nat.Primes) (e : Option ℕ) :
    Continuous (localProject p e) := by
  cases e with
  | none => exact continuous_id
  | some k => exact LocalUniformity.Compatible.Results.residue_continuous p.val k

private theorem localProject_surjective (p : Nat.Primes) (e : Option ℕ) :
    Function.Surjective (localProject p e) := by
  cases e with
  | none => exact Function.surjective_id
  | some k => exact LocalUniformity.Compatible.Results.residueSurjective p.val k

private def primeModulus {d : Depth} (p : Nat.Primes) (a : ℕ)
    (ha : ∀ e ∈ d p, a ≤ e) : Modulus d :=
  ⟨p.val ^ a, pow_ne_zero _ p.property.ne_zero, fun r e he => by
    rw [p.property.factorization_pow, Finsupp.single_apply]
    split_ifs with h
    · have hp : p = r := Subtype.ext h
      subst r
      exact ha e he
    · exact Nat.zero_le _⟩

private theorem project_eq_iff_localVector_eq (d : Depth) (x y : ProfiniteInt) :
    project d x = project d y ↔ localVector d x = localVector d y := by
  constructor
  · intro h
    have hr (q : Modulus d) : residue q.val x = residue q.val y :=
      congrArg (finiteResidue q) h
    funext p
    have hlocal (a : ℕ) (ha : ∀ e ∈ d p, a ≤ e) :
        LocalUniformity.Compatible.residue p.val a (x p) =
          LocalUniformity.Compatible.residue p.val a (y p) := by
      have hh := hr (primeModulus p a ha)
      change residue (p.val ^ a) x = residue (p.val ^ a) y at hh
      simpa only [residue_at_prime_power] using hh
    change localProject p (d p) (x p) = localProject p (d p) (y p)
    cases hp : d p with
    | none =>
      change x p = y p
      exact PadicInt.ext_of_toZModPow.mp (fun a => hlocal a (by simp [hp]))
    | some k =>
      exact hlocal k (by simp [hp])
  · intro h
    apply Subtype.ext
    funext q
    change residue q.val x = residue q.val y
    apply (crt q.val).injective
    funext j
    rw [crt_apply, crt_apply, residue_primePower, residue_primePower]
    let p := primeIndex j
    have hp := congrFun h p
    change localProject p (d p) (x p) = localProject p (d p) (y p) at hp
    change LocalUniformity.Compatible.residue p.val (q.val.factorization p.val) (x p) =
      LocalUniformity.Compatible.residue p.val (q.val.factorization p.val) (y p)
    cases hdp : d p with
    | none =>
      rw [hdp] at hp
      exact congrArg (LocalUniformity.Compatible.residue p.val _) hp
    | some k =>
      have hle := q.property.2 p k (by simp [hdp])
      rw [hdp] at hp
      change PadicInt.toZModPow k (x p) = PadicInt.toZModPow k (y p) at hp
      change PadicInt.toZModPow _ (x p) = PadicInt.toZModPow _ (y p)
      rw [← PadicInt.cast_toZModPow _ k hle, ← PadicInt.cast_toZModPow _ k hle, hp]

private theorem equivOfProjection (d : Depth) {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [T2Space G] (a : ProfiniteInt →+ G)
    (ha : Continuous a) (hs : Function.Surjective a)
    (he : ∀ x y, project d x = project d y ↔ a x = a y) :
    ∃ e : Residues d ≃+ G,
      Continuous e ∧ Continuous e.symm ∧ ∀ z : ProfiniteInt, e (project d z) = a z := by
  choose lift hlift using project_surjective d
  let f : Residues d →+ G :=
    { toFun z := a (lift z)
      map_zero' := by
        rw [← a.map_zero]
        exact (he _ _).mp (by simp [hlift])
      map_add' x y := by
        rw [← a.map_add]
        apply (he _ _).mp
        rw [hlift, map_add, hlift, hlift] }
  have hf (x : ProfiniteInt) : f (project d x) = a x :=
    (he _ _).mp (hlift _)
  have hb : Function.Bijective f := by
    constructor
    · intro x y hab
      have heq := (he (lift x) (lift y)).mpr hab
      rwa [hlift, hlift] at heq
    · intro y
      obtain ⟨x, hx⟩ := hs y
      exact ⟨project d x, (hf x).trans hx⟩
  let e := AddEquiv.ofBijective f hb
  have hc : Continuous e := by
    apply (project_quotient d).continuous_iff.mpr
    have heq : (e : Residues d → _) ∘ project d = a := funext hf
    rwa [heq]
  refine ⟨e, hc, ?_, hf⟩
  apply (IsQuotientMap.of_surjective_continuous e.surjective hc).continuous_iff.mpr
  have heq : (e.symm : _ → Residues d) ∘ e = id := funext e.symm_apply_apply
  rw [heq]
  exact continuous_id

theorem productModel : productModelStatement := by
  intro d
  refine equivOfProjection d (localVector d) ?_ ?_ (project_eq_iff_localVector_eq d)
  · exact continuous_pi fun p => (continuous_localProject p (d p)).comp (continuous_apply p)
  · intro y
    choose x hx using fun p => localProject_surjective p (d p) (y p)
    exact ⟨x, funext hx⟩

theorem profiniteModel : profiniteModelStatement := by
  obtain ⟨e, he, hs, h⟩ := productModel (fun _ => none)
  have hp (z : ProfiniteInt) : e (project (fun _ => none) z) = z := h z
  refine ⟨e, he, hs, ⟨he.measurable, ?_⟩, hp⟩
  rw [haar, Measure.map_map he.measurable (continuous_project _).measurable]
  have heq : (e : Residues (fun _ => none) → ProfiniteInt) ∘ project _ = id := funext hp
  rw [heq, Measure.map_id]

theorem primeModel : primeModelStatement := by
  intro p
  let a : ProfiniteInt →+ OrdinaryV89.PrimeIntegers p :=
    { toFun z := z p
      map_zero' := rfl
      map_add' _ _ := rfl }
  have he (x y : ProfiniteInt) : project (singleDepth p) x = project (singleDepth p) y ↔
      a x = a y := by
    rw [project_eq_iff_localVector_eq]
    constructor
    · intro h
      have hₚ := congrFun h p
      change localProject p (singleDepth p p) (x p) = localProject p (singleDepth p p) (y p) at hₚ
      rw [show singleDepth p p = none by simp [singleDepth]] at hₚ
      exact hₚ
    · intro h
      funext q
      change localProject q (singleDepth p q) (x q) = localProject q (singleDepth p q) (y q)
      by_cases hq : q = p
      · subst q
        rw [show singleDepth p p = none by simp [singleDepth]]
        exact h
      · rw [show singleDepth p q = some 0 by simp [singleDepth, hq]]
        exact Subsingleton.elim (α := ZMod 1) _ _
  have hs : Function.Surjective a := by
    intro u
    refine ⟨Function.update 0 p u, ?_⟩
    exact Function.update_self p u 0
  obtain ⟨e, hc, hi, hp⟩ := equivOfProjection (singleDepth p) a (continuous_apply p) hs he
  refine ⟨e, hc, hi, ⟨hc.measurable, ?_⟩, hp⟩
  rw [haar, Measure.map_map hc.measurable (continuous_project _).measurable]
  have heq : (e : Residues (singleDepth p) → OrdinaryV89.PrimeIntegers p) ∘ project _ =
      fun z : ProfiniteInt => z p := funext hp
  rw [heq]
  exact ResidueHaar.coordinateLaws.2 p

private lemma circle_coe_inv (z : Circle) :
    ((z⁻¹ : Circle) : ℂ) = star (z : ℂ) := Circle.coe_inv_eq_conj z

theorem finiteOrthogonality : finiteOrthogonalityStatement := by
  classical
  intro q _ ψ χ
  let ψ' := AddChar.circleEquivComplex ψ
  let χ' := AddChar.circleEquivComplex χ
  have h : χ' * ψ'⁻¹ = 0 ↔ ψ = χ := by
    rw [← AddChar.one_eq_zero, mul_inv_eq_one]
    exact AddChar.circleEquivComplex.injective.eq_iff.trans eq_comm
  have hs := AddChar.sum_eq_ite (χ' * ψ'⁻¹)
  rw [if_congr h rfl rfl, ZMod.card] at hs
  rw [← hs]
  refine Finset.sum_congr rfl fun a _ => ?_
  change star (ψ a : ℂ) * (χ a : ℂ) = (χ a : ℂ) * ((ψ (-a) : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv, circle_coe_inv, mul_comm]


private theorem measurable_fiber {d : Depth} (q : Modulus d) (a : ZMod q.val) :
    MeasurableSet (finiteResidue q ⁻¹' {a}) :=
  (continuous_finiteResidue q).measurable (measurableSet_singleton a)

private theorem fiber_mass {d : Depth} (q : Modulus d) (a : ZMod q.val) :
    haar d (finiteResidue q ⁻¹' {a}) = (q.val : ℝ≥0∞)⁻¹ := by
  rw [← Measure.map_apply (continuous_finiteResidue q).measurable (measurableSet_singleton a)]
  exact (finiteResidueLaws d q).2 a

private theorem fiber_real_pos {d : Depth} (q : Modulus d) (a : ZMod q.val) :
    0 < (haar d).real (finiteResidue q ⁻¹' {a}) := by
  rw [measureReal_def, fiber_mass, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero q.property.1))

private theorem continuous_cylinder_approx {d : Depth} (F : C(Residues d, ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : Modulus d) (g : ZMod q.val → ℂ), ∀ x, ‖F x - g (finiteResidue q x)‖ < ε := by
  classical
  have hex (x : Residues d) : ∃ q : Modulus d, ∀ y,
      finiteResidue q y = finiteResidue q x → dist (F y) (F x) < ε / 2 :=
    cylinder_nhds (F.continuous.continuousAt (Metric.ball_mem_nhds _ (by positivity)))
  choose r hr using hex
  let U (x : Residues d) := finiteResidue (r x) ⁻¹' {finiteResidue (r x) x}
  have hu (x : Residues d) : U x ∈ 𝓝 x :=
    ((isOpen_discrete _).preimage (continuous_finiteResidue (r x))).mem_nhds rfl
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover U hu
  obtain ⟨q, hq⟩ := commonModulus (s.image r)
  have hdiam (x y : Residues d) (hxy : finiteResidue q x = finiteResidue q y) :
      dist (F x) (F y) < ε := by
    have hx : x ∈ ⋃ z ∈ s, U z := by rw [hs]; trivial
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx
    have hdiv := hq (r z) (Finset.mem_image_of_mem r hz)
    have he : finiteResidue (r z) x = finiteResidue (r z) y := by
      rw [← finiteResidue_compatible hdiv x, hxy, finiteResidue_compatible hdiv]
    have h1 := hr z x hxz
    have h2 := hr z y (he.symm.trans hxz)
    have htri := dist_triangle (F x) (F z) (F y)
    rw [dist_comm (F z) (F y)] at htri
    linarith
  choose lift hlift using finiteResidue_surjective q
  refine ⟨q, F ∘ lift, fun x => ?_⟩
  simpa only [dist_eq_norm, Function.comp_apply] using hdiam x _ (hlift _).symm

private theorem finiteResidue_smul_average {d : Depth} (q : Modulus d)
    (f : ZMod q.val → ℂ) :
    (∫ z, f (finiteResidue q z) ∂haar d) = (q.val : ℂ)⁻¹ * ∑ a, f a := by
  have hf : Measurable f := Measurable.of_discrete
  let ν := (haar d).map (finiteResidue q)
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (continuous_finiteResidue q).measurable.aemeasurable).2
      inferInstance
  have hi : Integrable f ν := Integrable.of_finite
  rw [← integral_map (continuous_finiteResidue q).measurable.aemeasurable
    hf.aestronglyMeasurable, integral_fintype hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change ν.real {a} • f a = _
  rw [measureReal_def, (finiteResidueLaws d q).2 a, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp

private def finiteCharacter {d : Depth} (q : Modulus d)
    (ψ : AddChar (ZMod q.val) Circle) : Character d :=
  ⟨ψ.compAddMonoidHom (finiteResidue q),
    (continuous_of_discreteTopology : Continuous (ψ : ZMod q.val → Circle)).comp
      (continuous_finiteResidue q)⟩

private theorem countable_character (d : Depth) : Countable (Character d) := by
  have : Countable (Modulus d) := inferInstanceAs (Countable {q : ℕ // _})
  have (q : Modulus d) : Finite (AddChar (ZMod q.val) Circle) :=
    Finite.of_injective _ AddChar.circleEquivComplex.injective
  let f : (Σ q : Modulus d, AddChar (ZMod q.val) Circle) → Character d :=
    fun a => finiteCharacter a.1 a.2
  apply Function.Surjective.countable (f := f)
  intro χ
  obtain ⟨q, ψ, h⟩ := characterFactor d χ
  exact ⟨⟨q, ψ⟩, Subtype.ext h.symm⟩

private def characterTest {d : Depth} (χ : Character d) : C(Residues d, ℂ) :=
  ⟨fun x => (χ.val x : ℂ), continuous_subtype_val.comp χ.property⟩

private def characterVector {d : Depth} (χ : Character d) : Lp ℂ 2 (haar d) :=
  ContinuousMap.toLp 2 (haar d) ℂ (characterTest χ)

private theorem characterVector_ae {d : Depth} (χ : Character d) :
    (characterVector χ : Residues d → ℂ) =ᵐ[haar d] fun x => (χ.val x : ℂ) :=
  ContinuousMap.coeFn_toLp (𝕜 := ℂ) (haar d) (characterTest χ)

private theorem orthonormal_characterVector (d : Depth) :
    Orthonormal ℂ (characterVector (d := d)) := by
  classical
  rw [orthonormal_iff_ite]
  intro χ ξ
  obtain ⟨q₀, ψ₀, hχ⟩ := characterFactor d χ
  obtain ⟨q₁, ψ₁, hξ⟩ := characterFactor d ξ
  let q := lcmModulus q₀ q₁
  have h0 : q₀.val ∣ q.val := Nat.dvd_lcm_left ..
  have h1 : q₁.val ∣ q.val := Nat.dvd_lcm_right ..
  let a := ψ₀.compAddMonoidHom (ZMod.castHom h0 (ZMod q₀.val)).toAddMonoidHom
  let b := ψ₁.compAddMonoidHom (ZMod.castHom h1 (ZMod q₁.val)).toAddMonoidHom
  have ha : χ = finiteCharacter q a := by
    apply Subtype.ext
    rw [hχ]
    apply DFunLike.ext
    intro x
    change ψ₀ (finiteResidue q₀ x) = ψ₀ (ZMod.castHom h0 _ (finiteResidue q x))
    rw [finiteResidue_compatible h0]
  have hb : ξ = finiteCharacter q b := by
    apply Subtype.ext
    rw [hξ]
    apply DFunLike.ext
    intro x
    change ψ₁ (finiteResidue q₁ x) = ψ₁ (ZMod.castHom h1 _ (finiteResidue q x))
    rw [finiteResidue_compatible h1]
  have he : a = b ↔ χ = ξ := by
    rw [ha, hb, Subtype.ext_iff]
    exact (AddChar.compAddMonoidHom_injective_left (M := Circle)
      (finiteResidue q) (finiteResidue_surjective q)).eq_iff.symm
  rw [L2.inner_def]
  calc
    _ = ∫ x, star (a (finiteResidue q x) : ℂ) * (b (finiteResidue q x) : ℂ) ∂haar d := by
      apply integral_congr_ae
      filter_upwards [characterVector_ae χ, characterVector_ae ξ] with x hxa hxb
      rw [hxa, hxb, ha, hb, RCLike.inner_apply']
      rfl
    _ = _ := by
      rw [finiteResidue_smul_average q (fun x => star (a x : ℂ) * (b x : ℂ)),
        finiteOrthogonality q.val a b, if_congr he rfl rfl]
      split_ifs <;> simp [NeZero.ne (q.val : ℂ)]


private def pullbackTest {d : Depth} (q : Modulus d) :
    (ZMod q.val → ℂ) →ₗ[ℂ] C(Residues d, ℂ) where
  toFun f := ⟨f ∘ finiteResidue q, (continuous_of_discreteTopology : Continuous f).comp
    (continuous_finiteResidue q)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem dense_finiteTests (d : Depth) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∀ (v : Lp ℂ p (haar d)) (ε : ℝ), 0 < ε → ∃ (q : Modulus d) (g : ZMod q.val → ℂ),
        dist v (ContinuousMap.toLp p (haar d) ℂ (pullbackTest q g)) < ε := by
  have : Countable (Modulus d) := inferInstanceAs (Countable {q : ℕ // _})
  have : TopologicalSpace.PseudoMetrizableSpace (∀ q : Modulus d, ZMod q.val) := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace (Residues d) :=
    TopologicalSpace.PseudoMetrizableSpace.subtype
      ((residueSystem d).range : Set (∀ q : Modulus d, ZMod q.val))
  have hd := ContinuousMap.toLp_denseRange ℂ (haar d) ℂ hp
  intro v ε hε
  obtain ⟨_, ⟨F, rfl⟩, hF⟩ := Metric.mem_closure_iff.mp (hd v) (ε / 2) (by positivity)
  obtain ⟨q, g, hg⟩ := continuous_cylinder_approx F (show 0 < ε / 4 by positivity)
  refine ⟨q, g, ?_⟩
  let L : C(Residues d, ℂ) →L[ℂ] Lp ℂ p (haar d) := ContinuousMap.toLp p (haar d) ℂ
  have hμ : measureUnivNNReal (haar d) = 1 := by
    apply ENNReal.coe_injective
    rw [coe_measureUnivNNReal, measure_univ, ENNReal.coe_one]
  have hn : ‖L F - L (pullbackTest q g)‖ ≤ ε / 4 := by
    apply (Lp.norm_le_of_ae_bound (by positivity : 0 ≤ ε / 4) ?_).trans
    · simp [hμ]
    · filter_upwards [Lp.coeFn_sub (L F) (L (pullbackTest q g)),
        ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) (haar d) F,
        ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) (haar d) (pullbackTest q g)] with x hsub hx hy
      change L F x = F x at hx
      change L (pullbackTest q g) x = g (finiteResidue q x) at hy
      rw [hsub, Pi.sub_apply, hx, hy]
      exact (hg x).le
  have htri := dist_triangle v (L F) (L (pullbackTest q g))
  rw [dist_eq_norm (L F)] at htri
  linarith

private theorem pullback_mem_span {d : Depth} (q : Modulus d) (f : ZMod q.val → ℂ) :
    ContinuousMap.toLp 2 (haar d) ℂ (pullbackTest q f) ∈
      Submodule.span ℂ (range (characterVector (d := d))) := by
  classical
  let b := AddChar.complexBasis (ZMod q.val)
  let L := (ContinuousMap.toLp 2 (haar d) ℂ).toLinearMap.comp (pullbackTest q)
  change L f ∈ _
  rw [← b.sum_repr f, map_sum]
  apply Submodule.sum_mem
  intro ψ _
  rw [map_smul]
  apply Submodule.smul_mem
  let χ := finiteCharacter q (AddChar.circleEquivComplex.symm ψ)
  have heq : L (b ψ) = characterVector χ := by
    apply congrArg (ContinuousMap.toLp 2 (haar d) ℂ)
    ext x
    change b ψ (finiteResidue q x) = ((AddChar.circleEquivComplex.symm ψ) (finiteResidue q x) : ℂ)
    rw [AddChar.complexBasis_apply]
    exact DFunLike.congr_fun (AddChar.circleEquivComplex.apply_symm_apply ψ).symm _
  rw [heq]
  exact Submodule.subset_span (mem_range_self χ)

theorem fourierBasis : fourierBasisStatement := by
  classical
  intro d
  refine ⟨countable_character d, ?_⟩
  have hspan : ⊤ ≤ (Submodule.span ℂ (range (characterVector (d := d)))).topologicalClosure := by
    intro v _
    change v ∈ closure (Submodule.span ℂ (range (characterVector (d := d))) : Set _)
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨q, g, hg⟩ := dense_finiteTests d 2 (by simp) v ε hε
    exact ⟨_, pullback_mem_span q g, hg⟩
  let b := HilbertBasis.mk (orthonormal_characterVector d) hspan
  have hb : (b : Character d → Lp ℂ 2 (haar d)) = characterVector :=
    HilbertBasis.coe_mk _ _
  refine ⟨b, fun χ => ?_, fun v => ?_⟩
  · change (((b : Character d → Lp ℂ 2 (haar d)) χ : Lp ℂ 2 (haar d)) :
      Residues d → ℂ) =ᵐ[haar d] _
    rw [hb]
    exact characterVector_ae χ
  · simp_rw [← b.repr_apply_apply]
    have hs := lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) (b.repr v)
    simpa [b.repr.norm_map] using hs.symm


private theorem fiberMean_bound {d : Depth} (q : Modulus d) (f : Residues d → ℂ)
    {C : ℝ} (hC : ∀ᵐ x ∂haar d, ‖f x‖ ≤ C) (a : ZMod q.val) :
    ‖fiberMean q f a‖ ≤ C := by
  let s := finiteResidue q ⁻¹' {a}
  let m := (haar d).real s
  have hm : 0 < m := fiber_real_pos q a
  have h := norm_integral_le_of_norm_le_const (μ := (haar d).restrict s)
    (ae_mono Measure.restrict_le_self hC)
  rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def] at h
  change ‖∫ x in s, f x ∂haar d‖ ≤ C * m at h
  change ‖m⁻¹ • ∫ x in s, f x ∂haar d‖ ≤ C
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm)]
  calc
    _ ≤ m⁻¹ * (C * m) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = C := by field_simp

private theorem integral_over_fibers {d : Depth} (q : Modulus d)
    {f : Residues d → ℝ} (hf : Integrable f (haar d)) :
    (∫ x, f x ∂haar d) = ∑ a, ∫ x in finiteResidue q ⁻¹' {a}, f x ∂haar d := by
  have hu : (⋃ a : ZMod q.val, finiteResidue q ⁻¹' {a}) = univ := by
    ext x
    simp
  rw [← setIntegral_univ, ← hu]
  exact integral_iUnion_fintype (measurable_fiber q)
    (pairwise_univ.1 (pairwiseDisjoint_fiber (finiteResidue q) univ)) fun _ => hf.integrableOn

private theorem integral_fiberMean_error {d : Depth} (q : Modulus d)
    {f : Residues d → ℂ} (hf : Integrable f (haar d)) (g : ZMod q.val → ℂ) :
    (∫ x, ‖g (finiteResidue q x) - fiberMean q f (finiteResidue q x)‖ ∂haar d) ≤
    ∫ x, ‖f x - g (finiteResidue q x)‖ ∂haar d := by
  have hg := (pullbackTest q g).continuous.integrable_of_hasCompactSupport (μ := haar d)
    (HasCompactSupport.of_compactSpace _)
  have hmean := (pullbackTest q (fiberMean q f)).continuous.integrable_of_hasCompactSupport
    (μ := haar d)
    (HasCompactSupport.of_compactSpace _)
  change Integrable (g ∘ finiteResidue q) (haar d) at hg
  change Integrable (fiberMean q f ∘ finiteResidue q) (haar d) at hmean
  change (∫ x, ‖(g ∘ finiteResidue q - fiberMean q f ∘ finiteResidue q) x‖ ∂haar d) ≤
    ∫ x, ‖(f - g ∘ finiteResidue q) x‖ ∂haar d
  rw [integral_over_fibers q (hg.sub hmean).norm, integral_over_fibers q (hf.sub hg).norm]
  apply Finset.sum_le_sum
  intro a _
  let s := finiteResidue q ⁻¹' {a}
  let m := (haar d).real s
  have hm : 0 < m := fiber_real_pos q a
  have ha : ∀ᵐ x ∂(haar d).restrict s, finiteResidue q x = a :=
    (ae_restrict_iff' (measurable_fiber q a)).2 (Eventually.of_forall fun x hx => hx)
  have hleft : (fun x => ‖(g ∘ finiteResidue q - fiberMean q f ∘ finiteResidue q) x‖)
      =ᵐ[(haar d).restrict s] fun _ => ‖g a - fiberMean q f a‖ :=
    ha.mono fun x hx => by simp only [Pi.sub_apply, Function.comp_apply, hx]
  have hright : (fun x => ‖(f - g ∘ finiteResidue q) x‖)
      =ᵐ[(haar d).restrict s] fun x => ‖f x - g a‖ :=
    ha.mono fun x hx => by simp only [Pi.sub_apply, Function.comp_apply, hx]
  rw [integral_congr_ae hleft, integral_congr_ae hright,
    integral_const, measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
  change m * ‖g a - m⁻¹ • ∫ x in s, f x ∂haar d‖ ≤
    ∫ x in s, ‖f x - g a‖ ∂haar d
  have hconst : (∫ x in s, g a ∂haar d) = m • g a := by
    rw [integral_const, measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
  calc
    _ = ‖m • ((m⁻¹ • ∫ x in s, f x ∂haar d) - g a)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hm.le, norm_sub_rev]
    _ = ‖∫ x in s, (f x - g a) ∂haar d‖ := by
      rw [smul_sub, smul_inv_smul₀ hm.ne', ← hconst, integral_sub hf.integrableOn (integrable_const _)]
    _ ≤ _ := norm_integral_le_integral_norm _

theorem l1Approximation : l1ApproximationStatement := by
  intro d f hf ε hε
  obtain ⟨q, g, hq⟩ := dense_finiteTests d 1 (by simp) hf.toL1 (ε / 3) (by positivity)
  refine ⟨q, ?_, fun _ hC => fiberMean_bound q f hC⟩
  let G := pullbackTest q g
  let M := pullbackTest q (fiberMean q f)
  have hg : Integrable (g ∘ finiteResidue q) (haar d) :=
    G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : Integrable (fiberMean q f ∘ finiteResidue q) (haar d) :=
    M.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ x, ‖f x - g (finiteResidue q x)‖ ∂haar d) < ε / 3 := by
    change (∫ x, ‖(f - g ∘ finiteResidue q) x‖ ∂haar d) < ε / 3
    rw [← L1.norm_of_fun_eq_integral_norm (hf.sub hg)]
    have hG : hg.toL1 = ContinuousMap.toLp 1 (haar d) ℂ G := by
      apply Lp.ext
      exact hg.coeFn_toL1.trans (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (haar d) G).symm
    rw [Integrable.toL1_sub _ _ hf hg, hG, ← dist_eq_norm]
    exact hq
  have ht : (∫ x, ‖f x - fiberMean q f (finiteResidue q x)‖ ∂haar d) ≤
      (∫ x, ‖f x - g (finiteResidue q x)‖ ∂haar d) +
      (∫ x, ‖g (finiteResidue q x) - fiberMean q f (finiteResidue q x)‖ ∂haar d) := by
    change (∫ x, ‖(f - fiberMean q f ∘ finiteResidue q) x‖ ∂haar d) ≤
      (∫ x, ‖(f - g ∘ finiteResidue q) x‖ ∂haar d) +
      (∫ x, ‖(g ∘ finiteResidue q - fiberMean q f ∘ finiteResidue q) x‖ ∂haar d)
    rw [← integral_add (hf.sub hg).norm (hg.sub hm).norm]
    apply integral_mono_ae (hf.sub hm).norm ((hf.sub hg).norm.add (hg.sub hm).norm)
    exact Eventually.of_forall fun x => norm_sub_le_norm_sub_add_norm_sub (f x) (g (finiteResidue q x))
      (fiberMean q f (finiteResidue q x))
  have := integral_fiberMean_error q hf g
  linarith

end
end ComplexShiftLimits.ResidueFourier
