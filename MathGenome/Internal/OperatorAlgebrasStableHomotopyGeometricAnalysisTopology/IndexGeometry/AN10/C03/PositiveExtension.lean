import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.PositiveExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.StateExtension
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

noncomputable section
namespace IndexGeometry.AN10.C03.PositiveExtension
open Filter Topology ExpandedFA.CStar States.Spec
open scoped ComplexOrder
universe u v

private def positiveMap {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (f : A →L[ℂ] ℂ) (h : IsPositiveFunctional A f) : A →P[ℂ] ℂ :=
  ⟨PositiveLinearMap.mk₀ f.toLinearMap (fun x hx => by
    obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    exact h b), f.continuous⟩

theorem schwarz : Spec.Schwarz.{u} := by
  intro A _ f h
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  let g := positiveMap f h
  refine ⟨fun a => map_star g a, fun a b => ?_⟩
  rw [Complex.re_eq_norm.mpr (h a), Complex.re_eq_norm.mpr (h b)]
  exact PositiveLinearMap.norm_map_star_mul_sq_le g a b

theorem normOneValue : Spec.NormOneValue.{u} := by
  intro A _ f h
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  exact (positiveMap f h).ofReal_opNorm_eq_map_one

theorem subalgebra : Spec.Subalgebra.{u} := by
  intro A _ B _ f h
  letI : CStarAlgebra B := {}
  have hu := (normOneValue B f h.1).symm
  rw [h.2, Complex.ofReal_one] at hu
  obtain ⟨F, hF, _, he⟩ := StateExtension.extend_to_state A B f h.2 hu
  exact ⟨F, hF, he⟩

theorem stateBridge : Spec.StateBridge.{u} := by
  intro A _ g
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  constructor
  · rintro ⟨s, rfl⟩
    let p := PositiveFunctionals.positiveMap s.val s.property.1
    let q : A →P[ℂ] ℂ := PositiveContinuousLinearMap.ofClass p
    refine ⟨q.toContinuousLinearMap, ⟨fun a => p.map_nonneg (star_mul_self_nonneg a), ?_⟩, rfl⟩
    apply Complex.ofReal_injective
    rw [q.ofReal_opNorm_eq_map_one, Complex.ofReal_one]
    exact s.property.2
  · rintro ⟨f, ⟨h, hn⟩, rfl⟩
    refine ⟨⟨f.toLinearMap, ?_, ?_⟩, rfl⟩
    · intro a ha
      have hp := Complex.nonneg_iff.mp ((positiveMap f h).map_nonneg
        ((PositiveConeSquareRoots.positive_iff_nonneg a).mp ha))
      exact ⟨hp.2.symm, hp.1⟩
    · change f 1 = 1
      rw [← normOneValue A f h, hn, Complex.ofReal_one]

section
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {l : Filter A}

private lemma sandwich (hl : l.IsIncreasingApproximateUnit) {g : A → A} {a : A}
    (hg : Tendsto g l (𝓝 a)) : Tendsto (fun e => g e * e) l (𝓝 a) := by
  have hb : IsBoundedUnder (· ≤ ·) l (norm ∘ (id : A → A)) := ⟨1, hl.eventually_norm⟩
  have h := (tendsto_iff_norm_sub_tendsto_zero.mp hg)
  have hz : Tendsto (fun e => g e - a) l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr h
  simpa only [id_eq, sub_mul, sub_add_cancel, zero_add] using
    (hz.zero_mul_isBoundedUnder_le hb).add (hl.tendsto_mul_left a)

private lemma squareUnit (hl : l.IsIncreasingApproximateUnit) :
    (l.map (fun e => e * e)).IsIncreasingApproximateUnit := by
  haveI := hl.neBot
  refine ⟨⟨fun a => tendsto_map'_iff.mpr ?_, fun a => tendsto_map'_iff.mpr ?_⟩, ?_, ?_⟩
  · simpa only [Function.comp_def, mul_assoc] using sandwich hl (hl.tendsto_mul_left a)
  · have hb : IsBoundedUnder (· ≤ ·) l (norm ∘ (id : A → A)) := ⟨1, hl.eventually_norm⟩
    have hz : Tendsto (fun e => e * a - a) l (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_iff_norm_sub_tendsto_zero.mp (hl.tendsto_mul_right a))
    simpa only [Function.comp_def, id_eq, mul_sub, sub_add_cancel, zero_add, mul_assoc] using
      (isBoundedUnder_le_mul_tendsto_zero hb hz).add (hl.tendsto_mul_right a)
  · rw [eventually_map]
    filter_upwards [hl.eventually_nonneg] with x hx
    simpa only [hx.star_eq] using star_mul_self_nonneg x
  · rw [eventually_map]
    filter_upwards [hl.eventually_norm] with x hx
    exact (norm_mul_le x x).trans (mul_le_one₀ hx (norm_nonneg x) hx)

end

theorem limits : Spec.Limits.{u,v} := by
  intro A _ f h ι _ _ _ e he
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  have hl : (map e atTop).IsIncreasingApproximateUnit := by
    refine ⟨⟨fun a => tendsto_map'_iff.mpr (he.2 a trivial).2,
      fun a => tendsto_map'_iff.mpr (he.2 a trivial).1⟩, ?_, ?_⟩
    · exact eventually_map.mpr (Eventually.of_forall fun i =>
        (PositiveConeSquareRoots.positive_iff_nonneg _).mp (he.1 i).2.1)
    · exact eventually_map.mpr (Eventually.of_forall fun i => (he.1 i).2.2)
  let p := positiveMap f h
  exact ⟨tendsto_map'_iff.mp (tendsto_map'_iff.mp (p.tendsto_nhds_opNorm (squareUnit hl))),
    tendsto_map'_iff.mp (p.tendsto_nhds_opNorm hl)⟩

private def extend {A : Type u} [NonUnitalCStarAlgebra A] (f : A →L[ℂ] ℂ) :
    Unitization ℂ A →L[ℂ] ℂ where
  toFun x := f x.snd + x.fst * (‖f‖ : ℂ)
  map_add' x y := by simp [add_mul]; abel
  map_smul' z x := by simp [mul_add, mul_assoc]
  cont := (f.continuous.comp Unitization.continuous_snd).add
    (Unitization.continuous_fst.mul continuous_const)

private lemma compression {A : Type u} [NonUnitalCStarAlgebra A]
    (x : Unitization ℂ A) (e : A) (he : star e = e) :
    e * (star x * x).snd * e + (star x * x).fst • (e * e) =
      star (x * (e : Unitization ℂ A)).snd * (x * (e : Unitization ℂ A)).snd := by
  have h : star (x * (e : Unitization ℂ A)) * (x * (e : Unitization ℂ A)) =
      (e : Unitization ℂ A) * (star x * x) * (e : Unitization ℂ A) := by
    rw [star_mul, ← Unitization.inr_star, he]
    simp only [mul_assoc]
  have k := congrArg (fun y : Unitization ℂ A => y.snd) h
  generalize star x * x = y at k ⊢
  simpa only [Unitization.snd_mul, Unitization.fst_mul, Unitization.snd_star,
    Unitization.fst_star, Unitization.fst_inr, Unitization.snd_inr,
    mul_zero, zero_mul, star_zero, zero_smul, zero_add, add_zero, add_mul,
    smul_mul_assoc, add_comm] using k.symm

theorem extension : Spec.Extension.{u} := by
  intro A _ f h
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  have hl := CStarAlgebra.increasingApproximateUnit A
  have hp : IsPositiveFunctional _ (extend f) := by
    intro x
    let y := star x * x
    have ha := sandwich hl (hl.tendsto_mul_right y.snd)
    have hb : Tendsto (fun e => f (e * e)) (CStarAlgebra.approximateUnit A)
        (𝓝 (‖f‖ : ℂ)) :=
      tendsto_map'_iff.mp ((positiveMap f h).tendsto_nhds_opNorm (squareUnit hl))
    have ht := ((f.continuous.tendsto _).comp ha).add (hb.const_mul y.fst)
    haveI := hl.neBot
    apply ge_of_tendsto ht
    filter_upwards [hl.eventually_nonneg] with e he
    change 0 ≤ f (e * y.snd * e) + y.fst * f (e * e)
    rw [← smul_eq_mul y.fst, ← map_smul, ← map_add, compression x e he.star_eq]
    exact h _
  refine ⟨extend f, hp, ?_, fun _ => rfl⟩
  apply Complex.ofReal_injective
  rw [normOneValue _ _ hp]
  change f (1 : Unitization ℂ A).snd + (1 : Unitization ℂ A).fst * (‖f‖ : ℂ) = _
  simp

theorem uniqueState : Spec.UniqueState.{u} := by
  intro A _ f hf
  obtain ⟨F, hF, hn, he⟩ := extension A f hf.1
  refine ⟨F, ⟨⟨hF, hn.trans hf.2⟩, ?_⟩, ?_⟩
  · intro a
    change F (a : Unitization ℂ A) = f a
    rw [he]
    simp
  · rintro G ⟨hG, hg⟩
    have hu := (normOneValue _ G hG.1).symm
    rw [hG.2, Complex.ofReal_one] at hu
    ext x
    rw [he, hf.2, Complex.ofReal_one]
    have hx : x = (x.snd : Unitization ℂ A) + x.fst • (1 : Unitization ℂ A) := by
      apply Unitization.ext <;> simp
    conv_lhs => rw [hx, map_add, map_smul, hu]
    have he' : G (x.snd : Unitization ℂ A) = f x.snd := hg _
    rw [he', smul_eq_mul]

end IndexGeometry.AN10.C03.PositiveExtension
