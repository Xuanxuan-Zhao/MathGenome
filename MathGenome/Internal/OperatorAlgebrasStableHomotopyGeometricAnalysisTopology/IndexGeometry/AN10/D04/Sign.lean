import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D04.Sign
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.SpectralTails
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C05_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D02_10
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NoncommRing

noncomputable section
open Set ExpandedFA.Unbounded ExpandedFA.SpectralMeasure FourVolumeAnalysis.AN09
open UnboundedNormalSpectralTheorem BorelNormSpectrum
open private reflectIntegral from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D02_10

namespace IndexGeometry.AN10.Sign
universe u v
variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {D : Operator ℂ H H}
  (E : ProjectionValuedMeasure ℝ H)

private theorem diff {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : t ⊆ s) : E s - E t = E (s \ t) := by
  rw [← integral_indicator_one E s hs, ← integral_indicator_one E t ht,
    ← integral_sub E (bounded_indicator s hs (bounded_const 1))
      (bounded_indicator t ht (bounded_const 1)), ← integral_indicator_one E _ (hs.diff ht)]
  congr 1
  funext x
  by_cases hx : x ∈ t
  · simp [hx, h hx]
  · by_cases hy : x ∈ s
    · rw [Pi.sub_apply, indicator_of_mem hy, indicator_of_notMem hx, indicator_of_mem (show x ∈ s \ t from ⟨hy,hx⟩), sub_zero]
    · rw [Pi.sub_apply, indicator_of_notMem hy, indicator_of_notMem hx, indicator_of_notMem (show x ∉ s \ t from fun h => hy h.1), sub_zero]

omit [CompleteSpace H] in
private theorem finiteCompact (T : H →L[ℂ] H) (h : FiniteDimensional ℂ T.toLinearMap.range) :
    IsCompactOperator T := by
  let := FiniteDimensional.proper ℂ T.toLinearMap.range
  exact (isCompactOperator_of_locallyCompactSpace_rng T.toLinearMap.range.subtypeL).comp_clm
    T.rangeRestrict

private theorem block (P Q a : H →L[ℂ] H) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ R : ℝ, 0 < R → ∃ U V : H →L[ℂ] H,
      IsCompactOperator (P - U) ∧ IsCompactOperator (Q - V) ∧
      ‖U * a * V‖ ≤ c / (2 * R)) :
    IsCompactOperator (P * a * Q) := by
  have closed : IsClosed {T : H →L[ℂ] H | IsCompactOperator T} :=
    isClosed_setOfPred_isCompactOperator
  apply closed.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε he
  let R := c / ε + 1
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨U,V,hu,hv,hb⟩ := h R hr
  refine ⟨P * a * Q - U * a * V, ?_, ?_⟩
  · rw [show P * a * Q - U * a * V = (P - U) * (a * Q) + (U * a) * (Q - V) by noncomm_ring]
    exact (hu.comp_clm (a * Q)).add (hv.clm_comp (U * a))
  · rw [dist_eq_norm, sub_sub_cancel]
    apply hb.trans_lt
    apply (div_lt_iff₀ (by positivity : 0 < 2 * R)).mpr
    have hl : c / ε < 2 * R := by unfold R; linarith [div_nonneg hc he.le]
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp hl

private theorem oddSign (he : PVMSpec.pvmIntegralValue E Complex.ofReal = D)
    {γ : H →L[ℂ] H} (hg : Triple.Spec.Grading π D γ) :
    γ * (E (Ioi 0) - E (Iio 0)) = -((E (Ioi 0) - E (Iio 0)) * γ) := by
  let U : H ≃ₗᵢ[ℂ] H := Unitary.linearIsometryEquiv
    ⟨γ, by constructor <;> rw [hg.1, hg.2.1]⟩
  let G := PVMSpec.pvmImageValue E Neg.neg measurable_neg
  have inv (x : H) : γ (γ x) = x :=
    congrArg (fun T : H →L[ℂ] H => T x) hg.2.1
  have cov : ∀ x y, (x,y) ∈ (PVMSpec.pvmIntegralValue E Complex.ofReal).graph ↔
      (U x,U y) ∈ (PVMSpec.pvmIntegralValue G Complex.ofReal).graph := by
    unfold G
    rw [reflectIntegral, he]
    intro x y
    change (x,y) ∈ D.graph ↔ (γ x,γ y) ∈ (-D).graph
    rw [LinearPMap.mem_graph_iff, LinearPMap.mem_graph_iff]
    dsimp only
    constructor
    · rintro ⟨z,rfl,rfl⟩
      obtain ⟨hz,h⟩ := hg.2.2.2 z
      exact ⟨⟨_,hz⟩,rfl,h.symm⟩
    · rintro ⟨z,hx,hy⟩
      change -D z = γ y at hy
      obtain ⟨hz,h⟩ := hg.2.2.2 z
      refine ⟨⟨_,hz⟩, by change γ (z : H) = x; rw [hx,inv], ?_⟩
      have e := congrArg γ hy
      rw [map_neg, h, neg_neg, inv] at e
      exact e
  have hp := (UnboundedSpectral.covariance E G U cov).1
  have a : γ * E (Ioi 0) = E (Iio 0) * γ := by
    ext x
    have h := hp _ (measurableSet_Ioi (a := 0)) x
    change γ _ = E (Neg.neg ⁻¹' Ioi 0) (γ x) at h
    rw [show (Neg.neg ⁻¹' Ioi 0 : Set ℝ) = Iio 0 by ext; simp] at h
    exact h
  have b : γ * E (Iio 0) = E (Ioi 0) * γ := by
    rw [← mul_one (γ * E (Iio 0)), ← hg.2.1, ← mul_assoc, mul_assoc γ _ γ,
      ← a, ← mul_assoc, hg.2.1, one_mul]
  rw [mul_sub, sub_mul, a, b, neg_sub]

private theorem kernel (he : PVMSpec.pvmIntegralValue E Complex.ofReal = D)
    (x : D.domain) (hx : D x = 0) : E {0} x = x := by
  let G := pvmImage E Complex.ofReal Complex.measurable_ofReal
  have eq : pvmIntegral G id = D :=
    (((pvmImageLaws E Complex.ofReal Complex.measurable_ofReal).2.2.1 id measurable_id).1).trans he
  have h := pvmIntegral_eigenspace G id measurable_id 0
  rw [eq] at h
  have hm : (x : H) ∈ Set.range (G {z | id z = 0}) := by
    rw [← h]
    exact ⟨x.property, hx.trans (zero_smul ℂ (x : H)).symm⟩
  change (x : H) ∈ Set.range (E (Complex.ofReal ⁻¹' {z | id z = 0})) at hm
  rw [show Complex.ofReal ⁻¹' {z | id z = 0} = {0} by ext; simp] at hm
  obtain ⟨y,hy⟩ := hm
  rw [← hy]
  change (E {0} * E {0}) y = _
  rw [E.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), inter_self]

omit [CompleteSpace H] in
private theorem square (P K : H →L[ℂ] H) (hp : P * P = P) (hk : K * K = K)
    (hpk : P * K = K) (hkp : K * P = K) :
    (P - K - (1 - P)) ^ 2 - 1 = -K := by
  simp only [pow_two, sub_mul, mul_sub, one_mul, mul_one, hp, hk, hpk, hkp]
  abel

private theorem extend (P : H →L[ℂ] H)
    (h : ∀ a : A, IsCompactOperator (P * π a - π a * P)) :
    ∀ b ∈ Triple.Spec.B π, IsCompactOperator (P * b - b * P) := by
  have hc : IsClosed {T : H →L[ℂ] H | IsCompactOperator T} :=
    isClosed_setOfPred_isCompactOperator
  have ht : Continuous (fun b : H →L[ℂ] H => P * b - b * P) := by fun_prop
  intro b hb
  apply closure_minimal (s := (π.range : Set (H →L[ℂ] H))) _ (hc.preimage ht) hb
  rintro _ ⟨a,rfl⟩
  exact h a

theorem compactCommutators : Spec.compactCommutators.{u,v} := by
  intro A _ _ _ _ H _ _ _ π D ht
  constructor
  · obtain ⟨_,_,E,C,hc,hl,_⟩ := UnboundedSpectral.spectral D ht.2.1
    exact ⟨E,(hl _ Complex.measurable_ofReal).symm.trans hc⟩
  intro E he P F
  obtain ⟨hfin,htail⟩ := SpectralTails.estimates π D ht E he
  let Q := E (Iio 0)
  let K := E {0}
  have hq : Q = 1 - P := by
    have h := diff E MeasurableSet.univ (measurableSet_Ici (a := 0)) (subset_univ _)
    rw [E.univ, ← compl_eq_univ_sdiff, compl_Ici] at h
    exact h.symm
  have hp : ∀ a : A, IsCompactOperator (P * π a - π a * P) := by
    intro a
    obtain ⟨C,hc⟩ := ht.2.2.2 a
    have cut (R : ℝ) (hr : 0 < R) :
        IsCompactOperator (P - E (Ici R)) ∧ IsCompactOperator (Q - E (Iic (-R))) := by
      unfold P Q
      rw [diff E measurableSet_Ici measurableSet_Ici (Ici_subset_Ici.mpr hr.le),
        diff E measurableSet_Iio measurableSet_Iic (Iic_subset_Iio.mpr (neg_lt_zero.mpr hr))]
      constructor
      · apply finiteCompact
        exact hfin _ (measurableSet_Ici.diff measurableSet_Ici)
          ((Metric.isBounded_Ico 0 R).subset fun x h => ⟨h.1, lt_of_not_ge h.2⟩)
      · apply finiteCompact
        exact hfin _ (measurableSet_Iio.diff measurableSet_Iic)
          ((Metric.isBounded_Ioo (-R) 0).subset fun x h => ⟨lt_of_not_ge h.2, h.1⟩)
    have h₁ := block P Q (π a) ‖C‖ (norm_nonneg _) fun R hr =>
      ⟨E (Ici R), E (Iic (-R)), (cut R hr).1, (cut R hr).2, (htail a C hc R hr).1⟩
    have h₂ := block Q P (π a) ‖C‖ (norm_nonneg _) fun R hr =>
      ⟨E (Iic (-R)), E (Ici R), (cut R hr).2, (cut R hr).1, (htail a C hc R hr).2⟩
    rw [show P * π a - π a * P = P * π a * Q - Q * π a * P by rw [hq]; noncomm_ring]
    exact h₁.sub h₂
  refine ⟨hp, extend P hp, ?_⟩
  intro γ hg
  have hk : IsCompactOperator K := finiteCompact _ (hfin _ (measurableSet_singleton _)
    (Bornology.isBounded_singleton))
  have hf : F = P - K - (1 - P) := by
    have h := diff E (measurableSet_Ici (a := 0)) (measurableSet_singleton (0 : ℝ))
      (singleton_subset_iff.mpr self_mem_Ici)
    rw [show Ici (0 : ℝ) \ {0} = Ioi 0 by ext x; simp [lt_iff_le_and_ne, ne_comm]] at h
    rw [← hq]
    exact congrArg (· - Q) h.symm
  have hpp : P * P = P := by
    unfold P
    rw [E.inter _ _ measurableSet_Ici measurableSet_Ici, inter_self]
  have hkk : K * K = K := by
    unfold K
    rw [E.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), inter_self]
  have hpk : P * K = K := by
    unfold P K
    rw [E.inter _ _ measurableSet_Ici (measurableSet_singleton _),
      inter_eq_right.mpr (singleton_subset_iff.mpr self_mem_Ici)]
  have hkp : K * P = K := by
    unfold P K
    rw [E.inter _ _ (measurableSet_singleton _) measurableSet_Ici,
      inter_eq_left.mpr (singleton_subset_iff.mpr self_mem_Ici)]
  have hs : F ^ 2 - 1 = -K := by rw [hf]; exact square P K hpp hkk hpk hkp
  have comm : ∀ a : A, IsCompactOperator (F * π a - π a * F) := by
    intro a
    rw [show F * π a - π a * F = (P * π a - π a * P) + (P * π a - π a * P) -
      (K * π a - π a * K) by rw [hf]; noncomm_ring]
    exact ((hp a).add (hp a)).sub ((hk.comp_clm (π a)).sub (hk.clm_comp (π a)))
  refine ⟨?_, oddSign E he hg, ?_, hs, ?_, comm, extend F comm⟩
  · unfold F
    rw [star_sub, E.selfAdjoint _ measurableSet_Ioi, E.selfAdjoint _ measurableSet_Iio]
  · intro x hx
    have h : K x = x := kernel E he x hx
    have e : F * K = 0 := by rw [hf, sub_mul, sub_mul, sub_mul, hpk, hkk, one_mul]; abel
    rw [← h]
    change (F * K) x = _
    rw [e]
    rfl
  · rw [hs]
    exact hk.neg

end IndexGeometry.AN10.Sign
