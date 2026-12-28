import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D04_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IdealRepresenter
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.IdealBanach
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.IdealCompactness
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.IdealRepresenter
namespace FourVolumeAnalysis.AN09
open Filter Topology ContinuousLinearMap InnerProductSpace ExpandedFA.CompactSpectral
open FourVolumeAnalysis.AN09.Specs (MemSchattenValue schattenNormValue)
open scoped ComplexConjugate
open private adjMem from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.IdealTests
universe u v
variable {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma traceSeparates (P : (H →L[ℂ] K) → Prop)
    (fin : ∀ A : H →L[ℂ] K, FiniteDimensional ℂ A.range → P A)
    (B D : H →L[ℂ] K)
    (h : ∀ A, P A → idealTrace (B.adjoint.comp A) = idealTrace (D.adjoint.comp A)) :
    B = D := by
  ext u
  apply ext_inner_right ℂ
  intro v
  have hf : FiniteDimensional ℂ (rankOne ℂ v u).range := by
    have inc : (rankOne ℂ v u).range ≤ Submodule.span ℂ ({v} : Set K) := by
      rintro _ ⟨x,rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
    exact FiniteDimensional.of_injective (Submodule.inclusion inc) (Submodule.inclusion_injective inc)
  have e := h _ (fin _ hf)
  rw [comp_rankOne, comp_rankOne] at e
  change idealTrace ((innerSL ℂ u).smulRight (B.adjoint v)) =
    idealTrace ((innerSL ℂ u).smulRight (D.adjoint v)) at e
  rwa [idealTrace_rankOne, idealTrace_rankOne, adjoint_inner_right, adjoint_inner_right] at e

private lemma approximants (A : H →L[ℂ] K) (hc : IsCompactOperator A) :
    ∃ F : ℕ → H →L[ℂ] K, (∀ n, FiniteDimensional ℂ (F n).range) ∧
      Tendsto F atTop (𝓝 A) ∧ ∀ p, MemSchattenValue p A →
        Tendsto (fun n => schattenNormValue p (A - F n)) atTop (𝓝 0) := by
  obtain ⟨S⟩ := SingularExpansion.compact_singular_system ℂ H K A
    ((isCompactOperator_iff_isCompact_closure_image_closedBall A.toLinearMap zero_lt_one).mp hc)
  choose t ht using fun n => singularSeq_truncation A hc n S
  let F := fun n => SingularApproximation.Spec.TruncationValue A S (t n)
  obtain ⟨hr, hl, hs⟩ := idealTruncation A hc S t
    (fun n => ⟨(ht n).1, (ht n).2.1, (ht n).2.2.1⟩)
  exact ⟨F, fun n => (Module.rank_lt_aleph0_iff (R := ℂ) (M := (F n).range)).mp
    ((hr n).1.trans Cardinal.natCast_lt_aleph0), hl, fun p h => (hs p h).2⟩

private lemma dualityOfFiniteTests (P Q : (H →L[ℂ] K) → Prop) (N M : (H →L[ℂ] K) → ℝ)
    (fin : ∀ A : H →L[ℂ] K, FiniteDimensional ℂ A.range → P A)
    (plus : ∀ A D, P A → P D → P (A + D))
    (scale : ∀ (c : ℂ) A, P A → P (c • A))
    (nn : ∀ A, P A → 0 ≤ N A)
    (dense : ∀ A, P A → ∃ F : ℕ → H →L[ℂ] K, (∀ n, FiniteDimensional ℂ (F n).range) ∧
      Tendsto (fun n => N (A - F n)) atTop (𝓝 0))
    (prod : ∀ B, Q B → ∀ A, P A → MemSchatten 1 (B.adjoint.comp A) ∧
      schattenNorm 1 (B.adjoint.comp A) ≤ M B * N A)
    (rep : ∀ (L : (H →L[ℂ] K) → ℂ) (C : ℝ), 0 ≤ C →
      (∀ A D : H →L[ℂ] K, FiniteDimensional ℂ A.range → FiniteDimensional ℂ D.range →
        L (A + D) = L A + L D) →
      (∀ (c : ℂ) (A : H →L[ℂ] K), FiniteDimensional ℂ A.range → L (c • A) = c * L A) →
      (∀ A : H →L[ℂ] K, FiniteDimensional ℂ A.range → ‖L A‖ ≤ C * N A) →
      ∃ B, Q B ∧ M B ≤ C ∧ ∀ A : H →L[ℂ] K, FiniteDimensional ℂ A.range →
        L A = idealTrace (B.adjoint.comp A)) :
    Specs.traceDuality P N Q M := by
  have bd (B) (hb : Q B) (A) (ha : P A) :=
    (idealTrace_bound _ (prod B hb A ha).1).trans (prod B hb A ha).2
  unfold Specs.traceDuality
  dsimp only
  refine ⟨fun B hb A ha => ⟨(prod B hb A ha).1, bd B hb A ha⟩, ?_, ?_,
    traceSeparates P fin, ?_⟩
  · intro B D hb hd A ha
    rw [map_add, add_comp]
    exact (idealTrace_add _ _ (prod B hb A ha).1 (prod D hd A ha).1).2
  · intro c B hb A ha
    rw [map_smulₛₗ, smul_comp]
    exact (idealTrace_smul _ _ (prod B hb A ha).1).2
  intro L C hc
  constructor
  · rintro ⟨add, sm, bound⟩
    obtain ⟨B,hb,hm,e⟩ := rep L C hc
      (fun A D a d => add A D (fin A a) (fin D d))
      (fun c A a => sm c A (fin A a)) (fun A a => bound A (fin A a))
    refine ⟨B,hb,hm,?_⟩
    intro A ha
    obtain ⟨F,hf,hl⟩ := dense A ha
    have lim (G : (H →L[ℂ] K) → ℂ) (R : ℝ)
        (ga : ∀ X Y, P X → P Y → G (X + Y) = G X + G Y)
        (gb : ∀ X, P X → ‖G X‖ ≤ R * N X) :
        Tendsto (fun n => G (F n)) atTop (𝓝 (G A)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (show Tendsto (fun n => R * N (A - F n)) atTop (𝓝 0) by
          simpa only [mul_zero] using hl.const_mul R)
      have f := fin _ (hf n)
      have d : P (A - F n) := by
        simpa only [neg_one_smul, sub_eq_add_neg] using plus _ _ ha (scale (-1) _ f)
      have eq := ga _ _ d f
      rw [sub_add_cancel] at eq
      rw [norm_sub_rev, eq, add_sub_cancel_right]
      exact gb _ d
    apply tendsto_nhds_unique ((lim L C add bound).congr'
      (Eventually.of_forall fun n => e _ (hf n)))
    exact lim (fun X => idealTrace (B.adjoint.comp X)) (M B) (fun X Y x y => by
      rw [comp_add]
      exact (idealTrace_add _ _ (prod B hb X x).1 (prod B hb Y y).1).2) (bd B hb)
  · rintro ⟨B,hb,hm,e⟩
    refine ⟨?_, ?_, fun A a => (e A a).symm ▸ ?_⟩
    · intro A D a d
      rw [e _ (plus _ _ a d), e A a, e D d, comp_add]
      exact (idealTrace_add _ _ (prod B hb A a).1 (prod B hb D d).1).2
    · intro c A a
      rw [e _ (scale c A a), e A a, comp_smul]
      exact (idealTrace_smul c _ (prod B hb A a).1).2
    · exact (bd B hb A a).trans (mul_le_mul_of_nonneg_right hm (nn A a))

theorem schattenTraceDuality_conditional
    (sr : Specs.schattenRepresenter.{u,v}) (cr : Specs.compactRepresenter.{u,v}) :
    Specs.schattenTraceDuality.{u,v} := by
  refine ⟨schattenZero, schattenAdd, schattenSmul, schattenNormBounds, schattenComplete,
    schattenEndpointsComplete, ?_⟩
  intro H K _ _ _ _ _ _
  have finiteCase (p : ℝ) (hp : 1 ≤ p) (Q : (H →L[ℂ] K) → Prop) (M : (H →L[ℂ] K) → ℝ) :=
    dualityOfFiniteTests (MemSchattenValue p) Q (schattenNormValue p) M
      (fun A hf => memSchatten_finiteRank A p hf hp)
      (fun A D a d => (schattenAdd A D a d).1)
      (fun c A a => (schattenSmul c A a).1)
      (fun A a => (norm_nonneg A).trans (schattenNormBounds A a).1)
      (fun A a => by
        obtain ⟨F,hf,_,hl⟩ := approximants A a.2.1
        exact ⟨F,hf,hl p a⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro p q hp hq he
    apply finiteCase p hp.le
    · intro B b A a
      obtain ⟨hb,eq⟩ := adjMem b
      have e : 1 / (1 : ℝ) = 1 / q + 1 / p := (div_one _).trans (he.trans (add_comm _ _))
      rw [← eq]
      exact schattenHolder B.adjoint A le_rfl e hb a
    · intro L C hc add sm bd
      obtain ⟨B,_,_,ht,_,hproj⟩ := sr L C hp.le hc add sm bd
      obtain ⟨hb,hm⟩ := idealCompactness B q C hq hc (fun E _ => (hproj E).2 q hq he)
      exact ⟨B,hb,hm,ht⟩
  · apply finiteCase 1 le_rfl
    · intro B _ A a
      have h := schattenHolderLeftInfty B.adjoint A (Set.mem_univ _) a
      unfold Specs.schattenInftyNormValue at h
      rw [adjoint.norm_map] at h
      exact h
    · intro L C hc add sm bd
      obtain ⟨B,_,_,ht,hm,_⟩ := sr L C (le_refl 1) hc add sm bd
      exact ⟨B,Set.mem_univ _,hm,ht⟩
  · apply dualityOfFiniteTests
    · exact fun A hf => (memSchatten_finiteRank A 1 hf le_rfl).2.1
    · exact fun A D (a : IsCompactOperator A) (d : IsCompactOperator D) => a.add d
    · exact fun c A (a : IsCompactOperator A) => a.smul c
    · exact fun A _ => norm_nonneg A
    · intro A a
      obtain ⟨F,hf,hl,_⟩ := approximants A a
      refine ⟨F,hf,?_⟩
      simpa only [Specs.schattenInftyNormValue, sub_self, norm_zero] using
        ((tendsto_const_nhds (x := A)).sub hl).norm
    · intro B b A _
      obtain ⟨hb,eq⟩ := adjMem b
      rw [← eq]
      exact schattenHolderRightInfty B.adjoint A hb (Set.mem_univ _)
    · intro L C hc add sm bd
      obtain ⟨B,_,_,ht,_,hproj⟩ := cr L C hc add sm bd
      obtain ⟨hb,hm⟩ := idealCompactness B 1 C le_rfl hc hproj
      exact ⟨B,hb,hm,ht⟩

end FourVolumeAnalysis.AN09

universe v8_closure_e2c01442fe926190_u0 v8_closure_e2c01442fe926190_u1
theorem _root_.«FourVolumeAnalysis».«AN09».«schattenTraceDuality» : _root_.«FourVolumeAnalysis».«AN09».«Specs».«schattenTraceDuality».{v8_closure_e2c01442fe926190_u0, v8_closure_e2c01442fe926190_u1} :=
  @_root_.«FourVolumeAnalysis».«AN09».«schattenTraceDuality_conditional».{v8_closure_e2c01442fe926190_u0, v8_closure_e2c01442fe926190_u1} (@_root_.«FourVolumeAnalysis».«AN09».«schattenRepresenter».{v8_closure_e2c01442fe926190_u0, v8_closure_e2c01442fe926190_u1}) (@_root_.«FourVolumeAnalysis».«AN09».«compactRepresenter».{v8_closure_e2c01442fe926190_u0, v8_closure_e2c01442fe926190_u1})
