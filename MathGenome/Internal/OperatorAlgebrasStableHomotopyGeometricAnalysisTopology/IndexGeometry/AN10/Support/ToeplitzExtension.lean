import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.ToeplitzExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C02.Homomorphisms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Compacts
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.ShiftSpectrum
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.CompactIdeal
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Fredholm.AtkinsonParametrices
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

noncomputable section
namespace IndexGeometry.AN10.ToeplitzExtension
open Spec Compacts FourVolumeAnalysis.AN09
open scoped Topology
set_option maxHeartbeats 800000
abbrev E : Op := Compacts.e11

lemma initial : star S * S = 1 :=
  ContinuousLinearMap.ext backwardShift_forwardShift

lemma defect : 1 - S * star S = E := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext n
  change x n - forwardShift (backwardShift x) n = (lp.single 2 0 (x 0) : SequenceSpace) n
  cases n <;> simp

lemma units (i j : ℕ) (x : SequenceSpace) :
    (S ^ i * E * star S ^ j) x = (lp.single 2 i (x j) : SequenceSpace) := by
  have h (n : ℕ) : ((star S ^ j) x) n = x (n+j) := by
    induction j generalizing n with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ']
      change backwardShift _ n = _
      rw [backwardShift_apply]
      exact (ih (n+1)).trans (congrArg (fun m => x m) (by omega))
  change (S ^ i) (lp.single 2 0 (((star S ^ j) x) 0)) = _
  rw [h, zero_add]
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, forwardShift_single]

open InnerProductSpace
lemma single_induction (P : SequenceSpace → Prop) (hc : IsClosed {v | P v})
    (h0 : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (i : ℕ) (a : ℂ), P (lp.single 2 i a)) (x : SequenceSpace) : P x := by
  apply hc.mem_of_tendsto (lp.hasSum_single (by simp) x)
  apply Filter.Eventually.of_forall
  intro s
  change P (∑ i ∈ s, lp.single 2 i (x i))
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact ha _ _ (hs _ _) ih

lemma rank_mem (x y : SequenceSpace) : rankOne ℂ x y ∈ T := by
  have hc := StarAlgebra.elemental.isClosed ℂ S
  refine single_induction (fun v => rankOne ℂ v y ∈ T)
    (hc.preimage (by fun_prop : Continuous (fun v : SequenceSpace => rankOne ℂ v y)))
    (by simp) (fun u v hu hv => by simpa using add_mem hu hv) ?_ x
  intro i a
  refine single_induction (fun v => rankOne ℂ (lp.single 2 i a : SequenceSpace) v ∈ T)
    (hc.preimage (ContinuousLinearMap.continuous _)) (by simp)
    (fun u v hu hv => by simpa using add_mem hu hv) ?_ y
  intro j b
  have he : E ∈ T := defect ▸ (sub_mem (one_mem T) (mul_mem generator.property
    (star_mem generator.property)) : 1 - S * star S ∈ T)
  have h : rankOne ℂ (lp.single 2 i a : SequenceSpace) (lp.single 2 j b : SequenceSpace) =
      (star b * a) • (S ^ i * E * star S ^ j) := by
    apply ContinuousLinearMap.ext
    intro w
    rw [rankOne_apply, lp.inner_single_left, smul_apply, units,
      ← lp.single_smul, ← lp.single_smul]
    congr 1
    simp [mul_comm, mul_left_comm]
  rw [h]
  exact T.smul_mem (mul_mem (mul_mem (pow_mem generator.property _) he)
    (pow_mem (star_mem generator.property) _)) _

lemma compacts_mem (k : Op) (hk : IsCompactOperator k) : k ∈ T := by
  refine closure_minimal ?_ (StarAlgebra.elemental.isClosed ℂ S) (compact_approximation k hk)
  intro f hf
  let V := LinearMap.range f.toLinearMap
  let : FiniteDimensional ℂ V := hf
  let b := stdOrthonormalBasis ℂ V
  have he : f = ∑ i, rankOne ℂ (b i).val (f.adjoint (b i).val) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [sum_apply]
    simp_rw [rankOne_apply, ContinuousLinearMap.adjoint_inner_left]
    have h := congrArg V.subtype (b.sum_repr ⟨f x, x, rfl⟩)
    rw [map_sum] at h
    simp_rw [map_smul, OrthonormalBasis.repr_apply_apply] at h
    exact h.symm
  rw [he]
  exact sum_mem fun _ _ => rank_mem _ _

lemma unital_quotient {A B : Type} [CStarAlgebra A] [NonUnitalCStarAlgebra B]
    (p : A →⋆ₙₐ[ℂ] B) (hp : Function.Surjective p) (K : A → Prop) (hK : ∀ a, p a = 0 ↔ K a) :
    ∃ _ : CStarAlgebra B, ∃ q : A →⋆ₐ[ℂ] B, (∀ a, q a = p a) ∧ (∀ a, q a = 0 ↔ K a) := by
  let : NormedRing B :=
    { (inferInstance : NonUnitalNormedRing B) with
      one := p 1
      one_mul := by
        intro x
        obtain ⟨a,rfl⟩ := hp x
        exact (map_mul p 1 a).symm.trans (congrArg p (one_mul a))
      mul_one := by
        intro x
        obtain ⟨a,rfl⟩ := hp x
        exact (map_mul p a 1).symm.trans (congrArg p (mul_one a))
      natCast := fun n => n • p 1
      intCast := fun n => n • p 1
      natCast_zero := zero_smul _ _
      natCast_succ := fun n => succ_nsmul _ _
      intCast_ofNat := fun n => natCast_zsmul _ _
      intCast_negSucc := fun n => negSucc_zsmul _ _ }
  let : Algebra ℂ B := Algebra.ofModule smul_mul_assoc mul_smul_comm
  let : CStarAlgebra B := { (inferInstance : NonUnitalCStarAlgebra B),
    (inferInstance : NormedRing B), (inferInstance : Algebra ℂ B) with }
  exact ⟨inferInstance, { p with map_one' := rfl
                                 commutes' := fun c => by
                                   rw [Algebra.algebraMap_eq_smul_one]
                                   exact map_smul p c 1 }, (fun _ => rfl), hK⟩

lemma calkin : ∃ B : Type, ∃ _ : CStarAlgebra B, ∃ q : Op →⋆ₐ[ℂ] B,
    Function.Surjective q ∧ (∀ a, q a = 0 ↔ IsCompactOperator a) := by
  let := ExpandedFA.CStar.Quotient.quotientCStarAlgebra compactIdeal
  let p := Quotient.Spec.projection Op compactIdeal
  have h := Quotient.properties Op compactIdeal
  obtain ⟨inst,q,hq,hker⟩ := unital_quotient p h.1 (fun a => IsCompactOperator a) h.2.2.1
  refine ⟨_,inst,q,?_,?_⟩
  · intro b
    obtain ⟨a,ha⟩ := h.1 b
    exact ⟨a,(hq a).trans ha⟩
  · exact hker

variable {B : Type} [CStarAlgebra B] (q : Op →⋆ₐ[ℂ] B)
  (hs : Function.Surjective q) (hk : ∀ a, q a = 0 ↔ IsCompactOperator a)

include hk in
lemma shift_unitary : q S ∈ unitary B := by
  have he : q E = 0 := (hk E).mpr
    ((isCompactOperator_of_locallyCompactSpace_dom
      (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 0)).clm_comp
        (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 0))
  rw [← defect, map_sub, map_one, map_mul, map_star] at he
  exact ⟨by rw [← map_star, ← map_mul, initial, map_one], (sub_eq_zero.mp he).symm⟩

include hs hk in
lemma shift_spectrum : spectrum ℂ (q S) = Metric.sphere (0 : ℂ) 1 := by
  refine Set.Subset.antisymm (spectrum.subset_circle_of_unitary (shift_unitary q hk)) ?_
  intro w hw
  have hc := (shiftCircle w (by simpa [Metric.mem_sphere] using hw)).2
  rw [spectrum.mem_iff]
  intro hu
  let A : Op := S - w • (1 : Op)
  have hu' : IsUnit (q A) := by
    unfold A
    rw [map_sub, map_smul, map_one, ← Algebra.algebraMap_eq_smul_one, ← neg_sub]
    exact hu.neg
  obtain ⟨u,hu⟩ := hu'
  obtain ⟨R,hr⟩ := hs (↑u⁻¹)
  have hl : IsCompactOperator (R*A-1 : Op) := (hk _).mp (by
    rw [map_sub, map_mul, hr, ← hu, Units.inv_mul, map_one, sub_self])
  have hd : IsCompactOperator (A*R-1 : Op) := (hk _).mp (by
    rw [map_sub, map_mul, hr, ← hu, Units.mul_inv, map_one, sub_self])
  have hf := (ExpandedFA.Fredholm.atkinson_compact_parametrix A).mpr
    ⟨R, (compact_iff_unitBall _).mp hl, (compact_iff_unitBall _).mp hd⟩
  have closed : IsClosed (Set.range A) := hf.1
  exact hc.2.2 (fun y => closed.closure_subset (hc.2.1 y))

open scoped CStarAlgebra

lemma image_T : (q.comp T.subtype).range = StarAlgebra.elemental ℂ (q S) := by
  let U := StarAlgebra.elemental ℂ (q S)
  have h : T ≤ U.comap q := StarAlgebra.elemental.le_of_mem
    ((StarAlgebra.elemental.isClosed ℂ (q S)).preimage (map_continuous q))
    (StarAlgebra.elemental.self_mem ℂ (q S))
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact h x.property
  · apply StarAlgebra.elemental.le_of_mem
    · have : IsClosed (T : Set Op) := StarAlgebra.elemental.isClosed ℂ S
      exact ExpandedFA.CStar.AutomaticHomomorphismControl.closed_range T B
        (q.comp T.subtype).toNonUnitalStarAlgHom
    · exact ⟨generator,rfl⟩

lemma circle_calc (u : B) (hn : IsStarNormal u)
    (he : spectrum ℂ u = Metric.sphere (0 : ℂ) 1) :
    ∃ F : C(Circle, ℂ) →⋆ₐ[ℂ] B, Function.Injective F ∧
      F.range = StarAlgebra.elemental ℂ u ∧ F z = u := by
  have h : ∃ F : C(spectrum ℂ u, ℂ) →⋆ₐ[ℂ] B, Function.Injective F ∧
      F.range = StarAlgebra.elemental ℂ u ∧
      F ((ContinuousMap.id ℂ).restrict (spectrum ℂ u)) = u :=
    ⟨cfcHom hn, cfcHom_injective hn, range_cfcHom ℂ hn, cfcHom_id hn⟩
  rw [he] at h
  exact h

theorem extension : Spec.extension := by
  refine ⟨initial, defect, units, compacts_mem, ?_⟩
  obtain ⟨B, inst, q, hs, hk⟩ := calkin
  have hu := shift_unitary q hk
  have hn : IsStarNormal (q S) := ⟨hu.1.trans hu.2.symm⟩
  obtain ⟨F,hi,hr,hz⟩ := circle_calc (q S) hn (shift_spectrum q hs hk)
  let e := StarAlgEquiv.ofInjective F hi
  let p := q.comp T.subtype
  have he : p.range = F.range := (image_T q).trans hr.symm
  let r := p.codRestrict F.range (fun a => he ▸ (show p a ∈ p.range from ⟨a,rfl⟩))
  let π := e.symm.toStarAlgHom.comp r
  have hp (a : T) : F (π a) = q a.val :=
    congrArg Subtype.val (e.apply_symm_apply (r a))
  have hg : π generator = z := hi ((hp generator).trans hz.symm)
  refine ⟨π, ?_, ?_, hg, ?_⟩
  · intro f
    have h : F f ∈ p.range := he.symm ▸ (show F f ∈ F.range from ⟨f,rfl⟩)
    obtain ⟨a,ha⟩ := h
    exact ⟨a, hi ((hp a).trans ha)⟩
  · intro a
    rw [← hi.eq_iff, hp, map_zero, hk]
  · rw [hg, ContinuousMap.spectrum_eq_range]
    exact Set.Subset.antisymm (by rintro _ ⟨w,rfl⟩; exact w.property)
      (fun w hw => ⟨⟨w,hw⟩,rfl⟩)

end IndexGeometry.AN10.ToeplitzExtension
