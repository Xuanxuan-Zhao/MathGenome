import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFirstMixed
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GMixedCoefficients
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.D01_01
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section
open MeasureTheory Set Filter
open scoped Pointwise Topology
namespace A056.Geometry
open BMInterior
namespace FirstMixed
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {n : ℕ}

def path (K L : ConvexBody V) (t : ℝ) := (1-t) • K + t • L

@[simp] lemma start (K L : ConvexBody V) : path K L 0 = K := by
  simp [path, zero_scale]

def partialMix (A : Fin n → ConvexBody V) (L : ConvexBody V)
    (s : Finset (Fin n)) (t : ℝ) :=
  mixedVolume (fun j => if j ∈ s then path (A j) L t else A j)

@[simp] lemma at_zero (A : Fin n → ConvexBody V) (L : ConvexBody V)
    (s : Finset (Fin n)) : partialMix A L s 0 = mixedVolume A := by
  simp [partialMix]

lemma slot (hn : Module.finrank ℝ V = n) (A : Fin n → ConvexBody V)
    (j : Fin n) (B : ConvexBody V) (c : ℝ) (hc : 0 ≤ c) :
    mixedVolume (Function.update A j (c • B)) =
      c * mixedVolume (Function.update A j B) := by
  simpa only [Function.update_self, Function.update_idem] using
    mixedVolume_smul hn (Function.update A j B) j c hc

lemma deriv_partial (hn : Module.finrank ℝ V = n) (A : Fin n → ConvexBody V)
    (L : ConvexBody V) (s : Finset (Fin n)) :
    HasDerivWithinAt (partialMix A L s)
      (∑ j ∈ s, (mixedVolume (Function.update A j L) - mixedVolume A)) (Ioi 0) 0 := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    unfold partialMix
    simpa using (hasDerivWithinAt_const (0 : ℝ) (Ioi 0) (mixedVolume A))
  | insert j s hj ih =>
    have ht : HasDerivWithinAt (fun t : ℝ => t) 1 (Ioi 0) 0 :=
      (hasDerivAt_id' _).hasDerivWithinAt
    have hd := (((hasDerivWithinAt_const (0 : ℝ) (Ioi 0) (1 : ℝ)).sub ht).mul (ih A)).add
      (ht.mul (ih (Function.update A j L)))
    simp only [Pi.sub_apply, at_zero, zero_sub, sub_zero, one_mul, zero_mul, add_zero] at hd
    rw [Finset.sum_insert hj, show mixedVolume (Function.update A j L) - mixedVolume A +
      (∑ k ∈ s, (mixedVolume (Function.update A k L) - mixedVolume A)) =
      (-1) * mixedVolume A + (∑ k ∈ s, (mixedVolume (Function.update A k L) - mixedVolume A)) +
        mixedVolume (Function.update A j L) by ring]
    apply hd.congr_of_eventuallyEq
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht'
      let F := fun k => if k ∈ s then path (A k) L t else A k
      have e : partialMix A L (insert j s) t =
          mixedVolume (Function.update F j (path (A j) L t)) := by
        unfold partialMix
        congr 1
        funext k
        by_cases h : k = j <;> simp [F, h]
      have g : partialMix (Function.update A j L) L s t =
          mixedVolume (Function.update F j L) := by
        unfold partialMix
        congr 1
        funext k
        by_cases h : k = j <;> simp [F, h, hj]
      change partialMix A L (insert j s) t =
        (1-t) * partialMix A L s t + t * partialMix (Function.update A j L) L s t
      rw [e, g, path, mixedVolume_add hn, slot hn _ _ _ _ (sub_nonneg.mpr ht'.2.le),
        slot hn _ _ _ _ ht'.1.le, show Function.update F j (A j) = F by
          simpa [show F j = A j by simp [F,hj]] using Function.update_eq_self j F]
      rfl
    · simp

lemma volume_deriv (hn : Module.finrank ℝ V = n) (K L : ConvexBody V) (i : Fin n) :
    HasDerivWithinAt (fun t => volume.real (path K L t : Set V))
      ((n : ℝ) * (mixedVolume (Function.update (fun _ : Fin n => K) i L) -
        volume.real (K : Set V))) (Ioi 0) 0 := by
  let A := fun _ : Fin n => K
  have he (j : Fin n) : mixedVolume (Function.update A j L) =
      mixedVolume (Function.update A i L) := by
    rw [← mixedVolume_symmetric hn (Function.update A i L) (Equiv.swap i j)]
    congr 1
    funext k
    by_cases h : k = j
    · simp [h]
    · have ne : Equiv.swap i j k ≠ i := by
        simpa only [Equiv.swap_apply_right] using (Equiv.swap i j).injective.ne h
      simp [Function.comp, ne, h, A]
  have hd := deriv_partial hn A L Finset.univ
  have hfun : partialMix A L Finset.univ = fun t => volume.real (path K L t : Set V) := by
    funext t
    simp [partialMix, A, mixedVolume_diagonal hn]
  rw [hfun] at hd
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hd
  simpa only [A, mixedVolume_diagonal hn] using hd

lemma root_bound (hd : 1 ≤ Module.finrank ℝ V) (K L : ConvexBody V)
    (hi : (interior (K : Set V)).Nonempty) (d : ℝ)
    (h : HasDerivWithinAt (fun t => R (path K L t)) d (Ioi 0) 0) :
    R L - R K ≤ d ∧ (R L - R K = d ↔
      (∃ a : ℝ, 0 < a ∧ ∃ b : V,
        (L : Set V) = (fun x : V => a • x + b) '' (K : Set V)) ∨
      ∃ x : V, (L : Set V) = {x}) := by
  haveI : Nontrivial V := Module.finrank_pos_iff.mp hd
  have lim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp h
  let C := path K L (1/2)
  have lower : (1-1/2) * R K + (1/2) * R L ≤ R C :=
    (brunn_minkowski hd K L (1/2) (by constructor <;> norm_num)).1
  have upper : 2 * (R C - R K) ≤ d := by
    apply ge_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num)] with t ht
    obtain ⟨ht, hu⟩ := ht
    have hs : 2*t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have e : path K C (2*t) = path K L t := by
      apply eq_support
      intro u _
      dsimp only [C, path]
      rw [support_add, support_smul _ _ (sub_nonneg.mpr hs.2), support_smul _ _ hs.1,
        support_add, support_smul _ _ (by norm_num : (0:ℝ) ≤ 1-1/2),
        support_smul _ _ (by norm_num : (0:ℝ) ≤ 1/2), support_add,
        support_smul _ _ (by linarith : 0 ≤ 1-t), support_smul _ _ ht.le]
      ring
    have bm : (1-2*t) * R K + 2*t * R C ≤ R (path K C (2*t)) :=
      (brunn_minkowski hd K C _ hs).1
    rw [e] at bm
    rw [slope_def_field, sub_zero, le_div_iff₀ ht]
    simp only [start]
    linarith
  refine ⟨by linarith, ?_, ?_⟩
  · intro he
    have eq : (1-1/2) * R K + (1/2) * R L = R C := by linarith
    have bm := (brunn_minkowski hd K L (1/2) (by constructor <;> norm_num)).2
      (by constructor <;> norm_num)
    by_cases hj : (interior (L : Set V)).Nonempty
    · exact Or.inl ((bm.1 hi hj).mp eq)
    · exact Or.inr ((bm.2.1 hi hj).mp eq)
  · intro hc
    apply tendsto_nhds_unique _ lim
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have eq : (1-t) * R K + t * R L = R (path K L t) := by
      rcases hc with ⟨a,ha,b,hb⟩ | ⟨x,hx⟩
      · have el : L = a • K + pt b := SetLike.ext' (hb.trans (coe_copy K a b).symm)
        rw [el]
        exact hom_eq hd K ha b ⟨ht.1.le, ht.2.le⟩
      · have hj : ¬ (interior (L : Set V)).Nonempty := by simp [hx, interior_singleton]
        exact ((BMBody.mixed hd K L hi hj (sub_pos.mpr ht.2) ht.1).2).mpr ⟨x,hx⟩
    rw [slope_def_field, sub_zero, eq_div_iff ht.1.ne']
    simp only [start, ← eq]
    ring

end FirstMixed

open FirstMixed in
theorem first_mixed : GFirstMixedSpec.first_mixed := by
  intro V _ _ _ _ _ n hn hn2 K L hi i
  let v := volume.real (K : Set V)
  let A := v ^ (((n : ℝ) - 1) / n)
  let M := mixedVolume (Function.update (fun _ : Fin n => K) i L)
  have hv : 0 < v := positive K hi
  have ha : 0 < A := Real.rpow_pos_of_pos hv _
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hprod : R K * A = v := by
    unfold R A v
    rw [hn, ← Real.rpow_add hv, show 1 / (n : ℝ) + ((n : ℝ) - 1) / n = 1 by
      field_simp
      <;> ring, Real.rpow_one]
  have hd : HasDerivWithinAt (fun t => R (path K L t)) ((M-v)/A) (Ioi 0) 0 := by
    have h := (volume_deriv hn K L i).rpow_const (p := 1 / (n : ℝ))
      (Or.inl (by rw [start]; exact hv.ne'))
    rw [start, show 1 / (n : ℝ) - 1 = -(((n : ℝ) - 1) / n) by
      field_simp
      <;> ring, Real.rpow_neg hv.le] at h
    unfold R
    rw [hn]
    convert h using 1
    change (M-v)/A = (n : ℝ) * (M-v) * (1 / (n : ℝ)) * A⁻¹
    field_simp
  have res := root_bound (by omega : 1 ≤ Module.finrank ℝ V) K L hi _ hd
  rw [le_div_iff₀ ha, eq_div_iff ha.ne', sub_mul, hprod, sub_le_sub_iff_right,
    sub_left_inj, mul_comm (R L)] at res
  unfold R at res
  rw [hn] at res
  exact res

end A056.Geometry
