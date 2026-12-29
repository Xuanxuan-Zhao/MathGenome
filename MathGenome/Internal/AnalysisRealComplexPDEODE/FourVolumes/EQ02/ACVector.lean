import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ACVector
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D01_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACCurves
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace FourVolumes.EQ02.ACVector
universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem ac_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (h : ∀ i, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (∑ i ∈ s, f i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (LipschitzWith.const (0 : E)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem ac_coordinates :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {ι : Type w} [Fintype ι] (e : E ≃ₗ[ℝ] (ι → F)) {x : ℝ → E} {a b : ℝ},
    AbsolutelyContinuousOnInterval x a b ↔
      ∀ i, AbsolutelyContinuousOnInterval (fun t => e (x t) i) a b := by
  intro E _ _ _ F _ _ _ ι _ e x a b
  classical
  constructor
  · intro h i
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F) i).comp
      e.toContinuousLinearEquiv.toContinuousLinearMap).lipschitz.comp_absolutelyContinuousOnInterval h
  intro h
  let f := fun i t => (ContinuousLinearMap.single ℝ (fun _ : ι => F) i) (e (x t) i)
  have hf : ∀ i, AbsolutelyContinuousOnInterval (f i) a b := fun i =>
    (ContinuousLinearMap.single ℝ (fun _ : ι => F) i).lipschitz.comp_absolutelyContinuousOnInterval (h i)
  have he : (∑ i, f i) = e ∘ x := by
    funext t j
    simp [f, Finset.sum_apply, Pi.single_apply]
  have hh := ac_sum Finset.univ f hf
  rw [he] at hh
  apply (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.lipschitz.comp_absolutelyContinuousOnInterval hh).congr
  intro t _
  exact e.symm_apply_apply _

theorem ac_complex_coordinates :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type v} [Fintype ι] (e : E ≃ₗ[ℝ] (ι → ℂ)) {x : ℝ → E} {a b : ℝ},
    AbsolutelyContinuousOnInterval x a b ↔
      ∀ i, AbsolutelyContinuousOnInterval (fun t => (e (x t) i).re) a b ∧
        AbsolutelyContinuousOnInterval (fun t => (e (x t) i).im) a b := by
  intro E _ _ _ ι _ e x a b
  rw [ac_coordinates e]
  apply forall_congr'
  intro i
  constructor
  · exact fun h => ⟨Complex.reCLM.lipschitz.comp_absolutelyContinuousOnInterval h,
      Complex.imCLM.lipschitz.comp_absolutelyContinuousOnInterval h⟩
  rintro ⟨hr, hi⟩
  have r := Complex.ofRealCLM.lipschitz.comp_absolutelyContinuousOnInterval hr
  have j := Complex.ofRealCLM.lipschitz.comp_absolutelyContinuousOnInterval hi
  apply (r.add (j.const_smul Complex.I)).congr
  intro t _
  change ((e (x t) i).re : ℂ) + Complex.I * ((e (x t) i).im : ℂ) = _
  rw [mul_comm, Complex.re_add_im]

theorem ac_matrix :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : Type v} {n : Type w} [Fintype m] [Fintype n]
    (e : E ≃ₗ[ℝ] (m → n → ℝ)) {x : ℝ → E} {a b : ℝ},
    AbsolutelyContinuousOnInterval x a b ↔
      ∀ i j, AbsolutelyContinuousOnInterval (fun t => e (x t) i j) a b := by
  intro E _ _ _ m n _ _ e x a b
  rw [ac_coordinates e]
  exact forall_congr' fun i => ac_coordinates (LinearEquiv.refl ℝ (n → ℝ))

theorem ac_complex_matrix :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : Type v} {n : Type w} [Fintype m] [Fintype n]
    (e : E ≃ₗ[ℝ] (m → n → ℂ)) {x : ℝ → E} {a b : ℝ},
    AbsolutelyContinuousOnInterval x a b ↔
      ∀ i j, AbsolutelyContinuousOnInterval (fun t => (e (x t) i j).re) a b ∧
        AbsolutelyContinuousOnInterval (fun t => (e (x t) i j).im) a b := by
  intro E _ _ _ m n _ _ e x a b
  rw [ac_coordinates e]
  exact forall_congr' fun i => ac_complex_coordinates (LinearEquiv.refl ℝ (n → ℂ))

theorem primitive_rebase :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {I : Set ℝ} {x v : ℝ → E} {s : ℝ}, s ∈ I →
    (∀ t ∈ I, IntervalIntegrable v volume s t ∧ x t = x s + ∫ r in s..t, v r) →
    PrimitiveOn I x v := by
  intro E _ _ _ I x v s _ h a ha b hb
  obtain ⟨ia, ea⟩ := h a ha
  obtain ⟨ib, eb⟩ := h b hb
  have i := ia.symm.trans ib
  exact ⟨i, by rw [ea, eb, add_assoc, intervalIntegral.integral_add_adjacent_intervals ia i]⟩

theorem primitive_change_velocity :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {I : Set ℝ} {x v w : ℝ → E}, OrdConnected I → PrimitiveOn I x v →
    v =ᵐ[volume.restrict I] w → PrimitiveOn I x w := by
  intro E _ _ _ I x v w hI h he a ha b hb
  have eq : v =ᵐ[volume.restrict (uIoc a b)] w :=
    ae_restrict_of_ae_restrict_of_subset (uIoc_subset_uIcc.trans (hI.uIcc_subset ha hb)) he
  obtain ⟨i, r⟩ := h a ha b hb
  exact ⟨i.congr_ae eq, by rw [← intervalIntegral.integral_congr_ae_restrict eq, r]⟩

private theorem ordered_primitive {x v : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (h : PrimitiveOn (uIcc a b) x v) :
    AbsolutelyContinuousOnInterval x a b ∧
      ∀ᵐ t ∂volume.restrict (uIcc a b), HasDerivAt x (v t) t := by
  rcases hab.eq_or_lt with rfl | hab
  · exact ⟨.rfl, by simp⟩
  rw [uIcc_of_le hab.le] at h ⊢
  let e := (Module.finBasis ℝ E).equivFun
  let p := fun i => (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (Module.finrank ℝ E) => ℝ) i).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have hc (i) : AbsolutelyContinuousOnInterval (fun t => e (x t) i) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt (fun r => e (x r) i) (e (v t) i) t := by
    have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
    have hi : IntegrableOn (fun t => p i (v t)) (Icc a b) :=
      (p i).integrable_comp ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp
        (h a ha b (right_mem_Icc.mpr hab.le)).1)
    have hr (t) (ht : t ∈ Icc a b) :
        p i (x t) = p i (x a) + ∫ r in a..t, p i (v r) := by
      obtain ⟨it, et⟩ := h a ha t ht
      rw [et, map_add, (p i).intervalIntegral_comp_comm it]
    exact ⟨(AN01.library_ac_iff_primitive hab).mpr ⟨_, hi, hr⟩,
      AN01.hasDerivAt_of_representation (F := fun t => p i (x t)) hab hi hr⟩
  refine ⟨(ac_coordinates e).mpr (fun i => (hc i).1), ?_⟩
  have hall := ae_all_iff.mpr (fun i => (hc i).2)
  filter_upwards [hall] with t ht
  have hd : HasDerivAt (e ∘ x) (e (v t)) t := hasDerivAt_pi.mpr ht
  have he : HasDerivAt (e.symm ∘ (e ∘ x)) (e.symm (e (v t))) t :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
  simpa [Function.comp_def] using he

theorem ac_of_primitive :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {x v : ℝ → E} {a b : ℝ}, IntervalIntegrable v volume a b →
    (∀ t ∈ uIcc a b, x t = x a + ∫ r in a..t, v r) →
    AbsolutelyContinuousOnInterval x a b ∧
      ∀ᵐ t ∂volume.restrict (uIcc a b), HasDerivAt x (v t) t := by
  intro E _ _ _ x v a b hi hr
  have h := primitive_rebase (x := x) (v := v) (left_mem_uIcc (a := a) (b := b))
    fun t ht => ⟨hi.mono_set (uIcc_subset_uIcc_left ht), hr t ht⟩
  rcases le_total a b with hab | hba
  · exact ordered_primitive hab h
  rw [uIcc_comm] at h ⊢
  exact ⟨(ordered_primitive hba h).1.symm, (ordered_primitive hba h).2⟩

private theorem ordered_recovery {x : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hx : AbsolutelyContinuousOnInterval x a b) :
    ∃ v, PrimitiveOn (uIcc a b) x v := by
  rcases hab.eq_or_lt with rfl | hab
  · exact ⟨fun _ => 0, by simp [PrimitiveOn]⟩
  rw [uIcc_of_le hab.le]
  let e := (Module.finBasis ℝ E).equivFun
  choose g hi hr using fun i =>
    (AN01.library_ac_iff_primitive hab).mp ((ac_coordinates e).mp hx i)
  let G := fun t i => g i t
  let L := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hG : IntegrableOn G (Icc a b) := integrable_pi_iff.mpr hi
  refine ⟨fun t => L (G t), primitive_rebase (left_mem_Icc.mpr hab.le) ?_⟩
  intro t ht
  have it : IntervalIntegrable G volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hG.mono_set (Icc_subset_Icc le_rfl ht.2))
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (L.integrable_comp (hG.mono_set (Icc_subset_Icc le_rfl ht.2))), ?_⟩
  have et : e (x t) = e (x a) + ∫ r in a..t, G r := by
    funext i
    let p := ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (Module.finrank ℝ E) => ℝ) i
    change e (x t) i = e (x a) i + p (∫ r in a..t, G r)
    rw [← p.intervalIntegral_comp_comm it]
    exact hr i t ht
  rw [L.intervalIntegral_comp_comm it]
  change x t = x a + e.symm _
  simpa using congrArg e.symm et

theorem ac_recovery :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {x : ℝ → E} {a b : ℝ}, AbsolutelyContinuousOnInterval x a b →
    ∃ v : ℝ → E, (∀ᵐ t ∂volume.restrict (uIcc a b), HasDerivAt x (v t) t) ∧
      PrimitiveOn (uIcc a b) x v := by
  intro E _ _ _ x a b hx
  have hp : ∃ v, PrimitiveOn (uIcc a b) x v := by
    rcases le_total a b with h | h
    · exact ordered_recovery h hx
    rw [uIcc_comm]
    exact ordered_recovery h hx.symm
  obtain ⟨v, hv⟩ := hp
  exact ⟨v, (ac_of_primitive (hv a left_mem_uIcc b right_mem_uIcc).1
    (fun t ht => (hv a left_mem_uIcc t ht).2)).2, hv⟩

theorem primitive_local :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {I J : Set ℝ} {x v : ℝ → E}, PrimitiveOn I x v → J ⊆ I →
    PrimitiveOn J x v ∧ LocallyACOn J x := by
  intro E _ _ _ I J x v h sub
  refine ⟨fun a ha b hb => h a (sub ha) b (sub hb), ?_⟩
  intro a b hab
  have ha := sub (hab left_mem_uIcc)
  exact (ac_of_primitive (h a ha b (sub (hab right_mem_uIcc))).1
    (fun t ht => (h a ha t (sub (hab ht))).2)).1

theorem primitive_join :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {I J : Set ℝ} {x y z v : ℝ → E} {s : ℝ}, s ∈ I → s ∈ J →
    PrimitiveOn I x v → PrimitiveOn J y v → x s = y s →
    EqOn z x I → EqOn z y J → PrimitiveOn (I ∪ J) z v ∧ LocallyACOn (I ∪ J) z := by
  intro E _ _ _ I J x y z v s si sj hx hy hs ex ey
  have hz : PrimitiveOn (I ∪ J) z v := by
    apply primitive_rebase (mem_union_left J si)
    intro t ht
    rw [ex si]
    rcases ht with hi | hj
    · rw [ex hi]
      exact hx s si t hi
    rw [hs, ey hj]
    exact hy s sj t hj
  exact primitive_local hz Subset.rfl

private theorem compact_segment {I : Set ℝ} (hI : OrdConnected I) {t : ℝ} (ht : t ∈ I) :
    ∃ a b : ℝ, t ∈ uIcc a b ∧ uIcc a b ⊆ I ∧ uIcc a b ∈ 𝓝[I] t := by
  have left : ∃ a ∈ I, a ≤ t ∧ Ici a ∈ 𝓝[I] t := by
    by_cases h : ∃ a ∈ I, a < t
    · obtain ⟨a, ha, hat⟩ := h
      exact ⟨a, ha, hat.le, nhdsWithin_le_nhds (Ici_mem_nhds hat)⟩
    exact ⟨t, ht, le_rfl, mem_of_superset self_mem_nhdsWithin
      (fun a ha => le_of_not_gt (fun he => h ⟨a, ha, he⟩))⟩
  have right : ∃ b ∈ I, t ≤ b ∧ Iic b ∈ 𝓝[I] t := by
    by_cases h : ∃ b ∈ I, t < b
    · obtain ⟨b, hb, htb⟩ := h
      exact ⟨b, hb, htb.le, nhdsWithin_le_nhds (Iic_mem_nhds htb)⟩
    exact ⟨t, ht, le_rfl, mem_of_superset self_mem_nhdsWithin
      (fun b hb => le_of_not_gt (fun he => h ⟨b, hb, he⟩))⟩
  obtain ⟨a, ha, hat, na⟩ := left
  obtain ⟨b, hb, htb, nb⟩ := right
  refine ⟨a, b, ?_, hI.uIcc_subset ha hb, ?_⟩
  · rw [uIcc_of_le (hat.trans htb)]
    exact ⟨hat, htb⟩
  rw [uIcc_of_le (hat.trans htb)]
  exact inter_mem na nb

theorem classical_of_ac :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {I : Set ℝ} {x v : ℝ → E}, OrdConnected I → LocallyACOn I x →
    (∀ᵐ t ∂volume.restrict I, HasDerivAt x (v t) t) → ContinuousOn v I →
    ContinuousOn x I ∧ ∀ t ∈ I, HasDerivWithinAt x (v t) I t := by
  intro E _ _ _ I x v hI hx hd hv
  have der (t) (ht : t ∈ I) : HasDerivWithinAt x (v t) I t := by
    obtain ⟨a, b, ht', sub, hn⟩ := compact_segment hI ht
    obtain ⟨w, hw, hp⟩ := ac_recovery (hx a b sub)
    have eq : w =ᵐ[volume.restrict (uIcc a b)] v := by
      filter_upwards [hw, ae_restrict_of_ae_restrict_of_subset sub hd] with r hr hr'
      exact hr.unique hr'
    have p := primitive_change_velocity ordConnected_uIcc hp eq
    have c := hv.mono sub
    have m : StronglyMeasurableAtFilter v (𝓝[uIcc a b] t) volume :=
      ⟨_, self_mem_nhdsWithin, c.aestronglyMeasurable measurableSet_uIcc⟩
    letI : Fact (t ∈ uIcc a b) := ⟨ht'⟩
    have d := intervalIntegral.integral_hasDerivWithinAt_right (s := uIcc a b)
      (p a left_mem_uIcc t ht').1 m (c t ht')
    apply HasDerivWithinAt.mono_of_mem_nhdsWithin _ hn
    exact (d.const_add (x a)).congr (fun r hr => (p a left_mem_uIcc r hr).2)
      (p a left_mem_uIcc t ht').2
  exact ⟨fun t ht => (der t ht).continuousWithinAt, der⟩

theorem primitive_concat :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {I J : Set ℝ} {x y v w : ℝ → E} {s : ℝ},
    OrdConnected I → OrdConnected J → I ∩ J = {s} →
    PrimitiveOn I x v → PrimitiveOn J y w → x s = y s →
    ∃ z u : ℝ → E, EqOn z x I ∧ EqOn z y J ∧
      u =ᵐ[volume.restrict I] v ∧ u =ᵐ[volume.restrict J] w ∧
      PrimitiveOn (I ∪ J) z u ∧ LocallyACOn (I ∪ J) z := by
  intro E _ _ _ I J x y v w s hI hJ meet hx hy same
  classical
  have hs : s ∈ I ∩ J := by rw [meet]; exact mem_singleton s
  have only {t} (hi : t ∈ I) (hj : t ∈ J) : t = s :=
    mem_singleton_iff.mp (meet ▸ (show t ∈ I ∩ J from ⟨hi, hj⟩) : t ∈ ({s} : Set ℝ))
  let z := I.piecewise x y
  let u := I.piecewise v w
  have ex : EqOn z x I := fun _ ht => piecewise_eq_of_mem _ _ _ ht
  have ey : EqOn z y J := by
    intro t ht
    by_cases hi : t ∈ I
    · rw [ex hi, only hi ht, same]
    exact piecewise_eq_of_notMem _ _ _ hi
  have ev : u =ᵐ[volume.restrict I] v := by
    filter_upwards [ae_restrict_mem hI.measurableSet] with t ht
    exact piecewise_eq_of_mem _ _ _ ht
  have ew : u =ᵐ[volume.restrict J] w := by
    have hn : ∀ᵐ t ∂volume.restrict J, t ≠ s := by simp [ae_iff]
    filter_upwards [ae_restrict_mem hJ.measurableSet, hn] with t ht hne
    exact piecewise_eq_of_notMem _ _ _ (fun hi => hne (only hi ht))
  exact ⟨z, u, ex, ey, ev, ew, primitive_join hs.1 hs.2
    (primitive_change_velocity hI hx ev.symm) (primitive_change_velocity hJ hy ew.symm)
    same ex ey⟩

end FourVolumes.EQ02.ACVector
