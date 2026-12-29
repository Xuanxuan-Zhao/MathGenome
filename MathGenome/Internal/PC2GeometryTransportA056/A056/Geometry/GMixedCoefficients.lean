import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMixedCoefficients
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolarization
import Batteries.Tactic.OpenPrivate

open MeasureTheory
open scoped Pointwise
noncomputable section
universe u v
namespace A056.Geometry
open private average perm_mean from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolarization

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {n : ℕ}
variable {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

private lemma transport (hn : Module.finrank ℝ V = n)
    (e : V ≃ₗᵢ[ℝ] W) (K : Fin n → ConvexBody V) (L : Fin n → ConvexBody W)
    (b : Fin n → W) (h : ∀ i, (L i : Set W) = (fun x => e x + b i) '' (K i : Set V)) :
    mixedVolume L = mixedVolume K := by
  have hw := e.toLinearEquiv.finrank_eq.symm.trans hn
  rw [average hw L (fun f => mixedVolume (K ∘ f)) ?_]
  · simp_rw [mixedVolume_symmetric hn]
    exact perm_mean _ _
  intro t ht
  rw [← mixedVolume_expansion hn K t ht]
  have hs (s : Finset (Fin n)) :
      ((∑ i ∈ s, t i • L i : ConvexBody W) : Set W) =
      e '' ((∑ i ∈ s, t i • K i : ConvexBody V) : Set V) + {∑ i ∈ s, t i • b i} := by
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | @insert i s hi ih =>
      have one : ((t i • L i : ConvexBody W) : Set W) =
          e '' ((t i • K i : ConvexBody V) : Set V) + {t i • b i} := by
        rw [ConvexBody.coe_smul, h, ConvexBody.coe_smul, Set.add_singleton]
        change (t i • ·) '' _ = _ '' (e '' ((t i • ·) '' _))
        simp only [Set.image_image, smul_add, map_smul]
      simp only [Finset.sum_insert hi, ConvexBody.coe_add, ih, one, Set.image_add]
      rw [add_add_add_comm, Set.singleton_add_singleton]
  unfold Measure.real
  rw [hs, Set.add_singleton, Set.image_add_right, measure_preimage_add_right,
    show e '' ((∑ i, t i • K i : ConvexBody V) : Set V) =
      e.symm ⁻¹' ((∑ i, t i • K i : ConvexBody V) : Set V) by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          simpa using hy
        · exact fun hx => ⟨e.symm x, hx, e.apply_symm_apply x⟩,
    e.symm.measurePreserving.measure_preimage
      (ConvexBody.isCompact _).measurableSet.nullMeasurableSet]

theorem mixedVolume_rigidMotion (hn : Module.finrank ℝ V = n)
    {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (e : V ≃ₗᵢ[ℝ] W) (b : W) (K : Fin n → ConvexBody V) (L : Fin n → ConvexBody W)
    (h : ∀ i, (L i : Set W) = (fun x => e x + b) '' (K i : Set V)) :
    mixedVolume L = mixedVolume K :=
  transport hn e K L (fun _ => b) h

theorem mixedVolume_translate (hn : Module.finrank ℝ V = n)
    (K L : Fin n → ConvexBody V) (b : Fin n → V)
    (h : ∀ i, (L i : Set V) = (fun x => x + b i) '' (K i : Set V)) :
    mixedVolume L = mixedVolume K :=
  transport hn (LinearIsometryEquiv.refl ℝ V) K L b h

theorem mixedVolume_smul (hn : Module.finrank ℝ V = n)
    (K : Fin n → ConvexBody V) (i : Fin n) (c : ℝ) (hc : 0 ≤ c) :
    mixedVolume (Function.update K i (c • K i)) = c * mixedVolume K := by
  let a := fun j : Fin n => if j = i then c else (1 : ℝ)
  rw [average hn _ (fun f => (∏ j, a (f j)) * mixedVolume (K ∘ f)) ?_]
  · have ha : ∏ j, a j = c := by simp [a]
    simp_rw [Equiv.prod_comp _ a, ha, mixedVolume_symmetric hn]
    exact perm_mean _ _
  intro t ht
  have eq : ∑ j, t j • Function.update K i (c • K i) j = ∑ j, (t j * a j) • K j := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i <;> simp [h, a, mul_smul]
  rw [eq, mixedVolume_expansion hn K (fun j => t j * a j)
    (fun j => mul_nonneg (ht j) (by unfold a; split <;> positivity))]
  simp only [Finset.prod_mul_distrib, mul_assoc]

private def collapseSlot (i : Fin n) : Fin (n+1) → Fin n := Fin.cons i id

-- A permutation visits i just once, so it has two lifts through the collapse.
private lemma lifts (i : Fin n) (e : Equiv.Perm (Fin n)) (g : Fin n → Fin (n+1)) :
    collapseSlot i ∘ g = ⇑e ↔
    g = Fin.succ ∘ e ∨ g = Function.update Fin.succ i 0 ∘ e := by
  constructor
  · intro h
    have aux (j : Fin n) : g j = (e j).succ ∨ (g j = 0 ∧ e j = i) := by
      have hj : collapseSlot i (g j) = e j := congrFun h j
      generalize g j = k at *
      cases k using Fin.cases with
      | zero => exact Or.inr ⟨rfl, hj.symm⟩
      | succ k =>
        have hk : k = e j := hj
        exact Or.inl (congrArg Fin.succ hk)
    by_cases hz : g (e.symm i) = 0
    · right
      funext j
      by_cases hj : e j = i
      · have he : j = e.symm i := e.injective (hj.trans (e.apply_symm_apply i).symm)
        simp [he, hz]
      · simp [hj, (aux j).resolve_right (fun h => hj h.2)]
    · left
      funext j
      exact (aux j).resolve_right fun h => hz (by rw [← h.2, e.symm_apply_apply, h.1])
  · rintro (rfl|rfl)
    · rfl
    · funext j
      by_cases hj : e j = i <;> simp [hj, collapseSlot]

theorem mixedVolume_add (hn : Module.finrank ℝ V = n)
    (K : Fin n → ConvexBody V) (i : Fin n) (A B : ConvexBody V) :
    mixedVolume (Function.update K i (A + B)) =
      mixedVolume (Function.update K i A) + mixedVolume (Function.update K i B) := by
  classical
  let L : Fin (n+1) → ConvexBody V := Fin.cons B (Function.update K i A)
  let p := collapseSlot i
  let D (f : Fin n → Fin n) := ∑ g : Fin n → Fin (n+1),
    if p ∘ g = f then mixedVolume (L ∘ g) else 0
  have hd (e : Equiv.Perm (Fin n)) : D e =
      mixedVolume (Function.update K i A) + mixedVolume (Function.update K i B) := by
    let a := Fin.succ ∘ e
    let b := Function.update Fin.succ i 0 ∘ e
    have hab : a ≠ b := by
      intro h
      have := congrFun h (e.symm i)
      simp [a,b] at this
    have ha : p ∘ a = ⇑e := (lifts i e a).mpr (.inl rfl)
    have hb : p ∘ b = ⇑e := (lifts i e b).mpr (.inr rfl)
    have la : L ∘ a = Function.update K i A ∘ e := rfl
    have lb : L ∘ b = Function.update K i B ∘ e := by
      funext j
      by_cases hj : e j = i <;> simp [L,b,hj, Ne.symm (Fin.succ_ne_zero i)]
    unfold D
    rw [← Finset.sum_subset (Finset.subset_univ {a,b}) ?_, Finset.sum_pair hab,
      if_pos ha, if_pos hb, la, lb, mixedVolume_symmetric hn, mixedVolume_symmetric hn]
    intro g _ hg
    exact if_neg (fun h => hg (by simpa [a,b] using (lifts i e g).mp h))
  rw [average hn _ D ?_]
  · simp_rw [hd]
    exact perm_mean _ _
  intro t ht
  have eq : ∑ j, t j • Function.update K i (A+B) j =
      ∑ j, t (p j) • L j := by
    rw [Fin.sum_univ_succ]
    change _ = t i • B + ∑ j, t j • Function.update K i A j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => t j • Function.update K i A j) (Finset.mem_univ i)]
    simp only [Function.update_self, smul_add]
    rw [add_comm (t i • A), add_assoc]
    congr 2
    apply Finset.sum_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  rw [eq, mixedVolume_expansion hn L (fun j => t (p j)) (fun j => ht _)]
  unfold D
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun f g => (∏ j, t (f j)) *
    (if p ∘ g = f then mixedVolume (L ∘ g) else 0))]
  simp [Function.comp_def, mul_ite]
end A056.Geometry
