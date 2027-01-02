import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C05_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_05b
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_05

namespace PC2D1.FND06.C05_07
open PC2D1.FND05.SequenceTrees Spaces C04_01 Set
open scoped PC2D1.FND06.TreeOrder

private abbrev Y := Bool × Baire

private theorem noTransversal {P : Set (Cantor × Y)} (hc : IsClosed P)
    (hn : ¬ ∃ G, MeasurableSet G ∧ IsUniformization P G) :
    ∃ E : Setoid P, MeasurableSet {p : P × P | E.r p.1 p.2} ∧ Smooth E ∧
      ¬ ∃ T : Set P, MeasurableSet T ∧ ∀ p : P, ∃! q : P, q ∈ T ∧ E.r p q := by
  let π : P → Cantor := fun p => p.val.1
  have hm : Measurable π := measurable_fst.comp measurable_subtype_coe
  refine ⟨Setoid.ker π, measurableSet_eq_fun (hm.comp measurable_fst) (hm.comp measurable_snd),
    ⟨Cantor, inferInstance, inferInstance, π, hm, fun _ _ => Iff.rfl⟩, ?_⟩
  rintro ⟨T, hT, hrep⟩
  apply hn
  refine ⟨Subtype.val '' T, (MeasurableEmbedding.subtype_coe hc.measurableSet).measurableSet_image' hT,
    ?_, ?_⟩
  · rintro _ ⟨p, _, rfl⟩
    exact p.property
  · rintro x ⟨y, hy⟩
    let p : P := ⟨(x,y), hy⟩
    obtain ⟨q, ⟨hq, he⟩, hu⟩ := hrep p
    change x = q.val.1 at he
    refine ⟨q.val.2, ⟨q, hq, Prod.ext he.symm rfl⟩, ?_⟩
    rintro z ⟨r, hr, hrz⟩
    have eq : r = q := hu r ⟨hr, (congrArg Prod.fst hrz).symm⟩
    exact (congrArg Prod.snd hrz).symm.trans (congrArg (fun a : P => a.val.2) eq)

theorem price : Expected.price := by
  obtain ⟨A, B, hA, hB, hd, hsep⟩ := C02_05b.inseparable
  obtain ⟨F, hF, eF⟩ := (C02_01.analytic_iff_closed Aᶜ).mp hA
  obtain ⟨H, hH, eH⟩ := (C02_01.analytic_iff_closed Bᶜ).mp hB
  let tag : Cantor × Y → Bool := fun p => p.2.1
  let dropTag : Cantor × Y → Cantor × Baire := fun p => (p.1, p.2.2)
  have ct : Continuous tag := continuous_fst.comp continuous_snd
  have cd : Continuous dropTag := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  let P := (tag ⁻¹' {false} ∩ dropTag ⁻¹' F) ∪ (tag ⁻¹' {true} ∩ dropTag ⁻¹' H)
  have hc : IsClosed P :=
    ((isClosed_singleton.preimage ct).inter (hF.preimage cd)).union
      ((isClosed_singleton.preimage ct).inter (hH.preimage cd))
  have ht : dom P = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ A
    · have hb : x ∈ Bᶜ := fun hb => disjoint_left.mp hd hx hb
      rw [eH] at hb
      obtain ⟨⟨u,z⟩, hz, rfl⟩ := hb
      exact ⟨(true,z), Or.inr ⟨rfl,hz⟩⟩
    · have ha : x ∈ Aᶜ := hx
      rw [eF] at ha
      obtain ⟨⟨u,z⟩, hz, rfl⟩ := ha
      exact ⟨(false,z), Or.inl ⟨rfl,hz⟩⟩
  have hn : ¬ ∃ G, MeasurableSet G ∧ IsUniformization P G := by
    rintro ⟨G, hG, hsub, hu⟩
    rw [ht] at hu
    let S := G ∩ tag ⁻¹' {true}
    have hm : MeasurableSet S := hG.inter (ct.measurable (measurableSet_singleton true))
    have hi : InjOn Prod.fst S := by
      rintro ⟨x,y⟩ hy ⟨x',z⟩ hz (h : x = x')
      subst x'
      exact Prod.ext rfl ((hu x (mem_univ x)).unique hy.1 hz.1)
    apply hsep
    refine ⟨Prod.fst '' S, ?_, ?_, disjoint_left.mpr ?_⟩
    · rw [← BorelSpace.measurable_eq (α := Cantor)]
      exact (C01_05.image_isomorphism measurable_fst hm hi).1
    · intro x hx
      obtain ⟨y, hy, _⟩ := hu x (mem_univ x)
      refine ⟨(x,y), ⟨hy, ?_⟩, rfl⟩
      rcases hsub hy with h | h
      · have ha : x ∈ Aᶜ := eF.symm ▸ (show x ∈ Prod.fst '' F from ⟨(x,y.2), h.2, rfl⟩)
        exact (ha hx).elim
      · exact h.1
    · rintro _ ⟨p, ⟨hp, ht'⟩, rfl⟩ hb
      rcases hsub hp with h | h
      · have hf : tag p = false := h.1
        have htt : tag p = true := ht'
        exact Bool.false_ne_true (hf.symm.trans htt)
      · have hnb : p.1 ∈ Bᶜ := by
          rw [eH]
          exact ⟨dropTag p, h.2, rfl⟩
        exact hnb hb
  refine ⟨P, hc, ht, hn, ?_, hc.measurableSet.standardBorel, noTransversal hc hn⟩
  rintro ⟨f, hf, hlegal⟩
  apply hn
  refine ⟨{p | p.2 = f p.1}, measurableSet_eq_fun measurable_snd (hf.comp measurable_fst), ?_,
    fun x _ => ⟨f x, rfl, fun _ h => h⟩⟩
  rintro ⟨x,y⟩ (h : y = f x)
  subst y
  exact hlegal x

end PC2D1.FND06.C05_07
