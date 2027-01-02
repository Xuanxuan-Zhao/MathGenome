import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ClosedIntersections
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Effros
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace PC2D1.FND06.ClosedIntersections
open TopologicalSpace Set Metric Filter Topology Effros
universe u v w

variable {X : Type u} [MetricSpace X] {ι : Type v}

private theorem commonPoint {D : Set X} (hd : Dense D) {r : ℕ → ℝ}
    (hp : ∀ n, 0 < r n) (hr : Tendsto r atTop (𝓝 0))
    (K : Closeds X) (hk : IsCompact (K : Set X)) (C : Closeds X)
    (F : ι → Closeds X) :
    (∃ x ∈ K, x ∈ C ∧ ∀ i, x ∈ F i) ↔
      ∀ (t : Finset ι) (n : ℕ), ∃ q : D,
        K ∈ hit (ball q.val (r n)) ∧ C ∈ hit (ball q.val (r n)) ∧
        ∀ i : t, F i.val ∈ hit (ball q.val (r n)) := by
  constructor
  · rintro ⟨x, hx, hc, hf⟩ t n
    obtain ⟨q, hq, h⟩ := hd.exists_dist_lt x (hp n)
    exact ⟨⟨q,hq⟩, ⟨x,hx,h⟩, ⟨x,hc,h⟩, fun i => ⟨x,hf i.val,h⟩⟩
  intro h
  suffices ((K : Set X) ∩ C ∩ ⋂ i, (F i : Set X)).Nonempty by
    obtain ⟨x, ⟨hx,hc⟩, hf⟩ := this
    exact ⟨x,hx,hc,mem_iInter.mp hf⟩
  apply (hk.inter_right C.isClosed).inter_iInter_nonempty _ (fun i => (F i).isClosed)
  intro t
  choose q hq using h t
  choose y hy hyq using fun n => (hq n).1
  obtain ⟨x,hx,φ,hφ,ht⟩ := hk.tendsto_subseq hy
  have close (S : Closeds X) (hs : ∀ n, S ∈ hit (ball (q n).val (r n))) : x ∈ S := by
    choose z hz hzq using hs
    refine S.isClosed.mem_of_tendsto (f := z ∘ φ) (ht.congr_dist ?_) (.of_forall fun n => hz (φ n))
    have lim := hr.comp hφ.tendsto_atTop
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => r (φ n) + r (φ n)) atTop (𝓝 0) from
        by simpa using lim.add lim) (fun _ => dist_nonneg)
    intro n
    exact (dist_triangle_right _ _ (q (φ n)).val).trans
      (add_le_add (mem_ball.mp (hyq _)).le (mem_ball.mp (hzq _)).le)
  exact ⟨x, ⟨hx,close C fun n => (hq n).2.1⟩,
    mem_iInter₂.mpr fun i hi => close (F i) fun n => (hq n).2.2 ⟨i,hi⟩⟩

variable [SecondCountableTopology X] [Countable ι] {A : Type w} [MeasurableSpace A]

private theorem measurable_common (K : A → Closeds X) (hm : Measurable K)
    (hk : ∀ a, IsCompact (K a : Set X)) (C : Closeds X)
    (F : ι → A → Closeds X) (hf : ∀ i, Measurable (F i)) :
    Measurable (fun a => ∃ x ∈ K a, x ∈ C ∧ ∀ i, x ∈ F i a) := by
  obtain ⟨D,hc,hd⟩ := exists_countable_dense X
  let := hc.to_subtype
  obtain ⟨r,_,hp,hr⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  simp_rw [commonPoint hd hp hr _ (hk _) C]
  refine Measurable.forall fun t => Measurable.forall fun n => Measurable.exists fun q =>
    Measurable.and ?_ (Measurable.and measurable_const (Measurable.forall fun i => ?_))
  · exact measurableSet_setOfPred.mp (hm (measurable_hit isOpen_ball))
  · exact measurableSet_setOfPred.mp (hf i.val (measurable_hit isOpen_ball))

private theorem measurable_bounded (F : ι → A → Closeds X) (hf : ∀ i, Measurable (F i))
    (K : ℕ → A → Closeds X) (hm : ∀ n, Measurable (K n))
    (hk : ∀ n a, IsCompact (K n a : Set X))
    (cover : ∀ a x, (∀ i, x ∈ F i a) → ∃ n, x ∈ K n a) :
    Measurable (fun a => ⨅ i, F i a) := by
  apply measurable_generateFrom
  rintro _ ⟨U, hu, rfl⟩
  obtain ⟨C,hc,hsub,he,_⟩ := hu.exists_iUnion_isClosed
  have e : (fun a => ⨅ i, F i a) ⁻¹' hit U =
      {a | ∃ n m : ℕ, ∃ x ∈ K n a, x ∈ C m ∧ ∀ i, x ∈ F i a} := by
    ext a
    change (∃ x ∈ (⨅ i, F i a), x ∈ U) ↔ _
    constructor
    · rintro ⟨x,hx,hu'⟩
      have hf' := Closeds.mem_iInf.mp hx
      obtain ⟨n,hn⟩ := cover a x hf'
      rw [← he, mem_iUnion] at hu'
      obtain ⟨m,hm'⟩ := hu'
      exact ⟨n,m,x,hn,hm',hf'⟩
    · rintro ⟨n,m,x,_,hc',hf'⟩
      exact ⟨x,Closeds.mem_iInf.mpr hf',hsub m hc'⟩
  rw [e, measurableSet_setOfPred]
  exact Measurable.exists fun n => Measurable.exists fun m =>
    measurable_common (K n) (hm n) (hk n) ⟨C m,hc m⟩ F hf

theorem closed_intersection_conditional : Expected.closed_intersection.{u,v} := by
  intro Y _ _ _ J _ _
  let := metrizableSpaceMetric Y
  refine measurable_bounded (fun j (f : J → Closeds Y) => f j) measurable_pi_apply
    (fun n _ => ⟨compactCovering Y n, (isCompact_compactCovering Y n).isClosed⟩)
    (fun _ => measurable_const) (fun n _ => isCompact_compactCovering Y n) ?_
  intro f x _
  exact mem_iUnion.mp (show x ∈ ⋃ n, compactCovering Y n by
    rw [iUnion_compactCovering]; exact mem_univ x)

theorem compact_intersection_conditional : Expected.compact_intersection.{u,v} := by
  intro Y _ _ J _ hJ
  let := metrizableSpaceMetric Y
  obtain ⟨j⟩ := hJ
  let B := {S : Closeds Y // IsCompact (S : Set Y)}
  let F := fun i (f : J → B) => (f i).val
  have hf : ∀ i, Measurable (F i) := fun i =>
    measurable_subtype_coe.comp (measurable_pi_apply i)
  exact (measurable_bounded F hf (fun _ => F j) (fun _ => hf j)
    (fun _ f => (f j).property) (fun _ _ h => ⟨0,h j⟩)).subtype_mk

end PC2D1.FND06.ClosedIntersections

universe v8_closure_5a47bebad449277e_u0 v8_closure_5a47bebad449277e_u1
theorem _root_.«PC2D1».«FND06».«ClosedIntersections».«closed_intersection» : _root_.«PC2D1».«FND06».«ClosedIntersections».«Expected».«closed_intersection».{v8_closure_5a47bebad449277e_u0, v8_closure_5a47bebad449277e_u1} :=
  @_root_.«PC2D1».«FND06».«ClosedIntersections».«closed_intersection_conditional».{v8_closure_5a47bebad449277e_u0, v8_closure_5a47bebad449277e_u1}
theorem _root_.«PC2D1».«FND06».«ClosedIntersections».«compact_intersection» : _root_.«PC2D1».«FND06».«ClosedIntersections».«Expected».«compact_intersection».{v8_closure_5a47bebad449277e_u0, v8_closure_5a47bebad449277e_u1} :=
  @_root_.«PC2D1».«FND06».«ClosedIntersections».«compact_intersection_conditional».{v8_closure_5a47bebad449277e_u0, v8_closure_5a47bebad449277e_u1}
