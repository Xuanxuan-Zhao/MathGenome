import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DEscape
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DRays
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMovePoints
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Flow
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DSard
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology
import Mathlib.Topology.Metrizable.Urysohn
import Batteries.Tactic.OpenPrivate

namespace JointTopology.Rays
open SmoothManifolds Set Filter Topology Escape MorseData MovePoints
open private nearby Motion.symm from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMovePoints
noncomputable section
universe u
variable {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold m a M} {P Q : Set M} {h : M → ℝ}

private theorem windows [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M]
    (hd : Disjoint P Q) (hc : IsClosed (P ∪ Q)) (hi : IsDiscrete (P ∪ Q))
    (hh : Continuous h) (hk : ∀ b, IsCompact (sublevel h b)) :
    ∃ U : P → Set M, (∀ p, IsOpen (U p) ∧ p.val ∈ U p ∧ Disjoint (U p) Q ∧
      ∀ x ∈ U p, h p.val - 1 < h x) ∧
      Pairwise (fun p q => Disjoint (U p) (U q)) ∧ LocallyFinite U := by
  let := TopologicalSpace.metrizableSpaceMetric M
  have aux (p : P) : ∃ r : ℝ, 0 < r ∧ (∀ x ∈ Metric.ball p.val r, h p.val - 1 < h x) ∧
      ∀ x ∈ P ∪ Q, x ≠ p.val → 2*r ≤ dist x p.val := by
    obtain ⟨V,hV,he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hi p.val (.inl p.property)
    have hp : p.val ∈ V := ((show p.val ∈ V ∩ (P ∪ Q) by rw [he]; simp)).1
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (hV.mem_nhds hp)
      (hh.continuousAt.preimage_mem_nhds (lt_mem_nhds (sub_lt_self (h p.val) zero_lt_one))))
    refine ⟨r/2,by positivity,fun x hx => (hs (Metric.mem_ball.mpr
      ((Metric.mem_ball.mp hx).trans (by linarith)))).2,fun x hx hn => ?_⟩
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact le_of_not_gt fun hlt => hn (show x ∈ ({p.val} : Set M) by
      rw [← he]; exact ⟨(hs (Metric.mem_ball.mpr hlt)).1,hx⟩)
  choose r hr hl hs using aux
  refine ⟨fun p => Metric.ball p.val (r p),fun p => ⟨Metric.isOpen_ball,
    Metric.mem_ball_self (hr p),disjoint_left.mpr ?_,hl p⟩,?_,?_⟩
  · intro x hx hq
    have ht := hs p x (.inr hq) (fun e => disjoint_left.mp hd p.property (e ▸ hq))
    linarith [Metric.mem_ball.mp hx,hr p]
  · intro p q hn
    apply disjoint_left.mpr
    intro x hx hy
    have h1 := hs p q.val (.inl q.property) (fun e => hn (Subtype.ext e.symm))
    have h2 := hs q p.val (.inl p.property) (fun e => hn (Subtype.ext e))
    rw [dist_comm] at h1
    linarith [Metric.mem_ball.mp hx,Metric.mem_ball.mp hy,dist_triangle_left p.val q.val x,
      dist_comm x p.val, dist_comm x q.val]
  · intro x
    refine ⟨h ⁻¹' Iio (h x + 1),hh.continuousAt.preimage_mem_nhds
      (gt_mem_nhds (by linarith : h x < h x + 1)),?_⟩
    have hf := ((hk (h x + 2)).inter_right hc).finite (hi.mono inter_subset_right)
    apply (hf.preimage (Subtype.val_injective (p := P)).injOn).subset
    rintro p ⟨y,hy,hy'⟩
    change h y < h x + 1 at hy'
    exact ⟨show h p.val ≤ h x + 2 by linarith [hl p y hy],.inl p.property⟩

private theorem glue [T2Space M] {U : P → Set M} (ho : ∀ p, IsOpen (U p))
    (hd : Pairwise (fun p q => Disjoint (U p) (U q))) (hl : LocallyFinite U)
    (hq : ∀ p, Disjoint (U p) Q) {y : P → M} (hy : ∀ p, y p ∈ U p)
    (hm : ∀ p, Motion S (U p) (y p) p.val) :
    ∃ f : M → M, IsDiffeomorphism S S f ∧ (∀ p, f (y p) = p.val) ∧ ∀ q ∈ Q, f q = q := by
  classical
  unfold Motion at hm
  choose f hf using hm
  choose g hg using fun p => (hf p).1.2
  choose K hk using fun p => (hf p).2.2
  let join := fun (a : P → M → M) (x : M) =>
    if e : ∃ p, x ∈ U p then a e.choose x else x
  have onU (a : P → M → M) (p) (x) (hx : x ∈ U p) : join a x = a p x := by
    have e : ∃ p, x ∈ U p := ⟨p,hx⟩
    have eq : e.choose = p := by
      by_contra hn
      exact disjoint_left.mp (hd hn) e.choose_spec hx
    simp only [join,dite_eq_left e,eq]
  have smooth (b : P → M → M) (hb : ∀ p, IsSmooth S S (b p))
      (fix : ∀ p x, x ∉ K p → b p x = x) : IsSmooth S S (join b) := by
    intro x
    by_cases e : ∃ p, x ∈ U p
    · obtain ⟨p,hp⟩ := e
      apply manifoldContDiffAt_congr (hb p x)
      filter_upwards [(ho p).mem_nhds hp] with z hz
      exact (onU b p z hz).symm
    · have hc := (hl.subset (g := K) fun p => (hk p).2.1).isClosed_iUnion
          fun p => (hk p).1.isClosed
      have hx : x ∉ ⋃ p, K p := fun h => e (by
        obtain ⟨p,hp⟩ := mem_iUnion.mp h; exact ⟨p,(hk p).2.1 hp⟩)
      apply manifoldContDiffAt_congr (manifoldContDiff_id _ _ S.smoothStructure.property.1 x)
      filter_upwards [hc.isOpen_compl.mem_nhds hx] with z hz
      unfold join
      split
      · exact (fix _ z (fun h => hz (mem_iUnion.mpr ⟨_,h⟩))).symm
      · rfl
  have ff (p) := (hk p).2.2
  have gf (p) (x) (hx : x ∉ K p) : g p x = x :=
    (congrArg (g p) (ff p x hx)).symm.trans ((hg p).2.1 x)
  have inv (b c : P → M → M) (bc : ∀ p, Function.LeftInverse (c p) (b p))
      (fix : ∀ p x, x ∉ K p → b p x = x) : Function.LeftInverse (join c) (join b) := by
    intro x
    by_cases e : ∃ p, x ∈ U p
    · obtain ⟨p,hp⟩ := e
      have ht : b p x ∈ U p := by
        by_contra hn
        have eq := (bc p).injective (fix p (b p x) (fun h => hn ((hk p).2.1 h)))
        exact hn (eq.symm ▸ hp)
      rw [onU b p x hp,onU c p _ ht,bc p x]
    · simp only [join,dite_eq_right e]
  refine ⟨join f,⟨smooth f (fun p => (hf p).1.1) ff,join g,
    smooth g (fun p => (hg p).1) gf,inv f g (fun p => (hg p).2.1) ff,
    inv g f (fun p => (hg p).2.2) gf⟩,fun p => (onU f p _ (hy p)).trans (hf p).2.1,?_⟩
  intro q hq'
  exact dite_eq_right (fun ⟨p,hp⟩ => disjoint_left.mp (hq p) hp hq')

private theorem nullUnion {ι : Type u} [Countable ι] {A : ι → Set M}
    (ha : ∀ i, SardData.IsNull S (A i)) : SardData.IsNull S (⋃ i, A i) := by
  intro c hc
  rw [iUnion_inter,image_iUnion]
  exact MeasureTheory.measure_iUnion_null fun i => ha i c hc

private theorem nullTwo {A B : Set M} (ha : SardData.IsNull S A) (hb : SardData.IsNull S B) :
    SardData.IsNull S (A ∪ B) := by
  intro c hc
  rw [union_inter_distrib_right,image_union]
  exact MeasureTheory.measure_union_null (ha c hc) (hb c hc)

private theorem law (D : Ascent S h) (H : Conclusions D) (x : M) (s t : ℝ) :
    D.F.curve (D.F.curve x s) t = D.F.curve x (s+t) :=
  (Flow.flow.2.2.1 D.E D.B D.X D.F D.maximal x s (by rw [H.1]; trivial)).2 t
    (by rw [H.1]; trivial)

private theorem select [Countable P] [Countable Q] (D : Ascent S h) (H : Conclusions D)
    (hb : IsBoundaryless S) {U : P → Set M} (ho : ∀ p, IsOpen (U p))
    (hp : ∀ p : P, p.val ∈ U p) :
    ∃ y : P → M, (∀ p, y p ∈ U p ∧ Motion S (U p) (y p) p.val ∧
      y p ∉ bounded h D.F ∧ ∀ q : Q, y p ∉ range (D.F.curve q.val)) ∧
      Pairwise (fun p q => Disjoint (range (D.F.curve (y p))) (range (D.F.curve (y q)))) := by
  classical
  obtain ⟨n,hn⟩ := Countable.exists_injective_nat P
  let R := fun i j : P => n i < n j
  have wf : WellFounded R := (measure n).wf
  let A := bounded h D.F ∪ ⋃ q : Q, range (D.F.curve q.val)
  have ha : SardData.IsNull S A := nullTwo H.2.2.2.1 (nullUnion fun q : Q => H.2.2.2.2 q.val)
  have step (p : P) (f : ∀ i, R i p → M) : ∃ z ∈ U p, Motion S (U p) z p.val ∧
      z ∉ A ∧ ∀ i (e : R i p), z ∉ range (D.F.curve (f i e)) := by
    let B := ⋃ i : {i // R i p}, range (D.F.curve (f i.val i.property))
    have hnul : SardData.IsNull S B := nullUnion fun i => H.2.2.2.2 _
    have dens := Sard.null_complement_dense S _ (nullTwo ha hnul)
    obtain ⟨V,hv,hvo,hpv⟩ := mem_nhds_iff.mp
      (inter_mem ((ho p).mem_nhds (hp p)) (nearby S hb (ho p) p.val (hp p)))
    obtain ⟨z,hz,hz'⟩ := dens.inter_open_nonempty V hvo ⟨_,hpv⟩
    exact ⟨z,(hv hz).1,Motion.symm (hv hz).2,fun h => hz' (.inl h),
      fun i e h => hz' (.inr (mem_iUnion.mpr ⟨⟨i,e⟩,h⟩))⟩
  choose F hF using step
  let y := wf.fix (C := fun _ => M) F
  have spec (p : P) : y p ∈ U p ∧ Motion S (U p) (y p) p.val ∧ y p ∉ A ∧
      ∀ i, R i p → y p ∉ range (D.F.curve (y i)) := by
    have eq : y p = F p (fun i _ => y i) := wf.fix_eq F p
    rw [eq]
    exact hF p (fun i _ => y i)
  refine ⟨y,fun p => ⟨(spec p).1,(spec p).2.1,fun h => (spec p).2.2.1 (.inl h),
    fun q h => (spec p).2.2.1 (.inr (mem_iUnion.mpr ⟨q,h⟩))⟩,?_⟩
  have sep (p q : P) (e : R q p) :
      Disjoint (range (D.F.curve (y p))) (range (D.F.curve (y q))) := by
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,ht⟩
    apply (spec p).2.2.2 q e
    exact ⟨t + -s,by rw [← law D H,ht,law D H,add_neg_cancel,(D.maximal _).2.1]⟩
  intro p q hpq
  exact (lt_or_gt_of_ne (hn.ne hpq)).elim (fun e => (sep q p e).symm) (sep p q)

private theorem heights (D : Ascent S h) (H : Conclusions D) (x : M) :
    Monotone (fun t => h (D.F.curve x t)) ∧
    ∀ t : ℝ, -1 ≤ t → h x - 1 ≤ h (D.F.curve x t) := by
  choose d hd using H.2.1 x
  have hm : Monotone (fun t => h (D.F.curve x t)) :=
    monotone_of_hasDerivAt_nonneg (f' := d) (fun t => (hd t).2.2.2) (fun t => (hd t).1)
  have hm' : Monotone (fun t => t - h (D.F.curve x t)) :=
    monotone_of_hasDerivAt_nonneg (f' := fun t => 1 - d t)
      (fun t => (hasDerivAt_id' t).sub (hd t).2.2.2)
      (fun t => sub_nonneg.mpr (hd t).2.1)
  refine ⟨hm,fun t ht => le_trans ?_ (hm ht)⟩
  have ht' := hm' (show (-1:ℝ) ≤ 0 by norm_num)
  dsimp only at ht'
  rw [(D.maximal x).2.1] at ht'
  linarith

private theorem inject (D : Ascent S h) (H : Conclusions D) {x : M}
    (hx : x ∉ bounded h D.F) : Function.Injective (D.F.curve x) := by
  have aux (s t : ℝ) (hst : s < t) (he : D.F.curve x s = D.F.curve x t) : False := by
    have per : Function.Periodic (D.F.curve x) (t-s) := by
      intro u
      rw [show u + (t-s) = t + (u-s) by ring,← law D H,← he,law D H,
        show s + (u-s) = u by ring]
    apply hx
    refine ⟨h (D.F.curve x 0),fun u _ => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (u / (t-s))
    have e := (heights D H x).1 ((div_lt_iff₀ (sub_pos.mpr hst)).mp hn).le
    dsimp only at e
    rwa [per.nat_mul_eq] at e
  intro s t he
  exact le_antisymm (le_of_not_gt fun ht => aux t s ht he.symm)
    (le_of_not_gt fun ht => aux s t ht he)

private theorem regular (D : Ascent S h) (H : Conclusions D) {y : P → M}
    (hy : ∀ p, y p ∉ bounded h D.F) {f : M → M} (hf : IsDiffeomorphism S S f) :
    RegularFamily S (P := P) (fun p => f ∘ D.F.curve (y p)) := by
  obtain ⟨hs,g,hg,hi,hj⟩ := hf
  obtain ⟨he,b,hb,hbi,_⟩ := D.same
  have eb : b = id := funext hbi
  subst b
  refine ⟨D.E,f,⟨manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 id f hb hs,g,
    manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 g id hg he,hi,hj⟩,fun p => D.F.curve (y p),
    fun _ => rfl,fun p => ?_⟩
  have hc := (D.maximal (y p)).2.2.1
  rw [H.1] at hc
  refine ⟨continuousOn_univ.mp hc.1,fun t c hC ht => ?_⟩
  obtain ⟨hsm,hd⟩ := hc.2 t trivial c hC ht
  refine ⟨hsm,_,?_,hd⟩
  intro hz
  have hzero : D.X.val (D.F.curve (y p) t) = 0 :=
    (D.B.fiberCoordinates.equiv c hC _ ht).injective (hz.trans (map_zero _).symm)
  have heq := (Flow.stationary D.X _ hzero _ _ (D.maximal _)).2 1
  rw [law D H] at heq
  exact (show t + 1 ≠ t by linarith) (inject D H (hy p) heq)

/-- The compact-preimage formulation gives closed embeddings both for
the original half-lines and for any of the indicated backward extensions. -/
theorem RegularFamily.closedEmbedding {r : P → ℝ → M} (hr : RegularFamily S r)
    (hinj : ∀ p, Function.Injective (r p))
    (hk : ∀ p K, IsCompact K → IsCompact (Ici (-1 : ℝ) ∩ r p ⁻¹' K))
    (p : P) {b : ℝ} (hb : -1 ≤ b) :
    IsClosedEmbedding (fun t : Ici b => r p t.val) := by
  let := S.topologicalManifold.hausdorff
  let := TopologicalManifold.locallyCompactSpace S.topologicalManifold
  obtain ⟨E,f,hf,g,he,hg⟩ := hr
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf.1 x).1
  have cr : Continuous (r p) := by rw [he]; exact cf.comp (hg p).1
  have ct := cr.comp (continuous_subtype_val (p := fun t : ℝ => t ∈ Ici b))
  refine .of_continuous_injective_isClosedMap ct ((hinj p).comp Subtype.val_injective)
    (IsProperMap.isClosedMap (isProperMap_iff_isCompact_preimage.mpr ⟨ct,?_⟩))
  intro K hK
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  have eq : Subtype.val '' ((fun t : Ici b => r p t.val) ⁻¹' K) =
      (Ici (-1 : ℝ) ∩ r p ⁻¹' K) ∩ Ici b := by
    ext t
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨hb.trans z.property,hz⟩,z.property⟩
    · exact fun ht => ⟨⟨t,ht.2⟩,ht.1.2,rfl⟩
  rw [eq]
  exact (hk p K hK).inter_right isClosed_Ici

theorem rays_conditional (escape : Escape.escapeType.{u}) : raysType.{u} := by
  intro m a M _ _ S hb hm hn P Q hd hc hi
  let := S.topologicalManifold.hausdorff
  let := S.topologicalManifold.secondCountable
  let := TopologicalManifold.locallyCompactSpace S.topologicalManifold
  let : DiscreteTopology P := isDiscrete_iff_discreteTopology.mp (hi.mono subset_union_left)
  let : DiscreteTopology Q := isDiscrete_iff_discreteTopology.mp (hi.mono subset_union_right)
  let : Countable P := countable_of_Lindelof_of_discrete
  let : Countable Q := countable_of_Lindelof_of_discrete
  obtain ⟨h,hmo,_,_,hk,_,D,H⟩ := escape S hb hm hn
  have hh : Continuous h := continuous_iff_continuousAt.mpr fun x =>
    continuousAt_pi.mp (hmo.1 x).1 0
  obtain ⟨U,hu,hdis,hl⟩ := windows hd hc hi hh hk
  obtain ⟨y,hy,hsep⟩ := select (P := P) (Q := Q) D H hb
    (fun p => (hu p).1) (fun p => (hu p).2.1)
  obtain ⟨f,hf,hfy,hfq⟩ := glue (fun p => (hu p).1) hdis hl (fun p => (hu p).2.2.1)
    (fun p => (hy p).1) (fun p => (hy p).2.1)
  have unb (p : P) := (hy p).2.2.1
  have reg := regular D H unb hf
  obtain ⟨hs,g,hg,hi',_⟩ := hf
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hs x).1
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).1
  have ch := hh.comp cg
  refine ⟨fun p => f ∘ D.F.curve (y p),reg,fun p => ?_,fun p =>
    hi'.injective.comp (inject D H (unb p)),fun p => ?_,?_,?_,?_⟩
  · exact (congrArg f (D.maximal (y p)).2.1).trans (hfy p)
  · apply disjoint_left.mpr
    rintro q ⟨t,ht⟩ hq
    have eq := hi'.injective (show f (D.F.curve (y p) t) = f q from ht.trans (hfq q hq).symm)
    apply (hy p).2.2.2 ⟨q,hq⟩
    change y p ∈ range (D.F.curve q)
    exact ⟨-t,by rw [← eq,law D H,add_neg_cancel,(D.maximal _).2.1]⟩
  · intro p q hpq
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,ht⟩
    exact disjoint_left.mp (hsep hpq) (mem_range_self s) ⟨t,hi'.injective ht⟩
  · intro p K hK
    obtain ⟨b,hb'⟩ := (hK.image ch).bddAbove
    obtain ⟨t,ht⟩ : ∃ t : ℝ, b < h (D.F.curve (y p) t) := by
      by_contra! he
      exact unb p ⟨b,fun t _ => he t⟩
    have c := (D.maximal (y p)).2.2.1.1
    rw [H.1] at c
    apply (isCompact_Icc (a := (-1:ℝ)) (b := t)).of_isClosed_subset
      (isClosed_Ici.inter (hK.isClosed.preimage (cf.comp (continuousOn_univ.mp c))))
    rintro s ⟨hs',hsK⟩
    have le : h (D.F.curve (y p) s) ≤ b :=
      hb' ⟨_,hsK,congrArg h (hi' _)⟩
    exact ⟨hs',le_of_not_gt fun e => ht.not_ge (((heights D H _).1 e.le).trans le)⟩
  · intro x
    let b := h (g x) + 1
    refine ⟨(h ∘ g) ⁻¹' Iio b,ch.continuousAt.preimage_mem_nhds
      (gt_mem_nhds (show (h ∘ g) x < b from lt_add_of_pos_right _ zero_lt_one)),?_⟩
    have fin := ((hk (b + 2)).inter_right hc).finite (hi.mono inter_subset_right)
    apply (fin.preimage (Subtype.val_injective (p := P)).injOn).subset
    rintro p ⟨_,⟨t,ht,rfl⟩,he⟩
    change h (g (f (D.F.curve (y p) t))) < b at he
    rw [hi' _] at he
    refine ⟨show h p.val ≤ b + 2 from ?_,.inl p.property⟩
    linarith [(hu p).2.2.2 (y p) (hy p).1,(heights D H (y p)).2 t ht]

end
end JointTopology.Rays

section
universe manual_level0
theorem _root_.«JointTopology».«Rays».«rays» : _root_.«JointTopology».«Rays».«raysType».{manual_level0} :=
  @_root_.«JointTopology».«Rays».«rays_conditional».{manual_level0} (@_root_.«JointTopology».«Escape».«escapeFlow».{manual_level0})
end
