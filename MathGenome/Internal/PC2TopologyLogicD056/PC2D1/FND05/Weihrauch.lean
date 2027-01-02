import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Weihrauch
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_01

namespace PC2D1.FND05.Weihrauch
open MetricNames Oracle FND04 PairData Pair Filter
open scoped Topology
noncomputable section
universe u v

abbrev ofRepresentations : Expected.representedType.{u,v} := @represented
abbrev leW : Expected.relationType := Reducible
abbrev equivW : Expected.relationType := Equivalent
abbrev chooseClosed : Expected.closedType.{u} := @closedChoice
abbrev chooseInterval : Expected.intervalType := intervalChoice

namespace UniformOn
variable {I J : Type} {a b c : I → Name}

theorem reindex (h : UniformOn a b) (f : J → I) :
    UniformOn (fun j => a (f j)) (fun j => b (f j)) := by
  obtain ⟨e,he⟩ := h
  exact ⟨e, fun j => he (f j)⟩

theorem self (a : I → Name) : UniformOn a a := by
  obtain ⟨e,he⟩ := OracleBlocks.sequences.2.1
  exact ⟨e,fun i => he (a i)⟩

theorem comp (h : UniformOn a b) (k : UniformOn b c) : UniformOn a c := by
  obtain ⟨e,he⟩ := h
  obtain ⟨d,hd⟩ := k
  obtain ⟨t,_,ht⟩ := OracleBlocks.sequences.2.2.2
  obtain ⟨s,_,hs⟩ := OracleBlocks.substitution
  refine ⟨s (t e) d, fun i => ?_⟩
  rw [computes,hs _ _ _ _ (ht _ _ _ (he i))]
  exact hd i

theorem pair (h : UniformOn a b) (k : UniformOn a c) :
    UniformOn a (fun i => pack (b i) (c i)) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨d,hd⟩ := k
  obtain ⟨s,hs⟩ := (OracleBlocks.composition (phi e) (phi d)
    ⟨e,fun _ _ => rfl⟩ ⟨d,fun _ _ => rfl⟩).2
  refine ⟨s,fun i n => ?_⟩
  simp only [hs,Part.eq_some_iff.mpr (he i n),Part.bind_some,
    Part.eq_some_iff.mpr (hd i n),Part.map_some]
  exact Part.mem_some _

private theorem project (f : ℕ → ℕ) (hf : Primrec f)
    (h : ∀ i n, f (a i n) = b i n) : UniformOn a b := by
  obtain ⟨e,he⟩ := self a
  obtain ⟨s,hs⟩ := (OracleBlocks.composition (phi e) _
    ⟨e,fun _ _ => rfl⟩ (OracleBlocks.basic.1 f hf)).1
  refine ⟨s,fun i n => ?_⟩
  simp only [hs,Part.eq_some_iff.mpr (he i n),Part.bind_some,h]
  exact Part.mem_some _

theorem projections (a b : I → Name) :
    UniformOn (fun i => pack (a i) (b i)) a ∧
    UniformOn (fun i => pack (a i) (b i)) b :=
  ⟨project fstT fstT_pr (fun i n => (Pair.projections (a i n) (b i n)).1),
   project sndT sndT_pr (fun i n => (Pair.projections (a i n) (b i n)).2)⟩

end UniformOn

theorem trans : Expected.trans := by
  rintro P Q R ⟨K,H,hK,hH,hvalid,hsol⟩ ⟨L,G,hL,hG,lvalid,lsol⟩
  refine ⟨fun p => L (K p), fun p r => H p (G (K p) r),
    hK.comp (hL.reindex (fun p : P.dom => ⟨K p.val,hvalid _ p.property⟩)), ?_,
    fun p hp => lvalid _ (hvalid _ hp),
    fun p hp r hr => hsol p hp _ (lsol _ (hvalid _ hp) r hr)⟩
  let D := replies P R (fun p => L (K p))
  let p : D → Name := fun z => z.val.1
  let r : D → Name := fun z => z.val.2
  obtain ⟨hp,hr⟩ := UniformOn.projections p r
  have hk := hp.comp (hK.reindex (fun z : D => ⟨p z,z.property.1⟩))
  have hg := (hk.pair hr).comp (hG.reindex (fun z : D =>
    ⟨(K (p z),r z),hvalid _ z.property.1,z.property.2⟩))
  exact (hp.pair hg).comp (hH.reindex (fun z : D =>
    ⟨(p z,G (K (p z)) (r z)),z.property.1,
      lsol _ (hvalid _ z.property.1) _ z.property.2⟩))

/-- At a fixed output coordinate only the finitely many oracle answers
below the use of the terminating computation need to be preserved. -/
theorem UniformOn.continuous {I : Type} [TopologicalSpace I] {a b : I → Name}
    (h : UniformOn a b) (ha : Continuous a) : Continuous b := by
  obtain ⟨e,he⟩ := h
  apply continuous_pi_iff.mpr
  intro n
  apply continuous_iff_continuousAt.mpr
  intro i
  let A := fun j => full (OracleBlocks.graph (a j))
  have hv : b i n ∈ eval e (A i) n := he i n
  have hd : (runUse e (A i) n).Dom := (show (eval e (A i) n).Dom from Part.dom_iff_mem.mpr ⟨_, hv⟩)
  obtain ⟨u,hu⟩ := Part.dom_iff_mem.mp hd
  have agree : ∀ᶠ j in 𝓝 i, ∀ k ∈ Finset.range u, A i k = A j k := by
    apply (eventually_all_finset _).mpr
    intro k _
    have ht : Tendsto (fun j => a j (fstT k)) (𝓝 i) (𝓝 (a i (fstT k))) :=
      ((continuous_apply (fstT k)).comp ha).continuousAt
    rw [nhds_discrete ℕ, tendsto_pure] at ht
    filter_upwards [ht] with j hj
    simp [A, full, bit, OracleBlocks.graph, hj]
  change Tendsto (fun j => b j n) (𝓝 i) (𝓝 (b i n))
  rw [nhds_discrete ℕ, tendsto_pure]
  filter_upwards [agree] with j hj
  exact Part.mem_unique (he j n) (C03_01.stability e (A i) (A j) n _ u hv hu
    (fun k hk => hj k (Finset.mem_range.mpr hk))).1

theorem continuity : Expected.continuity := by
  rintro P Q K H ⟨hK,hH,_,_⟩
  constructor
  · exact continuousOn_iff_continuous_domRestrict.mpr (hK.continuous continuous_subtype_val)
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply hH.continuous
  apply continuous_pi_iff.mpr
  intro n
  have h : Continuous (fun z : replies P Q K => (z.val.1 n,z.val.2 n)) :=
    ((continuous_apply n).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_apply n).comp (continuous_snd.comp continuous_subtype_val))
  exact (continuous_of_discreteTopology (f := fun z : ℕ × ℕ => pairT z.1 z.2)).comp h

end
end PC2D1.FND05.Weihrauch
