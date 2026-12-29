import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ClopenExhaustion
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D03_RUNGE
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D03_LOCAL_ANALYTIC
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PolyExhaustion

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D03_RUNGE
open Filter Topology Set TopologicalSpace
noncomputable section
namespace FourVolumes.AN05.ClopenExhaustion

variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyConnectedSpace X]
  {f : X → ℝ}

omit [T2Space X] [LocallyConnectedSpace X] in
private lemma level_mem (hf : Continuous f) {x : X} {r : ℝ} (hx : f x < r) :
    {y | f y ≤ r} ∈ 𝓝 x :=
  mem_of_superset ((isOpen_lt hf continuous_const).mem_nhds hx) (fun y h => (show f y < r from h).le)

/-- A component of the closed level at s is a neighborhood of each of its points
strictly below s. A finite union therefore cuts out a clopen part at r < s. -/
private lemma enlarge (hf : Continuous f)
    (hc : ∀ r : ℝ, 0 < r → ∀ x ∈ {y | f y ≤ r},
      IsCompact (connectedComponentIn {y | f y ≤ r} x))
    (K : Set X) (hk : IsCompact K) (a : ℝ) :
    ∃ p : ℝ × Compacts X, a < p.1 ∧ 0 < p.1 ∧ K ⊆ interior (p.2 : Set X) ∧
      (p.2 : Set X) ⊆ {x | f x ≤ p.1} ∧
      IsClopen {x : {y | f y ≤ p.1} | x.val ∈ (p.2 : Set X)} := by
  obtain ⟨b,hb⟩ := hk.bddAbove_image hf.continuousOn
  obtain ⟨r,hr⟩ := exists_gt (max a (max b 0))
  obtain ⟨ha,hr'⟩ := max_lt_iff.mp hr
  obtain ⟨hb',hp⟩ := max_lt_iff.mp hr'
  obtain ⟨s,hs⟩ := exists_gt r
  have small (x) (hx : x ∈ K) : f x < r := (hb (mem_image_of_mem f hx)).trans_lt hb'
  let C := fun x : K => connectedComponentIn {y | f y ≤ s} x.val
  obtain ⟨t,ht⟩ := hk.elim_nhds_subcover_nhdsSet' (fun x hx => C ⟨x,hx⟩)
    (fun x hx => connectedComponentIn_mem_nhds (level_mem hf ((small x hx).trans hs)))
  let U := ⋃ x ∈ t, C x
  have cu : IsCompact U := t.finite_toSet.isCompact_biUnion fun x _ =>
    hc s (hp.trans hs) x.val ((small _ x.property).trans hs).le
  let B := {y | f y ≤ r}
  have cb : IsClosed B := isClosed_le hf continuous_const
  have ch := cu.inter_right cb
  refine ⟨(r,⟨U ∩ B,ch⟩),ha,hp,?_,inter_subset_right,?_,?_⟩
  · intro x hx
    exact mem_interior_iff_mem_nhds.mpr (inter_mem (mem_nhdsSet_iff_forall.mp ht x hx)
      (level_mem hf (small x hx)))
  · change IsClosed ((Subtype.val : B → X) ⁻¹' (U ∩ B))
    exact ch.isClosed.preimage continuous_subtype_val
  · change IsOpen {x : B | x.val ∈ U ∩ B}
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (show x.val ∈ U from hx.1)
    have hC : C y ∈ 𝓝 x.val := by
      unfold C at *
      rw [connectedComponentIn_eq hxy]
      exact connectedComponentIn_mem_nhds (level_mem hf (lt_of_le_of_lt x.property hs))
    exact mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hC)
      (fun z hz => ⟨mem_iUnion₂.mpr ⟨y,hy,hz⟩,z.property⟩)

private lemma build [SecondCountableTopology X] (hf : Continuous f)
    (hc : ∀ r : ℝ, 0 < r → ∀ x ∈ {y | f y ≤ r},
      IsCompact (connectedComponentIn {y | f y ≤ r} x)) :
    ∃ (R : ℕ → ℝ) (H : ℕ → Set X),
      (∀ j, 0 < R j) ∧ StrictMono R ∧ Tendsto R atTop atTop ∧
      (⋃ j, interior (H j)) = univ ∧
      ∀ j, IsCompact (H j) ∧ H j ⊆ interior (H (j+1)) ∧
        H j ⊆ {x | f x ≤ R j} ∧ IsClopen {x : {y | f y ≤ R j} | x.val ∈ H j} := by
  have : WeaklyLocallyCompactSpace X := ⟨fun x => by
    obtain ⟨r,h⟩ := exists_gt (max 0 (f x))
    obtain ⟨hp,hx⟩ := max_lt_iff.mp h
    exact ⟨_,hc r hp x hx.le,connectedComponentIn_mem_nhds (level_mem hf hx)⟩⟩
  -- Start with the empty compact. Stage j+1 absorbs the previous compact and
  -- the jth member of a countable compact cover, with radius greater than j.
  let step := fun (j : ℕ) (p : ℝ × Compacts X) =>
    enlarge hf hc _ ((isCompact_compactCovering X j).union p.2.isCompact) (max (j : ℝ) p.1)
  let u : ℕ → ℝ × Compacts X := Nat.rec (0,⊥) (fun j p => (step j p).choose)
  have info (j : ℕ) :
      max (j : ℝ) (u j).1 < (u (j+1)).1 ∧ 0 < (u (j+1)).1 ∧
      compactCovering X j ∪ ((u j).2 : Set X) ⊆ interior ((u (j+1)).2 : Set X) ∧
      ((u (j+1)).2 : Set X) ⊆ {x | f x ≤ (u (j+1)).1} ∧
      IsClopen {x : {y | f y ≤ (u (j+1)).1} | x.val ∈ ((u (j+1)).2 : Set X)} :=
    (step j (u j)).choose_spec
  refine ⟨fun j => (u (j+1)).1,fun j => (u (j+1)).2,fun j => (info j).2.1,
    strictMono_nat_of_lt_succ (fun j => (max_lt_iff.mp (info (j+1)).1).2),
    tendsto_atTop_mono (fun j => (max_lt_iff.mp (info j).1).1.le) tendsto_natCast_atTop_atTop,
    iUnion_eq_univ_iff.mpr ?_,fun j => ⟨(u (j+1)).2.isCompact,
      subset_union_right.trans (info (j+1)).2.2.1,(info j).2.2.2⟩⟩
  intro x
  obtain ⟨j,hj⟩ := exists_mem_compactCovering x
  exact ⟨j,(info j).2.2.1 (Or.inl hj)⟩

omit [T2Space X] [LocallyConnectedSpace X] in
private lemma compact_rest {B D H : Set X} (hd : IsCompact D) (sub : D ⊆ B)
    (ho : IsClopen {x : B | x.val ∈ H}) : IsCompact (D \ H) := by
  obtain ⟨V,hv,e⟩ := isOpen_induced_iff.mp ho.2
  have eq : D \ H = D \ V := by
    ext x
    by_cases hx : x ∈ D
    · have h : x ∈ V ↔ x ∈ H := Set.ext_iff.mp e (⟨x,sub hx⟩ : B)
      simp only [Set.mem_sdiff,h]
    · simp [hx]
  rw [eq]
  exact hd.diff hv

theorem existence_conditional (cl : Runge.clopenType) : existenceType := by
  intro Y A st n _ F B hc
  have : T2Space Y := st.2.1
  have : SecondCountableTopology Y := st.1
  have : LocallyPathConnectedSpace Y := localAnalyticPaths A
  have cont (s : GlobalHolomorphic A) : Continuous (globalValue A s) := PolyExhaustion.cont s
  have sub {K : Set Y} (hk : IsCompact K) : K ⊆ A.holomorphicHull K :=
    PolyExhaustion.subsetHull A hk
  have cf : Continuous (fun x => ‖tupleValue A F x‖) :=
    (show Continuous (tupleValue A F) from continuous_pi fun i => cont (F i)).norm
  have level {K : Set Y} {r : ℝ} (hr : 0 < r) (h : K ⊆ B r) :
      A.holomorphicHull K ⊆ B r := by
    intro x hx
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr
    intro i
    refine (hx.2 (F i)).trans (csSup_le (hx.1.image _) ?_)
    rintro _ ⟨y,hy,rfl⟩
    exact (norm_le_pi_norm (tupleValue A F y) i).trans (h hy)
  have bound {K L : Set Y} (h : K ⊆ A.holomorphicHull L) :
      A.holomorphicHull K ⊆ A.holomorphicHull L := by
    rintro x ⟨⟨y,hy⟩,H⟩
    refine ⟨(h hy).1,fun s => (H s).trans (csSup_le (Set.Nonempty.image _ ⟨y,hy⟩) ?_)⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (h hz).2 s
  obtain ⟨R,H,pos,inc,lim,cov,info⟩ := build cf hc
  -- Restrict relative clopenness along the inclusion of the compact hull into B.
  have convex (j : ℕ) : H j = A.holomorphicHull (H j) := by
    obtain ⟨hk,_,hb,ho⟩ := info j
    have k := st.2.2.1 _ hk
    have e := Set.Subset.antisymm (sub k) (bound (L := H j) (Set.Subset.refl _))
    let i : A.holomorphicHull (H j) → B (R j) :=
      fun x => ⟨x.val,level (pos j) hb x.property⟩
    have ci : Continuous i := continuous_subtype_val.subtype_mk _
    exact (cl A st _ k e _ (sub hk) (ho.preimage ci)).2
  refine ⟨R,H,pos,inc,lim,cov,fun j => ?_⟩
  obtain ⟨hk,hn,hb,ho⟩ := info j
  refine ⟨hk,convex j,hn,hb,ho,?_⟩
  let D := H (j+1) ∩ B (R j)
  have kd : IsCompact D := (info (j+1)).1.inter_right (isClosed_le cf continuous_const)
  have hd : H j ⊆ D := subset_inter (hn.trans interior_subset) hb
  have eq : D = A.holomorphicHull D := by
    apply Set.Subset.antisymm (sub kd)
    refine subset_inter ?_ (level (pos j) inter_subset_right)
    exact (bound (inter_subset_left.trans (sub (info (j+1)).1))).trans (convex (j+1)).symm.subset
  exact ⟨kd,eq,compact_rest kd inter_subset_right ho,disjoint_sdiff_right,
    (union_sdiff_cancel hd).symm⟩

end FourVolumes.AN05.ClopenExhaustion

theorem _root_.«FourVolumes».«AN05».«ClopenExhaustion».«existence» : _root_.«FourVolumes».«AN05».«ClopenExhaustion».«existenceType» :=
  @_root_.«FourVolumes».«AN05».«ClopenExhaustion».«existence_conditional» (@_root_.«FourVolumes».«AN05».«Runge».«clopen»)
