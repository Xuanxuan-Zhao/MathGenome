import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSeparate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelCompact
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Metric P202.Cellular Topology
open scoped unitInterval
universe u
namespace JointTopology.StagedAttachment
open RelativeCWAttachment (footprint)
open private RelativeCWAttachment.casesDisk StagedAttachment.partMem
  StagedAttachment.uniqueCell StagedAttachment.closedCoordinates
  StagedAttachment.chartIn StagedAttachment.outside from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelCompact

theorem finiteDomain : finiteDomainSpec.{u} := by
  intro X _ A R P _ _ f hf
  obtain ⟨_,S,hS,hs,_,h⟩ := compactContainment R _ (isCompact_range hf)
  exact ⟨S,hS,hs,h⟩

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {X : Type u} [TopologicalSpace X] {A : Set X} (R : StagedAttachment X A)
  {S : Set R.Label} {n : ℕ} {P : Type} [TopologicalSpace P] [CompactSpace P]


private def core (c : R.Label) (r : ℝ) : Set X :=
  R.chart c '' ((Subtype.val : Disk (R.dim c) → _) ⁻¹' closedBall 0 r)

private theorem coreClosed (c : R.Label) {r : ℝ} (hr : r < 1) :
    IsClosed (core R c r) := by
  apply closed_chart_ball
  exact closedBall_subset_ball hr

private theorem coreCell (c : R.Label) {r : ℝ} (hr : r < 1) :
    core R c r ⊆ R.cell c := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨⟨z.val,closedBall_subset_ball hr hz⟩,rfl⟩

private theorem sameDisk (c : R.Label) {x y : Disk (R.dim c)}
    (hx : x.val ∈ OpenDisk (R.dim c)) (h : R.chart c x = R.chart c y) : x = y := by
  rcases RelativeCWAttachment.casesDisk y with ⟨z,rfl⟩|⟨z,rfl⟩
  · have e := R.inj c (a₁ := ⟨x.val,hx⟩) (a₂ := z) h
    exact congrArg (interiorInclusion _) e
  · have m : R.chart c x ∈ R.cell c := ⟨⟨x.val,hx⟩,rfl⟩
    rw [h] at m
    exact False.elim (R.wf.irrefl.irrefl c (earlier R m (R.boundary c z)))

private theorem coreInterior (hs : R.stable S) (c : R.Label) (_hc : c ∈ S)
    (hd : R.stable (S \ {c})) {D : Type} [TopologicalSpace D] {f : D → X}
    (hf : Continuous f) (hS : range f ⊆ R.part S) :
    f ⁻¹' core R c (1/4) ⊆ interior (f ⁻¹' core R c (1/2)) := by
  let U := R.chart c '' ((Subtype.val : Disk (R.dim c) → _) ⁻¹' ball 0 (1/2))
  have sub : U ⊆ R.cell c := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨z.val,ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) hz⟩,rfl⟩
  have miss : Disjoint (R.part (S \ {c})) U :=
    Set.disjoint_left.mpr fun _ h hu => ((StagedAttachment.partMem R (sub hu)).mp h).2 rfl
  have op : IsOpen ((Subtype.val : R.part S → X) ⁻¹' U) := by
    rw [← isClosed_compl_iff]
    have eq : ((Subtype.val : R.part S → X) ⁻¹' U)ᶜ =
        (Subtype.val : R.part S → X) ⁻¹' (R.part S \ U) := by
      ext x
      exact ⟨fun h => ⟨x.property,h⟩,fun h => h.2⟩
    rw [eq, closedTest R S hs _ sdiff_subset]
    constructor
    · have e : (Subtype.val : A → X) ⁻¹' (R.part S \ U) = univ :=
        eq_univ_of_forall fun x => ⟨Or.inl x.property,
          Set.disjoint_left.mp miss (Or.inl x.property)⟩
      rw [e]; exact isClosed_univ
    intro d h
    have inside : ∀ z, R.chart d z ∈ R.part S := StagedAttachment.chartIn R hs h
    by_cases he : d = c
    · subst d
      have e : R.chart c ⁻¹' (R.part S \ U) =
          ((Subtype.val : Disk (R.dim c) → _) ⁻¹' ball 0 (1/2))ᶜ := by
        ext z
        refine ⟨fun hz h' => hz.2 ⟨z,h',rfl⟩, fun hz => ⟨inside z,?_⟩⟩
        rintro ⟨y,hy,ey⟩
        exact hz ((sameDisk R c (ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) hy) ey) ▸ hy)
      rw [e]; exact (isOpen_ball.preimage continuous_subtype_val).isClosed_compl
    have e : R.chart d ⁻¹' (R.part S \ U) = univ :=
      eq_univ_of_forall fun z => ⟨inside z,Set.disjoint_left.mp miss
        (StagedAttachment.chartIn R hd (show d ∈ S \ {c} from ⟨h,he⟩) z)⟩
    rw [e]; exact isClosed_univ
  have o : IsOpen (f ⁻¹' U) := op.preimage (hf.subtype_mk (fun x => hS (mem_range_self x)))
  exact (preimage_mono (image_mono (preimage_mono
    (closedBall_subset_ball (by norm_num : (1:ℝ)/4 < 1/2)))) : f ⁻¹' core R c (1/4) ⊆ f ⁻¹' U).trans
    (interior_maximal (preimage_mono (image_mono (preimage_mono ball_subset_closedBall))) o)


private abbrev box (c : R.Label) (f : P × I → X) := f ⁻¹' core R c (1/2)
private abbrev ambient (e : P → Fin n → ℝ) (x : P × I) : (Fin n → ℝ) × ℝ :=
  (e x.1,x.2)

omit [CompactSpace P] in
private theorem coords (c : R.Label) {f : P × I → X} (hf : Continuous f) :
    ∃ z : C(box R c f, Disk (R.dim c)), ∀ x, dist (z x).val 0 ≤ 1/2 ∧ R.chart c (z x) = f x.val := by
  have ex : ∀ x : box R c f, ∃ z : Disk (R.dim c), dist z.val 0 ≤ 1/2 ∧ R.chart c z = f x.val :=
    fun x => x.property
  choose z hz using ex
  refine ⟨⟨z,continuous_iff_isClosed.mpr ?_⟩,hz⟩
  intro B hB
  let D := B ∩ ((Subtype.val : Disk (R.dim c) → _) ⁻¹' closedBall 0 (1/2))
  have cl : IsClosed (R.chart c '' D) := by
    apply StagedAttachment.closedCoordinates R c D (hB.inter (isClosed_closedBall.preimage continuous_subtype_val))
    exact fun y hy => ⟨⟨y.val,closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1) hy.2⟩,rfl⟩
  have eq : z ⁻¹' B = (fun x : box R c f => f x.val) ⁻¹' (R.chart c '' D) := by
    ext x
    refine ⟨fun h => ⟨z x,⟨h,(hz x).1⟩,(hz x).2⟩,?_⟩
    rintro ⟨y,hy,ey⟩
    have eq := sameDisk R c (x := y) (closedBall_subset_ball
      (by norm_num : (1:ℝ)/2 < 1) hy.2) (ey.trans (hz x).2.symm)
    change z x ∈ B; rw [← eq]; exact hy.1
  rw [eq]
  exact cl.preimage (hf.comp continuous_subtype_val)

private theorem smoothNear {D : Type} [TopologicalSpace D] [CompactSpace D]
    (j : D → (Fin n → ℝ) × ℝ) (hj : Continuous j) (ij : Function.Injective j)
    {m : ℕ} (z : D → E m) (hz : Continuous z) :
    ∃ g : (Fin n → ℝ) × ℝ → E m, Differentiable ℝ g ∧
      ∀ x, dist (g (j x)) (z x) < 1/8 := by
  let l := EuclideanSpace.equiv (Fin m) ℝ
  obtain ⟨v,hv⟩ := ContinuousMap.exists_extension' (hj.isClosedEmbedding ij)
    (⟨l ∘ z,l.continuous.comp hz⟩ : C(D, Fin m → ℝ))
  obtain ⟨g,hg,h,_⟩ := (l.symm.continuous.comp v.continuous).exists_contDiff_approx 1
    (ε := fun _ => 1/8) continuous_const (fun _ => by norm_num)
  refine ⟨g,hg.differentiable (by simp),fun x => ?_⟩
  have he : v (j x) = l (z x) := congrFun hv x
  simpa only [Function.comp_apply,he,ContinuousLinearEquiv.symm_apply_apply] using h (j x)

private structure Modification (c : R.Label) (e : P → Fin n → ℝ) (f : P × I → X) where
  h : I × P × I → X
  g : (Fin n → ℝ) × ℝ → E (R.dim c)
  diff : Differentiable ℝ g
  cont : ContinuousOn h (Prod.snd ⁻¹' box R c f)
  start : ∀ x ∈ box R c f, h (0,x) = f x
  stays : ∀ t x, x ∈ box R c f → h (t,x) ∈ R.cell c
  fixed : ∀ t x, x ∈ box R c f → x ∉ interior (box R c f) → h (t,x) = f x
  hit : ∀ x ∈ box R c f, ∀ y : Disk (R.dim c), dist y.val 0 < 1/8 →
    h (1,x) = R.chart c y → g (ambient e x) = y.val


private theorem makeModification (hs : R.stable S) (c : R.Label) (hc : c ∈ S)
    (hd : R.stable (S \ {c})) {e : P → Fin n → ℝ} (he : Continuous e)
    (ie : Function.Injective e) {f : P × I → X} (hf : Continuous f)
    (hS : range f ⊆ R.part S) : Nonempty (Modification R c e f) := by
  classical
  let : T2Space P := (he.isClosedEmbedding ie).isEmbedding.t2Space
  have cl : IsClosed (box R c f) := (coreClosed R c (by norm_num)).preimage hf
  let : CompactSpace (box R c f) := isCompact_iff_compactSpace.mp cl.isCompact
  let j := fun x : box R c f => ambient e x.val
  have hj : Continuous j := by unfold j ambient; fun_prop
  have ij : Function.Injective j := by
    intro x y h
    exact Subtype.ext (Prod.ext (ie (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
  obtain ⟨z,hz⟩ := coords R c hf
  obtain ⟨g,hg,close⟩ := smoothNear j hj ij (m := (R.dim c)) (fun x => (z x).val)
    z.continuous.subtype_val
  obtain ⟨w,hw₀,hw₁,hw⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := box R c f)).isClosed_compl
    ((coreClosed R c (by norm_num : (1:ℝ)/4 < 1)).preimage hf)
    (disjoint_compl_left_iff_subset.mpr (coreInterior R hs c hc hd hf hS))
  let q := fun p : I × box R c f =>
    ((p.1 : ℝ) * w p.2.val) • (g (j p.2) - (z p.2).val) + (z p.2).val
  have near (p : I × box R c f) : dist (q p) (z p.2).val < 1/8 := by
    have a : 0 ≤ (p.1 : ℝ) * w p.2.val := mul_nonneg p.1.property.1 (hw _).1
    have b : (p.1 : ℝ) * w p.2.val ≤ 1 :=
      (mul_le_of_le_one_left (hw _).1 p.1.property.2).trans (hw _).2
    unfold q
    rw [dist_add_self_left,norm_smul,Real.norm_of_nonneg a,← dist_eq_norm]
    exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg b) (close p.2)
  have inside (p : I × box R c f) : q p ∈ OpenDisk (R.dim c) := by
    apply mem_ball.mpr
    exact (dist_triangle _ (z p.2).val _).trans_lt
      ((add_lt_add_of_lt_of_le (near p) (hz p.2).1).trans (by norm_num))
  let d := fun p => interiorInclusion (R.dim c) ⟨q p,inside p⟩
  have cq : Continuous q := by
    have cg := hg.continuous
    unfold q
    fun_prop
  have cd : Continuous d := cq.subtype_mk _
  let h := fun p : I × P × I => if a : p.2 ∈ box R c f then
    R.chart c (d (p.1,⟨p.2,a⟩)) else f p.2
  have hh (t : I) (x : P × I) (a : x ∈ box R c f) :
      h (t,x) = R.chart c (d (t,⟨x,a⟩)) := by simp only [h, a, dite_true]
  refine ⟨⟨h,g,hg,?_,?_,?_,?_,?_⟩⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    let k := fun p : (Prod.snd ⁻¹' box R c f : Set (I × P × I)) =>
      (p.val.1,(⟨p.val.2,p.property⟩ : box R c f))
    have ck : Continuous k := by unfold k; fun_prop
    have cc : Continuous (R.chart c) := (R.chart c).continuous
    exact (cc.comp (cd.comp ck)).congr (fun p => (hh _ _ p.property).symm)
  · intro x a
    rw [hh _ _ a,← (hz ⟨x,a⟩).2]
    apply congrArg (R.chart c)
    apply Subtype.ext
    change q (0,⟨x,a⟩) = _
    simp [q]
  · intro t x a
    rw [hh _ _ a]
    exact ⟨⟨_,inside (t,⟨x,a⟩)⟩,rfl⟩
  · intro t x a no
    rw [hh _ _ a,← (hz ⟨x,a⟩).2]
    apply congrArg (R.chart c)
    apply Subtype.ext
    have w0 : w x = 0 := hw₀ no
    change q (t,⟨x,a⟩) = _
    simp [q,w0]
  · intro x a y hy eq
    rw [hh _ _ a] at eq
    let b : box R c f := ⟨x,a⟩
    have ey : q (1,b) = y.val := congrArg Subtype.val
      (sameDisk R c (x := d (1,b)) (inside (1,b)) eq)
    have ne : dist (q (1,b)) (z b).val < 1/8 := near (1,b)
    rw [ey,dist_comm] at ne
    have sm : dist (z b).val 0 ≤ 1/4 := by linarith [dist_triangle (z b).val y.val 0]
    have w1 : w b.val = 1 := hw₁ (show b.val ∈ f ⁻¹' core R c (1/4) from
      ⟨z b,sm,(hz b).2⟩)
    change g (j b) = _
    simpa [q,w1] using ey


private def allowed {k m : ℕ} (e : P → Fin n → ℝ)
    (g : (Fin n → ℝ) × ℝ → E k) (l : (Fin n → ℝ) × ℝ → E m) : Set (E k) :=
  {y | ∃ z : E m, dist z 0 < 1/8 ∧ ∀ a : P, ∀ s t : I,
    g (ambient e (a,s)) = y → l (ambient e (a,t)) ≠ z}

private theorem genericPair {k m : ℕ} {e : P → Fin n → ℝ} (he : Continuous e)
    {g : (Fin n → ℝ) × ℝ → E k} {l : (Fin n → ℝ) × ℝ → E m}
    (hg : Differentiable ℝ g) (hl : Differentiable ℝ l) (dim : n + 2 < k + m) :
    IsOpen (allowed e g l) ∧ Dense (allowed e g l) := by
  let F := fun x : (Fin n → ℝ) × ℝ × ℝ => (g (x.1,x.2.1),l (x.1,x.2.2))
  have df : Differentiable ℝ F := by unfold F; fun_prop
  have dense : Dense (range F)ᶜ := by
    apply df.dense_compl_range_of_finrank_lt_finrank
    simpa [Module.finrank_prod,E,finrank_euclideanSpace,Module.finrank_pi, Nat.add_assoc] using dim
  let j := fun x : P × I × I => (e x.1,(x.2.1 : ℝ),(x.2.2 : ℝ))
  have cj : Continuous j := by unfold j; fun_prop
  let K := range (F ∘ j)
  have ck : IsClosed K := (isCompact_range (df.continuous.comp cj)).isClosed
  let U : Set (E m) := ball 0 (1/8)
  have ou : IsOpen U := isOpen_ball
  have nu : U.Nonempty := ⟨0,mem_ball_self (by norm_num)⟩
  have eq : allowed e g l = Prod.fst '' (Kᶜ ∩ Prod.snd ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨z,hz,h⟩
      refine ⟨(y,z),⟨?_,hz⟩,rfl⟩
      rintro ⟨⟨a,s,t⟩,eq⟩
      exact h a s t (congrArg Prod.fst eq) (congrArg Prod.snd eq)
    rintro ⟨⟨y,z⟩,⟨no,hz⟩,rfl⟩
    exact ⟨z,hz,fun a s t h h' => no ⟨(a,s,t),Prod.ext h h'⟩⟩
  rw [eq]
  refine ⟨isOpenMap_fst _ (ck.isOpen_compl.inter (ou.preimage continuous_snd)),?_⟩
  apply dense_iff_inter_open.mpr
  intro V ov nv
  obtain ⟨p,⟨hv,hu⟩,hp⟩ := dense_iff_inter_open.mp dense (V ×ˢ U) (ov.prod ou) (nv.prod nu)
  exact ⟨p.1,hv,p,⟨fun ⟨x,hx⟩ => hp ⟨j x,hx⟩,hu⟩,rfl⟩

private theorem compactFoot {f : P × I → X} (hf : Continuous f)
    {c : R.Label} {x : X} (hx : x ∈ R.cell c) : IsCompact (footprint f x) := by
  obtain ⟨z,rfl⟩ := hx
  have cl := StagedAttachment.closedCoordinates R c {interiorInclusion _ z} isClosed_singleton
    (singleton_subset_iff.mpr (mem_range_self z))
  rw [image_singleton] at cl
  convert (cl.preimage hf).isCompact.image continuous_fst using 1
  symm
  ext a
  constructor
  · rintro ⟨⟨b,s⟩,h,rfl⟩
    exact ⟨s,h⟩
  · rintro ⟨s,h⟩
    exact ⟨(a,s),h,rfl⟩

omit [CompactSpace P] in
private theorem combine {J : Set R.Label} [Finite J] {e : P → Fin n → ℝ}
    {f : P × I → X} (hf : Continuous f) (M : ∀ i : J, Modification R i.val e f) :
    ∃ H : I × P × I → X, Continuous H ∧ (∀ x, H (0,x) = f x) ∧
      (∀ t x, H (t,x) = f x ∨ ∃ d ∈ J, f x ∈ R.cell d ∧ H (t,x) ∈ R.cell d) ∧
      ∀ (i : J) x (y : Disk (R.dim i.val)), dist y.val 0 < 1/8 →
        H (1,x) = R.chart i.val y → (M i).g (ambient e x) = y.val := by
  classical
  let L := fun i : J => box R i.val f
  have cellOf (i : J) {x} (h : x ∈ L i) : f x ∈ R.cell i.val :=
    coreCell R i.val (by norm_num : (1:ℝ)/2 < 1) h
  have ex (p : I × P × I) : ∃ y, (∀ i, p.2 ∈ L i → y = (M i).h p) ∧
      ((∀ i, p.2 ∉ L i) → y = f p.2) := by
    by_cases h : ∃ i, p.2 ∈ L i
    · obtain ⟨i,hi⟩ := h
      refine ⟨(M i).h p,fun j hj => ?_, fun a => (a i hi).elim⟩
      have eq : i = j := Subtype.ext (StagedAttachment.uniqueCell R (cellOf i hi) (cellOf j hj))
      rw [eq]
    exact ⟨f p.2,fun i hi => (h ⟨i,hi⟩).elim,fun _ => rfl⟩
  choose H hH using ex
  refine ⟨H,?_,?_,?_,?_⟩
  · let D := fun i : J => (Prod.snd ⁻¹' L i : Set (I × P × I))
    let U := (Prod.snd ⁻¹' (⋃ i, interior (L i))ᶜ : Set (I × P × I))
    have cd (i : J) : IsClosed (D i) :=
      ((coreClosed R i.val (by norm_num : (1:ℝ)/2 < 1)).preimage hf).preimage continuous_snd
    have cu : IsClosed U :=
      (isOpen_iUnion (fun _ => isOpen_interior)).isClosed_compl.preimage continuous_snd
    have hu : ContinuousOn H U := by
      apply (hf.comp continuous_snd).continuousOn.congr
      intro p hp
      by_cases h : ∃ i, p.2 ∈ L i
      · obtain ⟨i,hi⟩ := h
        exact ((hH p).1 i hi).trans ((M i).fixed _ _ hi
          (fun hin => hp (mem_iUnion.mpr ⟨i,hin⟩)))
      exact (hH p).2 (not_exists.mp h)
    have hd : ContinuousOn H (⋃ i, D i) :=
      (locallyFinite_of_finite D).continuousOn_iUnion cd fun i =>
        (M i).cont.congr fun p hp => (hH p).1 i hp
    have cov : U ∪ (⋃ i, D i) = univ := by
      apply eq_univ_of_forall
      intro p
      by_cases h : p.2 ∈ ⋃ i, interior (L i)
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h
        exact .inr (mem_iUnion.mpr ⟨i,show p.2 ∈ L i from interior_subset hi⟩)
      exact .inl h
    exact continuousOn_univ.mp (cov ▸ hu.union_of_isClosed hd cu (isClosed_iUnion_of_finite cd))
  · intro x
    by_cases h : ∃ i, x ∈ L i
    · obtain ⟨i,hi⟩ := h
      exact ((hH (0,x)).1 i hi).trans ((M i).start x hi)
    exact (hH (0,x)).2 (not_exists.mp h)
  · intro t x
    by_cases h : ∃ i, x ∈ L i
    · obtain ⟨i,hi⟩ := h
      rw [(hH (t,x)).1 i hi]
      exact .inr ⟨i,i.property,cellOf i hi,(M i).stays _ _ hi⟩
    exact .inl ((hH (t,x)).2 (not_exists.mp h))
  intro i x y hy eq
  have hi : x ∈ L i := by
    by_cases h : ∃ j, x ∈ L j
    · obtain ⟨j,hj⟩ := h
      have h₁ : H (1,x) ∈ R.cell j.val := by
        rw [(hH (1,x)).1 j hj]
        exact (M j).stays _ _ hj
      have h₂ : H (1,x) ∈ R.cell i.val := by
        rw [eq]
        exact ⟨⟨y.val,mem_ball.mpr (hy.trans (by norm_num))⟩,rfl⟩
      have eij : i = j := Subtype.ext (StagedAttachment.uniqueCell R h₂ h₁)
      exact eij.symm ▸ hj
    exact ⟨y,show dist y.val 0 ≤ 1/2 from hy.le.trans (by norm_num),
      eq.symm.trans ((hH (1,x)).2 (not_exists.mp h))⟩
  exact (M i).hit x hi y hy (((hH (1,x)).1 i hi).symm.trans eq)


theorem separateCells : separationSpec.{u} := by
  classical
  intro X _ A R S fin hs c B hc notB sub delC delB n dim P _ _ e he ie f hf hS
  let J := insert c B
  have js : J ⊆ S := insert_subset hc sub
  let : Finite J := (fin.subset js).to_subtype
  let : Finite B := (fin.subset sub).to_subtype
  have del (i : J) : R.stable (S \ {i.val}) := by
    rcases i.property with h|h
    · rw [show i.val = c from h]
      exact delC
    exact delB _ h
  let M := fun i : J => (makeModification R hs i.val (js i.property) (del i) he ie hf hS).some
  obtain ⟨H,hH,start,stays,hit⟩ := combine R hf M
  let a : J := ⟨c,mem_insert _ _⟩
  let b : B → J := fun i => ⟨i.val,mem_insert_of_mem _ i.property⟩
  let U := fun i : B => allowed e (M a).g (M (b i)).g
  have good (i : B) : IsOpen (U i) ∧ Dense (U i) :=
    genericPair he (M a).diff (M (b i)).diff (dim _ i.property)
  have dense : Dense (⋂ i, U i) :=
    dense_iInter_of_isOpen (fun i => (good i).1) (fun i => (good i).2)
  obtain ⟨y,hy,all⟩ := dense_iff_inter_open.mp dense (ball 0 (1/8)) isOpen_ball
    ⟨0,mem_ball_self (by norm_num)⟩
  have choices (i : B) : ∃ z : E (R.dim i.val), dist z 0 < 1/8 ∧ ∀ x : P, ∀ s t : I,
      (M a).g (ambient e (x,s)) = y → (M (b i)).g (ambient e (x,t)) ≠ z :=
    mem_iInter.mp all i
  choose z hz avoid using choices
  let q : OpenDisk (R.dim c) := ⟨y,ball_subset_ball (by norm_num : (1:ℝ)/8 ≤ 1) hy⟩
  let p : ∀ i : B, OpenDisk (R.dim i.val) := fun i =>
    ⟨z i,mem_ball.mpr ((hz i).trans (by norm_num))⟩
  let Q := R.chart c (interiorInclusion _ q)
  let W := fun i : B => R.chart i.val (interiorInclusion _ (p i))
  have hq : Q ∈ R.cell c := ⟨q,rfl⟩
  have hw (i : B) : W i ∈ R.cell i.val := ⟨p i,rfl⟩
  have endCont : Continuous (fun x => H (1,x)) := hH.comp (continuous_const.prodMk continuous_id)
  refine ⟨H,Q,W,hH,start,?_,stays,hq,hw,compactFoot R endCont hq,
    isCompact_iUnion (fun i => compactFoot R endCont (hw i)),?_⟩
  · rintro _ ⟨⟨t,x⟩,rfl⟩
    rcases stays t x with eq|⟨d,hd,_,h⟩
    · rw [eq]; exact hS (mem_range_self _)
    exact Or.inr (mem_iUnion₂.mpr ⟨d,js hd,h⟩)
  rw [disjoint_iUnion_right]
  intro i
  apply Set.disjoint_left.mpr
  rintro x ⟨s,es⟩ ⟨t,et⟩
  exact avoid i x s t (hit a (x,s) (interiorInclusion _ q) (mem_ball.mp hy) es)
    (hit (b i) (x,t) (interiorInclusion _ (p i)) (hz i) et)



open P202Specs.Topology

/-- A W-cell attaches directly to the base. T is stable, and maximality
is tested only among the retained T-cells, in attachment order. -/
theorem oneLayerConditions {W : Set R.Label} {m k : ℕ}
    (hs : R.stable S)
    (hw : ∀ b ∈ W, ∀ x, R.chart b (boundaryInclusion _ x) ∈ A)
    (ht : R.stable Wᶜ)
    (mw : ∀ b ∈ W, R.dim b = m) (kt : ∀ d ∉ W, k ≤ R.dim d)
    {c : R.Label} (hc : c ∈ S \ W) (mx : ∀ d ∈ S \ W, ¬ R.before c d)
    (dim : n + 1 ≤ m + k - 2) :
    R.stable (S \ {c}) ∧ (∀ b ∈ S ∩ W, R.stable (S \ {b})) ∧
      (∀ b ∈ S ∩ W, n + 2 < R.dim c + R.dim b) := by
  have del (i : R.Label) (hi : i = c ∨ i ∈ W) : R.stable (S \ {i}) := by
    intro d hd x
    by_cases h : d ∈ W
    · exact .inl (hw d h x)
    rcases hs d hd.1 x with ha|ha
    · exact .inl ha
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp ha
    apply (StagedAttachment.partMem R hx).mpr
    refine ⟨hj,fun eq => ?_⟩
    change j = i at eq
    subst j
    rcases hi with rfl|hi
    · exact mx d ⟨hd.1,h⟩ (earlier R hx (R.boundary d x))
    exact ((StagedAttachment.partMem R hx).mp (ht d h x)) hi
  refine ⟨del c (.inl rfl),fun b hb => del b (.inr hb.2),?_⟩
  intro b hb
  rw [mw b hb.2]
  have := kt c hc.2
  omega

theorem support_preserves {x y : X} {J : Set R.Label}
    (supp : y = x ∨ ∃ i ∈ J, x ∈ R.cell i ∧ y ∈ R.cell i) :
    (x ∈ A → y = x) ∧ ∀ B, x ∈ R.part B → y ∈ R.part B := by
  rcases supp with rfl|⟨i,_,hi,hy⟩
  · exact ⟨fun _ => rfl,fun _ => id⟩
  refine ⟨fun h => ?_,fun _ h => (StagedAttachment.partMem R hy).mpr ((StagedAttachment.partMem R hi).mp h)⟩
  exact (StagedAttachment.outside R hi h).elim

open JointTopology.Homotopy.HRel.Spec

/-- Restrict the supported deformation to either end, with values in W.
This gives equality of the two cubical classes in the source pair. -/
theorem sourceEndClass {W J : Set R.Label} {a : A}
    (F : I × UnitCube n × I → X) (hF : Continuous F)
    (supp : ∀ t x, F (t,x) = F (0,x) ∨
      ∃ i ∈ J, F (0,x) ∈ R.cell i ∧ F (t,x) ∈ R.cell i)
    (inW : ∀ x, F (0,x) ∈ R.part W)
    (adm : admissible n A a ⟨fun x => F (0,x),hF.comp (continuous_const.prodMk continuous_id)⟩) :
    ∃ f g : relativeCube n ((Subtype.val : R.part W → X) ⁻¹' A)
        (⟨⟨a.val,Or.inl a.property⟩,a.property⟩),
      (∀ x, (f.val x).val = F (0,x)) ∧ (∀ x, (g.val x).val = F (1,x)) ∧
      Quotient.mk (relativeSetoid _ _ _) f = Quotient.mk _ g := by
  let G : C(I × UnitCube n × I,R.part W) :=
    ⟨fun p => ⟨F p,(support_preserves R (supp p.1 p.2)).2 W (inW p.2)⟩,hF.subtype_mk _⟩
  let u := fun t : I => (⟨fun x => G (t,x),G.continuous.comp
    (continuous_const.prodMk continuous_id)⟩ : C(UnitCube n × I,R.part W))
  let A' := (Subtype.val : R.part W → X) ⁻¹' A
  let a' : A' := ⟨⟨a.val,Or.inl a.property⟩,a.property⟩
  have hu (t : I) : admissible n A' a' (u t) := by
    constructor
    · intro x hx
      have eq : F (0,x) = a.val := adm.1 x hx
      exact Subtype.ext (((support_preserves R (supp t x)).1 (eq.symm ▸ a.property)).trans eq)
    · intro x hx
      have mem : F (0,x) ∈ A := adm.2 hx
      change F (t,x) ∈ A
      exact ((support_preserves R (supp t x)).1 mem).symm ▸ mem
  refine ⟨⟨u 0,hu 0⟩,⟨u 1,hu 1⟩,fun _ => rfl,fun _ => rfl,Quotient.sound ?_⟩
  exact ⟨(⟨⟨G,fun _ => rfl,fun _ => rfl⟩,hu⟩ :
    ContinuousMap.HomotopyWith (u 0) (u 1) (admissible n A' a'))⟩

end JointTopology.StagedAttachment


namespace JointTopology.RelativeCWAttachment
open private casesDisk old lower interiorInj stageMono nextStage cover RelativeCWAttachment.closedByStages RelativeCWAttachment.partMem
  RelativeCWAttachment.uniqueCell RelativeCWAttachment.closedCoordinates
  RelativeCWAttachment.chartIn from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelCompact

theorem finiteDomain : finiteDomainSpec.{u} := by
  intro X _ A R P _ _ f hf
  obtain ⟨_,S,hS,hs,_,h⟩ := compactContainment R _ (isCompact_range hf)
  exact ⟨S,hS,hs,h⟩

variable {X : Type u} [TopologicalSpace X] {A : Set X} (R : RelativeCWAttachment X A)
  {S : Set R.Label} {n : ℕ}

/-- Dimension layers are stages ordered by the dimension of their cells. -/
private def stagedForSeparation : StagedAttachment X A where
  Label := R.Label
  dim := Sigma.fst
  before := fun c d => c.1 < d.1
  wf := (measure (fun c : R.Label => c.1)).wf
  chart := fun c => ⟨R.chart c, ((R.layer c.1).disk c.2).continuous.subtype_val⟩
  fresh := by
    intro c x hx
    have h0 : R.chart c (interiorInclusion _ x) ∈ R.stage 0 := by rw [R.initial]; exact hx
    exact Nat.not_lt_zero _ (lower R (c := c) ⟨x,rfl⟩ h0)
  distinct := by
    intro c d x y h
    exact RelativeCWAttachment.uniqueCell R (c := c) (d := d)
      (x := R.chart d (interiorInclusion _ y)) ⟨x,h⟩ ⟨y,rfl⟩
  inj := fun c _ _ h => interiorInj R c h
  cover := cover R
  prior := fun c => R.stage c.1
  prior_eq := by
    intro c
    ext x
    constructor
    · intro hx
      rcases cover R x with h|⟨d,hd⟩
      · exact .inl h
      exact .inr (mem_iUnion₂.mpr ⟨d,lower R hd hx,hd⟩)
    rintro (h|h)
    · exact stageMono R (Nat.zero_le c.1) (by rw [R.initial]; exact h)
    obtain ⟨d,hd,hx⟩ := mem_iUnion₂.mp h
    exact stageMono R (Nat.succ_le_of_lt hd) (nextStage R (c := d) hx)
  boundary := old R
  prior_weak := by
    intro c F ha hd
    suffices ∀ n, (∀ d : R.Label, d.1 < n → IsClosed (R.chart d ⁻¹' F)) →
        IsClosed ((Subtype.val : R.stage n → X) ⁻¹' F) from this c.1 hd
    intro n
    induction n with
    | zero => intro _; rw [R.initial]; exact ha
    | succ n ih =>
      intro h
      apply (R.layer n).quotient_map.isCoinducing.isClosed_preimage.mp
      exact isClosed_sum_iff.mpr ⟨ih fun d lt => h d (Nat.lt_succ_of_lt lt),
        isClosed_sigma_iff.mpr fun i => h ⟨n,i⟩ (Nat.lt_succ_self n)⟩
  weak := fun F ha hd => RelativeCWAttachment.closedByStages R F ha fun c => .inl (hd c)

theorem separateCells : separationSpec.{u} := by
  intro X _ A R
  exact StagedAttachment.separateCells R.stagedForSeparation

open P202Specs.Topology

theorem cubeParameters (n : ℕ) :
    ∃ e : UnitCube n → Fin n → ℝ, Continuous e ∧ Function.Injective e :=
  ⟨fun x i => (x i : ℝ),continuous_pi fun i => (continuous_apply i).subtype_val,
    fun _ _ h => funext fun i => Subtype.ext (congrFun h i)⟩

theorem cylinderParameters (n : ℕ) :
    ∃ e : I × UnitCube n → Fin (n+1) → ℝ, Continuous e ∧ Function.Injective e := by
  obtain ⟨e,he,ie⟩ := cubeParameters n
  refine ⟨fun p => Fin.cons (p.1 : ℝ) (e p.2),continuous_pi ?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using
        (continuous_fst (X := I) (Y := UnitCube n)).subtype_val
    | succ i => simp only [Fin.cons_succ]; exact
        ((continuous_apply i).comp (he.comp (continuous_snd (X := I))))
  · intro x y h
    obtain ⟨a,b⟩ := Fin.cons_injective2 h
    exact Prod.ext (Subtype.ext a) (ie b)

/-- W consists of a single layer attached to A, and T is stable.
Only the dimensions of the remaining T cells enter the maximality test. -/
theorem oneLayerConditions {W : Set R.Label} {m k : ℕ}
    (hs : R.stable S) (hw : R.stable W) (ht : R.stable Wᶜ)
    (mw : ∀ b ∈ W, b.1 = m) (kt : ∀ d ∉ W, k ≤ d.1)
    {c : R.Label} (hc : c ∈ S \ W) (mx : ∀ d ∈ S \ W, d.1 ≤ c.1)
    (dim : n + 1 ≤ m + k - 2) :
    R.stable (S \ {c}) ∧ (∀ b ∈ S ∩ W, R.stable (S \ {b})) ∧
      (∀ b ∈ S ∩ W, n + 2 < c.1 + b.1) := by
  have dep (d : R.Label) (x : Sphere d.1) (i : R.Label)
      (hi : R.chart d (boundaryInclusion _ x) ∈ R.cell i) : i ∉ W ∧ d ∉ W := by
    have lt := lower R hi (old R d x)
    have nd : d ∉ W := by
      intro h
      have mem := (RelativeCWAttachment.partMem R hi).mp (hw d h x)
      rw [mw i mem,mw d h] at lt
      exact lt_irrefl _ lt
    exact ⟨(RelativeCWAttachment.partMem R hi).mp (ht d nd x),nd⟩
  refine ⟨?_,?_,?_⟩
  · intro d hd x
    rcases hs d hd.1 x with h|h
    · exact .inl h
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp h
    apply (RelativeCWAttachment.partMem R h).mpr
    refine ⟨hi,fun eq => ?_⟩
    change i = c at eq
    subst i
    exact (mx d ⟨hd.1,(dep d x c h).2⟩).not_gt (lower R h (old R d x))
  · intro b hb d hd x
    rcases hs d hd.1 x with h|h
    · exact .inl h
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp h
    apply (RelativeCWAttachment.partMem R h).mpr
    refine ⟨hi,fun eq => ?_⟩
    change i = b at eq
    exact (dep d x i h).1 (eq.symm ▸ hb.2)
  intro b hb
  rw [mw b hb.2]
  have := kt c hc.2
  omega

theorem support_preserves {x y : X} {J : Set R.Label}
    (supp : y = x ∨ ∃ i ∈ J, x ∈ R.cell i ∧ y ∈ R.cell i) :
    (x ∈ A → y = x) ∧ ∀ B, x ∈ R.part B → y ∈ R.part B := by
  rcases supp with rfl|⟨i,_,hi,hy⟩
  · exact ⟨fun _ => rfl,fun _ => id⟩
  refine ⟨fun h => ?_,fun _ h => (RelativeCWAttachment.partMem R hy).mpr ((RelativeCWAttachment.partMem R hi).mp h)⟩
  have h0 : x ∈ R.stage 0 := by rw [R.initial]; exact h
  exact (Nat.not_lt_zero _ (lower R hi h0)).elim

open JointTopology.Homotopy.HRel.Spec

/-- Restrict the supported deformation to either end, with values in W.
This gives equality of the two cubical classes in the source pair. -/
theorem sourceEndClass {W J : Set R.Label} {a : A}
    (F : I × UnitCube n × I → X) (hF : Continuous F)
    (supp : ∀ t x, F (t,x) = F (0,x) ∨
      ∃ i ∈ J, F (0,x) ∈ R.cell i ∧ F (t,x) ∈ R.cell i)
    (inW : ∀ x, F (0,x) ∈ R.part W)
    (adm : admissible n A a ⟨fun x => F (0,x),hF.comp (continuous_const.prodMk continuous_id)⟩) :
    ∃ f g : relativeCube n ((Subtype.val : R.part W → X) ⁻¹' A)
        (⟨⟨a.val,Or.inl a.property⟩,a.property⟩),
      (∀ x, (f.val x).val = F (0,x)) ∧ (∀ x, (g.val x).val = F (1,x)) ∧
      Quotient.mk (relativeSetoid _ _ _) f = Quotient.mk _ g := by
  let G : C(I × UnitCube n × I,R.part W) :=
    ⟨fun p => ⟨F p,(support_preserves R (supp p.1 p.2)).2 W (inW p.2)⟩,hF.subtype_mk _⟩
  let u := fun t : I => (⟨fun x => G (t,x),G.continuous.comp
    (continuous_const.prodMk continuous_id)⟩ : C(UnitCube n × I,R.part W))
  let A' := (Subtype.val : R.part W → X) ⁻¹' A
  let a' : A' := ⟨⟨a.val,Or.inl a.property⟩,a.property⟩
  have hu (t : I) : admissible n A' a' (u t) := by
    constructor
    · intro x hx
      have eq : F (0,x) = a.val := adm.1 x hx
      exact Subtype.ext (((support_preserves R (supp t x)).1 (eq.symm ▸ a.property)).trans eq)
    · intro x hx
      have mem : F (0,x) ∈ A := adm.2 hx
      change F (t,x) ∈ A
      exact ((support_preserves R (supp t x)).1 mem).symm ▸ mem
  refine ⟨⟨u 0,hu 0⟩,⟨u 1,hu 1⟩,fun _ => rfl,fun _ => rfl,Quotient.sound ?_⟩
  exact ⟨(⟨⟨G,fun _ => rfl,fun _ => rfl⟩,hu⟩ :
    ContinuousMap.HomotopyWith (u 0) (u 1) (admissible n A' a'))⟩

end JointTopology.RelativeCWAttachment

