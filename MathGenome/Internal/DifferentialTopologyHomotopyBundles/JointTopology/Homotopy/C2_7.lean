import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C2_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSeparate
import Mathlib.SetTheory.Ordinal.Rank
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Metric P202.Cellular P202Specs.Topology
open scoped unitInterval
universe u
namespace JointTopology.StagedAttachment
open RelativeCWAttachment (footprint cubeParameters cylinderParameters)
open private RelativeCWAttachment.casesDisk StagedAttachment.outside StagedAttachment.partMem StagedAttachment.uniqueCell StagedAttachment.closedCoordinates
  StagedAttachment.closedInSpace StagedAttachment.closedPart StagedAttachment.chartIn StagedAttachment.enlarge from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelCompact
open JointTopology.Homotopy.HRel.Spec
variable {X : Type u} [TopologicalSpace X] {A : Set X} (R : StagedAttachment X A)
  {S W : Set R.Label} {n : ℕ} {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]

/-- Expand a small neighborhood of w to the disk. The vector v vanishes only at w
and equals the position vector on the sphere. Compactness gives a uniform positive
cutoff on K by testing closed coordinate sets, even for a non-Hausdorff base. -/
private theorem diskMove (c : R.Label) (p : X) (hp : p ∈ R.cell c)
    (K : Set X) (hk : IsCompact K) (avoid : p ∉ K) :
    ∃ D : C(Disk (R.dim c) × I, Disk (R.dim c)), (∀ z, D (z,0) = z) ∧
      (∀ x t, D (boundaryInclusion _ x,t) = boundaryInclusion _ x) ∧
      ∀ z, R.chart c z ∈ K → ∃ x, D (z,1) = boundaryInclusion _ x := by
  obtain ⟨w,rfl⟩ := hp
  let E := EuclideanSpace ℝ (Fin (R.dim c))
  let v : Disk (R.dim c) → E := fun z => z.val - ((1 - ‖z.val‖) / (1 - ‖w.val‖)) • w.val
  have hv : Continuous v := by unfold v; fun_prop
  have hw : ‖w.val‖ < 1 := by simpa only [mem_ball,dist_zero_right] using w.property
  have bd (x : Sphere (R.dim c)) : v (boundaryInclusion _ x) = x.val := by
    have hx : ‖x.val‖ = 1 := by simp
    change x.val - ((1 - ‖x.val‖) / _) • w.val = _
    simp [hx]
  have zero (z : Disk (R.dim c)) (h : v z = 0) : z = interiorInclusion _ w := by
    have hz : ‖z.val‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using z.property
    let r := (1 - ‖z.val‖) / (1 - ‖w.val‖)
    have hr : 0 ≤ r := div_nonneg (by linarith) (by linarith)
    have e : z.val = r • w.val := sub_eq_zero.mp h
    have e' := congrArg norm e
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr] at e'
    have er : r * (1 - ‖w.val‖) = 1 - ‖z.val‖ := div_mul_cancel₀ _ (by linarith)
    have : r = 1 := by linarith
    exact Subtype.ext (e.trans (by rw [this,one_smul]; rfl))
  let J := Ioo (0 : ℝ) 1
  let B (r : J) := {z : Disk (R.dim c) | ‖v z‖ ≤ r.val}
  let F (r : J) := R.chart c '' B r
  have closed (r : J) : IsClosed (F r) := by
    apply StagedAttachment.closedCoordinates R c _ (isClosed_le hv.norm continuous_const)
    intro z hz
    rcases RelativeCWAttachment.casesDisk z with h|⟨x,rfl⟩
    · exact h
    change ‖v _‖ ≤ r.val at hz
    rw [bd] at hz
    have hx : ‖x.val‖ = 1 := by simp
    exact (r.property.2.not_ge (hx ▸ hz)).elim
  let j : J := ⟨1/2, by constructor <;> norm_num⟩
  have mono : Monotone F := fun _ _ le => image_mono fun _ h => le_trans h (show _ ≤ _ from Subtype.coe_le_coe.mpr le)
  have dis : Disjoint K (⋂ r, F r) := by
    refine disjoint_left.mpr fun y hy h => ?_
    obtain ⟨z,hz,rfl⟩ := mem_iInter.mp h j
    have inner (r : J) (u : Disk (R.dim c)) (hu : u ∈ B r) :
        ∃ x, interiorInclusion _ x = u := by
      rcases RelativeCWAttachment.casesDisk u with h'|⟨x,rfl⟩
      · exact h'
      change ‖v _‖ ≤ r.val at hu
      rw [bd] at hu
      have hx : ‖x.val‖ = 1 := by simp
      exact (r.property.2.not_ge (hx ▸ hu)).elim
    obtain ⟨x,rfl⟩ := inner j z hz
    apply avoid
    have vz : v (interiorInclusion _ x) = 0 := by
      by_contra hn
      obtain ⟨r,hr,hle⟩ := exists_between (lt_min (norm_pos_iff.mpr hn) zero_lt_one)
      let i : J := ⟨r,hr,(lt_min_iff.mp hle).2⟩
      obtain ⟨u,hu,eq⟩ := mem_iInter.mp h i
      obtain ⟨a,rfl⟩ := inner i u hu
      obtain rfl := R.inj c eq
      exact (lt_min_iff.mp hle).1.not_ge hu
    rw [zero _ vz] at hy
    exact hy
  have : Nonempty J := ⟨j⟩
  obtain ⟨r,hr⟩ := hk.elim_directed_family_closed F closed dis
    (fun i l => ⟨min i l,mono (min_le_left _ _),mono (min_le_right _ _)⟩)
  let g (z : Disk (R.dim c)) := max r.val ‖v z‖
  have gp (z) : 0 < g z := lt_of_lt_of_le r.property.1 (le_max_left _ _)
  let f (z : Disk (R.dim c)) := (g z)⁻¹ • v z
  have cf : Continuous f := ((continuous_const.max hv.norm).inv₀ (fun z => (gp z).ne')).smul hv
  have nf (z) : ‖f z‖ = ‖v z‖ / g z := by
    simp [f,norm_smul,Real.norm_eq_abs,abs_of_pos (gp z),div_eq_mul_inv,mul_comm]
  have mem (z) : f z ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall,dist_zero_right,nf,div_le_iff₀ (gp z),one_mul]
    exact le_max_right _ _
  refine ⟨⟨fun z => ⟨(1 - z.2.val) • z.1.val + z.2.val • f z.1,
    convex_closedBall _ _ z.1.property (mem _) (sub_nonneg.mpr z.2.property.2)
      z.2.property.1 (by ring)⟩, ?_⟩, ?_, ?_, ?_⟩
  · apply Continuous.subtype_mk; fun_prop
  · intro z; apply Subtype.ext; simp
  · intro x t
    have hx : ‖x.val‖ = 1 := by simp
    have fx : f (boundaryInclusion _ x) = x.val := by
      simp [f,g,bd,hx,max_eq_right r.property.2.le]
    apply Subtype.ext
    change (1 - t.val) • x.val + t.val • f _ = x.val
    rw [fx,← add_smul,sub_add_cancel,one_smul]
  · intro z hz
    have lt : r.val < ‖v z‖ := lt_of_not_ge fun le =>
      disjoint_left.mp hr hz ⟨z,le,rfl⟩
    have eq : ‖f z‖ = 1 := by
      rw [nf,show g z = ‖v z‖ from max_eq_right lt.le,div_self (r.property.1.trans lt).ne']
    refine ⟨⟨f z,by simpa [mem_sphere] using eq⟩,Subtype.ext ?_⟩
    change (1 - (1 : I).val) • z.val + (1 : I).val • f z = f z
    simp
/-- Glue disk deformations on a family of removable cells. Currying in time
lets us check continuity directly on the base and characteristic disks. -/
private theorem push (hs : R.stable S) (B : Set R.Label) (sub : B ⊆ S)
    (last : ∀ b ∈ B, R.stable (S \ {b}))
    (K : Set X) (hk : IsCompact K) (missed : ∀ b ∈ B, ∃ p ∈ R.cell b, p ∉ K) :
    ∃ D : X → C(I,X), ContinuousOn D (R.part S) ∧ (∀ x, D x 0 = x) ∧
      (∀ x ∈ A, ∀ t, D x t = x) ∧
      (∀ U, R.stable U → ∀ x ∈ R.part U, ∀ t, D x t ∈ R.part U) ∧
      (∀ U, Disjoint U B → ∀ x ∈ R.part U, ∀ t, D x t = x) ∧
      ∀ x ∈ R.part S, x ∈ K → D x 1 ∈ R.part (S \ B) := by
  classical
  choose p hp ha using missed
  choose M start bd finish using fun b hb => diskMove R b (p b hb) (hp b hb) K hk (ha b hb)
  let Q (x : X) := ∃ b ∈ B, x ∈ R.cell b
  have moves (x : X) : ∃ d : C(I,X), (¬ Q x → ∀ t, d t = x) ∧
      ∀ b (hb : b ∈ B) (z : OpenDisk (R.dim b)), R.chart b (interiorInclusion _ z) = x →
        ∀ t, d t = R.chart b (M b hb (interiorInclusion _ z,t)) := by
    by_cases h : Q x
    · obtain ⟨b,hb,z,rfl⟩ := h
      have ch : Continuous (R.chart b) :=
        (R.chart b).continuous
      refine ⟨⟨fun t => R.chart b (M b hb (interiorInclusion _ z,t)),
        ch.comp ((M b hb).continuous.comp (continuous_const.prodMk continuous_id))⟩,
        fun hn => (hn ⟨b,hb,z,rfl⟩).elim,?_⟩
      intro i hi w e t
      have eq := StagedAttachment.uniqueCell R (c := i) (d := b) ⟨w,e⟩ ⟨z,rfl⟩
      subst i
      obtain rfl := R.inj b e
      rfl
    exact ⟨ContinuousMap.const _ x,fun _ _ => rfl, fun b hb z e => (h ⟨b,hb,z,e⟩).elim⟩
  choose D fixed act using moves
  have base (x : X) (hx : x ∈ A) := fixed x (by
    rintro ⟨b,_,h⟩
    exact StagedAttachment.outside R h hx)
  have outside (x : X) (hx : x ∈ R.part S) (hn : ¬ Q x) : x ∈ R.part (S \ B) := by
    rcases hx with h|h
    · exact Or.inl h
    obtain ⟨b,hb,h⟩ := mem_iUnion₂.mp h
    exact (StagedAttachment.partMem R h).mpr ⟨hb,fun e => hn ⟨b,e,h⟩⟩
  have edge (b) (hb : b ∈ S) (z : Sphere (R.dim b)) :
      ¬ Q (R.chart b (boundaryInclusion _ z)) := by
    rintro ⟨i,hi,h⟩
    by_cases e : b = i
    · subst i; exact R.wf.irrefl.irrefl b (R.earlier h (R.boundary b z))
    exact ((StagedAttachment.partMem R h).mp (last i hi b ⟨hb,e⟩ z)).2 rfl
  refine ⟨D,?_,?_,base,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict,continuous_iff_isClosed]
    intro L hl
    have ct : Continuous (fun x : A => D x.val) := by
      have eq : (fun x : A => D x.val) =
          (⟨fun u : A × I => u.1.val,continuous_fst.subtype_val⟩ : C(A × I,X)).curry := by
        ext x t; exact base _ x.property t
      rw [eq]; exact ContinuousMap.continuous _
    have cd (b) (hb : b ∈ S) : Continuous (D ∘ R.chart b) := by
      have ch : Continuous (R.chart b) :=
        (R.chart b).continuous
      by_cases h : b ∈ B
      · let G : C(Disk (R.dim b) × I,X) := ⟨_,ch.comp (M b h).continuous⟩
        suffices D ∘ R.chart b = G.curry by rw [this]; exact G.curry.continuous
        ext z t
        change D (R.chart b z) t = R.chart b (M b h (z,t))
        rcases RelativeCWAttachment.casesDisk z with ⟨w,rfl⟩|⟨w,rfl⟩
        · exact act _ b h w rfl t
        rw [bd]; exact fixed _ (edge b hb w) t
      let G : C(Disk (R.dim b) × I,X) := ⟨_,ch.comp continuous_fst⟩
      suffices D ∘ R.chart b = G.curry by rw [this]; exact G.curry.continuous
      ext z t
      apply fixed
      rcases RelativeCWAttachment.casesDisk z with ⟨w,rfl⟩|⟨w,rfl⟩
      · rintro ⟨i,hi,he⟩
        exact h ((StagedAttachment.uniqueCell R he (d := b) ⟨w,rfl⟩) ▸ hi)
      exact edge b hb w
    rw [show (R.part S).domRestrict D ⁻¹' L = (Subtype.val : R.part S → X) ⁻¹' (R.part S ∩ D ⁻¹' L) by ext x; exact (and_iff_right x.property).symm]
    refine IsClosed.preimage continuous_subtype_val (StagedAttachment.closedInSpace R inter_subset_left ?_ ?_)
    · exact ((StagedAttachment.closedPart R hs).preimage continuous_subtype_val).inter (hl.preimage ct)
    · intro b hb
      exact ((StagedAttachment.closedPart R hs).preimage (show Continuous (R.chart b) from
        (R.chart b).continuous)).inter (hl.preimage (cd b hb))
  · intro x
    by_cases h : Q x
    · obtain ⟨b,hb,z,rfl⟩ := h
      simp only [Function.comp_apply]
      rw [act _ b hb z rfl,start]
    exact fixed x h _
  · intro U hu x hx t
    by_cases h : Q x
    · obtain ⟨b,hb,z,rfl⟩ := h
      simp only [Function.comp_apply]
      rw [act _ b hb z rfl]
      exact StagedAttachment.chartIn R hu ((StagedAttachment.partMem R (c := b) ⟨z,rfl⟩).mp hx) _
    rw [fixed x h]; exact hx
  · intro U dis x hx
    apply fixed
    rintro ⟨b,hb,h⟩
    exact disjoint_left.mp dis ((StagedAttachment.partMem R h).mp hx) hb
  · intro x hx hK
    by_cases h : Q x
    · obtain ⟨b,hb,z,rfl⟩ := h
      obtain ⟨w,hw⟩ := finish b hb _ hK
      simp only [Function.comp_apply]
      rw [act _ b hb z rfl,hw]
      exact outside _ (hs b (sub hb) w) (edge b (sub hb) w)
    rw [fixed x h]; exact outside _ hx h

private def valid (W : Set R.Label) (a : A) (L E : Set P) (f : C(P × I,X)) : Prop :=
  (∀ x, f (x,0) = a.val) ∧ (∀ x ∈ L, ∀ s, f (x,s) = a.val) ∧
  (∀ x, f (x,1) ∈ R.part Wᶜ) ∧ ∀ x ∈ E, ∀ s, f (x,s) ∈ R.part W

omit [CompactSpace P] [T2Space P] in
private theorem deform {a : A} {L E : Set P} (hw : R.stable W) (ht : R.stable Wᶜ)
    (f : C(P × I,X)) (hf : R.valid W a L E f) (im : ∀ x, f x ∈ R.part S)
    (D : X → C(I,X)) (cd : ContinuousOn D (R.part S)) (d0 : ∀ x, D x 0 = x)
    (da : ∀ x ∈ A, ∀ t, D x t = x)
    (keep : ∀ U, R.stable U → ∀ x ∈ R.part U, ∀ t, D x t ∈ R.part U) :
    ∃ g : C(P × I,X), f.HomotopicWith g (R.valid W a L E) ∧
      ∀ x, g x = D (f x) 1 := by
  have cont := cd.comp_continuous f.continuous im
  refine ⟨⟨_,cont.eval (continuous_const (y := (1 : I)))⟩,
    ⟨⟨⟨⟨fun z => D (f z.2) z.1,(cont.comp continuous_snd).eval continuous_fst⟩,
      fun x => d0 _, fun _ => rfl⟩,?_⟩⟩,fun _ => rfl⟩
  intro t
  refine ⟨fun x => ?_,fun x h s => ?_,fun x => keep _ ht _ (hf.2.2.1 x) t,
    fun x h s => keep _ hw _ (hf.2.2.2 x h s) t⟩
  · change D (f (x,0)) t = _
    rw [hf.1]; exact da _ a.property _
  · change D (f (x,s)) t = _
    rw [hf.2.1 x h]; exact da _ a.property _

/-- Shorten to height zero on the footprint of q. Before shortening, push the
entire compact trace of the moving free face out of the W cells. This order
keeps the face in T throughout and avoids any change of the target pair. -/
private theorem removeOne {a : A} {L E : Set P} (hE : IsClosed E)
    (hs : R.stable S) (hw : R.stable W) (ht : R.stable Wᶜ)
    (c : R.Label) (hc : c ∈ S \ W) (last : R.stable (S \ {c}))
    (other : ∀ b ∈ S ∩ W, R.stable (S \ {b}))
    (f : C(P × I,X)) (hf : R.valid W a L E f) (im : ∀ x, f x ∈ R.part S)
    (q : X) (p : ↥(S ∩ W) → X) (hq : q ∈ R.cell c) (hp : ∀ b, p b ∈ R.cell b.val)
    (cq : IsCompact (footprint f q)) (cp : IsCompact (⋃ b, footprint f (p b)))
    (dis : Disjoint (footprint f q) (⋃ b, footprint f (p b))) :
    ∃ g : C(P × I,X), f.HomotopicWith g (R.valid W a L E) ∧ ∀ x, g x ∈ R.part (S \ {c}) := by
  have de : Disjoint (footprint f q) E := by
    apply disjoint_left.mpr
    rintro x ⟨s,rfl⟩ he
    exact hc.2 ((StagedAttachment.partMem R hq).mp (hf.2.2.2 x he s))
  obtain ⟨u,uz,uo,ui⟩ := exists_continuous_zero_one_of_isClosed cq.isClosed
    (cp.isClosed.union hE) (disjoint_union_right.mpr ⟨dis,de⟩)
  let r : C(I × P,I) := ⟨fun z => ⟨1 - z.1.val * (1 - u z.2), by
    have h := ui z.2
    exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left (sub_nonneg.mpr h.2) z.1.property.2).trans (sub_le_self _ h.1)),
      sub_le_self _ (mul_nonneg z.1.property.1 (sub_nonneg.mpr h.2))⟩⟩,by fun_prop⟩
  have r0 (x) : r (0,x) = 1 := by apply Subtype.ext; simp [r]
  have r1 (x) : r (1,x) = ⟨u x,ui x⟩ := by apply Subtype.ext; simp [r]
  have same (x) (h : x ∈ (⋃ b, footprint f (p b)) ∪ E) (t) : r (t,x) = 1 := by
    have eq : u x = 1 := uo h
    apply Subtype.ext; simp [r,eq]
  let K := range (fun z : I × P => f (z.2,r z))
  have hk : IsCompact K := isCompact_range (f.continuous.comp (continuous_snd.prodMk r.continuous))
  have miss : ∀ b ∈ S ∩ W, ∃ y ∈ R.cell b, y ∉ K := by
    intro b hb
    let i : ↥(S ∩ W) := ⟨b,hb⟩
    refine ⟨p i,hp i,?_⟩
    rintro ⟨⟨t,x⟩,e⟩
    change f (x,r (t,x)) = p i at e
    have eq := same x (.inl (mem_iUnion.mpr ⟨i,r (t,x),e⟩)) t
    rw [eq] at e
    have h := hf.2.2.1 x
    rw [e] at h
    exact ((StagedAttachment.partMem R (hp i)).mp h) hb.2
  obtain ⟨D,cd,d0,da,keep,fixOther,done⟩ := push R hs (S ∩ W) inter_subset_left other K hk miss
  obtain ⟨g,hg,eg⟩ := deform R hw ht f hf im D cd d0 da keep
  let H : C(I × P × I,X) := ⟨fun z => g (z.2.1,r (z.1,z.2.1) * z.2.2), by fun_prop⟩
  have good (t) : R.valid W a L E (H.curry t) := by
    refine ⟨fun x => ?_,fun x h s => ?_,fun x => ?_,fun x h s => ?_⟩
    · change g (x,r (t,x) * 0) = _
      rw [mul_zero,eg,hf.1]; exact da _ a.property _
    · change g (x,r (t,x) * s) = _
      rw [eg,hf.2.1 x h]; exact da _ a.property _
    · change g (x,r (t,x) * 1) ∈ _
      rw [mul_one,eg]
      exact StagedAttachment.enlarge R (show S \ (S ∩ W) ⊆ Wᶜ from fun _ h e => h.2 ⟨h.1,e⟩)
        (done _ (im _) ⟨(t,x),rfl⟩)
    · change g (x,r (t,x) * s) ∈ _
      rw [eg]; exact keep _ hw _ (hf.2.2.2 x h _) _
  have hom : g.HomotopicWith (H.curry 1) (R.valid W a L E) := by
    refine ⟨⟨⟨H,?_,fun _ => rfl⟩,good⟩⟩
    rintro ⟨x,s⟩
    change g (x,r (0,x) * s) = _
    rw [r0,one_mul]
  have im' (x : P × I) : H.curry 1 x ∈ R.part S := by
    change g (x.1,r (1,x.1) * x.2) ∈ _
    rw [eg]; exact keep _ hs _ (im _) _
  have nq : q ∉ range (H.curry 1) := by
    rintro ⟨⟨x,s⟩,e⟩
    change g (x,r (1,x) * s) = q at e
    rw [eg] at e
    have bad : q ∉ R.part (S \ {c}) := fun h => ((StagedAttachment.partMem R hq).mp h).2 rfl
    apply bad
    rw [← e]
    apply keep _ last
    have nx : f (x,r (1,x) * s) ≠ q := by
      intro eq
      have ux : u x = 0 := uz (show x ∈ footprint f q from ⟨_,eq⟩)
      have rx : r (1,x) = 0 := (r1 x).trans (Subtype.ext ux)
      rw [rx,zero_mul,hf.1] at eq
      exact bad (.inl (eq ▸ a.property))
    -- A point away from q in the chosen cell is fixed by the W deformation.
    by_cases h : f (x,r (1,x) * s) ∈ R.cell c
    · have hW : f (x,r (1,x) * s) ∈ R.part Wᶜ := (StagedAttachment.partMem R h).mpr hc.2
      exact False.elim (nx ((fixOther Wᶜ (disjoint_left.mpr fun _ h1 h2 => h1 h2.2) _ hW 1).symm.trans e))
    rcases im (x,r (1,x) * s) with ha'|hi
    · exact .inl ha'
    obtain ⟨b,hb,hi⟩ := mem_iUnion₂.mp hi
    exact (StagedAttachment.partMem R hi).mpr ⟨hb,fun he => h ((show b = c from he) ▸ hi)⟩
  obtain ⟨D',cd',d0',da',keep',_,done'⟩ := push R hs {c} (singleton_subset_iff.mpr hc.1)
    (by rintro _ rfl; exact last) _ (isCompact_range (H.curry 1).continuous)
    (by rintro _ rfl; exact ⟨q,hq,nq⟩)
  obtain ⟨l,hl,el⟩ := deform R hw ht _ (good 1) im' D' cd' d0' da' keep'
  refine ⟨l,(hg.trans hom).trans hl,fun x => ?_⟩
  rw [el]; exact done' _ (im' x) ⟨x,rfl⟩

/-- Remove a remaining complementary cell of maximal attachment rank at each step.
The parameter space P can include a homotopy parameter with ends E. -/
private theorem compress {a : A} {L E : Set P} (hE : IsClosed E)
    {m k : ℕ} (hw : ∀ b ∈ W, ∀ x, R.chart b (boundaryInclusion _ x) ∈ A) (ht : R.stable Wᶜ)
    (mw : ∀ b ∈ W, R.dim b = m) (kt : ∀ c ∉ W, k ≤ R.dim c)
    (dim : n + 1 ≤ m + k - 2)
    (param : ∃ e : P → Fin n → ℝ, Continuous e ∧ Function.Injective e)
    (f : C(P × I,X)) (hf : R.valid W a L E f) :
    ∃ g : C(P × I,X), f.HomotopicWith g (R.valid W a L E) ∧ ∀ x, g x ∈ R.part W := by
  classical
  obtain ⟨e,he,ie⟩ := param
  obtain ⟨S,fin,hs,im⟩ := finiteDomain R f f.continuous
  induction S using WellFounded.induction (measure (fun s : Set R.Label => s.ncard)).wf
    generalizing f with
  | h S ih =>
    by_cases sub : S ⊆ W
    · exact ⟨f,.refl _ hf,fun x => StagedAttachment.enlarge R sub (im ⟨x,rfl⟩)⟩
    have ne := sdiff_nonempty.mpr sub
    have finT : (S \ W).Finite := fin.sdiff
    let : WellFounded R.before := R.wf
    obtain ⟨c,hc,mx⟩ := finT.toFinset.exists_max_image (WellFounded.rank R.before) (by simpa using ne)
    simp only [Finite.mem_toFinset] at hc mx
    obtain ⟨last,other,d⟩ := oneLayerConditions R hs hw ht mw kt hc
      (fun d hd h => (mx d hd).not_gt (WellFounded.rank_lt_of_rel h)) dim
    obtain ⟨H,q,p,ch,h0,imH,supp,hq,hp,cq,cp,dis⟩ :=
      separateCells R S fin hs c (S ∩ W) hc.1 (fun h => hc.2 h.2) inter_subset_left
        last other n d e he ie f f.continuous im
    let F : C(I × P × I,X) := ⟨H,ch⟩
    have good (t) : R.valid W a L E (F.curry t) := by
      have fixed (x) (h : f x = a.val) : F.curry t x = a.val :=
        ((support_preserves R (supp t x)).1 (h.symm ▸ a.property)).trans h
      exact ⟨fun x => fixed _ (hf.1 x),fun x h s => fixed _ (hf.2.1 x h s),
        fun x => (support_preserves R (supp t (x,1))).2 _ (hf.2.2.1 x),
        fun x h s => (support_preserves R (supp t (x,s))).2 _ (hf.2.2.2 x h s)⟩
    have hom : f.HomotopicWith (F.curry 1) (R.valid W a L E) :=
      ⟨⟨⟨F,h0,fun _ => rfl⟩,good⟩⟩
    obtain ⟨g,hg,ig⟩ := removeOne R hE hs (fun b hb x => .inl (hw b hb x)) ht c hc last other _ (good 1)
      (fun x => imH ⟨(1,x),rfl⟩) q p hq hp cq cp dis
    have less : (S \ {c}).ncard < S.ncard := ncard_lt_ncard
      ⟨sdiff_subset,fun h => (h hc.1).2 rfl⟩ fin
    obtain ⟨G⟩ := hg
    obtain ⟨l,hl,il⟩ := ih (S \ {c}) less g (by
      have eq : G.curry 1 = g := ContinuousMap.ext G.apply_one
      rw [← eq]; exact G.prop 1) fin.sdiff last (range_subset_iff.mpr ig)
    exact ⟨l,(hom.trans ⟨G⟩).trans hl,il⟩

private theorem both {x : X} (hw : x ∈ R.part W) (ht : x ∈ R.part Wᶜ) : x ∈ A := by
  rcases hw with h|h
  · exact h
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp h
  exact (((StagedAttachment.partMem R h).mp ht) hi).elim

private abbrev Src (W : Set R.Label) (a : A) (n : ℕ) :=
  relativeCube n ((Subtype.val : R.part W → X) ⁻¹' A)
    ⟨⟨a.val, Or.inl a.property⟩, a.property⟩

private def liftCube (W : Set R.Label) (a : A) (f : C(UnitCube n × I,X))
    (im : ∀ x, f x ∈ R.part W)
    (side : ∀ x ∈ J n, f x = a.val) (top : ∀ x ∈ T n, f x ∈ R.part Wᶜ) :
    R.Src W a n :=
  ⟨⟨fun x => ⟨f x,im x⟩,f.continuous.subtype_mk _⟩,
    fun x h => Subtype.ext (side x h), fun {x} h => both R (im x) (top x h)⟩

private theorem srcPath {a : A} (f g : R.Src W a n) (F : I × UnitCube n × I → X)
    (cf : Continuous F) (im : ∀ x, F x ∈ R.part W)
    (side : ∀ t x, x ∈ J n → F (t,x) = a.val)
    (top : ∀ t x, x ∈ T n → F (t,x) ∈ R.part Wᶜ)
    (start : ∀ x, F (0,x) = (f.val x).val) (finish : ∀ x, F (1,x) = (g.val x).val) :
    Quotient.mk (relativeSetoid _ _ _) f = Quotient.mk _ g := by
  let G : C(I × UnitCube n × I,R.part W) := ⟨fun x => ⟨F x,im x⟩,cf.subtype_mk _⟩
  apply Quotient.sound
  exact ⟨(⟨⟨G,fun x => Subtype.ext (start x),fun x => Subtype.ext (finish x)⟩,
    fun t => ⟨fun x h => Subtype.ext (side t x h),
      fun {x} h => both R (im (t,x)) (top t x h)⟩⟩ :
      ContinuousMap.HomotopyWith f.val g.val (admissible n _ _))⟩

omit [CompactSpace P] [T2Space P] in
private theorem endValid {a : A} {L E : Set P} {f g : C(P × I,X)}
    (H : ContinuousMap.HomotopyWith f g (R.valid W a L E)) : R.valid W a L E g := by
  have eq : H.curry 1 = g := ContinuousMap.ext H.apply_one
  rw [← eq]; exact H.prop 1

private theorem surj {m k : ℕ} (hw : ∀ b ∈ W, ∀ x, R.chart b (boundaryInclusion _ x) ∈ A) (ht : R.stable Wᶜ)
    (mw : ∀ b ∈ W, R.dim b = m) (kt : ∀ c ∉ W, k ≤ R.dim c)
    (a : A) (dim : n + 1 ≤ m + k - 2) : Function.Surjective (R.excisionMap W a n) := by
  intro y
  induction y using Quotient.inductionOn with
  | _ f =>
    have vf : R.valid W a (CubeBoundary n) ∅ f.val :=
      ⟨fun x => f.property.1 (x,0) (.inr rfl),
       fun x h s => f.property.1 (x,s) (.inl h),
       fun x => f.property.2 (show (x,(1 : I)) ∈ T n from rfl),by simp⟩
    obtain ⟨g,⟨H⟩,im⟩ := compress R isClosed_empty hw ht mw kt dim (cubeParameters n) _ vf
    have adm (l : C(UnitCube n × I,X)) (h : R.valid W a (CubeBoundary n) ∅ l) :
        admissible n (R.part Wᶜ) ⟨a.val,.inl a.property⟩ l := by
      constructor
      · rintro ⟨x,s⟩ (hx|hs)
        · exact h.2.1 x hx s
        change s = 0 at hs
        subst s; exact h.1 x
      rintro ⟨x,s⟩ hs
      change s = 1 at hs
      subst s; exact h.2.2.1 x
    have ag := adm g (endValid R H)
    let b := liftCube R W a g im ag.1 (fun _ h => ag.2 h)
    refine ⟨Quotient.mk _ b,Eq.symm (Quotient.sound ?_)⟩
    exact ⟨(⟨H.toHomotopy,fun t => adm _ (H.prop t)⟩ :
      ContinuousMap.HomotopyWith f.val g (admissible n (R.part Wᶜ) ⟨a.val,.inl a.property⟩))⟩

private theorem excisionInjective {m k : ℕ} (hw : ∀ b ∈ W, ∀ x, R.chart b (boundaryInclusion _ x) ∈ A) (ht : R.stable Wᶜ)
    (mw : ∀ b ∈ W, R.dim b = m) (kt : ∀ c ∉ W, k ≤ R.dim c)
    (a : A) (dim : n + 1 < m + k - 2) : Function.Injective (R.excisionMap W a n) := by
  intro y z
  refine Quotient.inductionOn₂ y z ?_
  intro f g eq
  let inc : C(R.part W,X) := ⟨Subtype.val,continuous_subtype_val⟩
  have rel : (inc.comp f.val).HomotopicWith (inc.comp g.val)
      (admissible n (R.part Wᶜ) ⟨a.val,.inl a.property⟩) := Quotient.exact eq
  obtain ⟨F⟩ := rel
  let L : Set (I × UnitCube n) := Prod.snd ⁻¹' CubeBoundary n
  let E : Set (I × UnitCube n) := Prod.fst ⁻¹' ({0,1} : Set I)
  have ce : IsClosed E := (isClosed_singleton.union isClosed_singleton).preimage continuous_fst
  let U : C((I × UnitCube n) × I,X) := ⟨fun p => F (p.1.1,p.1.2,p.2),by fun_prop⟩
  have vu : R.valid W a L E U := by
    refine ⟨fun x => (F.prop x.1).1 (x.2,0) (.inr rfl),
      fun x h s => (F.prop x.1).1 (x.2,s) (.inl h),
      fun x => (F.prop x.1).2 (show (x.2,(1 : I)) ∈ T n from rfl),?_⟩
    rintro ⟨t,x⟩ ht' s
    change F (t,x,s) ∈ R.part W
    change t = 0 ∨ t = 1 at ht'
    rcases ht' with rfl|rfl
    · rw [F.apply_zero]; exact (f.val (x,s)).property
    rw [F.apply_one]; exact (g.val (x,s)).property
  obtain ⟨G,⟨H⟩,im⟩ := compress R ce hw ht mw kt (n := n+1) (by omega)
    (cylinderParameters n) U vu
  have side (l) (h : R.valid W a L E l) (t : I) (x : UnitCube n × I) (hx : x ∈ J n) :
      l ((t,x.1),x.2) = a.val := by
    rcases hx with hx|hx
    · exact h.2.1 (t,x.1) hx _
    rw [show x.2 = 0 from hx]; exact h.1 _
  have top (l) (h : R.valid W a L E l) (t : I) (x : UnitCube n × I) (hx : x ∈ T n) :
      l ((t,x.1),x.2) ∈ R.part Wᶜ := by
    rw [show x.2 = 1 from hx]; exact h.2.2.1 _
  have vg := endValid R H
  let b (t : I) := liftCube R W a (n := n)
    ⟨fun x => G ((t,x.1),x.2),by fun_prop⟩ (fun x => im _) (side G vg t) (top G vg t)
  have ends (t : I) (ht' : t ∈ ({0,1} : Set I)) (l : R.Src W a n)
      (hl : ∀ x, F (t,x) = (l.val x).val) :
      Quotient.mk (relativeSetoid _ _ _) l = Quotient.mk _ (b t) := by
    refine srcPath R l (b t) (fun p => H (p.1,(t,p.2.1),p.2.2)) (by fun_prop)
      (fun p => (H.prop p.1).2.2.2 (t,p.2.1) ht' p.2.2)
      (fun u => side _ (H.prop u) t) (fun u => top _ (H.prop u) t) ?_ ?_
    · intro x; exact (H.apply_zero _).trans (hl x)
    intro x; exact H.apply_one _
  have mid := srcPath R (b 0) (b 1) (fun p => G ((p.1,p.2.1),p.2.2)) (by fun_prop)
    (fun _ => im _) (side G vg) (top G vg) (fun _ => rfl) (fun _ => rfl)
  exact (ends 0 (by simp) f F.apply_zero).trans
    (mid.trans (ends 1 (by simp) g F.apply_one).symm)

theorem cellularExcision : cellularExcisionSpec.{u} := by
  intro X _ A R W a m k _ _ hw ht mw kt n
  exact ⟨surj R hw ht mw kt a,excisionInjective R hw ht mw kt a⟩

end JointTopology.StagedAttachment

namespace JointTopology.RelativeCWAttachment
open private stagedForSeparation from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSeparate
open private lower old from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelCompact

/-- Recover the dimension-filtered interface. Stability and equal dimensions
force every W boundary into the base. -/
theorem cellularExcision : cellularExcisionSpec.{u} := by
  intro X _ A R W a m k hm hk hw ht mw kt n
  have base : ∀ b ∈ W, ∀ x, R.chart b (boundaryInclusion _ x) ∈ A := by
    intro b hb x
    rcases hw b hb x with h|h
    · exact h
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp h
    have lt := lower R hx (old R b x)
    rw [mw i hi,mw b hb] at lt
    exact (lt_irrefl _ lt).elim
  exact StagedAttachment.cellularExcision (stagedForSeparation R) W a m k hm hk base ht mw kt n

end JointTopology.RelativeCWAttachment
