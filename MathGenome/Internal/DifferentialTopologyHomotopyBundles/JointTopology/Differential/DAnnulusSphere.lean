import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAnnulusSphere
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DAnnulusCylinder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMovePoints
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DAnnulusDiskMove

noncomputable section
namespace JointTopology.AnnulusSphere
open Cap Cap.Polar HandleData GlueData SmoothManifolds ModelData Set Filter Topology DGlue
open AnnulusCylinder
open scoped ContDiff
open private small from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMovePoints
open private recoverPlot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
universe u v
variable {C : Input.{u} 1}

private abbrev Times (C : Input.{u} 1) := Ioo (-C.L.width) C.R.width

private theorem sliceMap {K : Set ℝ} (sub : K ⊆ Times C)
    {h : ℝ ≃ₜ ℝ} (fix : ∀ t ∉ K, h t = t) :
    MapsTo h (Times C) (Times C) := by
  intro t ht
  by_contra bad
  exact bad ((h.injective (fix (h t) (fun k => bad (sub k)))).symm ▸ ht)

private def shiftTime (h : ℝ ≃ₜ ℝ) (ht : MapsTo h (Times C) (Times C))
    (z : Strip C) : Strip C :=
  (z.1,⟨h z.2.val,ht z.2.property⟩)

private theorem changeTime [Nonempty (Strip C)] (P : Joined C) (h : ℝ ≃ₜ ℝ)
    (ht : MapsTo h (Times C) (Times C))
    (sm : ContDiff ℝ ∞ h) {K : Set ℝ} (ck : IsCompact K) (sub : K ⊆ Times C)
    (fix : ∀ t ∉ K, h t = t) :
    ∃ F : P.space.Y → P.space.Y, Continuous F ∧
      (∀ z, F (P.space.seam z) = P.space.seam (shiftTime h ht z)) ∧
      (∀ x ∉ range P.space.seam, F x = x) ∧
      (∀ (d : ℕ) (s : Set (ModelData.Euclidean d)) (f : s → P.space.Y) (x : s),
        charts P.smooth s f x → charts P.smooth s (F ∘ f) x) := by
  classical
  let := P.space.hausdorff
  let := C.A.closed.1
  let b := (P.space.patch.toOpenPartialHomeomorph P.space.seam).symm
  let T := shiftTime h ht
  let F := fun y => if y ∈ range P.space.seam then P.space.seam (T (b y)) else y
  have onS (z) : F (P.space.seam z) = P.space.seam (T z) := by
    simp only [F,ite_eq_left (mem_range_self z)]
    rw [show b (P.space.seam z) = z from P.space.patch.toOpenPartialHomeomorph_left_inv _]
  have offS (x) (hx : x ∉ range P.space.seam) : F x = x := ite_eq_right hx
  have near (x) (hx : x ∉ range P.space.seam) : F =ᶠ[𝓝 x] id := by
    have c : IsCompact (Subtype.val ⁻¹' K : Set (Times C)) := by
      rw [Subtype.isCompact_iff,image_preimage_eq_of_subset]
      · exact ck
      · rwa [Subtype.range_val]
    have closed := ((isCompact_univ.prod c).image P.space.patch.continuous).isClosed
    filter_upwards [closed.isOpen_compl.eventually_mem
      (show x ∉ P.space.seam '' (univ ×ˢ (Subtype.val ⁻¹' K : Set (Times C))) from
        fun ⟨z,_,e⟩ => hx ⟨z,e⟩)] with y hy
    by_cases m : y ∈ range P.space.seam
    · obtain ⟨z,rfl⟩ := m
      have nz : z.2.val ∉ K := fun hz => hy ⟨z,⟨trivial,hz⟩,rfl⟩
      exact (onS z).trans (congrArg P.space.seam (Prod.ext rfl (Subtype.ext (fix _ nz))))
    exact offS y m
  have eq : F ∘ P.space.seam = P.space.seam ∘ T := funext onS
  refine ⟨F,continuous_iff_continuousAt.mpr ?_,onS,offS,?_⟩
  · intro y
    by_cases m : y ∈ range P.space.seam
    · have cb : ContinuousAt b y := b.continuousAt (by simpa [b] using m)
      have ct : Continuous T := continuous_fst.prodMk
        ((h.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
      have a : (P.space.seam ∘ T) ∘ b =ᶠ[𝓝 y] F := by
        rw [← eq]
        filter_upwards [P.space.patch.isOpen_range.eventually_mem m] with w hw
        exact congrArg F (P.space.patch.toOpenPartialHomeomorph_right_inv _ hw)
      exact ((P.space.patch.continuous.comp ct).continuousAt.comp cb).congr a
    exact continuousAt_id.congr (near y m).symm
  · intro d s f x hf
    by_cases m : f x ∈ range P.space.seam
    · have e : P.space.seam ∘ b ∘ f =ᶠ[𝓝 x] f := by
        filter_upwards [hf.1.eventually (P.space.patch.isOpen_range.eventually_mem m)] with w hw
        exact P.space.patch.toOpenPartialHomeomorph_right_inv _ hw
      have l := (P.seam.2 _ d s (b ∘ f) x rfl).mpr
        ((DGlue.chartsCongr P.smooth e).mpr hf)
      have a := e.fun_comp F
      rw [← Function.comp_assoc,eq] at a
      apply (DGlue.chartsCongr P.smooth a).mp
      apply (P.seam.2 _ d s (T ∘ b ∘ f) x rfl).mp
      refine ⟨l.1,?_⟩
      obtain ⟨V,o,v,G,dg,eg⟩ := l.2
      exact ⟨V,o,v,h ∘ G,sm.comp_contDiffOn dg,eg.fun_comp h⟩
    exact (DGlue.chartsCongr P.smooth ((near _ m).comp_tendsto hf.1)).mpr hf

/-- Positive collar times are in the cap interior, and negative times
miss the closed caps. -/
private theorem seamSides (P : Joined C) (z : Strip C) :
    (P.space.seam z ∈ range P.space.j → 0 ≤ z.2.val) ∧
    (0 < z.2.val → P.space.seam z ∉ range P.space.i) := by
  constructor
  · rintro ⟨y,e⟩
    by_contra! neg
    obtain ⟨a,ax,_⟩ := (P.space.meet _ y).mp ((P.space.minus z neg.le).symm.trans e.symm)
    have b := (C.L.inward _).mp (ax ▸ (show C.F.map a ∈ boundary C.M.smooth from
      (C.F.incl a).property))
    exact (neg_pos.mpr neg).ne' b
  · rintro pos ⟨x,e⟩
    obtain ⟨a,_,ay⟩ := (P.space.meet x _).mp (e.trans (P.space.plus z pos.le))
    have b := (C.R.inward _).mp (ay ▸ (show C.G.map (C.h a) ∈ boundary C.N.smooth from
      (C.G.incl _).property))
    exact pos.ne' b

private theorem betweenSides (P : Joined C) {y : P.space.Y}
    (l : y ∈ range P.space.i) (r : y ∈ range P.space.j) :
    y ∈ range P.space.seam := by
  obtain ⟨x,rfl⟩ := l
  obtain ⟨w,e⟩ := r
  obtain ⟨a,ax,_⟩ := (P.space.meet x w).mp e.symm
  let z : Strip C := (a,⟨0,neg_lt_zero.mpr C.L.pos,C.R.pos⟩)
  refine ⟨z,?_⟩
  rw [P.space.minus z (show (0:ℝ) ≤ 0 from le_rfl)]
  simp [z,C.L.base,ax]

private theorem shift [Nonempty (Strip C)] (P : Joined C) :
    ∃ (F : P.space.Y → P.space.Y) (r : ℝ), IsDiffeomorphism P.smooth P.smooth F ∧
      0 < r ∧ r < C.R.width ∧
      (∀ z, P.space.seam z ∈ F '' range P.space.j ↔ r ≤ z.2.val) ∧
      (∀ y ∉ range P.space.seam, F y = y) := by
  have nh : Times C ∈ 𝓝 (0:ℝ) :=
    isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr C.L.pos,C.R.pos⟩
  obtain ⟨r,hr,h,dh,di,eq,K,ck,sub,fix⟩ :=
    Filter.nonempty_of_mem (inter_mem (self_mem_nhdsWithin (s := Ioi (0:ℝ)))
      (mem_nhdsWithin_of_mem_nhds (small nh)))
  have pos : 0 < h 0 := eq.symm ▸ (show 0 < r from hr)
  have fi (t) (ht : t ∉ K) : h.symm t = t := h.symm_apply_eq.mpr (fix t ht).symm
  have ht := sliceMap sub fix
  have it := sliceMap sub fi
  obtain ⟨F,cf,fs,fo,fp⟩ := changeTime P h ht dh ck sub fix
  obtain ⟨G,cg,gs,go,gp⟩ := changeTime P h.symm it di ck sub fi
  have left : Function.LeftInverse G F := by
    intro y
    by_cases m : y ∈ range P.space.seam
    · obtain ⟨a,rfl⟩ := m
      rw [fs,gs]
      exact congrArg P.space.seam (Prod.ext rfl (Subtype.ext (h.symm_apply_apply _)))
    rw [fo y m,go y m]
  have right : Function.LeftInverse F G := by
    intro y
    by_cases m : y ∈ range P.space.seam
    · obtain ⟨a,rfl⟩ := m
      rw [gs,fs]
      exact congrArg P.space.seam (Prod.ext rfl (Subtype.ext (h.apply_symm_apply _)))
    rw [go y m,fo y m]
  have top := fix C.R.width (fun k => (sub k).2.false)
  have bound : h 0 < C.R.width := (ht ⟨neg_lt_zero.mpr C.L.pos,C.R.pos⟩).2
  have mono := (h.continuous.strictMono_of_inj h.injective).resolve_right
    (fun a => bound.not_ge (top ▸ a C.R.pos).le)
  refine ⟨F,h 0,⟨smoothOfMatches cf ?_,G,smoothOfMatches cg ?_,left,right⟩,pos,bound,?_,fo⟩
  · intro _ d s p x _
    refine ⟨fp d s p x,fun a => ?_⟩
    simpa only [Function.comp_def,left _] using gp d s (F ∘ p) x a
  · intro _ d s p x _
    refine ⟨gp d s p x,fun a => ?_⟩
    simpa only [Function.comp_def,right _] using fp d s (G ∘ p) x a
  · intro z
    have e : P.space.seam z ∈ F '' range P.space.j ↔ G (P.space.seam z) ∈ range P.space.j := by
      constructor
      · rintro ⟨y,hy,ey⟩
        rwa [← ey,left y]
      · exact fun m => ⟨_,m,right _⟩
    rw [e,gs,← h.apply_symm_apply z.2.val,mono.le_iff_le]
    exact ⟨(seamSides P _).1,fun m => ⟨_,(P.space.plus _ m).symm⟩⟩

private lemma coverSides (P : Joined C) (y : P.space.Y) :
    y ∈ range P.space.i ∨ y ∈ range P.space.j := by
  obtain ⟨x|x,rfl⟩ := P.space.quotient.surjective y
  · exact .inl ⟨x,rfl⟩
  · exact .inr ⟨x,rfl⟩

private lemma limitStrip (P : Joined C) {B : Set P.space.Y} (z : Strip C)
    {s : Set ℝ} (hz : z.2.val ∈ closure s)
    (h : ∀ w : Strip C, w.2.val ∈ s → P.space.seam w ∈ B) :
    P.space.seam z ∈ closure B := by
  let f : Times C → P.space.Y := fun t => P.space.seam (z.1,t)
  have cf : Continuous f := P.space.patch.continuous.comp (continuous_const.prodMk continuous_id)
  have m : z.2 ∈ closure (Subtype.val ⁻¹' s : Set (Times C)) := by
    rw [← isOpen_Ioo.isOpenMap_subtype_val.preimage_closure_eq_closure_preimage continuous_subtype_val]
    exact hz
  exact (show MapsTo f (Subtype.val ⁻¹' s) B from fun t ht => h (z.1,t) ht).closure cf m

private lemma leftClosure (P : Joined C) :
    range P.space.i = closure (range P.space.j)ᶜ := by
  apply Subset.antisymm
  · intro y hy
    by_cases m : y ∈ range P.space.j
    · obtain ⟨z,rfl⟩ := betweenSides P hy m
      apply limitStrip P z (s := Iio 0)
      · rw [closure_Iio]
        exact le_of_not_gt fun a => (seamSides P z).2 a hy
      exact fun w hw k => (not_le.mpr hw) ((seamSides P w).1 k)
    exact subset_closure m
  exact closure_minimal (fun y hy => (coverSides P y).resolve_right hy)
    (isOpen_compl_iff.mp (openRight P.space))

private lemma oneDisk {N : Body.{u} 2} (M : Family N 1) :
    ∃ a : Disk 2 ≃ₜ N.X, ∀ p, matchesAt (ambient Subtype.val) (charts N.smooth) a p := by
  let e : Disk 2 ≃ₜ (Fin 1 × Disk 2) :=
    ⟨⟨Prod.mk 0,Prod.snd,fun _ => rfl,fun x => Prod.ext (Subsingleton.elim _ _) rfl⟩,
      continuous_const.prodMk continuous_id,continuous_snd⟩
  exact ⟨e.trans M.d,M.plots 0⟩

private lemma connectedDouble (P : Joined C) (a : Family C.M 1) (b : Family C.N 1)
    (x : C.A.X) : ConnectedSpace P.space.Y := by
  have : ConnectedSpace (Disk 2) := by
    apply (isConnected_iff_connectedSpace (s := {v : V 2 | ‖v‖ ≤ 1})).mp
    have e : {v : V 2 | ‖v‖ ≤ 1} = Metric.closedBall 0 1 := by ext; simp
    rw [e]
    exact (convex_closedBall _ _).isConnected ⟨0,by simp⟩
  obtain ⟨l,_⟩ := oneDisk a
  obtain ⟨r,_⟩ := oneDisk b
  have := l.surjective.connectedSpace l.continuous
  have := r.surjective.connectedSpace r.continuous
  rw [connectedSpace_iff_univ,show (univ : Set P.space.Y) = range P.space.i ∪ range P.space.j
    from Set.ext fun y => iff_of_true trivial (coverSides P y)]
  exact (isConnected_range P.space.left.continuous).union
    ⟨_,mem_range_self (C.F.map x),_,((P.space.meet _ _).mpr ⟨x,rfl,rfl⟩).symm⟩
    (isConnected_range P.space.right.continuous)


section Maps
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {a b : ModelKind} {S : Manifold 2 a X} {T : Manifold 2 b Y}

private lemma transport {f : X → Y} (h : IsDiffeomorphism S T f) :
    ∃ e : X ≃ₜ Y, (⇑e = f) ∧ ∀ z, matchesAt (charts S) (charts T) e z := by
  obtain ⟨hf,g,hg,l,r⟩ := h
  refine ⟨⟨⟨f,g,l,r⟩,continuous_iff_continuousAt.mpr fun x => (hf x).1,
    continuous_iff_continuousAt.mpr fun x => (hg x).1⟩,rfl,?_⟩
  intro _ d s p x _
  refine ⟨smoothPlots hf,fun m => ?_⟩
  exact (chartsCongr S (Eventually.of_forall fun y => l (p y))).mp
    (smoothPlots (g := f ∘ p) hg m)

private lemma combine [T2Space Y] {N : Body.{u} 2} [CompactSpace N.X]
    (M : Family N 2) (l r : Disk 2 → Y) (il : IsEmbedding l) (ir : IsEmbedding r)
    (pl : ∀ p, matchesAt (ambient Subtype.val) (charts T) l p)
    (pr : ∀ p, matchesAt (ambient Subtype.val) (charts T) r p)
    (dis : ∀ x y, l x ≠ r y) :
    ∃ j : N.X → Y, IsSmoothEmbedding N.smooth T j ∧ range j = range l ∪ range r := by
  let k (i : Fin 2) := if i = 0 then l else r
  let j (y : N.X) := k (M.d.symm y).1 (M.d.symm y).2
  have eq (i p) : j (M.d (i,p)) = k i p := by simp [j]
  have inj : Function.Injective j := by
    intro x y
    obtain ⟨⟨i,p⟩,rfl⟩ := M.d.surjective x
    obtain ⟨⟨t,q⟩,rfl⟩ := M.d.surjective y
    rw [eq,eq]
    fin_cases i <;> fin_cases t
    · exact fun h => congrArg (fun z => M.d (0,z)) (il.injective h)
    · exact fun h => (dis p q h).elim
    · exact fun h => (dis q p h.symm).elim
    · exact fun h => congrArg (fun z => M.d (1,z)) (ir.injective h)
  have ck (i) : Continuous (k i) := by fin_cases i; exact il.continuous; exact ir.continuous
  have cj : Continuous j := by
    have c : Continuous (fun z : Fin 2 × Disk 2 => k z.1 z.2) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      apply ((ck z.1).comp continuous_snd).continuousAt.congr
      filter_upwards [continuous_fst.continuousAt.eventually
        ((isOpen_discrete {z.1}).eventually_mem (show z.1 ∈ {z.1} from rfl))] with w hw
      exact congrArg (fun i => k i w.2) (show w.1 = z.1 from hw).symm
    exact c.comp M.d.symm.continuous
  have emb := (cj.isClosedEmbedding inj).toIsEmbedding
  have p : ∀ z, matchesAt (charts N.smooth) (charts T) j z := by
    intro _ d s f x _
    suffices ContinuousAt f x → (charts N.smooth s f x ↔ charts T s (j ∘ f) x) from
      ⟨fun h => (this h.1).mp h,fun h => (this (emb.isInducing.continuousAt_iff.mpr h.1)).mpr h⟩
    intro hf
    let q := M.d.symm ∘ f
    have cq : ContinuousAt q x := M.d.symm.continuous.continuousAt.comp hf
    let i := (q x).1
    have ev : (fun y => M.d (i,(q y).2)) =ᶠ[𝓝 x] f := by
      filter_upwards [cq.fst.eventually ((isOpen_discrete {i}).eventually_mem
        (show (q x).1 ∈ {i} from rfl))] with y hy
      rw [← show (q y).1 = i from hy,Prod.mk.eta]
      exact M.d.apply_symm_apply _
    have pk : ∀ t p, matchesAt (ambient Subtype.val) (charts T) (k t) p := by
      intro t; fin_cases t; exact pl; exact pr
    have e : k i ∘ Prod.snd ∘ q =ᶠ[𝓝 x] j ∘ f :=
      EventuallyEq.trans (Eventually.of_forall fun y => (eq i (q y).2).symm) (ev.fun_comp j)
    exact (chartsCongr N.smooth ev).symm.trans
      ((M.plots i _ d s (Prod.snd ∘ q) x rfl).symm.trans
        ((pk i _ d s (Prod.snd ∘ q) x rfl).trans (chartsCongr T e)))
  refine ⟨j,embeddingOfMatches emb (smoothOfMatches cj p) p,?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨⟨i,z⟩,rfl⟩ := M.d.surjective x
    rw [eq]
    fin_cases i
    · exact .inl ⟨z,rfl⟩
    · exact .inr ⟨z,rfl⟩
  · rintro (⟨z,rfl⟩|⟨z,rfl⟩)
    · exact ⟨_,eq 0 z⟩
    · exact ⟨_,eq 1 z⟩
end Maps


private lemma rim (full : Full C) (M : Family C.M 1) :
    ∃ w : HandleData.Sphere 2 ≃ₜ C.A.X, ∀ z, matchesAt (ambient Subtype.val) (charts C.A.smooth) w z := by
  obtain ⟨a,ha⟩ := rimEquiv C.F full.1 M
  let e : U ≃ₜ (Fin 1 × U) :=
    ⟨⟨Prod.mk 0,Prod.snd,fun _ => rfl,fun x => Prod.ext (Subsingleton.elim _ _) rfl⟩,
      continuous_const.prodMk continuous_id,continuous_snd⟩
  refine ⟨sphere.symm.trans (e.trans a),?_⟩
  intro _ d s f x _
  have eq : (fun z : U => plane z) ∘ sphere.symm = (Subtype.val : HandleData.Sphere 2 → V 2) :=
    funext fun z => plane.apply_symm_apply _
  have p := rimPlots C.F M a ha 0 _ d s (sphere.symm ∘ f) x rfl
  unfold ambient at *
  simp only [← Function.comp_assoc,eq] at p
  exact p

abbrev Tube := HandleData.Sphere 2 × unitInterval
abbrev tubePlots : Plots Tube := pair (ambient Subtype.val) (ambient Subtype.val)

private def coords (w : HandleData.Sphere 2 ≃ₜ C.A.X) {r : ℝ} (pos : 0 < r) (hr : r < C.R.width)
    (p : Tube) : Strip C :=
  (w p.1,⟨r*p.2.val,lt_of_lt_of_le (neg_lt_zero.mpr C.L.pos) (mul_nonneg pos.le p.2.property.1),
    lt_of_le_of_lt (mul_le_of_le_one_right pos.le p.2.property.2) hr⟩)

private lemma stripModel (P : Joined C) (w : HandleData.Sphere 2 ≃ₜ C.A.X)
    (hw : ∀ z, matchesAt (ambient Subtype.val) (charts C.A.smooth) w z)
    {r : ℝ} (pos : 0 < r) (hr : r < C.R.width)
    (B : Set P.space.Y) (side : ∀ z, P.space.seam z ∈ B ↔ z.2.val ≤ 0 ∨ r ≤ z.2.val)
    (off : ∀ y ∉ range P.space.seam, y ∈ B) :
    ∃ j : Tube → P.space.Y, IsEmbedding j ∧ (∀ p, matchesAt tubePlots (charts P.smooth) j p) ∧
      range j = closure Bᶜ ∧ ∀ p, j p ∈ B ↔ p.2 = 0 ∨ p.2 = 1 := by
  let c := coords (C := C) w pos hr
  let j := P.space.seam ∘ c
  have cj : Continuous j := P.space.patch.continuous.comp
    ((w.continuous.comp continuous_fst).prodMk
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _))
  have inj : Function.Injective j := by
    intro x y h
    have e : c x = c y := P.space.patch.injective h
    exact Prod.ext (w.injective (congrArg Prod.fst e))
      (Subtype.ext (mul_left_cancel₀ pos.ne' (congrArg (fun z : Strip C => z.2.val) e)))
  have := P.space.hausdorff
  have : CompactSpace (HandleData.Sphere 2) := by
    apply (isCompact_iff_compactSpace (s := {v : V 2 | ‖v‖ = 1})).mp
    have e : {v : V 2 | ‖v‖ = 1} = Metric.sphere 0 1 := by ext; simp
    rw [e]
    exact isCompact_sphere _ _
  have closed := cj.isClosedEmbedding inj
  refine ⟨j,closed.toIsEmbedding,?_,?_,?_⟩
  · intro _ d s f x _
    apply Iff.trans _ (P.seam.2 _ d s (c ∘ f) x rfl)
    apply and_congr (hw _ d s (Prod.fst ∘ f) x rfl)
    constructor
    · rintro ⟨V,o,m,g,dg,eg⟩
      exact ⟨V,o,m,fun y => r * g y,contDiffOn_const.mul dg,eg.fun_comp (r * ·)⟩
    · rintro ⟨V,o,m,g,dg,eg⟩
      refine ⟨V,o,m,fun y => g y / r,dg.div_const _,?_⟩
      filter_upwards [eg] with y hy
      exact (congrArg (· / r) hy).trans (mul_div_cancel_left₀ _ pos.ne')
  · apply Subset.antisymm
    · rintro _ ⟨p,rfl⟩
      apply limitStrip P (c p) (s := Ioo 0 r)
      · rw [closure_Ioo pos.ne]
        exact ⟨mul_nonneg pos.le p.2.property.1,mul_le_of_le_one_right pos.le p.2.property.2⟩
      exact fun z hz h => ((side z).mp h).elim (not_le.mpr hz.1) (not_le.mpr hz.2)
    apply closure_minimal _ closed.isClosed_range
    intro y hy
    obtain ⟨z,rfl⟩ := show y ∈ range P.space.seam from Classical.byContradiction fun n => hy (off y n)
    have hz := mt (side z).mpr hy
    push Not at hz
    let t : unitInterval := ⟨z.2.val/r,div_nonneg hz.1.le pos.le,(div_le_one pos).mpr hz.2.le⟩
    exact ⟨(w.symm z.1,t),congrArg P.space.seam (Prod.ext (w.apply_symm_apply _)
      (Subtype.ext (mul_div_cancel₀ _ pos.ne')))⟩
  · intro p
    apply (side (c p)).trans
    change r * p.2.val ≤ 0 ∨ r ≤ r * p.2.val ↔ _
    have lo : r * p.2.val ≤ 0 ↔ p.2.val ≤ 0 := by
      simpa using (mul_le_mul_iff_right₀ pos (b := p.2.val) (c := 0))
    have hi : r ≤ r * p.2.val ↔ 1 ≤ p.2.val := by
      simpa using (mul_le_mul_iff_right₀ pos (b := 1) (c := p.2.val))
    rw [lo,hi]
    exact or_congr ⟨fun h => Subtype.ext (le_antisymm h p.2.property.1),fun h => h ▸ le_rfl⟩
      ⟨fun h => Subtype.ext (le_antisymm p.2.property.2 h),fun h => h ▸ le_rfl⟩

/- The left disk stays fixed. Moving the right half by a global change of seam time
leaves a closed product strip, including the original seam as its left end. -/
private lemma standardPair (P : Joined C) (a : Family C.M 1) (b : Family C.N 1)
    (w : HandleData.Sphere 2 ≃ₜ C.A.X)
    (hw : ∀ z, matchesAt (ambient Subtype.val) (charts C.A.smooth) w z)
    {N : Body.{u} 2} [CompactSpace N.X] (M : Family N 2) :
    ∃ (k : N.X → P.space.Y) (j : Tube → P.space.Y),
      IsSmoothEmbedding N.smooth P.smooth k ∧ IsEmbedding j ∧
      (∀ p, matchesAt tubePlots (charts P.smooth) j p) ∧
      range j = closure (range k)ᶜ ∧ ∀ p, j p ∈ range k ↔ p.2 = 0 ∨ p.2 = 1 := by
  have := P.space.hausdorff
  have : Nonempty (Strip C) := ⟨w (sphere 1),⟨0,neg_lt_zero.mpr C.L.pos,C.R.pos⟩⟩
  obtain ⟨F,r,dF,pos,hr,shifted,off⟩ := shift P
  obtain ⟨e,rfl,pe⟩ := transport dF
  let B := range P.space.i ∪ e '' range P.space.j
  have side (z : Strip C) : P.space.seam z ∈ B ↔ z.2.val ≤ 0 ∨ r ≤ z.2.val :=
    or_congr ⟨fun h => le_of_not_gt fun m => (seamSides P z).2 m h,
      fun h => ⟨_,(P.space.minus z h).symm⟩⟩ (shifted z)
  have outside (y) (m : y ∉ range P.space.seam) : y ∈ B :=
    (coverSides P y).imp_right fun h => ⟨y,h,off y m⟩
  obtain ⟨j,ij,pj,rj,bj⟩ := stripModel P w hw pos hr B side outside
  obtain ⟨l,pl⟩ := oneDisk a
  obtain ⟨t,pt⟩ := oneDisk b
  have sep (x y) : P.space.i (l x) ≠ e (P.space.j (t y)) := by
    intro h
    by_cases m : P.space.j (t y) ∈ range P.space.seam
    · have n : e (P.space.j (t y)) ∈ range P.space.seam := by
        by_contra bad
        exact bad ((e.injective (off _ bad)).symm ▸ m)
      obtain ⟨z,hz⟩ := n
      have big := (shifted z).mp ⟨_,mem_range_self (t y),hz.symm⟩
      exact (seamSides P z).2 (pos.trans_le big) ⟨_,h.trans hz.symm⟩
    rw [off _ m] at h
    exact m (betweenSides P ⟨_,h⟩ (mem_range_self _))
  obtain ⟨k,dk,rk⟩ := combine (T := P.smooth) M (P.space.i ∘ l) (e ∘ P.space.j ∘ t)
    (P.space.left.comp l.isEmbedding) (e.isEmbedding.comp (P.space.right.comp t.isEmbedding))
    (fun _ d s f x _ => (pl _ d s f x rfl).trans
      ⟨smoothPlots P.left.1,recoverPlot P.space.left P.left⟩)
    (fun _ d s f x _ => (pt _ d s f x rfl).trans
      (Iff.trans ⟨smoothPlots P.right.1,recoverPlot P.space.right P.right⟩
        (pe _ d s (P.space.j ∘ t ∘ f) x rfl))) sep
  have eq : range k = B := by
    rw [rk,range_comp,range_comp,range_comp,l.surjective.range_eq,t.surjective.range_eq,
      image_univ,image_univ]
  exact ⟨k,j,dk,ij,pj,by rw [eq]; exact rj,by rw [eq]; exact bj⟩


private lemma sameRange {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {j : X → Z} {i : Y → Z} (hj : IsEmbedding j) (hi : IsEmbedding i)
    (eq : range j = range i) : ∃ e : X ≃ₜ Y, i ∘ e = j := by
  let g := (hj.toHomeomorph.trans (Homeomorph.setCongr eq))
  refine ⟨g.trans hi.toHomeomorph.symm,funext fun x => ?_⟩
  exact congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply (g x))

private lemma pullStrip {K S : Input.{u} 1} (P : Joined K) (Z : Joined S)
    (full : Full K) (e : P.space.Y ≃ₜ Z.space.Y)
    (pe : ∀ z, matchesAt (charts P.smooth) (charts Z.smooth) e z)
    (j : Tube → Z.space.Y) (ij : IsEmbedding j)
    (pj : ∀ p, matchesAt tubePlots (charts Z.smooth) j p)
    (rj : range j = closure (e '' range P.space.j)ᶜ)
    (bj : ∀ p, j p ∈ e '' range P.space.j ↔ p.2 = 0 ∨ p.2 = 1) : Annular K.M := by
  have eq : range j = range (e ∘ P.space.i) := by
    rw [range_comp,leftClosure P,e.image_closure,e.image_compl,rj]
  obtain ⟨a,ha⟩ := sameRange ij (e.isEmbedding.comp P.space.left) eq
  refine ⟨a,?_,?_⟩
  · intro _ d s f x _
    have h : charts K.M.smooth s (a ∘ f) x ↔ charts P.smooth s (P.space.i ∘ a ∘ f) x :=
      ⟨smoothPlots P.left.1,recoverPlot P.space.left P.left⟩
    have t := pj _ d s f x rfl
    rw [← ha] at t
    exact t.trans (h.trans (pe _ d s (P.space.i ∘ a ∘ f) x rfl)).symm
  · intro p
    have h := bj p
    rw [← ha,Function.comp_apply,Function.comp_apply,e.injective.mem_set_image] at h
    rw [← full.1,← h]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨_,((P.space.meet _ _).mpr ⟨x,hx,rfl⟩).symm⟩
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx,_⟩ := (P.space.meet _ _).mp hy.symm
      exact ⟨x,hx⟩

theorem complement : complementType.{u} := by
  intro K S P Z full caps fs dm dn f df
  obtain ⟨a,pa,ba⟩ := dm
  obtain ⟨b,pb,bb⟩ := dn
  let A : Family S.M 1 := ⟨a,pa,ba⟩
  let B : Family S.N 1 := ⟨b,pb,bb⟩
  obtain ⟨w,hw⟩ := rim fs A
  have := connectedDouble Z A B (w (sphere 1))
  have := K.cn
  obtain ⟨d,pd,bd⟩ := caps
  let M : Family K.N 2 := ⟨d,pd,bd⟩
  obtain ⟨k,j,dk,ij,pj,rj,bj⟩ := standardPair Z A B w hw M
  obtain ⟨E,rfl,pE⟩ := transport df
  have emb := E.isEmbedding.comp P.space.right
  have pl : ∀ z, matchesAt (charts K.N.smooth) (charts Z.smooth) (E ∘ P.space.j) z := by
    intro _ m s g x _
    exact Iff.trans ⟨smoothPlots P.right.1,recoverPlot P.space.right P.right⟩
      (pE _ m s (P.space.j ∘ g) x rfl)
  have dl := embeddingOfMatches emb (smoothOfMatches emb.continuous pl) pl
  have disks : Disks K.N 2 := ⟨d,pd,bd⟩
  obtain ⟨F,dF,map⟩ := AnnulusDiskMove.movePair Z.smooth Z.closed K.N K.N disks disks _ k dl dk
  obtain ⟨H,rfl,pH⟩ := transport dF
  have eq : E.trans H '' range P.space.j = range k := by
    rw [range_comp] at map
    exact (image_image H E (range P.space.j)).symm.trans map
  apply pullStrip P Z full (E.trans H) _ j ij pj
  · rw [eq]; exact rj
  · rw [eq]; exact bj
  · intro _ m s g x _
    exact (pE _ m s g x rfl).trans (pH _ m s (E ∘ g) x rfl)

theorem replacementPresentation : replacementPresentationType.{u,v} := by
  intro K L S P V Z rep fs dm dn f df X inst k T g dg
  obtain ⟨fk,dk,eq,fl,an⟩ := rep
  have ak := complement K S P Z fk dk fs dm dn f df
  exact present L V fl (eq.symm ▸ ak) an T g dg

end JointTopology.AnnulusSphere
