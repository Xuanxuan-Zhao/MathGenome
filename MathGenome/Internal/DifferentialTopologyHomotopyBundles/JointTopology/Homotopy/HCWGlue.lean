import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCWGlue
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.PlusCellModel
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopyExtension

noncomputable section
open P202.Cellular P202.Topology Set Topology
open JointTopology.HCWGlueSpec
universe u
namespace JointTopology.HCWGlue

theorem attach : HCWGlueSpec.attach.{u} := by
  intro X _ J r a ha
  let W := KTheoryFoundations.Plus.cwOfAttached (X := X) a ha
  let _ := W.cw
  refine ⟨W, W.oldEmbedding, W.old, W.old_carrier, ?_⟩
  let e (m : ℕ) (d : Cell X m) : W.old.cells m :=
    ⟨(W.labels m).symm (.inl d), (W.old_label m _).mpr ⟨d, (W.labels m).apply_symm_apply _⟩⟩
  have he (m) : Function.Bijective (e m) := by
    constructor
    · intro x y h
      exact Sum.inl.inj ((W.labels m).symm.injective (congrArg Subtype.val h))
    · rintro ⟨c,hc⟩
      obtain ⟨d,hd⟩ := (W.old_label m c).mp hc
      exact ⟨d, Subtype.ext ((W.labels m).symm_apply_eq.mpr hd.symm)⟩
  exact ⟨fun m => Equiv.ofBijective _ (he m),
    fun m d => W.old_chart m _ d ((W.labels m).apply_symm_apply _)⟩

private structure Tower (Y : Type u) [TopologicalSpace Y] where
  X : ℕ → Type u
  [top : ∀ n, TopologicalSpace (X n)]
  [cw : ∀ n, CWStructure (X n)]
  i : ∀ n, C(X n, X (n+1))
  sub : ∀ n, SubcomplexMap (i n)
  f : ∀ n, C(X n,Y)
  inj : ∀ n, Function.Injective (f n)
  comm : ∀ n, (f (n+1)).comp (i n) = f n
  cover : ∀ y, ∃ n, y ∈ range (f n)
  final : ∀ B : Set Y, IsClosed B ↔ ∀ n, IsClosed (f n ⁻¹' B)

attribute [instance] Tower.top Tower.cw
namespace Tower
variable {Y : Type u} [TopologicalSpace Y] (T : Tower Y)

private lemma liftStage {n m : ℕ} (h : n ≤ m) :
    ∃ g : C(T.X n,T.X m), IsClosedEmbedding g ∧ (T.f m).comp g = T.f n := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨.id _, IsClosedEmbedding.id, rfl⟩
  | succ m _ ih =>
    obtain ⟨g,hg,eq⟩ := ih
    refine ⟨(T.i m).comp g,(T.sub m).1.comp hg,?_⟩
    rw [← ContinuousMap.comp_assoc,T.comm,eq]

private lemma closedEmb (n : ℕ) : IsClosedEmbedding (T.f n) := by
  refine IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨(T.f n).continuous,T.inj n,?_⟩
  intro B hB
  apply (T.final _).mpr
  intro m
  rcases le_total n m with h|h
  · obtain ⟨g,hg,eq⟩ := T.liftStage h
    rw [← eq, ContinuousMap.coe_comp, image_comp, preimage_image_eq _ (T.inj m)]
    exact hg.isClosedMap _ hB
  · obtain ⟨g,hg,eq⟩ := T.liftStage h
    rw [← eq, ContinuousMap.coe_comp, preimage_comp, preimage_image_eq _ (T.inj n)]
    exact hB.preimage g.continuous

/-- A pair of disjoint opens is classified by a map into this contractible space. -/
private inductive Fork where
  | root | left | right

private instance : TopologicalSpace Fork where
  IsOpen s := Fork.root ∈ s → s = univ
  isOpen_univ _ := rfl
  isOpen_inter s t hs ht h := by rw [hs h.1, ht h.2, inter_univ]
  isOpen_sUnion s hs h := by
    obtain ⟨t,ht,hr⟩ := mem_sUnion.mp h
    exact univ_subset_iff.mp ((hs t ht hr) ▸ subset_sUnion_of_mem ht : univ ⊆ ⋃₀ s)

private lemma extendFork {Z : Type u} [TopologicalSpace Z] [CWStructure Z]
    (A : Subcomplex Z) (g : Z → Fork) (hg : ContinuousOn g A.carrier) :
    ∃ G : C(Z,Fork), EqOn G g A.carrier := by
  classical
  let h : C(A × Interval,Fork) := {
    toFun := fun p => if p.2 = 0 then .root else g p.1.val
    continuous_toFun := by
      apply continuous_def.mpr
      intro s hs
      by_cases hr : Fork.root ∈ s
      · rw [show s = univ from hs hr, preimage_univ]
        exact isOpen_univ
      have eq : (fun p : A × Interval => if p.2 = 0 then Fork.root else g p.1.val) ⁻¹' s =
          (Prod.snd ⁻¹' ({0} : Set Interval)ᶜ) ∩
            ((fun p : A × Interval => g p.1.val) ⁻¹' s) := by
        ext p
        by_cases hp : p.2 = 0 <;> simp [hp,hr]
      rw [eq]
      exact (isClosed_singleton.isOpen_compl.preimage continuous_snd).inter
        (hs.preimage ((continuousOn_iff_continuous_domRestrict.mp hg).comp continuous_fst)) }
  obtain ⟨H,_,he⟩ := HomotopyExtension.extendOverAllSkeleta A (.const Z Fork.root) h
    closureOpenCell attachmentPushout continuityTest (by intro a; simp [h])
  refine ⟨⟨fun z => H (z,1),H.continuous.comp (continuous_id.prodMk continuous_const)⟩,?_⟩
  intro z hz
  exact (he ⟨z,hz⟩ 1).trans (ite_eq_right one_ne_zero)

private lemma extendStep (n : ℕ) (g : Y → Fork) (hg : Continuous (g ∘ T.f n)) :
    ∃ G : Y → Fork, Continuous (G ∘ T.f (n+1)) ∧ EqOn G g (range (T.f n)) := by
  obtain ⟨hi,A,hA,_⟩ := T.sub n
  have hc : ContinuousOn (g ∘ T.f (n+1)) A.carrier := by
    rw [hA, continuousOn_iff_continuous_domRestrict]
    let e := hi.isEmbedding.toHomeomorph
    apply (hg.comp e.symm.continuous).congr
    intro x
    change g (T.f n (e.symm x)) = g (T.f (n+1) x.val)
    rw [← T.comm n,ContinuousMap.comp_apply,show T.i n (e.symm x) = x.val from congrArg Subtype.val (e.apply_symm_apply x)]
  obtain ⟨G,hG⟩ := extendFork A _ hc
  let F := Function.extend (T.f (n+1)) G g
  have eq : F ∘ T.f (n+1) = G := funext fun x => (T.inj _).extend_apply _ _ x
  refine ⟨F,eq.symm ▸ G.continuous,?_⟩
  rintro _ ⟨x,rfl⟩
  rw [← T.comm n, ContinuousMap.comp_apply]
  exact (congrFun eq _).trans (hG (hA.symm ▸ mem_range_self x))

private lemma mono : Monotone (fun n => range (T.f n)) := by
  intro n m h
  obtain ⟨g,_,eq⟩ := T.liftStage h
  change range (T.f n) ⊆ range (T.f m)
  rw [← eq,ContinuousMap.coe_comp]
  exact range_comp_subset_range _ _

private lemma extendAll (n : ℕ) (g : Y → Fork) (hg : Continuous (g ∘ T.f n)) :
    ∃ G : Y → Fork, Continuous G ∧ EqOn G g (range (T.f n)) := by
  classical
  let S (k : ℕ) := {h : Y → Fork // Continuous (h ∘ T.f (n+k))}
  let step (k : ℕ) (h : S k) : S (k+1) :=
    ⟨(T.extendStep _ h.val h.property).choose,(T.extendStep _ h.val h.property).choose_spec.1⟩
  let u : ∀ k, S k := Nat.rec (motive := S) ⟨g,hg⟩ step
  have stable {a b : ℕ} (hab : a ≤ b) : EqOn (u b).val (u a).val (range (T.f (n+a))) := by
    induction b, hab using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ b h ih =>
      intro y hy
      exact ((T.extendStep _ (u b).val (u b).property).choose_spec.2
        (T.mono (Nat.add_le_add_left h n) hy)).trans (ih hy)
  choose k hk using T.cover
  let G (y : Y) := (u (k y)).val y
  have agrees (a : ℕ) : EqOn G (u a).val (range (T.f (n+a))) := by
    intro y hy
    rcases le_total a (k y) with h|h
    · exact stable h hy
    · exact (stable h (T.mono (Nat.le_add_left _ _) (hk y))).symm
  refine ⟨G,continuous_iff_isClosed.mpr ?_,agrees 0⟩
  intro B hB
  apply (T.final _).mpr
  intro m
  obtain ⟨j,_,eq⟩ := T.liftStage (Nat.le_add_left m n)
  rw [← eq,ContinuousMap.coe_comp,preimage_comp,← preimage_comp]
  have e : G ∘ T.f (n+m) = (u m).val ∘ T.f (n+m) :=
    funext fun x => agrees m (mem_range_self x)
  change IsClosed (j ⁻¹' ((G ∘ T.f (n+m)) ⁻¹' B))
  rw [e]
  exact (hB.preimage (u m).property).preimage j.continuous

private lemma hausdorff (t : Tower Y) : T2Space Y := by
  classical
  constructor
  intro x y h
  obtain ⟨a,ha⟩ := t.cover x
  obtain ⟨b,hb⟩ := t.cover y
  let n := max a b
  obtain ⟨p,rfl⟩ := t.mono (le_max_left a b) ha
  obtain ⟨q,rfl⟩ := t.mono (le_max_right a b) hb
  obtain ⟨U,V,hU,hV,hp,hq,hd⟩ := t2_separation (show p ≠ q by exact fun e => h (congrArg _ e))
  let g (z : t.X n) := if z ∈ U then Fork.left else if z ∈ V then Fork.right else Fork.root
  have hg : Continuous g := by
    apply continuous_def.mpr
    intro s hs
    by_cases hr : Fork.root ∈ s
    · rw [show s = univ from hs hr,preimage_univ]
      exact isOpen_univ
    have eq : g ⁻¹' s = (if Fork.left ∈ s then U else ∅) ∪
        (if Fork.right ∈ s then V else ∅) := by
      ext z
      by_cases hu : z ∈ U
      · have hv := disjoint_left.mp hd hu
        simp [g,hu,hv,apply_ite (fun t => z ∈ t)]
      · by_cases hv : z ∈ V <;> simp [g,hu,hv,hr,apply_ite (fun t => z ∈ t)]
    rw [eq]
    exact IsOpen.union (by split <;> simp [hU]) (by split <;> simp [hV])
  let F := Function.extend (t.f n) g (fun _ => Fork.root)
  have eq : F ∘ t.f n = g := funext fun x => (t.inj n).extend_apply g (fun _ => Fork.root) x
  obtain ⟨G,hG,he⟩ := t.extendAll n F (eq.symm ▸ hg)
  refine ⟨G ⁻¹' {Fork.left},G ⁻¹' {Fork.right},hG.isOpen_preimage _ (by intro hr; cases hr),
    hG.isOpen_preimage _ (by intro hr; cases hr),?_,?_,?_⟩
  · exact (he (mem_range_self p)).trans ((congrFun eq p).trans (ite_eq_left hp))
  · exact (he (mem_range_self q)).trans ((congrFun eq q).trans (by simp [g,hq,disjoint_right.mp hd hq]))
  · exact disjoint_left.mpr fun z hz hw => by
      have e : Fork.left = Fork.right := Eq.trans (Eq.symm hz) hw
      cases e

private abbrev Chart (m : ℕ) :=
  {g : C(Disk m,Y) // ∃ (n : ℕ) (c : Cell (T.X n) m), g = (T.f n).comp (characteristic (T.X n) m c)}

@[instance_reducible] private def cells : CellStructure Y where
  Cell := T.Chart
  characteristic _ c := c.val

private def label (n m : ℕ) (c : Cell (T.X n) m) : T.Chart m :=
  ⟨(T.f n).comp (characteristic (T.X n) m c),n,c,rfl⟩

private lemma later {a b : ℕ} (h : a ≤ b) (m : ℕ) (c : Cell (T.X a) m) :
    ∃ d : Cell (T.X b) m, T.label a m c = T.label b m d := by
  induction b, h using Nat.le_induction with
  | base => exact ⟨c,rfl⟩
  | succ b _ ih =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨_,A,_,e,he⟩ := T.sub b
    refine ⟨(e m d).val,hd.trans (Subtype.ext ?_)⟩
    change (T.f b).comp (characteristic (T.X b) m d) =
      (T.f (b+1)).comp (characteristic (T.X (b+1)) m _)
    rw [he,← ContinuousMap.comp_assoc,T.comm]

private lemma represented {m : ℕ} (c : T.Chart m) :
    ∃ (n : ℕ) (d : Cell (T.X n) m), c = T.label n m d := by
  obtain ⟨n,d,e⟩ := c.property
  exact ⟨n,d,Subtype.ext e⟩

private lemma openImage (n m : ℕ) (c : Cell (T.X n) m) :
    letI := T.cells
    openCell Y m (T.label n m c) = T.f n '' openCell (T.X n) m c := by
  rw [openCell,openCell,← range_comp]
  rfl

private lemma build (t : Tower Y) : ∃ W : CWStructure Y, W.toCellStructure = t.cells := by
  classical
  let _ := t.cells
  let _ := t.hausdorff
  apply weakCWConstructor
  · intro m c
    obtain ⟨n,d,rfl⟩ := t.represented c
    exact (t.closedEmb n).isEmbedding.comp (CWStructure.interior_embedding m d)
  · rintro ⟨m,c⟩ _ ⟨k,d⟩ _ hne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,c,rfl⟩ := t.represented c
    obtain ⟨b,d,rfl⟩ := t.represented d
    obtain ⟨e,he⟩ := t.later (le_max_left a b) m c
    obtain ⟨j,hj⟩ := t.later (le_max_right a b) k d
    change x ∈ openCell Y m (t.label a m c) at hx
    change x ∈ openCell Y k (t.label b k d) at hy
    rw [he,t.openImage] at hx
    rw [hj,t.openImage] at hy
    obtain ⟨z,hz,rfl⟩ := hx
    obtain ⟨w,hw,eq⟩ := hy
    obtain rfl := t.inj _ eq
    have H : (⟨m,e⟩ : Σ l, Cell (t.X (max a b)) l) = ⟨k,j⟩ :=
      CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) w hz hw
    apply hne
    rw [he,hj]
    cases H
    rfl
  · apply eq_univ_of_forall
    intro x
    obtain ⟨n,z,rfl⟩ := t.cover x
    have hz : z ∈ ⋃ m, ⋃ c : Cell (t.X n) m, openCell (t.X n) m c := by
      rw [CWStructure.cover]; exact mem_univ _
    obtain ⟨m,c,hc⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨m,t.label n m c, by rw [t.openImage]; exact ⟨z,hc,rfl⟩⟩
  · intro m c z _
    obtain ⟨n,d,rfl⟩ := t.represented c
    have hz := CWStructure.boundary_lands m d (mem_univ z)
    obtain ⟨l,hl,e,he⟩ := by simpa only [skeletonLT,mem_iUnion] using hz
    exact mem_iUnion.mpr ⟨l,mem_iUnion₂.mpr ⟨hl,t.label n l e,
      by rw [t.openImage]; exact ⟨_,he,rfl⟩⟩⟩
  · intro m c
    obtain ⟨n,d,rfl⟩ := t.represented c
    obtain ⟨F,hF⟩ := CWStructure.closure_finite m d
    let j : (Σ k, Cell (t.X n) k) → Σ k, Cell Y k := fun p => ⟨p.1,t.label n p.1 p.2⟩
    refine ⟨F.image j,?_⟩
    rintro _ ⟨z,rfl⟩
    obtain ⟨⟨k,e⟩,he,hz⟩ := mem_iUnion₂.mp (hF ⟨z,rfl⟩)
    refine mem_iUnion₂.mpr ⟨j ⟨k,e⟩,Finset.mem_image_of_mem j he,?_⟩
    change _ ∈ openCell Y k (t.label n k e)
    rw [t.openImage]
    exact ⟨_,hz,rfl⟩
  · intro B
    refine ⟨fun h m c => h.preimage (characteristic Y m c).continuous,fun h => ?_⟩
    apply (t.final B).mpr
    intro n
    exact (CWStructure.weak_topology _).mpr fun m d => h m (t.label n m d)

end Tower

/-- Recognize a subcomplex inclusion by its action on whole characteristic disks. -/
theorem subcomplexMap_of_charts {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] (f : C(X,Y)) (hf : IsClosedEmbedding f)
    (j : ∀ m, Cell X m → Cell Y m)
    (hj : ∀ m c, characteristic Y m (j m c) = f.comp (characteristic X m c)) :
    SubcomplexMap f := by
  have hopen (m) (c : Cell X m) : openCell Y m (j m c) = f '' openCell X m c := by
    unfold openCell interiorMap
    rw [hj, ← range_comp]
    rfl
  have hinj (m) : Function.Injective (j m) := by
    intro c d he
    let z : OpenDisk m := ⟨0,Metric.mem_ball_self one_pos⟩
    have hz : interiorMap X m c z ∈ openCell X m d := by
      have e : f '' openCell X m c = f '' openCell X m d := by
        rw [← hopen,← hopen,he]
      exact (Set.image_injective.mpr hf.injective e) ▸ mem_range_self z
    have eq : (⟨m,c⟩ : Σ k, Cell X k) = ⟨m,d⟩ :=
      CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _
        (mem_range_self z) hz
    cases eq
    rfl
  have carrier : (⋃ m, ⋃ c : range (j m), openCell Y m c.val) = range f := by
    ext y
    constructor
    · intro hy
      obtain ⟨m,⟨_,d,rfl⟩,hd⟩ := mem_iUnion₂.mp hy
      rw [hopen] at hd
      exact image_subset_range _ _ hd
    · rintro ⟨x,rfl⟩
      have hx : x ∈ ⋃ m, ⋃ c : Cell X m, openCell X m c := by
        rw [CWStructure.cover]; exact mem_univ _
      obtain ⟨m,c,hc⟩ := mem_iUnion₂.mp hx
      refine mem_iUnion₂.mpr ⟨m,⟨j m c,mem_range_self c⟩,?_⟩
      change f x ∈ openCell Y m (j m c)
      rw [hopen]
      exact ⟨_,hc,rfl⟩
  let A : Subcomplex Y := {
    cells := fun m => range (j m)
    contains_closures := by
      rintro m _ ⟨c,rfl⟩
      rw [carrier,hopen]
      exact closure_minimal (image_subset_range _ _) hf.isClosed_range }
  exact ⟨hf,A,carrier,fun m => Equiv.ofInjective _ (hinj m),hj⟩

theorem unionCW : HCWGlueSpec.unionCW.{u} := by
  intro X top cw i hi Y _ f hinj comm cover final
  let T : Tower Y := {X,top,cw,i,sub := hi,f,inj := hinj,comm,cover,final}
  obtain ⟨W,he⟩ := T.build
  cases W with
  | mk haus emb disj cov bd fin weak quot =>
    rename_i S
    change S = T.cells at he
    subst S
    let W := @CWStructure.mk Y _ T.cells haus emb disj cov bd fin weak quot
    refine ⟨W,?_,?_⟩
    · intro n
      exact subcomplexMap_of_charts (T.f n) (T.closedEmb n) (T.label n) (fun _ _ => rfl)
    · intro m c
      exact (show T.Chart m from c).property

end JointTopology.HCWGlue
