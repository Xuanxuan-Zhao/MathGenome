import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCWQuotient
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCells
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HReplacements

noncomputable section
open Set Topology P202.Cellular P202.Topology HomotopyExtension
universe u
namespace JointTopology.Homotopy.HCWQuotient
open HCG HCGMaps HReplacements.Spec
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

lemma presents (A : Set X) : Presents A (proj A) :=
  ⟨isQuotientMap_quotient_mk', fun _ _ => Quotient.eq⟩

variable [CWStructure X] {A : Subcomplex X} {q : X → Y}

/- Extend the vertical motion of A inside the union of the bottom face and
   the cylinder on A. At a sufficiently small positive time the height is
   still zero at x, while it is constant and positive throughout A. -/
private lemma scalar (A : Subcomplex X) (x : X) (hx : x ∉ A.carrier) :
    ∃ g : C(X,Interval), g x = 0 ∧ ∃ t ≠ (0 : Interval), ∀ a ∈ A.carrier, g a = t := by
  let Z := {p : X × Interval // p.2 ≠ 0 → p.1 ∈ A.carrier}
  let f : C(X,Z) := ⟨fun y => ⟨(y,0),fun h => (h rfl).elim⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩
  let k : C(A × Interval,Z) := ⟨fun p => ⟨(p.1.val,p.2),fun _ => p.1.property⟩,
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _⟩
  obtain ⟨H,h0,ha⟩ := extendOverAllSkeleta A f k closureOpenCell attachmentPushout
    continuityTest (fun _ => rfl)
  have hc : Continuous (fun t => (H (x,t)).val.1) :=
    (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).fst
  have he : ∀ᶠ t in 𝓝[≠] (0 : Interval), (H (x,t)).val.1 ∉ A.carrier :=
    (hc.continuousWithinAt (s := {(0 : Interval)}ᶜ))
      ((CWTopology.closed A).isOpen_compl.mem_nhds (by dsimp only; rw [h0]; exact hx))
  obtain ⟨t,ht,ht'⟩ := (he.and (show ∀ᶠ t in 𝓝[≠] (0 : Interval), t ≠ 0 from
    self_mem_nhdsWithin)).exists
  refine ⟨⟨fun y => (H (y,t)).val.2,
    (continuous_subtype_val.comp (H.continuous.comp (continuous_id.prodMk continuous_const))).snd⟩,
    not_not.mp (fun h => ht ((H (x,t)).property h)),t,ht',fun a h => ?_⟩
  exact congrArg (fun z : Z => z.val.2) (ha ⟨a,h⟩ t)

private lemma outside (h : Presents A.carrier q) :
    IsOpenEmbedding (fun x : ↥(A.carrierᶜ : Set X) => q x.val) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (h.1.continuous.comp continuous_subtype_val)
    (fun x y e => Subtype.ext (((h.2 _ _).mp e).resolve_right (fun k => x.property k.1))) ?_
  intro U hu
  rw [show (fun x : ↥(A.carrierᶜ : Set X) => q x.val) = q ∘ Subtype.val from rfl, image_comp]
  apply isOpen_image_of_saturated h.1
    ((CWTopology.closed A).isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _ hu)
  intro x y e
  rcases (h.2 _ _).mp e with rfl|⟨hx,hy⟩
  · rfl
  exact iff_of_false (by rintro ⟨a,_,rfl⟩; exact a.property hx)
    (by rintro ⟨a,_,rfl⟩; exact a.property hy)

private lemma hausdorff (h : Presents A.carrier q) : T2Space Y := by
  let Sep (x y : X) := ∃ U V, IsOpen U ∧ IsOpen V ∧ q x ∈ U ∧ q y ∈ V ∧ Disjoint U V
  have sep (x y : X) (hx : x ∉ A.carrier) (hy : y ∈ A.carrier) : Sep x y := by
    obtain ⟨g,hg,t,ht,hA⟩ := scalar A x hx
    have fac : Function.FactorsThrough g q := by
      intro a b e
      rcases (h.2 _ _).mp e with rfl|⟨ha,hb⟩
      · rfl
      exact (hA a ha).trans (hA b hb).symm
    let Q : C(X,Y) := ⟨q,h.1.continuous⟩
    let H : IsQuotientMap Q := h.1
    let G := H.lift g fac
    have eq (z) : G (q z) = g z := DFunLike.congr_fun (H.lift_comp g fac) z
    obtain ⟨U,V,hu,hv,hu',hv',hd⟩ := t2_separation (Ne.symm ht)
    exact ⟨G ⁻¹' U,G ⁻¹' V,hu.preimage G.continuous,hv.preimage G.continuous,
      by rw [mem_preimage,eq,hg]; exact hu',by rw [mem_preimage,eq,hA y hy]; exact hv',
      hd.preimage _⟩
  apply (t2Space_iff Y).mpr
  intro a b hab
  obtain ⟨x,rfl⟩ := h.1.surjective a
  obtain ⟨y,rfl⟩ := h.1.surjective b
  by_cases hx : x ∈ A.carrier
  · obtain ⟨U,V,hu,hv,hy,hx,hd⟩ := sep y x
      (fun hy => hab ((h.2 _ _).mpr (.inr ⟨hx,hy⟩))) hx
    exact ⟨V,U,hv,hu,hx,hy,hd.symm⟩
  by_cases hy : y ∈ A.carrier
  · exact sep x y hx hy
  obtain ⟨U,V,hu,hv,hx',hy',hd⟩ := t2_separation
    (show (⟨x,hx⟩ : ↥(A.carrierᶜ : Set X)) ≠ ⟨y,hy⟩ from fun e => hab (congrArg q (congrArg Subtype.val e)))
  exact ⟨_,_,(outside h).isOpenMap U hu,(outside h).isOpenMap V hv,mem_image_of_mem _ hx',
    mem_image_of_mem _ hy',Set.disjoint_image_of_injective (outside h).injective hd⟩

private lemma fresh {n} {c : Cell X n} (hc : c ∉ A.cells n) {x} (hx : x ∈ openCell X n c) :
    x ∉ A.carrier := fun h => hc (selected_of_openCell_mem A c hx h)

private lemma selectedClosed (h : Presents A.carrier q) (B : Set Y)
    {n} {c : Cell X n} (hc : c ∈ A.cells n) :
    IsClosed ((q ∘ characteristic X n c) ⁻¹' B) := by
  by_cases hb : ∃ x ∈ A.carrier, q x ∈ B
  · obtain ⟨x,hx,hb⟩ := hb
    convert isClosed_univ (X := Disk n) using 1
    apply eq_univ_of_forall
    intro z
    change q _ ∈ B
    rwa [(h.2 _ x).mpr (.inr ⟨selected_disk_mem closureOpenCell A c hc z,hx⟩)]
  · convert isClosed_empty (X := Disk n) using 1
    exact eq_empty_iff_forall_notMem.mpr fun z hz =>
      hb ⟨_,selected_disk_mem closureOpenCell A c hc z,hz⟩

@[instance_reducible] private def cells (a : A) (h : Presents A.carrier q) : CellStructure Y where
  Cell := Index A
  characteristic n := Sum.elim (fun _ => ContinuousMap.const _ (q a.val))
    (fun c => ⟨_,h.1.continuous.comp (characteristic X n c.val).continuous⟩)


theorem quotient : Spec.quotient.{u} := by
  classical
  intro X Y _ _ _ A a q h
  let := hausdorff h
  let := cells a h
  let v : Cell Y 0 := Sum.inl ⟨rfl⟩
  have hv : q a.val ∈ openCell Y 0 v := ⟨⟨0,by simp⟩,rfl⟩
  let j : (Σ n, Cell X n) → Σ n, Cell Y n := fun p =>
    if k : p.2 ∈ A.cells p.1 then ⟨0,v⟩ else ⟨p.1,Sum.inr ⟨p.2,k⟩⟩
  have send (p : Σ n, Cell X n) (x : X) (hx : x ∈ openCell X p.1 p.2) :
      q x ∈ openCell Y (j p).1 (j p).2 := by
    by_cases k : p.2 ∈ A.cells p.1
    · rw [show j p = ⟨0,v⟩ from dite_eq_left k]
      have ha : x ∈ A.carrier := mem_iUnion₂.mpr ⟨_,⟨_,k⟩,hx⟩
      rw [(h.2 _ _).mpr (.inr ⟨ha,a.property⟩)]
      exact hv
    · rw [show j p = ⟨p.1,Sum.inr ⟨p.2,k⟩⟩ from dite_eq_right k]
      obtain ⟨z,rfl⟩ := hx
      exact ⟨z,rfl⟩
  have emb (n) (c : Cell Y n) : IsEmbedding (interiorMap Y n c) := by
    rcases c with ⟨⟨rfl⟩⟩|c
    · exact IsEmbedding.of_subsingleton _
    let f : OpenDisk n → ↥(A.carrierᶜ : Set X) := fun z =>
      ⟨interiorMap X n c.val z,fresh c.property ⟨z,rfl⟩⟩
    have hf : IsEmbedding f := IsEmbedding.of_comp
      ((CWStructure.interior_embedding n c.val).continuous.subtype_mk _)
      continuous_subtype_val (CWStructure.interior_embedding n c.val)
    exact (outside h).isEmbedding.comp hf
  have dis : (univ : Set (Σ n, Cell Y n)).PairwiseDisjoint
      (fun p => openCell Y p.1 p.2) := by
    rintro ⟨n,c⟩ _ ⟨m,d⟩ _ ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ ⟨w,e⟩
    apply ne
    rcases c with ⟨⟨rfl⟩⟩|⟨⟨c,hc⟩⟩ <;> rcases d with ⟨⟨rfl⟩⟩|⟨⟨d,hd⟩⟩
    · rfl
    · have hn := fresh hd (show interiorMap X m d w ∈ openCell X m d from ⟨w,rfl⟩)
      exact (hn ((((h.2 _ a.val).mp e).resolve_left
        (fun k => hn (mem_of_eq_of_mem k a.property))).1)).elim
    · have hn := fresh hc (show interiorMap X n c z ∈ openCell X n c from ⟨z,rfl⟩)
      exact (hn ((((h.2 _ a.val).mp e.symm).resolve_left
        (fun k => hn (mem_of_eq_of_mem k a.property))).1)).elim
    · have he : interiorMap X m d w = interiorMap X n c z :=
        ((h.2 _ _).mp e).resolve_right (fun k => fresh hd ⟨w,rfl⟩ k.1)
      have eq : (⟨n,c⟩ : Σ k, Cell X k) = ⟨m,d⟩ :=
        CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _)
          _ ⟨z,rfl⟩ ⟨w,he⟩
      cases eq
      rfl
  have cov : ⋃ n, ⋃ c, openCell Y n c = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := h.1.surjective y
    obtain ⟨p,hp⟩ := HCells.selectCell x
    exact mem_iUnion₂.mpr ⟨_,_,send p x hp⟩
  have bd (n) (c : Cell Y n) : MapsTo (boundaryMap Y n c) univ (skeletonLT Y n) := by
    intro z _
    rcases c with ⟨⟨rfl⟩⟩|c
    · have hz := z.property
      rw [Metric.mem_sphere,Subsingleton.elim z.val 0,dist_self] at hz
      exact (zero_ne_one hz).elim
    have hx := CWStructure.boundary_lands n c.val (mem_univ z)
    simp only [skeletonLT,mem_iUnion] at hx
    obtain ⟨m,hm,d,hd⟩ := hx
    have lt : (j ⟨m,d⟩).1 < n := by unfold j; split <;> simp <;> omega
    exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨lt,mem_iUnion.mpr ⟨_,send ⟨m,d⟩ _ hd⟩⟩⟩
  have fin (n) (c : Cell Y n) : ∃ F : Finset (Σ m, Cell Y m),
      closedCell Y n c ⊆ ⋃ d ∈ F, openCell Y d.1 d.2 := by
    rcases c with ⟨⟨rfl⟩⟩|c
    · refine ⟨{⟨0,v⟩},?_⟩
      rintro _ ⟨z,rfl⟩
      exact mem_iUnion₂.mpr ⟨⟨0,v⟩,by simp,hv⟩
    obtain ⟨F,hF⟩ := CWStructure.closure_finite n c.val
    refine ⟨F.image j,?_⟩
    rintro _ ⟨z,rfl⟩
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp (hF ⟨z,rfl⟩)
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem j hp,send p _ hx⟩
  have weak (B : Set Y) : IsClosed B ↔ ∀ n c, IsClosed (characteristic Y n c ⁻¹' B) := by
    refine ⟨fun hb n c => hb.preimage (characteristic Y n c).continuous,fun hb => ?_⟩
    apply h.1.isClosed_preimage.mp
    apply (CWStructure.weak_topology _).mpr
    intro n c
    by_cases k : c ∈ A.cells n
    · exact selectedClosed h B k
    exact hb n (Sum.inr ⟨c,k⟩)
  exact ⟨cwStructureOfWeak emb dis cov bd fin weak,fun _ => Equiv.refl _,fun _ => rfl,
    fun _ _ _ => rfl⟩

theorem canonical : Spec.canonical.{u} :=
  fun A a => ⟨presents _,quotient A a _ (presents _)⟩

theorem suspend : Spec.suspend.{u} := by
  intro X _ _ x hx q
  obtain ⟨B,hB⟩ := CellularApproximation.exists_vertexSubcomplex x hx
  obtain ⟨C,sk,sub⟩ := HCells.prism X
  obtain ⟨A,hA⟩ := sub B {0,1} (Subset.refl _)
  have eq : A.carrier = {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = x} := by
    rw [hA,hB]
    ext p
    simp [or_assoc]
  have ha : (1,x) ∈ A.carrier := by rw [eq]; exact .inr (.inl rfl)
  let a : A := ⟨(1,x),ha⟩
  let e : Interval × X ≃ₜ K (X × Interval) :=
    { toFun := fun p => forgetK.symm p.swap
      invFun := fun p => (forgetK p).swap
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        apply (continuityTest _).mpr
        intro n c
        exact liftContinuous (continuous_swap.comp (characteristic _ n c).continuous)
      continuous_invFun := continuous_swap.comp forgetContinuous }
  have pres : Presents A.carrier q := by
    refine ⟨isQuotientMap_quot_mk.comp e.isQuotientMap,?_⟩
    rw [eq]
    let S := {p : Interval × X | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = x}
    let g : suspension x → Collapse S := Quot.lift
      (fun p => proj S (forgetK p).swap) (by
        rintro p _ ⟨hp,rfl⟩
        exact (presents S).2 _ _ |>.mpr (Or.inr ⟨hp,Or.inr (Or.inl rfl)⟩))
    have same (p : Interval × X) (hp : p ∈ S) : q p = q (1,x) :=
      Quot.sound ⟨hp,rfl⟩
    intro p r
    refine ⟨fun he => (presents S).2 p r |>.mp (congrArg g he),?_⟩
    rintro (rfl|⟨hp,hr⟩)
    · rfl
    exact (same p hp).trans (same r hr).symm
  exact ⟨C,A,a,sk,eq,rfl,pres,quotient A a q pres⟩

private lemma uniqueInterior {n} {c d : Cell X n} {z w : OpenDisk n}
    (e : interiorMap X n c z = interiorMap X n d w) : c = d ∧ z = w := by
  have eq : (⟨n,c⟩ : Σ k, Cell X k) = ⟨n,d⟩ :=
    CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _ ⟨z,e⟩ ⟨w,rfl⟩
  cases eq
  exact ⟨rfl,(CWStructure.interior_embedding n c).injective e⟩

theorem layer : Spec.layer.{u} := by
  intro X _ _ A a n dim
  let q := proj A.carrier
  have h := presents A.carrier
  have base (x) (hx : x ∈ A.carrier) : q x = q a.val := (h.2 _ _).mpr (.inr ⟨hx,a.property⟩)
  have old : skeletonLT X n ⊆ A.carrier := by
    intro x hx
    simp only [skeletonLT,mem_iUnion] at hx
    obtain ⟨m,hm,c,hc⟩ := hx
    have sel : c ∈ A.cells m := by
      by_contra k
      exact hm.ne (dim m c k)
    exact mem_iUnion₂.mpr ⟨m,⟨c,sel⟩,hc⟩
  refine ⟨isQuotientMap_iff_isClosed.mpr ⟨?_,?_⟩,
    fun c z => base _ (old (CWStructure.boundary_lands n c.val (mem_univ z))),?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := h.1.surjective y
    by_cases hx : x ∈ A.carrier
    · exact ⟨Sum.inl (), (base x hx).symm⟩
    obtain ⟨⟨m,c⟩,hc⟩ := HCells.selectCell x
    have hn : c ∉ A.cells m := fun k => hx (mem_iUnion₂.mpr ⟨m,⟨c,k⟩,hc⟩)
    obtain rfl := dim m c hn
    obtain ⟨z,rfl⟩ := hc
    exact ⟨Sum.inr ⟨⟨c,hn⟩,interiorInclusion m z⟩,rfl⟩
  · intro B
    constructor
    · intro hb
      exact hb.preimage (continuous_sum_dom.mpr ⟨continuous_const,continuous_sigma fun c =>
        h.1.continuous.comp (characteristic X n c.val).continuous⟩)
    intro hb
    apply h.1.isClosed_preimage.mp
    apply (CWStructure.weak_topology _).mpr
    intro m c
    by_cases k : c ∈ A.cells m
    · exact selectedClosed h B k
    obtain rfl := dim m c k
    exact isClosed_sigma_iff.mp (isClosed_sum_iff.mp hb).2 ⟨c,k⟩
  · intro c z e
    have hn := fresh c.property (show interiorMap X n c.val z ∈ openCell X n c.val from ⟨z,rfl⟩)
    exact ((h.2 _ _).mp e).elim (fun k => hn (mem_of_eq_of_mem k a.property)) (fun k => hn k.1)
  · rintro ⟨c,z⟩ ⟨d,w⟩ e
    have he : interiorMap X n c.val z = interiorMap X n d.val w :=
      ((h.2 _ _).mp e).resolve_right (fun k => fresh c.property ⟨z,rfl⟩ k.1)
    obtain ⟨hc,hz⟩ := uniqueInterior he
    exact Prod.ext (Subtype.ext hc) hz

theorem skeleta : Spec.skeleta.{u} := by
  intro X _ _ n a A
  let q := proj A
  let b := oldSkeletonInclusion X n a
  let d := diskToSkeleton X CWStructure.boundary_lands n
  have h := presents A
  have base (x) (hx : x ∈ A) : q x = q b := (h.2 _ _).mpr (.inr ⟨hx,a.property⟩)
  have hn (c : Cell X n) (z : OpenDisk n) : d c (interiorInclusion n z) ∉ A :=
    fun k => disjoint_left.mp (openCellDisjointSkeletonLT n c) ⟨z,rfl⟩ k
  have H := h.1.comp (CWStructure.attachment_quotient (X := X) n)
  refine ⟨isQuotientMap_iff_isClosed.mpr ⟨?_,?_⟩,
    fun c z => base _ (CWStructure.boundary_lands n c (mem_univ z)),?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := H.surjective y
    rcases x with x|p
    · exact ⟨Sum.inl (), (base (oldSkeletonInclusion X n x) x.property).symm⟩
    exact ⟨Sum.inr p,rfl⟩
  · intro B
    constructor
    · intro hb
      apply isClosed_sum_iff.mpr
      exact ⟨isClosed_discrete _, (isClosed_sum_iff.mp (H.isClosed_preimage.mpr hb)).2⟩
    intro hb
    apply H.isClosed_preimage.mp
    apply isClosed_sum_iff.mpr
    refine ⟨?_,(isClosed_sum_iff.mp hb).2⟩
    change IsClosed ((q ∘ oldSkeletonInclusion X n) ⁻¹' B)
    rw [show q ∘ oldSkeletonInclusion X n = fun _ => q b from
      funext fun x => base _ x.property]
    exact (isClosed_sum_iff.mp hb).1.preimage (continuous_const (y := ()))
  · intro c z e
    exact ((h.2 _ _).mp e).elim (fun k => hn c z (mem_of_eq_of_mem k (show b ∈ A from a.property)))
      (fun k => hn c z k.1)
  · rintro ⟨c,z⟩ ⟨r,w⟩ e
    have he : d c (interiorInclusion n z) = d r (interiorInclusion n w) :=
      ((h.2 _ _).mp e).resolve_right (fun k => hn c z k.1)
    have eq : interiorMap X n c z = interiorMap X n r w := congrArg Subtype.val he
    exact Prod.ext (uniqueInterior eq).1 (uniqueInterior eq).2

end JointTopology.Homotopy.HCWQuotient
