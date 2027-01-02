import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThomDiskInduction
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.LocalAtTarget

noncomputable section
namespace IndexGeometry.TOP08.ThomDiskInduction
open CategoryTheory P202.Cellular Set Topology Classical ContinuousMap
open scoped unitInterval
universe u
variable {B : TopCat.{u}} {G : Over B → Prop} (d : Conditions G)
include d

lemma transfer {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Z ≃ₕ Y) (hz : On G Z) : On G Y :=
  fun h => d.2.2.1 (TopCat.of Y) (TopCat.of Z) h e (hz _)

lemma glue {Y : Type u} [TopologicalSpace Y] (U V : Set Y)
    (hu : IsOpen U) (hv : IsOpen V) (hc : U ∪ V = univ)
    (a : On G U) (b : On G V) (c : On G ↥(U ∩ V)) : On G Y :=
  fun h => d.2.2.2 (TopCat.of Y) h U V hu hv hc (a _) (b _) (c _)

lemma convexRange {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type u} [TopologicalSpace Y] {f : Y → E} (hf : IsEmbedding f)
    (hc : Convex ℝ (range f)) : On G Y := by
  cases isEmpty_or_nonempty Y with
  | inl h => exact d.1 (TopCat.of Y) h
  | inr h =>
    have := hc.contractibleSpace (range_nonempty f)
    obtain ⟨e⟩ := ContractibleSpace.hequiv_unit (range f)
    obtain ⟨p⟩ := ContractibleSpace.hequiv_unit (PUnit : Type u)
    exact transfer d (p.trans (e.symm.trans hf.toHomeomorph.symm.toHomotopyEquiv)) d.2.1

omit d in
lemma rangeCut {E Y : Type*} (f : Y → E) (s : Set E) (hs : s ⊆ range f) :
    range (f ∘ (Subtype.val : (f ⁻¹' s) → Y)) = s := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact y.property
  · intro h
    obtain ⟨y,rfl⟩ := hs h
    exact ⟨⟨y,h⟩,rfl⟩

lemma convexCover {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} (t : Finset ι) (s : ι → Set E) (ho : ∀ i, IsOpen (s i))
    (hc : ∀ i, Convex ℝ (s i)) {Y : Type u} [TopologicalSpace Y]
    (f : Y → E) (hf : IsEmbedding f) (he : range f = ⋃ i ∈ t, s i) : On G Y := by
  induction t using Finset.induction_on generalizing s Y with
  | empty =>
    apply convexRange d hf
    simp [he,convex_empty]
  | @insert i t hi ih =>
    let R := ⋃ j ∈ t, s j
    have hr : range f = s i ∪ R := by simpa [R] using he
    apply glue d (f ⁻¹' s i) (f ⁻¹' R) ((ho i).preimage hf.continuous)
      ((isOpen_biUnion fun j _ => ho j).preimage hf.continuous)
      (by rw [← preimage_union, ← hr, preimage_range])
    · apply convexRange d (hf.comp IsEmbedding.subtypeVal)
      rw [rangeCut f _ (hr.symm ▸ subset_union_left : s i ⊆ range f)]
      exact hc i
    · exact ih s ho hc _ (hf.comp IsEmbedding.subtypeVal)
        (rangeCut f R (by rw [hr]; exact subset_union_right))
    · rw [← preimage_inter]
      apply ih (fun j => s i ∩ s j) (fun j => (ho i).inter (ho j))
        (fun j => (hc i).inter (hc j)) _ (hf.comp IsEmbedding.subtypeVal)
      rw [rangeCut f (s i ∩ R) (by rw [hr]; exact inter_subset_left.trans subset_union_left)]
      simp [R,inter_iUnion]

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma punctured {n : ℕ} {Y : Type u} [TopologicalSpace Y]
    (f : Y → Euc n) (hf : IsEmbedding f) (he : range f = OpenDisk n \ {0}) : On G Y := by
  let s (i : Fin n × Bool) : Set (Euc n) :=
    OpenDisk n ∩ if i.2 then {x | x i.1 < 0} else {x | 0 < x i.1}
  apply convexCover d Finset.univ s _ _ f hf
  · rw [he]
    ext x
    simp only [mem_sdiff,mem_singleton_iff,mem_iUnion,Finset.mem_univ,exists_prop,true_and]
    constructor
    · rintro ⟨hx,hne⟩
      have h : ∃ i, x i ≠ 0 := by
        by_contra! h
        exact hne (by ext i; exact h i)
      obtain ⟨i,hi⟩ := h
      rcases hi.lt_or_gt with h|h
      · exact ⟨(i,true),hx,h⟩
      · exact ⟨(i,false),hx,h⟩
    · rintro ⟨⟨i,b⟩,hx,h⟩
      refine ⟨hx,fun e => ?_⟩
      subst x
      cases b <;> simp at h
  · intro i
    apply Metric.isOpen_ball.inter
    split <;> exact isOpen_lt (by fun_prop) (by fun_prop)
  · intro i
    have l : IsLinearMap ℝ (fun x : Euc n => x i.1) := ⟨by intros; rfl,by intros; rfl⟩
    apply (convex_ball (0 : Euc n) 1).inter
    split
    · exact convex_halfSpace_lt l 0
    · exact convex_halfSpace_gt l 0

/-- Descend a deformation along a closed parametrization. Fibres can have
many elements on the old part, where the deformation is stationary. -/
lemma descend {Y : Type u} [TopologicalSpace Y] {S U : Set Y}
    (hs : IsClosed S) (h : S ⊆ U) (a : On G S)
    {P : Type} [TopologicalSpace P] (f : P → U) (hf : Continuous f) (hc : IsClosedMap f)
    (cov : ∀ y : U, y.val ∉ S → ∃ p, f p = y)
    (inj : ∀ p q, (f p).val ∉ S → f p = f q → p = q)
    (H : I × P → U) (cH : Continuous H) (h0 : ∀ p, H (0,p) = f p)
    (h1 : ∀ p, (H (1,p)).val ∈ S)
    (fix : ∀ p, (f p).val ∈ S → ∀ t, H (t,p) = f p) : On G U := by
  let j : C(S,U) := ⟨Set.inclusion h,continuous_inclusion h⟩
  let q := Sum.elim j f
  have hq : IsQuotientMap q := by
    refine ((hs.isClosedMap_inclusion h).sumElim hc).isQuotientMap
      (j.continuous.sumElim hf) ?_
    intro y
    by_cases b : y.val ∈ S
    · exact ⟨.inl ⟨_,b⟩,rfl⟩
    obtain ⟨p,rfl⟩ := cov y b
    exact ⟨.inr p,rfl⟩
  let F : I × U → U := fun w =>
    if b : w.2.val ∈ S then w.2 else H (w.1,(cov w.2 b).choose)
  have old (t : I) (x : S) : F (t,j x) = j x := by simp [F,j,x.property]
  have disk (t : I) (p : P) : F (t,f p) = H (t,p) := by
    dsimp only [F]
    split
    · rename_i b
      exact (fix p b t).symm
    · rename_i b
      rw [inj _ p (by rw [(cov (f p) b).choose_spec]; exact b) (cov (f p) b).choose_spec]
  have cf : Continuous F := by
    apply hq.continuous_lift_prod_right
    let e : I × (↥S ⊕ P) ≃ₜ (I × ↥S) ⊕ (I × P) := Homeomorph.prodSumDistrib
    have eq : (fun w : I × (↥S ⊕ P) => F (w.1,q w.2)) =
        (Sum.elim (j ∘ Prod.snd) H) ∘ e := by
      funext w
      rcases w with ⟨t,x|p⟩
      · exact old t x
      · exact disk t p
    rw [eq]
    exact ((j.continuous.comp continuous_snd).sumElim cH).comp e.continuous
  have fin (y : U) : (F (1,y)).val ∈ S := by
    obtain ⟨x|p,rfl⟩ := hq.surjective y
    · change (F (1,j x)).val ∈ S
      rw [old]
      exact x.property
    · change (F (1,f p)).val ∈ S
      rw [disk]
      exact h1 p
  let r : C(U,S) := ⟨fun y => ⟨_,fin y⟩,
    (continuous_subtype_val.comp (cf.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  refine transfer d (Z := ↥S) ⟨j,r,?_,?_⟩ a
  · have e : r.comp j = .id _ := by
      ext x
      exact congrArg (fun y : U => y.val) (old 1 x)
    rw [e]
  · apply Homotopic.symm
    refine ⟨⟨⟨F,cf⟩,?_,fun _ => rfl⟩⟩
    intro y
    obtain ⟨x|p,rfl⟩ := hq.surjective y
    · exact old 0 x
    · exact (disk 0 p).trans (h0 p)

omit d in
lemma radial {n : ℕ} {P : Set (↥(Disk n))} (hn : ∀ p : P, p.val.val ≠ 0) :
    ∃ H : I × P → Disk n, Continuous H ∧ (∀ w, (H w).val ≠ 0) ∧
      (∀ p, H (0,p) = p.val) ∧ (∀ p, ‖(H (1,p)).val‖ = 1) ∧
      ∀ p : P, ‖p.val.val‖ = 1 → ∀ t, H (t,p) = p.val := by
  let r (w : I × P) := max ‖w.2.val.val‖ (1 - w.1.val)
  have pos (w : I × P) : 0 < r w :=
    (norm_pos_iff.mpr (hn w.2)).trans_le (le_max_left _ _)
  let H : I × P → Disk n := fun w => ⟨(r w)⁻¹ • w.2.val.val,by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (pos w)), inv_mul_le_iff₀ (pos w),mul_one]
    exact le_max_left _ _⟩
  refine ⟨H,?_,fun w => smul_ne_zero (inv_ne_zero (pos w).ne') (hn w.2),?_,?_,?_⟩
  · have cr : Continuous r := by unfold r; fun_prop
    exact ((cr.inv₀ (fun w => (pos w).ne')).smul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · intro p
    have h : ‖p.val.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using p.val.property
    exact Subtype.ext (by simp [H,r,max_eq_right h])
  · intro p
    have hp := norm_pos_iff.mpr (hn p)
    simp [H,r,norm_smul,inv_mul_cancel₀ hp.ne']
  · intro p hp t
    have h : 1 - t.val ≤ 1 := sub_le_self _ t.property.1
    exact Subtype.ext (by simp [H,r,hp,max_eq_left h])

lemma cut {Y : Type u} [TopologicalSpace Y] {A T : Set Y} (ha : A ⊆ T)
    (a : On G A) : On G ↥((Subtype.val : T → Y) ⁻¹' A) := by
  let f : A → ↥((Subtype.val : T → Y) ⁻¹' A) :=
    fun x => ⟨⟨_,ha x.property⟩,x.property⟩
  have hf : IsEmbedding f :=
    (IsEmbedding.inclusion ha).codRestrict ((Subtype.val : T → Y) ⁻¹' A) (fun x => x.property)
  exact transfer d (hf.toHomeomorphOfSurjective (fun x => ⟨⟨_,x.property⟩,rfl⟩)).toHomotopyEquiv a

lemma combine {Y : Type u} [TopologicalSpace Y] [T2Space Y] {S V : Set Y}
    (hs : IsClosed S) (hd : ∀ x ∈ V, x ∉ S) (z : Y) (hz : z ∈ V)
    (a : On G ↥((S ∪ V) \ {z})) (b : On G V) (c : On G ↥(V \ {z})) :
    On G ↥(S ∪ V) := by
  let T := S ∪ V
  let j : T → Y := Subtype.val
  have e : j ⁻¹' (T \ {z}) = j ⁻¹' {z}ᶜ := by ext x; simp [j]
  have v : j ⁻¹' V = j ⁻¹' Sᶜ := by
    ext x
    exact ⟨hd _,fun h => Or.resolve_left x.property h⟩
  apply glue d (j ⁻¹' (T \ {z})) (j ⁻¹' V)
  · rw [e]
    exact isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
  · rw [v]
    exact hs.isOpen_compl.preimage continuous_subtype_val
  · apply eq_univ_of_forall
    intro x
    by_cases h : j x = z
    · exact Or.inr (show j x ∈ V from h.symm ▸ hz)
    exact Or.inl ⟨x.property,h⟩
  · exact cut d sdiff_subset a
  · exact cut d subset_union_right b
  · rw [← preimage_inter,show (T \ {z}) ∩ V = V \ {z} by unfold T; grind]
    exact cut d (sdiff_subset.trans subset_union_right) c

variable {X : TopCat.{u}} [CWStructure X] {n : ℕ} (i : Cell X n)

def origin (n : ℕ) : OpenDisk n := ⟨0,Metric.mem_ball_self one_pos⟩

lemma cellParts : On G (openCell X n i) ∧
    On G ↥(openCell X n i \ {interiorMap X n i (origin n)}) := by
  let V := openCell X n i
  let z := interiorMap X n i (origin n)
  let e : ↥(OpenDisk n) ≃ₜ V := cellHomeomorph n i
  let g : V → Euc n := Subtype.val ∘ e.symm
  have hg : IsEmbedding g := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  constructor
  · apply convexRange d hg
    rw [show range g = OpenDisk n by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact (e.symm y).property
      · intro h
        exact ⟨e ⟨x,h⟩,by simp [g]⟩]
    exact convex_ball _ _
  · let j := Set.inclusion (sdiff_subset : V \ {z} ⊆ V)
    apply punctured d (g ∘ j) (hg.comp (IsEmbedding.inclusion _))
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨(e.symm (j y)).property,fun h => y.property.2 ?_⟩
      have a : e.symm (j y) = origin n := Subtype.ext h
      exact congrArg Subtype.val (e.symm_apply_eq.mp a)
    · rintro ⟨hx,hne⟩
      have h : (e ⟨x,hx⟩).val ≠ z := fun a =>
        hne (congrArg Subtype.val (e.injective (show e ⟨x,hx⟩ = e (origin n) from Subtype.ext a)))
      refine ⟨⟨_,(e ⟨x,hx⟩).property,h⟩,?_⟩
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)

def Good (G : Over B → Prop) (S : Set X) : Prop := IsCompact S ∧ On G S

set_option maxHeartbeats 800000 in
lemma add_cell {S : Set X} (hs : Good (X := X) G S) (hold : skeletonLT X n ⊆ S)
    (hd : ∀ x ∈ openCell X n i, x ∉ S) : Good (X := X) G (S ∪ openCell X n i) := by
  let f := characteristic X n i
  let V := openCell X n i
  let z := interiorMap X n i (origin n)
  have hz : z ∈ V := ⟨origin n,rfl⟩
  let U := (S ∪ V) \ {z}
  have hsub : S ⊆ U := fun x hx => ⟨Or.inl hx,fun (h : x = z) => hd z hz (h ▸ hx)⟩
  have bd (p : Disk n) (h : ‖p.val‖ = 1) : f p ∈ S :=
    hold (CWStructure.boundary_lands n i (mem_univ (⟨p.val,by simpa using h⟩ : Sphere n)))
  have small (p : Disk n) (h : f p ∉ S) : p.val ∈ OpenDisk n := by
    have hp : ‖p.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using p.property
    simpa only [Metric.mem_ball,dist_zero_right] using hp.lt_of_ne (fun a => h (bd p a))
  have land (p : Disk n) : f p ∈ S ∪ V := by
    by_cases h : f p ∈ S
    · exact Or.inl h
    exact Or.inr ⟨⟨_,small p h⟩,rfl⟩
  have inj (p q : Disk n) (h : f p ∉ S) (a : f p = f q) : p = q := by
    have e : (⟨_,small p h⟩ : OpenDisk n) = ⟨_,small q (a ▸ h)⟩ :=
      (CWStructure.interior_embedding n i).injective a
    exact Subtype.ext (congrArg (fun x : OpenDisk n => x.val) e)
  have nz (p : Disk n) : f p = z ↔ p.val = 0 := by
    constructor
    · intro a
      exact congrArg Subtype.val (inj p (interiorInclusion n (origin n))
        (by rw [a]; exact hd z hz) a)
    · intro a
      exact congrArg f (show p = interiorInclusion n (origin n) from Subtype.ext a)
  have : CompactSpace (↥(Disk n)) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  constructor
  · have e : S ∪ V = S ∪ range f := by
      apply subset_antisymm
      · refine union_subset_union_right _ ?_
        rintro _ ⟨p,rfl⟩
        exact ⟨interiorInclusion n p,rfl⟩
      · exact union_subset subset_union_left (range_subset_iff.mpr land)
    rw [show S ∪ openCell X n i = _ from e]
    exact hs.1.union (isCompact_range f.continuous)
  obtain ⟨b,c⟩ := cellParts d i
  apply combine d hs.1.isClosed hd z hz _ b c
  let P := f ⁻¹' U
  have hn (p : P) : p.val.val ≠ 0 := fun a => p.property.2 ((nz _).mpr a)
  obtain ⟨H,ch,hne,h0,h1,hfix⟩ := radial hn
  have mem (w : I × P) : f (H w) ∈ U := ⟨land _,fun a => hne w ((nz _).mp a)⟩
  refine descend d hs.1.isClosed hsub hs.2 (U.restrictPreimage f)
    ((f.continuous.comp continuous_subtype_val).subtype_mk _)
    (f.continuous.isClosedMap.restrictPreimage U) ?_ ?_
    (fun w => ⟨_,mem w⟩) ((f.continuous.comp ch).subtype_mk _)
    (fun p => Subtype.ext (congrArg f (h0 p))) (fun p => bd _ (h1 p)) ?_
  · intro y hy
    obtain ⟨p,hp⟩ := y.property.1.resolve_left hy
    exact ⟨⟨interiorInclusion n p,show interiorMap X n i p ∈ U from hp.symm ▸ y.property⟩,
      Subtype.ext hp⟩
  · intro p q h a
    exact Subtype.ext (inj p.val q.val h (congrArg Subtype.val a))
  · intro p h t
    have le : ‖p.val.val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using p.val.property
    have eq : ‖p.val.val‖ = 1 := le.eq_or_lt.resolve_right fun a =>
      hd _ ⟨⟨p.val.val,by simpa using a⟩,rfl⟩ h
    exact Subtype.ext (congrArg f (hfix p eq t))

lemma finiteStage (X : TopCat.{u}) [CWStructure X] [Finite (Σ m, Cell X m)] (n : ℕ) :
    Good (X := X) G (skeletonLT X n) := by
  induction n with
  | zero =>
    rw [show skeletonLT X 0 = ∅ by simp [skeletonLT]]
    exact ⟨isCompact_empty,d.1 (TopCat.of (↥(∅ : Set X))) ⟨fun x => x.property⟩⟩
  | succ n ih =>
    have : Finite (Cell X n) := Finite.of_injective
      (fun c : Cell X n => (⟨n,c⟩ : Σ m, Cell X m)) (by intro i j e; simpa using e)
    have := Fintype.ofFinite (Cell X n)
    let S (t : Finset (Cell X n)) := skeletonLT X n ∪ ⋃ c ∈ t, openCell X n c
    have hs (t : Finset (Cell X n)) : Good (X := X) G (S t) := by
      induction t using Finset.induction_on with
      | empty => simpa [S] using ih
      | @insert i t hi h =>
        have e : S (insert i t) = S t ∪ openCell X n i := by
          simp [S,union_assoc,union_comm (openCell X n i)]
        rw [e]
        apply add_cell d i h subset_union_left
        intro x hx hmem
        have uniq (m : ℕ) (c : Cell X m) (h : x ∈ openCell X m c) :
            (⟨n,i⟩ : Σ d, Cell X d) = ⟨m,c⟩ :=
          CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) x hx h
        rcases hmem with ho|ho
        · obtain ⟨m,hm,ho⟩ := mem_iUnion₂.mp ho
          obtain ⟨c,hc⟩ := mem_iUnion.mp ho
          exact hm.ne (congrArg Sigma.fst (uniq m c hc)).symm
        · obtain ⟨c,hc,hx'⟩ := mem_iUnion₂.mp ho
          have hci : i = c := by simpa using uniq n c hx'
          exact hi (hci.symm ▸ hc)
    have e : skeletonLT X (n+1) = S Finset.univ := by
      ext x
      constructor
      · intro hx
        obtain ⟨m,hm,hx⟩ := mem_iUnion₂.mp hx
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hl|he
        · exact Or.inl (mem_iUnion₂.mpr ⟨m,hl,hx⟩)
        · subst m
          obtain ⟨c,hc⟩ := mem_iUnion.mp hx
          exact Or.inr (mem_iUnion₂.mpr ⟨c,Finset.mem_univ _,hc⟩)
      · rintro (hx|hx)
        · obtain ⟨m,hm,hx⟩ := mem_iUnion₂.mp hx
          exact mem_iUnion₂.mpr ⟨m,by omega,hx⟩
        · obtain ⟨c,_,hx⟩ := mem_iUnion₂.mp hx
          exact mem_iUnion₂.mpr ⟨n,by omega,mem_iUnion.mpr ⟨c,hx⟩⟩
    rw [e]
    exact hs _

omit d in
theorem diskInduction : diskInductionSpec.{u} := by
  intro B G d X hX
  obtain ⟨c,h⟩ := hX
  obtain ⟨n,hn⟩ := (Set.finite_range (fun i : Σ m, Cell X m => i.1)).bddAbove
  have e : skeletonLT X (n+1) = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ m, ⋃ c : Cell X m, openCell X m c := by rw [CWStructure.cover]; trivial
    obtain ⟨m,i,hx⟩ := mem_iUnion₂.mp hx
    have hm : m ≤ n := hn ⟨⟨m,i⟩,rfl⟩
    exact mem_iUnion₂.mpr ⟨m,by omega,mem_iUnion.mpr ⟨i,hx⟩⟩
  have good := (finiteStage d X (n+1)).2
  rw [e] at good
  exact transfer d (Homeomorph.Set.univ X).toHomotopyEquiv good

omit d in
theorem diskInduction_id (X : TopCat.{u}) (G : Over X → Prop) (hG : Conditions G)
    (hX : ThomFamily.FiniteCW X) : G (Over.mk (𝟙 X)) :=
  diskInduction X G hG X hX (𝟙 X)

end IndexGeometry.TOP08.ThomDiskInduction
