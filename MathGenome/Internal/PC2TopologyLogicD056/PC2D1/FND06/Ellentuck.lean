import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Ellentuck
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BaireAlgebra
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_01
import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Equiv.List
namespace PC2D1.FND06.Ellentuck
open Set TopologicalSpace
open scoped symmDiff

variable {s t A B : Set ℕ} {x : X}

lemma inf (x : X) : (points x).Infinite := infinite_range_of_injective x.property.injective

theorem enumeration : Expected.enumeration := by
  classical
  constructor
  · intro x y h
    exact Subtype.ext ((x.property.range_inj y.property).mp (congrArg Subtype.val h))
  · rintro ⟨A,h⟩
    refine ⟨⟨Nat.nth (· ∈ A), Nat.nth_strictMono h⟩, Subtype.ext ?_⟩
    exact Nat.range_nth_of_infinite h

theorem cone_eq (s A) (h : Valid s A) :
    cone s A = {x | ∃ B ⊆ A, B.Infinite ∧ points x = s ∪ B} := by
  ext x
  change (s ⊆ points x ∧ points x ⊆ s ∪ A) ↔ ∃ B ⊆ A, B.Infinite ∧ points x = s ∪ B
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨points x \ s, by grind, (inf x).sdiff h.1, by grind⟩
  · rintro ⟨B,hB,_,e⟩
    grind

lemma inhabitedCone (h : Valid s A) : (cone s A).Nonempty := by
  obtain ⟨x,hx⟩ := enumeration.2 ⟨s ∪ A,h.2.1.mono subset_union_right⟩
  have he : points x = s ∪ A := congrArg Subtype.val hx
  exact ⟨x, he ▸ subset_union_left, he.le⟩

lemma Valid.thin (h : Valid s A) (sub : B ⊆ A) (hb : B.Infinite) : Valid s B :=
  ⟨h.1,hb,fun i hi j hj => h.2.2 i hi j (sub hj)⟩

lemma monoCone (s : Set ℕ) (sub : B ⊆ A) : cone s B ⊆ cone s A :=
  fun _ h => ⟨h.1, h.2.trans (union_subset_union_right _ sub)⟩

theorem polish : @PolishSpace X ordinary := by
  apply (C01_01.polish_subspace_iff {f : ℕ → ℕ | StrictMono f}).mpr
  have e : {f : ℕ → ℕ | StrictMono f} =
      ⋂ i : ℕ, ⋂ j : ℕ, ⋂ (_ : i < j), {f : ℕ → ℕ | f i < f j} := by
    ext f
    simp [StrictMono]
  rw [e]
  apply IsClosed.isGδ
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    (isClosed_discrete {p : ℕ × ℕ | p.1 < p.2}).preimage
      ((continuous_apply (A := fun _ : ℕ => ℕ) i).prodMk (continuous_apply j))

attribute [local instance 2000] fine

def above (A : Set ℕ) (n : ℕ) := {i ∈ A | n < i}

lemma infAbove (h : A.Infinite) (n : ℕ) : (above A n).Infinite :=
  (h.sdiff (finite_Iic n)).mono fun _ hi => ⟨hi.1,lt_of_not_ge hi.2⟩

def cut (x : X) (n : ℕ) := points x ∩ Iic n

lemma validCut (x : X) (n : ℕ) : Valid (cut x n) (above (points x) n) :=
  ⟨(finite_Iic n).subset inter_subset_right,infAbove (inf x) n,
    fun _ hi _ hj => lt_of_le_of_lt hi.2 hj.2⟩

lemma memCut (x : X) (n : ℕ) : x ∈ cone (cut x n) (above (points x) n) :=
  ⟨inter_subset_left, fun i hi => (le_or_gt i n).imp (fun e => ⟨hi,e⟩) (fun e => ⟨hi,e⟩)⟩

lemma subCut {n : ℕ} (h : s ⊆ Iic n) (hx : x ∈ cone s A) :
    cone (cut x n) (above (points x) n) ⊆ cone s A :=
  fun _ hy => ⟨fun _ hi => hy.1 ⟨hx.1 hi,h hi⟩,
    fun _ hi => hx.2 ((hy.2 hi).elim And.left And.left)⟩

theorem basis : IsTopologicalBasis basics := by
  refine ⟨?_,eq_univ_of_forall (fun x => mem_sUnion.mpr
    ⟨_,⟨_,_,validCut x 0,rfl⟩,memCut x 0⟩),rfl⟩
  rintro _ ⟨s,A,h,rfl⟩ _ ⟨t,B,k,rfl⟩ x ⟨hx,hy⟩
  obtain ⟨n,hn⟩ := (h.1.union k.1).bddAbove
  exact ⟨_,⟨_,_,validCut x n,rfl⟩,memCut x n,subset_inter
    (subCut (fun _ hi => hn (Or.inl hi)) hx) (subCut (fun _ hi => hn (Or.inr hi)) hy)⟩

lemma agree {y : X} (n : ℕ) (hy : y ∈ cone (cut x (x.val n)) (above (points x) (x.val n))) :
    y.val n = x.val n := by
  have sub : points y ⊆ points x := fun _ hi => (hy.2 hi).elim And.left And.left
  suffices ∀ k ≤ n, y.val k = x.val k from this n le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    obtain ⟨i,hi⟩ := sub (show y.val k ∈ points y from mem_range_self k)
    obtain ⟨j,hj⟩ := hy.1 ⟨mem_range_self k,x.property.monotone hk⟩
    apply le_antisymm
    · rw [← hj]
      apply y.property.monotone
      by_contra! h
      exact (x.property h).ne ((ih j h (h.le.trans hk)).symm.trans hj)
    · rw [← hi]
      apply x.property.monotone
      by_contra! h
      exact (y.property h).ne ((ih i h (h.le.trans hk)).trans hi)

theorem refinement : fine ≤ ordinary := by
  change fine ≤ induced (fun x : X => x.val) _
  apply continuous_iff_le_induced.mp
  apply continuous_pi
  intro n
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Filter.EventuallyEq.continuousAt (y := x.val n)
  exact Filter.eventually_of_mem ((basis.isOpen ⟨_,_,validCut x (x.val n),rfl⟩).mem_nhds
    (memCut x _)) fun _ hy => agree n hy

/-- Pick one point at a time, satisfying the requirement indexed by that point
on the entire subsequent tail. -/
lemma diagonal (P : ℕ → Set ℕ → Prop)
    (thin : ∀ n T, T.Infinite → ∃ U ⊆ T, U.Infinite ∧ P n U)
    (her : ∀ n T U, P n T → U ⊆ T → U.Infinite → P n U)
    (ha : A.Infinite) :
    ∃ B ⊆ A, B.Infinite ∧ ∀ n ∈ B, P n (above B n) := by
  let Y := {T : Set ℕ // T.Infinite}
  have step (T : Y) : ∃ n ∈ T.val, ∃ U : Y, U.val ⊆ above T.val n ∧ P n U.val := by
    obtain ⟨n,hn⟩ := T.property.nonempty
    obtain ⟨U,hU,hu,hp⟩ := thin n _ (infAbove T.property n)
    exact ⟨n,hn,⟨U,hu⟩,hU,hp⟩
  choose f hf g hg hp using step
  let D : ℕ → Y := Nat.rec ⟨A,ha⟩ (fun _ T => g T)
  let a := fun i => f (D i)
  have dec : Antitone (fun i => (D i).val) :=
    antitone_nat_of_succ_le fun i _ h => (hg (D i) h).1
  have inc : StrictMono a := strictMono_nat_of_lt_succ fun i =>
    (hg (D i) (hf (D (i+1)))).2
  have hi := infinite_range_of_injective inc.injective
  refine ⟨range a,?_,hi,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact dec (Nat.zero_le i) (hf (D i))
  · rintro _ ⟨i,rfl⟩
    refine her _ _ _ (hp (D i)) ?_ (infAbove hi _)
    rintro _ ⟨⟨j,rfl⟩,hlt⟩
    exact dec (show i+1 ≤ j from inc.lt_iff_lt.mp hlt) (hf (D j))

lemma finiteThin {ι : Type} (P : ι → Set ℕ → Prop)
    (thin : ∀ i T, T.Infinite → ∃ U ⊆ T, U.Infinite ∧ P i U)
    (her : ∀ i T U, P i T → U ⊆ T → U.Infinite → P i U)
    {F : Set ι} (hF : F.Finite) (ha : A.Infinite) :
    ∃ B ⊆ A, B.Infinite ∧ ∀ i ∈ F, P i B := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨A,Subset.rfl,ha,by simp⟩
  | @insert i F _ _ ih =>
    obtain ⟨B,hB,hb,h⟩ := ih
    obtain ⟨C,hC,hc,k⟩ := thin i B hb
    refine ⟨C,hC.trans hB,hc,?_⟩
    rintro j (rfl|hj)
    · exact k
    · exact her _ _ _ (h j hj) hC hc


variable {E : Set X}

def Reject (E : Set X) (s A : Set ℕ) : Prop :=
  ∀ B ⊆ A, B.Infinite → ¬ cone s B ⊆ E

def Decided (E : Set X) (s A : Set ℕ) : Prop := cone s A ⊆ E ∨ Reject E s A

lemma decisions (E : Set X) (ha : A.Infinite) :
    ∃ D ⊆ A, D.Infinite ∧ ∀ n ∈ D, ∀ t : Set ℕ, t ⊆ Iic n → Decided E t (above D n) := by
  have her : ∀ t T U, Decided E t T → U ⊆ T → U.Infinite → Decided E t U := by
    rintro t T U (h|h) sub _
    · exact Or.inl ((monoCone t sub).trans h)
    · exact Or.inr fun B hb => h B (hb.trans sub)
  refine diagonal (fun n T => ∀ t : Set ℕ, t ⊆ Iic n → Decided E t T) ?_
    (fun _ _ _ h sub hi t ht => her _ _ _ (h t ht) sub hi) ha
  intro n T hi
  refine finiteThin (Decided E) ?_ her (finite_Iic n).powerset hi
  intro t U hu
  by_cases h : Reject E t U
  · exact ⟨U,Subset.rfl,hu,Or.inr h⟩
  unfold Reject at h
  push Not at h
  obtain ⟨V,hv,hvi,h⟩ := h
  exact ⟨V,hv,hvi,Or.inl h⟩

def bad (E : Set X) (D t : Set ℕ) :=
  {m ∈ D | cone (insert m t) (above D m) ⊆ E}

lemma finiteBad {D : Set ℕ} (ht : t.Finite) (hr : Reject E t A) :
    (A ∩ bad E D t).Finite := by
  classical
  by_contra h
  apply hr _ inter_subset_left h
  intro x hx
  have hn := ((inf x).sdiff ht).nonempty
  let m := Nat.find hn
  have hm : m ∈ points x \ t := Nat.find_spec hn
  have hm' := (hx.2 hm.1).resolve_left hm.2
  apply hm'.2.2
  refine ⟨insert_subset hm.1 hx.1,?_⟩
  intro i hi
  by_cases a : i ∈ insert m t
  · exact Or.inl a
  have b : i ∉ t := fun e => a (Or.inr e)
  exact Or.inr ⟨((hx.2 hi).resolve_left b).2.1,
    lt_of_le_of_ne (Nat.find_min' hn (show i ∈ points x \ t from ⟨hi,b⟩))
      (fun e => a (Or.inl e.symm))⟩

lemma avoidBad {D : Set ℕ} (hd : D.Infinite) (hs : s.Finite) (hr : Reject E s D) :
    ∃ B ⊆ D, B.Infinite ∧ (∀ m ∈ B, m ∉ bad E D s) ∧
      ∀ n ∈ B, ∀ t : Set ℕ, t ⊆ Iic n → Reject E t (above D n) →
        ∀ m ∈ above B n, m ∉ bad E D t := by
  let P := fun (n : ℕ) (t U : Set ℕ) =>
    Reject E t (above D n) → ∀ m ∈ U, m ∉ above D n ∩ bad E D t
  have step (n : ℕ) (T : Set ℕ) (hi : T.Infinite) :
      ∃ U ⊆ T, U.Infinite ∧ ∀ t ∈ 𝒫 (Iic n), P n t U := by
    let Q := fun t U => t ⊆ Iic n → P n t U
    have her : ∀ t T U, Q t T → U ⊆ T → U.Infinite → Q t U :=
      fun _ _ _ h sub _ ht r m hm => h ht r m (sub hm)
    have thin : ∀ t T, T.Infinite → ∃ U ⊆ T, U.Infinite ∧ Q t U := by
      intro t V hv
      by_cases h : t ⊆ Iic n ∧ Reject E t (above D n)
      · exact ⟨_,sdiff_subset,hv.sdiff (finiteBad (D := D) ((finite_Iic n).subset h.1) h.2),
          fun _ _ _ hm => hm.2⟩
      · exact ⟨V,Subset.rfl,hv,fun ht r => False.elim (h ⟨ht,r⟩)⟩
    obtain ⟨U,sub,hu,h⟩ := finiteThin Q thin her (finite_Iic n).powerset hi
    exact ⟨U,sub,hu,fun t ht => h t ht ht⟩
  obtain ⟨B,sub,hb,k⟩ := diagonal (fun n U => ∀ t ∈ 𝒫 (Iic n), P n t U) step
    (fun _ _ _ h sub _ t ht r m hm => h t ht r m (sub hm))
    (hd.sdiff (finiteBad (D := D) hs hr))
  exact ⟨B,sub.trans sdiff_subset,hb,fun m hm h => (sub hm).2 ⟨(sub hm).1,h⟩,
    fun n hn t ht r m hm h => k n hn t ht r m hm ⟨⟨(sub hm.1).1,hm.2⟩,h⟩⟩


lemma basicAt (h : IsOpen E) (hx : x ∈ E) :
    ∃ t A, Valid t A ∧ x ∈ cone t A ∧ cone t A ⊆ E := by
  obtain ⟨_,⟨t,A,ht,rfl⟩,a,b⟩ := basis.isOpen_iff.mp h x hx
  exact ⟨t,A,ht,a,b⟩

theorem open_ramsey (E : Set X) (ho : IsOpen E) : CompletelyRamsey E := by
  intro s A hv
  by_cases h : Reject E s A
  case neg =>
    unfold Reject at h
    push Not at h
    obtain ⟨B,a,b,c⟩ := h
    exact ⟨B,a,b,Or.inl c⟩
  obtain ⟨D,da,hd,dec⟩ := decisions E hv.2.1
  obtain ⟨B,bd,hb,start,step⟩ :=
    avoidBad hd hv.1 (show Reject E s D from fun U hu => h U (hu.trans da))
  refine ⟨B,bd.trans da,hb,Or.inr (Set.disjoint_left.mpr ?_)⟩
  intro x hx he
  have reject (m : ℕ) (hm : m ∈ B) (t : Set ℕ) (ht : t ⊆ Iic m)
      (good : m ∉ bad E D t) : Reject E (insert m t) (above D m) :=
    (dec m (bd hm) _ (insert_subset (mem_Iic.mpr le_rfl) ht)).resolve_left (fun e => good ⟨bd hm,e⟩)
  let p := fun k : ℕ => s ∪ (points x ∩ Iio k)
  have aux (k : ℕ) : ∀ m ∈ B, k ≤ m → Reject E (insert m (p k)) (above D m) := by
    induction k with
    | zero =>
      intro m hm _
      have e : p 0 = s := by simp [p]
      rw [e]
      exact reject m hm s (fun i hi => (hv.2.2 i hi m (da (bd hm))).le) (start m hm)
    | succ k ih =>
      intro m hm hkm
      by_cases hk : k ∈ points x \ s
      · have kb := (hx.2 hk.1).resolve_left hk.2
        have e : p (k+1) = insert k (p k) := by
          ext i
          simp only [p,mem_union,mem_inter_iff,mem_Iio,mem_insert_iff]
          grind
        have sub : insert k (p k) ⊆ Iic k :=
          insert_subset (mem_Iic.mpr le_rfl) (union_subset (fun i hi => (hv.2.2 i hi k (da (bd kb))).le)
            (fun _ hi => Nat.le_of_lt hi.2))
        rw [e]
        exact reject m hm _ (sub.trans (Iic_subset_Iic.mpr (Nat.le_of_succ_le hkm)))
          (step k kb _ sub (ih k kb le_rfl) m ⟨hm,hkm⟩)
      · have e : p (k+1) = p k := by
          ext i
          simp only [p,mem_union,mem_inter_iff,mem_Iio]
          grind
        rw [e]
        exact ih m hm (Nat.le_of_succ_le hkm)
  obtain ⟨t,U,v,hxt,sub⟩ := basicAt ho he
  obtain ⟨k,hk⟩ := v.1.bddAbove
  obtain ⟨m,hxm,lt⟩ := ((inf x).sdiff hv.1).exists_gt k
  have bm := (hx.2 hxm.1).resolve_left hxm.2
  have sm : s ⊆ cut x m := fun i hi => ⟨hx.1 hi,(hv.2.2 i hi _ (da (bd bm))).le⟩
  have e : insert m (p m) = cut x m := by
    ext i
    simp only [p,cut,mem_insert_iff,mem_union,mem_inter_iff,mem_Iio,mem_Iic]
    have a : i ∈ s → i ∈ points x ∧ i ≤ m := fun hi => sm hi
    grind
  apply aux m m bm le_rfl (above (points x) m) _ (infAbove (inf x) m)
  · rw [e]
    exact (subCut (fun i hi => le_trans (hk hi) lt.le) hxt).trans sub
  · intro i hi
    exact ⟨bd ((hx.2 hi.1).resolve_left fun a => (not_le.mpr hi.2) (sm a).2),hi.2⟩


lemma coneOpen (h : Valid s A) : IsOpen (cone s A) := basis.isOpen ⟨s,A,h,rfl⟩

theorem nowhere_iff (E : Set X) : IsNowhereDense E ↔ Avoidable E := by
  constructor
  · intro h s A v
    obtain ⟨B,sub,hb,k⟩ := open_ramsey _ (isClosed_closure (s := E)).isOpen_compl s A v
    refine ⟨B,sub,hb,?_⟩
    rcases k with k|k
    · exact disjoint_left.mpr fun _ hx he => k hx (subset_closure he)
    · have i : cone s B ⊆ interior (closure E) :=
        interior_maximal (fun _ hx => by
          by_contra he
          exact disjoint_left.mp k hx he) (coneOpen (v.thin sub hb))
      obtain ⟨x,hx⟩ := inhabitedCone (v.thin sub hb)
      exact False.elim (show x ∈ (∅ : Set X) from (show interior (closure E) = ∅ from h) ▸ i hx)
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨t,T,v,_,k⟩ := basicAt isOpen_interior hx
    obtain ⟨B,sub,hb,d⟩ := h t T v
    obtain ⟨y,hy⟩ := inhabitedCone (v.thin sub hb)
    have c : y ∈ closure E := interior_subset (k (monoCone t sub hy))
    obtain ⟨z,hz,he⟩ := mem_closure_iff.mp c _ (coneOpen (v.thin sub hb)) hy
    exact disjoint_left.mp d hz he

lemma fuse (F : ℕ → Set X) (hf : ∀ i, Avoidable (F i)) :
    Avoidable (⋃ i, F i) := by
  intro s A v
  let P := fun n T => ∀ i ∈ Iic n, ∀ t ∈ 𝒫 (Iic n), Disjoint (cone t T) (F i)
  have thin (n : ℕ) (T : Set ℕ) (hi : T.Infinite) :
      ∃ U ⊆ T, U.Infinite ∧ P n U := by
    let Q := fun (z : ℕ × Set ℕ) U => z.2 ⊆ Iic n → Disjoint (cone z.2 U) (F z.1)
    have one : ∀ z V, V.Infinite → ∃ U ⊆ V, U.Infinite ∧ Q z U := by
      rintro ⟨i,t⟩ V hv
      by_cases ht : t ⊆ Iic n
      · obtain ⟨U,hu,hui,d⟩ := hf i t (above V n)
          ⟨(finite_Iic n).subset ht,infAbove hv n,fun _ ha _ hb => lt_of_le_of_lt (ht ha) hb.2⟩
        exact ⟨U,fun _ a => (hu a).1,hui,fun _ => d⟩
      · exact ⟨V,Subset.rfl,hv,fun a => False.elim (ht a)⟩
    obtain ⟨U,sub,hu,k⟩ := finiteThin Q one
      (fun _ _ _ h sub _ ht => (h ht).mono_left (monoCone _ sub))
      ((finite_Iic n).prod (finite_Iic n).powerset) hi
    exact ⟨U,sub,hu,fun i a t b => k (i,t) ⟨a,b⟩ b⟩
  obtain ⟨B,sub,hb,k⟩ := diagonal P thin
    (fun _ _ _ h sub _ i a t b => (h i a t b).mono_left (monoCone _ sub)) v.2.1
  refine ⟨B,sub,hb,disjoint_left.mpr ?_⟩
  intro x hx he
  obtain ⟨i,hi⟩ := mem_iUnion.mp he
  obtain ⟨n,hn,lt⟩ := ((inf x).sdiff v.1).exists_gt i
  have nb := (hx.2 hn.1).resolve_left hn.2
  apply disjoint_left.mp (k n nb i lt.le (cut x n) inter_subset_right) _ hi
  refine ⟨inter_subset_left,?_⟩
  intro j hj
  rcases le_or_gt j n with a|a
  · exact Or.inl ⟨hj,a⟩
  · exact Or.inr ⟨(hx.2 hj).resolve_left (fun e => (v.2.2 j e n (sub nb)).asymm a),a⟩

theorem avoid_meagre (E : Set X) (h : IsMeagre E) : Avoidable E := by
  obtain ⟨S,hs,hc,rfl⟩ := (meagre_iff_countable_union E).mp h
  rcases S.eq_empty_or_nonempty with e|ne
  · rw [e,sUnion_empty]
    exact fun s A v => ⟨A,Subset.rfl,v.2.1,by simp⟩
  obtain ⟨F,rfl⟩ := hc.exists_eq_range ne
  rw [sUnion_range]
  exact fuse F fun i => (nowhere_iff _).mp (hs _ (mem_range_self i))

theorem open_nonmeagre (E : Set X) (ho : IsOpen E) (ne : E.Nonempty) : ¬ IsMeagre E := by
  intro h
  obtain ⟨x,hx⟩ := ne
  obtain ⟨s,A,v,_,k⟩ := basicAt ho hx
  obtain ⟨B,sub,hb,d⟩ := avoid_meagre E h s A v
  obtain ⟨y,hy⟩ := inhabitedCone (v.thin sub hb)
  exact disjoint_left.mp d hy (k (monoCone s sub hy))


theorem baire_ramsey (E : Set X) (h : BaireMeasurableSet E) : CompletelyRamsey E := by
  obtain ⟨O,ho,hm⟩ := (baire_iff_open_symmDiff E).mp h
  intro s A v
  obtain ⟨B,sub,hb,k⟩ := open_ramsey O ho s A v
  obtain ⟨C,cb,hc,d⟩ := avoid_meagre _ hm s B (v.thin sub hb)
  refine ⟨C,cb.trans sub,hc,?_⟩
  rcases k with k|k
  · left
    intro x hx
    by_contra he
    exact disjoint_left.mp d hx (Or.inr ⟨k (monoCone s cb hx),he⟩)
  · exact Or.inr (disjoint_left.mpr fun _ hx he => disjoint_left.mp d hx
      (Or.inl ⟨he,disjoint_left.mp k (monoCone s cb hx)⟩))

theorem contains_basic (E : Set X) (h : BaireMeasurableSet E) (ne : ¬ IsMeagre E) :
    ∃ U ∈ basics, U ⊆ E := by
  obtain ⟨O,ho,hm⟩ := (baire_iff_open_symmDiff E).mp h
  have no : O.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hm
    exact ne (hm.mono (fun _ hx => Or.inl ⟨hx,by simp⟩))
  obtain ⟨x,hx⟩ := no
  obtain ⟨s,A,v,_,k⟩ := basicAt ho hx
  obtain ⟨B,sub,hb,d⟩ := avoid_meagre _ hm s A v
  refine ⟨_,⟨s,B,v.thin sub hb,rfl⟩,?_⟩
  intro y hy
  by_contra he
  exact disjoint_left.mp d hy (Or.inr ⟨k (monoCone s sub hy),he⟩)

open FND05.SequenceTrees

def code (x : Cantor) (n : ℕ) := Encodable.encode (initial x n)

lemma sameLength {x y : Cantor} {n m : ℕ} (h : code x n = code y m) : n = m := by
  simpa [initial] using congrArg List.length
    (show initial x n = initial y m from Encodable.encode_injective h)

lemma validBranch (x : Cantor) : Valid ∅ (range (code x)) :=
  ⟨finite_empty,infinite_range_of_injective (fun _ _ e => sameLength e),by simp⟩

lemma branches : Pairwise (Function.onFun Disjoint (fun x : Cantor => cone ∅ (range (code x)))) := by
  intro x y hxy
  apply disjoint_left.mpr
  intro z hx hy
  apply hxy
  funext k
  obtain ⟨a,ha,h⟩ := (inf z).exists_notMem_finite ((finite_Iic k).image (code x))
  obtain ⟨n,hn⟩ := (hx.2 ha).resolve_left (by simp)
  obtain ⟨m,hm⟩ := (hy.2 ha).resolve_left (by simp)
  have e := sameLength (hn.trans hm.symm)
  subst m
  have hk : k < n := lt_of_not_ge (fun hkn => h ⟨n,hkn,hn⟩)
  have eq : initial x n = initial y n := Encodable.encode_injective (hn.trans hm.symm)
  simpa [initial,hk] using congrArg (fun l : List Bool => l[k]?) eq

theorem no_countable_base : ¬ SecondCountableTopology X := by
  intro h
  have : Countable Cantor := branches.countable_of_isOpen_disjoint
    (fun x => coneOpen (validBranch x)) (fun x => inhabitedCone (validBranch x))
  obtain ⟨f,hf⟩ := exists_surjective_nat Cantor
  obtain ⟨n,hn⟩ := hf (fun i => !(f i i))
  have e := congrFun hn n
  change f n n = !(f n n) at e
  cases a : f n n <;> simp [a] at e

end PC2D1.FND06.Ellentuck
