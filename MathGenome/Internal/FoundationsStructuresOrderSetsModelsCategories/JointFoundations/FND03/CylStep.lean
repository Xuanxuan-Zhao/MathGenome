import Mathlib.Tactic.FinCases
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Cells
import Mathlib.Topology.Order.DenselyOrdered
set_option linter.unusedSectionVars false

open FirstOrder Set WithBotTop
universe u v w
namespace JointFoundations.FND03
namespace Lift
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] {A : Set M}
  {m : ℕ} {Y : Set (Power M (m+1))}

def fib (Y : Set (Power M (m+1))) (x : Power M m) : Set M :=
  {z | Fin.snoc x z ∈ Y}

@[simp] lemma baseSnoc (x : Power M m) (y : M) : baseTuple (Fin.snoc x y) = x := by
  ext i
  simp [baseTuple]

lemma eta (t : Power M (m+1)) : Fin.snoc (baseTuple t) (t (Fin.last m)) = t :=
  Fin.snoc_init_self t

lemma pull {ι : Type} (h : A.Definable L Y) (p : Fin m → ι) (i : ι) :
    A.Definable L {t : ι → M | t i ∈ fib Y (t ∘ p)} := by
  convert h.preimage_comp (Fin.snoc p i) using 1
  ext t
  change Fin.snoc (t ∘ p) (t i) ∈ Y ↔ t ∘ Fin.snoc p i ∈ Y
  rw [Fin.comp_snoc]

lemma fiberDef (h : A.Definable L Y) (x : Power M m) :
    (univ : Set M).Definable₁ L (fib Y x) := by
  apply Set.Definable.preimage_map (F := fun t : Fin 1 → M => Fin.snoc x (t 0)) _
    (h.mono (subset_univ A))
  intro i
  cases i using Fin.lastCases with
  | last => simpa using (Set.DefinableFun.proj (L := L) (A := (univ : Set M)) (i := (0 : Fin 1)))
  | cast j => simpa using L.definableFun_const (Fin 1) (mem_univ (x j))

def proj (Y : Set (Power M (m+1))) := {x | (fib Y x).Nonempty}

lemma projDef (h : A.Definable L Y) : A.Definable L (proj Y) := by
  convert h.image_comp Fin.castSucc using 1
  ext x
  exact ⟨fun ⟨y, hy⟩ => ⟨_, hy, baseSnoc x y⟩, by
    rintro ⟨t, ht, rfl⟩
    exact ⟨t (Fin.last m), show Fin.snoc (baseTuple t) _ ∈ Y by rwa [eta]⟩⟩

variable [LinearOrder M]
lemma ltDef (ho : OrderedExpansion L M) {ι : Type} (i j : ι) :
    A.Definable L {t : ι → M | t i < t j} := by
  have h : A.Definable L {t : Fin 2 → M | t 0 < t 1} :=
    Set.Definable.mono ho.2.2.2.2 (empty_subset A)
  exact h.preimage_comp ![i,j]


variable [TopologicalSpace M] [OrderTopology M]

def liftOp (op : Set M → Set M) (Y : Set (Power M (m+1))) :=
  {t : Power M (m+1) | t (Fin.last m) ∈ op (fib Y (baseTuple t))}

@[simp] lemma fibOp (op : Set M → Set M) (x : Power M m) :
    fib (liftOp op Y) x = op (fib Y x) := by
  ext
  simp [fib, liftOp]

lemma closureDef (ho : OrderedExpansion L M) (h : A.Definable L Y) :
    A.Definable L (liftOp closure Y) := by
  obtain ⟨_, _, hl, hu, _⟩ := id ho
  let I := Fin (m+1) ⊕ Fin 2
  let l : I := .inr 0
  let r : I := .inr 1
  let z : I ⊕ Fin 1 := .inr 0
  have ht := ((ltDef (A := A) ho (Sum.inl l) z).inter
    ((ltDef ho z (Sum.inl r)).inter
    (pull h (fun i => Sum.inl (Sum.inl i.castSucc)) z))).exists_of_finite
  have hs := (((ltDef (A := A) ho l (.inl (Fin.last m))).inter
    (ltDef ho (.inl (Fin.last m)) r)).inter ht.compl).exists_of_finite.compl
  convert hs using 1
  ext t
  change t (Fin.last m) ∈ closure (fib Y (baseTuple t)) ↔
    ¬ ∃ u : Fin 2 → M, (u 0 < t (Fin.last m) ∧ t (Fin.last m) < u 1) ∧
      ¬ ∃ v : Fin 1 → M, u 0 < v 0 ∧ v 0 < u 1 ∧ v 0 ∈ fib Y (baseTuple t)
  constructor
  · rintro hc ⟨u, hu', hn⟩
    obtain ⟨y, ⟨hy,hy'⟩, hm⟩ := mem_closure_iff.mp hc (Ioo (u 0) (u 1)) isOpen_Ioo hu'
    exact hn ⟨fun _ => y, hy, hy', hm⟩
  · intro hn
    apply mem_closure_iff.mpr
    intro U hU hx
    obtain ⟨a,b,hab,hs'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
    by_contra he
    exact hn ⟨![a,b], hab, fun ⟨v,hv,hv',hm⟩ => he ⟨_, hs' ⟨hv,hv'⟩, hm⟩⟩

lemma frontierDef (ho : OrderedExpansion L M) (h : A.Definable L Y) :
    A.Definable L (liftOp frontier Y) := by
  convert (closureDef ho h).inter (closureDef ho h.compl) using 1
  ext t
  simp [liftOp, frontier_eq_closure_inter_closure, fib, compl_ofPred]

lemma frontierFin (ho : OMinimal L M) {U : Set M}
    (h : (univ : Set M).Definable₁ L U) : (frontier U).Finite := by
  obtain ⟨P,hf,hp,rfl⟩ := ho.2 _ _ h
  obtain ⟨_,hd,hl,hu,_⟩ := ho.1
  clear h
  induction P, hf using Set.Finite.induction_on with
  | empty => simp
  | @insert T P _ _ ih =>
    rw [sUnion_insert]
    refine Finite.subset (Finite.union ?_ (ih (fun U hu => hp U (mem_insert_of_mem _ hu))))
      ((frontier_union_subset T _).trans (union_subset_union inter_subset_left inter_subset_right))
    rcases hp T (mem_insert _ _) with ⟨a,rfl⟩ | ⟨a,b,hab,rfl⟩
    · exact (finite_singleton a).subset (frontier_subset_closure.trans
        isClosed_singleton.closure_eq.subset)
    have hb (x : M) : (⊥ : WithBotTop M) < coe x := bot_lt_iff_ne_bot.mpr (coe_ne_bot x)
    have ht (x : M) : coe x < (⊤ : WithBotTop M) := lt_top_iff_ne_top.mpr (coe_ne_top x)
    cases a using WithBotTop.rec <;> cases b using WithBotTop.rec <;>
      simp [openInterval, hb, ht, coe_lt_coe] at hab ⊢
    · apply (show ∀ a : M, (frontier (Iio a)).Finite by intro a; rw [frontier_Iio]; simp)
    · have H := frontier_Ioo hab
      exact ((finite_singleton _).insert _).subset H.subset
    · apply (show ∀ a : M, (frontier (Ioi a)).Finite by intro a; rw [frontier_Ioi]; simp)

lemma cross (ho : OMinimal L M) {U : Set M} (h : (univ : Set M).Definable₁ L U)
    {x y : M} (hxy : x < y) (hx : x ∈ U) (hy : y ∉ U) :
    ∃ z ∈ Icc x y, z ∈ frontier U := by
  obtain ⟨_,hd,hl,hu,_⟩ := ho.1
  let T := U ∩ Iic y
  have ht : (univ : Set M).Definable₁ L T := by
    have H : (univ : Set M).Definable L {v : Fin 1 → M | y < v 0} := by
      apply Set.Definable.preimage_map (F := fun t : Fin 1 → M => ![y,t 0]) _
        (ltDef ho.1 (0 : Fin 2) 1)
      intro i
      fin_cases i
      · exact L.definableFun_const _ (mem_univ y)
      · exact DefinableFun.proj L (i := (0 : Fin 1))
    unfold Set.Definable₁
    convert Set.Definable.inter h H.compl using 1
    ext
    simp [T, not_lt]
  obtain ⟨_,b,_,hb⟩ := noUnrealizedCuts ho ht
  have h1 := hb.1 (mem_image_of_mem coe (show x ∈ T from ⟨hx,hxy.le⟩))
  have h2 : b ≤ coe y := hb.2 (by rintro _ ⟨t,ht,rfl⟩; exact coe_le_coe.mpr ht.2)
  cases b using WithBotTop.rec with
  | bot => exact (coe_ne_bot x (le_bot_iff.mp h1)).elim
  | top => exact (coe_ne_top y (top_le_iff.mp h2)).elim
  | coe z =>
    have hz : IsLUB T z := by
      refine ⟨fun t ht => coe_le_coe.mp (hb.1 (mem_image_of_mem _ ht)), fun t ht =>
        coe_le_coe.mp (hb.2 ?_)⟩
      rintro _ ⟨s,hs,rfl⟩
      exact coe_le_coe.mpr (ht hs)
    refine ⟨z, ⟨coe_le_coe.mp h1,coe_le_coe.mp h2⟩, ?_⟩
    rw [frontier_eq_closure_inter_closure]
    refine ⟨closure_mono inter_subset_left (hz.mem_closure ⟨x,hx,hxy.le⟩), ?_⟩
    rcases (coe_le_coe.mp h2).eq_or_lt with rfl | hzy
    · exact subset_closure hy
    apply closure_mono (s := Ioo z y)
    · intro t ht hu
      exact ht.1.not_ge (hz.1 ⟨hu,ht.2.le⟩)
    rw [closure_Ioo hzy.ne]
    exact ⟨le_rfl,hzy.le⟩



def up (U : Set M) := {y | ∃ z ∈ U, z < y}
def down (U : Set M) := {y | ∃ z ∈ U, y < z}

lemma rays (ho : OrderedExpansion L M) (h : A.Definable L Y) :
    A.Definable L (liftOp up Y) ∧ A.Definable L (liftOp down Y) := by
  let i : Fin (m+1) ⊕ Fin 1 := .inl (Fin.last m)
  let j : Fin (m+1) ⊕ Fin 1 := .inr 0
  have H := pull h (fun k => Sum.inl k.castSucc) j
  constructor
  · convert (H.inter (ltDef ho j i)).exists_of_finite using 1
    ext t
    exact ⟨fun ⟨z,hz,he⟩ => ⟨fun _ => z,hz,he⟩,fun ⟨v,hv,he⟩ => ⟨v 0,hv,he⟩⟩
  · convert (H.inter (ltDef ho i j)).exists_of_finite using 1
    ext t
    exact ⟨fun ⟨z,hz,he⟩ => ⟨fun _ => z,hz,he⟩,fun ⟨v,hv,he⟩ => ⟨v 0,hv,he⟩⟩

lemma botCoe (y : M) : (⊥ : WithBotTop M) < coe y := bot_lt_iff_ne_bot.mpr (coe_ne_bot y)
lemma coeTop (y : M) : coe y < (⊤ : WithBotTop M) := lt_top_iff_ne_top.mpr (coe_ne_top y)

@[simp] lemma fibGraph (C : Set (Power M m)) (f : Power M m → M) (x : Power M m) (y : M) :
    y ∈ fib (scalarGraph C f) x ↔ x ∈ C ∧ y = f x := by
  simp [fib, scalarGraph]

lemma endDef (ho : OrderedExpansion L M) {C : Set (Power M m)} (hc : A.Definable L C)
    {a : Power M m → WithBotTop M} (ha : Endpoint L A C a) :
    A.Definable L {t : Power M (m+1) | baseTuple t ∈ C ∧ a (baseTuple t) < coe (t (Fin.last m))} ∧
    A.Definable L {t : Power M (m+1) | baseTuple t ∈ C ∧ coe (t (Fin.last m)) < a (baseTuple t)} := by
  have H : A.Definable L {t : Power M (m+1) | baseTuple t ∈ C} := hc.preimage_comp Fin.castSucc
  rcases ha with h|h|⟨f,hf,_,he⟩
  · constructor
    · convert H using 1
      ext t
      exact and_iff_left_of_imp fun ht => (h _ ht).symm ▸ botCoe _
    · convert (definable_empty (A := A) (L := L) (α := Fin (m+1))) using 1
      ext t
      exact iff_false_intro fun ⟨ht,hl⟩ => not_lt_bot ((h _ ht) ▸ hl)
  · constructor
    · convert (definable_empty (A := A) (L := L) (α := Fin (m+1))) using 1
      ext t
      exact iff_false_intro fun ⟨ht,hl⟩ => not_top_lt ((h _ ht) ▸ hl)
    · convert H using 1
      ext t
      exact and_iff_left_of_imp fun ht => (h _ ht).symm ▸ coeTop _
  · obtain ⟨hu,hd⟩ := rays ho hf
    constructor
    · convert hu using 1
      ext t
      by_cases ht : baseTuple t ∈ C <;> simp [liftOp,up,ht,he,coe_lt_coe]
    · convert hd using 1
      ext t
      by_cases ht : baseTuple t ∈ C <;> simp [liftOp,down,ht,he,coe_lt_coe]

lemma cellDef (ho : OrderedExpansion L M) {C : Set (Power M m)} {F} (h : Cell L A C F) :
    A.Definable L C := by
  induction h with
  | zero => exact definable_univ
  | graph _ _ hd _ => exact hd
  | band _ a b ha hb _ ih =>
    convert (endDef ho ih ha).1.inter (endDef ho ih hb).2 using 1
    ext t
    simp [strip,openInterval]
    tauto

lemma restrictGraph {D C : Set (Power M m)} {f : Power M m → M}
    (hf : DefScalar L A D f) (hc : A.Definable L C) (hs : C ⊆ D) : DefScalar L A C f := by
  unfold DefScalar at *
  convert hf.inter (hc.preimage_comp Fin.castSucc) using 1
  ext t
  exact ⟨fun ⟨ht,he⟩ => ⟨⟨hs ht,he⟩,ht⟩,fun ⟨⟨_,he⟩,ht⟩ => ⟨ht,he⟩⟩


/-- A test is a finite list of definable sets and partial scalar functions.
Any cell respecting these tests satisfies the property. -/
def Refine (L : Language.{u,v}) {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] (A : Set M) {m : ℕ} (p : Set (Power M m) → Prop) :=
  ∃ (S : Set (Set (Power M m))) (G : Set (Set (Power M m) × (Power M m → M))),
    S.Finite ∧ G.Finite ∧ (∀ D ∈ S, A.Definable L D) ∧
    (∀ g ∈ G, DefScalar L A g.1 g.2) ∧
    ∀ C, (∀ D ∈ S, ∀ x ∈ C, ∀ y ∈ C, x ∈ D → y ∈ D) →
      (∀ g ∈ G, C ⊆ g.1 → ContinuousOn g.2 C) → p C

variable {p q : Set (Power M m) → Prop}

lemma Refine.mono (hp : Refine L A p) (h : ∀ C, p C → q C) : Refine L A q := by
  obtain ⟨S,G,a,b,c,d,e⟩ := hp
  exact ⟨S,G,a,b,c,d,fun C i j => h C (e C i j)⟩

lemma Refine.and (hp : Refine L A p) (hq : Refine L A q) :
    Refine L A (fun C => p C ∧ q C) := by
  obtain ⟨S,G,a,b,c,d,e⟩ := hp
  obtain ⟨T,H,f,g,h,i,j⟩ := hq
  exact ⟨S ∪ T,G ∪ H,a.union f,b.union g,
    fun D hd => hd.elim (c D) (h D),fun u hu => hu.elim (d u) (i u),
    fun C l r => ⟨e C (fun D z => l D (.inl z)) (fun u z => r u (.inl z)),
      j C (fun D z => l D (.inr z)) (fun u z => r u (.inr z))⟩⟩

lemma trivialRef (h : ∀ C, p C) : Refine L A p :=
  ⟨∅,∅,finite_empty,finite_empty,by simp,by simp,fun C _ _ => h C⟩

lemma allRef {ι : Type*} {s : Set ι} (hs : s.Finite) (r : ι → Set (Power M m) → Prop)
    (h : ∀ i ∈ s, Refine L A (r i)) : Refine L A (fun C => ∀ i ∈ s, r i C) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact trivialRef (by simp)
  | @insert i s _ _ ih =>
    apply ((h i (mem_insert _ _)).and (ih (fun j hj => h j (mem_insert_of_mem _ hj)))).mono
    simp

lemma setRef {D : Set (Power M m)} (h : A.Definable L D) :
    Refine L A (fun C => ∀ x ∈ C, ∀ y ∈ C, x ∈ D → y ∈ D) :=
  ⟨{D},∅,finite_singleton _,finite_empty,by simpa,by simp,fun _ l _ => l D rfl⟩

lemma graphRef {D : Set (Power M m)} {f : Power M m → M} (h : DefScalar L A D f) :
    Refine L A (fun C => C ⊆ D → ContinuousOn f C) :=
  ⟨∅,{(D,f)},finite_empty,finite_singleton _,by simp,by simpa,fun _ _ r => r _ rfl⟩

def MonoOnSet {α : Type*} (U V : Set α) := ∀ x ∈ U, ∀ y ∈ U, x ∈ V → y ∈ V

lemma compatMono {α : Type*} {P : Set (Set α)} (hd : P.PairwiseDisjoint id)
    {C D : Set α} (hc : C ∈ P) (h : ∃ Q ⊆ P, D = ⋃₀ Q) : MonoOnSet C D := by
  obtain ⟨Q,hq,rfl⟩ := h
  intro x hx y hy h
  obtain ⟨E,he,hx'⟩ := mem_sUnion.mp h
  have heq := hd.elim hc (hq he) (fun h => disjoint_left.mp h hx hx')
  exact mem_sUnion.mpr ⟨E,he,heq ▸ hy⟩

lemma part {P : Set (Set (Power M m))} (h : Cylindrical L A P) : PartitionByCells L A P := by
  cases m <;> rw [Cylindrical] at h
  · exact h
  · exact h.1

lemma Refine.realize (h : Refine L A p) (hd : decompositionAt L A m) :
    ∃ P, Cylindrical L A P ∧ ∀ C ∈ P, p C := by
  obtain ⟨S,G,a,b,c,d,e⟩ := h
  obtain ⟨P,hp,hs,hg⟩ := hd S G a b c d
  exact ⟨P,hp,fun C hc => e C (fun D hD => compatMono (part hp).2.2.1 hc (hs D hD))
    (fun g hG => (hg g hG).2 C hc)⟩


variable {S : Set (Set (Power M (m+1)))} {B R T : Set (Power M (m+1))}
    {C : Set (Power M m)}

def ColorTest (S : Set (Set (Power M (m+1)))) (T : Set (Power M (m+1)))
    (C : Set (Power M m)) :=
  ∀ D ∈ S, MonoOnSet C (proj (T ∩ D))

lemma colorRef (hs : S.Finite) (hd : ∀ D ∈ S, A.Definable L D) (ht : A.Definable L T) :
    Refine L A (ColorTest S T) :=
  allRef hs (fun D C => MonoOnSet C (proj (T ∩ D)))
    (fun D hD => setRef (projDef (ht.inter (hd D hD))))

lemma memFib (t : Power M (m+1)) : t (Fin.last m) ∈ fib T (baseTuple t) ↔ t ∈ T := by
  change Fin.snoc _ _ ∈ T ↔ _
  rw [eta]

lemma color (hc : ColorTest S T C)
    (hm : ∀ x ∈ C, ∀ D ∈ S, MonoOnSet (fib T x) (fib D x)) :
    ∀ D ∈ S, MonoOnSet {t | baseTuple t ∈ C ∧ t ∈ T} D := by
  intro D hd t ht u hu h
  have h' := hc D hd _ ht.1 _ hu.1 ⟨t (Fin.last m), (memFib t).mpr ht.2, (memFib t).mpr h⟩
  obtain ⟨z,hz,hz'⟩ := h'
  exact (memFib u).mp (hm _ hu.1 D hd z hz _ ((memFib u).mpr hu.2) hz')

def Tiles (L : Language.{u,v}) {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M] (A : Set M) {m : ℕ}
    (S : Set (Set (Power M (m+1)))) (C : Set (Power M m)) (T : Set (Power M (m+1))) :=
  ∃ P : Set (Set (Power M (m+1))), P.Finite ∧
    (∀ U ∈ P, baseTuple '' U = C ∧ (∃ F, Cell L A U F) ∧ ∀ D ∈ S, MonoOnSet U D) ∧
    (∀ t, t ∈ ⋃₀ P ↔ baseTuple t ∈ C ∧ t ∈ T) ∧
    ∀ U ∈ P, ∀ V ∈ P, ∀ t ∈ U, t ∈ V → U = V

lemma Tiles.join (hr : Tiles L A S C R) (ht : Tiles L A S C T)
    (he : ∀ t, baseTuple t ∈ C → (t ∈ B ↔ t ∈ R ∨ t ∈ T))
    (hn : ∀ t, baseTuple t ∈ C → t ∈ R → t ∈ T → False) : Tiles L A S C B := by
  obtain ⟨P,hp,hP,cp,up⟩ := hr
  obtain ⟨Q,hq,hQ,cq,uq⟩ := ht
  refine ⟨P ∪ Q,hp.union hq,fun U hu => hu.elim (hP U) (hQ U),?_,?_⟩
  · intro t
    rw [sUnion_union,mem_union,cp,cq]
    by_cases h : baseTuple t ∈ C
    · simp [h,he t h]
    · simp [h]
  · have sep : ∀ U ∈ P, ∀ V ∈ Q, ∀ t ∈ U, t ∈ V → False := by
      intro U hu V hv t tu tv
      obtain ⟨hc,h⟩ := (cp t).mp (mem_sUnion.mpr ⟨U,hu,tu⟩)
      exact hn t hc h ((cq t).mp (mem_sUnion.mpr ⟨V,hv,tv⟩)).2
    rintro U (hu|hu) V (hv|hv) t tu tv
    · exact up U hu V hv t tu tv
    · exact (sep U hu V hv t tu tv).elim
    · exact (sep V hv U hu t tv tu).elim
    · exact uq U hu V hv t tu tv

lemma oneTile (hc : ColorTest S T C)
    (hm : ∀ x ∈ C, ∀ D ∈ S, MonoOnSet (fib T x) (fib D x))
    (hne : ∀ x ∈ C, (fib T x).Nonempty)
    {F} (h : Cell L A {t | baseTuple t ∈ C ∧ t ∈ T} F) : Tiles L A S C T := by
  let U := {t | baseTuple t ∈ C ∧ t ∈ T}
  refine ⟨{U},finite_singleton _,?_,by rw [sUnion_singleton]; exact fun _ => Iff.rfl,?_⟩
  · rintro _ (rfl : _ = U)
    refine ⟨Subset.antisymm (image_subset_iff.mpr fun t ht => ht.1) ?_,⟨_,h⟩,color hc hm⟩
    intro x hx
    obtain ⟨z,hz⟩ := hne x hx
    exact ⟨Fin.snoc x z,⟨by rwa [baseSnoc],hz⟩,baseSnoc x z⟩
  · intro U hU V hV _ _ _
    exact (mem_singleton_iff.mp hU).trans (mem_singleton_iff.mp hV).symm

def Includes (S : Set (Set (Power M (m+1)))) (B : Set (Power M (m+1))) :=
  ∀ x : Power M m, ∀ D ∈ S, frontier (fib D x) ⊆ fib B x

lemma gapMono (ho : OMinimal L M) (hd : ∀ D ∈ S, A.Definable L D)
    (hb : Includes S B) (x : Power M m) {a b : WithBotTop M}
    (he : fib T x = openInterval a b) (hn : ∀ z ∈ fib T x, z ∉ fib B x) :
    ∀ D ∈ S, MonoOnSet (fib T x) (fib D x) := by
  intro D hD y hy z hz hyD
  by_contra hzD
  have hd' := fiberDef (hd D hD) x
  have aux : ∀ u ∈ fib T x, ∀ v ∈ fib T x, ∀ t ∈ Icc u v, t ∉ frontier (fib D x) := by
    intro u hu v hv t ht h
    apply hn t _ (hb x D hD h)
    rw [he] at hu hv ⊢
    exact ⟨hu.1.trans_le (coe_le_coe.mpr ht.1),lt_of_le_of_lt (coe_le_coe.mpr ht.2) hv.2⟩
  rcases lt_trichotomy y z with h|rfl|h
  · obtain ⟨t,ht,hm⟩ := cross ho hd' h hyD hzD
    exact aux y hy z hz t ht hm
  · exact hzD hyD
  · have hdc : (univ : Set M).Definable₁ L (fib D x)ᶜ := Set.Definable.compl hd'
    obtain ⟨t,ht,hm⟩ := cross ho hdc h hzD (not_not.mpr hyD)
    rw [frontier_compl] at hm
    exact aux z hz y hy t ht hm


lemma bandTile (ho : OMinimal L M) (hd : ∀ D ∈ S, A.Definable L D)
    (hb : Includes S B) {F} (hc : Cell L A C F) (ht : ColorTest S T C)
    {a b : Power M m → WithBotTop M} (ha : Endpoint L A C a) (hb' : Endpoint L A C b)
    (hab : ∀ x ∈ C, a x < b x)
    (he : ∀ x ∈ C, fib T x = openInterval (a x) (b x))
    (hn : ∀ x ∈ C, ∀ z ∈ fib T x, z ∉ fib B x) : Tiles L A S C T := by
  refine oneTile ht (fun x hx => gapMono ho hd hb x (he x hx) (hn x hx)) ?_
    (F := insert (Fin.last m) (Fin.castSucc '' F)) ?_
  · intro x hx
    obtain ⟨hne,hd',hl,hu,_⟩ := ho.1
    rw [he x hx]
    obtain ⟨t,ht⟩ := nonempty_Ioo.mpr (hab x hx)
    rw [← image_openInterval] at ht
    obtain ⟨z,hz,_⟩ := ht
    exact ⟨z,hz⟩
  · convert Cell.band hc a b ha hb' hab using 1
    ext t
    exact and_congr_right fun h => (memFib t).symm.trans (by rw [he _ h])

lemma graphTile {F} (hc : Cell L A C F) (ht : ColorTest S T C)
    {f : Power M m → M} (hf : DefScalar L A C f) (hcont : ContinuousOn f C)
    (he : ∀ x ∈ C, ∀ z, z ∈ fib T x ↔ z = f x) : Tiles L A S C T := by
  refine oneTile ht ?_ (fun x hx => ⟨_, (he x hx _).mpr rfl⟩)
    (F := Fin.castSucc '' F) ?_
  · intro x hx D _ y hy z hz
    rw [(he x hx y).mp hy,(he x hx z).mp hz]
    exact id
  · convert Cell.graph hc f hf hcont using 1
    ext t
    exact and_congr_right fun h => (memFib t).symm.trans (he _ h _)

def first (Y : Set (Power M (m+1))) := Y \ liftOp up Y

lemma firstIff (x : Power M m) (y : M) :
    y ∈ fib (first Y) x ↔ IsLeast (fib Y x) y := by
  change y ∈ fib Y x ∧ y ∉ fib (liftOp up Y) x ↔ _
  rw [fibOp]
  simp [up,IsLeast,lowerBounds]

lemma firstGraph [Nonempty M] (ho : OrderedExpansion L M) (hd : A.Definable L Y)
    (hf : ∀ x, (fib Y x).Finite) :
    ∃ f : Power M m → M, DefScalar L A (proj Y) f ∧
      ∀ x ∈ proj Y, IsLeast (fib Y x) (f x) := by
  classical
  have h : ∀ x, ∃ y, x ∈ proj Y → IsLeast (fib Y x) y := by
    intro x
    by_cases hx : x ∈ proj Y
    · obtain ⟨y,hy,hm⟩ := exists_min_image _ id (hf x) hx
      exact ⟨y,fun _ => ⟨hy,fun z hz => hm z hz⟩⟩
    · exact ⟨Classical.arbitrary M,fun h => (hx h).elim⟩
  choose f h using h
  refine ⟨f,?_,h⟩
  have he : scalarGraph (proj Y) f = first Y := by
    ext t
    rw [← memFib,← memFib (T := first Y),fibGraph,firstIff]
    constructor
    · rintro ⟨hx,he⟩
      rw [he]
      exact h _ hx
    · intro hl
      have hx : baseTuple t ∈ proj Y := ⟨_,hl.1⟩
      exact ⟨hx,hl.unique (h _ hx)⟩
  unfold DefScalar
  rw [he]
  exact hd.sdiff (rays ho hd).1

def Tail (L : Language.{u,v}) {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] (A : Set M) {m : ℕ} (C : Set (Power M m))
    (R : Set (Power M (m+1))) :=
  ∃ a, Endpoint L A C a ∧ (∀ x ∈ C, a x < ⊤) ∧
    ∀ x ∈ C, ∀ z, z ∈ fib R x ↔ a x < coe z

def BoundedOn (C : Set (Power M m)) (Y : Set (Power M (m+1))) (n : ℕ) :=
  ∀ x ∈ C, (fib Y x).ncard < n


def Stack (L : Language.{u,v}) {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M] (A : Set M) {m : ℕ}
    (S : Set (Set (Power M (m+1)))) (B R : Set (Power M (m+1))) (n : ℕ)
    (C : Set (Power M m)) :=
  (∃ F, Cell L A C F) → Tail L A C R → BoundedOn C (B ∩ R) n → Tiles L A S C R

lemma terminal (ho : OMinimal L M) (hd : ∀ D ∈ S, A.Definable L D)
    (hb : Includes S B) (hc : ∃ F, Cell L A C F) (ht : Tail L A C R)
    (hr : ColorTest S R C) (hn : ∀ x ∈ C, x ∉ proj (B ∩ R)) :
    Tiles L A S C R := by
  obtain ⟨F,hc⟩ := hc
  obtain ⟨a,ha,hat,he⟩ := ht
  refine bandTile ho hd hb hc hr ha (b := fun _ => ⊤) (.inr (.inl (fun _ _ => rfl))) hat ?_ ?_
  · intro x hx
    ext z
    exact (he x hx z).trans (and_iff_left (coeTop z)).symm
  · exact fun x hx z hz h => hn x hx ⟨z,h,hz⟩

set_option maxHeartbeats 800000 in
lemma stackRef (ho : OMinimal L M) (hs : S.Finite) (hd : ∀ D ∈ S, A.Definable L D)
    (hb : Includes S B) (db : A.Definable L B) (fb : ∀ x, (fib B x).Finite)
    (n : ℕ) (dr : A.Definable L R) : Refine L A (Stack L A S B R n) := by
  induction n generalizing R with
  | zero =>
    apply (colorRef hs hd dr).mono
    intro C hr hc ht hn
    apply terminal ho hd hb hc ht hr
    intro x hx _
    exact Nat.not_lt_zero _ (hn x hx)
  | succ n ih =>
    have : Nonempty M := ho.1.1
    let Y := B ∩ R
    have dy : A.Definable L Y := db.inter dr
    have fy : ∀ x, (fib Y x).Finite :=
      fun x => (fb x).subset fun _ h => h.1
    obtain ⟨f,df,hf⟩ := firstGraph ho.1 dy fy
    let G := first Y
    let H := liftOp up G
    let W := R ∩ liftOp down G
    have dg : A.Definable L G := dy.sdiff (rays ho.1 dy).1
    have dh : A.Definable L H := (rays ho.1 dg).1
    have dw : A.Definable L W := dr.inter (rays ho.1 dg).2
    apply ((setRef (projDef dy)).and ((graphRef df).and ((colorRef hs hd dr).and
      ((colorRef hs hd dg).and ((colorRef hs hd dw).and (ih dh)))))).mono
    rintro C ⟨test,cont,cr,cg,cw,recH⟩ hc ht hn
    by_cases hex : ∃ x ∈ C, x ∈ proj Y
    case neg =>
      exact terminal ho hd hb hc ht cr (fun x hx h => hex ⟨x,hx,h⟩)
    obtain ⟨x,hx,hxy⟩ := hex
    have sub : C ⊆ proj Y := fun y hy => test x hx y hy hxy
    obtain ⟨F,hc⟩ := hc
    obtain ⟨a,ha,_,he⟩ := ht
    have d := restrictGraph df (cellDef ho.1 hc) sub
    have c := cont sub
    have ep : Endpoint L A C (fun y => coe (f y)) :=
      .inr (.inr ⟨f,d,c,fun _ _ => rfl⟩)
    have minY := fun y hy => hf y (sub hy)
    have af : ∀ y ∈ C, a y < coe (f y) :=
      fun y hy => (he y hy _).mp (minY y hy).1.2
    have g : ∀ y ∈ C, ∀ z, z ∈ fib G y ↔ z = f y := by
      intro y hy z
      rw [firstIff]
      exact ⟨fun h => h.unique (minY y hy),fun h => h.symm ▸ minY y hy⟩
    have high : ∀ y ∈ C, ∀ z, z ∈ fib H y ↔ f y < z := by
      intro y hy z
      dsimp [H]
      rw [fibOp]
      simp [up,g y hy]
    have low : ∀ y ∈ C, ∀ z, z ∈ fib W y ↔ a y < coe z ∧ z < f y := by
      intro y hy z
      change z ∈ fib R y ∧ z ∈ fib (liftOp down G) y ↔ _
      rw [he y hy, fibOp]
      simp [down,g y hy]
    have tw : Tiles L A S C W := by
      refine bandTile ho hd hb hc cw ha ep af ?_ ?_
      · intro y hy
        ext z
        exact (low y hy z).trans (and_congr_right fun _ => coe_lt_coe.symm)
      · intro y hy z hz h
        exact ((low y hy z).mp hz).2.not_ge ((minY y hy).2 ⟨h,hz.1⟩)
    have tg := graphTile hc cg d c g
    have th : Tiles L A S C H := by
      apply recH ⟨F,hc⟩ ⟨_,ep,fun _ _ => coeTop _,fun y hy z => (high y hy z).trans coe_lt_coe.symm⟩
      intro y hy
      have ss : fib (B ∩ H) y ⊂ fib Y y := by
        constructor
        · intro z hz
          exact ⟨hz.1,(he y hy z).mpr ((af y hy).trans
            (coe_lt_coe.mpr ((high y hy z).mp hz.2)))⟩
        · intro le
          exact (lt_irrefl _) ((high y hy _).mp (le (minY y hy).1).2)
      exact Nat.lt_of_lt_of_le (ncard_lt_ncard ss (fy y)) (Nat.le_of_lt_succ (hn y hy))
    have tgH : Tiles L A S C (G ∪ H) :=
      tg.join th (fun _ _ => Iff.rfl) (by
        intro t ht h1 h2
        have eq := (g _ ht _).mp ((memFib t).mpr h1)
        exact ((high _ ht _).mp ((memFib t).mpr h2)).ne eq.symm)
    apply tw.join tgH
    · intro t ht
      rw [mem_union,← memFib,← memFib (T := W),← memFib (T := G),← memFib (T := H),
        he _ ht, low _ ht, g _ ht, high _ ht]
      constructor
      · intro h
        rcases lt_trichotomy (t (Fin.last m)) (f (baseTuple t)) with l|e|r
        · exact .inl ⟨h,l⟩
        · exact .inr (.inl e)
        · exact .inr (.inr r)
      · rintro (h|e|r)
        · exact h.1
        · rw [e]
          exact af _ ht
        · exact (af _ ht).trans (coe_lt_coe.mpr r)
    · intro t ht hw h
      have l := ((low _ ht _).mp ((memFib t).mpr hw)).2
      rcases h with h|h
      · exact l.ne ((g _ ht _).mp ((memFib t).mpr h))
      · exact l.asymm ((high _ ht _).mp ((memFib t).mpr h))


lemma cellNonempty (ho : OrderedExpansion L M) {F} (hc : Cell L A C F) : C.Nonempty := by
  obtain ⟨hne,hd,hl,hu,_⟩ := ho
  induction hc with
  | zero => exact univ_nonempty
  | graph _ f _ _ ih =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨Fin.snoc x (f x), (fibGraph _ _ _ _).mpr ⟨hx,rfl⟩⟩
  | band _ a b _ _ hab ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨z,hz⟩ := nonempty_Ioo.mpr (hab x hx)
    rw [← image_openInterval] at hz
    obtain ⟨y,hy,_⟩ := hz
    exact ⟨Fin.snoc x y,by simpa [strip] using And.intro hx hy⟩

lemma assemble (ho : OrderedExpansion L M) {P : Set (Set (Power M m))}
    (hp : Cylindrical L A P) (h : ∀ C ∈ P, Tiles L A S C univ) :
    ∃ Q, Cylindrical L A Q ∧ ∀ D ∈ S, Compatible Q D := by
  classical
  obtain ⟨pf,pc,pd,pe⟩ := part hp
  unfold Tiles at h
  choose! q hq using h
  let Q := ⋃ C ∈ P, q C
  have memQ : ∀ U, U ∈ Q ↔ ∃ C ∈ P, U ∈ q C := by simp [Q]
  have cover : ⋃₀ Q = univ := by
    refine eq_univ_of_forall fun t => ?_
    have ht : baseTuple t ∈ ⋃₀ P := pc.symm ▸ mem_univ _
    obtain ⟨C,hc,hx⟩ := mem_sUnion.mp ht
    obtain ⟨U,hu,ht⟩ := mem_sUnion.mp (((hq C hc).2.2.1 t).mpr ⟨hx,mem_univ _⟩)
    exact mem_sUnion.mpr ⟨U,(memQ U).mpr ⟨C,hc,hu⟩,ht⟩
  have pr : (fun U => baseTuple '' U) '' Q = P := by
    ext C
    constructor
    · rintro ⟨U,hu,rfl⟩
      obtain ⟨V,hv,h⟩ := (memQ U).mp hu
      change baseTuple '' U ∈ P
      rwa [((hq V hv).2.1 U h).1]
    · intro hc
      obtain ⟨F,hf⟩ := pe C hc
      obtain ⟨x,hx⟩ := cellNonempty ho hf
      obtain ⟨z⟩ := ho.1
      obtain ⟨U,hu,_⟩ := mem_sUnion.mp (((hq C hc).2.2.1 (Fin.snoc x z)).mpr
        ⟨by rwa [baseSnoc],mem_univ _⟩)
      exact ⟨U,(memQ U).mpr ⟨C,hc,hu⟩,((hq C hc).2.1 U hu).1⟩
  refine ⟨Q,?_,?_⟩
  · rw [Cylindrical,pr]
    refine ⟨⟨pf.biUnion (fun C hc => (hq C hc).1),cover,?_,?_⟩,hp⟩
    · intro U hu V hv hne
      obtain ⟨C,hc,hU⟩ := (memQ U).mp hu
      obtain ⟨D,hd,hV⟩ := (memQ V).mp hv
      apply disjoint_left.mpr
      intro t ht ht'
      have hc' := (((hq C hc).2.2.1 t).mp (mem_sUnion.mpr ⟨U,hU,ht⟩)).1
      have hd' := (((hq D hd).2.2.1 t).mp (mem_sUnion.mpr ⟨V,hV,ht'⟩)).1
      have e := pd.elim hc hd (fun he => disjoint_left.mp he hc' hd')
      subst D
      exact hne ((hq C hc).2.2.2 U hU V hV t ht ht')
    · intro U hu
      obtain ⟨C,hc,hU⟩ := (memQ U).mp hu
      exact ((hq C hc).2.1 U hU).2.1
  · intro D hd
    refine ⟨{U ∈ Q | U ⊆ D},fun _ h => h.1,Subset.antisymm ?_ (sUnion_subset fun _ h => h.2)⟩
    intro t ht
    obtain ⟨U,hu,ht'⟩ := mem_sUnion.mp (show t ∈ ⋃₀ Q by rw [cover]; trivial)
    obtain ⟨C,hc,hU⟩ := (memQ U).mp hu
    have hm := ((hq C hc).2.1 U hU).2.2 D hd
    exact mem_sUnion.mpr ⟨U,⟨hu,fun y hy => hm t ht' y hy ht⟩,ht'⟩

end Lift
open Lift

theorem cylindricalStep {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M] {A : Set M} {m : ℕ}
    (ho : OMinimal L M) (hd : decompositionAt L A m) (hu : uniformFinitenessAt L A m)
    (S : Set (Set (Power M (m+1)))) (hs : S.Finite) (ds : ∀ D ∈ S, A.Definable L D) :
    ∃ P, Cylindrical L A P ∧ ∀ D ∈ S, Compatible P D := by
  have : Finite S := hs
  let B := ⋃ D : S, liftOp frontier D.val
  have db : A.Definable L B :=
    definable_iUnion_of_finite fun D => frontierDef ho.1 (ds D.val D.property)
  have hb : Includes S B := by
    intro x D hD y hy
    apply mem_iUnion.mpr
    exact ⟨⟨D,hD⟩,show y ∈ fib (liftOp frontier D) x by rwa [fibOp]⟩
  have fb : ∀ x, (fib B x).Finite := by
    intro x
    apply (finite_iUnion (fun D : S => frontierFin ho (fiberDef (ds D.val D.property) x))).subset
    intro y hy
    obtain ⟨D,hD⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨D,by rw [← fibOp (Y := D.val) frontier x]; exact hD⟩
  obtain ⟨N,hN⟩ := hu B db
  obtain ⟨P,hp,h⟩ := (stackRef ho hs ds hb db fb (N+1) (R := univ) definable_univ).realize hd
  apply assemble ho.1 hp
  intro C hc
  have : Nonempty M := ho.1.1
  apply h C hc ((part hp).2.2.2 C hc)
  · exact ⟨fun _ => ⊥,.inl (fun _ _ => rfl),fun _ _ => bot_lt_top,
      fun _ _ z => iff_of_true (mem_univ _) (botCoe z)⟩
  · intro x _
    rw [inter_univ]
    exact Nat.lt_succ_of_le (hN x (fb x))

end JointFoundations.FND03

