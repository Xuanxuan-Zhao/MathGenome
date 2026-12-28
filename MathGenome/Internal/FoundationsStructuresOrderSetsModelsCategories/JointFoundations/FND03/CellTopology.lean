import Mathlib.Tactic.FinCases
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Cells
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.CellTopology
import Mathlib.Topology.LocallyClosed

open FirstOrder Set Topology Filter
universe u v w
namespace JointFoundations.FND03
variable {L : Language.{u,v}} {M : Type w} [L.Structure M]
  {A : Set M} {n : ℕ} {C : Set (Power M n)} {F : Set (Fin n)}

private def add (x : Power M n) (y : M) : Power M (n+1) := Fin.snoc x y

@[simp] private lemma add_base (x : Power M n) (y : M) : baseTuple (add x y) = x := by
  funext i
  exact Fin.snoc_castSucc (α := fun _ => M) y x i

@[simp] private lemma add_last (x : Power M n) (y : M) : add x y (Fin.last n) = y :=
  Fin.snoc_last (α := fun _ => M) y x

@[simp] private lemma add_self (x : Power M (n+1)) :
    add (baseTuple x) (x (Fin.last n)) = x := Fin.snoc_init_self x

variable [TopologicalSpace M]
private lemma add_cont {X : Type*} [TopologicalSpace X] {s : Set X}
    {f : X → Power M n} {g : X → M} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => add (f x) (g x)) s := by
  rw [continuousOn_pi]
  intro i
  cases i using Fin.lastCases with
  | last => simpa using hg
  | cast i => simpa [add] using (continuousOn_pi.mp hf i)

private lemma base_cont : Continuous (baseTuple : Power M (n+1) → Power M n) :=
  continuous_pi fun i => continuous_apply i.castSucc

omit [TopologicalSpace M] in
private lemma cmpDef (f : Power M n → M) (hf : DefScalar L A C f)
    (R : M → M → Prop) (hR : A.Definable L {x : Power M 2 | R (x 0) (x 1)}) :
    A.Definable L {z : Power M (n+1) | baseTuple z ∈ C ∧ R (f (baseTuple z)) (z (Fin.last n))} := by
  let i := add (fun j : Fin n => j.castSucc.castSucc) (Fin.last (n+1))
  let j : Fin 2 → Fin (n+2) := ![Fin.last (n+1), (Fin.last n).castSucc]
  unfold DefScalar at hf
  have h := ((hf.preimage_comp i).inter (hR.preimage_comp j)).image_comp Fin.castSucc
  have e (z : Power M (n+2)) : baseTuple (z ∘ i) = baseTuple (baseTuple z) := by
    funext k
    simp [baseTuple, i, add]
  convert h using 1
  ext z
  constructor
  · rintro ⟨hz,hr⟩
    let w := add z (f (baseTuple z))
    refine ⟨w, ⟨?_,?_⟩, add_base _ _⟩
    · change baseTuple (w ∘ i) ∈ C ∧ w (i (Fin.last n)) = f (baseTuple (w ∘ i))
      rw [e, show i (Fin.last n) = Fin.last (n+1) from add_last _ _]
      simp [w,hz]
    · change R (w (Fin.last (n+1))) (baseTuple w (Fin.last n))
      simpa [w] using hr
  · rintro ⟨w, ⟨hw,hr⟩,rfl⟩
    change baseTuple (w ∘ i) ∈ C ∧ w (i (Fin.last n)) = f (baseTuple (w ∘ i)) at hw
    rw [e, show i (Fin.last n) = _ from add_last _ _] at hw
    change R (w (Fin.last (n+1))) (baseTuple w (Fin.last n)) at hr
    rw [hw.2] at hr
    exact ⟨hw.1,hr⟩

variable [LinearOrder M] [OrderTopology M]
omit [TopologicalSpace M] [OrderTopology M] in
private lemma low (x : M) : (⊥ : WithBotTop M) < WithBotTop.coe x :=
  bot_lt_iff_ne_bot.mpr (WithBotTop.coe_ne_bot x)
omit [TopologicalSpace M] [OrderTopology M] in
private lemma high (x : M) : WithBotTop.coe x < (⊤ : WithBotTop M) :=
  lt_top_iff_ne_top.mpr (WithBotTop.coe_ne_top x)

omit [OrderTopology M] in
private lemma stripDef (ho : OMinimal L M) (hC : A.Definable L C)
    {a b : Power M n → WithBotTop M} (ha : Endpoint L A C a) (hb : Endpoint L A C b)
    (hab : ∀ x ∈ C, a x < b x) : A.Definable L (strip C a b) := by
  have h : A.Definable L {x : Fin 2 → M | x 0 < x 1} :=
    Set.Definable.mono ho.1.2.2.2.2 (empty_subset A)
  have h' : A.Definable L {x : Fin 2 → M | x 1 < x 0} :=
    h.preimage_comp (![1,0] : Fin 2 → Fin 2)
  have hd : A.Definable L (baseTuple ⁻¹' C) := hC.preimage_comp Fin.castSucc
  have hl : A.Definable L {x : Power M (n+1) | baseTuple x ∈ C ∧
      a (baseTuple x) < WithBotTop.coe (x (Fin.last n))} := by
    rcases ha with ha|ha|⟨f,hf,_,he⟩
    · convert hd using 1
      exact Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, by rw [ha _ hx]; exact low _⟩⟩
    · convert (definable_empty : A.Definable L (∅ : Set (Power M (n+1)))) using 1
      exact eq_empty_of_forall_notMem fun x hx => not_top_lt (ha _ hx.1 ▸ hab _ hx.1)
    · convert cmpDef f hf (· < ·) h using 1
      ext x
      simp only [mem_ofPred_eq, and_congr_right_iff]
      intro hx
      rw [he _ hx, WithBotTop.coe_lt_coe]
  have hu : A.Definable L {x : Power M (n+1) | baseTuple x ∈ C ∧
      WithBotTop.coe (x (Fin.last n)) < b (baseTuple x)} := by
    rcases hb with hb|hb|⟨f,hf,_,he⟩
    · convert (definable_empty : A.Definable L (∅ : Set (Power M (n+1)))) using 1
      exact eq_empty_of_forall_notMem fun x hx => not_lt_bot (hb _ hx.1 ▸ hab _ hx.1)
    · convert hd using 1
      exact Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, by rw [hb _ hx]; exact high _⟩⟩
    · convert cmpDef f hf (fun x y => y < x) h' using 1
      ext x
      simp only [mem_ofPred_eq, and_congr_right_iff]
      intro hx
      rw [he _ hx, WithBotTop.coe_lt_coe]
  convert hl.inter hu using 1
  ext x
  simp [strip, openInterval, and_assoc, and_left_comm, and_comm]

private lemma relOpen {X : Type*} [TopologicalSpace X] {s t : Set X} (ht : t ⊆ s)
    (h : ∀ x ∈ t, t ∈ 𝓝[s] x) : ∃ U, IsOpen U ∧ t = s ∩ U := by
  refine ⟨interior (sᶜ ∪ t), isOpen_interior, Subset.antisymm ?_ ?_⟩
  · intro x hx
    refine ⟨ht hx, mem_interior_iff_mem_nhds.mpr ?_⟩
    obtain ⟨u,hu,he⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (h _ hx)
    exact mem_of_superset hu fun y hy => or_iff_not_imp_left.mpr fun hn =>
      he ⟨hy, not_not.mp hn⟩
  · exact fun x hx => (interior_subset hx.2).resolve_left (not_not.mpr hx.1)

private lemma stripOpen {a b : Power M n → WithBotTop M}
    (ha : Endpoint L A C a) (hb : Endpoint L A C b) :
    ∃ U, IsOpen U ∧ strip C a b = (baseTuple ⁻¹' C) ∩ U := by
  apply relOpen (fun _ hx => hx.1)
  intro x hx
  let s : Set (Power M (n+1)) := baseTuple ⁻¹' C
  have ht : Tendsto (fun z : Power M (n+1) => z (Fin.last n)) (𝓝[s] x)
      (𝓝 (x (Fin.last n))) := (continuous_apply _).continuousWithinAt
  have hf (f : Power M n → M) (hc : ContinuousOn f C) :
      Tendsto (f ∘ baseTuple) (𝓝[s] x) (𝓝 (f (baseTuple x))) :=
    hc.comp base_cont.continuousOn (mapsTo_preimage _ _) x hx.1
  have hl : ∀ᶠ z in 𝓝[s] x, a (baseTuple z) < WithBotTop.coe (z (Fin.last n)) := by
    have h := hx.2.1
    rcases ha with ha|ha|⟨f,_,hc,he⟩
    · filter_upwards [self_mem_nhdsWithin] with z hz
      rw [ha _ hz]
      exact low _
    · rw [ha _ hx.1] at h
      exact (not_top_lt h).elim
    · rw [he _ hx.1, WithBotTop.coe_lt_coe] at h
      filter_upwards [self_mem_nhdsWithin, (hf f hc).eventually_lt ht h] with z hz hlt
      rw [he _ hz]
      exact WithBotTop.coe_lt_coe.mpr hlt
  have hu : ∀ᶠ z in 𝓝[s] x, WithBotTop.coe (z (Fin.last n)) < b (baseTuple z) := by
    have h := hx.2.2
    rcases hb with hb|hb|⟨f,_,hc,he⟩
    · rw [hb _ hx.1] at h
      exact (not_lt_bot h).elim
    · filter_upwards [self_mem_nhdsWithin] with z hz
      rw [hb _ hz]
      exact high _
    · rw [he _ hx.1, WithBotTop.coe_lt_coe] at h
      filter_upwards [self_mem_nhdsWithin, ht.eventually_lt (hf f hc) h] with z hz hlt
      rw [he _ hz]
      exact WithBotTop.coe_lt_coe.mpr hlt
  exact inter_mem self_mem_nhdsWithin (hl.and hu)

private lemma graphLC (hC : IsLocallyClosed C) {f : Power M n → M} (hf : ContinuousOn f C) :
    IsLocallyClosed (scalarGraph C f) := by
  let s : Set (Power M (n+1)) := baseTuple ⁻¹' C
  have ht : ∀ x ∈ s \ scalarGraph C f, s \ scalarGraph C f ∈ 𝓝[s] x := by
    intro x hx
    have hne : x (Fin.last n) ≠ f (baseTuple x) := fun e => hx.2 ⟨hx.1,e⟩
    have h1 : Tendsto (fun z : Power M (n+1) => z (Fin.last n)) (𝓝[s] x)
        (𝓝 (x (Fin.last n))) := (continuous_apply _).continuousWithinAt
    have h2 : Tendsto (f ∘ baseTuple) (𝓝[s] x) (𝓝 (f (baseTuple x))) :=
      hf.comp base_cont.continuousOn (mapsTo_preimage _ _) x hx.1
    rcases lt_or_gt_of_ne hne with h|h
    · filter_upwards [self_mem_nhdsWithin,h1.eventually_lt h2 h] with z hz he
      exact ⟨hz,fun heq => he.ne heq.2⟩
    · filter_upwards [self_mem_nhdsWithin,h2.eventually_lt h1 h] with z hz he
      exact ⟨hz,fun heq => he.ne' heq.2⟩
  obtain ⟨U,hU,e⟩ := relOpen sdiff_subset ht
  have hs : scalarGraph C f ⊆ s := fun _ hx => hx.1
  rw [show scalarGraph C f = s ∩ Uᶜ by ext x; have := Set.ext_iff.mp e x; simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff] at *; specialize @hs x; tauto]
  exact (hC.preimage base_cont).inter hU.isClosed_compl.isLocallyClosed

private lemma nd {X : Type*} [TopologicalSpace X] {s : Set X} (h : IsLocallyClosed s)
    (he : ∀ x ∈ s, s ∉ 𝓝 x) : IsNowhereDense s := by
  apply isNowhereDense_iff_forall_notMem_nhds.mpr
  intro x hx hc
  apply he x hx
  rw [← coborder_inter_closure (s := s)]
  exact inter_mem (h.isOpen_coborder.mem_nhds (subset_coborder hx)) hc

omit [TopologicalSpace M] [OrderTopology M] in
private lemma intNE (ho : OMinimal L M) {a b : WithBotTop M} (hab : a < b) :
    (openInterval a b).Nonempty := by
  obtain ⟨hne,hd,hl,hu,_⟩ := ho.1
  obtain ⟨x,hx⟩ := exists_between hab
  change x ∈ Ioo a b at hx
  rw [← image_openInterval] at hx
  obtain ⟨y,hy,_⟩ := hx
  exact ⟨y,hy⟩

private lemma bandFull : insert (Fin.last n) (Fin.castSucc '' F) = univ ↔ F = univ := by
  constructor
  · intro h
    apply eq_univ_of_forall
    intro i
    have hi : i.castSucc ∈ insert (Fin.last n) (Fin.castSucc '' F) := h.symm ▸ mem_univ _
    simpa [(Fin.castSucc_lt_last i).ne] using hi
  · rintro rfl
    apply eq_univ_of_forall
    intro i
    cases i using Fin.lastCases with
    | last => exact mem_insert _ _
    | cast i => exact mem_insert_of_mem _ (mem_image_of_mem _ (mem_univ i))

theorem cellTopology {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M] (ho : OMinimal L M)
    {A : Set M} {n : ℕ} {C : Set (Power M n)} {F : Set (Fin n)} (h : Cell L A C F) :
    A.Definable L C ∧ C.Nonempty ∧ IsLocallyClosed C ∧
    (F = univ → IsOpen C) ∧ (F ≠ univ → IsNowhereDense C) := by
  have hd := ho.1.2.1
  have hm := ho.1.2.2.2.1
  induction h with
  | zero =>
    exact ⟨definable_univ, ⟨Fin.elim0,trivial⟩,isOpen_univ.isLocallyClosed,
      fun _ => isOpen_univ,fun h => (h (eq_univ_of_forall Fin.elim0)).elim⟩
  | @graph n C F h f hf hc ih =>
    obtain ⟨x,hx⟩ := ih.2.1
    have hl := graphLC ih.2.2.1 hc
    refine ⟨hf, ⟨add x (f x), by simp [scalarGraph,hx]⟩,hl,?_,fun _ => nd hl ?_⟩
    · intro e
      have hlast : Fin.last n ∈ Fin.castSucc '' F := by rw [e]; trivial
      obtain ⟨i,_,hi⟩ := hlast
      exact ((Fin.castSucc_lt_last i).ne hi).elim
    · intro z hz hn
      have ht : Continuous (add (baseTuple z)) :=
        continuousOn_univ.mp (add_cont continuousOn_const continuousOn_id)
      have he : ∀ᶠ y in 𝓝[>] (z (Fin.last n)), add (baseTuple z) y ∈ scalarGraph C f :=
        (ht.continuousWithinAt).eventually (by rw [add_self]; exact hn)
      obtain ⟨y,hy,hg⟩ := (Eventually.and (eventually_mem_nhdsWithin) he).exists
      have eq := hg.2
      rw [add_base, add_last, ← hz.2] at eq
      exact (show z (Fin.last n) < y from hy).ne eq.symm
  | @band n C F h a b ha hb hab ih =>
    obtain ⟨x,hx⟩ := ih.2.1
    obtain ⟨y,hy⟩ := intNE ho (hab x hx)
    obtain ⟨U,hU,e⟩ := stripOpen ha hb
    have hl : IsLocallyClosed (strip C a b) := by
      rw [e]
      exact (ih.2.2.1.preimage base_cont).inter hU.isLocallyClosed
    refine ⟨stripDef ho ih.1 ha hb hab,⟨add x y, by simpa [strip,hx] using hy⟩,hl,?_,?_⟩
    · intro he
      rw [e]
      exact ((ih.2.2.2.1 (bandFull.mp he)).preimage base_cont).inter hU
    · intro he
      apply nd hl
      intro z hz hn
      have ht : Continuous (fun x : Power M n => add x (z (Fin.last n))) :=
        continuousOn_univ.mp (add_cont continuousOn_id continuousOn_const)
      apply isNowhereDense_iff_forall_notMem_nhds.mp
        (ih.2.2.2.2 (mt bandFull.mpr he)) _ hz.1
      have he' : ∀ᶠ x in 𝓝 (baseTuple z), add x (z (Fin.last n)) ∈ strip C a b :=
        ht.continuousAt.eventually (by dsimp only; rw [add_self]; exact hn)
      filter_upwards [he'] with x hx
      exact subset_closure (by simpa using hx.1)

theorem nowhereDenseOfCompatible {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M] (ho : OMinimal L M)
    {A : Set M} {n : ℕ} {P : Set (Set (Power M n))} {S : Set (Power M n)}
    (hP : Cylindrical L A P) (hc : Compatible P S) (he : interior S = ∅) : IsNowhereDense S := by
  have hp : PartitionByCells L A P := by
    cases n with
    | zero => exact hP
    | succ n => exact hP.1
  obtain ⟨Q,hQ,rfl⟩ := hc
  have hf := hp.1.subset hQ
  have := hf.fintype
  rw [sUnion_eq_iUnion]
  apply IsNowhereDense.iUnion
  intro T
  obtain ⟨F,hF⟩ := hp.2.2.2 _ (hQ T.property)
  obtain ⟨_,⟨x,hx⟩,hl,_,_⟩ := cellTopology ho hF
  apply nd hl
  intro y _ hy
  have : y ∈ interior (⋃₀ Q) := mem_interior_iff_mem_nhds.mpr
    (mem_of_superset hy (subset_sUnion_of_mem T.property))
  rw [he] at this
  exact this

theorem nowhereDenseAt {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M] (ho : OMinimal L M)
    {A : Set M} {n : ℕ} (hd : decompositionAt L A n)
    {S : Set (Power M n)} (hs : A.Definable L S) (he : interior S = ∅) : IsNowhereDense S := by
  obtain ⟨P,hP,hc,_⟩ := hd {S} ∅ (finite_singleton _) finite_empty
    (by simpa using hs) (by simp)
  exact nowhereDenseOfCompatible ho hP (hc S (mem_singleton _)) he

variable {k : ℕ}
private def extendIdx (i : Fin k → Fin n) :=
  add (Fin.castSucc ∘ i) (Fin.last n)

omit [TopologicalSpace M] [LinearOrder M] [OrderTopology M] in
private lemma ext_base (i : Fin k → Fin n) (x : Power M (n+1)) :
    baseTuple (x ∘ extendIdx i) = baseTuple x ∘ i := by
  funext j
  simp [extendIdx,baseTuple,add]

omit [TopologicalSpace M] [LinearOrder M] [OrderTopology M] in
private lemma ext_last (i : Fin k → Fin n) (x : Power M (n+1)) :
    (x ∘ extendIdx i) (Fin.last k) = x (Fin.last n) := by
  simp [extendIdx]

private lemma ext_mono {i : Fin k → Fin n} (hi : StrictMono i) :
    StrictMono (extendIdx i) := by
  intro x y h
  cases x using Fin.lastCases with
  | last => exact (not_lt_of_ge (Fin.le_last _) h).elim
  | cast x =>
    cases y using Fin.lastCases with
    | last => simp [extendIdx, add]
    | cast y =>
      simpa [extendIdx,add] using hi (show x < y from Fin.castSucc_lt_castSucc_iff.mp h)

private lemma ext_range (i : Fin k → Fin n) :
    range (extendIdx i) = insert (Fin.last n) (Fin.castSucc '' range i) := by
  ext j
  constructor
  · rintro ⟨l,rfl⟩
    cases l using Fin.lastCases with
    | last => simp [extendIdx]
    | cast l => simp [extendIdx,add]
  · rintro (rfl|⟨_,⟨l,rfl⟩,rfl⟩)
    · exact ⟨Fin.last k, add_last _ _⟩
    · exact ⟨l.castSucc, by simp [extendIdx,add]⟩

omit [LinearOrder M] [OrderTopology M] in
private lemma moveEnd {i : Fin k → Fin n} {g : Power M k → Power M n}
    (hc : ContinuousOn g ((fun x => x ∘ i) '' C))
    (hg : LeftInvOn g (fun x => x ∘ i) C)
    {a : Power M n → WithBotTop M} (ha : Endpoint L A C a) :
    Endpoint L A ((fun x => x ∘ i) '' C) (a ∘ g) := by
  have hm : MapsTo g ((fun x => x ∘ i) '' C) C := by
    rintro _ ⟨x,hx,rfl⟩
    rwa [hg hx]
  rcases ha with ha|ha|⟨f,hf,hfc,he⟩
  · exact .inl fun _ hx => ha _ (hm hx)
  · exact .inr (.inl fun _ hx => ha _ (hm hx))
  refine .inr (.inr ⟨f ∘ g,?_,hfc.comp hc hm,fun _ hx => he _ (hm hx)⟩)
  unfold DefScalar at *
  convert hf.image_comp (extendIdx i) using 1
  ext z
  constructor
  · rintro ⟨⟨x,hx,hxz⟩,hz⟩
    change x ∘ i = baseTuple z at hxz
    change z (Fin.last k) = f (g (baseTuple z)) at hz
    rw [← hxz,hg hx] at hz
    refine ⟨add x (z (Fin.last k)),by simp [scalarGraph,hx,hz],?_⟩
    dsimp only
    rw [← add_self (add x (z (Fin.last k)) ∘ extendIdx i),ext_base,ext_last,add_base,add_last,hxz,add_self]
  · rintro ⟨x,hx,rfl⟩
    simp only [scalarGraph,mem_ofPred_eq,ext_base,Function.comp_apply] at *
    exact ⟨⟨_,hx.1,rfl⟩,by rw [hg hx.1]; simpa [extendIdx] using hx.2⟩

private lemma projAux (h : Cell L A C F) :
    ∃ (k : ℕ) (i : Fin k → Fin n), StrictMono i ∧ range i = F ∧
      Cell L A ((fun x => x ∘ i) '' C) univ ∧
      ∃ g : Power M k → Power M n, ContinuousOn g ((fun x => x ∘ i) '' C) ∧
        LeftInvOn g (fun x => x ∘ i) C := by
  induction h with
  | zero =>
    refine ⟨0,id,strictMono_id,by simp,?_,id,continuousOn_id,fun _ _ => rfl⟩
    have e : (univ : Set (Fin 0)) = ∅ := eq_empty_of_forall_notMem (fun x => Fin.elim0 x)
    rw [e]
    simpa using (Cell.zero (L := L) (A := A))
  | @graph n C F h f hf hc ih =>
    obtain ⟨k,i,hi,hr,hd,g,hg,hl⟩ := ih
    let j := Fin.castSucc ∘ i
    have e : (fun z => z ∘ j) '' scalarGraph C f = (fun x => x ∘ i) '' C := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨baseTuple x,hx.1,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        refine ⟨add x (f x), by simp [scalarGraph,hx],?_⟩
        change baseTuple (add x (f x)) ∘ i = _
        rw [add_base]
    refine ⟨k,j,fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr (hi h),
      by rw [← hr, ← range_comp],e.symm ▸ hd,fun x => add (g x) (f (g x)),?_,?_⟩
    · rw [e]
      apply add_cont hg
      apply hc.comp hg
      rintro _ ⟨x,hx,rfl⟩
      rwa [hl hx]
    · intro x hx
      change add (g (baseTuple x ∘ i)) (f (g (baseTuple x ∘ i))) = x
      rw [hl hx.1,← hx.2,add_self]
  | @band n C F h a b ha hb hab ih =>
    obtain ⟨k,i,hi,hr,hd,g,hg,hl⟩ := ih
    let D := (fun x => x ∘ i) '' C
    have e : (fun z => z ∘ extendIdx i) '' strip C a b = strip D (a ∘ g) (b ∘ g) := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        change baseTuple (x ∘ extendIdx i) ∈ D ∧ (x ∘ extendIdx i) (Fin.last k) ∈
          openInterval (a (g (baseTuple (x ∘ extendIdx i)))) (b (g (baseTuple (x ∘ extendIdx i))))
        rw [ext_base,ext_last,hl hx.1]
        exact ⟨⟨_,hx.1,rfl⟩,hx.2⟩
      · rintro ⟨⟨x,hx,hxz⟩,hz⟩
        change x ∘ i = baseTuple z at hxz
        simp only [Function.comp_apply,← hxz,hl hx] at hz
        refine ⟨add x (z (Fin.last k)),by simpa [strip,hx] using hz,?_⟩
        dsimp only
        rw [← add_self (add x (z (Fin.last k)) ∘ extendIdx i),ext_base,ext_last,add_base,add_last,hxz,add_self]
    refine ⟨k+1,extendIdx i,ext_mono hi,by rw [ext_range,hr],?_,
      fun z => add (g (baseTuple z)) (z (Fin.last k)),?_,?_⟩
    · rw [e,← bandFull.mpr (rfl : (univ : Set (Fin k)) = univ)]
      apply Cell.band hd _ _ (moveEnd hg hl ha) (moveEnd hg hl hb)
      rintro _ ⟨x,hx,rfl⟩
      simp only [Function.comp_apply,hl hx,hab x hx]
    · rw [e]
      exact add_cont (hg.comp base_cont.continuousOn fun _ hx => hx.1)
        (continuous_apply _).continuousOn
    · intro x hx
      dsimp only
      rw [ext_base,ext_last,hl hx.1,add_self]

theorem cellProjection {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M] (ho : OMinimal L M)
    {A : Set M} {n : ℕ} {C : Set (Power M n)} {F : Set (Fin n)} (h : Cell L A C F) :
    ∃ (k : ℕ) (i : Fin k → Fin n), StrictMono i ∧ range i = F ∧
      let p := fun x : Power M n => x ∘ i
      Cell L A (p '' C) univ ∧ IsOpen (p '' C) ∧ Continuous p ∧
      A.Definable L ((fun x : Power M n => x ∘ Sum.elim id i) '' C) ∧
      ∃ g : Power M k → Power M n, ContinuousOn g (p '' C) ∧ InvOn g p C (p '' C) := by
  obtain ⟨k,i,hi,hr,hd,g,hg,hl⟩ := projAux h
  refine ⟨k,i,hi,hr,hd,(cellTopology ho hd).2.2.2.1 rfl,
    continuous_pi fun j => continuous_apply (i j),
    (cellTopology ho h).1.image_comp _,g,hg,hl,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact congrArg (fun x => x ∘ i) (hl hx)


omit [TopologicalSpace M] [OrderTopology M] in
private lemma boundedSup (ho : OMinimal L M) {S : Set M}
    (hs : (univ : Set M).Definable₁ L S) {x y : M} (hx : x ∈ S) (hxy : x < y) :
    ∃ z, IsLUB (S ∩ Iio y) z := by
  have hr : (univ : Set M).Definable L {v : Power M 2 | v 0 < v 1} :=
    Set.Definable.mono ho.1.2.2.2.2 (empty_subset _)
  have hy : (univ : Set M).Definable₁ L (Iio y) := by
    let g := fun v : Power M 1 => (![v 0,y] : Power M 2)
    have hg : (univ : Set M).DefinableMap L g := by
      intro i
      fin_cases i
      · exact DefinableFun.proj L (i := (0 : Fin 1))
      · exact L.definableFun_const _ (mem_univ y)
    exact hr.preimage_map hg
  have hi : (univ : Set M).Definable₁ L (S ∩ Iio y) := Set.Definable.inter hs hy
  obtain ⟨_,b,_,hb⟩ := noUnrealizedCuts ho (S := S ∩ Iio y) (A := univ) hi
  have hu {z : M} (hz : z ∈ upperBounds (S ∩ Iio y)) : b ≤ WithBotTop.coe z := by
    apply hb.2
    rintro _ ⟨t,ht,rfl⟩
    exact WithBotTop.coe_le_coe.mpr (hz ht)
  have hl {z : M} (hz : z ∈ S ∩ Iio y) : WithBotTop.coe z ≤ b :=
    hb.1 (mem_image_of_mem _ hz)
  have h₁ := hl (z := x) ⟨hx,hxy⟩
  have h₂ := hu (z := y) (fun _ ht => le_of_lt ht.2)
  cases b using WithBotTop.rec with
  | bot => exact ((low x).not_ge h₁).elim
  | top => exact ((high y).not_ge h₂).elim
  | coe z =>
    exact ⟨z,fun _ ht => WithBotTop.coe_le_coe.mp (hl ht),
      fun _ ht => WithBotTop.coe_le_coe.mp (hu ht)⟩

private lemma lineSep (ho : OMinimal L M) {a b : WithBotTop M} {S T : Set M}
    (hs : (univ : Set M).Definable₁ L S)
    (hsu : S ⊆ openInterval a b) (htu : T ⊆ openInterval a b)
    (hcov : openInterval a b ⊆ S ∪ T) (hd : Disjoint S T)
    (os : ∀ x ∈ S, S ∈ 𝓝[openInterval a b] x)
    (ot : ∀ x ∈ T, T ∈ 𝓝[openInterval a b] x)
    {x y : M} (hx : x ∈ S) (hy : y ∈ T) (hxy : x < y) : False := by
  have hdense := ho.1.2.1
  have hmax := ho.1.2.2.2.1
  obtain ⟨z,hz⟩ := boundedSup ho hs hx hxy
  have hxz := hz.1 (show x ∈ S ∩ Iio y from ⟨hx,hxy⟩)
  have hzy : z ≤ y := hz.2 (fun _ ht => le_of_lt ht.2)
  have haz := (hsu hx).1.trans_le (WithBotTop.coe_le_coe.mpr hxz)
  have hyb := (htu hy).2
  rcases hcov (show z ∈ openInterval a b from
    ⟨haz,lt_of_le_of_lt (WithBotTop.coe_le_coe.mpr hzy) hyb⟩) with hs'|ht'
  · have hlt := hzy.lt_of_ne (fun e => disjoint_left.mp hd (e ▸ hs') hy)
    obtain ⟨U,hU,hu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (os _ hs')
    obtain ⟨t,htu',htz,hty⟩ := Filter.nonempty_of_mem
      (inter_mem (mem_nhdsWithin_of_mem_nhds hU) (Ioo_mem_nhdsGT hlt))
    have hi : t ∈ openInterval a b := ⟨haz.trans (WithBotTop.coe_lt_coe.mpr htz),
      (WithBotTop.coe_lt_coe.mpr hty).trans hyb⟩
    exact htz.not_ge (hz.1 ⟨hu ⟨htu',hi⟩,hty⟩)
  · obtain ⟨U,hU,hu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (ot _ ht')
    obtain ⟨t,ht,hst,_⟩ := mem_closure_iff_nhds.mp (hz.mem_closure ⟨x,hx,hxy⟩) U hU
    exact disjoint_left.mp hd hst (hu ⟨ht,hsu hst⟩)

omit [TopologicalSpace M] [LinearOrder M] [OrderTopology M] in
private lemma fiberDef {S : Set (Power M (n+1))} (hs : (univ : Set M).Definable L S)
    (x : Power M n) : (univ : Set M).Definable₁ L (add x ⁻¹' S) := by
  let g := fun v : Power M 1 => add x (v 0)
  have hg : (univ : Set M).DefinableMap L g := by
    intro i
    cases i using Fin.lastCases with
    | last =>
      simp only [g,add_last]
      exact DefinableFun.proj L
    | cast j =>
      simp only [g,add,Fin.snoc_castSucc]
      exact L.definableFun_const _ (mem_univ _)
  exact hs.preimage_map hg

private def connectedCell (L : Language.{u,v}) {M : Type w} [L.Structure M]
    [TopologicalSpace M] {n : ℕ} (C : Set (Power M n)) : Prop :=
  ∀ S ⊆ C, (univ : Set M).Definable L S →
      (∀ x ∈ S, S ∈ 𝓝[C] x) → (∀ x ∈ C \ S, C \ S ∈ 𝓝[C] x) →
      S.Nonempty → S = C

omit [LinearOrder M] [OrderTopology M] in
private lemma liftConn {D : Set (Power M (n+1))} (hc : connectedCell L C)
    (hd : (univ : Set M).Definable L D) (hm : MapsTo baseTuple D C)
    (hsur : ∀ x ∈ C, ∃ y ∈ D, baseTuple y = x)
    (hop : ∀ S ⊆ D, (∀ x ∈ S, S ∈ 𝓝[D] x) →
      ∀ x ∈ baseTuple '' S, baseTuple '' S ∈ 𝓝[C] x)
    (hf : ∀ S T : Set (Power M (n+1)), S ⊆ D → T ⊆ D → D ⊆ S ∪ T →
      (univ : Set M).Definable L S → (univ : Set M).Definable L T → Disjoint S T →
      (∀ x ∈ S, S ∈ 𝓝[D] x) → (∀ x ∈ T, T ∈ 𝓝[D] x) →
      Disjoint (baseTuple '' S) (baseTuple '' T)) : connectedCell L D := by
  intro S hS hs os ot hn
  have hcov : D ⊆ S ∪ D \ S := fun x hx => (em (x ∈ S)).imp_right fun hn => ⟨hx,hn⟩
  have hdis := hf S (D \ S) hS sdiff_subset hcov
    hs (hd.sdiff hs) disjoint_sdiff_self_right os ot
  have eq : C \ (baseTuple '' S) = baseTuple '' (D \ S) := by
    ext x
    constructor
    · rintro ⟨hx,hx'⟩
      obtain ⟨y,hy,rfl⟩ := hsur x hx
      exact ⟨y,⟨hy,fun h => hx' (mem_image_of_mem _ h)⟩,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hm hy.1,fun h => disjoint_left.mp hdis h (mem_image_of_mem _ hy)⟩
  have e := hc (baseTuple '' S) (image_subset_iff.mpr (fun _ hx => hm (hS hx)))
    (hs.image_comp Fin.castSucc) (hop S hS os) (by rw [eq]; exact hop _ sdiff_subset ot)
    (hn.image _)
  refine Subset.antisymm hS fun x hx => ?_
  by_contra h
  exact disjoint_left.mp hdis (e.symm ▸ hm hx) (mem_image_of_mem _ ⟨hx,h⟩)

omit [LinearOrder M] [OrderTopology M] in
private lemma openProj {D : Set (Power M (n+1))}
    (h : ∀ z ∈ D, ∃ f : Power M n → M,
      Tendsto (fun x => add x (f x)) (𝓝[C] (baseTuple z)) (𝓝[D] z)) :
    ∀ S ⊆ D, (∀ x ∈ S, S ∈ 𝓝[D] x) →
      ∀ x ∈ baseTuple '' S, baseTuple '' S ∈ 𝓝[C] x := by
  rintro S hs os _ ⟨z,hz,rfl⟩
  obtain ⟨f,hf⟩ := h z (hs hz)
  filter_upwards [hf (os z hz)] with x hx
  exact ⟨_,hx,add_base x (f x)⟩

private lemma bandDisjoint (ho : OMinimal L M) {a b : Power M n → WithBotTop M}
    (S T : Set (Power M (n+1))) (hs : S ⊆ strip C a b) (ht : T ⊆ strip C a b)
    (hcov : strip C a b ⊆ S ∪ T)
    (ds : (univ : Set M).Definable L S) (dt : (univ : Set M).Definable L T)
    (hd : Disjoint S T)
    (os : ∀ x ∈ S, S ∈ 𝓝[strip C a b] x) (ot : ∀ x ∈ T, T ∈ 𝓝[strip C a b] x) :
    Disjoint (baseTuple '' S) (baseTuple '' T) := by
  rw [disjoint_left]
  rintro x ⟨y,hy,ey⟩ ⟨z,hz,ez⟩
  let I := openInterval (a x) (b x)
  have hx : x ∈ C := ey ▸ (hs hy).1
  have hm : MapsTo (add x) I (strip C a b) := by
    intro t ht
    simpa [strip,hx] using ht
  have sub {U : Set (Power M (n+1))} (hu : U ⊆ strip C a b) : add x ⁻¹' U ⊆ I := by
    intro t ht
    simpa using (hu ht).2
  have op {U : Set (Power M (n+1))} (hu : ∀ t ∈ U, U ∈ 𝓝[strip C a b] t) :
      ∀ t ∈ add x ⁻¹' U, add x ⁻¹' U ∈ 𝓝[I] t := by
    intro t ht
    have hc : Continuous (add x) :=
      continuousOn_univ.mp (add_cont continuousOn_const continuousOn_id)
    exact (hc.continuousWithinAt.tendsto_nhdsWithin hm) (hu _ ht)
  have hc : I ⊆ (add x ⁻¹' S) ∪ (add x ⁻¹' T) := fun _ ht => hcov (hm ht)
  have hdi : Disjoint (add x ⁻¹' S) (add x ⁻¹' T) := hd.preimage _
  have hy' : y (Fin.last n) ∈ add x ⁻¹' S := by simp [← ey,hy]
  have hz' : z (Fin.last n) ∈ add x ⁻¹' T := by simp [← ez,hz]
  rcases lt_trichotomy (y (Fin.last n)) (z (Fin.last n)) with h|h|h
  · exact lineSep ho (fiberDef ds x) (sub hs) (sub ht) hc hdi (op os) (op ot) hy' hz' h
  · rw [h] at hy'
    exact disjoint_left.mp hdi hy' hz'
  · rw [union_comm] at hc
    exact lineSep ho (fiberDef dt x) (sub ht) (sub hs) hc hdi.symm (op ot) (op os) hz' hy' h

theorem cellConnected {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M] (ho : OMinimal L M)
    {A : Set M} {n : ℕ} {C : Set (Power M n)} {F : Set (Fin n)} (h : Cell L A C F) :
    ∀ S ⊆ C, (univ : Set M).Definable L S →
      (∀ x ∈ S, S ∈ 𝓝[C] x) → (∀ x ∈ C \ S, C \ S ∈ 𝓝[C] x) →
      S.Nonempty → S = C := by
  change connectedCell L C
  induction h with
  | zero =>
    rintro S _ _ _ _ ⟨x,hx⟩
    exact eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
  | @graph n C F h f hf hc ih =>
    have hd := Set.Definable.mono hf (subset_univ _)
    have hg (z : Power M (n+1)) (hz : z ∈ scalarGraph C f) :
        add (baseTuple z) (f (baseTuple z)) = z := by rw [← hz.2,add_self]
    refine liftConn ih hd (fun _ hz => hz.1) ?_ (openProj ?_) ?_
    · intro x hx
      exact ⟨add x (f x),by simp [scalarGraph,hx],add_base _ _⟩
    · intro z hz
      refine ⟨f,?_⟩
      have ht := (add_cont continuousOn_id hc) (baseTuple z) hz.1
      have hm : MapsTo (fun x => add x (f x)) C (scalarGraph C f) := by
        intro x hx
        simp [scalarGraph,hx]
      have he := ht.tendsto_nhdsWithin hm
      dsimp only [id] at he
      rwa [hg z hz] at he
    · intro S T hs ht _ _ _ hd _ _
      rw [disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
      have eq : y = x := by rw [← hg y (ht hy),he,hg x (hs hx)]
      exact disjoint_left.mp hd hx (eq ▸ hy)
  | @band n C F h a b ha hb hab ih =>
    have hd := (stripDef ho (cellTopology ho h).1 ha hb hab).mono (subset_univ _)
    refine liftConn ih hd (fun _ hz => hz.1) ?_ (openProj ?_) (bandDisjoint ho)
    · intro x hx
      obtain ⟨y,hy⟩ := intNE ho (hab x hx)
      exact ⟨add x y,by simpa [strip,hx] using hy,add_base _ _⟩
    · intro z hz
      obtain ⟨U,hU,e⟩ := stripOpen ha hb
      refine ⟨fun _ => z (Fin.last n),tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩⟩
      · have ht : Continuous (fun x : Power M n => add x (z (Fin.last n))) :=
          continuousOn_univ.mp (add_cont continuousOn_id continuousOn_const)
        simpa only [add_self] using
          (ht.continuousWithinAt (x := baseTuple z) (s := C)).tendsto
      · have ht : Continuous (fun x : Power M n => add x (z (Fin.last n))) :=
          continuousOn_univ.mp (add_cont continuousOn_id continuousOn_const)
        rw [e] at hz ⊢
        have he : ∀ᶠ x in 𝓝[C] (baseTuple z), add x (z (Fin.last n)) ∈ U :=
          ht.continuousWithinAt.eventually (by dsimp only; rw [add_self]; exact hU.mem_nhds hz.2)
        filter_upwards [self_mem_nhdsWithin,he] with x hx hu
        exact ⟨by simpa using hx,hu⟩

end JointFoundations.FND03
