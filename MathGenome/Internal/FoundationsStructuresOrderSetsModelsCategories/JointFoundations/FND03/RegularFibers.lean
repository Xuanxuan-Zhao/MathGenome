import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RegularFibers
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CellTopology
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Planar
import Mathlib.Data.Finset.Sort

open Set FirstOrder Filter Topology
universe u v w
set_option linter.unusedSectionVars false
namespace JointFoundations.FND03
open Unary
namespace RF
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
  [TopologicalSpace M] [OrderTopology M] {A : Set M}
  {X : Type*} [TopologicalSpace X] {S : X → Set M} {a : X}

def graphAt (S : X → Set M) (a : X) (b : M) :=
  ∃ l r, l < b ∧ b < r ∧ ∃ f : X → M, f a = b ∧
    ∀ᶠ x in 𝓝 a, ContinuousAt f x ∧ ∀ y, (y ∈ S x ∧ l < y ∧ y < r) ↔ y = f x

def gap (T : Set M) (b c : M) := ∀ y ∈ T, b < y → c ≤ y
def bottom (T : Set M) (b : M) := ∀ y ∈ T, b ≤ y
def upper (T : Set M) (b : M) := ∀ y ∈ T, y ≤ b

def Test (S : X → Set M) (a : X) :=
  ((∀ b, b ∉ S a) → ∀ᶠ x in 𝓝 a, ∀ b, b ∉ S x) ∧
  ∀ b ∈ S a, graphAt S a b ∧
    (bottom (S a) b → ∃ r, b < r ∧ ∀ᶠ x in 𝓝 a, ∀ y ∈ S x, y < r → bottom (S x) y) ∧
    (upper (S a) b → ∃ l, l < b ∧ ∀ᶠ x in 𝓝 a, ∀ y ∈ S x, l < y → upper (S x) y) ∧
    ∀ c ∈ S a, b < c → gap (S a) b c →
      ∃ l r, l < b ∧ c < r ∧ ∀ᶠ x in 𝓝 a, ∀ y ∈ S x, ∀ z ∈ S x,
        l < y → z < r → gap (S x) y z

section
variable [NoMinOrder M] [NoMaxOrder M] [DenselyOrdered M]
lemma necessary (h : RegularFiber S a) : Test S a := by
  obtain ⟨k,f,h⟩ := h
  obtain ⟨hc,hm,he⟩ := h.self_of_nhds
  have cuts (b : M) : ∃ l r, l < b ∧ b < r ∧ ∀ᶠ x in 𝓝 a, ∀ i,
      (l < f i x → b ≤ f i a) ∧ (f i x < r → f i a ≤ b) := by
    have fin := finite_range (fun i => f i a)
    obtain ⟨s,t,ht,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((show (range (fun i => f i a) \ {b}).Finite from fin.sdiff).isClosed.isOpen_compl.mem_nhds (x := b) (by simp))
    obtain ⟨l,sl,lb⟩ := exists_between ht.1
    obtain ⟨r,br,rt⟩ := exists_between ht.2
    refine ⟨l,r,lb,br,eventually_all.mpr fun i => ?_⟩
    rcases lt_trichotomy (f i a) b with lt | eq | gt
    · have fl : f i a < l := lt_of_not_ge fun e =>
        hs ⟨sl.trans_le e,lt.trans ht.2⟩ ⟨mem_range_self i,lt.ne⟩
      filter_upwards [(hc i).preimage_mem_nhds (Iio_mem_nhds fl)] with x hx
      exact ⟨fun hy => (hy.asymm hx).elim,fun _ => lt.le⟩
    · exact Eventually.of_forall fun _ => ⟨fun _ => eq.ge,fun _ => eq.le⟩
    · have rf : r < f i a := lt_of_not_ge fun e =>
        hs ⟨ht.1.trans gt,e.trans_lt rt⟩ ⟨mem_range_self i,gt.ne'⟩
      filter_upwards [(hc i).preimage_mem_nhds (Ioi_mem_nhds rf)] with x hx
      exact ⟨fun _ => gt.le,fun hy => (hy.asymm hx).elim⟩
  constructor
  · intro emp
    filter_upwards [h] with x hx b hb
    obtain ⟨i,_⟩ := (hx.2.2 b).mp hb
    exact emp _ ((he _).mpr ⟨i,rfl⟩)
  intro b hb
  obtain ⟨i,rfl⟩ := (he b).mp hb
  obtain ⟨l,r,hl,hr,e⟩ := cuts (f i a)
  refine ⟨⟨l,r,hl,hr,f i,rfl,?_⟩,?_,?_,?_⟩
  · filter_upwards [h,e,(hc i).preimage_mem_nhds (Ioo_mem_nhds hl hr)] with x hx ex hi
    refine ⟨hx.1 i,fun y => ⟨?_,?_⟩⟩
    · rintro ⟨hy,ly,yr⟩
      obtain ⟨j,rfl⟩ := (hx.2.2 y).mp hy
      rw [hm.injective (le_antisymm ((ex j).2 yr) ((ex j).1 ly))]
    · rintro rfl
      exact ⟨(hx.2.2 _).mpr ⟨i,rfl⟩,hi⟩
  · intro bot
    refine ⟨r,hr,?_⟩
    filter_upwards [h,e] with x hx ex y hy yr z hz
    obtain ⟨j,rfl⟩ := (hx.2.2 y).mp hy
    obtain ⟨p,rfl⟩ := (hx.2.2 z).mp hz
    exact hx.2.1.monotone (hm.le_iff_le.mp (((ex j).2 yr).trans (bot _ ((he _).mpr ⟨p,rfl⟩))))
  · intro top
    refine ⟨l,hl,?_⟩
    filter_upwards [h,e] with x hx ex y hy ly z hz
    obtain ⟨j,rfl⟩ := (hx.2.2 y).mp hy
    obtain ⟨p,rfl⟩ := (hx.2.2 z).mp hz
    exact hx.2.1.monotone (hm.le_iff_le.mp ((top _ ((he _).mpr ⟨p,rfl⟩)).trans ((ex j).1 ly)))
  · intro c hc' _ g
    obtain ⟨_,t,_,ct,d⟩ := cuts c
    refine ⟨l,t,hl,ct,?_⟩
    filter_upwards [h,e,d] with x hx ex dx y hy z hz ly zt u hu yu
    obtain ⟨j,rfl⟩ := (hx.2.2 y).mp hy
    obtain ⟨p,rfl⟩ := (hx.2.2 z).mp hz
    obtain ⟨q,rfl⟩ := (hx.2.2 u).mp hu
    exact hx.2.1.monotone (hm.le_iff_le.mp (((dx p).2 zt).trans
      (g _ ((he _).mpr ⟨q,rfl⟩) (((ex j).1 ly).trans_lt (hm (hx.2.1.lt_iff_lt.mp yu))))))
end


lemma sufficient (fin : (S a).Finite) (h : Test S a) : RegularFiber S a := by
  classical
  let := fin.fintype
  have g (b : S a) : ∃ f : X → M, f a = b.val ∧
      ∀ᶠ x in 𝓝 a, ContinuousAt f x ∧ f x ∈ S x := by
    obtain ⟨_,_,_,_,f,eq,hf⟩ := (h.2 _ b.property).1
    exact ⟨f,eq,hf.mono fun _ hx => ⟨hx.1,((hx.2 _).mpr rfl).1⟩⟩
  choose f eq hf using g
  have hc (b : S a) := (hf b).self_of_nhds.1
  have tails : ∀ᶠ x in 𝓝 a, ∀ b : S a,
      (bottom (S a) b → bottom (S x) (f b x)) ∧
      (upper (S a) b → upper (S x) (f b x)) := by
    refine eventually_all.mpr fun b => Eventually.and ?_ ?_
    · by_cases hb : bottom (S a) b
      · obtain ⟨r,br,e⟩ := (h.2 _ b.property).2.1 hb
        rw [← eq b] at br
        filter_upwards [hf b,e,(hc b).preimage_mem_nhds (Iio_mem_nhds br)] with x hx ex xr _
        exact ex _ hx.2 xr
      exact Eventually.of_forall fun _ he => (hb he).elim
    · by_cases hb : upper (S a) b
      · obtain ⟨l,lb,e⟩ := (h.2 _ b.property).2.2.1 hb
        rw [← eq b] at lb
        filter_upwards [hf b,e,(hc b).preimage_mem_nhds (Ioi_mem_nhds lb)] with x hx ex xl _
        exact ex _ hx.2 xl
      exact Eventually.of_forall fun _ he => (hb he).elim
  have pairs : ∀ᶠ x in 𝓝 a, ∀ b c : S a, b < c → f b x < f c x ∧
      (gap (S a) b c → gap (S x) (f b x) (f c x)) := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun c => ?_
    by_cases lt : b < c
    · have lt' : f b a < f c a := by rw [eq,eq]; exact lt
      have e := (hc b).eventually_lt (hc c) lt'
      by_cases gp : gap (S a) b c
      · obtain ⟨l,r,lb,cr,d⟩ := (h.2 _ b.property).2.2.2 _ c.property lt gp
        rw [← eq b] at lb
        rw [← eq c] at cr
        filter_upwards [e,d,hf b,hf c,(hc b).preimage_mem_nhds (Ioi_mem_nhds lb),
          (hc c).preimage_mem_nhds (Iio_mem_nhds cr)] with x ex dx bx cx lx rx _
        exact ⟨ex,fun _ => dx _ bx.2 _ cx.2 lx rx⟩
      exact e.mono fun _ ex _ => ⟨ex,fun hg => (gp hg).elim⟩
    exact Eventually.of_forall fun _ he => (lt he).elim
  let e := Fintype.orderIsoFinOfCardEq (S a) rfl
  have empty : ∀ᶠ x in 𝓝 a, (∀ b, b ∉ S a) → ∀ b, b ∉ S x := by
    by_cases he : ∀ b, b ∉ S a
    · exact (h.1 he).mono fun _ hx _ => hx
    exact Eventually.of_forall fun _ hn => (he hn).elim
  refine ⟨_,fun i => f (e i),?_⟩
  filter_upwards [eventually_all.mpr hf,tails,pairs,empty] with x hx tx px ex
  have mono : StrictMono (fun b => f b x) := fun b c lt => (px b c lt).1
  refine ⟨fun i => (hx _).1,mono.comp e.strictMono,fun y => ⟨?_,?_⟩⟩
  · intro hy
    by_contra hn
    have ne (b : S a) : y ≠ f b x := fun he => hn ⟨e.symm b,by rwa [e.apply_symm_apply]⟩
    have someB : (univ : Set (S a)).Nonempty := by
      by_contra nn
      exact ex (fun b hb => nn ⟨⟨b,hb⟩,trivial⟩) y hy
    have lo : {b : S a | f b x < y}.Nonempty := by
      obtain ⟨b,_,m⟩ := exists_min_image _ id (finite_univ) someB
      exact ⟨b,lt_of_le_of_ne ((tx b).1 (fun z hz => m ⟨z,hz⟩ trivial) y hy) (ne b).symm⟩
    have up : {c : S a | y < f c x}.Nonempty := by
      obtain ⟨c,_,m⟩ := exists_max_image _ id (finite_univ) someB
      exact ⟨c,lt_of_le_of_ne ((tx c).2 (fun z hz => m ⟨z,hz⟩ trivial) y hy) (ne c)⟩
    obtain ⟨b,by',mb⟩ := exists_max_image _ id (toFinite _) lo
    obtain ⟨c,yc,mc⟩ := exists_min_image _ id (toFinite _) up
    have bc := mono.lt_iff_lt.mp (lt_trans by' yc)
    apply (show y < f c x from yc).not_ge
    refine (px b c bc).2 ?_ y hy by'
    intro z hz bz
    let d : S a := ⟨z,hz⟩
    rcases lt_or_gt_of_ne (ne d) with lt | gt
    · exact mc d lt
    · exact (bz.not_ge (show d ≤ b from mb d gt)).elim
  · rintro ⟨i,rfl⟩
    exact (hx _).2


variable {ι κ : Type} {n m : ℕ}
lemma existsTuple {R : (ι → M) → (κ → M) → Prop} [Finite κ]
    (h : Form L A (fun v : ι ⊕ κ → M => R (v ∘ Sum.inl) (v ∘ Sum.inr))) :
    Form L A (fun v => ∃ x, R v x) := by
  unfold Form at *
  exact h.exists_of_finite

lemma forallTuple {R : (ι → M) → (κ → M) → Prop} [Finite κ]
    (h : Form L A (fun v : ι ⊕ κ → M => R (v ∘ Sum.inl) (v ∘ Sum.inr))) :
    Form L A (fun v => ∀ x, R v x) := by
  unfold Form at *
  exact h.forall_of_finite

lemma everyF [Finite κ] {P : (ι → M) → κ → Prop}
    (h : ∀ i, Form L A (fun v => P v i)) : Form L A (fun v => ∀ i, P v i) := by
  unfold Form at *
  convert definable_iInter_of_finite h using 1
  ext; simp

lemma nearF [Finite ι] (o : OMinimal L M) {g : (ι → M) → Power M m}
    (hg : A.DefinableMap L g) {R : (ι → M) → Power M m → Prop}
    (h : Form L A (fun v : ι ⊕ Fin m → M => R (v ∘ Sum.inl) (v ∘ Sum.inr))) :
    Form L A (fun v => ∀ᶠ x in 𝓝 (g v), R v x) := by
  obtain ⟨_,_,hl,hu,_⟩ := o.1
  let box := fun l r x : Power M m => ∀ i, l i < x i ∧ x i < r i
  have eq : (fun v => ∀ᶠ x in 𝓝 (g v), R v x) =
      fun v => ∃ l r, box l r (g v) ∧ ∀ x, box l r x → R v x := by
    funext v
    apply propext
    rw [nhds_pi]
    constructor
    · intro he
      obtain ⟨I,_,t,ht,hs⟩ := mem_pi.mp he
      choose l r hm sub using fun i => mem_nhds_iff_exists_Ioo_subset.mp (ht i)
      exact ⟨l,r,hm,fun _ hx => hs (fun i _ => sub i (hx i))⟩
    · rintro ⟨l,r,hm,hs⟩
      exact (eventually_pi (p := fun i y => l i < y ∧ y < r i)
        fun i => Ioo_mem_nhds (hm i).1 (hm i).2).mono hs
  rw [eq]
  have cmp {τ : Type} {f g : (τ → M) → M} (hf : A.DefinableFun L f)
      (hg : A.DefinableFun L g) : Form L A fun v => f v < g v := by
    have hd : A.Definable L {v : Fin 2 → M | v 0 < v 1} :=
      Definable.mono o.1.2.2.2.2 (empty_subset _)
    exact hd.preimage_map (F := fun v => ![f v,g v]) (by simp [DefinableMap,hf,hg])
  apply existsTuple
  apply existsTuple
  apply conjF
  · unfold box
    apply everyF
    intro i
    have di := (hg i).comp (g := fun v : (ι ⊕ Fin m) ⊕ Fin m → M =>
      (v ∘ Sum.inl) ∘ Sum.inl) (fun _ => DefinableFun.proj L)
    exact conjF (cmp (DefinableFun.proj L) di) (cmp di (DefinableFun.proj L))
  apply forallTuple
  apply impF
  · unfold box
    apply everyF
    intro i
    exact conjF (ltF o _ _) (ltF o _ _)
  exact Definable.preimage_comp (Sum.elim (fun j => Sum.inl (Sum.inl (Sum.inl j))) Sum.inr) h


def uniqueNear (S : X → Set M) (l r : M) (x : X) :=
  (∃ y ∈ S x, l < y ∧ y < r) ∧
  ∀ y ∈ S x, l < y → y < r →
    (∀ z ∈ S x, l < z → z < r → y ≤ z) ∧
    ∀ s t, s < y → y < t → ∀ᶠ u in 𝓝 x, ∀ z ∈ S u, l < z → z < r → s < z ∧ z < t

lemma graphIff [NoMinOrder M] [NoMaxOrder M] {b : M} :
    graphAt S a b ↔ b ∈ S a ∧ ∃ l r, l < b ∧ b < r ∧ ∀ᶠ x in 𝓝 a, uniqueNear S l r x := by
  constructor
  · rintro ⟨l,r,lb,br,f,eq,h⟩
    refine ⟨((h.self_of_nhds.2 b).mpr eq.symm).1,l,r,lb,br,?_⟩
    filter_upwards [h,eventually_eventually_nhds.mpr h] with x hx hn
    refine ⟨⟨_,(hx.2 _).mpr rfl⟩,?_⟩
    intro y hy ly yr
    rw [(hx.2 y).mp ⟨hy,ly,yr⟩]
    refine ⟨fun z hz lz zr => ((hx.2 z).mp ⟨hz,lz,zr⟩).ge,?_⟩
    intro s t sy yt
    filter_upwards [hn,hx.1.preimage_mem_nhds (Ioo_mem_nhds sy yt)] with u hu hm z hz lz zr
    rwa [(hu.2 z).mp ⟨hz,lz,zr⟩]
  · rintro ⟨hb,l,r,lb,br,h⟩
    classical
    let f (x : X) := if p : uniqueNear S l r x then p.1.choose else b
    have spec (x : X) (p : uniqueNear S l r x) :
        ∀ y, (y ∈ S x ∧ l < y ∧ y < r) ↔ y = f x := by
      have q : f x ∈ S x ∧ l < f x ∧ f x < r := by
        simp only [f,dite_eq_left p]
        exact p.1.choose_spec
      intro y
      refine ⟨fun ⟨hy,ly,yr⟩ => ?_,fun e => e.symm ▸ q⟩
      exact le_antisymm ((p.2 y hy ly yr).1 _ q.1 q.2.1 q.2.2)
        ((p.2 _ q.1 q.2.1 q.2.2).1 y hy ly yr)
    refine ⟨l,r,lb,br,f,((spec a h.self_of_nhds b).mp ⟨hb,lb,br⟩).symm,?_⟩
    filter_upwards [h,eventually_eventually_nhds.mpr h] with x hx hn
    refine ⟨tendsto_def.mpr ?_,spec x hx⟩
    intro U hU
    obtain ⟨s,t,st,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    obtain ⟨hy,ly,yr⟩ := (spec x hx _).mpr rfl
    filter_upwards [hn,(hx.2 _ hy ly yr).2 s t st.1 st.2] with u hu d
    obtain ⟨hz,lz,zr⟩ := (spec u hu _).mpr rfl
    exact sub (d _ hz lz zr)

variable {R : Power M n → Power M m → Set M}

def FamilyDef (L : Language.{u,v}) {M : Type w} [L.Structure M] (A : Set M)
    (R : Power M n → Power M m → Set M) :=
  ∀ {τ : Type} {p : (τ → M) → Power M n} {q : (τ → M) → Power M m} {i : τ},
    A.DefinableMap L p → A.DefinableMap L q → Form L A (fun v => v i ∈ R (p v) (q v))

lemma uniqueF [Finite ι] (o : OMinimal L M) (d : FamilyDef L A R)
    {p : (ι → M) → Power M n} {q : (ι → M) → Power M m}
    (hp : A.DefinableMap L p) (hq : A.DefinableMap L q) (l r : ι) :
    Form L A (fun v => uniqueNear (R (p v)) (v l) (v r) (q v)) := by
  unfold uniqueNear
  unfold FamilyDef at d
  have cp {τ : Type} {k : ℕ} {f : (ι → M) → Power M k} {g : (τ → M) → ι → M}
      (hf : A.DefinableMap L f) (hg : A.DefinableMap L g) :
      A.DefinableMap L (fun v => f (g v)) := fun i => (hf i).comp hg
  let := Fintype.ofFinite ι
  repeat' first | exact ltF o _ _ | exact leF o _ _ | apply d | apply conjF | apply impF | apply allF | apply exF | apply nearF o | apply cp hp | apply cp hq | exact fun _ => DefinableFun.proj L

set_option maxHeartbeats 1200000 in
lemma regularF [Finite ι] (o : OMinimal L M) (d : FamilyDef L A R)
    {p : (ι → M) → Power M n} {q : (ι → M) → Power M m}
    (hp : A.DefinableMap L p) (hq : A.DefinableMap L q)
    (fin : ∀ v, (R (p v) (q v)).Finite) :
    Form L A (fun v => RegularFiber (R (p v)) (q v)) := by
  obtain ⟨_,dense,lo,hi,_⟩ := o.1
  have eq (v : ι → M) : RegularFiber (R (p v)) (q v) ↔ Test (R (p v)) (q v) :=
    ⟨necessary,sufficient (fin v)⟩
  simp only [eq,Test,graphIff,bottom,upper,gap]
  have cp {τ : Type} {k : ℕ} {f : (ι → M) → Power M k} {g : (τ → M) → ι → M}
      (hf : A.DefinableMap L f) (hg : A.DefinableMap L g) :
      A.DefinableMap L (fun v => f (g v)) := fun i => (hf i).comp hg
  let := Fintype.ofFinite ι
  unfold FamilyDef at d
  repeat' first | exact ltF o _ _ | exact leF o _ _ | apply uniqueF o d | apply d | apply negF | apply conjF | apply impF | apply allF | apply exF | apply nearF o | apply cp hp | apply cp hq | exact fun _ => DefinableFun.proj L

lemma snocDef {g : (ι → M) → Power M m} {f : (ι → M) → M}
    (hg : A.DefinableMap L g) (hf : A.DefinableFun L f) :
    A.DefinableMap L (fun v => (Fin.snoc (g v) (f v) : Power M (m+1))) := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using hf
  | cast j => simpa only [Fin.snoc_castSucc] using hg j

end RF
open RF
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
  [TopologicalSpace M] [OrderTopology M] {A : Set M} {m n : ℕ}

theorem regularDefinable (o : OMinimal L M) {A : Set M} {m : ℕ}
    {Y : Set (Power M (m+1))} (d : A.Definable L Y) (fin : ∀ x, (vertical Y x).Finite) :
    A.Definable L {x | RegularFiber (vertical Y) x} := by
  apply regularF (R := fun _ : Power M m => vertical Y) (p := id) (q := id) o _ _ _ fin
  all_goals try exact fun _ => DefinableFun.proj L
  intro τ p q i _ hq
  exact d.preimage_map (snocDef hq (DefinableFun.proj (i := i) L))


namespace RF
variable {Y : Set (Power M (m+1))} {k : ℕ} {ι : Type}

def lists (T : Set M) (t : Power M k) := StrictMono t ∧ range t = T

lemma sorted (T : Set M) (ht : T.Finite) (h : T.ncard = k) :
    ∃ t : Power M k, lists T t := by
  have e := (ncard_eq_toFinset_card T ht).symm.trans h
  exact ⟨_,(ht.toFinset.orderEmbOfFin e).strictMono,by simp⟩

lemma length_eq {T : Set M} {t : Power M k} (h : lists T t) : T.ncard = k := by
  rw [← h.2,ncard_range_of_injective h.1.injective]
  simp

lemma eqF (i j : ι) : Form L A (fun v => v i = v j) :=
  binaryF (R := (· = ·)) (Definable.diagonal L A) i j

lemma listsF (o : OMinimal L M) (d : A.Definable L Y) (g : Fin m → ι) (t : Fin k → ι) :
    Form L A (fun v => lists (vertical Y (v ∘ g)) (v ∘ t)) := by
  have mem {τ : Type} (p : Fin m → τ) (i : τ) :
      Form L A (fun v => v i ∈ vertical Y (v ∘ p)) :=
    d.preimage_map (snocDef (g := fun v => v ∘ p) (fun _ => DefinableFun.proj L)
      (DefinableFun.proj (i := i) L))
  have e (T : Set M) (f : Power M k) : lists T f ↔
      (∀ p : {p : Fin k × Fin k // p.1 < p.2}, f p.val.1 < f p.val.2) ∧
      (∀ i, f i ∈ T) ∧ (∀ y ∈ T, ¬ ∀ i, ¬ y = f i) := by
    simp only [not_forall,not_not]
    constructor
    · rintro ⟨hm,rfl⟩
      exact ⟨fun p => hm p.property,mem_range_self,fun _ ⟨i,hi⟩ => ⟨i,hi.symm⟩⟩
    · rintro ⟨hm,hi,he⟩
      exact ⟨fun i j ij => hm ⟨(i,j),ij⟩,Subset.antisymm (range_subset_iff.mpr hi)
        (fun y hy => (he y hy).imp fun _ h => h.symm)⟩
  simp only [e]
  refine conjF (everyF fun i => ltF o _ _) (conjF (everyF fun i => mem g (t i)) ?_)
  apply allF
  exact impF (mem (Sum.inl ∘ g) (.inr ())) (negF (everyF fun i => negF (eqF _ _)))

def sizeSet (Y : Set (Power M (m+1))) (k : ℕ) := {x | (vertical Y x).ncard = k}

lemma sizeDef (o : OMinimal L M) (d : A.Definable L Y)
    (fin : ∀ x, (vertical Y x).Finite) (k : ℕ) : A.Definable L (sizeSet Y k) := by
  have e : sizeSet Y k = {x | ∃ t : Power M k, lists (vertical Y x) t} := by
    ext x
    exact ⟨sorted _ (fin x),fun ⟨_,h⟩ => length_eq h⟩
  rw [e]
  exact existsTuple (R := fun x (t : Power M k) => lists (vertical Y x) t)
    (listsF o d Sum.inl Sum.inr)

lemma sortedMaps [Nonempty M] (o : OMinimal L M) (d : A.Definable L Y)
    (fin : ∀ x, (vertical Y x).Finite) (k : ℕ) :
    ∃ f : Fin k → Power M m → M, (∀ i, DefScalar L A (sizeSet Y k) (f i)) ∧
      ∀ x ∈ sizeSet Y k, lists (vertical Y x) (fun i => f i x) := by
  classical
  let t (x : Power M m) := if h : x ∈ sizeSet Y k then (sorted _ (fin x) (k := k) h).choose
    else fun _ => Classical.arbitrary M
  have ht (x) (hx : x ∈ sizeSet Y k) : lists (vertical Y x) (t x) := by
    simp only [t,dite_eq_left hx]
    exact (sorted _ (fin x) (k := k) hx).choose_spec
  refine ⟨fun i x => t x i,fun i => ?_,ht⟩
  have e : scalarGraph (sizeSet Y k) (fun x => t x i) =
      {v | ∃ s : Power M k, lists (vertical Y (baseTuple v)) s ∧ v (Fin.last m) = s i} := by
    ext v
    constructor
    · rintro ⟨hv,he⟩
      exact ⟨_,ht _ hv,he⟩
    · rintro ⟨s,hs,he⟩
      have h := ht _ (length_eq hs)
      have eq := (hs.1.range_inj_of_wellFoundedLT h.1).mp (hs.2.trans h.2.symm)
      exact ⟨length_eq hs,he.trans (congrFun eq i)⟩
  unfold DefScalar
  rw [e]
  change Form L A (fun v => ∃ s : Power M k, lists (vertical Y (baseTuple v)) s ∧ v (Fin.last m) = s i)
  apply existsTuple
  exact conjF (listsF o d (Sum.inl ∘ Fin.castSucc) Sum.inr) (eqF _ _)



lemma avoidND {X : Type*} [TopologicalSpace X] {U E : Set X}
    (ho : IsOpen U) (hu : U.Nonempty) (h : IsNowhereDense E) :
    (U ∩ (closure E)ᶜ).Nonempty := by
  by_contra hn
  have sub : U ⊆ closure E := fun x hx => Classical.byContradiction fun ex => hn ⟨x,hx,ex⟩
  have s := interior_maximal sub ho
  rw [show interior (closure E) = ∅ from h] at s
  exact (s hu.choose_spec).elim

lemma openCell (o : OMinimal L M) {P : Set (Set (Power M m))} (hp : PartitionByCells L A P)
    {U : Set (Power M m)} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ C ∈ P, IsOpen C ∧ (U ∩ C).Nonempty := by
  let Q := {C ∈ P | ¬ IsOpen C}
  have fin : Q.Finite := hp.1.subset fun _ h => h.1
  have nd : IsNowhereDense (⋃₀ Q) := by
    let := fin.fintype
    rw [sUnion_eq_iUnion]
    apply IsNowhereDense.iUnion
    intro C
    obtain ⟨F,hF⟩ := hp.2.2.2 _ C.property.1
    obtain ⟨_,_,_,op,nd⟩ := cellTopology o hF
    exact nd (fun e => C.property.2 (op e))
  obtain ⟨x,hx,nx⟩ := avoidND ho hu nd
  have hx' : x ∈ ⋃₀ P := hp.2.1.symm ▸ mem_univ _
  obtain ⟨C,hC,xc⟩ := mem_sUnion.mp hx'
  refine ⟨C,hC,?_,x,hx,xc⟩
  exact Classical.byContradiction fun hn =>
    nx (subset_closure (mem_sUnion_of_mem xc (show C ∈ Q from ⟨hC,hn⟩)))

lemma boundedOpen (o : OMinimal L M) (hd : decompositionAt L A m) (d : A.Definable L Y)
    (fin : ∀ x, (vertical Y x).Finite) {U : Set (Power M m)} (ho : IsOpen U)
    (hu : U.Nonempty) (N : ℕ) (bound : ∀ x ∈ U, (vertical Y x).ncard ≤ N) :
    (U ∩ {x | RegularFiber (vertical Y) x}).Nonempty := by
  obtain ⟨ne,_,_,_,_⟩ := o.1
  choose f df hf using sortedMaps o d fin
  let D := fun i : Fin (N+1) => sizeSet Y i.val
  let g := fun i : Σ k : Fin (N+1), Fin k.val => (D i.1,f i.1.val i.2)
  obtain ⟨P,hp,co,cg⟩ := hd (range D) (range g) (finite_range _) (finite_range _)
    (by rintro _ ⟨i,rfl⟩; exact sizeDef o d fin _) (by rintro _ ⟨i,rfl⟩; exact df _ _)
  have part : PartitionByCells L A P := by
    cases m with
    | zero => exact hp
    | succ m => exact hp.1
  obtain ⟨C,hC,op,x,hx,xc⟩ := openCell o part ho hu
  let k : Fin (N+1) := ⟨_,Nat.lt_succ_of_le (bound x hx)⟩
  have sub : C ⊆ D k := by
    obtain ⟨Q,hQ,e⟩ := co _ (mem_range_self k)
    have xd : x ∈ D k := rfl
    rw [e] at xd ⊢
    obtain ⟨B,hB,xb⟩ := mem_sUnion.mp xd
    rw [part.2.2.1.elim hC (hQ hB) (not_disjoint_iff.mpr ⟨x,xc,xb⟩)]
    exact subset_sUnion_of_mem hB
  refine ⟨x,hx,k.val,f k.val,?_⟩
  filter_upwards [op.mem_nhds xc] with y hy
  have hl := hf k.val y (sub hy)
  refine ⟨fun i => ?_,hl.1,fun z => ?_⟩
  · have cc : ContinuousOn (f k.val i) C :=
      (cg _ (mem_range_self (f := g) ⟨k,i⟩)).2 C hC sub
    exact cc.continuousAt (op.mem_nhds hy)
  · change z ∈ vertical Y y ↔ _
    rw [← hl.2]
    exact ⟨fun ⟨i,hi⟩ => ⟨i,hi.symm⟩,fun ⟨i,hi⟩ => ⟨i,hi.symm⟩⟩


lemma pullRegular {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {S : X → Set M} {f : Z → X} (hf : Continuous f) {a : Z}
    (h : RegularFiber S (f a)) : RegularFiber (fun z => S (f z)) a := by
  obtain ⟨k,g,hg⟩ := h
  refine ⟨k,fun i => g i ∘ f,?_⟩
  filter_upwards [hf.continuousAt.eventually hg] with z hz
  exact ⟨fun i => (hz.1 i).comp hf.continuousAt,hz.2⟩

lemma localSize {X : Type*} [TopologicalSpace X] {S : X → Set M} {a : X}
    (h : RegularFiber S a) : ∀ᶠ x in 𝓝 a, (S x).ncard = (S a).ncard := by
  obtain ⟨k,g,hg⟩ := h
  have he : ∀ᶠ x in 𝓝 a, (S x).ncard = k := by
    filter_upwards [hg] with x hx
    refine length_eq (t := fun i => g i x) ⟨hx.2.1,?_⟩
    ext y
    rw [hx.2.2]
    exact ⟨fun ⟨i,hi⟩ => ⟨i,hi.symm⟩,fun ⟨i,hi⟩ => ⟨i,hi.symm⟩⟩
  exact he.mono fun _ hx => hx.trans he.self_of_nhds.symm

open Planar in
lemma lineRegular (o : OMinimal L M) {T : Set (M × M)} (d : A.Definable₂ L T)
    (fin : ∀ x : M, {y | (x,y) ∈ T}.Finite) :
    {a | ¬ RegularFiber (fun x : M => {y | (x,y) ∈ T}) a}.Finite := by
  obtain ⟨ne,dense,lo,hi,_⟩ := o.1
  apply (finiteBadBases o d fin).subset
  intro a ha
  obtain ⟨k,init,_,_,⟨he,_⟩ | ⟨μ,_,hm⟩⟩ := badHeight o d fin a
  · exfalso
    apply ha
    refine ⟨k,fun i => branch T i.val,?_⟩
    filter_upwards [initialNear init,he] with x hx ex
    refine ⟨fun i => (hx i i.isLt).2,?_,?_⟩
    · intro i j ij
      exact earlier fin (show i.val < j.val from ij) (least fin (hx j j.isLt).1).1
    · intro y
      exact (ex y).trans ⟨fun ⟨i,ik,eq⟩ => ⟨⟨i,ik⟩,eq⟩,fun ⟨i,eq⟩ => ⟨i,i.isLt,eq⟩⟩
  · exact ⟨μ,hm.1⟩

abbrev joinTuple (z : Power M n) (r : M) : Power M (n+1) := Fin.snoc z r

lemma joinCont : Continuous (fun p : Power M n × M => joinTuple p.1 p.2) := by
  apply continuous_pi
  intro i
  cases i using Fin.lastCases with
  | last => simpa only [joinTuple,Fin.snoc_last] using
      (continuous_snd : Continuous (fun p : Power M n × M => p.2))
  | cast j => simpa only [joinTuple,Fin.snoc_castSucc,Function.comp_def] using
      (continuous_apply j).comp (continuous_fst : Continuous (fun p : Power M n × M => p.1))

lemma fixedDef {z : Power M n} {τ : Type} :
    (univ : Set M).DefinableMap L (fun _ : τ → M => z) :=
  fun _ => L.definableFun_const _ (mem_univ _)

variable {W : Set (Power M (n+1+1))}

def sliced (W : Set (Power M (n+1+1))) (x : Power M (n+1)) :=
  RegularFiber (fun t : Power M 1 => vertical W (joinTuple (baseTuple x) (t 0)))
    (fun _ => x (Fin.last n))

lemma slicedDef (o : OMinimal L M) (d : A.Definable L W)
    (fin : ∀ x, (vertical W x).Finite) :
    A.Definable L {x | sliced W x} := by
  refine regularF (R := fun z (t : Power M 1) => vertical W (joinTuple z (t 0)))
    (p := baseTuple) (q := fun x _ => x (Fin.last n)) o ?_
    (fun _ => DefinableFun.proj L) (fun _ => DefinableFun.proj L) (fun _ => fin _)
  intro τ p q i hp hq
  exact d.preimage_map (snocDef (snocDef hp (hq 0)) (DefinableFun.proj (i := i) L))

lemma slicedJoin (z : Power M n) (r : M) :
    sliced W (joinTuple z r) ↔ RegularFiber (fun t : M => vertical W (joinTuple z t)) r := by
  have e : baseTuple (joinTuple z r) = z := by
    funext i
    simp [baseTuple,joinTuple]
  unfold sliced
  rw [e,show joinTuple z r (Fin.last n) = r by simp [joinTuple] ]
  constructor
  · exact pullRegular (S := fun t : Power M 1 => vertical W (joinTuple z (t 0)))
      (f := fun t _ => t) (continuous_pi fun _ => continuous_id)
  · exact pullRegular (S := fun t : M => vertical W (joinTuple z t)) (f := fun v : Power M 1 => v 0) (a := fun _ => r) (continuous_apply 0)


lemma slicedSmall (o : OMinimal L M) (d : A.Definable L W)
    (fin : ∀ x, (vertical W x).Finite) :
    interior {x | ¬ sliced W x} = ∅ := by
  obtain ⟨ne,dense,lo,hi,_⟩ := o.1
  apply eq_empty_of_forall_notMem
  intro x hx
  let z := baseTuple x
  let r := x (Fin.last n)
  let T := {p : M × M | p.2 ∈ vertical W (joinTuple z p.1)}
  have dt : (univ : Set M).Definable₂ L T :=
    (d.mono (subset_univ _)).preimage_map
      (snocDef (snocDef (fixedDef (z := z)) (DefinableFun.proj (i := (0 : Fin 2)) L))
        (DefinableFun.proj (i := (1 : Fin 2)) L))
  have small := lineRegular o dt (fun t => fin (joinTuple z t))
  have c : Continuous (joinTuple z) := joinCont.comp (f := fun t : M => (z,t)) (continuous_const.prodMk continuous_id)
  have e : joinTuple z r = x := Fin.snoc_init_self x
  have h : ∀ᶠ t in 𝓝 r, ¬ sliced W (joinTuple z t) :=
    c.continuousAt.preimage_mem_nhds (x := r) (t := {x | ¬ sliced W x})
      (by rw [e]; exact mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨a,b,hm,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  exact infI (hm.1.trans hm.2) (small.subset fun t ht he => sub ht ((slicedJoin z t).mpr he))

lemma uniformSlice (d : A.Definable L W)
    (fin : ∀ x, (vertical W x).Finite)
    (lower : uniformFinitenessAt L (univ : Set M) n) (r : M) :
    ∃ N : ℕ, ∀ z : Power M n, (vertical W (joinTuple z r)).ncard ≤ N := by
  let T := {x : Power M (n+1) | x (Fin.last n) ∈ vertical W (joinTuple (baseTuple x) r)}
  have dt : (univ : Set M).Definable L T :=
    (d.mono (subset_univ _)).preimage_map
      (snocDef (snocDef (g := baseTuple) (fun _ => DefinableFun.proj L)
        (L.definableFun_const _ (mem_univ r))) (DefinableFun.proj (i := Fin.last n) L))
  obtain ⟨N,hN⟩ := lower T dt
  refine ⟨N,fun z => ?_⟩
  have eq : {y : M | Fin.snoc z y ∈ T} = vertical W (joinTuple z r) := by
    ext y
    have e : baseTuple (joinTuple z y) = z := by funext i; simp [baseTuple,joinTuple]
    change joinTuple z y (Fin.last n) ∈ vertical W (joinTuple (baseTuple (joinTuple z y)) r) ↔ _
    rw [e]; simp [joinTuple]
  have h := hN z
  dsimp only at h
  rw [eq] at h
  exact h (fin _)


lemma constantSize (o : OMinimal L M) (d : A.Definable L W)
    (fin : ∀ x, (vertical W x).Finite)
    {z : Power M n} {a b r t : M} (hr : r ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (reg : ∀ u ∈ Ioo a b, sliced W (joinTuple z u)) :
    (vertical W (joinTuple z t)).ncard = (vertical W (joinTuple z r)).ncard := by
  let k := (vertical W (joinTuple z r)).ncard
  let D := {u | joinTuple z u ∈ sizeSet W k}
  have dd : (univ : Set M).Definable₁ L D :=
    ((sizeDef o d fin k).mono (subset_univ _)).preimage_map
      (snocDef (fixedDef (z := z)) (DefinableFun.proj (i := (0 : Fin 1)) L))
  have loc : ∀ u ∈ Ioo a b, ∀ᶠ x in 𝓝 u, x ∈ Dᶜ ↔ u ∈ Dᶜ := by
    intro u hu
    filter_upwards [localSize ((slicedJoin z u).mp (reg u hu))] with x hx
    change ¬ (vertical W (joinTuple z x)).ncard = k ↔ ¬ (vertical W (joinTuple z u)).ncard = k
    rw [hx]
  have h := Planar.constantTest (D := Dᶜ) o ordConnected_Ioo (Definable.compl dd)
    loc hr ht (fun hn => hn (show r ∈ D from rfl))
  exact Classical.byContradiction h

lemma localBound (o : OMinimal L M) (hd : decompositionAt L A (n+1))
    (lower : uniformFinitenessAt L (univ : Set M) n)
    (d : A.Definable L W) (fin : ∀ x, (vertical W x).Finite)
    {U : Set (Power M (n+1))} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∃ N : ℕ, ∀ x ∈ V, (vertical W x).ncard ≤ N := by
  obtain ⟨ne,dense,lo,hi,_⟩ := o.1
  let E := {x | ¬ sliced W x}
  have nd : IsNowhereDense E :=
    nowhereDenseAt o hd (Definable.compl (slicedDef o d fin)) (slicedSmall o d fin)
  obtain ⟨x,hx⟩ := avoidND ho hu nd
  let z := baseTuple x
  let r := x (Fin.last n)
  have e : joinTuple z r = x := Fin.snoc_init_self x
  have nh : (fun p : Power M n × M => joinTuple p.1 p.2) ⁻¹' (U ∩ (closure E)ᶜ) ∈ 𝓝 (z,r) :=
    joinCont.continuousAt.preimage_mem_nhds
      ((ho.inter isClosed_closure.isOpen_compl).mem_nhds (show joinTuple z r ∈ _ by rwa [e]))
  obtain ⟨B,hB,J,hJ,sub⟩ := mem_nhds_prod_iff.mp nh
  obtain ⟨a,b,hr,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hJ
  let V := {y : Power M (n+1) | baseTuple y ∈ interior B ∧ y (Fin.last n) ∈ Ioo a b}
  have cont : Continuous (baseTuple : Power M (n+1) → Power M n) :=
    continuous_pi fun i => continuous_apply i.castSucc
  have inside (y : Power M (n+1)) (hy : y ∈ V) (t : M) (ht : t ∈ Ioo a b) :
      joinTuple (baseTuple y) t ∈ U ∩ (closure E)ᶜ :=
    sub (show (baseTuple y,t) ∈ B ×ˢ J from ⟨interior_subset hy.1,hI ht⟩)
  obtain ⟨N,hN⟩ := uniformSlice d fin lower r
  refine ⟨V,?_,(isOpen_interior.preimage cont).inter (isOpen_Ioo.preimage (continuous_apply _)),
    ⟨x,mem_interior_iff_mem_nhds.mpr hB,hr⟩,N,?_⟩
  · intro y hy
    have h := (inside y hy _ hy.2).1
    rwa [show joinTuple (baseTuple y) (y (Fin.last n)) = y from Fin.snoc_init_self y] at h
  · intro y hy
    have h := constantSize o d fin (z := baseTuple y) hr hy.2
      (fun t ht => Classical.byContradiction fun hn => (inside y hy t ht).2 (subset_closure hn))
    rw [show joinTuple (baseTuple y) (y (Fin.last n)) = y from Fin.snoc_init_self y] at h
    exact h.le.trans (hN _)

end RF

theorem regularDense (o : OMinimal L M) {A : Set M} {m : ℕ} (hm : 2 ≤ m)
    (hd : decompositionAt L A m)
    (lower : ∀ n < m, uniformFinitenessAt L (univ : Set M) n)
    {Y : Set (Power M (m+1))} (d : A.Definable L Y) (fin : ∀ x, (vertical Y x).Finite) :
    Dense {x | RegularFiber (vertical Y) x} := by
  cases m with
  | zero => exact absurd hm (by decide)
  | succ n =>
    apply dense_iff_inter_open.mpr
    intro U ho hu
    obtain ⟨V,sub,hv,ne,N,b⟩ := localBound o hd (lower n (Nat.lt_succ_self n)) d fin ho hu
    obtain ⟨x,hx,reg⟩ := boundedOpen o hd d fin hv ne N b
    exact ⟨x,sub hx,reg⟩

end JointFoundations.FND03

