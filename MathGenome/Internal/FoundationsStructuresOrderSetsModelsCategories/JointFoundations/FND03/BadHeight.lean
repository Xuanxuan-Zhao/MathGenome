import Mathlib.Topology.Order.DenselyOrdered
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Unary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.BadHeight
import Mathlib.Topology.Order.LeftRight

set_option linter.unusedSectionVars false
open Set FirstOrder Filter
open scoped Topology
universe u v w
namespace JointFoundations.FND03
open Unary Planar
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
  {A : Set M} {Y : Set (M × M)} {n k : ℕ} {x y a b : M}
namespace Planar

lemma subRest (h : n ≤ k) : rest Y k x ⊆ rest Y n x := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => intro y hy; rw [rest] at hy; exact ih hy.1

lemma orig (h : y ∈ rest Y k x) : (x,y) ∈ Y := subRest (Nat.zero_le k) h

variable (hf : ∀ x : M, {y | (x,y) ∈ Y}.Finite)
include hf in
lemma finiteRest (k : ℕ) (x : M) : (rest Y k x).Finite :=
  (hf x).subset (fun _ h => orig h)

include hf in
lemma least (h : x ∈ dom Y n) : IsLeast (rest Y n x) (branch Y n x) := by
  obtain ⟨y,hy,hm⟩ := exists_min_image _ id (finiteRest hf n x) h
  have e : ∃ z, IsLeast (rest Y n x) z := ⟨y,hy,fun _ hz => hm _ hz⟩
  unfold branch
  rw [dite_eq_left e]
  exact e.choose_spec

lemma restDef (o : OMinimal L M) (h : A.Definable₂ L Y) (n : ℕ) :
    A.Definable₂ L {p | p.2 ∈ rest Y n p.1} := by
  induction n with
  | zero => exact h
  | succ n ih =>
    change Form L A (fun v : Fin 2 → M => v 1 ∈ rest Y n (v 0) ∧
      ∃ z ∈ rest Y n (v 0), z < v 1)
    apply conjF
    · exact ih
    apply exF
    exact conjF (binaryF (R := fun x y => y ∈ rest Y n x) ih _ _) (ltF o _ _)

end Planar
variable [topo : TopologicalSpace M] [ordTop : OrderTopology M]

include topo ordTop in
theorem sortedBranches (o : OMinimal L M) {A : Set M} {Y : Set (M × M)}
    (h : A.Definable₂ L Y) (hf : ∀ x : M, {y | (x,y) ∈ Y}.Finite) (n : ℕ) :
    A.Definable₁ L (dom Y n) ∧ A.Definable₂ L (UnaryGraph (dom Y n) (branch Y n)) ∧
    ∀ x ∈ dom Y n, IsLeast (rest Y n x) (branch Y n x) := by
  have hd := restDef o h n
  have hg : A.Definable₂ L (UnaryGraph (dom Y n) (branch Y n)) := by
    have eq : UnaryGraph (dom Y n) (branch Y n) =
        {p | p.2 ∈ rest Y n p.1 ∧ ∀ z ∈ rest Y n p.1, p.2 ≤ z} := by
      ext ⟨x,y⟩
      constructor
      · rintro ⟨hx,he⟩; change y = branch Y n x at he; subst y
        exact ⟨(least hf hx).1,fun z hz => (least hf hx).2 hz⟩
      · rintro ⟨hy,hm⟩
        have hx : x ∈ dom Y n := ⟨y,hy⟩
        exact ⟨hx,le_antisymm (hm _ (least hf hx).1) ((least hf hx).2 hy)⟩
    rw [eq]
    change Form L A (fun v : Fin 2 → M => v 1 ∈ rest Y n (v 0) ∧
      ∀ z ∈ rest Y n (v 0), v 1 ≤ z)
    refine conjF hd ?_
    apply allF
    exact impF (binaryF (R := fun x y => y ∈ rest Y n x) hd _ _) (leF o _ _)
  exact ⟨domain hg,hg,fun _ => least hf⟩

namespace Planar
variable {ι : Type}

lemma evF (o : OMinimal L M) (i : ι) {R : (ι → M) → M → Prop}
    (h : Form L A (fun v : ι ⊕ Unit → M => R (v ∘ Sum.inl) (v (.inr ())))) :
    Form L A (fun v => ∀ᶠ x in 𝓝 (v i), R v x) := by
  obtain ⟨_,_,hl,hu,_⟩ := o.1
  have eq : (fun v => ∀ᶠ x in 𝓝 (v i), R v x) =
      (fun v => ∃ l r, (l < v i ∧ v i < r) ∧ ∀ x, l < x → x < r → R v x) := by
    funext v
    apply propext
    constructor
    · intro he
      obtain ⟨l,r,hm,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
      exact ⟨l,r,hm,fun _ h1 h2 => hs ⟨h1,h2⟩⟩
    · rintro ⟨l,r,hm,hs⟩
      exact mem_of_superset (Ioo_mem_nhds hm.1 hm.2) fun x hx => hs x hx.1 hx.2
  rw [eq]
  apply exF
  apply exF
  refine conjF (conjF (ltF o _ _) (ltF o _ _)) ?_
  apply allF
  refine impF (ltF o _ _) (impF (ltF o _ _) ?_)
  exact Definable.preimage_comp
    (Sum.elim (fun j => Sum.inl (Sum.inl (Sum.inl j))) Sum.inr) h

def test (Y : Set (M × M)) (l r x : M) :=
  (∃ y, slice Y l r x y) ∧
  (∀ y, slice Y l r x y → ∀ z, slice Y l r x z → y ≤ z) ∧
  ∀ y, slice Y l r x y → ∀ s t, s < y → y < t →
    ∀ᶠ u in 𝓝 x, ∀ z, slice Y l r u z → s < z ∧ z < t

lemma graphTest [NoMinOrder M] [NoMaxOrder M] :
    localGraph Y a b ↔ ∃ l r, slice Y l r a b ∧ ∀ᶠ x in 𝓝 a, test Y l r x := by
  constructor
  · rintro ⟨l,r,_,f,he,hf⟩
    refine ⟨l,r,(hf.self_of_nhds.2 b).mpr he.symm,?_⟩
    filter_upwards [hf, eventually_eventually_nhds.mpr hf] with x hx hnear
    refine ⟨⟨_,(hx.2 _).mpr rfl⟩,fun y hy z hz =>
      le_of_eq (((hx.2 y).mp hy).trans ((hx.2 z).mp hz).symm),?_⟩
    intro y hy s t hs ht
    rw [(hx.2 _).mp hy] at hs ht
    filter_upwards [hnear,hx.1.preimage_mem_nhds (Ioo_mem_nhds hs ht)] with u hu hmem z hz
    rw [(hu.2 _).mp hz]
    exact hmem
  · rintro ⟨l,r,hb,h⟩
    classical
    let f := fun x => if e : ∃ y, slice Y l r x y then e.choose else b
    have unique : ∀ᶠ x in 𝓝 a, ∀ y, slice Y l r x y ↔ y = f x := by
      filter_upwards [h] with x hx y
      have hy : slice Y l r x (f x) := by
        dsimp [f]
        rw [dite_eq_left hx.1]
        exact hx.1.choose_spec
      exact ⟨fun hz => le_antisymm (hx.2.1 _ hz _ hy) (hx.2.1 _ hy _ hz),fun e => e.symm ▸ hy⟩
    refine ⟨l,r,hb.2,f,((unique.self_of_nhds _).mp hb).symm,?_⟩
    filter_upwards [h,unique,eventually_eventually_nhds.mpr unique] with x hx ux unear
    refine ⟨?_,ux⟩
    apply tendsto_def.mpr
    intro S hs
    obtain ⟨s,t,hm,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
    filter_upwards [unear,hx.2.2 _ ((ux _).mpr rfl) s t hm.1 hm.2] with u hu hst
    exact sub (hst _ ((hu _).mpr rfl))

lemma yF (h : A.Definable₂ L Y) (i j : ι) :
    Form L A (fun v => (v i,v j) ∈ Y) :=
  binaryF (R := fun x y => (x,y) ∈ Y) h _ _

lemma sliceF (o : OMinimal L M) (h : A.Definable₂ L Y) (i j k m : ι) :
    Form L A (fun v => slice Y (v i) (v j) (v k) (v m)) :=
  conjF (yF h _ _) (conjF (ltF o _ _) (ltF o _ _))

lemma testF (o : OMinimal L M) (h : A.Definable₂ L Y) (i j k : ι) :
    Form L A (fun v => test Y (v i) (v j) (v k)) := by
  unfold test
  repeat' first | exact sliceF o h _ _ _ _ | exact ltF o _ _ | exact leF o _ _ | apply allF | apply exF | apply evF o | apply conjF | apply impF

end Planar
theorem heightTests (o : OMinimal L M) {A : Set M} {Y : Set (M × M)}
    (h : A.Definable₂ L Y) :
    A.Definable₁ L (low Y) ∧ A.Definable₁ L (high Y) ∧
    A.Definable₂ L {p | clearBox Y p.1 p.2} ∧ A.Definable₂ L {p | localGraph Y p.1 p.2} := by
  obtain ⟨_,_,hl,hu,_⟩ := o.1
  refine ⟨?_,?_,?_,?_⟩
  · change Form L A (fun v : Fin 1 → M => low Y (v 0))
    unfold low
    apply exF
    apply evF o
    apply allF
    exact impF (yF h _ _) (leF o _ _)
  · change Form L A (fun v : Fin 1 → M => high Y (v 0))
    unfold high
    apply exF
    apply evF o
    apply allF
    exact impF (yF h _ _) (leF o _ _)
  · change Form L A (fun v : Fin 2 → M => clearBox Y (v 0) (v 1))
    unfold clearBox
    apply exF
    apply exF
    refine conjF (conjF (ltF o _ _) (ltF o _ _)) ?_
    apply evF o
    apply allF
    exact negF (sliceF o h _ _ _ _)
  · change Form L A (fun v : Fin 2 → M => localGraph Y (v 0) (v 1))
    simp_rw [graphTest]
    apply exF
    apply exF
    refine conjF (sliceF o h _ _ _ _) ?_
    apply evF o
    exact testF o h _ _ _

namespace Planar
variable [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]
local notation "C" => WithBotTop.coe (ι := M)

lemma leftGerm (o : OMinimal L M) {S : Set M} (h : A.Definable₁ L S)
    (freq : ∃ᶠ x in 𝓝[<] a, x ∈ S) : S ∈ 𝓝[<] a := by
  obtain ⟨b,ba⟩ := exists_lt a
  obtain ⟨P,hP,hp,rfl⟩ := o.2 _ _ h
  have k := frequentPiece hP (Ioo b a) (nonempty_Ioo.mpr ba) (· > ·)
    (fun u hu v hv => ⟨max u v,max_rec' (fun z => z ∈ Ioo b a) hu hv,
      fun _ h => max_lt_iff.mp h⟩)
    (by
      intro d hd
      obtain ⟨y,hs,hy⟩ := (freq.and_eventually ((nhdsLT_basis a).mem_of_mem hd.2)).exists
      exact ⟨y,⟨hd.1.trans hy.1,hy.2⟩,hy.1,hs⟩)
  obtain ⟨T,hT,ht⟩ := k
  obtain ⟨u,hu⟩ := nonempty_Ioo.mpr ba
  obtain ⟨d,hd,_,hd'⟩ := ht u hu
  apply mem_of_superset ((nhdsLT_basis a).mem_of_mem hd.2)
  intro z hz
  obtain ⟨y,_,zy,hy⟩ := ht z ⟨hd.1.trans hz.1,hz.2⟩
  exact mem_sUnion.mpr ⟨T,hT,(convexPiece (hp T hT)).out hd' hy ⟨hz.1.le,le_of_lt zy⟩⟩

lemma sides (o : OMinimal L M) {D : Set M} {f : M → M}
    (h : A.Definable₂ L (UnaryGraph D f)) (a : M) :
    ∀ F ∈ directions a, (∀ᶠ x in F, x ∉ D) ∨
        (D ∈ F ∧ ∃ b, Approaches f b (fun p => ∀ᶠ x in F, p x)) := by
  intro F hF
  by_cases hn : ∀ᶠ x in F, x ∉ D
  · exact .inl hn
  right
  have freq : ∃ᶠ x in F, x ∈ D := hn
  rcases hF with rfl | rfl | hF
  · exact ⟨by simpa using freq,C (f a),fun r hr => eventually_pure.mpr
      (WithBotTop.coe_lt_coe.mp hr),fun r hr => eventually_pure.mpr (WithBotTop.coe_lt_coe.mp hr)⟩
  · have hd := leftGerm o (domain h) freq
    obtain ⟨b,hb,sub⟩ := (nhdsLT_basis a).mem_iff.mp hd
    obtain ⟨l,hl⟩ := (unaryLimits o h (C b) (C a) (by simpa) (by intro x hx; exact sub ⟨WithBotTop.coe_lt_coe.mp hx.1,WithBotTop.coe_lt_coe.mp hx.2⟩)).2
    have tr : ∀ p : M → Prop, (∃ t ∈ openInterval (C b) (C a),
        ∀ x ∈ openInterval (C t) (C a), p x) → ∀ᶠ x in 𝓝[<] a, p x := by
      rintro p ⟨t,ht,hp⟩
      exact (nhdsLT_basis a).eventually_iff.mpr ⟨t,WithBotTop.coe_lt_coe.mp ht.2,
        fun x hx => hp x ⟨WithBotTop.coe_lt_coe.mpr hx.1,WithBotTop.coe_lt_coe.mpr hx.2⟩⟩
    exact ⟨hd,l,fun r hr => tr _ (hl.1 r hr),fun r hr => tr _ (hl.2 r hr)⟩
  · obtain rfl := mem_singleton_iff.mp hF
    obtain ⟨c,hc⟩ := exists_gt a
    obtain ⟨b,hb,sub⟩ := germ o (domain h) hc (fun d hd => by
      obtain ⟨y,hy,hm⟩ := (freq.and_eventually ((nhdsGT_basis a).mem_of_mem hd.1)).exists
      exact ⟨y,hm,hy⟩)
    obtain ⟨l,hl⟩ := (unaryLimits o h (C a) (C b) (by simpa) (by intro x hx; exact sub ⟨WithBotTop.coe_lt_coe.mp hx.1,WithBotTop.coe_lt_coe.mp hx.2⟩)).1
    have tr : ∀ p : M → Prop, (∃ t ∈ openInterval (C a) (C b),
        ∀ x ∈ openInterval (C a) (C t), p x) → ∀ᶠ x in 𝓝[>] a, p x := by
      rintro p ⟨t,ht,hp⟩
      exact (nhdsGT_basis a).eventually_iff.mpr ⟨t,WithBotTop.coe_lt_coe.mp ht.1,
        fun x hx => hp x ⟨WithBotTop.coe_lt_coe.mpr hx.1,WithBotTop.coe_lt_coe.mpr hx.2⟩⟩
    exact ⟨(nhdsGT_basis a).mem_iff.mpr ⟨b,hb,sub⟩,l,
      fun r hr => tr _ (hl.1 r hr),fun r hr => tr _ (hl.2 r hr)⟩

lemma dirInfo {F : Filter M} (hF : F ∈ directions a) : F.NeBot ∧ F ≤ 𝓝 a := by
  rcases hF with rfl | rfl | h
  · exact ⟨inferInstance,pure_le_nhds _⟩
  · exact ⟨inferInstance,nhdsWithin_le_nhds⟩
  obtain rfl := mem_singleton_iff.mp h
  exact ⟨inferInstance,nhdsWithin_le_nhds⟩

lemma combine {p : M → Prop} (h : ∀ F ∈ directions a, ∀ᶠ x in F, p x) :
    ∀ᶠ x in 𝓝 a, p x := by
  rw [← pure_sup_nhdsNE a, ← nhdsLT_sup_nhdsGT]
  exact ⟨h _ (by simp [directions] : pure a ∈ directions a),
    h _ (by simp [directions] : 𝓝[<] a ∈ directions a),
    h _ (by simp [directions] : 𝓝[>] a ∈ directions a)⟩

lemma finiteHeights (Y : Set (M × M)) (k : ℕ) (a : M) : (heights Y k a).Finite := by
  let T := fun F : Filter M => {b | Approaches (branch Y k) b (fun p => ∀ᶠ x in F, p x)}
  have fd : (directions a).Finite := by simp [directions]
  refine (fd.biUnion (t := T) ?_).subset ?_
  · intro F hF
    have := (dirInfo hF).1
    have aux : ∀ b ∈ T F, ∀ c ∈ T F, b ≤ c := by
      intro b hb c hc
      by_contra! he
      obtain ⟨r,hr,hr'⟩ := between he
      obtain ⟨x,hx,hx'⟩ := ((hb.1 r hr').and (hc.2 r hr)).exists
      exact hx.not_ge hx'.le
    exact Set.Subsingleton.finite fun b hb c hc => le_antisymm (aux b hb c hc) (aux c hc b hb)
  · rintro b ⟨F,hF,_,hb⟩
    exact mem_iUnion₂.mpr ⟨F,hF,hb⟩

variable (hf : ∀ x : M, {y | (x,y) ∈ Y}.Finite)
include hf

lemma earlier (h : n < k) (hy : y ∈ rest Y k x) : branch Y n x < y := by
  have hz := subRest (Nat.succ_le_of_lt h) hy
  rw [rest] at hz
  obtain ⟨hy',z,hz,lt⟩ := hz
  exact ((least hf (show x ∈ dom Y n from ⟨y,hy'⟩)).2 hz).trans_lt lt

lemma splitRest (k : ℕ) (hy : (x,y) ∈ Y) :
    (∃ i < k, y = branch Y i x) ∨ y ∈ rest Y k x := by
  induction k with
  | zero => exact .inr hy
  | succ k ih =>
    rcases ih with ⟨i,hi,he⟩ | hr
    · exact .inl ⟨i,Nat.lt_succ_of_lt hi,he⟩
    by_cases he : y = branch Y k x
    · exact .inl ⟨k,Nat.lt_succ_self _,he⟩
    have hl := least hf (show x ∈ dom Y k from ⟨y,hr⟩)
    right
    rw [rest]
    exact ⟨hr,_,hl.1,lt_of_le_of_ne (hl.2 hr) (Ne.symm he)⟩

lemma firstFailure (a : M) : ∃ k, Initial Y k a ∧ ¬ Stable Y k a := by
  classical
  have ex : ∃ k, ¬ Stable Y k a := by
    by_contra! h
    have bound : ∀ k, (rest Y k a).ncard + k ≤ (rest Y 0 a).ncard := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        have hm := least hf (h k).self_of_nhds.1
        have lt : rest Y (k+1) a ⊂ rest Y k a :=
          ⟨subRest (Nat.le_succ _),fun sub => lt_irrefl _ (earlier hf (Nat.lt_succ_self k) (sub hm.1))⟩
        have := ncard_lt_ncard lt (finiteRest hf k a)
        omega
    have := bound ((rest Y 0 a).ncard+1)
    omega
  exact ⟨Nat.find ex,fun i hi => not_not.mp (Nat.find_min ex hi),Nat.find_spec ex⟩

omit hf in
lemma initialNear (hi : Initial Y k a) :
    ∀ᶠ x in 𝓝 a, ∀ i < k, x ∈ dom Y i ∧ ContinuousAt (branch Y i) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih (fun i h => hi i (Nat.lt_succ_of_lt h)),hi k (Nat.lt_succ_self k)]
      with x hx hk i h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with lt | rfl
    · exact hx _ lt
    · exact hk

omit hf in
lemma lowerCut (hi : Initial Y k a) {b : WithBotTop M} (hb : ⊥ < b) :
    ∃ l : M, C l < b ∧ ∀ᶠ x in 𝓝 a, ∀ i < k,
      C (branch Y i a) < b → branch Y i x < l := by
  induction k with
  | zero =>
    obtain ⟨l,_,hl⟩ := between hb
    exact ⟨l,hl,by simp⟩
  | succ k ih =>
    obtain ⟨l,hl,he⟩ := ih (fun i h => hi i (Nat.lt_succ_of_lt h))
    have aux : ∃ t : M, C t < b ∧ ∀ᶠ x in 𝓝 a,
        C (branch Y k a) < b → branch Y k x < t := by
      by_cases h : C (branch Y k a) < b
      · obtain ⟨t,ht,ht'⟩ := between h
        have hc := (hi k (Nat.lt_succ_self _)).self_of_nhds.2
        exact ⟨t,ht', (hc.eventually (gt_mem_nhds (WithBotTop.coe_lt_coe.mp ht))).mono
          fun _ hx _ => hx⟩
      exact ⟨l,hl,Eventually.of_forall fun _ h' => (h h').elim⟩
    obtain ⟨t,ht,het⟩ := aux
    refine ⟨max l t,max_rec' (fun z => C z < b) hl ht,?_⟩
    filter_upwards [he,het] with x hx hy i h h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with lt | rfl
    · exact (hx i lt h').trans_le (le_max_left _ _)
    · exact (hy h').trans_le (le_max_right _ _)

omit hf in
lemma upperCut (hi : Initial Y k a) {b : WithBotTop M} (hb : b < ⊤) :
    ∃ l : M, b < C l ∧ ∀ᶠ x in 𝓝 a, ∀ i < k,
      b < C (branch Y i a) → l < branch Y i x := by
  induction k with
  | zero =>
    obtain ⟨l,hl,_⟩ := between hb
    exact ⟨l,hl,by simp⟩
  | succ k ih =>
    obtain ⟨l,hl,he⟩ := ih (fun i h => hi i (Nat.lt_succ_of_lt h))
    have aux : ∃ t : M, b < C t ∧ ∀ᶠ x in 𝓝 a,
        b < C (branch Y k a) → t < branch Y k x := by
      by_cases h : b < C (branch Y k a)
      · obtain ⟨t,ht',ht⟩ := between h
        have hc := (hi k (Nat.lt_succ_self _)).self_of_nhds.2
        exact ⟨t,ht', (hc.eventually (lt_mem_nhds (WithBotTop.coe_lt_coe.mp ht))).mono
          fun _ hx _ => hx⟩
      exact ⟨l,hl,Eventually.of_forall fun _ h' => (h h').elim⟩
    obtain ⟨t,ht,het⟩ := aux
    refine ⟨min l t,min_rec' (fun z => b < C z) hl ht,?_⟩
    filter_upwards [he,het] with x hx hy i h h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with lt | rfl
    · exact (min_le_left _ _).trans_lt (hx i lt h')
    · exact (min_le_right _ _).trans_lt (hy h')

def Above (Y : Set (M × M)) (k : ℕ) (a r : M) :=
  ∀ᶠ x in 𝓝 a, ∀ y ∈ rest Y k x, r < y

lemma lowGood (hi : Initial Y k a) (h : Above Y k a b) : low Y a := by
  obtain ⟨r,_,hr⟩ := upperCut hi (bot_lt_top : (⊥ : WithBotTop M) < ⊤)
  refine ⟨min r b,?_⟩
  filter_upwards [hr,h] with x hx hy y hY
  rcases splitRest hf k hY with ⟨i,hi',rfl⟩ | hm
  · exact (min_le_left _ _).trans (hx i hi' (bot_lt_iff_ne_bot.mpr (by simp))).le
  · exact (min_le_right _ _).trans (hy y hm).le

lemma finiteGood (hi : Initial Y k a) {t : M} (bt : b < t) (h : Above Y k a t) :
    good Y a (C b) := by
  obtain ⟨l,hl,el⟩ := lowerCut hi (bot_lt_iff_ne_bot.mpr (WithBotTop.coe_ne_bot b))
  obtain ⟨r,hr,er⟩ := upperCut hi (lt_top_iff_ne_top.mpr (WithBotTop.coe_ne_top b))
  have hb : l < b ∧ b < min r t :=
    ⟨WithBotTop.coe_lt_coe.mp hl,lt_min (WithBotTop.coe_lt_coe.mp hr) bt⟩
  have aux : ∀ᶠ x in 𝓝 a, ∀ y, slice Y l (min r t) x y →
      ∃ i < k, y = branch Y i x ∧ branch Y i a = b := by
    filter_upwards [el,er,h] with x hx hx' ht y hy
    rcases splitRest hf k hy.1 with ⟨i,hik,rfl⟩ | hm
    · refine ⟨i,hik,rfl,?_⟩
      rcases lt_trichotomy (branch Y i a) b with lt | eq | gt
      · exact (hy.2.1.not_ge (hx i hik (WithBotTop.coe_lt_coe.mpr lt)).le).elim
      · exact eq
      · exact ((lt_min_iff.mp hy.2.2).1.not_ge (hx' i hik (WithBotTop.coe_lt_coe.mpr gt)).le).elim
    · exact ((lt_min_iff.mp hy.2.2).2.not_ge (ht y hm).le).elim
  change clearBox Y a b ∨ localGraph Y a b
  by_cases he : ∃ i < k, branch Y i a = b
  · obtain ⟨i,hik,he⟩ := he
    refine .inr ⟨l,min r t,hb,branch Y i,he,?_⟩
    have hc := (hi i hik).self_of_nhds.2
    rw [← he] at hb
    filter_upwards [aux,hi i hik,hc.preimage_mem_nhds (Ioo_mem_nhds hb.1 hb.2)] with x hx hd hm
    refine ⟨hd.2,fun y => ⟨?_,fun e => e.symm ▸ ⟨orig (least hf hd.1).1,hm⟩⟩⟩
    intro hy
    obtain ⟨j,hjk,rfl,hj⟩ := hx y hy
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact ((earlier hf lt (least hf (hi j hjk).self_of_nhds.1).1).ne (he.trans hj.symm)).elim
    · rfl
    · exact ((earlier hf gt (least hf (hi i hik).self_of_nhds.1).1).ne (hj.trans he.symm)).elim
  · refine .inl ⟨l,min r t,hb,?_⟩
    filter_upwards [aux] with x hx y hy
    obtain ⟨i,hik,_,hi'⟩ := hx y hy
    exact he ⟨i,hik,hi'⟩

omit hf in
lemma avoid (hi : Initial Y k a) {f : M → M} (hc : ContinuousAt f a)
    (hne : ∀ i < k, f a ≠ branch Y i a) :
    ∀ᶠ x in 𝓝 a, ∀ i < k, f x ≠ branch Y i x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := (hi k (Nat.lt_succ_self _)).self_of_nhds.2
    have e : ∀ᶠ x in 𝓝 a, f x ≠ branch Y k x := by
      rcases lt_or_gt_of_ne (hne k (Nat.lt_succ_self _)) with h | h
      · exact (hc.eventually_lt hk h).mono fun _ hh => hh.ne
      · exact (hk.eventually_lt hc h).mono fun _ hh => hh.ne'
    filter_upwards [e,ih (fun i h => hi i (Nat.lt_succ_of_lt h))
      (fun i h => hne i (Nat.lt_succ_of_lt h))] with x hx hx' i h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with lt | rfl
    · exact hx' _ lt
    · exact hx

lemma collision (hi : Initial Y k a) (fail : ¬ Stable Y k a)
    (hm : C b ∈ heights Y k a) (bound : ∀ t, t < b → Above Y k a t) :
    ¬ good Y a (C b) := by
  obtain ⟨F,hF,hd,lim⟩ := hm
  obtain ⟨ne,le⟩ := dirInfo hF
  have hits : ∀ l r, l < b → b < r → ∀ᶠ x in F, slice Y l r x (branch Y k x) := by
    intro l r hl hr
    filter_upwards [hd,lim.1 l (WithBotTop.coe_lt_coe.mpr hl),
      lim.2 r (WithBotTop.coe_lt_coe.mpr hr)] with x hx hx' hx''
    exact ⟨orig (least hf hx).1,hx',hx''⟩
  change ¬ (clearBox Y a b ∨ localGraph Y a b)
  rintro (⟨l,r,hb,empty⟩ | ⟨l,r,hb,f,he,graph⟩)
  · obtain ⟨x,hx,hy⟩ := ((hits l r hb.1 hb.2).and (empty.filter_mono le)).exists
    exact hy _ hx
  have hne : ∀ i < k, f a ≠ branch Y i a := by
    intro i hik eq
    have bi := eq.symm.trans he
    have hc := (hi i hik).self_of_nhds.2
    have near : ∀ᶠ x in 𝓝 a, slice Y l r x (branch Y i x) := by
      rw [← bi] at hb
      filter_upwards [hi i hik,hc.preimage_mem_nhds (Ioo_mem_nhds hb.1 hb.2)] with x hx hy
      exact ⟨orig (least hf hx.1).1,hy⟩
    obtain ⟨x,⟨hx,hg⟩,hk,hdom⟩ := (((near.and graph).filter_mono le).and
      ((hits l r hb.1 hb.2).and (show ∀ᶠ x in F, x ∈ dom Y k from hd))).exists
    exact (earlier hf hik (least hf hdom).1).ne
      (((hg.2 _).mp hx).trans ((hg.2 _).mp hk).symm)
  have same : ∀ᶠ x in 𝓝 a, x ∈ dom Y k ∧ branch Y k x = f x := by
    filter_upwards [avoid hi graph.self_of_nhds.1 hne,graph,bound l hb.1] with x hx hg hl
    have hs := (hg.2 _).mpr rfl
    rcases splitRest hf k hs.1 with ⟨i,hik,eq⟩ | hr
    · exact (hx i hik eq).elim
    have hd' : x ∈ dom Y k := ⟨_,hr⟩
    have least' := least hf hd'
    exact ⟨hd',(hg.2 _).mp ⟨orig least'.1,hl _ least'.1,(least'.2 hr).trans_lt hs.2.2⟩⟩
  apply fail
  filter_upwards [graph,same,eventually_eventually_nhds.mpr same] with x hg hx hs
  exact ⟨hx.1,hg.1.congr_of_eventuallyEq (hs.mono fun _ h => h.2)⟩

lemma badAt (hi : Initial Y k a) (fail : ¬ Stable Y k a)
    {μ : WithBotTop M} (hm : μ ∈ heights Y k a)
    (bound : ∀ t, C t < μ → Above Y k a t) : IsLeast {z | ¬ good Y a z} μ := by
  constructor
  · induction μ using WithBotTop.rec with
    | coe b => exact collision hf hi fail hm (fun t ht => bound t (WithBotTop.coe_lt_coe.mpr ht))
    | bot =>
      obtain ⟨F,hF,hd,lim⟩ := hm
      obtain ⟨ne,le⟩ := dirInfo hF
      change ¬ low Y a
      rintro ⟨r,hr⟩
      obtain ⟨x,hx,hy,hz⟩ := ((hr.filter_mono le).and
        ((lim.2 r (bot_lt_iff_ne_bot.mpr (by simp))).and
          (show ∀ᶠ x in F, x ∈ dom Y k from hd))).exists
      exact hy.not_ge (hx _ (orig (least hf hz).1))
    | top =>
      obtain ⟨F,hF,hd,lim⟩ := hm
      obtain ⟨ne,le⟩ := dirInfo hF
      change ¬ high Y a
      rintro ⟨r,hr⟩
      obtain ⟨x,hx,hy,hz⟩ := ((hr.filter_mono le).and
        ((lim.1 r (lt_top_iff_ne_top.mpr (by simp))).and
          (show ∀ᶠ x in F, x ∈ dom Y k from hd))).exists
      exact hy.not_ge (hx _ (orig (least hf hz).1))
  · intro z hz
    change ¬ good Y a z at hz
    by_contra! lt
    obtain ⟨t,ht,ht'⟩ := between lt
    apply hz
    induction z using WithBotTop.rec with
    | bot => exact lowGood hf hi (bound t ht')
    | coe b => exact finiteGood hf hi (WithBotTop.coe_lt_coe.mp ht) (bound t ht')
    | top => exact (not_top_lt ht).elim

lemma noMore (hi : Initial Y k a) (hn : ∀ᶠ x in 𝓝 a, x ∉ dom Y k) :
    (∀ᶠ x in 𝓝 a, ∀ y, (x,y) ∈ Y ↔ ∃ i < k, y = branch Y i x) ∧
    (∀ b, good Y a b) := by
  have eq : ∀ᶠ x in 𝓝 a, ∀ y, (x,y) ∈ Y ↔ ∃ i < k, y = branch Y i x := by
    filter_upwards [hn,initialNear hi] with x hx hh y
    constructor
    · intro hy
      exact (splitRest hf k hy).resolve_right (fun hr => hx ⟨y,hr⟩)
    · rintro ⟨i,hik,rfl⟩
      exact orig (least hf (hh i hik).1).1
  have bound : ∀ t, Above Y k a t := fun _ => hn.mono fun _ hx y hy => (hx ⟨y,hy⟩).elim
  refine ⟨eq,?_⟩
  intro b
  induction b using WithBotTop.rec with
  | bot => exact lowGood hf hi (bound a)
  | coe b =>
    obtain ⟨t,ht⟩ := exists_gt b
    exact finiteGood hf hi ht (bound t)
  | top =>
    obtain ⟨r,_,hr⟩ := lowerCut hi (bot_lt_top : (⊥ : WithBotTop M) < ⊤)
    change high Y a
    refine ⟨r,?_⟩
    filter_upwards [eq,hr] with x hx hu y hy
    obtain ⟨i,hik,rfl⟩ := (hx y).mp hy
    exact (hu i hik (lt_top_iff_ne_top.mpr (by simp))).le

end Planar

theorem badHeight (o : OMinimal L M) {A : Set M} {Y : Set (M × M)}
    (h : A.Definable₂ L Y) (hf : ∀ x : M, {y | (x,y) ∈ Y}.Finite) (a : M) :
    ∃ k, Initial Y k a ∧ ¬ Stable Y k a ∧
      (∀ F ∈ directions a, (∀ᶠ x in F, x ∉ dom Y k) ∨
        (dom Y k ∈ F ∧ ∃ b, Approaches (branch Y k) b (fun p => ∀ᶠ x in F, p x))) ∧
      (((∀ᶠ x in 𝓝 a, ∀ y, (x,y) ∈ Y ↔ ∃ i < k, y = branch Y i x) ∧
        (∀ b, good Y a b)) ∨
       ∃ μ, IsLeast (heights Y k a) μ ∧ IsLeast {b | ¬ good Y a b} μ) := by
  obtain ⟨ne,dense,hl,hu,_⟩ := o.1
  obtain ⟨k,hi,fail⟩ := firstFailure hf a
  have hs := sides o (sortedBranches o h hf k).2.1 a
  refine ⟨k,hi,fail,hs,?_⟩
  by_cases he : (heights Y k a).Nonempty
  · obtain ⟨μ,hm,hmin⟩ := exists_min_image _ id (finiteHeights Y k a) he
    refine .inr ⟨μ,⟨hm,fun _ hb => hmin _ hb⟩,badAt hf hi fail hm ?_⟩
    intro t ht
    apply combine
    intro F hF
    rcases hs F hF with hn | ⟨hd,b,hb⟩
    · exact hn.mono fun _ hx y hy => (hx ⟨y,hy⟩).elim
    have tb : WithBotTop.coe t < b := ht.trans_le (hmin b ⟨F,hF,hd,hb⟩)
    filter_upwards [hb.1 t tb,hd] with x hx hy y hr
    exact hx.trans_le ((least hf hy).2 hr)
  · left
    apply noMore hf hi
    apply combine
    intro F hF
    rcases hs F hF with hn | ⟨hd,b,hb⟩
    · exact hn
    exact (he ⟨b,F,hF,hd,hb⟩).elim

namespace Planar

/-- Parameter-preserving tests for the next (uniform finiteness) step.
The two unary sets at the end record the bottom and top cases separately. -/
theorem badLocusDef (o : OMinimal L M) (h : A.Definable₂ L Y) :
    A.Definable₁ L {a | ∃ b, ¬ good Y a b} ∧
    A.Definable₂ L {p | IsLeast {z | ¬ good Y p.1 z} (WithBotTop.coe p.2)} ∧
    A.Definable₁ L {a | IsLeast {z | ¬ good Y a z} ⊥} ∧
    A.Definable₁ L {a | IsLeast {z | ¬ good Y a z} ⊤} := by
  obtain ⟨lo,up,cl,gr⟩ := heightTests o h
  have fg : A.Definable₂ L {p | good Y p.1 (WithBotTop.coe p.2)} :=
    Definable.union cl gr
  have allfin : A.Definable₁ L {x | ∀ y : M, good Y x (WithBotTop.coe y)} := by
    change Form L A (fun v : Fin 1 → M => ∀ y : M, good Y (v 0) (WithBotTop.coe y))
    apply allF
    exact binaryF (R := fun x y => good Y x (WithBotTop.coe y)) fg _ _
  have below (x : M) (b : WithBotTop M) :
      IsLeast {z | ¬ good Y x z} b ↔ ¬ good Y x b ∧ ∀ z < b, good Y x z := by
    constructor
    · exact fun hl => ⟨hl.1,fun z hz => Classical.byContradiction fun hn => hz.not_ge (hl.2 hn)⟩
    · exact fun hh => ⟨hh.1,fun z hz => le_of_not_gt fun lt => hz (hh.2 z lt)⟩
  refine ⟨?_,?_,?_,?_⟩
  · have eq : {x | ∃ b, ¬ good Y x b} =
        ({x | low Y x} ∩ ({x | high Y x} ∩ {x | ∀ y : M, good Y x (WithBotTop.coe y)}))ᶜ := by
      ext x
      change (∃ b, ¬ good Y x b) ↔ ¬ (low Y x ∧ high Y x ∧ ∀ y : M, good Y x (WithBotTop.coe y))
      rw [← not_forall]
      apply not_congr
      constructor
      · exact fun ha => ⟨ha ⊥,ha ⊤,fun y => ha _⟩
      · rintro ⟨hl,hu,hf⟩ z
        induction z using WithBotTop.rec with
        | bot => exact hl
        | coe b => exact hf b
        | top => exact hu
    rw [eq]
    exact Definable.compl (Definable.inter lo (Definable.inter up allfin))
  · have eq : {p : M × M | IsLeast {z | ¬ good Y p.1 z} (WithBotTop.coe p.2)} =
        {p | ¬ good Y p.1 (WithBotTop.coe p.2) ∧ low Y p.1 ∧
          ∀ y < p.2, good Y p.1 (WithBotTop.coe y)} := by
      ext p
      simp only [mem_ofPred_eq,below]
      apply and_congr_right
      intro _
      constructor
      · exact fun ha => ⟨ha ⊥ (bot_lt_iff_ne_bot.mpr (by simp)),
          fun y hy => ha _ (WithBotTop.coe_lt_coe.mpr hy)⟩
      · rintro ⟨hl,hf⟩ z hz
        induction z using WithBotTop.rec with
        | bot => exact hl
        | coe y => exact hf y (WithBotTop.coe_lt_coe.mp hz)
        | top => exact (not_top_lt hz).elim
    rw [eq]
    change Form L A (fun v : Fin 2 → M => ¬ good Y (v 0) (WithBotTop.coe (v 1)) ∧
      low Y (v 0) ∧ ∀ y < v 1, good Y (v 0) (WithBotTop.coe y))
    refine conjF (negF fg) (conjF (unaryF lo _) ?_)
    apply allF
    exact impF (ltF o _ _) (binaryF (R := fun x y => good Y x (WithBotTop.coe y)) fg _ _)
  · simp [below]
    exact Definable.compl lo
  · have eq : {x | IsLeast {z | ¬ good Y x z} ⊤} =
        {x | high Y x}ᶜ ∩ ({x | low Y x} ∩ {x | ∀ y : M, good Y x (WithBotTop.coe y)}) := by
      ext x
      simp only [mem_ofPred_eq,below,mem_inter_iff,mem_compl_iff]
      change (¬ high Y x ∧ _) ↔ _
      apply and_congr_right
      intro _
      constructor
      · exact fun ha => ⟨ha ⊥ bot_lt_top,fun y => ha _ (lt_top_iff_ne_top.mpr (by simp))⟩
      · rintro ⟨hl,hf⟩ z hz
        induction z using WithBotTop.rec with
        | bot => exact hl
        | coe y => exact hf y
        | top => exact (lt_irrefl _ hz).elim
    rw [eq]
    exact Definable.inter (Definable.compl up) (Definable.inter lo allfin)

end Planar
end JointFoundations.FND03
