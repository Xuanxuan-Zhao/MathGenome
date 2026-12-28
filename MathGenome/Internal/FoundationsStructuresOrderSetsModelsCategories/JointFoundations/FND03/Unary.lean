import Mathlib.Topology.Order.MonotoneContinuity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Unary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Cells
import Mathlib.Tactic.Push
set_option linter.unusedSectionVars false
open Set FirstOrder
open scoped Topology
universe u v w
namespace JointFoundations.FND03
namespace Unary
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] {A : Set M}
  {ι : Type} {P Q : (ι → M) → Prop}

/-- Predicates in a finite variable context. Each quantifier adds one variable on the right. -/
def Form (L : Language.{u,v}) {M : Type w} [L.Structure M] (A : Set M)
    {ι : Type} (P : (ι → M) → Prop) := A.Definable L {v | P v}

lemma conjF (h : Form L A P) (k : Form L A Q) : Form L A (fun v => P v ∧ Q v) :=
  Definable.inter h k
lemma negF (h : Form L A P) : Form L A (fun v => ¬ P v) := Definable.compl h
lemma impF (h : Form L A P) (k : Form L A Q) : Form L A (fun v => P v → Q v) := by
  simpa only [not_and, not_not] using negF (conjF h (negF k))

lemma exF {R : (ι → M) → M → Prop}
    (h : Form L A (fun v : ι ⊕ Unit → M => R (v ∘ Sum.inl) (v (.inr ())))) :
    Form L A (fun v => ∃ x, R v x) := by
  unfold Form at *
  convert h.exists_of_finite using 1
  ext v
  exact ⟨fun ⟨x,hx⟩ => ⟨fun _ => x,hx⟩, fun ⟨x,hx⟩ => ⟨x (),hx⟩⟩
lemma allF {R : (ι → M) → M → Prop}
    (h : Form L A (fun v : ι ⊕ Unit → M => R (v ∘ Sum.inl) (v (.inr ())))) :
    Form L A (fun v => ∀ x, R v x) := by
  simpa only [not_exists, not_not] using negF (exF (R := fun v x => ¬ R v x) (negF h))

lemma unaryF {S : Set M} (h : A.Definable₁ L S) (i : ι) :
    Form L A (fun v => v i ∈ S) := Definable.preimage_comp (fun _ => i) h
lemma binaryF {R : M → M → Prop} (h : A.Definable₂ L {p | R p.1 p.2}) (i j : ι) :
    Form L A (fun v => R (v i) (v j)) := Definable.preimage_comp ![i,j] h

variable [LinearOrder M] {D S : Set M} {f : M → M}

lemma ltF (o : OMinimal L M) (i j : ι) : Form L A (fun v => v i < v j) :=
  binaryF (R := (· < ·)) (Definable.mono o.1.2.2.2.2 (empty_subset A)) i j

lemma leF (o : OMinimal L M) (i j : ι) : Form L A (fun v => v i ≤ v j) := by
  simpa only [not_lt] using negF (ltF (A := A) o j i)

lemma graphF (h : A.Definable₂ L (UnaryGraph D f)) (i j : ι) :
    Form L A (fun v => v i ∈ D ∧ v j = f (v i)) :=
  binaryF (R := fun x y => x ∈ D ∧ y = f x) h i j

lemma domain (h : A.Definable₂ L (UnaryGraph D f)) : A.Definable₁ L D := by
  have k : Form L A (fun v : Fin 1 → M => ∃ y, v 0 ∈ D ∧ y = f (v 0)) := by
    apply exF
    exact graphF h _ _
  simp only [exists_and_left, exists_eq, and_true] at k
  exact k

lemma firstDef (o : OMinimal L M) (h : A.Definable₁ L S) :
    A.Definable₁ L {x | x ∈ S ∧ ∀ y ∈ S, ∀ z, y ≤ z → z ≤ x → z ∈ S} := by
  change Form L A (fun v : Fin 1 → M => v 0 ∈ S ∧ ∀ y ∈ S, ∀ z, y ≤ z → z ≤ v 0 → z ∈ S)
  repeat' first | apply conjF | apply allF | apply impF | exact unaryF h _ | exact leF o _ _


lemma one (h : A.Definable₁ L S) : (univ : Set M).Definable₁ L S :=
  Definable.mono h (subset_univ _)

lemma fixedLeft {R : M → M → Prop} (h : A.Definable₂ L {p | R p.1 p.2}) (x : M) :
    (univ : Set M).Definable₁ L {y | R x y} := by
  have k : Form L univ (fun v : Fin 1 → M => ∃ z, z ∈ ({x} : Set M) ∧ R z (v 0)) := by
    apply exF
    apply conjF
    · exact unaryF (Definable.singleton_of_mem L (mem_univ x)) _
    · exact binaryF (R := R) (Definable.mono h (subset_univ _)) _ _
  simp only [mem_singleton_iff, exists_eq_left] at k
  exact k

lemma dualRel {R : M → M → Prop} (h : A.Definable₂ L {p | R p.1 p.2}) :
    A.Definable₂ L {p | R p.2 p.1} := binaryF (R := R) h (1 : Fin 2) 0

lemma intervalDef (o : OMinimal L M) (a b : M) :
    (univ : Set M).Definable₁ L (Ioo a b) :=
  let h := o.1.2.2.2.2
  Definable.inter (fixedLeft (R := (· < ·)) h a)
    (fixedLeft (R := (· > ·)) (dualRel (R := (· < ·)) h) b)

section Dense
variable [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]
local notation "C" => WithBotTop.coe (ι := M)

lemma between {a b : WithBotTop M} (h : a < b) :
    ∃ x : M, a < C x ∧ C x < b := by
  obtain ⟨z,hz⟩ := nonempty_Ioo.mpr h
  rw [← image_openInterval] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨x,hx⟩

lemma smaller {a b : WithBotTop M} (h : a < b) :
    ∃ s t : M, s < t ∧ Ioo s t ⊆ openInterval a b := by
  obtain ⟨s,hs,hs'⟩ := between h
  obtain ⟨t,ht,ht'⟩ := between hs'
  exact ⟨s,t,WithBotTop.coe_lt_coe.mp ht,fun x hx =>
    ⟨hs.trans (WithBotTop.coe_lt_coe.mpr hx.1),(WithBotTop.coe_lt_coe.mpr hx.2).trans ht'⟩⟩

lemma large (o : OMinimal L M) (h : A.Definable₁ L S) (hi : S.Infinite) :
    ∃ s t : M, s < t ∧ Ioo s t ⊆ S := by
  obtain ⟨P,hP,hp,rfl⟩ := o.2 _ _ h
  by_contra hn
  apply hi
  apply hP.sUnion
  intro T hT
  rcases hp T hT with ⟨x,rfl⟩ | ⟨a,b,hab,rfl⟩
  · exact finite_singleton _
  obtain ⟨s,t,hst,hs⟩ := smaller hab
  exact (hn ⟨s,t,hst,hs.trans (subset_sUnion_of_mem hT)⟩).elim

lemma infI {a b : M} (h : a < b) : (Ioo a b).Infinite := by
  intro hf
  obtain ⟨x,hx,hmin⟩ := exists_min_image _ id hf (nonempty_Ioo.mpr h)
  obtain ⟨z,hz,hz'⟩ := exists_between hx.1
  exact hz'.not_ge (hmin z ⟨hz,hz'.trans hx.2⟩)

lemma boundsI {a b s t : M} (h : s < t) (hs : Ioo s t ⊆ Ioo a b) :
    a ≤ s ∧ t ≤ b :=
  ⟨(isGLB_Ioo h).2 (fun _ hx => (hs hx).1.le),
    (isLUB_Ioo h).2 (fun _ hx => (hs hx).2.le)⟩

end Dense

/-- Compare the initial segments of admissible levels by inclusion. -/
def Records (J : Set M) (P : M → M → Prop) :=
  {z | z ∈ J ∧ ∀ x ∈ J, x < z → ∀ d, P x d → P z d}

lemma recordsDef (o : OMinimal L M) {J : Set M} (hj : A.Definable₁ L J)
    {P : M → M → Prop} (hp : A.Definable₂ L {p | P p.1 p.2}) :
    A.Definable₁ L (Records J P) := by
  change Form L A (fun v : Fin 1 → M => v 0 ∈ J ∧ ∀ x ∈ J, x < v 0 → ∀ d, P x d → P (v 0) d)
  repeat' first | apply conjF | apply allF | apply impF | exact unaryF hj _ |
    exact ltF o _ _ | exact binaryF (R := P) hp _ _

end Unary
open Unary
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M] {A D : Set M} {f : M → M}

/-- In the finite-record case choose c below all records. The points below c
whose levels include c form a nonempty set without a least element. -/
theorem recordInterval (o : OMinimal L M) {A : Set M} {P : M → M → Prop}
    (hp : A.Definable₂ L {p | P p.1 p.2}) (a b : M) (ab : a < b)
    (up : ∀ x ∈ Ioo a b, ∃ d, x < d ∧ P x d)
    (down : ∀ x ∈ Ioo a b, ∀ d e, d < e → P x e → P x d) :
    ∃ s t : M, a ≤ s ∧ s < t ∧ t ≤ b ∧ ∀ x ∈ Ioo s t, P x t := by
  obtain ⟨ne,hd,hl,hu,_⟩ := o.1
  let R := Records (Ioo a b) P
  by_cases hr : R.Infinite
  · obtain ⟨s,t,st,h⟩ := large o (recordsDef o (intervalDef o a b)
      (P := P) (Definable.mono hp (subset_univ _))) hr
    obtain ⟨c,hc⟩ := nonempty_Ioo.mpr st
    obtain ⟨d,cd,hp'⟩ := up c (h hc).1
    obtain ⟨e,ce,he⟩ := exists_between (lt_min hc.2 cd)
    obtain ⟨et,ed⟩ := lt_min_iff.mp he
    exact ⟨c,e,(h hc).1.1.le,ce,(h ⟨hc.1.trans ce,et⟩).1.2.le,
      fun x hx => (h ⟨hc.1.trans hx.1,hx.2.trans et⟩).2 c (h hc).1 hx.1 e
        (down c (h hc).1 e d ed hp')⟩
  have hc : ∃ c ∈ Ioo a b, ∀ z ∈ R, c < z := by
    rcases R.eq_empty_or_nonempty with h | h
    · obtain ⟨c,hc⟩ := nonempty_Ioo.mpr ab
      exact ⟨c,hc,by simp [h]⟩
    obtain ⟨z,hz,hmin⟩ := exists_min_image R id (not_not.mp hr) h
    obtain ⟨c,ac,cz⟩ := exists_between hz.1.1
    exact ⟨c,⟨ac,cz.trans hz.1.2⟩,fun y hy => cz.trans_le (hmin y hy)⟩
  obtain ⟨c,hc,hcr⟩ := hc
  let T := Ioo a c ∩ {x | P x c}
  have step : ∀ z ∈ Ioo a b, z ≤ c → P z c → ∃ x ∈ T, x < z := by
    intro z hz zc pz
    have hn : ¬ ∀ x ∈ Ioo a b, x < z → ∀ d, P x d → P z d :=
      fun h => (hcr z ⟨hz,h⟩).not_ge zc
    push Not at hn
    obtain ⟨x,hx,xz,d,px,np⟩ := hn
    have cd : c < d := lt_of_not_ge fun h => np (h.eq_or_lt.elim
      (fun e => e.symm ▸ pz) (fun l => down z hz d c l pz))
    exact ⟨x,⟨⟨hx.1,xz.trans_le zc⟩,down x hx c d cd px⟩,xz⟩
  have hi : T.Infinite := by
    intro hf
    obtain ⟨d,cd,pd⟩ := up c hc
    obtain ⟨x,hx,_⟩ := step c hc le_rfl (down c hc c d cd pd)
    obtain ⟨z,hz,hmin⟩ := exists_min_image _ id hf ⟨x,hx⟩
    obtain ⟨y,hy,yz⟩ := step z ⟨hz.1.1,hz.1.2.trans hc.2⟩ hz.1.2.le hz.2
    exact yz.not_ge (hmin y hy)
  have ht : (univ : Set M).Definable₁ L T := Definable.inter (intervalDef o a c)
    (fixedLeft (R := fun x y => P y x) (dualRel (R := P) hp) c)
  obtain ⟨s,t,st,hs⟩ := large o ht hi
  obtain ⟨as',tc⟩ := boundsI st (hs.trans inter_subset_left)
  exact ⟨s,t,as',st,tc.trans hc.2.le,fun x hx =>
    tc.eq_or_lt.elim (fun e => e.symm ▸ (hs hx).2)
      (fun l => down x ⟨(hs hx).1.1,(hs hx).1.2.trans hc.2⟩ t c l (hs hx).2)⟩

namespace Unary

lemma cmpF (o : OMinimal L M) (c : Ordering) (i j : ι) :
    Form L A (fun v : ι → M => compare (v i) (v j) = c) := by
  cases c
  · simp only [compare_lt_iff_lt]
    exact ltF o i j
  · simp only [compare_eq_iff_eq]
    exact binaryF (R := (· = ·)) (Definable.diagonal L A) i j
  · simp only [compare_gt_iff_gt]
    exact ltF o j i

def Color (D : Set M) (f : M → M) (c : Ordering) (x y : M) :=
  x ∈ D ∧ y ∈ D ∧ compare (f x) (f y) = c

lemma colorDef (o : OMinimal L M) (h : A.Definable₂ L (UnaryGraph D f)) (c : Ordering) :
    A.Definable₂ L {p | Color D f c p.1 p.2} := by
  have k : Form L A (fun v : Fin 2 → M => ∃ x y, (v 0 ∈ D ∧ x = f (v 0)) ∧
      (v 1 ∈ D ∧ y = f (v 1)) ∧ compare x y = c) := by
    apply exF
    apply exF
    exact conjF (graphF h _ _) (conjF (graphF h _ _) (cmpF o c _ _))
  simp only [and_assoc, exists_and_left, exists_eq_left] at k
  exact k

lemma transCmp {x y z : M} {c : Ordering} (h : compare x y = c) (k : compare y z = c) :
    compare x z = c := by
  cases c <;> simp only [compare_lt_iff_lt,compare_gt_iff_gt,compare_eq_iff_eq] at *
  · exact h.trans k
  · exact h.trans k
  · exact k.trans h

lemma glbBounded (o : OMinimal L M) {S : Set M} (h : A.Definable₁ L S)
    {x y : M} (hl : x ∈ lowerBounds S) (hy : y ∈ S) : ∃ d, IsGLB S d := by
  obtain ⟨a,_,ha,_⟩ := noUnrealizedCuts o h
  have l : WithBotTop.coe x ≤ a := ha.2 (by
    rintro _ ⟨z,hz,rfl⟩
    exact WithBotTop.coe_le_coe.mpr (hl hz))
  have u := ha.1 (mem_image_of_mem WithBotTop.coe hy)
  cases a using WithBotTop.rec with
  | bot => exact (WithBotTop.coe_ne_bot x (le_bot_iff.mp l)).elim
  | top => exact (WithBotTop.coe_ne_top y (top_le_iff.mp u)).elim
  | coe d =>
    refine ⟨d,fun z hz => WithBotTop.coe_le_coe.mp (ha.1 (mem_image_of_mem _ hz)),?_⟩
    intro z hz
    exact WithBotTop.coe_le_coe.mp (ha.2 (by
      rintro _ ⟨t,ht,rfl⟩
      exact WithBotTop.coe_le_coe.mpr (hz ht)))

end Unary

/-- Take the infimum of the failures to the right of x. A point just to its left
propagates the comparison across the infimum by transitivity. -/
theorem globalComparison (o : OMinimal L M) {A D : Set M} {f : M → M}
    (h : A.Definable₂ L (UnaryGraph D f)) (S : Set M) (hs : OrdConnected S)
    (hd : S ⊆ D) (c : Ordering)
    (loc : ∀ x ∈ S, ∃ a b, x ∈ Ioo a b ∧ UniformComparison f c (Ioo a b)) :
    UniformComparison f c S := by
  obtain ⟨ne,dense,hl,hu,_⟩ := o.1
  intro x hx y hy xy
  by_contra hn
  let T := Ioi x ∩ {z | ¬ Color D f c x z}
  have ht : (univ : Set M).Definable₁ L T :=
    Definable.inter (fixedLeft (R := (· < ·)) o.1.2.2.2.2 x)
      (Definable.compl (fixedLeft (R := Color D f c) (colorDef o h c) x))
  have yt : y ∈ T := ⟨xy,fun k => hn k.2.2⟩
  obtain ⟨a,b,hx',hc⟩ := loc x hx
  have lb : min b y ∈ lowerBounds T := by
    intro z hz
    by_contra! l
    obtain ⟨zb,zy⟩ := lt_min_iff.mp l
    exact hz.2 ⟨hd hx,hd (hs.out hx hy ⟨le_of_lt hz.1,zy.le⟩),
      hc x hx' z ⟨hx'.1.trans hz.1,zb⟩ hz.1⟩
  obtain ⟨d,gd⟩ := glbBounded o ht lb yt
  have xd := (lt_min hx'.2 xy).trans_le (gd.2 lb)
  have dy := gd.1 yt
  obtain ⟨l,r,hh,cc⟩ := loc d (hs.out hx hy ⟨xd.le,dy⟩)
  obtain ⟨z,hz,zd⟩ := exists_between (max_lt xd hh.1)
  obtain ⟨xz,lz⟩ := max_lt_iff.mp hz
  have cz : Color D f c x z := by
    by_contra nz
    exact zd.not_ge (gd.1 ⟨xz,nz⟩)
  obtain ⟨w,hw,dw,wr⟩ := gd.exists_between hh.2
  have wy : w ≤ y ∨ y < r := le_or_gt w y |>.imp_right (fun k => k.trans wr)
  rcases wy with wy | yr
  · exact hw.2 ⟨hd hx,hd (hs.out hx hy ⟨xd.le.trans dw,wy⟩),
      transCmp cz.2.2 (cc z ⟨lz,zd.trans hh.2⟩ w ⟨hh.1.trans_le dw,wr⟩ (zd.trans_le dw))⟩
  · exact hn (transCmp cz.2.2 (cc z ⟨lz,zd.trans hh.2⟩ y ⟨hh.1.trans_le dy,yr⟩ (zd.trans_le dy)))

namespace Unary
lemma convexPiece {S : Set M} (h : LinePiece S) : OrdConnected S := by
  rcases h with ⟨x,rfl⟩ | ⟨a,b,_,rfl⟩
  · exact ordConnected_singleton
  refine ordConnected_def.mpr ?_
  intro x hx y hy z hz
  exact ⟨hx.1.trans_le (WithBotTop.coe_le_coe.mpr hz.1),
    (WithBotTop.coe_le_coe.mpr hz.2).trans_lt hy.2⟩

/-- A finite cover of a directed set has a cofinal member in the specified direction. -/
lemma frequentPiece {P : Set (Set M)} (hf : P.Finite) (J : Set M) (hj : J.Nonempty)
    (r : M → M → Prop) (dir : ∀ x ∈ J, ∀ y ∈ J, ∃ z ∈ J, ∀ w, r w z → r w x ∧ r w y)
    (h : ∀ x ∈ J, ∃ y ∈ J, r y x ∧ y ∈ ⋃₀ P) :
    ∃ T ∈ P, ∀ x ∈ J, ∃ y ∈ J, r y x ∧ y ∈ T := by
  induction P,hf using Set.Finite.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := hj
    obtain ⟨_,_,_,hz⟩ := h x hx
    simp at hz
  | @insert T P _ _ ih =>
    by_cases ht : ∀ x ∈ J, ∃ y ∈ J, r y x ∧ y ∈ T
    · exact ⟨T,mem_insert _ _,ht⟩
    push Not at ht
    obtain ⟨x,hx,hno⟩ := ht
    rw [sUnion_insert] at h
    have k : ∀ y ∈ J, ∃ w ∈ J, r w y ∧ w ∈ ⋃₀ P := by
      intro y hy
      obtain ⟨z,hz,hz'⟩ := dir x hx y hy
      obtain ⟨w,hw,hw',hm⟩ := h z hz
      exact ⟨w,hw,(hz' w hw').2,hm.resolve_left (hno w hw (hz' w hw').1)⟩
    obtain ⟨U,hU,hu⟩ := ih k
    exact ⟨U,mem_insert_of_mem _ hU,hu⟩


lemma finiteColors (S : Ordering → Set M) (h : (⋃ c, S c).Infinite) :
    ∃ c, (S c).Infinite := by
  by_contra! hn
  apply h
  have eq : (⋃ c, S c) = S .lt ∪ S .eq ∪ S .gt := by
    ext x
    simp only [mem_iUnion,mem_union]
    constructor
    · rintro ⟨c,hc⟩
      cases c
      · exact .inl (.inl hc)
      · exact .inl (.inr hc)
      · exact .inr hc
    rintro ((h|h)|h)
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
  rw [eq]
  exact ((hn _).union (hn _)).union (hn _)

lemma germ (o : OMinimal L M) {S : Set M} (h : A.Definable₁ L S) {x b : M} (xb : x < b)
    (hfreq : ∀ d ∈ Ioo x b, ∃ y ∈ Ioo x d, y ∈ S) :
    ∃ d, x < d ∧ Ioo x d ⊆ S := by
  obtain ⟨ne,dense,hl,hu,_⟩ := o.1
  obtain ⟨P,hP,hp,rfl⟩ := o.2 _ _ h
  have k := frequentPiece hP (Ioo x b) (nonempty_Ioo.mpr xb) (· < ·)
    (fun u hu v hv => ⟨min u v,min_rec' (fun z => z ∈ Ioo x b) hu hv,
      fun _ h => lt_min_iff.mp h⟩)
    (by
      intro d hd
      obtain ⟨y,hy,hs⟩ := hfreq d hd
      exact ⟨y,⟨hy.1,hy.2.trans hd.2⟩,hy.2,hs⟩)
  obtain ⟨T,hT,ht⟩ := k
  obtain ⟨u,hu⟩ := nonempty_Ioo.mpr xb
  obtain ⟨d,hd,_,hd'⟩ := ht u hu
  refine ⟨d,hd.1,?_⟩
  intro z hz
  obtain ⟨y,_,yz,hy⟩ := ht z ⟨hz.1,hz.2.trans hd.2⟩
  exact mem_sUnion.mpr ⟨T,hT,(convexPiece (hp T hT)).out hy hd' ⟨yz.le,hz.2.le⟩⟩

def Lasts (D : Set M) (f : M → M) (c : Ordering) (x d : M) :=
  ∀ y, x < y → y < d → Color D f c x y

lemma lastsDef (o : OMinimal L M) (h : A.Definable₂ L (UnaryGraph D f)) (c : Ordering) :
    A.Definable₂ L {p | Lasts D f c p.1 p.2} := by
  change Form L A (fun v : Fin 2 → M => ∀ y, v 0 < y → y < v 1 → Color D f c (v 0) y)
  apply allF
  exact impF (ltF o _ _) (impF (ltF o _ _) (binaryF (R := Color D f c) (colorDef o h c) _ _))

lemma rightColor (o : OMinimal L M) (h : A.Definable₂ L (UnaryGraph D f))
    {a b : M} (hd : Ioo a b ⊆ D) (x : M) (hx : x ∈ Ioo a b) :
    ∃ c d, x < d ∧ Lasts D f c x d := by
  obtain ⟨ne,dense,hl,hu,_⟩ := o.1
  suffices k : ∃ c, ∀ d ∈ Ioo x b, ∃ y ∈ Ioo x d, Color D f c x y by
    obtain ⟨c,hc⟩ := k
    obtain ⟨d,xd,hsub⟩ := germ o (fixedLeft (R := Color D f c) (colorDef o h c) x) hx.2 hc
    exact ⟨c,d,xd,fun y xy yd => hsub ⟨xy,yd⟩⟩
  by_contra! hn
  obtain ⟨l,hl,nl⟩ := hn .lt
  obtain ⟨e,he,ne'⟩ := hn .eq
  obtain ⟨g,hg,ng⟩ := hn .gt
  obtain ⟨y,xy,hy⟩ := exists_between (lt_min hl.1 (lt_min he.1 hg.1))
  obtain ⟨yl,h'⟩ := lt_min_iff.mp hy
  obtain ⟨ye,yg⟩ := lt_min_iff.mp h'
  have cy : Color D f (compare (f x) (f y)) x y :=
    ⟨hd hx,hd ⟨hx.1.trans xy,yl.trans hl.2⟩,rfl⟩
  cases hxy : compare (f x) (f y) <;> rw [hxy] at cy
  · exact nl y ⟨xy,yl⟩ cy
  · exact ne' y ⟨xy,ye⟩ cy
  · exact ng y ⟨xy,yg⟩ cy

lemma uniformSub (o : OMinimal L M) (h : A.Definable₂ L (UnaryGraph D f))
    {a b : M} (ab : a < b) (hd : Ioo a b ⊆ D) :
    ∃ s t : M, s < t ∧ Ioo s t ⊆ Ioo a b ∧ ∃ c, UniformComparison f c (Ioo s t) := by
  obtain ⟨ne,dense,hl,hu,_⟩ := o.1
  let S (c : Ordering) := {x | x ∈ Ioo a b ∧ ∃ d, x < d ∧ Lasts D f c x d}
  obtain ⟨c,hi⟩ := finiteColors S ((infI ab).mono (by
    intro x hx
    obtain ⟨c,hc⟩ := rightColor o h hd x hx
    exact mem_iUnion.mpr ⟨c,hx,hc⟩))
  have hs : (univ : Set M).Definable₁ L (S c) := by
    change Form L univ (fun v : Fin 1 → M => v 0 ∈ Ioo a b ∧ ∃ d, v 0 < d ∧ Lasts D f c (v 0) d)
    apply conjF (unaryF (intervalDef o a b) _)
    apply exF
    exact conjF (ltF o _ _) (binaryF (R := Lasts D f c)
      (Definable.mono (lastsDef o h c) (subset_univ _)) _ _)
  obtain ⟨l,r,lr,sub⟩ := large o hs hi
  obtain ⟨s,t,ls,st,tr,hh⟩ := recordInterval o (P := Lasts D f c) (lastsDef o h c) l r lr
    (fun x hx => (sub hx).2) (fun x _ d e de k y xy yd => k y xy (yd.trans de))
  exact ⟨s,t,st,fun _ hx => (sub (Ioo_subset_Ioo ls tr hx)).1,c,
    fun x hx y hy xy => (hh x hx y xy hy.2).2.2⟩

lemma imageDef {S : Set M} (h : A.Definable₂ L (UnaryGraph D f)) (hs : A.Definable₁ L S)
    (hd : S ⊆ D) : A.Definable₁ L (f '' S) := by
  have k : Form L A (fun v : Fin 1 → M => ∃ x ∈ S, x ∈ D ∧ v 0 = f x) := by
    apply exF
    exact conjF (unaryF hs _) (graphF h _ _)
  unfold Form at k
  unfold Definable₁
  convert k using 1
  ext v
  exact ⟨fun ⟨x,hx,eq⟩ => ⟨x,hx,hd hx,eq.symm⟩,fun ⟨x,hx,_,eq⟩ => ⟨x,hx,eq.symm⟩⟩

lemma preDef {S T : Set M} (h : A.Definable₂ L (UnaryGraph D f))
    (hs : A.Definable₁ L S) (ht : A.Definable₁ L T) (hd : S ⊆ D) :
    A.Definable₁ L (S ∩ f ⁻¹' T) := by
  have k : Form L A (fun v : Fin 1 → M => v 0 ∈ S ∧
      ∃ y, (v 0 ∈ D ∧ y = f (v 0)) ∧ y ∈ T) := by
    apply conjF (unaryF hs _)
    apply exF
    exact conjF (graphF h _ _) (unaryF ht _)
  simp only [and_assoc,exists_and_left,exists_eq_left] at k
  unfold Form at k
  unfold Definable₁
  convert k using 1
  ext v
  exact ⟨fun ⟨hx,hy⟩ => ⟨hx,hd hx,hy⟩,fun ⟨hx,_,hy⟩ => ⟨hx,hy⟩⟩

variable [TopologicalSpace M] [OrderTopology M]

lemma contImage {S : Set M} {x : M} [DenselyOrdered M] {c : Ordering}
    (hc : UniformComparison f c S) (hne : c ≠ .eq) (hx : S ∈ 𝓝 x)
    (hy : f '' S ∈ 𝓝 (f x)) : ContinuousAt f x := by
  cases c with
  | eq => contradiction
  | lt =>
    have k : StrictMonoOn f S := fun a ha b hb ab => compare_lt_iff_lt.mp (hc a ha b hb ab)
    exact k.continuousAt_of_image_mem_nhds hx hy
  | gt =>
    have k : StrictMonoOn (fun z => OrderDual.toDual (f z)) S :=
      fun a ha b hb ab => compare_gt_iff_gt.mp (hc a ha b hb ab)
    exact k.continuousAt_of_image_mem_nhds hx hy

/-- For a strict comparison use the interior of the image and then the interior
of its preimage. The decreasing case uses the dual order on the target. -/
lemma improve (o : OMinimal L M) (h : A.Definable₂ L (UnaryGraph D f))
    {s t : M} (st : s < t) (hd : Ioo s t ⊆ D) {c : Ordering}
    (hc : UniformComparison f c (Ioo s t)) :
    ∃ a b : M, a < b ∧ Ioo a b ⊆ Ioo s t ∧ ContinuousOn f (Ioo a b) := by
  obtain ⟨ne,dense,hl,hu,_⟩ := o.1
  by_cases he : c = .eq
  · subst c
    obtain ⟨z,hz⟩ := nonempty_Ioo.mpr st
    refine ⟨s,t,st,Subset.rfl,continuousOn_const (c := f z) |>.congr ?_⟩
    intro x hx
    rcases lt_trichotomy x z with l|rfl|l
    · exact compare_eq_iff_eq.mp (hc x hx z hz l)
    · rfl
    · exact (compare_eq_iff_eq.mp (hc z hz x hx l)).symm
  have inj : InjOn f (Ioo s t) := by
    intro x hx y hy hxy
    rcases lt_trichotomy x y with l|e|l
    · exact (he ((hc x hx y hy l).symm.trans (compare_eq_iff_eq.mpr hxy))).elim
    · exact e
    · exact (he ((hc y hy x hx l).symm.trans (compare_eq_iff_eq.mpr hxy.symm))).elim
  have hg : (univ : Set M).Definable₂ L (UnaryGraph D f) := Definable.mono h (subset_univ _)
  obtain ⟨l,r,lr,hs⟩ := large o (imageDef hg (intervalDef o s t) hd)
    ((infI st).image inj)
  have hi : (Ioo s t ∩ f ⁻¹' Ioo l r).Infinite := by
    intro hf
    apply infI lr
    apply (hf.image f).subset
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hs hy
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  obtain ⟨a,b,ab,k⟩ := large o (preDef hg (intervalDef o s t) (intervalDef o l r) hd) hi
  refine ⟨a,b,ab,k.trans inter_subset_left,fun x hx => ContinuousAt.continuousWithinAt ?_⟩
  have hy : f x ∈ Ioo l r := (k hx).2
  exact contImage hc he (isOpen_Ioo.mem_nhds (k hx).1)
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy) hs)

end Unary

variable [TopologicalSpace M] [OrderTopology M]

theorem monotoneSubinterval (o : OMinimal L M) {A D : Set M} {f : M → M}
    (h : A.Definable₂ L (UnaryGraph D f)) (a b : M) (ab : a < b) (hd : Ioo a b ⊆ D) :
    ∃ s t : M, s < t ∧ Ioo s t ⊆ Ioo a b ∧ PreparedUnary f (Ioo s t) := by
  obtain ⟨s,t,st,sub,c,hc⟩ := uniformSub o h ab hd
  obtain ⟨l,r,lr,k,hcont⟩ := improve o h st (sub.trans hd) hc
  exact ⟨l,r,lr,k.trans sub,hcont,c,fun x hx y hy => hc x (k hx) y (k hy)⟩

namespace Unary

def Box (D : Set M) (f : M → M) (l r x : M) :=
  ∃ y, (x ∈ D ∧ y = f x) ∧ l < y ∧ y < r

/-- A first-order continuity test at interior points of the domain. -/
def Regular (D : Set M) (f : M → M) (x : M) :=
  ∀ l r, Box D f l r x → ∃ a b, (a < x ∧ x < b) ∧ ∀ y, a < y → y < b → Box D f l r y

lemma boxF (o : OMinimal L M) (h : A.Definable₂ L (UnaryGraph D f)) (i j k : ι) :
    Form L A (fun v : ι → M => Box D f (v i) (v j) (v k)) := by
  unfold Box
  apply exF
  exact conjF (graphF h _ _) (conjF (ltF o _ _) (ltF o _ _))

lemma regDef (o : OMinimal L M) (h : A.Definable₂ L (UnaryGraph D f)) :
    A.Definable₁ L {x | Regular D f x} := by
  change Form L A (fun v : Fin 1 → M => Regular D f (v 0))
  unfold Regular
  repeat' first |
    exact boxF o h _ _ _ | exact ltF o _ _ | apply allF | apply exF | apply impF | apply conjF

lemma reg_iff [NoMinOrder M] [NoMaxOrder M] {x : M} (hx : D ∈ 𝓝 x) :
    Regular D f x ↔ ContinuousAt f x := by
  constructor
  · intro hr
    apply Filter.tendsto_def.mpr
    intro S hs
    obtain ⟨l,r,hy,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
    obtain ⟨a,b,hab,k⟩ := hr l r ⟨f x,⟨mem_of_mem_nhds hx,rfl⟩,hy⟩
    apply Filter.mem_of_superset (Ioo_mem_nhds hab.1 hab.2)
    intro z hz
    obtain ⟨_,⟨_,rfl⟩,hh⟩ := k z hz.1 hz.2
    exact sub hh
  · rintro hc l r ⟨_,⟨_,rfl⟩,hy⟩
    obtain ⟨a,b,hx',k⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (Filter.inter_mem hx (hc.preimage_mem_nhds (Ioo_mem_nhds hy.1 hy.2)))
    exact ⟨a,b,hx',fun y ay yb => ⟨f y,⟨(k ⟨ay,yb⟩).1,rfl⟩,(k ⟨ay,yb⟩).2⟩⟩

def Good (D : Set M) (f : M → M) (c : Ordering) : Set M :=
  {x | ∃ a b, (a < x ∧ x < b) ∧
    (∀ y, a < y → y < b → y ∈ D ∧ Regular D f y) ∧
    ∀ y, a < y → y < b → ∀ z, a < z → z < b → y < z → Color D f c y z}

lemma goodDef (o : OMinimal L M) (h : A.Definable₂ L (UnaryGraph D f)) (c : Ordering) :
    A.Definable₁ L (Good D f c) := by
  change Form L A (fun v : Fin 1 → M => v 0 ∈ Good D f c)
  simp only [Good,mem_ofPred_eq]
  repeat' first |
    exact binaryF (R := Color D f c) (colorDef o h c) _ _ |
    exact unaryF (domain h) _ | exact unaryF (regDef o h) _ | exact ltF o _ _ | apply allF | apply exF | apply impF | apply conjF


variable {S T : Set M}
/-- The leftmost convex component, defined without choosing a parameter in it. -/
def FirstPart (S : Set M) := {x | x ∈ S ∧ ∀ y ∈ S, ∀ z, y ≤ z → z ≤ x → z ∈ S}

lemma downFirst {x z : M} (hx : x ∈ FirstPart S) (hz : z ∈ S) (zx : z ≤ x) :
    z ∈ FirstPart S := ⟨hz,fun y hy w yw wz => hx.2 y hy w yw (wz.trans zx)⟩

lemma extendFirst {x z : M} (hx : x ∈ FirstPart S) (hz : z ∈ S)
    (h : Icc x z ⊆ S) : z ∈ FirstPart S := by
  refine ⟨hz,fun y hy w yw wz => ?_⟩
  rcases le_total w x with wx|xw
  · exact hx.2 y hy w yw wx
  · exact h ⟨xw,wz⟩

lemma sameFirst (ht : OrdConnected T) (hs : T ⊆ S) {x : M}
    (hx : x ∈ T) (hf : x ∈ FirstPart S) : T ⊆ FirstPart S :=
  fun _ hz => extendFirst hf (hs hz) ((ht.out hx hz).trans hs)

lemma firstOpen [NoMinOrder M] [NoMaxOrder M] (h : IsOpen S) :
    IsOpen (FirstPart S) ∧ IsOpen (S \ FirstPart S) := by
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨l,r,hh,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.mem_nhds hx.1)
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hh)
      (sameFirst ordConnected_Ioo sub hh hx)
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨l,r,hh,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.mem_nhds hx.1)
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hh)
      (fun y hy => ⟨sub hy,fun hf => hx.2 (sameFirst ordConnected_Ioo sub hy hf hh)⟩)

lemma openPiece (o : OMinimal L M) (h : A.Definable₁ L S) (hop : IsOpen S)
    (hc : OrdConnected S) (hne : S.Nonempty) : LinePiece S := by
  obtain ⟨ne,dense,hl,hu,_⟩ := o.1
  obtain ⟨a,b,ha,hb⟩ := noUnrealizedCuts o h
  have sub : S ⊆ openInterval a b := by
    intro x hx
    obtain ⟨l,r,hx',k⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hop.mem_nhds hx)
    obtain ⟨y,ly,yx⟩ := exists_between hx'.1
    obtain ⟨z,xz,zr⟩ := exists_between hx'.2
    exact ⟨(ha.1 (mem_image_of_mem _ (k ⟨ly,yx.trans hx'.2⟩))).trans_lt
        (WithBotTop.coe_lt_coe.mpr yx),
      (WithBotTop.coe_lt_coe.mpr xz).trans_le
        (hb.1 (mem_image_of_mem _ (k ⟨hx'.1.trans xz,zr⟩)))⟩
  obtain ⟨x,hx⟩ := hne
  refine .inr ⟨a,b,(sub hx).1.trans (sub hx).2,Subset.antisymm sub ?_⟩
  intro y hy
  obtain ⟨_,⟨s,hs,rfl⟩,_,sy⟩ := ha.exists_between hy.1
  obtain ⟨_,⟨t,ht,rfl⟩,yt,_⟩ := hb.exists_between hy.2
  exact hc.out hs ht ⟨(WithBotTop.coe_lt_coe.mp sy).le,(WithBotTop.coe_lt_coe.mp yt).le⟩

def Split (L : Language.{u,v}) {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] (A : Set M) (f : M → M) (S : Set M) :=
  ∃ P : Set (Set M), P.Finite ∧ ⋃₀ P = S ∧ P.PairwiseDisjoint id ∧
      ∀ U ∈ P, A.Definable₁ L U ∧ LinePiece U ∧ PreparedUnary f U

lemma splitEmpty : Split L A f ∅ :=
  ⟨∅,finite_empty,sUnion_empty,by simp [PairwiseDisjoint],by simp⟩

lemma splitOne (h : A.Definable₁ L S) (hs : LinePiece S) (hf : PreparedUnary f S) :
    Split L A f S :=
  ⟨{S},finite_singleton _,sUnion_singleton _,by simp [PairwiseDisjoint],
    fun U hu => (mem_singleton_iff.mp hu).symm ▸ ⟨h,hs,hf⟩⟩

lemma Split.add (s : Split L A f S) (t : Split L A f T) (d : Disjoint S T) :
    Split L A f (S ∪ T) := by
  obtain ⟨P,hp,rfl,dp,kp⟩ := s
  obtain ⟨Q,hq,rfl,dq,kq⟩ := t
  exact ⟨P ∪ Q,hp.union hq,sUnion_union _ _,pairwiseDisjoint_union.mpr ⟨dp,dq,
    fun _ hu _ hv _ => d.mono (subset_sUnion_of_mem hu) (subset_sUnion_of_mem hv)⟩,
    fun U hu => hu.elim (kp U) (kq U)⟩

lemma splitFinite (o : OMinimal L M) (h : A.Definable₁ L S) (hs : S.Finite) :
    Split L A f S := by
  induction hn : S.ncard using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · exact splitEmpty
    obtain ⟨⟨x,hx,hmin⟩,_⟩ := finiteExtrema o.1 h hs hne
    have h1 : A.Definable₁ L {x} := hx
    have h2 : A.Definable₁ L (S \ {x}) := Definable.sdiff h h1
    have lt : (S \ {x}).ncard < n := hn ▸ ncard_lt_ncard
      ⟨sdiff_subset,fun sub => (sub hmin.1).2 rfl⟩ hs
    have k : PreparedUnary f {x} := ⟨continuousOn_singleton _ _, .eq, by
      rintro y rfl z rfl l
      exact (lt_irrefl _ l).elim⟩
    have m := (splitOne h1 (.inl ⟨x,rfl⟩) k).add
      (ih _ lt h2 (hs.subset sdiff_subset) rfl) disjoint_sdiff_right
    rwa [union_sdiff_cancel (singleton_subset_iff.mpr hmin.1)] at m

/-- Peel off the first component. All pieces of the original finite cover that
meet this component lie in it, so the remaining cover strictly decreases. -/
lemma splitOpen (o : OMinimal L M) (h : A.Definable₁ L S) (hop : IsOpen S)
    (good : ∀ U ⊆ S, OrdConnected U → PreparedUnary f U) :
    Split L A f S := by
  obtain ⟨ne,dense,hl,hu,_⟩ := o.1
  obtain ⟨P,hp,pp,eq⟩ := o.2 _ _ h
  induction hn : P.ncard using Nat.strong_induction_on generalizing S P with
  | h n ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · exact splitEmpty
    obtain ⟨T,hT,k⟩ := frequentPiece hp S hne (· ≤ ·)
      (fun x hx y hy => ⟨min x y,min_rec' (· ∈ S) hx hy,fun _ h => le_min_iff.mp h⟩)
      (fun x hx => ⟨x,hx,le_rfl,eq ▸ hx⟩)
    have sub : ∀ U ∈ P, U ⊆ S := fun U hu => eq.symm ▸ subset_sUnion_of_mem hu
    obtain ⟨x,hx⟩ := hne
    obtain ⟨z,hz,_,zt⟩ := k x hx
    have zf : z ∈ FirstPart S := by
      refine ⟨hz,?_⟩
      intro y hy w yw wz
      obtain ⟨u,_,uy,ut⟩ := k y hy
      exact sub T hT ((convexPiece (pp T hT)).out ut zt ⟨uy.trans yw,wz⟩)
    have cf : OrdConnected (FirstPart S) := ordConnected_def.mpr fun a ha b hb _ hw =>
      downFirst hb (hb.2 a ha.1 _ hw.1 hw.2) hw.2
    have df : A.Definable₁ L (FirstPart S) := firstDef o h
    have op := firstOpen hop
    have sf := splitOne df (openPiece o df op.1 cf ⟨z,zf⟩) (good _ (fun _ h => h.1) cf)
    let Q := {U ∈ P | Disjoint U (FirstPart S)}
    have qsub : Q ⊆ P := fun _ h => h.1
    have lt : Q.ncard < n := by
      rw [← hn]
      exact ncard_lt_ncard ⟨qsub,fun hq => Set.disjoint_left.mp (hq hT).2 zt zf⟩ hp
    have eq' : S \ FirstPart S = ⋃₀ Q := by
      ext y
      constructor
      · intro hy
        obtain ⟨U,hU,hyu⟩ := mem_sUnion.mp (show y ∈ ⋃₀ P from eq ▸ hy.1)
        exact mem_sUnion.mpr ⟨U,⟨hU,Set.disjoint_left.mpr fun _ hu hf =>
          hy.2 (sameFirst (convexPiece (pp U hU)) (sub U hU) hu hf hyu)⟩,hyu⟩
      · intro hy
        obtain ⟨U,hU,hyu⟩ := mem_sUnion.mp hy
        exact ⟨sub U hU.1 hyu,Set.disjoint_left.mp hU.2 hyu⟩
    have dr : A.Definable₁ L (S \ FirstPart S) := Definable.sdiff h df
    have sr := ih _ lt dr op.2 (fun U hu => good U (hu.trans sdiff_subset))
      Q (hp.subset qsub) (fun U hu => pp U hu.1) eq' rfl
    have m := sf.add sr disjoint_sdiff_right
    rwa [union_sdiff_cancel (show FirstPart S ⊆ S from fun _ h => h.1)] at m

lemma goodSub {c : Ordering} : Good D f c ⊆ D := by
  rintro x ⟨a,b,hx,k,_⟩
  exact (k x hx.1 hx.2).1

lemma goodLocal {c : Ordering} {x : M} (hx : x ∈ Good D f c) :
    ∃ a b, x ∈ Ioo a b ∧ UniformComparison f c (Ioo a b) := by
  obtain ⟨a,b,hx,_,k⟩ := hx
  exact ⟨a,b,hx,fun y hy z hz yz => (k y hy.1 hy.2 z hz.1 hz.2 yz).2.2⟩

lemma goodUnique [DenselyOrdered M] {c d : Ordering} {x : M}
    (h : x ∈ Good D f c) (k : x ∈ Good D f d) : c = d := by
  obtain ⟨a,b,hx,hc⟩ := goodLocal h
  obtain ⟨l,r,hx',hd⟩ := goodLocal k
  obtain ⟨y,xy,hy⟩ := exists_between (lt_min hx.2 hx'.2)
  obtain ⟨yb,yr⟩ := lt_min_iff.mp hy
  exact (hc x hx y ⟨hx.1.trans xy,yb⟩ xy).symm.trans (hd x hx' y ⟨hx'.1.trans xy,yr⟩ xy)

lemma splitGood (o : OMinimal L M) (h : A.Definable₂ L (UnaryGraph D f)) (c : Ordering) :
    Split L A f (Good D f c) := by
  obtain ⟨ne,dense,hl,hu,_⟩ := o.1
  apply splitOpen o (goodDef o h c)
  · apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨a,b,hx,k,p⟩
    exact Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) (fun y hy => ⟨a,b,hy,k,p⟩)
  intro U hu hc
  refine ⟨?_,c,globalComparison o h U hc (hu.trans goodSub) c (fun _ hx => goodLocal (hu hx))⟩
  intro x hx
  obtain ⟨a,b,hx',k,_⟩ := hu hx
  have hd : D ∈ 𝓝 x := Filter.mem_of_superset (Ioo_mem_nhds hx'.1 hx'.2)
    (fun y hy => (k y hy.1 hy.2).1)
  exact ((reg_iff hd).mp (k x hx'.1 hx'.2).2).continuousWithinAt

def Nice (D : Set M) (f : M → M) := Good D f .lt ∪ Good D f .eq ∪ Good D f .gt

lemma niceMem {x : M} {c : Ordering} (h : x ∈ Good D f c) : x ∈ Nice D f := by
  cases c
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr h

lemma exceptional (o : OMinimal L M) (h : A.Definable₂ L (UnaryGraph D f))
    (he : A.Definable₁ L (D \ Nice D f)) : (D \ Nice D f).Finite := by
  obtain ⟨ne,dense,hl,hu,_⟩ := o.1
  by_contra hi
  obtain ⟨a,b,ab,sub⟩ := large o he hi
  obtain ⟨s,t,st,k,hc,c,cmp⟩ := monotoneSubinterval o h a b ab (sub.trans sdiff_subset)
  have hd : Ioo s t ⊆ D := k.trans (sub.trans sdiff_subset)
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr st
  apply (sub (k hx)).2
  refine niceMem (c := c) ⟨s,t,hx,?_,?_⟩
  · intro y sy yt
    have hy := Ioo_mem_nhds sy yt
    exact ⟨hd ⟨sy,yt⟩,(reg_iff (Filter.mem_of_superset hy hd)).mpr (hc.continuousAt hy)⟩
  · exact fun y sy yt z sz zt yz =>
      ⟨hd ⟨sy,yt⟩,hd ⟨sz,zt⟩,cmp y ⟨sy,yt⟩ z ⟨sz,zt⟩ yz⟩

end Unary

theorem unaryPartition (o : OMinimal L M) {A D : Set M} {f : M → M}
    (h : A.Definable₂ L (UnaryGraph D f)) :
    ∃ P : Set (Set M), P.Finite ∧ ⋃₀ P = D ∧ P.PairwiseDisjoint id ∧
      ∀ S ∈ P, A.Definable₁ L S ∧ LinePiece S ∧ PreparedUnary f S := by
  obtain ⟨ne,dense,hl,hu,_⟩ := o.1
  have dn : A.Definable₁ L (Nice D f) :=
    Definable.union (Definable.union (goodDef o h .lt) (goodDef o h .eq)) (goodDef o h .gt)
  have de : A.Definable₁ L (D \ Nice D f) := Definable.sdiff (domain h) dn
  have dis : ∀ c d, c ≠ d → Disjoint (Good D f c) (Good D f d) :=
    fun _ _ n => Set.disjoint_left.mpr fun _ hx hy => n (goodUnique hx hy)
  have sn : Split L A f (Nice D f) :=
    ((splitGood o h .lt).add (splitGood o h .eq) (dis _ _ (by decide))).add
      (splitGood o h .gt) (Set.disjoint_union_left.mpr ⟨dis _ _ (by decide),dis _ _ (by decide)⟩)
  have sub : Nice D f ⊆ D := union_subset (union_subset goodSub goodSub) goodSub
  have k := sn.add (splitFinite o de (exceptional o h de)) disjoint_sdiff_right
  rw [union_sdiff_cancel sub] at k
  exact k

namespace Unary

local notation "C" => WithBotTop.coe (ι := M)

lemma extDef (o : OMinimal L M) (a b : WithBotTop M) :
    (univ : Set M).Definable₁ L (openInterval a b) := by
  have lo : (univ : Set M).Definable₁ L {x | a < C x} := by
    cases a using WithBotTop.rec with
    | bot =>
      have e : {x : M | (⊥ : WithBotTop M) < C x} = univ :=
        eq_univ_of_forall fun x => bot_lt_iff_ne_bot.mpr (WithBotTop.coe_ne_bot x)
      rw [e]
      exact definable_univ
    | coe x =>
      simp only [WithBotTop.coe_lt_coe]
      exact fixedLeft (R := (· < ·)) o.1.2.2.2.2 x
    | top =>
      simp only [not_top_lt, ofPred_false]
      exact definable_empty
  have hi : (univ : Set M).Definable₁ L {x | C x < b} := by
    cases b using WithBotTop.rec with
    | top =>
      have e : {x : M | C x < (⊤ : WithBotTop M)} = univ :=
        eq_univ_of_forall fun x => lt_top_iff_ne_top.mpr (WithBotTop.coe_ne_top x)
      rw [e]
      exact definable_univ
    | coe x =>
      simp only [WithBotTop.coe_lt_coe]
      exact fixedLeft (R := (· > ·)) (dualRel (R := (· < ·)) o.1.2.2.2.2) x
    | bot =>
      simp only [not_lt_bot, ofPred_false]
      exact definable_empty
  exact Definable.inter lo hi

/-- Depending on the direction of approach and the comparison, the limit is
the extended infimum or supremum of the image. -/
lemma limOn (o : OMinimal L M) (h : A.Definable₂ L (UnaryGraph D f))
    {S : Set M} (hs : (univ : Set M).Definable₁ L S) (hd : S ⊆ D)
    (ne : S.Nonempty) {c : Ordering} (hc : UniformComparison f c S)
    (r : M → M → Prop) (hr : r = (· < ·) ∨ r = (· > ·))
    (E : (M → Prop) → Prop) (basis : ∀ x ∈ S, ∀ p : M → Prop,
      (∀ y ∈ S, r y x → p y) → E p) : ∃ l, Approaches f l E := by
  have hg : (univ : Set M).Definable₂ L (UnaryGraph D f) := Definable.mono h (subset_univ _)
  obtain ⟨a,b,ha,hb⟩ := noUnrealizedCuts o (imageDef hg hs hd)
  have inc : (∀ x ∈ S, ∀ y ∈ S, x < y → f x ≤ f y) ∨
      (∀ x ∈ S, ∀ y ∈ S, x < y → f y ≤ f x) := by
    cases c
    · exact .inl fun x hx y hy xy => (compare_lt_iff_lt.mp (hc x hx y hy xy)).le
    · exact .inl fun x hx y hy xy => (compare_eq_iff_eq.mp (hc x hx y hy xy)).le
    · exact .inr fun x hx y hy xy => (compare_gt_iff_gt.mp (hc x hx y hy xy)).le
  have dir : (∀ x ∈ S, ∀ y ∈ S, r y x → f y ≤ f x) ∨
      (∀ x ∈ S, ∀ y ∈ S, r y x → f x ≤ f y) := by
    rcases hr with rfl | rfl
    · exact inc.imp (fun k x hx y hy => k y hy x hx) (fun k x hx y hy => k y hy x hx)
    · exact inc.symm
  obtain ⟨z,hz⟩ := ne
  rcases dir with k|k
  · refine ⟨a,?_,?_⟩
    · intro t ta
      apply basis z hz
      intro y hy _
      exact WithBotTop.coe_lt_coe.mp (ta.trans_le
        (ha.1 (mem_image_of_mem _ (mem_image_of_mem _ hy))))
    · intro t at'
      obtain ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,_,xt⟩ := ha.exists_between at'
      exact basis x hx _ (fun y hy yx => (k x hx y hy yx).trans_lt
        (WithBotTop.coe_lt_coe.mp xt))
  · refine ⟨b,?_,?_⟩
    · intro t tb
      obtain ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,tx,_⟩ := hb.exists_between tb
      exact basis x hx _ (fun y hy yx => (WithBotTop.coe_lt_coe.mp tx).trans_le
        (k x hx y hy yx))
    · intro t bt
      apply basis z hz
      intro y hy _
      exact WithBotTop.coe_lt_coe.mp ((hb.1 (mem_image_of_mem _ (mem_image_of_mem _ hy))).trans_lt bt)

end Unary

theorem unaryLimits (o : OMinimal L M) {A D : Set M} {f : M → M}
    (h : A.Definable₂ L (UnaryGraph D f)) (a b : WithBotTop M) (ab : a < b)
    (hd : openInterval a b ⊆ D) :
    (∃ l, Approaches f l (fun p => ∃ t ∈ openInterval a b, ∀ x ∈ openInterval a t, p x)) ∧
    (∃ l, Approaches f l (fun p => ∃ t ∈ openInterval a b, ∀ x ∈ openInterval t b, p x)) := by
  obtain ⟨ne,dense,hl,hu,_⟩ := o.1
  obtain ⟨P,hP,eq,_,hp⟩ := unaryPartition o h
  let J := openInterval a b
  have hj : J.Nonempty := between ab
  obtain ⟨z,hz⟩ := hj
  constructor
  · obtain ⟨T,hT,ht⟩ := frequentPiece hP J ⟨z,hz⟩ (· < ·)
      (fun x hx y hy => ⟨min x y,min_rec' (· ∈ J) hx hy,fun _ h => lt_min_iff.mp h⟩)
      (by
        intro x hx
        obtain ⟨y,ay,yx⟩ := between hx.1
        have hy : y ∈ J := ⟨ay,yx.trans hx.2⟩
        exact ⟨y,hy,WithBotTop.coe_lt_coe.mp yx,eq.symm ▸ hd hy⟩)
    obtain ⟨_,pt,_,c,hc⟩ := hp T hT
    obtain ⟨t,htj,_,htt⟩ := ht z hz
    have sub : openInterval a t ⊆ J := fun _ hx => ⟨hx.1,hx.2.trans htj.2⟩
    have st : openInterval a t ⊆ T := by
      intro x hx
      obtain ⟨y,_,yx,hy⟩ := ht x (sub hx)
      exact (convexPiece pt).out hy htt ⟨yx.le,(WithBotTop.coe_lt_coe.mp hx.2).le⟩
    apply limOn o h (extDef o a t) (sub.trans hd) (between htj.1)
      (c := c) (fun x hx y hy => hc x (st hx) y (st hy)) (· < ·) (.inl rfl)
    intro x hx p k
    exact ⟨x,sub hx,fun y hy => k y ⟨hy.1,hy.2.trans hx.2⟩ (WithBotTop.coe_lt_coe.mp hy.2)⟩
  · obtain ⟨T,hT,ht⟩ := frequentPiece hP J ⟨z,hz⟩ (· > ·)
      (fun x hx y hy => ⟨max x y,max_rec' (· ∈ J) hx hy,fun _ h => max_lt_iff.mp h⟩)
      (by
        intro x hx
        obtain ⟨y,xy,yb⟩ := between hx.2
        have hy : y ∈ J := ⟨hx.1.trans xy,yb⟩
        exact ⟨y,hy,WithBotTop.coe_lt_coe.mp xy,eq.symm ▸ hd hy⟩)
    obtain ⟨_,pt,_,c,hc⟩ := hp T hT
    obtain ⟨t,htj,_,htt⟩ := ht z hz
    have sub : openInterval t b ⊆ J := fun _ hx => ⟨htj.1.trans hx.1,hx.2⟩
    have st : openInterval t b ⊆ T := by
      intro x hx
      obtain ⟨y,_,xy,hy⟩ := ht x (sub hx)
      exact (convexPiece pt).out htt hy ⟨(WithBotTop.coe_lt_coe.mp hx.1).le,le_of_lt xy⟩
    apply limOn o h (extDef o t b) (sub.trans hd) (between htj.2)
      (c := c) (fun x hx y hy => hc x (st hx) y (st hy)) (· > ·) (.inr rfl)
    intro x hx p k
    exact ⟨x,sub hx,fun y hy => k y ⟨hx.1.trans hy.1,hy.2⟩ (WithBotTop.coe_lt_coe.mp hy.1)⟩

end JointFoundations.FND03
