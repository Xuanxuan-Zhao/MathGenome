import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.BadHeight
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Planar
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Set.Finite.Lattice

set_option linter.unusedSectionVars false
open Set FirstOrder Filter
open scoped Topology
universe u v w
namespace JointFoundations.FND03
open Unary Planar
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
  [topo : TopologicalSpace M] [ot : OrderTopology M]
  {A D : Set M} {Y : Set (M × M)} {f : M → M}
namespace Planar

lemma pieceNear (o : OMinimal L M) (h : LinePiece D) :
    ∀ᶠ a in cofinite, a ∈ D → D ∈ 𝓝 a := by
  obtain ⟨ne,dense,hl,hu,_⟩ := o.1
  rcases h with ⟨x,rfl⟩ | ⟨l,r,_,rfl⟩
  · filter_upwards [show {x}ᶜ ∈ (cofinite : Filter M) from by simp [mem_cofinite] ]
      with a ha hx
    exact (ha hx).elim
  apply Eventually.of_forall
  intro a ha
  obtain ⟨s,ls,sa⟩ := between ha.1
  obtain ⟨t,at',tr⟩ := between ha.2
  exact mem_of_superset (Ioo_mem_nhds (WithBotTop.coe_lt_coe.mp sa)
    (WithBotTop.coe_lt_coe.mp at')) fun z hz =>
      ⟨ls.trans (WithBotTop.coe_lt_coe.mpr hz.1),(WithBotTop.coe_lt_coe.mpr hz.2).trans tr⟩

lemma nearSet (o : OMinimal L M) (h : A.Definable₁ L D) :
    ∀ᶠ a in cofinite, a ∈ D → D ∈ 𝓝 a := by
  obtain ⟨P,hP,hp,rfl⟩ := o.2 _ _ h
  have e : ∀ᶠ a in cofinite, ∀ S ∈ P, a ∈ S → S ∈ 𝓝 a :=
    (eventually_all_finite hP).mpr fun S hs => pieceNear o (hp S hs)
  filter_upwards [e] with a ha hx
  obtain ⟨S,hs,hx⟩ := mem_sUnion.mp hx
  exact mem_of_superset (ha S hs hx) (subset_sUnion_of_mem hs)

lemma nearGraph (o : OMinimal L M) (h : A.Definable₂ L (UnaryGraph D f)) :
    ∀ᶠ a in cofinite, a ∈ D → ∀ᶠ x in 𝓝 a, x ∈ D ∧ ContinuousAt f x := by
  obtain ⟨P,hP,eq,_,hp⟩ := unaryPartition o h
  have e : ∀ᶠ a in cofinite, ∀ S ∈ P, a ∈ S → S ∈ 𝓝 a :=
    (eventually_all_finite hP).mpr fun S hs => pieceNear o (hp S hs).2.1
  filter_upwards [e] with a ha hx
  rw [← eq] at hx
  obtain ⟨S,hs,hx⟩ := mem_sUnion.mp hx
  have hn := ha S hs hx
  filter_upwards [hn,eventually_eventually_nhds.mpr (show ∀ᶠ x in 𝓝 a, x ∈ S from hn)]
    with x hS hn'
  exact ⟨eq ▸ mem_sUnion_of_mem hS hs,(hp S hs).2.2.1.continuousAt hn'⟩

lemma relationGraph {R : M → M → Prop} (h : A.Definable₂ L {p | R p.1 p.2})
    (hu : ∀ x y z, R x y → R x z → y = z) :
    ∃ f : M → M, A.Definable₂ L (UnaryGraph {x | ∃ y, R x y} f) ∧
      ∀ x, (∃ y, R x y) → R x (f x) := by
  classical
  let g := fun x => if e : ∃ y, R x y then e.choose else x
  have hg : ∀ x, (∃ y, R x y) → R x (g x) := by
    intro x e
    simp only [g,dite_eq_left e]
    exact e.choose_spec
  refine ⟨g,?_,hg⟩
  have eq : UnaryGraph {x | ∃ y, R x y} g = {p | R p.1 p.2} := by
    ext ⟨x,y⟩
    change ((∃ z, R x z) ∧ y = g x) ↔ R x y
    exact ⟨fun ⟨e,he⟩ => he.symm ▸ hg x e,fun hy =>
      ⟨⟨y,hy⟩,hu _ _ _ hy (hg x ⟨y,hy⟩)⟩⟩
  rwa [eq]

lemma nearRelation (o : OMinimal L M) {R : M → M → Prop}
    (h : A.Definable₂ L {p | R p.1 p.2})
    (hu : ∀ x y z, R x y → R x z → y = z) :
    ∀ᶠ a in cofinite, (∀ᶠ x in 𝓝 a, ¬∃ y, R x y) ∨
      ∃ g : M → M, ∀ᶠ x in 𝓝 a, R x (g x) ∧ ContinuousAt g x := by
  obtain ⟨g,hg,hs⟩ := relationGraph h hu
  filter_upwards [nearSet (D := {x | ∃ y, R x y}ᶜ) o (Definable.compl (domain hg)),nearGraph o hg] with a he hn
  by_cases ha : ∃ y, R a y
  · exact .inr ⟨g,(hn ha).mono fun x hx => ⟨hs x hx.1,hx.2⟩⟩
  · exact .inl (he ha)

lemma nearUpper (o : OMinimal L M) (h : A.Definable₂ L Y)
    (hf : ∀ x : M, {y | (x,y) ∈ Y}.Finite) :
    ∀ᶠ a in cofinite, high Y a ∧ ∀ b : M, (∀ y, (a,y) ∈ Y → y < b) →
      ∃ r < b, ∀ᶠ x in 𝓝 a, ∀ y, (x,y) ∈ Y → y ≤ r := by
  obtain ⟨ne,dense,hl,hu,_⟩ := o.1
  let R := fun x y => IsGreatest {z | (x,z) ∈ Y} y
  have hd : A.Definable₂ L {p | R p.1 p.2} := by
    change Form L A (fun v : Fin 2 → M => (v 0,v 1) ∈ Y ∧
      ∀ z, (v 0,z) ∈ Y → z ≤ v 1)
    refine conjF h ?_
    apply allF
    exact impF (yF h _ _) (leF o _ _)
  filter_upwards [nearRelation (R := R) o hd (fun _ _ _ h₁ h₂ => h₁.unique h₂)] with a ha
  rcases ha with he | ⟨g,hg⟩
  · have k (r : M) : ∀ᶠ x in 𝓝 a, ∀ y, (x,y) ∈ Y → y ≤ r := by
      filter_upwards [he] with x hx y hy
      obtain ⟨z,hz,hm⟩ := exists_max_image _ id (hf x) ⟨y,hy⟩
      exact (hx ⟨z,hz,fun _ hh => hm _ hh⟩).elim
    refine ⟨⟨a,k a⟩,fun b _ => ?_⟩
    obtain ⟨r,hr⟩ := exists_lt b
    exact ⟨r,hr,k r⟩
  have ga := hg.self_of_nhds
  have k (r : M) (hr : g a < r) : ∀ᶠ x in 𝓝 a, ∀ y, (x,y) ∈ Y → y ≤ r := by
    filter_upwards [hg,ga.2 (gt_mem_nhds hr)] with x hx lt y hy
    exact (hx.1.2 hy).trans (le_of_lt lt)
  obtain ⟨s,hs⟩ := exists_gt (g a)
  refine ⟨⟨s,k s hs⟩,fun b hb => ?_⟩
  obtain ⟨r,hr,rb⟩ := exists_between (hb _ ga.1.1)
  exact ⟨r,rb,k r hr⟩

lemma nearLower (o : OMinimal L M) (h : A.Definable₂ L Y)
    (hf : ∀ x : M, {y | (x,y) ∈ Y}.Finite) :
    ∀ᶠ a in cofinite, low Y a ∧ ∀ b : M, (∀ y, (a,y) ∈ Y → b < y) →
      ∃ r > b, ∀ᶠ x in 𝓝 a, ∀ y, (x,y) ∈ Y → r ≤ y := by
  obtain ⟨ne,dense,hl,hu,_⟩ := o.1
  let R := fun x y => IsLeast {z | (x,z) ∈ Y} y
  have hd : A.Definable₂ L {p | R p.1 p.2} := by
    change Form L A (fun v : Fin 2 → M => (v 0,v 1) ∈ Y ∧
      ∀ z, (v 0,z) ∈ Y → v 1 ≤ z)
    refine conjF h ?_
    apply allF
    exact impF (yF h _ _) (leF o _ _)
  filter_upwards [nearRelation (R := R) o hd (fun _ _ _ h₁ h₂ => h₁.unique h₂)] with a ha
  rcases ha with he | ⟨g,hg⟩
  · have k (r : M) : ∀ᶠ x in 𝓝 a, ∀ y, (x,y) ∈ Y → r ≤ y := by
      filter_upwards [he] with x hx y hy
      obtain ⟨z,hz,hm⟩ := exists_min_image _ id (hf x) ⟨y,hy⟩
      exact (hx ⟨z,hz,fun _ hh => hm _ hh⟩).elim
    refine ⟨⟨a,k a⟩,fun b _ => ?_⟩
    obtain ⟨r,hr⟩ := exists_gt b
    exact ⟨r,hr,k r⟩
  have ga := hg.self_of_nhds
  have k (r : M) (hr : r < g a) : ∀ᶠ x in 𝓝 a, ∀ y, (x,y) ∈ Y → r ≤ y := by
    filter_upwards [hg,ga.2 (lt_mem_nhds hr)] with x hx lt y hy
    exact (le_of_lt lt).trans (hx.1.2 hy)
  obtain ⟨s,hs⟩ := exists_lt (g a)
  refine ⟨⟨s,k s hs⟩,fun b hb => ?_⟩
  obtain ⟨r,rb,hr⟩ := exists_between (hb _ ga.1.1)
  exact ⟨r,rb,k r hr⟩

/-- Isolate a definable partial graph from all other points of the fibers. -/
lemma graphGood (o : OMinimal L M) (h : A.Definable₂ L Y)
    (hf : ∀ x : M, {y | (x,y) ∈ Y}.Finite)
    (hg : A.Definable₂ L (UnaryGraph D f)) :
    ∀ᶠ a in cofinite, a ∈ D → good Y a (WithBotTop.coe (f a)) := by
  let B := {p : M × M | p ∈ Y ∧ ∃ z, (p.1 ∈ D ∧ z = f p.1) ∧ p.2 < z}
  let T := {p : M × M | p ∈ Y ∧ ∃ z, (p.1 ∈ D ∧ z = f p.1) ∧ z < p.2}
  let S := {x | ∃ z, (x ∈ D ∧ z = f x) ∧ (x,z) ∈ Y}
  have hb : A.Definable₂ L B := by
    change Form L A (fun v : Fin 2 → M => (v 0,v 1) ∈ Y ∧
      ∃ z, (v 0 ∈ D ∧ z = f (v 0)) ∧ v 1 < z)
    refine conjF h ?_
    apply exF
    exact conjF (graphF hg _ _) (ltF o _ _)
  have ht : A.Definable₂ L T := by
    change Form L A (fun v : Fin 2 → M => (v 0,v 1) ∈ Y ∧
      ∃ z, (v 0 ∈ D ∧ z = f (v 0)) ∧ z < v 1)
    refine conjF h ?_
    apply exF
    exact conjF (graphF hg _ _) (ltF o _ _)
  have hs : A.Definable₁ L S := by
    change Form L A (fun v : Fin 1 → M => ∃ z, (v 0 ∈ D ∧ z = f (v 0)) ∧ (v 0,z) ∈ Y)
    apply exF
    exact conjF (graphF hg _ _) (yF h _ _)
  filter_upwards [nearGraph o hg,nearSet o hs,nearSet (D := Sᶜ) o (Definable.compl hs),
    nearUpper o hb (fun x => (hf x).subset fun _ hy => hy.1),
    nearLower o ht (fun x => (hf x).subset fun _ hy => hy.1)] with a ha hin hout hB hT ad
  obtain ⟨l,lf,hl⟩ := hB.2 (f a) (by
    rintro y ⟨_,z,⟨_,hz⟩,hy⟩
    exact hy.trans_eq hz)
  obtain ⟨r,fr,hr⟩ := hT.2 (f a) (by
    rintro y ⟨_,z,⟨_,hz⟩,hy⟩
    exact hz.symm.trans_lt hy)
  have uniq : ∀ᶠ x in 𝓝 a, ∀ y, slice Y l r x y → y = f x := by
    filter_upwards [ha ad,hl,hr] with x hx h₁ h₂ y hy
    exact le_antisymm (le_of_not_gt fun lt =>
      hy.2.2.not_ge (h₂ y ⟨hy.1,_,⟨hx.1,rfl⟩,lt⟩))
      (le_of_not_gt fun lt => hy.2.1.not_ge (h₁ y ⟨hy.1,_,⟨hx.1,rfl⟩,lt⟩))
  by_cases e : a ∈ S
  · refine Or.inr ⟨l,r,⟨lf,fr⟩,f,rfl,?_⟩
    filter_upwards [uniq,ha ad,hin e,(ha ad).self_of_nhds.2 (Ioo_mem_nhds lf fr)]
      with x hu hx hs' hfr
    refine ⟨hx.2,fun y => ⟨hu y,?_⟩⟩
    rintro rfl
    obtain ⟨z,⟨_,hz⟩,hy⟩ := hs'
    exact ⟨hz ▸ hy,hfr⟩
  · refine Or.inl ⟨l,r,⟨lf,fr⟩,?_⟩
    filter_upwards [uniq,ha ad,hout e] with x hu hx hn y hy
    exact hn ⟨y,⟨hx.1,hu y hy⟩,hy.1⟩

end Planar

theorem finiteBadBases (o : OMinimal L M) {A : Set M} {Y : Set (M × M)}
    (h : A.Definable₂ L Y) (hf : ∀ x : M, {y | (x,y) ∈ Y}.Finite) :
    {a | ∃ b, ¬ good Y a b}.Finite := by
  let R := fun x y => IsLeast {z | ¬ good Y x z} (WithBotTop.coe y)
  obtain ⟨g,hg,hs⟩ := relationGraph (R := R) (badLocusDef o h).2.1
    (fun _ _ _ h₁ h₂ => WithBotTop.coe_injective (h₁.unique h₂))
  suffices e : ∀ᶠ a in cofinite, ¬ ∃ b, ¬ good Y a b by
    simpa only [compl_compl] using (mem_cofinite.mp
      (show {a | ∃ b, ¬ good Y a b}ᶜ ∈ cofinite from e))
  filter_upwards [nearUpper o h hf,nearLower o h hf,graphGood o h hf hg] with a hu hl he
  rintro ⟨b,hb⟩
  obtain ⟨_,_,_,_,⟨_,hall⟩ | ⟨μ,_,hm⟩⟩ := badHeight o h hf a
  · exact hb (hall b)
  cases μ using WithBotTop.rec with
  | bot => exact hm.1 hl.1
  | top => exact hm.1 hu.1
  | coe y => exact (hs a ⟨y,hm⟩).1 (he ⟨y,hm⟩)

namespace Planar

/-- A definable test locally constant at every point of a convex set
cannot change its truth value between two points of the set. -/
lemma propagateRight (o : OMinimal L M) {S : Set M} (hs : OrdConnected S)
    (hd : A.Definable₁ L D)
    (loc : ∀ a ∈ S, ∀ᶠ x in 𝓝 a, x ∈ D ↔ a ∈ D)
    {x y : M} (hx : x ∈ S) (hy : y ∈ S) (xy : x < y)
    (nx : x ∉ D) (ey : y ∈ D) : False := by
  obtain ⟨ne,dense,hl,hu,_⟩ := o.1
  let T := Ioi x ∩ D
  have ht : (univ : Set M).Definable₁ L T :=
    Definable.inter (fixedLeft (R := (· < ·)) o.1.2.2.2.2 x) (one hd)
  obtain ⟨l,r,hr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (loc x hx)
  have lb : r ∈ lowerBounds T := by
    intro z hz
    exact le_of_not_gt fun zr => nx ((hsub (show z ∈ Ioo l r from
      ⟨hr.1.trans hz.1,zr⟩)).mp hz.2)
  obtain ⟨d,gd⟩ := glbBounded o ht lb (show y ∈ T from ⟨xy,ey⟩)
  have xd := hr.2.trans_le (gd.2 lb)
  have dy := gd.1 (show y ∈ T from ⟨xy,ey⟩)
  obtain ⟨s,t,hm,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (loc d (hs.out hx hy ⟨xd.le,dy⟩))
  obtain ⟨w,hw,dw,wt⟩ := gd.exists_between hm.2
  have dd : d ∈ D := (k (show w ∈ Ioo s t from ⟨hm.1.trans_le dw,wt⟩)).mp hw.2
  obtain ⟨z,hz,zd⟩ := exists_between (max_lt xd hm.1)
  obtain ⟨xz,sz⟩ := max_lt_iff.mp hz
  exact zd.not_ge (gd.1 ⟨xz,(k (show z ∈ Ioo s t from ⟨sz,zd.trans hm.2⟩)).mpr dd⟩)

lemma constantTest (o : OMinimal L M) {S : Set M} (hs : OrdConnected S)
    (hd : A.Definable₁ L D)
    (loc : ∀ a ∈ S, ∀ᶠ x in 𝓝 a, x ∈ D ↔ a ∈ D)
    {x y : M} (hx : x ∈ S) (hy : y ∈ S) (nx : x ∉ D) : y ∉ D := by
  intro ey
  rcases lt_trichotomy x y with xy | rfl | yx
  · exact propagateRight o hs hd loc hx hy xy nx ey
  · exact nx ey
  · exact propagateRight (D := Dᶜ) o hs (Definable.compl hd)
      (fun a ha => (loc a ha).mono fun _ e => not_congr e) hy hx yx (fun n => n ey) nx

lemma domainLength (o : OMinimal L M) (h : A.Definable₂ L Y)
    (hf : ∀ x : M, {y | (x,y) ∈ Y}.Finite) {a : M} (ha : ∀ b, good Y a b) :
    ∃ k : ℕ, ∀ᶠ x in 𝓝 a, ∀ n, x ∈ dom Y n ↔ n < k := by
  obtain ⟨ne,dense,hl,hu,_⟩ := o.1
  obtain ⟨k,hi,_,_,⟨he,_⟩ | ⟨μ,_,hm⟩⟩ := badHeight o h hf a
  · refine ⟨k,?_⟩
    filter_upwards [initialNear hi,he] with x hx ex n
    refine ⟨?_,fun lt => (hx n lt).1⟩
    rintro ⟨y,hy⟩
    obtain ⟨i,ik,eq⟩ := (ex y).mp (orig hy)
    exact lt_of_not_ge fun kn => (earlier hf (ik.trans_le kn) hy).ne eq.symm
  · exact (hm.1 (ha μ)).elim

lemma sizeBound (o : OMinimal L M) (hf : ∀ x : M, {y | (x,y) ∈ Y}.Finite)
    {x : M} {k : ℕ} (hx : x ∉ dom Y k) : {y | (x,y) ∈ Y}.ncard ≤ k := by
  obtain ⟨ne,dense,hl,hu,_⟩ := o.1
  let g := fun i => branch Y i x
  have sub : {y | (x,y) ∈ Y} ⊆ g '' {i | i < k} := by
    intro y hy
    rcases splitRest hf k hy with ⟨i,hi,eq⟩ | h
    · exact ⟨i,hi,eq.symm⟩
    · exact (hx ⟨y,h⟩).elim
  have fin : {i | i < k}.Finite := finite_Iio k
  exact (ncard_le_ncard sub (fin.image g)).trans ((ncard_image_le fin).trans
    (by simp [ncard,Nat.encard_range]))

end Planar

include topo ot in
theorem planarBound (o : OMinimal L M) {A : Set M} {Y : Set (M × M)}
    (h : A.Definable₂ L Y) (hf : ∀ x : M, {y | (x,y) ∈ Y}.Finite) :
    ∃ N : ℕ, ∀ x : M, {y | (x,y) ∈ Y}.ncard ≤ N := by
  let E := {a | ∃ b, ¬ good Y a b}
  let size := fun x => {y | (x,y) ∈ Y}.ncard
  have de : A.Definable₁ L Eᶜ := Definable.compl (badLocusDef o h).1
  obtain ⟨P,hP,hp,eq⟩ := o.2 _ _ de
  have reg : BddAbove (⋃ S ∈ P, size '' S) := by
    apply hP.bddAbove_biUnion.mpr
    intro S hs
    have len (a : M) (ha : a ∈ S) : ∃ k : ℕ, ∀ᶠ x in 𝓝 a, ∀ n, x ∈ dom Y n ↔ n < k := by
      have na : a ∈ Eᶜ := eq.symm ▸ mem_sUnion_of_mem ha hs
      exact domainLength o h hf (fun b => Classical.byContradiction fun hn => na ⟨b,hn⟩)
    rcases S.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
    · simp
    obtain ⟨k,hk⟩ := len a ha
    have loc : ∀ b ∈ S, ∀ᶠ x in 𝓝 b, x ∈ dom Y k ↔ b ∈ dom Y k := by
      intro b hb
      obtain ⟨j,hj⟩ := len b hb
      exact hj.mono fun _ hx => (hx k).trans (hj.self_of_nhds k).symm
    refine ⟨k,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact sizeBound o hf (constantTest o (convexPiece (hp S hs))
      (sortedBranches o h hf k).1 loc ha hx (fun e => lt_irrefl k ((hk.self_of_nhds k).mp e)))
  obtain ⟨N,hN⟩ := reg
  obtain ⟨K,hK⟩ := ((finiteBadBases o h hf).image size).bddAbove
  refine ⟨max N K,fun x => ?_⟩
  by_cases e : x ∈ E
  · exact le_max_of_le_right (hK (mem_image_of_mem size e))
  have hx : x ∈ Eᶜ := e
  rw [eq] at hx
  obtain ⟨S,hs,hx⟩ := mem_sUnion.mp hx
  exact le_max_of_le_left (hN (mem_iUnion₂.mpr ⟨S,hs,mem_image_of_mem size hx⟩))

end JointFoundations.FND03
