import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CopyMissingSegment
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CopyCut
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02
namespace PC2D1.FND06.CopyMissingSegment
open Iteration FiniteClosure ExtenderTruth ChangeBase PreExtender DomainCopy CopyCut
open private powerReal powerF from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CopyCut
universe u
noncomputable section

variable {X Y Z W : Type u} {B : Base X Y} {C : Base Z W}

def Small (f : Fn (supplier B)) :=
  ∀ j : B.K, ∀ x, B.r x (value f j) → B.r x B.κ

def Detect (E : Short (supplier B)) (I : Fn (supplier B)) (x : X) :=
  ∃ (f : Fn (supplier B)) (b : B.Lg), Small f ∧
    ∀ (m : Fn (supplier B)) (a : B.Lg), Small m →
      (atom E B.r (m,a) (f,b) ↔ ∃ l : B.Lg, B.r l.val x ∧ atom E Eq (m,a) (I,l))

theorem detect_iff (H : Fragment (supplier B)) (E : Short (supplier B))
    (I : Fn (supplier B)) (hi : ∀ i, value I i = ground i)
    (power : ∃ p, ∀ t, B.r t p ↔ DomainCopy.Sub B.r t B.κ) (x : X) :
    Present E x ↔ Detect E I x := by
  let ρ : Rep (supplier B) → Ordinal.{u} := fun _ => 0
  obtain ⟨c,j,hc,hj,el,_⟩ := (laws H E ρ).embedding
  constructor
  · rintro ⟨J,y,hJ,hy⟩
    have eq (l : (supplier B).Lg) : name E ρ (J,l) = name E ρ (I,l) := by
      rw [same H,eqIff H]
      exact (bigTrue E).mono fun w _ => (hJ _).trans (hi _).symm
    have desc (z) : edge E ρ (name E ρ z) (name E ρ y) ↔
        ∃ l : B.Lg, B.r l.val x ∧ name E ρ z = name E ρ (I,l) := by
      rw [member H,hy]
      simp only [← same H E ρ,eq]
      rfl
    obtain ⟨p,hp⟩ := power
    let _ : Nonempty X := ⟨B.κ⟩
    let _ : Nonempty (Ult E ρ) := ⟨j B.κ⟩
    have sub : DomainCopy.Sub (edge E ρ) (name E ρ y) (j B.κ) := by
      rintro ⟨_,z,rfl⟩ hz
      obtain ⟨l,_,e⟩ := (desc z).mp hz
      change edge E ρ (name E ρ z) _
      rw [e,hj _ l,member H,memIff H]
      apply (bigTrue E).mono
      intro w _
      change B.r (value I (w l)) (value (c B.κ) (w l))
      rw [hi,hc]
      exact (w l).property
    have mem : edge E ρ (name E ρ y) (j p) :=
      (powerReal _ (j ∘ ![B.κ,p])).mp ((el powerF ![B.κ,p]).mp
        ((powerReal _ ![B.κ,p]).mpr fun t => (hp t).mpr)) _ sub
    rw [hj p ⟨B.κ,B.lt⟩] at mem
    obtain ⟨f,b,e,hf⟩ := boundedName H ρ c hc mem (V := p)
      (by intro i; rw [hc]; exact fun _ h => h)
    refine ⟨f,b,fun i => (hp _).mp (hf i),fun m a _ => ?_⟩
    change atom E (supplier B).s _ _ ↔ _
    rw [← member H E ρ,← e,desc]
    simp only [same H E ρ]
  · rintro ⟨f,b,hf,h⟩
    refine ⟨I,(f,b),hi,fun z => ?_⟩
    rw [← member H E ρ]
    simp only [← same H E ρ]
    have aux (m : Fn (supplier B)) (a : B.Lg) (hm : Small m) :
        edge E ρ (name E ρ (m,a)) (name E ρ (f,b)) ↔
        ∃ l : B.Lg, B.r l.val x ∧ name E ρ (m,a) = name E ρ (I,l) := by
      simp only [member H,same H]
      exact h m a hm
    constructor
    · intro hz
      obtain ⟨m,a,e,hm⟩ := boundedName H ρ c hc hz (V := B.κ) hf
      rw [e] at hz ⊢
      exact (aux m a (fun i => SeedOrdinal.transitive B.small.ord _ (hm i))).mp hz
    · rintro ⟨l,hl,e⟩
      rw [e]
      apply (aux I l ?_).mpr ⟨l,hl,rfl⟩
      intro i
      rw [hi i]
      exact SeedOrdinal.transitive B.small.ord _ i.property

variable {i : X → Z}

theorem makeInclusion (D : Diagram B.r C.r (fun x y => i x = y))
    (hk : i B.κ = C.κ) (hs : i B.support = C.support)
    (wf : WellFounded B.r) (ext : ∀ x y, (∀ z, C.r z x ↔ C.r z y) → x = y) :
    Nonempty (Inclusion B C i) := by
  have mem (x y) : B.r x y ↔ C.r (i x) (i y) := D.mem rfl rfl
  have eq (x y) : x = y ↔ i x = i y := D.eq rfl rfl
  have below (x y) (e : i x = y) : ∃ a : Below B.r x ≃ Below C.r y,
      ∀ b, i b.val = (a b).val := by
    let f : Below B.r x → Below C.r y := fun b => ⟨i b.val,(D.mem rfl e).mp b.property⟩
    have h : Function.Bijective f := by
      refine ⟨fun a b h => Subtype.ext ((eq _ _).mpr (congrArg Subtype.val h)),?_⟩
      intro b
      obtain ⟨z,hz⟩ := D.right e _ b.property
      exact ⟨⟨z,(D.mem hz e).mpr b.property⟩,Subtype.ext hz⟩
    exact ⟨Equiv.ofBijective f h,fun _ => rfl⟩
  obtain ⟨k,sk⟩ := below _ _ hk
  obtain ⟨a,sa⟩ := below _ _ hs
  refine ⟨⟨D,hk,hs,k,a,sk,sa,?_⟩⟩
  have mx (x y z) : Maximum B.r x y z ↔ Maximum C.r (i x) (i y) (i z) := by
    simp only [Maximum,← mem,← eq]
  have before (x y b c : B.Lg) : B.r (B.large.pair x y).val (B.large.pair b c).val ↔
      C.r (C.large.pair (a x) (a y)).val (C.large.pair (a b) (a c)).val := by
    rw [B.large.order,C.large.order,← sa,← sa,← sa,← sa]
    constructor
    · rintro ⟨s,t,h,g,l⟩
      refine ⟨_,_,(mx _ _ _).mp h,(mx _ _ _).mp g,?_⟩
      simpa only [← mem,← eq] using l
    · rintro ⟨s,t,h,g,l⟩
      have pre {x y z} (m : Maximum C.r (i x) (i y) z) : ∃ u, z = i u :=
        m.elim (fun e => ⟨_,e.1⟩) (fun e => ⟨_,e.1⟩)
      obtain ⟨s,rfl⟩ := pre h
      obtain ⟨t,rfl⟩ := pre g
      refine ⟨_,_,(mx _ _ _).mpr h,(mx _ _ _).mpr g,?_⟩
      simpa only [← mem,← eq] using l
  suffices ∀ z, ∀ x y, (B.large.pair x y).val = z →
      i z = (C.large.pair (a x) (a y)).val from
    fun x y => Subtype.ext ((sa _).symm.trans (this _ x y rfl))
  intro z
  induction z using wf.induction with
  | h z ih =>
    rintro b c rfl
    apply ext
    intro t
    constructor
    · intro ht
      obtain ⟨w,rfl⟩ := D.right rfl t ht
      have hw := (mem _ _).mpr ht
      obtain ⟨x,y,e⟩ := B.large.onto ⟨w,SeedOrdinal.transitive B.large.ord _
        (B.large.pair b c).property _ hw⟩
      rw [ih w hw x y (congrArg Subtype.val e)]
      exact (before _ _ _ _).mp (by rw [e]; exact hw)
    · intro ht
      obtain ⟨x,y,e⟩ := C.large.onto ⟨t,SeedOrdinal.transitive C.large.ord _
        (C.large.pair (a b) (a c)).property _ ht⟩
      obtain ⟨x,rfl⟩ := a.surjective x
      obtain ⟨y,rfl⟩ := a.surjective y
      have hw := (before x y b c).mpr (by rw [e]; exact ht)
      have h := (mem _ _).mp hw
      rw [ih _ hw x y rfl,e] at h
      exact h

variable (D : Inclusion B C i)
include D

theorem small_move (f : Fn (supplier B)) : Small f ↔ Small (D.move f) := by
  constructor
  · intro h j z hz
    obtain ⟨j,rfl⟩ := D.k.surjective j
    rw [← D.value_eq] at hz
    obtain ⟨x,rfl⟩ := D.diagram.right rfl _ hz
    exact (D.diagram.mem rfl D.critical).mp (h j _ ((D.mem _ _).mpr hz))
  · intro h j z hz
    apply (D.diagram.mem rfl D.critical).mpr
    apply h (D.k j)
    rw [← D.value_eq]
    exact (D.mem _ _).mp hz

variable (H : Fragment (supplier B)) {E : Short (supplier B)} {F : Short (supplier C)}
    {g : X} (G : Graph E g) (L : Graph F (i g))
include H G L

theorem equal_move (f m : Fn (supplier B)) (a b : B.Lg) :
    atom E Eq (f,a) (m,b) ↔ atom F Eq (D.move f,D.a a) (D.move m,D.a b) := by
  obtain ⟨T,h⟩ := mapsAll H E (Core.eq (0 : Fin 2) 1) ![f,m]
  change (supplier B).Maps E.image 2 (fun t => value f (t 0) = value m (t 1)) T at h
  refine (testValue h ![a,b]).trans ?_
  obtain ⟨R,p,q⟩ := h
  obtain ⟨x,y,hx,hy,e⟩ := G.1 R
  obtain ⟨S,u,v⟩ := graphEntry L ((D.graph _ _ _).mp e)
  have pair (j k : B.K) :
      i (B.small.pair j k).val = (C.small.pair (D.k j) (D.k k)).val := by
    have lift (t) : D.a (B.lift t) = C.lift (D.k t) :=
      Subtype.ext ((D.large _).symm.trans (D.small _))
    rw [B.restrictPair,C.restrictPair,D.large,D.pairs]
    exact congrArg Subtype.val (congrArg₂ C.large.pair (lift j) (lift k))
  have test : (supplier C).Maps F.image 2
      (fun t => value (D.move f) (t 0) = value (D.move m) (t 1))
      (fun t => C.large.pair (t 0) (t 1) ∈ F.image S) := by
    refine ⟨S,?_,fun _ => Iff.rfl⟩
    intro t
    obtain ⟨j,hj⟩ := D.k.surjective (t 0)
    obtain ⟨k,hk⟩ := D.k.surjective (t 1)
    change value (D.move f) (t 0) = value (D.move m) (t 1) ↔
      C.small.pair (t 0) (t 1) ∈ S.val
    rw [← hj,← hk,← D.value_eq,← D.value_eq,← D.diagram.eq rfl rfl]
    have e' := D.mem (B.small.pair j k).val x
    rw [pair] at e'
    exact (p ![j,k]).trans ((hx.2 _).symm.trans (e'.trans (u.2 _)))
  have e' := D.mem (B.large.pair a b).val y
  rw [D.large,D.pairs] at e'
  exact (q _).trans ((hy.2 _).symm.trans (e'.trans ((v.2 _).trans
    (testValue test ![D.a a,D.a b]).symm)))

theorem present_move (K : Fragment (supplier C))
    (p : ∃ t, ∀ x, B.r x t ↔ DomainCopy.Sub B.r x B.κ)
    (q : ∃ t, ∀ x, C.r x t ↔ DomainCopy.Sub C.r x C.κ)
    (cover : ∀ f : Fn (supplier C), Small f → ∃ y, i y = f.val)
    (x : X) : Present E x ↔ Present F (i x) := by
  obtain ⟨I,hI⟩ := SeedOrdinal.identityFn H
  have hJ : ∀ j, value (D.move I) j = ground j := by
    intro j
    obtain ⟨k,rfl⟩ := D.k.surjective j
    rw [← D.value_eq I k,hI k]
    exact D.small k
  rw [detect_iff H E I hI p,detect_iff K F _ hJ q]
  have pre (f : Fn (supplier C)) (hf : Small f) :
      ∃ m, Small m ∧ D.move m = f := by
    obtain ⟨y,e⟩ := cover f hf
    let m : Fn (supplier B) :=
      ⟨y,D.diagram.rev.graph (show i y = f.val from e) D.critical f.property⟩
    have em : D.move m = f := Subtype.ext e
    exact ⟨m,(small_move D m).mpr (em.symm ▸ hf),em⟩
  have test (m : Fn (supplier B)) (a : B.Lg) :
      (∃ l : B.Lg, B.r l.val x ∧ atom E Eq (m,a) (I,l)) ↔
      ∃ l : C.Lg, C.r l.val (i x) ∧ atom F Eq (D.move m,D.a a) (D.move I,l) := by
    constructor
    · rintro ⟨l,h,e⟩
      exact ⟨D.a l,(D.diagram.mem (D.large l) rfl).mp h,(equal_move D H G L _ _ _ _).mp e⟩
    · rintro ⟨l,h,e⟩
      obtain ⟨l,rfl⟩ := D.a.surjective l
      exact ⟨l,(D.diagram.mem (D.large l) rfl).mpr h,(equal_move D H G L _ _ _ _).mpr e⟩
  constructor
  · rintro ⟨f,b,hf,h⟩
    refine ⟨D.move f,D.a b,(small_move D f).mp hf,?_⟩
    intro m a hm
    obtain ⟨m,hsmall,rfl⟩ := pre m hm
    obtain ⟨a,rfl⟩ := D.a.surjective a
    exact (D.atom_iff H G L m f a b).symm.trans ((h m a hsmall).trans (test m a))
  · rintro ⟨f,b,hf,h⟩
    obtain ⟨f,hsmall,rfl⟩ := pre f hf
    obtain ⟨b,rfl⟩ := D.a.surjective b
    refine ⟨f,b,hsmall,fun m a hm => ?_⟩
    exact (D.atom_iff H G L m f a b).trans
      ((h _ _ ((small_move D m).mp hm)).trans (test m a).symm)

omit D H G L

variable {M Q U N P V : Stage.{u}}

theorem subset_rank {c : M.X → ZFSet.{u}} (hc : Mostowski.Images M.r c)
    {x a : M.X} (h : DomainCopy.Sub M.r x a) : (c x).rank ≤ (c a).rank := by
  apply ZFSet.rank_le_iff.mpr
  intro z hz
  obtain ⟨y,hy,rfl⟩ := (hc _ _).mp hz
  exact ZFSet.rank_lt_of_mem ((hc _ _).mpr ⟨_,h _ hy,rfl⟩)

theorem small_rank (A : Active M Q U) (nice : A.Nice) (good : Good M)
    {c : M.X → ZFSet.{u}} (hc : Mostowski.Images M.r c) (ic : Function.Injective c)
    (f : Fn (supplier A.B)) (hf : Small f) :
    (c f.val).rank < (c A.B.support).rank := by
  have lt : (c A.B.κ).rank < (c A.B.support).rank :=
    ZFSet.rank_lt_of_mem ((hc _ _).mpr ⟨_,A.supply ▸ A.B.lt,rfl⟩)
  have bd : (c f.val).rank ≤ (c A.B.κ).rank + 1 + 1 + 1 := by
    apply ZFSet.rank_le_iff.mpr
    intro z hz
    obtain ⟨p,hp,rfl⟩ := (hc _ _).mp hz
    rw [← A.supply] at hp
    obtain ⟨j,hj,y,pair⟩ := f.property.2 _ hp
    have e : value f ⟨j,hj⟩ = y :=
      (f.property.1.2 _ hj).unique (readVal f ⟨j,hj⟩) ⟨p,hp,pair⟩
    have sub : DomainCopy.Sub A.B.r y A.B.κ := e ▸ hf ⟨j,hj⟩
    have hj' : A.B.r j A.B.κ := hj
    have pair' : Core.kuratowski A.B.r j y p := pair
    rw [A.supply] at sub hj' pair'
    have l := (ZFSet.rank_lt_of_mem ((memCollapse hc ic).mpr hj')).le
    have r := subset_rank hc sub
    rw [(pairCollapse hc ic).mp pair']
    simp only [ZFSet.pair,ZFSet.rank_pair,ZFSet.rank_singleton,max_lt_iff]
    exact ⟨(Order.succ_le_succ (Order.succ_le_succ l)).trans_lt (Order.lt_succ _),
      (Order.succ_le_succ (max_le (Order.succ_le_succ l) (Order.succ_le_succ r))).trans_lt (Order.lt_succ _)⟩
  apply bd.trans_lt
  apply lt_of_lt_of_le _ (room nice.1 good.2.2 hc lt)
  rw [add_assoc,add_assoc]
  exact add_lt_add_right (by simpa only [Nat.cast_add,Nat.cast_one] using Ordinal.natCast_lt_omega0.{u} (1 + (1 + 1))) _

theorem powers (A : Active M Q U) (h : LocalTheory M A.B.support) :
    ∃ p, ∀ x, A.B.r x p ↔ DomainCopy.Sub A.B.r x A.B.κ := by
  rw [A.supply]
  exact Local.power h _

theorem restrict : restrictExpected.{u} := by
  intro M Q U N P V A B nice zfc gm gn loc H c d hc hd ic idd β _ s hs sb cut ek es eg
  have total (x : N.X) : ∃ y, c y = d x := by
    obtain ⟨y,h,_⟩ := (cut (d x)).mp ⟨x,rfl⟩
    exact ⟨y,h⟩
  choose i hi using total
  have matchEq {x y} (h : d x = c y) : i x = y := ic ((hi x).trans h)
  have range (y) (h : (c y).rank < (c β).rank) : ∃ x, i x = y := by
    obtain ⟨x,hx⟩ := (cut (c y)).mpr ⟨y,rfl,h⟩
    exact ⟨x,matchEq hx⟩
  have diagram : Diagram B.B.r A.B.r (fun x y => i x = y) := by
    rw [B.supply,A.supply]
    constructor
    · rintro x _ y _ rfl rfl
      exact ⟨congrArg i,fun h => idd (by rw [← hi,← hi,h])⟩
    · rintro x _ y _ rfl rfl
      rw [← memCollapse hc ic,← memCollapse hd idd,hi,hi]
    · exact fun _ a _ => ⟨i a,rfl⟩
    · rintro x _ rfl y hy
      have h := (memCollapse hc ic).mpr hy
      rw [hi] at h
      obtain ⟨a,_,e⟩ := (hd _ _).mp h
      exact ⟨a,matchEq e⟩
  obtain ⟨D⟩ := makeInclusion diagram (matchEq ek) (matchEq es)
    (by rw [B.supply]; exact gn.1) (by rw [A.supply]; exact gm.2.1)
  have K : Fragment (supplier A.B) := supplyingFragment (B := A.B)
    (by rw [A.supply]; exact zfc)
  have lt : (c A.B.support).rank < (c β).rank :=
    (ZFSet.rank_lt_of_mem ((hc _ _).mpr ⟨_,hs.2.2.1,rfl⟩)).trans
      (ZFSet.rank_lt_of_mem ((hc _ _).mpr ⟨_,sb,rfl⟩))
  have graph : Graph A.E.toShort (i B.E.graph) := by
    rw [matchEq eg]
    exact A.E.codes
  have pr := present_move D H B.E.codes graph K (powers B loc)
    (powers A (localOfZFC zfc _)) (fun f hf =>
      range f.val ((small_rank A nice gm hc ic f hf).trans lt))
  constructor
  · obtain ⟨y,sub,absent⟩ := nice.2.1
    have sub' : DomainCopy.Sub A.B.r y A.B.support := sub
    rw [A.supply] at sub'
    obtain ⟨x,rfl⟩ := range y ((subset_rank hc sub').trans_lt lt)
    refine ⟨x,fun z hz => ?_,fun h => absent ((pr x).mp h)⟩
    exact (D.diagram.mem rfl D.support).mpr (sub _ ((D.mem z x).mp hz))
  · rintro b hb ⟨x,sub,absent⟩
    rw [← B.supply] at hb
    have h := (D.diagram.mem rfl D.support).mp hb
    rw [A.supply] at h
    apply nice.2.2 _ h
    refine ⟨i x,?_,fun e => absent ((pr x).mpr e)⟩
    intro z hz
    obtain ⟨w,rfl⟩ := D.diagram.right rfl z hz
    exact (D.mem w b).mp (sub _ ((D.mem w x).mpr hz))

end
end PC2D1.FND06.CopyMissingSegment
