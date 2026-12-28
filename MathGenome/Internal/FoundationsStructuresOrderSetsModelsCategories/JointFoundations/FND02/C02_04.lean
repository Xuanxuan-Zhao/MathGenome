import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C02_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C02_02
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.ClassRec Core.Recursion Core.OrdinalRec
open private two unionSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private closeNext indBy from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
namespace NormalPoints
variable {M : Type w} [Nonempty M] {E F : M → M → Prop} {k : ℕ}
  {p : Rel k} {v : Fin k → M}

private theorem inflation (H : modelsZF E) (h : NormalOrdinalClass E (instanceRel E p v)) :
    ∀ x, isOrdSet E x → ∀ y, instanceRel E p v x y → E x y ∨ x = y := by
  let _ := interpret E
  let c : ClassCode M := ⟨k,exist (p ⊓ (Core.mem (some none) none ⊔ Core.eq (some none) none)),v⟩
  have real (x : M) : x ∈ classSet E c ↔ ∃ y, instanceRel E p v x y ∧ (E x y ∨ x = y) := by
    change satisfies E c.predicate (fun i => i.elim x v) ↔ _
    simp only [c, instanceRel, Core.satisfies, existClause, Formula.realize_inf, Formula.realize_sup,
      memReal, eqReal, Option.elim]
  have step (x : M) (hx : isOrdSet E x) (ih : ∀ t, E t x → t ∈ classSet E c) :
      x ∈ classSet E c := by
    obtain ⟨y,hy,_⟩ := h.total x hx
    have oy := h.ord x hx y hy
    refine (real x).mpr ⟨y,hy,(ordinalComparison E H x y hx oy).2.2.2.1.mp ?_⟩
    intro t ht
    obtain ⟨z,hz,le⟩ := (real t).mp (ih t ht)
    have lt := h.strict t x hx ht z y hz hy
    exact le.elim (oy.1 z lt t) (fun e => e.symm ▸ lt)
  intro x hx y hy
  obtain ⟨z,hz,le⟩ := (real x).mp (transfiniteInduction E H c step x hx)
  rwa [(h.total x hx).unique hy hz]

-- This covers both the range of an orbit and a family of fixed points.
private theorem invariantSup (H : modelsZF E) (h : NormalOrdinalClass E F)
    (inc : ∀ x, isOrdSet E x → ∀ y, F x y → E x y ∨ x = y)
    {A u : M} (ne : ∃ x, E x A) (ords : ∀ x, E x A → isOrdSet E x)
    (closed : ∀ x, E x A → ∃ y, F x y ∧ E y A)
    (ou : isOrdSet E u) (un : ∀ t, E t u ↔ ∃ x, E x A ∧ E t x)
    (ub : ∀ x, E x A → E x u ∨ x = u) : F u u := by
  obtain ⟨y,hy,_⟩ := h.total u ou
  have oy := h.ord u ou y hy
  suffices le : E y u ∨ y = u by
    rcases le with lt | rfl
    · rcases inc u ou y hy with gt | e
      · exact ((ordinalComparison E H u y ou oy).2.1 gt).2 lt |>.elim
      · exact (noSelf H y (show E y y by rwa [e] at lt)).elim
    · exact hy
  by_cases hu : E u A
  · obtain ⟨z,hz,hza⟩ := closed u hu
    rw [(h.total u ou).unique hy hz]
    exact ub z hza
  have below (x : M) (hx : E x A) : E x u :=
    (ub x hx).resolve_right fun e => hu (e ▸ hx)
  have lim : limitAt E u := by
    constructor
    · obtain ⟨x,hx⟩ := ne
      exact fun he => he x (below x hx)
    · rintro ⟨t,ht⟩
      obtain ⟨x,hx,tx⟩ := (un t).mp ((ht t).mpr (.inr rfl))
      rcases (ht x).mp (below x hx) with xt | rfl
      · exact noSelf H x ((ords x hx).1 t tx x xt)
      · exact noSelf H _ tx
  apply (h.continuous u ou lim y hy).2 u ou
  intro t ht z hz
  obtain ⟨x,hx,tx⟩ := (un t).mp ht
  obtain ⟨b,hb,ba⟩ := closed x hx
  exact .inl (ou.1 b (below b ba) z (h.strict t x (ords x hx) tx z b hz hb))

private theorem start (H : modelsZF E) {a : M} (ha : isOrdSet E a) :
    ∃ b, isOrdSet E b ∧ E a b := by
  obtain ⟨s,hs⟩ := two H a a
  obtain ⟨p,hp⟩ := two H a s
  obtain ⟨b,hb⟩ := unionSet H p
  have next (t : M) : E t b ↔ E t a ∨ t = a := by
    rw [hb]
    constructor
    · rintro ⟨x,hx,ht⟩
      rcases (hp x).mp hx with rfl | rfl
      · exact .inl ht
      · exact .inr (or_self_iff.mp ((hs t).mp ht))
    · rintro (h | rfl)
      · exact ⟨a,(hp _).mpr (.inl rfl),h⟩
      · exact ⟨s,(hp _).mpr (.inr rfl),(hs _).mpr (.inl rfl)⟩
  have ords (t : M) (ht : E t b) : isOrdSet E t :=
    ((next t).mp ht).elim (ordMember ha) (fun e => e.symm ▸ ha)
  refine ⟨b,⟨?_,ordinalsWellOrdered H ords⟩,(next a).mpr (.inr rfl)⟩
  intro t ht x hx
  apply (next x).mpr
  left
  rcases (next t).mp ht with h | rfl
  · exact ha.1 t h x hx
  · exact hx

private def iterStep (p : Rel k) : Rule k :=
  (Core.ordinal (some none) ⊓ Formula.relabel (Option.map (Option.map some)) p) ⊔
  ((Core.ordinal (some none)).not ⊓ Core.eq none (some none))

private theorem iterReal (p : Rel k) (v : Fin k → M) (t z y : M) :
    ruleValue E (iterStep p) v t z y ↔
    (isOrdSet E z ∧ instanceRel E p v z y) ∨ (¬ isOrdSet E z ∧ y = z) := by
  let _ := interpret E
  let s : Option (Option (Option (Fin k))) → M :=
    fun i => i.elim y (fun j => j.elim z (fun l => l.elim t v))
  have ho := (ordinalRealize E s (some none)).2.1
  change Formula.Realize (Core.ordinal (some none)) s ↔ isOrdSet E z at ho
  change Formula.Realize (iterStep p) s ↔ _
  rw [iterStep, Formula.realize_sup, Formula.realize_inf, Formula.realize_inf,
    Formula.realize_not, ho, Formula.realize_relabel, eqReal]
  have e : s ∘ Option.map (Option.map some) =
      fun i : Option (Option (Fin k)) => i.elim y (fun j => j.elim z v) := by
    funext i
    rcases i with _ | (_ | j) <;> rfl
  rw [e]
  rfl

private theorem orbit (H : modelsZF E) (h : NormalOrdinalClass E (instanceRel E p v))
    {a : M} (ha : isOrdSet E a) :
    ∃ A, E a A ∧ (∀ x, E x A → isOrdSet E x) ∧
      ∀ x, E x A → ∃ y, instanceRel E p v x y ∧ E y A := by
  let l : Rule k := Core.eq none (some none)
  obtain ⟨r,hr⟩ := ordinalCaseRule.{w} (iterStep p) l
  obtain ⟨casesR,totalR⟩ := hr E H v a
  have tot : total E r (Fin.cons a v) := by
    apply totalR
    · intro t _ z
      simp only [iterReal]
      by_cases oz : isOrdSet E z
      · simpa only [oz,true_and,not_true,false_and,or_false] using
          (show ∃! y, instanceRel E p v z y from h.total z oz)
      · simp [oz]
    · intro x _ _ g _
      exact ⟨g,rfl,fun _ hy => hy⟩
  obtain ⟨q,hq⟩ := transfiniteRecursion.{w} r
  obtain ⟨sol,_⟩ := hq E H (Fin.cons a v) tot
  let u : Fin (k+1) → M := Fin.cons a v
  let Q := instanceRel E q u
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨tr,nat⟩ := omegaOrder E H o ho
  have oo : isOrdSet E o := ordOfTransitiveMembers H tr (fun n hn => (nat n hn).1)
  have base (z : M) (hz : Omega.voidSet E z) : Q z a := by
    have oz : isOrdSet E z := ordOfTransitiveMembers H
      (fun x hx => (hz x hx).elim) (fun x hx => (hz x hx).elim)
    obtain ⟨_,g,_,_,y,hy,rule⟩ := sol.2 z oz
    have e := ((casesR z g y).mp rule).1 hz
    exact e ▸ hy
  have step (n s : M) (hn : E n o) (hs : Omega.nextSet E n s)
      (x : M) (hx : Q n x) (ox : isOrdSet E x) :
      ∃ y, Q s y ∧ instanceRel E p v x y := by
    have os := ordMember oo (closeNext H ho.1 hn hs)
    obtain ⟨_,g,_,agree,y,hy,rule⟩ := sol.2 s os
    have val := (agree n ((hs n).mpr (.inr rfl)) x).mpr hx
    have res := ((casesR s g y).mp rule).2.1 n hs x val
    exact ⟨y,hy,((iterReal p v n x y).mp res).elim And.right (fun b => (b.1 ox).elim)⟩
  have allOrd : ∀ n, E n o → ∃ x, Q n x ∧ isOrdSet E x := by
    refine indBy H ho (fun n => ∃ x, Q n x ∧ isOrdSet E x) (exist (q ⊓ Core.ordinal none)) u ?_ ?_ ?_
    · intro n
      let _ := interpret E
      change Formula.Realize (exist (q ⊓ Core.ordinal none)) (fun i => i.elim n u) ↔ _
      rw [existClause]
      apply exists_congr
      intro x
      rw [Formula.realize_inf]
      exact and_congr_right' (ordinalRealize E
        (fun i : Option (Option (Fin (k+1))) => i.elim x (fun j => j.elim n u)) none).2.1
    · exact fun z hz => ⟨a,base z hz,ha⟩
    · rintro n s hn hs ⟨x,hx,ox⟩
      obtain ⟨y,hy,fxy⟩ := step n s hn hs x hx ox
      exact ⟨y,hy,h.ord x ox y fxy⟩
  have uniq (n : M) (hn : E n o) : ∃! x, Q n x := (sol.2 n (ordMember oo hn)).1
  obtain ⟨A,hA,_⟩ := exactImage E H q u o uniq
  obtain ⟨z,hz,zero⟩ := ho.1.1
  have ords (x : M) (hx : E x A) : isOrdSet E x := by
    obtain ⟨n,hn,hx'⟩ := (hA x).mp hx
    obtain ⟨y,hy,oy⟩ := allOrd n hn
    rwa [(uniq n hn).unique hx' hy]
  refine ⟨A,(hA a).mpr ⟨z,hz,base z zero⟩,ords,?_⟩
  intro x hx
  obtain ⟨n,hn,hx'⟩ := (hA x).mp hx
  obtain ⟨s,hs,next⟩ := ho.1.2 n hn
  obtain ⟨y,hy,fxy⟩ := step n s hn next x hx' (ords x hx)
  exact ⟨y,fxy,(hA y).mpr ⟨s,hs,hy⟩⟩

end NormalPoints
open NormalPoints

theorem normalFixedPoints : Specs.JointFoundations.FND02.normalFixedPoints_type.{w} := by
  intro M _ E H k p v F h
  have inc := inflation H h
  refine ⟨inc,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,ab⟩ := start H ha
    obtain ⟨A,ba,ords,closed⟩ := orbit H h hb
    obtain ⟨_,u,un,ou,ub,_⟩ := ordinalFamily E H A ords
    exact ⟨u,ou,(un a).mpr ⟨b,ba,ab⟩,invariantSup H h inc ⟨b,ba⟩ ords closed ou un ub⟩
  · intro A ne fixed
    have ords := fun x hx => (fixed x hx).1
    obtain ⟨_,u,un,ou,ub,least,_⟩ := ordinalFamily E H A ords
    exact ⟨u,ou,un,ub,least,invariantSup H h inc ne ords
      (fun x hx => ⟨x,(fixed x hx).2,hx⟩) ou un ub⟩

end JointFoundations.FND02
