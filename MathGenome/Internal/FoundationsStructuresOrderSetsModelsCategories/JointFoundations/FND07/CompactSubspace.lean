import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.CompactSubspace
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.SetTopology
import Batteries.Tactic.OpenPrivate

universe w
open FirstOrder FirstOrder.Language
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Topology JointFoundations.FND07.Topology.Syntax
open private extSet two unionSet power memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut indBy extendGraph realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

namespace JointFoundations.FND07.Topology
variable {M : Type w} [Nonempty M] {E : M → M → Prop} (H : modelsZF E)
include H

theorem adjoin (a x : M) : ∃ b, ∀ t, E t b ↔ E t a ∨ t = x := by
  obtain ⟨q,hq⟩ := two H x x
  obtain ⟨p,hp⟩ := two H a q
  obtain ⟨b,hb⟩ := unionSet H p
  refine ⟨b,fun t => (hb t).trans ?_⟩
  constructor
  · rintro ⟨u,hu,ht⟩
    rcases (hp u).mp hu with rfl | rfl
    · exact .inl ht
    · exact .inr (((hq t).mp ht).elim id id)
  · rintro (h|h)
    · exact ⟨a,(hp a).mpr (.inl rfl),h⟩
    · exact ⟨q,(hp q).mpr (.inr rfl),(hq t).mpr (.inl h)⟩

theorem finiteAdjoin {a x b : M} (ha : isFinite E a)
    (hb : ∀ t, E t b ↔ E t a ∨ t = x) : isFinite E b := by
  obtain ⟨o,ho,n,hn,f,hf,hr⟩ := ha
  obtain ⟨s,hs,ns⟩ := ho.1.2 n hn
  obtain ⟨g,hg,gg⟩ := extendGraph H hf ns x
  refine ⟨o,ho,s,hs,g,gg,fun t => (hb t).trans ?_⟩
  constructor
  · rintro (h|rfl)
    · obtain ⟨i,z,hz,k⟩ := (hr t).mp h
      exact ⟨i,z,(hg z).mpr (.inl hz),k⟩
    · obtain ⟨z,hz,_⟩ := pairExists E H n t
      exact ⟨n,z,(hg z).mpr (.inr hz),hz⟩
  · rintro ⟨i,z,hz,k⟩
    rcases (hg z).mp hz with h|h
    · exact .inl ((hr t).mpr ⟨i,z,h,k⟩)
    · exact .inr (((pairEquality E H i t n x z z k h).mp rfl).2)

theorem finiteVoid {z : M} (hz : voidSet E z) : isFinite E z := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨n,hn,nn⟩ := ho.1.1
  have h (i y : M) : ¬ graphValue E z i y := fun ⟨p,hp,_⟩ => hz p hp
  refine ⟨o,ho,n,hn,z,⟨⟨?_,fun i hi => (nn i hi).elim⟩,fun p hp => (hz p hp).elim⟩,?_⟩
  · exact fun i => iff_of_false (nn i) (fun ⟨y,k⟩ => h i y k)
  · exact fun y => iff_of_false (hz y) (fun ⟨i,k⟩ => h i y k)

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))

section
variable (P : M → M → M → M → Prop) (a b : M)
  (p : ∀ {α : Type}, α → α → α → α → Form α)
  (sem : ∀ {α : Type} (s : α → M) (i j x y : α),
    @Formula.Realize L M (Core.interpret E) α (p i j x y) s ↔ P (s i) (s j) (s x) (s y)
  )
include sem

private theorem relatedCut (A C : M) :
    ∃ B, ∀ U, E U B ↔ E U A ∧ ∃ V, E V C ∧ P a b U V := by
  apply cut H A _ (k := 3)
    (Core.bex (some 2) (p (some (some 0)) (some (some 1)) v1 v0)) ![a,b,C]
  intro x
  let _ := Core.interpret E
  simp only [Core.satisfies, Core.bex, existClause, Formula.realize_inf, memReal, sem, Option.elim]
  rfl

-- Hit every nonempty fiber along the enumeration, ignoring empty fibers.
private theorem finiteHits {A : M} (C : M) (hA : isFinite E A) :
    ∃ D, incl E D C ∧ isFinite E D ∧ ∀ U, E U A →
      (∃ V, E V C ∧ P a b U V) → ∃ V, E V D ∧ P a b U V := by
  obtain ⟨o,ho,n,hn,f,hf,hr⟩ := hA
  let Q := fun m => ∃ D, incl E D C ∧ isFinite E D ∧
    ∀ i, E i m → ∀ U, graphValue E f i U →
      (∃ V, E V C ∧ P a b U V) → ∃ V, E V D ∧ P a b U V
  let r : Fin 4 → Option (Option (Option (Option (Option (Fin 4))))) :=
    fun j => some (some (some (some (some j))))
  let φ : Form (Option (Fin 4)) :=
    Core.exist (Core.subset v0 (some (some 2)) ⊓ (isFiniteF v0 ⊓
      Core.ball v1 (Core.univ ((Core.eval (some (some (some (some 3)))) v1 v0).imp
        ((Core.bex (some (some (some (some 2)))) (p (r 0) (r 1) v1 v0)).imp
          (Core.bex v2 (p (r 0) (r 1) v1 v0)))))))
  have hs (m : M) : Core.satisfies E φ (fun i => i.elim m ![a,b,C,f]) ↔ Q m := by
    let _ := Core.interpret E
    simp only [Core.satisfies, φ, Core.subset, Core.bex, Core.ball, existClause, univClause,
      Formula.realize_inf, Formula.realize_imp, memReal, isFiniteSemantics, realEval, sem,
      Option.elim]
    rfl
  have all : ∀ m, E m o → Q m := by
    apply indBy H ho Q φ ![a,b,C,f] hs
    · intro z hz
      exact ⟨z,fun i h => (hz i h).elim,finiteVoid H hz,fun i h => (hz i h).elim⟩
    · rintro m s hm ns ⟨D,hD,fd,ih⟩
      by_cases h : ∃ U, graphValue E f m U ∧ ∃ V, E V C ∧ P a b U V
      · obtain ⟨U,hu,V,hv,k⟩ := h
        obtain ⟨B,hB⟩ := adjoin H D V
        refine ⟨B,?_,finiteAdjoin H fd hB,?_⟩
        · intro t ht
          rcases (hB t).mp ht with l|rfl
          · exact hD t l
          · exact hv
        · intro i hi W hw l
          rcases (ns i).mp hi with hi|rfl
          · obtain ⟨t,ht,u⟩ := ih i hi W hw l
            exact ⟨t,(hB t).mpr (.inl ht),u⟩
          · have e := (hf.1.2 i ((hf.1.1 i).mpr ⟨U,hu⟩)).unique hw hu
            exact ⟨V,(hB V).mpr (.inr rfl),e.symm ▸ k⟩
      · refine ⟨D,hD,fd,?_⟩
        intro i hi U hu l
        rcases (ns i).mp hi with hi|rfl
        · exact ih i hi U hu l
        · exact (h ⟨U,hu,l⟩).elim
  obtain ⟨D,hD,fd,k⟩ := all n hn
  refine ⟨D,hD,fd,fun U hu => ?_⟩
  obtain ⟨i,hi⟩ := (hr U).mp hu
  exact k i ((hf.1.1 i).mpr ⟨U,hi⟩) U hi
end

private theorem traces (Y C A : M) :
    ∃ B, ∀ U, E U B ↔ E U A ∧ ∃ V, E V C ∧ intersection E Y U V :=
  relatedCut H (fun a _ u v => intersection E a u v) Y Y
    (fun a _ u v => intersectionF a u v)
    (fun s i _ x y => intersectionSemantics E s i x y) A C

private theorem traceExists (Y U : M) : ∃ V, intersection E Y U V := by
  obtain ⟨V,hV⟩ := cut H Y (fun x => E x U) (k := 1) (Core.mem none (some 0))
    (fun _ => U) (fun _ => Iff.rfl)
  exact ⟨V,hV⟩

theorem subspaceTopology {X T Y R : M} (h : isSubspace E X T Y R) : isTopology E Y R := by
  obtain ⟨⟨_,⟨z,hz,h0⟩,hx,hu,hi⟩,hy,hr⟩ := h
  refine ⟨?_,⟨z,(hr z).mpr ⟨z,hz,?_⟩,h0⟩,(hr Y).mpr ⟨X,hx,?_⟩,?_,?_⟩
  · intro V hv x h
    obtain ⟨U,_,k⟩ := (hr V).mp hv
    exact ((k x).mp h).1
  · exact fun x => ⟨fun h => (h0 x h).elim,And.right⟩
  · exact fun x => ⟨fun h => ⟨h,hy x h⟩,And.left⟩
  · intro C hc
    obtain ⟨B,hb⟩ := traces H Y C T
    obtain ⟨U,hU,k⟩ := hu B (fun t h => ((hb t).mp h).1)
    obtain ⟨V,hV⟩ := traceExists H Y U
    refine ⟨V,(hr V).mpr ⟨U,hU,hV⟩,fun x => (hV x).trans ?_⟩
    constructor
    · rintro ⟨hxy,hxu⟩
      obtain ⟨W,hw,hxw⟩ := (k x).mp hxu
      obtain ⟨_,Z,hz,l⟩ := (hb W).mp hw
      exact ⟨Z,hz,(l x).mpr ⟨hxy,hxw⟩⟩
    · rintro ⟨Z,hz,hxz⟩
      obtain ⟨W,hw,l⟩ := (hr Z).mp (hc Z hz)
      obtain ⟨hxy,hxw⟩ := (l x).mp hxz
      exact ⟨hxy,(k x).mpr ⟨W,(hb W).mpr ⟨hw,Z,hz,l⟩,hxw⟩⟩
  · intro V hv W hw
    obtain ⟨A,ha,ka⟩ := (hr V).mp hv
    obtain ⟨B,hb,kb⟩ := (hr W).mp hw
    obtain ⟨U,hu,ku⟩ := hi A ha B hb
    obtain ⟨Z,hZ⟩ := traceExists H Y U
    refine ⟨Z,(hr Z).mpr ⟨U,hu,hZ⟩,fun x => ?_⟩
    rw [hZ,ku,ka,kb]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩

end JointFoundations.FND07.Topology

theorem JointFoundations.FND07.traceTopology :
    Specs.JointFoundations.FND07.traceTopology_type.{w} := by
  intro M _ E H X T Y ht hy
  refine ⟨?_,fun _ h => subspaceTopology H h⟩
  obtain ⟨A,ha⟩ := power H Y
  obtain ⟨R,hr⟩ := relatedCut H (fun a _ v u => intersection E a u v) Y Y
    (fun a _ v u => intersectionF a u v)
    (fun s i _ x y => JointFoundations.FND07.intersectionSemantics E s i y x) A T
  have k (V : M) : E V R ↔ ∃ U, E U T ∧ intersection E Y U V := by
    refine (hr V).trans ⟨And.right,fun h => ⟨(ha V).mpr ?_,h⟩⟩
    obtain ⟨U,_,l⟩ := h
    exact fun x hx => ((l x).mp hx).1
  exact ⟨R,⟨ht,hy,k⟩,fun S hs => extSet H fun t => (hs.2.2 t).trans (k t).symm⟩

open JointFoundations.FND07 (intersectionSemantics preimageSemantics)

theorem JointFoundations.FND07.compactAmbient :
    Specs.JointFoundations.FND07.compactAmbient_type.{w} := by
  intro M _ E H X T Y R h
  constructor
  · intro compact C hc cover
    obtain ⟨B,hb⟩ := relatedCut H (fun a _ v u => intersection E a u v) Y Y
      (fun a _ v u => intersectionF a u v)
      (fun s i _ x y => intersectionSemantics E s i y x) R C
    have cov : covers E Y B := by
      intro x hx
      obtain ⟨U,hu,hxu⟩ := cover x hx
      obtain ⟨V,k⟩ := traceExists H Y U
      exact ⟨V,(hb V).mpr ⟨(h.2.2 V).mpr ⟨U,hc U hu,k⟩,U,hu,k⟩,(k x).mpr ⟨hx,hxu⟩⟩
    obtain ⟨A,ha,fa,ca⟩ := compact.2 B (fun t ht => ((hb t).mp ht).1) cov
    obtain ⟨D,hd,fd,hit⟩ := finiteHits H (fun a _ v u => intersection E a u v) Y Y
      (fun a _ v u => intersectionF a u v)
      (fun s i _ x y => intersectionSemantics E s i y x) C fa
    refine ⟨D,hd,fd,?_⟩
    intro x hx
    obtain ⟨V,hv,hxv⟩ := ca x hx
    obtain ⟨U,hu,k⟩ := hit V hv ((hb V).mp (ha V hv)).2
    exact ⟨U,hu,((k x).mp hxv).2⟩
  · intro ambient
    refine ⟨subspaceTopology H h,?_⟩
    intro C hc cover
    obtain ⟨B,hb⟩ := traces H Y C T
    have cov : covers E Y B := by
      intro x hx
      obtain ⟨V,hv,hxv⟩ := cover x hx
      obtain ⟨U,hu,k⟩ := (h.2.2 V).mp (hc V hv)
      exact ⟨U,(hb U).mpr ⟨hu,V,hv,k⟩,((k x).mp hxv).2⟩
    obtain ⟨A,ha,fa,ca⟩ := ambient B (fun t ht => ((hb t).mp ht).1) cov
    obtain ⟨D,hd,fd,hit⟩ := finiteHits H (fun a _ u v => intersection E a u v) Y Y
      (fun a _ u v => intersectionF a u v)
      (fun s i _ x y => intersectionSemantics E s i x y) C fa
    refine ⟨D,hd,fd,?_⟩
    intro x hx
    obtain ⟨U,hu,hxu⟩ := ca x hx
    obtain ⟨V,hv,k⟩ := hit U hu ((hb U).mp (ha U hu)).2
    exact ⟨V,hv,(k x).mpr ⟨hx,hxu⟩⟩

theorem JointFoundations.FND07.compactClosed :
    Specs.JointFoundations.FND07.compactClosed_type.{w} := by
  intro M _ E H X T Y R compact closed sub
  apply (JointFoundations.FND07.compactAmbient E H X T Y R sub).mpr
  intro C hc cover
  obtain ⟨_,U,hu,k⟩ := closed
  obtain ⟨B,hb⟩ := adjoin H C U
  have inc : incl E B T := by
    intro V hv
    rcases (hb V).mp hv with hv|rfl
    · exact hc V hv
    · exact hu
  have cov : covers E X B := by
    intro x hx
    by_cases hy : E x Y
    · obtain ⟨V,hv,hxv⟩ := cover x hy
      exact ⟨V,(hb V).mpr (.inl hv),hxv⟩
    · exact ⟨U,(hb U).mpr (.inr rfl),(k x).mpr ⟨hx,hy⟩⟩
  obtain ⟨A,ha,fa,ca⟩ := compact.2 B inc cov
  obtain ⟨D,hd,fd,hit⟩ := finiteHits H (fun _ _ u v => u = v) Y Y
    (fun _ _ u v => Core.eq u v)
    (fun s _ _ x y => by let _ := Core.interpret E; simp only [eqReal]) C fa
  refine ⟨D,hd,fd,?_⟩
  intro x hx
  obtain ⟨V,hv,hxv⟩ := ca x (sub.2.1 x hx)
  rcases (hb V).mp (ha V hv) with hvC|rfl
  · obtain ⟨W,hw,rfl⟩ := hit V hv ⟨V,hvC,rfl⟩
    exact ⟨V,hw,hxv⟩
  · exact (((k x).mp hxv).2 hx).elim

theorem JointFoundations.FND07.compactImage :
    Specs.JointFoundations.FND07.compactImage_type.{w} := by
  intro M _ E H X T Y R f compact cont
  obtain ⟨_,_,hf,hy,pre⟩ := cont
  constructor
  · obtain ⟨A,ha,_⟩ := existsRange E H f
    refine ⟨A,ha,?_⟩
    intro y h
    obtain ⟨x,k⟩ := (ha y).mp h
    exact hy x y k
  intro A S ha sub
  apply (JointFoundations.FND07.compactAmbient E H Y R A S sub).mpr
  intro C hc cover
  obtain ⟨B,hb⟩ := relatedCut H (fun a b u v => preimage E a b v u) X f
    (fun a b u v => preimageF a b v u)
    (fun s i j x y => preimageSemantics E s i j y x) T C
  have cov : covers E X B := by
    intro x hx
    obtain ⟨y,k⟩ := (hf.1.1 x).mp hx
    obtain ⟨V,hv,hyv⟩ := cover y ((ha y).mpr ⟨x,k⟩)
    obtain ⟨U,hu,l⟩ := pre V (hc V hv)
    exact ⟨U,(hb U).mpr ⟨hu,V,hv,l⟩,(l x).mpr ⟨hx,y,hyv,k⟩⟩
  obtain ⟨F,hF,fin,cf⟩ := compact.2 B (fun t ht => ((hb t).mp ht).1) cov
  obtain ⟨D,hd,fd,hit⟩ := finiteHits H (fun a b u v => preimage E a b v u) X f
    (fun a b u v => preimageF a b v u)
    (fun s i j x y => preimageSemantics E s i j y x) C fin
  refine ⟨D,hd,fd,?_⟩
  intro y h
  obtain ⟨x,k⟩ := (ha y).mp h
  have hx := (hf.1.1 x).mpr ⟨y,k⟩
  obtain ⟨U,hu,hxu⟩ := cf x hx
  obtain ⟨V,hv,l⟩ := hit U hu ((hb U).mp (hF U hu)).2
  obtain ⟨_,z,hz,kz⟩ := (l x).mp hxu
  exact ⟨V,hv,(hf.1.2 x hx).unique kz k ▸ hz⟩
