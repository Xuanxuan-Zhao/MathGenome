import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.D03_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.PriestleyRecovery
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.D03_03
import Batteries.Tactic.OpenPrivate

universe w
open FirstOrder.Language
open JointFoundations.FND02 (existClause)
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Core JointFoundations.FND07.Topology.Syntax
open private extSet memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut build valSem from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.LatticePoints
open private closed from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.InternalPrime

namespace JointFoundations.FND07.Points
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
variable {X Y f x y V U : M}

private theorem pullGraph (H : modelsZF E) (X f A : M) :
    ∃ p, graphOn E p A ∧ ∀ V U, graphValue E p V U ↔ E V A ∧ Topology.preimage E X f V U := by
  apply build H A (fun V U => Topology.preimage E X f V U)
    (preimageF (some (some 0)) (some (some 1)) (some none) none) ![X,f]
  · intro V U
    let _ := interpret E
    simp only [instanceRel,satisfies,preimageSemantics,Option.elim]
    rfl
  intro V _
  obtain ⟨U,h⟩ := cut H X (fun x => ∃ y, E y V ∧ graphValue E f x y)
    (bex (some 0) (eval (some (some 1)) (some none) none)) ![V,f] (by
      intro x
      let _ := interpret E
      simp only [satisfies,bex,existClause,Formula.realize_inf,memReal,valSem,Option.elim]
      rfl)
  exact ⟨U,h,fun W k => extSet H fun x => (k x).trans (h x).symm⟩

omit [Nonempty M] in
private theorem dom (g : graphOn E f X) (e : graphValue E f x y) : E x X :=
  (g.1.1 x).mpr ⟨y,e⟩

omit [Nonempty M] in
private theorem atValue (g : graphOn E f X) (e : graphValue E f x y)
    (p : Topology.preimage E X f V U) : E x U ↔ E y V := by
  have a := dom g e
  refine ⟨fun h => ?_,fun h => (p x).mpr ⟨a,y,h,e⟩⟩
  obtain ⟨_,z,b,c⟩ := (p x).mp h
  exact (g.1.2 x a).unique c e ▸ b

private theorem laws : Specs.JointFoundations.FND07.Points.pullLaws.{w} := by
  intro M _ E H
  constructor
  · intro X A f p id sub pull V U
    rw [pull]
    apply and_congr_right
    intro v
    constructor
    · intro k
      apply extSet H
      intro x
      rw [k]
      constructor
      · rintro ⟨_,y,b,c⟩
        exact ((id x y).mp c).2 ▸ b
      · intro b
        have a := sub V v x b
        exact ⟨a,x,b,(id x x).mpr ⟨a,rfl⟩⟩
    · rintro rfl x
      constructor
      · intro b
        have a := sub U v x b
        exact ⟨a,x,b,(id x x).mpr ⟨a,rfl⟩⟩
      · rintro ⟨_,y,b,c⟩
        exact ((id x y).mp c).2 ▸ b
  · intro X Y B C f g h p q r ran comp P G R Q D V U
    have step (W) (k : Topology.preimage E Y g V W) :
        Topology.preimage E X h V U ↔ Topology.preimage E X f W U := by
      have eq (x) : (∃ z, E z V ∧ graphValue E h x z) ↔ ∃ y, E y W ∧ graphValue E f x y := by
        constructor
        · rintro ⟨z,b,c⟩
          obtain ⟨y,d,e⟩ := (comp x z).mp c
          exact ⟨y,(k y).mpr ⟨ran x y d,z,b,e⟩,d⟩
        · rintro ⟨y,b,c⟩
          obtain ⟨_,z,d,e⟩ := (k y).mp b
          exact ⟨z,d,(comp x z).mpr ⟨y,c,e⟩⟩
      simp only [Topology.preimage,eq]
    rw [D]
    constructor
    · rintro ⟨a,b⟩
      obtain ⟨W,c⟩ := (G.1.1 V).mp a
      exact ⟨W,c,(P W U).mpr ⟨R V W c,(step W ((Q V W).mp c).2).mp b⟩⟩
    · rintro ⟨W,c,d⟩
      obtain ⟨a,b⟩ := (Q V W).mp c
      exact ⟨a,(step W b).mpr ((P W U).mp d).2⟩

open private hatExists positive from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.LatticePoints
open private preimageComplement from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CompactFIP

private theorem onSpectra : Specs.JointFoundations.FND07.Points.spectrumAction.{w} := by
  intro M _ E H B b a m j C d c n k X R S T Y Q D W f L _ P Z h
  obtain ⟨p,g,v⟩ := pullGraph H B f Y
  obtain ⟨t,r,bot,top,meet,join⟩ := h
  have ran (F U) (e : graphValue E p F U) : E U X := by
    obtain ⟨aF,l⟩ := (v F U).mp e
    obtain ⟨⟨⟨_,one,up,inter⟩,zero⟩,prime⟩ := (Z.1 F).mp aF
    apply (P.1 U).mpr
    refine ⟨⟨⟨fun x h => ((l x).mp h).1,(atValue t top l).mpr one,?_,?_⟩,
      fun h => zero ((atValue t bot l).mp h)⟩,?_⟩
    · intro x y hx hy le
      obtain ⟨ax,u,hu,ex⟩ := (l x).mp hx
      obtain ⟨w,ew⟩ := (t.1.1 y).mp hy
      exact (atValue t ew l).mpr (up u w hu (r y w hy ew)
        (meet x y x u w u ax hy le ex ew ex))
    · intro x y z hx hy op
      obtain ⟨ax,u,hu,ex⟩ := (l x).mp hx
      obtain ⟨ay,w,hw,ey⟩ := (l y).mp hy
      obtain ⟨s,es⟩ := (t.1.1 z).mp (closed L.1.2.2.1 ax ay op)
      exact (atValue t es l).mpr (inter u w s hu hw (meet x y z u w s ax ay op ex ey es))
    · intro x y z ax ay op hz
      obtain ⟨_,s,hs,es⟩ := (l z).mp hz
      obtain ⟨u,ex⟩ := (t.1.1 x).mp ax
      obtain ⟨w,ey⟩ := (t.1.1 y).mp ay
      exact (prime u w s (r x u ax ex) (r y w ay ey)
        (join x y z u w s ax ay op ex ey es) hs).imp
          (atValue t ex l).mpr (atValue t ey l).mpr
  have nat (x y U V) (e : graphValue E f x y) (aU : hat E X x U) (aV : hat E Y y V) :
      Topology.preimage E Y p U V := by
    intro F
    rw [aV]
    constructor
    · rintro ⟨aF,bF⟩
      obtain ⟨G,l⟩ := (g.1.1 F).mp aF
      exact ⟨aF,G,(aU G).mpr ⟨ran F G l,(atValue t e ((v F G).mp l).2).mpr bF⟩,l⟩
    · rintro ⟨aF,G,bG,l⟩
      exact ⟨aF,(atValue t e ((v F G).mp l).2).mp ((aU G).mp bG).2⟩
  refine ⟨p,?_,v,?_,nat⟩
  · apply continuousOfSubbasis H Z.2.2.2.2.1 P.2.2.2.2 g ran
    intro U hU
    obtain ⟨x,hx,basic⟩ := (P.2.2.2.1 U).mp hU
    obtain ⟨y,e⟩ := (t.1.1 x).mp hx
    obtain ⟨V,hV,_⟩ := hatExists H Y y
    obtain ⟨o,_,N,aN,co⟩ := (positive H Z (r x y hx e) hV).1
    rcases basic with pos|neg
    · exact ⟨V,o,nat x y U V e pos hV⟩
    · obtain ⟨K,hK,_⟩ := hatExists H X x
      refine ⟨N,aN,preimageComplement g ran ?_ (nat x y K V e hK hV) co⟩
      intro F
      rw [neg,hK]
      exact and_congr_right fun aF => not_congr (and_iff_right aF).symm
  · intro F G U V e l le
    obtain ⟨aF,hU⟩ := (v F U).mp e
    obtain ⟨aG,hV⟩ := (v G V).mp l
    have inc := (Z.2.2.1 F G aF aG).mp le
    apply (P.2.2.1 U V (ran F U e) (ran G V l)).mpr
    intro x hx
    obtain ⟨aX,y,bY,dY⟩ := (hU x).mp hx
    exact (hV x).mpr ⟨aX,y,inc y bY,dY⟩

private theorem onUpsets : Specs.JointFoundations.FND07.Points.upsetAction.{w} := by
  intro M _ E H X T R Y W Q A z i u B b m j f _ _ L K cont mono
  obtain ⟨_,_,t,r,o⟩ := cont
  obtain ⟨p,g,v⟩ := pullGraph H X f B
  have ran (V U) (a : E V B) (e : graphValue E p V U) : E U A := by
    obtain ⟨⟨h,_,N,n,c⟩,up⟩ := (K.1 V).mp a
    have k := ((v V U).mp e).2
    obtain ⟨D,d,l⟩ := o V h
    have eq : D = U := extSet H fun x => (l x).trans (k x).symm
    obtain ⟨C,s,w⟩ := o N n
    apply (L.1 U).mpr
    refine ⟨⟨eq ▸ d,fun x hx => ((k x).mp hx).1,C,s,?_⟩,?_⟩
    · intro x
      by_cases hx : E x X
      · obtain ⟨y,ey⟩ := (t.1.1 x).mp hx
        rw [atValue t ey w,c,atValue t ey k,and_iff_right hx,and_iff_right (r x y ey)]
      · simp only [w x,hx,false_and]
    · intro x hx a ha le
      obtain ⟨_,y,hy,ey⟩ := (k x).mp hx
      obtain ⟨s,es⟩ := (t.1.1 a).mp ha
      exact (atValue t es k).mpr (up y hy s (r a s es) (mono x a y s ey es le))
  refine ⟨p,⟨g,ran,?_,?_,?_,?_⟩,v,?_⟩
  · exact (v b z).mpr ⟨K.2.2.1.1.1,fun x =>
      iff_of_false (L.2.1 x) fun ⟨_,y,a,_⟩ => K.2.1 y a⟩
  · refine (v Y X).mpr ⟨K.2.2.1.1.2.1,fun x => ⟨fun hx => ?_,And.left⟩⟩
    obtain ⟨y,e⟩ := (t.1.1 x).mp hx
    exact ⟨hx,y,r x y e,e⟩
  · intro V D C U N Z a h op e l s
    apply ((L.2.2.2 U N (ran V U a e) (ran D N h l)).2.1 Z).mpr
    have q := ((K.2.2.2 V D a h).2.1 C).mp op
    have k := ((v V U).mp e).2
    have w := ((v D N).mp l).2
    have d := ((v C Z).mp s).2
    intro x
    by_cases hx : E x X
    · obtain ⟨y,ey⟩ := (t.1.1 x).mp hx
      rw [atValue t ey d,atValue t ey k,atValue t ey w,q]
    · simp only [d x,k x,w x,hx,false_and]
  · intro V D C U N Z a h op e l s
    apply ((L.2.2.2 U N (ran V U a e) (ran D N h l)).2.2 Z).mpr
    have q := ((K.2.2.2 V D a h).2.2 C).mp op
    have k := ((v V U).mp e).2
    have w := ((v D N).mp l).2
    have d := ((v C Z).mp s).2
    intro x
    by_cases hx : E x X
    · obtain ⟨y,ey⟩ := (t.1.1 x).mp hx
      rw [atValue t ey d,atValue t ey k,atValue t ey w,q]
    · simp only [d x,k x,w x,hx,false_and,or_self]
  · intro x y F G e hF hG V
    rw [hG]
    constructor
    · rintro ⟨a,h⟩
      obtain ⟨U,l⟩ := (g.1.1 V).mp a
      exact ⟨a,U,(hF U).mpr ⟨ran V U a l,(atValue t e ((v V U).mp l).2).mpr h⟩,l⟩
    · rintro ⟨a,U,h,l⟩
      exact ⟨a,(atValue t e ((v V U).mp l).2).mp ((hF U).mp h).2⟩

theorem priestleyDuality : Specs.JointFoundations.FND07.Points.priestleyDuality_type.{w} :=
  ⟨formUpsets,formSpectrum,priestleyRecovery,priestleyRepresentation,onSpectra,onUpsets,laws⟩

end JointFoundations.FND07.Points
