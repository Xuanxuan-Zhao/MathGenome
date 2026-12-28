import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.StoneRecovery
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.StoneData
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CompactFIP
import Batteries.Tactic.OpenPrivate

universe w
open FirstOrder.Language
open JointFoundations.FND02 (Form L existClause univClause)
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Topology JointFoundations.FND07.Stone
namespace JointFoundations.Recovery
open private FND02.extSet FND02.memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private FND02.cut FND02.indBy from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private FND07.evalReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.SetTopology
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
variable {X T B z m j n F S R e : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))

private theorem filterFIP (H : modelsZF E) (A : clopenAlgebra E X T B z m j n)
    (p : properBoolFilter E B z X m F) : finiteIntersectionProperty E X F := by
  let _ := interpret E
  have sub : familyOn E X F := fun U h => ((A.1 U).mp (p.1.1 U h)).2.1
  refine ⟨sub,?_⟩
  rintro C hc ⟨o,ho,k,hk,f,hf,hr⟩
  -- The lower bound is quantified internally, even for nonstandard lengths.
  let P := fun i => ∃ W, E W F ∧ ∀ a, E a i → ∀ U, graphValue E f a U → incl E W U
  let q : Form (Option (Fin 2)) :=
    bex (some 0) (ball v1 (univ ((eval (some (some (some (some 1)))) v1 v0).imp
      (subset v2 v0))))
  have sem (i : M) : satisfies E q (fun t => t.elim i ![F,f]) ↔ P i := by
    simp only [satisfies,q,P,bex,ball,subset,incl,univClause,existClause,Formula.realize_inf,
      Formula.realize_imp,FND02.memReal,FND07.evalReal,Option.elim]
    rfl
  have step (i l : M) (_ : E i o) (hl : nextSet E i l) (ih : P i) : P l := by
    obtain ⟨W,hw,b⟩ := ih
    by_cases hi : E i k
    · obtain ⟨V,hv,uv⟩ := hf.1.2 i hi
      have v := hc V ((hr V).mpr ⟨i,hv⟩)
      have a := p.1.1 W hw
      have c := p.1.1 V v
      obtain ⟨D,d⟩ := BooleanProof.binary H A.2.2.1.1.1.2.2.1 ⟨W,a⟩ ⟨V,c⟩
      have w := (d D.val).mpr rfl
      have inter := (A.2.2.2.1 W V D.val a c).mp w
      refine ⟨D.val,p.1.2.2.2 W V D.val hw v w,?_⟩
      intro t ht U hu x hx
      rcases (hl t).mp ht with h | rfl
      · exact b t h U hu x ((inter x).mp hx).1
      · rw [uv U hu]
        exact ((inter x).mp hx).2
    · refine ⟨W,hw,?_⟩
      intro t ht U hu
      rcases (hl t).mp ht with h | rfl
      · exact b t h U hu
      · exact (hi ((hf.1.1 _).mpr ⟨U,hu⟩)).elim
  obtain ⟨W,hw,b⟩ := FND02.indBy H ho P q ![F,f] sem
    (fun t ht => ⟨X,p.1.2.1,fun a ha => (ht a ha).elim⟩) step k hk
  have nonvoid : ¬ voidSet E W := by
    intro h
    have eq := FND02.extSet H fun x => iff_of_false (h x) (A.2.1 x)
    exact p.2 (eq ▸ hw)
  obtain ⟨x,hx⟩ := Classical.not_forall.mp nonvoid
  have xw := Classical.byContradiction hx
  refine ⟨x,sub W hw x xw,?_⟩
  intro U hu
  obtain ⟨i,hi⟩ := (hr U).mp hu
  exact b i ((hf.1.1 i).mpr ⟨U,hi⟩) U hi x xw

private theorem continuousOfLocal (H : modelsZF E) (t : isTopology E X T)
    (r : isTopology E S R) (g : graphOn E e X)
    (maps : ∀ x y, graphValue E e x y → E y S)
    (loc : ∀ V, E V R → ∀ x y, graphValue E e x y → E y V →
      ∃ W, E W T ∧ E x W ∧ ∀ a, E a W → ∃ b, E b V ∧ graphValue E e a b) :
    isContinuous E X T S R e := by
  let _ := interpret E
  refine ⟨t,r,g,maps,?_⟩
  intro V hv
  obtain ⟨C,hc⟩ := FND02.cut H T
    (fun W => ∀ a, E a W → ∃ b, E b V ∧ graphValue E e a b)
    (k := 2) (ball v0 (bex (some (some 0)) (eval (some (some (some 1))) v1 v0)))
    ![V,e] (by
      intro W
      simp only [satisfies,ball,bex,univClause,existClause,Formula.realize_inf,
        Formula.realize_imp,FND02.memReal,FND07.evalReal,Option.elim]
      rfl)
  obtain ⟨U,hu,u⟩ := t.2.2.2.1 C fun W hw => ((hc W).mp hw).1
  refine ⟨U,hu,fun x => ?_⟩
  rw [u]
  constructor
  · rintro ⟨W,hw,hx⟩
    exact ⟨t.1 U hu x ((u x).mpr ⟨W,hw,hx⟩),((hc W).mp hw).2 x hx⟩
  · rintro ⟨_,y,hy,h⟩
    obtain ⟨W,hw,hx,b⟩ := loc V hv x y h hy
    exact ⟨W,(hc W).mpr ⟨hw,b⟩,hx⟩

private theorem uniquePoint (H : modelsZF E) (t : stoneSpace E X T)
    (A : clopenAlgebra E X T B z m j n) (ev : evaluation E X B e)
    (u : boolUltrafilter E B z X m F) : ∃! x, graphValue E e x F := by
  have closed : ∀ U, E U F → isClosed E X T U :=
    fun U hu => ((A.1 U).mp (u.1.1.1 U hu)).2
  obtain ⟨x,hx,b⟩ := (FND07.compact_iff_closed_fip E H X T t.1.1).mp t.1 F closed
    (filterFIP H A u.1)
  have fx (U : M) : E U F ↔ E U B ∧ E x U := by
    refine ⟨fun h => ⟨u.1.1.1 U h,b U h⟩,?_⟩
    rintro ⟨hu,xu⟩
    by_contra h
    obtain ⟨V,hv,_⟩ := A.2.2.1.2.1.1.2 U hu
    have v := ((FND07.ultrafilterTests E H B z X m j n A.2.2.1 F u.1).2.1.mp u
      U V hu hv).mpr h
    exact (((A.2.2.2.2.2 U V hu).mp hv x).mp (b V v)).2 xu
  refine ⟨x,(ev.2 x F).mpr ⟨hx,fx⟩,?_⟩
  intro y hy
  obtain ⟨iy,fy⟩ := (ev.2 y F).mp hy
  by_contra ne
  obtain ⟨U,hu,yu,V,_,xv,dis⟩ := t.2.1.2 y iy x hx ne
  obtain ⟨D,d,c⟩ := t.2.2
  obtain ⟨W,hw,yw,sub⟩ := d.2.2 U hu y yu
  exact dis x (sub x (b W ((fy W).mpr ⟨(A.1 W).mpr (c W hw),yw⟩))) xv

theorem _root_.JointFoundations.FND07.stoneRecovery :
    Specs.JointFoundations.FND07.stoneRecovery_type.{w} := by
  intro M _ E H X T t B z m j n A S h D R e s hatsH ran basis ev
  obtain ⟨e',ev',ultra⟩ := FND07.evaluationExists E H X T B z m j n A
  have maps (x F : M) (xf : graphValue E e x F) : E F S :=
    (s F).mpr (ultra x F ((ev'.2 x F).mpr ((ev.2 x F).mp xf)))
  have onto (F : M) (hf : E F S) : ∃! x, graphValue E e x F :=
    uniquePoint H t A ev ((s F).mp hf)
  have law (U V : M) (uv : graphValue E h U V) :
      preimage E X e V U ∧ (∀ F, E F V ↔ ∃ x, E x U ∧ graphValue E e x F) := by
    obtain ⟨hu,v⟩ := (hatsH.2 U V).mp uv
    have sub := ((A.1 U).mp hu).2.1
    have iffMem (x F : M) (xf : graphValue E e x F) : E F V ↔ E x U := by
      rw [v F,((ev.2 x F).mp xf).2 U]
      simp only [maps x F xf,hu,true_and]
    constructor
    · intro x
      constructor
      · intro hx
        obtain ⟨F,xf,_⟩ := ev.1.1.2 x (sub x hx)
        exact ⟨sub x hx,F,(iffMem x F xf).mpr hx,xf⟩
      · rintro ⟨_,F,hf,xf⟩
        exact (iffMem x F xf).mp hf
    · intro F
      constructor
      · intro hf
        obtain ⟨x,xf,_⟩ := onto F ((v F).mp hf).1
        exact ⟨x,(iffMem x F xf).mp hf,xf⟩
      · rintro ⟨x,hx,xf⟩
        exact (iffMem x F xf).mpr hx
  refine ⟨continuousOfLocal H t.1.1 basis.1 ev.1 maps ?_,?_,law⟩
  · intro V hv x F xf hf
    obtain ⟨W,hw,fw,sub⟩ := basis.2.2 V hv F hf
    obtain ⟨U,uv⟩ := (ran W).mp hw
    have pre := (law U W uv).1
    have hu := ((A.1 U).mp ((hatsH.2 U W).mp uv).1).1
    refine ⟨U,hu,(pre x).mpr ⟨((ev.2 x F).mp xf).1,F,fw,xf⟩,?_⟩
    intro a ha
    obtain ⟨_,b,hb,ab⟩ := (pre a).mp ha
    exact ⟨b,sub b hb,ab⟩
  · let q : Form (Option (Option (Fin 1))) := eval (some (some 0)) v0 v1
    have sem (F x : M) : instanceRel E q ![e] F x ↔ graphValue E e x F := by
      let _ := interpret E
      simp only [instanceRel,satisfies,q,FND07.evalReal,Option.elim]
      rfl
    obtain ⟨g,⟨gg,ge⟩,_⟩ := FND02.exactGraph E H q ![e] S (by
      intro F hf
      simp only [sem]
      exact onto F hf)
    have inv (F x : M) : graphValue E g F x ↔ graphValue E e x F := by
      rw [ge,sem]
      exact ⟨And.right,fun xf => ⟨maps x F xf,xf⟩⟩
    have back (F x : M) (fx : graphValue E g F x) : E x X :=
      ((ev.2 x F).mp ((inv F x).mp fx)).1
    refine ⟨g,continuousOfLocal H basis.1 t.1.1 gg back ?_,inv⟩
    intro U hu F x fx hx
    obtain ⟨C,c,cl⟩ := t.2.2
    obtain ⟨W,hw,xw,sub⟩ := c.2.2 U hu x hx
    obtain ⟨V,wv,_⟩ := hatsH.1.1.2 W ((A.1 W).mpr (cl W hw))
    have im := (law W V wv).2
    refine ⟨V,basis.2.1 V ((ran V).mpr ⟨W,wv⟩),
      (im F).mpr ⟨x,xw,(inv F x).mp fx⟩,?_⟩
    intro G hg
    obtain ⟨y,hy,yg⟩ := (im G).mp hg
    exact ⟨y,sub y hy,(inv G y).mpr yg⟩

end JointFoundations.Recovery
