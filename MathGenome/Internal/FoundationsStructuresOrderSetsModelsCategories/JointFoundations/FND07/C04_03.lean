import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C04_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CubeTopology
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CoverFilter
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
open JointFoundations.FND02 (L Form exactGraph pairEquality univClause existClause)
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Topology
open private memReal power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private indBy cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private evalReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.SetTopology
open private powerAlgebra properIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CoverFilter

universe w
namespace JointFoundations.FND07.Cube
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
variable {S Y X U l h : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))

private theorem decideCover (H : modelsZF E) (hu : powerUltrafilter E X U)
    {A B : M} (ha : incl E A X) (hb : incl E B X)
    (cover : ∀ t, E t X → E t A ∨ E t B) : E A U ∨ E B U := by
  obtain ⟨P,hp⟩ := power H X
  obtain ⟨z,hz,_⟩ := finiteEmpty H
  obtain ⟨m,j,n,alg,sm⟩ := powerAlgebra H hp hz
  have r := properIff H hp hz sm
  have u : boolUltrafilter E P z X m U :=
    ⟨(r U).mp hu.1,fun F hf => hu.2 F ((r F).mpr hf)⟩
  have a := (hp A).mpr ha
  obtain ⟨C,c,_⟩ := alg.2.1.1.2 A a
  obtain ⟨hc,meet,_⟩ := alg.2.2 A C a c
  by_cases k : E A U
  · exact .inl k
  have cu := ((ultrafilterCriteria E H P z X m j n alg U u.1).2.1.mp u A C a c).mpr k
  refine .inr (hu.1.1.2.2.1 C B cu hb ?_)
  intro t ht
  exact (cover t ((hp C).mp hc t ht)).resolve_left fun e =>
    hz t (((sm A C z a hc).mp meet t).mpr ⟨e,ht⟩)

private def selected (E : M → M → Prop) (U i b : M) :=
  ∃ A, E A U ∧ ∀ y, E y A → graphValue E y i b

private theorem uniqueBit (H : modelsZF E) (hu : powerUltrafilter E X U)
    (hm : isMaps E S Y X) (hy : Core.binaryCarrier E Y l h)
    (i : M) (hi : E i S) : ∃! b, E b Y ∧ selected E U i b := by
  have fiber (b : M) : ∃ A, ∀ y, E y A ↔ E y X ∧ graphValue E y i b :=
    cut H X (fun y => graphValue E y i b) (k := 2) (eval v0 (some 0) (some 1))
      ![i,b] (fun _ => evalReal E _ _ _ _)
  obtain ⟨A,ha⟩ := fiber l
  obtain ⟨B,hb⟩ := fiber h
  have cov (y : M) (e : E y X) : E y A ∨ E y B := by
    obtain ⟨g,r⟩ := (hm y).mp e
    obtain ⟨b,⟨p,hp,k⟩,_⟩ := g.1.2 i hi
    obtain ⟨j,_,d,hd,q⟩ := r p hp
    have eb : E b Y := ((pairEquality E H j d i b p p q k).mp rfl).2 ▸ hd
    rcases (hy.2 b).mp eb with rfl | rfl
    · exact .inl ((ha y).mpr ⟨e,p,hp,k⟩)
    · exact .inr ((hb y).mpr ⟨e,p,hp,k⟩)
  have ex : ∃ b, E b Y ∧ selected E U i b := by
    rcases decideCover H hu (fun y e => ((ha y).mp e).1)
      (fun y e => ((hb y).mp e).1) cov with a | b
    · exact ⟨l,(hy.2 l).mpr (.inl rfl),A,a,fun y e => ((ha y).mp e).2⟩
    · exact ⟨h,(hy.2 h).mpr (.inr rfl),B,b,fun y e => ((hb y).mp e).2⟩
  obtain ⟨b,eb,C,c,hc⟩ := ex
  refine ⟨b,⟨eb,C,c,hc⟩,?_⟩
  rintro d ⟨_,D,w,hd⟩
  obtain ⟨V,v,hv⟩ := hu.1.1.2.2.2 D C w c
  obtain ⟨y,e⟩ := hu.1.2 V v
  have gy := ((hm y).mp (hu.1.1.1 V v y e)).1
  exact (gy.1.2 i hi).unique (hd y ((hv y).mp e).1) (hc y ((hv y).mp e).2)

private theorem selectedPoint (H : modelsZF E) (hu : powerUltrafilter E X U)
    (hm : isMaps E S Y X) (hy : Core.binaryCarrier E Y l h) :
    ∃ x, E x X ∧ ∀ i b, graphValue E x i b → selected E U i b := by
  let p : Form (Option (Option (Fin 2))) :=
    mem v0 (some (some 0)) ⊓ bex (some (some 1)) (ball v0 (eval v0 v3 v2))
  have sem (i b : M) : instanceRel E p ![Y,U] i b ↔ E b Y ∧ selected E U i b := by
    let _ := interpret E
    simp only [instanceRel, satisfies, p, selected, bex, ball, existClause, univClause,
      Formula.realize_inf, Formula.realize_imp, memReal, evalReal, Option.elim]
    rfl
  obtain ⟨x,⟨gx,r⟩,_⟩ := exactGraph E H p ![Y,U] S (by
    intro i hi
    simp only [sem]
    exact uniqueBit H hu hm hy i hi)
  have vals (i b : M) (g : graphValue E x i b) :=
    (sem i b).mp (((r i b).mp g).2)
  refine ⟨x,(hm x).mpr ⟨gx,?_⟩,fun i b g => (vals i b g).2⟩
  intro z hz
  obtain ⟨i,hi,b,k⟩ := gx.2 z hz
  exact ⟨i,hi,b,(vals i b ⟨z,hz,k⟩).1,k⟩

local notation "lift6" i:max => some (some (some (some (some (some i)))))

/-- Induct on the internal length of an enumeration. Positions outside its
domain impose no condition, so the induction predicate works on all of omega. -/
private theorem finiteAgreement (H : modelsZF E) (hu : powerUltrafilter E X U)
    {x D : M} (gx : graphOn E x S)
    (sel : ∀ i b, graphValue E x i b → selected E U i b)
    (sub : incl E D S) (fin : Topology.isFinite E D) :
    ∃ A, E A U ∧ ∀ y, E y A → agrees E D x y := by
  obtain ⟨o,ho,n,hn,f,hf,hr⟩ := fin
  let P := fun m => ∃ A, E A U ∧ ∀ y, E y A → ∀ j, E j m →
    ∀ i, graphValue E f j i → ∀ b, graphValue E x i b → graphValue E y i b
  have doneN : P n := by
    apply indBy H ho P (k := 3)
      (bex (some 0) (ball v0 (ball v2 (univ
        ((eval (some (some (some (some (some 1))))) v1 v0).imp
          (univ ((eval (lift6 2) v1 v0).imp (eval v3 v1 v0))))))))
      ![U,f,x] _ _ _ n hn
    · let _ := interpret E
      intro m
      simp only [satisfies, P, bex, ball, existClause, univClause, Formula.realize_inf,
        Formula.realize_imp, memReal, evalReal, Option.elim]
      rfl
    · intro z hz
      exact ⟨X,hu.1.1.2.1,fun _ _ j hj => (hz j hj).elim⟩
    · rintro m s _ hs ⟨A,a,old⟩
      by_cases e : E m n
      · obtain ⟨i,g,uniq⟩ := hf.1.2 m e
        have hi := sub i ((hr i).mpr ⟨m,g⟩)
        obtain ⟨b,hb,ub⟩ := gx.1.2 i hi
        obtain ⟨B,w,k⟩ := sel i b hb
        obtain ⟨C,c,r⟩ := hu.1.1.2.2.2 A B a w
        refine ⟨C,c,?_⟩
        intro y hy j hj
        obtain ⟨ya,yb⟩ := (r y).mp hy
        rcases (hs j).mp hj with prev | rfl
        · exact old y ya j prev
        intro d gd t ht
        rw [uniq d gd] at ht ⊢
        rw [ub t ht]
        exact k y yb
      · refine ⟨A,a,?_⟩
        intro y hy j hj
        rcases (hs j).mp hj with prev | rfl
        · exact old y hy j prev
        · exact fun i g => (e ((hf.1.1 _).mpr ⟨i,g⟩)).elim
  obtain ⟨A,a,r⟩ := doneN
  refine ⟨A,a,?_⟩
  intro y hy i hi
  obtain ⟨j,g⟩ := (hr i).mp hi
  exact r y hy j ((hf.1.1 j).mpr ⟨i,g⟩) i g

open private compExists from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CompactFIP
open private topology from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CubeTopology

theorem compactProduct (H : modelsZF E) (bp : booleanPrimeIdealPrinciple E)
    (hy : Core.binaryCarrier E Y l h) {T : M}
    (hm : isMaps E S Y X) (ht : productOpens E S X T) : Topology.isCompact E X T := by
  have top := topology H ht
  refine ⟨top,?_⟩
  intro C sub cov
  by_contra no
  obtain ⟨D,F,U,dual,_,_,_,_,_,hu,_,du⟩ := coverFilter E H bp X T C top sub cov no
  obtain ⟨x,hx,sel⟩ := selectedPoint H hu hm hy
  obtain ⟨V,v,xv⟩ := cov x hx
  obtain ⟨vx,nb⟩ := (ht V).mp (sub V v)
  obtain ⟨I,si,fi,inside⟩ := nb x xv
  obtain ⟨A,a,r⟩ := finiteAgreement H hu ((hm x).mp hx).1 sel si fi
  have vu := hu.1.1.2.2.1 A V a vx fun y e =>
    inside y (hu.1.1.1 A a y e) (r y e)
  obtain ⟨W,w,_⟩ := compExists H X V
  have wu := du W ((dual W).mpr ⟨V,v,w⟩)
  obtain ⟨Z,z,meet⟩ := hu.1.1.2.2.2 V W vu wu
  obtain ⟨y,e⟩ := hu.1.2 Z z
  obtain ⟨yv,yw⟩ := (meet y).mp e
  exact ((w y).mp yw).2 yv

end JointFoundations.FND07.Cube

namespace JointFoundations.FND07

theorem binaryCubeCompact {M : Type w} [Nonempty M] (E : M → M → Prop)
    (H : modelsZF E) (bp : booleanPrimeIdealPrinciple E)
    (S Y low high : M) (hy : Core.binaryCarrier E Y low high) :
    ∃ X T B, Cube.cubeData E S Y X T B ∧ Topology.isCompact E X T := by
  obtain ⟨X,T,B,d⟩ := cubeTopology E H S Y low high hy
  exact ⟨X,T,B,d,Cube.compactProduct H bp hy d.1 d.2.1⟩

end JointFoundations.FND07
