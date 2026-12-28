import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.D03_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.FiniteConstraints
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C04_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CompactFIP
import Batteries.Tactic.OpenPrivate

open FirstOrder.Language
universe w
namespace JointFoundations.FND07
open Core Topology Topology.Syntax JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open private closed total from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.InternalPrime
open private cut indBy realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal power two extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private binF realBin uniqueOp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.FiniteConstraints
open private compExists from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CompactFIP
open private powerAlgebra from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CoverFilter

variable {M : Type w} [Nonempty M] {E : M → M → Prop}
  {B b a m j I F T l h r s X W x y A f : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "L2" x:max => some (some x)
local notation "L3" x:max => some (some (some x))
local notation "L4" x:max => some (some (some (some x)))

private def equation (E : M → M → Prop) (m r x y f : M) :=
  ∀ z u v t, boolBinaryValue E m x y z → graphValue E f x u →
    graphValue E f y v → graphValue E f z t → boolBinaryValue E r u v t

private def eqF {α : Type} (m r x y f : α) : FND02.Form α :=
  univ (univ (univ (univ ((binF (L4 m) (L4 x) (L4 y) v3).imp
    ((eval (L4 f) (L4 x) v2).imp ((eval (L4 f) (L4 y) v1).imp
      ((eval (L4 f) v3 v0).imp (binF (L4 r) v2 v1 v0))))))))

private theorem eqReal {α : Type} (m r x y f : α) (v : α → M) :
    @Formula.Realize FND02.L M (interpret E) α (eqF m r x y f) v ↔
      equation E (v m) (v r) (v x) (v y) (v f) := by
  let _ := interpret E
  simp only [eqF, equation, FND02.univClause, Formula.realize_imp, realBin, realEval, Option.elim]

-- Parameters in order: bounds, operations, ideal and filter, target bounds and operations, cube.
private def row (E : M → M → Prop) (p : Fin 11 → M) (x y f : M) :=
  graphValue E f (p 0) (p 6) ∧ graphValue E f (p 1) (p 7) ∧
  (E x (p 4) → graphValue E f x (p 6)) ∧ (E x (p 5) → graphValue E f x (p 7)) ∧
  equation E (p 2) (p 8) x y f ∧ equation E (p 3) (p 9) x y f

private def rowF {α : Type} (p : Fin 11 → α) (x y f : α) : FND02.Form α :=
  eval f (p 0) (p 6) ⊓ (eval f (p 1) (p 7) ⊓
  ((mem x (p 4)).imp (eval f x (p 6)) ⊓ ((mem x (p 5)).imp (eval f x (p 7)) ⊓
  (eqF (p 2) (p 8) x y f ⊓ eqF (p 3) (p 9) x y f))))

private theorem rowReal {α : Type} (p : Fin 11 → α) (x y f : α) (v : α → M) :
    @Formula.Realize FND02.L M (interpret E) α (rowF p x y f) v ↔
      row E (fun i => v (p i)) (v x) (v y) (v f) := by
  let _ := interpret E
  simp only [rowF, row, Formula.realize_inf, Formula.realize_imp, eqReal, realEval, memReal]

private def fiber (E : M → M → Prop) (p : Fin 11 → M) (x y A : M) :=
  ∀ f, E f A ↔ E f (p 10) ∧ row E p x y f

private def fiberF {α : Type} (p : Fin 11 → α) (x y A : α) : FND02.Form α :=
  exactSet (mem v0 (some (p 10)) ⊓ rowF (fun i => some (p i)) (some x) (some y) v0) A

private theorem fiberReal {α : Type} (p : Fin 11 → α) (x y A : α) (v : α → M) :
    @Formula.Realize FND02.L M (interpret E) α (fiberF p x y A) v ↔
      fiber E (fun i => v (p i)) (v x) (v y) (v A) := by
  let _ := interpret E
  simp only [fiberF, fiber, exactSet, FND02.univClause, Formula.realize_iff,
    Formula.realize_inf, rowReal, memReal, Option.elim]

private theorem makeFiber (H : modelsZF E) (p : Fin 11 → M) (x y : M) :
    ∃ A, fiber E p x y A := by
  apply cut H (p 10) (row E p x y) (k := 13)
    (rowF (fun i => some i.castSucc.castSucc) (some 11) (some 12) v0)
    (Fin.snoc (Fin.snoc p x) y)
  intro f
  let _ := interpret E
  simp only [satisfies, rowReal, Option.elim, Fin.snoc_castSucc]
  rfl

private def indexed (E : M → M → Prop) (p : Fin 11 → M) (B A : M) :=
  ∃ x, E x B ∧ ∃ y, E y B ∧ fiber E p x y A

private def indexedF {α : Type} (p : Fin 11 → α) (B A : α) : FND02.Form α :=
  bex B (bex (some B) (fiberF (fun i => L2 (p i)) v1 v0 (L2 A)))

private theorem indexedReal {α : Type} (p : Fin 11 → α) (B A : α) (v : α → M) :
    @Formula.Realize FND02.L M (interpret E) α (indexedF p B A) v ↔
      indexed E (fun i => v (p i)) (v B) (v A) := by
  let _ := interpret E
  simp only [indexedF, indexed, bex, FND02.existClause, Formula.realize_inf,
    fiberReal, memReal, Option.elim]

private theorem family (H : modelsZF E) (p : Fin 11 → M) (B : M) :
    ∃ C, ∀ A, E A C ↔ indexed E p B A := by
  obtain ⟨P,hP⟩ := power H (p 10)
  obtain ⟨C,hC⟩ := cut H P (indexed E p B) (k := 12)
    (indexedF (fun i => some i.castSucc) (some 11) v0) (Fin.snoc p B)
    (by
      let _ := interpret E
      intro A
      simp only [satisfies, indexedReal, Option.elim, Fin.snoc_castSucc]
      rfl)
  refine ⟨C,fun A => (hC A).trans ⟨And.right,fun h => ⟨(hP A).mpr ?_,h⟩⟩⟩
  obtain ⟨x,_,y,_,ha⟩ := h
  exact fun f hf => ((ha f).mp hf).1

-- Finite choice of row indices inside the model, collecting both inputs in S.
private theorem collect (H : modelsZF E) (p : Fin 11 → M) {D : M}
    (hd : isFinite E D) (sub : ∀ A, E A D → indexed E p B A) :
    ∃ S, incl E S B ∧ isFinite E S ∧ ∀ A, E A D → indexed E p S A := by
  obtain ⟨o,ho,n,hn,e,g,hr⟩ := hd
  let P := fun k => ∃ S, incl E S B ∧ isFinite E S ∧
    ∀ i, E i k → ∀ A, graphValue E e i A → indexed E p S A
  have allP : ∀ k, E k o → P k := by
    apply indBy H ho P (k := 13)
      (exist (subset v0 (L2 11) ⊓ (isFiniteF v0 ⊓ ball v1
        (univ ((eval (L4 12) v1 v0).imp
          (indexedF (fun i => L4 i.castSucc.castSucc) v2 v0))))))
      (Fin.snoc (Fin.snoc p B) e)
    · let _ := interpret E
      intro k
      simp only [satisfies, P, subset, incl, ball, FND02.existClause, FND02.univClause,
        Formula.realize_inf, Formula.realize_imp, memReal, isFiniteSemantics,
        realEval, indexedReal, Option.elim, Fin.snoc_castSucc]
      rfl
    · intro z hz
      obtain ⟨d,hd,fd⟩ := finiteEmpty H
      exact ⟨d,fun x hx => (hd x hx).elim,fd,fun i hi => (hz i hi).elim⟩
    · rintro k u _ step ⟨S,hs,fs,old⟩
      by_cases kn : E k n
      · obtain ⟨A,ha,uniq⟩ := g.1.2 k kn
        obtain ⟨x,hx,y,hy,eq⟩ := sub A ((hr A).mpr ⟨k,ha⟩)
        obtain ⟨R,fr,rr⟩ := finiteInsert H fs x
        obtain ⟨U,fu,uu⟩ := finiteInsert H fr y
        have keep : incl E S U := fun t ht => (uu t).mpr (.inl ((rr t).mpr (.inl ht)))
        refine ⟨U,?_,fu,?_⟩
        · intro t ht
          rcases (uu t).mp ht with h|rfl
          · rcases (rr t).mp h with h|rfl
            · exact hs t h
            · exact hx
          · exact hy
        · intro i hi V hv
          rcases (step i).mp hi with h|rfl
          · obtain ⟨z,hz,w,hw,q⟩ := old i h V hv
            exact ⟨z,keep z hz,w,keep w hw,q⟩
          · rw [uniq V hv]
            exact ⟨x,(uu x).mpr (.inl ((rr x).mpr (.inr rfl))),y,(uu y).mpr (.inr rfl),eq⟩
      · refine ⟨S,hs,fs,?_⟩
        intro i hi A ha
        rcases (step i).mp hi with h|rfl
        · exact old i h A ha
        · exact (kn ((g.1.1 i).mpr ⟨A,ha⟩)).elim
  obtain ⟨S,hs,fs,hits⟩ := allP n hn
  refine ⟨S,hs,fs,?_⟩
  intro A ha
  obtain ⟨i,hi⟩ := (hr A).mp ha
  exact hits i ((g.1.1 i).mpr ⟨A,hi⟩) A hi

private theorem enlarge (H : modelsZF E) {D : M} (hd : incl E D B) (fd : isFinite E D)
    (hx : E x B) : ∃ U, incl E U B ∧ isFinite E U ∧ incl E D U ∧ E x U := by
  obtain ⟨U,fu,hu⟩ := finiteInsert H fd x
  refine ⟨U,?_,fu,fun t ht => (hu t).mpr (.inl ht),(hu x).mpr (.inr rfl)⟩
  intro t ht
  rcases (hu t).mp ht with h|rfl
  · exact hd t h
  · exact hx

private theorem closedRow (H : modelsZF E) (L : boolBoundedLattice E B b a m j)
    (maps : isMaps E B T X) (opens : Cube.productOpens E B X W)
    (hx : E x B) (hy : E y B)
    (ha : fiber E ![b,a,m,j,I,F,l,h,r,s,X] x y A) : isClosed E X W A := by
  obtain ⟨c,hc,mc⟩ := total H L.2.2.1 hx hy
  obtain ⟨d,hd,jd⟩ := total H L.2.2.2.1 hx hy
  obtain ⟨Z,hz,fz⟩ := finiteEmpty H
  obtain ⟨D₁,s₁,f₁,_,e₁⟩ := enlarge H (show incl E Z B from fun t ht => (hz t ht).elim) fz L.1
  obtain ⟨D₂,s₂,f₂,i₂,e₂⟩ := enlarge H s₁ f₁ L.2.1
  obtain ⟨D₃,s₃,f₃,i₃,e₃⟩ := enlarge H s₂ f₂ hx
  obtain ⟨D₄,s₄,f₄,i₄,e₄⟩ := enlarge H s₃ f₃ hy
  obtain ⟨D₅,s₅,f₅,i₅,e₅⟩ := enlarge H s₄ f₄ hc
  obtain ⟨D,sub,fd,i₆,ed⟩ := enlarge H s₅ f₅ hd
  have xb := i₆ x (i₅ x (i₄ x e₃))
  have yb := i₆ y (i₅ y e₄)
  obtain ⟨U,hu,_⟩ := compExists H X A
  refine ⟨fun t ht => ((ha t).mp ht).1,U,(opens U).mpr ⟨fun t ht => ((hu t).mp ht).1,?_⟩,hu⟩
  intro f hf
  obtain ⟨fx,fa⟩ := (hu f).mp hf
  refine ⟨D,sub,fd,?_⟩
  intro g gx ag
  have back : Cube.agrees E D g f := by
    intro i hi u gu
    obtain ⟨t,ft,_⟩ := ((maps f).mp fx).1.1.2 i (sub i hi)
    have eq := (((maps g).mp gx).1.1.2 i (sub i hi)).unique (ag i hi t ft) gu
    exact eq ▸ ft
  refine (hu g).mpr ⟨gx,fun ga => fa ((ha f).mpr ⟨fx,?_⟩)⟩
  obtain ⟨gb,gt,gi,gf,gm,gj⟩ := ((ha g).mp ga).2
  refine ⟨back b (i₆ _ (i₅ _ (i₄ _ (i₃ _ (i₂ _ e₁))))) l gb,
    back a (i₆ _ (i₅ _ (i₄ _ (i₃ _ e₂)))) h gt,
    fun u => back x xb l (gi u),fun u => back x xb h (gf u),?_,?_⟩
  · intro z u v t val fu fv ft
    have ez : z = c := uniqueOp H L.2.2.1 val mc
    exact gm z u v t val (ag x xb u fu) (ag y yb v fv) (ag z (ez.symm ▸ i₆ c e₅) t ft)
  · intro z u v t val fu fv ft
    have ez : z = d := uniqueOp H L.2.2.2.1 val jd
    exact gj z u v t val (ag x xb u fu) (ag y yb v fv) (ag z (ez.symm ▸ ed) t ft)

theorem primeSeparation : Specs.JointFoundations.FND07.primeSeparation_type.{w} := by
  intro M _ E H bp B b a m j L I F ideal filter dis T l h r s chain
  obtain ⟨X,W,_,cube,compact⟩ := binaryCubeCompact E H bp B T l h chain.1
  let p : Fin 11 → M := ![b,a,m,j,I,F,l,h,r,s,X]
  obtain ⟨C,hC⟩ := family H p B
  have cl (A) (ha : E A C) : isClosed E X W A := by
    obtain ⟨x,hx,y,hy,q⟩ := (hC A).mp ha
    exact closedRow H L.1 cube.1 cube.2.1 hx hy (I := I) (F := F)
      (l := l) (h := h) (r := r) (s := s) q
  have fip : finiteIntersectionProperty E X C := by
    refine ⟨fun A ha => (cl A ha).1,?_⟩
    intro D sub fd
    obtain ⟨S,hs,⟨o,ho,n,hn,e,g,hr⟩,cover⟩ :=
      collect H p (B := B) fd (fun A ha => (hC A).mp (sub A ha))
    have seq : finiteSeq E B n e := ⟨g,fun i y v => hs y ((hr y).mpr ⟨i,v⟩)⟩
    obtain ⟨U,span,_,_,f,gf,ran,bot,top,meet,join,low,high,_⟩ :=
      finiteConstraints E H B b a m j L I F ideal filter dis T l h r s chain o n e e ho hn seq seq
    have su : incl E S U := by
      intro x hx
      obtain ⟨i,v⟩ := (hr x).mp hx
      exact span.2.2.2.2.2 i ((g.1.1 i).mpr ⟨x,v⟩) x (.inl v)
    have fx : E f X := by
      refine (cube.1 f).mpr ⟨gf,?_⟩
      intro z hz
      obtain ⟨x,hx,y,q⟩ := gf.2 z hz
      exact ⟨x,hx,y,ran x y hx ⟨z,hz,q⟩,q⟩
    refine ⟨f,fx,?_⟩
    intro A ha
    obtain ⟨x,hx,y,hy,q⟩ := cover A ha
    have xu := su x hx
    have yu := su y hy
    exact (q f).mpr ⟨fx,bot,top,low x xu,high x xu,
      fun z u v t => meet x y z u v t xu yu,fun z u v t => join x y z u v t xu yu⟩
  obtain ⟨f,fx,all⟩ := (compact_iff_closed_fip E H X W compact.1).mp compact C cl fip
  have rows (x y) (hx : E x B) (hy : E y B) : row E p x y f := by
    obtain ⟨A,q⟩ := makeFiber H p x y
    exact ((q f).mp (all A ((hC A).mpr ⟨x,hx,y,hy,q⟩))).2
  obtain ⟨gf,ran⟩ := (cube.1 f).mp fx
  have base := rows b b L.1.1 L.1.1
  refine ⟨f,⟨gf,?_,base.1,base.2.1,?_,?_⟩,?_,?_⟩
  · rintro x u _ ⟨z,hz,q⟩
    obtain ⟨i,_,v,hv,t⟩ := ran z hz
    exact ((FND02.pairEquality E H i v x u z z t q).mp rfl).2 ▸ hv
  · exact fun x y z u v t hx hy => (rows x y hx hy).2.2.2.2.1 z u v t
  · exact fun x y z u v t hx hy => (rows x y hx hy).2.2.2.2.2 z u v t
  · exact fun x hx => (rows x b (ideal.1 x hx) L.1.1).2.2.1 hx
  · exact fun x hx => (rows x b (filter.1 x hx) L.1.1).2.2.2.1 hx

private theorem chainExists (H : modelsZF E) : ∃ T l h r s, twoChain E T l h r s := by
  obtain ⟨l,hl,_⟩ := finiteEmpty H
  obtain ⟨h,hh⟩ := two H l l
  obtain ⟨T,ht⟩ := power H h
  obtain ⟨r,s,_,alg,_⟩ := powerAlgebra H (X := h) ht hl
  have lh : E l h := (hh l).mpr (.inl rfl)
  have only (u) (hu : E u h) : u = l := ((hh u).mp hu).elim id id
  refine ⟨T,l,h,r,s,⟨fun eq => hl l (eq.symm ▸ lh : E l l),?_⟩,alg.1⟩
  intro t
  constructor
  · intro et
    have sub := (ht t).mp et
    by_cases e : E l t
    · exact .inr (extSet H fun u => ⟨sub u,fun hu => (only u hu).symm ▸ e⟩)
    · exact .inl (extSet H fun u =>
        ⟨fun hu => (e ((only u (sub u hu)) ▸ hu)).elim,fun hu => (hl u hu).elim⟩)
  · rintro (rfl|rfl)
    · exact alg.1.1.1
    · exact alg.1.1.2.1

theorem primeFilterSeparation : Specs.JointFoundations.FND07.primeFilterSeparation_type.{w} := by
  intro M _ E H bp B b a m j L x y hx hy nle
  have D := L.1
  have bounds := D.2.2.2.2.1
  have trans := D.2.2.2.2.2.2.1
  obtain ⟨I,hi⟩ := cut H B (fun t => boolLE E m t y) (k := 2)
    (binF (some 0) v0 (some 1) v0) ![m,y]
    (fun t => realBin (E := E) _ _ _ _ (fun i : Option (Fin 2) => i.elim t ![m,y]))
  obtain ⟨F,hf⟩ := cut H B (fun t => boolLE E m x t) (k := 2)
    (binF (some 0) (some 1) v0 (some 1)) ![m,x]
    (fun t => realBin (E := E) _ _ _ _ (fun i : Option (Fin 2) => i.elim t ![m,x]))
  have ideal : boolIdeal E B b m j I := by
    refine ⟨fun t ht => ((hi t).mp ht).1,(hi b).mpr ⟨D.1,(bounds y hy).2.1⟩,?_,?_⟩
    · intro u v ub vi uv
      obtain ⟨vb,vy⟩ := (hi v).mp vi
      exact (hi u).mpr ⟨ub,trans u v y ub vb hy uv vy⟩
    · intro u v z ui vi val
      obtain ⟨ub,uy⟩ := (hi u).mp ui
      obtain ⟨vb,vy⟩ := (hi v).mp vi
      exact (hi z).mpr ⟨closed D.2.2.2.1 ub vb val,
        (D.2.2.2.2.2.2.2.2 u v z ub vb val y hy).mpr ⟨uy,vy⟩⟩
  have filter : boolFilter E B a m F := by
    refine ⟨fun t ht => ((hf t).mp ht).1,(hf a).mpr ⟨D.2.1,(bounds x hx).2.2⟩,?_,?_⟩
    · intro u v uf vb uv
      obtain ⟨ub,xu⟩ := (hf u).mp uf
      exact (hf v).mpr ⟨vb,trans x u v hx ub vb xu uv⟩
    · intro u v z uf vf val
      obtain ⟨ub,xu⟩ := (hf u).mp uf
      obtain ⟨vb,xv⟩ := (hf v).mp vf
      exact (hf z).mpr ⟨closed D.2.2.1 ub vb val,
        (D.2.2.2.2.2.2.2.1 u v z ub vb val x hx).mpr ⟨xu,xv⟩⟩
  have dis (t) (ti : E t I) (tf : E t F) : False :=
    nle (trans x t y hx (ideal.1 t ti) hy ((hf t).mp tf).2 ((hi t).mp ti).2)
  obtain ⟨T,l,h,r,s,chain⟩ := chainExists H
  obtain ⟨f,map,low,high⟩ := primeSeparation E H bp B b a m j L I F ideal filter dis T l h r s chain
  obtain ⟨P,⟨prime,_,truth⟩,_⟩ := (primeCharacters E H B b a m j L T l h r s chain).2 f map
  refine ⟨P,prime,(truth x).mpr ⟨hx,high x ((hf x).mpr ⟨hx,(bounds x hx).1⟩)⟩,?_⟩
  intro yp
  exact chain.1.1 ((map.1.1.2 y hy).unique (low y ((hi y).mpr ⟨hy,(bounds y hy).1⟩))
    ((truth y).mp yp).2)

end JointFoundations.FND07
