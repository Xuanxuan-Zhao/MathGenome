import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.FinitePrime
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.InternalPrime
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
import Batteries.Tactic.OpenPrivate

open FirstOrder.Language
universe w
namespace JointFoundations.FND07
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open private closed total upper complement from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.InternalPrime
open private indBy cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {M : Type w} [Nonempty M] {E : M → M → Prop}
  {B b a m j o n e S u F I : M}

private def leFormula {α : Type} (m x y : α) : FND02.Form α :=
  exist (pair (some x) (some y) none ⊓ eval (some m) none (some x))

private theorem leReal {α : Type} (m x y : α) (s : α → M) :
    @Formula.Realize FND02.L M (interpret E) α (leFormula m x y) s ↔
    boolLE E (s m) (s x) (s y) := by
  let _ := interpret E
  have rp {β : Type} (x y p : β) (v : β → M) :
      Formula.Realize (pair x y p) v ↔ kuratowski E (v x) (v y) (v p) :=
    (FND02.graphFormulas E v x y p).1
  simp only [leFormula, FND02.existClause, Formula.realize_inf, rp, realEval,
    Option.elim, boolLE, boolBinaryValue]

local notation "↑₃" x:max => some (some (some x))

private def stageFormula {α : Type} (S m e u k : α) : FND02.Form α :=
  bex S (leFormula (some m) (some u) none ⊓
    ball (some k) (ball (some (some S))
      ((eval (↑₃ e) (some none) none).imp
        ((leFormula (↑₃ m) (some (some none)) none).imp
          (leFormula (↑₃ m) none (some (some none)))))))

-- Above the seed, keep a point with no strict improvement in the prefix.
private theorem maximalAbove (H : modelsZF E) (D : boolBoundedLattice E B b a m j)
    (ho : leastInductive E o) (hn : E n o) (g : graphOn E e n)
    (sur : ∀ x, E x B → ∃ i, E i n ∧ graphValue E e i x)
    (sub : boolSubset E S B) (hu : E u S) :
    ∃ p, E p S ∧ boolLE E m u p ∧ ∀ x, E x S → boolLE E m p x → boolLE E m x p := by
  have refl := D.2.2.2.2.1
  have trans := D.2.2.2.2.2.2.1
  let P := fun k => ∃ p, E p S ∧ boolLE E m u p ∧
    ∀ i, E i k → ∀ x, E x S → graphValue E e i x → boolLE E m p x → boolLE E m x p
  have allStages : ∀ k, E k o → P k := by
    let v : Fin 4 → M := fun i =>
      if i = 0 then S else if i = 1 then m else if i = 2 then e else u
    refine indBy H ho P (stageFormula (some 0) (some 1) (some 2) (some 3) none) v ?_ ?_ ?_
    · intro k
      let _ := interpret E
      simp only [satisfies, stageFormula, bex, ball, FND02.existClause, FND02.univClause,
        Formula.realize_inf, Formula.realize_imp, leReal, realEval, Option.elim]
      rfl
    · exact fun z hz => ⟨u,hu,(refl u (sub u hu)).1,fun i hi => (hz i hi).elim⟩
    · rintro k t _ step ⟨p,hp,up,old⟩
      by_cases h : ∃ x, E x S ∧ graphValue E e k x ∧ boolLE E m p x
      · obtain ⟨x,hx,hv,px⟩ := h
        refine ⟨x,hx,trans u p x (sub u hu) (sub p hp) (sub x hx) up px,?_⟩
        intro i hi y hy vy xy
        rcases (step i).mp hi with prev | rfl
        · have py := trans p x y (sub p hp) (sub x hx) (sub y hy) px xy
          exact trans y p x (sub y hy) (sub p hp) (sub x hx) (old i prev y hy vy py) px
        · have eq := (g.1.2 i ((g.1.1 i).mpr ⟨x,hv⟩)).unique vy hv
          exact eq ▸ (refl y (sub y hy)).1 -- equality of the two values
      · refine ⟨p,hp,up,?_⟩
        intro i hi y hy vy py
        rcases (step i).mp hi with prev | eq
        · exact old i prev y hy vy py
        · exact (h ⟨y,hy,eq ▸ vy,py⟩).elim
  obtain ⟨p,hp,up,maxp⟩ := allStages n hn
  refine ⟨p,hp,up,?_⟩
  intro x hx
  obtain ⟨i,hi,hv⟩ := sur x (sub x hx)
  exact maxp i hi x hx hv

theorem finitePrime : Specs.JointFoundations.FND07.finitePrime_type.{w} := by
  rintro M _ E H B b a m j L ⟨o,n,e,ho,hn,seq,sur⟩ I F iD fD dis T l h r s C
  have D := L.1
  have join := D.2.2.2.1
  have bounds := D.2.2.2.2.1
  have trans := D.2.2.2.2.2.2.1
  have lub := D.2.2.2.2.2.2.2.2
  -- A maximal member of the join-closed ideal is its greatest member.
  obtain ⟨u,hu,_,mu⟩ := maximalAbove H D ho hn seq.1 sur iD.1 iD.2.1
  have ub := iD.1 u hu
  have greatest (x) (hx : E x I) : boolLE E m x u := by
    have xb := iD.1 x hx
    obtain ⟨y,yb,v⟩ := total H join ub xb
    obtain ⟨uy,xy⟩ := upper D ub xb v
    exact trans x y u xb yb ub xy (mu y (iD.2.2.2 u x y hu hx v) uy)
  obtain ⟨S,hs⟩ := complement H B F
  have sub : boolSubset E S B := fun x hx => ((hs x).mp hx).1
  obtain ⟨p,hp,up,mp⟩ := maximalAbove H D ho hn seq.1 sur sub
    ((hs u).mpr ⟨ub,dis u hu⟩)
  obtain ⟨pb,out⟩ := (hs p).mp hp
  -- Adjoining x outside ↓p forces p ∨ x into F by maximality.
  have force (x y) (xb : E x B) (v : boolBinaryValue E j p x y)
      (nx : ¬ boolLE E m x p) : E y F := by
    apply Classical.byContradiction
    intro nf
    obtain ⟨py,xy⟩ := upper D pb xb v
    have ymem := closed join pb xb v
    exact nx (trans x y p xb ymem pb xy (mp y ((hs y).mpr ⟨ymem,nf⟩) py))
  let v : Fin 2 → M := fun t => if t = 0 then m else p
  obtain ⟨J,hJ⟩ := cut H B (fun x => boolLE E m x p)
    (leFormula (some 0) none (some 1)) v
    (fun x => leReal (E := E) _ _ _ (fun t : Option (Fin 2) => t.elim x v))
  have avoid (x) (hx : E x J) (fx : E x F) : False :=
    out (fD.2.2.1 x p fx pb ((hJ x).mp hx).2)
  have prime : primeBoolIdeal E B b a m j J := by
    refine ⟨⟨⟨fun x hx => ((hJ x).mp hx).1,
      (hJ b).mpr ⟨D.1,(bounds p pb).2.1⟩,?_,?_⟩,fun ha => avoid a ha fD.2.1⟩,?_⟩
    · intro x y xb hy xy
      obtain ⟨yb,yp⟩ := (hJ y).mp hy
      exact (hJ x).mpr ⟨xb,trans x y p xb yb pb xy yp⟩
    · intro x y z hx hy val
      obtain ⟨xb,xp⟩ := (hJ x).mp hx
      obtain ⟨yb,yp⟩ := (hJ y).mp hy
      exact (hJ z).mpr ⟨closed join xb yb val,(lub x y z xb yb val p pb).mpr ⟨xp,yp⟩⟩
    · intro x y z xb yb val hz
      by_cases xp : boolLE E m x p
      · exact .inl ((hJ x).mpr ⟨xb,xp⟩)
      by_cases yp : boolLE E m y p
      · exact .inr ((hJ y).mpr ⟨yb,yp⟩)
      obtain ⟨zb,zp⟩ := (hJ z).mp hz
      obtain ⟨d,_,hd⟩ := total H join pb xb
      obtain ⟨c,_,hc⟩ := total H join pb yb
      obtain ⟨w,wb,hw⟩ := total H join pb zb
      have meet := L.2.2 p x y pb xb yb z d c w val hd hc hw
      have fw := fD.2.2.2 d c w (force x d xb hd xp) (force y c yb hc yp) meet
      exact (avoid w ((hJ w).mpr ⟨wb,(lub p z w pb zb hw p pb).mpr
        ⟨(bounds p pb).1,zp⟩⟩) fw).elim
  obtain ⟨G,⟨pg,comp⟩,_⟩ := (primeComplements E H B b a m j L).2 J prime
  obtain ⟨f,⟨map,truth⟩,_⟩ := (primeCharacters E H B b a m j L T l h r s C).1 G pg
  refine ⟨f,map,?_,?_⟩
  · intro x hx
    have xb := iD.1 x hx
    have xj := (hJ x).mpr ⟨xb,trans x u p xb ub pb (greatest x hx) up⟩
    exact (truth.2.2.2 x xb).2 ((comp x).mp xj).2
  · intro x hx
    have xb := fD.1 x hx
    exact (truth.2.2.2 x xb).1 (Classical.byContradiction fun ng =>
      avoid x ((comp x).mpr ⟨xb,ng⟩) hx)

end JointFoundations.FND07
