import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C04_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.PrimeExtension
import Batteries.Tactic.OpenPrivate

universe w
open JointFoundations.FND02.Core JointFoundations.FND07.Core
namespace JointFoundations.BooleanProof
open private satBin binF from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C04_01
open private inverseSubset closedOp dualIdeal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.PrimeExtension

variable {M : Type w} [Nonempty M] {E : M → M → Prop}
variable {B z o m j n : M}

theorem _root_.JointFoundations.FND07.ultrafilterCriteria :
    Specs.JointFoundations.FND07.ultrafilterCriteria_type.{w} :=
  @FND07.ultrafilterTests.{w}

private theorem principal (H : modelsZF E) (A : isBooleanAlgebra E B z o m j n)
    {a : M} (ha : E a B) (ne : a ≠ z) :
    ∃ F, properBoolFilter E B z o m F ∧ E a F := by
  obtain ⟨F,r⟩ := (FND02.exactSubset E H (n := 2)
    (binF (some 0) (some 1) none (some 1)) ![m,a] B).exists
  simp only [satBin,Option.elim] at r
  change ∀ x, E x F ↔ E x B ∧ boolLE E m a x at r
  obtain ⟨hz,ho,hm,_,bounds,anti,tr,meet,_⟩ := A.1.1
  have sub : boolSubset E F B := fun x hx => ((r x).mp hx).1
  refine ⟨F,⟨⟨sub,(r o).mpr ⟨ho,(bounds a ha).2.2⟩,?_,?_⟩,?_⟩,
    (r a).mpr ⟨ha,(bounds a ha).1⟩⟩
  · intro x y hx hy le
    exact (r y).mpr ⟨hy,tr a x y ha (sub x hx) hy ((r x).mp hx).2 le⟩
  · intro x y t hx hy v
    exact (r t).mpr ⟨closedOp hm (sub x hx) (sub y hy) v,
      (meet x y t (sub x hx) (sub y hy) v a ha).mpr ⟨((r x).mp hx).2,((r y).mp hy).2⟩⟩
  · intro h
    exact ne (anti a z ha hz ((r z).mp h).2 (bounds a ha).2.1)

private theorem extendIdeal (H : modelsZF E) (ext : booleanFilterExtension E)
    (A : isBooleanAlgebra E B z o m j n)
    {I : M} (P : properBoolIdeal E B z o m j I) :
    ∃ J, primeBoolIdeal E B z o m j J ∧ boolSubset E I J := by
  obtain ⟨F,sub,r⟩ := inverseSubset H A.2.1 I
  obtain ⟨zo,oz,c⟩ := FND07.complementLaws E H B z o m j n A
  have neg := A.2.1.1.2
  have pf : properBoolFilter E B z o m F := by
    refine ⟨⟨sub,(r o z oz).mpr P.1.2.1,?_,?_⟩,fun h => P.2 ((r z o zo).mp h)⟩
    · intro x y hx hy le
      obtain ⟨a,ha,_⟩ := neg x (sub x hx)
      obtain ⟨b,hb,_⟩ := neg y hy
      have rev := (c x a (sub x hx) ha).2.2 y b hy hb
      exact (r y b hb).mpr (P.1.2.2.1 b a (A.2.2 y b hy hb).1
        ((r x a ha).mp hx) (rev.1.mp le))
    · intro x y t hx hy v
      obtain ⟨a,ha,_⟩ := neg x (sub x hx)
      obtain ⟨b,hb,_⟩ := neg y (sub y hy)
      obtain ⟨d,hd,_⟩ := neg t (closedOp A.1.1.2.2.1 (sub x hx) (sub y hy) v)
      have dm := (c x a (sub x hx) ha).2.2 y b (sub y hy) hb
      exact (r t d hd).mpr (P.1.2.2.2 a b d ((r x a ha).mp hx)
        ((r y b hb).mp hy) (dm.2.2.1 t d v hd))
  obtain ⟨U,W,inc⟩ := ext B z o m j n A F pf
  obtain ⟨J,Q,q⟩ := (FND02.primeUltraComplements E H B z o m j n A).2 U W
  refine ⟨J,Q,?_⟩
  intro x hx
  have xb := P.1.1 x hx
  obtain ⟨y,v,_⟩ := neg x xb
  have yu := inc y ((r y x (c x y xb v).2.1).mpr hx)
  exact (q x).mpr ⟨xb,((FND07.ultrafilterTests E H B z o m j n A U W.1).2.1.mp W x y xb v).mp yu⟩

theorem _root_.JointFoundations.FND07.bpiEquivalences :
    Specs.JointFoundations.FND07.bpiEquivalences_type.{w} := by
  intro M _ E H idealExtension
  have fi : booleanFilterExtension E → idealExtension := by
    intro ext B z o m j n A I P
    exact extendIdeal H ext A P
  have ib : idealExtension → booleanPrimeIdealPrinciple E := by
    intro ext B z o m j n A ne
    obtain ⟨F,P,_⟩ := principal H A A.1.1.2.1 (Ne.symm ne)
    obtain ⟨I,Q,_⟩ := dualIdeal H A P
    obtain ⟨J,R,_⟩ := ext B z o m j n A I Q
    exact ⟨J,R⟩
  have bf := FND02.bpiFilterExtension E H
  exact ⟨⟨fun h => fi (bf h),ib⟩,⟨bf,fun h => ib (fi h)⟩,⟨fun h => bf (ib h),fi⟩⟩

theorem _root_.JointFoundations.FND07.booleanSeparation :
    Specs.JointFoundations.FND07.booleanSeparation_type.{w} := by
  intro M _ E H bpi B z o m j n A a b ha hb notle T l h i s c D
  obtain ⟨u,hu,_⟩ := A.2.1.1.2 a ha
  obtain ⟨v,hv,_⟩ := A.2.1.1.2 b hb
  have vb := (A.2.2 b v hb hv).1
  obtain ⟨_,_,hm,_,bounds,_,_,meet,_⟩ := A.1.1
  obtain ⟨d,r⟩ := binary H hm ⟨a,ha⟩ ⟨v,vb⟩
  have val : boolBinaryValue E m a v d.val := (r _).mpr rfl
  have criterion := ((FND07.complementLaws E H B z o m j n A).2.2 a u ha hu).2.2 b v hb hv
  have ne : d.val ≠ z := fun e => notle (criterion.2.1.mpr ((r z).mpr e.symm))
  obtain ⟨F,P,df⟩ := principal H A d.property ne
  obtain ⟨U,W,inc⟩ := FND02.bpiFilterExtension E H bpi B z o m j n A F P
  have lower := (meet a v d.val ha vb val d.val d.property).mp (bounds _ d.property).1
  have up := W.1.1.2.2.1 d.val
  have au := up a (inc _ df) ha lower.1
  have vu := up v (inc _ df) vb lower.2
  have outside := ((FND07.ultrafilterTests E H B z o m j n A U W.1).2.1.mp W b v hb hv).mp vu
  obtain ⟨f,⟨g,t,_⟩,_⟩ :=
    (FND07.ultrafilterCorrespondence E H B z o m j n A T l h i s c D).1 U W
  exact ⟨f,g,(t.2.2.2 a ha).1 au,(t.2.2.2 b hb).2 outside⟩

end JointFoundations.BooleanProof
