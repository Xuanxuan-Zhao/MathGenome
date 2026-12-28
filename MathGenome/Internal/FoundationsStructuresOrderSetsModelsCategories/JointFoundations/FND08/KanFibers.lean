import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanFibers
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanComparison
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanExact
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanContract

open CategoryTheory Limits SSet
open scoped Simplicial
open Specs.JointFoundations.FND08.KanSequence
namespace JointFoundations.FND08
universe u
namespace KanFibers
variable {V W : SSet.{u}} {q : V ⟶ W}
set_option backward.isDefEq.respectTransparency false

lemma onVertices (hq : IsKanFibration q) (h : Function.Surjective (mapπ₀ q)) :
    Function.Surjective (q.app (Opposite.op ⦋0⦌)) := by
  have stable (a b : W _⦋0⦌) (e : π₀.mk a = π₀.mk b) :
      (∃ v, q.app _ v = a) ↔ (∃ v, q.app _ v = b) := by
    rw [π₀.mk_eq_mk_iff] at e
    induction e with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
    | rel x y d =>
      obtain ⟨d⟩ := d
      constructor
      · rintro ⟨v,rfl⟩
        obtain ⟨t,_,k⟩ := KanProof.fill hq 0 d.edge (fun _ => v) (by simp) (by
          intro j hj
          fin_cases j
          · contradiction
          · exact d.src_eq.symm)
        exact ⟨V.δ 0 t, by rw [δ_naturality_apply,k,d.tgt_eq]⟩
      · rintro ⟨v,rfl⟩
        obtain ⟨u,l,k⟩ := KanProof.liftEnd hq d
        exact ⟨u, by rw [← d.src_eq, ← k, ← δ_naturality_apply, l.src_eq]⟩
  intro w
  obtain ⟨a,ha⟩ := h (.mk w)
  obtain ⟨v,rfl⟩ := π₀.mk_surjective a
  rw [mapπ₀_mk] at ha
  exact (stable _ _ ha).mp ⟨v,rfl⟩

lemma fiberKan (hq : IsKanFibration q) (v : V _⦋0⦌) :
    KanComplex (fiber q v).toSSet := by
  apply KanComplex.iff.mpr
  intro n i f hf
  have := hq n i
  have sq : CommSq (hf.desc ≫ (fiber q v).ι) (HornInclusion (n+1) i) q
      (SSet.const (base q v)) := ⟨by rw [Category.assoc,KSeq.incq,comp_const,comp_const]⟩
  refine ⟨KSeq.into q v sq.lift sq.fac_right, fun j hj => ?_⟩
  rw [← horn.ι_ι i j hj, Category.assoc, ← hf.ι_desc j hj]
  congr 1
  apply (cancel_mono (fiber q v).ι).mp
  rw [Category.assoc]
  exact sq.fac_left

lemma trivialAt (hV : IsKanComplex V) (hW : IsKanComplex W)
    (hq : IsKanFibration q) (hw : WeakHomotopyEquivalence q)
    (v : V _⦋0⦌) (n : ℕ) : Subsingleton (BasedClasses (mark q v) n) := by
  obtain ⟨h₀,hp⟩ := (kanWeakCriterion q hV hW).mp hw
  obtain ⟨d,hd,_⟩ := kanExact.{u}
  obtain ⟨_,_,_,ker,im⟩ := hd q hq v n
  have zero (x : BasedClasses (mark q v) n) : x = basedPoint _ _ := by
    have hx : basedMap (mark q v) (fiber q v).ι (w := v) rfl n x = basedPoint v n := by
      cases n with
      | zero =>
        change mapπ₀ (fiber q v).ι x = π₀.mk v
        obtain ⟨a,rfl⟩ := π₀.mk_surjective x
        apply h₀.1
        rw [mapπ₀_mk,mapπ₀_mk,mapπ₀_mk]
        exact congrArg π₀.mk (by
          change q.app _ a.val = base q v
          have ha : q.app _ a.val = (SSet.const (base q v) : V ⟶ W).app _ a.val := a.property
          simpa using ha)
      | succ m =>
        apply (hp m v).1
        exact (((hd q hq v m).2.2.1 _).mpr ⟨x,rfl⟩).trans
          (basedMap_point v q rfl (m+1)).symm
    obtain ⟨y,hy⟩ := (im hV x).mp hx
    exact hy.symm.trans ((ker y).mpr ((hp n v).2 y))
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

lemma changeFiber {D E : V.Subcomplex} (h : D = E)
    (x : D.toSSet _⦋0⦌) (y : E.toSSet _⦋0⦌) (e : x.val = y.val) (n : ℕ)
    (H : Subsingleton (BasedClasses y n)) : Subsingleton (BasedClasses x n) := by
  subst E
  have : x = y := Subtype.ext e
  rwa [this]

end KanFibers
open KanFibers

theorem kanFibers : Specs.JointFoundations.FND08.kanFibersType.{u} := by
  intro V W q hV hW hq hw
  refine ⟨onVertices hq ((kanWeakCriterion q hV hW).mp hw).1.2, fun v => ?_⟩
  have h := fiberKan hq v
  refine ⟨h, (kanContract _).1 ⟨⟨mark q v⟩, trivialAt hV hW hq hw v 0, ?_⟩⟩
  intro x n
  have hx : base q x.val = base q v := by
    have e : base q x.val = (SSet.const (base q v) : V ⟶ W).app _ x.val := x.property
    simpa using e
  have he : fiber q v = fiber q x.val := by
    ext m t
    change (q.app m t = (SSet.const (base q v) : V ⟶ W).app m t) ↔
      (q.app m t = (SSet.const (base q x.val) : V ⟶ W).app m t)
    rw [hx]
  exact changeFiber he x (mark q x.val) rfl _ (trivialAt hV hW hq hw x.val (n+1))

end JointFoundations.FND08
