import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.BasedTests
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanProduct

noncomputable section
open CategoryTheory
open scoped Simplicial
namespace Specs.JointFoundations.FND08.KanSequence
universe u
variable {V W : SSet.{u}} (q : V ⟶ W) (v : V _⦋0⦌)

abbrev base := q.app _ v

def fiber : V.Subcomplex where
  obj m := {x | q.app m x = (SSet.const (base q v) : V ⟶ W).app m x}
  map {a b} f := by
    intro x hx
    exact (ConcreteCategory.congr_hom (q.naturality f) x).trans
      ((congrArg (W.map f) hx).trans (ConcreteCategory.congr_hom ((SSet.const (base q v) : V ⟶ W).naturality f) x).symm)

abbrev mark : (fiber q v).toSSet _⦋0⦌ := ⟨v, by change base q v = (SSet.const (base q v) : V ⟶ W).app _ v; simp⟩

abbrev Rep (n : ℕ) := {a : Δ[n] ⟶ V // BoundaryInclusion n ≫ a = SSet.const v}

def cls (n : ℕ) : Rep v n → BasedClasses v n := match n with
  | 0 => fun a => SSet.π₀.mk (SSet.yonedaEquiv a.val)
  | n+1 => fun a => basedClass v (n := n) a

abbrev horn (n : ℕ) := HornInclusion.{u} (n+1) (Fin.last (n+1))
abbrev face (n : ℕ) := SSet.stdSimplex.δ.{u} (Fin.last (n+1))

def Lift {n : ℕ} (b : Rep (base q v) (n+1)) (l : Δ[n+1] ⟶ V) : Prop :=
  horn n ≫ l = SSet.const v ∧ l ≫ q = b.val

abbrev Connecting := ∀ {V W : SSet.{u}} (q : V ⟶ W), IsKanFibration q →
  ∀ v : V _⦋0⦌, ∀ n : ℕ, BasedClasses (base q v) (n+1) → BasedClasses (mark q v) n

def kanExact : Prop :=
  ∃ d : Connecting.{u},
  (∀ {V W : SSet.{u}} (q : V ⟶ W) (hq : IsKanFibration q) (v : V _⦋0⦌) (n : ℕ),
    (∀ b : Rep (base q v) (n+1), (∃ l, Lift q v b l) ∧
      ∀ l, Lift q v b l → ∃ a : Rep (mark q v) n,
        a.val ≫ (fiber q v).ι = face n ≫ l ∧ d q hq v n (cls _ _ b) = cls _ _ a) ∧
    d q hq v n (basedPoint _ _) = basedPoint _ _ ∧
    (∀ x, basedMap v q rfl (n+1) x = basedPoint (base q v) _ ↔
      ∃ y, basedMap (mark q v) (fiber q v).ι (w := v) rfl (n+1) y = x) ∧
    (∀ x, d q hq v n x = basedPoint _ _ ↔ ∃ y, basedMap v q rfl (n+1) y = x) ∧
    (IsKanComplex V → ∀ x, basedMap (mark q v) (fiber q v).ι (w := v) rfl n x =
      basedPoint v n ↔ ∃ y, d q hq v n y = x)) ∧
  (∀ {V W V' W' : SSet.{u}} (q : V ⟶ W) (r : V' ⟶ W')
    (hq : IsKanFibration q) (hr : IsKanFibration r) (v : V _⦋0⦌) (v' : V' _⦋0⦌)
    (f : V ⟶ V') (g : W ⟶ W') (hf : f.app _ v = v') (h : q ≫ g = f ≫ r),
    ∃ (k : (fiber q v).toSSet ⟶ (fiber r v').toSSet)
      (hk : k.app _ (mark q v) = mark r v') (hg : g.app _ (base q v) = base r v'),
      k ≫ (fiber r v').ι = (fiber q v).ι ≫ f ∧
      ∀ n x, basedMap _ k hk n (d q hq v n x) = d r hr v' n (basedMap _ g hg (n+1) x))

end Specs.JointFoundations.FND08.KanSequence
