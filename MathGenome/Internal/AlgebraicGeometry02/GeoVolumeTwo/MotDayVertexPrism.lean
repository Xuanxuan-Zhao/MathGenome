import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayVertexPrism
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayExtensionModels
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayActiveRestriction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayActiveHorn
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayPanelStages

/-!
# The vertex case of strong monoidal extension

The prescribed maps define a horn over the full nerve of finite pointed
sets. The panel construction supplies compatible extensions over its arity
skeleta. We glue these along the arity coordinate and recover the unary
component by evaluating on the vertex skeleton.

The relative cell lemmas also keep a parameter boundary, for use by the
family construction. The full prism uses the compatible choices of
`panelStages` throughout.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v

open GeoVolumeTwo.MotDay.Restriction.PrismData

namespace GeoVolumeTwo.MotDay.Restriction.PrismData
open Mot Mot.Day
variable {T : SSet.{v+1}}

lemma faceDiagram (h : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}) (i : Fin 3) :
    restrictFace (diagram h) i = diagram (h ≫ edgeRestriction _ i) := by
  rw [diagram,diagram,edgeRestriction,uncurry_pre_app,uncurry_natural_left]

lemma curryFace (s : arities ⊗ (Δ[2] ⊗ T) ⟶ Categories.{v}) (i : Fin 3) :
    curry (curry s) ≫ edgeRestriction _ i = curry (curry (restrictFace s i)) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_curry,uncurry_curry,edgeRestriction,uncurry_pre_app,uncurry_curry,uncurry_natural_left,uncurry_curry]

end GeoVolumeTwo.MotDay.Restriction.PrismData

namespace GeoVolumeTwo.MotDay.Restriction.Initial
open Mot Mot.Day MotMappingCore Mot.MappingCore Opposite SSet
variable {n : ℕ} {E F G : SymmetricMonoidal.{v}}

abbrev wall (n : ℕ) := arities.{v} ⊗ (Δ[2] ⊗ (∂Δ[n] : SSet))
def side (n : ℕ) (i : Fin 3) : sides.{v} n ⟶ whole n :=
  arities ◁ (stdSimplex.map (SimplexCategory.δ i) ▷ Δ[n])
def inc (n : ℕ) : wall.{v} n ⟶ whole n := arities ◁ (Δ[2] ◁ ∂Δ[n].ι)
inductive Piece where
  | old | left | right

def part (n : ℕ) : Piece → SSet.{v+1}
  | .old => wall n
  | .left | .right => sides n

def enter (n : ℕ) : ∀ i, part.{v} n i ⟶ whole n
  | .old => inc n
  | .left => side n 2
  | .right => side n 1

/-- The parameter boundary and the two prescribed faces of the prism. -/
abbrev base (n : ℕ) := Matching.covered (part.{v} n) (enter n)

abbrev includePiece (n : ℕ) (i : Piece) : part.{v} n i ⟶ (base n).toSSet :=
  Matching.pack (part n) (enter n) i

def values (a : wall n ⟶ Categories.{v}) (c d : sides n ⟶ Categories.{v}) :
    ∀ i, part n i ⟶ Categories.{v}
  | .old => a
  | .left => c
  | .right => d

lemma intersect {m : SimplexCategoryᵒᵖ} {x y : Δ[1].obj m}
    (e : (stdSimplex.δ (2 : Fin 3)).app m x = (stdSimplex.δ (1 : Fin 3)).app m y) :
    x = stdSimplex.const 1 0 m ∧ y = stdSimplex.const 1 0 m := by
  have w (i : Index m.unop) :
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom (stdSimplex.asOrderHom x i) =
      (SimplexCategory.δ (1 : Fin 3)).toOrderHom (stdSimplex.asOrderHom y i) :=
    congrArg (fun s => stdSimplex.asOrderHom s i) e
  have h : ∀ p q : Fin 2, (SimplexCategory.δ (2 : Fin 3)).toOrderHom p =
      (SimplexCategory.δ (1 : Fin 3)).toOrderHom q → p = 0 ∧ q = 0 := by decide
  exact ⟨stdSimplex.ext _ _ (fun i => (h _ _ (w i)).1),
    stdSimplex.ext _ _ (fun i => (h _ _ (w i)).2)⟩

lemma wall_side {a : wall n ⟶ Categories.{v}} {c : sides n ⟶ Categories.{v}}
    {i : Fin 3} (h : restrictFace a i = (arities ◁ (Δ[1] ◁ ∂Δ[n].ι)) ≫ c)
    {m} (x : (wall n).obj m) (y : (sides n).obj m) (e : (inc n).app m x = (side n i).app m y) :
    a.app m x = c.app m y := by
  rcases x with ⟨r,t,p⟩
  rcases y with ⟨s,u,q⟩
  change (r,t,p.val) = (s,(stdSimplex.δ i).app m u,q) at e
  obtain ⟨rfl,rfl,rfl⟩ := And.intro (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h m) (show (arities ⊗ (Δ[1] ⊗ (∂Δ[n] : SSet))).obj m from (r,u,p))

lemma two_sides {c d : sides n ⟶ Categories.{v}}
    (h : (arities ◁ atEnd 0 Δ[n]) ≫ c = (arities ◁ atEnd 0 Δ[n]) ≫ d)
    {m} (x y : (sides n).obj m) (e : (side n 2).app m x = (side n 1).app m y) :
    c.app m x = d.app m y := by
  rcases x with ⟨r,t,p⟩
  rcases y with ⟨s,u,q⟩
  change (r,(stdSimplex.δ 2).app m t,p) = (s,(stdSimplex.δ 1).app m u,q) at e
  obtain ⟨rfl,w,rfl⟩ := And.intro (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2)
  obtain ⟨rfl,rfl⟩ := intersect w
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h m) (show (arities ⊗ Δ[n]).obj m from (r,p))

lemma inc_inj (m) : Function.Injective ((inc.{v} n).app m) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  change (a,b,c.val) = (d,e,f.val) at h
  exact Prod.ext (Prod.mk.inj h).1 (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1
    (Subtype.ext (Prod.mk.inj (Prod.mk.inj h).2).2))

lemma side_inj (m) (i : Fin 3) : Function.Injective ((side.{v} n i).app m) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  change (a,(stdSimplex.δ i).app m b,c) = (d,(stdSimplex.δ i).app m e,f) at h
  exact Prod.ext (Prod.mk.inj h).1 (Prod.ext
    ((injective_of_mono ((stdSimplex.δ.{v+1} i).app m)) (Prod.mk.inj (Prod.mk.inj h).2).1)
    (Prod.mk.inj (Prod.mk.inj h).2).2)

theorem glue (a : wall n ⟶ Categories.{v}) (c d : sides n ⟶ Categories.{v})
    (hc : restrictFace a 2 = (arities ◁ (Δ[1] ◁ ∂Δ[n].ι)) ≫ c)
    (hd : restrictFace a 1 = (arities ◁ (Δ[1] ◁ ∂Δ[n].ι)) ≫ d)
    (h : (arities ◁ atEnd 0 Δ[n]) ≫ c = (arities ◁ atEnd 0 Δ[n]) ≫ d) :
    ∃ g : (base n).toSSet ⟶ Categories.{v}, ∀ i,
      includePiece n i ≫ g = values a c d i := by
  apply Matching.descend
  intro m i j x y e
  cases i <;> cases j
  · exact congrArg (a.app m) (inc_inj m e)
  · exact wall_side hc x y e
  · exact wall_side hd x y e
  · exact (wall_side hc y x e.symm).symm
  · exact congrArg (c.app m) (side_inj m 2 e)
  · exact two_sides h x y e
  · exact (wall_side hd y x e.symm).symm
  · exact (two_sides h y x e.symm).symm
  · exact congrArg (d.app m) (side_inj m 1 e)

lemma left_eq (j : Vertex (strong F G)) (n : ℕ) :
    left j n = right (SSet.const (X := Δ[n]) j) := by
  unfold left right fixed
  rw [const_comp]

lemma start (j : Vertex (strong F G)) (b : Δ[n] ⟶ strong F E)
    (a : wall n ⟶ Categories.{v})
    (hc : restrictFace a 2 = diagram (fixed j _))
    (hd : restrictFace a 1 = (arities ◁ (Δ[1] ◁ ∂Δ[n].ι)) ≫ right b) :
    ∃ g : (base n).toSSet ⟶ Categories.{v}, ∀ i,
      includePiece n i ≫ g = values a (left j n) (right b) i := by
  apply glue a _ _ _ hd
  · rw [left_eq]
    exact ((prismEquiv Δ[n] F.val G.val (SSet.const j)).property.1).trans
      (prismEquiv Δ[n] F.val E.val b).property.1.symm
  · rw [hc,left,diagram,diagram,← uncurry_natural_left,← uncurry_natural_left]
    rw [fixed,comp_const]

lemma absent {m : SimplexCategoryᵒᵖ} {z : (whole.{v} n).obj m} (h : z ∉ (base n).obj m) :
    Function.Surjective (stdSimplex.asOrderHom z.2.2) ∧
      (∃ i, stdSimplex.asOrderHom z.2.1 i = 1) ∧
      (∃ i, stdSimplex.asOrderHom z.2.1 i = 2) := by
  obtain ⟨r,t,p⟩ := z
  have aux (i : Fin 3) (k : Fin 2)
      (e : ∀ j : Fin 3, j ≠ i →
        (SimplexCategory.δ i).toOrderHom ((SimplexCategory.σ k).toOrderHom j) = j)
      (w : ∀ u : Δ[1].obj m, (side n i).app m (r,u,p) ∈ (base n).obj m) :
      ∃ j, stdSimplex.asOrderHom t j = i := by
    by_contra! d
    let y := (stdSimplex.σ k).app m t
    have f : (stdSimplex.δ i).app m y = t := stdSimplex.ext _ _ (fun j => e _ (d j))
    apply h
    have g := w y
    change (r,(stdSimplex.δ i).app m y,p) ∈ (base n).obj m at g
    rw [f] at g
    exact g
  refine ⟨?_,aux 1 0 (by decide) ?_,aux 2 1 (by decide) ?_⟩
  · by_contra u; exact h ⟨.old,(r,t,⟨p,u⟩),rfl⟩
  · exact fun y => ⟨.right,(r,y,p),rfl⟩
  · exact fun y => ⟨.left,(r,y,p),rfl⟩

lemma no_vertex (z : Vertex (whole.{v} n)) : z ∈ (base n).obj _ := by
  by_contra e
  obtain ⟨_,⟨i,wi⟩,⟨j,wj⟩⟩ := absent e
  have w : i = j := Subsingleton.elim (α := Fin 1) _ _
  exact (by decide : (1 : Fin 3) ≠ 2) (wi.symm.trans (w ▸ wj))

lemma edge_time (z : (whole.{v} n) _⦋1⦌) (h : z ∉ (base n).obj _) :
    z.2.1 = stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 3)) := by
  obtain ⟨_,⟨i,wi⟩,⟨j,wj⟩⟩ := absent h
  let t := stdSimplex.asOrderHom z.2.1
  have lt : i < j := by
    by_contra! e
    have f := t.monotone e
    exact (by decide : ¬ (2 : Fin 3) ≤ 1) (wj ▸ wi ▸ f)
  have ei : i = 0 := (show ∀ a b : Fin 2, a < b → a = 0 by decide) i j lt
  have ej : j = 1 := (show ∀ a b : Fin 2, a < b → b = 1 by decide) i j lt
  subst i j
  apply stdSimplex.ext
  intro k
  fin_cases k
  · exact wi
  · exact wj
end GeoVolumeTwo.MotDay.Restriction.Initial

namespace GeoVolumeTwo.MotDay.Restriction.Assembly
open Mot SSet SSet.relativeCellComplexOfMono CategoryTheory.Limits FlagAction
variable {J : SSet.{v+1}} (A : J.Subcomplex)
abbrev Stage (d : ℕ) := (skeletonOfMono A.ι d).toSSet ⟶ Categories.{v}
abbrev Rule := ∀ d, Cell A.ι d → Simplex.{v} ⦋d⦌ → Prop
variable (P : Rule A)
def Valid (d : ℕ) (q : Stage A d) : Prop :=
  ∀ e (c : Cell A.ι e), e < d → ∀ u : Δ[e] ⟶ (skeletonOfMono A.ι d).toSSet,
    u ≫ (skeletonOfMono A.ι d).ι = c.map → P e c (SSet.yonedaEquiv (u ≫ q))

abbrev shell {d : ℕ} (q : Stage A d) (c : Cell A.ι d) : (∂Δ[d] : SSet) ⟶ Categories.{v} :=
  c.ιSigmaBoundary ≫ t A.ι d ≫ q

lemma advance {d : ℕ} (q : Stage A d) (hq : Valid A P d q)
    (fill : ∀ c : Cell A.ι d, ∃ z : Δ[d] ⟶ Categories.{v},
      ∂Δ[d].ι ≫ z = shell A q c ∧ P d c (SSet.yonedaEquiv z)) :
    ∃ z : Stage A (d+1), r A.ι d ≫ z = q ∧ Valid A P (d+1) z := by
  choose f hf pf using fill
  let w := Sigma.desc f
  have sq : t A.ι d ≫ q = l A.ι d ≫ w := by
    apply Sigma.hom_ext
    intro c
    change shell A q c = c.ιSigmaBoundary ≫ l A.ι d ≫ w
    rw [c.ι_l_assoc,← hf]
    simp [w,Cell.ιSigmaStdSimplex]
  let po := isPushout A.ι d
  let z := po.desc _ _ sq
  have h : r A.ι d ≫ z = q := po.inl_desc _ _ _
  refine ⟨z,h,?_⟩
  intro e c he u hu
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he) with lt|rfl
  · let v := c.ιSigmaStdSimplex ≫ b A.ι e ≫ Subcomplex.homOfLE
      ((skeletonOfMono A.ι).monotone (show e+1 ≤ d from lt))
    have hv : v ≫ (skeletonOfMono A.ι d).ι = c.map := c.ι_b_ι
    have eq : u = v ≫ r A.ι d := (cancel_mono (skeletonOfMono A.ι (d+1)).ι).mp
      (hu.trans hv.symm)
    rw [eq,Category.assoc,h]
    exact hq e c lt v hv
  · have eq : u = c.ιSigmaStdSimplex ≫ b A.ι e := by
      apply (cancel_mono (skeletonOfMono A.ι (e+1)).ι).mp
      rw [Category.assoc,hu,c.ι_b_ι]
    rw [eq,Category.assoc,show b A.ι e ≫ z = w from po.inr_desc _ _ _]
    simpa only [w,Cell.ιSigmaStdSimplex,Sigma.ι_comp_desc] using pf c

abbrev keeps (g : A.toSSet ⟶ Categories.{v}) {d : ℕ} (q : Stage A d) :=
  (relativeCellComplexOfMono A.ι).isoBot.inv ≫
    Subcomplex.homOfLE ((skeletonOfMono A.ι).monotone (Nat.zero_le d)) ≫ q = g

/-- Stage data may include simultaneous choices across distinct cells,
for example deformations agreeing on all common flag faces. -/
theorem assembleStages (g : A.toSSet ⟶ Categories.{v})
    (I : ∀ d, Stage A d → Prop)
    (init : ∃ q : Stage A 0, keeps A g q ∧ Valid A P 0 q ∧ I 0 q)
    (next : ∀ d (q : Stage A d), keeps A g q → Valid A P d q → I d q →
      ∃ z : Stage A (d+1), r A.ι d ≫ z = q ∧ Valid A P (d+1) z ∧ I (d+1) z) :
    ∃ s : J ⟶ Categories.{v}, A.ι ≫ s = g ∧ ∀ d (c : Cell A.ι d),
      P d c (SSet.yonedaEquiv (c.map ≫ s)) := by
  let R := relativeCellComplexOfMono A.ι
  let L (d : ℕ) := { q : Stage A d // keeps A g q ∧ Valid A P d q ∧ I d q }
  have step (d : ℕ) (q : L d) : ∃ u : L (d+1), r A.ι d ≫ u.val = q.val := by
    obtain ⟨z,h,k⟩ := next d q.val q.property.1 q.property.2.1 q.property.2.2
    refine ⟨⟨z,?_,k⟩,h⟩
    have w := q.property.1
    rw [← h] at w
    exact w
  let first : L 0 := ⟨init.choose,init.choose_spec⟩
  let q : ∀ d, L d := Nat.rec first (fun d a => (step d a).choose)
  have compat (d e : ℕ) (h : d ≤ e) :
      R.F.map (homOfLE h) ≫ (q e).val = (q d).val := by
    induction h with
    | refl => rfl
    | @step e h ih =>
      exact (congrArg (Subcomplex.homOfLE ((skeletonOfMono A.ι).monotone h) ≫ ·)
        (step e (q e)).choose_spec).trans ih
  let C : Cocone R.F :=
    { pt := Categories.{v}
      ι := { app := fun d => (q d).val
             naturality := fun d e f => (compat d e (leOfHom f)).trans (Category.comp_id _).symm } }
  let s : J ⟶ Categories.{v} := R.isColimit.desc C
  have fac (d : ℕ) : (skeletonOfMono A.ι d).ι ≫ s = (q d).val := R.isColimit.fac C d
  refine ⟨s,?_,?_⟩
  · let i : A.toSSet ⟶ (skeletonOfMono A.ι 0).toSSet := R.isoBot.inv
    change i ≫ (skeletonOfMono A.ι 0).ι ≫ s = g
    rw [fac]
    exact (q 0).property.1
  intro d c
  have w := (q (d+1)).property.2.1 d c (Nat.lt_succ_self _)
    (c.ιSigmaStdSimplex ≫ b A.ι d) (by rw [Category.assoc,c.ι_b_ι])
  rw [← c.ι_b_ι,Category.assoc,Category.assoc,fac,← Category.assoc]
  exact w

theorem assemble (g : A.toSSet ⟶ Categories.{v})
    (fill : ∀ d (q : Stage A d), keeps A g q → Valid A P d q →
      ∀ c : Cell A.ι d, ∃ z : Δ[d] ⟶ Categories.{v},
        ∂Δ[d].ι ≫ z = shell A q c ∧ P d c (SSet.yonedaEquiv z)) :
    ∃ s : J ⟶ Categories.{v}, A.ι ≫ s = g ∧ ∀ d (c : Cell A.ι d),
      P d c (SSet.yonedaEquiv (c.map ≫ s)) := by
  apply assembleStages A P g (fun _ _ => True)
  · let R := relativeCellComplexOfMono A.ι
    refine ⟨R.isoBot.hom ≫ g, ?_,fun e _ h => False.elim (Nat.not_lt_zero e h),trivial⟩
    change R.isoBot.inv ≫ 𝟙 _ ≫ R.isoBot.hom ≫ g = g
    simp
  intro d q h v _
  obtain ⟨z,k,u⟩ := advance A P q v (fill d q h v)
  exact ⟨z,k,u,trivial⟩

open Initial Boundary
variable {n : ℕ}
abbrev pivot (d : ℕ) : Fin (d+2+1) := ⟨1, by omega⟩

theorem day (g : (base.{v} n).toSSet ⟶ Categories.{v}) (Q : Rule (base n))
    (edges : ∀ q : Stage (base n) 1, keeps (base n) g q →
      ∀ c : Cell (base n).ι 1, c.simplex.2.1 =
        stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 3)) →
        ∃ z : Δ[1] ⟶ Categories.{v}, ∂Δ[1].ι ≫ z = shell (base n) q c ∧ Q 1 c (SSet.yonedaEquiv z))
    (higher : ∀ d (q : Stage (base n) (d+2)), keeps (base n) g q →
      Valid (base n) Q (d+2) q → ∀ c : Cell (base n).ι (d+2),
      ∀ X Y (p : Pair (n := ⦋d+2⦌) (pivot d) X Y),
        OnHorn (shell (base n) q c) (pivot d) X →
        OnFace (shell (base n) q c) (pivot d) Y →
        ∃ (l : Long X) (el : Extends p l), Q (d+2) c (updated p l el)) :
    ∃ s : whole n ⟶ Categories.{v}, (base n).ι ≫ s = g ∧ ∀ d (c : Cell (base n).ι d),
      Q d c (SSet.yonedaEquiv (c.map ≫ s)) := by
  apply assemble _ Q g
  intro d q h k c
  match d with
  | 0 => exact False.elim (c.notMem ⟨⟨c.simplex,no_vertex c.simplex⟩,rfl⟩)
  | 1 => exact edges q h c (edge_time _ (fun w => c.notMem ⟨⟨c.simplex,w⟩,rfl⟩))
  | d+2 =>
    apply attach (n := ⦋d+2⦌) (i := pivot d) _ _ _ _ (higher d q h k c)
    · exact Nat.zero_lt_one
    · change 1 < d+2
      omega
end GeoVolumeTwo.MotDay.Restriction.Assembly
namespace GeoVolumeTwo.MotDay.Restriction.Initial
open Mot Mot.Day MotMappingCore Mot.MappingCore Opposite SSet
variable {n : ℕ} {E F G : SymmetricMonoidal.{v}}
open MotYonedaFree MotYonedaFree.Transport
lemma readProbe (p : Δ[n] ⟶ strong G E) (t : Vertex (Δ[n] : SSet.{v+1})) :
    SSet.yonedaEquiv (unname ((forgetEndpoints _ _).app _ (p.app _ t)) ≫ Monoidal.ev) = SSet.yonedaEquiv (probe t ≫ right p) := by
  let r := p ≫ forgetEndpoints _ _
  have a : unname (r.app _ t) = lift (𝟙 Δ[1]) (SSet.const t) ≫ uncurry r := by
    unfold unname
    rw [← const_comp,uncurry_natural_left]
    rfl
  have b (q : Δ[1] ⟶ Monoidal.Ambient.{v}) :
      q ≫ Monoidal.ev = lift (SSet.const one) (𝟙 _) ≫ uncurry q := by
    have w := uncurry_natural_left q (𝟙 _)
    rw [Category.comp_id] at w
    rw [w]
    rfl

  change SSet.yonedaEquiv (unname (r.app _ t) ≫ _) = _
  rw [b,a,uncurry_natural_left]
  rfl

lemma endpoint_eq (s : whole n ⟶ Categories.{v}) (i : Fin 2) (j : Fin 3)
    (w : (SimplexCategory.δ (0 : Fin 3)).toOrderHom i = (SimplexCategory.δ j).toOrderHom 1) :
    (arities ◁ atEnd i Δ[n]) ≫ restrictFace s 0 =
      (arities ◁ atEnd 1 Δ[n]) ≫ restrictFace s j := by
  unfold restrictFace
  rw [← Category.assoc,← Category.assoc]
  apply congrArg (· ≫ s)
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x
  rcases x with ⟨r,p⟩
  have a : (stdSimplex.δ (0 : Fin 3)).app m (stdSimplex.const 1 i m) =
      (stdSimplex.δ j).app m (stdSimplex.const 1 1 m) := stdSimplex.ext _ _ (fun _ => w)
  exact congrArg (fun z : Δ[2].obj m => (r,z,p)) a

lemma prism12 (s : whole n ⟶ Categories.{v}) (j : Vertex (strong F G))
    (b : Δ[n] ⟶ strong F E) (h : restrictFace s 2 = left j n)
    (k : restrictFace s 1 = right b) :
    ∃ p : Δ[n] ⟶ strong G E, right p = restrictFace s 0 := by
  have e : (arities ◁ MappingCore.atEnd 0 Δ[n]) ≫ restrictFace s 0 =
      fst arities Δ[n] ≫ G.val := by
    rw [endpoint_eq s 0 2 (by decide),h,left_eq]; exact (prismEquiv Δ[n] F.val G.val (SSet.const j)).property.2
  have f : (arities ◁ MappingCore.atEnd 1 Δ[n]) ≫ restrictFace s 0 =
      fst arities Δ[n] ≫ E.val := by
    rw [endpoint_eq s 1 1 (by decide),k]; exact (prismEquiv Δ[n] F.val E.val b).property.2
  obtain ⟨p,w⟩ := (prismEquiv Δ[n] G.val E.val).surjective ⟨_,e,f⟩
  exact ⟨p,congrArg Subtype.val w⟩

/-- The unary probe on the remaining face gives a cocontinuous strong
map at every parameter vertex. -/
lemma test (s : whole n ⟶ Categories.{v}) (j : Vertex (strong F G))
    (b : Δ[n] ⟶ strong F E) (h : restrictFace s 2 = left j n)
    (k : restrictFace s 1 = right b)
    (w : ∀ t : Vertex (Δ[n] : SSet.{v+1}), ∃ f : value G.val 1 ⟶ value E.val 1,
      Monoidal.Realizes (SSet.yonedaEquiv (probe t ≫ restrictFace s 0)) f ∧
        Relations.Preserves.{v,u} f) :
    allowed.{u,v} (curry (curry (restrictFace s 0))) G E := by
  obtain ⟨p,hp⟩ := prism12 s j b h k
  intro t
  obtain ⟨f,r,pf⟩ := w t
  refine ⟨p.app _ t,f,?_,?_,pf⟩
  · rw [← hp,right,diagram,curry_uncurry,curry_uncurry]
    rfl
  · unfold component
    rw [readProbe,hp]
    exact r

open SSet.relativeCellComplexOfMono
lemma probe_out (t : Vertex (Δ[0] : SSet.{v+1})) :
    SSet.yonedaEquiv (probe t ≫ side 0 0) ∉ (base 0).obj _ := by
  rintro ⟨i,x,e⟩
  cases i with
  | old =>
    change (wall 0) _⦋1⦌ at x
    exact x.2.2.property (fun j => ⟨0,Subsingleton.elim (α := Fin 1) _ _⟩)
  | left =>
    change (sides 0) _⦋1⦌ at x
    have w : (SimplexCategory.δ (2 : Fin 3)).toOrderHom
        (stdSimplex.asOrderHom x.2.1 1) = 2 :=
      congrArg (fun z : (whole 0) _⦋1⦌ => stdSimplex.asOrderHom z.2.1 1) e
    exact (by decide : ∀ i, (SimplexCategory.δ (2 : Fin 3)).toOrderHom i ≠ 2) _ w
  | right =>
    change (sides 0) _⦋1⦌ at x
    have w : (SimplexCategory.δ (1 : Fin 3)).toOrderHom
        (stdSimplex.asOrderHom x.2.1 0) = 1 :=
      congrArg (fun z : (whole 0) _⦋1⦌ => stdSimplex.asOrderHom z.2.1 0) e
    exact (by decide : ∀ i, (SimplexCategory.δ (1 : Fin 3)).toOrderHom i ≠ 1) _ w

def cell (t : Vertex (Δ[0] : SSet.{v+1})) : Cell (base.{v} 0).ι 1 where
  simplex := SSet.yonedaEquiv (probe t ≫ side 0 0)
  notMem := by
    rintro ⟨y,hy⟩
    exact probe_out t (hy ▸ y.property : _)
  nonDegenerate := by
    rw [mem_nonDegenerate_iff_notMem_degenerate,degenerate_eq_iUnion_range_σ]
    intro h
    obtain ⟨i,y,hy⟩ := Set.mem_iUnion.mp h
    apply probe_out t
    rw [← hy]
    exact (base 0).map (SimplexCategory.σ i).op (no_vertex y)

lemma cell_map (t : Vertex (Δ[0] : SSet.{v+1})) :
    (cell t).map = probe t ≫ side 0 0 :=
  SSet.yonedaEquiv.symm_apply_apply _

open Assembly FlagAction Boundary

def UnaryRule (G E : SymmetricMonoidal.{v}) (Q : Rule (base.{v} n)) : Prop :=
  n = 0 → ∀ (t : Vertex (Δ[n] : SSet.{v+1})) (c : Cell (base n).ι 1),
    c.map = probe t ≫ side n 0 → ∀ x, Q 1 c x →
      ∃ f : value G.val 1 ⟶ value E.val 1, Monoidal.Realizes x f ∧ Relations.Preserves.{v,u} f

theorem finish (j : Vertex (strong F G)) (b : Δ[n] ⟶ strong F E)
    (a : wall n ⟶ Categories.{v})
    (g : (base n).toSSet ⟶ Categories.{v})
    (hg : ∀ i, includePiece n i ≫ g = values a (left j n) (right b) i)
    (Q : Rule (base n)) (testQ : UnaryRule.{u,v} G E Q)
    (s : whole n ⟶ Categories.{v}) (hs : (base n).ι ≫ s = g)
    (hQ : ∀ d (c : Cell (base n).ι d), Q d c (SSet.yonedaEquiv (c.map ≫ s))) :
    inc n ≫ s = a ∧ restrictFace s 2 = left j n ∧ restrictFace s 1 = right b ∧
      (n = 0 → allowed.{u,v} (curry (curry (restrictFace s 0))) G E) := by
  have ends (i) : enter n i ≫ s = values a (left j n) (right b) i := by
    rw [← hg,← hs]
    rfl
  refine ⟨ends .old,ends .left,ends .right,?_⟩
  rintro rfl
  apply test s j b (ends .left) (ends .right)
  intro t
  have w := testQ rfl t (cell t) (cell_map t) _ (hQ 1 (cell t))
  rw [cell_map,Category.assoc] at w
  exact w

/-- The remaining extension problems indexed by relative nondegenerate cells. -/
def LocalData (g : (base.{v} n).toSSet ⟶ Categories.{v}) (Q : Rule (base n)) : Prop :=
  (∀ q : Stage (base n) 1, keeps (base n) g q →
      ∀ c : Cell (base n).ι 1, c.simplex.2.1 =
        stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 3)) →
        ∃ z : Δ[1] ⟶ Categories.{v}, ∂Δ[1].ι ≫ z = shell (base n) q c ∧ Q 1 c (SSet.yonedaEquiv z)) ∧
  (∀ d (q : Stage (base n) (d+2)), keeps (base n) g q →
      Valid (base n) Q (d+2) q → ∀ c : Cell (base n).ι (d+2),
      ∀ X Y (p : Pair (n := ⦋d+2⦌) (pivot d) X Y),
        OnHorn (shell (base n) q c) (pivot d) X →
        OnFace (shell (base n) q c) (pivot d) Y →
        ∃ (l : Long X) (el : Extends p l), Q (d+2) c (updated p l el))

end GeoVolumeTwo.MotDay.Restriction.Initial

namespace GeoVolumeTwo.MotDay.Restriction.Initial
open Mot Mot.Day Assembly SSet
variable {F G E : SymmetricMonoidal.{v}}

lemma vacuous (p q : arities ⊗ (Δ[1] ⊗ (∂Δ[0] : SSet)) ⟶ Categories.{v}) :
    p = q := by
  ext m z
  obtain ⟨_,_,p,h⟩ := z
  rw [boundary_zero] at h
  contradiction

end GeoVolumeTwo.MotDay.Restriction.Initial
namespace GeoVolumeTwo.MotDay.Restriction.First
open Mot Mot.SmallCategories MotMappingCore.Pointwise SSet MotCategoriesQuasi
variable {A B : InfinityCategory.{v}}

def pair (A B : InfinityCategory.{v}) : Fin 2 → InfinityCategory.{v}
  | 0 => A
  | 1 => B

def link (g : A.val ⟶ B.val) (i j : Fin 2) (h : i ≤ j) :
    (pair A B i).val ⟶ (pair A B j).val :=
  match i,j with
  | 0,0 => 𝟙 _
  | 0,1 => g
  | 1,1 => 𝟙 _
  | 1,0 => False.elim (by revert h; decide)

def segment (g : A.val ⟶ B.val) : Diagram.{v} ⦋1⦌ :=
  MotCategories.Arrows.arrow (A := A) (B := B) g

lemma vertex_ext (a b : Vertex Categories.{v}) (e : underlying a = underlying b) : a = b := by
  have h : a.ob 0 = b.ob 0 := Subtype.ext e
  exact (MotCategories.Panels.vertex a).trans
    ((congrArg (fun C => MotCategories.Panels.pt true C ⦋0⦌) h).trans
      (MotCategories.Panels.vertex b).symm)

def tip (H : (∂Δ[1] : SSet) ⟶ Categories.{v}) (i : Fin 2) :=
  SSet.yonedaEquiv (boundary.ι i ≫ H)

lemma realize (H : (∂Δ[1] : SSet) ⟶ Categories.{v}) {C D : SSet.{v}}
    (a : underlying (tip H 1) = C) (b : underlying (tip H 0) = D) (g : C ⟶ D) :
    ∃ z : Δ[1] ⟶ Categories.{v}, ∂Δ[1].ι ≫ z = H ∧ Monoidal.Realizes (SSet.yonedaEquiv z) g := by
  subst C D
  let X : Categories.{v} _⦋1⦌ := segment (A := (tip H 1).ob 0) (B := (tip H 0).ob 0) g
  refine ⟨SSet.yonedaEquiv.symm X,?_,?_⟩
  · apply boundary.hom_ext
    intro i
    rw [boundary.ι_ι_assoc,stdSimplex.δ_comp_yonedaEquiv_symm]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply vertex_ext
    fin_cases i <;> rfl
  · rw [Equiv.apply_symm_apply]
    exact ⟨rfl,rfl,rfl⟩
end GeoVolumeTwo.MotDay.Restriction.First

namespace GeoVolumeTwo.MotDay.Restriction.First
open Mot Mot.Day Assembly Initial SSet SSet.relativeCellComplexOfMono PrismData
variable {n : ℕ} {F G E : SymmetricMonoidal.{v}}

lemma onBase {J : SSet.{v+1}} (A : J.Subcomplex) {g : A.toSSet ⟶ Categories.{v}}
    (q : Stage A 1) (hq : keeps A g q) (c : Cell A.ι 1) (i : Fin 2)
    (x : Vertex A.toSSet) (e : J.δ i c.simplex = x.val) :
    tip (shell A q c) i = g.app _ x := by
  let k := (relativeCellComplexOfMono A.ι).isoBot.inv ≫
    Subcomplex.homOfLE ((skeletonOfMono A.ι).monotone (Nat.zero_le 1))
  have l : boundary.ι i ≫ c.ιSigmaBoundary ≫ t A.ι 1 =
      SSet.yonedaEquiv.symm x ≫ k := by
    apply (cancel_mono (skeletonOfMono A.ι 1).ι).mp
    rw [Category.assoc,Category.assoc,c.ι_t_ι_eq_ι_l_b_ι,c.ι_b_ι,boundary.ι_ι_assoc,
      Category.assoc]
    change stdSimplex.δ i ≫ SSet.yonedaEquiv.symm c.simplex = SSet.yonedaEquiv.symm x ≫ A.ι
    rw [stdSimplex.δ_comp_yonedaEquiv_symm,e]
    exact (SSet.yonedaEquiv_symm_comp x A.ι)
  change k ≫ q = g at hq
  unfold tip shell
  rw [← Category.assoc,← Category.assoc,Category.assoc (boundary.ι i),l,Category.assoc,hq,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]

open MotMappingCore Mot.MappingCore Opposite
variable {g : (base.{v} n).toSSet ⟶ Categories.{v}}
lemma endValue (q : Stage (base n) 1) (hq : keeps (base n) g q)
    (c : Cell (base n).ι 1)
    (ht : c.simplex.2.1 = stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 3)))
    (i : Fin 2) (d : Fin 3) (M : SymmetricMonoidal.{v})
    (s : sides n ⟶ (base n).toSSet)
    (hs : s ≫ (base n).ι = side n d)
    (hm : (arities ◁ atEnd 1 Δ[n]) ≫ s ≫ g = fst arities Δ[n] ≫ M.val)
    (h : (SimplexCategory.δ (0 : Fin 3)).toOrderHom ((SimplexCategory.δ i).toOrderHom 0) =
      (SimplexCategory.δ d).toOrderHom 1) :
    underlying (tip (shell (base n) q c) i) =
      value M.val (c.simplex.1.obj ((SimplexCategory.δ i).toOrderHom 0)).size := by
  let r := c.simplex.1
  let y : Vertex (arities ⊗ (Δ[n] : SSet.{v+1})) :=
    (nerveEquiv.symm (r.obj ((SimplexCategory.δ i).toOrderHom 0)), Δ[n].δ i c.simplex.2.2)
  let x := ((arities ◁ atEnd 1 Δ[n]) ≫ s).app _ y
  have w : (whole n).δ i c.simplex = x.val := by
    change _ = ((arities ◁ atEnd 1 Δ[n]) ≫ s ≫ (base n).ι).app _ y
    rw [hs]
    apply Prod.ext
    · exact ComposableArrows.ext₀ rfl
    apply Prod.ext
    · change Δ[2].δ i c.simplex.2.1 = _
      rw [ht]
      apply stdSimplex.ext
      intro j
      rw [Subsingleton.elim (α := Fin 1) j 0]
      exact h
    · rfl
  rw [onBase _ q hq c i x w]
  exact congrArg underlying (ConcreteCategory.congr_hom (NatTrans.congr_app hm _) y)

def label (c : Cell (base.{v} n).ι 1) :
    Fin (c.simplex.1.obj 0).size → Option (Fin (c.simplex.1.obj 1).size) :=
  c.simplex.1.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))

theorem fillEdge (j : Vertex (strong F G)) (b : Δ[n] ⟶ strong F E)
    (a : wall n ⟶ Categories.{v})
    (hg : ∀ i, includePiece n i ≫ g = values a (Initial.left j n) (right b) i)
    (q : Stage (base n) 1) (hq : keeps (base n) g q)
    (c : Cell (base n).ι 1)
    (ht : c.simplex.2.1 = stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 3)))
    (p : value G.val (c.simplex.1.obj 0).size ⟶ value E.val (c.simplex.1.obj 1).size) :
    ∃ z : Δ[1] ⟶ Categories.{v}, ∂Δ[1].ι ≫ z = shell (base n) q c ∧
      Monoidal.Realizes (SSet.yonedaEquiv z) p := by
  refine realize _ ?_ ?_ p
  · apply endValue q hq c ht 1 2 G (includePiece n .left) rfl _ (by decide)
    erw [hg .left]
    change _ ≫ Initial.left j n = _
    rw [left_eq]
    exact (prismEquiv Δ[n] F.val G.val (SSet.const j)).property.2
  · apply endValue q hq c ht 0 1 E (includePiece n .right) rfl _ (by decide)
    erw [hg .right]
    exact (prismEquiv Δ[n] F.val E.val b).property.2

theorem modelEdge (j : Vertex (strong F G)) (b : Δ[n] ⟶ strong F E)
    (a : wall n ⟶ Categories.{v})
    (hg : ∀ i, includePiece n i ≫ g = values a (Initial.left j n) (right b) i)
    (q : Stage (base n) 1) (hq : keeps (base n) g q)
    (c : Cell (base n).ι 1)
    (ht : c.simplex.2.1 = stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 3)))
    (p : value G.val 1 ⟶ value E.val 1) :
    ∃ z : Δ[1] ⟶ Categories.{v}, ∂Δ[1].ι ≫ z = shell (base n) q c ∧
      Monoidal.Realizes (SSet.yonedaEquiv z) (Unary.extensionModel (G := G) E p (label c)) :=
  fillEdge j b a hg q hq c ht _
end GeoVolumeTwo.MotDay.Restriction.First

namespace GeoVolumeTwo.MotDay.Restriction.First
open Mot Mot.Day Initial Assembly FlagAction Boundary SSet SSet.relativeCellComplexOfMono
variable {F G E : SymmetricMonoidal.{v}} {f : value F.val 1 ⟶ value G.val 1}
  {j : Vertex (strong F G)} {b : Vertex (strong F E)}
  {p : value G.val 1 ⟶ value E.val 1}

def Edges (p : value G.val 1 ⟶ value E.val 1) (Q : Rule (base.{v} 0)) : Prop :=
  ∀ c : Cell (base 0).ι 1, ∀ X,
    Q 1 c X ↔ Monoidal.Realizes X (Unary.extensionModel (G := G) E p (label c))

lemma unary {Q : Rule (base.{v} 0)} (w : Edges (G := G) (E := E) p Q)
    (hp : Relations.Preserves.{v,u}
      (Unary.extensionModel (G := G) E p (some : Fin 1 → Option (Fin 1)))) :
    UnaryRule.{u,v} G E Q := by
  intro _ t c hc X hX
  have eq : c = cell t := by
    apply Cell.ext
    exact SSet.yonedaEquiv.symm.injective (hc.trans (cell_map t).symm)
  subst c
  exact ⟨_,(w _ X).mp hX,hp⟩

def Higher (g : (base.{v} 0).toSSet ⟶ Categories.{v}) (Q : Rule (base 0)) : Prop :=
  ∀ d (q : Stage (base 0) (d+2)), keeps (base 0) g q →
    Valid (base 0) Q (d+2) q → ∀ c : Cell (base 0).ι (d+2),
    ∀ X Y (r : Pair (n := ⦋d+2⦌) (pivot d) X Y),
      OnHorn (shell (base 0) q c) (pivot d) X →
      OnFace (shell (base 0) q c) (pivot d) Y →
      ∃ (l : Long X) (el : Extends r l), Q (d+2) c (updated r l el)
end GeoVolumeTwo.MotDay.Restriction.First
namespace GeoVolumeTwo.MotDay.Restriction.Second
open Mot Mot.Day MotCategories.Arrows SSet MotMappingCore.Pointwise
variable {A B C : SSet.{v}}

lemma canonical (a : Categories.{v} _⦋1⦌) (f : A ⟶ B) [A.Quasicategory] [B.Quasicategory]
    (h : Monoidal.Realizes a f) :
    a = MotCategories.Arrows.arrow (A := ⟨A,inferInstance⟩) (B := ⟨B,inferInstance⟩) f := by
  obtain ⟨s,t,rfl⟩ := h
  subst A B
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact normal a

abbrev Shell := (∂Δ[2] : SSet) ⟶ Categories.{v}
def side (H : Shell.{v}) (i : Fin 3) := SSet.yonedaEquiv (boundary.ι i ≫ H)
def Fills (H : Shell.{v}) := ∃ z : Δ[2] ⟶ Categories.{v}, ∂Δ[2].ι ≫ z = H

lemma ofComparison (H : Shell.{v}) [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C}
    (hf : Monoidal.Realizes (side H 2) f) (hg : Monoidal.Realizes (side H 0) g)
    (hh : Monoidal.Realizes (side H 1) h) (w : NaturallyEquivalent h (f ≫ g)) :
    Fills H := by
  have : Categories.{v}.Quasicategory := MotCategoriesQuasi.quasi
  obtain ⟨t⟩ := triangle _ _ _ (edge_comp (A := ⟨A,inferInstance⟩)
    (B := ⟨B,inferInstance⟩) (D := ⟨C,inferInstance⟩) f g w)
  refine ⟨SSet.yonedaEquiv.symm t.simplex,?_⟩
  apply boundary.hom_ext
  intro i
  rw [boundary.ι_ι_assoc,stdSimplex.δ_comp_yonedaEquiv_symm]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  fin_cases i
  · exact t.d₀.trans (canonical _ _ hg).symm
  · exact t.d₁.trans (canonical _ _ hh).symm
  · exact t.d₂.trans (canonical _ _ hf).symm

open Transitions
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
    {b : Vertex (strong F E)} {f : value F.val 1 ⟶ value G.val 1}
    {p : value G.val 1 ⟶ value E.val 1} {n k l : ℕ}

local notation "M" => Unary.extensionModel (G := G) E p

theorem fillCases (m : Unary.Models.{u,v} j f b p)
    (φ : Fin n → Option (Fin k)) (ψ : Fin k → Option (Fin l)) (H : Shell.{v}) :
    (Monoidal.Realizes (side H 2) (move G.val φ) →
      Monoidal.Realizes (side H 0) (M ψ) →
      Monoidal.Realizes (side H 1) (M (fun i => (φ i).bind ψ)) → Fills H) ∧
    (Monoidal.Realizes (side H 2) (M φ) →
      Monoidal.Realizes (side H 0) (move E.val ψ) →
      Monoidal.Realizes (side H 1) (M (fun i => (φ i).bind ψ)) → Fills H) ∧
    (side H 2 = diagonal (F := F) (G := G) j φ →
      Monoidal.Realizes (side H 0) (M ψ) →
      side H 1 = diagonal (F := F) (G := E) b (fun i => (φ i).bind ψ) → Fills H) := by
  have := valueQuasi G n
  have := valueQuasi G k
  have := valueQuasi E k
  have := valueQuasi E l
  have := valueQuasi F n
  obtain ⟨u,w,z⟩ := m.2.2.2.2.2.1 φ ψ
  refine ⟨fun a d e => ofComparison H a d e u, fun a d e => ofComparison H a d e w,?_⟩
  intro a d e
  obtain ⟨r,hr⟩ := diagonalExists (F := F) (G := G) j φ
  obtain ⟨s,hs⟩ := diagonalExists (F := F) (G := E) b (fun i => (φ i).bind ψ)
  exact ofComparison H (a.symm ▸ hr : Monoidal.Realizes (side H 2) r) d
    (e.symm ▸ hs : Monoidal.Realizes (side H 1) s) (z _ _ hr hs)
end GeoVolumeTwo.MotDay.Restriction.Second

namespace GeoVolumeTwo.MotDay.Restriction.Second
open Mot Mot.Day Assembly Initial SSet SSet.relativeCellComplexOfMono
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
    {b : Vertex (strong F E)} {f : value F.val 1 ⟶ value G.val 1}
    {p : value G.val 1 ⟶ value E.val 1}
    {g : (base.{v} 0).toSSet ⟶ Categories.{v}} {Q : Rule (base.{v} 0)}
    {q : Stage (base.{v} 0) 2}

abbrev Sk := (skeletonOfMono (base.{v} 0).ι 2).toSSet
abbrev incl := (skeletonOfMono (base.{v} 0).ι 2).ι

def liftSide (c : Cell (base.{v} 0).ι 2) (i : Fin 3) : Δ[1] ⟶ Sk.{v} :=
  boundary.ι i ≫ c.ιSigmaBoundary ≫ t (base 0).ι 2

lemma liftSide_val (c : Cell (base.{v} 0).ι 2) (i : Fin 3) :
    liftSide c i ≫ incl = SSet.yonedaEquiv.symm ((whole 0).δ i c.simplex) := by
  unfold liftSide incl
  rw [Category.assoc,Category.assoc,c.ι_t_ι_eq_ι_l_b_ι,c.ι_b_ι,boundary.ι_ι_assoc]
  exact stdSimplex.δ_comp_yonedaEquiv_symm _ _

lemma evalSide (q : Stage (base.{v} 0) 2) (c : Cell (base 0).ι 2) (i : Fin 3) :
    side (shell _ q c) i = SSet.yonedaEquiv (liftSide c i ≫ q) := by
  simp only [side,shell,liftSide,Category.assoc]

lemma known (hq : keeps (base 0) g q) (c : Cell (base 0).ι 2) (i : Fin 3)
    (z : (base 0).toSSet _⦋1⦌) (e : (whole 0).δ i c.simplex = z.val) :
    side (shell _ q c) i = g.app _ z := by
  let k := (relativeCellComplexOfMono (base 0).ι).isoBot.inv ≫
    Subcomplex.homOfLE ((skeletonOfMono (base 0).ι).monotone (Nat.zero_le 2))
  have l : liftSide c i = SSet.yonedaEquiv.symm z ≫ k := by
    apply (cancel_mono incl).mp
    rw [liftSide_val,e,Category.assoc]
    exact SSet.yonedaEquiv_symm_comp z (base 0).ι
  change k ≫ q = g at hq
  rw [evalSide,l,Category.assoc,hq,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]

abbrev faceEdge (c : Cell (base.{v} 0).ι 2) (i : Fin 3) :=
  (whole 0).δ i c.simplex

def arrowAt (x : (whole.{v} 0) _⦋1⦌) :
    Fin (x.1.obj 0).size → Option (Fin (x.1.obj 1).size) :=
  x.1.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))

def Times (x : (whole.{v} 0) _⦋1⦌) (a b : Fin 3) : Prop :=
  stdSimplex.asOrderHom x.2.1 0 = a ∧ stdSimplex.asOrderHom x.2.1 1 = b

lemma outside (x : (whole.{v} 0) _⦋1⦌) (h : Times x 1 2) :
    x ∉ (base 0).obj _ := by
  rintro ⟨i,y,rfl⟩
  cases i with
  | old =>
    change (wall 0) _⦋1⦌ at y
    exact y.2.2.property (fun j => ⟨0,Subsingleton.elim (α := Fin 1) _ _⟩)
  | left =>
    exact (by decide : ∀ i, (SimplexCategory.δ (2 : Fin 3)).toOrderHom i ≠ 2)
      (stdSimplex.asOrderHom y.2.1 1) h.2
  | right =>
    exact (by decide : ∀ i, (SimplexCategory.δ (1 : Fin 3)).toOrderHom i ≠ 1)
      (stdSimplex.asOrderHom y.2.1 0) h.1

lemma newEdge (w : First.Edges (G := G) (E := E) p Q) (vQ : Valid (base 0) Q 2 q)
    (c : Cell (base 0).ι 2) (i : Fin 3) (ht : Times (faceEdge c i) 1 2) :
    Monoidal.Realizes (side (shell _ q c) i)
      (Unary.extensionModel (G := G) E p (arrowAt (faceEdge c i))) := by
  have out := outside _ ht
  let d : Cell (base 0).ι 1 := {
    simplex := faceEdge c i
    notMem := by
      rintro ⟨y,hy⟩
      exact out (hy ▸ y.property : _)
    nonDegenerate := by
      rw [mem_nonDegenerate_iff_notMem_degenerate,degenerate_eq_iUnion_range_σ]
      intro h
      obtain ⟨i,y,hy⟩ := Set.mem_iUnion.mp h
      apply out
      rw [← hy]
      exact (base 0).map (SimplexCategory.σ i).op (no_vertex y) }
  rw [evalSide]
  exact (w d _).mp (vQ 1 d (by decide) _ (liftSide_val c i))

lemma nerveEdge (x : (whole.{v} 0) _⦋1⦌) :
    x.1 = (Transitions.arrowOf.{v} (arrowAt x)).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  change x.1.hom = 𝟙 _ ≫ x.1.hom ≫ 𝟙 _
  rw [Category.id_comp,Category.comp_id]

lemma readLeft (j : Vertex (strong F G)) (x : (whole.{v} 0) _⦋1⦌)
    (u : (Δ[1] : SSet.{v+1}) _⦋1⦌) :
    (Initial.left j 0).app _ (x.1,u,x.2.2) =
      (Transitions.prism (F := F) (G := G) j).app _ (x.1,u) := by
  rfl

def Prescribed (j : Vertex (strong F G)) (b : Vertex (strong F E))
    (g : (base 0).toSSet ⟶ Categories.{v}) :=
  ∃ a : wall 0 ⟶ Categories.{v}, ∀ i, includePiece 0 i ≫ g =
    values a (Initial.left j 0) (right (SSet.const (X := Δ[0]) b)) i

lemma readOld (hg : Prescribed j b g) (hq : keeps (base 0) g q)
    (c : Cell (base 0).ι 2) (i : Fin 3)
    (u : (Δ[1] : SSet.{v+1}) _⦋1⦌) :
    (let x := faceEdge c i
     ∀ d : Fin 3, Times x ((SimplexCategory.δ d).toOrderHom (stdSimplex.asOrderHom u 0))
       ((SimplexCategory.δ d).toOrderHom (stdSimplex.asOrderHom u 1)) →
      (d = 2 → side (shell _ q c) i =
        (Transitions.prism (F := F) (G := G) j).app _ (x.1,u)) ∧
      (d = 1 → side (shell _ q c) i =
        (Transitions.prism (F := F) (G := E) b).app _ (x.1,u))) := by
  obtain ⟨a,ha⟩ := hg
  intro x d h
  let y : (sides 0) _⦋1⦌ := (x.1,u,x.2.2)
  have eq : (whole 0).δ i c.simplex = (Initial.side 0 d).app _ y := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    apply stdSimplex.ext
    intro k
    fin_cases k
    · exact h.1
    · exact h.2
  constructor
  · rintro rfl
    rw [known hq c i ((includePiece 0 .left).app _ y) eq]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (ha .left) _) y).trans
      (readLeft j x u)
  · rintro rfl
    rw [known hq c i ((includePiece 0 .right).app _ y) eq]
    have e := (left_eq b 0).symm
    change (includePiece 0 .right ≫ g).app _ y = _
    rw [ha .right]
    change (right (SSet.const (X := Δ[0]) b)).app _ y = _
    rw [e]
    exact readLeft b x u

lemma oldEdges (hg : Prescribed j b g) (hq : keeps (base 0) g q)
    (c : Cell (base 0).ι 2) (i : Fin 3) :
    let x := faceEdge c i
    let H := side (shell _ q c) i
    (Times x 0 1 → H = Transitions.diagonal (F := F) (G := G) j (arrowAt x)) ∧
    (Times x 0 2 → H = Transitions.diagonal (F := F) (G := E) b (arrowAt x)) ∧
    (Times x 1 1 → Monoidal.Realizes H (Transitions.move G.val (arrowAt x))) ∧
    (Times x 2 2 → Monoidal.Realizes H (Transitions.move E.val (arrowAt x))) := by
  intro x H
  have r := readOld hg hq c i Transitions.intervalEdge
  have s := readOld hg hq c i (stdSimplex.const 1 1 _)
  have e := nerveEdge x
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · exact ((r 2 h).1 rfl).trans (congrArg (fun y => (Transitions.prism
      (F := F) (G := G) j).app _ (y,Transitions.intervalEdge)) e)
  · exact ((r 1 h).2 rfl).trans (congrArg (fun y => (Transitions.prism
      (F := F) (G := E) b).app _ (y,Transitions.intervalEdge)) e)
  · have a : H = G.val.app _ x.1 := ((s 2 h).1 rfl).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (Transitions.prismOne (F := F) (G := G) j) _) x.1)
    rw [a.trans (congrArg (fun y => G.val.app _ y) e)]
    exact Transitions.moveRealizes G.val (arrowAt x)
  · have a : H = E.val.app _ x.1 := ((s 1 h).2 rfl).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (Transitions.prismOne (F := F) (G := E) b) _) x.1)
    rw [a.trans (congrArg (fun y => E.val.app _ y) e)]
    exact Transitions.moveRealizes E.val (arrowAt x)

lemma timeCases (c : Cell (base.{v} 0).ι 2) :
    (Times (faceEdge c 2) 1 1 ∧ Times (faceEdge c 0) 1 2 ∧ Times (faceEdge c 1) 1 2) ∨
    (Times (faceEdge c 2) 1 2 ∧ Times (faceEdge c 0) 2 2 ∧ Times (faceEdge c 1) 1 2) ∨
    (Times (faceEdge c 2) 0 1 ∧ Times (faceEdge c 0) 1 2 ∧ Times (faceEdge c 1) 0 2) := by
  have aux : ∀ a b d : Fin 3, a ≤ b → b ≤ d →
      (a = 1 ∨ b = 1 ∨ d = 1) → (a = 2 ∨ b = 2 ∨ d = 2) →
      (a = 1 ∧ b = 1 ∧ d = 2) ∨ (a = 1 ∧ b = 2 ∧ d = 2) ∨
      (a = 0 ∧ b = 1 ∧ d = 2) := by intro a b d; omega
  obtain ⟨_,⟨i,hi⟩,⟨k,hk⟩⟩ := absent (z := c.simplex) (fun h => c.notMem ⟨⟨_,h⟩,rfl⟩)
  let t := stdSimplex.asOrderHom c.simplex.2.1
  have mem (i : Fin 3) : t 0 = t i ∨ t 1 = t i ∨ t 2 = t i := by
    fin_cases i <;> simp
  have a := mem i
  have b := mem k
  change t i = 1 at hi
  change t k = 2 at hk
  rw [hi] at a
  rw [hk] at b
  rcases aux _ _ _ (t.monotone (by decide : (0 : Fin 3) ≤ 1))
      (t.monotone (by decide : (1 : Fin 3) ≤ 2)) a b with
    ⟨r,s,u⟩ | ⟨r,s,u⟩ | ⟨r,s,u⟩
  · exact .inl ⟨⟨r,s⟩,⟨s,u⟩,r,u⟩
  · exact .inr (.inl ⟨⟨r,s⟩,⟨s,u⟩,r,u⟩)
  · exact .inr (.inr ⟨⟨r,s⟩,⟨s,u⟩,r,u⟩)

lemma composite (c : Cell (base.{v} 0).ι 2) :
    arrowAt (faceEdge c 1) =
      fun i => (arrowAt (faceEdge c 2) i).bind (arrowAt (faceEdge c 0)) := by
  exact c.simplex.1.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    (homOfLE (by decide : (1 : Fin 3) ≤ 2))

/-- Every relative two-cell admits a filler with its three actual edges. -/
theorem fill (m : Unary.Models.{u,v} j f b p)
    (hg : Prescribed j b g) (hq : keeps (base 0) g q)
    (w : First.Edges (G := G) (E := E) p Q) (vQ : Valid (base 0) Q 2 q)
    (c : Cell (base 0).ι 2) : Fills (shell _ q c) := by
  obtain ⟨left,right,both⟩ := fillCases m (arrowAt (faceEdge c 2))
    (arrowAt (faceEdge c 0)) (shell _ q c)
  have old := oldEdges hg hq c
  have fresh := newEdge w vQ c
  rcases timeCases c with ⟨a,d,e⟩ | ⟨a,d,e⟩ | ⟨a,d,e⟩
  · apply left ((old 2).2.2.1 a) (fresh 0 d)
    exact (composite c) ▸ fresh 1 e
  · apply right (fresh 2 a) ((old 0).2.2.2 d)
    exact (composite c) ▸ fresh 1 e
  · apply both ((old 2).1 a) (fresh 0 d)
    exact (composite c) ▸ (old 1).2.1 e

def edgeRule (G E : SymmetricMonoidal.{v}) (p : value G.val 1 ⟶ value E.val 1) :
    Rule (base.{v} 0)
  | 1, c, X => Monoidal.Realizes X (Unary.extensionModel (G := G) E p (First.label c))
  | _, _, _ => True

lemma step {d : ℕ} (s : Stage (base.{v} 0) d) (hs : keeps (base 0) g s)
    (v : Valid (base 0) Q d s)
    (l : ∀ c : Cell (base 0).ι d, ∃ z : Δ[d] ⟶ Categories.{v},
      ∂Δ[d].ι ≫ z = shell (base 0) s c ∧ Q d c (SSet.yonedaEquiv z)) :
    ∃ z : Stage (base 0) (d+1), keeps (base 0) g z ∧ Valid (base 0) Q (d+1) z := by
  obtain ⟨z,h,k⟩ := advance _ Q s v l
  rw [← h] at hs
  exact ⟨z,hs,k⟩

theorem twoSkeleton (m : Unary.Models.{u,v} j f b p) (hg : Prescribed j b g) :
    ∃ s : Stage (base 0) 3, keeps (base 0) g s ∧ Valid (base 0) (edgeRule G E p) 3 s := by
  let R := relativeCellComplexOfMono (base 0).ι
  let s := R.isoBot.hom ≫ g
  have hs : keeps (base 0) g s := by
    change R.isoBot.inv ≫ 𝟙 _ ≫ R.isoBot.hom ≫ g = g
    simp
  obtain ⟨t,ht,vt⟩ := step (Q := edgeRule G E p) s hs
    (fun e _ h => False.elim (Nat.not_lt_zero e h)) (fun c =>
      False.elim (c.notMem ⟨⟨c.simplex,no_vertex c.simplex⟩,rfl⟩))
  have edges : First.Edges (G := G) (E := E) p (edgeRule G E p) := fun _ _ => Iff.rfl
  have first : ∃ z : Stage (base 0) 2, keeps (base 0) g z ∧
      Valid (base 0) (edgeRule G E p) 2 z := by
    apply step t ht vt
    intro c
    obtain ⟨a,ha⟩ := hg
    exact First.modelEdge j _ a ha t ht c
      (edge_time _ (fun h => c.notMem ⟨⟨c.simplex,h⟩,rfl⟩)) p
  obtain ⟨z,hz,vz⟩ := first
  apply step z hz vz
  intro c
  obtain ⟨w,hw⟩ := fill m hg hz edges vz c
  exact ⟨w,hw,True.intro⟩

end GeoVolumeTwo.MotDay.Restriction.Second

namespace GeoVolumeTwo.MotDay.Restriction.Unary
open Mot Mot.Day
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {b : Vertex (strong F E)} {f : value F.val 1 ⟶ value G.val 1}
  {p : value G.val 1 ⟶ value E.val 1}

/-- The model on the identity of arity one is equivalent to the original
colimit-preserving unary extension. -/
lemma Models.preservesIdentity (w : Models.{u,v} j f b p) :
    Relations.Preserves.{v,u}
      (extensionModel (G := G) E p (some : Fin 1 → Option (Fin 1))) := by
  have : (value E.val 1).Quasicategory := Transitions.valueQuasi E 1
  exact Invariance.preservesNatural (Transitions.rev w.2.2.2.2.1) w.1

end GeoVolumeTwo.MotDay.Restriction.Unary

namespace GeoVolumeTwo.MotDay.Restriction.Second
open Mot Mot.Day Assembly Initial SSet SSet.relativeCellComplexOfMono
variable {F G E : SymmetricMonoidal.{v}}

/-- Simultaneous two-dimensional extension for the actual unary extension
functor. The chosen model also gives preservation on the unary probe. -/
theorem startTwo (j : Vertex (strong F G)) (f : value F.val 1 ⟶ value G.val 1)
    (hj : component (F := F) (G := G) j f) (hf : Yoneda.free.{u,v} f)
    (cg : Compatible.{u,v} G) (he : Presentable.{v,u} (value E.val 1))
    (ce : Compatible.{u,v} E)
    (hy : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      ∀ n, CategoricalEquivalence (Operations.restriction.{u,v} f D n))
    (b : Vertex (strong F E)) :
    ∃ (p : value G.val 1 ⟶ value E.val 1)
      (g : (base 0).toSSet ⟶ Categories.{v}) (s : Stage (base 0) 3),
      Unary.Models.{u,v} j f b p ∧ Prescribed j b g ∧ keeps (base 0) g s ∧
      Valid (base 0) (edgeRule G E p) 3 s ∧ UnaryRule.{u,v} G E (edgeRule G E p) := by
  obtain ⟨p,m⟩ := Unary.extensionModels (E := E) j f hj hf cg he ce hy b
  let a : wall 0 ⟶ Categories.{v} := fst _ _ ≫ F.val
  obtain ⟨g,hg⟩ := Initial.start j (SSet.const (X := Δ[0]) b) a
    (vacuous _ _) (vacuous _ _)
  have h : Prescribed j b g := ⟨a,hg⟩
  obtain ⟨s,k,r⟩ := twoSkeleton m h
  exact ⟨p,g,s,m,h,k,r,First.unary (G := G) (E := E) (p := p)
    (fun _ _ => Iff.rfl) m.preservesIdentity⟩

end GeoVolumeTwo.MotDay.Restriction.Second

namespace GeoVolumeTwo.MotDay.Restriction.Initial
open SSet Mot Mot.Day PrismData

def point : Vertex (Δ[0] : SSet.{v+1}) := SSet.yonedaEquiv (𝟙 _)

def atHorn : (Λ[2,0] : SSet) ⊗ arities.{v} ⟶ (base 0).toSSet where
  app m := ↾fun z => ⟨(z.2,z.1.val,(SSet.const (X := arities) point).app _ z.2),by
    by_contra h
    obtain ⟨_,h₁,h₂⟩ := absent h
    apply (mem_horn_iff _ _).mp z.1.property
    rw [Set.eq_univ_iff_forall]
    intro i
    fin_cases i
    · exact Or.inr rfl
    · exact Or.inl h₁
    · exact Or.inl h₂⟩
  naturality := by
    intro m l α
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    exact congrArg (fun t => (_,_,t)) (NatTrans.naturality_apply
      (SSet.const (X := arities) point) α z.2)

def flipPrism : whole.{v} 0 ⟶ Δ[2] ⊗ arities :=
  lift (snd _ _ ≫ fst _ _) (fst _ _)

def flipSide (i : Fin 3) (h : i ≠ 0) : sides.{v} 0 ⟶ (Λ[2,0] : SSet) ⊗ arities :=
  lift (snd _ _ ≫ fst _ _ ≫ horn.ι 0 i h) (fst _ _)

lemma flip_eq (i : Fin 3) (h : i ≠ 0) :
    side.{v} 0 i ≫ flipPrism = flipSide i h ≫ (Λ[2,0].ι ▷ arities) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨x,t,z⟩
  refine Prod.ext ?_ rfl
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (horn.ι_ι.{v+1} 0 i h) m) t).symm

lemma onSide (i : Fin 3) (h : i ≠ 0)
    (q : sides.{v} 0 ⟶ (base 0).toSSet) (hq : q ≫ (base 0).ι = side 0 i) :
    flipSide i h ≫ atHorn = q := by
  apply (cancel_mono (base 0).ι).mp
  rw [hq]
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨x,t,z⟩
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (horn.ι_ι 0 i h) m) t
  · apply stdSimplex.ext
    intro j
    exact Subsingleton.elim (α := Fin 1) _ _

variable {F G E : SymmetricMonoidal.{v}}

/-- Place the unique parameter in the last factor, so that applying
the two side equations gives the time-first maps used by the stages. -/
def toSide : Δ[1] ⊗ arities.{v} ⟶ sides 0 :=
  lift (snd _ _) (lift (fst _ _) (SSet.const point))

lemma readSide (j : Vertex (strong F G)) :
    toSide ≫ left j 0 = (β_ _ _).hom ≫ Transitions.prism (F := F) (G := G) j := rfl

theorem hornWithFaces (j : Vertex (strong F G)) (b : Vertex (strong F E)) :
    ∃ k : (Λ[2,0] : SSet) ⊗ arities ⟶ Categories.{v},
      (horn.ι 0 2 (by decide) ▷ arities) ≫ k =
        (β_ _ _).hom ≫ Transitions.prism (F := F) (G := G) j ∧
      (horn.ι 0 1 (by decide) ▷ arities) ≫ k =
        (β_ _ _).hom ≫ Transitions.prism (F := F) (G := E) b ∧
      ∀ s : Δ[2] ⊗ arities ⟶ Categories.{v}, (Λ[2,0].ι ▷ arities) ≫ s = k →
        restrictFace (flipPrism ≫ s) 2 = left j 0 ∧
        restrictFace (flipPrism ≫ s) 1 = right (SSet.const (X := Δ[0]) b) := by
  let a : wall 0 ⟶ Categories.{v} := fst _ _ ≫ F.val
  obtain ⟨g,hg⟩ := start j (SSet.const (X := Δ[0]) b) a (vacuous _ _) (vacuous _ _)
  let k := atHorn ≫ g
  have h₂ : flipSide 2 (by decide) ≫ k = left j 0 := by
    unfold k
    rw [← Category.assoc, onSide 2 _ (includePiece 0 .left) rfl]
    exact hg .left
  have h₁ : flipSide 1 (by decide) ≫ k = right (SSet.const (X := Δ[0]) b) := by
    unfold k
    rw [← Category.assoc, onSide 1 _ (includePiece 0 .right) rfl]
    exact hg .right
  refine ⟨k,?_,?_,fun s h => ?_⟩
  · exact (congrArg (toSide ≫ ·) h₂).trans (readSide j)
  · exact (congrArg (toSide ≫ ·) (h₁.trans (left_eq b 0).symm)).trans (readSide b)
  · change side 0 2 ≫ flipPrism ≫ s = _ ∧ side 0 1 ≫ flipPrism ≫ s = _
    constructor
    · rw [← Category.assoc,flip_eq 2 (by decide),Category.assoc,h,h₂]
    · rw [← Category.assoc,flip_eq 1 (by decide),Category.assoc,h,h₁]

theorem prescribedHorn (j : Vertex (strong F G)) (b : Vertex (strong F E)) :
    ∃ k : (Λ[2,0] : SSet) ⊗ arities ⟶ Categories.{v},
      ∀ s : Δ[2] ⊗ arities ⟶ Categories.{v}, (Λ[2,0].ι ▷ arities) ≫ s = k →
        restrictFace (flipPrism ≫ s) 2 = left j 0 ∧
        restrictFace (flipPrism ≫ s) 1 = right (SSet.const (X := Δ[0]) b) := by
  obtain ⟨k,_,_,h⟩ := hornWithFaces j b
  exact ⟨k,h⟩
end GeoVolumeTwo.MotDay.Restriction.Initial

namespace GeoVolumeTwo.MotDay.Restriction.Initial
open Mot Mot.Day SSet PrismData
def unaryLine : Δ[1] ⟶ Δ[2] ⊗ arities.{v} :=
  lift (stdSimplex.δ 0) (SSet.const one)
lemma probe_flip (t : Vertex (Δ[0] : SSet.{v+1})) (s : Δ[2] ⊗ arities ⟶ Categories.{v}) :
    probe t ≫ restrictFace (flipPrism ≫ s) 0 = unaryLine ≫ s := rfl

lemma unary_mem (m) (z : Δ[1].obj m) :
    (SSet.const (X := Δ[1]) one.{v}).app m z ∈ (arities.skeleton 2).obj m := by
  have h := arities.{v}.mem_skeleton one (n := 2) (by decide)
  exact (arities.skeleton 2).map (m.unop.const ⦋0⦌ 0).op h

def unaryStart : Δ[1] ⟶ Δ[2] ⊗ (arities.{v}.skeleton 2).toSSet :=
  lift (stdSimplex.δ 0) (Subcomplex.lift (SSet.const one) (by
    rintro m _ ⟨z,rfl⟩
    exact unary_mem m z))

lemma unary_kept (s : Δ[2] ⊗ arities ⟶ Categories.{v})
    (g : Δ[2] ⊗ (arities.skeleton 2).toSSet ⟶ Categories.{v})
    (h : (Δ[2] ◁ (arities.skeleton 2).ι) ≫ s = g)
    (t : Vertex (Δ[0] : SSet.{v+1})) :
    probe t ≫ restrictFace (flipPrism ≫ s) 0 = unaryStart ≫ g := by
  rw [← h]
  rfl
end GeoVolumeTwo.MotDay.Restriction.Initial

namespace GeoVolumeTwo.MotDay.Restriction.Second
open Mot Mot.Day Assembly Initial SSet SSet.relativeCellComplexOfMono
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
    {b : Vertex (strong F E)} {f : value F.val 1 ⟶ value G.val 1}
    {p : value G.val 1 ⟶ value E.val 1}
    {g : (base 0).toSSet ⟶ Categories.{v}}

lemma readBase (hg : Prescribed j b g) (z : (base 0).toSSet _⦋1⦌)
    (u : (Δ[1] : SSet.{v+1}) _⦋1⦌) :
    (let x := z.val
     ∀ d : Fin 3, Times x ((SimplexCategory.δ d).toOrderHom (stdSimplex.asOrderHom u 0))
       ((SimplexCategory.δ d).toOrderHom (stdSimplex.asOrderHom u 1)) →
      (d = 2 → g.app _ z =
        (Transitions.prism (F := F) (G := G) j).app _ (x.1,u)) ∧
      (d = 1 → g.app _ z =
        (Transitions.prism (F := F) (G := E) b).app _ (x.1,u))) := by
  obtain ⟨a,ha⟩ := hg
  intro x d h
  let y : (sides 0) _⦋1⦌ := (x.1,u,x.2.2)
  have eq : z.val = (Initial.side 0 d).app _ y := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    apply stdSimplex.ext
    intro k
    fin_cases k
    · exact h.1
    · exact h.2
  constructor
  · rintro rfl
    rw [show g.app _ z = g.app _ ((includePiece 0 .left).app _ y) from congrArg (g.app _) (Subtype.ext eq)]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (ha .left) _) y).trans
      (readLeft j x u)
  · rintro rfl
    rw [show g.app _ z = g.app _ ((includePiece 0 .right).app _ y) from congrArg (g.app _) (Subtype.ext eq)]
    have e := (left_eq b 0).symm
    change (includePiece 0 .right ≫ g).app _ y = _
    rw [ha .right]
    change (right (SSet.const (X := Δ[0]) b)).app _ y = _
    rw [e]
    exact readLeft b x u

/-- The prescribed domain satisfies the edge tests for the panel construction. -/
lemma baseLabel (hg : Prescribed j b g) (z : (base 0).toSSet _⦋1⦌) :
    Rows.Label j b p (z.val.2.1 0) (z.val.2.1 1) (arrowAt z.val) (g.app _ z) := by
  let x := z.val
  have r := readBase hg z Transitions.intervalEdge
  have s := readBase hg z (stdSimplex.const 1 1 _)
  have e := nerveEdge x
  refine ⟨fun ha hb => ?_,fun ha hb => ?_,fun ha hb => ?_,fun ha hb => False.elim (outside x ⟨ha,hb⟩ z.property),fun ha hb => ?_⟩
  · exact ((r 2 ⟨ha,hb⟩).1 rfl).trans (congrArg (fun y => (Transitions.prism
      (F := F) (G := G) j).app _ (y,Transitions.intervalEdge)) e)
  · exact ((r 1 ⟨ha,hb⟩).2 rfl).trans (congrArg (fun y => (Transitions.prism
      (F := F) (G := E) b).app _ (y,Transitions.intervalEdge)) e)
  · have a : g.app _ z = G.val.app _ x.1 := ((s 2 ⟨ha,hb⟩).1 rfl).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (Transitions.prismOne (F := F) (G := G) j) _) x.1)
    rw [a.trans (congrArg (fun y => G.val.app _ y) e)]
    exact Transitions.moveRealizes G.val (arrowAt x)
  · have a : g.app _ z = E.val.app _ x.1 := ((s 1 ⟨ha,hb⟩).2 rfl).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (Transitions.prismOne (F := F) (G := E) b) _) x.1)
    rw [a.trans (congrArg (fun y => E.val.app _ y) e)]
    exact Transitions.moveRealizes E.val (arrowAt x)
end GeoVolumeTwo.MotDay.Restriction.Second
namespace GeoVolumeTwo.MotDay.Restriction.Initial
open Mot Mot.Day SSet PrismData
variable {F G E : SymmetricMonoidal.{v}}
theorem labelledStart (j : Vertex (strong F G)) (b : Vertex (strong F E))
    (p : value G.val 1 ⟶ value E.val 1) :
    ∃ k : (Λ[2,0] : SSet) ⊗ arities ⟶ Categories.{v},
      Walk.Labels (Rows.diagramRule j b p) (Λ[2,0].ι ▷ arities) k ∧
      ∀ s : Δ[2] ⊗ arities ⟶ Categories.{v}, (Λ[2,0].ι ▷ arities) ≫ s = k →
        restrictFace (flipPrism ≫ s) 2 = left j 0 ∧
        restrictFace (flipPrism ≫ s) 1 = right (SSet.const (X := Δ[0]) b) := by
  obtain ⟨k,h₂,h₁,faces⟩ := hornWithFaces j b
  exact ⟨k,PanelStages.hornLabels p h₂ h₁,faces⟩
end GeoVolumeTwo.MotDay.Restriction.Initial

namespace GeoVolumeTwo.MotDay.Restriction.Rows
open SSet Mot Mot.Day Transitions PrismData
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {b : Vertex (strong F E)} {f : value F.val 1 ⟶ value G.val 1}
  {p : value G.val 1 ⟶ value E.val 1}
open Initial

lemma unaryLabel (w : Unary.Models.{u,v} j f b p)
    (s : Δ[2] ⊗ arities ⟶ Categories.{v})
    (hs : Walk.Labels (diagramRule j b p) (𝟙 _) s)
    (t : Vertex (Δ[0] : SSet.{v+1})) :
    ∃ g : value G.val 1 ⟶ value E.val 1,
      Monoidal.Realizes (SSet.yonedaEquiv (probe t ≫ restrictFace (flipPrism ≫ s) 0)) g ∧
      Relations.Preserves.{v,u} g := by
  rw [probe_flip,SSet.yonedaEquiv_comp]
  exact ⟨_,(hs (SSet.yonedaEquiv unaryLine)).2.2.2.1 rfl rfl,w.preservesIdentity⟩

end GeoVolumeTwo.MotDay.Restriction.Rows

namespace GeoVolumeTwo.MotDay.Restriction.Assembly
open Mot SSet CategoryTheory.Limits PanelStages Transitions

/-- The arity skeleta exhaust the nerve. Tensoring with the time simplex
or with its horn preserves this colimit. -/
theorem glueLayers {Y : SSet.{v+1}} (k : (Λ[2,0] : SSet) ⊗ base ⟶ Y)
    (s : ∀ d, Δ[2] ⊗ (layer d).toSSet ⟶ Y)
    (hornEq : ∀ d, (Λ[2,0].ι ▷ (layer d).toSSet) ≫ s d =
      ((Λ[2,0] : SSet) ◁ (layer d).ι) ≫ k)
    (stepEq : ∀ d, (Δ[2] ◁ step d) ≫ s (d+1) = s d) :
    ∃ a : Δ[2] ⊗ base ⟶ Y, (Λ[2,0].ι ▷ base) ≫ a = k ∧
      ∀ d, (Δ[2] ◁ (layer d).ι) ≫ a = s d := by
  have hm : Monotone layer.{v} := fun _ _ h => base.skeleton.monotone (Nat.succ_le_succ h)
  have ht : ⨆ d, layer.{v} d = ⊤ := by
    apply top_unique
    rw [← base.iSup_skeleton]
    exact iSup_le fun n => (base.skeleton.monotone (Nat.le_succ n)).trans (le_iSup layer n)
  let D := hm.functor ⋙ Subcomplex.toSSetFunctor
  let c : Cocone D :=
    { pt := base
      ι := { app := fun d => (layer d).ι
             naturality := fun _ _ _ => rfl } }
  let hc : IsColimit c :=
    IsColimit.ofIsoColimit (isColimitOfPreserves Subcomplex.toSSetFunctor
      (Preorder.colimitCoconeOfIsLUB hm.functor (pt := ⊤)
        (by rw [← ht]; apply isLUB_iSup)).isColimit)
      (Cocone.ext (Subcomplex.topIso _))
  have compat (d e : ℕ) (h : d ≤ e) : (Δ[2] ◁ D.map (homOfLE h)) ≫ s e = s d := by
    induction h with
    | refl => rfl
    | @step e h ih =>
      exact (congrArg ((Δ[2] ◁ D.map (homOfLE h)) ≫ ·) (stepEq e)).trans ih
  let q : Cocone (D ⋙ tensorLeft Δ[2]) :=
    { pt := Y
      ι := { app := s
             naturality := fun d e f => (compat d e (leOfHom f)).trans (Category.comp_id _).symm } }
  let hΔ := isColimitOfPreserves (tensorLeft (Δ[2] : SSet)) hc
  let a := hΔ.desc q
  have fac (d : ℕ) : (Δ[2] ◁ (layer d).ι) ≫ a = s d := hΔ.fac q d
  refine ⟨a,?_,fac⟩
  apply (isColimitOfPreserves (tensorLeft (Λ[2,0] : SSet)) hc).hom_ext
  intro d
  change ((Λ[2,0] : SSet) ◁ (layer d).ι) ≫ (Λ[2,0].ι ▷ base) ≫ a =
    ((Λ[2,0] : SSet) ◁ (layer d).ι) ≫ k
  rw [whisker_exchange_assoc, fac, hornEq]

end GeoVolumeTwo.MotDay.Restriction.Assembly

namespace GeoVolumeTwo.MotDay.Restriction
open Mot Mot.Day SSet PanelStages

/-- The unary probe factors through the vertex skeleton, even though
the probe itself is an edge in the product. -/
lemma Initial.probe_layer_zero (s : Δ[2] ⊗ arities ⟶ Categories.{v})
    (g : Δ[2] ⊗ (layer 0).toSSet ⟶ Categories.{v})
    (h : (Δ[2] ◁ (layer 0).ι) ≫ s = g) (t : Vertex (Δ[0] : SSet.{v+1})) :
    Initial.probe t ≫ restrictFace (Initial.flipPrism ≫ s) 0 = unary ≫ g := by
  rw [Initial.probe_flip, ← h]
  rfl

/-- Assemble the compatible stages without changing either prescribed
side or the model of the unary operation. -/
theorem vertexPrism : Expected.vertexPrism.{u,v} := by
  intro X hX small F e he y rep ff dense G q j f hq hj comm colimG cg free multi E he' ce x
  obtain ⟨p,w⟩ := Unary.extensionModels (E := E) j f hj free cg he' ce multi x
  obtain ⟨k,h₂,h₁,faces⟩ := Initial.hornWithFaces j x
  obtain ⟨s,hornEq,stepEq,model⟩ :=
    panelStages.{u,v} X small F e he y rep ff dense G q j f hq hj comm colimG cg free multi
      E he' ce x p w k h₂ h₁
  obtain ⟨a,ha,fac⟩ := Assembly.glueLayers k s hornEq stepEq
  obtain ⟨leftFace,rightFace⟩ := faces a ha
  refine ⟨Initial.flipPrism ≫ a, leftFace, rightFace, fun t => ?_⟩
  rw [Initial.probe_layer_zero a (s 0) (fac 0) t]
  exact ⟨_,model,w.preservesIdentity⟩

end GeoVolumeTwo.MotDay.Restriction
