import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayRimTransport

open CategoryTheory MonoidalCategory SSet Opposite
open scoped Simplicial
noncomputable section
universe v

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages.Expected
open Mot Mot.Day Mot.SmallCategories Active RimTransport

abbrev Diagram (n : SimplexCategory) := CoherentSimplex SSet.Quasicategory.{v} true n

open Classical in
/-- Simultaneous extraction on the full cubes. All auxiliary maps are
specified simplexwise, so the same choices enter the restriction equations. -/
def flagPaths : Prop :=
  ∃ (H : ∀ (n : SimplexCategory) (a i j : Index n), a ≤ i → i < j →
        (Core.flags.{v} i j ⊗ Δ[1] ⟶ Core.flags a j))
    (R : ∀ (n l : SimplexCategory) (α : n ⟶ l) (i j : Index n),
        Core.flags.{v} i j ⟶ Core.flags (α.toOrderHom i) (α.toOrderHom j))
    (S : ∀ (n : SimplexCategory) (i : Index n), i < Fin.last n.len →
        (Core.flags.{v} 0 (Fin.last n.len) ⟶ Core.flags i (Fin.last n.len) ⊗ Δ[1]))
    (A : ∀ (n : SimplexCategory) (X : Diagram.{v} n) (i j : Index n),
        Core.flags i j ⟶ space (X.ob i).val (X.ob j).val)
    (F : ∀ (n : SimplexCategory) (X : Diagram.{v} n) (a i : Index n), a ≤ i →
        ((X.ob a).val ⟶ (X.ob i).val))
    (C : ∀ (n : SimplexCategory) (X : Diagram.{v} n) (a i j : Index n) (p : a ≤ i),
        i < j → Comparison (pull (X.ob j).val (F n X a i p)) (Core.flags i j)),
  (∀ n a i j p h (m : SimplexCategory) (z : (Core.flags.{v} i j ⊗ Δ[1]).obj (op m)) t,
    ((H n a i j p h).app _ z).down.val t =
      {a} ∪ {k | k ∈ z.1.down.val t ∧ (k ≠ i ∨ stdSimplex.asOrderHom z.2 t = 1)}) ∧
  (∀ n l α i j (m : SimplexCategory) (z : (Core.flags.{v} i j).obj (op m)),
    ((R n l α i j).app _ z).down.val = imageFlag α z.down.val) ∧
  (∀ (n : SimplexCategory) i h (m : SimplexCategory)
      (z : (Core.flags.{v} 0 (Fin.last n.len)).obj (op m)) t,
    ((S n i h).app _ z).1.down.val t = insert i (z.down.val t ∩ Set.Ici i) ∧
    stdSimplex.asOrderHom ((S n i h).app _ z).2 t = if i ∈ z.down.val t then 1 else 0) ∧
  (∀ n X i j m (s : Flag n m) (w : Admissible i j s),
    Core.action (A n X i j) w = X.act i j m s w) ∧
  (∀ n (X : Diagram.{v} n) a i p (m : SimplexCategory) (y : (X.ob a).val.obj (op m)),
    ∃ w : Admissible a i (fun _ : Index m => {a,i}),
      (F n X a i p).app _ y = run (X.act a i m _ w) y) ∧
  (∀ n X a i j p h,
    (C n X a i j p h).d = A n X i j ∧
    (C n X a i j p h).K = H n a i j p h ≫ A n X a j ∧
    (C n X a i j p h).b = ι₀ ≫ (C n X a i j p h).K) ∧
  (∀ (n l : SimplexCategory) (α : n ⟶ l) (a i j : Index n) (p : a ≤ i) (h : i < j) (hj : α.toOrderHom i < α.toOrderHom j),
    (∀ k, i ≤ k → k ≤ j → α.toOrderHom k = α.toOrderHom i → k = i) →
    H n a i j p h ≫ R n l α a j =
      (R n l α i j ▷ Δ[1]) ≫ H l (α.toOrderHom a) _ _ (α.toOrderHom.monotone p) hj ∧
    ∀ X : Diagram.{v} l, (C n (X.restrict α) a i j p h).K =
      (R n l α i j ▷ Δ[1]) ≫ (C l X (α.toOrderHom a) _ _ (α.toOrderHom.monotone p) hj).K) ∧
  (∀ n (i : Index n) (h : i < Fin.last n.len), i.val = 1 →
    H n 0 i _ (Fin.zero_le i) h ≫ S n i h = 𝟙 _)

end GeoVolumeTwo.MotDay.Restriction.PanelStages.Expected
