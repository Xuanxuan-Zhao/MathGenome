import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SpaceCofibers_ConeGeometry
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.RelativeDiskHomotopy

noncomputable section

open scoped unitInterval Topology.Homotopy
open JointGeometry.Spectra.Specs
open JointGeometry.SpaceCofibers.Specs
open KTheoryFoundations.TopologyModelSpec (HomotopyFiber fiberBasepoint piSuccMap)
open Set

universe u

namespace JointGeometry.RelativeExcision.Specs

def pointedMap {A X : BasedSpace.{u}} (j : BasedMap A X) :
    KTheoryFoundations.TopologyModelSpec.BasedMap A.point X.point :=
  ⟨j.hom, j.point_eq⟩

def fiber {A X : BasedSpace.{u}} (j : BasedMap A X) : BasedSpace.{u} :=
  based (HomotopyFiber j.hom X.point) (fiberBasepoint (pointedMap j))

/-- Relative homotopy in degree `n + 2`, for the based inclusion of a pair. -/
abbrev relativePi {A X : BasedSpace.{u}} (j : BasedMap A X) (n : ℕ) :=
  HomotopyGroup.Pi (n + 1) (fiber j) (fiber j).point

/-- Connectedness in degree zero includes path connectedness. -/
def ConnectedThrough (X : BasedSpace.{u}) (c : ℕ) : Prop :=
  PathConnectedSpace X ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ c → Subsingleton (HomotopyGroup.Pi i X X.point)

/-- An inclusion is `r`-connected if its homotopy fibers are `(r-1)`-connected.
The second condition supplies the components and low-dimensional information
at the distinguished component, and the first ensures that it is the whole target. -/
def PairConnectedThrough {A X : BasedSpace.{u}} (j : BasedMap A X) (r : ℕ) : Prop :=
  PathConnectedSpace X ∧ (0 < r → ConnectedThrough (fiber j) (r - 1))

/-- Collapse the free face of a relative cube by postcomposing with `q`. -/
def collapseLoop {A X Y : BasedSpace.{u}} (j : BasedMap A X) (q : BasedMap X Y)
    (hq : ∀ a, q (j a) = Y.point) {n : ℕ} (g : CubicalLoop n (fiber j)) :
    CubicalLoop (n + 1) Y := by
  refine ⟨⟨fun v => q ((g (Fin.init v)).val.2 (v (Fin.last n))), ?_⟩, ?_⟩
  · have h : Continuous (fun v : Fin (n + 1) → I => (g (Fin.init v)).val.2) :=
      continuous_snd.comp (continuous_subtype_val.comp (g.val.continuous.comp (continuous_init n)))
    exact q.hom.continuous.comp (continuous_eval.comp (h.prodMk (continuous_apply _)))
  · rintro v ⟨i, hi⟩
    change q ((g (Fin.init v)).val.2 (v (Fin.last n))) = Y.point
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · rw [GenLoop.boundary g _ ⟨k, hi⟩]
      exact q.point_eq
    · rcases hi with h | h
      · rw [h, (g (Fin.init v)).property.1]
        exact hq _
      · rw [h, (g (Fin.init v)).property.2]
        exact q.point_eq

@[simp] theorem collapseLoop_apply {A X Y : BasedSpace.{u}} (j : BasedMap A X)
    (q : BasedMap X Y) (hq : ∀ a, q (j a) = Y.point) {n : ℕ}
    (g : CubicalLoop n (fiber j)) (v : Fin (n + 1) → I) :
    collapseLoop j q hq g v = q ((g (Fin.init v)).val.2 (v (Fin.last n))) := rfl

theorem collapseLoop_homotopic {A X Y : BasedSpace.{u}} (j : BasedMap A X)
    (q : BasedMap X Y) (hq : ∀ a, q (j a) = Y.point) {n : ℕ}
    {g h : CubicalLoop n (fiber j)} (hh : GenLoop.Homotopic g h) :
    GenLoop.Homotopic (collapseLoop j q hq g) (collapseLoop j q hq h) := by
  obtain ⟨H⟩ := hh
  let F : C(I × (Fin (n + 1) → I), Y) :=
    ⟨fun p => q ((H (p.1, Fin.init p.2)).val.2 (p.2 (Fin.last n))), by
      have hc : Continuous (fun p : I × (Fin (n + 1) → I) =>
          (H (p.1, Fin.init p.2)).val.2) :=
        continuous_snd.comp (continuous_subtype_val.comp (H.toContinuousMap.continuous.comp
          (continuous_fst.prodMk ((continuous_init n).comp continuous_snd))))
      exact q.hom.continuous.comp (continuous_eval.comp
        (hc.prodMk ((continuous_apply _).comp continuous_snd)))⟩
  refine ⟨⟨⟨F, ?_, ?_⟩, ?_⟩⟩
  · intro v
    change q ((H (0, Fin.init v)).val.2 (v (Fin.last n))) = _
    rw [H.apply_zero]
    rfl
  · intro v
    change q ((H (1, Fin.init v)).val.2 (v (Fin.last n))) = _
    rw [H.apply_one]
    rfl
  · rintro t v ⟨i, hi⟩
    change q ((H (t, Fin.init v)).val.2 (v (Fin.last n))) = (collapseLoop j q hq g) v
    rw [GenLoop.boundary _ v ⟨i, hi⟩]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · have hh' : H (t, Fin.init v) = (fiber j).point :=
        (H.prop' t (Fin.init v) ⟨k, hi⟩).trans (GenLoop.boundary g _ ⟨k, hi⟩)
      rw [hh']
      exact q.point_eq
    · rcases hi with h | h
      · rw [h, (H (t, Fin.init v)).property.1]
        exact hq _
      · rw [h, (H (t, Fin.init v)).property.2]
        exact q.point_eq

def collapsePi {A X Y : BasedSpace.{u}} (j : BasedMap A X) (q : BasedMap X Y)
    (hq : ∀ a, q (j a) = Y.point) (n : ℕ) :
    relativePi j n →* HomotopyGroup.Pi ((n + 1) + 1) Y Y.point where
  toFun := Quotient.map (collapseLoop j q hq) (fun _ _ h => collapseLoop_homotopic j q hq h)
  map_one' := by
    rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ (fun _ => q.point_eq)
  map_mul' := by
    intro x y
    refine Quotient.inductionOn₂ x y (fun a b => ?_)
    have he (i : Fin (n + 1)) :
        collapseLoop j q hq (GenLoop.transAt i b a) =
          GenLoop.transAt i.castSucc (collapseLoop j q hq b) (collapseLoop j q hq a) := by
      apply GenLoop.ext
      intro v
      by_cases hv : (v i.castSucc : ℝ) ≤ (2 : ℝ)⁻¹ <;>
        simp [GenLoop.transAt, GenLoop.copy, Fin.init_update_castSucc, Fin.init, hv,
          Ne.symm (Fin.castSucc_ne_last i)]
    let A' := relativePi j n
    let B' := HomotopyGroup.Pi ((n + 1) + 1) Y Y.point
    let k : A' → B' := Quotient.map (collapseLoop j q hq)
      (fun _ _ h => collapseLoop_homotopic j q hq h)
    let i : Fin (n + 1) := 0
    let qa : A' := ⟦a⟧
    let qb : A' := ⟦b⟧
    have hm : qa * qb = ⟦GenLoop.transAt i b a⟧ := HomotopyGroup.mul_spec
    have hmap : k ⟦GenLoop.transAt i b a⟧ =
        (⟦GenLoop.transAt i.castSucc (collapseLoop j q hq b) (collapseLoop j q hq a)⟧ : B') :=
      congrArg Quotient.mk' (he i)
    have hmul : k qa * k qb =
        (⟦GenLoop.transAt i.castSucc (collapseLoop j q hq b) (collapseLoop j q hq a)⟧ : B') :=
      HomotopyGroup.mul_spec (p := collapseLoop j q hq a) (q := collapseLoop j q hq b)
    exact (congrArg k hm).trans (hmap.trans hmul.symm)

theorem quotientMap_on_subspace {X : BasedCW.{u}} (A : BasedPair X) (a : subspace A) :
    quotientMap A (inclusion A a) = (quotient A).point :=
  Quotient.sound (Or.inr ⟨a.property, A.point_mem⟩)

def quotientPi {X : BasedCW.{u}} (A : BasedPair X) (n : ℕ) :=
  collapsePi (inclusion A) (quotientMap A) (quotientMap_on_subspace A) n

def suspendedQuotientPi {X : BasedCW.{u}} (A : BasedPair X) (k n : ℕ) :=
  collapsePi (iteratedSuspMap (inclusion A) k) (iteratedSuspMap (quotientMap A) k)
    (by
      induction k with
      | zero => exact quotientMap_on_subspace A
      | succ k ih =>
        intro x
        change suspMap (iteratedSuspMap (quotientMap A) k)
          (suspMap (iteratedSuspMap (inclusion A) k) x) = _
        refine Quot.inductionOn x ?_
        rintro ⟨t, a⟩
        change suspMk _ t (iteratedSuspMap (quotientMap A) k
          (iteratedSuspMap (inclusion A) k a)) = _
        exact suspMk_eq_point (Or.inr (Or.inr (ih a)))) n

/-- Suspension in each positive degree, including the fundamental group. -/
def suspendPositive (X : BasedSpace.{u}) (n : ℕ) :
    HomotopyGroup.Pi (n + 1) X X.point →
      HomotopyGroup.Pi ((n + 1) + 1) (suspension X) (suspension X).point :=
  Quotient.map suspendLoop (fun _ _ h => suspendLoop_homotopic h)

namespace Expected

def relativeExcision : Prop :=
  ∀ {X : BasedCW.{u}} (A : BasedPair X) (r s : ℕ),
    2 ≤ r → 2 ≤ s → PairConnectedThrough (inclusion A) r →
    ConnectedThrough (subspace A) (s - 1) →
    (∀ n : ℕ, n + 2 < r + s → Function.Bijective (quotientPi A n)) ∧
    (∀ n : ℕ, n + 2 = r + s → Function.Surjective (quotientPi A n))

def suspendedRelativeExcision : Prop :=
  ∀ {X : BasedCW.{u}} (A : BasedPair X) (r s k : ℕ),
    2 ≤ r → 2 ≤ s → PairConnectedThrough (inclusion A) r →
    ConnectedThrough (subspace A) (s - 1) →
    PairConnectedThrough (iteratedSuspMap (inclusion A) k) (r + k) ∧
    ConnectedThrough (iteratedSuspension (subspace A) k) (s - 1 + k) ∧
    (∀ n : ℕ, n + 2 < r + s + 2*k → Function.Bijective (suspendedQuotientPi A k n)) ∧
    (∀ n : ℕ, n + 2 = r + s + 2*k → Function.Surjective (suspendedQuotientPi A k n))

def highSuspensionRelativeExcision : Prop :=
  ∀ {X : BasedCW.{u}} (A : BasedPair X) (k : ℕ), 3 ≤ k →
    PairConnectedThrough (iteratedSuspMap (inclusion A) k) (k - 1) ∧
    ConnectedThrough (iteratedSuspension (subspace A) k) (k - 1) ∧
    (∀ n : ℕ, n + 2 < 2*k - 1 → Function.Bijective (suspendedQuotientPi A k n)) ∧
    (∀ n : ℕ, n + 2 = 2*k - 1 → Function.Surjective (suspendedQuotientPi A k n))

def suspensionRange : Prop :=
  ∀ (X : BasedCW.{u}) (c : ℕ), ConnectedThrough X.toBasedSpace c →
    (∀ n : ℕ, n + 1 ≤ 2*c → Function.Bijective (suspendPositive X.toBasedSpace n)) ∧
    (∀ n : ℕ, n + 1 = 2*c + 1 → Function.Surjective (suspendPositive X.toBasedSpace n))

end Expected
end JointGeometry.RelativeExcision.Specs
