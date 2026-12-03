import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.AbsoluteKOne
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.GroupTheory.Commutator.Finite

/-! Coordinate projections for the first K-group of a finite product of rings. -/

noncomputable section

universe u v

namespace KTheoryFoundations

open scoped DirectSum

variable {ι : Type u} (R : ι → Type v) [∀ j, Ring (R j)]

private def matrixProductEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) (∀ j, R j) ≃+* (∀ j, Matrix (Fin n) (Fin n) (R j)) where
  toFun A j := (Pi.evalRingHom R j).mapMatrix A
  invFun B := Matrix.of fun a b j => B j a b
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' A B := funext fun j => map_mul (Pi.evalRingHom R j).mapMatrix A B
  map_add' A B := funext fun j => map_add (Pi.evalRingHom R j).mapMatrix A B

private def finiteProductEquiv (n : ℕ) :
    FiniteGL (∀ j, R j) n ≃* (∀ j, FiniteGL (R j) n) :=
  (Units.mapEquiv (matrixProductEquiv R n).toMulEquiv).trans MulEquiv.piUnits

private theorem finiteProductEquiv_apply (n : ℕ) (A : FiniteGL (∀ j, R j) n) (j : ι) :
    finiteProductEquiv R n A j = FiniteGL.map (Pi.evalRingHom R j) n A :=
  Units.ext rfl

private def stableProductEquiv [Finite ι] :
    StableGL (∀ j, R j) ≃* (∀ j, StableGL (R j)) := by
  classical
  let f := MonoidHom.pi fun j => StableGL.map (Pi.evalRingHom R j)
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · rintro x y h
    obtain ⟨n, A, rfl⟩ := StableGL.exists_ofFinite x
    obtain ⟨m, B, rfl⟩ := StableGL.exists_ofFinite y
    let k := max n m
    have hn : n ≤ k := le_max_left _ _
    have hm : m ≤ k := le_max_right _ _
    apply (StableGL.ofFinite_eq_iff A B).2
    refine ⟨k, hn, hm, (finiteProductEquiv R k).injective (funext fun j => ?_)⟩
    simp only [finiteProductEquiv_apply, FiniteGL.map_blockGL]
    apply StableGL.ofFinite_injective k
    have hj : StableGL.map (Pi.evalRingHom R j) (StableGL.ofFinite n A) =
        StableGL.map (Pi.evalRingHom R j) (StableGL.ofFinite m B) := congrFun h j
    simpa only [StableGL.ofFinite_blockGL, ← StableGL.map_ofFinite] using hj
  · intro x
    choose n A hA using fun j => StableGL.exists_ofFinite (x j)
    let _ := Fintype.ofFinite ι
    let k := Finset.univ.sup n
    have hk (j : ι) : n j ≤ k := Finset.le_sup (Finset.mem_univ j)
    let B (j : ι) : FiniteGL (R j) k := blockGL (hk j) (A j)
    refine ⟨StableGL.ofFinite k ((finiteProductEquiv R k).symm B), funext fun j => ?_⟩
    change StableGL.map (Pi.evalRingHom R j)
      (StableGL.ofFinite k ((finiteProductEquiv R k).symm B)) = x j
    rw [StableGL.map_ofFinite, ← finiteProductEquiv_apply, MulEquiv.apply_symm_apply]
    exact (StableGL.ofFinite_blockGL (hk j) (A j)).trans (hA j).symm

private def abelianizationProductEquiv [Finite ι] (G : ι → Type v) [∀ j, Group (G j)] :
    Abelianization (∀ j, G j) ≃* (∀ j, Abelianization (G j)) := by
  let q := MonoidHom.piMap (fun j => Abelianization.of (G := G j))
  refine QuotientGroup.liftEquiv (φ := q) (commutator (∀ j, G j)) ?_ ?_
  · intro x
    choose y hy using fun j => QuotientGroup.mk'_surjective (commutator (G j)) (x j)
    exact ⟨y, funext hy⟩
  · have hcomm : commutator (∀ j, G j) =
        Subgroup.pi Set.univ (fun j => commutator (G j)) := by
      simpa only [Subgroup.pi_top, ← commutator_def] using
        (Subgroup.commutator_pi_pi_of_finite
          (fun j => (⊤ : Subgroup (G j))) (fun j => (⊤ : Subgroup (G j))))
    rw [hcomm]
    ext x
    simp only [Subgroup.mem_pi, Set.mem_univ, true_implies, MonoidHom.mem_ker]
    change (∀ j, x j ∈ commutator (G j)) ↔ q x = 1
    rw [funext_iff]
    simp only [← Abelianization.ker_of, MonoidHom.mem_ker]
    rfl

namespace KOne

/-- The first K-group of a finite product of rings is the direct sum of the first K-groups. -/
def finiteProductEquiv [Finite ι] :
    Additive (KOne (∀ j, R j)) ≃+ ⨁ j, Additive (KOne (R j)) := by
  letI := Fintype.ofFinite ι
  let e := (stableProductEquiv R).abelianizationCongr.trans
    (abelianizationProductEquiv (fun j => StableGL (R j)))
  let a : Additive (KOne (∀ j, R j)) ≃+ (∀ j, Additive (KOne (R j))) :=
    { toFun := fun x j => Additive.ofMul (e x.toMul j)
      invFun := fun y => Additive.ofMul (e.symm fun j => (y j).toMul)
      left_inv := e.symm_apply_apply
      right_inv := e.apply_symm_apply
      map_add' := fun x y => funext fun j => congrFun (map_mul e x.toMul y.toMul) j }
  exact a.trans (DirectSum.addEquivProd _).symm

/-- Each coordinate of the direct sum is induced by the corresponding ring projection. -/
@[simp]
theorem finiteProductEquiv_apply [Finite ι]
    (x : Additive (KOne (∀ j, R j))) (j : ι) :
    finiteProductEquiv R x j = mapAdditive (Pi.evalRingHom R j) x := by
  rcases x with ⟨g⟩
  rfl

/-- The direct sum isomorphism has the maps on K₁ induced by the ring projections as coordinates. -/
theorem finiteProduct [Finite ι] :
    ∃ e : Additive (KOne (∀ j, R j)) ≃+ ⨁ j, Additive (KOne (R j)),
      ∀ x j, e x j = mapAdditive (Pi.evalRingHom R j) x :=
  ⟨finiteProductEquiv R, finiteProductEquiv_apply R⟩

end KOne

end KTheoryFoundations
