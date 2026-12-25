import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Syntax
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_GraphEquation
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.DenselyOrdered

namespace JointGeometry.GEO13_GraphEquation

open JointGeometry.OrderedRing
open Filter
open scoped Topology

variable {F : Type*} [Field F]

open scoped Classical in
private noncomputable def testProduct : {n : ℕ} → Formula F n → MvPolynomial (Fin n) F
  | _, .atom _ p => if p.toPolynomial = 0 then 1 else p.toPolynomial
  | _, .neg φ => testProduct φ
  | _, .conj φ ψ | _, .disj φ ψ => testProduct φ * testProduct ψ
  | _, .falsum | _, .verum | _, .ex _ | _, .all _ => 1

private theorem testProduct_ne_zero {n : ℕ} (φ : Formula F n) : testProduct φ ≠ 0 := by
  induction φ with
  | atom sign p => by_cases hp : p.toPolynomial = 0 <;> simp [testProduct, hp]
  | neg φ ih => exact ih
  | conj φ ψ ihφ ihψ | disj φ ψ ihφ ihψ => exact mul_ne_zero ihφ ihψ
  | falsum | verum | ex | all => exact one_ne_zero

private theorem eval_term {n : ℕ} (p : Term F n) (x : Fin n → F) :
    MvPolynomial.eval x p.toPolynomial = p.eval (RingHom.id F) x := by
  rw [← MvPolynomial.eval₂_id]
  exact Term.eval_toPolynomial (RingHom.id F) x p

section Topology

variable [LinearOrder F] [TopologicalSpace F] [OrderTopology F]

variable [IsStrictOrderedRing F] in
private theorem continuous_term {n : ℕ} (p : Term F n) :
    Continuous (fun x : Fin n → F => p.eval (RingHom.id F) x) := by
  induction p with
  | const a => exact continuous_const
  | var i => exact continuous_apply i
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq
  | neg p hp => exact hp.neg

private theorem eventually_sign (s : Sign) {g : F → F} {a : F}
    (hg : ContinuousAt g a) (ha : g a ≠ 0) :
    ∀ᶠ t in 𝓝 a, (s.holds (g t) ↔ s.holds (g a)) := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have h : ∀ᶠ t in 𝓝 a, g t < 0 := hg.eventually_lt continuousAt_const hneg
    filter_upwards [h] with t ht
    cases s <;> simp [Sign.holds, ht, hneg, ht.ne, hneg.ne, ht.not_gt, hneg.not_gt]
  · have h : ∀ᶠ t in 𝓝 a, 0 < g t := continuousAt_const.eventually_lt hg hpos
    filter_upwards [h] with t ht
    cases s <;> simp [Sign.holds, ht, hpos, ht.ne', hpos.ne', ht.not_gt, hpos.not_gt]

variable [IsStrictOrderedRing F] in
/-- On a continuous path, the formula is locally constant in truth value at any
point where its nonzero atomic polynomials all have nonzero evaluations. -/
private theorem eventually_realize {n : ℕ} (φ : Formula F n) (hφ : φ.IsQF)
    (v : F → Fin n → F) (hv : Continuous v) (a : F)
    (ha : MvPolynomial.eval (v a) (testProduct φ) ≠ 0) :
    ∀ᶠ t in 𝓝 a, (φ.realize (RingHom.id F) (v t) ↔ φ.realize (RingHom.id F) (v a)) := by
  induction φ with
  | atom s p =>
      change ∀ᶠ t in 𝓝 a,
        (s.holds (p.eval (RingHom.id F) (v t)) ↔ s.holds (p.eval (RingHom.id F) (v a)))
      by_cases hp : p.toPolynomial = 0
      · refine Eventually.of_forall fun t => ?_
        rw [← eval_term p (v t), ← eval_term p (v a), hp]
        simp only [map_zero]
      · have hn : p.eval (RingHom.id F) (v a) ≠ 0 := by
          simpa only [testProduct, hp, ↓reduceIte, eval_term] using ha
        exact eventually_sign s ((continuous_term p).comp hv).continuousAt hn
  | neg φ ih =>
      have h := ih hφ v hv ha
      filter_upwards [h] with t ht
      exact not_congr ht
  | conj φ ψ ihφ ihψ | disj φ ψ ihφ ihψ =>
      have hq : φ.IsQF ∧ ψ.IsQF := by
        simpa only [Formula.IsQF, Formula.isQF, Bool.and_eq_true] using hφ
      have hn : MvPolynomial.eval (v a) (testProduct φ) ≠ 0 ∧
          MvPolynomial.eval (v a) (testProduct ψ) ≠ 0 := by
        simpa only [testProduct, MvPolynomial.eval_mul, mul_ne_zero_iff] using ha
      filter_upwards [ihφ hq.1 v hv hn.1, ihψ hq.2 v hv hn.2] with t htφ htψ
      first | exact and_congr htφ htψ | exact or_congr htφ htψ
  | falsum | verum => exact Eventually.of_forall fun _ => Iff.rfl
  | ex φ | all φ => cases hφ

end Topology

/-- A scalar map on an arbitrary domain whose graph is semialgebraic
satisfies a nonzero polynomial equation on that domain. -/
theorem exists_polynomial_vanishing_on_graph : Specs.GEO13_GraphEquation.GraphEquation := by
  intro F _ _ _ n S f hf
  let _ : TopologicalSpace F := Preorder.topology F
  let _ : OrderTopology F := ⟨rfl⟩
  rcases hf with ⟨φ, hq, hgraph⟩
  refine ⟨testProduct φ, testProduct_ne_zero φ, ?_⟩
  intro x
  by_contra hx
  let v : F → Fin (n + 1) → F := fun t => Fin.snoc x.val t
  have hv : Continuous v := continuous_const.finSnoc continuous_id
  have hreal : φ.realize (RingHom.id F) (v (f x)) := by
    apply (hgraph _).mp
    exact ⟨x, Fin.append_right_eq_snoc _ _⟩
  have hnear := eventually_realize φ hq v hv (f x) hx
  have hmem : ∀ᶠ t in 𝓝 (f x), v t ∈ graphOn (fun y (_ : Fin 1) => f y) :=
    hnear.mono fun _ ht => (hgraph _).mpr (ht.mpr hreal)
  rcases hmem.exists_lt with ⟨t, ht, y, hy⟩
  change Fin.append y.val (fun _ : Fin 1 => f y) = Fin.snoc x.val t at hy
  rw [Fin.append_right_eq_snoc] at hy
  obtain ⟨hxy, hty⟩ := Fin.snoc_inj.mp hy
  have hyx : y = x := Subtype.ext hxy
  exact ht.ne (hyx ▸ hty.symm)

end JointGeometry.GEO13_GraphEquation
