import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvFreeze
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import Mathlib.Analysis.Calculus.MeanValue

open scoped BigOperators Matrix
open LocalUniformity.InvFreezeSpec

namespace LocalUniformity.InvFreeze

universe u v

noncomputable section

private theorem coordinate_polynomial_integral {ι : Type} [Fintype ι]
    (p : MvPolynomial ι ℚ) (T R D : ℕ)
    (hT : 0 < T) (hR : 0 < R) (hp : p.totalDegree ≤ D)
    (c : (ι →₀ ℕ) → ℤ) (hc : ∀ w, p.coeff w = (c w : ℚ) / T) :
    ∃ f : (ι → ℤ) → ℤ,
      (∀ x, (T : ℝ) * (R : ℝ) ^ D *
        ChartSpec.eval p (fun i : ι => (x i : ℝ) / R) = f x) ∧
      ∀ (q : ℕ) (x y : ι → ℤ),
        (∀ i : ι, (x i : ZMod q) = (y i : ZMod q)) → (f x : ZMod q) = (f y : ZMod q) := by
  classical
  let weight (w : ι →₀ ℕ) := ∑ i ∈ w.support, w i
  refine ⟨fun x => ∑ w ∈ p.support, c w * (R : ℤ) ^ (D - weight w) *
    ∏ i ∈ w.support, x i ^ w i, ?_, ?_⟩
  · intro x
    unfold ChartSpec.eval
    rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro w hw
    have hwD : weight w ≤ D := (MvPolynomial.le_totalDegree hw).trans hp
    have hr : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
    have ht : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    rw [hc]
    simp only [Rat.coe_castHom, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    change (T : ℝ) * (R : ℝ) ^ D *
        ((c w : ℝ) / T * ((∏ i ∈ w.support, (x i : ℝ) ^ w i) / (R : ℝ) ^ weight w)) =
      (c w : ℝ) * (R : ℝ) ^ (D - weight w) * ∏ i ∈ w.support, (x i : ℝ) ^ w i
    have hpower : (R : ℝ) ^ D = (R : ℝ) ^ (D - weight w) * (R : ℝ) ^ weight w := by
      rw [← pow_add, Nat.sub_add_cancel hwD]
    rw [hpower]
    field_simp
  · intro q x y h
    push_cast
    simp only [h]

private theorem eval_rational_scaled
    {N : NilpotentLieGroup.{u,v}} {d k r : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d)
    (γ : InvPolySpec.AdaptedPolynomial M.toFilteredLieGroup r)
    (R : ℕ) (hR : 0 < R)
    (hγ : ∀ (β : InvPolySpec.MultiIndex r k) j, ∃ z : ℤ,
      (R : ℝ) * B.basis.repr (γ.coefficient β) j = z) :
    ∃ v : ZPoint r → Fin d → ℤ,
      (∀ x, (fun j => B.basis.repr (γ.logPolynomial (toReal x)) j) =
        fun j => (v x j : ℝ) / R) ∧
      ∀ q x y, residue q x = residue q y → ∀ j, (v x j : ZMod q) = (v y j : ZMod q) := by
  classical
  choose z hz using hγ
  refine ⟨fun x j => ∑ β : InvPolySpec.MultiIndex r k, (∏ i, x i ^ β.val i) * z β j,
    ?_, ?_⟩
  · intro x
    funext j
    have hr : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
    apply (eq_div_iff hr).mpr
    rw [mul_comm]
    unfold InvPolySpec.AdaptedPolynomial.logPolynomial
    simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply,
      smul_eq_mul, InvPolySpec.monomial, toReal, Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro β _
    rw [← hz]
    ring
  · intro q x y h j
    push_cast
    have hi : ∀ i : Fin r, (x i : ZMod q) = (y i : ZMod q) := congrFun h
    simp only [hi]

private theorem fromCoords_neg
    {N : NilpotentLieGroup.{u,v}} {d : ℕ} (b : Module.Basis (Fin d) ℝ N.Algebra)
    (x : Fin d → ℝ) :
    ChartSpec.fromCoords b (fun j => -x j) = -ChartSpec.fromCoords b x := by
  simp [ChartSpec.fromCoords, neg_smul, Finset.sum_neg_distrib]

private theorem fromCoords_repr
    {N : NilpotentLieGroup.{u,v}} {d : ℕ} (b : Module.Basis (Fin d) ℝ N.Algebra)
    (X : N.Algebra) :
    ChartSpec.fromCoords b (fun j => b.repr X j) = X := b.sum_repr X

private theorem exp_neg
    (N : NilpotentLieGroup.{u,v}) (X : N.Algebra) : N.exp (-X) = (N.exp X)⁻¹ := by
  simpa [NilpotentLieGroup.realPower, (Bch.diffeomorphism N).1 X] using Bch.integerPower N (N.exp X) (-1)

/-- Periodicity with an explicit period in terms of the inner spacing and
the common denominators of the trajectory and the multiplication law. -/
private theorem periodic_with_grids
    {N : NilpotentLieGroup.{u,v}} {d k r : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d)
    (γ : InvPolySpec.AdaptedPolynomial M.toFilteredLieGroup r)
    (R inner outer D C height : ℕ) (hR : 0 < R)
    (hγ : ∀ (β : InvPolySpec.MultiIndex r k) j, ∃ z : ℤ,
      (R : ℝ) * B.basis.repr (γ.coefficient β) j = z)
    (hg : GridsSpec.HasLogarithmicGrids B.basis M.lattice outer inner)
    (hm : ChartSpec.BoundedMap d height D C (fun x =>
      ChartSpec.logCoords B.basis
        (N.exp (ChartSpec.fromCoords B.basis (fun i => x ((0 : Fin 2), i))) *
         N.exp (ChartSpec.fromCoords B.basis (fun i => x ((1 : Fin 2), i)))))) :
    ∃ T : ℕ, 0 < T ∧ T ≤ GridsSpec.budget d height C ∧
      ∀ x y : ZPoint r, residue (inner * (T * R ^ D)) x = residue (inner * (T * R ^ D)) y →
        (QuotientGroup.mk (γ.eval (toReal x)) : M.Quotient) =
          QuotientGroup.mk (γ.eval (toReal y)) := by
  classical
  obtain ⟨p, pdeg, _, ⟨T, hT, hTH, hpc⟩, heval, _⟩ := hm
  choose c hc using hpc
  choose f hf hcong using fun j =>
    coordinate_polynomial_integral (p j) T R D hT hR (pdeg j) (c j) (hc j)
  obtain ⟨v, hv, hvcong⟩ := eval_rational_scaled B γ R hR hγ
  let m := T * R ^ D
  let q := inner * m
  refine ⟨T, hT, hTH, ?_⟩
  intro x y hxy
  let w (z : ZPoint r) (i : Fin 2 × Fin d) : ℤ :=
    if i.1 = 0 then -v x i.2 else v z i.2
  have harg (z : ZPoint r) :
      ChartSpec.fromCoords B.basis (fun i => (w z (0, i) : ℝ) / R) =
          -γ.logPolynomial (toReal x) ∧
      ChartSpec.fromCoords B.basis (fun i => (w z (1, i) : ℝ) / R) =
          γ.logPolynomial (toReal z) := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [w, ite_eq_left rfl, h10, ite_false, Int.cast_neg, neg_div]
    constructor
    · rw [fromCoords_neg, ← hv, fromCoords_repr]
    · rw [← hv, fromCoords_repr]
  have he (z : ZPoint r) (j : Fin d) :
      (m : ℝ) * ChartSpec.logCoords B.basis
        ((γ.eval (toReal x))⁻¹ * γ.eval (toReal z)) j = f j (w z) := by
    have h := heval (fun i => (w z i : ℝ) / R) j
    dsimp only at h
    rw [(harg z).1, (harg z).2, exp_neg] at h
    rw [InvPolySpec.AdaptedPolynomial.eval, InvPolySpec.AdaptedPolynomial.eval, h]
    simpa [m, mul_assoc] using hf j (w z)
  have hzero (j : Fin d) : f j (w x) = 0 := by
    have h := he x j
    rw [inv_mul_cancel] at h
    have hlog : N.log 1 = 0 := by
      have he0 : N.exp 0 = 1 := (LocalUniformity.ExpDerivative.exponential N).1.1
      exact he0 ▸ (Bch.diffeomorphism N).1 (0 : N.Algebra)
    simp [ChartSpec.logCoords, hlog] at h
    exact_mod_cast h.symm
  have hdiv (j : Fin d) : (q : ℤ) ∣ f j (w y) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    rw [← hcong j q (w x) (w y) ?_, hzero, Int.cast_zero]
    intro i
    by_cases hi : i.1 = 0
    · simp [w, hi]
    · simpa [w, hi] using hvcong q x y hxy i.2
  choose t ht using hdiv
  have hgrid : ChartSpec.logCoords B.basis ((γ.eval (toReal x))⁻¹ * γ.eval (toReal y))
      ∈ GridsSpec.Grid d inner := by
    refine ⟨t, ?_⟩
    funext j
    have hj := congrArg (fun a : ℤ => (a : ℝ)) (ht j)
    push_cast at hj
    have hm₀ : (m : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos hT (pow_pos hR D)).ne'
    apply (mul_left_cancel₀ hm₀)
    change (m : ℝ) * ((inner : ℝ) * (t j : ℝ)) =
      (m : ℝ) * ChartSpec.logCoords B.basis
        ((γ.eval (toReal x))⁻¹ * γ.eval (toReal y)) j
    rw [he, hj]
    simp [q]
    ring
  obtain ⟨z, hz⟩ := hgrid
  have hmem := hg.2.2.1 z
  change (fun i => (inner : ℝ) * (z i : ℝ)) = _ at hz
  rw [hz] at hmem
  let g := (γ.eval (toReal x))⁻¹ * γ.eval (toReal y)
  have heq : ChartSpec.fromCoords B.basis (ChartSpec.logCoords B.basis g) = N.log g :=
    fromCoords_repr B.basis (N.log g)
  change N.exp (ChartSpec.fromCoords B.basis (ChartSpec.logCoords B.basis g)) ∈ M.lattice at hmem
  rw [heq, (Bch.diffeomorphism N).2.1] at hmem
  exact QuotientGroup.eq.mpr hmem

/-- Reducing all residue representatives in the same fundamental region
keeps a common denominator. The reducing lattice elements can be large. -/
private theorem reduced_representatives
    {N : NilpotentLieGroup.{u,v}} {d k r : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d)
    (γ : InvPolySpec.AdaptedPolynomial M.toFilteredLieGroup r)
    (q R outer D C height : ℕ) (hq : 0 < q) (hR : 0 < R) (ho : 0 < outer)
    (hγ : ∀ (β : InvPolySpec.MultiIndex r k) j, ∃ z : ℤ,
      (R : ℝ) * B.basis.repr (γ.coefficient β) j = z)
    (houter : ∀ g ∈ M.lattice, ChartSpec.logCoords B.basis g ∈ GridsSpec.DenominatorGrid d outer)
    (hm : ChartSpec.BoundedMap d height D C (fun x =>
      ChartSpec.logCoords B.basis
        (N.exp (ChartSpec.fromCoords B.basis (fun i => x ((0 : Fin 2), i))) *
         N.exp (ChartSpec.fromCoords B.basis (fun i => x ((1 : Fin 2), i))))))
    (hp : ∀ x y : ZPoint r, residue q x = residue q y →
      (QuotientGroup.mk (γ.eval (toReal x)) : M.Quotient) = QuotientGroup.mk (γ.eval (toReal y)))
    (V : Set N.G) (hV : HaarBoxSpec.HasUniqueRepresentatives M.lattice V) :
    ∃ (a : (Fin r → ZMod q) → N.G) (T : ℕ),
      0 < T ∧ T ≤ GridsSpec.budget d height C ∧
      (∀ n, (QuotientGroup.mk (γ.eval (toReal n)) : M.Quotient) =
        QuotientGroup.mk (a (residue q n))) ∧
      ∀ b, a b ∈ V ∧
        ChartSpec.logCoords B.basis (a b) ∈ GridsSpec.DenominatorGrid d (T * (R * outer) ^ D) := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let lift (b : Fin r → ZMod q) : ZPoint r := fun j => (b j).val
  have hres (b : Fin r → ZMod q) : residue q (lift b) = b := by
    funext i
    simp [residue, lift]
  let g (b : Fin r → ZMod q) := γ.eval (toReal (lift b))
  have hrep (b : Fin r → ZMod q) : ∃ a : N.G, a ∈ V ∧
      (QuotientGroup.mk a : M.Quotient) = QuotientGroup.mk (g b) :=
    (hV (QuotientGroup.mk (g b))).exists
  choose a haV haeq using hrep
  obtain ⟨p, pdeg, _, ⟨T, hT, hTH, hpc⟩, heval, _⟩ := hm
  refine ⟨a, T, hT, hTH, ?_, fun b => ⟨haV b, ?_⟩⟩
  · intro n
    exact (hp n (lift (residue q n)) (hres _).symm).trans (haeq _).symm
  have hmem : (g b)⁻¹ * a b ∈ M.lattice := QuotientGroup.eq.mp (haeq b).symm
  let latticeFactor := (g b)⁻¹ * a b
  have hmul : g b * latticeFactor = a b := by simp [latticeFactor]
  obtain ⟨v, hv, _⟩ := eval_rational_scaled B γ R hR hγ
  have hLattice : ∀ j, ∃ z : ℤ, (outer : ℝ) * ChartSpec.logCoords B.basis latticeFactor j = z :=
    houter _ hmem
  choose z hz using hLattice
  let w : Fin 2 × Fin d → ℤ := fun i =>
    if i.1 = 0 then (outer : ℤ) * v (lift b) i.2 else (R : ℤ) * z i.2
  have hr : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have ho' : (outer : ℝ) ≠ 0 := by exact_mod_cast ho.ne'
  have hx : (fun i : Fin d => (w (0,i) : ℝ) / ((R * outer : ℕ) : ℝ)) =
      fun i => B.basis.repr (γ.logPolynomial (toReal (lift b))) i := by
    rw [hv]
    ext i
    simp [w]
    field_simp
  have hy : (fun i : Fin d => (w (1,i) : ℝ) / ((R * outer : ℕ) : ℝ)) =
      ChartSpec.logCoords B.basis latticeFactor := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    ext i
    simp only [w, h10, ite_false, Int.cast_mul, Int.cast_natCast,
      Nat.cast_mul, ← hz]
    field_simp
  intro j
  obtain ⟨f, hf, _⟩ :=
    coordinate_polynomial_integral (p j) T (R * outer) D hT
      (Nat.mul_pos hR ho) (pdeg j) (fun w => Classical.choose (hpc j w))
      (fun w => Classical.choose_spec (hpc j w))
  refine ⟨f w, ?_⟩
  have he := heval (fun i => (w i : ℝ) / ((R * outer : ℕ) : ℝ)) j
  dsimp only at he
  rw [hx, hy, fromCoords_repr] at he
  change ChartSpec.logCoords B.basis (g b * N.exp (ChartSpec.fromCoords B.basis
    (fun i => B.basis.repr (N.log latticeFactor) i))) j = _ at he
  rw [fromCoords_repr, (Bch.diffeomorphism N).2.1, hmul] at he
  rw [he]
  simpa only [Nat.cast_mul, Nat.cast_pow] using hf w

private theorem q_one_le (A : ℝ) (hA : 2 ≤ A) (C : ℕ) : 1 ≤ InvSizeSpec.Q A C :=
  Real.one_le_exp (pow_nonneg (by linarith) _)

private theorem q_mono (A : ℝ) (hA : 2 ≤ A) {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) :
    InvSizeSpec.Q A c₁ ≤ InvSizeSpec.Q A c₂ :=
  Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith) hc)

private theorem q_pow_le (A : ℝ) (hA : 2 ≤ A) (C p : ℕ) :
    InvSizeSpec.Q A C ^ p ≤ InvSizeSpec.Q A (C + p) := by
  have hp : (p : ℝ) ≤ 2 ^ p := by exact_mod_cast (Nat.lt_two_pow_self (n := p)).le
  have hp' : (p : ℝ) ≤ A ^ p := hp.trans (pow_le_pow_left₀ (by norm_num) hA _)
  unfold InvSizeSpec.Q InvSizeSpec.power
  rw [← Real.exp_nat_mul, pow_add]
  apply Real.exp_le_exp.mpr
  calc
    (p : ℝ) * A ^ C ≤ A ^ p * A ^ C := mul_le_mul_of_nonneg_right hp' (by positivity)
    _ = A ^ C * A ^ p := mul_comm _ _

private theorem budget_at_ceiling
    (A : ℝ) (hA : 2 ≤ A) (d C₀ : ℕ) (hd : InvSizeSpec.ControlledCount A C₀ d) :
    let height := ⌈InvSizeSpec.Q A C₀⌉₊
    1 ≤ height ∧ ∀ c : ℕ, (GridsSpec.budget d height c : ℝ) ≤
      InvSizeSpec.Q A ((C₀ + 4) * (3 * c + 1)) := by
  dsimp only
  let height := ⌈InvSizeSpec.Q A C₀⌉₊
  have hQ := q_one_le A hA C₀
  have hh : 1 ≤ height := by
    exact_mod_cast hQ.trans (Nat.le_ceil (InvSizeSpec.Q A C₀))
  refine ⟨hh, fun c => ?_⟩
  have hh₂ : (height : ℝ) ≤ 2 * InvSizeSpec.Q A C₀ := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ InvSizeSpec.Q A C₀ from by linarith)
    change (height : ℝ) < InvSizeSpec.Q A C₀ + 1 at h
    linarith
  have hlog : Real.log (2 * (height : ℝ)) ≤ A ^ C₀ + 3 := by
    have hpos : 0 < (height : ℝ) := by exact_mod_cast (by omega : 0 < height)
    calc
      _ ≤ Real.log (4 * InvSizeSpec.Q A C₀) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 4 + A ^ C₀ := by
        unfold InvSizeSpec.Q InvSizeSpec.power
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ _ := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
        linarith
  have ha : 1 ≤ A ^ C₀ := one_le_pow₀ (by linarith)
  have hb : (d : ℝ) + 2 + Real.log (2 * (height : ℝ)) ≤ A ^ (C₀ + 4) := by
    change (d : ℝ) ≤ A ^ C₀ at hd
    rw [pow_add]
    have h16 : (16 : ℝ) ≤ A ^ 4 := by
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hA 4]
    have hmul := mul_le_mul_of_nonneg_left h16 (by positivity : 0 ≤ A ^ C₀)
    linarith
  refine ((RationalOps.iteratedGrowth d height c 0 hh (Nat.zero_le d)).2).trans ?_
  apply Real.exp_le_exp.mpr
  change ((d : ℝ) + 2 + Real.log (2 * (height : ℝ))) ^ (3 * c + 1) ≤
    A ^ ((C₀ + 4) * (3 * c + 1))
  rw [pow_mul]
  refine pow_le_pow_left₀ ?_ hb _
  have : (1 : ℝ) ≤ (height : ℝ) := by exact_mod_cast hh
  have hl := Real.log_nonneg (show 1 ≤ 2 * (height : ℝ) by linarith)
  positivity

theorem period_conditional
    (hgrid : GridsSpec.ambientGridsStatement.{u,v})
    (hbox : GridsSpec.fundamentalBoxStatement.{u,v}) : periodStatement.{u,v} := by
  intro s k r C₀
  obtain ⟨c₁, hgrid⟩ := hgrid s k
  obtain ⟨c₂, hbox⟩ := hbox s k
  obtain ⟨D, c₃, hchart⟩ := Chart.multiplication.{u,v} s
  let c := (C₀ + 4) * (3 * max c₁ (max c₂ c₃) + 1)
  let C := c + (2 * D + 2)
  refine ⟨C, ?_⟩
  intro N d M B A γ hs hA hd hB hγ
  let height := ⌈InvSizeSpec.Q A C₀⌉₊
  obtain ⟨hH, hbudget⟩ := budget_at_ceiling A hA d C₀ hd
  have hbound (i : ℕ) (hi : i ≤ max c₁ (max c₂ c₃)) :
      (GridsSpec.budget d height i : ℝ) ≤ InvSizeSpec.Q A c :=
    (hbudget i).trans (q_mono A hA (Nat.mul_le_mul_left _ (by omega)))
  have c₁le : c₁ ≤ max c₁ (max c₂ c₃) := le_max_left _ _
  have c₂le : c₂ ≤ max c₁ (max c₂ c₃) := (le_max_left _ _).trans (le_max_right _ _)
  have c₃le : c₃ ≤ max c₁ (max c₂ c₃) := (le_max_right _ _).trans (le_max_right _ _)
  have hRational : ChartSpec.RationalBasis B.basis height := by
    intro i j l
    obtain ⟨a, ha, h⟩ := hB i j l
    exact ⟨a, ha, h.trans (Nat.le_ceil _)⟩
  obtain ⟨inner, outer, hi, ho, hgrids, houter⟩ := hgrid N d height M B hs hH hRational
  obtain ⟨hhaar, hsizes, _⟩ := hbox N d height M B hs hH hRational
  have hboxRep := hhaar.2.2.2.1
  obtain ⟨R, hR, hRQ, hcoeff⟩ := hγ
  have hm := (hchart N d height B.basis hs hH hRational).1
  obtain ⟨T, hT, hTQ, hperiod⟩ :=
    periodic_with_grids B γ R inner outer D c₃ height hR hcoeff hgrids hm
  let q := inner * (T * R ^ D)
  have hq : 0 < q := Nat.mul_pos hgrids.2.1 (Nat.mul_pos hT (pow_pos hR _))
  obtain ⟨a, T', hT', hT'Q, ha, harep⟩ :=
    reduced_representatives B γ q R outer D c₃ height hq hR hgrids.1
      hcoeff houter hm hperiod _ hboxRep
  have hiQ := (show (inner : ℝ) ≤ GridsSpec.budget d height c₁ by exact_mod_cast hi).trans
    (hbound c₁ c₁le)
  have hoQ := (show (outer : ℝ) ≤ GridsSpec.budget d height c₁ by exact_mod_cast ho).trans
    (hbound c₁ c₁le)
  have hTQ' := (show (T : ℝ) ≤ GridsSpec.budget d height c₃ by exact_mod_cast hTQ).trans
    (hbound c₃ c₃le)
  have hT'Q' := (show (T' : ℝ) ≤ GridsSpec.budget d height c₃ by exact_mod_cast hT'Q).trans
    (hbound c₃ c₃le)
  have hc₀ : C₀ ≤ c := by
    dsimp only [c]
    have h := Nat.le_mul_of_pos_right (n := C₀ + 4) (m := 3 * max c₁ (max c₂ c₃) + 1) (by omega)
    omega
  have hRQ' := hRQ.trans (q_mono A hA hc₀)
  have hQ := q_one_le A hA c
  let Q := InvSizeSpec.Q A c
  refine ⟨q, a, hq, ?_, ha, ⟨T' * (R * outer) ^ D, ?_, ?_, fun b => (harep b).2⟩, ?_⟩
  · have hsmall : (q : ℝ) ≤ Q ^ (D + 2) := by
      dsimp only [q]
      push_cast
      calc
        _ ≤ Q * (Q * Q ^ D) := by gcongr
        _ = _ := by ring
    exact hsmall.trans ((q_pow_le A hA c _).trans (q_mono A hA (by dsimp [C]; omega)))
  · exact Nat.mul_pos hT' (pow_pos (Nat.mul_pos hR hgrids.1) D)
  · have hsmall : ((T' * (R * outer) ^ D : ℕ) : ℝ) ≤ Q ^ (2 * D + 1) := by
      push_cast
      calc
        _ ≤ Q * (Q * Q) ^ D := by gcongr
        _ = _ := by rw [← pow_two, ← pow_mul, pow_succ, mul_comm]
    exact hsmall.trans ((q_pow_le A hA c _).trans (q_mono A hA (by dsimp [C]; omega)))
  · intro b
    exact ((hsizes (a b) (harep b).1).1.trans (hbound c₂ c₂le)).trans
      (q_mono A hA (by dsimp [C]; omega))

theorem period : periodStatement.{u,v} :=
  period_conditional Grids.ambientGrids Grids.fundamentalBox

private theorem stepCost_nonneg
    {N : NilpotentLieGroup.{u,v}} {d k : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (x y : N.G) : 0 ≤ B.stepCost x y :=
  le_min (norm_nonneg _) (norm_nonneg _)

private theorem chainCost_nonneg
    {N : NilpotentLieGroup.{u,v}} {d k : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (l : List N.G) (x y : N.G) :
    0 ≤ B.chainCost x l y := by
  induction l generalizing x with
  | nil => exact stepCost_nonneg B _ _
  | cons z l ih => exact add_nonneg (stepCost_nonneg B _ _) (ih z)

/-- A single ordered-coordinate displacement bounds the quotient distance
of any common right translate. -/
private theorem quotientDistance_right_translate_le
    {N : NilpotentLieGroup.{u,v}} {d k : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (x y z : N.G) :
    B.quotientDistance (QuotientGroup.mk (x * z)) (QuotientGroup.mk (y * z)) ≤
      ‖B.orderedChart (x * y⁻¹)‖ := by
  have hnonneg (a b : N.G) : 0 ≤ B.chainDistance a b :=
    le_ciInf fun l => chainCost_nonneg B l a b
  have hstep : B.chainDistance (x * z) (y * z) ≤ B.stepCost (x * z) (y * z) := by
    exact ciInf_le ⟨0, by rintro _ ⟨l, rfl⟩; exact chainCost_nonneg B l _ _⟩ []
  calc
    _ ≤ B.chainDistance (x * z) (y * z) := by
      apply csInf_le
      · exact ⟨0, by
          rintro _ ⟨a, b, _, _, rfl⟩
          exact hnonneg a b⟩
      · exact ⟨x * z, y * z, rfl, rfl, rfl⟩
    _ ≤ B.stepCost (x * z) (y * z) := hstep
    _ ≤ _ := by
      unfold AdaptedIntegralBasis.stepCost
      simp [mul_assoc]

private theorem product_difference_le {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (δ : ℝ)
    (hx : ∀ i ∈ s, |x i| ≤ 1) (hy : ∀ i ∈ s, |y i| ≤ 1)
    (hxy : ∀ i ∈ s, |x i - y i| ≤ δ) :
    |(∏ i ∈ s, x i) - (∏ i ∈ s, y i)| ≤ (s.card : ℝ) * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hs (i) (hi : i ∈ s) : i ∈ insert j s := Finset.mem_insert_of_mem hi
    have hj' : j ∈ insert j s := Finset.mem_insert_self _ _
    have hp : |∏ i ∈ s, y i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i hi => hy i (hs i hi))
    have htail := ih (fun i hi => hx i (hs i hi)) (fun i hi => hy i (hs i hi))
      (fun i hi => hxy i (hs i hi))
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    calc
      _ = |x j * ((∏ i ∈ s, x i) - (∏ i ∈ s, y i)) +
          (x j - y j) * (∏ i ∈ s, y i)| := by congr 1; ring
      _ ≤ |x j| * |(∏ i ∈ s, x i) - (∏ i ∈ s, y i)| +
            |x j - y j| * |∏ i ∈ s, y i| := by
        simpa only [abs_mul] using abs_add_le
          (x j * ((∏ i ∈ s, x i) - (∏ i ∈ s, y i))) ((x j - y j) * (∏ i ∈ s, y i))
      _ ≤ 1 * ((s.card : ℝ) * δ) + δ * 1 := by
        exact add_le_add
          (mul_le_mul (hx j hj') htail (abs_nonneg _) zero_le_one)
          (mul_le_mul (hxy j hj') hp (abs_nonneg _) ((abs_nonneg _).trans (hxy j hj')))
      _ = _ := by push_cast; ring

private theorem monomial_unit_bounds {r : ℕ} (β : Fin r → ℕ) (x y : Fin r → ℝ)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |InvPolySpec.monomial β x| ≤ 1 ∧
    |InvPolySpec.monomial β x - InvPolySpec.monomial β y| ≤
      ((r * InvPolySpec.totalDegree β : ℕ) : ℝ) * ‖x - y‖ := by
  have hxa i : |x i| ≤ 1 := (norm_le_pi_norm x i).trans hx
  have hya i : |y i| ≤ 1 := (norm_le_pi_norm y i).trans hy
  have hpow (z : ℝ) (h : |z| ≤ 1) (a : ℕ) : |z ^ a| ≤ 1 := by
    rw [abs_pow]
    simpa using pow_le_pow_left₀ (abs_nonneg z) h a
  unfold InvPolySpec.monomial
  constructor
  · rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hpow _ (hxa i) _)
  · have hxy (i : Fin r) : |x i ^ β i - y i ^ β i| ≤
        (InvPolySpec.totalDegree β : ℝ) * ‖x - y‖ := by
      have ha := product_difference_le (Finset.univ : Finset (Fin (β i)))
        (fun _ => x i) (fun _ => y i) ‖x - y‖
        (fun _ _ => hxa i) (fun _ _ => hya i)
        (fun _ _ => norm_le_pi_norm (x - y) i)
      simp at ha
      refine ha.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact_mod_cast Finset.single_le_sum (f := β) (fun j _ => Nat.zero_le (β j))
        (Finset.mem_univ i)
    have hb := product_difference_le Finset.univ (fun i => x i ^ β i) (fun i => y i ^ β i)
      ((InvPolySpec.totalDegree β : ℝ) * ‖x - y‖) (fun i _ => hpow _ (hxa i) _)
      (fun i _ => hpow _ (hya i) _) (fun i _ => hxy i)
    simpa [Nat.cast_mul, mul_assoc] using hb

private theorem scaled_log_bounds
    {N : NilpotentLieGroup.{u,v}} {k d r : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (ε : InvPolySpec.AdaptedPolynomial M.toFilteredLieGroup r)
    (A : ℝ) (C n : ℕ) (hε : InvPolySpec.SmoothAtScale B A C n ε) (hA : 2 ≤ A)
    (x y : Fin r → ℝ) (hx : ‖x‖ ≤ n) (hy : ‖y‖ ≤ n) :
    let K := ((Fintype.card (InvPolySpec.MultiIndex r k) : ℕ) : ℝ) * InvSizeSpec.Q A C
    let X := ChartSpec.logCoords B.basis (ε.eval x)
    let Y := ChartSpec.logCoords B.basis (ε.eval y)
    ‖X‖ ≤ K ∧ ‖Y‖ ≤ K ∧ ‖X - Y‖ ≤ K * (r * k) * (‖x - y‖ / n) := by
  classical
  let Q := InvSizeSpec.Q A C
  have hQ : 0 ≤ Q := (zero_le_one.trans (q_one_le A hA C))
  have hn : (0 : ℝ) < n := by exact_mod_cast hε.1
  let scale (t : Fin r → ℝ) : Fin r → ℝ := (n : ℝ)⁻¹ • t
  let c (β : InvPolySpec.MultiIndex r k) (j : Fin d) :=
    (n : ℝ) ^ InvPolySpec.totalDegree β.val * B.basis.repr (ε.coefficient β) j
  have hc β j : |c β j| ≤ Q := by
    have hpow : 0 < (n : ℝ) ^ InvPolySpec.totalDegree β.val := pow_pos hn _
    rw [show |c β j| = |B.basis.repr (ε.coefficient β) j| * (n : ℝ) ^
        InvPolySpec.totalDegree β.val by rw [mul_comm]; simp [c, abs_mul, abs_of_pos hpow]]
    exact (le_div_iff₀ hpow).mp (hε.2 β j)
  have hscale (t : Fin r → ℝ) (ht : ‖t‖ ≤ n) : ‖scale t‖ ≤ 1 := by
    rw [show ‖scale t‖ = ‖t‖ / n by simp [scale, norm_smul, div_eq_mul_inv, mul_comm]]
    exact (div_le_one₀ hn).2 ht
  have hscalediff : ‖scale x - scale y‖ = ‖x - y‖ / n := by
    rw [show scale x - scale y = scale (x - y) by simp [scale, smul_sub]]
    simp [scale, norm_smul, div_eq_mul_inv, mul_comm]
  have hcoord (t : Fin r → ℝ) (j : Fin d) :
      ChartSpec.logCoords B.basis (ε.eval t) j =
        ∑ β : InvPolySpec.MultiIndex r k, InvPolySpec.monomial β.val (scale t) * c β j := by
    have ht : (fun i => (n : ℝ) * scale t i) = t := by
      ext i
      simp [scale, Pi.smul_apply, smul_eq_mul, hn.ne']
    unfold ChartSpec.logCoords InvPolySpec.AdaptedPolynomial.eval
    rw [(Bch.diffeomorphism N).1]
    unfold InvPolySpec.AdaptedPolynomial.logPolynomial
    simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro β _
    conv_lhs => rw [← ht]
    simp only [InvPolySpec.monomial, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, InvPolySpec.totalDegree, c]
    ring
  have hbsize (t : Fin r → ℝ) (ht : ‖t‖ ≤ n) :
      ‖ChartSpec.logCoords B.basis (ε.eval t)‖ ≤
        (Fintype.card (InvPolySpec.MultiIndex r k) : ℝ) * Q := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    rw [Real.norm_eq_abs, hcoord]
    calc
      _ ≤ ∑ β : InvPolySpec.MultiIndex r k, |InvPolySpec.monomial β.val (scale t) * c β j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : InvPolySpec.MultiIndex r k, Q := by
        apply Finset.sum_le_sum
        intro β _
        rw [abs_mul]
        simpa only [one_mul] using mul_le_mul
          (monomial_unit_bounds β.val _ _ (hscale t ht) (hscale t ht)).1 (hc β j)
          (abs_nonneg _) zero_le_one
      _ = _ := by simp
  refine ⟨hbsize x hx, hbsize y hy, ?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  simp only [Pi.sub_apply, Real.norm_eq_abs, hcoord, ← Finset.sum_sub_distrib, ← sub_mul]
  calc
    _ ≤ ∑ β : InvPolySpec.MultiIndex r k,
        |(InvPolySpec.monomial β.val (scale x) - InvPolySpec.monomial β.val (scale y)) * c β j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : InvPolySpec.MultiIndex r k, ((r : ℝ) * k) * (‖x - y‖ / n) * Q := by
      apply Finset.sum_le_sum
      intro β _
      rw [abs_mul]
      have hm := (monomial_unit_bounds β.val _ _ (hscale x hx) (hscale y hy)).2
      rw [hscalediff, Nat.cast_mul] at hm
      exact mul_le_mul (hm.trans (by gcongr; exact_mod_cast β.property)) (hc β j)
        (abs_nonneg _) (by positivity)
    _ = _ := by simp; ring

private theorem bounded_map_sub_le {ι : Type} [Fintype ι] {d height D C : ℕ}
    {f : (ι → ℝ) → Fin d → ℝ} (hf : ChartSpec.BoundedMap d height D C f)
    {x y : ι → ℝ} (hx : ‖x‖ ≤ height) (hy : ‖y‖ ≤ height) :
    ‖f x - f y‖ ≤ (GridsSpec.budget d height C : ℝ) * ‖x - y‖ := by
  classical
  obtain ⟨_, _, _, _, _, h⟩ := hf
  have hL : ∀ z ∈ Metric.closedBall (0 : ι → ℝ) height,
      ∃ L : (ι → ℝ) →L[ℝ] (Fin d → ℝ), HasFDerivAt f L z ∧
        ‖L‖ ≤ (GridsSpec.budget d height C : ℝ) := fun z hz =>
    (h _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)).2
  let L (z : ι → ℝ) := if hz : z ∈ Metric.closedBall (0 : ι → ℝ) height
    then Classical.choose (hL z hz) else 0
  have hh (z : ι → ℝ) (hz : z ∈ Metric.closedBall (0 : ι → ℝ) height) : HasFDerivAt f (L z) z ∧ ‖L z‖ ≤ (GridsSpec.budget d height C : ℝ) := by
    simpa only [L, dite_eq_left hz] using Classical.choose_spec (hL z hz)
  exact (convex_closedBall (0 : ι → ℝ) (height : ℝ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hh z hz).1.hasFDerivWithinAt) (fun z hz => (hh z hz).2)
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)

private theorem rational_basis_at_ceiling
    {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (A : ℝ) (c₀ c : ℕ) (hA : 2 ≤ A)
    (hc : c₀ ≤ c) (hB : B.structureConstantsHeightAtMost (InvSizeSpec.Q A c₀)) :
    ChartSpec.RationalBasis B.basis ⌈InvSizeSpec.Q A c⌉₊ := by
  intro i j l
  obtain ⟨a, ha, hb⟩ := hB i j l
  exact ⟨a, ha, hb.trans ((q_mono A hA hc).trans (Nat.le_ceil _))⟩

theorem smoothVariation : smoothVariationStatement.{u,v} := by
  intro s k r C₀
  obtain ⟨D₁, c₁, hmul⟩ := Chart.multiplication.{u,v} s
  obtain ⟨D₂, c₂, hord⟩ := Chart.coordinateChanges.{u,v} s k
  let S := (Fintype.card (InvPolySpec.MultiIndex r k) + 1) * (r * k + 1)
  let c := max C₀ S
  let cL := c + 2
  let cM := max cL ((cL + 4) * (3 * c₁ + 1))
  let cO := max cM ((cM + 4) * (3 * c₂ + 1))
  let C := cO + 3
  refine ⟨C, ?_⟩
  intro N d n M B A ε hs hA hd hB hε x y hx hy
  have hA₀ : 1 ≤ A := by linarith
  have hQ₀ (j : ℕ) : 0 ≤ InvSizeSpec.Q A j := (zero_le_one.trans (q_one_le A hA j))
  let X := ChartSpec.logCoords B.basis (ε.eval x)
  let Y := ChartSpec.logCoords B.basis (ε.eval y)
  let count := (Fintype.card (InvPolySpec.MultiIndex r k) : ℝ)
  have hS₁ : count ≤ (S : ℝ) := by
    dsimp [count, S]
    exact_mod_cast (Nat.le_succ _).trans (Nat.le_mul_of_pos_right
      (n := Fintype.card (InvPolySpec.MultiIndex r k) + 1) (m := r * k + 1) (by omega))
  have hS₂ : count * ((r : ℝ) * k) ≤ (S : ℝ) := by
    dsimp [count, S]
    push_cast
    nlinarith
  have hSq : (S : ℝ) ≤ InvSizeSpec.Q A c := by
    calc
      _ ≤ (2 : ℝ) ^ S := by exact_mod_cast (Nat.lt_two_pow_self (n := S)).le
      _ ≤ A ^ S := pow_le_pow_left₀ (by norm_num) hA _
      _ ≤ Real.exp (A ^ S) := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      _ ≤ _ := q_mono A hA (le_max_right _ _)
  have hQc₀ := q_mono A hA (le_max_left C₀ S)
  have h₁ : count * InvSizeSpec.Q A C₀ ≤ InvSizeSpec.Q A cL := by
    exact (mul_le_mul (hS₁.trans hSq) hQc₀ (hQ₀ _) (hQ₀ _)).trans
      (by simpa [pow_two, cL] using q_pow_le A hA c 2)
  have h₂ : count * InvSizeSpec.Q A C₀ * ((r : ℝ) * k) ≤ InvSizeSpec.Q A cL := by
    calc
      _ = (count * ((r : ℝ) * k)) * InvSizeSpec.Q A C₀ := by ring
      _ ≤ InvSizeSpec.Q A c * InvSizeSpec.Q A c :=
        mul_le_mul (hS₂.trans hSq) hQc₀ (hQ₀ _) (hQ₀ _)
      _ ≤ _ := by simpa [pow_two, cL] using q_pow_le A hA c 2
  obtain ⟨hX, hY, hXY⟩ := scaled_log_bounds B ε A C₀ n hε hA x y hx hy
  have hlen : 0 ≤ ‖x - y‖ / (n : ℝ) := by positivity
  have hXY' : ‖X - Y‖ ≤ InvSizeSpec.Q A cL * (‖x - y‖ / (n : ℝ)) :=
    hXY.trans (mul_le_mul_of_nonneg_right h₂ hlen)
  have hc₀L : C₀ ≤ cL := (le_max_left _ _).trans (Nat.le_add_right _ _)
  have hcLM : cL ≤ cM := le_max_left _ _
  have hcMO : cM ≤ cO := le_max_left _ _
  let height₁ := ⌈InvSizeSpec.Q A cL⌉₊
  let height₂ := ⌈InvSizeSpec.Q A cM⌉₊
  have hdL : InvSizeSpec.ControlledCount A cL d :=
    hd.trans (pow_le_pow_right₀ hA₀ hc₀L)
  have hdM : InvSizeSpec.ControlledCount A cM d :=
    hdL.trans (pow_le_pow_right₀ hA₀ hcLM)
  obtain ⟨hH₁, hbudget₁⟩ := budget_at_ceiling A hA d cL hdL
  obtain ⟨hH₂, hbudget₂⟩ := budget_at_ceiling A hA d cM hdM
  have hH₁Q := (hbudget₁ c₁).trans (q_mono A hA (show _ ≤ cM from le_max_right _ _))
  have hH₂Q := (hbudget₂ c₂).trans (q_mono A hA (show _ ≤ cO from le_max_right _ _))
  have hB₁ := rational_basis_at_ceiling B A C₀ cL hA hc₀L hB
  have hB₂ := rational_basis_at_ceiling B A C₀ cM hA (hc₀L.trans hcLM) hB
  let p (U : Fin 2 × Fin d → ℝ) : Fin d → ℝ :=
    ChartSpec.logCoords B.basis
      (N.exp (ChartSpec.fromCoords B.basis (fun i => U (0, i))) *
       N.exp (ChartSpec.fromCoords B.basis (fun i => U (1, i))))
  have hp : ChartSpec.BoundedMap d height₁ D₁ c₁ p := (hmul N d height₁ B.basis hs hH₁ hB₁).1
  let pair (U : Fin d → ℝ) (i : Fin 2 × Fin d) : ℝ := if i.1 = 0 then U i.2 else -Y i.2
  have hpair (U : Fin d → ℝ) (hU : ‖U‖ ≤ InvSizeSpec.Q A cL) : ‖pair U‖ ≤ height₁ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    by_cases h : i.1 = 0
    · simpa [pair, h] using (norm_le_pi_norm U i.2).trans (hU.trans (Nat.le_ceil _))
    · simpa [pair, h] using (norm_le_pi_norm Y i.2).trans ((hY.trans h₁).trans (Nat.le_ceil _))
  have hpX := hpair X (hX.trans h₁)
  have hpY := hpair Y (hY.trans h₁)
  have hpairdiff : ‖pair X - pair Y‖ ≤ ‖X - Y‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    by_cases h : i.1 = 0
    · simpa [pair, h] using norm_le_pi_norm (X - Y) i.2
    · simp [pair, h]
  have hpcalc (t : Fin r → ℝ) :
      p (pair (ChartSpec.logCoords B.basis (ε.eval t))) =
        ChartSpec.logCoords B.basis (ε.eval t * (ε.eval y)⁻¹) := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    unfold p
    simp only [pair, ite_eq_left rfl, h10, ite_false, ChartSpec.logCoords, Y]
    rw [fromCoords_neg, fromCoords_repr, fromCoords_repr, exp_neg,
      (Bch.diffeomorphism N).2.1, (Bch.diffeomorphism N).2.1]
  have hpY₀ : p (pair Y) = 0 := by
    change p (pair (ChartSpec.logCoords B.basis (ε.eval y))) = 0
    rw [hpcalc, mul_inv_cancel]
    have hlog : N.log 1 = 0 :=
      (ExpDerivative.exponential N).1.1 ▸ (Bch.diffeomorphism N).1 (0 : N.Algebra)
    ext j
    simp [ChartSpec.logCoords, hlog]
  have hpXsize : ‖p (pair X)‖ ≤ height₂ := by
    obtain ⟨_, _, _, _, _, normBound⟩ := hp
    exact ((normBound _ hpX).1.trans hH₁Q).trans (Nat.le_ceil _)
  have hflag : ChartSpec.RespectsFiltration B.basis M.toFilteredLieGroup := by
    intro j
    obtain ⟨i, _, hi⟩ := B.adapted_tail j
    exact ⟨{l | i ≤ (l : ℕ)}, hi⟩
  obtain ⟨toOrdered, hLeft, _, _, hOrd, _, hzero⟩ :=
    hord N d height₂ M.toFilteredLieGroup B.basis hs hH₂ hB₂ hflag
  have hOrdEq (g : N.G) : toOrdered (ChartSpec.logCoords B.basis g) = B.orderedChart g := by
    obtain ⟨t, rfl⟩ := B.bijective.surjective g
    exact (hLeft t).trans ((Equiv.ofBijective _ B.bijective).symm_apply_apply t).symm
  have hchartBound : ‖B.orderedChart (ε.eval x * (ε.eval y)⁻¹)‖ ≤
      (GridsSpec.budget d height₂ c₂ : ℝ) * ‖p (pair X)‖ := by
    have he := bounded_map_sub_le hOrd hpXsize
      (show ‖(0 : Fin d → ℝ)‖ ≤ (height₂ : ℝ) by simp)
    rw [hzero, sub_zero, sub_zero] at he
    have heq : p (pair X) = _ := hpcalc x
    rw [heq, hOrdEq, ← heq] at he
    exact he
  have hab : ‖p (pair X)‖ ≤ (GridsSpec.budget d height₁ c₁ : ℝ) * ‖X - Y‖ := by
    have he := bounded_map_sub_le hp hpX hpY
    rw [hpY₀, sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_left hpairdiff (by positivity))
  have hM := q_mono A hA hcMO
  have hL := q_mono A hA (hcLM.trans hcMO)
  refine ⟨(hX.trans h₁).trans (q_mono A hA (by dsimp [C]; omega)), ?_⟩
  intro z
  calc
    _ ≤ ‖B.orderedChart (ε.eval x * (ε.eval y)⁻¹)‖ :=
      quotientDistance_right_translate_le B _ _ _
    _ ≤ _ := hchartBound
    _ ≤ (GridsSpec.budget d height₂ c₂ : ℝ) *
        ((GridsSpec.budget d height₁ c₁ : ℝ) * (InvSizeSpec.Q A cL * (‖x - y‖ / n))) := by
      gcongr
      exact hab.trans (mul_le_mul_of_nonneg_left hXY' (by positivity))
    _ ≤ InvSizeSpec.Q A cO ^ 3 * (‖x - y‖ / n) := by
      rw [show ∀ a b c d : ℝ, a * (b * (c * d)) = a * b * c * d by intros; ring, pow_succ, pow_two]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul
          (mul_le_mul hH₂Q (hH₁Q.trans hM) (by positivity) (hQ₀ _))
          hL (hQ₀ _) (mul_nonneg (hQ₀ _) (hQ₀ _))) hlen
    _ ≤ _ := mul_le_mul_of_nonneg_right (q_pow_le A hA cO 3) hlen

private theorem norm_boxAverage_le {r n : ℕ} {f : (Fin r → Fin n) → ℂ} (hn : 0 < n)
    (b : ℝ) (hb : ∀ i, ‖f i‖ ≤ b) : ‖boxAverage n f‖ ≤ b := by
  letI : NeZero n := ⟨hn.ne'⟩
  exact (RCLike.norm_expect_le (K := ℝ)).trans (Finset.expect_le Finset.univ_nonempty fun i _ => hb i)

private theorem box_mean_of_initial_subbox {r m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (f : ZPoint r → ℂ) (Q δ : ℝ) (hQ : 0 ≤ Q) (hδ : 0 ≤ δ)
    (hf : ∀ i, ‖f i‖ ≤ Q)
    (hsmall : (r : ℝ) * ((n : ℝ) - m) * Q ≤ (n : ℝ) * (δ / 2))
    (hmean : δ ≤ ‖boxAverage n (fun i => f (boxPoint i))‖) :
    δ / 2 ≤ ‖boxAverage m (fun i => f (boxPoint i))‖ := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast (hm.trans_le hmn)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  let embed : (Fin r → Fin m) ↪ (Fin r → Fin n) :=
    ⟨fun i j => Fin.castLE hmn (i j), fun _ _ h => funext fun j => Fin.ext (congrArg (fun i : Fin n => i.val) (congrFun h j))⟩
  let P := (Finset.univ : Finset (Fin r → Fin m)).map embed
  let fₙ (i : Fin r → Fin n) := f (boxPoint i)
  let fₘ (i : Fin r → Fin m) := f (boxPoint i)
  have hhead : ∑ i ∈ P, fₙ i = ∑ i, fₘ i := by
    dsimp only [P]
    rw [Finset.sum_map]
    rfl
  have hpart : (∑ i ∈ Finset.univ \ P, fₙ i) + ∑ i, fₘ i = ∑ i, fₙ i := by
    rw [← hhead, Finset.sum_sdiff (Finset.subset_univ _)]
  have hcard : ((Finset.univ \ P).card : ℝ) = (n : ℝ) ^ r - (m : ℝ) ^ r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Nat.cast_sub
      (Finset.card_le_card (Finset.subset_univ P))]
    simp [P]
  have hcardBound : ((Finset.univ \ P).card : ℝ) * Q ≤ (n : ℝ) ^ r * (δ / 2) := by
    have h1 : |(1 : ℝ) - (m : ℝ) / n| = 1 - (m : ℝ) / n :=
      abs_of_nonneg (sub_nonneg.mpr ((div_le_one₀ hn).2 hmn'))
    have hprod := product_difference_le (Finset.univ : Finset (Fin r))
      (fun _ => (1 : ℝ)) (fun _ => (m : ℝ) / n) (1 - (m : ℝ) / n)
      (fun _ _ => by norm_num) (fun _ _ => by
        rw [abs_of_nonneg (by positivity)]
        exact (div_le_one₀ hn).2 hmn')
      (fun _ _ => h1.le)
    simp [div_pow, h1] at hprod
    have hpow : (m : ℝ) ^ r ≤ (n : ℝ) ^ r := pow_le_pow_left₀ hm'.le hmn' _
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one₀ (pow_pos hn _)).2 hpow))] at hprod
    have heq : 1 - (m : ℝ) ^ r / (n : ℝ) ^ r = ((n : ℝ) ^ r - (m : ℝ) ^ r) / (n : ℝ) ^ r := by
      rw [sub_div, div_self (pow_pos hn _).ne']
    have hsmall' : (r : ℝ) * (1 - (m : ℝ) / n) * Q ≤ δ / 2 := by
      rw [show 1 - (m : ℝ) / n = ((n : ℝ) - m) / n by field_simp]
      rw [show (r : ℝ) * (((n : ℝ) - m) / n) * Q = ((r : ℝ) * ((n : ℝ) - m) * Q) / n by ring]
      exact (div_le_iff₀ hn).mpr (by simpa [mul_comm] using hsmall)
    have h := (mul_le_mul_of_nonneg_right hprod hQ).trans hsmall'
    rw [heq, div_mul_eq_mul_div] at h
    rw [hcard]
    simpa only [mul_comm ((n : ℝ) ^ r)] using (div_le_iff₀ (pow_pos hn r)).mp h
  have htail : ‖∑ i ∈ Finset.univ \ P, fₙ i‖ ≤ (n : ℝ) ^ r * (δ / 2) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hf (boxPoint i)).trans ?_)
    simpa using hcardBound
  have hnorm (l : ℕ) (hl : 0 < l) :
      ‖boxAverage l (fun i : Fin r → Fin l => f (boxPoint i))‖ =
        ‖∑ i : Fin r → Fin l, f (boxPoint i)‖ / (l : ℝ) ^ r := by
    unfold boxAverage finiteAverage
    rw [Finset.expect_eq_sum_div_card, norm_div]
    simp
  rw [hnorm n (hm.trans_le hmn)] at hmean
  rw [hnorm m hm]
  apply (le_div_iff₀ (pow_pos hm' _)).2
  have h := (le_div_iff₀ (pow_pos hn _)).1 hmean
  have ht := (norm_add_le (∑ i ∈ Finset.univ \ P, fₙ i) (∑ i, fₘ i))
  rw [hpart] at ht
  change δ * (n : ℝ) ^ r ≤ ‖∑ i, fₙ i‖ at h
  have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm'.le hmn' r)
    (div_nonneg hδ (by norm_num) : 0 ≤ δ / 2)
  change δ / 2 * (m : ℝ) ^ r ≤ ‖∑ i, fₘ i‖
  linarith

private theorem some_progression_mean {r q l t : ℕ} (ht : 0 < t) (hq : 0 < q)
    (f : ZPoint r → ℂ) (δ : ℝ)
    (h : δ ≤ ‖boxAverage (t * l * q) (fun i : Fin r → Fin (t * l * q) => f (boxPoint i))‖) :
    ∃ (a : Fin r → Fin t × Fin q),
      δ ≤ ‖boxAverage l fun i =>
        f (progressionPoint (fun j => ((a j).2.val : ℤ) + 1 + (q : ℤ) * (l : ℤ) * (a j).1.val) q i)‖ := by
  classical
  letI : NeZero t := ⟨ht.ne'⟩
  letI : NeZero q := ⟨hq.ne'⟩
  let e₁ : (Fin t × Fin q) × Fin l ≃ Fin (t * l * q) :=
    (Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
        ((Equiv.prodAssoc _ _ _).symm.trans
          ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv)))
  let e : ((Fin r → Fin t × Fin q) × (Fin r → Fin l)) ≃ (Fin r → Fin (t * l * q)) :=
    (Equiv.arrowProdEquivProdArrow (Fin r) _ _).symm.trans (Equiv.piCongrRight fun _ => e₁)
  let g (a : Fin r → Fin t × Fin q) (i : Fin r → Fin l) :=
    f (progressionPoint (fun j => ((a j).2.val : ℤ) + 1 + (q : ℤ) * (l : ℤ) * (a j).1.val) q i)
  have heq (a : Fin r → Fin t × Fin q) (i : Fin r → Fin l) :
      boxPoint (e (a, i)) = progressionPoint
        (fun j => ((a j).2.val : ℤ) + 1 + (q : ℤ) * (l : ℤ) * (a j).1.val) q i := by
    funext j
    simp [e, e₁, boxPoint, progressionPoint, finProdFinEquiv]
    ring
  have hmean : boxAverage (t * l * q) (fun i => f (boxPoint i)) =
      Finset.univ.expect (fun a => boxAverage l (g a)) := by
    unfold boxAverage finiteAverage
    rw [← Finset.expect_product']
    exact Fintype.expect_equiv e.symm _ _ (fun i => by
      obtain ⟨ai, rfl⟩ := e.surjective i
      rw [e.symm_apply_apply]
      exact congrArg f (heq ai.1 ai.2))
  rw [hmean] at h
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty
    (h.trans (RCLike.norm_expect_le (K := ℝ)))
  exact ⟨a, ha⟩

open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem norm_le_lipschitzNorm
    {N : NilpotentLieGroup.{u,v}} {d k : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ)
    (hF : B.LipschitzObservable F) (D : ℝ)
    (hD : ∀ x y, B.quotientDistance x y ≤ D) :
    (∀ x, ‖F x‖ ≤ B.lipschitzNorm F) ∧
      (∀ x y, ‖F x - F y‖ ≤ B.lipschitzNorm F * B.quotientDistance x y) := by
  let K := {L : ℝ | 0 ≤ L ∧ ∀ x y, ‖F x - F y‖ ≤ L * B.quotientDistance x y}
  have hK : K.Nonempty := hF
  have hI : 0 ≤ sInf K := le_csInf hK fun _ h => h.1
  obtain ⟨L, hL, hb⟩ := hF
  let x₀ : M.Quotient := QuotientGroup.mk 1
  have hbd : BddAbove (Set.range fun x => ‖F x‖) := by
    refine ⟨L * D + ‖F x₀‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    calc
      ‖F x‖ = ‖(F x - F x₀) + F x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖F x - F x₀‖ + ‖F x₀‖ := norm_add_le _ _
      _ ≤ L * D + ‖F x₀‖ := add_le_add_left
        ((hb x x₀).trans (mul_le_mul_of_nonneg_left (hD x x₀) hL)) _
  have hsup (x) : ‖F x‖ ≤ ⨆ z, ‖F z‖ := le_ciSup hbd x
  have hn : 0 ≤ ⨆ z, ‖F z‖ := (norm_nonneg _).trans (hsup x₀)
  refine ⟨fun x => (hsup x).trans (le_add_of_nonneg_right hI), ?_⟩
  intro x y
  have hxy := quotientDistance_nonneg B x y
  have hmin : ‖F x - F y‖ ≤ sInf K * B.quotientDistance x y := by
    rcases hxy.eq_or_lt with h | h
    · simpa [← h] using hb x y
    · apply (div_le_iff₀ h).mp
      exact le_csInf hK fun b hb => (div_le_iff₀ h).mpr (hb.2 x y)
  exact hmin.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hn) hxy)

private theorem residue_progression {r q l : ℕ} (b : ZPoint r) (i : Fin r → Fin l) :
    residue q (progressionPoint b q i) = residue q b := by
  funext j
  simp [residue, progressionPoint]

private theorem norm_toReal_sub_le {r q l : ℕ} (b : ZPoint r) (i : Fin r → Fin l) :
    ‖toReal (progressionPoint b q i) - toReal b‖ ≤ (q : ℝ) * l := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  simp only [Pi.sub_apply, toReal, progressionPoint, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ) * (i j).val)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (i j).isLt.le) (by positivity)

private theorem norm_toReal_le {r n : ℕ} (b : ZPoint r)
    (hb : ∀ j, 1 ≤ b j ∧ b j ≤ (n : ℤ)) : ‖toReal b‖ ≤ (n : ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  simp only [toReal, Real.norm_eq_abs]
  rw [abs_of_nonneg (by exact_mod_cast (zero_le_one.trans (hb j).1))]
  exact_mod_cast (hb j).2

private theorem progression_in_box {r q l t n : ℕ} (h : t * l * q ≤ n)
    (a : Fin r → Fin t × Fin q) (i : Fin r → Fin l) (j : Fin r) :
    let b : ZPoint r := fun j => ((a j).2.val : ℤ) + 1 + (q : ℤ) * (l : ℤ) * (a j).1.val
    1 ≤ progressionPoint b q i j ∧ progressionPoint b q i j ≤ (n : ℤ) := by
  dsimp [progressionPoint]
  have ht : (a j).1.val < t := (a j).1.isLt
  have hq : (a j).2.val < q := (a j).2.isLt
  have hl : (i j).val < l := (i j).isLt
  have hidx : l * (a j).1.val + (i j).val + 1 ≤ l * t := by
    have hh := Nat.mul_le_mul_left l (Nat.succ_le_of_lt ht)
    rw [Nat.mul_succ] at hh
    omega
  have hu : q * (l * (a j).1.val + (i j).val + 1) ≤ n := by
    calc
      _ ≤ q * (l * t) := Nat.mul_le_mul_left q hidx
      _ = t * l * q := by ring
      _ ≤ n := h
  constructor
  · have h₁ : (0 : ℤ) ≤ ((a j).2.val : ℤ) := by positivity
    have h₂ : (0 : ℤ) ≤ (q : ℤ) * (l : ℤ) * (a j).1.val := by positivity
    have h₃ : (0 : ℤ) ≤ (q : ℤ) * (i j).val := by positivity
    omega
  · exact_mod_cast (show (a j).2.val + 1 + q * l * (a j).1.val + q * (i j).val ≤ n from
      calc
        _ ≤ q + q * l * (a j).1.val + q * (i j).val := by omega
        _ = q * (l * (a j).1.val + (i j).val + 1) := by ring
        _ ≤ n := hu)

set_option maxHeartbeats 2000000 in
theorem freeze : freezeStatement.{u,v} := by
  intro s k r C₀
  obtain ⟨cp, hp⟩ := period.{u,v} s k r C₀
  obtain ⟨cs, hsm⟩ := smoothVariation.{u,v} s k r C₀
  obtain ⟨cb, hbox⟩ := Grids.fundamentalBox.{u,v} s k
  let c := max C₀ (max cp cs)
  let C := c + (r + 12)
  refine ⟨C, ?_⟩
  intro N d n M B A H ε w γ F hs hA hd hB _ _ hε hγ hF hFn hlong havg
  classical
  let Q := InvSizeSpec.Q A c
  have hQ : 2 ≤ Q := by
    have h := Real.add_one_le_exp (A ^ c)
    change 2 ≤ Real.exp (A ^ c)
    have hp : 1 ≤ A ^ c := one_le_pow₀ (by linarith)
    linarith
  have hQp : 0 < Q := by linarith
  have hQc (j : ℕ) (hj : j ≤ c) : InvSizeSpec.Q A j ≤ Q := q_mono A hA hj
  have hQ₀ := hQc C₀ (le_max_left _ _)
  have hQcp := hQc cp ((le_max_left _ _).trans (le_max_right _ _))
  have hQcs := hQc cs ((le_max_right _ _).trans (le_max_right _ _))
  have hQC : Q ^ (r + 12) ≤ InvSizeSpec.Q A C := q_pow_le A hA c _
  have hqp (j : ℕ) (hj : j ≤ r + 12) : Q ^ j ≤ InvSizeSpec.Q A C :=
    (pow_le_pow_right₀ (by linarith) hj).trans hQC
  have hn : Q ^ (r + 12) ≤ (n : ℝ) := hQC.trans
    ((Real.le_log_iff_exp_le (by exact_mod_cast hlong.1)).mp hlong.2)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hlong.1
  obtain ⟨q, a, hq, hqB, hrep, ⟨D, hD, hDB, hden⟩, hsz⟩ :=
    hp N d M B A γ hs hA hd hB hγ
  have hqQ : (q : ℝ) ≤ Q := hqB.trans hQcp
  let height := ⌈InvSizeSpec.Q A C₀⌉₊
  have hheight := (budget_at_ceiling A hA d C₀ hd).1
  have hbasis : ChartSpec.RationalBasis B.basis height := rational_basis_at_ceiling B A C₀ C₀ hA le_rfl hB
  have hdiam := (hbox N d height M B hs hheight hbasis).2.2
  obtain ⟨hFabs, hFlip⟩ := norm_le_lipschitzNorm B F hF _ hdiam
  let f (x : ZPoint r) :=
    F (QuotientGroup.mk (ε.eval (toReal x) * w.eval (toReal x) * γ.eval (toReal x)))
  have hf (x) : ‖f x‖ ≤ Q := (hFabs _).trans (hFn.trans hQ₀)
  let t := ⌈Q ^ 5⌉₊
  have htlo : Q ^ 5 ≤ (t : ℝ) := Nat.le_ceil _
  have hthi : (t : ℝ) ≤ Q ^ 6 := by
    have ht := Nat.ceil_lt_add_one (show 0 ≤ Q ^ 5 by positivity)
    have hP : 1 ≤ Q ^ 5 := one_le_pow₀ (by linarith)
    calc
      (t : ℝ) ≤ Q ^ 5 + 1 := ht.le
      _ ≤ Q ^ 5 + Q ^ 5 := by linarith
      _ ≤ Q ^ 6 := by rw [pow_succ]; nlinarith
  have ht : 0 < t := by exact_mod_cast (lt_of_lt_of_le (pow_pos hQp 5) htlo)
  let l := n / (t * q)
  let m := t * l * q
  have hdiv : m + n % (t * q) = n := by
    simpa [m, l, mul_comm, mul_left_comm, mul_assoc, add_comm] using (Nat.mod_add_div n (t * q))
  have hmn : m ≤ n := by omega
  have htail : (n : ℝ) - m ≤ Q ^ 7 := by
    have hrm := Nat.mod_lt n (Nat.mul_pos ht hq)
    have he : (m : ℝ) + (n % (t * q) : ℕ) = (n : ℝ) := by exact_mod_cast hdiv
    have hrm' : ((n % (t * q) : ℕ) : ℝ) ≤ (t : ℝ) * (q : ℝ) := by exact_mod_cast hrm.le
    have hu : (t : ℝ) * (q : ℝ) ≤ Q ^ 7 := by
      rw [pow_succ]
      gcongr
    linarith
  have hlarge : Q ^ 8 ≤ (n : ℝ) :=
    (pow_le_pow_right₀ (by linarith) (by omega : 8 ≤ r + 12)).trans hn
  have hdouble : 2 * Q ^ 7 ≤ Q ^ 8 := by
    calc
      2 * Q ^ 7 ≤ Q * Q ^ 7 := mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = Q ^ 8 := by ring
  have hhalf : (n : ℝ) / 2 ≤ m := by
    linarith
  have hm : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  have hl : 0 < l := by
    by_contra! hl
    simp [m, Nat.eq_zero_of_le_zero hl] at hm
  have hscale : (n : ℝ) / InvSizeSpec.Q A C ≤ (l : ℝ) := by
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have hh : (m : ℝ) ≤ (l : ℝ) * Q ^ 7 := by
      simp only [m, Nat.cast_mul]
      rw [show (t : ℝ) * l * q = l * ((t : ℝ) * q) by ring]
      gcongr <;> rw [pow_succ] <;> gcongr
    have h2 := hdouble.trans (hqp 8 (by omega))
    calc
      (n : ℝ) ≤ 2 * (m : ℝ) := by linarith
      _ ≤ (l : ℝ) * (2 * Q ^ 7) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hδ : (0 : ℝ) < 1 / Q := by positivity
  have havg' : 1 / Q ≤ ‖boxAverage n (fun i => f (boxPoint i))‖ :=
    (one_div_le_one_div_of_le (Real.exp_pos _) hQ₀).trans havg
  have htrim : (r : ℝ) * ((n : ℝ) - m) * Q ≤ (n : ℝ) * ((1 / Q) / 2) := by
    have hr : (r : ℝ) ≤ Q ^ r :=
      (by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le : (r : ℝ) ≤ (2 : ℝ) ^ r).trans
        (pow_le_pow_left₀ (by norm_num) hQ _)
    have hm' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hh : (r : ℝ) * ((n : ℝ) - m) * Q ≤ Q ^ (r + 8) := by
      rw [show r + 8 = r + 7 + 1 by omega, pow_succ, pow_add]
      gcongr
    have htail' : Q ^ (r + 9) * 2 ≤ (n : ℝ) := by
      refine le_trans ?_ ((pow_le_pow_right₀ (by linarith) (by omega : r + 10 ≤ r + 12)).trans hn)
      calc
        _ ≤ Q ^ (r + 9) * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
        _ = _ := (pow_succ Q (r + 9)).symm
    apply hh.trans
    rw [div_div, mul_one_div]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← mul_assoc, ← pow_succ]
    exact htail'
  have hsub := box_mean_of_initial_subbox hm hmn f Q (1 / Q) hQp.le hδ.le hf htrim havg'
  obtain ⟨u, hu⟩ := some_progression_mean ht hq f _ hsub
  let b : ZPoint r := fun j => ((u j).2.val : ℤ) + 1 + (q : ℤ) * (l : ℤ) * (u j).1.val
  have hb (i : Fin r → Fin l) (j : Fin r) :
      1 ≤ progressionPoint b q i j ∧ progressionPoint b q i j ≤ (n : ℤ) :=
    progression_in_box hmn u i j
  let zero : Fin r → Fin l := fun _ => ⟨0, hl⟩
  have hb₀ (j : Fin r) : 1 ≤ b j ∧ b j ≤ (n : ℤ) := by
    simpa [progressionPoint, zero] using hb zero j
  let g (i : Fin r → Fin l) :=
    F (QuotientGroup.mk (ε.eval (toReal b) * w.eval (toReal (progressionPoint b q i)) *
      a (residue q b)))
  have hvar := hsm N d n M B A ε hs hA hd hB hε
  have herror (i : Fin r → Fin l) : ‖f (progressionPoint b q i) - g i‖ ≤ (1 / Q) / 4 := by
    let x := progressionPoint b q i
    have heq : (QuotientGroup.mk (γ.eval (toReal x)) : M.Quotient) =
        QuotientGroup.mk (a (residue q b)) := (hrep x).trans
          (congrArg (fun j => QuotientGroup.mk (a j)) (residue_progression b i))
    have hfx : f x = F (QuotientGroup.mk
        (ε.eval (toReal x) * (w.eval (toReal x) * a (residue q b)))) := by
      have he := congrArg (fun y : M.Quotient => (ε.eval (toReal x) * w.eval (toReal x)) • y) heq
      exact congrArg F (by simpa only [MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc] using he)
    change ‖f x - g i‖ ≤ _
    let z := w.eval (toReal x) * a (residue q b)
    have hv := (hvar (toReal x) (toReal b) (norm_toReal_le x (hb i)) (norm_toReal_le b hb₀)).2 z
    have hv' : B.quotientDistance (QuotientGroup.mk (ε.eval (toReal x) * z))
        (QuotientGroup.mk (ε.eval (toReal b) * z)) ≤ Q * ((q : ℝ) * l / n) :=
      hv.trans (by gcongr; exact norm_toReal_sub_le b i)
    have hnonneg := quotientDistance_nonneg B (QuotientGroup.mk (ε.eval (toReal x) * z))
      (QuotientGroup.mk (ε.eval (toReal b) * z))
    have h1 : ‖f x - g i‖ ≤ Q * (Q * ((q : ℝ) * l / n)) := by
      rw [hfx]
      change ‖F (QuotientGroup.mk (ε.eval (toReal x) * z)) -
        F (QuotientGroup.mk (ε.eval (toReal b) * w.eval (toReal x) * a (residue q b)))‖ ≤ _
      rw [mul_assoc]
      exact (hFlip _ _).trans (mul_le_mul_of_nonneg_right (hFn.trans hQ₀) hnonneg |>.trans
        (mul_le_mul_of_nonneg_left hv' hQp.le))
    refine h1.trans ?_
    have htm : (t : ℝ) * ((q : ℝ) * l) ≤ n := by
      rw [show (t : ℝ) * ((q : ℝ) * l) = (m : ℝ) by simp [m]; ring]
      exact_mod_cast hmn
    have hr' : (q : ℝ) * l / n ≤ 1 / (t : ℝ) := by
      rw [div_le_div_iff₀ hnr (by positivity)]
      simpa [mul_comm] using htm
    calc
      _ ≤ Q * (Q * (1 / (t : ℝ))) := by gcongr
      _ ≤ Q * (Q * (1 / Q ^ 5)) := by gcongr
      _ ≤ (1 / Q) / 4 := by
        have hh : 4 ≤ Q ^ 2 := by nlinarith
        field_simp
        nlinarith [mul_nonneg (sub_nonneg.mpr hh) (pow_nonneg hQp.le 3)]
  have havgDiff : ‖boxAverage l (fun i => f (progressionPoint b q i)) - boxAverage l g‖ ≤ (1 / Q) / 4 := by
    have he : boxAverage l (fun i => f (progressionPoint b q i)) - boxAverage l g =
        boxAverage l (fun i => f (progressionPoint b q i) - g i) := by
      simp only [boxAverage, finiteAverage, Finset.expect_sub_distrib]
    rw [he]
    exact norm_boxAverage_le hl _ herror
  have hretain : (1 / Q) / 4 ≤ ‖boxAverage l g‖ := by
    have ht' := norm_sub_norm_le (boxAverage l (fun i => f (progressionPoint b q i))) (boxAverage l g)
    change (1 / Q) / 2 ≤ ‖boxAverage l (fun i => f (progressionPoint b q i))‖ at hu
    linarith
  have hout : Q ≤ InvSizeSpec.Q A C := by simpa using hqp 1 (by omega)
  refine ⟨q, l, a, b, ⟨hq, hqQ.trans hout, hrep, ⟨D, hD, hDB.trans (hQcp.trans hout), hden⟩,
    fun j => (hsz j).trans (hQcp.trans hout)⟩, hl, hscale, hb, ?_, ?_⟩
  · exact ((hvar (toReal b) (toReal b) (norm_toReal_le b hb₀) (norm_toReal_le b hb₀)).1.trans hQcs).trans hout
  · refine le_trans ?_ hretain
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (by
      refine le_trans ?_ (hqp 3 (by omega))
      have hh : 4 ≤ Q ^ 2 := by nlinarith
      calc Q * 4 ≤ Q * Q ^ 2 := by gcongr
           _ = Q ^ 3 := by ring)

open private conjugation_exp from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem exp_central_commute
    {N : NilpotentLieGroup.{u,v}} {s : ℕ}
    (hs : N.lowerCentral (s + 1) = ⊥) (Z : N.Algebra)
    (hZ : ∀ X : N.Algebra, ⁅Z, X⁆ = 0) (g : N.G) :
    Commute g (N.exp Z) := by
  have hs' : N.lowerCentral (s + 2) = ⊥ := by
    apply eq_bot_iff.mpr
    rw [← hs]
    exact LieModule.antitone_lowerCentralSeries ℝ N.Algebra N.Algebra (by omega)
  have hzero : LieAlgebra.ad ℝ N.Algebra (N.log g) Z = 0 := by
    change ⁅N.log g, Z⁆ = 0
    rw [← lie_skew (N.log g) Z, hZ, neg_zero]
  have hAdj := Bch.adjoint N (s + 1) hs' (N.log g) Z
  change ExpDerivative.adjoint N (N.exp (N.log g)) Z = _ at hAdj
  rw [(Bch.diffeomorphism N).2.1 g] at hAdj
  have hfix : ExpDerivative.adjoint N g Z = Z := by
    rw [hAdj, Finset.sum_range_succ']
    simp [pow_succ, Module.End.mul_apply, hzero]
  have hc := conjugation_exp g Z
  rw [hfix] at hc
  change g * N.exp Z = N.exp Z * g
  calc
    _ = (g * N.exp Z * g⁻¹) * g := by simp [mul_assoc]
    _ = _ := by rw [hc]

/-- Pull back across the middle group's realization using the actual
intersection with the conjugated lattice. -/
private theorem pullback_observable
    {N P : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} {Y : FilteredNilmanifold P k}
    (f : P.G →* N.G) (ε₀ a : N.G) (F : M.Quotient → ℂ)
    (hlat : ∀ y, y ∈ Y.lattice → a⁻¹ * f y * a ∈ M.lattice) :
    ∃ F₀ : Y.Quotient → ℂ, ∀ y,
      F₀ (QuotientGroup.mk y) = F (QuotientGroup.mk (ε₀ * f y * a)) := by
  refine ⟨Quotient.lift (fun y : P.G => F (QuotientGroup.mk (ε₀ * f y * a))) ?_, fun _ => rfl⟩
  intro x y h
  apply congrArg F
  apply QuotientGroup.eq.mpr
  have hm := hlat (x⁻¹ * y) (QuotientGroup.eq.mp (Quotient.sound h))
  simpa [mul_assoc] using hm

/-- Restriction pulls back the same real character on the surviving central
space and is integral on its twisted periods. -/
theorem pullback_verticalFrequency
    {N P : NilpotentLieGroup.{u,v}} {s k : ℕ}
    {M : FilteredNilmanifold N k} {Y : FilteredNilmanifold P k}
    (hs : N.lowerCentral (s + 1) = ⊥)
    (f : P.G →* N.G) (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra) (hJ : Function.Injective J)
    (hExp : ∀ Z, f (P.exp Z) = N.exp (J Z))
    (ε₀ a : N.G) (F : M.Quotient → ℂ) (F₀ : Y.Quotient → ℂ)
    (hlat : ∀ y, y ∈ Y.lattice → a⁻¹ * f y * a ∈ M.lattice)
    (hF₀ : ∀ y, F₀ (QuotientGroup.mk y) = F (QuotientGroup.mk (ε₀ * f y * a)))
    (T : Submodule ℝ N.Algebra) (η : T →ₗ[ℝ] ℝ)
    (hF : InvPolySpec.HasVerticalFrequency M η F) :
    let S := T.comap J.toLinearMap
    let ξ : S →ₗ[ℝ] ℝ := η.comp (J.toLinearMap.restrict (p := S) (q := T) (fun _ h => h))
    InvPolySpec.HasVerticalFrequency Y ξ F₀ := by
  intro S ξ
  have hcentral (Z : S) (g : N.G) : Commute g (N.exp (J (Z : P.Algebra))) :=
    exp_central_commute hs _ (hF.1 ⟨J (Z : P.Algebra), Z.property⟩) g
  refine ⟨?_, ?_, ?_⟩
  · intro Z X
    apply hJ
    rw [J.map_lie, map_zero]
    exact hF.1 ⟨J (Z : P.Algebra), Z.property⟩ (J X)
  · intro Z hZ
    have h := hlat (P.exp (Z : P.Algebra)) hZ
    rw [hExp, mul_assoc, ← (hcentral Z a).eq, inv_mul_cancel_left] at h
    exact hF.2.1 ⟨J (Z : P.Algebra), Z.property⟩ h
  · intro Z x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    rw [MulAction.Quotient.smul_mk]
    change F₀ (QuotientGroup.mk (P.exp (Z : P.Algebra) * y)) =
      additivePhase (ξ Z) * F₀ (QuotientGroup.mk y)
    rw [hF₀, hF₀, map_mul, hExp, ← mul_assoc ε₀, (hcentral Z ε₀).eq]
    have he := hF.2.2 ⟨J (Z : P.Algebra), Z.property⟩ (QuotientGroup.mk (ε₀ * f y * a))
    rw [MulAction.Quotient.smul_mk, smul_eq_mul] at he
    have hξ : ξ Z = η ⟨J (Z : P.Algebra), Z.property⟩ := rfl
    rw [hξ]
    simpa only [mul_assoc] using he

private theorem adjoint_map_lie {N : NilpotentLieGroup.{u,v}} (a : N.G)
    (X Y : N.Algebra) :
    ExpDerivative.adjoint N a ⁅X, Y⁆ =
      ⁅ExpDerivative.adjoint N a X, ExpDerivative.adjoint N a Y⁆ := by
  let A := ExpDerivative.adjoint N a
  have hx := ExpDerivative.hasDerivAt_adjoint_exp_zero N X Y
  let AC : N.Model →L[ℝ] N.Model := A
  have h₁ := AC.hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hx
  have h₂ := ExpDerivative.hasDerivAt_adjoint_exp_zero N (A X) (A Y)
  have he (t : ℝ) : A (ExpDerivative.adjoint N (N.exp (t • X)) Y) =
      ExpDerivative.adjoint N (N.exp (t • A X)) (A Y) := by
    have hconj : N.exp (t • A X) * a = a * N.exp (t • X) := by
      rw [← A.map_smul, ← conjugation_exp]
      simp [mul_assoc]
    change A (ExpDerivative.adjoint N (N.exp (t • X)) Y) =
      ExpDerivative.adjoint N (N.exp (t • A X)) (A Y)
    have hL := congrArg (fun g => ExpDerivative.adjoint N g Y) hconj
    simpa [A, ExpDerivative.adjoint_mul] using hL.symm
  have he' : (fun t : ℝ => (show N.Model from ExpDerivative.adjoint N
      (N.exp (t • A X)) (A Y))) =
      AC ∘ (fun t : ℝ => (show N.Model from ExpDerivative.adjoint N (N.exp (t • X)) Y)) :=
    funext fun t => (he t).symm
  rw [← he'] at h₁
  exact h₁.unique h₂

/-- Conjugation on the Lie algebra with inverse induced by the inverse group
element. -/
private def conjugationLieEquiv {N : NilpotentLieGroup.{u,v}} (a : N.G) :
    N.Algebra ≃ₗ⁅ℝ⁆ N.Algebra where
  toFun := ExpDerivative.adjoint N a
  invFun := ExpDerivative.adjoint N a⁻¹
  map_add' := (ExpDerivative.adjoint N a).map_add
  map_smul' := (ExpDerivative.adjoint N a).map_smul
  left_inv X := by
    have h := congrArg (fun f : N.Algebra →L[ℝ] N.Algebra => f X)
      (ExpDerivative.adjoint_mul N a⁻¹ a)
    simpa using h.symm
  right_inv X := by
    have h := congrArg (fun f : N.Algebra →L[ℝ] N.Algebra => f X)
      (ExpDerivative.adjoint_mul N a a⁻¹)
    simpa using h.symm
  map_lie' {X Y} := adjoint_map_lie a X Y

private theorem conjugation_preserves_layer
    {N : NilpotentLieGroup.{u,v}} {k : ℕ} (M : FilteredNilmanifold N k)
    (a y : N.G) (i : ℕ) : a * y * a⁻¹ ∈ M.layer i ↔ y ∈ M.layer i := by
  have hnormal : (M.layer i).Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    apply top_unique
    apply Subgroup.le_normalizer_iff_commutator_le_right.mpr
    simpa only [← M.layer_zero, zero_add] using M.commutator_le 0 i
  constructor
  · intro h
    simpa [mul_assoc] using hnormal.conj_mem _ h a⁻¹
  · intro h
    exact hnormal.conj_mem _ h a

open private height_divInt_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RationalOps

private theorem entry_height_of_denominator {x H : ℝ} {D : ℕ}
    (hH : 1 ≤ H) (hD : 0 < D) (hDH : (D : ℝ) ≤ H) (hx : |x| ≤ H)
    (h : ∃ z : ℤ, (D : ℝ) * x = z) :
    RationalEntryHeightAtMost x (H ^ 2) := by
  obtain ⟨z, hz⟩ := h
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨Rat.divInt z D, ?_, ?_⟩
  · rw [Rat.cast_divInt, Int.cast_natCast, ← hz, mul_div_cancel_left₀ _ hD'.ne']
  · have hh := height_divInt_le (a := z) (b := (D : ℤ)) (by exact_mod_cast hD.ne')
    have hh' : (rationalHeight (Rat.divInt z D) : ℝ) ≤ ((max z.natAbs D : ℕ) : ℝ) := by
      exact_mod_cast (show rationalHeight (Rat.divInt z D) ≤ max z.natAbs D by exact hh)
    refine hh'.trans ?_
    rw [Nat.cast_max]
    apply max_le
    · rw [Nat.cast_natAbs, Int.cast_abs, ← hz, abs_mul, abs_of_nonneg hD'.le, pow_two]
      exact mul_le_mul hDH hx (abs_nonneg _) (by linarith)
    · exact hDH.trans (by nlinarith)

private theorem bounded_map_output_height {ι : Type} [Fintype ι] {d H P C : ℕ}
    {F : (ι → ℝ) → Fin d → ℝ} (hF : ChartSpec.BoundedMap d H P C F)
    (x : ι → ℝ) (hx : ‖x‖ ≤ H) (D : ℕ) (hD : 0 < D)
    (hDx : ∀ j, ∃ z : ℤ, (D : ℝ) * x j = z)
    (K : ℝ) (hK : 1 ≤ K) (hDK : (D : ℝ) ≤ K)
    (hBudget : (GridsSpec.budget d H C : ℝ) ≤ K) :
    ∀ i, RationalEntryHeightAtMost (F x i) (K ^ (2 * (P + 1))) := by
  classical
  obtain ⟨p, hp, _, ⟨T, hT, hTBound, hcoeff⟩, hEval, hNorm⟩ := hF
  choose z hz using hDx
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hx' : (fun j => (z j : ℝ) / (D : ℝ)) = x := by
    funext j
    exact (div_eq_iff hD').mpr (by rw [← hz, mul_comm])
  intro i
  choose c hc using hcoeff i
  obtain ⟨f, hf, _⟩ := coordinate_polynomial_integral (p i) T D P hT hD (hp i) c hc
  have hTD : ((T * D ^ P : ℕ) : ℝ) ≤ K ^ (P + 1) := by
    push_cast
    rw [pow_succ' K P]
    exact mul_le_mul ((by exact_mod_cast hTBound : (T : ℝ) ≤ GridsSpec.budget d H C).trans hBudget)
      (pow_le_pow_left₀ (by positivity) hDK _) (by positivity) (by linarith)
  have hFsize : |F x i| ≤ K ^ (P + 1) := by
    have h' := ((pi_norm_le_iff_of_nonneg (by positivity)).mp (hNorm x hx).1 i)
    rw [Real.norm_eq_abs] at h'
    exact (h'.trans hBudget).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hK (show 1 ≤ P + 1 by omega))
  have he : ((T * D ^ P : ℕ) : ℝ) * F x i = (f z : ℝ) := by
    simpa only [hx', ← hEval x i, Nat.cast_mul, Nat.cast_pow] using hf z
  rw [mul_comm, pow_mul]
  exact entry_height_of_denominator (one_le_pow₀ hK) (Nat.mul_pos hT (pow_pos hD _))
    hTD hFsize ⟨f z, he⟩

private theorem adjoint_coordinate_height
    {N : NilpotentLieGroup.{u,v}} {d H D P C : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (a : N.G)
    (hH : 1 ≤ H) (hD : 0 < D) (ha : ‖ChartSpec.logCoords b a‖ ≤ H)
    (hden : ChartSpec.logCoords b a ∈ GridsSpec.DenominatorGrid d D)
    (hF : ChartSpec.BoundedMap d H P C (fun (x : Fin 2 × Fin d → ℝ) j =>
      b.repr (ExpDerivative.adjoint N
        (N.exp (ChartSpec.fromCoords b (fun i => x (0, i))))
        (ChartSpec.fromCoords b (fun i => x (1, i)))) j))
    (K : ℝ) (hK : 1 ≤ K) (hDK : (D : ℝ) ≤ K)
    (hbudget : (GridsSpec.budget d H C : ℝ) ≤ K) (i j : Fin d) :
    RationalEntryHeightAtMost (b.repr (ExpDerivative.adjoint N a (b j)) i)
      (K ^ (2 * (P + 1))) := by
  classical
  let x (p : Fin 2 × Fin d) := if p.1 = 0 then ChartSpec.logCoords b a p.2
    else b.repr (b j) p.2
  have hx : ‖x‖ ≤ (H : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro p
    by_cases hp : p.1 = 0
    · simpa [x, hp] using (pi_norm_le_iff_of_nonneg (by positivity)).mp ha p.2
    · have : (1 : ℝ) ≤ H := by exact_mod_cast hH
      by_cases hj : j = p.2 <;> simp [x, hp, Module.Basis.repr_self, Finsupp.single_apply, hj, this]
  have hDx (p) : ∃ z : ℤ, (D : ℝ) * x p = z := by
    by_cases hp : p.1 = 0
    · simpa only [x, hp, if_true] using hden p.2
    · by_cases hj : j = p.2
      · exact ⟨D, by simp [x, hp, Module.Basis.repr_self, Finsupp.single_apply, hj]⟩
      · exact ⟨0, by simp [x, hp, Module.Basis.repr_self, Finsupp.single_apply, hj]⟩
  have h := bounded_map_output_height hF x hx D hD hDx K hK hDK hbudget i
  have hx0 : ChartSpec.fromCoords b (fun i => x (0, i)) = N.log a :=
    fromCoords_repr b _
  have hx1 : ChartSpec.fromCoords b (fun i => x (1, i)) = b j := by
    simpa only [x, show (1 : Fin 2) ≠ 0 by decide, if_false] using fromCoords_repr b (b j)
  change RationalEntryHeightAtMost
    (b.repr (ExpDerivative.adjoint N (N.exp (ChartSpec.fromCoords b (fun i => x (0, i))))
      (ChartSpec.fromCoords b (fun i => x (1, i)))) i) _ at h
  rwa [hx0, hx1, (Bch.diffeomorphism N).2.1] at h

private theorem conjugation_exp_image {N : NilpotentLieGroup.{u,v}}
    (a : N.G) (H : Subgroup N.G) (S : LieSubalgebra ℝ N.Algebra)
    (hS : (H : Set N.G) = N.exp '' (S : Set N.Algebra)) :
    ((H.map (MulAut.conj a).toMonoidHom : Subgroup N.G) : Set N.G) =
      N.exp '' (S.map (conjugationLieEquiv a).toLieHom : Set N.Algebra) := by
  ext g
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨Z, hZ, rfl⟩ := Set.mem_of_mem_of_subset hy hS.le
    refine ⟨conjugationLieEquiv a Z, ⟨Z, hZ, rfl⟩, ?_⟩
    exact (conjugation_exp a Z).symm
  · rintro ⟨Z, ⟨X, hX, rfl⟩, rfl⟩
    refine ⟨N.exp X, ?_, conjugation_exp a X⟩
    change N.exp X ∈ (H : Set N.G)
    rw [hS]
    exact ⟨X, hX, rfl⟩

/-- Transport the subgroup model back after applying the grid theorem to its
conjugate inside the original lattice. -/
private theorem transport_conjugated_subgroup
    {N P : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} {Y : FilteredNilmanifold P k}
    (a : N.G) (H U : Subgroup N.G)
    (hU : U = H.map (MulAut.conj a⁻¹).toMonoidHom)
    (f' : P.G ≃* U) (hf' : Continuous f') (hfs' : Continuous f'.symm)
    (J' : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (hExp : ∀ Z, (f' (P.exp Z) : N.G) = N.exp (J' Z))
    (hLattice : Y.lattice.map f'.toMonoidHom = M.lattice.subgroupOf U)
    (hLayer : ∀ i, (Y.layer i).map f'.toMonoidHom = (M.layer i).subgroupOf U) :
    ∃ (f : P.G ≃* H),
      Continuous f ∧ Continuous f.symm ∧
      (∀ y, (f y : N.G) = a * (f' y : N.G) * a⁻¹) ∧
      (∀ Z, (f (P.exp Z) : N.G) = N.exp (conjugationLieEquiv a (J' Z))) ∧
      (∀ y, y ∈ Y.lattice ↔ a⁻¹ * (f y : N.G) * a ∈ M.lattice) ∧
      (∀ i, (Y.layer i).map f.toMonoidHom = (M.layer i).subgroupOf H) := by
  have hUH : U.map (MulAut.conj a).toMonoidHom = H := by
    rw [hU, Subgroup.map_map]
    have he : (MulAut.conj a).toMonoidHom.comp (MulAut.conj a⁻¹).toMonoidHom = MonoidHom.id _ := by
      ext x
      simp [MulAut.conj_apply, mul_assoc]
    rw [he, Subgroup.map_id]
  let e := ((MulAut.conj a).subgroupMap U).trans (MulEquiv.subgroupCongr hUH)
  let f := f'.trans e
  have hf (y) : (f y : N.G) = a * (f' y : N.G) * a⁻¹ := rfl
  have hf₁ : Continuous f := by
    apply Continuous.subtype_mk
    exact (continuous_const.mul (continuous_subtype_val.comp hf')).mul continuous_const
  have hsinv (y : H) : ((e.symm y : U) : N.G) = a⁻¹ * (y : N.G) * a := by
    have h := congrArg Subtype.val (e.apply_symm_apply y)
    change a * ((e.symm y : U) : N.G) * a⁻¹ = (y : N.G) at h
    rw [← h]
    simp [mul_assoc]
  have hf₂ : Continuous f.symm := by
    have he : Continuous e.symm := by
      apply Continuous.subtype_mk
      exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).congr
        (fun y => (hsinv y).symm)
    exact hfs'.comp he
  refine ⟨f, hf₁, hf₂, hf, ?_, ?_, ?_⟩
  · intro Z
    rw [hf, hExp]
    exact conjugation_exp a (J' Z)
  · intro y
    rw [hf, show a⁻¹ * (a * (f' y : N.G) * a⁻¹) * a = (f' y : N.G) by simp [mul_assoc]]
    have he := Subgroup.mem_map_iff_mem (f := f'.toMonoidHom) f'.injective (K := Y.lattice) (x := y)
    rw [hLattice] at he
    exact he.symm
  · intro i
    ext y
    obtain ⟨z, rfl⟩ := f.surjective y
    have hmem := Subgroup.mem_map_iff_mem (f := f.toMonoidHom) f.injective
      (K := Y.layer i) (x := z)
    change f z ∈ (Y.layer i).map f.toMonoidHom ↔ z ∈ Y.layer i at hmem
    rw [hmem]
    change z ∈ Y.layer i ↔ (f z : N.G) ∈ M.layer i
    rw [hf, conjugation_preserves_layer]
    have he := Subgroup.mem_map_iff_mem (f := f'.toMonoidHom) f'.injective (K := Y.layer i) (x := z)
    rw [hLayer] at he
    exact he.symm

private theorem sum_products_height {m H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    (x y : Fin m → ℝ)
    (hx : ∀ j, RationalEntryHeightAtMost (x j) H)
    (hy : ∀ j, RationalEntryHeightAtMost (y j) K) :
    RationalEntryHeightAtMost (∑ j, x j * y j) (RationalOpsSpec.sumBound m (H * K)) := by
  choose a ha haB using hx
  choose b hb hbB using hy
  have hprod (j) : RationalOpsSpec.height (a j * b j) ≤ H * K := by
    apply (RationalOps.arithmetic (a j) (b j)).1.trans
    exact Nat.mul_le_mul (by exact_mod_cast haB j) (by exact_mod_cast hbB j)
  refine ⟨∑ j, a j * b j, ?_, ?_⟩
  · simp [ha, hb]
  · have h := (RationalOps.sumProduct (fun j => a j * b j) (H * K) (Nat.mul_pos hH hK) hprod).1
    change (RationalOpsSpec.height (∑ j, a j * b j) : ℝ) ≤ _
    exact_mod_cast (by simpa only [Fintype.card_fin] using h :
      RationalOpsSpec.height (∑ j, a j * b j) ≤ RationalOpsSpec.sumBound m (H * K))

private theorem controlled_linear_combination
    {N : NilpotentLieGroup.{u,v}} {d m H K : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (hH : 1 ≤ H) (hK : 1 ≤ K)
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : Module.Basis (Fin m) ℝ V) (L : V →ₗ[ℝ] N.Algebra) (x : V)
    (hx : ∀ j, RationalEntryHeightAtMost (c.repr x j) H)
    (hL : ∀ j i, RationalEntryHeightAtMost (b.repr (L (c j)) i) K)
    (i : Fin d) :
    RationalEntryHeightAtMost (b.repr (L x) i) (RationalOpsSpec.sumBound m (H * K)) := by
  have he : b.repr (L x) i = ∑ j, c.repr x j * b.repr (L (c j)) i := by
    calc
      _ = b.repr (L (∑ j, c.repr x j • c j)) i := by rw [c.sum_repr]
      _ = _ := by
        change b.coord i (L (∑ j, c.repr x j • c j)) = _
        simp only [map_sum, map_smul, smul_eq_mul]
        rfl
  rw [he]
  exact sum_products_height hH hK _ _ hx (fun j => hL j i)

/-- The ambient realization of the twisted subgroup in terms of the grid
construction on the conjugate inside the original lattice. -/
private theorem realize_twisted_subgroup
    {N : NilpotentLieGroup.{u,v}} {s k d H₀ : ℕ}
    (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
    (H : Subgroup N.G) (a : N.G)
    (hs : N.lowerCentral (s + 1) = ⊥)
    (hH₀ : 1 ≤ H₀) (hB : ChartSpec.RationalBasis B.basis H₀)
    (S : LieSubalgebra ℝ N.Algebra) (e : ℕ) (b : Module.Basis (Fin e) ℝ S)
    (hS : (H : Set N.G) = N.exp '' (S : Set N.Algebra))
    (hb : ∀ i j, RationalEntryHeightAtMost
      (B.basis.repr (conjugationLieEquiv a⁻¹ (b i : N.Algebra)) j) H₀)
    (C : ℕ)
    (hgrid : ∀ (S' : LieSubalgebra ℝ N.Algebra) (b' : Module.Basis (Fin e) ℝ S'),
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (b' i : N.Algebra) j) H₀) →
      ∃ (U : Subgroup N.G),
        (U : Set N.G) = N.exp '' (S' : Set N.Algebra) ∧
        ∃ (P : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold P k)
          (f' : P.G ≃* U) (L : P.Algebra ≃ₗ⁅ℝ⁆ S')
          (c : Module.Basis (Fin e) ℝ P.Algebra),
          Continuous f' ∧ Continuous f'.symm ∧ P.lowerCentral (s + 1) = ⊥ ∧
          (∀ Z, (f' (P.exp Z) : N.G) = N.exp (L Z : S')) ∧
          Y.lattice.map f'.toMonoidHom = M.lattice.subgroupOf U ∧
          (∀ i, (Y.layer i).map f'.toMonoidHom = (M.layer i).subgroupOf U) ∧
          GridsSpec.BoundedChange b' (c.map L.toLinearEquiv) (GridsSpec.budget d H₀ C) ∧
          GridsSpec.ControlledLattice Y c (GridsSpec.budget d H₀ C)) :
    ∃ (P : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold P k)
      (E : AdaptedIntegralBasis Y e) (f : P.G ≃* H)
      (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra),
      e ≤ d ∧ P.lowerCentral (s + 1) = ⊥ ∧ Continuous f ∧ Continuous f.symm ∧
      Function.Injective J ∧
      (∀ Z, (f (P.exp Z) : N.G) = N.exp (J Z)) ∧
      (∀ y, y ∈ Y.lattice ↔ a⁻¹ * (f y : N.G) * a ∈ M.lattice) ∧
      (∀ i, (Y.layer i).map f.toMonoidHom = (M.layer i).subgroupOf H) ∧
      ChartSpec.RationalBasis E.basis (GridsSpec.budget d H₀ C) ∧
      ∃ c₀ : Module.Basis (Fin e) ℝ S,
        (∀ i, (c₀ i : N.Algebra) = J (E.basis i)) ∧
        GridsSpec.BoundedChange b c₀
          (RationalOpsSpec.sumBound e ((GridsSpec.budget d H₀ C) ^ 2)) := by
  classical
  let A := conjugationLieEquiv a⁻¹
  let S' := S.map A.toLieHom
  let L₀ : S ≃ₗ⁅ℝ⁆ S' := S.equivMapOfInjective A.toLieHom A.injective
  let b' := b.map L₀.toLinearEquiv
  have hb' : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (b' i : N.Algebra) j) H₀ := by
    intro i j
    change RationalEntryHeightAtMost
      (B.basis.repr (conjugationLieEquiv a⁻¹ (b i : N.Algebra)) j) H₀
    exact hb i j
  obtain ⟨U, hUexp, P, Y, f', L, c, hf', hfs', hsP, hexp, hlat, hlay, hchg,
    _, _, _, E, hEchg, hE⟩ := hgrid S' b' hb'
  have hU : U = H.map (MulAut.conj a⁻¹).toMonoidHom := by
    apply SetLike.coe_injective
    rw [hUexp, conjugation_exp_image a⁻¹ H S hS]
  obtain ⟨f, hf, hfs, _, hExp, hLat, hLay⟩ :=
    transport_conjugated_subgroup a H U hU f' hf' hfs' (S'.incl.comp L.toLieHom)
      hexp hlat hlay
  let J := (conjugationLieEquiv a).toLieHom.comp (S'.incl.comp L.toLieHom)
  have hed : e ≤ d := by
    have hh := Submodule.finrank_le S.toSubmodule
    change Module.finrank ℝ S ≤ Module.finrank ℝ N.Algebra at hh
    rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis B.basis] at hh
    simpa using hh
  let K := GridsSpec.budget d H₀ C
  have hK : 1 ≤ K := by
    change 1 ≤ ((d + 2) * H₀) ^ ((d + 2) ^ (3 * C))
    exact Nat.one_le_pow _ _ (Nat.mul_pos (by omega) hH₀)
  have hA (X : S') : ((L₀.symm X : S) : N.Algebra) =
      conjugationLieEquiv a (X : N.Algebra) := by
    have he := congrArg Subtype.val (L₀.apply_symm_apply X)
    change A (↑(L₀.symm X)) = (X : N.Algebra) at he
    rw [← he]
    have h := (conjugationLieEquiv a).right_inv (↑(L₀.symm X))
    exact h.symm
  let c' := c.map L.toLinearEquiv
  let E' := E.basis.map L.toLinearEquiv
  let c₀ := E'.map L₀.symm.toLinearEquiv
  refine ⟨P, Y, E, f, J, hed, hsP, hf, hfs,
    (conjugationLieEquiv a).injective.comp (Subtype.val_injective.comp L.injective),
    hExp, hLat, hLay, hE, c₀, ?_, ?_⟩
  · intro i
    change ((L₀.symm (L (E.basis i)) : S) : N.Algebra) =
      conjugationLieEquiv a (L (E.basis i) : N.Algebra)
    exact hA (L (E.basis i))
  · have hChange : GridsSpec.BoundedChange b' E' (RationalOpsSpec.sumBound e (K ^ 2)) := by
      have heq (x : P.Algebra) (j : Fin e) : c'.repr (L.toLinearEquiv x) j = c.repr x j := by
        rw [show c' = c.map L.toLinearEquiv from rfl, Module.Basis.map_repr]
        change c.repr (L.toLinearEquiv.symm (L.toLinearEquiv x)) j = _
        rw [LinearEquiv.symm_apply_apply]
      have heq' (x : P.Algebra) (j : Fin e) : E'.repr (L.toLinearEquiv x) j = E.basis.repr x j := by
        rw [show E' = E.basis.map L.toLinearEquiv from rfl, Module.Basis.map_repr]
        change E.basis.repr (L.toLinearEquiv.symm (L.toLinearEquiv x)) j = _
        rw [LinearEquiv.symm_apply_apply]
      have helper (v w z : Module.Basis (Fin e) ℝ S')
          (hvw : ∀ i j, RationalEntryHeightAtMost (v.repr (w i) j) K)
          (hwz : ∀ i j, RationalEntryHeightAtMost (w.repr (z i) j) K) (i j) :
          RationalEntryHeightAtMost (v.repr (z i) j) (RationalOpsSpec.sumBound e (K ^ 2)) := by
        have he : v.repr (z i) j = ∑ t, w.repr (z i) t * v.repr (w t) j := by
          calc
            _ = v.repr (∑ t, w.repr (z i) t • w t) j := by rw [w.sum_repr]
            _ = _ := by
              change v.coord j (∑ t, w.repr (z i) t • w t) = _
              simp only [map_sum, map_smul, smul_eq_mul]
              rfl
        rw [he, pow_two]
        exact sum_products_height hK hK _ _ (hwz i) (fun t => hvw t j)
      constructor
      · exact fun i j => helper b' c' E' hchg.1
          (fun i j => by simpa only [E', Module.Basis.map_apply, heq] using hEchg.1 i j) i j
      · exact fun i j => helper E' c' b'
          (fun i j => by simpa only [c', Module.Basis.map_apply, heq'] using hEchg.2 i j)
          hchg.2 i j
    constructor
    · intro i j
      change RationalEntryHeightAtMost (b.repr (L₀.symm (E' i)) j) _
      have h := hChange.1 i j
      change RationalEntryHeightAtMost (b.repr (L₀.symm (E' i)) j) _ at h
      exact h
    · intro i j
      change RationalEntryHeightAtMost (E'.repr (L₀ (b i)) j) _
      exact hChange.2 i j


private theorem mk_lipschitzNorm_le
    {N : NilpotentLieGroup.{u,v}} {d k : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ) (S L : ℝ) (hL : 0 ≤ L)
    (hS : ∀ x, ‖F x‖ ≤ S) (hLip : ∀ x y, ‖F x - F y‖ ≤ L * B.quotientDistance x y) :
    B.LipschitzObservable F ∧ B.lipschitzNorm F ≤ S + L := by
  refine ⟨⟨L, hL, hLip⟩, ?_⟩
  unfold AdaptedIntegralBasis.lipschitzNorm
  have : Nonempty M.Quotient := ⟨QuotientGroup.mk 1⟩
  exact add_le_add (ciSup_le hS) (csInf_le ⟨0, fun _ hb => hb.1⟩ ⟨hL, hLip⟩)

/-- Bounds for the pullback via a homomorphism into the original lattice,
followed by a fixed left translation. -/
private theorem translated_pullback_lipschitz
    {N P : NilpotentLieGroup.{u,v}} {d e k : ℕ}
    {M : FilteredNilmanifold N k} {Y : FilteredNilmanifold P k}
    (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis Y e)
    (F : M.Quotient → ℂ) (F₀ : Y.Quotient → ℂ)
    (f : P.G →* N.G) (b : N.G)
    (hF₀ : ∀ y, F₀ (QuotientGroup.mk y) = F (QuotientGroup.mk (b * f y)))
    (Q R S : ℝ) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hF : ∀ x, ‖F x‖ ≤ Q)
    (hFL : ∀ x y, ‖F x - F y‖ ≤ Q * B.quotientDistance x y)
    (hR' : ∀ x y : P.G, B.quotientDistance (QuotientGroup.mk (f x)) (QuotientGroup.mk (f y)) ≤
      R * E.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y))
    (hS' : ∀ x y : M.Quotient, B.quotientDistance (b • x) (b • y) ≤ S * B.quotientDistance x y) :
    E.LipschitzObservable F₀ ∧ E.lipschitzNorm F₀ ≤ Q + Q * S * R := by
  refine mk_lipschitzNorm_le E F₀ Q _ (by positivity) ?_ ?_
  · intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    rw [hF₀]
    exact hF _
  · intro x y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    rw [hF₀, hF₀]
    have ha := hS' (QuotientGroup.mk (f x)) (QuotientGroup.mk (f y))
    rw [MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, smul_eq_mul] at ha
    calc
      _ ≤ Q * B.quotientDistance (QuotientGroup.mk (b * f x)) (QuotientGroup.mk (b * f y)) := hFL _ _
      _ ≤ Q * (S * B.quotientDistance (QuotientGroup.mk (f x)) (QuotientGroup.mk (f y))) :=
        mul_le_mul_of_nonneg_left ha hQ
      _ ≤ Q * (S * (R * E.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y))) := by
        gcongr
        exact hR' x y
      _ = _ := by ring

open private budget_base budget_mono_dim budget_mono_depth budget_comp from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsSubgroup

private theorem budget_mono_height {d H K C : ℕ} (h : H ≤ K) :
    GridsSpec.budget d H C ≤ GridsSpec.budget d K C :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_left (d + 2) h) _

private theorem budget_one_bounds {d m K : ℕ} (hK : 1 ≤ K) (hm : m ≤ d) :
    RationalOpsSpec.sumBound m (K ^ 2) ≤ GridsSpec.budget d K 1 := by
  let L := (d + 2) * K
  have hL : 0 < L := Nat.mul_pos (by omega) hK
  have hKL : K ≤ L := Nat.le_mul_of_pos_left _ (by omega)
  have hmL : max 1 m ≤ L := by
    apply max_le (Nat.succ_le_of_lt hL)
    exact hm.trans (Nat.le_add_right d 2 |>.trans (Nat.le_mul_of_pos_right _ hK))
  change max 1 m * (K ^ 2) ^ m ≤ L ^ ((d + 2) ^ 3)
  calc
    _ ≤ L * (L ^ 2) ^ m := Nat.mul_le_mul hmL (Nat.pow_le_pow_left (Nat.pow_le_pow_left hKL _) _)
    _ = L ^ (2 * m + 1) := by rw [← pow_mul, pow_succ, mul_comm]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right hL
      calc
        2 * m + 1 ≤ 2 * d + 1 := by omega
        _ ≤ (d + 2) * 2 := by rw [Nat.mul_comm]; omega
        _ ≤ (d + 2) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
        _ ≤ (d + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)

private theorem height_entry_abs_le {x K : ℝ} (h : RationalEntryHeightAtMost x K) :
    |x| ≤ K := by
  obtain ⟨q, rfl, hq⟩ := h
  have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have hnum : (q.num.natAbs : ℝ) ≤ (rationalHeight q : ℝ) := by
    exact_mod_cast (le_max_left q.num.natAbs q.den)
  calc
    |(q : ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
      rw [Rat.cast_def, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ q.den),
        Nat.cast_natAbs, Int.cast_abs]
    _ ≤ (q.num.natAbs : ℝ) := div_le_self (by positivity) hd
    _ ≤ K := hnum.trans hq

private def coordinateLinearMap
    {N P : NilpotentLieGroup.{u,v}} {d e : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (c : Module.Basis (Fin e) ℝ P.Algebra)
    (J : P.Algebra →ₗ[ℝ] N.Algebra) : (Fin e → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap (b.equivFun.toLinearMap.comp (J.comp c.equivFun.symm.toLinearMap))

private theorem coordinateLinearMap_norm_le
    {N P : NilpotentLieGroup.{u,v}} {d e : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (c : Module.Basis (Fin e) ℝ P.Algebra)
    (J : P.Algebra →ₗ[ℝ] N.Algebra) (K : ℝ) (hK : 0 ≤ K)
    (hJ : ∀ i j, RationalEntryHeightAtMost (b.repr (J (c i)) j) K) :
    ‖coordinateLinearMap b c J‖ ≤ (e : ℝ) * K := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have he : c.equivFun.symm x = ∑ i, x i • c i := by
    have he : c.equivFun (c.equivFun.symm x) = x := c.equivFun.apply_symm_apply x
    have hh := c.sum_repr (c.equivFun.symm x)
    change (∑ i, c.equivFun (c.equivFun.symm x) i • c i) = _ at hh
    rw [he] at hh
    exact hh.symm
  change ‖b.repr (J (c.equivFun.symm x)) j‖ ≤ _
  rw [he]
  change ‖b.coord j (J (∑ i, x i • c i))‖ ≤ _
  simp only [map_sum, map_smul, smul_eq_mul]
  calc
    _ ≤ ∑ i : Fin e, ‖x i * b.coord j (J (c i))‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin e, ‖x‖ * K := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Real.norm_eq_abs (b.coord j (J (c i)))]
      exact mul_le_mul (norm_le_pi_norm x i) (height_entry_abs_le (hJ i j)) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

/-- Rational conjugation on the ambient algebra has bounded coordinate height
in both directions, using one bound for the logarithm and its denominator. -/
theorem conjugation_height
    (s C₀ : ℕ) :
    ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ) (A : ℝ)
      (b : Module.Basis (Fin d) ℝ N.Algebra) (a : N.G) (D : ℕ),
      N.lowerCentral (s + 1) = ⊥ → 2 ≤ A → InvSizeSpec.ControlledCount A C₀ d →
      ChartSpec.RationalBasis b ⌈InvSizeSpec.Q A C₀⌉₊ →
      ‖ChartSpec.logCoords b a‖ ≤ InvSizeSpec.Q A C₀ →
      0 < D → (D : ℝ) ≤ InvSizeSpec.Q A C₀ →
      ChartSpec.logCoords b a ∈ GridsSpec.DenominatorGrid d D →
      ∀ i j,
        RationalEntryHeightAtMost (b.repr (ExpDerivative.adjoint N a (b i)) j) (InvSizeSpec.Q A C) ∧
        RationalEntryHeightAtMost (b.repr (ExpDerivative.adjoint N a⁻¹ (b i)) j) (InvSizeSpec.Q A C) := by
  obtain ⟨P, c, hAdj⟩ := Chart.adjoint.{u,v} s
  let cA := max C₀ ((C₀ + 4) * (3 * c + 1))
  refine ⟨cA + 2 * (P + 1), ?_⟩
  intro N d A b a D hs hA hd hb ha hD hDQ hden i j
  let height := ⌈InvSizeSpec.Q A C₀⌉₊
  obtain ⟨hH, hbudget⟩ := budget_at_ceiling A hA d C₀ hd
  let K := InvSizeSpec.Q A cA
  have hK : 1 ≤ K := q_one_le A hA _
  have hK₀ : InvSizeSpec.Q A C₀ ≤ K := q_mono A hA (le_max_left _ _)
  have hBudget : (GridsSpec.budget d height c : ℝ) ≤ K :=
    (hbudget c).trans (q_mono A hA (le_max_right _ _))
  have hMap : ChartSpec.BoundedMap d height P c (fun (x : Fin 2 × Fin d → ℝ) j =>
      b.repr (ExpDerivative.adjoint N
        (N.exp (ChartSpec.fromCoords b (fun i => x (0, i))))
        (ChartSpec.fromCoords b (fun i => x (1, i)))) j) :=
    hAdj N d height b hs hH hb
  have hinv : ChartSpec.logCoords b a⁻¹ = -ChartSpec.logCoords b a := by
    have h := (Bch.diffeomorphism N).1 (-N.log a)
    rw [exp_neg, (Bch.diffeomorphism N).2.1] at h
    ext j
    simp [ChartSpec.logCoords, h]
  have hInvDen : ChartSpec.logCoords b a⁻¹ ∈ GridsSpec.DenominatorGrid d D := by
    rw [hinv]
    intro j
    obtain ⟨z, hz⟩ := hden j
    exact ⟨-z, by simp [Pi.neg_apply, mul_neg, hz]⟩
  have hForward := adjoint_coordinate_height b a hH hD (ha.trans (Nat.le_ceil _))
    hden hMap K hK (hDQ.trans hK₀) hBudget j i
  have hBackward := adjoint_coordinate_height b a⁻¹ hH hD
    (by rw [hinv, norm_neg]; exact ha.trans (Nat.le_ceil _))
    hInvDen hMap K hK (hDQ.trans hK₀) hBudget j i
  have hFinal := q_pow_le A hA cA (2 * (P + 1))
  exact ⟨⟨hForward.choose, hForward.choose_spec.1, hForward.choose_spec.2.trans hFinal⟩,
    ⟨hBackward.choose, hBackward.choose_spec.1, hBackward.choose_spec.2.trans hFinal⟩⟩

private theorem rational_mul_log_bound {N : NilpotentLieGroup.{u,v}} {d H D C : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (x y : N.G)
    (hx : ‖ChartSpec.logCoords b x‖ ≤ H) (hy : ‖ChartSpec.logCoords b y‖ ≤ H)
    (h : ChartSpec.BoundedMap d H D C (fun (z : Fin 2 × Fin d → ℝ) =>
      ChartSpec.logCoords b
        (N.exp (ChartSpec.fromCoords b (fun i => z (0, i))) *
        N.exp (ChartSpec.fromCoords b (fun i => z (1, i)))))) :
    ‖ChartSpec.logCoords b (x * y)‖ ≤ GridsSpec.budget d H C := by
  let z (j : Fin 2 × Fin d) :=
    if j.1 = 0 then ChartSpec.logCoords b x j.2 else ChartSpec.logCoords b y j.2
  have hz : ‖z‖ ≤ (H : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    by_cases hj : j.1 = 0
    · simpa [z, hj] using (pi_norm_le_iff_of_nonneg (by positivity)).mp hx j.2
    · simpa [z, hj] using (pi_norm_le_iff_of_nonneg (by positivity)).mp hy j.2
  have h₁ : ChartSpec.fromCoords b (fun i => z (0, i)) = N.log x := fromCoords_repr b _
  have h₂ : ChartSpec.fromCoords b (fun i => z (1, i)) = N.log y := by
    have he : (fun i => z (1, i)) = ChartSpec.logCoords b y := by
      funext i
      simp only [z, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    rw [he]
    exact fromCoords_repr b (N.log y)
  obtain ⟨_, _, _, _, _, hnorm⟩ := h
  obtain ⟨hh, _⟩ := hnorm z hz
  change ‖ChartSpec.logCoords b
    (N.exp (ChartSpec.fromCoords b (fun i => z (0, i))) *
      N.exp (ChartSpec.fromCoords b (fun i => z (1, i))))‖ ≤ _ at hh
  rw [h₁, h₂, (Bch.diffeomorphism N).2.1 x, (Bch.diffeomorphism N).2.1 y] at hh
  exact hh

private theorem budget_scalar_factor {d K : ℕ} (hK : 1 ≤ K) :
    d * K ≤ GridsSpec.budget d K 1 := by
  change d * K ≤ ((d + 2) * K) ^ ((d + 2) ^ 3)
  exact (Nat.mul_le_mul_right K (by omega)).trans (Nat.le_self_pow (by positivity) _)

private theorem height_mono_real {x M N : ℝ} (h : M ≤ N) (hx : RationalEntryHeightAtMost x M) :
    RationalEntryHeightAtMost x N := ⟨hx.choose, hx.choose_spec.1, hx.choose_spec.2.trans h⟩


open private law_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.BchPolynomial

private theorem exp_add_in_abelian_subalgebra
    {N : NilpotentLieGroup.{u,v}} {s : ℕ}
    (hs : N.lowerCentral (s + 1) = ⊥)
    (T : LieSubalgebra ℝ N.Algebra)
    (hc : ∀ X Y : T, ⁅X, Y⁆ = 0) (X Y : T) :
    N.exp ((X + Y : T) : N.Algebra) = N.exp (X : N.Algebra) * N.exp (Y : N.Algebra) := by
  have ht : LieModule.IsTrivial T T := ⟨hc⟩
  have ht' := (LieModule.trivial_iff_lower_central_eq_bot (R := ℝ) (L := T) (M := T)).mp ht
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa only [NilpotentLieGroup.lowerCentral, Nat.add_sub_cancel] using hs
  have hl := BchPolynomial.naturality 1 s ht' hs' T.incl X Y
  rw [law_one] at hl
  calc
    _ = N.exp (BchPolynomialSpec.lawValue s (X : N.Algebra) (Y : N.Algebra)) :=
      congrArg N.exp hl
    _ = _ := BchPolynomial.exponential N s hs _ _

/-- An integral ordered basis of an abelian subgroup gives an ordinary
integer basis for its logarithmic period lattice. -/
private theorem periods_from_integral_subgroup_basis
    {N P : NilpotentLieGroup.{u,v}} {s k e : ℕ}
    {M : FilteredNilmanifold N k} {Y : FilteredNilmanifold P k}
    (hs : N.lowerCentral (s + 1) = ⊥)
    (T : LieSubalgebra ℝ N.Algebra)
    (hc : ∀ Z W : T, ⁅Z, W⁆ = 0)
    (U : Subgroup N.G) (f : P.G ≃* U) (L : P.Algebra ≃ₗ⁅ℝ⁆ T)
    (hExp : ∀ Z, (f (P.exp Z) : N.G) = N.exp (L Z : T))
    (hLat : Y.lattice.map f.toMonoidHom = M.lattice.subgroupOf U)
    (E : AdaptedIntegralBasis Y e) :
    let b := E.basis.map L.toLinearEquiv
    Set.range (fun z : Fin e → ℤ =>
      N.exp (b.equivFun.symm (fun i => (z i : ℝ)) : T)) =
      {y : N.G | y ∈ M.lattice ∧ N.log y ∈ T} := by
  classical
  intro b
  let η : Multiplicative T →* N.G :=
    { toFun X := N.exp (Multiplicative.toAdd X : T)
      map_one' := (ExpDerivative.exponential N).1.1
      map_mul' X Y := exp_add_in_abelian_subalgebra hs T hc X.toAdd Y.toAdd }
  have hOrder (x : Fin e → ℝ) : (f (orderedExponential (fun i => E.basis i) x) : N.G) =
      N.exp (b.equivFun.symm x : T) := by
    let φ := U.subtype.comp f.toMonoidHom
    change φ (List.ofFn (fun i : Fin e => P.exp (x i • E.basis i))).prod = _
    rw [map_list_prod, List.map_ofFn]
    have h (i : Fin e) : φ (P.exp (x i • E.basis i)) =
        η (Multiplicative.ofAdd (x i • b i)) := by
      change (f (P.exp (x i • E.basis i)) : N.G) =
        N.exp ((x i • b i : T) : N.Algebra)
      rw [hExp, map_smul]
      rfl
    have he : (List.ofFn (fun i : Fin e => φ (P.exp (x i • E.basis i)))).prod =
        (List.ofFn (fun i : Fin e => η (Multiplicative.ofAdd (x i • b i)))).prod :=
      congrArg (fun g : Fin e → N.G => (List.ofFn g).prod) (funext h)
    change (List.ofFn (fun i : Fin e => φ (P.exp (x i • E.basis i)))).prod = _
    rw [he]
    have hm : (List.ofFn (fun i : Fin e => Multiplicative.ofAdd (x i • b i))).map η =
        List.ofFn (fun i : Fin e => η (Multiplicative.ofAdd (x i • b i))) :=
      List.map_ofFn
    rw [← hm, ← map_list_prod η]
    have hsum : (∑ i, x i • b i) = b.equivFun.symm x := by
      have he := b.sum_repr (b.equivFun.symm x)
      simpa only [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using he
    rw [Fin.prod_ofFn, ← ofAdd_sum, hsum]
    rfl
  have hL (z : P.G) : z ∈ Y.lattice ↔ (f z : N.G) ∈ M.lattice := by
    have h := Subgroup.mem_map_iff_mem (f := f.toMonoidHom) f.injective (K := Y.lattice) (x := z)
    rw [hLat] at h
    exact h.symm
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨?_, ?_⟩
    · change N.exp (b.equivFun.symm (fun i => (z i : ℝ)) : T) ∈ M.lattice
      rw [← hOrder]
      apply (hL _).mp
      exact E.integral.le ⟨z, rfl⟩
    · change N.log (N.exp (b.equivFun.symm (fun i => (z i : ℝ)) : T)) ∈ T
      rw [(Bch.diffeomorphism N).1]
      exact (b.equivFun.symm (fun i => (z i : ℝ))).property
  · rintro ⟨hy, hlog⟩
    let Z : T := ⟨N.log y, hlog⟩
    let g := P.exp (L.symm Z)
    have hg : (f g : N.G) = y := by
      rw [show (f g : N.G) = N.exp (L (L.symm Z) : T) from hExp _,
        LieEquiv.apply_symm_apply]
      exact (Bch.diffeomorphism N).2.1 y
    obtain ⟨z, hz⟩ := E.integral.ge ((hL g).mpr (hg ▸ hy))
    exact ⟨z, (hOrder _).symm.trans ((congrArg (fun x => (f x : N.G)) hz).trans hg)⟩



/-- A bounded rational basis of a matrix kernel also gives its kernel basis
after extending scalars to the reals. -/
private theorem real_kernel_basis {d e H : ℕ}
    (A : Matrix (Fin d) (Fin e) ℚ)
    (hH : 1 ≤ H) (hA : RationalOpsSpec.MatrixBounded H A) :
    ∃ (r : ℕ) (K : Matrix (Fin e) (Fin r) ℚ),
      r ≤ e ∧
      Function.Injective (K.map (Rat.castHom ℝ)).mulVecLin ∧
      LinearMap.range (K.map (Rat.castHom ℝ)).mulVecLin =
        LinearMap.ker (A.map (Rat.castHom ℝ)).mulVecLin ∧
      RationalOpsSpec.MatrixBounded
        (RationalOpsSpec.projectionBound d H (RationalOpsSpec.inverseBound e H)) K := by
  classical
  obtain ⟨r, K, hr, hKI, hKR, hKB⟩ := RationalOps.kernelBasis A H hH hA
  obtain ⟨S, _, hASA, _⟩ := RationalOps.section A H hH hA
  let R : Matrix (Fin e) (Fin e) ℚ := 1 - S * A
  have hAR : A * R = 0 := by
    dsimp only [R]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hASA, sub_self]
  have hAK : A * K = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
    exact LinearMap.mem_ker.mp (hKR ▸
      (show K.mulVecLin (Pi.single j 1) ∈ LinearMap.range K.mulVecLin from
        ⟨Pi.single j 1, rfl⟩))
  have hcol (i : Fin e) : ∃ w : Fin r → ℚ, K *ᵥ w = R.col i := by
    have h : R.col i ∈ LinearMap.ker A.mulVecLin := by
      apply LinearMap.mem_ker.mpr
      rw [show R.col i = R *ᵥ Pi.single i 1 by rw [Matrix.mulVec_single_one]]
      change A *ᵥ (R *ᵥ Pi.single i 1) = 0
      rw [Matrix.mulVec_mulVec, hAR, Matrix.zero_mulVec]
    rw [← hKR] at h
    exact h
  choose w hw using hcol
  let W : Matrix (Fin r) (Fin e) ℚ := fun j i => w i j
  have hKW : K * W = R := by
    ext j i
    exact congrFun (hw i) j
  have hKInj : Function.Injective K.mulVec := by
    have he : K.mulVec = Fintype.linearCombination ℚ K.col := by
      funext x
      simp only [Matrix.mulVec_eq_sum, Fintype.linearCombination_apply, op_smul_eq_smul]
      rfl
    rw [he]
    exact linearIndependent_iff_injective_fintypeLinearCombination.mp hKI
  let HK := RationalOpsSpec.projectionBound d H (RationalOpsSpec.inverseBound e H)
  have hHK : 1 ≤ HK := by
    change 0 < 2 * (max 1 d * (H * (H ^ (e * e) *
      (e.factorial * (H ^ (e * e + 1)) ^ e))) ^ d)
    have hF := Nat.factorial_pos e
    positivity
  have hKB' : RationalOpsSpec.MatrixBounded HK K := by
    simpa only [Fintype.card_fin] using hKB
  obtain ⟨T, _, hKTK, _⟩ := RationalOps.section K HK hHK hKB'
  have hTK : T * K = 1 := by
    apply Matrix.mulVec_injective
    funext x
    apply hKInj
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hKTK,
      Matrix.mul_one]
  let cast := Rat.castHom ℝ
  have hAK' : A.map cast * K.map cast = 0 := by
    have hh := congrArg (fun q : Matrix (Fin d) (Fin r) ℚ => q.map cast) hAK
    rw [Matrix.map_mul] at hh
    refine hh.trans ?_
    ext i j
    exact map_zero cast
  have hKW' : K.map cast * W.map cast = 1 - S.map cast * A.map cast := by
    have hh := congrArg (fun q : Matrix (Fin e) (Fin e) ℚ => q.map cast) hKW
    rw [Matrix.map_mul] at hh
    refine hh.trans ?_
    change (1 - S * A).map cast = _
    rw [Matrix.map_sub, Matrix.map_mul, Matrix.map_one]
    · exact map_zero cast
    · exact map_one cast
    · exact map_sub cast
  have hTK' : T.map cast * K.map cast = 1 := by
    have hh := congrArg (fun q : Matrix (Fin r) (Fin r) ℚ => q.map cast) hTK
    rw [Matrix.map_mul] at hh
    exact hh.trans (Matrix.map_one cast (map_zero cast) (map_one cast))
  refine ⟨r, K, by simpa using hr, ?_, ?_, hKB'⟩
  · intro x y hxy
    have h := congrArg (fun z => T.map cast *ᵥ z) hxy
    change T.map cast *ᵥ (K.map cast *ᵥ x) = T.map cast *ᵥ (K.map cast *ᵥ y) at h
    simpa only [Matrix.mulVec_mulVec, hTK', Matrix.one_mulVec] using h
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      apply LinearMap.mem_ker.mpr
      change A.map cast *ᵥ (K.map cast *ᵥ z) = 0
      rw [Matrix.mulVec_mulVec, hAK', Matrix.zero_mulVec]
    · intro hx
      have hAx : A.map cast *ᵥ x = 0 := LinearMap.mem_ker.mp hx
      refine ⟨W.map cast *ᵥ x, ?_⟩
      change K.map cast *ᵥ (W.map cast *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, hKW', Matrix.sub_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_zero, sub_zero]


private theorem matrix_mulVec_coords
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {d e : ℕ} (b : Module.Basis (Fin d) ℝ V) (c : Module.Basis (Fin e) ℝ W)
    (L : W →ₗ[ℝ] V) (A : Matrix (Fin d) (Fin e) ℚ)
    (h : ∀ i j, (A i j : ℝ) = b.repr (L (c j)) i) (x : W) :
    A.map (Rat.castHom ℝ) *ᵥ c.equivFun x = b.equivFun (L x) := by
  ext i
  calc
    _ = ∑ j, c.repr x j * b.coord i (L (c j)) := by
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro j _
      change (A i j : ℝ) * c.repr x j = c.repr x j * b.repr (L (c j)) i
      rw [h, mul_comm]
    _ = b.coord i (L (∑ j, c.repr x j • c j)) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by rw [c.sum_repr]; rfl

/-- Pull a rational subspace back along a rational linear map, with the output
bound expressed using the matrix-operation bounds. -/
private theorem rational_preimage_basis
    {N P : NilpotentLieGroup.{u,v}} {d e t H : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (c : Module.Basis (Fin e) ℝ P.Algebra)
    (T : Submodule ℝ N.Algebra) (a : Module.Basis (Fin t) ℝ T)
    (J : P.Algebra →ₗ[ℝ] N.Algebra)
    (hH : 1 ≤ H)
    (hT : ∀ j i, RationalEntryHeightAtMost (b.repr (a j : N.Algebra) i) H)
    (hJ : ∀ j i, RationalEntryHeightAtMost (b.repr (J (c j)) i) H) :
    let V := RationalOpsSpec.projectionBound t H (RationalOpsSpec.inverseBound t H)
    let BQ := RationalOpsSpec.sumBound d (V * RationalOpsSpec.inverseBound d V)
    let BD := RationalOpsSpec.sumBound d (BQ * H)
    ∃ (r : ℕ) (a' : Module.Basis (Fin r) ℝ (T.comap J)),
      r ≤ e ∧ ∀ j i, RationalEntryHeightAtMost (c.repr (a' j : P.Algebra) i)
        (RationalOpsSpec.projectionBound d BD (RationalOpsSpec.inverseBound e BD)) := by
  classical
  intro V BQ BD
  choose S hS hSB using fun i j => hT j i
  choose M hM hMB using fun i j => hJ j i
  let A : Matrix (Fin d) (Fin t) ℚ := S
  let B : Matrix (Fin d) (Fin e) ℚ := M
  let cast := Rat.castHom ℝ
  obtain ⟨q, Q, _, hqd, _, hQker, hQB, _⟩ :=
    GridsInducedCoordinates.rational_quotient_matrices A hH (fun i j => by exact_mod_cast hSB i j)
  have hV : 0 < V := by
    change 0 < RationalOpsSpec.projectionBound t H (RationalOpsSpec.inverseBound t H)
    unfold RationalOpsSpec.projectionBound RationalOpsSpec.sumBound RationalOpsSpec.inverseBound
      RationalOpsSpec.detBound
    have hf := Nat.factorial_pos t
    positivity
  have hBQ : 1 ≤ BQ := by
    change 0 < RationalOpsSpec.sumBound d (V * RationalOpsSpec.inverseBound d V)
    unfold RationalOpsSpec.sumBound RationalOpsSpec.inverseBound RationalOpsSpec.detBound
    have hf := Nat.factorial_pos d
    positivity
  have hBD : 1 ≤ BD := by
    change 0 < RationalOpsSpec.sumBound d (BQ * H)
    unfold RationalOpsSpec.sumBound
    positivity
  have hQB' : RationalOpsSpec.MatrixBounded BQ Q := fun i j =>
    (hQB i j).trans (by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      apply Nat.mul_le_mul_left
      unfold RationalOpsSpec.inverseBound RationalOpsSpec.detBound
      apply Nat.mul_le_mul
      · exact Nat.pow_le_pow_right hV (Nat.mul_le_mul hqd hqd)
      · apply Nat.mul_le_mul (Nat.factorial_le hqd)
        exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right hV (by gcongr)) _).trans
          (Nat.pow_le_pow_right (by positivity) hqd))
  have hD : RationalOpsSpec.MatrixBounded BD (Q * B) := by
    simpa only [Fintype.card_fin] using RationalOps.matrixProduct Q B BQ H hBQ hH hQB'
      (fun i j => show RationalOpsSpec.height (M i j) ≤ H from by exact_mod_cast hMB i j)
  obtain ⟨r, K, hre, hKI, hK, hKB⟩ := real_kernel_basis (Q * B) hBD hD
  let L := c.equivFun.symm.toLinearMap.comp (K.map cast).mulVecLin
  have hLI : Function.Injective L := c.equivFun.symm.injective.comp hKI
  have hRange : LinearMap.range L = T.comap J := by
    have hQ (x : N.Algebra) : Q.map cast *ᵥ b.equivFun x = 0 ↔ x ∈ T := by
      change b.equivFun x ∈ LinearMap.ker (Q.map cast).mulVecLin ↔ x ∈ T
      rw [hQker]
      constructor
      · rintro ⟨v, hv⟩
        have he := matrix_mulVec_coords b a T.subtype A hS (a.equivFun.symm v)
        rw [LinearEquiv.apply_symm_apply] at he
        have h := b.equivFun.injective (he.symm.trans hv)
        exact h ▸ (a.equivFun.symm v).property
      · intro hx
        have he := matrix_mulVec_coords b a T.subtype A hS ⟨x, hx⟩
        exact ⟨a.equivFun ⟨x, hx⟩, he⟩
    have hD' (x : P.Algebra) : (Q * B).map cast *ᵥ c.equivFun x = 0 ↔ J x ∈ T := by
      rw [Matrix.map_mul, ← Matrix.mulVec_mulVec,
        matrix_mulVec_coords b c J B hM, hQ]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      apply (hD' _).mp
      change (Q * B).map cast *ᵥ c.equivFun (c.equivFun.symm (K.map cast *ᵥ z)) = 0
      rw [LinearEquiv.apply_symm_apply]
      exact LinearMap.mem_ker.mp (hK ▸
        (show K.map cast *ᵥ z ∈ LinearMap.range (K.map cast).mulVecLin from ⟨z, rfl⟩))
    · intro hx
      have h : c.equivFun x ∈ LinearMap.ker ((Q * B).map cast).mulVecLin :=
        (hD' x).mpr hx
      rw [← hK] at h
      obtain ⟨z, hz⟩ := h
      exact ⟨z, by
        change c.equivFun.symm (K.map cast *ᵥ z) = x
        rw [show K.map cast *ᵥ z = c.equivFun x from hz, LinearEquiv.symm_apply_apply]⟩
  let E := (LinearEquiv.ofInjective L hLI).trans (LinearEquiv.ofEq _ _ hRange)
  refine ⟨r, (Pi.basisFun ℝ (Fin r)).map E, hre, ?_⟩
  intro j i
  have h : c.equivFun ((E (Pi.basisFun ℝ (Fin r) j) : T.comap J) : P.Algebra) i = (K i j : ℝ) := by
    rw [Pi.basisFun_apply]
    change c.equivFun (c.equivFun.symm (K.map cast *ᵥ Pi.single j 1)) i = _
    rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_single_one]
    rfl
  refine ⟨K i j, h.symm, ?_⟩
  have hmon : RationalOpsSpec.projectionBound q BD (RationalOpsSpec.inverseBound e BD) ≤
      RationalOpsSpec.projectionBound d BD (RationalOpsSpec.inverseBound e BD) := by
    unfold RationalOpsSpec.projectionBound RationalOpsSpec.sumBound
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul (max_le_max_left _ hqd)
      (Nat.pow_le_pow_right (by
        unfold RationalOpsSpec.inverseBound RationalOpsSpec.detBound
        have hf := Nat.factorial_pos e
        positivity) hqd)
  exact_mod_cast (hKB i j).trans hmon


private theorem sumBound_height_mono {n H K : ℕ} (h : H ≤ K) :
    RationalOpsSpec.sumBound n H ≤ RationalOpsSpec.sumBound n K :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

private theorem inverseBound_height_mono {n H K : ℕ} (h : H ≤ K) :
    RationalOpsSpec.inverseBound n H ≤ RationalOpsSpec.inverseBound n K := by
  unfold RationalOpsSpec.inverseBound RationalOpsSpec.detBound
  gcongr

private theorem projectionBound_height_mono {n H H' K K' : ℕ} (h : H ≤ H') (h' : K ≤ K') :
    RationalOpsSpec.projectionBound n H K ≤ RationalOpsSpec.projectionBound n H' K' :=
  Nat.mul_le_mul_left _ (sumBound_height_mono (Nat.mul_le_mul h h'))

private theorem rational_preimage_bound {d e t H : ℕ} (he : e ≤ d) (ht : t ≤ d) (hH : 1 ≤ H) :
    let V := RationalOpsSpec.projectionBound t H (RationalOpsSpec.inverseBound t H)
    let BQ := RationalOpsSpec.sumBound d (V * RationalOpsSpec.inverseBound d V)
    let BD := RationalOpsSpec.sumBound d (BQ * H)
    RationalOpsSpec.projectionBound d BD (RationalOpsSpec.inverseBound e BD) ≤
      GridsSpec.budget d H 7 := by
  intro V BQ BD
  let B (j : ℕ) := GridsSpec.budget d H j
  have h : H ≤ B 0 := budget_base hH
  have hm (j k : ℕ) (hjk : j ≤ k) : B j ≤ B k := budget_mono_depth hH hjk
  have hH' (j) : H ≤ B j := h.trans (hm 0 j (Nat.zero_le _))
  have hG (j n : ℕ) (hn : n ≤ d) := (RationalOps.iteratedGrowth d H j n hH hn).1
  have hInv (j n : ℕ) (hn : n ≤ d) : RationalOpsSpec.inverseBound n (B j) ≤ B (j + 1) :=
    (hG j n hn).2.2.2.2.1
  have hSum (j n : ℕ) (hn : n ≤ d) : RationalOpsSpec.sumBound n (B j * B j) ≤ B (j + 1) :=
    (hG j n hn).2.2.1
  have hProj (j n : ℕ) (hn : n ≤ d) : RationalOpsSpec.projectionBound n (B j) (B j) ≤ B (j + 1) :=
    (hG j n hn).2.2.2.2.2.1
  have hV : V ≤ B 2 := (projectionBound_height_mono (hH' 1)
    ((inverseBound_height_mono h).trans (hInv 0 t ht))).trans (hProj 1 t ht)
  have hQ : BQ ≤ B 4 := (sumBound_height_mono (Nat.mul_le_mul
    (hV.trans (hm 2 3 (by decide)))
    ((inverseBound_height_mono hV).trans (hInv 2 d le_rfl)))).trans (hSum 3 d le_rfl)
  have hD : BD ≤ B 5 :=
    (sumBound_height_mono (Nat.mul_le_mul hQ (hH' 4))).trans (hSum 4 d le_rfl)
  exact (projectionBound_height_mono (hD.trans (hm 5 6 (by decide)))
    ((inverseBound_height_mono hD).trans (hInv 5 e he))).trans (hProj 6 d le_rfl)

private theorem linearCombination_height
    {V : Type*} [AddCommGroup V] [Module ℝ V] {d e H K : ℕ}
    (b : Module.Basis (Fin d) ℝ V) (c : Module.Basis (Fin e) ℝ V)
    (hH : 1 ≤ H) (hK : 1 ≤ K) (x : V)
    (hx : ∀ j, RationalEntryHeightAtMost (c.repr x j) H)
    (hc : ∀ j i, RationalEntryHeightAtMost (b.repr (c j) i) K) (i : Fin d) :
    RationalEntryHeightAtMost (b.repr x i) (RationalOpsSpec.sumBound e (H * K)) := by
  have he : b.repr x i = ∑ j, c.repr x j * b.repr (c j) i := by
    calc
      _ = b.coord i (∑ j, c.repr x j • c j) := by rw [c.sum_repr]; rfl
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]; rfl
  rw [he]
  exact sum_products_height hH hK _ _ hx (fun j => hc j i)

/-- A controlled logarithmic lattice basis for a given rational central
subspace, obtained with the actual intersection lattice. -/
private theorem central_period_basis_from_rational_basis
    {N : NilpotentLieGroup.{u,v}} {s k d m H cg : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (hs : N.lowerCentral (s + 1) = ⊥)
    (hH : 1 ≤ H) (hB : ChartSpec.RationalBasis B.basis H)
    (T : LieSubalgebra ℝ N.Algebra) (hT : ∀ X Y : T, ⁅X,Y⁆ = 0)
    (b : Module.Basis (Fin m) ℝ T) (hm : m ≤ d)
    (hb : ∀ j i, RationalEntryHeightAtMost (B.basis.repr (b j : N.Algebra) i) H)
    (hg : ∃ (U : Subgroup N.G),
      (U : Set N.G) = N.exp '' (T : Set N.Algebra) ∧
      ∃ (P : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold P k)
        (f : P.G ≃* U) (L : P.Algebra ≃ₗ⁅ℝ⁆ T)
        (c : Module.Basis (Fin m) ℝ P.Algebra),
        (∀ z, (f (P.exp z) : N.G) = N.exp (L z : T)) ∧
        Y.lattice.map f.toMonoidHom = M.lattice.subgroupOf U ∧
        GridsSpec.BoundedChange b (c.map L.toLinearEquiv) (GridsSpec.budget d H cg) ∧
        GridsSpec.ControlledLattice Y c (GridsSpec.budget d H cg)) :
    ∃ b' : Module.Basis (Fin m) ℝ T,
      (∀ j i, RationalEntryHeightAtMost (B.basis.repr (b' j : N.Algebra) i)
        (GridsSpec.budget d H (cg + 4))) ∧
      Set.range (fun z : Fin m → ℤ =>
        N.exp (b'.equivFun.symm (fun i => (z i : ℝ)) : T)) =
        {y : N.G | y ∈ M.lattice ∧ N.log y ∈ T} := by
  obtain ⟨U, _, P, Y, f, L, c, hExp, hLat, hC, _, _, _, E, hE, _⟩ := hg
  let b' := E.basis.map L.toLinearEquiv
  let K := GridsSpec.budget d H cg
  let K' := GridsSpec.budget d K 1
  let c' := c.map L.toLinearEquiv
  have hHK : H ≤ K := budget_base hH
  have hK := hH.trans hHK
  have hKK' : K ≤ K' := budget_base hK
  have hK' := hK.trans hKK'
  have hcoord (i j) : RationalEntryHeightAtMost (b.repr (b' i) j) K' := by
    have h₁ (t) : RationalEntryHeightAtMost (c'.repr (b' i) t) K := by
      change RationalEntryHeightAtMost
        ((c.map L.toLinearEquiv).repr (L.toLinearEquiv (E.basis i)) t) _
      rw [Module.Basis.map_repr]
      change RationalEntryHeightAtMost (c.repr (L.toLinearEquiv.symm (L.toLinearEquiv (E.basis i))) t) _
      rw [LinearEquiv.symm_apply_apply]
      exact hE.1 i t
    exact height_mono_real (by exact_mod_cast
      (show RationalOpsSpec.sumBound m (K * K) ≤ K' from
        by simpa only [pow_two] using budget_one_bounds hK hm))
      (linearCombination_height b c' hK hK (b' i) h₁ hC.1 j)
  refine ⟨b', ?_, periods_from_integral_subgroup_basis hs T hT U f L hExp hLat E⟩
  intro i j
  have h := controlled_linear_combination B.basis hK' hK' b T.incl.toLinearMap (b' i)
    (hcoord i) (fun t j => height_mono_real (by exact_mod_cast hHK.trans hKK') (hb t j)) j
  have hBound : RationalOpsSpec.sumBound m (K' * K') ≤ GridsSpec.budget d H (cg + 4) := by
    have h₁ : K' ≤ GridsSpec.budget d H (cg + 2) := by
      exact budget_comp (d := d) (C := cg) (D := 1) hH
    refine (show RationalOpsSpec.sumBound m (K' * K') ≤ GridsSpec.budget d K' 1 from
      by simpa only [pow_two] using budget_one_bounds hK' hm).trans ?_
    exact (budget_mono_height h₁).trans (budget_comp (d := d) (C := cg + 2) (D := 1) hH)
  exact height_mono_real (by exact_mod_cast hBound) h

set_option maxHeartbeats 1800000 in
set_option pp.maxSteps 350 in
/-- The restricted test with the actual lattice, its controlled coordinates
and its surviving vertical character. -/
theorem restrictedTestWithFrequency
    (s k C₀ : ℕ) :
    ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ)
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d) (A : ℝ)
      (H : Subgroup N.G) (ε₀ a : N.G) (F : M.Quotient → ℂ),
      N.lowerCentral (s + 1) = ⊥ → 2 ≤ A →
      InvSizeSpec.ControlledCount A C₀ d →
      B.structureConstantsHeightAtMost (InvSizeSpec.Q A C₀) →
      B.subgroupHeightAtMost H (InvSizeSpec.Q A C₀) →
      ‖ChartSpec.logCoords B.basis ε₀‖ ≤ InvSizeSpec.Q A C₀ →
      ‖ChartSpec.logCoords B.basis a‖ ≤ InvSizeSpec.Q A C₀ →
      (∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ InvSizeSpec.Q A C₀ ∧
        ChartSpec.logCoords B.basis a ∈ GridsSpec.DenominatorGrid d D) →
      B.LipschitzObservable F → B.lipschitzNorm F ≤ InvSizeSpec.Q A C₀ →
      ∃ (P : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold P k) (e : ℕ)
        (E : AdaptedIntegralBasis Y e) (f : P.G ≃* H)
        (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra) (F₀ : Y.Quotient → ℂ),
        e ≤ d ∧ P.lowerCentral (s + 1) = ⊥ ∧ Continuous f ∧ Continuous f.symm ∧
        Function.Injective J ∧
        (∀ Z, (f (P.exp Z) : N.G) = N.exp (J Z)) ∧
        (∀ y, y ∈ Y.lattice ↔ a⁻¹ * (f y : N.G) * a ∈ M.lattice) ∧
        (∀ i, (Y.layer i).map f.toMonoidHom = (M.layer i).subgroupOf H) ∧
        E.structureConstantsHeightAtMost (InvSizeSpec.Q A C) ∧
        (∀ i j, RationalEntryHeightAtMost (B.basis.repr (J (E.basis i)) j) (InvSizeSpec.Q A C)) ∧
        E.LipschitzObservable F₀ ∧ E.lipschitzNorm F₀ ≤ InvSizeSpec.Q A C ∧
        (∀ y, F₀ (QuotientGroup.mk y) = F (QuotientGroup.mk (ε₀ * (f y : N.G) * a))) ∧
        ∀ (T : Submodule ℝ N.Algebra) (η : T →ₗ[ℝ] ℝ),
          InvPolySpec.HasVerticalFrequency M η F →
          let S := T.comap J.toLinearMap
          let ξ : S →ₗ[ℝ] ℝ := η.comp (J.toLinearMap.restrict (p := S) (q := T) (fun _ h => h))
          InvPolySpec.HasVerticalFrequency Y ξ F₀ := by
  classical
  obtain ⟨ca, hAdj⟩ := conjugation_height.{u,v} s C₀
  obtain ⟨Dmul, cm, hMul⟩ := Chart.multiplication.{u,v} s
  obtain ⟨cg, hSub⟩ := Grids.subgroupGrids.{u,v} s k
  obtain ⟨cb, hBox⟩ := Grids.fundamentalBox.{u,v} s k
  obtain ⟨cl, hLie⟩ := ChainMetric.lieMapComparison.{u,v} s s k k
  obtain ⟨ct, hTrans⟩ := ChainMetric.translationComparison.{u,v} s k
  let cB := max ca (max C₀ ((C₀ + 4) * (3 * cm + 1)))
  let cG := (cB + 4) * 4
  let depth := ((cg + 2) + 2) + 2
  let depth' := depth + max cl ct + 1
  have hBvan : cB ≤ cG := by dsimp [cG]; omega
  have hc₀B : C₀ ≤ cB := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨cFinal, hFinal⟩ := Grids.budget.2.2 depth' (cG + 1) (cG + 2)
  let Cbase := max C₀ cFinal
  refine ⟨Cbase + 4, ?_⟩
  intro N d M B A H ε₀ a F hs hA hd hB hH hε hAlog hDen hF hFn
  let height := ⌈InvSizeSpec.Q A C₀⌉₊
  let hmid := ⌈InvSizeSpec.Q A cB⌉₊
  let H₀ := ⌈InvSizeSpec.Q A cG⌉₊
  have h1height := (budget_at_ceiling A hA d C₀ hd).1
  have h1mid : 1 ≤ hmid := by
    exact_mod_cast (show (1 : ℝ) ≤ hmid from (q_one_le A hA _).trans (Nat.le_ceil _))
  have h1H₀ : 1 ≤ H₀ := by
    exact_mod_cast (show (1 : ℝ) ≤ H₀ from (q_one_le A hA _).trans (Nat.le_ceil _))
  have hnat (x : ℕ) (hx : (x : ℝ) ≤ InvSizeSpec.Q A cG) : x ≤ H₀ :=
    by exact_mod_cast hx.trans (Nat.le_ceil (InvSizeSpec.Q A cG))
  have hQmid : InvSizeSpec.Q A C₀ ≤ (hmid : ℝ) := (q_mono A hA hc₀B).trans (Nat.le_ceil _)
  have hmidH : hmid ≤ H₀ := Nat.ceil_mono (q_mono A hA hBvan)
  have hBH := rational_basis_at_ceiling B A C₀ C₀ hA le_rfl hB
  have hB₀ := rational_basis_at_ceiling B A C₀ cG hA (hc₀B.trans hBvan) hB
  obtain ⟨D, hD, hDQ, hDen⟩ := hDen
  have ha (i j : Fin d) := hAdj N d A B.basis a D hs hA hd hBH hAlog hD hDQ hDen i j
  have hProd : ‖ChartSpec.logCoords B.basis (ε₀ * a)‖ ≤ (H₀ : ℝ) := by
    have hm := (hMul N d height B.basis hs h1height hBH).1
    have hP := rational_mul_log_bound B.basis ε₀ a (hε.trans (Nat.le_ceil _))
      (hAlog.trans (Nat.le_ceil _)) hm
    exact (hP.trans ((budget_at_ceiling A hA d C₀ hd).2 cm)).trans
      ((q_mono A hA (((le_max_right _ _).trans (le_max_right _ _)).trans hBvan)).trans (Nat.le_ceil _))
  have hbClosed := HaarSubgroupGeometry.rationalSubgroup_isClosed M H hH.1
  obtain ⟨S, hS, hS'⟩ := Bch.subgroup N H hbClosed hH.1.1
  obtain ⟨_, e, b, hbS, hb⟩ := hH.2
  let bS : Module.Basis (Fin e) ℝ S :=
    b.map (LinearEquiv.ofEq _ _ (SetLike.coe_injective (hbS.trans hS.symm)))
  have hbCoord (i j) : RationalEntryHeightAtMost (B.basis.repr (bS i : N.Algebra) j) hmid :=
    height_mono_real hQmid (hb i j)
  have hdmid : InvSizeSpec.ControlledCount A cB d := hd.trans
    (pow_le_pow_right₀ (by linarith) hc₀B)
  have hMix : RationalOpsSpec.sumBound d (hmid * hmid) ≤ H₀ := by
    apply hnat
    exact (by exact_mod_cast (show RationalOpsSpec.sumBound d (hmid * hmid) ≤
      GridsSpec.budget d hmid 1 by simpa [pow_two] using budget_one_bounds h1mid (le_rfl : d ≤ d)) :
      (RationalOpsSpec.sumBound d (hmid * hmid) : ℝ) ≤ GridsSpec.budget d hmid 1).trans
      ((budget_at_ceiling A hA d cB hdmid).2 1)
  have hbAdj (i j) : RationalEntryHeightAtMost
      (B.basis.repr (conjugationLieEquiv a⁻¹ (bS i : N.Algebra)) j) H₀ := by
    have h := controlled_linear_combination B.basis h1mid h1mid B.basis
      (conjugationLieEquiv a⁻¹).toLinearEquiv.toLinearMap (bS i : N.Algebra)
      (hbCoord i) (fun i j => height_mono_real
        ((q_mono A hA (le_max_left _ _)).trans (Nat.le_ceil _)) (ha i j).2) j
    exact height_mono_real (by exact_mod_cast hMix) h
  have hcGrid (T : LieSubalgebra ℝ N.Algebra) (bT : Module.Basis (Fin e) ℝ T)
      (hbT : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (bT i : N.Algebra) j) H₀) :=
    hSub N d H₀ M B T e bT hs h1H₀ hB₀ hbT
  obtain ⟨P, Y, E, f, J, he, hsP, hf, hfs, hJ, hExp, hLat, hLay, hE, c₀, hc₀, hChange⟩ :=
    realize_twisted_subgroup M B H a hs h1H₀ hB₀ S e bS hS'.symm hbAdj cg
      (fun T bT hbT => by
        obtain ⟨U, hU, _, _, _, h⟩ := hcGrid T bT hbT
        exact ⟨U, hU, h⟩)
  let K₀ := GridsSpec.budget d H₀ cg
  let K₁ := GridsSpec.budget d K₀ 1
  let K₂ := GridsSpec.budget d K₁ 1
  let K₃ := GridsSpec.budget d K₂ 1
  have hHK₀ : H₀ ≤ K₀ := budget_base h1H₀
  have h1K₀ := h1H₀.trans hHK₀
  have hK₀K₁ : K₀ ≤ K₁ := budget_base h1K₀
  have h1K₁ := h1K₀.trans hK₀K₁
  have hK₁K₂ : K₁ ≤ K₂ := budget_base h1K₁
  have h1K₂ := h1K₁.trans hK₁K₂
  have hK₂K₃ : K₂ ≤ K₃ := budget_base h1K₂
  have h1K₃ := h1K₂.trans hK₂K₃
  have hHK₂ := hHK₀.trans (hK₀K₁.trans hK₁K₂)
  have hHK₃ := hHK₂.trans hK₂K₃
  have hCoord (L : S →ₗ[ℝ] N.Algebra)
      (hL : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (L (bS i)) j) H₀) (i j) :
      RationalEntryHeightAtMost (B.basis.repr (L (c₀ i)) j) K₂ := by
    have hchg : RationalOpsSpec.sumBound e (K₀ ^ 2) ≤ K₁ := budget_one_bounds h1K₀ he
    have h := controlled_linear_combination B.basis h1K₁ h1K₁ bS L (c₀ i)
      (fun t => height_mono_real (by exact_mod_cast hchg) (hChange.1 i t))
      (fun t j => height_mono_real (by exact_mod_cast hHK₀.trans hK₀K₁) (hL t j)) j
    exact height_mono_real (by
      exact_mod_cast (show RationalOpsSpec.sumBound e (K₁ * K₁) ≤ K₂ from
        by simpa [pow_two] using budget_one_bounds h1K₁ he)) h
  have hJCoord (i j) : RationalEntryHeightAtMost (B.basis.repr (J (E.basis i)) j) K₂ := by
    rw [← hc₀]
    exact hCoord S.incl.toLinearMap
      (fun t j => height_mono_real (by exact_mod_cast hmidH) (hbCoord t j)) i j
  let fA : P.G →* N.G := (MulAut.conj a⁻¹).toMonoidHom.comp (H.subtype.comp f.toMonoidHom)
  let JA := (conjugationLieEquiv a⁻¹).toLieHom.comp J
  let AL := coordinateLinearMap B.basis E.basis JA.toLinearMap
  have hJACoord (i j) : RationalEntryHeightAtMost (B.basis.repr (JA (E.basis i)) j) K₂ := by
    have h := hCoord ((conjugationLieEquiv a⁻¹).toLinearEquiv.toLinearMap.comp S.incl.toLinearMap)
      hbAdj i j
    change RationalEntryHeightAtMost (B.basis.repr (conjugationLieEquiv a⁻¹ (c₀ i : N.Algebra)) j) K₂ at h
    rw [hc₀] at h
    exact h
  have hAL : ‖AL‖ ≤ (K₃ : ℝ) := by
    refine (coordinateLinearMap_norm_le _ _ _ _ (by positivity) hJACoord).trans ?_
    exact_mod_cast ((Nat.mul_le_mul_right K₂ he).trans (budget_scalar_factor h1K₂))
  have hLatA : Y.lattice ≤ M.lattice.comap fA := by
    intro y hy
    change a⁻¹ * (f y : N.G) * a⁻¹⁻¹ ∈ M.lattice
    rw [inv_inv]
    exact (hLat y).mp hy
  have hExpA (Z) : fA (P.exp Z) = N.exp (JA Z) := by
    change a⁻¹ * (f (P.exp Z) : N.G) * a⁻¹⁻¹ = _
    rw [hExp]
    exact conjugation_exp a⁻¹ (J Z)
  have hLogA (y) : ChartSpec.logCoords B.basis (fA y) = AL (ChartSpec.logCoords E.basis y) := by
    have hEq : N.log (fA y) = JA (P.log y) := by
      have hh := congrArg N.log (hExpA (P.log y))
      rw [(Bch.diffeomorphism P).2.1 y, (Bch.diffeomorphism N).1] at hh
      exact hh
    change B.basis.equivFun (N.log (fA y)) =
      B.basis.equivFun (JA (E.basis.equivFun.symm (E.basis.equivFun (P.log y))))
    rw [hEq, LinearEquiv.symm_apply_apply]
  have hBM : ChartSpec.RationalBasis B.basis K₃ :=
    fun i j p => height_mono_real (by exact_mod_cast hHK₃) (hB₀ i j p)
  have hEM : ChartSpec.RationalBasis E.basis K₃ :=
    fun i j p => height_mono_real (by exact_mod_cast hK₀K₁.trans (hK₁K₂.trans hK₂K₃)) (hE i j p)
  have hLie' := (hLie P N e d K₃ Y M E B hsP hs h1K₃ hEM hBM fA AL hAL hLogA hLatA).2
  have hTrans' := (hTrans N d K₃ M B hs h1K₃ hBM (ε₀ * a)
    (hProd.trans (by exact_mod_cast hHK₃))).2
  obtain ⟨F₀, hF₀⟩ := pullback_observable (H.subtype.comp f.toMonoidHom) ε₀ a F
    (fun y hy => (hLat y).mp hy)
  have hF₀' (y) : F₀ (QuotientGroup.mk y) = F (QuotientGroup.mk ((ε₀ * a) * fA y)) := by
    rw [hF₀]
    change F (QuotientGroup.mk (ε₀ * (f y : N.G) * a)) =
      F (QuotientGroup.mk ((ε₀ * a) * (a⁻¹ * (f y : N.G) * a⁻¹⁻¹)))
    simp [mul_assoc]
  have hDiam := (hBox N d height M B hs h1height hBH).2.2
  obtain ⟨hAbs, hLip⟩ := norm_le_lipschitzNorm B F hF _ hDiam
  let R := GridsSpec.budget (e + d) K₃ cl
  let L := GridsSpec.budget d K₃ ct
  have hF₀ctl := translated_pullback_lipschitz B E F F₀ fA (ε₀ * a) hF₀'
    (B.lipschitzNorm F) R L ((norm_nonneg _).trans (hAbs (QuotientGroup.mk 1)))
    (by positivity) (by positivity) hAbs hLip hLie' (fun x y => (hTrans' x y).1)
  have hDepthK : K₃ ≤ GridsSpec.budget (2 * d) H₀ depth := by
    have h₀ := budget_comp (d := d) (C := cg) (D := 1) h1H₀
    have h₁ := budget_mono_height (d := d) (C := 1) h₀
    have h₂ := h₁.trans (budget_comp (d := d) (C := cg + 1 + 1) (D := 1) h1H₀)
    have h₃ := (budget_mono_height (d := d) (C := 1) h₂).trans
      (budget_comp (d := d) (C := cg + 1 + 1 + 1 + 1) (D := 1) h1H₀)
    exact h₃.trans (budget_mono_dim h1H₀ (by omega : d ≤ 2 * d))
  have hDepth (d' c : ℕ) (hd' : d' ≤ 2 * d) (hc : c ≤ max cl ct) :
      GridsSpec.budget d' K₃ c ≤ GridsSpec.budget (2 * d) H₀ depth' := by
    apply (budget_mono_dim h1K₃ hd').trans
    apply (budget_mono_height hDepthK).trans
    exact (budget_comp h1H₀).trans (budget_mono_depth h1H₀ (by omega))
  have h2d : ((2 * d : ℕ) : ℝ) ≤ A ^ (cG + 1) := by
    push_cast
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (hd.trans
      (pow_le_pow_right₀ (by linarith) (hc₀B.trans hBvan))) (by norm_num) |>.trans
      (by rw [mul_comm]; gcongr)
  have hHat : (H₀ : ℝ) ≤ Real.exp (A ^ (cG + 2)) := by
    have hQ := q_one_le A hA cG
    have hCeil := (Nat.ceil_lt_add_one (show 0 ≤ InvSizeSpec.Q A cG by positivity)).le
    refine hCeil.trans ?_
    have hP := q_pow_le A hA cG 2
    have hQ2 : 2 ≤ InvSizeSpec.Q A cG := by
      have h := Real.add_one_le_exp (A ^ cG)
      have h' : 1 ≤ A ^ cG := one_le_pow₀ (by linarith)
      change 2 ≤ Real.exp (A ^ cG)
      linarith
    calc
      _ ≤ InvSizeSpec.Q A cG + InvSizeSpec.Q A cG := add_le_add_right hQ _
      _ = 2 * InvSizeSpec.Q A cG := by ring
      _ ≤ InvSizeSpec.Q A cG ^ 2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hQ2 (by positivity)
      _ ≤ _ := hP
  have hFinalBound : (GridsSpec.budget (2 * d) H₀ depth' : ℝ) ≤ InvSizeSpec.Q A Cbase := by
    have hu : (GridsSpec.budget (2 * d) H₀ depth' : ℝ) ≤ Real.exp (A ^ cFinal) :=
      hFinal A (2 * d) H₀ hA h1H₀ h2d hHat
    exact hu.trans (q_mono A hA (c₁ := cFinal) (c₂ := Cbase) (le_max_right C₀ cFinal))
  have hRNat : R ≤ GridsSpec.budget (2 * d) H₀ depth' :=
    hDepth (e + d) cl (by omega) (le_max_left _ _)
  have hLNat : L ≤ GridsSpec.budget (2 * d) H₀ depth' :=
    hDepth d ct (by omega) (le_max_right _ _)
  have hR := (show (R : ℝ) ≤ ((GridsSpec.budget (2 * d) H₀ depth' : ℕ) : ℝ) from
    Nat.cast_le.mpr hRNat).trans hFinalBound
  have hL := (show (L : ℝ) ≤ ((GridsSpec.budget (2 * d) H₀ depth' : ℕ) : ℝ) from
    Nat.cast_le.mpr hLNat).trans hFinalBound
  have hK : (K₂ : ℝ) ≤ InvSizeSpec.Q A Cbase :=
    (Nat.cast_le.mpr (hK₂K₃.trans (budget_base h1K₃ : K₃ ≤ R))).trans hR
  have hLast := q_mono A hA (show Cbase ≤ Cbase + 4 by omega)
  refine ⟨P, Y, e, E, f, J, F₀, he, hsP, hf, hfs, hJ, hExp, hLat, hLay,
    ?_, fun i j => height_mono_real (hK.trans hLast) (hJCoord i j), hF₀ctl.1, ?_, hF₀, ?_⟩
  · have hEbound : (K₀ : ℝ) ≤ (K₂ : ℝ) := Nat.cast_le.mpr (hK₀K₁.trans hK₁K₂)
    exact fun i j l => height_mono_real (hEbound.trans (hK.trans hLast)) (hE i j l)
  · let Q := InvSizeSpec.Q A Cbase
    have hQ : 2 ≤ Q := by
      have h := Real.add_one_le_exp (A ^ Cbase)
      have h' : 1 ≤ A ^ Cbase := one_le_pow₀ (by linarith)
      change 2 ≤ Real.exp (A ^ Cbase)
      linarith
    have hFQ : B.lipschitzNorm F ≤ Q := hFn.trans (q_mono A hA (le_max_left _ _))
    have hFQ' := (norm_nonneg _).trans (hAbs (QuotientGroup.mk 1))
    have hh : Q + Q * Q * Q ≤ Q ^ 4 := by
      have h3 : Q ≤ Q ^ 3 := by
        simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ Q by linarith) (by decide : 1 ≤ 3)
      calc
        _ = Q + Q ^ 3 := by ring
        _ ≤ Q ^ 3 + Q ^ 3 := add_le_add_left h3 _
        _ = 2 * Q ^ 3 := by ring
        _ ≤ Q ^ 4 := by
          rw [pow_succ' Q 3]
          exact mul_le_mul_of_nonneg_right hQ (by positivity)
    refine hF₀ctl.2.trans ((add_le_add hFQ ?_).trans (hh.trans (q_pow_le A hA Cbase 4)))
    gcongr
  · intro T η hη
    exact pullback_verticalFrequency hs (H.subtype.comp f.toMonoidHom) J hJ hExp ε₀ a F F₀
      (fun y hy => (hLat y).mp hy) hF₀ T η hη

private theorem coordinate_map_apply_bound {d e : ℕ}
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ)) (H : ℝ) (hH : 0 ≤ H)
    (h : ∀ i j, RationalEntryHeightAtMost (L (Pi.single j 1) i) H)
    (x : Fin d → ℝ) :
    ‖L x‖ ≤ (d : ℝ) * H * ‖x‖ := by
  classical
  have hx : (∑ j, x j • (Pi.single j (1 : ℝ))) = x := by
    ext j
    simp [Pi.single_apply]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  calc
    _ = ‖∑ j, x j * L (Pi.single j 1) i‖ := by
      congr 1
      calc
        _ = L (∑ j, x j • (Pi.single j (1 : ℝ))) i := by rw [hx]
        _ = _ := by simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ ≤ ∑ j : Fin d, ‖x j * L (Pi.single j 1) i‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, ‖x‖ * H := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Real.norm_eq_abs (L (Pi.single j 1) i)]
      exact mul_le_mul (norm_le_pi_norm x j) (height_entry_abs_le (h i j)) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

private theorem evaluation_in_ambient_coordinates
    {N : NilpotentLieGroup.{u,v}} {d t H : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (T : Submodule ℝ N.Algebra)
    (c : Module.Basis (Fin t) ℝ T) (η : T →ₗ[ℝ] ℝ)
    (hH : 1 ≤ H)
    (hc : ∀ i j, RationalEntryHeightAtMost (b.repr (c i : N.Algebra) j) H)
    (hη : ∀ i, |η (c i)| ≤ (H : ℝ)) (X : T) :
    |η X| ≤ (t : ℝ) * H * ((d : ℝ) * RationalOpsSpec.inverseBound t H *
      ‖b.equivFun (X : N.Algebra)‖) := by
  let L := b.equivFun.toLinearMap.comp (T.subtype.comp c.equivFun.symm.toLinearMap)
  have hL : Function.Injective L :=
    b.equivFun.injective.comp (Subtype.val_injective.comp c.equivFun.symm.injective)
  have hLc (i j) : RationalEntryHeightAtMost (L (Pi.single j 1) i) H := by
    have he : c.equivFun (c j) = Pi.single j (1 : ℝ) := by
      ext k
      simp [Pi.single_apply, eq_comm]
    rw [← he]
    change RationalEntryHeightAtMost
      (b.repr ((c.equivFun.symm (c.equivFun (c j)) : T) : N.Algebra) i) _
    rw [LinearEquiv.symm_apply_apply]
    exact hc j i
  obtain ⟨V, hV, hVb⟩ := GridsInducedCoordinates.bounded_coordinate_leftInverse L hL hH hLc
  have he : V (b.equivFun (X : N.Algebra)) = c.equivFun X := by
    have hh := hV (c.equivFun X)
    change V (b.equivFun ((c.equivFun.symm (c.equivFun X) : T) : N.Algebra)) = _ at hh
    rwa [LinearEquiv.symm_apply_apply] at hh
  have h := coordinate_map_apply_bound V _ (by positivity) hVb (b.equivFun (X : N.Algebra))
  rw [he] at h
  calc
    |η X| = ‖∑ j, c.repr X j * η (c j)‖ := by
      rw [← Real.norm_eq_abs]
      congr 1
      calc
        _ = η (∑ j, c.repr X j • c j) := by rw [c.sum_repr]
        _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
    _ ≤ ∑ j : Fin t, ‖c.repr X j * η (c j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin t, ‖c.equivFun X‖ * (H : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Real.norm_eq_abs (η (c j))]
      exact mul_le_mul (norm_le_pi_norm _ _) (hη j) (abs_nonneg _) (norm_nonneg _)
    _ = (t : ℝ) * H * ‖c.equivFun X‖ := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

set_option maxHeartbeats 1700000 in
/-- The actual twisted nilmanifold and the integral frequencies in a
controlled basis of every surviving central period lattice. -/
theorem restrictedTest : restrictedTestStatement.{u,v} := by
  intro s k C₀
  obtain ⟨cG, hG⟩ := restrictedTestWithFrequency.{u,v} s k C₀
  obtain ⟨cg, hSub⟩ := Grids.subgroupGrids.{u,v} s k
  let c := max C₀ cG
  let Cdepth := cg + 12
  let cB := (c + 4) * (3 * Cdepth + 1)
  let C := max c (cB + 7)
  refine ⟨C, ?_⟩
  intro N d M B A H ε₀ a F hs hA hd hB hH hε ha hD hF hFn
  classical
  obtain ⟨P, Y, e, E, f, J, F₀, hed, hsP, hf, hfs, hJ, hExp, hLat, hLay, hE, hJE, hF₀L,
    hF₀N, hF₀, hFreq⟩ := hG N d M B A H ε₀ a F hs hA hd hB hH hε ha hD hF hFn
  have hc₀ : C₀ ≤ c := le_max_left _ _
  have hcG : cG ≤ c := le_max_right _ _
  have hcC : c ≤ C := le_max_left _ _
  have hGC : InvSizeSpec.Q A cG ≤ InvSizeSpec.Q A C := q_mono A hA (hcG.trans hcC)
  refine ⟨P, Y, e, E, f, J, F₀, hed, hsP, hf, hfs, hJ, hExp, hLat, hLay,
    (fun i j t => height_mono_real hGC (hE i j t)),
    (fun i j => height_mono_real hGC (hJE i j)), hF₀L, hF₀N.trans hGC, hF₀, ?_⟩
  intro T η hη hb
  let S := T.comap J.toLinearMap
  let ξ : S →ₗ[ℝ] ℝ := η.comp (J.toLinearMap.restrict (p := S) (q := T) (fun _ h => h))
  change InvPolySpec.HasVerticalFrequency Y ξ F₀ ∧ _
  have hξ := hFreq T η hη
  refine ⟨hξ, ?_⟩
  obtain ⟨t, b, hb, hηb⟩ := hb
  have htd : t ≤ d := by
    have h := Submodule.finrank_le T
    rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis B.basis] at h
    simpa only [Fintype.card_fin] using h
  let H₀ := ⌈InvSizeSpec.Q A c⌉₊
  have hdc : InvSizeSpec.ControlledCount A c d :=
    hd.trans (pow_le_pow_right₀ (by linarith) hc₀)
  obtain ⟨hH₀, hbudget⟩ := budget_at_ceiling A hA d c hdc
  have hQH : InvSizeSpec.Q A C₀ ≤ (H₀ : ℝ) := (q_mono A hA hc₀).trans (Nat.le_ceil _)
  have hQG : InvSizeSpec.Q A cG ≤ (H₀ : ℝ) := (q_mono A hA hcG).trans (Nat.le_ceil _)
  have hbH i j := height_mono_real hQH (hb i j)
  have hηH i := (hηb i).trans hQH
  have hJH i j := height_mono_real hQG (hJE i j)
  obtain ⟨m, cS, hme, hcS⟩ :=
    rational_preimage_basis B.basis E.basis T b J.toLinearMap hH₀ hbH hJH
  let H₁ := GridsSpec.budget d H₀ 7
  have hH₀₁ : H₀ ≤ H₁ := budget_base hH₀
  have hH₁ := hH₀.trans hH₀₁
  let W : LieSubalgebra ℝ P.Algebra :=
    { S with
      lie_mem' := by
        intro x y hx hy
        change J ⁅x,y⁆ ∈ T
        rw [J.map_lie, hη.1 ⟨J x, hx⟩ (J y)]
        exact T.zero_mem }
  let bW : Module.Basis (Fin m) ℝ W := cS
  have hbW i j : RationalEntryHeightAtMost (E.basis.repr (bW i : P.Algebra) j) H₁ :=
    height_mono_real (by exact_mod_cast rational_preimage_bound hed htd hH₀) (hcS i j)
  have hW (X Y : W) : ⁅X,Y⁆ = 0 := by
    apply Subtype.ext
    exact hξ.1 ⟨(X : P.Algebra), X.property⟩ (Y : P.Algebra)
  have hEH : ChartSpec.RationalBasis E.basis H₁ :=
    fun i j l => height_mono_real (hQG.trans (by exact_mod_cast hH₀₁)) (hE i j l)
  obtain ⟨b', hb', hperiod⟩ := central_period_basis_from_rational_basis E hsP hH₁ hEH W hW
    bW hme hbW (cg := cg) (by
      obtain ⟨U, hU, _, _, _, P', Y', f', L', c', _, _, _, hexp, hlat, _, hchange, hctrl⟩ :=
        hSub P e H₁ Y E W m bW hsP hH₁ hEH hbW
      exact ⟨U, hU, P', Y', f', L', c', hexp, hlat, hchange, hctrl⟩)
  let K := GridsSpec.budget d H₀ Cdepth
  have hKK : (GridsSpec.budget e H₁ (cg + 4)) ≤ K := by
    have hd' := budget_mono_dim (d := d) (e := e) (M := H₁) (C := cg + 4) hH₁ hed
    have hCeq : 7 + (cg + 4) + 1 = Cdepth := by dsimp [Cdepth]; omega
    have hc' := budget_comp (d := d) (C := 7) (D := cg + 4) hH₀
    rw [hCeq] at hc'
    exact hd'.trans hc' 
  have hH₀K : H₀ ≤ K := budget_base hH₀
  have hK : 1 ≤ K := hH₀.trans hH₀K
  have hdK : d ≤ K := by
    change d ≤ ((d + 2) * H₀) ^ ((d + 2) ^ (3 * Cdepth))
    exact ((Nat.le_add_right d 2).trans (Nat.le_mul_of_pos_right _ hH₀)).trans
      (Nat.le_self_pow (by positivity) _)
  have hIK : RationalOpsSpec.inverseBound t H₀ ≤ K := by
    have hH₀₀ : H₀ ≤ GridsSpec.budget d H₀ 0 := budget_base hH₀
    have hI := (RationalOps.iteratedGrowth d H₀ 0 t hH₀ htd).1.2.2.2.2.1
    exact ((inverseBound_height_mono hH₀₀).trans hI).trans
      (budget_mono_depth hH₀ (by dsimp [Cdepth]; omega))
  have hKb : (K : ℝ) ≤ InvSizeSpec.Q A cB := hbudget Cdepth
  have hKfinal : (K : ℝ) ≤ InvSizeSpec.Q A C :=
    hKb.trans (q_mono A hA (le_trans (Nat.le_add_right cB 7) (le_max_right _ _)))
  have hK7 : (K : ℝ) ^ 7 ≤ InvSizeSpec.Q A C :=
    (pow_le_pow_left₀ (by positivity) hKb 7).trans
      ((q_pow_le A hA cB 7).trans (q_mono A hA (le_max_right _ _)))
  let bS : Module.Basis (Fin m) ℝ S := b'
  have hbS (i j) : RationalEntryHeightAtMost (E.basis.repr (bS i : P.Algebra) j) K :=
    height_mono_real (by exact_mod_cast hKK) (hb' i j)
  refine ⟨m, bS, fun i j => height_mono_real hKfinal (hbS i j), ?_, hperiod⟩
  intro i
  have hi : P.exp (bS i : P.Algebra) ∈ Y.lattice := by
    let zᵢ : Fin m → ℤ := Pi.single i 1
    have hrepr : bS.equivFun (bS i) = fun j => (zᵢ j : ℝ) := by
      ext j
      by_cases h : i = j
      · subst j
        simp [zᵢ]
      · simp [zᵢ, Pi.single_apply, h, Ne.symm h]
    have hm : P.exp (bS i : P.Algebra) ∈ Set.range (fun z : Fin m → ℤ =>
      P.exp (bS.equivFun.symm (fun j => (z j : ℝ)) : S)) := by
      refine ⟨zᵢ, ?_⟩
      change P.exp (bS.equivFun.symm (fun j => (zᵢ j : ℝ)) : S) = _
      rw [← hrepr, LinearEquiv.symm_apply_apply]
    exact (hperiod.le hm).1
  obtain ⟨z, hz⟩ := hξ.2.1 (bS i) hi
  refine ⟨z, hz, ?_⟩
  rw [← hz]
  let X : T := ⟨J (bS i : P.Algebra), (bS i).property⟩
  have heval : ξ (bS i) = η X := rfl
  rw [heval]
  have hNormS : ‖E.basis.equivFun (bS i : P.Algebra)‖ ≤ (K : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact height_entry_abs_le (hbS i j)
  let JL := coordinateLinearMap B.basis E.basis J.toLinearMap
  have hOp : ‖JL‖ ≤ (e : ℝ) * H₀ := coordinateLinearMap_norm_le B.basis E.basis
    J.toLinearMap _ (by positivity) hJH
  have hX : ‖B.basis.equivFun (X : N.Algebra)‖ ≤ (e : ℝ) * H₀ * K := by
    have he : B.basis.equivFun (X : N.Algebra) = JL (E.basis.equivFun (bS i : P.Algebra)) := by
      change B.basis.equivFun (X : N.Algebra) =
        B.basis.equivFun (J (E.basis.equivFun.symm (E.basis.equivFun (bS i : P.Algebra))))
      rw [LinearEquiv.symm_apply_apply]
    rw [he]
    exact (JL.le_opNorm _).trans (mul_le_mul hOp hNormS (norm_nonneg _) (by positivity))
  have hT' : (t : ℝ) ≤ K := by exact_mod_cast htd.trans hdK
  have hE' : (e : ℝ) ≤ K := by exact_mod_cast hed.trans hdK
  have hD' : (d : ℝ) ≤ K := by exact_mod_cast hdK
  have hI' : (RationalOpsSpec.inverseBound t H₀ : ℝ) ≤ K := by exact_mod_cast hIK
  have hH' : (H₀ : ℝ) ≤ K := by exact_mod_cast hH₀K
  refine (evaluation_in_ambient_coordinates B.basis T b η hH₀ hbH hηH X).trans ?_
  apply le_trans _ hK7
  calc
    _ ≤ (t : ℝ) * H₀ * ((d : ℝ) * RationalOpsSpec.inverseBound t H₀ * ((e : ℝ) * H₀ * K)) := by
      gcongr
    _ ≤ (K : ℝ) * K * ((K : ℝ) * K * ((K : ℝ) * K * K)) := by gcongr
    _ = (K : ℝ) ^ 7 := by ring

end

end LocalUniformity.InvFreeze
