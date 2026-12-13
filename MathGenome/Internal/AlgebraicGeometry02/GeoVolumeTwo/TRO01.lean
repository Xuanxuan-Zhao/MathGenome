import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.InitialRoot
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Tropical
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TRO01

noncomputable section
namespace GeoVolumeTwo.TRO01
open Trop Toric
universe u
variable {K : Type u} [Field K] (v : RealVal K) {n : ℕ}

theorem isClosed_tieLocus (f : CoordLaurent K n) : IsClosed (tieLocus v f) := by
  let s : Set (Exponents n) := ↑f.coeff.support
  let W (m : Exponents n) (w : Fin n → ℝ) := -WithZero.log (v (f.coeff m)) + Trop.pairing w m
  have hc (m) : Continuous (W m) := by
    unfold W Trop.pairing
    exact continuous_const.add (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul continuous_const)
  have hw (m) (hm : m ∈ s) (w : Fin n → ℝ) : weight v f w m = ↑(W m w) := by
    simp only [weight, nu, ite_eq_right (Finsupp.mem_support_iff.mp hm), W, WithTop.coe_add]
  let A (m : Exponents n) := {w | m ∈ active v f w}
  have hA (m) (hm : m ∈ s) : IsClosed (A m) := by
    have e : A m = ⋂ j ∈ s, {w | W m w ≤ W j w} := by
      ext w
      simp only [A, Set.mem_ofPred_eq, active, Set.mem_iInter]
      refine (and_iff_right (show m ∈ f.coeff.support from hm)).trans ?_
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      rw [hw m hm, hw j hj, WithTop.coe_le_coe]
    rw [e]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le (hc m) (hc j)
  have e : tieLocus v f = ⋃ a ∈ s, ⋃ b ∈ s \ {a}, A a ∩ A b := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff]
    constructor
    · rintro ⟨a,ha,b,hb,h⟩
      exact ⟨a,ha.1,b,⟨hb.1,Ne.symm h⟩,ha,hb⟩
    · rintro ⟨a,_,b,⟨_,h⟩,ha,hb⟩
      exact ⟨a,ha,b,hb,Ne.symm h⟩
  rw [e]
  have hs : s.Finite := Finset.finite_toSet _
  exact hs.isClosed_biUnion fun a ha => (hs.sdiff).isClosed_biUnion fun b hb =>
    (hA a ha).inter (hA b hb.1)

variable (x : Fin n → Kˣ) (f : CoordLaurent K n)

theorem coeff_rescale (m : Exponents n) :
    (rescale x f).coeff m = f.coeff m * ∏ i, ((x i ^ m i : Kˣ) : K) := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h k => simp [h,k,add_mul]
  | single j c =>
    by_cases h : j = m
    · subst j
      simp [rescale,twist]
    · simp [rescale,twist,h]

private lemma nz (m : Exponents n) :
    (rescale x f).coeff m ≠ 0 ↔ m ∈ f.coeff.support := by
  rw [coeff_rescale,Finsupp.mem_support_iff]
  exact ⟨left_ne_zero_of_mul,fun h => mul_ne_zero h (Finset.prod_ne_zero_iff.mpr
    fun i _ => Units.ne_zero _)⟩

private lemma weight_log (m : Exponents n) (hm : m ∈ f.coeff.support) :
    weight v f (vector v x) m = ↑(-WithZero.log (v ((rescale x f).coeff m))) := by
  have prod (s : Finset (Fin n)) :
      -WithZero.log (v (∏ i ∈ s, ((x i ^ m i : Kˣ) : K))) =
        ∑ i ∈ s, vector v x i * m i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, map_mul,
        WithZero.log_mul (v.ne_zero_iff.mpr (Units.ne_zero _))
          (v.ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => Units.ne_zero _)),
        neg_add, ih, Units.val_zpow_eq_zpow_val, map_zpow₀, WithZero.log_zpow,
        zsmul_eq_mul, mul_comm, vector, unitValue, neg_mul]
  rw [coeff_rescale, map_mul, WithZero.log_mul (v.ne_zero_iff.mpr (Finsupp.mem_support_iff.mp hm))
    (v.ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => Units.ne_zero _)),
    neg_add, prod, WithTop.coe_add, weight, nu, ite_eq_right (Finsupp.mem_support_iff.mp hm)]
  rfl

theorem active_iff_leastCoeff (m : Exponents n) :
    m ∈ active v f (vector v x) ↔ leastCoeff v (rescale x f) m := by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [nz]
  refine and_congr_right fun hm => ?_
  refine forall_congr' fun j => ?_
  by_cases hj : j ∈ f.coeff.support
  · rw [forall_prop_of_true hj, weight_log v x f m hm, weight_log v x f j hj,
      WithTop.coe_le_coe, neg_le_neg_iff, WithZero.log_le_log
        (v.ne_zero_iff.mpr ((nz x f j).mpr hj)) (v.ne_zero_iff.mpr ((nz x f m).mpr hm))]
  · have hz := not_ne_iff.mp (mt (nz x f j).mp hj)
    simp [hj,hz]

theorem tie_of_zero (hf : f ≠ 0) (hx : eval K x f = 0) : vector v x ∈ tieLocus v f := by
  classical
  let g := rescale x f
  have he : ∑ i ∈ f.coeff.support, g.coeff i = 0 := by
    simp only [g, coeff_rescale]
    exact hx
  have hs : f.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h => hf (AddMonoidAlgebra.ext h)
  obtain ⟨m,hm,hmax⟩ := f.coeff.support.exists_max_image (fun i => v (g.coeff i)) hs
  have hleast : leastCoeff v g m := by
    refine ⟨(nz x f m).mpr hm, fun j => ?_⟩
    by_cases hj : j ∈ f.coeff.support
    · exact hmax j hj
    · have hz : g.coeff j = 0 := not_ne_iff.mp (mt (nz x f j).mp hj)
      simp [hz]
  by_contra hn
  have hstrict (i) (hi : i ∈ f.coeff.support \ {m}) : v (g.coeff i) < v (g.coeff m) := by
    obtain ⟨hi, hne⟩ := Finset.mem_sdiff.mp hi
    refine (hmax i hi).lt_of_not_ge fun h => hn ?_
    exact ⟨i, (active_iff_leastCoeff v x f i).mpr
      ⟨(nz x f i).mpr hi, fun j => (hleast.2 j).trans h⟩,
      m, (active_iff_leastCoeff v x f m).mpr hleast, by simpa using hne⟩
  have eq := v.map_sum_eq_of_lt (f := fun i => g.coeff i) hm hstrict
  rw [he,map_zero] at eq
  exact v.ne_zero_iff.mpr hleast.1 eq.symm

private lemma survives (g : CoordLaurent K n) {a b : Exponents n}
    (ha : leastCoeff v g a) (hb : leastCoeff v g b) :
    b ∈ (reduce v (normalize v g a ha)).coeff.support := by
  classical
  rw [Finsupp.mem_support_iff, reduce, AddMonoidAlgebra.coeff_mapRingHom]
  intro hz
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff] at hz
  have eq : ((normalize v g a ha).coeff b : K) = g.coeff b / g.coeff a := by
    rw [Trop.normalize, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single_of_mem b (Finsupp.mem_support_iff.mpr hb.1)]
    · simp
    intro j _ h
    simp [h]
  rw [eq, map_div₀, le_antisymm (ha.2 b) (hb.2 a),
    div_self (v.ne_zero_iff.mpr ha.1)] at hz
  exact lt_irrefl _ hz

theorem eval_rescale (y : Fin n → Kˣ) : eval K y (rescale x f) = eval K (x * y) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | single m c =>
    simp [eval,evalOver,rescale,twist,monomialValue,mul_zpow,Finset.prod_mul_distrib,mul_assoc]

theorem lift_tie [IsAlgClosed K] (h : vector v x ∈ tieLocus v f) :
    vector v x ∈ vector v '' {y : Fin n → Kˣ | eval K y f = 0} := by
  obtain ⟨a,ha,b,hb,hne⟩ := h
  have h₁ := (active_iff_leastCoeff v x f a).mp ha
  have h₂ := (active_iff_leastCoeff v x f b).mp hb
  obtain ⟨y,hy,he⟩ := InitialRoot.exists_unit_zero v (normalize v (rescale x f) a h₁)
    ⟨a,survives v _ h₁ h₁,b,survives v _ h₁ h₂,hne⟩
  refine ⟨x * y, ?_, ?_⟩
  · rw [Tropical.extend_normalize, map_mul, eval_rescale] at he
    refine (mul_eq_zero.mp he).resolve_left ?_
    simp [eval,evalOver,monomialValue,h₁.1]
  · funext i
    simp [vector,unitValue,hy]

theorem kapranov [IsAlgClosed K] (v : RealVal K) (hv : ∃ x : Kˣ, unitValue v x ≠ 0)
    {n : ℕ} (f : CoordLaurent K n) (hf : f ≠ 0) :
    closure (vector v '' {x : Fin n → Kˣ | eval K x f = 0}) = tieLocus v f := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_tieLocus v f)
    rintro _ ⟨x,hx,rfl⟩
    exact tie_of_zero v x f hf hx
  intro w hw
  refine closure_mono ?_ (ValuePoints.activeClosure v hv f hf w)
  rintro y ⟨hy,he⟩
  choose x hx using hy
  have e : vector v x = y := funext hx
  subst y
  apply lift_tie
  change (active v f _).Nontrivial
  rw [he]
  exact hw

end GeoVolumeTwo.TRO01
