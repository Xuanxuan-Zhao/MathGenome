import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C06.DyadicFactor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.DyadicClosure
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.Dimension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.TypeI

noncomputable section
namespace IndexGeometry.AN10.C06
open Star.Spec Projections.Spec IndexGeometry.AN10.Dyadic
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- A cyclic linear functional on a full matrix algebra is determined by its value at one. -/
private lemma cyclic_zero {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (f : Matrix ι ι ℂ →ₗ[ℂ] ℂ) (hc : ∀ a b, f (a*b) = f (b*a))
    (h : f 1 = 0) (x : Matrix ι ι ℂ) : f x = 0 := by
  open Matrix in
    have diag (i j : ι) : f (single i i 1) = f (single j j 1) := by
      simpa using hc (single i j 1) (single j i 1)
    have hd (j : ι) : f (single j j 1) = 0 := by
      rw [← sum_single_one, map_sum] at h
      simp_rw [fun i => diag i j] at h
      simpa [Finset.sum_const, nsmul_eq_mul, Fintype.card_ne_zero] using h
    refine Matrix.induction_on x ?_ ?_
    · intro a b ha hb
      rw [map_add, ha, hb, add_zero]
    intro i j c
    rw [show single i j c = c • single i j (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one],
      map_smul]
    suffices f (single i j 1) = 0 by rw [this, smul_zero]
    by_cases e : i = j
    · subst i
      exact hd j
    simpa [single_mul_single_of_ne _ _ _ _ (Ne.symm e)] using hc (single i i 1) (single i j 1)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : StarSubalgebra ℂ (Operator H)} {t : R →L[ℂ] ℂ}

private lemma infiniteStages (j : ∀ n, Mat n →ₐ[ℂ] R) (hi : ∀ n, Function.Injective (j n)) :
    ¬ FiniteDimensional ℂ R := by
  intro h
  let n := Module.finrank ℂ R
  have a := LinearMap.finrank_le_finrank_of_injective (f := (j n).toLinearMap) (hi n)
  simp only [Mat, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at a
  exact (Nat.lt_two_pow_self : n < 2^n).not_ge ((Nat.le_mul_of_pos_right _ (by positivity)).trans a)

/- Center u by subtracting its trace. For the resulting w, the functional
   a ↦ t (w * a) is cyclic on each matrix stage and vanishes at one.
   As a vector coefficient it vanishes on the strong closure, so we can test at w*. -/
private lemma scalarCenter (Ω : H) (hu : ‖Ω‖ = 1)
    (hv : ∀ x : R, t x = ⟪Ω, x.val Ω⟫_ℂ)
    (ht : Spec.tracial t) (hf : ∀ x : R, t (star x * x) = 0 → x = 0)
    (j : ∀ n, Mat n →ₐ[ℂ] R)
    (hd : (R : Set (Operator H)) = @closure _ (C05.Spec.sot H)
      (⋃ n, Set.range (fun a => (j n a).val)))
    (hn : C05.Spec.isVonNeumann H R) : isFactor H R := by
  have h1 : t 1 = 1 := by
    rw [hv]
    change ⟪Ω, Ω⟫_ℂ = 1
    simp [inner_self_eq_norm_sq_to_K, hu]
  let : Nontrivial H := ⟨Ω, 0, by intro e; simp [e] at hu⟩
  refine ⟨hn, one_ne_zero, Set.Subset.antisymm ?_ ?_⟩
  · rintro z ⟨hz, hc⟩
    let u : R := ⟨z,hz⟩
    let w := u - t u • (1 : R)
    have hw : t w = 0 := by simp [w,h1]
    have comm (a : R) : w * a = a * w := by
      have e : u * a = a * u := Subtype.ext (hc a.val a.property)
      simp [w, sub_mul, mul_sub, e]
    have hzj (n : ℕ) (a : Mat n) : t (w * j n a) = 0 := by
      let f := t.toLinearMap.comp ((LinearMap.mulLeft ℂ w).comp (j n).toLinearMap)
      refine cyclic_zero f ?_ ?_ a
      · intro x y
        change t (w * j n (x*y)) = t (w * j n (y*x))
        rw [map_mul (j n), map_mul (j n), ← mul_assoc, ht.2.2, ← mul_assoc, ← comm, mul_assoc]
      · change t (w * j n 1) = 0
        rw [map_one, mul_one, hw]
    have he : t (w * star w) = 0 := by
      rw [hv]
      let : TopologicalSpace (Operator H) := C05.Spec.sot H
      have hcont : Continuous (fun x : Operator H => x Ω) :=
        (continuous_apply Ω).comp (show Continuous (fun (x : Operator H) (y : H) => x y)
          from continuous_induced_dom)
      have hclosed := isClosed_eq ((continuous_const (y := Ω)).inner (𝕜 := ℂ)
        (w.val.continuous.comp hcont)) (continuous_const (y := (0 : ℂ)))
      have hm : (star w).val ∈ (R : Set (Operator H)) := (star w).property
      rw [hd] at hm
      refine closure_minimal ?_ hclosed hm
      intro x hx
      obtain ⟨n,a,rfl⟩ := Set.mem_iUnion.mp hx
      exact (hv (w * j n a)).symm.trans (hzj n a)
    rw [ht.2.2] at he
    exact ⟨t u, congrArg Subtype.val (sub_eq_zero.mp (hf w he)).symm⟩
  · rintro _ ⟨c,rfl⟩
    exact ⟨R.smul_mem R.one_mem c, fun x _ => by rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]⟩

/- Pull an isometry back through the model isomorphism. Its range defect
   is a projection of trace zero and hence vanishes by faithfulness. -/
private lemma finiteTop {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ht : Spec.tracial t) (hf : ∀ x : R, t (star x * x) = 0 → x = 0)
    (e : R ≃⋆ₐ[ℂ] (⊤ : StarSubalgebra ℂ (Operator K))) : isFinite K ⊤ 1 := by
  refine ⟨⟨by simp, star_one _, one_mul _⟩, ?_⟩
  rintro q _ ⟨_, _, v, hv, ha, hb⟩
  let V : (⊤ : StarSubalgebra ℂ (Operator K)) := ⟨v,hv⟩
  let x := e.symm V
  have es : e (star x) = star (e x) := e.map_star' x
  have hx : star x * x = 1 := by
    apply e.injective
    change e (star x * x) = e 1
    rw [map_mul e, es, map_one e, show e x = V from e.apply_symm_apply V]
    exact Subtype.ext ha
  have hp : star (1 - x * star x) * (1 - x * star x) = 1 - x * star x := by
    rw [star_sub, star_one, star_mul, star_star, mul_sub, mul_one, sub_mul, one_mul,
      mul_assoc x (star x), ← mul_assoc (star x), hx, one_mul, sub_self, sub_zero]
  have he : x * star x = 1 := by
    apply Eq.symm
    apply sub_eq_zero.mp
    apply hf
    rw [hp, map_sub, ht.2.2, hx, sub_self]
  apply_fun e at he
  rw [map_mul e, es, map_one e, show e x = V from e.apply_symm_apply V] at he
  exact hb.symm.trans (congrArg Subtype.val he)

private lemma finiteModel {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ht : Spec.tracial t) (hf : ∀ x : R, t (star x * x) = 0 → x = 0)
    (e : R ≃⋆ₐ[ℂ] (⊤ : StarSubalgebra ℂ (Operator K))) : FiniteDimensional ℂ R := by
  have h := finiteTop ht hf e
  have hK := (finiteProjection K 1 h.1).mp h
  have hr : LinearMap.range (1 : Operator K).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (fun x => ⟨x,rfl⟩)
  rw [hr] at hK
  have : FiniteDimensional ℂ K := (Submodule.topEquiv : (⊤ : Submodule ℂ K) ≃ₗ[ℂ] K).finiteDimensional
  let f := (⊤ : StarSubalgebra ℂ (Operator K)).subtype.toAlgHom.toLinearMap.comp
    e.toAlgEquiv.toLinearEquiv.toLinearMap
  exact FiniteDimensional.of_injective f (fun _ _ he => e.injective (Subtype.ext he))

theorem dyadicFactor : Spec.dyadicFactor := by
  intro A _ i τ h
  obtain ⟨H, _, _, _, π, Ω, R, t, hd, hu, hv, hn, hb, hs, hi, _, _, ht, hnormal,
    hnorm, hp, hf, hc⟩ := IndexGeometry.AN10.Dyadic.closureResult A i τ h
  have hm (n : ℕ) (a : Mat n) : π.comp (i n) a ∈ R := by
    change π.comp (i n) a ∈ (R : Set (Operator H))
    rw [hs]
    exact @subset_closure _ (C05.Spec.sot H) _ _ (Set.mem_iUnion.mpr ⟨n,a,rfl⟩)
  let j := fun n => (π.comp (i n)).toAlgHom.codRestrict R.toSubalgebra (hm n)
  have hinf := infiniteStages (R := R) j (fun n _ _ e => hi n (congrArg Subtype.val e))
  have tr : Spec.tracial t := ⟨hp, hnorm, hc⟩
  have fac := scalarCenter Ω hu ht tr hf j hs hn
  have diff : ∀ p, ¬ isMinimal H R p := by
    intro p hmin
    obtain ⟨I,L,_,_,_,U,e,_⟩ := typeIModel H R fac ((factorTypes H R fac).1.mpr ⟨p,hmin⟩)
    exact hinf (finiteModel tr hf e)
  obtain ⟨_,_,unique,ty⟩ := dimension H R fac diff t tr hf hnormal
  exact ⟨H, _, _, _, π, Ω, R, t, hd, hu, hv, hb, hs, hi, hinf, ty, ht, tr, hf, hnormal, unique⟩

end IndexGeometry.AN10.C06
