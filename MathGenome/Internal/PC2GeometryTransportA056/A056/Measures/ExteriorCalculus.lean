import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.ExteriorCalculus
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.FormData
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open TopologicalSpace
open scoped Topology ContDiff
namespace A056
open ExteriorCalculusSpec
variable {N M k : ℕ}

theorem formD_continuous_linear : ExteriorCalculusSpec.formD_continuous_linear := by
  intro N U m
  exact ⟨(formD U m).continuous, (formD U m).isLinear⟩

theorem formD_support : ExteriorCalculusSpec.formD_support := by
  intro N U m α
  cases m with
  | negSucc n =>
    rw [formD_endpoint (Or.inl (by omega))]
    simp
  | ofNat k =>
    erw [show ⇑(formD U k α) = extDeriv (n := k) α from funext (formD_apply α)]
    exact (tsupport_comp_subset (map_zero
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ (E N) ℝ))
      (fderiv ℝ α)).trans (tsupport_fderiv_subset ℝ)

theorem formD_square : ExteriorCalculusSpec.formD_square := by
  intro N U m α
  cases m with
  | negSucc n =>
    rw [formD_endpoint (U := U) (m := .negSucc n) (Or.inl (by omega))]
    simp
  | ofNat k =>
    apply TestFunction.ext
    intro x
    erw [formD_apply (k := k+1), show ⇑(formD U k α) = extDeriv (n := k) α from
      funext (formD_apply α)]
    exact extDeriv_extDeriv_apply (n := k) (x := x) α.contDiff.contDiffAt (by simp)

theorem pullback_d : ExteriorCalculusSpec.pullback_d := by
  intro N M k f α x hα hf
  exact extDeriv_pullback (n := k) hα hf (by simp)

theorem pullback_comp : ExteriorCalculusSpec.pullback_comp := by
  intro N M P m f g α x hf hg
  unfold formPullback
  rw [fderiv_comp x hg hf]
  cases m <;> rfl

theorem signed_components : ExteriorCalculusSpec.signed_components := by
  intro N k β x h v
  erw [extDeriv_apply (n := k) h]
  simp [zsmul_eq_mul]
  rfl

theorem contraction_component : ExteriorCalculusSpec.contraction_component := by
  intro k dx X i
  let e := EuclideanSpace.basisFun (Fin (k+1)) ℝ
  let L := (ContinuousAlternatingMap.apply ℝ (E (k+1)) ℝ (i.removeNth e)).comp
    (ContinuousAlternatingMap.curryLeft (n := k) dx)
  have h : L.toLinearMap = ((-1 : ℝ) ^ i.val * dx e) • e.toBasis.coord i := by
    apply e.toBasis.ext
    intro j
    change dx.toAlternatingMap (Matrix.vecCons (e j) (i.removeNth e)) =
      ((-1 : ℝ) ^ i.val * dx e) * e.toBasis.coord i (e.toBasis j)
    erw [← AlternatingMap.neg_one_pow_smul_map_insertNth (n := k), Fin.insertNth_removeNth]
    by_cases h : j = i
    · subst j
      simp [zsmul_eq_mul]
      rfl
    · erw [AlternatingMap.map_eq_zero_of_eq dx.toAlternatingMap (Function.update (⇑e) i (e j)) (i := i) (j := j)
        (by exact (Function.update_self i (e j) (⇑e)).trans (Function.update_of_ne h (e j) (⇑e)).symm) (Ne.symm h)]
      simp [Ne.symm h]
  have he := LinearMap.congr_fun h X
  change L X = (-1 : ℝ) ^ i.val * X i * dx e
  change L X = ((-1 : ℝ) ^ i.val * dx e) * e.toBasis.repr X i at he
  rw [he]
  change _ * X i = _
  ring

theorem contraction_divergence : ExteriorCalculusSpec.contraction_divergence := by
  intro k dx X x h
  let e := EuclideanSpace.basisFun (Fin (k+1)) ℝ
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply sub_eq_zero.mp
  apply (AlternatingMap.map_basis_eq_zero_iff e.toBasis _).mp
  rw [sub_apply, sub_eq_zero]
  change extDeriv (n := k) (fun y => dx.curryLeft (X y)) x e =
    (∑ i, fderiv ℝ X x (e i) i) * dx e
  unfold extDeriv
  erw [fderiv_comp (f := X) (g := ⇑(ContinuousAlternatingMap.curryLeft (n := k) dx)) x
    (by fun_prop) h]
  simp only [ContinuousLinearMap.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousLinearMap.comp_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  erw [contraction_component dx _ i]
  simp [zsmul_eq_mul, ← mul_assoc, ← pow_add, Even.neg_one_pow (even_two_mul _), ← two_mul]
  exact Or.inl rfl

private lemma smoothProd {ι : Type} (s : Finset ι) {g : ι → E N → ℝ} {x : E N}
    (h : ∀ i, ContDiffAt ℝ ∞ (g i) x) :
    ContDiffAt ℝ ∞ (fun y => ∏ i ∈ s, g i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact contDiffAt_const
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

private lemma smoothPull {f : E N → E M} {α : E M → Covector M k} {x : E N}
    (hf : ContDiffAt ℝ ∞ f x) (ha : ContDiffAt ℝ ∞ α (f x)) :
    ContDiffAt ℝ ∞ (formPullback k f α) x := by
  let e := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  let b := (EuclideanSpace.basisFun (Fin M) ℝ).toBasis
  let L : Covector N k →ₗ[ℝ] ((Fin k → Fin N) → ℝ) :=
    LinearMap.pi fun r => (frameVector (e ∘ r)).toLinearMap
  have hinj : Function.Injective L := by
    intro a b h
    exact ContinuousAlternatingMap.toAlternatingMap_injective
      (e.ext_alternating fun r _ => congrFun h r)
  obtain ⟨T,hT⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let F := formPullback k f α
  have eq : formPullback k f α = T.toContinuousLinearMap ∘ (L ∘ F) := by
    funext y
    exact (LinearMap.congr_fun hT (F y)).symm
  rw [eq]
  apply T.toContinuousLinearMap.contDiff.contDiffAt.comp
  apply contDiffAt_pi.mpr
  intro r
  let v := fun (y : E N) (i : Fin k) => fderiv ℝ f y (e (r i))
  have h : (fun y => L (F y) r) = fun y =>
      ∑ t : Fin k → Fin M, (∏ i, b.coord (t i) (v y i)) • α (f y) (b ∘ t) := by
    funext y
    change α (f y) (v y) = _
    have z := (show E M [⋀^Fin k]→L[ℝ] ℝ from α (f y)).toAlternatingMap.toMultilinearMap.map_sum
      (α := fun _ => Fin M) (fun i j => b.repr (v y i) j • b j)
    simp only [b.sum_repr, MultilinearMap.map_smul_univ, Module.Basis.coord_apply] at z ⊢
    exact z
  change ContDiffAt ℝ ∞ (fun y => L (F y) r) x
  rw [h]
  apply ContDiffAt.sum
  intro t _
  refine ContDiffAt.smul (f := fun y => ∏ i, b.coord (t i) (v y i)) (g := fun y => α (f y) (b ∘ t)) ?_ ?_
  · apply smoothProd (g := fun i y => b.coord (t i) (v y i))
    intro i
    exact (b.coord (t i)).toContinuousLinearMap.contDiff.contDiffAt.comp x
      ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
  · exact (frameVector (b ∘ t)).contDiff.contDiffAt.comp x (ha.comp x hf)

theorem pullback_cutoff : ExteriorCalculusSpec.pullback_cutoff := by
  intro N M U K f m α hK hKU hf ha
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK U.isOpen hKU
  obtain ⟨D,hD,hKD,hDL⟩ := exists_compact_between hK isOpen_interior hKL
  obtain ⟨χ,hχ,_,hs,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hD.isClosed hDL
  have sub : tsupport χ ⊆ L := by
    rw [tsupport, hs]
    exact closure_minimal interior_subset hL.isClosed
  have hc : HasCompactSupport χ := hL.of_isClosed_subset (isClosed_tsupport _) sub
  refine ⟨χ,hχ,hc,sub.trans hLU,fun x hx => ?_, ?_⟩
  · filter_upwards [isOpen_interior.mem_nhds (hKD hx)] with y hy
    exact (h1 y).mp (interior_subset hy)
  refine ⟨⟨χ • formPullback m f α, ?_, hc.smul_right,
    (tsupport_smul_subset_left _ _).trans (sub.trans hLU)⟩, fun _ => rfl⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ (U : Set (E N))
  · apply hχ.contDiffAt.smul
    cases m with
    | ofNat k => exact smoothPull (k := k) (hf.contDiffAt (U.isOpen.mem_nhds hx)) (ha x hx)
    | negSucc n => exact contDiffAt_const
  · apply (contDiffAt_const (c := (0 : Covector N m))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hLU (sub h)))] with y hy
    change χ y = 0 at hy
    simp [hy]

open Equiv
private abbrev splitFin (k : ℕ) : Fin 1 ⊕ Fin k ≃ Fin (k+1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))

private def shuf (i : Fin (k+1)) : Perm (Fin 1 ⊕ Fin k) :=
  (splitFin k).symm.permCongr i.cycleRange.symm

private lemma shuf_zero (i : Fin (k+1)) :
    splitFin k (shuf i (.inl 0)) = i := by
  unfold shuf
  rw [Equiv.permCongr_apply, Equiv.apply_symm_apply]
  exact Fin.cycleRange_symm_zero i

private lemma shuf_succ (i : Fin (k+1)) (j : Fin k) :
    splitFin k (shuf i (.inr j)) = i.succAbove j := by
  unfold shuf
  rw [Equiv.permCongr_apply, Equiv.apply_symm_apply]
  have h : (splitFin k) (.inr j) = j.succ := by
    apply Fin.ext
    change 1 + j.val = j.val + 1
    omega
  rw [Equiv.symm_symm, h, Fin.cycleRange_symm_succ]

private def shuffleEquiv (k : ℕ) : Fin (k+1) ≃ Perm.ModSumCongr (Fin 1) (Fin k) :=
  Equiv.ofBijective (fun i => Quotient.mk'' (shuf i)) (by
    constructor
    · intro i j h
      obtain ⟨⟨a,b⟩, hab⟩ := QuotientGroup.leftRel_apply.mp (Quotient.exact' h)
      have e := inv_mul_eq_iff_eq_mul.mp hab.symm
      rw [← shuf_zero j, e]
      simpa [Subsingleton.elim (a 0) 0] using (shuf_zero i).symm
    · intro q
      induction q using Quotient.inductionOn' with
      | _ σ =>
        let i := splitFin k (σ (.inl 0))
        refine ⟨i, Quotient.sound' (QuotientGroup.leftRel_apply.mpr ?_)⟩
        apply Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
        rintro _ ⟨j, rfl⟩
        rw [Subsingleton.elim j 0]
        exact ⟨0, (Perm.inv_eq_iff_eq.mpr ((splitFin k).injective (shuf_zero i)).symm).symm⟩)

private lemma wedgeEval (l : E N →L[ℝ] ℝ) (b : Covector N k)
    (v : Fin (k+1) → E N) :
    wedgeNat (i := 1) (j := k) (oneCovector l) b (v ∘ finCongr (Nat.add_comm 1 k)) =
      ∑ i : Fin (k+1), (-1 : ℝ)^i.val * (l (v i) * b (i.removeNth v)) := by
  let a : E N [⋀^Fin 1]→ₗ[ℝ] ℝ := (oneCovector l).toAlternatingMap
  let c : E N [⋀^Fin k]→ₗ[ℝ] ℝ := b.toAlternatingMap
  have he (t : E N [⋀^Fin (1+k)]→ₗ[ℝ] ℝ) (w : Fin (1+k) → E N) :
      (forgetContinuityEquiv N (1+k)).symm t w = t w :=
    congrArg (fun z : E N [⋀^Fin (1+k)]→ₗ[ℝ] ℝ => z w)
      ((forgetContinuityEquiv N (1+k)).apply_symm_apply t)
  change (forgetContinuityEquiv N (1+k)).symm
    (((TensorProduct.lid ℝ ℝ).toLinearMap.compAlternatingMap (a.domCoprod c)).domDomCongr
      finSumFinEquiv) (v ∘ finCongr (Nat.add_comm 1 k)) = _
  rw [he]
  change TensorProduct.lid ℝ ℝ ((a.domCoprod c) (v ∘ splitFin k)) = _
  rw [AlternatingMap.domCoprod_apply, sum_apply, map_sum, ← Equiv.sum_comp (shuffleEquiv k)]
  apply Finset.sum_congr rfl
  intro i _
  change TensorProduct.lid ℝ ℝ
    (AlternatingMap.domCoprod.summand a c (Quotient.mk'' (shuf i)) (v ∘ splitFin k)) = _
  rw [AlternatingMap.domCoprod.summand_mk'', smul_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply]
  have hs : Perm.sign (shuf i) = (-1)^i.val := by
    rw [shuf, Perm.sign_permCongr, Perm.sign_symm, Fin.sign_cycleRange]
  rw [hs, Units.smul_def, map_zsmul, TensorProduct.lid_tmul]
  simp only [Function.comp_apply, shuf_succ, zsmul_eq_mul, smul_eq_mul,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  change (-1 : ℝ)^i.val * (l (v (splitFin k (shuf i (.inl 0)))) * b (i.removeNth v)) = _
  rw [shuf_zero]

private lemma wedgeHEq {m q : ℤ} (h : 1 + q = m) (l : E N →L[ℝ] ℝ)
    (b : Covector N q) :
    HEq ((Eq.mp (congrArg (fun r : ℤ => Covector N q →L[ℝ] Covector N r) h)
      (wedge (p := 1) (q := q) (oneCovector l))) b)
      (wedge (p := 1) (q := q) (oneCovector l) b) := by
  subst m
  rfl

private lemma evalHEq {i j : ℕ} (h : i = j)
    {a : E N [⋀^Fin i]→L[ℝ] ℝ} {b : E N [⋀^Fin j]→L[ℝ] ℝ}
    (hab : HEq a b) (v : Fin i → E N) :
    a v = b (v ∘ finCongr h.symm) := by
  subst j
  cases eq_of_heq hab
  rfl

private lemma wedgeArg {q : ℤ} (h : q = ↑k) (l : E N →L[ℝ] ℝ)
    {b : E N → Covector N q} {β : E N → Covector N k} (hb : HEq b β) (x : E N) :
    HEq (wedge (p := 1) (q := q) (oneCovector l) (b x))
      (wedgeNat (i := 1) (j := k) (oneCovector l) (β x)) := by
  subst q
  cases eq_of_heq hb
  rfl

theorem extDeriv_product : ExteriorCalculusSpec.extDeriv_product := by
  intro N k g β x hg hb
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply]
  unfold wedgeDifferential wedgeOne
  let B : E N → Covector N (↑(k+1)-1) := by
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact β
  have hB : HEq B β := by
    unfold B
    have aux {A B : Type} (h : A = B) (b : B) : HEq (Eq.mpr h b) b := by cases h; rfl
    exact (aux _ _).trans ((aux _ _).trans (aux _ _))
  have he := (wedgeHEq (m := ↑(k+1)) (q := ↑(k+1)-1) (by omega) (fderiv ℝ g x)
    (B x)).trans (wedgeArg (k := k) (by omega) _ hB x)
  erw [evalHEq (i := k+1) (j := 1+k) (Nat.add_comm k 1) he v, wedgeEval]
  · unfold extDeriv
    erw [fderiv_fun_smul hg hb, ContinuousAlternatingMap.alternatizeUncurryFin_apply (n := k)]
    simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      smul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (-1 : ℝ)^i.val * (g x * (fderiv ℝ β x (v i)) (i.removeNth v) +
      fderiv ℝ g x (v i) * β x (i.removeNth v)) = _
    ring_nf
    rfl
end A056
