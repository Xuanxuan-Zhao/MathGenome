import Mathlib.Analysis.InnerProductSpace.TensorProduct

noncomputable section
namespace IndexGeometry.GEO12.BottChiralBlock
open LinearMap Module
open scoped TensorProduct

section
variable {E E' F F' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
  [AddCommGroup F] [Module ℂ F] [AddCommGroup F'] [Module ℂ F']

/-- Even to odd part of the graded sum, with odd summands ordered -+, +-. -/
def chiral (A : E →ₗ[ℂ] E') (P : E' →ₗ[ℂ] E) (B : F →ₗ[ℂ] F') (Q : F' →ₗ[ℂ] F) :
    ((E ⊗[ℂ] F) × (E' ⊗[ℂ] F')) →ₗ[ℂ] ((E' ⊗[ℂ] F) × (E ⊗[ℂ] F')) :=
  ((TensorProduct.map A (LinearMap.id : F →ₗ[ℂ] F)).coprod
    (-(TensorProduct.map (LinearMap.id : E' →ₗ[ℂ] E') Q))).prod
    ((TensorProduct.map (LinearMap.id : E →ₗ[ℂ] E) B).coprod
      (TensorProduct.map P (LinearMap.id : F' →ₗ[ℂ] F')))

end

private theorem reverse_bijective {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    (h : InnerProductSpace.Core ℂ X) (k : InnerProductSpace.Core ℂ Y)
    (a : X →ₗ[ℂ] Y) (p : Y →ₗ[ℂ] X) (dual : ∀ x y, k.inner (a x) y = h.inner x (p y))
    (ha : Function.Bijective a) : Function.Bijective p := by
  have hi : Function.Injective p := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨x,hx⟩ := ha.2 y
    apply k.definite
    calc
      k.inner y y = k.inner (a x) y := by rw [hx]
      _ = h.inner x (p y) := dual x y
      _ = 0 := by rw [hy]; exact InnerProductSpace.Core.inner_zero_right _
  exact ⟨hi, (injective_iff_surjective_of_finrank_eq_finrank
    (LinearEquiv.ofBijective a ha).finrank_eq.symm).mp hi⟩

/-- On the kernel the two mixed pairings become opposite squared norms. -/
private theorem block {X Y U V : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
    [Module ℂ Y] [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (a : X →ₗ[ℂ] U) (c : Y →ₗ[ℂ] U) (b : X →ₗ[ℂ] V) (d : Y →ₗ[ℂ] V)
    (cross : ∀ x y, inner ℂ (a x) (c y) = inner ℂ (b x) (d y))
    (inv : (Function.Bijective a ∧ Function.Bijective d) ∨
      (Function.Bijective b ∧ Function.Bijective c)) :
    Function.Bijective ((a.coprod (-c)).prod (b.coprod d)) := by
  have dim : finrank ℂ (X × Y) = finrank ℂ (U × V) := by
    rw [finrank_prod, finrank_prod]
    rcases inv with ⟨ha,hd⟩ | ⟨hb,hc⟩
    · rw [(LinearEquiv.ofBijective a ha).finrank_eq, (LinearEquiv.ofBijective d hd).finrank_eq]
    · rw [(LinearEquiv.ofBijective b hb).finrank_eq, (LinearEquiv.ofBijective c hc).finrank_eq, add_comm]
  suffices hi : Function.Injective ((a.coprod (-c)).prod (b.coprod d)) from
    ⟨hi, (injective_iff_surjective_of_finrank_eq_finrank dim).mp hi⟩
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y⟩ he
  have e : a x = c y := sub_eq_zero.mp (by
    rw [sub_eq_add_neg]; exact congrArg Prod.fst he)
  have f : d y = -b x := eq_neg_of_add_eq_zero_right (congrArg Prod.snd he)
  have h := cross x y
  rw [← e, f, inner_neg_right] at h
  have hr := congrArg RCLike.re h
  rw [map_neg] at hr
  have ha : a x = 0 := (re_inner_self_nonpos (𝕜 := ℂ)).mp
    (hr.trans_le (neg_nonpos.mpr (inner_self_nonneg (𝕜 := ℂ))))
  have hb : b x = 0 := by
    rw [ha, inner_zero_left, eq_comm, neg_eq_zero] at h
    exact inner_self_eq_zero.mp h
  have hc := e.symm.trans ha
  have hd : d y = 0 := by rw [f,hb,neg_zero]
  rcases inv with ⟨ia,id'⟩ | ⟨ib,ic⟩
  · exact Prod.ext (ia.1 (ha.trans (map_zero a).symm)) (id'.1 (hd.trans (map_zero d).symm))
  · exact Prod.ext (ib.1 (hb.trans (map_zero b).symm)) (ic.1 (hc.trans (map_zero c).symm))

private theorem mixed {E E' F F' : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (A : E →ₗ[ℂ] E') (P : E' →ₗ[ℂ] E) (B : F →ₗ[ℂ] F') (Q : F' →ₗ[ℂ] F)
    (ha : ∀ x y, inner ℂ (A x) y = inner ℂ x (P y))
    (hb : ∀ x y, inner ℂ (B x) y = inner ℂ x (Q y))
    (x : E ⊗[ℂ] F) (y : E' ⊗[ℂ] F') :
    inner ℂ (TensorProduct.map A LinearMap.id x) (TensorProduct.map LinearMap.id Q y) =
    inner ℂ (TensorProduct.map LinearMap.id B x) (TensorProduct.map P LinearMap.id y) := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add, inner_add_left, hx, hz]
  | tmul u v =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, inner_add_right, hy, hz]
    | tmul w r => simp only [TensorProduct.map_tmul, id_apply, TensorProduct.inner_tmul, ha, hb]

/-- The other factor may be singular, including on a zero-dimensional space. -/
theorem chiral_bijective
  {E E' F F' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
    [AddCommGroup F] [Module ℂ F] [AddCommGroup F'] [Module ℂ F']
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ E'] [FiniteDimensional ℂ F] [FiniteDimensional ℂ F']
    (h : InnerProductSpace.Core ℂ E) (k : InnerProductSpace.Core ℂ E')
    (s : InnerProductSpace.Core ℂ F) (t : InnerProductSpace.Core ℂ F')
    (A : E →ₗ[ℂ] E') (P : E' →ₗ[ℂ] E) (B : F →ₗ[ℂ] F') (Q : F' →ₗ[ℂ] F) :
    (∀ x y, k.inner (A x) y = h.inner x (P y)) →
    (∀ x y, t.inner (B x) y = s.inner x (Q y)) →
    (Function.Bijective A ∨ Function.Bijective B) →
    Function.Bijective (chiral A P B Q) := by
  intro ha hb inv
  let := h.toNormedAddCommGroup
  let := k.toNormedAddCommGroup
  let := s.toNormedAddCommGroup
  let := t.toNormedAddCommGroup
  let : InnerProductSpace ℂ E := .ofCore inferInstance
  let : InnerProductSpace ℂ E' := .ofCore inferInstance
  let : InnerProductSpace ℂ F := .ofCore inferInstance
  let : InnerProductSpace ℂ F' := .ofCore inferInstance
  refine block _ _ _ _ (mixed A P B Q ha hb) ?_
  rcases inv with ia | ib
  · exact Or.inl ⟨TensorProduct.map_bijective ia Function.bijective_id,
      TensorProduct.map_bijective (reverse_bijective h k A P ha ia) Function.bijective_id⟩
  · exact Or.inr ⟨TensorProduct.map_bijective Function.bijective_id ib,
      TensorProduct.map_bijective Function.bijective_id (reverse_bijective s t B Q hb ib)⟩

end IndexGeometry.GEO12.BottChiralBlock
