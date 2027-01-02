import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Signature
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.Tactic.Linarith

open Module QuadraticMap
namespace IndexGeometry.TOP08
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

theorem signature_congr (B : LinearMap.BilinForm ℝ V) (C : LinearMap.BilinForm ℝ W)
    (e : V ≃ₗ[ℝ] W) (h : ∀ x y, C (e x) (e y) = B x y) :
    signature B = signature C := by
  have he : B.toQuadraticMap.Equivalent C.toQuadraticMap := ⟨⟨e, fun x => h x x⟩⟩
  unfold signature
  rw [he.sigPos_eq, he.sigNeg_eq]

theorem signature_neg (B : LinearMap.BilinForm ℝ V) :
    signature (-B) = -signature B := by
  unfold signature
  rw [LinearMap.BilinMap.toQuadraticMap_neg, sigPos_neg, sigNeg_neg, neg_sub]

theorem signature_rank_zero (B : LinearMap.BilinForm ℝ V) (h : finrank ℝ V = 0) :
    signature B = 0 := by
  have hp := sigPos_le_finrank B.toQuadraticMap
  have hn := sigPos_le_finrank (-B.toQuadraticMap)
  rw [sigPos_neg] at hn
  unfold signature
  omega

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

theorem signature_lagrangian (B : LinearMap.BilinForm ℝ V) (hs : B.IsSymm)
    (L : Submodule ℝ V) (hl : B.orthogonal L = L) : signature B = 0 := by
  have hz (x : V) (hx : x ∈ L) : B.toQuadraticMap x = 0 := by
    have ho : x ∈ B.orthogonal L := hl.symm ▸ hx
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp ho x hx
  have hp := QuadraticForm.sigPos_add_finrank_le_of_nonpos
    (Q := B.toQuadraticMap) (V := L) (fun x hx => (hz x hx).le)
  have hn := QuadraticForm.sigPos_add_finrank_le_of_nonpos
    (Q := -B.toQuadraticMap) (V := L) (fun x hx => by simp [hz x hx])
  rw [sigPos_neg] at hn
  have hd := LinearMap.BilinForm.finrank_add_finrank_orthogonal hs.isRefl L
  rw [hl] at hd
  have hr : B.toQuadraticMap.radical ≤ L ⊓ B.orthogonal ⊤ := by
    intro x hx
    obtain ⟨hx0, hxadd⟩ := mem_radical_iff'.mp hx
    have h (y : V) : B y x = 0 := by
      have he := hxadd y
      change B x x = 0 at hx0
      change B (x + y) (x + y) = B y y at he
      simp only [map_add, LinearMap.add_apply, hx0, hs.eq x y] at he
      linarith
    constructor
    · rw [← hl]
      exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y _ => h y
    · exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y _ => h y
  have hle := Submodule.finrank_mono hr
  have ht := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := B.toQuadraticMap)
  unfold signature
  omega

private theorem dimProd (U : Submodule ℝ V) (T : Submodule ℝ W) :
    finrank ℝ (U.prod T) = finrank ℝ U + finrank ℝ T := by
  let e : U.prod T ≃ₗ[ℝ] U × T :=
    { toFun := fun x => (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
      invFun := fun x => ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, finrank_prod]

private theorem positiveProd (Q : QuadraticForm ℝ V) (R : QuadraticForm ℝ W) :
    sigPos Q + sigPos R ≤ sigPos (Q.prod R) := by
  obtain ⟨U, hu, pu⟩ := exists_finrank_eq_sigPos_and_posDef Q
  obtain ⟨T, ht, pt⟩ := exists_finrank_eq_sigPos_and_posDef R
  rw [← hu, ← ht, ← dimProd]
  apply le_sigPos_of_posDef
  intro x hx
  let a : U := ⟨x.val.1, x.property.1⟩
  let b : T := ⟨x.val.2, x.property.2⟩
  change 0 < Q.restrict U a + R.restrict T b
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      exact hx (Subtype.ext (Prod.ext (congrArg Subtype.val ha) (congrArg Subtype.val hb)))
    exact add_pos_of_nonneg_of_pos (pu.nonneg a) (pt b hb)
  · exact add_pos_of_pos_of_nonneg (pu a ha) (pt.nonneg b)

private theorem inertiaProd (Q : QuadraticForm ℝ V) (R : QuadraticForm ℝ W) :
    sigPos (Q.prod R) = sigPos Q + sigPos R ∧
    sigNeg (Q.prod R) = sigNeg Q + sigNeg R := by
  have hp := positiveProd Q R
  have hn := positiveProd (-Q) (-R)
  have he : (-Q).prod (-R) = -(Q.prod R) := by
    ext x
    simp [prod_apply, add_comm]
  rw [he, sigPos_neg, sigPos_neg, sigPos_neg] at hn
  have hr : Q.radical.prod R.radical ≤ (Q.prod R).radical := by
    intro x hx
    obtain ⟨ha, hb⟩ := hx
    obtain ⟨h₁, h₂⟩ := mem_radical_iff'.mp ha
    obtain ⟨h₃, h₄⟩ := mem_radical_iff'.mp hb
    rw [mem_radical_iff']
    simp [prod_apply, h₁, h₂, h₃, h₄]
  have hd := Submodule.finrank_mono hr
  rw [dimProd] at hd
  have hq := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  have hs := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := R)
  have ht := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q.prod R)
  rw [finrank_prod] at ht
  omega

theorem signature_orthogonalSum (B : LinearMap.BilinForm ℝ V) (C : LinearMap.BilinForm ℝ W) :
    signature (orthogonalSum B C) = signature B + signature C := by
  have he : (orthogonalSum B C).toQuadraticMap = B.toQuadraticMap.prod C.toQuadraticMap := by
    ext x
    rfl
  obtain ⟨hp, hn⟩ := inertiaProd B.toQuadraticMap C.toQuadraticMap
  unfold signature
  rw [he, hp, hn]
  omega

end IndexGeometry.TOP08
