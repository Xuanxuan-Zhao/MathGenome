import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.TwoSequenceDescent
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.Ab

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex CochainComplex.HomComplex HomologicalComplex
open Specs.Top03.TwoSequenceDescent (CohomologicallyBoundedBelow)
open scoped CategoryTheory.Pretriangulated

universe u

namespace Top03.TwoSequenceDescent

noncomputable section

private theorem cone_acyclic_iff {K L : CochainComplex Ab.{u} ℤ} (f : K ⟶ L) :
    (mappingCone f).Acyclic ↔ QuasiIso f := by
  rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic,
    ← HomologicalComplex.mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact ((HomotopyCategory.subcategoryAcyclic Ab).trW_iff_of_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)).symm

private theorem cone_cohomologicallyBoundedBelow {K L : CochainComplex Ab.{u} ℤ} (f : K ⟶ L)
    (hK : CohomologicallyBoundedBelow K) (hL : CohomologicallyBoundedBelow L) :
    CohomologicallyBoundedBelow (mappingCone f) := by
  obtain ⟨a, ha⟩ := hK
  obtain ⟨b, hb⟩ := hL
  refine ⟨min (a - 1) b, fun p hp => ?_⟩
  let Q := HomotopyCategory.quotient Ab (ComplexShape.up ℤ)
  let H := HomotopyCategory.homologyFunctor Ab (ComplexShape.up ℤ) p
  let T := (mappingCone.triangleh f).rotate
  have hT : T ∈ distTriang _ :=
    rot_of_distTriang _ (HomotopyCategory.mappingCone_triangleh_distinguished f)
  have h₁ : IsZero (H.obj T.obj₁) :=
    (hb p (by omega)).of_iso ((HomotopyCategory.homologyFunctorFactors Ab _ p).app L)
  have h₃ : IsZero (H.obj T.obj₃) := by
    change IsZero (H.obj ((Q.obj K)⟦(1 : ℤ)⟧))
    let e := ((HomotopyCategory.homologyFunctor Ab (ComplexShape.up ℤ) 0).shiftIso
      1 p (p + 1) (by omega)).app (Q.obj K)
    exact ((ha (p + 1) (by omega)).of_iso
      ((HomotopyCategory.homologyFunctorFactors Ab _ (p + 1)).app K)).of_iso e
  have hz : IsZero (H.obj (Q.obj (mappingCone f))) :=
    (H.map_distinguished_exact T hT).isZero_of_both_isZero h₁ h₃
  exact hz.of_iso ((HomotopyCategory.homologyFunctorFactors Ab _ p).app (mappingCone f)).symm

/-- The two projections and inclusions of the cone identify each term with a product. -/
private def coneCoordinates {K L : CochainComplex Ab.{u} ℤ} (f : K ⟶ L) (p : ℤ) :
    (mappingCone f).X p ≃ (K.X (p + 1) × L.X p) where
  toFun x := ((mappingCone.fst f).1.v p (p + 1) rfl x, (mappingCone.snd f).v p p (add_zero _) x)
  invFun x := (mappingCone.inl f).v (p + 1) p (by omega) x.1 + (mappingCone.inr f).f p x.2
  left_inv x := by
    simpa only [AddCommGrpCat.hom_add_apply, ConcreteCategory.comp_apply,
      ConcreteCategory.id_apply] using
      congrArg (fun h : (mappingCone f).X p ⟶ (mappingCone f).X p => h x)
        (mappingCone.id_X f p (p + 1) rfl)
  right_inv := by
    rintro ⟨x, y⟩
    simp only [map_add, ← ConcreteCategory.comp_apply, mappingCone.inl_v_fst_v,
      mappingCone.inr_f_fst_v, mappingCone.inl_v_snd_v, mappingCone.inr_f_snd_v,
      ConcreteCategory.id_apply]
    change (x + 0, 0 + y) = (x, y)
    rw [add_zero, zero_add]

private theorem coneCoordinates_zero {K L : CochainComplex Ab.{u} ℤ} (f : K ⟶ L) (p : ℤ) :
    coneCoordinates f p 0 = (0, 0) := by
  simp [coneCoordinates]

private theorem coneCoordinates_map {K L K' L' : CochainComplex Ab.{u} ℤ}
    {f : K ⟶ L} {f' : K' ⟶ L'} (a : K ⟶ K') (b : L ⟶ L') (comm : f ≫ b = a ≫ f')
    (p : ℤ) (x : (mappingCone f).X p) :
    coneCoordinates f' p ((mappingCone.map f f' a b comm).f p x) =
      (a.f (p + 1) (coneCoordinates f p x).1, b.f p (coneCoordinates f p x).2) := by
  let x' := coneCoordinates f p x
  have hx : (coneCoordinates f p).symm x' = x := (coneCoordinates f p).symm_apply_apply x
  have ha : (mappingCone.inl f).v (p + 1) p (by omega) ≫ (mappingCone.map f f' a b comm).f p =
      a.f (p + 1) ≫ (mappingCone.inl f').v (p + 1) p (by omega) := by
    simp [mappingCone.map]
  have hb : (mappingCone.inr f).f p ≫ (mappingCone.map f f' a b comm).f p =
      b.f p ≫ (mappingCone.inr f').f p := by
    simp [mappingCone.map]
  have he : (mappingCone.map f f' a b comm).f p ((coneCoordinates f p).symm x') =
      (coneCoordinates f' p).symm (a.f (p + 1) x'.1, b.f p x'.2) := by
    change (mappingCone.map f f' a b comm).f p (_ + _) = _ + _
    simp only [map_add, ← ConcreteCategory.comp_apply, ha, hb]
  rw [hx] at he
  rw [he, Equiv.apply_symm_apply]

private def coneSequence {S T : ShortComplex (CochainComplex Ab.{u} ℤ)} (m : S ⟶ T) :
    ShortComplex (CochainComplex Ab.{u} ℤ) :=
  ShortComplex.mk (mappingCone.map m.τ₁ m.τ₂ S.f T.f m.comm₁₂)
    (mappingCone.map m.τ₂ m.τ₃ S.g T.g m.comm₂₃) (by
      rw [← mappingCone.map_comp]
      apply HomologicalComplex.hom_ext
      intro p
      apply mappingCone.ext_from _ (p + 1) p rfl <;> simp [mappingCone.map, S.zero, T.zero])

private theorem coneSequence_shortExact {S T : ShortComplex (CochainComplex Ab.{u} ℤ)} (m : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) : (coneSequence m).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro p
  let R := (coneSequence m).map (eval Ab (ComplexShape.up ℤ) p)
  change R.ShortExact
  let e₁ : R.X₁ ≃ (S.X₁.X (p + 1) × T.X₁.X p) := coneCoordinates m.τ₁ p
  let e₂ : R.X₂ ≃ (S.X₂.X (p + 1) × T.X₂.X p) := coneCoordinates m.τ₂ p
  let e₃ : R.X₃ ≃ (S.X₃.X (p + 1) × T.X₃.X p) := coneCoordinates m.τ₃ p
  have hf (x : R.X₁) : e₂ (R.f x) = (S.f.f (p + 1) (e₁ x).1, T.f.f p (e₁ x).2) :=
    coneCoordinates_map S.f T.f m.comm₁₂ p x
  have hg (x : R.X₂) : e₃ (R.g x) = (S.g.f (p + 1) (e₂ x).1, T.g.f p (e₂ x).2) :=
    coneCoordinates_map S.g T.g m.comm₂₃ p x
  have hS' := (shortExact_iff_degreewise_shortExact S).mp hS (p + 1)
  have hT' := (shortExact_iff_degreewise_shortExact T).mp hT p
  refine ShortComplex.ShortExact.mk' ((R.ab_exact_iff).mpr ?_) ?_ ?_
  · intro x hx
    have hz : (S.g.f (p + 1) (e₂ x).1, T.g.f p (e₂ x).2) = (0, 0) := by
      rw [← hg, hx]
      exact coneCoordinates_zero m.τ₃ p
    obtain ⟨y₁, hy₁⟩ := (ShortComplex.ab_exact_iff _).mp hS'.exact _ (congrArg Prod.fst hz)
    obtain ⟨y₂, hy₂⟩ := (ShortComplex.ab_exact_iff _).mp hT'.exact _ (congrArg Prod.snd hz)
    refine ⟨e₁.symm (y₁, y₂), e₂.injective ?_⟩
    rw [hf, Equiv.apply_symm_apply]
    exact Prod.ext hy₁ hy₂
  · apply (AddCommGrpCat.mono_iff_injective R.f).mpr
    intro x y h
    have hc := congrArg e₂ h
    rw [hf, hf] at hc
    exact e₁.injective (Prod.ext (hS'.ab_injective_f (congrArg Prod.fst hc))
      (hT'.ab_injective_f (congrArg Prod.snd hc)))
  · apply (AddCommGrpCat.epi_iff_surjective R.g).mpr
    intro y
    obtain ⟨x₁, hx₁⟩ := hS'.ab_surjective_g (e₃ y).1
    obtain ⟨x₂, hx₂⟩ := hT'.ab_surjective_g (e₃ y).2
    refine ⟨e₂.symm (x₁, x₂), e₃.injective ?_⟩
    rw [hg, Equiv.apply_symm_apply]
    exact Prod.ext hx₁ hx₂

/-- Two short exact cochain comparison diagrams with interchanged ends determine
both outer quasi-isomorphisms from the middle quasi-isomorphism. -/
theorem twoSequenceDescent : Specs.Top03.TwoSequenceDescent.twoSequenceDescentType.{u} := by
  intro A A' B B' C D F G U iA pA' iB pB' iA' pA iB' pB w₁ w₂ w₃ w₄
    h₁ h₂ h₃ h₄ c₁ c₂ c₃ c₄ hU hA hA' hB hB'
  let m₁ : ShortComplex.mk iA pA' w₁ ⟶ ShortComplex.mk iB pB' w₂ :=
    ⟨F, U, G, c₁.symm, c₂.symm⟩
  let m₂ : ShortComplex.mk iA' pA w₃ ⟶ ShortComplex.mk iB' pB w₄ :=
    ⟨G, U, F, c₃.symm, c₄.symm⟩
  have hs₁ := coneSequence_shortExact m₁ h₁ h₂
  have hs₂ := coneSequence_shortExact m₂ h₃ h₄
  have hu (p : ℤ) : IsZero ((mappingCone U).homology p) :=
    ((cone_acyclic_iff U).mpr hU p).isZero_homology
  obtain ⟨a, ha⟩ := cone_cohomologicallyBoundedBelow F hA hB
  obtain ⟨b, hb⟩ := cone_cohomologicallyBoundedBelow G hA' hB'
  let l := min a b - 1
  have below (p : ℤ) (hp : p ≤ l) :
      IsZero ((mappingCone F).homology p) ∧ IsZero ((mappingCone G).homology p) := by
    dsimp [l] at hp
    exact ⟨ha p (by omega), hb p (by omega)⟩
  have step (p : ℤ) (hF : IsZero ((mappingCone F).homology p))
      (hG : IsZero ((mappingCone G).homology p)) :
      IsZero ((mappingCone F).homology (p + 1)) ∧ IsZero ((mappingCone G).homology (p + 1)) := by
    have hrel : (ComplexShape.up ℤ).Rel p (p + 1) := rfl
    have := hs₁.isIso_δ p (p + 1) hrel (hu p) (hu (p + 1))
    have := hs₂.isIso_δ p (p + 1) hrel (hu p) (hu (p + 1))
    exact ⟨hG.of_iso (asIso (hs₁.δ p (p + 1) hrel)).symm,
      hF.of_iso (asIso (hs₂.δ p (p + 1) hrel)).symm⟩
  have above (n : ℕ) :
      IsZero ((mappingCone F).homology (l + n)) ∧ IsZero ((mappingCone G).homology (l + n)) := by
    induction n with
    | zero => simpa using below l le_rfl
    | succ n ih => simpa only [Nat.cast_succ, ← add_assoc] using step (l + n) ih.1 ih.2
  have all (p : ℤ) : IsZero ((mappingCone F).homology p) ∧ IsZero ((mappingCone G).homology p) := by
    by_cases hp : p ≤ l
    · exact below p hp
    · have he : l + ((p - l).toNat : ℤ) = p := by omega
      simpa only [he] using above (p - l).toNat
  exact ⟨(cone_acyclic_iff F).mp (fun p => (exactAt_iff_isZero_homology _ _).mpr (all p).1),
    (cone_acyclic_iff G).mp (fun p => (exactAt_iff_isZero_homology _ _).mpr (all p).2)⟩

end

end Top03.TwoSequenceDescent
