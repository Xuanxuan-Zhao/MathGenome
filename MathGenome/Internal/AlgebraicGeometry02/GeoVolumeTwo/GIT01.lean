import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GIT01
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GitAverage
import MathGenome.Internal.RepresentationTheoryDeepening.RepTheorySurvey.Invariants.FilteredReynolds

open LinearAlgebraicGroups RationalRepresentations RepTheorySurvey.Invariants.Specs
open GeoVolumeTwo.GIT
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.GIT01
variable {k : Type u} [Field k] {H : HopfAlgebraCategory k}
  {A L : Type u} [CommRing A] [Algebra k A] [CommRing L] [Algebra k L]

theorem changeField : Specs.GeoVolumeTwo.GIT01.changeField.{u} := by
  intro k _ H V _ _ ρ K _ _
  exact Module.Flat.ker_lTensor_eq K K (invariantDifference H ρ)

variable {h : H →ₗ[k] k}

theorem exactness (a : Averaging H h) : exactInvariants H := by
  intro V W _ _ _ _ ρ σ f hf
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, rfl⟩, ?_⟩
    rw [← a.retract ρ x hx, ← a.natural ρ σ f hf]
    exact a.fixed σ _
  · rintro ⟨⟨x, rfl⟩, hy⟩
    exact ⟨_, a.fixed ρ x, (a.natural ρ σ f hf x).symm.trans (a.retract σ _ hy)⟩

theorem finiteGeneration (a : Averaging H h) : hilbert H := by
  intro A _ _ _ ρ
  obtain ⟨P, hp, he⟩ := a.reynolds ρ
  refine RepTheorySurvey.Invariants.RationalAlgebraAction.filtered_finite_generation
    ρ P hp ?_
  intro W hw _ x hx
  change (P x : A) ∈ W
  rw [he]
  exact a.stable _ _ hw _ hx

open Algebra.TensorProduct (map)
open Bialgebra (comulAlgHom counitAlgHom)

private lemma assocNat (j : A →ₐ[k] L) (t : (A ⊗[k] H) ⊗[k] H) :
    TensorProduct.assoc k L H H
      (map (map j (AlgHom.id k H)) (AlgHom.id k H) t) =
    map j (AlgHom.id k (H ⊗[k] H)) (TensorProduct.assoc k A H H t) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ a b => simp only [map_add, a, b]
  | tmul x y =>
    induction x using TensorProduct.inductionOn with
    | add _ _ a b => simp only [TensorProduct.add_tmul, map_add, a, b]
    | tmul => rfl

private lemma extend (ρ : RationalAlgebraAction H A) (M : Submonoid A)
    [Algebra A L] [IsScalarTower k A L] [IsLocalization M L]
    (δ : L →ₐ[k] L ⊗[k] H)
    (e : ∀ x, δ (algebraMap A L x) =
      map (IsScalarTower.toAlgHom k A L) (AlgHom.id k H) (ρ.coaction x)) :
    ∃ σ : RationalAlgebraAction H L, σ.coaction = δ := by
  let j := IsScalarTower.toAlgHom k A L
  let F := map j (AlgHom.id k H)
  have he (x : A) : δ (j x) = F (ρ.coaction x) := e x
  refine ⟨⟨δ, ?_, ?_⟩, rfl⟩
  · let lhs := (Algebra.TensorProduct.assoc k k k L H H).toAlgHom.comp
      ((map δ (AlgHom.id k H)).comp δ)
    let rhs := (map (AlgHom.id k L) (comulAlgHom k H)).comp δ
    suffices lhs = rhs from fun x => DFunLike.congr_fun this x
    apply IsLocalization.algHom_ext M
    apply AlgHom.ext
    intro x
    have p (t : A ⊗[k] H) : map δ (AlgHom.id k H) (F t) =
        map F (AlgHom.id k H) (ρ.coaction.toLinearMap.rTensor H t) := by
      induction t using TensorProduct.inductionOn with
      | add _ _ a b => simp only [map_add, a, b]
      | tmul x y => change δ (j x) ⊗ₜ[k] y = F (ρ.coaction x) ⊗ₜ[k] y; rw [he]
    have q (t : A ⊗[k] H) : map (AlgHom.id k L) (comulAlgHom k H) (F t) =
        map j (AlgHom.id k (H ⊗[k] H)) ((Coalgebra.comul (R := k)).lTensor A t) := by
      induction t using TensorProduct.inductionOn with
      | add _ _ a b => simp only [map_add, a, b]
      | tmul => rfl
    change TensorProduct.assoc k L H H (map δ (AlgHom.id k H) (δ (j x))) =
      map (AlgHom.id k L) (comulAlgHom k H) (δ (j x))
    rw [he, p, q, assocNat j, ρ.coassoc]
  · let lhs := (Algebra.TensorProduct.rid k k L).toAlgHom.comp
      ((map (AlgHom.id k L) (counitAlgHom k H)).comp δ)
    suffices lhs = AlgHom.id k L from fun x => DFunLike.congr_fun this x
    apply IsLocalization.algHom_ext M
    apply AlgHom.ext
    intro x
    have p (t : A ⊗[k] H) :
        TensorProduct.rid k L (map (AlgHom.id k L) (counitAlgHom k H) (F t)) =
        j (TensorProduct.rid k A ((Coalgebra.counit (R := k)).lTensor A t)) := by
      induction t using TensorProduct.inductionOn with
      | add _ _ a b => simp only [map_add, a, b]
      | tmul x y =>
        change Coalgebra.counit (R := k) y • j x = j (Coalgebra.counit (R := k) y • x)
        rw [map_smul]
    change TensorProduct.rid k L (map (AlgHom.id k L) (counitAlgHom k H) (δ (j x))) = j x
    rw [he, p, ρ.counit]

private lemma fixedUnit (ρ : RationalAlgebraAction H A) (x : rationalFixedSubalgebra ρ)
    (hx : IsUnit (x : A)) : IsUnit x := by
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  have e : ρ.coaction x = (x : A) ⊗ₜ[k] (1 : H) := sub_eq_zero.mp x.property
  have m : y ∈ rationalFixedSubalgebra ρ := by
    apply sub_eq_zero.mpr
    change ρ.coaction y = y ⊗ₜ[k] (1 : H)
    apply (hx.map ρ.coaction).mul_left_cancel
    rw [← map_mul, hy, map_one, e, Algebra.TensorProduct.tmul_mul_tmul,
      hy, one_mul, Algebra.TensorProduct.one_def]
  exact IsUnit.of_mul_eq_one (⟨y,m⟩ : rationalFixedSubalgebra ρ) (Subtype.ext hy)

theorem localization (a : Averaging H h) : localizeInvariants H := by
  intro A _ _ ρ S L _ _ _ _ _
  let B := rationalFixedSubalgebra ρ
  let M := S.map B.val.toMonoidHom
  let j := IsScalarTower.toAlgHom k A L
  let F := (map j (AlgHom.id k H)).comp ρ.coaction
  have inv (x : B) : F x = j x ⊗ₜ[k] (1 : H) := by
    have e : ρ.coaction x = (x : A) ⊗ₜ[k] (1 : H) := sub_eq_zero.mp x.property
    rw [show F x = map j (AlgHom.id k H) (ρ.coaction x) from rfl, e]
    rfl
  have units (s : M) : IsUnit (F s) := by
    obtain ⟨s, x, hx, rfl⟩ := s
    change IsUnit (F (x : A))
    rw [inv]
    exact (IsLocalization.map_units L (⟨x, x, hx, rfl⟩ : M)).map
      (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] H)
  let δ : L →ₐ[k] L ⊗[k] H := IsLocalization.liftAlgHom units
  have e (x : A) : δ (j x) = F x := IsLocalization.lift_eq
    (g := F.toRingHom) (S := L) units x
  obtain ⟨σ, hs⟩ := extend ρ M δ e
  have hf : isComoduleMap (rationalToRightComodule ρ) (rationalToRightComodule σ)
      j.toLinearMap := by
    apply LinearMap.ext
    intro x
    change F x = σ.coaction (j x)
    rw [hs, e]
  let i : B →ₐ[k] rationalFixedSubalgebra σ :=
    (j.comp B.val).codRestrict _ (by
      intro x
      apply sub_eq_zero.mpr
      change σ.coaction (j x) = j x ⊗ₜ[k] (1 : H)
      rw [hs, e, inv])
  refine ⟨σ, hf, i, fun _ => rfl, ?_⟩
  constructor
  · intro s
    exact fixedUnit σ (i s) (IsLocalization.map_units L (⟨s.val, s.val, s.property, rfl⟩ : M))
  · intro z
    obtain ⟨⟨x, s, y, hy, rfl⟩, hx⟩ := IsLocalization.surj M (z : L)
    change (z : L) * j y = j x at hx
    refine ⟨⟨⟨_, a.fixed (rationalToRightComodule ρ) x⟩, ⟨y, hy⟩⟩, Subtype.ext ?_⟩
    have n := a.natural _ _ _ hf x
    change (z : L) * j y = j (average (rationalToRightComodule ρ) h x)
    rw [hx]
    exact (a.retract _ (j x) (hx ▸ (z * i y).property :
      j x ∈ invariants H (rationalToRightComodule σ))).symm.trans n
  · intro x y eq
    obtain ⟨⟨s, b, hb, rfl⟩, he⟩ := IsLocalization.exists_of_eq (M := M)
      (show algebraMap A L (x : A) = algebraMap A L (y : A) from congrArg Subtype.val eq)
    exact ⟨⟨b, hb⟩, Subtype.ext he⟩

theorem ofAveraging (a : Averaging H h) : invariantTheorems H :=
  ⟨finiteGeneration a, exactness a, localization a⟩

theorem reynoldsHilbert : Specs.GeoVolumeTwo.GIT01.reynoldsHilbert.{u} := by
  intro k _ H red
  obtain ⟨_, a, b⟩ := GitAverage.reductive red
  refine ⟨ofAveraging a, ?_⟩
  intro K _ _
  obtain ⟨_, c, _⟩ := b K
  exact ofAveraging c

/-- Explicit fixed-vector equation after reassociating the extended coaction. -/
theorem fixedAfterExtension {V : Type u} [AddCommGroup V] [Module k V]
    (ρ : RightComodule k H V) (K : Type u) [Field K] [Algebra k K] (x : K ⊗[k] V) :
    TensorProduct.AlgebraTensorModule.distribBaseChange k K V H
      (ρ.coaction.baseChange K x) = x ⊗ₜ[K] (1 : K ⊗[k] H) ↔
    x ∈ (invariants H ρ).baseChange K := by
  let d := TensorProduct.AlgebraTensorModule.distribBaseChange k K V H
  have e (y : K ⊗[k] V) : d ((invariantDifference H ρ).baseChange K y) =
      d (ρ.coaction.baseChange K y) - y ⊗ₜ[K] (1 : K ⊗[k] H) := by
    induction y using TensorProduct.inductionOn with
    | tmul a v =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, invariantDifference,
        LinearMap.sub_apply, TensorProduct.tmul_sub, map_sub]
      rfl
    | add _ _ p q =>
      rw [map_add, map_add, p, q, map_add, map_add, TensorProduct.add_tmul]
      abel
  rw [← changeField ρ K, LinearMap.mem_ker, ← d.injective.eq_iff, map_zero, e, sub_eq_zero]
end GeoVolumeTwo.GIT01
