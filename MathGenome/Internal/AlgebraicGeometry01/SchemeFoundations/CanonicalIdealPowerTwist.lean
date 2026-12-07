import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CanonicalIdealPowerTwist
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Batteries.Tactic.OpenPrivate

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory
open scoped AlgebraicGeometry TensorProduct

universe u

namespace SchemeFoundations.CanonicalIdealPowerTwist

open LineBundles
open private associated CommModules pTensor sheafify sheafifyAdj sheafifyIso sheafifyUnit
  tensorSheafifyLeftIso tensorSheafifyRightIso tensorUnitLeft_section
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}}

local instance : MonoidalCategory X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)

private theorem sheafifyMap_section {P Q : X.PresheafOfModules} (f : P ⟶ Q)
    (U : X.Opens) (x : P.obj (op U)) :
    Scheme.Modules.Hom.app (X := X) ((sheafify X).map f) U
      ((sheafifyUnit P).app (op U) x) =
    (sheafifyUnit Q).app (op U) (f.app (op U) x) :=
  (congr($((sheafifyAdj X).unit.naturality f).app (op U) x)).symm

private theorem tensorSection_unit (M N : X.Modules) (U : X.Opens)
    (m : Γ(M, U)) (n : Γ(N, U)) :
    tensorSection M N U m n =
      (sheafifyUnit (tensorPresheaf M N)).app (op U) (m ⊗ₜ[Γ(X, U)] n) := by
  have h : tensorToSheaf M N = sheafifyUnit (tensorPresheaf M N) :=
    (sheafifyAdj X).homEquiv_id _
  exact congr($(h).app (op U) (m ⊗ₜ[Γ(X, U)] n))

/-- Symmetry interchanges the factors of a local simple tensor. -/
theorem tensorSymmetry_section (M N : X.Modules) (U : X.Opens)
    (m : Γ(M, U)) (n : Γ(N, U)) :
    (tensorSymmetry M N).hom.app U (tensorSection M N U m n) = tensorSection N M U n m := by
  rw [tensorSection_unit, tensorSection_unit]
  exact sheafifyMap_section (BraidedCategory.braiding
    (show CommModules X from M.val) (show CommModules X from N.val)).hom U _

private theorem tensorSheafifyLeftIso_section (P : X.PresheafOfModules) (M : X.Modules)
    (U : X.Opens) (p : P.obj (op U)) (m : Γ(M, U)) :
    (tensorSheafifyLeftIso P M).hom.app U
      ((sheafifyUnit (pTensor P M.val)).app (op U) (p ⊗ₜ[Γ(X, U)] m)) =
    tensorSection (associated P) M U ((sheafifyUnit P).app (op U) p) m := by
  rw [tensorSection_unit]
  exact sheafifyMap_section (MonoidalCategory.tensorHom (sheafifyUnit P) (𝟙 M.val)) U _

private theorem tensorSheafifyRightIso_section (M : X.Modules) (P : X.PresheafOfModules)
    (U : X.Opens) (m : Γ(M, U)) (p : P.obj (op U)) :
    (tensorSheafifyRightIso M P).hom.app U
      ((sheafifyUnit (pTensor M.val P)).app (op U) (m ⊗ₜ[Γ(X, U)] p)) =
    tensorSection M (associated P) U m ((sheafifyUnit P).app (op U) p) := by
  let β := BraidedCategory.braiding (show CommModules X from M.val) (show CommModules X from P)
  change (tensorSymmetry (associated P) M).hom.app U
    ((tensorSheafifyLeftIso P M).hom.app U
      ((sheafifyIso β).hom.app U
        ((sheafifyUnit (pTensor M.val P)).app (op U) (m ⊗ₜ[Γ(X, U)] p)))) = _
  have h : (sheafifyIso β).hom.app U
      ((sheafifyUnit (pTensor M.val P)).app (op U) (m ⊗ₜ[Γ(X, U)] p)) =
      (sheafifyUnit (pTensor P M.val)).app (op U) (p ⊗ₜ[Γ(X, U)] m) :=
    sheafifyMap_section β.hom U (m ⊗ₜ[Γ(X, U)] p)
  rw [h]
  rw [tensorSheafifyLeftIso_section, tensorSymmetry_section]

private theorem iso_hom_app_inv_app {M N : X.Modules} (e : M ≅ N) (U : X.Opens)
    (n : Γ(N, U)) : e.hom.app U (e.inv.app U n) = n :=
  congr($(e.inv_hom_id).app U n)

private theorem iso_inv_app_hom_app {M N : X.Modules} (e : M ≅ N) (U : X.Opens)
    (m : Γ(M, U)) : e.inv.app U (e.hom.app U m) = m :=
  iso_hom_app_inv_app e.symm U m

/-- The sheaf tensor associator rebrackets local simple tensors. -/
theorem tensorAssociator_section (M N K : X.Modules) (U : X.Opens)
    (m : Γ(M, U)) (n : Γ(N, U)) (k : Γ(K, U)) :
    (tensorAssociator M N K).hom.app U
      (tensorSection (tensor M N) K U (tensorSection M N U m n) k) =
    tensorSection M (tensor N K) U m (tensorSection N K U n k) := by
  let L := tensorSheafifyLeftIso (tensorPresheaf M N) K
  let R := tensorSheafifyRightIso M (tensorPresheaf N K)
  let α := α_ M.val N.val K.val
  let x := (sheafifyUnit (pTensor (tensorPresheaf M N) K.val)).app (op U)
    ((m ⊗ₜ[Γ(X, U)] n) ⊗ₜ[Γ(X, U)] k)
  have hl : L.hom.app U x =
      tensorSection (tensor M N) K U (tensorSection M N U m n) k := by
    rw [tensorSection_unit M N]
    exact tensorSheafifyLeftIso_section (tensorPresheaf M N) K U _ k
  rw [← hl]
  change R.hom.app U ((sheafifyIso α).hom.app U (L.inv.app U (L.hom.app U x))) = _
  rw [iso_inv_app_hom_app]
  have h : (sheafifyIso α).hom.app U x =
      (sheafifyUnit (pTensor M.val (tensorPresheaf N K))).app (op U)
        (m ⊗ₜ[Γ(X, U)] (n ⊗ₜ[Γ(X, U)] k)) :=
    sheafifyMap_section α.hom U ((m ⊗ₜ[Γ(X, U)] n) ⊗ₜ[Γ(X, U)] k)
  rw [h]
  rw [tensorSection_unit N K]
  exact tensorSheafifyRightIso_section M (tensorPresheaf N K) U m _

private theorem tensorAssociator_inv_section (M N K : X.Modules) (U : X.Opens)
    (m : Γ(M, U)) (n : Γ(N, U)) (k : Γ(K, U)) :
    (tensorAssociator M N K).inv.app U
      (tensorSection M (tensor N K) U m (tensorSection N K U n k)) =
    tensorSection (tensor M N) K U (tensorSection M N U m n) k := by
  rw [← tensorAssociator_section, iso_inv_app_hom_app]

private theorem tensorIso_section {A B C D : X.Modules} (e : A ≅ C) (f : B ≅ D)
    (U : X.Opens) (a : Γ(A, U)) (b : Γ(B, U)) :
    (tensorIso e f).hom.app U (tensorSection A B U a b) =
      tensorSection C D U (e.hom.app U a) (f.hom.app U b) :=
  tensorMap_section e.hom f.hom U a b

/-- Pair the first and third factors and the second and fourth factors. -/
private def tensorInterchange (A B C D : X.Modules) :
    tensor (tensor A B) (tensor C D) ≅ tensor (tensor A C) (tensor B D) :=
  tensorAssociator A B (tensor C D) ≪≫
    tensorIso (Iso.refl A) ((tensorAssociator B C D).symm ≪≫
      tensorIso (tensorSymmetry B C) (Iso.refl D) ≪≫ tensorAssociator C B D) ≪≫
    (tensorAssociator A C (tensor B D)).symm

private theorem tensorInterchange_section (A B C D : X.Modules) (U : X.Opens)
    (a : Γ(A, U)) (b : Γ(B, U)) (c : Γ(C, U)) (d : Γ(D, U)) :
    (tensorInterchange A B C D).hom.app U
      (tensorSection (tensor A B) (tensor C D) U
        (tensorSection A B U a b) (tensorSection C D U c d)) =
    tensorSection (tensor A C) (tensor B D) U
      (tensorSection A C U a c) (tensorSection B D U b d) := by
  simp only [tensorInterchange, Iso.trans_hom, Iso.symm_hom, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, tensorAssociator_section, tensorAssociator_inv_section,
    tensorSymmetry_section, tensorIso_section, Iso.refl_hom, Scheme.Modules.Hom.id_app,
    ConcreteCategory.id_apply]

/-- Contract two matching powers by applying the given evaluation to each pair. -/
private def powerEvaluationIso {J : X.Modules} (e : tensor (dual J) J ≅ unit X) :
    (n : ℕ) → tensor (tensorPower (dual J) n) (tensorPower J n) ≅ unit X
  | 0 => tensorUnitLeft (unit X)
  | n + 1 =>
    tensorInterchange (tensorPower (dual J) n) (dual J) (tensorPower J n) J ≪≫
      tensorIso (powerEvaluationIso e n) e ≪≫ tensorUnitLeft (unit X)

private theorem powerEvaluationIso_section {J : X.Modules} (e : tensor (dual J) J ≅ unit X)
    (power : ∀ {N : X.Modules} {U : X.Opens}, Γ(N, U) → (j : ℕ) → Γ(tensorPower N j, U))
    (zero : ∀ (N : X.Modules) (U : X.Opens) (s : Γ(N, U)), power s 0 = (1 : Γ(X, U)))
    (succ : ∀ (N : X.Modules) (U : X.Opens) (s : Γ(N, U)) (j : ℕ),
      power s (j + 1) = tensorSection (tensorPower N j) N U (power s j) s)
    (U : X.Opens) (a : Γ(J, U)) (b : Γ(dual J, U))
    (pair : e.hom.app U (tensorSection (dual J) J U b a) = (1 : Γ(X, U))) (n : ℕ) :
    (powerEvaluationIso e n).hom.app U
      (tensorSection (tensorPower (dual J) n) (tensorPower J n) U (power b n) (power a n)) =
    (1 : Γ(X, U)) := by
  induction n with
  | zero =>
    rw [zero _ _ b, zero _ _ a]
    change (tensorUnitLeft (unit X)).hom.app U
      (tensorSection (unit X) (unit X) U (1 : Γ(X, U)) (1 : Γ(X, U))) = (1 : Γ(X, U))
    rw [tensorUnitLeft_section, one_smul]
  | succ n ih =>
    rw [succ _ _ b n, succ _ _ a n]
    let P := tensorPower (dual J) n
    let Q := tensorPower J n
    change (tensorUnitLeft (unit X)).hom.app U
      ((tensorIso (powerEvaluationIso e n) e).hom.app U
        ((tensorInterchange P (dual J) Q J).hom.app U
          (tensorSection (tensor P (dual J)) (tensor Q J) U
            (tensorSection P (dual J) U (power b n) b)
            (tensorSection Q J U (power a n) a)))) = (1 : Γ(X, U))
    rw [tensorInterchange_section P (dual J) Q J U]
    rw [tensorIso_section, ih, pair, tensorUnitLeft_section, one_smul]

/-- The canonical twist cancels the ideal factor using its dual evaluation. -/
theorem compatibleTwist : CanonicalIdealPowerTwistSpecs.CompatibleTwist := by
  intro X J W M n hJ F power zero succ
  obtain ⟨ev, hEval, hIso⟩ := dualEvaluation X J hJ
  let e : tensor (dual J) J ≅ unit X := asIso ev
  let P := tensorPower (dual J) n
  let Q := tensorPower J n
  let F' : W ≅ tensor Q M := F
  let cancel : tensor W P ≅ M :=
    tensorIso F' (Iso.refl P) ≪≫ tensorSymmetry (tensor Q M) P ≪≫
      (tensorAssociator P Q M).symm ≪≫
      tensorIso (powerEvaluationIso e n) (Iso.refl M) ≪≫ tensorUnitLeft M
  refine ⟨cancel.symm, ?_⟩
  intro U a b m w ev' hEval' hPair hF
  have he : ev' = ev := (evaluation X J (unit X)).unique hEval' hEval
  have hPair' : e.hom.app U (tensorSection (dual J) J U b a) = (1 : Γ(X, U)) := by
    change ev.app U (tensorSection (dual J) J U b a) = _
    rw [← he]
    exact hPair
  have hPower := powerEvaluationIso_section e (fun {N U} ↦ @power N U) zero succ U a b hPair' n
  change F'.hom.app U w = tensorSection Q M U (power a n) m at hF
  have hc : cancel.hom.app U (tensorSection W P U w (power b n)) = m := by
    simp only [cancel, Iso.trans_hom, Iso.symm_hom, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply, tensorIso_section, Iso.refl_hom, Scheme.Modules.Hom.id_app,
      ConcreteCategory.id_apply, hF]
    rw [tensorSymmetry_section (tensor Q M) P U, tensorAssociator_inv_section P Q M U,
      tensorIso_section, hPower, tensorUnitLeft_section]
    simp only [Iso.refl_hom, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply, one_smul]
  change cancel.inv.app U m = _
  rw [← hc, iso_inv_app_hom_app]

end

end SchemeFoundations.CanonicalIdealPowerTwist
