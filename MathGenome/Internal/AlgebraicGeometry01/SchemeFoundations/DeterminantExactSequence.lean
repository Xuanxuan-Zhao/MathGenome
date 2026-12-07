import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DeterminantExactSequence
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialSheaf
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.Topology.Sheaves.AddCommGrpCat
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.TensorProduct.Basis

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Module SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.DeterminantExactSequence
open Specs.SchemeFoundations.RelativeDifferentialSheaf (sheafifyModules)
open scoped AlgebraicGeometry TensorProduct

universe u

namespace SchemeFoundations.DeterminantExactSequence

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

section Determinants

open private topExteriorPowerBasis topExteriorPowerBasis_apply
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialSheaf

private def topWedgeCoordinate {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (b : Basis (Fin n) R M) : (⋀[R]^n M) ≃ₗ[R] R :=
  (topExteriorPowerBasis b).equivFun ≪≫ₗ LinearEquiv.funUnique (Fin 1) R R

private theorem topWedgeCoordinate_apply {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (b : Basis (Fin n) R M) (v : Fin n → M) :
    topWedgeCoordinate b (exteriorPower.ιMulti R n v) = b.det v := by
  classical
  let f := exteriorPower.alternatingMapLinearEquiv b.det
  have hf : (topWedgeCoordinate b).toLinearMap = f := by
    apply (topExteriorPowerBasis b).ext
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [topExteriorPowerBasis_apply, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      Basis.det_self]
    rw [← topExteriorPowerBasis_apply b 0]
    simp [topWedgeCoordinate, LinearEquiv.funUnique_apply]
  rw [← LinearEquiv.coe_coe, hf, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

private theorem det_prod_of_split {R A B C : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] {c d : ℕ}
    (bA : Basis (Fin c) R A) (bC : Basis (Fin d) R C)
    (α : A →ₗ[R] B) (β : B →ₗ[R] C) (e : B ≃ₗ[R] A × C)
    (heα : ∀ a, e (α a) = (a, 0)) (heβ : ∀ x, (e x).2 = β x)
    (a : Fin c → A) (b : Fin d → B) :
    (((bA.prod bC).map e.symm).reindex finSumFinEquiv).det (Fin.append (α ∘ a) b) =
      bA.det a * bC.det (β ∘ b) := by
  classical
  rw [Basis.det_reindex, Basis.det_map]
  simp only [LinearEquiv.symm_symm]
  let M : Matrix (Fin c) (Fin d) R := Matrix.of (fun i j ↦ bA.repr (e (b j)).1 i)
  have hm : (bA.prod bC).toMatrix (e ∘ Fin.append (α ∘ a) b ∘ finSumFinEquiv) =
      Matrix.fromBlocks (bA.toMatrix a) M 0 (bC.toMatrix (β ∘ b)) := by
    ext (i | i) (j | j) <;>
    simp [Basis.toMatrix_apply, Fin.append_left, Fin.append_right, heα, heβ, M,
      Matrix.fromBlocks,
      Function.comp_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply, hm, Matrix.det_fromBlocks_zero₂₁]

/-- The determinant cancellation for a split exact sequence of finite free
modules satisfies the conormal-first wedge and dual evaluation formula.
The formula holds for any lifts of the quotient vectors. -/
theorem determinant_cancel_of_split {R A B C : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] {c d : ℕ}
    (bA : Basis (Fin c) R A) (bC : Basis (Fin d) R C)
    (α : A →ₗ[R] B) (β : B →ₗ[R] C) (e : B ≃ₗ[R] A × C)
    (heα : ∀ a, e (α a) = (a, 0)) (heβ : ∀ x, (e x).2 = β x) :
    ∃ E : (⋀[R]^(c + d) B) ⊗[R] (⋀[R]^c (Module.Dual R A)) ≃ₗ[R] (⋀[R]^d C),
      ∀ (a : Fin c → A) (b : Fin d → B) (ℓ : Fin c → Module.Dual R A),
        E (exteriorPower.ιMulti R (c + d) (Fin.append (α ∘ a) b) ⊗ₜ[R]
          exteriorPower.ιMulti R c ℓ) =
        Matrix.det (Matrix.of (fun i j ↦ ℓ i (a j))) •
          exteriorPower.ιMulti R d (β ∘ b) := by
  classical
  let bB := ((bA.prod bC).map e.symm).reindex finSumFinEquiv
  let E := TensorProduct.congr (topWedgeCoordinate bB) (topWedgeCoordinate bA.dualBasis) ≪≫ₗ
    TensorProduct.lid R R ≪≫ₗ (topWedgeCoordinate bC).symm
  refine ⟨E, fun a b ℓ ↦ (topWedgeCoordinate bC).injective ?_⟩
  change topWedgeCoordinate bC ((topWedgeCoordinate bC).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  change TensorProduct.lid R R (TensorProduct.congr (topWedgeCoordinate bB)
    (topWedgeCoordinate bA.dualBasis) (exteriorPower.ιMulti R (c + d) (Fin.append (α ∘ a) b) ⊗ₜ[R]
      exteriorPower.ιMulti R c ℓ)) = _
  rw [TensorProduct.congr_tmul, TensorProduct.lid_tmul, map_smul]
  simp only [topWedgeCoordinate_apply]
  dsimp [bB]
  rw [det_prod_of_split bA bC α β e heα heβ]
  let L : Matrix (Fin c) (Fin c) R := Matrix.of (fun i j ↦ ℓ i (bA j))
  have hL : bA.dualBasis.toMatrix ℓ = L.transpose := by
    ext i j
    simp [Basis.toMatrix_apply, Basis.dualBasis_repr, Matrix.transpose_apply, L]
  have hP : L * bA.toMatrix a = Matrix.of (fun i j ↦ ℓ i (a j)) := by
    ext i j
    change (∑ k, ℓ i (bA k) * bA.repr (a j) k) = ℓ i (a j)
    calc
      _ = ℓ i (∑ k, bA.repr (a j) k • bA k) := by
        simp only [map_sum, map_smul, smul_eq_mul]
        exact Finset.sum_congr rfl (fun k _ ↦ mul_comm _ _)
      _ = _ := by rw [bA.sum_repr]
  rw [← hP, Matrix.det_mul, Basis.det_apply bA, Basis.det_apply bA.dualBasis, hL,
    Matrix.det_transpose]
  ac_rfl

end Determinants


section Sectionwise

variable {X : Scheme.{u}}

set_option maxHeartbeats 900000 in
/-- An epimorphism of module sheaves lifts each section near each point. -/
private theorem exists_local_lift {B C : X.Modules} (g : B ⟶ C) [Epi g]
    (U : X.Opens) (s : Γ(C, U)) (x : X) (hx : x ∈ U) :
    ∃ (V : X.Opens) (h : V ≤ U), x ∈ V ∧
      ∃ t : Γ(B, V), g.app V t = C.presheaf.map (homOfLE h).op s := by
  let R := X.ringCatSheaf
  let L := sheafifyModules X
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  let F : X.Modules ⥤ TopCat.Sheaf Ab X := SheafOfModules.toSheaf R
  let T : X.PresheafOfModules ⥤ TopCat.Presheaf Ab X := PresheafOfModules.toPresheaf R.obj
  let a := factorThruImage g.val
  let b := image.ι g.val
  have hab : L.map a ≫ (L.map b ≫ adj.counit.app C) = adj.counit.app B ≫ g := by
    calc
      _ = L.map (a ≫ b) ≫ adj.counit.app C := by rw [L.map_comp, Category.assoc]
      _ = L.map g.val ≫ adj.counit.app C :=
        congrArg (fun f ↦ L.map f ≫ adj.counit.app C) (image.fac g.val)
      _ = _ := adj.counit.naturality g
  have hmono : Mono (L.map b ≫ adj.counit.app C) := by
    have : Mono b := inferInstanceAs (Mono (image.ι g.val))
    infer_instance
  have hepi : Epi (L.map b ≫ adj.counit.app C) := epi_of_epi_fac hab
  have hi : IsIso (L.map b ≫ adj.counit.app C) := isIso_of_mono_of_epi _
  have hTa : Epi (T.map a) := by
    have : Epi a := inferInstanceAs (Epi (factorThruImage g.val))
    rw [NatTrans.epi_iff_epi_app]
    intro V
    exact (AddCommGrpCat.epi_iff_surjective _).2 (PresheafOfModules.surjective_of_epi a V)
  have hFa : Epi (F.map (L.map a)) := by
    change Epi ((L ⋙ F).map a)
    let e : L ⋙ F ≅ T ⋙ presheafToSheaf (Opens.grothendieckTopology X) Ab :=
      PresheafOfModules.sheafificationCompToSheaf (𝟙 R.obj)
    have h₁ : Epi ((T ⋙ presheafToSheaf (Opens.grothendieckTopology X) Ab).map a) :=
      Functor.map_epi (presheafToSheaf _ _) (T.map a)
    have h₂ : Epi ((L ⋙ F).map a ≫ e.hom.app _) := by
      rw [e.hom.naturality]
      exact epi_comp _ _
    exact (epi_comp_iff_of_isIso _ _).mp h₂
  have hFg : Epi (F.map g) := by
    have eq : F.map (L.map a) ≫ F.map (L.map b ≫ adj.counit.app C) =
        F.map (adj.counit.app B) ≫ F.map g := by
      rw [← Functor.map_comp, ← Functor.map_comp, hab]
    have : IsIso (F.map (L.map b ≫ adj.counit.app C)) := Functor.map_isIso F _
    have : Epi (F.map (adj.counit.app B) ≫ F.map g) := by
      rw [← eq]
      exact epi_comp _ _
    exact epi_of_epi (F.map (adj.counit.app B)) (F.map g)
  obtain ⟨V, hVU, ⟨t, ht⟩, hxV⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff (F.map g).hom).mp
      ((TopCat.Sheaf.isLocallySurjective_iff_epi (F.map g)).mpr hFg) U s x hx
  exact ⟨V, hVU, hxV, t, ht⟩

private abbrev sectionLinear {A B : X.Modules} (f : A ⟶ B) (U : X.Opens) :
    Γ(A, U) →ₗ[Γ(X, U)] Γ(B, U) := (f.val.app (op U)).hom

private theorem section_injective (S : ShortComplex X.Modules) (hS : S.ShortExact) (U : X.Opens) :
    Function.Injective (sectionLinear S.f U) := by
  let E := SheafOfModules.evaluation X.ringCatSheaf (op U)
  have := hS.mono_f
  exact (ModuleCat.mono_iff_injective (E.map S.f)).mp (inferInstance : Mono (E.map S.f))

private theorem section_exact (S : ShortComplex X.Modules) (hS : S.ShortExact) (U : X.Opens) :
    Function.Exact (sectionLinear S.f U) (sectionLinear S.g U) := by
  let E := SheafOfModules.evaluation X.ringCatSheaf (op U)
  let : E.PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  have : PreservesFiniteLimits E :=
    SheafOfModules.Finite.evaluationPreservesFiniteLimits X.ringCatSheaf (op U)
  have h := hS.exact.map_of_mono_of_preservesKernel E hS.mono_f
    (PreservesLimitsOfShape.preservesLimit (F := E))
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h

/-- Finite families of sections admit simultaneous lifts after shrinking. -/
private theorem exists_lift_family {B C : X.Modules} (g : B ⟶ C) [Epi g]
    {U : X.Opens} {x : X} (hx : x ∈ U) {n : ℕ} (v : Fin n → Γ(C, U)) :
    ∃ (V : X.Opens) (h : V ≤ U), x ∈ V ∧ ∃ w : Fin n → Γ(B, V),
      ∀ j, g.app V (w j) = C.presheaf.map (homOfLE h).op (v j) := by
  classical
  choose W hW hxW lift hlift using fun j ↦ exists_local_lift g U (v j) x hx
  let V := U ⊓ ⨅ j, W j
  have hxV : x ∈ V := by
    change x ∈ U ⊓ ⨅ j, W j
    exact ⟨hx, by simpa [← SetLike.mem_coe, Opens.coe_iInf] using hxW⟩
  have incl (j) : V ≤ W j := inf_le_right.trans (iInf_le _ j)
  refine ⟨V, inf_le_left, hxV, fun j ↦ B.presheaf.map (homOfLE (incl j)).op (lift j), ?_⟩
  intro j
  let i : V ⟶ W j := homOfLE (incl j)
  have eq := ConcreteCategory.congr_hom (g.mapPresheaf.naturality i.op) (lift j)
  change g.app V (B.presheaf.map i.op (lift j)) =
    C.presheaf.map i.op (g.app (W j) (lift j)) at eq
  rw [eq, hlift, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private def sectionSplit {R A B C : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hf : Function.Injective f) (hfg : Function.Exact f g)
    {d : ℕ} (q : Basis (Fin d) R C) (w : Fin d → B) (hw : ∀ i, g (w i) = q i) :
    {e : B ≃ₗ[R] A × C // f = e.symm ∘ₗ LinearMap.inl R A C ∧
      g = LinearMap.snd R A C ∘ₗ e} :=
  hfg.splitSurjectiveEquiv hf ⟨q.constr R w, q.ext (fun i ↦ by simpa using hw i)⟩

private def shrinkFrame {M : X.Modules} {U V : X.Opens} {n : ℕ}
    (b : LocalFrame M U n) (h : V ≤ U) : LocalFrame M V n where
  basis W := b.basis ((Over.map (homOfLE h)).obj W)
  map_basis i j := b.map_basis ((Over.map (homOfLE h)).map i) j

private def topBasis {M : X.Modules} {U : X.Opens} {n : ℕ}
    (b : LocalFrame M U n) : Basis (Fin n) Γ(X, U) Γ(M, U) :=
  b.basis (Over.mk (𝟙 U))

private def freeProductIso (X : Scheme.{u}) (n : ℕ) :
    (show X.Modules from SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n))) ≅
      ∏ᶜ (fun _ : ULift.{u} (Fin n) ↦ unit X) :=
  by
    let F : ULift.{u} (Fin n) → X.Modules := fun _ ↦ unit X
    letI := HasBiproduct.of_hasProduct F
    exact (biproduct.isoCoproduct F).symm ≪≫ biproduct.isoProduct F

private def productSectionIso (X : Scheme.{u}) (V : X.Opens) (n : ℕ) :
    Γ((∏ᶜ (fun _ : ULift.{u} (Fin n) ↦ unit X)), V) ≃ₗ[Γ(X, V)]
      (ULift.{u} (Fin n) → Γ(X, V)) :=
  let E := SheafOfModules.evaluation X.ringCatSheaf (op V)
  (PreservesProduct.iso E (fun _ : ULift.{u} (Fin n) ↦ unit X) ≪≫
    ModuleCat.piIsoPi (fun _ : ULift.{u} (Fin n) ↦ E.obj (unit X))).toLinearEquiv

private theorem productSectionIso_apply (X : Scheme.{u}) (V : X.Opens) (n : ℕ)
    (s : Γ((∏ᶜ (fun _ : ULift.{u} (Fin n) ↦ unit X)), V)) (j : ULift.{u} (Fin n)) :
    productSectionIso X V n s j =
      (Pi.π (fun _ : ULift.{u} (Fin n) ↦ unit X) j).app V s := by
  let E := SheafOfModules.evaluation X.ringCatSheaf (op V)
  let F : ULift.{u} (Fin n) → X.Modules := fun _ ↦ unit X
  change (ModuleCat.piIsoPi (E.obj ∘ F)).hom ((piComparison E F) s) j = _
  rw [ModuleCat.piIsoPi_hom_ker_subtype_apply]
  exact ConcreteCategory.congr_hom (piComparison_comp_π E F j) s

private def chartSectionBasis {M : X.Modules} {U : X.Opens} {n : ℕ}
    (e : M.restrict U.ι ≅ ∏ᶜ (fun _ : ULift.{u} (Fin n) ↦ unit U.toScheme))
    (V : U.toScheme.Opens) : Basis (Fin n) Γ(U.toScheme, V) Γ(M.restrict U.ι, V) :=
  ((Pi.basisFun Γ(U.toScheme, V) (ULift.{u} (Fin n))).map
    (((SheafOfModules.evaluation U.toScheme.ringCatSheaf (op V)).mapIso e).toLinearEquiv ≪≫ₗ
      productSectionIso U.toScheme V n).symm).reindex Equiv.ulift

private theorem chartSectionBasis_map {M : X.Modules} {U : X.Opens} {n : ℕ}
    (e : M.restrict U.ι ≅ ∏ᶜ (fun _ : ULift.{u} (Fin n) ↦ unit U.toScheme))
    {V W : U.toScheme.Opens} (i : V ⟶ W) (j : Fin n) :
    (M.restrict U.ι).presheaf.map i.op (chartSectionBasis e W j) =
      chartSectionBasis e V j := by
  classical
  let E (V : U.toScheme.Opens) := SheafOfModules.evaluation U.toScheme.ringCatSheaf (op V)
  let F : ULift.{u} (Fin n) → U.toScheme.Modules := fun _ ↦ unit U.toScheme
  let p (j : ULift.{u} (Fin n)) := e.hom ≫ Pi.π F j
  have hb (V : U.toScheme.Opens) (k : ULift.{u} (Fin n)) :
      (show Γ(U.toScheme, V) from (p k).app V (chartSectionBasis e V j)) =
        (if k = ULift.up j then 1 else 0) := by
    have heq : chartSectionBasis e V j =
        ((((E V).mapIso e).toLinearEquiv ≪≫ₗ productSectionIso U.toScheme V n).symm
          (Pi.basisFun Γ(U.toScheme, V) _ (ULift.up j))) := by
      exact (Basis.reindex_apply _ _ _).trans (Basis.map_apply _ _ _)
    rw [heq]
    change (Pi.π F k).app V ((E V).mapIso e |>.hom
      ((((E V).mapIso e).toLinearEquiv ≪≫ₗ productSectionIso U.toScheme V n).symm
        (Pi.basisFun Γ(U.toScheme, V) _ (ULift.up j)))) = _
    rw [← productSectionIso_apply]
    change (((E V).mapIso e).toLinearEquiv ≪≫ₗ productSectionIso U.toScheme V n)
      ((((E V).mapIso e).toLinearEquiv ≪≫ₗ productSectionIso U.toScheme V n).symm _) k = _
    rw [LinearEquiv.apply_symm_apply]
    simp [Pi.basisFun_apply, Pi.single_apply]
  apply (((E V).mapIso e).toLinearEquiv ≪≫ₗ productSectionIso U.toScheme V n).injective
  funext k
  change (productSectionIso U.toScheme V n) (e.hom.app V _) k = _
  rw [productSectionIso_apply]
  change (p k).app V ((M.restrict U.ι).presheaf.map i.op (chartSectionBasis e W j)) =
    (productSectionIso U.toScheme V n) (e.hom.app V (chartSectionBasis e V j)) k
  rw [productSectionIso_apply]
  change _ = (p k).app V (chartSectionBasis e V j)
  have h := ConcreteCategory.congr_hom ((p k).mapPresheaf.naturality i.op)
    (chartSectionBasis e W j)
  change (p k).app V ((M.restrict U.ι).presheaf.map i.op (chartSectionBasis e W j)) =
    (unit U.toScheme).presheaf.map i.op ((p k).app W (chartSectionBasis e W j)) at h
  refine h.trans ?_
  have hW : (p k).app W (chartSectionBasis e W j) =
      (if k = ULift.up j then (1 : Γ(U.toScheme, W)) else 0) := hb W k
  have hV : (p k).app V (chartSectionBasis e V j) =
      (if k = ULift.up j then (1 : Γ(U.toScheme, V)) else 0) := hb V k
  rw [hW, hV]
  change U.toScheme.presheaf.map i.op _ = _
  split_ifs <;> simp

private theorem image_preimage_subopen (U V : X.Opens) (h : V ≤ U) :
    U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr h]

private def chartImageEquiv (M : X.Modules) (U : X.Opens) (V : U.toScheme.Opens) (n : ℕ)
    (b : Basis (Fin n) Γ(U.toScheme, V) Γ(M.restrict U.ι, V)) :
    Γ(M, U.ι ''ᵁ V) ≃ₗ[Γ(X, U.ι ''ᵁ V)] (Fin n → Γ(X, U.ι ''ᵁ V)) := by
  let e := M.restrictAppIso U.ι V
  let f : Γ(M, U.ι ''ᵁ V) →ₗ[Γ(X, U.ι ''ᵁ V)] (Fin n → Γ(X, U.ι ''ᵁ V)) :=
    { toFun s := b.equivFun (e.inv s)
      map_add' s t := by rw [map_add, map_add]
      map_smul' r s := by
        have he : e.inv (r • s) = (U.ι.appIso V).hom r • e.inv s :=
          M.smul_restrictAppIso_inv_apply U.ι V r s
        rw [he, map_smul]
        simp [Scheme.Opens.ι_appIso, RingHom.id_apply]
        rfl }
  exact LinearEquiv.ofBijective f b.equivFun.bijective

private def chartImageBasis {M : X.Modules} {U : X.Opens} {n : ℕ}
    (e : M.restrict U.ι ≅ ∏ᶜ (fun _ : ULift.{u} (Fin n) ↦ unit U.toScheme))
    (V : U.toScheme.Opens) :
    Basis (Fin n) Γ(X, U.ι ''ᵁ V) Γ(M, U.ι ''ᵁ V) :=
  Basis.ofEquivFun (chartImageEquiv M U V n (chartSectionBasis e V))

private theorem chartImageBasis_apply {M : X.Modules} {U : X.Opens} {n : ℕ}
    (e : M.restrict U.ι ≅ ∏ᶜ (fun _ : ULift.{u} (Fin n) ↦ unit U.toScheme))
    (V : U.toScheme.Opens) (j : Fin n) :
    chartImageBasis e V j = (M.restrictAppIso U.ι V).hom (chartSectionBasis e V j) := by
  classical
  apply (chartImageEquiv M U V n (chartSectionBasis e V)).injective
  ext i
  have h₁ : chartImageEquiv M U V n (chartSectionBasis e V) (chartImageBasis e V j) i =
      Finsupp.single j (1 : Γ(X, U.ι ''ᵁ V)) i :=
    (Basis.ofEquivFun_repr_apply _ _ _).symm.trans
      (DFunLike.congr_fun (Basis.repr_self (chartImageBasis e V) j) i)
  exact h₁.trans (DFunLike.congr_fun (Basis.repr_self (chartSectionBasis e V) j) i).symm

private theorem chartImageBasis_map {M : X.Modules} {U : X.Opens} {n : ℕ}
    (e : M.restrict U.ι ≅ ∏ᶜ (fun _ : ULift.{u} (Fin n) ↦ unit U.toScheme))
    {V W : U.toScheme.Opens} (i : V ⟶ W) (j : Fin n) :
    M.val.map (U.ι.opensFunctor.map i).op (chartImageBasis e W j) = chartImageBasis e V j := by
  rw [chartImageBasis_apply, chartImageBasis_apply]
  change (M.restrict U.ι).presheaf.map i.op (chartSectionBasis e W j) =
    chartSectionBasis e V j
  exact chartSectionBasis_map e i j

private theorem cast_basis_map {M : X.Modules} {V W V' W' : X.Opens} {n : ℕ}
    (bV : Basis (Fin n) Γ(X, V) Γ(M, V)) (bW : Basis (Fin n) Γ(X, W) Γ(M, W))
    (hV : V = V') (hW : W = W') (i : V ⟶ W) (i' : V' ⟶ W') (j : Fin n)
    (h : M.val.map i.op (bW j) = bV j) :
    M.val.map i'.op ((hW ▸ bW : Basis (Fin n) Γ(X, W') Γ(M, W')) j) =
      (hV ▸ bV : Basis (Fin n) Γ(X, V') Γ(M, V')) j := by
  cases hV
  cases hW
  have hi : i' = i := Subsingleton.elim _ _
  rw [hi]
  exact h

private def frameOfTrivialization {M : X.Modules} {U : X.Opens} {n : ℕ}
    (e : M.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf)
      (ULift.{u} (Fin n))) : LocalFrame M U n := by
  let f := e ≪≫ freeProductIso U.toScheme n
  refine ⟨fun V ↦ (image_preimage_subopen U V.left (leOfHom V.hom)) ▸
    chartImageBasis f (U.ι ⁻¹ᵁ V.left), ?_⟩
  intro V W i j
  apply cast_basis_map
  exact chartImageBasis_map f (homOfLE (U.ι.preimage_mono (leOfHom i.left))) j

theorem quotientRank : QuotientRank := by
  intro X S hS c d hA hB hC x
  obtain ⟨UA, hxA, ⟨a⟩⟩ := hA x
  obtain ⟨UB, hxB, ⟨b⟩⟩ := hB x
  obtain ⟨UC, hxC, n, ⟨e⟩⟩ := hC x
  let q := frameOfTrivialization e
  let U := (UA ⊓ UB) ⊓ UC
  let a' := shrinkFrame a (show U ≤ UA from inf_le_left.trans inf_le_left)
  let b' := shrinkFrame b (show U ≤ UB from inf_le_left.trans inf_le_right)
  let q' := shrinkFrame q (show U ≤ UC from inf_le_right)
  have hxU : x ∈ U := ⟨⟨hxA, hxB⟩, hxC⟩
  have := hS.epi_g
  obtain ⟨V, hV, hxV, w, hw⟩ := exists_lift_family S.g hxU (topBasis q')
  let qV := shrinkFrame q' hV
  have hw' (i : Fin n) : sectionLinear S.g V (w i) = topBasis qV i := by
    exact (hw i).trans (q'.map_basis
      (Over.homMk (homOfLE hV) : Over.mk (homOfLE hV) ⟶ Over.mk (𝟙 U)) i)
  let split := sectionSplit (sectionLinear S.f V) (sectionLinear S.g V)
    (section_injective S hS V) (section_exact S hS V) (topBasis qV) w hw'
  let basisV := (((topBasis (shrinkFrame a' hV)).prod (topBasis qV)).map split.val.symm).reindex
    finSumFinEquiv
  let : Nonempty V := ⟨⟨x, hxV⟩⟩
  have hr : c + n = c + d := by
    simpa only [Fintype.card_fin] using (Module.finrank_eq_card_basis basisV).symm.trans
      (Module.finrank_eq_card_basis (topBasis (shrinkFrame b' hV)))
  have hn : n = d := Nat.add_left_cancel hr
  exact ⟨V, hxV, ⟨hn ▸ qV⟩⟩

end Sectionwise

section DualFrames

variable {X : Scheme.{u}} {M : X.Modules} {U : X.Opens} {n : ℕ}

open private homEvaluationAt homOn_ext homPresheafIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private theorem frame_repr_map (b : LocalFrame M U n) {V W : Over U} (i : V ⟶ W)
    (s : Γ(M, W.left)) (j : Fin n) :
    (b.basis V).repr (M.val.map i.left.op s) j =
      X.presheaf.map i.left.op ((b.basis W).repr s j) := by
  have eq := congrArg (M.val.map i.left.op) ((b.basis W).sum_repr s)
  simp only [map_sum] at eq
  have hm (k : Fin n) :
      M.val.map i.left.op (((b.basis W).repr s k) • (b.basis W k)) =
        X.presheaf.map i.left.op ((b.basis W).repr s k) • b.basis V k := by
    exact (M.map_smul i.left _ _).trans (congrArg (_ • ·) (b.map_basis i k))
  simp_rw [hm] at eq
  rw [← eq, map_sum, Finsupp.finsetSum_apply]
  simp [map_smul, Basis.repr_self, Finsupp.single_apply]

private def dualOn (b : LocalFrame M U n) (l : Module.Dual Γ(X, U) Γ(M, U)) :
    HomOn M (unit X) U := by
  let f (V : Over U) : Γ(M, V.left) →ₗ[Γ(X, V.left)] Γ(X, V.left) :=
    (b.basis V).constr Γ(X, V.left) (fun j ↦ X.presheaf.map V.hom.op (l (topBasis b j)))
  have hf (V : Over U) (s : Γ(M, V.left)) :
      f V s = ∑ j, (b.basis V).repr s j * X.presheaf.map V.hom.op (l (topBasis b j)) := by
    conv_lhs => rw [← (b.basis V).sum_repr s]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg ((b.basis V).repr s j * ·) ((b.basis V).constr_basis _ _ j)
  refine ⟨{ app V := AddCommGrpCat.ofHom ((f V.unop).toAddMonoidHom)
            naturality V W i := ?_ }, ?_⟩
  · apply AddCommGrpCat.ext
    intro s
    change f W.unop (M.val.map i.unop.left.op s) =
      X.presheaf.map i.unop.left.op (f V.unop s)
    rw [hf, hf, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [frame_repr_map b i.unop, map_mul, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    congr 2
  · intro V r s
    exact (f V).map_smul r s

private abbrev evaluateDual (M : X.Modules) (U : X.Opens) :=
  homEvaluationAt M (unit X) (op U)

private theorem evaluate_dualOn (b : LocalFrame M U n) (l : Module.Dual Γ(X, U) Γ(M, U)) :
    evaluateDual M U (dualOn b l) = l := by
  apply (topBasis b).ext
  intro j
  change ((topBasis b).constr Γ(X, U)
    (fun k ↦ X.presheaf.map (𝟙 U).op (l (topBasis b k)))) (topBasis b j) = _
  simp
  rfl

private theorem evaluateDual_injective (b : LocalFrame M U n) :
    Function.Injective (evaluateDual M U) := by
  intro l k eq
  apply homOn_ext
  intro V
  let lV := evaluateDual M V.left (HomOn.restrict V.hom l)
  let kV := evaluateDual M V.left (HomOn.restrict V.hom k)
  suffices h : lV = kV by
    intro s
    exact LinearMap.congr_fun h s
  apply (b.basis V).ext
  intro j
  let i : V ⟶ Over.mk (𝟙 U) := Over.homMk V.hom
  have hl := ConcreteCategory.congr_hom (l.val.naturality i.op) (topBasis b j)
  have hk := ConcreteCategory.congr_hom (k.val.naturality i.op) (topBasis b j)
  change lV (M.val.map i.left.op (topBasis b j)) =
    X.presheaf.map V.hom.op (evaluateDual M U l (topBasis b j)) at hl
  change kV (M.val.map i.left.op (topBasis b j)) =
    X.presheaf.map V.hom.op (evaluateDual M U k (topBasis b j)) at hk
  have hmap : M.val.map i.left.op (topBasis b j) = b.basis V j := b.map_basis i j
  rw [hmap] at hl hk
  exact hl.trans ((congrArg (fun f : Module.Dual Γ(X, U) Γ(M, U) ↦
    X.presheaf.map V.hom.op (f (topBasis b j))) eq).trans hk.symm)

private def homSectionIso (M N : X.Modules) (U : X.Opens) :
    (homPresheaf M N).obj (op U) ≅ (internalHom M N).val.obj (op U) :=
  (PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)).mapIso (homPresheafIso M N)

private def dualSectionsEquiv (b : LocalFrame M U n) :
    Γ(dual M, U) ≃ₗ[Γ(X, U)] Module.Dual Γ(X, U) Γ(M, U) :=
  (homSectionIso M (unit X) U).toLinearEquiv.symm ≪≫ₗ
    LinearEquiv.ofBijective (evaluateDual M U)
      ⟨evaluateDual_injective b, fun l ↦ ⟨dualOn b l, evaluate_dualOn b l⟩⟩

private theorem dualSectionsEquiv_apply (b : LocalFrame M U n) (l : HomOn M (unit X) U) :
    dualSectionsEquiv b ((homToSheaf M (unit X)).app (op U) l) = evaluateDual M U l := by
  change evaluateDual M U
    ((homSectionIso M (unit X) U).toLinearEquiv.symm
      ((homSectionIso M (unit X) U).toLinearEquiv l)) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem eval_restrict {V : X.Opens} (i : V ⟶ U) (l : HomOn M (unit X) U)
    (s : Γ(M, U)) :
    evaluateDual M V (HomOn.restrict i l) (M.val.map i.op s) =
      X.presheaf.map i.op (evaluateDual M U l s) := by
  let j : (Over.mk i : Over U) ⟶ Over.mk (𝟙 U) := Over.homMk i
  exact ConcreteCategory.congr_hom (l.val.naturality j.op) s

private theorem dualSectionsEquiv_restrict {V : X.Opens} (i : V ⟶ U)
    (b : LocalFrame M U n) (b' : LocalFrame M V n) (l : Γ(dual M, U)) (s : Γ(M, U)) :
    dualSectionsEquiv b' ((dual M).val.map i.op l) (M.val.map i.op s) =
      X.presheaf.map i.op (dualSectionsEquiv b l s) := by
  obtain ⟨l, rfl⟩ := (homSectionIso M (unit X) U).toLinearEquiv.surjective l
  have h := PresheafOfModules.naturality_apply (homToSheaf M (unit X)) i.op l
  change (homToSheaf M (unit X)).app (op V) (HomOn.restrict i l) =
    (dual M).val.map i.op ((homToSheaf M (unit X)).app (op U) l) at h
  change _ = X.presheaf.map i.op
    (dualSectionsEquiv b ((homToSheaf M (unit X)).app (op U) l) s)
  erw [← h, dualSectionsEquiv_apply, dualSectionsEquiv_apply]
  exact eval_restrict i l s

private def dualFrame (b : LocalFrame M U n) : LocalFrame (dual M) U n where
  basis V := (b.basis V).dualBasis.map (dualSectionsEquiv (shrinkFrame b (leOfHom V.hom))).symm
  map_basis {V W} i j := by
    let EV := dualSectionsEquiv (shrinkFrame b (leOfHom V.hom))
    let EW := dualSectionsEquiv (shrinkFrame b (leOfHom W.hom))
    change (dual M).val.map i.left.op (EW.symm ((b.basis W).dualBasis j)) =
      EV.symm ((b.basis V).dualBasis j)
    apply EV.injective
    rw [LinearEquiv.apply_symm_apply]
    apply (b.basis V).ext
    intro k
    rw [← b.map_basis i k]
    have h : EV ((dual M).val.map i.left.op (EW.symm ((b.basis W).dualBasis j)))
        (M.val.map i.left.op (b.basis W k)) =
      X.presheaf.map i.left.op (EW (EW.symm ((b.basis W).dualBasis j)) (b.basis W k)) :=
      dualSectionsEquiv_restrict i.left _ _ _ _
    refine h.trans ?_
    rw [LinearEquiv.apply_symm_apply, b.map_basis i k]
    classical
    have hW := (Basis.dualBasis_apply_self (b.basis W) j k)
    have hV := (Basis.dualBasis_apply_self (b.basis V) j k)
    erw [hW, hV]
    split_ifs <;> simp

end DualFrames

section DeterminantSections

open private topExteriorPowerBasis topExteriorPowerBasis_apply exteriorPowerPresheaf_map_mk
  sheafificationUnit_bijective_on_open presheafIsoOfRankOneBasis
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialSheaf

variable {X : Scheme.{u}} {U : X.Opens}

private abbrev associated (P : X.PresheafOfModules) : X.Modules := (sheafifyModules X).obj P

private abbrev associate (P : X.PresheafOfModules) : P ⟶ (associated P).val :=
  PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj) (𝟙 _)

private def rankOneUnitEquiv (P : X.PresheafOfModules)
    (B : ∀ V : Over U, Basis (Fin 1) Γ(X, V.left) (P.obj (op V.left)))
    (hB : ∀ {V W : Over U} (i : V ⟶ W), P.map i.left.op (B W 0) = B V 0) :
    P.obj (op U) ≃ₗ[Γ(X, U)] Γ(associated P, U) := by
  let P' := (PresheafOfModules.pushforward₀ (Over.forget U) X.ringCatSheaf.obj).obj P
  let e := presheafIsoOfRankOneBasis P' (fun V ↦ B V.unop) (fun i ↦ hB i.unop)
  have h : Presheaf.IsSheaf ((Opens.grothendieckTopology X).over U)
      ((Over.forget U).op ⋙ P.presheaf) :=
    (Presheaf.isSheaf_of_iso_iff ((PresheafOfModules.toPresheaf _).mapIso e)).mp
      (SheafOfModules.unit (X.ringCatSheaf.over U)).isSheaf
  exact LinearEquiv.ofBijective ((associate P).app (op U)).hom
    (sheafificationUnit_bijective_on_open P U h (Over.mk (𝟙 U)))

private def wedgeEquiv {M : X.Modules} {n : ℕ} (b : LocalFrame M U n) :
    (⋀[Γ(X, U)]^n Γ(M, U)) ≃ₗ[Γ(X, U)] Γ(exteriorPower M n, U) :=
  rankOneUnitEquiv (exteriorPowerPresheaf (R := X.presheaf) M.val n)
    (fun V ↦ topExteriorPowerBasis (b.basis V)) (by
      intro V W i
      have eq (V : Over U) :
          topExteriorPowerBasis (b.basis V) 0 =
            ModuleCat.exteriorPower.mk
              (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op V.left))
              (b.basis V) := topExteriorPowerBasis_apply _ _
      erw [eq W, eq V]
      exact (exteriorPowerPresheaf_map_mk M.val n i.left.op _).trans
        (congrArg (ModuleCat.exteriorPower.mk
          (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op V.left)))
          (funext (b.map_basis i))))

private theorem wedgeEquiv_apply {M : X.Modules} {n : ℕ} (b : LocalFrame M U n)
    (v : Fin n → Γ(M, U)) :
    wedgeEquiv b (_root_.exteriorPower.ιMulti Γ(X, U) n v) =
      exteriorProduct M n U v := rfl

private def tensorEquiv {A B : X.Modules} (a : LocalFrame A U 1) (b : LocalFrame B U 1) :
    (Γ(A, U) ⊗[Γ(X, U)] Γ(B, U)) ≃ₗ[Γ(X, U)] Γ(tensor A B, U) := by
  let e : Fin 1 × Fin 1 ≃ Fin 1 := Fintype.equivOfCardEq (by simp)
  let frames (V : Over U) : Basis (Fin 1) Γ(X, V.left)
      ((tensorPresheaf A B).obj (op V.left)) :=
    ((a.basis V).tensorProduct (b.basis V)).reindex e
  have eq (V : Over U) : frames V 0 = (a.basis V 0) ⊗ₜ[Γ(X, V.left)] (b.basis V 0) :=
    (Basis.reindex_apply _ e 0).trans <|
      (congrArg ((a.basis V).tensorProduct (b.basis V))
        (Subsingleton.elim (e.symm 0) (0, 0))).trans (Basis.tensorProduct_apply _ _ _ _)
  refine rankOneUnitEquiv (tensorPresheaf A B) frames (fun {V W} i ↦ ?_)
  erw [eq W, eq V]
  exact congrArg₂ (fun s t ↦ s ⊗ₜ[Γ(X, V.left)] t)
    (a.map_basis i 0) (b.map_basis i 0)

private theorem tensorEquiv_apply {A B : X.Modules}
    (a : LocalFrame A U 1) (b : LocalFrame B U 1) (s : Γ(A, U)) (t : Γ(B, U)) :
    tensorEquiv a b (s ⊗ₜ[Γ(X, U)] t) = tensorSection A B U s t := rfl

private theorem restrict_wedge {M : X.Modules} {V : X.Opens} (i : V ⟶ U) (n : ℕ)
    (s : Fin n → Γ(M, U)) :
    (exteriorPower M n).val.map i.op (exteriorProduct M n U s) =
      exteriorProduct M n V (fun j ↦ M.val.map i.op (s j)) := by
  let P := exteriorPowerPresheaf (R := X.presheaf) M.val n
  exact (PresheafOfModules.naturality_apply (associate P) i.op _).symm.trans
    (congrArg ((associate P).app (op V)) (exteriorPowerPresheaf_map_mk M.val n i.op s))

private theorem restrict_homToSheaf {M : X.Modules} {V : X.Opens} (i : V ⟶ U)
    (l : HomOn M (unit X) U) :
    (dual M).val.map i.op ((homToSheaf M (unit X)).app (op U) l) =
      (homToSheaf M (unit X)).app (op V) (HomOn.restrict i l) :=
  (PresheafOfModules.naturality_apply (homToSheaf M (unit X)) i.op l).symm

private abbrev determinantSource (S : ShortComplex X.Modules) (c d : ℕ) :=
  tensor (exteriorPower S.X₂ (c + d)) (exteriorPower (dual S.X₁) c)

private abbrev determinantTarget (S : ShortComplex X.Modules) (d : ℕ) :=
  exteriorPower S.X₃ d

private def determinantInput (S : ShortComplex X.Modules) (U : X.Opens) {c d : ℕ}
    (a : Fin c → Γ(S.X₁, U)) (b : Fin d → Γ(S.X₂, U)) (l : Fin c → HomOn S.X₁ (unit X) U) :
    Γ(determinantSource S c d, U) :=
  tensorSection _ _ U
    (exteriorProduct S.X₂ (c + d) U (Fin.append (fun j ↦ S.f.app U (a j)) b))
    (exteriorProduct (dual S.X₁) c U
      (fun j ↦ (homToSheaf S.X₁ (unit X)).app (op U) (l j)))

private def determinantOutput (S : ShortComplex X.Modules) (U : X.Opens) {c d : ℕ}
    (a : Fin c → Γ(S.X₁, U)) (b : Fin d → Γ(S.X₂, U)) (l : Fin c → HomOn S.X₁ (unit X) U) :
    Γ(determinantTarget S d, U) :=
  Matrix.det (show Matrix (Fin c) (Fin c) Γ(X, U) from
    Matrix.of fun r s ↦ evaluateDual S.X₁ U (l r) (a s)) •
    (show Γ(determinantTarget S d, U) from
      exteriorProduct S.X₃ d U (fun j ↦ S.g.app U (b j)))

private theorem section_naturality {A B : X.Modules} (f : A ⟶ B) {V : X.Opens}
    (i : V ⟶ U) (s : Γ(A, U)) :
    B.val.map i.op (f.app U s) = f.app V (A.val.map i.op s) :=
  (ConcreteCategory.congr_hom (f.mapPresheaf.naturality i.op) s).symm

private theorem determinantInput_restrict (S : ShortComplex X.Modules) {V : X.Opens}
    (i : V ⟶ U) {c d : ℕ} (a : Fin c → Γ(S.X₁, U)) (b : Fin d → Γ(S.X₂, U))
    (l : Fin c → HomOn S.X₁ (unit X) U) :
    (determinantSource S c d).val.map i.op (determinantInput S U a b l) =
      determinantInput S V (fun j ↦ S.X₁.val.map i.op (a j))
        (fun j ↦ S.X₂.val.map i.op (b j)) (fun j ↦ (l j).restrict i) := by
  unfold determinantInput
  have := SchemeFoundations.LineBundles.restrictSection_tensorSection
    (M := exteriorPower S.X₂ (c + d)) (N := exteriorPower (dual S.X₁) c) i
    (exteriorProduct S.X₂ (c + d) U (Fin.append (fun j ↦ S.f.app U (a j)) b))
    (exteriorProduct (dual S.X₁) c U
      (fun j ↦ (homToSheaf S.X₁ (unit X)).app (op U) (l j)))
  refine this.trans (congrArg₂ (tensorSection _ _ V) ?_ ?_)
  · refine (restrict_wedge i (c + d) (Fin.append (fun j ↦ S.f.app U (a j)) b)).trans ?_
    apply congrArg (exteriorProduct S.X₂ (c + d) V)
    funext j
    refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
    · simp only [Fin.append_left]
      exact section_naturality S.f i (a k)
    · simp only [Fin.append_right]
  · refine (restrict_wedge (M := dual S.X₁) i c
      (fun j ↦ (homToSheaf S.X₁ (unit X)).app (op U) (l j))).trans ?_
    exact congrArg (exteriorProduct (dual S.X₁) c V)
      (funext (fun j ↦ restrict_homToSheaf i (l j)))

private theorem determinantOutput_restrict (S : ShortComplex X.Modules) {V : X.Opens}
    (i : V ⟶ U) {c d : ℕ} (a : Fin c → Γ(S.X₁, U)) (b : Fin d → Γ(S.X₂, U))
    (l : Fin c → HomOn S.X₁ (unit X) U) :
    (determinantTarget S d).val.map i.op (determinantOutput S U a b l) =
      determinantOutput S V (fun j ↦ S.X₁.val.map i.op (a j))
        (fun j ↦ S.X₂.val.map i.op (b j)) (fun j ↦ (l j).restrict i) := by
  classical
  unfold determinantOutput
  rw [PresheafOfModules.map_smul, restrict_wedge]
  congr 1
  · rw [show (X.ringCatSheaf.obj.map i.op) _ = (X.presheaf.map i.op).hom _ from rfl,
      RingHom.map_det]
    congr 1
    ext r s
    exact (eval_restrict i (l r) (a s)).symm
  · congr 1
    exact funext (fun j ↦ section_naturality S.g i (b j))

private def exteriorLinearEquiv {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (n : ℕ) (e : A ≃ₗ[R] B) :
    (⋀[R]^n A) ≃ₗ[R] (⋀[R]^n B) :=
  LinearEquiv.ofLinearMap (_root_.exteriorPower.map n e.toLinearMap)
    (_root_.exteriorPower.map n e.symm.toLinearMap)
    (by rw [← _root_.exteriorPower.map_comp, LinearEquiv.comp_symm, _root_.exteriorPower.map_id])
    (by rw [← _root_.exteriorPower.map_comp, LinearEquiv.symm_comp, _root_.exteriorPower.map_id])

private structure SplitFrames (S : ShortComplex X.Modules) (c d : ℕ) (U : X.Opens) where
  a : LocalFrame S.X₁ U c
  b : LocalFrame S.X₂ U (c + d)
  q : LocalFrame S.X₃ U d
  lift : Fin d → Γ(S.X₂, U)
  map_lift (j : Fin d) : S.g.app U (lift j) = topBasis q j

private def SplitFrames.restrict {S : ShortComplex X.Modules} {c d : ℕ}
    (D : SplitFrames S c d U) {V : X.Opens} (i : V ⟶ U) : SplitFrames S c d V where
  a := shrinkFrame D.a (leOfHom i)
  b := shrinkFrame D.b (leOfHom i)
  q := shrinkFrame D.q (leOfHom i)
  lift j := S.X₂.val.map i.op (D.lift j)
  map_lift j :=
    (section_naturality S.g i (D.lift j)).symm.trans <|
      (congrArg (S.X₃.val.map i.op) (D.map_lift j)).trans
        (D.q.map_basis (Over.homMk i : Over.mk i ⟶ Over.mk (𝟙 U)) j)

private theorem exists_splitFrames (S : ShortComplex X.Modules) (hS : S.ShortExact) {c d : ℕ}
    (hA : IsLocallyFreeOfRank S.X₁ c) (hB : IsLocallyFreeOfRank S.X₂ (c + d))
    (hC : IsLocallyFreeOfRank S.X₃ d) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ Nonempty (SplitFrames S c d U) := by
  obtain ⟨UA, hxA, ⟨a⟩⟩ := hA x
  obtain ⟨UB, hxB, ⟨b⟩⟩ := hB x
  obtain ⟨UC, hxC, ⟨q⟩⟩ := hC x
  let U := (UA ⊓ UB) ⊓ UC
  let a' := shrinkFrame a (show U ≤ UA from inf_le_left.trans inf_le_left)
  let b' := shrinkFrame b (show U ≤ UB from inf_le_left.trans inf_le_right)
  let q' := shrinkFrame q (show U ≤ UC from inf_le_right)
  have hxU : x ∈ U := ⟨⟨hxA, hxB⟩, hxC⟩
  have := hS.epi_g
  obtain ⟨V, hV, hxV, w, hw⟩ := exists_lift_family S.g hxU (topBasis q')
  refine ⟨V, hxV, ⟨⟨shrinkFrame a' hV, shrinkFrame b' hV, shrinkFrame q' hV, w, ?_⟩⟩⟩
  intro j
  exact (hw j).trans (q'.map_basis
    (Over.homMk (homOfLE hV) : Over.mk (homOfLE hV) ⟶ Over.mk (𝟙 U)) j)

private def LocalCancellation {S : ShortComplex X.Modules} (c d : ℕ) (U : X.Opens) :=
  {E : Γ(determinantSource S c d, U) ≃ₗ[Γ(X, U)] Γ(determinantTarget S d, U) //
    ∀ (a : Fin c → Γ(S.X₁, U)) (b : Fin d → Γ(S.X₂, U))
      (l : Fin c → HomOn S.X₁ (unit X) U),
      E (determinantInput S U a b l) = determinantOutput S U a b l}

set_option maxHeartbeats 900000 in
private theorem hasCancellation {S : ShortComplex X.Modules} (hS : S.ShortExact) {c d : ℕ}
    (D : SplitFrames S c d U) : Nonempty (LocalCancellation (S := S) c d U) := by
  let f := sectionLinear S.f U
  let g := sectionLinear S.g U
  let e := sectionSplit f g (section_injective S hS U) (section_exact S hS U)
    (topBasis D.q) D.lift D.map_lift
  have hf (a : Γ(S.X₁, U)) : e.val (f a) = (a, 0) := by
    have h := LinearMap.congr_fun e.property.1 a
    change f a = e.val.symm (a, 0) at h
    rw [h, LinearEquiv.apply_symm_apply]
  have hg (b : Γ(S.X₂, U)) : (e.val b).2 = g b :=
    (LinearMap.congr_fun e.property.2 b).symm
  obtain ⟨E, hE⟩ := determinant_cancel_of_split
    (topBasis D.a) (topBasis D.q) f g e.val hf hg
  let dualB := dualFrame D.a
  obtain ⟨bDet, _⟩ := exteriorPower_hasDeterminantFrame _ _ _ D.b
  obtain ⟨aDet, _⟩ := exteriorPower_hasDeterminantFrame _ _ _ dualB
  let T := tensorEquiv bDet aDet
  let B := wedgeEquiv D.b
  let A := wedgeEquiv dualB
  let C := wedgeEquiv D.q
  let L := exteriorLinearEquiv c (dualSectionsEquiv D.a)
  let E' := T.symm ≪≫ₗ TensorProduct.congr B.symm (A.symm ≪≫ₗ L) ≪≫ₗ E ≪≫ₗ C
  refine ⟨⟨E', ?_⟩⟩
  intro a b l
  have hB := wedgeEquiv_apply D.b (Fin.append (f ∘ a) b)
  have hA := wedgeEquiv_apply dualB (fun j ↦ (homToSheaf S.X₁ (unit X)).app (op U) (l j))
  have hInput : determinantInput S U a b l =
      T (B (_root_.exteriorPower.ιMulti Γ(X, U) (c + d) (Fin.append (f ∘ a) b)) ⊗ₜ[Γ(X, U)]
        A (_root_.exteriorPower.ιMulti Γ(X, U) c
          (fun j ↦ (homToSheaf S.X₁ (unit X)).app (op U) (l j)))) := by
    refine (congrArg₂ (tensorSection _ _ U) hB.symm hA.symm).trans ?_
    exact (tensorEquiv_apply bDet aDet _ _).symm
  rw [hInput]
  dsimp only [E', LinearEquiv.trans_apply]
  rw [LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul]
  simp only [LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply]
  have hL : L (_root_.exteriorPower.ιMulti Γ(X, U) c
        (fun j ↦ (homToSheaf S.X₁ (unit X)).app (op U) (l j))) =
      _root_.exteriorPower.ιMulti Γ(X, U) c (fun j ↦ evaluateDual S.X₁ U (l j)) := by
    change _root_.exteriorPower.map c (dualSectionsEquiv D.a).toLinearMap _ = _
    rw [_root_.exteriorPower.map_apply_ιMulti]
    exact congrArg _ (funext (fun j ↦ dualSectionsEquiv_apply D.a (l j)))
  rw [hL]
  refine (congrArg C (hE a b (fun j ↦ evaluateDual S.X₁ U (l j)))).trans ?_
  rw [map_smul]
  exact congrArg (fun w : Γ(determinantTarget S d, U) ↦
    (Matrix.of fun r s ↦ (show Γ(X, U) from evaluateDual S.X₁ U (l r) (a s))).det • w)
    (wedgeEquiv_apply D.q (g ∘ b))

private def cancelAt {S : ShortComplex X.Modules} (hS : S.ShortExact) {c d : ℕ}
    (D : SplitFrames S c d U) : LocalCancellation (S := S) c d U :=
  Classical.choice (hasCancellation hS D)

private theorem generator_spans {S : ShortComplex X.Modules} (hS : S.ShortExact) {c d : ℕ}
    (D : SplitFrames S c d U) (s : Γ(determinantSource S c d, U)) :
    ∃ r : Γ(X, U), s = r • determinantInput S U (topBasis D.a) D.lift
      (fun j ↦ dualOn D.a ((topBasis D.a).dualBasis j)) := by
  classical
  let l (j : Fin c) := dualOn D.a ((topBasis D.a).dualBasis j)
  let E := cancelAt hS D
  let B := (topExteriorPowerBasis (topBasis D.q)).map (wedgeEquiv D.q)
  have hgen : E.val (determinantInput S U (topBasis D.a) D.lift l) = B 0 := by
    rw [E.property]
    have h : (show Matrix (Fin c) (Fin c) Γ(X, U) from
        Matrix.of (fun r s ↦ evaluateDual S.X₁ U (l r) (topBasis D.a s))) = 1 := by
      ext r s
      change evaluateDual S.X₁ U (dualOn D.a ((topBasis D.a).dualBasis r)) (topBasis D.a s) = _
      rw [evaluate_dualOn]
      exact ((topBasis D.a).dualBasis_apply_self r s).trans (by simp [Matrix.one_apply, eq_comm])
    unfold determinantOutput
    rw [h, Matrix.det_one, one_smul]
    change _ = (wedgeEquiv D.q) ((topExteriorPowerBasis (topBasis D.q)) 0)
    rw [topExteriorPowerBasis_apply, wedgeEquiv_apply]
    exact congrArg (exteriorProduct S.X₃ d U) (funext D.map_lift)
  refine ⟨B.repr (E.val s) 0, E.val.injective ?_⟩
  rw [map_smul, hgen]
  simpa only [Fin.sum_univ_one] using (B.sum_repr (E.val s)).symm

private theorem cancelAt_eq {S : ShortComplex X.Modules} (hS : S.ShortExact) {c d : ℕ}
    (D D' : SplitFrames S c d U) (s : Γ(determinantSource S c d, U)) :
    (cancelAt hS D).val s = (cancelAt hS D').val s := by
  obtain ⟨r, rfl⟩ := generator_spans hS D s
  rw [map_smul, map_smul, (cancelAt hS D).property, (cancelAt hS D').property]

private theorem cancelAt_restrict {S : ShortComplex X.Modules} (hS : S.ShortExact) {c d : ℕ}
    (D : SplitFrames S c d U) {V : X.Opens} (i : V ⟶ U)
    (s : Γ(determinantSource S c d, U)) :
    (determinantTarget S d).val.map i.op ((cancelAt hS D).val s) =
      (cancelAt hS (D.restrict i)).val ((determinantSource S c d).val.map i.op s) := by
  let a := topBasis D.a
  let l (j : Fin c) := dualOn D.a (a.dualBasis j)
  let t := determinantInput S U a D.lift l
  obtain ⟨r, hr⟩ := generator_spans hS D s
  change s = r • t at hr
  let E := (cancelAt hS D).val
  let E' := (cancelAt hS (D.restrict i)).val
  have ht : (determinantTarget S d).val.map i.op (E t) =
      E' ((determinantSource S c d).val.map i.op t) := by
    refine (congrArg ((determinantTarget S d).val.map i.op)
      ((cancelAt hS D).property a D.lift l)).trans ?_
    refine (determinantOutput_restrict S i a D.lift l).trans ?_
    exact ((congrArg E' (determinantInput_restrict S i a D.lift l)).trans
      ((cancelAt hS (D.restrict i)).property _ _ _)).symm
  subst s
  change (determinantTarget S d).presheaf.map i.op (E (r • t)) =
    E' ((determinantSource S c d).presheaf.map i.op (r • t))
  rw [E.map_smul, (determinantTarget S d).map_smul i, (determinantSource S c d).map_smul i,
    E'.map_smul]
  exact congrArg (fun z : Γ(determinantTarget S d, V) ↦ X.presheaf.map i.op r • z) ht

end DeterminantSections

section Gluing

variable {X : Scheme.{u}} {A B : X.Modules}

private abbrev res (M : X.Modules) {U V : X.Opens} (i : V ⟶ U) (s : Γ(M, U)) :
    Γ(M, V) := M.presheaf.map i.op s

private theorem res_comp (M : X.Modules) {U V W : X.Opens} (i : W ⟶ V) (j : V ⟶ U)
    (s : Γ(M, U)) : res M i (res M j s) = res M (i ≫ j) s :=
  (M.val.map_comp_apply j.op i.op s).symm

private structure CoverLinearEquiv (A B : X.Modules) where
  U : X → X.Opens
  mem (x : X) : x ∈ U x
  equiv (x : X) (V : X.Opens) (_ : V ≤ U x) : Γ(A, V) ≃ₗ[Γ(X, V)] Γ(B, V)
  natural (x : X) {V W : X.Opens} (i : V ⟶ W) (h : W ≤ U x) (s : Γ(A, W)) :
    res B i (equiv x W h s) = equiv x V ((leOfHom i).trans h) (res A i s)
  agree (x y : X) (V : X.Opens) (hx : V ≤ U x) (hy : V ≤ U y) (s : Γ(A, V)) :
    equiv x V hx s = equiv y V hy s

private abbrev coverPart (E : CoverLinearEquiv A B) (V : X.Opens) (x : X) : X.Opens :=
  V ⊓ E.U x

private theorem coverPart_covers (E : CoverLinearEquiv A B) (V : X.Opens) :
    V ≤ ⨆ x, coverPart E V x := by
  intro x hx
  exact (le_iSup (coverPart E V) x) ⟨hx, E.mem x⟩

private abbrev coverPartInclusion (E : CoverLinearEquiv A B) (V : X.Opens) (x : X) :
    coverPart E V x ⟶ V := homOfLE inf_le_left

private def patchValue (E : CoverLinearEquiv A B) (V : X.Opens) (s : Γ(A, V)) (x : X) :
    Γ(B, coverPart E V x) := E.equiv x _ inf_le_right (res A (coverPartInclusion E V x) s)

private theorem patchValue_compatible (E : CoverLinearEquiv A B) (V : X.Opens)
    (s : Γ(A, V)) : TopCat.Presheaf.IsCompatible B.presheaf (coverPart E V)
      (patchValue E V s) := by
  intro x y
  change res B (homOfLE inf_le_left) (patchValue E V s x) =
    res B (homOfLE inf_le_right) (patchValue E V s y)
  let i : coverPart E V x ⊓ coverPart E V y ⟶ coverPart E V x := homOfLE inf_le_left
  let j : coverPart E V x ⊓ coverPart E V y ⟶ coverPart E V y := homOfLE inf_le_right
  change res B i (patchValue E V s x) = res B j (patchValue E V s y)
  refine (E.natural x i inf_le_right _).trans ?_
  refine Eq.trans ?_ (E.natural y j inf_le_right _).symm
  rw [res_comp, res_comp]
  exact E.agree x y _ _ _ _

private theorem exists_gluedValue (E : CoverLinearEquiv A B) (V : X.Opens) (s : Γ(A, V)) :
    ∃ t : Γ(B, V), ∀ x, res B (coverPartInclusion E V x) t = patchValue E V s x :=
  (TopCat.Sheaf.existsUnique_gluing' ((SheafOfModules.toSheaf X.ringCatSheaf).obj B)
    (coverPart E V) V (coverPartInclusion E V) (coverPart_covers E V)
    (patchValue E V s) (patchValue_compatible E V s)).exists

private def gluedValue (E : CoverLinearEquiv A B) (V : X.Opens) (s : Γ(A, V)) : Γ(B, V) :=
  Classical.choose (exists_gluedValue E V s)

private theorem gluedValue_restrict (E : CoverLinearEquiv A B) {V W : X.Opens}
    (i : W ⟶ V) (x : X) (h : W ≤ E.U x) (s : Γ(A, V)) :
    res B i (gluedValue E V s) = E.equiv x W h (res A i s) := by
  let j : W ⟶ coverPart E V x := homOfLE (le_inf (leOfHom i) h)
  have hj : j ≫ coverPartInclusion E V x = i := Subsingleton.elim _ _
  have he : res B (coverPartInclusion E V x) (gluedValue E V s) = patchValue E V s x :=
    Classical.choose_spec (exists_gluedValue E V s) x
  have eq₁ := (res_comp B j (coverPartInclusion E V x) (gluedValue E V s)).symm
  have eq₂ := res_comp A j (coverPartInclusion E V x) s
  rw [hj] at eq₁ eq₂
  rw [eq₁, he, patchValue, E.natural, eq₂]

private theorem coverSection_ext (E : CoverLinearEquiv A B) (V : X.Opens) (s t : Γ(B, V))
    (h : ∀ x, res B (coverPartInclusion E V x) s = res B (coverPartInclusion E V x) t) :
    s = t :=
  TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf X.ringCatSheaf).obj B)
    (coverPart E V) V (coverPartInclusion E V) (coverPart_covers E V) s t h

private def gluedLinear (E : CoverLinearEquiv A B) (V : X.Opens) :
    Γ(A, V) →ₗ[Γ(X, V)] Γ(B, V) where
  toFun := gluedValue E V
  map_add' s t := by
    apply coverSection_ext E V
    intro x
    let i := coverPartInclusion E V x
    change res B i (gluedValue E V (s + t)) =
      res B i (gluedValue E V s + gluedValue E V t)
    have hB : res B i (gluedValue E V s + gluedValue E V t) =
        res B i (gluedValue E V s) + res B i (gluedValue E V t) :=
      (ConcreteCategory.hom (B.presheaf.map i.op)).map_add _ _
    have hA : res A i (s + t) = res A i s + res A i t :=
      (ConcreteCategory.hom (A.presheaf.map i.op)).map_add s t
    rw [hB, gluedValue_restrict E i x inf_le_right, gluedValue_restrict E i x inf_le_right,
      gluedValue_restrict E i x inf_le_right, hA, map_add]
  map_smul' r s := by
    apply coverSection_ext E V
    intro x
    let i := coverPartInclusion E V x
    change res B i (gluedValue E V (r • s)) =
      res B i (r • gluedValue E V s)
    have hB : res B i (r • gluedValue E V s) =
        X.presheaf.map i.op r • res B i (gluedValue E V s) :=
      B.map_smul i r _
    have hA : res A i (r • s) = X.presheaf.map i.op r • res A i s := A.map_smul i r s
    rw [gluedValue_restrict E i x inf_le_right, hB, hA,
      gluedValue_restrict E i x inf_le_right, map_smul]

private def gluedHom (E : CoverLinearEquiv A B) : A ⟶ B where
  val :=
    { app V := ModuleCat.ofHom (gluedLinear E V.unop)
      naturality := by
        intro V W i
        apply ModuleCat.hom_ext
        ext s
        change gluedValue E W.unop (res A i.unop s) = res B i.unop (gluedValue E V.unop s)
        apply coverSection_ext E
        intro x
        rw [res_comp, gluedValue_restrict E (coverPartInclusion E W.unop x) x inf_le_right,
          gluedValue_restrict E (_ ≫ i.unop) x inf_le_right, res_comp] }

open private isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private theorem isIso_gluedHom (E : CoverLinearEquiv A B) : IsIso (gluedHom E) := by
  apply isIso_of_locally_app
  intro x
  refine ⟨E.U x, E.mem x, fun V h ↦ ?_⟩
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have he (s : Γ(A, V)) : (gluedHom E).app V s = E.equiv x V h s := by
    have h' := gluedValue_restrict E (𝟙 V) x h s
    change gluedValue E V s = _
    have hid (M : X.Modules) (m : Γ(M, V)) : res M (𝟙 V) m = m := by
      change M.presheaf.map (𝟙 V).op m = m
      exact ConcreteCategory.congr_hom (M.presheaf.map_id (op V)) m
    rwa [hid B, hid A] at h'
  exact (funext he) ▸ (E.equiv x V h).bijective

end Gluing

section GlobalDeterminant

variable {X : Scheme.{u}}

/-- The determinant of the middle term cancels the dual determinant of the
submodule, with the ordered submodule-first formula on sections. -/
theorem determinantCancelShortExact : DeterminantCancelShortExact := by
  intro X S hS c d hA hB hC
  classical
  choose U hU hD using exists_splitFrames S hS hA hB hC
  let D (x : X) := Classical.choice (hD x)
  let E : CoverLinearEquiv (determinantSource S c d) (determinantTarget S d) :=
    { U := U
      mem := hU
      equiv x V h := (cancelAt hS ((D x).restrict (homOfLE h))).val
      natural := by
        intro x V W i h s
        refine (cancelAt_restrict hS ((D x).restrict (homOfLE h)) i s).trans ?_
        exact cancelAt_eq hS _ _ _
      agree := fun _ _ _ _ _ s ↦ cancelAt_eq hS _ _ s }
  let f := gluedHom E
  have : IsIso f := isIso_gluedHom E
  refine ⟨⟨asIso f, ?_⟩⟩
  intro V a b l
  change f.app V (determinantInput S V a b l) = determinantOutput S V a b l
  apply coverSection_ext E
  intro x
  let i := coverPartInclusion E V x
  change res _ i (gluedValue E V (determinantInput S V a b l)) =
    res _ i (determinantOutput S V a b l)
  refine (gluedValue_restrict E i x inf_le_right _).trans ?_
  have hi := determinantInput_restrict S i a b l
  have ho := determinantOutput_restrict S i a b l
  exact (congrArg (E.equiv x _ inf_le_right) hi).trans
    (((cancelAt hS _).property _ _ _).trans ho.symm)

end GlobalDeterminant

end

end SchemeFoundations.DeterminantExactSequence
