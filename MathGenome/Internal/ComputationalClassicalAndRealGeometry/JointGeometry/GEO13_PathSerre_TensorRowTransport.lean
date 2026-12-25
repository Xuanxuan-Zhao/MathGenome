import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_TensorRowTransport
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_SkeletalPages
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.MultiplicativePages (reindex)
open AdvancedHomologicalAlgebra.FiniteFiltrationConvergence
open scoped TensorProduct

universe u v

namespace JointGeometry.PathSerre

open JointGeometry.PathSerre.Specs TensorRowSpecs
open SkeletalSpecs (baseFiltration)
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open JointGeometry.FilteredPages.Specs (object)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
set_option Elab.async false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

section FiniteCoefficients

open scoped TensorProduct

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {ι κ : Type*} [Finite κ]

private def swapCoordinates :
    (κ → ι → K) ≃ₗ[K] (ι → κ → K) where
  toFun x i j := x j i
  invFun x j i := x i j
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For a finite basis of the fiber coefficient module, the tensor with scalar
cellular cochains gives all coefficient-valued cellular cochains. The cell
index type can be infinite. -/
def finiteCoefficientsEquiv (b : Module.Basis κ K V) :
    ((ι → K) ⊗[K] V) ≃ₗ[K] (ι → V) := by
  classical
  exact (TensorProduct.equivFinsuppOfBasisRight b).trans <|
    (Finsupp.linearEquivFunOnFinite K (ι → K) κ).trans <|
      swapCoordinates.trans <|
        LinearEquiv.piCongrRight fun _ =>
          ((b.repr).trans (Finsupp.linearEquivFunOnFinite K K κ)).symm

@[simp] theorem finiteCoefficientsEquiv_tmul (b : Module.Basis κ K V)
    (a : ι → K) (v : V) (i : ι) :
    finiteCoefficientsEquiv b (a ⊗ₜ[K] v) i = a i • v := by
  classical
  let e := b.repr.trans (Finsupp.linearEquivFunOnFinite K K κ)
  apply e.injective
  funext j
  unfold finiteCoefficientsEquiv
  change (e (e.symm _)) j = _
  rw [LinearEquiv.apply_symm_apply, map_smul]
  simp only [Pi.smul_apply]
  change (TensorProduct.equivFinsuppOfBasisRight b (a ⊗ₜ[K] v) j) i =
    a i * b.repr v j
  rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

variable {ι' : Type*}

/-- Every row-finite incidence matrix acts on cochains with any fixed coefficient
module by the same finite sums. -/
def incidenceMap (w : ι' → ι →₀ K) : (ι → V) →ₗ[K] (ι' → V) :=
  LinearMap.pi fun i => (w i).sum fun j c => c • LinearMap.proj j

theorem incidenceMap_apply (w : ι' → ι →₀ K) (a : ι → V) (i : ι') :
    incidenceMap w a i = (w i).sum (fun j c => c • a j) := by
  simp only [incidenceMap, LinearMap.pi_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply]

theorem finiteCoefficientsEquiv_incidence (b : Module.Basis κ K V)
    (w : ι' → ι →₀ K) (x : (ι → K) ⊗[K] V) :
    incidenceMap w (finiteCoefficientsEquiv b x) =
      finiteCoefficientsEquiv b (((incidenceMap (V := K) w).rTensor V) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v =>
    rw [LinearMap.rTensor_tmul]
    funext i
    simp only [incidenceMap, LinearMap.pi_apply, Finsupp.sum, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, finiteCoefficientsEquiv_tmul]
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul, smul_eq_mul]

end FiniteCoefficients

section TensorShortComplex

variable {K : Type v} [Field K]
variable (V : ModuleCat.{u} K)

private def tensorRight : ModuleCat.{u} K ⥤ ModuleCat.{u} K where
  obj X := ModuleCat.of K (X ⊗[K] V)
  map f := ModuleCat.ofHom (f.hom.rTensor V)
  map_id X := ModuleCat.hom_ext (LinearMap.rTensor_id V X)
  map_comp f g := by
    apply ModuleCat.hom_ext
    change (g.hom.comp f.hom).rTensor V = (g.hom.rTensor V).comp (f.hom.rTensor V)
    exact LinearMap.rTensor_comp V g.hom f.hom

private instance : (tensorRight V).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    change (f.hom + g.hom).rTensor V = f.hom.rTensor V + g.hom.rTensor V
    exact LinearMap.rTensor_add V f.hom g.hom

local instance : Module.Free K V := Module.Free.of_divisionRing K V

private instance : (tensorRight V).PreservesHomology := by
  let T := tensorRight V
  have hiff : (∀ S : ShortComplex (ModuleCat.{u} K), S.Exact → (S.map T).Exact) ↔
      T.PreservesHomology := (Functor.exact_tfae T).out 2 3
  apply hiff.mp
  intro S h
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h ⊢
  exact Module.Flat.rTensor_exact V h

private def tensorCycle (S : ShortComplex (ModuleCat.{u} K)) (a : S.cycles) (b : V) :
    (S.map (tensorRight V)).cycles :=
  (S.mapCyclesIso (tensorRight V)).inv (a ⊗ₜ[K] b)

private theorem tensorCycle_iCycles (S : ShortComplex (ModuleCat.{u} K)) (a : S.cycles)
    (b : V) :
    (S.map (tensorRight V)).iCycles (tensorCycle V S a b) = S.iCycles a ⊗ₜ[K] b := by
  have h : (S.mapCyclesIso (tensorRight V)).inv ≫ (S.map (tensorRight V)).iCycles =
      (tensorRight V).map S.iCycles := by
    rw [← S.mapCyclesIso_hom_iCycles (tensorRight V), Iso.inv_hom_id_assoc]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) _

private theorem tensorCycle_homologyπ (S : ShortComplex (ModuleCat.{u} K))
    (a : S.cycles) (b : V) :
    (S.map (tensorRight V)).homologyπ (tensorCycle V S a b) =
      (S.mapHomologyIso (tensorRight V)).inv (S.homologyπ a ⊗ₜ[K] b) := by
  let T := tensorRight V
  let h := S.leftHomologyData
  have hπ : (S.map T).homologyπ ≫ (S.mapHomologyIso T).hom =
      (S.mapCyclesIso T).hom ≫ T.map S.homologyπ := by
    rw [h.mapHomologyIso_eq T, h.mapCyclesIso_eq T]
    simp only [Iso.trans_hom, Category.assoc, ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc,
      Functor.mapIso_hom, Iso.symm_hom, ← Functor.map_comp]
    rw [← h.π_comp_homologyIso_inv, T.map_comp]
    rfl
  apply (S.mapHomologyIso T).toLinearEquiv.injective
  have hv := ConcreteCategory.congr_hom hπ (tensorCycle V S a b)
  change (S.mapHomologyIso T).hom ((S.map T).homologyπ (tensorCycle V S a b)) =
    (S.mapHomologyIso T).hom ((S.mapHomologyIso T).inv (S.homologyπ a ⊗ₜ[K] b))
  rw [Iso.inv_hom_id_apply]
  change _ = T.map S.homologyπ (a ⊗ₜ[K] b)
  simp only [ModuleCat.comp_apply] at hv
  have hi : (S.mapCyclesIso T).hom (tensorCycle V S a b) = a ⊗ₜ[K] b :=
    Iso.inv_hom_id_apply (S.mapCyclesIso T) _
  exact hv.trans (congrArg (fun x => T.map S.homologyπ x) hi)

private def transportTensorCycle (S T : ShortComplex (ModuleCat.{u} K))
    (e : S.map (tensorRight V) ≅ T) (a : S.cycles) (b : V) : T.cycles :=
  ShortComplex.cyclesMap e.hom (tensorCycle V S a b)

private theorem transportTensorCycle_iCycles (S T : ShortComplex (ModuleCat.{u} K))
    (e : S.map (tensorRight V) ≅ T) (a : S.cycles) (b : V) :
    T.iCycles (transportTensorCycle V S T e a b) = e.hom.τ₂ (S.iCycles a ⊗ₜ[K] b) := by
  rw [transportTensorCycle, ← ModuleCat.comp_apply, ShortComplex.cyclesMap_i,
    ModuleCat.comp_apply, tensorCycle_iCycles]

private theorem transportTensorCycle_homologyπ (S T : ShortComplex (ModuleCat.{u} K))
    (e : S.map (tensorRight V) ≅ T) (a : S.cycles) (b : V) :
    T.homologyπ (transportTensorCycle V S T e a b) =
      ((S.mapHomologyIso (tensorRight V)).symm ≪≫
        (ShortComplex.homologyFunctor _).mapIso e).hom (S.homologyπ a ⊗ₜ[K] b) := by
  rw [transportTensorCycle, ← ModuleCat.comp_apply, ← ShortComplex.homologyπ_naturality,
    ModuleCat.comp_apply, tensorCycle_homologyπ]
  rfl

/-- Transporting a simple tensor of cycles yields the simple tensor of their classes. -/
private theorem tensorComparedCycle_class
    (S T : ShortComplex (ModuleCat.{u} K))
    (R : S.map (tensorRight V) ≅ T) {X Y : ModuleCat.{u} K}
    (M : X ≅ S.homology) (U : Y ≅ T.homology)
    (a : S.cycles) (b : V) (x : X) (hx : S.homologyπ a = M.hom x) :
    U.inv (T.homologyπ (transportTensorCycle V S T R a b)) =
      ((tensorRight V).mapIso M ≪≫ (S.mapHomologyIso (tensorRight V)).symm ≪≫
        (ShortComplex.homologyFunctor _).mapIso R ≪≫ U.symm).hom (x ⊗ₜ[K] b) := by
  let J := (S.mapHomologyIso (tensorRight V)).symm ≪≫
    (ShortComplex.homologyFunctor _).mapIso R
  have ht := transportTensorCycle_homologyπ V S T R a b
  change U.inv (T.homologyπ (transportTensorCycle V S T R a b)) =
    U.inv (J.hom (M.hom x ⊗ₜ[K] b))
  exact congrArg (fun z => U.inv z) (ht.trans (congrArg (fun z => J.hom (z ⊗ₜ[K] b)) hx))

end TensorShortComplex


section CoordinateComparison

variable {K : Type v} [Field K] (V : ModuleCat.{u} K) {κ : Type*} [Finite κ]
variable (β : Module.Basis κ K V)
variable {I J : Type*} {X X' Y Y' : ModuleCat.{u} K}

private def coordinateIso (a : X ≃ₗ[K] (I → K)) (e : Y ≃ₗ[K] (I → V)) :
    (tensorRight V).obj X ≅ Y :=
  (TensorProduct.congr a (LinearEquiv.refl K V) ≪≫ₗ
    finiteCoefficientsEquiv β ≪≫ₗ e.symm).toModuleIso

private theorem coordinateIso_tmul (a : X ≃ₗ[K] (I → K)) (e : Y ≃ₗ[K] (I → V))
    (x : X) (b : V) (i : I) :
    e ((coordinateIso V β a e).hom (x ⊗ₜ[K] b)) i = a x i • b := by
  change e (e.symm (finiteCoefficientsEquiv β
    ((TensorProduct.congr a (LinearEquiv.refl K V)) (x ⊗ₜ[K] b)))) i = _
  rw [LinearEquiv.apply_symm_apply, TensorProduct.congr_tmul]
  exact finiteCoefficientsEquiv_tmul β _ _ _

private theorem coordinateIso_comm (a : X ≃ₗ[K] (I → K)) (a' : X' ≃ₗ[K] (J → K))
    (e : Y ≃ₗ[K] (I → V)) (e' : Y' ≃ₗ[K] (J → V))
    (f : X ⟶ X') (g : Y ⟶ Y') (w : J → I →₀ K)
    (ha : ∀ x i, a' (f x) i = incidenceMap w (a x) i)
    (he : ∀ y i, e' (g y) i = incidenceMap w (e y) i) :
    (coordinateIso V β a e).hom ≫ g = (tensorRight V).map f ≫ (coordinateIso V β a' e').hom := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  apply e'.injective
  funext i
  change e' (g ((coordinateIso V β a e).hom (x ⊗ₜ[K] y))) i =
    e' ((coordinateIso V β a' e').hom (f x ⊗ₜ[K] y)) i
  rw [he, coordinateIso_tmul, ha]
  have h : e ((coordinateIso V β a e).hom (x ⊗ₜ[K] y)) =
      finiteCoefficientsEquiv β (a x ⊗ₜ[K] y) := by
    funext j
    rw [coordinateIso_tmul, finiteCoefficientsEquiv_tmul]
  rw [h, finiteCoefficientsEquiv_incidence, LinearMap.rTensor_tmul,
    finiteCoefficientsEquiv_tmul]

end CoordinateComparison

/-- Extend the isomorphisms at natural indices to an integer-indexed row.
The negative columns on both sides are zero. -/
private def extendRowIso {M : Type*} [Category M] (X : ℤ → M) (Y : ℤ → ℤ → M)
    (q : ℕ) (I : ∀ j : ℕ, X j ≅ Y j ((j+q : ℕ) : ℤ))
    (Z : ∀ p k : ℤ, p < 0 → (X p ≅ Y p k))
    (p k : ℤ) (h : p + (q : ℤ) = k) : X p ≅ Y p k :=
  if hp : 0 ≤ p then
    let j := p.toNat
    have hj : (j : ℤ) = p := Int.toNat_of_nonneg hp
    eqToIso (congrArg X hj.symm) ≪≫ I j ≪≫
      eqToIso (congrArg₂ Y hj (by push_cast; omega))
  else Z p k (by omega)

private theorem extendRowIso_nat {M : Type*} [Category M] (X : ℤ → M) (Y : ℤ → ℤ → M)
    (q : ℕ) (I : ∀ j : ℕ, X j ≅ Y j ((j+q : ℕ) : ℤ))
    (Z : ∀ p k : ℤ, p < 0 → (X p ≅ Y p k))
    (p : ℕ) (k : ℤ) (h : (p : ℤ) + (q : ℤ) = k) :
    (extendRowIso X Y q I Z p k h).hom =
      (I p).hom ≫ eqToHom (congrArg (Y p) (by push_cast; omega :
        ((p+q : ℕ) : ℤ) = k)) := by
  unfold extendRowIso
  rw [dite_eq_left (Int.natCast_nonneg p)]
  change 𝟙 _ ≫ _ = _
  rw [Category.id_comp]
  rfl

private theorem extendRowIso_cast {M : Type*} [Category M] (X : ℤ → M) (Y : ℤ → ℤ → M)
    (q : ℕ) (I : ∀ j : ℕ, X j ≅ Y j ((j+q : ℕ) : ℤ))
    (Z : ∀ p k : ℤ, p < 0 → (X p ≅ Y p k))
    (p : ℕ) (r k : ℤ) (hr : r = p) (h : r + (q : ℤ) = k) :
    (extendRowIso X Y q I Z r k h).hom =
      eqToHom (congrArg X hr) ≫ (I p).hom ≫
        eqToHom (congrArg₂ Y hr.symm (by push_cast; omega :
          ((p+q : ℕ) : ℤ) = k)) := by
  subst r
  simpa only [eqToHom_refl, Category.id_comp] using extendRowIso_nat X Y q I Z p k h

private theorem extendRowIso_comm {M : Type*} [Category M] (X : ℤ → M) (Y : ℤ → ℤ → M)
    (q : ℕ) (I : ∀ j : ℕ, X j ≅ Y j ((j+q : ℕ) : ℤ))
    (Z : ∀ p k : ℤ, p < 0 → (X p ≅ Y p k)) (ZX : ∀ p : ℤ, p < 0 → IsZero (X p))
    (dX : ∀ p : ℤ, X p ⟶ X (p+1))
    (dY : ∀ p k : ℤ, Y p k ⟶ Y (p+1) (k+1))
    (comm : ∀ p : ℕ,
      (I p).hom ≫ dY p ((p+q : ℕ) : ℤ) ≫
        eqToHom (congrArg₂ Y (by norm_cast : (p : ℤ)+1 = ((p+1 : ℕ) : ℤ))
          (by push_cast; omega : ((p+q : ℕ) : ℤ)+1 = (((p+1)+q : ℕ) : ℤ))) =
      dX p ≫ eqToHom (congrArg X (by norm_cast : (p : ℤ)+1 = ((p+1 : ℕ) : ℤ))) ≫
        (I (p+1)).hom)
    (p k : ℤ) (h : p + (q : ℤ) = k) :
    (extendRowIso X Y q I Z p k h).hom ≫ dY p k =
      dX p ≫ (extendRowIso X Y q I Z (p+1) (k+1) (by omega)).hom := by
  by_cases hp : p < 0
  · exact (ZX p hp).eq_of_src _ _
  lift p to ℕ using (by omega)
  have h₀ : ((p+q : ℕ) : ℤ) = k := by push_cast; omega
  have hp₁ : (p : ℤ)+1 = ((p+1 : ℕ) : ℤ) := by norm_cast
  have h₁ : (((p+1)+q : ℕ) : ℤ) = k+1 := by push_cast; omega
  have transport (a b : ℤ) (hab : a = b) :
      eqToHom (congrArg (Y p) hab) ≫ dY p b =
        dY p a ≫ eqToHom (congrArg (Y ((p : ℤ)+1)) (congrArg (· + 1) hab)) := by
    subst b
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [extendRowIso_nat X Y q I Z p k h,
    extendRowIso_cast X Y q I Z (p+1) ((p : ℤ)+1) (k+1) hp₁,
    Category.assoc, transport _ _ h₀]
  have hh := congrArg (fun f => f ≫ eqToHom (congrArg₂ Y hp₁.symm h₁)) (comm p)
  simpa only [Category.assoc, eqToHom_trans] using hh


section RowTransport

variable {K : Type v} [Field K] (V : ModuleCat.{u} K)

/-- Reindex a page object along equality of its grading indices. -/
private def gradeIso (E : ℤ → ℤ → ModuleCat.{u} K) {p n r k : ℤ}
    (hp : p = r) (hn : n = k) : E p n ≅ E r k :=
  eqToIso (congrArg₂ E hp hn)

private theorem gradeIso_hom (E : ℤ → ℤ → ModuleCat.{u} K) {p n r k : ℤ}
    (hp : p = r) (hn : n = k) (x : E p n) :
    (gradeIso E hp hn).hom x = reindex E hp hn x := rfl

private theorem gradeIso_inv (E : ℤ → ℤ → ModuleCat.{u} K) {p n r k : ℤ}
    (hp : p = r) (hn : n = k) (x : E r k) :
    (gradeIso E hp hn).inv x = reindex E hp.symm hn.symm x := rfl

private def tensorHomologyIso (S T : ShortComplex (ModuleCat.{u} K))
    (R : S.map (tensorRight V) ≅ T) {X Y : ModuleCat.{u} K}
    (M : X ≅ S.homology) (N : Y ≅ T.homology) :
    (tensorRight V).obj X ≅ Y :=
  (tensorRight V).mapIso M ≪≫ (S.mapHomologyIso (tensorRight V)).symm ≪≫
    (ShortComplex.homologyFunctor _).mapIso R ≪≫ N.symm

private theorem tensorRepresentative (S T : ShortComplex (ModuleCat.{u} K))
    (R : S.map (tensorRight V) ≅ T) {X Y Y' X₁ Y₁ : ModuleCat.{u} K}
    (M : X ≅ S.homology) (L : Y ≅ Y') (N : Y' ≅ T.homology)
    (MS : X₁ ≅ S.X₂) (MT : Y₁ ≅ T.X₂) (J : (tensorRight V).obj X₁ ≅ Y₁)
    (hm : R.hom.τ₂ = ((tensorRight V).mapIso MS.symm ≪≫ J ≪≫ MT).hom)
    (z : S.cycles) (b : V) {W : Type*} (obs : Y₁ → W) (w : W)
    (hw : obs (J.hom (MS.inv (S.iCycles z) ⊗ₜ[K] b)) = w) :
    HasRepresentative T N.inv (fun t => obs (MT.inv t))
      (L.hom ((tensorHomologyIso V S T R M (L ≪≫ N)).toLinearEquiv
        (M.inv (S.homologyπ z) ⊗ₜ[K] b))) w := by
  refine ⟨transportTensorCycle V S T R z b, ?_, ?_⟩
  · have hc := tensorComparedCycle_class V S T R M (L ≪≫ N) z b _
      (M.inv_hom_id_apply _).symm
    calc
      N.inv (T.homologyπ (transportTensorCycle V S T R z b)) =
          L.hom ((L ≪≫ N).inv (T.homologyπ (transportTensorCycle V S T R z b))) :=
        (L.inv_hom_id_apply _).symm
      _ = _ := congrArg (fun t => L.hom t) hc
  · rw [transportTensorCycle_iCycles, hm]
    change obs (MT.inv (MT.hom (J.hom (MS.inv (S.iCycles z) ⊗ₜ[K] b)))) = w
    rw [Iso.hom_inv_id_apply, hw]

private theorem tensorRepresentativeWithReadings
    (S T : ShortComplex (ModuleCat.{u} K)) (R : S.map (tensorRight V) ≅ T)
    {X Y Y' X₁ Y₁ : ModuleCat.{u} K}
    (M : X ≅ S.homology) (L : Y ≅ Y') (N : Y' ≅ T.homology)
    (MS : X₁ ≅ S.X₂) (MT : Y₁ ≅ T.X₂) (J : (tensorRight V).obj X₁ ≅ Y₁)
    (hm : R.hom.τ₂ = ((tensorRight V).mapIso MS.symm ≪≫ J ≪≫ MT).hom)
    (z : S.cycles) (b : V) {W : Type*} (obs : Y₁ → W)
    (L' : Y → Y') (hL : ∀ t, L' t = L.hom t)
    (x : X) (hx : x = M.inv (S.homologyπ z))
    (obs' : T.X₂ → W) (hobs : ∀ t, obs' t = obs (MT.inv t))
    (w : W) (hw : obs (J.hom (MS.inv (S.iCycles z) ⊗ₜ[K] b)) = w) :
    HasRepresentative T N.inv obs'
      (L' ((tensorHomologyIso V S T R M (L ≪≫ N)).toLinearEquiv (x ⊗ₜ[K] b))) w := by
  subst x
  have hL' := funext hL
  have hobs' := funext hobs
  rw [hL', hobs']
  exact tensorRepresentative V S T R M L N MS MT J hm z b obs w hw

variable (X Y : ℤ → ℤ → ModuleCat.{u} K) (q : ℕ)
variable (J : ∀ p : ℕ, (tensorRight V).obj (X p p) ≅ Y p ((p + q : ℕ) : ℤ))
variable (ZX : ∀ p : ℤ, p < 0 → IsZero (X p p))
variable (ZY : ∀ p k : ℤ, p < 0 → IsZero (Y p k))
variable (dX : ∀ p : ℤ, X p p ⟶ X (p+1) (p+1))
variable (dY : ∀ p k : ℤ, Y p k ⟶ Y (p+1) (k+1))

private abbrev extendedRow (p k : ℤ) (h : p + (q : ℤ) = k) :=
  extendRowIso (fun j => (tensorRight V).obj (X j j)) Y q J
    (fun j t hj => ((tensorRight V).map_isZero (ZX j hj)).iso (ZY j t hj)) p k h

private theorem extendedRow_middle (p : ℕ) (r k : ℤ)
    (hr : (p : ℤ) = r) (hk : ((p + q : ℕ) : ℤ) = k) :
    (extendedRow V X Y q J ZX ZY r k (by push_cast at hk; omega)).hom =
      ((tensorRight V).mapIso (gradeIso X hr hr).symm ≪≫ J p ≪≫ gradeIso Y hr hk).hom := by
  have h := extendRowIso_cast (fun j => (tensorRight V).obj (X j j)) Y q J
    (fun j t hj => ((tensorRight V).map_isZero (ZX j hj)).iso (ZY j t hj))
    p r k hr.symm (by push_cast at hk; omega)
  rw [h]
  change _ = (tensorRight V).map (eqToHom (congrArg₂ X hr.symm hr.symm)) ≫ _ ≫ _
  rw [eqToHom_map]
  rfl

variable (hc : ∀ p : ℕ,
  (J p).hom ≫ dY p ((p+q : ℕ) : ℤ) ≫
    (gradeIso Y (by norm_cast : (p : ℤ)+1 = ((p+1 : ℕ) : ℤ))
      (by push_cast; omega : ((p+q : ℕ) : ℤ)+1 = (((p+1)+q : ℕ) : ℤ))).hom =
    (tensorRight V).map (dX p ≫
      (gradeIso X (by norm_cast : (p : ℤ)+1 = ((p+1 : ℕ) : ℤ))
        (by norm_cast)).hom) ≫ (J (p+1)).hom)

include hc in
private theorem extendedRow_comm (p k : ℤ) (h : p + (q : ℤ) = k) :
    (extendedRow V X Y q J ZX ZY p k h).hom ≫ dY p k =
      (tensorRight V).map (dX p) ≫
        (extendedRow V X Y q J ZX ZY (p+1) (k+1) (by omega)).hom := by
  let G := tensorRight V
  let E (j : ℤ) := G.obj (X j j)
  apply extendRowIso_comm E Y q J _ (fun p hp => G.map_isZero (ZX p hp))
    (fun j => G.map (dX j)) dY _ p k h
  intro j
  have hp : (j : ℤ) + 1 = ((j+1 : ℕ) : ℤ) := by norm_cast
  have ht : eqToHom (congrArg E hp) =
      G.map (eqToHom (congrArg₂ X hp hp)) := (eqToHom_map G _).symm
  change _ = G.map (dX j) ≫ eqToHom (congrArg E hp) ≫ _
  conv_rhs => rw [ht, ← Category.assoc, ← G.map_comp]
  simpa only [Category.assoc, gradeIso, eqToIso.hom] using hc j

private abbrev scalarRowShort (s : ℤ) (hs : dX s ≫ dX (s+1) = 0) :=
  ShortComplex.mk (dX s) (dX (s+1)) hs

private abbrev fiberRowShort (s n : ℤ) (ht : dY s n ≫ dY (s+1) (n+1) = 0) :=
  ShortComplex.mk (dY s n) (dY (s+1) (n+1)) ht

include hc in
private def comparedShort (s n : ℤ) (h : s + (q : ℤ) = n)
    (hs : dX s ≫ dX (s+1) = 0) (ht : dY s n ≫ dY (s+1) (n+1) = 0) :
    (scalarRowShort X dX s hs).map (tensorRight V) ≅ fiberRowShort Y dY s n ht :=
  ShortComplex.isoMk
    (extendedRow V X Y q J ZX ZY s n h)
    (extendedRow V X Y q J ZX ZY (s+1) (n+1) (by omega))
    (extendedRow V X Y q J ZX ZY (s+1+1) (n+1+1) (by omega))
    (extendedRow_comm V X Y q J ZX ZY dX dY hc s n h)
    (extendedRow_comm V X Y q J ZX ZY dX dY hc (s+1) (n+1) (by omega))

private def pageShortIso {K : Type v} [Field K]
    {Cₛ Cₑ : CochainComplex (ModuleCat.{u} K) ℤ}
    {Fₛ : Filtration Cₛ} {Fₑ : Filtration Cₑ}
    (A : F03Specs.PageData Fₛ) (D : F03Specs.PageData Fₑ)
    (V : ModuleCat.{u} K) (q : ℕ)
    (J : ∀ p : ℕ, (tensorRight V).obj (object A 1 p p) ≅ object D 1 p ((p+q : ℕ) : ℤ))
    (ZX : ∀ p : ℤ, p < 0 → IsZero (object A 1 p p))
    (ZY : ∀ p k : ℤ, p < 0 → IsZero (object D 1 p k))
    (hc : ∀ p : ℕ,
      (J p).hom ≫ D.differential 1 (by omega) p ((p+q : ℕ) : ℤ) ≫
        (gradeIso (object D 1) (by norm_cast : (p : ℤ)+1 = ((p+1 : ℕ) : ℤ))
          (by push_cast; omega : ((p+q : ℕ) : ℤ)+1 = (((p+1)+q : ℕ) : ℤ))).hom =
        (tensorRight V).map (A.differential 1 (by omega) p p ≫
          (gradeIso (object A 1) (by norm_cast : (p : ℤ)+1 = ((p+1 : ℕ) : ℤ))
            (by norm_cast)).hom) ≫ (J (p+1)).hom)
    (s n : ℤ) (hdeg : s + (q : ℤ) = n) :
    (PageCohomology.shortComplex Fₛ A 1 (by omega) s s).map (tensorRight V) ≅
      PageCohomology.shortComplex Fₑ D 1 (by omega) s n :=
    comparedShort V (object A 1) (object D 1) q J ZX ZY
      (fun j => A.differential 1 (by omega) j j) (D.differential 1 (by omega)) hc
      s n hdeg (A.square_zero 1 (by omega) s s) (D.square_zero 1 (by omega) s n)

private theorem pageShortIso_middle {K : Type v} [Field K]
    {Cₛ Cₑ : CochainComplex (ModuleCat.{u} K) ℤ}
    {Fₛ : Filtration Cₛ} {Fₑ : Filtration Cₑ}
    (A : F03Specs.PageData Fₛ) (D : F03Specs.PageData Fₑ)
    (V : ModuleCat.{u} K) (q : ℕ)
    (J : ∀ p : ℕ, (tensorRight V).obj (object A 1 p p) ≅ object D 1 p ((p+q : ℕ) : ℤ))
    (ZX : ∀ p : ℤ, p < 0 → IsZero (object A 1 p p))
    (ZY : ∀ p k : ℤ, p < 0 → IsZero (object D 1 p k))
    (hc : ∀ p : ℕ,
      (J p).hom ≫ D.differential 1 (by omega) p ((p+q : ℕ) : ℤ) ≫
        (gradeIso (object D 1) (by norm_cast : (p : ℤ)+1 = ((p+1 : ℕ) : ℤ))
          (by push_cast; omega : ((p+q : ℕ) : ℤ)+1 = (((p+1)+q : ℕ) : ℤ))).hom =
        (tensorRight V).map (A.differential 1 (by omega) p p ≫
          (gradeIso (object A 1) (by norm_cast : (p : ℤ)+1 = ((p+1 : ℕ) : ℤ))
            (by norm_cast)).hom) ≫ (J (p+1)).hom)
    (p : ℕ) (s n : ℤ) (hp : (p : ℤ) = s+1) (hn : ((p+q : ℕ) : ℤ) = n+1)
    (hdeg : s + (q : ℤ) = n) :
    (pageShortIso A D V q J ZX ZY hc s n hdeg).hom.τ₂ =
      ((tensorRight V).mapIso (gradeIso (object A 1) hp hp).symm ≪≫
        J p ≪≫ gradeIso (object D 1) hp hn).hom :=
  extendedRow_middle V (object A 1) (object D 1) q J ZX ZY p (s+1) (n+1) hp hn

private theorem compareFilteredRowsAt {K : Type v} [Field K]
    {Cₛ Cₑ : CochainComplex (ModuleCat.{u} K) ℤ}
    {Fₛ : Filtration Cₛ} {Fₑ : Filtration Cₑ}
    (A : F03Specs.PageData Fₛ) (D : F03Specs.PageData Fₑ)
    (C₀ : PageCohomology.Data Fₛ A) (C : PageCohomology.Data Fₑ D)
    (V : ModuleCat.{u} K) (q : ℕ) (I : ℕ → Type*)
    (a : ∀ p : ℕ, object A 1 p p ≃ₗ[K] (I p → K))
    (e : ∀ p : ℕ, object D 1 p ((p+q : ℕ) : ℤ) ≃ₗ[K] (I p → V))
    (J : ∀ p : ℕ, (tensorRight V).obj (object A 1 p p) ≅ object D 1 p ((p+q : ℕ) : ℤ))
    (hj : ∀ p x b i, e p ((J p).hom (x ⊗ₜ[K] b)) i = a p x i • b)
    (ZX : ∀ p : ℤ, p < 0 → IsZero (object A 1 p p))
    (ZY : ∀ p k : ℤ, p < 0 → IsZero (object D 1 p k))
    (hc : ∀ p : ℕ,
      (J p).hom ≫ D.differential 1 (by omega) p ((p+q : ℕ) : ℤ) ≫
        (gradeIso (object D 1) (by norm_cast : (p : ℤ)+1 = ((p+1 : ℕ) : ℤ))
          (by push_cast; omega : ((p+q : ℕ) : ℤ)+1 = (((p+1)+q : ℕ) : ℤ))).hom =
        (tensorRight V).map (A.differential 1 (by omega) p p ≫
          (gradeIso (object A 1) (by norm_cast : (p : ℤ)+1 = ((p+1 : ℕ) : ℤ))
            (by norm_cast)).hom) ≫ (J (p+1)).hom)
    (p : ℕ) (s n : ℤ) (hp : (p : ℤ) = s+1)
    (hn : ((p+q : ℕ) : ℤ) = n+1) :
    ∃ P : (object A 2 p p ⊗[K] V) ≃ₗ[K] object D 2 p ((p+q : ℕ) : ℤ),
      ∀ z₀ b, PageCycleTransported A D C₀ C V p ((p+q : ℕ) : ℤ)
        s n hp hn (a p) (e p) P z₀ b := by
  have hdeg : s + (q : ℤ) = n := by push_cast at hn; omega
  let S := PageCohomology.shortComplex Fₛ A 1 (by omega) s s
  let T := PageCohomology.shortComplex Fₑ D 1 (by omega) s n
  let R := pageShortIso A D V q J ZX ZY hc s n hdeg
  let L₀ := gradeIso (object A 2) hp hp
  let L := gradeIso (object D 2) hp hn
  let MS : object A 1 p p ≅ S.X₂ := gradeIso (object A 1) hp hp
  let MT : object D 1 p ((p + q : ℕ) : ℤ) ≅ T.X₂ := gradeIso (object D 1) hp hn
  let N₀ := C₀.nextIso 1 (by omega) s s
  let N := C.nextIso 1 (by omega) s n
  have hm : R.hom.τ₂ = ((tensorRight V).mapIso MS.symm ≪≫ J p ≪≫ MT).hom :=
    pageShortIso_middle A D V q J ZX ZY hc p s n hp hn hdeg
  refine ⟨(tensorHomologyIso V S T R (L₀ ≪≫ N₀) (L ≪≫ N)).toLinearEquiv, ?_⟩
  intro z₀ b
  unfold PageCycleTransported
  refine tensorRepresentativeWithReadings V S T R (L₀ ≪≫ N₀) L N MS MT (J p) hm z₀ b
    (e p) (reindex (object D 2) hp hn) (fun t => ?_) _ ?_ _ (fun t => ?_) _ ?_
  · exact (gradeIso_hom (object D 2) hp hn t).symm
  · exact (gradeIso_inv (object A 2) hp hp (N₀.inv (S.homologyπ z₀))).symm
  · exact congrArg (fun t => e p t) (gradeIso_inv (object D 1) hp hn t).symm
  · exact (funext (hj p (MS.inv (S.iCycles z₀)) b)).trans
      (congrArg (fun t => fun i => a p t i • b) (gradeIso_inv (object A 1) hp hp (S.iCycles z₀)))

end RowTransport

section SkeletalRows

variable {B : BasedCW.{u}}

private theorem negativePage_isZero {X : TopCat.{u}} (f : X ⟶ B.space)
    (D : F03Specs.PageData (skeletalFiltration f))
    (C : PageCohomology.Data (skeletalFiltration f) D)
    (p k : ℤ) (hp : p < 0) : IsZero (object D 1 p k) := by
  let F := skeletalFiltration f
  apply IsZero.of_iso _ (C.firstIso p k)
  have h (j : ℤ) : F.piece (p+1) j = F.piece p j :=
    (skeletalFiltration_piece_of_nonpos f _ _ (by omega)).trans
      (skeletalFiltration_piece_of_nonpos f _ _ (by omega)).symm
  have (j : ℤ) : IsIso ((F.transition p).f j) := by
    change IsIso (Subobject.ofLE _ _ (F.decreasing p j))
    exact (Subobject.isoOfEq _ _ (h j)).isIso_hom
  apply HomologicalComplex.ExactAt.isZero_homology
  apply HomologicalComplex.ExactAt.of_isZero
  exact IsZero.of_iso (isZero_zero _) (cokernel.ofEpi ((F.transition p).f k))

private abbrev Paths := EndpointFiltration B

variable (A : F03Specs.PageData (baseFiltration B))
variable (D : F03Specs.PageData (Paths (B := B)))
variable (q : ℕ)

private abbrev V := FiberCoefficient B q

variable {κ : Type*} [Finite κ] (β : Module.Basis κ F₂ (V (B := B) q))
variable (a : ∀ p : ℕ, object A 1 p p ≃ₗ[F₂] (Cell B p → F₂))
variable (e : ∀ p : ℕ, object D 1 p ((p + q : ℕ) : ℤ) ≃ₗ[F₂] (Cell B p → V (B := B) q))

private abbrev natRowIso (p : ℕ) :
    (tensorRight (V (B := B) q)).obj (object A 1 p p) ≅ object D 1 p ((p+q : ℕ) : ℤ) :=
  coordinateIso (V (B := B) q) β (a p) (e p)

private theorem natRowIso_tmul (p : ℕ) (x : object A 1 p p) (y : V (B := B) q)
    (i : Cell B p) :
    e p ((natRowIso A D q β a e p).hom (x ⊗ₜ[F₂] y)) i = a p x i • y :=
  coordinateIso_tmul (V (B := B) q) β (a p) (e p) x y i

variable (w : ∀ p : ℕ, Cell B (p+1) → Cell B p →₀ F₂)
variable (ha : ∀ (p : ℕ) (x : object A 1 p p) (i : Cell B (p+1)),
  a (p+1) (reindex (object A 1) (by norm_cast) (by norm_cast)
    (A.differential 1 (by omega) p p x)) i =
    incidenceMap (w p) (a p x) i)
variable (he : ∀ (p : ℕ) (x : object D 1 p ((p+q : ℕ) : ℤ)) (i : Cell B (p+1)),
  e (p+1) (reindex (object D 1) (by norm_cast) (by push_cast; omega)
    (D.differential 1 (by omega) p ((p+q : ℕ) : ℤ) x)) i =
    incidenceMap (w p) (e p x) i)

private abbrev scalarRowDifferential (p : ℕ) :
    object A 1 p p ⟶ object A 1 (p + 1 : ℕ) (p + 1 : ℕ) :=
  A.differential 1 (by omega) p p ≫ (gradeIso (object A 1)
    (by norm_cast : (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ)) (by norm_cast)).hom

private abbrev fiberRowDifferential (p : ℕ) :
    object D 1 p ((p + q : ℕ) : ℤ) ⟶ object D 1 (p + 1 : ℕ) (((p + 1) + q : ℕ) : ℤ) :=
  D.differential 1 (by omega) p ((p + q : ℕ) : ℤ) ≫ (gradeIso (object D 1)
    (by norm_cast : (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ))
    (by push_cast; omega : ((p + q : ℕ) : ℤ) + 1 = (((p + 1) + q : ℕ) : ℤ))).hom

include ha he in
private theorem natRowIso_comm (p : ℕ) :
    (natRowIso A D q β a e p).hom ≫ fiberRowDifferential D q p =
      (tensorRight (V (B := B) q)).map (scalarRowDifferential A p) ≫
        (natRowIso A D q β a e (p+1)).hom :=
  coordinateIso_comm (V (B := B) q) β (a p) (a (p+1)) (e p) (e (p+1))
    (scalarRowDifferential A p) (fiberRowDifferential D q p) (w p) (ha p) (he p)

variable (C₀ : PageCohomology.Data (baseFiltration B) A)
variable (C : PageCohomology.Data (Paths (B := B)) D)

set_option backward.isDefEq.respectTransparency true in
include β ha he in
private theorem skeletalTransportAt (p : ℕ) :
    ∃ P : (object A 2 p p ⊗[F₂] FiberCoefficient B q) ≃ₗ[F₂]
        object D 2 p ((p + q : ℕ) : ℤ),
      ∀ z₀ b, TransportedCycle A D q C₀ C a e p P z₀ b := by
  unfold TransportedCycle
  exact compareFilteredRowsAt A D C₀ C (FiberCoefficient B q) q (Cell B) a e
    (natRowIso A D q β a e) (natRowIso_tmul A D q β a e)
    (fun j hj => negativePage_isZero (𝟙 B.space) A C₀ j j hj)
    (negativePage_isZero (endpoint B) D C)
    (natRowIso_comm A D q β a e w ha he) p ((p : ℤ) - 1) (((p+q : ℕ) : ℤ) - 1)
    (by omega) (by omega)

end SkeletalRows

/-- Tensoring scalar first-page cycles realizes the second-page tensor class and
the pointwise coefficient formula on the same endpoint cycle. -/
theorem cycleTransport : CycleTransport.{u, v} := by
  intro B A C₀ D C q κ _ β a e w ha he
  have ha' : ∀ (p : ℕ) (x : object A 1 p p) (i : Cell B (p+1)),
      a (p+1) (reindex (object A 1) (by norm_cast) (by norm_cast)
        (A.differential 1 (by omega) p p x)) i = incidenceMap (w p) (a p x) i := by
    intro p x i
    rw [incidenceMap_apply]
    exact ha p x i
  have he' : ∀ (p : ℕ) (x : object D 1 p ((p+q : ℕ) : ℤ)) (i : Cell B (p+1)),
      e (p+1) (reindex (object D 1) (by norm_cast) (by push_cast; omega)
        (D.differential 1 (by omega) p ((p+q : ℕ) : ℤ) x)) i = incidenceMap (w p) (e p x) i := by
    intro p x i
    rw [incidenceMap_apply]
    exact he p x i
  refine ⟨fun p => ⟨(natRowIso A D q β a e p).toLinearEquiv,
    natRowIso_tmul A D q β a e p⟩, ?_⟩
  intro p
  exact skeletalTransportAt A D q β a e w ha' he' C₀ C p

end JointGeometry.PathSerre
