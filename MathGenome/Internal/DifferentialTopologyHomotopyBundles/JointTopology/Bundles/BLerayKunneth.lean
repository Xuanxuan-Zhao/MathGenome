import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLerayKunneth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFiniteModel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.EZ
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCup
import Mathlib.LinearAlgebra.Contraction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory CategoryTheory.Limits HomologicalComplex P202.Cellular
open P202Specs.SingularChains P202Specs.AlexanderWhitney P202Specs.CupProduct
open P202Specs.CohomologyPairs
open scoped TensorProduct
namespace JointTopology.BLerayKunneth
open BFiniteModel
universe u w
variable (R : Type u) [CommRing R] (X : TopCat.{w})

/-- Coefficient extension on the free singular simplex basis. -/
def extendChains : base R (complex ℤ ℤ X) ≅ complex R R X := by
  classical
  refine Hom.isoOfComponents (fun n =>
    (TensorProduct.finsuppScalarRight ℤ R R (Simplex X n)).toModuleIso) ?_
  intro i j h
  change j+1 = i at h
  subst i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change boundary R R X j (TensorProduct.finsuppScalarRight ℤ R R _ z) =
    TensorProduct.finsuppScalarRight ℤ R R _ ((boundary ℤ ℤ X j).baseChange R z)
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul r y =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | single s t =>
      have hs (n : ℕ) (x : Simplex X n) (a : ℤ) :
          TensorProduct.finsuppScalarRight ℤ R R _ (r ⊗ₜ[ℤ] Finsupp.single x a) =
          Finsupp.single x (a • r) := by
        rw [TensorProduct.finsuppScalarRight_apply_tmul, Finsupp.sum_single_index]
        simp
      simp only [hs, LinearMap.baseChange_tmul, P202.SingularChains.boundary_single,
        TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_zsmul]

abbrev natCo := co R (complex R R X)

def component (n : ℕ) : (natCo R X).X n ≅ (ordinaryCochains R R X).X (n : ℤ) :=
  (ordinaryCochainsEquiv R R X n).symm.toModuleIso

lemma component_comm (n : ℕ) :
    (natCo R X).d n (n+1) ≫ (component R X (n+1)).hom =
      (component R X n).hom ≫ (ordinaryCochains R R X).d (n : ℤ) ((n+1 : ℕ) : ℤ) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (ordinaryCochainsEquiv R R X (n+1)).symm (delta R X n a) =
    (ordinaryCochains R R X).d _ _ ((ordinaryCochainsEquiv R R X n).symm a)
  apply (ordinaryCochainsEquiv R R X (n+1)).injective
  rw [LinearEquiv.apply_symm_apply, P202.CupProduct.ordinaryCochainsEquiv_d,
    LinearEquiv.apply_symm_apply]

lemma previous (n : ℕ) :
    ∃ f : (natCo R X).X (n-1) ⟶ (ordinaryCochains R R X).X ((n : ℤ)-1),
    Epi f ∧ (natCo R X).d (n-1) n ≫ (component R X n).hom =
      f ≫ (ordinaryCochains R R X).d ((n : ℤ)-1) (n : ℤ) := by
  cases n with
  | zero =>
    refine ⟨0, ((P202.CohomologyPairs.negative R R).1 X _ (by simp)).1.epi _, ?_⟩
    rw [zero_comp, (natCo R X).shape _ _ (by simp), zero_comp]
  | succ n =>
    rw [Nat.succ_sub_one, show ((n+1 : ℕ) : ℤ)-1 = n by omega]
    exact ⟨(component R X n).hom, inferInstance, component_comm R X n⟩

/-- Compare the natural and integer degree conventions, preserving representatives. -/
lemma natComparison (n : ℕ) :
    ∃ e : (natCo R X).homology n ≅ (ordinaryCochains R R X).homology (n : ℤ),
    ∀ z : (natCo R X).cycles n, ∃ a : (ordinaryCochains R R X).cycles (n : ℤ),
    cocycleValue R X n a = (natCo R X).iCycles n z ∧
      e.hom ((natCo R X).homologyπ n z) = (ordinaryCochains R R X).homologyπ (n : ℤ) a := by
  let K := natCo R X
  let L := ordinaryCochains R R X
  obtain ⟨f,hf,h⟩ := previous R X n
  let g : K.sc' (n-1) n (n+1) ⟶ L.sc' ((n : ℤ)-1) (n : ℤ) ((n+1 : ℕ) : ℤ) :=
    ShortComplex.homMk f (component R X n).hom (component R X (n+1)).hom h.symm
      (component_comm R X n).symm
  have : Epi g.τ₁ := hf
  have : IsIso g.τ₂ := inferInstanceAs (IsIso (component R X n).hom)
  have : Mono g.τ₃ := inferInstanceAs (Mono (component R X (n+1)).hom)
  have := ShortComplex.quasiIso_of_epi_of_isIso_of_mono g
  have h₁ : (ComplexShape.up ℕ).prev n = n-1 := by cases n <;> simp
  have h₂ : (ComplexShape.up ℕ).next n = n+1 := by simp
  have h₃ : (ComplexShape.up ℤ).prev (n : ℤ) = (n : ℤ)-1 := by simp
  have h₄ : (ComplexShape.up ℤ).next (n : ℤ) = ((n+1 : ℕ) : ℤ) := by simp
  let t := (K.cyclesIsoSc' _ _ _ h₁ h₂).hom ≫ ShortComplex.cyclesMap g ≫
    (L.cyclesIsoSc' _ _ _ h₃ h₄).inv
  let e := K.homologyIsoSc' _ _ _ h₁ h₂ ≪≫ asIso (ShortComplex.homologyMap g) ≪≫
    (L.homologyIsoSc' _ _ _ h₃ h₄).symm
  have ht : t ≫ L.iCycles (n : ℤ) = K.iCycles n ≫ (component R X n).hom := by
    simp only [t, Category.assoc, cyclesIsoSc'_inv_iCycles, ShortComplex.cyclesMap_i,
      cyclesIsoSc'_hom_iCycles_assoc]
    rfl
  have he : K.homologyπ n ≫ e.hom = t ≫ L.homologyπ (n : ℤ) := by
    simp only [e,t,Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
      π_homologyIsoSc'_hom_assoc, ShortComplex.homologyπ_naturality_assoc,
      π_homologyIsoSc'_inv]
  refine ⟨e, fun z => ⟨t z, ?_, ConcreteCategory.congr_hom he z⟩⟩
  unfold cocycleValue
  have hz : L.iCycles (n : ℤ) (t z) =
      (ordinaryCochainsEquiv R R X n).symm (K.iCycles n z) :=
    ConcreteCategory.congr_hom ht z
  change ordinaryCochainsEquiv R R X n (L.iCycles _ _) = _
  rw [hz, LinearEquiv.apply_symm_apply]

/-- Transfer the finite cellular splitting to absolute singular cochains. -/
lemma splitFiber [CWStructure X] [Finite (Σ n, Cell X n)]
    [Module.Free R (HStar R X)] :
    Nonempty (HomotopyEquiv (natCo R X) (graded R (natCo R X))) := by
  obtain ⟨⟨e⟩, fin, ⟨N,top⟩, _⟩ := BFiniteModel.model.{u,w} X
  let a := e.trans (HomotopyEquiv.ofIso (absoluteIso X).symm)
  let T := co R (base R (complex ℤ ℤ X))
  let b : HomotopyEquiv T (natCo R X) :=
    dualEquiv (R := R) (HomotopyEquiv.ofIso (extendChains R X))
  let h : HStar R X ≃ₗ[R] DirectSum ℕ (fun i => ↥(T.homology i)) :=
    DirectSum.congrLinearEquiv fun n =>
      ((b.toHomologyIso n) ≪≫ (natComparison R X n).choose).symm.toLinearEquiv
  have free := Module.Free.of_equiv h
  obtain ⟨_,⟨d⟩,s⟩ := algebraic _ _ a fin N top R
  obtain ⟨⟨t⟩,_⟩ := s free
  let g : graded R T ≅ graded R (natCo R X) :=
    Hom.isoOfComponents (fun n => b.toHomologyIso n) (by intros; simp [graded])
  exact ⟨(d.trans b).symm.trans (t.trans (HomotopyEquiv.ofIso g))⟩

lemma fiberSummand [Module.Free R (HStar R X)] [Module.Finite R (HStar R X)] (n : ℕ) :
    Module.Projective R (H R X n) ∧ Module.Finite R (H R X n) := by
  let i := DirectSum.lof R ℕ (H R X) n
  let p := DirectSum.component R ℕ (H R X) n
  have h : p.comp i = LinearMap.id := DirectSum.component_comp_lof_same R n
  have : Module.Projective R (DirectSum ℕ (H R X)) := Module.Projective.of_free
  exact ⟨Module.Projective.of_split i p h,
    Module.Finite.of_surjective p (fun x => ⟨i x, LinearMap.congr_fun h x⟩)⟩

variable (Y : TopCat.{w})

def cochainTensor [Module.Free R (HStar R Y)] [Module.Finite R (HStar R Y)] (p q : ℕ) :
    Cochain R X p ⊗[R] H R Y q ≃ₗ[R] (Chains R X p →ₗ[R] H R Y q) := by
  obtain ⟨hp,hf⟩ := fiberSummand R Y q
  exact LinearEquiv.ofBijective (dualTensorHom R _ _)
    dualTensorHom_bijective_of_finite_projective_right

theorem externalAW (p q : ℕ) (a : Cochain R X p) (b : Cochain R Y q) :
    cup R (productSpace X Y) p q (pullback R (firstProjection X Y) p a)
      (pullback R (secondProjection X Y) q b) =
      (tensorPairing R a b).comp ((LinearMap.proj (⟨(p,q),rfl⟩ : Diagonal (p+q))).comp
        (aw R X Y (p+q))) := by
  apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R (productSpace X Y) (p+q))).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne, LinearMap.comp_apply, LinearMap.proj_apply,
    P202.AlexanderWhitney.formula, one_smul, awComponent, P202.CupProduct.tensorPairing_tmul,
    P202.CupProduct.cup_single, one_mul]
  change a (((chainMap R R (firstProjection X Y)).f p).hom _) *
    b (((chainMap R R (secondProjection X Y)).f q).hom _) = _
  rw [P202.SingularChains.chainMap_single, P202.SingularChains.chainMap_single]
  rfl

lemma external_rep (c : NaturalCohomologyRing.{u,w} R) (p q : ℕ)
    (a : (ordinaryCochains R R X).cycles (p : ℤ))
    (b : (ordinaryCochains R R Y).cycles (q : ℤ)) :
    ∃ z : (ordinaryCochains R R (productSpace X Y)).cycles ((p+q : ℕ) : ℤ),
      cocycleValue R (productSpace X Y) (p+q) z =
        (tensorPairing R (cocycleValue R X p a) (cocycleValue R Y q b)).comp
          ((LinearMap.proj (⟨(p,q),rfl⟩ : Diagonal (p+q))).comp (aw R X Y (p+q))) ∧
      (c.ring (productSpace X Y)).product p q
        (hPullback R (firstProjection X Y) p ((ordinaryCochains R R X).homologyπ (p : ℤ) a))
        (hPullback R (secondProjection X Y) q ((ordinaryCochains R R Y).homologyπ (q : ℤ) b)) =
          (ordinaryCochains R R (productSpace X Y)).homologyπ ((p+q : ℕ) : ℤ) z := by
  rw [P202.CupProduct.hPullback_homologyπ, P202.CupProduct.hPullback_homologyπ]
  obtain ⟨z,hz,he⟩ := (c.ring (productSpace X Y)).represents p q
    (cyclesMap ((ordinaryCochainFunctor R R).map (firstProjection X Y).op) _ a)
    (cyclesMap ((ordinaryCochainFunctor R R).map (secondProjection X Y).op) _ b)
  exact ⟨z, by rw [hz, P202.CupProduct.cocycleValue_pullback,
    P202.CupProduct.cocycleValue_pullback, externalAW], he⟩

abbrev totalCo := co R (tensorComplex R X Y)

lemma totalComparison (n : ℕ) :
    ∃ e : (totalCo R X Y).homology n ≅ (natCo R (productSpace X Y)).homology n,
    ∃ t : (totalCo R X Y).cycles n ⟶ (natCo R (productSpace X Y)).cycles n,
      (totalCo R X Y).homologyπ n ≫ e.hom =
        t ≫ (natCo R (productSpace X Y)).homologyπ n ∧
      ∀ z : (totalCo R X Y).cycles n,
        (natCo R (productSpace X Y)).iCycles n (t z) =
          ((totalCo R X Y).iCycles n z : Module.Dual R (Total R X Y n)).comp
            (aw R X Y n) := by
  obtain ⟨e,he,_⟩ := EZ.equivalence R X Y
  let d : HomotopyEquiv (natCo R (productSpace X Y)) (totalCo R X Y) :=
    dualEquiv (R := R) e
  refine ⟨d.symm.toHomologyIso n, cyclesMap d.inv n, homologyπ_naturality d.inv n, ?_⟩
  intro z
  have h := ConcreteCategory.congr_hom (cyclesMap_i d.inv n) z
  refine h.trans ?_
  change (e.hom.f n).hom.dualMap _ = _
  rw [he]
  rfl

/-- Curry a functional on one tensor summand, with the base chains as input. -/
abbrev Row (p q : ℕ) := Chains R X p →ₗ[R] Cochain R Y q
abbrev Tot (n : ℕ) := Module.Dual R (Total R X Y n)

variable {R X Y}

def put {p q n : ℕ} (h : p+q=n) (f : Row R X Y p q) : Tot R X Y n :=
  (TensorProduct.lift f).comp (LinearMap.proj (⟨(p,q),h⟩ : Diagonal n))

def rows (R : Type u) [CommRing R] (X Y : TopCat.{w}) (n : ℕ) :
    Tot R X Y n ≃ₗ[R] ((i : Diagonal n) → Row R X Y i.val.1 i.val.2) :=
  (LinearMap.lsum R (fun i : Diagonal n => Summand R X Y i.val.1 i.val.2) R).symm.trans
    (LinearEquiv.piCongrRight fun _ => (TensorProduct.lift.equiv (.id R) _ _ _).symm)

lemma rows_put {p q n : ℕ} (h : p+q=n) (f : Row R X Y p q) :
    rows R X Y n (put h f) = Pi.single (⟨(p,q),h⟩ : Diagonal n) f := by
  funext i
  by_cases hi : i = ⟨(p,q),h⟩
  · subst i
    rw [Pi.single_eq_same]
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change TensorProduct.lift f ((Pi.single (⟨(p,q),h⟩ : Diagonal n) (x ⊗ₜ[R] y) :
      Total R X Y n) ⟨(p,q),h⟩) = _
    rw [Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne hi]
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change TensorProduct.lift f ((Pi.single i (x ⊗ₜ[R] y) : Total R X Y n) ⟨(p,q),h⟩) = 0
    rw [Pi.single_eq_of_ne (Ne.symm hi), map_zero]

lemma tot_ext {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    {f g : Tot R X Y n →ₗ[R] M}
    (h : ∀ (p q : ℕ) (e : p+q=n) (v : Row R X Y p q), f (put e v) = g (put e v)) :
    f = g := by
  apply (LinearMap.cancel_right (rows R X Y n).symm.surjective).mp
  apply LinearMap.pi_ext
  rintro ⟨⟨p,q⟩,e⟩ v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← rows_put e,
    LinearEquiv.symm_apply_apply]
  exact h p q e v

lemma d_put {p q n : ℕ} (h : p+q=n) (f : Row R X Y p q) :
    (put h f).comp (totalBoundary R X Y n) =
      put (by omega : p+1+q=n+1) (f.comp (boundary R R X p)) +
      (-1 : ℤ)^p • put (by omega : p+(q+1)=n+1) ((delta R Y q).comp f) := by
  have hl : (TensorProduct.lift f).comp (leftBoundary R X Y p q) =
      TensorProduct.lift (f.comp (boundary R R X p)) := by ext; rfl
  have hr : (TensorProduct.lift f).comp (rightBoundary R X Y p q) =
      TensorProduct.lift ((delta R Y q).comp f) := by ext; rfl
  apply LinearMap.ext
  intro z
  simp only [put, LinearMap.comp_apply, LinearMap.proj_apply, totalBoundary,
    LinearMap.coe_mk, AddHom.coe_mk, map_add, map_zsmul, LinearMap.add_apply,
    LinearMap.smul_apply, ← hl, ← hr]

def foldRows {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (g : ∀ p q : ℕ, p+q=n → Row R X Y p q →ₗ[R] M) : Tot R X Y n →ₗ[R] M :=
  (LinearMap.lsum R (fun i : Diagonal n => Row R X Y i.val.1 i.val.2) R
    (fun i => g _ _ i.property)).comp (rows R X Y n).toLinearMap

lemma foldRows_put {p q n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (g : ∀ p q : ℕ, p+q=n → Row R X Y p q →ₗ[R] M) (h : p+q=n) (v : Row R X Y p q) :
    foldRows g (put h v) = g p q h v := by
  unfold foldRows
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, rows_put, LinearMap.lsum_piSingle]

def putL {p q n : ℕ} (h : p+q=n) : Row R X Y p q →ₗ[R] Tot R X Y n :=
  (rows R X Y n).symm.toLinearMap.comp (LinearMap.single R (fun i : Diagonal n => Row R X Y i.val.1 i.val.2) ⟨(p,q),h⟩)

lemma putL_apply {p q n : ℕ} (h : p+q=n) (f : Row R X Y p q) :
    putL h f = put h f := by
  apply (rows R X Y n).injective
  rw [rows_put, putL, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

variable (X)
def liftLower (s : ∀ q : ℕ, Cochain R Y (q+1) →ₗ[R] Cochain R Y q) (n : ℕ) :
    Tot R X Y n →ₗ[R] Tot R X Y (n-1) :=
  foldRows fun p q h => match q with
    | 0 => 0
    | q+1 => (-1 : ℤ)^p • (putL (by omega : p+q=n-1)).comp
        (LinearMap.compRight _ (s q))

variable {X}

lemma liftLower_zero (s : ∀ q : ℕ, Cochain R Y (q+1) →ₗ[R] Cochain R Y q)
    {p n : ℕ} (h : p+0=n) (v : Row R X Y p 0) :
    liftLower X s n (put h v) = 0 := by
  rw [liftLower, foldRows_put]
  rfl

lemma liftLower_succ (s : ∀ q : ℕ, Cochain R Y (q+1) →ₗ[R] Cochain R Y q)
    {p q n : ℕ} (h : p+(q+1)=n) (v : Row R X Y p (q+1)) :
    liftLower X s n (put h v) =
      (-1 : ℤ)^p • put (by omega : p+q=n-1) ((s q).comp v) := by
  rw [liftLower, foldRows_put, ← putL_apply]
  rfl

variable (X)
def liftEnd (g : ∀ q : ℕ, Cochain R Y q →ₗ[R] Cochain R Y q) (n : ℕ) :
    Tot R X Y n →ₗ[R] Tot R X Y n :=
  foldRows fun _ q h => (putL h).comp (LinearMap.compRight R (g q))

def D (R : Type u) [CommRing R] (X Y : TopCat.{w}) (n : ℕ) :
    Tot R X Y n →ₗ[R] Tot R X Y (n+1) :=
  LinearMap.lcomp R R (totalBoundary R X Y n)

def prev (R : Type u) [CommRing R] (X Y : TopCat.{w}) (n : ℕ) :
    Tot R X Y (n-1) →ₗ[R] Tot R X Y n :=
  ((totalCo R X Y).d (n-1) n).hom

variable {X}
lemma D_put {p q n : ℕ} (h : p+q=n) (f : Row R X Y p q) :
    D R X Y n (put h f) =
      put (by omega : p+1+q=n+1) (f.comp (boundary R R X p)) +
      (-1 : ℤ)^p • put (by omega : p+(q+1)=n+1) ((delta R Y q).comp f) :=
  d_put h f

lemma sign_twice {A : Type*} [AddCommGroup A] (p : ℕ) (a : A) :
    (-1 : ℤ)^p • (-1 : ℤ)^p • a = a := by
  rw [smul_smul, ← mul_pow]
  simp


def lowerNext (X : TopCat.{w}) (s : ∀ q : ℕ, Cochain R Y (q+1) →ₗ[R] Cochain R Y q) (n : ℕ) :
    Tot R X Y (n+1) →ₗ[R] Tot R X Y n :=
  liftLower X s (n+1)

lemma lowerNext_succ (s : ∀ q : ℕ, Cochain R Y (q+1) →ₗ[R] Cochain R Y q)
    {p q n : ℕ} (h : p+(q+1)=n+1) (v : Row R X Y p (q+1)) :
    lowerNext X s n (put h v) =
      (-1 : ℤ)^p • put (by omega : p+q=n) ((s q).comp v) :=
  liftLower_succ s h v

lemma lowerNext_zero (s : ∀ q : ℕ, Cochain R Y (q+1) →ₗ[R] Cochain R Y q)
    {p n : ℕ} (h : p+0=n+1) (v : Row R X Y p 0) :
    lowerNext X s n (put h v) = 0 :=
  liftLower_zero s h v
/-- The factor (-1)^p in liftLower cancels the horizontal terms. -/
lemma lift_contraction (X : TopCat.{w})
    (g : ∀ q : ℕ, Cochain R Y q →ₗ[R] Cochain R Y q)
    (s : ∀ q : ℕ, Cochain R Y (q+1) →ₗ[R] Cochain R Y q)
    (h₀ : LinearMap.id = (s 0).comp (delta R Y 0) + g 0)
    (h₁ : ∀ q, LinearMap.id = (s (q+1)).comp (delta R Y (q+1)) +
      (delta R Y q).comp (s q) + g (q+1)) (n : ℕ) :
    LinearMap.id = (lowerNext X s n).comp (D R X Y n) +
      (prev R X Y n).comp (liftLower X s n) + liftEnd X g n := by
  apply tot_ext
  intro p q e v
  subst n
  simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, D_put,
    map_add, map_zsmul, lowerNext_succ, sign_twice, liftEnd, foldRows_put,
    LinearMap.compRight_apply, putL_apply]
  cases q with
  | zero =>
    rw [lowerNext_zero, liftLower_zero, map_zero, zero_add]
    simp only [add_zero]
    have hv := congrArg (fun l : Cochain R Y 0 →ₗ[R] Cochain R Y 0 =>
      putL (X := X) (Y := Y) (p := p) (q := 0) rfl (l.comp v)) h₀
    simp only [LinearMap.id_comp, LinearMap.add_comp, map_add, LinearMap.comp_assoc,
      putL_apply] at hv
    exact hv
  | succ q =>
    have hv := congrArg (fun l : Cochain R Y (q+1) →ₗ[R] Cochain R Y (q+1) =>
      putL (X := X) (Y := Y) (p := p) (q := q+1) rfl (l.comp v)) (h₁ q)
    simp only [LinearMap.id_comp, LinearMap.add_comp, map_add, LinearMap.comp_assoc,
      putL_apply] at hv
    have hd : prev R X Y (p+(q+1)) = D R X Y (p+q) := by
      change ((tensorComplex R X Y).d (p+q+1) (p+q)).hom.dualMap = _
      simp only [tensorComplex, ChainComplex.of_d]
      rfl
    have hh : liftLower X s (p+(q+1)) (put rfl v) =
        (-1 : ℤ)^p • put (n := p+q) rfl ((s q).comp v) := liftLower_succ s rfl v
    have hk : prev R X Y (p+(q+1)) (liftLower X s (p+(q+1)) (put rfl v)) =
        (-1 : ℤ)^p • D R X Y (p+q) (put rfl ((s q).comp v)) := by
      rw [hh, map_zsmul, hd]
      rfl
    rw [D_put (p := p) (q := q) rfl ((s q).comp v), smul_add, sign_twice] at hk
    rw [lowerNext_succ, hk, pow_succ, mul_neg_one, neg_smul]
    simp only [LinearMap.comp_assoc]
    rw [hv]
    abel

lemma project_cycle (e : HomotopyEquiv (natCo R Y) (graded R (natCo R Y))) (n : ℕ)
    (v : Tot R X Y n) (hv : D R X Y n v = 0) :
    ∃ b : Tot R X Y (n-1),
      v = prev R X Y n b + liftEnd X (fun q => (e.hom ≫ e.inv).f q |>.hom) n v := by
  let H := e.homotopyHomInvId.symm
  let s : ∀ q, Cochain R Y (q+1) →ₗ[R] Cochain R Y q := fun q => (H.hom (q+1) q).hom
  let g : ∀ q, Cochain R Y q →ₗ[R] Cochain R Y q := fun q => ((e.hom ≫ e.inv).f q).hom
  have l : LinearMap.id = (s 0).comp (delta R Y 0) + g 0 := by
    have a := H.comm 0
    rw [dNext_eq H.hom (show (ComplexShape.up ℕ).Rel 0 1 from rfl),
      prevD_eq_zero H.hom _ (by simp), add_zero] at a
    exact congrArg ModuleCat.Hom.hom a
  have r (q : ℕ) : LinearMap.id = (s (q+1)).comp (delta R Y (q+1)) +
      (delta R Y q).comp (s q) + g (q+1) := by
    have a := H.comm (q+1)
    rw [dNext_eq H.hom (show (ComplexShape.up ℕ).Rel (q+1) (q+2) from rfl),
      prevD_eq H.hom (show (ComplexShape.up ℕ).Rel q (q+1) from rfl)] at a
    exact congrArg ModuleCat.Hom.hom a
  refine ⟨liftLower X s n v, ?_⟩
  have a := LinearMap.congr_fun (lift_contraction X g s l r n) v
  simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, hv,
    map_zero, zero_add] at a
  exact a

def extract (X : TopCat.{w}) {p q n : ℕ} (h : p+q=n) (l : Module.Dual R (Cochain R Y q)) :
    Tot R X Y n →ₗ[R] Cochain R X p :=
  (LinearMap.compRight R l).comp
    ((LinearMap.proj (⟨(p,q),h⟩ : Diagonal n)).comp (rows R X Y n).toLinearMap)

lemma extract_put {p q n : ℕ} (h : p+q=n) (l : Module.Dual R (Cochain R Y q))
    (v : Row R X Y p q) :
    extract X h l (put h v) = l.comp v := by
  simp only [extract, LinearMap.comp_apply, LinearEquiv.coe_coe, rows_put,
    LinearMap.proj_apply, Pi.single_eq_same, LinearMap.compRight_apply]

lemma extract_other {p q i j n : ℕ} (h : p+q=n) (e : i+j=n)
    (l : Module.Dual R (Cochain R Y q)) (v : Row R X Y i j) (hne : p ≠ i) :
    extract X h l (put e v) = 0 := by
  have hn : (⟨(p,q),h⟩ : Diagonal n) ≠ ⟨(i,j),e⟩ :=
    fun he => hne (congrArg (fun k : Diagonal n => k.val.1) he)
  simp only [extract, LinearMap.comp_apply, LinearEquiv.coe_coe, rows_put,
    LinearMap.proj_apply, Pi.single_eq_of_ne hn, map_zero]

def Kills {q : ℕ} (l : Module.Dual R (Cochain R Y q)) : Prop :=
  ∀ j (h : j+1=q), (h.symm ▸ l : Module.Dual R (Cochain R Y (j+1))).comp (delta R Y j) = 0

lemma extract_vertical {p q i j n : ℕ} (h : p+q=n) (e : i+(j+1)=n)
    (l : Module.Dual R (Cochain R Y q)) (hl : Kills l) (v : Row R X Y i j) :
    extract X h l (put e ((delta R Y j).comp v)) = 0 := by
  by_cases he : p = i
  · subst i
    have hq : q = j+1 := by omega
    subst q
    rw [extract_put, ← LinearMap.comp_assoc]
    have a : l.comp (delta R Y j) = 0 := hl j rfl
    rw [a, LinearMap.zero_comp]
  · exact extract_other h e l _ he

lemma extract_D {p q n : ℕ} (h : p+q=n) (l : Module.Dual R (Cochain R Y q)) (hl : Kills l) :
    (extract X (by omega : p+1+q=n+1) l).comp (D R X Y n) =
      (delta R X p).comp (extract X h l) := by
  apply tot_ext
  intro i j e v
  simp only [LinearMap.comp_apply, D_put, map_add, map_zsmul, extract_vertical _ _ l hl,
    smul_zero, add_zero]
  by_cases hi : p = i
  · subst i
    have hq : q = j := by omega
    subst j
    rw [extract_put, extract_put]
    rfl
  · rw [extract_other _ _ l _ (by omega), extract_other _ _ l _ hi, map_zero]

abbrev Z (R : Type u) [CommRing R] (X : TopCat.{w}) (n : ℕ) := (delta R X n).ker
abbrev T (R : Type u) [CommRing R] (X Y : TopCat.{w}) (n : ℕ) := (D R X Y n).ker

def cl (R : Type u) [CommRing R] (X : TopCat.{w}) (n : ℕ) : Z R X n →ₗ[R] H R X n :=
  ((ordinaryCochains R R X).homologyπ (n : ℤ)).hom.comp
    (P202.CupProduct.cycleCochainEquiv R X n).symm.toLinearMap

lemma cl_surj (R : Type u) [CommRing R] (X : TopCat.{w}) (n : ℕ) :
    Function.Surjective (cl R X n) :=
  ((ModuleCat.epi_iff_surjective ((ordinaryCochains R R X).homologyπ (n : ℤ))).mp
    inferInstance).comp (P202.CupProduct.cycleCochainEquiv R X n).symm.surjective

lemma cl_boundary {n : ℕ} (a : Z R X (n+1)) (v : Cochain R X n) (h : delta R X n v = a.val) :
    cl R X (n+1) a = 0 := by
  apply (P202.CupProduct.homologyπ_eq_zero_iff_positive R X n
    (P202.CupProduct.cycleOfCochain R X (n+1) a.val a.property)).mpr
  exact ⟨v, by rw [P202.CupProduct.cocycleValue_cycleOfCochain, h]⟩

lemma D_eq (R : Type u) [CommRing R] (X Y : TopCat.{w}) (n : ℕ) :
    ((totalCo R X Y).d n (n+1)).hom = D R X Y n := by
  change ((tensorComplex R X Y).d (n+1) n).hom.dualMap = _
  simp only [tensorComplex, ChainComplex.of_d]
  rfl

lemma totCycles (R : Type u) [CommRing R] (X Y : TopCat.{w}) (n : ℕ) :
    ∃ e : (totalCo R X Y).cycles n ≃ₗ[R] T R X Y n,
      ∀ z, (e z).val = (totalCo R X Y).iCycles n z := by
  let K := totalCo R X Y
  have h : (K.sc n).g.hom.ker = T R X Y n := by
    change (K.d n ((ComplexShape.up ℕ).next n)).hom.ker = _
    rw [CochainComplex.next]
    exact congrArg LinearMap.ker (D_eq R X Y n)
  let e := (K.sc n).moduleCatCyclesIso.toLinearEquiv
  refine ⟨e.trans (LinearEquiv.ofEq _ _ h), fun z => ?_⟩
  exact ConcreteCategory.congr_hom (K.sc n).moduleCatCyclesIso_hom_i z

def extZ {p q n : ℕ} (h : p+q=n) (a : Z R X p) (b : Z R Y q) : T R X Y n := by
  refine ⟨put h (a.val.smulRight b.val), ?_⟩
  have ha : (a.val.smulRight b.val).comp (boundary R R X p) = 0 := by
    apply LinearMap.ext
    intro x
    change delta R X p a.val x • b.val = 0
    rw [show delta R X p a.val = 0 from a.property, LinearMap.zero_apply, zero_smul]
  have hb : (delta R Y q).comp (a.val.smulRight b.val) = 0 := by
    apply LinearMap.ext
    intro x
    simp [show delta R Y q b.val = 0 from b.property]
  rw [LinearMap.mem_ker, D_put, ha, hb, ← putL_apply, ← putL_apply, map_zero,
    map_zero, smul_zero, add_zero]

def cross (R : Type u) [CommRing R] (X Y : TopCat.{w}) (c : NaturalCohomologyRing.{u,w} R)
    (p q : ℕ) : H R X p →ₗ[R] H R Y q →ₗ[R] H R (productSpace X Y) (p+q) :=
  ((c.ring (productSpace X Y)).product p q).compl₁₂
    (hPullback R (firstProjection X Y) p) (hPullback R (secondProjection X Y) q)

/-- AW induces a quotient onto ordinary product cohomology. Its kernel is the
image of the preceding total coboundary, and it realizes the specified cup product. -/
lemma productClasses (R : Type u) [CommRing R] (X Y : TopCat.{w})
    (c : NaturalCohomologyRing.{u,w} R) (n : ℕ) :
    ∃ P : T R X Y n →ₗ[R] H R (productSpace X Y) n, Function.Surjective P ∧
      (∀ z, P z = 0 ↔ ∃ b, prev R X Y n b = z.val) ∧
      ∀ p q (h : p+q=n) (a : Z R X p) (b : Z R Y q),
        P (extZ h a b) = h ▸ cross R X Y c p q (cl R X p a) (cl R Y q b) := by
  obtain ⟨d,t,ht,hv⟩ := totalComparison R X Y n
  obtain ⟨k,hk⟩ := natComparison R (productSpace X Y) n
  obtain ⟨e,he⟩ := totCycles R X Y n
  let K := totalCo R X Y
  let L := (d ≪≫ k).toLinearEquiv
  let P := L.toLinearMap.comp ((K.homologyπ n).hom.comp e.symm.toLinearMap)
  refine ⟨P,L.surjective.comp (((ModuleCat.epi_iff_surjective (K.homologyπ n)).mp
    inferInstance).comp e.symm.surjective), ?_, ?_⟩
  · intro z
    have hz := (he (e.symm z)).symm
    rw [LinearEquiv.apply_symm_apply] at hz
    change L (K.homologyπ n (e.symm z)) = 0 ↔ _
    rw [map_eq_zero_iff L L.injective, ← hz]
    have hs := P202.CupProduct.shortComplex_homologyπ_eq_zero_iff R (K.sc n) (e.symm z)
    refine hs.trans ?_
    change (∃ b, K.d ((ComplexShape.up ℕ).prev n) n b = K.iCycles n (e.symm z)) ↔ _
    rw [show (ComplexShape.up ℕ).prev n = n-1 by cases n <;> simp]
    rfl
  · intro p q h a b
    subst n
    let z := e.symm (extZ rfl a b)
    have hz := (he z).symm
    unfold z at hz
    rw [LinearEquiv.apply_symm_apply] at hz
    obtain ⟨v,hv₁,hv₂⟩ := hk (t z)
    obtain ⟨v',hv',hc⟩ := external_rep R X Y c p q
      (P202.CupProduct.cycleOfCochain R X p a.val a.property)
      (P202.CupProduct.cycleOfCochain R Y q b.val b.property)
    have eq : v = v' := by
      apply P202.CupProduct.cocycleValue_injective R (productSpace X Y) (p+q)
      rw [hv₁,hv',hv,P202.CupProduct.cocycleValue_cycleOfCochain,
        P202.CupProduct.cocycleValue_cycleOfCochain]
      unfold z
      rw [hz]
      have ha : TensorProduct.lift (a.val.smulRight b.val) = tensorPairing R a.val b.val := by
        ext
        rfl
      rw [← ha]
      rfl
    subst v'
    exact (congrArg (fun x => k.hom x) (ConcreteCategory.congr_hom ht z)).trans
      (hv₂.trans hc.symm)

set_option maxHeartbeats 180000
lemma extract_prev_zero {n q : ℕ} (h : 0+q=n) (l : Module.Dual R (Cochain R Y q))
    (hl : Kills l) : (extract X h l).comp (prev R X Y n) = 0 := by
  cases n with
  | zero =>
    have hh : prev R X Y 0 = 0 := by
      unfold prev
      rw [(totalCo R X Y).shape _ _ (by simp)]
      rfl
    rw [hh,LinearMap.comp_zero]
  | succ n =>
    have hh : prev R X Y (n+1) = D R X Y n := D_eq R X Y n
    rw [hh]
    change (extract X h l).comp (D R X Y n) = (0 : Tot R X Y n →ₗ[R] Cochain R X 0)
    apply tot_ext
    intro i j e v
    simp only [LinearMap.comp_apply, D_put, map_add, map_zsmul, extract_vertical _ _ l hl,
      smul_zero, add_zero, LinearMap.zero_apply]
    exact extract_other _ _ _ _ (by omega)

def extracted (X : TopCat.{w}) {p q n : ℕ} (h : p+q=n)
    (l : Module.Dual R (Cochain R Y q)) (hl : Kills l) :
    T R X Y n →ₗ[R] Z R X p :=
  ((extract X h l).comp (D R X Y n).ker.subtype).codRestrict _ fun z => by
    change delta R X p (extract X h l z.val) = 0
    rw [← LinearMap.comp_apply, ← extract_D h l hl, LinearMap.comp_apply,
      show D R X Y n z.val = 0 from z.property, map_zero]

lemma extracted_boundary {p q n : ℕ} (h : p+q=n)
    (l : Module.Dual R (Cochain R Y q)) (hl : Kills l) (z : T R X Y n)
    (b : Tot R X Y (n-1)) (hb : prev R X Y n b = z.val) :
    cl R X p (extracted X h l hl z) = 0 := by
  cases p with
  | zero =>
    have he : extracted X h l hl z = 0 := by
      apply Subtype.ext
      change extract X h l z.val = 0
      rw [← hb, ← LinearMap.comp_apply, extract_prev_zero h l hl, LinearMap.zero_apply]
    rw [he,map_zero]
  | succ p =>
    cases n with
    | zero => omega
    | succ n =>
      have eq : p+q=n := by omega
      apply cl_boundary _ (extract X eq l b)
      change delta R X p (extract X eq l b) = extract X h l z.val
      rw [← LinearMap.comp_apply, ← extract_D eq l hl, LinearMap.comp_apply, ← hb]
      exact congrArg (extract X h l) (LinearMap.congr_fun (D_eq R X Y n).symm b)

/-- A finite family of representatives and coefficient functionals for a cochain
projection. The representatives may be redundant in each homogeneous degree. -/
structure Frame {J : Type*} [Fintype J] (e : HomotopyEquiv (natCo R Y) (graded R (natCo R Y)))
    (q : ℕ) where
  b : J → Z R Y q
  l : J → Module.Dual R (Cochain R Y q)
  kills : ∀ j, Kills (l j)
  sum : ∀ a : Cochain R Y q, ∑ j, l j a • (b j).val = (e.hom ≫ e.inv).f q a

lemma frames [Module.Free R (HStar R Y)] [Module.Finite R (HStar R Y)]
    (e : HomotopyEquiv (natCo R Y) (graded R (natCo R Y))) :
    ∃ (J : Type (max u w)) (_ : Fintype J), ∀ q, Nonempty (Frame (J := J) e q) := by
  let J := Module.Free.ChooseBasisIndex R (HStar R Y)
  let B := Module.Free.chooseBasis R (HStar R Y)
  let : Fintype J := inferInstance
  refine ⟨J, inferInstance, fun q => ?_⟩
  let A := (natComparison R Y q).choose.toLinearEquiv
  let i := DirectSum.lof R ℕ (H R Y) q
  let p := DirectSum.component R ℕ (H R Y) q
  let f : Cochain R Y q →ₗ[R] HStar R Y := i.comp (A.toLinearMap.comp (e.hom.f q).hom)
  let g : HStar R Y →ₗ[R] Cochain R Y q :=
    (e.inv.f q).hom.comp (A.symm.toLinearMap.comp p)
  have hg (x : HStar R Y) : delta R Y q (g x) = 0 := by
    have a := e.inv.comm q (q+1)
    change _ = (0 : (graded R (natCo R Y)).X q ⟶ _) ≫ _ at a
    rw [zero_comp] at a
    exact ConcreteCategory.congr_hom a (A.symm (p x))
  refine ⟨⟨fun j => ⟨g (B j), hg _⟩, fun j => (B.coord j).comp f, ?_, ?_⟩⟩
  · intro j t ht
    subst q
    have a := e.hom.comm t (t+1)
    change _ ≫ (0 : _ ⟶ (graded R (natCo R Y)).X (t+1)) = _ at a
    rw [comp_zero] at a
    have hz : (e.hom.f (t+1)).hom.comp (delta R Y t) = 0 := congrArg ModuleCat.Hom.hom a.symm
    change ((B.coord j).comp f).comp (delta R Y t) = 0
    simp only [f,LinearMap.comp_assoc,hz,LinearMap.comp_zero]
  · intro a
    have h := congrArg g (B.sum_repr (f a))
    rw [map_sum] at h
    simp only [map_smul] at h
    refine h.trans ?_
    have eq : p.comp i = LinearMap.id := DirectSum.component_comp_lof_same R q
    change e.inv.f q (A.symm (p (i (A (e.hom.f q a))))) = _
    rw [show ∀ x, p (i x) = x from fun x => LinearMap.congr_fun eq x, LinearEquiv.symm_apply_apply]
    rfl

lemma addApp {M N : ModuleCat.{max u w} R} (f g : M ⟶ N) (x : M) : (f+g) x = f x + g x := rfl
variable {e : HomotopyEquiv (natCo R Y) (graded R (natCo R Y))} {J : Type*} [Fintype J]
lemma Frame.classes {q : ℕ} (F : Frame (J := J) e q) (b : Z R Y q) :
    ∑ j, F.l j b.val • cl R Y q (F.b j) = cl R Y q b := by
  simp_rw [← map_smul, ← map_sum]
  apply sub_eq_zero.mp
  rw [← map_sub]
  let a := (∑ j, F.l j b.val • F.b j) - b
  have ha : a.val = (show Cochain R Y q from (e.hom ≫ e.inv).f q b.val) - b.val := by
    rw [← F.sum]
    simp [a]
  let H := e.homotopyHomInvId
  have h := H.comm q
  rw [dNext_eq H.hom (show (ComplexShape.up ℕ).Rel q (q+1) from rfl), id_f] at h
  have hb : (natCo R Y).d q (q+1) b.val = 0 := b.property
  change cl R Y q a = 0
  cases q with
  | zero =>
    rw [prevD_eq_zero H.hom _ (by simp), add_zero] at h
    have hz : a = 0 := by
      apply Subtype.ext
      rw [ha, h, addApp, ModuleCat.comp_apply, hb, map_zero, zero_add,
        ModuleCat.id_apply, sub_self]
      rfl
    rw [hz, map_zero]
  | succ q =>
    rw [prevD_eq H.hom (show (ComplexShape.up ℕ).Rel q (q+1) from rfl)] at h
    apply cl_boundary a (H.hom (q+1) q b.val)
    rw [ha,h, addApp, addApp, ModuleCat.comp_apply, hb,
      map_zero, zero_add, ModuleCat.id_apply, add_sub_cancel_right]
    rfl

variable (F : ∀ q, Frame (J := J) e q)
abbrev SumH (R : Type u) [CommRing R] (X Y : TopCat.{w}) (n : ℕ) :=
  DirectSum (Diagonal n) (Piece R X Y n)

def assemble (R : Type u) [CommRing R] (X Y : TopCat.{w}) (c : NaturalCohomologyRing.{u,w} R)
    (n : ℕ) : SumH R X Y n →ₗ[R] H R (productSpace X Y) n :=
  DirectSum.toModule R _ _ fun i => by
    rcases i with ⟨⟨p,q⟩,h⟩
    dsimp at h
    subst n
    exact TensorProduct.lift (cross R X Y c p q)

lemma assemble_pure (c : NaturalCohomologyRing.{u,w} R) (p q : ℕ) (a : H R X p) (b : H R Y q) :
    assemble R X Y c (p+q) (DirectSum.lof R _ (Piece R X Y (p+q))
      ⟨(p,q),rfl⟩ (a ⊗ₜ[R] b)) = cross R X Y c p q a b := by
  rw [assemble, DirectSum.toModule_lof]
  rfl

/-- Extract base cocycles and pair their classes with the fiber representatives. -/
def backMap (X : TopCat.{w}) (n : ℕ) : T R X Y n →ₗ[R] SumH R X Y n :=
  ∑ i : Diagonal n, ∑ j : J,
    (DirectSum.lof R _ (Piece R X Y n) i).comp
      ((TensorProduct.mk R _ _ |>.flip (cl R Y _ ((F i.val.2).b j))).comp
        ((cl R X i.val.1).comp
          (extracted X i.property ((F i.val.2).l j) ((F i.val.2).kills j))))

lemma backMap_boundary {n : ℕ} (z : T R X Y n) (b : Tot R X Y (n-1))
    (hb : prev R X Y n b = z.val) : backMap F X n z = 0 := by
  simp only [backMap, LinearMap.sum_apply, LinearMap.comp_apply,
    extracted_boundary _ _ _ z b hb, map_zero, Finset.sum_const_zero]

lemma extracted_extZ {p q n : ℕ} (h : p+q=n) (a : Z R X p) (b : Z R Y q)
    (l : Module.Dual R (Cochain R Y q)) (hl : Kills l) :
    extracted X h l hl (extZ h a b) = l b.val • a := by
  apply Subtype.ext
  change extract X h l (put h (a.val.smulRight b.val)) = l b.val • a.val
  rw [extract_put]
  ext x
  simp [mul_comm]

lemma backMap_extZ (p q : ℕ) (a : Z R X p) (b : Z R Y q) :
    backMap F X (p+q) (extZ rfl a b) = DirectSum.lof R _ (Piece R X Y (p+q)) ⟨(p,q),rfl⟩
      (cl R X p a ⊗ₜ[R] cl R Y q b) := by
  simp only [backMap,LinearMap.sum_apply,LinearMap.comp_apply]
  rw [Finset.sum_eq_single (⟨(p,q),rfl⟩ : Diagonal (p+q))]
  · rw [← (F q).classes b, TensorProduct.tmul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [extracted_extZ, map_smul]
    exact congrArg (DirectSum.lof R _ (Piece R X Y (p+q)) ⟨(p,q),rfl⟩)
      (TensorProduct.smul_tmul _ _ _)
  · rintro ⟨⟨i,k⟩,hi⟩ _ hn
    have hne : i ≠ p := by
      intro he
      subst i
      dsimp at hi
      have : k = q := by omega
      subst k
      exact hn rfl
    apply Finset.sum_eq_zero
    intro j _
    have hz : extracted X hi ((F k).l j) ((F k).kills j) (extZ rfl a b) = 0 := by
      apply Subtype.ext
      exact extract_other hi rfl _ (a.val.smulRight b.val) hne
    rw [hz,map_zero,map_zero,map_zero]
  · simp

lemma expand_rows {n : ℕ} (v : Tot R X Y n) :
    ∑ i : Diagonal n, put i.property (rows R X Y n v i) = v := by
  apply (rows R X Y n).injective
  rw [map_sum]
  simp only [rows_put, Finset.univ_sum_single]

def rebuilt {n : ℕ} (z : T R X Y n) : T R X Y n :=
  ∑ i : Diagonal n, ∑ j : J,
    extZ i.property (extracted X i.property ((F i.val.2).l j) ((F i.val.2).kills j) z)
      ((F i.val.2).b j)

lemma rebuild_row {p q n : ℕ} (h : p+q=n) (z : T R X Y n) :
    ∑ j : J, (extZ h (extracted X h ((F q).l j) ((F q).kills j) z) ((F q).b j)).val =
      liftEnd X (fun q => ((e.hom ≫ e.inv).f q).hom) n
        (put h (rows R X Y n z.val ⟨(p,q),h⟩)) := by
  rw [liftEnd, foldRows_put, LinearMap.comp_apply, LinearMap.compRight_apply]
  change ∑ j : J, put h ((extract X h ((F q).l j) z.val).smulRight ((F q).b j).val) = _
  simp_rw [← putL_apply, ← map_sum]
  congr 1
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  exact (F q).sum _

lemma rebuilt_val {n : ℕ} (z : T R X Y n) :
    (rebuilt F z).val = liftEnd X (fun q => ((e.hom ≫ e.inv).f q).hom) n z.val := by
  refine Eq.trans ?_ (congrArg (liftEnd X (fun q => ((e.hom ≫ e.inv).f q).hom) n)
    (expand_rows z.val))
  rw [map_sum]
  simp only [rebuilt, Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact rebuild_row F i.property z

lemma assemble_back (c : NaturalCohomologyRing.{u,w} R) (n : ℕ)
    (P : T R X Y n →ₗ[R] H R (productSpace X Y) n)
    (ker : ∀ z, P z = 0 ↔ ∃ b, prev R X Y n b = z.val)
    (rep : ∀ p q (h : p+q=n) (a : Z R X p) (b : Z R Y q),
        P (extZ h a b) = h ▸ cross R X Y c p q (cl R X p a) (cl R Y q b))
    (z : T R X Y n) : assemble R X Y c n (backMap F X n z) = P z := by
  have hr : P (rebuilt F z) = P z := by
    symm
    rw [← sub_eq_zero, ← map_sub, ker]
    obtain ⟨b,hb⟩ := project_cycle e n z.val z.property
    refine ⟨b, ?_⟩
    rw [Submodule.coe_sub, rebuilt_val]
    exact (eq_sub_iff_add_eq.mpr hb.symm)
  rw [← hr]
  simp only [backMap, rebuilt, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  apply Finset.sum_congr rfl
  rintro ⟨⟨p,q⟩,h⟩ _
  dsimp at h
  subst n
  apply Finset.sum_congr rfl
  intro j _
  rw [rep]
  exact assemble_pure c p q _ _

lemma descend {S M N : Type*} [AddCommGroup S] [AddCommGroup M] [AddCommGroup N]
    [Module R S] [Module R M] [Module R N] (f : S →ₗ[R] M) (g : S →ₗ[R] N)
    (h : Function.Surjective f) (hg : f.ker ≤ g.ker) :
    ∃ k : M →ₗ[R] N, ∀ z, k (f z) = g z := by
  exact ⟨f.liftOfSurjective h ⟨g,hg⟩,fun _ => LinearMap.equivOfSurjective_apply h hg⟩

set_option maxHeartbeats 500000
/-- The external product is a linear equivalence in each total degree. -/
theorem kunneth : Expected.kunneth.{u,w} := by
  intro R _ X Y _ _ h₁ h₂
  obtain ⟨s⟩ := splitFiber R Y
  obtain ⟨J,inst,fr⟩ := frames s
  let F : ∀ q, Frame (J := J) s q := fun q => (fr q).some
  refine ⟨DCup.products.{u,w}.2.1 R, fun c n => ?_⟩
  obtain ⟨P,hP,ker,rep⟩ := productClasses R X Y c n
  let A := assemble R X Y c n
  let B := backMap F X n
  have hk : P.ker ≤ B.ker := by
    intro z hz
    obtain ⟨b,hb⟩ := (ker z).mp hz
    exact backMap_boundary F z b hb
  obtain ⟨G,hg⟩ := descend (R := R) (S := T R X Y n) (M := H R (productSpace X Y) n)
    (N := SumH R X Y n) P B hP hk
  have left : G.comp A = LinearMap.id := by
    apply DirectSum.linearMap_ext
    rintro ⟨⟨p,q⟩,h⟩
    dsimp at h
    subst n
    apply TensorProduct.ext
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    obtain ⟨a,rfl⟩ := cl_surj R X p a
    obtain ⟨b,rfl⟩ := cl_surj R Y q b
    let i := DirectSum.lof R _ (Piece R X Y (p+q)) ⟨(p,q),rfl⟩
    change G (assemble R X Y c (p+q) (i (cl R X p a ⊗ₜ[R] cl R Y q b))) = _
    unfold i
    rw [assemble_pure, ← show P (extZ rfl a b) = cross R X Y c p q (cl R X p a) (cl R Y q b) from rep p q rfl a b, hg]
    exact backMap_extZ F p q a b
  have bij : Function.Bijective A := by
    constructor
    · exact Function.LeftInverse.injective (g := G) (fun x => LinearMap.congr_fun left x)
    · intro y
      obtain ⟨z,rfl⟩ := hP y
      exact ⟨B z, assemble_back F c n P ker rep z⟩
  refine ⟨LinearEquiv.ofBijective A bij, ?_⟩
  intro p q h a b
  subst n
  exact assemble_pure c p q a b

end JointTopology.BLerayKunneth
