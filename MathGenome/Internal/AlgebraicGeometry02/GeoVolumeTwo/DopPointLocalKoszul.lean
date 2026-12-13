import Mathlib.Analysis.Normed.Operator.Prod
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopSpencer
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopPointLocalKoszul
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Koszul.SelfDuality
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Koszul.NullHomotopy

/-!
# Local Koszul calculation for the point module

The coefficient comparisons use additive maps so that the same signed
formulas apply both to the ring of sections and to analytic germs.
On the complement of the point, wedge by a reciprocal times a basis
vector contracts the chain complex. Precomposition contracts its dual.

At the point, the initial coordinate ideals are the kernels of restriction
to the corresponding coordinate planes. We prove the division step by
telescoping each homogeneous multilinear term and bounding the resulting
series. Regularity then follows by cancellation on each plane.
-/

noncomputable section
open CategoryTheory TopologicalSpace
namespace GeoVolumeTwo.DopPointLocalKoszul
open AnalyticD Spencer.Hol AdvCommAlg.Koszul
open Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {T : TopCat.{0}} {n q : ℕ} {U V : Opens T} {H : Functions T}
  {R : Type} [CommRing R]

def ringOfSections (H : Functions T) (U : Opens T) : Subalgebra ℂ (U → ℂ) where
  carrier := Set.range (H.ev U)
  add_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨_,map_add _ a b⟩
  mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨_,H.product a b⟩
  zero_mem' := ⟨_,map_zero _⟩
  one_mem' := ⟨_,H.unit U⟩
  algebraMap_mem' c := ⟨c • H.one U, by rw [map_smul,H.unit,Algebra.smul_def,mul_one]⟩

def asRing (H : Functions T) (U : Opens T) :
    Sec H.F U ≃ₗ[ℂ] ringOfSections H U :=
  LinearEquiv.ofInjective (H.ev U) (H.faithful U)

lemma asRing_mul (f g : Sec H.F U) :
    asRing H U (H.mul f g) = asRing H U f * asRing H U g :=
  Subtype.ext (H.product f g)

abbrev Ext (x : List R) (q : ℕ) := ⋀[R]^q (Fin x.length → R)

def wedges (x : List R) (q : ℕ) :=
  (listBasis x q).reindex Set.powersetCard.ofFinEmbEquiv.symm

lemma wedges_apply (x : List R) (I : Index x.length q) :
    wedges x q I = exteriorPower.ιMulti R q (Pi.basisFun R (Fin x.length) ∘ I) := by
  simp only [wedges, Module.Basis.reindex_apply, Equiv.symm_symm,
    listBasis_apply, exteriorPower.ιMulti_family, Equiv.symm_apply_apply]

lemma diff_wedges (x : List R) (I : Index x.length (q+1)) :
    differential (listForm x) q (wedges x (q+1) I) =
      ∑ j, (-1 : ℤ)^j.val • (x.get (I j) • wedges x q (delete I j)) := by
  apply Subtype.ext
  rw [differential_coe,wedges_apply,exteriorPower.ιMulti_apply_coe,contraction_formula,
    Submodule.coe_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.comp_apply,listForm_basis,← Int.cast_smul_eq_zsmul R,
    Int.cast_pow,Int.cast_neg,Int.cast_one,Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower,wedges_apply]
  rfl

def chains (x : List R) (q : ℕ) : (Index x.length q → R) ≃ₗ[R] Ext x q :=
  (wedges x q).equivFun.symm

def cochains (x : List R) (q : ℕ) : (Index x.length q → R) ≃ₗ[R] (Ext x q →ₗ[R] R) :=
  (wedges x q).constr R

section Algebraic
variable (φ : Sec H.F U →+ R)

def coeff (n q : ℕ) : Term H n U q →+ (Index n q → R) where
  toFun s i := φ (s i)
  map_zero' := by ext; exact map_zero φ
  map_add' s t := by ext; exact map_add φ _ _

lemma chains_single (x : List R) (I : Index x.length q) (s : Sec H.F U) :
    chains x q (coeff (H := H) φ _ _ (Pi.single I s)) = φ s • wedges x q I := by
  unfold chains
  rw [Module.Basis.equivFun_symm_apply,Finset.sum_eq_single I]
  · change φ (Pi.single (M := fun _ => Sec H.F U) I s I) • _ = _
    rw [Pi.single_eq_same]
  · intro J _ h
    change φ (Pi.single (M := fun _ => Sec H.F U) I s J) • _ = _
    rw [Pi.single_eq_of_ne h,map_zero,zero_smul]
  · simp

variable (x : List R) (y : Fin x.length → Sec H.F U)
  (hy : ∀ i s, φ (H.mul (y i) s) = x.get i * φ s)
include hy in
lemma chain_formula (s : Term H x.length U (q+1)) :
    chains x q (coeff (H := H) φ _ _ (chainBoundary H y s)) =
    differential (listForm x) q (chains x (q+1) (coeff (H := H) φ _ _ s)) := by
  conv_rhs => rw [chains,Module.Basis.equivFun_symm_apply,map_sum]
  unfold chainBoundary
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_sum,map_sum,map_smul,diff_wedges,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul,map_zsmul,chains_single,hy,smul_comm (coeff (H := H) φ _ _ s I),mul_smul]
  change _ = _ • (φ (s I) • _)
  rw [smul_comm (x.get (I j))]

include hy in
lemma cochain_formula (s : Term H x.length U q) :
    cochains x (q+1) (coeff (H := H) φ _ _ (cochainBoundary H y s)) =
    cochainDifferential _ x q (cochains x q (coeff (H := H) φ _ _ s)) := by
  apply (wedges x (q+1)).ext
  intro I
  change _ = cochains x q _ (differential _ _ _)
  rw [diff_wedges,map_sum,cochains,Module.Basis.constr_basis]
  change φ (∑ j, (-1 : ℤ)^j.val • H.mul (y (I j)) (s (delete I j))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul,hy,map_zsmul,map_smul,cochains,Module.Basis.constr_basis]
  rfl

def Square (H : Functions T) (b : Fin n → Sec H.F U) : Prop :=
  (∀ q (s : Term H n U (q+2)), chainBoundary H b (chainBoundary H b s) = 0) ∧
  (∀ q (s : Term H n U q), cochainBoundary H b (cochainBoundary H b s) = 0)

include hy in
lemma square_aux (inj : Function.Injective φ) : Square H y := by
  have hi (k) : Function.Injective (coeff (H := H) φ x.length k) :=
    fun _ _ h => funext fun i => inj (congrFun h i)
  constructor
  · intro q s
    apply hi q
    apply (chains x q).injective
    rw [chain_formula φ x y hy,chain_formula φ x y hy,map_zero,map_zero]
    exact LinearMap.congr_fun (differential_comp (listForm x) q) _
  · intro q s
    apply hi (q+2)
    apply (cochains x (q+2)).injective
    rw [cochain_formula φ x y hy,cochain_formula φ x y hy,map_zero,map_zero]
    exact LinearMap.congr_fun (cochainDifferential_comp R x q) _

lemma square (H : Functions T) (b : Fin n → Sec H.F U) : Square H b := by
  suffices ∀ (x : List (ringOfSections H U)) (h : n = x.length),
      (∀ i, x.get (Fin.cast h i) = asRing H U (b i)) → Square H b by
    apply this (List.ofFn fun i => asRing H U (b i)) (by simp)
    intro i
    simp
  intro x h hx
  subst n
  apply square_aux (asRing H U).toLinearMap.toAddMonoidHom x b _ (asRing H U).injective
  intro i s
  rw [show x.get i = _ from hx i]
  exact asRing_mul _ _

section Transfer
variable [Algebra ℂ R]
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
variable {p : ℕ} (E : Sec H.F U ≃ₗ[ℂ] R)

def changeCoeffs (n q : ℕ) : Term H n U q ≃ₗ[ℂ] (Index n q → R) :=
  LinearEquiv.piCongrRight fun _ => E

def transfer (F : (Index n p → R) ≃ₗ[R] A) (G : (Index n q → R) ≃ₗ[R] B)
    (L : A →ₗ[R] B) : Term H n U p →ₗ[ℂ] Term H n U q :=
  (changeCoeffs (H := H) E n q).symm.toLinearMap.comp
    (((G.symm.toLinearMap.comp (L.comp F.toLinearMap)).restrictScalars ℂ).comp
      (changeCoeffs (H := H) E n p).toLinearMap)

lemma transfer_apply (F : (Index n p → R) ≃ₗ[R] A) (G : (Index n q → R) ≃ₗ[R] B)
    (L : A →ₗ[R] B) (s : Term H n U p) :
    G (coeff (H := H) E.toLinearMap.toAddMonoidHom _ _ (transfer (H := H) E F G L s)) =
    L (F (coeff (H := H) E.toLinearMap.toAddMonoidHom _ _ s)) := by
  change G (changeCoeffs (H := H) E n q ((changeCoeffs (H := H) E n q).symm
    (G.symm (L (F (changeCoeffs (H := H) E n p s)))))) = _
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  rfl

lemma contraction_aux (hE : ∀ i s, E (H.mul (y i) s) = x.get i * E s)
    (v : Fin x.length → R) (hv : listForm x v = 1) : Contractible H y := by
  let f := E.toLinearMap.toAddMonoidHom
  have hi (k) : Function.Injective (coeff (H := H) f x.length k) :=
    fun _ _ h => funext fun i => E.injective (congrFun h i)
  refine ⟨fun q => transfer (H := H) E (chains x q) (chains x (q+1)) (leftWedge v q),
    fun q => transfer (H := H) E (cochains x (q+1)) (cochains x q) (cochainWedge R x v q),
    ?_,?_,?_,?_⟩
  · intro s
    apply hi 0
    apply (chains x 0).injective
    rw [chain_formula f x y hE,transfer_apply]
    rw [← LinearMap.comp_apply,wedge_identity_zero,hv,one_smul]
    rfl
  · intro q s
    apply hi (q+1)
    apply (chains x (q+1)).injective
    rw [map_add,map_add,chain_formula f x y hE,transfer_apply,transfer_apply,chain_formula f x y hE]
    rw [← LinearMap.comp_apply,← LinearMap.comp_apply (f := leftWedge v q),
      ← LinearMap.add_apply,wedge_identity_succ,hv,one_smul]
    rfl
  · intro s
    apply hi 0
    apply (cochains x 0).injective
    rw [transfer_apply,cochain_formula f x y hE]
    rw [← LinearMap.comp_apply,cochain_wedge_zero,hv,one_smul]
    rfl
  · intro q s
    apply hi (q+1)
    apply (cochains x (q+1)).injective
    rw [map_add,map_add,transfer_apply,cochain_formula f x y hE,cochain_formula f x y hE,transfer_apply]
    rw [← LinearMap.comp_apply,← LinearMap.comp_apply (f := cochainDifferential R x q),
      ← LinearMap.add_apply,cochain_wedge_succ,hv,one_smul]
    rfl

end Transfer

lemma contract_of_inverse (H : Functions T) (b : Fin n → Sec H.F U)
    (i : Fin n) (g : Sec H.F U) (hg : ∀ z : U, H.ev U g z * H.ev U (b i) z = 1) :
    Contractible H b := by
  suffices ∀ (x : List (ringOfSections H U)) (h : n = x.length),
      (∀ i, x.get (Fin.cast h i) = asRing H U (b i)) → Contractible H b by
    apply this (List.ofFn fun j => asRing H U (b j)) (by simp)
    intro j
    simp
  intro x h hx
  subst n
  refine contraction_aux x b (asRing H U) ?_
    (asRing H U g • Pi.basisFun (ringOfSections H U) (Fin x.length) i) ?_
  · intro j s
    rw [show x.get j = _ from hx j]
    exact asRing_mul _ _
  · rw [map_smul,listForm_basis,show x.get i = _ from hx i,smul_eq_mul]
    exact Subtype.ext (funext hg)

lemma primitive_of_contractible {b : Fin n → Sec H.F U} (hc : Contractible H b) :
    (∀ q (s : Term H n U (q+1)), chainBoundary H b s = 0 →
      ∃ t : Term H n U (q+2), chainBoundary H b t = s) ∧
    (∀ s : Term H n U 0, ∃ t : Term H n U 1, chainBoundary H b t = s) ∧
    (∀ q (s : Term H n U q), cochainBoundary H b s = 0 → Coboundary H b q s) := by
  obtain ⟨a,c,h0,h,k0,k⟩ := hc
  refine ⟨fun q s hs => ⟨a _ s,?_⟩,fun s => ⟨a 0 s,h0 s⟩,?_⟩
  · simpa only [hs,map_zero,add_zero] using h q s
  · intro q s hs
    cases q with
    | zero =>
      have u := k0 s
      rw [hs,map_zero] at u
      exact u.symm
    | succ q =>
      exact ⟨c q s,by simpa only [hs,map_zero,zero_add] using k q s⟩

open AdvCommAlg.Koszul.SelfDuality
variable (reg : AdvCommAlg.RegularSequence.RingRegular x)
include reg in
lemma chain_exact (a : Ext x (q+1)) (ha : differential (listForm x) q a = 0) :
    ∃ b, differential (listForm x) (q+1) b = a := by
  have h := listComplex_exactAt x reg.toIsWeaklyRegular (q+1) (by omega)
  rw [HomologicalComplex.exactAt_iff' _ (q+2) (q+1) q (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl),ShortComplex.moduleCat_exact_iff] at h
  have eq (r : ℕ) : ((listComplex x).d (r+1) r).hom = differential (listForm x) r := by
    simp [listComplex,complex]
  have hh : ((listComplex x).d (q+1) q).hom a = 0 := by rw [eq]; exact ha
  obtain ⟨b,hb⟩ := h a hh
  exact ⟨b,by rw [← eq]; exact hb⟩

include reg in
lemma cochain_exact (hne : q ≠ x.length) (a : Ext x q →ₗ[R] R)
    (ha : cochainDifferential R x q a = 0) :
    match q, a with
    | 0, u => u = 0
    | k+1, u => ∃ b, cochainDifferential R x k b = u := by
  have h : (SelfDuality.cochainComplex R x).ExactAt q :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
      (((ext_concentration x reg).1 q hne).of_iso (cohomologyExtIso R x reg q))
  have hp : (ComplexShape.up ℕ).prev q = q-1 := by
    cases q with
    | zero => exact ComplexShape.prev_eq_self' _ _ (by intro i h; change i+1=0 at h; omega)
    | succ k => exact ComplexShape.prev_eq' _ rfl
  rw [HomologicalComplex.exactAt_iff' _ (q-1) q (q+1) hp (ComplexShape.next_eq' _ rfl),ShortComplex.moduleCat_exact_iff] at h
  have eq (r : ℕ) : ((SelfDuality.cochainComplex R x).d r (r+1)).hom = cochainDifferential R x r := by
    exact LinearMap.ext (cochain_differential R x r)
  have hh : ((SelfDuality.cochainComplex R x).d q (q+1)).hom a = 0 := by rw [eq]; exact ha
  obtain ⟨b,hb⟩ := h a hh
  cases q with
  | zero =>
    change (SelfDuality.cochainComplex R x).d 0 0 b = a at hb
    rw [HomologicalComplex.shape _ _ _ (by intro u; change 0+1=0 at u; omega)] at hb
    exact hb.symm
  | succ q =>
    change ∃ b, cochainDifferential R x q b = a
    exact ⟨b,by rw [← eq]; exact hb⟩

lemma chain_zero (a : Index x.length 0 → R) (ha : ∀ I, a I ∈ listIdeal x) :
    ∃ b, differential (listForm x) 0 b = chains x 0 a := by
  let I : Index x.length 0 := OrderEmbedding.ofStrictMono Fin.elim0 (by intro i; exact Fin.elim0 i)
  obtain ⟨v,hv⟩ := ideal_preimage x (a I) (ha I)
  refine ⟨leftWedge v 0 (chains x 0 1),?_⟩
  rw [← LinearMap.comp_apply,wedge_identity_zero,hv,LinearMap.smul_apply,LinearMap.id_apply,
    ← map_smul]
  congr 1
  funext J
  have hj : J = I := by ext i; exact Fin.elim0 i
  simp [hj]

lemma cochain_top (a : Index x.length q → R) (hq : q = x.length)
    (ha : ∀ I, a I ∈ listIdeal x) :
    match q, a with
    | 0, u => cochains x 0 u = 0
    | k+1, u => ∃ b, cochainDifferential R x k b = cochains x (k+1) u := by
  have no (s : Ext x q →ₗ[R] R) : cochainDifferential R x q s = 0 := by
    have h : Subsingleton ((SelfDuality.cochainComplex R x).X (q+1)) :=
      cochain_bounded R x (q+1) (by omega)
    exact h.elim _ _
  have ex : ∃ I : Index x.length q, ∀ J : Index x.length q, J = I := by
    subst q
    refine ⟨OrderEmbedding.ofStrictMono id strictMono_id,fun J => ?_⟩
    ext i
    exact congrArg Fin.val (congrFun J.strictMono.eq_id i)
  obtain ⟨I,hI⟩ := ex
  obtain ⟨v,hv⟩ := ideal_preimage x (a I) (ha I)
  have hu : listForm x v • cochains x q 1 = cochains x q a := by
    rw [← map_smul,hv]
    congr 1
    funext J
    simp [hI J]
  cases q with
  | zero =>
    have h := LinearMap.congr_fun (cochain_wedge_zero R x v) (cochains x 0 1)
    rw [LinearMap.comp_apply,no,map_zero,LinearMap.smul_apply,LinearMap.id_apply,hu] at h
    exact h.symm
  | succ k =>
    have h := LinearMap.congr_fun (cochain_wedge_succ R x v k) (cochains x (k+1) 1)
    rw [LinearMap.add_apply,LinearMap.comp_apply,no,map_zero,zero_add,
      LinearMap.smul_apply,LinearMap.id_apply,hu] at h
    exact ⟨_,h⟩

end Algebraic
open Spencer.Coordinates Filter Topology
lemma delete_eq (I : Index n (q+1)) (j : Fin (q+1)) :
    delete I j = Spencer.omitIndex I j := rfl

section Chart
variable {e : OpenPartialHomeomorph T (Model n)}
  (a : Suitable H e) (u : Fin n → Sec H.F (domain e))
  (hu : ∀ i (z : domain e), H.ev _ (u i) z = e z.val i) (p : domain e)

include hu in
lemma value (h : V ≤ domain e) (i : Fin n) (z : V) :
    H.ev V (cut H h (centered H u p) i) z = e z.val i - e p.val i := by
  unfold cut centered
  rw [H.natural,map_sub,Pi.sub_apply,map_smul,Pi.smul_apply,H.unit,Pi.one_apply,
    smul_eq_mul,mul_one,hu,hu]

include a hu in
lemma away (z : domain e) (hz : z ≠ p) :
    ∃ W : Opens T, ∃ k : W ≤ domain e, z.val ∈ W ∧
      ∀ V : Opens T, ∀ h : V ≤ W, Contractible H (cut H (h.trans k) (centered H u p)) := by
  have en : e z.val ≠ e p.val :=
    fun r => hz (Subtype.ext (e.injOn z.property p.property r))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp en
  let f : Model n → ℂ := fun w => w i - e p.val i
  have af (w) : AnalyticAt ℂ f w :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _).sub
      analyticAt_const
  have h : ∀ᶠ t in 𝓝 z.val, f (e t) ≠ 0 :=
    (e.continuousAt z.property).eventually
      ((af _).continuousAt.eventually_ne (sub_ne_zero.mpr hi))
  obtain ⟨w,hw,wo,zw⟩ := mem_nhds_iff.mp (inter_mem (e.open_source.mem_nhds z.property) h)
  let W : Opens T := ⟨w,wo⟩
  have k : W ≤ domain e := fun _ ht => (hw ht).1
  refine ⟨W,k,zw,?_⟩
  intro V l
  obtain ⟨g,hg⟩ := (a V (l.trans k) (fun t => (f t)⁻¹)).mpr
    (fun t => (af _).inv (hw (l t.property)).2)
  apply contract_of_inverse H _ i g
  intro t
  rw [hg,value u hu p]
  exact inv_mul_cancel₀ (hw (l t.property)).2
end Chart
open scoped NNReal ENNReal
section Difference
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def pick {m : ℕ} (i : Fin (m+1)) (j : Fin m) : E × E →L[ℂ] E :=
  if i.succAbove j < i then ContinuousLinearMap.fst ℂ E E else ContinuousLinearMap.snd ℂ E E

/-- Insert the direction at each possible position, using the first input
before that position and the second input afterwards. -/
def divided (P : FormalMultilinearSeries ℂ E ℂ) (v : E) :
    FormalMultilinearSeries ℂ (E × E) ℂ := fun m =>
  ∑ i : Fin (m+1), ((P (m+1)).curryMid i v).compContinuousLinearMap (pick i)

lemma radius_divided (P : FormalMultilinearSeries ℂ E ℂ) (v : E) (h : 0 < P.radius) :
    0 < (divided P v).radius := by
  obtain ⟨C,r,hC,hr,b⟩ := P.shift.le_mul_pow_of_radius_pos (by rwa [P.radius_shift])
  let t : ℝ≥0 := ⟨(2*r)⁻¹,by positivity⟩
  have ht : 0 < t := by change (0:ℝ) < (2*r)⁻¹; positivity
  refine lt_of_lt_of_le (ENNReal.coe_pos.mpr ht)
    ((divided P v).le_radius_of_bound (C*‖v‖) ?_)
  intro m
  have bound : ‖divided P v m‖ ≤ (2:ℝ)^m * (C*r^m*‖v‖) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin (m+1), C*r^m*‖v‖ := by
        apply Finset.sum_le_sum
        intro i _
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        have pp : ∏ j : Fin m, ‖(pick i j : E × E →L[ℂ] E)‖ ≤ 1 :=
          by
            rw [← Finset.prod_const_one (s := Finset.univ (α := Fin m)) (M := ℝ)]
            apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            intro j _
            unfold pick
            split
            · exact ContinuousLinearMap.norm_fst_le ..
            · exact ContinuousLinearMap.norm_snd_le ..
        refine (mul_le_of_le_one_right (norm_nonneg _) pp).trans ?_
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [ContinuousMultilinearMap.norm_curryMid]
        gcongr
        simpa [FormalMultilinearSeries.shift] using b m
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        gcongr
        exact_mod_cast Nat.lt_two_pow_self
  refine (mul_le_mul_of_nonneg_right bound (pow_nonneg t.coe_nonneg _)).trans_eq ?_
  change _ * ((2*r)⁻¹)^m = _
  rw [inv_pow,mul_pow]
  field_simp

lemma divided_term (P : FormalMultilinearSeries ℂ E ℂ) (v u w : E) (c : ℂ)
    (hc : u-w = c • v) (m : ℕ) :
    P (m+1) (fun _ => u) - P (m+1) (fun _ => w) =
    c * divided P v m (fun _ => (u,w)) := by
  have h := (P (m+1)).toMultilinearMap.map_sub_map_piecewise (fun _ => u) (fun _ => w) Finset.univ
  simp only [Finset.piecewise_univ,Finset.mem_univ,true_implies,
    ContinuousMultilinearMap.coe_coe] at h
  rw [h,divided,sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,← smul_eq_mul,
    ← smul_apply,← map_smul,ContinuousMultilinearMap.curryMid_apply]
  congr 1
  funext j
  cases j using i.succAboveCases with
  | x => simp [hc]
  | p j => simp [pick,Ne.symm (Fin.succAbove_ne i j)]; split <;> rfl


lemma analytic_divide {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x)
    (v : E) (A : E → E) (hA : AnalyticAt ℂ A x) (hx : A x = x)
    (c : E → ℂ) (hc : ∀ y, y - A y = c y • v) :
    ∃ g : E → ℂ, AnalyticAt ℂ g x ∧ ∀ᶠ y in 𝓝 x, f y - f (A y) = c y * g y := by
  obtain ⟨P,hP⟩ := hf
  have hQ := (divided P v).hasFPowerSeriesOnBall (radius_divided _ _ hP.radius_pos)
  let B (y : E) := (y-x,A y-x)
  have hB : AnalyticAt ℂ B x :=
    (analyticAt_id.sub analyticAt_const).prod (hA.sub analyticAt_const)
  have eB : B x = 0 := by simp [B,hx]
  refine ⟨(divided P v).sum ∘ B, ?_,?_⟩
  · exact AnalyticAt.comp (show AnalyticAt ℂ (divided P v).sum (B x) by
      rw [eB]; exact hQ.analyticAt) hB
  have ha : Tendsto A (𝓝 x) (𝓝 x) := by simpa only [ContinuousAt,hx] using hA.continuousAt
  have hb : Tendsto B (𝓝 x) (𝓝 0) := eB ▸ hB.continuousAt
  filter_upwards [hP.eventually_hasSum_sub,ha.eventually hP.eventually_hasSum_sub,
    hb.eventually hQ.eventually_hasSum] with y hy hz h
  rw [zero_add] at h
  have d := (hasSum_nat_add_iff' 1).mpr (hy.sub hz)
  rw [Finset.sum_range_one,show P 0 (fun _ => y-x) = P 0 (fun _ => A y-x) from
    congrArg _ (Subsingleton.elim _ _),sub_self,sub_zero] at d
  apply d.unique
  convert h.mul_left (c y) using 1 <;> try rfl
  funext m
  exact divided_term P v _ _ _ (by rw [sub_sub_sub_cancel_right,hc]) m

end Difference

namespace LocalRing
open GeoVolumeTwo.Spencer.Coordinates
variable {n : ℕ} (x : Model n)

def germs : Subring (Germ (𝓝 x) ℂ) where
  carrier := {r | ∃ f : Model n → ℂ, AnalyticAt ℂ f x ∧ (f : Germ (𝓝 x) ℂ) = r}
  add_mem' := by rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩; exact ⟨_,hf.add hg,rfl⟩
  mul_mem' := by rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩; exact ⟨_,hf.mul hg,rfl⟩
  neg_mem' := by rintro _ ⟨f,hf,rfl⟩; exact ⟨_,hf.neg,rfl⟩
  one_mem' := ⟨fun _ => 1,analyticAt_const,rfl⟩
  zero_mem' := ⟨fun _ => 0,analyticAt_const,rfl⟩

def germ (f : Model n → ℂ) (hf : AnalyticAt ℂ f x) : germs x := ⟨f,f,hf,rfl⟩

lemma rep (a : germs x) : ∃ f hf, germ x f hf = a := by
  obtain ⟨f,hf,h⟩ := a.property
  exact ⟨f,hf,Subtype.ext h⟩

def y (i : Fin n) : germs x :=
  germ x (fun z => z i - x i)
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt x).sub
      analyticAt_const)

def coords := List.ofFn (y x)

def plane (k : ℕ) (z : Model n) := ∀ i : Fin n, i.val < k → z i = x i

def J (k : ℕ) : Ideal (germs x) := Ideal.ofList ((coords x).take k)

lemma mem_take (k : ℕ) (a : germs x) : a ∈ (coords x).take k ↔
    ∃ i : Fin n, i.val < k ∧ y x i = a := by
  rw [List.mem_take_iff_getElem]
  simp only [coords,List.length_ofFn,List.getElem_ofFn]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨⟨i,by omega⟩,by simp; omega,rfl⟩
  · rintro ⟨i,h,rfl⟩
    exact ⟨i.val,by omega,rfl⟩

lemma vanish (k : ℕ) (a : germs x) (ha : a ∈ J x k) :
    ∀ f hf, germ x f hf = a → ∀ᶠ z in 𝓝 x, plane x k z → f z = 0 := by
  change a ∈ Submodule.span (↥(germs x)) {b | b ∈ (coords x).take k} at ha
  induction ha using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨i,hi,rfl⟩ := (mem_take x k b).mp hb
    intro f hf h
    have t : f =ᶠ[𝓝 x] fun z => z i - x i := Germ.coe_eq.mp (congrArg Subtype.val h)
    filter_upwards [t] with z hz h
    exact hz.trans (sub_eq_zero.mpr (h i hi))
  | zero =>
    intro f hf h
    exact (show f =ᶠ[𝓝 x] fun _ => 0 from Germ.coe_eq.mp (congrArg Subtype.val h)).mono
      fun _ he _ => he
  | add a b _ _ ia ib =>
    obtain ⟨u,hu,rfl⟩ := rep x a
    obtain ⟨v,hv,rfl⟩ := rep x b
    intro f hf h
    have t : f =ᶠ[𝓝 x] u+v := Germ.coe_eq.mp (congrArg Subtype.val h)
    filter_upwards [t,ia _ _ rfl,ib _ _ rfl] with z hz ha hb h
    rw [hz,Pi.add_apply,ha h,hb h,add_zero]
  | smul a b _ ib =>
    obtain ⟨u,hu,rfl⟩ := rep x a
    obtain ⟨v,hv,rfl⟩ := rep x b
    intro f hf h
    have t : f =ᶠ[𝓝 x] u*v := Germ.coe_eq.mp (congrArg Subtype.val h)
    filter_upwards [t,ib _ _ rfl] with z hz hb h
    rw [hz,Pi.mul_apply,hb h,mul_zero]

lemma divide {k : ℕ} (hk : k ≤ n) {f : Model n → ℂ} (hf : AnalyticAt ℂ f x)
    (h : ∀ᶠ z in 𝓝 x, plane x k z → f z = 0) : germ x f hf ∈ J x k := by
  induction k generalizing f with
  | zero =>
    have r : germ x f hf = 0 := by
      apply Subtype.ext
      exact Germ.coe_eq.mpr (show f =ᶠ[𝓝 x] fun _ => 0 from
        h.mono fun z hz => hz fun i hi => False.elim (Nat.not_lt_zero _ hi))
    rw [r]
    exact Ideal.zero_mem _
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    let A (z : Model n) := z - (z i - x i) • axis i
    have a : AnalyticAt ℂ A x := analyticAt_id.sub
      ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt x).sub
        analyticAt_const).smul analyticAt_const)
    have ax : A x = x := by simp [A]
    have t : Tendsto A (𝓝 x) (𝓝 x) := by simpa only [ContinuousAt,ax] using a.continuousAt
    obtain ⟨g,hg,r⟩ := analytic_divide hf (axis i) A a ax (fun z => z i-x i)
      (by intro z; simp [A])
    have hf' : AnalyticAt ℂ (f ∘ A) x := (show AnalyticAt ℂ f (A x) by rwa [ax]).comp a
    have m : germ x (f ∘ A) hf' ∈ J x k := by
      apply ih (by omega)
      filter_upwards [t.eventually h] with z hz hplane
      apply hz
      intro j hj
      by_cases b : j = i
      · subst j; simp [A,axis]
      · have jl : j.val < k := lt_of_le_of_ne (Nat.le_of_lt_succ hj)
          (fun he => b (Fin.ext he))
        simp [A,axis,b,hplane j jl]
    have le : J x k ≤ J x (k+1) := by
      apply Ideal.span_mono
      intro b hb
      obtain ⟨j,hj,rfl⟩ := (mem_take x k b).mp hb
      exact (mem_take _ _ _).mpr ⟨j,by omega,rfl⟩
    have b : y x i ∈ J x (k+1) :=
      Ideal.subset_span ((mem_take x _ _).mpr ⟨i,Nat.lt_succ_self _,rfl⟩)
    have eq : germ x f hf - germ x (f ∘ A) hf' = y x i * germ x g hg :=
      Subtype.ext (Germ.coe_eq.mpr (show f - f ∘ A =ᶠ[𝓝 x] (fun z => z i-x i)*g from r))
    rw [← sub_add_cancel (germ x f hf) (germ x (f ∘ A) hf'),eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ b) (le m)

lemma cancel (i : Fin n) (a : germs x) (h : y x i * a ∈ J x i.val) : a ∈ J x i.val := by
  obtain ⟨f,hf,rfl⟩ := rep x a
  have hy : AnalyticAt ℂ (fun z : Model n => z i - x i) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt x).sub
      analyticAt_const
  have hv := vanish x _ _ h _ (hy.mul hf) rfl
  apply divide x i.isLt.le hf
  filter_upwards [eventually_eventually_nhds.mpr hv,hf.eventually_analyticAt] with z hz hfz hp
  by_contra hn
  have t := hz.and (hfz.continuousAt.eventually_ne hn)
  let B (c : ℂ) := z + c • axis i
  have bt : Tendsto B (𝓝[≠] 0) (𝓝 z) := by
    have b : Continuous B := by unfold B; fun_prop
    simpa [B] using b.continuousWithinAt (x := 0) (s := {0}ᶜ)
      |>.tendsto
  have ev : ∀ᶠ c in 𝓝[≠] (0 : ℂ), B c i = x i := by
    filter_upwards [bt.eventually t] with c hc
    have he : plane x i.val (B c) := by
      intro j hj
      simp [B,axis,show j ≠ i from ne_of_lt hj,hp j hj]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hc.1 he)).resolve_right hc.2)
  have e : ∀ᶠ c in 𝓝[≠] (0 : ℂ), z i + c = x i := by simpa [B,axis] using ev
  have eq : z i = x i :=
    sub_eq_zero.mp ((mul_eq_zero.mp (hz.self_of_nhds hp)).resolve_right hn)
  obtain ⟨c,hc,ne⟩ := (e.and self_mem_nhdsWithin).exists
  exact ne (by simpa [eq] using hc)

lemma regular : RingTheory.Sequence.IsRegular (↥(germs x)) (coords x) := by
  constructor
  · rw [RingTheory.Sequence.isWeaklyRegular_iff_Fin]
    intro i
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem,Ideal.smul_eq_mul,Ideal.mul_top]
    change ∀ a : germs x, (coords x).get i * a ∈ J x i.val → a ∈ J x i.val
    rw [show (coords x).get i = y x ⟨i.val,by simpa [coords] using i.isLt⟩ by simp [coords]]
    exact cancel x ⟨i.val,by simpa [coords] using i.isLt⟩
  · rw [Ideal.smul_eq_mul,Ideal.mul_top]
    intro h
    have m : (1 : germs x) ∈ J x n := by
      unfold J
      rw [List.take_of_length_le (by simp [coords]),← h]
      exact Submodule.mem_top
    have t := vanish x _ _ m (fun _ => 1) analyticAt_const rfl
    exact one_ne_zero (t.self_of_nhds fun _ _ => rfl)

end LocalRing

section GermMap
open LocalRing
variable {e : OpenPartialHomeomorph T (Model n)}
  (a : Suitable H e) (h : U ≤ domain e) (z : T) (hz : z ∈ U)

def atPoint (a : Suitable H e) (h : U ≤ domain e) {z : T} (hz : z ∈ U) :
    Sec H.F U →+ germs (e z) where
  toFun s := germ (e z) (expr e H s) (exprAnalytic a h s ⟨z,hz⟩)
  map_zero' := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (exprLocal h ⟨z,hz⟩ 0 (fun _ => 0) (by simp))
  map_add' s t := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (exprLocal h ⟨z,hz⟩ _ (expr e H s + expr e H t)
      (by intro w; rw [map_add,Pi.add_apply,Pi.add_apply,exprApply h s,exprApply h t]))

variable {z} {hz : z ∈ U}
include a h in
lemma atPoint_cut (k : V ≤ U) (hv : z ∈ V) (s : Sec H.F U) :
    atPoint a (k.trans h) hv (restrict H.F k s) = atPoint a h (k hv) s := by
  apply Subtype.ext
  exact Germ.coe_eq.mpr (exprLocal (k.trans h) ⟨z,hv⟩ _ (expr e H s)
    (by intro w; rw [H.natural]; exact (exprApply h s ⟨w.val,k w.property⟩).symm))

include a h in
lemma represent {ι : Type} [Finite ι] (hz : z ∈ U) (r : ι → germs (e z)) :
    ∃ V : Opens T, ∃ k : V ≤ U, ∃ hv : z ∈ V, ∃ s : ι → Sec H.F V,
      ∀ i, atPoint a (k.trans h) hv (s i) = r i := by
  choose f hf hr using fun i => rep (e z) (r i)
  have hh : ∀ᶠ w in 𝓝 (e z), ∀ i, AnalyticAt ℂ (f i) w :=
    eventually_all.mpr fun i => (hf i).eventually_analyticAt
  have t := (e.continuousAt (show z ∈ e.source from h hz)).eventually hh
  obtain ⟨w,hw,wo,zw⟩ := mem_nhds_iff.mp (inter_mem (U.isOpen.mem_nhds hz) t)
  let V : Opens T := ⟨w,wo⟩
  have k : V ≤ U := fun _ hu => (hw hu).1
  choose s hs using fun i => (a V (k.trans h) (f i)).mpr fun y => (hw y.property).2 i
  refine ⟨V,k,zw,s,fun i => ?_⟩
  rw [← hr i]
  exact Subtype.ext (Germ.coe_eq.mpr (exprLocal (k.trans h) ⟨z,zw⟩ _ _ (hs i)))

include a h in
lemma detect {ι : Type} [Finite ι] (hz : z ∈ U) (s t : ι → Sec H.F U)
    (hs : ∀ i, atPoint a h hz (s i) = atPoint a h hz (t i)) :
    ∃ V : Opens T, ∃ k : V ≤ U, z ∈ V ∧ cut H k s = cut H k t := by
  have hh : ∀ᶠ w in 𝓝 (e z), ∀ i, expr e H (s i) w = expr e H (t i) w :=
    eventually_all.mpr fun i => Germ.coe_eq.mp (congrArg Subtype.val (hs i))
  have d := (e.continuousAt (show z ∈ e.source from h hz)).eventually hh
  obtain ⟨w,hw,wo,zw⟩ := mem_nhds_iff.mp (inter_mem (U.isOpen.mem_nhds hz) d)
  let V : Opens T := ⟨w,wo⟩
  have k : V ≤ U := fun _ hu => (hw hu).1
  refine ⟨V,k,zw,?_⟩
  funext i
  apply H.faithful
  funext y
  unfold cut
  rw [H.natural,H.natural,← exprApply h (s i),← exprApply h (t i)]
  exact (hw y.property).2 i

include a h in
lemma atPoint_mem (hz : z ∈ U) (s : Sec H.F U) (hs : H.ev U s ⟨z,hz⟩ = 0) :
    atPoint a h hz s ∈ listIdeal (coords (e z)) := by
  have m : atPoint a h hz s ∈ J (e z) n := by
    apply LocalRing.divide _ le_rfl (exprAnalytic a h s ⟨z,hz⟩)
    exact Eventually.of_forall fun w hw => by
      rw [show w = e z from funext fun i => hw i i.isLt]
      exact (exprApply h s ⟨z,hz⟩).trans hs
  unfold J at m
  rw [List.take_of_length_le (by simp [coords])] at m
  exact m
end GermMap

variable {W : Opens T}
lemma cut_cut {ι : Type} (h : V ≤ U) (k : W ≤ V) (s : ι → Sec H.F U) :
    cut H k (cut H h s) = cut H (k.trans h) s :=
  funext fun i => Spencer.restrictTrans h k (s i)

lemma cut_zero {ι : Type} (h : V ≤ U) : cut H h (0 : ι → Sec H.F U) = 0 :=
  funext fun _ => map_zero _

lemma cut_chain (h : V ≤ U) (b : Fin n → Sec H.F U) (s : Term H n U (q+1)) :
    cut H h (chainBoundary H b s) = chainBoundary H (cut H h b) (cut H h s) := by
  funext J
  simp only [cut,chainBoundary,Finset.sum_apply,Pi.smul_apply,map_sum,map_zsmul]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases he : J = delete I j
  · subst J
    rw [Pi.single_eq_same,Pi.single_eq_same,Spencer.mulRes]
  · rw [Pi.single_eq_of_ne he,Pi.single_eq_of_ne he,map_zero]

lemma cut_cochain (h : V ≤ U) (b : Fin n → Sec H.F U) (s : Term H n U q) :
    cut H h (cochainBoundary H b s) = cochainBoundary H (cut H h b) (cut H h s) := by
  funext J
  simp only [cut,cochainBoundary,map_sum,map_zsmul,Spencer.mulRes]

def Primitives (H : Functions T) (b : Fin n → Sec H.F U) (z : U) (atCenter : Prop) : Prop :=
  (∀ q (s : Term H n U (q+1)), chainBoundary H b s = 0 →
    ∃ W : Opens T, ∃ k : W ≤ U, z.val ∈ W ∧
      ∃ t : Term H n W (q+2), chainBoundary H (cut H k b) t = cut H k s) ∧
  (∀ s : Term H n U 0, (atCenter → ∀ I, H.ev U (s I) z = 0) →
    ∃ W : Opens T, ∃ k : W ≤ U, z.val ∈ W ∧
      ∃ t : Term H n W 1, chainBoundary H (cut H k b) t = cut H k s) ∧
  (∀ q (s : Term H n U q), cochainBoundary H b s = 0 →
    (atCenter → q = n → ∀ I, H.ev U (s I) z = 0) →
    ∃ W : Opens T, ∃ k : W ≤ U, z.val ∈ W ∧
      Coboundary H (cut H k b) q (cut H k s))

/-- Lift exterior-power primitives in the germ ring to sections, then
shrink a second time to realize the differential equation. -/
lemma regular_primitives (b : Fin n → Sec H.F U) (z : U)
    (G : ∀ V : Opens T, V ≤ U → z.val ∈ V → Sec H.F V →+ R)
    (res : ∀ V (k : V ≤ U) (hv : z.val ∈ V) (s : Sec H.F U),
      G V k hv (restrict H.F k s) = G U le_rfl z.property s)
    (lift : ∀ (ι : Type) [Finite ι] (r : ι → R),
      ∃ V : Opens T, ∃ k : V ≤ U, ∃ hv : z.val ∈ V, ∃ s : ι → Sec H.F V,
        ∀ i, G V k hv (s i) = r i)
    (eq : ∀ V (k : V ≤ U) (hv : z.val ∈ V) (ι : Type) [Finite ι] (s t : ι → Sec H.F V),
      (∀ i, G V k hv (s i) = G V k hv (t i)) →
      ∃ W : Opens T, ∃ l : W ≤ V, z.val ∈ W ∧ cut H l s = cut H l t)
    (x : List R) (hn : n = x.length) (reg : RingTheory.Sequence.IsRegular R x)
    (mem : ∀ s : Sec H.F U, H.ev U s z = 0 → G U le_rfl z.property s ∈ listIdeal x)
    (mul : ∀ V (k : V ≤ U) (hv : z.val ∈ V) i s,
      G V k hv (H.mul (cut H k b i) s) = x.get (Fin.cast hn i) * G V k hv s) :
    Primitives H b z True := by
  subst n
  let g := G U le_rfl z.property
  have gm (i) (s) : g (H.mul (b i) s) = x.get i * g s := by
    have h := mul U le_rfl z.property i s
    have u : cut H (le_refl U) b i = b i := by
      apply H.faithful
      funext w
      exact H.natural le_rfl (b i) w
    rw [u] at h
    exact h
  have descend (q) (s : Term H x.length U q)
      (r : Ext x (q+1)) (hr : differential (listForm x) q r = chains x q (coeff (H := H) g _ _ s)) :
      ∃ W : Opens T, ∃ k : W ≤ U, z.val ∈ W ∧
        ∃ t : Term H x.length W (q+1), chainBoundary H (cut H k b) t = cut H k s := by
    obtain ⟨V,k,hv,t,ht⟩ := lift _ ((chains x (q+1)).symm r)
    have h : coeff (H := H) (G V k hv) _ _ (chainBoundary H (cut H k b) t) =
        coeff (H := H) (G V k hv) _ _ (cut H k s) := by
      apply (chains x q).injective
      rw [chain_formula _ _ _ (mul V k hv),
        show coeff (H := H) (G V k hv) _ _ t = _ from funext ht,
        LinearEquiv.apply_symm_apply,hr]
      exact congrArg (chains x q) (funext fun i => (res V k hv (s i)).symm)
    obtain ⟨W,l,hw,he⟩ := eq V k hv _ _ _ (congrFun h)
    rw [cut_chain,cut_cut,cut_cut] at he
    exact ⟨W,l.trans k,hw,cut H l t,he⟩
  refine ⟨?_,?_,?_⟩
  · intro q s hs
    obtain ⟨r,hr⟩ := chain_exact x reg (chains x (q+1) (coeff (H := H) g _ _ s))
      (by rw [← chain_formula g x b gm,hs,map_zero,map_zero])
    exact descend _ s r hr
  · intro s hs
    obtain ⟨r,hr⟩ := chain_zero x (coeff (H := H) g _ _ s) (fun i => mem _ (hs trivial i))
    exact descend 0 s r hr
  · intro q s hs he
    let r := coeff (H := H) g _ _ s
    have ex : match q, r with
      | 0, u => cochains x 0 u = 0
      | j+1, u => ∃ t, cochainDifferential R x j t = cochains x (j+1) u := by
      by_cases hq : q = x.length
      · have ht := cochain_top x r hq fun i => mem _ (he trivial hq i)
        cases q <;> exact ht
      · have hc := cochain_exact x reg hq (cochains x q r) (by
          unfold r
          rw [← cochain_formula g x b gm,hs,map_zero,map_zero])
        cases q <;> exact hc
    cases q with
    | zero =>
      have hr : r = 0 := (cochains x 0).injective (by rw [map_zero]; exact ex)
      obtain ⟨W,k,hw,hh⟩ := eq U le_rfl z.property _ s 0 (fun i => by
        rw [Pi.zero_apply,map_zero]; exact congrFun hr i)
      rw [cut_zero] at hh
      exact ⟨W,k,hw,hh⟩
    | succ q =>
      change ∃ t, cochainDifferential R x q t = cochains x (q+1) r at ex
      obtain ⟨u,hu⟩ := ex
      obtain ⟨V,k,hv,t,ht⟩ := lift _ ((cochains x q).symm u)
      have h : coeff (H := H) (G V k hv) _ _ (cochainBoundary H (cut H k b) t) =
          coeff (H := H) (G V k hv) _ _ (cut H k s) := by
        apply (cochains x (q+1)).injective
        rw [cochain_formula _ _ _ (mul V k hv),
          show coeff (H := H) (G V k hv) _ _ t = _ from funext ht,
          LinearEquiv.apply_symm_apply,hu]
        exact congrArg (cochains x (q+1)) (funext fun i => (res V k hv (s i)).symm)
      obtain ⟨W,l,hw,hh⟩ := eq V k hv _ _ _ (congrFun h)
      rw [cut_cochain,cut_cut,cut_cut] at hh
      exact ⟨W,l.trans k,hw,cut H l t,hh⟩

open LocalRing
section Center
variable {e : OpenPartialHomeomorph T (Model n)}
  (a : Suitable H e) (u : Fin n → Sec H.F (domain e))
  (hu : ∀ i (z : domain e), H.ev _ (u i) z = e z.val i) (p : domain e)

include a hu in
lemma centered_primitives (h : U ≤ domain e) (z : U) (hz : z.val = p.val) :
    Primitives H (cut H h (centered H u p)) z True := by
  refine regular_primitives _ _ (fun V k hv => atPoint a (k.trans h) hv) ?_ ?_ ?_
    (coords (e z.val)) (by simp [coords]) (LocalRing.regular _) (atPoint_mem a h z.property) ?_
  · intro V k hv s
    exact atPoint_cut a h k hv s
  · intro ι inst r
    exact represent a h z.property r
  · intro V k hv ι inst s t hs
    exact detect a (k.trans h) hv s t hs
  · intro V k hv i s
    rw [cut_cut,show (coords (e z.val)).get (Fin.cast (show n = (coords (e z.val)).length by
        simp [coords]) i) = LocalRing.y (e z.val) i by simp [coords]]
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    refine exprLocal (k.trans h) ⟨z.val,hv⟩ _ ((fun w => w i - e z.val i) * expr e H s) ?_
    intro w
    rw [H.product,Pi.mul_apply,value u hu p,Pi.mul_apply,exprApply (k.trans h) s,hz]

include a hu in
lemma all_primitives (h : U ≤ domain e) (z : U) :
    Primitives H (cut H h (centered H u p)) z (z.val = p.val) := by
  by_cases hz : z.val = p.val
  · rw [eq_true hz]
    exact centered_primitives a u hu p h z hz
  obtain ⟨W,k,hw,c⟩ := away a u hu p ⟨z.val,h z.property⟩ (fun he => hz (congrArg Subtype.val he))
  let V := U ⊓ W
  have l : V ≤ U := inf_le_left
  have hv : z.val ∈ V := ⟨z.property,hw⟩
  let b := cut H h (centered H u p)
  have hc : Contractible H (cut H l b) := by
    unfold b
    rw [cut_cut]
    exact c V inf_le_right
  obtain ⟨d,f,g⟩ := primitive_of_contractible hc
  refine ⟨fun q s hs => ⟨V,l,hv,d q (cut H l s) ?_⟩,
    fun s _ => ⟨V,l,hv,f _⟩,fun q s hs _ => ⟨V,l,hv,g q (cut H l s) ?_⟩⟩
  · rw [← cut_chain,show chainBoundary H b s = 0 from hs,cut_zero]
  · rw [← cut_cochain,show cochainBoundary H b s = 0 from hs,cut_zero]
end Center

lemma eval_chain (b : Fin n → Sec H.F U) (z : U) (hb : ∀ i, H.ev U (b i) z = 0)
    (s : Term H n U (q+1)) (J : Index n q) : H.ev U (chainBoundary H b s J) z = 0 := by
  simp only [chainBoundary,Finset.sum_apply,Pi.smul_apply,map_sum,map_zsmul]
  refine Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases he : J = delete I j
  · subst J
    rw [Pi.single_eq_same,H.product,Pi.mul_apply,hb,zero_mul,smul_zero]
  · rw [Pi.single_eq_of_ne he,map_zero,Pi.zero_apply,smul_zero]

lemma eval_coboundary (b : Fin n → Sec H.F U) (z : U) (hb : ∀ i, H.ev U (b i) z = 0)
    (s : Term H n U q) (hs : Coboundary H b q s) (J : Index n q) : H.ev U (s J) z = 0 := by
  cases q with
  | zero =>
    change s = 0 at hs
    rw [hs,Pi.zero_apply,map_zero,Pi.zero_apply]
  | succ q =>
    obtain ⟨t,rfl⟩ := hs
    simp only [cochainBoundary,map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply,H.product,
      Pi.mul_apply,hb,zero_mul,smul_zero,Finset.sum_const_zero]

theorem exactChart {e : OpenPartialHomeomorph T (Model n)} (a : Suitable H e)
    (u : Fin n → Sec H.F (domain e)) (hu : ∀ i (z : domain e), H.ev _ (u i) z = e z.val i)
    (p : domain e) : ExactChart H p (centered H u p) := by
  intro V h b
  have sq := square H b
  have pr (z : V) : Primitives H b z (z.val = p.val) := all_primitives a u hu p h z
  have zero (z : V) (hz : z.val = p.val) (W : Opens T) (k : W ≤ V) (hw : z.val ∈ W)
      (i : Fin n) : H.ev W (cut H k b i) ⟨z.val,hw⟩ = 0 := by
    unfold b
    rw [cut_cut,value u hu p]
    exact sub_eq_zero.mpr (congrArg (fun t => e t i) hz)
  refine ⟨sq.1,sq.2,fun q s hs z => (pr z).1 q s hs,
    fun s z => ⟨(pr z).2.1 s,?_⟩,fun q s hs z => ⟨(pr z).2.2 q s hs,?_⟩,?_⟩
  · rintro ⟨W,k,hw,t,ht⟩ hz I
    have he := eval_chain _ ⟨z.val,hw⟩ (zero z hz W k hw) t I
    rw [ht,cut,H.natural] at he
    exact he
  · rintro ⟨W,k,hw,ht⟩ hz _ I
    have he := eval_coboundary _ ⟨z.val,hw⟩ (zero z hz W k hw) _ ht I
    rw [cut,H.natural] at he
    exact he
  · intro z c
    exact ⟨c • H.one V,by rw [map_smul,H.unit,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]⟩

theorem localCalculation : LocalCalculation := by
  intro T H n e a U u hu p y
  exact ⟨exactChart a u hu p,away a u hu p⟩


/-- The two surviving terms each have a single index, also for n = 0.
Evaluation at that index is onto, with precisely the local boundaries as kernel. -/
theorem evaluationQuotients {p : U} {b : Fin n → Sec H.F U} (h : ExactChart H p b)
    (k : V ≤ U) (hp : p.val ∈ V) :
    let z : V := ⟨p.val,hp⟩
    let d := cut H k b
    (∀ s : Term H n V n, cochainBoundary H d s = 0) ∧
    (∃ I : Index n 0, Function.Surjective (fun s : Term H n V 0 => H.ev V (s I) z) ∧
      ∀ s : Term H n V 0, H.ev V (s I) z = 0 ↔
        ∃ W : Opens T, ∃ j : W ≤ V, z.val ∈ W ∧
          ∃ t : Term H n W 1, chainBoundary H (cut H j d) t = cut H j s) ∧
    (∃ I : Index n n, Function.Surjective (fun s : Term H n V n => H.ev V (s I) z) ∧
      ∀ s : Term H n V n, H.ev V (s I) z = 0 ↔
        ∃ W : Opens T, ∃ j : W ≤ V, z.val ∈ W ∧
          Coboundary H (cut H j d) n (cut H j s)) := by
  intro z d
  obtain ⟨_,_,_,h₀,hₙ,surj⟩ := h V k
  have topClosed (s : Term H n V n) : cochainBoundary H d s = 0 := by
    funext I
    have he := Fintype.card_le_of_injective I I.injective
    simp at he
  have onto (q : ℕ) (I : Index n q) :
      Function.Surjective (fun s : Term H n V q => H.ev V (s I) z) := by
    intro c
    obtain ⟨f,hf⟩ := surj z c
    exact ⟨fun _ => f,hf⟩
  let I : Index n 0 := OrderEmbedding.ofStrictMono Fin.elim0 (by intro i; exact Fin.elim0 i)
  let J : Index n n := OrderEmbedding.ofStrictMono id strictMono_id
  refine ⟨topClosed,⟨I,onto _ I,?_⟩,⟨J,onto _ J,?_⟩⟩
  · intro s
    refine Iff.trans ?_ (h₀ s z)
    refine ⟨fun he _ L => ?_,fun he => he rfl I⟩
    rw [show L = I by ext i; exact Fin.elim0 i]
    exact he
  · intro s
    refine Iff.trans ?_ (hₙ n s (topClosed s) z)
    refine ⟨fun he _ _ L => ?_,fun he => he rfl rfl J⟩
    rw [show L = J by ext i; exact congrArg Fin.val (congrFun L.strictMono.eq_id i)]
    exact he

/-- Specialization to the canonical chart coordinates of Spencer. -/
theorem coordinateCalculation {e : OpenPartialHomeomorph T (Model n)} (a : Suitable H e)
    (p : domain e) : ExactChart H p (centered H (coordinate a) p) :=
  exactChart a (coordinate a) (fun i => (coordExists a i).choose_spec) p

end GeoVolumeTwo.DopPointLocalKoszul
