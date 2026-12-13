import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.FieldTheory.IsAlgClosed.Basic
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SegreClosedImmersion
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZMT
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaProjectiveReduction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaComparisonDescent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETA03
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETAA04

universe u
section
open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.RepresentableProjectivePoints
open SchemeFoundations.LineBundleSpecs
open SchemeFoundations
open private pullTuple generates_of_cover cover_of_generates
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
noncomputable section
namespace GeoVolumeTwo.EtaProjectiveReduction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The coefficient list of a binary form after multiplication by a linear form. -/
def convolve {M : Type*} [AddZeroClass M] {n : ℕ} (f g : Fin (n+1) → M)
    (k : Fin (n+2)) : M :=
  Fin.lastCases (motive := fun _ => M) 0 f k + Fin.cases (motive := fun _ => M) 0 g k

lemma convolveNonzero {M N : Type*} [AddCommGroup M] [AddCommGroup N] {n : ℕ}
    (f g : Fin (n+1) → M) (v : M →+ N)
    (A : Fin 2 → Prop) (B : Fin (n+1) → Prop)
    (ha : ∃ i, A i) (hb : ∃ j, B j)
    (hf : ∀ j, v (f j) ≠ 0 ↔ A 0 ∧ B j) (hg : ∀ j, v (g j) ≠ 0 ↔ A 1 ∧ B j) :
    ∃ k, v (convolve f g k) ≠ 0 := by
  classical
  by_cases h : A 0
  · obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image (Finset.univ.filter B) Fin.val
      (by obtain ⟨j,hj⟩ := hb; exact ⟨j, by simp [hj]⟩)
    have hfj := (hf j).2 ⟨h,(Finset.mem_filter.mp hj).2⟩
    refine ⟨j.castSucc,?_⟩
    unfold convolve
    rw [Fin.lastCases_castSucc, map_add]
    suffices v (Fin.cases (motive := fun _ => M) 0 g j.castSucc) = 0 by rwa [this,add_zero]
    obtain ⟨j,hj'⟩ := j
    cases j with
    | zero => exact map_zero v
    | succ j =>
      let l : Fin (n+1) := ⟨j,by omega⟩
      change v (g l) = 0
      by_contra hn
      exact (Nat.not_succ_le_self j) (hmin l (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ((hg l).1 hn).2⟩))
  · obtain ⟨i,hi⟩ := ha
    have h1 : A 1 := by fin_cases i <;> first | exact hi | exact (h hi).elim
    obtain ⟨j,hj⟩ := hb
    refine ⟨j.succ,?_⟩
    unfold convolve
    rw [Fin.cases_succ, map_add]
    have hz (k : Fin (n+2)) : v (Fin.lastCases (motive := fun _ => M) 0 f k) = 0 := by
      refine Fin.lastCases ?_ (fun l => ?_) k
      · rw [Fin.lastCases_last,map_zero]
      · rw [Fin.lastCases_castSucc]
        exact not_not.mp (fun hn => h ((hf l).1 hn).1)
    rw [hz,zero_add]
    exact (hg j).2 ⟨h1,hj⟩

section Tuples
variable {X : Scheme.{u}} {n : ℕ}

/-- The coefficients are sections of the tensor product line. Their nonvanishing opens cover by reduction in each residue fiber. -/
def binaryProduct (a : Tuple X 1) (b : Tuple X n) : Tuple X (n+1) := by
  let L : LineBundle X := ⟨tensor a.line.val b.line.val,
    LineBundles.tensorIsLineBundle X _ _ a.line.property b.line.property⟩
  let f (i : Fin 2) (j : Fin (n+1)) : Γ(L.val, ⊤) :=
    tensorSection _ _ ⊤ (a.sectionAt i) (b.sectionAt j)
  refine ⟨L,convolve (f 0) (f 1),generates_of_cover L _ ?_⟩
  apply top_unique
  intro x _
  let v : Γ(L.val, ⊤) →+ residueFiber L.val x := {
    toFun := germInFiber x (show x ∈ (⊤ : X.Opens) from trivial)
    map_zero' := by simp [germInFiber,germ]
    map_add' := by intros; simp [germInFiber,germ] }
  have h (i : Fin 2) (j : Fin (n+1)) :
      v (f i j) ≠ 0 ↔ x ∈ nonvanishing (a.sectionAt i) ∧ x ∈ nonvanishing (b.sectionAt j) := by
    refine (LineBundles.nonvanishingFiber X L.val L.property ⊤ (f i j) x trivial).symm.trans ?_
    unfold f
    exact Iff.of_eq (congrArg (fun V : X.Opens => x ∈ V) (LineBundles.nonvanishing_tensor a.line.property b.line.property (a.sectionAt i) (b.sectionAt j)))
  have existsIndex {m : ℕ} (t : Tuple X m) : ∃ i, x ∈ nonvanishing (t.sectionAt i) :=
    TopologicalSpace.Opens.mem_iSup.mp ((cover_of_generates t).symm ▸
      (show x ∈ (⊤ : X.Opens) from trivial))
  obtain ⟨k,hk⟩ := convolveNonzero (f 0) (f 1) v _ _ (existsIndex a) (existsIndex b) (h 0) (h 1)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k,
    (LineBundles.nonvanishingFiber X L.val L.property ⊤ _ x trivial).2 hk⟩

open Specs.SchemeFoundations.RelativeProjectiveSpace
open private chartCoordinates_pullback from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open CategoryTheory.Limits

lemma existsBinaryMap (T : Scheme.{u}) (n : ℕ) (C : StandardCharts T 1)
    (D : StandardCharts T n) (E : StandardCharts T (n+1)) :
    let P := projectiveSpace T n
    let U := projectiveSpace P.left 1
    let R := Over.mk (U.hom ≫ P.hom)
    ∃ (l : R ⟶ projectiveSpace T 1) (a : Tuple U.left 1) (b : Tuple U.left n)
      (m : R ⟶ projectiveSpace T (n+1)),
      IsPullback l.left U.hom (projectiveSpace T 1).hom P.hom ∧
      HasChartCoordinates C a l ∧
      HasChartCoordinates D b (show R ⟶ P from Over.homMk U.hom rfl) ∧
      HasChartCoordinates E (binaryProduct a b) m := by
  intro P U R
  obtain ⟨H⟩ := RelativeProjectiveSpace.standardCharts P.left 1
  obtain ⟨_,k,_,_,_,_,hk,_⟩ := RelativeProjectiveSpace.baseChange P.hom 1 C H
  let l : R ⟶ projectiveSpace T 1 := Over.homMk k hk.w
  let r : R ⟶ P := Over.homMk U.hom rfl
  obtain ⟨a,_,ha⟩ := RepresentableProjectivePoints.universalTuple T 1 C
  obtain ⟨b,_,hb⟩ := RepresentableProjectivePoints.universalTuple T n D
  let a' := pullTuple l.left a
  let b' := pullTuple r.left b
  obtain ⟨m,hm,_⟩ := RepresentableProjectivePoints.chartMap E R (binaryProduct a' b')
  refine ⟨l,a',b',m,hk,?_,?_,hm⟩
  · simpa only [Category.comp_id] using chartCoordinates_pullback a (𝟙 _) ha l
  · simpa only [Category.comp_id] using chartCoordinates_pullback b (𝟙 _) hb r
end Tuples
section Polys
open scoped Classical
open Polynomial
variable {K : Type*} [Field K] {n : ℕ}
def prodVec (a : Fin 2 → K) (b : Fin (n+1) → K) :=
  convolve (fun j => a 0 * b j) (fun j => a 1 * b j)

def lin (a : Fin 2 → K) := C (a 0) + C (a 1) * X

lemma poly_prod (a : Fin 2 → K) (b : Fin (n+1) → K) :
    ofFn (n+2) (prodVec a b) = lin a * ofFn (n+1) b := by
  ext i
  rw [lin, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul]
  by_cases hi : i < n+2
  · rw [ofFn_coeff_eq_val_of_lt _ hi]
    let k : Fin (n+2) := ⟨i,hi⟩
    change prodVec a b k = a 0 * (ofFn (n+1) b).coeff k.val +
      a 1 * (X * ofFn (n+1) b).coeff k.val
    unfold prodVec convolve
    congr 1
    · generalize k = l
      refine Fin.lastCases ?_ (fun j => ?_) l
      · simp [ofFn_coeff_eq_zero_of_ge b (le_refl (n+1))]
      · simp [ofFn_coeff_eq_val_of_lt b j.isLt]
    · generalize k = l
      refine Fin.cases ?_ (fun j => ?_) l
      · simp
      · simp [coeff_X_mul,ofFn_coeff_eq_val_of_lt b j.isLt]
  · obtain _|i := i
    · omega
    rw [ofFn_coeff_eq_zero_of_ge (prodVec a b) (i := i+1) (by omega), ofFn_coeff_eq_zero_of_ge b (i := i+1) (by omega),
      coeff_X_mul, ofFn_coeff_eq_zero_of_ge b (i := i) (by omega)]
    simp

lemma lin_ne {a : Fin 2 → K} (ha : a ≠ 0) : lin a ≠ 0 := by
  intro e
  apply ha
  funext i
  fin_cases i
  · simpa [lin] using congrArg (fun p : K[X] => p.coeff 0) e
  · simpa [lin] using congrArg (fun p : K[X] => p.coeff 1) e

lemma poly_ne {m : ℕ} {b : Fin m → K} (hb : b ≠ 0) : ofFn m b ≠ 0 :=
  fun h => hb (injective_ofFn m (h.trans (map_zero _).symm))

lemma prod_ne {a : Fin 2 → K} {b : Fin (n+1) → K} (ha : a ≠ 0) (hb : b ≠ 0) :
    prodVec a b ≠ 0 := by
  intro e
  exact mul_ne_zero (lin_ne ha) (poly_ne hb) (by rw [← poly_prod,e,map_zero])

lemma factorVec [IsAlgClosed K] (z : Fin (n+2) → K) (hz : z ≠ 0) :
    ∃ (a : Fin 2 → K) (b : Fin (n+1) → K), a ≠ 0 ∧ b ≠ 0 ∧ prodVec a b = z := by
  let p := ofFn (n+2) z
  have hp : p ≠ 0 := poly_ne hz
  have hd : p.natDegree < n+2 := ofFn_natDegree_lt (by omega) z
  suffices ∃ (a : Fin 2 → K) (q : K[X]), q.natDegree < n+1 ∧ lin a * q = p by
    obtain ⟨a,q,hq,e⟩ := this
    have he : prodVec a (toFn (n+1) q) = z := by
      apply injective_ofFn
      rw [poly_prod,ofFn_comp_toFn_eq_id_of_natDegree_lt hq,e]
    refine ⟨a,_,?_,?_,he⟩
    · intro h
      exact hp (by rw [← e,h]; simp [lin])
    · intro h
      exact hp (by rw [← e,← ofFn_comp_toFn_eq_id_of_natDegree_lt hq,h,map_zero,mul_zero])
  by_cases h : p.natDegree < n+1
  · exact ⟨![1,0],p,h,by simp [lin]⟩
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p (by rw [degree_eq_natDegree hp]; exact_mod_cast (show p.natDegree ≠ 0 by omega))
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hx
  refine ⟨![-x,1],q,?_,by simpa [lin,sub_eq_add_neg,add_comm] using hq.symm⟩
  have hq' : q ≠ 0 := fun h => hp (by rw [hq,h,mul_zero])
  rw [hq,natDegree_mul (X_sub_C_ne_zero x) hq', natDegree_X_sub_C] at hd
  omega

lemma prod_scale (a : Fin 2 → K) (b : Fin (n+1) → K) (u v : K) :
    prodVec (u • a) (v • b) = (u*v) • prodVec a b := by
  funext i
  unfold prodVec convolve
  simp only [Pi.smul_apply, smul_eq_mul, mul_add]
  congr 1
  · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp; ring
  · refine Fin.cases ?_ (fun j => ?_) i <;> simp; ring

lemma prod_cancel (a : Fin 2 → K) (ha : a ≠ 0) {b c : Fin (n+1) → K}
    (e : prodVec a b = prodVec a c) : b = c := by
  have h := congrArg (ofFn (n+2)) e
  rw [poly_prod,poly_prod] at h
  exact injective_ofFn _ (mul_left_cancel₀ (lin_ne ha) h)

/-- The linear factor up to scale is either the factor at infinity or determined by a root of the dehomogenized polynomial. -/
lemma finiteFactors (z : Fin (n+2) → K) (hz : z ≠ 0) :
    ∃ S : Set (Fin 2 → K), S.Finite ∧ ∀ a b, prodVec a b = z →
      ∃ u : K, u ≠ 0 ∧ u • a ∈ S := by
  let p := ofFn (n+2) z
  refine ⟨insert ![1,0] ((fun x => ![-x,1]) '' (p.roots.toFinset : Set K)),
    (Set.Finite.image _ (Finset.finite_toSet _)).insert _, ?_⟩
  intro a b e
  have hp : p ≠ 0 := poly_ne hz
  have he : p = lin a * ofFn (n+1) b := by rw [← poly_prod,e]
  by_cases h : a 1 = 0
  · have h0 : a 0 ≠ 0 := fun h0 => hp (by rw [he]; simp [lin,h,h0])
    refine ⟨_,inv_ne_zero h0,Set.mem_insert_iff.mpr (.inl ?_)⟩
    funext i
    fin_cases i <;> simp [h,h0]
  let x := -((a 1)⁻¹ * a 0)
  have hx : p.IsRoot x := by
    rw [IsRoot.def,he,eval_mul]
    apply mul_eq_zero_of_left
    simp [lin,x,h]
  refine ⟨_,inv_ne_zero h,Set.mem_insert_iff.mpr (.inr ⟨x,?_,?_⟩)⟩
  · simpa [mem_roots hp] using hx
  · funext i
    fin_cases i <;> simp [x,h]
end Polys

section Coords
open Specs.SchemeFoundations.RelativeProjectiveSpace CategoryTheory.Limits
open private chart_hom_ext exists_chart_hom from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
variable {S Y : Scheme.{u}} {n : ℕ} {K : Type u} [Field K]
abbrev pt (K : Type u) [Field K] := Spec (CommRingCat.of K)
def ev (t : pt K ⟶ Y) (U : Y.Opens) (h : ⊤ ≤ t ⁻¹ᵁ U) : Γ(Y,U) →+* K :=
  (t.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom
variable (C : StandardCharts S n) (t : pt K ⟶ (projectiveSpace S n).left)
abbrev OnChart (i : Fin (n+1)) := ⊤ ≤ t ⁻¹ᵁ C.opens i
def vec {i : Fin (n+1)} (h : OnChart C t i) (j : Fin (n+1)) :=
  ev t _ h (C.coord i j)
lemma vec_self {i} (h : OnChart C t i) : vec C t h i = 1 := by
  simp [vec,C.self]
lemma vec_ne {i} (h : OnChart C t i) : vec C t h ≠ 0 :=
  fun e => one_ne_zero ((vec_self C t h).symm.trans (congrFun e i))
lemma onSome : ∃ i, OnChart C t i := by
  have e := t.iSup_preimage_eq_top C.cover
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (e.symm ▸
    (show (default : pt K) ∈ (⊤ : (pt K).Opens) from trivial))
  exact ⟨i, fun x _ => Subsingleton.elim (default : pt K) x ▸ hi⟩
lemma vec_overlap {i j} (h : OnChart C t i) (k : OnChart C t j) (l : Fin (n+1)) :
    vec C t k l * vec C t h j = vec C t h l := by
  have hk : ⊤ ≤ t ⁻¹ᵁ (C.opens i ⊓ C.opens j) := by
    rw [Scheme.Hom.preimage_inf]; exact le_inf h k
  have e := congrArg (t.appLE _ ⊤ hk) (C.overlap i j l)
  rw [map_mul, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      ← CommRingCat.comp_apply, t.map_appLE hk, t.map_appLE hk] at e
  exact (map_mul (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom _ _).symm.trans
    (congrArg (Scheme.ΓSpecIso (CommRingCat.of K)).hom e)

lemma onOfVec {i j} (h : OnChart C t i) (hj : vec C t h j ≠ 0) : OnChart C t j := by
  have hu : IsUnit (t.appLE _ ⊤ h (C.coord i j)) := by
    have hu := (isUnit_iff_ne_zero.mpr hj).map (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
    change IsUnit ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ((Scheme.ΓSpecIso (CommRingCat.of K)).hom _)) at hu
    simp at hu
    exact hu
  have e := Scheme.basicOpen_appLE t ⊤ (C.opens i) h (C.coord i j)
  rw [Scheme.basicOpen_of_isUnit _ hu, RelativeProjectiveSpace.standardCharts_overlapOpen,
    Scheme.Hom.preimage_inf, top_inf_eq] at e
  exact e.le.trans inf_le_right

/-- A nonzero homogeneous vector representing the given field point in some standard chart. -/
def Rep (x : Fin (n+1) → K) : Prop :=
  ∃ i, ∃ h : OnChart C t i, x i ≠ 0 ∧ ∀ j, x j = vec C t h j * x i

lemma repVec {i} (h : OnChart C t i) : Rep C t (vec C t h) :=
  ⟨i,h,by rw [vec_self]; exact one_ne_zero,fun j => by rw [vec_self C t h,mul_one]⟩

lemma realize (p : pt K ⟶ S) (x : Fin (n+1) → K) (hx : x ≠ 0) :
    ∃ t : pt K ⟶ (projectiveSpace S n).left, t ≫ (projectiveSpace S n).hom = p ∧ Rep C t x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  let r := fun j => (Scheme.ΓSpecIso (CommRingCat.of K)).inv (x j / x i)
  obtain ⟨t,h,ht,e⟩ := exists_chart_hom C i p r (by simp [r,hi])
  refine ⟨t,ht,i,h,hi,fun j => ?_⟩
  change x j = (Scheme.ΓSpecIso (CommRingCat.of K)).hom (t.appLE _ ⊤ h (C.coord i j)) * x i
  rw [e]
  simp [r,hi]

variable {C t}
lemma Rep.scale {x : Fin (n+1) → K} (h : Rep C t x) (a : K) (ha : a ≠ 0) :
    Rep C t (a • x) := by
  obtain ⟨i,hi,hx,e⟩ := h
  refine ⟨i,hi,mul_ne_zero ha hx,fun j => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [e j]; ring

lemma Rep.atChart {x : Fin (n+1) → K} (h : Rep C t x) {i} (hi : OnChart C t i) :
    x i ≠ 0 ∧ x = x i • vec C t hi := by
  obtain ⟨j,hj,hx,e⟩ := h
  have he : x = x i • vec C t hi := by
    funext k
    rw [e k, Pi.smul_apply,smul_eq_mul,e i,← vec_overlap C t hj hi k]
    ring
  refine ⟨fun hz => hx ?_,he⟩
  rw [hz,zero_smul] at he
  rw [he]; rfl

lemma Rep.unique {t' : pt K ⟶ (projectiveSpace S n).left} {x : Fin (n+1) → K}
    (h : Rep C t x) (k : Rep C t' x)
    (he : t ≫ (projectiveSpace S n).hom = t' ≫ (projectiveSpace S n).hom) : t = t' := by
  obtain ⟨i,hi,hx,e⟩ := h
  have hi' : OnChart C t' i := by
    obtain ⟨j,hj,_,e'⟩ := k
    exact onOfVec C t' hj (fun hz => hx (by rw [e' i,hz,zero_mul]))
  apply chart_hom_ext C i hi hi' he
  intro l
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).hom).injective
  change vec C t hi l = vec C t' hi' l
  apply mul_right_cancel₀ hx
  rw [← e,mul_comm]
  exact congrFun (k.atChart hi').2 l

end Coords

section Rel
open Specs.SchemeFoundations.RelativeProjectiveSpace CategoryTheory.Limits
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open private coordinate_on_smaller from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SegreClosedImmersion
open private tensorSection_smul isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private nonvanishing_frame from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private restrictModule_comp from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
variable {S Y : Scheme.{u}} {n : ℕ} {K : Type u} [Field K]

lemma mapConv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (F : A →+ B) (f g : Fin (n+1) → A) (k : Fin (n+2)) :
    F (convolve f g k) = convolve (fun j => F (f j)) (fun j => F (g j)) k := by
  unfold convolve
  rw [map_add]
  congr 1
  · refine Fin.lastCases ?_ (fun j => ?_) k <;> simp
  · refine Fin.cases ?_ (fun j => ?_) k <;> simp

lemma cancelSection {M : Y.Modules} (t : Γ(M,⊤)) {W : Y.Opens}
    (h : W ≤ nonvanishing t) :
    Function.Injective (fun r : Γ(Y,W) => r • restrictModule (V := W) le_top t) := by
  have e := (isIso_sectionMap_iff _).mp (nonvanishing_frame t) W h
  change Function.Bijective (fun r : Γ(Y,W) =>
    r • restrictModule h (restrictModule (V := nonvanishing t) le_top t)) at e
  simpa only [restrictModule_comp] using e.1

variable {C : StandardCharts S 1} {D : StandardCharts S n} {E : StandardCharts S (n+1)}
    {T : Over S} {a : Tuple T.left 1} {b : Tuple T.left n}
    {l : T ⟶ projectiveSpace S 1} {r : T ⟶ projectiveSpace S n}
    {m : T ⟶ projectiveSpace S (n+1)}

/-- Compare the three frames on their common domain by cancelling the tensor of the two input frames. -/
lemma localProduct (ha : HasChartCoordinates C a l) (hb : HasChartCoordinates D b r)
    (hm : HasChartCoordinates E (binaryProduct a b) m)
    {W : T.left.Opens} {i : Fin 2} {j : Fin (n+1)} {k : Fin (n+2)}
    (hi : W ≤ l.left ⁻¹ᵁ C.opens i) (hj : W ≤ r.left ⁻¹ᵁ D.opens j)
    (hk : W ≤ m.left ⁻¹ᵁ E.opens k) (z : Fin (n+2)) :
    let x := fun u => l.left.appLE _ W hi (C.coord i u)
    let y := fun v => r.left.appLE _ W hj (D.coord j v)
    let p := convolve (fun v => x 0 * y v) (fun v => x 1 * y v)
    p z = m.left.appLE _ W hk (E.coord k z) * p k := by
  intro x y p
  let M := tensor a.line.val b.line.val
  let t (u : Fin 2) (v : Fin (n+1)) : Γ(M, ⊤) :=
    tensorSection _ _ ⊤ (a.sectionAt u) (b.sectionAt v)
  let t₀ := restrictModule (V := W) le_top (t i j)
  let F : Γ(M,⊤) →+ Γ(M,W) := {
    toFun := restrictModule le_top
    map_zero' := by simp [restrictModule]
    map_add' := by intros; simp [restrictModule] }
  let G : Γ(T.left,W) →+ Γ(M,W) := {
    toFun := fun u => u • t₀
    map_zero' := zero_smul _ _
    map_add' := fun _ _ => add_smul _ _ _ }
  have h (u : Fin 2) (v : Fin (n+1)) : F (t u v) = G (x u * y v) := by
    have ht (u : Fin 2) (v : Fin (n+1)) :
        restrictModule (V := W) le_top (t u v) =
          tensorSection _ _ W (restrictModule le_top (a.sectionAt u))
            (restrictModule le_top (b.sectionAt v)) :=
      LineBundles.restrictSection_tensorSection (homOfLE le_top) _ _
    change restrictModule (V := W) le_top (t u v) =
      (x u * y v) • restrictModule (V := W) le_top (t i j)
    rw [ht,ht, coordinate_on_smaller ha i u hi,coordinate_on_smaller hb j v hj]
    exact tensorSection_smul W _ _ _ _
  have hp (u : Fin (n+2)) :
      restrictModule (V := W) le_top ((binaryProduct a b).sectionAt u) = p u • t₀ := by
    change F (convolve (t 0) (t 1) u) = G (convolve _ _ u)
    rw [mapConv,mapConv]
    simp only [h]
  have hw : W ≤ nonvanishing (t i j) := by
    have he : nonvanishing (t i j) = nonvanishing (a.sectionAt i) ⊓ nonvanishing (b.sectionAt j) :=
      LineBundles.nonvanishing_tensor a.line.property b.line.property _ _
    rw [he,(ha i).choose,(hb j).choose]
    exact le_inf hi hj
  apply cancelSection (t i j) hw
  change p z • t₀ = _ • t₀
  rw [mul_smul,← hp,← hp]
  exact coordinate_on_smaller hm k z hk

lemma ev_comp {Z : Scheme.{u}} (t : pt K ⟶ Y) (f : Y ⟶ Z)
    (W : Y.Opens) (h : ⊤ ≤ t ⁻¹ᵁ W) {U : Z.Opens} (hf : W ≤ f ⁻¹ᵁ U)
    (h' : ⊤ ≤ (t ≫ f) ⁻¹ᵁ U) (x : Γ(Z,U)) :
    ev t W h (f.appLE U W hf x) = ev (t ≫ f) U h' x := by
  change (Scheme.ΓSpecIso (CommRingCat.of K)).hom (t.appLE W ⊤ h (f.appLE U W hf x)) =
    (Scheme.ΓSpecIso (CommRingCat.of K)).hom ((t ≫ f).appLE U ⊤ h' x)
  apply congrArg (Scheme.ΓSpecIso (CommRingCat.of K)).hom
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

lemma productRep (ha : HasChartCoordinates C a l) (hb : HasChartCoordinates D b r)
    (hm : HasChartCoordinates E (binaryProduct a b) m) (t : pt K ⟶ T.left)
    {x : Fin 2 → K} {y : Fin (n+1) → K}
    (hx : Rep C (t ≫ l.left) x) (hy : Rep D (t ≫ r.left) y) :
    Rep E (t ≫ m.left) (prodVec x y) := by
  obtain ⟨i,hi⟩ := onSome C (t ≫ l.left)
  obtain ⟨j,hj⟩ := onSome D (t ≫ r.left)
  obtain ⟨k,hk⟩ := onSome E (t ≫ m.left)
  let W := (l.left ⁻¹ᵁ C.opens i ⊓ r.left ⁻¹ᵁ D.opens j) ⊓ m.left ⁻¹ᵁ E.opens k
  have h : ⊤ ≤ t ⁻¹ᵁ W := by
    unfold W
    rw [Scheme.Hom.preimage_inf,Scheme.Hom.preimage_inf]
    exact le_inf (le_inf hi hj) hk
  let p := prodVec (vec C _ hi) (vec D _ hj)
  have hp (z : Fin (n+2)) : p z = vec E _ hk z * p k := by
    have e := congrArg (ev t W h) (localProduct ha hb hm
      (i := i) (j := j) (k := k) (W := W)
      (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right z)
    dsimp only at e
    have hev (f g : Fin (n+1) → Γ(T.left,W)) (u : Fin (n+2)) :
        ev t W h (convolve f g u) = convolve (fun j => ev t W h (f j))
          (fun j => ev t W h (g j)) u := mapConv (ev t W h).toAddMonoidHom _ _ _
    simp only [hev,map_mul,ev_comp t l.left W h _ hi,ev_comp t r.left W h _ hj,
      ev_comp t m.left W h _ hk] at e
    exact e
  have hpk : p k ≠ 0 := by
    intro hz
    apply prod_ne (vec_ne C _ hi) (vec_ne D _ hj)
    funext u
    exact (hp u).trans (by rw [hz,mul_zero]; rfl)
  have hr : Rep E (t ≫ m.left) p := ⟨k,hk,hpk,hp⟩
  obtain ⟨hx',ex⟩ := hx.atChart hi
  obtain ⟨hy',ey⟩ := hy.atChart hj
  rw [ex,ey,prod_scale]
  exact hr.scale _ (mul_ne_zero hx' hy')

end Rel

section Fib
open Specs.SchemeFoundations.RelativeProjectiveSpace CategoryTheory.Limits
variable {S Y : Scheme.{u}} {n : ℕ} {K : Type u} [Field K]
variable {C : StandardCharts S 1} {D : StandardCharts S n} {E : StandardCharts S (n+1)}
    {T : Over S} {a : Tuple T.left 1} {b : Tuple T.left n}
    {l : T ⟶ projectiveSpace S 1} {r : T ⟶ projectiveSpace S n}
    {m : T ⟶ projectiveSpace S (n+1)}

/-- Normalize a lift so its coefficient product is exactly the requested vector. The linear factor then determines the second factor by cancellation. -/
lemma productPoints (ha : HasChartCoordinates C a l) (hb : HasChartCoordinates D b r)
    (hm : HasChartCoordinates E (binaryProduct a b) m)
    (sq : IsPullback l.left r.left (projectiveSpace S 1).hom (projectiveSpace S n).hom)
    [IsAlgClosed K] (g : pt K ⟶ (projectiveSpace S (n+1)).left) :
    (∃ t, t ≫ m.left = g) ∧ Finite {t // t ≫ m.left = g} := by
  classical
  obtain ⟨k,hk⟩ := onSome E g
  let z := vec E g hk
  have hz : z ≠ 0 := vec_ne E g hk
  let p := g ≫ (projectiveSpace S (n+1)).hom
  constructor
  · obtain ⟨x,y,hx,hy,e⟩ := factorVec z hz
    obtain ⟨u,hu,hxu⟩ := realize C p x hx
    obtain ⟨v,hv,hyv⟩ := realize D p y hy
    obtain ⟨t,ht,ht'⟩ := sq.exists_lift u v (hu.trans hv.symm)
    have hxt : Rep C (t ≫ l.left) x := ht.symm ▸ hxu
    have hyt : Rep D (t ≫ r.left) y := ht'.symm ▸ hyv
    have h := productRep ha hb hm t hxt hyt
    rw [e] at h
    refine ⟨t,h.unique (repVec E g hk) ?_⟩
    rw [Category.assoc,Over.w,← Over.w l,← Category.assoc,ht,hu]
  obtain ⟨A,hA,hfac⟩ := finiteFactors z hz
  let L := {t : pt K ⟶ T.left // t ≫ m.left = g}
  have lift (t : L) : ∃ (x : A) (y : Fin (n+1) → K), x.val ≠ 0 ∧
      Rep C (t.val ≫ l.left) x.val ∧ Rep D (t.val ≫ r.left) y ∧ prodVec x.val y = z := by
    obtain ⟨i,hi⟩ := onSome C (t.val ≫ l.left)
    obtain ⟨j,hj⟩ := onSome D (t.val ≫ r.left)
    let x := vec C _ hi
    let y := vec D _ hj
    let w := prodVec x y
    have hw : Rep E g w := by
      rw [← t.property]
      exact productRep ha hb hm t.val (repVec C _ hi) (repVec D _ hj)
    obtain ⟨h0,e⟩ := hw.atChart hk
    have he : prodVec x ((w k)⁻¹ • y) = z := by
      rw [← one_smul K x,prod_scale,one_mul]
      change (w k)⁻¹ • w = z
      exact (congrArg ((w k)⁻¹ • ·) e).trans (inv_smul_smul₀ h0 z)
    obtain ⟨u,hu,huA⟩ := hfac _ _ he
    refine ⟨⟨_,huA⟩,u⁻¹ • ((w k)⁻¹ • y),smul_ne_zero hu (vec_ne C _ hi),
      (repVec C _ hi).scale u hu, ((repVec D _ hj).scale _ (inv_ne_zero h0)).scale _ (inv_ne_zero hu),?_⟩
    change prodVec (u • x) _ = _
    rw [prod_scale,mul_inv_cancel₀ hu,one_smul,he]
  choose x y hx hl hr hxy using lift
  have base (t : L) : t.val ≫ T.hom = p := by
    rw [← Over.w m,← Category.assoc,t.property]
  have : Finite A := hA
  apply Finite.of_injective x
  intro u v huv
  have hy : y u = y v := prod_cancel _ (hx u) (by rw [hxy,huv,hxy])
  apply Subtype.ext
  apply sq.hom_ext
  · apply (hl u).unique (huv.symm ▸ hl v)
    rw [Category.assoc,Category.assoc,Over.w,base,base]
  · apply (hr u).unique (hy.symm ▸ hr v)
    rw [Category.assoc,Category.assoc,Over.w,base,base]

end Fib

end GeoVolumeTwo.EtaProjectiveReduction
end
end

open CategoryTheory Limits AlgebraicGeometry
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived DerivedCategory.Plus
open Specs.SchemeFoundations.RelativeProjectiveSpace
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaProjectiveReduction

variable {d : continuousChange.{u}} (s : System AddCommGrpCat.{u} d)
  {W X Y S : Scheme.{u}}

/-- For a finite map both direct images are exact. The unit formula for the derived mate thus identifies it up to isomorphisms with the ordinary comparison. -/
lemma finiteComparison (f : X ⟶ S) [IsFinite f] : UniversalComparison s f := by
  intro W Y p q g h F _
  have : IsFinite q := MorphismProperty.of_isPullback (P := @IsFinite) h inferInstance
  have := s.add p
  have := s.add g
  have := s.compIso p f _ rfl
  have := (ETA03.groups d f).1
  have := (ETA03.groups d f).2.1
  have := (ETA03.groups d q).1
  have := (ETA03.groups d q).2.1
  have := EtaDerived.exactUnit (direct AddCommGrpCat.{u} d f)
  have := EtaDerived.exactUnit (direct AddCommGrpCat.{u} d q)
  have := (s.law p).1
  have := (s.law g).1
  let K := Low.stalkComplex F
  let β := Etale.baseChange (c := d) s.adj h.w
  have : IsIso β := (ETA03.groups d f).2.2.2 s.adj h
  have hb : IsIso (β.mapCochainComplexPlus.app K) := by
    refine ⟨(inv β).mapCochainComplexPlus.app K, ?_, ?_⟩ <;>
      rw [← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp] <;>
      simp only [IsIso.hom_inv_id, IsIso.inv_hom_id, NatTrans.mapCochainComplexPlus_id, NatTrans.id_app]
  unfold β Etale.baseChange at hb
  have eq := EtaSlice.derivedMate_unit (s.adj p) (s.adj g) (s.derivedAdj p) (s.derivedAdj g)
    (s.law p) (s.law g)
    ((directComp _ d p f _ rfl).hom ≫ (directComp _ d q g _ h.w).inv)
    ((s.comp p f _ rfl).hom ≫ (s.comp q g _ h.w).inv)
    (EtaSlice.squareLaw (directComp _ d p f _ rfl) (directComp _ d q g _ h.w)) K
  apply (isIso_comp_left_iff ((s.pull g).map
    ((direct AddCommGrpCat.{u} d f).rightDerivedFunctorPlusUnit.app K)) _).mp
  exact (congrArg IsIso eq).mpr (by infer_instance)

lemma projectiveFactor (n : ℕ) (i : X ⟶ (projectiveSpace S n).left) [IsClosedImmersion i]
    (h : UniversalComparison s (projectiveSpace S n).hom) :
    UniversalComparison s (i ≫ (projectiveSpace S n).hom) := by
  have := SchemeFoundations.ProperProjectiveSpace.isProper S n
  intro W Y p q g hsq
  exact (EtaComparisonDescent.reduction d s i _ (finiteComparison s i)).1 h hsq

/-- Use projective domination and the closed graph in the projective space over X. -/
lemma affineReduction
    (h : ∀ (T : Scheme.{u}) (n : ℕ), UniversalComparison s (projectiveSpace T n).hom)
    (R : Type u) [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f] :
    UniversalComparison s f := by
  obtain ⟨Z,p,n,i,hp,hs,_,w,hi⟩ := ETAA04.domination R f inferInstance inferInstance inferInstance
  have := hi inferInstance
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts (Spec (CommRingCat.of R)) n
  obtain ⟨D⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts X n
  obtain ⟨_, k, _, _, _, _, hk, _⟩ :=
    SchemeFoundations.RelativeProjectiveSpace.baseChange f n C D
  obtain ⟨j,hj,hq⟩ := hk.exists_lift i p w
  have : IsSeparated k := MorphismProperty.of_isPullback (P := @IsSeparated) hk.flip inferInstance
  have : IsClosedImmersion (j ≫ k) := by rw [hj]; infer_instance
  have : IsClosedImmersion j := IsClosedImmersion.of_comp j k
  have ha : UniversalComparison s p := hq ▸ projectiveFactor s n j (h X n)
  intro W Y a b g hsq
  exact (EtaComparisonDescent.reduction d s p f ha).2 hs
    (w ▸ projectiveFactor s n i (h _ n)) hsq

lemma torsionPull (p : W ⟶ X) (F : AbSheaf X) (hf : torsionAb F) :
    torsionAb ((inverseImage AddCommGrpCat.{u} p).obj F) := by
  intro Ω _ _ t x
  obtain ⟨e⟩ := (EtaImages.groups.1.2.1 p).2.2 Ω t
  obtain ⟨n,hn,hx⟩ := hf Ω (t ≫ p) ((e.hom.app F) x)
  refine ⟨n,hn,?_⟩
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app F)).injective
  rw [map_nsmul, map_zero]
  exact hx

lemma horizontal {U V : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ S}
    {g : Y ⟶ S} {a : U ⟶ W} {b : U ⟶ V} {i : V ⟶ Y}
    {c : U ⟶ X} {j : V ⟶ S} (h : p ≫ f = q ≫ g) (k : a ≫ q = b ≫ i)
    (r : c ≫ f = b ≫ j) (hc : c = a ≫ p) (hj : j = i ≫ g)
    (K : DerivedCategory.Plus (AbSheaf X)) :
    IsIso ((s.pull i).map ((s.bc h).app K) ≫ (s.bc k).app ((s.pull p).obj K)) ↔
      IsIso ((s.bc r).app K) := by
  subst c j
  have t := NatTrans.congr_app ((EtaDerived.rectangles s k.symm h.symm r.symm).2) K
  simp only [TwoSquare.vComp, TwoSquare.whiskerLeft, TwoSquare.whiskerRight,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, Functor.whiskerRight_app, Functor.whiskerLeft_app] at t
  have u := congrArg IsIso t
  simp only [isIso_comp_left_iff, isIso_comp_right_iff] at u
  exact iff_of_eq u

lemma restrictComparison {V T : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ S}
    {g : Y ⟶ S} (h : IsPullback p q f g) (i : V ⟶ Y) [Etale i]
    (j : T ⟶ S) [Etale j] (m : V ⟶ T) (e : i ≫ g = m ≫ j)
    (ht : UniversalComparison s (pullback.snd f j)) (F : AbSheaf X) (hf : torsionAb F) :
    IsIso ((s.pull i).map ((s.bc h.w).app (Low.one F))) := by
  let k := IsPullback.of_hasPullback q i
  let t := IsPullback.of_hasPullback f j
  have r := k.paste_horiz h
  have r' := r
  rw [e] at r'
  have l := r'.of_right' t
  have hi := (EtaSlice.groups d s).2.2.2 k
  have hj := (EtaSlice.groups d s).2.2.2 t
  have hl : IsIso ((s.bc l.w).app ((s.pull (pullback.fst f j)).obj (Low.one F))) := by
    rw [NatTrans.isIso_app_iff_of_iso _ (Low.pullOne s (pullback.fst f j) F)]
    exact ht l _ (torsionPull _ F hf)
  apply (isIso_comp_right_iff _ ((s.bc k.w).app ((s.pull p).obj (Low.one F)))).mp
  apply (horizontal s h.w k.w r.w rfl rfl _).mpr
  apply (horizontal s t.w l.w r.w (t.lift_fst _ _ _).symm e _).mp
  infer_instance

/-- Check each cohomology sheaf on geometric stalks after restriction along an affine chart of the base. -/
lemma ofProjectiveSpaces
    (hp : ∀ (T : Scheme.{u}) (n : ℕ), UniversalComparison s (projectiveSpace T n).hom)
    (f : X ⟶ S) [IsProper f] : UniversalComparison s f := by
  intro W Y p q g h F hf
  apply (DerivedCategory.Plus.isIso_iff _).mpr
  intro n
  apply (EtaStalk.isoAb Y _).mpr
  intro Ω _ _ t
  obtain ⟨a,y,hy⟩ := S.affineCover.exists_eq ((t ≫ g) default)
  let E := (S.affineCover.X a).isoSpec
  let j := E.inv ≫ S.affineCover.f a
  have hr : Set.range (t ≫ g).base ⊆ Set.range j.base := by
    rintro _ ⟨z,rfl⟩
    refine ⟨E.hom y,?_⟩
    rw [Subsingleton.elim z default]
    simpa only [j, ← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc] using hy
  let u := IsOpenImmersion.lift j (t ≫ g) hr
  let i := pullback.fst g j
  let v := pullback.lift t u (IsOpenImmersion.lift_fac j (t ≫ g) hr).symm
  have hv : v ≫ i = t := pullback.lift_fst ..
  have ht : UniversalComparison s (pullback.snd f j) := affineReduction s hp _ (pullback.snd f j)
  have hi := restrictComparison s h i j (pullback.snd g j) pullback.condition ht F hf
  let b := (s.bc h.w).app (Low.one F)
  have := s.add i
  have := s.exactLeft i
  have := (s.adj i).isLeftAdjoint
  have hb : IsIso ((inverseImage AddCommGrpCat.{u} i).map ((homologyFunctor _ n).map b)) :=
    (NatIso.isIso_map_iff (EtaSlice.exactHomology (inverseImage AddCommGrpCat.{u} i) n) b).mp
      (by rw [Functor.comp_map]; infer_instance)
  obtain ⟨e⟩ := (EtaImages.groups.1.2.1 i).2.2 Ω v
  rw [← hv]
  exact (NatIso.isIso_map_iff e _).mp (by rw [Functor.comp_map]; infer_instance)

lemma projectiveZero (T : Scheme.{u}) : IsIso (projectiveSpace T 0).hom := by
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts T 0
  have : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
  have h : C.opens 0 = ⊤ := by
    apply top_unique
    rw [← C.cover]
    exact iSup_le fun i => le_of_eq (congrArg C.opens (Subsingleton.elim i 0))
  have : IsIso (C.opens 0).ι := by
    rw [h]
    exact inferInstanceAs (IsIso (Scheme.topIso (projectiveSpace T 0).left).hom)
  let I := ULift.{u} (CoordinateIndices (0 : Fin 1))
  have : IsEmpty I := ⟨fun x => x.down.property (Subsingleton.elim ..)⟩
  obtain ⟨e,he,_⟩ := C.affineCoordinates 0
  have : IsIso (affineSpace T I).hom := he ▸ inferInstanceAs
    (IsIso (e.hom ≫ AffineSpace I T ↘ T))
  apply (isIso_comp_left_iff (C.opens 0).ι _).mp
  rw [← C.over]
  infer_instance

/-- One multiplication by a linear form at a time. The domain is the
projective line over the parameter space of degree n forms. -/
def multiplicationCover (T : Scheme.{u}) (n : ℕ) : Prop :=
  ∃ a : (projectiveSpace (projectiveSpace T n).left 1).left ⟶ (projectiveSpace T (n+1)).left,
    IsFinite a ∧ Surjective a ∧
    a ≫ (projectiveSpace T (n+1)).hom =
      (projectiveSpace (projectiveSpace T n).left 1).hom ≫ (projectiveSpace T n).hom

lemma finiteGeometricFiber (f : X ⟶ Y) [IsProper f]
    (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (CommRingCat.of K) ⟶ Y)
    (h : Finite {x : Spec (CommRingCat.of K) ⟶ X // x ≫ f = g}) :
    Finite ↑(pullback f g : Scheme.{u}) := by
  let V := pullback f g
  let q := pullback.snd f g
  have : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace q
  let e := pointEquivClosedPoint q
  let j : {p : Spec (CommRingCat.of K) ⟶ V // p ≫ q = 𝟙 _} →
      {x : Spec (CommRingCat.of K) ⟶ X // x ≫ f = g} :=
    fun p => ⟨p.1 ≫ pullback.fst f g, by rw [Category.assoc, pullback.condition,
      ← Category.assoc, show p.val ≫ pullback.snd f g = _ from p.property, Category.id_comp]⟩
  have hj : Function.Injective j := by
    intro a b hab
    exact Subtype.ext (pullback.hom_ext (congrArg Subtype.val hab) (a.property.trans b.property.symm))
  have : Finite (closedPoints V) := Finite.of_injective (j ∘ e.symm) (hj.comp e.symm.injective)
  have hc : (closedPoints V).Finite := Set.toFinite _
  have : DiscreteTopology V := JacobsonSpace.discreteTopology hc
  exact Finite.of_finite_univ (closedPoints_eq_univ (X := V) ▸ hc)

lemma surjectiveOfPoints (f : X ⟶ Y)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (CommRingCat.of K) ⟶ Y),
      ∃ x : Spec (CommRingCat.of K) ⟶ X, x ≫ f = g) : Surjective f := by
  constructor
  intro y
  let K := AlgebraicClosure (Y.residueField y)
  let g := (Scheme.SpecToEquivOfField K Y).symm
    ⟨y, CommRingCat.ofHom (algebraMap (Y.residueField y) K)⟩
  obtain ⟨x,hx⟩ := h K g
  refine ⟨x default,?_⟩
  rw [← Scheme.Hom.comp_apply,hx]
  simp [g]

lemma coverOfPoints (T : Scheme.{u}) (n : ℕ)
    (a : (projectiveSpace (projectiveSpace T n).left 1).left ⟶ (projectiveSpace T (n+1)).left)
    (w : a ≫ (projectiveSpace T (n+1)).hom =
      (projectiveSpace (projectiveSpace T n).left 1).hom ≫ (projectiveSpace T n).hom)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (g : Spec (CommRingCat.of K) ⟶ (projectiveSpace T (n+1)).left),
      (∃ x, x ≫ a = g) ∧ Finite {x // x ≫ a = g}) : multiplicationCover T n := by
  have := SchemeFoundations.ProperProjectiveSpace.isProper T (n+1)
  have := SchemeFoundations.ProperProjectiveSpace.isProper T n
  have := SchemeFoundations.ProperProjectiveSpace.isProper (projectiveSpace T n).left 1
  have : IsProper (a ≫ (projectiveSpace T (n+1)).hom) := by rw [w]; infer_instance
  have : IsProper a := IsProper.of_comp a (projectiveSpace T (n+1)).hom
  have : LocallyQuasiFinite a := (ZMT.iffFiniteGeometricFibers a).mpr
    fun K _ _ g => finiteGeometricFiber a K g (h K g).2
  exact ⟨a, ZMT.properQuasiFiniteIsFinite a, surjectiveOfPoints a (fun K _ _ g => (h K g).1), w⟩

theorem binaryCover (T : Scheme.{u}) (n : ℕ) : multiplicationCover T n := by
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts T 1
  obtain ⟨D⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts T n
  obtain ⟨E⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts T (n+1)
  obtain ⟨l,a,b,m,sq,ha,hb,hm⟩ := existsBinaryMap T n C D E
  refine coverOfPoints T n m.left (Over.w m) ?_
  intro K _ _ g
  exact productPoints ha hb hm sq g

/-- Iterated relative projective lines. At each step the new line is
the base change of the projective line over T. -/
def linePower (T : Scheme.{u}) : ℕ → Over T
  | 0 => Over.mk (𝟙 T)
  | n+1 => Over.mk ((projectiveSpace (linePower T n).left 1).hom ≫ (linePower T n).hom)

/-- Multiplying all the linear factors, by pulling back the previous
finite cover along the projection and then multiplying one more factor. -/
theorem finiteLinePowerCover (T : Scheme.{u}) (n : ℕ) :
    ∃ a : (linePower T n).left ⟶ (projectiveSpace T n).left,
      IsFinite a ∧ Surjective a ∧ a ≫ (projectiveSpace T n).hom = (linePower T n).hom := by
  induction n with
  | zero =>
    have := projectiveZero T
    exact ⟨inv (projectiveSpace T 0).hom, inferInstance, inferInstance, IsIso.inv_hom_id _⟩
  | succ n ih =>
    obtain ⟨a,ha,hs,e⟩ := ih
    obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts (projectiveSpace T n).left 1
    obtain ⟨D⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts (linePower T n).left 1
    obtain ⟨_,k,_,_,_,_,hk,_⟩ :=
      SchemeFoundations.RelativeProjectiveSpace.baseChange a 1 C D
    have : IsFinite k := MorphismProperty.of_isPullback (P := @IsFinite) hk.flip ha
    have : Surjective k := MorphismProperty.of_isPullback (P := @Surjective) hk.flip hs
    obtain ⟨b,hb,ht,w⟩ := binaryCover T n
    refine ⟨k ≫ b, inferInstance, inferInstance, ?_⟩
    rw [Category.assoc,w,← Category.assoc,hk.w,Category.assoc,e]
    rfl


lemma linePowerComparison
    (line : ∀ T : Scheme.{u}, UniversalComparison s (projectiveSpace T 1).hom)
    (T : Scheme.{u}) (n : ℕ) :
    IsProper (linePower T n).hom ∧ UniversalComparison s (linePower T n).hom := by
  induction n with
  | zero =>
    change IsProper (𝟙 T) ∧ UniversalComparison s (𝟙 T)
    exact ⟨inferInstance, fun {_ _ _ _ _} h => finiteComparison s _ h⟩
  | succ n ih =>
    obtain ⟨hp,hc⟩ := ih
    have := SchemeFoundations.ProperProjectiveSpace.isProper (linePower T n).left 1
    let u := (projectiveSpace (linePower T n).left 1).hom
    change IsProper (u ≫ (linePower T n).hom) ∧ UniversalComparison s (u ≫ (linePower T n).hom)
    refine ⟨inferInstance, fun {_ _ _ _ _} h => ?_⟩
    exact (EtaComparisonDescent.reduction d s u _ (line _)).1 hc h

theorem reduction : Specs.GeoVolumeTwo.EtaProjectiveReduction.reduction.{u} := by
  intro d s line X S f _ W Y p q g h
  refine ofProjectiveSpaces s ?_ f h
  intro T n
  obtain ⟨a,ha,hs,w⟩ := finiteLinePowerCover T n
  have := SchemeFoundations.ProperProjectiveSpace.isProper T n
  have hc : UniversalComparison s (a ≫ (projectiveSpace T n).hom) := by
    rw [w]
    intro W' Y' p' q' g' h'
    exact (linePowerComparison s line T n).2 h'
  intro W' Y' p' q' g' h'
  exact (EtaComparisonDescent.reduction d s a _ (finiteComparison s a)).2 hs hc h'

end GeoVolumeTwo.EtaProjectiveReduction
