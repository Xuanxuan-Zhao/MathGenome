import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FormFactors
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZMT
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SegreClosedImmersion
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Finite
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.SegreClosedImmersion
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open SchemeFoundations.LineBundleSpecs
open private cover_of_generates chart_hom_ext generates_of_cover pullTuple coefficient_injective
  chartCoordinates_pullback pullSection_nonvanishing nonvanishing_frame basicOpen_eq_inf_nonvanishing
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private appLE_comp_apply coordinate_on_smaller from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SegreClosedImmersion
open private restrictModule_refl from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
universe u
noncomputable section
namespace GeoVolumeTwo.FormFactors
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n d : ℕ}
section Algebra
open MvPolynomial
variable {K : Type*} [Field K] {I : Type} [Fintype I]
def poly (e : I → (Fin (n+1) →₀ ℕ)) (a : I → K) :=
  ∑ i, monomial (e i) (a i)

def linExp (n : ℕ) (i : Row n) := Finsupp.single i (1 : ℕ)
def ex (n d : ℕ) (i : Col (dim n d)) := (exponent n d i).val

theorem ex_inj : Function.Injective (ex n d) :=
  Subtype.val_injective.comp (exponent n d).injective

theorem read_coeff {e : I → (Fin (n+1) →₀ ℕ)} (he : Function.Injective e)
    (a : I → K) (i : I) : (poly e a).coeff (e i) = a i := by
  classical
  simp [poly, coeff_monomial, he.eq_iff]

theorem poly_mul (a : Row n → K) (b : Col (dim n d) → K) :
    poly (linExp n) a * poly (ex n d) b =
    poly (ex n (d+1)) (collect n d fun q => a q.1 * b q.2) := by
  classical
  unfold poly collect
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, monomial_mul_monomial, map_sum]
  rw [← Fintype.sum_prod_type' (fun i j =>
    monomial (linExp n i + ex n d j) (a i * b j))]
  let v (q : Row n × Col (dim n d)) :=
    monomial (linExp n q.1 + ex n d q.2) (a q.1 * b q.2)
  refine (Finset.sum_fiberwise Finset.univ (slot n d) v).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q hq => ?_
  rw [← (Finset.mem_filter.mp hq).2]
  simp [ex, slot, linExp, v]

theorem lin_inj : Function.Injective (linExp n) :=
  Finsupp.single_left_injective one_ne_zero

theorem poly_ne {e : I → (Fin (n+1) →₀ ℕ)} (he : Function.Injective e)
    {a : I → K} {i : I} (h : a i = 1) : poly e a ≠ 0 := by
  intro hz
  have hh := read_coeff he a i
  simp [hz, h] at hh

theorem collect_ne {a : Row n → K} {b : Col (dim n d) → K}
    {p : Row n × Col (dim n d)} (ha : a p.1 = 1) (hb : b p.2 = 1) :
    ∃ k, collect n d (fun q => a q.1 * b q.2) k ≠ 0 := by
  by_contra! h
  have hh := mul_ne_zero (poly_ne lin_inj ha) (poly_ne ex_inj hb)
  rw [poly_mul] at hh
  exact hh (by simp [poly, h])

theorem assoc_inj {e : I → (Fin (n+1) →₀ ℕ)} (he : Function.Injective e)
    {a b : I → K} {i : I} (ha : a i = 1) (hb : b i = 1)
    (h : Associates.mk (poly e a) = Associates.mk (poly e b)) : a = b := by
  obtain ⟨u, hu⟩ := Associates.mk_eq_mk_iff_associated.mp h
  obtain ⟨r, _, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [hr, mul_comm] at hu
  have hcoef (j : I) : r * a j = b j := by
    simpa only [coeff_C_mul, read_coeff he] using congrArg (fun p => p.coeff (e j)) hu
  have hr1 := hcoef i
  rw [ha, hb, mul_one] at hr1
  exact funext fun j => by simpa [hr1] using hcoef j

theorem product_assoc (a : Row n → K) (b : Col (dim n d) → K)
    (c : Col (dim n (d+1)) → K) {r : K} (hr : r ≠ 0)
    (h : ∀ k, collect n d (fun q => a q.1 * b q.2) k = c k * r) :
    Associates.mk (poly (linExp n) a) * Associates.mk (poly (ex n d) b) =
      Associates.mk (poly (ex n (d+1)) c) := by
  rw [Associates.mk_mul_mk, poly_mul, Associates.mk_eq_mk_iff_associated]
  apply Associated.symm
  refine ⟨(Units.mk0 r hr).map C.toMonoidHom, ?_⟩
  change poly _ c * C r = _
  simp only [poly, Finset.sum_mul, C_apply, monomial_mul_monomial, add_zero, h]

theorem finite_divisors {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
    (x : Associates R) (hx : x ≠ 0) : Finite {y // y ∣ x} := by
  classical
  let := Fintype.ofSubsingleton (1 : (Associates R)ˣ)
  let := UniqueFactorizationMonoid.fintypeSubtypeDvd x hx
  infer_instance
end Algebra

variable {S X Y T : Scheme.{u}} {m : ℕ}

theorem pull_nv (w : T ⟶ X) (c : Tuple X m) (s : Γ(c.line.val, ⊤)) :
    nonvanishing (pullSection w s) = w ⁻¹ᵁ nonvanishing s := by
  let v : Fin (m+1+1) → Γ(c.line.val, ⊤) := Fin.cons s c.sectionAt
  have hv : (⨆ i, nonvanishing (v i)) = ⊤ := by
    apply top_unique
    refine (cover_of_generates c).ge.trans (iSup_le fun i => ?_)
    simpa [v] using le_iSup (fun j => nonvanishing (v j)) i.succ
  let t : Tuple X (m+1) := ⟨c.line, v, generates_of_cover _ _ hv⟩
  exact pullSection_nonvanishing w t 0

abbrev coords (C : StandardCharts S m) (a : T ⟶ (projectiveSpace S m).left)
    (i : Fin (m+1)) (h : ⊤ ≤ a ⁻¹ᵁ C.opens i) (j : Fin (m+1)) : Γ(T, ⊤) :=
  a.appLE _ ⊤ h (C.coord i j)

theorem coords_congr (C : StandardCharts S m) {a b : T ⟶ (projectiveSpace S m).left}
    (i : Fin (m+1)) (ha : ⊤ ≤ a ⁻¹ᵁ C.opens i) (hb : ⊤ ≤ b ⁻¹ᵁ C.opens i)
    (e : a = b) : coords C a i ha = coords C b i hb := by subst b; rfl

theorem coords_self (C : StandardCharts S m) (a : T ⟶ (projectiveSpace S m).left)
    (i : Fin (m+1)) (h : ⊤ ≤ a ⁻¹ᵁ C.opens i) : coords C a i h i = 1 := by
  rw [coords, C.self, map_one]

abbrev pullTop (w : T ⟶ X) {M : X.Modules} (s : Γ(M, ⊤)) : Γ((Scheme.Modules.pullback w).obj M, ⊤) := pullSection w s

theorem pull_coords {B : Over S} {C : StandardCharts S m} {c : Tuple B.left m}
    {f : B ⟶ projectiveSpace S m} (hc : HasChartCoordinates C c f)
    (w : T ⟶ B.left) (i : Fin (m+1)) (h : ⊤ ≤ (w ≫ f.left) ⁻¹ᵁ C.opens i)
    (j : Fin (m+1)) :
    pullTop w (c.sectionAt j) =
      coords C (w ≫ f.left) i h j • pullTop w (c.sectionAt i) := by
  let u : Over.mk (w ≫ B.hom) ⟶ B := Over.homMk w rfl
  have hh := coordinate_on_smaller (chartCoordinates_pullback c f hc u) i j (W := ⊤) h
  rw [restrictModule_refl, restrictModule_refl] at hh
  exact hh

theorem pick_chart [Nonempty T] [Subsingleton T] (C : StandardCharts S m)
    (a : T ⟶ (projectiveSpace S m).left) : ∃ i, ⊤ ≤ a ⁻¹ᵁ C.opens i := by
  let t := Classical.arbitrary T
  have ht : a t ∈ ⨆ i, C.opens i := C.cover.symm ▸ (show a t ∈ (⊤ : (projectiveSpace S m).left.Opens) from trivial)
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp ht
  exact ⟨i, fun x _ => by rw [Subsingleton.elim x t]; exact hi⟩

section Segre
variable {C : StandardCharts S n} {D : StandardCharts S m}
  {E : StandardCharts S (dimension n m)}
  {g : product S n m ⟶ projectiveSpace S (dimension n m)}
  {c : Tuple (product S n m).left (dimension n m)}

theorem segre_pull (hg : HasSegreCharts C D E g) (hc : HasChartCoordinates E c g)
    (w : T ⟶ (product S n m).left) (p : Row n × Col m)
    (ha : ⊤ ≤ (w ≫ pr₁ S n m) ⁻¹ᵁ C.opens p.1)
    (hb : ⊤ ≤ (w ≫ pr₂ S n m) ⁻¹ᵁ D.opens p.2) :
    (⊤ ≤ nonvanishing (pullTop w (c.sectionAt (index n m p)))) ∧
    ∀ q : Row n × Col m, pullTop w (c.sectionAt (index n m q)) =
      (coords C _ _ ha q.1 * coords D _ _ hb q.2) • pullTop w (c.sectionAt (index n m p)) := by
  obtain ⟨h, hq⟩ := hg p
  have hw : ⊤ ≤ w ⁻¹ᵁ productOpen p C D := fun x hx => ⟨ha hx, hb hx⟩
  have ht : ⊤ ≤ (w ≫ g.left) ⁻¹ᵁ E.opens (index n m p) := by
    rw [Scheme.Hom.comp_preimage, ← h]; exact hw
  constructor
  · unfold pullTop
    rw [pullSection_nonvanishing, (hc _).choose]
    exact ht
  intro q
  rw [pull_coords hc w _ ht]
  unfold coords
  rw [appLE_comp_apply w g.left h.le hw, hq, map_mul,
    appLE_comp_apply w (pr₁ S n m) (V := productOpen p C D) inf_le_left hw,
    appLE_comp_apply w (pr₂ S n m) (V := productOpen p C D) inf_le_right hw]
end Segre

abbrev sections (n d : ℕ) (c : Tuple X (dimension n (dim n d))) :=
  collect n d (fun q => c.sectionAt (index n (dim n d) q))

theorem pull_collect (w : T ⟶ X) (c : Tuple X (dimension n (dim n d)))
    {s : Γ(((Scheme.Modules.pullback w).obj c.line.val), ⊤)}
    (v : Row n × Col (dim n d) → Γ(T, ⊤))
    (h : ∀ q, pullTop w (c.sectionAt (index n (dim n d) q)) = v q • s)
    (k : Col (dim n (d+1))) : pullTop w (sections n d c k) = collect n d v k • s := by
  unfold sections collect
  rw [Finset.sum_smul]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun q _ => h q)
  unfold pullTop pullSection
  rw [map_sum]

theorem pull_frame_nv (w : T ⟶ X) (c : Tuple X m)
    (i : Fin (m+1)) (hi : ⊤ ≤ nonvanishing (pullTop w (c.sectionAt i)))
    (s : Γ(c.line.val, ⊤)) (r : Γ(T, ⊤))
    (hr : IsUnit r) (he : pullTop w s = r • pullTop w (c.sectionAt i)) :
    ⊤ ≤ w ⁻¹ᵁ nonvanishing s := by
  have hf := nonvanishing_frame (pullTop w (c.sectionAt i))
  have htop := top_unique hi
  generalize_proofs at hf
  have ht : IsIso (sectionMap (restrictModule (V := ⊤) le_top (pullTop w (c.sectionAt i)))) := by
    revert hf
    generalize nonvanishing (pullTop w (c.sectionAt i)) = U at *
    subst U
    exact id
  have eq := basicOpen_eq_inf_nonvanishing (pullTuple w c).line.property
    (pullTop w s) (pullTop w (c.sectionAt i)) ht r (by simp only [restrictModule_refl, he])
  rw [T.basicOpen_of_isUnit hr, top_inf_eq] at eq
  rw [← pull_nv w c s]
  exact eq.le

section Multiplication
variable {C : StandardCharts S n} {D : StandardCharts S (dim n d)}
  {E : StandardCharts S (dimension n (dim n d))}
  {F : StandardCharts S (dim n (d+1))}
  {g : product S n (dim n d) ⟶ projectiveSpace S (dimension n (dim n d))}
  {c : Tuple (product S n (dim n d)).left (dimension n (dim n d))}
  {f : product S n (dim n d) ⟶ projectiveSpace S (dim n (d+1))}

theorem cover_field (hg : HasSegreCharts C D E g) (hc : HasChartCoordinates E c g)
    [Nonempty T] [Subsingleton T] (hK : IsField Γ(T, ⊤))
    (w : T ⟶ (product S n (dim n d)).left) :
    ∃ k, ⊤ ≤ w ⁻¹ᵁ nonvanishing (sections n d c k) := by
  let := hK.toField
  obtain ⟨i, hi⟩ := pick_chart C (w ≫ pr₁ S n (dim n d))
  obtain ⟨j, hj⟩ := pick_chart D (w ≫ pr₂ S n (dim n d))
  obtain ⟨ht, h⟩ := segre_pull hg hc w (i,j) hi hj
  obtain ⟨k, hk⟩ := collect_ne (p := (i,j)) (coords_self C _ i hi) (coords_self D _ j hj)
  refine ⟨k, pull_frame_nv w c _ ht _ _ (isUnit_iff_ne_zero.mpr hk) ?_⟩
  exact pull_collect w c _ h k

theorem cover_sections (hg : HasSegreCharts C D E g) (hc : HasChartCoordinates E c g) :
    (⨆ k, nonvanishing (sections n d c k)) = ⊤ := by
  apply top_unique
  intro x _
  let X := (product S n (dim n d)).left
  let w := X.fromSpecResidueField x
  have hK := (Scheme.ΓSpecIso (X.residueField x)).commRingCatIsoToRingEquiv.toMulEquiv.isField
    (Field.toIsField (X.residueField x))
  obtain ⟨k, hk⟩ := cover_field hg hc hK w
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨k, ?_⟩
  have hx : w (Classical.arbitrary _) ∈ nonvanishing (sections n d c k) := hk trivial
  rwa [Scheme.fromSpecResidueField_apply] at hx

theorem point_product (hg : HasSegreCharts C D E g) (hc : HasChartCoordinates E c g)
    {gen} (hf : HasChartCoordinates F ⟨c.line, sections n d c, gen⟩ f)
    (hK : IsField Γ(T, ⊤)) (w : T ⟶ (product S n (dim n d)).left)
    (p : Row n × Col (dim n d))
    (ha : ⊤ ≤ (w ≫ pr₁ S n (dim n d)) ⁻¹ᵁ C.opens p.1)
    (hb : ⊤ ≤ (w ≫ pr₂ S n (dim n d)) ⁻¹ᵁ D.opens p.2)
    (l : Col (dim n (d+1))) (hl : ⊤ ≤ (w ≫ f.left) ⁻¹ᵁ F.opens l) :
    let := hK.toField
    Associates.mk (poly (linExp n) (coords C _ _ ha)) *
      Associates.mk (poly (ex n d) (coords D _ _ hb)) =
      Associates.mk (poly (ex n (d+1)) (coords F _ _ hl)) := by
  let := hK.toField
  obtain ⟨ht, h⟩ := segre_pull hg hc w p ha hb
  let v := fun q : Row n × Col (dim n d) => coords C _ _ ha q.1 * coords D _ _ hb q.2
  have e := pull_collect w c v h
  have hrel (k) : collect n d v k = coords F _ _ hl k * collect n d v l := by
    apply coefficient_injective (pullTuple w c) (index n (dim n d) p) ht
    have h' : pullTop w (sections n d c k) =
        coords F _ _ hl k • pullTop w (sections n d c l) := pull_coords hf w l hl k
    rw [e, e, ← mul_smul] at h'
    simp only [restrictModule_refl]
    exact h'
  apply product_assoc _ _ _ (r := collect n d v l) _ hrel
  intro hz
  obtain ⟨k, hk⟩ := collect_ne (p := p) (coords_self C _ _ ha) (coords_self D _ _ hb)
  exact hk ((hrel k).trans (by rw [hz, mul_zero]))

theorem finite_lifts (hg : HasSegreCharts C D E g) (hc : HasChartCoordinates E c g)
    {gen} (hf : HasChartCoordinates F ⟨c.line, sections n d c, gen⟩ f)
    [Nonempty T] [Subsingleton T] (hK : IsField Γ(T, ⊤))
    (z : T ⟶ (projectiveSpace S (dim n (d+1))).left) :
    Finite {w : T ⟶ (product S n (dim n d)).left // w ≫ f.left = z} := by
  let := hK.toField
  obtain ⟨l, hl⟩ := pick_chart F z
  let P := Associates.mk (poly (ex n (d+1)) (coords F z l hl))
  have hP : P ≠ 0 := Associates.mk_ne_zero.mpr (poly_ne ex_inj (coords_self F z l hl))
  have := finite_divisors P hP
  let W := {w : T ⟶ (product S n (dim n d)).left // w ≫ f.left = z}
  let U (p : Row n × Col (dim n d)) : Set W := {w |
    (⊤ ≤ (w.val ≫ pr₁ S n (dim n d)) ⁻¹ᵁ C.opens p.1) ∧
    (⊤ ≤ (w.val ≫ pr₂ S n (dim n d)) ⁻¹ᵁ D.opens p.2)}
  apply Finite.of_finite_univ
  suffices ∀ p, (U p).Finite by
    apply (Set.finite_iUnion this).subset
    intro w _
    obtain ⟨i, hi⟩ := pick_chart C (w.val ≫ pr₁ S n (dim n d))
    obtain ⟨j, hj⟩ := pick_chart D (w.val ≫ pr₂ S n (dim n d))
    exact Set.mem_iUnion.mpr ⟨(i,j), hi, hj⟩
  intro p
  let a (w : U p) := coords C (w.val.val ≫ pr₁ S n (dim n d)) p.1 w.property.1
  let b (w : U p) := coords D (w.val.val ≫ pr₂ S n (dim n d)) p.2 w.property.2
  let A (w : U p) := Associates.mk (poly (linExp n) (a w))
  let B (w : U p) := Associates.mk (poly (ex n d) (b w))
  have eq (w : U p) : A w * B w = P := by
    have hl' : ⊤ ≤ (w.val.val ≫ f.left) ⁻¹ᵁ F.opens l := by rw [w.val.property]; exact hl
    refine (point_product hg hc hf hK w.val.val p w.property.1 w.property.2 l hl').trans ?_
    exact congrArg (fun t => Associates.mk (poly (ex n (d+1)) t))
      (coords_congr F l hl' hl w.val.property)
  let φ (w : U p) : {y // y ∣ P} := ⟨A w, B w, (eq w).symm⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective φ
  intro w v he
  have hA : A w = A v := congrArg Subtype.val he
  have hB : B w = B v := by
    have hn : A w ≠ 0 := left_ne_zero_of_mul (by rw [eq w]; exact hP : A w * B w ≠ 0)
    apply mul_left_cancel₀ hn
    rw [eq w, hA, eq v]
  have hbase : w.val.val ≫ (product S n (dim n d)).hom =
      v.val.val ≫ (product S n (dim n d)).hom := by
    rw [← Over.w f, ← Category.assoc, ← Category.assoc, w.val.property, v.val.property]
  apply Subtype.ext
  apply Subtype.ext
  apply pullback.hom_ext
  · apply chart_hom_ext C p.1 w.property.1 v.property.1
    · rw [Category.assoc, Category.assoc]; exact hbase
    · exact congrFun (assoc_inj lin_inj (coords_self C _ _ w.property.1)
        (coords_self C _ _ v.property.1) hA)
  · apply chart_hom_ext D p.2 w.property.2 v.property.2
    · rw [Category.assoc, Category.assoc, ← pullback.condition]; exact hbase
    · exact congrFun (assoc_inj ex_inj (coords_self D _ _ w.property.2)
        (coords_self D _ _ v.property.2) hB)
end Multiplication

theorem finite_fiber_of_finite_lifts (f : X ⟶ Y) [LocallyOfFiniteType f]
    {K : Type u} [Field K] [IsAlgClosed K] (z : Spec (.of K) ⟶ Y)
    (h : Finite {w : Spec (.of K) ⟶ X // w ≫ f = z}) :
    Finite ↑(pullback f z : Scheme.{u}) := by
  let B : Scheme := pullback f z
  let p : B ⟶ Spec (.of K) := pullback.snd f z
  let q : B ⟶ X := pullback.fst f z
  let φ (t : {t : Spec (.of K) ⟶ B // t ≫ p = 𝟙 _}) :
      {w : Spec (.of K) ⟶ X // w ≫ f = z} :=
    ⟨t.val ≫ q, by rw [Category.assoc, show q ≫ f = p ≫ z from pullback.condition,
      ← Category.assoc, t.property, Category.id_comp]⟩
  have hφ : Function.Injective φ := by
    intro a b e
    apply Subtype.ext
    apply pullback.hom_ext
    · exact congrArg Subtype.val e
    · exact a.property.trans b.property.symm
  have := Finite.of_injective φ hφ
  have hc : (closedPoints B).Finite :=
    Set.finite_coe_iff.mp (Finite.of_surjective _ (pointEquivClosedPoint p).surjective)
  have : JacobsonSpace B := LocallyOfFiniteType.jacobsonSpace p
  have he : closedPoints B = Set.univ := by
    rw [← Set.univ_subset_iff, ← closure_closedPoints,
      closure_subset_iff_isClosed, ← (closedPoints B).biUnion_of_singleton]
    exact hc.isClosed_biUnion fun _ ↦ id
  exact Set.finite_univ_iff.mp (he ▸ hc)

theorem proper_product_map {r : ℕ}
    (f : product S n m ⟶ projectiveSpace S r) : IsProper f.left := by
  have h₁ := SchemeFoundations.ProperProjectiveSpace.isProper S n
  have h₂ := SchemeFoundations.ProperProjectiveSpace.isProper S m
  have h₃ := SchemeFoundations.ProperProjectiveSpace.isProper S r
  have : IsProper (f.left ≫ (projectiveSpace S r).hom) := by
    rw [Over.w]
    change IsProper (pullback.fst (projectiveSpace S n).hom (projectiveSpace S m).hom ≫
      (projectiveSpace S n).hom)
    infer_instance
  exact IsProper.of_comp f.left (projectiveSpace S r).hom

theorem finiteMultiplication : statement.{u} := by
  intro S n d C D E F
  obtain ⟨_, _, c, g, _, _, _, hc, hg⟩ :=
    SchemeFoundations.SegreClosedImmersion.construction C D E
  have gen := generates_of_cover c.line (sections n d c) (cover_sections hg hc)
  obtain ⟨f, hf, _⟩ := SchemeFoundations.RepresentableProjectivePoints.chartMap F
    (product S n (dim n d)) ⟨c.line, sections n d c, gen⟩
  refine ⟨g, c, f, hg, hc, gen, hf, ?_⟩
  have := proper_product_map f
  suffices LocallyQuasiFinite f.left from ZMT.properQuasiFiniteIsFinite f.left
  apply (ZMT.iffFiniteGeometricFibers f.left).mpr
  intro K _ _ z
  exact finite_fiber_of_finite_lifts f.left z (finite_lifts hg hc hf
    ((Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toMulEquiv.isField
      (Field.toIsField K)) z)

end GeoVolumeTwo.FormFactors
