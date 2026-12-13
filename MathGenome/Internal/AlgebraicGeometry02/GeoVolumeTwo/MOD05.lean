import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.RingTheory.Flat.LocallyFree
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Ideal.Span
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD05
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MODA03

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo.Hilb
universe u
noncomputable section
namespace GeoVolumeTwo.MOD05

/-!
We construct the universal zero scheme of a binary form over the lifted integers.
The two dehomogenizations determine the coefficients up to a unit. The universal
family is finite flat, and its rank can be read off at a monomial.

For surjectivity we work near each point of an affine test scheme. We lift
the projective coordinates on the finite family to a pair of sections generating
over the chosen fibre. The determinant of the corresponding pencil of multiplication
operators gives a primitive equation locally. Containment and equality of ranks
give equality of the closed families. Uniqueness allows gluing, and the resulting
natural equivalence transports to every base scheme.
-/
set_option backward.isDefEq.respectTransparency false
variable {B S : Scheme.{u}}

lemma inverse_eq (X : Over B) {T U : Over B} (f : U ⟶ T)
    (I : (space X T).IdealSheafData) :
    inverseIdeal X f I = I.comap (change X f) :=
  (HilbFunctor.squareKer (MODA03.comapSquare I (change X f))).trans
    (Scheme.IdealSheafData.ker_subschemeι _)

section
variable {X : Over B} {Y : Over S} {f : S ⟶ B} {a : Y.left ⟶ X.left}
    (h : IsPullback a Y.hom X.hom f)

include h in
lemma spaceSquare (T : Over S) :
    IsPullback (pullback.fst Y.hom T.hom ≫ a) (proj Y T)
      X.hom ((Over.map f).obj T).hom :=
  (IsPullback.of_hasPullback Y.hom T.hom).paste_horiz h

def spaceIso (T : Over S) : space Y T ≅ space X ((Over.map f).obj T) :=
  (spaceSquare h T).isoPullback

lemma change_spaceIso {U T : Over S} (g : U ⟶ T) :
    change Y g ≫ (spaceIso h T).hom =
      (spaceIso h U).hom ≫ change X ((Over.map f).map g) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, spaceIso, IsPullback.isoPullback_hom_fst, change,
      pullback.lift_fst, pullback.lift_fst_assoc]
  · simp only [Category.assoc, spaceIso, IsPullback.isoPullback_hom_snd, change,
      proj, pullback.lift_snd, IsPullback.isoPullback_hom_snd_assoc, Over.map_map_left]

def transport {Z W T : Scheme.{u}} {p : Z ⟶ T} {q : W ⟶ T}
    (e : W ≅ Z) (he : e.hom ≫ p = q) (d : ℕ) :
    {I : Z.IdealSheafData // Degree (I.subschemeι ≫ p) d} ≃
    {I : W.IdealSheafData // Degree (I.subschemeι ≫ q) d} where
  toFun I := ⟨I.val.comap e.hom, by
    have sq : IsPullback e.hom q p (𝟙 T) := .of_horiz_isIso ⟨by simp [he]⟩
    exact HilbFunctor.pullDegree ((MODA03.comapSquare I.val e.hom).paste_vert sq) I.property⟩
  invFun I := ⟨I.val.comap e.inv, by
    have sq : IsPullback e.inv p q (𝟙 T) := .of_horiz_isIso ⟨by simp [← he]⟩
    exact HilbFunctor.pullDegree ((MODA03.comapSquare I.val e.inv).paste_vert sq) I.property⟩
  left_inv I := Subtype.ext (by
    change (I.val.comap e.hom).comap e.inv = I.val
    rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id])
  right_inv I := Subtype.ext (by
    change (I.val.comap e.inv).comap e.hom = I.val
    rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id, Scheme.IdealSheafData.comap_id])

def families (T : Over S) (d : ℕ) :
    Family X d ((Over.map f).obj T) ≃ Family Y d T :=
  transport (spaceIso h T) (spaceSquare h T).isoPullback_hom_snd d

variable {P : Over B} {Q : Over S} {b : Q.left ⟶ P.left}
    (k : IsPullback b Q.hom P.hom f)

def points (T : Over S) : (T ⟶ Q) ≃ ((Over.map f).obj T ⟶ P) where
  toFun g := Over.homMk (g.left ≫ b) (by rw [Category.assoc, k.w, ← Category.assoc, Over.w]; rfl)
  invFun g := Over.homMk (k.lift g.left T.hom (Over.w g)) (by simp)
  left_inv g := by
    apply Over.OverMorphism.ext
    apply k.hom_ext <;> simp
  right_inv g := by
    apply Over.OverMorphism.ext
    simp

def descend (d : ℕ) (r : (HilbFunctor.hilb X d).RepresentableBy P) :
    (HilbFunctor.hilb Y d).RepresentableBy Q where
  homEquiv {T} := (points k T).trans (r.homEquiv.trans (families h T d))
  homEquiv_comp {U T} g i := by
    have eq : points k U (g ≫ i) = (Over.map f).map g ≫ points k T i := by
      apply Over.OverMorphism.ext
      exact Category.assoc _ _ _
    change families h U d (r.homEquiv (points k U (g ≫ i))) = _
    rw [eq, r.homEquiv_comp]
    let I : Family X d ((Over.map f).obj T) := r.homEquiv (points k T i)
    apply Subtype.ext
    change (inverseIdeal X ((Over.map f).map g) I.val).comap (spaceIso h U).hom =
      inverseIdeal Y g (I.val.comap (spaceIso h T).hom)
    rw [inverse_eq, inverse_eq, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, change_spaceIso]
end

abbrev base := Spec (.of (ULift.{u} ℤ))
abbrev line := projectiveSpace base.{u} 1

open SchemeFoundations.RelativeProjectiveSpace in
lemma projectiveSquare (f : S ⟶ B) (n : ℕ) :
    ∃ a, IsPullback a (projectiveSpace S n).hom (projectiveSpace B n).hom f := by
  obtain ⟨C⟩ := standardCharts B n
  obtain ⟨D⟩ := standardCharts S n
  obtain ⟨_, g, _, _, _, _, h, _⟩ := SchemeFoundations.RelativeProjectiveSpace.baseChange f n C D
  exact ⟨g, h⟩

section
open Polynomial
open scoped nonZeroDivisors

/-- A divisor determines its binary form up to a base unit, locally where
one coefficient is a unit. The second chart rules out nonconstant units
in the polynomial ring over a nonreduced base. -/
lemma unique_form {R : Type*} [CommRing R] {d : ℕ} {p q : R[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (i : ℕ) (hi : IsUnit (p.coeff i))
    (e : Ideal.span {p} = Ideal.span {q})
    (er : Ideal.span {p.reflect d} = Ideal.span {q.reflect d}) :
    ∃ u : Rˣ, q = p * C (u : R) := by
  have reg : p ∈ R[X]⁰ := mem_nonZeroDivisors_of_coeff_mem i hi.mem_nonZeroDivisors
  have rr : p.reflect d ∈ R[X]⁰ := by
    apply mem_nonZeroDivisors_of_coeff_mem (revAt d i)
    rw [coeff_reflect, revAt_invol]
    exact hi.mem_nonZeroDivisors
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (e.symm ▸
    (Ideal.subset_span (Set.mem_singleton q) : q ∈ Ideal.span {q}) : q ∈ Ideal.span {p})
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (show p ∈ Ideal.span {q} by
    rw [← e]; exact Ideal.subset_span (Set.mem_singleton p))
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (show q.reflect d ∈ Ideal.span {p.reflect d} by
    rw [er]; exact Ideal.subset_span (Set.mem_singleton _))
  have hab : a * b = 1 := by
    apply (mul_cancel_left_mem_nonZeroDivisors reg).mp
    rw [← mul_assoc, ← ha, ← hb, mul_one]
  have eq : a.reverse = c * X ^ a.natDegree := by
    apply (mul_cancel_left_mem_nonZeroDivisors rr).mp
    calc
      _ = (p * a).reflect (d + a.natDegree) := (reflect_mul _ _ hp le_rfl).symm
      _ = (q * 1).reflect (d + a.natDegree) := by rw [← ha, mul_one]
      _ = _ := by
        rw [reflect_mul _ _ hq (by simp), reflect_one, hc, mul_assoc]
  have az : a.natDegree = 0 := by
    by_contra hn
    have he := congrArg (fun r : R[X] => r.coeff 0) eq
    simp only [coeff_zero_reverse, coeff_mul_X_pow', Nat.le_zero, ite_eq_right hn] at he
    exact hn (by rw [leadingCoeff_eq_zero.mp he, natDegree_zero])
  have hu : IsUnit (a.coeff 0) := by
    have h : IsUnit a := isUnit_iff_dvd_one.mpr ⟨b, hab.symm⟩
    exact h.map constantCoeff
  exact ⟨hu.unit, by rw [ha, hu.unit_spec, ← eq_C_of_natDegree_eq_zero az]⟩

section
variable {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}

/-- The equation on the chart with first homogeneous coordinate one. -/
noncomputable def form (v : Fin (d+1) → R) : R[X] :=
  ∑ i, C (v i) * X ^ (i : ℕ)

lemma form_coeff (v : Fin (d+1) → R) (i : Fin (d+1)) :
    (form v).coeff i = v i := by
  simp [form, coeff_C_mul, coeff_X_pow, Fin.val_inj]

lemma form_degree (v : Fin (d+1) → R) : (form v).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [form, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

lemma form_map (v : Fin (d+1) → R) (φ : R →+* S) :
    (form v).map φ = form (φ ∘ v) := by
  simp [form, Polynomial.map_sum]

lemma form_rev (v : Fin (d+1) → R) :
    (form v).reflect d = form (v ∘ Fin.rev) := by
  ext n
  by_cases hn : n ≤ d
  · let i : Fin (d+1) := ⟨n, by omega⟩
    rw [coeff_reflect, revAt_le hn]
    rw [show d - n = (i.rev : ℕ) by simp [Fin.rev, i]]
    exact (form_coeff v i.rev).trans (form_coeff (v ∘ Fin.rev) i).symm
  · rw [coeff_reflect, revAt_eq_self_of_lt (by omega),
      coeff_eq_zero_of_natDegree_lt ((form_degree v).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((form_degree _).trans_lt (by omega))]

lemma form_unique (v w : Fin (d+1) → R) (i : Fin (d+1)) (hi : IsUnit (v i))
    (e : Ideal.span {form v} = Ideal.span {form w})
    (er : Ideal.span {form (v ∘ Fin.rev)} = Ideal.span {form (w ∘ Fin.rev)}) :
    ∃ u : Rˣ, ∀ j, w j = v j * (u : R) := by
  rw [← form_rev, ← form_rev] at er
  obtain ⟨u,hu⟩ := unique_form (form_degree v) (form_degree w) i (by rwa [form_coeff]) e er
  refine ⟨u, fun j => ?_⟩
  rw [← form_coeff w j, hu, coeff_mul_C, form_coeff]
end

end

open Scheme.IdealSheafData
section
variable {X Y Z : Scheme.{u}}

def principal (s : Γ(X, ⊤)) : X.IdealSheafData :=
  ofIdealTop (Ideal.span {s})

lemma principal_ker (s : Γ(X, ⊤)) (f : Y ⟶ X) :
    principal s ≤ f.ker ↔ f.appTop s = 0 := by
  constructor
  · intro h
    apply Y.IsSheaf.section_ext
    intro y hy
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, hle : U ≤ ⊤⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (show f y ∈ (⊤ : X.Opens) from trivial)
        (⊤ : X.Opens).isOpen
    refine ⟨f ⁻¹ᵁ U, f.preimage_mono hle, hx, ?_⟩
    have hm := (f.ideal_ker_le ⟨U,hU⟩) (h ⟨U,hU⟩
      (show X.presheaf.map (homOfLE hle).op s ∈ (principal s).ideal ⟨U,hU⟩ from
        Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton s))))
    rw [RingHom.mem_ker] at hm
    rw [map_zero]
    exact (congrArg (fun a : Γ(X, ⊤) ⟶ Γ(Y, f ⁻¹ᵁ U) => a.hom s) (f.naturality (homOfLE hle).op).symm).trans hm
  · intro he
    apply le_ofIdeals_iff.mpr
    intro U
    simp only [principal, ofIdealTop_ideal, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, f.naturality, CommRingCat.hom_comp,
      RingHom.comp_apply]
    rw [show (f.app ⊤).hom s = 0 from he, map_zero]

lemma principal_comap (s : Γ(X, ⊤)) (f : Y ⟶ X) :
    (principal s).comap f = principal (f.appTop s) := by
  apply eq_of_forall_ge_iff
  intro J
  rw [← le_map_iff_comap_le, Scheme.IdealSheafData.map, principal_ker,
    ← J.ker_subschemeι, principal_ker, Scheme.Hom.comp_appTop]
  rw [J.ker_subschemeι]; rfl

lemma glue_restrict {ι : Type*} [Finite ι] (U : ι → X.Opens) [∀ i, QuasiCompact (U i).ι]
    (s : ∀ i, Γ((U i).toScheme, ⊤))
    (compat : ∀ (i j : ι) (Z : Scheme.{u}) (a : Z ⟶ (U i).toScheme) (b : Z ⟶ (U j).toScheme),
      a ≫ (U i).ι = b ≫ (U j).ι → b.appTop (s j) = 0 → a.appTop (s i) = 0)
    (i : ι) :
    (⨅ j, (principal (s j)).map (U j).ι).comap (U i).ι = principal (s i) := by
  apply le_antisymm
  · exact le_map_iff_comap_le.mp (iInf_le _ i)
  have e : (⨅ j, (principal (s j)).map (U j).ι).comap (U i).ι =
      ⨅ j, ((principal (s j)).map (U j).ι).comap (U i).ι := by
    ext V x
    simp only [ideal_iInf, iInf_apply, ideal_comap_of_isOpenImmersion,
      Ideal.mem_comap, Ideal.mem_iInf]
  rw [e]
  apply le_iInf
  intro j
  let J := principal (s j)
  let f := J.subschemeι ≫ (U j).ι
  let a := pullback.fst (U i).ι f
  let b := pullback.snd (U i).ι f
  have h : (J.map (U j).ι).comap (U i).ι = a.ker := by
    ext1; funext V
    rw [ideal_comap_of_isOpenImmersion]
    exact (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f a b (U i).ι
      (IsPullback.of_hasPullback _ _) V).symm
  change principal _ ≤ (J.map (U j).ι).comap (U i).ι
  rw [h, principal_ker]
  apply compat i j _ a (b ≫ J.subschemeι) (by rw [Category.assoc]; exact pullback.condition)
  rw [← principal_ker]
  exact le_trans J.ker_subschemeι.ge (Scheme.Hom.le_ker_comp _ _)
end

open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
section
variable {X Y S : Scheme.{u}} {n : ℕ} (C : StandardCharts S n)
variable (f : X ⟶ (projectiveSpace S n).left) (i : Fin (n+1)) (hi : ⊤ ≤ f ⁻¹ᵁ C.opens i)

def ratios (h : ⊤ ≤ f ⁻¹ᵁ C.opens i) (k : Fin (n+1)) : Γ(X, ⊤) :=
  f.appLE _ _ h (C.coord i k)

include hi in
lemma ratios_self : ratios C f i hi i = 1 := by simp [ratios,C.self]

include hi in
lemma ratios_comp (g : Y ⟶ X) (k : Fin (n+1)) :
    g.appTop (ratios C f i hi k) = ratios C (g ≫ f) i (g.preimage_mono hi) k := by
  unfold ratios
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.appTop, g.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  rfl

include hi in
lemma ratios_overlap (j : Fin (n+1)) (hj : ⊤ ≤ f ⁻¹ᵁ C.opens j) (k : Fin (n+1)) :
    ratios C f j hj k * ratios C f i hi j = ratios C f i hi k := by
  have h : ⊤ ≤ f ⁻¹ᵁ (C.opens i ⊓ C.opens j) := le_inf hi hj
  have e := congrArg (f.appLE _ _ h).hom (C.overlap i j k)
  rw [map_mul] at e
  simp only [← RingHom.comp_apply, ← CommRingCat.hom_comp, Scheme.Hom.map_appLE] at e
  exact e
end

section
variable {S X Y : Scheme.{u}} {d : ℕ}

/-- Binary evaluation with coefficients ordered by increasing exponent of the second variable. -/
def binary {R : Type*} [CommRing R] (x : Fin 2 → R) (v : Fin (d+1) → R) : R :=
  ∑ k, v k * x 0 ^ (d-k.val) * x 1 ^ k.val

lemma binary_map {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A)
    (x : Fin 2 → R) (v : Fin (d+1) → R) :
    φ (binary x v) = binary (φ ∘ x) (φ ∘ v) := by simp [binary]

lemma binary_scale {R : Type*} [CommRing R] {x y : Fin 2 → R} {v w : Fin (d+1) → R}
    {a b : R} (hx : ∀ k, x k * a = y k) (hv : ∀ k, v k * b = w k) :
    binary y w = binary x v * (b * a ^ d) := by
  unfold binary
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hv, ← hx, ← hx, mul_pow, mul_pow]
  have e : a ^ d = a ^ (d-k.val) * a ^ k.val := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.isLt)]
  rw [e]
  ring

variable (C : StandardCharts S 1) (D : StandardCharts S d)
    (x : X ⟶ (projectiveSpace S 1).left) (v : X ⟶ (projectiveSpace S d).left)

abbrev patch (p : Fin 2 × Fin (d+1)) : X.Opens :=
  x ⁻¹ᵁ C.opens p.1 ⊓ v ⁻¹ᵁ D.opens p.2

def equation (p : Fin 2 × Fin (d+1)) (h : ⊤ ≤ patch C D x v p) : Γ(X, ⊤) :=
  binary (ratios C x p.1 (h.trans inf_le_left)) (ratios D v p.2 (h.trans inf_le_right))

lemma equation_zero (p q : Fin 2 × Fin (d+1))
    (hp : ⊤ ≤ patch C D x v p) (hq : ⊤ ≤ patch C D x v q)
    (hz : equation C D x v q hq = 0) : equation C D x v p hp = 0 := by
  unfold equation at *
  rw [binary_scale (ratios_overlap C x p.1 (hp.trans inf_le_left) q.1 (hq.trans inf_le_left))
    (ratios_overlap D v p.2 (hp.trans inf_le_right) q.2 (hq.trans inf_le_right)), hz, zero_mul]

lemma equation_comp (p : Fin 2 × Fin (d+1)) (h : ⊤ ≤ patch C D x v p) (g : Y ⟶ X)
    (h' : ⊤ ≤ patch C D (g ≫ x) (g ≫ v) p) :
    g.appTop (equation C D x v p h) = equation C D (g ≫ x) (g ≫ v) p h' := by
  change g.appTop.hom (binary _ _) = _
  rw [binary_map]
  congr 1 <;> funext k <;> exact ratios_comp _ _ _ _ g k

def patchSection (p : Fin 2 × Fin (d+1)) : Γ((patch C D x v p).toScheme, ⊤) :=
  let U := patch C D x v p
  equation C D (U.ι ≫ x) (U.ι ≫ v) p U.ι_preimage_self.ge

/-- The scheme-theoretic union of the chart zero schemes. -/
def incidence : X.IdealSheafData :=
  ⨅ p, (principal (patchSection C D x v p)).map (patch C D x v p).ι

lemma equation_congr (x' : X ⟶ (projectiveSpace S 1).left)
    (v' : X ⟶ (projectiveSpace S d).left) (ex : x = x') (ev : v = v')
    (p : Fin 2 × Fin (d+1)) (h : ⊤ ≤ patch C D x v p) (h' : ⊤ ≤ patch C D x' v' p) :
    equation C D x v p h = equation C D x' v' p h' := by subst x' v'; rfl

lemma section_eval (p : Fin 2 × Fin (d+1)) (f : Y ⟶ X)
    (a : Y ⟶ (patch C D x v p).toScheme) (ha : a ≫ (patch C D x v p).ι = f)
    (h : ⊤ ≤ patch C D (f ≫ x) (f ≫ v) p) :
    a.appTop (patchSection C D x v p) = equation C D (f ≫ x) (f ≫ v) p h := by
  let U := patch C D x v p
  have h' : ⊤ ≤ patch C D (a ≫ U.ι ≫ x) (a ≫ U.ι ≫ v) p :=
    a.preimage_mono U.ι_preimage_self.ge
  exact (equation_comp C D (U.ι ≫ x) (U.ι ≫ v) p U.ι_preimage_self.ge a h').trans
    (equation_congr C D _ _ _ _ (by rw [← Category.assoc, ha])
      (by rw [← Category.assoc, ha]) p h' h)

lemma incidence_patch [IsLocallyNoetherian X] (p : Fin 2 × Fin (d+1)) :
    (incidence C D x v).comap (patch C D x v p).ι = principal (patchSection C D x v p) := by
  apply glue_restrict
  intro i j Z a b hab hz
  let f := a ≫ (patch C D x v i).ι
  have hi : ⊤ ≤ patch C D (f ≫ x) (f ≫ v) i :=
    a.preimage_mono (patch C D x v i).ι_preimage_self.ge
  have hj : ⊤ ≤ patch C D (f ≫ x) (f ≫ v) j := by
    unfold f
    rw [hab]
    exact b.preimage_mono (patch C D x v j).ι_preimage_self.ge
  rw [section_eval C D x v i f a rfl hi]
  rw [section_eval C D x v j f b hab.symm hj] at hz
  exact equation_zero C D _ _ i j hi hj hz

lemma incidence_test [IsLocallyNoetherian X] (p : Fin 2 × Fin (d+1)) (f : Y ⟶ X)
    (h : ⊤ ≤ patch C D (f ≫ x) (f ≫ v) p) :
    (incidence C D x v).comap f = principal (equation C D (f ≫ x) (f ≫ v) p h) := by
  have hr : Set.range f ⊆ Set.range (patch C D x v p).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact h (show y ∈ (⊤ : Y.Opens) from trivial)
  let a := IsOpenImmersion.lift (patch C D x v p).ι f hr
  have ha : a ≫ (patch C D x v p).ι = f := IsOpenImmersion.lift_fac _ _ _
  rw [← section_eval C D x v p f a ha h, ← principal_comap, ← incidence_patch,
    ← comap_comp, ha]
end

open private chart_hom_ext exists_chart_hom from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

section
variable {X S : Scheme.{u}} {d : ℕ} (D : StandardCharts S d)
  (f g : X ⟶ (projectiveSpace S d).left)

lemma ratios_ext {i j : Fin (d+1)} (hi : ⊤ ≤ f ⁻¹ᵁ D.opens i)
    (hj : ⊤ ≤ g ⁻¹ᵁ D.opens j) (hb : f ≫ (projectiveSpace S d).hom = g ≫ (projectiveSpace S d).hom)
    (u : Γ(X, ⊤)ˣ) (h : ∀ k, ratios D g j hj k = ratios D f i hi k * (u : Γ(X, ⊤))) :
    f = g := by
  have hu : IsUnit (ratios D g j hj i) := by rw [h, ratios_self, one_mul]; exact u.isUnit
  have hg : ⊤ ≤ g ⁻¹ᵁ D.opens i := by
    have e := Scheme.basicOpen_appLE g ⊤ (D.opens j) hj (D.coord j i)
    rw [SchemeFoundations.RelativeProjectiveSpace.standardCharts_overlapOpen,
      Scheme.Hom.preimage_inf, top_unique hj, top_inf_eq, top_inf_eq] at e
    exact (e.symm.trans (X.basicOpen_of_isUnit hu)).ge
  apply chart_hom_ext D i hi hg hb
  intro k
  have he := ratios_overlap D g j hj i hg k
  rw [h i, ratios_self, one_mul, h k] at he
  exact (u.isUnit.mul_left_inj.mp he).symm
end

open GeoVolumeTwo.Hilb
section
variable {d : ℕ} (C : StandardCharts base.{u} 1) (D : StandardCharts base.{u} d)

abbrev parameter (d : ℕ) := projectiveSpace base.{u} d

lemma universal_noetherian (d : ℕ) :
    IsLocallyNoetherian (space line (parameter.{u} d)) := by
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have : IsLocallyNoetherian base.{u} := by unfold base; exact isLocallyNoetherian_Spec.mpr inferInstance
  have : IsProper (parameter d).hom := SchemeFoundations.ProperProjectiveSpace.isProper base d
  have : IsLocallyNoetherian (parameter.{u} d).left :=
    LocallyOfFiniteType.isLocallyNoetherian (parameter d).hom
  have : IsProper line.{u}.hom := (MODA03.projectiveLine base).1
  unfold space
  infer_instance

def universalIdeal : (space line (parameter d)).IdealSheafData :=
  incidence C D (pullback.fst _ _) (proj line (parameter d))

variable {T U : Over base.{u}}
def zeroIdeal (f : T ⟶ parameter d) : (space line T).IdealSheafData :=
  (universalIdeal C D).comap (change line f)

lemma zeroIdeal_comp (g : U ⟶ T) (f : T ⟶ parameter d) :
    zeroIdeal C D (g ≫ f) = (zeroIdeal C D f).comap (change line g) := by
  rw [zeroIdeal, HilbFunctor.changeComp, comap_comp]; rfl

lemma zero_test {Z : Scheme.{u}} (f : T ⟶ parameter d) (a : Z ⟶ space line T)
    (x : Z ⟶ line.left) (v : Z ⟶ (parameter d).left)
    (hx : a ≫ pullback.fst _ _ = x) (hv : a ≫ proj line T ≫ f.left = v)
    (p : Fin 2 × Fin (d+1)) (h : ⊤ ≤ patch C D x v p) :
    (zeroIdeal C D f).comap a = principal (equation C D x v p h) := by
  have : IsLocallyNoetherian (space line (parameter.{u} d)) := universal_noetherian d
  rw [zeroIdeal, universalIdeal, ← comap_comp]
  have he : (a ≫ change line f) ≫ pullback.fst _ _ = x := by
    simpa only [Category.assoc, change, pullback.lift_fst] using hx
  have he' : (a ≫ change line f) ≫ proj line (parameter d) = v := by
    simpa only [Category.assoc, change, proj, pullback.lift_snd] using hv
  clear hx hv
  subst x v
  exact incidence_test _ _ _ _ p _ h
end

section
open Polynomial
variable {d : ℕ} {R : Type u} [CommRing R]

lemma binary_first (x : Fin 2 → R[X]) (e : x 0 = 1) (h : x 1 = X)
    (v : Fin (d+1) → R) :
    binary x (Polynomial.C ∘ v) = form v := by
  simp [binary, form, e, h]

lemma binary_second (x : Fin 2 → R[X]) (e : x 1 = 1) (h : x 0 = X)
    (v : Fin (d+1) → R) :
    binary x (Polynomial.C ∘ v) = form (v ∘ Fin.rev) := by
  unfold binary form
  apply Fintype.sum_equiv Fin.revPerm
  intro k
  simp [e,h,Fin.revPerm,Fin.val_rev]

lemma testAffine (T : Scheme.{u}) [IsAffine T] (A : CommRingCat.{u}) (s : Γ(T, ⊤) ⟶ A) :
    ∃ g : Spec A ⟶ T, g.appTop ≫ (Scheme.ΓSpecIso A).hom = s := by
  refine ⟨Spec.map s ≫ T.isoSpec.inv, ?_⟩
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality,
    ← Scheme.toSpecΓ_appTop, ← Category.assoc, ← Scheme.Hom.comp_appTop]
  change (T.isoSpec.hom ≫ T.isoSpec.inv).appTop ≫ s = s
  rw [Iso.hom_inv_id]; exact Category.id_comp s

lemma principal_span {Z : Scheme.{u}} [IsAffine Z] {s t : Γ(Z, ⊤)}
    (he : principal s = principal t) (φ : Γ(Z, ⊤) →+* R) :
    Ideal.span {φ s} = Ideal.span {φ t} := by
  have he' := congrArg (fun I : Z.IdealSheafData => I.ideal ⟨⊤, isAffineOpen_top Z⟩) he
  have hh : Ideal.span {s} = Ideal.span {t} := by simpa [principal] using he'
  simpa only [Ideal.map_span, Set.image_singleton] using congrArg (Ideal.map φ) hh
end

section
variable {d : ℕ} (C : StandardCharts base.{u} 1) (D : StandardCharts base.{u} d)
  {T : Over base.{u}} {Z : Scheme.{u}} (s : Z ⟶ T.left)
  (x : Z ⟶ line.left) (hx : x ≫ line.hom = s ≫ T.hom)
  (i : Fin 2) (hi : ⊤ ≤ x ⁻¹ᵁ C.opens i)

include hi in
lemma equation_pull (f : T ⟶ parameter d) (j : Fin (d+1)) (hj : ⊤ ≤ f.left ⁻¹ᵁ D.opens j)
    (φ : Γ(Z, ⊤) →+* Polynomial Γ(T.left, ⊤))
    (hφ : ∀ r, φ (s.appTop r) = Polynomial.C r) :
    φ (equation C D x (s ≫ f.left) (i,j) (le_inf hi (s.preimage_mono hj))) =
      binary (φ ∘ ratios C x i hi) (Polynomial.C ∘ ratios D f.left j hj) := by
  unfold equation
  rw [binary_map]
  congr 1
  funext k
  exact (congrArg φ (ratios_comp D f.left j hj s k).symm).trans (hφ _)

include hi hx in
lemma test_span [IsAffine Z] (f g : T ⟶ parameter d)
    (j k : Fin (d+1)) (hj : ⊤ ≤ f.left ⁻¹ᵁ D.opens j) (hk : ⊤ ≤ g.left ⁻¹ᵁ D.opens k)
    (φ : Γ(Z, ⊤) →+* Polynomial Γ(T.left, ⊤))
    (hφ : ∀ r, φ (s.appTop r) = Polynomial.C r)
    (he : zeroIdeal C D f = zeroIdeal C D g) :
    Ideal.span {binary (φ ∘ ratios C x i hi) (Polynomial.C ∘ ratios D f.left j hj)} =
      Ideal.span {binary (φ ∘ ratios C x i hi) (Polynomial.C ∘ ratios D g.left k hk)} := by
  let a : Z ⟶ space line T := pullback.lift x s hx
  have ha : a ≫ pullback.fst line.hom T.hom = x := pullback.lift_fst _ _ _
  have hb : a ≫ proj line T = s := pullback.lift_snd _ _ _
  have hh := congrArg (fun I : (space line T).IdealSheafData => I.comap a) he
  change (zeroIdeal C D f).comap a = (zeroIdeal C D g).comap a at hh
  rw [zero_test C D f a x (s ≫ f.left) ha (by rw [← Category.assoc, hb]) (i,j)
        (le_inf hi (s.preimage_mono hj)),
      zero_test C D g a x (s ≫ g.left) ha (by rw [← Category.assoc, hb]) (i,k)
        (le_inf hi (s.preimage_mono hk))] at hh
  rw [← equation_pull C D s x i hi f j hj φ hφ, ← equation_pull C D s x i hi g k hk φ hφ]
  exact principal_span hh φ
end

section
variable {d : ℕ} (C : StandardCharts base.{u} 1) (D : StandardCharts base.{u} d)
  {T : Over base.{u}} (f g : T ⟶ parameter d)

lemma polynomial_test [IsAffine T.left]
    (j k : Fin (d+1)) (hj : ⊤ ≤ f.left ⁻¹ᵁ D.opens j) (hk : ⊤ ≤ g.left ⁻¹ᵁ D.opens k)
    (he : zeroIdeal C D f = zeroIdeal C D g)
    (i : Fin 2) (r : Fin 2 → Polynomial Γ(T.left, ⊤)) (hr : r i = 1) :
    Ideal.span {binary r (Polynomial.C ∘ ratios D f.left j hj)} =
      Ideal.span {binary r (Polynomial.C ∘ ratios D g.left k hk)} := by
  let A := CommRingCat.of (Polynomial Γ(T.left, ⊤))
  let e := Scheme.ΓSpecIso A
  obtain ⟨s,hs⟩ := testAffine T.left A (CommRingCat.ofHom Polynomial.C)
  have hφ : ∀ t, e.hom.hom (s.appTop t) = Polynomial.C t :=
    fun t => congrArg (fun m : Γ(T.left, ⊤) ⟶ A => m.hom t) hs
  obtain ⟨x,hi,hx,hc⟩ := exists_chart_hom C i (s ≫ T.hom) (fun l => e.inv (r l))
    (by rw [hr]; exact map_one e.inv.hom)
  have hrat : e.hom.hom ∘ ratios C x i hi = r := by
    funext l
    rw [Function.comp_apply, ratios, hc]
    exact CommRingCat.hom_inv_apply e _
  have h := test_span C D s x hx i hi f g j k hj hk e.hom.hom hφ he
  rw [hrat] at h
  exact h

lemma affine_unique [IsAffine T.left]
    (j k : Fin (d+1)) (hj : ⊤ ≤ f.left ⁻¹ᵁ D.opens j) (hk : ⊤ ≤ g.left ⁻¹ᵁ D.opens k)
    (he : zeroIdeal C D f = zeroIdeal C D g) : f = g := by
  let x : Fin 2 → Polynomial Γ(T.left, ⊤) := ![1, Polynomial.X]
  let y : Fin 2 → Polynomial Γ(T.left, ⊤) := ![Polynomial.X, 1]
  have e := polynomial_test C D f g j k hj hk he 0 x rfl
  have e' := polynomial_test C D f g j k hj hk he 1 y rfl
  rw [binary_first x rfl rfl, binary_first x rfl rfl] at e
  rw [binary_second y rfl rfl, binary_second y rfl rfl] at e'
  obtain ⟨u,hu⟩ := form_unique _ _ j (by rw [ratios_self]; exact isUnit_one) e e'
  exact Over.OverMorphism.ext (ratios_ext D f.left g.left hj hk ((Over.w f).trans (Over.w g).symm) u hu)
end

section
variable {d : ℕ} (C : StandardCharts base.{u} 1) (D : StandardCharts base.{u} d)
  {T : Over base.{u}}

def overMap {Y : Scheme.{u}} (u : Y ⟶ T.left) : Over.mk (u ≫ T.hom) ⟶ T :=
  Over.homMk u rfl

lemma zeroIdeal_injective : Function.Injective (zeroIdeal C D (T := T)) := by
  intro f g he
  apply Over.OverMorphism.ext
  apply Scheme.hom_ext_of_forall
  intro t
  obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (D.cover.ge (show f.left t ∈ (⊤ : (parameter d).left.Opens) from trivial))
  obtain ⟨k,hk⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (D.cover.ge (show g.left t ∈ (⊤ : (parameter d).left.Opens) from trivial))
  let V := f.left ⁻¹ᵁ D.opens j ⊓ g.left ⁻¹ᵁ D.opens k
  obtain ⟨_, ⟨W,hW,rfl⟩, ht, hw : W ≤ V⟩ :=
    T.left.isBasis_affineOpens.exists_subset_of_mem_open (show t ∈ V from ⟨hj,hk⟩) V.isOpen
  refine ⟨W, ht, ?_⟩
  let u := overMap (T := T) (Scheme.Opens.ι W)
  have hA : IsAffine (Over.mk ((Scheme.Opens.ι W) ≫ T.hom)).left := hW
  have eq : zeroIdeal C D (u ≫ f) = zeroIdeal C D (u ≫ g) := by
    rw [zeroIdeal_comp, zeroIdeal_comp, he]
  exact congrArg (fun l => Over.Hom.left l)
    (affine_unique C D (u ≫ f) (u ≫ g) j k
      (fun z _ => (hw z.2).1) (fun z _ => (hw z.2).2) eq)
end

section
variable {X : Scheme.{u}} {ι : Type*} (U : ι → X.Opens) (cover : ⨆ i, U i = ⊤)
include cover in
lemma ideal_le_on_cover (I J : X.IdealSheafData)
    (H : ∀ i, I.comap (U i).ι ≤ J.comap (U i).ι) : I ≤ J := by
  let V (i : ι) := J.subschemeι ⁻¹ᵁ U i
  have hc : TopologicalSpace.IsOpenCover V :=
    .mk (top_unique fun z _ => by
      obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (cover.ge (show J.subschemeι z ∈ (⊤ : X.Opens) from trivial))
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i,hi⟩)
  let W := J.subscheme.openCoverOfIsOpenCover V hc
  suffices I ≤ ⨅ i, (W.f i ≫ J.subschemeι).ker by
    rwa [Scheme.Hom.iInf_ker_openCover_map_comp, ker_subschemeι] at this
  refine le_iInf fun i => ?_
  change I ≤ ((V i).ι ≫ J.subschemeι).ker
  let a := J.subschemeι.resLE (U i) (V i) le_rfl
  have ha : a ≫ (U i).ι = (V i).ι ≫ J.subschemeι := Scheme.Hom.resLE_comp_ι _ _
  rw [← ha, Scheme.Hom.ker_comp, le_map_iff_comap_le]
  refine (H i).trans ?_
  rw [← le_map_iff_comap_le, ← Scheme.Hom.ker_comp, ha]
  exact J.ker_subschemeι.ge.trans (Scheme.Hom.le_ker_comp _ _)

include cover in
lemma ideal_eq_on_cover (I J : X.IdealSheafData)
    (H : ∀ i, I.comap (U i).ι = J.comap (U i).ι) : I = J :=
  le_antisymm (ideal_le_on_cover U cover I J fun i => (H i).le)
    (ideal_le_on_cover U cover J I fun i => (H i).ge)
end

section
variable {T : Over base.{u}}

abbrev inc (T : Over base.{u}) (U : T.left.Opens) : Over.mk (U.ι ≫ T.hom) ⟶ T :=
  overMap U.ι

lemma ideal_eq_base {ι : Type*} (U : ι → T.left.Opens) (cover : ⨆ i, U i = ⊤)
    (I J : (space line T).IdealSheafData)
    (H : ∀ i, I.comap (change line (inc T (U i))) = J.comap (change line (inc T (U i)))) :
    I = J := by
  let V (i : ι) := proj line T ⁻¹ᵁ U i
  have hc : ⨆ i, V i = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (cover.ge (show proj line T z ∈ (⊤ : T.left.Opens) from trivial))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i,hi⟩
  apply ideal_eq_on_cover V hc
  intro i
  let sq := HilbFunctor.changeSquare line (inc T (U i))
  let a := (proj line T).resLE (U i) (V i) le_rfl
  have he : (V i).ι ≫ proj line T = a ≫ (inc T (U i)).left :=
    (Scheme.Hom.resLE_comp_ι _ _).symm
  let b := sq.lift (V i).ι a he
  have hb : b ≫ change line (inc T (U i)) = (V i).ι := sq.lift_fst _ _ _
  rw [← hb, comap_comp, comap_comp, H]

variable {d : ℕ} (C : StandardCharts base.{u} 1) (D : StandardCharts base.{u} d)

lemma glue_points (I : (space line T).IdealSheafData)
    (loc : ∀ t : T.left, ∃ (U : T.left.Opens), t ∈ U ∧
      ∃ f : Over.mk (U.ι ≫ T.hom) ⟶ parameter d,
        zeroIdeal C D f = I.comap (change line (inc T U))) :
    ∃ f : T ⟶ parameter d, zeroIdeal C D f = I := by
  choose U hu f hf using loc
  have hc : TopologicalSpace.IsOpenCover U :=
    .mk (top_unique fun t _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨t,hu t⟩)
  let W := T.left.openCoverOfIsOpenCover U hc
  have hcompat (i j : T.left) : pullback.fst (U i).ι (U j).ι ≫ (f i).left =
      pullback.snd (U i).ι (U j).ι ≫ (f j).left := by
    let a := pullback.fst (U i).ι (U j).ι
    let b := pullback.snd (U i).ι (U j).ι
    let R := Over.mk (a ≫ (U i).ι ≫ T.hom)
    let l : R ⟶ Over.mk ((U i).ι ≫ T.hom) := Over.homMk a rfl
    let r : R ⟶ Over.mk ((U j).ι ≫ T.hom) := Over.homMk b (pullback.condition_assoc _).symm
    have w : l ≫ inc T (U i) = r ≫ inc T (U j) := Over.OverMorphism.ext pullback.condition
    have e : l ≫ f i = r ≫ f j := by
      apply zeroIdeal_injective C D
      rw [zeroIdeal_comp, zeroIdeal_comp, hf, hf, ← comap_comp, ← comap_comp,
        ← HilbFunctor.changeComp, ← HilbFunctor.changeComp, w]
    exact congrArg (fun m => Over.Hom.left m) e
  let p := W.glueMorphisms (fun i => (f i).left) hcompat
  have hp (i : T.left) : (U i).ι ≫ p = (f i).left := W.ι_glueMorphisms _ hcompat i
  have hb : p ≫ (parameter d).hom = T.hom := by
    apply W.hom_ext
    intro i
    change (U i).ι ≫ _ = _
    rw [← Category.assoc, hp, Over.w]; rfl
  let g : T ⟶ parameter d := Over.homMk p hb
  refine ⟨g, ideal_eq_base U hc _ _ ?_⟩
  intro i
  have hg : inc T (U i) ≫ g = f i := Over.OverMorphism.ext (hp i)
  rw [← zeroIdeal_comp, hg, hf]
end



section
variable {Z Y : Scheme.{u}} [IsAffine Y]
abbrev poly (Y : Scheme.{u}) := CommRingCat.of (Polynomial Γ(Y, ⊤))
abbrev polySpec (Y : Scheme.{u}) := Spec (poly Y)
abbrev polyX (Y : Scheme.{u}) := (Scheme.ΓSpecIso (poly Y)).inv (Polynomial.X : Polynomial Γ(Y, ⊤))

variable (s : polySpec Y ⟶ Y)
    (hs : s.appTop ≫ (Scheme.ΓSpecIso (poly Y)).hom = CommRingCat.ofHom Polynomial.C)

include hs in
lemma polynomial_lift (g : Z ⟶ Y) (t : Γ(Z, ⊤)) :
    ∃ a : Z ⟶ polySpec Y, a ≫ s = g ∧ a.appTop (polyX Y) = t := by
  let e := Scheme.ΓSpecIso (poly Y)
  let φ : poly Y ⟶ Γ(Z, ⊤) := CommRingCat.ofHom (Polynomial.eval₂RingHom g.appTop.hom t)
  let a := (ΓSpec.adjunction.homEquiv Z (.op (poly Y))) φ.op
  have ha : e.inv ≫ a.appTop = φ := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ
  have he : s.appTop = CommRingCat.ofHom Polynomial.C ≫ e.inv := (Iso.eq_comp_inv _).mpr hs
  refine ⟨a, AlgebraicGeometry.ext_of_isAffine ?_, ?_⟩
  · rw [Scheme.Hom.comp_appTop, he, Category.assoc, ha]
    apply CommRingCat.hom_ext
    ext r
    exact Polynomial.eval₂_C _ _
  · change (e.inv ≫ a.appTop).hom (Polynomial.X : Polynomial Γ(Y, ⊤)) = t
    rw [ha]
    exact Polynomial.eval₂_X g.appTop.hom t

omit [IsAffine Y] in
include hs in
lemma polynomial_ext (a b : Z ⟶ polySpec Y)
    (h : a ≫ s = b ≫ s) (ht : a.appTop (polyX Y) = b.appTop (polyX Y)) : a = b := by
  let e := Scheme.ΓSpecIso (poly Y)
  have he : s.appTop = CommRingCat.ofHom Polynomial.C ≫ e.inv := (Iso.eq_comp_inv _).mpr hs
  have ha := congrArg Scheme.Hom.appTop h
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, he, Category.assoc, Category.assoc] at ha
  apply AlgebraicGeometry.ext_of_isAffine
  apply (cancel_epi e.inv).mp
  apply CommRingCat.hom_ext
  exact Polynomial.ringHom_ext (fun r => congrArg (fun m : Γ(Y, ⊤) ⟶ Γ(Z, ⊤) => m.hom r) ha) ht
end

section
variable {X Y Z : Scheme.{u}}

lemma open_by_lift (u : X ⟶ Y) [Mono u] (V : Y.Opens)
    (hu : ⊤ ≤ u ⁻¹ᵁ V) (a : V.toScheme ⟶ X) (ha : a ≫ u = V.ι) :
    IsOpenImmersion u ∧ (V : Set Y) = Set.range u := by
  have hr : Set.range u ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨x,rfl⟩
    exact hu (show x ∈ (⊤ : X.Opens) from trivial)
  let b := IsOpenImmersion.lift V.ι u hr
  have hb : b ≫ V.ι = u := IsOpenImmersion.lift_fac _ _ _
  have : IsIso b := ⟨a, (cancel_mono u).mp (by rw [Category.assoc, ha, hb, Category.id_comp]),
    (cancel_mono V.ι).mp (by rw [Category.assoc, hb, ha, Category.id_comp])⟩
  constructor
  · rw [← hb]; infer_instance
  · rw [← V.range_ι]
    exact Set.Subset.antisymm (by rw [← ha, Scheme.Hom.comp_base, TopCat.coe_comp]; exact Set.range_comp_subset_range _ _) hr

lemma ratios_naturality {S : Scheme.{u}} {n : ℕ} (C : StandardCharts S n)
    {a : X ⟶ Y} {x : Y ⟶ (projectiveSpace S n).left} {y : X ⟶ (projectiveSpace S n).left}
    (h : a ≫ x = y) (i : Fin (n+1)) (hi : ⊤ ≤ x ⁻¹ᵁ C.opens i)
    (hi' : ⊤ ≤ y ⁻¹ᵁ C.opens i) (k : Fin (n+1)) :
    a.appTop (ratios C x i hi k) = ratios C y i hi' k := by
  subst y; exact ratios_comp _ _ _ _ _ _
end

section
variable (C : StandardCharts base.{u} 1) {T : Over base.{u}} {Y : Scheme.{u}} [IsAffine Y] (u : Y ⟶ T.left) [Mono u]
  (s : polySpec Y ⟶ Y)
  (hs : s.appTop ≫ (Scheme.ΓSpecIso (poly Y)).hom = CommRingCat.ofHom Polynomial.C)
  (x : polySpec Y ⟶ line.left) (i j : Fin 2)
  (hi : ⊤ ≤ x ⁻¹ᵁ C.opens i) (hij : i ≠ j)
  (ht : ratios C x i hi j = polyX Y)
  (a : polySpec Y ⟶ space line T)
  (ha : a ≫ pullback.fst _ _ = x) (hb : a ≫ proj line T = s ≫ u)

omit [IsAffine Y] in
include hs hi ht ha hb in
lemma lineChart_mono : Mono a := by
  constructor
  intro Z f g e
  apply polynomial_ext s hs
  · apply (cancel_mono u).mp
    rw [Category.assoc, Category.assoc, ← hb, ← Category.assoc, e, Category.assoc]
  · have h : f ≫ x = g ≫ x := by
      rw [← ha, ← Category.assoc, e, Category.assoc]
    rw [← ht]
    exact (ratios_naturality C h i hi (g.preimage_mono hi) j).trans (ratios_comp C x i hi g j).symm

omit [Mono u] in
include hs hi ht ha hb hij in
lemma lineChart_lift {Z : Scheme.{u}} (f : Z ⟶ space line T)
    (g : Z ⟶ Y) (hg : f ≫ proj line T = g ≫ u)
    (hf : ⊤ ≤ (f ≫ pullback.fst line.hom T.hom) ⁻¹ᵁ C.opens i) :
    ∃ b, b ≫ a = f := by
  let y := f ≫ pullback.fst line.hom T.hom
  obtain ⟨b,hbs,hbt⟩ := polynomial_lift s hs g (ratios C y i hf j)
  have hbp : (b ≫ a) ≫ proj line T = f ≫ proj line T := by
    rw [Category.assoc, hb, ← Category.assoc, hbs, hg]
  refine ⟨b, pullback.hom_ext ?_ hbp⟩
  rw [Category.assoc, ha]
  apply chart_hom_ext C i (b.preimage_mono hi) hf
  · exact specULiftZIsTerminal.hom_ext _ _
  · intro k
    change ratios C (b ≫ x) i _ k = ratios C y i hf k
    rcases show k = i ∨ k = j by omega with h|h
    · subst k; rw [ratios_self, ratios_self]
    · subst k; rw [← ratios_comp C x i hi b j, ht, hbt]

end

section
variable (C : StandardCharts base.{u} 1) {T : Over base.{u}} (U : T.left.affineOpens)
  (s : polySpec U.1.toScheme ⟶ U.1.toScheme)
  (hs : s.appTop ≫ (Scheme.ΓSpecIso (poly U.1.toScheme)).hom = CommRingCat.ofHom Polynomial.C)
  (x : polySpec U.1.toScheme ⟶ line.left) (i j : Fin 2)
  (hi : ⊤ ≤ x ⁻¹ᵁ C.opens i) (hij : i ≠ j)
  (ht : ratios C x i hi j = polyX U.1.toScheme)
  (a : polySpec U.1.toScheme ⟶ space line T)
  (ha : a ≫ pullback.fst _ _ = x) (hb : a ≫ proj line T = s ≫ U.1.ι)

include hs hi ht ha hb hij in
lemma lineChart_open : IsOpenImmersion a ∧
    ((pullback.fst line.hom T.hom ⁻¹ᵁ C.opens i ⊓ proj line T ⁻¹ᵁ U.1 :
      (space line T).Opens) : Set (space line T)) = Set.range a := by
  let V : (space line T).Opens :=
    pullback.fst line.hom T.hom ⁻¹ᵁ C.opens i ⊓ proj line T ⁻¹ᵁ U.1
  have hva : ⊤ ≤ a ⁻¹ᵁ V := by
    unfold V; rw [Scheme.Hom.preimage_inf]
    refine le_inf ?_ ?_
    · change ⊤ ≤ (a ≫ pullback.fst _ _) ⁻¹ᵁ _
      rw [ha]; exact hi
    · change ⊤ ≤ (a ≫ proj line T) ⁻¹ᵁ _
      rw [hb]
      exact fun z _ => (s z).2
  let g := (proj line T).resLE U.1 V inf_le_right
  obtain ⟨b,hb'⟩ := lineChart_lift C U.1.ι s hs x i j hi hij ht a ha hb V.ι g
    (Scheme.Hom.resLE_comp_ι _ _).symm (fun z _ => z.2.1)
  have := lineChart_mono C U.1.ι s hs x i j hi ht a ha hb
  exact open_by_lift a V hva b hb'
end

open scoped nonZeroDivisors
section
variable {X Y : Scheme.{u}}
lemma effective_at [IsAffine Y] (a : Y ⟶ X) [IsOpenImmersion a] (I : X.IdealSheafData)
    (s : Γ(Y, ⊤)) (hs : s ∈ nonZeroDivisors _) (he : I.comap a = principal s)
    (x : X) (hx : x ∈ Set.range a) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (t : Γ(X,U.1)),
      t ∈ nonZeroDivisors _ ∧ I.ideal U = Ideal.span {t} := by
  let V : Y.affineOpens := ⟨⊤,isAffineOpen_top _⟩
  let U : X.affineOpens := ⟨a ''ᵁ V.1, V.2.image_of_isOpenImmersion a⟩
  let e := a.appIso V.1
  have he' : (I.ideal U).comap e.inv.hom = Ideal.span {s} := by
    rw [← show (I.comap a).ideal V = (I.ideal U).comap e.inv.hom from
      Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion _ _ _, he]
    simp [principal,V]
  refine ⟨U, ?_, e.inv s, ?_, ?_⟩
  · obtain ⟨y,rfl⟩ := hx
    exact ⟨y,trivial,rfl⟩
  · apply mem_nonZeroDivisors_of_injective
      (f := e.hom.hom) (ConcreteCategory.bijective_of_isIso e.hom).1
    exact (show e.hom.hom (e.inv s) = s from CommRingCat.hom_inv_apply _ _).symm ▸ hs
  · rw [← Ideal.map_comap_of_surjective e.inv.hom
        (ConcreteCategory.bijective_of_isIso e.inv).2 (I.ideal U), he',
        Ideal.map_span, Set.image_singleton]
end

section
variable {d : ℕ} (C : StandardCharts base.{u} 1) (D : StandardCharts base.{u} d)
  {T : Over base.{u}} (f : T ⟶ parameter d)

lemma chart_regular {Y : Scheme.{u}} (s : polySpec Y ⟶ Y)
    (hs : s.appTop ≫ (Scheme.ΓSpecIso (poly Y)).hom = CommRingCat.ofHom Polynomial.C)
    (u : Y ⟶ T.left) (k : Fin (d+1)) (hk : ⊤ ≤ (u ≫ f.left) ⁻¹ᵁ D.opens k)
    (x : polySpec Y ⟶ line.left) (i j : Fin 2) (hi : ⊤ ≤ x ⁻¹ᵁ C.opens i)
    (hij : i ≠ j) (ht : ratios C x i hi j = polyX Y) :
    equation C D x (s ≫ u ≫ f.left) (i,k) (le_inf hi (s.preimage_mono hk)) ∈
      nonZeroDivisors _ := by
  let e := Scheme.ΓSpecIso (poly Y)
  let v := ratios D (u ≫ f.left) k hk
  let y : Fin 2 → Polynomial Γ(Y, ⊤) := e.hom.hom ∘ ratios C x i hi
  have hy : y i = 1 := by simp [y,ratios_self]
  have hy' : y j = Polynomial.X := by
    rw [show y j = e.hom.hom (ratios C x i hi j) from rfl, ht]
    exact CommRingCat.hom_inv_apply e _
  have hφ : ∀ t, e.hom.hom (s.appTop t) = Polynomial.C t :=
    fun t => congrArg (fun m : Γ(Y, ⊤) ⟶ poly Y => m.hom t) hs
  apply mem_nonZeroDivisors_of_injective (f := e.hom.hom) (ConcreteCategory.bijective_of_isIso e.hom).1
  let g : Over.mk (u ≫ T.hom) ⟶ parameter d := overMap u ≫ f
  have he := equation_pull C D (T := Over.mk (u ≫ T.hom)) s x i hi g k hk e.hom.hom hφ
  have heq : e.hom.hom (equation C D x (s ≫ u ≫ f.left) (i,k) (le_inf hi (s.preimage_mono hk))) =
      binary y (Polynomial.C ∘ v) := he
  rw [heq]
  have hv : v k = 1 := ratios_self _ _ _ _
  rcases show (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [binary_first y hy hy']
    apply Polynomial.mem_nonZeroDivisors_of_coeff_mem k
    rw [form_coeff,hv]; exact one_mem _
  · rw [binary_second y hy hy']
    apply Polynomial.mem_nonZeroDivisors_of_coeff_mem k.rev
    rw [form_coeff, Function.comp_apply, Fin.rev_rev, hv]; exact one_mem _

lemma zero_effective : IsEffectiveCartier (zeroIdeal C D f) := by
  intro z
  obtain ⟨i,hzi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (C.cover.ge (show pullback.fst line.hom T.hom z ∈ (⊤ : line.left.Opens) from trivial))
  obtain ⟨k,hzk⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (D.cover.ge (show f.left (proj line T z) ∈ (⊤ : (parameter d).left.Opens) from trivial))
  obtain ⟨W,hW,hz,hw⟩ := exists_isAffineOpen_mem_and_subset
    (show proj line T z ∈ f.left ⁻¹ᵁ D.opens k from hzk)
  let U : T.left.affineOpens := ⟨W,hW⟩
  let Y := U.1.toScheme
  have hk : ⊤ ≤ (U.1.ι ≫ f.left) ⁻¹ᵁ D.opens k := fun y _ => hw y.2
  have : IsAffine Y := hW
  obtain ⟨s,hs⟩ := testAffine Y (poly Y) (CommRingCat.ofHom Polynomial.C)
  let j := i.rev
  have hij : i ≠ j := by unfold j; fin_cases i <;> decide
  obtain ⟨x,hi,hx,hc⟩ := exists_chart_hom C i ((s ≫ U.1.ι) ≫ T.hom)
    (fun l => if l = i then 1 else polyX Y) (ite_eq_left rfl)
  have ht : ratios C x i hi j = polyX Y := (hc j).trans (ite_eq_right hij.symm)
  let a : polySpec Y ⟶ space line T := pullback.lift x (s ≫ U.1.ι) hx
  have ha : a ≫ pullback.fst _ _ = x := pullback.lift_fst _ _ _
  have hb : a ≫ proj line T = s ≫ U.1.ι := pullback.lift_snd _ _ _
  obtain ⟨ho,hr⟩ := lineChart_open C U s hs x i j hi hij ht a ha hb
  exact effective_at a _ _ (chart_regular C D f s hs U.1.ι k hk x i j hi hij ht)
    (zero_test C D f a x (s ≫ U.1.ι ≫ f.left) ha (by rw [← Category.assoc, hb, Category.assoc])
      (i,k) (le_inf hi (s.preimage_mono hk))) z (hr ▸ (show z ∈
        (pullback.fst line.hom T.hom ⁻¹ᵁ C.opens i ⊓ proj line T ⁻¹ᵁ U.1 :
          (space line T).Opens) from ⟨hzi,hz⟩))

lemma zero_relative : Divisor.Relative line (zeroIdeal C D f) := by
  intro U g
  unfold Divisor.inverse
  rw [← zeroIdeal_comp]
  exact zero_effective C D _

lemma zero_finite_free :
    let p := (zeroIdeal C D f).subschemeι ≫ proj line T
    IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p := by
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  exact (MODA03.finiteFreeIff line (MODA03.projectiveLine base).2
    (MODA03.projectiveLine base).1 T _).mp (zero_relative C D f)
end

open private AlgebraicGeometry.Scheme.Hom.finrank_eq_of_isAffine
  AlgebraicGeometry.IsAffine.finrank from Mathlib.AlgebraicGeometry.Morphisms.FlatRank

section
attribute [local instance] MvPolynomial.gradedAlgebra

lemma parameter_connected (d : ℕ) : PreconnectedSpace (parameter.{u} d).left := by
  let R := ULift.{u} ℤ
  have : IsDomain R := (ULift.ringEquiv : R ≃+* ℤ).injective.isDomain ULift.ringEquiv
  let G := MvPolynomial.homogeneousSubmodule (Fin (d+1)) R
  let z : ProjectiveSpectrum G := ⟨⊥, by
    change (⊥ : Ideal (MvPolynomial (Fin (d+1)) R)).IsPrime
    infer_instance, by
    intro h
    have hx : (MvPolynomial.X (0 : Fin (d+1)) : MvPolynomial (Fin (d+1)) R) ∈
        HomogeneousIdeal.irrelevant G :=
      HomogeneousIdeal.mem_irrelevant_of_mem G (i := 1) (by decide) (MvPolynomial.isHomogeneous_X R 0)
    exact MvPolynomial.X_ne_zero 0 (Ideal.mem_bot.mp (h hx))⟩
  have h : closure ({z} : Set (ProjectiveSpectrum G)) = Set.univ :=
    Set.eq_univ_of_forall fun y => (ProjectiveSpectrum.le_iff_mem_closure G z y).mp
      (show (⊥ : HomogeneousIdeal G) ≤ y.asHomogeneousIdeal from bot_le)
  have : PreconnectedSpace (ProjectiveSpectrum G) := ⟨by rw [← h]; exact isPreconnected_singleton.closure⟩
  obtain ⟨e⟩ := SchemeFoundations.RelativeProjectiveSpace.projectiveSpecialization (.of R) d
  let E := (Over.forget _).mapIso e
  let es : ProjectiveSpectrum G ≃ₜ (parameter.{u} d).left := E.inv.homeomorph
  have hc := isPreconnected_univ.image es es.continuous.continuousOn
  rw [Set.image_univ, Set.range_eq_univ.mpr es.surjective] at hc
  exact ⟨hc⟩
end

section
variable {Y Z : Scheme.{u}} [IsAffine Y]
open Polynomial
lemma rank_monic (s : polySpec Y ⟶ Y)
    (hs : s.appTop ≫ (Scheme.ΓSpecIso (poly Y)).hom = CommRingCat.ofHom Polynomial.C)
    (a : Z ⟶ polySpec Y) [IsClosedImmersion a] (p : Polynomial Γ(Y, ⊤)) (hp : p.Monic)
    (hk : a.ker = principal ((Scheme.ΓSpecIso (poly Y)).inv p))
    [IsFinite (a ≫ s)] [Flat (a ≫ s)] (y : Y) :
    (a ≫ s).finrank y = p.natDegree := by
  let e := Scheme.ΓSpecIso (poly Y)
  let q := (a ≫ s).appTop.hom
  let := q.toAlgebra
  let m : Polynomial Γ(Y, ⊤) →ₐ[Γ(Y, ⊤)] Γ(Z, ⊤) := {
    __ := (e.inv ≫ a.appTop).hom
    commutes' := fun r => by
      have he : CommRingCat.ofHom Polynomial.C ≫ e.inv = s.appTop := (Iso.eq_comp_inv _).mpr hs |>.symm
      change ((CommRingCat.ofHom Polynomial.C ≫ e.inv) ≫ a.appTop).hom r = q r
      rw [he]; rfl }
  have sur : Function.Surjective m :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine a).2.comp
      (ConcreteCategory.bijective_of_isIso e.inv).2
  have ker : RingHom.ker a.appTop.hom = Ideal.span {e.inv p} := by
    have h := congrArg (fun I : (polySpec Y).IdealSheafData =>
      I.ideal ⟨⊤,isAffineOpen_top _⟩) hk
    simpa [principal, Scheme.Hom.appTop] using h
  have kr : RingHom.ker m = Ideal.span {p} := by
    change RingHom.ker (a.appTop.hom.comp e.inv.hom) = _
    rw [← RingHom.comap_ker, ker, ← Set.image_singleton (f := e.inv.hom), ← Ideal.map_span,
      Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso e.inv)]
  let r : IsAdjoinRootMonic Γ(Z, ⊤) p := ⟨⟨m,sur,kr⟩,hp⟩
  have : Module.Free Γ(Y, ⊤) Γ(Z, ⊤) := Module.Free.of_basis r.basis
  have : Nontrivial Γ(Y, ⊤) := by
    exact (Y.presheaf.germ ⊤ y trivial).hom.domain_nontrivial
  rw [(a ≫ s).finrank_eq_of_isAffine]
  change (algebraMap Γ(Y, ⊤) Γ(Z, ⊤)).finrank _ = _
  rw [RingHom.finrank_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
  exact r.finrank
end

section
variable {W Y : Scheme.{u}} [IsAffine Y] (I : W.IdealSheafData) (p : W ⟶ Y)

lemma rank_in_chart (a : polySpec Y ⟶ W) [IsOpenImmersion a]
    (hr : Set.range I.subschemeι ⊆ Set.range a)
    (hs : (a ≫ p).appTop ≫ (Scheme.ΓSpecIso (poly Y)).hom = CommRingCat.ofHom Polynomial.C)
    (d : ℕ) (he : I.comap a = principal (polyX Y ^ d))
    [IsFinite (I.subschemeι ≫ p)] [Flat (I.subschemeι ≫ p)] (y : Y) :
    (I.subschemeι ≫ p).finrank y = d := by
  let l := IsOpenImmersion.lift a I.subschemeι hr
  have hl : l ≫ a = I.subschemeι := IsOpenImmersion.lift_fac _ _ _
  have eq : l ≫ a ≫ p = I.subschemeι ≫ p := by rw [← Category.assoc,hl]
  have : IsClosedImmersion (l ≫ a) := hl.symm ▸ inferInstanceAs (IsClosedImmersion I.subschemeι)
  have : IsClosedImmersion l := IsClosedImmersion.of_comp _ a
  have : IsFinite (l ≫ a ≫ p) := by rw [eq]; infer_instance
  have : Flat (l ≫ a ≫ p) := by rw [eq]; infer_instance
  have hk : l.ker = I.comap a := by
    have sq := IsOpenImmersion.isPullback_lift_id I.subschemeι a hr
    refine Eq.trans ?_ (congrArg (fun J : W.IdealSheafData => J.comap a) I.ker_subschemeι)
    unfold l
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
      ← sq.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
  have : Nontrivial Γ(Y, ⊤) := (Y.presheaf.germ ⊤ y trivial).hom.domain_nontrivial
  rw [← eq, rank_monic _ hs l _ (Polynomial.monic_X_pow d), Polynomial.natDegree_X_pow]
  rw [hk, he]
  exact congrArg principal (map_pow (Scheme.ΓSpecIso (poly Y)).inv.hom Polynomial.X d).symm
end

section
variable {d : ℕ} (C : StandardCharts base.{u} 1) (D : StandardCharts base.{u} d)
  {T : Over base.{u}} (f : T ⟶ parameter d) (hf : ⊤ ≤ f.left ⁻¹ᵁ D.opens (Fin.last d))
  (hv : ∀ k, ratios D f.left (Fin.last d) hf k = if k = Fin.last d then 1 else 0)

include hv in
lemma monomial_test {Z : Scheme.{u}} (a : Z ⟶ space line T) (x : Z ⟶ line.left)
    (ha : a ≫ pullback.fst _ _ = x) (i : Fin 2) (hi : ⊤ ≤ x ⁻¹ᵁ C.opens i) :
    (zeroIdeal C D f).comap a = principal ((ratios C x i hi 1)^d) := by
  let b := a ≫ proj line T
  rw [zero_test C D f a x (b ≫ f.left) ha (Category.assoc _ _ _).symm (i,Fin.last d)
    (le_inf hi (b.preimage_mono hf))]
  have e (k) : ratios D (b ≫ f.left) (Fin.last d) (b.preimage_mono hf) k =
      if k = Fin.last d then 1 else 0 := by
    rw [← ratios_comp D f.left (Fin.last d) hf b k, hv]
    split <;> simp
  simp [equation, binary, e]

include hv in
lemma monomial_range :
    Set.range (zeroIdeal C D f).subschemeι ⊆
      (pullback.fst line.hom T.hom ⁻¹ᵁ C.opens 0 : (space line T).Opens) := by
  let I := zeroIdeal C D f
  let V := pullback.fst line.hom T.hom ⁻¹ᵁ C.opens 1
  have h : I.comap V.ι = ⊤ := by
    have hi : ⊤ ≤ (V.ι ≫ pullback.fst line.hom T.hom) ⁻¹ᵁ C.opens 1 := V.ι_preimage_self.ge
    unfold I
    rw [monomial_test C D f hf hv V.ι _ rfl 1 hi, ratios_self, one_pow]
    ext U
    simp [principal,Ideal.map_top]
  rw [Scheme.IdealSheafData.range_subschemeι]
  intro z hz
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (C.cover.ge (show pullback.fst line.hom T.hom z ∈ (⊤ : line.left.Opens) from trivial))
  rcases show i = 0 ∨ i = 1 by fin_cases i <;> decide with rfl|rfl
  · exact hi
  · have hx : (⟨z,hi⟩ : V.toScheme) ∈ (I.comap V.ι).support := by
      rw [Scheme.IdealSheafData.support_comap]
      exact hz
    simp [h] at hx
    exact False.elim hx

include hv in
lemma monomial_rank [IsAffine T.left] (t : T.left) :
    ((zeroIdeal C D f).subschemeι ≫ proj line T).finrank t = d := by
  obtain ⟨s,hs⟩ := testAffine T.left (poly T.left) (CommRingCat.ofHom Polynomial.C)
  obtain ⟨x,hi,hx,hc⟩ := exists_chart_hom C 0 (s ≫ T.hom) ![1, polyX T.left] rfl
  have ht : ratios C x 0 hi 1 = polyX T.left := hc 1
  let a : polySpec T.left ⟶ space line T := pullback.lift x s hx
  have ha : a ≫ pullback.fst _ _ = x := pullback.lift_fst _ _ _
  have hb : a ≫ proj line T = s := pullback.lift_snd _ _ _
  have hb' : a ≫ proj line T = s ≫ 𝟙 T.left := by rw [hb,Category.comp_id]
  have := lineChart_mono C (𝟙 T.left) s hs x 0 1 hi ht a ha hb'
  let V := pullback.fst line.hom T.hom ⁻¹ᵁ C.opens 0
  have hva : ⊤ ≤ a ⁻¹ᵁ V := by
    change ⊤ ≤ (a ≫ pullback.fst _ _) ⁻¹ᵁ _
    rw [ha]; exact hi
  obtain ⟨b,hb''⟩ := lineChart_lift C (𝟙 T.left) s hs x 0 1 hi (by decide) ht a ha hb'
    V.ι (V.ι ≫ proj line T) (Category.comp_id _).symm V.ι_preimage_self.ge
  obtain ⟨ho,hr⟩ := open_by_lift a V hva b hb''
  obtain ⟨hfin,hflat,_⟩ := zero_finite_free C D f
  apply rank_in_chart _ _ a ((monomial_range C D f hf hv).trans hr.le) _ d
  · rw [monomial_test C D f hf hv a x ha 0 hi, ht]
  · rw [hb]; exact hs
end

section
variable {d : ℕ} (C : StandardCharts base.{u} 1) (D : StandardCharts base.{u} d)
  {T : Over base.{u}}

lemma universal_degree : Degree ((universalIdeal C D).subschemeι ≫ proj line (parameter d)) d := by
  let p := (universalIdeal C D).subschemeι ≫ proj line (parameter d)
  have hh := zero_finite_free C D (𝟙 (parameter d))
  dsimp only [zeroIdeal] at hh
  rw [HilbFunctor.changeId, Scheme.IdealSheafData.comap_id] at hh
  obtain ⟨hfin,hflat,hfp⟩ := hh
  have : PreconnectedSpace (parameter.{u} d).left := parameter_connected _
  let B := Spec (CommRingCat.of (ULift.{u} ℚ))
  let b : B ⟶ base := specULiftZIsTerminal.from _
  let r (k : Fin (d+1)) : Γ(B, ⊤) := if k = Fin.last d then 1 else 0
  obtain ⟨g,hg,hb,hc⟩ := exists_chart_hom D (Fin.last d) b r (ite_eq_left rfl)
  let f : Over.mk b ⟶ parameter d := Over.homMk g hb
  let t : B := IsLocalRing.closedPoint _
  have : IsAffine (Over.mk b).left := inferInstanceAs (IsAffine B)
  have he := monomial_rank C D f hg hc t
  have hr := (MODA03.pullbackRank line (universalIdeal C D) hfin hflat hfp f).2.2.2 t
  refine ⟨hfin,hflat,hfp,fun y => ?_⟩
  exact (p.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace y (f.left t)).trans
    (hr.symm.trans he)

lemma zero_degree (f : T ⟶ parameter d) :
    Degree ((zeroIdeal C D f).subschemeι ≫ proj line T) d := by
  exact HilbFunctor.pullDegree
    ((MODA03.comapSquare (universalIdeal C D) (change line f)).paste_vert
      (HilbFunctor.changeSquare line f)) (universal_degree C D)

def zeroFamily (f : T ⟶ parameter d) : Family line d T :=
  ⟨zeroIdeal C D f, zero_degree C D f⟩

lemma zeroFamily_injective : Function.Injective (zeroFamily C D (T := T)) :=
  fun _ _ h => zeroIdeal_injective C D (congrArg Subtype.val h)

lemma zeroFamily_natural {U : Over base.{u}} (g : U ⟶ T) (f : T ⟶ parameter d) :
    zeroFamily C D (g ≫ f) = (HilbFunctor.hilb line d).map g.op (zeroFamily C D f) :=
  Subtype.ext ((zeroIdeal_comp C D g f).trans (inverse_eq line g _).symm)
end


section
variable {T : Over base.{u}} {d : ℕ}

lemma equal_rank [IsAffine T.left] (I J : Family line d T) (h : J.val ≤ I.val) : I = J := by
  let p := I.val.subschemeι ≫ proj line T
  let q := J.val.subschemeι ≫ proj line T
  have : IsFinite p := I.property.1
  have : IsFinite q := J.property.1
  have : IsAffine J.val.subscheme := isAffine_of_isAffineHom q
  let l := Scheme.IdealSheafData.inclusion h
  have he : l ≫ J.val.subschemeι = I.val.subschemeι := Scheme.IdealSheafData.inclusion_subschemeι _
  have hl : l ≫ q = p := by unfold q p; rw [← Category.assoc,he]
  let := p.appTop.hom.toAlgebra
  let := q.appTop.hom.toAlgebra
  let m : Γ(J.val.subscheme, ⊤) →ₐ[Γ(T.left, ⊤)] Γ(I.val.subscheme, ⊤) := {
    __ := l.appTop.hom
    commutes' := fun r => by
      change (q.appTop ≫ l.appTop).hom r = p.appTop.hom r
      rw [← Scheme.Hom.comp_appTop,hl] }
  have hp : ChartRank p.appTop d := (HilbFunctor.affineLocal p d).mp I.property
  have hq : ChartRank q.appTop d := (HilbFunctor.affineLocal q d).mp J.property
  obtain ⟨hp₁,hp₂,hp₃⟩ := hp
  obtain ⟨hq₁,hq₂,hq₃⟩ := hq
  have hm : Function.Bijective m.toLinearMap :=
    Module.bijective_of_surjective_of_rankAtStalk_eq
      (IsClosedImmersion.isAffine_surjective_of_isAffine l).2
      (fun _ _ => (hq₃ _).trans (hp₃ _).symm)
  have : IsIso l := IsClosedImmersion.isIso_of_injective_of_isAffine (f := l) hm.1
  apply Subtype.ext
  exact I.val.ker_subschemeι.symm.trans ((congrArg Scheme.Hom.ker he.symm).trans
    ((Scheme.Hom.ker_comp_of_isIso _ _).trans J.val.ker_subschemeι))

def restrictFamily (I : Family line d T) {U : Over base.{u}} (g : U ⟶ T) : Family line d U :=
  ⟨I.val.comap (change line g), HilbFunctor.pullDegree
    ((MODA03.comapSquare I.val (change line g)).paste_vert (HilbFunctor.changeSquare line g))
    I.property⟩

variable (C : StandardCharts base.{u} 1) (D : StandardCharts base.{u} d)

def LocalEquation : Prop :=
  ∀ (Y : Over base.{u}) [IsAffine Y.left] (I : Family line d Y) (t : Y.left),
  ∃ (U : Y.left.affineOpens), t ∈ U.1 ∧
    ∃ f : Over.mk (U.1.ι ≫ Y.hom) ⟶ parameter d,
      zeroIdeal C D f ≤ I.val.comap (change line (inc Y U.1))

lemma affine_onto (h : LocalEquation C D) [IsAffine T.left] (I : Family line d T) :
    ∃ f : T ⟶ parameter d, zeroIdeal C D f = I.val := by
  apply glue_points
  intro t
  obtain ⟨U,ht,f,hf⟩ := h T I t
  have : IsAffine (Over.mk (U.1.ι ≫ T.hom)).left := U.2
  exact ⟨U.1,ht,f,congrArg Subtype.val
    (equal_rank (restrictFamily I (inc T U.1)) (zeroFamily C D f) hf).symm⟩

lemma zero_onto (h : LocalEquation C D) : Function.Surjective (zeroFamily C D (T := T)) := by
  intro I
  suffices ∃ f : T ⟶ parameter d, zeroIdeal C D f = I.val by
    obtain ⟨f,hf⟩ := this
    exact ⟨f,Subtype.ext hf⟩
  apply glue_points
  intro t
  obtain ⟨U,hu,ht,_⟩ := exists_isAffineOpen_mem_and_subset (show t ∈ (⊤ : T.left.Opens) from trivial)
  have : IsAffine (Over.mk (U.ι ≫ T.hom)).left := hu
  exact ⟨U,ht,affine_onto C D h (restrictFamily I (inc T U))⟩

def represent (h : LocalEquation C D) :
    (HilbFunctor.hilb line d).RepresentableBy (parameter d) where
  homEquiv := Equiv.ofBijective _ ⟨zeroFamily_injective C D, zero_onto C D h⟩
  homEquiv_comp := fun g f => zeroFamily_natural C D g f
end

namespace Pencil
open Matrix Polynomial

variable {d : ℕ} {R S : Type*} [CommRing R] [CommRing S]
abbrev Mat (d : ℕ) (R : Type*) := Matrix (Fin d) (Fin d) R

def pencil (A B : Mat d R) : Mat d R[X] :=
  (C : R →+* R[X]).mapMatrix A + (X : R[X]) • (C : R →+* R[X]).mapMatrix B

lemma entry (A B : Mat d R) (i j) :
    pencil A B i j = C (A i j) + C (B i j) * X := by
  change C (A i j) + X * C (B i j) = _
  rw [mul_comm]

lemma degree_entry (A B : Mat d R) (i j) : (pencil A B i j).natDegree ≤ 1 := by
  rw [entry]
  exact natDegree_add_le _ _ |>.trans (max_le (by simp)
    ((natDegree_C_mul_le ..).trans natDegree_X_le))

lemma prod_degree {ι : Type*} (s : Finset ι) (f : ι → R[X]) (hf : ∀ i, (f i).natDegree ≤ 1) :
    (∏ i ∈ s, f i).natDegree ≤ s.card :=
  (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ => hf i).trans (by simp))

lemma degree (A B : Mat d R) : (pencil A B).det.natDegree ≤ d := by
  rw [det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  rw [← map_intCast (C : R →+* R[X])]
  apply (natDegree_C_mul_le ..).trans
  simpa using prod_degree Finset.univ (fun i => pencil A B (σ i) i)
    (fun i => degree_entry _ _ _ _)

lemma reflect_prod {ι : Type*} (s : Finset ι) (f : ι → R[X]) (hf : ∀ i, (f i).natDegree ≤ 1) :
    reflect s.card (∏ i ∈ s, f i) = ∏ i ∈ s, reflect 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, Finset.prod_insert hi,
      mul_comm (f i), reflect_mul _ _ (prod_degree s f hf) (hf i), ih, mul_comm]

lemma reflect_sum {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    reflect d (∑ i ∈ s, f i) = ∑ i ∈ s, reflect d (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [reflect_add]

lemma swap (A B : Mat d R) : reflect d (pencil A B).det = (pencil B A).det := by
  rw [det_apply', det_apply', reflect_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← map_intCast (C : R →+* R[X]), reflect_C_mul]
  congr 1
  have h := reflect_prod Finset.univ (fun i => pencil A B (σ i) i) (fun i => degree_entry _ _ _ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  apply Finset.prod_congr rfl
  intro i _
  rw [entry,entry,reflect_add,reflect_C,reflect_C_mul,reflect_one_X,pow_one,mul_one,add_comm]

lemma kernel_trivial [Nontrivial R] (A B : Mat d R) (hc : A * B = B * A)
    (h : ∀ v : Fin d → R[X], C.mapMatrix A *ᵥ v = 0 → C.mapMatrix B *ᵥ v = 0 → v = 0)
    (n : ℕ) (v : Fin d → R[X]) (hv : ∀ i, v i ≠ 0 → (v i).natDegree < n)
    (hker : pencil A B *ᵥ v = 0) : v = 0 := by
  induction n generalizing v with
  | zero => exact funext fun i => by exact Classical.byContradiction fun hi => Nat.not_lt_zero _ (hv i hi)
  | succ n ih =>
    have hw : ∀ i, (C.mapMatrix B *ᵥ v) i ≠ 0 → ((C.mapMatrix B *ᵥ v) i).natDegree < n := by
      intro i hz
      have ha : ((C.mapMatrix A *ᵥ v) i).natDegree ≤ n := by
        rw [mulVec, dotProduct]
        apply natDegree_sum_le_of_forall_le
        intro j _
        apply (natDegree_C_mul_le (A i j) (v j)).trans
        by_cases hj : v j = 0
        · simp [hj]
        exact Nat.le_of_lt_succ (hv j hj)
      have he := congrFun hker i
      rw [pencil,add_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
      rw [show (C.mapMatrix A *ᵥ v) i = _ from eq_neg_of_add_eq_zero_left he, natDegree_neg] at ha
      rw [natDegree_X_mul hz] at ha
      exact ha
    have eq : pencil A B * C.mapMatrix B = C.mapMatrix B * pencil A B := by
      rw [pencil,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,← map_mul,← map_mul,hc,map_mul]
    have hz := ih _ hw (by rw [mulVec_mulVec,eq,← mulVec_mulVec,hker,mulVec_zero])
    rw [pencil,add_mulVec,smul_mulVec,hz,smul_zero,add_zero] at hker
    exact h v hker hz

lemma pencil_map (φ : R →+* S) (A B : Mat d R) :
    (pencil A B).det.map φ = (pencil (φ.mapMatrix A) (φ.mapMatrix B)).det := by
  rw [← coe_mapRingHom, RingHom.map_det]
  congr 1
  ext i j : 1
  simp [Matrix.map_apply,entry]

lemma nonsingular [IsDomain R] (A B : Mat d R) (hc : A * B = B * A)
    (U V : Mat d R) (hu : U * A + V * B = 1) : (pencil A B).det ≠ 0 := by
  intro he
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  apply hv
  apply kernel_trivial A B hc _ ((Finset.univ.sup fun i => (v i).natDegree) + 1) v _ he
  · intro w ha hb
    have he' := congrArg (C : R →+* R[X]).mapMatrix hu
    rw [map_add, map_mul, map_mul, map_one] at he'
    calc
      w = (1 : Mat d R[X]) *ᵥ w := (one_mulVec _).symm
      _ = 0 := by rw [← he',add_mulVec,← mulVec_mulVec,← mulVec_mulVec,ha,hb,mulVec_zero,mulVec_zero,zero_add]
  · intro i _
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (v i).natDegree) (Finset.mem_univ i))

lemma form_from_coeff (p : R[X]) (hp : p.natDegree ≤ d) :
    form (fun i : Fin (d+1) => p.coeff i) = p := by
  ext n
  by_cases hn : n ≤ d
  · exact form_coeff _ ⟨n,by omega⟩
  · rw [coeff_eq_zero_of_natDegree_lt ((form_degree _).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega))]

variable {B : Type*} [CommRing B] [Algebra R B]
  (b : Module.Basis (Fin d) R B)

lemma primitive [IsLocalRing R] (x y : B) (h : IsCoprime x y) :
    ∃ i : Fin (d+1), IsUnit ((pencil (Algebra.leftMulMatrix b x)
      (Algebra.leftMulMatrix b y)).det.coeff i) := by
  let φ := IsLocalRing.residue R
  let L := Algebra.leftMulMatrix b
  let M := φ.mapMatrix.comp L.toRingHom
  obtain ⟨u,v,h⟩ := h
  have h₁ : M x * M y = M y * M x := by rw [← map_mul, ← map_mul, mul_comm x y]
  have h₂ : M u * M x + M v * M y = 1 := by rw [← map_mul, ← map_mul, ← map_add,h,map_one]
  have hne := nonsingular _ _ h₁ _ _ h₂
  change (pencil (φ.mapMatrix (L x)) (φ.mapMatrix (L y))).det ≠ 0 at hne
  rw [← pencil_map, ← form_from_coeff _ (degree (L x) (L y)), form_map] at hne
  by_contra! hn
  apply hne
  have he (i : Fin (d+1)) : φ ((pencil (L x) (L y)).det.coeff i) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr (hn i)
  simp [form, he]

lemma evaluate (x y : B) (φ : B →+* S) (t : S) (h : φ x + t * φ y = 0) :
    (pencil (Algebra.leftMulMatrix b x) (Algebra.leftMulMatrix b y)).det.eval₂
      (φ.comp (algebraMap R B)) t = 0 := by
  let f := eval₂RingHom (φ.comp (algebraMap R B)) t
  let L := Algebra.leftMulMatrix b
  let M := (pencil (L x) (L y)).map f
  have he (i j) : M i j = φ (algebraMap R B (b.repr (x * b j) i)) +
      φ (algebraMap R B (b.repr (y * b j) i)) * t := by
    simp [M, entry, f, L, Algebra.leftMulMatrix_eq_repr_mul]
  have hv : (φ ∘ b) ᵥ* M = 0 := by
    funext j
    have aux (z : B) :
        ∑ i, φ (b i) * φ (algebraMap R B (b.repr (z * b j) i)) = φ z * φ (b j) := by
      simp_rw [← map_mul]
      rw [← map_sum]
      simp_rw [mul_comm (b _), ← Algebra.smul_def]
      rw [b.sum_repr]
    simp only [vecMul, dotProduct, Function.comp_apply, he, mul_add, ← mul_assoc,
      Finset.sum_add_distrib, ← Finset.sum_mul, aux, Pi.zero_apply]
    linear_combination φ (b j) * h
  change f (pencil (L x) (L y)).det = 0
  rw [RingHom.map_det]
  change M.det = 0
  have hz (i) : M.det * φ (b i) = 0 := by
    have := congrArg (fun v => v ᵥ* M.adjugate) hv
    simp only [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one,zero_vecMul] at this
    exact congrFun this i
  have hone := congrArg φ (b.sum_repr (1 : B))
  rw [map_one φ] at hone
  rw [← mul_one M.det, ← hone, map_sum, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [Algebra.smul_def,map_mul,mul_left_comm,hz,mul_zero]

end Pencil

namespace Pencil
open Polynomial TensorProduct

variable {R B S : Type*} [CommRing R] [CommRing B] [Algebra R B] [CommRing S]
    {d : ℕ} (p : Ideal R) [p.IsPrime]

abbrev At (p : Ideal R) [p.IsPrime] := Localization.AtPrime p
abbrev Loc (B : Type*) [CommRing B] [Algebra R B] := At p ⊗[R] B
abbrev into (B : Type*) [CommRing B] [Algebra R B] : B →ₐ[R] Loc p B :=
  Algebra.TensorProduct.includeRight

lemma isCoprime_at [Module.Finite R B] (x y : B)
    (h : ∀ q : Ideal B, q.IsPrime → q.comap (algebraMap R B) = p → x ∉ q ∨ y ∉ q) :
    IsCoprime (into p B x) (into p B y) := by
  rw [← Ideal.isCoprime_span_singleton_iff,Ideal.isCoprime_iff_sup_eq]
  by_contra he
  obtain ⟨m,hm,hl⟩ := Ideal.exists_le_maximal _ he
  have e : (m.comap (into p B)).comap (algebraMap R B) = p := by
    have e' : m.under (At p) = IsLocalRing.maximalIdeal (At p) :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal _)
    ext r
    rw [Ideal.mem_comap,Ideal.mem_comap,AlgHom.commutes, IsScalarTower.algebraMap_apply R (At p) (Loc p B)]
    change algebraMap R (At p) r ∈ m.under (At p) ↔ _
    rw [e',IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,IsLocalization.AtPrime.isUnit_to_map_iff (At p) p]
    simp
  obtain ⟨h₁,h₂⟩ := sup_le_iff.mp hl
  exact (h _ (Ideal.comap_isPrime _ _) e).elim
    (fun h₀ => h₀ ((Ideal.span_singleton_le_iff_mem m).mp h₁))
    (fun h₀ => h₀ ((Ideal.span_singleton_le_iff_mem m).mp h₂))

lemma clear_zero [Algebra R S] (z : S) (h : into p S z = 0) :
    ∃ c : p.primeCompl, algebraMap R S c.val * z = 0 := by
  have he : LocalizedModule.mk z (1 : p.primeCompl) = LocalizedModule.mk (0 : S) 1 := by
    apply (LocalizedModule.equivTensorProduct p.primeCompl S).injective
    simpa [LocalizedModule.equivTensorProduct_apply_mk,Localization.mk_one_eq_algebraMap] using
      (show (1 : At p) ⊗ₜ[R] z = 0 from h)
  obtain ⟨c,hc⟩ := LocalizedModule.mk_eq.mp he
  exact ⟨c,by simpa [Submonoid.smul_def, Algebra.smul_def] using hc⟩

lemma scale_form (a : R) (v : Fin (d+1) → R) :
    form (fun i => a * v i) = C a * form v := by
  simp [form,Finset.mul_sum,mul_assoc]

lemma clear_eval (b : Module.Basis (Fin d) (At p) (Loc p B))
    (x y : B) (φ : B →+* S) (t : S) (h : φ x + t * φ y = 0)
    (v : Fin (d+1) → R) (a : At p)
    (hv : form (algebraMap R (At p) ∘ v) =
      C a * (pencil (Algebra.leftMulMatrix b (into p B x))
        (Algebra.leftMulMatrix b (into p B y))).det) :
    ∃ c : p.primeCompl, (φ.comp (algebraMap R B)) c.val *
      (form v).eval₂ (φ.comp (algebraMap R B)) t = 0 := by
  let ψ := φ.comp (algebraMap R B)
  let := ψ.toAlgebra
  let f : B →ₐ[R] S := { __ := φ, commutes' := fun _ => rfl }
  let m := Algebra.TensorProduct.map (AlgHom.id R (At p)) f
  have hm (z) : m (into p B z) = into p S (φ z) := by simp [m,into,f]
  have hzero : m (into p B x) + into p S t * m (into p B y) = 0 := by
    rw [hm,hm,← map_mul,← map_add,h,map_zero]
  have he := evaluate b _ _ m.toRingHom (into p S t) hzero
  apply clear_zero p
  let g := eval₂RingHom (algebraMap (At p) (Loc p S)) (into p S t)
  have eq : (into p S).toRingHom.comp (eval₂RingHom ψ t) =
      g.comp (mapRingHom (algebraMap R (At p))) := by
    apply Polynomial.ringHom_ext
    · intro r
      change into p S ((C r).eval₂ ψ t) = ((C r).map _).eval₂ _ _
      rw [eval₂_C,map_C,eval₂_C,← IsScalarTower.algebraMap_apply]
      exact (into p S).commutes r
    · simp [g]
  have eq' : m.toRingHom.comp (algebraMap (At p) (Loc p B)) = algebraMap (At p) (Loc p S) := by
    ext r
    simp [m,Algebra.TensorProduct.algebraMap_apply]
  rw [eq'] at he
  change ((into p S).toRingHom.comp (eval₂RingHom ψ t)) (form v) = _
  rw [eq,RingHom.comp_apply,coe_mapRingHom,form_map,hv,map_mul]
  exact mul_eq_zero_of_right _ he

lemma scaled_eval (φ : R →+* S) (v : Fin (d+1) → R) (a : R) (t : S) :
    (form (fun i => a * v i)).eval₂ φ t = φ a * (form v).eval₂ φ t := by
  rw [scale_form,eval₂_mul, eval₂_C]

/-- A primitive equation near p from a pair giving the two chart ratios.
The two target rings can be arbitrary chart section rings. -/
lemma equation_exists [Module.Finite R B] [Module.Flat R B]
    (hd : Module.rankAtStalk B ⟨p,inferInstance⟩ = d)
    (x y : B) (h : ∀ q : Ideal B, q.IsPrime → q.comap (algebraMap R B) = p → x ∉ q ∨ y ∉ q)
    {S' : Type*} [CommRing S'] (φ : B →+* S) (ψ : B →+* S') (t : S) (u : S')
    (ht : φ y = t * φ x) (hu : ψ x = u * ψ y) :
    ∃ (v : Fin (d+1) → R) (i : Fin (d+1)), v i ∉ p ∧
      (form v).eval₂ (φ.comp (algebraMap R B)) t = 0 ∧
      (form (v ∘ Fin.rev)).eval₂ (ψ.comp (algebraMap R B)) u = 0 := by
  have : Module.Free (At p) (Loc p B) := Module.free_of_flat_of_isLocalRing
  let b := Module.finBasisOfFinrankEq (At p) (Loc p B)
    ((Module.rankAtStalk_eq_finrank_tensorProduct (M := B) ⟨p,inferInstance⟩).symm.trans hd)
  let L := Algebra.leftMulMatrix b
  let P := (pencil (L (into p B y)) (L (into p B (-x)))).det
  have hp : P.natDegree ≤ d := degree _ _
  have hc : IsCoprime (into p B y) (into p B (-x)) := by
    rw [map_neg]
    exact (isCoprime_at p x y h).symm.neg_right
  obtain ⟨i,hi⟩ := primitive b _ _ hc
  let w (j : Fin (d+1)) := P.coeff j
  obtain ⟨a,ha⟩ := IsLocalization.exist_integer_multiples_of_finite p.primeCompl w
  choose v hv using (show ∀ j, ∃ z : R, algebraMap R (At p) z =
      algebraMap R (At p) a.val * w j from fun j => by
        obtain ⟨z,hz⟩ := ha j
        exact ⟨z,by simpa [Algebra.smul_def] using hz⟩)
  have hv' : form (algebraMap R (At p) ∘ v) = C (algebraMap R (At p) a.val) * P := by
    simp only [Function.comp_def,hv,scale_form]
    rw [show form w = P from form_from_coeff _ hp]
  have hv'' : form (algebraMap R (At p) ∘ (v ∘ Fin.rev)) =
      C (algebraMap R (At p) a.val) * (pencil (L (into p B (-x))) (L (into p B y))).det := by
    rw [← Function.comp_assoc,← form_rev,hv',reflect_C_mul]
    exact congrArg (C (algebraMap R (At p) a.val) * ·) (swap _ _)
  obtain ⟨c,hc⟩ := clear_eval p b y (-x) φ t (by rw [map_neg,ht,mul_neg,add_neg_cancel]) v _ hv'
  obtain ⟨e,he⟩ := clear_eval p b (-x) y ψ u (by rw [map_neg,hu,neg_add_cancel]) _ _ hv''
  have vi : v i ∈ p.primeCompl := by
    rw [← IsLocalization.AtPrime.isUnit_to_map_iff (At p) p,hv]
    exact (IsLocalization.map_units (At p) a).mul hi
  refine ⟨fun j => (c.val * e.val) * v j,i,p.primeCompl.mul_mem
    (p.primeCompl.mul_mem c.property e.property) vi,?_,?_⟩
  · rw [scaled_eval,map_mul,mul_comm ((φ.comp (algebraMap R B)) c.val),mul_assoc,hc,mul_zero]
  · simp only [Function.comp_def]
    rw [scaled_eval,map_mul,mul_assoc]
    exact mul_eq_zero_of_right _ he

end Pencil

section
variable {Z Y : Scheme.{u}} (C : StandardCharts base.{u} 1) (a : Z ⟶ line.left)

lemma res_top (U : Z.Opens) (s : Γ(Z, ⊤)) :
    U.topIso.hom (U.ι.appTop s) = Z.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s := by
  change (U.ι.appTop ≫ U.topIso.hom).hom s = _
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
  rfl

lemma clear_pair [IsAffine Z] (h : Γ(Z, ⊤)) (r : Fin 2 → Γ(Z.basicOpen h, ⊤)) :
    ∃ (n : ℕ) (w : Fin 2 → Γ(Z, ⊤)), ∀ k,
      (Z.basicOpen h).ι.appTop (w k) = (Z.basicOpen h).ι.appTop (h^n) * r k := by
  let U := Z.basicOpen h
  have := (isAffineOpen_top Z).isLocalization_basicOpen h
  obtain ⟨⟨_,n,rfl⟩,hn⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers h) (fun k => U.topIso.hom (r k))
  refine ⟨n,?_⟩
  choose w hw using hn
  refine ⟨w,fun k => ?_⟩
  apply (ConcreteCategory.bijective_of_isIso U.topIso.hom).1
  rw [map_mul,res_top,res_top]
  simp only [Algebra.smul_def] at hw
  exact hw k

abbrev viewOpen (i : Fin 2) := a ⁻¹ᵁ C.opens i

lemma view_affine [IsAffine Z] (i : Fin 2) : IsAffineOpen (viewOpen C a i) := by
  have : IsProper line.{u}.hom := (MODA03.projectiveLine base).1
  have : IsAffineHom a := IsAffineHom.of_comp a line.hom
  refine IsAffineOpen.preimage ?_ a
  obtain ⟨e,_⟩ := C.affineCoordinates i
  exact isAffine_of_isAffineHom ((C.affineIso i).hom ≫ e.hom)

def viewRatio (i : Fin 2) := ratios C ((viewOpen C a i).ι ≫ a) i
  (show ⊤ ≤ _ from (viewOpen C a i).ι_preimage_self.ge)

lemma liftOpen (U : Z.Opens) (g : Y ⟶ Z) (hg : ⊤ ≤ g ⁻¹ᵁ U) :
    ∃ b : Y ⟶ U.toScheme, b ≫ U.ι = g := by
  have hr : Set.range g ⊆ Set.range U.ι := by
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨g y,hg (x := y) trivial⟩,rfl⟩
  exact ⟨_,IsOpenImmersion.lift_fac _ _ hr⟩

lemma app_comp {W : Scheme.{u}} {f : W ⟶ Y} {g : Y ⟶ Z} {l : W ⟶ Z}
    (e : f ≫ g = l) (s : Γ(Z, ⊤)) : f.appTop (g.appTop s) = l.appTop s := by
  rw [← e,Scheme.Hom.comp_appTop]; rfl

lemma kill_error [IsAffine Z] (h : Γ(Z, ⊤)) (i : Fin 2)
    (hi : Z.basicOpen h ≤ viewOpen C a i)
    (w : Fin 2 → Γ(Z, ⊤)) (n : ℕ)
    (hw : ∀ k, (Z.basicOpen h).ι.appTop (w k) = (Z.basicOpen h).ι.appTop (h^n) *
      ratios C ((Z.basicOpen h).ι ≫ a) i (fun z _ => hi z.2) k)
    (j k : Fin 2) :
    ∃ m : ℕ, (viewOpen C a j).ι.appTop h ^ m *
      ((viewOpen C a j).ι.appTop (w k) - viewRatio C a j k * (viewOpen C a j).ι.appTop (w j)) = 0 := by
  let V := viewOpen C a j
  have : IsAffine V.toScheme := view_affine C a j
  let U := V.toScheme.basicOpen (V.ι.appTop h)
  apply exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact _
    (isAffineOpen_top V.toScheme).isCompact
  refine (res_top U (V.ι.appTop (w k) - viewRatio C a j k * V.ι.appTop (w j))).symm.trans ?_
  suffices U.ι.appTop (V.ι.appTop (w k) - viewRatio C a j k * V.ι.appTop (w j)) = 0 by
    exact (congrArg U.topIso.hom this).trans (map_zero _)
  obtain ⟨b,hb⟩ := liftOpen (Z.basicOpen h) (U.ι ≫ V.ι) (by
    change ⊤ ≤ U.ι ⁻¹ᵁ V.ι ⁻¹ᵁ Z.basicOpen h
    rw [Scheme.preimage_basicOpen]; exact U.ι_preimage_self.ge)
  have e (l) := (app_comp (show U.ι ≫ V.ι = _ from hb.symm) (w l))
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hw, map_mul] at e
  let y := (U.ι ≫ V.ι) ≫ a
  have hy : ⊤ ≤ y ⁻¹ᵁ C.opens i := fun z _ => hi (show (U.ι ≫ V.ι) z ∈ Z.basicOpen h by
    rw [← hb]; exact (b z).2)
  have hj : ⊤ ≤ y ⁻¹ᵁ C.opens j := fun z _ => (U.ι z).2
  rw [map_sub,map_mul,e k,e j,sub_eq_zero]
  unfold viewRatio
  rw [ratios_naturality C (show U.ι ≫ V.ι ≫ a = y from (Category.assoc _ _ _).symm) j _ hj,
    ratios_naturality C (show b ≫ (Z.basicOpen h).ι ≫ a = y by rw [← Category.assoc,hb]) i _ hy,
    ratios_naturality C (show b ≫ (Z.basicOpen h).ι ≫ a = y by rw [← Category.assoc,hb]) i _ hy,
    mul_left_comm (ratios C y j hj k),ratios_overlap]

def compatiblePair (w : Fin 2 → Γ(Z, ⊤)) : Prop :=
  ∀ j k, (viewOpen C a j).ι.appTop (w k) = viewRatio C a j k * (viewOpen C a j).ι.appTop (w j)

lemma supported_pair [IsAffine Z] (z : Z) (O : Z.Opens) (hz : z ∈ O) :
    ∃ (w : Fin 2 → Γ(Z, ⊤)) (i : Fin 2), compatiblePair C a w ∧
      z ∈ Z.basicOpen (w i) ∧ ∀ k, Z.basicOpen (w k) ≤ O := by
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (C.cover.ge (show a z ∈ (⊤ : line.left.Opens) from trivial))
  obtain ⟨h,hle,hz'⟩ := (isAffineOpen_top Z).exists_basicOpen_le
    (V := viewOpen C a i ⊓ O) ⟨z,hi,hz⟩ trivial
  have hh : Z.basicOpen h ≤ viewOpen C a i := hle.trans inf_le_left
  obtain ⟨n,w,hw⟩ := clear_pair h
    (ratios C ((Z.basicOpen h).ι ≫ a) i (fun y _ => hh y.2))
  choose m hm using kill_error C a h i hh w n hw
  let N := (Finset.univ.sup fun p : Fin 2 × Fin 2 => m p.1 p.2) + 1
  have hN : 0 < N := Nat.succ_pos _
  refine ⟨fun k => h^N * w k,i,?_,?_,?_⟩
  · intro j k
    have hj : m j k ≤ N := Nat.le_succ_of_le
      (Finset.le_sup (f := fun p : Fin 2 × Fin 2 => m p.1 p.2) (Finset.mem_univ (j,k)))
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hj
    rw [map_mul,map_mul,map_pow,mul_left_comm (viewRatio _ _ _ _),← sub_eq_zero,← mul_sub,
      hl,pow_add,mul_comm (_ ^ m j k),mul_assoc,hm,mul_zero]
  · rw [Scheme.basicOpen_mul,Scheme.basicOpen_pow _ _ hN]
    refine ⟨hz',?_⟩
    let U := Z.basicOpen h
    have he := hw i
    rw [ratios_self,mul_one] at he
    have eq : U.ι ⁻¹ᵁ Z.basicOpen (w i) = U.ι ⁻¹ᵁ Z.basicOpen (h^n) := by
      rw [Scheme.preimage_basicOpen_top,Scheme.preimage_basicOpen_top,he]
    apply eq.ge (x := (⟨z,hz'⟩ : U))
    cases n with
    | zero => simp
    | succ n => rw [Scheme.basicOpen_pow _ _ (Nat.succ_pos _)]; exact hz'
  · intro k
    rw [Scheme.basicOpen_mul,Scheme.basicOpen_pow _ _ hN]
    exact inf_le_left.trans (hle.trans inf_le_right)

lemma point_prime [IsAffine Z] (z : Z) (s : Γ(Z, ⊤)) :
    z ∈ Z.basicOpen s ↔ s ∉ (Z.isoSpec.hom z).asIdeal := by
  rw [Scheme.isoSpec_hom,← Scheme.toSpecΓ_preimage_basicOpen]; rfl

lemma fibre_pair [IsAffine Z] (p : Z ⟶ Y) [IsFinite p] (t : Y) :
    ∃ w, compatiblePair C a w ∧ ∀ z : Z, p z = t →
      ∃ i, w i ∉ (Z.isoSpec.hom z).asIdeal := by
  classical
  let F := p ⁻¹' {t}
  have : Fintype F := (p.finite_preimage_singleton t).fintype
  have hs (z : F) : ∃ (w : Fin 2 → Γ(Z, ⊤)) (i : Fin 2), compatiblePair C a w ∧
      w i ∉ (Z.isoSpec.hom z).asIdeal ∧ ∀ y : F, y ≠ z → ∀ k, w k ∈ (Z.isoSpec.hom y).asIdeal := by
    obtain ⟨O,hO,he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp (p.isDiscrete_preimage_singleton t) z z.2
    have hz : z.val ∈ O ∩ F := he.ge (Set.mem_singleton z.val)
    obtain ⟨w,i,hc,hw,ho⟩ := supported_pair C a z ⟨O,hO⟩ hz.1
    refine ⟨w,i,hc,(point_prime _ _).mp hw,fun y hy k => ?_⟩
    by_contra h
    exact hy (Subtype.ext (he.le ⟨ho k ((point_prime _ _).mpr h),y.2⟩))
  choose w i hc hw ho using hs
  refine ⟨fun k => ∑ z, w z k,?_,?_⟩
  · intro j k
    rw [map_sum,map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => hc z j k
  · intro y hy
    let z : F := ⟨y,hy⟩
    refine ⟨i z,?_⟩
    let q := (Z.isoSpec.hom y).asIdeal
    have hm : ∑ x ∈ Finset.univ.erase z, w x (i z) ∈ q :=
      q.sum_mem fun x hx => ho x z (Finset.mem_erase.mp hx).1.symm _
    change (∑ x, w x (i z)) ∉ q
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    exact fun h => hw z ((q.add_mem_iff_left hm).mp h)

variable {d : ℕ}

def vanishes (p : Z ⟶ Y) (v : Fin (d+1) → Γ(Y, ⊤)) : Prop :=
  ∀ i, binary (viewRatio C a i) (((viewOpen C a i).ι ≫ p).appTop.hom ∘ v) = 0

lemma equations [IsAffine Z] [IsAffine Y] (p : Z ⟶ Y) [IsFinite p]
    (hd : ChartRank p.appTop d) (t : Y) :
    ∃ (v : Fin (d+1) → Γ(Y, ⊤)) (k : Fin (d+1)), t ∈ Y.basicOpen (v k) ∧ vanishes C a p v := by
  let := p.appTop.hom.toAlgebra
  obtain ⟨hf,hfl,hr⟩ := hd
  obtain ⟨w,hw,hn⟩ := fibre_pair C a p t
  let r := (Y.isoSpec.hom t).asIdeal
  have h (q : Ideal Γ(Z, ⊤)) (hq : q.IsPrime) (e : q.comap (algebraMap Γ(Y, ⊤) Γ(Z, ⊤)) = r) :
      w 0 ∉ q ∨ w 1 ∉ q := by
    obtain ⟨z,hz⟩ := Z.isoSpec.hom.surjective (⟨q,hq⟩ : PrimeSpectrum Γ(Z, ⊤))
    have ht : p z = t := by
      apply Y.isoSpec.hom.injective
      change (p ≫ Y.isoSpec.hom) z = _
      rw [← Scheme.isoSpec_hom_naturality, Scheme.Hom.comp_apply,hz]
      exact PrimeSpectrum.ext e
    obtain ⟨i,hi⟩ := hn z ht
    rw [hz] at hi
    fin_cases i
    · exact .inl hi
    · exact .inr hi
  obtain ⟨v,k,hk,h₀,h₁⟩ := Pencil.equation_exists r (B := Γ(Z, ⊤)) (d := d)
    (hr _) _ _ h (viewOpen C a 0).ι.appTop.hom (viewOpen C a 1).ι.appTop.hom
    (viewRatio C a 0 1) (viewRatio C a 1 0) (hw 0 1) (hw 1 0)
  refine ⟨v,k,(point_prime _ _).mpr hk,?_⟩
  intro i
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl | rfl
  · have he : viewRatio C a 0 0 = 1 := ratios_self _ _ _ _
    simp only [form,Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul,Polynomial.eval₂_C,
      Polynomial.eval₂_pow,Polynomial.eval₂_X] at h₀
    simp only [binary,Function.comp_apply,he,one_pow,mul_one]
    exact h₀
  · have he : viewRatio C a 1 1 = 1 := ratios_self _ _ _ _
    refine Eq.trans ?_ h₁
    simp only [binary,form,Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul,Polynomial.eval₂_C,
      Polynomial.eval₂_pow,Polynomial.eval₂_X]
    apply Fintype.sum_equiv Fin.revPerm
    intro k
    simp [Fin.revPerm,Fin.val_rev,he]
    rfl

lemma vanishes_pull (p : Z ⟶ Y) {v : Fin (d+1) → Γ(Y, ⊤)} (hv : vanishes C a p v)
    {W : Scheme.{u}} (g : W ⟶ Z) (i : Fin 2) (hi : ⊤ ≤ (g ≫ a) ⁻¹ᵁ C.opens i) :
    binary (ratios C (g ≫ a) i hi) ((g ≫ p).appTop.hom ∘ v) = 0 := by
  obtain ⟨b,hb⟩ := liftOpen (viewOpen C a i) g hi
  have e := congrArg b.appTop.hom (hv i)
  rw [map_zero,binary_map] at e
  refine Eq.trans ?_ e
  congr 1
  · funext k
    exact (ratios_naturality C (show b ≫ (viewOpen C a i).ι ≫ a = g ≫ a by
      rw [← Category.assoc,hb]) i _ hi k).symm
  · funext k
    exact (app_comp (show b ≫ (viewOpen C a i).ι ≫ p = g ≫ p by
      rw [← Category.assoc,hb]) (v k)).symm

variable (D : StandardCharts base.{u} d) {T : Over base.{u}}
lemma contains (p : Z ⟶ Y) {v : Fin (d+1) → Γ(Y, ⊤)} (hv : vanishes C a p v)
    (u : T.left ⟶ Y) (f : T ⟶ parameter d) (k : Fin (d+1)) (hf : ⊤ ≤ f.left ⁻¹ᵁ D.opens k)
    (r : Γ(T.left, ⊤)) (hr : ∀ l, ratios D f.left k hf l = u.appTop (v l) * r)
    (J : (space line T).IdealSheafData) (b : J.subscheme ⟶ Z)
    (hx : J.subschemeι ≫ pullback.fst _ _ = b ≫ a)
    (hp : J.subschemeι ≫ proj line T ≫ u = b ≫ p) : zeroIdeal C D f ≤ J := by
  let V (i : Fin 2) := (b ≫ a) ⁻¹ᵁ C.opens i
  have hc : TopologicalSpace.IsOpenCover V :=
    .mk (top_unique fun z _ => by
      obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
        (C.cover.ge (show (b ≫ a) z ∈ (⊤ : line.left.Opens) from trivial))
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i,hi⟩)
  let W := J.subscheme.openCoverOfIsOpenCover V hc
  suffices zeroIdeal C D f ≤ ⨅ i, (W.f i ≫ J.subschemeι).ker by
    rwa [Scheme.Hom.iInf_ker_openCover_map_comp,ker_subschemeι] at this
  refine le_iInf fun i => ?_
  let c := (V i).ι ≫ J.subschemeι
  let g := (V i).ι ≫ b
  let s := c ≫ proj line T
  have hi : ⊤ ≤ (g ≫ a) ⁻¹ᵁ C.opens i := (V i).ι_preimage_self.ge
  have hs : s ≫ u = g ≫ p := by simp only [s,c,g,Category.assoc,hp]
  have he (l) : ((g ≫ p).appTop.hom ∘ v) l * s.appTop r =
      ratios D (s ≫ f.left) k (s.preimage_mono hf) l := by
    rw [← ratios_comp D f.left k hf s l,hr,map_mul,app_comp hs]; rfl
  change zeroIdeal C D f ≤ c.ker
  rw [← Scheme.IdealSheafData.map_bot,le_map_iff_comap_le,zero_test C D f c (g ≫ a)
    (s ≫ f.left) (by simp only [c,g,Category.assoc,hx]) (Category.assoc _ _ _).symm
    (i,k) (le_inf hi (s.preimage_mono hf))]
  unfold equation
  rw [binary_scale (fun j => mul_one (ratios C (g ≫ a) i hi j)) he,
    vanishes_pull C a p hv g i hi,zero_mul]
  apply le_of_eq
  ext U
  simp [principal]

lemma restricted_unit (h : Γ(Z, ⊤)) : IsUnit ((Z.basicOpen h).ι.appTop h) := by
  let U := Z.basicOpen h
  have he : IsUnit (U.topIso.hom (U.ι.appTop h)) := by
    rw [res_top]
    exact Z.toRingedSpace.isUnit_res_basicOpen h
  have e := he.map U.topIso.inv.hom
  change IsUnit ((U.topIso.hom ≫ U.topIso.inv).hom _) at e
  rw [Iso.hom_inv_id] at e
  exact e

lemma contains_restrict (I : (space line T).IdealSheafData)
    {v : Fin (d+1) → Γ(T.left, ⊤)}
    (hv : vanishes C (I.subschemeι ≫ pullback.fst line.hom T.hom)
      (I.subschemeι ≫ proj line T) v)
    {T₂ : Over base.{u}} (g : T₂ ⟶ T) (f : T₂ ⟶ parameter d)
    (k : Fin (d+1)) (hf : ⊤ ≤ f.left ⁻¹ᵁ D.opens k)
    (r : Γ(T₂.left, ⊤)) (hr : ∀ l, ratios D f.left k hf l = g.left.appTop (v l) * r) :
    zeroIdeal C D f ≤ I.comap (change line g) := by
  let m := change line g
  let b := (I.comapIso m).hom ≫ pullback.snd _ _
  have hb : b ≫ I.subschemeι = (I.comap m).subschemeι ≫ m := (MODA03.comapSquare I m).w
  refine contains C _ D _ hv g.left f k hf r hr (I.comap m) b ?_ ?_
  · rw [← Category.assoc b,hb,Category.assoc]
    simp only [m,change,pullback.lift_fst]
  · rw [← Category.assoc b,hb,Category.assoc]
    simp only [m,change,proj,pullback.lift_snd]

lemma local_equation : LocalEquation C D := by
  intro T ht I t
  let p := I.val.subschemeι ≫ proj line T
  let x := I.val.subschemeι ≫ pullback.fst line.hom T.hom
  have : IsFinite p := I.property.1
  have : IsAffine I.val.subscheme := isAffine_of_isAffineHom p
  obtain ⟨v,k,hk,hv⟩ := equations C x p ((HilbFunctor.affineLocal p d).mp I.property) t
  let U := T.left.basicOpen (v k)
  have hU : IsAffineOpen U := (isAffineOpen_top _).basicOpen _
  have : IsAffine U.toScheme := hU
  let e := (restricted_unit (v k)).unit
  let w (j) := U.ι.appTop (v j) * ↑e⁻¹
  have hw : w k = 1 := e.mul_inv
  obtain ⟨l,hl,hl',hc⟩ := exists_chart_hom D k (U.ι ≫ T.hom) w hw
  let f : Over.mk (U.ι ≫ T.hom) ⟶ parameter d := Over.homMk l hl'
  refine ⟨⟨U,hU⟩,hk,f,?_⟩
  exact contains_restrict C D I.val hv (inc T U) f k hl (Units.val e⁻¹) hc

end

theorem projectiveLineHilbert : Specs.GeoVolumeTwo.MOD05.projectiveLineHilbert.{u} := by
  intro S d
  let f : S ⟶ base := specULiftZIsTerminal.from S
  obtain ⟨a, h⟩ := projectiveSquare f 1
  obtain ⟨b, k⟩ := projectiveSquare f d
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts base.{u} 1
  obtain ⟨D⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts base.{u} d
  exact ⟨HilbFunctor.laws _ _, ⟨descend h k d (represent C D (local_equation C D))⟩⟩

end GeoVolumeTwo.MOD05
