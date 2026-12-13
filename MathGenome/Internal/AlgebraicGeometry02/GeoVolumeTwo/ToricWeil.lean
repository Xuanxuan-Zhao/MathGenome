import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricWeil
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ToricOrbits
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Divisors

noncomputable section
open AlgebraicGeometry CategoryTheory Order SchemeFoundations.DivisorSpecs
universe u
namespace GeoVolumeTwo.ToricWeil
open Toric
attribute [local instance] Model.integral Model.locNoeth Model.openT
variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
  {Δ : Set (Set (RealSpace N))} (A : Model k Δ)

abbrev torusOpen := A.embedding.left ''ᵁ ⊤

local instance openNonempty : Nonempty (torusOpen A) := by
  obtain ⟨x⟩ := A.dense.nonempty
  exact ⟨⟨_, x, trivial, rfl⟩⟩

def torusSections : Toric.Laurent k (Character N) ≃+* Γ(A.X.left, torusOpen A) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (Toric.Laurent k (Character N)))).symm ≪≫
    (A.embedding.left.appIso ⊤).symm).commRingCatIsoToRingEquiv

lemma germ_eq (f : Toric.Laurent k (Character N)) :
    laurentGerm A f = A.X.left.germToFunctionField (torusOpen A) (torusSections A f) := rfl

lemma germ_inj : Function.Injective (laurentGerm A) :=
  (A.X.left.germToFunctionField_injective (torusOpen A)).comp (torusSections A).injective

lemma unit_zero {f : Toric.Laurent k (Character N)} (hf : IsUnit f)
    {x : A.X.left} (hx : x ∈ Set.range A.embedding.left) :
    Scheme.ord (laurentGerm A f) x = 0 := by
  rw [germ_eq]
  obtain ⟨y,rfl⟩ := hx
  exact Scheme.ord_of_isUnit (hf.map (torusSections A)) ⟨y,trivial,rfl⟩

lemma regular {a : A.X.left.functionField} (ha : a ≠ 0)
    (h : ∀ x ∈ Set.range A.embedding.left, coheight x = 1 → 0 ≤ Scheme.ord a x) :
    ∃ f, laurentGerm A f = a := by
  have hu : IsAffineOpen (torusOpen A) := by
    rw [torusOpen, Scheme.Hom.image_top_eq_opensRange]
    let : IsAffine (torus k N).left := by
      change IsAffine (Spec (CommRingCat.of (Toric.Laurent k (Character N))))
      infer_instance
    exact isAffineOpen_opensRange _
  have hn : A.X.left.IsNormal := fun x => ⟨inferInstance,A.normal x⟩
  obtain ⟨r,hr⟩ := Divisors.regular_on_affine hn hu ha (fun x => h x.val
    (A.embedding.left.image_le_opensRange ⊤ x.property))
  obtain ⟨f,rfl⟩ := (torusSections A).surjective r
  exact ⟨f,hr⟩

lemma unit_of_zero (a : A.X.left.functionFieldˣ)
    (h : ∀ x ∈ Set.range A.embedding.left, Scheme.ord a.val x = 0) :
    ∃ (c : kˣ) (m : Character N), laurentGerm A ((c : k) • chi k m) = a.val := by
  obtain ⟨f,hf⟩ := regular A a.ne_zero fun x hx _ => (h x hx).ge
  obtain ⟨g,hg⟩ := regular A (a⁻¹).ne_zero fun x hx _ => by
    have e := Scheme.ord_mul (x := x) a.ne_zero (a⁻¹).ne_zero
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, h x hx, zero_add] at e
    have e' := Scheme.ord_mul (x := x) (one_ne_zero : (1 : A.X.left.functionField) ≠ 0)
      one_ne_zero
    rw [one_mul] at e'
    omega
  have hu : IsUnit f := isUnit_iff_exists_inv.mpr ⟨g, germ_inj A (by
    rw [map_mul,hf,hg,← Units.val_mul,mul_inv_cancel,map_one]; rfl)⟩
  obtain ⟨c,m,rfl⟩ := (Laurent.units (Laurent.characterLattice A.fan.1) f).mp hu
  exact ⟨c,m,hf⟩

variable {A} {p : FanRay Δ ≃ BoundaryPrime A}
lemma monomial_order (ho : RayOrders A p) (v : FanRay Δ) (c : kˣ) (m : Character N) :
    Scheme.ord (laurentGerm A ((c : k) • chi k m)) (p v).val = m v.val := by
  classical
  have hu := (Laurent.units (Laurent.characterLattice A.fan.1) _).mpr ⟨c,m,rfl⟩
  obtain ⟨n,hn,e⟩ := (ho v _ hu.ne_zero).1
  have he : m = n := by
    by_contra h
    simp [chi,h] at hn
  subst n
  exact e.symm

lemma boundaryMap_exists [Finite (FanRay Δ)] (p : FanRay Δ ≃ BoundaryPrime A) :
    ∃ D, BoundaryMap A p D := by
  classical
  let b (a : FanRay Δ → ℤ) (x : A.X.left) :=
    if h : coheight x = 1 ∧ x ∉ Set.range A.embedding.left then a (p.symm ⟨x,h⟩) else 0
  have hs (a) : Function.support (b a) ⊆ Set.range (fun v => (p v).val) := by
    intro x hx
    by_cases h : coheight x = 1 ∧ x ∉ Set.range A.embedding.left
    · exact ⟨p.symm ⟨x,h⟩,by simp⟩
    · exact False.elim (hx (dite_eq_right h))
  let D : (FanRay Δ → ℤ) →+ WeilDiv A.X.left := {
    toFun := fun a => ⟨⟨b a,Set.subset_univ _,fun _ _ =>
      ⟨Set.univ,Filter.univ_mem,((Set.finite_range _).subset (hs a)).inter_of_right _⟩⟩,
      fun x hx => by
        obtain ⟨v,rfl⟩ := hs a hx
        exact (p v).property.1⟩
    map_zero' := by
      apply Subtype.ext
      apply DFunLike.ext
      intro x
      change b 0 x = 0
      simp [b]
    map_add' := by
      intro a c
      apply Subtype.ext
      apply DFunLike.ext
      intro x
      change b (a+c) x = b a x + b c x
      unfold b
      split <;> simp }
  refine ⟨D,fun a => ⟨fun v => ?_,fun x hx => ?_⟩⟩
  · change b a (p v).val = a v
    rw [show b a (p v).val = _ from dite_eq_left (p v).property]
    simp
  · exact by_contra fun hn => hx (hs a hn)

variable {D : (FanRay Δ → ℤ) →+ WeilDiv A.X.left}
lemma vanishes (hd : BoundaryMap A p D) (a : FanRay Δ → ℤ)
    {x : A.X.left} (hx : x ∈ Set.range A.embedding.left) : weilCoefficient (D a) x = 0 := by
  apply (hd a).2
  rintro ⟨v,rfl⟩
  exact (p v).property.2 hx

lemma character_divisor (ho : RayOrders A p) (hd : BoundaryMap A p D)
    (m : Character N) (x : A.X.left) :
    weilCoefficient (D (rayPairing Δ m)) x = Scheme.ord (laurentGerm A (chi k m)) x := by
  by_cases ht : x ∈ Set.range A.embedding.left
  · rw [vanishes hd _ ht,unit_zero A (chi_isUnit k m) ht]
  by_cases hx : coheight x = 1
  · obtain ⟨v,hv⟩ := p.surjective ⟨x,hx,ht⟩
    have he : (p v).val = x := congrArg Subtype.val hv
    rw [← he,(hd _).1]
    change m v.val = _
    simpa only [Units.val_one,one_smul] using (monomial_order ho v 1 m).symm
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one hx]
    exact by_contra fun h => hx ((D _).property h)

lemma relations (ho : RayOrders A p) (hd : BoundaryMap A p D) :
    ((QuotientAddGroup.mk' (PrincipalWeil A.X.left)).comp D).ker = (rayPairing Δ).range := by
  ext a
  change (QuotientAddGroup.mk (D a) : WeilClassGroup A.X.left) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨c,m,hm⟩ := unit_of_zero A f (fun x hx => (hf x).symm.trans (vanishes hd a hx))
    refine ⟨m,funext fun v => ?_⟩
    change m v.val = a v
    rw [← (hd a).1 v,hf,← hm,monomial_order ho]
  · rintro ⟨m,rfl⟩
    exact ⟨((chi_isUnit k m).map (laurentGerm A)).unit,character_divisor ho hd m⟩

open scoped Classical
open private affine_primeOf_height affine_primeOf_injective orderHom
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
open SchemeFoundations.CartierWeilComparison (stalk_isDVR)

section Affine
variable {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]
  {U : X.Opens} [Nonempty U]

set_option backward.isDefEq.respectTransparency false in
lemma prime_equation (hn : X.IsNormal) (hu : IsAffineOpen U)
    [UniqueFactorizationMonoid Γ(X,U)] (y : U) (hy : coheight y.val = 1) :
    ∃ f : X.functionFieldˣ, ∀ z : U, coheight z.val = 1 →
      Scheme.ord f.val z.val = if z.val = y.val then 1 else 0 := by
  classical
  let P := (hu.primeIdealOf y).asIdeal
  have hp : P.height = 1 := (affine_primeOf_height hu y).trans hy
  let := IsIntegral.component_integral U
  obtain ⟨a,ha⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hp
  change P = Ideal.span {a} at ha
  have hne : X.germToFunctionField U a ≠ 0 := by
    intro e
    have he := X.germToFunctionField_injective U (e.trans (map_zero _).symm)
    exact P.ne_bot_of_height_eq_one hp (by rw [ha,he,Ideal.span_singleton_zero])
  refine ⟨Units.mk0 _ hne, fun z hz => ?_⟩
  let := stalk_isDVR hn hz
  let := X.presheaf.algebra_section_stalk z
  let := hu.isLocalization_stalk z
  rw [Scheme.ord_eq_iff hz (Units.mk0 _ hne).ne_zero,Units.val_mk0,
    ← X.algebraMap_germ_eq_germToFunctionField z.property]
  split
  next h =>
    have he : z = y := Subtype.ext h
    subst z
    apply Ring.ordFrac_irreducible
    apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    have hm : Ideal.map (X.presheaf.germ U y y.property).hom P =
        IsLocalRing.maximalIdeal (X.presheaf.stalk y.val) :=
      IsLocalization.AtPrime.map_eq_maximalIdeal _ _
    rw [← hm,ha,Ideal.map_span,Set.image_singleton]
  next h =>
    apply Ring.ordFrac_of_isUnit
    apply IsLocalization.map_units (X.presheaf.stalk z.val)
      (⟨a,?_⟩ : (hu.primeIdealOf z).asIdeal.primeCompl)
    intro ha'
    have hle : P ≤ (hu.primeIdealOf z).asIdeal := by rwa [ha,Ideal.span_singleton_le_iff_mem]
    have hq := (affine_primeOf_height hu z).trans hz
    have : P.FiniteHeight := ⟨Or.inr (by rw [hp]; simp)⟩
    exact h (congrArg Subtype.val (affine_primeOf_injective hu (PrimeSpectrum.ext
      (P.eq_of_le_of_height_le hle (hq.trans hp.symm).le))).symm)

lemma affine_equation (hn : X.IsNormal) (hu : IsAffineOpen U)
    [UniqueFactorizationMonoid Γ(X,U)] (W : WeilDiv X) :
    ∃ f : X.functionFieldˣ, ∀ z : U, Scheme.ord f.val z.val = weilCoefficient W z.val := by
  let S := (U : Set X) ∩ Function.support (weilCoefficient W)
  have hs : S.Finite := W.val.locallyFiniteSupport.finite_inter_support_of_isCompact hu.isCompact
  let := hs.fintype
  have gen (y : S) := prime_equation hn hu ⟨y.val,y.property.1⟩ (W.property y.property.2)
  choose g hg using gen
  let a := ∑ y : S, weilCoefficient W y.val • Additive.ofMul (g y)
  refine ⟨a.toMul,fun z => ?_⟩
  by_cases hz : coheight z.val = 1
  · change orderHom z.val a = _
    have ev (y : S) : orderHom z.val (Additive.ofMul (g y)) =
        if z.val = y.val then 1 else 0 := hg y z hz
    simp only [a,map_sum,map_zsmul,ev,smul_ite,smul_zero,zsmul_eq_mul,mul_one]
    by_cases h : z.val ∈ S
    · let y : S := ⟨z.val,h⟩
      rw [Finset.sum_eq_single y]
      · simp [y]
      · intro i _ hi
        exact ite_eq_right fun e => hi (Subtype.ext e.symm)
      · simp
    · have he : weilCoefficient W z.val = 0 := by
        exact by_contra fun hw => h ⟨z.property,hw⟩
      rw [he]
      apply Finset.sum_eq_zero
      intro i _
      exact ite_eq_right (show z.val ≠ i.val from fun e => h (e.symm ▸ i.property))
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one hz]
    exact Eq.symm (by_contra fun hw => hz (W.property hw))
end Affine

lemma generation (hd : BoundaryMap A p D) :
    Function.Surjective ((QuotientAddGroup.mk' (PrincipalWeil A.X.left)).comp D) := by
  let := (Laurent.factorial k _ (Laurent.characterLattice A.fan.1)).1
  let := (Laurent.factorial k _ (Laurent.characterLattice A.fan.1)).2
  let := IsIntegral.component_integral (torusOpen A)
  let : UniqueFactorizationMonoid Γ(A.X.left,torusOpen A) :=
    (torusSections A).toMulEquiv.uniqueFactorizationMonoid_iff.mp inferInstance
  have hu : IsAffineOpen (torusOpen A) := by
    rw [torusOpen, Scheme.Hom.image_top_eq_opensRange]
    let : IsAffine (torus k N).left := by
      change IsAffine (Spec (CommRingCat.of (Toric.Laurent k (Character N))))
      infer_instance
    exact isAffineOpen_opensRange _
  have hn : A.X.left.IsNormal := fun x => ⟨inferInstance,A.normal x⟩
  intro c
  obtain ⟨W,rfl⟩ := QuotientAddGroup.mk'_surjective (PrincipalWeil A.X.left) c
  obtain ⟨f,hf⟩ := affine_equation hn hu W
  let a := fun v => weilCoefficient W (p v).val - Scheme.ord f.val (p v).val
  refine ⟨a,Eq.symm ?_⟩
  change QuotientAddGroup.mk' (PrincipalWeil A.X.left) W =
    QuotientAddGroup.mk' (PrincipalWeil A.X.left) (D a)
  rw [← sub_eq_zero,← map_sub]
  change (QuotientAddGroup.mk (W - D a) : WeilClassGroup A.X.left) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  refine ⟨f,fun x => ?_⟩
  change weilCoefficient W x - weilCoefficient (D a) x = _
  by_cases ht : x ∈ Set.range A.embedding.left
  · rw [vanishes hd _ ht,sub_zero]
    obtain ⟨y,rfl⟩ := ht
    exact (hf ⟨_,y,trivial,rfl⟩).symm
  by_cases hx : coheight x = 1
  · obtain ⟨v,hv⟩ := p.surjective ⟨x,hx,ht⟩
    have he : (p v).val = x := congrArg Subtype.val hv
    rw [← he,(hd _).1]
    exact sub_sub_cancel _ _
  · have zero (E : WeilDiv A.X.left) : weilCoefficient E x = 0 :=
      by_contra fun h => hx (E.property h)
    rw [zero,zero,sub_zero,Scheme.ord_eq_zero_of_coheight_neq_one hx]

lemma presentation_of_orders [Finite (FanRay Δ)] (ho : RayOrders A p) :
    ∃ D, BoundaryMap A p D ∧ Presentation A D := by
  obtain ⟨D,hd⟩ := boundaryMap_exists p
  refine ⟨D,hd,character_divisor ho hd,?_,generation hd,relations ho hd⟩
  exact fun _ => ⟨fun h v => congrFun (AddMonoidHom.mem_ker.mp h) v,
    fun h => AddMonoidHom.mem_ker.mpr (funext h)⟩

theorem classes_of_boundary (hb : ToricWeilSpec.boundary.{u}) : ToricWeilSpec.classes.{u} := by
  intro k _ N _ Δ A
  obtain ⟨hf,p,hc,ho⟩ := hb A
  exact ⟨p,hc,ho,presentation_of_orders ho⟩


section Rays
variable {v w : N}

lemma normalize_lattice (hl : IsLattice N) (hv : v ≠ 0) :
    ∃ (d : ℕ) (w : N) (m : Character N), 0 < d ∧ v = d • w ∧ m w = 1 := by
  let := hl.1
  let := hl.2
  let E := Module.evalEquiv ℤ N
  let I : _root_.Ideal ℤ := LinearMap.range (E v)
  obtain ⟨a,ha⟩ := (inferInstance : I.IsPrincipal)
  change I = Ideal.span {a} at ha
  let d := a.natAbs
  have he : I = Ideal.span {(d : ℤ)} := by
    rw [ha]
    rcases le_total 0 a with h|h
    · rw [show (d : ℤ) = a from (Int.natCast_natAbs a).trans (abs_of_nonneg h)]
    · rw [show (d : ℤ) = -a from (Int.natCast_natAbs a).trans (abs_of_nonpos h),Ideal.span_singleton_neg]
  have div (m : Character N) : ∃ z : ℤ, m v = d * z := by
    apply Ideal.mem_span_singleton.mp
    rw [← he]
    exact ⟨m,rfl⟩
  choose q hq using div
  have hd : (d : ℤ) ≠ 0 := by
    intro h
    apply hv
    apply E.injective
    ext m
    change m v = m 0
    rw [hq,h,zero_mul,map_zero]
  let L : Character (Character N) := {
    toFun := q
    map_add' := fun m n => mul_left_cancel₀ hd (by rw [← hq,mul_add,← hq,← hq]; rfl)
    map_smul' := fun r m => mul_left_cancel₀ hd (by
      change (d : ℤ) * q (r • m) = d * (r * q m)
      rw [← hq,mul_left_comm,← hq]; rfl) }
  have hh : (d : ℤ) ∈ I := by rw [he]; exact Ideal.subset_span rfl
  obtain ⟨m,hm⟩ := hh
  refine ⟨d,E.symm L,m,Nat.pos_of_ne_zero (by exact_mod_cast hd),?_,?_⟩
  · apply E.injective
    rw [map_nsmul,E.apply_symm_apply]
    ext n
    change n v = d • q n
    rw [hq,nsmul_eq_mul]
  · change m ((Module.evalEquiv ℤ N).symm L) = 1
    rw [Module.apply_evalEquiv_symm_apply]
    apply mul_left_cancel₀ hd
    change (d : ℤ) * q m = d * 1
    rw [← hq,mul_one]
    exact hm

lemma dual_parameter (hl : IsLattice N) (hv : Primitive v) :
    ∃ m : Character N, m v = 1 := by
  obtain ⟨d,w,m,_,e,h⟩ := normalize_lattice hl hv.1
  rw [hv.2 d w e,one_smul] at e
  exact ⟨m,e.symm ▸ h⟩

lemma primitive_ray_injective (hl : IsLattice N) (hv : Primitive v) (hw : Primitive w)
    (h : ray v = ray w) : v = w := by
  obtain ⟨m,hm⟩ := dual_parameter hl hw
  obtain ⟨t,ht,he⟩ := show toReal N v ∈ ray w from h ▸
    (show toReal N v ∈ ray v from ⟨1,zero_le_one,(one_smul ℝ _).symm⟩)
  have eq (n : Character N) : (n v : ℝ) = t * (n w : ℝ) := by
    rw [← pairing_lattice,← pairing_lattice,he]
    exact map_smul _ _ _
  have e := eq m
  rw [hm,Int.cast_one,mul_one] at e
  let d := (m v).toNat
  have hd : (d : ℝ) = t := by
    have hh : 0 ≤ m v := by exact_mod_cast (e.symm ▸ ht : (0 : ℝ) ≤ ↑(m v))
    rw [← e]; exact_mod_cast Int.toNat_of_nonneg hh
  have ev : v = d • w := by
    let := hl.1
    let := hl.2
    apply (Module.evalEquiv ℤ N).injective
    ext n
    change n v = n (d • w)
    rw [map_nsmul,nsmul_eq_mul]
    have hh := eq n
    rw [← hd] at hh
    exact_mod_cast hh
  rwa [hv.2 d w ev,one_smul] at ev

lemma finite_rays (hf : IsFan Δ) : Finite (FanRay Δ) := by
  let := hf.2.1.1.to_subtype
  exact Finite.of_injective (fun v : FanRay Δ => (⟨ray v.val,v.property.2⟩ : Δ))
    fun v w h => Subtype.ext (primitive_ray_injective hf.1 v.property.1 w.property.1
      (congrArg Subtype.val h))
end Rays

open private supportInChart from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TOR01
open AddMonoidAlgebra
section RayChart
variable {v : N} {m : Character N}

lemma mem_ray_chart : m ∈ chartMonoid (ray v) ↔ 0 ≤ m v := by
  constructor
  · intro h
    have he := h (toReal N v) ⟨1,zero_le_one,(one_smul ℝ _).symm⟩
    rw [pairing_lattice] at he
    exact_mod_cast he
  · rintro h _ ⟨t,ht,rfl⟩
    change 0 ≤ extendCharacter N m _
    rw [map_smul,smul_eq_mul]
    apply mul_nonneg ht
    change 0 ≤ pairing (extendCharacter N m) (toReal N v)
    rw [pairing_lattice]
    exact_mod_cast h

abbrev incl (k : Type u) [Field k] (v : N) := inclusion k (chartMonoid (ray v))

lemma chart_order {f : chartRing k (ray v)} {a : ℤ}
    (ha : HasWeightOrder (rayWeight v) (incl k v f) a) : 0 ≤ a := by
  obtain ⟨n,hn,rfl⟩ := ha.1
  exact mem_ray_chart.mp (supportInChart _ f n hn)

lemma chart_lift {f : Toric.Laurent k (Character N)} {a : ℤ}
    (ha : HasWeightOrder (rayWeight v) f a) (h : 0 ≤ a) :
    ∃ g, incl k v g = f := by
  let S := chartMonoid (ray v)
  have hs : ↑f.coeff.support ⊆ Set.range S.subtype := by
    intro n hn
    exact ⟨⟨n,mem_ray_chart.mpr (h.trans (ha.2 n (Finsupp.mem_support_iff.mp hn)))⟩,rfl⟩
  exact ⟨comapDomain S.subtype Subtype.val_injective f,
    mapDomain_comapDomain hs Subtype.val_injective⟩

lemma chi_order (v : N) (m : Character N) : HasWeightOrder (rayWeight v) (chi k m) (m v) := by
  refine ⟨⟨m,by simp [chi],rfl⟩, fun n hn => ?_⟩
  by_cases he : m = n
  · subst n; exact le_rfl
  · simp [chi,he] at hn

def parameter (k : Type u) [Field k] (hm : m v = 1) : chartRing k (ray v) :=
  single ⟨m,mem_ray_chart.mpr (by omega)⟩ 1

lemma incl_parameter (hm : m v = 1) : incl k v (parameter k hm) = chi k m :=
  inclusion_single _ _ _ _

lemma parameter_dvd (hl : IsLattice N) (hm : m v = 1)
    {f : chartRing k (ray v)} {a : ℤ}
    (ha : HasWeightOrder (rayWeight v) (incl k v f) a) :
    parameter k hm ∣ f ↔ 0 < a := by
  have h := Laurent.characterLattice hl
  constructor
  · rintro ⟨g,rfl⟩
    have hg : incl k v g ≠ 0 := by
      intro he
      obtain ⟨n,hn,_⟩ := ha.1
      rw [map_mul,he,mul_zero] at hn
      exact hn rfl
    obtain ⟨b,hb⟩ := Laurent.existsOrder (rayWeight v) hg
    rw [map_mul,incl_parameter] at ha
    rw [Laurent.orderUnique ha (Laurent.orderMul h _ _ _ _ _ (chi_order v m) hb).2,hm]
    exact add_pos_of_pos_of_nonneg zero_lt_one (chart_order hb)
  · intro hpos
    obtain ⟨g,hg⟩ := chart_lift
      (Laurent.orderMul h _ _ _ _ _ (chi_order v (-m)) ha).2 (by rw [LinearMap.neg_apply,hm]; omega)
    refine ⟨g,inclusion_injective k (chartMonoid (ray v)) ?_⟩
    change incl k v f = incl k v (parameter k hm * g)
    rw [map_mul,incl_parameter,hg,← mul_assoc,← chi_add,add_neg_cancel,chi_zero,one_mul]

lemma parameter_prime (hl : IsLattice N) (hm : m v = 1) : Prime (parameter k hm) := by
  have h := Laurent.characterLattice hl
  have hp : HasWeightOrder (rayWeight v) (incl k v (parameter k hm)) 1 := by
    rw [incl_parameter,← hm]
    exact chi_order _ _
  refine ⟨fun e => ?_,fun hu => ?_,fun f g hfg => ?_⟩
  · obtain ⟨n,hn,_⟩ := hp.1
    rw [e,map_zero] at hn
    exact hn rfl
  · have he : HasWeightOrder (rayWeight v) (incl k v 1) 0 := by
      rw [map_one]
      exact chi_order v (0 : Character N)
    exact lt_irrefl _ ((parameter_dvd hl hm he).mp hu.dvd)
  · by_cases hf : incl k v f = 0
    · have he := inclusion_injective k _ (hf.trans (map_zero (incl k v)).symm)
      exact Or.inl (he.symm ▸ dvd_zero _)
    by_cases hg : incl k v g = 0
    · have he := inclusion_injective k _ (hg.trans (map_zero (incl k v)).symm)
      exact Or.inr (he.symm ▸ dvd_zero _)
    obtain ⟨a,ha⟩ := Laurent.existsOrder (rayWeight v) hf
    obtain ⟨b,hb⟩ := Laurent.existsOrder (rayWeight v) hg
    have he := (Laurent.orderMul h _ _ _ _ _ ha hb).2
    rw [← map_mul] at he
    have := (parameter_dvd hl hm he).mp hfg
    rw [parameter_dvd hl hm ha,parameter_dvd hl hm hb]
    omega

lemma ray_order_of_parameter (A : Model k Δ) (hm : m v = 1) (x : A.X.left)
    (hπ : Scheme.ord (laurentGerm A (chi k m)) x = 1)
    (hu : ∀ g : chartRing k (ray v), ¬ parameter k hm ∣ g →
      Scheme.ord (laurentGerm A (incl k v g)) x = 0)
    (f : Toric.Laurent k (Character N)) (hf : f ≠ 0) :
    HasWeightOrder (rayWeight v) f (Scheme.ord (laurentGerm A f) x) := by
  let L : Character (Character N) := {
    toFun := fun n => Scheme.ord (laurentGerm A (chi k n)) x
    map_add' := by
      intro n r
      rw [chi_add,map_mul,Scheme.ord_mul ((chi_isUnit _ _).map _).ne_zero
        ((chi_isUnit _ _).map _).ne_zero]
    map_smul' := by
      let l : Character N →+ ℤ := {
        toFun := fun n => Scheme.ord (laurentGerm A (chi k n)) x
        map_zero' := by
          rw [chi_zero,map_one]
          have e := Scheme.ord_mul (x := x) (one_ne_zero : (1 : A.X.left.functionField) ≠ 0)
            one_ne_zero
          rw [one_mul] at e
          omega
        map_add' := by
          intro n r
          rw [chi_add,map_mul,Scheme.ord_mul ((chi_isUnit _ _).map _).ne_zero
            ((chi_isUnit _ _).map _).ne_zero] }
      exact fun r n => map_zsmul l r n }
  obtain ⟨a,ha⟩ := Laurent.existsOrder (rayWeight v) hf
  let n := (-a) • m
  have hb : HasWeightOrder (rayWeight v) (chi k n * f) 0 := by
    have e := (Laurent.orderMul (Laurent.characterLattice A.fan.1) _ _ _ _ _
      (chi_order v n) ha).2
    rwa [show n v + a = 0 by simp [n,hm]] at e
  obtain ⟨g,hg⟩ := chart_lift hb le_rfl
  rw [← hg] at hb
  have h := hu g (fun e => lt_irrefl _ ((parameter_dvd A.fan.1 hm hb).mp e))
  have hne : laurentGerm A f ≠ 0 := fun e => hf (germ_inj A (e.trans (map_zero _).symm))
  rw [hg,map_mul,Scheme.ord_mul ((chi_isUnit _ _).map _).ne_zero hne] at h
  have he : L n = -a := by
    rw [show n = (-a) • m from rfl,map_smul,show L m = 1 from hπ]
    simp
  change L n + _ = 0 at h
  rw [he,neg_add_eq_zero] at h
  rwa [← h]
end RayChart

section Chart
variable {R S : CommRingCat.{u}} {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  (j : Spec R ⟶ X) [IsOpenImmersion j]

abbrev chartU := j ''ᵁ ⊤
def chartSec : R ⟶ Γ(X, chartU j) :=
  (Scheme.ΓSpecIso R).inv ≫ (j.appIso ⊤).inv

omit [AlgebraicGeometry.IsIntegral X] in
lemma chart_stalk (z : PrimeSpectrum R) :
    chartSec j ≫ X.presheaf.germ (chartU j) (j z) ⟨z,trivial,rfl⟩ ≫ j.stalkMap z =
      StructureSheaf.toStalk R z := by
  have h : (j.appIso ⊤).hom ≫ (Spec R).presheaf.germ ⊤ z trivial =
      j.app (chartU j) ≫ (Spec R).presheaf.germ _ z ⟨z,trivial,rfl⟩ := by
    erw [Scheme.Hom.appIso_hom,Category.assoc,TopCat.Presheaf.germ_res]
  erw [Scheme.Hom.germ_stalkMap,← h,chartSec,Category.assoc,Iso.inv_hom_id_assoc]
  rfl

lemma chart_compare (i : Spec S ⟶ X) [IsOpenImmersion i]
    (r : R ⟶ S) (e : Spec.map r ≫ j = i) [Nonempty (chartU j)] [Nonempty (chartU i)] :
    chartSec j ≫ X.germToFunctionField (chartU j) =
      r ≫ chartSec i ≫ X.germToFunctionField (chartU i) := by
  have le : chartU i ≤ chartU j := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨Spec.map r x,trivial,congrArg (fun f : Spec S ⟶ X => f x) e⟩
  have h : chartSec j ≫ X.presheaf.map (homOfLE le).op = r ≫ chartSec i := by
    apply (cancel_mono (i.appIso ⊤).hom).mp
    have h1 : X.presheaf.map (homOfLE le).op ≫ (i.appIso ⊤).hom =
        (j.appIso ⊤).hom ≫ (Spec.map r).appTop := by
      rw [Scheme.Hom.appIso_hom',Scheme.Hom.map_appLE,Scheme.Hom.appIso_hom']
      unfold Scheme.Hom.appTop
      erw [Scheme.Hom.app_eq_appLE,Scheme.Hom.appLE_comp_appLE]
      subst i
      rfl
    rw [Category.assoc,h1,chartSec,chartSec,Category.assoc,Iso.inv_hom_id_assoc,
      Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
      Scheme.ΓSpecIso_inv_naturality]
  rw [← Category.assoc,← h,Category.assoc]
  unfold Scheme.germToFunctionField
  rw [TopCat.Presheaf.germ_res]

set_option backward.isDefEq.respectTransparency false in
lemma chart_orders [IsLocallyNoetherian X] [Nonempty (chartU j)] (hn : X.IsNormal)
    (z : PrimeSpectrum R) (hz : coheight (j z) = 1) (t : R)
    (ht : z.asIdeal = Ideal.span {t}) :
    Scheme.ord (X.germToFunctionField (chartU j) (chartSec j t)) (j z) = 1 ∧
    ∀ g : R, g ∉ z.asIdeal →
      Scheme.ord (X.germToFunctionField (chartU j) (chartSec j g)) (j z) = 0 := by
  let := stalk_isDVR hn hz
  let B := X.presheaf.stalk (j z)
  let C := (Spec.structureSheaf R).presheaf.stalk z
  let : IsLocalRing C := inferInstanceAs (IsLocalRing ((Spec R).presheaf.stalk z))
  let e : B ≃+* C := (asIso (j.stalkMap z)).commRingCatIsoToRingEquiv
  let b := fun a => X.presheaf.germ (chartU j) (j z) ⟨z,trivial,rfl⟩ (chartSec j a)
  have he (a) : e (b a) = algebraMap R C a :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (chart_stalk j z)) a
  have hgen : IsLocalRing.maximalIdeal B = Ideal.span {b t} := by
    apply Ideal.comap_injective_of_surjective (e.symm : C →+* B) e.symm.surjective
    erw [Ideal.comap_symm e,Ideal.comap_symm e]
    rw [IsLocalRing.map_ringEquiv_maximalIdeal,Ideal.map_span,Set.image_singleton]
    have hm : Ideal.map (algebraMap R C) z.asIdeal = IsLocalRing.maximalIdeal C :=
      IsLocalization.AtPrime.map_eq_maximalIdeal _ _
    rw [ht,Ideal.map_span,Set.image_singleton] at hm
    exact hm.symm.trans (by rw [← he])
  have hi := (IsDiscreteValuationRing.irreducible_iff_uniformizer (b t)).mpr hgen
  constructor
  · rw [← X.algebraMap_germ_eq_germToFunctionField (show j z ∈ chartU j from ⟨z,trivial,rfl⟩)]
    have hne : algebraMap B X.functionField (b t) ≠ 0 := fun h =>
      hi.ne_zero ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
    exact (Scheme.ord_eq_iff hz hne).mpr (Ring.ordFrac_irreducible hi)
  · intro g hg
    have hu : IsUnit (b g) := by
      apply (isUnit_map_iff e _).mp
      rw [he]
      exact IsLocalization.map_units C (⟨g,hg⟩ : z.asIdeal.primeCompl)
    rw [← X.algebraMap_germ_eq_germToFunctionField (show j z ∈ chartU j from ⟨z,trivial,rfl⟩)]
    exact (Scheme.ord_eq_iff hz (hu.map (algebraMap B X.functionField)).ne_zero).mpr
      (Ring.ordFrac_of_isUnit hu)
end Chart

attribute [local instance] Atlas.immersion
variable {σ τ : Set (RealSpace N)}

lemma chart_height (A : Model k Δ) (hs : σ ∈ Δ) (z : PrimeSpectrum (chartRing k σ)) :
    z.asIdeal.height = coheight (A.j σ hs z) :=
  (idealHeight_eq_coheight (CommRingCat.of (chartRing k σ)) z).trans
    (coheight_eq_of_isOpenImmersion (x := (show chartSpec k σ from z)) (A.j σ hs)).symm

lemma chart_noeth (k : Type u) [Field k] (hl : IsLattice N) (hs : IsCone σ) :
    IsNoetherianRing (chartRing k σ) := by
  have : Algebra.FiniteType k (chartRing k σ) := by
    apply AddMonoidAlgebra.finiteType_iff_fg.mpr
    apply (AddMonoid.fg_iff_addSubmonoid_fg _).mpr
    obtain ⟨s,h,e⟩ := (TOR01.monoid hl hs).1
    exact (AddSubmonoid.fg_iff _).mpr ⟨s,e,h⟩
  exact Algebra.FiniteType.isNoetherianRing k _

lemma ray_exists (A : Model k Δ) (v : FanRay Δ) :
    ∃ x : BoundaryPrime A, x.val ∈ Set.range (A.j _ v.property.2) ∧
      ∀ f : Toric.Laurent k (Character N), f ≠ 0 →
        HasWeightOrder (rayWeight v.val) f (Scheme.ord (laurentGerm A f) x.val) := by
  obtain ⟨m,hm⟩ := dual_parameter A.fan.1 v.property.1
  let R := CommRingCat.of (chartRing k (ray v.val))
  let j := A.j _ v.property.2
  let t := parameter k hm
  let := (TOR01.normal A.fan.1 (A.fan.2.1.2.1 _ v.property.2) k).1
  let := chart_noeth k A.fan.1 (A.fan.2.1.2.1 _ v.property.2)
  have hp : Prime t := parameter_prime A.fan.1 hm
  let z : PrimeSpectrum (chartRing k (ray v.val)) :=
    ⟨Ideal.span {t},(Ideal.span_singleton_prime hp.ne_zero).mpr hp⟩
  have hz : coheight (j z) = 1 := (chart_height A _ z).symm.trans
    (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr hp.ne_zero) hp.not_isUnit)
  let : Nonempty (chartU j) := ⟨⟨_,z,trivial,rfl⟩⟩
  have hn : A.X.left.IsNormal := fun x => ⟨inferInstance,A.normal x⟩
  obtain ⟨h1,h0⟩ := chart_orders j hn z hz t rfl
  have eq (g : chartRing k (ray v.val)) :
      A.X.left.germToFunctionField (chartU j) (chartSec j g) =
      laurentGerm A (incl k v.val g) := by
    let : Nonempty (chartU A.embedding.left) := openNonempty A
    have e := chart_compare j A.embedding.left (CommRingCat.ofHom (incl k v.val).toRingHom)
      (A.onChart _ v.property.2)
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) g
  rw [eq,show t = parameter k hm from rfl,incl_parameter] at h1
  have ht : j z ∉ Set.range A.embedding.left := by
    intro he
    exact one_ne_zero (h1.symm.trans (unit_zero A (chi_isUnit k m) he))
  refine ⟨⟨_,hz,ht⟩,⟨z,rfl⟩,ray_order_of_parameter A hm _ h1 ?_⟩
  intro g hg
  rw [← eq]
  exact h0 g fun he => hg (Ideal.mem_span_singleton.mp he)

open ToricOrbits ConeDual
def MinimalAt (A : Model k Δ) (x : A.X.left) (σ : Set (RealSpace N)) : Prop :=
  ∀ τ (ht : τ ∈ Δ), x ∈ Set.range (A.j τ ht) → σ ⊆ τ

lemma boundary_not_zero (A : Model k Δ) (x : BoundaryPrime A) :
    x.val ∉ Set.range (A.j _ A.fan.2.2) := by
  rintro ⟨z,hz⟩
  let i := ToricCharts.torusIn k ({0} : Set (RealSpace N))
  let : IsIso i := ToricCharts.zero_iso k N
  apply x.property.2
  refine ⟨inv i z,?_⟩
  have e : i ≫ A.j _ A.fan.2.2 = A.embedding.left := A.onChart _ _
  exact (congrArg (fun f : (torus k N).left ⟶ A.X.left => f (inv i z)) e.symm).trans (by
    change (inv i ≫ i ≫ A.j _ A.fan.2.2) z = _
    rw [IsIso.inv_hom_id_assoc,hz])

lemma nonzero_member (hs : RationalPolyhedral σ) (hn : σ ≠ {0}) :
    ∃ x ∈ σ, x ≠ 0 := by
  by_contra! he
  exact hn (Set.Subset.antisymm (fun x hx => he x hx) (ToricCharts.zero_sub hs))

lemma ray_minimal (A : Model k Δ) (x : BoundaryPrime A) (v : FanRay Δ)
    (hx : x.val ∈ Set.range (A.j _ v.property.2)) : MinimalAt A x.val (ray v.val) := by
  intro σ hs h
  have hi := ToricCharts.common A.fan v.property.2 hs
  have hn : ray v.val ∩ σ ≠ {0} := by
    have e : x.val ∈ Set.range (A.j _ hi) := by rw [← A.overlap _ v.property.2 _ hs]; exact ⟨hx,h⟩
    intro he
    exact boundary_not_zero A x (by
      generalize ray v.val ∩ σ = τ at hi e he
      subst τ
      exact e)
  obtain ⟨y,⟨⟨t,ht,rfl⟩,hy⟩,hne⟩ := nonzero_member (A.fan.2.1.2.1 _ hi).1 hn
  have ht' : t ≠ 0 := fun he => hne (by rw [he,zero_smul])
  have hc := (genPrimal (A.fan.2.1.2.1 _ hs).1).closed
  rintro _ ⟨s,hs',rfl⟩
  exact hc.scale hs' (by simpa [inv_smul_smul₀ ht'] using hc.scale (inv_nonneg.mpr ht) hy)

lemma ray_unique (A : Model k Δ) (v : FanRay Δ) (x y : BoundaryPrime A)
    (hx : x.val ∈ Set.range (A.j _ v.property.2))
    (hy : y.val ∈ Set.range (A.j _ v.property.2)) : x = y := by
  obtain ⟨m,hm⟩ := dual_parameter A.fan.1 v.property.1
  let t := parameter k hm
  let := (TOR01.normal A.fan.1 (A.fan.2.1.2.1 _ v.property.2) k).1
  have hp : Prime t := parameter_prime A.fan.1 hm
  have eq (b : BoundaryPrime A) (z : PrimeSpectrum (chartRing k (ray v.val)))
      (hz : A.j _ v.property.2 z = b.val) : z.asIdeal = Ideal.span {t} := by
    have hmin := ray_minimal A b v ⟨z,hz⟩
    rw [← hz] at hmin
    have hmem : t ∈ z.asIdeal := by
      apply minimalVanishing A v.property.2 z hmin
      intro h
      have e : pairing (extendCharacter N m) (toReal N v.val) = 0 :=
        h _ ⟨1,zero_le_one,(one_smul ℝ _).symm⟩
      simp [hm] at e
    have h1 := (chart_height A v.property.2 z).trans (hz.symm ▸ b.property.1)
    exact Ideal.eq_span_singleton_of_height_eq_one h1 hmem hp
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  apply Subtype.ext
  rw [← ha,← hb]
  exact congrArg (A.j _ v.property.2) (PrimeSpectrum.ext ((eq x a ha).trans (eq y b hb).symm))

open ToricCharts in
set_option maxHeartbeats 450000 in
lemma no_intermediate_face (A : Model k Δ) (hs : σ ∈ Δ)
    (z : PrimeSpectrum (chartRing k σ)) (hz : coheight (A.j _ hs z) = 1)
    (hm : MinimalAt A (A.j _ hs z) σ) (ht : FaceOf τ σ) (hne : τ ≠ σ) :
    τ = {0} := by
  by_contra hn
  have hc := A.fan.2.1.2.1 _ hs
  let := (TOR01.normal A.fan.1 hc k).1
  let i := faceSub ht
  let r := dualRing (RingHom.id k) (spanLattice τ).mkQ
    (show Set.MapsTo (proj τ) σ (proj τ '' σ) from Set.mapsTo_image _ _)
  let F := r.comp (starRing k i).toRingHom
  have kill (a : chartMonoid σ) (c : k) (h : ¬ annihilates τ a.val) :
      F (single a c) = 0 := by
    change r (starRing k i _) = _
    rw [starDead _ _ _ _ h,map_zero]
  have keep (a : chartMonoid σ) (c : k) (h : annihilates τ a.val) :
      F (single a c) = single a c := by
    change r (starRing k i _) = _
    rw [starLive _ _ _ _ h]
    unfold r
    rw [dual_single]
    rfl
  have van := minimalVanishing A hs z hm
  let P := RingHom.ker F
  have le : P ≤ z.asIdeal := by
    let q := Ideal.Quotient.mk z.asIdeal
    have he : q.comp F = q := by
      apply RingHom.ext
      intro a
      induction a using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add,map_add,ha,hb]
      | single a c =>
        rw [RingHom.comp_apply]
        by_cases h : annihilates τ a.val
        · rw [keep a c h]
        rw [kill a c h,map_zero]
        symm
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        have ha := van a fun ha => h fun x hx => ha x (i hx)
        simpa using z.asIdeal.mul_mem_left (single (0 : chartMonoid σ) c) ha
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q a = 0
    exact (DFunLike.congr_fun he a).symm.trans (by rw [RingHom.comp_apply,
      show F a = 0 from ha,map_zero])
  have ne : P ≠ z.asIdeal := by
    obtain ⟨_,m,h,ha,hb⟩ := expose A.fan.1 hc.1 ht
    have hna : ¬ annihilates σ m := by
      intro h'
      apply hne
      exact Set.Subset.antisymm i fun x hx => by
        by_contra ht'
        exact (hb x ⟨hx,ht'⟩).ne' (h' x hx)
    intro eq
    have he : F (single (⟨m,h⟩ : chartMonoid σ) 1) = 0 :=
      show single (⟨m,h⟩ : chartMonoid σ) (1:k) ∈ P from eq.symm ▸ van ⟨m,h⟩ hna
    rw [keep ⟨m,h⟩ 1 ha] at he
    simp at he
  have height := (chart_height A hs z).trans hz
  have : P.IsPrime := RingHom.ker_isPrime F
  have hlt := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne le ne)
  rw [height] at hlt
  have hbot : P = ⊥ := Ideal.height_eq_zero_iff_eq_bot.mp (by
    by_contra h
    have he : 1 ≤ P.height := Order.one_le_iff_ne_zero.mpr h
    have := (add_le_add_left he 1).trans hlt
    norm_num at this)
  obtain ⟨x,hx,hx0⟩ := nonzero_member (faceGen hc.1 ht) hn
  obtain ⟨_,m,h,_,hb⟩ := expose A.fan.1 hc.1
    (fanFace A.fan A.fan.2.2 hs (zero_sub hc.1))
  have hna : ¬ annihilates τ m := fun he => (hb x ⟨i hx,hx0⟩).ne' (he x hx)
  have mem : single (⟨m,h⟩ : chartMonoid σ) (1:k) ∈ P := kill ⟨m,h⟩ 1 hna
  rw [hbot,Ideal.mem_bot] at mem
  simp at mem


lemma cone_ray (hl : IsLattice N) (hs : IsCone σ) (hn : σ ≠ {0})
    (h : ∀ τ, FaceOf τ σ → τ ≠ σ → τ = {0}) :
    ∃ v : N, Primitive v ∧ ray v = σ := by
  obtain ⟨x,hx,hx0⟩ := nonzero_member hs.1 hn
  obtain ⟨s,hf,he⟩ := facets hl hs.1
  have hn' : -x ∉ σ := fun he => hx0 (hs.2 x hx he)
  have hex : ∃ m ∈ s, ¬ 0 ≤ extendCharacter N m (-x) := by
    by_contra! hall
    apply hn'
    rw [he]
    exact ⟨Submodule.neg_mem _ (Submodule.subset_span hx),hall⟩
  obtain ⟨m,hm,_⟩ := hex
  obtain ⟨ht,hd⟩ := hf m hm
  have ht0 := h _ ht (by
    intro e
    rw [e] at hd
    omega)
  rw [ht0,Submodule.span_singleton_eq_bot.mpr rfl,finrank_bot,zero_add] at hd
  let := hl.1
  let := hl.2
  have : FiniteDimensional ℝ (RealSpace N) :=
    Module.Finite.of_basis ((Module.Free.chooseBasis ℤ N).baseChange ℝ)
  have hw : ∃ w, toReal N w ∈ σ ∧ toReal N w ≠ 0 := by
    obtain ⟨r,f,e⟩ := hs.1
    rw [e] at hx ⊢
    by_contra! h'
    obtain ⟨a,_,eq⟩ := hx
    apply hx0
    rw [eq]
    exact Finset.sum_eq_zero fun i _ => by
      rw [h' (f i) (combMem (toReal N ∘ f) i),smul_zero]
  obtain ⟨w,hw,hw0⟩ := hw
  obtain ⟨d,v,n,hpos,eq,hnv⟩ := normalize_lattice hl
    (show w ≠ 0 from fun e => hw0 (by rw [e,map_zero]))
  have hp : Primitive v := by
    refine ⟨fun e => by rw [e,map_zero] at hnv; contradiction,fun l u e => ?_⟩
    rw [e,map_nsmul,nsmul_eq_mul] at hnv
    have hdvd : (l : ℤ) ∣ 1 := ⟨n u,hnv.symm⟩
    exact Nat.eq_one_of_dvd_one (by exact_mod_cast hdvd)
  have hc := (genPrimal hs.1).closed
  rw [eq,map_nsmul,← Nat.cast_smul_eq_nsmul ℝ] at hw hw0
  have hv0 : toReal N v ≠ 0 := fun e => hw0 (by rw [e,smul_zero])
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hv : toReal N v ∈ σ := by
    simpa [inv_smul_smul₀ hd0] using hc.scale (inv_nonneg.mpr (Nat.cast_nonneg d)) hw
  have sp : Submodule.span ℝ {toReal N v} = Submodule.span ℝ σ :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.singleton_subset_iff.mpr hv))
      ((finrank_span_singleton hv0).trans hd)
  refine ⟨v,hp,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact hc.scale ht hv
  · intro y hy
    have hys : y ∈ Submodule.span ℝ {toReal N v} := by rw [sp]; exact Submodule.subset_span hy
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hys
    refine ⟨t,?_,rfl⟩
    by_contra! ht'
    exact hv0 (hs.2 _ hv (by
      simpa [neg_smul,inv_smul_smul₀ ht'.ne] using
        hc.scale (neg_nonneg.mpr (inv_nonpos.mpr ht'.le)) hy))

lemma boundary_covered (A : Model k Δ) (x : BoundaryPrime A) :
    ∃ v : FanRay Δ, x.val ∈ Set.range (A.j _ v.property.2) := by
  obtain ⟨σ,hs,⟨z,hz⟩,hm⟩ := minimalChart A x.val
  have hn : σ ≠ {0} := by
    rintro rfl
    exact boundary_not_zero A x ⟨z,hz⟩
  have h : MinimalAt A (A.j _ hs z) σ := by rw [hz]; exact hm
  have he : coheight (A.j _ hs z) = 1 := by rw [hz]; exact x.property.1
  obtain ⟨v,hv,rfl⟩ := cone_ray A.fan.1 (A.fan.2.1.2.1 _ hs) hn
    (fun _ => no_intermediate_face A hs z he h)
  exact ⟨⟨v,hv,hs⟩,z,hz⟩

theorem boundary : ToricWeilSpec.boundary.{u} := by
  intro k _ N _ Δ A
  choose f hf ho using ray_exists A
  have hi : Function.Injective f := by
    intro v w e
    apply Subtype.ext
    apply primitive_ray_injective A.fan.1 v.property.1 w.property.1
    apply Set.Subset.antisymm
    · apply ray_minimal A (f v) v (hf v) _ w.property.2
      rw [e]
      exact hf w
    · apply ray_minimal A (f w) w (hf w) _ v.property.2
      rw [← e]
      exact hf v
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨v,hv⟩ := boundary_covered A x
    exact ⟨v,ray_unique A v _ _ (hf v) hv⟩
  refine ⟨finite_rays A.fan,Equiv.ofBijective f ⟨hi,hs⟩,?_,ho⟩
  intro v σ h
  refine ⟨ray_minimal A (f v) v (hf v) _ h,fun i => ?_⟩
  obtain ⟨z,hz⟩ := hf v
  refine ⟨faceMap k i z,?_⟩
  rw [← Scheme.Hom.comp_apply,A.restrict _ h _ v.property.2]
  exact hz

theorem classes : ToricWeilSpec.classes.{u} := classes_of_boundary boundary

end GeoVolumeTwo.ToricWeil
