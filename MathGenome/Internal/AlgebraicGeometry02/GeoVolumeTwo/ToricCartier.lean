import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricCartier
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ToricWeil

noncomputable section
open AlgebraicGeometry CategoryTheory Order SchemeFoundations.DivisorSpecs
open SchemeFoundations.CartierAndWeilDivisors (exists_equation)
open private equationClass_eq_of_ord_eq exists_stalkUnit_of_ord_zero ord_one
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
open private supportInChart from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TOR01
universe u
namespace GeoVolumeTwo.ToricCartier
open Toric ToricWeil
attribute [local instance] Model.integral Model.locNoeth Model.openT Atlas.immersion
variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
  {Δ Θ : Set (Set (RealSpace N))} {A : Model k Δ} {p : FanRay Δ ≃ BoundaryPrime A}
  {D : (FanRay Δ → ℤ) →+ WeilDiv A.X.left}
  {w : CartierDiv A.X.left →+ WeilDiv A.X.left}
  {a : FanRay Δ → ℤ} {σ : Set (RealSpace N)}

lemma normal (A : Model k Δ) : A.X.left.IsNormal := fun x => ⟨inferInstance,A.normal x⟩

lemma outside (hd : BoundaryMap A p D) (a) {x : A.X.left}
    (hx : coheight x = 1) (h : x ∉ Set.range A.embedding.left) :
    ∃ v, (p v).val = x ∧ weilCoefficient (D a) x = a v := by
  obtain ⟨v,hv⟩ := p.surjective ⟨x,hx,h⟩
  have he : (p v).val = x := congrArg Subtype.val hv
  exact ⟨v,he,he ▸ (hd a).1 v⟩

theorem sections : ToricCartierSpec.sections.{u} := by
  intro k _ N _ Δ A p ho D hd w hw C a he b
  let := openNonempty A
  rw [Divisors.sectionCriterion _ (normal A) w hw,he]
  constructor
  · rintro (rfl|h)
    · exact ⟨0,map_zero _,by simp⟩
    by_cases hb : b = 0
    · exact ⟨0,(map_zero _).trans hb.symm,by simp⟩
    obtain ⟨f,rfl⟩ := regular A hb fun x hx ht => by
      simpa only [vanishes hd _ hx,add_zero] using h ⟨x,trivial⟩ ht
    refine ⟨f,rfl,fun m hm v => ?_⟩
    have l := h ⟨(p v).val,trivial⟩ (p v).property.1
    change 0 ≤ _ + weilCoefficient (D a) (p v).val at l
    rw [(hd a).1] at l
    exact (neg_le_iff_add_nonneg.mpr l).trans
      ((ho v f (fun e => hb (e ▸ map_zero _))).2 m hm)
  · rintro ⟨f,rfl,h⟩
    by_cases hf : f = 0
    · exact Or.inl (hf ▸ map_zero _)
    right
    intro x hx
    by_cases ht : x.val ∈ Set.range A.embedding.left
    · rw [vanishes hd _ ht,add_zero,germ_eq]
      exact (Divisors.order_nonnegative_iff (normal A) hx
        ((map_ne_zero_iff _ (germ_inj A)).mpr hf)).mpr
        ⟨_,A.X.left.algebraMap_germ_eq_germToFunctionField
          (show x.val ∈ torusOpen A by rw [torusOpen,Scheme.Hom.image_top_eq_opensRange]; exact ht) _⟩
    obtain ⟨v,hv,e⟩ := outside hd a hx ht
    rw [e,← hv]
    obtain ⟨m,hm,eq⟩ := (ho v f hf).1
    rw [← eq]
    exact neg_le_iff_add_nonneg.mp (h m hm v)

lemma orders (hc : RayCenters A p) (ho : RayOrders A p) (hd : BoundaryMap A p D)
    (hs : σ ∈ Δ) {m} (hm : MatchesRays a σ m) (x : chartU (A.j σ hs)) :
    Scheme.ord (laurentGerm A (chi k m)) x.val = weilCoefficient (D a) x.val := by
  rw [← character_divisor ho hd]
  by_cases h : x.val ∈ Set.range (fun v => (p v).val)
  · obtain ⟨v,e⟩ := h
    change (p v).val = x.val at e
    rw [← e,(hd _).1,(hd _).1]
    exact hm v ((hc v σ hs).mp (by rw [e]; obtain ⟨z,_,hz⟩ := x.property; exact ⟨z,hz⟩))
  rw [(hd _).2 _ h,(hd _).2 _ h]

section
variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

lemma glue (hn : X.IsNormal) {W : WeilDiv X} {w : CartierDiv X →+ WeilDiv X}
    (hw : ComputesWeil w)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ f : X.functionFieldˣ,
      ∀ y : U, Scheme.ord f.val y.val = weilCoefficient W y.val) :
    ∃ C, w C = W := by
  choose U hU f hf using h
  have he (x y : X) (hy : y ∈ U x) : equationClass y (f y) = equationClass y (f x) := by
    apply equationClass_eq_of_ord_eq hn (U := U y ⊓ U x) ⟨hU y,hy⟩
    exact fun z => (hf y ⟨_,z.2.1⟩).trans (hf x ⟨_,z.2.2⟩).symm
  let C : CartierDiv X := Additive.ofMul ⟨fun x => equationClass x.1 (f x.1),
    fun x => ⟨U x.1,hU x.1,homOfLE le_top,f x.1,fun y => he x.1 y.1 y.2⟩⟩
  refine ⟨C,Subtype.ext ?_⟩
  ext x
  exact (hw C (U x) (f x) (fun y => he x y.1 y.2) ⟨x,hU x⟩).trans (hf x ⟨x,hU x⟩)

lemma localEquation (hn : X.IsNormal) {w : CartierDiv X →+ WeilDiv X}
    (hw : ComputesWeil w) (C : CartierDiv X) (U : X.Opens) (f : X.functionFieldˣ)
    (h : ∀ y : U, Scheme.ord f.val y.val = weilCoefficient (w C) y.val) :
    HasEquation C U f := by
  intro x
  obtain ⟨V,hx,g,hg⟩ := exists_equation C x.val
  refine (hg ⟨_,hx⟩).trans (equationClass_eq_of_ord_eq hn (U := V ⊓ U) ⟨hx,x.property⟩ ?_)
  exact fun z => (hw C V g hg ⟨_,z.property.1⟩).symm.trans (h ⟨_,z.property.2⟩).symm
end

open SchemeFoundations.CartierAndWeilDivisors (principalWeil)
section
variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
/-- A single power clears both a local equation and its inverse on an affine chart. -/
lemma clear (hn : X.IsNormal) {U : X.Opens} [Nonempty U] (hu : IsAffineOpen U)
    (W : WeilDiv X) (f : X.functionFieldˣ) (s : Γ(X,U))
    (hs : X.germToFunctionField U s ≠ 0)
    (he : ∀ x : X.basicOpen s, Scheme.ord f.val x.val = weilCoefficient W x.val) :
    ∃ n : ℕ, ∀ x : U, coheight x.val = 1 →
      |weilCoefficient W x.val - Scheme.ord f.val x.val| ≤
        n * Scheme.ord (X.germToFunctionField U s) x.val := by
  let E := W - principalWeil X (Additive.ofMul f)
  let S := (U : Set X) ∩ Function.support (weilCoefficient E)
  have hS : S.Finite := E.val.locallyFiniteSupport.finite_inter_support_of_isCompact hu.isCompact
  obtain ⟨b,hb⟩ := (hS.image (fun x => |weilCoefficient E x|)).bddAbove
  refine ⟨b.toNat,fun x hx => ?_⟩
  have h0 := (Divisors.order_nonnegative_iff hn hx hs).mpr
    ⟨_,X.algebraMap_germ_eq_germToFunctionField x.property s⟩
  change |weilCoefficient E x.val| ≤ _
  by_cases hz : weilCoefficient E x.val = 0
  · rw [hz,abs_zero]; exact mul_nonneg (by positivity) h0
  have hp : 1 ≤ Scheme.ord (X.germToFunctionField U s) x.val := by
    by_contra! h
    obtain ⟨a,ha⟩ := exists_stalkUnit_of_ord_zero hn hx
      (f := Units.mk0 _ hs) (by change Scheme.ord (X.germToFunctionField U s) x.val = 0; omega)
    have eg : X.presheaf.germ U x.val x.property s = a.val :=
      IsFractionRing.injective _ X.functionField
        ((X.algebraMap_germ_eq_germToFunctionField x.property s).trans ha.symm)
    have hm := (X.mem_basicOpen s x.val x.property).mpr (eg.symm ▸ a.isUnit)
    exact hz (sub_eq_zero.mpr (he ⟨_,hm⟩).symm)
  have hb' : |weilCoefficient E x.val| ≤ b := hb ⟨x.val,⟨x.property,hz⟩,rfl⟩
  exact hb'.trans (((show b ≤ (b.toNat : ℤ) by omega)).trans (le_mul_of_one_le_right (by positivity) hp))

lemma ord_pow (x : X) (s : X.functionField) (hs : s ≠ 0) (n : ℕ) :
    Scheme.ord (s^n) x = n * Scheme.ord s x := by
  induction n with
  | zero => simp [ord_one]
  | succ n ih => rw [pow_succ,Scheme.ord_mul (pow_ne_zero _ hs) hs,ih,Nat.cast_succ,add_mul,one_mul]
end

lemma chartAffine (A : Model k Δ) (hs : σ ∈ Δ) : IsAffineOpen (chartU (A.j σ hs)) := by
  rw [chartU,Scheme.Hom.image_top_eq_opensRange]
  exact isAffineOpen_opensRange _

lemma torus_in (A : Model k Δ) (hs : σ ∈ Δ) {x : A.X.left}
    (hx : x ∈ Set.range A.embedding.left) : x ∈ chartU (A.j σ hs) := by
  rw [← A.onChart σ hs] at hx
  obtain ⟨z,rfl⟩ := hx
  exact ⟨_,trivial,rfl⟩

local instance chartNonempty (A : Model k Δ) (hs : σ ∈ Δ) :
    Nonempty (chartU (A.j σ hs)) := by
  obtain ⟨z⟩ := A.dense.nonempty
  exact ⟨⟨_,torus_in A hs ⟨z,rfl⟩⟩⟩

lemma chartGerm (A : Model k Δ) (hs : σ ∈ Δ) (s : chartRing k σ) :
    A.X.left.germToFunctionField (chartU (A.j σ hs)) (chartSec (A.j σ hs) s) =
      laurentGerm A (inclusion k (chartMonoid σ) s) := by
  let : Nonempty (chartU A.embedding.left) := openNonempty A
  have e := chart_compare (A.j σ hs) A.embedding.left
    (CommRingCat.ofHom (inclusion k (chartMonoid σ)).toRingHom) (A.onChart σ hs)
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) s

lemma chartOnto {R : CommRingCat.{u}} {X : Scheme.{u}} (j : Spec R ⟶ X)
    [IsOpenImmersion j] : Function.Surjective (chartSec j) :=
  ((Scheme.ΓSpecIso R).symm ≪≫ (j.appIso ⊤).symm).commRingCatIsoToRingEquiv.surjective

open AddMonoidAlgebra ToricOrbits
/-- Restriction to the distinguished orbit kills every character nontrivial on the cone. -/
lemma live (s : chartRing k σ) (h : starRing k (Set.Subset.refl σ) s ≠ 0) :
    ∃ m, (inclusion k (chartMonoid σ) s).coeff m ≠ 0 ∧ annihilates σ m := by
  classical
  by_contra! hn
  apply h
  rw [← s.sum_coeff_single,Finsupp.sum,map_sum]
  apply Finset.sum_eq_zero
  intro m hm
  apply starDead
  apply hn
  change (Finsupp.mapDomain (chartMonoid σ).subtype s.coeff) ((chartMonoid σ).subtype m) ≠ 0
  rw [Finsupp.mapDomain_apply_of_injective (show Function.Injective (chartMonoid σ).subtype
    from Subtype.val_injective)]
  exact Finsupp.mem_support_iff.mp hm

lemma factor {f g : Toric.Laurent k (Character N)} {t} (ht : (f*g).coeff t ≠ 0) :
    ∃ m n, f.coeff m ≠ 0 ∧ g.coeff n ≠ 0 ∧ m+n = t := by
  classical
  by_contra! hn
  apply ht
  rw [coeff_mul,Finsupp.sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun n hn' => ?_
  simp [hn m n (Finsupp.mem_support_iff.mp hm) (Finsupp.mem_support_iff.mp hn')]

lemma atOrbit (A : Model k Δ) (hs : σ ∈ Δ) (C : CartierDiv A.X.left) :
    ∃ (s : chartRing k σ) (f : A.X.left.functionFieldˣ),
      starRing k (Set.Subset.refl σ) s ≠ 0 ∧
      HasEquation C (A.X.left.basicOpen (chartSec (A.j σ hs) s)) f := by
  let i := Set.Subset.refl σ
  let j := A.j σ hs
  obtain ⟨z⟩ : Nonempty (PrimeSpectrum (chartRing k (ConeDual.proj σ '' σ))) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
  let x := PrimeSpectrum.comap (starRing k i).toRingHom z
  obtain ⟨V,hV,f,hf⟩ := exists_equation C (j x)
  obtain ⟨r,hr,hx⟩ := (chartAffine A hs).exists_basicOpen_le ⟨_,hV⟩ ⟨x,trivial,rfl⟩
  obtain ⟨s,rfl⟩ := chartOnto j r
  refine ⟨s,f,?_,fun y => hf ⟨_,hr y.property⟩⟩
  have hu := (A.X.left.mem_basicOpen _ (j x) (show j x ∈ chartU j from ⟨x,trivial,rfl⟩)).mp hx
  have ht := hu.map (j.stalkMap x).hom
  let R := CommRingCat.of (chartRing k σ)
  let L := (Spec.structureSheaf R).presheaf.stalk x
  have he : IsUnit (algebraMap R L s) := by
    change IsUnit (StructureSheaf.toStalk R x s)
    rw [← chart_stalk j x]
    exact ht
  have hm : s ∉ x.asIdeal := (IsLocalization.AtPrime.isUnit_to_map_iff L x.asIdeal s).mp he
  intro e
  exact hm (show starRing k i s ∈ z.asIdeal from e.symm ▸ z.asIdeal.zero_mem)

lemma bounds (hc : RayCenters A p) (ho : RayOrders A p) (hd : BoundaryMap A p D)
    (hs : σ ∈ Δ) (a : FanRay Δ → ℤ) {b : A.X.left.functionField} (hb : b ≠ 0)
    (h : ∀ x : chartU (A.j σ hs), coheight x.val = 1 →
      weilCoefficient (D a) x.val ≤ Scheme.ord b x.val) :
    ∃ f, laurentGerm A f = b ∧ ∀ m, f.coeff m ≠ 0 →
      ∀ v : FanRay Δ, ray v.val ⊆ σ → a v ≤ m v.val := by
  obtain ⟨f,rfl⟩ := regular A hb fun x hx ht =>
    (vanishes hd a hx) ▸ h ⟨x,torus_in A hs hx⟩ ht
  refine ⟨f,rfl,fun m hm v hv => ?_⟩
  obtain ⟨z,hz⟩ := (hc v σ hs).mpr hv
  have l := h ⟨_,z,trivial,hz⟩ (p v).property.1
  change weilCoefficient (D a) (p v).val ≤ _ at l
  rw [(hd a).1] at l
  exact l.trans ((ho v f (fun e => hb (e ▸ map_zero _))).2 m hm)

set_option maxHeartbeats 800000 in
lemma necessary (hc : RayCenters A p) (ho : RayOrders A p) (hd : BoundaryMap A p D)
    (hw : ComputesWeil w) {C} (he : w C = D a) (hs : σ ∈ Δ) :
    ∃ m, MatchesRays a σ m := by
  obtain ⟨s,f,hstar,hf⟩ := atOrbit A hs C
  let t := laurentGerm A (inclusion k (chartMonoid σ) s)
  have ht : t ≠ 0 := by
    exact (map_ne_zero_iff _ (germ_inj A)).mpr
      ((map_ne_zero_iff _ (Laurent.chart k _).1).mpr (fun e => hstar (e ▸ map_zero _)))
  obtain ⟨n,hn⟩ := clear (normal A) (chartAffine A hs) (D a) f (chartSec (A.j σ hs) s)
    (by rw [chartGerm];exact ht) (fun x => by rw [← he];exact (hw _ _ _ hf x).symm)
  rw [chartGerm A hs s] at hn
  -- The two Laurent polynomials represent sections of O(-D) and O(D).
  obtain ⟨g,hg,bg⟩ := bounds hc ho hd hs a (mul_ne_zero (pow_ne_zero n ht) f.ne_zero)
    (fun x hx => by
      rw [Scheme.ord_mul (pow_ne_zero n ht) f.ne_zero,ord_pow _ _ ht]
      have l := (abs_le.mp (hn x hx)).2
      exact sub_le_iff_le_add.mp l)
  obtain ⟨r,hr,br⟩ := bounds hc ho hd hs (-a) (mul_ne_zero (pow_ne_zero n ht) (f⁻¹).ne_zero)
    (fun x hx => by
      rw [Scheme.ord_mul (pow_ne_zero n ht) (f⁻¹).ne_zero,ord_pow _ _ ht,map_neg]
      change -weilCoefficient (D a) x.val ≤ _
      have l := (abs_le.mp (hn x hx)).1
      have e := Scheme.ord_mul (x := x.val) f.ne_zero (f⁻¹).ne_zero
      rw [← Units.val_mul,mul_inv_cancel,Units.val_one,ord_one] at e
      unfold t
      omega)
  have eq : inclusion k (chartMonoid σ) (s^n * s^n) = g*r := by
    apply germ_inj A
    rw [map_mul,map_pow,map_mul,map_pow,map_mul,hg,hr,mul_mul_mul_comm (t^n),
      ← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
  have fan := (ConeDual.starFan A.fan hs).1
  have mem : ConeDual.proj σ '' σ ∈ star Δ σ := ⟨σ,hs,ConeDual.selfFace σ,rfl⟩
  let := (TOR01.normal fan.1 (fan.2.1.2.1 _ mem) k).1
  -- A surviving term in their product forces equality in both sets of bounds.
  obtain ⟨u,hu,hu'⟩ := live (s^n * s^n) (by
    rw [map_mul,map_pow]
    exact mul_ne_zero (pow_ne_zero _ hstar) (pow_ne_zero _ hstar))
  rw [eq] at hu
  obtain ⟨m,l,hm,hl,rfl⟩ := factor hu
  refine ⟨m,fun v hv => ?_⟩
  have e := hu' _ (hv ⟨1,zero_le_one,(one_smul ℝ (toReal N v.val)).symm⟩)
  change pairing (extendCharacter N (m+l)) (toReal N v.val) = 0 at e
  rw [pairing_lattice] at e
  have e' : m v.val + l v.val = 0 := by exact_mod_cast e
  have h1 := bg m hm v hv
  have h2 : -a v ≤ l v.val := br l hl v hv
  omega

theorem criterion : ToricCartierSpec.criterion.{u} := by
  intro k _ N _ Δ A p hc ho D hd w hw a
  constructor
  · rintro ⟨C,he⟩ σ hs
    exact necessary hc ho hd hw he hs
  intro h
  apply glue (normal A) hw
  intro x
  obtain ⟨σ,hs,z,hz⟩ := A.covers x
  obtain ⟨m,hm⟩ := h σ hs
  exact ⟨chartU (A.j σ hs),⟨z,trivial,hz⟩,((chi_isUnit k m).map (laurentGerm A)).unit,
    orders hc ho hd hs hm⟩

lemma nonnegative (hc : RayCenters A p) (ho : RayOrders A p) (hd : BoundaryMap A p D)
    (hs : σ ∈ Δ) {m : Character N} (hm : MatchesRays (Δ := Δ) 0 σ m) :
    m ∈ chartMonoid σ := by
  obtain ⟨s,hs'⟩ := Divisors.regular_on_affine (normal A) (chartAffine A hs)
    ((chi_isUnit k m).map (laurentGerm A)).ne_zero (fun x _ => by
      rw [orders hc ho hd hs hm x,map_zero];exact le_rfl)
  obtain ⟨r,rfl⟩ := chartOnto (A.j σ hs) s
  rw [chartGerm] at hs'
  exact supportInChart _ r m (by rw [germ_inj A hs'];simp [chi])

lemma agree (hc : RayCenters A p) (ho : RayOrders A p) (hd : BoundaryMap A p D)
    {τ} (hs : σ ∈ Δ) (ht : τ ∈ Δ) {m n} (hm : MatchesRays a σ m)
    (hn : MatchesRays a τ n) {x} (hx : x ∈ σ) (hy : x ∈ τ) :
    extendCharacter N m x = extendCharacter N n x := by
  have hh := A.fan.2.1.2.2.1 σ hs _ (A.fan.2.1.2.2.2 σ hs τ ht).1
  have le {i j : Character N} (h : ∀ v : FanRay Δ, ray v.val ⊆ σ ∩ τ → i v.val = j v.val) :
      extendCharacter N j x ≤ extendCharacter N i x := by
    have hm' : MatchesRays (Δ := Δ) 0 (σ ∩ τ) (i-j) :=
      fun v hv => sub_eq_zero.mpr (h v hv)
    have e := nonnegative hc ho hd hh hm' x ⟨hx,hy⟩
    change 0 ≤ extendCharacter N (i-j) x at e
    rwa [map_sub,LinearMap.sub_apply,sub_nonneg] at e
  have e (v : FanRay Δ) (hv : ray v.val ⊆ σ ∩ τ) :=
    (hm v (hv.trans Set.inter_subset_left)).trans (hn v (hv.trans Set.inter_subset_right)).symm
  exact le_antisymm (le fun v hv => (e v hv).symm) (le e)

theorem frames : ToricCartierSpec.frames.{u} := by
  classical
  intro k _ N _ Δ A p hc ho D hd w hw C a he
  constructor
  · choose m hm using (criterion A p hc ho D hd w hw a).mp ⟨C,he⟩
    let ψ := fun x : RealSpace N => if h : x ∈ support Δ then
      extendCharacter N (m h.choose h.choose_spec.1) x else 0
    refine ⟨ψ,fun σ hs => ⟨m σ hs,hm σ hs,fun x hx => ?_⟩⟩
    have h : x ∈ support Δ := Set.mem_sUnion.mpr ⟨σ,hs,hx⟩
    unfold ψ
    rw [dite_eq_left h]
    exact agree hc ho hd h.choose_spec.1 hs (hm _ h.choose_spec.1) (hm σ hs) h.choose_spec.2 hx
  · intro σ hs m hm
    refine ⟨((chi_isUnit k m).map (laurentGerm A)).unit,rfl,?_⟩
    apply localEquation (normal A) hw
    rw [he]
    exact orders hc ho hd hs hm

open private functionFieldPullback_stalk from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors

lemma pullChart {R : CommRingCat.{u}} {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (g : X ⟶ Y) [IsDominant g] (j : Spec R ⟶ X) (i : Spec R ⟶ Y)
    [IsOpenImmersion j] [IsOpenImmersion i] [Nonempty (chartU j)] [Nonempty (chartU i)]
    (e : j ≫ g = i) (r : R) :
    functionFieldPullback g (Y.germToFunctionField (chartU i) (chartSec i r)) =
      X.germToFunctionField (chartU j) (chartSec j r) := by
  have le : chartU j ≤ g ⁻¹ᵁ chartU i := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x,trivial,congrArg (fun f : Spec R ⟶ Y => f x) e.symm⟩
  have h : chartSec i ≫ g.appLE (chartU i) (chartU j) le = chartSec j := by
    apply (cancel_mono (j.appIso ⊤).hom).mp
    have h1 : g.appLE (chartU i) (chartU j) le ≫ (j.appIso ⊤).hom = (i.appIso ⊤).hom := by
      rw [Scheme.Hom.appIso_hom',Scheme.Hom.appIso_hom',Scheme.Hom.appLE_comp_appLE]
      subst i
      rfl
    rw [Category.assoc,h1,chartSec,chartSec,Category.assoc,Category.assoc,
      Iso.inv_hom_id,Iso.inv_hom_id]
  obtain ⟨x,hx⟩ := Classical.arbitrary (chartU j)
  rw [← h,← Y.algebraMap_germ_eq_germToFunctionField (le hx),
    ← X.algebraMap_germ_eq_germToFunctionField hx,functionFieldPullback_stalk]
  congr 1
  exact (g.germ_stalkMap_apply _ x (le hx) (chartSec i r)).trans
    (X.presheaf.germ_res_apply (homOfLE le) x hx (g.app _ (chartSec i r))).symm

lemma onTorus {B : Model k Θ} {g : B.X.left ⟶ A.X.left}
    (hg : Induced B A (RingHom.id k) LinearMap.id g) :
    B.embedding.left ≫ g = A.embedding.left := by
  have e := hg.2.2.2.1
  change B.embedding.left ≫ g =
    ToricCharts.torusMap (RingHom.id k) LinearMap.id ≫ A.embedding.left at e
  rw [ToricCharts.torus_id,Category.id_comp] at e
  exact e

lemma dominant {B : Model k Θ} {g : B.X.left ⟶ A.X.left}
    (hg : Induced B A (RingHom.id k) LinearMap.id g) : IsDominant g := by
  have : IsDominant (B.embedding.left ≫ g) := by
    rw [onTorus hg]
    exact ⟨A.dense⟩
  exact IsDominant.of_comp B.embedding.left g

lemma pullLaurent {B : Model k Θ} {g : B.X.left ⟶ A.X.left} [IsDominant g]
    (hg : Induced B A (RingHom.id k) LinearMap.id g) (r : Toric.Laurent k (Character N)) :
    functionFieldPullback g (laurentGerm A r) = laurentGerm B r := by
  let := openNonempty A
  let := openNonempty B
  exact pullChart g B.embedding.left A.embedding.left (onTorus hg) r

theorem refinement : ToricCartierSpec.refinement.{u} := by
  intro k _ N _ Δ Θ A B p q hc ho hc' ho' D hd w hw C a he ψ hψ sub g _ hg w' hw' C' hp v
  obtain ⟨σ,hs,hv⟩ := sub.1 _ v.property.2
  obtain ⟨m,hm,em⟩ := hψ σ hs
  obtain ⟨f,hf,hC⟩ := (frames A p hc ho D hd w hw C a he).2 σ hs m hm
  obtain ⟨z,hz⟩ := (hc' v _ v.property.2).mpr (Set.Subset.refl _)
  have hmap : Set.MapsTo (realMap (LinearMap.id : N →ₗ[ℤ] N)) (ray v.val) σ := by
    rw [realMap,LinearMap.baseChange_id]
    exact fun _ h => hv h
  obtain ⟨r,_,er⟩ := hg.2.2.1 _ v.property.2 σ hs hmap
  have hx : (q v).val ∈ g ⁻¹ᵁ chartU (A.j σ hs) := by
    rw [← hz]
    exact ⟨_,trivial,congrArg (fun l : chartSpec k (ray v.val) ⟶ A.X.left => l z) er.symm⟩
  have h := hw' C' _ _ (hp _ _ hC) ⟨_,hx⟩
  change weilCoefficient (w' C') (q v).val = Scheme.ord (functionFieldPullback g f.val) (q v).val at h
  rw [hf,pullLaurent hg] at h
  have e := Laurent.orderUnique (ho' v (chi k m) (chi_isUnit k m).ne_zero) (chi_order v.val m)
  rw [h,e,em _ (hv ⟨1,zero_le_one,(one_smul ℝ _).symm⟩)]
  exact (pairing_lattice m v.val).symm

end GeoVolumeTwo.ToricCartier
