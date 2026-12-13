import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaHensel
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.QuasiFinite.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Polynomial
universe u
noncomputable section
namespace GeoVolumeTwo.EtaHensel
variable {R A B : Type u} [CommRing R] [HenselianLocalRing R] [CommRing A] [CommRing B]

/-- Lift the distinguished coordinate after specializing the coefficient ring to R. -/
lemma standardLift [Algebra A R] [Algebra A B] [Algebra.IsStandardEtale A B]
    (p : B →ₐ[A] ResidueField R) :
    ∃ s : B →ₐ[A] R, ∀ b, residue R (s b) = p b := by
  let P := Classical.choice (inferInstance : Nonempty (StandardEtalePresentation A B))
  have hp := P.hasMap.map p
  let r : R →ₐ[A] ResidueField R := IsScalarTower.toAlgHom A R _
  have he (f : A[X]) : aeval (p P.x) (f.map (algebraMap A R)) = aeval (p P.x) f := by
    rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq, aeval_def]
  have H := (HenselianLocalRing.TFAE R).out 1 2
  obtain ⟨x,hx,hred⟩ := H.mp inferInstance
    _ (P.monic_f.map (algebraMap A R)) (p P.x) (by rw [he]; exact hp.1)
      (by rw [derivative_map, he]; exact (hp.isUnit_derivative_f _).ne_zero)
  have hm : P.P.HasMap x := by
    constructor
    · rw [aeval_def, eval₂_eq_eval_map]; exact hx
    · apply (residue_ne_zero_iff_isUnit _).mp
      change r _ ≠ 0
      change (r.comp (aeval x)) P.g ≠ 0
      rw [← aeval_algHom, show r x = _ from hred]
      exact hp.2.ne_zero
  let s := (P.lift x hm).comp P.equivRing.toAlgHom
  have h : r.comp s = p := by
    apply P.hom_ext
    simpa [s] using (show r x = p P.x from hred)
  exact ⟨s, DFunLike.congr_fun h⟩

/-- Choose arbitrary lifts of the free coordinates of a smooth chart. -/
lemma smoothLift [Algebra R B] [Algebra.Smooth R B] (p : B →ₐ[R] ResidueField R) :
    ∃ s : B →ₐ[R] R, ∀ b, residue R (s b) = p b := by
  have := RingHom.ker_isPrime p.toRingHom
  obtain ⟨f,hf,n,inst,ht,he⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial
    (R := R) (p := RingHom.ker p.toRingHom)
  let L := Localization.Away f
  let C := MvPolynomial (Fin n) R
  let q : L →ₐ[R] ResidueField R := IsLocalization.Away.liftAlgHom f
    (f := p) (isUnit_iff_ne_zero.mpr hf)
  let g : C →ₐ[R] ResidueField R := q.comp (IsScalarTower.toAlgHom R C L)
  choose x hx using fun i => residue_surjective (g (MvPolynomial.X i))
  let a : C →ₐ[R] R := MvPolynomial.aeval x
  have ha : (Algebra.ofId R (ResidueField R)).comp a = g := by
    ext i
    simp only [AlgHom.comp_apply, a, MvPolynomial.aeval_X]
    exact hx i
  let : Algebra C R := a.toRingHom.toAlgebra
  let q' : L →ₐ[C] ResidueField R := { q.toRingHom with
    commutes' := fun c => (DFunLike.congr_fun ha c).symm }
  obtain ⟨s,hs⟩ := standardLift q'
  have : IsScalarTower R C R := IsScalarTower.of_algebraMap_eq fun r => (a.commutes r).symm
  refine ⟨(s.restrictScalars R).comp (IsScalarTower.toAlgHom R B L), fun b => ?_⟩
  refine (hs (algebraMap B L b)).trans ?_
  change q (algebraMap B L b) = p b
  simp [q, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]

variable {X : Scheme.{u}}

lemma rangeLocal {S : CommRingCat.{u}} [IsLocalRing S] (p : Spec S ⟶ X)
    {U : X.Opens} (h : p (closedPoint S) ∈ U) : Set.range p ⊆ U := by
  rintro _ ⟨x,rfl⟩
  change x ∈ p ⁻¹ᵁ U
  rw [Scheme.preimage_eq_top_of_closedPoint_mem p h]
  trivial

set_option backward.isDefEq.respectTransparency false in
theorem smoothSection : Specs.GeoVolumeTwo.EtaHensel.smoothSection.{u} := by
  rintro R _ _ X f p hp ⟨U,hu,hs⟩
  obtain ⟨V,hV,hv,hvu⟩ := exists_isAffineOpen_mem_and_subset hu
  let j := hV.fromSpec
  have hj : Set.range j ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι, show Set.range j = _ from hV.range_fromSpec]
    exact hvu
  let i := IsOpenImmersion.lift U.ι j hj
  have hi : i ≫ U.ι = j := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (i ≫ U.ι) := by rw [hi]; infer_instance
  have := IsOpenImmersion.of_comp i U.ι
  obtain ⟨a,ha⟩ := Spec.map_surjective (j ≫ f)
  have hsm : Smooth (Spec.map a) := by
    rw [ha, ← hi, Category.assoc]
    infer_instance
  let : Algebra R Γ(X,V) := a.hom.toAlgebra
  have : Algebra.Smooth R Γ(X,V) := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hsm)
  have hpr : Set.range p ⊆ Set.range j := by
    rw [show Set.range j = _ from hV.range_fromSpec]
    exact rangeLocal p hv
  obtain ⟨b,hb⟩ := Spec.map_surjective (IsOpenImmersion.lift j p hpr)
  have hbj : Spec.map b ≫ j = p := by rw [hb, IsOpenImmersion.lift_fac]
  have hab : a ≫ b = CommRingCat.ofHom (residue R) := by
    apply Spec.map_injective
    rw [Spec.map_comp,ha,← Category.assoc,hbj,hp]
  let q : Γ(X,V) →ₐ[R] ResidueField R := { b.hom with
    commutes' := fun r => congr($(hab) r) }
  obtain ⟨s,hs⟩ := smoothLift q
  let c := CommRingCat.ofHom s.toRingHom
  have hac : a ≫ c = 𝟙 _ := CommRingCat.hom_ext (RingHom.ext s.commutes)
  have hcb : c ≫ CommRingCat.ofHom (residue R) = b :=
    CommRingCat.hom_ext (RingHom.ext hs)
  refine ⟨Spec.map c ≫ j, ?_, ?_⟩
  · rw [Category.assoc,← ha,← Spec.map_comp,hac,Spec.map_id]
  · rw [← Category.assoc,← Spec.map_comp,hcb,hbj]

theorem etaleSection : Specs.GeoVolumeTwo.EtaHensel.etaleSection.{u} := by
  intro R _ _ X f _ p hp
  obtain ⟨s,hs,hr⟩ := smoothSection R f p hp ⟨⊤, trivial, by infer_instance⟩
  refine ⟨s,⟨hs,hr⟩,?_⟩
  rintro t ⟨ht,ht'⟩
  let l := pullback.lift t s (ht.trans hs.symm)
  let d := pullback.diagonal f
  have e : Spec.map (CommRingCat.ofHom (residue R)) ≫ l = p ≫ d := by
    apply pullback.hom_ext <;> simp [l,d,hr,ht']
  have h : l (closedPoint R) ∈ d.opensRange := by
    refine ⟨p (closedPoint (ResidueField R)), ?_⟩
    change (p ≫ d) _ = _
    rw [← e]
    exact congrArg l (comap_closedPoint (residue R))
  let m := IsOpenImmersion.lift d l (rangeLocal l h)
  have hm : m ≫ d = l := IsOpenImmersion.lift_fac _ _ _
  calc
    t = l ≫ pullback.fst f f := (pullback.lift_fst _ _ _).symm
    _ = l ≫ pullback.snd f f := by rw [← hm]; simp [d]
    _ = s := pullback.lift_snd _ _ _

open UniversalCoprimeFactorizationRing in
/-- Apply smooth lifting to the étale algebra representing coprime factorizations. -/
lemma liftFactors (f : R[X]) (hf : f.Monic) (g h : (ResidueField R)[X])
    (hg : g.Monic) (hh : h.Monic) (hgh : g * h = f.map (residue R)) (hc : IsCoprime g h) :
    ∃ G H : R[X], G * H = f ∧ IsCoprime G H ∧ G.map (residue R) = g ∧ H.map (residue R) = h := by
  have hn : f.natDegree = g.natDegree + h.natDegree := by
    rw [← hf.natDegree_map (residue R), ← hgh, natDegree_mul hg.ne_zero hh.ne_zero]
  let F := MonicDegreeEq.mk f hf rfl
  let e := homEquiv (ResidueField R) _ _ hn F
  let y : { q : MonicDegreeEq (ResidueField R) g.natDegree ×
      MonicDegreeEq (ResidueField R) h.natDegree //
      q.1.1 * q.2.1 = F.1.map (algebraMap R (ResidueField R)) ∧ IsCoprime q.1.1 q.2.1 } :=
    ⟨⟨.mk g hg rfl,.mk h hh rfl⟩,hgh,hc⟩
  obtain ⟨s,hs⟩ := smoothLift (e.symm y)
  let r := Algebra.ofId R (ResidueField R)
  have hr : r.comp s = e.symm y := AlgHom.ext hs
  have h₁ := homEquiv_comp_fst R _ _ hn F s r
  have h₂ := homEquiv_comp_snd R _ _ hn F s r
  rw [hr, e.apply_symm_apply] at h₁ h₂
  let z := homEquiv R _ _ hn F s
  refine ⟨z.1.1.1,z.1.2.1,?_,z.2.2,congrArg Subtype.val h₁.symm,congrArg Subtype.val h₂.symm⟩
  exact z.2.1.trans Polynomial.map_id


section finite
variable (R) [Algebra R B] [Module.Finite R B]
include R

lemma overMax (m : Ideal B) [m.IsMaximal] : maximalIdeal R = m.under R :=
  (eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal m)).symm

/-- Split X times an annihilator of x at the full power of X in its reduction.
The Bézout projector then vanishes at precisely the maximal ideals containing x. -/
lemma supportIdem (x : B) :
    ∃ e : B, IsIdempotentElem e ∧ ∀ m : Ideal B, m.IsMaximal → (e ∈ m ↔ x ∈ m) := by
  obtain ⟨f,hf,hx⟩ := Algebra.IsIntegral.isIntegral (R := R) x
  obtain ⟨h,he,hd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _
    (hf.map (residue R)).ne_zero 0
  simp only [map_zero, sub_zero] at he hd
  let n := rootMultiplicity 0 (f.map (residue R))
  have hh := (monic_X_pow n).of_mul_monic_left (he ▸ hf.map (residue R) :
    ((Polynomial.X : (ResidueField R)[X]) ^ n * h).Monic)
  obtain ⟨G,H,hGH,⟨a,b,hab⟩,hG,-⟩ := liftFactors (Polynomial.X * f) (monic_X.mul hf)
    _ h (monic_X_pow (n+1)) hh (by rw [Polynomial.map_mul,map_X,he,pow_succ',mul_assoc])
    (prime_X.coprime_iff_not_dvd.mpr hd).pow_left
  let v := aeval x G
  let e := aeval x a * v
  have hv : v * aeval x H = 0 := by
    unfold v
    rw [← map_mul,hGH,map_mul,aeval_def,aeval_def,hx,mul_zero]
  have hev : e * v = v := by
    have h1 : e + aeval x b * aeval x H = 1 := by
      simpa only [map_add,map_mul,map_one] using congrArg (aeval x) hab
    calc
      _ = (e + aeval x b * aeval x H) * v - aeval x b * (v * aeval x H) := by ring
      _ = v := by rw [h1,hv]; ring
  refine ⟨e, show e * (aeval x a * v) = _ by rw [mul_left_comm,hev], ?_⟩
  intro m hm
  have heq : e ∈ m ↔ v ∈ m :=
    ⟨fun h => hev ▸ m.mul_mem_right v h, fun h => m.mul_mem_left _ h⟩
  let q := Ideal.Quotient.mk m
  let r : ResidueField R →+* B ⧸ m := Ideal.quotientMap m (algebraMap R B) (overMax R m).le
  have hq : q v = q x ^ (n+1) := by
    change q (G.eval₂ (algebraMap R B) x) = _
    rw [hom_eval₂, show q.comp (algebraMap R B) = r.comp (residue R) from rfl,
      ← eval₂_map,hG,eval₂_pow,eval₂_X]
  rw [heq,← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.eq_zero_iff_mem (I := m) (a := x)]
  change q v = 0 ↔ q x = 0
  rw [hq,pow_eq_zero_iff (Nat.succ_ne_zero _)]
end finite

lemma unitOfAvoid {x : B} (h : ∀ m : Ideal B, m.IsMaximal → x ∉ m) : IsUnit x := by
  by_contra hn
  obtain ⟨m,hm,hx⟩ := exists_max_ideal_of_mem_nonunits hn
  exact h m hm hx

lemma idemExt {x y : B} (hx : IsIdempotentElem x) (hy : IsIdempotentElem y)
    (h : ∀ m : Ideal B, m.IsMaximal → (x ∈ m ↔ y ∈ m)) : x = y := by
  change x*x=x at hx
  change y*y=y at hy
  have hu : IsUnit (x+y-1) := by
    apply unitOfAvoid
    intro m hm ha
    have hb : x ∈ m := by
      have ht : x*y ∈ m := by
        have : (x+y-1)*x = x*y := by linear_combination hx
        exact this ▸ m.mul_mem_right x ha
      exact (hm.isPrime.mem_or_mem ht).elim id (h m hm).mpr
    exact hm.ne_top (m.eq_top_iff_one.mpr (by
      simpa using m.sub_mem (m.add_mem hb ((h m hm).mp hb)) ha))
  apply hu.mul_left_cancel
  linear_combination hx - hy

theorem idempotents : Specs.GeoVolumeTwo.EtaHensel.idempotents.{u} := by
  intro R _ _ B _ _ _ I e he
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective e
  obtain ⟨b,hb,h⟩ := supportIdem R x
  refine ⟨b,⟨hb,idemExt (hb.map _) he ?_⟩,?_⟩
  · intro m hm
    exact h (m.comap (Ideal.Quotient.mk I))
      (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
  rintro y ⟨hy,hq⟩
  apply idemExt hy hb
  intro m hm
  have hi : I ≤ m := Ideal.map_le_iff_le_comap.mpr (overMax R m).le
  rw [h m hm, ← Ideal.mem_quotient_iff_mem hi,hq,Ideal.mem_quotient_iff_mem hi]

lemma idemUnit {x : B} (hx : IsIdempotentElem x) (hu : IsUnit x) : x = 1 :=
  hu.mul_left_cancel (by rw [mul_one]; exact hx)

lemma idemLocal {x : B} [IsLocalRing B] (hx : IsIdempotentElem x) (hu : ¬IsUnit x) :
    x = 0 := by
  apply ((isUnit_or_isUnit_one_sub_self x).resolve_left hu).mul_left_cancel
  rw [sub_mul,one_mul,show x*x=x from hx,sub_self,mul_zero]

section finite
variable (R) [Algebra R B] [Module.Finite R B]
include R

/-- Replace the denominator by a unit that agrees with it on its idempotent summand. -/
lemma localizationSurj (m : Ideal B) [m.IsMaximal] :
    Function.Surjective (algebraMap B (Localization.AtPrime m)) := by
  let q := algebraMap B (Localization.AtPrime m)
  intro z
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalization.surj m.primeCompl z
  obtain ⟨e,he,h⟩ := supportIdem R (s : B)
  have hq : q e = 1 := idemUnit (he.map q)
    ((IsLocalization.AtPrime.isUnit_to_map_iff _ m e).mpr (mt (h m inferInstance).mp s.2))
  have hu : IsUnit ((s : B)*e+(1-e)) := by
    apply unitOfAvoid
    intro n hn hn'
    by_cases hen : e ∈ n
    · have := n.sub_mem hn' (n.mul_mem_left (s : B) hen)
      exact hn.ne_top (n.eq_top_iff_one.mpr (by simpa using n.add_mem this hen))
    · have ht : (1-e)*e ∈ n := by rw [sub_mul,one_mul,show e*e=e from he,sub_self]; exact n.zero_mem
      have ht' := (hn.isPrime.mem_or_mem ht).resolve_right hen
      have : (s : B)*e ∈ n := by simpa using n.sub_mem hn' ht'
      exact hen ((h n hn).mpr ((hn.isPrime.mem_or_mem this).resolve_right hen))
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  have hqb : q s * q b = 1 := by simpa [hq] using congrArg q hb
  refine ⟨a*b,?_⟩
  change z * q s = q a at hs
  change q (a*b) = z
  rw [map_mul,← hs,mul_assoc,hqb,mul_one]

lemma finiteMax : Finite (MaximalSpectrum B) := by
  let T := (maximalIdeal R).primesOver B
  have : Finite T := (Algebra.QuasiFinite.finite_primesOver (S := B) (maximalIdeal R)).to_subtype
  exact Finite.of_injective (fun m : MaximalSpectrum B =>
    (⟨m.asIdeal,inferInstance,⟨overMax R m.asIdeal⟩⟩ : T))
    (fun _ _ h => MaximalSpectrum.ext (congrArg Subtype.val h))

lemma productSurj : Function.Surjective (MaximalSpectrum.toPiLocalization B) := by
  classical
  have := finiteMax (B := B) R
  let := Fintype.ofFinite (MaximalSpectrum B)
  intro z
  choose a ha using fun m : MaximalSpectrum B => localizationSurj R m.asIdeal (z m)
  have sep (m : MaximalSpectrum B) : ∃ e : B, ∀ n : MaximalSpectrum B,
      algebraMap B (Localization.AtPrime n.asIdeal) e = if m = n then 1 else 0 := by
    obtain ⟨x,hx⟩ := Ideal.exists_forall_sub_mem_ideal (I := MaximalSpectrum.asIdeal)
      (fun i j hij => Ideal.isCoprime_of_isMaximal (mt MaximalSpectrum.ext hij))
      (fun n => if m = n then 1 else 0)
    obtain ⟨e,he,h⟩ := supportIdem R x
    refine ⟨e, fun n => ?_⟩
    specialize hx n
    split_ifs at hx ⊢ with hmn
    · apply idemUnit (he.map _)
      rw [IsLocalization.AtPrime.isUnit_to_map_iff _ n.asIdeal]
      intro hen
      have := n.asIdeal.sub_mem ((h _ inferInstance).mp hen) hx
      exact n.isMaximal.ne_top (n.asIdeal.eq_top_iff_one.mpr (by simpa using this))
    · apply idemLocal (he.map _)
      rw [IsLocalization.AtPrime.isUnit_to_map_iff _ n.asIdeal]
      exact fun he' => he' ((h _ inferInstance).mpr (by simpa using hx))
  choose e he using sep
  refine ⟨∑ m, e m * a m, funext fun n => ?_⟩
  rw [MaximalSpectrum.toPiLocalization_apply_apply,map_sum]
  simp [he,ha]
end finite

section simple
variable [IsLocalRing A] [IsLocalRing B] [Algebra A B] [Module.Finite A B]

lemma finiteLocalHom : IsLocalHom (algebraMap A B) := by
  apply ((local_hom_TFAE (algebraMap A B)).out 1 5 rfl rfl).mpr
  exact eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (maximalIdeal B))

omit [Module.Finite A B] in
lemma simpleCongruence (f : A[X]) (a : A) (ha : f.eval a ∈ maximalIdeal A)
    (hd : IsUnit (f.derivative.eval a)) (x : B) (hx : aeval x f = 0)
    (hc : x - algebraMap A B a ∈ maximalIdeal B) :
    x - algebraMap A B a ∈ (maximalIdeal A).map (algebraMap A B) := by
  let r := algebraMap A B
  let y := x - r a
  obtain ⟨c,h⟩ := exists_mul_sq_add_linear_part_eq_eval_add (f.map r) (r a) y
  rw [show r a + y = x by unfold y; abel, derivative_map,eval_map,eval₂_at_apply,
    eval_map,eval₂_at_apply,eval_map,show f.eval₂ r x = 0 from hx] at h
  have hu : IsUnit (c*y + r (f.derivative.eval a)) := by
    rw [← notMem_maximalIdeal]
    intro ht
    exact (notMem_maximalIdeal.mpr (hd.map r)) (by
      simpa [y,r] using (maximalIdeal B).sub_mem ht ((maximalIdeal B).mul_mem_left c hc))
  obtain ⟨b,hb⟩ := hu.exists_left_inv
  have he : y = b * (-r (f.eval a)) := by
    calc
      y = b * (c*y + r (f.derivative.eval a)) * y := by rw [hb,one_mul]
      _ = _ := by linear_combination b * h
  change y ∈ _
  rw [he]
  exact Ideal.mul_mem_left _ _ (neg_mem (Ideal.mem_map_of_mem r ha))

/-- Nakayama gives surjectivity from generation by a scalar modulo the maximal ideal.
Faithful flatness reflects the root equation. -/
lemma descendSimple [Module.Flat A B] (f : A[X]) (a : A) (ha : f.eval a ∈ maximalIdeal A)
    (hd : IsUnit (f.derivative.eval a)) (x : B) (hx : aeval x f = 0)
    (hc : x - algebraMap A B a ∈ maximalIdeal B)
    (hg : Function.Surjective (aeval (R := A) x)) :
    ∃ b : A, f.IsRoot b ∧ b - a ∈ maximalIdeal A := by
  have := finiteLocalHom (A := A) (B := B)
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := A) (B := B)
  have hs : Function.Surjective (algebraMap A B) := by
    change Function.Surjective (Algebra.linearMap A B)
    rw [← LinearMap.range_eq_top, ← top_le_iff]
    apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top (maximalIdeal_le_jacobson _)
    rw [Ideal.smul_top_eq_map]
    let I := (maximalIdeal A).map (algebraMap A B)
    let q := Ideal.Quotient.mk I
    have he : q x = q (algebraMap A B a) := Ideal.Quotient.eq.mpr (simpleCongruence f a ha hd x hx hc)
    rintro z -
    obtain ⟨g,rfl⟩ := hg z
    refine Submodule.mem_sup.mpr ⟨algebraMap A B (g.eval a),⟨_,rfl⟩,
      aeval x g - algebraMap A B (g.eval a),?_,by abel⟩
    change _ ∈ I
    apply Ideal.Quotient.eq.mp
    change q (g.eval₂ (algebraMap A B) x) = q _
    rw [hom_eval₂,he,← hom_eval₂,eval₂_at_apply]
  obtain ⟨b,rfl⟩ := hs x
  refine ⟨b,?_,?_⟩
  · rw [aeval_def,eval₂_at_apply] at hx
    exact FaithfulSMul.algebraMap_injective A B (hx.trans (map_zero _).symm)
  · rw [← map_sub] at hc
    exact (mem_maximalIdeal _).mpr fun h => hc (h.map (algebraMap A B))
end simple

/-- Localize the monic root algebra at the specified residue point. This localization
is finite by surjectivity and flat by transitivity. -/
lemma finiteHenselian (R : Type u) [CommRing R] [HenselianLocalRing R]
    (A : Type u) [CommRing A] [IsLocalRing A] [Algebra R A] [Module.Finite R A] :
    HenselianLocalRing A := by
  constructor
  intro f hf a ha hd
  have h0 : f.eval₂ (residue A) (residue A a) = 0 := by
    rw [eval₂_at_apply,residue_eq_zero_iff]; exact ha
  let p := AdjoinRoot.lift (residue A) (residue A a) h0
  have hp : Function.Surjective p := by
    intro z
    obtain ⟨b,rfl⟩ := residue_surjective z
    exact ⟨AdjoinRoot.of f b,AdjoinRoot.lift_of h0⟩
  let m := RingHom.ker p
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective p hp
  let D := Localization.AtPrime m
  let q := algebraMap (AdjoinRoot f) D
  have := hf.finite_adjoinRoot
  have := hf.free_adjoinRoot
  have : Module.Finite R (AdjoinRoot f) := Module.Finite.trans A _
  have hq : Function.Surjective q := localizationSurj R m
  have : Module.Finite (AdjoinRoot f) D :=
    Module.Finite.of_surjective (Algebra.linearMap _ _) hq
  have : Module.Finite A D := Module.Finite.trans (AdjoinRoot f) D
  have : Module.Flat A D := Module.Flat.trans A (AdjoinRoot f) D
  let x := q (AdjoinRoot.root f)
  have hEval (g : A[X]) : aeval x g = q (AdjoinRoot.mk f g) := by
    rw [← AdjoinRoot.aeval_eq,aeval_def,aeval_def,hom_eval₂,← IsScalarTower.algebraMap_eq]
  apply descendSimple f a ha hd x
  · rw [hEval,AdjoinRoot.mk_self,map_zero]
  · rw [IsScalarTower.algebraMap_apply A (AdjoinRoot f) D]
    change q _ - q _ ∈ _
    rw [← map_sub]
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff D m _).mpr
    change p (AdjoinRoot.root f - AdjoinRoot.of f a) = 0
    rw [map_sub,AdjoinRoot.lift_root,AdjoinRoot.lift_of,sub_self]
  · intro z
    obtain ⟨b,rfl⟩ := hq z
    obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective b
    exact ⟨g,hEval g⟩

theorem decomposition : Specs.GeoVolumeTwo.EtaHensel.decomposition.{u} := by
  intro R _ _ B _ _ _
  refine ⟨finiteMax R,⟨MaximalSpectrum.toPiLocalization_injective B,productSurj R⟩,?_⟩
  intro m
  let D := Localization.AtPrime m.asIdeal
  have : Module.Finite B D :=
    Module.Finite.of_surjective (Algebra.linearMap B D) (localizationSurj R m.asIdeal)
  have : Module.Finite R D := Module.Finite.trans B D
  refine ⟨finiteHenselian R D,?_⟩
  intro h
  have := finiteLocalHom (A := R) (B := D)
  exact Algebra.IsAlgebraic.isSepClosed (F := ResidueField R) (E := ResidueField D)

end GeoVolumeTwo.EtaHensel
