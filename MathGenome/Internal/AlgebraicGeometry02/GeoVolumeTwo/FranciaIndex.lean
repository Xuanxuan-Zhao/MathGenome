import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FranciaIndex
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SignQuotient
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.UFD
open GeoVolumeTwo.SignQuotient MvPolynomial Specs.GeoVolumeTwo.FranciaIndex
universe u
noncomputable section
namespace GeoVolumeTwo.FranciaIndex
variable {k : Type u} [Field k]

def norm (f : P k) : invRing k :=
  ⟨f * sign k f, show sign k _ = _ by simp [mul_comm]⟩

lemma norm_ne {f : P k} (hf : f ≠ 0) : norm f ≠ 0 := by
  have hs : sign k f ≠ 0 := fun e => hf (by simpa using congrArg (sign k) e)
  exact fun e => mul_ne_zero hf hs (congrArg Subtype.val e)

lemma height_min {R : Type u} [CommRing R] [IsDomain R] {I J : Ideal R}
    [I.IsPrime] [J.IsPrime] (hI : I ≠ ⊥) (hJ : J.height = 1) (h : I ≤ J) : I = J := by
  apply h.eq_or_lt.resolve_right
  intro hlt
  have H := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [hJ, ← zero_add (1 : ℕ∞)] at H
  exact hI (Ideal.height_eq_zero_iff_eq_bot.mp (bot_unique
    (WithTop.le_of_add_le_add_right (by exact ENat.one_ne_top) H)))

lemma lift_prime (p : DivPoint k) :
    ∃ f : P k, Prime f ∧ ∀ a : invRing k, a ∈ p.val.asIdeal ↔ f ∣ a.val := by
  have := finiteMap k
  let I := p.val.asIdeal
  have hn : I ≠ ⊥ := Ideal.ne_bot_of_height_eq_one p.property
  obtain ⟨Q,hQ,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := P k) I (by intro a ha; exact (show a = 0 from Subtype.ext ha) ▸ I.zero_mem)
  have hne : Q ≠ ⊥ := by
    intro eq
    apply hn
    apply bot_unique
    intro a ha
    rw [← e,eq] at ha
    exact Subtype.ext (show a.val = 0 from ha)
  obtain ⟨f,hf,hpr⟩ := hQ.exists_mem_prime_of_ne_bot hne
  let J : Ideal (P k) := Ideal.span {f}
  have : J.IsPrime := (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr
  have hmem (a : invRing k) : a ∈ J.under (invRing k) ↔ f ∣ a.val :=
    Ideal.mem_span_singleton
  have hj : J.under (invRing k) ≠ ⊥ :=
    fun eq => norm_ne hpr.ne_zero (show norm f ∈ (⊥ : Ideal (invRing k)) by
      rw [← eq]; exact (hmem _).mpr (dvd_mul_right _ _))
  have le : J.under (invRing k) ≤ I := by
    rw [← e]
    exact Ideal.comap_mono (Q.span_singleton_le_iff_mem.mpr hf)
  have he := height_min hj p.property le
  exact ⟨f,hpr,fun a => by rw [← he]; exact hmem a⟩

lemma dvd_down {a b : invRing k} (ha : a ≠ 0) (h : a.val ∣ b.val) : a ∣ b := by
  obtain ⟨c,hc⟩ := h
  have hn : a.val ≠ 0 := fun e => ha (Subtype.ext e)
  have he := fixed b
  rw [hc,map_mul,fixed] at he
  exact ⟨⟨c,show sign k c = c from mul_left_cancel₀ hn he⟩,Subtype.ext hc⟩

lemma local_unit (p : DivPoint k) {a : invRing k} (ha : a ∉ p.val.asIdeal) :
    IsUnit (algebraMap _ (Localization.AtPrime p.val.asIdeal) a) :=
  IsLocalization.map_units _ (⟨a,ha⟩ : p.val.asIdeal.primeCompl)

lemma prime_equation [CharZero k] (p : DivPoint k) :
    ∃ a : invRing k, a ≠ 0 ∧ p.val.asIdeal ^ 2 ≤ Ideal.span {a} ∧
      let l := algebraMap _ (Localization.AtPrime p.val.asIdeal)
      Ideal.span {l a} = p.val.asIdeal.map l ^ 2 := by
  obtain ⟨f,hf,h⟩ := lift_prime p
  let I := p.val.asIdeal
  let l := algebraMap (invRing k) (Localization.AtPrime I)
  have hn := norm_ne hf.ne_zero
  have hs (a : invRing k) (ha : a ∈ I) : sign k f ∣ a.val := by
    simpa only [fixed] using map_dvd (sign k) ((h a).mp ha)
  by_cases H : f ∣ sign k f
  · refine ⟨norm f,hn,?_,?_⟩
    · rw [pow_two,Ideal.mul_le]
      intro a ha b hb
      exact Ideal.mem_span_singleton.mpr (dvd_down hn (mul_dvd_mul ((h a).mp ha) (hs b hb)))
    · change Ideal.span {l (norm f)} = I.map l ^ 2
      apply le_antisymm
      · rw [Ideal.span_singleton_le_iff_mem]
        obtain ⟨i,hi⟩ : ∃ i : Fin 3, ¬ f ∣ X i := by
          by_contra! he
          have hd := hf.irreducible.dvd_symm X_prime.irreducible (he 0)
          exact absurd (X_dvd_X.mp (hd.trans (he 1))) (by decide)
        have hu : IsUnit (l (sq k i)) := local_unit p fun e =>
          hi ((hf.dvd_mul.mp ((h _).mp e)).elim id id)
        let a : invRing k := ⟨f + sign k f,show sign k _ = _ by simp [add_comm]⟩
        let b : invRing k := ⟨X i * (f - sign k f),show sign k _ = _ by simp; ring⟩
        have ha : a ∈ I := (h _).mpr (dvd_add (dvd_refl f) H)
        have hb : b ∈ I := (h _).mpr (dvd_mul_of_dvd_right (dvd_sub (dvd_refl f) H) _)
        have eq : (4 * sq k i) * norm f = sq k i * (a*a) - b*b := by
          apply Subtype.ext
          change (4 * (X i * X i)) * (f * sign k f) =
            X i * X i * ((f + sign k f) * (f + sign k f)) -
              X i * (f - sign k f) * (X i * (f - sign k f))
          ring
        have h4 : IsUnit (4 : invRing k) := by
          simpa only [map_ofNat] using (show IsUnit (4 : k) from isUnit_iff_ne_zero.mpr (by norm_num)).map
            (algebraMap k (invRing k))
        apply (Ideal.unit_mul_mem_iff_mem _ ((h4.map l).mul hu)).mp
        rw [← map_mul,← map_mul,eq,← Ideal.map_pow]
        apply Ideal.mem_map_of_mem
        rw [pow_two]
        exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul ha ha)) (Ideal.mul_mem_mul hb hb)
      · rw [← Ideal.map_pow,← Set.image_singleton (f := l),← Ideal.map_span]
        apply Ideal.map_mono
        rw [pow_two,Ideal.mul_le]
        intro a ha b hb
        exact Ideal.mem_span_singleton.mpr (dvd_down hn (mul_dvd_mul ((h a).mp ha) (hs b hb)))
  · have he : I = Ideal.span {norm f} := by
      apply le_antisymm
      · intro a ha
        apply Ideal.mem_span_singleton.mpr
        apply dvd_down hn
        obtain ⟨b,hb⟩ := hs a ha
        have hd := (h a).mp ha
        rw [hb] at hd ⊢
        change f * sign k f ∣ _
        rw [mul_comm f]
        exact (mul_dvd_mul_left (sign k f) ((hf.dvd_mul.mp hd).resolve_left H))
      · rw [Ideal.span_singleton_le_iff_mem]
        exact (h _).mpr (dvd_mul_right _ _)
    refine ⟨norm f ^ 2,pow_ne_zero _ hn,?_,?_⟩
    · change I ^ 2 ≤ _
      rw [he,Ideal.span_singleton_pow]
    · change Ideal.span {l _} = I.map l ^ 2
      rw [congrArg (Ideal.map l) he,Ideal.map_span,Set.image_singleton,Ideal.span_singleton_pow,map_pow]

theorem doublePrincipal : Specs.GeoVolumeTwo.FranciaIndex.doublePrincipal.{u} := by
  classical
  intro k _ _ _ D
  choose a hn hle he using (prime_equation (k := k))
  let F (m : DivPoint k → ℕ) := ∏ p ∈ D.support, (a p) ^ m p
  have nz (m) : F m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (hn p)
  refine ⟨F (fun p => (2 * D p).toNat / 2), F (fun p => (-(2 * D p)).toNat / 2),
    nz _,nz _,?_⟩
  intro p
  let I := p.val.asIdeal
  let l := algebraMap (invRing k) (Localization.AtPrime I)
  have eval (m : DivPoint k → ℕ) (hm : ∀ q, D q = 0 → m q = 0) :
      Ideal.span {l (F m)} = I.map l ^ (2 * m p) := by
    unfold F
    rw [map_prod,← Ideal.prod_span_singleton,Finset.prod_eq_single p]
    · rw [map_pow,← Ideal.span_singleton_pow, pow_mul]
      exact congrArg (· ^ m p) (he p)
    · intro q _ hq
      have hu : a q ∉ I := by
        intro h
        have le : q.val.asIdeal ≤ I := by
          intro x hx
          apply p.val.isPrime.mem_of_pow_mem 2
          apply (I.span_singleton_le_iff_mem.mpr h)
          apply hle q
          rw [pow_two,pow_two]
          exact Ideal.mul_mem_mul hx hx
        exact hq (Subtype.ext (PrimeSpectrum.ext (height_min
          (Ideal.ne_bot_of_height_eq_one q.property) p.property le)))
      rw [map_pow,Ideal.span_singleton_eq_top.mpr ((local_unit p hu).pow _)]
      exact Ideal.one_eq_top.symm
    · intro h
      simp [hm p (Finsupp.notMem_support_iff.mp h), Ideal.one_eq_top]
  change Ideal.span {l (F _)} * I.map l ^ _ = Ideal.span {l (F _)} * I.map l ^ _
  rw [eval _ (by intro q h; simp [h]),eval _ (by intro q h; simp [h]),← pow_add,← pow_add]
  congr 1
  omega

theorem localDoublePrincipal : Specs.GeoVolumeTwo.FranciaIndex.localDoublePrincipal.{u} := by
  intro k _ _ _ S D
  obtain ⟨a,b,ha,hb,h⟩ := doublePrincipal k (D.embDomain (Function.Embedding.subtype S))
  refine ⟨a,b,ha,hb,fun p => ?_⟩
  have hp := h (Function.Embedding.subtype S p)
  rw [Finsupp.embDomain_apply_self] at hp
  exact hp

variable {B : Type u} [CommRing B] [Algebra k B] {i j : Fin 3}
@[simp] lemma dir_self : (dir i i : P k) = 1 := by simp [dir]
@[simp] lemma blow_X (i j : Fin 3) : blow k i (X j) = X i * dir i j := by simp [blow]
@[simp] lemma blow_self : blow k i (X i) = X i := by simp
@[simp] lemma q_self : quotient k i (X i) = X i ^ 2 := by simp [quotient]
@[simp] lemma q_dir : quotient k i (dir i j) = dir i j := by
  by_cases h : j = i <;> simp [dir,quotient,h]

lemma coords (t : B) (r : Fin 3 → B) (hr : r i = 1) :
    ∃ g : P k →ₐ[k] B, g (X i) = t ∧ ∀ j, g (dir i j) = r j := by
  refine ⟨aeval fun j => if j = i then t else r j,by simp,fun j => ?_⟩
  by_cases h : j = i <;> simp [dir,h,hr]

lemma coord_ext {g h : P k →ₐ[k] B} (ht : g (X i) = h (X i))
    (hr : ∀ j, g (dir i j) = h (dir i j)) : g = h := by
  apply MvPolynomial.algHom_ext
  intro j
  by_cases e : j = i
  · exact e.symm ▸ ht
  · simpa [dir,e] using hr j

lemma blow_chart (i : Fin 3) : BlowChart k i := by
  refine ⟨by simp,by simp,?_⟩
  intro B _ _ x r hr hx
  obtain ⟨g,ht,hd⟩ := coords (k := k) (x (X i)) r hr
  refine ⟨g,⟨?_,hd⟩,?_⟩
  · apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply,blow_X,map_mul,ht,hd,← hx]
  · rintro h ⟨he,hd'⟩
    apply coord_ext (i := i) _ (fun j => (hd' j).trans (hd j).symm)
    simpa [ht] using AlgHom.congr_fun he (X i)

lemma equivariant (i : Fin 3) :
    (fibreSign k i).comp (blow k i) = (blow k i).comp (sign k) := by
  apply MvPolynomial.algHom_ext
  intro j
  by_cases e : j = i <;> simp [dir,fibreSign,e]

open QuadraticAlgebra in
lemma q_inj (i : Fin 3) : Function.Injective (quotient k i) := by
  let D := QuadraticAlgebra (P k) (X i) 0
  let l := IsScalarTower.toAlgHom k (P k) D
  obtain ⟨g,ht,hr⟩ := coords (k := k) (i := i) (ω : D) (fun j => l (dir i j)) (by simp)
  have he : g.comp (quotient k i) = l := by
    apply coord_ext (i := i)
    · rw [AlgHom.comp_apply,q_self,map_pow,ht,pow_two,omega_mul_omega_eq_algebraMap,
        map_zero,zero_mul,add_zero]
      rfl
    · intro j
      rw [AlgHom.comp_apply,q_dir,hr]
  intro a b h
  have hab : l a = l b := by rw [← he,AlgHom.comp_apply,AlgHom.comp_apply,h]
  exact congrArg QuadraticAlgebra.re hab

lemma q_finite (i : Fin 3) (a : P k) :
    ∃ b c, a = quotient k i b + quotient k i c * X i := by
  let q := quotient k i
  change ∃ b c, a = q b + q c * X i
  induction a using MvPolynomial.induction_on with
  | C x => exact ⟨C x,0,by simp [q,quotient]⟩
  | add a b h g =>
    obtain ⟨x,y,rfl⟩ := h
    obtain ⟨z,w,rfl⟩ := g
    exact ⟨x+z,y+w,by rw [map_add,map_add];ring⟩
  | mul_X a j h =>
    obtain ⟨x,y,rfl⟩ := h
    by_cases e : j = i
    · exact ⟨y*X i,x,by rw [map_mul,e,show q (X i) = X i ^ 2 from q_self];ring⟩
    · exact ⟨x*X j,y*X j,by
        simp only [map_mul,show q (X j) = X j by simp [q,quotient,e]]
        ring⟩

lemma q_range [CharZero k] (i : Fin 3) (a : P k) :
    fibreSign k i a = a ↔ ∃ b, quotient k i b = a := by
  let q := quotient k i
  let s := fibreSign k i
  have hsq : s.comp q = q := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases h : j = i <;> simp [s,q,quotient,fibreSign,h]
  have fix (b : P k) : s (q b) = q b := AlgHom.congr_fun hsq b
  constructor
  · intro ha
    obtain ⟨b,c,rfl⟩ := q_finite i a
    change s _ = _ at ha
    rw [map_add,map_mul,fix,fix,show s (X i) = -X i by simp [s,fibreSign],mul_neg] at ha
    have hz : q c * X i = 0 := by
      apply (mul_eq_zero.mp (show (2 : P k) * (q c * X i) = 0 by
        rw [two_mul,← neg_eq_iff_add_eq_zero]; exact add_left_cancel ha)).resolve_left
      norm_num
    exact ⟨b,by rw [hz,add_zero]⟩
  · rintro ⟨b,rfl⟩
    exact fix b

lemma descent [CharZero k] (i : Fin 3) :
    ∃ π : invRing k →ₐ[k] P k,
      (quotient k i).comp π = (blow k i).comp (invRing k).val ∧
      ∀ j l, π (quad k j l) = X i * dir i j * dir i l := by
  let q := quotient k i
  let f := (blow k i).comp (invRing k).val
  have hf (x) : f x ∈ q.range := by
    apply (q_range i _).mp
    change ((fibreSign k i).comp (blow k i)) x.val = blow k i x.val
    rw [equivariant,AlgHom.comp_apply,fixed]
  let e := AlgEquiv.ofInjective q (q_inj i)
  let π := e.symm.toAlgHom.comp (f.codRestrict q.range hf)
  have he : q.comp π = f := by
    apply AlgHom.ext; intro x
    exact congrArg Subtype.val (e.apply_symm_apply (f.codRestrict q.range hf x))
  refine ⟨π,he,fun j l => q_inj i ?_⟩
  have h : quotient k i (π (quad k j l)) = blow k i (X j * X l) :=
    AlgHom.congr_fun he _
  rw [h,map_mul,blow_X,blow_X,map_mul,map_mul,q_self,q_dir,q_dir]
  ring

lemma off_vertex [CharZero k] {π : invRing k →ₐ[k] P k}
    (hπ : ∀ j l, π (quad k j l) = X i * dir i j * dir i l)
    (x : invRing k →ₐ[k] B) (hu : IsUnit (x (sq k i))) :
    ∃! g : P k →ₐ[k] B, g.comp π = x := by
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  obtain ⟨g,ht,hr⟩ := coords (k := k) (i := i) (x (sq k i))
    (fun j => x (quad k i j) * b) hb
  have hd (j) : x (sq k i) * g (dir i j) = x (quad k i j) := by
    rw [hr,mul_left_comm,hb,mul_one]
  refine ⟨g,?_,?_⟩
  · apply inv_ext
    intro j l
    rw [AlgHom.comp_apply,hπ,map_mul,map_mul,ht,hd]
    apply hu.mul_left_cancel
    rw [mul_left_comm,hd,← map_mul,quad_rel,map_mul]
  · intro h he
    have hh (j) : h (X i) * h (dir i j) = x (quad k i j) := by
      simpa [hπ] using AlgHom.congr_fun he (quad k i j)
    have ht' : h (X i) = x (sq k i) := by simpa using hh i
    apply coord_ext (ht'.trans ht.symm)
    intro j
    apply hu.mul_left_cancel
    rw [hd,← hh j,ht']

lemma glue (n : ℕ) (g : P k →ₐ[k] B) (hu : IsUnit (g (dir i j))) :
    ∃! h, changeChart n i j g h := by
  obtain ⟨b,hb⟩ := hu.exists_left_inv
  obtain ⟨h,ht,hr⟩ := coords (k := k) (i := j) (g (dir i j) ^ n * g (X i))
    (fun l => b * g (dir i l)) hb
  have hd (l) : h (dir j l) * g (dir i j) = g (dir i l) := by
    rw [hr,mul_right_comm,hb,one_mul]
  exact ⟨h,⟨hu,hd,ht⟩,fun f hf => coord_ext (hf.2.2.trans ht.symm)
    (fun l => hu.mul_right_cancel ((hf.2.1 l).trans (hd l).symm))⟩

theorem bundle : Specs.GeoVolumeTwo.FranciaIndex.bundle.{u} := by
  intro k _ _ _
  choose π he hp using descent (k := k)
  refine ⟨π, fun i => ⟨blow_chart i,equivariant i,q_inj i,q_finite i,q_range i,he i,hp i,
    fun _ _ _ => off_vertex (hp i)⟩,?_⟩
  intro B _ _ i j g hu
  refine ⟨glue 1 g hu,glue 2 g hu,?_,?_⟩
  · rintro h ⟨_,hr,ht⟩
    rw [pow_one] at ht
    constructor
    · apply MvPolynomial.algHom_ext
      intro l
      simp only [AlgHom.comp_apply,blow_X,map_mul,ht]
      rw [mul_comm (g (dir i j)),mul_assoc,mul_comm (g (dir i j)),hr]
    · simp only [changeChart,AlgHom.comp_apply,q_dir,q_self,map_pow,ht,mul_pow]
      exact ⟨hu,hr,trivial⟩
  · rintro h ⟨_,hr,ht⟩
    apply inv_ext
    intro a b
    simp only [AlgHom.comp_apply,hp,map_mul,ht]
    rw [← hr a,← hr b]
    ring

lemma jac_sign : jac (sign k) = -1 := by
  simp [jac,Matrix.det_fin_three,pderiv_X,Pi.single_apply]

lemma jac_blow (i : Fin 3) : jac (blow k i) = X i ^ 2 := by
  fin_cases i <;> simp [jac,Matrix.det_fin_three,dir,pderiv_X,
    pow_two]

lemma jac_quotient (i : Fin 3) : jac (quotient k i) = 2 * X i := by
  fin_cases i <;> simp [jac,Matrix.det_fin_three,quotient,pderiv_X,
    pow_two,two_mul]

lemma punctured (p : DivPoint k) : ∃ i, sq k i ∉ p.val.asIdeal := by
  obtain ⟨f,hf,h⟩ := lift_prime p
  by_contra! he
  have d (i) : f ∣ X i := by
    have H := (h _).mp (he i)
    exact (hf.dvd_mul.mp H).elim id id
  have hd := hf.irreducible.dvd_symm X_prime.irreducible (d 0)
  exact absurd (X_dvd_X.mp (hd.trans (d 1))) (by decide)


lemma volume [CharZero k] (i : Fin 3) (c : P k) :
    quotient k i c * jac (quotient k i) ^ 2 = jac (blow k i) ^ 2 ↔
    c = C (4 : k)⁻¹ * X i := by
  have he : quotient k i (C (4 : k)⁻¹ * X i) * jac (quotient k i) ^ 2 =
      jac (blow k i) ^ 2 := by
    have hc : C (4 : k)⁻¹ * (4 : P k) = 1 := by
      simpa only [map_mul,map_ofNat,map_one] using
        congrArg (C : k →+* P k) (inv_mul_cancel₀ (by norm_num : (4 : k) ≠ 0))
    rw [map_mul,q_self,jac_quotient,jac_blow,show quotient k i (C (4 : k)⁻¹) = C (4 : k)⁻¹
      by simp [quotient]]
    calc
      _ = (C (4 : k)⁻¹ * 4) * (X i ^ 2) ^ 2 := by ring
      _ = _ := by rw [hc,one_mul]
  have hn : jac (quotient k i) ^ 2 ≠ 0 := by
    rw [jac_quotient]
    exact pow_ne_zero _ (mul_ne_zero (by norm_num) (X_ne_zero _))
  exact ⟨fun h => q_inj i (mul_right_cancel₀ hn (h.trans he.symm)),fun h => h.symm ▸ he⟩

theorem discrepancy : Specs.GeoVolumeTwo.FranciaIndex.discrepancy.{u} := by
  intro k _ _ _
  refine ⟨by rw [jac_sign]; simp,fun p => ?_,fun i =>
    ⟨jac_blow i,jac_quotient i,⟨_,(volume i _).mpr rfl,fun _ h => (volume i _).mp h⟩,?_⟩⟩
  · obtain ⟨i,h⟩ := punctured p
    exact ⟨i,h,(SignQuotient.charts k).1 i⟩
  intro c hc
  have hu : IsUnit (C (4 : k)⁻¹ : P k) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero (by norm_num : (4 : k) ≠ 0))).map _
  rw [(volume i c).mp hc]
  refine ⟨⟨_,hu,rfl⟩,?_⟩
  rintro n ⟨v,hv,hv'⟩
  have hx : Prime (X i : P k) := X_prime
  have h : n = 1 := by
    apply le_antisymm
    · rw [← pow_dvd_pow_iff hx.ne_zero hx.not_isUnit,pow_one,← hu.dvd_mul_left,hv']
      exact dvd_mul_left _ _
    · rw [← pow_dvd_pow_iff hx.ne_zero hx.not_isUnit,pow_one,← hv.dvd_mul_left,← hv']
      exact dvd_mul_left _ _
  simp [h]

lemma frame_det (i : Fin 3) :
    jac (aeval (R := k) fun j => (X i * dir i 0 * dir i j : P k)) =
      X i ^ 2 * dir i 0 ^ 3 := by
  fin_cases i <;> simp [jac,Matrix.det_fin_three,dir,pderiv_X] <;> ring

theorem frame : Specs.GeoVolumeTwo.FranciaIndex.frame.{u} := by
  intro k _ _ _
  choose π he hp using descent (k := k)
  refine ⟨π,hp,he,fun p => ?_,fun i => ?_⟩
  · obtain ⟨i,h⟩ := punctured p
    exact ⟨i,h,fun _ _ _ => off_vertex (hp i)⟩
  dsimp only
  have hd : (dir i 0 : P k) ≠ 0 := by unfold dir; split <;> simp
  have hu : IsUnit (C (4 : k)⁻¹ : P k) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero (by norm_num : (4 : k) ≠ 0))).map _
  refine ⟨?_, C (4 : k)⁻¹ * X i,?_,(volume i _).mpr rfl,?_⟩
  · unfold SignQuotient.sq
    rw [hp]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (X_ne_zero _) hd) hd))
  · unfold SignQuotient.sq
    simp only [hp, frame_det]
    have hc : C (4 : k)⁻¹ * (4 : P k) = 1 := by
      simpa only [map_mul,map_ofNat,map_one] using
        congrArg (C : k →+* P k) (inv_mul_cancel₀ (by norm_num : (4 : k) ≠ 0))
    calc
      _ = C (4 : k)⁻¹ * 4 * (X i ^ 2 * dir i 0 ^ 3) ^ 2 := by ring
      _ = _ := by rw [hc,one_mul]
  · have hi : π i (sq k i) = X i := by simp [SignQuotient.sq,hp]
    rw [hi,map_mul]
    exact (hu.map _).mul (IsLocalization.Away.algebraMap_isUnit _)


open Specs.SchemeFoundations.BlowupOfIdeal in
theorem rees : Specs.GeoVolumeTwo.FranciaIndex.rees.{u} := by
  intro k _ i
  let I : Ideal (P k) := Ideal.span (Set.range X)
  let L := Localization.Away (X i : P k)
  let l := IsScalarTower.toAlgHom k (P k) L
  let t : Submonoid.powers (X i : P k) := ⟨X i,Submonoid.mem_powers _⟩
  let r (j : Fin 3) := IsLocalization.mk' L (X j : P k) t
  have hu : IsUnit (l (X i)) := IsLocalization.Away.algebraMap_isUnit _
  have hr (j) : l (X i) * r j = l (X j) := IsLocalization.mk'_spec' L _ t
  obtain ⟨g,⟨hg,hd⟩,_⟩ := (blow_chart (k := k) i).2.2 L l r
    (hu.mul_left_cancel (by rw [hr,mul_one])) (fun j => (hr j).symm)
  have hbase (a) : g (blow k i a) = l a := AlgHom.congr_fun hg a
  have ht : g (X i) = l (X i) := by simpa using hbase (X i)
  refine ⟨g,?_,hbase,hd,?_⟩
  · let f := l.comp (blow k i)
    have hf : IsUnit (f (X i)) := by simpa [f] using hu
    let F : L →ₐ[k] L := IsLocalization.Away.liftAlgHom _ hf
    have hF (a) : F (l a) = l (blow k i a) :=
      IsLocalization.Away.lift_eq _ (g := f.toRingHom) hf a
    have e : F.comp g = l := by
      apply coord_ext (i := i)
      · rw [AlgHom.comp_apply,ht,hF,blow_self]
      · intro j
        rw [AlgHom.comp_apply,hd]
        apply hu.mul_left_cancel
        have H := congrArg F (hr j)
        rw [map_mul,hF,hF,blow_self,blow_X,map_mul] at H
        exact H
    intro a b h
    have hi : Function.Injective l := IsLocalization.injective L
      (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero i))
    apply hi
    rw [← e,AlgHom.comp_apply,AlgHom.comp_apply,h]
  · let A := chartAlgebra I (X i)
    let T : Subalgebra (P k) L :=
      ⟨g.range.toSubsemiring, fun a => ⟨blow k i a,hbase a⟩⟩
    have hle : A ≤ T := by
      apply Algebra.adjoin_le
      rintro _ ⟨b,rfl⟩
      have hb : I ≤ Ideal.comap (blow k i) (Ideal.span {X i}) := by
        apply Ideal.span_le.mpr
        rintro _ ⟨j,rfl⟩
        rw [SetLike.mem_coe,Ideal.mem_comap,Ideal.mem_span_singleton,blow_X]
        exact dvd_mul_right _ _
      obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp
        (show blow k i b.val ∈ Ideal.span {X i} from hb b.property)
      refine ⟨a,?_⟩
      apply hu.mul_left_cancel
      change l (X i) * g a = l (X i) * IsLocalization.mk' L b.val t
      rw [show l (X i) * IsLocalization.mk' L b.val t = l b.val from
        IsLocalization.mk'_spec' L _ t,← hbase b.val,ha,map_mul,ht]
    intro a
    refine ⟨?_,fun h => hle h⟩
    rintro ⟨b,rfl⟩
    change g b ∈ A
    induction b using MvPolynomial.induction_on with
    | C c =>
      have e : blow k i (C c) = C c := by simp [blow]
      rw [← e,hbase]
      exact A.algebraMap_mem _
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul_X a j ha =>
      rw [map_mul]
      apply mul_mem ha
      by_cases e : j = i
      · rw [e,ht]
        exact A.algebraMap_mem _
      · rw [← show (dir i j : P k) = X j by simp [dir,e],hd]
        exact Algebra.subset_adjoin ⟨⟨X j,Ideal.subset_span (Set.mem_range_self j)⟩,rfl⟩

end GeoVolumeTwo.FranciaIndex
