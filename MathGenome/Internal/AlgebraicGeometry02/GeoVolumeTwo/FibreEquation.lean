import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FibreEquation
open IsLocalRing TensorProduct Function Algebra.TensorProduct
open Specs.GeoVolumeTwo.FibreEquation
universe u v w
namespace GeoVolumeTwo.FibreEquation
noncomputable section
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

private lemma reg_iff (J : Ideal B) (f : B) :
    IsSMulRegular (B ⧸ J) f ↔ ∀ x, f * x ∈ J → x ∈ J := by
  change Injective (LinearMap.lsmul B (B ⧸ J) f) ↔ _
  rw [injective_iff_map_eq_zero]
  have e (x : B) : (LinearMap.lsmul B (B ⧸ J) f) (Ideal.Quotient.mk J x) =
      Ideal.Quotient.mk J (f*x) := rfl
  constructor
  · intro h x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp (h _ ((e x).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hx)))
  · intro h x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [e, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
    exact h x

private lemma flat_colon [Module.Flat A B] (I : Ideal A) (a : A) (x : B)
    (h : algebraMap A B a * x ∈ I.map (algebraMap A B)) :
    x ∈ (I.colon {a}).map (algebraMap A B) := by
  let J := I.colon {a}
  let g : (A ⧸ J) →ₗ[A] (A ⧸ I) :=
    J.liftQ (I.mkQ.comp (LinearMap.mulRight A a)) (by
      intro y hy
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_colon_singleton.mp hy))
  have gi : Injective g := by
    rw [injective_iff_map_eq_zero]
    intro y
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk I (y*a) = 0 → _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
    exact Submodule.mem_colon_singleton.mpr
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (quotIdealMapEquivTensorQuot B J).injective
  rw [map_zero, quotIdealMapEquivTensorQuot_mk]
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := B) g gi
  rw [map_zero, LinearMap.lTensor_tmul]
  change x ⊗ₜ[A] Ideal.Quotient.mk I (1*a) = 0
  rw [one_mul, ← show a • (1 : A ⧸ I) = Ideal.Quotient.mk I a by rw [Algebra.smul_def,mul_one]; rfl,
    ← smul_tmul, Algebra.smul_def, ← quotIdealMapEquivTensorQuot_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero]

private lemma adic [IsNoetherianRing A] [Module.Flat A B] (P : Ideal A) (f : B)
    (hf : IsSMulRegular (B ⧸ P.map (algebraMap A B)) f)
    (hu : ∀ a : A, a ∉ P → IsUnit (algebraMap A B a)) (I : Ideal A) :
    (∃ n : ℕ, P ^ n ≤ I) → IsSMulRegular (B ⧸ I.map (algebraMap A B)) f := by
  induction I using IsNoetherian.induction with
  | hgt I ih =>
    rintro ⟨n,hn⟩
    by_cases hI : I ≤ P
    · by_cases hp : P ≤ I
      · rwa [le_antisymm hI hp]
      obtain ⟨a,ha,hai⟩ := Set.not_subset.mp (show ¬ (P : Set A) ⊆ I from hp)
      have h1 : I < I ⊔ Ideal.span {a} :=
        lt_of_le_not_ge le_sup_left fun he => hai (he (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton a))))
      have hle : I ≤ I.colon {a} := fun y hy =>
        Submodule.mem_colon_singleton.mpr (Ideal.mul_mem_right a I hy)
      have h2 : I < I.colon {a} := by
        refine lt_of_le_not_ge hle fun he => ?_
        have aux (m : ℕ) (hm : a^m ∈ I) : (1 : A) ∈ I := by
          induction m with
          | zero => simpa using hm
          | succ m hm' => exact hm' (he (Submodule.mem_colon_singleton.mpr (by
              rw [pow_succ] at hm
              exact hm)))
        exact hai (by simpa using Ideal.mul_mem_left I a (aux n (hn (Ideal.pow_mem_pow ha n))))
      rw [reg_iff]
      intro x hx
      have h := (reg_iff _ _).mp (ih _ h1 ⟨n,hn.trans h1.le⟩) x (Ideal.map_mono h1.le hx)
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton] at h
      obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
      obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hz
      apply Submodule.add_mem _ hy
      have hz' := (reg_iff _ _).mp (ih _ h2 ⟨n,hn.trans hle⟩) z (flat_colon I a _ (by
        rw [mul_add] at hx
        rw [mul_left_comm]
        exact (Submodule.add_mem_iff_right _ (Ideal.mul_mem_left _ f hy)).mp hx))
      have incl : (I.colon {a}).map (algebraMap A B) ≤
          (Ideal.map (algebraMap A B) I).colon {algebraMap A B a} := by
        rw [Ideal.map_le_iff_le_comap]
        intro b hb
        apply Submodule.mem_colon_singleton.mpr
        change algebraMap A B b * algebraMap A B a ∈ _
        rw [← map_mul]
        exact Ideal.mem_map_of_mem _ (Submodule.mem_colon_singleton.mp hb)
      rw [mul_comm]
      exact Submodule.mem_colon_singleton.mp (incl hz')
    · obtain ⟨a,ha,hap⟩ := Set.not_subset.mp (show ¬ (I : Set A) ⊆ P from hI)
      rw [reg_iff, Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha) (hu a hap)]
      simp

private lemma allIdeals [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing B]
    [Module.Flat A B] (f : B) (hf : IsSMulRegular (B ⧸
      ((maximalIdeal B).comap (algebraMap A B)).map (algebraMap A B)) f)
    (I : Ideal A) : IsSMulRegular (B ⧸ I.map (algebraMap A B)) f := by
  let P := (maximalIdeal B).comap (algebraMap A B)
  let J := I.map (algebraMap A B)
  let K := P.map (algebraMap A B)
  rw [reg_iff]
  intro x hx
  by_cases hJ : J = ⊤
  · change x ∈ J
    simp [hJ]
  have : Nontrivial (B ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  have : IsLocalRing (B ⧸ J) := .of_surjective' _ (Ideal.Quotient.mk_surjective (I := J))
  have : IsLocalHom (Ideal.Quotient.mk J) := .of_surjective _ Ideal.Quotient.mk_surjective
  have hk : K ≤ maximalIdeal B := Ideal.map_le_iff_le_comap.mpr le_rfl
  have hk' : K.map (Ideal.Quotient.mk J) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (Ideal.IsPrime.ne_top (I := maximalIdeal (B ⧸ J)) inferInstance)
    rw [Ideal.map_le_iff_le_comap, maximalIdeal_comap]
    exact hk
  change x ∈ J
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ hk', Submodule.mem_iInf]
  intro n
  have h := (reg_iff _ _).mp (adic P f hf (fun a ha => not_not.mp ha) (I ⊔ P^n)
    ⟨n,le_sup_right⟩) x (Ideal.map_mono le_sup_left hx)
  rw [Ideal.map_sup, Ideal.map_pow] at h
  have h' : Ideal.Quotient.mk J x ∈ (J ⊔ K^n).map (Ideal.Quotient.mk J) :=
    Ideal.mem_map_of_mem _ h
  simpa only [Ideal.map_sup, Ideal.map_pow, Ideal.map_quotient_self, bot_sup_eq] using h'

private lemma exactMul (A : Type u) [CommRing A] [Algebra A B] (f : B) :
    Exact (LinearMap.mulLeft A f) (Ideal.Quotient.mkₐ A (Ideal.span {f})).toLinearMap := by
  intro x
  change Ideal.Quotient.mk _ x = 0 ↔ ∃ y, f * y = x
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact exists_congr fun _ => eq_comm

private lemma flatQuot [Module.Flat A B] (f : B)
    (h : ∀ I : Ideal A, IsSMulRegular (B ⧸ I.map (algebraMap A B)) f) :
    Module.Flat A (B ⧸ Ideal.span {f}) := by
  let D := B ⧸ Ideal.span {f}
  let π : B →ₗ[A] D := (Ideal.Quotient.mkₐ A _).toLinearMap
  let g := LinearMap.mulLeft A f
  have hs : Surjective π := Ideal.Quotient.mk_surjective
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  have hi : Injective (g.rTensor (A ⧸ I)) := by
    let e := quotIdealMapEquivTensorQuot B I
    have he : ∀ x, (g.rTensor (A ⧸ I)) (e x) = e (f • x) := by
      intro x
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
      change _ = e (Ideal.Quotient.mk _ (f*x))
      simp [e,g]
    intro x y
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    rw [he, he]
    exact fun hh => congrArg e (h I (e.injective hh))
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨x,rfl⟩ := LinearMap.rTensor_surjective I hs z
  have h1 : (π.rTensor A) ((I.subtype.lTensor B) x) = 0 := by
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor]
    exact hz
  obtain ⟨y,hy⟩ := (rTensor_exact A (exactMul A f) hs _).mp h1
  change g.rTensor A y = _ at hy
  have h2 : (I.mkQ.lTensor B) y = 0 := by
    apply hi
    rw [map_zero]
    have comm : (g.rTensor (A ⧸ I)).comp (I.mkQ.lTensor B) =
        (I.mkQ.lTensor B).comp (g.rTensor A) := by ext; simp
    rw [← LinearMap.comp_apply, comm, LinearMap.comp_apply, hy]
    exact (lTensor_exact B (LinearMap.exact_subtype_mkQ I) I.mkQ_surjective _).mpr ⟨x,rfl⟩
  obtain ⟨t,rfl⟩ := (lTensor_exact B (LinearMap.exact_subtype_mkQ I) I.mkQ_surjective _).mp h2
  apply (rTensor_exact I (exactMul A f) hs _).mpr
  refine ⟨t,?_⟩
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := B) I.subtype I.subtype_injective
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor]
  exact hy

private lemma finish [Module.Flat A B] (f : B)
    (h : ∀ I : Ideal A, IsSMulRegular (B ⧸ I.map (algebraMap A B)) f) : conclusion A f := by
  refine ⟨?_, h, flatQuot f h⟩
  have h0 := (reg_iff _ _).mp (h ⊥)
  simp only [Ideal.map_bot, Ideal.mem_bot] at h0
  exact (injective_iff_map_eq_zero (LinearMap.mulLeft B f)).mpr h0

theorem noetherian : Specs.GeoVolumeTwo.FibreEquation.noetherian.{u,v} := by
  intro A B _ _ _ _ _ _ _ _ _ f hf
  apply finish
  apply allIdeals
  rwa [maximalIdeal_comap]

private lemma atPrime [IsNoetherianRing A] [IsNoetherianRing B] [Module.Flat A B]
    (q : Ideal B) [q.IsPrime] (f : Localization.AtPrime q)
    (h : IsSMulRegular (Localization.AtPrime q ⧸
      (q.comap (algebraMap A B)).map (algebraMap A (Localization.AtPrime q))) f) :
    conclusion A f := by
  have : Module.Flat A (Localization.AtPrime q) := Module.Flat.trans A B _
  apply finish
  apply allIdeals
  have eq : (maximalIdeal (Localization.AtPrime q)).comap
      (algebraMap A (Localization.AtPrime q)) = q.comap (algebraMap A B) := by
    ext a
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply A B,
      IsLocalization.AtPrime.to_map_mem_maximal_iff _ q]
    rfl
  rwa [eq]

theorem smoothChart : Specs.GeoVolumeTwo.FibreEquation.smoothChart.{u,v} := by
  intro A C _ _ _ _ _ _ q _ hq f hf
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing A _
  apply atPrime
  rwa [hq]

private lemma tensorReg (T : Type w) [CommRing T] [Algebra A T] (f : B)
    (hr : IsSMulRegular B f) [Module.Flat A (B ⧸ Ideal.span {f})] :
    IsSMulRegular (T ⊗[A] B) (1 ⊗ₜ[A] f : T ⊗[A] B) := by
  have hi := LinearMap.lTensor_injective_of_exact_of_flat
    (Ideal.Quotient.mkₐ A (Ideal.span {f})).toLinearMap Ideal.Quotient.mk_surjective
    (LinearMap.mulLeft A f) hr (exactMul A f) T
  have e : (LinearMap.mulLeft A f).lTensor T =
      LinearMap.mulLeft A (1 ⊗ₜ[A] f : T ⊗[A] B) := by ext; simp
  rw [e] at hi
  exact hi

private lemma afterFlat (A : Type u) [CommRing A] [Algebra A B] (f : B)
    (hr : IsSMulRegular B f) [Module.Flat A (B ⧸ Ideal.span {f})] : conclusion A f := by
  refine ⟨hr, fun I => ?_, inferInstance⟩
  let e := quotIdealMapEquivQuotTensor B I
  intro x y h
  apply e.injective
  apply tensorReg (A ⧸ I) f hr
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  change Ideal.Quotient.mk _ (f*x) = Ideal.Quotient.mk _ (f*y) at h
  simpa [e, smul_eq_mul] using congrArg e h

theorem baseChange : Specs.GeoVolumeTwo.FibreEquation.baseChange.{u,v,w} := by
  intro A B T _ _ _ _ _ _ f hr hf
  have hq : Module.Flat T ((T ⊗[A] B) ⧸ Ideal.span {(1:T) ⊗ₜ[A] f}) := by
    have h := Module.Flat.of_linearEquiv
      (tensorQuotientEquiv (R := A) T B T (Ideal.span {f})).symm.toLinearEquiv
    have eq : (Ideal.span {f}).map (includeRight : B →ₐ[A] T ⊗[A] B) =
        Ideal.span {(1:T) ⊗ₜ[A] f} := by rw [Ideal.map_span, Set.image_singleton]; rfl
    rw [← eq]
    exact h
  exact afterFlat T _ (tensorReg (A := A) T f hr)

/-- Regularity modulo an extended ideal at a prime, with denominators cleared. -/
private def RegAt (q J : Ideal B) (f : B) : Prop :=
  ∀ x, f*x ∈ J → ∃ s ∉ q, s*x ∈ J

private lemma loc_iff (q : Ideal B) [q.IsPrime] (I : Ideal A) (f : B) (s : q.primeCompl) :
    IsSMulRegular (Localization.AtPrime q ⧸ I.map (algebraMap A (Localization.AtPrime q)))
      (IsLocalization.mk' (Localization.AtPrime q) f s) ↔
    RegAt q (I.map (algebraMap A B)) f := by
  rw [reg_iff, IsScalarTower.algebraMap_eq A B (Localization.AtPrime q), ← Ideal.map_map]
  constructor
  · intro h x hx
    specialize h (IsLocalization.mk' _ x (1 : q.primeCompl))
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_mem_map_algebraMap_iff,
      IsLocalization.mk'_mem_map_algebraMap_iff] at h
    exact h ⟨1, q.primeCompl.one_mem, by simpa⟩
  · intro h x
    obtain ⟨⟨x,t⟩,rfl⟩ := IsLocalization.mk'_surjective q.primeCompl x
    dsimp only
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_mem_map_algebraMap_iff,
      IsLocalization.mk'_mem_map_algebraMap_iff]
    rintro ⟨a,ha,hx⟩
    rw [mul_left_comm] at hx
    obtain ⟨b,hb,hy⟩ := h _ hx
    exact ⟨b*a,q.primeCompl.mul_mem hb ha, by rwa [mul_assoc]⟩

private lemma ann_descend {D E : Type*} [CommRing D] [CommRing E]
    (g : D →+* E) (hg : g.Flat) (Q : Ideal E) (x : D) (s : E) (hs : s ∉ Q)
    (h : g x * s = 0) : ∃ t : D, g t ∉ Q ∧ t*x = 0 := by
  let := g.toAlgebra
  have : Module.Flat D E := hg
  have hm : s ∈ ((⊥ : Ideal D).colon {x}).map g :=
    flat_colon (⊥ : Ideal D) x s (by rw [Ideal.map_bot]; exact h)
  by_contra! hn
  apply hs
  suffices ((⊥ : Ideal D).colon {x}).map g ≤ Q from this hm
  rw [Ideal.map_le_iff_le_comap]
  intro t ht
  by_contra ht'
  exact hn t ht' (Submodule.mem_colon_singleton.mp ht)

private lemma flat_to_field {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    (g : D →+* K) (hg : Injective g) : g.Flat := by
  let i := IsFractionRing.lift (K := FractionRing D) hg
  have eq : g = i.comp (algebraMap D (FractionRing D)) := by
    ext x
    exact (IsFractionRing.lift_algebraMap hg x).symm
  rw [eq]
  exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance)
    (RingHom.Flat.of_isField (Field.toIsField _) _)

section Descent
variable {k : Type u} {C : Type v} {R : Type w} [CommRing k] [CommRing C] [CommRing R]
  [Algebra k C] [Algebra k R]

private abbrev changeMap (C : Type v) [CommRing C] [Algebra k C] (S : Subalgebra k R) :=
  Algebra.TensorProduct.map S.val (AlgHom.id k C)

private abbrev reduction (C : Type v) [CommRing C] [Algebra k C] (I : Ideal R) :
    R ⊗[k] C →ₐ[k] (R ⧸ I) ⊗[k] C :=
  Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (AlgHom.id k C)

private lemma reduction_zero (I : Ideal R) (x : R ⊗[k] C) :
    reduction (k := k) C I x = 0 ↔ x ∈ I.map (algebraMap R (R ⊗[k] C)) := by
  let e := quotientTensorEquiv (R := k) k C R I
  have he : reduction (k := k) C I x = e.symm (Ideal.Quotient.mk _ x) := by
    induction x using TensorProduct.inductionOn with

    | add x y h h' => simp [h,h']
    | tmul a b => exact (quotientTensorEquiv_symm_apply_tmul k C R I a b).symm
  rw [he, EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

private lemma reduction_surj (I : Ideal R) :
    Surjective (reduction (k := k) C I) := by
  intro x
  induction x using TensorProduct.inductionOn with

  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩
  | tmul a b =>
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨a ⊗ₜ[k] b,rfl⟩

private abbrev residueMap (S : Subalgebra k R) (I : Ideal R) :=
  Ideal.quotientMapₐ (I := I.comap S.val) I S.val le_rfl

private lemma reduction_comp (S : Subalgebra k R) (I : Ideal R) (x : S ⊗[k] C) :
    reduction (k := k) C I (changeMap C S x) =
    Algebra.TensorProduct.map (residueMap S I) (AlgHom.id k C)
      (reduction (k := k) C (I.comap S.val) x) := by
  induction x using TensorProduct.inductionOn with

  | add x y h h' => simp [h,h']
  | tmul a b => rfl

private lemma contract [Module.Flat k C] (S : Subalgebra k R) (I : Ideal R) (x : S ⊗[k] C) :
    changeMap C S x ∈ I.map (algebraMap R (R ⊗[k] C)) ↔
      x ∈ (I.comap S.val).map (algebraMap S (S ⊗[k] C)) := by
  rw [← reduction_zero, reduction_comp, ← reduction_zero]
  have hi : Injective (residueMap S I) := Ideal.quotientMap_injective (f := S.val.toRingHom)
  have hj : Injective (Algebra.TensorProduct.map (residueMap S I) (AlgHom.id k C)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := C) (residueMap S I).toLinearMap hi
  exact map_eq_zero_iff _ hj

private lemma flatResidue (S : Subalgebra k R) (I : Ideal R) [I.IsMaximal] :
    @RingHom.Flat ((S ⧸ I.comap S.val) ⊗[k] C) ((R ⧸ I) ⊗[k] C) _ _
      (Algebra.TensorProduct.map (residueMap S I) (AlgHom.id k C)).toRingHom := by
  have hi : Injective (residueMap S I) := Ideal.quotientMap_injective (f := S.val.toRingHom)
  let _ := Ideal.Quotient.field I
  have hf := flat_to_field (residueMap S I).toRingHom hi
  exact RingHom.Flat.tensorProductMap (f := residueMap S I) (g := AlgHom.id k C) hf
    (RingHom.Flat.id (R := C))


omit [Algebra A B] in
private lemma descend_square {D E : Type*} [CommRing D] [CommRing E]
    (i : A →+* B) (π : B →+* E) (ρ : A →+* D) (g : D →+* E)
    (hπ : Surjective π) (hρ : Surjective ρ) (hg : g.Flat)
    (comm : ∀ a, π (i a) = g (ρ a)) (q : Ideal B) (hq : RingHom.ker π ≤ q)
    (x : A) (s : B) (hs : s ∉ q) (hz : π (s * i x) = 0) :
    ∃ u : A, i u ∉ q ∧ ρ (u*x) = 0 := by
  have hn : π s ∉ q.map π := by
    intro hm
    apply hs
    change s ∈ Ideal.comap π (q.map π) at hm
    rwa [Ideal.comap_map_of_surjective π hπ, ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr hq] at hm
  rw [map_mul, comm, mul_comm] at hz
  obtain ⟨t,ht,htx⟩ := ann_descend g hg (q.map π) (ρ x) _ hn hz
  obtain ⟨u,rfl⟩ := hρ t
  refine ⟨u, fun hu => ht ?_, by rwa [map_mul]⟩
  rw [← comm]
  exact Ideal.mem_map_of_mem _ hu


set_option maxHeartbeats 800000 in
/-- The field extension is flat even before localizing the smaller fibre.
An annihilator avoiding the given prime therefore descends. -/
private lemma descend_fibre [Module.Flat k C] (S : Subalgebra k R)
    (q : Ideal (R ⊗[k] C)) (I : Ideal R) [I.IsMaximal]
    (hq : q.comap (algebraMap R _) = I) (f : S ⊗[k] C)
    (h : RegAt q (I.map (algebraMap R _)) (changeMap C S f)) :
    RegAt (q.comap (changeMap C S)) ((I.comap S.val).map (algebraMap S _)) f := by
  intro x hx
  have hfx := (contract S I (f*x)).mpr hx
  rw [map_mul] at hfx
  obtain ⟨s,hs,hsx⟩ := h _ hfx
  let π := reduction (k := k) C I
  let π' := reduction (k := k) C (I.comap S.val)
  let g := Algebra.TensorProduct.map (residueMap S I) (AlgHom.id k C)
  have hg := flatResidue (C := C) S I
  have hker : RingHom.ker (π.toRingHom : R ⊗[k] C →+* (R ⧸ I) ⊗[k] C) ≤ q := by
    intro y hy
    have hj : (I.map (algebraMap R (R ⊗[k] C))) ≤ q := Ideal.map_le_iff_le_comap.mpr hq.ge
    exact hj ((reduction_zero I y).mp hy)
  obtain ⟨u,hu,hu'⟩ := descend_square (A := S ⊗[k] C) (B := R ⊗[k] C)
    (D := (S ⧸ I.comap S.val) ⊗[k] C) (E := (R ⧸ I) ⊗[k] C)
    (changeMap C S).toRingHom π.toRingHom π'.toRingHom g.toRingHom
    (reduction_surj (k := k) (C := C) I) (reduction_surj (k := k) (C := C) (I.comap S.val)) hg (reduction_comp (C := C) S I) q hker x s hs
    ((reduction_zero I (s * changeMap C S x)).mpr hsx)
  exact ⟨u,hu,(reduction_zero (I.comap S.val) (u*x)).mp hu'⟩

private lemma finitePair (f x : R ⊗[k] C) :
    ∃ S : Subalgebra k R, S.FG ∧ ∃ a b : S ⊗[k] C, changeMap C S a = f ∧ changeMap C S b = x := by
  classical
  obtain ⟨F,hF⟩ := TensorProduct.exists_finset f
  obtain ⟨X,hX⟩ := TensorProduct.exists_finset x
  let S := Algebra.adjoin k (↑((F ∪ X).image Prod.fst) : Set R)
  have lift (U : Finset (R × C)) (hu : U ⊆ F ∪ X) :
      ∃ a : S ⊗[k] C, changeMap C S a = ∑ i ∈ U, i.1 ⊗ₜ[k] i.2 := by
    have H (i : R × C) (hi : i ∈ U) : i.1 ∈ S :=
      Algebra.subset_adjoin (Finset.mem_image_of_mem _ (hu hi))
    refine ⟨∑ i ∈ U.attach, (⟨i.val.1,H _ i.property⟩ : S) ⊗ₜ[k] i.val.2, ?_⟩
    rw [map_sum]
    exact Finset.sum_attach U (fun i => i.1 ⊗ₜ[k] i.2)
  obtain ⟨a,ha⟩ := lift F Finset.subset_union_left
  obtain ⟨b,hb⟩ := lift X Finset.subset_union_right
  exact ⟨S, Subalgebra.fg_adjoin_finset _, a,b,ha.trans hF.symm,hb.trans hX.symm⟩

private lemma stage [IsNoetherianRing k] [Algebra.FiniteType k C] [Module.Flat k C]
    [IsLocalRing R] (q : Ideal (R ⊗[k] C)) [q.IsPrime]
    (hq : q.comap (algebraMap R _) = maximalIdeal R) (f : R ⊗[k] C)
    (hf : RegAt q ((maximalIdeal R).map (algebraMap R _)) f) (I : Ideal R) :
    RegAt q (I.map (algebraMap R _)) f := by
  intro x hx
  obtain ⟨S,hS,a,b,rfl,rfl⟩ := finitePair f x
  have : Algebra.FiniteType k S := S.fg_iff_finiteType.mp hS
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k _
  have : IsNoetherianRing (S ⊗[k] C) := Algebra.FiniteType.isNoetherianRing S _
  let p := q.comap (changeMap C S)
  have hp : p.comap (algebraMap S _) = (maximalIdeal R).comap S.val := by
    rw [← hq]
    ext r
    rfl
  let t : p.primeCompl := 1
  have h := descend_fibre S q _ hq a hf
  rw [← hp, ← loc_iff p _ a t] at h
  have h' := (atPrime p _ h).2.1 (I.comap S.val)
  rw [loc_iff] at h'
  rw [← map_mul, contract] at hx
  obtain ⟨s,hs,hsb⟩ := h' b hx
  exact ⟨changeMap C S s,hs, by rw [← map_mul,contract]; exact hsb⟩

end Descent

theorem fixedChart : Specs.GeoVolumeTwo.FibreEquation.fixedChart.{u,v,w} := by
  intro k C R _ _ _ _ _ _ _ _ _ q _ hq f hf
  have : Module.Flat R (Localization.AtPrime q) := Module.Flat.trans R (R ⊗[k] C) _
  obtain ⟨⟨a,s⟩,rfl⟩ := IsLocalization.mk'_surjective q.primeCompl f
  dsimp only at hf ⊢
  apply finish
  intro I
  rw [loc_iff] at hf ⊢
  exact stage q hq a hf I

end
end GeoVolumeTwo.FibreEquation
