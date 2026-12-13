import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MonomialBlowup
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TOR01
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace GeoVolumeTwo.MonomialBlowup
open Toric MonomialSpec AddMonoidAlgebra Specs.SchemeFoundations.BlowupOfIdeal
open private clearDenoms from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TOR01
universe u v t
variable {N : Type u} [AddCommGroup N] {σ τ : Set (RealSpace N)} {r : ℕ}

lemma eval (a : Character N) (x : N) :
    extendCharacter N a (toReal N x) = (a x : ℝ) := pairing_lattice a x

set_option maxHeartbeats 800000 in
lemma cut (hs : RationalPolyhedral σ) (a e : Character N)
    (ha : a ∈ chartMonoid {x ∈ σ | 0 ≤ extendCharacter N e x}) :
    ∃ d : ℕ, 0 < d ∧ ∃ b : ℕ, d • a - b • e ∈ chartMonoid σ := by
  classical
  by_cases hh : a ∈ chartMonoid σ
  · exact ⟨1,by decide,0,by simpa⟩
  obtain ⟨s,w,rfl⟩ := hs
  let v := toReal N ∘ w
  let A := extendCharacter N a
  let E := extendCharacter N e
  have hv (i) : v i ∈ positiveSpan w := ConeDual.combMem v i
  have hn (i) (h : A (v i) < 0) : E (v i) < 0 :=
    lt_of_not_ge fun he => h.not_ge (ha _ ⟨hv i,he⟩)
  let T := Finset.univ.filter (fun i => A (v i) < 0)
  have ht : T.Nonempty := by
    by_contra hem
    apply hh
    change A ∈ dualCone (ConeDual.Comb v)
    rw [ConeDual.dualComb]
    exact fun i => le_of_not_gt fun h => hem ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image T (fun j => A (v j) / E (v j)) ht
  have ai := (Finset.mem_filter.mp hi).2
  change A (v i) < 0 at ai
  have ei := hn i ai
  let d := (-e (w i)).toNat
  let b := (-a (w i)).toNat
  have cast (m : Character N) (h : extendCharacter N m (v i) < 0) :
      (((-m (w i)).toNat : ℕ) : ℝ) = -extendCharacter N m (v i) := by
    simp only [v, Function.comp_apply, eval] at h ⊢
    have hz : m (w i) < 0 := by exact_mod_cast h
    exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr hz.le)
  have hd : (d : ℝ) = -E (v i) := cast e ei
  have hb : (b : ℝ) = -A (v i) := cast a ai
  refine ⟨d,Nat.cast_pos (α := ℝ) |>.mp (hd.symm ▸ neg_pos.mpr ei),b,?_⟩
  change extendCharacter N _ ∈ dualCone (ConeDual.Comb v)
  rw [ConeDual.dualComb]
  intro j
  rw [map_sub,map_nsmul,map_nsmul,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,nsmul_eq_mul,nsmul_eq_mul,hd,hb]
  change 0 ≤ -E (v i) * A (v j) - -A (v i) * E (v j)
  by_cases aj : A (v j) < 0
  · have h := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,aj⟩)
    rw [← neg_div_neg_eq (A (v j)), ← neg_div_neg_eq (A (v i))] at h
    have h' := (div_le_div_iff₀ (neg_pos.mpr (hn j aj)) (neg_pos.mpr ei)).mp h
    linarith
  by_cases ej : 0 ≤ E (v j)
  · let y := (-E (v i)) • v j + E (v j) • v i
    have hc := ConeDual.combCone v
    have hy : y ∈ positiveSpan w :=
      hc.add (hc.scale (neg_nonneg.mpr ei.le) (hv j)) (hc.scale ej (hv i))
    have he : 0 ≤ E y := by simp only [y,map_add,map_smul,smul_eq_mul]; linarith
    have h : 0 ≤ A y := ha y ⟨hy,he⟩
    simp only [y,map_add,map_smul,smul_eq_mul] at h
    linarith
  exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr ai.le)
    (le_of_not_ge ej)).trans (mul_nonneg (neg_nonneg.mpr ei.le) (le_of_not_gt aj)))

def cuts (σ : Set (RealSpace N)) (s : Set (Character N)) :=
  {x ∈ σ | ∀ e ∈ s, 0 ≤ extendCharacter N e x}

lemma many (hs : RationalPolyhedral σ) (P : AddSubmonoid (Character N))
    (hp : chartMonoid σ ≤ P) {s : Set (Character N)} (hf : s.Finite) (h : s ⊆ P) :
    RationalPolyhedral (cuts σ s) ∧ ∀ a ∈ chartMonoid (cuts σ s),
      ∃ n : ℕ, 0 < n ∧ n • a ∈ P := by
  induction s,hf using Set.Finite.induction_on with
  | empty =>
    rw [show cuts σ ∅ = σ by ext; simp [cuts]]
    exact ⟨hs, fun a ha => ⟨1,by decide,by simpa using hp ha⟩⟩
  | @insert e s _ _ ih =>
    obtain ⟨hr,ih⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) h)
    rw [show cuts σ (insert e s) = {x ∈ cuts σ s | 0 ≤ extendCharacter N e x} by
      ext; simp [cuts,and_assoc,and_left_comm,and_comm]]
    refine ⟨(ConeDual.genPrimal hr).clip (extendCharacter N e) e (eval e),?_⟩
    intro a ha
    obtain ⟨d,hd,b,hb⟩ := cut hr a e ha
    obtain ⟨n,hn,hm⟩ := ih _ hb
    refine ⟨n*d,Nat.mul_pos hn hd,?_⟩
    have he : e ∈ P := h (Set.mem_insert _ _)
    simpa only [← smul_add, sub_add_cancel, mul_smul] using
      P.add_mem hm (P.nsmul_mem (P.nsmul_mem he b) n)

variable (m : Fin r → chartMonoid σ) (i : Fin r)

lemma baseRaw : chartMonoid σ ≤ raw m i :=
  fun _ h => AddSubmonoid.subset_closure (Or.inl h)

lemma rawLe : raw m i ≤ chartMonoid (region m i) := by
  apply AddSubmonoid.closure_le.mpr
  rintro a (ha | ⟨j,rfl⟩) x hx
  · exact ha x hx.1
  · exact hx.2 j

lemma minimum (j : Fin r) (x : RealSpace N) :
    0 ≤ extendCharacter N (diff m i j) x ↔
    extendCharacter N (m i) x ≤ extendCharacter N (m j) x := by
  rw [diff,map_sub,LinearMap.sub_apply,sub_nonneg]

theorem geometry : MonomialSpec.geometry.{u} := by
  intro N _ hl σ hs r m i
  have eq : region m i = cuts σ (Set.range (diff m i)) := by
    ext; simp [region,cuts]
  obtain ⟨hr,hm⟩ := many hs.1 (raw m i) (baseRaw m i) (Set.finite_range (diff m i))
    (fun _ h => AddSubmonoid.subset_closure (Or.inr h))
  rw [← eq] at hr hm
  refine ⟨?_,⟨hr,fun x hx hy => hs.2 x hx.1 hy.1⟩,fun a => ⟨hm a,?_⟩,?_⟩
  · intro x hx
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ
      (fun j => extendCharacter N (m j) x) ⟨i,Finset.mem_univ _⟩
    exact ⟨j,hx,fun l => (minimum m j l x).mpr (hj l (Finset.mem_univ _))⟩
  · rintro ⟨n,hn,h⟩
    exact Gordan.saturated a n hn (rawLe m i h)
  · intro a
    obtain ⟨b,hb,c,hc,h⟩ := Gordan.differences hl hs a
    exact ⟨b,baseRaw m i hb,c,baseRaw m i hc,h⟩

variable (k : Type v) [Field k]
lemma compat {P Q : AddSubmonoid (Character N)} (h : P ≤ Q) :
    (inclusion k Q).toRingHom.comp
      (mapDomainAlgHom k k (AddSubmonoid.inclusion h)).toRingHom =
    (inclusion k P).toRingHom := by
  exact congrArg AlgHom.toRingHom
    (mapDomainAlgHom_comp (R := k) (A := k) (AddSubmonoid.inclusion h) Q.subtype).symm

set_option maxHeartbeats 900000 in
theorem normalization : MonomialSpec.normalization.{u,v,t} := by
  intro N _ hl σ hs r m i k _ K _ _ _ A S G
  let P := raw m i
  let B := MonoidRing k S
  let L := Laurent k (Character N)
  let F := (inclusion k P).toRingHom
  let H := (inclusion k S).toRingHom
  let := (G.comp F).toAlgebra
  let := (G.comp H).toAlgebra
  have hg := geometry hl hs m i
  have : IsFractionRing B K := TOR01.fractions hl hg.2.1 k K
  have hn : IsIntegrallyClosed B := (TOR01.normal hl hg.2.1 k).2
  let J := (mapDomainAlgHom k k (AddSubmonoid.inclusion (rawLe m i))).toRingHom
  have eq : H.comp J = F := compat k (rawLe m i)
  refine ⟨?_,hn,fun z => ⟨?_,?_⟩⟩
  · have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective _ _).mpr
      ((IsFractionRing.injective L K).comp (inclusion_injective k P))
    let := (G.comp (inclusion k (chartMonoid σ)).toRingHom).toAlgebra
    have := TOR01.fractions hl hs k K
    let D := (mapDomainAlgHom k k (AddSubmonoid.inclusion (baseRaw m i))).toRingHom
    have hd (x) : G (F (D x)) = G (inclusion k (chartMonoid σ) x) :=
      congrArg G (DFunLike.congr_fun (compat k (baseRaw m i)) x)
    apply IsFractionRing.of_field
    intro z
    obtain ⟨x,y,_,hz⟩ := IsFractionRing.div_surjective (MonoidRing k (chartMonoid σ)) z
    refine ⟨D x,D y,?_⟩
    change z = G (F (D x)) / G (F (D y))
    rw [hd,hd]
    exact hz.symm
  · intro hz
    have he : (algebraMap B K).comp J = (RingHom.id K).comp (algebraMap A K) :=
      congrArg (G.comp ·) eq
    have h : IsIntegral B z := hz.map_of_comp_eq J (RingHom.id K) he
    exact (isIntegrallyClosed_iff K).mp hn h
  · rintro ⟨f,rfl⟩
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero,map_zero]; exact isIntegral_zero
    | add x y hx hy => rw [map_add,map_add]; exact hx.add hy
    | single a c =>
      obtain ⟨n,hn',ha⟩ := (hg.2.2.1 a).mp a.property
      apply IsIntegral.of_pow hn'
      rw [inclusion_single,← map_pow,single_pow]
      have he : G (single (n • (a : Character N)) (c^n)) =
          algebraMap A K (single (⟨_,ha⟩ : P) (c^n)) :=
        congrArg G (inclusion_single k P ⟨_,ha⟩ (c^n)).symm
      rw [he]
      exact isIntegral_algebraMap

lemma incGen : inclusion k (chartMonoid σ) (gen m i k) = chi k (m i).val :=
  inclusion_single k _ _ _

lemma fractions_mem (x : MonoidRing k (chartMonoid σ)) (hx : x ∈ center m k) :
    inclusion k (chartMonoid σ) x * chi k (-(m i).val) ∈
      (inclusion k (raw m i)).toRingHom.range := by
  let R := (inclusion k (raw m i)).toRingHom.range
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨j,rfl⟩ := h
    rw [incGen, ← chi_add]
    have hj : diff m i j ∈ raw m i :=
      AddSubmonoid.subset_closure (Or.inr (Set.mem_range_self j))
    exact ⟨single ⟨_,hj⟩ 1, inclusion_single k _ _ _⟩
  | zero => rw [map_zero,zero_mul]; exact R.zero_mem
  | add x y _ _ hx hy => rw [map_add,add_mul]; exact R.add_mem hx hy
  | smul c x _ hx =>
    rw [smul_eq_mul,map_mul,mul_assoc]
    exact R.mul_mem ⟨_,DFunLike.congr_fun (compat k (baseRaw m i)) c⟩ hx

set_option maxHeartbeats 1200000 in
theorem ordinary : MonomialSpec.ordinary.{u,v} := by
  intro N _ σ r m i k _ A B
  let a := gen m i k
  let D := Localization.Away a
  let I := center m k
  let L := Laurent k (Character N)
  let g := (inclusion k (chartMonoid σ)).toRingHom
  have ga : g a = chi k (m i).val := incGen m i k
  have hu : IsUnit (g a) := ga.symm ▸ chi_isUnit k _
  have units : ∀ y : Submonoid.powers a, IsUnit (g y.val) := by
    rintro ⟨_,n,rfl⟩
    rw [map_pow]
    exact hu.pow _
  let G : D →+* L := IsLocalization.lift units
  have hg (x : A) : G (algebraMap A D x) = g x := IsLocalization.lift_eq units _
  have inj : Function.Injective G := by
    apply (IsLocalization.lift_injective_iff units).mpr
    intro x y
    exact ⟨fun h => by rw [← hg,← hg,h],
      fun h => congrArg _ (inclusion_injective k (chartMonoid σ) h)⟩
  let F := G.comp B.val.toRingHom
  let q (x : I) := IsLocalization.mk' D x.val (⟨a,Submonoid.mem_powers a⟩ : Submonoid.powers a)
  have he (x : I) : G (q x) = g x.val * chi k (-(m i).val) := by
    apply hu.mul_right_cancel
    rw [← hg a, ← map_mul, show q x * algebraMap A D a = algebraMap A D x.val from
      IsLocalization.mk'_spec D x.val (⟨a,Submonoid.mem_powers a⟩ : Submonoid.powers a),
      hg,hg,ga,mul_assoc,← chi_add,neg_add_cancel,chi_zero,mul_one]
  refine ⟨F,fun x y h => Subtype.ext (inj h),RingHom.ext hg,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨x,hx⟩,rfl⟩
    let R := (inclusion k (raw m i)).toRingHom.range
    change G x ∈ R
    change x ∈ Algebra.adjoin A (Set.range q) at hx
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      obtain ⟨b,rfl⟩ := h
      rw [he]
      exact fractions_mem m i k b.val b.property
    | algebraMap x =>
      rw [hg]
      exact ⟨_,DFunLike.congr_fun (compat k (baseRaw m i)) x⟩
    | add _ _ _ _ hx hy => rw [map_add]; exact R.add_mem hx hy
    | mul _ _ _ _ hx hy => rw [map_mul]; exact R.mul_mem hx hy
  · have base (b : chartMonoid σ) (c : k) : single b.val c ∈ F.range :=
      ⟨algebraMap A B (single b c),(hg _).trans (inclusion_single k _ _ _)⟩
    have mon (b : Character N) (hb : b ∈ raw m i) : chi k b ∈ F.range := by
      induction hb using AddSubmonoid.closure_induction with
      | zero => rw [chi_zero]; exact F.range.one_mem
      | add x y _ _ hx hy => rw [chi_add]; exact F.range.mul_mem hx hy
      | mem b hb =>
        rcases hb with h | ⟨j,rfl⟩
        · exact base ⟨_,h⟩ 1
        let x : I := ⟨gen m j k,Ideal.subset_span (Set.mem_range_self j)⟩
        refine ⟨⟨q x,Algebra.subset_adjoin (Set.mem_range_self x)⟩,?_⟩
        change G (q x) = _
        rw [he,show g x.val = _ from incGen m j k,← chi_add,diff,sub_eq_add_neg]
    rintro _ ⟨x,rfl⟩
    change inclusion k (raw m i) x ∈ F.range
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact F.range.zero_mem
    | add _ _ hx hy => rw [map_add]; exact F.range.add_mem hx hy
    | single b c =>
      rw [inclusion_single]
      have h := F.range.mul_mem (base 0 c) (mon b.val b.property)
      change single (0 : Character N) c * single b.val 1 ∈ F.range at h
      rwa [single_mul_single,zero_add,mul_one] at h

lemma localizesAt (hs : RationalPolyhedral σ) (e : Character N)
    (he : e ∈ chartMonoid σ) (ht : τ = {x ∈ σ | extendCharacter N e x = 0}) :
    Localizes k σ τ e := by
  subst τ
  let T := chartMonoid {x ∈ σ | extendCharacter N e x = 0}
  have h : chartMonoid σ ≤ T := fun _ ha x hx => ha x hx.1
  let E : chartMonoid σ := ⟨e,he⟩
  let j := AddSubmonoid.inclusion h
  let F := (mapDomainAlgHom k k j).toRingHom
  let z := single E (1:k)
  let S := Submonoid.powers z
  have hneg : -e ∈ T := by
    intro x hx
    change 0 ≤ extendCharacter N (-e) x
    rw [map_neg,LinearMap.neg_apply,hx.2,neg_zero]
  let b : T := ⟨-e,hneg⟩
  have hu : IsUnit (F z) := by
    refine isUnit_iff_exists_inv.mpr ⟨single b 1,?_⟩
    change mapDomain j (single E (1:k)) * single b 1 = 1
    rw [mapDomain_single,single_mul_single,show j E + b = 0 from Subtype.ext (add_neg_cancel e),
      mul_one]
    rfl
  refine ⟨h,he,?_⟩
  let := F.toAlgebra
  change IsLocalization S (MonoidRing k T)
  constructor
  constructor
  · rintro ⟨_,n,rfl⟩
    change IsUnit (F (z ^ n))
    rw [map_pow]
    exact hu.pow _
  · apply clearDenoms F S
    intro a c
    obtain ⟨n,hn⟩ := Gordan.shift hs he a.val (fun x hx hz => a.property x ⟨hx,hz⟩)
    let d : chartMonoid σ := ⟨_,hn⟩
    refine ⟨(single d c,⟨z^n,n,rfl⟩),?_⟩
    change single a c * mapDomain j (single E (1:k) ^ n) = mapDomain j (single d c)
    rw [single_pow,one_pow,mapDomain_single,mapDomain_single,single_mul_single,mul_one,
      show a + j (n • E) = j d from Subtype.ext rfl]
  · intro a c eq
    have hj : Function.Injective j := fun _ _ e => Subtype.ext (congrArg (fun x : T => x.val) e)
    exact ⟨1,congrArg ((1 : S).val * ·) (mapDomain_injective (R := k) hj eq)⟩

lemma overlap (j : Fin r) (ht : τ ⊆ region m i) :
    τ ∩ region m j = {x ∈ τ | extendCharacter N (diff m i j) x = 0} := by
  ext x
  constructor
  · rintro ⟨hx,hj⟩
    have hi := ht hx
    refine ⟨hx,?_⟩
    rw [diff,map_sub,LinearMap.sub_apply,sub_eq_zero]
    exact le_antisymm ((minimum m j i x).mp (hj.2 i)) ((minimum m i j x).mp (hi.2 j))
  · rintro ⟨hx,he⟩
    have hi := ht hx
    rw [diff,map_sub,LinearMap.sub_apply,sub_eq_zero] at he
    refine ⟨hx,hi.1,fun l => (minimum m j l x).mpr ?_⟩
    rw [he]
    exact (minimum m i l x).mp (hi.2 l)

theorem gluing : MonomialSpec.gluing.{u,v} := by
  intro N _ hl σ hs r m i k _ δ
  have hr (j) := (geometry hl hs m j).2.1.1
  have ha (j) : diff m i j ∈ chartMonoid δ := fun _ hx => hx.2 j
  refine ⟨?_,fun j => localizesAt k (hr i) _ (ha j) (overlap m i j (Set.Subset.refl _)),?_,?_⟩
  · have h : chartMonoid σ ≤ chartMonoid δ := fun _ hm x hx => hm x hx.1
    let f := (mapDomainAlgHom k k (AddSubmonoid.inclusion h)).toRingHom
    let d (j) : chartMonoid δ := ⟨_,ha j⟩
    have frame (j) : f (gen m j k) = single (d j) (1:k) * f (gen m i k) := by
      let p := AddSubmonoid.inclusion h
      change mapDomain p (single (m j) (1:k)) =
        single (d j) 1 * mapDomain p (single (m i) (1:k))
      rw [mapDomain_single,mapDomain_single,single_mul_single,mul_one,
        show d j + p (m i) = p (m j) from Subtype.ext (sub_add_cancel _ _)]
    refine ⟨h,?_,?_,fun j => ⟨ha j,frame j⟩⟩
    · change mapDomain (AddSubmonoid.inclusion h) (single (m i) (1:k)) ≠ 0
      rw [mapDomain_single]
      exact single_ne_zero.mpr one_ne_zero
    · rw [center,Ideal.map_span]
      apply le_antisymm
      · apply Ideal.span_le.mpr
        rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
        exact Ideal.mem_span_singleton.mpr ⟨_,(frame j).trans (mul_comm _ _)⟩
      · exact Ideal.span_singleton_le_iff_mem _ |>.mpr
          (Ideal.subset_span ⟨_,Set.mem_range_self i,rfl⟩)
  · intro j l
    rw [← chi_add,diff,diff,diff,add_comm,sub_add_sub_cancel]
  · intro τ ht hi
    obtain ⟨ht',e,he,hz,hp⟩ := ConeDual.expose hl hs.1 ht
    have eq : τ = {x ∈ σ | extendCharacter N e x = 0} := by
      ext x
      exact ⟨fun hx => ⟨ConeDual.faceSub ht hx,hz _ hx⟩,
        fun hx => by_contra fun hn => (hp x ⟨hx.1,hn⟩).ne' hx.2⟩
    refine ⟨Set.inter_eq_self_of_subset_left hi,e,localizesAt k hs.1 e he eq,fun j =>
      ⟨localizesAt k (hr j) e (fun x hx => he x hx.1) ?_,
        localizesAt k ht' _ (fun x hx => ha j x (hi hx)) (overlap m i j hi)⟩⟩
    ext x
    rw [eq]
    exact ⟨fun hx => ⟨hx.2,hx.1.2⟩,fun hx => ⟨⟨hx.1.1,hx.2⟩,hx.1⟩⟩


private lemma factorRange {A B L : Type*} [CommRing A] [CommRing B] [CommRing L]
    (f : A →+* L) (g : B →+* L) (hg : Function.Injective g)
    (h : Set.range f ⊆ Set.range g) : ∃ φ : A →+* B, g.comp φ = f := by
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hg)
  let d : A →+* g.range := f.codRestrict g.range (fun x => h (Set.mem_range_self x))
  refine ⟨e.symm.toRingHom.comp d,RingHom.ext fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (d x))

set_option maxHeartbeats 800000 in
/-- The normalization criterion directly over the Rees chart, with its base map. -/
theorem chartNormalization (hl : IsLattice N) (hs : IsCone σ)
    (K : Type t) [Field K] [Algebra (Laurent k (Character N)) K]
    [IsFractionRing (Laurent k (Character N)) K] :
    let B := chartAlgebra (center m k) (gen m i k)
    let S := chartMonoid (region m i)
    let G := algebraMap (Laurent k (Character N)) K
    ∃ F : B →+* Laurent k (Character N),
      F.comp (algebraMap (MonoidRing k (chartMonoid σ)) B) =
        (inclusion k (chartMonoid σ)).toRingHom ∧
      letI := (G.comp F).toAlgebra
      IsFractionRing B K ∧ ∀ z : K, IsIntegral B z ↔
        ∃ f : MonoidRing k S, G (inclusion k S f) = z := by
  intro B S G
  obtain ⟨F,hF,hbase,h⟩ := ordinary m i k
  let A := MonoidRing k (raw m i)
  let J := (inclusion k (raw m i)).toRingHom
  obtain ⟨p,hp⟩ := factorRange F J (inclusion_injective k _) h.le
  obtain ⟨q,hq⟩ := factorRange J F hF h.ge
  refine ⟨F,hbase,?_⟩
  let := (G.comp F).toAlgebra
  let := (G.comp J).toAlgebra
  obtain ⟨hf,_,hn⟩ := normalization hl hs m i k K
  have : IsFractionRing A K := hf
  have : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    ((IsFractionRing.injective (Laurent k (Character N)) K).comp hF)
  refine ⟨?_,fun z => (Iff.trans ?_ (hn z))⟩
  · apply IsFractionRing.of_field
    intro z
    obtain ⟨x,y,_,hz⟩ := IsFractionRing.div_surjective A z
    refine ⟨q x,q y,?_⟩
    change z = G ((F.comp q) x) / G ((F.comp q) y)
    rw [hq]
    exact hz.symm
  · exact ⟨fun hz => hz.map_of_comp_eq p (RingHom.id K) (congrArg (G.comp ·) hp),
      fun hz => hz.map_of_comp_eq q (RingHom.id K) (congrArg (G.comp ·) hq)⟩

end GeoVolumeTwo.MonomialBlowup
