import Mathlib.RingTheory.ZariskisMainTheorem
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ExceptionalConormal
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ConormalAffineSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularEmbeddingDualizingSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Specs.SchemeFoundations.ConormalDifferentialSequence
open SchemeFoundations.LineBundleSpecs (unit)
open SchemeFoundations.ConormalAffineSections
open scoped AlgebraicGeometry

universe u
noncomputable section
namespace GeoVolumeTwo.ExceptionalConormal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 1800
variable {Z W : Scheme.{u}} (i : Z ⟶ W) [IsClosedImmersion i]
  (e : conormal i ≅ unit Z)

open SchemeFoundations.RegularEmbeddingDualizingSheaf
  (conormalClassLinear conormalSection_restrict)

/-- The image of a local equation in a chosen trivialization of the conormal. -/
def weight (U : W.Opens) (a : RingHom.ker (i.app U).hom) : Γ(Z, i ⁻¹ᵁ U) :=
  e.hom.app _ (conormalSection i U a)

theorem weight_mul (U : W.Opens) (a : RingHom.ker (i.app U).hom) (r : Γ(W,U)) :
    weight i e U (r • a) = i.app U r * weight i e U a := by
  have h : conormalSection i U (r • a) = i.app U r • conormalSection i U a :=
    map_smul (conormalClassLinear i U) r a
  unfold weight
  rw [h]
  exact map_smul (e.hom.val.app (op (i ⁻¹ᵁ U))).hom (i.app U r) (conormalSection i U a)

theorem weight_res {U V : W.Opens} (j : V ⟶ U)
    (a : RingHom.ker (i.app U).hom) (b : RingHom.ker (i.app V).hom)
    (hb : b.val = W.presheaf.map j.op a.val) :
    Z.presheaf.map ((Opens.map i.base).map j).op (weight i e U a) = weight i e V b := by
  unfold weight
  rw [← conormalSection_restrict i j a b hb]
  exact (PresheafOfModules.naturality_apply e.hom.val _ _).symm

theorem weight_unit (U : W.affineOpens) (a : RingHom.ker (i.app U.1).hom)
    (ha : RingHom.ker (i.app U.1).hom = Ideal.span {a.val}) :
    IsUnit (weight i e U.1 a) := by
  let t : Γ(unit Z, i ⁻¹ᵁ U.1) := (1 : Γ(Z,i ⁻¹ᵁ U.1))
  let b := conormalAffineSections i U
  obtain ⟨r, hr⟩ := Ideal.toCotangent_surjective (RingHom.ker (i.app U.1).hom)
    (b.hom (e.inv.app _ t))
  have he : conormalSection i U.1 r = e.inv.app _ t := by
    apply (ConcreteCategory.bijective_of_isIso b.hom).1
    exact (conormalAffineSections_quotient i U r).trans hr
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (ha ▸ r.property :
    r.val ∈ Ideal.span {a.val})
  have h : r = s • a := Subtype.ext (hs.trans (mul_comm _ _))
  have h1 : weight i e U.1 r = 1 := by
    unfold weight
    rw [he]
    exact ConcreteCategory.congr_hom (congrArg (fun g : unit Z ⟶ unit Z =>
      g.app (i ⁻¹ᵁ U.1)) e.inv_hom_id) t
  rw [h, weight_mul, mul_comm] at h1
  exact IsUnit.of_mul_eq_one _ h1

variable (h : Γ(W,⊤)) (t : ℕ)

/-- On this affine open the global function h has the form aᵗq for a generator a of the ideal. -/
structure Chart (U : W.affineOpens) where
  a : RingHom.ker (i.app U.1).hom
  gen : RingHom.ker (i.app U.1).hom = Ideal.span {a.val}
  q : Γ(W,U.1)
  eqn : W.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op h = a.val ^ t * q

variable {i h t} {U V : W.affineOpens}

def Chart.value (C : Chart i h t U) : Γ(Z,i ⁻¹ᵁ U.1) :=
  weight i e U.1 C.a ^ t * i.app U.1 C.q

theorem Chart.same [IsDomain Γ(W,U.1)] (C D : Chart i h t U) (ha : C.a.val ≠ 0) :
    C.value e = D.value e := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp
    (C.gen ▸ D.a.property : D.a.val ∈ Ideal.span {C.a.val})
  have hq := C.eqn.symm.trans D.eqn
  rw [hr, mul_pow, mul_assoc] at hq
  have hd : D.a = r • C.a := Subtype.ext (hr.trans (mul_comm _ _))
  unfold value
  rw [mul_left_cancel₀ (pow_ne_zero _ ha) hq, hd, weight_mul, mul_pow,
    map_mul, map_pow]
  ac_rfl

def Chart.res (C : Chart i h t U) (j : V.1 ⟶ U.1) : Chart i h t V := by
  have gen : RingHom.ker (i.app V.1).hom =
      Ideal.span {W.presheaf.map j.op C.a.val} := by
    rw [← i.ker_apply V, ← i.ker.map_ideal' (U := V) (V := U) j.op, i.ker_apply]
    simp only [
      C.gen, Ideal.map_span, Set.image_singleton]
  refine ⟨⟨_, gen.symm ▸ Ideal.subset_span (Set.mem_singleton _)⟩, gen,
    W.presheaf.map j.op C.q, ?_⟩
  · have hh := congrArg (W.presheaf.map j.op) C.eqn
    rw [map_mul, map_pow, ← CommRingCat.comp_apply, ← Functor.map_comp] at hh
    exact hh

theorem Chart.value_res (C : Chart i h t U) (j : V.1 ⟶ U.1) :
    Z.presheaf.map ((Opens.map i.base).map j).op (C.value e) =
      (C.res (V := V) j).value e := by
  unfold value
  rw [map_mul, map_pow, weight_res i e j C.a (C.res (V := V) j).a rfl]
  exact congrArg (_ * ·) (ConcreteCategory.congr_hom (i.naturality j.op) C.q).symm


/-- The product of q with the t-th power of the weight is independent of the
local equation. Glue these products on the divisor, including its nilpotents. -/
theorem glue [IsIntegral W] [W.IsSeparated]
    (ht : 0 < t) (hh : h ≠ 0)
    (hc : ∀ x : W, ∃ U : W.affineOpens, x ∈ U.1 ∧ Nonempty (Chart i h t U)) :
    ∃ s : Γ(Z,⊤), ∀ (U : W.affineOpens) (_ : Nonempty U.1) (C : Chart i h t U),
      Z.presheaf.map (homOfLE (le_top : i ⁻¹ᵁ U.1 ≤ ⊤)).op s = C.value e := by
  let J := Σ U : W.affineOpens, {C : Chart i h t U // Nonempty U.1}
  let O : J → Z.Opens := fun j => i ⁻¹ᵁ j.1.1
  have cov : (⊤ : Z.Opens) ≤ iSup O := by
    intro z _
    obtain ⟨U, hu, ⟨C⟩⟩ := hc (i z)
    exact Opens.mem_iSup.mpr ⟨⟨U, ⟨C, ⟨⟨_, hu⟩⟩⟩⟩, hu⟩
  have compat : TopCat.Presheaf.IsCompatible Z.presheaf O (fun j => j.2.1.value e) := by
    rintro ⟨U,C,hU⟩ ⟨V,D,hV⟩
    let T : W.affineOpens := ⟨U.1 ⊓ V.1, U.2.inf V.2⟩
    let l : T.1 ⟶ U.1 := homOfLE inf_le_left
    let r : T.1 ⟶ V.1 := homOfLE inf_le_right
    have : Nonempty T.1 := ⟨⟨genericPoint W,
      (genericPoint_spec W).mem_open_set_iff U.1.isOpen |>.mpr (by simpa using hU),
      (genericPoint_spec W).mem_open_set_iff V.1.isOpen |>.mpr (by simpa using hV)⟩⟩
    refine (C.value_res (V := T) e l).trans (Eq.trans ?_ (D.value_res (V := T) e r).symm)
    apply Chart.same
    intro hz
    apply hh
    apply map_injective_of_isIntegral W (homOfLE (le_top : T.1 ≤ ⊤))
    rw [(C.res (V := T) l).eqn, hz, zero_pow ht.ne', zero_mul, map_zero]
  obtain ⟨s,hs,_⟩ := Z.sheaf.existsUnique_gluing' O ⊤ (fun _ => homOfLE le_top)
    cov _ compat
  exact ⟨s,fun U hU C => hs ⟨U,C,hU⟩⟩
/-- Incomparability for the integral map on global sections identifies the
two images in the affine spectrum whenever the points specialize in one fibre. -/
theorem constantAlong {X : Scheme.{u}} [IsAffine X] (p : Z ⟶ X) [UniversallyClosed p]
    {y x : Z} (hy : y ⤳ x) (hp : p y = p x) (s : Γ(Z,⊤)) :
    y ∈ Z.basicOpen s ↔ x ∈ Z.basicOpen s := by
  let : Algebra Γ(X,⊤) Γ(Z,⊤) := p.appTop.hom.toAlgebra
  have : Algebra.IsIntegral Γ(X,⊤) Γ(Z,⊤) := ⟨isIntegral_appTop_of_universallyClosed p⟩
  have he : Z.toSpecΓ y = Z.toSpecΓ x := by
    have hle := (PrimeSpectrum.le_iff_specializes _ _).mpr (hy.map Z.toSpecΓ.continuous)
    by_contra hn
    have hlt : (Z.toSpecΓ y).asIdeal < (Z.toSpecΓ x).asIdeal := lt_of_le_of_ne hle (fun eq => hn (PrimeSpectrum.ext eq))
    apply (Ideal.IsIntegral.under_lt_under (R := Γ(X,⊤)) hlt).ne
    have h : (Z.toSpecΓ ≫ Spec.map p.appTop) y = (Z.toSpecΓ ≫ Spec.map p.appTop) x := by
      rw [← Scheme.toSpecΓ_naturality, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hp]
    exact congrArg PrimeSpectrum.asIdeal h
  rw [← Z.toSpecΓ_preimage_basicOpen]
  change Z.toSpecΓ y ∈ PrimeSpectrum.basicOpen s ↔ Z.toSpecΓ x ∈ PrimeSpectrum.basicOpen s
  rw [he]

theorem Chart.open_value (C : Chart i h t U) :
    Z.basicOpen (C.value e) = i ⁻¹ᵁ W.basicOpen C.q := by
  rw [Chart.value, Z.basicOpen_mul,
    Z.basicOpen_of_isUnit ((weight_unit i e U C.a C.gen).pow t),
    i.preimage_basicOpen, inf_eq_right.mpr (Z.basicOpen_le _)]

/-- A global function divisible by the t-th power of the divisor ideal,
with a leading coefficient which vanishes under specialization. -/
def Witness (i : Z ⟶ W) [IsClosedImmersion i] : Prop :=
  ∃ (h : Γ(W,⊤)) (t : ℕ), h ≠ 0 ∧ 0 < t ∧
    (∀ x : W, ∃ U : W.affineOpens, x ∈ U.1 ∧ Nonempty (Chart i h t U)) ∧
    ∃ (U : W.affineOpens) (C : Chart i h t U) (y x : Z),
      y ⤳ x ∧ i x ∈ U.1 ∧ i y ∈ W.basicOpen C.q ∧ i x ∉ W.basicOpen C.q

theorem obstruction_of_witness [IsIntegral W] [W.IsSeparated]
    {X : Scheme.{u}} [IsAffine X] (p : Z ⟶ X) [UniversallyClosed p]
    (hp : ∀ y x : Z, p y = p x) (hw : Witness i) :
    ¬ Nonempty (conormal i ≅ unit Z) := by
  rintro ⟨e⟩
  obtain ⟨h,t,hh,ht,hc,U,C,y,x,hy,hx,hg,hz⟩ := hw
  obtain ⟨s,hs⟩ := glue e ht hh hc
  have ho := congrArg (fun a : Γ(Z,i ⁻¹ᵁ U.1) => Z.basicOpen a) (hs U ⟨⟨_,hx⟩⟩ C)
  dsimp only at ho
  rw [Z.basicOpen_res, C.open_value] at ho
  have hys : y ∈ Z.basicOpen s := (show y ∈ (i ⁻¹ᵁ U.1 ⊓ Z.basicOpen s : Z.Opens)
    from ho.ge hg).2
  exact hz (show x ∈ i ⁻¹ᵁ W.basicOpen C.q from
    ho.le ⟨hx,(constantAlong p hy (hp y x) s).mp hys⟩)

section Algebra
open AdvCommAlg.Normality IsDiscreteValuationRing
open scoped ENat
variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

omit [IsIntegrallyClosed R] in
theorem minHeight {a : R} (ha : a ≠ 0) {P : Ideal R}
    (hp : P ∈ (Ideal.span {a}).minimalPrimes) : P.height = 1 := by
  refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hp)
    ((Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr ha)).trans (Ideal.height_mono hp.1.2))

/-- Test divisibility by a power of a nonzero element at its minimal primes.
At every other height-one prime the denominator is a unit. -/
theorem dvd_of_minimal {a b : R} (ha : a ≠ 0) (t : ℕ)
    (h : ∀ p : PrimeSpectrum R, p.asIdeal ∈ (Ideal.span {a}).minimalPrimes →
      algebraMap R (Localization.AtPrime p.asIdeal) a ^ t ∣
      algebraMap R (Localization.AtPrime p.asIdeal) b) : a ^ t ∣ b := by
  by_cases hu : IsUnit a
  · exact (hu.pow t).dvd
  have hn := (RegDepth.normal_iff_integrallyClosed R).mpr inferInstance
  have hd : 0 < ringKrullDim R := by
    obtain ⟨M, hm, he⟩ := Ideal.exists_le_maximal (Ideal.span {a})
      (mt Ideal.span_singleton_eq_top.mp hu)
    have hm0 : M.height ≠ 0 := by
      rw [Ne, Ideal.height_eq_zero_iff_eq_bot]
      intro H
      exact ha (Ideal.span_singleton_eq_bot.mp (le_bot_iff.mp (H ▸ he)))
    exact lt_of_lt_of_le (WithBot.coe_lt_coe.mpr (pos_of_ne_zero hm0))
      (Ideal.height_le_ringKrullDim_of_isPrime (I := M))
  let K := FractionRing R
  let f := algebraMap R K
  have hne : f (a ^ t) ≠ 0 := fun he => pow_ne_zero t ha ((IsFractionRing.injective R K) (he.trans (map_zero f).symm))
  have hm : f b / f (a ^ t) ∈ (algebraMap R K).range := by
    rw [RegDepth.heightOne_intersection_eq R K hn hd]
    simp only [Subring.mem_iInf]
    intro p hp
    let L := Localization.AtPrime p.asIdeal
    have dvd : algebraMap R L a ^ t ∣ algebraMap R L b := by
      by_cases hx : a ∈ p.asIdeal
      · apply h
        apply Ideal.mem_minimalPrimes_of_height_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
        rw [hp]
        exact Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_iff_ne_zero.mpr ha)
      exact (((IsLocalization.AtPrime.isUnit_to_map_iff L p.asIdeal a).mpr hx).pow t).dvd
    obtain ⟨c,hc⟩ := dvd
    rw [← map_pow] at hc
    have he := congrArg (atPrimeToFractionField R K p) hc
    rw [map_mul, atPrimeToFractionField_algebraMap, atPrimeToFractionField_algebraMap] at he
    exact ⟨c, (div_eq_iff hne).mpr (he.trans (mul_comm _ _)) |>.symm⟩
  obtain ⟨c,hc⟩ := hm
  refine ⟨c, IsFractionRing.injective R K ?_⟩
  rw [map_mul, mul_comm]
  exact (div_eq_iff hne).mp hc.symm

theorem localOrders {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (p : PrimeSpectrum R)
    (hp : p.asIdeal ∈ (Ideal.span {a}).minimalPrimes) (hbp : b ∈ p.asIdeal) :
    ∃ z e : ℕ, 0 < z ∧ 0 < e ∧ ∀ s t : ℕ,
      (t * z ≤ s * e → algebraMap R (Localization.AtPrime p.asIdeal) a ^ t ∣
        algebraMap R (Localization.AtPrime p.asIdeal) (b ^ s)) ∧
      (t * z = s * e → ∀ q : R, b ^ s = a ^ t * q → q ∉ p.asIdeal) := by
  let L := Localization.AtPrime p.asIdeal
  let f := algebraMap R L
  have : IsDiscreteValuationRing L := RegDepth.heightOne_dvr R
    ((RegDepth.normal_iff_integrallyClosed R).mpr inferInstance) p (minHeight ha hp)
  have val (x : R) (hx : x ≠ 0) (hm : x ∈ p.asIdeal) :
      ∃ n : ℕ, 0 < n ∧ ∀ k : ℕ, addVal L (f (x ^ k)) = ↑(k * n) := by
    have hne : addVal L (f x) ≠ ⊤ := mt addVal_eq_top_iff.mp
      (mt (IsLocalization.to_map_eq_zero_iff L p.asIdeal.primeCompl_le_nonZeroDivisors).mp hx)
    have hv := ENat.natCast_toNat hne
    refine ⟨(addVal L (f x)).toNat, Nat.pos_of_ne_zero (fun he => ?_), fun k => ?_⟩
    · have hzero : addVal L (f x) = 0 := by rw [← hv, he, Nat.cast_zero]
      exact (IsLocalization.AtPrime.isUnit_to_map_iff L p.asIdeal x |>.mp
        (addVal_eq_zero_iff.mp hzero)) hm
    · rw [map_pow, addVal_pow, nsmul_eq_mul, Nat.cast_mul, hv]
  obtain ⟨z,hz,hza⟩ := val a ha (hp.1.2 (Ideal.subset_span (Set.mem_singleton a)))
  obtain ⟨e,he,heb⟩ := val b hb hbp
  refine ⟨z,e,hz,he,fun s t => ⟨fun hle => ?_,fun heq q hq => ?_⟩⟩
  · rw [← map_pow, ← addVal_le_iff_dvd, hza, heb]
    exact_mod_cast hle
  · have hv := heb s
    rw [hq, map_mul, AddValuation.map_mul, hza, heq] at hv
    have hu : addVal L (f q) = 0 := by
      exact (ENat.add_right_injective_of_ne_top (ENat.natCast_ne_top _)) (hv.trans (add_zero _).symm)
    exact (IsLocalization.AtPrime.isUnit_to_map_iff L p.asIdeal q).mp (addVal_eq_zero_iff.mp hu)

end Algebra

/-- Maximize the ratio of the orders of a and b over all charts and components.
At a maximizing prime the quotient has order zero. -/
theorem powerComparison {J : Type u} [Finite J] (B : J → Type u)
    [∀ j, CommRing (B j)] [∀ j, IsDomain (B j)] [∀ j, IsNoetherianRing (B j)]
    [∀ j, IsIntegrallyClosed (B j)] (a b : ∀ j, B j)
    (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0) (hne : ∃ j, ¬ IsUnit (a j))
    (hv : ∀ j, ∀ p ∈ (Ideal.span {a j}).minimalPrimes, b j ∈ p) :
    ∃ s t : ℕ, 0 < s ∧ 0 < t ∧
      (∀ j, a j ^ t ∣ b j ^ s) ∧
      ∃ j, ∃ p ∈ (Ideal.span {a j}).minimalPrimes,
        ∀ q : B j, b j ^ s = a j ^ t * q → q ∉ p := by
  classical
  let T := Σ j, (Ideal.span {a j}).minimalPrimes
  have : ∀ j, Finite (Ideal.span {a j}).minimalPrimes := fun j =>
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).to_subtype
  let : Fintype T := Fintype.ofFinite _
  obtain ⟨j,hj⟩ := hne
  obtain ⟨p⟩ := Ideal.nonempty_minimalPrimes (mt Ideal.span_singleton_eq_top.mp hj)
  have : Nonempty T := ⟨⟨j,p⟩⟩
  choose z e hz he law using fun k : T => localOrders (ha k.1) (hb k.1)
    ⟨k.2.val,k.2.property.1.1⟩ k.2.property (hv k.1 _ k.2.property)
  obtain ⟨m,_,hm⟩ := Finset.univ.exists_max_image (fun k : T => (z k : ℚ) / e k)
    Finset.univ_nonempty
  refine ⟨z m,e m,hz m,he m,fun j => ?_,m.1,m.2.val,m.2.property,?_⟩
  · apply dvd_of_minimal (ha j)
    intro p hp
    let k : T := ⟨j,p.asIdeal,hp⟩
    have h := (div_le_div_iff₀ (by exact_mod_cast he k : (0:ℚ) < e k)
      (by exact_mod_cast he m : (0:ℚ) < e m)).mp (hm k (Finset.mem_univ k))
    apply (law k (z m) (e m)).1
    rw [mul_comm]
    exact_mod_cast h
  · exact (law m (z m) (e m)).2 (mul_comm _ _)


section Horizontal
variable {B : Type u} [CommRing B] [IsDomain B] [IsNoetherianRing B]

/-- Choose a specialization M of P and a prime Q below M avoiding the local
equation. Prime avoidance and the principal ideal theorem give Q of height one. -/
theorem horizontalPrime {a : B} (ha : a ≠ 0) {P : Ideal B}
    (hp : P ∈ (Ideal.span {a}).minimalPrimes) (hn : ¬ P.IsMaximal) :
    ∃ M Q : Ideal B, M.IsMaximal ∧ P ≤ M ∧ Q.IsPrime ∧ Q ≤ M ∧ Q ≠ ⊥ ∧ a ∉ Q := by
  classical
  have hpr := hp.1.1
  obtain ⟨M,hM,hpm⟩ := Ideal.exists_le_maximal P hpr.ne_top
  let S := (Ideal.finite_minimalPrimes_of_isNoetherianRing B (Ideal.span {a})).toFinset
  have mem : ∀ J, J ∈ S ↔ J ∈ (Ideal.span {a}).minimalPrimes := fun J =>
    Set.Finite.mem_toFinset _
  have av : ¬ (M : Set B) ⊆ ⋃ J ∈ (S : Set (Ideal B)), (J : Set B) := by
    intro he
    obtain ⟨J,hj,hle⟩ := (Ideal.subset_union_prime (f := id) P P
      (fun J hj _ _ => ((mem J).mp hj).1.1)).mp he
    have h' := (mem J).mp hj
    have hJM := hM.eq_of_le h'.1.1.ne_top hle
    exact hn ((show M = P from hJM.trans (le_antisymm
      (h'.2 hp.1 (hpm.trans hle)) (hpm.trans hle))) ▸ hM)
  obtain ⟨b,hb,hb'⟩ := Set.not_subset.mp av
  have havoid : ∀ J ∈ (Ideal.span {a}).minimalPrimes, b ∉ J := fun J hj h =>
    hb' (Set.mem_iUnion₂.mpr ⟨J,(mem J).mpr hj,h⟩)
  have hb0 : b ≠ 0 := fun e => havoid P hp (e.symm ▸ P.zero_mem)
  obtain ⟨Q,hq,hqm⟩ := Ideal.exists_minimalPrimes_le
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (show b ∈ M from hb)))
  refine ⟨M,Q,hM,hpm,hq.1.1,hqm,Ideal.ne_bot_of_height_eq_one (minHeight hb0 hq),?_⟩
  intro haq
  have := hq.1.1
  apply havoid Q _ (hq.1.2 (Ideal.subset_span (Set.mem_singleton _)))
  apply Ideal.mem_minimalPrimes_of_height_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haq))
  rw [minHeight hb0 hq]
  exact Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr ha)

variable {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra A B] [Algebra.FiniteType A B]

/-- A height-one point over the closed point cannot be maximal on this chart.
Otherwise it is isolated in the fibre. Zariski’s main theorem and normality
then identify the chart ring with the base ring, contradicting the height. -/
theorem notMaximal (hd : ringKrullDim A = 2)
    (hinj : Function.Injective (algebraMap A B))
    (hint : ∀ x : B, _root_.IsIntegral A x → ∃ y : A, algebraMap A B y = x)
    (p : PrimeSpectrum B) (hp : p.asIdeal.height = 1)
    (hc : p.asIdeal.comap (algebraMap A B) = IsLocalRing.maximalIdeal A) :
    ¬ p.asIdeal.IsMaximal := by
  intro hm
  let f := algebraMap A B
  have hd' : (IsLocalRing.maximalIdeal A).height = 2 := by
    apply WithBot.coe_injective (α := ℕ∞)
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hd]
    rfl
  have hm0 : IsLocalRing.maximalIdeal A ≠ ⊥ := by
    rw [Ne, ← Ideal.height_eq_zero_iff_eq_bot, hd']
    decide
  obtain ⟨a,ha,ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm0
  have hf : f a ≠ 0 := fun he => ha0 (hinj (he.trans (map_zero f).symm))
  let I := Ideal.span {f a}
  have hpI : p.asIdeal ∈ I.minimalPrimes := by
    have hx : a ∈ p.asIdeal.comap f := hc.symm ▸ ha
    apply Ideal.mem_minimalPrimes_of_height_le
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (show f a ∈ p.asIdeal from hx)))
    rw [hp]
    exact Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr hf)
  let S := I.minimalPrimes \ {p.asIdeal}
  let O := (⋃ J ∈ S, PrimeSpectrum.zeroLocus (J : Set B))ᶜ
  have ho : IsOpen O := ((Ideal.finite_minimalPrimes_of_isNoetherianRing B I).sdiff
    (t := {p.asIdeal}) |>.isClosed_biUnion (fun _ _ => PrimeSpectrum.isClosed_zeroLocus _)).isOpen_compl
  have hq : Algebra.QuasiFiniteAt A p.asIdeal := by
    apply Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber
    refine ⟨O,ho,?_⟩
    ext ⟨q,hq⟩
    change PrimeSpectrum.comap f q = PrimeSpectrum.comap f p at hq
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
    constructor
    · intro h
      have hx : a ∈ q.asIdeal.comap f := by
        rw [show q.asIdeal.comap f = p.asIdeal.comap f from congrArg PrimeSpectrum.asIdeal hq, hc]
        exact ha
      obtain ⟨J,hj,hjq⟩ := Ideal.exists_minimalPrimes_le (I := I)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (show f a ∈ q.asIdeal from hx)))
      by_cases he : J = p.asIdeal
      · exact PrimeSpectrum.ext (hm.eq_of_le q.isPrime.ne_top (he ▸ hjq)).symm
      exact (h (Set.mem_iUnion₂.mpr ⟨J,⟨hj,he⟩,hjq⟩)).elim
    · rintro rfl h
      obtain ⟨J,⟨hj,hne⟩,hle⟩ := Set.mem_iUnion₂.mp h
      exact hne (le_antisymm hle (hpI.2 hj.1 hle))
  obtain ⟨r,hr,hi,hs⟩ := Algebra.zariskisMainProperty_iff.mp
    (Algebra.ZariskisMainProperty.of_finiteType_of_weaklyQuasiFiniteAt (R := A) p.asIdeal)
  obtain ⟨c,rfl⟩ := hint r hi
  have hu : IsUnit c := by
    by_contra h
    apply hr
    change c ∈ p.asIdeal.comap (algebraMap A B)
    rw [hc]
    exact h
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨m,hx⟩ := hs x
    obtain ⟨y,hy⟩ := hint _ hx
    obtain ⟨d,hdc⟩ := (hu.pow m).exists_left_inv
    refine ⟨d * y, ?_⟩
    dsimp [f]
    rw [map_mul, hy, ← map_pow, ← mul_assoc, ← map_mul, hdc, map_one, one_mul]
  have he : (p.asIdeal.comap f).height = p.asIdeal.height :=
    (RingEquiv.ofBijective f ⟨hinj,sur⟩).height_comap _
  rw [hc,hp,hd'] at he
  exact (by decide : (2 : ℕ∞) ≠ 1) he
end Horizontal

open private genericIso from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
open private functionFieldIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus

section Birational
variable {X : Scheme.{u}} [IsIntegral X] [IsAffine X] [IsIntegral W]
  (f : W ⟶ X) [IsDominant f] [IsIso (f.stalkMap (genericPoint W))]
  (U : W.affineOpens) [Nonempty U.1]

def chartMap := f.appLE ⊤ U.1 (by simp)

theorem chartBirational [IsIntegrallyClosed Γ(X,⊤)] :
    let g := (chartMap f U).hom
    let _ := g.toAlgebra
    Function.Injective g ∧
    (∀ x : Γ(W,U.1), _root_.IsIntegral Γ(X,⊤) x → ∃ y, g y = x) ∧
    (∀ x : Γ(W,U.1), x ≠ 0 → ∃ y, y ≠ 0 ∧ x ∣ g y) := by
  intro g _
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X,trivial⟩⟩
  let K := W.functionField
  let e := functionFieldIso f
  let : Algebra Γ(X,⊤) K := (X.germToFunctionField ⊤ ≫ e.hom).hom.toAlgebra
  let : IsFractionRing Γ(X,⊤) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X ⊤ (isAffineOpen_top X)
  let eA : X.functionField ≃ₐ[Γ(X,⊤)] K :=
    { e.commRingCatIsoToRingEquiv with commutes' := fun _ => rfl }
  let : IsFractionRing Γ(X,⊤) K := IsFractionRing.of_algEquiv eA
  have comm : X.germToFunctionField ⊤ ≫ e.hom =
      chartMap f U ≫ W.germToFunctionField U.1 := by
    simp only [e, functionFieldIso, Iso.trans_hom, TopCat.Presheaf.stalkCongr_hom, asIso_hom,
      Scheme.germToFunctionField, chartMap, Scheme.Hom.appLE, Category.assoc]
    rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, f.germ_stalkMap,
      W.presheaf.germ_res]
  let j : Γ(W,U.1) →ₐ[Γ(X,⊤)] K :=
    { (W.germToFunctionField U.1).hom with
      commutes' := fun a => congrArg (fun g : Γ(X,⊤) ⟶ K => g a) comm.symm }
  have hj : Function.Injective j := W.germToFunctionField_injective _
  have hcomm (y) : j (g y) = algebraMap Γ(X,⊤) K y := j.commutes y
  refine ⟨fun a b hab => IsFractionRing.injective Γ(X,⊤) K
    ((hcomm a).symm.trans ((congrArg j hab).trans (hcomm b))), ?_, ?_⟩
  · intro x hx
    obtain ⟨a,ha⟩ := (isIntegrallyClosed_iff (R := Γ(X,⊤)) K).mp inferInstance (hx.map j)
    exact ⟨a,hj ((hcomm a).trans ha)⟩
  · intro x hx
    obtain ⟨⟨a,c⟩,he⟩ := IsLocalization.surj (nonZeroDivisors Γ(X,⊤)) (j x)
    change j x * algebraMap Γ(X,⊤) K c.val = algebraMap Γ(X,⊤) K a at he
    have eq : g a = x * g c.val := hj (by rw [map_mul,hcomm,hcomm,he])
    refine ⟨a,fun hz => ?_,g c.val,eq⟩
    rw [hz,map_zero] at eq
    have hc := (mul_eq_zero.mp eq.symm).resolve_left hx
    exact mem_nonZeroDivisors_iff_ne_zero.mp c.property (IsFractionRing.injective Γ(X,⊤) K
      (by rw [← hcomm,hc,map_zero,map_zero]))
end Birational


/-- For each component take a nonzero base numerator vanishing along Q.
Their product forces every possible leading quotient to vanish at the
corresponding specialization M, since the local equation lies outside Q. -/
theorem chooseFunction {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    {J : Type u} [Finite J] (B : J → Type u)
    [∀ j, CommRing (B j)] [∀ j, IsDomain (B j)] [∀ j, IsNoetherianRing (B j)]
    [∀ j, IsIntegrallyClosed (B j)] (g : ∀ j, R →+* B j)
    (inj : ∀ j, Function.Injective (g j))
    (num : ∀ j, ∀ x : B j, x ≠ 0 → ∃ y, y ≠ 0 ∧ x ∣ g j y)
    (a : ∀ j, B j) (ha : ∀ j, a j ≠ 0) (hne : ∃ j, ¬ IsUnit (a j))
    (hc : ∀ j, ∀ p ∈ (Ideal.span {a j}).minimalPrimes,
      p.comap (g j) = IsLocalRing.maximalIdeal R ∧ ¬ p.IsMaximal) :
    ∃ (u : R) (s t : ℕ), u ≠ 0 ∧ 0 < t ∧
      (∀ j, a j ^ t ∣ g j u ^ s) ∧
      ∃ j, ∃ P M : Ideal (B j), P.IsPrime ∧ M.IsPrime ∧ P ≤ M ∧ a j ∈ P ∧
        ∀ q : B j, g j u ^ s = a j ^ t * q → q ∉ P ∧ q ∈ M := by
  classical
  let T := Σ j, (Ideal.span {a j}).minimalPrimes
  have : ∀ j, Finite (Ideal.span {a j}).minimalPrimes := fun j =>
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).to_subtype
  let : Fintype T := Fintype.ofFinite _
  obtain ⟨j,hj⟩ := hne
  obtain ⟨p⟩ := Ideal.nonempty_minimalPrimes (mt Ideal.span_singleton_eq_top.mp hj)
  let k₀ : T := ⟨j,p⟩
  have get (k : T) : ∃ (M Q : Ideal (B k.1)) (y : R), y ≠ 0 ∧ M.IsPrime ∧
      k.2.val ≤ M ∧ Q.IsPrime ∧ Q ≤ M ∧ a k.1 ∉ Q ∧ g k.1 y ∈ Q := by
    obtain ⟨M,Q,hm,hle,hq,hqm,hne,hout⟩ := horizontalPrime (ha k.1) k.2.property
      (hc k.1 _ k.2.property).2
    obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨y,hy,hd⟩ := num k.1 x hx0
    exact ⟨M,Q,y,hy,hm.isPrime,hle,hq,hqm,hout,Q.mem_of_dvd hd hx⟩
  choose M Q y hy hm hle hq hqm hout hmem using get
  let u := ∏ k, y k
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ => hy k)
  have huq (k : T) : g k.1 u ∈ Q k := (Q k).mem_of_dvd
    (map_dvd _ (Finset.dvd_prod_of_mem y (Finset.mem_univ k))) (hmem k)
  have hum : u ∈ IsLocalRing.maximalIdeal R :=
    IsLocalRing.le_maximalIdeal (Ideal.comap_ne_top (g k₀.1) (hm k₀).ne_top)
      (show u ∈ (M k₀).comap (g k₀.1) from hqm k₀ (huq k₀))
  obtain ⟨s,t,hs,ht,hd,j,P,hP,hval⟩ := powerComparison B a (fun j => g j u) ha
    (fun j h => hu (inj j (h.trans (map_zero _).symm))) ⟨j,hj⟩
    (fun j p hp => show u ∈ p.comap (g j) from (hc j p hp).1.symm ▸ hum)
  let k : T := ⟨j,P,hP⟩
  refine ⟨u,s,t,hu,ht,hd,j,P,M k,hP.1.1,hm k,hle k,
    hP.1.2 (Ideal.subset_span (Set.mem_singleton _)),fun q he => ⟨hval q he, hqm k ?_⟩⟩
  have hv : g j u ^ s ∈ Q k := Ideal.pow_mem_of_mem _ (huq k) s hs
  rw [he] at hv
  exact ((hq k).mem_or_mem hv).resolve_left (fun h => hout k ((hq k).mem_of_pow_mem _ h))

section Geometry
variable (I : W.IdealSheafData) (U : W.affineOpens)

theorem memChart (p : PrimeSpectrum Γ(W,U.1)) : U.2.fromSpec p ∈ U.1 :=
  U.2.range_fromSpec.le ⟨p,rfl⟩

theorem chartBasic (p : PrimeSpectrum Γ(W,U.1)) (r : Γ(W,U.1)) :
    U.2.fromSpec p ∈ W.basicOpen r ↔ r ∉ p.asIdeal := by
  change p ∈ U.2.fromSpec ⁻¹ᵁ W.basicOpen r ↔ _
  rw [U.2.fromSpec_preimage_basicOpen]
  rfl

theorem chartSupport (p : PrimeSpectrum Γ(W,U.1)) :
    U.2.fromSpec p ∈ I.support ↔ I.ideal U ≤ p.asIdeal := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) (memChart U p),
    W.mem_zeroLocus_iff]
  simp only [chartBasic,not_not]
  rfl

theorem chartNonunit [Nonempty I.subscheme] {J : Type u} (V : J → W.affineOpens)
    (a : ∀ j, Γ(W,(V j).1)) (ha : ∀ j, I.ideal (V j) = Ideal.span {a j})
    (cov : ∀ x : W, ∃ j, x ∈ (V j).1) : ∃ j, ¬ IsUnit (a j) := by
  let x := I.subschemeι (Classical.arbitrary I.subscheme)
  obtain ⟨j,hj⟩ := cov x
  have hx : x ∈ I.support := I.range_subschemeι.le ⟨_,rfl⟩
  obtain ⟨p,hp⟩ := (V j).2.range_fromSpec.ge (show x ∈ ((V j).1 : Set W) from hj)
  have hle := (chartSupport I (V j) p).mp (hp.symm ▸ hx)
  rw [ha] at hle
  exact ⟨j,fun h => p.isPrime.ne_top (top_unique ((Ideal.span_singleton_eq_top.mpr h) ▸ hle))⟩

variable {X : Scheme.{u}} [IsAffine X] [IsLocalRing Γ(X,⊤)] (f : W ⟶ X)

theorem contraction (hc : ∀ x ∈ I.support, IsClosed ({f x} : Set X))
    (p : PrimeSpectrum Γ(W,U.1)) (hp : I.ideal U ≤ p.asIdeal) :
    p.asIdeal.comap (chartMap f U).hom = IsLocalRing.maximalIdeal Γ(X,⊤) := by
  have he : Spec.map (chartMap f U) = U.2.fromSpec ≫ f ≫ X.isoSpec.hom := by
    rw [← Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top X) U.2
      (by simp), IsAffineOpen.fromSpec_top, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  apply IsLocalRing.eq_maximalIdeal
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal (Spec.map (chartMap f U) p)).mp
  rw [he, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ← Set.image_singleton]
  exact X.isoSpec.hom.isClosedMap _ (hc _ ((chartSupport I U p).mpr hp))


theorem chartPair (p m : PrimeSpectrum Γ(W,U.1)) (hp : I.ideal U ≤ p.asIdeal)
    (hle : p ≤ m) (q : Γ(W,U.1)) (hq : q ∉ p.asIdeal) (hm : q ∈ m.asIdeal) :
    ∃ y x : I.subscheme, y ⤳ x ∧ I.subschemeι x ∈ U.1 ∧
      I.subschemeι y ∈ W.basicOpen q ∧ I.subschemeι x ∉ W.basicOpen q := by
  obtain ⟨y,hy⟩ := I.range_subschemeι.ge ((chartSupport I U p).mpr hp)
  obtain ⟨x,hx⟩ := I.range_subschemeι.ge ((chartSupport I U m).mpr (hp.trans hle))
  refine ⟨y,x,?_,?_,?_,?_⟩
  · apply (IsClosedImmersion.isClosedEmbedding I.subschemeι).isInducing.specializes_iff.mp
    rw [hy,hx]
    exact ((PrimeSpectrum.le_iff_specializes p m).mp hle).map U.2.fromSpec.continuous
  · rw [hx]; exact memChart U m
  · rw [hy,chartBasic]; exact hq
  · rw [hx,chartBasic]; exact not_not.mpr hm

set_option maxHeartbeats 800000 in
theorem witnessOnCover [IsIntegral W] [IsLocallyNoetherian W]
    [IsIntegral X] [IsIntegrallyClosed Γ(X,⊤)]
    [IsDominant f] [IsIso (f.stalkMap (genericPoint W))] [LocallyOfFiniteType f]
    [IsIso f.appTop] [Nonempty I.subscheme]
    (hn : Specs.SchemeFoundations.NormalSchemes.isNormal W)
    (hd : ringKrullDim Γ(X,⊤) = 2) (hc : ∀ x ∈ I.support, IsClosed ({f x} : Set X))
    {J : Type u} [Finite J] (V : J → W.affineOpens) [∀ j, Nonempty (V j).1]
    (a : ∀ j, Γ(W,(V j).1)) (ha : ∀ j, I.ideal (V j) = Ideal.span {a j})
    (ha0 : ∀ j, a j ≠ 0) (cov : ∀ x : W, ∃ j, x ∈ (V j).1) :
    Witness I.subschemeι := by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X,trivial⟩⟩
  let B (j : J) := Γ(W,(V j).1)
  let g (j : J) := (chartMap f (V j)).hom
  have : ∀ j, IsNoetherianRing (B j) := fun j => IsLocallyNoetherian.component_noetherian _
  have : ∀ j, IsIntegrallyClosed (B j) := fun j =>
    SchemeFoundations.NormalizationDominantFactorization.isIntegrallyClosed_sections hn _ (V j).2
  have bir := fun j => chartBirational f (V j)
  have cond (j : J) (P : Ideal (B j)) (hp : P ∈ (Ideal.span {a j}).minimalPrimes) :
      P.comap (g j) = IsLocalRing.maximalIdeal Γ(X,⊤) ∧ ¬ P.IsMaximal := by
    let p : PrimeSpectrum (B j) := ⟨P,hp.1.1⟩
    have he := contraction I (V j) f hc p ((ha j).le.trans hp.1.2)
    let : Algebra Γ(X,⊤) (B j) := (g j).toAlgebra
    have : Algebra.FiniteType Γ(X,⊤) (B j) :=
      f.finiteType_appLE (isAffineOpen_top X) (V j).2 (by simp)
    exact ⟨he,notMaximal hd (bir j).1 (bir j).2.1 p (minHeight (ha0 j) hp) he⟩
  obtain ⟨u,s,t,hu,ht,hdiv,j,P,M,hP,hM,hpm,hap,hq⟩ :=
    chooseFunction (fun j => ↥(B j)) g (fun j => (bir j).1) (fun j => (bir j).2.2)
      a ha0 (chartNonunit I V a ha cov) cond
  let h : Γ(W,⊤) := f.appTop u ^ s
  have h0 : h ≠ 0 := pow_ne_zero _ (fun he => hu
    ((ConcreteCategory.bijective_of_isIso f.appTop).1 (he.trans (map_zero _).symm)))
  choose q he using hdiv
  have gen (j) : RingHom.ker (I.subschemeι.app (V j).1).hom = Ideal.span {a j} :=
    (I.ker_subschemeι_app _).trans (ha j)
  let C (j : J) : Chart I.subschemeι h t (V j) :=
    { a := ⟨a j, (gen j).ge (Ideal.subset_span (Set.mem_singleton _))⟩
      gen := gen j
      q := q j
      eqn := by
        unfold h
        rw [map_pow]
        exact he j }
  refine ⟨h,t,h0,ht,?_,V j,C j,?_⟩
  · intro x
    obtain ⟨k,hk⟩ := cov x
    exact ⟨V k,hk,⟨C k⟩⟩
  · exact chartPair I (V j) ⟨P,hP⟩ ⟨M,hM⟩
      ((ha j).le.trans (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hap)))
      hpm (q j) (hq _ (he j)).1 (hq _ (he j)).2
end Geometry

set_option maxHeartbeats 800000 in
/-- The exceptional Cartier divisor obstruction in SUR-A06, paper.tex 919–950. -/
theorem obstruction : Specs.GeoVolumeTwo.ExceptionalConormal.obstruction.{u} := by
  intro A _ _ _ _ _ hd W f hf D hD hs
  have hm := hf.1
  have hi := (ExceptionalSet.punctured A hd f hm).1
  obtain ⟨hX,hW,hp,hb⟩ := hm
  obtain ⟨hdom,hiso⟩ := genericIso f hb
  have : W.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from f]
    infer_instance
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace f
  have : Nonempty (⊤ : (Spec A).Opens) := ⟨⟨IsLocalRing.closedPoint A,trivial⟩⟩
  let E := (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv
  have : IsLocalRing Γ(Spec A,⊤) := IsLocalRing.of_surjective' E.symm.toRingHom E.symm.surjective
  have : IsIntegrallyClosed Γ(Spec A,⊤) := IsIntegrallyClosed.of_equiv E.symm
  have hd' : ringKrullDim Γ(Spec A,⊤) = 2 := E.ringKrullDim.trans hd
  let I := D.val
  have same (z : I.subscheme) : (I.subschemeι ≫ f) z = IsLocalRing.closedPoint A :=
    hs _ (I.range_subschemeι.le ⟨z,rfl⟩)
  apply obstruction_of_witness (I.subschemeι ≫ f) (fun y x => (same y).trans (same x).symm)
  have hc : ∀ x ∈ I.support, IsClosed ({f x} : Set (Spec A)) := by
    intro x hx
    rw [hs x hx]
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal (IsLocalRing.closedPoint A)).mpr
      (IsLocalRing.maximalIdeal.isMaximal A)
  choose V hv a ha he using D.property
  obtain ⟨s,hs'⟩ := isCompact_univ.elim_finite_subcover (fun x => ((V x).1 : Set W))
    (fun x => (V x).1.isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hv x⟩)
  have : ∀ j : s, Nonempty (V j.val).1 := fun j => ⟨⟨j.val,hv j.val⟩⟩
  refine witnessOnCover I f hf.2 hd' hc (fun j : s => V j.val) (fun j => a j.val)
    (fun j => he j.val) (fun j => mem_nonZeroDivisors_iff_ne_zero.mp (ha j.val)) ?_
  intro x
  obtain ⟨j,hj,hx⟩ := Set.mem_iUnion₂.mp (hs' (Set.mem_univ x))
  exact ⟨⟨j,hj⟩,hx⟩

end GeoVolumeTwo.ExceptionalConormal
