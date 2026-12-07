import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PointBlowupColengthDescent
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowingUpRegularSurfacePoints
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineCoverCohomology
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.LocalRing.Length

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open IsLocalRing
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.PointBlowupColengthDescent

open Specs.SchemeFoundations.PointBlowupColengthDescent
open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints
open SchemeFoundations.BlowingUpRegularSurfacePoints
open AdvCommAlg.Normality (regularLocal_isDomain)

open private parameters_exist parameter_ne_zero parameter_prime other_not_dvd
  pull_centerSections_chart chart_aeval_surjective restrictRing_restrictRing
  onChart onChart_eq onChart_extended
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowingUpRegularSurfacePoints

noncomputable section

private abbrev res {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) :
    Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

private theorem res_comp_apply {X : Scheme.{u}} {U V W : X.Opens}
    (h : W ≤ V) (k : V ≤ U) (r : Γ(X, U)) :
    res h (res k r) = res (h.trans k) r :=
  restrictRing_restrictRing h k r

private abbrev baseMap {A : Type u} [CommRing A] [IsLocalRing A] (U : (Z A).Opens) :
    A →+* Γ(Z A, U) :=
  (((Z A).presheaf.map U.leTop.op).hom).comp
    (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (π A).appTop).hom)

private theorem res_baseMap {A : Type u} [CommRing A] [IsLocalRing A]
    {U V : (Z A).Opens} (h : V ≤ U) (r : A) :
    res h (baseMap U r) = baseMap V r :=
  res_comp_apply h le_top _

section Charts

variable {A : Type u} [CommRing A] [IsLocalRing A] {a : Bool → A}

/-- Coordinates identify the sections on a chart with the Rees chart ring. -/
private def chartIso (C : PointCharts A a) (b : Bool) :
    Γ(Z A, C.opens b) ≃+* B A a b :=
  ((Z A).presheaf.mapIso (eqToIso (C.immersion b).image_top_eq_opensRange).op ≪≫
    (C.immersion b).appIso ⊤ ≪≫ Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv

private theorem chartIso_baseMap (C : PointCharts A a) (b : Bool) (r : A) :
    chartIso C b (baseMap (C.opens b) r) = algebraMap A (B A a b) r := by
  let j := C.immersion b
  let e := Scheme.ΓSpecIso (CommRingCat.of (B A a b))
  change e.hom ((j.appIso ⊤).hom
    (res (le_of_eq j.image_top_eq_opensRange) (baseMap (C.opens b) r))) = _
  rw [res_baseMap]
  have hi := j.appLE_appIso_inv (U := ⊤) (V := ⊤) (by simp)
  have hh := congrArg (fun g : Γ(Z A, ⊤) ⟶ Γ(Z A, j ''ᵁ ⊤) =>
    g (centerSections A _ (π A) r)) hi
  change (j.appIso ⊤).inv (j.appTop (centerSections A _ (π A) r)) =
    baseMap (j ''ᵁ ⊤) r at hh
  rw [← hh, pull_centerSections_chart]
  exact ((j.appIso ⊤ ≪≫ e).commRingCatIsoToRingEquiv).apply_symm_apply _

private theorem chartIso_coordinate (C : PointCharts A a) (b : Bool) :
    chartIso C b (C.coordinate b) = C.ratio b := by
  let j := C.immersion b
  let e := Scheme.ΓSpecIso (CommRingCat.of (B A a b))
  change e.hom ((j.appIso ⊤).hom
    (res (le_of_eq j.image_top_eq_opensRange) (res (le_of_eq j.image_top_eq_opensRange.symm)
      ((j.appIso ⊤).inv (e.inv (C.ratio b)))))) = _
  rw [res_comp_apply]
  have h : res (le_refl (j ''ᵁ ⊤)) = RingHom.id _ := by
    change ((Z A).presheaf.map (𝟙 (op (j ''ᵁ ⊤)))).hom = _
    exact congrArg CommRingCat.Hom.hom ((Z A).presheaf.map_id _)
  rw [h, RingHom.id_apply]
  exact ((j.appIso ⊤ ≪≫ e).commRingCatIsoToRingEquiv).apply_symm_apply _

private theorem chart_polynomial (ha : IsParameterPair A a) (C : PointCharts A a) (b : Bool) :
    Function.Surjective (Polynomial.eval₂RingHom (baseMap (C.opens b)) (C.coordinate b)) := by
  have h (p : Polynomial A) :
      chartIso C b (Polynomial.eval₂RingHom (baseMap (C.opens b)) (C.coordinate b) p) =
        Polynomial.aeval (chartVariable ha b) p := by
    have he : (chartIso C b).toRingHom.comp
        (Polynomial.eval₂RingHom (baseMap (C.opens b)) (C.coordinate b)) =
        (Polynomial.aeval (chartVariable ha b)).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro r
        change chartIso C b ((Polynomial.C r).eval₂ (baseMap (C.opens b)) (C.coordinate b)) =
          Polynomial.aeval (chartVariable ha b) (Polynomial.C r)
        rw [Polynomial.eval₂_C, Polynomial.aeval_C]
        exact chartIso_baseMap C b r
      · change chartIso C b (Polynomial.X.eval₂ (baseMap (C.opens b)) (C.coordinate b)) =
          Polynomial.aeval (chartVariable ha b) Polynomial.X
        rw [Polynomial.eval₂_X, Polynomial.aeval_X, chartIso_coordinate]
        exact Subtype.ext ((C.ratio_val b).trans (chartVariable_val ha b).symm)
    exact RingHom.congr_fun he p
  intro z
  obtain ⟨p, hp⟩ := chart_aeval_surjective ha b (chartIso C b z)
  exact ⟨p, (chartIso C b).injective ((h p).trans hp)⟩

private theorem chart_clears_denominator (C : PointCharts A a) (b : Bool)
    (z : Γ(Z A, C.opens b)) :
    ∃ (n : ℕ) (r : A), baseMap (C.opens b) (a b ^ n) * z = baseMap (C.opens b) r := by
  let L := Localization.Away (a b)
  obtain ⟨n, r, hs⟩ := IsLocalization.Away.surj (a b) (chartIso C b z : L)
  refine ⟨n, r, (chartIso C b).injective ?_⟩
  simp only [map_mul, chartIso_baseMap]
  apply Subtype.ext
  change algebraMap A L (a b ^ n) * (chartIso C b z : L) = algebraMap A L r
  rw [map_pow, mul_comm]
  exact hs

private theorem chart_cover (C : PointCharts A a) : (⨆ b, C.opens b) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨b, hb⟩ := C.cover z
  exact Opens.mem_iSup.mpr ⟨b, hb⟩

private theorem chart_nonempty {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hd : ringKrullDim A = 2) {a : Bool → A} (ha : IsParameterPair A a)
    (C : PointCharts A a) (b : Bool) : Nonempty (C.opens b) := by
  letI := chart_domain hd ha b
  exact ⟨⟨C.immersion b (⊥ : PrimeSpectrum (B A a b)), ⟨_, rfl⟩⟩⟩

end Charts

/-- The structure map induces the isomorphism on global functions. -/
theorem globalFunctions : GlobalFunctionsStatement.{u} := by
  intro A _ _ hd
  obtain ⟨a, ha⟩ := parameters_exist hd
  obtain ⟨C⟩ := actualPointCharts ha
  letI : IsDomain A := regularLocal_isDomain A
  letI : IsIntegral (Z A) := (localSurface A hd).1
  have hbase : Function.Injective (centerSections A (Z A) (π A)) := by
    intro r s hrs
    have he := congrArg (fun v => chartIso C false (res le_top v)) hrs
    change chartIso C false (baseMap (C.opens false) r) =
      chartIso C false (baseMap (C.opens false) s) at he
    simp only [chartIso_baseMap] at he
    exact IsLocalization.injective (Localization.Away (a false))
      (powers_le_nonZeroDivisors_of_noZeroDivisors (parameter_ne_zero hd ha false))
      (congrArg Subtype.val he)
  refine ⟨hbase, fun f => ?_⟩
  have hl (b : Bool) : ∃ (n : ℕ) (r : A),
      centerSections A _ (π A) (a b ^ n) * f = centerSections A _ (π A) r := by
    obtain ⟨n, r, hr⟩ := chart_clears_denominator C b (res le_top f)
    letI := chart_nonempty hd ha C b
    refine ⟨n, r, map_injective_of_isIntegral (Z A) (homOfLE (C.opens b).leTop.le) ?_⟩
    change res le_top (_ * _) = _
    rw [map_mul]
    exact hr
  obtain ⟨n, r, hr⟩ := hl false
  obtain ⟨m, s, hs⟩ := hl true
  let g : A →+* Γ(Z A, ⊤) :=
    (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (π A).appTop)).hom
  change g (a false ^ n) * f = g r at hr
  change g (a true ^ m) * f = g s at hs
  have he : a true ^ m * r = a false ^ n * s := hbase (show g _ = g _ by
    rw [map_mul, map_mul, ← hr, ← hs, ← mul_assoc, ← mul_assoc, mul_comm (g (a true ^ m))])
  have hnd : ¬ a false ∣ a true ^ m := by
    intro h
    exact other_not_dvd hd ha false ((parameter_prime hd ha false).dvd_of_dvd_pow h)
  obtain ⟨r', hr'⟩ := (parameter_prime hd ha false).pow_dvd_of_dvd_mul_left n hnd
    (he.symm ▸ dvd_mul_right (a false ^ n) s)
  refine ⟨r', ?_⟩
  change g r' = f
  have hNZ : g (a false ^ n) ≠ 0 := fun h =>
    (pow_ne_zero n (parameter_ne_zero hd ha false)) (hbase (h.trans (map_zero g).symm))
  apply mul_left_cancel₀ hNZ
  rw [← map_mul, ← hr', hr]

section Overlap

variable {A : Type u} [CommRing A] [IsLocalRing A] {a : Bool → A}
variable (C : PointCharts A a)

private abbrev overlap : (Z A).Opens := C.opens false ⊓ C.opens true

private abbrev chartAffine (b : Bool) : (Z A).affineOpens :=
  ⟨C.opens b, isAffineOpen_opensRange (C.immersion b)⟩

private abbrev leftRes : Γ(Z A, C.opens false) →+* Γ(Z A, overlap C) :=
  res inf_le_left

private abbrev rightRes : Γ(Z A, C.opens true) →+* Γ(Z A, overlap C) :=
  res inf_le_right

/-- The overlap is additively the sum of the images of the two charts. -/
private theorem overlap_sum (ha : IsParameterPair A a)
    (hopen : (Z A).basicOpen (C.coordinate false) = overlap C)
    (hinv : leftRes C (C.coordinate false) * rightRes C (C.coordinate true) = 1)
    (w : Γ(Z A, overlap C)) :
    ∃ x y, leftRes C x + rightRes C y = w := by
  let W := overlap C
  letI : Algebra Γ(Z A, C.opens false) Γ(Z A, W) := (leftRes C).toAlgebra
  letI : IsLocalization.Away (C.coordinate false) Γ(Z A, W) :=
    (chartAffine C false).2.isLocalization_of_eq_basicOpen (C.coordinate false) (homOfLE inf_le_left) hopen.symm
  let t := leftRes C (C.coordinate false)
  let s := rightRes C (C.coordinate true)
  have ht (n : ℕ) : t ^ n * s ^ n = 1 := by rw [← mul_pow, hinv, one_pow]
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (C.coordinate false) w
  change w * t ^ n = leftRes C b at hb
  obtain ⟨p, rfl⟩ := chart_polynomial ha C false b
  have hw : w = leftRes C
      (Polynomial.eval₂RingHom (baseMap (C.opens false)) (C.coordinate false) p) * s ^ n := by
    rw [← hb, mul_assoc, ht, mul_one]
  rw [hw]
  clear hb hw w
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨x, y, hxy⟩ := hp
    obtain ⟨x', y', hxy'⟩ := hq
    refine ⟨x + x', y + y', ?_⟩
    simp only [map_add, add_mul, ← hxy, ← hxy']
    abel
  | monomial k r =>
    change ∃ x y, leftRes C x + rightRes C y = leftRes C
      ((Polynomial.monomial k r).eval₂ (baseMap (C.opens false)) (C.coordinate false)) * s ^ n
    simp only [Polynomial.eval₂_monomial,
      map_mul, map_pow, res_baseMap]
    by_cases h : n ≤ k
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨baseMap (C.opens false) r * C.coordinate false ^ j, 0, ?_⟩
      simp only [map_mul, map_pow, res_baseMap, map_zero, add_zero]
      rw [show t ^ (n + j) = t ^ j * t ^ n by rw [add_comm, pow_add]]
      rw [← mul_assoc, mul_assoc (baseMap W r * t ^ j), ht, mul_one]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge h))
      refine ⟨0, baseMap (C.opens true) r * C.coordinate true ^ j, ?_⟩
      simp only [map_mul, map_pow, res_baseMap, map_zero, zero_add]
      change baseMap W r * s ^ j = (baseMap W r * t ^ k) * s ^ (k + j)
      rw [pow_add, mul_assoc, ← mul_assoc (t ^ k), ht, one_mul]

end Overlap

section QuotientSections

variable {A : Type u} [CommRing A] [IsLocalRing A] {a : Bool → A}
variable (C : PointCharts A a)

private theorem chart_extendedIdeal (I : Ideal A) (b : Bool) :
    (extendedIdeal A I).ideal (chartAffine C b) = I.map (baseMap (C.opens b)) := by
  let j := C.immersion b
  let e := chartIso C b
  let V : (Z A).affineOpens := ⟨j ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion j⟩
  let h : V ≤ chartAffine C b := show V.1 ≤ (chartAffine C b).1 from j.image_top_eq_opensRange.le
  have he : e.toRingHom.comp (baseMap (C.opens b)) = algebraMap A (B A a b) :=
    RingHom.ext (chartIso_baseMap C b)
  have hI := onChart_extended C b I
  rw [onChart_eq] at hI
  apply e.symm.idealComapOrderIso.injective
  simp only [RingEquiv.idealComapOrderIso, Ideal.comap_symm]
  change ((extendedIdeal A I).ideal (chartAffine C b)).map e.toRingHom =
    (I.map (baseMap (C.opens b))).map e.toRingHom
  rw [Ideal.map_map, he]
  change ((extendedIdeal A I).ideal (chartAffine C b)).map
    ((((j.appIso ⊤).hom ≫ (Scheme.ΓSpecIso (CommRingCat.of (B A a b))).hom).hom).comp
      (res (show V.1 ≤ (chartAffine C b).1 from h))) = _
  rw [← Ideal.map_map]
  have hm : ((extendedIdeal A I).ideal (chartAffine C b)).map
      (res (show V.1 ≤ (chartAffine C b).1 from h)) = (extendedIdeal A I).ideal V :=
    (extendedIdeal A I).map_ideal h
  exact (congrArg (Ideal.map _) hm).trans hI

private theorem overlap_extendedIdeal (I : Ideal A)
    (hW : IsAffineOpen (overlap C)) :
    (extendedIdeal A I).ideal ⟨overlap C, hW⟩ = I.map (baseMap (overlap C)) := by
  have h : (⟨overlap C, hW⟩ : (Z A).affineOpens) ≤ chartAffine C false :=
    show overlap C ≤ C.opens false from inf_le_left
  rw [← (extendedIdeal A I).map_ideal h, chart_extendedIdeal, Ideal.map_map]
  exact congrArg (fun f : A →+* Γ(Z A, overlap C) => I.map f)
    (RingHom.ext (res_baseMap (U := C.opens false) (V := overlap C) inf_le_left))

private theorem extendedIdeal_overlap_sum (ha : IsParameterPair A a)
    (hopen : (Z A).basicOpen (C.coordinate false) = overlap C)
    (hinv : leftRes C (C.coordinate false) * rightRes C (C.coordinate true) = 1)
    (I : Ideal A) {w : Γ(Z A, overlap C)}
    (hw : w ∈ I.map (baseMap (overlap C))) :
    ∃ x ∈ I.map (baseMap (C.opens false)), ∃ y ∈ I.map (baseMap (C.opens true)),
      leftRes C x + rightRes C y = w := by
  suffices h :
      ∀ c : Γ(Z A, overlap C),
        ∃ x ∈ I.map (baseMap (C.opens false)), ∃ y ∈ I.map (baseMap (C.opens true)),
          leftRes C x + rightRes C y = c * w by
    simpa using h 1
  rw [Ideal.map] at hw
  induction hw using Submodule.span_induction with
  | mem q h =>
    intro c
    obtain ⟨r, hr, rfl⟩ := h
    obtain ⟨l, u, hlu⟩ := overlap_sum C ha hopen hinv c
    refine ⟨l * baseMap _ r, Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hr),
      u * baseMap _ r, Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hr), ?_⟩
    simp only [map_mul]
    change leftRes C l * res inf_le_left (baseMap (C.opens false) r) +
      rightRes C u * res inf_le_right (baseMap (C.opens true) r) = _
    rw [res_baseMap, res_baseMap, ← add_mul, hlu]
  | zero => exact fun c => ⟨0, Ideal.zero_mem _, 0, Ideal.zero_mem _, by simp⟩
  | add p q _ _ hp hq =>
    intro c
    obtain ⟨x, hx, y, hy, hxy⟩ := hp c
    obtain ⟨x', hx', y', hy', hxy'⟩ := hq c
    refine ⟨x + x', Ideal.add_mem _ hx hx', y + y', Ideal.add_mem _ hy hy', ?_⟩
    simp only [map_add, mul_add, ← hxy, ← hxy']
    abel
  | smul c q h hq =>
    intro d
    simpa only [smul_eq_mul, mul_assoc] using hq (d * c)

private theorem app_res {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U V : Y.Opens} (h : V ≤ U) (s : Γ(Y, U)) :
    f.app V (res h s) =
      res (f.preimage_mono h) (f.app U s) :=
  congrArg (fun g : Γ(Y, U) ⟶ Γ(X, f ⁻¹ᵁ V) => g s) (f.naturality (homOfLE h).op)

private theorem appTop_res {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (s : Γ(Y, ⊤)) :
    f.app U (res le_top s) = res le_top (f.appTop s) := by
  exact app_res f (U := ⊤) (V := U) le_top s

set_option backward.isDefEq.respectTransparency false in
private theorem subscheme_top_surjective (ha : IsParameterPair A a)
    (hopen : (Z A).basicOpen (C.coordinate false) = overlap C)
    (hinv : leftRes C (C.coordinate false) * rightRes C (C.coordinate true) = 1)
    (I : Ideal A) : Function.Surjective (extendedIdeal A I).subschemeι.appTop := by
  classical
  let L := extendedIdeal A I
  let j := L.subschemeι
  have hW : IsAffineOpen (overlap C) := hopen ▸ (chartAffine C false).2.basicOpen _
  intro s
  choose f hf using fun b : Bool =>
    L.subschemeι_app_surjective (chartAffine C b)
      (res (show j ⁻¹ᵁ C.opens b ≤ ⊤ from le_top) s)
  have hdif : rightRes C (f true) - leftRes C (f false) ∈ L.ideal ⟨overlap C, hW⟩ := by
    rw [← L.ker_subschemeι_app ⟨overlap C, hW⟩, RingHom.mem_ker, map_sub, sub_eq_zero]
    change j.app (overlap C) (res inf_le_right (f true)) =
      j.app (overlap C) (res inf_le_left (f false))
    rw [app_res, app_res, hf true, hf false, res_comp_apply, res_comp_apply]
  rw [overlap_extendedIdeal C I hW] at hdif
  obtain ⟨x, hx, y, hy, hxy⟩ := extendedIdeal_overlap_sum C ha hopen hinv I hdif
  let g (b : Bool) : Γ(Z A, C.opens b) := Bool.rec (f false + x) (f true - y) b
  have hg : leftRes C (g false) = rightRes C (g true) := by
    change leftRes C (f false + x) = rightRes C (f true - y)
    simp only [map_add, map_sub]
    linear_combination hxy
  obtain ⟨t, ht, -⟩ := (Z A).sheaf.existsUnique_gluing' C.opens ⊤
    (fun b => homOfLE le_top) (chart_cover C).symm.le g (by
      intro b c
      cases b <;> cases c
      · rfl
      · exact hg
      · have h := congrArg (res (show C.opens true ⊓ C.opens false ≤ overlap C from
          (inf_comm _ _).le)) hg.symm
        change res inf_le_left (g true) = res inf_le_right (g false)
        simpa only [rightRes, leftRes, res_comp_apply] using h
      · rfl)
  refine ⟨t, ?_⟩
  refine L.subscheme.sheaf.eq_of_locally_eq'
    (fun b => j ⁻¹ᵁ C.opens b) ⊤ (fun b => homOfLE le_top) ?_ _ _ ?_
  · intro z _
    obtain ⟨b, hb⟩ := C.cover (j z)
    exact Opens.mem_iSup.mpr ⟨b, hb⟩
  · intro b
    have htb : res (show C.opens b ≤ ⊤ from le_top) (t : Γ(Z A, ⊤)) = g b := ht b
    change res (show j ⁻¹ᵁ C.opens b ≤ ⊤ from le_top)
      (j.appTop (t : Γ(Z A, ⊤))) = res (show j ⁻¹ᵁ C.opens b ≤ ⊤ from le_top) s
    refine (appTop_res j (C.opens b) (t : Γ(Z A, ⊤))).symm.trans ?_
    rw [htb]
    have hker (c : Bool) (w : Γ(Z A, C.opens c))
        (hw : w ∈ I.map (baseMap (C.opens c))) : j.app (C.opens c) w = 0 := by
      rw [← chart_extendedIdeal C I c, ← L.ker_subschemeι_app (chartAffine C c)] at hw
      exact hw
    cases b
    · change j.app (C.opens false) (f false + x) = _
      rw [map_add, hker false x hx, add_zero, hf false]
    · change j.app (C.opens true) (f true - y) = _
      rw [map_sub, hker true y hy, sub_zero, hf true]

theorem quotientSections : QuotientSectionsStatement.{u} := by
  intro A _ _ hd I _ _
  obtain ⟨a, ha⟩ := parameters_exist hd
  obtain ⟨C, hC, hInv⟩ := pointCharts A hd a ha
  let L := extendedIdeal A I
  let j := L.subschemeι
  have h : I ≤ RingHom.ker (closedSectionsMap A L) := by
    intro r hr
    change closedSectionsMap A L r = 0
    change (j.appTop) (centerSections A (Z A) (π A) r) = 0
    refine L.subscheme.sheaf.eq_of_locally_eq'
      (fun b => j ⁻¹ᵁ C.opens b) ⊤ (fun b => homOfLE le_top) ?_ _ _ ?_
    · intro z _
      obtain ⟨b, hb⟩ := C.cover (j z)
      exact Opens.mem_iSup.mpr ⟨b, hb⟩
    · intro b
      change res le_top (j.appTop (centerSections A _ (π A) r)) = res le_top 0
      rw [← appTop_res, map_zero]
      change (L.subschemeι.app (chartAffine C b).1) (baseMap (C.opens b) r) = 0
      change baseMap (C.opens b) r ∈ RingHom.ker (L.subschemeι.app (chartAffine C b).1).hom
      rw [L.ker_subschemeι_app (chartAffine C b), chart_extendedIdeal C I b]
      exact Ideal.mem_map_of_mem _ hr
  refine ⟨h, ?_⟩
  intro s
  obtain ⟨v, hv⟩ := subscheme_top_surjective C ha (hC false) (hInv false) I s
  obtain ⟨r, rfl⟩ := (globalFunctions A hd).2 v
  exact ⟨Ideal.Quotient.mk I r, hv⟩

end QuotientSections

section Cohomology

open Specs.SchemeFoundations.AffineCoverCohomology
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.OrderedCechComparison
open HomologicalComplex

attribute [local instance] HasDerivedCategory.standard

open private blowup_isSeparated from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupUniversalProperty
open private sheafCech_d_apply from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechComparison

variable {A : Type u} [CommRing A] [IsLocalRing A] {a : Bool → A}

private abbrev chartCover (C : PointCharts A a) (b : ULift.{u} Bool) :
    (Z A).Opens := C.opens b.down

private theorem liftedChartCover (C : PointCharts A a) : (⨆ b, chartCover C b) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨b, hb⟩ := C.cover z
  exact Opens.mem_iSup.mpr ⟨⟨b⟩, hb⟩

private theorem chartComparison (C : PointCharts A a) :
    HasComparison (π A) (chartCover C) := by
  letI : IsSeparated (π A) := blowup_isSeparated (center A)
  exact SchemeFoundations.AffineCoverCohomology.separatedCoverComparison (π A)
    (chartCover C) (liftedChartCover C) (fun b => (chartAffine C b.down).2)

theorem higherVanishing : HigherVanishingStatement.{u} := by
  intro A _ _ hd F hF q hq
  obtain ⟨a, ha⟩ := parameters_exist hd
  obtain ⟨C⟩ := actualPointCharts ha
  obtain ⟨e, _, _⟩ := chartComparison C
  exact (isZero_sheafCech_homology_of_card_le (X := Over.mk (π A)) (chartCover C) F q
    (by simpa using hq)).of_iso (e F hF q)

private theorem structureQC (X : Scheme.{u}) : (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent := by
  let R := X.ringCatSheaf
  let O := SheafOfModules.unit R
  let S := SheafOfModules.free (R := R) (PUnit.{u + 1})
  let ho : S ≅ O :=
    { hom := Sigma.desc (fun _ : PUnit.{u + 1} => 𝟙 O)
      inv := SheafOfModules.ιFree PUnit.unit
      hom_inv_id := by
        apply Sigma.hom_ext
        intro i
        cases i
        simp [SheafOfModules.ιFree, SheafOfModules.free, S, O]
      inv_hom_id := by simp [SheafOfModules.ιFree, SheafOfModules.free, S] }
  let f : SheafOfModules.free (R := R) (PEmpty.{u + 1}) ⟶ S := 0
  have hz : f ≫ ho.hom = 0 := by simp [f]
  let T := CokernelCofork.ofπ ho.hom hz
  have hT : IsColimit T := by
    letI : IsIso ho.hom := ho.isIso_hom
    refine CokernelCofork.IsColimit.ofπ' _ _ (fun k _ => ⟨ho.inv ≫ k, ?_⟩)
    simp
  exact (SheafOfModules.presentationOfIsCokernelFree f ho.hom hz hT).isQuasicoherent

private theorem twoChart_indices (e : Fin 2 ↪o ULift.{u} Bool) :
    (e 0).down = false ∧ (e 1).down = true := by
  have h : (e 0).down < (e 1).down := e.strictMono (by decide)
  cases h0 : (e 0).down <;> cases h1 : (e 1).down <;> simp_all
  exact (by decide : ¬ true < false) h

private theorem twoChart_tupleOpen (C : PointCharts A a) (e : Fin 2 ↪o ULift.{u} Bool) :
    tupleOpen (chartCover C) e = overlap C := by
  rcases twoChart_indices e with ⟨h0, h1⟩
  unfold tupleOpen
  apply le_antisymm
  · apply le_inf
    · simpa only [chartCover, h0] using iInf_le (fun j => chartCover C (e j)) 0
    · simpa only [chartCover, h1] using iInf_le (fun j => chartCover C (e j)) 1
  · apply le_iInf
    intro j
    fin_cases j
    · change overlap C ≤ C.opens (e 0).down
      rw [h0]
      exact inf_le_left
    · change overlap C ≤ C.opens (e 1).down
      rw [h1]
      exact inf_le_right

private theorem degreeOne_surjective (C : PointCharts A a)
    (hadd : ∀ w : Γ(Z A, overlap C), ∃ x y, leftRes C x + rightRes C y = w) :
    Function.Surjective (((orderedCechValue (π A) (chartCover C)).obj
      (SheafOfModules.unit (Z A).ringCatSheaf)).d 0 1) := by
  let U := chartCover C
  let F := SheafOfModules.unit (Z A).ringCatSheaf
  let e : Fin 2 ↪o ULift.{u} Bool :=
    OrderEmbedding.ofStrictMono (fun i => ⟨i == 1⟩) (by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all <;> decide)
  have he (f : Fin 2 ↪o ULift.{u} Bool) : f = e := by
    ext i
    have h := twoChart_indices f
    have h' := twoChart_indices e
    fin_cases i
    · exact h.1.trans h'.1.symm
    · exact h.2.trans h'.2.symm
  intro w
  let w' : Γ(Z A, overlap C) := res (twoChart_tupleOpen C e).ge (w e)
  obtain ⟨x, y, hxy⟩ := hadd w'
  let r (b : Bool) : Γ(Z A, C.opens b) := Bool.rec (-x) y b
  let vertexLE (f : Fin 1 ↪o ULift.{u} Bool) :
      tupleOpen U f ≤ C.opens (f 0).down := iInf_le (fun i => U (f i)) 0
  let v (f : Fin 1 ↪o ULift.{u} Bool) : Γ(Z A, tupleOpen U f) :=
    res (vertexLE f) (r (f 0).down)
  refine ⟨v, ?_⟩
  change (SheafCech (X := Over.mk (π A)) U F).d 0 (0 + 1) v = w
  refine (sheafCech_d_apply (X := Over.mk (π A)) U F 0 v).trans ?_
  funext f
  rw [he f]
  have hh := twoChart_tupleOpen C e
  have hrefl (V : (Z A).Opens) : res (le_refl V) = RingHom.id _ :=
    congrArg CommRingCat.Hom.hom ((Z A).presheaf.map_id _)
  have hinj : Function.Injective (res hh.ge) := by
    intro l r hlr
    have hlr' := congrArg (res hh.le) hlr
    rwa [res_comp_apply, res_comp_apply, hrefl, RingHom.id_apply, RingHom.id_apply] at hlr'
  apply hinj
  let face := LinearAlgebraicGroups.Specs.OrderedCechInjectiveRows.face e
  let faceLE (i : Fin 2) : tupleOpen U e ≤ tupleOpen U (face i) :=
    LinearAlgebraicGroups.Specs.OrderedCechInjectiveRows.tupleOpen_le_face U e i
  let summand (i : Fin 2) : Γ(Z A, tupleOpen U e) :=
    (-1 : ℤ) ^ (i : ℕ) • res (faceLE i) (v (face i))
  change res hh.ge (∑ i, summand i) = w'
  rw [Fin.sum_univ_two]
  have hres (i : Fin 2) :
      res hh.ge (res (faceLE i) (v (face i))) =
        res ((hh.ge.trans (faceLE i)).trans (vertexLE (face i))) (r ((face i) 0).down) :=
    (res_comp_apply hh.ge (faceLE i) (v (face i))).trans
      (res_comp_apply _ (vertexLE (face i)) _)
  have hsum₀ : res hh.ge (summand 0) = rightRes C y := by
    change res hh.ge ((-1 : ℤ) ^ ((0 : Fin 2) : ℕ) • res (faceLE 0) (v (face 0))) = _
    rw [Fin.val_zero, pow_zero, one_zsmul, hres 0]
    rfl
  have hsum₁ : res hh.ge (summand 1) = leftRes C x := by
    change res hh.ge ((-1 : ℤ) ^ ((1 : Fin 2) : ℕ) • res (faceLE 1) (v (face 1))) = _
    rw [show ((1 : Fin 2) : ℕ) = 1 from rfl, pow_one, neg_one_zsmul, map_neg, hres 1]
    change -(leftRes C (-x)) = _
    rw [map_neg, neg_neg]
  rw [map_add, hsum₀, hsum₁, add_comm]
  exact hxy

theorem structureHOne : StructureHOneStatement.{u} := by
  intro A _ _ hd
  obtain ⟨a, ha⟩ := parameters_exist hd
  obtain ⟨C, hC, hInv⟩ := pointCharts A hd a ha
  obtain ⟨e, _, _⟩ := chartComparison C
  let F := SheafOfModules.unit (Z A).ringCatSheaf
  let K := (orderedCechValue (π A) (chartCover C)).obj F
  have hX : IsZero (K.X 2) :=
    isZero_sheafCech_X_of_card_le (X := Over.mk (π A)) (chartCover C) F 2 (by simp)
  have hE : Epi (K.d 0 1) :=
    (ModuleCat.epi_iff_surjective _).mpr (degreeOne_surjective C
      (overlap_sum C ha (hC false) (hInv false)))
  have hExact : K.ExactAt 1 := by
    rw [K.exactAt_iff' 0 1 2 (ComplexShape.prev_eq' (ComplexShape.up ℕ) (by rfl : 0 + 1 = 1))
      (ComplexShape.next_eq' (ComplexShape.up ℕ) (by rfl : 1 + 1 = 2))]
    exact ((K.sc' 0 1 2).exact_iff_epi (hX.eq_zero_of_tgt _)).mpr hE
  exact hExact.isZero_homology.of_iso (e F (structureQC _) 1)

end Cohomology

section Length

private theorem primaryQuotientLength {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {I : Ideal A} (hI : I.IsPrimary) (hr : I.radical = maximalIdeal A) :
    Module.length A (A ⧸ I) < ⊤ := by
  have hm : maximalIdeal A ∈ I.minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_subsingleton hI, hr]
    exact Set.mem_singleton _
  letI := quotient_artinian_of_mem_minimalPrimes_of_isLocalRing I hm
  rw [Module.length_eq_of_surjective (R := A ⧸ I) (S := A) (M := A ⧸ I)
    Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top.lt_top

private theorem closedSectionsMap_inclusion {A : Type u} [CommRing A] [IsLocalRing A]
    {L D : (Z A).IdealSheafData} (h : L ≤ D) :
    (L.inclusion h).appTop.hom.comp (closedSectionsMap A L) = closedSectionsMap A D := by
  change (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (L.subschemeι ≫ π A).appTop) ≫
    (L.inclusion h).appTop).hom = _
  rw [Category.assoc, ← Scheme.Hom.comp_appTop, ← Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι]

private theorem colengthKernelBound (A : Type u) [CommRing A] [IsRegularLocalRing A]
    (hd : ringKrullDim A = 2) (I : Ideal A) (hI : I.IsPrimary) (hr : I.radical = maximalIdeal A)
    (d : ℕ) (hdpos : 0 < d) (h : extendedIdeal A I ≤ exceptionalIdeal A ^ d) :
    let L := extendedIdeal A I
    letI := (closedSectionsMap A L).toAlgebra
    Module.length A (RingHom.ker (L.inclusion h).appTop.hom) < Module.length A (A ⧸ I) := by
  dsimp only
  let L := extendedIdeal A I
  let D := exceptionalIdeal A ^ d
  letI : Algebra A Γ(L.subscheme, ⊤) := (closedSectionsMap A L).toAlgebra
  obtain ⟨a, ha⟩ := parameters_exist hd
  obtain ⟨C⟩ := actualPointCharts ha
  obtain ⟨_, ⟨Echart⟩⟩ := exceptional A hd a ha C
  let w : E A := Echart.immersion false (⊥ : PrimeSpectrum (Polynomial (ResidueField A)))
  have hw : w.1 ∈ D.support := by
    rw [show D.support = (exceptionalIdeal A).support from
      Scheme.IdealSheafData.support_pow _ _ (Nat.ne_of_gt hdpos)]
    exact w.2
  letI : Nonempty ((⊤ : D.subscheme.Opens) : Set D.subscheme) :=
    ⟨⟨⟨w.1, hw⟩, trivial⟩⟩
  have hD : Nontrivial Γ(D.subscheme, ⊤) := inferInstance
  obtain ⟨hI', hsurj⟩ := quotientSections A hd I hI hr
  let f : A ⧸ I →ₐ[A] Γ(L.subscheme, ⊤) :=
    Ideal.Quotient.liftₐ I (Algebra.ofId A _) (fun r hr => hI' hr)
  have hf : Function.Surjective f.toLinearMap := hsurj
  have hq := primaryQuotientLength hI hr
  have hfin := (Module.length_ne_top_iff.mp hq.ne).of_surjective (f := f.toLinearMap) hf
  obtain ⟨hNoeth, hArt⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hfin
  let K : Submodule A Γ(L.subscheme, ⊤) :=
    (RingHom.ker (L.inclusion h).appTop.hom).restrictScalars A
  have hproper : K ≠ ⊤ := by
    intro hk
    have h1 : (1 : Γ(L.subscheme, ⊤)) ∈ K := by rw [hk]; trivial
    change (L.inclusion h).appTop 1 = 0 at h1
    exact one_ne_zero ((map_one _).symm.trans h1)
  exact (Submodule.length_lt hproper).trans_le (Module.length_le_of_surjective _ hf)

end Length

section LocalKernel

private def linearOfRingHom {A S T : Type u} [CommRing A] [CommRing S] [CommRing T]
    [Algebra A S] [Algebra A T] (f : S →+* T)
    (hf : ∀ r : A, f (algebraMap A S r) = algebraMap A T r) : S →ₗ[A] T where
  toFun := f
  map_add' := map_add f
  map_smul' r s := by simp only [Algebra.smul_def, map_mul, hf, RingHom.id_apply]

/-- Multiplication by the regular equation identifies the quotient by the
residual ideal with the kernel of the map to the exceptional thickening. -/
private def principalKernelEquiv {R S T U : Type u} [CommRing R]
    [CommRing S] [CommRing T] [CommRing U] (f : R →+* S) (g : R →+* T) (h : S →+* U)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (c : R)
    (hc : c ∈ nonZeroDivisors R)
    (hU : RingHom.ker (h.comp f) = Ideal.span {c})
    (hS : RingHom.ker f = Ideal.span {c} * RingHom.ker g) :
    letI := f.toAlgebra
    letI := g.toAlgebra
    T ≃ₗ[R] (RingHom.ker h) := by
  letI : Algebra R S := f.toAlgebra
  letI : Algebra R T := g.toAlgebra
  have hc0 : h (f c) = 0 := by
    change c ∈ RingHom.ker (h.comp f)
    rw [hU]
    exact Ideal.subset_span (Set.mem_singleton _)
  let j : R →ₗ[R] (RingHom.ker h) :=
    { toFun := fun r => ⟨f (c * r), by change h (f (c * r)) = 0
                                       rw [map_mul, map_mul, hc0, zero_mul]⟩
      map_add' := by
        intro r s
        apply Subtype.ext
        simp [mul_add]
      map_smul' := by
        intro r s
        apply Subtype.ext
        change f (c * (r * s)) = f r * f (c * s)
        rw [mul_left_comm, map_mul f] }
  have hj : Function.Surjective j := by
    intro x
    obtain ⟨r, hr⟩ := hf x
    have hr' : r ∈ Ideal.span ({c} : Set R) := by
      rw [← hU]
      change h (f r) = 0
      rw [hr]
      exact x.2
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hr'
    exact ⟨y, Subtype.ext hr⟩
  let g' : R →ₗ[R] T := linearOfRingHom g (fun _ => rfl)
  have hk : LinearMap.ker g' = LinearMap.ker j := by
    ext r
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Subtype.ext_iff]
    change r ∈ RingHom.ker g ↔ c * r ∈ RingHom.ker f
    rw [hS, Ideal.mem_span_singleton_mul]
    exact ⟨fun hr => ⟨r, hr, rfl⟩,
      fun ⟨r', hr', he⟩ => by
        have he' : c * (r' - r) = 0 := by rw [mul_sub, he, sub_self]
        rwa [← sub_eq_zero.mp (mem_nonZeroDivisors_iff_left.mp hc _ he')]⟩
  exact (g'.quotKerEquivOfSurjective hg).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hk ≪≫ₗ j.quotKerEquivOfSurjective hj

private abbrev quotientRestriction {X : Scheme.{u}} {L D : X.IdealSheafData} (h : L ≤ D)
    (U : X.Opens) :
    Γ(L.subscheme, L.subschemeι ⁻¹ᵁ U) →+* Γ(D.subscheme, D.subschemeι ⁻¹ᵁ U) :=
  ((L.inclusion h).appLE _ _ (by
    change D.subschemeι ⁻¹ᵁ U ≤ ((L.inclusion h) ≫ L.subschemeι) ⁻¹ᵁ U
    rw [Scheme.IdealSheafData.inclusion_subschemeι])).hom

private theorem quotientRestriction_comp {X : Scheme.{u}} {L D : X.IdealSheafData} (h : L ≤ D)
    (U : X.Opens) :
    (quotientRestriction h U).comp (L.subschemeι.app U).hom = (D.subschemeι.app U).hom := by
  change (L.subschemeι.app U ≫ (L.inclusion h).appLE _ _ _).hom = _
  have hh := Scheme.Hom.comp_appLE (L.inclusion h) L.subschemeι U
    (D.subschemeι ⁻¹ᵁ U) (by
      change D.subschemeι ⁻¹ᵁ U ≤ ((L.inclusion h) ≫ L.subschemeι) ⁻¹ᵁ U
      rw [Scheme.IdealSheafData.inclusion_subschemeι])
  have hApp (f g : D.subscheme ⟶ X) (e : f = g) :
      f.appLE U (g ⁻¹ᵁ U) (by subst g; exact le_rfl) = g.app U := by
    subst g
    exact f.appLE_eq_app
  exact congrArg CommRingCat.Hom.hom (hh.symm.trans
    (hApp _ _ (Scheme.IdealSheafData.inclusion_subschemeι h)))

private theorem quotientRestriction_natural {X : Scheme.{u}} {L D : X.IdealSheafData} (h : L ≤ D)
    {U V : X.Opens} (le : V ≤ U) (s : Γ(L.subscheme, L.subschemeι ⁻¹ᵁ U)) :
    quotientRestriction h V (res (L.subschemeι.preimage_mono le) s) =
    res (D.subschemeι.preimage_mono le) (quotientRestriction h U s) := by
  change ((L.subscheme.presheaf.map (homOfLE (L.subschemeι.preimage_mono le)).op) ≫
    (L.inclusion h).appLE _ _ _) s = ((L.inclusion h).appLE _ _ _ ≫
      D.subscheme.presheaf.map (homOfLE (D.subschemeι.preimage_mono le)).op) s
  simp only [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

private theorem localKernelEquiv {X : Scheme.{u}} {L D J : X.IdealSheafData}
    (h : L ≤ D) (hL : D * J = L) (U : X.affineOpens)
    (c : Γ(X, U.1)) (hc : c ∈ nonZeroDivisors Γ(X, U.1))
    (hD : D.ideal U = Ideal.span {c}) :
    letI := (L.subschemeι.app U.1).hom.toAlgebra
    letI := (J.subschemeι.app U.1).hom.toAlgebra
    Nonempty (Γ(J.subscheme, J.subschemeι ⁻¹ᵁ U.1) ≃ₗ[Γ(X, U.1)]
      RingHom.ker (quotientRestriction h U.1)) := by
  refine ⟨principalKernelEquiv (L.subschemeι.app U.1).hom (J.subschemeι.app U.1).hom
    (quotientRestriction h U.1) (L.subschemeι_app_surjective U) (J.subschemeι_app_surjective U)
    c hc ?_ ?_⟩
  · rw [quotientRestriction_comp, D.ker_subschemeι_app U, hD]
  · rw [L.ker_subschemeι_app U, J.ker_subschemeι_app U, ← hL,
      Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, hD]

end LocalKernel

section ResidueWeights

private abbrev baseGerm (A : Type u) [CommRing A] (z : Spec (CommRingCat.of A)) :
    CommRingCat.of A ⟶ (Spec (CommRingCat.of A)).presheaf.stalk z :=
  (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (Spec (CommRingCat.of A)).presheaf.germ ⊤ z trivial

private theorem baseGerm_isIso (A : Type u) [CommRing A] [IsLocalRing A] :
    IsIso (baseGerm A (closedPoint A)) := by
  change IsIso ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
    (Spec (CommRingCat.of A)).presheaf.germ ⊤ (closedPoint _) trivial)
  rw [← ΓSpecIso_hom_stalkClosedPointIso_inv, ← Category.assoc, Iso.inv_hom_id,
    Category.id_comp]
  infer_instance

private abbrev stalkBaseMap {A : Type u} [CommRing A] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of A)) (z : X) : A →+* X.presheaf.stalk z :=
  (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ p.appTop) ≫ X.presheaf.germ ⊤ z trivial).hom

private theorem stalkBaseMap_eq {A : Type u} [CommRing A] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of A)) (z : X) :
    stalkBaseMap p z = ((baseGerm A (p z)) ≫ p.stalkMap z).hom := by
  ext r
  exact (p.germ_stalkMap_apply ⊤ z trivial ((Scheme.ΓSpecIso (CommRingCat.of A)).inv r)).symm

private theorem stalkBaseMap_comp {A : Type u} [CommRing A] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of A)) (f : X ⟶ Y) (z : X) :
    stalkBaseMap (f ≫ p) z = (f.stalkMap z).hom.comp (stalkBaseMap p (f z)) := by
  rw [stalkBaseMap_eq (f ≫ p) z, stalkBaseMap_eq p (f z), Scheme.Hom.stalkMap_comp]
  rfl

private theorem weightedStalkLength (A : Type u) [CommRing A] [IsLocalRing A]
    (J : (Z A).IdealSheafData) (z : J.subscheme)
    (hz : π A (J.subschemeι z) = closedPoint A) :
    letI := (stalkBaseMap (J.subschemeι ≫ π A) z).toAlgebra
    Module.length A (J.subscheme.presheaf.stalk z) < ⊤ →
      residualLength A J z < ⊤ ∧ 0 < residueDegree A J z ∧
      Module.length A (J.subscheme.presheaf.stalk z) =
        (residueDegree A J z : ℕ∞) * residualLength A J z := by
  intro hfin
  let x := J.subschemeι z
  let B₀ := (base A).presheaf.stalk (π A x)
  let B := (Z A).presheaf.stalk x
  let M := J.subscheme.presheaf.stalk z
  letI : Algebra A M := (stalkBaseMap (J.subschemeι ≫ π A) z).toAlgebra
  letI : Algebra A B₀ := (baseGerm A (π A x)).hom.toAlgebra
  letI : Algebra B₀ B := ((π A).stalkMap x).hom.toAlgebra
  letI : Algebra B M := (J.subschemeι.stalkMap z).hom.toAlgebra
  letI : Algebra B₀ M := (((π A).stalkMap x) ≫ J.subschemeι.stalkMap z).hom.toAlgebra
  letI : IsLocalHom (algebraMap B₀ B) := inferInstanceAs (IsLocalHom ((π A).stalkMap x).hom)
  letI : IsScalarTower B₀ B M := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower A B₀ M := IsScalarTower.of_algebraMap_eq' (by
    change stalkBaseMap (J.subschemeι ≫ π A) z =
      (((((π A).stalkMap x) ≫ J.subschemeι.stalkMap z).hom).comp
        (baseGerm A (π A x)).hom)
    rw [stalkBaseMap_comp, stalkBaseMap_eq (π A) x]
    rfl)
  have hIso : IsIso (baseGerm A (π A x)) := hz.symm ▸ baseGerm_isIso A
  have hSurj : Function.Surjective (algebraMap A B₀) :=
    (ConcreteCategory.bijective_of_isIso (baseGerm A (π A x))).2
  have hLength : Module.length A M = Module.length B M *
      Module.length (ResidueField B₀) (ResidueField B) :=
    (Module.length_eq_of_surjective hSurj).trans (IsLocalRing.length_restrictScalars B₀ B M)
  have hNonzero₁ : Module.length B M ≠ 0 := Module.length_pos.ne'
  have hNonzero₂ : Module.length (ResidueField B₀) (ResidueField B) ≠ 0 :=
    Module.length_pos.ne'
  have h₁ : Module.length B M < ⊤ := by
    by_contra! hn
    rw [top_le_iff.mp hn, ENat.top_mul hNonzero₂] at hLength
    exact hfin.ne hLength
  have h₂ : Module.length (ResidueField B₀) (ResidueField B) < ⊤ := by
    by_contra! hn
    rw [top_le_iff.mp hn, ENat.mul_top hNonzero₁] at hLength
    exact hfin.ne hLength
  letI : IsNoetherian (ResidueField B₀) (ResidueField B) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp h₂.ne)).1
  letI : Module.Finite (ResidueField B₀) (ResidueField B) := inferInstance
  let s : Algebra (ResidueField B₀) (ResidueField B) := inferInstance
  have hs : s = ((π A).residueFieldMap x).hom.toAlgebra := by
    apply Algebra.algebra_ext
    intro r
    obtain ⟨r, rfl⟩ := residue_surjective r
    exact (IsLocalRing.ResidueField.map_residue ((π A).stalkMap x).hom r).symm
  have hfinrank : Module.length (ResidueField B₀) (ResidueField B) =
      (residueDegree A J z : ℕ∞) := by
    rw [Module.length_eq_finrank]
    change (@Module.finrank _ _ _ _ s.toModule : ℕ∞) = _
    rw [hs]
    rfl
  refine ⟨h₁, ?_, ?_⟩
  · exact_mod_cast (hfinrank ▸ (Module.length_pos :
      0 < Module.length (ResidueField B₀) (ResidueField B)))
  · rw [hLength, hfinrank, mul_comm]

end ResidueWeights

section FiniteSupport

private theorem quotientRestriction_top {X : Scheme.{u}} {L D : X.IdealSheafData} (h : L ≤ D) :
    quotientRestriction h ⊤ = (L.inclusion h).appTop.hom := by
  change ((L.inclusion h).app ⊤ ≫
    D.subscheme.presheaf.map (𝟙 (op ⊤))).hom = _
  exact congrArg CommRingCat.Hom.hom
    ((congrArg ((L.inclusion h).appTop ≫ ·) (D.subscheme.presheaf.map_id (op ⊤))).trans
      (Category.comp_id _))

private theorem ideal_top_of_open_disjoint {X : Scheme.{u}} (J : X.IdealSheafData)
    (U : X.affineOpens) (hU : ∀ x ∈ U.1, x ∉ J.support) : J.ideal U = ⊤ := by
  have he : J.subschemeι ⁻¹ᵁ U.1 = ⊥ := by
    apply bot_unique
    intro z hz
    exact (hU (J.subschemeι z) hz z.2).elim
  have hS : Subsingleton Γ(J.subscheme, J.subschemeι ⁻¹ᵁ U.1) := he.symm ▸ inferInstance
  rw [← J.ker_subschemeι_app U, RingHom.ker_eq_top_of_subsingleton]

/-- A section in the kernel vanishes on any open missing the weak-transform support. -/
private theorem kernel_zero_off_support {X : Scheme.{u}} {L D J : X.IdealSheafData}
    (h : L ≤ D) (hL : D * J = L) {U : X.Opens} (hU : ∀ x ∈ U, x ∉ J.support)
    (s : Γ(L.subscheme, L.subschemeι ⁻¹ᵁ U))
    (hs : quotientRestriction h U s = 0) : s = 0 := by
  apply TopCat.Presheaf.section_ext L.subscheme.sheaf
  intro z hz
  obtain ⟨V, hV, hzV, hVU⟩ := exists_isAffineOpen_mem_and_subset (U := U)
    (x := L.subschemeι z) hz
  let V' : X.affineOpens := ⟨V, hV⟩
  let s' := res (L.subschemeι.preimage_mono hVU) s
  have hs' : quotientRestriction h V s' = 0 := by
    rw [quotientRestriction_natural h hVU, hs, map_zero]
  obtain ⟨r, hr⟩ := L.subschemeι_app_surjective V' s'
  have hm : r ∈ D.ideal V' := by
    rw [← D.ker_subschemeι_app V']
    change D.subschemeι.app V r = 0
    exact (RingHom.congr_fun (quotientRestriction_comp h V).symm r).trans
      ((congrArg (quotientRestriction h V) hr).trans hs')
  have hLK : L.ideal V' = D.ideal V' := by
    rw [← hL, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ideal_top_of_open_disjoint J V'
      (fun x hx => hU x (hVU hx)), Ideal.mul_top]
  have hz' : s' = 0 := by
    rw [← hr]
    change r ∈ RingHom.ker (L.subschemeι.app V).hom
    rw [L.ker_subschemeι_app V', hLK]
    exact hm
  have hg := L.subscheme.presheaf.germ_res_apply
    (homOfLE (L.subschemeι.preimage_mono hVU)) z hzV s
  change (L.subscheme.presheaf.germ (L.subschemeι ⁻¹ᵁ V) z hzV) s' = _ at hg
  rw [hz', map_zero] at hg
  exact hg.symm.trans (map_zero _).symm

private theorem kernel_res_mem {X : Scheme.{u}} {L D : X.IdealSheafData} (h : L ≤ D)
    {U V : X.Opens} (hle : V ≤ U)
    (s : Γ(L.subscheme, L.subschemeι ⁻¹ᵁ U))
    (hs : quotientRestriction h U s = 0) :
    quotientRestriction h V (res (L.subschemeι.preimage_mono hle) s) = 0 := by
  rw [quotientRestriction_natural h hle, hs, map_zero]

private theorem isolatedAffineFrames {X : Scheme.{u}} [IsIntegral X]
    (J D : X.IdealSheafData) [Finite J.subscheme]
    (hJ : ∀ z : J.subscheme, IsClosed ({J.subschemeι z} : Set X))
    (hD : SchemeFoundations.DivisorSpecs.IsEffectiveCartier D) :
    ∃ (W : J.subscheme → X.affineOpens) (c : ∀ z, Γ(X, (W z).1)),
      (∀ z y : J.subscheme, J.subschemeι y ∈ (W z).1 ↔ y = z) ∧
      (∀ z, c z ∈ nonZeroDivisors Γ(X, (W z).1) ∧ D.ideal (W z) = Ideal.span {c z}) := by
  classical
  have hchoose (z : J.subscheme) :
      ∃ (W : X.affineOpens) (c : Γ(X, W.1)),
        (∀ y : J.subscheme, J.subschemeι y ∈ W.1 ↔ y = z) ∧
        (c ∈ nonZeroDivisors Γ(X, W.1) ∧ D.ideal W = Ideal.span {c}) := by
    let T : Closeds X :=
      ⟨⋃ y : {y : J.subscheme // y ≠ z}, ({J.subschemeι y.1} : Set X),
        isClosed_iUnion_of_finite (fun y => hJ y.1)⟩
    let V₀ : X.Opens := ⟨(T : Set X)ᶜ, T.isClosed.isOpen_compl⟩
    have hz : J.subschemeι z ∈ V₀ := by
      intro hz'
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hz'
      exact y.2 (Subtype.ext (Set.mem_singleton_iff.mp hy).symm)
    obtain ⟨V, hV, v, hv, hDv⟩ := hD (J.subschemeι z)
    obtain ⟨W, hW, hzW, hWV⟩ := exists_isAffineOpen_mem_and_subset (X := X)
      (U := V.1 ⊓ V₀) ⟨hV, hz⟩
    let W' : X.affineOpens := ⟨W, hW⟩
    have hl : W' ≤ V := show W ≤ V.1 from hWV.trans inf_le_left
    refine ⟨W', res (show W ≤ V.1 from hl) v, ?_, ?_, ?_⟩
    · intro y
      constructor
      · intro hy
        by_contra hne
        exact (hWV hy).2 (Set.mem_iUnion.mpr ⟨⟨y, hne⟩, rfl⟩)
      · rintro rfl
        exact hzW
    · letI : Nonempty W := ⟨⟨_, hzW⟩⟩
      letI : Nonempty V.1 := ⟨⟨_, hV⟩⟩
      exact map_mem_nonZeroDivisors _ (map_injective_of_isIntegral X (homOfLE hl)) hv
    · have hmap := D.map_ideal hl
      rw [hDv, Ideal.map_span, Set.image_singleton] at hmap
      exact hmap.symm
  choose W c hpoint heq using hchoose
  exact ⟨W, c, hpoint, heq⟩

private theorem germ_bijective_on_singleton {X : Scheme.{u}} (U : X.Opens) {z : X}
    (hz : z ∈ U) (hU : ∀ x ∈ U, x = z) :
    Function.Bijective (X.presheaf.germ U z hz) := by
  have hmin (V : X.Opens) (hV : z ∈ V) : U ≤ V := by
    intro x hx
    simpa only [hU x hx] using hV
  constructor
  · intro r s heq
    obtain ⟨W, hzW, i₁, i₂, hh⟩ := X.presheaf.germ_eq z hz hz r s heq
    have he := congrArg (res (hmin W hzW)) hh
    change res (hmin W hzW) (res i₁.le r) = res (hmin W hzW) (res i₂.le s) at he
    have hr : res (le_refl U) = RingHom.id _ :=
      congrArg CommRingCat.Hom.hom (X.presheaf.map_id _)
    rwa [res_comp_apply, res_comp_apply, hr, RingHom.id_apply, RingHom.id_apply] at he
  · intro r
    obtain ⟨W, hzW, k, hk⟩ := X.presheaf.exists_germ_eq r
    refine ⟨res (hmin W hzW) k, ?_⟩
    exact (X.presheaf.germ_res_apply (homOfLE (hmin W hzW)) z hz k).trans hk

end FiniteSupport

section KernelGluing

private abbrev restrictionToKernelOpen {X : Scheme.{u}} {L D : X.IdealSheafData}
    (h : L ≤ D) (U : X.Opens) (v : RingHom.ker (L.inclusion h).appTop.hom) :
    RingHom.ker (quotientRestriction h U) :=
  ⟨res (show L.subschemeι ⁻¹ᵁ U ≤ ⊤ from le_top) v.1,
    kernel_res_mem h (U := ⊤) le_top v.1 (by rw [quotientRestriction_top]; exact v.2)⟩

set_option backward.isDefEq.respectTransparency false in
/-- A kernel section is determined by its local sections on open
neighborhoods isolating the residual points. The kernel vanishes on
the complement, where both ideal sheaves agree. -/
private theorem kernelRestrictions_bijective {X : Scheme.{u}} {L D J : X.IdealSheafData}
    (h : L ≤ D) (hL : D * J = L) (W : J.subscheme → X.affineOpens)
    (hW : ∀ z y : J.subscheme, J.subschemeι y ∈ (W z).1 ↔ y = z) :
    Function.Bijective (fun v : RingHom.ker (L.inclusion h).appTop.hom =>
      fun z : J.subscheme => restrictionToKernelOpen h (W z).1 v) := by
  classical
  let V : Option J.subscheme → X.Opens :=
    fun i => i.elim ⟨(J.support : Set X)ᶜ, J.support.isClosed.isOpen_compl⟩ (fun z => (W z).1)
  have hc (x : X) : ∃ i, x ∈ V i := by
    by_cases hx : x ∈ J.support
    · exact ⟨some ⟨x, hx⟩, (hW ⟨x, hx⟩ ⟨x, hx⟩).mpr rfl⟩
    · exact ⟨none, hx⟩
  have hcover {Y : Scheme.{u}} (f : Y ⟶ X) : (⊤ : Y.Opens) ≤ ⨆ i, f ⁻¹ᵁ V i := by
    intro y _
    obtain ⟨i, hi⟩ := hc (f y)
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  have hoff {i j : Option J.subscheme} (hne : i ≠ j) :
      ∀ x ∈ V i ⊓ V j, x ∉ J.support := by
    intro x hx hm
    cases i with
    | none => exact hx.1 hm
    | some i =>
      cases j with
      | none => exact hx.2 hm
      | some j =>
        have hi := (hW i ⟨x, hm⟩).mp hx.1
        have hj := (hW j ⟨x, hm⟩).mp hx.2
        exact hne (congrArg some (hi.symm.trans hj))
  let iL := L.subschemeι
  let iD := D.subschemeι
  have hzero (U : X.Opens) (hU : ∀ x ∈ U, x ∉ J.support)
      (v : RingHom.ker (L.inclusion h).appTop.hom) :
      res (show iL ⁻¹ᵁ U ≤ ⊤ from le_top) v.1 = 0 :=
    kernel_zero_off_support h hL hU _ (restrictionToKernelOpen h U v).2
  constructor
  · intro v w hvw
    apply Subtype.ext
    refine L.subscheme.sheaf.eq_of_locally_eq' (fun i => iL ⁻¹ᵁ V i) ⊤
      (fun _ => homOfLE le_top) (hcover iL) v.1 w.1 ?_
    intro i
    cases i with
    | none =>
      exact (hzero (V none) (fun _ h => h) v).trans (hzero (V none) (fun _ h => h) w).symm
    | some z => exact congrArg Subtype.val (congrFun hvw z)
  · intro q
    let s (i : Option J.subscheme) : Γ(L.subscheme, iL ⁻¹ᵁ V i) :=
      match i with
      | none => 0
      | some z => (q z).1
    have hs (i : Option J.subscheme) : quotientRestriction h (V i) (s i) = 0 := by
      cases i with
      | none => exact map_zero _
      | some z => exact (q z).2
    obtain ⟨r, hr, -⟩ := L.subscheme.sheaf.existsUnique_gluing'
      (fun i => iL ⁻¹ᵁ V i) ⊤ (fun _ => homOfLE le_top) (hcover iL) s (by
        intro i j
        by_cases hij : i = j
        · subst j
          rfl
        · have h₁ : V i ⊓ V j ≤ V i := inf_le_left
          have h₂ : V i ⊓ V j ≤ V j := inf_le_right
          have hn₁ := kernel_zero_off_support h hL (hoff hij) _
            (kernel_res_mem h h₁ (s i) (hs i))
          have hn₂ := kernel_zero_off_support h hL (hoff hij) _
            (kernel_res_mem h h₂ (s j) (hs j))
          exact hn₁.trans hn₂.symm)
    have hrk : (L.inclusion h).appTop (r : Γ(L.subscheme, ⊤)) = 0 := by
      refine D.subscheme.sheaf.eq_of_locally_eq' (fun i => iD ⁻¹ᵁ V i) ⊤
        (fun _ => homOfLE le_top) (hcover iD) _ _ ?_
      intro i
      have hn := quotientRestriction_natural h (U := ⊤)
        (show V i ≤ ⊤ from le_top) (r : Γ(L.subscheme, ⊤))
      rw [quotientRestriction_top] at hn
      have hri : res (show iL ⁻¹ᵁ V i ≤ ⊤ from le_top) (r : Γ(L.subscheme, ⊤)) = s i := hr i
      change res (show iD ⁻¹ᵁ V i ≤ ⊤ from le_top) ((L.inclusion h).appTop r) =
        res (show iD ⁻¹ᵁ V i ≤ ⊤ from le_top) 0
      rw [map_zero]
      exact hn.symm.trans ((congrArg (quotientRestriction h (V i)) hri).trans (hs i))
    refine ⟨⟨r, hrk⟩, ?_⟩
    funext z
    apply Subtype.ext
    exact hr (some z)

end KernelGluing

section Assembly

open private effectiveCartier_pow affineIdeal_support from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowingUpRegularSurfacePoints

variable {A : Type u} [CommRing A] [IsLocalRing A]

private abbrev closedOpenMap (J : (Z A).IdealSheafData) (U : (Z A).Opens) :
    A →+* Γ(J.subscheme, J.subschemeι ⁻¹ᵁ U) :=
  (J.subschemeι.app U).hom.comp (baseMap U)

private theorem closedOpenMap_eq (J : (Z A).IdealSheafData) (U : (Z A).Opens) (r : A) :
    closedOpenMap J U r = res (show J.subschemeι ⁻¹ᵁ U ≤ ⊤ from le_top) (closedSectionsMap A J r) :=
  appTop_res J.subschemeι U (centerSections A _ (π A) r)

private theorem exception_maps_to_closed (x : Z A) (hx : x ∈ (exceptionalIdeal A).support) :
    π A x = closedPoint A := by
  change x ∈ ((center A).comap (π A)).support at hx
  rw [Scheme.IdealSheafData.support_comap] at hx
  change π A x ∈ (center A).support at hx
  change π A x ∈ ((center A).support : Set (base A)) at hx
  rw [center, affineIdeal_support] at hx
  have h : maximalIdeal A ≤ (π A x).asIdeal :=
    (PrimeSpectrum.mem_zeroLocus (π A x) _).mp hx
  exact PrimeSpectrum.ext ((IsLocalRing.le_maximalIdeal (π A x).isPrime.ne_top).antisymm h)

private theorem kernel_length_eq_sum_stalks [IsIntegral (Z A)]
    {L D J : (Z A).IdealSheafData} [Fintype J.subscheme]
    (h : L ≤ D) (hL : D * J = L)
    (hJ : ∀ z : J.subscheme, IsClosed ({J.subschemeι z} : Set (Z A)))
    (hD : SchemeFoundations.DivisorSpecs.IsEffectiveCartier D) :
    letI := (closedSectionsMap A L).toAlgebra
    letI (z : J.subscheme) := (stalkBaseMap (J.subschemeι ≫ π A) z).toAlgebra
    Module.length A (RingHom.ker (L.inclusion h).appTop.hom) =
      ∑ z : J.subscheme, Module.length A (J.subscheme.presheaf.stalk z) := by
  letI : Algebra A Γ(L.subscheme, ⊤) := (closedSectionsMap A L).toAlgebra
  letI (z : J.subscheme) : Algebra A (J.subscheme.presheaf.stalk z) :=
    (stalkBaseMap (J.subschemeι ≫ π A) z).toAlgebra
  obtain ⟨W, c, hW, hframe⟩ := isolatedAffineFrames J D hJ hD
  let S (z : J.subscheme) := Γ(L.subscheme, L.subschemeι ⁻¹ᵁ (W z).1)
  let K (z : J.subscheme) : Ideal (S z) := RingHom.ker (quotientRestriction h (W z).1)
  letI (z : J.subscheme) : Algebra A (S z) := (closedOpenMap L (W z).1).toAlgebra
  let e : RingHom.ker (L.inclusion h).appTop.hom ≃ₗ[A] ((z : J.subscheme) → K z) :=
    LinearEquiv.ofBijective
      { toFun := fun v z => restrictionToKernelOpen h (W z).1 v
        map_add' := by
          intro v w
          funext z
          apply Subtype.ext
          exact map_add (res le_top) v.1 w.1
        map_smul' := by
          intro r v
          funext z
          apply Subtype.ext
          change res le_top (closedSectionsMap A L r * v.1) =
            closedOpenMap L (W z).1 r * res le_top v.1
          rw [map_mul, closedOpenMap_eq] }
      (kernelRestrictions_bijective h hL W hW)
  have localLength (z : J.subscheme) : Module.length A (K z) =
      Module.length A (J.subscheme.presheaf.stalk z) := by
    let U := (W z).1
    let R := Γ(Z A, U)
    let T := Γ(J.subscheme, J.subschemeι ⁻¹ᵁ U)
    letI : Algebra A R := (baseMap U).toAlgebra
    letI : Algebra R (S z) := (L.subschemeι.app U).hom.toAlgebra
    letI : Algebra R T := (J.subschemeι.app U).hom.toAlgebra
    letI : Algebra A T := (closedOpenMap J U).toAlgebra
    letI : IsScalarTower A R T := IsScalarTower.of_algebraMap_eq' rfl
    letI : IsScalarTower A R (S z) := IsScalarTower.of_algebraMap_eq' rfl
    obtain ⟨ev⟩ := localKernelEquiv h hL (W z) (c z) (hframe z).1 (hframe z).2
    have hz : z ∈ J.subschemeι ⁻¹ᵁ U := (hW z z).mpr rfl
    let g : T →ₗ[A] J.subscheme.presheaf.stalk z :=
      linearOfRingHom (J.subscheme.presheaf.germ (J.subschemeι ⁻¹ᵁ U) z hz).hom (by
        intro r
        change J.subscheme.presheaf.germ _ z hz (closedOpenMap J U r) =
          J.subscheme.presheaf.germ ⊤ z trivial (closedSectionsMap A J r)
        rw [closedOpenMap_eq]
        exact J.subscheme.presheaf.germ_res_apply (homOfLE le_top) z hz _)
    have hg : Function.Bijective g :=
      germ_bijective_on_singleton (J.subschemeι ⁻¹ᵁ U) hz (fun y hy => (hW z y).mp hy)
    exact ((ev.restrictScalars A).symm ≪≫ₗ LinearEquiv.ofBijective g hg).length_eq
  rw [e.length_eq, Module.length_pi_of_fintype]
  exact Finset.sum_congr rfl (fun z _ => localLength z)

/-- Strict decrease for the actual weak transform, with the exact
residue-degree weights in the length of the kernel. -/
theorem colength : ColengthStatement.{u} := by
  intro A _ _ hd I hI hr d hdpos horder
  classical
  let L := extendedIdeal A I
  let D := exceptionalIdeal A ^ d
  let J := weakTransform A I d
  letI : IsIntegral (Z A) := (localSurface A hd).1
  obtain ⟨hL, hs, hJ⟩ := (SchemeFoundations.BlowingUpRegularSurfacePoints.weakTransform
    A hd I hI hr).2 d hdpos horder
  let hF : Fintype J.subscheme := hs.fintype
  letI := hF
  change D * J = L at hL
  have hLD : L ≤ D := by
    rw [← hL]
    intro U
    exact Ideal.mul_le_left
  refine ⟨hF, hLD, ?_⟩
  letI : Algebra A Γ(L.subscheme, ⊤) := (closedSectionsMap A L).toAlgebra
  letI (z : J.subscheme) : Algebra A (J.subscheme.presheaf.stalk z) :=
    (stalkBaseMap (J.subschemeι ≫ π A) z).toAlgebra
  obtain ⟨a, ha⟩ := parameters_exist hd
  obtain ⟨C⟩ := actualPointCharts ha
  have hD := effectiveCartier_pow ((exceptional A hd a ha C).1) d
  have hLength := kernel_length_eq_sum_stalks hLD hL (fun z => (hJ _ z.2).2) hD
  have hbound := colengthKernelBound A hd I hI hr d hdpos hLD
  have hfinite := primaryQuotientLength hI hr
  have hzBound (z : J.subscheme) : Module.length A (J.subscheme.presheaf.stalk z) < ⊤ :=
    lt_of_le_of_lt (Finset.single_le_sum (f := fun y : J.subscheme =>
      Module.length A (J.subscheme.presheaf.stalk y))
      (fun _ _ => zero_le) (Finset.mem_univ z)) (hLength ▸ hbound.trans hfinite)
  have hweight (z : J.subscheme) := weightedStalkLength A J z
    (exception_maps_to_closed _ (hJ _ z.2).1) (hzBound z)
  have hweighted : Module.length A (RingHom.ker (L.inclusion hLD).appTop.hom) =
      ∑ z : J.subscheme, (residueDegree A J z : ℕ∞) * residualLength A J z :=
    hLength.trans (Finset.sum_congr rfl (fun z _ => (hweight z).2.2))
  refine ⟨fun z => ⟨(hweight z).1, (hweight z).2.1, hJ _ z.2⟩,
    hweighted, hweighted ▸ hbound, ?_, hfinite⟩
  have hsum : (∑ z : J.subscheme, residualLength A J z) ≤
      ∑ z : J.subscheme, (residueDegree A J z : ℕ∞) * residualLength A J z := by
    apply Finset.sum_le_sum
    intro z _
    have hl : (1 : ℕ∞) ≤ (residueDegree A J z : ℕ∞) := by exact_mod_cast (hweight z).2.1
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hl (zero_le : 0 ≤ residualLength A J z)
  exact hsum.trans_lt (hweighted ▸ hbound)

end Assembly

end

end SchemeFoundations.PointBlowupColengthDescent
