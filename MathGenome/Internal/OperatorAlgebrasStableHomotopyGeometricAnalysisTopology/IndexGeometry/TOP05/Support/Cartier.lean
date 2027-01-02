import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Cartier
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Lazard
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

noncomputable section
namespace IndexGeometry.TOP05.Lazard.Cartier
universe u v
open PowerSeries
variable {p : ℕ} {A : Type u} [CommRing A] {B : Type v} [CommRing B]

theorem law_ext {h k : L p →+* A}
    (eq : MvPowerSeries.map h (law p) = MvPowerSeries.map k (law p)) : h = k := by
  apply IsLocalization.ringHom_ext (S := L p) (denominators p)
  apply universal_ext
  exact eq

theorem classify (hl : localAt p A) (F : Binary A) :
    IsLaw F ↔ ∃! h : L p →+* A, MvPowerSeries.map h (law p) = F := by
  constructor
  · intro hf
    obtain ⟨f,hf',_⟩ := (universal F).mp hf
    have hu : ∀ y : denominators p, IsUnit (f y) := by
      rintro ⟨_,n,hn,rfl⟩
      simpa using hl n hn
    let h : L p →+* A := IsLocalization.lift (S := L p) hu
    have eq : MvPowerSeries.map h (law p) = F := by
      erw [law,MvPowerSeries.map_map,show h.comp (algebraMap Ring (L p)) = f from
        IsLocalization.lift_comp hu,hf']
    exact ⟨h,eq,fun k hk => law_ext (hk.trans eq.symm)⟩
  · rintro ⟨h,rfl,_⟩
    change IsLaw (MvPowerSeries.map (h.comp (algebraMap Ring (L p))) universalSeries)
    exact (universal _).mpr ⟨_,rfl,fun _ eq => universal_ext eq⟩

theorem factor_iff (e : L p →+* L p) (he : e.comp e = e) (h : L p →+* A) :
    h.comp e = h ↔ ∃! k : e.range →+* A, k.comp e.rangeRestrict = h := by
  constructor
  · intro hh
    refine ⟨h.comp e.range.subtype,hh,?_⟩
    intro k hk
    apply RingHom.ext
    intro y
    obtain ⟨x,rfl⟩ := e.rangeRestrict_surjective y
    exact (RingHom.congr_fun hk x).trans (RingHom.congr_fun hh x).symm
  · rintro ⟨k,rfl,_⟩
    apply RingHom.ext
    intro x
    exact congrArg k (Subtype.ext (RingHom.congr_fun he x))


variable {D : Data p}

def Vanishes (D : Data p) (h : L p →+* A) : Prop :=
  ∀ q r : ℕ, p.Coprime q → p.Coprime r → q.Coprime r → map h (D.avg r) = 0 →
    map h (D.avg (q*r)) = 0

theorem squarefree_zero {h : L p →+* A} (hv : Vanishes D h) (ht : typical D h)
    {n : ℕ} (hn : n ≠ 1) (hc : p.Coprime n) (hm : ArithmeticFunction.moebius n ≠ 0) :
    map h (D.avg n) = 0 := by
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨q,rfl⟩ := hd
  rw [mul_comm] at *
  have cr := hc.of_dvd_right (dvd_mul_left r q)
  refine hv q r (hc.of_dvd_right (dvd_mul_right q r)) cr
    (Nat.coprime_of_squarefree_mul (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hm))
      (ht r hr ?_)
  rintro rfl
  exact hr.ne_one (by simpa using cr)

theorem pair_subst {σ : Type*} {x y : MvPowerSeries σ A}
    (hx : x.constantCoeff = 0) (hy : y.constantCoeff = 0) :
    MvPowerSeries.HasSubst ![x,y] :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (by intro i; fin_cases i <;> simp [hx,hy])

theorem map_pair {σ : Type*} (h : A →+* B) (F : Binary A)
    {x y : MvPowerSeries σ A} (hx : x.constantCoeff = 0) (hy : y.constantCoeff = 0) :
    MvPowerSeries.map h (F.subst ![x,y]) =
      (MvPowerSeries.map h F).subst ![MvPowerSeries.map h x, MvPowerSeries.map h y] := by
  rw [MvPowerSeries.map_subst (pair_subst hx hy)]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem map_plus (h : A →+* B) (F : Binary A)
    {x y : PowerSeries A} (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) :
    map h (plus F x y) = plus (MvPowerSeries.map h F) (map h x) (map h y) :=
  map_pair h F hx hy

theorem plus_zero_coeff {F : Binary A} (hF : MvPowerSeries.constantCoeff F = 0)
    {x y : PowerSeries A} (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) :
    constantCoeff (plus F x y) = 0 :=
  MvPowerSeries.constantCoeff_subst_eq_zero (pair_subst hx hy)
    (by intro i; fin_cases i; exact hx; exact hy) hF

theorem law_zero (p : ℕ) : MvPowerSeries.constantCoeff (law p) = 0 := by
  rw [law, MvPowerSeries.constantCoeff_map, universal_constant, map_zero]


theorem law_mapped (h : L p →+* A) : IsLaw (MvPowerSeries.map h (law p)) := by
  change IsLaw (MvPowerSeries.map (h.comp (algebraMap Ring (L p))) universalSeries)
  exact (universal _).mpr ⟨_,rfl,fun _ eq => universal_ext eq⟩

theorem plus_zero {F : Binary A} (hf : IsLaw F) {x : PowerSeries A}
    (hx : constantCoeff x = 0) : plus F x 0 = x := by
  apply MvPowerSeries.ext
  intro n
  unfold plus
  rw [MvPowerSeries.coeff_subst (pair_subst hx (map_zero _)), finsum_eq_single _ (exponent 1 0)]
  · rw [Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two,hf.1]
    simp
  intro e he
  rw [Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  by_cases h : e 1 = 0
  · have hn : e 0 ≠ 1 := by
      intro hi
      exact he (by rw [← hi,← h,exponent_eta])
    have heq : MvPowerSeries.coeff e F = 0 := by
      simpa only [exponent_eta,ite_eq_right hn] using
        (show MvPowerSeries.coeff (exponent (e 0) (e 1)) F = 0 by rw [h,hf.1,ite_eq_right hn])
    simp [heq]
  · simp [zero_pow h]

theorem zero_plus_X {F : Binary A} (hf : IsLaw F) : plus F 0 X = X := by
  apply MvPowerSeries.ext
  intro n
  unfold plus
  rw [MvPowerSeries.coeff_subst (pair_subst (map_zero _) constantCoeff_X),
    finsum_eq_single _ (exponent 0 1)]
  · rw [Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two,hf.2.1,hf.1]
    simp
  intro e he
  rw [Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  by_cases h : e 0 = 0
  · have hn : e 1 ≠ 1 := by
      intro hi
      exact he (by rw [← hi,← h,exponent_eta])
    have heq : MvPowerSeries.coeff e F = 0 := by
      simpa only [exponent_eta] using
        (show MvPowerSeries.coeff (exponent (e 0) (e 1)) F = 0 by
          rw [h,hf.2.1,hf.1,ite_eq_right hn])
    simp [heq]
  · simp [zero_pow h]

theorem avg_zero (hp : p.Prime) (c : Construction D) {n : ℕ} (hn : p.Coprime n) :
    constantCoeff (D.avg n) = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  apply c.order n hn
  by_contra! h
  have : n = 0 := by omega
  exact hp.ne_one (by simpa [this] using hn)

theorem fold_zero {F : Binary A} (hf : MvPowerSeries.constantCoeff F = 0)
    {x : ℕ → PowerSeries A} (hx : ∀ i, constantCoeff (x i) = 0) (n : ℕ) :
    constantCoeff (fold F x n) = 0 := by
  induction n with
  | zero => exact map_zero _
  | succ n ih => exact plus_zero_coeff hf ih (hx n)

theorem map_fold (h : A →+* B) {F : Binary A} (hf : MvPowerSeries.constantCoeff F = 0)
    {x : ℕ → PowerSeries A} (hx : ∀ i, constantCoeff (x i) = 0) (n : ℕ) :
    map h (fold F x n) = fold (MvPowerSeries.map h F) (fun i => map h (x i)) n := by
  induction n with
  | zero => exact map_zero _
  | succ n ih => rw [fold,fold,map_plus h F (fold_zero hf hx _) (hx n),ih]

theorem terms_zero (hp : p.Prime) (c : Construction D) (s : ℤ) (q : ℕ) :
    constantCoeff (if p.Coprime q ∧ ArithmeticFunction.moebius q = s
      then D.avg q else 0) = 0 := by
  split
  · exact avg_zero hp c (by tauto)
  · exact map_zero _

theorem mapped_part (hp : p.Prime) (c : Construction D) {h : L p →+* A}
    (hv : Vanishes D h) (ht : typical D h) (s : ℤ) (hs : s ≠ 0) (N : ℕ) :
    map h (part D s N) = if s = 1 ∧ N ≠ 0 then X else 0 := by
  unfold part
  rw [map_fold (A := L p) (x := fun q => if p.Coprime q ∧ ArithmeticFunction.moebius q = s then D.avg q else 0) h (law_zero p) (terms_zero hp c s)]
  have he (q : ℕ) :
      map h (if p.Coprime q ∧ ArithmeticFunction.moebius q = s then D.avg q else 0) =
        if s = 1 ∧ q = 1 then X else 0 := by
    by_cases hq : q = 1
    · by_cases hs1 : s = 1
      · simp [hq,c.avg_one,hs1]
      · simp [hq,hs1,Ne.symm hs1]
    rw [ite_eq_right (show ¬ (s = 1 ∧ q = 1) from fun a => hq a.2)]
    split
    · next a => exact squarefree_zero hv ht hq a.1 (a.2.trans_ne hs)
    · exact map_zero _
  simp_rw [he]
  have hf := law_mapped h
  induction N with
  | zero => simp [fold,plus_zero hf (map_zero _)]
  | succ N ih =>
    rw [fold,ih]
    by_cases h1 : s = 1
    · cases N with
      | zero => simp [h1,zero_plus_X hf]
      | succ k => simp [h1,plus_zero hf constantCoeff_X]
    · simp [h1,plus_zero hf (map_zero _)]

theorem identity (hp : p.Prime) (c : Construction D) {h : L p →+* A}
    (hv : Vanishes D h) (ht : typical D h) : map h D.g = X := by
  ext n
  have eq := congrArg h (c.mobius n (n+1) (by omega))
  have hz : constantCoeff (part D (-1) (n+1)) = 0 :=
    fold_zero (A := L p) (x := fun q => if p.Coprime q ∧ ArithmeticFunction.moebius q = -1 then D.avg q else 0) (law_zero p) (terms_zero hp c (-1)) (n+2)
  have hg : constantCoeff (map h D.g) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,c.zero_g,map_zero]
  rw [← coeff_map,← coeff_map,map_plus h _ c.zero_g hz,
    mapped_part hp c hv ht (-1) (by decide),mapped_part hp c hv ht 1 one_ne_zero] at eq
  simpa [plus_zero (law_mapped h) hg] using eq

theorem fixed_of_identity (c : Construction D) {h : L p →+* A}
    (hi : map h D.g = X) : h.comp D.e = h := by
  apply law_ext
  have eq := congrArg (MvPowerSeries.map h) c.strict_iso
  have hz : MvPowerSeries.constantCoeff (MvPowerSeries.map D.e (law p)) = 0 := by
    rw [MvPowerSeries.constantCoeff_map,law_zero,map_zero]
  have hx (i : Fin 2) : MvPowerSeries.constantCoeff
      (D.g.subst (MvPowerSeries.X (R := L p) i)) = 0 :=
    constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X _) _ c.zero_g
  rw [map_subst (R := L p) (HasSubst.of_constantCoeff_zero hz),map_pair h _ (hx 0) (hx 1),
    map_subst (HasSubst.X (0 : Fin 2)),map_subst (HasSubst.X (1 : Fin 2))] at eq
  have hm : MvPowerSeries.constantCoeff (MvPowerSeries.map h (MvPowerSeries.map D.e (law p))) = 0 :=
    by rw [MvPowerSeries.constantCoeff_map,hz,map_zero]
  rw [hi,subst_X (HasSubst.of_constantCoeff_zero hm),MvPowerSeries.map_X,
    MvPowerSeries.map_X,subst_X (.X _),subst_X (.X _),
    show ![MvPowerSeries.X (0 : Fin 2),MvPowerSeries.X (1 : Fin 2)] =
      (MvPowerSeries.X : Fin 2 → Binary A) by funext i; fin_cases i <;> rfl,
    MvPowerSeries.subst_self] at eq
  exact eq

open ArithmeticFunction in
open scoped Classical in
theorem multiplier (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
    ∑ q ∈ n.divisors.filter (Nat.Coprime p), moebius q =
      if ∃ i : ℕ, n = p^i then 1 else 0 := by
  obtain ⟨i,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hc := hp.coprime_iff_not_dvd.mpr hm
  have hm0 : m ≠ 0 := by rintro rfl; simp at hn
  have he : (p^i * m).divisors.filter (Nat.Coprime p) = m.divisors := by
    ext q
    rw [Finset.mem_filter,Nat.mem_divisors,Nat.mem_divisors]
    exact ⟨fun h => ⟨(h.2.symm.pow_right i).dvd_of_dvd_mul_left h.1.1,hm0⟩,
      fun h => ⟨⟨dvd_mul_of_dvd_right h.1 _,hn⟩,hc.of_dvd_right h.1⟩⟩
  have hi : (∃ j : ℕ, p^i*m = p^j) ↔ m = 1 := by
    constructor
    · rintro ⟨j,hj⟩
      exact (hc.symm.pow_right j).eq_one_of_dvd (by rw [← hj]; exact dvd_mul_left _ _)
    · rintro rfl
      exact ⟨i,mul_one _⟩
  rw [he,← coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply,hi]
  split <;> simp_all

open scoped Classical in
def project (p : ℕ) : QPoly →+* QPoly :=
  (MvPolynomial.aeval fun k : ℕ =>
    if ∃ i : ℕ, k+2 = p^i then (MvPolynomial.X k : QPoly) else 0 :
      QPoly →ₐ[ℚ] QPoly).toRingHom

theorem project_log (p : ℕ) : map (project p) logarithm = retained p := by
  classical
  ext n
  rw [coeff_map,retained,coeff_mk]
  match n with
  | 0 => simp [logarithm]
  | 1 => simp [logarithm,show ∃ i : ℕ, 1 = p^i from ⟨0,by simp⟩]
  | k+2 => simp [logarithm,project]

theorem retained_zero (p : ℕ) : constantCoeff (retained p) = 0 := by
  rw [← project_log,← coeff_zero_eq_constantCoeff, coeff_map,coeff_zero_eq_constantCoeff,
    log_zero,map_zero]

theorem retained_unit (p : ℕ) : IsUnit (coeff 1 (retained p)) := by
  rw [← project_log,coeff_map]
  exact log_unit.map _

theorem cancel_log {σ : Type*} {P : PowerSeries A}
    (hp : constantCoeff P = 0) (hu : IsUnit (coeff 1 P)) {x y : MvPowerSeries σ A}
    (hx : x.constantCoeff = 0) (hy : y.constantCoeff = 0) (he : P.subst x = P.subst y) :
    x = y := by
  have h := congrArg (PowerSeries.subst (R := A) (S := A) · (P.substInvOfIsUnit hu)) he
  rw [← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hp)
    (HasSubst.of_constantCoeff_zero hx),← subst_comp_subst_apply
      (HasSubst.of_constantCoeff_zero hp) (HasSubst.of_constantCoeff_zero hy),
      subst_substInvOfIsUnit_left _ hp,subst_X (HasSubst.of_constantCoeff_zero hx),
      subst_X (HasSubst.of_constantCoeff_zero hy)] at h
  exact h

theorem log_law (c : Construction D) :
    logarithm.subst (MvPowerSeries.map D.chart (law p)) =
      logarithm.subst (MvPowerSeries.X (0 : Fin 2)) +
      logarithm.subst (MvPowerSeries.X (1 : Fin 2)) := c.chart_spec.2.2.2

theorem log_image (c : Construction D) :
    (retained p).subst (MvPowerSeries.map (D.chart.comp D.e) (law p)) =
      (retained p).subst (MvPowerSeries.X (0 : Fin 2)) +
      (retained p).subst (MvPowerSeries.X (1 : Fin 2)) := by
  have eq := congrArg (MvPowerSeries.map D.chart) c.strict_iso
  have hz : MvPowerSeries.constantCoeff (MvPowerSeries.map D.e (law p)) = 0 := by
    rw [MvPowerSeries.constantCoeff_map,law_zero,map_zero]
  have hx (i : Fin 2) : MvPowerSeries.constantCoeff
      (D.g.subst (MvPowerSeries.X (R := L p) i)) = 0 :=
    constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X _) _ c.zero_g
  rw [map_subst (HasSubst.of_constantCoeff_zero hz),map_pair D.chart _ (hx 0) (hx 1),
    map_subst (.X _),map_subst (.X _),MvPowerSeries.map_X,MvPowerSeries.map_X,
    MvPowerSeries.map_map] at eq
  have hg : constantCoeff (map D.chart D.g) = 0 := by
    rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,c.zero_g,map_zero]
  have hx' (i : Fin 2) : MvPowerSeries.constantCoeff
      ((map D.chart D.g).subst (MvPowerSeries.X (R := QPoly) i)) = 0 :=
    constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X _) _ hg
  have hf : MvPowerSeries.constantCoeff (MvPowerSeries.map D.chart (law p)) = 0 := by
    rw [MvPowerSeries.constantCoeff_map,law_zero,map_zero]
  have he : MvPowerSeries.constantCoeff (MvPowerSeries.map (D.chart.comp D.e) (law p)) = 0 := by
    rw [MvPowerSeries.constantCoeff_map,law_zero,map_zero]
  have hs := pair_subst (hx' 0) (hx' 1)
  rw [← c.log_g,subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hg)
    (HasSubst.of_constantCoeff_zero he),eq,← subst_ps _ hf hs,log_law c,
    MvPowerSeries.subst_add hs,subst_ps _ (MvPowerSeries.constantCoeff_X _) hs,
    subst_ps _ (MvPowerSeries.constantCoeff_X _) hs,MvPowerSeries.subst_X hs,
    MvPowerSeries.subst_X hs,subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hg) (.X _),
    subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hg) (.X _)]
  rfl

theorem chart_project (c : Construction D) :
    D.chart.comp D.e = (project p).comp D.chart := by
  apply law_ext
  have hz (k : L p →+* QPoly) : MvPowerSeries.constantCoeff (MvPowerSeries.map k (law p)) = 0 :=
    by rw [MvPowerSeries.constantCoeff_map,law_zero,map_zero]
  apply cancel_log (retained_zero p) (retained_unit p) (hz _) (hz _)
  rw [log_image c]
  have eq := congrArg (MvPowerSeries.map (project p)) (log_law c)
  rw [map_subst (HasSubst.of_constantCoeff_zero (hz _)),map_add,map_subst (.X _),
    map_subst (.X _),MvPowerSeries.map_X,MvPowerSeries.map_X,MvPowerSeries.map_map] at eq
  change (map (project p) logarithm).subst _ = (map (project p) logarithm).subst _ +
    (map (project p) logarithm).subst _ at eq
  rw [project_log] at eq
  exact eq.symm

theorem e_typical (hp : p.Prime) (c : Construction D) : typical D D.e := by
  classical
  intro q hq hne
  have hc : p.Coprime q := (Nat.coprime_primes hp hq).mpr (Ne.symm hne)
  apply map_injective D.chart c.chart_inj
  rw [map_zero,← RingHom.comp_apply,← map_comp,chart_project c,map_comp,RingHom.comp_apply]
  have hz : constantCoeff (map D.chart (D.avg q)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,avg_zero hp c hc,map_zero]
  have hm : constantCoeff (map (project p) (map D.chart (D.avg q))) = 0 := by
    rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,hz,map_zero]
  apply cancel_log (retained_zero p) (retained_unit p) hm (map_zero _)
  rw [subst_zero_of_constantCoeff_zero (retained_zero p),← project_log]
  have he : map (project p) (logarithm.subst (map D.chart (D.avg q))) = 0 := by
    ext1 n
    rw [coeff_map,c.log_avg q hc,map_zero]
    split
    · next hd =>
      rw [← coeff_map,project_log,retained,coeff_mk]
      apply ite_eq_right
      rintro ⟨i,rfl⟩
      exact hq.ne_one ((hc.symm.pow_right i).eq_one_of_dvd hd)
    · exact map_zero _
  exact (map_subst (h := project p) (HasSubst.of_constantCoeff_zero hz) logarithm).symm.trans he

theorem fixed (hp : p.Prime) (c : Construction D) (h : L p →+* A) (hv : Vanishes D h) :
    typical D h ↔ h.comp D.e = h := by
  refine ⟨fun ht => fixed_of_identity c (identity hp c hv ht),fun he q hq hn => ?_⟩
  rw [← he,map_comp,RingHom.comp_apply,e_typical hp c q hq hn,map_zero]

theorem coeff_one_comp {x : PowerSeries A} (hx : constantCoeff x = 0) (y : PowerSeries A) :
    coeff 1 (y.subst x) = coeff 1 y * coeff 1 x := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hx),finsum_eq_single _ 1]
  · simp
  intro n hn
  by_cases h : n = 0
  · simp [h]
  have lt : 1 < n := by omega
  rw [coeff_of_lt_order 1 (lt_of_lt_of_le (by exact_mod_cast lt)
    (le_order_pow_of_constantCoeff_eq_zero n hx)),smul_zero]

theorem log_plus {F : Binary QPoly} (hf : MvPowerSeries.constantCoeff F = 0)
    (hl : logarithm.subst F = logarithm.subst (MvPowerSeries.X (0 : Fin 2)) +
      logarithm.subst (MvPowerSeries.X (1 : Fin 2))) {x y : PowerSeries QPoly}
    (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) :
    logarithm.subst (plus F x y) = logarithm.subst x + logarithm.subst y := by
  have hs := pair_subst hx hy
  unfold plus
  rw [← subst_ps _ hf hs,hl,MvPowerSeries.subst_add hs,
    subst_ps _ (MvPowerSeries.constantCoeff_X _) hs,subst_ps _ (MvPowerSeries.constantCoeff_X _) hs,
    MvPowerSeries.subst_X hs,MvPowerSeries.subst_X hs]
  rfl

def multiple (F : Binary A) (q : ℕ) := fold F (fun _ => X) q

theorem multiple_zero {F : Binary A} (hf : MvPowerSeries.constantCoeff F = 0) (q : ℕ) :
    constantCoeff (multiple F q) = 0 :=
  fold_zero hf (x := fun _ => X) (fun _ => constantCoeff_X) _

theorem log_multiple (f : L p →+* QPoly) (c : IsLogChart (f.comp (algebraMap Ring (L p)))) (q : ℕ) :
    logarithm.subst (map f (multiple (law p) q)) = q • logarithm := by
  have hf : MvPowerSeries.constantCoeff (MvPowerSeries.map f (law p)) = 0 := by
    rw [MvPowerSeries.constantCoeff_map,law_zero,map_zero]
  unfold multiple
  rw [map_fold f (law_zero p) (x := fun _ => X) (fun _ => constantCoeff_X)]
  simp only [map_X]
  induction q with
  | zero => simp [fold,subst_zero_of_constantCoeff_zero log_zero]
  | succ q ih =>
    rw [fold,log_plus hf (show logarithm.subst (MvPowerSeries.map f (law p)) = _ from c.2.2.2) (fold_zero hf (x := fun _ => X) (fun _ => constantCoeff_X) q) constantCoeff_X,ih,X_subst,
      succ_nsmul]

theorem multiple_unit (f : L p →+* QPoly) (hi : Function.Injective f) (c : IsLogChart (f.comp (algebraMap Ring (L p)))) {q : ℕ} (hq : p.Coprime q) :
    IsUnit (coeff 1 (multiple (law p) q)) := by
  have hz : constantCoeff (map f (multiple (law p) q)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map,coeff_zero_eq_constantCoeff,
      multiple_zero (law_zero p),map_zero]
  have he : coeff 1 (multiple (law p) q) = q := by
    apply hi
    have eq := congrArg (coeff 1) (log_multiple f c q)
    rw [coeff_one_comp hz,coeff_map,map_nsmul,show coeff 1 logarithm = 1 by simp [logarithm],
      one_mul,nsmul_one] at eq
    rw [eq,map_natCast]
  rw [he]
  have hu := IsLocalization.map_units (L p) (⟨q,q,hq,rfl⟩ : denominators p)
  simpa using hu

theorem subst_multiple {F : Binary A} (hf : MvPowerSeries.constantCoeff F = 0)
    {x : PowerSeries A} (hx : constantCoeff x = 0) (q : ℕ) :
    (multiple F q).subst x = fold F (fun _ => x) q := by
  have hs := HasSubst.of_constantCoeff_zero' hx
  unfold multiple
  induction q with
  | zero => rw [fold,fold,← coe_substAlgHom hs,map_zero]
  | succ q ih =>
    rw [fold,fold,plus,PowerSeries.subst,
      MvPowerSeries.subst_comp_subst_apply (pair_subst (fold_zero hf (x := fun _ => X) (fun _ => constantCoeff_X) q) constantCoeff_X) hs.const]
    unfold plus
    congr 1
    funext i
    fin_cases i
    · exact ih
    · exact subst_X hs

theorem mapped_zero (h : A →+* B) {x : PowerSeries A} (hx : constantCoeff x = 0) :
    constantCoeff (map h x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,hx,map_zero]

theorem rotated_zero {a : PowerSeries A} (ha : constantCoeff a = 0) (z : A) :
    constantCoeff (a.subst (z • (X : PowerSeries A))) = 0 :=
  constantCoeff_subst_eq_zero (by simp only [MvPowerSeries.constantCoeff_smul]; rw [show MvPowerSeries.constantCoeff (X : PowerSeries A) = 0 from constantCoeff_X,smul_zero]) _ ha

theorem fold_all_zero {F : Binary A} (hf : MvPowerSeries.constantCoeff F = 0) (n : ℕ) :
    fold F (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fold,ih,plus,show ![(0 : PowerSeries A),0] = (0 : Fin 2 → PowerSeries A) by
      funext i; fin_cases i <;> rfl,MvPowerSeries.subst_zero_of_constantCoeff_zero hf]

theorem roots_vanish {F : Binary A} (hf : MvPowerSeries.constantCoeff F = 0)
    {q : ℕ} (hq : 0 < q) {a b : PowerSeries A} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) (he : rootEquation F q a b)
    (h : A →+* B) (hz : map h a = 0) :
    map h ((multiple F q).subst b) = 0 := by
  nontriviality B
  let P := Polynomial.cyclotomic q A
  let Q := Polynomial.cyclotomic q B
  let i := AdjoinRoot.of P
  let j := AdjoinRoot.of Q
  let z := AdjoinRoot.root P
  let k := AdjoinRoot.map h P Q (by rw [show P.map h = Q from Polynomial.map_cyclotomic q h])
  have hk : k.comp i = j.comp h := by
    ext x
    exact AdjoinRoot.map_of h P Q (by rw [show P.map h = Q from Polynomial.map_cyclotomic q h]) x
  have hfi : MvPowerSeries.constantCoeff (MvPowerSeries.map i F) = 0 := by
    rw [MvPowerSeries.constantCoeff_map,hf,map_zero]
  let x : ℕ → PowerSeries (AdjoinRoot P) := fun t =>
    (map i a).subst ((z^t) • (X : PowerSeries (AdjoinRoot P)))
  have hx (t : ℕ) : constantCoeff (x t) = 0 := rotated_zero (mapped_zero i ha) _
  have he' : map i ((multiple F q).subst b) = fold (MvPowerSeries.map i F) x q := by
    rw [subst_multiple hf hb,map_fold i hf (x := fun _ => b) (fun _ => hb)]
    exact he
  have hxk : (fun t => map k (x t)) = fun _ => 0 := by
    funext t
    have eq : map k (map i a) = 0 := by
      rw [← RingHom.comp_apply,← map_comp,hk,map_comp,RingHom.comp_apply,hz,map_zero]
    unfold x
    change MvPowerSeries.map k _ = _
    rw [map_subst (HasSubst.smul_X' _),eq]
    rw [← coe_substAlgHom (HasSubst.of_constantCoeff_zero (by rw [MvPowerSeries.constantCoeff_map]; simp [show MvPowerSeries.constantCoeff (X : PowerSeries (AdjoinRoot P)) = 0 from constantCoeff_X])),map_zero]
  apply map_injective j (AdjoinRoot.of.injective_of_monic_of_degree_pos
    (Polynomial.cyclotomic.monic q B) (Polynomial.degree_cyclotomic_pos q B hq))
  rw [map_zero,← RingHom.comp_apply,← map_comp,← hk,map_comp,RingHom.comp_apply,he',
    map_fold k hfi hx,hxk,fold_all_zero]
  rw [MvPowerSeries.constantCoeff_map,hfi,map_zero]

theorem vanishes (hp : p.Prime) (c : Construction D) (h : L p →+* A) : Vanishes D h := by
  intro q r hq hr hqr hz
  have hpos : 0 < q := by
    by_contra! he
    exact hp.ne_one (by simpa [show q = 0 by omega] using hq)
  have hb := avg_zero hp c (hq.mul_right hr)
  have he := roots_vanish (law_zero p) hpos (avg_zero hp c hr) hb
    (c.roots q r hq hr hqr) h hz
  have hm := multiple_zero (law_zero p) q
  apply cancel_log (mapped_zero h hm) (by rw [coeff_map]; exact (multiple_unit D.chart c.chart_inj c.chart_spec hq).map h)
    (mapped_zero h hb) (map_zero _)
  rw [subst_zero_of_constantCoeff_zero (mapped_zero h hm)]
  exact (map_subst (h := h) (HasSubst.of_constantCoeff_zero hb) (multiple (law p) q)).symm.trans he

theorem represents (hp : p.Prime) (c : Construction D) : Represents.{u} D := by
  have idem := (fixed hp c D.e (vanishes hp c D.e)).mp (e_typical hp c)
  exact ⟨fun h => vanishes hp c h,fun h => identity hp c (vanishes hp c h),idem,
    fun h => fixed hp c h (vanishes hp c h),
    fun h => (fixed hp c h (vanishes hp c h)).trans (factor_iff D.e idem h),
    fun hl F => classify hl F⟩

theorem pos_of_local (hp : p.Prime) {q : ℕ} (hq : p.Coprime q) : 0 < q := by
  by_contra! he
  exact hp.ne_one (by simpa [show q = 0 by omega] using hq)

theorem chart_units (hp : p.Prime) : ∀ x : denominators p, IsUnit (chart x) := by
  rintro ⟨_,q,hq,rfl⟩
  have h := (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pos_of_local hp hq).ne' :
    (q : ℚ) ≠ 0)).map (algebraMap ℚ QPoly)
  simpa using h

def embedding (hp : p.Prime) : L p →+* QPoly := IsLocalization.lift (chart_units hp)

theorem embedding_spec (hp : p.Prime) :
    (embedding hp).comp (algebraMap Ring (L p)) = chart :=
  IsLocalization.lift_comp (chart_units hp)

theorem embedding_inj (hp : p.Prime) : Function.Injective (embedding hp) := by
  apply (IsLocalization.lift_injective_iff (S := L p) (chart_units hp)).mpr
  intro x y
  constructor
  · intro h
    simpa only [← RingHom.comp_apply,embedding_spec] using congrArg (embedding hp) h
  · intro h
    rw [chart_spec.1 h]

open Polynomial in
abbrev Cyc (A : Type*) [CommRing A] (q : ℕ) := AdjoinRoot (cyclotomic q A)

open Polynomial AdjoinRoot in
def extend (q : ℕ) (h : A →+* B) : Cyc A q →+* Cyc B q :=
  AdjoinRoot.map h _ _ (by rw [map_cyclotomic])

open Polynomial AdjoinRoot in
theorem extend_of (q : ℕ) (h : A →+* B) :
    (extend q h).comp (of (cyclotomic q A)) = (of (cyclotomic q B)).comp h := by
  ext x
  simp [extend]

open Polynomial AdjoinRoot in
theorem root_sum (q : ℕ) (hq : 0 < q) (n : ℕ) :
    ∑ j ∈ Finset.range q, (root (cyclotomic q QPoly) ^ j)^n =
      if q ∣ n then (q : Cyc QPoly q) else 0 := by
  let P := cyclotomic q ℚ
  let : Fact (Irreducible P) := ⟨cyclotomic.irreducible_rat hq⟩
  let : NeZero q := ⟨hq.ne'⟩
  have hr : IsPrimitiveRoot (root P) q := by
    apply isRoot_cyclotomic_iff.mp
    have he := isRoot_root P
    rw [show P.map (of P) = cyclotomic q (Cyc ℚ q) from map_cyclotomic _ _] at he
    exact he
  have hh : ∑ j ∈ Finset.range q, (root P ^ j)^n =
      if q ∣ n then (q : Cyc ℚ q) else 0 := by
    simp_rw [← pow_mul,mul_comm _ n,pow_mul]
    split
    · next hd => simp [(hr.pow_eq_one_iff_dvd n).mpr hd]
    · next hd =>
      apply (mul_eq_zero.mp (show (∑ j ∈ Finset.range q, (root P ^ n)^j) *
        (root P ^ n - 1) = 0 by
          rw [geom_sum_mul,← pow_mul,mul_comm,pow_mul,hr.pow_eq_one,one_pow,sub_self])).resolve_right
      exact sub_ne_zero.mpr (mt (hr.pow_eq_one_iff_dvd n).mp hd)
  simpa [P,extend,apply_ite] using congrArg (extend q (algebraMap ℚ QPoly)) hh


abbrev inc (A : Type*) [CommRing A] (q : ℕ) := AdjoinRoot.of (Polynomial.cyclotomic q A)

open Polynomial AdjoinRoot in
theorem extend_rem (q : ℕ) (h : A →+* B) (a : Cyc A q) :
    (modByMonicHom (cyclotomic.monic q A) a).map h =
      modByMonicHom (cyclotomic.monic q B) (extend q h a) := by
  obtain ⟨x,rfl⟩ := mk_surjective a
  have hx : extend q h (AdjoinRoot.mk _ x) = AdjoinRoot.mk (cyclotomic q B) (x.map h) := by
    rw [← aeval_eq (x.map h),aeval_def,AdjoinRoot.algebraMap_eq,eval₂_map,extend,AdjoinRoot.map,lift_mk]
  rw [hx,modByMonicHom_mk,modByMonicHom_mk,map_modByMonic h (cyclotomic.monic q A),
    map_cyclotomic]

open Polynomial AdjoinRoot in
theorem extend_inj (q : ℕ) {h : A →+* B} (hh : Function.Injective h) :
    Function.Injective (extend q h) := by
  intro x y he
  apply (mk_leftInverse (cyclotomic.monic q A)).injective
  apply Polynomial.map_injective h hh
  rw [extend_rem,extend_rem,he]

open Polynomial AdjoinRoot in
theorem scalar_lift {q : ℕ} (hq : 0 < q) (h : A →+* QPoly) (a : Cyc A q)
    (b : QPoly) (he : extend q h a = inc QPoly q b) : ∃ x, h x = b := by
  refine ⟨(modByMonicHom (cyclotomic.monic q A) a).coeff 0,?_⟩
  rw [← Polynomial.coeff_map,extend_rem,he,inc,← mk_C,modByMonicHom_mk,
    (modByMonic_eq_self_iff (cyclotomic.monic q QPoly)).mpr
      (lt_of_le_of_lt degree_C_le (degree_cyclotomic_pos q QPoly hq)),coeff_C_zero]

theorem log_fold {F : Binary A} (hf : MvPowerSeries.constantCoeff F = 0)
    {l : PowerSeries A} (hl : constantCoeff l = 0)
    (hlf : l.subst F = l.subst (MvPowerSeries.X (0 : Fin 2)) +
      l.subst (MvPowerSeries.X (1 : Fin 2))) {x : ℕ → PowerSeries A}
    (hx : ∀ i, constantCoeff (x i) = 0) (n : ℕ) :
    l.subst (fold F x n) = ∑ i ∈ Finset.range n, l.subst (x i) := by
  induction n with
  | zero => simp [fold,subst_zero_of_constantCoeff_zero hl]
  | succ n ih =>
    have hs := pair_subst (fold_zero hf hx n) (hx n)
    have he := congrArg (MvPowerSeries.subst (R := A) ![fold F x n,x n]) hlf
    unfold PowerSeries.subst at he
    rw [MvPowerSeries.subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hf).const hs,
      MvPowerSeries.subst_add hs,
      MvPowerSeries.subst_comp_subst_apply (HasSubst.X _).const hs,
      MvPowerSeries.subst_comp_subst_apply (HasSubst.X _).const hs,
      MvPowerSeries.subst_X hs,MvPowerSeries.subst_X hs] at he
    rw [Finset.sum_range_succ,← ih]
    exact he

theorem emb_spec (hp : p.Prime) :
    IsLogChart ((embedding hp).comp (algebraMap Ring (L p))) := by
  rw [embedding_spec]; exact chart_spec

theorem emb_log (hp : p.Prime) :
    logarithm.subst (MvPowerSeries.map (embedding hp) (law p)) =
    logarithm.subst (MvPowerSeries.X (0 : Fin 2)) +
    logarithm.subst (MvPowerSeries.X (1 : Fin 2)) := (emb_spec hp).2.2.2

def rotations (q : ℕ) (a : PowerSeries A) (j : ℕ) :=
  (map (inc A q) a).subst ((AdjoinRoot.root (Polynomial.cyclotomic q A)^j) •
    (X : PowerSeries (Cyc A q)))

theorem mapped_law_zero (h : L p →+* A) :
    MvPowerSeries.constantCoeff (MvPowerSeries.map h (law p)) = 0 := by
  rw [MvPowerSeries.constantCoeff_map,law_zero,map_zero]

theorem mapped_log (hp : p.Prime) (i : QPoly →+* A) :
    (map i logarithm).subst (MvPowerSeries.map (i.comp (embedding hp)) (law p)) =
    (map i logarithm).subst (MvPowerSeries.X (0 : Fin 2)) +
    (map i logarithm).subst (MvPowerSeries.X (1 : Fin 2)) := by
  have eq := congrArg (MvPowerSeries.map i) (emb_log hp)
  rw [map_subst (HasSubst.of_constantCoeff_zero (mapped_law_zero _)),map_add,
    map_subst (.X _),map_subst (.X _),MvPowerSeries.map_X,MvPowerSeries.map_X] at eq
  exact eq

theorem map_rot (h : A →+* B) (q : ℕ) (a : PowerSeries A) (j : ℕ) :
    map (extend q h) (rotations q a j) = rotations q (map h a) j := by
  unfold rotations
  rw [← rescale_eq_subst,← rescale_eq_subst]
  ext1 n
  rw [coeff_map,coeff_rescale,coeff_rescale,coeff_map,coeff_map,coeff_map,map_mul,map_pow,map_pow]
  simp [extend,inc]

def total (p q : ℕ) (a : PowerSeries (L p)) :=
  fold (MvPowerSeries.map (inc (L p) q) (law p)) (rotations q a) q

theorem rot_zero {a : PowerSeries A} (ha : constantCoeff a = 0) (q j : ℕ) :
    constantCoeff (rotations q a j) = 0 := rotated_zero (mapped_zero _ ha) _

theorem total_zero {a : PowerSeries (L p)} (ha : constantCoeff a = 0) (q : ℕ) :
    constantCoeff (total p q a) = 0 :=
  fold_zero (mapped_law_zero _) (rot_zero ha q) q

theorem total_log (hp : p.Prime) (q : ℕ) (hq : 0 < q)
    {a : PowerSeries (L p)} (ha : constantCoeff a = 0) (n : ℕ) :
    coeff n ((map (inc QPoly q) logarithm).subst (map (extend q (embedding hp)) (total p q a))) =
      if q ∣ n then (q : Cyc QPoly q) *
        inc QPoly q (coeff n (logarithm.subst (map (embedding hp) a))) else 0 := by
  unfold total
  rw [map_fold _ (mapped_law_zero _) (rot_zero ha q),MvPowerSeries.map_map,extend_of]
  simp_rw [map_rot]
  rw [log_fold (mapped_law_zero _) (mapped_zero _ log_zero) (mapped_log hp _)
    (rot_zero (mapped_zero _ ha) q),map_sum]
  have he (j : ℕ) :
      coeff n ((map (inc QPoly q) logarithm).subst (rotations q (map (embedding hp) a) j)) =
        (AdjoinRoot.root (Polynomial.cyclotomic q QPoly)^j)^n *
          inc QPoly q (coeff n (logarithm.subst (map (embedding hp) a))) := by
    have hz := mapped_zero (inc QPoly q) (mapped_zero (embedding hp) ha)
    unfold rotations
    rw [← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hz) (HasSubst.smul_X' _),
      ← rescale_eq_subst,coeff_rescale]
    congr 1
    rw [← coeff_map]
    exact congrArg (coeff n) (map_subst (h := inc QPoly q)
      (HasSubst.of_constantCoeff_zero (mapped_zero (embedding hp) ha)) logarithm).symm
  simp_rw [he]
  rw [← Finset.sum_mul,root_sum q hq]
  split <;> simp

def filterLog (q : ℕ) (l : PowerSeries QPoly) :=
  PowerSeries.mk fun n => if q ∣ n then coeff n l else 0

theorem filter_zero {l : PowerSeries QPoly} (hl : constantCoeff l = 0) (q : ℕ) :
    constantCoeff (filterLog q l) = 0 := by
  simp [filterLog,constantCoeff_mk,coeff_zero_eq_constantCoeff,hl]

theorem total_eq (hp : p.Prime) (q : ℕ) (hq : 0 < q)
    {a : PowerSeries (L p)} (ha : constantCoeff a = 0) :
    map (extend q (embedding hp)) (total p q a) =
      map (inc QPoly q) (exponential.subst
        (q • filterLog q (logarithm.subst (map (embedding hp) a)))) := by
  let l := q • filterLog q (logarithm.subst (map (embedding hp) a))
  have hl : constantCoeff l = 0 := by
    unfold l
    rw [map_nsmul,filter_zero (constantCoeff_subst_eq_zero (mapped_zero _ ha) _ log_zero),
      smul_zero]
  apply cancel_log (mapped_zero (inc QPoly q) log_zero)
    (by rw [coeff_map]; exact log_unit.map _) (mapped_zero _ (total_zero ha q))
      (mapped_zero _ (constantCoeff_subst_eq_zero hl _ exp_zero))
  have he : logarithm.subst (exponential.subst l) = l := by
    rw [← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero exp_zero)
      (HasSubst.of_constantCoeff_zero hl),exponential,subst_substInvOfIsUnit_right _ log_zero,
      subst_X (HasSubst.of_constantCoeff_zero hl)]
  have he' := congrArg (MvPowerSeries.map (inc QPoly q)) he
  rw [map_subst (HasSubst.of_constantCoeff_zero (constantCoeff_subst_eq_zero hl _ exp_zero))] at he'
  refine Eq.trans ?_ he'.symm
  ext1 n
  erw [total_log hp q hq ha,coeff_map]
  unfold l filterLog
  rw [map_nsmul,coeff_mk,map_nsmul,nsmul_eq_mul]
  split <;> simp

def Realizes (hp : p.Prime) (a : PowerSeries (L p)) (l : PowerSeries QPoly) :=
  constantCoeff a = 0 ∧ logarithm.subst (map (embedding hp) a) = l

theorem realizes_ext {hp : p.Prime} {a b : PowerSeries (L p)} {l : PowerSeries QPoly}
    (ha : Realizes hp a l) (hb : Realizes hp b l) : a = b :=
  map_injective _ (embedding_inj hp) (cancel_log log_zero log_unit (mapped_zero _ ha.1)
    (mapped_zero _ hb.1) (ha.2.trans hb.2.symm))

theorem realizes_X (hp : p.Prime) : Realizes hp X logarithm :=
  ⟨constantCoeff_X,by rw [map_X,X_subst]⟩

theorem realizes_mult {hp : p.Prime} {a : PowerSeries (L p)} {l : PowerSeries QPoly}
    (ha : Realizes hp a l) (q : ℕ) :
    Realizes hp ((multiple (law p) q).subst a) (q • l) := by
  refine ⟨constantCoeff_subst_eq_zero ha.1 _ (multiple_zero (law_zero p) q),?_⟩
  rw [subst_multiple (law_zero p) ha.1,map_fold _ (law_zero p) (x := fun _ => a) (fun _ => ha.1),
    log_fold (mapped_law_zero _) log_zero (emb_log hp) (x := fun _ => map (embedding hp) a)
      (fun _ => mapped_zero _ ha.1)]
  simp [ha.2]

theorem realizes_exp {hp : p.Prime} {a : PowerSeries (L p)} {l : PowerSeries QPoly}
    (ha : Realizes hp a l) : map (embedding hp) a = exponential.subst l := by
  rw [← ha.2,← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero log_zero)
    (HasSubst.of_constantCoeff_zero (mapped_zero _ ha.1)),exponential,
    subst_substInvOfIsUnit_left _ log_zero,subst_X (HasSubst.of_constantCoeff_zero (mapped_zero _ ha.1))]

theorem averages_exist {hp : p.Prime} {a : PowerSeries (L p)} {l : PowerSeries QPoly}
    (ha : Realizes hp a l) {q : ℕ} (hc : p.Coprime q) :
    ∃ b, Realizes hp b (filterLog q l) := by
  have hq := pos_of_local hp hc
  let s := q • filterLog q l
  have hl : constantCoeff l = 0 := by
    rw [← ha.2]
    exact constantCoeff_subst_eq_zero (mapped_zero _ ha.1) _ log_zero
  have hs : constantCoeff s = 0 := by
    rw [show s = q • filterLog q l from rfl,map_nsmul,filter_zero hl,smul_zero]
  have ht := total_eq hp q hq ha.1
  rw [ha.2] at ht
  have hx (n : ℕ) : ∃ x, embedding hp x = coeff n (exponential.subst s) := by
    apply scalar_lift hq _ (coeff n (total p q a))
    rw [← coeff_map,ht,coeff_map]
  choose x hx using hx
  let t := PowerSeries.mk x
  have het : map (embedding hp) t = exponential.subst s := by
    ext1 n
    rw [coeff_map,show t = PowerSeries.mk x from rfl,coeff_mk,hx]
  have ht0 : constantCoeff t = 0 := by
    apply embedding_inj hp
    rw [map_zero,← coeff_zero_eq_constantCoeff,← coeff_map,het,coeff_zero_eq_constantCoeff]
    exact constantCoeff_subst_eq_zero hs _ exp_zero
  have hu := multiple_unit (embedding hp) (embedding_inj hp) (emb_spec hp) hc
  let b := ((multiple (law p) q).substInvOfIsUnit hu).subst t
  have hb : constantCoeff b = 0 :=
    constantCoeff_subst_eq_zero ht0 _ (constantCoeff_substInvOfIsUnit _ hu)
  refine ⟨b,hb,?_⟩
  have eq := (realizes_mult (hp := hp) (a := b) (l := logarithm.subst (map (embedding hp) b))
    ⟨hb,rfl⟩ q).2
  have he : (multiple (law p) q).subst b = t := by
    unfold b
    rw [← subst_comp_subst_apply (HasSubst.substInvOfIsUnit _ hu)
      (HasSubst.of_constantCoeff_zero ht0),subst_substInvOfIsUnit_right _ (multiple_zero (law_zero p) _),
      subst_X (HasSubst.of_constantCoeff_zero ht0)]
  rw [he,het,← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero exp_zero)
    (HasSubst.of_constantCoeff_zero hs),exponential,subst_substInvOfIsUnit_right _ log_zero,
    subst_X (HasSubst.of_constantCoeff_zero hs)] at eq
  ext1 n
  have en := congrArg (coeff n) eq.symm
  unfold s at en
  rw [map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul] at en
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.ne') en

theorem avg_roots {hp : p.Prime} {a b : PowerSeries (L p)} {l : PowerSeries QPoly}
    (ha : Realizes hp a l) {q : ℕ} (hc : p.Coprime q) (hb : Realizes hp b (filterLog q l)) :
    rootEquation (law p) q a b := by
  have he : map (inc (L p) q) ((multiple (law p) q).subst b) = total p q a := by
    apply map_injective _ (extend_inj q (embedding_inj hp))
    rw [total_eq hp q (pos_of_local hp hc) ha.1,ha.2,← RingHom.comp_apply,← map_comp,
      inc,extend_of,map_comp,RingHom.comp_apply,realizes_exp (realizes_mult hb q)]
  rw [subst_multiple (law_zero p) hb.1,map_fold _ (law_zero p) (x := fun _ => b)
    (fun _ => hb.1)] at he
  exact he

def av (hp : p.Prime) (q : ℕ) : PowerSeries (L p) :=
  if hc : p.Coprime q then (averages_exist (realizes_X hp) hc).choose else 0

theorem av_spec (hp : p.Prime) {q : ℕ} (hc : p.Coprime q) :
    Realizes hp (av hp q) (filterLog q logarithm) := by
  rw [av,dite_eq_left hc]
  exact (averages_exist (realizes_X hp) hc).choose_spec

theorem av_one (hp : p.Prime) : av hp 1 = X := by
  apply realizes_ext (av_spec hp (by simp))
  have he : filterLog 1 logarithm = logarithm := by ext1 n; simp [filterLog]
  rw [he]; exact realizes_X hp

theorem av_order (hp : p.Prime) (q : ℕ) (hc : p.Coprime q) (n : ℕ) (hn : n < q) :
    coeff n (av hp q) = 0 := by
  apply embedding_inj hp
  rw [← coeff_map,map_zero,realizes_exp (av_spec hp hc)]
  apply coeff_of_lt_order
  apply lt_of_lt_of_le _ (le_order_subst_right' (filter_zero log_zero q) exp_zero)
  apply lt_of_lt_of_le (show (n : ℕ∞) < q by exact_mod_cast hn)
  apply nat_le_order
  intro i hi
  rw [filterLog,coeff_mk]
  split
  · next hd =>
    by_cases h : i = 0
    · rw [h,coeff_zero_eq_constantCoeff,log_zero]
    exact (hi.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd)).elim
  · rfl

theorem av_coprime (hp : p.Prime) (q r : ℕ) (hq : p.Coprime q) (hr : p.Coprime r)
    (hqr : q.Coprime r) : rootEquation (law p) q (av hp r) (av hp (q*r)) := by
  apply avg_roots (av_spec hp hr) hq
  have he : filterLog q (filterLog r logarithm) = filterLog (q*r) logarithm := by
    ext1 n
    have hd : q*r ∣ n ↔ q ∣ n ∧ r ∣ n := ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,fun h => hqr.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [filterLog,coeff_mk,hd]
    split_ifs <;> tauto
  rw [he]
  exact av_spec hp (hq.mul_right hr)

theorem pow_agree {x y : PowerSeries A} {n : ℕ}
    (he : ∀ i < n, coeff i x = coeff i y) (k i : ℕ) (hi : i < n) :
    coeff i (x^k) = coeff i (y^k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,coeff_mul,coeff_mul]
    apply Finset.sum_congr rfl
    intro t ht
    have hh := Finset.mem_antidiagonal.mp ht
    rw [ih _ (by omega),he _ (by omega)]

theorem higher_agree {x y : PowerSeries A} (hx : constantCoeff x = 0)
    (hy : constantCoeff y = 0) {n : ℕ} (he : ∀ i < n, coeff i x = coeff i y)
    {k : ℕ} (hk : k ≠ 1) : coeff n (x^k) = coeff n (y^k) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [pow_succ,pow_succ,coeff_mul,coeff_mul]
    apply Finset.sum_congr rfl
    intro t ht
    have hh := Finset.mem_antidiagonal.mp ht
    by_cases h : t.1 = 0
    · simp [h,coeff_zero_eq_constantCoeff,hx,hy,zero_pow (show k ≠ 0 by omega)]
    by_cases h' : t.2 = 0
    · simp [h',coeff_zero_eq_constantCoeff,hx,hy]
    rw [pow_agree he k _ (by omega),he _ (by omega)]


theorem log_delta {x y : PowerSeries QPoly} (hx : constantCoeff x = 0)
    (hy : constantCoeff y = 0) {n : ℕ} (he : ∀ i < n, coeff i x = coeff i y) :
    coeff n (logarithm.subst x) - coeff n (logarithm.subst y) =
      coeff n x - coeff n y := by
  have sx := HasSubst.of_constantCoeff_zero' hx
  have sy := HasSubst.of_constantCoeff_zero' hy
  rw [coeff_subst' sx,coeff_subst' sy,← finsum_sub_distrib (coeff_subst_finite' sx _ _)
    (coeff_subst_finite' sy _ _),finsum_eq_single _ 1]
  · simp [logarithm]
  intro k hk
  rw [higher_agree hx hy he hk,sub_self]

theorem log_agree {x y : PowerSeries QPoly} (hx : constantCoeff x = 0)
    (hy : constantCoeff y = 0) {n : ℕ}
    (he : ∀ i ≤ n, coeff i (logarithm.subst x) = coeff i (logarithm.subst y)) :
    coeff n x = coeff n y := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply sub_eq_zero.mp
    rw [← log_delta hx hy (fun i hi => ih i hi (fun j hj => he j (by omega))),he n le_rfl,sub_self]

def summand (hp : p.Prime) (s : ℤ) (q : ℕ) :=
  if p.Coprime q ∧ ArithmeticFunction.moebius q = s then av hp q else 0

def partialSum (hp : p.Prime) (s : ℤ) (N : ℕ) :=
  fold (law p) (summand hp s) (N+1)

theorem summand_zero (hp : p.Prime) (s : ℤ) (q : ℕ) : constantCoeff (summand hp s q) = 0 := by
  unfold summand
  split
  · next h => exact (av_spec hp h.1).1
  · exact map_zero _

theorem partial_zero (hp : p.Prime) (s : ℤ) (N : ℕ) : constantCoeff (partialSum hp s N) = 0 :=
  fold_zero (law_zero p) (summand_zero hp s) _

def logAt (hp : p.Prime) (a : PowerSeries (L p)) := logarithm.subst (map (embedding hp) a)

theorem log_partial (hp : p.Prime) (s : ℤ) (N : ℕ) :
    logAt hp (partialSum hp s N) = ∑ q ∈ Finset.range (N+1), logAt hp (summand hp s q) := by
  unfold logAt partialSum
  rw [map_fold _ (law_zero p) (summand_zero hp s), log_fold (mapped_law_zero _) log_zero
    (emb_log hp) (x := fun i => map (embedding hp) (summand hp s i))
    (fun i => mapped_zero _ (summand_zero hp s i))]

open ArithmeticFunction in
theorem signed_term (hp : p.Prime) (n q : ℕ) :
    coeff n (logAt hp (summand hp 1 q)) - coeff n (logAt hp (summand hp (-1) q)) =
    if q ∣ n ∧ p.Coprime q then moebius q • coeff n logarithm else 0 := by
  have hz : logAt hp 0 = 0 := by rw [logAt,_root_.map_zero,subst_zero_of_constantCoeff_zero log_zero]
  by_cases hc : p.Coprime q
  · have he : coeff n (logAt hp (av hp q)) = if q ∣ n then coeff n logarithm else 0 :=
      by rw [logAt,(av_spec hp hc).2,filterLog,coeff_mk]
    unfold summand
    simp only [ite_and,ite_eq_left hc]
    rcases moebius_eq_or q with h|h|h <;> by_cases hd : q ∣ n <;>
      simp [h,he,hz,hd]
  · simp [summand,hc,hz]

theorem mobius_coeff (hp : p.Prime) (n N : ℕ) (hn : n ≤ N) :
    coeff n (logAt hp (partialSum hp 1 N)) - coeff n (logAt hp (partialSum hp (-1) N)) =
      coeff n (retained p) := by
  classical
  rw [log_partial,log_partial,map_sum,map_sum,← Finset.sum_sub_distrib]
  simp_rw [signed_term hp n]
  by_cases h : n = 0
  · simp [h,coeff_zero_eq_constantCoeff,log_zero,retained_zero]
  have he : (Finset.range (N+1)).filter (fun q => q ∣ n ∧ p.Coprime q) =
      n.divisors.filter (Nat.Coprime p) := by
    ext q
    rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_range,Nat.mem_divisors]
    exact ⟨fun a => ⟨⟨a.2.1,h⟩,a.2.2⟩,fun a =>
      ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd (Nat.pos_of_ne_zero h) a.1.1).trans hn),a.1.1,a.2⟩⟩
  rw [← Finset.sum_filter,he,← Finset.sum_smul,multiplier hp h,retained,coeff_mk]
  split <;> simp

def rationalG (p : ℕ) : PowerSeries QPoly := exponential.subst (retained p)

theorem rationalG_zero (p : ℕ) : constantCoeff (rationalG p) = 0 :=
  constantCoeff_subst_eq_zero (retained_zero p) _ exp_zero

theorem rationalG_log (p : ℕ) : logarithm.subst (rationalG p) = retained p := by
  rw [rationalG,← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero exp_zero)
    (HasSubst.of_constantCoeff_zero (retained_zero p)),exponential,
    subst_substInvOfIsUnit_right _ log_zero,subst_X (HasSubst.of_constantCoeff_zero (retained_zero p))]

theorem rational_mobius (hp : p.Prime) (n N : ℕ) (hn : n ≤ N) :
    coeff n (plus (MvPowerSeries.map (embedding hp) (law p)) (rationalG p)
      (map (embedding hp) (partialSum hp (-1) N))) =
    coeff n (map (embedding hp) (partialSum hp 1 N)) := by
  have hf := mapped_law_zero (embedding hp)
  have hx := rationalG_zero p
  have hy := mapped_zero (embedding hp) (partial_zero hp (-1) N)
  apply log_agree (plus_zero_coeff hf hx hy) (mapped_zero _ (partial_zero hp 1 N))
  intro i hi
  rw [log_plus hf (emb_log hp) hx hy,rationalG_log,map_add]
  exact (sub_eq_iff_eq_add.mp (mobius_coeff hp i N (hi.trans hn))).symm

theorem rationalG_integral (hp : p.Prime) (n : ℕ) :
    ∃ a, embedding hp a = coeff n (rationalG p) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    classical
    let x : PowerSeries (L p) := PowerSeries.mk fun i => if hi : i < n then (ih i hi).choose else 0
    have hx : constantCoeff x = 0 := by
      apply embedding_inj hp
      rw [map_zero,← coeff_zero_eq_constantCoeff]
      unfold x
      rw [coeff_mk]
      split
      · next h => rw [(ih 0 h).choose_spec,coeff_zero_eq_constantCoeff,rationalG_zero]
      · exact map_zero _
    have he : ∀ i < n, coeff i (map (embedding hp) x) = coeff i (rationalG p) := by
      intro i hi
      rw [coeff_map]
      unfold x
      rw [coeff_mk,dite_eq_left hi,(ih i hi).choose_spec]
    let b := partialSum hp (-1) n
    let y := map (embedding hp) b
    let F := MvPowerSeries.map (embedding hp) (law p)
    let t := map (embedding hp) x
    have hf := mapped_law_zero (embedding hp)
    have ht := mapped_zero (embedding hp) hx
    have hb := partial_zero hp (-1) n
    have hy := mapped_zero (embedding hp) hb
    have hg := rationalG_zero p
    have hd (i : ℕ) (hi : i ≤ n) :
        coeff i (logarithm.subst (plus F t y)) -
          coeff i (logarithm.subst (plus F (rationalG p) y)) =
            coeff i t - coeff i (rationalG p) := by
      rw [log_plus hf (emb_log hp) ht hy,log_plus hf (emb_log hp) hg hy,map_add,map_add,
        add_sub_add_right_eq_sub]
      exact log_delta ht hg (fun j hj => he j (hj.trans_le hi))
    have he' (i : ℕ) (hi : i < n) : coeff i (plus F t y) = coeff i (plus F (rationalG p) y) := by
      apply log_agree (plus_zero_coeff hf ht hy) (plus_zero_coeff hf hg hy)
      intro j hj
      exact sub_eq_zero.mp ((hd j (by omega)).trans (sub_eq_zero.mpr (he j (by omega))))
    have e := hd n le_rfl
    rw [log_delta (plus_zero_coeff hf ht hy) (plus_zero_coeff hf hg hy) he'] at e
    refine ⟨coeff n x - (coeff n (plus (law p) x b) - coeff n (partialSum hp 1 n)),?_⟩
    rw [map_sub,map_sub,← coeff_map,← coeff_map,← coeff_map,map_plus _ _ hx hb,
      ← rational_mobius hp n n le_rfl]
    change coeff n t - (coeff n (plus F t y) - coeff n (plus F (rationalG p) y)) = _
    rw [e,sub_sub_cancel]

def coordinate (hp : p.Prime) : PowerSeries (L p) :=
  PowerSeries.mk fun n => (rationalG_integral hp n).choose

theorem coordinate_map (hp : p.Prime) : map (embedding hp) (coordinate hp) = rationalG p := by
  ext1 n
  rw [coeff_map,coordinate,coeff_mk]
  exact (rationalG_integral hp n).choose_spec

theorem coordinate_zero (hp : p.Prime) : constantCoeff (coordinate hp) = 0 := by
  apply embedding_inj hp
  rw [map_zero,← coeff_zero_eq_constantCoeff,← coeff_map,coordinate_map,
    coeff_zero_eq_constantCoeff,rationalG_zero]

theorem coordinate_linear (hp : p.Prime) : coeff 1 (coordinate hp) = 1 := by
  apply embedding_inj hp
  rw [← coeff_map,coordinate_map,map_one]
  have h := congrArg (coeff 1) (rationalG_log p)
  rw [coeff_one_comp (rationalG_zero p),← project_log,
    coeff_map,show coeff 1 logarithm = 1 by simp [logarithm],one_mul,map_one] at h
  exact h

theorem coordinate_mobius (hp : p.Prime) (n N : ℕ) (hn : n ≤ N) :
    coeff n (plus (law p) (coordinate hp) (partialSum hp (-1) N)) =
    coeff n (partialSum hp 1 N) := by
  apply embedding_inj hp
  rw [← coeff_map,← coeff_map,map_plus _ _ (coordinate_zero hp) (partial_zero hp _ _),coordinate_map]
  exact rational_mobius hp n N hn

theorem coordinate_unit (hp : p.Prime) : IsUnit (coeff 1 (coordinate hp)) :=
  (coordinate_linear hp).symm ▸ isUnit_one

def inverse (hp : p.Prime) := (coordinate hp).substInvOfIsUnit (coordinate_unit hp)

theorem inverse_zero (hp : p.Prime) : constantCoeff (inverse hp) = 0 :=
  constantCoeff_substInvOfIsUnit _ _

theorem inverse_left (hp : p.Prime) : (coordinate hp).subst (inverse hp) = X :=
  subst_substInvOfIsUnit_right _ (coordinate_zero hp) _

theorem inverse_right (hp : p.Prime) : (inverse hp).subst (coordinate hp) = X :=
  subst_substInvOfIsUnit_left _ (coordinate_zero hp) _

theorem log_inverse (hp : p.Prime) :
    (retained p).subst (map (embedding hp) (inverse hp)) = logarithm := by
  have he := congrArg (MvPowerSeries.map (embedding hp)) (inverse_left hp)
  rw [map_subst (HasSubst.of_constantCoeff_zero (inverse_zero hp))] at he
  change (map (embedding hp) (coordinate hp)).subst (map (embedding hp) (inverse hp)) =
    map (embedding hp) X at he
  rw [← rationalG_log,← coordinate_map hp,
    subst_comp_subst_apply (HasSubst.of_constantCoeff_zero (mapped_zero _ (coordinate_zero hp)))
      (HasSubst.of_constantCoeff_zero (mapped_zero _ (inverse_zero hp))),he,map_X,X_subst]

def addCoordinates (hp : p.Prime) : Binary (L p) :=
  MvPowerSeries.subst ![(coordinate hp).subst (MvPowerSeries.X (0 : Fin 2)),
    (coordinate hp).subst (MvPowerSeries.X (1 : Fin 2))] (law p)

theorem coord_X_zero (hp : p.Prime) (i : Fin 2) :
    MvPowerSeries.constantCoeff ((coordinate hp).subst (MvPowerSeries.X (R := L p) i)) = 0 :=
  constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X _) _ (coordinate_zero hp)

theorem addCoordinates_zero (hp : p.Prime) : MvPowerSeries.constantCoeff (addCoordinates hp) = 0 :=
  MvPowerSeries.constantCoeff_subst_eq_zero (pair_subst (coord_X_zero hp 0) (coord_X_zero hp 1))
    (by intro i; fin_cases i; exact coord_X_zero hp 0; exact coord_X_zero hp 1) (law_zero p)

def transported (hp : p.Prime) := (inverse hp).subst (addCoordinates hp)

theorem transported_zero (hp : p.Prime) : MvPowerSeries.constantCoeff (transported hp) = 0 :=
  constantCoeff_subst_eq_zero (addCoordinates_zero hp) _ (inverse_zero hp)

theorem transport_iso (hp : p.Prime) :
    (coordinate hp).subst (transported hp) = addCoordinates hp := by
  rw [transported,← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero (inverse_zero hp))
    (HasSubst.of_constantCoeff_zero (addCoordinates_zero hp)),inverse_left,
    subst_X (HasSubst.of_constantCoeff_zero (addCoordinates_zero hp))]

theorem transport_log (hp : p.Prime) :
    (retained p).subst (MvPowerSeries.map (embedding hp) (transported hp)) =
      (retained p).subst (MvPowerSeries.X (0 : Fin 2)) +
      (retained p).subst (MvPowerSeries.X (1 : Fin 2)) := by
  have he := congrArg (MvPowerSeries.map (embedding hp)) (transport_iso hp)
  unfold addCoordinates at he
  rw [map_subst (HasSubst.of_constantCoeff_zero (transported_zero hp)),
    map_pair _ _ (coord_X_zero hp 0) (coord_X_zero hp 1),
    map_subst (.X _),map_subst (.X _),MvPowerSeries.map_X,MvPowerSeries.map_X,coordinate_map] at he
  have hg := rationalG_zero p
  have hx (i : Fin 2) : MvPowerSeries.constantCoeff
      (PowerSeries.subst (MvPowerSeries.X (R := QPoly) i) (rationalG p)) = 0 :=
    constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _ hg
  have hs := pair_subst (hx 0) (hx 1)
  have hz : MvPowerSeries.constantCoeff (MvPowerSeries.map (embedding hp) (transported hp)) = 0 :=
    by rw [MvPowerSeries.constantCoeff_map,transported_zero,map_zero]
  rw [← rationalG_log p,subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hg)
    (HasSubst.of_constantCoeff_zero hz),he,← subst_ps _ (mapped_law_zero _) hs,emb_log hp,
    MvPowerSeries.subst_add hs,subst_ps _ (MvPowerSeries.constantCoeff_X _) hs,
    subst_ps _ (MvPowerSeries.constantCoeff_X _) hs,MvPowerSeries.subst_X hs,
    MvPowerSeries.subst_X hs,subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hg) (.X _),
    subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hg) (.X _)]
  rfl

theorem transport_map (hp : p.Prime) :
    MvPowerSeries.map (embedding hp) (transported hp) =
      MvPowerSeries.map ((project p).comp (embedding hp)) (law p) := by
  have hz : MvPowerSeries.constantCoeff (MvPowerSeries.map (embedding hp) (transported hp)) = 0 :=
    by rw [MvPowerSeries.constantCoeff_map,transported_zero,map_zero]
  apply cancel_log (retained_zero p) (retained_unit p) hz (mapped_law_zero _)
  rw [transport_log hp,← project_log]
  exact (mapped_log hp (project p)).symm

theorem reflect_law (f : A →+* B) (hf : Function.Injective f) {F : Binary A}
    (hz : MvPowerSeries.constantCoeff F = 0) (h : IsLaw (MvPowerSeries.map f F)) :
    IsLaw F := by
  refine ⟨?_,?_,?_⟩
  · intro i
    apply hf
    rw [← MvPowerSeries.coeff_map,h.1,apply_ite f,map_one,map_zero]
  · intro i j
    apply hf
    rw [← MvPowerSeries.coeff_map,← MvPowerSeries.coeff_map,h.2.1 i j]
  · have hx (i j : Fin 3) : MvPowerSeries.constantCoeff
        (F.subst (S := A) ![MvPowerSeries.X i,MvPowerSeries.X j]) = 0 :=
      MvPowerSeries.constantCoeff_subst_eq_zero .X_X (by simp) hz
    apply MvPowerSeries.ext
    intro n
    apply hf
    rw [← MvPowerSeries.coeff_map,← MvPowerSeries.coeff_map,
      map_pair _ _ (hx 0 1) (MvPowerSeries.constantCoeff_X _),
      map_pair _ _ (MvPowerSeries.constantCoeff_X _) (hx 1 2),
      map_pair _ _ (MvPowerSeries.constantCoeff_X _) (MvPowerSeries.constantCoeff_X _),
      map_pair _ _ (MvPowerSeries.constantCoeff_X _) (MvPowerSeries.constantCoeff_X _)]
    simp only [MvPowerSeries.map_X,h.2.2]

theorem local_self (p : ℕ) : localAt p (L p) := by
  intro q hq
  simpa using IsLocalization.map_units (L p) (⟨q,q,hq,rfl⟩ : denominators p)

theorem transport_classified (hp : p.Prime) :
    ∃! e : L p →+* L p, MvPowerSeries.map e (law p) = transported hp := by
  apply (classify (local_self p) _).mp
  apply reflect_law (embedding hp) (embedding_inj hp) (transported_zero hp)
  rw [transport_map]
  exact law_mapped _

def projector (hp : p.Prime) : Data p where
  chart := embedding hp
  avg := av hp
  g := coordinate hp
  f := inverse hp
  e := (transport_classified hp).choose

theorem construction (hp : p.Prime) : Construction (projector hp) where
  chart_inj := embedding_inj hp
  chart_spec := emb_spec hp
  avg_one := av_one hp
  order := av_order hp
  roots := av_coprime hp
  log_avg := by
    intro q hq n
    change coeff n (logarithm.subst (map (embedding hp) (av hp q))) = _
    rw [(av_spec hp hq).2,filterLog,coeff_mk]
  mobius := coordinate_mobius hp
  zero_g := coordinate_zero hp
  linear := coordinate_linear hp
  zero_f := inverse_zero hp
  inverse_left := inverse_left hp
  inverse_right := inverse_right hp
  strict_iso := by
    change (coordinate hp).subst (MvPowerSeries.map (transport_classified hp).choose (law p)) =
      addCoordinates hp
    rw [(transport_classified hp).choose_spec.1,transport_iso]
  log_g := by
    change logarithm.subst (map (embedding hp) (coordinate hp)) = _
    rw [coordinate_map,rationalG_log]
  log_f := log_inverse hp

theorem cartier : cartierType.{u} := by
  intro p hp
  exact ⟨projector hp,construction hp,represents hp (construction hp)⟩

/-- The integral root equation commutes with arbitrary base change, including
specialization to rings with torsion. -/
theorem rootEquation_map {F : Binary A} (hf : MvPowerSeries.constantCoeff F = 0)
    {a b : PowerSeries A} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    {q : ℕ} (he : rootEquation F q a b) (h : A →+* B) :
    rootEquation (MvPowerSeries.map h F) q (map h a) (map h b) := by
  let G := MvPowerSeries.map (inc A q) F
  have hg : MvPowerSeries.constantCoeff G = 0 := by
    rw [show G = MvPowerSeries.map (inc A q) F from rfl,
      MvPowerSeries.constantCoeff_map,hf,map_zero]
  change fold G (fun _ => map (inc A q) b) q = fold G (rotations q a) q at he
  have eq := congrArg (map (extend q h)) he
  rw [map_fold _ hg (x := fun _ => map (inc A q) b) (fun _ => mapped_zero _ hb),
    map_fold _ hg (rot_zero ha q)] at eq
  have hi : map (extend q h) (map (inc A q) b) = map (inc B q) (map h b) := by
    rw [← RingHom.comp_apply,← map_comp,inc,extend_of,map_comp,RingHom.comp_apply]
  have hm : MvPowerSeries.map (extend q h) G =
      MvPowerSeries.map (inc B q) (MvPowerSeries.map h F) := by
    unfold G inc
    rw [MvPowerSeries.map_map,extend_of]
    rfl
  simp_rw [hi,map_rot,hm] at eq
  exact eq

theorem specialized_roots (hp : p.Prime) (h : L p →+* A) (q r : ℕ)
    (hq : p.Coprime q) (hr : p.Coprime r) (hqr : q.Coprime r) :
    rootEquation (MvPowerSeries.map h (law p)) q
      (map h (av hp r)) (map h (av hp (q*r))) :=
  rootEquation_map (law_zero p) (av_spec hp hr).1 (av_spec hp (hq.mul_right hr)).1
    (av_coprime hp q r hq hr hqr) h

/-- The specialized average is characterized uniquely by the actual
root sum on the identity curve. -/
theorem average_iff (hp : p.Prime) (h : L p →+* A) {q : ℕ} (hq : p.Coprime q)
    {b : PowerSeries A} (hb : constantCoeff b = 0) :
    rootEquation (MvPowerSeries.map h (law p)) q X b ↔ b = map h (av hp q) := by
  have he := specialized_roots hp h q 1 hq (by simp) (by simp)
  rw [av_one,map_X,mul_one] at he
  refine ⟨fun eq => ?_,fun e => e.symm ▸ he⟩
  nontriviality A
  let F := MvPowerSeries.map h (law p)
  have hf := mapped_law_zero h
  have ha := mapped_zero h (av_spec hp hq).1
  have hu : IsUnit (coeff 1 (multiple F q)) := by
    have hm : map h (multiple (law p) q) = multiple F q := by
      unfold multiple
      rw [map_fold h (law_zero p) (x := fun _ => X) (fun _ => constantCoeff_X)]
      simp only [map_X]
      rfl
    rw [← hm,coeff_map]
    exact (multiple_unit _ (embedding_inj hp) (emb_spec hp) hq).map h
  apply cancel_log (multiple_zero hf q) hu hb ha
  apply map_injective (inc A q) (AdjoinRoot.of.injective_of_monic_of_degree_pos
    (Polynomial.cyclotomic.monic q A) (Polynomial.degree_cyclotomic_pos q A (pos_of_local hp hq)))
  rw [subst_multiple hf hb,subst_multiple hf ha,
    map_fold _ hf (x := fun _ => b) (fun _ => hb),
    map_fold _ hf (x := fun _ => map h (av hp q)) (fun _ => ha)]
  exact Eq.trans eq (Eq.symm he)

end IndexGeometry.TOP05.Lazard.Cartier
