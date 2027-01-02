import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StrictTypical
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Hazewinkel

noncomputable section
namespace IndexGeometry.TOP05.Lazard.Cartier.Strict
universe u
open PowerSeries
variable {p : ℕ} {D : Data p} {A : Type u} [CommRing A]

theorem polynomial_points (a : D.e.range →+* A) (t : ℕ → A) :
    ∃! φ : W D →+* A, φ.comp MvPolynomial.C = a ∧ ∀ j, φ (MvPolynomial.X j) = t j := by
  refine ⟨MvPolynomial.eval₂Hom a t, ⟨?_,fun j => MvPolynomial.eval₂Hom_X' _ _ _⟩,?_⟩
  · ext x
    simp
  intro φ h
  apply MvPolynomial.ringHom_ext
  · intro x
    simpa using DFunLike.congr_fun h.1 x
  · intro j
    simp [h.2]

theorem endpoint_zero (a : D.e.range →+* A) :
    MvPowerSeries.constantCoeff (endpoint D a) = 0 := mapped_law_zero _

theorem endpoint_law (a : D.e.range →+* A) :
    IsLaw (endpoint D a) := law_mapped _

theorem plus_leading {F : Binary A} (hf : IsLaw F) {x y z : PowerSeries A}
    (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) (hz : constantCoeff z = 0)
    {n : ℕ} (he : ∀ i < n, coeff i y = coeff i z) :
    coeff n (plus F x y) - coeff n (plus F x z) = coeff n y - coeff n z := by
  change MvPowerSeries.coeff (Finsupp.single () n) (plus F x y) -
    MvPowerSeries.coeff (Finsupp.single () n) (plus F x z) = _
  unfold plus
  rw [MvPowerSeries.coeff_subst (pair_subst hx hy),MvPowerSeries.coeff_subst (pair_subst hx hz),
    ← finsum_sub_distrib (MvPowerSeries.coeff_subst_finite (pair_subst hx hy) _ _)
      (MvPowerSeries.coeff_subst_finite (pair_subst hx hz) _ _),finsum_eq_single _ (exponent 0 1)]
  · rw [Finsupp.prod_fintype _ _ (by simp),Finsupp.prod_fintype _ _ (by simp),
      Fin.prod_univ_two,Fin.prod_univ_two,hf.2.1,hf.1]
    simp
  intro e h
  rw [Finsupp.prod_fintype _ _ (by simp),Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_two,Fin.prod_univ_two,sub_eq_zero]
  congr 1
  change coeff n (x^(e 0) * y^(e 1)) = coeff n (x^(e 0) * z^(e 1))
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have hh := Finset.mem_antidiagonal.mp ht
  by_cases hi : t.2 < n
  · rw [pow_agree he _ _ hi]
  rw [show t.2 = n by omega]
  by_cases hj : e 1 = 1
  · have hk : e 0 ≠ 0 := fun hk => h (by simpa only [hk,hj] using (exponent_eta e).symm)
    simp [show t.1 = 0 by omega,coeff_zero_eq_constantCoeff,hx,zero_pow hk]
  rw [higher_agree hy hz he hj]

theorem term_zero (hp : p.Prime) (t : ℕ → A) (j : ℕ) :
    constantCoeff (param t j • (X : PowerSeries A)^(p^j)) = 0 := by
  simp [← coeff_zero_eq_constantCoeff,coeff_X_pow, (pow_pos hp.pos j).ne]

theorem curve_zero (hp : p.Prime) (a : D.e.range →+* A) (t : ℕ → A) (N : ℕ) :
    constantCoeff (partialCurve (p := p) (endpoint D a) t N) = 0 :=
  fold_zero (endpoint_zero a) (term_zero hp t) N

theorem step (hp : p.Prime) (a : D.e.range →+* A) (t : ℕ → A)
    (N n : ℕ) (hn : n ≤ p^N) :
    coeff n (partialCurve (p := p) (endpoint D a) t (N+1)) =
      coeff n (partialCurve (p := p) (endpoint D a) t N) +
      if n = p^N then param t N else 0 := by
  have e := plus_leading (endpoint_law a) (curve_zero hp a t N) (term_zero hp t N)
    (show constantCoeff (0 : PowerSeries A) = 0 from map_zero _) (n := n)
    (fun i hi => by simp [coeff_X_pow,ne_of_lt (hi.trans_le hn)])
  rw [plus_zero (endpoint_law a) (curve_zero hp a t N),map_zero,sub_zero,coeff_smul,
    coeff_X_pow] at e
  rw [sub_eq_iff_eq_add',smul_ite] at e
  simpa [partialCurve,fold] using e

theorem expands (hp : p.Prime) (a : D.e.range →+* A) (t : ℕ → A) :
    ∃! h, Expansion D a t h := by
  let f := fun n N => coeff n (partialCurve (p := p) (endpoint D a) t N)
  have stable (n N M : ℕ) (hn : n < p^N) (hm : N ≤ M) : f n M = f n N := by
    induction M, hm using Nat.le_induction with
    | base => rfl
    | succ M h ih =>
      have lt := hn.trans_le (Nat.pow_le_pow_right hp.pos h)
      unfold f at *
      rw [step hp a t M n lt.le,ite_eq_right lt.ne,add_zero,ih]
  refine ⟨PowerSeries.mk fun n => f n n,?_,?_⟩
  · intro n N hn
    rw [coeff_mk]
    exact (stable n n (max n N) (Nat.lt_pow_self hp.one_lt) (le_max_left _ _)).symm.trans
      (stable n N _ hn (le_max_right _ _))
  intro h he
  ext1 n
  rw [coeff_mk]
  exact he n n (Nat.lt_pow_self hp.one_lt)

theorem curve_congr {F : Binary A} {t s : ℕ → A} {N : ℕ}
    (he : ∀ i, i+1 < N → t i = s i) :
    partialCurve (p := p) F t N = partialCurve (p := p) F s N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have h : param t N = param s N := by
      cases N with
      | zero => rfl
      | succ n => exact he n (by omega)
    unfold partialCurve at *
    rw [fold,fold,ih (fun i hi => he i (by omega)),h]

variable {a b c : D.e.range →+* A} {t s : ℕ → A} {h k : PowerSeries A}

theorem power_coeff (hp : p.Prime) (e : Expansion D a t h) (j : ℕ) :
    coeff (p^(j+1)) h =
      coeff (p^(j+1)) (partialCurve (p := p) (endpoint D a) t (j+1)) + t j := by
  rw [e _ (j+1+1) (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self _)),
    step hp a t _ _ le_rfl,ite_eq_left rfl,param]

theorem unique_params (hp : p.Prime) (e : Expansion D a t h) (e' : Expansion D a s k)
    (he : ∀ j : ℕ, coeff (p^(j+1)) h = coeff (p^(j+1)) k) : t = s := by
  funext j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have eq := he j
    rw [power_coeff hp e,power_coeff hp e',curve_congr (p := p) (F := endpoint D a)
      (N := j+1) (t := t) (s := s) (fun i hi => ih i (by omega))] at eq
    exact add_left_cancel eq

theorem curve_one (a : D.e.range →+* A) (t : ℕ → A) :
    partialCurve (p := p) (endpoint D a) t 1 = X := by
  simp [partialCurve,fold,param,zero_plus_X (endpoint_law a)]

theorem low (_hp : p.Prime) (e : Expansion D a t h) (i : ℕ) (hi : i < p) :
    coeff i h = coeff i X := by
  rw [e i 1 (by simpa),curve_one]

theorem first (hp : p.Prime) (e : Expansion D a t h) : coeff p h = t 0 := by
  have eq := power_coeff hp e 0
  simpa [curve_one,coeff_X,hp.ne_one] using eq

theorem identity_expansion (a : D.e.range →+* A) : Expansion D a 0 X := by
  intro n N hn
  cases N with
  | zero =>
    simp only [pow_zero] at hn
    simp [show n = 0 by omega,partialCurve,fold]
  | succ N =>
    suffices partialCurve (p := p) (endpoint D a) 0 (N+1) = X by rw [this]
    clear hn
    induction N with
    | zero => exact curve_one a _
    | succ N ih =>
      unfold partialCurve at *
      rw [fold,ih]
      simp [param,plus_zero (endpoint_law a) constantCoeff_X]

theorem primitive (hp : p.Prime) (e : Expansion D a t h) (e' : Expansion D b s k) :
    coeff p (h.subst k) = t 0 + s 0 := by
  have hk : constantCoeff k = 0 := by
    rw [← coeff_zero_eq_constantCoeff,low hp e' 0 hp.pos,coeff_zero_eq_constantCoeff,constantCoeff_X]
  have hh : coeff 1 h = 1 := by rw [low hp e 1 hp.one_lt,coeff_one_X]
  have sk := HasSubst.of_constantCoeff_zero' hk
  have sx := HasSubst.of_constantCoeff_zero' (constantCoeff_X (R := A))
  have eq : coeff p (h.subst k) - coeff p (h.subst (X : PowerSeries A)) = s 0 := by
    rw [coeff_subst' sk,coeff_subst' sx,← finsum_sub_distrib (coeff_subst_finite' sk _ _)
      (coeff_subst_finite' sx _ _),finsum_eq_single _ 1]
    · simp [hh,first hp e',coeff_X,hp.ne_one]
    intro j hj
    rw [higher_agree hk constantCoeff_X (low hp e') hj,sub_self]
  rw [X_subst,first hp e,sub_eq_iff_eq_add'] at eq
  exact eq

theorem identity_iso (a : D.e.range →+* A) : Iso D a a X := by
  refine ⟨constantCoeff_X,coeff_one_X,?_⟩
  rw [subst_X (HasSubst.of_constantCoeff_zero (endpoint_zero a)),subst_X (.X _),subst_X (.X _)]
  have eq : ![MvPowerSeries.X (R := A) (0 : Fin 2),MvPowerSeries.X (1 : Fin 2)] =
      MvPowerSeries.X := by funext i; fin_cases i <;> rfl
  rw [eq,MvPowerSeries.subst_self]
  rfl

theorem iso_apply (e : Iso D a b h) {σ : Type*} {x y : MvPowerSeries σ A}
    (hx : x.constantCoeff = 0) (hy : y.constantCoeff = 0) :
    h.subst ((endpoint D b).subst ![x,y]) =
      (endpoint D a).subst ![h.subst x,h.subst y] := by
  have hs := pair_subst hx hy
  have hz (i : Fin 2) : MvPowerSeries.constantCoeff
      (h.subst (MvPowerSeries.X (R := A) i)) = 0 :=
    constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X _) _ e.1
  have eq := congrArg (MvPowerSeries.subst (R := A) ![x,y]) e.2.2
  rw [MvPowerSeries.subst_comp_subst_apply (pair_subst (hz 0) (hz 1)) hs] at eq
  unfold PowerSeries.subst at *
  rw [MvPowerSeries.subst_comp_subst_apply
    (HasSubst.of_constantCoeff_zero (endpoint_zero b)).const hs] at eq
  refine eq.trans ?_
  congr 1
  funext i
  fin_cases i <;> simp [MvPowerSeries.subst_comp_subst_apply (HasSubst.X _).const hs,MvPowerSeries.subst_X hs]

theorem compose_iso (e : Iso D a b h) (e' : Iso D b c k) : Iso D a c (h.subst k) := by
  have sk := HasSubst.of_constantCoeff_zero' e'.1
  refine ⟨constantCoeff_subst_eq_zero e'.1 _ e.1,?_,?_⟩
  · rw [coeff_one_comp e'.1,e.2.1,e'.2.1,one_mul]
  have hz (i : Fin 2) : MvPowerSeries.constantCoeff
      (k.subst (MvPowerSeries.X (R := A) i)) = 0 :=
    constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X _) _ e'.1
  rw [subst_comp_subst_apply sk (HasSubst.of_constantCoeff_zero (endpoint_zero c)),
    e'.2.2,iso_apply e (hz 0) (hz 1),subst_comp_subst_apply sk (.X _),
    subst_comp_subst_apply sk (.X _)]

theorem swap {F : Binary A} (hf : IsLaw F) {x y : PowerSeries A}
    (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) :
    plus F x y = plus F y x := by
  obtain ⟨f,rfl,_⟩ := (universal F).mp hf
  have eq := congrArg (MvPowerSeries.map f) universal_swap
  rw [map_pair f _ (MvPowerSeries.constantCoeff_X _) (MvPowerSeries.constantCoeff_X _),
    MvPowerSeries.map_X,MvPowerSeries.map_X] at eq
  unfold plus
  conv => lhs; arg 2; rw [← eq]
  rw [MvPowerSeries.subst_comp_subst_apply MvPowerSeries.HasSubst.X_X (pair_subst hx hy)]
  congr 1
  funext i
  fin_cases i <;> simp [MvPowerSeries.subst_X (pair_subst hx hy)]

theorem fold_delta {F : Binary A} (hf : IsLaw F) (hz : MvPowerSeries.constantCoeff F = 0)
    {x y : ℕ → PowerSeries A} (hx : ∀ j, constantCoeff (x j) = 0)
    (hy : ∀ j, constantCoeff (y j) = 0) {n : ℕ}
    (he : ∀ j i, i < n → coeff i (x j) = coeff i (y j)) (m i : ℕ) (hi : i ≤ n) :
    coeff i (fold F x m) - coeff i (fold F y m) =
      ∑ j ∈ Finset.range m, (coeff i (x j) - coeff i (y j)) := by
  induction m generalizing i with
  | zero => simp [fold]
  | succ m ih =>
    have ht : ∀ k < i, coeff k (fold F x m) = coeff k (fold F y m) := by
      intro k hk
      apply sub_eq_zero.mp
      rw [ih k (by omega)]
      exact Finset.sum_eq_zero fun j _ => sub_eq_zero.mpr (he j k (by omega))
    have ha := fold_zero hz hx m
    have hb := fold_zero hz hy m
    have e := plus_leading hf ha (hx m) (hy m) (n := i) (fun k hk => he m k (by omega))
    have e' := plus_leading hf (hy m) ha hb ht
    rw [swap hf (hy m) ha,swap hf (hy m) hb] at e'
    rw [fold,fold,Finset.sum_range_succ,← ih i hi,← e,← e']
    abel

theorem iso_map {B : Type*} [CommRing B] (e : Iso D a b h) (f : A →+* B) :
    Iso D (f.comp a) (f.comp b) (map f h) := by
  refine ⟨mapped_zero _ e.1,by rw [coeff_map,e.2.1,map_one],?_⟩
  have hz (i : Fin 2) : MvPowerSeries.constantCoeff
      (h.subst (MvPowerSeries.X (R := A) i)) = 0 :=
    constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X _) _ e.1
  have eq := congrArg (MvPowerSeries.map f) e.2.2
  rw [map_subst (HasSubst.of_constantCoeff_zero (endpoint_zero b)),map_pair f _ (hz 0) (hz 1),
    map_subst (.X _),map_subst (.X _),MvPowerSeries.map_X,MvPowerSeries.map_X] at eq
  exact eq

theorem iso_fold (e : Iso D a b h) {x : ℕ → PowerSeries A}
    (hx : ∀ j, constantCoeff (x j) = 0) (m : ℕ) :
    h.subst (fold (endpoint D b) x m) =
      fold (endpoint D a) (fun j => h.subst (x j)) m := by
  induction m with
  | zero => simp [fold,subst_zero_of_constantCoeff_zero e.1]
  | succ m ih =>
    rw [fold,fold,plus,iso_apply e (fold_zero (endpoint_zero b) hx m) (hx m),ih]
    rfl

theorem iso_roots (hp : p.Prime) (d : Construction D) (e : Iso D a b h)
    {q : ℕ} (hq : q.Prime) (hne : q ≠ p) :
    fold (endpoint D ((inc A q).comp a)) (rotations q h) q = 0 := by
  have hc := (hp.coprime_iff_not_dvd.mpr fun hd => hne (hq.eq_one_or_self_of_dvd _ hd |>.resolve_left hp.ne_one).symm)
  let f := b.comp D.e.rangeRestrict
  have ht : typical D f := by
    rw [(represents hp d).fixed]
    ext x
    exact congrArg b (Subtype.ext (DFunLike.congr_fun (represents.{0} hp d).idem x))
  have hr := rootEquation_map (law_zero p) (avg_zero hp d (n := 1) (by simp))
    (avg_zero hp d (hc.mul_right (by simp))) (d.roots q 1 hc (by simp) (by simp)) f
  rw [mul_one,d.avg_one,map_X,ht q hq hne] at hr
  change fold (endpoint D ((inc A q).comp b)) (fun _ => map (inc A q) 0) q =
    fold (endpoint D ((inc A q).comp b)) (rotations q X) q at hr
  rw [map_zero,fold_all_zero (endpoint_zero _)] at hr
  have eq := iso_fold (iso_map e (inc A q)) (rot_zero constantCoeff_X q) q
  rw [← hr,subst_zero_of_constantCoeff_zero (mapped_zero _ e.1)] at eq
  simp only [rotations,map_X,subst_X (.smul_X' _)] at eq
  exact eq.symm

theorem rotation_coeff {q n : ℕ} (hd : q ∣ n) (h : PowerSeries A) (j : ℕ) :
    coeff n (rotations q h j) = inc A q (coeff n h) := by
  have hq : AdjoinRoot.root (Polynomial.cyclotomic q A) ^ q = 1 := by
    have eq := AdjoinRoot.mk_eq_zero.mpr (Polynomial.cyclotomic.dvd_X_pow_sub_one q A)
    rwa [map_sub,map_pow,map_one,AdjoinRoot.mk_X,sub_eq_zero] at eq
  have he : (AdjoinRoot.root (Polynomial.cyclotomic q A)^j)^n = 1 := by
    obtain ⟨i,rfl⟩ := hd
    rw [← pow_mul,mul_comm j,pow_mul,pow_mul,hq,one_pow,one_pow]
  rw [rotations,← rescale_eq_subst,coeff_rescale,he,one_mul,coeff_map]

theorem iso_ext (hp : p.Prime) (d : Construction D) (hl : localAt p A)
    (e : Iso D a b h) (e' : Iso D a c k)
    (he : ∀ j : ℕ, coeff (p^(j+1)) h = coeff (p^(j+1)) k) : h = k := by
  nontriviality A
  ext1 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · rw [hn,coeff_zero_eq_constantCoeff,e.1,e'.1]
    obtain ⟨i,m,hm,hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
    by_cases hm1 : m = 1
    · rw [hnm,hm1,mul_one]
      cases i with
      | zero => rw [pow_zero,e.2.1,e'.2.1]
      | succ i => exact he i
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hm1
    have hc := (hp.coprime_iff_not_dvd.mpr hm).of_dvd_right hd
    have hne : q ≠ p := by rintro rfl; exact hm hd
    have hd' : q ∣ n := by rw [hnm]; exact dvd_mul_of_dvd_right hd _
    have heq := fold_delta (endpoint_law ((inc A q).comp a)) (endpoint_zero _)
      (rot_zero e.1 q) (rot_zero e'.1 q) (n := n)
      (fun j l hlt => by simp only [rotations,← rescale_eq_subst,coeff_rescale,coeff_map,ih l hlt])
      q n le_rfl
    rw [iso_roots hp d e hq hne,iso_roots hp d e' hq hne,sub_self] at heq
    simp only [rotation_coeff hd',Finset.sum_const,Finset.card_range,nsmul_eq_mul] at heq
    have hu : IsUnit (q : Cyc A q) := by simpa using (hl q hc).map (inc A q)
    apply AdjoinRoot.of.injective_of_monic_of_degree_pos (Polynomial.cyclotomic.monic q A)
      (Polynomial.degree_cyclotomic_pos q A hq.pos)
    exact sub_eq_zero.mp (hu.mul_right_eq_zero.mp heq.symm)

def extract (a : D.e.range →+* A) (h : PowerSeries A) (j : ℕ) : A :=
  coeff (p^(j+1)) h - coeff (p^(j+1))
    (partialCurve (p := p) (endpoint D a) (fun i => if _ : i < j then extract a h i else 0) (j+1))
termination_by j

theorem extract_eq (a : D.e.range →+* A) (h : PowerSeries A) (j : ℕ) :
    extract a h j = coeff (p^(j+1)) h - coeff (p^(j+1))
      (partialCurve (p := p) (endpoint D a) (extract a h) (j+1)) := by
  rw [extract]
  congr 2
  exact curve_congr fun i hi => dite_eq_left (by omega)

theorem recover (hp : p.Prime) (d : Construction D) (hl : localAt p A)
    (exist : ∀ (t : ℕ → A) h, Expansion D a t h → ∃ b, Iso D a b h)
    (e : Iso D a b h) : ∃! t, Expansion D a t h := by
  obtain ⟨k,ek,_⟩ := expands hp a (extract a h)
  obtain ⟨c,ec⟩ := exist _ _ ek
  have eq : h = k := by
    apply iso_ext hp d hl e ec
    intro j
    rw [power_coeff hp ek,extract_eq,add_sub_cancel]
  have eh : Expansion D a (extract a h) h := by subst k; exact ek
  exact ⟨_,eh,fun _ et => unique_params hp et eh fun _ => rfl⟩

theorem right_unique (e : Iso D a b h) (e' : Iso D a c h) : b = c := by
  have eq : endpoint D b = endpoint D c :=
    cancel_log e.1 (e.2.1.symm ▸ isUnit_one) (endpoint_zero b) (endpoint_zero c)
      (e.2.2.trans e'.2.2.symm)
  have he : b.comp D.e.rangeRestrict = c.comp D.e.rangeRestrict := law_ext eq
  ext x
  obtain ⟨y,rfl⟩ := RingHom.rangeRestrict_surjective D.e x
  exact DFunLike.congr_fun he y

theorem expansion_map {B : Type*} [CommRing B] (hp : p.Prime)
    (e : Expansion D a t h) (f : A →+* B) :
    Expansion D (f.comp a) (fun j => f (t j)) (map f h) := by
  intro n N hn
  have eq : map f (partialCurve (p := p) (endpoint D a) t N) =
      partialCurve (p := p) (endpoint D (f.comp a)) (fun j => f (t j)) N := by
    unfold partialCurve
    rw [map_fold _ (endpoint_zero _) (term_zero hp t)]
    congr 1
    funext i
    have he (x : A) (y : PowerSeries A) : map f (x • y) = f x • map f y := by
      ext1 j
      rw [coeff_map,coeff_smul,coeff_smul,coeff_map,smul_eq_mul,smul_eq_mul,map_mul]
    rw [he,map_pow,map_X]
    cases i <;> simp [param]
  rw [← eq,coeff_map,coeff_map,e n N hn]

open Hazewinkel

theorem local_W (D : Data p) : localAt p (W D) := by
  intro n hn
  simpa using (local_self p n hn).map
    ((MvPolynomial.C : D.e.range →+* W D).comp D.e.rangeRestrict)

theorem faithful (hp : p.Prime) (d : Construction D) :
    ∃ (i : W D →+* QPoly) (l : EndQ), Function.Injective i ∧
      ∀ x : D.e.range, l (D.chart x) = i (MvPolynomial.C x) := by
  let f := ev (local_self p) (fun j => G p (2*j))
  let g := ev (local_W D) (fun n => if n % 2 = 0 then
    MvPolynomial.C (D.e.rangeRestrict (G p (n/2))) else MvPolynomial.X (n/2))
  have gf : g.comp f = (MvPolynomial.C : D.e.range →+* W D).comp D.e.rangeRestrict := by
    apply G_ext
    intro j
    simp [g,f,ev_G]
  obtain ⟨u,hu,_⟩ := polynomial_points (D := D) (f.comp D.e.range.subtype)
    (fun j => G p (2*j+1))
  have gu : g.comp u = RingHom.id (W D) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      have hx := DFunLike.congr_fun hu.1 x
      change u (MvPolynomial.C x) = f x at hx
      change g (u (MvPolynomial.C x)) = MvPolynomial.C x
      rw [hx,← RingHom.comp_apply,gf,RingHom.comp_apply]
      exact congrArg MvPolynomial.C (retract hp d x)
    · intro j
      change g (u (MvPolynomial.X j)) = MvPolynomial.X j
      rw [hu.2]
      unfold g
      rw [ev_G]
      simp [show (2*j+1)/2 = j by omega]
  obtain ⟨l,hl⟩ := rationalize hp f
  refine ⟨(embedding hp).comp u,l,(embedding_inj hp).comp
    (Function.LeftInverse.injective (g := g) (f := u) (fun x => DFunLike.congr_fun gu x)),?_⟩
  intro x
  rw [chart_eq hp d,hl,RingHom.comp_apply]
  exact congrArg (embedding hp) (DFunLike.congr_fun hu.1 x).symm

def HasLog (F : Binary A) (l : PowerSeries A) :=
  l.subst F = l.subst (MvPowerSeries.X (0 : Fin 2)) +
    l.subst (MvPowerSeries.X (1 : Fin 2))

theorem left_log (d : Construction D) {i : W D →+* QPoly} {l : EndQ}
    (hl : ∀ x : D.e.range, l (D.chart x) = i (MvPolynomial.C x)) :
    HasLog (endpoint D (i.comp MvPolynomial.C)) (map l.toRingHom (retained p)) := by
  have eq := congrArg (MvPowerSeries.map l.toRingHom) (log_image d)
  rw [map_subst (HasSubst.of_constantCoeff_zero (mapped_law_zero _)),map_add,
    map_subst (.X _),map_subst (.X _),MvPowerSeries.map_X,MvPowerSeries.map_X,
    MvPowerSeries.map_map] at eq
  have he : l.toRingHom.comp (D.chart.comp D.e) =
      (i.comp MvPolynomial.C).comp D.e.rangeRestrict := RingHom.ext fun x => hl (D.e.rangeRestrict x)
  rw [he] at eq
  exact eq

theorem coeff_log_curve (hp : p.Prime) (e : Expansion D a t h)
    {l : PowerSeries A} (hz : constantCoeff l = 0) (hl : HasLog (endpoint D a) l)
    (n N : ℕ) (hn : n < p^N) :
    coeff n (l.subst h) = ∑ j ∈ Finset.range N,
      coeff n ((rescale (param t j) l).subst (X^(p^j) : PowerSeries A)) := by
  have hh : constantCoeff h = 0 := by
    rw [← coeff_zero_eq_constantCoeff,low hp e 0 hp.pos,coeff_zero_eq_constantCoeff,constantCoeff_X]
  have eq : coeff n (l.subst h) =
      coeff n (l.subst (partialCurve (p := p) (endpoint D a) t N)) := by
    rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hh),
      coeff_subst' (HasSubst.of_constantCoeff_zero' (curve_zero hp a t N))]
    apply finsum_congr
    intro j
    rw [pow_agree (n := p^N) (y := partialCurve (p := p) (endpoint D a) t N)
      (fun i hi => e i N hi) j n hn]
  rw [eq,partialCurve,log_fold (endpoint_zero a) hz hl (term_zero hp t),map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [rescale_eq_subst,subst_comp_subst_apply (.smul_X' _) (.X_pow (pow_ne_zero _ hp.ne_zero)),
    subst_smul (.X_pow (pow_ne_zero _ hp.ne_zero)),subst_X (.X_pow (pow_ne_zero _ hp.ne_zero))]

theorem log_curve (hp : p.Prime) {a : D.e.range →+* QPoly} {t : ℕ → QPoly}
    {h : PowerSeries QPoly} (e : Expansion D a t h) (l : EndQ)
    (hl : HasLog (endpoint D a) (map l.toRingHom (retained p))) :
    let y := (map l.toRingHom (retained p)).subst h
    (∀ n, (¬ ∃ j : ℕ, n = p^j) → coeff n y = 0) ∧
    ∀ n, coeff (p^n) y = ∑ j ∈ Finset.range (n+1),
      l (ell p j) * param t (n-j) ^ (p^j) := by
  classical
  have eq := coeff_log_curve hp e (mapped_zero _ (retained_zero p)) hl
  dsimp only
  constructor
  · intro n hn
    rw [eq n n (Nat.lt_pow_self hp.one_lt)]
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_subst_X_pow (pow_ne_zero _ hp.ne_zero)]
    split
    next hd =>
      rw [coeff_rescale,coeff_map,retained,coeff_mk,ite_eq_right,map_zero,mul_zero,map_zero]
      rintro ⟨i,hi⟩
      exact hn ⟨i+j,by rw [pow_add,← hi,Nat.div_mul_cancel hd]⟩
    rfl
  intro n
  rw [eq _ (n+1) (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self _)),
    ← Finset.sum_range_reflect (fun j => l (ell p j) * param t (n-j) ^ (p^j)) (n+1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : p^n / p^j = p^(n-j) := by
    conv => lhs; lhs; rw [show n = n-j+j by omega,pow_add]
    exact Nat.mul_div_cancel _ (pow_pos hp.pos _)
  rw [coeff_subst_X_pow (pow_ne_zero _ hp.ne_zero),ite_eq_left (pow_dvd_pow p hle),
    he,coeff_rescale,coeff_map,retained,coeff_mk,ite_eq_left ⟨n-j,rfl⟩,
    show n+1-1-j = n-j by omega,show n-(n-j) = j by omega,mul_comm]
  rfl

theorem transport (e : Expansion D a t h) (hp : p.Prime) :
    ∃ F : Binary A, MvPowerSeries.constantCoeff F = 0 ∧
      h.subst F = MvPowerSeries.subst
        ![h.subst (MvPowerSeries.X (0 : Fin 2)),h.subst (MvPowerSeries.X (1 : Fin 2))]
        (endpoint D a) := by
  have hh : constantCoeff h = 0 := by
    rw [← coeff_zero_eq_constantCoeff,low hp e 0 hp.pos,coeff_zero_eq_constantCoeff,constantCoeff_X]
  have hu : IsUnit (coeff 1 h) := by rw [low hp e 1 hp.one_lt,coeff_one_X]; exact isUnit_one
  let x (j : Fin 2) := h.subst (MvPowerSeries.X (R := A) j)
  have hx (j : Fin 2) : MvPowerSeries.constantCoeff (x j) = 0 :=
    constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X _) _ hh
  let G := MvPowerSeries.subst ![x 0,x 1] (endpoint D a)
  have hg : MvPowerSeries.constantCoeff G = 0 :=
    MvPowerSeries.constantCoeff_subst_eq_zero (pair_subst (hx 0) (hx 1))
      (by intro i; fin_cases i; exact hx 0; exact hx 1) (endpoint_zero a)
  have hi := constantCoeff_substInvOfIsUnit h hu
  refine ⟨(h.substInvOfIsUnit hu).subst G,constantCoeff_subst_eq_zero hg _ hi,?_⟩
  rw [← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hi)
    (HasSubst.of_constantCoeff_zero hg),subst_substInvOfIsUnit_right _ hh,
    subst_X (HasSubst.of_constantCoeff_zero hg)]

theorem transport_logarithm {i : A →+* QPoly} {l : PowerSeries QPoly}
    (hl : HasLog (endpoint D (i.comp a)) l)
    (hh : constantCoeff h = 0) {F : Binary A} (hz : MvPowerSeries.constantCoeff F = 0)
    (he : h.subst F = MvPowerSeries.subst
        ![h.subst (MvPowerSeries.X (0 : Fin 2)),h.subst (MvPowerSeries.X (1 : Fin 2))]
        (endpoint D a)) :
    HasLog (MvPowerSeries.map i F) (l.subst (map i h)) := by
  have hx (j : Fin 2) : MvPowerSeries.constantCoeff
      (h.subst (MvPowerSeries.X (R := A) j)) = 0 :=
    constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X _) _ hh
  have eq := congrArg (MvPowerSeries.map i) he
  rw [map_subst (HasSubst.of_constantCoeff_zero hz),map_pair i _ (hx 0) (hx 1),
    map_subst (.X _),map_subst (.X _),MvPowerSeries.map_X,MvPowerSeries.map_X] at eq
  have hg := mapped_zero i hh
  have hy (j : Fin 2) : MvPowerSeries.constantCoeff
      ((map i h).subst (MvPowerSeries.X (R := QPoly) j)) = 0 :=
    constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X _) _ hg
  have hs := pair_subst (hy 0) (hy 1)
  have hf : MvPowerSeries.constantCoeff (MvPowerSeries.map i F) = 0 := by
    rw [MvPowerSeries.constantCoeff_map,hz,map_zero]
  change HasLog (MvPowerSeries.map i (endpoint D a)) l at hl
  have ha : MvPowerSeries.constantCoeff (MvPowerSeries.map i (endpoint D a)) = 0 := by
    rw [MvPowerSeries.constantCoeff_map,endpoint_zero,map_zero]
  unfold HasLog at *
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hg)
    (HasSubst.of_constantCoeff_zero hf),eq,← subst_ps _ ha hs,hl,
    MvPowerSeries.subst_add hs,subst_ps _ (MvPowerSeries.constantCoeff_X _) hs,
    subst_ps _ (MvPowerSeries.constantCoeff_X _) hs,MvPowerSeries.subst_X hs,
    MvPowerSeries.subst_X hs,subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hg) (.X _),
    subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hg) (.X _)]
  rfl

theorem rational_right {y : PowerSeries QPoly} (hz : constantCoeff y = 0)
    (ho : coeff 1 y = 1) (hs : ∀ n, (¬ ∃ j : ℕ, n = p^j) → coeff n y = 0) :
    ∃ r : EndQ, map r.toRingHom logarithm = y ∧ map r.toRingHom (retained p) = y := by
  classical
  let r : EndQ := MvPolynomial.aeval fun k => coeff (k+2) y
  have he : map r.toRingHom logarithm = y := by
    ext1 n
    rw [coeff_map]
    match n with
    | 0 => rw [coeff_zero_eq_constantCoeff,log_zero,map_zero,hz]
    | 1 => simp [logarithm,ho]
    | k+2 => simp [logarithm,r]
  refine ⟨r,he,?_⟩
  ext1 n
  rw [coeff_map,retained,coeff_mk]
  split
  · rw [← coeff_map,he]
  next hn => rw [map_zero,hs n hn]

theorem realize_right (hp : p.Prime) (d : Construction D) {F : Binary (W D)}
    (hz : MvPowerSeries.constantCoeff F = 0) {i : W D →+* QPoly} (hi : Function.Injective i)
    {r : EndQ} (hl : HasLog (MvPowerSeries.map i F) (map r.toRingHom logarithm))
    (hr : map r.toRingHom (retained p) = map r.toRingHom logarithm) :
    ∃ b : D.e.range →+* W D, endpoint D b = F ∧
      ∀ x : D.e.range, r (D.chart x) = i (b x) := by
  have hf : MvPowerSeries.constantCoeff (MvPowerSeries.map i F) = 0 := by
    rw [MvPowerSeries.constantCoeff_map,hz,map_zero]
  have he : MvPowerSeries.map i F = MvPowerSeries.map (r.toRingHom.comp D.chart) (law p) := by
    apply cancel_log (mapped_zero r.toRingHom log_zero)
      (by rw [coeff_map]; exact log_unit.map _) hf (mapped_law_zero _)
    rw [hl,chart_eq hp d,mapped_log hp]
  have hF := reflect_law i hi hz (he.symm ▸ law_mapped (r.toRingHom.comp D.chart))
  obtain ⟨f,hf',_⟩ := (classify (local_W D) F).mp hF
  have heq : i.comp f = r.toRingHom.comp D.chart := by
    apply law_ext
    rw [← MvPowerSeries.map_map,hf',he]
  have ht : typical D f := by
    rw [(represents hp d).fixed]
    have hd : (i.comp f).comp D.e = i.comp f := by
      rw [heq,RingHom.comp_assoc,chart_project d,← RingHom.comp_assoc,chart_eq hp d]
      apply law_ext
      apply cancel_log (mapped_zero r.toRingHom log_zero)
        (by rw [coeff_map]; exact log_unit.map _) (mapped_law_zero _) (mapped_law_zero _)
      have eq := mapped_log hp (r.toRingHom.comp (project p))
      rw [map_comp,RingHom.comp_apply,project_log,hr] at eq
      rw [eq,mapped_log hp]
    exact RingHom.ext fun x => hi (DFunLike.congr_fun hd x)
  obtain ⟨b,hb,_⟩ := ((represents hp d).factor f).mp ht
  refine ⟨b,by rw [endpoint,hb,hf'],?_⟩
  intro x
  change (r.toRingHom.comp D.chart) x = _
  rw [← heq,← hb,RingHom.comp_apply,RingHom.comp_apply,retract hp d]

theorem units : unitsType := by
  intro p hp D d v hv
  obtain ⟨i,l,hi,hl⟩ := faithful hp d
  obtain ⟨h,e,_⟩ := expands hp (D := D) (MvPolynomial.C : D.e.range →+* W D) MvPolynomial.X
  have hz : constantCoeff h = 0 := by
    rw [← coeff_zero_eq_constantCoeff,low hp e 0 hp.pos,coeff_zero_eq_constantCoeff,constantCoeff_X]
  have ho : coeff 1 h = 1 := by rw [low hp e 1 hp.one_lt,coeff_one_X]
  obtain ⟨F,hF,he⟩ := transport e hp
  have hlog := left_log d hl
  have ht := transport_logarithm hlog hz hF he
  obtain ⟨hs,hm⟩ := log_curve hp (expansion_map hp e i) l hlog
  let y := (map l.toRingHom (retained p)).subst (map i h)
  have yz : constantCoeff y = 0 :=
    constantCoeff_subst_eq_zero (mapped_zero i hz) _ (mapped_zero _ (retained_zero p))
  have yo : coeff 1 y = 1 := by
    unfold y
    rw [coeff_one_comp (mapped_zero i hz),coeff_map,coeff_map,ho,
      ← project_log,coeff_map]
    simp [logarithm]
  obtain ⟨r,hr,hr'⟩ := rational_right yz yo hs
  obtain ⟨b,hb,hbr⟩ := realize_right hp d hF hi (r := r) (by rw [hr]; exact ht)
    (hr'.trans hr.symm)
  have formula (n : ℕ) : r (ell p n) = ∑ j ∈ Finset.range (n+1),
      l (ell p j) * i (param (MvPolynomial.X : ℕ → W D) (n-j)) ^ (p^j) := by
    change r.toRingHom (coeff (p^n) logarithm) = _
    rw [← coeff_map,hr]
    refine (hm n).trans (Finset.sum_congr rfl ?_)
    intro j _
    cases n-j <;> simp [param]
  refine ⟨b,h,⟨hz,ho,by rw [hb,he]⟩,e,?_,i,l,r,hi,hl,hbr,formula⟩
  have hv0 : D.chart (v 0) = (p : QPoly) * ell p 1 := by simpa using (hv 0).symm
  have he1 : r (ell p 1) = i (MvPolynomial.X 0) + l (ell p 1) := by
    simpa [Finset.sum_range_succ,param,show ell p 0 = 1 by simp [ell,logarithm]] using formula 1
  apply hi
  rw [map_sub,map_mul,map_natCast,← hbr,← hl,hv0,map_mul,map_mul,map_natCast,map_natCast,he1]
  ring

theorem exists_right (hp : p.Prime) (d : Construction D) (e : Expansion D a t h) :
    ∃ b, Iso D a b h := by
  obtain ⟨v,hv,_⟩ := (hazewinkel.{0} p hp D d).2
  obtain ⟨b,k,ek,et,_⟩ := units p hp D d v hv
  obtain ⟨f,⟨ha,ht⟩,_⟩ := polynomial_points a t
  have eq := expansion_map hp et f
  rw [ha,show (fun j => f (MvPolynomial.X j)) = t from funext ht] at eq
  have he := iso_map ek f
  rw [ha,(expands hp a t).unique eq e] at he
  exact ⟨_,he⟩

theorem points : pointsType.{u} := by
  intro p hp D d A inst hl a t
  refine ⟨polynomial_points a t,expands hp a t,?_,?_⟩
  · intro h e
    obtain ⟨b,hb⟩ := exists_right hp d e
    exact ⟨b,hb,fun _ he => right_unique he hb⟩
  intro b h e
  exact recover hp d hl (fun _ _ => exists_right hp d) e

theorem operations : operationsType.{u} := by
  intro p hp D d A inst hl a
  refine ⟨⟨identity_iso a,identity_expansion a⟩,?_⟩
  intro b c h k t s e e' ht hs
  have ec := compose_iso e e'
  obtain ⟨r,hr,hu⟩ := (points p hp D d hl a t).2.2.2 c _ ec
  exact ⟨ec,r,⟨hr,(first hp hr).symm.trans (primitive hp ht hs)⟩,fun _ h' => hu _ h'.1⟩

end IndexGeometry.TOP05.Lazard.Cartier.Strict
