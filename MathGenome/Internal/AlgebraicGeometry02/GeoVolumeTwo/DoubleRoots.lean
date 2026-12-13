import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DoubleCharts
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DoubleRoots
open IsLocalRing MvPowerSeries GeoVolumeTwo.DoubleCharts
universe u
noncomputable section
namespace GeoVolumeTwo.DoubleRoots
variable {k : Type u} [Field k]
local notation "t" => (X (0 : Fin 3) : S k)
local notation "x" => (X (1 : Fin 3) : S k)
local notation "z" => (X (2 : Fin 3) : S k)
local notation "m" => maximalIdeal (S k)
set_option maxHeartbeats 1200000

theorem normalChartAt : Specs.GeoVolumeTwo.DoubleRoots.normalChartAt k := by
  intro g hg R _ _ _ j hj hker
  have aux (w : S k) (hw : j w = 0) : w ∈ m^2 := by
    have he : w ∈ RingHom.ker j := hw
    rw [hker, Ideal.mem_span_singleton] at he
    obtain ⟨r,rfl⟩ := he
    exact Ideal.mul_mem_right _ _ hg
  refine ⟨R, inferInstance, inferInstance, inferInstance, j, ?_, ?_, ?_⟩
  · change g ∈ RingHom.ker j
    rw [hker]
    exact Ideal.subset_span (Set.mem_singleton _)
  · intro h
    have e := linear_zero _ (aux _ h) 0
    simp [X_def] at e
  · rintro ⟨b,hb⟩
    obtain ⟨r,rfl⟩ := hj b
    have e := linear_zero _ (aux (z-t*r) (by rw [map_sub,map_mul,hb,sub_self])) 2
    have ez := X_dvd_iff.mp (dvd_mul_right t r) (Finsupp.single 2 1) (by simp)
    rw [map_sub, ez] at e
    simp [X_def] at e

open Polynomial in
private theorem divides {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (a b u v : R) (ha : a ≠ 0) (h : b^2+a*(b*u+a*v) = 0) : a ∣ b := by
  let K := FractionRing R
  let _ : Field K := inferInstanceAs (Field (FractionRing R))
  let j := algebraMap R K
  have hi : Function.Injective j := IsFractionRing.injective R K
  have ne : j a ≠ 0 := fun e => ha ((injective_iff_map_eq_zero _).mp hi a e)
  have hy : IsIntegral R (j b / j a) := by
    refine ⟨Polynomial.X^2 + (Polynomial.X*Polynomial.C u + Polynomial.C v),
      monic_X_pow_add ?_, ?_⟩
    · compute_degree!
    · simp only [eval₂_add,eval₂_mul,eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C]
      change (j b / j a)^2 + (j b / j a*j u+j v) = 0
      have e := congrArg j h
      simp only [map_add,map_mul,map_pow,map_zero] at e
      field_simp
      linear_combination e
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hy
  exact ⟨r,hi (by rw [map_mul,show j r = _ from hr,mul_div_cancel₀ _ ne])⟩

private theorem nonvanish (g U V : S k) (H : Cubic k) (i : Dir k)
    (he : g = z^2+t*((center H i).eval 1 x + z*U+t*V)) (hn : Normal g) : H.nz := by
  by_contra h
  unfold Cubic.nz at h
  push Not at h
  have hz : (center H i).eval 1 x = 0 := by
    cases i <;> simp [center,Cubic.eval,h.1,h.2.1,h.2.2.1,h.2.2.2]
  obtain ⟨R,_,_,_,j,hj,ht,hd⟩ := hn
  rw [he,hz,zero_add,map_add,map_pow,map_mul,map_add,map_mul,map_mul] at hj
  exact hd (divides _ _ _ _ ht hj)

private theorem mapPow (F : S k →ₐ[k] S k) (ht : t ∣ F t) (hx : t ∣ F x)
    (hz : t ∣ F z) {n : ℕ} {w : S k} (hw : w ∈ m^n) : t^n ∣ F w := by
  have hm : (m).map F ≤ Ideal.span {t} := by
    conv_lhs => rw [vars]
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    apply Ideal.mem_span_singleton.mpr
    fin_cases i
    · exact ht
    · exact hx
    · exact hz
  have h := Ideal.mem_map_of_mem F hw
  rw [Ideal.map_pow] at h
  simpa only [Ideal.span_singleton_pow,Ideal.mem_span_singleton] using Ideal.pow_right_mono hm n h

private theorem cutOrder (w : S k) (h : z^2+t*w ∈ m^2) : constantCoeff w = 0 := by
  have h2 : z^2 ∈ m^2 := Ideal.pow_mem_pow (mem_var 2) 2
  have he := linear_zero _ (show t*w ∈ m^2 by simpa using sub_mem h h2) 0
  rw [X_def,coeff_monomial_mul] at he
  simpa [coeff_zero_eq_constantCoeff_apply] using he

private theorem expand (f g : S k) (H : Cubic k) (i : Dir k)
    (hf : Jet f H) (hs : ChartAt f g i) :
    ∃ U V : S k, g = z^2+t*((center H i).eval 1 x + z*U+t*V) := by
  obtain ⟨u,hu,hf⟩ := hf
  obtain ⟨F,hz,hp,he⟩ := hs
  have ht : t ∣ F t ∧ t ∣ F x := by
    cases i <;> simp_all only [dvd_refl,dvd_mul_right,and_self]
  have hv := mapPow F ht.1 ht.2 (by rw [hz]; exact dvd_mul_right _ _) hf
  obtain ⟨U,hU⟩ := mapPow F ht.1 ht.2 (by rw [hz]; exact dvd_mul_right _ _) hu
  obtain ⟨V,hV⟩ := hv
  refine ⟨U,V,mul_left_cancel₀ (pow_ne_zero 2 (t_ne (k:=k))) ?_⟩
  have hc (a : k) : F (C a) = C a := F.commutes a
  simp only [map_sub,map_pow,map_mul,he,hz,hU] at hV
  have hH : F (H.eval t x) = t^3*(center H i).eval 1 x := by
    cases i <;> obtain ⟨h1,h2⟩ := hp <;>
      simp only [center,Cubic.eval,map_add,map_mul,map_pow,hc,h1,h2,map_ofNat] <;> ring
  rw [hH] at hV
  linear_combination hV

theorem restrictionAt : Specs.GeoVolumeTwo.DoubleRoots.restrictionAt k := by
  intro f g H i hf hs
  obtain ⟨U,V,e⟩ := expand f g H i hf hs
  refine ⟨⟨U,V,e⟩, nonvanish g U V H i e, fun h => ?_⟩
  rw [e] at h
  simpa [Cubic.eval] using cutOrder _ h

private theorem mulM {a b : S k} (ha : a ∈ m) (hb : b ∈ m) : a*b ∈ m^2 := by
  rw [pow_two]
  exact Ideal.mul_mem_mul ha hb

private theorem remM (a : S k) : a - C (constantCoeff a) ∈ m :=
  (const_zero _).mpr (by simp)

private theorem tailM (H : Cubic k) (U V : S k) (ha : H.a = 0) :
    H.eval 1 x + z*U+t*V - (C (constantCoeff V)*t+C H.b*x+C (constantCoeff U)*z) ∈ m^2 := by
  have h := add_mem (add_mem (mulM (mem_var 2) (remM U)) (mulM (mem_var 0) (remM V)))
    (Ideal.mul_mem_left _ (C H.c + C H.d*x) (mulM (mem_var 1) (mem_var 1)))
  convert h using 1
  simp only [Cubic.eval,ha,map_zero]
  ring

private theorem shear (g U V : S k) (H : Cubic k)
    (he : g = z^2+t*(H.eval 1 x + z*U+t*V))
    (r : k) (F : S k →ₐ[k] S k) (ht : F t = t) (hx : F x = x) (hz : F z = z+C r*t) :
    F g = z^2+t*(H.eval 1 x + z*(F U+2*C r)+t*(F V+C r*F U+C r^2)) := by
  have hc (a : k) : F (C a) = C a := F.commutes a
  simp only [he,Cubic.eval,map_add,map_mul,map_pow,map_one,hc,ht,hx,hz]
  ring

private theorem residueF (F : S k →ₐ[k] S k) (ht : F t ∈ m) (hx : F x ∈ m)
    (hz : F z ∈ m) (U : S k) : constantCoeff (F U) = constantCoeff U := by
  have hm : (m).map F ≤ m := by
    conv_lhs => rw [vars]
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    fin_cases i
    · exact ht
    · exact hx
    · exact hz
  have h := (const_zero _).mp (hm (Ideal.mem_map_of_mem F (remM U)))
  rwa [map_sub,show F (C (constantCoeff U)) = C (constantCoeff U) from F.commutes _, map_sub,
    constantCoeff_C,sub_eq_zero] at h

private theorem orderBound (n : ℕ) (w : S k) (hw : w ∈ m^n) : (n : ℕ∞) ≤ w.order := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hw
    refine Submodule.mul_induction_on (C := fun a : S k => ((n+1 : ℕ) : ℕ∞) ≤ a.order) hw ?_ ?_
    · intro a ha b hb
      rw [Nat.cast_succ]
      exact (add_le_add (ih a ha)
        (one_le_order_iff_constCoeff_eq_zero.mpr ((const_zero _).mp hb))).trans le_order_mul
    · exact fun _ _ ha hb => (le_min ha hb).trans min_order_le_add

private theorem low (w : S k) (hw : t*w ∈ m^3) :
    constantCoeff w = 0 ∧ ∀ i, coeff (Finsupp.single i 1) w = 0 := by
  have aux (d : Fin 3 →₀ ℕ) (hd : d.degree < 2) : coeff d w = 0 := by
    have he := coeff_of_lt_order (f := t*w) (d := Finsupp.single 0 1 + d)
      (lt_of_lt_of_le (by norm_cast; simp; omega) (orderBound 3 _ hw))
    rw [X_def,coeff_monomial_mul] at he
    simpa using he
  exact ⟨by simpa [coeff_zero_eq_constantCoeff_apply] using aux 0 (by simp),
    fun i => aux _ (by simp)⟩

private theorem clean (H : Cubic k) (U V : S k)
    (hw : t*(H.eval 1 x+z*U+t*V) ∈ m^3) :
    H.a = 0 ∧ H.b = 0 ∧ U ∈ m ∧ V ∈ m := by
  obtain ⟨ha,hl⟩ := low _ hw
  have ha' : H.a = 0 := by simpa [Cubic.eval] using ha
  have h (i : Fin 3) := linear_zero _ (tailM H U V ha') i
  have h' (i : Fin 3) : coeff (Finsupp.single i 1)
      (C (constantCoeff V)*t+C H.b*x+C (constantCoeff U)*z) = 0 := by
    exact (sub_eq_zero.mp ((map_sub _ _ _).symm.trans (h i))).symm.trans (hl i)
  refine ⟨ha', ?_, (const_zero _).mpr ?_, (const_zero _).mpr ?_⟩
  · simpa [coeff_C_mul,X_def,coeff_monomial,Finsupp.ext_iff,Fin.forall_fin_succ,Finsupp.single_apply] using h' 1
  · simpa [coeff_C_mul,X_def,coeff_monomial,Finsupp.ext_iff,Fin.forall_fin_succ,Finsupp.single_apply] using h' 2
  · simpa [coeff_C_mul,X_def,coeff_monomial,Finsupp.ext_iff,Fin.forall_fin_succ,Finsupp.single_apply] using h' 0

theorem normalizeAt : Specs.GeoVolumeTwo.DoubleRoots.normalizeAt k := by
  intro g U V H he hg
  rw [he] at hg
  have ha : H.a = 0 := by simpa [Cubic.eval] using cutOrder _ hg
  refine ⟨⟨constantCoeff V,H.b,constantCoeff U,0,0,1⟩,?_,rfl,rfl,rfl,?_⟩
  · unfold Leading
    rw [he,pow_succ' _ 2]
    convert Ideal.mul_mem_mul (mem_var 0) (tailM H U V ha) using 1
    simp [Quad.series,Quad.val]
    ring
  rintro ⟨s,a,b,c,h⟩
  have h1 := h 0 1 0
  have h2 := h 0 0 1
  have h3 := h 1 0 0
  have h4 := h 1 1 0
  have h5 := h 1 0 1
  simp [Quad.atPt, Quad.val] at h1 h2 h3 h4 h5
  have hc : c ≠ 0 := by intro e; simp [e] at h2
  have hb : b = 0 := by
    by_contra hn
    have hs : s ≠ 0 := by intro e; simp [e] at h2
    simp [hs,hn] at h1
  rw [hb,add_zero,← h3] at h4
  have hB : H.b = 0 := by linear_combination h4
  let r := -a/c
  have hu : constantCoeff U + 2*r = 0 := by
    dsimp [r]
    field_simp
    linear_combination c*h5 - c*h3 - (2*a+c)*h2
  have hv : constantCoeff V + r*constantCoeff U + r^2 = 0 := by
    rw [show constantCoeff U = -(2*r) from eq_neg_of_add_eq_zero_left hu]
    dsimp [r]
    field_simp
    linear_combination c^2*h3 - a^2*h2
  let v : Fin 3 → S k := ![t,x,z+C r*t]
  have ok : HasSubst v := hasSubst_of_constantCoeff_zero (by intro i; fin_cases i <;> simp [v])
  let F : S k →ₐ[k] S k := substAlgHom ok
  have ht : F t = t := substAlgHom_X ok 0
  have hx : F x = x := substAlgHom_X ok 1
  have hz : F z = z+C r*t := substAlgHom_X ok 2
  have res := residueF F (by rw [ht]; exact mem_var _) (by rw [hx]; exact mem_var _)
    ((const_zero _).mpr (by simp [hz]))
  refine ⟨hB,F g,⟨r,F,ht,hx,hz,rfl⟩,?_⟩
  rw [shear _ _ _ _ he r F ht hx hz,add_sub_cancel_left,pow_succ' _ 2]
  apply Ideal.mul_mem_mul (mem_var 0)
  have hu0 : constantCoeff (F U+2*C r) = 0 := by simp [res,map_ofNat,hu]
  have hv0 : constantCoeff (F V+C r*F U+C r^2) = 0 := by simp [res,hv]
  have hh := tailM H (F U+2*C r) (F V+C r*F U+C r^2) ha
  rw [hu0,hv0,hB] at hh
  simpa using hh

private theorem jetOfForm (h U V : S k) (H : Cubic k) (a b e : k)
    (he : h = z^2+t*(H.eval 1 x+z*U+t*V))
    (ha : H.a = 0) (hb : H.b = 0) (hu : U ∈ m)
    (hv : V-(C a*t+C b*x+C e*z) ∈ m^2) : Jet h ⟨a,b,H.c,0⟩ := by
  refine ⟨t*U+C e*t^2, add_mem (mulM (mem_var _) hu)
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (mem_var _) 2)),?_⟩
  have h1 : t^2*(V-(C a*t+C b*x+C e*z)) ∈ m^4 := by
    rw [show 4 = 2+2 from rfl,pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (mem_var _) 2) hv
  have h2 : t*x^3 ∈ m^4 := by
    rw [pow_succ' _ 3]
    exact Ideal.mul_mem_mul (mem_var _) (Ideal.pow_mem_pow (mem_var _) 3)
  convert add_mem h1 (Ideal.mul_mem_left _ (C H.d) h2) using 1
  simp only [he,Cubic.eval,ha,hb,map_zero]
  ring

private theorem switch (h U V : S k) (H : Cubic k) (a e : k)
    (he : h = z^2+t*(H.eval 1 x+z*U+t*V))
    (ha : H.a = 0) (hb : H.b = 0) (hc : H.c = 0) (hu : U ∈ m)
    (hv : V-(C a*t+C 0*x+C e*z) ∈ m^2)
    (g : S k) (hg : ChartAt h g .infinity) :
    (g - z^2 ∈ m^3 ∧ Jet g ⟨0,H.d,0,0⟩) ∧
    ∀ w, Shift g w → w - z^2 ∈ m^3 → Jet w ⟨0,H.d,0,0⟩ := by
  obtain ⟨F,hz,⟨ht,hx⟩,hf⟩ := hg
  have mp {n : ℕ} {p : S k} (h : p ∈ m^n) := mapPow F (ht ▸ dvd_mul_right _ _ : t ∣ F t) (by rw [hx]) (by rw [hz]; exact dvd_mul_right _ _) h
  obtain ⟨B,hB⟩ := mp hv
  obtain ⟨A,hA⟩ := mp (show U ∈ m^1 by simpa)
  rw [pow_one] at hA
  have hC (d : k) : F (C d) = C d := F.commutes d
  simp only [map_sub,map_add,map_mul,hC,ht,hz,map_zero,zero_mul,add_zero] at hB
  let J : Cubic k := ⟨0,0,0,a⟩
  let U' := x*A+C e*x^2
  let V' := C H.d*x+x^2*B
  have eq : g = z^2+t*(J.eval 1 x+z*U'+t*V') := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (t_ne (k:=k)))
    rw [← hf,he]
    simp only [J,U',V',Cubic.eval,ha,hb,hc,map_add,map_mul,map_pow,hC,ht,hx,hz,hA,
      sub_eq_iff_eq_add.mp hB,map_zero,map_one]
    ring
  have hu' : U' ∈ m := (const_zero _).mpr (by simp [U'])
  have hv' : V' ∈ m := (const_zero _).mpr (by simp [V'])
  constructor
  · constructor
    · rw [eq,add_sub_cancel_left,pow_succ' _ 2]
      apply Ideal.mul_mem_mul (mem_var 0)
      have hh := tailM J U' V' rfl
      rw [(const_zero _).mp hu',(const_zero _).mp hv'] at hh
      simpa [J] using hh
    · refine jetOfForm _ _ _ J 0 H.d 0 eq rfl rfl hu' ?_
      simpa [V'] using (Ideal.mul_mem_right B _ (Ideal.pow_mem_pow (mem_var (k:=k) 1) 2))
  rintro w ⟨r,G,gt,gx,gz,rfl⟩ hg
  have es := shear _ _ _ _ eq r G gt gx gz
  rw [es,add_sub_cancel_left] at hg
  obtain ⟨hja,hjb,hgu,hgv⟩ := clean _ _ _ hg
  have hG (d : k) : G (C d) = C d := G.commutes d
  have hr : r = 0 := by
    rw [const_zero] at hgv
    simpa [V',U',gx,hG] using hgv
  subst r
  refine jetOfForm _ _ _ J 0 H.d 0 es hja hjb hgu ?_
  simpa [V',gx,hG] using (Ideal.mul_mem_right (G B) _ (Ideal.pow_mem_pow (mem_var (k:=k) 1) 2))

theorem transitionAt : Specs.GeoVolumeTwo.DoubleRoots.transitionAt k := by
  intro f h H i hf hs
  obtain ⟨g,hg,hn,⟨r,F,ht,hx,hz,rfl⟩,hm⟩ := hs
  obtain ⟨U,V,e⟩ := expand _ _ _ _ hf hg
  have he := shear _ _ _ _ e r F ht hx hz
  rw [he,add_sub_cancel_left] at hm
  obtain ⟨ha,hb,hu,hv⟩ := clean _ _ _ hm
  obtain ⟨a,b,c,hl⟩ := linear_part _ hv
  refine ⟨nonvanish _ _ _ _ _ e hn,ha,hb,b,a,jetOfForm _ _ _ _ _ _ _ he ha hb hu hl,?_⟩
  rintro hc rfl
  constructor
  · exact fun g hg => (switch _ _ _ _ _ _ he ha hb hc hu hl g hg).1
  · rintro w ⟨g,hg,_,sh,hw⟩
    exact (switch _ _ _ _ _ _ he ha hb hc hu hl g hg).2 w sh hw

private theorem separate (H : Cubic k) (r s : k)
    (hr : (center H (.finite r)).a = 0) (hr' : (center H (.finite r)).b = 0)
    (hs : (center H (.finite s)).a = 0) (hs' : (center H (.finite s)).b = 0)
    (hne : r ≠ s) : H.d = 0 ∧ H.c = 0 ∧ H.b = 0 ∧ H.a = 0 := by
  simp only [center] at *
  have hd : H.d = 0 := by
    apply (mul_eq_zero.mp (show (r-s)^3*H.d = 0 by
      linear_combination (r-s)*(hr'+hs')-2*(hr-hs))).resolve_left (pow_ne_zero 3 (sub_ne_zero.mpr hne))
  have hc : H.c = 0 := by
    rw [hd] at hr hs hr'
    apply (mul_eq_zero.mp (show (r-s)^2*H.c = 0 by
      linear_combination hs-hr+(r-s)*hr')).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hne))
  simp [hc,hd] at hr'
  exact ⟨hd,hc,hr',by simpa [hd,hc,hr'] using hr⟩

theorem uniqueAt : Specs.GeoVolumeTwo.DoubleRoots.uniqueAt k := by
  intro H hn i j ha hb hc hd
  cases i <;> cases j
  · rename_i r s
    by_cases e : r = s
    · rw [e]
    obtain ⟨h1,h2,h3,h4⟩ := separate _ _ _ ha hb hc hd e
    simp [Cubic.nz,h1,h2,h3,h4] at hn
  · simp only [center] at *
    simp [hc,hd] at hb
    simp [hc,hd,hb] at ha
    simp [Cubic.nz,ha,hb,hc,hd] at hn
  · simp only [center] at *
    simp [ha,hb] at hd
    simp [ha,hb,hd] at hc
    simp [Cubic.nz,ha,hb,hc,hd] at hn
  · rfl

private theorem stableDouble (f : ℕ → S k) (i : ℕ → Dir k)
    (hs : ∀ n, Step (f n) (f (n+1)) (i n)) (n : ℕ) (a b c : k)
    (hj : Jet (f n) ⟨a,b,c,0⟩) (hc : c ≠ 0) : Stable i := by
  have aux (l : ℕ) (hl : n ≤ l) : ∃ u v, Jet (f l) ⟨u,v,c,0⟩ := by
    induction l,hl using Nat.le_induction with
    | base => exact ⟨a,b,hj⟩
    | succ l _ ih =>
      obtain ⟨u,v,h⟩ := ih
      obtain ⟨_,_,hb,B,A,H,_⟩ := transitionAt _ _ _ _ h (hs l)
      cases e : i l with
      | infinity => rw [e] at hb; exact (hc hb).elim
      | finite r => exact ⟨A,B,by simpa [e,center] using H⟩
  refine ⟨n,fun l hl e => ?_⟩
  obtain ⟨u,v,h⟩ := aux l hl
  have hb := (transitionAt _ _ _ _ h (hs l)).2.2.1
  rw [e] at hb
  exact hc hb

private theorem atInfinity (f : ℕ → S k) (i : ℕ → Dir k)
    (hs : ∀ n, Step (f n) (f (n+1)) (i n)) (n : ℕ) (a b : k)
    (hj : Jet (f n) ⟨a,b,0,0⟩) : i n = .infinity ∧ (b ≠ 0 → Stable i) := by
  obtain ⟨hn,ha,hb,B,A,H,_⟩ := transitionAt _ _ _ _ hj (hs n)
  cases e : i n with
  | infinity =>
    rw [e] at H
    exact ⟨rfl,stableDouble f i hs _ _ _ b H⟩
  | finite r =>
    simp [e,center] at hb
    simp [e,center,hb] at ha
    simp [Cubic.nz,ha,hb] at hn

private theorem stableJet (f : ℕ → S k) (i : ℕ → Dir k)
    (hs : ∀ n, Step (f n) (f (n+1)) (i n)) (H : Cubic k) (hj : Jet (f 0) H) : Stable i := by
  obtain ⟨hn,ha,hb,b,a,h,sw⟩ := transitionAt _ _ _ _ hj (hs 0)
  by_cases hc : (center H (i 0)).c = 0
  · rw [hc] at h
    obtain ⟨e,hb'⟩ := atInfinity f i hs _ _ _ h
    by_cases h0 : b = 0
    · have h1 := hs 1
      rw [e] at h1
      have h2 := (sw hc h0).2 _ h1
      apply (atInfinity f i hs _ _ _ h2).2
      intro hd
      cases E : i 0 <;> simp only [E,center] at ha hb hc hd
      · simp [hd] at hc
        simp [hd,hc] at hb
        simp [hd,hc,hb] at ha
        simp [Cubic.nz,ha,hb,hc,hd] at hn
      · simp [Cubic.nz,ha,hb,hc,hd] at hn
    exact hb' h0
  exact stableDouble f i hs _ _ _ _ h hc

theorem nonsquareTailAt [IsAlgClosed k] : Specs.GeoVolumeTwo.DoubleRoots.nonsquareTailAt k := by
  intro q g i hn h0 hs
  have aux (n : ℕ) : ¬ (q n).square ∧ (∀ u v, (q n).singular 0 u v → u = 0 ∧ v = 0) := by
    induction n with
    | zero => exact ⟨hn,h0⟩
    | succ n ih =>
      have h := hs n
      cases e : i n with
      | infinity =>
        rw [e] at h
        obtain ⟨u,v,hu,hh⟩ := h
        obtain ⟨rfl,rfl⟩ := ih.2 u v hu
        simp at hh
      | finite r =>
        rw [e] at h
        obtain ⟨b,hq,hd,he,hl⟩ := h
        have ne := (factors _ _ _ hq.1 ih.1).2
        rw [← hd,← he,← hl] at ne
        refine ⟨fun h' => ne (square_discr _ h'),?_⟩
        rintro u v ⟨_,_,h1,h2⟩
        exact unique_radical _ _ _ _ _ ne (by simpa using h1) (by simpa using h2)
  intro n e
  have h := hs n
  rw [e] at h
  obtain ⟨u,v,hu,hh⟩ := h
  obtain ⟨rfl,rfl⟩ := (aux n).2 u v hu
  simp at hh

private def BinaryPart (w : S k) : Prop :=
  ∃ (H : Cubic k) (u : S k), u ∈ m^2 ∧ w-H.eval t x-z*u ∈ m^4

private theorem addPart (p q : S k) (hp : BinaryPart p) (hq : BinaryPart q) :
    BinaryPart (p+q) := by
  obtain ⟨H,u,hu,hp⟩ := hp
  obtain ⟨J,v,hv,hq⟩ := hq
  refine ⟨⟨H.a+J.a,H.b+J.b,H.c+J.c,H.d+J.d⟩,u+v,add_mem hu hv,?_⟩
  convert add_mem hp hq using 1
  simp only [Cubic.eval,map_add]
  ring

private def lin (a b : k) : S k := C a*t+C b*x
private theorem linMem (a b : k) : lin a b ∈ m :=
  (const_zero _).mpr (by simp [lin])

private theorem productPart (p q w : S k) (hp : p ∈ m) (hq : q ∈ m) (hw : w ∈ m) :
    BinaryPart (p*q*w) := by
  obtain ⟨a,b,c,h1⟩ := linear_part p hp
  obtain ⟨d,e,l,h2⟩ := linear_part q hq
  obtain ⟨r,s,v,h3⟩ := linear_part w hw
  let A := lin a b
  let B := lin d e
  let D := lin r s
  have hA : A ∈ m := linMem _ _
  have hB : B ∈ m := linMem _ _
  have four (u y : S k) (hu : u ∈ m^2) (hy : y ∈ m^2) : u*y ∈ m^4 := by
    rw [show 4 = 2+2 from rfl,pow_add]
    exact Ideal.mul_mem_mul hu hy
  refine ⟨⟨a*d*r,a*d*s+(a*e+b*d)*r,(a*e+b*d)*s+b*e*r,b*e*s⟩,
    C c*(q*w)+C l*(A*w)+C v*(A*B),
    add_mem (add_mem (Ideal.mul_mem_left _ _ (mulM hq hw))
      (Ideal.mul_mem_left _ _ (mulM hA hw))) (Ideal.mul_mem_left _ _ (mulM hA hB)),?_⟩
  have aux : (Cubic.mk (a*d*r) (a*d*s+(a*e+b*d)*r)
      ((a*e+b*d)*s+b*e*r) (b*e*s)).eval t x = A*B*D := by
    simp only [Cubic.eval,map_add,map_mul,A,B,D,lin]
    ring
  rw [aux]
  change p-(A+C c*z) ∈ m^2 at h1
  change q-(B+C l*z) ∈ m^2 at h2
  change w-(D+C v*z) ∈ m^2 at h3
  convert add_mem (add_mem (four _ _ h1 (mulM hq hw)) (four _ _ h2 (mulM hA hw)))
    (four _ _ h3 (mulM hA hB)) using 1
  ring

theorem existenceAt : Specs.GeoVolumeTwo.DoubleRoots.existenceAt k := by
  intro f hf
  change BinaryPart (f-z^2)
  rw [pow_succ _ 2,pow_two] at hf
  refine Submodule.mul_induction_on (C := BinaryPart) hf ?_ addPart
  intro y hy w hw
  refine Submodule.mul_induction_on (C := fun p => BinaryPart (p*w)) hy ?_ ?_
  · exact fun p hp q hq => productPart p q w hp hq hw
  · intro p q hp hq
    rw [add_mul]
    exact addPart _ _ hp hq

theorem tailAt : Specs.GeoVolumeTwo.DoubleRoots.tailAt k := by
  intro f i h hs
  obtain ⟨H,hj⟩ := existenceAt _ h
  exact stableJet _ _ hs H hj

theorem normalChart : Specs.GeoVolumeTwo.DoubleRoots.normalChart.{u} := by
  intro k _
  exact normalChartAt (k := k)

theorem existence : Specs.GeoVolumeTwo.DoubleRoots.existence.{u} := by
  intro k _
  exact existenceAt (k := k)

theorem restriction : Specs.GeoVolumeTwo.DoubleRoots.restriction.{u} := by
  intro k _
  exact restrictionAt (k := k)

theorem normalize : Specs.GeoVolumeTwo.DoubleRoots.normalize.{u} := by
  intro k _
  exact normalizeAt (k := k)

theorem transition : Specs.GeoVolumeTwo.DoubleRoots.transition.{u} := by
  intro k _
  exact transitionAt (k := k)

theorem unique : Specs.GeoVolumeTwo.DoubleRoots.unique.{u} := by
  intro k _
  exact uniqueAt (k := k)

theorem tail : Specs.GeoVolumeTwo.DoubleRoots.tail.{u} := by
  intro k _
  exact tailAt (k := k)

theorem nonsquareTail : Specs.GeoVolumeTwo.DoubleRoots.nonsquareTail.{u} := by
  intro k _ _
  exact nonsquareTailAt (k := k)

end GeoVolumeTwo.DoubleRoots
