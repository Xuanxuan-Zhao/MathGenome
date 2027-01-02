import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Hazewinkel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Cartier

noncomputable section
namespace IndexGeometry.TOP05.Lazard.Cartier
universe u
open PowerSeries
variable {p : ℕ} {D : Data p}
namespace Hazewinkel

def w (p : ℕ) (k : ℕ) : QPoly :=
  p * ell p (k+1) - ∑ j ∈ Finset.range k,
    if _h : j < k then ell p (k-j) * w p j ^ (p^(k-j)) else 0
termination_by k

theorem w_eq (p k : ℕ) : w p k =
    p * ell p (k+1) - ∑ j ∈ Finset.range k, ell p (k-j) * w p j ^ (p^(k-j)) := by
  rw [w]
  congr 1
  exact Finset.sum_congr rfl fun j hj => dite_eq_left (Finset.mem_range.mp hj)

theorem chart_eq (hp : p.Prime) (c : Construction D) : D.chart = embedding hp := by
  apply law_ext
  apply cancel_log log_zero log_unit (mapped_law_zero _) (mapped_law_zero _)
  rw [log_law c,emb_log hp]

/- Work with the universal law and the Cartier coordinate g. The variable here
   is the p-th root of the paper’s T, so the first surviving degree is p. -/
def target (p : ℕ) := p • filterLog p (retained p)

theorem roots (hp : p.Prime) : ∃ t, Realizes hp t (target p) := by
  have ht := total_eq hp p hp.pos (coordinate_zero hp)
  rw [show logarithm.subst (map (embedding hp) (coordinate hp)) = retained p from
    (construction hp).log_g] at ht
  have hx (n : ℕ) : ∃ x, embedding hp x = coeff n (exponential.subst (target p)) := by
    apply scalar_lift hp.pos _ (coeff n (total p p (coordinate hp)))
    rw [← coeff_map,ht,coeff_map]; rfl
  choose x hx using hx
  let t := PowerSeries.mk x
  have he : map (embedding hp) t = exponential.subst (target p) := by
    ext1 n
    rw [coeff_map,show t = PowerSeries.mk x from rfl,coeff_mk,hx]
  have hz : constantCoeff (target p) = 0 := by
    rw [target,map_nsmul,filter_zero (retained_zero p),smul_zero]
  refine ⟨t,?_,?_⟩
  · apply embedding_inj hp
    rw [map_zero,← coeff_zero_eq_constantCoeff,← coeff_map,he,coeff_zero_eq_constantCoeff]
    exact constantCoeff_subst_eq_zero hz _ exp_zero
  · rw [he,← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero exp_zero)
      (HasSubst.of_constantCoeff_zero hz),exponential,subst_substInvOfIsUnit_right _ log_zero,
      subst_X (HasSubst.of_constantCoeff_zero hz)]

def term (p j : ℕ) : PowerSeries QPoly :=
  (rescale (w p j) (retained p)).subst (X^(p^(j+1)) : PowerSeries QPoly)

theorem term_real (hp : p.Prime) (j : ℕ) {x : L p} (hx : embedding hp x = w p j) :
    ∃ a, Realizes hp a (term p j) := by
  have hn : p^(j+1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hz : constantCoeff (rescale x (coordinate hp)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff,coeff_rescale,coeff_zero_eq_constantCoeff,coordinate_zero,mul_zero]
  refine ⟨(rescale x (coordinate hp)).subst (X^(p^(j+1)) : PowerSeries (L p)),?_,?_⟩
  · rw [constantCoeff_subst_X_pow hn,hz,map_zero]
  have he : map (embedding hp) (rescale x (coordinate hp)) =
      rescale (w p j) (map (embedding hp) (coordinate hp)) := by
    ext1 n
    rw [coeff_map,coeff_rescale,map_mul,map_pow,hx,coeff_rescale,coeff_map]
  have em := map_subst (h := embedding hp) (.X_pow hn) (rescale x (coordinate hp))
  change map _ _ = (map _ _).subst (map (embedding hp) (X ^ p^(j+1))) at em
  rw [em,map_pow,map_X,
    ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero (mapped_zero _ hz)) (.X_pow hn),
    he,rescale_eq_subst,← subst_comp_subst_apply
      (HasSubst.of_constantCoeff_zero (mapped_zero _ (coordinate_zero hp))) (.smul_X' _),
    ← rescale_eq_subst,show logarithm.subst (map (embedding hp) (coordinate hp)) = retained p from
      (construction hp).log_g]
  rfl

theorem term_coeff (hp : p.Prime) (j k : ℕ) :
    coeff (p^(k+1)) (term p j) =
      if j ≤ k then ell p (k-j) * w p j ^ (p^(k-j)) else 0 := by
  classical
  simp only [term,coeff_subst_X_pow (pow_ne_zero _ hp.ne_zero),Nat.pow_dvd_pow_iff_le_right hp.one_lt,
    Nat.add_le_add_iff_right]
  split
  next h =>
    have he : p^(k+1) / p^(j+1) = p^(k-j) := by
      conv => lhs; lhs; rw [show k+1 = k-j+(j+1) by omega,pow_add]
      exact Nat.mul_div_cancel _ (pow_pos hp.pos _)
    rw [he,coeff_rescale,retained,coeff_mk,ite_eq_left ⟨k-j,rfl⟩]
    exact mul_comm _ _
  rfl

theorem nonpower (hp : p.Prime) (n : ℕ) (hn : ¬ ∃ k : ℕ, n = p^(k+1)) :
    coeff n (target p) = 0 ∧ ∀ j, coeff n (term p j) = 0 := by
  classical
  constructor
  · rw [target,map_nsmul,filterLog,coeff_mk]
    split
    next h =>
      rw [retained,coeff_mk,ite_eq_right,smul_zero]
      rintro ⟨_|k,rfl⟩
      · exact hp.not_dvd_one (by simpa using h)
      · exact hn ⟨k,rfl⟩
    exact smul_zero _
  · intro j
    rw [term,coeff_subst_X_pow (pow_ne_zero _ hp.ne_zero)]
    split
    next h =>
      rw [coeff_rescale,retained,coeff_mk,ite_eq_right,mul_zero,map_zero]
      rintro ⟨i,hi⟩
      apply hn
      refine ⟨i+j,?_⟩
      rw [Nat.add_assoc,pow_add,← hi,Nat.div_mul_cancel h]
    rfl

def partLog (p k : ℕ) := ∑ j ∈ Finset.range k, term p j

theorem diff (hp : p.Prime) (k : ℕ) :
    coeff (p^(k+1)) (target p) - coeff (p^(k+1)) (partLog p k) = w p k := by
  classical
  rw [target,map_nsmul,filterLog,coeff_mk,ite_eq_left (dvd_pow_self p (Nat.succ_ne_zero k)),
    retained,coeff_mk,ite_eq_left ⟨k+1,rfl⟩,nsmul_eq_mul,partLog,map_sum,w_eq p k]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [term_coeff hp,ite_eq_left (Finset.mem_range.mp hj).le]

theorem agree (hp : p.Prime) (k n : ℕ) (hn : n < p^(k+1)) :
    coeff n (target p) = coeff n (partLog p k) := by
  by_cases h : ∃ i : ℕ, n = p^(i+1)
  · obtain ⟨i,rfl⟩ := h
    have hi : i < k := by
      by_contra! h
      exact hn.not_ge (Nat.pow_le_pow_right hp.pos (Nat.succ_le_succ h))
    induction k with
    | zero => omega
    | succ k ih =>
      rw [partLog,Finset.sum_range_succ,map_add,term_coeff hp]
      by_cases e : k = i
      · subst k
        rw [ite_eq_left le_rfl,Nat.sub_self,pow_zero,pow_one,show ell p 0 = 1 by simp [ell,logarithm],
          one_mul,← diff hp i,partLog,add_sub_cancel]
      · rw [ite_eq_right (by omega),add_zero]
        exact ih (Nat.pow_lt_pow_right hp.one_lt (by omega)) (by omega)
  obtain ⟨a,b⟩ := nonpower hp n h
  rw [a,partLog,map_sum,Finset.sum_eq_zero (fun j _ => b j)]

/- Subtract the logs of the first k integral summands. At the first possible
   difference, log_delta identifies the residual with an integral coefficient. -/
theorem lift_w (hp : p.Prime) (k : ℕ) : ∃ x, embedding hp x = w p k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have aux (m : ℕ) (hm : m ≤ k) : ∃ b, Realizes hp b (partLog p m) := by
      induction m with
      | zero =>
        exact ⟨_,by simpa [partLog] using realizes_mult (realizes_X hp) 0⟩
      | succ m im =>
        obtain ⟨b,hb,eb⟩ := im (by omega)
        obtain ⟨x,hx⟩ := ih m hm
        obtain ⟨a,ha,ea⟩ := term_real hp m hx
        refine ⟨plus (law p) b a,plus_zero_coeff (law_zero p) hb ha,?_⟩
        rw [map_plus _ _ hb ha,log_plus (mapped_law_zero _) (emb_log hp) (mapped_zero _ hb)
          (mapped_zero _ ha),eb,ea,partLog,partLog,Finset.sum_range_succ]
    obtain ⟨a,ha,ea⟩ := roots hp
    obtain ⟨b,hb,eb⟩ := aux k le_rfl
    have h1 := mapped_zero (embedding hp) ha
    have h2 := mapped_zero (embedding hp) hb
    refine ⟨coeff (p^(k+1)) a - coeff (p^(k+1)) b,?_⟩
    rw [map_sub,← coeff_map,← coeff_map,← log_delta h1 h2,ea,eb,diff hp]
    intro i hi
    apply log_agree h1 h2
    intro j hj
    rw [ea,eb,agree hp k j (hj.trans_lt hi)]

def idx (p k : ℕ) := p^(k+1)-2

theorem idx_eq (hp : p.Prime) (k : ℕ) : idx p k + 2 = p^(k+1) :=
  Nat.sub_add_cancel (Nat.one_lt_pow (Nat.succ_ne_zero _) hp.one_lt)

theorem idx_mono (hp : p.Prime) : StrictMono (idx p) := by
  intro i j h
  have := Nat.pow_lt_pow_right hp.one_lt (Nat.succ_lt_succ h)
  rw [← idx_eq hp,← idx_eq hp] at this
  omega

theorem ell_X (hp : p.Prime) (k : ℕ) : ell p (k+1) = MvPolynomial.X (idx p k) := by
  rw [ell,← idx_eq hp,logarithm,coeff_mk]

theorem ell_weight (hp : p.Prime) (k : ℕ) :
    (ell p k).IsWeightedHomogeneous Nat.succ (p^k-1) := by
  cases k with
  | zero =>
    rw [show ell p 0 = 1 by simp [ell,logarithm],pow_zero,Nat.sub_self]
    exact MvPolynomial.isWeightedHomogeneous_one _ _
  | succ k =>
    rw [ell_X hp,← idx_eq hp]
    exact MvPolynomial.isWeightedHomogeneous_X _ _ _

theorem weight (hp : p.Prime) (k : ℕ) :
    (w p k).IsWeightedHomogeneous Nat.succ (p^(k+1)-1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [w_eq]
    apply MvPolynomial.IsWeightedHomogeneous.sub
    · simpa using (ell_weight hp (k+1)).C_mul (p : ℚ)
    apply MvPolynomial.IsWeightedHomogeneous.sum
    intro j hj
    have h := Finset.mem_range.mp hj
    have he := (ell_weight hp (k-j)).mul ((ih j h).pow (p^(k-j)))
    have ht := Nat.mul_le_mul_left (p^(k-j)) (show 1 ≤ p^(j+1) from pow_pos hp.pos _)
    rw [Nat.mul_one,← pow_add,show k-j+(j+1) = k+1 by omega] at ht
    rw [smul_eq_mul,Nat.mul_sub,← pow_add,show k-j+(j+1) = k+1 by omega,Nat.mul_one,
      show p^(k-j)-1+(p^(k+1)-p^(k-j)) = p^(k+1)-1 by have := pow_pos hp.pos (k-j); omega] at he
    exact he

theorem proj_w (_hp : p.Prime) (k : ℕ) : project p (w p k) = w p k := by
  classical
  have e (i : ℕ) : project p (ell p i) = ell p i := by
    rw [ell,← coeff_map,project_log,retained,coeff_mk,ite_eq_left ⟨i,rfl⟩]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [w_eq,map_sub,map_mul,map_natCast,e,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_mul,e,map_pow,ih _ (Finset.mem_range.mp hj)]

abbrev G (p k : ℕ) := algebraMap Ring (L p) (gen k)
variable {A : Type u} [CommRing A]

theorem G_ext {f g : L p →+* A} (h : ∀ i, f (G p i) = g (G p i)) : f = g := by
  apply IsLocalization.ringHom_ext (S := L p) (denominators p)
  have eq : (f.comp (algebraMap Ring (L p))).comp integral =
      (g.comp (algebraMap Ring (L p))).comp integral := by
    apply MvPolynomial.ringHom_ext
    · intro n
      rw [show (MvPolynomial.C n : ZPoly) = n from map_intCast _ _,map_intCast,map_intCast]
    intro k
    simp only [RingHom.comp_apply,integral_X]
    exact h k
  exact RingHom.ext fun x => by
    obtain ⟨a,rfl⟩ := integral_surjective x
    exact DFunLike.congr_fun eq a

def ev (hl : localAt p A) (a : ℕ → A) : L p →+* A :=
  let f := (MvPolynomial.eval₂Hom (Int.castRingHom A) a).comp presentationEquiv.symm.toRingHom
  IsLocalization.lift (M := denominators p) (g := f) (by
    rintro ⟨_,n,hn,rfl⟩
    simpa using hl n hn)

theorem ev_G (hl : localAt p A) (a : ℕ → A) (i : ℕ) : ev hl a (G p i) = a i := by
  unfold ev G
  rw [IsLocalization.lift_eq,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom,← show presentationEquiv (MvPolynomial.X i) = gen i from integral_X i,
    RingEquiv.symm_apply_apply,MvPolynomial.eval₂Hom_X']

abbrev EndQ := QPoly →ₐ[ℚ] QPoly

theorem rationalize (hp : p.Prime) (t : L p →+* L p) :
    ∃ f : EndQ, ∀ x, f (embedding hp x) = embedding hp (t x) := by
  let a : EndQ := MvPolynomial.aeval fun i => embedding hp (t (G p i))
  let f := a.comp backward
  have he : f.toRingHom.comp (embedding hp) = (embedding hp).comp t := by
    apply G_ext
    intro i
    change f ((embedding hp).comp (algebraMap Ring (L p)) (gen i)) = embedding hp (t (G p i))
    rw [embedding_spec,show chart (gen i) = forward (MvPolynomial.X i) by simp [forward]]
    rw [show f = a.comp backward from rfl,AlgHom.comp_apply,← AlgHom.comp_apply backward forward,
      backward_forward,AlgHom.id_apply]
    exact MvPolynomial.aeval_X _ _
  exact ⟨f, fun x => DFunLike.congr_fun he x⟩

def Below (k : ℕ) (x : QPoly) := ∀ f g : EndQ,
  (∀ i < k, f (MvPolynomial.X i) = g (MvPolynomial.X i)) → f x = g x

/- Truncate the integral Lazard generators. The rational comparison detects
   that this fixes x, so the resulting dependence works even in torsion targets. -/
theorem transfer (hp : p.Prime) (k : ℕ) (x : L p) (hx : Below k (embedding hp x))
    (f g : L p →+* A) (h : ∀ i < k, f (G p i) = g (G p i)) : f x = g x := by
  let t := ev (local_self p) (fun i => if i < k then G p i else 0)
  have ht : f.comp t = g.comp t := by
    apply G_ext
    intro i
    simp only [RingHom.comp_apply,t,ev_G]
    split
    next hi => exact h i hi
    simp
  obtain ⟨a,ha⟩ := rationalize hp t
  have hw (i : ℕ) (hi : i < k) : a (MvPolynomial.X i) = (AlgHom.id ℚ QPoly) (MvPolynomial.X i) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have e := ha (G p i)
      rw [show t (G p i) = G p i by simp [t,ev_G,hi],
        show embedding hp (G p i) = chart (gen i) from DFunLike.congr_fun (embedding_spec hp) _,
        show chart (gen i) = forward (MvPolynomial.X i) by simp [forward],forward_X,
        map_add,map_smul,triangular i a (AlgHom.id ℚ QPoly) (fun j hj => ih j hj (hj.trans hi)),
        AlgHom.id_apply,add_right_inj] at e
      exact (smul_right_injective _ (d_ne _)) e
  have he : t x = x := embedding_inj hp ((ha x).symm.trans (hx _ _ hw))
  simpa only [RingHom.comp_apply,he] using DFunLike.congr_fun ht x

def proj (p : ℕ) : EndQ := by
  classical
  exact MvPolynomial.aeval fun k : ℕ =>
    if ∃ i : ℕ, k+2 = p^i then (MvPolynomial.X k : QPoly) else 0

theorem proj_agree {k : ℕ} {a b : EndQ}
    (h : ∀ i < k, a (MvPolynomial.X i) = b (MvPolynomial.X i)) :
    ∀ i < k, (a.comp (proj p)) (MvPolynomial.X i) = (b.comp (proj p)) (MvPolynomial.X i) := by
  intro i hi
  simp only [AlgHom.comp_apply,proj,MvPolynomial.aeval_X]
  split
  · exact h i hi
  simp

theorem lower_sum (hp : p.Prime) (k : ℕ) :
    Below (idx p k) (∑ j ∈ Finset.range k, ell p (k-j) * w p j ^ (p^(k-j))) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro f g h
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have lt := Finset.mem_range.mp hj
    have e (r : ℕ) (hr : r ≤ k) : f (ell p r) = g (ell p r) := by
      cases r with
      | zero => simp [ell,logarithm]
      | succ r =>
        rw [ell_X hp]
        exact h _ (idx_mono hp hr)
    rw [map_mul,map_mul,e _ (Nat.sub_le _ _),map_pow,map_pow,w_eq p j,map_sub,map_sub,
      map_mul,map_mul,map_natCast,map_natCast,e _ lt,ih j lt f g
        (fun i hi => h i (hi.trans (idx_mono hp lt)))]

theorem lower_v (hp : p.Prime) (k : ℕ) (x : L p) (hx : embedding hp x = w p k) :
    Below (idx p k) (embedding hp (x - G p (idx p k))) := by
  have hd : d (idx p k + 1) = p := by
    rw [d,show idx p k + 1 + 1 = p^(k+1) from idx_eq hp k,
      ite_eq_left (show IsPrimePow (p^(k+1)) from ⟨p,k+1,Nat.prime_iff.mp hp,Nat.succ_pos _,rfl⟩),
      hp.pow_minFac (Nat.succ_ne_zero _)]
  rw [map_sub,hx,show embedding hp (G p (idx p k)) = chart (gen (idx p k)) from
    DFunLike.congr_fun (embedding_spec hp) _,w_eq,ell_X hp]
  have eq (i : ℕ) : chart (gen i) = delta i + (d (i+1) : QPoly) * MvPolynomial.X i := by
    rw [delta,nsmul_eq_mul,sub_add_cancel]
  rw [eq,hd]
  intro a b h
  rw [map_sub,map_sub,map_sub,map_sub,map_add,map_add,lower_sum hp k a b h,
    triangular _ a b h]
  abel

theorem lower_e (hp : p.Prime) (c : Construction D) (i : ℕ) (hi : ¬ ∃ k, idx p k = i) :
    Below i (embedding hp (D.e (G p i))) := by
  classical
  have hn : ¬ ∃ k : ℕ, i+2 = p^k := by
    rintro ⟨_|k,hk⟩
    · simp at hk
    · exact hi ⟨k,by have := idx_eq hp k; omega⟩
  have he := DFunLike.congr_fun (chart_project c) (G p i)
  rw [chart_eq hp c,RingHom.comp_apply,RingHom.comp_apply] at he
  rw [he,show embedding hp (G p i) = chart (gen i) from DFunLike.congr_fun (embedding_spec hp) _,
    show chart (gen i) = delta i + d (i+1) • MvPolynomial.X i by rw [delta,sub_add_cancel],
    map_add,map_nsmul,show project p (MvPolynomial.X i) = 0 by simp [project,hn],smul_zero,add_zero]
  intro a b h
  exact triangular i (a.comp (proj p)) (b.comp (proj p)) (proj_agree h)

variable (v : ℕ → D.e.range)
open Classical in
def assign (hl : localAt p A) (a : ℕ → A) (i : ℕ) : A :=
  if h : ∃ k, idx p k = i then
    a h.choose - ev hl (fun r => if _ : r < i then assign hl a r else 0)
      ((v h.choose : L p) - G p i)
  else 0
termination_by i

theorem exists_map (hp : p.Prime) (hv : ∀ k, embedding hp (v k) = w p k)
    (hl : localAt p A) (a : ℕ → A) : ∃ f : D.e.range →+* A, ∀ k, f (v k) = a k := by
  classical
  let f := ev hl (assign v hl a)
  refine ⟨f.comp D.e.range.subtype,?_⟩
  intro k
  let i := idx p k
  let g := ev hl (fun r => if r < i then assign v hl a r else 0)
  have eq : f ((v k : L p) - G p i) = g ((v k : L p) - G p i) := by
    apply transfer hp i _ (lower_v hp k _ (hv k))
    intro r hr
    simp [f,g,ev_G,hr]
  have hf : f (G p i) = a k - g ((v k : L p) - G p i) := by
    have he : ∃ j, idx p j = i := ⟨k,rfl⟩
    change ev hl _ _ = _
    rw [ev_G,assign,dite_eq_left he,show he.choose = k from (idx_mono hp).injective he.choose_spec]
    rfl
  change f (v k) = a k
  rw [← eq,map_sub] at hf
  exact sub_eq_zero.mp (by linear_combination hf)

theorem retract (hp : p.Prime) (c : Construction D) (x : D.e.range) :
    D.e.rangeRestrict x = x := by
  obtain ⟨_,y,rfl⟩ := x
  exact Subtype.ext (DFunLike.congr_fun (represents.{0} hp c).idem y)

theorem unique_map (hp : p.Prime) (c : Construction D) (hv : ∀ k, embedding hp (v k) = w p k)
    (a b : D.e.range →+* A) (hab : ∀ k, a (v k) = b (v k)) : a = b := by
  let f := a.comp D.e.rangeRestrict
  let g := b.comp D.e.rangeRestrict
  have eq : f = g := by
    apply G_ext
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : ∃ k, idx p k = i
      · obtain ⟨k,rfl⟩ := hi
        have h := transfer hp _ _ (lower_v hp k _ (hv k)) f g ih
        have he : f (v k) = g (v k) := by
          simp only [f,g,RingHom.comp_apply,retract hp c,hab]
        rw [map_sub,map_sub,he,sub_right_inj] at h
        exact h
      · have h := transfer hp _ _ (lower_e hp c i hi) f g ih
        change a (D.e.rangeRestrict (D.e.rangeRestrict (G p i))) =
          b (D.e.rangeRestrict (D.e.rangeRestrict (G p i))) at h
        rw [retract hp c] at h
        exact h
  apply RingHom.ext
  intro x
  simpa only [f,g,RingHom.comp_apply,retract hp c] using DFunLike.congr_fun eq (x : L p)

end Hazewinkel
open Hazewinkel

theorem hazewinkel : hazewinkelType.{u} := by
  intro p hp D c
  have lifts (k : ℕ) : ∃ x : D.e.range, embedding hp x = w p k := by
    obtain ⟨y,hy⟩ := lift_w hp k
    refine ⟨D.e.rangeRestrict y,?_⟩
    have he := DFunLike.congr_fun (chart_project c) y
    rw [chart_eq hp c,RingHom.comp_apply,RingHom.comp_apply,hy,proj_w hp] at he
    exact he
  choose v hv using lifts
  refine ⟨by simp [ell,logarithm],v,?_,?_,?_,?_⟩
  · intro k
    rw [chart_eq hp c]
    simp only [hv]
    rw [w_eq p k,sub_add_cancel]
  · intro k
    rw [chart_eq hp c,hv]
    exact Hazewinkel.weight hp k
  · intro n hn
    simpa using (local_self p n hn).map D.e.rangeRestrict
  · intro A inst hl a
    obtain ⟨f,hf⟩ := exists_map v hp hv hl a
    exact ⟨f,hf,fun g hg => unique_map v hp c hv g f fun k => (hg k).trans (hf k).symm⟩

end IndexGeometry.TOP05.Lazard.Cartier
