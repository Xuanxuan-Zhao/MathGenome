import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FiberOneVariable
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.DivisionModuloIdeal
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.FiberFactors
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section
open Filter Topology Polynomial Function
open scoped Classical
namespace FourVolumes.AN05.FiberOneVariable.Proof
open SpaceCharts
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

theorem representatives : FiberOneVariable.representatives := by
  intro n b a
  have hp : ∀ (g : germRing b) (f : Cn n → ℂ), g.val = (f : Germ (𝓝 b) ℂ) →
      (pull b a g).val = (fun z : Cn (n+1) => f (Fin.init z) : Germ (𝓝 (point b a)) ℂ) := by
    rintro ⟨_,hg⟩ f rfl
    apply Germ.coe_eq.mpr
    filter_upwards with z
    change f ((fun j : Fin n => (z - point b a + 0) j.castSucc) - 0 + b) = _
    congr 1
    ext j
    simp [point, Fin.init]
  have hc : (coord b a).val =
      (fun z : Cn (n+1) => z (Fin.last n) : Germ (𝓝 (point b a)) ℂ) := by
    apply Germ.coe_eq.mpr
    filter_upwards with z
    change (z - point b a + 0) (Fin.last n) + a = _
    simp [point]
  refine ⟨hp,hc,?_⟩
  intro m V W h
  let E : (Cn (n+1) → ℂ) →+* Germ (𝓝 (point b a)) ℂ := Germ.coeRingHom _
  let F := fun j (z : Cn (n+1)) => (W (Fin.init z)).coeff j
  let T := fun z : Cn (n+1) => z (Fin.last n)
  trans E (∑ j ∈ Finset.range (m+1), F j * T ^ j)
  · change (germRing _).subtype (equation h a) = _
    rw [equation,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,map_pow,map_mul,map_pow]
    exact congrArg₂ (· * ·) (hp (coefficient h j) (fun x => (W x).coeff j) rfl)
      (congrArg (· ^ j) hc)
  · apply Germ.coe_eq.mpr
    have ho : IsOpen {z : Cn (n+1) | Fin.init z ∈ V} :=
      h.op.preimage (show Continuous (fun z : Cn (n+1) => (Fin.init z : Cn n)) by
        unfold Fin.init; fun_prop)
    filter_upwards [ho.mem_nhds (show Fin.init (point b a) ∈ V by simpa [point] using h.mem)] with z hz
    simp only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,F,T,eval_eq_sum_range,(h.deg _ hz).2]

section CRT
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] {m : ℕ}

private def normal (c : Fin m → R) : R[X] := ∑ i, C (c i) * X ^ i.val

private lemma low (c : Fin m → R) : (normal c).degree < (m : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  simp only [normal, finsetSum_coeff, C_mul_X_pow_eq_monomial, coeff_monomial]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (show i.val ≠ j by omega)

private lemma crt (A : ι → R[X]) (P : R[X]) (prod : P = ∏ i, A i)
    (cop : Pairwise (IsCoprime on A)) (mon : P.Monic)
    (deg : ∀ [Nontrivial R], P.natDegree = m)
    {B : ι → Type} [∀ i, CommRing (B i)] (f : ∀ i, R[X] →+* B i)
    (hf : ∀ i, Surjective (f i) ∧ RingHom.ker (f i) = Ideal.span {A i}) :
    Bijective (fun c : Fin m → R => fun i => f i (normal c)) := by
  have eq (x y : R[X]) (i : ι) : f i x = f i y ↔ A i ∣ x - y := by
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, (hf i).2, Ideal.mem_span_singleton]
  have onto (y : ∀ i, B i) : ∃ p : R[X], ∀ i, f i p = y i := by
    choose x hx using fun i => (hf i).1 (y i)
    let I := fun i => Ideal.span ({A i} : Set R[X])
    obtain ⟨p,hp⟩ := Ideal.pi_quotient_surjective (I := I)
      (fun i j h => (Ideal.isCoprime_span_singleton_iff _ _).mpr (cop h))
      (fun i => Ideal.Quotient.mk (I i) (x i))
    refine ⟨p,fun i => ?_⟩
    rw [← hx i, eq, ← Ideal.mem_span_singleton]
    exact Ideal.Quotient.eq.mp (hp i)
  cases subsingleton_or_nontrivial R with
  | inl h =>
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ?_⟩
    obtain ⟨p,hp⟩ := onto y
    exact ⟨0,funext fun i => (congrArg (f i) (Subsingleton.elim (normal (0 : Fin m → R)) p)).trans (hp i)⟩
  | inr h =>
    have d : P.degree = (m : WithBot ℕ) := by rw [degree_eq_natDegree mon.ne_zero,deg]
    constructor
    · intro c e he
      have dvd : P ∣ normal c - normal e := by
        rw [prod]
        exact Fintype.prod_dvd_of_coprime cop fun i => (eq _ _ i).mp (congrFun he i)
      have small : (normal c - normal e).degree < P.degree := by
        rw [d]
        exact degree_sub_le _ _ |>.trans_lt (max_lt (low _) (low _))
      have same := sub_eq_zero.mp (((modByMonic_eq_self_iff mon).mpr small).symm.trans
        ((modByMonic_eq_zero_iff_dvd mon).mpr dvd))
      funext i
      have cf (u : Fin m → R) : (normal u).coeff i.val = u i := by
        simp [normal,finsetSum_coeff,C_mul_X_pow_eq_monomial,coeff_monomial, ← Fin.ext_iff]
      exact (cf c).symm.trans ((congrArg (fun p : R[X] => p.coeff i.val) same).trans (cf e))
    · intro y
      obtain ⟨p,hp⟩ := onto y
      let r := p %ₘ P
      have hr : r.degree < (m : WithBot ℕ) := d ▸ degree_modByMonic_lt p mon
      have repr : normal (fun i : Fin m => r.coeff i.val) = r := by
        ext j
        simp only [normal,finsetSum_coeff,C_mul_X_pow_eq_monomial,coeff_monomial]
        by_cases hj : j < m
        · rw [Finset.sum_eq_single (⟨j,hj⟩ : Fin m)]
          · simp
          · exact fun i _ hi => ite_eq_right (fun e => hi (Fin.ext e))
          · simp
        · rw [(degree_lt_iff_coeff_zero _ _).mp hr j (by omega)]
          exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
      refine ⟨fun i => r.coeff i.val, funext fun i => ?_⟩
      change f i (normal _) = y i
      rw [repr, ← hp i,eq]
      exact dvd_trans (show A i ∣ P by rw [prod]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
        (dvd_modByMonic_sub p P)

private lemma normal_eval {T : Type} [CommRing T] (g : R →+* T) (x : T)
    (c : Fin m → R) :
    (eval₂RingHom g x) (normal c) = ∑ i, g (c i) * x ^ i.val := by
  rw [normal,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow]
  simp only [coe_eval₂RingHom,eval₂_C,eval₂_X]

private lemma cop_map {T : Type} [CommRing T] (g : R →+* T)
    {p r : R[X]} (hp : IsCoprime p r) : IsCoprime (p.map g) (r.map g) := by
  change IsCoprime (mapRingHom g p) (mapRingHom g r)
  exact IsCoprime.map (S := T[X]) hp (mapRingHom g)
end CRT

variable {n m : ℕ} {V : Set (Cn n)} {b : Cn n} {W : Cn n → ℂ[X]}
open FiberFactors

private def shift (n : ℕ) (a : ℂ) : (Rn n)[X] →+* (Rn n)[X] :=
  (taylorEquiv (constantGerm n a)).toRingEquiv.toRingHom

private def E (n : ℕ) (a : ℂ) := (evalLast n).comp (shift n a)

private lemma EC (a : ℂ) (u : Rn n) : E n a (C u) = adjoinLast n u := by
  change evalLast n (taylor _ (C u)) = _
  rw [taylor_C]
  exact eval₂_C _ _

private lemma EX (n : ℕ) (a : ℂ) :
    E n a X = coordinateGerm (Fin.last n) + constantGerm (n+1) a := by
  change evalLast n (taylor (constantGerm n a) X) = _
  rw [taylor_X,map_add]
  simp only [evalLast,coe_eval₂RingHom,eval₂_X,eval₂_C]
  rfl

private lemma unit_factor (a c : ℂ) (hne : a ≠ c) (A : (Rn n)[X]) (e : ℕ)
    (ha : A.map (germValue 0) = (X - C c) ^ e) : IsUnit (E n a A) := by
  have h : (germValue 0).comp (E n a) = (evalRingHom a).comp (mapRingHom (germValue 0)) := by
    apply Polynomial.ringHom_ext
    · intro u
      simp only [RingHom.comp_apply,EC,coe_mapRingHom,map_C,coe_evalRingHom,eval_C]
      rcases u with ⟨_,f,_,rfl⟩
      rfl
    · simp only [RingHom.comp_apply,EX,coe_mapRingHom,map_X,coe_evalRingHom,eval_X]
      change (0 : ℂ) + a = a
      exact zero_add _
  rw [germUnit]
  change ((germValue 0).comp (E n a)) A ≠ 0
  rw [h]
  simp [ha, sub_ne_zero.mpr hne]

private lemma divShift (a : ℂ) (A : (Rn n)[X]) (I : Ideal (Rn n)) {e : ℕ}
    (he : 0 < e) (hd : Distinguished (shift n a A) e) :
    let K := Ideal.span {E n a A} ⊔ I.map (adjoinLast n)
    Surjective ((Ideal.Quotient.mk K).comp (E n a)) ∧
      K.comap (E n a) = Ideal.span {A} ⊔ I.map C := by
  intro K
  obtain ⟨hs,hk⟩ := divisionModuloIdeal (shift n a A) I he hd
  have bij : Bijective (shift n a) := (taylorEquiv (constantGerm n a)).bijective
  refine ⟨hs.comp bij.2,?_⟩
  rw [← RingHom.comap_ker, Ideal.mk_ker] at hk
  have hc : (shift n a).comp C = C := RingHom.ext fun u => taylor_C _ _
  have hmap : (Ideal.span {A} ⊔ I.map C).map (shift n a) =
      Ideal.span {shift n a A} ⊔ I.map C := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton,Ideal.map_map,hc]
  change (K.comap (evalLast n)).comap (shift n a) = _
  change K.comap (evalLast n) = _ at hk
  rw [hk,← hmap,Ideal.comap_map_of_bijective _ bij]

private def q (J : Ideal ↥(germRing b)) := (Ideal.Quotient.mk J).comp (translateGerm 0 b)

private def component (h : Data V b W m) (J : Ideal ↥(germRing b)) (a : ℂ) :=
  eval₂RingHom (scalar h J a) (Ideal.Quotient.mk (idealAt h J a) (coord b a))

private lemma commutes (h : Data V b W m) (J : Ideal ↥(germRing b)) (a : ℂ) :
    (component h J a).comp (mapRingHom (q J)) =
    (Ideal.Quotient.mk (idealAt h J a)).comp ((translateGerm 0 (point b a)).comp (E n a)) := by
  apply Polynomial.ringHom_ext
  · intro u
    simp only [RingHom.comp_apply,coe_mapRingHom,map_C,component,coe_eval₂RingHom,eval₂_C,EC]
    change Ideal.Quotient.mk (idealAt h J a) (pull b a (translateGerm 0 b u)) = _
    rw [pull,RingHom.comp_apply,RingHom.comp_apply,translate_cancel]
  · simp only [RingHom.comp_apply,coe_mapRingHom,map_X,component,coe_eval₂RingHom,eval₂_X,EX]
    rfl

private lemma equation_eq (h : Data V b W m) (a : ℂ) (P : (Rn n)[X])
    (deg : P.natDegree = m)
    (rep : ∀ j, (P.coeff j).val =
        (fun y : Cn n => (W (y + b)).coeff j : Germ (𝓝 (0 : Cn n)) ℂ)) :
    translateGerm 0 (point b a) (E n a P) = equation h a := by
  have coeff (j : ℕ) : P.coeff j = translateGerm b 0 (coefficient h j) := by
    apply Subtype.ext
    rw [rep]
    change _ = (fun y : Cn n => (W (y - 0 + b)).coeff j : Germ (𝓝 (0 : Cn n)) ℂ)
    simp
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (show P.natDegree < m+1 by omega)]
  simp only [map_sum,map_mul,map_pow,EC,EX,coeff]
  rfl

private lemma component_result (h : Data V b W m) (J : Ideal ↥(germRing b)) (a : ℂ)
    (A : (Rn n)[X]) {e : ℕ} (he : 0 < e) (hd : Distinguished (shift n a A) e)
    (spanEq : Ideal.span {translateGerm 0 (point b a) (E n a A)} =
      Ideal.span {equation h a}) :
    Surjective (component h J a) ∧
      RingHom.ker (component h J a) = Ideal.span {A.map (q J)} := by
  let t := translateGerm 0 (point b a)
  let I := RingHom.ker (q J)
  let K := Ideal.span {E n a A} ⊔ I.map (adjoinLast n)
  have tb : Bijective t := ⟨(show LeftInverse (translateGerm (point b a) 0) t from
    translate_cancel _ _).injective, translate_onto _ _⟩
  have iEq : I.map (translateGerm 0 b) = J := by
    unfold I q
    rw [← RingHom.comap_ker,Ideal.mk_ker,Ideal.map_comap_of_surjective _ (translate_onto _ _)]
  have kt : K.map t = idealAt h J a := by
    have pc : (pull b a).comp (translateGerm 0 b) = t.comp (adjoinLast n) := by
      apply RingHom.ext
      intro u
      simp only [pull,RingHom.comp_apply,translate_cancel,t]
    unfold K idealAt
    rw [Ideal.map_sup,Ideal.map_span,Set.image_singleton,Ideal.map_map,← pc,
      ← Ideal.map_map,iEq]
    exact congrArg (· ⊔ J.map (pull b a)) spanEq
  have tk : (idealAt h J a).comap t = K := by
    rw [← kt, Ideal.comap_map_of_bijective _ tb]
  obtain ⟨hs,hk⟩ := divShift a A I he hd
  let F := (Ideal.Quotient.mk (idealAt h J a)).comp (t.comp (E n a))
  have cf : (component h J a).comp (mapRingHom (q J)) = F := commutes h J a
  constructor
  · intro y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨u,rfl⟩ := tb.2 z
    obtain ⟨p,hp⟩ := hs (Ideal.Quotient.mk K u)
    refine ⟨mapRingHom (q J) p,?_⟩
    rw [← RingHom.comp_apply,cf]
    change Ideal.Quotient.mk _ (t (E n a p)) = _
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    change E n a p - u ∈ (idealAt h J a).comap t
    rw [tk]
    exact Ideal.Quotient.eq.mp hp
  · have hf : RingHom.ker F = Ideal.span {A} ⊔ I.map C := by
      unfold F
      rw [← RingHom.comap_ker,Ideal.mk_ker,← Ideal.comap_comap,tk]
      exact hk
    have sur : Surjective (mapRingHom (q J)) :=
      Polynomial.map_surjective _ (Ideal.Quotient.mk_surjective.comp (translate_onto _ _))
    have bot : (I.map C).map (mapRingHom (q J)) = ⊥ :=
      (Ideal.map_eq_bot_iff_le_ker _).mpr (by rw [ker_mapRingHom])
    rw [← Ideal.map_comap_of_surjective _ sur (RingHom.ker (component h J a)),
      RingHom.comap_ker,cf,hf,Ideal.map_sup,bot,sup_bot_eq,Ideal.map_span,Set.image_singleton]
    rfl

theorem simultaneousDivision : FiberOneVariable.simultaneousDivision := by
  intro n m V b W h J
  let S := (W b).roots.toFinset
  obtain ⟨P,A,mon,deg,rep,prod,cop,fac⟩ :=
    FiberFactors.Proof.factorization b W h.op h.mem h.pos h.deg h.holo
  let D := fun i : S => (A i.val).map (q J)
  have dprod : P.map (q J) = ∏ i : S, D i := by
    change mapRingHom (q J) P = _
    rw [prod,map_prod]
    exact Finset.prod_subtype S (p := fun x => x ∈ S) (fun _ => Iff.rfl)
      (fun x => mapRingHom (q J) (A x))
  have dcop : Pairwise (IsCoprime on D) := by
    intro i j hij
    exact cop_map (q J) (cop i.property j.property (fun e => hij (Subtype.ext e)))
  let f := fun i : S => component h J i.val
  have hf : ∀ i, Surjective (f i) ∧ RingHom.ker (f i) = Ideal.span {D i} := by
    intro i
    obtain ⟨he,_,_,_,hd⟩ := fac i.val i.property
    apply component_result h J i.val (A i.val) he hd
    rw [← equation_eq h i.val P deg rep,prod,← Finset.mul_prod_erase S A i.property,
      map_mul,map_mul]
    symm
    apply Ideal.span_singleton_mul_right_unit
    apply IsUnit.map
    rw [germUnit,map_prod,map_prod,Finset.prod_ne_zero_iff]
    intro c hc
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hc
    exact (germUnit _).mp (unit_factor i.val c hne.symm _ _ (fac c hm).2.2.2.1)
  have bij := crt D (P.map (q J)) dprod dcop (mon.map _) (m := m)
    (by intro; rw [mon.natDegree_map,deg]) f hf
  have form : evaluate h J = fun c : Fin m → (↥(germRing b) ⧸ J) =>
      fun i : S => f i (normal c) := by
    funext c i
    exact (normal_eval (scalar h J i.val) (Ideal.Quotient.mk (idealAt h J i.val) (coord b i.val)) c).symm
  rw [form]
  exact bij

end FourVolumes.AN05.FiberOneVariable.Proof
