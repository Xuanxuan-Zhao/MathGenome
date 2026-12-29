import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C02_DIVISION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.DivideExists
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GermAlgebra
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open Filter Topology Metric Polynomial
namespace FourVolumes.AN05
namespace Division
variable {n d : ℕ}

private def low {A : Type} [CommRing A] (b : Fin d → A) : A[X] :=
  ∑ i, C (b i) * X ^ i.val

private lemma low_coeff {A : Type} [CommRing A] (b : Fin d → A) (i : Fin d) :
    (low b).coeff i.val = b i := by
  simp [low,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj]

private lemma low_lt {A : Type} [CommRing A] (b : Fin d → A) :
    (low b).degree < (d : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  simp only [low,finsetSum_coeff,coeff_C_mul_X_pow]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (ne_of_gt (i.isLt.trans_le hm))

private lemma low_eq {A : Type} [CommRing A] {R : A[X]}
    (h : R.degree < (d : WithBot ℕ)) :
    R = low (fun i : Fin d => R.coeff i.val) := by
  apply Polynomial.ext
  intro m
  by_cases hm : m < d
  · exact (low_coeff (fun i : Fin d => R.coeff i.val) ⟨m,hm⟩).symm
  · rw [(degree_lt_iff_coeff_zero _ _).mp h m (le_of_not_gt hm),
      (degree_lt_iff_coeff_zero _ _).mp (low_lt _) m (le_of_not_gt hm)]

private lemma high_eq {P : (Rn n)[X]} (h : Distinguished P d) :
    P = X ^ d + low (fun i : Fin d => P.coeff i.val) := by
  apply Polynomial.ext
  intro m
  rw [coeff_add,coeff_X_pow]
  rcases lt_trichotomy m d with hm|hm|hm
  · rw [ite_eq_right hm.ne,zero_add]
    exact (low_coeff (fun i : Fin d => P.coeff i.val) ⟨m,hm⟩).symm
  · subst m
    rw [(degree_lt_iff_coeff_zero _ _).mp (low_lt _) d le_rfl, add_zero,
      ite_eq_left rfl, ← h.2.1]
    exact h.1.coeff_natDegree
  · rw [(degree_lt_iff_coeff_zero _ _).mp (low_lt _) m hm.le,ite_eq_right hm.ne',
      coeff_eq_zero_of_natDegree_lt (h.2.1.trans_lt hm),add_zero]

/-- Cancel one linear factor at a time. Continuity restores the equation at each root,
so the same argument applies again at a repeated root. -/
private lemma fibre {r : ℝ} {q : ℂ → ℂ}
    (hq : ∀ w ∈ ball (0 : ℂ) r, ContinuousAt q w)
    (P R : ℂ[X]) (hlt : R.degree < P.degree)
    (roots : ∀ w, P.eval w = 0 → w ∈ ball (0 : ℂ) r)
    (eq : ∀ w ∈ ball (0 : ℂ) r, R.eval w = P.eval w * q w) :
    R = 0 ∧ ∀ w ∈ ball (0 : ℂ) r, q w = 0 := by
  by_cases hp : 0 < P.degree
  · obtain ⟨a,ha⟩ := Complex.exists_root hp
    have hb := roots a ha
    have hr : R.IsRoot a := by rw [IsRoot.def,eq a hb,ha.eq_zero,zero_mul]
    obtain ⟨B,eB⟩ := dvd_iff_isRoot.mpr hr
    obtain ⟨A,eA⟩ := dvd_iff_isRoot.mpr ha
    rw [eB,eA,degree_mul,degree_mul,degree_X_sub_C,
      WithBot.add_lt_add_iff_left (by simp)] at hlt
    have hA (w) (hw : A.eval w = 0) := roots w (by rw [eA,eval_mul,hw,mul_zero])
    have hE (w) (hw : w ∈ ball (0 : ℂ) r) : B.eval w = A.eval w * q w := by
      apply tendsto_nhds_unique_of_eventuallyEq
        ((B.continuous.tendsto w).mono_left nhdsWithin_le_nhds)
        (((A.continuous.tendsto w).mul (hq w hw)).mono_left nhdsWithin_le_nhds)
        (l := 𝓝[≠] w)
      have hn : ∀ᶠ t in 𝓝[≠] w, t ≠ a := by
        by_cases h : w = a
        · subst w; exact self_mem_nhdsWithin
        exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h)
      filter_upwards [hn, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hw)] with t h ht'
      have H := eq t ht'
      rw [eA,eB,eval_mul,eval_mul,eval_sub,eval_X,eval_C,mul_assoc] at H
      exact mul_left_cancel₀ (sub_ne_zero.mpr h) H
    obtain ⟨h,k⟩ := fibre hq A B hlt hA hE
    exact ⟨by rw [eB,h,mul_zero], k⟩
  · have hz : R = 0 := by
      have h : R.degree < ((0 : ℕ) : WithBot ℕ) := hlt.trans_le (le_of_not_gt hp)
      exact Polynomial.ext fun m => ((degree_lt_iff_coeff_zero _ _).mp h m (Nat.zero_le _)).trans (coeff_zero m).symm
    refine ⟨hz, fun w hw => ?_⟩
    have hne : P.eval w ≠ 0 := by
      have he := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_not_gt hp))
      rw [he,eval_C]
      intro h
      rw [h,map_zero] at he
      simp [he] at hlt
    have H := eq w hw
    rw [hz,eval_zero] at H
    exact (mul_eq_zero.mp H.symm).resolve_left hne
termination_by P.natDegree
decreasing_by
  rw [eA,natDegree_mul (X_sub_C_ne_zero _) (by
    intro h
    simp [eA,h] at hp),natDegree_X_sub_C]
  omega

private def splitPoint (x : Cn (n+1)) : Cn n × ℂ :=
  (fun i => x i.castSucc, x (Fin.last n))

private lemma dsplit : Differentiable ℂ (splitPoint (n := n)) := by
  unfold splitPoint
  fun_prop

private lemma low_rep (b : Fin d → Cn n → ℂ) (c : Fin d → Rn n)
    (e : ∀ i, (b i : Germ (𝓝 (0 : Cn n)) ℂ) = (c i).val) :
    (↑(remainderFamily b ∘ splitPoint) : Germ (𝓝 (0 : Cn (n+1))) ℂ) =
      (evalLast n (low c)).val := by
  let W := fun x : Cn (n+1) => x (Fin.last n)
  let F := fun i (x : Cn (n+1)) => b i (splitPoint x).1
  have E : remainderFamily b ∘ splitPoint = ∑ i : Fin d, F i * W ^ i.val := by
    funext x
    simp [remainderFamily,Finset.sum_apply,F,W,splitPoint]
  rw [E]
  change Germ.coeRingHom _ _ = (germRing _).subtype (evalLast n (low c))
  unfold low
  rw [map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow,map_mul,map_pow,map_mul,map_pow]
  have ec : evalLast n (C (c i)) = adjoinLast n (c i) := eval₂_C _ _
  have ex : evalLast n X = coordinateGerm (Fin.last n) := eval₂_X _ _
  rw [ec,ex]
  congr 1
  change _ = (c i).val.compTendsto (fun x : Cn (n+1) => (splitPoint x).1)
    (show Tendsto _ (𝓝 0) (𝓝 0) from (dsplit.continuous.fst.tendsto 0))
  rw [← e]
  rfl

private lemma high_rep {P : (Rn n)[X]} (h : Distinguished P d)
    (a : Fin d → Cn n → ℂ)
    (e : ∀ i, (a i : Germ (𝓝 (0 : Cn n)) ℂ) = (P.coeff i.val).val) :
    (↑(monicFamily a ∘ splitPoint) : Germ (𝓝 (0 : Cn (n+1))) ℂ) =
      (evalLast n P).val := by
  have E := low_rep a (fun i => P.coeff i.val) e
  conv_rhs => rw [high_eq h,map_add,map_pow,show evalLast n X = coordinateGerm (Fin.last n) from eval₂_X _ _]
  change _ = (coordinateGerm (Fin.last n)).val ^ d + (evalLast n (low _)).val
  rw [← E]
  rfl

private lemma existence {P : (Rn n)[X]} (g : Rn (n+1)) (hd : 1 ≤ d)
    (h : Distinguished P d) :
    ∃ (q : Rn (n+1)) (R : (Rn n)[X]), R.degree < (d : WithBot ℕ) ∧ g = evalLast n P * q + evalLast n R := by
  obtain ⟨G,a,b,Q,U,r,eg,ea,o,u,hr,hab,_,_,dq,_,eq⟩ := FourVolumes.AN05.divideExists P g hd h
  let V := splitPoint ⁻¹' (U ×ˢ ball (0 : ℂ) r)
  have ov : IsOpen V := (o.prod isOpen_ball).preimage dsplit.continuous
  have v : 0 ∈ V := ⟨u,mem_ball_self hr⟩
  let q : Rn (n+1) := ⟨↑(Q ∘ splitPoint),_,⟨V,ov,v,(holomorphicIff ov).mpr
    (dq.comp dsplit.differentiableOn (fun _ hx => hx))⟩,rfl⟩
  let c : Fin d → Rn n := fun i => ⟨↑(b i),_,⟨U,o,u,(hab i).2⟩,rfl⟩
  refine ⟨q, low c, low_lt _, Subtype.ext ?_⟩
  change g.val = (evalLast n P).val * q.val + (evalLast n (low c)).val
  rw [← eg,← high_rep h a ea,← low_rep b c (fun _ => rfl)]
  suffices G =ᶠ[𝓝 0] (fun x => monicFamily a (splitPoint x) * Q (splitPoint x) +
      remainderFamily b (splitPoint x)) from Germ.coe_eq.mpr this
  filter_upwards [ov.mem_nhds v] with x hx
  have H := (eq _ hx.1 _ hx.2).1
  change G (Fin.snoc (Fin.init x) (x (Fin.last n))) = _ at H
  rwa [Fin.snoc_init_self] at H

private def joinLast (p : Cn n × ℂ) : Cn (n+1) := Fin.snoc p.1 p.2

private lemma cjoin : Continuous (joinLast (n := n)) := by
  apply continuous_pi
  intro i
  induction i using Fin.lastCases <;> simp [joinLast] <;> fun_prop

private lemma split_join (p : Cn n × ℂ) : splitPoint (joinLast p) = p := by
  ext <;> simp [splitPoint,joinLast]

private lemma unique_zero {P R : (Rn n)[X]} (q : Rn (n+1))
    (h : Distinguished P d) (hlt : R.degree < (d : WithBot ℕ))
    (eq : evalLast n R = evalLast n P * q) : R = 0 ∧ q = 0 := by
  obtain ⟨Q,⟨V,o,v,hq⟩,eqQ⟩ := q.property
  choose a A ea using fun j : Fin d => (P.coeff j.val).property
  choose b B eb using fun j : Fin d => (R.coeff j.val).property
  have ca (j) : ContinuousAt (a j) 0 := by
    obtain ⟨U,ou,u,H⟩ := A j
    exact (powerDifferentiable H).continuousOn.continuousAt (ou.mem_nhds u)
  have az (j : Fin d) : a j 0 = 0 := by
    change Germ.value (a j : Germ (𝓝 (0 : Cn n)) ℂ) = 0
    rw [ea]
    exact h.2.2 j j.isLt
  have E : remainderFamily b ∘ splitPoint =ᶠ[𝓝 0]
      fun x => monicFamily a (splitPoint x) * Q x := by
    apply Germ.coe_eq.mp
    rw [low_rep b (fun j => R.coeff j.val) eb,← low_eq hlt,eq]
    change (evalLast n P).val * q.val = _
    rw [← high_rep h a ea,← eqQ]
    rfl
  have j0 : joinLast (0 : Cn n × ℂ) = 0 := by
    ext i
    induction i using Fin.lastCases <;> simp [joinLast]
  have tj : Tendsto (joinLast (n := n)) (𝓝 0) (𝓝 0) := j0 ▸ cjoin.tendsto 0
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (tj (inter_mem E (o.mem_nhds v)))
  rw [← ball_prod_same] at sub
  have H : ∀ᶠ z in 𝓝 (0 : Cn n), (∀ j, b j z = 0) ∧
      ∀ w ∈ ball (0 : ℂ) r, Q (joinLast (z,w)) = 0 := by
    filter_upwards [ball_mem_nhds (0 : Cn n) hr,
      RootCount.rootsEnterDisc (0 : Cn n) a r hr ca az] with z hz roots
    let p : ℂ[X] := X ^ d + low (fun i => a i z)
    let s := low (fun i => b i z)
    have ep (w : ℂ) : p.eval w = monicFamily a (z,w) := by
      simp [p,low,eval_finsetSum,monicFamily]
    have es (w : ℂ) : s.eval w = remainderFamily b (z,w) := by
      simp [s,low,eval_finsetSum,remainderFamily]
    have dp : p.degree = (d : WithBot ℕ) := by
      unfold p
      rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact low_lt _),
        degree_X_pow]
    have res := fibre (q := fun w => Q (joinLast (z,w))) (r := r) (by
      intro w hw
      exact ((powerDifferentiable hq).continuousOn.continuousAt
        (o.mem_nhds (sub (a := (z,w)) ⟨hz,hw⟩).2)).comp (f := fun t => joinLast (z,t)) (x := w)
          (cjoin.comp ((continuous_const (y := z)).prodMk continuous_id)).continuousAt)
      p s (by rw [dp]; exact low_lt _) (by
        intro w hw
        rw [ep] at hw
        simpa using roots w hw) (by
        intro w hw
        have e : remainderFamily b (splitPoint (joinLast (z,w))) =
            monicFamily a (splitPoint (joinLast (z,w))) * Q (joinLast (z,w)) :=
          (sub ⟨hz,hw⟩).1
        rw [split_join] at e
        rw [es,ep]
        exact e)
    refine ⟨fun j => ?_,res.2⟩
    have e : s.coeff j.val = b j z := low_coeff (fun i => b i z) j
    rw [← e,res.1,coeff_zero]
  constructor
  · apply Polynomial.ext
    intro m
    rw [coeff_zero]
    by_cases hm : m < d
    · let j : Fin d := ⟨m,hm⟩
      apply Subtype.ext
      change (R.coeff j.val).val = _
      rw [← eb j]
      exact Germ.coe_eq.mpr (show b j =ᶠ[𝓝 0] fun _ => 0 from H.mono fun _ hz => hz.1 j)
    exact (degree_lt_iff_coeff_zero _ _).mp hlt m (le_of_not_gt hm)
  · apply Subtype.ext
    rw [← eqQ]
    suffices Q =ᶠ[𝓝 0] fun _ => 0 from Germ.coe_eq.mpr this
    have ts : Tendsto (splitPoint (n := n)) (𝓝 0) (𝓝 0) := dsplit.continuous.tendsto 0
    rw [nhds_prod_eq] at ts
    filter_upwards [ts.fst.eventually H,ts.snd.eventually (eventually_mem_set.mpr
      (ball_mem_nhds (0 : ℂ) hr))] with x hx hw
    have e := hx.2 _ hw
    change Q (Fin.snoc (Fin.init x) (x (Fin.last n))) = 0 at e
    rwa [Fin.snoc_init_self] at e

end Division

theorem weierstrassDivision : Expected.weierstrassDivision := by
  intro n d P g hd h
  obtain ⟨q,R,hr,e⟩ := Division.existence g hd h
  refine ⟨(q,R),⟨hr,e⟩,?_⟩
  rintro ⟨q',R'⟩ ⟨hr',e'⟩
  dsimp only at hr' e'
  have E : evalLast n (R - R') = evalLast n P * (q' - q) := by
    rw [map_sub,mul_sub,sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm] using e.symm.trans e'
  obtain ⟨a,b⟩ := Division.unique_zero (q' - q) h
    ((degree_sub_le R R').trans_lt (max_lt hr hr')) E
  exact Prod.ext (sub_eq_zero.mp b) (sub_eq_zero.mp a).symm

end FourVolumes.AN05
