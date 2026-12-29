import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C02_PREPARATION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_DIVISION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.NewtonCluster
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Topology Metric Polynomial
open scoped Classical
namespace FourVolumes.AN05
namespace Preparation
open Division
open private low low_lt low_eq low_coeff low_rep high_rep splitPoint split_join joinLast from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_DIVISION
open private reps djoin joinPoint from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.DivideExists
variable {n d : ℕ}

private lemma polyOrder (p : ℂ[X]) (hp : p ≠ 0) (a : ℂ) :
    analyticOrderAt (fun z => p.eval z) a = (p.rootMultiplicity a : ℕ∞) := by
  obtain ⟨q,e,hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  have fact : (fun z => p.eval z) =
      (fun z => z - a) ^ p.rootMultiplicity a * (fun z => q.eval z) := by
    funext z
    conv_lhs => rw [e]
    simp
  have an : AnalyticAt ℂ (fun z => z - a) a := by fun_prop
  have nz : q.eval a ≠ 0 := fun h => hq (dvd_iff_isRoot.mpr h)
  rw [fact, analyticOrderAt_mul (an.pow _) (q.differentiable.analyticAt a),
    analyticOrderAt_pow an, (q.differentiable.analyticAt a).analyticOrderAt_eq_zero.mpr nz]
  simp

private lemma vanish (p s : ℂ[X]) (hp : p.Monic) (hs : s.degree < p.degree)
    (F Q : ℂ → ℂ)
    (h : ∀ a ∈ p.roots, AnalyticAt ℂ Q a ∧
      analyticOrderAt F a = (p.rootMultiplicity a : ℕ∞) ∧
      ∀ᶠ w in 𝓝 a, F w = p.eval w * Q w + s.eval w) : s = 0 := by
  by_contra hn
  have l : p.roots ≤ s.roots := by
    apply Multiset.le_iff_count.mpr
    intro a
    by_cases ha : a ∈ p.roots
    · obtain ⟨hq,hf,e⟩ := h a ha
      have E : (fun z => s.eval z) =ᶠ[𝓝 a] F - (fun z => p.eval z) * Q := by
        filter_upwards [e] with z hz
        simp only [Pi.sub_apply,Pi.mul_apply,hz,add_sub_cancel_left]
      have L := le_analyticOrderAt_sub (f := F) (g := (fun z => p.eval z) * Q) (z₀ := a)
      rw [← analyticOrderAt_congr E,polyOrder s hn, hf,
        analyticOrderAt_mul (p.differentiable.analyticAt a) hq, polyOrder p hp.ne_zero,
        min_eq_left le_self_add] at L
      rw [count_roots,count_roots]
      exact_mod_cast L
    simp [Multiset.count_eq_zero_of_notMem ha]
  have k := Multiset.card_le_card l
  rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots,
    ← (IsAlgClosed.splits s).natDegree_eq_card_roots] at k
  rw [degree_eq_natDegree hn,degree_eq_natDegree hp.ne_zero] at hs
  exact hs.not_ge (WithBot.coe_le_coe.mpr k)

private lemma axis {f : Rn (n+1)} (h : RegularInLast f d) (G : Cn (n+1) → ℂ)
    (eg : (G : Germ (𝓝 (0 : Cn (n+1))) ℂ) = f.val) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 ≠ 0 ∧
      ∀ᶠ w : ℂ in 𝓝 0, G (joinPoint (0,w)) = w^d * H w := by
  obtain ⟨u,hu,e⟩ := h
  obtain ⟨g,V,eu,o,v,dg⟩ := reps u
  rw [← eg] at e
  change _ = (coordinateGerm (0 : Fin 1)).val ^ d * u.val at e
  rw [← eu] at e
  have E : ∀ᶠ z : Cn 1 in 𝓝 0, G (joinPoint (0,z 0)) = z 0 ^ d * g z :=
    Germ.coe_eq.mp e
  let i : ℂ → Cn 1 := fun w _ => w
  have di : Differentiable ℂ i := by unfold i; fun_prop
  have ti : Tendsto i (𝓝 0) (𝓝 0) := di.continuous.tendsto 0
  refine ⟨g ∘ i, (dg.comp di.differentiableOn (Set.mapsTo_preimage _ _)).analyticAt
    (ti (o.mem_nhds v)), ?_, ti.eventually E⟩
  change Germ.value (g : Germ (𝓝 (0 : Cn 1)) ℂ) ≠ 0
  rw [eu]
  exact hu

private lemma normalForm (p : ℂ[X]) (hp : p.Monic) (he : p.natDegree = d) :
    p = X ^ d + low (fun i : Fin d => p.coeff i.val) := by
  have hl := degree_sub_lt_left (p := p) (q := X^d)
    (by rw [degree_eq_natDegree hp.ne_zero,he,degree_X_pow]) hp.ne_zero
    (hp.trans (monic_X_pow d).symm)
  rw [degree_eq_natDegree hp.ne_zero,he] at hl
  have e := low_eq hl
  have eq : (fun i : Fin d => (p - X ^ d).coeff i.val) =
      fun i : Fin d => p.coeff i.val := by
    funext i
    rw [coeff_sub,coeff_X_pow,ite_eq_right i.isLt.ne,sub_zero]
  rw [eq] at e
  rw [← e,add_sub_cancel]

private lemma family (G : Cn (n+1) → ℂ) {V : Set (Cn (n+1))}
    (o : IsOpen V) (v : 0 ∈ V) (dg : DifferentiableOn ℂ G V)
    (H : ℂ → ℂ) (ah : AnalyticAt ℂ H 0) (h0 : H 0 ≠ 0)
    (e : ∀ᶠ w : ℂ in 𝓝 0, G (joinPoint (0,w)) = w^d * H w) :
    ∃ (U : Set (Cn n)) (p : Cn n → ℂ[X]), IsOpen U ∧ 0 ∈ U ∧
      (∀ j, HolomorphicOn (fun z => (p z).coeff j) U) ∧ p 0 = X^d ∧
      ∀ z ∈ U, (p z).Monic ∧ (p z).natDegree = d ∧ ∀ a ∈ (p z).roots,
        analyticOrderAt (fun w => G (joinPoint (z,w))) a =
          ((p z).rootMultiplicity a : ℕ∞) := by
  let F : Cn n → ℂ → ℂ := fun z w => G (joinPoint (z,w))
  have j0 : joinPoint ((0 : Cn n),(0 : ℂ)) = 0 := by
    ext i
    induction i using Fin.lastCases <;> simp [joinPoint]
  obtain ⟨s,hs,sub⟩ := Metric.mem_nhds_iff.mp
    ((o.preimage djoin.continuous).mem_nhds (Set.mem_preimage.mpr (j0.symm ▸ v)))
  rw [← ball_prod_same] at sub
  have diff : DifferentiableOn ℂ (Function.uncurry F)
      (ball 0 s ×ˢ ball 0 s) := dg.comp djoin.differentiableOn (fun _ hx => sub hx)
  obtain ⟨r,hr,inside⟩ := nhds_basis_closedBall.mem_iff.mp
    ((e.and (ah.continuousAt.eventually_ne h0)).and
      (eventually_mem_set.mpr (ball_mem_nhds (0 : ℂ) hs)))
  have nz (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) r) (hn : w ≠ 0) : F 0 w ≠ 0 := by
    obtain ⟨⟨eq,ne⟩,_⟩ := inside hw
    unfold F; rw [eq]; exact mul_ne_zero (pow_ne_zero d hn) ne
  obtain ⟨U,ou,u,_,p,hol,props⟩ := NewtonCluster.enclosedRoots 0 F 0 r
    (mem_ball_self hs) isOpen_ball isOpen_ball hr (fun _ hw => (inside hw).2)
    diff (fun w hw => nz w (sphere_subset_closedBall hw) (by
      rintro rfl
      simp [hr.ne] at hw))
  have an : AnalyticAt ℂ (F 0) 0 :=
    (show DifferentiableOn ℂ (F 0) (ball 0 s) from
      diff.comp (f := fun w : ℂ => ((0 : Cn n),w)) (by fun_prop)
        (fun w hw => ⟨mem_ball_self hs,hw⟩)).analyticAt (ball_mem_nhds _ hs)
  have ord : analyticOrderAt (F 0) 0 = (d : ℕ∞) := by
    apply an.analyticOrderAt_eq_natCast.mpr
    exact ⟨H,ah,h0,by simpa using e⟩
  have roots : (p 0).roots = Multiset.replicate d 0 := by
    apply Multiset.ext.mpr
    intro a
    rw [count_roots,(props 0 u).2.2.2.2.1,Multiset.count_replicate]
    by_cases ha : a = 0
    · subst a
      simp [mem_ball_self hr,analyticOrderNatAt,ord]
    rw [ite_eq_right (Ne.symm ha)]
    split
    · rename_i ha'
      simp [analyticOrderNatAt,analyticOrderAt_eq_zero.mpr
        (Or.inr (nz a (ball_subset_closedBall ha') ha))]
    · rfl
  have p0 : p 0 = X^d := by
    rw [(IsAlgClosed.splits (p 0)).eq_prod_roots_of_monic (props 0 u).1,roots,
      Multiset.map_replicate,Multiset.prod_replicate,map_zero,sub_zero]
  refine ⟨U,p,ou,u,hol,p0,fun z hz => ?_⟩
  obtain ⟨m,k,_,fin,mul,_⟩ := props z hz
  refine ⟨m,by rw [k,p0,natDegree_X_pow],fun a ha => ?_⟩
  have ina : a ∈ ball (0 : ℂ) r := by
    by_contra hn
    have pos := (rootMultiplicity_pos m.ne_zero).mpr ((mem_roots m.ne_zero).mp ha)
    rw [mul,ite_eq_right hn] at pos
    exact lt_irrefl _ pos
  rw [mul,ite_eq_left ina,Nat.cast_analyticOrderNatAt (fin a ina)]

private lemma existence (f : Rn (n+1)) (hd : 1 ≤ d) (hf : RegularInLast f d) :
    ∃ (q : Rn (n+1)) (P : (Rn n)[X]), IsUnit q ∧ Distinguished P d ∧
      f = q * evalLast n P := by
  obtain ⟨G,V,eg,o,v,dg⟩ := reps f
  obtain ⟨H,ah,h0,e⟩ := axis hf G eg
  obtain ⟨U,p,ou,u,hol,p0,props⟩ := family G o v dg H ah h0 e
  let a : Fin d → Cn n → ℂ := fun i z => (p z).coeff i.val
  let c : Fin d → Rn n := fun i => ⟨↑(a i),_,⟨U,ou,u,hol i.val⟩,rfl⟩
  let P : (Rn n)[X] := X^d + low c
  have pc (i : Fin d) : P.coeff i.val = c i := by
    simp only [P,coeff_add,coeff_X_pow,ite_eq_right i.isLt.ne,zero_add,low_coeff]
  have az (i : Fin d) : a i 0 = 0 := by
    simp [a,p0,coeff_X_pow,i.isLt.ne]
  have hp : Distinguished P d := by
    refine ⟨monic_X_pow_add (low_lt c), ?_, fun j hj => ?_⟩
    · unfold P
      rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact low_lt _),
        natDegree_X_pow]
    rw [pc ⟨j,hj⟩]
    exact az ⟨j,hj⟩
  have ep (z) (hz : z ∈ U) (w : ℂ) : (p z).eval w = monicFamily a (z,w) := by
    conv_lhs => rw [normalForm (p z) (props z hz).1 (props z hz).2.1]
    simp [low,eval_finsetSum,monicFamily,a]
  obtain ⟨⟨q,R⟩,⟨ltR,eq⟩,_⟩ := weierstrassDivision P f hd hp
  dsimp only at ltR eq
  obtain ⟨Q,W,eqQ,ow,w0,dq⟩ := reps q
  choose b B eb using fun j : Fin d => (R.coeff j.val).property
  have ea (i : Fin d) : (a i : Germ (𝓝 (0 : Cn n)) ℂ) = (P.coeff i.val).val := by
    rw [pc]
  have E : G =ᶠ[𝓝 0] fun x => monicFamily a (splitPoint x) * Q x +
      remainderFamily b (splitPoint x) := by
    apply Germ.coe_eq.mp
    rw [eg,eq]
    change (evalLast n P).val * q.val + (evalLast n R).val = _
    have er := low_rep b (fun j => R.coeff j.val) eb
    rw [← low_eq ltR] at er
    rw [← high_rep hp a ea,← eqQ,← er]
    rfl
  have j0 : joinPoint ((0 : Cn n),(0 : ℂ)) = 0 := by
    ext i
    induction i using Fin.lastCases <;> simp [joinPoint]
  have tj : Tendsto (joinPoint (n := n)) (𝓝 0) (𝓝 0) := j0 ▸ djoin.continuous.tendsto (0,0)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (tj (inter_mem E (ow.mem_nhds w0)))
  rw [← ball_prod_same] at sub
  let s (z : Cn n) := low (fun i => b i z)
  let T (z : Cn n) (w : ℂ) := Q (joinPoint (z,w))
  have ex (z : Cn n) (hz : z ∈ ball (0 : Cn n) r) (hu : z ∈ U)
      (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) :
      G (joinPoint (z,w)) = (p z).eval w * T z w + (s z).eval w := by
    have A : G (joinPoint (z,w)) = monicFamily a (splitPoint (joinLast (z,w))) *
        T z w + remainderFamily b (splitPoint (joinLast (z,w))) := (sub ⟨hz,hw⟩).1
    rw [split_join] at A
    rw [A,ep z hu]
    simp [s,low,eval_finsetSum,remainderFamily]
  have dt (z : Cn n) (hz : z ∈ ball (0 : Cn n) r) :
      DifferentiableOn ℂ (T z) (ball 0 r) :=
    dq.comp (djoin.comp (f := fun w : ℂ => (z,w)) (by fun_prop)).differentiableOn
      (fun w hw => (sub (a := (z,w)) ⟨hz,hw⟩).2)
  have zero : ∀ᶠ z in 𝓝 (0 : Cn n), s z = 0 := by
    filter_upwards [ou.mem_nhds u,ball_mem_nhds (0 : Cn n) hr,
      RootCount.rootsEnterDisc (0 : Cn n) a r hr
        (fun i => (powerDifferentiable (hol i.val)).continuousOn.continuousAt (ou.mem_nhds u)) az]
      with z hu hz roots
    obtain ⟨m,k,ord⟩ := props z hu
    apply vanish (p z) _ m _ (fun w => G (joinPoint (z,w))) (T z)
    · intro w hw
      have he := ((mem_roots m.ne_zero).mp hw).eq_zero
      rw [ep z hu] at he
      have hw' : w ∈ ball (0 : ℂ) r := by simpa using roots w he
      exact ⟨(dt z hz).analyticAt (isOpen_ball.mem_nhds hw'),ord w hw,
        eventually_of_mem (isOpen_ball.mem_nhds hw') (ex z hz hu)⟩
    · rw [degree_eq_natDegree m.ne_zero,k]
      exact low_lt _
  have rz : R = 0 := by
    have bc (j : Fin d) : R.coeff j.val = 0 := by
      apply Subtype.ext
      rw [← eb j]
      suffices b j =ᶠ[𝓝 0] fun _ => 0 from Germ.coe_eq.mpr this
      filter_upwards [zero] with z hz
      have L : (s z).coeff j.val = b j z := low_coeff (fun i => b i z) j
      rw [← L,hz,coeff_zero]
    rw [low_eq ltR]
    simp [low,bc]
  refine ⟨q,P,?_,hp,by rw [eq,rz,map_zero,add_zero,mul_comm]⟩
  have hT : T 0 0 = H 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq
      (((dt 0 (mem_ball_self hr)).continuousOn.continuousAt
        (ball_mem_nhds _ hr)).mono_left nhdsWithin_le_nhds)
      (ah.continuousAt.mono_left nhdsWithin_le_nhds) (l := 𝓝[≠] 0)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds e,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hr)] with w hn he hw
    have K := ex 0 (mem_ball_self hr) u w hw
    rw [he,p0,eval_pow,eval_X,zero.self_of_nhds,eval_zero,add_zero] at K
    exact mul_left_cancel₀ (pow_ne_zero d hn) K.symm
  rw [germUnit]
  change Germ.value q.val ≠ 0
  rw [← eqQ]
  change Q 0 ≠ 0
  unfold T at hT
  rw [j0] at hT
  exact hT ▸ h0

end Preparation

set_option maxHeartbeats 600000 in
theorem weierstrassPreparation : Expected.weierstrassPreparation := by
  intro n d f hd hf
  obtain ⟨u,P,hu,hp,eq⟩ := Preparation.existence f hd hf
  constructor
  · refine ⟨(u,P),⟨hu,hp,eq⟩,?_⟩
    rintro ⟨v,S⟩ ⟨hv,hs,ev⟩
    dsimp only at hv hs ev
    obtain ⟨v,rfl⟩ := hv
    have lt : (S-P).degree < (d : WithBot ℕ) := by
      have D := degree_sub_lt_left (p := S) (q := P)
        (by rw [degree_eq_natDegree hs.1.ne_zero,degree_eq_natDegree hp.1.ne_zero,
          hs.2.1,hp.2.1]) hs.1.ne_zero (hs.1.trans hp.1.symm)
      rwa [degree_eq_natDegree hs.1.ne_zero,hs.2.1] at D
    have L : evalLast n S = evalLast n P * (↑v⁻¹ * u) + evalLast n 0 := by
      rw [map_zero,add_zero,mul_comm (evalLast n P),mul_assoc,← eq,ev,Units.inv_mul_cancel_left]
    have k := (weierstrassDivision P (evalLast n S) hd hp).unique
      (y₁ := (↑v⁻¹ * u,0)) (y₂ := (1,S-P))
      ⟨by simp,L⟩ ⟨lt,by simp⟩
    have a : ↑v⁻¹ * u = (1 : Rn (n+1)) := congrArg Prod.fst k
    have b : 0 = S-P := congrArg Prod.snd k
    have sp : S = P := sub_eq_zero.mp b.symm
    refine Prod.ext ?_ sp
    change (v : Rn (n+1)) = u
    simpa using (congrArg (fun x => (v : Rn (n+1)) * x) a).symm
  · intro g
    obtain ⟨u,rfl⟩ := hu
    obtain ⟨⟨q,R⟩,⟨lt,e⟩,uniq⟩ := weierstrassDivision P g hd hp
    dsimp only at lt e
    refine ⟨(↑u⁻¹ * q,R),⟨lt,?_⟩,?_⟩
    · dsimp only
      rw [eq,mul_comm (u : Rn (n+1)),mul_assoc,Units.mul_inv_cancel_left,e]
    rintro ⟨t,S⟩ ⟨ls,es⟩
    dsimp only at es
    rw [eq,mul_comm (u : Rn (n+1)),mul_assoc] at es
    have k := uniq (↑u * t,S) ⟨ls,es⟩
    have a : ↑u * t = q := congrArg Prod.fst k
    have sr : S = R := congrArg Prod.snd k
    exact Prod.ext (by dsimp only; rw [← a,Units.inv_mul_cancel_left]) sr

end FourVolumes.AN05
