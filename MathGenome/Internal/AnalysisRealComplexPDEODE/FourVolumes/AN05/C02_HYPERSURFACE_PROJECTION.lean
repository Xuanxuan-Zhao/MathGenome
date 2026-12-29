import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C02_HYPERSURFACE_PROJECTION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_RESULTANT
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_FINITE_QUOTIENT
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_IMPLICIT
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Localization.Integral
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Topology Metric Polynomial
open scoped Classical nonZeroDivisors
namespace FourVolumes.AN05
open private detUnit from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_RESULTANT
open private regularZero from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_FINITE_QUOTIENT
open Division
open private high_rep high_eq low_coeff low low_lt splitPoint split_join joinLast cjoin from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_DIVISION
variable {n d : ℕ}

private lemma radicalDet {R : Type} [CommRing R] [_root_.IsDomain R] [CharZero R]
    {P : R[X]} (h : P.Monic) (rad : IsRadical P) : mulDet h P.derivative ≠ 0 := by
  let K := FractionRing R
  let i := algebraMap R K
  have inj := IsFractionRing.injective R K
  have hr : IsRadical (P.map i) := by
    intro k q hq
    obtain ⟨b,hb,e⟩ := IsLocalization.integerNormalization_spec R⁰ q
    have ee : (IsLocalization.integerNormalization R⁰ q).map i = C (i b) * q := by
      rw [e, ← Polynomial.smul_eq_C_mul, IsScalarTower.algebraMap_smul]
    have u : IsUnit (C (i b)) :=
      (isUnit_iff_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors i inj hb)).map C
    apply u.dvd_mul_left.mp
    rw [← ee, Polynomial.map_dvd_map i inj h]
    apply rad k
    rw [← Polynomial.map_dvd_map i inj h, Polynomial.map_pow, ee, mul_pow]
    exact dvd_mul_of_dvd_right hq _
  have sep := PerfectField.separable_iff_squarefree.mpr
    (hr.squarefree (h.map i).ne_zero)
  intro hz
  have he := congrArg i hz
  rw [map_mulDet, map_zero, ← derivative_map] at he
  exact (detUnit (h.map i) sep).ne_zero he

private lemma reducedDet {P : (Rn n)[X]} (h : Distinguished P d)
    (rad : IsRadical (evalLast n P)) : mulDet h.1 P.derivative ≠ 0 := by
  let := (germValue (0 : Cn n)).charZero
  apply radicalDet h.1
  let := ((Ideal.Quotient.mk (Ideal.span ({evalLast n P} : Set (Rn (n+1))))).comp (adjoinLast n)).toAlgebra
  obtain ⟨⟨e,he⟩,_⟩ := finiteQuotient P h
  intro k q hq
  rw [← AdjoinRoot.mk_eq_zero, ← e.injective.eq_iff, he, map_zero,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  apply rad k
  rw [← map_pow]
  exact map_dvd (evalLast n) hq

private lemma branch {B : Set (Cn n)} (o : IsOpen B) {z : Cn n} (hz : z ∈ B)
    (p : Cn n → ℂ[X])
    (diff : DifferentiableOn ℂ (fun x : Cn n × ℂ => (p x.1).eval x.2) (B ×ˢ Set.univ))
    (w : ℂ) (hw : (p z).IsRoot w) (hn : (p z).derivative.eval w ≠ 0) :
    ∃ (V : Set (Cn n)) (g : Cn n → ℂ), IsOpen V ∧ z ∈ V ∧ HolomorphicOn g V ∧
      g z = w ∧ ∀ y ∈ V, (p y).IsRoot (g y) := by
  obtain ⟨e⟩ := productCoordinatesExist n 1
  let F : Cn n × Cn 1 → Cn 1 := fun x _ => (p x.1).eval (x.2 0)
  let U := e.symm ⁻¹' (B ×ˢ (Set.univ : Set (Cn 1)))
  have ou : IsOpen U := (o.prod isOpen_univ).preimage e.symm.continuous
  have hol : HolomorphicMapOn (F ∘ e.symm) U := by
    refine ⟨ou,fun j => (holomorphicIff ou).mpr ?_⟩
    exact diff.comp (f := fun x => ((e.symm x).1,(e.symm x).2 0))
      (by fun_prop) (fun x hx => ⟨hx.1,Set.mem_univ _⟩)
  let b : Cn 1 := fun _ => w
  let l : Cn 1 →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  have hd : HasFDerivAt (fun v => F (z,v))
      (ContinuousLinearMap.pi (fun _ : Fin 1 => (p z).derivative.eval w • l)) b :=
    hasFDerivAt_pi.mpr fun _ => ((p z).hasDerivAt (l b)).comp_hasFDerivAt b l.hasFDerivAt
  have bij : Function.Bijective (fderiv ℂ (fun v => F (z,v)) b) := by
    rw [hd.fderiv]
    constructor
    · intro x y h
      have he := congrFun h 0
      change (p z).derivative.eval w * x 0 = (p z).derivative.eval w * y 0 at he
      funext i
      rw [Subsingleton.elim i 0]
      exact mul_left_cancel₀ hn he
    · intro x
      refine ⟨fun _ => x 0 / (p z).derivative.eval w, ?_⟩
      funext i
      rw [Subsingleton.elim i 0]
      exact mul_div_cancel₀ _ hn
  obtain ⟨V,W,g,hv,_,_,_,hg,eg,mg,eq⟩ :=
    holomorphicImplicit e (a := z) (b := b) hol (by simp [U,hz]) (funext fun _ => hw) bij
  exact ⟨V, fun y => g y 0, hg.1,hv,hg.2 0,congrFun eg 0,
    fun y hy => congrFun ((eq y hy _ (mg hy)).mpr rfl) 0⟩

private lemma sheets {B : Set (Cn n)} (o : IsOpen B) {z : Cn n} (hz : z ∈ B)
    (p : Cn n → ℂ[X])
    (diff : DifferentiableOn ℂ (fun x : Cn n × ℂ => (p x.1).eval x.2) (B ×ˢ Set.univ))
    (m : ∀ y, (p y).Monic) (deg : ∀ y, (p y).natDegree = d)
    (simple : ¬ ∃ w, 1 < (p z).rootMultiplicity w) :
    ∃ V ⊆ B, IsOpen V ∧ z ∈ V ∧ ∃ g : Fin d → Cn n → ℂ,
      (∀ i, HolomorphicOn (g i) V) ∧ ∀ y ∈ V, Function.Injective (fun i => g i y) ∧
        {w | (p y).IsRoot w} = Set.range (fun i => g i y) := by
  have nd : (p z).roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun w => by
    rw [count_roots]
    exact le_of_not_gt fun h => simple ⟨w,h⟩
  have card : (p z).roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup nd, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,deg]
  let e := (Finset.equivFinOfCardEq card).symm
  have root (i : Fin d) : (p z).IsRoot (e i).val :=
    (mem_roots (m z).ne_zero).mp (Multiset.mem_toFinset.mp (e i).property)
  choose U g ou hu hg eg rg using fun i => branch o hz p diff (e i).val (root i)
    (fun h => simple ⟨_, (one_lt_rootMultiplicity_iff_isRoot (m z).ne_zero).mpr ⟨root i,h⟩⟩)
  have cont (i) := (powerDifferentiable (hg i)).continuousOn.continuousAt ((ou i).mem_nhds (hu i))
  have sep : ∀ᶠ y in 𝓝 z, ∀ i j, i ≠ j → g i y ≠ g j y := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    have ne : g i z ≠ g j z := by
      rw [eg,eg]
      exact fun he => hij (e.injective (Subtype.ext he))
    exact (((cont i).ne_iff_eventually_ne (cont j)).mp ne).mono fun _ h _ => h
  have all : ∀ᶠ y in 𝓝 z, ∀ i, y ∈ U i :=
    eventually_all.mpr fun i => (ou i).mem_nhds (hu i)
  obtain ⟨V,sub,ov,hv⟩ := _root_.mem_nhds_iff.mp (inter_mem (o.mem_nhds hz) (all.and sep))
  refine ⟨V,fun _ h => (sub h).1,ov,hv,g,fun i => (holomorphicIff ov).mpr
    ((powerDifferentiable (hg i)).mono fun _ h => (sub h).2.1 i), ?_⟩
  intro y hy
  have inj : Function.Injective (fun i => g i y) :=
    fun i j h => Classical.byContradiction fun he => (sub hy).2.2 i j he h
  refine ⟨inj,?_⟩
  have eq : Finset.univ.image (fun i => g i y) = (p y).roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
      exact Multiset.mem_toFinset.mpr ((mem_roots (m y).ne_zero).mpr (rg i y ((sub hy).2.1 i)))
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq (deg y))
  ext w
  simp only [Set.mem_ofPred_eq, ← mem_roots (m y).ne_zero, ← Multiset.mem_toFinset, ← eq]
  simp [Set.mem_range]

private lemma translateBack {m : ℕ} (a b : Cn m) (x : germRing a) :
    translateGerm b a (translateGerm a b x) = x := by
  obtain ⟨G,_,hg⟩ := x.property
  apply Subtype.ext
  change (x.val.compTendsto (fun z => z - b + a)
    (by simpa using (show Continuous (fun z => z - b + a) by fun_prop).tendsto b)).compTendsto
    (fun z => z - a + b) (by simpa using (show Continuous (fun z => z - a + b) by fun_prop).tendsto a) = x.val
  rw [← hg]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun z => by
    change G (z - a + b - b + a) = G z
    simp

private lemma transport {m : ℕ} {a : Cn m} (f : germRing a) (F : Cn m → ℂ)
    (ef : (F : Germ (𝓝 a) ℂ) = f.val) (L : Cn m ≃L[ℂ] Cn m)
    (g : Rn m) (eg : (↑(fun z => F (a + L z)) : Germ (𝓝 (0 : Cn m)) ℂ) = g.val)
    (hr : (Ideal.span {f}).IsRadical) : IsRadical g := by
  have hol (T : Cn m ≃L[ℂ] Cn m) : HolomorphicMapOn T Set.univ := by
    refine ⟨isOpen_univ, fun j => (holomorphicIff isOpen_univ).2 ?_⟩
    fun_prop
  obtain ⟨e,he⟩ := germChange L L.symm _ _ (hol L) (hol L.symm)
    (Set.mem_univ _) (Set.mem_univ _) (map_zero _) (map_zero _)
    (Eventually.of_forall fun z => L.symm_apply_apply z)
    (Eventually.of_forall fun z => L.apply_symm_apply z)
  have eq : g = e (translateGerm a 0 f) := by
    apply Subtype.ext
    have rep : (↑(fun z => F (z - 0 + a)) : Germ (𝓝 (0 : Cn m)) ℂ) =
        (translateGerm a 0 f).val := by
      change _ = f.val.compTendsto (fun z => z - 0 + a)
        (by simpa using (show Continuous (fun z => z - 0 + a) by fun_prop).tendsto 0)
      rw [← ef]
      rfl
    rw [← eg,he _ _ rep]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z => by simp [add_comm]
  rw [eq]
  intro k x hx
  have h := map_dvd (translateGerm 0 a) (map_dvd e.symm hx)
  rw [e.symm_apply_apply,translateBack,map_pow,map_pow] at h
  have t := map_dvd e (map_dvd (translateGerm a 0) (isRadical_iff_span_singleton.mpr hr k _ h))
  rwa [translateBack,e.apply_symm_apply] at t

private lemma familyFacts (b : Fin d → Cn n → ℂ) {P : (Rn n)[X]} (hp : Distinguished P d)
    (eb : ∀ i, (b i : Germ (𝓝 (0 : Cn n)) ℂ) = (P.coeff i.val).val) :
    let p := X ^ d + low b
    PolynomialRep P p ∧ p.Monic ∧ p.natDegree = d ∧
    (∀ z w, (fiberPoly p z).eval w = monicFamily b (z,w)) ∧
    (∀ B : Set (Cn n), IsOpen B → (∀ i, DifferentiableOn ℂ (b i) B) →
      (∀ j, HolomorphicOn (p.coeff j) B) ∧
      DifferentiableOn ℂ (monicFamily b) (B ×ˢ Set.univ)) := by
  intro p
  have m : p.Monic := monic_X_pow_add (low_lt _)
  refine ⟨?_,m,?_,?_,?_⟩
  · unfold PolynomialRep
    conv_rhs => rw [high_eq hp]
    simp [p,low,Polynomial.map_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun t => C t * X ^ i.val) (eb i)
  · have h : p.degree = (d : WithBot ℕ) := by
      unfold p
      rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact low_lt _),degree_X_pow]
    rw [degree_eq_natDegree m.ne_zero] at h
    exact WithBot.coe_eq_coe.mp h
  · intro z w
    simp [fiberPoly,p,low,Polynomial.map_sum,eval_finsetSum,monicFamily]
  intro B o db
  constructor
  · intro j
    apply (holomorphicIff o).mpr
    unfold p
    rw [coeff_add,coeff_X_pow]
    apply DifferentiableOn.add
    · split <;> exact differentiableOn_const _
    by_cases hj : j < d
    · rw [show (low b).coeff j = b ⟨j,hj⟩ from low_coeff b ⟨j,hj⟩]
      exact db _
    rw [(degree_lt_iff_coeff_zero _ _).mp (low_lt _) j (le_of_not_gt hj)]
    exact differentiableOn_const _
  · unfold monicFamily
    refine DifferentiableOn.add (by fun_prop) (DifferentiableOn.fun_sum fun i _ => ?_)
    exact ((db i).comp differentiableOn_fst (fun _ hx => hx.1)).mul (by fun_prop)

private lemma properFibres {B : Set (Cn n)} {r : ℝ} (p : Cn n → ℂ[X])
    (Z : Cn n → Set ℂ) (eq : ∀ z ∈ B, Z z = {w | (p z).IsRoot w})
    (inside : ∀ z ∈ B, ∀ w ∈ Z z, ‖w‖ < r)
    (diff : DifferentiableOn ℂ (fun x : Cn n × ℂ => (p x.1).eval x.2) (B ×ˢ Set.univ))
    (K : Set (Cn n)) (sub : K ⊆ B) (ck : IsCompact K) :
    IsCompact {x : Cn n × ℂ | x.1 ∈ K ∧ x.2 ∈ Z x.1} := by
  let S := K ×ˢ closedBall (0 : ℂ) r
  have cs : IsCompact S := ck.prod (isCompact_closedBall _ _)
  have ct := diff.continuousOn.mono (show S ⊆ B ×ˢ Set.univ from
    fun x hx => ⟨sub hx.1,Set.mem_univ _⟩)
  have e : {x : Cn n × ℂ | x.1 ∈ K ∧ x.2 ∈ Z x.1} =
      S ∩ (fun x : Cn n × ℂ => (p x.1).eval x.2) ⁻¹' {0} := by
    ext x
    constructor
    · rintro ⟨hx,hw⟩
      refine ⟨⟨hx,mem_closedBall.mpr (by rw [dist_zero_right]; exact (inside _ (sub hx) _ hw).le)⟩,?_⟩
      rw [eq _ (sub hx)] at hw
      exact hw
    · rintro ⟨⟨hx,_⟩,hw⟩
      exact ⟨hx,by rw [eq _ (sub hx)]; exact hw⟩
  rw [e]
  exact cs.of_isClosed_subset (ct.preimage_isClosed_of_isClosed cs.isClosed isClosed_singleton)
    Set.inter_subset_left

set_option maxHeartbeats 1000000 in
theorem hypersurfaceProjection : Expected.hypersurfaceProjection := by
  intro n a f F ef nf zero Ω hΩ
  obtain ⟨L,H⟩ := goodDirection (fun _ : Unit => f) (fun _ => nf)
  obtain ⟨g,eg,d,reg⟩ := H ()
  let G := fun z => F (a + L z)
  have rep : (G : Germ (𝓝 (0 : Cn (n+1))) ℂ) = g.val := by
    rw [eg,← ef]
    rfl
  have pos : 1 ≤ d := Nat.pos_of_ne_zero fun hd => by
    subst d
    apply (germUnit g).mp (regularZero reg)
    change g.val.value = 0
    rw [← rep,Germ.value_ofFun]
    simpa [G] using zero
  obtain ⟨⟨u,P⟩,⟨hu,hp,fac⟩,_⟩ := (weierstrassPreparation g pos reg).1
  change g = u * evalLast n P at fac
  change Distinguished P d at hp
  change IsUnit u at hu
  obtain ⟨U,⟨W,ow,w0,hU⟩,eu⟩ := u.property
  have un : U 0 ≠ 0 := by
    change Germ.value (U : Germ (𝓝 (0 : Cn (n+1))) ℂ) ≠ 0
    rw [eu]
    exact (germUnit u).mp hu
  choose b Hb eb using fun j : Fin d => (P.coeff j.val).property
  choose V ov v0 hv using Hb
  have ca (j) := (powerDifferentiable (hv j)).continuousOn.continuousAt ((ov j).mem_nhds (v0 j))
  have az (j : Fin d) : b j 0 = 0 := by
    change Germ.value (b j : Germ (𝓝 (0 : Cn n)) ℂ) = 0
    rw [eb]
    exact hp.2.2 j j.isLt
  let p := X ^ d + low b
  obtain ⟨pr,pm,pd,evalp,holo⟩ := familyFacts b hp eb
  have eq : G =ᶠ[𝓝 0] fun x => U x * monicFamily b (splitPoint x) := by
    apply Germ.coe_eq.mp
    rw [rep,fac]
    change u.val * (evalLast n P).val = _
    rw [← eu,← high_rep hp b eb]
    rfl
  have j0 : joinLast (0 : Cn n × ℂ) = 0 := by
    ext i
    induction i using Fin.lastCases <;> simp [joinLast]
  have tj : Tendsto (joinLast (n := n)) (𝓝 0) (𝓝 0) := j0 ▸ cjoin.tendsto 0
  have nz := ((powerDifferentiable hU).continuousOn.continuousAt (ow.mem_nhds w0)).eventually_ne un
  have tL : Tendsto (fun x => a + L x) (𝓝 0) (𝓝 a) := by
    simpa only [Pi.add_apply, map_zero, add_zero] using! (continuous_const.add L.continuous : Continuous (fun x => a + L x)).tendsto 0
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (tj (inter_mem (eq.and nz) (tL hΩ)))
  rw [← ball_prod_same] at sub
  obtain ⟨D,⟨T,ot,t0,ht⟩,ed⟩ := (mulDet hp.1 P.derivative).property
  have multi := mulDetMultiple hp.1 pr pm D ed
  have all : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ j, z ∈ V j :=
    eventually_all.mpr fun j => (ov j).mem_nhds (v0 j)
  have roots := RootCount.rootsEnterDisc (0 : Cn n) b r hr ca az
  obtain ⟨s,hs,base⟩ := Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds (0 : Cn n) hr)
    (inter_mem (ot.mem_nhds t0) (all.and (roots.and multi))))
  let B := ball (0 : Cn n) s
  let Z := fun z : Cn n => {w : ℂ | ‖w‖ < r ∧ G (Fin.snoc z w) = 0}
  obtain ⟨coeffs,df⟩ := holo B isOpen_ball (fun i =>
    (powerDifferentiable (hv i)).mono fun _ hx => (base hx).2.2.1 i)
  have dif : DifferentiableOn ℂ (fun x : Cn n × ℂ => (fiberPoly p x.1).eval x.2)
      (B ×ˢ Set.univ) := by
    simp_rw [show ∀ z w, (fiberPoly p z).eval w = monicFamily b (z,w) from evalp]
    exact df
  have zroots (z) (hz : z ∈ B) : Z z = {w | (fiberPoly p z).IsRoot w} := by
    ext w
    change (‖w‖ < r ∧ G (joinLast (z,w)) = 0) ↔ (fiberPoly p z).eval w = 0
    rw [evalp]
    have fact (hw : ‖w‖ < r) : G (joinLast (z,w)) = 0 ↔ monicFamily b (z,w) = 0 := by
      have h := (sub (a := (z,w)) ⟨(base hz).1,by simpa using hw⟩).1
      have e : G (joinLast (z,w)) = U (joinLast (z,w)) * monicFamily b (splitPoint (joinLast (z,w))) := h.1
      rw [e,split_join,mul_eq_zero,or_iff_right h.2]
    exact ⟨fun h => (fact h.1).mp h.2,fun h => by
      have hw := (base hz).2.2.2.1 w h
      exact ⟨hw,(fact hw).mpr h⟩⟩
  have mon (z : Cn n) : (fiberPoly p z).Monic := pm.map _
  have deg (z : Cn n) : (fiberPoly p z).natDegree = d :=
    (pm.natDegree_map (Pi.evalRingHom _ z)).trans pd
  refine ⟨L,s,r,d,P,hp,p,D,hs,hr,pos,pr,
    fun z hz w hw => (sub (a := (z,w)) ⟨(base hz).1,by simpa using hw⟩).2,coeffs,(holomorphicIff isOpen_ball).mpr
    ((powerDifferentiable ht).mono fun _ hx => (base hx).2.1), ed, ?_,
    properFibres (fiberPoly p) Z zroots (fun _ _ _ hw => hw.1) dif, ?_, ?_⟩
  · intro z hz
    refine ⟨mon z,deg z,zroots z hz,?_,?_,(base hz).2.2.2.2⟩
    · change (Z z).Finite
      rw [zroots z hz]
      exact (fiberPoly p z).roots.toFinset.finite_toSet.subset fun _ hw =>
        Multiset.mem_toFinset.mpr ((mem_roots (mon z).ne_zero).mpr hw)
    · change (Z z).Nonempty
      rw [zroots z hz]
      exact IsAlgClosed.exists_root _ (by
        rw [degree_eq_natDegree (mon z).ne_zero,deg]
        exact_mod_cast Nat.ne_of_gt pos)
  · intro z hz hn
    obtain ⟨Y,ys,oy,yz,t,hty,et⟩ := sheets isOpen_ball hz (fiberPoly p) dif mon deg
      (fun h => hn ((base hz).2.2.2.2.mpr h))
    exact ⟨Y,ys,oy,yz,t,hty,fun y hy => ⟨(et y hy).1,
      (zroots y (ys hy)).trans (et y hy).2⟩⟩
  · intro rad
    apply reducedDet hp
    have rg := transport f F ef L g rep rad
    have assoc : Associated (evalLast n P) g := by
      rw [fac,mul_comm]
      exact associated_mul_unit_right _ _ hu
    exact fun k x h => assoc.dvd_iff_dvd_left.mpr (rg k x (assoc.dvd_iff_dvd_left.mp h))

end FourVolumes.AN05
