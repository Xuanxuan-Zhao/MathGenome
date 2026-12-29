import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpecialFibers
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CoverConnected
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RootCount
import Mathlib.RingTheory.Ideal.GoingUp
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_PARAM
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_NOETHERIAN

open Filter Topology
namespace FourVolumes.AN05.Sheets

variable {n d k : ℕ} {P : Ideal (Rn n)} {b : ProjectionBase P d}

private lemma zeroLocus
    (G : Fin k → Rn n) (g : Fin k → Cn n → ℂ)
    (hG : Ideal.span (Set.range G) = P)
    (hg : ∀ l, (G l).val = (g l : Germ (𝓝 (0 : Cn n)) ℂ))
    (U : Set (Cn n)) (o : IsOpen U) (h : 0 ∈ U) (hol : ∀ l, HolomorphicOn (g l) U) :
    ∃ X : AnalyticSetGerm (0 : Cn n), IsZeroGermOf P X ∧ RepresentsGerm X (locus g) := by
  let T : AnalyticSetGerm (0 : Cn n) :=
    ⟨((fun x => x ∈ locus g) : Germ (𝓝 (0 : Cn n)) Prop), U, U ∩ locus g, h,
      ⟨o, Set.inter_subset_left, fun x hx =>
        ⟨U, o, hx, Set.Subset.rfl, k, g, hol, fun y hy =>
          ⟨fun p => p.2, fun p => ⟨hy,p⟩⟩⟩⟩,
      Germ.coe_eq.mpr ((eventually_mem_set.mpr (o.mem_nhds h)).mono
        fun x hx => propext ⟨fun p => p.2, fun p => ⟨hx,p⟩⟩)⟩
  refine ⟨T,⟨?_,?_⟩,rfl⟩
  · change P ≤ germVanishingIdeal T
    rw [← hG, Ideal.span_le]
    rintro _ ⟨l,rfl⟩
    change Germ.LiftRel (fun p c => p → c = 0) T.val (G l).val
    rw [hg l]
    exact Eventually.of_forall fun x hx => hx l
  · intro X hX
    obtain ⟨_,Z,_,_,e⟩ := X.property
    change X.val ≤ ((fun x => x ∈ locus g) : Germ (𝓝 (0 : Cn n)) Prop)
    rw [← e, Germ.coe_le]
    have hv (l : Fin k) : ∀ᶠ x in 𝓝 (0 : Cn n), x ∈ Z → g l x = 0 := by
      have hm : G l ∈ P := hG ▸ Ideal.subset_span (Set.mem_range_self l)
      have H : Germ.LiftRel (fun p c => p → c = 0) X.val (G l).val := hX hm
      rw [← e, hg l] at H
      exact H
    exact (eventually_all.mpr hv).mono fun x hx hz l => hx l hz

private lemma openProduct (b : ProjectionBase P d) (r : Trans n d → ℝ) (s : Polyradius d) :
    IsOpen (base b ⁻¹' polydisc 0 s ∩ tube b r) := by
  have hc : Continuous b.coords := b.coords.toContinuousLinearEquiv.continuous
  apply IsOpen.inter
  · change IsOpen {x : Cn n | ∀ j, ‖b.coords x (Fin.castLE b.le j) - (0 : Cn d) j‖ < s.val j}
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt (((continuous_apply _).comp hc).sub continuous_const).norm continuous_const
  · unfold tube
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_apply _).comp hc).norm continuous_const

/-- Small products in the chosen linear coordinates refine any neighborhood,
including when one of the coordinate blocks is empty. -/
theorem productRefinement (b : ProjectionBase P d) {N : Set (Cn n)} (hN : N ∈ 𝓝 0) :
    ∃ u : ℝ, 0 < u ∧ ∀ (r : Trans n d → ℝ) (s : Polyradius d),
      (∀ i, r i < u) → (∀ j, s.val j < u) →
      base b ⁻¹' polydisc 0 s ∩ tube b r ⊆ N := by
  have hc : Continuous b.coords.symm := b.coords.symm.toContinuousLinearEquiv.continuous
  have h : b.coords.symm ⁻¹' N ∈ 𝓝 (0 : Cn n) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hN)
  obtain ⟨u,hu,sub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨u,hu,?_⟩
  intro r s hr hs x hx
  have hball : b.coords x ∈ Metric.ball (0 : Cn n) u := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hu]
    intro i
    by_cases hi : d ≤ i.val
    · exact (hx.2 ⟨i,hi⟩).trans (hr _)
    · let j : Fin d := ⟨i.val,not_le.mp hi⟩
      have hj : Fin.castLE b.le j = i := Fin.ext rfl
      simpa [base,hj] using (hx.1 j).trans (hs j)
  have hn : b.coords.symm (b.coords x) ∈ N := sub hball
  simpa using hn

/-- The ordinary graphs give local holomorphic coordinates with the
projection as chart. Excluding every other graph is an open condition. -/
theorem Adapted.regular {a : ProjectionData b} {c : Fin n → ℂ}
    {g : Fin k → Cn n → ℂ} {r : Trans n d → ℝ} {s : Polyradius d}
    (A : Adapted a c g r s) {x : Cn n}
    (hx : x ∈ (base b ⁻¹' polydisc 0 s ∩ tube b r) ∩ locus g)
    (hδ : rep (projectionDelta a.Q) (base b x) ≠ 0) :
    ReducedRegularAt ((base b ⁻¹' polydisc 0 s ∩ tube b r) ∩ locus g) x d := by
  let Z := (base b ⁻¹' polydisc 0 s ∩ tube b r) ∩ locus g
  obtain ⟨V,hV,_,f,hf,graphs⟩ := (A.2.2.2.2.2.2.2.2 (base b x) hx.1.1 hδ).2
  have hx' : x ∈ Set.range (fun i => f i (base b x)) := by
    rw [(graphs _ hV).2]
    exact ⟨hx,rfl⟩
  obtain ⟨i,hi⟩ := hx'
  have oV := (hf i).1
  have db : Differentiable ℂ (base b) := by
    apply differentiable_pi.mpr
    intro j
    exact (differentiable_apply (Fin.castLE b.le j)).comp
      b.coords.toContinuousLinearEquiv.differentiable
  have sec (y : Cn d) (hy : y ∈ V) : f i y ∈ Z ∧ base b (f i y) = y := by
    have h : f i y ∈ Set.range (fun j => f j y) := ⟨i,rfl⟩
    rw [(graphs y hy).2] at h
    exact h
  let U := {w | base b w ∈ V ∧ ∀ j, j ≠ i → f j (base b w) ≠ w}
  have oU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    change ∀ᶠ v in 𝓝 w, base b v ∈ V ∧ ∀ j, j ≠ i → f j (base b v) ≠ v
    refine Eventually.and (db.continuous.continuousAt.eventually (oV.eventually_mem hw.1)) ?_
    apply eventually_all.mpr
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => (h hj).elim
    have cf := ((holomorphicMapIff oV).mp (hf j)).continuousOn.continuousAt
      (oV.mem_nhds hw.1)
    exact ((cf.comp db.continuous.continuousAt).ne_iff_eventually_ne
      continuousAt_id).mp (hw.2 j hj) |>.mono fun _ h _ => h
  refine ⟨hx,U,V,base b,f i,⟨hV,?_⟩,(holomorphicMapIff oU).mpr db.differentiableOn,
    hf i,fun _ hw => hw.1.1,?_,?_,fun y hy => (sec y hy).2⟩
  · exact fun j hj e => hj ((graphs _ hV).1 (e.trans hi.symm))
  · intro y hy
    refine ⟨?_, (sec y hy).1⟩
    unfold U
    simp only [Set.mem_ofPred_eq,(sec y hy).2]
    exact ⟨hy,fun j hj e => hj ((graphs y hy).1 e)⟩
  · intro w hw
    have hw' : w ∈ Set.range (fun j => f j (base b w)) := by
      rw [(graphs _ hw.1.1).2]
      exact ⟨hw.2,rfl⟩
    obtain ⟨j,hj⟩ := hw'
    have e : j = i := by_contra fun h => hw.1.2 j h hj
    subst j
    exact hj

/-- A single adapted product suffices to control all sufficiently small
adapted products for the same equations. Connectedness is applied anew. -/
theorem adaptedShrinks (connected : Expected.coverConnected) (special : Expected.specialFibers)
    (a : ProjectionData b) (c : Fin n → ℂ) (G : Fin k → Rn n) (g : Fin k → Cn n → ℂ)
    (hG : Ideal.span (Set.range G) = P)
    (hg : ∀ l, (G l).val = (g l : Germ (𝓝 (0 : Cn n)) ℂ))
    (r₀ : Trans n d → ℝ) (s₀ : Polyradius d) (hr₀ : ∀ i, 0 < r₀ i)
    (A : Adapted a c g r₀ s₀) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (r : Trans n d → ℝ) (s : Polyradius d),
      (∀ i, 0 < r i ∧ r i < ρ) → (∀ j, s.val j < ρ) → Adapted a c g r s →
      let D := polydisc 0 s
      let δ := rep (projectionDelta a.Q)
      let O := {z | z ∈ D ∧ δ z ≠ 0}
      let Z := (base b ⁻¹' D ∩ tube b r) ∩ locus g
      let Y := (base b ⁻¹' O ∩ tube b r) ∩ locus g
      IsConnected O ∧ IsConnected Y ∧ Z ⊆ closure Y ∧
        (∀ z ∈ D, (Z ∩ base b ⁻¹' {z}).encard ≤ a.q) ∧
        ∀ x ∈ Y, ReducedRegularAt Z x d := by
  obtain ⟨ρ,hρ,L⟩ := special a c G g hG hg r₀ s₀ hr₀ A
  refine ⟨ρ,hρ,?_⟩
  intro r s hr hs B
  obtain ⟨ho,hy⟩ := connected a c g r s B
  obtain ⟨hd,hf⟩ := L r s hr hs
  refine ⟨ho,hy,hd.trans (closure_mono ?_),hf,?_⟩
  · rintro x ⟨⟨⟨hx,hw⟩,hg'⟩,hδ⟩
    exact ⟨⟨⟨hx,hδ⟩,hw⟩,hg'⟩
  · rintro x ⟨⟨⟨hx,hδ⟩,hw⟩,hg'⟩
    exact B.regular ⟨⟨hx,hw⟩,hg'⟩ hδ

/-- A germ pulled back from the base and vanishing on the locus is zero.
Multiplication by the nonzero discriminant handles the exceptional set. -/
private theorem baseVanish (a : ProjectionData b) (c : Fin n → ℂ) (g : Fin k → Cn n → ℂ)
    {ε : ℝ} (hε : 0 < ε)
    (H : ∀ r : Trans n d → ℝ, (∀ i, 0 < r i ∧ r i < ε) →
        ∃ η : ℝ, 0 < η ∧ ∀ s : Polyradius d, (∀ j, s.val j < η) → Adapted a c g r s)
    (X : AnalyticSetGerm (0 : Cn n)) (hX : RepresentsGerm X (locus g))
    (u : Rn d) (hu : b.pull u ∈ germVanishingIdeal X) : u = 0 := by
  have e : u.val = (rep u : Germ (𝓝 (0 : Cn d)) ℂ) := u.property.choose_spec.2.symm
  change Germ.LiftRel (fun p v => p → v = 0) X.val (b.pull u).val at hu
  unfold RepresentsGerm at hX
  rw [← hX, b.pull_eq u _ e] at hu
  let N := {x | x ∈ locus g → rep u (base b x) = 0}
  obtain ⟨v,hv,sub⟩ := productRefinement b (N := N) hu
  let r : Trans n d → ℝ := fun _ => min ε v / 2
  have hr (i) : 0 < r i ∧ r i < min ε v :=
    ⟨half_pos (lt_min hε hv),half_lt_self (lt_min hε hv)⟩
  obtain ⟨η,hη,K⟩ := H r (fun i => ⟨(hr i).1,lt_of_lt_of_le (hr i).2 (min_le_left _ _)⟩)
  let s : Polyradius d := ⟨fun _ => min η v / 2, fun _ => half_pos (lt_min hη hv)⟩
  have hs (j) : s.val j < min η v := half_lt_self (lt_min hη hv)
  have A := K s (fun j => lt_of_lt_of_le (hs j) (min_le_left _ _))
  have small := sub r s (fun i => lt_of_lt_of_le (hr i).2 (min_le_right _ _))
    (fun j => lt_of_lt_of_le (hs j) (min_le_right _ _))
  have hd : ∀ᶠ z in 𝓝 (0 : Cn d), z ∈ polydisc 0 s := by
    unfold polydisc
    exact eventually_all.mpr fun j =>
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using s.property j)
  suffices u * projectionDelta a.Q = 0 from (mul_eq_zero.mp this).resolve_right a.nonzero
  apply Subtype.ext
  change u.val * (projectionDelta a.Q).val = (0 : Germ (𝓝 (0 : Cn d)) ℂ)
  have ed : (projectionDelta a.Q).val = (rep (projectionDelta a.Q) : Germ (𝓝 (0 : Cn d)) ℂ) :=
    (projectionDelta a.Q).property.choose_spec.2.symm
  rw [e,ed,← Germ.coe_mul,← Germ.coe_zero,Germ.coe_eq]
  refine hd.mono fun z hz => ?_
  change rep u z * rep (projectionDelta a.Q) z = 0
  by_cases h : rep (projectionDelta a.Q) z = 0
  · exact mul_eq_zero_of_right _ h
  obtain ⟨V,hzV,_,f,_,F⟩ := (A.2.2.2.2.2.2.2.2 z hz h).2
  let i : Fin a.q := ⟨0,a.positive⟩
  have hx : f i z ∈ Set.range (fun j => f j z) := ⟨i,rfl⟩
  rw [(F z hzV).2] at hx
  have he : base b (f i z) = z := hx.2
  have hvz : rep u (base b (f i z)) = 0 := small hx.1.1 hx.1.2
  rw [he] at hvz
  exact mul_eq_zero_of_left hvz _

/-- In the finite domain extension a nonzero ideal contracts nontrivially.
Apply this to the image of the vanishing ideal modulo P. -/
private theorem idealFromContraction (b : ProjectionBase P d) (I : Ideal (Rn n))
    (hI : P ≤ I) (h : ∀ u, b.pull u ∈ I → u = 0) : I = P := by
  let _ := b.prime
  apply le_antisymm _ hI
  intro x hx
  by_contra hn
  let m := Ideal.Quotient.mk P
  have nz : m x ≠ 0 := fun he => hn (Ideal.Quotient.eq_zero_iff_mem.mp he)
  obtain ⟨p,hp,he⟩ := b.finite.to_isIntegral (m x)
  obtain ⟨i,hi,hm⟩ := Ideal.exists_coeff_ne_zero_mem_comap_of_root_mem nz
    (Ideal.mem_map_of_mem m hx) hp.ne_zero he
  apply hi
  apply h
  have mem : b.pull (p.coeff i) ∈ Ideal.comap m (Ideal.map m I) := hm
  rw [Ideal.comap_map_of_surjective m Ideal.Quotient.mk_surjective,
    sup_of_le_left (show Ideal.comap m ⊥ ≤ I from fun y hy =>
      hI (Ideal.Quotient.eq_zero_iff_mem.mp (show m y = 0 from hy)))] at mem
  exact mem

private lemma smallRoots (a : ProjectionData b) (i : Fin n) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in 𝓝 (0 : Cn d), ∀ w : ℂ, (family (a.W i) z).eval w = 0 → ‖w‖ < r := by
  let p := a.W i
  let f : Fin p.natDegree → Cn d → ℂ := fun j => rep (p.coeff j.val)
  have hc (j) : ContinuousAt (f j) 0 := by
    obtain ⟨U,o,h,H⟩ := (p.coeff j.val).property.choose_spec.1
    exact (powerDifferentiable H).continuousOn.continuousAt (o.mem_nhds h)
  have hz (j : Fin p.natDegree) : f j 0 = 0 := by
    have e : germValue 0 (p.coeff j.val) = 0 := by
      rw [← Polynomial.coeff_map,show p.map (germValue 0) = Polynomial.X ^ p.natDegree
        from a.specialW i,Polynomial.coeff_X_pow,ite_eq_right j.isLt.ne]
    change Germ.value (p.coeff j.val).val = 0 at e
    rw [← (p.coeff j.val).property.choose_spec.2] at e
    exact e
  have one : ∀ᶠ z in 𝓝 (0 : Cn d), rep (p.coeff p.natDegree) z = 1 := by
    have e := (p.coeff p.natDegree).property.choose_spec.2
    have m : p.coeff p.natDegree = 1 := (a.minimalW i).1
    have e' : (rep (p.coeff p.natDegree) : Germ (𝓝 (0 : Cn d)) ℂ) =
        ((fun _ : Cn d => (1 : ℂ)) : Germ (𝓝 (0 : Cn d)) ℂ) :=
      e.trans (congrArg Subtype.val m)
    exact Germ.coe_eq.mp e'
  filter_upwards [RootCount.rootsEnterDisc _ f r hr hc hz,one] with z H hz'
  intro w hw
  apply H w
  change (family p z).eval w = 0 at hw
  simp only [family, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_range_succ,hz',one_mul] at hw
  rw [Fin.sum_univ_eq_sum_range (fun j => rep (p.coeff j) z * w ^ j), add_comm]
  exact hw

private lemma discOpen (s : Polyradius d) : IsOpen (polydisc 0 s) := by
  unfold polydisc
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const

private lemma restrictHolo {U V : Set (Cn n)} {f : Cn n → ℂ}
    (h : HolomorphicOn f U) (o : IsOpen V) (sub : V ⊆ U) : HolomorphicOn f V :=
  (holomorphicIff o).mpr ((powerDifferentiable h).mono sub)

/-- Restrict the base and the tube while retaining the entire fibers. -/
theorem Adapted.restrictProduct {a : ProjectionData b} {c : Fin n → ℂ}
    {g : Fin k → Cn n → ℂ} {R r : Trans n d → ℝ} {S s : Polyradius d}
    (A : Adapted a c g R S) (hr : ∀ i, 0 < r i ∧ r i ≤ R i)
    (hs : polydisc 0 s ⊆ polydisc 0 S)
    (roots : ∀ z ∈ polydisc 0 s, ∀ i : Trans n d, ∀ w : ℂ,
      (family (a.W i.val) z).eval w = 0 → ‖w‖ < r i / 2) : Adapted a c g r s := by
  let Z := (base b ⁻¹' polydisc 0 S ∩ tube b R) ∩ locus g
  let Y := (base b ⁻¹' polydisc 0 s ∩ tube b r) ∩ locus g
  have sub : base b ⁻¹' polydisc 0 s ∩ tube b r ⊆ base b ⁻¹' polydisc 0 S ∩ tube b R :=
    fun _ h => ⟨hs h.1,fun i => lt_of_lt_of_le (h.2 i) (hr i).2⟩
  have ys : Y ⊆ Z := fun _ h => ⟨sub h.1,h.2⟩
  obtain ⟨hol,delta,coeff,poly,eqs,proper,fin,center,sheets⟩ := A
  have eq (K : Set (Cn d)) (hK : K ⊆ polydisc 0 s) :
      Y ∩ base b ⁻¹' K = Z ∩ base b ⁻¹' K := by
    apply Set.Subset.antisymm (Set.inter_subset_inter ys Set.Subset.rfl)
    intro x hx
    have hz := hK hx.2
    refine ⟨⟨⟨hz,?_⟩,hx.1.2⟩,hx.2⟩
    intro i
    exact (roots _ hz i _ ((eqs x hx.1).2 i).1).trans (half_lt_self (hr i).1)
  have fiber (z) (hz : z ∈ polydisc 0 s) := eq {z} (Set.singleton_subset_iff.mpr hz)
  refine ⟨fun l => restrictHolo (hol l) (openProduct b r s) sub,
    restrictHolo delta (discOpen s) hs, fun j => restrictHolo (coeff j) (discOpen s) hs,
    ?_, fun x hx => eqs x (ys hx), ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨m,e,h,_⟩ := poly z (hs hz)
    exact ⟨m,e,h,roots z hz⟩
  · intro K hK hc
    exact (eq K hK).symm ▸ (show IsCompact (Z ∩ base b ⁻¹' K) from proper K (hK.trans hs) hc)
  · intro z hz
    change (Y ∩ base b ⁻¹' {z}).Finite
    rw [fiber z hz]
    exact fin z (hs hz)
  · exact (fiber 0 (fun j => by simpa using s.property j)).trans center
  · intro z hz nz
    obtain ⟨bij,V,hzV,hV,f,hf,hg⟩ := sheets z (hs hz) nz
    refine ⟨?_,V ∩ polydisc 0 s,⟨hzV,hz⟩,fun y hy => ⟨hy.2,(hV hy.1).2⟩,f,?_,?_⟩
    · change Set.BijOn _ (Y ∩ base b ⁻¹' {z}) _
      rw [fiber z hz]
      exact bij
    · intro j
      exact ⟨(hf j).1.inter (discOpen s),fun l =>
        restrictHolo ((hf j).2 l) ((hf j).1.inter (discOpen s)) Set.inter_subset_left⟩
    · intro y hy
      exact ⟨(hg y hy.1).1, (hg y hy.1).2.trans (fiber y hy.2).symm⟩

/-- One adapted product generates a fundamental system, with transverse
radii chosen before the bound on the base radii. -/
theorem Adapted.cofinal {a : ProjectionData b} {c : Fin n → ℂ}
    {g : Fin k → Cn n → ℂ} {R : Trans n d → ℝ} {S : Polyradius d}
    (A : Adapted a c g R S) (hR : ∀ i, 0 < R i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : Trans n d → ℝ, (∀ i, 0 < r i ∧ r i < ε) →
      ∃ η : ℝ, 0 < η ∧ ∀ s : Polyradius d, (∀ j, s.val j < η) → Adapted a c g r s := by
  have bound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, t < R i :=
    eventually_all.mpr fun i => (gt_mem_nhds (hR i) : Set.Iio (R i) ∈ 𝓝 (0 : ℝ)) |>
      mem_nhdsWithin_of_mem_nhds
  obtain ⟨ε,hε,le⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioi 0).and bound).exists
  refine ⟨ε,hε,?_⟩
  intro r hr
  have roots : ∀ᶠ z in 𝓝 (0 : Cn d), ∀ i : Trans n d, ∀ w : ℂ,
      (family (a.W i.val) z).eval w = 0 → ‖w‖ < r i / 2 :=
    eventually_all.mpr fun i => smallRoots a i.val (half_pos (hr i).1)
  have inside := (discOpen S).eventually_mem (show (0 : Cn d) ∈ polydisc 0 S from
    fun j => by simpa using S.property j)
  obtain ⟨η,hη,K⟩ := Metric.mem_nhds_iff.mp (inside.and roots)
  refine ⟨η,hη,?_⟩
  intro s hs
  have sub : polydisc 0 s ⊆ Metric.ball (0 : Cn d) η := by
    intro z hz
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hη]
    intro j
    simpa using (hz j).trans (hs j)
  exact A.restrictProduct (fun i => ⟨(hr i).1, ((hr i).2.trans (le i)).le⟩)
    (fun _ hz => (K (sub hz)).1) (fun _ hz => (K (sub hz)).2)

/-- A single initial representative per projection suffices. -/
theorem parametrizationOfOneProduct (connected : Expected.coverConnected)
    (special : Expected.specialFibers)
    (initial : ∀ {n d : ℕ} {P : Ideal (Rn n)} {b : ProjectionBase P d} (a : ProjectionData b),
      ∃ (c : Fin n → ℂ) (t : Rn n), Ideal.Quotient.mk P t = a.theta ∧
        t.val = (form b c : Germ (𝓝 (0 : Cn n)) ℂ) ∧
      ∃ (k : ℕ) (G : Fin k → Rn n) (g : Fin k → Cn n → ℂ),
        Ideal.span (Set.range G) = P ∧
        (∀ l, (G l).val = (g l : Germ (𝓝 (0 : Cn n)) ℂ)) ∧
        ∃ (r : Trans n d → ℝ) (s : Polyradius d), (∀ i, 0 < r i) ∧ Adapted a c g r s) :
    Expected.finiteLocalParametrization := by
  intro n d P b a
  obtain ⟨c,t,ht,he,k,G,g,hG,hg,r₀,s₀,hr₀,A⟩ := initial a
  obtain ⟨ε,hε,H⟩ := A.cofinal hr₀
  have h0 : (0 : Cn n) ∈ base b ⁻¹' polydisc 0 s₀ ∩ tube b r₀ := by
    constructor
    · intro j
      simpa [base] using s₀.property j
    · intro i
      simpa using hr₀ i
  obtain ⟨X,hX,hrep⟩ := zeroLocus G g hG hg _ (openProduct b r₀ s₀) h0 A.1
  have hI := idealFromContraction b (germVanishingIdeal X) hX.1
    (baseVanish a c g hε H X hrep)
  obtain ⟨ρ,hρ,L⟩ := adaptedShrinks connected special a c G g hG hg r₀ s₀ hr₀ A
  refine ⟨X,hX,hI,c,t,ht,he,k,G,g,hG,hg,
    hrep,
    min ε ρ, lt_min hε hρ, ?_⟩
  intro r hr
  obtain ⟨u,hu,M⟩ := H r (fun i => ⟨(hr i).1, lt_of_lt_of_le (hr i).2 (min_le_left _ _)⟩)
  refine ⟨min u ρ, lt_min hu hρ, ?_⟩
  intro s hs
  have B := M s (fun j => lt_of_lt_of_le (hs j) (min_le_left _ _))
  obtain ⟨ho,hy,hd,hf,_⟩ := L r s
    (fun i => ⟨(hr i).1, lt_of_lt_of_le (hr i).2 (min_le_right _ _)⟩)
    (fun j => lt_of_lt_of_le (hs j) (min_le_right _ _)) B
  exact ⟨B,ho,hy,hd,hf⟩

/-- Assembly with the vanishing ideal computed by contraction. -/
theorem assembleParametrization (ordinary : Expected.ordinarySheets)
    (connected : Expected.coverConnected)
    (special : Expected.specialFibers) : Expected.finiteLocalParametrization := by
  apply parametrizationOfOneProduct connected special
  intro n d P b a
  let _ := b.prime
  obtain ⟨c,t,ht,he⟩ := a.linearForm
  obtain ⟨k,G,hG⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (germNoetherian n P)
  let g := fun i => rep (G i)
  have hg (i : Fin k) : (G i).val = (g i : Germ (𝓝 (0 : Cn n)) ℂ) :=
    (G i).property.choose_spec.2.symm
  obtain ⟨ε,hε,H⟩ := (ordinary a c t ht he G g hG hg).2
  let r₀ : Trans n d → ℝ := fun _ => ε / 2
  have hr₀ (i : Trans n d) : 0 < r₀ i ∧ r₀ i < ε :=
    ⟨half_pos hε, half_lt_self hε⟩
  obtain ⟨η,hη,K⟩ := H r₀ hr₀
  let s₀ : Polyradius d := ⟨fun _ => η / 2, fun _ => half_pos hη⟩
  have A := K s₀ (fun _ => half_lt_self hη)
  exact ⟨c,t,ht,he,k,G,g,hG,hg,r₀,s₀,fun i => (hr₀ i).1,A⟩

theorem finiteLocalParametrization : Expected.finiteLocalParametrization :=
  assembleParametrization ordinarySheets coverConnected specialFibers

end FourVolumes.AN05.Sheets
