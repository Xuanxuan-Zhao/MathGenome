import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SpecialFibers
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_REMOVAL
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Data.Set.Card
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PrimeIdeal
noncomputable section
open Filter Topology Set Metric
namespace FourVolumes.AN05.Sheets
open private dense openDiff from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_BOUNDED_EXTENSION
variable {n d k q : ℕ} {P : Ideal (Rn n)} {b : ProjectionBase P d}

/-- Use the zero germ for the forward implication and the analytic locus
of the given finite list for the reverse implication. -/
private lemma cancel (b : ProjectionBase P d) (hp : Expected.primeIdeal)
    (G : Fin k → Rn n) (g : Fin k → Cn n → ℂ)
    (hG : Ideal.span (range G) = P)
    (he : ∀ i, (G i).val = (g i : Germ (𝓝 (0 : Cn n)) ℂ))
    {U : Set (Cn n)} (ho : IsOpen U) (hu : 0 ∈ U) (hg : ∀ i, HolomorphicOn (g i) U)
    (p : Rn n) (hn : p ∉ P) (D F : Cn n → ℂ)
    (hd : p.val = (D : Germ (𝓝 (0 : Cn n)) ℂ))
    (hf : HolomorphicOn F U)
    (hz : ∀ x ∈ U, x ∈ locus g → D x ≠ 0 → F x = 0) :
    ∀ᶠ x in 𝓝 (0 : Cn n), x ∈ locus g → F x = 0 := by
  have := b.prime
  obtain ⟨S,_,hs⟩ := hp P
  obtain ⟨V,Z,_,_,ez⟩ := S.property
  have hzG : ∀ᶠ x in 𝓝 (0 : Cn n), x ∈ Z → x ∈ locus g := by
    have hh : ∀ i, ∀ᶠ x in 𝓝 (0 : Cn n), x ∈ Z → g i x = 0 := by
      intro i
      have h : G i ∈ germVanishingIdeal S := by
        rw [hs, ← hG]
        exact Ideal.subset_span (mem_range_self i)
      change Germ.LiftRel (fun t z => t → z = 0) S.val (G i).val at h
      rw [← ez, he i] at h
      exact h
    filter_upwards [eventually_all.mpr hh] with x hx h
    exact fun i => hx i h
  let f : Rn n := ⟨F, F, ⟨U,ho,hu,hf⟩,rfl⟩
  have hpf : p * f ∈ P := by
    rw [← hs]
    change Germ.LiftRel (fun t z => t → z = 0) S.val (p.val * (F : Germ (𝓝 (0 : Cn n)) ℂ))
    rw [← ez, hd, ← Germ.coe_mul, Germ.liftRel_coe]
    filter_upwards [hzG,ho.mem_nhds hu] with x hx hxu hxz
    exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr (hz x hxu (hx hxz)))
  have ha : IsAnalyticSubset U (U ∩ locus g) :=
    ⟨ho,inter_subset_left, fun x hx => ⟨U,ho,hx,Subset.rfl,k,g,hg,
      fun y hy => ⟨fun h => h.2,fun h => ⟨hy,h⟩⟩⟩⟩
  let T : AnalyticSetGerm (0 : Cn n) :=
    ⟨(fun x => x ∈ U ∩ locus g), U, U ∩ locus g, hu,ha,rfl⟩
  have ht : P ≤ germVanishingIdeal T := by
    rw [← hG, Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    change Germ.LiftRel (fun t z => t → z = 0) T.val (G i).val
    rw [he i]
    exact Eventually.of_forall fun x (hx : x ∈ U ∩ locus g) => hx.2 i
  have h := ht ((b.prime.mem_or_mem hpf).resolve_left hn)
  change ∀ᶠ x in 𝓝 (0 : Cn n), x ∈ U ∩ locus g → F x = 0 at h
  filter_upwards [h, ho.mem_nhds hu] with x hx hy h
  exact hx ⟨hy,h⟩

private lemma separate (v : ℕ × Fin q → Cn n) (hv : ∀ i, v i ≠ 0) :
    ∃ L : Cn n →L[ℂ] ℂ, ∀ i, L (v i) ≠ 0 := by
  let A := fun i => {L : Cn n →L[ℂ] ℂ | L (v i) ≠ 0}
  have ho : ∀ i, IsOpen (A i) := fun i =>
    isOpen_ne_fun (ContinuousLinearMap.apply ℂ ℂ (v i)).continuous continuous_const
  have hd : ∀ i, Dense (A i) := by
    intro i
    apply dense_iff_inter_open.mpr
    rintro U hU ⟨L,hL⟩
    by_cases h : L (v i) ≠ 0
    · exact ⟨L,hL,h⟩
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (hv i)
    let p : Cn n →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have ht : Tendsto (fun z : ℂ => L + z • p) (𝓝[≠] 0) (𝓝 L) := by
      have hc : Continuous (fun z : ℂ => L + z • p) := by fun_prop
      have ht0 : Tendsto (fun z : ℂ => L + z • p) (𝓝[≠] 0) (𝓝 (L + (0 : ℂ) • p)) :=
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have e : L + (0 : ℂ) • p = L := by ext x; simp [add_apply, smul_apply]
      rwa [e] at ht0
    obtain ⟨z,hz,hne⟩ := ((ht.eventually (hU.eventually_mem hL)).and
      self_mem_nhdsWithin).exists
    refine ⟨_,hz,?_⟩
    change (L + z • p) (v i) ≠ 0
    rw [add_apply, not_ne_iff.mp h, zero_add,
      smul_apply, smul_eq_mul]
    exact mul_ne_zero hne hj
  obtain ⟨L,hL⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  exact ⟨L,mem_iInter.mp hL⟩

private def value (L : Cn n →L[ℂ] ℂ) (x : Cn n) (t : Fin q → Cn n) :=
  ∏ j, L (x - t j)

private lemma contValue (L : Cn n →L[ℂ] ℂ) :
    Continuous (fun p : Cn n × (Fin q → Cn n) => value L p.1 p.2) := by
  unfold value
  fun_prop

/-- Each linear functional can have its own exceptional neighborhood.
A sequence of failures would admit a single separating functional. -/
private lemma matchTuple (R : Cn n → (Fin q → Cn n) → Prop)
    (h : ∀ L : Cn n →L[ℂ] ℂ, ∀ᶠ x in 𝓝 (0 : Cn n), ∀ t, R x t → value L x t = 0) :
    ∀ᶠ x in 𝓝 (0 : Cn n), ∀ t, R x t → x ∈ range t := by
  by_contra he
  obtain ⟨x,hx,hb⟩ := exists_seq_forall_of_frequently (show ∃ᶠ x in 𝓝 (0 : Cn n),
    ¬ ∀ t, R x t → x ∈ range t from fun hh => he (hh.mono fun _ => not_not.mp))
  push Not at hb
  choose t ht hn using hb
  obtain ⟨L,hL⟩ := separate (q := q) (fun i => x i.1 - t i.1 i.2)
    (fun i => sub_ne_zero.mpr fun e => hn i.1 ⟨i.2,e.symm⟩)
  obtain ⟨m,hm⟩ := (hx.eventually (h L)).exists
  exact (Finset.prod_ne_zero_iff.mpr fun j _ => hL (m,j)) (hm _ (ht m))

private lemma value_eq (L : Cn n →L[ℂ] ℂ) (x : Cn n)
    {t u : Fin q → Cn n} (ht : Function.Injective t) (hu : Function.Injective u)
    (he : range t = range u) : value L x t = value L x u := by
  classical
  have h : ∀ i, ∃ j, u j = t i := fun i => show t i ∈ range u by rw [← he]; exact mem_range_self i
  choose f hf using h
  refine Finset.prod_bij (fun i _ => f i) (by simp) ?_ ?_ (fun i _ => by rw [hf])
  · exact fun i _ j _ e => ht (by rw [← hf i, e, hf])
  · intro j _
    obtain ⟨i,hi⟩ := show u j ∈ range t by rw [he]; exact mem_range_self j
    exact ⟨i,Finset.mem_univ _,hu ((hf i).trans hi)⟩

private lemma diffProd (f : Fin q → Cn n → ℂ) {x : Cn n}
    (h : ∀ i, DifferentiableAt ℂ (f i) x) (s : Finset (Fin q)) :
    DifferentiableAt ℂ (fun y => ∏ i ∈ s, f i y) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

private def Limits (π : Cn n → Cn d) (D : Cn d → ℂ) (T : Cn d → Fin q → Cn n)
    (x : Cn n) (t : Fin q → Cn n) : Prop :=
  ∃ u : ℕ → Cn n, Tendsto u atTop (𝓝 x) ∧
    (∀ m, D (π (u m)) ≠ 0) ∧ Tendsto (fun m => T (π (u m))) atTop (𝓝 t)

/-- Evaluate the sheet polynomial at L(x) before extending. This permits
bounded removal on an ambient ball. Continuity then tests every limiting
enumeration of the sheets, including tuples with repeated entries. -/
private lemma extendProducts
    (π : Cn n → Cn d) (D : Cn d → ℂ) (T : Cn d → Fin q → Cn n)
    (X K : Set (Cn n)) (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    (hd : HolomorphicOn (D ∘ π) (ball 0 r))
    (hne : ¬ (D ∘ π) =ᶠ[𝓝 0] fun _ => 0)
    (ht : ∀ x ∈ ball 0 r, D (π x) ≠ 0 →
      (∀ j, T (π x) j ∈ K) ∧ (x ∈ X → x ∈ range (T (π x))) ∧
      ∀ L : Cn n →L[ℂ] ℂ, DifferentiableAt ℂ (fun y => value L y (T (π y))) x)
    (hc : ∀ F, HolomorphicOn F (ball 0 r) →
      (∀ x ∈ ball 0 r, x ∈ X → D (π x) ≠ 0 → F x = 0) →
      ∀ᶠ x in 𝓝 (0 : Cn n), x ∈ X → F x = 0) :
    ball 0 r ⊆ closure {x | D (π x) ≠ 0} ∧
    ∀ᶠ x in 𝓝 (0 : Cn n), x ∈ X → ∀ t, Limits π D T x t → x ∈ range t := by
  let U := ball (0 : Cn n) r
  let Z := {x ∈ U | D (π x) = 0}
  have ha : IsAnalyticSubset U Z := by
    refine ⟨isOpen_ball, fun _ h => h.1, fun x hx =>
      ⟨U,isOpen_ball,hx,Subset.rfl,1,fun _ => D ∘ π,fun _ => hd,fun y hy => ?_⟩⟩
    exact ⟨fun h _ => h.2, fun h => ⟨hy,h 0⟩⟩
  have hh : ∀ x ∈ U, ¬ connectedComponentIn U x ⊆ Z := by
    intro x hx h
    rw [(convex_ball (0 : Cn n) r).isPreconnected.connectedComponentIn hx] at h
    exact hne (show ∀ᶠ y in 𝓝 (0 : Cn n), D (π y) = 0 from
      (eventually_mem_set.mpr (ball_mem_nhds _ hr)).mono fun _ hy => (h hy).2)
  refine ⟨(dense ha hh).trans (closure_mono fun x hx h => hx.2 ⟨hx.1,h⟩), ?_⟩
  suffices H : ∀ᶠ x in 𝓝 (0 : Cn n), ∀ t, (x ∈ X ∧ Limits π D T x t) → x ∈ range t from
    H.mono fun _ h hx t ht' => h t ⟨hx,ht'⟩
  apply matchTuple
  intro L
  let f := fun x => value L x (T (π x))
  have H : HolomorphicOn f (U \ Z) := by
    apply (holomorphicIff (openDiff ha)).mpr
    exact fun x hx => ((ht x hx.1 (fun e => hx.2 ⟨hx.1,e⟩)).2.2 L).differentiableWithinAt
  have hk : IsCompact {t : Fin q → Cn n | ∀ i, t i ∈ K} :=
    isCompact_pi_infinite (fun _ => hK)
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0 : Cn n) r).prod hk).exists_bound_of_continuousOn
    (contValue L).continuousOn
  obtain ⟨F,hF,eq,_⟩ := boundedExtension ha hh H (by
    intro x _
    refine ⟨M, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hM (y,T (π y)) ⟨ball_subset_closedBall hy.1,
      (ht y hy.1 (fun e => hy.2 ⟨hy.1,e⟩)).1⟩)
  have hz := hc F hF (by
    intro x hx hX hD
    rw [eq (show x ∈ U \ Z from ⟨hx, fun h => hD h.2⟩)]
    obtain ⟨j,hj⟩ := (ht x hx hD).2.1 hX
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj,sub_self,map_zero]))
  filter_upwards [hz,ball_mem_nhds (0 : Cn n) hr] with x hx hu t h
  obtain ⟨u,hu',hd',ht'⟩ := h.2
  have hlim := ((powerDifferentiable hF).continuousOn.continuousAt
    (isOpen_ball.mem_nhds hu)).tendsto.comp hu'
  rw [← hx h.1]
  apply tendsto_nhds_unique_of_eventuallyEq ((contValue L).continuousAt.tendsto.comp
    (hu'.prodMk_nhds ht')) hlim
  filter_upwards [hu'.eventually (isOpen_ball.eventually_mem hu)] with m hm
  exact (eq (show u m ∈ U \ Z from ⟨hm,fun e => hd' m e.2⟩)).symm

/-- Properness supplies a limiting tuple. Translating the approaching
sequence by a vector in the kernel of the projection preserves the entire
tuple, so one tuple suffices for the whole restricted fiber. -/
private lemma conclude (π : Cn n →L[ℂ] Cn d) (D : Cn d → ℂ) (T : Cn d → Fin q → Cn n)
    (X K U : Set (Cn n)) (hK : IsCompact K)
    (hT : ∀ x ∈ U, D (π x) ≠ 0 → ∀ j, T (π x) j ∈ K ∧
      T (π x) j ∈ X ∧ π (T (π x) j) = π x)
    (hd : U ⊆ closure {x | D (π x) ≠ 0})
    (V : Set (Cn n)) (ho : IsOpen V) (hv : V ⊆ U)
    (hm : ∀ x ∈ V, x ∈ X → ∀ t, Limits π D T x t → x ∈ range t) :
    V ∩ X ⊆ closure {x ∈ V ∩ X | D (π x) ≠ 0} ∧
    ∀ z, ((V ∩ X) ∩ π ⁻¹' {z}).encard ≤ q := by
  have lim (x) (hx : x ∈ V) : ∃ t, Limits π D T x t := by
    obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (hd (hv hx))
    have hk : IsCompact {t : Fin q → Cn n | ∀ i, t i ∈ K} :=
      isCompact_pi_infinite (fun _ => hK)
    obtain ⟨m,hm'⟩ := eventually_atTop.1 (ht.eventually (ho.eventually_mem hx))
    obtain ⟨t,_,φ,hφ,he⟩ := hk.tendsto_subseq (x := fun l => T (π (u (l+m))))
      (fun l i => (hT _ (hv (hm' _ (Nat.le_add_left m l))) (hu _) i).1)
    exact ⟨t,fun l => u (φ l + m), ht.comp
      ((tendsto_add_atTop_nat m).comp hφ.tendsto_atTop), fun _ => hu _, he⟩
  constructor
  · rintro x ⟨hx,hx'⟩
    obtain ⟨t,h⟩ := lim x hx
    obtain ⟨i,hi⟩ := hm x hx hx' t h
    obtain ⟨u,hu,hd',ht⟩ := h
    have hi' := tendsto_pi_nhds.mp ht i
    rw [hi] at hi'
    apply mem_closure_of_tendsto hi'
    filter_upwards [hu.eventually (ho.eventually_mem hx),
      hi'.eventually (ho.eventually_mem hx)] with m hm' hm''
    have he := (hT _ (hv hm') (hd' m) i).2
    exact ⟨⟨hm'',he.1⟩,by rw [he.2]; exact hd' m⟩
  · intro z
    let A := (V ∩ X) ∩ π ⁻¹' {z}
    rcases A.eq_empty_or_nonempty with h|⟨x,hx⟩
    · change A.encard ≤ _
      simp [h]
    obtain ⟨t,u,hu,hd',ht⟩ := lim x hx.1.1
    have hs : A ⊆ range t := by
      intro y hy
      have hxy : π y = π x := (show π y = z from hy.2).trans (show π x = z from hx.2).symm
      have he (m) : π (u m - x + y) = π (u m) := by rw [map_add,map_sub,hxy,sub_add_cancel]
      apply hm y hy.1.1 hy.1.2 t
      refine ⟨fun m => u m - x + y, ?_, fun m => by rw [he]; exact hd' m, ?_⟩
      · simpa using (hu.sub (tendsto_const_nhds (x := x))).add (tendsto_const_nhds (x := y))
      · simp only [he]; exact ht
    apply (encard_le_encard hs).trans
    simpa [encard_univ] using encard_image_le t univ

private lemma enumerate (π : Cn n →L[ℂ] Cn d) (D : Cn d → ℂ)
    (X : Set (Cn n)) (B : Set (Cn d))
    (hs : ∀ z ∈ B, D z ≠ 0 →
      ∃ V : Set (Cn d), z ∈ V ∧ V ⊆ {y | y ∈ B ∧ D y ≠ 0} ∧
        ∃ f : Fin q → Cn d → Cn n, (∀ j, HolomorphicMapOn (f j) V) ∧
          ∀ y ∈ V, Function.Injective (fun j => f j y) ∧
            range (fun j => f j y) = X ∩ π ⁻¹' {y}) (hq : 0 < q) :
    ∃ T : Cn d → Fin q → Cn n,
      (∀ z ∈ B, D z ≠ 0 → range (T z) = X ∩ π ⁻¹' {z}) ∧
      ∀ x, π x ∈ B → D (π x) ≠ 0 → ∀ L : Cn n →L[ℂ] ℂ,
        DifferentiableAt ℂ (fun y => value L y (T (π y))) x := by
  classical
  have H : ∀ z, ∃ t : Fin q → Cn n, z ∈ B → D z ≠ 0 →
      Function.Injective t ∧ range t = X ∩ π ⁻¹' {z} := by
    intro z
    by_cases h : z ∈ B ∧ D z ≠ 0
    · obtain ⟨V,hv,_,f,_,hf⟩ := hs z h.1 h.2
      exact ⟨fun i => f i z,fun _ _ => hf z hv⟩
    exact ⟨0,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose T ht using H
  refine ⟨T,fun z hz h => (ht z hz h).2,?_⟩
  intro x hx hd L
  obtain ⟨V,hv,hV,f,hf,he⟩ := hs _ hx hd
  have ho := (hf ⟨0,hq⟩).1
  have hl (i) : DifferentiableAt ℂ (fun y => L (y - f i (π y))) x := by
    have h := ((holomorphicMapIff ho).mp (hf i)).differentiableAt (ho.mem_nhds hv)
    exact L.differentiableAt.comp x (differentiableAt_id.sub (h.comp x π.differentiableAt))
  apply (diffProd _ hl Finset.univ).congr_of_eventuallyEq
  filter_upwards [π.continuous.continuousAt.eventually (ho.eventually_mem hv)] with y hy
  have e := ht _ (hV hy).1 (hV hy).2
  exact value_eq L y e.1 (he _ hy).1 (e.2.trans (he _ hy).2.symm)

private def proj (b : ProjectionBase P d) : Cn n →L[ℂ] Cn d :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (Fin.castLE b.le i)).comp
      b.coords.toContinuousLinearEquiv.toContinuousLinearMap

private lemma openBase (s : Polyradius d) : IsOpen (polydisc 0 s) := by
  unfold polydisc
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (by fun_prop) continuous_const

private lemma openProduct (b : ProjectionBase P d) (r : Trans n d → ℝ) (s : Polyradius d) :
    IsOpen (base b ⁻¹' polydisc 0 s ∩ tube b r) := by
  apply ((openBase s).preimage (proj b).continuous).inter
  unfold tube
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i.val).comp b.coords.toContinuousLinearEquiv.continuous).norm
      continuous_const

private lemma shrink (b : ProjectionBase P d) {A : Set (Cn n)} (ha : A ∈ 𝓝 (0 : Cn n)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (r : Trans n d → ℝ) (s : Polyradius d),
      (∀ i, 0 < r i ∧ r i < ε) → (∀ j, s.val j < ε) →
      base b ⁻¹' polydisc 0 s ∩ tube b r ⊆ A := by
  have h : Tendsto b.coords.symm (𝓝 0) (𝓝 0) := by
    simpa using b.coords.symm.toContinuousLinearEquiv.continuous.tendsto 0
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (h ha)
  refine ⟨ε,hε,?_⟩
  intro r s hr hs x hx
  suffices b.coords x ∈ ball 0 ε by
    simpa using (show b.coords.symm (b.coords x) ∈ A from he this)
  rw [mem_ball,dist_zero_right,pi_norm_lt_iff hε]
  intro i
  by_cases hi : d ≤ i.val
  · exact (hx.2 ⟨i,hi⟩).trans (hr _).2
  let j : Fin d := ⟨i.val,lt_of_not_ge hi⟩
  have hj := (show base b x ∈ polydisc 0 s from hx.1) j
  rw [Pi.zero_apply,sub_zero] at hj
  exact hj.trans (hs j)

theorem specialFibers_conditional : Expected.primeIdeal → Expected.specialFibers := by
  intro hp n d P b a c k G g hG he r s hr ha
  let π := proj b
  let B := polydisc 0 s
  let U := π ⁻¹' B ∩ tube b r
  let X := U ∩ locus g
  let δ := rep (projectionDelta a.Q)
  have ho : IsOpen U := openProduct b r s
  have hB : (0 : Cn d) ∈ B := fun j => by simpa using s.property j
  have hu : (0 : Cn n) ∈ U :=
    ⟨show π 0 ∈ B by rw [map_zero]; exact hB, fun i => by simpa using hr i⟩
  obtain ⟨hg,hd,_,_,_,hproper,_,_,hs⟩ := ha
  obtain ⟨T,hT,hdiff⟩ := enumerate π δ X B (fun z hz h => (hs z hz h).2) a.positive
  obtain ⟨ρ,hρ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((openBase s).mem_nhds hB)
  let K := X ∩ π ⁻¹' closedBall 0 ρ
  have hk : IsCompact K := hproper _ hsub (isCompact_closedBall _ _)
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp
    ((ho.inter (isOpen_ball.preimage π.continuous)).mem_nhds
      (show (0 : Cn n) ∈ U ∩ π ⁻¹' ball 0 ρ from
        ⟨hu,show π 0 ∈ ball 0 ρ by rw [map_zero]; exact mem_ball_self hρ⟩))
  have hU : ball (0 : Cn n) R ⊆ U := fun _ h => (hball h).1
  have hh : HolomorphicOn (δ ∘ π) (ball 0 R) :=
    (holomorphicIff isOpen_ball).mpr ((powerDifferentiable hd).comp
      π.differentiable.differentiableOn (fun _ h => (hU h).1))
  have ep : (b.pull (projectionDelta a.Q)).val =
      (δ ∘ π : Germ (𝓝 (0 : Cn n)) ℂ) :=
    b.pull_eq _ δ (projectionDelta a.Q).property.choose_spec.2.symm
  have hn : b.pull (projectionDelta a.Q) ∉ P := by
    intro h
    exact a.nonzero (b.injective (by
      rw [map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h))
  have hne : ¬ (δ ∘ π) =ᶠ[𝓝 0] fun _ => 0 := by
    intro h
    have h0 : b.pull (projectionDelta a.Q) = 0 :=
      Subtype.ext (ep.trans (Germ.coe_eq.mpr h))
    exact hn (h0.symm ▸ P.zero_mem)
  have ht (x) (hx : x ∈ ball (0 : Cn n) R) (h : δ (π x) ≠ 0) (j) :
      T (π x) j ∈ K ∧ T (π x) j ∈ locus g ∧ π (T (π x) j) = π x := by
    have hm : T (π x) j ∈ X ∩ π ⁻¹' {π x} := by
      rw [← hT _ (hU hx).1 h]
      exact mem_range_self j
    have e : π (T (π x) j) = π x := hm.2
    exact ⟨⟨hm.1,show π (T (π x) j) ∈ closedBall 0 ρ by
      rw [e]; exact ball_subset_closedBall (hball hx).2⟩,hm.1.2,e⟩
  have hg' (i) : HolomorphicOn (g i) (ball 0 R) :=
    (holomorphicIff isOpen_ball).mpr ((powerDifferentiable (hg i)).mono hU)
  obtain ⟨hden,hm⟩ := extendProducts π δ T (locus g) K hk hR hh hne (by
    intro x hx h
    refine ⟨fun j => (ht x hx h j).1,fun hX => ?_,hdiff x (hU hx).1 h⟩
    rw [hT _ (hU hx).1 h]
    exact ⟨⟨hU hx,hX⟩,rfl⟩)
    (fun F => cancel b hp G g hG he isOpen_ball (mem_ball_self hR) hg' _ hn _ F ep)
  obtain ⟨ε,hε,hsmall⟩ := shrink b (inter_mem (ball_mem_nhds _ hR) hm)
  refine ⟨ε,hε,?_⟩
  intro r' s' hr' hs'
  have h := hsmall r' s' hr' hs'
  have H := conclude π δ T (locus g) K (ball 0 R) hk ht hden _
    (openProduct b r' s') (fun _ hx => (h hx).1) (fun _ hx => (h hx).2)
  exact ⟨H.1,fun z _ => H.2 z⟩

end FourVolumes.AN05.Sheets

theorem _root_.«FourVolumes».«AN05».«Sheets».«specialFibers» : _root_.«FourVolumes».«AN05».«Expected».«specialFibers» :=
  @_root_.«FourVolumes».«AN05».«Sheets».«specialFibers_conditional» (@_root_.«FourVolumes».«AN05».«Sheets».«primeIdeal»)
