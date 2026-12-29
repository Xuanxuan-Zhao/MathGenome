import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D04_COMPARISON
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D04_MAX

noncomputable section
open TopologicalSpace MeasureTheory Filter
open scoped Topology ENNReal
namespace FourVolumes.AN05.D04_COMPARISON
open BedfordTaylor BedfordTaylor.MaxLocal Recursive CoefficientMass StrongCone FormCalculus
open private regularize localBound combo from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D04_MONOTONE

variable {n : ℕ} {Ω V : Opens (Cn n)} {u v : Cn n → ℝ}
  {μ ν : Measure (Cn n)} {S R : Current Ω}

lemma shiftBound (hv : BoundedPSH Ω v) (c : ℝ) :
    BoundedPSH Ω (fun z => v z - c) := by
  have hc : BoundedPSH Ω (fun _ => -c) := by
    refine ⟨(smoothLevi Ω.isOpen contDiffOn_const).mpr ?_, fun _ _ _ => ⟨|-c|, fun _ _ => le_rfl⟩⟩
    intro z _ w
    simp [leviForm,partialZ,partialZBar,partialX,partialY,lineDeriv]
  simpa only [one_mul,sub_eq_add_neg] using combo hv hc zero_le_one zero_le_one

lemma shiftProduct (hn : 1 ≤ n) (hv : BoundedPSH Ω v) (c : ℝ) {k : ℕ} (hk : k ≤ n)
    (hs : RecursiveProduct (seed Ω) (List.replicate k v) S)
    (hr : RecursiveProduct (seed Ω) (List.replicate k (fun z => v z - c)) R) : S = R := by
  induction k generalizing S R with
  | zero => exact (show S = seed Ω from hs).trans (show R = seed Ω from hr).symm
  | succ k ih =>
    rw [List.replicate_succ,RecursiveProduct] at hs hr
    obtain ⟨A,M,hA,hm,hd⟩ := hs
    obtain ⟨B,N,hB,hn',he⟩ := hr
    obtain rfl := ih (by omega) hA hB
    have hc := ((recursiveExists hn (positive Ω) (closed Ω) (List.replicate k v)
      (by simp;omega) (by intro f hf; obtain ⟨-,rfl⟩ := List.mem_replicate.mp hf; exact hv)).2 A hA).2
    apply ContinuousLinearMap.ext
    intro φ
    rw [hd,he]
    let ψ := dd φ
    obtain ⟨g,hg,-⟩ := approx (compactSupport ψ) (supportSub ψ) hv
    obtain ⟨C,hC⟩ := hg.2.1
    have ha : ApproxOn (testSupport ψ) (fun z => v z - c) (fun i z => g i z - c) :=
      ⟨fun i => (hg.1 i).sub contDiff_const, ⟨C + |c|,fun i z hz =>
        (abs_sub _ _).trans (add_le_add_left (hC i z hz) _)⟩,
        fun z hz => (hg.2.2 z hz).sub_const c⟩
    refine tendsto_nhds_unique ((hm.2 ψ g hg).congr ?_) (hn'.2 ψ _ ha)
    intro i
    have eq : scaleTest (fun z => g i z - c) (ha.1 i) ψ =
        scaleTest (g i) (hg.1 i) ψ - (c : ℂ) • ψ := by
      funext I J
      apply TestFunction.ext
      intro z
      change _ = scaleTest _ _ ψ I J z - (c : ℂ) * ψ I J z
      simp [scale_apply,sub_mul]
    rw [eq,map_sub,map_smul,show A ψ = 0 by unfold ψ dd; rw [splitD]; exact hc (testDc φ),smul_zero,sub_zero]


lemma telescope (hn : 1 ≤ n) (hu : BoundedPSH Ω u) (hv : BoundedPSH Ω v)
    (φ : TestForm Ω) (he : ∀ z, u z = v z ∨ testAt (dd φ) z = 0)
    (k : ℕ) (xs : List (Cn n → ℝ)) (hk : k + xs.length ≤ n)
    (hx : ∀ x ∈ xs, BoundedPSH Ω x)
    (hs : RecursiveProduct (seed Ω) (List.replicate k u ++ xs) S)
    (hr : RecursiveProduct (seed Ω) (List.replicate k v ++ xs) R) : S φ = R φ := by
  have good (f) (hf : BoundedPSH Ω f) (j : ℕ) :
      ∀ x ∈ List.replicate j f ++ xs, BoundedPSH Ω x := by
    intro x h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨-,rfl⟩ := List.mem_replicate.mp h
      exact hf
    exact hx x h
  induction k generalizing xs S R with
  | zero =>
    exact congrArg (fun A : Current Ω => A φ)
      ((recursiveExists hn (positive Ω) (closed Ω) _ (by simp;omega) (good u hu 0)).1.unique hs hr)
  | succ k ih =>
    let ys := List.replicate k u ++ xs
    have hy := good u hu k
    have len : ys.length = k + xs.length := by simp [ys]
    have hb := List.forall_mem_cons.mpr (And.intro hv hy)
    obtain ⟨Q,hq,-⟩ := (recursiveExists hn (positive Ω) (closed Ω) (v :: ys)
      (by rw [List.length_cons];omega) hb).1
    have eq : S φ = Q φ := by
      rw [List.replicate_succ,List.cons_append,RecursiveProduct] at hs
      have hq' := hq
      rw [RecursiveProduct] at hq'
      obtain ⟨A,M,ha,hm,hd⟩ := hs
      obtain ⟨B,N,hb',hn',hd'⟩ := hq'
      have hx' := recursiveExists hn (positive Ω) (closed Ω) ys (by omega) hy
      obtain rfl := hx'.1.unique ha hb'
      rw [hd,hd']
      have d := CollarIntegral.diffEval (hx'.2 A ha).1 hu hv hm hn' (dd φ) 0 he
      rw [map_zero,map_zero,sub_zero] at d
      exact sub_eq_zero.mp d
    have perm : (v :: ys).Perm (List.replicate k u ++ v :: xs) :=
      (List.perm_middle).symm
    obtain ⟨P,hp,-⟩ := (recursiveExists hn (positive Ω) (closed Ω)
      (List.replicate k u ++ v :: xs) (by simp;omega)
      (fun x h => hb x (perm.mem_iff.mpr h))).1
    have e := (productSymmetry hn (positive Ω) (closed Ω) _ _
      (by simp;omega) hb perm Q P hq hp).1
    rw [eq,e]
    apply ih (v :: xs) (by simp;omega) (List.forall_mem_cons.mpr ⟨hv,hx⟩) hp _
    swap
    · rw [List.replicate_add,List.append_assoc] at hr
      exact hr
    · intro f hf j x h
      rcases List.mem_append.mp h with h|h
      · obtain ⟨-,rfl⟩ := List.mem_replicate.mp h
        exact hf
      exact List.forall_mem_cons.mpr ⟨hv,hx⟩ x h

lemma seedLimit (hn : 1 ≤ n) (h : V ≤ Ω) {a b : PotentialSequence n}
    (ha : DecreasingPSH V a) (hb : DecreasingPSH V b)
    (hu : BoundedPSH Ω a.2) (hv : BoundedPSH Ω b.2)
    (hm : ProductTrace Ω a.2 μ) {τ : ℕ → Measure (Cn n)}
    (ht : ∀ k, ProductTrace V (a.1 k) (τ k)) (χ : SmoothTest V ℝ) :
    Tendsto (fun k => mass (τ k) χ (b.1 k)) atTop (𝓝 (mass μ χ b.2)) := by
  obtain ⟨A,W,L,N,hA,hL,hW,hN,-,hl⟩ :=
    weightedConvergence hn (positive V) (closed V) b (List.replicate n a)
      (by simp) hb (by intro x hx; obtain ⟨-,rfl⟩ := List.mem_replicate.mp hx; exact ha)
  simp only [List.map_replicate] at hA hL
  obtain ⟨Q,hq,htq⟩ := hm
  have hp := (recursiveExists hn (positive Ω) (closed Ω) (List.replicate n a.2)
    (by simp) (by intro x hx; obtain ⟨-,rfl⟩ := List.mem_replicate.mp hx; exact hu)).2 Q hq
  obtain ⟨M,hm⟩ := potential hp.1 hv
  have eq : RestrictsCurrent Q L := by
    intro φ ψ e
    symm
    simpa only [one_mul] using recCompare (c := 1)
      (fun φ ψ g => by rw [one_mul]; exact seedEq φ ψ g) ha.2.1 (Set.eqOn_refl _ _) hq hL ψ φ e
  let test := fun {U : Opens (Cn n)} (f : SmoothTest U ℝ) =>
    constantTest (wedgePower (beta n) (n-n)) (liftReal f)
  have e := potLocal hb.2.1 (Set.eqOn_refl _ _) eq hm hN (test χ) (test (D04.extend h χ))
    (fun _ => rfl)
  have eval {U : Opens (Cn n)} {T P : Current U} {ρ : Measure (Cn n)} {f : Cn n → ℝ}
      (g : SmoothTest U ℝ) (ht : IsTraceMeasure n T ρ) (hf : BoundedPSH U f)
      (hw : PotentialProduct f T P) : (P (test g)).re = mass ρ g f := by
    change (traceAction n P (liftReal g)).re = _
    rw [CollarIntegral.traceMul ht hf hw]
    unfold mass
    exact congrArg Complex.re (show (∫ z, (f z : ℂ) * liftReal g z ∂ρ) =
      ↑(∫ z, g z * f z ∂ρ) by rw [← integral_complex_ofReal]; simp [liftReal,mul_comm])
  have l := Complex.continuous_re.continuousAt.tendsto.comp (hl (test χ))
  change Tendsto (fun k => (W k (test χ)).re) atTop (𝓝 (N (test χ)).re) at l
  rw [e,eval _ htq hv hm] at l
  refine l.congr fun k => ?_
  obtain ⟨S,hs,htr⟩ := ht k
  obtain rfl := (data hn (term ha k)).1.unique hs (hA k)
  exact eval χ htr (term hb k) (hW k)

/-- Locality for the positive traces before conversion to the real frame. -/
lemma strictTrace (hn : 1 ≤ n) (hu : BoundedPSH Ω u) (hv : BoundedPSH Ω v)
    (hm : ProductTrace Ω (fun z => max (u z) (v z)) μ) (ht : ProductTrace Ω v ν) :
    μ.restrict {z | z ∈ Ω ∧ u z < v z} = ν.restrict {z | z ∈ Ω ∧ u z < v z} := by
  have hμ := traceRadon hm
  have hν := traceRadon ht
  rw [← cancelGap hμ hu hv,← cancelGap hν hu hv]
  suffices e : μ.withDensity (gap u v) = ν.withDensity (gap u v) by rw [e]
  have aux : (μ.withDensity (gap u v)).restrict Ω = (ν.withDensity (gap u v)).restrict Ω := by
    apply smoothExt (gapFinite hμ hu hv) (gapFinite hν hu hv)
    intro χ
    rw [gapEval hμ hu hv,gapEval hν hu hv]
    obtain ⟨K,hk,hi,hs⟩ := exists_compact_between χ.hasCompactSupport Ω.isOpen χ.tsupport_subset
    let U : Opens (Cn n) := ⟨interior K,isOpen_interior⟩
    have sub : closure (U : Set (Cn n)) ⊆ K := closure_minimal interior_subset hk.isClosed
    have hc := hk.of_isClosed_subset isClosed_closure sub
    have h : U ≤ Ω := Set.Subset.trans interior_subset hs
    let f : SmoothTest U ℝ := ⟨χ,χ.contDiff,χ.hasCompactSupport,hi⟩
    obtain ⟨x,hx,cx⟩ := regularize (V := U) hc (sub.trans hs) hu
    obtain ⟨y,hy,cy⟩ := regularize (V := U) hc (sub.trans hs) hv
    let w : PotentialSequence n :=
      (fun k z => max (x k z) (y k z),fun z => max (u z) (v z))
    have hd : DecreasingPSH U w := maxSeq hx hy
    have hw := maxBound hu hv
    choose σ hσ using fun k => (data hn (term hd k)).2
    choose τ hτ using fun k => (data hn (term hy k)).2
    have L := (seedLimit hn h hd hd hw hw hm hσ f).sub (seedLimit hn h hd hx hw hu hm hσ f)
    have H := (seedLimit hn h hy hd hv hw ht hτ f).sub (seedLimit hn h hy hx hv hu ht hτ f)
    exact tendsto_nhds_unique (L.congr (f₂ := fun k =>
      mass (τ k) f (w.1 k) - mass (τ k) f (x k)) (fun k =>
        smoothGap hn (cx k).1 (cy k).1 (cx k).2.continuousOn (cy k).2.continuousOn
          (hσ k) (hτ k) f)) H
  rwa [restrict_withDensity Ω.isOpen.measurableSet,restrict_withDensity Ω.isOpen.measurableSet,
    hμ.1,hν.1] at aux

lemma testInt (hm : RadonOn Ω μ) (χ : SmoothTest Ω ℝ) : Integrable χ μ :=
  (testIntegrable hm (liftReal χ)).re

lemma convertTrace (hu : IsMongeAmpere Ω u μ) (ht : ProductTrace Ω u ν) :
    μ = ENNReal.ofReal (MaxLocal.coeff n).re • ν := by
  have hm := radon hu
  have hv := traceRadon ht
  obtain ⟨Q,hq,htr⟩ := ht
  have rel (χ : SmoothTest Ω ℝ) :
      (∫ z, χ z ∂μ) = (MaxLocal.coeff n).re * ∫ z, χ z ∂ν := by
    have eq := scaledTrace le_rfl hu hq (liftReal χ)
    rw [htr.2] at eq
    change _ * (∫ z, (χ z : ℂ) ∂ν) = ∫ z, (χ z : ℂ) ∂μ at eq
    rw [integral_complex_ofReal,integral_complex_ofReal] at eq
    simpa using congrArg Complex.re eq.symm
  have fin : FiniteInside Ω (ENNReal.ofReal (MaxLocal.coeff n).re • ν) := by
    intro K hk hs
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hv.2 K hk hs).1
  suffices eq : μ.restrict Ω = (ENNReal.ofReal (MaxLocal.coeff n).re • ν).restrict Ω by
    rwa [hm.1,Measure.restrict_smul,hv.1] at eq
  apply smoothExt (fun K hk hs => (hm.2 K hk hs).1) fin
  intro χ
  rw [integral_smul_measure,smul_eq_mul]
  rcases le_total 0 (MaxLocal.coeff n).re with h|h
  · rw [ENNReal.toReal_ofReal h,rel]
  rw [ENNReal.ofReal_of_nonpos h,ENNReal.toReal_zero,zero_mul]
  obtain ⟨f,hf,he⟩ := PositiveMeasure.cutoff χ.hasCompactSupport χ.tsupport_subset
  have hz : (∫ z, f z ∂μ) = 0 :=
    le_antisymm ((rel f).le.trans (mul_nonpos_of_nonpos_of_nonneg h
      (integral_nonneg fun z => (hf z).1))) (integral_nonneg fun z => (hf z).1)
  have ha := (integral_eq_zero_iff_of_nonneg (fun z => (hf z).1) (testInt hm f)).mp hz
  apply integral_eq_zero_of_ae
  filter_upwards [ha] with z hz'
  by_contra e
  exact one_ne_zero ((he z (subset_tsupport χ e)).symm.trans hz')

lemma collarMass (hn : 1 ≤ n) (hu : BoundedPSH Ω u) (hv : BoundedPSH Ω v)
    (hm : ProductTrace Ω u μ) (ht : ProductTrace Ω (fun z => max (u z) (v z)) ν)
    (E : Set (Cn n)) (hE : E = {z | z ∈ Ω ∧ u z ≤ v z})
    (hk : IsCompact (closure E)) (hs : closure E ⊆ Ω) : ν E = μ E := by
  let D := {z | z ∈ Ω ∧ v z < u z}
  have hd : MeasurableSet D := by
    have aux {w : Cn n → ℝ} (hw : BoundedPSH Ω w) :
        Measurable (fun z : (Ω : Set (Cn n)) => w z) :=
      Complex.continuous_re.measurable.comp (borel hw).1
    have h := (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).measurableSet_image'
      (measurableSet_lt (aux hv) (aux hu))
    convert h using 1
    ext z
    simp [D,and_comm]
  have hme : MeasurableSet E := by
    rw [show E = (Ω : Set (Cn n)) \ D by ext z; simp [hE,D]; tauto]
    exact Ω.isOpen.measurableSet.diff hd
  have hμ := traceRadon hm
  have hν := traceRadon ht
  have off : ν.restrict Eᶜ = μ.restrict Eᶜ := by
    have eq : Eᶜ ∩ (Ω : Set (Cn n)) = D := by ext z; simp [hE,D]; tauto
    rw [← hν.1,← hμ.1,Measure.restrict_restrict hme.compl,Measure.restrict_restrict hme.compl,eq]
    exact strictTrace hn hv hu (by simpa only [max_comm] using ht) hm
  obtain ⟨χ,hχ,-⟩ := CollarIntegral.cutoffs Ω.isOpen (Set.Subset.refl _) hk hs
  let f := χ 0
  let θ := wedgePower (beta n) (n-n)
  let φ := constantTest θ (liftReal f)
  have loc (z) : u z = max (u z) (v z) ∨ testAt (dd φ) z = 0 := by
    by_cases hz : z ∈ Ω ∧ v z < u z
    · exact Or.inl (max_eq_left hz.2.le).symm
    right
    have flat : ∃ c, ∀ᶠ y in 𝓝 z, testAt φ y = c := by
      by_cases h : z ∈ Ω
      · refine ⟨θ,?_⟩
        have he : z ∈ E := by rw [hE]; exact ⟨h,le_of_not_gt fun l => hz ⟨h,l⟩⟩
        filter_upwards [(hχ 0).2.2 z (subset_closure he)] with y hy
        funext I J
        change θ I J * (χ 0 y : ℂ) = _
        simp [hy]
      refine ⟨0,?_⟩
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds
        (show z ∉ tsupport f from fun g => h (f.tsupport_subset g))] with y hy
      funext I J
      change θ I J * (f y : ℂ) = 0
      simp [image_eq_zero_of_notMem_tsupport hy]
    obtain ⟨c,hc⟩ := flat
    change CollarIntegral.ev Ω z (dd φ) = 0
    rw [ddDC,(identities _).2.1,map_smul]
    exact (congrArg (fun x : Form n => Complex.I • x)
      (CollarIntegral.locallyConstant hc).2.2).trans (smul_zero _)
  have eq : (∫ z, f z ∂μ) = ∫ z, f z ∂ν := by
    obtain ⟨A,hA,tA⟩ := hm
    obtain ⟨B,hB,tB⟩ := ht
    have h := telescope hn hu (maxBound hu hv) φ loc n [] (by simp) (by simp)
      (S := A) (R := B) (by simpa using hA) (by simpa using hB)
    change traceAction n A (liftReal f) = traceAction n B (liftReal f) at h
    rw [tA.2,tB.2] at h
    change (∫ z, (f z : ℂ) ∂μ) = ∫ z, (f z : ℂ) ∂ν at h
    rwa [integral_complex_ofReal,integral_complex_ofReal,Complex.ofReal_inj] at h
  rw [← integral_add_compl hme (testInt hμ f),← integral_add_compl hme (testInt hν f),off] at eq
  have val (ρ : Measure (Cn n)) : (∫ z in E, f z ∂ρ) = (ρ E).toReal := by
    rw [setIntegral_congr_fun hme (g := fun _ => (1:ℝ))
      (fun z hz => ((hχ 0).2.2 z (subset_closure hz)).self_of_nhds)]
    simp [Measure.real]
  rw [val,val,add_left_inj] at eq
  exact (ENNReal.toReal_eq_toReal_iff'
    (lt_of_le_of_lt (measure_mono subset_closure) (hν.2 _ hk hs).1).ne
    (lt_of_le_of_lt (measure_mono subset_closure) (hμ.2 _ hk hs).1).ne).mp eq.symm

theorem boundedComparison : Expected.boundedComparison := by
  intro n Ω u v μ ν ho hu hv _ _ bd
  have hn := hu.1
  have a := hu.2.1
  have b := hv.2.1
  obtain ⟨ρ,hρ⟩ := (data hn a).2
  obtain ⟨τ,hτ⟩ := (data hn b).2
  rw [convertTrace hu hρ,convertTrace hv hτ,Measure.smul_apply,Measure.smul_apply]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  let A := {z | z ∈ Ω ∧ u z < v z}
  have step (c : ℝ) (hc : 0 < c) : τ {z | z ∈ Ω ∧ u z < v z - c} ≤ ρ A := by
    let E := {z | z ∈ Ω ∧ u z ≤ v z - c}
    have sub : E ⊆ (Ω : Set (Cn n)) := fun _ h => h.1
    have hk := (ho.subset sub).isCompact_closure
    have hs : closure E ⊆ Ω := by
      intro z hz
      by_contra he
      have hfr : z ∈ frontier (Ω : Set (Cn n)) :=
        ⟨closure_mono sub hz,fun h => he (interior_subset h)⟩
      have h := eventually_nhdsWithin_iff.mp (bd z hfr c hc)
      obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually h).exists
      exact (hy' hy.1).not_ge hy.2
    have hb := shiftBound b c
    have hτ' : ProductTrace Ω (fun z => v z - c) τ := by
      obtain ⟨S,hS,tS⟩ := hτ
      obtain ⟨R,hR,-⟩ := (data hn hb).1
      rw [shiftProduct hn b c le_rfl hS hR] at tS
      exact ⟨R,hR,tS⟩
    obtain ⟨σ,hσ⟩ := (data hn (maxBound a hb)).2
    have eq := strictTrace hn a hb hσ hτ'
    let D := {z | z ∈ Ω ∧ u z < v z - c}
    have hd : σ D = τ D := by
      rw [← Measure.restrict_apply_self σ D,← Measure.restrict_apply_self τ D,eq]
    rw [← hd]
    calc
      σ D ≤ σ E := measure_mono fun _ h => ⟨h.1,h.2.le⟩
      _ = ρ E := collarMass hn a hb hρ hσ E rfl hk hs
      _ ≤ ρ A := measure_mono fun _ h => ⟨h.1,h.2.trans_lt (sub_lt_self _ hc)⟩
  let B := fun k : ℕ => {z | z ∈ Ω ∧ u z < v z - 1 / ((k : ℝ) + 1)}
  have mono : Monotone B := by
    intro i j hij z hz
    exact ⟨hz.1,hz.2.trans_le (sub_le_sub_left
      (one_div_le_one_div_of_le (by positivity) (by gcongr)) _)⟩
  have union : A = ⋃ k, B k := by
    ext z
    constructor
    · rintro ⟨hz,hl⟩
      obtain ⟨k,hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (gt_mem_nhds (sub_pos.mpr hl))).exists
      exact Set.mem_iUnion.mpr ⟨k,hz,lt_sub_comm.mp hk⟩
    intro h
    obtain ⟨k,hz,hl⟩ := Set.mem_iUnion.mp h
    exact ⟨hz,hl.trans (sub_lt_self _ (by positivity))⟩
  change τ A ≤ ρ A
  rw [union,mono.measure_iUnion]
  exact iSup_le fun k => union ▸ step (1 / ((k : ℝ) + 1)) (by positivity)

end FourVolumes.AN05.D04_COMPARISON
