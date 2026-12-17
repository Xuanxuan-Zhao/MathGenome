import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.GroupDescent
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.KernelRecovery
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec
open ComplexShiftLimits.ConditionOnKernel.Specs (pathProduct)

namespace ArithmeticShiftLaws.GroupDescent

open GroupDescentSpecs PrefixProductSpecs
open private conditionalLaw_map measurable_infiniteProduct from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private measurable_pairPaths stationary_map preserving_probMap probMap_comp from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy
open private measurableMap massVector testCountable measurable_massVector injective_massVector ae_of_map mapProduct
  restrictMeasurable prefixMeasurable measurableObservedKernel projectObservedKernel
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrefixProduct

set_option linter.style.haveILetI false

private theorem measurableSet_independent {Ω E G : Type*} {F : G → Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [Countable G]
    [∀ g, MeasurableSpace (F g)] [∀ g, MeasurableSpace.CountablyGenerated (F g)]
    {L : Ω → ProbabilityMeasure E} (hL : Measurable L)
    {b : (g : G) → E → F g} (hb : ∀ g, Measurable (b g)) :
    MeasurableSet {x | iIndepFun b (L x : Measure E)} := by
  let C (g : G) := (fun s : Set (F g) => (fun a : (g : G) → F g => a g) ⁻¹' s) ''
    MeasurableSpace.countableGeneratingSet (F g)
  letI : MeasurableSpace.CountablyGenerated ((g : G) → F g) := ⟨⟨⋃ g, C g,
    countable_iUnion (fun g => (MeasurableSpace.countable_countableGeneratingSet (α := F g)).image _),
    by
      rw [← MeasurableSpace.iSup_generateFrom]
      change (⨆ g, (inferInstance : MeasurableSpace (F g)).comap (fun a : (g : G) → F g => a g)) = _
      congr 1
      funext g
      dsimp only [C]
      rw [← MeasurableSpace.comap_generateFrom,
        MeasurableSpace.generateFrom_countableGeneratingSet]⟩⟩
  letI := (testCountable ((g : G) → F g)).to_subtype
  let f (x : Ω) := (L x).map (fun a g => b g a)
  let q (x : Ω) : ProbabilityMeasure ((g : G) → F g) :=
    ⟨Measure.infinitePi (fun g => ((L x).map (b g) : Measure (F g))), inferInstance⟩
  have hf : Measurable f := (measurableMap (measurable_pi_iff.mpr hb)).comp hL
  have hq : Measurable q :=
    measurable_infiniteProduct (fun g => (measurableMap (hb g)).comp hL)
  convert measurableSet_eq_fun (measurable_massVector.comp hf)
    (measurable_massVector.comp hq) using 1
  ext x
  change iIndepFun b (L x : Measure E) ↔ massVector (f x) = massVector (q x)
  rw [injective_massVector.eq_iff, iIndepFun_iff_map_fun_eq_infinitePi_map hb]
  change ((f x : Measure ((g : G) → F g)) = (q x : Measure ((g : G) → F g))) ↔ f x = q x
  exact ProbabilityMeasure.toMeasure_injective.eq_iff

private theorem independent_map_iff {E D G : Type*} {F : G → Type*}
    [MeasurableSpace E] [MeasurableSpace D] [∀ g, MeasurableSpace (F g)]
    (p : ProbabilityMeasure E) {f : E → D} (hf : Measurable f)
    {b : (g : G) → D → F g} (hb : ∀ g, Measurable (b g)) :
    iIndepFun b (p.map f : Measure D) ↔
      iIndepFun (fun g => b g ∘ f) (p : Measure E) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hb,
    iIndepFun_iff_map_fun_eq_infinitePi_map (fun g => (hb g).comp hf)]
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map, hf,
    measurable_pi_iff.mpr hb, hb]
  rfl

set_option maxHeartbeats 950000 in
private theorem groupProduct_of_site {E G : Type*} {F : G → Type*}
    [MeasurableSpace E] [∀ g, MeasurableSpace (F g)]
    (ν : ProcessLaw E) (b : (g : G) → E → F g) (hb : ∀ g, Measurable (b g))
    {k : Path E → Path (ProbabilityMeasure E)}
    (hk : KernelRecoverySpecs.RecoveredKernel ν k)
    (hi : ∀ᵐ x ∂(ν : Measure (Path E)), ∀ j, iIndepFun b (k x j : Measure E)) :
    GroupProduct ν b k := by
  have hg : ∀ p : ℤ × G, Measurable (fun a : Path E => groups b a p) :=
    fun p => (hb p.2).comp (measurable_pi_apply p.1)
  refine ⟨conditionalLaw_map hk.2.2.2.2 (measurable_pi_iff.mpr hg), ?_⟩
  filter_upwards [hi] with x hx
  let m (j : ℤ) := (k x j : Measure E)
  letI (j : ℤ) : IsProbabilityMeasure (m j) := inferInstanceAs (IsProbabilityMeasure (k x j : Measure E))
  have hsite : iIndepFun (fun j (a : Path E) => a j) (Measure.infinitePi m) :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hgroup (j : ℤ) : iIndepFun (fun g (a : Path E) => b g (a j)) (Measure.infinitePi m) := by
    have heval : ((pathProduct k x).map (fun a : Path E => a j) : Measure E) = m j :=
      Measure.infinitePi_map_eval m j
    exact (independent_map_iff (pathProduct k x) (measurable_pi_apply j) hb).mp
      (by rw [heval]; exact hx j)
  have h := iIndepFun_uncurry' (X := fun j g (a : Path E) => b g (a j))
    (fun j g => (hb g).comp (measurable_pi_apply j)) (by exact hsite.comp _ (fun _ => measurable_pi_iff.mpr hb))
    hgroup
  rw [ProbabilityMeasure.toMeasure_map]
  change (Measure.infinitePi m).map (groups b) = _
  rw [h.map_fun_eq_infinitePi_map hg]
  congr 1
  funext p
  rw [ProbabilityMeasure.toMeasure_map]
  change (Measure.infinitePi m).map (b p.2 ∘ fun a => a p.1) = (m p.1).map (b p.2)
  rw [← Measure.map_map (hb p.2) (measurable_pi_apply p.1), Measure.infinitePi_map_eval]

theorem descent : Descent := by
  intro Ω A E G F _ _ _ _ _ _ _ _ p B X b K hB hX hb hs hz hp hi
  obtain ⟨k, hk, he, _, _, _, _, _, _⟩ :=
    KernelRecovery.realizedRecovery p B X hB hX hs hz K hp
  refine ⟨k, hk, he, groupProduct_of_site _ b hb hk ?_⟩
  refine ae_all_iff.mpr fun j => ae_of_map (preserving_probMap p hX)
    (measurableSet_independent (hk.2.1.eval (a := j)) hb) ?_
  filter_upwards [hi, he] with x hx heq
  rw [← show K x j = k (X x) j from congrFun heq j]
  exact hx j

theorem sitewiseDescent : SitewiseDescent := by
  intro Ω A G H D F _ _ _ _ _ _ _ _ p B X f hf c hc hB hX hs hz K hp hi
  let b (a : (g : G) → D g) (h : H) := c h (a (f h))
  let Y (x : Ω) (j : ℤ) := b (X x j)
  let L (x : Ω) (j : ℤ) := (K x j).map b
  have hb : Measurable b := measurable_pi_iff.mpr fun h => (hc h).comp (measurable_pi_apply (f h))
  have hY : Measurable Y := measurable_pi_iff.mpr fun j => hb.comp (hX.eval (a := j))
  let T (x : Path (A × ((g : G) → D g))) (j : ℤ) := ((x j).1, b (x j).2)
  have hT : Measurable T := measurable_pi_iff.mpr fun j =>
    (measurable_fst.prodMk (hb.comp measurable_snd)).comp (measurable_pi_apply j)
  have hs' : Stationary (p.map (fun x => pairPaths (B x) (Y x))) := by
    rw [← show (p.map (fun x => pairPaths (B x) (X x))).map T =
      p.map (fun x => pairPaths (B x) (Y x)) from
      probMap_comp p (measurable_pairPaths hB hX) hT]
    exact stationary_map hs hT (Eventually.of_forall fun _ => rfl)
  obtain ⟨k, hk, he, hgroup⟩ :=
    descent p B Y (fun h a => a h) L hB hY measurable_pi_apply hs' hz (mapProduct hb hp) (by
      filter_upwards [hi] with x hx j
      apply (independent_map_iff (K x j) hb measurable_pi_apply).mpr
      exact ((hx j).precomp hf).comp c hc)
  exact ⟨k, hk, he.mono fun x hx j => (congrFun hx j).symm, hgroup⟩

private theorem independent_iSup_nat {E G : Type*} [mE : MeasurableSpace E]
    (p : Measure E) (m : ℕ → G → MeasurableSpace E)
    (hle : ∀ n g, m n g ≤ mE) (hm : ∀ g, Monotone (fun n => m n g))
    (hi : ∀ n, iIndep (m n) p) : iIndep (fun g => ⨆ n, m n g) p := by
  classical
  let C (g : G) := {s : Set E | ∃ n, MeasurableSet[m n g] s}
  refine iIndepSets.iIndep (fun g => iSup_le fun n => hle n g) C ?_ ?_ ?_
  · intro g s hs t ht _
    obtain ⟨n, hn⟩ := hs
    obtain ⟨l, hl⟩ := ht
    exact ⟨max n l, (hm g (le_max_left n l) s hn).inter (hm g (le_max_right n l) t hl)⟩
  · intro g
    rw [← MeasurableSpace.generateFrom_iUnion_measurableSet]
    congr 1
    ext s
    exact Set.mem_iUnion
  · rw [iIndepSets_iff]
    intro S f hf
    let N (g : G) : ℕ := if hg : g ∈ S then (hf g hg).choose else 0
    apply (hi (S.sup N)).meas_biInter
    intro g hg
    have h : MeasurableSet[m (N g) g] (f g) := by
      rw [show N g = (hf g hg).choose by exact dite_eq_left hg]
      exact (hf g hg).choose_spec
    exact hm g (Finset.le_sup hg) _ h

private theorem measurable_groupProjection {I G : Type*} {D : I → Type*}
    [∀ i, MeasurableSpace (D i)] (label : I → G) (g : G) :
    Measurable (groupProjection (D := D) label g) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (i : I)

private theorem independent_of_prefixes {G : Type*} {D : ℕ → Type*}
    [∀ i, MeasurableSpace (D i)] (label : ℕ → G) (p : ProbabilityMeasure ((i : ℕ) → D i))
    (hi : ∀ n : ℕ, iIndepFun
      (groupProjection (D := fun i : Fin n => D i) (fun i => label i))
      (p.map (restrictLetter n) : Measure (Prefix D n))) :
    iIndepFun (groupProjection label) (p : Measure ((i : ℕ) → D i)) := by
  let b (n : ℕ) (g : G) := groupProjection (D := fun i : Fin n => D i)
    (fun i => label i) g ∘ restrictLetter n
  let m (n : ℕ) (g : G) := MeasurableSpace.comap (b n g) inferInstance
  have hbm (n : ℕ) (g : G) : Measurable (b n g) :=
    (measurable_groupProjection _ g).comp (restrictMeasurable n)
  have hmono (g : G) : Monotone (fun n => m n g) := by
    intro n l h
    let t (a : (i : {i : Fin l // label i = g}) → D i)
        (i : {i : Fin n // label i = g}) := a ⟨Fin.castLE h i.1, i.2⟩
    exact MeasurableSpace.comap_le_comap_of_eq_comp t
      (measurable_pi_iff.mpr fun i => measurable_pi_apply (⟨Fin.castLE h i.1, i.2⟩ : {i : Fin l // label i = g})) rfl
  have hfull (g : G) :
      MeasurableSpace.comap (groupProjection (D := D) label g) inferInstance = ⨆ n, m n g := by
    apply le_antisymm
    · simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
        MeasurableSpace.comap_comp]
      apply iSup_le
      intro i
      let n := i.1 + 1
      let j : {j : Fin n // label j = g} := ⟨⟨i.1, Nat.lt_succ_self _⟩, i.2⟩
      exact le_iSup_of_le n (MeasurableSpace.comap_le_comap_of_eq_comp
        (fun a => a j) (measurable_pi_apply j) rfl)
    · apply iSup_le
      intro n
      let t (a : (i : {i : ℕ // label i = g}) → D i)
          (i : {i : Fin n // label i = g}) := a ⟨i.1, i.2⟩
      exact MeasurableSpace.comap_le_comap_of_eq_comp t
        (measurable_pi_iff.mpr fun i => measurable_pi_apply (⟨i.1, i.2⟩ : {i : ℕ // label i = g})) rfl
  rw [iIndepFun_iff_iIndep]
  simp_rw [hfull]
  apply independent_iSup_nat _ m (fun n g => (hbm n g).comap_le) hmono
  intro n
  exact (iIndepFun_iff_iIndep _ _ _).mp ((independent_map_iff p (restrictMeasurable n)
    (measurable_groupProjection (fun i : Fin n => label i))).mp (hi n))

theorem countableDescent.{du,da,dg} : CountableDescent.{du,da,dg} := by
  intro D G _ _ _ label ν hs h
  have hp (n : ℕ) :
      ConditionalLawSpec.hasConditionalProductValue.{du,da} (ν.map (prefixPath n)) := by
    obtain ⟨A, mA, hA, μ, L, hm, hj, _⟩ := h n
    exact ⟨A, mA, hA, μ, L, hm, hj⟩
  have hv := KernelRecovery.countableVector ν hs hp
  obtain ⟨k, hk, _⟩ := KernelRecovery.recovery.{du,du,da} ν hv
  refine ⟨k, hk, groupProduct_of_site _ _ (measurable_groupProjection label) hk ?_⟩
  obtain ⟨A, mA, hA, μ, L, hm, hj⟩ := hv
  letI := mA
  letI := hA
  subst ν
  let ν := secondProcessMarginal μ
  let Q : Measure (Path ((i : ℕ) → D i)) := ν
  have hstage (n : ℕ) : ∀ᵐ x ∂Q, ∀ j, iIndepFun
      (groupProjection (D := fun i : Fin n => D i) (fun i => label i))
      ((k x j).map (restrictLetter n) : Measure (Prefix D n)) := by
    let b := groupProjection (D := fun i : Fin n => D i) (fun i => label i)
    have hb : ∀ g, Measurable (b g) := measurable_groupProjection _
    obtain ⟨l, hl, hrec⟩ := KernelRecovery.recovery.{du,da,da} (ν.map (prefixPath n)) (hp n)
    obtain ⟨A', mA', hA', μ', L', hm', hj', hi'⟩ := h n
    letI := mA'
    letI := hA'
    let X' (x : Path (A' × Prefix D n)) (j : ℤ) := (x j).2
    have hX' : Measurable X' := measurable_pi_iff.mpr fun j =>
      measurable_snd.comp (measurable_pi_apply j)
    have hmp' : MeasurePreserving X' (μ' : Measure _) (ν.map (prefixPath n) : Measure _) :=
      ⟨hX', congrArg ProbabilityMeasure.toMeasure hm'⟩
    have hshort : ∀ᵐ y ∂(ν.map (prefixPath n) : Measure _), ∀ j,
        iIndepFun b (l y j : Measure (Prefix D n)) := by
      refine ae_all_iff.mpr fun j => ae_of_map hmp'
        (measurableSet_independent (hl.2.1.eval (a := j)) hb) ?_
      have he' := hrec μ' L' hm' hj'
      filter_upwards [hi', he'] with y hy he
      rw [← show L' y j = l (X' y) j from congrFun he j]
      exact hy j
    have hproj := projectObservedKernel μ L hj (restrictMeasurable n) k l hk.1 hl.1
    have hshort' := (preserving_probMap ν (prefixMeasurable n)).quasiMeasurePreserving.ae hshort
    filter_upwards [hshort', hproj] with x hx he j
    rw [← show l (prefixPath n x) j = (k x j).map (restrictLetter n) from congrFun he j]
    exact hx j
  filter_upwards [ae_all_iff.mpr hstage] with x hx j
  exact independent_of_prefixes label (k x j) (fun n => hx n j)

end ArithmeticShiftLaws.GroupDescent
