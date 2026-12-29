import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LocalMapping
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CoordinateAmplitude
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CoordinateSobolev
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.DistributionOrder
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C03_03
import Batteries.Tactic.OpenPrivate

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff
open P102.U4 (SmoothChart)
namespace JointExpansions.AN19.Change
open CompactSymbolTransform AmplitudeReduction LocalMapping
variable {n : ℕ} {U V : Opens (E n)}

theorem reduction : Expected.reduction := by
  intro n V m a K ha hK D hD hc
  obtain ⟨X,b,hX,hXV,hb,he,hcl⟩ := localization ha D hD hc
  refine ⟨X,b,hX,hXV,hb,he,(CompactSymbolTransform.reduction hX hX hb).2.2.1,
    expansion hX hX hb, fun h => AmplitudeReduction.classical hX hX hb (hcl h), ?_⟩
  intro u v hu hv
  apply localized_action hK hX hX hb
  intro x hx y hy
  exact (subset_of_mem_nhdsSet he) (show (x,y) ∈ D ×ˢ D from ⟨hv hx,hu hy⟩)

theorem transportLaw : Expected.transportLaw :=
  ⟨Coordinate.patches, Coordinate.scalarLaw, Coordinate.frameLaw, reduction⟩

open private scaled stretch from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.TemperedTransform
open P102.Specs.U3.TemperedFourier (Induces)

def cutTest (χ : TestSpace U) (φ : SchwartzTests n) : TestSpace U :=
  P102.U4.coefficientTestProduct ⟨φ,φ.smooth'.contDiffOn⟩ χ

lemma cutTest_apply (χ : TestSpace U) (φ : SchwartzTests n) (x : E n) :
    cutTest χ φ x = φ x * χ x := rfl

lemma localized (u : DistributionSpace U) (χ : TestSpace U) :
    ∃ T : Tempered n, (∀ φ, T φ = u (cutTest χ φ)) ∧
      Induces (fourierDual T) (localizedFourier u χ) := by
  obtain ⟨hc,_,_,_,he,hf⟩ := localizedZeroExtension u χ
  obtain ⟨T,_,ht,hi,_⟩ := JointAnalysis.AN11.compactFourierRepresentation
    (JointAnalysis.AN11.localize u χ) hc
  refine ⟨T, fun φ => (ht φ).trans (he _), ?_⟩
  rw [hf]
  simpa only [one_mul] using! scaled (v := fourierDual T) hi 1 (fun φ => by
    rw [one_mul, (TemperedTransform.scaling T φ (stretch φ) (fun _ => rfl)).1])

lemma locally {T : Tempered n} {f : E n → ℂ} (hf : Induces T f) :
    LocallyIntegrable f volume := by
  intro x
  obtain ⟨a,ha⟩ := ProperAction.compact_cutoff (U := ⊤) (isCompact_singleton (x := x))
    (Set.subset_univ _)
  let φ : SchwartzTests n := a.hasCompactSupport.toSchwartzMap a.contDiff
  refine ⟨{y | a y = 1}, ha x rfl, (hf φ).1.integrableOn.congr_fun ?_ ?_⟩
  · intro y hy
    change f y * a y = f y
    rw [show a y = 1 from hy,mul_one]
  · exact (isClosed_eq a.continuous continuous_const).measurableSet

lemma unique {T : Tempered n} {f g : E n → ℂ} (hf : Induces T f) (hg : Induces T g) :
    f =ᵐ[volume] g := by
  apply ae_eq_of_integral_contDiff_smul_eq (locally hf) (locally hg)
  intro b hb hc
  let φ : SchwartzTests n := (hc.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hb)
  have he := (hf φ).2.symm.trans (hg φ).2
  have e (x : E n) : φ x = (b x : ℂ) := rfl
  simpa only [Complex.real_smul, mul_comm, e] using! he

lemma norm_of_induces {s : ℝ} (u : SobolevSpace n s) {f : E n → ℂ}
    (hf : Induces (fourierDual u.val) f) :
    MemLp (sobolevWeight s f) 2 (euclideanVolume n) ∧ sobolevNorm u = sobolevFourierNorm s f := by
  have hg : isSobolevRepresentative s u.val (sobolevRepresentative u) :=
    Classical.choose_spec u.property
  have he : sobolevWeight s (sobolevRepresentative u) =ᵐ[euclideanVolume n] sobolevWeight s f := by
    filter_upwards [unique hg.2 hf] with x hx
    simp only [sobolevWeight,hx]
  refine ⟨hg.1.ae_eq he, ?_⟩
  unfold sobolevNorm sobolevFourierNorm lpNorm
  rw [eLpNorm_congr_ae he]

lemma localBound (F : SmoothChart U V) : LocalBound F := by
  intro χ
  obtain ⟨ψ,hψ⟩ := ProperAction.compact_cutoff (U := U)
    (χ.hasCompactSupport.image_of_continuousOn (F.smooth.continuousOn.mono χ.tsupport_subset))
    (Set.image_subset_iff.mpr (F.mapsTo.mono_left χ.tsupport_subset))
  refine ⟨ψ, fun s => ?_⟩
  obtain ⟨C,hC,h⟩ := (CoordinateSobolev.coordinates n U V F s).1 χ (fun _ => 1)
    contDiffOn_const
  refine ⟨C,hC,fun u v hp hu => ?_⟩
  obtain ⟨T,ht,hi⟩ := localized u ψ
  obtain ⟨R,hr,hj⟩ := localized v χ
  let w : SobolevSpace n s := ⟨T,localizedFourier u ψ,hu ψ,hi⟩
  obtain ⟨z,hz,he⟩ := h w
  have eq : z.val = R := by
    ext φ
    obtain ⟨b,hb,eb⟩ := he φ
    obtain ⟨a,ha,ea⟩ := hp (cutTest χ φ)
    change z.val φ = R φ
    rw [eb,hr,ea]
    change T b = u a
    rw [ht]
    apply congrArg u
    ext y
    rw [cutTest_apply,hb,one_mul,ha]
    have hfun : (fun t => χ t * φ t) = ⇑(cutTest χ φ) :=
      funext fun t => mul_comm _ _
    rw [hfun]
    by_cases hy : F.transportFunction (cutTest χ φ) y = 0
    · rw [hy,zero_mul]
    have hmem := F.tsupport_transport_subset (cutTest χ φ) (subset_tsupport _ hy)
    obtain ⟨x,hx,rfl⟩ := hmem
    have hx' : x ∈ tsupport χ :=
      (show tsupport (cutTest χ φ) ⊆ tsupport χ from tsupport_mul_subset_right) hx
    rw [(hψ _ ⟨x,hx',rfl⟩).self_of_nhds,mul_one]
  rw [← eq] at hj
  obtain ⟨hm,en⟩ := norm_of_induces z hj
  rw [en,(norm_of_induces w hi).2] at hz
  exact ⟨hm,hz⟩

/-- The distributional relation used in both localized estimates is total
and single-valued, by continuity of transport on test densities. -/
lemma pulls_unique (F : SmoothChart U V) (u : DistributionSpace U) :
    ∃! v, Pulls F u v := by
  refine ⟨u.comp F.testTransport,fun φ => ⟨F.transportTest φ,fun _ => rfl,rfl⟩,?_⟩
  intro v hv
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨ψ,hψ,e⟩ := hv φ
  rw [e]
  exact congrArg u (TestFunction.ext hψ : ψ = F.transportTest φ)

lemma Pulls.symm {F : SmoothChart U V} {u : DistributionSpace U} {v : DistributionSpace V}
    (h : Pulls F u v) : Pulls F.symm v u := by
  intro φ
  refine ⟨F.symm.transportTest φ, fun _ => rfl, ?_⟩
  obtain ⟨ψ,hψ,e⟩ := h (F.symm.transportTest φ)
  rw [e]
  apply congrArg u
  ext y
  rw [hψ]
  change φ y = F.transportFunction (F.symm.transportFunction φ) y
  rw [← F.transportFunction_comp]
  by_cases hy : y ∈ U
  · have he : (F.comp F.symm).invFun =ᶠ[𝓝 y] id := by
      filter_upwards [U.isOpen.mem_nhds hy] with z hz
      exact F.right_inv _ hz
    have hj : (F.comp F.symm).inverseJacobian y = 1 := by
      unfold SmoothChart.inverseJacobian
      rw [he.fderiv_eq]
      exact SmoothChart.inverseJacobian_refl U y
    rw [SmoothChart.transportFunction,Set.indicator_of_mem hy,hj,one_smul,he.self_of_nhds]
    rfl
  · rw [SmoothChart.transportFunction,Set.indicator_of_notMem hy,φ.zero_on_compl hy]
    rfl

lemma Pulls.mem {F : SmoothChart U V} {u : DistributionSpace U} {v : DistributionSpace V}
    (h : Pulls F u v) {s : ℝ} (hu : memLocalSobolev s u) : memLocalSobolev s v := by
  intro χ
  obtain ⟨ψ,hψ⟩ := localBound F χ
  obtain ⟨C,_,hc⟩ := hψ s
  exact (hc u v h hu).1

theorem sobolev : Expected.sobolev :=
  ⟨CoordinateSobolev.coordinates, fun F _ =>
    ⟨localBound F,localBound F.symm,fun _ _ h => ⟨h.mem,h.symm.mem⟩⟩⟩

theorem mapping : Expected.mapping := by
  intro n U V F m K hK
  refine ⟨(LocalMapping.mapping hK).1,fun A hA χ => ?_⟩
  obtain ⟨θ,hθ⟩ := localBound F χ
  obtain ⟨hmem,hest⟩ := (LocalMapping.mapping hK).2 A hA
  obtain ⟨ψ,_,hψ⟩ := hest θ
  refine ⟨ψ,fun s => ?_⟩
  obtain ⟨B,hB,hb⟩ := hθ (s-m)
  obtain ⟨C,hC,hc⟩ := hψ s
  refine ⟨B*C,mul_nonneg hB hC,fun u v hp hu => ⟨hp.mem (hmem s u hu),?_⟩⟩
  rw [mul_assoc]
  exact (hb _ _ hp (hmem s u hu)).2.trans (mul_le_mul_of_nonneg_left (hc u hu) hB)

open Coordinate
variable {p q : ℕ} {half : Bool} {F : SmoothChart U V}
  {T : E n → Mat p p} {S : E n → Mat q q} {K : MatrixKernel U p q} {L : MatrixKernel V p q}

def squareMap (F : SmoothChart U V) : Base n → Base n := Prod.map F.toFun F.toFun

lemma square_mem {z : Base n} (hz : z ∈ kernelDomain V) :
    squareMap F z ∈ kernelDomain U := ⟨F.mapsTo hz.1,F.mapsTo hz.2⟩

lemma square_left {z : Base n} (hz : z ∈ kernelDomain V) :
    squareMap F.symm (squareMap F z) = z :=
  Prod.ext (F.left_inv _ hz.1) (F.left_inv _ hz.2)

lemma square_cont (F : SmoothChart U V) :
    ContinuousOn (squareMap F) (kernelDomain V) :=
  F.smooth.continuousOn.prodMap F.smooth.continuousOn

lemma Conjugate.support (h : Conjugate half F T S K L) (i j)
    {z : Base n} (hz : z ∈ kernelSupport (L i j)) :
    ∃ c d, squareMap F z ∈ kernelSupport (K c d) := by
  by_contra! hn
  have hv : z ∈ kernelDomain V := hz.1
  have hu := square_mem (F := F) hv
  have ev : ∀ᶠ w in 𝓝 z, ∀ c d, squareMap F w ∉ kernelSupport (K c d) := by
    refine eventually_all.mpr fun c => eventually_all.mpr fun d => ?_
    have hx := hn c d
    unfold kernelSupport at hx
    obtain ⟨W,hw,hW⟩ := Set.mem_sUnion.mp (by
      by_contra he
      exact hx ⟨hu,he⟩ : squareMap F z ∈ ⋃₀ _)
    filter_upwards [((square_cont F).continuousAt ((kernelDomain V).isOpen.mem_nhds hv))
      (hw.1.mem_nhds hW)] with w hmem
    exact fun he => he.2 (Set.mem_sUnion.mpr ⟨W,hw,hmem⟩)
  obtain ⟨W,hsub,ho,hw⟩ := mem_nhds_iff.mp (ev.and ((kernelDomain V).isOpen.eventually_mem hv))
  apply hz.2
  refine Set.mem_sUnion.mpr ⟨W,⟨ho,fun _ ha => (hsub ha).2,?_⟩,hw⟩
  intro φ hφ
  obtain ⟨ψ,hψ,e⟩ := h i j φ
  rw [e]
  apply Finset.sum_eq_zero
  intro c _
  apply Finset.sum_eq_zero
  intro d _
  apply ProperAction.vanish
  intro a ha
  have hau : a ∈ kernelDomain U := ha.1
  have hnot : squareMap F.symm a ∉ tsupport φ := by
    intro hx
    apply (hsub (hφ hx)).1 c d
    rw [show squareMap F (squareMap F.symm a) = a from square_left (F := F.symm) hau]
    exact ha
  filter_upwards [((square_cont F.symm).continuousAt ((kernelDomain U).isOpen.mem_nhds hau))
    ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot),
    (kernelDomain U).isOpen.mem_nhds hau] with w hw' hwu
  have he : φ (F.invFun w.1,F.invFun w.2) = 0 :=
    image_eq_zero_of_notMem_tsupport (show squareMap F.symm w ∉ tsupport φ from hw')
  rw [hψ,Set.indicator_of_mem hwu]
  simp only [he,mul_zero,zero_mul]

lemma Conjugate.proper (h : Conjugate half F T S K L)
    (hp : EntrywiseKernel ProperlySupported K) : EntrywiseKernel ProperlySupported L := by
  intro i j C hC hc
  have hu : F.toFun '' C ⊆ U := Set.image_subset_iff.mpr (F.mapsTo.mono_left hC)
  have hi := hc.image_of_continuousOn (F.smooth.continuousOn.mono hC)
  have aux (π : Base n → E n) (e : ∀ G : E n → E n, ∀ z, π (Prod.map G G z) = G (π z))
      (hh : ∀ c d, IsCompact (kernelSupport (K c d) ∩ π ⁻¹' (F.toFun '' C))) :
      IsCompact (kernelSupport (L i j) ∩ π ⁻¹' C) := by
    let D := ⋃ c, ⋃ d, kernelSupport (K c d) ∩ π ⁻¹' (F.toFun '' C)
    have hd : IsCompact D := isCompact_iUnion fun c => isCompact_iUnion (hh c)
    have hdU : D ⊆ kernelDomain U := by
      intro x hx
      obtain ⟨c,d,ha,_⟩ := Set.mem_iUnion₂.mp hx
      exact ha.1
    have eq : kernelSupport (L i j) ∩ π ⁻¹' C =
        kernelSupport (L i j) ∩ squareMap F.symm '' D := by
      ext z
      constructor
      · rintro ⟨hz,hc'⟩
        obtain ⟨c,d,ha⟩ := h.support i j hz
        refine ⟨hz,squareMap F z,Set.mem_iUnion₂.mpr ⟨c,d,ha,π z,hc',?_⟩,square_left hz.1⟩
        exact (e _ _).symm
      · rintro ⟨hz,w,hw,rfl⟩
        obtain ⟨c,d,_,x,hx,he⟩ := Set.mem_iUnion₂.mp hw
        refine ⟨hz,?_⟩
        change π (Prod.map F.invFun F.invFun w) ∈ C
        rw [e,← he,F.left_inv _ (hC hx)]
        exact hx
    rw [eq]
    exact ProperAction.compact_support_piece
      (hd.image_of_continuousOn ((square_cont F.symm).mono hdU))
      (Set.image_subset_iff.mpr fun _ hx => square_mem (F := F.symm) (hdU hx))
  exact ⟨aux Prod.fst (fun _ _ => rfl) (fun c d => (hp c d _ hu hi).1),
    aux Prod.snd (fun _ _ => rfl) (fun c d => (hp c d _ hu hi).2)⟩

lemma square_smooth (F : SmoothChart U V) :
    ContDiffOn ℝ ∞ (squareMap F) (kernelDomain V) :=
  (F.smooth.comp contDiffOn_fst (fun _ hz => hz.1)).prodMk
    (F.smooth.comp contDiffOn_snd (fun _ hz => hz.2))

def move (F : SmoothChart U V) (a φ : Base n → ℂ) :=
  (kernelDomain U : Set _).indicator (fun z => a z * φ (squareMap F.symm z))

lemma move_support (F : SmoothChart U V) (a : Base n → ℂ) (φ : KernelTest V) :
    tsupport (move F a φ) ⊆ squareMap F '' tsupport φ := by
  apply closure_minimal _ (φ.hasCompactSupport.image_of_continuousOn
    ((square_cont F).mono φ.tsupport_subset)).isClosed
  intro z hz
  change move F a φ z ≠ 0 at hz
  by_cases hu : z ∈ kernelDomain U
  · rw [move,Set.indicator_of_mem hu] at hz
    exact ⟨_,subset_tsupport φ (right_ne_zero_of_mul hz),square_left (F := F.symm) hu⟩
  · exact (hz (Set.indicator_of_notMem hu _)).elim

def moveTest (F : SmoothChart U V) {a : Base n → ℂ}
    (ha : ContDiffOn ℝ ∞ a (kernelDomain U)) (φ : KernelTest V) : KernelTest U := by
  have hs := move_support F a φ
  have hu : tsupport (move F a φ) ⊆ kernelDomain U :=
    hs.trans (Set.image_subset_iff.mpr fun _ hx => square_mem (φ.tsupport_subset hx))
  refine ⟨move F a φ, ?_, (φ.hasCompactSupport.image_of_continuousOn
    ((square_cont F).mono φ.tsupport_subset)).of_isClosed_subset (isClosed_tsupport _) hs,hu⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ kernelDomain U
  · exact ((ha.mul (φ.contDiff.contDiffOn.comp (square_smooth F.symm)
      (Set.mapsTo_univ _ _))).congr (fun w hw => Set.indicator_of_mem hw _)).contDiffAt
      ((kernelDomain U).isOpen.mem_nhds hz)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@hu z) hz))

lemma boundedDerivs {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : Base n → X} (ha : ContDiffOn ℝ ∞ a (kernelDomain U))
    {D : Set (Base n)} (hd : IsCompact D) (hu : D ⊆ kernelDomain U) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ m, ∀ z ∈ D,
      ‖iteratedFDerivWithin ℝ i a (kernelDomain U) z‖ ≤ C := by
  induction m with
  | zero =>
    obtain ⟨C,hC⟩ := hd.exists_bound_of_continuousOn
      ((ha.continuousOn_iteratedFDerivWithin (m := 0) (by simp)
        (kernelDomain U).isOpen.uniqueDiffOn).mono hu)
    refine ⟨max 1 C,le_max_left _ _,fun i hi z hz => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi]
    exact (hC z hz).trans (le_max_right _ _)
  | succ m ih =>
    obtain ⟨C,hC⟩ := hd.exists_bound_of_continuousOn
      ((ha.continuousOn_iteratedFDerivWithin (m := m+1) (by simp)
        (kernelDomain U).isOpen.uniqueDiffOn).mono hu)
    obtain ⟨B,hB,hb⟩ := ih
    refine ⟨max B C,hB.trans (le_max_left _ _),fun i hi z hz => ?_⟩
    rcases hi.eq_or_lt with rfl|hlt
    · exact (hC z hz).trans (le_max_right _ _)
    · exact (hb _ (Nat.le_of_lt_succ hlt) z hz).trans (le_max_left _ _)

def moveCLM (F : SmoothChart U V) {a : Base n → ℂ}
    (ha : ContDiffOn ℝ ∞ a (kernelDomain U)) : KernelTest V →L[ℂ] KernelTest U := by
  have add (φ ψ : KernelTest V) : moveTest F ha (φ + ψ) =
      moveTest F ha φ + moveTest F ha ψ := by
    ext z
    change move F a (φ + ψ) z = move F a φ z + move F a ψ z
    by_cases hz : z ∈ kernelDomain U <;> simp [move,hz,mul_add]
  have smul (c : ℂ) (φ : KernelTest V) : moveTest F ha (c • φ) = c • moveTest F ha φ := by
    ext z
    change move F a (c • φ) z = c * move F a φ z
    by_cases hz : z ∈ kernelDomain U <;> simp [move,hz,mul_left_comm]
  refine TestFunction.mkCLM ℂ (moveTest F ha) add smul ?_
  intro D hD
  let J : Compacts (Base n) := ⟨squareMap F '' (D : Set _),
    D.isCompact.image_of_continuousOn ((square_cont F).mono hD)⟩
  have hJ : (J : Set (Base n)) ⊆ (kernelDomain U : Set _) := by
    rintro _ ⟨z,hz,rfl⟩
    exact square_mem (F := F) (hD hz)
  let inc := TestFunction.ofSupportedInCLM ℂ (n := ⊤) (F := ℂ) hD
  suffices ∃ A : ContDiffMapSupportedIn (Base n) ℂ ⊤ D →L[ℂ]
      ContDiffMapSupportedIn (Base n) ℂ ⊤ J, ∀ φ, ⇑(A φ) = move F a φ by
    obtain ⟨A,hA⟩ := this
    have e : (fun φ => moveTest F ha (inc φ)) =
        ⇑((TestFunction.ofSupportedInCLM ℂ hJ).comp A) := by
      funext φ
      ext z
      exact congrFun (hA φ).symm z
    change Continuous (fun φ => moveTest F ha (inc φ))
    rw [e]
    exact ContinuousLinearMap.continuous _
  refine ⟨ContDiffMapSupportedIn.mkCLM ℂ (fun φ => move F a φ)
    (fun φ ψ z => congrArg (fun f : KernelTest U => f z) (add (inc φ) (inc ψ)))
    (fun c φ z => congrArg (fun f : KernelTest U => f z) (smul c (inc φ)))
    (fun φ => (moveTest F ha (inc φ)).contDiff) ?_ ?_,fun _ => rfl⟩
  · intro φ z hz
    exact image_eq_zero_of_notMem_tsupport (f := move F a (inc φ))
      (fun h => hz (Set.image_mono φ.tsupport_subset (move_support F a (inc φ) h)))
  intro m _
  obtain ⟨B,hB,hb⟩ := boundedDerivs ha J.isCompact hJ m
  obtain ⟨C,hC,hc⟩ := boundedDerivs (square_smooth F.symm) J.isCompact hJ m
  refine ⟨Finset.Iic m,∑ i ∈ Finset.range (m+1),
    (m.choose i : ℝ) * B * (m-i).factorial * C ^ (m-i),
    Finset.sum_nonneg (fun _ _ => by positivity),?_⟩
  intro φ z hz
  let P := (Finset.Iic m).sup (ContDiffMapSupportedIn.seminorm ℂ (Base n) ℂ ⊤ D)
  have hu := hJ hz
  have ho := (kernelDomain U).isOpen.uniqueDiffOn (𝕜 := ℝ)
  have eq : Set.EqOn (move F a φ) (fun x => a x * (φ ∘ squareMap F.symm) x)
      (kernelDomain U) := fun _ h => Set.indicator_of_mem h _
  rw [← iteratedFDerivWithin_of_isOpen m (kernelDomain U).isOpen hu,
    iteratedFDerivWithin_congr eq hu m,Finset.sum_mul]
  refine (norm_iteratedFDerivWithin_mul_le ha (φ.contDiff.contDiffOn.comp
    (square_smooth F.symm) (Set.mapsTo_univ _ _)) ho hu (by simp)).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  have hcomp : ‖iteratedFDerivWithin ℝ (m-i) (φ ∘ squareMap F.symm) (kernelDomain U) z‖ ≤
      (m-i).factorial * P φ * C ^ (m-i) := by
    apply norm_iteratedFDerivWithin_comp_le φ.contDiff.contDiffOn (square_smooth F.symm)
      (by simp) uniqueDiffOn_univ ho (Set.mapsTo_univ _ _) hu
    · intro k hk
      rw [iteratedFDerivWithin_univ]
      exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ).trans
        ((Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℂ (Base n) ℂ ⊤ D)
          (Finset.mem_Iic.mpr (hk.trans (Nat.sub_le _ _)))) φ)
    · intro k hk hk'
      exact (hc k (hk'.trans (Nat.sub_le _ _)) z hz).trans
        (by simpa using pow_le_pow_right₀ hC hk)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hb i (by simpa using hi) z hz)
    (by positivity)) hcomp (norm_nonneg _) (by positivity)).trans ?_
  dsimp [P]
  exact le_of_eq (by ring)

def invDensity (F : SmoothChart U V) (half : Bool) (z : Base n) : ℝ :=
  if half then Real.sqrt (F.inverseJacobian z.1 * F.inverseJacobian z.2)
  else F.inverseJacobian z.1

def coefficient (F : SmoothChart U V) (half : Bool) (T : E n → Mat p p) (S : E n → Mat q q)
    (i : Fin p) (j : Fin q) (c : Fin p) (d : Fin q) (z : Base n) : ℂ :=
  (T (F.invFun z.1))⁻¹ i c * S (F.invFun z.2) d j * invDensity F half z

lemma coefficient_smooth (F : SmoothChart U V) (half : Bool) (ht : Frames V T) (hs : Frames V S)
    (i j c d) : ContDiffOn ℝ ∞ (coefficient F half T S i j c d) (kernelDomain U) := by
  have h₁ : ContDiffOn ℝ ∞ (fun z : Base n => F.inverseJacobian z.1) (kernelDomain U) :=
    F.inverseJacobian_smooth.comp contDiffOn_fst (fun _ hz => hz.1)
  have h₂ : ContDiffOn ℝ ∞ (fun z : Base n => F.inverseJacobian z.2) (kernelDomain U) :=
    F.inverseJacobian_smooth.comp contDiffOn_snd (fun _ hz => hz.2)
  have hd : ContDiffOn ℝ ∞ (invDensity F half) (kernelDomain U) := by
    cases half
    · exact h₁
    · exact (h₁.mul h₂).sqrt fun z hz => mul_ne_zero
        (abs_ne_zero.mpr (F.inv_det_ne_zero hz.1)) (abs_ne_zero.mpr (F.inv_det_ne_zero hz.2))
  exact (((inverse_smooth ht.1 ht.2 i c).comp F.inv_smooth F.inv_mapsTo).comp
    contDiffOn_fst (fun _ hz => hz.1) |>.mul
      (((hs.1 d j).comp F.inv_smooth F.inv_mapsTo).comp contDiffOn_snd (fun _ hz => hz.2))).mul
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hd)

theorem conjugate_exists (F : SmoothChart U V) (half : Bool) (ht : Frames V T)
    (hs : Frames V S) (K : MatrixKernel U p q) : ∃ L, Conjugate half F T S K L := by
  let A := fun i j c d => moveCLM F (coefficient_smooth F half ht hs i j c d)
  refine ⟨fun i j => ∑ c, ∑ d, (K c d).comp (A i j c d), fun i j φ =>
    ⟨fun c d => A i j c d φ,?_,?_⟩⟩
  · intro c d
    funext z
    change move F (coefficient F half T S i j c d) φ z = _
    by_cases hz : z ∈ kernelDomain U
    · rw [move,Set.indicator_of_mem hz,Set.indicator_of_mem hz]
      change _ * _ * (invDensity F half z : ℂ) * φ (squareMap F.symm z) =
        _ * _ * φ (squareMap F.symm z) * (invDensity F half z : ℂ)
      ring
    · rw [move,Set.indicator_of_notMem hz,Set.indicator_of_notMem hz]
  · simp only [sum_apply,ContinuousLinearMap.comp_apply]

def jacPair (F : SmoothChart U V) (z : Base n) : ℝ :=
  |(fderiv ℝ F.toFun z.1).det| * |(fderiv ℝ F.toFun z.2).det|

lemma jacPair_smooth (F : SmoothChart U V) :
    ContDiffOn ℝ ∞ (jacPair F) (kernelDomain V) :=
  (F.symm.inverseJacobian_smooth.comp contDiffOn_fst (fun _ hz => hz.1)).mul
    (F.symm.inverseJacobian_smooth.comp contDiffOn_snd (fun _ hz => hz.2))

lemma moved_pair (F : SmoothChart U V) (a k : Base n → ℂ) (φ : KernelTest V)
    (ψ : KernelTest U) (he : ⇑ψ = move F a φ) :
    kernelPairing k ψ = kernelPairing (fun z =>
      (jacPair F z : ℂ) * k (squareMap F z) * a (squareMap F z)) φ := by
  let D (z : Base n) := (fderiv ℝ F.toFun z.1).prodMap (fderiv ℝ F.toFun z.2)
  have hd (z) (hz : z ∈ kernelDomain V) :
      HasFDerivWithinAt (squareMap F) (D z) (kernelDomain V) z :=
    (HasFDerivAt.prodMap z (F.hasFDerivAt hz.1) (F.hasFDerivAt hz.2)).hasFDerivWithinAt
  have hi : Set.InjOn (squareMap F) (kernelDomain V) :=
    Set.LeftInvOn.injOn (f₁' := squareMap F.symm) fun _ hz => square_left hz
  have him : squareMap F '' (kernelDomain V : Set (Base n)) = kernelDomain U := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact square_mem hz
    · intro z hz
      exact ⟨_,square_mem (F := F.symm) hz,square_left (F := F.symm) hz⟩
  let : (volume : Measure (Base n)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure (E n)).prod (volume : Measure (E n))).IsAddHaarMeasure
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure (Base n)) (kernelDomain V).isOpen.measurableSet
    hd hi (fun z => k z * ψ z)
  rw [him] at hcov
  unfold kernelPairing euclideanVolume
  change (∫ z : Base n, k z * ψ z) = ∫ z : Base n, (jacPair F z : ℂ) * k (squareMap F z) * a (squareMap F z) * φ z
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (kernelDomain U : Set (Base n)))
    (by intro z hz; rw [image_eq_zero_of_notMem_tsupport (fun h => hz (ψ.tsupport_subset h)),mul_zero]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun z : Base n => (jacPair F z : ℂ) * k (squareMap F z) * a (squareMap F z) * φ z) (s := (kernelDomain V : Set (Base n)))
    (by intro z hz; rw [image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h)),mul_zero]),hcov]
  apply setIntegral_congr_fun (kernelDomain V).isOpen.measurableSet
  intro z hz
  have det : |(D z).det| = jacPair F z := by
    change |LinearMap.det ((fderiv ℝ F.toFun z.1).toLinearMap.prodMap
      (fderiv ℝ F.toFun z.2).toLinearMap)| = _
    rw [LinearMap.det_prodMap,abs_mul]
    rfl
  dsimp only
  rw [det,Complex.real_smul,he,move,Set.indicator_of_mem (square_mem hz),square_left hz]
  ring

lemma Conjugate.apply (h : Conjugate half F T S K L) (i j) (φ : KernelTest V)
    (ht : Frames V T) (hs : Frames V S) :
    L i j φ = ∑ c, ∑ d, K c d (moveTest F (coefficient_smooth F half ht hs i j c d) φ) := by
  obtain ⟨ψ,hψ,e⟩ := h i j φ
  rw [e]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => congrArg (K c d) ?_
  ext z
  rw [hψ]
  change _ = move F (coefficient F half T S i j c d) φ z
  by_cases hz : z ∈ kernelDomain U
  · rw [move,Set.indicator_of_mem hz,Set.indicator_of_mem hz]
    change _ * _ * φ (squareMap F.symm z) * (invDensity F half z : ℂ) =
      _ * _ * (invDensity F half z : ℂ) * φ (squareMap F.symm z)
    ring
  · rw [move,Set.indicator_of_notMem hz,Set.indicator_of_notMem hz]

def off (U : Opens (E n)) := {z : Base n | z ∈ kernelDomain U ∧ z.1 ≠ z.2}

lemma off_open (U : Opens (E n)) : IsOpen (off U) :=
  (kernelDomain U).isOpen.inter (isOpen_ne_fun continuous_fst continuous_snd)

lemma pairing_int {k : Base n → ℂ} {W : Set (Base n)} (ho : IsOpen W)
    (hk : ContDiffOn ℝ ∞ k W) (φ : KernelTest V) (hφ : tsupport φ ⊆ W) :
    Integrable (fun z => k z * φ z) ((euclideanVolume n).prod (euclideanVolume n)) := by
  change Integrable (fun z => k z * φ z) (volume : Measure (Base n))
  refine Continuous.integrable_of_hasCompactSupport ?_ φ.hasCompactSupport.mul_left
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ W
  · exact (hk.continuousOn.continuousAt (ho.mem_nhds hz)).mul φ.continuous.continuousAt
  · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hφ z) hz)] with w hw
    exact (mul_zero _).symm.trans (congrArg (k w * ·) hw.symm) |>.symm

lemma Conjugate.offDiagonal (h : Conjugate half F T S K L) (ht : Frames V T) (hs : Frames V S)
    (hk : EntrywiseKernel SmoothOffDiagonal K) : EntrywiseKernel SmoothOffDiagonal L := by
  intro i j
  choose k hsm hact using (show ∀ c d, ∃ k : Base n → ℂ, ContDiffOn ℝ ∞ k (off U) ∧
    ∀ φ : KernelTest U, tsupport φ ⊆ off U → K c d φ = kernelPairing k φ from hk)
  let g := fun c d (z : Base n) => (jacPair F z : ℂ) * k c d (squareMap F z) *
    coefficient F half T S i j c d (squareMap F z)
  have hmap : Set.MapsTo (squareMap F) (off V) (off U) :=
    fun _ hz => ⟨square_mem hz.1,fun he => hz.2 (F.injOn hz.1.1 hz.1.2 he)⟩
  have hg (c d) : ContDiffOn ℝ ∞ (g c d) (off V) :=
    (((Complex.ofRealCLM.contDiff.comp_contDiffOn (jacPair_smooth F)).mono
      (fun _ hz => hz.1)).mul ((hsm c d).comp ((square_smooth F).mono (fun _ hz => hz.1))
        hmap)).mul (((coefficient_smooth F half ht hs i j c d).comp
          (square_smooth F) (fun _ hz => square_mem hz)).mono (fun _ hz => hz.1))
  refine ⟨fun z => ∑ c, ∑ d, g c d z,
    ContDiffOn.sum (fun c _ => ContDiffOn.sum (fun d _ => hg c d)),?_⟩
  intro φ hφ
  have hint (c d) := pairing_int (off_open V) (hg c d) φ hφ
  rw [h.apply i j φ ht hs]
  have eq (c d) : K c d (moveTest F (coefficient_smooth F half ht hs i j c d) φ) =
      kernelPairing (g c d) φ := by
    have hsupp : tsupport (moveTest F (coefficient_smooth F half ht hs i j c d) φ) ⊆ off U := by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := move_support F (coefficient F half T S i j c d) φ hz
      exact hmap (hφ hw)
    rw [hact c d _ hsupp]
    exact moved_pair F _ _ _ _ rfl
  simp only [eq,kernelPairing,Finset.sum_mul]
  rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ (fun d _ => hint c d))]
  exact Finset.sum_congr rfl fun c _ => (integral_finsetSum _ (fun d _ => hint c d)).symm

lemma PrincipalAt.scale {K : Kernel U} {m : ℝ} {x ξ : E n} {c : ℂ}
    (h : PrincipalAt K m x ξ c) (hξ : ξ ≠ 0) {r : ℝ} (hr : 0 < r) :
    PrincipalAt K m x (r • ξ) ((r ^ m : ℝ) • c) := by
  obtain ⟨W,a,b,hx,ha,hb,rfl⟩ := h
  refine ⟨W,a,b,hx,ha,hb,?_⟩
  obtain ⟨χ,d,hd,e⟩ := hb
  rw [e _ hx _ hξ,e _ hx _ (smul_ne_zero hr.ne' hξ)]
  simpa using ((hd.2.2.1 0).1 x hx ξ hξ r hr).symm

lemma principal_exists {K : Kernel U} {m : ℝ} (hk : IsClassicalPsi m K)
    {x : E n} (hx : x ∈ U) (ξ : E n) : ∃ c, PrincipalAt K m x ξ c := by
  obtain ⟨W,hw,a,ha,χ,b,hb⟩ := hk.2 x hx
  exact ⟨b 0 (x,ξ),W,a,b 0,hw,ha,⟨χ,b,hb,fun _ _ _ _ => rfl⟩,rfl⟩

variable {A : SmoothAtlas n} {B : FrameBundle A 1}

def AtlasValue (K : BundleKernel B B) (m : ℝ) (x : A.Base) (ξ : AtlasCovector A x)
    (c : ℂ) : Prop :=
  ∃ i, ∃ hi : x ∈ (A.chart i).source, ξ.coord i hi ≠ 0 ∧
    PrincipalAt (diagonalKernel K i 0 0) m (A.chart i x) (ξ.coord i hi) c

lemma atlasValue_exists {m : ℝ} {K : BundleKernel B B} (hk : IsClassicalBundlePsi m K)
    (x : A.Base) (ξ : AtlasCovector A x) (i : A.Index) (hi : x ∈ (A.chart i).source)
    (hn : ξ.coord i hi ≠ 0) : ∃ c, AtlasValue K m x ξ c := by
  obtain ⟨c,hc⟩ := principal_exists (hk.2 i 0 0) ((A.chart i).map_source hi) (ξ.coord i hi)
  exact ⟨c,i,hi,hn,hc⟩

lemma gluePrincipal {m : ℝ} {K : BundleKernel B B} (hk : IsClassicalBundlePsi m K)
    (compat : ∀ x ξ c d, AtlasValue K m x ξ c → AtlasValue K m x ξ d → c = d) :
    ∃ σ : (x : A.Base) → AtlasCovector A x → ℂ, ∀ x ξ,
      (∀ i (hi : x ∈ (A.chart i).source), ξ.coord i hi ≠ 0 →
        ∀ c, PrincipalAt (diagonalKernel K i 0 0) m (A.chart i x) (ξ.coord i hi) c ↔ c = σ x ξ) ∧
      ∀ r : ℝ, 0 < r → ∀ η : AtlasCovector A x,
        (∀ i hi, η.coord i hi = r • ξ.coord i hi) → σ x η = (r ^ m : ℝ) • σ x ξ := by
  classical
  let σ (x : A.Base) (ξ : AtlasCovector A x) :=
    if h : ∃ c, AtlasValue K m x ξ c then h.choose else 0
  have eq (x ξ c) (hc : AtlasValue K m x ξ c) : c = σ x ξ := by
    have h : ∃ c, AtlasValue K m x ξ c := ⟨c,hc⟩
    rw [show σ x ξ = h.choose by simp only [σ,dite_eq_left h]]
    exact compat _ _ _ _ hc h.choose_spec
  refine ⟨σ, fun x ξ => ⟨?_,?_⟩⟩
  · intro i hi hn c
    refine ⟨fun hc => eq x ξ c ⟨i,hi,hn,hc⟩,fun e => ?_⟩
    obtain ⟨d,hd⟩ := principal_exists (hk.2 i 0 0) ((A.chart i).map_source hi) (ξ.coord i hi)
    rw [e,← eq x ξ d ⟨i,hi,hn,hd⟩]
    exact hd
  · intro r hr η he
    by_cases h : ∃ c, AtlasValue K m x ξ c
    · obtain ⟨c,hc⟩ := h
      rw [← eq x ξ c hc]
      obtain ⟨i,hi,hn,hv⟩ := hc
      refine (eq x η _ ⟨i,hi,?_,?_⟩).symm
      · rw [he]
        exact smul_ne_zero hr.ne' hn
      · rw [he]
        exact hv.scale hn hr
    · have hη : ¬ ∃ c, AtlasValue K m x η c := by
        rintro ⟨c,i,hi,hn,_⟩
        apply h
        apply atlasValue_exists hk x ξ i hi
        intro hz
        exact hn (by rw [he,hz,smul_zero])
      simp only [σ,dite_eq_right h,dite_eq_right hη,smul_zero]


lemma first_remainder (b : Amplitude n) :
    remainder b 1 = symbol b - fun z => b (z.1,z.1,z.2) := by
  have e : indices n 1 = {0} := by
    ext α
    simp only [indices,Finset.mem_filter,Fintype.mem_piFinset,Finset.mem_range,
      Finset.mem_singleton]
    constructor
    · intro h
      funext i
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (h.1 i))
    · rintro rfl
      simp [Bookkeeping.degree]
  have hc : coords (0 : MI n) = [] := by simp [coords]
  funext z
  simp [remainder,e,term,hc,Bookkeeping.degree,partials]

lemma symbol_restrict {a b : Sym n} {m : ℝ} (ha : IsSymbol Set.univ m a)
    (W : Opens (E n)) (he : ∀ x ∈ W, ∀ ξ, b (x,ξ) = a (x,ξ)) :
    IsSymbol W m b := by
  refine ⟨W.isOpen,(ha.2.1.mono (Set.prod_mono (Set.subset_univ _) (Set.Subset.refl _))).congr
    (fun z hz => he z.1 hz.1 z.2),?_⟩
  intro D hD hc α β
  obtain ⟨C,hC,hb⟩ := ha.2.2 D (Set.subset_univ _) hc α β
  refine ⟨C,hC,fun x hx ξ => ?_⟩
  have eq (l : List (Base n)) (z : Base n) (hz : z.1 ∈ W) :
      partials l b z = partials l a z := by
    induction l generalizing z with
    | nil => exact he _ hz _
    | cons v l ih =>
      have h : partials l b =ᶠ[𝓝 z] partials l a := by
        filter_upwards [continuous_fst.continuousAt (W.isOpen.mem_nhds hz)] with w hw
        exact ih w hw
      exact congrArg (fun L : Base n →L[ℝ] ℂ => L v) h.fderiv_eq
  unfold mixed
  rw [eq _ _ (hD hx)]
  exact hb _ hx _

/-- On a relatively compact subpatch the actual bilinear action has a left
symbol in the diagonal class, with the whole expansion from the same cutoff. -/
theorem local_leading {m : ℝ} {a : Amplitude n} {Q : Kernel V} (ha : IsAmplitude V m a)
    (hq : IsAmplitudeKernel a Q) (W : Opens (E n)) (hc : IsCompact (closure (W : Set (E n))))
    (hw : closure (W : Set (E n)) ⊆ V) (d : Sym n)
    (hd : ∀ x ∈ W, ∀ ξ, a (x,x,ξ) = d (x,ξ)) :
    ∃ b : Amplitude n, symbol b ∈ LeadingSymbol W m d ∧
      (∀ N : ℕ, 0 < N → IsSymbol Set.univ (m - N) (remainder b N)) ∧
      (ClassicalAmplitude V m a → ClassicalSymbol Set.univ m (symbol b)) ∧
      ∀ u v : TestSpace V, tsupport u ⊆ W → tsupport v ⊆ W →
        kernelAction Q u v = testPairing (Op (symbol b) u) v := by
  obtain ⟨X,b,_,_,_,he,hb,hr,hcl,hact⟩ := reduction ha hq _ hw hc
  refine ⟨b,⟨symbol_restrict hb W (fun _ _ _ => rfl),?_⟩,hr,hcl,
    fun u v hu hv => hact u v (hu.trans subset_closure) (hv.trans subset_closure)⟩
  have h := hr 1 Nat.one_pos
  rw [first_remainder,Nat.cast_one] at h
  have hn : IsSymbol Set.univ (m-1) (-(symbol b - fun z => b (z.1,z.1,z.2))) := by
    refine ⟨h.1,h.2.1.neg,?_⟩
    intro D hD hc α β
    obtain ⟨C,hC,hb⟩ := h.2.2 D hD hc α β
    refine ⟨C,hC,fun x hx ξ => ?_⟩
    have neg (l : List (Base n)) (f : Sym n) (hf : ContDiff ℝ ∞ f) :
        ContDiff ℝ ∞ (partials l f) ∧ partials l (-f) = -partials l f := by
      induction l with
      | nil => exact ⟨hf,rfl⟩
      | cons v l ih =>
        refine ⟨(ih.1.fderiv_right (by simp)).clm_apply contDiff_const,?_⟩
        funext z
        change fderiv ℝ (partials l (-f)) z v = -fderiv ℝ (partials l f) z v
        rw [ih.2,fderiv_neg]
        rfl
    have hs := h.2.1
    rw [Set.univ_prod_univ,contDiffOn_univ] at hs
    unfold mixed
    rw [(neg _ _ hs).2,Pi.neg_apply,norm_neg]
    exact hb _ hx _
  apply symbol_restrict hn W
  intro x hx ξ
  have hx' : x ∈ closure (W : Set (E n)) := subset_closure hx
  have e := subset_of_mem_nhdsSet he (show (x,x) ∈ closure (W : Set (E n)) ×ˢ
    closure (W : Set (E n)) from ⟨hx',hx'⟩)
  simp only [Pi.sub_apply,Pi.neg_apply,neg_sub,e ξ,hd x hx ξ]

variable {W D : Opens (E n)} {m : ℝ}

def restrictK (K : Kernel U) (_ : V ≤ U) : Kernel V :=
  K.comp (TestFunction.monoCLM ℂ)

lemma restrictK_apply (K : Kernel U) (h : V ≤ U) (φ : KernelTest V) :
    restrictK K h φ = K (extendKernelTest h φ) := by
  apply congrArg K
  apply TestFunction.ext
  intro z
  have hd : kernelDomain V ≤ kernelDomain U := Set.prod_mono h h
  simp [TestFunction.monoCLM_apply,hd,extendKernelTest]

lemma sym_mono {a : Sym n} (ha : IsSymbol U m a) (h : V ≤ U) : IsSymbol V m a :=
  ⟨V.isOpen,ha.2.1.mono (Set.prod_mono h Set.Subset.rfl),
    fun X hx => ha.2.2 X (hx.trans h)⟩

lemma left_mono {K : Kernel U} {a : Sym n} (ha : HasLocalLeftSymbol W m K a)
    (h : V ≤ W) : HasLocalLeftSymbol V m K a := by
  obtain ⟨L,⟨hl,e⟩,hs,A,hA,k,hk,ek⟩ := ha
  refine ⟨restrictK L h,⟨h.trans hl,fun φ => ?_⟩,sym_mono hs h,restrictK A h,
    ?_,k,hk.mono (Set.prod_mono h h),?_⟩
  · rw [restrictK_apply,← e]
    rfl
  · intro χ hc φ
    rw [restrictK_apply]
    exact hA χ hc (extendKernelTest h φ)
  · intro φ
    rw [sub_apply,restrictK_apply,restrictK_apply]
    exact ek (extendKernelTest h φ)

lemma local_diff {K : Kernel U} {a b : Sym n} (ha : HasLocalLeftSymbol W m K a)
    (hb : HasLocalLeftSymbol V m K b) :
    Smoothing ((W ⊓ V : Opens (E n)) : Set _) (a-b) := by
  obtain ⟨L,⟨hl,e⟩,hl'⟩ := left_mono ha (inf_le_left (b := V))
  obtain ⟨M,⟨hm,f⟩,hm'⟩ := left_mono hb (inf_le_right (a := W))
  apply ProperCalculus.uniqueSymbol hl' hm'
  refine ⟨0,contDiffOn_const,fun φ => ?_⟩
  rw [sub_apply,← e,← f,sub_self]
  simp [kernelPairing]

lemma expansion_mono {a : Sym n} {χ : E n → ℂ} {b : ℕ → Sym n}
    (ha : ClassicalExpansion U m a χ b) (h : V ≤ U) :
    ClassicalExpansion V m a χ b :=
  ⟨sym_mono ha.1 h,ha.2.1,fun j =>
    ⟨fun x hx => (ha.2.2.1 j).1 x (h hx),
      (ha.2.2.1 j).2.mono (Set.prod_mono h Set.Subset.rfl)⟩,
    fun N hn => sym_mono (ha.2.2.2 N hn) h⟩

lemma expansion_transfer {a d : Sym n} {χ : E n → ℂ} {b : ℕ → Sym n}
    (ha : ClassicalExpansion U m a χ b) (hd : IsSymbol U m d)
    (he : Smoothing U (a-d)) : ClassicalExpansion U m d χ b := by
  refine ⟨hd,ha.2.1,ha.2.2.1,fun N hn => ?_⟩
  have e : remainderSym d χ b N = remainderSym a χ b N - (a-d) := by
    funext z
    simp only [remainderSym,Pi.sub_apply]
    abel
  rw [e]
  exact ProperCalculus.symbol_sub (ha.2.2.2 N hn) (he (m-N)) le_rfl le_rfl

theorem PrincipalAt.unique {K : Kernel U} {x ξ : E n} {c d : ℂ}
    (hc : PrincipalAt K m x ξ c) (hd : PrincipalAt K m x ξ d) (hn : ξ ≠ 0) : c = d := by
  obtain ⟨W,a,b,hx,ha,⟨χ,p,hp,ep⟩,rfl⟩ := hc
  obtain ⟨V,f,g,hy,hf,⟨ψ,q,hq,eq⟩,rfl⟩ := hd
  have hq' := expansion_mono hq (inf_le_right (a := W))
  have hp' := expansion_transfer (expansion_mono hp (inf_le_left (b := V))) hq'.1
    (local_diff ha hf)
  rw [ep x hx ξ hn,eq x hy ξ hn]
  exact C01_01.unique_coefficients hp' hq' 0 x ⟨hx,hy⟩ ξ hn

lemma left_restrict {K : Kernel U} {a : Sym n} (ha : HasLocalLeftSymbol W m K a)
    (h : V ≤ U) : HasLocalLeftSymbol (W ⊓ V) m (restrictK K h) a := by
  obtain ⟨L,⟨_,e⟩,hl⟩ := left_mono ha (inf_le_left (b := V))
  exact ⟨L,⟨inf_le_right,fun φ => by rw [restrictK_apply,← e]; rfl⟩,hl⟩

lemma principal_restrict {K : Kernel U} {x ξ : E n} {c : ℂ}
    (hc : PrincipalAt K m x ξ c) (h : V ≤ U) (hx : x ∈ V) :
    PrincipalAt (restrictK K h) m x ξ c := by
  obtain ⟨W,a,b,hw,ha,⟨χ,p,hp,ep⟩,rfl⟩ := hc
  exact ⟨W ⊓ V,a,b,⟨hw,hx⟩,left_restrict ha h,
    ⟨χ,p,expansion_mono hp inf_le_left,fun _ hy => ep _ hy.1⟩,rfl⟩

lemma classical_restrict {K : Kernel U} (hk : IsClassicalPsi m K) (h : V ≤ U) :
    IsClassicalPsi m (restrictK K h) := by
  obtain ⟨⟨⟨k,hk,ek⟩,hp⟩,hc⟩ := hk
  have ho : off V ⊆ off U := fun _ hz => ⟨⟨h hz.1.1,h hz.1.2⟩,hz.2⟩
  refine ⟨⟨⟨k,hk.mono ho,fun φ hs => ?_⟩,?_⟩,?_⟩
  · rw [restrictK_apply]
    exact ek _ (hs.trans ho)
  · intro x hx
    obtain ⟨W,hw,L,⟨_,e⟩,p,hp,ep⟩ := hp x (h hx)
    have l : W ⊓ V ≤ W := inf_le_left
    refine ⟨W ⊓ V,⟨hw,hx⟩,restrictK L l,⟨inf_le_right,fun φ => ?_⟩,p,
      ⟨(W ⊓ V).isOpen,hp.2.1.mono (Set.prod_mono l (Set.prod_mono l Set.Subset.rfl)),
      fun X hx hx' Y hy => hp.2.2 X (hx.trans l) hx' Y (hy.trans l)⟩,?_⟩
    · rw [restrictK_apply,restrictK_apply,← e]
      rfl
    · intro χ hχ φ
      rw [restrictK_apply]
      exact ep χ hχ (extendKernelTest l φ)
  · intro x hx
    obtain ⟨W,hw,a,ha,χ,b,hb⟩ := hc x (h hx)
    exact ⟨W ⊓ V,⟨hw,hx⟩,a,left_restrict ha h,χ,b,expansion_mono hb inf_le_left⟩

def ov (A : SmoothAtlas n) (i j : A.Index) : Opens (E n) :=
  ⟨overlap A i j,(A.chart j).symm.continuousOn.isOpen_inter_preimage
    (A.chart j).open_target (A.chart i).open_source⟩

lemma ov_le (i j : A.Index) : ov A i j ≤ patch A j := fun _ h => h.1

lemma ov_map (i j : A.Index) : Set.MapsTo (transition A i j) (ov A i j) (ov A j i) := by
  intro t ht
  refine ⟨(A.chart i).map_source ht.2,?_⟩
  unfold transition
  rw [Set.mem_preimage,(A.chart i).left_inv ht.2]
  exact (A.chart j).map_target ht.1

lemma ov_inv (i j : A.Index) (t) (ht : t ∈ ov A i j) :
    transition A j i (transition A i j t) = t := by
  unfold transition
  rw [(A.chart i).left_inv ht.2,(A.chart j).right_inv ht.1]

def chartChange (A : SmoothAtlas n) (i j : A.Index) : SmoothChart (ov A j i) (ov A i j) :=
  ⟨transition A i j,transition A j i,ov_map i j,ov_map j i,ov_inv i j,ov_inv j i,
    A.smooth i j,A.smooth j i⟩

lemma dual_chart (F : SmoothChart U V) {t} (ht : t ∈ V) :
    dualInv (fderiv ℝ F.toFun t) = ContinuousLinearMap.adjoint
      (fderiv ℝ F.invFun (F.toFun t)) := by
  have he : F.invFun ∘ F.toFun =ᶠ[𝓝 t] id := by
    filter_upwards [V.isOpen.mem_nhds ht] with y hy using F.left_inv y hy
  have hd := ((F.symm.hasFDerivAt (F.mapsTo ht)).comp t (F.hasFDerivAt ht)).fderiv
  change fderiv ℝ (F.invFun ∘ F.toFun) t = _ at hd
  rw [he.fderiv_eq,fderiv_id] at hd
  have e := congrArg (ContinuousLinearMap.adjoint (𝕜 := ℝ)) hd.symm
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at e
  obtain ⟨g,hg⟩ := adjoint_equiv (fderiv ℝ F.toFun t) (F.symm.inv_det_ne_zero ht)
  unfold dualInv
  rw [← hg,ContinuousLinearMap.inverse_equiv]
  rw [← hg] at e
  ext x : 1
  apply g.injective
  exact (g.apply_symm_apply x).trans (DFunLike.congr_fun e x).symm

def ovKernel (K : BundleKernel B B) (i j : A.Index) : MatrixKernel (ov A i j) 1 1 :=
  fun a b => restrictK (diagonalKernel K j a b) (ov_le i j)

lemma one_frames (V : Opens (E n)) : Frames V (fun _ => (1 : Mat 1 1)) :=
  ⟨fun _ _ => contDiffOn_const,fun _ _ => by simp⟩

lemma ov_conjugate (hB : IsScalarBundle B) (K : BundleKernel B B) (i j : A.Index) :
    Conjugate false (chartChange A i j) (fun _ => 1) (fun _ => 1)
      (ovKernel K j i) (ovKernel K i j) := by
  obtain ⟨L,hl⟩ := conjugate_exists (chartChange A i j) false (one_frames _) (one_frames _)
    (ovKernel K j i)
  suffices ovKernel K i j = L by rwa [this]
  funext a b
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨ψ,hψ,e⟩ := K.glue j j i i a b (extendKernelTest (ov_le i j) φ) φ.tsupport_subset
  obtain ⟨θ,hθ,f⟩ := hl a b φ
  unfold ovKernel
  rw [restrictK_apply,f]
  refine e.trans (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_)
  unfold ovKernel
  rw [restrictK_apply]
  apply congrArg (K.val i i c d)
  apply TestFunction.ext
  intro z
  change ψ c d z = θ c d z
  rw [hψ,hθ]
  by_cases hz : z ∈ kernelDomain (ov A j i)
  · rw [Set.indicator_of_mem (show z ∈ overlap A j i ×ˢ overlap A j i from hz),
      Set.indicator_of_mem hz,hB j i _ hz.1,hB i j _ (ov_map j i hz.2)]
    simp only [inv_one]
    rfl
  · rw [Set.indicator_of_notMem (show z ∉ overlap A j i ×ˢ overlap A j i from hz),
      Set.indicator_of_notMem hz]

lemma global_of_frame (hf : Expected.framePrincipal) : Expected.globalPrincipal := by
  intro n A B hB m K hk
  apply gluePrincipal hk
  rintro x ξ c d ⟨i,hi,_,hc⟩ ⟨j,hj,hn,hd⟩
  have ht : A.chart j x ∈ ov A i j :=
    ⟨(A.chart j).map_source hj,by rwa [Set.mem_preimage,(A.chart j).left_inv hj]⟩
  have hu : A.chart i x ∈ ov A j i :=
    ⟨(A.chart i).map_source hi,by rwa [Set.mem_preimage,(A.chart i).left_inv hi]⟩
  obtain ⟨M,e⟩ := hf (chartChange A i j) (one_frames _) (one_frames _) false m _ _
    (fun a b => classical_restrict (hk.2 i a b) (ov_le j i)) (ov_conjugate hB K i j)
    _ ht _ hn
  have ec := (e 0 0).1 c
  have ed := (e 0 0).2 d
  rw [dual_chart _ ht] at ec
  change PrincipalAt _ _ (transition A i j (A.chart j x))
    (cotangentTransition A i j (A.chart j x) (ξ.coord j hj)) c ↔ _ at ec
  rw [← ξ.glue i j hi hj,show transition A i j (A.chart j x) = A.chart i x by
    unfold transition; rw [(A.chart j).left_inv hj]] at ec
  rw [inv_one,one_mul,mul_one] at ed
  exact (ec.mp (principal_restrict hc (ov_le j i) hu)).trans
    (ed.mp (principal_restrict hd (ov_le i j) ht)).symm

open private pointBound from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01

def ray (m : ℝ) (a : Sym n) (x ξ : E n) (r : ℝ) :=
  (r ^ m : ℝ)⁻¹ • a (x,r • ξ)

lemma ray_small {a : Sym n} (ha : IsSymbol U (m-1) a) {x ξ : E n}
    (hx : x ∈ U) (hξ : ξ ≠ 0) : Tendsto (ray m a x ξ) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := pointBound ha hx
  have hp := norm_pos_iff.mpr hξ
  have lim : Tendsto (fun r : ℝ => rho (r • ξ) / r) atTop (𝓝 ‖ξ‖) := by
    have t : Tendsto (fun r : ℝ => 1 / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have s := ((t.pow 2).add (tendsto_const_nhds (x := ‖ξ‖ ^ 2))).sqrt
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq hp.le] at s
    apply s.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    dsimp [rho]
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    conv_rhs => arg 2; rw [← Real.sqrt_sq hr.le]
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  have t := (tendsto_const_nhds (x := C) |>.mul
    (lim.rpow_const (p := m - 1) (.inl hp.ne'))).div_atTop
    (tendsto_id (α := ℝ) (x := atTop))
  apply squeeze_zero_norm' _ t
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  dsimp only [ray]
  have hrm := Real.rpow_pos_of_pos hr m
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hrm).le,
    Real.div_rpow (by unfold rho; positivity) hr.le,Real.rpow_sub_one hr.ne']
  apply (mul_le_mul_of_nonneg_left (hC (r • ξ)) (inv_pos.mpr hrm).le).trans
  exact le_of_eq (by simp only [id]; field_simp)

lemma ray_principal {K : Kernel U} {a : Sym n} {x ξ : E n} {c : ℂ}
    (ha : HasLocalLeftSymbol W m K a) (hx : x ∈ W) (hξ : ξ ≠ 0)
    (hc : PrincipalAt K m x ξ c) : Tendsto (ray m a x ξ) atTop (𝓝 c) := by
  obtain ⟨V,f,g,hy,hf,⟨χ,b,hb,e⟩,rfl⟩ := hc
  have ⟨_,_,hs,_⟩ := ha
  have hb' := expansion_transfer (expansion_mono hb (inf_le_left (b := W)))
    (sym_mono hs inf_le_right) (local_diff hf ha)
  have hr := hb'.2.2.2 1 Nat.one_pos
  rw [Nat.cast_one] at hr
  have h := (ray_small hr (show x ∈ V ⊓ W from ⟨hy,hx⟩) hξ).add
    (tendsto_const_nhds (x := b 0 (x,ξ)))
  rw [zero_add] at h
  rw [e x hy ξ hξ]
  obtain ⟨R,hR⟩ := hb.2.1.2.2
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ),eventually_gt_atTop (R/‖ξ‖)] with r hr hl
  have he := hR (r • ξ) (by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hξ)).mp hl)
  have eh := (hb.2.2.1 0).1 x hy ξ hξ r hr
  simp only [Nat.cast_zero,sub_zero] at eh
  simp only [ray,remainderSym,Finset.sum_range_one,he,one_mul,eh,smul_sub,
    inv_smul_smul₀ (Real.rpow_pos_of_pos hr m).ne',sub_add_cancel]

lemma common_symbols (hk : EntrywiseKernel (IsClassicalPsi m) K) {x} (hx : x ∈ U) :
    ∃ (W : Opens (E n)) (a : Base n → Mat p q), x ∈ W ∧ ComponentSymbol W m K a ∧
      EntrywiseSym (ClassicalSymbol W m) a := by
  choose W hw a ha hc using fun i j => (hk i j).2 x hx
  let D : Opens (E n) := ⟨⋂ i, ⋂ j, (W i j : Set (E n)),
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (W i j).isOpen⟩
  have hl (i j) : D ≤ W i j := fun _ hy => Set.mem_iInter.mp (Set.mem_iInter.mp hy i) j
  refine ⟨D,fun z i j => a i j z,Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr (hw i),
    fun i j => left_mono (ha i j) (hl i j),?_⟩
  intro i j
  obtain ⟨χ,b,hb⟩ := hc i j
  exact ⟨χ,b,expansion_mono hb (hl i j)⟩

lemma ray_frame {a : Base n → Mat p q} {x ξ : E n} {M : Mat p q}
    (ha : ∀ i j, Tendsto (ray m (fun z => a z i j) x ξ) atTop (𝓝 (M i j)))
    (T : Mat p p) (S : Mat q q) (i j) :
    Tendsto (fun r : ℝ => (r ^ m : ℝ)⁻¹ • (T * a (x,r • ξ) * S) i j)
      atTop (𝓝 ((T * M * S) i j)) := by
  have eq (r : ℝ) : (r ^ m : ℝ)⁻¹ • (T * a (x,r • ξ) * S) i j =
      (T * ((r ^ m : ℝ)⁻¹ • a (x,r • ξ)) * S) i j := by
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply]
  conv => arg 1; ext r; rw [eq r]
  simp only [Matrix.mul_apply,Matrix.smul_apply]
  refine tendsto_finsetSum _ fun d _ => ?_
  refine Tendsto.mul ?_ (tendsto_const_nhds (x := S d j))
  refine tendsto_finsetSum _ fun c _ => ?_
  exact (tendsto_const_nhds (x := T i c)).mul (ha c d)

lemma frame_of_conjugation (hc : Expected.conjugation) : Expected.framePrincipal := by
  intro n p q U V F T S ht hs half m K L hk h t hv ζ hz
  let ξ := dualInv (fderiv ℝ F.toFun t) ζ
  have hn : ξ ≠ 0 := by
    obtain ⟨g,hg⟩ := adjoint_equiv (fderiv ℝ F.toFun t) (F.symm.inv_det_ne_zero hv)
    unfold ξ dualInv
    rw [← hg,ContinuousLinearMap.inverse_equiv]
    exact (map_ne_zero_iff _ g.symm.injective).mpr hz
  choose M₀ hM using fun i j => principal_exists (hk i j) (F.mapsTo hv) ξ
  let M : Mat p q := Matrix.of M₀
  obtain ⟨W,a,hw,ha,_⟩ := common_symbols hk (F.mapsTo hv)
  obtain ⟨_,_,hl,he⟩ := (hc F ht hs half m K (fun i j => (hk i j).1)).2 L h
  obtain ⟨D,b,hd,_,_,hb,eb⟩ := he t hv W a hw ha
  refine ⟨M,fun i j => ⟨fun c => ⟨fun h' => h'.unique (hM i j) hn,fun e => e.symm ▸ hM i j⟩,?_⟩⟩
  obtain ⟨d,hD⟩ := principal_exists (hl hk i j) hv ζ
  have lim := (ray_small (eb i j).2 hd hz).add (ray_principal (hb i j) hd hz hD)
  rw [zero_add] at lim
  have other := ray_frame (a := a) (M := M) (fun i j => ray_principal (ha i j) hw hn (hM i j)) (T t)⁻¹ (S t) i j
  have eq : d = ((T t)⁻¹ * (M : Mat p q) * S t) i j := by
    apply tendsto_nhds_unique lim
    apply other.congr'
    filter_upwards with r
    simp [ray,ξ,map_smul,smul_sub]
  intro c
  rw [← eq]
  exact ⟨fun h' => h'.unique hD hz,fun e => e.symm ▸ hD⟩

lemma jac_inv (F : SmoothChart U V) {t} (ht : t ∈ V) :
    |(fderiv ℝ F.toFun t).det| * F.inverseJacobian (F.toFun t) = 1 := by
  have he : (F.symm.comp F).invFun =ᶠ[𝓝 t] id := by
    filter_upwards [V.isOpen.mem_nhds ht] with y hy using F.left_inv y hy
  change F.symm.inverseJacobian t * F.inverseJacobian (F.symm.invFun t) = 1
  rw [← F.symm.inverseJacobian_comp F ht,SmoothChart.inverseJacobian,he.fderiv_eq]
  exact SmoothChart.inverseJacobian_refl V t

lemma density_cancel (F : SmoothChart U V) (half : Bool) {z : Base n} (hz : z ∈ kernelDomain V) :
    jacPair F z * invDensity F half (squareMap F z) = jac half F.toFun z := by
  have hx := jac_inv F hz.1
  have hy := jac_inv F hz.2
  cases half
  · change |(fderiv ℝ F.toFun z.1).det| * |(fderiv ℝ F.toFun z.2).det| * F.inverseJacobian (F.toFun z.1) = |(fderiv ℝ F.toFun z.2).det|
    rw [mul_right_comm,hx,one_mul]
  · have h : jacPair F z * (F.inverseJacobian (F.toFun z.1) *
        F.inverseJacobian (F.toFun z.2)) = 1 := by
      unfold jacPair
      rw [mul_mul_mul_comm,hx,hy,one_mul]
    have hp : 0 ≤ jacPair F z := by unfold jacPair; positivity
    change jacPair F z * Real.sqrt (F.inverseJacobian (F.toFun z.1) *
      F.inverseJacobian (F.toFun z.2)) = Real.sqrt |(fderiv ℝ F.toFun z.1).det * (fderiv ℝ F.toFun z.2).det|
    rw [abs_mul]
    change _ = Real.sqrt (jacPair F z)
    conv_lhs => lhs; rw [← Real.sqrt_sq hp]
    rw [← Real.sqrt_mul (sq_nonneg _),sq,mul_assoc,h,mul_one]

/-- Uniqueness part of the kernel theorem on a product of opens. -/
def TensorDetermines (n : ℕ) : Prop :=
  ∀ {W : Opens (E n)} (K L : Kernel W),
    (∀ u v, kernelAction K u v = kernelAction L u v) → K = L

lemma local_left_of_action (det : TensorDetermines n) {Q : Kernel V} {b : Sym n}
    (hw : W ≤ V) (hb : IsSymbol W m b)
    (e : ∀ u v : TestSpace V, tsupport u ⊆ W → tsupport v ⊆ W →
      kernelAction Q u v = testPairing (Op b u) v) :
    HasLocalLeftSymbol W m Q b := by
  obtain ⟨R,hR,_⟩ := KernelLimit.distributionLimit (KernelLimit.leftAmplitude hb)
  have he : restrictK Q hw = R := by
    apply det
    intro u v
    rw [KernelLimit.agreement hb hR]
    let ext (w : TestSpace W) : TestSpace V :=
      ⟨w,w.contDiff,w.hasCompactSupport,w.tsupport_subset.trans hw⟩
    unfold kernelAction
    rw [restrictK_apply]
    exact e (ext u) (ext v) u.tsupport_subset v.tsupport_subset
  refine ⟨R,⟨hw,fun φ => ?_⟩,hb,R,hR,0,contDiffOn_const,?_⟩
  · rw [← restrictK_apply,he]
  · intro φ
    simp [kernelPairing]

lemma local_left_of_amplitude (det : TensorDetermines n) {Q : Kernel V} {a : Amplitude n}
    (ha : IsAmplitude V m a) (hq : IsAmplitudeKernel a Q)
    (hc : IsCompact (closure (W : Set (E n)))) (hw : closure (W : Set (E n)) ⊆ V)
    (d : Sym n) (hd : ∀ x ∈ W, ∀ ξ, a (x,x,ξ) = d (x,ξ)) :
    ∃ b, HasLocalLeftSymbol W m Q b ∧ b ∈ LeadingSymbol W m d ∧
      (ClassicalAmplitude V m a → ClassicalSymbol W m b) := by
  obtain ⟨p,hb,_,hcl,e⟩ := local_leading ha hq W hc hw d hd
  refine ⟨symbol p,local_left_of_action det (subset_closure.trans hw) hb.1 e,hb,?_⟩
  intro h
  obtain ⟨χ,f,hf⟩ := hcl h
  exact ⟨χ,f,expansion_mono (U := ⊤) hf le_top⟩

lemma psi_left (det : TensorDetermines n) {Q : Kernel U} (hq : IsPsi m Q)
    {x} (hx : x ∈ U) : ∃ W a, x ∈ W ∧ HasLocalLeftSymbol W m Q a := by
  obtain ⟨V,hv,L,⟨h,e⟩,p,hp,hl⟩ := hq.2 x hx
  obtain ⟨C,hc,hi,hs⟩ := exists_compact_between (isCompact_singleton (x := x))
    V.isOpen (Set.singleton_subset_iff.mpr hv)
  let W : Opens (E n) := ⟨interior C,isOpen_interior⟩
  have hcw : closure (W : Set (E n)) ⊆ C := closure_minimal interior_subset hc.isClosed
  obtain ⟨a,⟨R,⟨hr,er⟩,ha⟩,_⟩ := local_left_of_amplitude det hp hl
    (W := W) (hc.of_isClosed_subset isClosed_closure hcw) (hcw.trans hs)
    (fun z => p (z.1,z.1,z.2)) (fun _ _ _ => rfl)
  refine ⟨W,a,hi rfl,R,⟨hr.trans h,fun φ => ?_⟩,ha⟩
  rw [← er,← e]
  rfl

section PullLinear
open WithSeminorms
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O : Opens X} {P : Opens Y}

def pullLinear (e : X ≃L[ℝ] Y) (he : Set.MapsTo e.symm P O)
    (φ : TestFunction P ℂ ⊤) : TestFunction O ℂ ⊤ :=
  ⟨φ ∘ e,φ.contDiff.comp e.contDiff,φ.hasCompactSupport.comp_homeomorph e.toHomeomorph,by
    intro x hx
    have h : e x ∈ tsupport φ := tsupport_comp_subset_preimage φ e.continuous hx
    simpa using he (φ.tsupport_subset h)⟩

def pullLinearCLM (e : X ≃L[ℝ] Y) (he : Set.MapsTo e.symm P O) :
    TestFunction P ℂ ⊤ →L[ℂ] TestFunction O ℂ ⊤ := by
  refine TestFunction.mkCLM ℂ (pullLinear e he) (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro D hD
  let J : Compacts X := ⟨e.symm '' (D : Set Y),D.isCompact.image e.symm.continuous⟩
  have hj : (J : Set X) ⊆ O := Set.image_subset_iff.mpr (he.mono_left hD)
  let A : ContDiffMapSupportedIn Y ℂ ⊤ D →ₗ[ℂ] ContDiffMapSupportedIn X ℂ ⊤ J :=
    { toFun := fun f => ⟨f ∘ e,f.contDiff.comp e.contDiff,by
        intro x hx
        exact f.zero_on_compl (fun h => hx ⟨e x,h,e.symm_apply_apply x⟩)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  suffices Continuous A from (TestFunction.ofSupportedInCLM ℂ hj).continuous.comp this
  refine continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ..)
    (ContDiffMapSupportedIn.withSeminorms ..) _ (.of_real fun i =>
      ⟨{i},‖e.toContinuousLinearMap‖ ^ i, fun f => ?_⟩)
  rw [Finset.sup_singleton]
  apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ (by positivity) i (A f)).2
  intro x _
  change ‖iteratedFDeriv ℝ i (f ∘ e.toContinuousLinearMap) x‖ ≤ _
  rw [e.toContinuousLinearMap.iteratedFDeriv_comp_right f.contDiff x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ) (by positivity)

end PullLinear

lemma fourier_detect {u : DistributionSpace U} {χ : TestSpace U}
    (h : ∀ ξ, localizedFourier u χ ξ = 0) (φ : SchwartzTests n) : u (cutTest χ φ) = 0 := by
  obtain ⟨T,e,hT⟩ := localized u χ
  have ht : fourierDual T = 0 := by
    ext ψ
    rw [(hT ψ).2]
    simp [h]
  rw [← e,← ((TemperedTransform.dual n).2.2 T).1,ht]
  rfl

open JointAnalysis.AN11.Expected (planeWaveValue)

lemma wave_split {d : ℕ} (e : Base n ≃L[ℝ] E d) (ξ : E d) (x y : E n) :
    let w := planeWaveValue (WithLp.toLp 2 (fun j => (ξ j : ℂ)))
    w.val (e (x,y)) = w.val (e (x,0)) * w.val (e (0,y)) := by
  change Complex.exp _ = Complex.exp _ * Complex.exp _
  rw [← Complex.exp_add,show e (x,y) = e (x,0) + e (0,y) by rw [← map_add]; simp]
  simp only [PiLp.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib,mul_add]

theorem tensorDetermines (n : ℕ) : TensorDetermines n := by
  intro W K L h
  let e : Base n ≃L[ℝ] E (n+n) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Base,E,Module.finrank_prod])
  let O : Opens (E (n+n)) :=
    ⟨e.symm ⁻¹' (kernelDomain W : Set _),(kernelDomain W).isOpen.preimage e.symm.continuous⟩
  have he : Set.MapsTo e.symm O (kernelDomain W) := fun _ hx => hx
  have hi : Set.MapsTo e (kernelDomain W) O := by
    intro x hx
    change e.symm (e x) ∈ kernelDomain W
    rwa [e.symm_apply_apply]
  let u : DistributionSpace O := (K-L).comp (pullLinearCLM e he)
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨a,ha⟩ := ProperAction.compact_cutoff (U := W)
    (φ.hasCompactSupport.image continuous_fst) (by
      rintro _ ⟨z,hz,rfl⟩
      exact (φ.tsupport_subset hz).1)
  obtain ⟨b,hb⟩ := ProperAction.compact_cutoff (U := W)
    (φ.hasCompactSupport.image continuous_snd) (by
      rintro _ ⟨z,hz,rfl⟩
      exact (φ.tsupport_subset hz).2)
  let χ : TestSpace O := pullLinear e.symm hi (kernelTensor a b)
  have χe (z : Base n) : χ (e z) = a z.1 * b z.2 := by
    change kernelTensor a b (e.symm (e z)) = _
    rw [e.symm_apply_apply]
    rfl
  have hu (ξ : E (n+n)) : localizedFourier u χ ξ = 0 := by
    let η := frequencyScale (n+n) ξ
    let w := planeWaveValue (WithLp.toLp 2 (fun j => (η j : ℂ)))
    have hw : ContDiff ℝ ∞ w.val := contDiffOn_univ.mp w.property.1
    let v := P102.U4.coefficientTestProduct
      ⟨fun x => w.val (e (x,0)),(hw.comp (e.contDiff.comp
        (contDiff_id.prodMk contDiff_const))).contDiffOn⟩ a
    let s := P102.U4.coefficientTestProduct
      ⟨fun y => w.val (e (0,y)),(hw.comp (e.contDiff.comp
        (contDiff_const.prodMk contDiff_id))).contDiffOn⟩ b
    let ψ := P102.U4.coefficientTestProduct
      ⟨w.val,hw.contDiffOn⟩ χ
    change (K-L) (pullLinear e he ψ) = 0
    have eq : pullLinear e he ψ = kernelTensor v s := by
      ext z
      change w.val (e z) * χ (e z) =
        w.val (e (z.1,0)) * a z.1 * (w.val (e (0,z.2)) * b z.2)
      rw [χe,show w.val (e z) = _ from wave_split e η z.1 z.2]
      ring
    rw [eq,sub_apply]
    exact sub_eq_zero.mpr (h s v)
  let ψ := pullLinear e.symm hi φ
  have hz := fourier_detect hu (ψ.hasCompactSupport.toSchwartzMap ψ.contDiff)
  change (K-L) (pullLinear e he (cutTest χ _)) = 0 at hz
  have eq : pullLinear e he (cutTest χ (ψ.hasCompactSupport.toSchwartzMap ψ.contDiff)) = φ := by
    ext z
    change φ (e.symm (e z)) * χ (e z) = φ z
    rw [e.symm_apply_apply,χe]
    by_cases hφ : z ∈ tsupport φ
    · rw [(ha _ ⟨z,hφ,rfl⟩).self_of_nhds,(hb _ ⟨z,hφ,rfl⟩).self_of_nhds,one_mul,mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hφ,zero_mul]
  rw [eq,sub_apply] at hz
  exact sub_eq_zero.mp hz

def moved (F : SmoothChart U V) (r k : Base n → ℂ) (z : Base n) :=
  (jacPair F z : ℂ) * k (squareMap F z) * r (squareMap F z)

lemma move_smooth {r k : Base n → ℂ} (hr : ContDiffOn ℝ ∞ r (kernelDomain U))
    (hk : ContDiffOn ℝ ∞ k (kernelDomain W)) (hd : D ≤ V) (hm : Set.MapsTo F.toFun D W) :
    ContDiffOn ℝ ∞ (moved F r k) (kernelDomain D) := by
  have hh : kernelDomain D ≤ kernelDomain V := Set.prod_mono hd hd
  exact (((Complex.ofRealCLM.contDiff.comp_contDiffOn (jacPair_smooth F)).mono hh).mul
    (hk.comp ((square_smooth F).mono hh) (fun _ hz => ⟨hm hz.1,hm hz.2⟩))).mul
    ((hr.comp (square_smooth F) (fun _ hz => square_mem hz)).mono hh)

lemma pairing_sum {g : Fin p → Fin q → Base n → ℂ}
    (hg : ∀ i j, ContinuousOn (g i j) (kernelDomain D)) (φ : KernelTest D) :
    kernelPairing (fun z => ∑ i, ∑ j, g i j z) φ =
      ∑ i, ∑ j, kernelPairing (g i j) φ := by
  have hint (i j) : Integrable (fun z => g i j z * φ z)
      ((euclideanVolume n).prod (euclideanVolume n)) := by
    change Integrable (fun z => g i j z * φ z) (volume : Measure (Base n))
    refine Continuous.integrable_of_hasCompactSupport ?_ φ.hasCompactSupport.mul_left
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ kernelDomain D
    · exact ((hg i j).continuousAt ((kernelDomain D).isOpen.mem_nhds hz)).mul
        φ.continuous.continuousAt
    · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
        (show z ∉ tsupport φ from fun h => hz (φ.tsupport_subset h))] with w hw
      simp [hw]
  simp only [kernelPairing,Finset.sum_mul]
  rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ (fun d _ => hint c d))]
  exact Finset.sum_congr rfl fun c _ => integral_finsetSum _ (fun d _ => hint c d)

def leftCut (a : Base n → Mat p q) (χ : E n → ℂ) (ε : ℝ) (c : Fin p) (d : Fin q) :=
  cutoffKernel (KernelLimit.left (fun z => a z c d)) χ ε

set_option maxHeartbeats 800000 in
lemma frame_original {a : Base n → Mat p q} (ha : EntrywiseSym (IsSymbol W m) a)
    (half : Bool) (T : E n → Mat p p) (S : E n → Mat q q) (i j)
    {χ : E n → ℂ} (hc : FrequencyCutoff χ) {ε : ℝ} (he : ε ≠ 0)
    {z : Base n} (hz : z ∈ kernelDomain V) (hw : F.toFun z.1 ∈ W) :
    original F.toFun (framed half F.toFun a T S i j) χ ε z =
      ∑ c, ∑ d, moved F (coefficient F half T S i j c d) (leftCut a χ ε c d) z := by
  let w := squareMap F z
  let v := fun ξ => Complex.exp (Complex.I * (dot (w.1-w.2) ξ : ℂ))
  let g := fun (c : Fin p) (d : Fin q) (ξ : E n) =>
    v ξ * ((T z.1)⁻¹ i c * a (w.1,ξ) c d * S z.2 d j * (jac half F.toFun z : ℂ) * χ (ε • ξ))
  have hg (c d) : Integrable (g c d) (euclideanVolume n) := by
    have ca : Continuous (fun ξ => a (w.1,ξ) c d) :=
      (ha c d).2.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨hw,trivial⟩)
    have cv : Continuous v := by unfold v dot; fun_prop
    have cc := hc.1.continuous
    have cs : HasCompactSupport (fun ξ : E n => χ (ε • ξ)) :=
      hc.2.1.comp_homeomorph (Homeomorph.smulOfNeZero ε he)
    unfold euclideanVolume
    apply Continuous.integrable_of_hasCompactSupport
    · unfold g
      refine cv.mul (Continuous.mul ?_ (cc.comp (show Continuous (fun ξ : E n => ε • ξ) by fun_prop)))
      exact ((continuous_const.mul ca).mul continuous_const).mul continuous_const
    · unfold g
      apply HasCompactSupport.mul_left
      apply HasCompactSupport.mul_left
      exact cs
  have eq (ξ : E n) :
      v ξ * (framed half F.toFun a T S i j z ξ * χ (ε • ξ)) = ∑ c, ∑ d, g c d ξ := by
    simp only [framed,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    rfl
  unfold original inverseFourier
  change _ * (∫ ξ, v ξ * (framed half F.toFun a T S i j z ξ * χ (ε • ξ)) ∂euclideanVolume n) = _
  simp_rw [eq]
  rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ (fun d _ => hg c d)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ (fun d _ => hg c d),Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have e : (∫ ξ, g c d ξ ∂euclideanVolume n) =
      ((T z.1)⁻¹ i c * S z.2 d j * (jac half F.toFun z : ℂ)) *
      ∫ ξ, v ξ * (a (w.1,ξ) c d * χ (ε • ξ)) ∂euclideanVolume n := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ξ
    unfold g
    ring
  rw [e,← density_cancel F half hz,Complex.ofReal_mul]
  unfold moved coefficient
  rw [show F.invFun (squareMap F z).1 = z.1 from F.left_inv _ hz.1,
    show F.invFun (squareMap F z).2 = z.2 from F.left_inv _ hz.2]
  unfold leftCut cutoffKernel KernelLimit.left inverseFourier
  dsimp only [v,w]
  ring

lemma moved_limit {Q : Kernel U} {a : Sym n} (ha : HasLocalLeftSymbol W m Q a)
    (hd : D ≤ V) (hm : Set.MapsTo F.toFun D W)
    {r : Base n → ℂ} (hr : ContDiffOn ℝ ∞ r (kernelDomain U)) :
    ∃ k : Base n → ℂ, ContDiffOn ℝ ∞ k (kernelDomain D) ∧
      ∀ χ, FrequencyCutoff χ → ∀ φ : KernelTest D,
        Tendsto (fun ε => kernelPairing (moved F r (cutoffKernel (KernelLimit.left a) χ ε)) φ)
          (𝓝[>] 0) (𝓝 (Q (moveTest F hr (extendKernelTest hd φ)) - kernelPairing k φ)) := by
  obtain ⟨R,⟨hw,e⟩,_,A,hA,k,hk,ek⟩ := ha
  refine ⟨moved F r k,move_smooth hr hk hd hm,fun χ hc φ => ?_⟩
  let ψ := moveTest F hr (extendKernelTest hd φ)
  have hψ : tsupport ψ ⊆ kernelDomain W := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := move_support F r (extendKernelTest hd φ) hz
    exact ⟨hm (φ.tsupport_subset hy).1,hm (φ.tsupport_subset hy).2⟩
  let θ : KernelTest W := ⟨ψ,ψ.contDiff,ψ.hasCompactSupport,hψ⟩
  have eq : Q ψ - kernelPairing (moved F r k) φ = A θ := by
    have eh : Q ψ = R θ := e θ
    have em : kernelPairing (moved F r k) φ = kernelPairing k θ :=
      (moved_pair F r k (extendKernelTest hd φ) ψ rfl).symm
    rw [eh,em,← ek,sub_apply,sub_sub_cancel]
  rw [eq]
  apply (hA χ hc θ).congr'
  filter_upwards with ε
  exact moved_pair F r _ (extendKernelTest hd φ) ψ rfl

lemma component_sym {a : Base n → Mat p q} (ha : ComponentSymbol W m K a) :
    EntrywiseSym (IsSymbol W m) a := by
  intro c d
  obtain ⟨_,_,h,_⟩ := ha c d
  exact h

lemma paired_original {a : Base n → Mat p q} (ha : EntrywiseSym (IsSymbol W m) a)
    (hd : D ≤ V) (hm : Set.MapsTo F.toFun D W)
    (ht : Frames V T) (hs : Frames V S) (half : Bool) (i j)
    {χ : E n → ℂ} (hc : FrequencyCutoff χ) {ε : ℝ} (he : ε ≠ 0) (φ : KernelTest D) :
    kernelPairing (original F.toFun (framed half F.toFun a T S i j) χ ε) φ =
      ∑ c, ∑ d, kernelPairing (moved F (coefficient F half T S i j c d)
        (leftCut a χ ε c d)) φ := by
  let g := fun c d => moved F (coefficient F half T S i j c d) (leftCut a χ ε c d)
  have hh : kernelDomain D ≤ kernelDomain V := Set.prod_mono hd hd
  have hg (c d) : ContinuousOn (g c d) (kernelDomain D) := by
    have hk : ContinuousOn (leftCut a χ ε c d) (kernelDomain W) :=
      fun _ hz => (KernelLimit.cutoff_d (KernelLimit.leftAmplitude (ha c d)).2.1
        hc he hz).1.continuousAt.continuousWithinAt
    exact (((Complex.ofRealCLM.contDiff.comp_contDiffOn (jacPair_smooth F)).continuousOn.mono hh).mul
      (hk.comp ((square_cont F).mono hh) (fun _ hz => ⟨hm hz.1,hm hz.2⟩))).mul
      (((coefficient_smooth F half ht hs i j c d).comp (square_smooth F)
        (fun _ hz => square_mem hz)).continuousOn.mono hh)
  refine Eq.trans ?_ (pairing_sum hg φ)
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport φ
  · exact congrArg (· * φ z) (frame_original ha half T S i j hc he (hh (φ.tsupport_subset hz))
      (hm (φ.tsupport_subset hz).1))
  · simp [image_eq_zero_of_notMem_tsupport hz]

lemma Conjugate.on_patch (h : Conjugate half F T S K L)
    (ht : Frames V T) (hs : Frames V S) {a : Base n → Mat p q}
    (ha : ComponentSymbol W m K a) (hd : D ≤ V) (hm : Set.MapsTo F.toFun D W)
    (i j) (hl : ControlledLimit D F.toFun (framed half F.toFun a T S i j)) :
    ∃ Q : Kernel D, IsAmplitudeKernel (transport F.toFun (framed half F.toFun a T S i j)) Q ∧
      IsSmoothingKernel (restrictK (L i j) hd - Q) := by
  obtain ⟨Q,hQ,hlim⟩ := hl
  choose k hk ek using fun c d => moved_limit (ha c d) hd hm
    (coefficient_smooth F half ht hs i j c d)
  refine ⟨Q,hQ,fun z => ∑ c, ∑ d, k c d z,
    ContDiffOn.sum (fun c _ => ContDiffOn.sum (fun d _ => hk c d)),?_⟩
  intro φ
  obtain ⟨χ,hχ⟩ := KernelLimit.exists_cutoff n
  have H := tendsto_finsetSum Finset.univ fun c _ =>
    tendsto_finsetSum Finset.univ fun d _ => ek c d χ hχ φ
  have e := tendsto_nhds_unique (hlim χ hχ φ).1 (H.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact (paired_original (component_sym ha) hd hm ht hs half i j hχ
      (ne_of_gt he) φ).symm))
  rw [sub_apply,restrictK_apply,h.apply i j _ ht hs,e,pairing_sum
    (fun c d => (hk c d).continuousOn) φ]
  simp only [Finset.sum_sub_distrib,sub_sub_cancel]

lemma left_of_smooth_error {Q : Kernel D} {R : Kernel V} (hd : D ≤ V)
    (he : IsSmoothingKernel (restrictK R hd - Q)) {b : Sym n}
    (hb : HasLocalLeftSymbol W m Q b) : HasLocalLeftSymbol W m R b := by
  obtain ⟨A,⟨hw,e⟩,hs,B,hB,hAB⟩ := hb
  have hRA : IsSmoothingKernel (restrictK R (hw.trans hd) - A) := by
    obtain ⟨k,hk,ek⟩ := he
    refine ⟨k,hk.mono (Set.prod_mono hw hw),fun φ => ?_⟩
    have eq := ek (extendKernelTest hw φ)
    rw [sub_apply,restrictK_apply,e] at eq
    rw [sub_apply,restrictK_apply]
    exact eq
  refine ⟨_,⟨hw.trans hd,fun φ => (restrictK_apply R _ φ).symm⟩,hs,B,hB,?_⟩
  have hz : IsSmoothingKernel (0 : Kernel W) :=
    ⟨0,contDiffOn_const,fun φ => by simp [kernelPairing]⟩
  have eq := ProperCalculus.smoothing_sub hRA (ProperCalculus.smoothing_sub hz hAB)
  rw [zero_sub,sub_neg_eq_add,sub_add_sub_cancel] at eq
  exact eq

open private realized_add from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction in
lemma psi_of_left {Q : Kernel U} (ho : SmoothOffDiagonal Q)
    (hl : ∀ x ∈ U, ∃ W a, x ∈ W ∧ HasLocalLeftSymbol W m Q a) : IsPsi m Q := by
  refine ⟨ho,fun x hx => ?_⟩
  obtain ⟨W,a,hw,L,⟨h,e⟩,ha,A,hA,hs⟩ := hl x hx
  obtain ⟨V,hv,R,⟨v,f⟩,p,hp,hR⟩ := (ProperCalculus.psi_of_smooth hs m).2 x hw
  have hB : IsAmplitudeKernel (KernelLimit.left a) (restrictK A v) := by
    intro χ hc φ
    rw [restrictK_apply]
    exact hA χ hc (extendKernelTest v φ)
  refine ⟨V,hv,R + restrictK A v,⟨v.trans h,fun φ => ?_⟩,
    realized_add ⟨p,hp,hR⟩ ⟨_,KernelLimit.leftAmplitude (sym_mono ha v),hB⟩⟩
  rw [add_apply,restrictK_apply,← f,sub_apply,sub_add_cancel,← e]
  rfl

lemma common_psi (hk : EntrywiseKernel (IsPsi m) K) {x} (hx : x ∈ U) :
    ∃ (W : Opens (E n)) (a : Base n → Mat p q), x ∈ W ∧ ComponentSymbol W m K a := by
  choose W a hw ha using fun i j => psi_left (tensorDetermines n) (hk i j) hx
  let D : Opens (E n) := ⟨⋂ i, ⋂ j, (W i j : Set (E n)),
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (W i j).isOpen⟩
  have hl (i j) : D ≤ W i j := fun _ hy => Set.mem_iInter.mp (Set.mem_iInter.mp hy i) j
  exact ⟨D,fun z i j => a i j z,Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr (hw i),
    fun i j => left_mono (ha i j) (hl i j)⟩

/-- One smaller chart works for every entry and for all expansion orders. -/
lemma Conjugate.symbols (h : Conjugate half F T S K L)
    (ht : Frames V T) (hs : Frames V S) {t : E n} (hv : t ∈ V)
    {a : Base n → Mat p q} (hw : F.toFun t ∈ W) (ha : ComponentSymbol W m K a) :
    ∃ (B : Opens (E n)) (b : Base n → Mat p q), t ∈ B ∧ B ≤ V ∧ Set.MapsTo F.toFun B W ∧
      ComponentSymbol B m L b ∧
      (∀ i j, (fun z => b z i j) ∈ LeadingSymbol B m (fun z =>
        ((T z.1)⁻¹ * a (F.toFun z.1,dualInv (fderiv ℝ F.toFun z.1) z.2) * S z.1) i j)) ∧
      (EntrywiseSym (ClassicalSymbol W m) a → EntrywiseSym (ClassicalSymbol B m) b) := by
  have ho := F.smooth.continuousOn.isOpen_inter_preimage V.isOpen W.isOpen
  obtain ⟨D,hD,sub,patch⟩ := Coordinate.patches ho (F.smooth.mono Set.inter_subset_left)
    t ⟨hv,hw⟩ (F.symm.inv_det_ne_zero hv)
  have hd : D ≤ V := fun _ hz => (sub hz).1
  have hm : Set.MapsTo F.toFun D W := fun _ hz => (sub hz).2
  obtain ⟨C,hc,hi,hsub⟩ := exists_compact_between (isCompact_singleton (x := t))
    D.isOpen (Set.singleton_subset_iff.mpr hD)
  let B : Opens (E n) := ⟨interior C,isOpen_interior⟩
  have hcb : closure (B : Set (E n)) ⊆ C := closure_minimal interior_subset hc.isClosed
  have hbd : B ≤ D := interior_subset.trans hsub
  have entry (i j) : ∃ b, HasLocalLeftSymbol B m (L i j) b ∧
      b ∈ LeadingSymbol B m (fun z =>
        ((T z.1)⁻¹ * a (F.toFun z.1,dualInv (fderiv ℝ F.toFun z.1) z.2) * S z.1) i j) ∧
      (EntrywiseSym (ClassicalSymbol W m) a → ClassicalSymbol B m b) := by
    obtain ⟨⟨hp,hcl,hl⟩,diag⟩ := Coordinate.frameLaw patch hm (component_sym ha)
      (fun c d => (ht.1 c d).mono hd) (fun c d => (hs.1 c d).mono hd)
      (fun x hx => ⟨ht.2 x (hd hx),hs.2 x (hd hx)⟩) half i j
    obtain ⟨Q,hQ,he⟩ := h.on_patch ht hs ha hd hm i j hl
    obtain ⟨b,hb,hle,hclass⟩ := local_left_of_amplitude (tensorDetermines n) hp hQ
      (W := B) (hc.of_isClosed_subset isClosed_closure hcb) (hcb.trans hsub)
      (fun z => ((T z.1)⁻¹ * a (F.toFun z.1,dualInv (fderiv ℝ F.toFun z.1) z.2) *
        S z.1) i j) (fun x hx => diag x (hbd hx))
    exact ⟨b,left_of_smooth_error hd he hb,hle,fun h' => hclass (hcl h')⟩
  choose b hb he hcl using entry
  exact ⟨B,fun z i j => b i j z,hi rfl,hbd.trans hd,hm.mono_left hbd,hb,he,
    fun hc i j => hcl i j hc⟩

theorem conjugation : Expected.conjugation := by
  intro n p q U V F T S ht hs half m K hk
  refine ⟨conjugate_exists F half ht hs K,fun L h => ?_⟩
  have hoff := h.offDiagonal ht hs (fun i j => (hk i j).1)
  have hp : EntrywiseKernel (IsPsi m) L := by
    intro i j
    apply psi_of_left (hoff i j)
    intro t hv
    obtain ⟨W,a,hw,ha⟩ := common_psi hk (F.mapsTo hv)
    obtain ⟨B,b,hb,_,_,hl,_⟩ := h.symbols ht hs hv hw ha
    exact ⟨B,_,hb,hl i j⟩
  refine ⟨hp,h.proper,?_,?_⟩
  · intro hc i j
    refine ⟨hp i j,fun t hv => ?_⟩
    obtain ⟨W,a,hw,ha,hcl⟩ := common_symbols hc (F.mapsTo hv)
    obtain ⟨B,b,hb,_,_,hl,_,hc'⟩ := h.symbols ht hs hv hw ha
    exact ⟨B,hb,_,hl i j,hc' hcl i j⟩
  · intro t hv W a hw ha
    obtain ⟨B,b,hb,hv',hm,hl,he,_⟩ := h.symbols ht hs hv hw ha
    exact ⟨B,b,hb,hv',hm,hl,he⟩

theorem framePrincipal : Expected.framePrincipal := frame_of_conjugation conjugation

theorem globalPrincipal : Expected.globalPrincipal := global_of_frame framePrincipal

end JointExpansions.AN19.Change
