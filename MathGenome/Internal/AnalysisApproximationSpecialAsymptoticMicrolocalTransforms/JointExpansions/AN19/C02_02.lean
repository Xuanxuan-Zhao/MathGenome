import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.OpenVectorKernel
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactComposition
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_01
noncomputable section
open TopologicalSpace MeasureTheory Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.Composition
open ProperCalculus KernelLimit CompactComposition
open private padd from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.AmplitudeClassical
open private realized_zero add_amp from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
variable {n : ℕ} {U V W : Opens (E n)} {m l : ℝ} {a b : Sym n} {K L : Kernel U}

lemma symbol_add (ha : IsSymbol U m a) (hb : IsSymbol U m b) : IsSymbol U m (a+b) := by
  refine ⟨U.isOpen,ha.2.1.add hb.2.1,?_⟩
  intro C hC hc α β
  obtain ⟨A,hA,ea⟩ := ha.2.2 C hC hc α β
  obtain ⟨B,hB,eb⟩ := hb.2.2 C hC hc α β
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro x hx ξ
  unfold mixed
  rw [padd (U.isOpen.prod isOpen_univ) ha.2.1 hb.2.1 _
    (show (x,ξ) ∈ (U : Set _) ×ˢ Set.univ from ⟨hC hx,trivial⟩),Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ea x hx ξ) (eb x hx ξ))

lemma symbol_zero : IsSymbol U m (0 : Sym n) := by
  refine ⟨U.isOpen,contDiffOn_const,fun C _ _ α β => ⟨0,le_rfl,?_⟩⟩
  intro x _ ξ
  have hz (ds : List (E n × E n)) : partials ds (0 : Sym n) = 0 := by
    induction ds with
    | nil => rfl
    | cons v ds ih =>
      funext z
      change fderiv ℝ (partials ds (0 : Sym n)) z v = 0
      rw [ih]
      simp
  simp [mixed,hz]

lemma classical_zero : ClassicalSymbol U m (0 : Sym n) := by
  obtain ⟨χ,hχ,hc,he⟩ := exists_cutoff n
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.exists_norm_le
  refine ⟨1-χ,0,symbol_zero,⟨contDiff_const.sub hχ,?_,R,?_⟩,?_,?_⟩
  · filter_upwards [he] with ξ h using by simp [h]
  · intro ξ h
    simp [image_eq_zero_of_notMem_tsupport (show ξ ∉ tsupport χ from
      fun hξ => (hR ξ hξ).not_gt h)]
  · intro j
    exact ⟨by simp [HomogeneousOn],contDiffOn_const⟩
  · intro N _
    rw [show remainderSym (0 : Sym n) (1-χ) 0 N = 0 by ext z; simp [remainderSym]]
    exact symbol_zero

lemma classical_add (ha : ClassicalSymbol U m a) (hb : ClassicalSymbol U m b) :
    ClassicalSymbol U m (a+b) := by
  obtain ⟨χ,f,hf⟩ := ha
  obtain ⟨ψ,g,hg⟩ := hb
  have hh := C01_01.change_cutoff hg hf.2.1
  refine ⟨χ,f+g,symbol_add hf.1 hh.1,hf.2.1,?_,?_⟩
  · intro j
    refine ⟨?_,(hf.2.2.1 j).2.add (hh.2.2.1 j).2⟩
    intro x hx ξ hξ t ht
    simp only [Pi.add_apply,(hf.2.2.1 j).1 x hx ξ hξ t ht,
      (hh.2.2.1 j).1 x hx ξ hξ t ht,smul_add]
  · intro N hN
    convert symbol_add (hf.2.2.2 N hN) (hh.2.2.2 N hN) using 1
    funext z
    simp only [remainderSym, Pi.add_apply,mul_add,Finset.sum_add_distrib]
    abel

lemma symbol_mono (h : V ≤ U) (ha : IsSymbol U m a) : IsSymbol V m a :=
  ⟨V.isOpen,ha.2.1.mono (Set.prod_mono h Set.Subset.rfl),
    fun C hC => ha.2.2 C (hC.trans h)⟩

lemma classical_mono (h : V ≤ U) (ha : ClassicalSymbol U m a) : ClassicalSymbol V m a := by
  obtain ⟨χ,f,hf,hχ,hj,hN⟩ := ha
  exact ⟨χ,f,symbol_mono h hf,hχ,fun j =>
    ⟨fun x hx => (hj j).1 x (h hx),(hj j).2.mono (Set.prod_mono h Set.Subset.rfl)⟩,
    fun N hn => symbol_mono h (hN N hn)⟩

def restrictKernel (V : Opens (E n)) (K : Kernel U) : Kernel V :=
  K.comp (TestFunction.monoCLM ℂ)

lemma restrict_eval (h : V ≤ U) (φ : KernelTest V) :
    restrictKernel V K φ = K (extendKernelTest h φ) := by
  have hd : kernelDomain V ≤ kernelDomain U := Set.prod_mono h h
  change K _ = K _
  congr 1
  ext z
  change (TestFunction.monoCLM ℂ φ : KernelTest U) z = φ z
  rw [TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,hd⟩]

lemma restrict_amp {p} (h : V ≤ U) (hp : IsAmplitudeKernel p K) :
    IsAmplitudeKernel p (restrictKernel V K) := by
  intro χ hχ φ
  rw [restrict_eval h]
  exact hp χ hχ (extendKernelTest h φ)

lemma restrict_local (h : W ≤ V) (ha : HasLocalLeftSymbol V m K a) :
    HasLocalLeftSymbol W m K a := by
  obtain ⟨A,⟨hv,e⟩,hs,B,hB,f,hf,ef⟩ := ha
  refine ⟨restrictKernel W A,⟨h.trans hv,fun φ => ?_⟩,symbol_mono h hs,
    restrictKernel W B,restrict_amp h hB,f,hf.mono (Set.prod_mono h h),fun φ => ?_⟩
  · rw [restrict_eval h,← e]
    rfl
  · rw [sub_apply,restrict_eval h,restrict_eval h]
    exact ef (extendKernelTest h φ)

lemma pairing_add {S : Set (E n × E n)} (ho : IsOpen S) {f g : E n × E n → ℂ}
    (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S)
    (φ : KernelTest U) (hφ : tsupport φ ⊆ S) :
    kernelPairing (f+g) φ = kernelPairing f φ + kernelPairing g φ := by
  have hi (k : E n × E n → ℂ) (hk : ContDiffOn ℝ ∞ k S) :
      Integrable (fun z => k z * φ z) ((euclideanVolume n).prod (euclideanVolume n)) := by
    unfold euclideanVolume
    apply Continuous.integrable_of_hasCompactSupport
    · rw [continuous_iff_continuousAt]
      intro z
      by_cases h : z ∈ tsupport φ
      · exact (hk.continuousOn.continuousAt (ho.mem_nhds
          (hφ h))).mul φ.contDiff.continuous.continuousAt
      · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds h] with w hw
        simp [image_eq_zero_of_notMem_tsupport hw]
    · exact φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right
  unfold kernelPairing
  simp only [Pi.add_apply,add_mul,integral_add (hi f hf) (hi g hg)]

lemma amp_add {p q} (hp : IsAmplitude U m p) (hq : IsAmplitude U m q)
    (hk : IsAmplitudeKernel p K) (hl : IsAmplitudeKernel q L) :
    IsAmplitudeKernel (p+q) (K+L) := by
  have ha := add_amp hp hq
  obtain ⟨A,hA,_⟩ := distributionLimit ha
  have he := AmplitudeReduction.kernel_sub ha hq hA hl
  rw [add_sub_cancel_right] at he
  rwa [← KernelLimit.unique he hk,sub_add_cancel]

lemma local_add (ha : HasLocalLeftSymbol V m K a) (hb : HasLocalLeftSymbol V m L b) :
    HasLocalLeftSymbol V m (K+L) (a+b) := by
  obtain ⟨A,⟨hv,e⟩,hs,B,hB,f,hf,ef⟩ := ha
  obtain ⟨C,⟨_,d⟩,ht,D,hD,g,hg,eg⟩ := hb
  refine ⟨A+C,⟨hv,fun φ => by simp only [add_apply,e,d]⟩,
    symbol_add hs ht,B+D,amp_add (leftAmplitude hs) (leftAmplitude ht) hB hD,
    f+g,hf.add hg,fun φ => ?_⟩
  rw [show A+C-(B+D) = (A-B)+(C-D) by abel,add_apply,ef,eg,
    pairing_add (kernelDomain V).isOpen hf hg φ φ.tsupport_subset]

lemma local_zero (h : V ≤ U) : HasLocalLeftSymbol V m (0 : Kernel U) 0 := by
  have hs : IsSymbol V m (0 : Sym n) := symbol_zero
  obtain ⟨A,hA,_⟩ := distributionLimit (leftAmplitude hs)
  refine ⟨0,⟨h,fun _ => rfl⟩,hs,0,?_,0,contDiffOn_const,fun φ => by simp [kernelPairing]⟩
  have he := AmplitudeReduction.kernel_sub (leftAmplitude hs) (leftAmplitude hs) hA hA
  rw [sub_self,sub_self] at he
  exact he

lemma psi_add (hk : IsPsi m K) (hl : IsPsi m L) : IsPsi m (K+L) := by
  constructor
  · obtain ⟨f,hf,ef⟩ := hk.1
    obtain ⟨g,hg,eg⟩ := hl.1
    refine ⟨f+g,hf.add hg,fun φ hφ => ?_⟩
    rw [add_apply,ef φ hφ,eg φ hφ,
      pairing_add (open_offDiag U) hf hg φ hφ]
  intro x hx
  obtain ⟨V,hv,A,⟨hV,e⟩,p,hp,hA⟩ := hk.2 x hx
  obtain ⟨W,hw,B,⟨hW,d⟩,q,hq,hB⟩ := hl.2 x hx
  let T := V ⊓ W
  have h₁ : T ≤ V := inf_le_left
  have h₂ : T ≤ W := inf_le_right
  have mono {D : Opens (E n)} {r} (h : T ≤ D) (hr : IsAmplitude (D : Set (E n)) m r) : IsAmplitude (T : Set (E n)) m r :=
    ⟨T.isOpen,hr.2.1.mono (Set.prod_mono h (Set.prod_mono h Set.Subset.rfl)),
      fun C hc ac F hf => hr.2.2 C (fun _ hx => h (hc hx)) ac F (fun _ hx => h (hf hx))⟩
  refine ⟨T,⟨hv,hw⟩,restrictKernel T A + restrictKernel T B,⟨h₁.trans hV,fun φ => ?_⟩,
    p+q,add_amp (mono h₁ hp) (mono h₂ hq),
    amp_add (mono h₁ hp) (mono h₂ hq) (restrict_amp h₁ hA) (restrict_amp h₂ hB)⟩
  rw [add_apply,add_apply,restrict_eval h₁,
    restrict_eval h₂,← e,← d]
  rfl

lemma proper_add (hk : ProperlySupported K) (hl : ProperlySupported L) :
    ProperlySupported (K+L) := by
  have sub : kernelSupport (K+L) ⊆ kernelSupport K ∪ kernelSupport L := by
    intro z hz
    by_contra hn
    obtain ⟨A,⟨ha,hau,ea⟩,za⟩ := Set.mem_sUnion.mp
      (show z ∈ ⋃₀ {W : Set (E n × E n) | IsOpen W ∧ W ⊆ kernelDomain U ∧
        ∀ φ : KernelTest U, tsupport φ ⊆ W → K φ = 0} from
        Classical.byContradiction fun h => hn (.inl ⟨hz.1,h⟩))
    obtain ⟨B,⟨hb,hbu,eb⟩,zb⟩ := Set.mem_sUnion.mp
      (show z ∈ ⋃₀ {W : Set (E n × E n) | IsOpen W ∧ W ⊆ kernelDomain U ∧
        ∀ φ : KernelTest U, tsupport φ ⊆ W → L φ = 0} from
        Classical.byContradiction fun h => hn (.inr ⟨hz.1,h⟩))
    apply hz.2
    refine Set.mem_sUnion.mpr ⟨A ∩ B,⟨ha.inter hb,Set.inter_subset_left.trans hau,?_⟩,za,zb⟩
    intro φ hφ
    rw [add_apply,ea φ (hφ.trans Set.inter_subset_left),
      eb φ (hφ.trans Set.inter_subset_right),add_zero]
  intro C hu hc
  have aux (S : Set (E n × E n)) (h : IsCompact (kernelSupport K ∩ S))
      (g : IsCompact (kernelSupport L ∩ S)) : IsCompact (kernelSupport (K+L) ∩ S) := by
    have e : kernelSupport (K+L) ∩ S =
        kernelSupport (K+L) ∩ ((kernelSupport K ∩ S) ∪ (kernelSupport L ∩ S)) := by
      rw [← Set.union_inter_distrib_right,← Set.inter_assoc,Set.inter_eq_self_of_subset_left sub]
    rw [e]
    exact ProperAction.compact_support_piece (h.union g)
      (Set.union_subset (fun _ h => h.1.1) (fun _ h => h.1.1))
  exact ⟨aux _ (hk C hu hc).1 (hl C hu hc).1,aux _ (hk C hu hc).2 (hl C hu hc).2⟩

lemma psi_zero : IsPsi m (0 : Kernel U) :=
  ⟨⟨0,contDiffOn_const,fun φ _ => by simp [kernelPairing]⟩,
    fun _ hx => ⟨U,hx,0,⟨le_rfl,fun _ => rfl⟩,realized_zero m U⟩⟩

lemma proper_zero : ProperlySupported (0 : Kernel U) := by
  have he : kernelSupport (0 : Kernel U) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    exact hz.2 (Set.mem_sUnion.mpr ⟨kernelDomain U,
      ⟨(kernelDomain U).isOpen,Set.Subset.rfl,fun _ _ => rfl⟩,hz.1⟩)
  intro C _ _
  simp [he]

lemma classical_psi_add (hk : IsClassicalPsi m K) (hl : IsClassicalPsi m L) :
    IsClassicalPsi m (K+L) := by
  refine ⟨psi_add hk.1 hl.1,?_⟩
  intro x hx
  obtain ⟨V,hv,a,ha,ca⟩ := hk.2 x hx
  obtain ⟨W,hw,b,hb,cb⟩ := hl.2 x hx
  exact ⟨V ⊓ W,⟨hv,hw⟩,a+b,
    local_add (restrict_local inf_le_left ha) (restrict_local inf_le_right hb),
    classical_add (classical_mono inf_le_left ca) (classical_mono inf_le_right cb)⟩

variable {q : ℕ}

lemma sum_closed {A : Type} [AddCommMonoid A] {P : A → Prop}
    (hz : P 0) (ha : ∀ {x y}, P x → P y → P (x+y)) {f : Fin q → A}
    (hf : ∀ i, P (f i)) : P (∑ i, f i) := by
  suffices ∀ s : Finset (Fin q), P (∑ i ∈ s, f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hz
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ha (hf i) ih

lemma local_sum {A : Fin q → Kernel U} {f : Fin q → Sym n} (h : V ≤ U)
    (hf : ∀ i, HasLocalLeftSymbol V m (A i) (f i)) :
    HasLocalLeftSymbol V m (∑ i, A i) (∑ i, f i) := by
  suffices ∀ s : Finset (Fin q), HasLocalLeftSymbol V m (∑ i ∈ s, A i) (∑ i ∈ s, f i)
    from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact local_zero h
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact local_add (hf i) ih

theorem matrix_of_scalar (hs : Expected.composition) : Expected.matrixComposition := by
  intro n p q r U m l K L hK hL
  choose A hA using fun i j k => hs (hK i k) (hL k j)
  let M : MatrixKernel U p r := Matrix.of fun i j => ∑ k, A i j k
  refine ⟨M,fun i j => ⟨A i j,fun k => (hA i j k).1,rfl⟩,?_,?_,?_⟩
  · intro i j
    exact sum_closed (P := IsProperPsi (m+l)) (f := A i j) ⟨psi_zero,proper_zero⟩
      (fun h g => ⟨psi_add h.1 g.1,proper_add h.2 g.2⟩) (fun k => (hA i j k).2.1)
  · intro h g i j
    exact sum_closed (P := IsClassicalPsi (m+l)) (f := A i j)
      ⟨psi_zero,fun x hx => ⟨U,hx,0,local_zero le_rfl,classical_zero⟩⟩
      classical_psi_add (fun k => (hA i j k).2.2.1 (h i k) (g k j))
  intro V a b hv ha hb
  choose f hf using fun i j k => (hA i j k).2.2.2 V _ _ (ha i k) (hb k j)
  let c : MatrixSym n p r := fun z => Matrix.of fun i j => (∑ k, f i j k) z
  refine ⟨c,fun i j => local_sum (A := A i j) (f := f i j) hv
    (fun k => (hf i j k).1),?_,?_,?_⟩
  · intro i j N hN
    change IsSymbol V _ ((∑ k, f i j k) - _)
    rw [← Finset.sum_sub_distrib]
    refine sum_closed (P := IsSymbol (V : Set (E n)) (m+l-N)) (symbol_zero (U := V)) (symbol_add (U := V)) ?_
    exact fun k => (hf i j k).2.1 N hN
  · intro i j
    have he : (fun z => (a z * b z) i j) =
        ∑ k, ((fun z => a z i k) * (fun z => b z k j) : Sym n) := by
      funext z
      simp [Matrix.mul_apply,Finset.sum_apply]
    rw [he]
    constructor
    · refine sum_closed (P := IsSymbol (V : Set (E n)) (m+l)) (symbol_zero (U := V)) (symbol_add (U := V)) ?_
      exact fun k => (hf i j k).2.2.1.1
    · change IsSymbol V _ ((∑ k, f i j k) - _)
      rw [← Finset.sum_sub_distrib]
      refine sum_closed (P := IsSymbol (V : Set (E n)) (m+l-1)) (symbol_zero (U := V)) (symbol_add (U := V)) ?_
      exact fun k => (hf i j k).2.2.1.2
  · intro h g i j
    exact sum_closed (P := ClassicalSymbol (V : Set (E n)) (m+l)) (f := f i j)
      classical_zero classical_add (fun k => (hf i j k).2.2.2 (h i k) (g k j))

open Bookkeeping
open P102.U4 (coefficientTestProduct testToSmooth smoothCutoffProduct SmoothFunctions)
open private pair_ext pair_apply pair_times times from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

lemma expansion_one (a b : Sym n) : expansion a b 1 = a*b := by
  have hi : indices n 1 = {0} := by
    ext α
    rw [index_mem,Finset.mem_singleton]
    constructor
    · intro h
      funext i
      have hi := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (lt_of_le_of_lt hi h))
    · rintro rfl
      simp [degree]
  have hz : coords (0 : MI n) = [] := by simp [coords]
  funext z
  simp [expansion,hi,degree,mixed,hz,partials]

def toFull (u : TestSpace U) : TestSpace (n := n) ⊤ :=
  ⟨u,u.contDiff,u.hasCompactSupport,Set.subset_univ _⟩

def multiplyTest (χ : TestSpace U) (u : TestSpace (n := n) ⊤) :=
  coefficientTestProduct ⟨u,u.contDiff.contDiffOn⟩ χ

/-- An exact compact left symbol for the output localization. -/
def ExactOutput (K : Kernel U) (χ ψ : TestSpace U) (a : Sym n) : Prop :=
  (∀ u v : TestSpace U, kernelAction K u (multiplyTest χ (toFull v)) =
    kernelAction K (multiplyTest ψ (toFull u)) (multiplyTest χ (toFull v))) ∧
  ∀ u v : TestSpace (n := n) ⊤, kernelAction K (multiplyTest ψ u) (multiplyTest χ v) =
    testPairing (Op a u) v

lemma exact_output (h : IsProperPsi m K) (χ : TestSpace U) :
    ∃ (ψ : TestSpace U) (a : Sym n), IsSymbol Set.univ m a ∧
      Base (tsupport χ) a ∧ ExactOutput K χ ψ a := by
  obtain ⟨ψ,_,ins,a,ha,hs,act⟩ := (ProperAction.localization h).1 χ
  exact ⟨ψ,a,ha,hs,ins,act⟩

lemma output_eq {χ ψ : TestSpace U} (ha : IsSymbol Set.univ m a)
    (hs : Base (tsupport χ) a) (he : ExactOutput K χ ψ a)
    {T : TestSpace U →L[ℂ] TestSpace U}
    (ht : ∀ u v, kernelAction K u v = testPairing (T u) v)
    (u : TestSpace (n := n) ⊤) :
    ⇑(multiplyTest χ (toFull (T (multiplyTest ψ u)))) = Op a u := by
  have sub : tsupport (Op a u) ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra e
    apply hx
    simp [Op,inverseFourier,hs x e]
  let w : TestSpace U := ⟨_,ProperAction.smooth_op ha u,IsCompact.of_isClosed_subset
    χ.hasCompactSupport (isClosed_tsupport _) sub,sub.trans χ.tsupport_subset⟩
  suffices times χ (T (multiplyTest ψ u)) = w by
    exact congrArg (fun f : TestSpace U => ⇑f) this
  apply pair_ext
  intro v
  rw [pair_times,pair_apply,pair_apply,← ht]
  exact he.2 u (toFull v)

/-- The inner output cutoff equals one on the outer input cutoff support. The input
cutoff is retained for full-space tests and removable for tests in U. -/
theorem localized_product (hK : IsProperPsi m K) (hL : IsProperPsi l L)
    {T : TestSpace U →L[ℂ] TestSpace U}
    (ht : ∀ u v, kernelAction L u v = testPairing (T u) v) (χ : TestSpace U) :
    ∃ (ψ ρ θ : TestSpace U) (a b c : Sym n),
      ExactOutput K χ ψ a ∧ ExactOutput L ρ θ b ∧
      (∀ x ∈ tsupport ψ ∪ tsupport χ, ρ x = 1) ∧
      IsSymbol Set.univ m a ∧ IsSymbol Set.univ l b ∧
      IsSymbol Set.univ (m+l) c ∧ Base (tsupport χ) c ∧
      (∀ N : ℕ, IsSymbol Set.univ (m+l-N) (c - expansion a b N)) ∧
      a*b ∈ LeadingSymbol Set.univ (m+l) c ∧
      (∀ u v : TestSpace (n := n) ⊤,
        kernelAction K (T (multiplyTest θ u)) (multiplyTest χ v) = testPairing (Op c u) v) ∧
      (∀ u v : TestSpace U,
        kernelAction K (T u) (multiplyTest χ (toFull v)) = testPairing (Op c u) v) := by
  obtain ⟨ψ,a,ha,sa,ea⟩ := exact_output hK χ
  obtain ⟨ρ,hρ⟩ := ProperAction.compact_cutoff (U := U) (IsCompact.union ψ.hasCompactSupport χ.hasCompactSupport) (Set.union_subset ψ.tsupport_subset χ.tsupport_subset)
  obtain ⟨θ,b,hb,sb,eb⟩ := exact_output hL ρ
  obtain ⟨hc,hr⟩ := symbolExpansion χ.hasCompactSupport ρ.hasCompactSupport sa sb ha hb
  obtain ⟨_,sc,ec⟩ := exactComposition χ.hasCompactSupport ρ.hasCompactSupport sa sb ha hb
  have absorb (u : TestSpace U) :
      multiplyTest ψ (toFull (multiplyTest ρ (toFull u))) = multiplyTest ψ (toFull u) := by
    ext x
    change u x * ρ x * ψ x = u x * ψ x
    by_cases hx : x ∈ tsupport ψ
    · rw [(hρ x (.inl hx)).self_of_nhds,mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have full (u v : TestSpace (n := n) ⊤) :
      kernelAction K (T (multiplyTest θ u)) (multiplyTest χ v) =
        testPairing (Op (composeSymbol a b) u) v := by
    obtain ⟨η,hη⟩ := ProperAction.compact_cutoff (U := U) χ.hasCompactSupport χ.tsupport_subset
    have eq : multiplyTest χ (toFull (multiplyTest η v)) = multiplyTest χ v := by
      ext x
      change v x * η x * χ x = v x * χ x
      by_cases hx : x ∈ tsupport χ
      · rw [(hη x hx).self_of_nhds,mul_one]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have hi := ea.1 (T (multiplyTest θ u)) (multiplyTest η v)
    rw [eq] at hi
    rw [hi,← absorb,ea.2]
    let w := toFull (multiplyTest ρ (toFull (T (multiplyTest θ u))))
    have hp : ⇑w = Op b u := output_eq hb sb eb ht u
    have ee : Op a w = Op (composeSymbol a b) u := by
      funext x
      change inverseFourier (fun ζ => a (x,ζ) * fourier w ζ) x = _
      rw [hp]
      exact ec u x
    rw [ee]
  refine ⟨ψ,ρ,θ,a,b,composeSymbol a b,ea,eb,fun x hx => (hρ x hx).self_of_nhds,
    ha,hb,hc,sc,hr,⟨(C01_02.symbol_rules ha).2.1 hb,by simpa [expansion_one] using hr 1⟩,full,?_⟩
  intro u v
  have eq : times ρ (T u) = times ρ (T (multiplyTest θ (toFull u))) := by
    apply pair_ext
    intro w
    have e := eb.1 u w
    rw [ht,ht] at e
    rw [pair_times,pair_times,pair_apply,pair_apply]
    exact e
  change multiplyTest ρ (toFull (T u)) =
    multiplyTest ρ (toFull (T (multiplyTest θ (toFull u)))) at eq
  rw [ea.1,← absorb,eq,absorb,← ea.1]
  exact full (toFull u) (toFull v)

section Coordinates
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Opens X} {G : Opens Y}

private lemma dominated_cont {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    (A : Z →ₗ[ℝ] X) (B : Z →L[ℝ] Y) (c : ℝ) (h : ∀ u, ‖A u‖ ≤ ‖B u‖ * c) :
    Continuous A := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt,map_zero]
  apply squeeze_zero_norm h
  simpa using (B.continuous.tendsto 0).norm.mul_const c

open ContDiffMapSupportedIn in
def pullTest (e : Y ≃L[ℝ] X) (h : e ⁻¹' (D : Set X) ⊆ G) :
    TestFunction D ℂ ⊤ →L[ℂ] TestFunction G ℂ ⊤ := by
  have sub (u : TestFunction D ℂ ⊤) : tsupport (u ∘ e) ⊆ e ⁻¹' tsupport u :=
    closure_minimal (fun _ hx => subset_tsupport u hx)
      ((isClosed_tsupport _).preimage e.continuous)
  let A : TestFunction D ℂ ⊤ →ₗ[ℂ] TestFunction G ℂ ⊤ := {
    toFun := fun u => ⟨u ∘ e,u.contDiff.comp e.contDiff,
      (e.toHomeomorph.isCompact_preimage.mpr u.hasCompactSupport).of_isClosed_subset
        (isClosed_tsupport _) (sub u),
      (sub u).trans ((Set.preimage_mono u.tsupport_subset).trans h)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine ⟨A,(TestFunction.continuous_iff_continuous_comp A).mpr ?_⟩
  intro C hc
  let B : Compacts Y := ⟨e ⁻¹' (C : Set X), e.toHomeomorph.isCompact_preimage.mpr C.isCompact⟩
  have hb : (B : Set Y) ⊆ G := (Set.preimage_mono hc).trans h
  let T : ContDiffMapSupportedIn X ℂ ⊤ C →ₗ[ℝ] ContDiffMapSupportedIn Y ℂ ⊤ B := {
    toFun := fun u => ⟨u ∘ e,u.contDiff.comp e.contDiff,fun y hy => u.zero_on_compl hy⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have ct : Continuous T := by
    apply (ContDiffMapSupportedIn.continuous_iff_comp _).mpr
    intro i
    let R := (structureMapCLM ℝ ⊤ i (K := C) (F := ℂ))
    let S := (structureMapCLM ℝ ⊤ i (K := B) (F := ℂ)).toLinearMap.comp T
    change Continuous S
    refine dominated_cont (X := BoundedContinuousFunction Y (Y [×i]→L[ℝ] ℂ))
      (Y := BoundedContinuousFunction X (X [×i]→L[ℝ] ℂ)) S R (‖e.toContinuousLinearMap‖ ^ i) ?_
    · intro u
      apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
      intro y
      change ‖structureMapCLM ℝ ⊤ i (T u) y‖ ≤ _
      rw [structureMapCLM_top_apply]
      change ‖iteratedFDeriv ℝ i (⇑u ∘ e.toContinuousLinearMap) y‖ ≤ _
      rw [e.toContinuousLinearMap.iteratedFDeriv_comp_right u.contDiff y (by simp)]
      apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hr := (R u).norm_coe_le_norm (e y)
      unfold R at hr
      rw [structureMapCLM_top_apply] at hr
      exact hr
  exact (TestFunction.ofSupportedInCLM ℂ hb).continuous.comp ct
end Coordinates

open JointAnalysis.AN07 (splitCoords productOpen productSpan)
open private pairCLM pair_comm from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

def flatten (U : Opens (E n)) :
    KernelTest U →L[ℂ] TestFunction (productOpen U U) ℂ ⊤ :=
  pullTest (splitCoords n n) (fun _ h => h)

def unflatten (U : Opens (E n)) :
    TestFunction (productOpen U U) ℂ ⊤ →L[ℂ] KernelTest U :=
  pullTest (splitCoords n n).symm (by
    intro z hz
    change z ∈ (U : Set _) ×ˢ (U : Set _)
    change splitCoords n n ((splitCoords n n).symm z) ∈ (U : Set _) ×ˢ (U : Set _) at hz
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hz)

theorem kernel_ext (h : ∀ u v, kernelAction K u v = kernelAction L u v) : K = L := by
  have eq : Set.EqOn (K.comp (unflatten U)) (L.comp (unflatten U)) (productSpan U U : Set _) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨v,u,e⟩ := hφ
      have he : unflatten U φ = kernelTensor v u := by
        ext z
        change φ ((splitCoords n n).symm z) = v z.1 * u z.2
        rw [e,ContinuousLinearEquiv.apply_symm_apply]
      simp only [ContinuousLinearMap.comp_apply,he]
      exact h u v
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add,map_add,hx,hy]
    | smul _ _ _ hx => rw [map_smul,map_smul,hx]
  have he := eq.closure (K.comp (unflatten U)).continuous (L.comp (unflatten U)).continuous
  apply ContinuousLinearMap.ext
  intro φ
  have e : unflatten U (flatten U φ) = φ := by
    ext z
    change φ (splitCoords n n ((splitCoords n n).symm z)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hh := he (JointAnalysis.AN11.OpenKernel.density U U (flatten U φ))
  simp only [ContinuousLinearMap.comp_apply,e] at hh
  exact hh

theorem action_kernel (T : TestSpace U →L[ℂ] TestSpace U) :
    ∃ M : Kernel U, ∀ u v, kernelAction M u v = testPairing (T u) v := by
  let B : TestSpace U →ₗ[ℂ] TestSpace U →ₗ[ℂ] ℂ := {
    toFun := fun v => ((pairCLM v).comp T).toLinearMap
    map_add' := by
      intro v w
      ext u
      change pairCLM (v+w) (T u) = pairCLM v (T u) + pairCLM w (T u)
      rw [pair_comm,map_add,pair_comm v,pair_comm w]
    map_smul' := by
      intro c v
      ext u
      change pairCLM (c • v) (T u) = c • pairCLM v (T u)
      rw [pair_comm,map_smul,pair_comm v] }
  have hc (u) : Continuous (fun v => B v u) :=
    (pairCLM (T u)).continuous.congr (fun v => (pair_comm (T u) v).symm)
  obtain ⟨A,hA,_⟩ := JointAnalysis.AN11.OpenKernel.existence B hc
    (fun v => ((pairCLM v).comp T).continuous)
  refine ⟨A.comp (flatten U),fun u v => ?_⟩
  exact (hA v u (flatten U (kernelTensor v u)) (fun _ => rfl)).trans (pair_apply v (T u))

def weight (K : Kernel U) (f : E n × E n → ℂ) (hf : ContDiff ℝ ∞ f) : Kernel U :=
  K.comp (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) hf)

lemma support_weight {f : E n × E n → ℂ} {hf : ContDiff ℝ ∞ f}
    (h : weight K f hf = 0) {z} (hz : z ∈ kernelSupport K)
    (he : ∀ᶠ w in 𝓝 z, f w = 1) : False := by
  obtain ⟨S,hS,ho,hzS⟩ := mem_nhds_iff.mp he
  apply hz.2
  refine Set.mem_sUnion.mpr ⟨S ∩ (kernelDomain U : Set _),
    ⟨ho.inter (kernelDomain U).isOpen,Set.inter_subset_right,?_⟩,hzS,hz.1⟩
  intro φ hφ
  have e : TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) hf φ = φ := by
    ext x
    change φ x * f x = φ x
    by_cases hx : x ∈ tsupport φ
    · rw [show f x = 1 from hS (hφ hx).1,mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  calc K φ = weight K f hf φ := congrArg K e.symm
       _ = 0 := by rw [h]; rfl

def Controlled (T : TestSpace U →L[ℂ] TestSpace U) : Prop :=
  ∀ C : Set (E n), C ⊆ U → IsCompact C →
    ∃ D : Set (E n), D ⊆ U ∧ IsCompact D ∧
      ∀ u : TestSpace U, tsupport u ⊆ C → tsupport (T u) ⊆ D

lemma controlled_comp {A B : TestSpace U →L[ℂ] TestSpace U}
    (ha : Controlled A) (hb : Controlled B) : Controlled (A.comp B) := by
  intro C hu hc
  obtain ⟨D,hd,cd,e⟩ := hb C hu hc
  obtain ⟨F,hf,cf,g⟩ := ha D hd cd
  exact ⟨F,hf,cf,fun u h => g _ (e u h)⟩

lemma annihilate {T : TestSpace U →L[ℂ] TestSpace U} (h : Controlled T)
    (χ : TestSpace U) : ∃ ψ : TestSpace U, ∀ u v : TestSpace U,
      testPairing (T (times χ u)) (v - times ψ v) = 0 := by
  obtain ⟨D,hd,cd,e⟩ := h _ χ.tsupport_subset χ.hasCompactSupport
  obtain ⟨ψ,hψ⟩ := ProperAction.compact_cutoff cd hd
  refine ⟨ψ,fun u v => ?_⟩
  have ht := e (times χ u) tsupport_mul_subset_right
  unfold testPairing
  apply integral_eq_zero_of_ae
  filter_upwards with x
  change T (times χ u) x * (v x - v x * ψ x) = 0
  by_cases hx : x ∈ tsupport (T (times χ u))
  · simp [(hψ x (ht hx)).self_of_nhds]
  · simp [image_eq_zero_of_notMem_tsupport hx]

lemma proper_of_actions {T S : TestSpace U →L[ℂ] TestSpace U}
    (ht : Controlled T) (hs : Controlled S)
    (et : ∀ u v, kernelAction K u v = testPairing (T u) v)
    (es : ∀ u v, kernelAction K u v = testPairing (S v) u) : ProperlySupported K := by
  intro C hu hc
  obtain ⟨χ,hχ⟩ := ProperAction.compact_cutoff hc hu
  constructor
  · obtain ⟨ψ,hψ⟩ := annihilate hs χ
    have hw : weight K (fun z => χ z.1 * (1 - ψ z.2))
        ((χ.contDiff.comp contDiff_fst).mul (contDiff_const.sub (ψ.contDiff.comp contDiff_snd))) = 0 := by
      apply kernel_ext
      intro u v
      have e := (es (u - times ψ u) (times χ v)).trans (hψ v u)
      change K _ = 0
      unfold kernelAction at e
      rw [← e]
      congr 1
      ext z
      change v z.1 * u z.2 * (χ z.1 * (1 - ψ z.2)) = v z.1 * χ z.1 * (u z.2 - u z.2 * ψ z.2)
      ring
    have sub : kernelSupport K ∩ Prod.fst ⁻¹' C = kernelSupport K ∩ (C ×ˢ tsupport ψ) := by
      refine Set.Subset.antisymm ?_ (fun _ h => ⟨h.1,h.2.1⟩)
      intro z hz
      refine ⟨hz.1,hz.2,?_⟩
      by_contra hn
      apply support_weight hw hz.1
      filter_upwards [continuous_fst.continuousAt.eventually (hχ z.1 hz.2),
        ((isClosed_tsupport ψ).isOpen_compl.preimage continuous_snd).mem_nhds hn] with w he hx
      simp [he,image_eq_zero_of_notMem_tsupport (show w.2 ∉ tsupport ψ from hx)]
    rw [sub]
    exact ProperAction.compact_support_piece (hc.prod ψ.hasCompactSupport)
      (Set.prod_mono hu ψ.tsupport_subset)
  · obtain ⟨ψ,hψ⟩ := annihilate ht χ
    have hw : weight K (fun z => χ z.2 * (1 - ψ z.1))
        ((χ.contDiff.comp contDiff_snd).mul (contDiff_const.sub (ψ.contDiff.comp contDiff_fst))) = 0 := by
      apply kernel_ext
      intro u v
      have e := (et (times χ u) (v - times ψ v)).trans (hψ u v)
      change K _ = 0
      unfold kernelAction at e
      rw [← e]
      congr 1
      ext z
      change v z.1 * u z.2 * (χ z.2 * (1 - ψ z.1)) = (v z.1 - v z.1 * ψ z.1) * (u z.2 * χ z.2)
      ring
    have sub : kernelSupport K ∩ Prod.snd ⁻¹' C = kernelSupport K ∩ (tsupport ψ ×ˢ C) := by
      refine Set.Subset.antisymm ?_ (fun _ h => ⟨h.1,h.2.2⟩)
      intro z hz
      refine ⟨hz.1,?_,hz.2⟩
      by_contra hn
      apply support_weight hw hz.1
      filter_upwards [continuous_snd.continuousAt.eventually (hχ z.2 hz.2),
        ((isClosed_tsupport ψ).isOpen_compl.preimage continuous_fst).mem_nhds hn] with w he hx
      simp [he,image_eq_zero_of_notMem_tsupport (show w.1 ∉ tsupport ψ from hx)]
    rw [sub]
    exact ProperAction.compact_support_piece (IsCompact.prod ψ.hasCompactSupport hc)
      (Set.prod_mono ψ.tsupport_subset hu)

theorem proper_product (hk : IsProperPsi m K) (hl : IsProperPsi l L) :
    ∃ M : Kernel U, ProductKernel K L M ∧ ProperlySupported M := by
  obtain ⟨_,_,A,B,hA,hB,_⟩ := ProperAction.actions hk
  obtain ⟨P,_,T,S,hT,hS,_⟩ := ProperAction.actions hl
  obtain ⟨M,e⟩ := action_kernel (A.comp T)
  have act (u v) : kernelAction M u v = kernelAction K (T u) v :=
    (e u v).trans (hA.1 _ _).symm
  refine ⟨M,⟨P,T,hT,act⟩,proper_of_actions (controlled_comp hA.2.2 hT.2.2)
    (controlled_comp hS.2.2 hB.2.2) e ?_⟩
  intro u v
  rw [act]
  have t : testPairing (T u) (B v) = testPairing (B v) (T u) :=
    (pair_apply _ _).symm.trans ((pair_comm _ _).trans (pair_apply _ _))
  exact (hB.1 v (T u)).trans (t.symm.trans ((hT.1 u (B v)).symm.trans (hS.1 (B v) u)))

lemma smooth_unique {S : Set (E n × E n)} (ho : IsOpen S) (hu : S ⊆ kernelDomain U)
    {f g : E n × E n → ℂ} (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S)
    (he : ∀ φ : KernelTest U, tsupport φ ⊆ S → kernelPairing f φ = kernelPairing g φ) :
    Set.EqOn f g S := by
  let μ := (volume : Measure (E n)).prod (volume : Measure (E n))
  have h : ∀ᵐ z ∂μ, z ∈ S → (f-g) z = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hf.sub hg).continuousOn.locallyIntegrableOn ho.measurableSet)
    intro b hb hc hs
    let φ : KernelTest U := ⟨fun z => (b z : ℂ),Complex.ofRealCLM.contDiff.comp hb,
      hc.comp_left (g := Complex.ofReal) (by simp),
      (tsupport_comp_subset (show Complex.ofReal 0 = 0 by simp) b).trans (hs.trans hu)⟩
    have hp : tsupport φ ⊆ S :=
      (tsupport_comp_subset (show Complex.ofReal 0 = 0 by simp) b).trans hs
    have hn : kernelPairing (-g) φ = -kernelPairing g φ := by
      simp [kernelPairing,neg_mul,integral_neg]
    have hz := pairing_add (g := -g) ho hf hg.neg φ hp
    rw [hn,he φ hp,add_neg_cancel,← sub_eq_add_neg] at hz
    rw [← hz]
    apply integral_congr_ae
    filter_upwards with z
    rw [Complex.real_smul,mul_comm]; rfl
  apply Measure.eqOn_open_of_ae_eq (μ := μ) _ ho hf.continuousOn hg.continuousOn
  rw [Filter.EventuallyEq,ae_restrict_iff' ho.measurableSet]
  filter_upwards [h] with z hz hzs using sub_eq_zero.mp (hz hzs)

def RepresentsOn (M : Kernel U) (S : Set (E n × E n)) (f : E n × E n → ℂ) : Prop :=
  IsOpen S ∧ S ⊆ kernelDomain U ∧ ContDiffOn ℝ ∞ f S ∧
    ∀ φ : KernelTest U, tsupport φ ⊆ S → M φ = kernelPairing f φ

lemma glue_smooth {M : Kernel U} {S : Set (E n × E n)} (ho : IsOpen S)
    (hu : S ⊆ kernelDomain U)
    (h : ∀ C ⊆ S, IsCompact C → ∃ W f, C ⊆ W ∧ W ⊆ S ∧ RepresentsOn M W f) :
    ∃ f, RepresentsOn M S f := by
  classical
  have pt (z : S) : ∃ W f, z.val ∈ W ∧ W ⊆ S ∧ RepresentsOn M W f := by
    simpa only [Set.singleton_subset_iff] using
      h {z.val} (Set.singleton_subset_iff.mpr z.property) isCompact_singleton
  choose W f hf using pt
  let g := fun z => if hz : z ∈ S then f ⟨z,hz⟩ z else 0
  have eq {V k} (hv : V ⊆ S) (hk : RepresentsOn M V k) : Set.EqOn g k V := by
    intro z hz
    have hs := hv hz
    let x : S := ⟨z,hs⟩
    have hx := (hf x).2.2
    dsimp only [g]
    rw [dite_eq_left hs]
    exact smooth_unique (hx.1.inter hk.1) (Set.inter_subset_right.trans hk.2.1)
      (hx.2.2.1.mono Set.inter_subset_left) (hk.2.2.1.mono Set.inter_subset_right)
      (fun φ hφ => (hx.2.2.2 φ (hφ.trans Set.inter_subset_left)).symm.trans
        (hk.2.2.2 φ (hφ.trans Set.inter_subset_right))) ⟨(hf x).1,hz⟩
  refine ⟨g,ho,hu,?_,?_⟩
  · intro z hz
    obtain ⟨hw,hv,hk⟩ := hf ⟨z,hz⟩
    exact ((hk.2.2.1.congr (eq hv hk)).contDiffAt (hk.1.mem_nhds hw)).contDiffWithinAt
  intro φ hφ
  obtain ⟨V,k,hv,hs,hk⟩ := h _ hφ φ.hasCompactSupport
  rw [hk.2.2.2 φ hv]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport φ
  · rw [eq hs hk (hv hz)]
  · simp [image_eq_zero_of_notMem_tsupport hz]

def outputKernel (M : Kernel U) (χ : TestSpace U) :=
  weight M (fun z => χ z.1) (χ.contDiff.comp contDiff_fst)

lemma output_agrees {M : Kernel U} {χ : TestSpace U} (φ : KernelTest U)
    (h : ∀ z ∈ tsupport φ, χ z.1 = 1) : outputKernel M χ φ = M φ := by
  change M _ = M _
  congr 1
  ext z
  change φ z * χ z.1 = φ z
  by_cases hz : z ∈ tsupport φ
  · rw [h z hz,mul_one]
  · simp [image_eq_zero_of_notMem_tsupport hz]

lemma output_amplitude {M : Kernel U} (hK : IsProperPsi m K) (hL : IsProperPsi l L)
    (h : ProductKernel K L M) (χ : TestSpace U) :
    ∃ c, IsSymbol U (m+l) c ∧ IsAmplitudeKernel (left c) (outputKernel M χ) ∧ Base (tsupport χ) c := by
  obtain ⟨P,T,ht,et⟩ := h
  obtain ⟨_,_,_,_,_,c,_,_,_,_,_,hc,sc,_,_,_,e⟩ := localized_product hK hL ht.1 χ
  have hs : IsSymbol U (m+l) c := ⟨U.isOpen,hc.2.1.mono
    (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl),
    fun C _ => hc.2.2 C (Set.subset_univ _)⟩
  obtain ⟨A,hA,_⟩ := distributionLimit (leftAmplitude hs)
  have he : outputKernel M χ = A := by
    apply kernel_ext
    intro u v
    rw [agreement hs hA,← e,← et]
    unfold kernelAction
    change M _ = M _
    congr 1
    ext z
    change v z.1 * u z.2 * χ z.1 = v z.1 * χ z.1 * u z.2
    ring
  exact ⟨c,hs,he.symm ▸ hA,sc⟩

theorem product_order {M : Kernel U} (hK : IsProperPsi m K) (hL : IsProperPsi l L)
    (h : ProductKernel K L M) : IsPsi (m+l) M := by
  constructor
  · suffices ∃ f, RepresentsOn M (offDiag U) f by
      obtain ⟨f,hf⟩ := this
      exact ⟨f,hf.2.2⟩
    apply glue_smooth (open_offDiag U) (fun _ hz => hz.1)
    intro C hs hc
    obtain ⟨χ,hχ⟩ := ProperAction.compact_cutoff (U := U) (hc.image continuous_fst)
      (by rintro _ ⟨z,hz,rfl⟩; exact (hs hz).1.1)
    obtain ⟨c,hc',ha,_⟩ := output_amplitude hK hL h χ
    obtain ⟨f,hf,ef,_⟩ := regular (leftAmplitude hc') ha
    let W := offDiag U ∩ Prod.fst ⁻¹' interior {x | χ x = 1}
    refine ⟨W,f,fun z hz => ⟨hs hz,mem_interior_iff_mem_nhds.mpr
      (hχ _ ⟨z,hz,rfl⟩)⟩,Set.inter_subset_left,
      (open_offDiag U).inter (isOpen_interior.preimage continuous_fst),fun _ hz => hz.1.1,
      hf.mono Set.inter_subset_left,fun φ hφ => ?_⟩
    rw [← ef φ (hφ.trans Set.inter_subset_left)]
    exact (output_agrees (χ := χ) φ (fun z hz => interior_subset (s := {x | χ x = 1}) (hφ hz).2)).symm
  intro x hx
  obtain ⟨χ,hχ⟩ := ProperAction.compact_cutoff (U := U)
    isCompact_singleton (Set.singleton_subset_iff.mpr hx)
  obtain ⟨c,hc,ha,_⟩ := output_amplitude hK hL h χ
  let V : Opens (E n) := ⟨(U : Set _) ∩ interior {y | χ y = 1},U.isOpen.inter isOpen_interior⟩
  have hv : V ≤ U := Set.inter_subset_left
  refine ⟨V,⟨hx,mem_interior_iff_mem_nhds.mpr (hχ x rfl)⟩,
    restrictKernel V (outputKernel M χ),⟨hv,fun φ => ?_⟩,
    left c,leftAmplitude (symbol_mono hv hc),restrict_amp hv ha⟩
  rw [restrict_eval hv]
  exact (output_agrees (χ := χ) (extendKernelTest hv φ) (fun z hz => interior_subset (s := {x | χ x = 1}) (φ.tsupport_subset hz).1.2)).symm

open private pcongr from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.AmplitudeClassical

lemma symbol_of_compacts (h : ∀ C ⊆ (U : Set (E n)), IsCompact C →
    ∃ b : Sym n, IsSymbol U m b ∧ ∀ x ∈ C, ∀ ξ, a (x,ξ) = b (x,ξ)) : IsSymbol U m a := by
  have aux (C : Set (E n)) (hu : C ⊆ U) (hc : IsCompact C) :
      ∃ b : Sym n, IsSymbol U m b ∧ ∀ x ∈ C, ∀ ξ : E n, a =ᶠ[𝓝 (x,ξ)] b := by
    obtain ⟨D,cd,hd,du⟩ := exists_compact_between hc U.isOpen hu
    obtain ⟨b,hb,he⟩ := h D du cd
    refine ⟨b,hb,fun x hx ξ => ?_⟩
    filter_upwards [(isOpen_interior.preimage continuous_fst).mem_nhds
      (show (x,ξ) ∈ Prod.fst ⁻¹' interior D from hd hx)] with z hz
    exact he z.1 (interior_subset hz) _
  refine ⟨U.isOpen,?_,?_⟩
  · rintro ⟨x,ξ⟩ hx
    obtain ⟨b,hb,he⟩ := aux {x} (Set.singleton_subset_iff.mpr hx.1) isCompact_singleton
    exact ((hb.2.1.contDiffAt ((U.isOpen.prod isOpen_univ).mem_nhds hx)).congr_of_eventuallyEq
      (he x rfl ξ)).contDiffWithinAt
  intro C hu hc α β
  obtain ⟨b,hb,he⟩ := aux C hu hc
  obtain ⟨A,hA,ha⟩ := hb.2.2 C hu hc α β
  refine ⟨A,hA,fun x hx ξ => ?_⟩
  unfold mixed
  rw [pcongr (he x hx ξ)]
  exact ha x hx ξ

lemma cutoff_sequence (U : Opens (E n)) :
    ∃ χ : ℕ → TestSpace U, ∀ C ⊆ (U : Set (E n)), IsCompact C →
      ∃ j, ∀ k ≥ j, ∀ x ∈ C, ∀ᶠ y in 𝓝 x, χ k y = 1 := by
  let X := (U : Set (E n))
  letI : LocallyCompactSpace X := U.isOpen.locallyCompactSpace
  let D := CompactExhaustion.choice X
  have aux (j : ℕ) := ProperAction.compact_cutoff (U := U)
    ((D.isCompact j).image continuous_subtype_val) (by rintro _ ⟨x,_,rfl⟩; exact x.property)
  choose χ hχ using aux
  refine ⟨χ,?_⟩
  intro C hu hc
  have hs : IsCompact ((Subtype.val : X → E n) ⁻¹' C) := by
    rw [Subtype.isCompact_iff,Set.image_preimage_eq_of_subset]
    · exact hc
    · rw [Subtype.range_coe]; exact hu
  obtain ⟨j,hj⟩ := D.exists_superset_of_isCompact hs
  exact ⟨j,fun k hk x hx => hχ k x ⟨⟨x,hu hx⟩,D.subset hk (hj hx),rfl⟩⟩

lemma output_sub (M : Kernel U) (χ ψ : TestSpace U) :
    outputKernel M (χ-ψ) = outputKernel M χ - outputKernel M ψ := by
  apply ContinuousLinearMap.ext
  intro φ
  rw [sub_apply]
  change M _ = M _ - M _
  rw [← map_sub]
  congr 1
  ext z
  exact mul_sub (φ z) (χ z.1) (ψ z.1)

theorem global_product_symbol {M : Kernel U} (hK : IsProperPsi m K) (hL : IsProperPsi l L)
    (h : ProductKernel K L M) :
    ∃ c : Sym n, IsSymbol U (m+l) c ∧ IsAmplitudeKernel (left c) M := by
  obtain ⟨χ,hχ⟩ := cutoff_sequence U
  obtain ⟨b,hb,eb,_⟩ := output_amplitude hK hL h (χ 0)
  choose f hf using fun j : ℕ => output_amplitude hK hL h (χ (j+1) - χ j)
  let s := fun j => b + ∑ k ∈ Finset.range j, f k
  have step (j : ℕ) : s (j+1) = s j + f j := by simp [s,Finset.sum_range_succ,add_assoc]
  have good (j : ℕ) : IsSymbol U (m+l) (s j) ∧
      IsAmplitudeKernel (left (s j)) (outputKernel M (χ j)) := by
    induction j with
    | zero => simpa [s] using And.intro hb eb
    | succ j ih =>
      rw [step]
      refine ⟨symbol_add ih.1 (hf j).1,?_⟩
      have he := amp_add (leftAmplitude ih.1) (leftAmplitude (hf j).1) ih.2 (hf j).2.1
      rw [output_sub,add_sub_cancel] at he
      exact he
  let c : Sym n := fun z => limUnder atTop fun j => s j z
  have stable (C : Set (E n)) (hu : C ⊆ U) (hc : IsCompact C) :
      ∃ j, ∀ x ∈ C, χ j x = 1 ∧ ∀ ξ, c (x,ξ) = s j (x,ξ) := by
    obtain ⟨j,hj⟩ := hχ C hu hc
    refine ⟨j,fun x hx => ⟨(hj j le_rfl x hx).self_of_nhds,?_⟩⟩
    intro ξ
    apply Tendsto.limUnder_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j] with k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hn : x ∉ tsupport (χ (k+1) - χ k) := by
        rw [notMem_tsupport_iff_eventuallyEq]
        filter_upwards [hj (k+1) (by omega) x hx,hj k hk x hx] with y hy hy'
        change χ (k+1) y - χ k y = 0
        rw [hy,hy',sub_self]
      rw [step,Pi.add_apply,(hf k).2.2 x hn ξ,add_zero]
      exact ih
  have hs : IsSymbol U (m+l) c := by
    apply symbol_of_compacts
    intro C hu hc
    obtain ⟨j,hj⟩ := stable C hu hc
    exact ⟨s j,(good j).1,fun x hx => (hj x hx).2⟩
  refine ⟨c,hs,?_⟩
  intro η hη φ
  obtain ⟨j,hj⟩ := stable _ (show Prod.fst '' tsupport φ ⊆ U by
    rintro _ ⟨z,hz,rfl⟩; exact (φ.tsupport_subset hz).1)
    (IsCompact.image φ.hasCompactSupport continuous_fst)
  have he := (good j).2 η hη φ
  rw [output_agrees φ (fun z hz => (hj _ ⟨z,hz,rfl⟩).1)] at he
  apply he.congr'
  filter_upwards with ε
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport φ
  · simp only [cutoffKernel,left,(hj _ ⟨z,hz,rfl⟩).2]
  · simp [image_eq_zero_of_notMem_tsupport hz]

open private psub from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.AmplitudeClassical

lemma symbol_sub (ha : IsSymbol U m a) (hb : IsSymbol U m b) : IsSymbol U m (a-b) := by
  refine ⟨U.isOpen,ha.2.1.sub hb.2.1,?_⟩
  intro C hC hc α β
  obtain ⟨A,hA,ea⟩ := ha.2.2 C hC hc α β
  obtain ⟨B,hB,eb⟩ := hb.2.2 C hC hc α β
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro x hx ξ
  unfold mixed
  rw [psub (U.isOpen.prod isOpen_univ) ha.2.1 hb.2.1 _
    (show (x,ξ) ∈ (U : Set _) ×ˢ Set.univ from ⟨hC hx,trivial⟩),Pi.sub_apply,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ea x hx ξ) (eb x hx ξ))

lemma symbol_scale (ha : IsSymbol U m a) (c : ℂ) :
    IsSymbol U m (fun z => c * a z) := by
  have e (ds : List (E n × E n)) :
      Set.EqOn (partials ds (fun z => c * a z)) (fun z => c * partials ds a z)
        ((U : Set _) ×ˢ Set.univ) := by
    induction ds with
    | nil => exact fun _ _ => rfl
    | cons v ds ih =>
      intro z hz
      have ho := U.isOpen.prod (isOpen_univ (X := E n))
      have hn := ho.mem_nhds hz
      change fderiv ℝ (partials ds _) z v = c * fderiv ℝ (partials ds a) z v
      rw [(ih.eventuallyEq_of_mem hn).fderiv_eq]
      have hd := ((smooth_partials ho ha.2.1 ds).contDiffAt hn).differentiableAt (by simp)
      rw [fderiv_const_mul hd]
      rfl
  refine ⟨U.isOpen,contDiffOn_const.mul ha.2.1,?_⟩
  intro C hu hc α β
  obtain ⟨A,hA,h⟩ := ha.2.2 C hu hc α β
  refine ⟨‖c‖*A,by positivity,?_⟩
  intro x hx ξ
  unfold mixed
  rw [e _ (show (x,ξ) ∈ (U : Set _) ×ˢ Set.univ from ⟨hu hx,trivial⟩),norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x hx ξ) (norm_nonneg _)

lemma symbol_sum {ι : Type} (s : Finset ι) (f : ι → Sym n)
    (h : ∀ i ∈ s, IsSymbol U m (f i)) : IsSymbol U m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact symbol_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact symbol_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

def factor (α : MI n) : ℂ :=
  (-Complex.I) ^ degree α / (∏ i, (Nat.factorial (α i) : ℂ))

def term (α : MI n) (a b : Sym n) : Sym n :=
  fun z => factor α * (mixed 0 α a * mixed α 0 b) z

lemma expansion_eq (a b : Sym n) (N : ℕ) :
    expansion a b N = ∑ α ∈ indices n N, term α a b := by
  funext z
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro α _
  simp only [term,factor,Pi.mul_apply]
  ring

lemma smooth_mixed (ha : IsSymbol U m a) (hb : IsSymbol U m b)
    (h : Smoothing U (a-b)) (α β : MI n) :
    Smoothing U (mixed α β a - mixed α β b) := by
  intro r
  have hs := (C01_02.symbol_rules (h (r+degree β))).1 α β
  rw [add_sub_cancel_right] at hs
  apply symbol_of_compacts
  intro C hu _
  refine ⟨_,hs,fun x hx ξ => ?_⟩
  exact (psub (U.isOpen.prod isOpen_univ) ha.2.1 hb.2.1 _
    (show (x,ξ) ∈ (U : Set _) ×ˢ Set.univ from ⟨hu hx,trivial⟩)).symm

lemma smooth_expansion {a' b' : Sym n} (ha : IsSymbol U m a) (hb : IsSymbol U l b)
    (ha' : IsSymbol U m a') (hb' : IsSymbol U l b') (sa : Smoothing U (a-a'))
    (sb : Smoothing U (b-b')) (N : ℕ) : Smoothing U (expansion a b N - expansion a' b' N) := by
  intro r
  rw [expansion_eq,expansion_eq,← Finset.sum_sub_distrib]
  apply symbol_sum
  intro α _
  have A := smooth_mixed ha ha' sa 0 α (r-(l-degree (0 : MI n)))
  have B := smooth_mixed hb hb' sb α 0 (r-(m-degree α))
  have h₁ := (C01_02.symbol_rules A).2.1 ((C01_02.symbol_rules hb).1 α 0)
  have h₂ := (C01_02.symbol_rules B).2.1 ((C01_02.symbol_rules ha').1 0 α)
  rw [sub_add_cancel] at h₁ h₂
  convert symbol_scale (symbol_add h₁ h₂) (factor α) using 1
  funext z
  simp only [term,Pi.sub_apply,Pi.mul_apply,Pi.add_apply]
  ring

lemma global_to_symbol (ha : IsSymbol Set.univ m a) (U : Opens (E n)) : IsSymbol U m a :=
  ⟨U.isOpen,ha.2.1.mono (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl),
    fun C _ => ha.2.2 C (Set.subset_univ _)⟩

lemma cutoff_left {χ : TestSpace U} (ha : IsSymbol Set.univ m a)
    (h : ∀ u v : TestSpace U,
      kernelAction K u (multiplyTest χ (toFull v)) = testPairing (Op a u) v)
    (hv : V ≤ U) (he : ∀ x ∈ V, χ x = 1) :
    HasLocalLeftSymbol V m K a := by
  obtain ⟨A,hA,_⟩ := distributionLimit (leftAmplitude (global_to_symbol ha U))
  have eq : outputKernel K χ = A := by
    apply kernel_ext
    intro u v
    rw [agreement (global_to_symbol ha U) hA,← h]
    unfold kernelAction
    change K _ = K _
    congr 1
    ext z
    change v z.1 * u z.2 * χ z.1 = v z.1 * χ z.1 * u z.2
    ring
  refine ⟨restrictKernel V A,⟨hv,fun φ => ?_⟩,global_to_symbol ha V,
    restrictKernel V A,restrict_amp hv hA,0,contDiffOn_const,fun φ => by simp [kernelPairing]⟩
  rw [restrict_eval hv,← eq]
  exact (output_agrees (extendKernelTest hv φ) (fun z hz => he _ (φ.tsupport_subset hz).1)).symm

lemma local_unique (u : ProperCalculus.Expected.uniqueSymbol)
    (ha : HasLocalLeftSymbol V m K a) (hb : HasLocalLeftSymbol V l K b) :
    Smoothing V (a-b) := by
  obtain ⟨A,⟨hv,ea⟩,ha⟩ := ha
  obtain ⟨B,⟨_,eb⟩,hb⟩ := hb
  have e : A = B := ContinuousLinearMap.ext fun φ => (ea φ).symm.trans (eb φ)
  exact u ha hb (by rw [e,sub_self]; exact ⟨0,contDiffOn_const,by simp [kernelPairing]⟩)

lemma local_symbol {m : ℝ} (ha : HasLocalLeftSymbol V m K a) : IsSymbol V m a := by
  obtain ⟨_,_,hs,_⟩ := ha
  exact hs

lemma exact_local {χ ψ : TestSpace U} (ha : IsSymbol Set.univ m a)
    (ea : ExactOutput K χ ψ a) (hv : V ≤ U) (he : ∀ x ∈ V, χ x = 1) :
    HasLocalLeftSymbol V m K a :=
  cutoff_left ha (fun u v => (ea.1 u v).trans (ea.2 (toFull u) (toFull v))) hv he

lemma symbol_local (h : ∀ C ⊆ (V : Set (E n)), IsCompact C →
    ∃ W : Opens (E n), C ⊆ W ∧ IsSymbol W m a) : IsSymbol V m a := by
  refine ⟨V.isOpen,?_,?_⟩
  · rintro ⟨x,ξ⟩ hx
    obtain ⟨W,hw,hs⟩ := h {x} (Set.singleton_subset_iff.mpr hx.1) isCompact_singleton
    exact (hs.2.1.contDiffAt ((W.isOpen.prod isOpen_univ).mem_nhds
       (show (x,ξ) ∈ (W : Set _) ×ˢ Set.univ from ⟨hw rfl,trivial⟩))).contDiffWithinAt
  intro C hu hc
  obtain ⟨W,hw,hs⟩ := h C hu hc
  exact hs.2.2 C hw hc

lemma product_expansion (u : ProperCalculus.Expected.uniqueSymbol)
    {M : Kernel U} (hk : IsProperPsi m K) (hl : IsProperPsi l L)
    (h : ProductKernel K L M) (ha : HasLocalLeftSymbol V m K a)
    (hb : HasLocalLeftSymbol V l L b) {c : Sym n} (hc : HasLocalLeftSymbol V (m+l) M c)
    (N : ℕ) : IsSymbol V (m+l-N) (c-expansion a b N) := by
  obtain ⟨P,T,ht,et⟩ := h
  have ha' := ha
  obtain ⟨A,⟨hv,_⟩,_⟩ := ha
  apply symbol_local
  intro C hu hC
  obtain ⟨D,hD,cd,dv⟩ := exists_compact_between hC V.isOpen hu
  let W : Opens (E n) := ⟨interior D,isOpen_interior⟩
  have hw : W ≤ V := interior_subset.trans dv
  have wu := hw.trans hv
  obtain ⟨χ,hχ⟩ := ProperAction.compact_cutoff (U := U) hD (dv.trans hv)
  obtain ⟨ψ,ρ,θ,f,g,k,ef,eg,hρ,hf,hg,hk',_,hr,_,_,e⟩ := localized_product hk hl ht.1 χ
  have ew (x) (hx : x ∈ W) : χ x = 1 := (hχ x (interior_subset hx)).self_of_nhds
  have hf' := exact_local hf ef wu ew
  have hg' := exact_local hg eg wu (fun x hx => hρ x (.inr
    (subset_tsupport χ (show χ x ≠ 0 by rw [ew x hx]; exact one_ne_zero))))
  have hk'' := cutoff_left (K := M) hk' (fun i j => (et _ _).trans (e i j)) wu ew
  have s₁ := local_unique u (restrict_local hw ha') hf'
  have s₂ := local_unique u (restrict_local hw hb) hg'
  have s₃ := local_unique u (restrict_local hw hc) hk''
  have s₄ := smooth_expansion (symbol_mono hw (local_symbol ha'))
    (symbol_mono hw (local_symbol hb)) (global_to_symbol hf W) (global_to_symbol hg W) s₁ s₂ N
  have hs := symbol_sub (symbol_add (s₃ (m+l-N)) (global_to_symbol (hr N) W)) (s₄ (m+l-N))
  rw [show (c-k)+(k-expansion f g N)-(expansion a b N-expansion f g N) =
    c-expansion a b N by abel] at hs
  exact ⟨W,cd,hs⟩

section ClassicalCalculus
open private transfer smoothCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01
open private psum from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.AmplitudeClassical
variable {χ : E n → ℂ} {f g : ℕ → Sym n}

def Hom (U : Opens (E n)) (m : ℝ) (a : Sym n) : Prop :=
  HomogeneousOn U m a ∧ ContDiffOn ℝ ∞ a ((U : Set _) ×ˢ {ξ | ξ ≠ 0})

lemma hom_sum {ι : Type} (s : Finset ι) (f : ι → Sym n)
    (h : ∀ i ∈ s, Hom U m (f i)) : Hom U m (∑ i ∈ s, f i) := by
  constructor
  · intro x hx ξ hξ r hr
    rw [Finset.sum_apply,Finset.sum_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).1 x hx ξ hξ r hr
  · rw [show (∑ i ∈ s, f i) = fun z => ∑ i ∈ s, f i z by ext; simp [Finset.sum_apply]]
    exact ContDiffOn.sum (fun i hi => (h i hi).2)

lemma hom_mul (ha : Hom U m a) (hb : Hom U l b) : Hom U (m+l) (a*b) := by
  refine ⟨?_,ha.2.mul hb.2⟩
  intro x hx ξ hξ r hr
  rw [Pi.mul_apply,ha.1 x hx ξ hξ r hr,hb.1 x hx ξ hξ r hr,Real.rpow_add hr,
    Pi.mul_apply,smul_mul_assoc,mul_smul_comm,mul_smul]

def dilation (n : ℕ) (r : ℝ) : E n × E n →L[ℝ] E n × E n :=
  (ContinuousLinearMap.fst ℝ _ _).prod (r • ContinuousLinearMap.snd ℝ _ _)

lemma hom_diff (ha : Hom U m a) (v : E n × E n) (d : ℝ)
    (hv : ∀ r : ℝ, 0 < r → dilation n r v = (r ^ d) • v) :
    Hom U (m-d) (fun z => fderiv ℝ a z v) := by
  let S := (U : Set (E n)) ×ˢ {ξ : E n | ξ ≠ 0}
  have ho : IsOpen S := U.isOpen.prod isOpen_ne
  refine ⟨?_,smooth_partials ho ha.2 [v]⟩
  intro x hx ξ hξ r hr
  have hz : (x,ξ) ∈ S := ⟨hx,hξ⟩
  have hd : dilation n r (x,ξ) ∈ S := ⟨hx,smul_ne_zero hr.ne' hξ⟩
  have eq : a ∘ dilation n r =ᶠ[𝓝 (x,ξ)] (r ^ m) • a :=
    (ho.eventually_mem hz).mono fun w hw => ha.1 _ hw.1 _ hw.2 r hr
  have diff (w) (hw : w ∈ S) :=
    (ha.2.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp)
  have de := eq.fderiv_eq (𝕜 := ℝ)
  rw [((diff _ hd).hasFDerivAt.comp (x,ξ) (dilation n r).hasFDerivAt).fderiv,
    fderiv_const_smul (diff _ hz)] at de
  have e := DFunLike.congr_fun de v
  change fderiv ℝ a (x,r • ξ) (dilation n r v) = (r ^ m) • fderiv ℝ a (x,ξ) v at e
  rw [hv r hr,map_smul] at e
  rw [Real.rpow_sub hr,div_eq_inv_mul,mul_smul,← e,inv_smul_smul₀ (Real.rpow_pos_of_pos hr d).ne']

lemma hom_mixed (ha : Hom U m a) (α β : MI n) : Hom U (m-degree β) (mixed α β a) := by
  have freq (ds : List (E n)) :
      Hom U (m-ds.length) (partials (ds.map (fun v => (0,v))) a) := by
    induction ds with
    | nil => simp only [List.length_nil,Nat.cast_zero,sub_zero]; exact ha
    | cons v ds ih =>
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,← sub_sub]
      exact hom_diff ih (0,v) 1 (fun r _ => by change ((0 : E n),r • v) = _; simp)
  rw [← CompactSymbolTransform.coords_len]
  unfold mixed partials
  rw [List.foldr_append]
  induction coords α with
  | nil => exact freq _
  | cons v ds ih =>
    have he := hom_diff ih (v,0) 0 (fun r _ => by change (v,r • (0 : E n)) = _; simp)
    rw [sub_zero] at he
    exact he

def piece (χ : E n → ℂ) (a : Sym n) : Sym n := fun z => χ z.2 * a z

lemma smooth_piece (hc : SymbolCutoff χ) (ha : Hom U m a) :
    ContDiffOn ℝ ∞ (piece χ a) ((U : Set _) ×ˢ Set.univ) :=
  fun _ hz => (smoothCut U.isOpen ha.2 hc hz.1).contDiffWithinAt

lemma remainder_eq (a : Sym n) (χ : E n → ℂ) (f : ℕ → Sym n) (N : ℕ) :
    remainderSym a χ f N = a - ∑ i ∈ Finset.range N, piece χ (f i) := by
  funext z
  simp only [remainderSym,Pi.sub_apply,Finset.sum_apply,piece]

lemma rem_order (ha : ClassicalExpansion U m a χ f) (N : ℕ) :
    IsSymbol U (m-N) (remainderSym a χ f N) := by
  cases N with
  | zero => rw [remainder_eq]; simpa using ha.1
  | succ N => exact ha.2.2.2 _ (Nat.succ_pos _)

lemma lower_order (ha : IsSymbol U m a) (h : m ≤ l) : IsSymbol U l a := by
  refine ⟨ha.1,ha.2.1,?_⟩
  intro C hu hc α β
  obtain ⟨A,hA,ea⟩ := ha.2.2 C hu hc α β
  refine ⟨A,hA,fun x hx ξ => (ea x hx ξ).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ?_ (by gcongr)) hA)⟩
  unfold rho
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖ξ‖])

lemma piece_order (ha : ClassicalExpansion U m a χ f) (j : ℕ) :
    IsSymbol U (m-j) (piece χ (f j)) := by
  have h := symbol_sub (rem_order ha j) (lower_order (rem_order ha (j+1))
    (show m-((j+1 : ℕ) : ℝ) ≤ m-j by push_cast; linarith))
  rw [remainder_eq,remainder_eq,Finset.sum_range_succ] at h
  convert h using 1
  abel

lemma classical_mixed (ha : ClassicalExpansion U m a χ f) (α β : MI n) :
    ClassicalExpansion U (m-degree β) (mixed α β a) χ (fun j => mixed α β (f j)) := by
  have hm (j : ℕ) : Hom U (m-degree β-j) (mixed α β (f j)) := by
    rw [sub_right_comm]
    exact hom_mixed (ha.2.2.1 j) α β
  refine ⟨(C01_02.symbol_rules ha.1).1 α β,ha.2.1,hm,?_⟩
  intro N _
  have ht := (C01_02.symbol_rules (rem_order ha N)).1 α β
  rw [sub_right_comm] at ht
  let d := fun j => piece χ (f j)
  have hd (j : ℕ) : ContDiffOn ℝ ∞ (d j) ((U : Set (E n)) ×ˢ Set.univ) := smooth_piece ha.2.1 (show Hom U (m-j) (f j) from ha.2.2.1 j)
  have hsm (j) : Smoothing U (mixed α β (d j) - piece χ (mixed α β (f j))) := by
    intro t
    obtain ⟨R,hR⟩ := ha.2.1.2.2
    refine transfer (b := 0) U.isOpen
      (((C01_02.symbol_rules (piece_order ha j)).1 α β).2.1.sub
        (smooth_piece ha.2.1 (hm j))) (symbol_zero (U := U) (m := t)).2.2 R ?_
    intro z hz
    have e : d j =ᶠ[𝓝 z] f j := by
      filter_upwards [continuousAt_snd.norm.eventually (lt_mem_nhds hz)] with w hw
      simp [d,piece,hR w.2 hw]
    simp only [Pi.sub_apply,piece,hR _ hz,one_mul,mixed,pcongr e,sub_self,Pi.zero_apply]
  have hs := symbol_add ht (symbol_sum (Finset.range N) _ (fun j _ => hsm j (m-degree β-N)))
  apply symbol_of_compacts
  intro C hu _
  refine ⟨_,hs,fun x hx ξ => ?_⟩
  have hz : (x,ξ) ∈ (U : Set _) ×ˢ Set.univ := ⟨hu hx,trivial⟩
  have ho := U.isOpen.prod (isOpen_univ (X := E n))
  have hh : ContDiffOn ℝ ∞ (fun z => ∑ j ∈ Finset.range N, d j z)
      ((U : Set _) ×ˢ Set.univ) := ContDiffOn.sum fun j _ => hd j
  change _ = mixed α β (a - fun z => ∑ j ∈ Finset.range N, d j z) (x,ξ) + _
  simp only [mixed,psub ho ha.1.2.1 hh _ hz,Pi.sub_apply,psum ho d hd _ hz,
    Finset.sum_apply,Finset.sum_sub_distrib,remainderSym,piece]
  unfold d piece
  abel

/-- Collect the homogeneous coefficients of terms of successively lower orders.
The same triangular summation works for natural indices and for multi-indices. -/
lemma assemble {ι : Type} (I : ℕ → Finset ι) (d : ι → ℕ)
    (hi : ∀ i N, i ∈ I N ↔ d i < N) (t : ι → Sym n)
    (ha : IsSymbol U m a) (hc : SymbolCutoff χ)
    (ht : ∀ i, ∃ b, ClassicalExpansion U (m-d i) (t i) χ b)
    (hr : ∀ N : ℕ, 0 < N → IsSymbol U (m-N) (a - ∑ i ∈ I N, t i)) :
    ∃ b, ClassicalExpansion U m a χ b := by
  classical
  choose b hb using ht
  let g (k : ℕ) := ∑ i ∈ I (k+1), b i (k-d i)
  refine ⟨g,ha,hc,?_,?_⟩
  · intro k
    change Hom U (m-k) (g k)
    apply hom_sum
    intro i hi'
    have hle := Nat.le_of_lt_succ ((hi i _).mp hi')
    have h := (hb i).2.2.1 (k-d i)
    rw [Nat.cast_sub hle,show m - d i - ((k : ℝ)-d i) = m-k by ring] at h
    exact h
  intro N hN
  have hs : IsSymbol U (m-N) (∑ i ∈ I N, remainderSym (t i) χ (b i) (N-d i)) := by
    apply symbol_sum
    intro i h
    have he := rem_order (hb i) (N-d i)
    rw [Nat.cast_sub ((hi i N).mp h).le,show m - d i - ((N : ℝ)-d i) = m-N by ring] at he
    exact he
  have eq (z : E n × E n) : ∑ k ∈ Finset.range N, χ z.2 * g k z =
      ∑ i ∈ I N, ∑ j ∈ Finset.range (N-d i), χ z.2 * b i j z := by
    let F (k : ℕ) (i : ι) := if d i ≤ k then χ z.2 * b i (k-d i) z else 0
    have e (k) (hk : k ∈ Finset.range N) : χ z.2 * g k z = ∑ i ∈ I N, F k i := by
      have ef : (I N).filter (fun i => d i ≤ k) = I (k+1) := by
        ext i
        rw [Finset.mem_filter,hi,hi]
        have := Finset.mem_range.mp hk
        omega
      unfold F g
      rw [← Finset.sum_filter,ef,Finset.sum_apply,Finset.mul_sum]
    rw [Finset.sum_congr rfl e,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i h
    have hdi := (hi i N).mp h
    have e' := Finset.sum_range_add (fun k => F k i) (d i) (N-d i)
    rw [Nat.add_sub_of_le hdi.le] at e'
    rw [e',Finset.sum_eq_zero (s := Finset.range (d i)) (fun k hk =>
      show F k i = 0 by simp [F,not_le.mpr (Finset.mem_range.mp hk)]),zero_add]
    exact Finset.sum_congr rfl fun j _ => by simp [F]
  convert symbol_add (hr N hN) hs using 1
  funext z
  simp only [remainderSym,eq z,Pi.add_apply,Pi.sub_apply,Finset.sum_apply,Finset.sum_sub_distrib]
  abel

lemma classical_piece_mul (ha : ClassicalExpansion U m a χ f)
    (hb : ClassicalExpansion U l b χ g) (j : ℕ) :
    ClassicalExpansion U (m-j+l) (piece χ (f j) * b) χ (fun k => f j * g k) := by
  have ht := piece_order ha j
  have hp := (C01_02.symbol_rules ht).2.1 hb.1
  have hh (k : ℕ) : Hom U (m-j+l-k) (f j * g k) := by
    rw [add_sub_assoc]
    exact hom_mul (ha.2.2.1 j) (hb.2.2.1 k)
  refine ⟨hp,ha.2.1,hh,?_⟩
  intro N _
  have hr := (C01_02.symbol_rules ht).2.1 (rem_order hb N)
  rw [← add_sub_assoc] at hr
  obtain ⟨R,hR⟩ := ha.2.1.2.2
  refine transfer U.isOpen ?_ hr.2.2 R ?_
  · apply hp.2.1.sub
    exact ContDiffOn.sum fun k _ => smooth_piece ha.2.1 (hh k)
  · intro z hz
    simp only [remainderSym,piece,Pi.mul_apply,hR z.2 hz,one_mul,mul_sub,Finset.mul_sum]

lemma classical_mul (ha : ClassicalExpansion U m a χ f)
    (hb : ClassicalExpansion U l b χ g) :
    ∃ e, ClassicalExpansion U (m+l) (a*b) χ e := by
  refine assemble Finset.range id (fun i N => Finset.mem_range)
    (fun j => piece χ (f j) * b) ((C01_02.symbol_rules ha.1).2.1 hb.1) ha.2.1 ?_ ?_
  · intro j
    rw [id,show m+l-j = m-j+l by ring]
    exact ⟨_,classical_piece_mul ha hb j⟩
  intro N _
  have h := (C01_02.symbol_rules (rem_order ha N)).2.1 hb.1
  rw [remainder_eq,sub_mul,Finset.sum_mul,show m-N+l = m+l-N by ring] at h
  exact h

lemma classical_scale (ha : ClassicalExpansion U m a χ f) (c : ℂ) :
    ClassicalExpansion U m (fun z => c * a z) χ (fun j z => c * f j z) := by
  refine ⟨symbol_scale ha.1 c,ha.2.1,?_,?_⟩
  · intro j
    refine ⟨?_,contDiffOn_const.mul (ha.2.2.1 j).2⟩
    intro x hx ξ hξ r hr
    dsimp only
    rw [(ha.2.2.1 j).1 x hx ξ hξ r hr,mul_smul_comm]
  intro N _
  convert symbol_scale (rem_order ha N) c using 1
  funext z
  simp only [remainderSym,mul_sub,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma classical_product {c : Sym n} (ha : ClassicalSymbol U m a) (hb : ClassicalSymbol U l b)
    (hc : IsSymbol U (m+l) c)
    (hr : ∀ N : ℕ, 1 ≤ N → IsSymbol U (m+l-N) (c-expansion a b N)) :
    ClassicalSymbol U (m+l) c := by
  obtain ⟨χ,f,hf⟩ := ha
  obtain ⟨ψ,g,hg⟩ := hb
  have hg' := C01_01.change_cutoff hg hf.2.1
  refine ⟨χ,assemble (indices n) degree (fun _ _ => index_mem)
    (fun α => term α a b) hc hf.2.1 ?_ ?_⟩
  · intro α
    obtain ⟨d,hd⟩ := classical_mul (classical_mixed hf 0 α) (classical_mixed hg' α 0)
    rw [show degree (0 : MI n) = 0 by simp [degree],Nat.cast_zero,sub_zero,
      show m-degree α+l = m+l-degree α by ring] at hd
    exact ⟨_,classical_scale hd (factor α)⟩
  · intro N hN
    rw [← expansion_eq]
    exact hr N hN

end ClassicalCalculus

lemma product_local (u : ProperCalculus.Expected.uniqueSymbol)
    {M : Kernel U} (hk : IsProperPsi m K) (hl : IsProperPsi l L)
    (h : ProductKernel K L M) (ha : HasLocalLeftSymbol V m K a)
    (hb : HasLocalLeftSymbol V l L b) :
    ∃ c, HasLocalLeftSymbol V (m+l) M c ∧ SymbolProduct V m l a b c := by
  obtain ⟨c,hc,ec⟩ := global_product_symbol hk hl h
  have hv : V ≤ U := by obtain ⟨_,⟨hv,_⟩,_⟩ := ha; exact hv
  have hs := symbol_mono hv hc
  have e : HasLocalLeftSymbol V (m+l) M c :=
    ⟨restrictKernel V M,⟨hv,fun φ => (restrict_eval hv φ).symm⟩,hs,
      restrictKernel V M,restrict_amp hv ec,0,contDiffOn_const,fun φ => by simp [kernelPairing]⟩
  have hr := product_expansion u hk hl h ha hb e
  exact ⟨c,e,fun N _ => hr N,
    ⟨(C01_02.symbol_rules (local_symbol ha)).2.1 (local_symbol hb),
      by simpa [expansion_one] using hr 1⟩,
    fun ca cb => classical_product ca cb hs (fun N _ => hr N)⟩

theorem composition_conditional (u : ProperCalculus.Expected.uniqueSymbol) :
    Expected.composition := by
  intro n U m l K L hk hl
  obtain ⟨M,h,hp⟩ := proper_product hk hl
  have ho := product_order hk hl h
  refine ⟨M,h,⟨ho,hp⟩,?_,fun _ _ _ => product_local u hk hl h⟩
  intro ck cl
  refine ⟨ho,?_⟩
  intro x hx
  obtain ⟨V,hv,a,ha,ca⟩ := ck.2 x hx
  obtain ⟨W,hw,b,hb,cb⟩ := cl.2 x hx
  obtain ⟨c,hc,_,_,cc⟩ := product_local u hk hl h
    (restrict_local (W := V ⊓ W) inf_le_left ha) (restrict_local inf_le_right hb)
  exact ⟨V ⊓ W,⟨hv,hw⟩,c,hc,cc (classical_mono inf_le_left ca) (classical_mono inf_le_right cb)⟩

theorem matrixComposition_conditional (u : ProperCalculus.Expected.uniqueSymbol) :
    Expected.matrixComposition :=
  matrix_of_scalar (composition_conditional u)

end JointExpansions.AN19.Composition

theorem _root_.«JointExpansions».«AN19».«Composition».«composition» : _root_.«JointExpansions».«AN19».«Composition».«Expected».«composition» :=
  @_root_.«JointExpansions».«AN19».«Composition».«composition_conditional» (@_root_.«JointExpansions».«AN19».«ProperCalculus».«uniqueSymbol»)
theorem _root_.«JointExpansions».«AN19».«Composition».«matrixComposition» : _root_.«JointExpansions».«AN19».«Composition».«Expected».«matrixComposition» :=
  @_root_.«JointExpansions».«AN19».«Composition».«matrixComposition_conditional» (@_root_.«JointExpansions».«AN19».«ProperCalculus».«uniqueSymbol»)
