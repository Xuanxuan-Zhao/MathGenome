import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PowerStableClasses

/-!
# Stabilization for the degree-zero configuration assembly

Compact support bounds let us work with projection matrices and based unitary
loops of a single finite size. The compact parameter spaces of labeled bases
give the inverse constructions, including for families without a global basis.

The finite matrix argument uses Laurent approximation as in Hatcher, *Vector
Bundles & K-Theory*, §2.1, Proposition 2.4. To linearize, we clear negative
powers by multiplying by z^r and evaluate at a cyclic shift with one edge
weighted by z. Taking the cycle longer than the degree makes this pencil
affine in z. Unitary diagonalization preserves the uniform defect bound.

For a nearly unitary pencil F, the Hermitian part of F(-1) F(1)⁻¹ has a
negative spectral projection. This construction varies continuously and
recovers the projection of an exact rotation. On the cyclic lift of a
rotation, it adds r full copies of the ambient space. This proves equality
after stabilization. For generation we move the shift to a diagonal loop
and use the compensating r copies as the subtrahend.
-/

noncomputable section
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs P202.Cellular
open scoped ComplexConjugate unitInterval
universe u v
namespace IndexGeometry.TOP05.PowerStableClasses
open PowerSpec
variable {X : BasedSpace.{u}}

/-- Matrix entries of the finite rank spectral operator with weight w. -/
def entry (w : X → ℂ) (a : Raw X) (p q : ℕ) :=
  ∑ i, w (a.2.2.label i) * a.2.2.frame.vec i p * conj (a.2.2.frame.vec i q)

theorem entry_zero (w : X → ℂ) (a : Raw X) {p : ℕ} (hp : a.2.1 ≤ p) (q : ℕ) :
    entry w a p q = 0 := by simp [entry, fun i => a.2.2.frame.bound i p hp]

theorem eigen (w : X → ℂ) (a : Raw X) (x : X) (N : ℕ) (hN : a.2.1 ≤ N)
    (p : ℕ) {v : Vec} (hv : v ∈ fiber a x) :
    ∑ q ∈ Finset.range N, entry w a p q * v q = w x * v p := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨i,_,rfl,rfl⟩ := h
    simp only [entry, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have ort (j : Fin a.1) :
        ∑ q ∈ Finset.range N, conj (a.2.2.frame.vec j q) * a.2.2.frame.vec i q =
          if j = i then 1 else 0 := by
      rw [← a.2.2.frame.orth j i]
      exact (Finset.sum_subset (Finset.range_mono hN) (by
        intro q _ hq
        rw [a.2.2.frame.bound i q (le_of_not_gt (mt Finset.mem_range.mpr hq)), mul_zero])).symm
    simp_rw [← Finset.mul_sum, ort]
    simp
  | zero => simp
  | add a b _ _ ha hb => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha, hb]
  | smul r a _ ha =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum, ha]

theorem entry_mul (w d : X → ℂ) (hd : d X.point = 0)
    (a b : Raw X) (h : fiber a = fiber b) (N : ℕ) (hN : a.2.1 ≤ N) (p r : ℕ) :
    ∑ q ∈ Finset.range N, entry w a p q * entry d b q r =
      entry (fun x => w x * d x) b p r := by
  conv_lhs => arg 2; ext; rhs; unfold entry
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold entry
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : b.2.2.label i = X.point
  · simp [hi, hd]
  have hv : b.2.2.frame.vec i ∈ fiber a (b.2.2.label i) := by
    rw [h]
    exact Submodule.subset_span ⟨i, hi, rfl, rfl⟩
  have e := eigen w a _ N hN p hv
  unfold entry at e
  calc
    _ = (∑ q ∈ Finset.range N, entry w a p q * b.2.2.frame.vec i q) *
        (d (b.2.2.label i) * conj (b.2.2.frame.vec i r)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro q _
          unfold entry
          ring
    _ = _ := by unfold entry; rw [e]; ring

theorem adj_entry (w : X → ℂ) (a : Raw X) (p q : ℕ) :
    conj (entry (fun x => conj (w x)) a q p) = entry w a p q := by
  simp only [entry, map_sum, map_mul, starRingEnd_self_apply]
  apply Finset.sum_congr rfl
  intros
  ring

theorem entry_eq (w : X → ℂ) (hw : w X.point = 0)
    (a b : Raw X) (h : fiber a = fiber b) (p r : ℕ) :
    entry w a p r = entry w b p r := by
  classical
  let d : X → ℂ := fun x => if x = X.point then 0 else 1
  let N := max a.2.1 b.2.1
  have e := entry_mul w d (by simp [d]) a b h N (le_max_left ..) p r
  have g := congrArg (conj : ℂ → ℂ) (entry_mul (fun x => conj (d x))
    (fun x => conj (w x)) (by simp [hw]) b a h.symm N (le_max_right ..) r p)
  have e₁ : (fun x => w x * d x) = w := by
    funext x
    by_cases hx : x = X.point <;> simp [d,hx,hw]
  have e₂ : (fun x => conj (d x) * conj (w x)) = fun x => conj (w x) := by
    funext x
    by_cases hx : x = X.point <;> simp [d,hx,hw]
  rw [e₁] at e
  rw [e₂, map_sum, adj_entry] at g
  rw [← e, ← g]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_mul, adj_entry, adj_entry, mul_comm]

def coeff (w : X → ℂ) (hw : w X.point = 0) (c : Config X) (p q : ℕ) : ℂ :=
  Quotient.lift (fun a => entry w a p q) (fun a b h => entry_eq w hw a b h p q) c

private theorem forgetK {B : Type u} [t : TopologicalSpace B] :
    @Continuous B B (TopologicalSpace.compactlyGenerated.{u} B) t id :=
  continuous_from_compactlyGenerated _ fun _ g => g.continuous

theorem entry_cont (w : X → ℂ) (hc : Continuous w) (k N p q : ℕ) :
    Continuous fun a : Stage X k N => entry w ⟨k,N,a⟩ p q := by
  have h : Continuous (fun a : Stage X k N => (a.label,a.frame)) :=
    @Continuous.comp _ _ _ _
      (TopologicalSpace.induced (fun a : Stage X k N => (a.label,a.frame)) inferInstance)
      _ _ _ continuous_induced_dom (@forgetK _ (TopologicalSpace.induced (fun a : Stage X k N => (a.label,a.frame)) inferInstance))
  have v (i : Fin k) : Continuous fun a : Stage X k N => a.frame.vec i :=
    (continuous_apply i).comp (continuous_induced_dom.comp h.snd)
  unfold entry
  refine continuous_finsetSum (f := fun i (a : Stage X k N) => w (a.label i) * a.frame.vec i p * conj (a.frame.vec i q)) Finset.univ ?_
  intro i _
  exact ((hc.comp ((continuous_apply i).comp h.fst)).mul
    ((continuous_apply p).comp (v i))).mul (continuous_star.comp ((continuous_apply q).comp (v i)))

theorem coeff_cont (w : X → ℂ) (hw : w X.point = 0) (hc : Continuous w) (p q : ℕ) :
    Continuous fun c => coeff w hw c p q := by
  apply (isQuotientMap_quotient_mk' (s := Setoid.ker (@fiber X))).continuous_iff.mpr
  exact continuous_sigma fun k => continuous_sigma fun N => entry_cont w hc k N p q

/-- The quotient topology permits independent open tests in every row,
provided each test accepts a zero row. -/
theorem row_open (w : X → ℂ) (hw : w X.point = 0) (hc : Continuous w)
    (q : ℕ → ℕ) (U : ℕ → Set ℂ) (ho : ∀ i, IsOpen (U i)) (hz : ∀ i, 0 ∈ U i)
    (n : ℕ) : IsOpen {c : Config X | ∀ i ≥ n, coeff w hw c i (q i) ∈ U i} := by
  apply (isQuotientMap_quotient_mk' (s := Setoid.ker (@fiber X))).isCoinducing.isOpen_preimage.mp
  apply isOpen_sigma_iff.mpr
  intro k
  apply isOpen_sigma_iff.mpr
  intro N
  change IsOpen {a : Stage X k N | ∀ i ≥ n, entry w ⟨k,N,a⟩ i (q i) ∈ U i}
  have e : {a : Stage X k N | ∀ i ≥ n, entry w ⟨k,N,a⟩ i (q i) ∈ U i} =
      ⋂ i : Fin N, ⋂ (_ : n ≤ i.val), {a : Stage X k N | entry w ⟨k,N,a⟩ i (q i) ∈ U i} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h i => h i, fun h i hi => ?_⟩
    by_cases hN : i < N
    · exact h ⟨i,hN⟩ hi
    rw [entry_zero w _ (show N ≤ i from le_of_not_gt hN)]
    exact hz i
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
    (ho i).preimage (entry_cont w hc k N i (q i))

theorem compact_rows (w : X → ℂ) (hw : w X.point = 0) (hc : Continuous w)
    {K : Set (Config X)} (hK : IsCompact K) :
    ∃ n : ℕ, ∀ c ∈ K, ∀ i ≥ n, ∀ j, coeff w hw c i j = 0 := by
  classical
  have pick (i : ℕ) : ∃ (j : ℕ) (U : Set ℂ), IsOpen U ∧ 0 ∈ U ∧
      ((∀ c ∈ K, coeff w hw c i j ∈ U) → ∀ c ∈ K, ∀ r, coeff w hw c i r = 0) := by
    by_cases h : ∀ c ∈ K, ∀ r, coeff w hw c i r = 0
    · exact ⟨0, Set.univ, isOpen_univ, Set.mem_univ _, fun _ => h⟩
    push Not at h
    obtain ⟨c,hc,j,hj⟩ := h
    exact ⟨j, {coeff w hw c i j}ᶜ, isClosed_singleton.isOpen_compl,
      Ne.symm hj, fun g => (g c hc rfl).elim⟩
  choose q U ho hz ht using pick
  let V (n : ℕ) := {c : Config X | ∀ i ≥ n, coeff w hw c i (q i) ∈ U i}
  have cover : K ⊆ ⋃ n, V n := by
    intro c _
    induction c using Quotient.inductionOn with
    | _ a =>
      apply Set.mem_iUnion.mpr
      refine ⟨a.2.1, fun i hi => ?_⟩
      change entry w a i (q i) ∈ U i
      rw [entry_zero w a hi]
      exact hz i
  have mono : Monotone V := fun _ _ h _ hv i hi => hv i (h.trans hi)
  obtain ⟨n,hn⟩ := hK.elim_directed_cover V (row_open w hw hc q U ho hz) cover mono.directed_le
  exact ⟨n, fun c hc i hi => ht i (fun d hd => hn hd i hi) c hc⟩

def Supported (c : Config X) (n : ℕ) : Prop :=
  ∀ x : X, ∀ v ∈ atLabel c x, ∀ p ≥ n, v p = 0

theorem compact_support (w : X → ℂ) (hw : ∀ x, w x = 0 ↔ x = X.point)
    (hc : Continuous w) {K : Set (Config X)} (hK : IsCompact K) :
    ∃ n, ∀ c ∈ K, Supported c n := by
  obtain ⟨n,hn⟩ := compact_rows w ((hw _).mpr rfl) hc hK
  refine ⟨n, ?_⟩
  intro c
  induction c using Quotient.inductionOn with
  | _ a =>
    intro h x v hv p hp
    change v ∈ fiber a x at hv
    by_cases hx : x = X.point
    · subst x
      simp [fiber] at hv
      simp [hv]
    have e := eigen w a x _ le_rfl p hv
    have ez : ∀ j, entry w a p j = 0 := hn _ h p hp
    simp only [ez, zero_mul, Finset.sum_const_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (mt (hw x).mp hx)

def heightRaw (a : I × Bool) : ℂ :=
  if a.2 then (a.1.val : ℂ) * (1 - (a.1.val : ℂ)) else 0

theorem height_zero (a : I × Bool) :
    heightRaw a = 0 ↔ a.1 = 0 ∨ a.1 = 1 ∨ a.2 = false := by
  rcases a with ⟨t, _ | _⟩
  · simp [heightRaw]
  simp only [heightRaw, ite_true, mul_eq_zero, sub_eq_zero, Complex.ofReal_eq_zero,
    Bool.true_eq_false, or_false]
  rw [@eq_comm ℂ 1 (t.val : ℂ), ← Complex.ofReal_one, Complex.ofReal_inj]
  exact or_congr (Subtype.ext_iff (a1 := t) (a2 := 0)).symm (Subtype.ext_iff (a1 := t) (a2 := 1)).symm

def height : sphere 1 → ℂ :=
  Quot.lift heightRaw (fun a b h => ((height_zero a).mpr h.1).trans ((height_zero b).mpr h.2).symm)

theorem height_cont : Continuous height := by
  unfold height
  apply continuous_quot_lift
  have e : heightRaw = fun a => (if a.2 then (1 : ℂ) else 0) *
      ((a.1.val : ℂ) * (1 - (a.1.val : ℂ))) := by
    funext a
    unfold heightRaw
    split <;> simp
  rw [e]
  exact ((continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℂ) else 0)).comp
    continuous_snd).mul (by fun_prop)

theorem height_eq (x : sphere 1) : height x = 0 ↔ x = (sphere 1).point := by
  constructor
  · induction x using Quot.inductionOn with
    | _ a =>
      intro h
      exact Quot.sound ⟨(height_zero a).mp h, Or.inl rfl⟩
  · rintro rfl
    exact (height_zero (0,false)).mpr (Or.inl rfl)

theorem test_compact (A : Type v) [TopologicalSpace A] [CWStructure A]
    [Finite (Σ n, Cell A n)] : CompactSpace A := by
  have h : (⋃ d : Σ n, Cell A n, closedCell A d.1 d.2) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ n, ⋃ c : Cell A n, openCell A n c := by
      rw [CWStructure.cover]
      trivial
    obtain ⟨n,hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨c,t,rfl⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨n,c⟩,interiorInclusion n t,rfl⟩
  constructor
  rw [← h]
  exact isCompact_iUnion fun d => isCompact_range (characteristic A d.1 d.2).continuous

variable {A : Type v} [TopologicalSpace A]

theorem bounded_loops [CompactSpace A] (y : C(A,L)) :
    ∃ n, ∀ x t, Supported (X := sphere 1) (asPath (y x) t) n := by
  let g : A × I → Config (sphere 1) := fun p => asPath (y p.1) p.2
  have hg : Continuous g := by
    have h : Continuous fun p : A × I => asPath (y p.1) := y.continuous.comp continuous_fst
    exact h.eval continuous_snd
  obtain ⟨n,hn⟩ := compact_support height height_eq height_cont (isCompact_range hg)
  exact ⟨n,fun x t => hn _ ⟨(x,t),rfl⟩⟩

def indicator : sphere 0 → ℂ := fun b : Bool => if b then 1 else 0

theorem bounded_planes [CompactSpace A] (a : C(A,M)) :
    ∃ n, ∀ x, Supported (X := sphere 0) (a x) n := by
  have e : ∀ x, indicator x = 0 ↔ x = (sphere 0).point := by
    change ∀ x : Bool, indicator x = 0 ↔ x = false
    intro x
    cases x <;> simp [indicator]
  have h : Continuous indicator := continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℂ) else 0)
  obtain ⟨n,hn⟩ := compact_support indicator e h (isCompact_range a.continuous)
  exact ⟨n, fun x => hn _ ⟨x,rfl⟩⟩

/-- Restriction of the finite rank operator to the first n coordinates. -/
def spectral (n : ℕ) (w : X → ℂ) (hw : w X.point = 0) (c : Config X) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => coeff w hw c i j

theorem spectral_cont (n : ℕ) (w : X → ℂ) (hw : w X.point = 0) (hc : Continuous w) :
    Continuous (spectral n w hw) := by
  exact continuous_pi fun i => continuous_pi fun j => coeff_cont w hw hc i j

theorem coeff_zero (w : X → ℂ) (hw : w X.point = 0)
    {n : ℕ} {c : Config X} (hc : Supported c n) {p : ℕ} (hp : n ≤ p) (q : ℕ) :
    coeff w hw c p q = 0 := by
  induction c using Quotient.inductionOn with
  | _ a =>
    change entry w a p q = 0
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : a.2.2.label i = X.point
    · simp [h,hw]
    have e := hc _ (a.2.2.frame.vec i)
      (show a.2.2.frame.vec i ∈ fiber a (a.2.2.label i) from
        Submodule.subset_span ⟨i,h,rfl,rfl⟩) p hp
    rw [e, mul_zero, zero_mul]

theorem spectral_mul (w d : X → ℂ) (hw : w X.point = 0) (hd : d X.point = 0)
    {n : ℕ} {c : Config X} (hc : Supported c n) :
    spectral n w hw c * spectral n d hd c =
      spectral n (fun x => w x * d x) (by simp [hw]) c := by
  ext i j : 1
  rw [Matrix.mul_apply]
  induction c using Quotient.inductionOn with
  | _ a =>
    change ∑ k : Fin n, entry w a i k * entry d a k j = entry (fun x => w x * d x) a i j
    rw [← Finset.sum_range (fun k => entry w a i k * entry d a k j)]
    refine Eq.trans ?_ (entry_mul w d hd a a rfl (max n a.2.1) (le_max_right ..) i j)
    apply Finset.sum_subset (Finset.range_mono (le_max_left ..))
    intro k _ hk
    have e : entry d a k j = 0 := coeff_zero d hd hc (le_of_not_gt (mt Finset.mem_range.mpr hk)) j
    rw [e, mul_zero]

theorem spectral_star (n : ℕ) (w : X → ℂ) (hw : w X.point = 0) (c : Config X) :
    (spectral n w hw c).conjTranspose =
      spectral n (fun x => conj (w x)) (by simp [hw]) c := by
  ext i j : 1
  induction c using Quotient.inductionOn with
  | _ a =>
    change conj (entry w a j i) = entry (fun x => conj (w x)) a i j
    simp only [entry, map_sum, map_mul, starRingEnd_self_apply]
    apply Finset.sum_congr rfl
    intros
    ring

theorem spectral_add (n : ℕ) (w d : X → ℂ) (hw : w X.point = 0) (hd : d X.point = 0)
    (c : Config X) :
    spectral n w hw c + spectral n d hd c =
      spectral n (fun x => w x + d x) (by simp [hw,hd]) c := by
  ext i j : 1
  induction c using Quotient.inductionOn with
  | _ a =>
    change entry w a i j + entry d a i j = entry (fun x => w x + d x) a i j
    simp [entry, add_mul, Finset.sum_add_distrib]

theorem spectral_vanish (n : ℕ) (w : X → ℂ) (hw : w X.point = 0)
    (c : Config X) (h : ∀ x, w x = 0) : spectral n w hw c = 0 := by
  ext i j : 1
  induction c using Quotient.inductionOn with
  | _ a =>
    change entry w a i j = 0
    simp [entry,h]

def phase (t : I) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t.val)

def deltaRaw (a : I × Bool) : ℂ := if a.2 then phase a.1 - 1 else 0

theorem delta_zero (a : I × Bool) (h : a.1 = 0 ∨ a.1 = 1 ∨ a.2 = false) :
    deltaRaw a = 0 := by
  rcases h with h|h|h <;> simp [deltaRaw,h,phase,Complex.exp_two_pi_mul_I]

def delta : sphere 1 → ℂ :=
  Quot.lift deltaRaw (fun a b h => (delta_zero a h.1).trans (delta_zero b h.2).symm)

theorem delta_base : delta (sphere 1).point = 0 := delta_zero (0,false) (Or.inl rfl)

theorem delta_cont : Continuous delta := by
  unfold delta
  apply continuous_quot_lift
  have e : deltaRaw = fun a => (if a.2 then (1 : ℂ) else 0) * (phase a.1 - 1) := by
    funext a
    unfold deltaRaw
    split <;> simp
  rw [e]
  exact ((continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℂ) else 0)).comp
    continuous_snd).mul (by unfold phase; fun_prop)

theorem phase_unit (t : I) : conj (phase t) * phase t = 1 := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring_nf
  simp

def unitaryMatrix (n : ℕ) (c : Config (sphere 1)) :=
  1 + spectral n delta delta_base c

theorem unitary_cont (n : ℕ) : Continuous (unitaryMatrix n) :=
  continuous_const.add (spectral_cont _ _ _ delta_cont)

theorem unitary_mem {n : ℕ} {c : Config (sphere 1)} (hc : Supported c n) :
    unitaryMatrix n c ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  unfold unitaryMatrix
  rw [star_add,star_one,add_mul,one_mul,mul_add,mul_one,add_assoc]
  change 1 + (spectral n delta delta_base c +
    ((spectral n delta delta_base c).conjTranspose +
    (spectral n delta delta_base c).conjTranspose * spectral n delta delta_base c)) = 1
  rw [spectral_star, spectral_mul _ _ _ _ hc, spectral_add, spectral_add]
  suffices h : ∀ x, delta x + (conj (delta x) + conj (delta x) * delta x) = 0 by
    rw [spectral_vanish _ _ _ _ h,add_zero]
  intro x
  induction x using Quot.inductionOn with
  | _ a =>
    change deltaRaw a + (conj (deltaRaw a) + conj (deltaRaw a) * deltaRaw a) = 0
    rcases a with ⟨t, _ | _⟩
    · simp [deltaRaw]
    simp only [deltaRaw, ite_true, map_sub, map_one]
    linear_combination phase_unit t

theorem indicator_base : indicator (sphere 0).point = 0 := rfl

def projection (n : ℕ) (c : Config (sphere 0)) := spectral n indicator indicator_base c

theorem projection_cont (n : ℕ) : Continuous (projection n) :=
  spectral_cont _ _ _ (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℂ) else 0))

theorem spectral_congr (n : ℕ) (w d : X → ℂ) (hw : w X.point = 0) (hd : d X.point = 0)
    (c : Config X) (h : w = d) : spectral n w hw c = spectral n d hd c := by subst d; rfl

theorem projection_idem {n : ℕ} {c : Config (sphere 0)} (hc : Supported c n) :
    projection n c * projection n c = projection n c := by
  unfold projection
  rw [spectral_mul _ _ _ _ hc]
  have e : (fun x => indicator x * indicator x) = indicator := by
    funext (x : Bool)
    cases x <;> simp [indicator]
  exact spectral_congr _ _ _ _ _ _ e

theorem projection_star (n : ℕ) (c : Config (sphere 0)) :
    (projection n c).conjTranspose = projection n c := by
  unfold projection
  rw [spectral_star]
  have e : (fun x => conj (indicator x)) = indicator := by
    funext (x : Bool)
    cases x <;> simp [indicator]
  exact spectral_congr _ _ _ _ _ _ e

theorem assembly_matrix (f : Assembly (sphere 0)) (hf : IsAssembly f)
    (n : ℕ) (c : Config (sphere 0)) (t : I) :
    unitaryMatrix n (asPath (f c) t) = 1 + (phase t - 1) • projection n c := by
  induction c using Quotient.inductionOn with
  | _ a =>
    change unitaryMatrix n (asPath (f (proj _ a)) t) = _
    rw [hf a t]
    unfold unitaryMatrix
    congr 1
    ext i j : 1
    change entry delta (relabel (Y := sphere 1) (suspMk (sphere 0) t) a) i j =
      (phase t - 1) * entry indicator a i j
    unfold entry
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have e (b : Bool) : delta (suspMk (sphere 0) t b) = (phase t - 1) * indicator b := by
      change deltaRaw (t,b) = _
      cases b <;> simp [deltaRaw,indicator]
    simp only [relabel, mul_assoc]
    exact (congrArg (fun z => z * (a.2.2.frame.vec k i * conj (a.2.2.frame.vec k j)))
      (e (a.2.2.label k))).trans (mul_assoc _ _ _)


theorem supported_mono {c : Config X} {n m : ℕ} (hc : Supported c n) (h : n ≤ m) :
    Supported c m := fun x v hv p hp => hc x v hv p (h.trans hp)

theorem coeff_eigen (w : X → ℂ) (hw : w X.point = 0)
    {n : ℕ} {c : Config X} (hc : Supported c n) (x : X)
    {v : Vec} (hv : v ∈ atLabel c x) (p : ℕ) :
    ∑ q ∈ Finset.range n, coeff w hw c p q * v q = w x * v p := by
  induction c using Quotient.inductionOn with
  | _ a =>
    change ∑ q ∈ Finset.range n, entry w a p q * v q = w x * v p
    refine Eq.trans ?_ (eigen w a x (max n a.2.1) (le_max_right ..) p hv)
    apply Finset.sum_subset (Finset.range_mono (le_max_left ..))
    intro k _ hk
    rw [hc x v hv k (le_of_not_gt (mt Finset.mem_range.mpr hk)), mul_zero]

theorem projection_column (c : Config (sphere 0)) (q : ℕ) :
    (fun p => coeff indicator indicator_base c p q) ∈ atLabel c true := by
  induction c using Quotient.inductionOn with
  | _ a =>
    change (fun p => entry indicator a p q) ∈ fiber a true
    let b := a.2.2
    have e : (fun p => entry indicator a p q) =
        ∑ i, (indicator (b.label i) * conj (b.frame.vec i q)) • b.frame.vec i := by
      funext p
      rw [Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.smul_apply,smul_eq_mul]
      dsimp [b]
      ring
    rw [e]
    apply Submodule.sum_mem
    intro i _
    by_cases h : b.label i = true
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, show true ≠ false by decide, h, rfl⟩)
    have hf : b.label i = false := Bool.eq_false_iff.mpr h
    rw [hf, show indicator false = 0 from rfl, zero_mul, zero_smul]
    exact Submodule.zero_mem _

theorem projection_le {a b : Config (sphere 0)} {n : ℕ}
    (ha : Supported a n) (hb : Supported b n) (e : projection n a = projection n b) :
    atLabel a true ≤ atLabel b true := by
  intro v hv
  have ev : v = ∑ q ∈ Finset.range n, v q • (fun p => coeff indicator indicator_base b p q) := by
    funext p
    rw [Finset.sum_apply]
    have hv' := coeff_eigen indicator indicator_base ha true hv p
    rw [show indicator true = 1 by simp [indicator], one_mul] at hv'
    rw [← hv']
    apply Finset.sum_congr rfl
    intro q hq
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [mul_comm]
    by_cases hp : p < n
    · exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ =>
        v q * M ⟨p,hp⟩ ⟨q,Finset.mem_range.mp hq⟩) e
    rw [coeff_zero _ _ ha (le_of_not_gt hp),coeff_zero _ _ hb (le_of_not_gt hp)]
  rw [ev]
  exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (projection_column b q)

theorem projection_inj {a b : Config (sphere 0)} {n : ℕ}
    (ha : Supported a n) (hb : Supported b n) (e : projection n a = projection n b) : a = b := by
  have h : atLabel a = atLabel b := by
    funext (x : Bool)
    cases x with
    | true => exact le_antisymm (projection_le ha hb e) (projection_le hb ha e.symm)
    | false =>
      have base (c : Config (sphere 0)) : atLabel c (sphere 0).point = ⊥ := by
        induction c using Quotient.inductionOn with
        | _ d => change fiber d _ = ⊥; simp [fiber]
      exact (base a).trans (base b).symm
  revert h
  exact Quotient.inductionOn₂ a b fun _ _ h => Quotient.sound h

theorem matrix_empty (n : ℕ) : unitaryMatrix n (empty (sphere 1)) = 1 := by
  unfold unitaryMatrix
  have h : spectral n delta delta_base (empty (sphere 1)) = 0 := by
    ext i j : 1
    change entry delta ⟨0,0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i⟩ i j = 0
    simp [entry]
  rw [h,add_zero]

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def loopMatrices (n : ℕ) (y : C(A,L)) : C(A × I, Mat n) where
  toFun p := unitaryMatrix n (asPath (y p.1) p.2)
  continuous_toFun := by
    have h : Continuous fun p : A × I => asPath (y p.1) := y.continuous.comp continuous_fst
    exact (unitary_cont n).comp (h.eval continuous_snd)

theorem loop_endpoints (n : ℕ) (y : C(A,L)) (x : A) :
    loopMatrices n y (x,0) = 1 ∧ loopMatrices n y (x,1) = 1 :=
  ⟨(congrArg (unitaryMatrix n) (asPath (y x)).source).trans (matrix_empty n),
    (congrArg (unitaryMatrix n) (asPath (y x)).target).trans (matrix_empty n)⟩

theorem finite_loop [CWStructure A] [Finite (Σ n, Cell A n)] (y : C(A,L)) :
    ∃ n, ∀ m ≥ n, ∀ x t, Supported (X := sphere 1) (asPath (y x) t) m ∧
      loopMatrices m y (x,t) ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  let := test_compact A
  obtain ⟨n,hn⟩ := bounded_loops y
  exact ⟨n, fun _ h x t => ⟨supported_mono (hn x t) h,unitary_mem (supported_mono (hn x t) h)⟩⟩

def bott (n : ℕ) (a : C(A,M)) (x : A) (t : I) :=
  1 + (phase t - 1) • projection n (a x)

/-- Every homotopy in the hypothesis of stable equality gives a family
of based unitary loops interpolating the two explicit Bott matrices. -/
theorem finite_homotopy [CWStructure A] [Finite (Σ n, Cell A n)]
    (f : Assembly (sphere 0)) (hf : IsAssembly f) (a b : C(A,M))
    (h : (f.hom.comp a).Homotopic (f.hom.comp b)) :
    ∃ n, (∀ x, Supported (X := sphere 0) (a x) n ∧ Supported (X := sphere 0) (b x) n) ∧
      ∃ H : C((I × A) × I, Mat n),
        (∀ p, H p ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
        (∀ p, H (p,0) = 1 ∧ H (p,1) = 1) ∧
        (∀ x t, H ((0,x),t) = bott n a x t) ∧
        (∀ x t, H ((1,x),t) = bott n b x t) := by
  let := test_compact A
  obtain ⟨G⟩ := h
  obtain ⟨k,hk⟩ := bounded_planes a
  obtain ⟨l,hl⟩ := bounded_planes b
  obtain ⟨m,hm⟩ := bounded_loops G.toContinuousMap
  let n := max (max k l) m
  refine ⟨n,fun x => ⟨supported_mono (hk x) (by unfold n; omega),
    supported_mono (hl x) (by unfold n; omega)⟩, loopMatrices n G.toContinuousMap,
    fun p => unitary_mem (supported_mono (hm p.1 p.2) (le_max_right ..)),
    loop_endpoints n _, ?_, ?_⟩
  · intro x t
    change unitaryMatrix n (asPath (G (0,x)) t) = _
    refine (congrArg (fun z : L => unitaryMatrix n (asPath z t)) (G.map_zero_left x)).trans ?_
    exact assembly_matrix f hf n (a x) t
  · intro x t
    change unitaryMatrix n (asPath (G (1,x)) t) = _
    refine (congrArg (fun z : L => unitaryMatrix n (asPath z t)) (G.map_one_left x)).trans ?_
    exact assembly_matrix f hf n (b x) t


theorem phase_eq {s t : I} (h : phase s = phase t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have e : s.val = t.val + k := by
    have nz : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have e' : (s.val : ℂ) = t.val + k := by
      apply mul_left_cancel₀ nz
      rw [hk]
      ring
    exact_mod_cast e'
  have hs := s.property
  have ht := t.property
  rcases hs with ⟨hs,hs'⟩
  rcases ht with ⟨ht,ht'⟩
  have lo : (-1 : ℤ) ≤ k := by exact_mod_cast (show (-1 : ℝ) ≤ k by linarith)
  have hi : k ≤ 1 := by exact_mod_cast (show (k : ℝ) ≤ 1 by linarith)
  interval_cases k
  · right; left
    norm_num at e
    exact ⟨Subtype.ext (show s.val = 0 by linarith), Subtype.ext (show t.val = 1 by linarith)⟩
  · left
    apply Subtype.ext
    simpa using e
  · right; right
    norm_num at e
    exact ⟨Subtype.ext (show s.val = 1 by linarith), Subtype.ext (show t.val = 0 by linarith)⟩

theorem delta_injective : Function.Injective delta := by
  intro x y
  induction x using Quot.inductionOn with
  | _ a =>
    induction y using Quot.inductionOn with
    | _ b =>
      change deltaRaw a = deltaRaw b → _
      have hit (s : I) (h : phase s = 1) : s = 0 ∨ s = 1 := by
        rcases phase_eq (t := 0) (s := s) (by rw [h]; simp [phase]) with e|e|e
        · exact .inl e
        · exact .inl e.1
        · exact .inr e.1
      rcases a with ⟨s,_|_⟩ <;> rcases b with ⟨t,_|_⟩ <;> simp only [deltaRaw, Bool.false_eq_true, ite_false, ite_true]
      · intro _
        exact Quot.sound ⟨Or.inr (Or.inr rfl),Or.inr (Or.inr rfl)⟩
      · intro h
        rcases hit t (sub_eq_zero.mp h.symm) with e|e
        · exact Quot.sound ⟨Or.inr (Or.inr rfl),Or.inl e⟩
        · exact Quot.sound ⟨Or.inr (Or.inr rfl),Or.inr (Or.inl e)⟩
      · intro h
        rcases hit s (sub_eq_zero.mp h) with e|e
        · exact Quot.sound ⟨Or.inl e,Or.inr (Or.inr rfl)⟩
        · exact Quot.sound ⟨Or.inr (Or.inl e),Or.inr (Or.inr rfl)⟩
      · intro h
        rcases phase_eq (s := s) (t := t) (sub_left_inj.mp h) with e|⟨e,g⟩|⟨e,g⟩
        · subst s; rfl
        · exact Quot.sound ⟨Or.inl e,Or.inr (Or.inl g)⟩
        · exact Quot.sound ⟨Or.inr (Or.inl e),Or.inl g⟩

theorem coeff_left (w : X → ℂ) (hw : w X.point = 0)
    {n : ℕ} {c : Config X} (hc : Supported c n) (x : X)
    {v : Vec} (hv : v ∈ atLabel c x) (p : ℕ) :
    ∑ q ∈ Finset.range n, conj (v q) * coeff w hw c q p = w x * conj (v p) := by
  have hd : conj (w X.point) = 0 := by simp [hw]
  have e := congrArg (conj : ℂ → ℂ) (coeff_eigen (fun y => conj (w y)) hd hc x hv p)
  rw [map_sum,map_mul,starRingEnd_self_apply] at e
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro q _
  rw [map_mul,mul_comm]
  congr 1
  induction c using Quotient.inductionOn with
  | _ a => exact (adj_entry w a q p).symm

theorem orthogonal_of_equal (w : X → ℂ) (hw : w X.point = 0) (hi : Function.Injective w)
    {a b : Config X} {n : ℕ} (ha : Supported a n) (hb : Supported b n)
    (h : spectral n w hw a = spectral n w hw b)
    {x y : X} (hne : y ≠ x) {v u : Vec} (hv : v ∈ atLabel a x) (hu : u ∈ atLabel b y) :
    ∑ p ∈ Finset.range n, conj (u p) * v p = 0 := by
  have e : w x * (∑ p ∈ Finset.range n, conj (u p) * v p) =
      w y * (∑ p ∈ Finset.range n, conj (u p) * v p) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    simp_rw [mul_left_comm (w x) (conj _), ← coeff_eigen w hw ha x hv,
      ← mul_assoc (w y) (conj _) _, ← coeff_left w hw hb y hu, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro p hp
    have e' : coeff w hw a p q = coeff w hw b p q :=
      congrArg (fun m : Mat n => m ⟨p,Finset.mem_range.mp hp⟩ ⟨q,Finset.mem_range.mp hq⟩) h
    rw [e', mul_assoc]
  exact (mul_eq_zero.mp (by rw [sub_mul,e,sub_self] :
    (w x - w y) * (∑ p ∈ Finset.range n, conj (u p) * v p) = 0)).resolve_left
      (sub_ne_zero.mpr (hi.ne hne.symm))

theorem spectral_le (w : X → ℂ) (hw : w X.point = 0) (hi : Function.Injective w)
    {a b : Config X} {n : ℕ} (ha : Supported a n) (hb : Supported b n)
    (h : spectral n w hw a = spectral n w hw b) (x : X) : atLabel a x ≤ atLabel b x := by
  by_cases hx : x = X.point
  · subst x
    have base (c : Config X) : atLabel c X.point = ⊥ := by
      induction c using Quotient.inductionOn with
      | _ d => change fiber d _ = ⊥; simp [fiber]
    rw [base,base]
  intro v hv
  induction b using Quotient.inductionOn with
  | _ d =>
    let u := d.2.2.frame.vec
    let y := d.2.2.label
    let B (i : Fin d.1) := ∑ q ∈ Finset.range n, conj (u i q) * v q
    have repr : w x • v = ∑ i, (w (y i) * B i) • u i := by
      funext p
      rw [Pi.smul_apply,smul_eq_mul,← coeff_eigen w hw ha x hv,Finset.sum_apply]
      calc
        _ = ∑ q ∈ Finset.range n, entry w d p q * v q := by
          apply Finset.sum_congr rfl
          intro q hq
          congr 1
          by_cases hp : p < n
          · exact congrArg (fun m : Mat n => m ⟨p,hp⟩ ⟨q,Finset.mem_range.mp hq⟩) h
          exact (coeff_zero w hw ha (le_of_not_gt hp) q).trans
            (coeff_zero w hw hb (le_of_not_gt hp) q).symm
        _ = _ := by
          simp only [entry,Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          simp only [Pi.smul_apply,smul_eq_mul,B,Finset.mul_sum,Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro q _
          dsimp [u,y]
          ring
    have hm : w x • v ∈ fiber d x := by
      rw [repr]
      apply Submodule.sum_mem
      intro i _
      by_cases hy : y i = X.point
      · simp [hy,hw]
      have hu : u i ∈ fiber d (y i) := Submodule.subset_span ⟨i,hy,rfl,rfl⟩
      by_cases he : y i = x
      · rw [he] at hu
        exact Submodule.smul_mem _ _ hu
      have hz : B i = 0 := orthogonal_of_equal w hw hi ha hb h he hv hu
      simp [hz]
    have hne : w x ≠ 0 := hw ▸ hi.ne hx
    have hr := Submodule.smul_mem (fiber d x) (w x)⁻¹ hm
    rw [inv_smul_smul₀ hne] at hr
    exact hr

theorem spectral_inj (w : X → ℂ) (hw : w X.point = 0) (hi : Function.Injective w)
    {a b : Config X} {n : ℕ} (ha : Supported a n) (hb : Supported b n)
    (h : spectral n w hw a = spectral n w hw b) : a = b := by
  have e : atLabel a = atLabel b := funext fun x =>
    le_antisymm (spectral_le w hw hi ha hb h x) (spectral_le w hw hi hb ha h.symm x)
  revert e
  exact Quotient.inductionOn₂ a b fun _ _ e => Quotient.sound e

theorem unitary_inj {a b : Config (sphere 1)} {n : ℕ} (ha : Supported a n) (hb : Supported b n)
    (h : unitaryMatrix n a = unitaryMatrix n b) : a = b :=
  spectral_inj delta delta_base delta_injective ha hb (add_left_cancel h)

section Matrices
variable {n : ℕ}
abbrev UMat (n : ℕ) := unitary (Mat n)
open scoped Matrix.Norms.L2Operator
open private continuous_to_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

theorem compact_unitaries (m : ℕ) : CompactSpace (UMat m) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Mat m) 1).of_isClosed_subset isClosed_unitary
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases subsingleton_or_nontrivial (Mat m) with h|h
  · rw [Subsingleton.elim u 0,norm_zero]; exact zero_le_one
  exact (CStarRing.norm_of_mem_unitary hu).le

def columns (U : UMat n) : Frame n n where
  vec i j := if h : j < n then U.val ⟨j,h⟩ i else 0
  bound _ _ h := dite_eq_right (not_lt.mpr h)
  orth i j := by
    rw [Finset.sum_range]
    simp only [dite_eq_left (Fin.isLt _),Fin.eta]
    have e := congrArg (fun a : Mat n => a i j) U.property.1
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose] using e

theorem columns_cont (m : ℕ) : Continuous (@columns m) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases h : j < m
  · simp only [Function.comp_def,columns,dite_eq_left h]
    exact (continuous_apply i).comp ((continuous_apply (⟨j,h⟩ : Fin m)).comp continuous_subtype_val)
  · simp only [Function.comp_def,columns,dite_eq_right h]
    exact continuous_const

variable {B : BasedSpace.{0}} {D : Type} [TopologicalSpace D]

def chart (l : D → B) (p : (Fin n → D) × UMat n) : Config B :=
  proj B ⟨n,n,l ∘ p.1,columns p.2⟩

theorem stage_supported (k m : ℕ) (p : Stage B k m) :
    Supported (proj B ⟨k,m,p⟩) m := by
  intro x v hv i hi
  change v ∈ fiber (X := B) ⟨k,m,p⟩ x at hv
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j,_,_,rfl⟩ := h
    exact p.frame.bound j i hi
  | zero => rfl
  | add _ _ _ _ ha hb => simp [ha,hb]
  | smul r _ _ ha => simp [ha]

omit [TopologicalSpace D] in
theorem chart_supported (l : D → B) (p : (Fin n → D) × UMat n) :
    Supported (chart l p) n := stage_supported n n _

private theorem intoK {Z W : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [t : TopologicalSpace W] {g : Z → W} (h : Continuous g) :
    @Continuous Z W _ (@TopologicalSpace.compactlyGenerated.{0} W t) g :=
  @continuous_to_kification W t (CompHaus.of Z) ⟨g,h⟩

theorem chart_cont [CompactSpace D] [T2Space D] (l : D → B) (hl : Continuous l) (m : ℕ) :
    Continuous (chart (n := m) l) := by
  let := compact_unitaries m
  let F : ((Fin m → D) × UMat m) → Stage B m m := fun p => ⟨l ∘ p.1,columns p.2⟩
  let T (_ : Unit) := TopologicalSpace.induced (fun a : Stage B m m => (a.label,a.frame)) inferInstance
  have hF : @Continuous _ _ inferInstance (T ()) F :=
    continuous_induced_rng.mpr ((continuous_pi fun i =>
      hl.comp ((continuous_apply i).comp continuous_fst)).prodMk
        ((columns_cont m).comp continuous_snd))
  have h : Continuous (fun p : (Fin m → D) × UMat m => (⟨m,m,F p⟩ : Raw B)) :=
    continuous_sigmaMk.comp (continuous_sigmaMk.comp
      (@intoK _ _ _ _ _ (T ()) _ hF))
  exact continuous_quotient_mk'.comp h

omit [TopologicalSpace D] in
theorem spectral_chart (w : B → ℂ) (hw : w B.point = 0)
    (l : D → B) (p : (Fin n → D) × UMat n) :
    spectral n w hw (chart l p) =
      p.2.val * Matrix.diagonal (fun i => w (l (p.1 i))) * star p.2.val := by
  ext i j : 1
  change entry w ⟨n,n,l ∘ p.1,columns p.2⟩ i j = _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp [columns,Matrix.mul_diagonal,mul_comm]

open Complex NormedSpace selfAdjoint Unitary in
theorem exp_arg_matrix (U : UMat n) :
    NormedSpace.exp (Complex.I • (argSelfAdjoint U : Mat n)) = U.val := by
  have : ContinuousOn arg (spectrum ℂ U.val) := U.val.finite_spectrum.continuousOn _
  rw [argSelfAdjoint_coe, ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ),
    ← cfc_comp_smul .., ← cfc_comp' ..]
  conv_rhs => rw [← cfc_id' ℂ U.val]
  congr! 1 with y hy
  have hy₁ : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary U.2 hy
  have h : Complex.I * y.arg = log y :=
    Complex.ext (by simp [log_re, hy₁]) (by simp [log_im])
  simpa [← exp_eq_exp_ℂ, h] using exp_log (x := y) (by aesop)


theorem unitary_diagonal (U : UMat n) :
    ∃ (V : UMat n) (d : Fin n → ℂ), U.val = V.val * Matrix.diagonal d * star V.val := by
  let H := Unitary.argSelfAdjoint U
  have hH : (H.val).IsHermitian := H.property
  let V := hH.eigenvectorUnitary
  let d := RCLike.ofReal (K := ℂ) ∘ hH.eigenvalues
  refine ⟨V, NormedSpace.exp (Complex.I • d), ?_⟩
  have h : H.val = V.val * Matrix.diagonal d * star V.val := hH.spectral_theorem
  trans NormedSpace.exp (Complex.I • H.val)
  · exact (exp_arg_matrix U).symm
  rw [h, ← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul, ← Matrix.exp_diagonal]
  exact Matrix.exp_units_conj (Unitary.toUnits V) _

theorem phase_surj (z : ℂ) (hz : conj z * z = 1) : ∃ t : I, phase t = z := by
  rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq] at hz
  have h : ‖z‖ ^ 2 = 1 := by exact_mod_cast hz
  have hn : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  let w : Circle := ⟨z, by change z ∈ Metric.sphere (0 : ℂ) 1; simpa [Metric.mem_sphere] using hn⟩
  have hp := Real.pi_pos
  have lo := Complex.neg_pi_lt_arg z
  have hi := Complex.arg_le_pi z
  let r := if z.arg < 0 then z.arg + 2 * Real.pi else z.arg
  have hr : 0 ≤ r ∧ r ≤ 2 * Real.pi := by unfold r; split <;> constructor <;> linarith
  have er : Circle.exp r = w := by
    unfold r
    split
    · rw [Circle.exp_add_two_pi]; exact Circle.exp_arg w
    · exact Circle.exp_arg w
  let t : I := ⟨r / (2 * Real.pi),div_nonneg hr.1 (by positivity),
    (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr (by simpa using hr.2)⟩
  refine ⟨t,?_⟩
  change phase t = (w : ℂ)
  have e : 2 * Real.pi * t.val = r := mul_div_cancel₀ r (by positivity)
  trans (Circle.exp r : ℂ)
  · rw [Circle.coe_exp,← e]
    unfold phase
    push_cast
    ring_nf
  rw [er]

theorem conjugate_back (V : UMat n) (d : Mat n) :
    star V.val * (V.val * d * star V.val) * V.val = d := by
  rw [← mul_assoc, ← mul_assoc, V.property.1, one_mul, mul_assoc,V.property.1,mul_one]

theorem unitary_phases (U : UMat n) :
    ∃ (V : UMat n) (t : Fin n → I), U.val = V.val * Matrix.diagonal (phase ∘ t) * star V.val := by
  obtain ⟨V,d,e⟩ := unitary_diagonal U
  have hd : Matrix.diagonal d ∈ unitary (Mat n) := by
    rw [← conjugate_back V (Matrix.diagonal d),← e]
    exact (star V * U * V).property
  have ht (i : Fin n) : ∃ t, phase t = d i := by
    apply phase_surj
    have he := congrArg (fun m : Mat n => m i i) hd.1
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_diagonal] using he
  choose t ht using ht
  exact ⟨V,t,by rw [show phase ∘ t = d from funext ht,e]⟩

theorem proj_diagonal (P : Mat n) (h : P.IsHermitian) (he : P * P = P) :
    ∃ (V : UMat n) (b : Fin n → Bool), P =
      V.val * Matrix.diagonal (fun i => indicator (b i)) * star V.val := by
  let V := h.eigenvectorUnitary
  let d := RCLike.ofReal (K := ℂ) ∘ h.eigenvalues
  have e : P = V.val * Matrix.diagonal d * star V.val := h.spectral_theorem
  have h' : Matrix.diagonal d = star V.val * P * V.val := by rw [e,conjugate_back]
  have idm : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d := by
    rw [h', ← mul_assoc, mul_assoc (star V.val * P), ← mul_assoc V.val, V.property.2, one_mul,
      mul_assoc (star V.val), he]
  rw [Matrix.diagonal_mul_diagonal] at idm
  have ht (i : Fin n) : ∃ b : Bool, indicator b = d i := by
    have ed : d i * d i = d i := by
      simpa using congrArg (fun m : Mat n => m i i) idm
    rcases mul_eq_zero.mp (show d i * (d i - 1) = 0 by rw [mul_sub,ed,mul_one,sub_self]) with hi|hi
    · exact ⟨false, by simp [indicator,hi]⟩
    · exact ⟨true,by simp [indicator,sub_eq_zero.mp hi]⟩
  choose b hb using ht
  exact ⟨V,b,by rw [show (fun i => indicator (b i)) = d from funext hb,e]⟩

theorem chart_lift [CompactSpace D] [T2Space D] (l : D → B) (hl : Continuous l)
    (m : Config B → Mat n) (hm : Continuous m)
    (hi : ∀ {a b}, Supported a n → Supported b n → m a = m b → a = b)
    (g : C(A,Mat n)) (hg : ∀ x, ∃ p, m (chart l (n := n) p) = g x) :
    ∃ c : C(A,Config B), (∀ x, Supported (c x) n) ∧ ∀ x, m (c x) = g x := by
  let := compact_unitaries n
  choose p hp using hg
  have hc := chart_cont l hl n
  have h : Continuous (fun x => chart l (p x)) := by
    apply continuous_iff_isClosed.mpr
    intro s hs
    have e : (fun x => chart l (p x)) ⁻¹' s = g ⁻¹' ((m ∘ chart (n := n) l) '' (chart l ⁻¹' s)) := by
      ext x
      constructor
      · intro hx
        exact ⟨p x,hx,hp x⟩
      · rintro ⟨q,hq,hqx⟩
        have he := hi (chart_supported l q) (chart_supported l (p x)) (hqx.trans (hp x).symm)
        change chart l (p x) ∈ s
        rw [← he]
        exact hq
    rw [e]
    exact ((hm.comp hc).isClosedMap _ (hs.preimage hc)).preimage g.continuous
  exact ⟨⟨_,h⟩, fun x => chart_supported l (p x),hp⟩

theorem lift_projection (g : C(A,Mat n)) (hg : ∀ x, (g x).IsHermitian)
    (he : ∀ x, g x * g x = g x) :
    ∃ c : C(A,M), (∀ x, Supported (X := sphere 0) (c x) n) ∧
      ∀ x, projection n (c x) = g x := by
  refine chart_lift (B := sphere 0) (D := Bool) (fun b : Bool => b) (by exact continuous_of_discreteTopology)
    _ (projection_cont n) (fun ha hb => projection_inj ha hb) g ?_
  intro x
  obtain ⟨V,b,h⟩ := proj_diagonal _ (hg x) (he x)
  refine ⟨(b,V),?_⟩
  unfold projection
  exact (spectral_chart indicator indicator_base (fun b : Bool => b) (b,V)).trans h.symm

def circleLabel (t : I) : sphere 1 := suspMk (sphere 0) t true

theorem circleLabel_cont : Continuous circleLabel :=
  (continuous_suspMk (sphere 0)).comp (continuous_id.prodMk continuous_const)

theorem unitary_chart (t : Fin n → I) (V : UMat n) :
    unitaryMatrix n (chart circleLabel (t,V)) =
      V.val * Matrix.diagonal (phase ∘ t) * star V.val := by
  unfold unitaryMatrix
  rw [spectral_chart]
  have e : (fun i => delta (circleLabel (t i))) = fun i => phase (t i) - 1 := by
    funext i
    rfl
  change 1 + V.val * Matrix.diagonal (fun i => delta (circleLabel (t i))) * star V.val = _
  rw [e,← Matrix.diagonal_sub, Matrix.diagonal_one, mul_sub, mul_one, sub_mul, V.property.2]
  exact add_sub_cancel _ _

theorem lift_unitary (g : C(A,Mat n)) (hg : ∀ x, g x ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ c : C(A,Config (sphere 1)), (∀ x, Supported (c x) n) ∧
      ∀ x, unitaryMatrix n (c x) = g x := by
  refine chart_lift circleLabel circleLabel_cont _ (unitary_cont n)
    (fun ha hb => unitary_inj ha hb) g ?_
  intro x
  obtain ⟨V,t,h⟩ := unitary_phases (n := n) ⟨g x,hg x⟩
  exact ⟨(t,V),(unitary_chart t V).trans h.symm⟩


theorem empty_supported (m : ℕ) : Supported (empty B) m :=
  supported_mono (stage_supported 0 0 _) (Nat.zero_le m)

theorem assembly_supported (f : Assembly (sphere 0)) (hf : IsAssembly f)
    {a : Config (sphere 0)} (ha : Supported a n) (t : I) :
    Supported (X := sphere 1) (asPath (f a) t) n := by
  induction a using Quotient.inductionOn with
  | _ r =>
    change Supported (X := sphere 1) (asPath (f (proj _ r)) t) n
    erw [hf r t]
    intro x v hv p hp
    change v ∈ fiber (relabel (Y := sphere 1) (suspMk (sphere 0) t) r) x at hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i,hx,hi,rfl⟩ := h
      have hne : r.2.2.label i ≠ (sphere 0).point := by
        intro e
        apply hx
        change suspMk (sphere 0) t (r.2.2.label i) = x at hi
        rw [← hi,e]
        exact Quot.sound ⟨Or.inr (Or.inr rfl),Or.inl rfl⟩
      exact ha _ _ (show r.2.2.frame.vec i ∈ fiber r (r.2.2.label i) from
        Submodule.subset_span ⟨i,hne,rfl,rfl⟩) p hp
    | zero => rfl
    | add _ _ _ _ hv hw => simp [hv,hw]
    | smul _ _ _ hv => simp [hv]

theorem lift_loop_homotopy (a b : C(A,L))
    (ha : ∀ x t, Supported (X := sphere 1) (asPath (a x) t) n)
    (hb : ∀ x t, Supported (X := sphere 1) (asPath (b x) t) n)
    (G : C((I × A) × I, Mat n))
    (hg : ∀ p, G p ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (he : ∀ p, G (p,0) = 1 ∧ G (p,1) = 1)
    (h₀ : ∀ x t, G ((0,x),t) = loopMatrices n a (x,t))
    (h₁ : ∀ x t, G ((1,x),t) = loopMatrices n b (x,t)) : a.Homotopic b := by
  obtain ⟨c,hc,h⟩ := lift_unitary G hg
  let H (p : I × A) : Path (empty (sphere 1)) (empty (sphere 1)) :=
    ⟨⟨fun t => c (p,t), c.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      unitary_inj (hc _) (empty_supported n) ((h (p,0)).trans ((he p).1.trans (matrix_empty n).symm)),
      unitary_inj (hc _) (empty_supported n) ((h (p,1)).trans ((he p).2.trans (matrix_empty n).symm))⟩
  have hH : Continuous H := Path.continuous_uncurry_iff.mp c.continuous
  refine ⟨⟨⟨H,hH⟩,fun x => loop_ext fun t => ?_,fun x => loop_ext fun t => ?_⟩⟩
  · exact unitary_inj (hc ((0,x),t)) (ha x t) ((h _).trans (h₀ x t))
  · exact unitary_inj (hc ((1,x),t)) (hb x t) ((h _).trans (h₁ x t))

def planeRange (P : Mat n) : Submodule ℂ Vec :=
  Submodule.span ℂ (Set.range fun i : Fin n => fun j : ℕ =>
    if h : j < n then P ⟨j,h⟩ i else 0)

theorem planeRange_projection {c : Config (sphere 0)} (hc : Supported c n) :
    planeRange (projection n c) = atLabel c true := by
  let v (i : Fin n) : Vec := fun j => coeff indicator indicator_base c j i
  have e : planeRange (projection n c) = Submodule.span ℂ (Set.range v) := by
    unfold planeRange
    congr 2
    funext i j
    split
    · rfl
    · exact (coeff_zero indicator indicator_base hc (by omega : n ≤ j) i).symm
  rw [e]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact projection_column c i
  intro u hu
  have e' : u = ∑ i : Fin n, u i • v i := by
    funext p
    rw [Finset.sum_apply]
    have h := coeff_eigen indicator indicator_base hc true hu p
    rw [show indicator true = 1 by simp [indicator], one_mul, Finset.sum_range] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  rw [e']
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

def IsProjection (P : Mat n) : Prop := P.IsHermitian ∧ P * P = P

def basedUnitary (G : C(A × I, Mat n)) : Prop :=
  (∀ p, G p ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
  ∀ p, G (p,0) = 1 ∧ G (p,1) = 1

def rotatePlane (P : Mat n) (t : I) : Mat n := 1 + (phase t - 1) • P

def extendUnitary (m : ℕ) (P : Mat n) : Mat m :=
  (1 : Mat m) + Matrix.of fun (i j : Fin m) =>
    if h : i.val < n ∧ j.val < n then (P - 1) ⟨i,h.1⟩ ⟨j,h.2⟩ else 0

theorem extend_matrix (m : ℕ) {c : Config (sphere 1)} (hc : Supported c n) :
    extendUnitary m (unitaryMatrix n c) = unitaryMatrix m c := by
  unfold extendUnitary unitaryMatrix
  rw [add_comm (1 : Mat n),add_sub_cancel_right]
  congr 1
  ext i j : 1
  rw [Matrix.of_apply]
  split
  · rfl
  · rename_i h
    change 0 = coeff delta delta_base c i j
    by_cases hi : i.val < n
    · have hj : n ≤ j.val := le_of_not_gt fun hj => h ⟨hi,hj⟩
      have e := coeff_zero (fun x => conj (delta x)) (by simp [delta_base]) hc hj i
      induction c using Quotient.inductionOn with
      | _ a =>
        change entry (fun x => conj (delta x)) a j i = 0 at e
        change 0 = entry delta a i j
        rw [← adj_entry,e,map_zero]
    exact (coeff_zero delta delta_base hc (le_of_not_gt hi) j).symm

/-- Finite matrix version of the injectivity problem. -/
def matrixEquality : Prop :=
  ∀ (A : Type v) [TopologicalSpace A] [CompactSpace A] [T2Space A]
    (n : ℕ) (P Q : C(A, Mat n)), (∀ x, IsProjection (P x)) → (∀ x, IsProjection (Q x)) →
    ∀ G : C((I × A) × I, Mat n), basedUnitary G →
      (∀ x t, G ((0,x),t) = rotatePlane (P x) t) →
      (∀ x t, G ((1,x),t) = rotatePlane (Q x) t) →
      ∃ (m : ℕ) (R : C(A,Mat m)) (F : C(I × A,Mat m)),
        (∀ x, IsProjection (R x)) ∧ (∀ p, IsProjection (F p)) ∧
        (∀ x, planeRange (F (0,x)) =
          (planeRange (P x)).map (block 0) ⊔ (planeRange (R x)).map (block 1)) ∧
        (∀ x, planeRange (F (1,x)) =
          (planeRange (Q x)).map (block 0) ⊔ (planeRange (R x)).map (block 1))

theorem equality_of_matrix (h : matrixEquality.{v}) : PowerSpec.stableEquality.{v} := by
  intro f hf A _ _ _ a b hab
  let := test_compact A
  obtain ⟨n,hn,G,hG,he,h₀,h₁⟩ := finite_homotopy f hf a b hab
  let P : C(A, Mat n) := ⟨fun x => projection n (a x), (projection_cont n).comp a.continuous⟩
  let Q : C(A, Mat n) := ⟨fun x => projection n (b x), (projection_cont n).comp b.continuous⟩
  have hp (x : A) : IsProjection (P x) :=
    ⟨projection_star n _,projection_idem (hn x).1⟩
  have hq (x : A) : IsProjection (Q x) :=
    ⟨projection_star n _,projection_idem (hn x).2⟩
  obtain ⟨m,R,F,hR,hF,e₀,e₁⟩ := h A n P Q hp hq G ⟨hG,he⟩ h₀ h₁
  obtain ⟨c,hc,ec⟩ := lift_projection R (fun x => (hR x).1) (fun x => (hR x).2)
  obtain ⟨H,hH,eH⟩ := lift_projection F (fun x => (hF x).1) (fun x => (hF x).2)
  let u (t : I) : C(A,M) := ⟨fun x => H (t,x), H.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  refine ⟨c,u 0,u 1,⟨⟨H,fun _ => rfl,fun _ => rfl⟩⟩,?_,?_⟩
  · intro x
    have e := e₀ x
    rw [← eH,← ec,planeRange_projection (hH _), planeRange_projection (hc _)] at e
    exact e.trans (congrArg (fun W : Submodule ℂ Vec =>
      W.map (block 0) ⊔ (atLabel (X := sphere 0) (c x) true).map (block 1))
        (planeRange_projection (hn x).1))
  · intro x
    have e := e₁ x
    rw [← eH,← ec,planeRange_projection (hH _), planeRange_projection (hc _)] at e
    exact e.trans (congrArg (fun W : Submodule ℂ Vec =>
      W.map (block 0) ⊔ (atLabel (X := sphere 0) (c x) true).map (block 1))
        (planeRange_projection (hn x).2))

open unitInterval in
def joinAt {Z : Type*} (a b : I → Z) (t : I) : Z :=
  if h : t.val ≤ 1 / 2 then a ⟨2 * t, (mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩
  else b ⟨2 * t - 1, two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩

/-- Generation by differences for finite matrix loops after inclusion by identity. -/
def matrixGeneration : Prop :=
  ∀ (A : Type v) [TopologicalSpace A] [CompactSpace A] [T2Space A]
    (n : ℕ) (Y : C(A × I, Mat n)), basedUnitary Y →
    ∃ (m : ℕ) (_ : n ≤ m) (P Q : C(A,Mat m)) (F : C((I × A) × I, Mat m)),
      (∀ x, IsProjection (P x)) ∧ (∀ x, IsProjection (Q x)) ∧ basedUnitary F ∧
      (∀ x t, F ((0,x),t) = joinAt (fun s => extendUnitary m (Y (x,s))) (rotatePlane (Q x)) t) ∧
      (∀ x t, F ((1,x),t) = rotatePlane (P x) t)

theorem generation_of_matrix (h : matrixGeneration.{v}) : PowerSpec.stableGeneration.{v} := by
  intro f hf A _ _ _ y
  let := test_compact A
  obtain ⟨n,hn⟩ := finite_loop y
  obtain ⟨m,hm,P,Q,F,hP,hQ,hF,h₀,h₁⟩ :=
    h A n (loopMatrices n y) ⟨fun p => (hn n le_rfl p.1 p.2).2,loop_endpoints n y⟩
  obtain ⟨a,ha,ea⟩ := lift_projection P (fun x => (hP x).1) (fun x => (hP x).2)
  obtain ⟨b,hb,eb⟩ := lift_projection Q (fun x => (hQ x).1) (fun x => (hQ x).2)
  let u : C(A,L) := f.hom.comp b
  let z : C(A,L) := ⟨fun x => (asPath (y x)).trans (asPath (u x)),
    Path.continuous_trans.comp (y.continuous.prodMk u.continuous)⟩
  refine ⟨a,b,z,fun _ => rfl, lift_loop_homotopy z _ ?_ (fun x t =>
    assembly_supported f hf (ha x) t) F hF.1 hF.2 ?_ ?_⟩
  · intro x t
    change Supported (X := sphere 1) (((asPath (y x)).trans (asPath (u x))) t) m
    erw [Path.trans_apply]
    split
    · exact (hn m hm x _).1
    · exact assembly_supported f hf (hb x) _
  · intro x t
    rw [h₀]
    change joinAt _ _ t = unitaryMatrix m (((asPath (y x)).trans (asPath (u x))) t)
    erw [Path.trans_apply]
    unfold joinAt
    split
    · exact extend_matrix m (hn n le_rfl x _).1
    · unfold rotatePlane
      erw [assembly_matrix f hf, eb]
  · intro x t
    rw [h₁]
    unfold rotatePlane
    exact (congrArg (fun W : Mat m => 1 + (phase t - 1) • W) (ea x).symm).trans
      (assembly_matrix f hf m (a x) t).symm

open scoped MatrixOrder

theorem inv_continuous {g : A → Mat n} (hg : Continuous g) (h : ∀ x, IsUnit (g x)) :
    Continuous fun x => (g x)⁻¹ := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (continuousAt_matrix_inv (g x) _).comp hg.continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (((g x).isUnit_iff_isUnit_det.mp (h x)).ne_zero)

def polar (B : Mat n) := B * (CFC.abs B)⁻¹

theorem abs_isUnit {B : Mat n} (hB : IsUnit B) : IsUnit (CFC.abs B) := by
  rw [← isUnit_mul_self_iff,CFC.abs_mul_abs]
  exact hB.star.mul hB

theorem polar_mem {B : Mat n} (hB : IsUnit B) :
    polar B ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  have h := (CFC.abs B).isUnit_iff_isUnit_det.mp (abs_isUnit hB)
  have hs : star (CFC.abs B) = CFC.abs B := (CFC.abs_nonneg B).isSelfAdjoint
  have he : star (CFC.abs B)⁻¹ = (CFC.abs B)⁻¹ := by
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_nonsing_inv,← Matrix.star_eq_conjTranspose,hs]
  unfold polar
  rw [star_mul,he, ← mul_assoc, mul_assoc _ (star B), ← CFC.abs_mul_abs,
    ← mul_assoc, Matrix.nonsing_inv_mul _ h, one_mul,Matrix.mul_nonsing_inv _ h]

theorem polar_cont {g : A → Mat n} (hg : Continuous g) (h : ∀ x, IsUnit (g x)) :
    Continuous fun x => polar (g x) :=
  hg.mul (inv_continuous (CFC.continuous_abs.comp hg) (fun x => abs_isUnit (h x)))

theorem polar_eq {B : Mat n} (hB : B ∈ Matrix.unitaryGroup (Fin n) ℂ) : polar B = B := by
  have e : CFC.abs B = 1 := by unfold CFC.abs; rw [hB.1,CFC.sqrt_one]
  simp [polar,e]

/-- Normalize a free family of invertible loops, preserving any already
based unitary members of the family. -/
def normalize (g : C(A × I,Mat n)) (h : ∀ p, IsUnit (g p)) : C(A × I,Mat n) where
  toFun p := polar (g p) * star (polar (g (p.1,0)))
  continuous_toFun := (polar_cont g.continuous h).mul
    (((polar_cont g.continuous h).comp (continuous_fst.prodMk continuous_const)).star)

theorem normalize_based (g : C(A × I,Mat n)) (h : ∀ p, IsUnit (g p))
    (he : ∀ x, g (x,0) = g (x,1)) : basedUnitary (normalize g h) := by
  constructor
  · intro p
    exact (unitary (Mat n)).mul_mem (polar_mem (h p))
      (Unitary.star_mem (polar_mem (h (p.1,0))))
  intro x
  constructor
  · exact (polar_mem (h (x,0))).2
  · change polar (g (x,1)) * star (polar (g (x,0))) = 1
    rw [← he x]
    exact (polar_mem (h _)).2

theorem normalize_fixed (g : C(A × I,Mat n)) (h : ∀ p, IsUnit (g p))
    (x : A) (h₀ : g (x,0) = 1) (t : I) (ht : g (x,t) ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    normalize g h (x,t) = g (x,t) := by
  change polar (g (x,t)) * star (polar (g (x,0))) = _
  rw [polar_eq ht,h₀,polar_eq (unitary (Mat n)).one_mem,star_one,mul_one]

/-- The Hermitian sign of a nonsingular Hermitian matrix is a reflection. -/
theorem polar_selfadjoint {H : Mat n} (hs : IsSelfAdjoint H) (hu : IsUnit H) :
    IsSelfAdjoint (polar H) := by
  have ha := (CFC.abs H).isUnit_iff_isUnit_det.mp (abs_isUnit hu)
  have eq : star (CFC.abs H) = CFC.abs H := (CFC.abs_nonneg H).isSelfAdjoint
  have e : star (CFC.abs H)⁻¹ = (CFC.abs H)⁻¹ := by
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_nonsing_inv,
      ← Matrix.star_eq_conjTranspose,eq]
  change star (H * _) = _
  unfold polar
  rw [star_mul, e,hs]
  have h := (CFC.commute_abs_self H hs.isStarNormal).eq
  calc
    _ = (CFC.abs H)⁻¹ * (H * CFC.abs H) * (CFC.abs H)⁻¹ := by
      rw [mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ ha, mul_one]
    _ = _ := by rw [← h, ← mul_assoc, Matrix.nonsing_inv_mul _ ha,one_mul]

def negativeProjection (H : Mat n) := (2 : ℂ)⁻¹ • ((1 : Mat n) - polar H)

theorem negativeProjection_spec {H : Mat n} (hs : IsSelfAdjoint H) (hu : IsUnit H) :
    IsProjection (negativeProjection H) := by
  have he := show star (polar H) = polar H from polar_selfadjoint hs hu
  have hh : polar H * polar H = 1 := by
    have h := (polar_mem hu).1
    rw [he] at h
    exact h
  constructor
  · change star (negativeProjection H) = _
    unfold negativeProjection
    rw [star_smul,star_sub,star_one,he]
    simp
  · have h : ((1 : Mat n) - polar H) * (1 - polar H) = (2 : ℂ) • (1 - polar H) := by
      rw [sub_mul,one_mul,mul_sub,mul_one,hh,two_smul]
      abel
    unfold negativeProjection
    rw [smul_mul_assoc,mul_smul_comm,h,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem negativeProjection_cont {H : A → Mat n} (hc : Continuous H)
    (hu : ∀ p, IsUnit (H p)) : Continuous fun p => negativeProjection (H p) :=
  (continuous_const (y := (2 : ℂ)⁻¹)).smul ((continuous_const (y := (1 : Mat n))).sub (polar_cont hc hu))

theorem negativeProjection_reflection {P : Mat n} (hp : IsProjection P) :
    negativeProjection ((1 : Mat n) - (2 : ℂ) • P) = P := by
  have h : star P = P := hp.1
  have e : ((1 : Mat n) - (2 : ℂ) • P) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [two_smul,star_sub,star_one,star_add,h,sub_mul,one_mul,mul_sub,mul_one,
      add_mul,mul_add,hp.2]
    abel
  unfold negativeProjection
  rw [polar_eq e,sub_sub_cancel,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

def weight (H : Mat n) (s : I) := (1 - s.val) • (1 : Mat n) + s.val • CFC.abs H

theorem weight_positive {H : Mat n} (hu : IsUnit H) (s : I) :
    IsStrictlyPositive (weight H s) := by
  have ha : IsStrictlyPositive (CFC.abs H) := ⟨CFC.abs_nonneg _,abs_isUnit hu⟩
  by_cases h : s.val = 1
  · simpa [weight,h] using ha
  have h' : 0 < 1 - s.val := sub_pos.mpr (lt_of_le_of_ne s.property.2 h)
  exact (IsStrictlyPositive.smul h' (isStrictlyPositive_one (A := Mat n))).add_nonneg
    (smul_nonneg s.property.1 ha.nonneg)

theorem pencil_orthogonal {D H : Mat n} (hd : IsSelfAdjoint D) (hh : IsSelfAdjoint H)
    (hc : D * H = H * D) (a b : ℂ) (hab : conj a * b + conj b * a = 0) :
    star (a • D + b • H) * (a • D + b • H) =
      star (a • D) * (a • D) + star (b • H) * (b • H) := by
  have e : star (a • D) * (b • H) + star (b • H) * (a • D) = 0 := by
    rw [star_smul,star_smul,hd,hh,smul_mul_assoc,smul_mul_assoc,
      mul_smul_comm,mul_smul_comm,hc, smul_smul,smul_smul,← add_smul]
    change (conj a * b + conj b * a) • (H * D) = 0
    rw [hab,zero_smul]
  rw [star_add,add_mul,mul_add,mul_add,← add_assoc,add_assoc _ (star (a • D) * (b • H)),e,add_zero]


theorem strict_square {M : Mat n} (hm : IsUnit M) {a : ℂ} (ha : a ≠ 0) :
    IsStrictlyPositive (star (a • M) * (a • M)) := by
  have h : IsUnit (a • M) := hm.smul (Units.mk0 a ha)
  exact ⟨star_mul_self_nonneg _,h.star.mul h⟩

def plusWeight (z : ℂ) := (1 + z) / 2
def minusWeight (z : ℂ) := (1 - z) / 2

def linearLoop (H : Mat n) (z : ℂ) :=
  plusWeight z • (1 : Mat n) + minusWeight z • H

theorem linearLoop_one (H : Mat n) : linearLoop H 1 = 1 := by
  norm_num [linearLoop, plusWeight, minusWeight]

theorem linearLoop_neg (H : Mat n) : linearLoop H (-1) = H := by
  norm_num [linearLoop, plusWeight, minusWeight]

theorem phase_weights {z : ℂ} (hz : conj z * z = 1) :
    conj (plusWeight z) * minusWeight z + conj (minusWeight z) * plusWeight z = 0 := by
  simp only [plusWeight,minusWeight,map_div₀,map_add,map_sub,map_one,map_ofNat]
  linear_combination -1/2 * hz

theorem weighted_unit {H : Mat n} (hs : IsSelfAdjoint H) (hu : IsUnit H)
    (s : I) {z : ℂ} (hz : conj z * z = 1) :
    IsUnit (plusWeight z • weight H s + minusWeight z • H) := by
  have hd := weight_positive hu s
  have hc : weight H s * H = H * weight H s := by
    unfold weight
    rw [add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
      one_mul,mul_one,(CFC.commute_abs_self H hs.isStarNormal).eq]
  apply isUnit_of_mul_isUnit_right (x := star (plusWeight z • weight H s + minusWeight z • H))
  rw [pencil_orthogonal hd.isSelfAdjoint hs hc _ _ (phase_weights hz)]
  by_cases h : plusWeight z = 0
  · have h' : minusWeight z ≠ 0 := by
      intro e
      have he : plusWeight z + minusWeight z = 1 := by unfold plusWeight minusWeight; ring
      rw [h,e,add_zero] at he
      exact zero_ne_one he
    exact (IsStrictlyPositive.nonneg_add (star_mul_self_nonneg _) (strict_square hu h')).isUnit
  exact ((strict_square hd.isUnit h).add_nonneg (star_mul_self_nonneg _)).isUnit

def deformSign (H : Mat n) (s : I) (z : ℂ) :=
  (plusWeight z • weight H s + minusWeight z • H) * (weight H s)⁻¹

theorem deformSign_unit {H : Mat n} (hs : IsSelfAdjoint H) (hu : IsUnit H)
    (s : I) {z : ℂ} (hz : conj z * z = 1) :
    IsUnit (deformSign H s z) := by
  apply (weighted_unit hs hu s hz).mul
  exact isUnit_iff_exists_inv.mpr ⟨weight H s,Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (weight_positive hu s).isUnit)⟩

theorem deformSign_zero (H : Mat n) (z : ℂ) : deformSign H 0 z = linearLoop H z := by
  simp [deformSign,weight,linearLoop]

theorem deformSign_one {H : Mat n} (hu : IsUnit H) (z : ℂ) :
    deformSign H 1 z = 1 + (z - 1) • negativeProjection H := by
  have ha := (CFC.abs H).isUnit_iff_isUnit_det.mp (abs_isUnit hu)
  have e : weight H 1 = CFC.abs H := by simp [weight]
  rw [deformSign,e,add_mul,smul_mul_assoc,smul_mul_assoc,Matrix.mul_nonsing_inv _ ha]
  change plusWeight z • (1 : Mat n) + minusWeight z • polar H = _
  unfold negativeProjection plusWeight minusWeight
  module

theorem deformSign_cont {H : A → Mat n} (hc : Continuous H) (hu : ∀ x, IsUnit (H x))
    {s : A → I} (hs : Continuous s) {z : A → ℂ} (hz : Continuous z) :
    Continuous fun x => deformSign (H x) (s x) (z x) := by
  have hw : Continuous fun x => weight (H x) (s x) := by
    have := CFC.continuous_abs.comp hc
    unfold weight
    fun_prop
  apply Continuous.mul _ (inv_continuous hw (fun x => (weight_positive (hu x) _).isUnit))
  unfold plusWeight minusWeight
  fun_prop

def symPart (K : Mat n) := (2 : ℂ)⁻¹ • (K + star K)

theorem symPart_self (K : Mat n) : IsSelfAdjoint (symPart K) := by
  change star (symPart K) = _
  simp [symPart,star_smul,add_comm]

theorem symPart_eq {K : Mat n} (h : IsSelfAdjoint K) : symPart K = K := by
  unfold symPart
  rw [h,← two_smul ℂ K,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

def defect (M : Mat n) := 1 - star M * M

theorem skew_identity (K : Mat n) :
    defect (linearLoop K Complex.I) - defect (linearLoop K (-Complex.I)) =
      Complex.I • (K - star K) := by
  have e : star Complex.I = -Complex.I := Complex.conj_I
  simp only [defect, linearLoop, plusWeight, minusWeight, star_add,star_smul,star_one,
    star_sub,star_div₀,star_ofNat,star_neg,e,neg_neg,add_mul,mul_add,smul_mul_assoc,
    mul_smul_comm,one_mul,mul_one]
  module

def NearLinear (K : Mat n) : Prop :=
  ∀ z : ℂ, conj z * z = 1 → ‖defect (linearLoop K z)‖ < 1 / 8

theorem symPart_dist {K : Mat n} (hk : NearLinear K) :
    ‖K - symPart K‖ < 1 / 8 := by
  have h₁ := hk Complex.I (by simp)
  have h₂ := hk (-Complex.I) (by simp)
  have h := (norm_sub_le _ _).trans_lt (add_lt_add h₁ h₂)
  rw [skew_identity, norm_smul, Complex.norm_I, one_mul] at h
  rw [show K - symPart K = (2 : ℂ)⁻¹ • (K - star K) by unfold symPart; module,
    norm_smul, norm_inv, Complex.norm_two]
  linarith

theorem norm_id_bound (m : ℕ) : ‖(1 : Mat m)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial (Mat m) with h|h
  · rw [Subsingleton.elim (1 : Mat m) 0,norm_zero]
    exact zero_le_one
  exact (CStarRing.norm_of_mem_unitary (unitary (Mat m)).one_mem).le

theorem near_bound {M : Mat n} (hm : ‖defect M‖ < 1 / 8) : ‖M‖ ≤ 2 := by
  have h := norm_sub_le (1 : Mat n) (defect M)
  rw [show 1 - defect M = star M * M by unfold defect; abel,CStarRing.norm_star_mul_self] at h
  nlinarith [norm_id_bound n]

theorem near_unit {M N : Mat n} (hm : ‖defect M‖ < 1 / 8) (hd : ‖M - N‖ ≤ 1 / 8) :
    IsUnit N := by
  have h : ‖1 - star M * N‖ < 1 := by
    rw [show 1 - star M * N = defect M + star M * (M - N) by unfold defect; rw [mul_sub]; abel]
    apply (norm_add_le _ _).trans_lt
    have h' := norm_mul_le (star M) (M - N)
    rw [norm_star] at h'
    have := mul_le_mul (near_bound hm) hd (norm_nonneg _) (by norm_num)
    linarith
  have e := isUnit_one_sub_of_norm_lt_one h
  rw [sub_sub_cancel] at e
  exact isUnit_of_mul_isUnit_right e

def symLine (K : Mat n) (s : I) := K - (s.val : ℂ) • (K - symPart K)

theorem symLine_unit {K : Mat n} (hk : NearLinear K) (s : I) {z : ℂ} (hz : conj z * z = 1) :
    IsUnit (linearLoop (symLine K s) z) := by
  have hn : ‖z‖ = 1 := by
    have h := congrArg norm hz
    rw [norm_mul, Complex.norm_conj,norm_one] at h
    nlinarith [norm_nonneg z]
  have hw : ‖minusWeight z‖ ≤ 1 := by
    unfold minusWeight
    rw [norm_div,Complex.norm_two]
    have := norm_sub_le (1 : ℂ) z
    rw [norm_one,hn] at this
    linarith
  have hs : ‖(s.val : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg s.property.1]
    exact s.property.2
  apply near_unit (hk z hz)
  unfold linearLoop symLine
  rw [add_sub_add_left_eq_sub,smul_sub,sub_sub_cancel,norm_smul,norm_smul]
  exact (mul_le_of_le_one_left (by positivity) hw).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hs).trans (symPart_dist hk).le)

theorem symPart_unit {K : Mat n} (hk : NearLinear K) : IsUnit (symPart K) := by
  have h := symLine_unit hk 1 (z := -1) (by simp)
  rwa [linearLoop_neg,show symLine K 1 = symPart K by simp [symLine]] at h

def indexProjection (K : Mat n) := negativeProjection (symPart K)

theorem indexProjection_spec {K : Mat n} (hk : NearLinear K) :
    IsProjection (indexProjection K) :=
  negativeProjection_spec (symPart_self _) (symPart_unit hk)

theorem indexProjection_reflection {P : Mat n} (hp : IsProjection P) :
    indexProjection ((1 : Mat n) - (2 : ℂ) • P) = P := by
  have h : star P = P := hp.1
  have hs : IsSelfAdjoint ((1 : Mat n) - (2 : ℂ) • P) := by
    change star _ = _
    rw [two_smul, star_sub,star_one,star_add,h]
  rw [indexProjection,symPart_eq hs,negativeProjection_reflection hp]

theorem symPart_cont {K : A → Mat n} (hc : Continuous K) :
    Continuous fun x => symPart (K x) := by
  unfold symPart
  fun_prop

theorem indexProjection_cont {K : A → Mat n} (hc : Continuous K) (hk : ∀ x, NearLinear (K x)) :
    Continuous fun x => indexProjection (K x) :=
  negativeProjection_cont (symPart_cont hc) (fun x => symPart_unit (hk x))

theorem linearLoop_cont {K : A → Mat n} (hc : Continuous K) {z : A → ℂ}
    (hz : Continuous z) : Continuous fun x => linearLoop (K x) (z x) := by
  unfold linearLoop plusWeight minusWeight
  fun_prop

/-- A normalized linear pencil close to the unitary group can be deformed
through invertibles to the rotation of a canonically determined projection. -/
theorem nearLinear_homotopy (K : C(A,Mat n)) (hk : ∀ x, NearLinear (K x))
    (z : C(A,ℂ)) (hz : ∀ x, conj (z x) * z x = 1) :
    ∃ (F : C(I × A,Mat n)), (∀ p, IsUnit (F p)) ∧
      (∀ x, F (0,x) = linearLoop (K x) (z x)) ∧
      (∀ x, F (1,x) = 1 + (z x - 1) • indexProjection (K x)) := by
  let f : C(A,Mat n) := ⟨_,linearLoop_cont K.continuous z.continuous⟩
  let g : C(A,Mat n) := ⟨_,linearLoop_cont (symPart_cont K.continuous) z.continuous⟩
  let h : C(A,Mat n) := ⟨fun x => 1 + (z x - 1) • indexProjection (K x),by
    have := indexProjection_cont K.continuous hk
    fun_prop⟩
  let pred (Y : C(A,Mat n)) := ∀ x, IsUnit (Y x)
  have hfg : f.HomotopicWith g pred := by
    let F : I × A → Mat n := fun p => linearLoop (symLine (K p.2) p.1) (z p.2)
    have hc : Continuous F := by
      refine linearLoop_cont ?_ (z.continuous.comp continuous_snd)
      unfold symLine symPart
      fun_prop
    refine ⟨⟨⟨⟨F,hc⟩,?_,?_⟩,fun t x => symLine_unit (hk x) t (hz x)⟩⟩
    · intro x
      change linearLoop (symLine (K x) 0) (z x) = linearLoop (K x) (z x)
      simp [symLine]
    · intro x
      change linearLoop (symLine (K x) 1) (z x) = linearLoop (symPart (K x)) (z x)
      simp [symLine]
  have hgh : g.HomotopicWith h pred := by
    have hc : Continuous fun p : I × A => deformSign (symPart (K p.2)) p.1 (z p.2) :=
      deformSign_cont ((symPart_cont K.continuous).comp continuous_snd)
        (fun p => symPart_unit (hk p.2)) continuous_fst (z.continuous.comp continuous_snd)
    exact ⟨⟨⟨⟨_,hc⟩,fun x => deformSign_zero _ _,fun x => deformSign_one (symPart_unit (hk x)) _⟩,
      fun t x => deformSign_unit (symPart_self _) (symPart_unit (hk x)) t (hz x)⟩⟩
  obtain ⟨H⟩ := hfg.trans hgh
  exact ⟨H.toContinuousMap,fun p => H.prop' p.1 p.2,H.map_zero_left,H.map_one_left⟩

theorem conjugate_norm (M C : Mat n) :
    ‖star C * M * C‖ ≤ ‖C‖ * ‖M‖ * ‖C‖ := by
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  simpa only [norm_star] using norm_mul_le (star C) M

theorem small_defect_unit {M : Mat n} (hm : ‖defect M‖ < 1 / 100) : IsUnit M :=
  near_unit (M := M) (by linarith) (by simp)

theorem inverse_norm_bound {M : Mat n} (hm : ‖defect M‖ < 1 / 100) : ‖M⁻¹‖ ≤ 2 := by
  have h := Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp (small_defect_unit hm))
  have eq : star M⁻¹ * M⁻¹ = 1 + star M⁻¹ * defect M * M⁻¹ := by
    rw [defect,mul_sub,mul_one,sub_mul,← mul_assoc,← star_mul,h,star_one,one_mul,h]
    abel
  have ha := norm_add_le (1 : Mat n) (star M⁻¹ * defect M * M⁻¹)
  rw [← eq,CStarRing.norm_star_mul_self] at ha
  have hb := conjugate_norm (defect M) M⁻¹
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm.le (norm_nonneg M⁻¹))
    (norm_nonneg M⁻¹)
  nlinarith [norm_id_bound n]

theorem normalized_defect {M B : Mat n} (hm : ‖defect M‖ < 1 / 100)
    (hb : ‖defect B‖ < 1 / 100) :
    ‖defect (B * M⁻¹)‖ < 1 / 8 := by
  have h := Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp (small_defect_unit hm))
  have eq : defect (B * M⁻¹) = star M⁻¹ * (defect B - defect M) * M⁻¹ := by
    unfold defect
    rw [sub_sub_sub_cancel_left,mul_sub,sub_mul,← mul_assoc (star M⁻¹) (star M),
      ← star_mul,h,star_one,one_mul,h,star_mul]
    simp only [mul_assoc]
  rw [eq]
  have h' := (norm_sub_le _ _).trans (add_le_add hb.le hm.le)
  have hn := inverse_norm_bound hm
  refine (conjugate_norm _ _).trans_lt ?_
  calc
    ‖M⁻¹‖ * ‖defect B - defect M‖ * ‖M⁻¹‖ ≤ (2 : ℝ) * (1 / 100 + 1 / 100) * 2 := by gcongr
    _ < (1 : ℝ) / 8 := by norm_num

/-- Evaluate an affine pencil at the two antipodal points and normalize at 1. -/
def pencilRatio (F : ℂ → Mat n) := F (-1) * (F 1)⁻¹

def SmallPencil (F : ℂ → Mat n) : Prop :=
  (∀ z, F z = plusWeight z • F 1 + minusWeight z • F (-1)) ∧
  ∀ z, conj z * z = 1 → ‖defect (F z)‖ < 1 / 100

theorem pencil_ratio_eq {F : ℂ → Mat n} (hf : SmallPencil F) (z : ℂ) :
    linearLoop (pencilRatio F) z = F z * (F 1)⁻¹ := by
  have h := (F 1).isUnit_iff_isUnit_det.mp (small_defect_unit (hf.2 1 (by simp)))
  conv_rhs => lhs; rw [hf.1 z]
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, Matrix.mul_nonsing_inv _ h]
  rfl

theorem ratio_near {F : ℂ → Mat n} (hf : SmallPencil F) : NearLinear (pencilRatio F) := by
  intro z hz
  rw [pencil_ratio_eq hf]
  exact normalized_defect (hf.2 _ (by simp)) (hf.2 z hz)

theorem ratio_cont {F : A → ℂ → Mat n} (hf : ∀ x, SmallPencil (F x))
    (hc : ∀ z, Continuous (fun x => F x z)) :
    Continuous (fun x => pencilRatio (F x)) :=
  (hc (-1)).mul (inv_continuous (hc 1) (fun x => small_defect_unit ((hf x).2 _ (by simp))))

theorem pencil_projection {F : A → ℂ → Mat n} (hf : ∀ x, SmallPencil (F x))
    (hc : ∀ z, Continuous (fun x => F x z)) :
    ∃ P : C(A,Mat n), (∀ x, IsProjection (P x)) ∧
      ∀ x Q, IsProjection Q → pencilRatio (F x) = 1 - (2 : ℂ) • Q → P x = Q := by
  let P : C(A,Mat n) :=
    ⟨_, indexProjection_cont (ratio_cont hf hc) (fun x => ratio_near (hf x))⟩
  refine ⟨P,fun x => indexProjection_spec (ratio_near (hf x)),?_⟩
  intro x Q hq he
  exact (congrArg indexProjection he).trans (indexProjection_reflection hq)

theorem pencil_classification {F : A → ℂ → Mat n} (hf : ∀ x, SmallPencil (F x))
    (hc : ∀ z, Continuous (fun x => F x z)) :
    ∃ P : C(A,Mat n), (∀ x, IsProjection (P x)) ∧
      (∀ x Q, IsProjection Q → pencilRatio (F x) = 1 - (2 : ℂ) • Q → P x = Q) ∧
      ∃ G : C(I × (A × Circle), Mat n), (∀ p, IsUnit (G p)) ∧
        (∀ x z, G (0,x,z) = F x z * (F x 1)⁻¹) ∧
        (∀ x z, G (1,x,z) = 1 + ((z : ℂ) - 1) • P x) := by
  let K : C(A,Mat n) := ⟨_,ratio_cont hf hc⟩
  let P : C(A,Mat n) := ⟨_, indexProjection_cont K.continuous (fun x => ratio_near (hf x))⟩
  refine ⟨P,fun x => indexProjection_spec (ratio_near (hf x)),?_,?_⟩
  · intro x Q hq he
    exact (congrArg indexProjection he).trans (indexProjection_reflection hq)
  let L : C(A × Circle,Mat n) := ⟨_,K.continuous.comp continuous_fst⟩
  let z : C(A × Circle,ℂ) := ⟨fun p => p.2,continuous_subtype_val.comp continuous_snd⟩
  have hz (x : A × Circle) : conj (z x) * z x = 1 := by
    change conj (x.2 : ℂ) * x.2 = 1
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,Circle.norm_coe]
    simp
  obtain ⟨G,hG,h₀,h₁⟩ := nearLinear_homotopy L (fun x => ratio_near (hf x.1)) z hz
  exact ⟨G,hG,fun x w => (h₀ (x,w)).trans (pencil_ratio_eq (hf x) _),fun x w => h₁ (x,w)⟩



/-- Finite Laurent sums with coefficients depending continuously on a parameter. -/
inductive Laurent {V : Type} [TopologicalSpace V] [Add V] [SMul ℂ V] :
    (A → Circle → V) → Prop where
  | term (k : ℤ) (c : A → V) (hc : Continuous c) :
      Laurent (fun x z => ((z : ℂ) ^ k) • c x)
  | add {p q : A → Circle → V} (hp : Laurent p) (hq : Laurent q) :
      Laurent (fun x z => p x z + q x z)

theorem laurent_constant {V : Type} [TopologicalSpace V] [AddCommGroup V] [Module ℂ V]
    {f : A → V} (h : Continuous f) : Laurent (fun x _ => f x) := by
  simpa using Laurent.term 0 f h

theorem Laurent.mul {p q : A → Circle → ℂ} (hp : Laurent p) (hq : Laurent q) :
    Laurent fun x z => p x z * q x z := by
  induction hp with
  | add _ _ ha hb => simp_rw [add_mul]; exact ha.add hb
  | term j a ha =>
    induction hq with
    | add _ _ ha hb => simp_rw [mul_add]; exact ha.add hb
    | term k b hb =>
      convert Laurent.term (j+k) (fun x => a x * b x) (ha.mul hb) using 1
      funext x z
      rw [zpow_add₀ (Circle.coe_ne_zero _)]
      simp only [smul_eq_mul]
      ring

theorem Laurent.conjugate {p : A → Circle → ℂ} (hp : Laurent p) :
    Laurent fun x z => star (p x z) := by
  induction hp with
  | add _ _ ha hb => simp_rw [star_add]; exact ha.add hb
  | term k a ha =>
    convert Laurent.term (-k) (fun x => star (a x)) ha.star using 1
    funext x z
    change conj _ = _
    simp only [smul_eq_mul,map_mul,map_zpow₀,zpow_neg]
    rw [show conj (z : ℂ) = (z : ℂ)⁻¹ from (Circle.coe_inv_eq_conj z).symm.trans
      (Circle.coe_inv z),inv_zpow]
    rfl

def laurentAlgebra (A : Type v) [TopologicalSpace A] : StarSubalgebra ℂ C(A × Circle,ℂ) where
  carrier := {f | Laurent (fun x z => f (x,z))}
  add_mem' := fun hp hq => Laurent.add hp hq
  mul_mem' := fun hp hq => Laurent.mul hp hq
  algebraMap_mem' := fun r => laurent_constant (continuous_const (y := r))
  star_mem' := fun hp => Laurent.conjugate hp


theorem laurent_separates (A : Type v) [TopologicalSpace A] [CompactSpace A] [T2Space A] :
    (laurentAlgebra A).SeparatesPoints := by
  rintro ⟨a,z⟩ ⟨b,w⟩ h
  by_cases hab : a = b
  · subst b
    let g : C(A × Circle,ℂ) := ⟨fun p => p.2, continuous_subtype_val.comp continuous_snd⟩
    refine ⟨_,⟨g,?_,rfl⟩, fun e => h (Prod.ext rfl (Subtype.ext e))⟩
    change Laurent (fun (_ : A) (t : Circle) => (t : ℂ))
    simpa using Laurent.term 1 (fun _ : A => (1 : ℂ)) continuous_const
  obtain ⟨f,hf,hg,_⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := a)) (isClosed_singleton (x := b)) (Set.disjoint_singleton.mpr hab)
  let g : C(A × Circle,ℂ) := ⟨fun p => f p.1,by fun_prop⟩
  refine ⟨_,⟨g,?_,rfl⟩,?_⟩
  · exact laurent_constant (Complex.continuous_ofReal.comp f.continuous)
  · change (f a : ℂ) ≠ (f b : ℂ)
    rw [show f a = 0 from hf (Set.mem_singleton _),show f b = 1 from hg (Set.mem_singleton _)]
    simp

def matrixSums (A : Type v) [TopologicalSpace A] (n : ℕ) : AddSubmonoid C(A × Circle,Mat n) where
  carrier := {f | Laurent fun x z => f (x,z)}
  add_mem' := fun hp hq => Laurent.add hp hq
  zero_mem' := laurent_constant (continuous_const (y := (0 : Mat n)))

def insertEntry (i j : Fin n) : C(ℂ,Mat n) :=
  ⟨fun z => z • Matrix.single i j (1 : ℂ), by fun_prop⟩

theorem insert_laurent (i j : Fin n) (f : C(A × Circle,ℂ)) (hf : f ∈ laurentAlgebra A) :
    (insertEntry i j).comp f ∈ matrixSums A n := by
  suffices h : ∀ g : A → Circle → ℂ, Laurent g →
      Laurent (fun x z => g x z • Matrix.single i j (1 : ℂ)) from h _ hf
  intro g hg
  induction hg with
  | term k c hc =>
    simp only [smul_eq_mul,mul_smul]
    exact Laurent.term k _ (hc.smul continuous_const)
  | add _ _ h₁ h₂ =>
    simp_rw [add_smul]
    exact h₁.add h₂

theorem matrix_density [CompactSpace A] [T2Space A] (F : C(A × Circle,Mat n)) :
    F ∈ (matrixSums A n).topologicalClosure := by
  let f (i j : Fin n) : C(A × Circle,ℂ) :=
    ⟨fun p => F p i j,(continuous_apply j).comp ((continuous_apply i).comp F.continuous)⟩
  have e : F = ∑ i, ∑ j, (insertEntry i j).comp (f i j) := by
    apply ContinuousMap.ext
    intro p
    simp only [ContinuousMap.sum_apply,ContinuousMap.comp_apply,insertEntry,
      ContinuousMap.coe_mk,f,Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [e]
  refine AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.sum_mem _ fun j _ => ?_
  have h : f i j ∈ (laurentAlgebra A).topologicalClosure := by
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (laurent_separates A)]
    trivial
  have hsub : (insertEntry i j).comp '' (laurentAlgebra A : Set C(A × Circle,ℂ)) ⊆
      (matrixSums A n : Set C(A × Circle,Mat n)) := by
    rintro _ ⟨g,hg,rfl⟩
    exact insert_laurent i j g hg
  exact closure_mono hsub (image_closure_subset_closure_image
    (ContinuousMap.continuous_postcomp _) ⟨_,h,rfl⟩)

theorem laurent_approx [CompactSpace A] [T2Space A] (F : C(A × Circle,Mat n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : C(A × Circle,Mat n), Laurent (fun x z => G (x,z)) ∧
      ∀ p, ‖G p - F p‖ < ε := by
  obtain ⟨G,hG,he⟩ := Metric.mem_closure_iff.mp
    (show F ∈ closure (matrixSums A n : Set C(A × Circle,Mat n)) from matrix_density F) ε hε
  refine ⟨G,hG,fun p => ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact (ContinuousMap.dist_apply_le_dist p).trans_lt he

theorem Laurent.precomp {B : Type*} [TopologicalSpace B]
    {p : A → Circle → Mat n} (hp : Laurent p) {f : B → A} (hf : Continuous f) :
    Laurent (fun x z => p (f x) z) := by
  induction hp with
  | term k a ha => exact Laurent.term k _ (ha.comp hf)
  | add _ _ ha hb => exact ha.add hb

theorem Laurent.scale {p : A → Circle → Mat n} (hp : Laurent p)
    {f : A → ℂ} (hf : Continuous f) : Laurent fun x z => f x • p x z := by
  induction hp with
  | term k a ha =>
    convert Laurent.term k (fun x => f x • a x) (hf.smul ha) using 1
    funext x z
    exact smul_comm _ _ _
  | add _ _ ha hb => simp_rw [smul_add]; exact ha.add hb

theorem Laurent.sub {p q : A → Circle → Mat n} (hp : Laurent p) (hq : Laurent q) :
    Laurent fun x z => p x z - q x z := by
  simpa only [neg_one_smul,sub_eq_add_neg] using
    hp.add (hq.scale (continuous_const (y := (-1 : ℂ))))

theorem rotation_laurent (P : C(A,Mat n)) :
    Laurent (fun x (z : Circle) => (1 : Mat n) + ((z : ℂ) - 1) • P x) := by
  have h := Laurent.term 1 P P.continuous
  simp only [zpow_one] at h
  simp only [sub_smul,one_smul]
  exact (laurent_constant (continuous_const (y := (1 : Mat n)))).add
    (h.sub (laurent_constant P.continuous))

theorem laurent_relative [CompactSpace A] [T2Space A] (F : C((I × A) × Circle,Mat n))
    (h₀ : Laurent (fun x z => F ((0,x),z))) (h₁ : Laurent (fun x z => F ((1,x),z)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : C((I × A) × Circle,Mat n), Laurent (fun x z => G (x,z)) ∧
      (∀ p, ‖G p - F p‖ < ε) ∧
      (∀ x z, G ((0,x),z) = F ((0,x),z)) ∧ (∀ x z, G ((1,x),z) = F ((1,x),z)) := by
  obtain ⟨Y,hy,he⟩ := laurent_approx F (show 0 < ε / 3 by positivity)
  let E (s : I) (x : A) (z : Circle) := F ((s,x),z) - Y ((s,x),z)
  let G : C((I × A) × Circle,Mat n) := ⟨fun p => Y p +
      (1 - (p.1.1.val : ℂ)) • E 0 p.1.2 p.2 + (p.1.1.val : ℂ) • E 1 p.1.2 p.2,
      by unfold E; fun_prop⟩
  refine ⟨G,?_,?_,?_,?_⟩
  · have hs (s : I) : Laurent fun x z => Y ((s,x),z) :=
      hy.precomp (continuous_const.prodMk continuous_id)
    have hL : Laurent (fun p : I × A => E 0 p.2) :=
      (h₀.sub (hs 0)).precomp continuous_snd
    have hR : Laurent (fun p : I × A => E 1 p.2) :=
      (h₁.sub (hs 1)).precomp continuous_snd
    exact (hy.add (hL.scale (f := fun p => 1 - (p.1.val : ℂ)) (by fun_prop))).add
      (hR.scale (f := fun p => (p.1.val : ℂ)) (by fun_prop))
  · rintro ⟨⟨s,x⟩,z⟩
    have hb (t : I) (a : ℂ) (ha : ‖a‖ ≤ 1) : ‖a • E t x z‖ < ε / 3 := by
      rw [norm_smul]
      apply (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt
      unfold E
      rw [norm_sub_rev]
      exact he _
    have hL := hb 0 (1 - (s.val : ℂ)) (by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr s.property.2)]
      exact sub_le_self _ s.property.1)
    have hR := hb 1 (s.val : ℂ) (by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg s.property.1]
      exact s.property.2)
    change ‖Y ((s,x),z) + (1 - (s.val : ℂ)) • E 0 x z + (s.val : ℂ) • E 1 x z -
      F ((s,x),z)‖ < ε
    rw [add_sub_right_comm,add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    exact (add_lt_add ((norm_add_le _ _).trans_lt (add_lt_add (he _) hL)) hR).trans_le
      (by linarith)
  · intro x z; simp [G,E]
  · intro x z; simp [G,E]

theorem defect_small {U M : Mat n} (hu : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (he : ‖M - U‖ < 1 / 1000) : ‖defect M‖ < 1 / 100 := by
  have hu' : ‖U‖ ≤ 2 := near_bound (by simp [defect,hu.1])
  have hm : ‖M‖ ≤ 3 := by
    have h := norm_add_le (M - U) U
    rw [sub_add_cancel] at h
    linarith
  have e : defect M = star (U - M) * U + star M * (U - M) := by
    rw [defect,star_sub,sub_mul,hu.1,mul_sub]
    abel
  rw [e]
  have hn : ‖U - M‖ ≤ 1 / 1000 := by rw [norm_sub_rev]; exact he.le
  apply (norm_add_le _ _).trans_lt
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_lt
  rw [norm_star,norm_star]
  exact (add_le_add (mul_le_mul hn hu' (norm_nonneg _) (by norm_num))
    (mul_le_mul hm hn (norm_nonneg _) (by norm_num))).trans_lt (by norm_num)

def pointOnCircle (t : I) : Circle :=
  Circle.exp (2 * Real.pi * t.val)

theorem pointOnCircle_coe (t : I) : (pointOnCircle t : ℂ) = phase t := by
  rw [pointOnCircle,Circle.coe_exp,phase]
  push_cast
  ring_nf

theorem pointOnCircle_surj : Function.Surjective pointOnCircle := by
  intro z
  obtain ⟨t,h⟩ := phase_surj (z : ℂ) (by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    simp)
  exact ⟨t,Subtype.ext ((pointOnCircle_coe _).trans h)⟩

theorem descend_circle [CompactSpace A] [T2Space A] (G : C(A × I,Mat n))
    (hg : basedUnitary G) :
    ∃ Y : C(A × Circle,Mat n), (∀ p, Y p ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      ∀ x t, Y (x, pointOnCircle t) = G (x,t) := by
  choose τ hτ using pointOnCircle_surj
  let Y : A × Circle → Mat n := fun p => G (p.1,τ p.2)
  have h (x : A) (t : I) : Y (x,pointOnCircle t) = G (x,t) := by
    have e : phase (τ (pointOnCircle t)) = phase t := by
      rw [← pointOnCircle_coe,hτ,pointOnCircle_coe]
    change G (x,τ (pointOnCircle t)) = _
    rcases phase_eq e with e|⟨e,h⟩|⟨e,h⟩
    · rw [e]
    · rw [e,h,(hg.2 x).1,(hg.2 x).2]
    · rw [e,h,(hg.2 x).2,(hg.2 x).1]
  let q : A × I → A × Circle := fun p => (p.1,pointOnCircle p.2)
  have hc : Continuous q := by unfold q pointOnCircle; fun_prop
  have hs : Function.Surjective q := fun p => ⟨(p.1,τ p.2),Prod.ext rfl (hτ _)⟩
  have hy : Continuous Y := by
    apply (hc.isClosedMap.isQuotientMap hc hs).continuous_iff.mpr
    rw [show Y ∘ q = ⇑G from funext fun p => h p.1 p.2]
    exact G.continuous
  exact ⟨⟨Y,hy⟩,fun p => hg.1 (p.1,τ p.2),h⟩

def rot (P : Mat n) (z : Circle) := 1 + ((z : ℂ) - 1) • P

theorem relative_polynomial [CompactSpace A] [T2Space A] (P Q : C(A,Mat n))
    (G : C((I × A) × I,Mat n)) (hg : basedUnitary G)
    (h₀ : ∀ x t, G ((0,x),t) = rotatePlane (P x) t)
    (h₁ : ∀ x t, G ((1,x),t) = rotatePlane (Q x) t) :
    ∃ Y : C((I × A) × Circle,Mat n), Laurent (fun x z => Y (x,z)) ∧
      (∀ p, ‖defect (Y p)‖ < 1 / 100) ∧
      (∀ x z, Y ((0,x),z) = rot (P x) z) ∧
      (∀ x z, Y ((1,x),z) = rot (Q x) z) := by
  obtain ⟨Z,hZ,e⟩ := descend_circle G hg
  have hL (x : A) (z : Circle) : Z ((0,x),z) = rot (P x) z := by
    obtain ⟨t,rfl⟩ := pointOnCircle_surj z
    rw [e,h₀,rot,pointOnCircle_coe]
    rfl
  have hR (x : A) (z : Circle) : Z ((1,x),z) = rot (Q x) z := by
    obtain ⟨t,rfl⟩ := pointOnCircle_surj z
    rw [e,h₁,rot,pointOnCircle_coe]
    rfl
  obtain ⟨Y,hY,hy,ey,ey'⟩ := laurent_relative Z
    (by simp_rw [hL]; exact rotation_laurent P)
    (by simp_rw [hR]; exact rotation_laurent Q) (show (0 : ℝ) < 1 / 1000 by norm_num)
  exact ⟨Y,hY,fun p => defect_small (hZ p) (hy p),
    fun x z => (ey x z).trans (hL x z),fun x z => (ey' x z).trans (hR x z)⟩

/-- A finite pencil construction compatible with rotations of projections.
The dimension and the stabilizing plane must work for the entire family. -/
def pencilExtension : Prop :=
  ∀ (A : Type v) [TopologicalSpace A] [CompactSpace A] [T2Space A]
    (n : ℕ) (Y : C(A × Circle,Mat n)), Laurent (fun x z => Y (x,z)) →
    (∀ p, ‖defect (Y p)‖ < 1 / 100) →
    ∃ (m : ℕ) (R : Mat m) (F : A → ℂ → Mat m), IsProjection R ∧
      (∀ x, SmallPencil (F x)) ∧ (∀ z, Continuous fun x => F x z) ∧
      ∀ x P, IsProjection P → (∀ z, Y (x,z) = rot P z) →
        ∃ S : Mat m, IsProjection S ∧ pencilRatio (F x) = 1 - (2 : ℂ) • S ∧
          planeRange S = (planeRange P).map (block 0) ⊔ (planeRange R).map (block 1)

theorem equality_of_pencil (h : pencilExtension.{v}) : PowerSpec.stableEquality.{v} := by
  apply equality_of_matrix
  intro A _ _ _ n P Q hP hQ G hG h₀ h₁
  obtain ⟨Y,hy,hd,e₀,e₁⟩ := relative_polynomial P Q G hG h₀ h₁
  obtain ⟨m,R,F,hR,hF,hc,hrot⟩ := h (I × A) n Y hy hd
  obtain ⟨W,hW,hw⟩ := pencil_projection hF hc
  refine ⟨m,ContinuousMap.const A R,W,fun _ => hR,hW,?_,?_⟩
  · intro x
    obtain ⟨S,hS,he,hb⟩ := hrot (0,x) _ (hP x) (e₀ x)
    rw [hw _ _ hS he]
    exact hb
  · intro x
    obtain ⟨S,hS,he,hb⟩ := hrot (1,x) _ (hQ x) (e₁ x)
    rw [hw _ _ hS he]
    exact hb

theorem based_polynomial [CompactSpace A] [T2Space A] (G : C(A × I,Mat n))
    (hg : basedUnitary G) :
    ∃ Y : C(A × Circle,Mat n), Laurent (fun x z => Y (x,z)) ∧
      (∀ p, ‖defect (Y p)‖ < 1 / 100) ∧ (∀ x, Y (x,1) = 1) ∧
      (∀ x t, ‖Y (x,pointOnCircle t) - G (x,t)‖ < 1 / 1000) := by
  obtain ⟨Z,hZ,e⟩ := descend_circle G hg
  have h₀ (x : A) : Z (x,1) = 1 := by
    have he : pointOnCircle 0 = 1 := by simp [pointOnCircle]
    rw [← he,e,(hg.2 x).1]
  obtain ⟨L,hL,hl⟩ := laurent_approx Z (show 0 < (1 : ℝ) / 2000 by norm_num)
  let Y : C(A × Circle,Mat n) :=
    ⟨fun p => L p + (1 - L (p.1,1)),by fun_prop⟩
  have hy (p : A × Circle) : ‖Y p - Z p‖ < 1 / 1000 := by
    change ‖L p + (1 - L (p.1,1)) - Z p‖ < _
    rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    have he := hl (p.1,1)
    rw [h₀,norm_sub_rev] at he
    exact (add_lt_add (hl p) he).trans_le (by norm_num)
  refine ⟨Y,hL.add (laurent_constant (f := fun x => 1 - L (x,1)) (by fun_prop)),
    fun p => defect_small (hZ p) (hy p),?_,?_⟩
  · intro x; simp [Y]
  · intro x t; rw [← e]; exact hy _

theorem rotatePlane_unitary {P : Mat n} (hp : IsProjection P) (t : I) :
    rotatePlane P t ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  have hs : star P = P := hp.1
  have e : conj (phase t - 1) + (phase t - 1) + conj (phase t - 1) * (phase t - 1) = 0 := by
    rw [map_sub,map_one]; linear_combination phase_unit t
  unfold rotatePlane
  rw [star_add,star_one,star_smul,hs,add_mul,one_mul,mul_add,mul_one,
    smul_mul_assoc,mul_smul_comm,hp.2,smul_smul,add_assoc,
    ← add_smul,← add_smul]
  change 1 + (phase t - 1 + (conj (phase t - 1) + conj (phase t - 1) * (phase t - 1))) • P = 1
  rw [← add_assoc,add_comm (phase t - 1),e,zero_smul,add_zero]

theorem extend_mem {m : ℕ} (hm : n ≤ m) {U : Mat n}
    (hu : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    extendUnitary m U ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  obtain ⟨c,hc,e⟩ := lift_unitary (ContinuousMap.const Unit U) (fun _ => hu)
  change ∀ x, unitaryMatrix n (c x) = U at e
  rw [← e (),extend_matrix _ (hc ())]
  exact unitary_mem (supported_mono (hc ()) hm)

theorem extend_one (m : ℕ) : extendUnitary m (1 : Mat n) = 1 := by
  rw [← matrix_empty n,extend_matrix m (empty_supported n),matrix_empty]

theorem join_zero {Z : Type*} (a b : I → Z) : joinAt a b 0 = a 0 := by
  unfold joinAt
  split
  · congr 1
    apply Subtype.ext
    simp
  · rename_i h; exact (h (by norm_num)).elim

theorem circle_zero : pointOnCircle 0 = 1 := by simp [pointOnCircle]
theorem circle_one : pointOnCircle 1 = 1 := by simp [pointOnCircle,Circle.exp_two_pi]

theorem gl_trans (W G : C(I × A, Mat n)) (hw : ∀ p, IsUnit (W p))
    (hg : ∀ p, IsUnit (G p)) (e : ∀ x, W (1,x) = G (0,x)) :
    ∃ H : C(I × A, Mat n), (∀ p, IsUnit (H p)) ∧
      (∀ x, H (0,x) = W (0,x)) ∧ ∀ x, H (1,x) = G (1,x) := by
  let U (F : C(I × A, Mat n)) (t : I) : C(A, Mat n) :=
    ⟨fun x => F (t,x),F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let pred (f : C(A,Mat n)) := ∀ x, IsUnit (f x)
  have hw' : (U W 0).HomotopicWith (U G 0) pred :=
    ⟨⟨⟨W,fun _ => rfl,e⟩,fun t x => hw (t,x)⟩⟩
  have hg' : (U G 0).HomotopicWith (U G 1) pred :=
    ⟨⟨⟨G,fun _ => rfl,fun _ => rfl⟩,fun t x => hg (t,x)⟩⟩
  obtain ⟨H⟩ := hw'.trans hg'
  exact ⟨H.toContinuousMap, fun p => H.prop' p.1 p.2,H.map_zero_left,H.map_one_left⟩

/-- Replacement of a Laurent approximation by a close-to-unitary pencil
after stabilization. Intermediate loops can be free invertible loops. -/
def pencilLinearization : Prop :=
  ∀ (A : Type v) [TopologicalSpace A] [CompactSpace A] [T2Space A]
    (n : ℕ) (U : C(A × I,Mat n)), basedUnitary U →
    ∀ Y : C(A × Circle,Mat n), Laurent (fun x z => Y (x,z)) →
      (∀ p, ‖defect (Y p)‖ < 1 / 100) → (∀ x, Y (x,1) = 1) →
      (∀ x t, ‖Y (x,pointOnCircle t) - U (x,t)‖ < 1 / 1000) →
      ∃ (m : ℕ) (_ : n ≤ m) (Q : C(A,Mat m)) (F : A → ℂ → Mat m)
        (W : C(I × (A × Circle), Mat m)), (∀ x, IsProjection (Q x)) ∧
        (∀ x, SmallPencil (F x)) ∧ (∀ z, Continuous fun x => F x z) ∧
        (∀ p, IsUnit (W p)) ∧
        (∀ x t, W (0,x,pointOnCircle t) =
          joinAt (fun s => extendUnitary m (U (x,s))) (rotatePlane (Q x)) t) ∧
        ∀ x z, W (1,x,z) = F x z

theorem generation_of_pencil (h : pencilLinearization.{v}) : PowerSpec.stableGeneration.{v} := by
  apply generation_of_matrix
  intro A _ _ _ n U hu
  obtain ⟨Y,hy,hd,he,hy'⟩ := based_polynomial U hu
  obtain ⟨m,hm,Q,F,W,hQ,hF,hc,hW,h₀,h₁⟩ := h A n U hu Y hy hd he hy'
  obtain ⟨P,hP,_,G,hG,hg₀,hg₁⟩ := pencil_classification hF hc
  let w (p : I × A × Circle) := W (p.1,p.2.1,1)
  have hw : Continuous w := by unfold w; fun_prop
  have hwu (p) : IsUnit (w p) := hW _
  let W' : C(I × (A × Circle), Mat m) :=
    ⟨fun p => W p * (w p)⁻¹, W.continuous.mul (inv_continuous hw hwu)⟩
  have hw' (p) : IsUnit (W' p) :=
    (hW p).mul (isUnit_iff_exists_inv.mpr ⟨w p,Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hwu p))⟩)
  have e (p : A × Circle) : W' (1,p) = G (0,p) := by
    rcases p with ⟨x,z⟩
    change W (1,x,z) * (W (1,x,1))⁻¹ = _
    rw [h₁,h₁,hg₀,Circle.coe_one]
  obtain ⟨H,hH,hstart,hend⟩ := gl_trans W' G hw' hG e
  let J : C((I × A) × I, Mat m) :=
    ⟨fun p => H (p.1.1,p.1.2,pointOnCircle p.2),by unfold pointOnCircle; fun_prop⟩
  have hJ (p) : IsUnit (J p) := hH _
  have hj (p : I × A) : J (p,0) = J (p,1) := by
    simp [J,circle_zero,circle_one]
  have hw₀ (x : A) : W (0,x,1) = 1 := by
    rw [← circle_zero,h₀,join_zero,(hu.2 x).1,extend_one]
  have j₀ (x : A) (t : I) : J ((0,x),t) =
      joinAt (fun s => extendUnitary m (U (x,s))) (rotatePlane (Q x)) t := by
    change H (0,x,pointOnCircle t) = _
    rw [hstart]
    change W (0,x,pointOnCircle t) * (W (0,x,1))⁻¹ = _
    rw [hw₀,h₀]
    simp
  have j₁ (x : A) (t : I) : J ((1,x),t) = rotatePlane (P x) t := by
    change H (1,x,pointOnCircle t) = _
    rw [hend,hg₁,pointOnCircle_coe]
    rfl
  refine ⟨m,hm,P,Q,normalize J hJ,hP,hQ,normalize_based J hJ hj,?_,?_⟩
  · intro x t
    refine (normalize_fixed J hJ (0,x) ?_ t ?_).trans (j₀ x t)
    · rw [j₀,join_zero,(hu.2 x).1,extend_one]
    · rw [j₀]
      unfold joinAt
      split
      · exact extend_mem hm (hu.1 _)
      · exact rotatePlane_unitary (hQ x) _
  · intro x t
    refine (normalize_fixed J hJ (1,x) ?_ t ?_).trans (j₁ x t)
    · rw [j₁]; simp [rotatePlane,phase]
    · rw [j₁]; exact rotatePlane_unitary (hP x) _


open scoped Kronecker
variable {k m : ℕ}

/-- A unitary diagonalization in the auxiliary coordinates induces a
representation of k-tuples of matrices on the tensor product. -/
def blockRep (n k : ℕ) : (Fin k → Mat n) →⋆ₐ[ℂ]
    Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ where
  toFun := Matrix.blockDiagonal
  map_one' := Matrix.blockDiagonal_one
  map_zero' := Matrix.blockDiagonal_zero
  map_add' := Matrix.blockDiagonal_add
  map_mul' := Matrix.blockDiagonal_mul
  commutes' := by
    intro r
    ext ⟨i,j⟩ ⟨p,q⟩ : 1
    simp [Matrix.blockDiagonal_apply,Algebra.algebraMap_eq_smul_one,Matrix.one_apply,Prod.mk.injEq]
    split_ifs <;> simp_all
  map_star' := by
    intro x
    ext ⟨i,j⟩ ⟨p,q⟩ : 1
    simp [Matrix.blockDiagonal_apply,eq_comm]
    split <;> simp_all

def reorder (e : Fin n × Fin k ≃ Fin m) :
    Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ →⋆ₐ[ℂ] Mat m where
  __ := Matrix.reindexAlgEquiv ℂ ℂ e
  map_one' := map_one (Matrix.reindexAlgEquiv ℂ ℂ e)
  map_zero' := map_zero (Matrix.reindexAlgEquiv ℂ ℂ e)
  map_star' _ := rfl

def tensorBasis (n : ℕ) (V : UMat k) :
    unitary (Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) :=
  ⟨(1 : Mat n) ⊗ₖ V.val, by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, one_mul,
      ← Matrix.star_eq_conjTranspose,V.property.1,Matrix.one_kronecker_one]⟩

def sampleRep (e : Fin n × Fin k ≃ Fin m) (V : UMat k) :
    (Fin k → Mat n) →⋆ₐ[ℂ] Mat m :=
  (reorder e).comp (((Unitary.conjStarAlgAut ℂ _ (tensorBasis n V)).toStarAlgHom).comp
    (blockRep n k))

theorem sample_defect [Nonempty (Fin k)] (e : Fin n × Fin k ≃ Fin m) (V : UMat k)
    (f : Fin k → Mat n) (h : ∀ i, ‖defect (f i)‖ < 1 / 100) :
    ‖defect (sampleRep e V f)‖ < 1 / 100 := by
  have he : defect (sampleRep e V f) = sampleRep e V (fun i => defect (f i)) := by
    change _ = sampleRep e V (1 - star f * f)
    rw [map_sub,map_one,map_mul,map_star]
    rfl
  rw [he]
  apply (NonUnitalStarAlgHom.norm_apply_le _ _).trans_lt
  exact (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 100)).mpr h

def amp (e : Fin n × Fin k ≃ Fin m) (P : Mat n) (U : Mat k) : Mat m :=
  reorder e (P ⊗ₖ U)

theorem amp_diagonal (e : Fin n × Fin k ≃ Fin m) (P : Mat n) (V : UMat k)
    (d : Fin k → ℂ) :
    amp e P (V.val * Matrix.diagonal d * star V.val) =
      sampleRep e V (fun i => d i • P) := by
  have hd : P ⊗ₖ Matrix.diagonal d = Matrix.blockDiagonal (fun i => d i • P) := by
    rw [Matrix.kronecker_diagonal]
    congr 1
    funext i
    ext a b : 1
    exact mul_comm _ _
  change reorder e _ = reorder e ((tensorBasis n V).val *
    Matrix.blockDiagonal (fun i => d i • P) * star (tensorBasis n V).val)
  rw [← hd]
  simp only [tensorBasis,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,one_mul,mul_one]

theorem amp_cont (e : Fin n × Fin k ≃ Fin m) {P : A → Mat n} {U : A → Mat k}
    (hp : Continuous P) (hu : Continuous U) :
    Continuous fun x => amp e (P x) (U x) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (((continuous_apply (e.symm j).1).comp ((continuous_apply (e.symm i).1).comp hp))).mul
    ((continuous_apply (e.symm j).2).comp ((continuous_apply (e.symm i).2).comp hu))

theorem amp_pow (e : Fin n × Fin k ≃ Fin m) (P : Mat n) (V : UMat k)
    (d : Fin k → ℂ) (r : ℕ) :
    amp e P ((V.val * Matrix.diagonal d * star V.val) ^ r) =
      sampleRep e V (fun i => d i ^ r • P) := by
  have h := map_pow (Unitary.conjStarAlgAut ℂ _ V) (Matrix.diagonal d) r
  simp only [Unitary.conjStarAlgAut_apply,Matrix.diagonal_pow] at h
  rw [← h,amp_diagonal]
  rfl

def AffineCircle {j : ℕ} (S : ℂ → Mat j) : Prop :=
  ∀ z, S z = plusWeight z • S 1 + minusWeight z • S (-1)

/-- Evaluating a shifted Laurent polynomial on a matrix. The second clause
records linearity when the argument is a cyclic shift with one weighted edge. -/
def Evaluates (e : Fin n × Fin k ≃ Fin m) (Y : A → Circle → Mat n)
    (r : ℕ) (T : A × Mat k → Mat m) : Prop :=
  (∀ x (V : UMat k) (d : Fin k → Circle),
    T (x,V.val * Matrix.diagonal (fun i => (d i : ℂ)) * star V.val) =
      sampleRep e V (fun i => (d i : ℂ) ^ r • Y x (d i))) ∧
  ∀ S : ℂ → Mat k, (∀ j < k, AffineCircle (fun z => S z ^ j)) →
    ∀ x, AffineCircle fun z => T (x,S z)

open Filter in
theorem Laurent.evaluate {Y : A → Circle → Mat n} (hy : Laurent Y) :
    ∀ᶠ r : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ (m : ℕ) (e : Fin n × Fin k ≃ Fin m),
      ∃ T : C(A × Mat k,Mat m), Evaluates e Y r T := by
  induction hy with
  | term j C hc =>
    filter_upwards [eventually_ge_atTop (-j).toNat] with r hr
    let l := (j + (r : ℤ)).toNat
    have hl : (l : ℤ) = r + j := by unfold l; omega
    filter_upwards [eventually_gt_atTop l] with k hk
    intro m e
    let T : C(A × Mat k,Mat m) :=
      ⟨fun p => amp e (C p.1) (p.2 ^ l), amp_cont e (hc.comp continuous_fst) (continuous_snd.pow l)⟩
    refine ⟨T,?_,?_⟩
    · intro x V d
      refine (amp_pow e (C x) V (fun i => (d i : ℂ)) l).trans ?_
      congr 1
      funext i
      rw [← zpow_natCast,hl,zpow_add₀ (Circle.coe_ne_zero _),zpow_natCast,mul_smul]
    · intro S hS x z
      change amp e (C x) (S z ^ l) = plusWeight z • amp e (C x) (S 1 ^ l) +
        minusWeight z • amp e (C x) (S (-1) ^ l)
      have he := hS l hk z
      dsimp only at he
      rw [he]
      simp only [amp,Matrix.kronecker_add,Matrix.kronecker_smul,map_add,map_smul]
  | add hp hq ihp ihq =>
    filter_upwards [ihp,ihq] with r hr hs
    filter_upwards [hr,hs] with k hk hl
    intro m e
    obtain ⟨T,hT,ht⟩ := hk m e
    obtain ⟨U,hU,hu⟩ := hl m e
    refine ⟨T+U,?_,?_⟩
    · intro x V d
      rw [ContinuousMap.add_apply,hT,hU,← map_add]
      congr 1
      funext i
      rw [Pi.add_apply,smul_add]
    · intro S hS x z
      have he := ht S hS x z
      have he' := hu S hS x z
      dsimp only at he he' ⊢
      simp only [ContinuousMap.add_apply,he,he',smul_add]
      abel

theorem unitary_spectral (U : Mat k) (hu : U ∈ Matrix.unitaryGroup (Fin k) ℂ) :
    ∃ (V : UMat k) (d : Fin k → Circle),
      U = V.val * Matrix.diagonal (fun i => (d i : ℂ)) * star V.val := by
  obtain ⟨V,t,h⟩ := unitary_phases (n := k) ⟨U,hu⟩
  refine ⟨V,pointOnCircle ∘ t,?_⟩
  simpa only [Function.comp_def,pointOnCircle_coe] using h

theorem defect_rotate (z : Circle) (r : ℕ) (P : Mat n) :
    defect ((z : ℂ) ^ r • P) = defect P := by
  have h : star (z : ℂ) * (z : ℂ) = 1 := by
    change conj (z : ℂ) * (z : ℂ) = 1
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,Circle.norm_coe]
    simp
  rw [defect,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,star_pow,← mul_pow,h,
    one_pow,one_smul]
  rfl

variable {e : Fin n × Fin k ≃ Fin m} {Y : A → Circle → Mat n}
  {r : ℕ} {T : A × Mat k → Mat m}

omit [TopologicalSpace A] in
theorem Evaluates.bound [Nonempty (Fin k)] (ht : Evaluates e Y r T)
    (hd : ∀ x z, ‖defect (Y x z)‖ < 1 / 100) (x : A) (U : Mat k)
    (hu : U ∈ Matrix.unitaryGroup (Fin k) ℂ) :
    ‖defect (T (x,U))‖ < 1 / 100 := by
  obtain ⟨V,d,rfl⟩ := unitary_spectral U hu
  rw [ht.1]
  apply sample_defect
  intro i
  rw [defect_rotate]
  exact hd _ _

omit [TopologicalSpace A] in
theorem Evaluates.rotation (ht : Evaluates e Y r T) (x : A) (P : Mat n)
    (hy : ∀ z, Y x z = rot P z) (U : Mat k) (hu : U ∈ Matrix.unitaryGroup (Fin k) ℂ) :
    T (x,U) = amp e (1 - P) (U ^ r) + amp e P (U ^ (r+1)) := by
  obtain ⟨V,d,rfl⟩ := unitary_spectral U hu
  rw [ht.1,amp_pow,amp_pow,← map_add]
  congr 1
  funext i
  rw [Pi.add_apply,hy,rot,pow_succ]
  module

section Cyclic
variable [NeZero k]

def initial (k r : ℕ) (z : ℂ) : Mat k :=
  Matrix.diagonal fun i : Fin k => if i.val < r then z else 1

def shift (k : ℕ) [NeZero k] (z : ℂ) : Mat k :=
  Matrix.of fun i j : Fin k => if i = j + 1 then (if i.val = 0 then z else 1) else 0

theorem shift_unit {z : ℂ} (hz : conj z * z = 1) :
    shift k z ∈ Matrix.unitaryGroup (Fin k) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j : 1
  rw [Matrix.mul_apply,Finset.sum_eq_single (j+1)]
  · simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,shift,Matrix.of_apply,
      Matrix.one_apply,ite_true,add_left_inj]
    by_cases h : i = j
    · subst i
      split_ifs <;> simp_all
    · simp [h,Ne.symm h]
  · intro l _ hl; simp [shift,hl]
  · simp

theorem shift_initial (z : ℂ) (hr : r+1 < k) :
    shift k z * initial k r z = initial k (r+1) z * shift k 1 := by
  ext i j : 1
  rw [initial,initial,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : i = j + 1
  · subst i
    have hv : (j + 1 : Fin k).val = (j.val + 1) % k := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < k by omega)]
    by_cases he : j.val + 1 < k
    · rw [Nat.mod_eq_of_lt he] at hv
      simp [shift,hv,show j + 1 ≠ 0 by intro h; rw [h,Fin.val_zero] at hv; omega]
    · rw [show j.val + 1 = k by omega,Nat.mod_self] at hv
      simp [shift,show j + 1 = 0 from Fin.ext hv,show ¬ j.val < r by omega]
  simp [shift,h]

theorem shift_pow (z : ℂ) (hr : r < k) :
    shift k z ^ r = initial k r z * shift k 1 ^ r := by
  induction r with
  | zero =>
    have h : initial k 0 z = 1 := by simp [initial]
    rw [pow_zero,pow_zero,h,one_mul]
  | succ r ih =>
    rw [pow_succ',ih (by omega),← mul_assoc,shift_initial z hr,mul_assoc,← pow_succ']

theorem initial_affine (k r : ℕ) : AffineCircle (initial k r) := by
  intro z
  unfold initial
  rw [← Matrix.diagonal_smul,← Matrix.diagonal_smul,Matrix.diagonal_add]
  congr 1
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,plusWeight,minusWeight]
  split <;> ring

theorem shift_affine (r : ℕ) (hr : r < k) : AffineCircle fun z => shift k z ^ r := by
  intro z
  dsimp only
  rw [shift_pow z hr, shift_pow (-1) hr]
  have e : initial k r 1 = 1 := by simp [initial]
  rw [initial_affine k r z, e, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]

omit [TopologicalSpace A] in
theorem Evaluates.pencil (ht : Evaluates e Y r T)
    (hd : ∀ x z, ‖defect (Y x z)‖ < 1 / 100) (x : A) :
    SmallPencil (fun z => T (x,shift k z)) :=
  ⟨ht.2 _ shift_affine x,fun _ hz => ht.bound hd x _ (shift_unit hz)⟩


end Cyclic

def cut (m r : ℕ) : Mat m :=
  Matrix.diagonal fun i : Fin m => if i.val < r then 1 else 0

theorem cut_proj (m r : ℕ) : IsProjection (cut m r) := by
  constructor
  · change (cut m r).conjTranspose = _
    ext i j : 1
    by_cases h : i = j
    · subst j; simp [cut]
    simp [cut,h,Ne.symm h]
  · unfold cut
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp

theorem amp_mul (e : Fin n × Fin k ≃ Fin m) (P Q : Mat n) (B D : Mat k) :
    amp e P B * amp e Q D = amp e (P * Q) (B * D) := by
  rw [amp,amp,amp,← map_mul,← Matrix.mul_kronecker_mul]

theorem amp_star (e : Fin n × Fin k ≃ Fin m) (P : Mat n) (B : Mat k) :
    star (amp e P B) = amp e (star P) (star B) := by
  rw [amp,amp,← map_star,Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]
  rfl

def splitAmp (e : Fin n × Fin k ≃ Fin m) (P : Mat n) (B D : Mat k) :=
  amp e (1 - P) B + amp e P D

theorem splitAmp_mul (e : Fin n × Fin k ≃ Fin m) {P : Mat n} (hp : IsProjection P)
    (B D C E : Mat k) : splitAmp e P B D * splitAmp e P C E =
      splitAmp e P (B * C) (D * E) := by
  have h₁ : (1 - P) * P = 0 := by rw [sub_mul,one_mul,hp.2,sub_self]
  have h₂ : P * (1 - P) = 0 := by rw [mul_sub,mul_one,hp.2,sub_self]
  have h₃ : (1 - P) * (1 - P) = 1 - P := by rw [mul_sub,mul_one,h₁,sub_zero]
  unfold splitAmp
  rw [add_mul,mul_add,mul_add,amp_mul,amp_mul,amp_mul,amp_mul,h₁,h₂,h₃,hp.2]
  simp [amp]

theorem splitAmp_proj (e : Fin n × Fin k ≃ Fin m) {P : Mat n} (hp : IsProjection P)
    {B D : Mat k} (hb : IsProjection B) (hd : IsProjection D) :
    IsProjection (splitAmp e P B D) := by
  constructor
  · change star (splitAmp e P B D) = _
    have hs : star P = P := hp.1
    have hs' : star B = B := hb.1
    have hs'' : star D = D := hd.1
    unfold splitAmp
    rw [star_add,amp_star,amp_star,star_sub,star_one,hs,hs',hs'']
  · rw [splitAmp_mul _ hp,hb.2,hd.2]

theorem shift_minus [NeZero k] (hr : r < k) :
    shift k (-1) ^ r = shift k 1 ^ r - (2 : ℂ) • (cut k r * shift k 1 ^ r) := by
  have h : initial k r (-1) = 1 - (2 : ℂ) • cut k r := by
    unfold cut initial
    rw [← Matrix.diagonal_smul,← Matrix.diagonal_one,Matrix.diagonal_sub]
    congr 1
    funext i
    simp only [Pi.smul_apply,smul_eq_mul]
    split <;> norm_num
  rw [shift_pow _ hr,h,sub_mul,one_mul,smul_mul_assoc]

theorem splitAmp_sub (e : Fin n × Fin k ≃ Fin m) (P : Mat n) (B D C E : Mat k) :
    splitAmp e P (B - (2 : ℂ) • C) (D - (2 : ℂ) • E) =
      splitAmp e P B D - (2 : ℂ) • splitAmp e P C E := by
  have h (P : Mat n) (B D : Mat k) :
      amp e P (B - (2 : ℂ) • D) = amp e P B - (2 : ℂ) • amp e P D := by
    have he : P ⊗ₖ (B - (2 : ℂ) • D) = P ⊗ₖ B - (2 : ℂ) • (P ⊗ₖ D) := by
      ext ⟨i,j⟩ ⟨u,v⟩ : 1
      simp [mul_sub,mul_left_comm]
    rw [amp,he,map_sub,map_smul]
    rfl
  unfold splitAmp
  rw [h,h,smul_add]
  abel

omit [TopologicalSpace A] in
theorem Evaluates.ratio [NeZero k] (ht : Evaluates e Y r T)
    (hd : ∀ x z, ‖defect (Y x z)‖ < 1 / 100) (hr : r+1 < k)
    (x : A) {P : Mat n} (hp : IsProjection P) (hy : ∀ z, Y x z = rot P z) :
    pencilRatio (fun z => T (x,shift k z)) =
      1 - (2 : ℂ) • splitAmp e P (cut k r) (cut k (r+1)) := by
  have hu := small_defect_unit ((ht.pencil hd x).2 1 (by simp))
  have eq : T (x,shift k (-1)) =
      (1 - (2 : ℂ) • splitAmp e P (cut k r) (cut k (r+1))) * T (x,shift k 1) := by
    rw [ht.rotation x P hy _ (shift_unit (by simp)),ht.rotation x P hy _ (shift_unit (by simp))]
    change splitAmp e P _ _ = _ * splitAmp e P _ _
    rw [sub_mul,one_mul,smul_mul_assoc,splitAmp_mul _ hp,shift_minus (show r < k by omega),
      shift_minus hr,splitAmp_sub]
  unfold pencilRatio
  dsimp only at hu ⊢
  rw [eq,mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),mul_one]


structure BlockOrder (e : Fin n × Fin k ≃ Fin m) (r : ℕ) : Prop where
  odd : ∀ (i : Fin n) (j : Fin k) (hj : j.val < r),
    (e (i,j)).val = 2 * (finProdFinEquiv (i, (⟨j.val,hj⟩ : Fin r))).val + 1
  even : ∀ (i : Fin n) (j : Fin k), j.val = r → (e (i,j)).val = 2 * i.val

theorem blockOrder_exists (n k r : ℕ) (hk : 2 * (r+1) ≤ k) :
    ∃ e : Fin n × Fin k ≃ Fin (n*k), BlockOrder e r := by
  have he : 2*n ≤ n*k := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  have ho : 2*(n*r) ≤ n*k := by rw [← mul_assoc, mul_comm 2, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  let f : (Fin n × Fin r) ⊕ Fin n → Fin n × Fin k :=
    Sum.elim (fun p => (p.1,⟨p.2.val,by omega⟩)) (fun i => (i,⟨r,by omega⟩))
  let g : (Fin n × Fin r) ⊕ Fin n → Fin (n*k) :=
    Sum.elim (fun p => ⟨2 * (finProdFinEquiv p).val + 1,by omega⟩) (fun i => ⟨2*i.val,by omega⟩)
  have hf : Function.Injective f := by
    rintro (⟨i,j⟩|i) (⟨a,b⟩|a) h <;> simp only [f,Sum.elim_inl,Sum.elim_inr,
      Prod.mk.injEq,Fin.mk.injEq] at h
    · exact congrArg Sum.inl (Prod.ext h.1 (Fin.ext h.2))
    · omega
    · omega
    · exact congrArg Sum.inr h.1
  have hg : Function.Injective g := by
    rintro (p|i) (q|a) h <;> simp only [g,Sum.elim_inl,Sum.elim_inr,Fin.mk.injEq] at h
    · exact congrArg Sum.inl (finProdFinEquiv.injective (Fin.ext (by omega)))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  obtain ⟨perm,hperm⟩ := Equiv.Perm.exists_extending_pair (finProdFinEquiv ∘ f) g
    (finProdFinEquiv.injective.comp hf) hg
  refine ⟨finProdFinEquiv.trans perm,?_,?_⟩
  · intro i j hj
    exact congrArg Fin.val (hperm (.inl (i,⟨j.val,hj⟩)))
  · intro i j hj
    have hh : j = ⟨r,by omega⟩ := Fin.ext hj
    rw [hh]
    exact congrArg Fin.val (hperm (.inr i))

def axis (i : ℕ) : Vec := fun j => if j = i then 1 else 0

def paddedCol (P : Mat n) (i : Fin n) : Vec :=
  fun j => if h : j < n then P ⟨j,h⟩ i else 0

theorem col_sum (P : Mat n) (i : Fin n) :
    paddedCol P i = ∑ j, P j i • axis j.val := by
  funext p
  rw [Finset.sum_apply]
  by_cases hp : p < n
  · rw [Finset.sum_eq_single (⟨p,hp⟩ : Fin n)]
    · simp [paddedCol,axis,hp]
    · intro j _ hj
      simp [axis,show p ≠ j.val from fun h => hj (Fin.ext h.symm)]
    · simp
  · simp [paddedCol,hp,axis,show ∀ j : Fin n, p ≠ j.val by intro j; omega]

theorem axis_block (b i : ℕ) (hb : b < 2) : block b (axis i) = axis (2*i+b) := by
  funext p
  simp only [block,LinearMap.coe_mk,AddHom.coe_mk,axis]
  split_ifs <;> first | rfl | omega

theorem cut_col (j : Fin m) (r : ℕ) :
    paddedCol (cut m r) j = if j.val < r then axis j.val else 0 := by
  rw [col_sum]
  rw [Finset.sum_eq_single j]
  · simp [cut,ite_smul]
  · intro i _ hi; simp [cut,hi]
  · simp

def stabilized (e : Fin n × Fin k ≃ Fin m) (r : ℕ) (P : Mat n) :=
  splitAmp e P (cut k r) (cut k (r+1))

theorem stabilized_apply (e : Fin n × Fin k ≃ Fin m) (r : ℕ) (P : Mat n)
    (i a : Fin n) (j b : Fin k) :
    stabilized e r P (e (a,b)) (e (i,j)) =
      if b = j then
        (if j.val < r then (1 : Mat n) a i else if j.val = r then P a i else 0)
      else 0 := by
  have aux (Q : Mat n) (B : Mat k) : amp e Q B (e (a,b)) (e (i,j)) = Q a i * B b j := by
    change (Q ⊗ₖ B) (e.symm (e (a,b))) (e.symm (e (i,j))) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,Matrix.kronecker_apply]
  rw [stabilized,splitAmp,Matrix.add_apply,aux,aux]
  by_cases hb : b = j
  · subst b
    simp only [cut,Matrix.diagonal_apply_eq,Matrix.sub_apply,ite_true]
    split_ifs <;> first | omega | simp
  · simp [cut,hb]

theorem stabilized_col (he : BlockOrder e r) (P : Mat n) (i : Fin n) (j : Fin k) :
    paddedCol (stabilized e r P) (e (i,j)) =
      if h : j.val < r then block 1 (axis (finProdFinEquiv (i, (⟨j.val,h⟩ : Fin r))).val)
      else if j.val = r then block 0 (paddedCol P i) else 0 := by
  rw [col_sum,← Equiv.sum_comp e,Fintype.sum_prod_type]
  simp only [stabilized_apply,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  by_cases hj : j.val < r
  · simp [hj,Matrix.one_apply,ite_smul,he.odd i j hj,axis_block 1 _ (by decide)]
  · by_cases h : j.val = r
    · simp [h,col_sum,map_sum,he.even _ j h,axis_block 0 _ (by decide)]
    · simp [hj,h]

theorem stabilized_range (he : BlockOrder e r) (hr : r < k) (hm : n*r ≤ m) (P : Mat n) :
    planeRange (stabilized e r P) = (planeRange P).map (block 0) ⊔
      (planeRange (cut m (n*r))).map (block 1) := by
  have col (M : Mat m) (j : Fin m) : paddedCol M j ∈ planeRange M :=
    Submodule.subset_span ⟨j,rfl⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨j,rfl⟩
    obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective j
    change paddedCol (stabilized e r P) (e (a,b)) ∈ _
    rw [stabilized_col he]
    split
    · rename_i hb
      let i := finProdFinEquiv (a, (⟨b.val,hb⟩ : Fin r))
      let p : Fin m := ⟨i.val,i.isLt.trans_le hm⟩
      apply Submodule.mem_sup_right
      refine ⟨paddedCol (cut m (n*r)) p,col _ _,?_⟩
      rw [cut_col,ite_eq_left (show p.val < n*r from i.isLt)]
    · split
      · apply Submodule.mem_sup_left
        exact ⟨paddedCol P a,Submodule.subset_span ⟨a,rfl⟩,rfl⟩
      · exact Submodule.zero_mem _
  · apply sup_le
    · unfold planeRange
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      have h := col (stabilized e r P) (e (i,⟨r,hr⟩))
      rw [stabilized_col he,dite_eq_right (by simp),ite_eq_left rfl] at h
      exact h
    · unfold planeRange
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
      change block 1 (paddedCol (cut m (n*r)) j) ∈ planeRange (stabilized e r P)
      rw [cut_col]
      split
      · rename_i hj
        obtain ⟨⟨i,b⟩,hb⟩ := finProdFinEquiv.surjective (⟨j.val,hj⟩ : Fin (n*r))
        have h := col (stabilized e r P) (e (i,⟨b.val,b.isLt.trans hr⟩))
        rw [stabilized_col he,dite_eq_left (show b.val < r from b.isLt)] at h
        have hv := congrArg Fin.val hb
        rw [← show (finProdFinEquiv (i,b)).val = j.val from hv]
        exact h
      · rw [map_zero]; exact Submodule.zero_mem _

open Filter in
theorem cyclic_extension : pencilExtension.{v} := by
  intro A _ _ _ n Y hy hd
  obtain ⟨r,hr⟩ := hy.evaluate.exists
  obtain ⟨k,hk,hk'⟩ := (hr.and (eventually_ge_atTop (2*(r+1)))).exists
  let : NeZero k := ⟨by omega⟩
  obtain ⟨e,he⟩ := blockOrder_exists n k r hk'
  obtain ⟨T,ht⟩ := hk _ e
  have hd' (x : A) (z : Circle) : ‖defect (Y (x,z))‖ < 1 / 100 := hd (x,z)
  refine ⟨n*k,cut (n*k) (n*r),fun x z => T (x,shift k z),cut_proj _ _,
    ht.pencil hd',fun z => T.continuous.comp (continuous_id.prodMk continuous_const),?_⟩
  intro x P hp hx
  exact ⟨stabilized e r P,splitAmp_proj _ hp (cut_proj _ _) (cut_proj _ _),
    ht.ratio hd' (by omega) x hp hx,
    stabilized_range he (by omega) (Nat.mul_le_mul_left _ (by omega)) P⟩

end Matrices

theorem stableEquality : PowerSpec.stableEquality.{v} :=
  equality_of_pencil cyclic_extension


section Generation
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder
variable {n m k r : ℕ} {e : Fin n × Fin k ≃ Fin m}
  {Y : A → Circle → Mat n} {T : A × Mat k → Mat m}

def orderFirst (n k : ℕ) : Fin n × Fin k ≃ Fin (k*n) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

def copies (e : Fin n × Fin k ≃ Fin m) : (Fin k → Mat n) →⋆ₐ[ℂ] Mat m :=
  (reorder e).comp (blockRep n k)

theorem copies_eq (e : Fin n × Fin k ≃ Fin m) :
    sampleRep e 1 = copies e := by
  ext f : 1
  change reorder e ((tensorBasis n 1).val * _ * star (tensorBasis n 1).val) =
    reorder e (Matrix.blockDiagonal f)
  have h : (tensorBasis n (1 : UMat k)).val = 1 := Matrix.one_kronecker_one
  rw [h,one_mul,star_one,mul_one]
  rfl

theorem copies_first [NeZero k] (P : Mat n) :
    copies (orderFirst n k) (fun j => if j = 0 then P else 1) =
      extendUnitary (k*n) P := by
  let e := orderFirst n k
  ext i j : 1
  obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨c,d⟩,rfl⟩ := e.surjective j
  change Matrix.blockDiagonal (fun j : Fin k => if j = 0 then P else 1)
    (e.symm (e (a,b))) (e.symm (e (c,d))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply, Matrix.blockDiagonal_apply]
  have hv (x : Fin n) (y : Fin k) : (e (x,y)).val = x.val + n*y.val := rfl
  have lt (x : Fin n) (y : Fin k) : (e (x,y)).val < n ↔ y = 0 := by
    rw [hv]
    constructor
    · intro h
      by_contra hn
      have hh : 1 ≤ y.val := Nat.one_le_iff_ne_zero.mpr (fun hy => hn (Fin.ext hy))
      have := Nat.mul_le_mul_left n hh
      rw [mul_one] at this
      omega
    · rintro rfl; simp
  rw [extendUnitary,Matrix.add_apply,Matrix.of_apply,Matrix.one_apply]
  simp only [Equiv.apply_eq_iff_eq]
  by_cases hb : b = 0
  · subst b
    by_cases hd : d = 0
    · subst d
      have he (x : Fin n) (h : (e (x,0)).val < n) :
          (⟨(e (x,0)).val,h⟩ : Fin n) = x := Fin.ext (by simp [hv])
      rw [dite_eq_left ⟨(lt a _).mpr rfl,(lt c _).mpr rfl⟩,he,he,Matrix.sub_apply,Matrix.one_apply]
      simp
    · rw [dite_eq_right (fun h => hd ((lt c d).mp h.2))]
      simp [Ne.symm hd]
  · rw [dite_eq_right (fun h => hb ((lt a b).mp h.1))]
    simp [hb,Matrix.one_apply]
    split_ifs <;> simp_all

theorem extend_cont (m : ℕ) {f : A → Mat n} (hf : Continuous f) :
    Continuous fun x => extendUnitary m (f x) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [extendUnitary,Matrix.add_apply,Matrix.of_apply]
  split <;> fun_prop

theorem extend_isUnit [NeZero k] {P : Mat n} (hp : IsUnit P) :
    IsUnit (extendUnitary (k*n) P) := by
  rw [← copies_first]
  apply IsUnit.map
  apply isUnit_iff_exists_inv.mpr
  refine ⟨fun j => if j = 0 then P⁻¹ else 1,?_⟩
  funext j
  simp only [Pi.mul_apply,Pi.one_apply]
  split
  · exact Matrix.mul_nonsing_inv _ (P.isUnit_iff_isUnit_det.mp hp)
  · simp

theorem initial_one (k r : ℕ) : initial k r 1 = 1 := by simp [initial]

theorem initial_eq (k r : ℕ) (z : ℂ) :
    initial k r z = 1 + (z - 1) • cut k r := by
  unfold initial cut
  rw [← Matrix.diagonal_smul,← Matrix.diagonal_one, Matrix.diagonal_add]
  congr 1
  funext i
  simp only [Pi.smul_apply,smul_eq_mul]
  split <;> simp

theorem amp_projection (e : Fin n × Fin k ≃ Fin m) (r : ℕ) :
    IsProjection (amp e 1 (cut k r)) := by
  constructor
  · change star _ = _
    rw [amp_star,star_one,show star (cut k r) = cut k r from (cut_proj _ _).1]
  · rw [amp_mul,one_mul,(cut_proj _ _).2]

theorem amp_one (e : Fin n × Fin k ≃ Fin m) : amp e 1 1 = 1 := by
  rw [amp,Matrix.one_kronecker_one,map_one]

theorem amp_rotation (e : Fin n × Fin k ≃ Fin m) (r : ℕ) (t : I) :
    amp e 1 (initial k r (phase t)) = rotatePlane (amp e 1 (cut k r)) t := by
  rw [initial_eq,amp,Matrix.kronecker_add,Matrix.one_kronecker_one,Matrix.kronecker_smul,
    map_add,map_one,map_smul]
  rfl

theorem amp_mem (e : Fin n × Fin k ≃ Fin m) {U : Mat k}
    (hu : U ∈ Matrix.unitaryGroup (Fin k) ℂ) : amp e 1 U ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [amp_star,star_one,amp_mul,one_mul,hu.1,amp_one]

theorem initial_mem (k r : ℕ) (z : Circle) :
    initial k r z ∈ Matrix.unitaryGroup (Fin k) ℂ := by
  obtain ⟨t,rfl⟩ := pointOnCircle_surj z
  rw [pointOnCircle_coe,initial_eq]
  exact rotatePlane_unitary (cut_proj k r) t

theorem shift_initial_one [NeZero k] (hk : 1 < k) (z : ℂ) :
    initial k 1 z * shift k 1 = shift k z := by
  simpa using (shift_pow z hk).symm


variable [NeZero k]

theorem initial_cont (k r : ℕ) : Continuous (initial k r) := by
  simp_rw [funext (initial_eq k r)]
  fun_prop

omit [NeZero k] in
theorem unitary_path (U : UMat k) :
    ∃ W : C(I,Mat k), W 0 = 1 ∧ W 1 = U.val ∧
      ∀ s, W s ∈ Matrix.unitaryGroup (Fin k) ℂ := by
  let γ := selfAdjoint.expUnitaryPathToOne (Unitary.argSelfAdjoint U)
  refine ⟨⟨fun s => (γ s).val,continuous_subtype_val.comp γ.continuous⟩,
    congrArg Subtype.val γ.source,?_,fun s => (γ s).property⟩
  exact (congrArg Subtype.val γ.target).trans (exp_arg_matrix U)

omit [TopologicalSpace A] in
theorem Evaluates.first {T : A × Mat k → Mat (k*n)}
    (ht : Evaluates (orderFirst n k) Y r T) (hY : ∀ x, Y x 1 = 1) (x : A) (z : Circle) :
    T (x,initial k 1 z) =
      amp (orderFirst n k) 1 (initial k 1 z ^ r) * extendUnitary (k*n) (Y x z) := by
  let d (i : Fin k) : Circle := if i = 0 then z else 1
  have he : (1 : UMat k).val * Matrix.diagonal (fun i => (d i : ℂ)) * star (1 : UMat k).val =
      initial k 1 z := by
    simp only [show (1 : UMat k).val = 1 from rfl,one_mul,star_one,mul_one,initial]
    congr 1
    funext i
    by_cases h : i = 0
    · simp [d,h]
    · simp [d,h,show ¬ i.val < 1 by intro hi; exact h (Fin.ext (show i.val = 0 by omega))]
  have h := ht.1 x 1 d
  have ha := amp_pow (orderFirst n k) 1 1 (fun i => (d i : ℂ)) r
  rw [he,copies_eq] at h ha
  rw [h,ha,← copies_first,← map_mul]
  congr 1
  funext i
  rw [Pi.mul_apply,smul_mul_assoc,one_mul]
  by_cases hi : i = 0 <;> simp [d,hi,hY]

/-- Move the auxiliary matrix argument from a diagonal loop to a cyclic
shift. The left factor compensates for clearing negative powers. -/
theorem Evaluates.shift_path {T : C(A × Mat k,Mat (k*n))}
    (ht : Evaluates (orderFirst n k) Y r T) (hY : ∀ x, Y x 1 = 1)
    (hd : ∀ x z, ‖defect (Y x z)‖ < 1 / 100) (hr : r < k) (hk : 1 < k) :
    ∃ W : C(I × (A × Circle),Mat (k*n)), (∀ p, IsUnit (W p)) ∧
      (∀ x z, W (0,x,z) = amp (orderFirst n k) 1 (initial k r z) *
        extendUnitary (k*n) (Y x z)) ∧
      (∀ x z, W (1,x,z) = T (x,shift k z)) := by
  let e := orderFirst n k
  obtain ⟨R,h₀,h₁,hR⟩ := unitary_path (k := k) ⟨shift k 1,shift_unit (by simp)⟩
  change R 1 = shift k 1 at h₁
  let B (s : I) (z : Circle) := initial k 1 z * R s
  let D (s : I) (z : Circle) := initial k r z * R s ^ r
  have hb (s : I) (z : Circle) : B s z ∈ unitary (Mat k) :=
    (unitary _).mul_mem (initial_mem k 1 z) (hR s)
  have hd' (s : I) (z : Circle) : D s z ∈ unitary (Mat k) :=
    (unitary _).mul_mem (initial_mem k r z) ((unitary _).pow_mem (hR s) r)
  let W (p : I × A × Circle) :=
    amp e 1 (D p.1 p.2.2 * star (B p.1 p.2.2 ^ r)) * T (p.2.1,B p.1 p.2.2)
  have hc : Continuous W := by
    have hB : Continuous (fun p : I × A × Circle => B p.1 p.2.2) :=
      ((initial_cont k 1).comp (continuous_subtype_val.comp continuous_snd.snd)).mul
        (R.continuous.comp continuous_fst)
    have hD : Continuous (fun p : I × A × Circle => D p.1 p.2.2) :=
      ((initial_cont k r).comp (continuous_subtype_val.comp continuous_snd.snd)).mul
        ((R.continuous.comp continuous_fst).pow r)
    exact (amp_cont e continuous_const (hD.mul (hB.pow r).star)).mul
      (T.continuous.comp (continuous_snd.fst.prodMk hB))
  refine ⟨⟨W,hc⟩,?_,?_,?_⟩
  · rintro ⟨s,x,z⟩
    have hm := amp_mem e ((unitary _).mul_mem (hd' s z)
      (Unitary.star_mem ((unitary _).pow_mem (hb s z) r)))
    exact (IsUnit.of_mul_eq_one _ hm.2).mul (small_defect_unit (ht.bound hd x _ (hb s z)))
  · intro x z
    have h : initial k 1 z ^ r ∈ unitary (Mat k) :=
      (unitary _).pow_mem (initial_mem k 1 z) r
    change W (0,x,z) = _
    simp only [W,D,B,h₀,one_pow,mul_one,ht.first hY,e]
    rw [← mul_assoc,amp_mul,one_mul,mul_assoc,h.1,mul_one]
  · intro x z
    have h : shift k z ^ r ∈ unitary (Mat k) :=
      (unitary _).pow_mem (shift_unit (by
        rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,Circle.norm_coe]; simp)) r
    change W (1,x,z) = _
    simp only [W,D,B,h₁,shift_initial_one hk,← shift_pow _ hr]
    rw [h.2,amp_one,one_mul]

def early (t : I) : I :=
  ⟨min (2*t.val) 1,le_min (by linarith [t.property.1]) zero_le_one,min_le_right _ _⟩

def late (t : I) : I :=
  ⟨max (2*t.val - 1) 0, le_max_right _ _,max_le (by linarith [t.property.2]) zero_le_one⟩

theorem stagger (a b : I → Mat m) (ha : a 1 = 1) (hb : b 0 = 1) (t : I) :
    b (late t) * a (early t) = joinAt a b t := by
  unfold joinAt
  split
  · rename_i h
    have e : late t = 0 := Subtype.ext (max_eq_right (by linarith : 2*t.val - 1 ≤ 0))
    rw [e,hb,one_mul]
    congr 1
    exact Subtype.ext (min_eq_left (by linarith : 2*t.val ≤ 1))
  · rename_i h
    have e : early t = 1 := Subtype.ext (min_eq_right (by linarith : 1 ≤ 2*t.val))
    rw [e,ha,mul_one]
    congr 1
    exact Subtype.ext (max_eq_left (by linarith : 0 ≤ 2*t.val - 1))

open Set.Icc in
theorem join_product [CompactSpace A] [T2Space A] (U : C(A × I, Mat n)) (hu : basedUnitary U)
    (Z : C(A × Circle,Mat n)) (he : ∀ x t, Z (x,pointOnCircle t) = U (x,t))
    (k : ℕ) [NeZero k] (r : ℕ) :
    ∃ W : C(I × (A × Circle),Mat (k*n)), (∀ p, IsUnit (W p)) ∧
      (∀ x t, W (0,x,pointOnCircle t) = joinAt (fun s => extendUnitary (k*n) (U (x,s)))
        (rotatePlane (amp (orderFirst n k) 1 (cut k r))) t) ∧
      (∀ x z, W (1,x,z) = amp (orderFirst n k) 1 (initial k r z) * extendUnitary (k*n) (Z (x,z))) := by
  let e := orderFirst n k
  let Q := amp e 1 (cut k r)
  have hq := amp_projection e r
  let a (p : (I × A) × I) := convexComb (early p.2) p.2 p.1.1
  let b (p : (I × A) × I) := convexComb (late p.2) p.2 p.1.1
  have ha : Continuous a := by unfold a early convexComb; fun_prop
  have hb : Continuous b := by unfold b late convexComb; fun_prop
  let H : C((I × A) × I, Mat (k*n)) :=
    ⟨fun p => rotatePlane Q (b p) * extendUnitary (k*n) (U (p.1.2,a p)), by
      refine Continuous.mul ?_ (extend_cont _ (U.continuous.comp (continuous_fst.snd.prodMk ha)))
      unfold rotatePlane phase
      fun_prop⟩
  have hH : basedUnitary H := by
    constructor
    · intro p
      exact (unitary _).mul_mem (rotatePlane_unitary hq (b p))
        (extend_mem (by simpa using Nat.mul_le_mul_right n (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)))
          (hu.1 (p.1.2,a p)))
    intro p
    have h₀ : early 0 = 0 := Subtype.ext (by norm_num [early])
    have h₁ : early 1 = 1 := Subtype.ext (by norm_num [early])
    have g₀ : late 0 = 0 := Subtype.ext (by norm_num [late])
    have g₁ : late 1 = 1 := Subtype.ext (by norm_num [late])
    simp only [H,ContinuousMap.coe_mk,a,b,h₀,h₁,g₀,g₁,convexComb_eq,(hu.2 p.2).1,(hu.2 p.2).2,
      extend_one]
    simp [rotatePlane,phase,Complex.exp_two_pi_mul_I]
  obtain ⟨W,hw,hw'⟩ := descend_circle H hH
  let W' : C(I × (A × Circle),Mat (k*n)) :=
    ⟨fun p => W ((p.1,p.2.1),p.2.2),by fun_prop⟩
  refine ⟨W',fun p => IsUnit.of_mul_eq_one _ (hw ((p.1,p.2.1),p.2.2)).2,?_,?_⟩
  · intro x t
    change W ((0,x),pointOnCircle t) = _
    rw [hw']
    simp only [H,ContinuousMap.coe_mk,a,b,convexComb_zero]
    exact stagger (fun s => extendUnitary (k*n) (U (x,s))) (rotatePlane Q)
      (by rw [(hu.2 x).2,extend_one]) (by simp [rotatePlane,phase]) t
  · intro x z
    obtain ⟨t,rfl⟩ := pointOnCircle_surj z
    change W ((1,x),pointOnCircle t) = _
    rw [hw',he,pointOnCircle_coe,amp_rotation]
    simp only [H,ContinuousMap.coe_mk,a,b,convexComb_one]
    rfl

theorem straight_isUnit {M N : Mat n} (hm : M ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hn : ‖N - M‖ < 1 / 1000) (s : I) :
    IsUnit (M + (s.val : ℂ) • (N - M)) := by
  apply near_unit (M := M) (by simp [defect,hm.1])
  rw [show M - (M + (s.val : ℂ) • (N - M)) = -((s.val : ℂ) • (N - M)) by abel,
    norm_neg,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg s.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) s.property.2).trans (by linarith)

theorem approximate_product (Z Y : C(A × Circle,Mat n))
    (hz : ∀ p, Z p ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hy : ∀ p, ‖Y p - Z p‖ < 1 / 1000) (k : ℕ) [NeZero k] (r : ℕ) :
    ∃ W : C(I × (A × Circle),Mat (k*n)), (∀ p, IsUnit (W p)) ∧
      (∀ x z, W (0,x,z) = amp (orderFirst n k) 1 (initial k r z) * extendUnitary (k*n) (Z (x,z))) ∧
      (∀ x z, W (1,x,z) = amp (orderFirst n k) 1 (initial k r z) * extendUnitary (k*n) (Y (x,z))) := by
  let H (p : I × A × Circle) := Z p.2 + (p.1.val : ℂ) • (Y p.2 - Z p.2)
  have hh : Continuous H := by unfold H; fun_prop
  let e := orderFirst n k
  let W : C(I × (A × Circle),Mat (k*n)) :=
    ⟨fun p => amp e 1 (initial k r p.2.2) * extendUnitary (k*n) (H p),
      (amp_cont e continuous_const ((initial_cont k r).comp
        (continuous_subtype_val.comp continuous_snd.snd))).mul (extend_cont _ hh)⟩
  refine ⟨W,?_,?_,?_⟩
  · intro p
    have h := amp_mem e (initial_mem k r p.2.2)
    exact (IsUnit.of_mul_eq_one _ h.2).mul (extend_isUnit (straight_isUnit (hz p.2) (hy p.2) p.1))
  · intro x z; simp [W,H,e]
  · intro x z; simp [W,H,e]

open Filter in
theorem cyclic_linearization : pencilLinearization.{v} := by
  intro A _ _ _ n U hu Y hy hd he hclose
  obtain ⟨Z,hz,hzu⟩ := descend_circle U hu
  have hZY (p : A × Circle) : ‖Y p - Z p‖ < 1 / 1000 := by
    rcases p with ⟨x,z⟩
    obtain ⟨t,rfl⟩ := pointOnCircle_surj z
    rw [hzu]
    exact hclose _ _
  obtain ⟨r,hr⟩ := hy.evaluate.exists
  obtain ⟨k,hk,hk'⟩ := (hr.and (eventually_gt_atTop (r+1))).exists
  let : NeZero k := ⟨by omega⟩
  let e := orderFirst n k
  obtain ⟨T,ht⟩ := hk _ e
  have hd' (x : A) (z : Circle) : ‖defect (Y (x,z))‖ < 1 / 100 := hd (x,z)
  obtain ⟨W,hW,hw₀,hw₁⟩ := join_product U hu Z hzu k r
  obtain ⟨V,hV,hv₀,hv₁⟩ := approximate_product Z Y hz hZY k r
  obtain ⟨D,hD,hd₀,hd₁⟩ := ht.shift_path he hd' (by omega) (by omega)
  obtain ⟨B,hB,hb₀,hb₁⟩ := gl_trans W V hW hV
    (fun p => (hw₁ p.1 p.2).trans (hv₀ p.1 p.2).symm)
  obtain ⟨C,hC,hc₀,hc₁⟩ := gl_trans B D hB hD
    (fun p => (hb₁ p).trans ((hv₁ p.1 p.2).trans (hd₀ p.1 p.2).symm))
  have hn : n ≤ k*n := by
    simpa using Nat.mul_le_mul_right n (show 1 ≤ k by omega)
  exact ⟨k*n,hn,ContinuousMap.const A (amp e 1 (cut k r)),fun x z => T (x,shift k z),C,
    fun _ => amp_projection _ _,ht.pencil hd',
    fun _ => T.continuous.comp (continuous_id.prodMk continuous_const),hC,
    fun x t => (hc₀ _).trans ((hb₀ _).trans (hw₀ x t)),
    fun x z => (hc₁ _).trans (hd₁ x z)⟩

end Generation

theorem stableGeneration : PowerSpec.stableGeneration.{v} :=
  generation_of_pencil cyclic_linearization

end IndexGeometry.TOP05.PowerStableClasses
