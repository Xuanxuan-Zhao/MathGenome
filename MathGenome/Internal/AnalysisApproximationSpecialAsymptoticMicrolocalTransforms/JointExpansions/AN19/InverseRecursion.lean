import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.InverseRecursion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatrixEstimates
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_03
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.InverseRecursion
open Bookkeeping CompactComposition MatrixEstimates C01_02
open private cutoff cutoffSymbol plus from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_03
open private peq pc padd raise finite_mi coord_len from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SummationTail
open private prodBd from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02
variable {n q : ℕ} {U : Set (E n)} {m l : ℝ} {a b : Mat n q q} {S G : Set (E n × E n)}
local notation "V" => E n × E n

private lemma localize {f g : Sym n} (hf : IsSymbol U 0 f) (ho : IsOpen G)
    (hs : ∀ z, z.1 ∈ U → z ∉ G → f =ᶠ[𝓝 z] 0)
    (hg : ContDiffOn ℝ ∞ g G)
    (hb : ∀ K ⊆ U, IsCompact K → ∀ α β, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ K, ∀ ξ, (x,ξ) ∈ G → ‖mixed α β g (x,ξ)‖ ≤ C * rho ξ ^ (m - degree β)) :
    IsSymbol U m (f*g) := by
  have ez (z : V) (hx : z.1 ∈ U) (hz : z ∉ G) : f*g =ᶠ[𝓝 z] 0 := by
    filter_upwards [hs z hx hz] with w hw
    simp [hw]
  refine ⟨hf.1,?_,?_⟩
  · intro z hz
    by_cases h : z ∈ G
    · exact (hf.2.1 z hz).mul ((hg.contDiffAt (ho.mem_nhds h)).contDiffWithinAt)
    · exact (contDiffAt_const (c := (0:ℂ)) |>.congr_of_eventuallyEq
        (ez z hz.1 h)).contDiffWithinAt
  intro K hk hc α β
  let N := degree α + degree β
  obtain ⟨A,hA,ha⟩ := finite_bounds (hf.2.2 K hk hc) N
  choose C _ bc using hb K hk hc
  let I := {γ : MI n // degree γ ≤ N}
  let : Finite I := (finite_mi n N).to_subtype
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun p : I × I => C p.1.val p.2.val)
  obtain ⟨D,hD,bd⟩ := prodBd N A (max B 0) hA (le_max_right _ _)
  refine ⟨D,hD,fun x hx ξ => ?_⟩
  have hp : 0 < rho ξ := by unfold rho; positivity
  by_cases h : (x,ξ) ∈ G
  · have bg : Bound N (max B 0) m g (x,ξ) := by
      intro γ δ hgd
      apply (bc γ δ x hx ξ h).trans
      exact mul_le_mul_of_nonneg_right (le_max_of_le_left
        (hB (Set.mem_range.mpr ⟨(⟨γ,by omega⟩,⟨δ,by omega⟩),rfl⟩))) (by positivity)
    have t := bd ((hf.1.prod isOpen_univ).inter ho) ⟨⟨hk hx,trivial⟩,h⟩
      (hf.2.1.mono Set.inter_subset_left) (hg.mono Set.inter_subset_right)
      (ha x hx ξ) bg α β le_rfl
    simpa only [zero_add,degree] using t
  · unfold mixed
    rw [(peq (ez _ (hk hx) h) _).eq_of_nhds]
    change ‖partials _ (fun _ => (0:ℂ)) _‖ ≤ _
    rw [pc,ite_self,norm_zero]
    positivity

private def direction (z : V) : V := (z.1, ‖z.2‖⁻¹ • z.2)

private lemma direction_smooth {z : V} (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ direction z :=
  contDiffAt_fst.prodMk (((contDiffAt_snd.norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul
    contDiffAt_snd)

private lemma direction_ray (z : V) {r : ℝ} (hr : 0 < r) :
    direction (z.1,r • z.2) = direction z := by
  simp [direction,norm_smul, abs_of_pos hr, smul_smul, hr.ne']

private def Hom (U : Set (E n)) (m : ℝ) (p : Sym n) :=
  HomogeneousOn U m p ∧ ContDiffOn ℝ ∞ p (U ×ˢ {ξ | ξ ≠ 0})

private def Weight (U : Set (E n)) (G : Set (E n × E n)) (u : Sym n) :=
  Hom U 0 u ∧ ∀ z : V, z.2 ≠ 0 → z ∉ G → u =ᶠ[𝓝 z] 0

private lemma patchCut (hu : IsOpen U) (hs : IsCompact S) (hn : ∀ z ∈ S, ‖z.2‖ = 1)
    (hg : OpenCone U G) (hsg : S ⊆ G) {R : ℝ} (hr : 0 < R) :
    ∃ f : Sym n, IsSymbol U 0 f ∧
      (∀ z : V, z.1 ∈ U → z ∉ G ∩ {w | R < ‖w.2‖} → f =ᶠ[𝓝 z] 0) ∧
      (∀ z ∈ S, ∀ t : ℝ, 4*R < t → f =ᶠ[𝓝 (z.1,t • z.2)] 1) ∧
      ∃ u v, Weight U G u ∧ Weight U G v ∧ (∀ z, u z ≠ 0 → v z = 1) ∧
        ∀ z : V, 4*R < ‖z.2‖ → f z = u z := by
  obtain ⟨W,hw,hsw,hW⟩ := normal_exists_closure_subset hs.isClosed hg.1 hsg
  obtain ⟨T,ht,hwt,hT⟩ := normal_exists_closure_subset isClosed_closure hg.1 hW
  obtain ⟨φ,hφ,_,hφs,hφw⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) ht isClosed_closure hwt
  obtain ⟨χ,hχ,hzero,hone⟩ := cutoff n
  let ψ := fun ξ : E n => χ ((2*R)⁻¹ • ξ)
  have h0 (ξ : E n) (h : ‖ξ‖ < 2*R) : ψ ξ = 0 := by
    apply hzero
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div,div_le_iff₀ (by positivity)]
    simpa using h.le
  have h1 (ξ : E n) (h : 4*R < ‖ξ‖) : ψ ξ = 1 := by
    apply hone
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
    linarith
  have hψ : SymbolCutoff ψ := by
    refine ⟨hχ.1.comp (show ContDiff ℝ ∞ (fun x : E n => (2*R)⁻¹ • x) by fun_prop),?_,4*R,h1⟩
    exact (continuous_norm.continuousAt.eventually (gt_mem_nhds
      (show ‖(0:E n)‖ < 2*R by simp [hr]))).mono h0
  let u : Sym n := fun z => φ (direction z)
  have uh : HomogeneousOn U 0 u := by
    intro x _ ξ _ r h
    simp [u,direction_ray (x,ξ) h]
  have us : ContDiffOn ℝ ∞ u (U ×ˢ {ξ | ξ ≠ 0}) := fun z hz =>
    (((Complex.ofRealCLM.contDiff.comp hφ).contDiffAt).comp z
      (direction_smooth hz.2)).contDiffWithinAt
  have wt (A : Set (V)) (hA : closure A ⊆ G) (g : (V) → ℝ)
      (hs : ContDiff ℝ ∞ g) (he : Function.support g = A) :
      Weight U G (fun z => g (direction z)) := by
    refine ⟨⟨?_,fun z hz => (((Complex.ofRealCLM.contDiff.comp hs).contDiffAt).comp z
      (direction_smooth hz.2)).contDiffWithinAt⟩,?_⟩
    · intro x _ ξ _ r h
      simp [direction_ray (x,ξ) h]
    intro z hz h
    have hd : direction z ∉ closure A := by
      intro hd
      have hp := norm_pos_iff.mpr hz
      have e := (hg.2 _ (hA hd)).2.2 _ hp
      simp only [direction, smul_smul, mul_inv_cancel₀ hp.ne', one_smul] at e
      exact h e
    filter_upwards [(direction_smooth hz).continuousAt.eventually
      (isClosed_closure.isOpen_compl.mem_nhds hd)] with w hw'
    have e : g (direction w) = 0 := by
      apply Function.notMem_support.mp
      rw [he]
      exact fun h => hw' (subset_closure h)
    simp [e]
  obtain ⟨B,hB,hTB,hBG⟩ := normal_exists_closure_subset isClosed_closure hg.1 hT
  obtain ⟨g,gs,_,ge,g1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hB isClosed_closure hTB
  refine ⟨_,cutoffSymbol hu uh us hψ,?_,?_,u,_,wt T hT φ hφ hφs,wt B hBG g gs ge,?_,?_⟩
  · intro z _ hz
    by_cases h : ‖z.2‖ < 2*R
    · filter_upwards [(continuous_snd.norm.continuousAt.eventually (gt_mem_nhds h))] with w hw'
      simp [h0 w.2 hw']
    have hp : 0 < ‖z.2‖ := by linarith
    have hd : direction z ∉ closure T := by
      intro hd
      have e := (hg.2 _ (hT hd)).2.2 _ hp
      simp only [direction, smul_smul, mul_inv_cancel₀ hp.ne', one_smul] at e
      exact hz ⟨e,show R < ‖z.2‖ by linarith⟩
    filter_upwards [(direction_smooth (norm_pos_iff.mp hp)).continuousAt.eventually
      (isClosed_closure.isOpen_compl.mem_nhds hd)] with w hw'
    have e : φ (direction w) = 0 := by
      apply Function.notMem_support.mp
      rw [hφs]
      exact fun h => hw' (subset_closure h)
    simp [u,e]
  · intro z hz t ht'
    have hp : 0 < t := by linarith
    have he : ‖t • z.2‖ = t := by rw [norm_smul,hn z hz,Real.norm_of_nonneg hp.le,mul_one]
    have hd : direction (z.1,t • z.2) ∈ W := by
      rw [direction_ray z hp]
      simpa [direction,hn z hz] using hsw hz
    have hnz : t • z.2 ≠ 0 := norm_pos_iff.mp (he.symm ▸ hp : 0 < ‖t • z.2‖)
    filter_upwards [(direction_smooth (z := (z.1,t • z.2)) hnz).continuousAt.eventually
      (hw.mem_nhds hd),continuous_snd.norm.continuousAt.eventually
        (lt_mem_nhds (show 4*R < ‖(z.1,t • z.2).2‖ by rw [he]; exact ht'))] with w hw' h
    simp [u,h1 w.2 h,(hφw _).mp (subset_closure hw')]

  · intro z hz
    have hd : direction z ∈ T := by
      rw [← hφs]
      exact fun e => hz (by simp [u,e])
    simp [(g1 _).mp (subset_closure hd)]
  · intro z hz
    simp [h1 _ hz]

private def Seed (U : Set (E n)) (m : ℝ) (a d : Mat n q q) :=
  NeZero q → ∃ G u v, OpenCone U G ∧ Weight U G u ∧ Weight U G v ∧
    (∀ z, u z ≠ 0 → v z = 1) ∧ (∀ p, Principal U m a p → ∀ z ∈ G, IsUnit (p z)) ∧
    ∃ R : ℝ, 0 < R ∧ ∀ z : V, R < ‖z.2‖ →
      d z = u z • Ring.inverse (a z) ∧ (z ∈ G → IsUnit (a z))

set_option maxHeartbeats 400000 in
private theorem localizedInverse (h : Patch U m a S) :
    ∃ d : Mat n q q, EntrywiseSym (IsSymbol U (-m)) d ∧ Seed U m a d ∧
      ∃ R : ℝ, ∀ z ∈ S, ∀ t : ℝ, R < t →
        ∀ᶠ w in 𝓝 (z.1,t • z.2), d w * a w = 1 ∧ a w * d w = 1 := by
  by_cases hq : q = 0
  · subst q
    exact ⟨0,fun i => Fin.elim0 i,fun h => False.elim (h.out rfl),0,fun _ _ _ _ =>
      Eventually.of_forall fun _ => ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩⟩
  let : NeZero q := ⟨hq⟩
  obtain ⟨hu,ha,hs,hn,G,hg,hsg,c,R,hc,hr,he⟩ := h
  obtain ⟨f,hf,hz,hf1,u,v,wu,wv,uv,fu⟩ := patchCut hu hs hn hg hsg hr
  let T := G ∩ {w : V | R < ‖w.2‖}
  have ht : IsOpen T := hg.1.inter (isOpen_lt continuous_const continuous_snd.norm)
  have el (w : V) (hw : w ∈ T) : c * rho w.2 ^ m ≤ least (a w) := by
    let : Nonempty {v : Vec q // ‖v‖ = 1} :=
      ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    exact le_ciInf fun v => he w hw.1 (le_of_lt hw.2) v.val v.property
  have inv (w : V) (hw : w ∈ T) : IsUnit (a w) ∧
      ∀ i j, ContDiffAt ℝ ∞ (fun y => Ring.inverse (a y) i j) w := by
    obtain ⟨_,_,k⟩ := inverseEstimates ha {w.1} (Set.singleton_subset_iff.mpr
      (hg.2 w hw.1).1) isCompact_singleton c hc 0 0
    have r := k w.1 rfl w.2 (el w hw)
    exact ⟨r.1,fun i j => (r.2 i j).1⟩
  refine ⟨fun w => f w • Ring.inverse (a w),?_,?_,4*R,?_⟩
  · intro i j
    change IsSymbol U (-m) (f * (fun w => Ring.inverse (a w) i j))
    refine localize (m := -m) (G := T) (g := fun w => Ring.inverse (a w) i j) hf ht hz
      (fun w hw => ((inv w hw).2 i j).contDiffWithinAt) ?_
    intro K hk hK α β
    obtain ⟨C,hC,k⟩ := inverseEstimates ha K hk hK c hc α β
    exact ⟨C,hC,fun x hx ξ h => ((k x hx ξ (el (x,ξ) h)).2 i j).2⟩
  · intro _
    refine ⟨G,u,v,hg,wu,wv,uv,?_,4*R,by positivity,?_⟩
    · intro p hp z hz
      apply (principalCriterion hp z (hg.2 z hz).1 (hg.2 z hz).2.1).mp
      exact ⟨G,hg.1,hz,hg.2,c,R,hc,hr,fun w hw h => by
        let : Nonempty {v : Vec q // ‖v‖ = 1} :=
          ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
        exact le_ciInf fun v => he w hw h v.val v.property⟩
    · intro z h
      exact ⟨by simp only [fu z h],fun hw => (inv z ⟨hw,show R < ‖z.2‖ by linarith⟩).1⟩
  intro z hz' t h
  have hp : 0 < t := by linarith
  have ht' : (z.1,t • z.2) ∈ T := by
    refine ⟨(hg.2 _ (hsg hz')).2.2 t hp,show R < ‖t • z.2‖ from ?_⟩
    rw [norm_smul,hn z hz',Real.norm_of_nonneg hp.le,mul_one]
    linarith
  filter_upwards [hf1 z hz' t h,ht.mem_nhds ht'] with w hw hw'
  rw [hw,Pi.one_apply,one_smul]
  exact ⟨Ring.inverse_mul_cancel _ (inv w hw').1,Ring.mul_inverse_cancel _ (inv w hw').1⟩

private lemma constant (hu : IsOpen U) (c : ℂ) :
    IsSymbol U 0 (fun _ => c) := by
  refine ⟨hu,contDiffOn_const,fun K _ _ α β => ⟨‖c‖,norm_nonneg _,fun x _ ξ => ?_⟩⟩
  unfold mixed
  rw [pc]
  split
  · next h =>
      have e := congrArg List.length h
      simp only [List.length_append,List.length_map,coord_len,List.length_nil,
        Nat.add_eq_zero_iff] at e
      simp [e.2]
  · have hp : 0 < rho ξ := by unfold rho; positivity
    rw [norm_zero]
    positivity

private lemma zeroSym (hu : IsOpen U) (m : ℝ) : IsSymbol U m (0 : Sym n) := by
  refine ⟨hu,contDiffOn_const,fun K _ _ α β => ⟨0,le_rfl,fun x _ ξ => ?_⟩⟩
  unfold mixed
  change ‖partials _ (fun _ => (0:ℂ)) _‖ ≤ _
  simp [pc]

private lemma sumSym {ι : Type} (hu : IsOpen U) (s : Finset ι) (f : ι → Sym n)
    (hf : ∀ i ∈ s, IsSymbol U m (f i)) :
    IsSymbol U m (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zeroSym hu m
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact plus (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

private lemma up {f : Sym n} (hf : IsSymbol U m f) (h : m ≤ l) : IsSymbol U l f := by
  refine ⟨hf.1,hf.2.1,fun K hk hc α β => ?_⟩
  obtain ⟨C,hC,b⟩ := hf.2.2 K hk hc α β
  exact ⟨C,hC,fun x hx ξ => (b x hx ξ).trans (raise h hC β ξ)⟩

private abbrev Order (U : Set (E n)) (m : ℝ) (a : Mat n q q) :=
  EntrywiseSym (IsSymbol U m) a

private lemma matMul (hu : IsOpen U) (ha : Order U m a) (hb : Order U l b) :
    Order U (m+l) (a*b) := by
  intro i j
  simp only [Pi.mul_apply,Matrix.mul_apply]
  exact sumSym hu _ (fun k z => a z i k * b z k j)
    fun k _ => (symbol_rules (ha i k)).2.1 (hb k j)

private lemma matNeg (hu : IsOpen U) (ha : Order U m a) : Order U m (-a) := by
  intro i j
  have h := (symbol_rules (constant hu (-1))).2.1 (ha i j)
  rw [zero_add] at h
  simpa [Pi.mul_def] using h

private lemma memIdx {α : MI n} {N : ℕ} : α ∈ indices n N ↔ degree α < N := by
  simp only [indices,Finset.mem_filter,Fintype.mem_piFinset,Finset.mem_range]
  exact ⟨And.right,fun h => ⟨fun i => lt_of_le_of_lt
    (Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) h,h⟩⟩

open private zeroWord from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02

private lemma first (a b : Mat n q q) : productSum a b 1 = a*b := by
  have ei : indices n 1 = {0} := by
    ext α
    rw [memIdx,Finset.mem_singleton]
    constructor
    · intro h
      ext i
      have e : α i ≤ degree α :=
        Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact Nat.eq_zero_of_le_zero (e.trans (Nat.le_of_lt_succ h))
    · rintro rfl
      simp [degree]
  have e (f : Sym n) : mixed 0 0 f = f := zeroWord _ _ (by simp [degree])
  ext z i j
  simp [productSum,expansion,ei,e,degree,Matrix.mul_apply]

private lemma tailOrder (hu : IsOpen U) (ha : Order U m a) (hb : Order U l b)
    {N M : ℕ} (h : N ≤ M) :
    Order U (m+l-N) (productSum a b M - productSum a b N) := by
  have hsub : indices n N ⊆ indices n M :=
    fun _ ht => memIdx.mpr (lt_of_lt_of_le (memIdx.mp ht) h)
  intro i j
  simp only [Pi.sub_apply,Matrix.sub_apply,productSum,expansion,
    ← Finset.sum_sub_distrib,← Finset.sum_sdiff_eq_sub hsub]
  apply sumSym hu _ (fun k z => ∑ α ∈ indices n M \ indices n N,
    mixed 0 α (fun w => a w i k) z * ((-Complex.I)^degree α *
      mixed α 0 (fun w => b w k j) z) / (∏ r, (Nat.factorial (α r) : ℂ)))
  intro k _
  apply sumSym hu _ (fun α z => mixed 0 α (fun w => a w i k) z *
    ((-Complex.I)^degree α * mixed α 0 (fun w => b w k j) z) /
      (∏ r, (Nat.factorial (α r) : ℂ)))
  intro α hα
  have le : N ≤ degree α := le_of_not_gt fun hh =>
    (Finset.mem_sdiff.mp hα).2 (memIdx.mpr hh)
  have p := (symbol_rules (ha i k)).1 0 α
  have t := (symbol_rules (constant hu ((-Complex.I)^degree α))).2.1
    ((symbol_rules (hb k j)).1 α 0)
  have r := (symbol_rules ((symbol_rules p).2.1 t)).2.1
    (constant hu (∏ r, (Nat.factorial (α r) : ℂ))⁻¹)
  simp only [div_eq_mul_inv]
  refine up r ?_
  have e : degree (0 : MI n) = 0 := by simp [degree]
  rw [e,Nat.cast_zero]
  linarith [show (N : ℝ) ≤ degree α by exact_mod_cast le]

private def op (left : Bool) (a b : Mat n q q) (N : ℕ) :=
  if left then productSum b a N else productSum a b N

private def correct (left : Bool) (d e : Mat n q q) :=
  if left then (-e)*d else d*(-e)

private lemma opTail (left : Bool) (hu : IsOpen U) (ha : Order U m a)
    (hb : Order U l b) {M N : ℕ} (h : N ≤ M) :
    Order U (m+l-N) (op left a b M - op left a b N) := by
  cases left
  · exact tailOrder hu ha hb h
  · rw [add_comm m l]
    exact tailOrder hu hb ha h

private lemma mixPlus {f g : Sym n} (hf : IsSymbol U m f) (hg : IsSymbol U l g)
    {z : V} (hz : z.1 ∈ U) (α β : MI n) :
    mixed α β (fun w => f w + g w) z = mixed α β f z + mixed α β g z :=
  padd (hf.1.prod isOpen_univ) hf.2.1 hg.2.1 _ (show z ∈ U ×ˢ Set.univ from ⟨hz,trivial⟩)

private lemma opAdd (left : Bool) {c : Mat n q q} (hb : Order U m b)
    (hc : Order U l c) (a : Mat n q q) (N : ℕ) {z : V} (hz : z.1 ∈ U) :
    op left a (b+c) N z = op left a b N z + op left a c N z := by
  ext i j
  cases left
  · simp only [op,Bool.false_eq_true,ite_false,productSum,Matrix.add_apply,Pi.add_apply,
      expansion,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun α _ => ?_
    rw [mixPlus (hb k j) (hc k j) hz,mul_add,mul_add,add_div]
  · simp only [op,ite_true,productSum,Matrix.add_apply,Pi.add_apply,expansion,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun α _ => ?_
    rw [mixPlus (hb i k) (hc i k) hz,add_mul,add_div]

private lemma opZero (left : Bool) (a b : Mat n q q) : op left a b 0 = 0 := by
  have e : indices n 0 = ∅ := by ext; simp [memIdx]
  ext z i j
  cases left <;> simp [op,productSum,expansion,e]

/-- At stage N the second component represents the product error through degree N
on the patch. Adding the correction cancels this error. The next error consists
of the new degree N+1 terms on the old sum and the positive degrees on the
correction. Both parts have global order at most -(N+1). -/
private def step (left : Bool) (a d : Mat n q q) (N : ℕ)
    (s : Mat n q q × Mat n q q) : Mat n q q × Mat n q q :=
  let c := correct left d s.2
  (s.1+c, (op left a s.1 (N+2) - op left a s.1 (N+1)) +
    (op left a c (N+2) - op left a c 1))

private def recPair (left : Bool) (a d : Mat n q q) : ℕ → Mat n q q × Mat n q q :=
  Nat.rec (0,-1) (step left a d)

private lemma corrOrder (left : Bool) (hu : IsOpen U) {d e : Mat n q q}
    (hd : Order U (-m) d) {N : ℕ} (he : Order U (-(N:ℝ)) e) :
    Order U (-m-N) (correct left d e) := by
  rw [sub_eq_add_neg]
  cases left
  · exact matMul hu hd (matNeg hu he)
  · rw [add_comm]
    exact matMul hu (matNeg hu he) hd

private lemma corrCancel (left : Bool) (a d e : Mat n q q) {w : V}
    (h : d w * a w = 1 ∧ a w * d w = 1) :
    op left a (correct left d e) 1 w = -e w := by
  cases left <;> simp [op,correct,first,mul_assoc,h.1]
  rw [← mul_assoc,h.2,one_mul]

variable {d : Mat n q q}

private lemma pairOrder (left : Bool) (hu : IsOpen U) (ha : Order U m a)
    (hd : Order U (-m) d) (N : ℕ) :
    Order U (-m) (recPair left a d N).1 ∧
    Order U (-(N:ℝ)) (recPair left a d N).2 := by
  induction N with
  | zero =>
    rw [Nat.cast_zero,neg_zero]
    exact ⟨fun _ _ => zeroSym hu _,fun i j => constant hu ((-1 : Sq q) i j)⟩
  | succ N ih =>
    have hc := corrOrder left hu hd ih.2
    have h₁ := opTail left hu ha ih.1 (show N+1 ≤ N+2 by omega)
    have h₂ := opTail left hu ha hc (show 1 ≤ N+2 by omega)
    rw [add_neg_cancel,zero_sub] at h₁
    rw [show m+(-m-N)-(↑(1:ℕ):ℝ) = -(↑(N+1:ℕ):ℝ) by push_cast; ring] at h₂
    exact ⟨fun i j => plus (ih.1 i j) (up (hc i j) (by linarith [Nat.cast_nonneg (α := ℝ) N])),
      fun i j => plus (h₁ i j) (h₂ i j)⟩

private lemma pairIdentity (left : Bool) (hu : IsOpen U) (ha : Order U m a)
    (hd : Order U (-m) d) {w : V} (hw : w.1 ∈ U)
    (h : d w * a w = 1 ∧ a w * d w = 1) (N : ℕ) :
    op left a (recPair left a d N).1 (N+1) w - 1 = (recPair left a d N).2 w := by
  induction N with
  | zero => cases left <;> simp [recPair,op,first]
  | succ N ih =>
    let s := recPair left a d N
    let c := correct left d s.2
    obtain ⟨hb,he⟩ := pairOrder left hu ha hd N
    have hc := corrOrder left hu hd he
    change op left a (s.1+c) (N+2) w - 1 =
      (op left a s.1 (N+2) w - op left a s.1 (N+1) w) +
      (op left a c (N+2) w - op left a c 1 w)
    change op left a s.1 (N+1) w - 1 = s.2 w at ih
    rw [opAdd left hb hc a _ hw,corrCancel left a d s.2 h,← ih]
    abel

private lemma sumPair (left : Bool) (a d : Mat n q q) (N : ℕ) :
    ∑ j ∈ Finset.range N, correct left d (recPair left a d j).2 =
      (recPair left a d N).1 := by
  induction N with
  | zero => exact Finset.sum_empty
  | succ N ih => rw [Finset.sum_range_succ,ih]; rfl

private def Approx (left : Bool) (U : Set (E n)) (m : ℝ) (a d b : Mat n q q) :=
  Order U (-m) b ∧ ∀ N : ℕ, 0 < N →
    Order U (-m-N) (b - (recPair left a d N).1)

private lemma sumApprox (left : Bool) (hu : IsOpen U) (ha : Order U m a)
    (hd : Order U (-m) d) : ∃ b, Approx left U m a d b := by
  let c := fun j => correct left d (recPair left a d j).2
  have hc (j : ℕ) : Order U (-m-j) (c j) :=
    corrOrder left hu hd (pairOrder left hu ha hd j).2
  choose f hf he _ using fun i k => C01_03.asymptoticSummation
    (a := fun j z => c j z i k) (fun j => hc j i k)
  let b : Mat n q q := fun z i k => f i k z
  refine ⟨fun z i k => f i k z, hf,fun N hN i k => ?_⟩
  rw [← sumPair]
  have eq : (fun z => (b - (∑ j ∈ Finset.range N, c j)) z i k) =
      f i k - ∑ j ∈ Finset.range N, (fun z => c j z i k) := by
    funext z
    rw [Pi.sub_apply,Matrix.sub_apply,Pi.sub_apply,Finset.sum_apply,Matrix.sum_apply,Finset.sum_apply]
  apply (congrArg (IsSymbol U (-m-N)) eq).mpr
  exact he i k N hN

private lemma approxError (left : Bool) (hu : IsOpen U) (ha : Order U m a)
    (hd : Order U (-m) d) (hb : Approx left U m a d b) (N : ℕ) (hN : 0 < N) :
    ∃ e, Order U (-(N:ℝ)) e ∧ ∀ w : V, w.1 ∈ U →
      d w * a w = 1 ∧ a w * d w = 1 → op left a b N w - 1 = e w := by
  let s := recPair left a d N
  let r := b - s.1
  have hr : Order U (-m-N) r := hb.2 N hN
  obtain ⟨hp,he⟩ := pairOrder left hu ha hd N
  have h₁ := opTail left hu ha hr (Nat.zero_le N)
  rw [opZero,sub_zero,Nat.cast_zero,sub_zero,show m+(-m-N) = -(N:ℝ) by ring] at h₁
  have h₂ := opTail left hu ha hp (Nat.le_succ N)
  rw [add_neg_cancel,zero_sub] at h₂
  refine ⟨op left a r N + (-(op left a s.1 (N+1) - op left a s.1 N) + s.2),
    fun i j => plus (h₁ i j) (plus (matNeg hu h₂ i j) (he i j)),?_⟩
  intro w hw h
  have eq := opAdd left hr hp a N hw
  have hsum : r + (recPair left a d N).1 = b := sub_add_cancel _ _
  rw [hsum] at eq
  have hh : op left a s.1 (N+1) w - 1 = s.2 w := pairIdentity left hu ha hd hw h N
  simp only [Pi.add_apply,Pi.neg_apply,Pi.sub_apply,← hh,eq]
  unfold s
  abel

open private rayLimit along dil from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatrixEstimates
open scoped Matrix.Norms.L2Operator

private lemma limitMatrix {p : Mat n q q} (h : Principal U m a p)
    {z : V} (hx : z.1 ∈ U) (hz : z.2 ≠ 0) :
    ∀ i j, Tendsto (fun r : ℝ => (r ^ m)⁻¹ • a (z.1,r • z.2) i j) atTop (𝓝 (p z i j)) := by
  intro i j
  have ht : Tendsto (fun r : ℝ => (z,r)) atTop (along z) :=
    (tendsto_const_nhds (x := z)).prodMk (tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop)
  have H := (rayLimit (z := z) (f := fun w => a w i j) (g := fun w => p w i j) (h i j) hx hz).comp ht
  simp only [Function.comp_def,dil] at H
  exact H

private lemma limitError {e : Mat n q q} (he : Order U (-1) e)
    {z : V} (hx : z.1 ∈ U) (hz : z.2 ≠ 0) :
    ∀ i j, Tendsto (fun r : ℝ => e (z.1,r • z.2) i j) atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => rho (r • z.2)) atTop atTop := by
    have h : Tendsto (fun r : ℝ => r * ‖z.2‖) atTop atTop :=
      tendsto_id.atTop_mul_const (norm_pos_iff.mpr hz)
    apply tendsto_atTop_mono' _ _ h
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    apply le_trans _ (show ‖r • z.2‖ ≤ rho (r • z.2) from
      Real.le_sqrt_of_sq_le (by linarith))
    rw [norm_smul,Real.norm_of_nonneg hr.le]
  intro i j
  obtain ⟨C,_,k⟩ := (he i j).2.2 {z.1} (Set.singleton_subset_iff.mpr hx)
    isCompact_singleton 0 0
  have hC := (tendsto_const_nhds (x := C)).mul ht.inv_tendsto_atTop
  rw [mul_zero] at hC
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ hC
  intro r
  have h := k z.1 rfl (r • z.2)
  rw [zeroWord _ _ (by simp [degree])] at h
  simpa [Real.rpow_neg_one] using h
theorem principalProduct {p d : Mat n q q} (ha : Principal U m a p)
    (hb : Principal U (-m) b d) (he : ProductEstimate U S a b)
    {z : V} (hs : z ∈ S) (hx : z.1 ∈ U) (hz : z.2 ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    p (z.1,t • z.2) * d (z.1,t • z.2) = 1 := by
  let w := (z.1,t • z.2)
  have hw : w.2 ≠ 0 := smul_ne_zero ht.ne' hz
  obtain ⟨e,he',R,hR⟩ := he 1 le_rfl
  rw [Nat.cast_one] at he'
  ext i j
  rw [Matrix.mul_apply]
  have h := (tendsto_finsetSum Finset.univ (fun k _ =>
    (limitMatrix (z := w) ha hx hw i k).mul (limitMatrix (z := w) hb hx hw k j))).sub
    (limitError (z := w) he' hx hw i j)
  rw [sub_zero] at h
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (R/t)] with r hr hrt
  have eq := (hR z hs (r*t) ((div_lt_iff₀ ht).mp hrt)).eq_of_nhds
  rw [first,Pi.sub_apply,Pi.mul_apply,Pi.one_apply,mul_smul] at eq
  dsimp only [w]
  have eq' := congrArg (fun A : Sq q => A i j) eq
  simp only [Matrix.sub_apply, Matrix.mul_apply] at eq'
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,Real.rpow_neg hr.le,inv_inv,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hr m).ne',one_smul]
  rw [mul_smul, ← eq',sub_sub_cancel]

private theorem inverseOfClassical (h : Patch U m a S) (hb : Order U (-m) b)
    (he : ProductEstimate U S a b ∨ ProductEstimate U S b a)
    (hc : ∀ p, Principal U m a p → EntrywiseSym (ClassicalSymbol U (-m)) b) :
    InverseSymbol U m S a b := by
  refine ⟨hb,fun p hp => ?_⟩
  choose χ f hf using hc p hp
  let d : Mat n q q := fun z i j => f i j 0 z
  have hd : Principal U (-m) b d :=
    fun i j => ⟨_,_,hf i j,fun _ _ _ _ => rfl⟩
  refine ⟨d,hd,fun z hz t ht => ?_⟩
  obtain ⟨_,_,_,_,G,hg,hsg,_⟩ := h
  obtain ⟨hx,hn,_⟩ := hg.2 z (hsg hz)
  rcases he with he | he
  · have e := principalProduct hp hd he hz hx hn ht
    exact ⟨mul_eq_one_comm.mp e,e⟩
  · have hp' : Principal U (- -m) a p := by rwa [neg_neg]
    have e := principalProduct hd hp' he hz hx hn ht
    exact ⟨e,mul_eq_one_comm.mp e⟩

section Jets
open private pointBound from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01
open private mixedHom from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_03
open private ps from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SummationTail

private def χ (n : ℕ) := (cutoff n).choose
private lemma χgood (n : ℕ) : SymbolCutoff (χ n) := (cutoff n).choose_spec.1
private def cut (p : Sym n) : Sym n := fun z => χ n z.2 * p z
/-- A classical expansion to finite depth with the same radial cutoff at each
degree. At depth zero only the symbol estimate remains. -/
private def J (U : Set (E n)) : ℕ → ℝ → Sym n → Prop
  | 0, m, f => IsSymbol U m f
  | N+1, m, f => IsSymbol U m f ∧ ∃ p, Hom U m p ∧ J U N (m-1) (f - cut p)

variable {N : ℕ} {f g p : Sym n}
private lemma J.sym (h : J U N m f) : IsSymbol U m f := by
  cases N with
  | zero => exact h
  | succ N => exact h.1

private lemma J.add (h : J U N m f) (k : J U N m g) : J U N m (f+g) := by
  induction N generalizing m f g with
  | zero => exact plus h k
  | succ N ih =>
    obtain ⟨hf,p,hp,r⟩ := h
    obtain ⟨hg,q,hq,s⟩ := k
    refine ⟨plus hf hg,p+q,⟨?_,hp.2.add hq.2⟩,?_⟩
    · intro x hx ξ hξ t ht
      simp only [Pi.add_apply,hp.1 x hx ξ hξ t ht,hq.1 x hx ξ hξ t ht,smul_add]
    · rw [show cut (p+q) = cut p + cut q by ext; simp [cut,mul_add],
        show f + g - (cut p + cut q) = f - cut p + (g - cut q) by abel]
      exact ih r s

private lemma J.neg (h : J U N m f) : J U N m (-f) := by
  have negS {s : ℝ} {u : Sym n} (hu : IsSymbol U s u) : IsSymbol U s (-u) := by
    have t := (symbol_rules (constant hu.1 (-1))).2.1 hu
    rw [zero_add] at t
    simpa [Pi.mul_def,Pi.neg_def] using t
  induction N generalizing m f with
  | zero => exact negS h
  | succ N ih =>
    obtain ⟨hf,p,hp,r⟩ := h
    refine ⟨negS hf,-p,⟨?_,hp.2.neg⟩,?_⟩
    · intro x hx ξ hξ t ht
      simp [hp.1 x hx ξ hξ t ht]
    · rw [show cut (-p) = -cut p by ext; simp [cut],
        show -f - -cut p = -(f-cut p) by abel]
      exact ih r

private lemma J.sub (h : J U N m f) (k : J U N m g) : J U N m (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

private lemma homZero (U : Set (E n)) (m : ℝ) : Hom U m 0 :=
  ⟨by intro x hx ξ hξ r hr; simp,contDiffOn_const⟩

private lemma J.low (h : IsSymbol U (m-N) f) : J U N m f := by
  induction N generalizing m with
  | zero => simpa [J] using h
  | succ N ih =>
    refine ⟨up h (by apply sub_le_self; positivity),0,homZero U m,?_⟩
    rw [show cut (0 : Sym n) = 0 by ext; simp [cut],sub_zero]
    exact ih (by rw [show m - 1 - N = m - (↑(N+1:ℕ):ℝ) by push_cast; ring]; exact h)

private lemma J.short (h : J U (N+1) m f) : J U N m f := by
  induction N generalizing m f with
  | zero => exact h.sym
  | succ N ih =>
    obtain ⟨hf,p,hp,r⟩ := h
    exact ⟨hf,p,hp,ih r⟩

private lemma J.shift (h : J U N m f) : J U N (m+1) f := by
  cases N with
  | zero => exact up h (by linarith)
  | succ N =>
    refine ⟨up h.sym (by linarith),0,homZero U _,?_⟩
    rw [show cut (0 : Sym n) = 0 by ext; simp [cut],sub_zero,add_sub_cancel_right]
    exact h.short

private lemma J.raiseNat (h : J U N m f) (k : ℕ) : J U N (m+k) f := by
  induction k with
  | zero => simpa
  | succ k ih => rw [Nat.cast_succ,← add_assoc]; exact ih.shift

private lemma homCut (hu : IsOpen U) (h : Hom U m p) (N : ℕ) : J U N m (cut p) := by
  cases N with
  | zero => exact cutoffSymbol hu h.1 h.2 (χgood n)
  | succ N =>
    refine ⟨cutoffSymbol hu h.1 h.2 (χgood n),p,h,?_⟩
    rw [sub_self]
    exact J.low (zeroSym hu _)

open private transfer from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01

private lemma J.high (h : J U N m f) (hg : ContDiffOn ℝ ∞ g (U ×ˢ Set.univ))
    (R : ℝ) (e : ∀ z : V, z.1 ∈ U → R < ‖z.2‖ → g z = f z) : J U N m g := by
  classical
  have hu := h.sym.1
  let b : Sym n := fun z => if z.1 ∈ U then 0 else (g-f) z
  have hb : IsSymbol U (m-N) (g-f) := by
    refine transfer (b := b) hu (hg.sub h.sym.2.1) ?_ R ?_
    · intro K hk hK α β
      refine ⟨0,le_rfl,fun x hx ξ => ?_⟩
      have eq : b =ᶠ[𝓝 (x,ξ)] 0 := by
        filter_upwards [continuousAt_fst.eventually (hu.mem_nhds (hk hx))] with w hw
        exact ite_eq_left hw
      unfold mixed
      rw [(peq eq _).eq_of_nhds]
      change ‖partials _ (fun _ => (0:ℂ)) _‖ ≤ _
      simp [pc]
    · intro z hz
      by_cases hx : z.1 ∈ U
      · simp [b,hx,e z hx hz]
      · simp [b,hx]
  simpa only [sub_add_cancel] using (J.low (N := N) (m := m) hb).add h

private lemma J.mul (h : J U N m f) (k : J U N l g) : J U N (m+l) (f*g) := by
  induction N generalizing m l f g with
  | zero => exact (symbol_rules h).2.1 k
  | succ N ih =>
    obtain ⟨hf,p,hp,r⟩ := h
    obtain ⟨hg,q,hq,s⟩ := k
    have hpq : Hom U (m+l) (p*q) := by
      refine ⟨?_,hp.2.mul hq.2⟩
      intro x hx ξ hξ t ht
      rw [Pi.mul_apply,hp.1 x hx ξ hξ t ht,hq.1 x hx ξ hξ t ht,Pi.mul_apply,
        smul_mul_assoc,mul_smul_comm,smul_smul,Real.rpow_add ht]
    have kg : J U N l g := J.short (N := N) ⟨hg,q,hq,s⟩
    have v := (ih r kg)
    have u := ih (homCut hf.1 hp N) s
    rw [show m-1+l = m+l-1 by ring] at v
    rw [show m+(l-1) = m+l-1 by ring] at u
    have sm := ((symbol_rules hf).2.1 hg).2.1
    refine ⟨(symbol_rules hf).2.1 hg,p*q,hpq,?_⟩
    obtain ⟨R,hR⟩ := (χgood n).2.2
    apply (v.add u).high (sm.sub (homCut hf.1 hpq 0).sym.2.1) R
    intro z _ hz
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply,cut,hR _ hz]
    ring

private lemma J.mix (h : J U N m f) (α β : MI n) :
    J U N (m-degree β) (mixed α β f) := by
  induction N generalizing m f with
  | zero => exact (symbol_rules h).1 α β
  | succ N ih =>
    obtain ⟨hf,p,hp,r⟩ := h
    have hh : Hom U (m-degree β) (mixed α β p) :=
      ⟨mixedHom hf.1 hp.1 hp.2 α β,ps (hf.1.prod isOpen_ne) hp.2 _⟩
    have sm := (symbol_rules hf).1 α β
    refine ⟨sm,_,hh,?_⟩
    have u := ih r
    rw [show m-1-degree β = m-degree β-1 by ring] at u
    obtain ⟨R,hR⟩ := (χgood n).2.2
    apply u.high (sm.2.1.sub (homCut hf.1 hh 0).sym.2.1) R
    intro z hx hz
    have eq : cut p =ᶠ[𝓝 z] p := by
      filter_upwards [continuousAt_snd.norm.eventually (lt_mem_nhds hz)] with w hw
      simp [cut,hR _ hw]
    have e := mixPlus r.sym (homCut hf.1 hp 0).sym (z := z) hx α β
    change mixed α β (f - cut p + cut p) z = _ at e
    rw [sub_add_cancel] at e
    rw [e]
    have t : mixed α β (cut p) z = mixed α β p z := (peq eq _).eq_of_nhds
    rw [t]
    simp [cut,hR _ hz]

private lemma remNext (f : Sym n) (p : ℕ → Sym n) (j : ℕ) :
    remainderSym f (χ n) p (j+1) = remainderSym f (χ n) p j - cut (p j) := by
  funext z
  simp [remainderSym,cut,Finset.sum_range_succ,sub_sub]

private lemma fromClassical {b : ℕ → Sym n} (h : ClassicalExpansion U m f (χ n) b)
    (N j : ℕ) : J U N (m-j) (remainderSym f (χ n) b j) := by
  have hs (k : ℕ) : IsSymbol U (m-k) (remainderSym f (χ n) b k) := by
    cases k with
    | zero => rw [show remainderSym f (χ n) b 0 = f by funext z; simp [remainderSym],Nat.cast_zero,sub_zero]; exact h.1
    | succ k => exact h.2.2.2 _ (Nat.succ_pos _)
  induction N generalizing j with
  | zero => exact hs j
  | succ N ih =>
    refine ⟨hs j,b j,h.2.2.1 j,?_⟩
    rw [← remNext,show m-j-1 = m-(↑(j+1:ℕ):ℝ) by push_cast; ring]
    exact ih _

private def AllJ (U : Set (E n)) (m : ℝ) (f : Sym n) := ∀ N, J U N m f

/-- A single leading coefficient works at every depth by uniqueness on rays. -/
private lemma headJ (h : AllJ U m f) :
    ∃ p, Hom U m p ∧ AllJ U (m-1) (f-cut p) := by
  obtain ⟨hf,p,hp,r⟩ := h 1
  refine ⟨p,hp,fun N => ?_⟩
  obtain ⟨_,q,hq,s⟩ := h (N+1)
  have hom : HomogeneousOn U m (p-q) := by
    intro x hx ξ hξ t ht
    simp only [Pi.sub_apply,hp.1 x hx ξ hξ t ht,hq.1 x hx ξ hξ t ht,smul_sub]
  obtain ⟨R,hR⟩ := (χgood n).2.2
  have eq : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → (p-q) (x,ξ) = 0 := by
    apply C01_01.homogeneous_vanishes hom
    intro x hx
    obtain ⟨C,hC⟩ := pointBound (s.sym) hx
    obtain ⟨D,hD⟩ := pointBound r.sym hx
    refine ⟨C+D,R,fun ξ hξ => ?_⟩
    have e : (p-q) (x,ξ) = (f-cut q) (x,ξ) - (f-cut p) (x,ξ) := by
      simp [cut,hR ξ hξ]
    rw [e,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hC _) (hD _))
  apply s.high r.sym.2.1 0
  intro z hz ht
  have ep : p z = q z := sub_eq_zero.mp (eq z.1 hz z.2 (norm_pos_iff.mp ht))
  simp [cut,ep]

private lemma toClassical (h : AllJ U m f) : ClassicalSymbol U m f := by
  let F (j : ℕ) := {g : Sym n // AllJ U (m-j) g}
  let p (j : ℕ) (g : F j) := (headJ g.property).choose
  let r : ∀ j, F j := Nat.rec (motive := F) ⟨f,by simpa using h⟩
    (fun j g => ⟨g.val-cut (p j g),by
      rw [Nat.cast_succ,← sub_sub]
      exact (headJ g.property).choose_spec.2⟩)
  let b := fun j => p j (r j)
  refine ⟨χ n,b,(h 0).sym,χgood n,fun j =>
    (headJ (r j).property).choose_spec.1,fun j hj => ?_⟩
  clear hj
  have eq : remainderSym f (χ n) b j = (r j).val := by
    induction j with
    | zero => funext z; simp [remainderSym,r]
    | succ j ih => rw [remNext,ih]
  rw [eq]
  exact ((r j).property 0).sym

private lemma zeroJ (hu : IsOpen U) (m : ℝ) : J U N m 0 := J.low (zeroSym hu _)

private lemma constJ (hu : IsOpen U) (c : ℂ) : J U N 0 (fun _ => c) := by
  have h : Hom U 0 (fun _ => c) :=
    ⟨by intro x hx ξ hξ t ht; simp,contDiffOn_const⟩
  obtain ⟨R,hR⟩ := (χgood n).2.2
  apply (homCut hu h N).high contDiffOn_const R
  intro z _ hz
  simp [cut,hR _ hz]

private lemma sumJ {ι : Type} (hu : IsOpen U) (s : Finset ι) (f : ι → Sym n)
    (hf : ∀ i ∈ s, J U N m (f i)) :
    J U N m (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zeroJ hu m
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact J.add (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

private abbrev MJ (U : Set (E n)) (L : ℕ) (m : ℝ) (a : Mat n q q) :=
  EntrywiseSym (J U L m) a

variable {L : ℕ}
private lemma mulJ (hu : IsOpen U) (ha : MJ U L m a) (hb : MJ U L l b) :
    MJ U L (m+l) (a*b) := by
  intro i j
  simp only [Pi.mul_apply,Matrix.mul_apply]
  exact sumJ hu _ (fun k z => a z i k * b z k j)
    fun k _ => (ha i k).mul (hb k j)

private lemma tailJ (hu : IsOpen U) (ha : MJ U L m a) (hb : MJ U L l b)
    {N M : ℕ} (h : N ≤ M) :
    MJ U L (m+l-N) (productSum a b M - productSum a b N) := by
  have hsub : indices n N ⊆ indices n M :=
    fun _ ht => memIdx.mpr (lt_of_lt_of_le (memIdx.mp ht) h)
  intro i j
  simp only [Pi.sub_apply,Matrix.sub_apply,productSum,expansion,
    ← Finset.sum_sub_distrib,← Finset.sum_sdiff_eq_sub hsub]
  apply sumJ hu _ (fun k z => ∑ α ∈ indices n M \ indices n N,
    mixed 0 α (fun w => a w i k) z * ((-Complex.I)^degree α *
      mixed α 0 (fun w => b w k j) z) / (∏ r, (Nat.factorial (α r) : ℂ)))
  intro k _
  apply sumJ hu _ (fun α z => mixed 0 α (fun w => a w i k) z *
    ((-Complex.I)^degree α * mixed α 0 (fun w => b w k j) z) /
      (∏ r, (Nat.factorial (α r) : ℂ)))
  intro α hα
  have le : N ≤ degree α := le_of_not_gt fun hh =>
    (Finset.mem_sdiff.mp hα).2 (memIdx.mpr hh)
  have r := (((ha i k).mix 0 α).mul ((constJ hu ((-Complex.I)^degree α)).mul
    ((hb k j).mix α 0))).mul (constJ hu (∏ r, (Nat.factorial (α r) : ℂ))⁻¹)
  simp only [div_eq_mul_inv]
  have v := r.raiseNat (degree α - N)
  rw [show m - degree α + (0 + (l - degree (0 : MI n))) + 0 +
      (↑(degree α - N : ℕ) : ℝ) = m+l-N by
        rw [Nat.cast_sub le,show degree (0 : MI n) = 0 by simp [degree],Nat.cast_zero]
        ring] at v
  exact v

private lemma opTailJ (left : Bool) (hu : IsOpen U) (ha : MJ U L m a)
    (hb : MJ U L l b) {M N : ℕ} (h : N ≤ M) :
    MJ U L (m+l-N) (op left a b M - op left a b N) := by
  cases left
  · exact tailJ hu ha hb h
  · rw [add_comm m l]
    exact tailJ hu hb ha h

private lemma corrJ (left : Bool) (hu : IsOpen U) {d e : Mat n q q}
    (hd : MJ U L (-m) d) {N : ℕ} (he : MJ U L (-(N:ℝ)) e) :
    MJ U L (-m-N) (correct left d e) := by
  rw [sub_eq_add_neg]
  cases left
  · exact mulJ hu hd (show MJ U L _ (-e) from fun i j => (he i j).neg)
  · rw [add_comm]
    exact mulJ hu (show MJ U L _ (-e) from fun i j => (he i j).neg) hd

private lemma pairJ (left : Bool) (hu : IsOpen U) (ha : MJ U L m a)
    (hd : MJ U L (-m) d) (N : ℕ) :
    MJ U L (-m) (recPair left a d N).1 ∧
    MJ U L (-(N:ℝ)) (recPair left a d N).2 := by
  induction N with
  | zero =>
    rw [Nat.cast_zero,neg_zero]
    exact ⟨fun _ _ => zeroJ hu _,fun i j => constJ hu ((-1 : Sq q) i j)⟩
  | succ N ih =>
    have hc := corrJ left hu hd ih.2
    have h₁ := opTailJ left hu ha ih.1 (show N+1 ≤ N+2 by omega)
    have h₂ := opTailJ left hu ha hc (show 1 ≤ N+2 by omega)
    rw [add_neg_cancel,zero_sub] at h₁
    rw [show m+(-m-N)-(↑(1:ℕ):ℝ) = -(↑(N+1:ℕ):ℝ) by push_cast; ring] at h₂
    exact ⟨fun i j => J.add (ih.1 i j) (by have w := (hc i j).raiseNat N; rw [sub_add_cancel] at w; exact w),
      fun i j => J.add (h₁ i j) (h₂ i j)⟩

private lemma approxClassical (left : Bool) (hu : IsOpen U)
    (ha : ∀ L, MJ U L m a) (hd : ∀ L, MJ U L (-m) d) (hb : Approx left U m a d b) :
    EntrywiseSym (ClassicalSymbol U (-m)) b := by
  intro i j
  apply toClassical
  intro N
  cases N with
  | zero => exact hb.1 i j
  | succ N =>
    have t := J.low (m := -m) (N := N+1) (hb.2 (N+1) (Nat.succ_pos N) i j)
    have v := t.add ((pairJ left hu (ha _) (hd _) (N+1)).1 i j)
    convert v using 1
    funext z
    simp

open private entry assemble from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatrixEstimates

private def weighted (u : Sym n) (p : Mat n q q) : Mat n q q :=
  fun z => u z • Ring.inverse (p z)

private lemma weightHom [NeZero q] (hu : IsOpen U) (hg : OpenCone U G)
    {u : Sym n} (wu : Weight U G u) {p : Mat n q q}
    (hp : EntrywiseSym (Hom U m) p) (hi : ∀ z ∈ G, IsUnit (p z)) :
    EntrywiseSym (Hom U (-m)) (weighted u p) := by
  intro i j
  have T : IsOpen (U ×ˢ {ξ : E n | ξ ≠ 0}) := hu.prod isOpen_ne
  refine ⟨?_,?_⟩
  · intro x hx ξ hξ r hr
    have eu := wu.1.1 x hx ξ hξ r hr
    rw [Real.rpow_zero,one_smul] at eu
    by_cases h : (x,ξ) ∈ G
    · have ep : p (x,r • ξ) = (r ^ m : ℝ) • p (x,ξ) := by
        ext k l
        exact (hp k l).1 x hx ξ hξ r hr
      have eq : Ring.inverse (p (x,r • ξ)) =
          (r ^ (-m) : ℝ) • Ring.inverse (p (x,ξ)) := by
        have ha := hi _ ((hg.2 _ h).2.2 r hr)
        have eb : ((r ^ (-m) : ℝ) • Ring.inverse (p (x,ξ))) * p (x,r • ξ) = 1 := by
          rw [ep,smul_mul_assoc,mul_smul_comm,smul_smul,Real.rpow_neg hr.le,
            inv_mul_cancel₀ (Real.rpow_pos_of_pos hr m).ne',one_smul,
            Ring.inverse_mul_cancel _ (hi _ h)]
        calc
          _ = (((r ^ (-m) : ℝ) • Ring.inverse (p (x,ξ))) * p (x,r • ξ)) *
              Ring.inverse (p (x,r • ξ)) := by rw [eb,one_mul]
          _ = _ := by rw [mul_assoc,Ring.mul_inverse_cancel _ ha,mul_one]
      dsimp only [weighted]
      rw [eu,eq,smul_comm (u (x,ξ))]
      rfl
    · have e := (wu.2 (x,ξ) hξ h).eq_of_nhds
      simp [weighted,eu,e]
  · intro z hz
    by_cases h : z ∈ G
    · have sm : ContDiffAt ℝ ∞ p z :=
        (assemble q).contDiff.contDiffAt.comp z (f := fun w i j => p w i j)
          (contDiffAt_pi.mpr fun k => contDiffAt_pi.mpr fun l =>
            (hp k l).2.contDiffAt (T.mem_nhds hz))
      have si : ContDiffAt ℝ ∞ (fun w => Ring.inverse (p w) i j) z :=
        (entry i j).contDiff.contDiffAt.comp z
          ((contDiffAt_ringInverse ℝ (hi z h).unit).comp z sm)
      exact (wu.1.2 z hz).mul si.contDiffWithinAt
    · have e : (fun w => weighted u p w i j) =ᶠ[𝓝 z] fun _ => (0:ℂ) := by
        filter_upwards [wu.2 z hz.2 h] with w hw
        simp [weighted,hw]
      exact (contDiffAt_const.congr_of_eventuallyEq e).contDiffWithinAt

private def cutMat (p : Mat n q q) : Mat n q q := fun z => χ n z.2 • p z

private lemma geometric (A P : Sq q) (hA : IsUnit A) (hP : IsUnit P) (u : ℂ) :
    u • Ring.inverse A - u • Ring.inverse P =
      -((u • Ring.inverse A) * (A - P) * Ring.inverse P) := by
  rw [mul_sub,sub_mul,smul_mul_assoc, Ring.inverse_mul_cancel _ hA,
    smul_mul_assoc,one_mul,mul_assoc,Ring.mul_inverse_cancel _ hP,mul_one,neg_sub]

/-- Iterate the inverse identity one order at a time. The outer angular weight
v is one wherever u is nonzero, so the geometric correction only uses the
principal inverse inside the elliptic cone. -/
private lemma seedJ (hu : IsOpen U) (hd : Order U (-m) d) (hs : Seed U m a d)
    {p : Mat n q q} (hp : Principal U m a p) (hh : EntrywiseSym (Hom U m) p)
    (hr : ∀ L, MJ U L (m-1) (a-cutMat p)) :
    ∀ L, MJ U L (-m) d := by
  by_cases hq : q = 0
  · subst q
    exact fun _ i => Fin.elim0 i
  let : NeZero q := ⟨hq⟩
  obtain ⟨G,u,v,hg,wu,wv,uv,hi,R,hR,he⟩ := hs ‹NeZero q›
  have hP := hi p hp
  have h₁ := weightHom hu hg wu hh hP
  have h₂ := weightHom hu hg wv hh hP
  obtain ⟨B,hB⟩ := (χgood n).2.2
  intro L
  induction L with
  | zero => exact hd
  | succ L ih =>
    have k : MJ U L (-m) (cutMat (weighted v p)) :=
      fun i j => homCut hu (h₂ i j) L
    have r := mulJ hu (mulJ hu ih (hr L)) k
    rw [show -m+(m-1)+ -m = -m-1 by ring] at r
    intro i j
    refine ⟨hd i j,_,h₁ i j,?_⟩
    apply (r i j).neg.high ((hd i j).2.1.sub (homCut hu (h₁ i j) 0).sym.2.1) (max R B)
    intro z _ hz
    obtain ⟨hzR,hzB⟩ := max_lt_iff.mp hz
    obtain ⟨ed,hA⟩ := he z hzR
    have eq : d z - weighted u p z =
        -(d z * (a z - p z) * weighted v p z) := by
      rw [ed]
      by_cases h : u z = 0
      · simp [weighted,h]
      have hm : z ∈ G := by
        by_contra h'
        exact h (wu.2 z (norm_pos_iff.mp (hR.trans hzR)) h').eq_of_nhds
      unfold weighted
      rw [uv z h,one_smul]
      exact geometric _ _ (hA hm) (hP z hm) _
    simpa only [Pi.sub_apply,Pi.neg_apply,Pi.mul_apply,cut,cutMat,hB _ hzB,
      one_mul,one_smul,Matrix.sub_apply,Matrix.neg_apply] using
        congrArg (fun A : Sq q => A i j) eq

private lemma classicalApprox (left : Bool) (hu : IsOpen U) (hd : Order U (-m) d)
    (hs : Seed U m a d) (hb : Approx left U m a d b)
    {p : Mat n q q} (hp : Principal U m a p) :
    EntrywiseSym (ClassicalSymbol U (-m)) b := by
  choose ψ f hf _ using hp
  have h (i j : Fin q) := C01_01.change_cutoff (hf i j) (χgood n)
  let P : Mat n q q := fun z i j => f i j 0 z
  have hP : Principal U m a P := fun i j => ⟨_,_,h i j,fun _ _ _ _ => rfl⟩
  have hh : EntrywiseSym (Hom U m) P := by
    intro i j
    have t := (h i j).2.2.1 0
    rw [Nat.cast_zero,sub_zero] at t
    exact t
  have ha (L : ℕ) : MJ U L m a := by
    intro i j
    have t := fromClassical (h i j) L 0
    rw [Nat.cast_zero,sub_zero,show remainderSym (fun z => a z i j) (χ n) (f i j) 0 =
      (fun z => a z i j) by funext z; simp [remainderSym]] at t
    exact t
  refine approxClassical left hu ha (seedJ hu hd hs hP hh ?_) hb
  intro L i j
  have t := fromClassical (h i j) L 1
  rw [Nat.cast_one,show remainderSym (fun z => a z i j) (χ n) (f i j) 1 =
    (fun z => (a-cutMat P) z i j) by funext z; simp [remainderSym,cutMat,P]; rfl] at t
  exact t

end Jets

/-- The finite symbol product formula suffices for this recursion. Neither
operator composition premise is needed until quantization. -/
theorem inverses_conditional : Expected.inverses := by
  intro n q U m a S h
  have patch := h
  obtain ⟨d,hd,hs,R,hi⟩ := localizedInverse h
  obtain ⟨hu,ha,_,_,G,hg,hsg,_⟩ := h
  have aux (left : Bool) : ∃ b, Approx left U m a d b ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ e, Order U (-(N:ℝ)) e ∧ ∃ R : ℝ, ∀ z ∈ S, ∀ t : ℝ, R < t →
        (op left a b N - 1) =ᶠ[𝓝 (z.1,t • z.2)] e := by
    obtain ⟨b,hb⟩ := sumApprox left hu ha hd
    refine ⟨b,hb,fun N hN => ?_⟩
    obtain ⟨e,he,eq⟩ := approxError left hu ha hd hb N hN
    refine ⟨e,he,R,fun z hz t ht => ?_⟩
    filter_upwards [hi z hz t ht, (hu.prod isOpen_univ).mem_nhds
      (show (z.1,t • z.2) ∈ U ×ˢ Set.univ from ⟨(hg.2 z (hsg hz)).1,trivial⟩)] with w hw hw'
    exact eq w hw'.1 hw
  obtain ⟨b,hb,eb⟩ := aux true
  obtain ⟨c,hc,ec⟩ := aux false
  refine ⟨b,c,inverseOfClassical patch hb.1 (.inr eb) ?_,
    inverseOfClassical patch hc.1 (.inl ec) ?_,eb,ec⟩
  · exact fun _ hp => classicalApprox true hu hd hs hb hp
  · exact fun _ hp => classicalApprox false hu hd hs hc hp


end JointExpansions.AN19.InverseRecursion

theorem _root_.«JointExpansions».«AN19».«InverseRecursion».«inverses» : _root_.«JointExpansions».«AN19».«InverseRecursion».«Expected».«inverses» :=
  @_root_.«JointExpansions».«AN19».«InverseRecursion».«inverses_conditional»
