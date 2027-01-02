import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DeRhamSquare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_03
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignatureComplex
import Mathlib.Tactic.Ring

noncomputable section
namespace IndexGeometry.GEO12.SignatureTrace.DeRhamBundle
open scoped _root_.Manifold ContDiff
open Geometry Forms Module Filter Topology Operators
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {M : Manifold} {p : ℕ} {U : Set M}

lemma sectionOn_iff (hU : IsOpen U) (u : ScalarForm M ℂ p) :
    (bundle M p).SectionOn U u ↔ SmoothOnOpen U u := by
  constructor
  · intro hu V ho hs X hX x hx
    have hv := ho.inter (isOpen_extChartAt_source (I := M.model) x)
    have hn := hv.mem_nhds (show x ∈ V ∩ chartDomain x from ⟨hx,mem_extChartAt_source x⟩)
    have h := smooth_eval hv (a := x) Set.inter_subset_right u
      (fun i => (hu x i).mono fun y hy => ⟨hs hy.1,hy.2⟩)
      X (fun j => (hX j).mono Set.inter_subset_left)
    exact (h.contMDiffAt hn).contMDiffWithinAt
  · intro hu a i
    have ho := hU.inter (isOpen_extChartAt_source (I := M.model) a)
    exact smooth_coords ho (a := a) Set.inter_subset_right u
      (fun t => hu _ ho Set.inter_subset_left _
        (fun j => field_smooth ho Set.inter_subset_right (t j))) i

lemma section_iff (u : ScalarForm M ℂ p) :
    u ∈ (bundle M p).sections ↔ SmoothScalar u :=
  (sectionOn_iff isOpen_univ u).trans
    ⟨fun h V ho => h V ho (Set.subset_univ V), fun h V ho _ => h V ho⟩

lemma onto (u : ScalarForm M ℂ p) (h : SmoothScalar u) : ∃ s, J M p s = u :=
  ⟨⟨u,(section_iff u).mpr h⟩,rfl⟩

lemma above {x : M} (hp : M.dim < p) (u : FormAt x ℂ p) : u = 0 := by
  apply (basis x).ext_alternating
  intro t ht
  have := Fintype.card_le_of_injective t ht
  simp only [Fintype.card_fin] at this
  omega

lemma adjacent (D : Differentials M)
    (i j : Fin (M.dim+1)) (h : i.val+1 = j.val)
    (P : ∀ q, DifferentialOperator (bundle M i.val) (bundle M q) 1 → Prop)
    (hp : P (i.val+1) (D i.val)) : P j.val (arrows D i j h) := by
  unfold arrows
  exact Eq.rec (motive := fun q e => P q (Eq.rec
    (motive := fun q _ => DifferentialOperator (bundle M i.val) (bundle M q) 1)
    (D i.val) e)) hp h

lemma next_iff (i : Fin (M.dim+1)) : i.val+1 = (nextDeg i).val ↔ i.val < M.dim := by
  unfold nextDeg
  split <;> simp <;> omega

abbrev Col (M : Manifold) (p : ℕ) := Fin (bundle M p).rank → ℂ
abbrev Tuples (M : Manifold) (p : ℕ) := Fin p → Fin M.dim

/-- Read all ordered basis evaluations, including repeated indices. This embeds
columns into a redundant array and works also in ranks zero and one. -/
def readCol (M : Manifold) (p : ℕ) : Col M p →ₗ[ℂ] (Tuples M p → ℂ) :=
  (evaluate M p).comp (columns M p).symm.toLinearMap

lemma read_inj : Function.Injective (readCol M p) :=
  evaluate_inj.comp (columns M p).symm.injective

def recover (M : Manifold) (p : ℕ) := Classical.choose
  ((readCol M p).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr read_inj))

lemma recover_read (v : Col M p) : recover M p (readCol M p v) = v :=
  DFunLike.congr_fun (Classical.choose_spec ((readCol M p).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr read_inj))) v

lemma read_coords {a x : M} (hx : x ∈ chartDomain a) (v : FormAt x ℂ p) (t : Tuples M p) :
    readCol M p (coords p a x v) t = v (fun i => coordField a (t i) x) := by
  change evaluate M p ((columns M p).symm (columns M p (localForm p a x v))) t = _
  rw [LinearEquiv.symm_apply_apply]
  change v (fun i => (trivial a x).symm (Pi.basisFun ℝ (Fin M.dim) (t i))) = _
  simp only [trivial_symm hx]

/-- Alternating sum of partial derivatives in a coordinate frame. -/
def alternate (M : Manifold) (p : ℕ) :
    (Fin M.dim → Col M p) →ₗ[ℂ] (Tuples M (p+1) → ℂ) where
  toFun f t := ∑ i, (-1:ℂ)^i.val * readCol M p (f (t i)) (i.removeNth t)
  map_add' f g := by ext t; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    ext t
    simp only [Pi.smul_apply,map_smul,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring

def combine (M : Manifold) (p : ℕ) := (recover M (p+1)).comp (alternate M p)

/-- Constant coefficient matrix of the derivative in direction d. -/
def mat (M : Manifold) (p : ℕ) (d : Fin M.dim) :=
  LinearMap.toMatrix' ((combine M p).comp (LinearMap.single ℂ (fun _ : Fin M.dim => Col M p) d))

lemma combine_apply (f : Fin M.dim → Col M p) (i : Fin (bundle M (p+1)).rank) :
    combine M p f i = ∑ w : Fin 1 → Fin M.dim, ∑ j, mat M p (w 0) i j * f (w 0) j := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin M.dim)).symm]
  have e : ∑ d, Pi.single d (f d) = f := by
    funext d
    simp [Finset.sum_apply,Pi.single_apply]
  conv => lhs; rw [← e]
  rw [map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro d _
  change _ = Matrix.toLin' (mat M p d) (f d) i
  rw [mat,Matrix.toLin'_toMatrix']
  rfl

def coeff (M : Manifold) (p : ℕ) :
    ∀ k, (Fin k → Fin M.dim) → Matrix (Fin (bundle M (p+1)).rank) (Fin (bundle M p).rank) ℂ
  | 0, _ => 0
  | _+1, w => mat M p (w 0)

lemma chart_eq {a x : M} (hx : x ∈ chartDomain a) (i : Fin M.dim) :
    chartBasis a x i = coordField a i x := by
  let t := trivializationAt (IndexGeometry.GEO12.Model M) (TangentSpace M.model) a
  have ht : x ∈ t.baseSet := by simpa [t,TangentBundle.trivializationAt_baseSet,chartDomain] using hx
  have hb : x ∈ (trivializationAt (IndexGeometry.GEO12.Model M) (TangentSpace M.model) a).baseSet := ht
  simp only [chartBasis, dite_eq_left hb, Basis.map_apply]
  apply (t.continuousLinearEquivAt ℝ x ht).injective
  change (t.continuousLinearEquivAt ℝ x ht) ((t.continuousLinearEquivAt ℝ x ht).symm (Pi.basisFun ℝ (Fin M.dim) i)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ) t ht]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (by simpa [chartDomain] using hx)]
  rw [← trivial_symm hx]
  exact ((trivial_apply hx _).symm.trans ((trivial a x).apply_symm_apply _)).symm

def theta {x : M} (ξ : Cotangent M x) := Complex.I • Complex.ofRealCLM.toLinearMap.comp ξ

lemma matrix_symbol (P : DifferentialOperator (bundle M p) (bundle M (p+1)) 1)
    (h : ∀ a x, P.coeff a x = coeff M p) (x : M) (ξ : Cotangent M x) (u : Col M p) :
    Matrix.toLin' (P.symbolMatrix x ξ) u =
      combine M p (fun d => theta ξ (chartBasis x x d) • u) := by
  funext i
  rw [combine_apply]
  change (∑ j, P.symbolMatrix x ξ i j * u j) = _
  unfold DifferentialOperator.symbolMatrix
  simp only [h,coeff, Fin.prod_univ_one,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro j _
  change ((Complex.re _ : ℂ) + (Complex.im _ : ℂ) * Complex.I) * _ * _ =
    _ * (Complex.I * (ξ (chartBasis x x (w 0)) : ℂ) * u j)
  rw [Complex.re_add_im]
  ring

lemma of_wedge {x : M} {ξ : Cotangent M x} {u : FormAt x ℂ p} {v : FormAt x ℂ (p+1)}
    (h : ExteriorMultiply (theta ξ) u v) :
    combine M p (fun d => theta ξ (chartBasis x x d) • coords p x x u) =
      coords (p+1) x x v := by
  have hx : x ∈ chartDomain x := mem_extChartAt_source x
  suffices alternate M p (fun d => theta ξ (chartBasis x x d) • coords p x x u) =
      readCol M (p+1) (coords (p+1) x x v) by
    rw [combine,LinearMap.comp_apply,this,recover_read]
  funext t
  rw [read_coords hx]
  refine Eq.trans ?_ (h (fun i => coordField x (t i) x)).symm
  change (∑ i, (-1:ℂ)^i.val * readCol M p
    (theta ξ (chartBasis x x (t i)) • coords p x x u) (i.removeNth t)) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,Pi.smul_apply,read_coords hx,chart_eq hx]
  exact (mul_assoc _ _ _).symm

/-- Identify the matrix graph with exterior multiplication by i times the
real covector. Totality supplies the comparison form for the forward direction. -/
lemma symbol_iff {x : M} {ξ : Cotangent M x}
    (ex : FormSymbols.Exact (theta ξ) ℂ (fun _ _ => True))
    (P : DifferentialOperator (bundle M p) (bundle M (p+1)) 1)
    (h : ∀ a y, P.coeff a y = coeff M p) (u : FormAt x ℂ p) (v : FormAt x ℂ (p+1)) :
    Matrix.toLin' (P.symbolMatrix x ξ) (coords p x x u) = coords (p+1) x x v ↔
      ExteriorMultiply (theta ξ) u v := by
  rw [matrix_symbol P h]
  refine ⟨fun e => ?_,of_wedge⟩
  obtain ⟨w,⟨_,hw⟩,_⟩ := ex.1 p u True.intro
  have he := (coords (p+1) x x).injective ((of_wedge hw).symm.trans e)
  exact he ▸ hw

def SymbolGraph (D : Differentials M) (x : M) (ξ : Cotangent M x) :=
  ∀ p (u : FormAt x ℂ p) (v : FormAt x ℂ (p+1)),
    Matrix.toLin' ((D p).symbolMatrix x ξ) (coords p x x u) = coords (p+1) x x v ↔
      ExteriorMultiply (theta ξ) u v

variable {D : Differentials M}
    {sq : ∀ j, (block (arrows D) j (nextDeg j)).comp (block (arrows D) (prev j) j) = 0}
    {x : M} {ξ : Cotangent M x}

lemma kernel_iff (he : SymbolGraph D x ξ) (ex : FormSymbols.Exact (theta ξ) ℂ (fun _ _ => True))
    (i : Fin (M.dim+1)) (u : FormAt x ℂ i.val) :
    coords i.val x x u ∈ LinearMap.ker ((assemble D sq).symbolBlock x ξ i (nextDeg i)) ↔
    ExteriorMultiply (theta ξ) u 0 := by
  rw [LinearMap.mem_ker,FirstOrderComplex.symbolBlock]
  split
  next h =>
    apply adjacent D i (nextDeg i) h (fun q A => Matrix.toLin' (A.symbolMatrix x ξ)
      (coords i.val x x u) = 0 ↔ ExteriorMultiply (theta ξ) u 0)
    simpa only [map_zero] using he i.val u 0
  next h =>
    obtain ⟨w,⟨_,hw⟩,_⟩ := ex.1 i.val u True.intro
    rw [above (by have := mt (next_iff i).mpr h; omega) w] at hw
    exact iff_of_true rfl hw

lemma range_iff (he : SymbolGraph D x ξ) (ex : FormSymbols.Exact (theta ξ) ℂ (fun _ _ => True))
    (i : Fin (M.dim+1)) (u : FormAt x ℂ i.val) :
    coords i.val x x u ∈ LinearMap.range ((assemble D sq).symbolBlock x ξ (prev i) i) ↔
    ExteriorMultiply (theta ξ) u 0 := by
  rw [FirstOrderComplex.symbolBlock]
  split
  next h =>
    refine adjacent D (prev i) i h (fun q A => ∀ v : FormAt x ℂ q,
      coords q x x v ∈ LinearMap.range (Matrix.toLin' (A.symbolMatrix x ξ)) ↔
      ExteriorMultiply (theta ξ) v 0) ?_ u
    intro v
    rw [ex.2.2 _ v True.intro]
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨(coords _ x x).symm z,True.intro,(he _ _ _).mp ?_⟩
      rwa [LinearEquiv.apply_symm_apply]
    · rintro ⟨w,_,hw⟩
      exact ⟨coords _ x x w,(he _ w v).mpr hw⟩
  next h =>
    have h0 : i.val = 0 := by unfold prev at h; simp at h; omega
    simp only [LinearMap.range_zero,Submodule.mem_bot,EmbeddingLike.map_eq_zero_iff]
    revert u
    rw [h0]
    intro v
    refine ⟨?_,ex.2.1 v True.intro⟩
    rintro rfl t
    simp

lemma elliptic_of_exact
    (h : ∀ p a y, (D p).coeff a y = coeff M p)
    (hex : ∀ (x : M) (ξ : Cotangent M x), ξ ≠ 0 →
      FormSymbols.Exact (theta ξ) ℂ (fun _ _ => True)) :
    (assemble D sq).Elliptic := by
  intro x ξ hξ i
  have ex := hex x ξ hξ
  have he : SymbolGraph D x ξ := fun p => symbol_iff ex (D p) (h p)
  apply Submodule.ext
  intro z
  obtain ⟨u,rfl⟩ := (coords i.val x x).surjective z
  exact (range_iff (sq := sq) he ex i u).trans (kernel_iff (sq := sq) he ex i u).symm

def Graph (D : Differentials M) := ∀ p s, DeRham s.val ((D p).act s).val

lemma incoming (hg : Graph D) (i : Fin (M.dim+1))
    (s : (bundle M (prev i).val).sections) :
    DeRhamCompare.Exact i.val (block (arrows D) (prev i) i s).val := by
  unfold block
  split
  next h =>
    exact adjacent D (prev i) i h
      (fun q A => DeRhamCompare.Exact q (A.act s).val) ⟨s.val,hg _ s⟩
  next h =>
    have e : i.val = 0 := by unfold prev at h; simp at h; omega
    rw [LinearMap.zero_apply]
    change DeRhamCompare.Exact (M := M) (K := ℂ) i.val 0
    rw [e]
    rfl

open SymbolRules
variable {a : M}

def jets (a x : M) (s : (bundle M p).sections) (d : Fin M.dim) : Col M p :=
  fun j => jetEntry (bundle M p) a x s (fun _ : Fin 1 => d) j

lemma jets_linear (hc : Closed M) (hx : x ∈ chartDomain a)
    (s t : (bundle M p).sections) (c : ℂ) :
    jets a x (s+t) = jets a x s + jets a x t ∧ jets a x (c • s) = c • jets a x s := by
  have h (d : Fin M.dim) (j : Fin (bundle M p).rank) :=
    (Expr.atom (E := bundle M p) (U := Set.univ) (a := a) (le_refl 1)
      (fun _ : Fin 1 => d) j).linear hc (Set.mem_univ x) ⟨hx,hx⟩ s t c
  exact ⟨funext fun d => funext fun j => (h d j).1,funext fun d => funext fun j => (h d j).2⟩

/-- Evaluation on the moving coordinate fields becomes a fixed linear
functional of the column in this chart, so it commutes with differentiation. -/
lemma coord_deriv (hc : Closed M) (hx : x ∈ chartDomain a)
    (s : (bundle M p).sections) (d : Fin M.dim) (t : Tuples M p) :
    mfderiv M.model 𝓘(ℝ,ℂ) (fun y => (J M p s y) (fun j => coordField a (t j) y))
      x (coordField a d x) = readCol M p (jets a x s d) t := by
  let e := extChartAt M.model a
  let f := fun y j => chartColumn (bundle M p) a s j y
  let L := (LinearMap.toContinuousLinearMap ((LinearMap.proj t).comp
    (readCol M p))).restrictScalars ℝ
  have hd : DifferentiableAt ℝ f (e x) :=
    differentiableAt_pi.mpr fun j =>
      (inChart hc hx (coordSmooth s (a := a) hx j)).differentiableAt (by simp)
  have he : (fun y => (J M p s y) (fun j => coordField a (t j) y)) =ᶠ[𝓝 x] (L ∘ f) ∘ e := by
    filter_upwards [extChartAt_source_mem_nhds' hx] with y hy
    change _ = readCol M p (coords p a (e.symm (e y)) (s.val (e.symm (e y)))) t
    rw [e.left_inv hy,read_coords hy]
    rfl
  have hL := L.hasFDerivAt.comp (e x) hd.hasFDerivAt
  have h := DFunLike.congr_fun (he.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,ℂ))) (coordField a d x)
  refine h.trans ?_
  change mfderiv M.model 𝓘(ℝ,ℂ) ((L ∘ f) ∘ e) x (coordField a d x) = _
  have hD : MDifferentiableAt 𝓘(ℝ,Geometry.Model M) 𝓘(ℝ,ℂ) (L ∘ f) (e x) :=
    hL.differentiableAt.mdifferentiableAt
  rw [mfderiv_comp x hD ((chartSmooth hx).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,hL.fderiv]
  have hw : components a x (coordField a d x) = Pi.basisFun ℝ (Fin M.dim) d := by
    rw [← trivial_apply hx,← trivial_symm hx,LinearEquiv.apply_symm_apply]
  change L (fderiv ℝ f (e x) (components a x (coordField a d x))) = L (jets a x s d)
  rw [hw]
  apply congrArg L
  funext j
  rw [jets,jetValue hc hx,iteratedFDeriv_one_apply]
  rw [Pi.basisFun_apply]
  exact (DFunLike.congr_fun (fderiv_apply hd j) (Pi.single d 1)).symm

abbrev Output (M : Manifold) (p : ℕ) := (bundle M p).sections → (bundle M (p+1)).sections
def Presentation (T : Output M p) : Prop :=
  ∀ a x, x ∈ chartDomain a → ∀ s, coords (p+1) a x ((T s).val x) =
    combine M p (jets a x s)

def operator (hc : Closed M) (T : Output M p) (ht : Presentation T) :
    DifferentialOperator (bundle M p) (bundle M (p+1)) 1 where
  act := {
    toFun := T
    map_add' := by
      intro s t
      apply Subtype.ext
      funext x
      have hx : x ∈ chartDomain x := mem_extChartAt_source x
      apply (coords (p+1) x x).injective
      change _ = coords (p+1) x x ((T s).val x + (T t).val x)
      rw [map_add,ht _ _ hx,ht _ _ hx,ht _ _ hx,(jets_linear hc hx s t 1).1,map_add]
    map_smul' := by
      intro c s
      apply Subtype.ext
      funext x
      have hx : x ∈ chartDomain x := mem_extChartAt_source x
      apply (coords (p+1) x x).injective
      change _ = coords (p+1) x x (c • (T s).val x)
      rw [map_smul,ht _ _ hx,ht _ _ hx,(jets_linear hc hx s s c).2,map_smul] }
  coeff := fun _ _ => coeff M p
  smooth := fun _ _ _ _ _ _ => contMDiffOn_const
  formula := by
    intro a x hx s i
    change coords (p+1) a x ((T s).val x) i = _
    rw [ht _ _ hx.1.1,combine_apply,Finset.sum_range_succ,Finset.sum_range_one]
    simp only [coeff,Matrix.zero_apply,zero_mul,Finset.sum_const_zero,zero_add]
    apply Finset.sum_congr rfl
    intro w _
    have ew : (fun _ : Fin 1 => w 0) = w := funext fun j => congrArg w (Subsingleton.elim _ _)
    unfold jets
    rw [ew]

lemma outgoing (hg : Graph D) (i : Fin (M.dim+1)) (s : (bundle M i.val).sections) :
    block (arrows D) i (nextDeg i) s = 0 ↔ DeRham s.val 0 := by
  unfold block
  split
  next h =>
    refine adjacent D i (nextDeg i) h (fun q A => A.act s = 0 ↔ DeRham s.val 0) ?_
    constructor
    · intro he
      have h := hg _ s
      rw [he] at h
      exact h
    · intro he
      exact Subtype.ext (DeRhamSquare.scalar_unique (hg _ s) he)
  next h =>
    have ht := mt (next_iff i).mpr h
    have e : ((D i.val).act s).val = 0 := funext fun y => above (by omega) _
    have he := hg i.val s
    rw [e] at he
    exact iff_of_true rfl he

lemma cycles (R : Realization M) (i : Fin (M.dim+1)) (s : (bundle M i.val).sections) :
    s ∈ R.complex.cycles i ↔ DeRham (J M i.val s) 0 :=
  outgoing R.graph i s

lemma square_of_graph (hg : Graph D)
    (hs : ∀ p s, DeRham ((D p).act s).val 0)
    (i : Fin (M.dim+1)) :
    (block (arrows D) i (nextDeg i)).comp (block (arrows D) (prev i) i) = 0 := by
  have closed_exact : ∀ q (u : ScalarForm M ℂ q), DeRhamCompare.Exact q u → DeRham u 0 := by
    intro q u he
    cases q with
    | zero =>
      change u = 0 at he
      subst u
      have h := hg 0 0
      rw [map_zero] at h
      exact h
    | succ q =>
      obtain ⟨v,hv⟩ := he
      let s : (bundle M q).sections := ⟨v,(section_iff v).mpr hv.1⟩
      have eq : u = ((D q).act s).val := DeRhamSquare.scalar_unique hv (hg q s)
      rw [eq]
      exact hs q s
  apply LinearMap.ext
  intro s
  exact (outgoing hg i _).mpr (closed_exact _ _ (incoming hg i s))

lemma assemble_realization (hc : Closed M)
    (T : ∀ p, Output M p) (hT : ∀ p, Presentation (T p))
    (hg : ∀ p s, DeRham s.val (T p s).val) (hs : ∀ p s, DeRham (T p s).val 0)
    (hex : ∀ (x : M) (ξ : Cotangent M x), ξ ≠ 0 →
      FormSymbols.Exact (theta ξ) ℂ (fun _ _ => True)) : Nonempty (Realization M) := by
  let D : Differentials M := fun p => operator hc (T p) (hT p)
  have hD : Graph D := hg
  exact ⟨⟨D,hD,square_of_graph hD hs,elliptic_of_exact (fun _ _ _ => rfl) hex⟩⟩

lemma boundary (R : Realization M) (i : Fin (M.dim+1))
    (s : (bundle M (prev i).val).sections) :
    DeRhamCompare.Exact i.val (J M i.val (block R.complex.d (prev i) i s)) :=
  incoming R.graph i s

open DeRhamSquare

/-- Transfer the centered de Rham formula to any preferred chart. -/
lemma in_frames {u : ScalarForm M ℂ p} {v : ScalarForm M ℂ (p+1)}
    (h : DeRham u v) : (scalarCalc M ℂ).ChartFormula u v := by
  let C := scalarCalc M ℂ
  have hh : C.ChartCompatibility scalar_homogeneous := by
    apply Calculus.compatible _ scalar_product
    intro U ho s t hs e
    change ScalarOn M U s at hs
    exact hs.congr (fun y hy => (e y hy).symm)
  have hu : C.Regular u := h.1
  obtain ⟨hv,hf⟩ := hh hu
  have e : v = C.exterior scalar_homogeneous hu := by
    funext y
    apply AlternatingMap.ext
    intro w
    rw [C.exterior_eval]
    refine (h.2.2 y w).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [← Int.cast_smul_eq_zsmul ℂ,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rfl
  rw [e]
  exact hf

lemma presentation_of_graph (hc : Closed M) (T : Output M p)
    (hg : ∀ s, DeRham s.val (T s).val) : Presentation T := by
  intro a x hx s
  suffices readCol M (p+1) (coords (p+1) a x ((T s).val x)) =
      alternate M p (jets a x s) by
    rw [combine,LinearMap.comp_apply,← this,recover_read]
  funext t
  rw [read_coords hx]
  refine (in_frames (hg s) a (fun j => basis a (t j)) x hx).trans ?_
  change _ = ∑ i, (-1:ℂ)^i.val * readCol M p (jets a x s (t i)) (i.removeNth t)
  apply Finset.sum_congr rfl
  intro i _
  rw [← Int.cast_smul_eq_zsmul ℂ,Int.cast_pow,Int.cast_neg,Int.cast_one]
  exact congrArg ((-1:ℂ)^i.val * ·) (coord_deriv hc hx s (t i) (i.removeNth t))

lemma output_exists (hc : Closed M) (p : ℕ) :
    ∃ T : Output M p, ∀ s, DeRham s.val (T s).val ∧ DeRham (T s).val 0 := by
  have h (s : (bundle M p).sections) := (scalarSquare hc (J M p s)
    ((section_iff _).mp s.property)).exists
  choose v hv using h
  exact ⟨fun s => ⟨v s,(section_iff _).mpr (hv s).1.2.1⟩,hv⟩

lemma realization_of_symbols (hc : Closed M)
    (hex : ∀ (x : M) (ξ : Cotangent M x), ξ ≠ 0 →
      FormSymbols.Exact (theta ξ) ℂ (fun _ _ => True)) : Nonempty (Realization M) := by
  choose T h using output_exists hc
  exact assemble_realization hc T (fun p => presentation_of_graph hc (T p) (fun s => (h p s).1))
    (fun p s => (h p s).1) (fun p s => (h p s).2) hex

theorem realization (hc : Closed M) : Nonempty (Realization M) :=
  realization_of_symbols hc fun x ξ hξ => (resultC01_03.2.2.2.2.2.2.2 hc x ξ hξ).1

end IndexGeometry.GEO12.SignatureTrace.DeRhamBundle
