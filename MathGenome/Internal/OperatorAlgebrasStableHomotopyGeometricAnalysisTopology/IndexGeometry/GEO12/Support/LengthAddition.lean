import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LengthAddition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMinimum
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.LengthAddition IndexGeometry.GEO12.ActionMinimum
namespace IndexGeometry.GEO12.Support.LengthAddition
open private decompose from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMinimum
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {T t₀ : ℝ}

theorem uniform_disk (h : Closed M) (hg : SmoothMetrics g (Ico 0 T))
    (ht : t₀ ∈ Ico 0 T)
    (P : ℝ → (y : M) → Tangent M y → Prop)
    (hp : ∀ s ∈ Icc 0 t₀, ∀ x : M,
      ∀ᶠ p : (ℝ × M) × Model M in 𝓝 ((s,x),0),
        p.1.1 ∈ Icc 0 t₀ → P p.1.1 p.1.2 (inFrame x p.1.2 p.2)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ s ∈ Icc 0 t₀, ∀ y v, (g t₀).g y v v < ρ → P s y v := by
  let _ : CompactSpace M := h.1
  let K := Icc 0 t₀ ×ˢ (univ : Set M)
  have hc : IsCompact K := isCompact_Icc.prod isCompact_univ
  have he : ∀ᶠ r : ℝ in 𝓝 0, ∀ p ∈ K, p.1 ∈ Icc 0 t₀ → ∀ v, (g t₀).g p.2 v v < r → P p.1 p.2 v := by
    apply hc.eventually_forall_of_forall_eventually
    rintro ⟨s,x⟩ hs
    obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (hp s hs.1 x)
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨L,hL,hx,hLa⟩ := exists_compact_subset
      (isOpen_extChartAt_source (I := M.model) x) (mem_extChartAt_source x)
    obtain ⟨C,hC,hb⟩ := coordQuad_bounds hg (isCompact_singleton (x := t₀))
      (singleton_subset_iff.mpr ht) hL hLa
    have hδ' : (0:ℝ) < δ^2 / C := div_pos (sq_pos_of_pos hδ) hC
    -- Include slab membership as a condition on the neighborhood.
    filter_upwards [continuousAt_fst (Iio_mem_nhds hδ'), continuousAt_snd hU,
      (continuousAt_snd.comp continuousAt_snd) (mem_interior_iff_mem_nhds.mp hx)] with p hr hu hy
    intro hsl v hv
    change p.2.2 ∈ L at hy
    have hb' := (hb t₀ rfl p.2.2 hy (components x p.2.2 v)).2
    rw [coordQuad_components _ (hLa hy)] at hb'
    have hn : ‖components x p.2.2 v‖ ^ 2 < δ^2 :=
      hb'.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hC).mp (hv.trans hr))
    have hm : components x p.2.2 v ∈ V :=
      hball (by rw [Metric.mem_ball,dist_zero_right]; nlinarith)
    have hh := hUV (show (p.2, components x p.2.2 v) ∈ U ×ˢ V from ⟨hu,hm⟩)
    simp only [mem_ofPred_eq,inFrame,decompose (hLa hy)] at hh
    exact hh hsl
  obtain ⟨ρ,hr,hρ⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and eventually_mem_nhdsWithin).exists
  exact ⟨ρ,hρ,fun s hs y => hr (s,y) ⟨hs,mem_univ _⟩ hs⟩

theorem uniform_diagonal {P : ℝ → M → M → Prop} (x : M)
    (hp : ∀ s ∈ Icc 0 t₀, ∀ᶠ p : (M × M) × ℝ in 𝓝 ((x,x),s),
      p.2 ∈ Icc 0 t₀ → P p.2 p.1.1 p.1.2) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ s ∈ Icc 0 t₀, ∀ y ∈ U, ∀ z ∈ U, P s y z := by
  have he : ∀ᶠ q : M × M in 𝓝 (x,x), ∀ s ∈ Icc 0 t₀,
      s ∈ Icc 0 t₀ → P s q.1 q.2 :=
    isCompact_Icc.eventually_forall_of_forall_eventually hp
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp he
  refine ⟨interior (U ∩ V),isOpen_interior,mem_interior_iff_mem_nhds.mpr
    (inter_mem hU hV),?_⟩
  intro s hs y hy z hz
  exact hUV (show (y,z) ∈ U ×ˢ V from ⟨(interior_subset hy).1,(interior_subset hz).2⟩) s hs hs

def SmoothAtVector (t₀ : ℝ) (A : Addition M) (s : ℝ) (y : M) (v : Tangent M y) : Prop :=
  ∀ a : M, y ∈ (extChartAt M.model a).source → ∀ u, inFrame a y u = v →
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (M.model.prod 𝓘(ℝ, Model M))) M.model ∞
      (fun p : ℝ × M × Model M => A p.1 p.2.1 (inFrame a p.2.1 p.2.2))
      (Icc 0 t₀ ×ˢ univ) (s,y,u)

def SmoothAtPair (t₀ : ℝ) (B : Logarithm M) (s : ℝ) (y z : M) : Prop :=
  ∀ a : M, y ∈ (extChartAt M.model a).source →
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (M.model.prod M.model)) 𝓘(ℝ, Model M) ∞
      (fun p : ℝ × M × M => components a p.2.1 (B p.1 p.2.1 p.2.2))
      (Icc 0 t₀ ×ˢ univ) (s,y,z)

/-- A single-valued inverse on a fixed open tube can be selected without
making any compatibility choices between local inverse functions. -/
def branch (B : Logarithm M) (U : ℝ → M → Set M) : Addition M :=
  fun s y v => by
    classical
    exact if h : ∃ z ∈ U s y, B s y z = v then h.choose else y

theorem branch_eq {B : Logarithm M} {U : ℝ → M → Set M} {s : ℝ} {y z : M}
    (hi : InjOn (B s y) (U s y)) (hz : z ∈ U s y) :
    branch B U s y (B s y z) = z := by
  classical
  have h : ∃ w ∈ U s y, B s y w = B s y z := ⟨z,hz,rfl⟩
  rw [branch,dite_eq_left h]
  exact hi h.choose_spec.1 hz h.choose_spec.2

theorem injective_tube (h : Closed M) (B : Logarithm M)
    (hl : ∀ s ∈ Icc 0 t₀, ∀ x : M, ∃ V ∈ 𝓝 x,
      ∀ᶠ p : ℝ × M in 𝓝 (s,x), p.1 ∈ Icc 0 t₀ → InjOn (B p.1 p.2) V) :
    ∃ U : ℝ → M → Set M,
      (∀ s ∈ Icc 0 t₀, ∀ y, InjOn (B s y) (U s y)) ∧
      (∀ x : M, ∀ᶠ p : M × M in 𝓝 (x,x), ∀ s, p.2 ∈ U s p.1) := by
  let _ : CompactSpace M := h.1
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let K := Icc 0 t₀ ×ˢ (univ : Set M)
  have hc : IsCompact K := isCompact_Icc.prod isCompact_univ
  have he : ∀ᶠ r : ℝ in 𝓝 0, ∀ p ∈ K, p.1 ∈ Icc 0 t₀ →
      InjOn (B p.1 p.2) (Metric.ball p.2 r) := by
    apply hc.eventually_forall_of_forall_eventually
    rintro ⟨s,x⟩ hs
    obtain ⟨V,hV,hi⟩ := hl s hs.1 x
    obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hV
    have hd := half_pos hδ
    filter_upwards [continuousAt_fst (Iio_mem_nhds hd), continuousAt_snd hi,
      (continuousAt_snd.comp continuousAt_snd) (Metric.ball_mem_nhds x hd)] with p hr hu hy
    intro ht
    apply (hu ht).mono
    intro z hz
    apply hb
    change dist z x < δ
    change dist z p.2.2 < p.1 at hz
    change dist p.2.2 x < δ / 2 at hy
    change p.1 < δ / 2 at hr
    exact (dist_triangle z p.2.2 x).trans_lt (by linarith)
  obtain ⟨r,hr,hpos⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    eventually_mem_nhdsWithin).exists
  refine ⟨fun _ y => Metric.ball y r,fun s hs y => hr (s,y) ⟨hs,mem_univ _⟩ hs,?_⟩
  intro x
  have hd : dist x x < r := by rw [dist_self]; exact hpos
  filter_upwards [(continuous_snd.dist continuous_fst).continuousAt
    (x := (x,x)) (Iio_mem_nhds hd)] with p hp
  exact fun _ => hp

/-- The local inverse theorem only needs to be applied to a logarithm
near individual points of the time-diagonal. -/
theorem of_local_log (h : Closed M) (hg : SmoothMetrics g (Ico 0 T)) (ht : t₀ ∈ Ico 0 T)
    (B : Logarithm M)
    (hz : ∀ s ∈ Icc 0 t₀, ∀ y, B s y y = 0)
    (hi : ∀ s ∈ Icc 0 t₀, ∀ x : M, ∃ V ∈ 𝓝 x,
      ∀ᶠ p : ℝ × M in 𝓝 (s,x), p.1 ∈ Icc 0 t₀ → InjOn (B p.1 p.2) V)
    (hb : ∀ s ∈ Icc 0 t₀, ∀ x : M, ∀ ρ : ℝ, 0 < ρ →
      ∀ᶠ p : (M × M) × ℝ in 𝓝 ((x,x),s), p.2 ∈ Icc 0 t₀ →
        (g t₀).g p.1.1 (B p.2 p.1.1 p.1.2) (B p.2 p.1.1 p.1.2) < ρ ∧
        SmoothAtPair t₀ B p.2 p.1.1 p.1.2)
    (hinv : ∀ (A : Addition M) (s : ℝ), s ∈ Icc 0 t₀ → ∀ x : M,
      (∀ᶠ p : (M × M) × ℝ in 𝓝 ((x,x),s), p.2 ∈ Icc 0 t₀ →
        A p.2 p.1.1 (B p.2 p.1.1 p.1.2) = p.1.2) →
      (∀ w, RadialJet (g s) x w (fun q : ℝ => A s x (q • w))) ∧
      ∀ᶠ p : (ℝ × M) × Model M in 𝓝 ((s,x),0), p.1.1 ∈ Icc 0 t₀ →
        let v := inFrame x p.1.2 p.2
        B p.1.1 p.1.2 (A p.1.1 p.1.2 v) = v ∧ SmoothAtVector t₀ A p.1.1 p.1.2 v) :
    ∃ A ρ, AdditionData g t₀ A B ρ := by
  obtain ⟨U,hu,hd⟩ := injective_tube h B hi
  let A := branch B U
  have right (s : ℝ) (x : M) :
      ∀ᶠ p : (M × M) × ℝ in 𝓝 ((x,x),s), p.2 ∈ Icc 0 t₀ →
        A p.2 p.1.1 (B p.2 p.1.1 p.1.2) = p.1.2 := by
    filter_upwards [continuousAt_fst (hd x)] with p hp
    exact fun hs => branch_eq (hu p.2 hs p.1.1) (hp p.2)
  obtain ⟨ρ,hρ,ha⟩ := uniform_disk h hg ht
    (fun s y v => B s y (A s y v) = v ∧ SmoothAtVector t₀ A s y v)
    (fun s hs x => (hinv A s hs x (right s x)).2)
  refine ⟨A,ρ,hρ,?_,fun s hs x => (hinv A s hs x (right s x)).1,?_,
    fun s hs y v hv => (ha s hs y v hv).1,?_⟩
  · intro s hs y
    have he := (right s y).self_of_nhds hs
    change A s y (B s y y) = y at he
    rwa [hz s hs y] at he
  · intro s hs a y hy u hv
    exact (ha s hs y _ hv).2 a hy u rfl
  · intro x
    apply uniform_diagonal
    intro s hs
    filter_upwards [right s x,hb s hs x ρ hρ] with p hr hp
    exact fun ht' => ⟨(hp ht').1,hr ht',hz _ ht' _,(hp ht').2⟩

section Parameters
variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem triangular (L : P × E →L[ℝ] E) (h : ∀ v, L (0,v) = v) :
    ((ContinuousLinearMap.fst ℝ P E).prod L).IsInvertible := by
  let e : (P × E) ≃L[ℝ] (P × E) :=
    { (ContinuousLinearMap.fst ℝ P E).prod L with
      invFun := fun p => (p.1,p.2 - L (p.1,0))
      left_inv := by
        rintro ⟨p,v⟩
        change (p,L (p,v) - L (p,0)) = (p,v)
        rw [← map_sub, show (p,v) - (p,0) = (0,v) by simp, h]
      right_inv := by
        rintro ⟨p,v⟩
        change (p,L (p,v - L (p,0))) = (p,v)
        rw [show (p,v - L (p,0)) = (p,0) + (0,v - L (p,0)) by simp,
          map_add,h,add_sub_cancel]
      continuous_toFun := ((ContinuousLinearMap.fst ℝ P E).prod L).continuous
      continuous_invFun := by fun_prop }
  exact ⟨e,rfl⟩

/-- Parameters here may include finitely many coefficients depending on
the metric. Their values can subsequently be restricted to a closed slab. -/
theorem parameter_inverse [CompleteSpace E] [CompleteSpace P]
    (F : P × E → E) (a : P × E)
    (hf : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ F x)
    (hl : ∀ v, fderiv ℝ F a (0,v) = v) :
    ∃ G : P × E → E, G (a.1,F a) = a.2 ∧
      (∀ᶠ x in 𝓝 a, G (x.1,F x) = x.2) ∧
      ∀ᶠ y in 𝓝 (a.1,F a), F (y.1,G y) = y.2 ∧ ContDiffAt ℝ ∞ G y := by
  let f := fun x : P × E => (x.1,F x)
  have hs : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ f x :=
    hf.mono fun _ hx => contDiffAt_fst.prodMk hx
  have h := hs.self_of_nhds
  have hi : (fderiv ℝ f a).IsInvertible := by
    rw [(hasFDerivAt_fst.prodMk
      (hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).fderiv]
    exact triangular _ hl
  have hv := (h.continuousAt_fderiv (by simp)).eventually hi.eventually_nhds
  obtain ⟨L,hL⟩ := hi
  have hd : HasFDerivAt f (L : P × E →L[ℝ] P × E) a := by
    rw [hL]
    exact (h.differentiableAt (by simp)).hasFDerivAt
  let e := h.toOpenPartialHomeomorph f hd (by simp)
  have ha : a ∈ e.source := h.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hb := e.map_source ha
  refine ⟨fun y => (e.symm y).2,congrArg Prod.snd (e.left_inv ha),?_,?_⟩
  · filter_upwards [e.open_source.mem_nhds ha] with x hx
    exact congrArg Prod.snd (e.left_inv hx)
  have ht : ContinuousAt e.symm (f a) := e.symm.continuousAt hb
  have he : e.symm (f a) = a := e.left_inv ha
  have hw := hs.and hv
  rw [← he] at hw
  filter_upwards [e.open_target.mem_nhds hb, ht.eventually hw] with y hy hw'
  have heq : ((e.symm y).1,F (e.symm y)) = y := e.right_inv hy
  constructor
  · have hfst := congrArg Prod.fst heq
    rw [← show (e.symm y).1 = y.1 from hfst]
    exact congrArg Prod.snd heq
  · obtain ⟨hs',l,hl'⟩ := hw'
    have hd' : HasFDerivAt e (l : P × E →L[ℝ] P × E) (e.symm y) := by
      rw [hl']
      exact (hs'.differentiableAt (by simp)).hasFDerivAt
    exact (e.contDiffAt_symm hy hd' hs').snd
end Parameters

section Jet
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Inverting a logarithm whose differential is the identity changes
the sign of its second derivative on a radial line. -/
theorem inverse_jet {F : E → E} {c : ℝ → E} {u w : E}
    (hf : ContDiffAt ℝ ∞ F (c 0)) (hc : ContDiffAt ℝ ∞ c 0)
    (hd : ∀ v, fderiv ℝ F (c 0) v = v)
    (hdd : fderiv ℝ (fderiv ℝ F) (c 0) u u = w)
    (he : F ∘ c =ᶠ[𝓝 0] fun t : ℝ => t • u) :
    HasDerivAt c u 0 ∧ HasDerivAt (deriv c) (-w) 0 := by
  have hline (t : ℝ) : HasDerivAt (fun r : ℝ => r • u) u t := by
    simpa using (hasDerivAt_id' t).smul_const u
  have hc' := (hc.differentiableAt (by simp)).hasDerivAt
  have h₁ := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc'
  have hu : deriv c 0 = u := by
    rw [← hd (deriv c 0)]
    exact h₁.unique ((hline 0).congr_of_eventuallyEq he)
  have hdc : HasDerivAt c u 0 := hu ▸ hc'
  refine ⟨hdc,?_⟩
  have hdf := ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 hdc
  have hsm : ContDiffAt ℝ ∞ (deriv c) 0 := by
    change ContDiffAt ℝ ∞ (fun t => fderiv ℝ c t 1) 0
    exact (hc.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hdc' := (hsm.differentiableAt (by simp)).hasDerivAt
  have h₂ := hdf.clm_apply hdc'
  have hconst : (fun t => fderiv ℝ F (c t) (deriv c t)) =ᶠ[𝓝 0] fun _ => u := by
    have hF := hc.continuousAt.eventually ((hf.of_le (show 1 ≤ ∞ by simp)).eventually (by simp))
    filter_upwards [hF,(hc.of_le (show 1 ≤ ∞ by simp)).eventually (by simp),he.deriv]
      with t ht hct heq
    have hd' := (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hct.differentiableAt (by simp)).hasDerivAt
    exact hd'.deriv.symm.trans (heq.trans (hline t).deriv)
  have hz := h₂.unique ((hasDerivAt_const (0:ℝ) u).congr_of_eventuallyEq hconst)
  change fderiv ℝ (fderiv ℝ F) (c 0) u (deriv c 0) +
    fderiv ℝ F (c 0) (deriv (deriv c) 0) = 0 at hz
  rw [hu,hdd,hd] at hz
  exact hdc'.congr_deriv (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz))
end Jet

theorem components_frame {a y : M} (hy : y ∈ (extChartAt M.model a).source) (u : Model M) :
    components a y (inFrame a y u) = u := by
  have hi := isInvertible_mfderiv_extChartAt hy
  have he (i : Fin M.dim) : components a y (coordField a i y) = Pi.basisFun ℝ (Fin M.dim) i := by
    have h : components a y (coordField a i y) = components a a (basis a i) :=
      (hi.inverse_apply_eq.mp rfl).symm
    rw [h]
    unfold components
    erw [mfderiv_extChartAt_self]
    rfl
  unfold inFrame components
  rw [map_sum]
  simp only [map_smul]
  change ∑ i, u i • components a y (coordField a i y) = u
  simp_rw [he]
  exact (Pi.basisFun ℝ (Fin M.dim)).sum_repr u

def localLog (B : Logarithm M) (s : ℝ) (a y : M) (z : Model M) :=
  components a y (B s y ((extChartAt M.model a).symm z))

theorem radial_of_inverse (h : RiemannianMetric M) (B : Logarithm M) (s : ℝ)
    (y : M) (w : Tangent M y) (c : ℝ → M) (hc : ContinuousAt c 0) (hz : c 0 = y)
    (hi : ∀ᶠ q : ℝ in 𝓝 0, B s y (c q) = q • w)
    (hs : ∀ a : M, y ∈ (extChartAt M.model a).source →
      ContDiffAt ℝ ∞ (extChartAt M.model a ∘ c) 0)
    (hb : ∀ a : M, y ∈ (extChartAt M.model a).source →
      let f := localLog B s a y
      let z := extChartAt M.model a y
      ContDiffAt ℝ ∞ f z ∧ (∀ v, fderiv ℝ f z v = v) ∧
        (∀ v, fderiv ℝ (fderiv ℝ f) z v v = gamma h a y v)) :
    RadialJet h y w c := by
  intro a ha
  obtain ⟨hf,hd,hdd⟩ := hb a ha
  apply inverse_jet (F := localLog B s a y) _ (hs a ha)
  · simpa only [Function.comp_apply,hz] using hd
  · simpa only [Function.comp_apply,hz] using hdd (components a y w)
  · have hm := (isOpen_extChartAt_source (I := M.model) a).mem_nhds
      (show c 0 ∈ (extChartAt M.model a).source by rwa [hz])
    filter_upwards [hi,hc hm] with q hq hmem
    simp only [Function.comp_apply,localLog,(extChartAt M.model a).left_inv hmem,hq,
      components,map_smul]
    rfl
  · simpa only [Function.comp_apply,hz] using hf

/-- A centered chart representation with all the metric dependence
factored through a smooth coefficient map. -/
structure Presentation (B : Logarithm M) (t₀ s : ℝ) (x : M) where
  P : Type
  [add : NormedAddCommGroup P]
  [space : NormedSpace ℝ P]
  [complete : CompleteSpace P]
  k : ℝ × M → P
  F : P × Model M → Model M
  coeff : ∀ᶠ p in 𝓝 (s,x), p.1 ∈ Icc 0 t₀ →
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, P) ∞ k (Icc 0 t₀ ×ˢ univ) p
  smooth : ∀ᶠ p in 𝓝 (k (s,x),extChartAt M.model x x), ContDiffAt ℝ ∞ F p
  vertical : ∀ v, fderiv ℝ F (k (s,x),extChartAt M.model x x) (0,v) = v
  represents : ∀ᶠ p : (ℝ × M) × M in 𝓝 ((s,x),x), p.1.1 ∈ Icc 0 t₀ →
    components x p.1.2 (B p.1.1 p.1.2 p.2) = F (k p.1,extChartAt M.model x p.2)

attribute [instance] Presentation.add Presentation.space Presentation.complete

variable {s : ℝ} {x : M} {B : Logarithm M}

theorem Presentation.injective (D : Presentation B t₀ s x) (hs : s ∈ Icc 0 t₀) :
    ∃ V ∈ 𝓝 x, ∀ᶠ p : ℝ × M in 𝓝 (s,x),
      p.1 ∈ Icc 0 t₀ → InjOn (B p.1 p.2) V := by
  let e := extChartAt M.model x
  obtain ⟨G,_,hG,_⟩ := parameter_inverse D.F _ D.smooth D.vertical
  obtain ⟨U,hU,W,hW,huw⟩ := mem_nhds_prod_iff.mp hG
  obtain ⟨J,hJ,V,hV,hjv⟩ := mem_nhds_prod_iff.mp D.represents
  have hc := (D.coeff.self_of_nhds hs).continuousWithinAt
  have he : ContinuousAt e x := continuousAt_extChartAt x
  have ho : e.source ∈ 𝓝 x := (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
  refine ⟨V ∩ e ⁻¹' W ∩ e.source, inter_mem (inter_mem hV (he hW)) ho,?_⟩
  obtain ⟨N,hN,hnu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hc hU)
  filter_upwards [hJ,hN] with p hp hn
  intro ht
  have hu : D.k p ∈ U := hnu ⟨hn,ht,mem_univ _⟩
  intro y hy z hz eq
  have h1 := hjv (show (p,y) ∈ J ×ˢ V from ⟨hp,hy.1.1⟩) ht
  have h2 := hjv (show (p,z) ∈ J ×ˢ V from ⟨hp,hz.1.1⟩) ht
  have h3 : D.F (D.k p,e y) = D.F (D.k p,e z) :=
    h1.symm.trans ((congrArg (components x p.2) eq).trans h2)
  have gy : G (D.k p,D.F (D.k p,e y)) = e y :=
    huw (show (D.k p,e y) ∈ U ×ˢ W from ⟨hu,hy.1.2⟩)
  rw [h3] at gy
  exact e.injOn hy.2 hz.2 (gy.symm.trans (huw (show (D.k p,e z) ∈ U ×ˢ W from ⟨hu,hz.1.2⟩)))

abbrev VecDomain (M : Manifold) (t₀ : ℝ) :=
  (Icc 0 t₀ ×ˢ (univ : Set M)) ×ˢ (univ : Set (Model M))

theorem Presentation.lift (D : Presentation B t₀ s x) (h : Closed M) (hs : s ∈ Icc 0 t₀)
    (hz : B s x x = 0) (A : Addition M)
    (ha : ∀ᶠ p : (M × M) × ℝ in 𝓝 ((x,x),s), p.2 ∈ Icc 0 t₀ →
        A p.2 p.1.1 (B p.2 p.1.1 p.1.2) = p.1.2) :
    ∃ G : D.P × Model M → Model M,
    ∀ᶠ p : (ℝ × M) × Model M in 𝓝[VecDomain M t₀] ((s,x),0),
      let y := p.1.2
      let v := inFrame x y p.2
      let q := (D.k p.1,p.2)
      let z := (extChartAt M.model x).symm (G q)
      A p.1.1 y v = z ∧ B p.1.1 y z = v ∧
      ContDiffAt ℝ ∞ G q ∧
      ContMDiffAt 𝓘(ℝ, Model M) M.model ∞ (extChartAt M.model x).symm (G q) := by
  let e := extChartAt M.model x
  have h0 : D.F (D.k (s,x),e x) = 0 := by
    have eq := D.represents.self_of_nhds hs
    change components x x (B s x x) = D.F (D.k (s,x),e x) at eq
    rw [hz] at eq
    exact eq.symm.trans (map_zero _)
  obtain ⟨G,hG,_,hr⟩ := parameter_inverse D.F _ D.smooth D.vertical
  change G (D.k (s,x),D.F (D.k (s,x),e x)) = e x at hG
  change ∀ᶠ y in 𝓝 (D.k (s,x),D.F (D.k (s,x),e x)), _ at hr
  rw [h0] at hr hG
  refine ⟨G,?_⟩
  let L := 𝓝[VecDomain M t₀] ((s,x),0)
  have hfst : Tendsto Prod.fst L (𝓝[Icc 0 t₀ ×ˢ (univ : Set M)] (s,x)) :=
    continuousAt_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hp => hp.1)
  have hq := ((D.coeff.self_of_nhds hs).continuousWithinAt.tendsto.comp hfst).prodMk_nhds
    (show Tendsto Prod.snd L (𝓝 (0 : Model M)) from continuousAt_snd.continuousWithinAt)
  have hg := hr.self_of_nhds.2.continuousAt.tendsto.comp hq
  rw [hG] at hg
  have hy : M.model.IsInteriorPoint x := by
    apply (M.model.isInteriorPoint_or_isBoundaryPoint x).resolve_right
    change x ∉ M.model.boundary M
    simp [h.2]
  have ht : e x ∈ interior e.target := M.model.isInteriorPoint_iff.mp hy
  have he : ContinuousAt e.symm (e x) := continuousAt_extChartAt_symm x
  have htend := he.tendsto.comp hg
  rw [e.left_inv (mem_extChartAt_source x)] at htend
  have hp := hfst.mono_right nhdsWithin_le_nhds
  have hrep := (hp.prodMk_nhds htend).eventually D.represents
  have hx := (continuousAt_snd.tendsto.comp hp)
  have ha' := ((hx.prodMk_nhds htend).prodMk_nhds (continuousAt_fst.tendsto.comp hp)).eventually ha
  filter_upwards [hq.eventually hr,hg (isOpen_interior.mem_nhds ht),hrep,ha',
    hx ((isOpen_extChartAt_source (I := M.model) x).mem_nhds (mem_extChartAt_source x)),
    self_mem_nhdsWithin] with p hp' ht' hr' ha'' hy' hm
  let q := (D.k p.1,p.2)
  let z := e.symm (G q)
  change G q ∈ interior e.target at ht'
  have heq : components x p.1.2 (B p.1.1 p.1.2 z) = D.F (D.k p.1,e z) := hr' hm.1.1
  rw [show e z = G q from e.right_inv (interior_subset ht')] at heq
  have hb : B p.1.1 p.1.2 z = inFrame x p.1.2 p.2 := by
    have hcomp : components x p.1.2 (B p.1.1 p.1.2 z) = p.2 := heq.trans hp'.1
    rw [← hcomp]
    exact (decompose (show p.1.2 ∈ e.source from hy') _).symm
  have hA : A p.1.1 p.1.2 (B p.1.1 p.1.2 z) = z := ha'' hm.1.1
  rw [hb] at hA
  exact ⟨hA,hb,hp'.2,(contMDiffOn_extChartAt_symm x).contMDiffAt
    (mem_interior_iff_mem_nhds.mp ht')⟩

open IndexGeometry.GEO12.TensorCalculus

theorem change_frame {a b y : M} (ha : y ∈ (extChartAt M.model a).source)
    (hb : y ∈ (extChartAt M.model b).source) (v : Model M) :
    ContMDiffAt (M.model.prod 𝓘(ℝ, Model M)) 𝓘(ℝ, Model M) ∞
      (fun q : M × Model M => components a q.1 (inFrame b q.1 q.2)) (y,v) := by
  let U := (extChartAt M.model a).source ∩ (extChartAt M.model b).source
  have ho : IsOpen U := (isOpen_extChartAt_source a).inter (isOpen_extChartAt_source b)
  apply contMDiffAt_pi_module_iff.mpr
  intro i
  change ContMDiffAt _ _ _ (fun q : M × Model M => coframe a i q.1 (inFrame b q.1 q.2)) _
  simp only [inFrame,map_sum,map_smul,smul_eq_mul]
  apply ContMDiffAt.sum
  intro j _
  have hf : VectorFieldOn M U (coordField b j) :=
    (Transport.Native.extend_smooth b (basis b j)).mono inter_subset_right
  have hg := (coframe_smooth (x := a) i U ho inter_subset_left _ hf).contMDiffAt
    (ho.mem_nhds (show y ∈ U from ⟨ha,hb⟩))
  exact (((ContinuousLinearMap.proj j : Model M →L[ℝ] ℝ).contMDiff.contMDiffAt.comp
    (y,v) contMDiffAt_snd).mul (hg.comp (y,v) contMDiffAt_fst))

set_option maxHeartbeats 900000 in
theorem Presentation.regular (D : Presentation B t₀ s x) (h : Closed M) (hs : s ∈ Icc 0 t₀)
    (hz : B s x x = 0) (A : Addition M)
    (ha : ∀ᶠ p : (M × M) × ℝ in 𝓝 ((x,x),s), p.2 ∈ Icc 0 t₀ →
        A p.2 p.1.1 (B p.2 p.1.1 p.1.2) = p.1.2) :
    ∀ᶠ p : (ℝ × M) × Model M in 𝓝 ((s,x),0), p.1.1 ∈ Icc 0 t₀ →
      let v := inFrame x p.1.2 p.2
      B p.1.1 p.1.2 (A p.1.1 p.1.2 v) = v ∧ SmoothAtVector t₀ A p.1.1 p.1.2 v := by
  obtain ⟨G,hG⟩ := D.lift h hs hz A ha
  have hh := eventually_eventually_nhdsWithin.mpr hG
  have hU := (isOpen_extChartAt_source (I := M.model) x).mem_nhds (mem_extChartAt_source x)
  rw [eventually_nhdsWithin_iff] at hh hG
  filter_upwards [hh,hG,continuousAt_fst D.coeff,
    (continuousAt_snd.comp continuousAt_fst) hU] with p hnear hp hk hy
  intro ht
  have hm : p ∈ VecDomain M t₀ := ⟨⟨ht,mem_univ _⟩,mem_univ _⟩
  obtain ⟨he,hb,hg,he'⟩ := hp hm
  refine ⟨he ▸ hb,?_⟩
  intro a hya u hu
  change p.1.2 ∈ (extChartAt M.model x).source at hy
  let r := (p.1.1,p.1.2,u)
  let S := Icc 0 t₀ ×ˢ (univ : Set (M × Model M))
  let I := 𝓘(ℝ, ℝ).prod (M.model.prod 𝓘(ℝ, Model M))
  let base := fun t : ℝ × M × Model M => (t.1,t.2.1)
  let vec := fun t : ℝ × M × Model M => components x t.2.1 (inFrame a t.2.1 t.2.2)
  have hbase : ContMDiffWithinAt I (𝓘(ℝ, ℝ).prod M.model) ∞ base S r :=
    contMDiffWithinAt_fst.prodMk contMDiffWithinAt_snd.fst
  have hvec : ContMDiffWithinAt I 𝓘(ℝ, Model M) ∞ vec S r :=
    (change_frame hy hya u).comp_contMDiffWithinAt r contMDiffWithinAt_snd
  have heq : vec r = p.2 := by
    change components x p.1.2 (inFrame a p.1.2 u) = p.2
    rw [hu,components_frame hy]
  have hk' := (hk ht).comp r hbase (fun _ hm => And.intro hm.1 (mem_univ _))
  have hf : ContMDiffAt 𝓘(ℝ, D.P × Model M) M.model ∞
      ((extChartAt M.model x).symm ∘ G) (D.k (base r),vec r) := by
    rw [heq]
    exact he'.comp _ hg.contMDiffAt
  apply (hf.comp_contMDiffWithinAt r (hk'.prodMk_space hvec)).congr_of_eventuallyEq_of_mem
    _ (show r ∈ S from ⟨ht,mem_univ _⟩)
  have hq := hbase.continuousWithinAt.tendsto.prodMk_nhds hvec.continuousWithinAt.tendsto
  rw [heq] at hq
  have hq' : Tendsto (fun t => (base t,vec t)) (𝓝[S] r) (𝓝[VecDomain M t₀] p) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq
      (eventually_mem_nhdsWithin.mono fun _ hm => ⟨⟨hm.1,mem_univ _⟩,mem_univ _⟩)
  have hxy : ContinuousWithinAt (fun t : ℝ × M × Model M => t.2.1) S r :=
    continuousWithinAt_snd.fst
  filter_upwards [hq'.eventually (hnear hm),hxy ((isOpen_extChartAt_source x).mem_nhds hy)]
    with t ht' hy'
  have hh' : A t.1 t.2.1 (inFrame x t.2.1 (vec t)) =
      (extChartAt M.model x).symm (G (D.k (base t),vec t)) := ht'.1
  unfold vec at hh'
  rw [show inFrame x t.2.1 (components x t.2.1 (inFrame a t.2.1 t.2.2)) = _ from
    decompose (show t.2.1 ∈ (extChartAt M.model x).source from hy') _] at hh'
  exact hh'

def LogJet (h : RiemannianMetric M) (B : Logarithm M) (s : ℝ) (x : M) :=
  ∀ a : M, x ∈ (extChartAt M.model a).source →
    let f := localLog B s a x
    let z := extChartAt M.model a x
    ContDiffAt ℝ ∞ f z ∧ (∀ v, fderiv ℝ f z v = v) ∧
      (∀ v, fderiv ℝ (fderiv ℝ f) z v v = gamma h a x v)

theorem jet_of_regular (k : RiemannianMetric M) (hs : s ∈ Icc 0 t₀)
    (hb : LogJet k B s x) (A : Addition M) (ha : A s x 0 = x)
    (hr : ∀ᶠ p : (ℝ × M) × Model M in 𝓝 ((s,x),0), p.1.1 ∈ Icc 0 t₀ →
      let v := inFrame x p.1.2 p.2
      B p.1.1 p.1.2 (A p.1.1 p.1.2 v) = v ∧ SmoothAtVector t₀ A p.1.1 p.1.2 v)
    (w : Tangent M x) : RadialJet k x w (fun q : ℝ => A s x (q • w)) := by
  have hx := mem_extChartAt_source (I := M.model) x
  let v := components x x w
  have hq (q : ℝ) : inFrame x x (q • v) = q • w := by
    rw [show q • v = components x x (q • w) from (map_smul _ q w).symm]
    exact decompose hx _
  have hsm := (hr.self_of_nhds hs).2 x hx 0 rfl
  let F := fun q : ℝ => (s,x,q • v)
  have hf : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (M.model.prod 𝓘(ℝ, Model M))) ∞ F 0 :=
    contMDiffAt_const.prodMk (contMDiffAt_const.prodMk
      ((show ContDiffAt ℝ ∞ (fun q : ℝ => q • v) 0 by fun_prop).contMDiffAt))
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) M.model ∞ (fun q : ℝ => A s x (q • w)) 0 := by
    rw [← contMDiffWithinAt_univ]
    have e : (s,x,(0 : Model M)) = F 0 := by simp [F]
    change ContMDiffWithinAt _ _ _ _ _ (s,x,(0 : Model M)) at hsm
    rw [e] at hsm
    have hh := hsm.comp 0 hf.contMDiffWithinAt
      (show MapsTo F univ (Icc 0 t₀ ×ˢ univ) from fun _ _ => ⟨hs,mem_univ _⟩)
    simpa only [Function.comp_def,F,hq] using hh
  refine radial_of_inverse k B s x w _ hc.continuousAt (by simpa using ha) ?_ ?_ hb
  · have ht : Tendsto (fun q : ℝ => ((s,x),q • v)) (𝓝 0) (𝓝 ((s,x),0)) := by
      simpa using (show Continuous (fun q : ℝ => ((s,x),q • v)) by fun_prop).continuousAt
        (x := 0) |>.tendsto
    filter_upwards [ht.eventually hr] with q hq'
    simpa only [hq] using (hq' hs).1
  · intro a hax
    have hmem : A s x ((0 : ℝ) • w) ∈ (extChartAt M.model a).source := by simpa [ha] using hax
    exact contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' (I := M.model)
      (by simpa using hmem)).comp 0 hc)

set_option maxHeartbeats 900000 in
theorem Presentation.pair (D : Presentation B t₀ s x) (hs : s ∈ Icc 0 t₀) :
    ∀ᶠ p : (M × M) × ℝ in 𝓝 ((x,x),s), p.2 ∈ Icc 0 t₀ →
      SmoothAtPair t₀ B p.2 p.1.1 p.1.2 := by
  let S := Icc 0 t₀ ×ˢ (univ : Set (M × M))
  let I := 𝓘(ℝ, ℝ).prod (M.model.prod M.model)
  let r := (s,x,x)
  let base := fun p : ℝ × M × M => (p.1,p.2.1)
  let z := fun p : ℝ × M × M => p.2.2
  let e := extChartAt M.model x
  let q := fun p : ℝ × M × M => (D.k (base p),e (z p))
  have hbase (p) : ContMDiffWithinAt I (𝓘(ℝ, ℝ).prod M.model) ∞ base S p :=
    contMDiffWithinAt_fst.prodMk contMDiffWithinAt_snd.fst
  have hq (p) (hk : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ,D.P) ∞
      D.k (Icc 0 t₀ ×ˢ univ) (base p)) (hz : z p ∈ e.source) :
      ContMDiffWithinAt I 𝓘(ℝ,D.P × Model M) ∞ q S p := by
    have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ e (z p) :=
      contMDiffAt_extChartAt' (by simpa [e] using hz)
    exact (hk.comp p (hbase p) (fun _ ht => And.intro ht.1 (mem_univ _))).prodMk_space
      (he.comp_contMDiffWithinAt p contMDiffWithinAt_snd.snd)
  have hsm := (hq r (D.coeff.self_of_nhds hs) (mem_extChartAt_source x)).continuousWithinAt
    |>.tendsto.eventually D.smooth
  rw [eventually_nhdsWithin_iff] at hsm
  have ho : e.source ∈ 𝓝 x := (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
  have hh : ∀ᶠ p in 𝓝 r, p.1 ∈ Icc 0 t₀ → SmoothAtPair t₀ B p.1 p.2.1 p.2.2 := by
    have hc : Continuous base := by unfold base; fun_prop
    have hz : Continuous z := by unfold z; fun_prop
    have he := ((hc.prodMk hz).continuousAt (x := r)).eventually D.represents
    filter_upwards [hsm,hc.continuousAt.eventually D.coeff,hz.continuousAt ho,
      (continuousAt_snd.comp continuousAt_snd) ho, (continuousAt_fst.comp continuousAt_snd) ho,
      eventually_eventually_nhds.mpr he] with p hf hk hzp _ hy hp
    intro ht a ha
    have hm : p ∈ S := ⟨ht,mem_univ _⟩
    change p.2.1 ∈ e.source at hy
    have hF := (hf hm).contMDiffAt.comp_contMDiffWithinAt p (hq p (hk ht) hzp)
    have hY : ContMDiffWithinAt I M.model ∞ (fun p : ℝ × M × M => p.2.1) S p :=
      contMDiffWithinAt_snd.fst
    apply ((change_frame ha hy _).comp_contMDiffWithinAt p
      (hY.prodMk hF)).congr_of_eventuallyEq_of_mem _ hm
    filter_upwards [hp.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
      hY.continuousWithinAt ((isOpen_extChartAt_source x).mem_nhds hy)] with t he' ht' hy'
    have htq : components x t.2.1 (B t.1 t.2.1 t.2.2) = D.F (q t) := he' ht'.1
    change components a t.2.1 _ = components a t.2.1 (inFrame x t.2.1 (D.F (q t)))
    rw [← htq]
    exact congrArg (components a t.2.1) (decompose (show t.2.1 ∈ e.source from hy') _).symm
  have ht : Tendsto Prod.swap (𝓝 ((x,x),s)) (𝓝 r) := continuous_swap.continuousAt
  filter_upwards [ht.eventually hh] with p hp using hp

theorem small_log (hg : SmoothMetrics g (Ico 0 T)) (ht : t₀ ∈ Ico 0 T)
    (hb : SmoothAtPair t₀ B s x x) (hz : B s x x = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ p : (M × M) × ℝ in 𝓝 ((x,x),s), p.2 ∈ Icc 0 t₀ →
      (g t₀).g p.1.1 (B p.2 p.1.1 p.1.2) (B p.2 p.1.1 p.1.2) < ρ := by
  have hx := mem_extChartAt_source (I := M.model) x
  let S := Icc 0 t₀ ×ˢ (univ : Set (M × M))
  let L := 𝓝[S] (s,x,x)
  have hy : Tendsto (fun t : ℝ × M × M => t.2.1) L (𝓝 x) :=
    continuousAt_snd.fst.continuousWithinAt
  have hc := (hb x hx).continuousWithinAt.tendsto
  have hq := (tendsto_const_nhds (x := t₀) |>.prodMk_nhds hy).prodMk_nhds hc
  have ho := hy ((isOpen_extChartAt_source x).mem_nhds hx)
  have hm := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (s := ((Ico 0 T ×ˢ (extChartAt M.model x).source) ×ˢ (univ : Set (Model M)))) _ hq
    (Filter.Eventually.mono ho fun _ h => ⟨⟨ht,h⟩,mem_univ _⟩)
  have hcont := (continuousOn_coordQuad hg x _
    (show ((t₀,x),components x x (B s x x)) ∈ _ from ⟨⟨ht,hx⟩,mem_univ _⟩)).tendsto.comp hm
  have hlt : coordQuad (g t₀) x x (components x x (B s x x)) < ρ := by
    rw [coordQuad_components _ hx,hz]
    simpa using hρ
  have he : ∀ᶠ p : ℝ × M × M in L, (g t₀).g p.2.1 (B p.1 p.2.1 p.2.2) (B p.1 p.2.1 p.2.2) < ρ := by
    filter_upwards [hcont (Iio_mem_nhds hlt),ho] with p hp hp'
    change coordQuad (g t₀) x p.2.1 (components x p.2.1 (B p.1 p.2.1 p.2.2)) < ρ at hp
    rwa [coordQuad_components _ (show p.2.1 ∈ (extChartAt M.model x).source from hp')] at hp
  unfold L at he
  rw [eventually_nhdsWithin_iff] at he
  have hs : Tendsto Prod.swap (𝓝 ((x,x),s)) (𝓝 (s,x,x)) := continuous_swap.continuousAt
  filter_upwards [hs.eventually he] with p hp using fun ht => hp ⟨ht,mem_univ _⟩

theorem of_presentation (h : Closed M) (hg : SmoothMetrics g (Ico 0 T))
    (ht : t₀ ∈ Ico 0 T) (B : Logarithm M)
    (hz : ∀ s ∈ Icc 0 t₀, ∀ y, B s y y = 0)
    (hp : ∀ s ∈ Icc 0 t₀, ∀ x, Nonempty (Presentation B t₀ s x))
    (hj : ∀ s ∈ Icc 0 t₀, ∀ x, LogJet (g s) B s x) :
    ∃ A ρ, AdditionData g t₀ A B ρ := by
  apply of_local_log h hg ht B hz
  · exact fun s hs x => (hp s hs x).some.injective hs
  · intro s hs x ρ hρ
    have he := (hp s hs x).some.pair hs
    have hb := small_log hg ht (he.self_of_nhds hs) (hz s hs x) hρ
    filter_upwards [he,hb] with p h₁ h₂ using fun hu => ⟨h₂ hu,h₁ hu⟩
  · intro A s hs x ha
    have hr := (hp s hs x).some.regular h hs (hz s hs x) A ha
    have he : A s x (B s x x) = x := ha.self_of_nhds hs
    rw [hz s hs x] at he
    exact ⟨jet_of_regular _ hs (hj s hs x) A he hr,hr⟩

section Separated
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- A kernel expressible near the diagonal as a smooth function of
coefficients at the first point and coordinates of the second point. -/
def Separated (t₀ s : ℝ) (x : M) (f : (ℝ × M) × M → E) : Prop :=
  ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P) (_ : CompleteSpace P)
    (k : ℝ × M → P) (F : P × Model M → E),
    (∀ᶠ p in 𝓝 (s,x), p.1 ∈ Icc 0 t₀ →
      ContMDiffWithinAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ,P) ∞ k (Icc 0 t₀ ×ˢ univ) p) ∧
    (∀ᶠ p in 𝓝 (k (s,x),extChartAt M.model x x), ContDiffAt ℝ ∞ F p) ∧
    ∀ᶠ p : (ℝ × M) × M in 𝓝 ((s,x),x), p.1.1 ∈ Icc 0 t₀ →
      f p = F (k p.1,extChartAt M.model x p.2)

theorem Separated.congr {f g : (ℝ × M) × M → E} (hf : Separated t₀ s x f)
    (he : ∀ᶠ p in 𝓝 ((s,x),x), p.1.1 ∈ Icc 0 t₀ → g p = f p) :
    Separated t₀ s x g := by
  obtain ⟨P,i,j,l,k,F,hk,hF,h⟩ := hf
  refine ⟨P,i,j,l,k,F,hk,hF,?_⟩
  filter_upwards [he,h] with p h₁ h₂ using fun ht => (h₁ ht).trans (h₂ ht)

theorem Separated.coeff [CompleteSpace E] {k : ℝ × M → E}
    (hk : ∀ᶠ p in 𝓝 (s,x), p.1 ∈ Icc 0 t₀ →
      ContMDiffWithinAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ,E) ∞ k (Icc 0 t₀ ×ˢ univ) p) :
    Separated t₀ s x (fun p => k p.1) :=
  ⟨E, inferInstance, inferInstance, inferInstance,k,Prod.fst,hk,
    Eventually.of_forall fun _ => contDiffAt_fst,Eventually.of_forall fun _ _ => rfl⟩

theorem Separated.const (c : E) : Separated t₀ s x (fun _ => c) :=
  ⟨ℝ,inferInstance,inferInstance,inferInstance,fun _ => 0,fun _ => c,
    Eventually.of_forall fun _ _ => contMDiffWithinAt_const,
    Eventually.of_forall fun _ => contDiffAt_const,Eventually.of_forall fun _ _ => rfl⟩

variable {H R : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup R] [NormedSpace ℝ R]

theorem Separated.binary {f : (ℝ × M) × M → E} {g : (ℝ × M) × M → H}
    (hf : Separated t₀ s x f) (hg : Separated t₀ s x g)
    (b : E → H → R) (hb : ContDiff ℝ ∞ (fun p : E × H => b p.1 p.2)) :
    Separated t₀ s x (fun p => b (f p) (g p)) := by
  obtain ⟨P,_,_,_,k,F,hk,hF,hf⟩ := hf
  obtain ⟨Q,_,_,_,l,G,hl,hG,hg⟩ := hg
  refine ⟨P × Q,inferInstance,inferInstance,inferInstance,fun p => (k p,l p),
    fun p => b (F (p.1.1,p.2)) (G (p.1.2,p.2)),?_,?_,?_⟩
  · filter_upwards [hk,hl] with p hp hq using fun ht => (hp ht).prodMk_space (hq ht)
  · let a := fun p : (P × Q) × Model M => (p.1.1,p.2)
    let c := fun p : (P × Q) × Model M => (p.1.2,p.2)
    have ha : ContDiff ℝ ∞ a := by unfold a; fun_prop
    have hc : ContDiff ℝ ∞ c := by unfold c; fun_prop
    let r := ((k (s,x),l (s,x)),extChartAt M.model x x)
    filter_upwards [(ha.continuous.continuousAt (x := r)).eventually hF,
      (hc.continuous.continuousAt (x := r)).eventually hG] with p hp hq
    exact hb.contDiffAt.comp p ((hp.comp p ha.contDiffAt).prodMk (hq.comp p hc.contDiffAt))
  · filter_upwards [hf,hg] with p hp hq using fun ht => congrArg₂ b (hp ht) (hq ht)

theorem Separated.sum {ι : Type} (I : Finset ι) (f : ι → (ℝ × M) × M → E)
    (hf : ∀ i ∈ I, Separated t₀ s x (f i)) :
    Separated t₀ s x (fun p => ∑ i ∈ I, f i p) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (Separated.const (x := x) (s := s) (t₀ := t₀) (0 : E))
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (by simp)).binary (ih fun j hj => hf j (by simp [hj])) (· + ·)
      (contDiff_fst.add contDiff_snd)

end Separated

theorem chart_target {a y : M} (h : Closed M) (hy : y ∈ (extChartAt M.model a).source) :
    (extChartAt M.model a).target ∈ 𝓝 (extChartAt M.model a y) := by
  have hi : M.model.IsInteriorPoint y := by
    apply (M.model.isInteriorPoint_or_isBoundaryPoint y).resolve_right
    change y ∉ M.model.boundary M
    simp [h.2]
  exact mem_interior_iff_mem_nhds.mp ((M.model.isInteriorPoint_iff_of_mem_atlas
    (n := ∞) (by simp) (chart_mem_atlas _ a) (by simpa using hy)).mp hi)

theorem presentation_of_separated (h : Closed M) (hs : s ∈ Icc 0 t₀)
    (hf : Separated t₀ s x (fun p => components x p.1.2 (B p.1.1 p.1.2 p.2)))
    (hd : ∀ v, fderiv ℝ (localLog B s x x) (extChartAt M.model x x) v = v) :
    Nonempty (Presentation B t₀ s x) := by
  obtain ⟨P,i,j,l,k,F,hk,hF,hrep⟩ := hf
  refine ⟨⟨P,k,F,hk,hF,?_,hrep⟩⟩
  let e := extChartAt M.model x
  have hc : ContinuousAt e.symm (e x) := continuousAt_extChartAt_symm x
  have ht := tendsto_const_nhds (x := (s,x)) |>.prodMk_nhds hc.tendsto
  rw [e.left_inv (mem_extChartAt_source x)] at ht
  have he : localLog B s x x =ᶠ[𝓝 (e x)] F ∘ (fun u => (k (s,x),u)) := by
    filter_upwards [ht.eventually hrep,chart_target h (mem_extChartAt_source x)] with u hu hm
    exact (hu hs).trans (congrArg (fun z => F (k (s,x),z)) (e.right_inv hm))
  have hD := (hF.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp
    (e x) (hasFDerivAt_prodMk_right (k (s,x)) (e x))
  have eq := (hD.congr_of_eventuallyEq he).fderiv
  intro v
  have hv := hd v
  rw [eq] at hv
  exact hv

theorem Separated.spatial {f : M → ℝ} (h : Closed M)
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ f y) :
    Separated t₀ s x (fun p => f p.2) := by
  let e := extChartAt M.model x
  have hx := mem_extChartAt_source (I := M.model) x
  have hc : ContinuousAt e.symm (e x) := continuousAt_extChartAt_symm x
  have ht := hc.tendsto
  rw [e.left_inv hx] at ht
  have he : ∀ᶠ z in 𝓝 (e x), ContDiffAt ℝ ∞ (f ∘ e.symm) z := by
    filter_upwards [ht.eventually hf,isOpen_interior.mem_nhds
      (mem_interior_iff_mem_nhds.mpr (chart_target h hx))] with z hz hm
    exact contMDiffAt_iff_contDiffAt.mp
      (hz.comp z ((contMDiffOn_extChartAt_symm x).contMDiffAt
        (mem_interior_iff_mem_nhds.mp hm)))
  refine ⟨ℝ,inferInstance,inferInstance,inferInstance,fun _ => 0,
    (f ∘ e.symm) ∘ Prod.snd,Eventually.of_forall fun _ _ => contMDiffWithinAt_const,?_,?_⟩
  · filter_upwards [continuousAt_snd he] with p hp using ContDiffAt.comp (g := f ∘ e.symm) (f := Prod.snd) p hp contDiffAt_snd
  · filter_upwards [continuousAt_snd ((isOpen_extChartAt_source x).mem_nhds hx)] with p hp
    exact fun _ => congrArg f (e.left_inv hp).symm

theorem Separated.base {f : M → ℝ}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ f y) :
    Separated t₀ s x (fun p => f p.1.2) := by
  apply Separated.coeff (k := fun p => f p.2)
  filter_upwards [continuousAt_snd hf] with p hp
  exact fun _ => hp.comp_contMDiffWithinAt p contMDiffWithinAt_snd

theorem Separated.mul {f g : (ℝ × M) × M → ℝ} (hf : Separated t₀ s x f)
    (hg : Separated t₀ s x g) : Separated t₀ s x (fun p => f p * g p) :=
  hf.binary hg (· * ·) (contDiff_fst.mul contDiff_snd)

theorem Separated.add {f g : (ℝ × M) × M → ℝ} (hf : Separated t₀ s x f)
    (hg : Separated t₀ s x g) : Separated t₀ s x (fun p => f p + g p) :=
  hf.binary hg (· + ·) (contDiff_fst.add contDiff_snd)

theorem Separated.model {f : (ℝ × M) × M → Model M}
    (hf : ∀ i, Separated t₀ s x (fun p => f p i)) : Separated t₀ s x f := by
  let b := Pi.basisFun ℝ (Fin M.dim)
  apply (Separated.sum Finset.univ (fun i p => f p i • b i)
    (fun i _ => (hf i).binary (Separated.const (b i)) (· • ·)
      (contDiff_fst.smul contDiff_snd))).congr
  exact Eventually.of_forall fun p _ => (b.sum_repr (f p)).symm

def delta (a y z : M) : Model M := extChartAt M.model a z - extChartAt M.model a y

def corrected (h : RiemannianMetric M) (a y z : M) : Tangent M y :=
  inFrame a y (delta a y z + (1/2 : ℝ) • gamma h a y (delta a y z))

@[simp] theorem corrected_self (h : RiemannianMetric M) (a y : M) :
    corrected h a y y = 0 := by
  simp [corrected,delta,gamma,inFrame]

theorem separated_symbol (hg : SmoothMetrics g (Ico 0 T)) (ht : t₀ < T)
    {a : M} (ha : x ∈ (extChartAt M.model a).source) (i j k : Fin M.dim) :
    Separated t₀ s x (fun p => components a p.1.2
      (nabla (g p.1.1) (coordField a i) (coordField a j) p.1.2) k) := by
  let U := (extChartAt M.model a).source
  have ho : IsOpen U := isOpen_extChartAt_source a
  have hf (l) : VectorFieldOn M U (coordField a l) := Transport.Native.extend_smooth a _
  have hc := ConnectionTimeDerivative.connectionSmooth (convex_Ico _ _) hg ho (hf i) (hf j) a k
  apply Separated.coeff (k := fun p : ℝ × M => components a p.2
    (nabla (g p.1) (coordField a i) (coordField a j) p.2) k)
  filter_upwards [continuousAt_snd (ho.mem_nhds ha)] with p hp
  intro hs
  apply (hc p ⟨⟨hs.1,hs.2.trans_lt ht⟩,hp,hp⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,continuousWithinAt_snd (ho.mem_nhds hp)] with q hq h
  exact ⟨⟨hq.1.1,hq.1.2.trans_lt ht⟩,h,h⟩

theorem separated_delta (h : Closed M) {a : M} (ha : x ∈ (extChartAt M.model a).source)
    (i : Fin M.dim) : Separated t₀ s x (fun p => delta a p.1.2 p.2 i) := by
  have hf : ∀ᶠ y in 𝓝 x, ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ (fun z => extChartAt M.model a z i) y := by
    filter_upwards [(isOpen_extChartAt_source a).mem_nhds ha] with y hy
    have he : ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ (extChartAt M.model a) y :=
      contMDiffAt_extChartAt' (by simpa using hy)
    exact (ContinuousLinearMap.proj i : Model M →L[ℝ] ℝ).contMDiff.contMDiffAt.comp y he
  exact (Separated.spatial h hf).binary (Separated.base hf) (· - ·)
    (contDiff_fst.sub contDiff_snd)

theorem components_inFrame (a b y : M) (u : Model M) (k : Fin M.dim) :
    components a y (inFrame b y u) k = ∑ i, u i * components a y (coordField b i y) k := by
  unfold inFrame components
  rw [map_sum]
  simp only [map_smul]
  change (∑ i, u i • components a y (coordField b i y)) k = _
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => rfl

theorem separated_corrected (h : Closed M) (hg : SmoothMetrics g (Ico 0 T))
    (ht : t₀ < T) {a : M} (ha : x ∈ (extChartAt M.model a).source) :
    Separated t₀ s x (fun p => components x p.1.2 (corrected (g p.1.1) a p.1.2 p.2)) := by
  have hd := separated_delta (s := s) (t₀ := t₀) h ha
  have hs := separated_symbol (s := s) hg ht ha
  apply Separated.model
  intro k
  simp only [corrected,components_inFrame,
    Pi.smul_apply,smul_eq_mul,Pi.add_apply,gamma]
  apply Separated.sum
  intro i _
  apply Separated.mul
  · apply (hd i).add
    apply (Separated.const _).mul
    apply Separated.sum
    intro j _
    apply Separated.mul _ (hd j)
    apply Separated.sum
    exact fun l _ => (hs j l i).mul (hd l)
  · let U := (extChartAt M.model x).source ∩ (extChartAt M.model a).source
    have ho : IsOpen U := (isOpen_extChartAt_source x).inter (isOpen_extChartAt_source a)
    have hf : VectorFieldOn M U (coordField a i) :=
      (Transport.Native.extend_smooth a (basis a i)).mono inter_subset_right
    apply Separated.base (f := fun y => coframe x k y (coordField a i y))
    filter_upwards [ho.mem_nhds (show x ∈ U from ⟨mem_extChartAt_source x,ha⟩)] with y hy
    exact (coframe_smooth k U ho inter_subset_left _ hf).contMDiffAt (ho.mem_nhds hy)

structure Weights (M : Manifold) where
  ι : Type
  [finite : Fintype ι]
  center : ι → M
  weight : ι → M → ℝ
  smooth : ∀ i, ContMDiff M.model 𝓘(ℝ,ℝ) ∞ (weight i)
  subord : ∀ i, tsupport (weight i) ⊆ (extChartAt M.model (center i)).source
  total : ∀ y, ∑ i, weight i y = 1

attribute [instance] Weights.finite

theorem weights (h : Closed M) : Nonempty (Weights M) := by
  let _ : CompactSpace M := h.1
  let U := fun x : M => (extChartAt M.model x).source
  have ho : ∀ x, IsOpen (U x) := fun x => isOpen_extChartAt_source x
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun y _ => mem_iUnion.mpr ⟨y,mem_extChartAt_source y⟩)
  have hc : (univ : Set M) ⊆ ⋃ i : t, U i := by
    intro x hx
    obtain ⟨y,hy⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hyt,hxy⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨⟨y,hyt⟩,hxy⟩
  obtain ⟨f,hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ
    (fun i : t => U i) (fun i => ho i) hc
  exact ⟨⟨↥t,Subtype.val,fun i => f i,fun i => (f i).contMDiff,hf,
    fun y => by simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (mem_univ y)⟩⟩

def Weights.log (W : Weights M) (g : ℝ → RiemannianMetric M) : Logarithm M :=
  fun s y z => ∑ i, W.weight i y • corrected (g s) (W.center i) y z

@[simp] theorem Weights.log_self (W : Weights M) (g : ℝ → RiemannianMetric M) (s : ℝ) (x : M) :
    W.log g s x x = 0 := by simp [Weights.log]

theorem Weights.separated (W : Weights M) (h : Closed M)
    (hg : SmoothMetrics g (Ico 0 T)) (ht : t₀ < T) (s : ℝ) (x : M) :
    Separated t₀ s x (fun p => components x p.1.2 (W.log g p.1.1 p.1.2 p.2)) := by
  unfold Weights.log components
  simp only [map_sum,map_smul]
  apply Separated.sum
  intro i _
  by_cases hx : x ∈ tsupport (W.weight i)
  · exact (Separated.base (f := W.weight i) (Eventually.of_forall fun y => W.smooth i y)).binary
      (separated_corrected h hg ht (W.subord i hx)) (· • ·) (contDiff_fst.smul contDiff_snd)
  · apply (Separated.const 0).congr
    have hz := notMem_tsupport_iff_eventuallyEq.mp hx
    filter_upwards [(continuousAt_snd.comp continuousAt_fst) hz] with p hp
    intro _
    change W.weight i p.1.2 = 0 at hp
    rw [hp,zero_smul]
    rfl

open IndexGeometry.GEO12.Transport.Native

def fixed (a : M) (v : Model M) : TangentField M := fun y => inFrame a y v

theorem smooth_fixed (a : M) (v : Model M) :
    VectorFieldOn M (extChartAt M.model a).source (fixed a v) := by
  intro y hy
  apply (extend_smooth a (inFrame a a v) y hy).congr
  · intro z hz
    have hi := isInvertible_mfderiv_extChartAt hz
    have he : fixed a v z = Geometry.extend a (inFrame a a v) z := by
      apply hi.injective
      change components a z (inFrame a z v) = components a z _
      rw [components_frame hz]
      exact (components_frame (mem_extChartAt_source a) v).symm.trans
        (hi.inverse_apply_eq.mp rfl)
    rw [he]
  · have hi := isInvertible_mfderiv_extChartAt hy
    have he : fixed a v y = Geometry.extend a (inFrame a a v) y := by
      apply hi.injective
      change components a y (inFrame a y v) = components a y _
      rw [components_frame hy]
      exact (components_frame (mem_extChartAt_source a) v).symm.trans
        (hi.inverse_apply_eq.mp rfl)
    rw [he]

theorem cov_frame (h : RiemannianMetric M) {a : M} {U : Set M} {X : TangentField M}
    (ho : IsOpen U) (hx : x ∈ U) (ha : x ∈ (extChartAt M.model a).source)
    (hX : VectorFieldOn M U X) (k : Fin M.dim) :
    covectorD h X (coframe a k) x (X x) =
      -gamma h a x (components a x (X x)) k := by
  let V := U ∩ (extChartAt M.model a).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source a)
  have hm : x ∈ V := ⟨hx,ha⟩
  have hc : CovectorFieldOn M V (coframe a k) :=
    fun W hw hwv => coframe_smooth k W hw (hwv.trans inter_subset_right)
  let u := components a x (X x)
  have he (j : Fin M.dim) : covectorD h X (coframe a k) x (coordField a j x) =
      -∑ i, components a x (nabla h (coordField a i) (coordField a j) x) k * u i := by
    have hj : VectorFieldOn M V (coordField a j) :=
      (extend_smooth a (basis a j)).mono inter_subset_right
    rw [covectorD_eval h hv hm hc (hX.mono inter_subset_left) hj]
    unfold dualD
    have eq : (fun y => coframe a k y (coordField a j y)) =ᶠ[𝓝 x]
        fun _ => if j = k then (1:ℝ) else 0 :=
      eventuallyEq_of_mem ((isOpen_extChartAt_source a).mem_nhds ha)
        (fun _ hy => coframe_basis hy k j)
    rw [d_congr eq]
    have e0 (r : ℝ) : d (fun _ : M => r) x (X x) = 0 := by simp [d,mfderiv_const]; rfl
    rw [e0,zero_sub]
    let L := (coframe a k x).comp (leviLinear h (diff_of_smooth hv hm hj))
    change -L (X x) = _
    congr 1
    conv_lhs => rw [← decompose ha (X x)]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl
  conv_lhs => rw [← decompose ha (X x)]
  rw [map_sum]
  simp only [map_smul,he,smul_eq_mul,mul_neg,Finset.sum_neg_distrib]
  unfold gamma
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [u]
  ring

theorem fixed_accel (h : RiemannianMetric M) {a : M}
    (ha : x ∈ (extChartAt M.model a).source) (v : Model M) :
    nabla h (fixed a v) (fixed a v) x = inFrame a x (gamma h a x v) := by
  have ho := isOpen_extChartAt_source (I := M.model) a
  have hf := smooth_fixed a v
  have hi := isInvertible_mfderiv_extChartAt ha
  apply hi.injective
  change components a x _ = components a x _
  rw [components_frame ha]
  ext k
  have he := cov_frame h ho ha ha hf k
  rw [covectorD_eval h ho ha (coframe_smooth k) hf hf] at he
  unfold dualD at he
  have hc : (fun y => coframe a k y (fixed a v y)) =ᶠ[𝓝 x] fun _ => v k :=
    eventuallyEq_of_mem (ho.mem_nhds ha) fun y hy => congrFun (components_frame hy v) k
  have h0 : d (fun _ : M => v k) x (fixed a v x) = 0 := by simp [d,mfderiv_const]; rfl
  rw [d_congr hc,h0,zero_sub,show components a x (fixed a v x) = v from
    components_frame ha v,neg_inj] at he
  exact he

structure Jet (f : ℝ → ℝ) (u v : ℝ) : Prop where
  near : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ f t
  first : HasDerivAt f u 0
  second : HasDerivAt (deriv f) v 0

namespace Jet
variable {f g : ℝ → ℝ} {u v w z : ℝ}

theorem congr (h : Jet f u v) {a b : ℝ} (hu : u = a) (hv : v = b) : Jet f a b :=
  hu ▸ hv ▸ h

theorem add (h : Jet f u v) (k : Jet g w z) : Jet (fun t => f t + g t) (u+w) (v+z) := by
  refine ⟨(h.near.and k.near).mono fun _ h => h.1.add h.2,h.first.add k.first,
    (h.second.add k.second).congr_of_eventuallyEq ?_⟩
  filter_upwards [h.near,k.near] with t ht kt
  exact (ht.hasDerivAt.add kt.hasDerivAt).deriv

theorem scale (h : Jet f u v) (c : ℝ) : Jet (fun t => c * f t) (c*u) (c*v) := by
  refine ⟨h.near.mono fun _ ht => ht.const_mul c,h.first.const_mul c,
    (h.second.const_mul c).congr_of_eventuallyEq ?_⟩
  filter_upwards [h.near] with t ht using (ht.hasDerivAt.const_mul c).deriv

theorem quad (h : Jet f u v) (k : Jet g w z) (hf : f 0 = 0) (hg : g 0 = 0) :
    Jet (fun t => f t * g t) 0 (2*u*w) := by
  refine ⟨(h.near.and k.near).mono fun _ h => h.1.mul h.2,
    (h.first.mul k.first).congr_deriv (by simp [hf,hg]),?_⟩
  have hd := (h.second.mul k.first).add (h.first.mul k.second)
  apply (hd.congr_deriv (show _ = 2*u*w by rw [hf,hg,h.first.deriv,k.first.deriv]; ring)).congr_of_eventuallyEq
  filter_upwards [h.near,k.near] with t ht kt using (ht.hasDerivAt.mul kt.hasDerivAt).deriv

theorem sum {ι : Type} (I : Finset ι) {F : ι → ℝ → ℝ} {U V : ι → ℝ}
    (h : ∀ i ∈ I, Jet (F i) (U i) (V i)) :
    Jet (fun t => ∑ i ∈ I, F i t) (∑ i ∈ I, U i) (∑ i ∈ I, V i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨Eventually.of_forall fun _ => differentiableAt_const _,hasDerivAt_const _ _,
      by simp; exact hasDerivAt_const _ _⟩
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))
end Jet

def line (a x : M) (v : Model M) (q : ℝ) : M :=
  (extChartAt M.model a).symm (extChartAt M.model a x + q • v)

theorem line_velocity (h : Closed M) {a : M} (ha : x ∈ (extChartAt M.model a).source)
    (v : Model M) :
    ∀ᶠ q : ℝ in 𝓝 0, ContMDiffAt 𝓘(ℝ,ℝ) M.model ∞ (line a x v) q ∧
      mfderiv 𝓘(ℝ,ℝ) M.model (line a x v) q (1:ℝ) = fixed a v (line a x v q) := by
  let e := extChartAt M.model a
  let l := fun q : ℝ => e x + q • v
  have hl : ContDiff ℝ ∞ l := by unfold l; fun_prop
  have ht : ∀ᶠ q in 𝓝 (0:ℝ), l q ∈ interior e.target :=
    hl.continuous.continuousAt (isOpen_interior.mem_nhds
      (by simpa only [l,zero_smul,zero_add,add_zero,e] using mem_interior_iff_mem_nhds.mpr (chart_target h ha)))
  filter_upwards [ht,eventually_eventually_nhds.mpr ht] with q hq hn
  have hc : ContMDiffAt 𝓘(ℝ,ℝ) M.model ∞ (line a x v) q :=
    ((contMDiffOn_extChartAt_symm a).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hq)).comp q hl.contMDiff.contMDiffAt
  refine ⟨hc,?_⟩
  have hm : line a x v q ∈ e.source := e.map_target (interior_subset hq)
  have he : e ∘ line a x v =ᶠ[𝓝 q] l :=
    hn.mono fun _ ht => e.right_inv (interior_subset ht)
  have hd : HasDerivAt (e ∘ line a x v) v q := by
    apply HasDerivAt.congr_of_eventuallyEq _ he
    simpa only [l,one_smul] using ((hasDerivAt_id' q).smul_const v).const_add (e x)
  have hf : MDifferentiableAt M.model 𝓘(ℝ,Model M) e (line a x v q) :=
    mdifferentiableAt_extChartAt (by simpa [e] using hm)
  have eq := mfderiv_comp q hf (hc.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at eq
  apply (isInvertible_mfderiv_extChartAt (show line a x v q ∈ (extChartAt M.model a).source from hm)).injective
  exact (congrArg (fun L => L (1:ℝ)) eq.symm).trans (hd.deriv.trans (components_frame hm v).symm)

theorem line_zero {a : M} (ha : x ∈ (extChartAt M.model a).source)
    (v : Model M) : line a x v 0 = x := by
  unfold line
  rw [zero_smul,add_zero,(extChartAt M.model a).left_inv ha]

theorem along_scalar {c : ℝ → M} {q : ℝ} {f : M → ℝ}
    (hc : ContMDiffAt 𝓘(ℝ,ℝ) M.model ∞ c q)
    (hf : ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ f (c q)) :
    HasDerivAt (fun t => f (c t)) (d f (c q) (mfderiv 𝓘(ℝ,ℝ) M.model c q (1:ℝ))) q := by
  have h := mfderiv_comp q (hf.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact ((contMDiffAt_iff_contDiffAt.mp (hf.comp q hc)).differentiableAt
    (by simp)).hasDerivAt.congr_deriv (congrArg (fun L => L (1:ℝ)) h)

theorem delta_jet (h : Closed M) (k : RiemannianMetric M) {a b : M}
    (ha : x ∈ (extChartAt M.model a).source) (hb : x ∈ (extChartAt M.model b).source)
    (v : Model M) (i : Fin M.dim) :
    let u := components b x (inFrame a x v)
    Jet (fun q => delta b x (line a x v q) i) (u i)
      (components b x (inFrame a x (gamma k a x v)) i - gamma k b x u i) := by
  intro u
  let c := line a x v
  let X := fixed a v
  let D := fun y => coframe b i y (X y)
  have h0 : c 0 = x := line_zero ha v
  have hvel := line_velocity h ha v
  have hc : ContMDiffAt 𝓘(ℝ,ℝ) M.model ∞ c 0 := hvel.self_of_nhds.1
  have hn := hc.continuousAt.tendsto
  rw [h0] at hn
  have hd : ∀ᶠ q in 𝓝 (0:ℝ), HasDerivAt (fun t => delta b x (c t) i) (D (c q)) q := by
    filter_upwards [hvel,hn ((isOpen_extChartAt_source b).mem_nhds hb)] with q hq hmem
    have hf : MDifferentiableAt M.model 𝓘(ℝ, Model M) (extChartAt M.model b) (c q) :=
      mdifferentiableAt_extChartAt (by simpa using (show c q ∈ (extChartAt M.model b).source from hmem))
    have eq := mfderiv_comp q hf (hq.1.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at eq
    have hder : HasDerivAt (extChartAt M.model b ∘ c) (components b (c q) (X (c q))) q := by
      have hm := hf.comp q (hq.1.mdifferentiableAt (by simp))
      apply (mdifferentiableAt_iff_differentiableAt.mp hm).hasDerivAt.congr_deriv
      exact (congrArg (fun L => L (1:ℝ)) eq).trans (congrArg (components b (c q)) hq.2)
    exact (hasDerivAt_pi.mp hder i).sub_const (extChartAt M.model b x i)
  refine ⟨hd.mono fun _ ht => ht.differentiableAt,?_,?_⟩
  · have hf := hd.self_of_nhds
    rw [h0] at hf
    exact hf
  · let U := (extChartAt M.model a).source ∩ (extChartAt M.model b).source
    have ho : IsOpen U := (isOpen_extChartAt_source a).inter (isOpen_extChartAt_source b)
    have hx : x ∈ U := ⟨ha,hb⟩
    have hX : VectorFieldOn M U X := (smooth_fixed a v).mono inter_subset_left
    have hco : CovectorFieldOn M U (coframe b i) :=
      fun V hv hvu => coframe_smooth i V hv (hvu.trans inter_subset_right)
    have hf : ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ D (c 0) := by
      rw [h0]
      exact (hco U ho Subset.rfl X hX).contMDiffAt (ho.mem_nhds hx)
    have hD := along_scalar hc hf
    have hv : mfderiv 𝓘(ℝ,ℝ) M.model c 0 (1:ℝ) = X (c 0) := hvel.self_of_nhds.2
    rw [hv,h0] at hD
    have he := cov_frame k ho hx hb hX i
    rw [covectorD_eval k ho hx hco hX hX] at he
    change d D x (X x) - coframe b i x (nabla k (fixed a v) (fixed a v) x) = -gamma k b x u i at he
    rw [fixed_accel k ha v] at he
    apply (hD.congr_deriv _).congr_of_eventuallyEq (hd.mono fun _ ht => ht.deriv)
    rw [sub_eq_iff_eq_add] at he
    exact he.trans ((add_comm _ _).trans (sub_eq_add_neg _ _).symm)

theorem gamma_jet (k : RiemannianMetric M) (b x : M)
    (f : ℝ → Model M) (u v : Model M) (hz : f 0 = 0)
    (hf : ∀ i, Jet (fun q => f q i) (u i) (v i)) (l : Fin M.dim) :
    Jet (fun q => gamma k b x (f q) l) 0 (2 * gamma k b x u l) := by
  let C := fun i j => components b x (nabla k (coordField b i) (coordField b j) x) l
  have h (i) := Jet.sum Finset.univ (fun j _ => (hf j).scale (C i j))
  have hh (i) := (h i).quad (hf i) (by simp [hz]) (by simp [hz])
  apply (Jet.sum Finset.univ (fun i _ => hh i)).congr
  · simp
  · unfold gamma
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_assoc _ _ _

theorem corrected_jet (h : Closed M) (k : RiemannianMetric M) {a b : M}
    (ha : x ∈ (extChartAt M.model a).source) (hb : x ∈ (extChartAt M.model b).source)
    (v : Model M) (i : Fin M.dim) :
    Jet (fun q => components a x (corrected k b x (line a x v q)) i)
      (v i) (gamma k a x v i) := by
  let u := components b x (inFrame a x v)
  let w := components b x (inFrame a x (gamma k a x v))
  let f := fun q => delta b x (line a x v q)
  have hd (j) : Jet (fun q => f q j) (u j) ((w - gamma k b x u) j) :=
    delta_jet h k ha hb v j
  have hg := gamma_jet k b x f u (w - gamma k b x u)
    (by simp [f,delta,line_zero ha]) hd
  have he (j) : Jet (fun q => f q j + (1/2 : ℝ) * gamma k b x (f q) j) (u j) (w j) :=
    ((hd j).add ((hg j).scale (1/2))).congr (by ring) (by rw [Pi.sub_apply]; ring)
  have hh (j) : Jet (fun q => (f q j + (1/2 : ℝ) * gamma k b x (f q) j) *
        components a x (coordField b j x) i)
      (u j * components a x (coordField b j x) i)
      (w j * components a x (coordField b j x) i) := by
    simpa only [mul_comm (components a x (coordField b j x) i)] using
      (he j).scale (components a x (coordField b j x) i)
  have eq (p : Model M) : (∑ j, components b x (inFrame a x p) j *
      components a x (coordField b j x) i) = p i := by
    rw [← components_inFrame,show inFrame b x (components b x (inFrame a x p)) = _
      from decompose hb (inFrame a x p),components_frame ha]
  simp only [corrected,components_inFrame,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact (Jet.sum Finset.univ (fun j _ => hh j)).congr (eq v) (eq _)

theorem Weights.jet (W : Weights M) (h : Closed M) (g : ℝ → RiemannianMetric M) (s : ℝ)
    {a : M} (ha : x ∈ (extChartAt M.model a).source) (v : Model M) (l : Fin M.dim) :
    Jet (fun q : ℝ => localLog (W.log g) s a x (extChartAt M.model a x + q • v) l)
      (v l) (gamma (g s) a x v l) := by
  let F := fun i q => W.weight i x * components a x
    (corrected (g s) (W.center i) x (line a x v q)) l
  have hj (i) : Jet (F i) (W.weight i x * v l) (W.weight i x * gamma (g s) a x v l) := by
    by_cases hi : x ∈ tsupport (W.weight i)
    · exact (corrected_jet h (g s) ha (W.subord i hi) v l).scale _
    · have hz : W.weight i x = 0 := notMem_tsupport_iff_eventuallyEq.mp hi |>.self_of_nhds
      simp only [F,hz,zero_mul]
      exact ⟨Eventually.of_forall fun _ => differentiableAt_const _,hasDerivAt_const _ _,
        by simp; exact hasDerivAt_const _ _⟩
  have he : (fun q : ℝ => localLog (W.log g) s a x (extChartAt M.model a x + q • v) l) =
      (fun q => ∑ i, F i q) := by
    funext q
    change coframe a l x (∑ i, W.weight i x • corrected (g s) (W.center i) x (line a x v q)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    rfl
  rw [he]
  apply (Jet.sum Finset.univ (fun i _ => hj i)).congr <;> rw [← Finset.sum_mul,W.total,one_mul]

theorem smooth_log_of_separated (h : Closed M) (hs : s ∈ Icc 0 t₀)
    (hf : Separated t₀ s x (fun p => components x p.1.2 (B p.1.1 p.1.2 p.2)))
    {a : M} (ha : x ∈ (extChartAt M.model a).source) :
    ContDiffAt ℝ ∞ (localLog B s a x) (extChartAt M.model a x) := by
  obtain ⟨P,_,_,_,k,F,_,hF,hrep⟩ := hf
  let e := extChartAt M.model a
  let z := e x
  have hx := mem_extChartAt_source (I := M.model) x
  have hc : ContMDiffAt 𝓘(ℝ, Model M) M.model ∞ e.symm z :=
    (contMDiffOn_extChartAt_symm a).contMDiffAt (chart_target h ha)
  have ht : Tendsto e.symm (𝓝 z) (𝓝 x) := by
    have ht := hc.continuousAt.tendsto
    rwa [show e.symm z = x from e.left_inv ha] at ht
  have hg : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (extChartAt M.model x) (e.symm z) := by
    rw [show e.symm z = x from e.left_inv ha]
    exact contMDiffAt_extChartAt' (by simp)
  let q := fun u => (k (s,x),extChartAt M.model x (e.symm u))
  have hq : ContDiffAt ℝ ∞ q z :=
    contDiffAt_const.prodMk (contMDiffAt_iff_contDiffAt.mp (hg.comp z hc))
  have hh : ContDiffAt ℝ ∞ F (q z) := by
    unfold q
    rw [show e.symm z = x from e.left_inv ha]
    exact hF.self_of_nhds
  have hr := (tendsto_const_nhds (x := (s,x)) |>.prodMk_nhds ht).eventually hrep
  have hL : ContDiffAt ℝ ∞ (fun u => components x x (B s x (e.symm u))) z := by
    apply (hh.comp z hq).congr_of_eventuallyEq
    exact hr.mono fun _ hu => hu hs
  have hR : ContMDiffAt 𝓘(ℝ, Model M) (M.model.prod 𝓘(ℝ, Model M)) ∞
      (fun u => (x,components x x (B s x (e.symm u)))) z :=
    contMDiffAt_const.prodMk hL.contMDiffAt
  apply (contMDiffAt_iff_contDiffAt.mp ((change_frame ha hx _).comp (f := fun u => (x,components x x (B s x (e.symm u)))) z hR)).congr_of_eventuallyEq
  exact Eventually.of_forall fun u =>
    congrArg (components a x) (decompose hx (B s x (e.symm u))).symm

theorem derivatives_of_jet {F : Model M → Model M} {z v w : Model M}
    (hf : ContDiffAt ℝ ∞ F z)
    (hj : ∀ i, Jet (fun q : ℝ => F (z + q • v) i) (v i) (w i)) :
    fderiv ℝ F z v = v ∧ fderiv ℝ (fderiv ℝ F) z v v = w := by
  let l := fun q : ℝ => z + q • v
  have h0 : l 0 = z := by simp [l]
  have hl (q : ℝ) : HasDerivAt l v q := by
    simpa only [l,one_smul] using ((hasDerivAt_id' q).smul_const v).const_add z
  have hF : ∀ᶠ q in 𝓝 (0:ℝ), DifferentiableAt ℝ F (l q) := by
    have ht := (hl 0).continuousAt.tendsto
    rw [h0] at ht
    exact (ht.eventually ((hf.of_le (show 1 ≤ ∞ by simp)).eventually (by simp))).mono
      fun _ h => h.differentiableAt (by simp)
  have hD := hF.mono fun q h => h.hasFDerivAt.comp_hasDerivAt q (hl q)
  have hd := hD.self_of_nhds
  rw [h0] at hd
  refine ⟨hd.unique (hasDerivAt_pi.mpr fun i => (hj i).first),?_⟩
  have hg : DifferentiableAt ℝ (fderiv ℝ F) (l 0) := by
    rw [h0]
    exact (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h₂ := (hg.hasFDerivAt.comp_hasDerivAt 0 (hl 0)).clm_apply (hasDerivAt_const (0:ℝ) v)
  simp only [h0,map_zero,add_zero] at h₂
  ext i
  apply (hasDerivAt_pi.mp h₂ i).unique
  apply (hj i).second.congr_of_eventuallyEq
  filter_upwards [hD] with t ht using (hasDerivAt_pi.mp ht i).deriv.symm

theorem Weights.logJet (W : Weights M) (h : Closed M)
    (hg : SmoothMetrics g (Ico 0 T)) (ht : t₀ < T) (hs : s ∈ Icc 0 t₀) (x : M) :
    LogJet (g s) (W.log g) s x := by
  intro a ha
  have hf := smooth_log_of_separated h hs (W.separated h hg ht s x) ha
  have hd (v) := derivatives_of_jet (M := M) (v := v) (w := gamma (g s) a x v)
    hf (W.jet h g s ha v)
  exact ⟨hf,fun v => (hd v).1,fun v => (hd v).2⟩

theorem existence : Specs.IndexGeometry.GEO12.LengthAddition.existence := by
  intro M g T t₀ h hg h0 ht
  obtain ⟨W⟩ := weights h
  have hj := fun s hs x => W.logJet h hg.1 ht (s := s) hs x
  have hp : ∀ s ∈ Icc 0 t₀, ∀ x, Nonempty (Presentation (W.log g) t₀ s x) := by
    intro s hs x
    exact presentation_of_separated h hs (W.separated h hg.1 ht s x)
      (hj s hs x x (mem_extChartAt_source x)).2.1
  obtain ⟨A,ρ,hA⟩ := of_presentation h hg.1 ⟨h0,ht⟩ (W.log g)
    (fun s _ y => W.log_self g s y) hp hj
  exact ⟨A,W.log g,ρ,hA⟩

end IndexGeometry.GEO12.Support.LengthAddition
