import Mathlib.RingTheory.Complex
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.Equivalences
import Mathlib.RingTheory.Norm.Transitivity
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Atlases
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveSmooth
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
namespace JointTopology.Bundles.Projective
open Grass Frames Topology
open scoped InnerProductSpace
variable {K : Type} [RCLike K] {n m : ℕ}
abbrev Frames1 (K : Type) [RCLike K] (n : ℕ) := Stiefel K 1 ↑(n+1 : ℕ)

lemma line_ext {p q : Lines K n} (h : p.space = q.space) : p = q := by
  cases p; cases q; congr

lemma pad_apply (v : Fin (n+1) → K) (i : Fin (n+1)) : pad v i.val = v i :=
  dite_eq_left i.isLt

lemma pad_smul (a : K) (v : Fin (n+1) → K) : pad (a • v) = a • pad v := by
  funext j
  simp [pad, apply_dite (a * ·)]

lemma frame_span (a : Frames1 K n) :
    (spanMap a).space = Submodule.span K {columns a 0} := by
  ext v
  change v ∈ LinearMap.range a.eval ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨x 0, ?_⟩
    unfold columns
    rw [← map_smul]
    congr 1
    funext i
    fin_cases i
    simp
  · rintro ⟨c,rfl⟩
    exact ⟨c • Pi.single 0 1, map_smul _ _ _⟩

def frame (x : Sphere K n) : Frames1 K n where
  eval := (LinearMap.proj (R := K) (φ := fun _ : Fin 1 => K) 0).smulRight
    (pad (n := n) (fun i => x.val i))
  inj := by
    have hx : pad (n := n) (fun i => x.val i) ≠ 0 := by
      intro e
      have hz : x.val = 0 := by
        ext i
        exact (pad_apply (n := n) (fun j => x.val j) i).symm.trans (congrFun e i.val)
      simpa [hz] using x.property
    intro u v h
    funext i
    fin_cases i
    exact smul_left_injective K hx h
  orth := by
    refine ⟨n+1, le_rfl, ?_, ?_⟩
    · intro u j hj
      change u 0 * pad (n := n) (fun i => x.val i) j = 0
      simp [pad, Nat.not_lt.mpr hj]
    intro u v
    have hx : ‖x.val‖ = 1 := by simp
    have he : ⟪u 0 • x.val, v 0 • x.val⟫_K = star (u 0) * v 0 := by
      rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
      simp [RCLike.star_def]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at he
    unfold pairing
    rw [Fin.sum_univ_one, ← he]
    apply Finset.sum_congr rfl
    intro i _
    change star (u 0 * pad (n := n) (fun j => x.val j) i.val) *
      (v 0 * pad (n := n) (fun j => x.val j) i.val) = (v 0 * x.val i) * star (u 0 * x.val i)
    rw [pad_apply, mul_comm]

lemma column_frame (x : Sphere K n) (i : Fin 1) :
    columns (frame x) i = pad (n := n) (fun j => x.val j) := by
  fin_cases i
  change ((Pi.single 0 1 : Fin 1 → K) 0) • pad (n := n) (fun j => x.val j) = _
  simp

def unitLine (x : Sphere K n) := spanMap (frame x)

lemma unitLine_span (x : Sphere K n) :
    (unitLine x).space = Submodule.span K {pad (n := n) (fun i => x.val i)} := by
  rw [unitLine, frame_span, column_frame]

lemma span_quotient : IsQuotientMap (spanMap : Frames1 K n → Lines K n) := by
  refine ⟨⟨rfl⟩, ?_⟩
  rintro ⟨p,a,rfl⟩
  exact ⟨a,rfl⟩

lemma frame_cont : Continuous (frame : Sphere K n → Frames1 K n) := by
  apply continuous_induced_rng.mpr
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Function.comp_apply, column_frame, pad]
  split
  · exact (PiLp.continuous_apply 2 (fun _ => K) _).comp continuous_subtype_val
  · exact continuous_const

lemma unitLine_continuous : Continuous (unitLine : Sphere K n → Lines K n) :=
  span_quotient.continuous.comp frame_cont

def eucl (v : NZ K n) : EuclideanSpace K (Fin (n+1)) := WithLp.toLp 2 v.val

lemma eucl_ne (v : NZ K n) : eucl v ≠ 0 := fun e => v.property (congrArg WithLp.ofLp e)

def normalized (v : NZ K n) : Sphere K n :=
  ⟨(‖eucl v‖ : K)⁻¹ • eucl v, by
    simp [norm_smul, norm_ne_zero_iff.mpr (eucl_ne v)]⟩

lemma normalized_continuous : Continuous (normalized : NZ K n → Sphere K n) := by
  have h : Continuous (eucl : NZ K n → EuclideanSpace K (Fin (n+1))) :=
    (PiLp.continuous_toLp 2 _).comp continuous_subtype_val
  exact Continuous.subtype_mk ((((RCLike.continuous_ofReal (K := K)).comp h.norm).inv₀
    fun v => RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (eucl_ne v))).smul h) _

def line (v : NZ K n) := unitLine (normalized v)

lemma line_span (v : NZ K n) : (line v).space = Submodule.span K {pad v.val} := by
  rw [line, unitLine_span]
  change Submodule.span K {pad ((‖eucl v‖ : K)⁻¹ • v.val)} = _
  rw [pad_smul, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr
    (inv_ne_zero (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (eucl_ne v)))))]

lemma column_pad (a : Frames1 K n) :
    pad (n := n) (fun i => columns a 0 i.val) = columns a 0 := by
  funext j
  unfold pad
  split
  · rfl
  · obtain ⟨N,h,hz,_⟩ := a.orth
    have hn : N ≤ n+1 := WithTop.coe_le_coe.mp h
    exact (hz _ j (hn.trans (by omega))).symm

def restrictColumn (a : Frames1 K n) : NZ K n :=
  ⟨fun i => columns a 0 i.val, by
    intro e
    have h : columns a 0 = 0 := by rw [← column_pad a, e]; ext; simp [pad]
    have he := a.inj (h.trans (map_zero a.eval).symm)
    simpa using congrFun he 0⟩

/-- Restricting the first column gives a continuous factorization of the
Stiefel quotient through nonzero vectors. Together with normalization this
determines the topology in both directions. -/
lemma line_quotient : IsQuotientMap (line : NZ K n → Lines K n) := by
  have hc : Continuous (restrictColumn : Frames1 K n → NZ K n) := by
    have h : Continuous (columns : Frames1 K n → _) := continuous_induced_dom
    exact Continuous.subtype_mk (continuous_pi fun (i : Fin (n+1)) =>
      (continuous_apply i.val).comp ((continuous_apply 0).comp h)) _
  refine IsQuotientMap.of_comp hc (unitLine_continuous.comp normalized_continuous) ?_
  have e : line ∘ restrictColumn = (spanMap : Frames1 K n → Lines K n) := by
    funext a
    apply line_ext
    rw [Function.comp_apply, line_span, frame_span, restrictColumn]
    simp only [column_pad]
  change IsQuotientMap (line ∘ restrictColumn : Frames1 K n → Lines K n)
  rw [e]
  exact span_quotient

lemma pad_span_eq (x y : Fin (n+1) → K) :
    Submodule.span K {pad x} = Submodule.span K {pad y} ↔ ∃ a : Kˣ, a • y = x := by
  rw [eq_comm, Submodule.span_singleton_eq_span_singleton]
  apply exists_congr
  intro a
  change a.val • pad y = pad x ↔ a.val • y = x
  rw [← pad_smul]
  exact ⟨fun h => funext fun i => by simpa only [pad_apply] using congrFun h i.val,
    congrArg pad⟩

lemma unitLine_eq (x y : Sphere K n) :
    unitLine x = unitLine y ↔ ∃ a : K, ‖a‖ = 1 ∧ a • y.val = x.val := by
  rw [show unitLine x = unitLine y ↔ (unitLine x).space = (unitLine y).space from
    ⟨congrArg Plane.space, line_ext⟩, unitLine_span, unitLine_span, pad_span_eq]
  constructor
  · rintro ⟨a,ha⟩
    have he : a.val • y.val = x.val := by ext i; exact congrFun ha i
    refine ⟨a.val, ?_, he⟩
    have hn := congrArg norm he
    simpa [norm_smul] using hn
  · rintro ⟨a,ha,he⟩
    refine ⟨Units.mk0 a (by intro h; simp [h] at ha), ?_⟩
    exact congrArg WithLp.ofLp he

def presentation (K : Type) [RCLike K] (n : ℕ) : Presentation K n :=
  ⟨line, unitLine, line_span, unitLine_span, line_quotient,
    IsQuotientMap.of_comp normalized_continuous unitLine_continuous line_quotient, unitLine_eq⟩

theorem exists_presentations : presentations := by
  intro K _
  refine ⟨presentation K, ?_⟩
  intro n m h
  constructor
  · intro v w e
    apply line_ext
    change (line v).space = (line w).space
    rw [line_span, line_span, e]
  · intro x y e
    apply line_ext
    change (unitLine x).space = (unitLine y).space
    rw [unitLine_span, unitLine_span, e]

def descend {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (s : Setoid X)
    (f : X → Y) (hf : IsQuotientMap f) (h : ∀ x y, s.r x y ↔ f x = f y) :
    Quotient s ≃ₜ Y := by
  let g : Quotient s → Y := Quotient.lift f (fun x y => (h x y).mp)
  refine IsHomeomorph.homeomorph g (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨?_,?_⟩)
  · exact IsQuotientMap.of_comp_isQuotientMap (isQuotientMap_quotient_mk' (s := s)) hf
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun a b e => Quotient.sound ((h a b).mpr e)

open P202.ComplexProjective in
def complexEquiv (n : ℕ) : Space n ≃ₜ Lines ℂ n :=
  descend (projectivizationSetoid ℂ (Fin (n+1) → ℂ)) line line_quotient (by
    intro x y
    rw [show line x = line y ↔ (line x).space = (line y).space from
      ⟨congrArg Plane.space, line_ext⟩, line_span, line_span, pad_span_eq]
    rfl)

theorem exists_complexComparison : complexComparison := by
  refine ⟨complexEquiv, fun _ v => line_span v, ?_⟩
  intro n m h v w e
  apply line_ext
  change (line v).space = (line w).space
  rw [line_span, line_span, e]

open P202Specs.RealProjectiveHomology in
def realEquiv (n : ℕ) : Space n ≃ₜ Lines ℝ n :=
  descend (antipodalSetoid n) (unitLine (K := ℝ) (n := n)) (presentation ℝ n).unit_quotient (by
    intro x y
    rw [unitLine_eq]
    change x.val = y.val ∨ x.val = -y.val ↔ _
    constructor
    · rintro (h|h)
      · exact ⟨1, norm_one, by rw [one_smul, h]⟩
      · exact ⟨-1, by simp, by rw [neg_one_smul, h]⟩
    · rintro ⟨a,ha,he⟩
      rw [Real.norm_eq_abs, abs_eq (by norm_num : (0:ℝ) ≤ 1)] at ha
      rcases ha with rfl|rfl
      · exact Or.inl (by simpa using he.symm)
      · exact Or.inr (by simpa using he.symm))

theorem exists_realComparison : realComparison := by
  refine ⟨realEquiv, fun n x => unitLine_span (K := ℝ) (n := n) x, ?_⟩
  intro n m h x y e
  apply line_ext
  change (unitLine x).space = (unitLine y).space
  rw [unitLine_span, unitLine_span, e]

lemma line_eq (v w : NZ K n) : line v = line w ↔ ∃ a : Kˣ, a • w.val = v.val := by
  rw [show line v = line w ↔ (line v).space = (line w).space from
    ⟨congrArg Plane.space, line_ext⟩, line_span, line_span, pad_span_eq]

def scale (a : Kˣ) (v : NZ K n) : NZ K n :=
  ⟨a.val • v.val, smul_ne_zero a.ne_zero v.property⟩

lemma line_open : IsOpenQuotientMap (line : NZ K n → Lines K n) := by
  refine ⟨line_quotient.surjective, line_quotient.continuous, ?_⟩
  intro s hs
  apply line_quotient.isOpen_preimage.mp
  have e : line ⁻¹' (line '' s) = ⋃ a : Kˣ, scale a ⁻¹' s := by
    ext v
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, line_eq]
    constructor
    · rintro ⟨w,hw,a,h⟩
      exact ⟨a, (show scale a v = w from Subtype.ext h).symm ▸ hw⟩
    · rintro ⟨a,ha⟩
      exact ⟨scale a v,ha,a,rfl⟩
  rw [e]
  apply isOpen_iUnion
  intro a
  apply hs.preimage (f := scale a)
  exact Continuous.subtype_mk ((continuous_const (y := a.val)).smul continuous_subtype_val) _

lemma line_minor (x y : NZ K n) :
    line x = line y ↔ ∀ i j, x.val i * y.val j = y.val i * x.val j := by
  rw [line_eq]
  constructor
  · rintro ⟨a,h⟩ i j
    rw [← h]
    change (a.val * y.val i) * y.val j = y.val i * (a.val * y.val j)
    ring
  · intro h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp y.property
    change y.val i ≠ 0 at hi
    have he : (x.val i / y.val i) • y.val = x.val := by
      funext j
      change x.val i / y.val i * y.val j = x.val j
      rw [div_mul_eq_mul_div, div_eq_iff hi, h, mul_comm]
    have hn : x.val i / y.val i ≠ 0 := by
      intro hz
      exact x.property (by rw [← he,hz,zero_smul])
    exact ⟨Units.mk0 _ hn,he⟩

lemma lines_t2 : T2Space (Lines K n) := by
  apply (t2Space_iff_of_isOpenQuotientMap line_open).mpr
  simp only [line_minor, Set.ofPred_forall]
  have h (i : Fin (n+1)) : Continuous (fun x : NZ K n => x.val i) := (continuous_apply i).comp continuous_subtype_val
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq
    (((h i).comp continuous_fst).mul ((h j).comp continuous_snd))
    (((h i).comp continuous_snd).mul ((h j).comp continuous_fst))

lemma lines_compact : CompactSpace (Lines K n) :=
  ((presentation K n).unit_quotient.surjective).compactSpace unitLine_continuous

lemma line_domain (i : Fin (n+1)) (v : NZ K n) : line v ∈ domain i ↔ v.val i ≠ 0 := by
  unfold domain
  simp only [Set.mem_ofPred_eq, line_span, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,ha⟩
    simp only [Pi.smul_apply, smul_eq_mul, pad_apply] at ha
    exact right_ne_zero_of_mul ha
  · intro h
    exact ⟨pad v.val,⟨1,one_smul _ _⟩, by rwa [pad_apply]⟩

lemma domain_open (i : Fin (n+1)) : IsOpen (domain (K := K) i) := by
  apply line_quotient.isOpen_preimage.mp
  simp only [Set.preimage, line_domain]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

lemma domain_cover (p : Lines K n) : ∃ i, p ∈ domain i := by
  obtain ⟨v,rfl⟩ := line_quotient.surjective p
  simp only [line_domain]
  exact Function.ne_iff.mp v.property

def rep (p : Lines K n) : NZ K n := (line_quotient.surjective p).choose
lemma line_rep (p : Lines K n) : line (rep p) = p := (line_quotient.surjective p).choose_spec

def ratio (i : Fin (n+1)) (p : Lines K n) (j : Fin (n+1)) : K :=
  (rep p).val j / (rep p).val i

lemma ratio_line (i : Fin (n+1)) (v : NZ K n) (j : Fin (n+1)) :
    ratio i (line v) j = v.val j / v.val i := by
  obtain ⟨a,h⟩ := (line_eq _ _).mp (line_rep (line v))
  unfold ratio
  rw [← h]
  exact mul_div_mul_left _ _ a.ne_zero

lemma ratio_cont (i j : Fin (n+1)) : ContinuousOn (fun p : Lines K n => ratio i p j) (domain i) := by
  rw [line_quotient.continuousOn_isOpen_iff (domain_open i)]
  simp only [Function.comp_def, ratio_line]
  exact (((continuous_apply j).comp continuous_subtype_val).continuousOn.div
    ((continuous_apply i).comp continuous_subtype_val).continuousOn fun v h => (line_domain i v).mp h)

open SmoothManifolds.ModelData
open scoped ContDiff
variable {d : ℕ}

def insert (i : Fin (n+1)) (z : Fin n → K) : NZ K n :=
  ⟨Fin.insertNth i 1 z, by intro h; simpa using congrFun h i⟩

@[simp] lemma insert_i (i : Fin (n+1)) (z : Fin n → K) : (insert i z).val i = 1 :=
  by simp [insert]

@[simp] lemma insert_other (i : Fin (n+1)) (z : Fin n → K) (j : Fin n) :
    (insert i z).val (i.succAbove j) = z j := by simp [insert]

lemma insert_smooth (i j : Fin (n+1)) :
    ContDiff K ∞ (fun z : Fin n → K => (insert i z).val j) := by
  induction j using Fin.succAboveCases i with
  | _ => simp only [insert_i, insert_other]; fun_prop

lemma insert_cont (i : Fin (n+1)) : Continuous (insert (K := K) i) :=
  Continuous.subtype_mk (continuous_pi fun j => (insert_smooth i j).continuous) _

def affine (i : Fin (n+1)) (p : Lines K n) (j : Fin n) := ratio i p (i.succAbove j)

lemma insert_affine (i : Fin (n+1)) (p : Lines K n) (h : p ∈ domain i) :
    line (insert i (affine i p)) = p := by
  obtain ⟨v,rfl⟩ := line_quotient.surjective p
  have hi := (line_domain i v).mp h
  apply (line_eq _ _).mpr
  refine ⟨Units.mk0 _ (inv_ne_zero hi), ?_⟩
  funext j
  change (v.val i)⁻¹ * v.val j = _
  induction j using Fin.succAboveCases i with
  | _ => simp [affine, ratio_line, hi, div_eq_mul_inv, mul_comm]

lemma affine_formula (i : Fin (n+1)) (p : Lines K n) (v : ℕ → K)
    (hv : v ∈ p.space) (hi : v i.val ≠ 0) (j : Fin (n+1)) :
    ratio i p j = v j.val / v i.val := by
  obtain ⟨w,rfl⟩ := line_quotient.surjective p
  rw [line_span, Submodule.mem_span_singleton] at hv
  obtain ⟨a,rfl⟩ := hv
  simp only [Pi.smul_apply, smul_eq_mul, pad_apply] at hi ⊢
  rw [ratio_line, mul_div_mul_left _ _ (left_ne_zero_of_mul hi)]

variable (e : (Fin n → K) ≃L[ℝ] Euclidean d)

def chart (i : Fin (n+1)) : ModelChart d .euclidean (Lines K n) where
  toFun p := ⟨e (affine i p), Set.mem_univ _⟩
  invFun z := line (insert i (e.symm z.val))
  source := domain i
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' _ _ := (line_domain _ _).mpr (by simp)
  left_inv' p h := by simpa using insert_affine i p h
  right_inv' z _ := by
    apply Subtype.ext
    change e (affine i (line (insert i (e.symm z.val)))) = z.val
    rw [← e.apply_symm_apply z.val] -- simplify nested inverse
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    congr 1
    funext j
    simp [affine, ratio_line]
  open_source := domain_open i
  open_target := isOpen_univ
  continuousOn_toFun := by
    have h : ContinuousOn (fun p => e (affine i p)) (domain i) := e.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun j => ratio_cont i (i.succAbove j))
    exact continuousOn_iff_continuous_domRestrict.mpr (Continuous.subtype_mk
      (continuousOn_iff_continuous_domRestrict.mp h) _)
  continuousOn_invFun := (line_quotient.continuous.comp ((insert_cont i).comp
    (e.symm.continuous.comp continuous_subtype_val))).continuousOn

def changeCoords (i j : Fin (n+1)) (z : Fin n → K) :=
  affine j (line (insert i z))

lemma change_smooth (i j : Fin (n+1)) :
    ContDiffOn K ∞ (changeCoords (K := K) i j) {z | (insert i z).val j ≠ 0} := by
  apply contDiffOn_pi.mpr
  intro k
  simp only [changeCoords, affine, ratio_line]
  exact (insert_smooth i _).contDiffOn.div (insert_smooth i j).contDiffOn (fun _ h => h)

def overlap (i j : Fin (n+1)) : Set (Euclidean d) :=
  {x | (insert i (e.symm x)).val j ≠ 0}

def realChange (i j : Fin (n+1)) (x : Euclidean d) := e (changeCoords i j (e.symm x))

lemma overlap_open (i j : Fin (n+1)) : IsOpen (overlap e i j) :=
  isOpen_ne_fun ((insert_smooth i j).continuous.comp e.symm.continuous) continuous_const

lemma chart_change (i j : Fin (n+1)) :
    SmoothManifolds.AtlasData.ContDiffOnModel ⊤ ((chart e i).symm.trans (chart e j))
      ((chart e i).symm.trans (chart e j)).source := by
  intro x hx
  refine ⟨overlap e i j, overlap_open e i j, (line_domain j _).mp hx.2,
    realChange e i j, ?_, fun _ _ _ => rfl⟩
  exact e.contDiff.comp_contDiffOn (((change_smooth i j).restrict_scalars ℝ).comp
    e.symm.contDiff.contDiffOn fun _ h => h)

lemma atlas :
    SmoothManifolds.AtlasData.IsContDiffAtlas ⊤ (Set.range (chart e)) := by
  constructor
  · intro p
    obtain ⟨i,hi⟩ := domain_cover p
    exact ⟨chart e i, ⟨i,rfl⟩, hi⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact ⟨chart_change e i j, chart_change e j i⟩

def model : Manifold d .euclidean (Lines K n) where
  topologicalManifold := ⟨lines_t2, line_open.secondCountableTopology, _, (atlas e).1⟩
  smoothStructure := ⟨_, SmoothManifolds.maximalExtension_isMaximal (atlas e)⟩

lemma chart_mem (i : Fin (n+1)) : chart e i ∈ (model e).smoothStructure.val :=
  SmoothManifolds.subset_maximalExtension (atlas e) (Set.mem_range_self _)

lemma model_closed : IsClosedManifold (model e) := by
  refine ⟨lines_compact, Set.eq_empty_of_forall_notMem ?_⟩
  rintro p ⟨c,_,_,h⟩
  exact h

lemma pivot_inj (i : Fin (n+1)) (p : Lines K n) (hp : p ∈ domain i)
    {v w : ℕ → K} (hv : v ∈ p.space) (hw : w ∈ p.space)
    (h : v i.val = w i.val) : v = w := by
  obtain ⟨x,rfl⟩ := line_quotient.surjective p
  rw [line_span, Submodule.mem_span_singleton] at hv hw
  obtain ⟨a,rfl⟩ := hv
  obtain ⟨b,rfl⟩ := hw
  simp only [Pi.smul_apply,smul_eq_mul,pad_apply] at h
  rw [mul_right_cancel₀ ((line_domain i x).mp hp) h]

lemma pivot_linear (i : Fin (n+1)) (p : Lines K n) (hp : p ∈ domain i) :
    ∃ l : p.space ≃ₗ[K] K, ∀ v, l v = v.val i.val := by
  let f : p.space →ₗ[K] K := (LinearMap.proj i.val).comp p.space.subtype
  suffices Function.Bijective f from ⟨LinearEquiv.ofBijective f this, fun _ => rfl⟩
  constructor
  · exact fun v w h => Subtype.ext (pivot_inj i p hp v.property w.property h)
  · obtain ⟨v,hv,h⟩ := hp
    intro t
    exact ⟨⟨(t / v i.val) • v, p.space.smul_mem _ hv⟩, div_mul_cancel₀ t h⟩

lemma eval_coord (a : Frames1 K n) (u : Std K 1) (j : ℕ) :
    (evaluate (a,u)).vector.val j = u 0 * columns a 0 j := by
  have he : u 0 • (Pi.single 0 1 : Std K 1) = u := by
    funext k; fin_cases k; simp
  change a.eval u j = (u 0 • columns a 0) j
  rw [columns, ← map_smul, he]

/-- Compensate for the normalization of the frame so that the actual vector
in the tautological total space is the prescribed scalar times the input. -/
def assemble (v : NZ K n) (t : K) : Total K n :=
  evaluate (frame (normalized v), fun _ => t * (‖eucl v‖ : K))

lemma assemble_coord (v : NZ K n) (t : K) (j : Fin (n+1)) :
    (assemble v t).vector.val j.val = t * v.val j := by
  rw [assemble, eval_coord, column_frame, pad_apply]
  change t * (‖eucl v‖ : K) * ((‖eucl v‖ : K)⁻¹ * v.val j) = _
  have h := RCLike.ofReal_ne_zero (K := K) |>.mpr (norm_ne_zero_iff.mpr (eucl_ne v))
  rw [← mul_assoc, mul_inv_cancel_right₀ h]

lemma assemble_cont : Continuous (fun q : NZ K n × K => assemble q.1 q.2) := by
  have hc : Continuous (eucl : NZ K n → EuclideanSpace K (Fin (n+1))) :=
    (PiLp.continuous_toLp 2 _).comp continuous_subtype_val
  have he : Continuous (evaluate : Frames1 K n × Std K 1 → Total K n) :=
    continuous_coinduced_rng
  exact he.comp ((frame_cont.comp (normalized_continuous.comp continuous_fst)).prodMk
    (continuous_pi fun _ => continuous_snd.mul
      ((RCLike.continuous_ofReal (K := K)).comp (hc.norm.comp continuous_fst))))

def untriv (i : Fin (n+1)) (q : Lines K n × K) : Total K n :=
  assemble (insert i (affine i q.1)) q.2

lemma base_cont : Continuous (Tautological.base : Total K n → Lines K n) :=
  continuous_coinduced_dom.mpr (span_quotient.continuous.comp continuous_fst)

lemma vector_cont (j : ℕ) : Continuous (fun x : Total K n => x.vector.val j) := by
  apply continuous_coinduced_dom.mpr
  have h : Continuous (columns : Frames1 K n → _) := continuous_induced_dom
  have ha : Continuous (fun u : Std K 1 => u 0) := continuous_apply 0
  have hb : Continuous (fun a : Frames1 K n => columns a 0 j) :=
    (continuous_apply j).comp ((continuous_apply 0).comp h)
  exact ((ha.comp continuous_snd).mul (hb.comp continuous_fst)).congr
    (fun q => (eval_coord q.1 q.2 j).symm)

lemma total_ext {x y : Total K n} (h : x.base = y.base) (hv : x.vector.val = y.vector.val) :
    x = y := by
  rcases x with ⟨p,v⟩
  rcases y with ⟨q,w⟩
  change p = q at h
  subst q
  exact congrArg (Tautological.mk p) (Subtype.ext hv)

lemma untriv_base (i : Fin (n+1)) (p : Lines K n) (t : K) (h : p ∈ domain i) :
    (untriv i (p,t)).base = p := insert_affine i p h

lemma untriv_coord (i : Fin (n+1)) (p : Lines K n) (t : K) :
    (untriv i (p,t)).vector.val i.val = t := by
  simp [untriv,assemble_coord]

set_option maxHeartbeats 600000 in
lemma untriv_cont (i : Fin (n+1)) : ContinuousOn (untriv (K := K) i) (domain i ×ˢ Set.univ) := by
    have hc : ContinuousOn (affine (K := K) i) (domain i) :=
      continuousOn_pi.mpr fun j => ratio_cont i (i.succAbove j)
    have hf : ContinuousOn (fun q : Lines K n × K => insert i (affine i q.1))
        (domain i ×ˢ Set.univ) := (insert_cont i).comp_continuousOn
          (hc.comp continuous_fst.continuousOn (fun _ h => h.1))
    let g : Lines K n × K → NZ K n × K := fun q => (insert i (affine i q.1), q.2)
    have hg : ContinuousOn g (domain i ×ˢ Set.univ) := hf.prodMk continuous_snd.continuousOn
    have hh := (assemble_cont (K := K) (n := n)).comp_continuousOn hg
    simp only [Function.comp_def, g] at hh
    unfold untriv
    exact hh

def trivial (i : Fin (n+1)) : OpenPartialHomeomorph (Total K n) (Lines K n × K) where
  toFun x := (x.base,x.vector.val i.val)
  invFun := untriv i
  source := Tautological.base ⁻¹' domain i
  target := domain i ×ˢ Set.univ
  map_source' _ h := ⟨h,Set.mem_univ _⟩
  map_target' := by
    rintro ⟨p,t⟩ h
    exact (show (untriv i (p,t)).base ∈ domain i by rw [untriv_base i p t h.1]; exact h.1)
  left_inv' x h := by
    have he := untriv_base i x.base (x.vector.val i.val) h
    refine total_ext he (pivot_inj i x.base h ?_ x.vector.property (untriv_coord i _ _))
    have hv := (untriv i (x.base,x.vector.val i.val)).vector.property
    exact (congrArg Plane.space he).le hv
  right_inv' := by
    rintro ⟨p,t⟩ h
    exact Prod.ext (untriv_base i p t h.1) (untriv_coord i p t)
  open_source := (domain_open i).preimage base_cont
  open_target := (domain_open i).prod isOpen_univ
  continuousOn_toFun := (base_cont.prodMk (vector_cont _)).continuousOn
  continuousOn_invFun := untriv_cont i

lemma trans_value (i j : Fin (n+1)) (z : Euclidean d × K) :
    (trivial j ((trivial i).symm ((chart e i).symm ⟨z.1, Set.mem_univ _⟩,z.2))).2 =
    z.2 * (insert i (e.symm z.1)).val j := by
  change (assemble (insert i (affine i (line (insert i (e.symm z.1))))) z.2).vector.val j.val = _
  have h : affine i (line (insert i (e.symm z.1))) = e.symm z.1 := by
    funext k
    simp [affine,ratio_line]
  rw [h,assemble_coord]

def geometry (e : (Fin n → K) ≃L[ℝ] Euclidean d) : Geometry K n d where
  model := model e
  closed := model_closed e
  coords := e
  chart := chart e
  smooth := chart_mem e
  source _ := rfl
  target _ := rfl
  covers := domain_cover
  formula i p v hv hi := congrArg e (funext fun j => affine_formula i p v hv hi _)
  trivial := trivial
  totalSource _ := rfl
  totalTarget _ := rfl
  fiber _ _ _ := rfl
  linear := pivot_linear
  transition := by
    intro i j
    simp only [trans_value]
    exact (contDiff_snd.mul (((insert_smooth i j).restrict_scalars ℝ).comp
      (e.symm.contDiff.comp contDiff_fst))).contDiffOn

theorem exists_realGeometry : realGeometry :=
  fun n => ⟨geometry (ContinuousLinearEquiv.refl ℝ (Euclidean n)), fun _ => rfl⟩

def interleave (n : ℕ) : (Fin n → ℂ) ≃L[ℝ] Euclidean (n*2) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun v k =>
      let p : Fin n × Fin 2 := finProdFinEquiv.symm k
      if p.2 = 0 then (v p.1).re else (v p.1).im
    invFun := fun w i => ⟨w (finProdFinEquiv (i,0)), w (finProdFinEquiv (i,1))⟩
    left_inv := by intro v; funext i; simp
    right_inv := by
      intro w
      funext k
      obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
      fin_cases j <;> simp
    map_add' := by intro x y; funext k; simp; split <;> simp
    map_smul' := by intro a x; funext k; simp }

open SmoothManifolds.OrientationData SmoothManifolds.OrientationResults
  SmoothManifolds.TangentBundleData SmoothManifolds.TangentData

lemma complex_det_nonneg (E : (Fin n → ℂ) ≃L[ℝ] Euclidean d)
    (i j : Fin (n+1)) (x : Euclidean d) (h : x ∈ overlap E i j) :
    0 ≤ (fderiv ℝ (realChange E i j) x).toLinearMap.det := by
  have ho : IsOpen {z : Fin n → ℂ | (insert i z).val j ≠ 0} :=
    isOpen_ne_fun (insert_smooth i j).continuous continuous_const
  have hd := ((change_smooth (K := ℂ) i j).differentiableOn (by simp)
    (E.symm x) h).differentiableAt (ho.mem_nhds h)
  let D := fderiv ℂ (changeCoords i j) (E.symm x)
  have he := E.hasFDerivAt.comp x ((hd.hasFDerivAt.restrictScalars ℝ).comp x E.symm.hasFDerivAt)
  rw [show realChange E i j = E ∘ changeCoords i j ∘ E.symm by rfl, he.fderiv]
  change 0 ≤ LinearMap.det (E.toLinearEquiv.toLinearMap ∘ₗ
    D.toLinearMap.restrictScalars ℝ ∘ₗ E.toLinearEquiv.symm.toLinearMap)
  rw [LinearMap.det_conj, LinearMap.det_restrictScalars, Algebra.norm_complex_eq]
  exact Complex.normSq_nonneg _

lemma complex_positive (E : (Fin n → ℂ) ≃L[ℝ] Euclidean d)
    (L : FiberCoordinates (model E)) (i j : Fin (n+1))
    (p : ↥((chart E i).source ∩ (chart E j).source)) :
    0 < transitionDeterminant L _ _ (chart_mem E i) (chart_mem E j) p := by
  have hp : (chart E i p.val).val ∈ overlap E i j := by
    apply (line_domain j _).mp
    change (chart E i).symm (chart E i p.val) ∈ domain j
    rw [(chart E i).left_inv p.property.1]
    exact p.property.2
  have hs : ContDiffOn ℝ ∞ (realChange E i j) (overlap E i j) :=
    E.contDiff.comp_contDiffOn (((change_smooth i j).restrict_scalars ℝ).comp
      E.symm.contDiff.contDiffOn fun _ h => h)
  have he := transition_jacobian (model E) L _ _ (chart_mem E i) (chart_mem E j) p
    _ _ (overlap_open E i j) hp hs (by
      filter_upwards [(chart E i).open_source.mem_nhds p.property.1] with q hq
      change (chart E j ((chart E i).symm (chart E i q))).val = _
      rw [(chart E i).left_inv hq])
  have hn : transitionDeterminant L _ _ (chart_mem E i) (chart_mem E j) p ≠ 0 := by
    rw [← coefficient_coordinateVector_transition]
    exact determinantCoefficient_ne_zero _ _ _ _ _ (coordinateVector_ne_zero _ _ _ _)
  exact lt_of_le_of_ne (he.symm ▸ complex_det_nonneg E i j _ hp) hn.symm

set_option maxHeartbeats 800000 in
/-- Use the ordered real and imaginary coordinate pairs to orient each affine patch.
The positive factors for the determinant sections are the reverse transition Jacobians. -/
def positiveGenerators {X : Type} [TopologicalSpace X] {I : Type}
    (S : Manifold d .euclidean X) (L : FiberCoordinates S)
    (C : I → ModelChart d .euclidean X) (mem : ∀ i, C i ∈ S.smoothStructure.val)
    (cover : ∀ p, ∃ i, p ∈ (C i).source)
    (pos : ∀ i j (p : ↥((C i).source ∩ (C j).source)),
      0 < transitionDeterminant L _ _ (mem i) (mem j) p) : LocalGenerators S where
  index := I
  domain i := (C i).source
  isOpen_domain i := (C i).open_source
  cover := cover
  generator i := coordinateVector L (C i) (mem i)
  nonzero i := coordinateVector_ne_zero L (C i) (mem i)
  smooth := by
    intro i M c hc
    have h := transitionDeterminant_smooth S M (C i) c (mem i) hc
    have he (p : ↥((C i).source ∩ c.source)) :
        determinantCoefficient M c hc ⟨p.val,p.property.2⟩
          (coordinateVector L (C i) (mem i) ⟨p.val,p.property.1⟩) =
        transitionDeterminant M (C i) c (mem i) hc p := by
      rw [coordinateVector_independent L M (C i) (mem i) ⟨p.val,p.property.1⟩]
      exact coefficient_coordinateVector_transition M _ _ _ _ p
    rw [funext he]
    exact h
  overlap := by
    intro i j
    refine ⟨fun p => transitionDeterminant L (C j) (C i) (mem j) (mem i)
      ⟨p.val,p.property.2,p.property.1⟩, ?_, ?_⟩
    · exact transitionDeterminant_smooth_on S L (C j) (C i) (mem j) (mem i)
        ((C i).source ∩ (C j).source) ((C i).open_source.inter (C j).open_source)
        Set.inter_subset_right Set.inter_subset_left
    intro p
    let q : ↥((C j).source ∩ (C i).source) :=
      ⟨p.val,p.property.2,p.property.1⟩
    refine ⟨pos j i q, ?_⟩
    exact (determinant_eq_coefficient_smul L (C i) (mem i)
      ⟨p.val,p.property.1⟩ (coordinateVector L _ (mem j) ⟨p.val,p.property.2⟩)).trans
      (congrArg (fun t : ℝ => t • coordinateVector L _ (mem i) ⟨p.val,p.property.1⟩)
        (coefficient_coordinateVector_transition L (C j) (C i) (mem j) (mem i) q))

lemma complex_signs (E : (Fin n → ℂ) ≃L[ℝ] Euclidean d) :
    ∃ o : DetData.LocalSigns (model E), ∀ i p, o.sign (chart E i) (chart_mem E i) p = true := by
  obtain ⟨L⟩ := SmoothManifolds.TangentBundle.fiberCoordinates_exists (model E)
  obtain ⟨r,hr,_⟩ := generators_orientation (model E) (positiveGenerators
    (model E) L (chart E) (chart_mem E) domain_cover (complex_positive E L))
  obtain ⟨o,ho,_⟩ := (signed_charts_equivalence (model E) r.val).mp r.property
  refine ⟨o, ?_⟩
  intro i p
  apply (coordinateRayEquiv L (chart E i) (chart_mem E i) p).injective
  rw [coordinateRayEquiv_apply]
  exact (ho L _ (chart_mem E i) p).choose_spec.trans (hr i p).choose_spec.symm

theorem exists_complexGeometry : complexGeometry := by
  intro n
  refine ⟨geometry (interleave n), ?_, complex_signs (interleave n)⟩
  intro v j
  change (interleave n v (finProdFinEquiv (j,(0 : Fin 2))) = (v j).re ∧
    interleave n v (finProdFinEquiv (j,(1 : Fin 2))) = (v j).im)
  have h (k : Fin (n*2)) : interleave n v k =
      (if (finProdFinEquiv.symm k : Fin n × Fin 2).2 = 0 then
        (v (finProdFinEquiv.symm k : Fin n × Fin 2).1).re else
        (v (finProdFinEquiv.symm k : Fin n × Fin 2).1).im) := rfl
  rw [h, h, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp

end JointTopology.Bundles.Projective
