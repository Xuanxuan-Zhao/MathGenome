import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Normalize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddNullRound
import Mathlib.Topology.UrysohnsLemma
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddNullExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedCollar
import Mathlib.Topology.Piecewise

noncomputable section
namespace IndexGeometry.TOP08.OddNullExtension
open IntersectionSpec GEO12 IndexGeometry.TOP08.Geometry OddNullTraceSpec OddNullRoundSpec
open OddNullExtensionSpec FramedSumSpec Filter Set
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {P : Space} {n : ℕ} {Y : Type} [TopologicalSpace Y]
variable (S : FramedSumSpec.Sphere P)
abbrev V (P : Space) := E (P.dim+1)
def edge (x : P) : V P := (S.rim x).val

theorem edge_norm (x : P) : ‖edge S x‖ = 1 := by
  have h : S.rim x ∈ range S.rim := mem_range_self _
  rw [S.boundary] at h
  exact h

theorem edge_surj (v : V P) (h : ‖v‖ = 1) : ∃ x, edge S x = v := by
  let d : Disk P.dim := ⟨v, by simpa [Metric.mem_closedBall] using h.le⟩
  have hd : d ∈ range S.rim := by rw [S.boundary]; exact h
  obtain ⟨x,hx⟩ := hd
  exact ⟨x, congrArg Subtype.val hx⟩

theorem direction : ∃ d : V P → P, ContinuousOn d {v | v ≠ 0} ∧
    ∀ (t : ℝ), 0 < t → ∀ x, d (t • edge S x) = x := by
  have aux (v : V P) (hv : v ≠ 0) : ∃ x, edge S x = ‖v‖⁻¹ • v := by
    apply edge_surj
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  obtain ⟨x₀,_⟩ := edge_surj S (fun _ => 1) (by simp)
  let d := fun v : V P => if h : v ≠ 0 then (aux v h).choose else x₀
  have eq (v : V P) (h : v ≠ 0) : edge S (d v) = ‖v‖⁻¹ • v := by
    simp only [d,dite_eq_left h]; exact (aux v h).choose_spec
  let : CompactSpace P := S.closed.1
  have emb : Topology.IsEmbedding (edge S) :=
    Topology.IsEmbedding.subtypeVal.comp (S.rim.continuous.isClosedEmbedding
      (FramedCollar.rim_injective S)).isEmbedding
  refine ⟨d,emb.continuousOn_iff.mpr ?_,?_⟩
  · have c : ContinuousOn (fun v : V P => ‖v‖⁻¹ • v) {v | v ≠ 0} :=
      (continuous_norm.continuousOn.inv₀ (fun _ h => norm_ne_zero_iff.mpr h)).smul
        continuous_id.continuousOn
    exact c.congr fun v hv => eq v hv
  · intro t ht x
    apply emb.injective
    have a : ‖t • edge S x‖ = t := by rw [norm_smul,edge_norm,Real.norm_of_nonneg ht.le,mul_one]
    rw [eq _ (norm_pos_iff.mp (a.symm ▸ ht : 0 < ‖t • edge S x‖)),a,inv_smul_smul₀ ht.ne']

theorem paste {X : Type} [TopologicalSpace X] {s : Set X} {f g : X → Y}
    (p : X → ℝ) (b : ℝ) (cp : Continuous p)
    (hf : ContinuousOn f (s ∩ {x | p x ≤ b})) (hg : ContinuousOn g (s ∩ {x | b ≤ p x}))
    (e : ∀ x ∈ s, p x = b → f x = g x) :
    ContinuousOn (fun x => if p x ≤ b then f x else g x) s := by
  apply ContinuousOn.if
  · exact fun x hx => e x hx.1 (frontier_le_subset_eq cp continuous_const hx.2)
  · rwa [(isClosed_le cp (continuous_const (y := b))).closure_eq]
  · exact hg.mono (inter_subset_inter_right _ (closure_minimal
      (fun _ h => le_of_not_ge h) (isClosed_le continuous_const cp)))

variable (d : V P → P) (leaf : Fin n → C(P,Y) → Prop)

def Germ (g : V P → Y) (c : V P) (i : Fin n) : Prop :=
  ∃ (v : C(P,Y)) (a : V P), leaf i v ∧ (∀ j, 0 < a j) ∧
    ∀ᶠ z in 𝓝 (0 : V P), z ≠ 0 → g (c + a * z) = v (d z)

def Realizes (w : List (Fin n)) (u : C(P,Y)) : Prop :=
  ∃ (g : V P → Y) (c : Fin n → V P),
    ContinuousOn g {x | ‖x‖ ≤ 1 ∧ ∀ i ∈ w, x ≠ c i} ∧
    (∀ x, g (edge S x) = u x) ∧
    InjOn c {i | i ∈ w} ∧
    ∀ i ∈ w, ‖c i‖ < 1 ∧ Germ d leaf g (c i) i

variable {S d leaf}

theorem Germ.transfer {g h : V P → Y} {c b a : V P} {i : Fin n}
    (e : Germ d leaf g c i) (ha : ∀ j, 0 < a j)
    (he : ∀ᶠ x in 𝓝 c, h (b + a * (x - c)) = g x) : Germ d leaf h b i := by
  obtain ⟨v,r,hv,hr,eq⟩ := e
  refine ⟨v,a*r,hv,fun j => mul_pos (ha j) (hr j),?_⟩
  have t : Tendsto (fun z : V P => c + r*z) (𝓝 0) (𝓝 c) := by
    simpa [ContinuousAt] using (show Continuous (fun z : V P => c + r*z) by fun_prop).continuousAt (x := 0)
  filter_upwards [eq,t.eventually he] with z hz hze
  simpa only [add_sub_cancel_left,mul_assoc] using fun hn => hze.trans (hz hn)

theorem realizes_nil {u : C(P,Y)} (hu : Bounds S u) :
    Realizes S d leaf [] u := by
  obtain ⟨g,hg⟩ := hu
  let r := fun x : V P => if h : ‖x‖ ≤ 1 then (⟨x,by simpa using h⟩ : Disk P.dim) else S.rim (d x)
  refine ⟨g ∘ r,0,g.continuous.comp_continuousOn ?_,?_,by simp [InjOn],by simp⟩
  · apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    exact continuous_id.continuousOn.congr fun x hx => by simp [r,hx.1]
  · intro x
    simpa [r,edge_norm,edge,show ‖(S.rim x).val‖ = 1 from edge_norm S x] using hg x

theorem realizes_single (cd : ContinuousOn d {z | z ≠ 0})
    (ed : ∀ (t : ℝ), 0 < t → ∀ x, d (t • edge S x) = x)
    {i : Fin n} {v : C(P,Y)} (hv : leaf i v) :
    Realizes S d leaf [i] v := by
  refine ⟨v ∘ d,0,v.continuous.comp_continuousOn (cd.mono ?_),?_,?_,?_⟩
  · intro x h; exact h.2 i (by simp)
  · intro x; simp [show d (edge S x) = x by simpa using ed 1 one_pos x]
  · simp [InjOn]
  · simp only [List.mem_singleton,forall_eq,Pi.zero_apply,norm_zero,zero_lt_one,true_and]
    exact ⟨v,1,hv,fun _ => one_pos,Eventually.of_forall fun z _ => by simp⟩

theorem Realizes.collar {u v : C(P,Y)} {w : List (Fin n)}
    (cd : ContinuousOn d {z | z ≠ 0})
    (ed : ∀ (t : ℝ), 0 < t → ∀ x, d (t • edge S x) = x)
    (h : u.Homotopic v) (hv : Realizes S d leaf w v) :
    Realizes S d leaf w u := by
  obtain ⟨H⟩ := h
  obtain ⟨g,c,cg,eg,ic,gc⟩ := hv
  let T := fun y : V P => projIcc (0:ℝ) 1 zero_le_one (2 - 2*‖y‖)
  let G := fun y : V P => if ‖y‖ ≤ 1/2 then g ((2:ℝ) • y) else H (T y,d y)
  let C := fun i => (1/2:ℝ) • c i
  have inv (x : V P) : (2:ℝ) • ((1/2:ℝ) • x) = x := by rw [smul_smul]; norm_num
  have tight (i) (hi : i ∈ w) : ‖C i‖ < 1/2 := by
    rw [show C i = (1/2:ℝ) • c i from rfl,norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith [(gc i hi).1]
  refine ⟨G,C,?_,?_,?_,?_⟩
  · apply paste (fun y => ‖y‖) _ continuous_norm
    · refine cg.comp (show Continuous (fun y : V P => (2:ℝ) • y) by fun_prop).continuousOn ?_
      intro y hy
      refine ⟨?_,?_⟩
      · rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
        linarith [show ‖y‖ ≤ 1/2 from hy.2]
      · intro i hi e
        apply hy.1.2 i hi
        unfold C
        rw [← e,smul_smul]; norm_num
    · have ct : Continuous T := continuous_projIcc.comp (by fun_prop)
      refine H.continuous.comp_continuousOn (ct.continuousOn.prodMk (cd.mono ?_))
      intro y hy
      change y ≠ 0
      have h' : 1/2 ≤ ‖y‖ := hy.2
      rintro rfl
      norm_num at h'
    · intro y _ hy
      obtain ⟨x,hx⟩ := edge_surj S ((2:ℝ) • y) (by rw [norm_smul,hy]; norm_num)
      have e : y = (1/2:ℝ) • edge S x := by rw [hx,smul_smul]; norm_num
      have t : T y = 1 := by
        unfold T; rw [hy,show (2:ℝ)-2*(1/2)=1 by norm_num,projIcc_right]; rfl
      rw [t,H.apply_one,← hx,eg,show d y = x from e.symm ▸ ed _ (by norm_num) x]
  · intro x
    have t : T (edge S x) = 0 := by
      unfold T; rw [edge_norm,show (2:ℝ)-2*1=0 by norm_num,projIcc_left]; rfl
    unfold G
    rw [ite_eq_right (by rw [edge_norm]; norm_num),t,H.apply_zero,
      show d (edge S x) = x by simpa using ed 1 one_pos x]
  · intro i hi j hj e
    exact ic hi hj ((inv (c i)).symm.trans ((congrArg (fun z : V P => (2:ℝ) • z) e).trans (inv (c j))))
  · intro i hi
    refine ⟨lt_trans (tight i hi) (by norm_num), (gc i hi).2.transfer
      (a := fun _ => 1/2) (fun _ => by norm_num) ?_⟩
    have ct : Continuous (fun y : V P => ‖(1/2:ℝ) • y‖) := by fun_prop
    filter_upwards [ct.continuousAt.eventually (gt_mem_nhds (tight i hi))] with y hy
    have e : C i + (fun _ => (1/2:ℝ)) * (y - c i) = (1/2:ℝ) • y := by
      change (1/2:ℝ) • c i + (1/2:ℝ) • (y-c i) = _
      rw [← smul_add,add_sub_cancel]
    unfold G
    rw [e,ite_eq_left (le_of_lt hy),inv]

def half (s : ℝ) (x : V P) : V P :=
  fun j => if j = 0 then (x j + s)/2 else x j

def back (s : ℝ) (x : V P) : V P :=
  fun j => if j = 0 then 2*x j - s else x j

theorem back_cont (s : ℝ) : Continuous (back (P := P) s) := by
  apply continuous_pi
  intro j
  unfold back
  split <;> fun_prop

@[simp] theorem back_half (s : ℝ) (x : V P) : back s (half s x) = x := by
  ext j; simp only [back,half]; split <;> ring

@[simp] theorem half_back (s : ℝ) (x : V P) : half s (back s x) = x := by
  ext j; simp only [back,half]; split <;> ring

theorem half_inside {x : V P} (hx : ‖x‖ < 1) {s : ℝ} (hs : s = -1 ∨ s = 1) :
    ‖half s x‖ < 1 ∧ 0 < s * half s x 0 := by
  have b (j) : |x j| < 1 := (Real.norm_eq_abs _).symm ▸ (pi_norm_lt_iff one_pos).mp hx j
  constructor
  · apply (pi_norm_lt_iff one_pos).mpr
    intro j
    rw [Real.norm_eq_abs,half]
    split
    · rw [abs_lt]; rcases hs with rfl|rfl <;> constructor <;> linarith [(abs_lt.mp (b j)).1,(abs_lt.mp (b j)).2]
    · exact b j
  · simp only [half,ite_true]
    rcases hs with rfl|rfl <;> linarith [(abs_lt.mp (b 0)).1,(abs_lt.mp (b 0)).2]

theorem back_inside {x : V P} (hx : ‖x‖ ≤ 1) {s : ℝ} (hs : s = -1 ∨ s = 1)
    (h : 0 ≤ s * x 0) : ‖back s x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  have b := (pi_norm_le_iff_of_nonneg zero_le_one).mp hx j
  rw [Real.norm_eq_abs, abs_le] at b
  rw [Real.norm_eq_abs,abs_le,back]
  split
  · subst j; rcases hs with rfl|rfl <;> constructor <;> linarith
  · exact b

theorem back_edge {x : V P} (S : FramedSumSpec.Sphere P) (hx : ‖x‖ ≤ 1)
    {s : ℝ} (hs : s = -1 ∨ s = 1) (h : 0 ≤ s * x 0) (e : ‖x‖ = 1 ∨ x 0 = 0) :
    ∃ y, edge S y = back s x := by
  apply edge_surj
  refine le_antisymm (back_inside hx hs h) (le_of_not_gt fun lt => ?_)
  have a := half_inside lt hs
  rw [half_back] at a
  rcases e with e|e
  · exact a.1.ne e
  · simp [e] at a

theorem Germ.half_map {g h : V P → Y} {c : V P} {i : Fin n} {s : ℝ}
    (e : Germ d leaf g c i) (hc : ‖c‖ < 1) (hs : s = -1 ∨ s = 1)
    (he : ∀ y, 0 < s * y 0 → h y = g (back s y)) : Germ d leaf h (half s c) i := by
  refine e.transfer (a := fun j => if j = 0 then 1/2 else 1)
    (fun j => by split <;> norm_num) ?_
  have t : Continuous fun x : V P => s * half s x 0 := by simp [half]; fun_prop
  filter_upwards [t.continuousAt.eventually (lt_mem_nhds (half_inside hc hs).2)] with x hx
  have eq : half s c + (fun j => if j = 0 then (1:ℝ)/2 else 1) * (x-c) = half s x := by
    ext j; simp only [half,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]; split <;> ring
  rw [eq,he _ hx,back_half]

theorem Realizes.join {u l r : C(P,Y)} {w : List (Fin n)} {i : Fin n}
    (hi : i ∉ w) (cut : Cut S u l r) (hl : Realizes S d leaf [i] l)
    (hr : Realizes S d leaf w r) : Realizes S d leaf (i::w) u := by
  obtain ⟨f,k,hf,hk,el,er,em⟩ := cut
  obtain ⟨L,a,cl,bl,_,gl⟩ := hl
  obtain ⟨R,b,cr,br,ib,gr⟩ := hr
  have lf (x) : (f (S.rim x)).val = half (-1) (edge S x) := funext (hf _)
  have rf (x) : (k (S.rim x)).val = half 1 (edge S x) := funext (hk _)
  let G := fun y : V P => if y 0 ≤ 0 then L (back (-1) y) else R (back 1 y)
  let C := fun j => if j = i then half (-1) (a i) else half 1 (b j)
  have ci : C i = half (-1) (a i) := by simp [C]
  have cj (j) (hj : j ∈ w) : C j = half 1 (b j) :=
    ite_eq_right (show j ≠ i from fun e => hi (e ▸ hj))
  have neg : C i 0 < 0 := by
    rw [ci]; linarith [(half_inside (gl i (by simp)).1 (Or.inl rfl : (-1:ℝ) = -1 ∨ _)).2]
  have pos (j) (hj : j ∈ w) : 0 < C j 0 := by
    rw [cj j hj]; simpa using (half_inside (gr j hj).1 (Or.inr rfl : (1:ℝ) = -1 ∨ _)).2
  have minus : (-1:ℝ) = -1 ∨ (-1:ℝ) = 1 := Or.inl rfl
  have plus : (1:ℝ) = -1 ∨ (1:ℝ) = 1 := Or.inr rfl
  refine ⟨G,C,?_,?_,?_,?_⟩
  · apply paste (fun y : V P => y 0) 0 (continuous_apply _)
    · refine cl.comp (back_cont _).continuousOn ?_
      intro x hx
      refine ⟨back_inside hx.1.1 minus (by simpa using hx.2),?_⟩
      intro j hj e
      obtain rfl := List.mem_singleton.mp hj
      apply hx.1.2 j (by simp)
      rw [ci,← e,half_back]
    · refine cr.comp (back_cont _).continuousOn ?_
      intro x hx
      refine ⟨back_inside hx.1.1 plus (by simpa using hx.2),?_⟩
      intro j hj e
      apply hx.1.2 j (List.mem_cons_of_mem _ hj)
      rw [cj j hj,← e,half_back]
    · intro x hx he
      obtain ⟨z,hz⟩ := back_edge S hx.1 minus (by simp [he]) (.inr he)
      obtain ⟨y,hy⟩ := back_edge S hx.1 plus (by simp [he]) (.inr he)
      rw [← hz,← hy,bl,br]
      exact em z y (Subtype.ext (by rw [lf,rf,hz,hy,half_back,half_back]))
  · intro x
    unfold G
    split
    next he =>
      obtain ⟨z,hz⟩ := back_edge S (edge_norm S x).le minus (by simpa using he) (.inl (edge_norm S x))
      rw [← hz,bl]
      exact el z x (Subtype.ext (by rw [lf,hz,half_back]; rfl))
    next he =>
      obtain ⟨z,hz⟩ := back_edge S (edge_norm S x).le plus
        (by simpa using (not_le.mp he).le) (.inl (edge_norm S x))
      rw [← hz,br]
      exact er z x (Subtype.ext (by rw [rf,hz,half_back]; rfl))
  · intro j hj m hm e
    rcases List.mem_cons.mp hj with rfl|hjw <;> rcases List.mem_cons.mp hm with rfl|hm
    · rfl
    · exact False.elim ((pos _ hm).not_ge (e ▸ neg.le))
    · exact False.elim ((pos _ hjw).not_ge (e.symm ▸ neg.le))
    · rw [cj j hjw,cj m hm] at e
      apply ib hjw hm
      simpa using congrArg (back 1) e
  · intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · rw [ci]
      obtain ⟨ha,ga⟩ := gl j (by simp)
      refine ⟨(half_inside ha minus).1,ga.half_map ha minus ?_⟩
      intro y hy; exact ite_eq_left (by linarith)
    · rw [cj j hj]
      obtain ⟨hb,gb⟩ := gr j hj
      refine ⟨(half_inside hb plus).1,gb.half_map hb plus ?_⟩
      intro y hy; exact ite_eq_right (by linarith)

theorem realize {w : List (Fin n)} {u : C(P,Y)}
    (cd : ContinuousOn d {z | z ≠ 0})
    (ed : ∀ (t : ℝ), 0 < t → ∀ x, d (t • edge S x) = x)
    (hw : w.Nodup) (h : Cuts S leaf w u) : Realizes S d leaf w u := by
  induction w generalizing u with
  | nil => exact realizes_nil h
  | cons i w ih =>
    obtain ⟨z,l,r,v,hz,cut,hl,hv,hr⟩ := h
    obtain ⟨hi,hw⟩ := List.nodup_cons.mp hw
    exact Realizes.collar cd ed hz (Realizes.join hi cut
      (Realizes.collar cd ed hl (realizes_single cd ed hv)) (ih hw hr))

/-- Capping in the exterior leaves an extension constant near infinity,
with positive diagonal coordinate changes at the punctures. -/
theorem flat {u : C(P,Y)} (hu : Bounds S u) (h : Cuts S leaf (List.finRange n) u) :
    ∃ (d : V P → P) (g : V P → Y) (c : Fin n → V P) (y : Y),
    (∀ (t : ℝ), 0 < t → ∀ x, d (t • edge S x) = x) ∧
    Function.Injective c ∧ ContinuousOn g {x | ∀ i, x ≠ c i} ∧
    (∀ x, 2 ≤ ‖x‖ → g x = y) ∧ ∀ i, Germ d leaf g (c i) i := by
  obtain ⟨d,cd,ed⟩ := direction S
  obtain ⟨g,c,cg,eg,ic,gc⟩ := realize cd ed (List.nodup_finRange _) h
  obtain ⟨f,_,cf,ef,_,_⟩ := realizes_nil (d := d) (leaf := leaf) hu
  have ce : Continuous (edge S) := continuous_subtype_val.comp S.rim.continuous
  let p := fun x : V P => max 0 (2-‖x‖) • edge S (d x)
  let G := fun x : V P => if ‖x‖ ≤ 1 then g x else f (p x)
  refine ⟨d,G,c,f 0,ed,fun i j e => ic (List.mem_finRange i) (List.mem_finRange j) e,?_,?_,?_⟩
  · apply paste (fun y => ‖y‖) _ continuous_norm
    · exact cg.mono fun x hx => ⟨hx.2,fun j _ => hx.1 j⟩
    · apply cf.comp (f := p)
      · refine (show Continuous fun x : V P => max 0 (2-‖x‖) by fun_prop).continuousOn.smul
          (ce.comp_continuousOn (cd.mono ?_))
        intro x hx
        exact norm_pos_iff.mp (lt_of_lt_of_le one_pos hx.2)
      · intro x hx
        refine ⟨?_,by simp⟩
        unfold p
        rw [norm_smul,edge_norm,mul_one,Real.norm_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (by linarith [show 1 ≤ ‖x‖ from hx.2])
    · intro x _ hx
      obtain ⟨z,rfl⟩ := edge_surj S x hx
      have e : d (edge S z) = z := by simpa using ed 1 one_pos z
      norm_num [p,e,edge_norm,eg,ef]
  · intro x hx
    simp [G,p,ite_eq_right (by linarith : ¬ ‖x‖ ≤ 1),max_eq_left (by linarith : 2-‖x‖ ≤ 0)]
  · intro i
    obtain ⟨hc,hi⟩ := gc i (List.mem_finRange i)
    refine hi.transfer (a := 1) (fun _ => one_pos) ?_
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hc)] with x hx
    simp [G,show ‖x‖ ≤ 1 from le_of_lt hx]

open OddNullRound
variable {k : ℕ}

def outside (c : Fin n → E k) : Set (E k) :=
  {x | x ≠ 0 ∧ ∀ i (a : ℝ), 0 < a → x ≠ a • c i}

namespace Push
variable (C : Caps k n)

def sector (i : Fin n) : Set (E (k+2)) :=
  {x | 0 < dot (C.c i) x ∧ ∀ j, i ≠ j → dot (C.c j) x < dot (C.c i) x}

theorem unique {x : E (k+2)} {i j : Fin n} (hi : x ∈ sector C i) (hj : x ∈ sector C j) :
    i = j := by
  by_contra ne
  exact (hi.2 j ne).not_ge (hj.2 i (Ne.symm ne)).le

theorem distinct (i j : Fin n) (ne : i ≠ j) : dot (C.c j) (C.c i) < 1 := by
  have h := C.apart i j ne
  rw [q_sub,C.unit,C.unit] at h
  nlinarith [sq_nonneg (2*C.r)]

theorem scale (z x : E (k+2)) (a : ℝ) : dot z (a • x) = a * dot z x := by
  unfold dot
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl
  intro j _; simp only [Pi.smul_apply,smul_eq_mul]; ring

theorem axis (i : Fin n) (a : ℝ) (ha : 0 < a) : a • C.c i ∈ sector C i := by
  have e : dot (C.c i) (C.c i) = 1 := by simpa [q,dot,pow_two] using C.unit i
  constructor
  · rw [scale,e,mul_one]; exact ha
  · intro j ne
    rw [scale,scale,e]
    exact mul_lt_mul_of_pos_left (distinct C i j ne) ha

theorem shift {x : E (k+2)} {i : Fin n} (hx : x ∈ sector C i)
    {a : ℝ} (ha : 0 ≤ a) : a • C.c i + x ∈ sector C i := by
  have e : dot (C.c i) (a • C.c i + x) = a + dot (C.c i) x := by
    simpa [C.unit] using dot_pair a 1 (C.c i) x
  refine ⟨by rw [e]; exact add_pos_of_nonneg_of_pos ha hx.1,?_⟩
  intro j ne
  have add : dot (C.c j) (a • C.c i + x) = dot (C.c j) (a • C.c i) + dot (C.c j) x := by
    simp [dot,mul_add,Finset.sum_add_distrib]
  rw [e,add,scale]
  exact add_lt_add_of_le_of_lt (mul_le_of_le_one_right ha (distinct C i j ne).le) (hx.2 j ne)

theorem avoid {x : E (k+2)} (hx : x ∈ C.body) : x ∈ outside C.c := by
  refine ⟨fun h => by have := hx.1; simp [h,q] at this,?_⟩
  intro i a ha e
  have h := hx.1
  rw [e] at h
  have eq : q (a • C.c i) = a^2 * q (C.c i) := by
    simp [q,mul_pow,Finset.mul_sum]
  rw [eq,C.unit] at h
  have : a = 1 := by nlinarith
  have b := hx.2 i
  rw [e,this,one_smul,sub_self,show q (0 : E (k+2)) = 0 by simp [q]] at b
  nlinarith [C.pos]

theorem shift_avoid {x : E (k+2)} (hx : x ∈ C.body) {i : Fin n} (hi : x ∈ sector C i)
    {a : ℝ} (ha : 0 ≤ a) : a • C.c i + x ∈ outside C.c := by
  have H := shift C hi ha
  constructor
  · intro e
    have := H.1
    rw [e] at this; simp [dot] at this
  · intro j b hb e
    have ij := unique C H (e.symm ▸ axis C j b hb)
    subst j
    have eq : x = (b-a) • C.c i := by rw [sub_smul,← e,add_sub_cancel_left]
    have h := hi.1
    rw [eq,scale,show dot (C.c i) (C.c i) = 1 by simpa [q,dot,pow_two] using C.unit i,mul_one] at h
    exact (avoid C hx).2 i _ h eq

theorem sector_open (i : Fin n) : IsOpen (sector C i) := by
  have ct (j) : Continuous (dot (C.c j)) := by unfold dot; fun_prop
  apply IsOpen.inter (isOpen_lt continuous_const (ct i))
  change IsOpen {x | ∀ j, i ≠ j → dot (C.c j) x < dot (C.c i) x}
  rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro j
  by_cases h : i = j
  · simp [h]
  · rw [show {x | i ≠ j → dot (C.c j) x < dot (C.c i) x} = {x | dot (C.c j) x < dot (C.c i) x} from Set.ext fun x => ⟨fun f => f h,fun e _ => e⟩]
    exact isOpen_lt (ct j) (ct i)

theorem bump (i : Fin n) : ∃ f : C(E (k+2),ℝ), (∀ x, 0 ≤ f x) ∧
    (∀ x, f x ≠ 0 → x ∈ sector C i) ∧
    ∀ x, q x = 1 → q (x-C.c i) = C.r^2 → f x = 1 := by
  let B := {x : E (k+2) | q x = 1 ∧ q (x-C.c i) = C.r^2}
  have closed : IsClosed B := by
    unfold B q
    exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
  have sub : B ⊆ sector C i := by
    rintro x ⟨hx,h⟩
    have hh := h
    rw [q_sub,hx,C.unit] at hh
    constructor
    · nlinarith [C.pos,C.small]
    · intro j ne
      have e := C.separated h.le ne
      rw [q_sub,hx,C.unit] at e
      linarith
  obtain ⟨f,hf,ef,ran⟩ := exists_continuous_zero_one_of_isClosed
    (sector_open C i).isClosed_compl closed (disjoint_left.mpr (fun _ h b => h (sub b)))
  exact ⟨f,fun x => (ran x).1,fun _ h => by_contra fun e => h (hf e),
    fun _ h e => ef ⟨h,e⟩⟩

theorem push (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ p : C(E (k+2),E (k+2)), MapsTo p C.body (outside C.c) ∧
      ∀ i x, q x = 1 → q (x-C.c i) = C.r^2 → p x = a i • C.c i + x := by
  choose f hf hsec h1 using bump C
  let p := fun x : E (k+2) => (∑ i, (a i * f i x) • C.c i) + x
  have eq (i x) (hi : f i x ≠ 0) : p x = (a i * f i x) • C.c i + x := by
    unfold p
    rw [Finset.sum_eq_single i]
    · intro j _ ne
      have hz : f j x = 0 := by
        by_contra hj
        exact ne (unique C (hsec j x hj) (hsec i x hi))
      simp [hz]
    · simp
  refine ⟨⟨p,by unfold p; fun_prop⟩,?_,?_⟩
  · intro x hx
    change p x ∈ _
    by_cases h : ∃ i, f i x ≠ 0
    · obtain ⟨i,hi⟩ := h
      rw [eq i x hi]
      exact shift_avoid C hx (hsec i x hi) (mul_nonneg (ha i) (hf i x))
    · push Not at h
      simpa [p,h] using avoid C hx
  · intro i x hx he
    change p x = _
    rw [eq i x (by rw [h1 i x hx he]; norm_num),h1 i x hx he,mul_one]
end Push

variable {F : Family}
def caps (m : Round F) : Caps F.P.dim F.n :=
  ⟨m.c,m.R,m.r,m.pos,m.small,m.unit,m.apart,m.iso,m.onto,m.common⟩

theorem finish (m : Round F) {L : Fin F.n → C(F.S,Y) → Prop}
    (g : E (F.P.dim+2) → Y) (cg : ContinuousOn g (outside m.c))
    (hg : ∀ i, ∃ v, L i v ∧ ∀ᶠ t : ℝ in atTop, ∀ x,
      g (t • m.c i + (caps m).width • m.R i (radial F x)) = v x) :
    ∃ v : C(m.T,Y), ∀ i, L i (v.comp (OddNullExtensionSpec.marking F m i)) := by
  let D := caps m
  choose v hv ev using hg
  have chooseT (i) : ∃ t : ℝ, D.height ≤ t ∧ ∀ x,
      g (t • m.c i + D.width • m.R i (radial F x)) = v i x :=
    ((eventually_ge_atTop D.height).and (ev i)).exists
  choose t ht et using chooseT
  obtain ⟨p,hp,ep⟩ := Push.push D (fun i => t i - D.height) (fun i => sub_nonneg.mpr (ht i))
  have im (y : m.T) : m.u y ∈ D.body := by
    have h := mem_range_self (f := m.u) y
    rw [m.image] at h
    exact h
  let V' : C(m.T,Y) := ⟨g ∘ p ∘ m.u,cg.comp_continuous (p.continuous.comp m.emb.continuous)
    (fun y => hp (im y))⟩
  refine ⟨V',fun i => ?_⟩
  have eq : V'.comp (OddNullExtensionSpec.marking F m i) = v i := by
    ext x
    change g (p (m.u (m.j.incl (F.e i x)))) = v i x
    have h : m.u (m.j.incl (F.e i x)) ∈ range (m.u ∘ m.j.incl ∘ F.e i) := ⟨x,rfl⟩
    rw [m.hole] at h
    rw [ep i _ h.1 h.2,m.rim]
    change g ((t i - D.height) • m.c i +
      (D.height • m.c i + D.width • m.R i (radial F x))) = _
    rw [← add_assoc,← add_smul,sub_add_cancel,et]
  rw [eq]
  exact hv i

namespace Chart
variable {k : ℕ}
def point (c : E k) : E (k+1) := Fin.cons 1 c
def tail (x : E (k+1)) : E k := fun j => x j.succ

theorem point_eq {x : E (k+1)} {c : E k} {a : ℝ} (h : x 0 = a)
    (e : tail x = a • c) : x = a • point c := by
  ext j
  cases j using Fin.cases with
  | zero => simp [point,h]
  | succ j => simpa [tail,point] using congrFun e j

def lift (g : E k → Y) (y : Y) (x : E (k+1)) : Y :=
  if 0 < x 0 then g ((x 0)⁻¹ • tail x) else y

theorem lift_cont {c : Fin n → E k} {g : E k → Y} {y : Y}
    (cg : ContinuousOn g {z | ∀ i, z ≠ c i}) (bg : ∀ z, 2 ≤ ‖z‖ → g z = y) :
    ContinuousOn (lift g y) (outside (point ∘ c)) := by
  have ct : Continuous (tail (k := k)) := by unfold tail; fun_prop
  have c0 : Continuous (fun x : E (k+1) => x 0) := continuous_apply _
  intro x hx
  by_cases h : 0 < x 0
  · let p := fun z : E (k+1) => (z 0)⁻¹ • tail z
    have e : p x ∈ {z | ∀ i, z ≠ c i} := by
      intro i hi
      apply hx.2 i (x 0) h
      apply point_eq rfl
      rw [← hi]
      exact (smul_inv_smul₀ h.ne' _).symm
    have op : IsOpen {z | ∀ i, z ≠ c i} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_ne_fun continuous_id continuous_const
    have cp : ContinuousAt p x := (c0.continuousAt.inv₀ h.ne').smul ct.continuousAt
    apply ContinuousAt.continuousWithinAt
    apply ((cg.continuousAt (op.mem_nhds e)).comp cp).congr
    filter_upwards [c0.continuousAt.eventually (lt_mem_nhds h)] with z hz
    exact (ite_eq_left hz).symm
  · have lt : 2*x 0 < ‖tail x‖ := by
      by_contra! he
      have z : x 0 = 0 := by linarith [norm_nonneg (tail x)]
      have t : tail x = 0 := norm_le_zero_iff.mp (by linarith)
      exact hx.1 (by simpa using point_eq (c := 0) z (by simp [t]))
    have ev : ∀ᶠ z in 𝓝 x, 2*z 0 < ‖tail z‖ :=
      (isOpen_lt (continuous_const.mul c0) ct.norm).mem_nhds lt
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := y)).congr
    filter_upwards [ev] with z hz
    unfold lift
    split
    next hpos =>
      symm
      apply bg
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div,le_div_iff₀ hpos]
      exact hz.le
    · rfl
end Chart

namespace Chart
def vertical {k : ℕ} (x : E k) : E (k+1) := Fin.cons 0 x

omit [TopologicalSpace Y] in
theorem formula {k : ℕ} (g : E k → Y) (y : Y) (c a z : E k) {t : ℝ} (ht : 0 < t) :
    lift g y (t • point c + vertical (a*z)) = g (c + a * (t⁻¹ • z)) := by
  have eq : (t • point c + vertical (a*z)) 0 = t := by simp [point,vertical]
  unfold lift
  rw [eq,ite_eq_left ht]
  congr 1
  ext j
  simp [tail,point,vertical,mul_add,← mul_assoc,ht.ne']

theorem lift_germ {g : V P → Y} {y : Y} {c : V P} {i : Fin n}
    (ed : ∀ (t : ℝ), 0 < t → ∀ x, d (t • edge S x) = x)
    (h : Germ d leaf g c i) :
    ∃ (v : C(P,Y)) (a : V P), leaf i v ∧ (∀ j, 0 < a j) ∧
      ∀ᶠ t : ℝ in atTop, ∀ x, lift g y (t • point c + vertical (a*S.radial x)) = v x := by
  obtain ⟨v,a,hv,ha,he⟩ := h
  refine ⟨v,a,hv,ha,?_⟩
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_inv_atTop_zero.eventually (gt_mem_nhds hε))] with t ht heps
  intro x
  have hu : ∑ i, (S.radial x i)^2 = 1 := by
    have h := mem_range_self (f := S.radial) x
    rw [S.onto] at h
    exact h
  have nz : S.radial x ≠ 0 := by intro e; simp [e] at hu
  have le : ‖S.radial x‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    have b : (S.radial x j)^2 ≤ 1 :=
      (Finset.single_le_sum (f := fun i => (S.radial x i)^2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq hu
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith
  have mem : t⁻¹ • S.radial x ∈ Metric.ball (0 : V P) ε := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) le) heps
  have e : t⁻¹ • S.radial x = (t⁻¹ * ‖S.radial x‖) • edge S x := by
    unfold edge
    rw [S.coord,smul_smul,mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr nz),mul_one]
  have hpos : 0 < t⁻¹ * ‖S.radial x‖ := mul_pos (by positivity) (norm_pos_iff.mpr nz)
  have hval : g (c + a * (t⁻¹ • S.radial x)) = v (d (t⁻¹ • S.radial x)) :=
    sub mem (smul_ne_zero (inv_ne_zero ht.ne') nz)
  rw [formula _ _ _ _ _ ht,hval,e,ed _ hpos]
end Chart

/-- The remaining geometric transport problem is independent of the target.
Only the germs at the specified rays have to be prescribed. -/
def Reposition (m : Round F) : Prop :=
  ∀ (c a : Fin F.n → V F.S), Function.Injective c → (∀ i j, 0 < a i j) →
    ∃ p : E (F.P.dim+2) → E (F.S.dim+2), ContinuousOn p (outside m.c) ∧
      MapsTo p (outside m.c) (outside (Chart.point ∘ c)) ∧
      ∀ i, ∀ᶠ t : ℝ in atTop, ∀ x,
        p (t • m.c i + (caps m).width • m.R i (radial F x)) =
          t • Chart.point (c i) + Chart.vertical (a i * F.sphere.radial x)

theorem extension_of_reposition (transport : ∀ (F : Family) (m : Round F), Reposition m) :
    OddNullExtensionSpec.conclusion := by
  intro F m Y _ L u hu h
  obtain ⟨d,g,c,y,ed,ic,cg,bg,hg⟩ := flat hu h
  choose v a hv ha ev using fun i => Chart.lift_germ (y := y) ed (hg i)
  obtain ⟨p,cp,mp,ep⟩ := transport F m c a ic ha
  apply finish m (Chart.lift g y ∘ p) ((Chart.lift_cont cg bg).comp cp mp)
  intro i
  refine ⟨v i,hv i,?_⟩
  filter_upwards [ep i,ev i] with t ht ht' x
  rw [Function.comp_apply,ht,ht']

theorem empty_reposition (m : Round F) (h : F.n = 0) : Reposition m := by
  intro c a _ _
  have no (i : Fin F.n) : False := by have := i.isLt; omega
  refine ⟨fun _ => Chart.point 0,continuous_const.continuousOn,?_,fun i => (no i).elim⟩
  intro _ _
  refine ⟨?_,fun i => (no i).elim⟩
  intro e
  simpa [Chart.point] using congrFun e 0

namespace Motion
open NormedSpace

theorem cutoff {A B : Set (E k)} (ha : IsClosed A) (hb : IsClosed B)
    (hab : Disjoint A B) :
    ∃ f : C(E k,Time), (∀ x ∈ A, ∀ᶠ z in 𝓝 x, f z = 1) ∧
      ∀ x ∈ B, ∀ᶠ z in 𝓝 x, f z = 0 := by
  obtain ⟨g,hg,eg,_⟩ := exists_continuous_zero_one_of_isClosed hb ha hab.symm
  let f := fun z => projIcc (0:ℝ) 1 zero_le_one (3 * g z - 1)
  refine ⟨⟨f,continuous_projIcc.comp (by fun_prop)⟩,?_,?_⟩
  · intro x hx
    have h : (2:ℝ)/3 < g x := by rw [eg hx]; norm_num
    filter_upwards [g.continuous.continuousAt.eventually (lt_mem_nhds h)] with z hz
    exact projIcc_of_right_le zero_le_one (by linarith : 1 ≤ 3*g z-1)
  · intro x hx
    have h : g x < (1:ℝ)/3 := by rw [hg hx]; norm_num
    filter_upwards [g.continuous.continuousAt.eventually (gt_mem_nhds h)] with z hz
    exact projIcc_of_le_left zero_le_one (by linarith : 3*g z-1 ≤ 0)

def Homogeneous (p : E k → E k) : Prop :=
  ∀ (a : ℝ), 0 < a → ∀ x, p (a • x) = a • p x

theorem cnorm {x : E k} (hx : x ≠ 0) : ContinuousAt NormedSpace.normalize x :=
  (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id

/-- Localize a path of linear changes of coordinates by separating the
inverse images of the moving ray from those of the fixed rays. -/
theorem localize (a b : Fin n → E k) (i : Fin n)
    (L : Time → E k ≃ₗ[ℝ] E k)
    (cl : Continuous (fun p : Time × E k => L p.1 p.2))
    (ci : Continuous (fun p : Time × E k => (L p.1).symm p.2))
    (start : ∀ x, L 0 x = x) (stop : L 1 (a i) = b i)
    (fixed : ∀ j, j ≠ i → a j = b j) (nz : ∀ j, b j ≠ 0)
    (sep : ∀ j, j ≠ i → ∀ s t,
      normalize ((L s).symm (b i)) ≠ normalize ((L t).symm (b j))) :
    ∃ p : E k → E k, ContinuousOn p {x | x ≠ 0} ∧ Homogeneous p ∧
      MapsTo p (outside a) (outside b) ∧
      (∀ᶠ x in 𝓝 (a i), p x = L 1 x) ∧
      ∀ j, j ≠ i → ∀ᶠ x in 𝓝 (a j), p x = x := by
  let r := fun j t => normalize ((L t).symm (b j))
  have cr (j) : Continuous (r j) := by
    have h : Continuous (fun t => (L t).symm (b j)) :=
      ci.comp (continuous_id.prodMk continuous_const)
    exact continuous_iff_continuousAt.mpr fun t =>
      (cnorm (by simpa using nz j : (L t).symm (b j) ≠ 0)).comp (f := fun t => (L t).symm (b j)) (h.continuousAt (x := t))
  let B := ⋃ j : {j // j ≠ i}, range (r j.val)
  have hb : IsClosed B := isClosed_iUnion_of_finite fun j => (isCompact_range (cr j.val)).isClosed
  have dis : Disjoint (range (r i)) B := by
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ he
    obtain ⟨j,t,ht⟩ := mem_iUnion.mp he
    exact sep j j.property s t ht.symm
  obtain ⟨f,h1,h0⟩ := cutoff (isCompact_range (cr i)).isClosed hb dis
  let T := fun x : E k => f (normalize x)
  let p := fun x => L (T x) x
  have e1 : ∀ᶠ x in 𝓝 (a i), T x = 1 := by
    have ne : a i ≠ 0 := fun h => nz i (by rw [← stop,h,map_zero])
    exact (cnorm ne).eventually (h1 (normalize (a i)) ⟨1,by simp [r,← stop]⟩)
  have e0 (j) (h : j ≠ i) : ∀ᶠ x in 𝓝 (a j), T x = 0 := by
    refine (cnorm (show a j ≠ 0 by rw [fixed j h]; exact nz j)).eventually (h0 _ ?_)
    refine mem_iUnion.mpr ⟨⟨j,h⟩,0,?_⟩
    exact congrArg NormedSpace.normalize ((L 0).symm_apply_eq.mpr (show b j = L 0 (a j) by rw [start,fixed j h]))
  refine ⟨p,?_,?_,?_,e1.mono (fun x hx => by simp [p,hx]),fun j h =>
    (e0 j h).mono (fun x hx => by simp [p,hx,start])⟩
  · intro x hx
    exact (cl.continuousAt.comp ((f.continuous.continuousAt.comp
      (cnorm hx)).prodMk_nhds continuousAt_id)).continuousWithinAt
  · intro s hs x
    simp [p,T,normalize_smul_of_pos hs]
  · intro x hx
    refine ⟨by simpa [p] using hx.1,?_⟩
    intro j s hs eq
    have e : x = s • (L (T x)).symm (b j) := by
      simpa [p] using congrArg (L (T x)).symm eq
    have he : normalize x = r j (T x) := by
      conv => lhs; rw [e,normalize_smul_of_pos hs]
    by_cases h : j = i
    · subst j
      have ht : T x = 1 := (h1 _ ⟨T x,he.symm⟩).self_of_nhds
      exact hx.2 i s hs (by simpa [ht,← stop] using e)
    · have ht : T x = 0 := (h0 _ (mem_iUnion.mpr ⟨⟨j,h⟩,T x,he.symm⟩)).self_of_nhds
      exact hx.2 j s hs (by rw [fixed j h]; simpa [p,ht,start] using eq)
end Motion

namespace Motion

/-- A change of ray configuration with specified linear maps on the germs. -/
def Carries {l : ℕ} (a : Fin n → E k) (b : Fin n → E l)
    (D : Fin n → E k →ₗ[ℝ] E l) : Prop :=
  ∃ p : E k → E l, ContinuousOn p {x | x ≠ 0} ∧
    (∀ (s : ℝ), 0 < s → ∀ x, p (s • x) = s • p x) ∧
    MapsTo p (outside a) (outside b) ∧
    ∀ i, D i (a i) = b i ∧ ∀ᶠ x in 𝓝 (a i), p x = D i x

theorem Carries.refl (a : Fin n → E k) : Carries a a (fun _ => LinearMap.id) :=
  ⟨id,continuous_id.continuousOn,fun _ _ _ => rfl,fun _ h => h,
    fun _ => ⟨rfl,Eventually.of_forall fun _ => rfl⟩⟩

theorem Carries.trans {l m : ℕ} {a : Fin n → E k} {b : Fin n → E l} {c : Fin n → E m}
    {D : Fin n → E k →ₗ[ℝ] E l} {B : Fin n → E l →ₗ[ℝ] E m}
    (f : Carries a b D) (g : Carries b c B) (nb : ∀ i, b i ≠ 0) :
    Carries a c (fun i => (B i).comp (D i)) := by
  obtain ⟨p,cp,hp,mp,ep⟩ := f
  obtain ⟨q,cq,hq,mq,eq⟩ := g
  refine ⟨q ∘ p,cq.comp cp ?_,?_,mq.comp mp,?_⟩
  · intro x hx
    by_cases h : ∀ i (s : ℝ), 0 < s → x ≠ s • a i
    · exact (mp ⟨hx,h⟩).1
    push Not at h
    obtain ⟨i,s,hs,rfl⟩ := h
    change p _ ≠ 0
    rw [hp s hs,(ep i).2.self_of_nhds,(ep i).1]
    exact smul_ne_zero hs.ne' (nb i)
  · intro s hs x; simp only [Function.comp_apply,hp s hs,hq s hs]
  · intro i
    refine ⟨by rw [LinearMap.comp_apply,(ep i).1,(eq i).1],?_⟩
    have t : Tendsto (D i) (𝓝 (a i)) (𝓝 (b i)) := by
      rw [← (ep i).1]
      exact (D i).continuous_of_finiteDimensional.continuousAt
    filter_upwards [(ep i).2,t.eventually (eq i).2] with x hx ex
    rw [Function.comp_apply,hx,ex,LinearMap.comp_apply]

theorem approach {X : Type} [TopologicalSpace X] [CompactSpace X]
    {v : X → E k} (cv : Continuous v) {c : E k} {P : E k → Prop}
    (h : ∀ᶠ x in 𝓝 c, P x) :
    ∀ᶠ t : ℝ in atTop, ∀ x, P (c + t⁻¹ • v x) := by
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨r,hr⟩ := (isCompact_range cv).isBounded.exists_norm_le
  have t : Tendsto (fun s : ℝ => ‖s⁻¹‖ * r) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).norm.mul_const r
  filter_upwards [t.eventually (gt_mem_nhds hε)] with s hs x
  apply sub
  rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hr _ (mem_range_self x)) (norm_nonneg _)) hs

theorem reposition_of_carries (m : Round F)
    (h : ∀ (c a : Fin F.n → V F.S), Function.Injective c → (∀ i j, 0 < a i j) →
      ∃ D, Carries m.c (Chart.point ∘ c) D ∧
        ∀ i x, D i ((caps m).width • m.R i (radial F x)) =
          Chart.vertical (a i * F.sphere.radial x)) : Reposition m := by
  intro c a ic ha
  obtain ⟨D,⟨p,cp,hp,mp,ep⟩,e⟩ := h c a ic ha
  refine ⟨p,cp.mono (fun x hx => hx.1),mp,?_⟩
  intro i
  let : CompactSpace F.S := F.sphere.closed.1
  have cr : Continuous (radial F) := continuous_pi fun j =>
    (continuous_apply _).comp F.sphere.emb.continuous
  let v := fun x => (caps m).width • m.R i (radial F x)
  have cv : Continuous v :=
    (continuous_const (y := (caps m).width)).smul ((m.R i).continuous_of_finiteDimensional.comp cr)
  filter_upwards [approach cv (ep i).2,eventually_gt_atTop (0:ℝ)] with t ht hpos x
  have eq : t • m.c i + v x = t • (m.c i + t⁻¹ • v x) := by
    rw [smul_add,smul_inv_smul₀ hpos.ne']
  change p (t • m.c i + v x) = _
  rw [eq,hp t hpos,ht x,map_add,map_smul,smul_add,smul_inv_smul₀ hpos.ne',(ep i).1]
  exact congrArg (fun u => t • Chart.point (c i) + u) (e i x)
end Motion

namespace Frames
open LinearMap Module
abbrev Aut (k : ℕ) := E k ≃ₗ[ℝ] E k
def Pos (e : Aut k) := 0 < e.toLinearMap.det

theorem Pos.trans {e f : Aut k} (he : Pos e) (hf : Pos f) : Pos (e.trans f) := by
  change 0 < (f.toLinearMap.comp e.toLinearMap).det
  rw [LinearMap.det_comp]
  exact mul_pos hf he

theorem Pos.symm {e : Aut k} (he : Pos e) : Pos e.symm := by
  have h : (e.symm.toLinearMap.comp e.toLinearMap).det = 1 := by
    rw [show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id by ext; simp,det_id]
  rw [det_comp] at h
  exact pos_of_mul_pos_left (by rw [h]; norm_num) (le_of_lt he)

variable (P : Aut k → Prop)
    (mul : ∀ e f, P e → P f → P (e.trans f))

def Moves (W : Submodule ℝ (E k)) (x y : E k) :=
  ∃ e : Aut k, Pos e ∧ P e ∧ W ≤ e.fixedSubmodule ∧ e x = y

theorem step {W : Submodule ℝ (E k)} (x y : E k)
    (f : Dual ℝ (E k)) (hf : W.map f = ⊥) (hx : 0 < f x) (hy : 0 < f y)
    (gen : ∀ e : Aut k, W ≤ e.fixedSubmodule → Pos e →
      e ∈ LinearEquiv.dilatransvections ℝ (E k) → P e) : Moves P W x y := by
  let v := (f x)⁻¹ • (y-x)
  have h : 0 < 1 + f v := by
    simp only [v,map_smul,map_sub,smul_eq_mul]
    field_simp
    linarith
  let e : Aut k := LinearEquiv.dilatransvection (isUnit_iff_ne_zero.mpr h.ne')
  have hw : W ≤ e.fixedSubmodule := by
    intro z hz
    have h0 : f z = 0 := by
      have hh : f z ∈ W.map f := ⟨z,hz,rfl⟩
      simpa [hf] using hh
    change e z = z
    simp [e,LinearEquiv.dilatransvection.apply,h0]
  have he : Pos e := by simpa [Pos,e] using h
  refine ⟨e,he,gen e hw he (by simp [e]),hw,?_⟩
  rw [show e x = x + f x • v from rfl]
  unfold v
  rw [smul_inv_smul₀ hx.ne',add_sub_cancel]

include mul in
theorem moves_of_codim {W : Submodule ℝ (E k)} (hW : 1 < Module.rank ℝ (E k ⧸ W))
    (gen : ∀ e : Aut k, W ≤ e.fixedSubmodule → Pos e →
      e ∈ LinearEquiv.dilatransvections ℝ (E k) → P e)
    {x y : E k} (hx : x ∉ W) (hy : y ∉ W) : Moves P W x y := by
  apply (isPathConnected_compl_of_one_lt_codim hW).isConnected.isPreconnected.induction₂'
    (Moves P W) _ _ hx hy
  · intro u hu
    obtain ⟨f,hf,hWf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (show u ∉ W from hu) inferInstance
    have aux : ∃ g : Dual ℝ (E k), W.map g = ⊥ ∧ 0 < g u := by
      rcases lt_or_gt_of_ne hf with h|h
      · refine ⟨-f,?_,by simpa using h⟩
        apply bot_unique
        rintro _ ⟨z,hz,rfl⟩
        have z0 : f z ∈ W.map f := ⟨z,hz,rfl⟩
        simp [hWf] at z0
        simp [z0]
      · exact ⟨f,hWf,h⟩
    obtain ⟨g,hg,hgu⟩ := aux
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [g.continuous_of_finiteDimensional.continuousAt.eventually
      (lt_mem_nhds hgu)] with v hv
    exact ⟨step P u v g hg hgu hv gen,step P v u g hg hv hgu gen⟩
  · rintro u v w _ _ _ ⟨e,he,pe,we,eu⟩ ⟨f,hf,pf,wf,fv⟩
    refine ⟨_,he.trans hf,mul _ _ pe pf,?_,by rw [LinearEquiv.trans_apply,eu,fv]⟩
    intro z hz
    change f (e z) = z
    rw [show e z = z from we hz]
    exact wf hz

include mul in
theorem positive_induction (c : E k)
    (gen : ∀ e : Aut k, e c = c → Pos e →
      e ∈ LinearEquiv.dilatransvections ℝ (E k) → P e)
    (e : Aut k) (hc : e c = c) (he : Pos e) : P e := by
  by_cases h : e ∈ LinearEquiv.dilatransvections ℝ (E k)
  · exact gen e hc he h
  have codim := lt_of_not_ge (mt LinearEquiv.mem_dilatransvections_iff_rank_quotient.mpr h)
  have ex : ∃ x, x ∉ e.fixedSubmodule := by
    by_contra! hall
    have eq : e = LinearEquiv.refl ℝ (E k) := LinearEquiv.ext fun x => hall x
    subst e
    exact h (by simp)
  obtain ⟨x,hx⟩ := ex
  have neq : e x ∉ e.fixedSubmodule := fun eq => hx (e.injective eq)
  obtain ⟨f,hf,pf,wf,fx⟩ := moves_of_codim P mul codim
    (fun f hw => gen f (hw (show c ∈ e.fixedSubmodule from hc))) hx neq
  let g := e.trans f.symm
  have le : e.fixedSubmodule ≤ g.fixedSubmodule := by
    intro z hz
    exact f.symm_apply_eq.mpr ((show e z = z from hz).trans (show f z = z from wf hz).symm)
  have lt : e.fixedSubmodule < g.fixedSubmodule :=
    lt_of_le_not_ge le fun h => hx (h (show x ∈ g.fixedSubmodule from f.symm_apply_eq.mpr fx.symm))
  have pg := positive_induction c gen g (le (show c ∈ e.fixedSubmodule from hc)) (he.trans hf.symm)
  have eq : g.trans f = e := by ext; simp [g]
  exact eq ▸ mul g f pg pf
termination_by finrank ℝ (E k) - finrank ℝ e.fixedSubmodule
decreasing_by
  exact Nat.sub_lt_sub_left ((Submodule.finrank_lt_finrank_of_lt lt).trans_le g.fixedSubmodule.finrank_le) (Submodule.finrank_lt_finrank_of_lt lt)

end Frames

namespace Frames
open Module Motion NormedSpace

def stretch (f : Dual ℝ (E k)) (v : E k) (h : 0 < 1 + f v) (t : Time) : Aut k :=
  LinearEquiv.dilatransvection (f := f) (v := t.val • v) (by
    rw [isUnit_iff_ne_zero,map_smul,smul_eq_mul]
    exact ne_of_gt (by
      rcases t.property.1.eq_or_lt with he|he
      · rw [← he]; norm_num
      nlinarith [mul_pos he h,t.property.2]))

variable {f : Dual ℝ (E k)} {v : E k} {h : 0 < 1 + f v}

theorem stretch_apply (t : Time) (x : E k) :
    stretch f v h t x = x + f x • t.val • v := rfl
theorem stretch_zero (x : E k) : stretch f v h 0 x = x := by simp [stretch_apply]
theorem stretch_one (x : E k) : stretch f v h 1 x = x + f x • v := by simp [stretch_apply]

theorem stretch_cont (f : Dual ℝ (E k)) (v : E k) (h : 0 < 1 + f v) :
    Continuous (fun p : Time × E k => stretch f v h p.1 p.2) := by
  simp only [stretch_apply]
  have cf := f.continuous_of_finiteDimensional
  fun_prop

theorem stretch_inv (f : Dual ℝ (E k)) (v : E k) (h : 0 < 1 + f v) :
    Continuous (fun p : Time × E k => (stretch f v h p.1).symm p.2) := by
  have cf := f.continuous_of_finiteDimensional
  have hn (p : Time × E k) : 1 + f (p.1.val • v) ≠ 0 := by
    rw [map_smul,smul_eq_mul]
    exact ne_of_gt (by
      rcases p.1.property.1.eq_or_lt with he|he
      · rw [← he]; norm_num
      nlinarith [mul_pos he h,p.1.property.2])
  have formula (p : Time × E k) : (stretch f v h p.1).symm p.2 =
      p.2 + f p.2 • (-(1 + f (p.1.val • v))⁻¹) • p.1.val • v := by
    apply (stretch f v h p.1).injective
    rw [LinearEquiv.apply_symm_apply,stretch_apply,map_add,map_smul,map_smul]
    simp only [smul_eq_mul,smul_smul,add_assoc,← add_smul]
    have hx := hn p
    simp only [map_smul,smul_eq_mul] at hx ⊢
    rw [show f p.2 * (-(1 + p.1.val * f v)⁻¹ * p.1.val) +
      (f p.2 + f p.2 * (-(1 + p.1.val * f v)⁻¹ * p.1.val * f v)) * p.1.val = 0 by
        field_simp; ring,zero_smul,add_zero]
  simp only [formula]
  fun_prop (disch := exact hn _)

def oneAt (i : Fin n) (e : Aut k) (j : Fin n) : E k →ₗ[ℝ] E k :=
  if j = i then e.toLinearMap else LinearMap.id

theorem one_trans {a b c : Fin n → E k} {i : Fin n} {e g : Aut k}
    (p : Carries a b (oneAt i e)) (q : Carries b c (oneAt i g)) (nb : ∀ j, b j ≠ 0) :
    Carries a c (oneAt i (e.trans g)) := by
  convert p.trans q nb using 1
  ext j x
  by_cases hj : j = i <;> simp [oneAt,hj]

theorem one_stretch (a b : Fin n → E k) (i : Fin n)
    (f : Dual ℝ (E k)) (v : E k) (h : 0 < 1 + f v)
    (stop : stretch f v h 1 (a i) = b i)
    (fixed : ∀ j, j ≠ i → a j = b j) (nz : ∀ j, b j ≠ 0)
    (sep : ∀ j, j ≠ i → ∀ s t,
      normalize ((stretch f v h s).symm (b i)) ≠ normalize ((stretch f v h t).symm (b j))) :
    Carries a b (oneAt i (stretch f v h 1)) := by
  obtain ⟨p,cp,hp,mp,ep,fp⟩ := localize a b i (stretch f v h) (stretch_cont f v h)
    (stretch_inv f v h) stretch_zero stop fixed nz sep
  refine ⟨p,cp,hp,mp,?_⟩
  intro j
  by_cases hj : j = i
  · subst j; simpa [oneAt,stop] using ep
  · simpa [oneAt,hj,fixed j hj] using (show ∀ᶠ x in 𝓝 (b j), p x = x by
      rw [← fixed j hj]; exact fp j hj)

theorem same_direction {x y : E k} (hx : x ≠ 0) (hy : y ≠ 0)
    (e : normalize x = normalize y) : ∃ t : ℝ, 0 < t ∧ x = t • y := by
  refine ⟨‖x‖ * ‖y‖⁻¹,mul_pos (norm_pos_iff.mpr hx) (inv_pos.mpr (norm_pos_iff.mpr hy)),?_⟩
  rw [mul_smul,show ‖y‖⁻¹ • y = normalize y from rfl,← e,norm_smul_normalize]

theorem adjust (a : Fin n → E k) (na : ∀ j, a j ≠ 0)
    (ia : Function.Injective (NormedSpace.normalize ∘ a)) (i : Fin n)
    (e : Aut k) (hc : e (a i) = a i) (he : Pos e) : Carries a a (oneAt i e) := by
  apply positive_induction (fun D => Carries a a (oneAt i D))
    (fun _ _ p q => one_trans p q na) (a i) _ e hc he
  rintro D fixD pos ⟨f,v,eq⟩
  have h : 0 < 1 + f v := by unfold Pos at pos; rwa [eq,LinearMap.transvection.det] at pos
  have last : stretch f v h 1 = D := by
    apply LinearEquiv.ext
    intro x
    change _ = D.toLinearMap x
    rw [eq,stretch_one,LinearMap.transvection.apply]
  have fix (t : Time) : stretch f v h t (a i) = a i := by
    rw [← last,stretch_one,add_eq_left] at fixD
    rw [stretch_apply,smul_comm,fixD,smul_zero,add_zero]
  rw [← last]
  apply one_stretch _ _ _ _ _ _ (fix 1) (fun _ _ => rfl) na
  intro j ne s t hh
  rw [show (stretch f v h s).symm (a i) = a i from
    (stretch f v h s).symm_apply_eq.mpr (fix s).symm] at hh
  obtain ⟨r,hr,er⟩ := same_direction (na i) (by simpa using na j) hh
  have eq' := congrArg (stretch f v h t) er
  rw [fix,map_smul,LinearEquiv.apply_symm_apply] at eq'
  apply ne
  apply ia
  simp only [Function.comp_apply,eq',normalize_smul_of_pos hr]

end Frames

namespace Rays
open Frames Motion NormedSpace Module

def Clean (a : Fin n → E k) :=
  (∀ i, a i ≠ 0) ∧ Function.Injective (NormedSpace.normalize ∘ a)

def spare (a : Fin n → E k) (i : Fin n) (z : E k) :=
  ∀ j, z ∉ Submodule.span ℝ ({a i,a j} : Set (E k))

theorem fresh {ι : Type} [Finite ι] (hk : 2 < k) (x y : ι → E k) :
    ∃ z, ∀ i, z ∉ Submodule.span ℝ ({x i,y i} : Set (E k)) := by
  apply Submodule.exists_forall_notMem_of_forall_ne_top
  intro i he
  have h : finrank ℝ (Submodule.span ℝ ({x i,y i} : Set (E k))) ≤ 2 :=
    (finrank_span_le_card _).trans (by
      simp only [Set.toFinset_insert,Set.toFinset_singleton]
      exact (Finset.card_insert_le _ _).trans (by simp))
  rw [he,finrank_top] at h
  simp [E] at h
  omega

theorem dual {a : Fin n → E k} {i : Fin n} {z : E k} (hz : spare a i z) (j : Fin n) :
    ∃ f : Dual ℝ (E k), f z = 1 ∧ f (a i) = 0 ∧ f (a j) = 0 := by
  obtain ⟨f,hf,eq⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (hz j) inferInstance
  have aux (x) (h : x ∈ ({a i,a j} : Set (E k))) : f x = 0 := by
    have hx : f x ∈ (Submodule.span ℝ ({a i,a j} : Set (E k))).map f :=
      ⟨x,Submodule.subset_span h,rfl⟩
    simpa [eq] using hx
  exact ⟨(f z)⁻¹ • f,by simp [hf],by simp [aux (a i) (by simp)],by simp [aux (a j) (by simp)]⟩

theorem pair {a : Fin n → E k} {i : Fin n} {z : E k} (ha : Clean a) (hz : spare a i z) :
    ∃ f : Dual ℝ (E k), f (a i) = 1 ∧ f z = 1 := by
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one ℝ (ha.1 i)
  obtain ⟨g,hg,eg,_⟩ := dual hz i
  exact ⟨f + (1 - f z) • g,by simp [hf,eg],by simp [hg]⟩

theorem line {a : Fin n → E k} {i : Fin n} {z : E k} (ha : Clean a) (hz : spare a i z)
    (j : Fin n) (hj : j ≠ i) (r t : ℝ) (hr : 0 < r) :
    a i + t • (z - a i) ≠ r • a j := by
  intro e
  obtain ⟨g,hg,ei,ej⟩ := dual hz j
  have eq := congrArg g e
  simp [hg,ei,ej] at eq
  rw [eq,zero_smul,add_zero] at e
  exact hj (ha.2 (by simp [Function.comp_apply,e,normalize_smul_of_pos hr]))

theorem shear {a b : Fin n → E k} {i : Fin n} (nb : ∀ j, b j ≠ 0)
    (fixed : ∀ j, j ≠ i → a j = b j)
    (f : Dual ℝ (E k)) (fa : f (a i) = 1) (fb : f (b i) = 1)
    (ok : ∀ j, j ≠ i → ∀ r t : ℝ, 0 < r → a i + t • (b i - a i) ≠ r • b j) :
    ∃ e : Aut k, Pos e ∧ Carries a b (oneAt i e) := by
  let v := b i - a i
  have fv : f v = 0 := by simp [v,fa,fb]
  have h : 0 < 1 + f v := by simp [fv]
  let L := stretch f v h
  refine ⟨L 1,?_,one_stretch _ _ _ f v h ?_ fixed nb ?_⟩
  · simpa [L,Pos,stretch] using h
  · rw [stretch_one,fa,one_smul]; exact add_sub_cancel _ _
  intro j hj s t eq
  obtain ⟨r,hr,er⟩ := same_direction (by simpa using nb i) (by simpa using nb j) eq
  have es : (L s).symm (b i) = b i - s.val • v := by
    apply (L s).symm_apply_eq.mpr
    simp [L,stretch_apply,fv,fb]
  have ee := congrArg (L t) er
  change L t ((L s).symm (b i)) = L t (r • (L t).symm (b j)) at ee
  rw [es,map_smul,LinearEquiv.apply_symm_apply] at ee
  simp only [L,stretch_apply,map_sub,map_smul,fv,fb,one_smul] at ee
  apply ok j hj r (1-s.val+t.val) hr
  rw [← ee]
  unfold v
  module

def Free (a b : Fin n → E k) :=
  ∃ e : Fin n → Aut k, (∀ i, Pos (e i)) ∧ Carries a b (fun i => (e i).toLinearMap)

theorem Free.trans {a b c : Fin n → E k} (ab : Free a b) (bc : Free b c) (hb : Clean b) :
    Free a c := by
  obtain ⟨e,he,ce⟩ := ab
  obtain ⟨g,hg,cg⟩ := bc
  exact ⟨fun i => (e i).trans (g i),fun i => (he i).trans (hg i),ce.trans cg hb.1⟩

theorem free_one {a b : Fin n → E k} {i : Fin n}
    (h : ∃ e : Aut k, Pos e ∧ Carries a b (oneAt i e)) : Free a b := by
  obtain ⟨e,he,ce⟩ := h
  refine ⟨fun j => if j = i then e else LinearEquiv.refl ℝ _,?_,?_⟩
  · intro j; dsimp only; split
    · exact he
    · simp [Pos]
  · convert ce using 1
    funext j
    simp only [oneAt]
    split <;> rfl

theorem replace {a : Fin n → E k} {i : Fin n} {z : E k} (ha : Clean a) (hz : spare a i z) :
    let b := Function.update a i z
    Clean b ∧ Free a b ∧ Free b a := by
  let b := Function.update a i z
  have bi : b i = z := Function.update_self _ _ _
  have bj (j) (h : j ≠ i) : b j = a j := Function.update_of_ne h _ _
  have nz : z ≠ 0 := fun e => hz i (e.symm ▸ Submodule.zero_mem _)
  have nb (j) : b j ≠ 0 := by
    by_cases h : j = i
    · rwa [h,bi]
    · rw [bj j h]; exact ha.1 j
  have diff (j) (h : j ≠ i) : normalize (b i) ≠ normalize (b j) := by
    rw [bi,bj j h]
    intro e
    obtain ⟨r,hr,er⟩ := same_direction nz (ha.1 j) e
    exact line ha hz j h r 1 hr (by rw [one_smul,add_sub_cancel,er])
  obtain ⟨f,fa,fz⟩ := pair ha hz
  refine ⟨⟨nb,?_⟩,free_one (i := i) ?_,free_one (i := i) ?_⟩
  · intro j l e
    change normalize (b j) = normalize (b l) at e
    by_cases hj : j = i
    · subst j; exact (by_contra fun h => diff l (Ne.symm h) e)
    by_cases hl : l = i
    · subst l; exact False.elim (diff j hj e.symm)
    rw [bj j hj,bj l hl] at e
    exact ha.2 e
  · apply shear nb (fun j hj => (bj j hj).symm) f fa (bi.symm ▸ fz)
    intro j hj r t hr
    rw [bi,bj j hj]
    exact line ha hz j hj r t hr
  · apply shear ha.1 bj f (bi.symm ▸ fz) fa
    intro j hj r t hr
    rw [bi,show z + t • (a i - z) = a i + (1-t) • (z-a i) by module]
    exact line ha hz j hj r _ hr

theorem free (hk : 2 < k) {a b : Fin n → E k} (ha : Clean a) (hb : Clean b) :
    Free a b := by
  suffices ∀ s : Finset (Fin n), ∀ a b : Fin n → E k, Clean a → Clean b →
      (∀ j, j ∉ s → a j = b j) → Free a b from
    this Finset.univ a b ha hb (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro a b _ _ h
    have e : a = b := funext fun j => h j (by simp)
    subst b
    exact ⟨fun _ => LinearEquiv.refl ℝ _,fun _ => by simp [Pos],Carries.refl a⟩
  | @insert i s hi ih =>
    intro a b ha hb h
    obtain ⟨z,hz⟩ := fresh hk (fun p : Bool × Fin n => if p.1 then a i else b i)
      (fun p => if p.1 then a p.2 else b p.2)
    obtain ⟨ha',aa',_⟩ := replace (i := i) (z := z) ha (fun j => hz (true,j))
    obtain ⟨hb',_,b'b⟩ := replace (i := i) (z := z) hb (fun j => hz (false,j))
    refine (aa'.trans (ih _ _ ha' hb' ?_) ha').trans b'b hb'
    intro j hj
    by_cases e : j = i
    · simp [e]
    · simpa [Function.update_of_ne e] using h j (by simp [e,hj])

theorem adjust_all (b : Fin n → E k) (hb : Clean b) (D : Fin n → Aut k)
    (p : ∀ i, Pos (D i)) (fix : ∀ i, D i (b i) = b i) :
    Carries b b (fun i => (D i).toLinearMap) := by
  let L := fun (s : Finset (Fin n)) j =>
    if j ∈ s then (D j).toLinearMap else LinearMap.id
  suffices ∀ s, Carries b b (L s) by simpa [L] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa [L] using Carries.refl b
  | @insert i s hi ih =>
    have ch := adjust b hb.1 hb.2 i (D i) (fix i) (p i)
    convert ih.trans ch hb.1 using 1
    ext j x
    by_cases e : j = i
    · simp [L,oneAt,e,hi]
    · simp [L,oneAt,e]

theorem positive (hk : 2 < k) {a b : Fin n → E k} (ha : Clean a) (hb : Clean b)
    (D : Fin n → Aut k) (p : ∀ i, Pos (D i)) (e : ∀ i, D i (a i) = b i) :
    Carries a b (fun i => (D i).toLinearMap) := by
  obtain ⟨g,pg,cg⟩ := free hk ha hb
  have ge (i) : g i (a i) = b i := by
    obtain ⟨_,_,_,_,eq⟩ := cg
    exact (eq i).1
  let B := fun i => (g i).symm.trans (D i)
  have h := adjust_all b hb B (fun i => (pg i).symm.trans (p i))
    (fun i => by simp [B,← ge i,e])
  convert cg.trans h hb.1 using 1
  ext j x
  simp [B]

theorem general {l : ℕ} (hl : 2 < l) {a : Fin n → E k} {b : Fin n → E l}
    (ha : Clean a) (hb : Clean b) (D : Fin n → E k ≃ₗ[ℝ] E l)
    (e : ∀ i, D i (a i) = b i) (B : E k ≃ₗ[ℝ] E l)
    (p : ∀ i, Pos (B.symm.trans (D i))) :
    Carries a b (fun i => (D i).toLinearMap) := by
  have nz (i) : B (a i) ≠ 0 := by simpa using ha.1 i
  have hB : Clean (B ∘ a) := by
    refine ⟨nz,?_⟩
    intro i j eq
    obtain ⟨r,hr,er⟩ := same_direction (nz i) (nz j) eq
    rw [← map_smul] at er
    apply ha.2
    simp only [Function.comp_apply,B.injective er,normalize_smul_of_pos hr]
  have cB : Carries a (B ∘ a) (fun _ => B.toLinearMap) := by
    refine ⟨B,B.toLinearMap.continuous_of_finiteDimensional.continuousOn,
      fun s _ x => map_smul B s x,?_,fun _ => ⟨rfl,Eventually.of_forall fun _ => rfl⟩⟩
    intro x hx
    refine ⟨by simpa using hx.1,?_⟩
    intro i s hs eq
    rw [Function.comp_apply,← map_smul] at eq
    exact hx.2 i s hs (B.injective eq)
  have H := positive hl hB hb _ p (fun i => by simp [e])
  convert cB.trans H hB.1 using 1
  ext j x
  simp

end Rays

namespace Change
open Frames Chart Motion Rays

def low (a : E k) : E k →ₗ[ℝ] E (k+1) where
  toFun x := vertical (a*x)
  map_add' x y := by ext j; cases j using Fin.cases <;> simp [vertical,mul_add]
  map_smul' t x := by
    ext j; cases j using Fin.cases <;> simp [vertical]

theorem low_pos (c a : E k) (ha : ∀ j, 0 < a j) :
    0 < (axes (point c) (low a)).det := by
  rw [Matrix.det_of_isLowerTriangular]
  · apply Finset.prod_pos
    intro j _
    cases j using Fin.cases with
    | zero => simp [axes,point]
    | succ j => simpa [axes,low,vertical] using ha j
  · intro i j hij
    change i < j at hij
    cases j using Fin.cases with
    | zero => exact False.elim ((Fin.not_lt_zero i) hij)
    | succ j =>
      cases i using Fin.cases with
      | zero => simp [axes,low,vertical]
      | succ i =>
        have ne : i ≠ j := (Fin.succ_lt_succ_iff.mp hij).ne
        simp [axes,low,vertical,ne]

def frame (c : E (k+1)) (R : E k →ₗ[ℝ] E (k+1)) (h : (axes c R).det ≠ 0) :
    Aut (k+1) :=
  (axes c R).toLin'.equivOfDetNeZero (by rwa [LinearMap.det_toLin'])

variable {c : E (k+1)} {R : E k →ₗ[ℝ] E (k+1)} {h : (axes c R).det ≠ 0}

theorem frame_det : (frame c R h).toLinearMap.det = (axes c R).det :=
  LinearMap.det_toLin' _

theorem frame_head : frame c R h (point 0) = c := by
  change (axes c R).toLin' (point 0) = _
  rw [Matrix.toLin'_apply]
  ext j
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,point,axes]

theorem frame_tail (x : E k) : frame c R h (vertical x) = R x := by
  change (axes c R).toLin' (vertical x) = _
  rw [Matrix.toLin'_apply]
  ext j
  have he : ∑ l, (x l) • (Pi.single l 1 : E k) = x := by
    ext t; simp [Finset.sum_apply,Pi.single_apply]
  have ht := congrArg (fun z => R z j) he
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at ht
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,vertical,axes,mul_comm] using ht

theorem centers (C : Caps k n) : Clean C.c := by
  have nz (i) : C.c i ≠ 0 := by
    intro e; have h := C.unit i; simp [q,e] at h
  refine ⟨nz,?_⟩
  intro i j eq
  by_contra h
  obtain ⟨r,hr,er⟩ := same_direction (nz i) (nz j) eq
  exact h (Push.unique C (Push.axis C i 1 one_pos)
    (show (1:ℝ) • C.c i ∈ Push.sector C j by rw [one_smul,er]; exact Push.axis C j r hr))

theorem points {b : Fin n → E k} (ib : Function.Injective b) : Clean (point ∘ b) := by
  have nz (i) : point (b i) ≠ 0 := fun h => by simpa [point] using congrFun h 0
  refine ⟨nz,?_⟩
  intro i j eq
  obtain ⟨r,hr,er⟩ := same_direction (nz i) (nz j) eq
  have : r = 1 := by simpa [point] using (congrFun er 0).symm
  subst r
  apply ib
  ext l
  simpa [point] using congrFun er l.succ


theorem pos_ratio {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d) (ha : a ≠ 0) (hb : b ≠ 0)
    (e : NormalSpec.polarity a = NormalSpec.polarity b) :
    0 < (c * a⁻¹)⁻¹ * (d * b⁻¹) := by
  unfold NormalSpec.polarity at e
  split at e <;> split at e
  · positivity
  · norm_num at e
  · norm_num at e
  · exact mul_pos_of_neg_of_neg
      (inv_lt_zero'.mpr (mul_neg_of_pos_of_neg hc (inv_lt_zero'.mpr (lt_of_le_of_ne (le_of_not_gt (by assumption)) ha))))
      (mul_neg_of_pos_of_neg hd (inv_lt_zero'.mpr (lt_of_le_of_ne (le_of_not_gt (by assumption)) hb)))

theorem ratio (B D : Aut k) :
    (B.symm.trans D).toLinearMap.det =
      B.toLinearMap.det⁻¹ * D.toLinearMap.det := by
  change (D.toLinearMap.comp B.symm.toLinearMap).det = _
  rw [LinearMap.det_comp,LinearEquiv.det_coe_symm,mul_comm]

theorem matched {l : ℕ} (hd : l = k) (hk : 2 < k+2)
    (C : Caps k n) (j : Fin n) (c a : Fin n → E (l+1))
    (ic : Function.Injective c) (ha : ∀ i r, 0 < a i r) :
    ∃ D, Carries C.c (Chart.point ∘ c) D ∧
      ∀ i (x : E (l+1)), D i (C.width • C.R i
        (fun r => x (Fin.cast (congrArg Nat.succ hd.symm) r))) = vertical (a i * x) := by
  subst l
  let A := fun i => C.width⁻¹ • a i
  have pa (i r) : 0 < A i r := mul_pos (inv_pos.mpr C.width_pos) (ha i r)
  have lp (i) := low_pos (c i) (A i) (pa i)
  let U := fun i => frame (C.c i) (C.R i) (C.axis_ne i)
  let T := fun i => frame (point (c i)) (low (A i)) (lp i).ne'
  let D := fun i => (U i).symm.trans (T i)
  have de (i) : D i (C.c i) = point (c i) := by
    have hu : U i (point 0) = C.c i := frame_head
    change T i ((U i).symm (C.c i)) = _
    rw [← hu,LinearEquiv.symm_apply_apply]
    exact frame_head
  have det (i) : (D i).toLinearMap.det =
      (axes (point (c i)) (low (A i))).det * (axes (C.c i) (C.R i)).det⁻¹ := by
    rw [show D i = (U i).symm.trans (T i) from rfl,ratio,mul_comm]
    unfold U T
    rw [frame_det,frame_det]
  refine ⟨fun i => (D i).toLinearMap,
    general hk (centers C) (points ic) D de (D j) ?_,?_⟩
  · intro i
    unfold Pos
    rw [ratio,det,det]
    exact pos_ratio (lp j) (lp i) (C.axis_ne j) (C.axis_ne i) (C.common j i)
  · intro i x
    change D i (C.width • C.R i x) = _
    have hu : U i (vertical x) = C.R i x := frame_tail x
    rw [map_smul,← hu]
    change C.width • T i ((U i).symm (U i (vertical x))) = _
    rw [LinearEquiv.symm_apply_apply]
    have ht : T i (vertical x) = vertical (A i * x) := frame_tail x
    rw [ht]
    ext r
    cases r using Fin.cases with
    | zero => simp [vertical]
    | succ r =>
      simp [vertical,A,← mul_assoc,C.width_pos.ne']

theorem reposition (F : Family) (m : Round F) : Reposition m := by
  by_cases hn : F.n = 0
  · exact empty_reposition m hn
  apply reposition_of_carries
  intro c a ic ha
  have hp := F.sphere.pos
  have hd := F.eqdim
  obtain ⟨D,carry,eq⟩ := matched F.eqdim (by omega) (caps m)
    ⟨0,Nat.pos_of_ne_zero hn⟩ c a ic ha
  exact ⟨D,carry,fun i x => eq i (F.sphere.radial x)⟩

end Change

theorem extension : OddNullExtensionSpec.conclusion :=
  extension_of_reposition Change.reposition

end IndexGeometry.TOP08.OddNullExtension
