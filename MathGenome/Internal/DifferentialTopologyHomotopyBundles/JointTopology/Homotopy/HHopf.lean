import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HHopf
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCGMaps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace JointTopology.Homotopy.HHopf
open Bundles.Grass Bundles.Frames Topology NormedSpace HCG
open scoped ComplexConjugate InnerProductSpace unitInterval
set_option maxHeartbeats 800000

lemma unit (x : S) : ‖x.val‖ = 1 := by simp
lemma nz (x : S) : x.val ≠ 0 := norm_ne_zero_iff.mp ((unit x).symm ▸ one_ne_zero : ‖x.val‖ ≠ 0)

def pad (x : V) (n : ℕ) : ℂ := if h : n < 2 then x ⟨n,h⟩ else 0
@[simp] lemma pad_fin (x : V) (j : Fin 2) : pad x j.val = x j := by exact dite_eq_left j.isLt

def frame (x : S) : F where
  eval := {
    toFun := fun u => u 0 • pad x.val
    map_add' := by intros; simp [add_smul]
    map_smul' := by intros; simp [smul_smul] }
  inj := by
    intro u v h
    change u 0 • pad x.val = v 0 • pad x.val at h
    have ne : pad x.val ≠ 0 := by
      intro he
      apply nz x
      ext j
      simpa using congrFun he j.val
    funext j
    rw [Subsingleton.elim j 0]
    exact smul_left_injective ℂ ne h
  orth := by
    refine ⟨2, le_rfl, ?_, ?_⟩
    · intro u i hi
      change u 0 * pad x.val i = 0
      simp [pad, not_lt.mpr hi]
    intro u v
    have H := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x.val
    rw [PiLp.inner_apply, unit] at H
    simp only [RCLike.inner_apply'] at H
    simp at H
    simp [pairing]
    linear_combination (conj (u 0) * v 0) * H

lemma col (x : S) (j : Fin 1) : columns (frame x) j = pad x.val := by
  rw [Subsingleton.elim j 0]
  change (Pi.single 0 1 : Fin 1 → ℂ) 0 • pad x.val = _
  simp

lemma frameCont : Continuous frame := by
  apply (continuous_induced_rng.mpr)
  apply continuous_pi
  intro j
  apply continuous_pi
  intro n
  simp only [Function.comp_apply, col, pad]
  split <;> fun_prop


def vec (a : F) : V := WithLp.toLp 2 (fun j => a.eval 1 j.val)

lemma vec_unit (a : F) : ‖vec a‖ = 1 := by
  obtain ⟨N,hN,hz,hp⟩ := a.orth
  have h := hp 1 1
  have e : ⟪vec a, vec a⟫_ℂ = 1 := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply']
    have hn : N ≤ 2 := WithTop.coe_le_coe.mp hN
    interval_cases N
    · simp [pairing] at h
    · simp [vec, hz 1 1 le_rfl, pairing] at h ⊢
      exact h
    · simpa [pairing, vec, RCLike.inner_apply'] using h
  rw [inner_self_eq_norm_sq_to_K] at e
  have he := congrArg Complex.re e
  simp [← Complex.ofReal_pow] at he
  rcases he with h|h <;> linarith [norm_nonneg (vec a)]

def back (a : F) : S := ⟨vec a, by simpa using vec_unit a⟩

lemma back_cont : Continuous back := by
  have hc : Continuous (columns : F → _) := continuous_induced_dom
  have e : (Pi.single 0 1 : Fin 1 → ℂ) = 1 := by ext j; fin_cases j; simp
  apply Continuous.subtype_mk
  change Continuous ((WithLp.toLp 2) ∘ (fun a : F => fun j : Fin 2 => a.eval 1 j.val) : F → V)
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  simpa [columns,e,Function.comp_def] using!
    (continuous_apply i.val).comp ((continuous_apply (0 : Fin 1)).comp hc)

lemma fb (a : F) : frame (back a) = a := by
  suffices (frame (back a)).eval = a.eval by
    exact (show ∀ b c : F, b.eval = c.eval → b = c by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl) _ _ this
  apply LinearMap.ext
  intro u
  change u 0 • pad (vec a) = a.eval u
  have he : pad (vec a) = a.eval 1 := by
    funext n
    unfold pad
    split
    · rfl
    · obtain ⟨N,hN,hz,_⟩ := a.orth
      have hn : N ≤ 2 := WithTop.coe_le_coe.mp hN
      exact (hz 1 n (by omega)).symm
  rw [he, ← map_smul]
  congr 1
  funext j
  rw [Subsingleton.elim j 0]
  simp

lemma spanQ : IsQuotientMap (spanMap : F → L) := by
  refine ⟨⟨rfl⟩, ?_⟩
  rintro ⟨_,a,rfl⟩
  exact ⟨a,rfl⟩

def p : C(S,L) := ⟨fun x => spanMap (frame x), spanQ.continuous.comp frameCont⟩
lemma pq : IsQuotientMap p := by
  apply IsQuotientMap.of_comp back_cont p.continuous
  rw [show p ∘ back = spanMap from funext fun a => congrArg spanMap (fb a)]
  exact spanQ

lemma same {x y : S} {c : ℂ} (h : y.val = c • x.val) : p y = p x := by
  have hc : c ≠ 0 := by rintro rfl; exact nz y (by simpa using h)
  have he : pad y.val = c • pad x.val := by
    rw [h]
    funext n
    simp only [pad, Pi.smul_apply]
    split <;> simp
  change spanMap (frame y) = spanMap (frame x)
  unfold spanMap
  simp only [Plane.mk.injEq]
  ext w
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨fun _ => u 0 * c, ?_⟩
    change (u 0 * c) • pad x.val = u 0 • pad y.val
    rw [he, smul_smul]
  · rintro ⟨u,rfl⟩
    refine ⟨fun _ => u 0 / c, ?_⟩
    change (u 0 / c) • pad y.val = u 0 • pad x.val
    rw [he, smul_smul, div_mul_cancel₀ _ hc]

lemma scalar {x y : S} (h : p y = p x) : ∃ c : Circle, y.val = (c : ℂ) • x.val := by
  have hm : pad y.val ∈ (p y).space := by
    refine ⟨1, ?_⟩
    change (1 : ℂ) • pad y.val = _
    simp
  rw [h] at hm
  change pad y.val ∈ LinearMap.range (frame x).eval at hm
  obtain ⟨u,hu⟩ := hm
  change u 0 • pad x.val = pad y.val at hu
  have he : y.val = u 0 • x.val := by
    ext j
    simpa using congrFun hu.symm j.val
  refine ⟨⟨u 0, ?_⟩, he⟩
  have hy := unit y
  rw [he,norm_smul,unit,mul_one] at hy
  change u 0 ∈ Metric.sphere (0 : ℂ) 1
  simpa using hy

lemma fiber (l : L) : ∃ x : S, p x = l ∧ ∃ h : Circle ≃ₜ {y : S // p y = l},
      ∀ c, (h c).val.val = (c : ℂ) • x.val := by
  obtain ⟨x,rfl⟩ := pq.surjective l
  let f : Circle → {y : S // p y = p x} := fun c =>
    ⟨⟨(c : ℂ) • x.val, by simp [norm_smul]⟩, same (c := (c : ℂ)) rfl⟩
  have hb : Function.Bijective f := by
    constructor
    · intro c d h
      exact Subtype.ext (smul_left_injective ℂ (nz x) (congrArg (fun z => z.val.val) h))
    · rintro ⟨y,hy⟩
      obtain ⟨c,hc⟩ := scalar hy
      exact ⟨c,Subtype.ext (Subtype.ext hc.symm)⟩
  have h : Continuous (Equiv.ofBijective f hb) := by
    change Continuous f
    unfold f
    fun_prop
  exact ⟨x,rfl,h.homeoOfEquivCompactToT2,fun _ => rfl⟩

def proj (l : L) : C(V,V) :=
  let x := (pq.surjective l).choose
  ⟨fun v => ⟪x.val,v⟫_ℂ • x.val, by fun_prop⟩

lemma proj_p (x : S) (v : V) : proj (p x) v = ⟪x.val,v⟫_ℂ • x.val := by
  obtain ⟨c,hc⟩ := scalar (pq.surjective (p x)).choose_spec
  unfold proj
  simp only [ContinuousMap.coe_mk, hc, inner_smul_left, smul_smul]
  rw [mul_right_comm, Complex.conj_mul',Circle.norm_coe]
  simp

lemma proj_id (x : S) : proj (p x) x.val = x.val := by
  rw [proj_p, inner_self_eq_norm_sq_to_K,unit]
  simp

lemma proj_cont : Continuous proj := by
  rw [pq.continuous_iff]
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [Function.comp_apply,proj_p]
  fun_prop

local instance : T2Space L := by
  apply T2Space.of_injective_continuous _ proj_cont
  intro l k h
  obtain ⟨x,rfl⟩ := pq.surjective l
  obtain ⟨y,rfl⟩ := pq.surjective k
  have he := proj_id x
  rw [h,proj_p] at he
  exact same he.symm

local instance : CompactSpace L := pq.surjective.compactSpace p.continuous

lemma aff_ne (i : Fin 2) (z : ℂ) : affine i z ≠ 0 := by
  intro he
  simpa [affine] using congrArg (fun x : V => x i) he

def normS (v : V) (h : v ≠ 0) : S :=
  ⟨normalize v, by simpa using norm_normalize h⟩

lemma cont_normS {X : Type} [TopologicalSpace X] {f : X → V} (hf : Continuous f)
    (hn : ∀ x, f x ≠ 0) : Continuous (fun x => normS (f x) (hn x)) :=
  ((hf.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul hf).subtype_mk _

def s (i : Fin 2) : C(ℂ,S) :=
  ⟨fun z => normS _ (aff_ne i z), cont_normS (by
    unfold affine
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro j
    split <;> fun_prop) _⟩

lemma sphere3 : Nonempty (S ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have hd : Module.finrank ℝ V = 4 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ V]
    simp [V]
  let e := ((stdOrthonormalBasis ℝ V).reindex (finCongr hd)).repr
  exact ⟨e.toHomeomorph.subtype (fun x => by simp)⟩

lemma rev_ne (i : Fin 2) : i.rev ≠ i := by fin_cases i <;> decide
lemma either (i j : Fin 2) : j = i ∨ j = i.rev := by fin_cases i <;> fin_cases j <;> decide

lemma coord (i : Fin 2) (x : S) (z : ℂ) :
    p (s i z) = p x ↔ x.val i ≠ 0 ∧ x.val i.rev / x.val i = z := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := scalar h.symm
    change x.val = (c : ℂ) • (‖affine i z‖⁻¹ • affine i z) at hc
    have hn := norm_ne_zero_iff.mpr (aff_ne i z)
    rw [hc]
    simp only [PiLp.smul_apply, smul_eq_mul,Complex.real_smul]
    have hi : affine i z i = 1 := by simp [affine]
    have hr : affine i z i.rev = z := by simp [affine,rev_ne]
    rw [hi,hr,mul_one]
    have hd : (c : ℂ) * (↑‖affine i z‖ : ℂ)⁻¹ ≠ 0 :=
      mul_ne_zero c.coe_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hn))
    push_cast
    exact ⟨hd, (div_eq_iff hd).mpr (by ring)⟩
  · rintro ⟨hn,rfl⟩
    apply same (c := (↑(‖affine i (x.val i.rev / x.val i)‖⁻¹) : ℂ) * (x.val i)⁻¹)
    change ‖affine i _‖⁻¹ • affine i _ = _
    rw [mul_smul,Complex.coe_smul]
    congr 1
    ext j
    rcases either i j with rfl|rfl
    · simp [affine,hn]
    · simp [affine,rev_ne,div_eq_mul_inv,mul_comm]

lemma sec_ne (i : Fin 2) (z : ℂ) : (s i z).val i ≠ 0 :=
  ((coord i _ z).mp rfl).1

lemma chart (i : Fin 2) : IsOpenEmbedding (p.comp (s i)) := by
  rw [isOpenEmbedding_iff_continuous_injective_isOpenMap]
  refine ⟨(p.comp (s i)).continuous, ?_, ?_⟩
  · intro z w h
    exact ((coord i (s i w) z).mp h).2.symm.trans ((coord i _ w).mp rfl).2
  intro U hU
  apply pq.isCoinducing.isOpen_preimage.mp
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨z,hz,he⟩
  obtain ⟨hn,rfl⟩ := (coord i x z).mp he
  have hc (j : Fin 2) : Continuous (fun y : S => y.val j) := by fun_prop
  have hd := (hc i.rev).continuousAt.div (hc i).continuousAt hn
  filter_upwards [hd (hU.mem_nhds hz), (hc i).continuousAt.eventually_ne hn] with y hy hne
  exact ⟨_,hy,(coord i y _).mpr ⟨hne,rfl⟩⟩

lemma cover (l : L) : ∃ i z, p (s i z) = l := by
  obtain ⟨x,rfl⟩ := pq.surjective l
  have hx : ∃ i, x.val i ≠ 0 := by
    by_contra! h
    exact nz x (by ext i; exact h i)
  obtain ⟨i,hi⟩ := hx
  exact ⟨i,_,(coord i x _).mpr ⟨hi,rfl⟩⟩

def base : L ≃ₜ B := by
  let pole := p (s 1 0)
  have hr : Set.range (p.comp (s 0)) = {pole}ᶜ := by
    ext l
    obtain ⟨x,rfl⟩ := pq.surjective l
    change (∃ z, p (s 0 z) = p x) ↔ p x ≠ p (s 1 0)
    rw [ne_comm, Ne, coord]
    simp_rw [coord]
    change (∃ z, x.val 0 ≠ 0 ∧ x.val 1 / x.val 0 = z) ↔
      ¬(x.val 1 ≠ 0 ∧ x.val 0 / x.val 1 = 0)
    by_cases h : x.val 0 = 0
    · have h1 : x.val 1 ≠ 0 := by
        intro h1
        exact nz x (by ext i; fin_cases i <;> assumption)
      simp [h,h1]
    · simp [h, div_eq_zero_iff]
  exact (OnePoint.equivOfIsEmbeddingOfRangeEq pole _ (chart 0).toIsEmbedding hr).symm.trans
    (onePointEquivSphereOfFinrankEq (by simp))


lemma projected (l : L) (x : S) (h : proj l x.val ≠ 0) :
    p (normS _ h) = l := by
  obtain ⟨y,rfl⟩ := pq.surjective l
  apply same (c := (↑(‖proj (p y) x.val‖⁻¹) : ℂ) * ⟪y.val,x.val⟫_ℂ)
  change ‖proj (p y) x.val‖⁻¹ • proj (p y) x.val = _
  rw [mul_smul, Complex.coe_smul,proj_p]

/-- Advance to the next time slice, leaving already completed times fixed. -/
lemma liftCompact {X : Type} [MetricSpace X] [CompactSpace X]
    (h : C(X × I,L)) (f : C(X,S)) (hf : ∀ x, p (f x) = h (x,0)) :
    ∃ g : C(X × I,S), (∀ x, g (x,0) = f x) ∧ ∀ z, p (g z) = h z := by
  let A : (X × I) × S → V := fun z => proj (h z.1) z.2.val
  have hc : Continuous A :=
    (proj_cont.comp (h.continuous.comp continuous_fst)).eval
      (continuous_subtype_val.comp continuous_snd)
  obtain ⟨d,hd,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) 1 one_pos
  let t (n : ℕ) (r : I) : I :=
    ⟨min r.val (n * (d/2)), le_min r.property.1 (by positivity),
      (min_le_left _ _).trans r.property.2⟩
  have tz (n : ℕ) : t n 0 = 0 := Subtype.ext (min_eq_left (by
    change (0 : ℝ) ≤ _
    positivity))
  have step (n : ℕ) (r : I) : dist (t (n+1) r) (t n r) < d := by
    rw [Subtype.dist_eq, Real.dist_eq]
    simp only [t,Nat.cast_add,Nat.cast_one]
    rw [abs_lt]
    simp only [min_def]
    split_ifs <;> constructor <;> linarith
  have lifts (n : ℕ) : ∃ g : C(X × I,S), (∀ x, g (x,0) = f x) ∧
      ∀ z, p (g z) = h (z.1,t n z.2) := by
    induction n with
    | zero =>
      refine ⟨⟨fun z => f z.1, f.continuous.comp continuous_fst⟩, fun _ => rfl, ?_⟩
      intro z
      have he : t 0 z.2 = 0 := Subtype.ext (by simp [t,z.2.property.1])
      rw [he]
      exact hf _
    | succ n ih =>
      obtain ⟨g,hg,hp⟩ := ih
      let b : X × I → L := fun z => h (z.1,t (n+1) z.2)
      have hb : Continuous b := by
        unfold b t
        fun_prop
      let v : X × I → V := fun z => proj (b z) (g z).val
      have hv : Continuous v := (proj_cont.comp hb).eval
        (continuous_subtype_val.comp g.continuous)
      have hn (z : X × I) : v z ≠ 0 := by
        have he := hu (a := ((z.1,t (n+1) z.2),g z)) (b := ((z.1,t n z.2),g z))
          (by simp [Prod.dist_eq,step])
        change dist (v z) (proj (h (z.1,t n z.2)) (g z).val) < 1 at he
        rw [← hp,proj_id] at he
        intro hz
        rw [hz,dist_zero_left,unit] at he
        exact (lt_irrefl _ he)
      refine ⟨⟨_,cont_normS hv hn⟩, ?_, fun z => projected (b z) (g z) (hn z)⟩
      intro x
      apply Subtype.ext
      change normalize (proj (h (x,t (n+1) 0)) (g (x,0)).val) = (f x).val
      rw [tz,hg,← hf,proj_id,normalize_eq_self_of_norm_eq_one (unit _)]
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (d/2))
  obtain ⟨g,hg,hp⟩ := lifts n
  refine ⟨g,hg,fun z => ?_⟩
  have he : t n z.2 = z.2 := Subtype.ext (min_eq_left
    (z.2.property.2.trans ((div_lt_iff₀ (by positivity : 0 < d/2)).mp hn).le))
  rw [hp,he]

lemma serre : C1_5.Spec.IsSerreFibration
    (⟨fun x => base (p x), base.continuous.comp p.continuous⟩ : C(S,B)) := by
  intro m h f hf
  let H : C((Fin m → I) × I,L) :=
    ⟨fun z => base.symm (h (forgetK.symm z)),
     base.symm.continuous.comp (h.continuous.comp (HCGMaps.product _ _))⟩
  obtain ⟨g,hg,hp⟩ := liftCompact H f (fun x => base.eq_symm_apply.mpr (hf x))
  refine ⟨⟨fun z => g (forgetK z),g.continuous.comp HCGMaps.forgetContinuous⟩,hg,?_⟩
  intro x r
  exact base.eq_symm_apply.mp (hp (x,r))

theorem hopf : Spec := by
  refine ⟨sphere3,⟨frame,frameCont⟩,p,base,?_,fun _ => rfl,
    ⟨s,fun _ _ => rfl,chart,cover⟩,fiber,serre⟩
  intro x j
  change columns (frame x) 0 j.val = _
  rw [col,pad_fin]

end JointTopology.Homotopy.HHopf
