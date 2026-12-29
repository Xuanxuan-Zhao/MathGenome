import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ManifoldForms
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_PRODUCT_CAUCHY
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Algebra.Category.Grp.Limits

noncomputable section
open CategoryTheory TopologicalSpace Opposite ContinuousAlternatingMap Filter Complex
open scoped ComplexConjugate ContDiff Topology
universe u
namespace FourVolumes.AN05.ManifoldForms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n m k p q : ℕ} {x : Cn n} {a b : Cn n → Alt n k}

lemma anti_apply (L : Cn n →L[ℝ] Alt n k) (v : Cn n) :
    anti n k L v = (2 : ℂ)⁻¹ • (L v + I • L (I • v)) := rfl

lemma congrD (h : a =ᶠ[𝓝 x] b) : dbar a x = dbar b x := by
  unfold dbar
  rw [h.fderiv_eq]

lemma smoothD (h : ContDiffAt ℝ ∞ a x) : ContDiffAt ℝ ∞ (dbar a) x := by
  exact (alternatizeUncurryFinCLM ℝ (Cn n) ℂ).contDiff.contDiffAt.comp x
    (((project (F := Alt n k) (I • ContinuousLinearMap.id ℝ (Cn n)))).contDiff.contDiffAt.comp x (h.fderiv_right (m := ∞) (by simp)))

lemma holoD (h : DifferentiableAt ℂ a x) : dbar a x = 0 := by
  have hh := (h.hasFDerivAt.restrictScalars ℝ).fderiv
  have hz : anti n k (fderiv ℝ a x) = 0 := by
    ext v : 1
    rw [anti_apply, hh]
    ext u
    simp [smul_smul]
  rw [dbar, hz]
  exact map_zero (alternatizeUncurryFinCLM ℝ (Cn n) ℂ)

lemma weightDeriv {a : Cn n → Alt n (p+q)} (ha : DifferentiableAt ℝ a x)
    (hp : ∀ᶠ y in 𝓝 x, Pure p q (a y)) (c : ℂ) (v : Fin (p+q) → Cn n) (w : Cn n) :
    fderiv ℝ a x w (c • v) = (c^p * conj c^q) * fderiv ℝ a x w v := by
  have he : (fun y => a y (c • v)) =ᶠ[𝓝 x] (c^p * conj c^q) • (fun y => a y v) :=
    hp.mono fun y hy => hy c v
  have hd : DifferentiableAt ℝ (fun y => a y v) x :=
    ha.continuousAlternatingMap_apply (fun _ => differentiableAt_const _)
  rw [← fderiv_continuousAlternatingMap_apply_const_apply ha, he.fderiv_eq,
    fderiv_const_smul hd, _root_.smul_apply,
    fderiv_continuousAlternatingMap_apply_const_apply ha]
  rfl

lemma anti_scale (L : Cn n →L[ℝ] Alt n k) (c : ℂ) (v : Cn n) :
    anti n k L (c • v) = conj c • anti n k L v := by
  have hi : anti n k L (I • v) = (-I) • anti n k L v := by
    rw [anti_apply, anti_apply, smul_smul, I_mul_I, neg_one_smul, map_neg]
    ext u
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply, smul_eq_mul]
    ring_nf
    simp [I_sq]
    ring
  have hc : c • v = c.re • v + c.im • (I • v) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul c.im, smul_smul, ← add_smul, re_add_im]
  rw [hc, map_add, map_smul, map_smul, hi]
  ext u
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [show conj c = (c.re : ℂ) + c.im * (-I) by apply Complex.ext <;> simp]
  ring

lemma pureD {a : Cn n → Alt n (p+q)} (ha : DifferentiableAt ℝ a x)
    (hp : ∀ᶠ y in 𝓝 x, Pure p q (a y)) : Pure p (q+1) (dbar a x) := by
  refine fun c => show ∀ v : Fin (p+q+1) → Cn n, dbar a x (c • v) = (c^p * conj c^(q+1)) * dbar a x v from ?_
  intro v
  simp only [dbar, alternatizeUncurryFin_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply, anti_scale]
  have hr : i.removeNth (c • v) = c • i.removeNth v := rfl
  rw [hr]
  simp only [anti_apply, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, smul_eq_mul,
    weightDeriv ha hp, pow_succ, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  ring

lemma rotate {a : Cn n → Alt n (p+q)} (ha : DifferentiableAt ℝ a x)
    (hp : ∀ᶠ y in 𝓝 x, Pure p q (a y)) (v : Fin (p+q+1) → Cn n) :
    dbar a x v = (2 : ℂ)⁻¹ * (extDeriv a x v +
      I * (I^p * conj I^q)⁻¹ * extDeriv a x (I • v)) := by
  simp only [dbar, extDeriv, alternatizeUncurryFin_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hr : i.removeNth (I • v) = I • i.removeNth v := rfl
  rw [hr, Pi.smul_apply, weightDeriv ha hp]
  simp only [anti_apply, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, smul_eq_mul, zsmul_eq_mul]
  have hne : I^p * conj I^q ≠ 0 := by simp
  generalize I^p * conj I^q = t at *
  field_simp

lemma holoSmooth {f : Cn n → ℂ} {U : Set (Cn n)} (hu : IsOpen U)
    (hf : HolomorphicOn f U) : ContDiffOn ℂ ∞ f U := by
  apply contDiffOn_infty.mpr
  intro l
  induction l generalizing f with
  | zero => simpa using (powerDifferentiable hf).continuousOn
  | succ l ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hu]
    refine ⟨powerDifferentiable hf, by simp, ?_⟩
    have hj (j : Fin n) : HolomorphicOn (coordinateDeriv j f) U := by
      intro y hy
      obtain ⟨r,hr,c,hc⟩ := hf y hy
      have h := ((Power.base hc).step j).holo
      obtain ⟨s,hs,b,hb⟩ := h y (fun i => by simpa using r.property i)
      exact ⟨s,hs.trans hr,b,hb⟩
    let P := fun j : Fin n => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j
    have hsum : ContDiffOn ℂ (l : WithTop ℕ∞)
        (fun y => ∑ j, coordinateDeriv j f y • P j) U :=
      ContDiffOn.sum fun j _ => (ih (hj j)).smul contDiffOn_const
    apply hsum.congr
    intro y hy
    have hd := (powerDifferentiable hf).differentiableAt (hu.mem_nhds hy)
    ext v
    simp only [_root_.sum_apply, _root_.smul_apply, P,
      ContinuousLinearMap.proj_apply, Power.coord hd.hasFDerivAt, smul_eq_mul]
    have hv : ∑ j, v j • Pi.single j (1 : ℂ) = v := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv => lhs; arg 2; rw [← hv]
    simp [_root_.map_sum, mul_comm]

lemma pullPure {a : Cn m → Alt m (p+q)} {f : Cn n → Cn m}
    (hf : DifferentiableAt ℂ f x) (hp : Pure p q (a (f x))) :
    Pure p q (pull f a x) := by
  intro c v
  unfold pull
  rw [compContinuousLinearMap_apply, compContinuousLinearMap_apply,
    (hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact (congrArg (a (f x)) (show (fderiv ℂ f x) ∘ (c • v) =
    c • ((fderiv ℂ f x) ∘ v) by ext; simp)).trans (hp c _)

theorem natural : Expected.natural := by
  intro n m p q f V x hf hx a ha hp
  have hd := (holomorphicMapIff hf.1).mp hf
  have dh := hd.differentiableAt (hf.1.mem_nhds hx)
  have hs : ContDiffAt ℝ ∞ f x :=
    ((contDiffOn_pi.mpr (fun i => holoSmooth hf.1 (hf.2 i))).restrict_scalars ℝ).contDiffAt
      (hf.1.mem_nhds hx)
  have da := ha.differentiableAt (by simp)
  have dp : DifferentiableAt ℝ (pull f a) x :=
    (da.comp x (dh.restrictScalars ℝ)).continuousAlternatingMapCompContinuousLinearMap
      ((hs.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
  have pp : ∀ᶠ y in 𝓝 x, Pure p q (pull f a y) := by
    filter_upwards [hf.1.mem_nhds hx, dh.continuousAt.eventually hp] with y hy h
    exact pullPure (hd.differentiableAt (hf.1.mem_nhds hy)) h
  have hD : extDeriv (pull f a) x = pull f (extDeriv a) x :=
    extDeriv_pullback da hs (by simp [minSmoothness_of_isRCLikeNormedField])
  ext v
  rw [rotate dp pp, hD]
  simp only [pull, compContinuousLinearMap_apply, rotate da hp,
    (dh.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp only [Function.comp_def, Pi.smul_apply, ContinuousLinearMap.coe_restrictScalars',
    map_smul]
  rfl

lemma squareD (ha : ContDiffAt ℝ ∞ a x) : dbar (dbar a) x = 0 := by
  let J := I • ContinuousLinearMap.id ℝ (Cn n)
  let P := project (F := Alt n k) J
  let T := alternatizeUncurryFinCLM (n := k) ℝ (Cn n) ℂ
  let H := fderiv ℝ (fderiv ℝ a) x
  have hs : ∀ v w, H v w = H w v :=
    ha.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  let B := project (F := Cn n →L[ℝ] Alt n k) J (P.comp H)
  have hB (v w : Cn n) :
      B v w = (2 : ℂ)⁻¹ • (P (H v) w + I • P (H (I • v)) w) := rfl
  have sym : ∀ v w, B v w = B w v := by
    intro v w
    rw [hB, hB]
    change (2 : ℂ)⁻¹ • (anti n k (H v) w + I • anti n k (H (I • v)) w) =
      (2 : ℂ)⁻¹ • (anti n k (H w) v + I • anti n k (H (I • w)) v)
    simp only [anti_apply]
    rw [hs v w, hs v (I • w), hs (I • v) w, hs (I • v) (I • w)]
    ext u
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, smul_eq_mul]
    ring
  have hd := (ha.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hh : fderiv ℝ (dbar a) x = T.comp (P.comp H) :=
    (T.hasFDerivAt.comp x (P.hasFDerivAt.comp x hd.hasFDerivAt)).fderiv
  have he : anti n (k+1) (fderiv ℝ (dbar a) x) = T.comp B := by
    rw [hh]
    ext v : 1
    rw [anti_apply]
    change (2 : ℂ)⁻¹ • (alternatizeUncurryFin (P (H v)) +
      I • alternatizeUncurryFin (P (H (I • v)))) =
      alternatizeUncurryFin ((2 : ℂ)⁻¹ • (P (H v) + I • P (H (I • v))))
    rw [alternatizeUncurryFin_smul, alternatizeUncurryFin_add, alternatizeUncurryFin_smul]
  rw [dbar, he]
  exact alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric sym

variable {X : TopCat.{u}} {A : ComplexAtlas X} {U V : Opens X}
  {hol : Bool} {e : OpenPartialHomeomorph X (Cn n)}

lemma rep_at (s : ∀ x : U, Fiber A k x.val) (he : e ∈ A.charts n)
    (y : U) (hy : y.val ∈ e.source) :
    rep A s e he (e y.val) = s y n ⟨e,he,hy⟩ := by
  classical
  let g : X → Alt n k := fun z => if h : z ∈ U ∧ z ∈ e.source then
    s ⟨_,h.1⟩ n ⟨e,he,h.2⟩ else 0
  change g (e.symm (e y.val)) = _
  rw [e.left_inv hy]
  exact dite_eq_left ⟨y.property,hy⟩

lemma nearby (_he : e ∈ A.charts n) (y : U) (hy : y.val ∈ e.source)
    {P : Cn n → Prop} (h : ∀ z : U, z.val ∈ e.source → P (e z.val)) :
    ∀ᶠ w in 𝓝 (e y.val), P w := by
  have hc := e.continuousAt_symm (e.map_source hy)
  have hu : e.symm (e y.val) ∈ U := by rw [e.left_inv hy]; exact y.property
  filter_upwards [hc.eventually (U.isOpen.eventually_mem hu),
    e.open_target.eventually_mem (e.map_source hy)] with w hw ht
  simpa only [e.right_inv ht] using h ⟨_,hw⟩ (e.map_target ht)

lemma rep_res (s : ∀ x : U, Fiber A k x.val) (i : V ⟶ U) (he : e ∈ A.charts n)
    (y : V) (hy : y.val ∈ e.source) :
    rep A (U := V) (fun z => s (i z)) e he =ᶠ[𝓝 (e y.val)] rep A s e he := by
  apply nearby he y hy
  intro z hz
  exact (rep_at _ he z hz).trans (rep_at s he (i z) hz).symm

def predicate (A : ComplexAtlas X) (p q : ℕ) (hol : Bool) :
    TopCat.LocalPredicate (Fiber A (p+q)) where
  pred := Valid A p q hol
  res i s h x n e he hx := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h (i x) n e he hx
    have hr := rep_res s i he x hx
    exact ⟨h₁,h₂.congr_of_eventuallyEq hr,fun t => (h₃ t).congr_of_eventuallyEq hr,h₄⟩
  locality s h x n e he hx := by
    obtain ⟨V,hv,i,hi⟩ := h x
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hi ⟨x.val,hv⟩ n e he hx
    have hr := (rep_res s i he ⟨x.val,hv⟩ hx).symm
    exact ⟨h₁,h₂.congr_of_eventuallyEq hr,fun t => (h₃ t).congr_of_eventuallyEq hr,h₄⟩

lemma rep_add (s t : ∀ x : U, Fiber A k x.val) (he : e ∈ A.charts n) :
    rep A (s+t) e he = rep A s e he + rep A t e he := by
  funext z
  simp only [rep, Pi.add_apply]
  split <;> simp

def group (A : ComplexAtlas X) (p q : ℕ) (hol : Bool) (U : Opens X) :
    AddSubgroup (∀ x : U, Fiber A (p+q) x.val) where
  carrier := {s | Valid A p q hol s}
  zero_mem' := by
    intro x n e he hx
    have h : rep A (U := U) (k := p+q) 0 e he = fun _ => 0 := by
      funext z; unfold rep; split <;> rfl
    rw [h]
    refine ⟨?_, contDiffAt_const, fun _ => differentiableAt_const _, ?_⟩
    · intro c v
      exact (mul_zero _).symm
    · intros; rfl
  neg_mem' := by
    intro s hs x n e he hx
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs x n e he hx
    have h : rep A (-s) e he = -rep A s e he := by
      funext z; simp only [rep, Pi.neg_apply]; split <;> simp
    rw [h]
    refine ⟨?_,h₂.neg,fun t => (h₃ t).neg,?_⟩
    · intro c v
      change -(s x n ⟨e,he,hx⟩ (c • v)) = _ * -(s x n ⟨e,he,hx⟩ v)
      rw [h₁, mul_neg]
    · intro m d hd hy
      exact congrArg Neg.neg (h₄ m d hd hy)
  add_mem' := by
    intro s t hs ht x n e he hx
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs x n e he hx
    obtain ⟨g₁,g₂,g₃,g₄⟩ := ht x n e he hx
    rw [rep_add]
    refine ⟨?_,h₂.add g₂,fun b => (h₃ b).add (g₃ b),?_⟩
    · intro c v
      simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, h₁ c v, g₁ c v, mul_add]
    · intro m d hd hy
      exact congrArg₂ (· + ·) (h₄ m d hd hy) (g₄ m d hd hy)

def presheaf (A : ComplexAtlas X) (p q : ℕ) (hol : Bool) : X.Presheaf AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (group A p q hol U.unop)
  map {U V} i := AddCommGrpCat.ofHom ({
    toFun := fun s => ⟨fun x => s.val (i.unop x), (predicate A p q hol).res i.unop s.val s.property⟩
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    } : group A p q hol U.unop →+ group A p q hol V.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

def formSheaf (A : ComplexAtlas X) (p q : ℕ) (hol : Bool) : AbSheaf X :=
  ⟨presheaf A p q hol, by
    apply (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)).mpr
    exact TopCat.subpresheafToTypes.isSheaf (predicate A p q hol)⟩

def presentation (A : ComplexAtlas X) (p q : ℕ) (hol : Bool) : Presentation A p q hol where
  sheaf := formSheaf A p q hol
  ev U := (group A p q hol U).subtype
  inj _ := Subtype.val_injective
  image _ _ := ⟨fun ⟨s,h⟩ => h ▸ s.property,fun h => ⟨⟨_,h⟩,rfl⟩⟩
  res _ _ _ := rfl

def diff (s : ∀ x : U, Fiber A k x.val) : ∀ x : U, Fiber A (k+1) x.val :=
  fun x _n e => dbar (rep A s e.val e.property.1) (e.val x.val)

lemma rep_diff (s : ∀ x : U, Fiber A k x.val) (he : e ∈ A.charts n)
    (y : U) (hy : y.val ∈ e.source) :
    rep A (diff s) e he =ᶠ[𝓝 (e y.val)] dbar (rep A s e he) := by
  apply nearby he y hy
  intro z hz
  exact rep_at _ he z hz

variable {s : ∀ x : U, Fiber A (p+q) x.val}

lemma Valid.pureNear (h : Valid A p q hol s) (he : e ∈ A.charts n)
    (y : U) (hy : y.val ∈ e.source) :
    ∀ᶠ z in 𝓝 (e y.val), Pure p q (rep A s e he z) := by
  apply nearby he y hy
  intro z hz
  rw [rep_at s he z hz]
  exact (h z n e he hz).1

lemma Valid.diff (h : Valid A p q hol s) : Valid A p (q+1) false (diff s) := by
  intro y n e he hy
  have hs := (h y n e he hy).2.1
  refine ⟨pureD (hs.differentiableAt (by simp)) (h.pureNear he y hy),
    (smoothD hs).congr_of_eventuallyEq (rep_diff s he y hy), by simp, ?_⟩
  intro m d hd dy
  have hc := A.change e d he hd
  have hx : e y.val ∈ e.target ∩ e.symm ⁻¹' d.source :=
    ⟨e.map_source hy, by simpa only [Set.mem_preimage,e.left_inv hy] using dy⟩
  have eq : rep A s e he =ᶠ[𝓝 (e y.val)] pull (d ∘ e.symm) (rep A s d hd) := by
    have hh : ∀ᶠ w in 𝓝 (e y.val), e.symm w ∈ d.source →
        rep A s e he w = pull (d ∘ e.symm) (rep A s d hd) w := by
      apply nearby he y hy
      intro z hz hzd
      rw [e.left_inv hz] at hzd
      rw [rep_at s he z hz, pull, Function.comp_apply, e.left_inv hz, rep_at s hd z hzd]
      exact (h z n e he hz).2.2.2 m d hd hzd
    filter_upwards [hh,hc.1.mem_nhds hx] with w hw hw'
    exact hw hw'.2
  have H := natural hc hx (rep A s d hd) (p := p) (q := q)
  rw [Function.comp_apply,e.left_inv hy] at H
  have K := H (h y m d hd dy).2.1 (h.pureNear hd y dy)
  unfold pull at K
  rw [Function.comp_apply,e.left_inv hy] at K
  exact (congrD eq).trans K

def Dmap (A : ComplexAtlas X) (p q : ℕ) (U : Opens X) :
    group A p q false U →+ group A p (q+1) false U where
  toFun s := ⟨diff s.val,Valid.diff s.property⟩
  map_zero' := by
    apply Subtype.ext
    funext x n e
    have hz : rep A (U := U) (k := p+q) 0 e.val e.property.1 = fun _ => 0 := by
      funext z; unfold rep; split <;> rfl
    change dbar (rep A (U := U) (k := p+q) 0 e.val e.property.1) (e.val x.val) = 0
    rw [hz]
    exact holoD (differentiableAt_const _)
  map_add' s t := by
    apply Subtype.ext
    funext x n e
    have hs : Valid A p q false s.val := s.property
    have ht : Valid A p q false t.val := t.property
    have ds := (hs x n e.val e.property.1 e.property.2).2.1.differentiableAt (by simp)
    have dt := (ht x n e.val e.property.1 e.property.2).2.1.differentiableAt (by simp)
    change dbar (rep A (s.val+t.val) e.val e.property.1) (e.val x.val) =
      dbar (rep A s.val e.val e.property.1) (e.val x.val) +
      dbar (rep A t.val e.val e.property.1) (e.val x.val)
    rw [rep_add, dbar, fderiv_add ds dt, map_add, alternatizeUncurryFin_add]
    rfl

def differential (A : ComplexAtlas X) (p q : ℕ) :
    formSheaf A p q false ⟶ formSheaf A p (q+1) false where
  hom := {
    app := fun U => AddCommGrpCat.ofHom (Dmap A p q U.unop)
    naturality := by
      intro U V i
      apply AddCommGrpCat.ext
      intro s
      apply Subtype.ext
      funext x n e
      exact congrD (rep_res (A := A) (k := p+q) (U := U.unop)
        (show group A p q false U.unop from s).val i.unop e.property.1 x e.property.2)
  }

def inclusionMap (A : ComplexAtlas X) (p : ℕ) (U : Opens X) :
    group A p 0 true U →+ group A p 0 false U where
  toFun s := ⟨s.val,by
    intro x n e he hx
    have h : Valid A p 0 true s.val := s.property
    obtain ⟨h₁,h₂,_,h₄⟩ := h x n e he hx
    exact ⟨h₁,h₂,by simp,h₄⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def inclusion (A : ComplexAtlas X) (p : ℕ) :
    formSheaf A p 0 true ⟶ formSheaf A p 0 false where
  hom := {
    app := fun U => AddCommGrpCat.ofHom (inclusionMap A p U.unop)
    naturality := by intros; rfl
  }

def complex (A : ComplexAtlas X) (p : ℕ) : Dolbeault A p where
  omega := presentation A p 0 true
  smooth q := presentation A p q false
  inc := inclusion A p
  inc_ev _ _ := rfl
  D := differential A p
  formula := by intros; rfl
  closed := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.ext
    intro s
    let t : group A p 0 true U.unop := s
    have h : Valid A p 0 true t.val := t.property
    apply Subtype.ext
    funext x n e
    exact holoD ((h x n e.val e.property.1 e.property.2).2.2.1 rfl)
  square q := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.ext
    intro s
    let t : group A p q false U.unop := s
    have h : Valid A p q false t.val := t.property
    apply Subtype.ext
    funext x n e
    exact (congrD (rep_diff t.val e.property.1 x e.property.2)).trans
      (squareD (h x n e.val e.property.1 e.property.2).2.1)

theorem existsComplex : Expected.existsComplex.{u} := by
  intro X A p
  exact ⟨complex A p⟩


/-- Evaluation of the chart operator in the source convention
    ∑ dbar zⱼ ∧ ∂/∂bar zⱼ, with the new covector on the left. -/
theorem dbar_apply (ha : DifferentiableAt ℝ a x) (v : Fin (k+1) → Cn n) :
    dbar a x v = ∑ i : Fin (k+1), (-1 : ℤ)^i.val •
      ∑ j : Fin n, conj (v i j) * partialZBar j (fun y => a y (i.removeNth v)) x := by
  rw [dbar, alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have hv : ∑ j, v i j • Pi.single j (1 : ℂ) = v i := by
    ext r
    simp [Finset.sum_apply, Pi.single_apply]
  conv => lhs; arg 1; arg 2; rw [← hv]
  rw [_root_.map_sum, ContinuousAlternatingMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hd : DifferentiableAt ℝ (fun y => a y (i.removeNth v)) x :=
    ha.continuousAlternatingMap_apply (fun _ => differentiableAt_const _)
  have hi : I • (Pi.single j (1 : ℂ) : Cn n) = Pi.single j I := by
    ext r
    simp [Pi.single_apply]
  rw [anti_scale, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    partialZBar, partialX, partialY, hd.lineDeriv_eq_fderiv, hd.lineDeriv_eq_fderiv,
    fderiv_continuousAlternatingMap_apply_const_apply ha,
    fderiv_continuousAlternatingMap_apply_const_apply ha, anti_apply, hi]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    smul_eq_mul]
  ring

/-- On smooth representatives the holomorphicity condition is precisely
    power-series holomorphicity of every fixed-vector evaluation. -/
lemma holo_iff_eval {W : Set (Cn n)} (hW : IsOpen W) (ha : DifferentiableOn ℝ a W) :
    DifferentiableOn ℂ a W ↔ ∀ v, HolomorphicOn (fun y => a y v) W := by
  constructor
  · intro h v
    let L : Alt n k →L[ℂ] ℂ :=
      { toFun := fun b => b v
        map_add' := by intros; rfl
        map_smul' := by intros; rfl
        cont := by fun_prop }
    exact (holomorphicIff hW).mpr (L.differentiable.comp_differentiableOn h)
  · intro h y hy
    have hd := ha.differentiableAt (hW.mem_nhds hy)
    have hs (c : ℂ) (w : Cn n) : fderiv ℝ a y (c • w) = c • fderiv ℝ a y w := by
      ext v
      have hv := (powerDifferentiable (h v)).differentiableAt (hW.mem_nhds hy)
      rw [ContinuousAlternatingMap.smul_apply,
        ← fderiv_continuousAlternatingMap_apply_const_apply hd,
        ← fderiv_continuousAlternatingMap_apply_const_apply hd,
        (hv.hasFDerivAt.restrictScalars ℝ).fderiv]
      exact map_smul (fderiv ℂ (fun z => a z v) y) c w
    let L : Cn n →L[ℂ] Alt n k :=
      { toFun := fderiv ℝ a y
        map_add' := map_add _
        map_smul' := hs
        cont := (fderiv ℝ a y).continuous }
    have hh : HasFDerivAt a L y := hasFDerivAt_of_restrictScalars ℝ hd.hasFDerivAt rfl
    exact hh.differentiableAt.differentiableWithinAt
end FourVolumes.AN05.ManifoldForms
