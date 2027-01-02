import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Koszul
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProductOperator

noncomputable section
namespace IndexGeometry.TOP05.Koszul
open KoszulSpec AlternatingMap
universe u
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem contract_sq (v : V) (a : Forms V) : contract v (contract v a) = 0 :=
  funext fun n => curryLeft_same (a (n+2)) v

theorem wedge_sq (l : Module.Dual ℂ V) (a : Forms V) : wedge l (wedge l a) = 0 := by
  funext n
  match n with
  | 0 => rfl
  | 1 => ext; simp [wedge, alternatizeUncurryFin_apply]
  | n+2 =>
    let f := l.smulRight (l.smulRight (a n))
    have hf : ∀ x y, f x y = f y x := by
      intro x y
      simp [f, smul_comm (l x) (l y)]
    have e : l.smulRight (wedge l a (n+1)) = alternatizeUncurryFinLM ∘ₗ f := by
      apply LinearMap.ext
      intro x
      simp [f, wedge]
    rw [wedge,e]
    exact alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric hf

omit [AddCommGroup V] [Module ℂ V] in
lemma remove_cons {n : ℕ} (v : V) (w : Fin (n+1) → V) (i : Fin (n+1)) :
    i.succ.removeNth (Matrix.vecCons v w) = Matrix.vecCons v (i.removeNth w) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [Fin.removeNth_apply]
  | succ j => simp [Fin.removeNth_apply, Fin.succ_succAbove_succ]

theorem cartan (v : V) (l : Module.Dual ℂ V) (a : Forms V) :
    contract v (wedge l a) + wedge l (contract v a) = l v • a := by
  funext n
  ext w
  cases n with
  | zero =>
    simp [contract, wedge, curryLeft_apply_apply, alternatizeUncurryFin_apply,
      Subsingleton.elim (Fin.removeNth 0 (Matrix.vecCons v w)) w]
  | succ n =>
    simp only [Pi.add_apply, Pi.smul_apply, add_apply,
      smul_apply, contract, wedge, curryLeft_apply_apply,
      alternatizeUncurryFin_apply]
    rw [Fin.sum_univ_succ]
    simp [remove_cons, pow_succ, Finset.sum_neg_distrib, add_assoc]

theorem symbol_sq (v : V) (l : Module.Dual ℂ V) (a : Forms V) :
    symbol v l (symbol v l a) = l v • a := by
  have hc (a b : Forms V) : contract v (a+b) = contract v a + contract v b := by
    funext n
    simp [contract]
  have hw (a b : Forms V) : wedge l (a+b) = wedge l a + wedge l b := by
    funext n
    cases n with
    | zero => simp [wedge]
    | succ n =>
      have h : l.smulRight ((a+b) n) = l.smulRight (a n) + l.smulRight (b n) := by
        ext
        simp [smul_add]
      rw [wedge,h,alternatizeUncurryFin_add]
      rfl
  unfold symbol
  rw [hc,hw,contract_sq,wedge_sq,zero_add,add_zero,cartan]

variable {X : Type u} [TopologicalSpace X] (E : PlaneBundle ℂ X) (g : E.Metric)

lemma flat_self (x : X) (v : E.Fiber x) : flat E g x v v = (sq E g x v : ℂ) := by
  change E.inner g x v v = ((E.inner g x v v).re : ℂ)
  exact (Complex.conj_eq_iff_re.mp ((g _).symm ⟨x,rfl⟩ v v)).symm

theorem algebra : algebraType.{u} := by
  intro X _ E g x v a
  refine ⟨contract_sq v a, ?_, ?_⟩
  · intro hv
    have hp : 0 < sq E g x v := (g _).pos ⟨x,rfl⟩ v hv
    have he : alpha E g x v v = 1 := by
      simp [alpha,flat_self,hp.ne']
    exact ⟨he, by rw [cartan,he,one_smul]⟩
  · rw [symbol_sq,flat_self]

open Thom Transport RelativeKSpec
open BundleGroup (Good)
variable {T : Type u} [TopologicalSpace T]

def Test (x : C(T,X)) (a : ∀ t, Forms (E.Fiber (x t))) : Prop :=
  ∀ n (v : ∀ t, Fin n → E.Fiber (x t)),
    (∀ i, Good E x (fun t => v t i)) → Continuous (fun t => a t n (v t))

lemma tautological (p : C(T, Disk E g)) :
    Good E ((base E g).comp p) (fun t => E.vector (p t).val) := by
  apply (continuous_subtype_val.comp p.continuous).congr
  exact fun t => (point_vector E (p t).val).symm

lemma op_cont (L : Exterior E g) (op : ∀ p : Disk E g,
    Forms (E.Fiber (base E g p)) → Forms (E.Fiber (base E g p)))
    (h : ∀ {T : Type u} [TopologicalSpace T] (p : C(T,Disk E g))
      (a : ∀ t, Forms (E.Fiber (base E g (p t)))), Test E ((base E g).comp p) a →
        Test E ((base E g).comp p) (fun t => op (p t) (a t))) :
    continuousOp E g L op := by
  intro T _ p z hz
  let x := (base E g).comp p
  let a := fun t => L.form (x t) (z t)
  have ha : Test E x a := (L.evaluation x _ _).mp
    ⟨(pull_cont L.plus _ p p.continuous (fun t => (z t).1)).mp hz.1,
     (pull_cont L.minus _ p p.continuous (fun t => (z t).2)).mp hz.2⟩
  let b := fun t => (L.form (x t)).symm (op (p t) (a t))
  have hb : Test E x (fun t => L.form (x t) (b t)) := by
    simp only [b, LinearEquiv.apply_symm_apply]
    exact h p a ha
  have hc := (L.evaluation x (fun t => (b t).1) (fun t => (b t).2)).mpr hb
  exact ⟨(pull_cont L.plus (base E g) p p.continuous _).mpr hc.1,
    (pull_cont L.minus (base E g) p p.continuous _).mpr hc.2⟩

lemma differential_cont (L : Exterior E g) :
    continuousOp E g L (fun p => contract (E.vector p.val)) := by
  apply op_cont
  intro T _ p a ha n v hv
  apply ha (n+1) (fun t => Matrix.vecCons (E.vector (p t).val) (v t))
  intro i
  cases i using Fin.cases with
  | zero => exact tautological E g p
  | succ j => exact hv j

lemma wedge_test (p : C(T,Disk E g)) (a : ∀ t, Forms (E.Fiber (base E g (p t))))
    (ha : Test E ((base E g).comp p) a) :
    Test E ((base E g).comp p) (fun t => wedge (flat E g _ (E.vector (p t).val)) (a t)) := by
  intro n v hv
  cases n with
  | zero => exact continuous_const
  | succ n =>
    simp only [wedge, alternatizeUncurryFin_apply, LinearMap.smulRight_apply,
      smul_apply, smul_eq_mul]
    apply continuous_finsetSum
    intro i _
    have hc := ProductOperator.metric_cont g _ ((base E g).comp p).continuous
      _ _ (hv i) (tautological E g p)
    have hd := ha n (fun t => i.removeNth (v t)) (fun j => hv (i.succAbove j))
    exact continuous_const.smul (hc.mul hd)

lemma creation_cont (L : Exterior E g) :
    continuousOp E g L (fun p => wedge (flat E g _ (E.vector p.val))) := by
  apply op_cont
  intro T _ p a ha n v hv
  exact wedge_test E g p a ha n v hv

def symbolLinear (v : V) (l : Module.Dual ℂ V) : Module.End ℂ (Forms V) where
  toFun := symbol v l
  map_add' := by
    intro a b
    funext n
    ext w
    cases n <;> simp [symbol,contract,wedge,alternatizeUncurryFin_apply,
      Finset.sum_add_distrib] <;> abel
  map_smul' := by
    intro c a
    funext n
    ext w
    cases n <;> simp [symbol,contract,wedge,alternatizeUncurryFin_apply,
      Finset.mul_sum] <;>
      congr 1 <;> funext i <;> ring

def sign (a : Forms V) : Forms V := fun n => ((-1 : ℂ)^n) • a n

lemma anti (v : V) (l : Module.Dual ℂ V) (a : Forms V) :
    sign (symbol v l a) = -symbol v l (sign a) := by
  funext n
  ext w
  cases n <;> simp [sign,symbol,contract,wedge,alternatizeUncurryFin_apply,
     pow_succ, Finset.mul_sum, ← Finset.sum_neg_distrib]
  ring_nf

variable {E g} (L : Exterior E g)
abbrev P := L.plus.pullback (base E g)
abbrev N := L.minus.pullback (base E g)
abbrev Gr (p : Disk E g) := (P L).Fiber p × (N L).Fiber p

def action (p : Disk E g) : Module.End ℂ (Gr L p) :=
  let f := L.form (base E g p)
  f.symm.toLinearMap.comp ((symbolLinear (E.vector p.val)
    (flat E g _ (E.vector p.val))).comp f.toLinearMap)

lemma action_eq (p : Disk E g) (a : Gr L p) :
    L.form (base E g p) (action L p a) = symbol (E.vector p.val)
      (flat E g _ (E.vector p.val)) (L.form (base E g p) a) :=
  LinearEquiv.apply_symm_apply _ _

lemma action_odd (p : Disk E g) (a : Gr L p) :
    ((action L p a).1,-(action L p a).2) = -action L p (a.1,-a.2) := by
  apply (L.form (base E g p)).injective
  have h (z : Gr L p) : L.form (base E g p) (z.1,-z.2) =
      sign (L.form (base E g p) z) := funext (L.parity _ _ _)
  erw [h (action L p a),action_eq,anti,map_neg,action_eq,h a]
  rfl

lemma fixed_neg {W : Type} [AddCommGroup W] [Module ℂ W] (x : W) (h : x = -x) : x = 0 := by
  have hh : (2 : ℂ) • x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp hh).resolve_left two_ne_zero

lemma action_block (p : Disk E g) (a : Gr L p) :
    action L p a = ((action L p (0,a.2)).1,(action L p (a.1,0)).2) := by
  have he : (action L p (a.1,0)).1 = 0 := by
    apply fixed_neg
    simpa using congrArg Prod.fst (action_odd L p (a.1,0))
  have ho : (action L p (0,a.2)).2 = 0 := by
    apply fixed_neg
    have hh := congrArg Prod.snd (action_odd L p (0,a.2))
    change -(action L p (0,a.2)).2 = (-action L p (0,-a.2)).2 at hh
    rw [show ((0 : (P L).Fiber p),-a.2) = -((0 : (P L).Fiber p),a.2) by simp,map_neg] at hh
    simpa using hh.symm
  have e : (a.1,(0 : (N L).Fiber p)) + (0,a.2) = a := by simp
  exact (congrArg (action L p) e.symm).trans (by rw [map_add]; ext <;> simp [he,ho])

lemma action_cont (p : C(T,Disk E g)) (z : ∀ t, Gr L (p t))
    (hz : Good (P L) p (fun t => (z t).1) ∧ Good (N L) p (fun t => (z t).2)) :
    Good (P L) p (fun t => (action L (p t) (z t)).1) ∧
    Good (N L) p (fun t => (action L (p t) (z t)).2) := by
  suffices continuousOp E g L (fun q => symbol (E.vector q.val) (flat E g _ (E.vector q.val))) from
    this p z hz
  apply op_cont
  intro U _ q a ha n v hv
  have hc := ha (n+1) (fun t => Matrix.vecCons (E.vector (q t).val) (v t)) (by
    intro i
    cases i using Fin.cases with
    | zero => exact tautological E g q
    | succ j => exact hv j)
  exact hc.add (wedge_test E g q a ha n v hv)

def raise : (P L).Hom (N L) where
  linear p := (LinearMap.snd ℂ _ _).comp ((action L p).comp (LinearMap.inl ℂ _ _))
  continuous := by
    let p : C((P L).Total, Disk E g) := ⟨_,proj_cont (P L)⟩
    exact (action_cont L p (fun t => ((P L).vector t,0))
      ⟨taut _,zeroContinuous _ p⟩).2

def lower : (N L).Hom (P L) where
  linear p := (LinearMap.fst ℂ _ _).comp ((action L p).comp (LinearMap.inr ℂ _ _))
  continuous := by
    let p : C((N L).Total, Disk E g) := ⟨_,proj_cont (N L)⟩
    exact (action_cont L p (fun t => (0,(N L).vector t))
      ⟨zeroContinuous _ p,taut _⟩).1

def pairing (x : X) (s t : L.plus.Fiber x × L.minus.Fiber x) :=
  L.plus.inner L.gp x s.1 t.1 + L.minus.inner L.gm x s.2 t.2

lemma pair_sym (x : X) (s t : L.plus.Fiber x × L.minus.Fiber x) :
    star (pairing L x s t) = pairing L x t s := by
  rw [pairing, star_add]
  exact congrArg₂ (· + ·) ((L.gp _).symm ⟨x,rfl⟩ t.1 s.1) ((L.gm _).symm ⟨x,rfl⟩ t.2 s.2)

lemma pair_add (x : X) (s t u : L.plus.Fiber x × L.minus.Fiber x) :
    pairing L x (s+t) u = pairing L x s u + pairing L x t u := by
  unfold pairing PlaneBundle.inner
  simp only [Prod.fst_add,Prod.snd_add,(L.gp _).add,(L.gm _).add]
  abel

lemma pair_add_right (x : X) (s t u : L.plus.Fiber x × L.minus.Fiber x) :
    pairing L x s (t+u) = pairing L x s t + pairing L x s u := by
  rw [← pair_sym,pair_add,star_add,pair_sym,pair_sym]

lemma symmetric (x : X) (v : E.Fiber x) (a b : L.plus.Fiber x × L.minus.Fiber x) :
    pairing L x ((L.form x).symm (symbol v (flat E g x v) (L.form x a))) b =
    pairing L x a ((L.form x).symm (symbol v (flat E g x v) (L.form x b))) := by
  have h (s t : L.plus.Fiber x × L.minus.Fiber x) :
      pairing L x ((L.form x).symm (contract v (L.form x s))) t =
      pairing L x s ((L.form x).symm (wedge (flat E g x v) (L.form x t))) :=
    L.adj x v s t
  have h' := congrArg star (h b a)
  rw [pair_sym,pair_sym] at h'
  unfold symbol
  rw [map_add,map_add,pair_add,pair_add_right,h,h',add_comm]

lemma zero_inner (g : E.Metric) (x : X) (v : E.Fiber x) : E.inner g x 0 v = 0 := by
  have h := (g _).add ⟨x,rfl⟩ v 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

lemma inner_zero (g : E.Metric) (x : X) (v : E.Fiber x) : E.inner g x v 0 = 0 := by
  have h : star (E.inner g x 0 v) = E.inner g x v 0 := (g _).symm ⟨x,rfl⟩ v 0
  rw [← h,zero_inner,star_zero]

def oddFamily : OddFamily (P L) (N L) where
  g := pullbackMetric L.plus L.gp (base E g)
  k := pullbackMetric L.minus L.gm (base E g)
  up := raise L
  down := lower L
  adjoint := by
    intro p a b
    have h := symmetric L (base E g p) (E.vector p.val) (a,0) (0,b)
    unfold pairing at h
    simp only [inner_zero,zero_inner,zero_add,add_zero] at h
    exact h

lemma operator_eq (p : Disk E g) (a : Gr L p) : operator (oddFamily L) p a = action L p a :=
  (action_block L p a).symm

lemma action_invol (p : Sphere E g) (a : Gr L p.val) :
    action L p.val (action L p.val a) = a := by
  apply (L.form (base E g p.val)).injective
  erw [action_eq,action_eq,(algebra E g _ _ _).2.2]
  have hs : sq E g (E.proj p.val.val) (E.vector p.val.val) = 1 := by
    have eq (z : E.Total) : sq E g (E.proj z) (E.vector z) = normSq E g z := by
      obtain ⟨n,⟨⟨x,hx⟩,v⟩⟩ := z
      subst n
      rfl
    exact (eq _).trans p.property
  rw [hs, Complex.ofReal_one]
  exact one_smul ℂ _

def inverse : InverseOn (oddFamily L) (boundary E g) where
  inv p := action L p.val
  left p a := by rw [operator_eq]; exact action_invol L p a
  right p a := by rw [operator_eq]; exact action_invol L p a
  cont := by
    intro U _ p z hz
    exact action_cont L ((inc _).comp p) z hz

def model : Model E g where
  L := L
  differential := differential_cont E g L
  creation := creation_cont E g L
  D := oddFamily L
  evenMetric := rfl
  oddMetric := rfl
  formula := by
    intro p a
    rw [operator_eq]
    exact action_eq L p a
  inverse := inverse L

open BundleGroup (Vec)
open ProductOperator (Embedding metric_cont)
variable (E g)

lemma norm_cont : Continuous (normSq E g) := by
  apply (Complex.continuous_re.comp (metric_cont g E.proj (proj_cont E)
    E.vector E.vector (taut E) (taut E))).congr
  rintro ⟨n,⟨⟨x,hx⟩,v⟩⟩
  subst n
  rfl

lemma boundary_closed : IsClosed (boundary E g) :=
  isClosed_eq ((norm_cont E g).comp continuous_subtype_val) continuous_const

lemma sq_scale (x : X) (v : E.Fiber x) (t : ℝ) :
    sq E g x ((t : ℂ) • v) = t ^ 2 * sq E g x v := by
  have h : E.inner g x ((t : ℂ) • v) ((t : ℂ) • v) =
      (t : ℂ) * E.inner g x v ((t : ℂ) • v) := (g _).smul _ _ _ _
  have k : E.inner g x v ((t : ℂ) • v) = star ((t : ℂ) * E.inner g x v v) := by
    rw [← show E.inner g x ((t : ℂ) • v) v = (t : ℂ) * E.inner g x v v from (g _).smul ⟨x,rfl⟩ v (t : ℂ) v]
    exact ((g _).symm ⟨x,rfl⟩ v _).symm
  unfold KoszulSpec.sq
  rw [h,k]
  simp [pow_two,mul_assoc]

variable [T2Space X] [CompactSpace X]

lemma total_haus : T2Space E.Total := by
  obtain ⟨n,⟨R⟩⟩ := ProductOperator.embedding E
  let f : E.Total → X × Vec n := fun p => (E.proj p,R.i (E.proj p) (E.vector p))
  let b : X × Vec n → E.Total := fun p => E.point p.1 (R.p p.1 p.2)
  have cf : Continuous f := (proj_cont E).prodMk (R.ci _ (proj_cont E) _ (taut E))
  have cb : Continuous b := R.cp _ continuous_fst _ continuous_snd
  have h : Function.LeftInverse b f := by
    intro p
    unfold b f
    simp only [R.left,point_vector]
  exact (h.isEmbedding cb cf).t2Space

lemma disk_haus : T2Space (Disk E g) := by
  have := total_haus E
  infer_instance

abbrev Cylinder (X : Type u) (n : ℕ) := X × ↥(Metric.closedBall (0 : Vec n) 1)

variable {E} {n : ℕ} (R : Embedding E n)

def region : Set (Cylinder X n) :=
  {z | R.i z.1 (R.p z.1 z.2.val) = z.2.val ∧
    sq E g z.1 (R.p z.1 z.2.val) ≤ (1 - ‖z.2.val‖)^2}

omit [T2Space X] [CompactSpace X] in
lemma region_closed : IsClosed (region g R) := by
  have c : Continuous (fun z : Cylinder X n => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have h := R.cp _ continuous_fst _ c
  exact (isClosed_eq (R.ci _ continuous_fst _ h) c).inter
    (isClosed_le (Complex.continuous_re.comp (metric_cont g _ continuous_fst _ _ h h))
      ((continuous_const.sub c.norm).pow 2))

omit [T2Space X] [CompactSpace X] in
lemma denom (z : region g R) : 1 - ‖z.val.2.val‖ ≠ 0 := by
  intro h
  have hs := z.property.2
  rw [h,zero_pow (by decide : 2 ≠ 0)] at hs
  have hv : R.p z.val.1 z.val.2.val = 0 := by
    by_contra ne
    exact (not_lt.mpr hs) ((g _).pos ⟨_,rfl⟩ _ ne)
  have hi := z.property.1
  rw [hv,_root_.map_zero] at hi
  simp [← hi] at h

def stretch (z : region g R) : E.Total :=
  E.point z.val.1 (R.p z.val.1 (((1 - ‖z.val.2.val‖ : ℝ)⁻¹ : ℝ) • z.val.2.val))

omit [T2Space X] [CompactSpace X] in
lemma stretch_cont : Continuous (stretch g R) := by
  have c : Continuous (fun z : region g R => z.val.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  exact R.cp _ (continuous_fst.comp continuous_subtype_val) _
    (((continuous_const.sub c.norm).inv₀ (denom g R)).smul c)

omit [T2Space X] [CompactSpace X] in
lemma disk_subset : {z : E.Total | normSq E g z ≤ 1} ⊆ Set.range (stretch g R) := by
  rintro ⟨n',⟨⟨x,hx⟩,v⟩⟩ hv
  subst n'
  change sq E g x v ≤ 1 at hv
  let w := R.i x v
  let t := (1 + ‖w‖)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have e : 1 - ‖t • w‖ = t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    unfold t
    field_simp
    <;> ring
  let z : Cylinder X n := (x,⟨t • w,by rw [Metric.mem_closedBall,dist_zero_right]; linarith⟩)
  have hp : R.p x (t • w) = (t : ℂ) • v := by
    rw [← Complex.coe_smul,map_smul,R.left]
  have hz : z ∈ region g R := by
    change R.i x (R.p x (t • w)) = t • w ∧ sq E g x (R.p x (t • w)) ≤ (1 - ‖t • w‖)^2
    rw [hp,map_smul,Complex.coe_smul,sq_scale,e]
    exact ⟨rfl,mul_le_of_le_one_right (sq_nonneg _) hv⟩
  refine ⟨⟨z,hz⟩,?_⟩
  change E.point x (R.p x ((1 - ‖t • w‖)⁻¹ • t • w)) = E.point x v
  rw [e,inv_smul_smul₀ ht.ne',R.left]

lemma disk_compact (E : PlaneBundle ℂ X) (g : E.Metric) : CompactSpace (Disk E g) := by
  obtain ⟨n,⟨R⟩⟩ := ProductOperator.embedding E
  have : CompactSpace (region g R) := isCompact_iff_compactSpace.mp (region_closed g R).isCompact
  exact isCompact_iff_compactSpace.mp ((isCompact_range (stretch_cont g R)).of_isClosed_subset
    (isClosed_le (norm_cont E g) continuous_const) (disk_subset g R))

lemma product_compact (E : PlaneBundle ℂ X) (g : E.Metric) (F : PlaneBundle ℂ X) (h : F.Metric) :
    CompactSpace (ProductDisk E g F h) := by
  have := disk_compact E g
  have := disk_compact F h
  exact isCompact_iff_compactSpace.mp (isClosed_eq
    ((base E g).continuous.comp continuous_fst)
    ((base F h).continuous.comp continuous_snd)).isCompact


lemma sum_metric (F : PlaneBundle ℂ X) (h : F.Metric) :
    orthogonal E g F h (ProductOperator.sumMetric g h) := by
  intro x v w
  rw [ProductOperator.sum_inner]
  change E.inner g x ((join E F x).symm (join E F x v)).1
    ((join E F x).symm (join E F x w)).1 + F.inner h x
    ((join E F x).symm (join E F x v)).2 ((join E F x).symm (join E F x w)).2 = _
  simp

lemma scale_cont {t : T → ℝ} {p : T → E.Total} (ht : Continuous t) (hp : Continuous p) :
    Continuous (fun z => scale E (t z) (p z)) := by
  obtain ⟨_,⟨A⟩⟩ := ProductOperator.embedding E
  apply (ProductOperator.good_iff A ((proj_cont E).comp hp) (fun z =>
    (t z : ℂ) • E.vector (p z))).mpr
  simp only [map_smul]
  exact (Complex.continuous_ofReal.comp ht).smul
    (A.ci _ ((proj_cont E).comp hp) (fun z => E.vector (p z)) ((taut E).comp hp))

variable (h : E.Metric)
omit [T2Space X] [CompactSpace X] in
lemma norm_scale (p : E.Total) (t : ℝ) :
    normSq E g (scale E t p) = t^2 * normSq E g p := by
  obtain ⟨n,⟨⟨x,hx⟩,v⟩⟩ := p
  subst n
  exact sq_scale E g x v t

omit [T2Space X] [CompactSpace X] in
lemma scale_scale (p : E.Total) (s t : ℝ) : scale E s (scale E t p) = scale E (s*t) p := by
  change E.point _ ((s : ℂ) • (t : ℂ) • E.vector p) = _
  rw [smul_smul,← Complex.ofReal_mul]
  rfl

omit [T2Space X] [CompactSpace X] in
lemma scale_one (p : E.Total) : scale E 1 p = p := by
  simp [scale,point_vector]

omit [T2Space X] [CompactSpace X] in
lemma norm_zero (p : E.Total) : normSq E g p = 0 ↔ E.vector p = 0 := by
  obtain ⟨n,⟨⟨x,hx⟩,v⟩⟩ := p
  subst n
  change sq E g x v = 0 ↔ v = 0
  constructor
  · intro e
    by_contra ne
    exact (ne_of_gt (show 0 < sq E g x v from (g _).pos ⟨x,rfl⟩ v ne)) e
  · rintro rfl
    simp [KoszulSpec.sq,zero_inner]

omit [T2Space X] [CompactSpace X] in
lemma norm_pos (p : E.Total) (hv : E.vector p ≠ 0) : 0 < normSq E g p := by
  obtain ⟨n,⟨⟨x,hx⟩,v⟩⟩ := p
  subst n
  exact (g _).pos ⟨x,rfl⟩ v hv

def radial (p : E.Total) := scale E (Real.sqrt (normSq E g p / normSq E h p)) p

omit [T2Space X] [CompactSpace X] in
lemma radial_norm (p : E.Total) : normSq E h (radial g h p) = normSq E g p := by
  rw [radial,norm_scale]
  by_cases e : E.vector p = 0
  · rw [(norm_zero h p).mpr e,(norm_zero g p).mpr e,mul_zero]
  · rw [Real.sq_sqrt (div_nonneg (norm_pos g p e).le (norm_pos h p e).le),
      div_mul_cancel₀ _ (norm_pos h p e).ne']

def radialDisk (p : Disk E g) : Disk E h :=
  ⟨radial g h p.val, (radial_norm g h p.val).symm ▸ p.property⟩

omit [T2Space X] [CompactSpace X] in
lemma radial_left (p : E.Total) : radial h g (radial g h p) = p := by
  by_cases e : E.vector p = 0
  · have a (t : ℝ) : scale E t p = p := by
      unfold scale
      rw [e,smul_zero,← e,point_vector]
    unfold radial
    rw [a,a]
  have hg := norm_pos g p e
  have hh := norm_pos h p e
  unfold radial
  rw [norm_scale,norm_scale,scale_scale]
  apply Eq.trans _ (scale_one p) 
  congr 1
  rw [Real.sq_sqrt (div_nonneg hg.le hh.le),← Real.sqrt_mul (by positivity)]
  convert Real.sqrt_one using 2
  field_simp

omit [T2Space X] [CompactSpace X] in
lemma graph_eq (p q : E.Total) :
    radial g h p = q ↔ normSq E h q = normSq E g p ∧
    scale E (Real.sqrt (normSq E h p)) q = scale E (Real.sqrt (normSq E g p)) p := by
  by_cases e : E.vector p = 0
  · have a := (norm_zero g p).mpr e
    have b := (norm_zero h p).mpr e
    rw [a,b,Real.sqrt_zero,radial,a,b,zero_div,Real.sqrt_zero]
    constructor
    · rintro rfl
      simp [norm_scale,scale_scale]
    · rintro ⟨hq,he⟩
      have eq : scale E 0 q = q := by
        unfold scale
        rw [(norm_zero h q).mp hq,smul_zero,← (norm_zero h q).mp hq,point_vector]
      exact he.symm.trans eq
  have hg := norm_pos g p e
  have hh := norm_pos h p e
  have law : scale E (Real.sqrt (normSq E h p)) (radial g h p) =
      scale E (Real.sqrt (normSq E g p)) p := by
    rw [radial,scale_scale,Real.sqrt_div hg.le,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hh).ne']
  refine ⟨by rintro rfl; exact ⟨radial_norm g h p,law⟩, fun he => ?_⟩
  have a := congrArg (scale E (Real.sqrt (normSq E h p))⁻¹) (law.trans he.2.symm)
  rwa [scale_scale,scale_scale,inv_mul_cancel₀ (Real.sqrt_pos.mpr hh).ne',scale_one,scale_one] at a

lemma radial_cont : Continuous (radialDisk g h) := by
  have := disk_compact E h
  have := total_haus E
  apply continuous_of_isClosed_graph
  let p : Disk E g × Disk E h → E.Total := fun z => z.1.val
  let q : Disk E g × Disk E h → E.Total := fun z => z.2.val
  have cp : Continuous p := continuous_subtype_val.comp continuous_fst
  have cq : Continuous q := continuous_subtype_val.comp continuous_snd
  have a := (norm_cont E g).comp cp
  have b := (norm_cont E h).comp cp
  have c := (norm_cont E h).comp cq
  convert (isClosed_eq c a).inter (isClosed_eq (scale_cont b.sqrt cq) (scale_cont a.sqrt cp)) using 1
  ext z
  change radialDisk g h z.1 = z.2 ↔ _
  rw [Subtype.ext_iff]
  exact graph_eq g h _ _

def radialHomeo : Disk E g ≃ₜ Disk E h where
  toFun := radialDisk g h
  invFun := radialDisk h g
  left_inv p := Subtype.ext (radial_left g h p.val)
  right_inv p := Subtype.ext (radial_left h g p.val)
  continuous_toFun := radial_cont g h
  continuous_invFun := radial_cont h g

lemma radial_boundary (p : Disk E g) :
    p ∈ boundary E g ↔ radialHomeo g h p ∈ boundary E h := by
  change normSq E g p.val = 1 ↔ normSq E h (radial g h p.val) = 1
  rw [radial_norm]


variable {g h}
omit [T2Space X] [CompactSpace X] in
lemma model_extends (A : Model E g) : ProductSpec.Extends A.rep A.D := by
  let i (V : PlaneBundle ℂ (Disk E g)) :
      Identification (single V) (single V) (ContinuousMap.id _) (ContinuousMap.id _) :=
    { e := fun _ => LinearEquiv.refl ℂ _
      cont := by intro T _ p v hv; exact hv
      back := by intro T _ p v hv; exact hv }
  exact ⟨i _,i _,fun _ _ => rfl⟩

variable {F : PlaneBundle ℂ X} {k : F.Metric}

def gradedSeam (A : Model E g) (B : Model F k) :
    ProductSpec.Seam (boundary E g) (boundary F k) A.D B.D := by
  have := disk_compact E g
  have := disk_compact F k
  have := disk_haus E g
  have := disk_haus F k
  exact ProductOperator.productSeam (model_extends A) (model_extends B)

lemma product_restriction (A : Model E g) (B : Model F k) :
    ∃ b : Triple (faces E g F k), IsRestriction b
      (ProductSpec.triple A.D B.D (gradedSeam A B))
      ⟨Subtype.val,continuous_subtype_val⟩ (fun _ i => i) :=
  ProductOperator.restrict_exists _ _ _

omit [T2Space X] [CompactSpace X] in
lemma combined_norm {l : (E.sum F).Metric} (hl : orthogonal E g F k l)
    (z : ProductDisk E g F k) :
    normSq (E.sum F) l (combined E g F k z) =
    normSq E g z.val.1.val + normSq F k z.val.2.val := by
  obtain ⟨⟨⟨⟨m,⟨⟨x,hx⟩,v⟩⟩,hv⟩,⟨⟨n,⟨⟨y,hy⟩,w⟩⟩,hw⟩⟩,he⟩ := z
  subst m
  subst n
  change x = y at he
  subst y
  exact (congrArg RCLike.re (hl x (v,w) (v,w))).trans (map_add _ _ _)

omit [T2Space X] [CompactSpace X] in
lemma face_max (z : ProductDisk E g F k) :
    z ∈ faces E g F k ↔ max (normSq E g z.val.1.val) (normSq F k z.val.2.val) = 1 := by
  change _ = (1 : ℝ) ∨ _ = (1 : ℝ) ↔ _
  have h₁ := z.val.1.property
  have h₂ := z.val.2.property
  rcases le_total (normSq E g z.val.1.val) (normSq F k z.val.2.val) with he | he
  · rw [max_eq_right he]
    exact ⟨fun h => h.elim (fun e => le_antisymm h₂ (e.ge.trans he)) id, Or.inr⟩
  · rw [max_eq_left he]
    exact ⟨fun h => h.elim id (fun e => le_antisymm h₁ (e.ge.trans he)), Or.inl⟩


variable (E F)
def splitPair (p : (E.sum F).Total) : E.Total × F.Total :=
  let x := (E.sum F).proj p
  let v := (join E F x).symm ((E.sum F).vector p)
  (E.point x v.1,F.point x v.2)

omit [T2Space X] [CompactSpace X] in
lemma split_cont : Continuous (splitPair E F) := by
  have h := (BundleGroup.parts E F _ (proj_cont (E.sum F)) _).mp (taut (E.sum F))
  exact Continuous.prodMk h.1 h.2

omit [T2Space X] [CompactSpace X] in
lemma split_scale (p : (E.sum F).Total) (t : ℝ) :
    splitPair E F (scale (E.sum F) t p) =
      (scale E t (splitPair E F p).1,scale F t (splitPair E F p).2) := by
  change (E.point _ (((join E F _).symm ((t : ℂ) • (E.sum F).vector p)).1),
    F.point _ (((join E F _).symm ((t : ℂ) • (E.sum F).vector p)).2)) = _
  rw [map_smul]
  rfl

variable {E F}
omit [T2Space X] [CompactSpace X] in
lemma split_combined (z : ProductDisk E g F k) :
    splitPair E F (combined E g F k z) = (z.val.1.val,z.val.2.val) := by
  obtain ⟨⟨⟨⟨m,⟨⟨x,hx⟩,v⟩⟩,hv⟩,⟨⟨n,⟨⟨y,hy⟩,w⟩⟩,hw⟩⟩,he⟩ := z
  subst m
  subst n
  change x = y at he
  subst y
  change (E.point x ((join E F x).symm (join E F x (v,w))).1,
    F.point x ((join E F x).symm (join E F x (v,w))).2) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

omit [T2Space X] [CompactSpace X] in
lemma combined_inj : Function.Injective (combined E g F k) := by
  intro a b e
  have s := congrArg (splitPair E F) e
  rw [split_combined,split_combined] at s
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst s)) (Subtype.ext (congrArg Prod.snd s)))

omit [T2Space X] [CompactSpace X] in
lemma combined_cont : Continuous (combined E g F k) := by
  let p := combined E g F k
  have cx : Continuous (fun z => (E.sum F).proj (p z)) :=
    (base E g).continuous.comp (continuous_fst.comp continuous_subtype_val)
  have c : Continuous (fun z => splitPair E F (p z)) := by
    simp only [p,split_combined]
    exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have a := (BundleGroup.parts E F _ cx (fun z => (E.sum F).vector (p z))).mpr ⟨c.fst,c.snd⟩
  exact a.congr (fun z => point_vector _ _)

variable (g k)
def maximum (p : (E.sum F).Total) :=
  max (normSq E g (splitPair E F p).1) (normSq F k (splitPair E F p).2)

omit [T2Space X] [CompactSpace X] in
lemma max_scale (p : (E.sum F).Total) (t : ℝ) :
    maximum g k (scale (E.sum F) t p) = t^2 * maximum g k p := by
  unfold maximum
  rw [split_scale,norm_scale,norm_scale,mul_max_of_nonneg _ _ (sq_nonneg t)]

omit [T2Space X] [CompactSpace X] in
lemma maximum_pos (p : (E.sum F).Total) (hp : (E.sum F).vector p ≠ 0) :
    0 < maximum g k p := by
  let x := (E.sum F).proj p
  let v := (join E F x).symm ((E.sum F).vector p)
  by_cases h : v.1 = 0
  · have hn : v.2 ≠ 0 := fun e => hp ((map_eq_zero_iff _ (join E F x).symm.injective).mp
      (show v = 0 from Prod.ext h e))
    exact lt_max_of_lt_right (norm_pos k (F.point x v.2) hn)
  · exact lt_max_of_lt_left (norm_pos g (E.point x v.1) h)

omit [T2Space X] [CompactSpace X] in
lemma max_zero (p : (E.sum F).Total) (hp : (E.sum F).vector p = 0) : maximum g k p = 0 := by
  unfold maximum splitPair
  simp only [hp,_root_.map_zero,Prod.fst_zero,Prod.snd_zero]
  rw [(norm_zero g _).mpr rfl,(norm_zero k _).mpr rfl,max_self]

omit [T2Space X] [CompactSpace X] in
lemma max_range (p : (E.sum F).Total) (hp : maximum g k p ≤ 1) :
    ∃ z, combined E g F k z = p := by
  obtain ⟨n,⟨⟨x,hx⟩,v⟩⟩ := p
  subst n
  let u := (join E F x).symm v
  have e := max_le_iff.mp hp
  refine ⟨⟨(⟨E.point x u.1,e.1⟩,⟨F.point x u.2,e.2⟩),rfl⟩,?_⟩
  change (E.sum F).point x (join E F x ((join E F x).symm v)) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

variable (l : (E.sum F).Metric)
def toEuclid (p : (E.sum F).Total) :=
  scale (E.sum F) (Real.sqrt (maximum g k p / normSq (E.sum F) l p)) p
def toMax (p : (E.sum F).Total) :=
  scale (E.sum F) (Real.sqrt (normSq (E.sum F) l p / maximum g k p)) p

omit [T2Space X] [CompactSpace X] in
lemma norm_euclid (p : (E.sum F).Total) : normSq (E.sum F) l (toEuclid g k l p) = maximum g k p := by
  rw [toEuclid,norm_scale]
  by_cases e : (E.sum F).vector p = 0
  · rw [(norm_zero l p).mpr e,max_zero g k p e,mul_zero]
  · rw [Real.sq_sqrt (div_nonneg (maximum_pos g k p e).le (norm_pos l p e).le),
      div_mul_cancel₀ _ (norm_pos l p e).ne']

omit [T2Space X] [CompactSpace X] in
lemma norm_max (p : (E.sum F).Total) : maximum g k (toMax g k l p) = normSq (E.sum F) l p := by
  rw [toMax,max_scale]
  by_cases e : (E.sum F).vector p = 0
  · rw [(norm_zero l p).mpr e,max_zero g k p e,mul_zero]
  · rw [Real.sq_sqrt (div_nonneg (norm_pos l p e).le (maximum_pos g k p e).le),
      div_mul_cancel₀ _ (maximum_pos g k p e).ne']

omit [T2Space X] [CompactSpace X] in
lemma max_left (p : (E.sum F).Total) : toMax g k l (toEuclid g k l p) = p := by
  by_cases e : (E.sum F).vector p = 0
  · have a (t : ℝ) : scale (E.sum F) t p = p := by
      unfold scale
      rw [e,smul_zero,← e,point_vector]
    unfold toMax toEuclid
    rw [a,a]
  have hg := maximum_pos g k p e
  have hh := norm_pos l p e
  unfold toMax toEuclid
  rw [norm_scale,max_scale,scale_scale]
  apply Eq.trans _ (scale_one p) 
  congr 1
  rw [Real.sq_sqrt (div_nonneg hg.le hh.le),← Real.sqrt_mul (by positivity)]
  convert Real.sqrt_one using 2
  field_simp

omit [T2Space X] [CompactSpace X] in
lemma max_graph (p q : (E.sum F).Total) :
    toEuclid g k l p = q ↔ normSq (E.sum F) l q = maximum g k p ∧
    scale (E.sum F) (Real.sqrt (normSq (E.sum F) l p)) q = scale (E.sum F) (Real.sqrt (maximum g k p)) p := by
  by_cases e : (E.sum F).vector p = 0
  · have a := max_zero g k p e
    have b := (norm_zero l p).mpr e
    rw [a,b,Real.sqrt_zero,toEuclid,a,b,zero_div,Real.sqrt_zero]
    constructor
    · rintro rfl
      simp [norm_scale,scale_scale]
    · rintro ⟨hq,he⟩
      have eq : scale (E.sum F) 0 q = q := by
        unfold scale
        rw [(norm_zero l q).mp hq,smul_zero,← (norm_zero l q).mp hq,point_vector]
      exact he.symm.trans eq
  have hg := maximum_pos g k p e
  have hh := norm_pos l p e
  have law : scale (E.sum F) (Real.sqrt (normSq (E.sum F) l p)) (toEuclid g k l p) =
      scale (E.sum F) (Real.sqrt (maximum g k p)) p := by
    rw [toEuclid,scale_scale,Real.sqrt_div hg.le,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hh).ne']
  refine ⟨by rintro rfl; exact ⟨norm_euclid g k l p,law⟩, fun he => ?_⟩
  have a := congrArg (scale (E.sum F) (Real.sqrt (normSq (E.sum F) l p))⁻¹) (law.trans he.2.symm)
  rwa [scale_scale,scale_scale,inv_mul_cancel₀ (Real.sqrt_pos.mpr hh).ne',scale_one,scale_one] at a

omit [T2Space X] [CompactSpace X] in
lemma max_right (p : (E.sum F).Total) : toEuclid g k l (toMax g k l p) = p := by
  by_cases e : (E.sum F).vector p = 0
  · have a (t : ℝ) : scale (E.sum F) t p = p := by
      unfold scale
      rw [e,smul_zero,← e,point_vector]
    unfold toEuclid toMax
    rw [a,a]
  have hg := norm_pos l p e
  have hh := maximum_pos g k p e
  unfold toEuclid toMax
  rw [max_scale,norm_scale,scale_scale]
  apply Eq.trans _ (scale_one p) 
  congr 1
  rw [Real.sq_sqrt (div_nonneg hg.le hh.le),← Real.sqrt_mul (by positivity)]
  convert Real.sqrt_one using 2
  field_simp

def sumDisk (z : ProductDisk E g F k) : Disk (E.sum F) l :=
  ⟨toEuclid g k l (combined E g F k z),by
    rw [norm_euclid,maximum,split_combined]
    exact max_le z.val.1.property z.val.2.property⟩

omit [T2Space X] [CompactSpace X] in
lemma sum_bijective : Function.Bijective (sumDisk g k l) := by
  constructor
  · intro a b e
    exact combined_inj ((show Function.LeftInverse (toMax g k l) (toEuclid g k l)
      from max_left g k l).injective (congrArg Subtype.val e))
  · intro y
    obtain ⟨z,hz⟩ := max_range g k (toMax g k l y.val)
      (by rw [norm_max]; exact y.property)
    refine ⟨z,Subtype.ext ?_⟩
    change toEuclid g k l (combined E g F k z) = y.val
    rw [hz,max_right]

lemma sum_cont : Continuous (sumDisk g k l) := by
  have := disk_compact (E.sum F) l
  have := total_haus (E.sum F)
  apply continuous_of_isClosed_graph
  let p : ProductDisk E g F k × Disk (E.sum F) l → (E.sum F).Total :=
    fun z => combined E g F k z.1
  let q : ProductDisk E g F k × Disk (E.sum F) l → (E.sum F).Total := fun z => z.2.val
  have cp : Continuous p := combined_cont.comp continuous_fst
  have cq : Continuous q := continuous_subtype_val.comp continuous_snd
  have a : Continuous (fun z => maximum g k (p z)) :=
    ((norm_cont E g).comp ((split_cont E F).comp cp).fst).max
      ((norm_cont F k).comp ((split_cont E F).comp cp).snd)
  have b := (norm_cont (E.sum F) l).comp cp
  have c := (norm_cont (E.sum F) l).comp cq
  convert (isClosed_eq c a).inter (isClosed_eq (scale_cont b.sqrt cq) (scale_cont a.sqrt cp)) using 1
  ext z
  change sumDisk g k l z.1 = z.2 ↔ _
  rw [Subtype.ext_iff]
  exact max_graph g k l _ _

def sumHomeo : ProductDisk E g F k ≃ₜ Disk (E.sum F) l := by
  have := product_compact E g F k
  have := disk_haus (E.sum F) l
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (sum_bijective g k l))
    (sum_cont g k l)

lemma sum_boundary (p : ProductDisk E g F k) :
    p ∈ faces E g F k ↔ sumHomeo g k l p ∈ boundary (E.sum F) l := by
  change _ ↔ normSq (E.sum F) l (toEuclid g k l (combined E g F k p)) = 1
  rw [norm_euclid,maximum,split_combined]
  exact face_max p


section Comparison
open scoped unitInterval
open ProductOperator (mix good_mix path_seam inverse_family)
variable {g}
variable (U : Exterior E g) (W : Exterior E h)

def changeForm (x : X) := (U.form x).trans (W.form x).symm

omit [T2Space X] [CompactSpace X] in
lemma change_sign (x : X) (a : U.plus.Fiber x × U.minus.Fiber x) :
    changeForm U W x (a.1,-a.2) = ((changeForm U W x a).1,-(changeForm U W x a).2) := by
  apply (W.form x).injective
  funext i
  rw [W.parity]
  simp only [Prod.mk.eta,changeForm,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact U.parity x a.1 a.2 i

def plusChange (x : X) : U.plus.Fiber x →ₗ[ℂ] W.plus.Fiber x :=
  (LinearMap.fst ℂ _ _).comp ((changeForm U W x).toLinearMap.comp (LinearMap.inl ℂ _ _))
def minusChange (x : X) : U.minus.Fiber x →ₗ[ℂ] W.minus.Fiber x :=
  (LinearMap.snd ℂ _ _).comp ((changeForm U W x).toLinearMap.comp (LinearMap.inr ℂ _ _))

omit [T2Space X] [CompactSpace X] in
lemma change_plus (x : X) (a : U.plus.Fiber x) :
    changeForm U W x (a,0) = (plusChange U W x a,0) := by
  refine Prod.ext rfl (fixed_neg _ ?_)
  simpa using congrArg Prod.snd (change_sign U W x (a,0))

omit [T2Space X] [CompactSpace X] in
lemma change_minus (x : X) (a : U.minus.Fiber x) :
    changeForm U W x (0,a) = (0,minusChange U W x a) := by
  refine Prod.ext (fixed_neg _ ?_) rfl
  have e := change_sign U W x (0,a)
  change changeForm U W x (0,-a) = _ at e
  rw [show ((0 : U.plus.Fiber x),-a) = -((0 : U.plus.Fiber x),a) by simp,map_neg] at e
  exact (congrArg Prod.fst e).symm

omit [T2Space X] [CompactSpace X] in
lemma change_left (x : X) (a : U.plus.Fiber x × U.minus.Fiber x) :
    changeForm W U x (changeForm U W x a) = a := by simp [changeForm]

def plusIso (x : X) : U.plus.Fiber x ≃ₗ[ℂ] W.plus.Fiber x where
  toLinearMap := plusChange U W x
  invFun := plusChange W U x
  left_inv a := by
    have h := change_left U W x (a,0)
    rw [change_plus,change_plus] at h
    exact congrArg Prod.fst h
  right_inv a := by
    have h := change_left W U x (a,0)
    rw [change_plus,change_plus] at h
    exact congrArg Prod.fst h

def minusIso (x : X) : U.minus.Fiber x ≃ₗ[ℂ] W.minus.Fiber x where
  toLinearMap := minusChange U W x
  invFun := minusChange W U x
  left_inv a := by
    have h := change_left U W x (0,a)
    rw [change_minus,change_minus] at h
    exact congrArg Prod.snd h
  right_inv a := by
    have h := change_left W U x (0,a)
    rw [change_minus,change_minus] at h
    exact congrArg Prod.snd h

omit [T2Space X] [CompactSpace X] in
lemma change_cont (x : C(T,X)) (a : ∀ t, U.plus.Fiber (x t) × U.minus.Fiber (x t))
    (ha : Good U.plus x (fun t => (a t).1) ∧ Good U.minus x (fun t => (a t).2)) :
    Good W.plus x (fun t => (changeForm U W (x t) (a t)).1) ∧
    Good W.minus x (fun t => (changeForm U W (x t) (a t)).2) := by
  apply (W.evaluation x _ _).mpr
  simp only [Prod.mk.eta,changeForm,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact (U.evaluation x (fun t => (a t).1) (fun t => (a t).2)).mp ha

omit [T2Space X] [CompactSpace X] in
lemma plus_cont (x : C(T,X)) (a : ∀ t, U.plus.Fiber (x t)) (ha : Good U.plus x a) :
    Good W.plus x (fun t => plusIso U W (x t) (a t)) :=
  (change_cont U W x (fun t => (a t,0)) ⟨ha,zeroContinuous _ x⟩).1

omit [T2Space X] [CompactSpace X] in
lemma minus_cont (x : C(T,X)) (a : ∀ t, U.minus.Fiber (x t)) (ha : Good U.minus x a) :
    Good W.minus x (fun t => minusIso U W (x t) (a t)) :=
  (change_cont U W x (fun t => (0,a t)) ⟨zeroContinuous _ x,ha⟩).2

def plusId : Identification (single (P U)) (single (P W)) (ContinuousMap.id _)
    ⟨radialHomeo g h,(radialHomeo g h).continuous⟩ where
  e p := plusIso U W (base E g p)
  cont := by
    intro T _ b v hv
    let c := (base E g).comp b
    let d := (radialHomeo g h) ∘ b
    apply (pull_cont W.plus (base E h) d ((radialHomeo g h).continuous.comp b.continuous) _).mpr
    exact plus_cont U W c v ((pull_cont U.plus (base E g) b b.continuous _).mp hv)
  back := by
    intro T _ b v hv
    let c := (base E g).comp b
    let d := (radialHomeo g h) ∘ b
    apply (pull_cont U.plus (base E g) b b.continuous _).mpr
    exact plus_cont W U c v ((pull_cont W.plus (base E h) d
      ((radialHomeo g h).continuous.comp b.continuous) _).mp hv)

def minusId : Identification (single (N U)) (single (N W)) (ContinuousMap.id _)
    ⟨radialHomeo g h,(radialHomeo g h).continuous⟩ where
  e p := minusIso U W (base E g p)
  cont := by
    intro T _ b v hv
    let c := (base E g).comp b
    let d := (radialHomeo g h) ∘ b
    apply (pull_cont W.minus (base E h) d ((radialHomeo g h).continuous.comp b.continuous) _).mpr
    exact minus_cont U W c v ((pull_cont U.minus (base E g) b b.continuous _).mp hv)
  back := by
    intro T _ b v hv
    let c := (base E g).comp b
    let d := (radialHomeo g h) ∘ b
    apply (pull_cont U.minus (base E g) b b.continuous _).mpr
    exact minus_cont W U c v ((pull_cont W.minus (base E h) d
      ((radialHomeo g h).continuous.comp b.continuous) _).mp hv)

variable (A : Model E g) (B : Model E h)
def transported : (P A.L).Hom (N A.L) where
  linear p := ((minusId A.L B.L).e p).symm.toLinearMap.comp
    ((B.D.up.linear (radialHomeo g h p)).comp ((plusId A.L B.L).e p).toLinearMap)
  continuous := by
    let p : C((P A.L).Total,Disk E g) := ⟨_,proj_cont _⟩
    exact (minusId A.L B.L).back p _
      (B.D.up.continuous.comp ((plusId A.L B.L).cont p _ (taut _)))

lemma up_formula (p : Disk E g) (a : (P A.L).Fiber p) :
    A.L.form (base E g p) (0,A.D.up.linear p a) =
      symbol (E.vector p.val) (flat E g _ (E.vector p.val)) (A.L.form (base E g p) (a,0)) := by
  have e := A.formula p (a,0)
  have h0 : operator A.D p (a,0) = (0,A.D.up.linear p a) := by
    exact Prod.ext (_root_.map_zero (A.D.down.linear p)) rfl
  rw [h0] at e
  exact e

lemma other_formula (p : Disk E g) (a : (P A.L).Fiber p) :
    A.L.form (base E g p) (0,(transported A B).linear p a) =
      let v := E.vector (radialHomeo g h p).val
      symbol v (flat E h _ v) (A.L.form (base E g p) (a,0)) := by
  let x := base E g p
  let b := plusIso A.L B.L x a
  let q := radialHomeo g h p
  let w := B.D.up.linear q b
  have i : B.L.form x (b,0) = A.L.form x (a,0) := by
    change B.L.form x (plusChange A.L B.L x a,0) = _
    erw [← change_plus]
    simp [changeForm]
  have j : A.L.form x (0,minusChange B.L A.L x w) = B.L.form x (0,w) := by
    erw [← change_minus]
    simp [changeForm]
  refine j.trans ?_
  refine (up_formula B q b).trans ?_
  exact congrArg (symbol _ _) i

lemma mix_symbol (v w : V) (f j : Module.Dual ℂ V) (a : Forms V) (s t : ℂ) :
    s • symbol v f a + t • symbol w j a = symbol (s • v + t • w) (s • f + t • j) a := by
  have hc : contract (s • v + t • w) a = s • contract v a + t • contract w a := by
    funext i
    simp [contract]
  have hw : wedge (s • f + t • j) a = s • wedge f a + t • wedge j a := by
    funext i
    cases i with
    | zero => simp [wedge]
    | succ n =>
      have e : (s • f + t • j).smulRight (a n) =
          s • f.smulRight (a n) + t • j.smulRight (a n) := by
        apply LinearMap.ext
        intro u
        simp [add_smul,mul_smul]
      simp only [wedge,e,alternatizeUncurryFin_add,alternatizeUncurryFin_smul,Pi.add_apply,
        Pi.smul_apply]
  unfold symbol
  rw [hc,hw,smul_add,smul_add,add_add_add_comm]

omit [T2Space X] [CompactSpace X] in
lemma pos_combo (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (t : I) :
    0 < (1 - t.val) * x + t.val * y := by
  rcases t.property.1.eq_or_lt with e|e
  · rw [← e]; simpa using hx
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) hx.le) (mul_pos e hy)

omit [T2Space X] [CompactSpace X] in
lemma mix_nonzero (g h : E.Metric) (x : X) (v : E.Fiber x) (hv : v ≠ 0) (r : ℝ) (hr : 0 < r) (t : I) :
    ((1 - (t.val : ℂ)) • flat E g x v + (t.val : ℂ) • flat E h x ((r : ℂ) • v))
      ((1 - (t.val : ℂ)) • v + (t.val : ℂ) • (r : ℂ) • v) ≠ 0 := by
  have a : 0 < sq E g x v := (g _).pos ⟨x,rfl⟩ v hv
  have b : 0 < sq E h x v := (h _).pos ⟨x,rfl⟩ v hv
  have e : flat E h x ((r : ℂ) • v) v = (r : ℂ) * (sq E h x v : ℂ) := by
    have d : star (flat E h x v ((r : ℂ) • v)) = flat E h x ((r : ℂ) • v) v :=
      (h _).symm ⟨x,rfl⟩ v _
    rw [← d,map_smul,flat_self]
    simp
  rw [smul_smul,← add_smul,map_smul]
  simp only [smul_eq_mul,LinearMap.add_apply,LinearMap.smul_apply,e,flat_self]
  have i := pos_combo 1 r one_pos hr t
  have j := pos_combo _ _ a (mul_pos hr b) t
  have c : (((1-t.val)*1 + t.val*r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast i.ne'
  have d : (((1-t.val)*sq E g x v + t.val*(r*sq E h x v) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast j.ne'
  simpa using mul_ne_zero c d

def mixed (p : Disk E g) (t : I) := mix (A.D.up.linear p) ((transported A B).linear p) t

lemma mix_injective (p : Sphere E g) (t : I) : Function.Injective (mixed A B p.val t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  let x := base E g p.val
  let v : E.Fiber x := E.vector p.val.val
  let r := Real.sqrt (normSq E g p.val.val / normSq E h p.val.val)
  let w := (r : ℂ) • v
  let s := 1 - (t.val : ℂ)
  let z : Forms (E.Fiber x) := A.L.form x (a,0)
  let f : Module.Dual ℂ (E.Fiber x) := s • flat E g x v + (t.val : ℂ) • flat E h x w
  let u : E.Fiber x := s • v + (t.val : ℂ) • w
  have hv : v ≠ 0 := fun e => zero_ne_one (((norm_zero g _).mpr e).symm.trans p.property)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos (norm_pos g _ hv) (norm_pos h _ hv))
  have hfu : f u ≠ 0 := mix_nonzero g h x v hv r hr t
  have he : symbol u f z = 0 := by
    refine (mix_symbol v w (flat E g x v) (flat E h x w) z s (t.val : ℂ)).symm.trans ?_
    have h₁ : A.L.form x (0,A.D.up.linear p.val a) = symbol v (flat E g x v) z :=
      up_formula A p.val a
    have h₂ : A.L.form x (0,(transported A B).linear p.val a) = symbol w (flat E h x w) z :=
      other_formula A B p.val a
    erw [← h₁,← h₂,← map_smul,← map_smul,← map_add]
    apply (_root_.map_eq_zero_iff _ (A.L.form x).injective).mpr
    exact Prod.ext (by simp) ha
  have hz := symbol_sq u f z
  rw [he] at hz
  have hzero : symbol u f 0 = 0 := _root_.map_zero (symbolLinear u f)
  have hzz := (smul_eq_zero.mp (hz.symm.trans hzero)).resolve_left hfu
  exact congrArg Prod.fst ((map_eq_zero_iff _ (A.L.form x).injective).mp hzz)

def mixIso (t : I) (p : Sphere E g) : (P A.L).Fiber p.val ≃ₗ[ℂ] (N A.L).Fiber p.val :=
  LinearEquiv.ofBijective (mixed A B p.val t) ⟨mix_injective A B p t,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((show (P A.L).Fiber p.val ≃ₗ[ℂ] (N A.L).Fiber p.val from (block A.D A.inverse).e p).finrank_eq)).mp (mix_injective A B p t)⟩

def mixedSeam (t : I) : Identification (single (P A.L)) (single (N A.L))
    (inc (boundary E g)) (inc (boundary E g)) := by
  have := disk_compact E g
  have := disk_haus E g
  have c : Along (single (P A.L)) (single (N A.L)) (inc (boundary E g))
      (inc (boundary E g)) (fun p => mixIso A B t p) := by
    intro U _ b w hw
    exact good_mix A.D.up (transported A B) _ ((inc _).comp b).continuous
      (ContinuousMap.const _ t) w hw
  exact ⟨mixIso A B t,c,inverse_family (.atom _) (.atom _) _ c⟩

lemma independent : comparison A B := by
  have := disk_compact E g
  have := disk_haus E g
  refine ⟨radialHomeo g h,fun p => rfl, radial_boundary g h,
    fun p hp => (radial_boundary g h p).mp hp,
    ofBundles _ _ (mixedSeam A B 1),⟨plusId A.L B.L,minusId A.L B.L,?_⟩,?_⟩
  · intro p a
    change (minusId A.L B.L).e p.val (mix (A.D.up.linear p.val) ((transported A B).linear p.val) 1 a) = _
    rw [ProductOperator.mix_one]
    exact ((minusId A.L B.L).e p.val).apply_symm_apply _
  · have e : mixedSeam A B 0 = block A.D A.inverse := by
      have he : (mixedSeam A B 0).e = (block A.D A.inverse).e := by
        funext p
        apply LinearEquiv.ext
        intro a
        change mix (A.D.up.linear p.val) ((transported A B).linear p.val) 0 a = _
        rw [ProductOperator.mix_zero]
        rfl
      generalize mixedSeam A B 0 = i at he ⊢
      generalize block A.D A.inverse = j at he ⊢
      cases i
      cases j
      congr
    have q := path_seam (.atom (P A.L)) (.atom (N A.L)) (mixedSeam A B) (by
      intro T _ b r w hw
      exact good_mix A.D.up (transported A B) _ ((inc _).comp b).continuous r w hw)
    rw [e] at q
    exact q

end Comparison

section Product
variable {g k l} (A : Model E g) (B : Model F k) (C : Model (E.sum F) l)

def intoDisks : C(ProductDisk E g F k, Disk E g × Disk F k) := ⟨_,continuous_subtype_val⟩
def intoSum : C(ProductDisk E g F k, Disk (E.sum F) l) :=
  ⟨sumDisk g k l,sum_cont g k l⟩

lemma product_of_identifications
    (i : Identification (ProductSpec.even (P A.L) (N A.L) (P B.L) (N B.L))
      (single (P C.L)) intoDisks intoSum)
    (j : Identification (ProductSpec.odd (P A.L) (N A.L) (P B.L) (N B.L))
      (single (N C.L)) intoDisks intoSum)
    (h : ∀ (p : ↥(faces E g F k)) v,
      j.e p.val (ProductSpec.up A.D B.D p.val.val v) =
        C.D.up.linear (sumDisk g k l p.val) (i.e p.val v)) :
    multiplicative A B C := by
  obtain ⟨b,u,w,comm⟩ := product_restriction A B
  have he : Set.MapsTo (sumHomeo g k l) (faces E g F k) (boundary (E.sum F) l) :=
    fun p hp => (sum_boundary g k l p).mp hp
  refine ⟨sumHomeo g k l,?_,sum_boundary g k l,he,gradedSeam A B,b,b,?_,
    ⟨u,w,comm⟩,rfl⟩
  · intro p
    change toEuclid g k l (combined E g F k p) = _
    rw [toEuclid,maximum,split_combined]
  · let a : Identification b.E (single (P C.L)) (ContinuousMap.id _) intoSum :=
      { e := fun p => (u.e p).trans (i.e p)
        cont := by intro T _ z v hv; exact i.cont z _ (u.cont z v hv)
        back := by intro T _ z v hv; exact u.back z _ (i.back z v hv) }
    let d : Identification b.F (single (N C.L)) (ContinuousMap.id _) intoSum :=
      { e := fun p => (w.e p).trans (j.e p)
        cont := by intro T _ z v hv; exact j.cont z _ (w.cont z v hv)
        back := by intro T _ z v hv; exact w.back z _ (j.back z v hv) }
    refine ⟨a,d,?_⟩
    intro p v
    exact (congrArg (j.e p.val) ((comm p v).trans
      ((gradedSeam A B).property ⟨p.val.val,p.property⟩ (u.e p.val v)))).trans
        (h p (u.e p.val v))

end Product
end IndexGeometry.TOP05.Koszul

noncomputable section
namespace IndexGeometry.TOP05.Koszul
open KoszulSpec AlternatingMap
open BundleGroup (Vec Good)
open ProductOperator (Embedding)
open Gluing.Descent
universe u
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {X T : Type u} [TopologicalSpace X] [TopologicalSpace T]
variable {E : PlaneBundle ℂ X} {n : ℕ}

def restrictForms (f : W →ₗ[ℂ] V) : Forms V →ₗ[ℂ] Forms W where
  toFun a k := (a k).compLinearMap f
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def piece (b : Bool) : Module.End ℂ (Forms V) where
  toFun a k := if decide (k % 2 = 0) = b then a k else 0
  map_add' := by intros; funext k; simp; split <;> simp
  map_smul' := by intros; funext k; simp

lemma piece_eq (b : Bool) (a : Forms V) (k : ℕ) :
    piece b a k = if decide (k % 2 = 0) = b then a k else 0 := rfl

lemma piece_sum (a : Forms V) : piece true a + piece false a = a := by
  funext k
  by_cases h : k % 2 = 0 <;> simp [piece_eq,h]

lemma piece_idem (b : Bool) (a : Forms V) : piece b (piece b a) = piece b a := by
  funext k
  simp only [piece_eq]
  split <;> rfl

lemma piece_disjoint (a : Forms V) : piece true (piece false a) = 0 := by
  funext k
  by_cases h : k % 2 = 0 <;> simp [piece_eq,h]

abbrev TupleIndex (n : ℕ) := Σ k : Fin (n+1), Fin k.val → Fin n
abbrev Coordinates (n : ℕ) := TupleIndex n → ℂ

def sample (n : ℕ) : Forms (Vec n) →ₗ[ℂ] Coordinates n where
  toFun a j := a j.1.val (fun i => Pi.single (j.2 i) 1)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma expand {k : ℕ} (a : Vec n [⋀^Fin k]→ₗ[ℂ] ℂ) (v : Fin k → Vec n) :
    a v = ∑ r : Fin k → Fin n, (∏ i, v i (r i)) • a (fun i => Pi.single (r i) 1) := by
  let b := Pi.basisFun ℂ (Fin n)
  have h := a.toMultilinearMap.map_sum (α := fun _ => Fin n)
    (fun j i => b.repr (v j) i • b i)
  simp only [Module.Basis.sum_repr] at h
  refine h.trans (Finset.sum_congr rfl fun r _ => ?_)
  simpa [b] using a.toMultilinearMap.map_smul_univ (fun j => b.repr (v j) (r j)) (fun j => b (r j))

lemma high_zero {k : ℕ} (a : Vec n [⋀^Fin k]→ₗ[ℂ] ℂ) (h : n < k) : a = 0 := by
  ext v
  exact a.map_linearDependent v (fun hv => h.not_ge (by
    simpa [Vec] using hv.fintype_card_le_finrank))

lemma sample_inj : Function.Injective (sample n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  funext k
  by_cases h : n < k
  · exact high_zero _ h
  ext v
  rw [expand]
  apply Finset.sum_eq_zero
  intro r _
  have e : a k (fun i => Pi.single (r i) 1) = 0 :=
    congrFun ha ⟨⟨k,by omega⟩,r⟩
  rw [e,smul_zero]

def restore (n : ℕ) : Coordinates n →ₗ[ℂ] Forms (Vec n) :=
  ((sample n).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr sample_inj)).choose

lemma restore_sample (a : Forms (Vec n)) : restore n (sample n a) = a :=
  DFunLike.congr_fun ((sample n).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr sample_inj)).choose_spec a

def number (n : ℕ) := Fintype.card (TupleIndex n)
def enumerate (n : ℕ) : Coordinates n ≃ₗ[ℂ] Vec (number n) :=
  LinearEquiv.funCongrLeft ℂ ℂ (Fintype.equivFin (TupleIndex n)).symm

def encode (R : Embedding E n) (x : X) : Forms (E.Fiber x) →ₗ[ℂ] Vec (number n) :=
  (enumerate n).toLinearMap.comp ((sample n).comp (restrictForms (R.p x)))

def decode (R : Embedding E n) (x : X) : Vec (number n) →ₗ[ℂ] Forms (E.Fiber x) :=
  (restrictForms (R.i x)).comp ((restore n).comp (enumerate n).symm.toLinearMap)

lemma decode_encode (R : Embedding E n) (x : X) (a : Forms (E.Fiber x)) :
    decode R x (encode R x a) = a := by
  simp only [decode,encode,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,restore_sample]
  funext k
  ext v
  change a k (fun i => R.p x (R.i x (v i))) = _
  simp [R.left]

lemma test_piece (b : Bool) (x : C(T,X)) (a : ∀ t, Forms (E.Fiber (x t))) (ha : Test E x a) :
    Test E x (fun t => piece b (a t)) := by
  intro k v h
  simp only [piece_eq]
  split
  · exact ha k v h
  · exact continuous_const

lemma encode_cont (R : Embedding E n) (x : C(T,X)) (a : ∀ t, Forms (E.Fiber (x t)))
    (ha : Test E x a) : Continuous (fun t => encode R (x t) (a t)) := by
  apply (enumerate n).toLinearMap.continuous_of_finiteDimensional.comp
    (f := fun t => sample n (restrictForms (R.p (x t)) (a t)))
  apply continuous_pi
  intro j
  exact ha _ (fun t i => R.p (x t) (Pi.single (j.2 i) 1))
    (fun i => R.cp _ x.continuous _ continuous_const)

lemma decode_cont (R : Embedding E n) (x : C(T,X)) (u : T → Vec (number n)) (hu : Continuous u) :
    Test E x (fun t => decode R (x t) (u t)) := by
  intro k v hv
  let a := fun t => restore n ((enumerate n).symm (u t))
  let w := fun t i => R.i (x t) (v t i)
  change Continuous (fun t => a t k (w t))
  conv => arg 1; ext t; rw [expand]
  apply continuous_finsetSum
  intro r _
  simp only [smul_eq_mul]
  apply Continuous.mul
  · exact continuous_finsetProd _ (fun i _ => (continuous_apply (r i)).comp
      (R.ci _ x.continuous _ (hv i)))
  · let l : Vec (number n) →ₗ[ℂ] ℂ :=
      { toFun := fun z => restore n ((enumerate n).symm z) k (fun i => Pi.single (r i) 1)
        map_add' := by intros; simp
        map_smul' := by intros; simp }
    exact l.continuous_of_finiteDimensional.comp hu

lemma test_iff (R : Embedding E n) (x : C(T,X)) (a : ∀ t, Forms (E.Fiber (x t))) :
    Test E x a ↔ Continuous (fun t => encode R (x t) (a t)) := by
  refine ⟨encode_cont R x a, fun h => ?_⟩
  simpa only [decode_encode] using decode_cont R x _ h

structure Half (E : PlaneBundle ℂ X) (b : Bool) where
  B : PlaneBundle ℂ X
  f : ∀ x, B.Fiber x →ₗ[ℂ] Forms (E.Fiber x)
  i : ∀ x, Forms (E.Fiber x) →ₗ[ℂ] B.Fiber x
  left : ∀ x a, i x (f x a) = a
  right : ∀ x a, f x (i x a) = piece b a
  test : ∀ {T : Type u} [TopologicalSpace T] (x : C(T,X)) (a : ∀ t, B.Fiber (x t)),
    Good B x a ↔ Test E x (fun t => f (x t) (a t))

lemma half_exists (R : Embedding E n) (b : Bool) : Nonempty (Half E b) := by
  let p := fun x => (encode R x).comp ((piece b).comp (decode R x))
  have hid (x : X) (v) : p x (p x v) = p x v := by simp [p,decode_encode,piece_idem]
  let q := fun x => projOf (p x) (hid x)
  have cq : Continuous q := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    let a := fun x => decode R x (Pi.single j 1)
    exact (continuous_apply i).comp (encode_cont R (ContinuousMap.id X) _
      (test_piece b _ a (decode_cont R _ _ continuous_const)))
  obtain ⟨B,S,h⟩ := image (Y := X) ⟨q,cq⟩
  have he (x : X) (v) : S.i x (S.p x v) = p x v := (h x v).trans (projOf_eval (p x) (hid x) v)
  have hf (x : X) (a) : encode R x (decode R x (S.i x a)) = S.i x a := by
    have e : p x (S.i x a) = S.i x a := (he x _).symm.trans (congrArg _ (S.left x a))
    conv => lhs; arg -1; arg -1; rw [← e]
    simp only [p,LinearMap.comp_apply,decode_encode]
    exact e
  refine ⟨⟨B,fun x => (decode R x).comp (S.i x),fun x => (S.p x).comp (encode R x),
    ?_,?_,?_⟩⟩
  · intro x a
    simp only [LinearMap.comp_apply,hf,S.left]
  · intro x a
    simp only [LinearMap.comp_apply,he,p,decode_encode]
  · intro T _ x a
    refine ⟨fun ha => decode_cont R x _ (S.ci _ x.continuous a ha), fun ha => ?_⟩
    have c := encode_cont R x _ ha
    simp only [LinearMap.comp_apply,hf] at c
    have := S.cp _ x.continuous _ c
    simpa only [S.left] using this

variable {b : Bool}
lemma Half.fixed (H : Half E b) (x : X) (a : H.B.Fiber x) : piece b (H.f x a) = H.f x a := by
  rw [← H.right,H.left]

lemma Half.inj (H : Half E b) (x : X) : Function.Injective (H.f x) :=
  (show Function.LeftInverse (H.i x) (H.f x) from H.left x).injective

variable (U : Half E true) (W' : Half E false)

def halves (x : X) : (U.B.Fiber x × W'.B.Fiber x) ≃ₗ[ℂ] Forms (E.Fiber x) where
  toFun z := U.f x z.1 + W'.f x z.2
  map_add' := by intros; simp; abel
  map_smul' := by intros; simp [smul_add]
  invFun a := (U.i x a,W'.i x a)
  right_inv a := by simp only [U.right,W'.right,piece_sum]
  left_inv z := by
    have e : piece true (W'.f x z.2) = 0 := by
      rw [← W'.fixed,piece_disjoint]
    have d : piece false (U.f x z.1) = 0 := by
      have h := piece_sum (U.f x z.1)
      rw [U.fixed] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    exact Prod.ext ((U.inj x) (by simp [U.right,U.fixed,e])) ((W'.inj x) (by simp [W'.right,W'.fixed,d]))

lemma halves_test (x : C(T,X)) (a : ∀ t, U.B.Fiber (x t))
    (c : ∀ t, W'.B.Fiber (x t)) :
    Good U.B x a ∧ Good W'.B x c ↔ Test E x (fun t => halves U W' (x t) (a t,c t)) := by
  rw [U.test,W'.test]
  constructor
  · rintro ⟨ha,hc⟩
    intro k v hv
    exact (ha k v hv).add (hc k v hv)
  · intro h
    have hh (b : Bool) := test_piece b x _ h
    constructor
    · have e (t : T) : piece true (halves U W' (x t) (a t,c t)) = U.f (x t) (a t) := by
        rw [← U.right]
        exact congrArg (U.f (x t)) (congrArg Prod.fst ((halves U W' (x t)).symm_apply_apply _))
      simpa only [e] using hh true
    · have e (t : T) : piece false (halves U W' (x t) (a t,c t)) = W'.f (x t) (c t) := by
        rw [← W'.right]
        exact congrArg (W'.f (x t)) (congrArg Prod.snd ((halves U W' (x t)).symm_apply_apply _))
      simpa only [e] using hh false

lemma half_zero (H : Half E b) (x : X) (a : H.B.Fiber x) (k : ℕ)
    (h : decide (k % 2 = 0) ≠ b) : H.f x a k = 0 := by
  rw [← H.fixed,piece_eq,ite_eq_right h]

lemma parity (x : X) (a : U.B.Fiber x) (c : W'.B.Fiber x) (k : ℕ) :
    halves U W' x (a,-c) k = ((-1 : ℂ)^k) • halves U W' x (a,c) k := by
  change (U.f x a + W'.f x (-c)) k = _ • (U.f x a + W'.f x c) k
  rcases Nat.even_or_odd k with h|h
  · simp [h.neg_one_pow,half_zero W' x c k (by simp [Nat.even_iff.mp h])]
  · simp [h.neg_one_pow,half_zero U x a k (by simp [Nat.odd_iff.mp h])]
end IndexGeometry.TOP05.Koszul

noncomputable section
namespace IndexGeometry.TOP05.Koszul
open KoszulSpec AlternatingMap
open BundleGroup (Vec Good)
open ProductOperator (Embedding metricCore)
universe u
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {X T : Type u} [TopologicalSpace X] [TopologicalSpace T]
variable {E : PlaneBundle ℂ X} {n : ℕ}

abbrev Alt (V : Type) [AddCommGroup V] [Module ℂ V] (n : ℕ) := V [⋀^Fin n]→ₗ[ℂ] ℂ

structure Herm (V : Type) [AddCommGroup V] [Module ℂ V] where
  h : V → V → ℂ
  sym : ∀ a b, star (h a b) = h b a
  add : ∀ a b c, h (a+b) c = h a c + h b c
  mul : ∀ (s : ℂ) a b, h (s • a) b = s * h a b
  pos : ∀ a, a ≠ 0 → 0 < (h a a).re

variable (m : Herm V)
lemma Herm.zero (a : V) : m.h 0 a = 0 := by
  simpa using m.mul 0 a a

lemma Herm.zero' (a : V) : m.h a 0 = 0 := by rw [← m.sym,m.zero,star_zero]
lemma Herm.nonneg (a : V) : 0 ≤ (m.h a a).re := by
  by_cases h : a = 0
  · simp [h,m.zero]
  exact (m.pos a h).le

lemma Herm.mul' (a b : V) (s : ℂ) : m.h a (s • b) = star s * m.h a b := by
  rw [← m.sym,m.mul,star_mul',m.sym]

lemma Herm.add' (a b c : V) : m.h a (b+c) = m.h a b + m.h a c := by
  rw [← m.sym,m.add,star_add,m.sym,m.sym]

def Herm.functional (b : V) : Module.Dual ℂ V where
  toFun a := m.h a b
  map_add' _ _ := m.add _ _ _
  map_smul' _ _ := m.mul _ _ _

lemma Herm.sum {ι : Type} [Fintype ι] (a : ι → V) (b : V) :
    m.h (∑ i, a i) b = ∑ i, m.h (a i) b := map_sum (m.functional b) _ _

lemma Herm.sum' {ι : Type} [Fintype ι] (a : V) (b : ι → V) :
    m.h a (∑ i, b i) = ∑ i, m.h a (b i) := by
  rw [← m.sym,m.sum,star_sum]
  simp only [m.sym]

def scalarHerm : Herm (Alt V 0) where
  h a b := a Fin.elim0 * star (b Fin.elim0)
  sym a b := by simp [mul_comm]
  add a b c := by simp [add_mul]
  mul s a b := by simp [mul_assoc]
  pos a ha := by
    have hv : a Fin.elim0 ≠ 0 := by
      intro e
      apply ha
      ext v
      rw [Subsingleton.elim v Fin.elim0]
      exact e
    simpa [Complex.mul_conj] using Complex.normSq_pos.mpr hv

structure Resolution (V : Type) [AddCommGroup V] [Module ℂ V] where
  d : ℕ
  e : Fin d → V
  l : Fin d → Module.Dual ℂ V
  total : ∀ v, ∑ i, l i v • e i = v

variable (r : Resolution V)

lemma curry_detect (a : Alt V (n+1)) (ha : ∀ i, a.curryLeft (r.e i) = 0) : a = 0 := by
  have e (v : V) : a.curryLeft v = 0 := by
    rw [← r.total v,map_sum]
    simp [ha]
  ext v
  have h := DFunLike.congr_fun (e (v 0)) (Fin.tail v)
  rw [curryLeft_apply_apply] at h
  change a (Fin.cons (v 0) (Fin.tail v)) = _ at h
  rwa [Fin.cons_self_tail] at h

def nextHerm (h : Herm (Alt V n)) : Herm (Alt V (n+1)) where
  h a b := ((n:ℂ)+1)⁻¹ * ∑ i, h.h (a.curryLeft (r.e i)) (b.curryLeft (r.e i))
  sym a b := by simp [star_mul',star_sum,h.sym]
  add a b c := by simp [h.add,Finset.sum_add_distrib,mul_add]
  mul s a b := by simp [h.mul,← Finset.mul_sum,mul_left_comm]
  pos a ha := by
    have hp : ∃ i, a.curryLeft (r.e i) ≠ 0 := by
      by_contra! hn
      exact ha (curry_detect r a hn)
    obtain ⟨i,hi⟩ := hp
    rw [show ((n:ℂ)+1)⁻¹ = (((n:ℝ)+1)⁻¹ : ℝ) by simp,Complex.re_ofReal_mul,Complex.re_sum]
    exact mul_pos (by positivity) (Finset.sum_pos' (fun i _ => h.nonneg _)
      ⟨i,Finset.mem_univ _,h.pos _ hi⟩)

def grade : ∀ n : ℕ, Herm (Alt V n)
  | 0 => scalarHerm
  | n+1 => nextHerm r (grade n)

lemma grade_succ (a b : Alt V (n+1)) :
    ((n:ℂ)+1) * (grade r (n+1)).h a b =
      ∑ i, (grade r n).h (a.curryLeft (r.e i)) (b.curryLeft (r.e i)) := by
  exact mul_inv_cancel_left₀ (by exact_mod_cast Nat.succ_ne_zero n : (n:ℂ)+1 ≠ 0) _

def create (f : Module.Dual ℂ V) (a : Alt V n) : Alt V (n+1) :=
  alternatizeUncurryFin (f.smulRight a)

lemma cartan_succ (v : V) (f : Module.Dual ℂ V) (a : Alt V (n+1)) :
    (create f a).curryLeft v + create f (a.curryLeft v) = f v • a := by
  ext w
  simp only [create,add_apply,smul_apply,curryLeft_apply_apply,alternatizeUncurryFin_apply]
  rw [Fin.sum_univ_succ]
  simp [remove_cons,pow_succ,Finset.sum_neg_distrib,add_assoc]

lemma cartan_zero (v : V) (f : Module.Dual ℂ V) (a : Alt V 0) :
    (create f a).curryLeft v = f v • a := by
  ext w
  simp [create,curryLeft_apply_apply,alternatizeUncurryFin_apply,
    Subsingleton.elim (Fin.removeNth 0 (Matrix.vecCons v w)) w]

lemma curry_anti (a : Alt V (n+2)) (v w : V) :
    (a.curryLeft v).curryLeft w = -(a.curryLeft w).curryLeft v := by
  have h := a.curryLeft_same (v+w)
  simp only [map_add,curryLeft_add,LinearMap.add_apply,curryLeft_same,zero_add,add_zero] at h
  rw [add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

lemma grade_sum (a : Alt V (n+1)) (b : Alt V n) (v : V) (f : Module.Dual ℂ V)
    (hf : ∀ i, star (f (r.e i)) = r.l i v) :
    ∑ i, (grade r n).h (a.curryLeft (r.e i)) (f (r.e i) • b) =
    (grade r n).h (a.curryLeft v) b := by
  conv => rhs; arg -2; arg -1; rw [← r.total v]
  simp only [map_sum,map_smul,(grade r n).sum,(grade r n).mul,(grade r n).mul',hf]

lemma grade_adj (v : V) (f : Module.Dual ℂ V) (hf : ∀ i, star (f (r.e i)) = r.l i v)
    (a : Alt V (n+1)) (b : Alt V n) :
    (grade r (n+1)).h a (create f b) = (grade r n).h (a.curryLeft v) b := by
  induction n with
  | zero =>
    have h := grade_succ r a (create f b)
    simp only [cartan_zero,Nat.cast_zero,zero_add,one_mul] at h
    exact h.trans (grade_sum r a b v f hf)
  | succ n ih =>
    apply mul_left_cancel₀ (show (((n+1 : ℕ):ℂ)+1) ≠ 0 by exact_mod_cast Nat.succ_ne_zero (n+1))
    rw [grade_succ,add_mul,one_mul,Nat.cast_succ,grade_succ r (a.curryLeft v) b,
      ← grade_sum r a b v f hf,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have e := cartan_succ (r.e i) f b
    rw [← e,(grade r (n+1)).add',ih,curry_anti a (r.e i) v]
    rw [← neg_one_smul ℂ, (grade r n).mul]
    ring

def ortho (c : InnerProductSpace.Core ℂ V) [FiniteDimensional ℂ V] : Resolution V := by
  let := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := .ofCore c.toCore
  let o := stdOrthonormalBasis ℂ V
  exact ⟨_,o,fun i => innerₛₗ ℂ (o i),o.sum_repr'⟩

def degree (g : E.Metric) (x : X) := grade (ortho (metricCore E g x))

lemma degree_adj (g : E.Metric) (x : X) (v : E.Fiber x)
    (a : Alt (E.Fiber x) (n+1)) (b : Alt (E.Fiber x) n) :
    (degree g x (n+1)).h a (create (flat E g x v) b) =
      (degree g x n).h (a.curryLeft v) b := by
  apply grade_adj
  intro i
  exact (g _).symm ⟨x,rfl⟩ v _

lemma resolve (a : Alt V (n+1)) :
    ∑ i, create (r.l i) (a.curryLeft (r.e i)) = ((n:ℂ)+1) • a := by
  have e : ∑ i, (r.l i).smulRight (a.curryLeft (r.e i)) = a.curryLeft := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply]
    simpa only [map_sum,map_smul] using congrArg a.curryLeft (r.total v)
  change ∑ i, alternatizeUncurryFinLM ((r.l i).smulRight (a.curryLeft (r.e i))) = _
  rw [← map_sum,e,alternatizeUncurryFinLM_apply,alternatizeUncurryFin_curryLeft]
  rw [← Nat.cast_succ,Nat.cast_smul_eq_nsmul]

lemma riesz (c : InnerProductSpace.Core ℂ V) [FiniteDimensional ℂ V] (f : Module.Dual ℂ V) :
    ∃ w, ∀ v, c.inner w v = f v := by
  let := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := .ofCore c.toCore
  exact ⟨(InnerProductSpace.toDual ℂ V).symm f.toContinuousLinearMap,
    fun v => InnerProductSpace.toDual_symm_apply⟩

variable (R : Embedding E n)
def res (x : X) : Resolution (E.Fiber x) where
  d := n
  e i := R.p x (Pi.single i 1)
  l i := (LinearMap.proj i).comp (R.i x)
  total v := by
    have hh := congrArg (R.p x) ((Pi.basisFun ℂ (Fin n)).sum_repr (R.i x v))
    simp only [map_sum,map_smul,Pi.basisFun_repr,Pi.basisFun_apply,R.left] at hh
    exact hh

variable (g : E.Metric)

def dualVector (x : X) (i : Fin n) := (riesz (metricCore E g x) ((res R x).l i)).choose

lemma dualVector_eq (x : X) (i : Fin n) : flat E g x (dualVector R g x i) = (res R x).l i :=
  LinearMap.ext (riesz (metricCore E g x) ((res R x).l i)).choose_spec

lemma degree_formula (x : X) {k : ℕ} (a b : Alt (E.Fiber x) (k+1)) :
    ((k:ℂ)+1) * (degree g x (k+1)).h a b =
     ∑ i, (degree g x k).h (a.curryLeft (dualVector R g x i)) (b.curryLeft ((res R x).e i)) := by
  have e := congrArg ((degree g x (k+1)).h a) (resolve (res R x) b)
  rw [Herm.sum',Herm.mul'] at e
  simp only [star_add,star_natCast,star_one] at e
  refine e.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  erw [← dualVector_eq R g,degree_adj]

variable [CompactSpace X] [T2Space X]

lemma dual_good (x : C(T,X)) (i : Fin n) :
    Good E x (fun t => dualVector R g (x t) i) := by
  apply ProductOperator.good_pairings g _ x.continuous
  intro a ha
  have h := (continuous_apply i).comp (R.ci _ x.continuous a ha)
  apply (continuous_star.comp h).congr
  intro t
  change star (((res R (x t)).l i) (a t)) = _
  rw [← dualVector_eq R g]
  exact (g _).symm ⟨x t,rfl⟩ _ _

def Evaluates (x : C(T,X)) (k : ℕ) (a : ∀ t, Alt (E.Fiber (x t)) k) :=
  ∀ v : ∀ t, Fin k → E.Fiber (x t), (∀ i, Good E x (fun t => v t i)) →
    Continuous (fun t => a t (v t))

omit [CompactSpace X] [T2Space X] in
lemma eval_curry (x : C(T,X)) {k : ℕ} (a : ∀ t, Alt (E.Fiber (x t)) (k+1))
    (ha : Evaluates (E := E) x _ a) (v : ∀ t, E.Fiber (x t)) (hv : Good E x v) :
    Evaluates (E := E) x k (fun t => (a t).curryLeft (v t)) := by
  intro w hw
  apply ha (fun t => Matrix.vecCons (v t) (w t))
  intro i
  cases i using Fin.cases with
  | zero => exact hv
  | succ j => exact hw j

include R in
lemma degree_cont (x : C(T,X)) (k : ℕ) (a b : ∀ t, Alt (E.Fiber (x t)) k)
    (ha : Evaluates (E := E) x _ a) (hb : Evaluates (E := E) x _ b) :
    Continuous (fun t => (degree g (x t) k).h (a t) (b t)) := by
  induction k with
  | zero =>
    exact (ha (fun _ => Fin.elim0) (fun i => Fin.elim0 i)).mul
      (continuous_star.comp (hb (fun _ => Fin.elim0) (fun i => Fin.elim0 i)))
  | succ k ih =>
    have c : Continuous (fun t => ((k:ℂ)+1) * (degree g (x t) (k+1)).h (a t) (b t)) := by
      simp_rw [degree_formula R]
      apply continuous_finsetSum
      intro i _
      exact ih _ _ (eval_curry x a ha _ (dual_good R g x i))
        (eval_curry x b hb _ (R.cp _ x.continuous (fun _ => Pi.single i 1) continuous_const))
    have ne : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    exact ((continuous_const (y := ((k:ℂ)+1)⁻¹)).mul c).congr
      fun t => inv_mul_cancel_left₀ ne _

omit [CompactSpace X] [T2Space X] in
include R in
lemma degree_zero (x : X) (k : ℕ) (a : Alt (E.Fiber x) k) (hk : n < k) : a = 0 := by
  ext v
  have h := high_zero (a.compLinearMap (R.p x)) hk
  have e := DFunLike.congr_fun h (fun i => R.i x (v i))
  change a (fun i => R.p x (R.i x (v i))) = 0 at e
  simpa [R.left] using e

def totalHerm (x : X) : Herm (Forms (E.Fiber x)) where
  h a b := ∑ k ∈ Finset.range (n+1), (degree g x k).h (a k) (b k)
  sym a b := by simp [star_sum,Herm.sym]
  add a b c := by simp [Herm.add,Finset.sum_add_distrib]
  mul s a b := by simp [Herm.mul,Finset.mul_sum]
  pos a ha := by
    rw [Complex.re_sum]
    apply Finset.sum_pos' (fun k _ => Herm.nonneg _ _)
    by_contra! h
    apply ha
    funext k
    by_cases hk : n < k
    · exact degree_zero R x k _ hk
    by_contra ne
    exact (not_lt.mpr (h k (Finset.mem_range.mpr (by omega)))) ((degree g x k).pos _ ne)

lemma total_cont (x : C(T,X)) (a b : ∀ t, Forms (E.Fiber (x t)))
    (ha : Test E x a) (hb : Test E x b) :
    Continuous (fun t => (totalHerm R g (x t)).h (a t) (b t)) :=
  continuous_finsetSum (Finset.range (n+1)) fun k _ => degree_cont R g x k _ _ (ha k) (hb k)

omit [CompactSpace X] [T2Space X] in
lemma total_adj (x : X) (v : E.Fiber x) (a b : Forms (E.Fiber x)) :
    (totalHerm R g x).h (contract v a) b = (totalHerm R g x).h a (wedge (flat E g x v) b) := by
  let t := fun k => (degree g x k).h (a k) (wedge (flat E g x v) b k)
  change ∑ k ∈ Finset.range (n+1), (degree g x k).h ((a (k+1)).curryLeft v) (b k) =
    ∑ k ∈ Finset.range (n+1), t k
  have e (k : ℕ) : (degree g x k).h ((a (k+1)).curryLeft v) (b k) = t (k+1) :=
    (degree_adj g x v (a (k+1)) (b k)).symm
  simp only [e]
  have h₀ : t 0 = 0 := Herm.zero' _ _
  have h₁ : t (n+1) = 0 := by
    unfold t
    rw [degree_zero R x (n+1) (a _) (by omega),Herm.zero]
  have h := Finset.sum_range_succ' t (n+1)
  rw [Finset.sum_range_succ,h₁,h₀,add_zero,add_zero] at h
  exact h.symm

omit [CompactSpace X] [T2Space X] in
lemma total_vacuum (x : X) (a : Forms (E.Fiber x)) (ha : ∀ n, a (n+1) = 0) :
    (totalHerm R g x).h a a = a 0 Fin.elim0 * star (a 0 Fin.elim0) := by
  change ∑ k ∈ Finset.range (n+1), (degree g x k).h (a k) (a k) = _
  rw [Finset.sum_range_succ']
  simp only [ha,Herm.zero,Finset.sum_const_zero,zero_add]
  rfl

variable {b : Bool} (H : Half E b)

def halfMetric : H.B.Metric :=
  ProductOperator.formMetric H.B (fun x a c => (totalHerm R g x).h (H.f x c) (H.f x a))
    (fun _ _ _ => Herm.sym _ _ _)
    (by intros; rw [map_add,Herm.add])
    (by intros; rw [map_smul,Herm.mul])
    (fun x a ha => Herm.pos _ _ ((map_ne_zero_iff _ (H.inj x)).mpr ha))
    (fun x hx _ _ ha hc => total_cont R g ⟨x,hx⟩ _ _
      ((H.test ⟨x,hx⟩ _).mp hc) ((H.test ⟨x,hx⟩ _).mp ha))

variable (U : Half E true) (W : Half E false)

omit [CompactSpace X] [T2Space X] in
lemma half_orth (x : X) (a : U.B.Fiber x) (b : W.B.Fiber x) :
    (totalHerm R g x).h (U.f x a) (W.f x b) = 0 := by
  change ∑ k ∈ Finset.range (n+1), (degree g x k).h (U.f x a k) (W.f x b k) = 0
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : k % 2 = 0
  · rw [half_zero W x b k (by simp [h]),Herm.zero']
  · rw [half_zero U x a k (by simp [h]),Herm.zero]

lemma halves_pair (x : X) (a b : U.B.Fiber x × W.B.Fiber x) :
    U.B.inner (halfMetric R g U) x a.1 b.1 + W.B.inner (halfMetric R g W) x a.2 b.2 =
    (totalHerm R g x).h (halves U W x a) (halves U W x b) := by
  have e : (totalHerm R g x).h (W.f x a.2) (U.f x b.1) = 0 := by
    rw [← Herm.sym,half_orth,star_zero]
  change _ = (totalHerm R g x).h (U.f x a.1 + W.f x a.2) (U.f x b.1 + W.f x b.2)
  rw [Herm.add,Herm.add',Herm.add',half_orth,e,add_zero,zero_add]
  rfl

def exterior : Exterior E g where
  plus := U.B
  minus := W.B
  form := halves U W
  gp := halfMetric R g U
  gm := halfMetric R g W
  parity := parity U W
  evaluation := halves_test U W
  vacuum x a b h := (halves_pair R g U W x (a,b) (a,b)).trans (total_vacuum R g x _ h)
  adj x v a b := by
    dsimp only
    rw [halves_pair,halves_pair,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact total_adj R g x v _ _

theorem model_exists : Nonempty (Model E g) := by
  obtain ⟨_,⟨S⟩⟩ := ProductOperator.embedding E
  obtain ⟨A⟩ := half_exists S true
  obtain ⟨B⟩ := half_exists S false
  exact ⟨model (exterior S g A B)⟩
end IndexGeometry.TOP05.Koszul
noncomputable section
namespace IndexGeometry.TOP05.Koszul
open KoszulSpec AlternatingMap
open scoped TensorProduct
universe u
variable {V W Z : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z] {n : ℕ}

lemma prepend_zero (f : Z →ₗ[ℂ] Alt Z n)
    (h : ∀ (v : Z) (w : Fin n → Z) (i : Fin n), w i = v → f v w = 0)
    (w : Fin (n+1) → Z) (i j : Fin (n+1)) (e : w i = w j) (ne : i ≠ j) :
    f (w 0) (Fin.tail w) = 0 := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (ne rfl).elim
  · exact h _ _ _ e.symm
  · exact h _ _ _ e
  · exact (f _).map_eq_zero_of_eq _ e (fun eq => ne (congrArg Fin.succ eq))

def prepend (f : Z →ₗ[ℂ] Alt Z n)
    (h : ∀ (v : Z) (w : Fin n → Z) (i : Fin n), w i = v → f v w = 0) : Alt Z (n+1) where
  toMultilinearMap := LinearMap.uncurryLeft (M := fun _ => Z)
    { toFun := fun v => (f v).toMultilinearMap
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  map_eq_zero_of_eq' := prepend_zero f h

lemma contract_sign (a : Forms V) (v : V) :
    contract v (sign a) = - sign (contract v a) := by
  funext k
  ext w; simp [sign,contract,pow_succ,curryLeft_apply_apply]

lemma sign_sign (a : Forms V) : sign (sign a) = a := by
  funext k
  simp [sign,smul_smul,← mul_pow]

def contraction (a : Forms V) : V →ₗ[ℂ] Forms V where
  toFun v := contract v a
  map_add' := by intros; funext k; simp [contract]
  map_smul' := by intros; funext k; simp [contract]

def signMap : Module.End ℂ (Forms V) where
  toFun := sign
  map_add' := by intros; funext k; simp [sign,smul_add]
  map_smul' := by intros; funext k; simp [sign,smul_smul,mul_comm]

variable (e : (V × W) ≃ₗ[ℂ] Z)

abbrev Bilin (V W Z : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z] (n : ℕ) := Forms V →ₗ[ℂ] Forms W →ₗ[ℂ] Alt Z n

def deriv (f : Bilin V W Z n) (a : Forms V) (b : Forms W) : Z →ₗ[ℂ] Alt Z n :=
  ((f.flip b).comp ((contraction a).comp ((LinearMap.fst ℂ _ _).comp e.symm.toLinearMap))) +
  ((f (sign a)).comp ((contraction b).comp ((LinearMap.snd ℂ _ _).comp e.symm.toLinearMap)))

lemma deriv_eq (f : Bilin V W Z n) (a : Forms V) (b : Forms W) (v : Z) :
    deriv e f a b v =
      f (contract (e.symm v).1 a) b + f (sign a) (contract (e.symm v).2 b) := rfl

def Valid (f : Bilin V W Z n) := ∀ a b v (w : Fin n → Z) i, w i = v → deriv e f a b v w = 0

def initial : Bilin V W Z 0 := by
  let ev (Y : Type) [AddCommGroup Y] [Module ℂ Y] : Module.Dual ℂ (Forms Y) :=
    ⟨⟨fun a => a 0 Fin.elim0,by intros; rfl⟩,by intros; rfl⟩
  let c : ℂ →ₗ[ℂ] Alt Z 0 := ⟨⟨constOfIsEmpty ℂ Z (Fin 0),by intros; rfl⟩,by intros; rfl⟩
  exact (ev V).smulRight (c.comp (ev W))

def descend (f : Bilin V W Z n) (h : Valid e f) : Bilin V W Z (n+1) where
  toFun a := {
    toFun b := prepend (deriv e f a b) (h a b)
    map_add' := by
      intro b c
      ext v
      change deriv e f a (b+c) (v 0) (Fin.tail v) = deriv e f a b (v 0) (Fin.tail v) +
        deriv e f a c (v 0) (Fin.tail v)
      have ht (w : W) : contract w (b+c) = contract w b + contract w c := by
        funext k; simp [contract]
      simp [deriv_eq,ht]; abel
    map_smul' := by
      intro t b
      ext v
      change deriv e f a (t • b) (v 0) (Fin.tail v) = t • deriv e f a b (v 0) (Fin.tail v)
      have ht (w : W) : contract w (t • b) = t • contract w b := by funext k; simp [contract]
      simp [deriv_eq,ht,mul_add] }
  map_add' := by
    intro a c
    ext b v
    change deriv e f (a+c) b (v 0) (Fin.tail v) = deriv e f a b (v 0) (Fin.tail v) +
      deriv e f c b (v 0) (Fin.tail v)
    have ht (w : V) : contract w (a+c) = contract w a + contract w c := by funext k; simp [contract]
    have hs : sign (a+c) = sign a + sign c := map_add signMap _ _
    simp [deriv_eq,ht,hs]; abel
  map_smul' := by
    intro t a
    ext b v
    change deriv e f (t • a) b (v 0) (Fin.tail v) = t • deriv e f a b (v 0) (Fin.tail v)
    have ht (w : V) : contract w (t • a) = t • contract w a := by funext k; simp [contract]
    have hs : sign (t • a) = t • sign a := map_smul signMap _ _
    simp [deriv_eq,ht,hs,mul_add]

lemma descend_eval (f : Bilin V W Z n) (h : Valid e f) (a b) (w : Fin (n+1) → Z) :
    descend e f h a b w = deriv e f a b (w 0) (Fin.tail w) := rfl

lemma valid_next (f : Bilin V W Z n) (h : Valid e f) : Valid e (descend e f h) := by
  intro a b v w i hw
  have z (w : Fin (n+1) → Z) (he : w 0 = v) : deriv e (descend e f h) a b v w = 0 := by
    simp only [deriv_eq,add_apply,descend_eval,he,contract_sq,contract_sign,
      _root_.map_zero,map_neg,LinearMap.zero_apply,LinearMap.neg_apply,neg_apply,zero_apply]
    abel
  by_cases hi : i = 0
  · exact z w (hi ▸ hw)
  have q := z (w ∘ Equiv.swap 0 i) (by simp [hw])
  rw [map_swap _ _ (Ne.symm hi),neg_eq_zero] at q
  exact q

def products : ∀ k : ℕ, {f : Bilin V W Z k // Valid e f}
  | 0 => ⟨initial,fun _ _ _ _ i => Fin.elim0 i⟩
  | k+1 => ⟨descend e (products k).val (products k).property,
      valid_next e _ _⟩

def prodForm (a : Forms V) (b : Forms W) : Forms Z := fun n => (products e n).val a b

lemma prod_zero (a : Forms V) (b : Forms W) (w : Fin 0 → Z) :
    prodForm e a b 0 w = a 0 Fin.elim0 * b 0 Fin.elim0 := rfl

lemma prod_contract (a : Forms V) (b : Forms W) (v : Z) :
    contract v (prodForm e a b) =
      prodForm e (contract (e.symm v).1 a) b + prodForm e (sign a) (contract (e.symm v).2 b) := by
  funext k
  ext w
  change deriv e (products e k).val a b v (Fin.tail (Matrix.vecCons v w)) = _
  rw [show Fin.tail (Matrix.vecCons v w) = w by rfl]
  rfl

def prodLin : Forms V →ₗ[ℂ] Forms W →ₗ[ℂ] Forms Z where
  toFun a := {
    toFun b := prodForm e a b
    map_add' := by intros; funext k; simp [prodForm]
    map_smul' := by intros; funext k; simp [prodForm] }
  map_add' := by intros; ext b k w; simp [prodForm]
  map_smul' := by intros; ext b k w; simp [prodForm]

lemma prod_sign (a : Forms V) (b : Forms W) :
    sign (prodForm e a b) = prodForm e (sign a) (sign b) := by
  funext k
  induction k generalizing a b with
  | zero =>
    ext w
    simp [sign,prod_zero]
  | succ k ih =>
    ext w
    have hh (a : Forms V) (b : Forms W) :
        prodForm e a b (k+1) w = contract (w 0) (prodForm e a b) k (Fin.tail w) := by
      change _ = prodForm e a b (k+1) (Fin.cons (w 0) (Fin.tail w))
      rw [Fin.cons_self_tail]
    have hn (a : Forms V) (b : Forms W) : prodForm e (-a) b = -prodForm e a b :=
      map_neg ((prodLin e).flip b) a
    have hm (a : Forms V) (b : Forms W) : prodForm e a (-b) = -prodForm e a b :=
      map_neg (prodLin e a) b
    have hs (a : Forms V) (b : Forms W) :
        prodForm e (sign a) (sign b) k = ((-1:ℂ)^k) • prodForm e a b k := (ih a b).symm
    change ((-1:ℂ)^(k+1)) • prodForm e a b (k+1) w = _
    simp only [hh,prod_contract,contract_sign,hn,hm,Pi.add_apply,Pi.neg_apply,hs,
      add_apply,neg_apply,smul_apply,pow_succ]
    simp [mul_add]

lemma wedge_sign (l : Module.Dual ℂ V) (a : Forms V) :
    sign (wedge l a) = -wedge l (sign a) := by
  funext n
  cases n with
  | zero => simp [sign,wedge]
  | succ n =>
    ext v
    simp [sign,wedge,alternatizeUncurryFin_apply,pow_succ,Finset.mul_sum,← Finset.sum_neg_distrib]
    congr 1
    funext i
    ring

lemma wedge_add (l : Module.Dual ℂ V) (a b : Forms V) :
    wedge l (a+b) = wedge l a + wedge l b := by
  funext k
  cases k with
  | zero => simp [wedge]
  | succ k => ext; simp [wedge,alternatizeUncurryFin_apply,Finset.sum_add_distrib]

lemma prod_create (a : Forms V) (b : Forms W)
    (f : Module.Dual ℂ V) (g : Module.Dual ℂ W) (l : Module.Dual ℂ Z)
    (hl : ∀ z, l z = f (e.symm z).1 + g (e.symm z).2) :
    wedge l (prodForm e a b) = prodForm e (wedge f a) b + prodForm e (sign a) (wedge g b) := by
  have hc {Y : Type} [AddCommGroup Y] [Module ℂ Y] (u : Y) (j : Module.Dual ℂ Y) (c : Forms Y) :
      contract u (wedge j c) = j u • c - wedge j (contract u c) :=
    eq_sub_of_add_eq (cartan u j c)
  have hs (a c : Forms V) (b : Forms W) : prodForm e (a-c) b = prodForm e a b - prodForm e c b :=
    map_sub ((prodLin e).flip b) _
      _
  have ht (a : Forms V) (b d : Forms W) : prodForm e a (b-d) = prodForm e a b - prodForm e a d :=
    map_sub (prodLin e a) _ _
  have hu (t : ℂ) (a : Forms V) (b : Forms W) : prodForm e (t • a) b = t • prodForm e a b :=
    map_smul ((prodLin e).flip b) t a
  have hw (t : ℂ) (a : Forms V) (b : Forms W) : prodForm e a (t • b) = t • prodForm e a b :=
    map_smul (prodLin e a) t b
  have hn (a : Forms V) (b : Forms W) : prodForm e (-a) b = -prodForm e a b :=
    map_neg ((prodLin e).flip b) a
  have hadd (z : Z) (a c : Forms Z) : contract z (a+c) = contract z a + contract z c := by
    funext k; simp [contract]
  funext k
  induction k generalizing a b with
  | zero => ext w; simp [prod_zero,wedge]
  | succ k ih =>
    ext w
    have he (u : Forms Z) : u (k+1) w = contract (w 0) u k (Fin.tail w) := by
      change _ = u (k+1) (Fin.cons (w 0) (Fin.tail w))
      rw [Fin.cons_self_tail]
    rw [he,he,hadd,hc,prod_contract,prod_contract,prod_contract,wedge_add,hl,add_smul,
      hc,hc,hs,ht,hu,hw,wedge_sign,contract_sign,sign_sign,hn,hn]
    simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply,ih,sign_sign]
    abel

lemma prod_symbol (a : Forms V) (b : Forms W) (z : Z)
    (f : Module.Dual ℂ V) (g : Module.Dual ℂ W) (l : Module.Dual ℂ Z)
    (hl : ∀ z, l z = f (e.symm z).1 + g (e.symm z).2) :
    symbol z l (prodForm e a b) =
      prodForm e (symbol (e.symm z).1 f a) b + prodForm e (sign a) (symbol (e.symm z).2 g b) := by
  rw [symbol,prod_contract,prod_create e _ _ f g l hl,add_add_add_comm]
  congr 1
  · exact (map_add ((prodLin e).flip b) _ _).symm
  · exact (map_add (prodLin e (sign a)) _ _).symm

def prodTensor : Forms V ⊗[ℂ] Forms W →ₗ[ℂ] Forms Z := TensorProduct.lift (prodLin e)

lemma wedge_smul (l : Module.Dual ℂ V) (t : ℂ) (a : Forms V) :
    wedge l (t • a) = t • wedge l a := by
  funext k
  cases k with
  | zero => simp [wedge]
  | succ k =>
    ext
    simp [wedge,alternatizeUncurryFin_apply,Finset.mul_sum]
    congr 1; funext; ring

lemma wedge_zero (l : Module.Dual ℂ V) : wedge l 0 = 0 := by
  simpa using wedge_smul l 0 0

lemma range_wedge (l : Module.Dual ℂ Z) (a : Forms Z) (ha : a ∈ LinearMap.range (prodTensor e)) :
    wedge l a ∈ LinearMap.range (prodTensor e) := by
  obtain ⟨z,rfl⟩ := ha
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,wedge_add]
    exact Submodule.add_mem _ hx hy
  | tmul a b =>
    let f := l.comp (e.toLinearMap.comp (LinearMap.inl ℂ _ _))
    let g := l.comp (e.toLinearMap.comp (LinearMap.inr ℂ _ _))
    have h (z : Z) : l z = f (e.symm z).1 + g (e.symm z).2 := by
      change _ = l (e ((e.symm z).1,0)) + l (e (0,(e.symm z).2))
      rw [← map_add,← map_add]
      simp
    change wedge l (prodForm e a b) ∈ _
    rw [prod_create e a b f g l h]
    exact ⟨(wedge f a) ⊗ₜ[ℂ] b + (sign a) ⊗ₜ[ℂ] (wedge g b), map_add _ _ _⟩

def monoForm (n : ℕ) : Alt V n →ₗ[ℂ] Forms V := LinearMap.single _ (fun i => Alt V i) n

lemma mono_eq (a : Alt V n) : monoForm n a n = a := by simp [monoForm]
lemma mono_ne (a : Alt V n) (k : ℕ) (h : k ≠ n) : monoForm n a k = 0 := by
  simp [monoForm,h]

lemma wedge_mono (l : Module.Dual ℂ V) (a : Alt V n) :
    wedge l (monoForm n a) = monoForm (n+1) (create l a) := by
  funext k
  cases k with
  | zero => rw [wedge,mono_ne _ _ (by omega)]
  | succ k =>
    by_cases h : k = n
    · subst k; rw [wedge,mono_eq,mono_eq]; rfl
    · rw [wedge,mono_ne a k h,mono_ne _ _ (by omega)]
      ext; simp [alternatizeUncurryFin_apply]

def vac (V : Type) [AddCommGroup V] [Module ℂ V] (c : ℂ) : Forms V :=
  monoForm 0 (constOfIsEmpty ℂ V (Fin 0) c)

lemma vac_contract (c : ℂ) (v : V) : contract v (vac V c) = 0 := by
  funext k
  rw [contract,vac,mono_ne _ _ (by omega)]
  simp

lemma prod_vac (c : ℂ) : prodForm e (vac V c) (vac W 1) = vac Z c := by
  funext k
  ext v
  cases k with
  | zero =>
    rw [prod_zero,vac,vac,vac,mono_eq,mono_eq,mono_eq]
    exact mul_one c
  | succ k =>
    have h := prod_contract e (vac V c) (vac W 1) (v 0)
    rw [vac_contract,vac_contract] at h
    change _ = (prodLin e).flip (vac W 1) 0 + prodLin e (sign (vac V c)) 0 at h
    rw [_root_.map_zero,_root_.map_zero,zero_add] at h
    have hh := DFunLike.congr_fun (congrFun h k) (Fin.tail v)
    change prodForm e _ _ _ (Fin.cons (v 0) (Fin.tail v)) = 0 at hh
    rw [Fin.cons_self_tail] at hh
    rw [hh,vac,mono_ne _ _ (by omega)]
    rfl

lemma range_mono (r : Resolution Z) (k : ℕ) (a : Alt Z k) :
    monoForm k a ∈ LinearMap.range (prodTensor e) := by
  induction k with
  | zero =>
    have h : monoForm 0 a = vac Z (a Fin.elim0) := by
      unfold vac
      congr 1
      ext v
      rw [Subsingleton.elim v Fin.elim0]
      rfl
    rw [h]
    exact ⟨(vac V (a Fin.elim0)) ⊗ₜ[ℂ] vac W 1,prod_vac e _⟩
  | succ k ih =>
    have ne : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h := Submodule.sum_mem (LinearMap.range (prodTensor e)) (t := Finset.univ)
      (fun i _ => range_wedge e (r.l i) _ (ih (a.curryLeft (r.e i))))
    simp only [wedge_mono,← map_sum,resolve,map_smul] at h
    simpa only [inv_smul_smul₀ ne] using Submodule.smul_mem _ ((k:ℂ)+1)⁻¹ h

open Module
lemma high [FiniteDimensional ℂ V] (k : ℕ) (a : Alt V k) (hk : finrank ℂ V < k) : a = 0 := by
  ext v
  exact a.map_linearDependent v (fun h => hk.not_ge (by simpa using h.fintype_card_le_finrank))

lemma all_mono [FiniteDimensional ℂ V] (a : Forms V) :
    ∑ i : Fin (finrank ℂ V + 1), monoForm i.val (a i.val) = a := by
  funext k
  rw [Finset.sum_apply]
  by_cases h : k < finrank ℂ V + 1
  · rw [Finset.sum_eq_single (⟨k,h⟩ : Fin (finrank ℂ V + 1))]
    · exact mono_eq _
    · intro i _ ne
      exact mono_ne _ _ (fun e => ne (Fin.ext e.symm))
    · simp
  · rw [high k (a k) (by omega)]
    exact Finset.sum_eq_zero (fun i _ => mono_ne _ _ (by omega))

def truncateForms [FiniteDimensional ℂ V] :
    Forms V ≃ₗ[ℂ] (∀ i : Fin (finrank ℂ V + 1), Alt V i.val) where
  toFun a i := a i.val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  invFun a := ∑ i : Fin (finrank ℂ V + 1), monoForm i.val (a i)
  left_inv := all_mono
  right_inv a := by
    funext k
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single k]
    · exact mono_eq _
    · intro i _ ne
      exact mono_ne _ _ (fun e => ne (Fin.ext e.symm))
    · simp

lemma dimForms [FiniteDimensional ℂ V] : finrank ℂ (Forms V) = 2 ^ finrank ℂ V := by
  have eq (i : ℕ) : Alt V i ≃ₗ[ℂ] Module.Dual ℂ (⋀[ℂ]^i V) := exteriorPower.alternatingMapLinearEquiv
  have inst (i : ℕ) : FiniteDimensional ℂ (Alt V i) :=
    Module.Finite.of_injective (eq i).toLinearMap (eq i).injective
  rw [truncateForms.finrank_eq,Module.finrank_pi_fintype]
  simp_rw [fun i => (eq i).finrank_eq,Subspace.dual_finrank_eq,exteriorPower.finrank_eq]
  rw [Fin.sum_univ_eq_sum_range,Nat.sum_range_choose]

lemma prod_onto [FiniteDimensional ℂ Z] (r : Resolution Z) :
    Function.Surjective (prodTensor e) := by
  intro a
  change a ∈ LinearMap.range (prodTensor e)
  rw [← all_mono a]
  exact Submodule.sum_mem _ (fun i _ => range_mono e r _ _)
end IndexGeometry.TOP05.Koszul
noncomputable section
namespace IndexGeometry.TOP05.Koszul
open KoszulSpec Module
open scoped TensorProduct
universe u
variable {X : Type u} [TopologicalSpace X]
  {E F : PlaneBundle ℂ X} {g : E.Metric} {k : F.Metric} {l : (E.sum F).Metric}
  (A : Exterior E g) (B : Exterior F k) (C : Exterior (E.sum F) l)

def pos (x : X) := (A.form x).toLinearMap.comp (LinearMap.inl ℂ _ _)
def neg (x : X) := (A.form x).toLinearMap.comp (LinearMap.inr ℂ _ _)

lemma pos_sign (x : X) (a : A.plus.Fiber x) : sign (pos A x a) = pos A x a := by
  funext n
  exact (A.parity x a 0 n).symm.trans (by rw [neg_zero]; rfl)

lemma neg_sign (x : X) (a : A.minus.Fiber x) : sign (neg A x a) = -neg A x a := by
  have h : sign (neg A x a) = A.form x (0,-a) := funext fun n => (A.parity x 0 a n).symm
  rw [h,show ((0 : A.plus.Fiber x),-a) = -((0 : A.plus.Fiber x),a) by simp,map_neg]
  rfl

def splitMap (x : X) := (C.form x).symm.toLinearMap.comp (prodTensor (join E F x))
abbrev RawPlus (x : X) := (A.plus.Fiber x ⊗[ℂ] B.plus.Fiber x) × (A.minus.Fiber x ⊗[ℂ] B.minus.Fiber x)
abbrev RawMinus (x : X) := (A.minus.Fiber x ⊗[ℂ] B.plus.Fiber x) × (A.plus.Fiber x ⊗[ℂ] B.minus.Fiber x)

def sumEven (x : X) : RawPlus A B x →ₗ[ℂ] Forms ((E.sum F).Fiber x) :=
  (prodTensor (join E F x)).comp
    ((TensorProduct.map (pos A x) (pos B x)).coprod (TensorProduct.map (neg A x) (neg B x)))

def sumOdd (x : X) : RawMinus A B x →ₗ[ℂ] Forms ((E.sum F).Fiber x) :=
  (prodTensor (join E F x)).comp
    ((TensorProduct.map (neg A x) (pos B x)).coprod (TensorProduct.map (pos A x) (neg B x)))

def rawEven (x : X) := (LinearMap.fst ℂ _ _).comp ((C.form x).symm.toLinearMap.comp (sumEven A B x))
def rawOdd (x : X) := (LinearMap.snd ℂ _ _).comp ((C.form x).symm.toLinearMap.comp (sumOdd A B x))

lemma tensor_sign {V W Z P Q : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
    (e : (V × W) ≃ₗ[ℂ] Z) (f : P →ₗ[ℂ] Forms V) (j : Q →ₗ[ℂ] Forms W)
    (s t : ℂ) (hf : ∀ a, sign (f a) = s • f a) (hj : ∀ b, sign (j b) = t • j b)
    (u : P ⊗[ℂ] Q) :
    sign (prodTensor e (TensorProduct.map f j u)) = (s*t) • prodTensor e (TensorProduct.map f j u) := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add,map_add,smul_add,← ha,← hb]
    exact map_add signMap _ _
  | tmul a b =>
    rw [TensorProduct.map_tmul]
    change sign (prodForm e _ _) = _ • prodForm e _ _
    rw [prod_sign,hf,hj]
    change prodLin e _ _ = _ • prodLin e _ _
    rw [map_smul,map_smul,LinearMap.smul_apply,smul_smul,mul_comm]

lemma even_eq (x : X) (v : RawPlus A B x) :
    pos C x (rawEven A B C x v) = sumEven A B x v := by
  have he : sign (sumEven A B x v) = sumEven A B x v := by
    have a := tensor_sign (join E F x) (pos A x) (pos B x) 1 1
      (by simp [pos_sign]) (by simp [pos_sign]) v.1
    have b := tensor_sign (join E F x) (neg A x) (neg B x) (-1) (-1)
      (by simp [neg_sign]) (by simp [neg_sign]) v.2
    simp only [mul_one,neg_mul_neg,one_smul] at a b
    simp only [sumEven,LinearMap.comp_apply,LinearMap.coprod_apply,map_add]
    exact (map_add signMap _ _).trans (congrArg₂ (· + ·) a b)
  let z := (C.form x).symm (sumEven A B x v)
  have e : (z.1,-z.2) = z := by
    apply (C.form x).injective
    have hh : C.form x (z.1,-z.2) = sign (C.form x z) := funext (C.parity _ _ _)
    rw [hh]
    simpa only [z,LinearEquiv.apply_symm_apply] using he
  have hz : z.2 = 0 := fixed_neg _ (congrArg Prod.snd e.symm)
  exact (congrArg (C.form x) (show (z.1,0) = z from Prod.ext rfl hz.symm)).trans
    ((C.form x).apply_symm_apply _)

lemma odd_eq (x : X) (v : RawMinus A B x) :
    neg C x (rawOdd A B C x v) = sumOdd A B x v := by
  have he : sign (sumOdd A B x v) = -sumOdd A B x v := by
    have a := tensor_sign (join E F x) (neg A x) (pos B x) (-1) 1
      (by simp [neg_sign]) (by simp [pos_sign]) v.1
    have b := tensor_sign (join E F x) (pos A x) (neg B x) 1 (-1)
      (by simp [pos_sign]) (by simp [neg_sign]) v.2
    simp only [mul_one,one_mul,neg_one_smul] at a b
    simp only [sumOdd,LinearMap.comp_apply,LinearMap.coprod_apply,map_add,neg_add]
    exact (map_add signMap _ _).trans (congrArg₂ (· + ·) a b)
  let z := (C.form x).symm (sumOdd A B x v)
  have e : (z.1,-z.2) = -z := by
    apply (C.form x).injective
    have hh : C.form x (z.1,-z.2) = sign (C.form x z) := funext (C.parity _ _ _)
    rw [hh,map_neg]
    simpa only [z,LinearEquiv.apply_symm_apply] using he
  have hz : z.1 = 0 := fixed_neg _ (congrArg Prod.fst e)
  exact (congrArg (C.form x) (show (0,z.2) = z from Prod.ext hz.symm rfl)).trans
    ((C.form x).apply_symm_apply _)

lemma decomp (x : X) (z : A.plus.Fiber x × A.minus.Fiber x) :
    pos A x z.1 + neg A x z.2 = A.form x z := by
  change A.form x (z.1,0) + A.form x (0,z.2) = _
  rw [← map_add]
  simp

def rawPair (x : X) := (rawEven A B C x).prodMap (rawOdd A B C x)

lemma rawOnto (x : X) : Function.Surjective (rawPair A B C x) := by
  intro z
  change z ∈ LinearMap.range (rawPair A B C x)
  obtain ⟨t,ht⟩ := prod_onto (join E F x) (ortho (ProductOperator.metricCore (E.sum F) l x))
    (C.form x z)
  rw [← (C.form x).symm_apply_apply z,← ht]
  clear ht
  induction t using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add,map_add]
    exact Submodule.add_mem _ ha hb
  | tmul a b =>
    obtain ⟨u,rfl⟩ := (A.form x).surjective a
    obtain ⟨v,rfl⟩ := (B.form x).surjective b
    let p : RawPlus A B x := (u.1 ⊗ₜ[ℂ] v.1,u.2 ⊗ₜ[ℂ] v.2)
    let q : RawMinus A B x := (u.2 ⊗ₜ[ℂ] v.1,u.1 ⊗ₜ[ℂ] v.2)
    refine ⟨(p,q),?_⟩
    apply (C.form x).injective
    rw [LinearEquiv.apply_symm_apply,← decomp C,← decomp A,← decomp B]
    change pos C x (rawEven A B C x p) + neg C x (rawOdd A B C x q) = _
    rw [even_eq,odd_eq]
    simp only [sumEven,sumOdd,LinearMap.comp_apply,LinearMap.coprod_apply,p,q,
      TensorProduct.map_tmul,TensorProduct.add_tmul,TensorProduct.tmul_add,map_add]
    abel

lemma parity_dim (x : X) :
    finrank ℂ (A.plus.Fiber x) + finrank ℂ (A.minus.Fiber x) = 2 ^ finrank ℂ (E.Fiber x) := by
  rw [← finrank_prod,(A.form x).finrank_eq,dimForms]

lemma rawBij (x : X) : Function.Bijective (rawPair A B C x) := by
  have hd :
      finrank ℂ (RawPlus A B x × RawMinus A B x) =
      finrank ℂ (C.plus.Fiber x × C.minus.Fiber x) := by
    simp only [RawPlus,RawMinus,finrank_prod,Module.finrank_tensorProduct]
    rw [parity_dim C,← (join E F x).finrank_eq,finrank_prod,pow_add,
      ← parity_dim A,← parity_dim B]
    ring
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr (rawOnto A B C x),
    rawOnto A B C x⟩

def evenIso (x : X) := LinearEquiv.ofBijective (rawEven A B C x) (by
  constructor
  · intro a b h
    exact congrArg Prod.fst ((rawBij A B C x).1
      (show rawPair A B C x (a,0) = rawPair A B C x (b,0) from Prod.ext h rfl))
  · intro a
    obtain ⟨v,h⟩ := (rawBij A B C x).2 (a,0)
    exact ⟨v.1,congrArg Prod.fst h⟩)

def oddIso (x : X) := LinearEquiv.ofBijective (rawOdd A B C x) (by
  constructor
  · intro a b h
    exact congrArg Prod.snd ((rawBij A B C x).1
      (show rawPair A B C x (0,a) = rawPair A B C x (0,b) from Prod.ext rfl h))
  · intro a
    obtain ⟨v,h⟩ := (rawBij A B C x).2 (0,a)
    exact ⟨v.2,congrArg Prod.snd h⟩)

open BundleGroup (Good)
open RelativeKSpec Thom
open ProductSpec (box coord)
open ProductOperator (box_test pureBox)
variable {T : Type u} [TopologicalSpace T]

lemma pos_good (x : C(T,X)) (a : ∀ t, A.plus.Fiber (x t)) (ha : Good A.plus x a) :
    Test E x (fun t => pos A (x t) (a t)) :=
  (A.evaluation x a (fun _ => 0)).mp ⟨ha,zeroContinuous _ x⟩

lemma neg_good (x : C(T,X)) (a : ∀ t, A.minus.Fiber (x t)) (ha : Good A.minus x a) :
    Test E x (fun t => neg A (x t) (a t)) :=
  (A.evaluation x (fun _ => 0) a).mp ⟨zeroContinuous _ x,ha⟩

lemma contract_test (x : C(T,X)) (a : ∀ t, Forms (E.Fiber (x t))) (ha : Test E x a)
    (v : ∀ t, E.Fiber (x t)) (hv : Good E x v) :
    Test E x (fun t => contract (v t) (a t)) :=
  fun n => eval_curry x (fun t => a t (n+1)) (ha _) v hv

lemma prod_test (x : C(T,X)) (a : ∀ t, Forms (E.Fiber (x t))) (b : ∀ t, Forms (F.Fiber (x t)))
    (ha : Test E x a) (hb : Test F x b) :
    Test (E.sum F) x (fun t => prodForm (join E F (x t)) (a t) (b t)) := by
  intro n
  induction n generalizing a b with
  | zero =>
    intro v hv
    simp only [prod_zero]
    exact (ha 0 (fun _ => Fin.elim0) (fun i => Fin.elim0 i)).mul
      (hb 0 (fun _ => Fin.elim0) (fun i => Fin.elim0 i))
  | succ n ih =>
    intro v hv
    have h := (BundleGroup.parts E F _ x.continuous _).mp (hv 0)
    have hs : Test E x (fun t => sign (a t)) := by
      intro k w hw
      exact (continuous_const (y := (-1:ℂ)^k)).mul (ha k w hw)
    have ht : ∀ i, Good (E.sum F) x (fun t => Fin.tail (v t) i) := fun i => hv i.succ
    have hh (t : T) (c : Forms ((E.sum F).Fiber (x t))) :
        c (n+1) (v t) = contract (v t 0) c n (Fin.tail (v t)) := by
      change _ = c (n+1) (Fin.cons (v t 0) (Fin.tail (v t)))
      rw [Fin.cons_self_tail]
    simp only [hh,prod_contract,Pi.add_apply,add_apply]
    exact (ih _ _ (contract_test x a ha _ h.1) hb _ ht).add
      (ih _ _ hs (contract_test x b hb _ h.2) _ ht)

def move (D : PlaneBundle ℂ X) {x y : X} (h : x = y) : D.Fiber y ≃ₗ[ℂ] D.Fiber x :=
  h ▸ LinearEquiv.refl ℂ _

lemma move_good (D : PlaneBundle ℂ X) (x y : T → X) (h : ∀ t, x t = y t)
    (a : ∀ t, D.Fiber (y t)) (ha : Good D y a) :
    Good D x (fun t => move D (h t) (a t)) := by
  have e := funext h
  subst y
  exact ha

abbrev leftBase : C(ProductDisk E g F k,X) := (base E g).comp
  ⟨fun p => p.val.1,continuous_fst.comp continuous_subtype_val⟩

def unpack (D H : PlaneBundle ℂ X) (p : ProductDisk E g F k) :
    (box (D.pullback (base E g)) (H.pullback (base F k))).Fiber p.val ≃ₗ[ℂ]
    D.Fiber (base E g p.val.1) ⊗[ℂ] H.Fiber (base E g p.val.1) :=
  (coord _ _ p.val).symm.trans
    (TensorProduct.congr (LinearEquiv.refl ℂ _) (move H p.property))

lemma unpack_pure (D H : PlaneBundle ℂ X) (p : ProductDisk E g F k)
    (a : D.Fiber (base E g p.val.1)) (b : H.Fiber (base F k p.val.2)) :
    unpack D H p (pureBox (D.pullback (base E g)) (H.pullback (base F k)) p.val a b) =
      a ⊗ₜ[ℂ] move H p.property b := by
  unfold unpack pureBox
  erw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,TensorProduct.congr_tmul]
  rfl

variable [CompactSpace X] [T2Space X]
lemma box_eval {D H : PlaneBundle ℂ X} (p : C(T,ProductDisk E g F k))
    (f : ∀ t, (D.Fiber (base E g (p t).val.1) ⊗[ℂ] H.Fiber (base E g (p t).val.1)) →ₗ[ℂ] ℂ)
    (hf : ∀ a b, Good D (fun t => base E g (p t).val.1) a →
      Good H (fun t => base E g (p t).val.1) b →
      Continuous (fun t => f t (a t ⊗ₜ[ℂ] b t)))
    (w : ∀ t, (box (D.pullback (base E g)) (H.pullback (base F k))).Fiber (p t).val)
    (hw : Good (box (D.pullback (base E g)) (H.pullback (base F k))) (fun t => (p t).val) w) :
    Continuous (fun t => f t (unpack D H (p t) (w t))) := by
  have := disk_compact E g
  have := disk_compact F k
  have := disk_haus E g
  have := disk_haus F k
  let z := (leftBase (g := g) (k := k)).comp p
  let q := continuous_subtype_val.comp p.continuous
  let L := fun t => (LinearMap.pi (fun _ : Fin 1 => f t)).comp (unpack D H (p t)).toLinearMap
  have h := box_test (E := D.pullback (base E g)) (G := H.pullback (base F k))
    (H := PlaneBundle.trivial ℂ X 1) q z.continuous L
  have aux : Good (PlaneBundle.trivial ℂ X 1) z (fun t => L t (w t)) := by
    apply h _ w hw
    intro a b ha hb
    have ca := (Transport.pull_cont D (base E g) _ q.fst _).mp ha
    have cb := (Transport.pull_cont H (base F k) _ q.snd _).mp hb
    have cc := hf _ _ ca (move_good H _ _ (fun t => (p t).property) b cb)
    apply (BundleGroup.trivialGood 1 z z.continuous _).mpr
    exact continuous_pi fun i : Fin 1 => cc.congr fun t => congrArg (f t) (unpack_pure D H (p t) (a t) (b t)).symm
  exact (continuous_apply 0).comp ((BundleGroup.trivialGood 1 z z.continuous _).mp aux)

lemma channel {D H : PlaneBundle ℂ X} (p : C(T,ProductDisk E g F k))
    (f : ∀ x, D.Fiber x →ₗ[ℂ] Forms (E.Fiber x))
    (j : ∀ x, H.Fiber x →ₗ[ℂ] Forms (F.Fiber x))
    (hf : ∀ (x : C(T,X)) a, Good D x a → Test E x (fun t => f (x t) (a t)))
    (hj : ∀ (x : C(T,X)) a, Good H x a → Test F x (fun t => j (x t) (a t)))
    (w : ∀ t, (box (D.pullback (base E g)) (H.pullback (base F k))).Fiber (p t).val)
    (hw : Good (box (D.pullback (base E g)) (H.pullback (base F k))) (fun t => (p t).val) w) :
    Test (E.sum F) (leftBase.comp p) (fun t =>
      let x := leftBase (p t)
      prodTensor (join E F x) (TensorProduct.map (f x) (j x) (unpack D H (p t) (w t)))) := by
  intro n v hv
  let x := leftBase.comp p
  let ev : ∀ t, Forms ((E.sum F).Fiber (x t)) →ₗ[ℂ] ℂ := fun t =>
    ⟨⟨fun a => a n (v t),by intros; rfl⟩,by intros; rfl⟩
  let m := fun t => (ev t).comp ((prodTensor (join E F (x t))).comp
    (TensorProduct.map (f (x t)) (j (x t))))
  exact box_eval p m (fun a b ha hb =>
    prod_test x _ _ (hf x a ha) (hj x b hb) n v hv) w hw

def pairEven (p : ProductDisk E g F k) :
    (ProductSpec.even (P A) (N A) (P B) (N B)).V p.val ≃ₗ[ℂ] C.plus.Fiber (leftBase p) :=
  ((unpack A.plus B.plus p).prodCongr (unpack A.minus B.minus p)).trans (evenIso A B C _)

def pairOdd (p : ProductDisk E g F k) :
    (ProductSpec.odd (P A) (N A) (P B) (N B)).V p.val ≃ₗ[ℂ] C.minus.Fiber (leftBase p) :=
  ((unpack A.minus B.plus p).prodCongr (unpack A.plus B.minus p)).trans (oddIso A B C _)

lemma pairEven_cont : Along (ProductSpec.even (P A) (N A) (P B) (N B))
    (single (P C)) intoDisks intoSum (fun p => pairEven A B C p) := by
  intro T _ p v hv
  let x := leftBase.comp p
  let z := fun t => pairEven A B C (p t) (v t)
  have h₁ := channel p (pos A) (pos B) (pos_good A) (pos_good B) (fun t => (v t).1) hv.1
  have h₂ := channel p (neg A) (neg B) (neg_good A) (neg_good B) (fun t => (v t).2) hv.2
  have h : Test (E.sum F) x (fun t => pos C (x t) (z t)) := by
    intro n w hw
    apply ((h₁ n w hw).add (h₂ n w hw)).congr
    intro t
    have e := even_eq A B C (x t)
      (unpack A.plus B.plus (p t) (v t).1,unpack A.minus B.minus (p t) (v t).2)
    simp only [sumEven,LinearMap.comp_apply,LinearMap.coprod_apply,map_add] at e
    exact DFunLike.congr_fun (congrFun e.symm n) (w t)
  have c := ((C.evaluation x z (fun _ => 0)).mpr h).1
  exact (Transport.pull_cont C.plus (base _ l) _ (intoSum.comp p).continuous z).mpr c

lemma pairOdd_cont : Along (ProductSpec.odd (P A) (N A) (P B) (N B))
    (single (N C)) intoDisks intoSum (fun p => pairOdd A B C p) := by
  intro T _ p v hv
  let x := leftBase.comp p
  let z := fun t => pairOdd A B C (p t) (v t)
  have h₁ := channel p (neg A) (pos B) (neg_good A) (pos_good B) (fun t => (v t).1) hv.1
  have h₂ := channel p (pos A) (neg B) (pos_good A) (neg_good B) (fun t => (v t).2) hv.2
  have h : Test (E.sum F) x (fun t => neg C (x t) (z t)) := by
    intro n w hw
    apply ((h₁ n w hw).add (h₂ n w hw)).congr
    intro t
    have e := odd_eq A B C (x t)
      (unpack A.minus B.plus (p t) (v t).1,unpack A.plus B.minus (p t) (v t).2)
    simp only [sumOdd,LinearMap.comp_apply,LinearMap.coprod_apply,map_add] at e
    exact DFunLike.congr_fun (congrFun e.symm n) (w t)
  have c := ((C.evaluation x (fun _ => 0) z).mpr h).2
  exact (Transport.pull_cont C.minus (base _ l) _ (intoSum.comp p).continuous z).mpr c

lemma back_along {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    {D : Family Y} {H : PlaneBundle ℂ Z} {p : C(X,Y)} {q : C(X,Z)}
    (h : Presented D) (f : ∀ x, D.V (p x) ≃ₗ[ℂ] H.Fiber (q x))
    (c : Along D (single H) p q (fun x => f x)) :
    Along (single H) D q p (fun x => (f x).symm) := by
  obtain ⟨G,⟨i⟩⟩ := Gluing.represent h
  let j := ProductOperator.pullId i p
  let m := ProductOperator.pullLink H q
  let e := fun x : (Set.univ : Set X) => (j.e x.val).trans (f x.val)
  have ce : Along (single (G.pullback p)) (single (H.pullback q)) (inc Set.univ)
      (inc Set.univ) (fun x => e x) := by
    intro T _ a v hv
    let b := (inc Set.univ).comp a
    exact m.back b _ (c b _ (j.cont b v hv))
  intro T _ a v hv
  let b : C(T,↥(Set.univ : Set X)) := ⟨fun t => ⟨a t,trivial⟩,a.continuous.subtype_mk _⟩
  have hb := ProductOperator.inverse_along (E := G.pullback p) (F := H.pullback q) e ce
    b _ (m.back a v hv)
  have hd := j.cont a _ hb
  change D.test (p.comp a) (fun t =>
    j.e (a t) ((j.e (a t)).symm ((f (a t)).symm (v t)))) at hd
  simp only [LinearEquiv.apply_symm_apply] at hd
  exact hd

lemma product_haus : T2Space (ProductDisk E g F k) := by
  have := disk_haus E g
  have := disk_haus F k
  infer_instance

def evenLink : Identification (ProductSpec.even (P A) (N A) (P B) (N B))
    (single (P C)) intoDisks intoSum := by
  have := product_compact E g F k
  have := product_haus (g := g) (k := k)
  exact ⟨pairEven A B C,pairEven_cont A B C,back_along (H := P C)
    (.sum (.atom _) (.atom _)) _ (pairEven_cont A B C)⟩

def oddLink : Identification (ProductSpec.odd (P A) (N A) (P B) (N B))
    (single (N C)) intoDisks intoSum := by
  have := product_compact E g F k
  have := product_haus (g := g) (k := k)
  exact ⟨pairOdd A B C,pairOdd_cont A B C,back_along (H := N C)
    (.sum (.atom _) (.atom _)) _ (pairOdd_cont A B C)⟩

variable (g k l)
def factor (p : ProductDisk E g F k) : ℝ :=
  Real.sqrt (1 / max 1 (normSq (E.sum F) l (combined E g F k p)))

omit [CompactSpace X] [T2Space X] in
lemma factor_pos (p : ProductDisk E g F k) : 0 < factor g k l p := by unfold factor; positivity

omit [CompactSpace X] [T2Space X] in
lemma factor_cont : Continuous (factor g k l) := by
  have c := (norm_cont (E.sum F) l).comp (combined_cont (g := g) (k := k))
  exact (continuous_const.div (continuous_const.max c) (fun p => by
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))).sqrt

lemma good_smul {D : PlaneBundle ℂ X} (x : C(T,X)) (a : ∀ t, D.Fiber (x t))
    (ha : Good D x a) (s : T → ℂ) (hs : Continuous s) : Good D x (fun t => s t • a t) := by
  obtain ⟨_,⟨R⟩⟩ := ProductOperator.embedding D
  apply (ProductOperator.good_iff R x.continuous _).mpr
  simp only [map_smul]
  exact hs.smul (R.ci _ x.continuous a ha)

def scaled {Y : Type u} [TopologicalSpace Y] {D : Family T} {H : PlaneBundle ℂ X}
    {p : C(Y,T)} {q : C(Y,X)} (i : Identification D (single H) p q)
    (r : Y → ℝ) (c : Continuous r) (hr : ∀ y, 0 < r y) :
    Identification D (single H) p q where
  e y := (i.e y).trans (LinearEquiv.smulOfNeZero ℂ _ (r y : ℂ) (by exact_mod_cast (hr y).ne'))
  cont := by
    intro S _ b v hv
    exact good_smul (D := H) (q.comp b) _ (i.cont b v hv) _
      (Complex.continuous_ofReal.comp (c.comp b.continuous))
  back := by
    intro S _ b v hv
    apply i.back b (fun t => (r (b t) : ℂ)⁻¹ • v t)
    exact good_smul (D := H) (q.comp b) v hv _
      ((Complex.continuous_ofReal.comp (c.comp b.continuous)).inv₀ (fun t => by
        change (r (b t) : ℂ) ≠ 0
        exact_mod_cast (hr _).ne'))

def scaledOdd : Identification (ProductSpec.odd (P A) (N A) (P B) (N B))
    (single (N C)) intoDisks intoSum := by
  have := disk_compact (E.sum F) l
  have := disk_haus (E.sum F) l
  exact scaled (oddLink A B C) _ (factor_cont g k l) (factor_pos g k l)

omit [CompactSpace X] [T2Space X] in
lemma factor_boundary (hl : orthogonal E g F k l) (p : ProductDisk E g F k)
    (hp : p ∈ faces E g F k) :
    factor g k l p = Real.sqrt (maximum g k (combined E g F k p) /
      normSq (E.sum F) l (combined E g F k p)) := by
  have h : maximum g k (combined E g F k p) = 1 := by
    rw [maximum,split_combined]
    exact (face_max p).mp hp
  have nn {D : PlaneBundle ℂ X} (m : D.Metric) (a : D.Total) : 0 ≤ normSq D m a := by
    by_cases e : D.vector a = 0
    · rw [(norm_zero m _).mpr e]
    exact (norm_pos m a e).le
  have hh : 1 ≤ normSq (E.sum F) l (combined E g F k p) := by
    rw [combined_norm hl]
    apply le_trans ((face_max p).mp hp).ge
    exact max_le (le_add_of_nonneg_right (nn _ _)) (le_add_of_nonneg_left (nn _ _))
  rw [h,factor,max_eq_right hh]

end IndexGeometry.TOP05.Koszul
noncomputable section
namespace IndexGeometry.TOP05.Koszul
open KoszulSpec Thom RelativeKSpec
open scoped TensorProduct
universe u
variable {X : Type u} [TopologicalSpace X]
  {E F : PlaneBundle ℂ X} {g : E.Metric} {k : F.Metric} {l : (E.sum F).Metric}
  (A : Exterior E g) (B : Exterior F k) (C : Exterior (E.sum F) l)

def cl (g : E.Metric) (x : X) (v : E.Fiber x) := symbolLinear v (flat E g x v)

lemma cl_scale (x : X) (v : E.Fiber x) (r : ℝ) (a : Forms (E.Fiber x)) :
    cl g x ((r:ℂ) • v) a = (r:ℂ) • cl g x v a := by
  have h : flat E g x ((r:ℂ) • v) = (r:ℂ) • flat E g x v := by
    ext w
    have e : star (flat E g x w ((r:ℂ) • v)) = flat E g x ((r:ℂ) • v) w :=
      (g _).symm ⟨x,rfl⟩ w _
    rw [← e,map_smul,smul_eq_mul,star_mul']
    have he : star (flat E g x w v) = flat E g x v w := (g _).symm ⟨x,rfl⟩ _ _
    simp [he]
  change symbol _ _ a = _ • symbol _ _ a
  rw [h]
  simpa using (mix_symbol v v (flat E g x v) (flat E g x v) a (r:ℂ) 0).symm

lemma cl_prod (hl : orthogonal E g F k l) (x : X) (v : E.Fiber x) (w : F.Fiber x)
    (a : Forms (E.Fiber x)) (b : Forms (F.Fiber x)) :
    cl l x (join E F x (v,w)) (prodForm (join E F x) a b) =
      prodForm (join E F x) (cl g x v a) b + prodForm (join E F x) (sign a) (cl k x w b) := by
  have h (z : (E.sum F).Fiber x) : flat (E.sum F) l x (join E F x (v,w)) z =
      flat E g x v ((join E F x).symm z).1 + flat F k x w ((join E F x).symm z).2 := by
    obtain ⟨u,rfl⟩ := (join E F x).surjective z
    rw [LinearEquiv.symm_apply_apply]
    exact hl x u (v,w)
  have q := prod_symbol _ a b (join E F x (v,w)) _ _ _ h
  rw [LinearEquiv.symm_apply_apply] at q
  exact q

variable (x : X)
  (d : A.plus.Fiber x →ₗ[ℂ] A.minus.Fiber x) (j : A.minus.Fiber x →ₗ[ℂ] A.plus.Fiber x)
  (m : B.plus.Fiber x →ₗ[ℂ] B.minus.Fiber x) (q : B.minus.Fiber x →ₗ[ℂ] B.plus.Fiber x)

def rawUp : RawPlus A B x →ₗ[ℂ] RawMinus A B x :=
  ProductOperator.blockMap (TensorProduct.map d LinearMap.id) (TensorProduct.map LinearMap.id q)
    (TensorProduct.map LinearMap.id m) (TensorProduct.map j LinearMap.id)

lemma rawIntertwine (hl : orthogonal E g F k l) (v : E.Fiber x) (w : F.Fiber x)
    (hd : ∀ a, neg A x (d a) = cl g x v (pos A x a))
    (hj : ∀ b, pos A x (j b) = cl g x v (neg A x b))
    (hm : ∀ a, neg B x (m a) = cl k x w (pos B x a))
    (hq : ∀ b, pos B x (q b) = cl k x w (neg B x b))
    (u : RawPlus A B x) :
    sumOdd A B x (rawUp A B x d j m q u) =
      cl l x (join E F x (v,w)) (sumEven A B x u) := by
  let L := (sumOdd A B x).comp (rawUp A B x d j m q)
  let R := (cl l x (join E F x (v,w))).comp (sumEven A B x)
  have a (t : A.plus.Fiber x ⊗[ℂ] B.plus.Fiber x) : L (t,0) = R (t,0) := by
    induction t using TensorProduct.inductionOn with
    | add t s ht hs =>
      rw [show (t+s,(0 : A.minus.Fiber x ⊗[ℂ] B.minus.Fiber x)) = (t,0)+(s,0) by simp,
        map_add,map_add,ht,hs]
    | tmul a b =>
      simp only [L,R,LinearMap.comp_apply,sumOdd,sumEven,LinearMap.coprod_apply,rawUp,
        ProductOperator.blockMap,LinearMap.coe_mk,AddHom.coe_mk,TensorProduct.map_tmul,
        _root_.map_zero,LinearMap.id_apply,sub_zero,add_zero,map_add]
      change prodForm (join E F x) (neg A x (d a)) (pos B x b) +
        prodForm (join E F x) (pos A x a) (neg B x (m b)) =
        cl l x (join E F x (v,w)) (prodForm (join E F x) (pos A x a) (pos B x b))
      rw [cl_prod hl,hd,hm,pos_sign]
  have b (t : A.minus.Fiber x ⊗[ℂ] B.minus.Fiber x) : L (0,t) = R (0,t) := by
    induction t using TensorProduct.inductionOn with
    | add t s ht hs =>
      rw [show ((0 : A.plus.Fiber x ⊗[ℂ] B.plus.Fiber x),t+s) = (0,t)+(0,s) by simp,
        map_add,map_add,ht,hs]
    | tmul a b =>
      simp only [L,R,LinearMap.comp_apply,sumOdd,sumEven,LinearMap.coprod_apply,rawUp,
        ProductOperator.blockMap,LinearMap.coe_mk,AddHom.coe_mk,TensorProduct.map_tmul,
        _root_.map_zero,LinearMap.id_apply,zero_sub,zero_add,map_add,map_neg]
      change -prodForm (join E F x) (neg A x a) (pos B x (q b)) +
        prodForm (join E F x) (pos A x (j a)) (neg B x b) =
        cl l x (join E F x (v,w)) (prodForm (join E F x) (neg A x a) (neg B x b))
      rw [cl_prod hl,hj,hq,neg_sign,add_comm]
      exact congrArg (_ + ·) (map_neg ((prodLin (join E F x)).flip _) _).symm
  change L u = R u
  have h : (u.1,(0 : A.minus.Fiber x ⊗[ℂ] B.minus.Fiber x)) + (0,u.2) = u := by simp
  exact (congrArg L h.symm).trans (by rw [map_add,a,b,← map_add,h])

lemma scaledIntertwine (hl : orthogonal E g F k l) (v : E.Fiber x) (w : F.Fiber x)
    (hd : ∀ a, neg A x (d a) = cl g x v (pos A x a))
    (hj : ∀ b, pos A x (j b) = cl g x v (neg A x b))
    (hm : ∀ a, neg B x (m a) = cl k x w (pos B x a))
    (hq : ∀ b, pos B x (q b) = cl k x w (neg B x b))
    (r : ℝ) (s : C.plus.Fiber x →ₗ[ℂ] C.minus.Fiber x)
    (hs : ∀ a, neg C x (s a) = cl l x ((r : ℂ) • join E F x (v,w)) (pos C x a))
    (u : RawPlus A B x) :
    (r : ℂ) • rawOdd A B C x (rawUp A B x d j m q u) = s (rawEven A B C x u) := by
  have hi : Function.Injective (neg C x) :=
    fun _ _ h => congrArg Prod.snd ((C.form x).injective h)
  apply hi
  rw [map_smul,odd_eq,hs,cl_scale,even_eq,rawIntertwine A B x d j m q hl v w hd hj hm hq]

variable (M : Model E g) (N' : Model F k) (S : Model (E.sum F) l)
lemma model_up (p : Disk E g) (a : M.L.plus.Fiber (base E g p)) :
    neg M.L (base E g p) (M.D.up.linear p a) =
      cl g (base E g p) (E.vector p.val) (pos M.L (base E g p) a) := by
  have h := M.formula p (a,0)
  have e : operator M.D p (a,0) = (0,M.D.up.linear p a) :=
    Prod.ext (_root_.map_zero (M.D.down.linear p)) rfl
  rw [e] at h
  exact h

lemma model_down (p : Disk E g) (a : M.L.minus.Fiber (base E g p)) :
    pos M.L (base E g p) (M.D.down.linear p a) =
      cl g (base E g p) (E.vector p.val) (neg M.L (base E g p) a) := by
  have h := M.formula p (0,a)
  have e : operator M.D p (0,a) = (M.D.down.linear p a,0) :=
    Prod.ext rfl (_root_.map_zero (M.D.up.linear p))
  rw [e] at h
  exact h


def jointPoint (x : X) (v : E.Fiber x) (w : F.Fiber x)
    (hv : sq E g x v ≤ 1) (hw : sq F k x w ≤ 1) : ProductDisk E g F k :=
  ⟨(⟨E.point x v,hv⟩,⟨F.point x w,hw⟩),rfl⟩

open ProductSpec (coord box)
lemma unpack_joint (D H : PlaneBundle ℂ X) (v : E.Fiber x) (w : F.Fiber x)
    (hv : sq E g x v ≤ 1) (hw : sq F k x w ≤ 1)
    (a : (box (D.pullback (base E g)) (H.pullback (base F k))).Fiber
      (jointPoint x v w hv hw).val) :
    unpack D H (jointPoint x v w hv hw) a =
      (coord (D.pullback (base E g)) (H.pullback (base F k)) (jointPoint x v w hv hw).val).symm a := by
  let t : D.Fiber x ⊗[ℂ] H.Fiber x :=
    (coord (D.pullback (base E g)) (H.pullback (base F k)) (jointPoint x v w hv hw).val).symm a
  exact DFunLike.congr_fun (TensorProduct.congr_refl_refl (R := ℂ)) t

set_option maxHeartbeats 1000000 in
lemma product_point (hl : orthogonal E g F k l) (p : ProductDisk E g F k)
    (hp : p ∈ faces E g F k)
    (a : (ProductSpec.even (P M.L) (N M.L) (P N'.L) (N N'.L)).V p.val) :
    (factor g k l p : ℂ) • pairOdd M.L N'.L S.L p (ProductSpec.up M.D N'.D p.val a) =
      S.D.up.linear (sumDisk g k l p) (pairEven M.L N'.L S.L p a) := by
  rw [factor_boundary g k l hl p hp]
  obtain ⟨⟨⟨⟨m,⟨⟨x,hx⟩,v⟩⟩,hv⟩,⟨⟨n,⟨⟨y,hy⟩,w⟩⟩,hw⟩⟩,he⟩ := p
  subst m
  subst n
  change x = y at he
  subst y
  let p := jointPoint (g := g) (k := k) x v w hv hw
  let r := Real.sqrt (maximum g k (combined E g F k p) / normSq (E.sum F) l (combined E g F k p))
  change (r : ℂ) • pairOdd M.L N'.L S.L p (ProductSpec.up M.D N'.D p.val a) =
      S.D.up.linear (sumDisk g k l p) (pairEven M.L N'.L S.L p a)
  let u : RawPlus M.L N'.L x := ((coord (P M.L) (P N'.L) p.val).symm a.1,
    (coord (N M.L) (N N'.L) p.val).symm a.2)
  have key := scaledIntertwine M.L N'.L S.L x
    (M.D.up.linear p.val.1) (M.D.down.linear p.val.1)
    (N'.D.up.linear p.val.2) (N'.D.down.linear p.val.2) hl v w
    (model_up M p.val.1) (model_down M p.val.1) (model_up N' p.val.2) (model_down N' p.val.2)
    r (S.D.up.linear (sumDisk g k l p)) (model_up S (sumDisk g k l p)) u
  let b := ProductSpec.up M.D N'.D p.val a
  change (r : ℂ) • rawOdd M.L N'.L S.L x
    (unpack M.L.minus N'.L.plus p b.1, unpack M.L.plus N'.L.minus p b.2) =
    S.D.up.linear (sumDisk g k l p) (rawEven M.L N'.L S.L x
      (unpack M.L.plus N'.L.plus p a.1,unpack M.L.minus N'.L.minus p a.2))
  erw [unpack_joint x _ _ v w hv hw,unpack_joint x _ _ v w hv hw,
    unpack_joint x _ _ v w hv hw,unpack_joint x _ _ v w hv hw]
  unfold b ProductSpec.up
  erw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  exact key

variable [CompactSpace X] [T2Space X]

theorem product (hl : orthogonal E g F k l) : multiplicative M N' S := by
  apply product_of_identifications M N' S (evenLink M.L N'.L S.L) (scaledOdd g k l M.L N'.L S.L)
  intro p a
  exact product_point M N' S hl p.val p.property a

theorem bundle : bundleType.{u} := by
  intro X _ _ _ E g
  refine ⟨disk_compact E g,disk_haus E g,boundary_closed E g,model_exists g,
    fun _ A B => independent A B,?_⟩
  intro F k
  exact ⟨product_compact E g F k,⟨_,sum_metric g F k⟩,fun _ hl A B C => product A B C hl⟩

end IndexGeometry.TOP05.Koszul
