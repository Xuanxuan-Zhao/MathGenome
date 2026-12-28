import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAttachTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SQuadraticTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SModelRadialLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollarCompare


noncomputable section
namespace JointTopology.Surgery.ModelRadialLift
open HandleData SurgeryData QuadraticData Quadratic Set Filter Topology
open scoped ContDiff
universe u
variable {d k q : ℕ} {L M E : Closed.{u} d} {a : Framing L k q}
  {b : ℝ} {C : Cobordism L M} {G : Gluing a b C}
  {t : Time} {p p' : Rim k q} {v v' : ℝ} {w w' : C.W.X}

lemma center (G : Gluing a b C) (t : Time) (p : Rim k q) :
    ∃ z : block k q b, z.val = recover (dirs p,t.val,b) ∧
      G.inside z = G.outside (G.collar (p,⟨0,le_rfl,G.small.1⟩),t) := by
  let y : Side k q G.width := (p,t,⟨0,neg_lt_zero.mpr G.small.1,G.small.1⟩)
  obtain ⟨z,hz,he⟩ := G.minus y le_rfl
  exact ⟨z,by simpa [y] using he,hz.trans (G.plus y le_rfl)⟩

lemma AtRadius.bounds (h : AtRadius G t p v w) : 0 < v ∧ v < b + G.width := by
  have := G.small
  rcases h with ⟨hv,hb,_⟩ | ⟨⟨h₁,h₂⟩,_⟩ <;> constructor <;> linarith

lemma AtRadius.inner (h : AtRadius G t p v w) (hv : v ≤ b) :
    ∃ z : block k q b, z.val = recover (dirs p,t.val,v) ∧ G.inside z = w := by
  rcases h with ⟨_,_,hh⟩ | ⟨h,e⟩
  · exact hh
  have ev : v = b := by linarith [h.1]
  subst v
  obtain ⟨z,hz,eq⟩ := center G t p
  refine ⟨z,hz,eq.trans (Eq.trans ?_ e)⟩
  congr 4
  exact Subtype.ext (sub_self _).symm

lemma AtRadius.outer (h : AtRadius G t p v w) (hv : b ≤ v) :
    ∃ s : Ico (0:ℝ) G.width, s.val = v-b ∧ G.outside (G.collar (p,s),t) = w := by
  rcases h with ⟨_,hb,z,hz,rfl⟩ | ⟨h,e⟩
  · obtain rfl := hv.antisymm hb
    obtain ⟨y,hy,eq⟩ := center G t p
    exact ⟨⟨0,le_rfl,G.small.1⟩,(sub_self _).symm,
      eq.symm.trans (congrArg G.inside (Subtype.ext (hy.trans hz.symm)))⟩
  exact ⟨_,rfl,e⟩

lemma AtRadius.unique (h : AtRadius G t p v w) (h' : AtRadius G t p v w') : w = w' := by
  rcases le_total v b with hv|hv
  · obtain ⟨z,hz,rfl⟩ := h.inner hv
    obtain ⟨y,hy,rfl⟩ := h'.inner hv
    exact congrArg _ (Subtype.ext (hz.trans hy.symm))
  obtain ⟨z,hz,rfl⟩ := h.outer hv
  obtain ⟨y,hy,rfl⟩ := h'.outer hv
  rw [show z = y from Subtype.ext (hz.trans hy.symm)]

lemma innerMeet {z : block k q b} {y : complement a × Time}
    (h : G.inside z = G.outside y) : r z.val = b ∧ y.1 ∈ range G.collar := by
  obtain ⟨u',hu,_⟩ := (G.meet _ _).mp h
  obtain ⟨z',hz',e⟩ := center G y.2 u'
  rw [show z' = z from Subtype.ext (hz'.trans hu.symm),h] at e
  refine ⟨?_,_,congrArg Prod.fst (G.outerEmb.injective e).symm⟩
  rw [hu]
  exact congrArg (fun s => s.2.2) (coords_recover u' _ _ (G.small.1.trans G.small.2))

lemma AtRadius.read (h : AtRadius G t p v w) {z : block k q b} (e : G.inside z = w) :
    coords z.val = (dirs p,t.val,v) := by
  have hv : v ≤ b := by
    by_contra! ht
    obtain ⟨s,hs,he⟩ := h.outer ht.le
    obtain ⟨u',hu,_⟩ := (G.meet _ _).mp (e.trans he.symm)
    obtain ⟨z',hz',eq⟩ := center G t u'
    rw [show z' = z from Subtype.ext (hz'.trans hu.symm),e,← he] at eq
    have h0 := G.product.1.injective (congrArg Prod.fst (G.outerEmb.injective eq))
    have : s.val = 0 := congrArg (fun x => x.2.val) h0
    linarith
  obtain ⟨y,hy,ey⟩ := h.inner hv
  rw [G.innerEmb.injective (e.trans ey.symm),hy]
  exact coords_recover p _ _ h.bounds.1

lemma AtRadius.injective (h : AtRadius G t p v w) (h' : AtRadius G t p' v' w) :
    p = p' ∧ v = v' := by
  by_cases hi : w ∈ range G.inside
  · obtain ⟨z,ez⟩ := hi
    have eq := (h.read ez).symm.trans (h'.read ez)
    simp only [dirs,Prod.mk.injEq,Subtype.val_inj,true_and] at eq
    exact ⟨Prod.ext eq.1.1 eq.1.2,eq.2⟩
  have aux : ∀ {u : Rim k q} {r : ℝ}, AtRadius G t u r w → b ≤ r := by
    intro u r hr
    by_contra! e
    obtain ⟨z,_,hz⟩ := hr.inner e.le
    exact hi ⟨z,hz⟩
  obtain ⟨s,hs,e⟩ := h.outer (aux h)
  obtain ⟨s',hs',e'⟩ := h'.outer (aux h')
  have eq := G.product.1.injective (congrArg Prod.fst (G.outerEmb.injective (e.trans e'.symm)))
  have : s.val = s'.val := congrArg (fun x => x.2.val) eq
  exact ⟨congrArg Prod.fst eq,by linarith⟩

structure Marked (G : Gluing a b C) (i : E.X → C.W.X) (t : Time) : Prop where
  collared : Nonempty (Collar E.smooth C.W i)
  level : range i = {w | G.height w = t.val}
  sign : t = lowTime ∨ t = highTime

variable {i : E.X → C.W.X}

lemma levelRange (G : Gluing a b C) (i : E.X → C.W.X) (t : Time)
    (hc : ∀ x, G.height (i x) = t.val)
    (hi : ∀ z : block k q b, f z.val = t.val → G.inside z ∈ range i)
    (ho : ∀ y, G.outside (y,t) ∈ range i) :
    range i = {w | G.height w = t.val} := by
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    exact hc x
  intro h
  obtain ⟨z,rfl⟩ := G.quotient.surjective w
  cases z with
  | inl z => exact hi z ((G.onBlock z).symm.trans h)
  | inr y =>
    have eq : y.2 = t := Subtype.ext ((G.onCylinder y).symm.trans h)
    exact (congrArg (fun s => G.outside (y.1,s) ∈ range i) eq).mpr (ho _)

lemma incomingMarked (G : Gluing a b C) : Marked G C.incoming.map lowTime := by
  refine ⟨⟨G.ends.left⟩,levelRange G _ _ ?_ ?_ (fun y => ⟨_,(G.left y).symm⟩),Or.inl rfl⟩
  · intro x
    rw [← G.ends.left.base x,G.incoming]
    exact add_zero _
  intro z hz
  have hz' : z.val ∈ range (@bottom k q b) := by
    rw [bottom_range (G.small.1.trans G.small.2)]
    exact ⟨z.property,hz⟩
  obtain ⟨p,hp⟩ := hz'
  obtain ⟨y,hy,ey⟩ := G.low p
  exact ⟨_,ey.symm.trans (congrArg _ (Subtype.ext (hy.trans hp)))⟩

lemma outgoingMarked (G : Gluing a b C) : Marked G C.outgoing.map highTime := by
  refine ⟨⟨G.ends.right⟩,levelRange G _ _ ?_ ?_ (fun y => ⟨_,(G.right y).symm⟩),Or.inr rfl⟩
  · intro x
    rw [← G.ends.right.base x,G.outgoing]
    exact sub_zero _
  intro z hz
  have hz' : z.val ∈ range (fun p : Wall q k => (bottom b p).swap) := by
    rw [top_range (G.small.1.trans G.small.2)]
    exact ⟨z.property,hz⟩
  obtain ⟨p,hp⟩ := hz'
  obtain ⟨y,hy,ey⟩ := G.high p
  exact ⟨_,ey.symm.trans (congrArg _ (Subtype.ext (hy.trans hp)))⟩

lemma Marked.inj (D : Marked G i t) : Function.Injective i := by
  obtain ⟨j⟩ := D.collared
  intro x y e
  rw [← j.base x,← j.base y] at e
  exact congrArg Prod.fst (j.product.1.injective e)

lemma Marked.point (D : Marked G i t) (p : Rim k q) (hv : 0 < v) (hu : v < b + G.width) :
    ∃ x, AtRadius G t p v (i x) := by
  rcases le_total v b with h|h
  · let z := recover (dirs p,t.val,v)
    have eq : coords z = (dirs p,t.val,v) := coords_recover _ _ _ hv
    have hf : f z = t.val := congrArg (fun x => x.2.1) eq
    have hr : r z = v := congrArg (fun x => x.2.2) eq
    let y : block k q b := ⟨z,hf.symm ▸ t.property,hr.le.trans h⟩
    have hy : G.inside y ∈ range i := D.level.symm ▸ (show G.height (G.inside y) = t.val from
      (G.onBlock y).trans hf)
    obtain ⟨x,hx⟩ := hy
    exact ⟨x,Or.inl ⟨hv,h,y,rfl,hx.symm⟩⟩
  have hs : v-b ∈ Ico 0 G.width := ⟨sub_nonneg.mpr h,by linarith⟩
  let y := (G.collar (p,⟨v-b,hs⟩),t)
  have hy : G.outside y ∈ range i := by rw [D.level]; exact G.onCylinder y
  obtain ⟨x,hx⟩ := hy
  exact ⟨x,Or.inr ⟨hs,hx.symm⟩⟩
end JointTopology.Surgery.ModelRadialLift
end


open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace JointTopology.Surgery.ModelRadialLift

def avg (g a : ℝ → ℝ) (x : ℝ) := ∫ t in Ioc (0:ℝ) 1, g (x*t) * a t

lemma avg_deriv {g a : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (ha : Continuous a) (x : ℝ) :
    HasDerivAt (avg g a) (avg (deriv g) (fun t => t * a t) x) x := by
  let F (y t : ℝ) := g (y*t) * a t
  let D (y t : ℝ) := deriv g (y*t) * (t * a t)
  have cg := hg.continuous
  have cd := (contDiff_infty_iff_deriv.mp hg).2.continuous
  have cf (y) : Continuous (F y) := by unfold F; fun_prop
  have cD (y) : Continuous (D y) := by unfold D; fun_prop
  let S := Icc (x-1) (x+1)
  have hs : S ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := x-1) (b := x+1) |>.prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
      (f := fun z => D z.1 z.2) (by unfold D; fun_prop)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (0:ℝ) 1)) (F := F) (F' := D) (bound := fun _ => B) hs
    (.of_forall fun y => (cf y).aestronglyMeasurable)
    ((cf x).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (cD x).aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
    exact hB (y,t) ⟨hy,Ioc_subset_Icc_self ht⟩
  · refine .of_forall fun t y _ => ?_
    unfold F D
    rw [← mul_assoc]
    exact (((hg.differentiable (by simp) _).hasDerivAt.comp y
      ((hasDerivAt_id' y).mul_const t)).mul_const (a t)) |>.congr_deriv (by simp)

lemma avg_smooth {g a : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (ha : Continuous a) :
    ContDiff ℝ ∞ (avg g a) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing g a with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (avg_deriv hg ha x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (avg_deriv hg ha x).differentiableAt,by simp,?_⟩
    rw [show deriv (avg g a) = _ from funext fun x => (avg_deriv hg ha x).deriv]
    exact ih (contDiff_infty_iff_deriv.mp hg).2 (continuous_id.mul ha)

lemma factor {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) (h0 : m 0 = 0) :
    ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ a 0 = deriv m 0 ∧ ∀ x, x * a x = m x := by
  have hd := (contDiff_infty_iff_deriv.mp hm).2
  refine ⟨avg (deriv m) (fun _ => 1),avg_smooth hd continuous_const,?_,?_⟩
  · simp [avg]
  intro x
  have h (t : ℝ) : HasDerivAt (fun u => m (x*u)) (deriv m (x*t)*x) t := by
    simpa [Function.comp_def] using (hm.differentiable (by simp) (x*t)).hasDerivAt.comp t
      ((hasDerivAt_id' t).const_mul x)
  have hc := hd.continuous
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun t _ => h t)
    ((by fun_prop : Continuous (fun t => deriv m (x*t)*x)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_mul_const,
    mul_zero,mul_one,h0,sub_zero,mul_comm] at he
  simpa [avg] using he

structure Family (R B : ℝ) where
  m : unitInterval → ℝ → ℝ
  zero : ∀ s, m s 0 = 0
  start : ∀ v ∈ Icc (0:ℝ) B, m 0 v = v
  bounds : ∀ s v, 0 < v → v < B → 0 < m s v ∧ m s v < B
  fixed : ∀ s v, R ≤ v → v ≤ B → m s v = v
  localScale : ∀ (s : unitInterval) v, 0 ≤ v → v < B →
    ∃ A : ℝ × ℝ → ℝ, (∃ U, IsOpen U ∧ (s.val,v) ∈ U ∧ ContDiffOn ℝ ∞ A U) ∧ 0 < A (s.val,v) ∧
    ∀ᶠ z : unitInterval × ℝ in 𝓝 (s,v), z.2 ∈ Icc (0:ℝ) B →
      m z.1 z.2 = z.2 * A (z.1.val,z.2)

variable {R B : ℝ}

set_option maxHeartbeats 800000 in
lemma makeFamilies (hR : 0 < R) (hB : R < B) {m : ℝ → ℝ}
    (hm : ContDiff ℝ ∞ m) (h0 : m 0 = 0) (hp : ∀ v ≥ 0, 0 < deriv m v)
    (hf : ∀ v ≥ R, m v = v) :
    ∃ F J : Family R B, (∀ v, F.m 1 v = m v) ∧
      (∀ s v, v ∈ Icc 0 B → J.m s (F.m s v) = v) ∧
      (∀ s v, v ∈ Icc 0 B → F.m s (J.m s v) = v) := by
  let f (z : ℝ × ℝ) := (1-z.1)*z.2 + z.1*m z.2
  have cf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  let g (s : unitInterval) (v : ℝ) := f (s.val,v)
  have g0 (s) : g s 0 = 0 := by simp [g,f,h0]
  have gs (v) : g 0 v = v := by simp [g,f]
  have gf (s) (v) (h : R ≤ v) : g s v = v := by unfold g f; dsimp; rw [hf _ h]; ring
  have pos (s : unitInterval) (x : ℝ) (hx : 0 < x) : 0 < (1-s.val)+s.val*x := by
    rcases s.property.1.eq_or_lt with h|h
    · rw [← h]; norm_num
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr s.property.2) (mul_pos h hx)
  have gd (s : unitInterval) (v : ℝ) : 0 < v ∨ v = 0 → 0 < deriv (g s) v := by
    intro hv
    have he := (((hasDerivAt_id' v).const_mul (1-s.val)).add
      (((hm.differentiable (by simp)) v).hasDerivAt.const_mul s.val)).deriv
    rw [show deriv (g s) v = _ from he,mul_one]
    exact pos s _ (hp _ (by rcases hv with h|h <;> linarith))
  have cg (s) : Continuous (g s) := cf.continuous.comp (continuous_const.prodMk continuous_id)
  have mono (s) : StrictMonoOn (g s) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici _) (cg s).continuousOn
      fun v hv => gd s v (le_iff_lt_or_eq.mp (show 0 ≤ v from interior_subset hv) |>.imp_right Eq.symm)
  have hb := hR.trans hB
  have bd (s) (v) (h : 0 < v) (l : v < B) : 0 < g s v ∧ g s v < B := by
    exact ⟨(g0 s) ▸ mono s ((mem_Ici.mpr le_rfl)) (mem_Ici.mpr h.le) h,
      (gf s B hB.le) ▸ mono s (mem_Ici.mpr h.le) (mem_Ici.mpr hb.le) l⟩
  have maps (s) : MapsTo (g s) (Icc 0 B) (Icc 0 B) := by
    intro v hv
    exact ⟨(g0 s) ▸ (mono s).monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hv.1) hv.1,
      (gf s B hB.le) ▸ (mono s).monotoneOn (mem_Ici.mpr hv.1) (mem_Ici.mpr hb.le) hv.2⟩
  have sur (s) (v) (hv : v ∈ Icc (0:ℝ) B) : ∃ y, y ∈ Icc 0 B ∧ g s y = v :=
    intermediate_value_Icc hb.le (cg s).continuousOn (by rwa [g0,gf _ B hB.le])
  let j (s : unitInterval) (v : ℝ) := Function.invFunOn (g s) (Icc 0 B) v
  have jr (s v) (hv : v ∈ Icc (0:ℝ) B) : j s v ∈ Icc 0 B ∧ g s (j s v) = v :=
    ⟨Function.invFunOn_mem (sur s v hv),Function.invFunOn_eq (sur s v hv)⟩
  have jl (s v) (hv : v ∈ Icc (0:ℝ) B) : j s (g s v) = v :=
    (mono s).injOn (mem_Ici.mpr (jr s _ (maps s hv)).1.1) (mem_Ici.mpr hv.1)
      (jr s _ (maps s hv)).2
  obtain ⟨a,ca,a0,am⟩ := factor hm h0
  let A (z : ℝ × ℝ) := (1-z.1)+z.1*a z.2
  have cA : ContDiff ℝ ∞ A := by unfold A; fun_prop
  have ga (s : unitInterval) v : g s v = v * A (s.val,v) := by
    unfold g f A; dsimp; rw [← am v]; ring
  have pa (s : unitInterval) v (hv : 0 ≤ v) (hl : v < B) : 0 < A (s.val,v) := by
    rcases hv.eq_or_lt with e|e
    · subst v; exact pos _ _ (a0.symm ▸ hp 0 le_rfl)
    exact pos_of_mul_pos_right ((ga s v) ▸ (bd s v e hl).1) e.le
  let F : Family R B := ⟨g,g0,fun v _ => gs v,bd,fun s v h _ => gf s v h,
    fun s v h l => ⟨A,⟨univ,isOpen_univ,mem_univ _,cA.contDiffOn⟩,pa s v h l,.of_forall fun z _ => ga _ _⟩⟩
  have j0 (s) : j s 0 = 0 := by simpa only [g0] using jl s 0 ⟨le_rfl,hb.le⟩
  have jf (s) v (h : R ≤ v) (l : v ≤ B) : j s v = v := by
    simpa only [gf s v h] using jl s v ⟨hR.le.trans h,l⟩
  have jb (s) v (h : 0 < v) (l : v < B) : 0 < j s v ∧ j s v < B := by
    obtain ⟨⟨h1,h2⟩,he⟩ := jr s v ⟨h.le,l.le⟩
    exact ⟨h1.lt_of_ne fun e => h.ne ((g0 s).symm.trans ((congrArg _ e).trans he)),
      h2.lt_of_ne fun e => l.ne (he.symm.trans ((congrArg _ e).trans (gf s B hB.le)))⟩
  have js (v) (hv : v ∈ Icc (0:ℝ) B) : j 0 v = v := by simpa only [gs] using jl 0 v hv
  refine ⟨F,⟨j,j0,js,jb,jf,?_⟩,fun v => by simp [F,g,f],jl,fun s v h => (jr s v h).2⟩
  intro s v hv hl
  let x := j s v
  have hx : x ∈ Icc 0 B := (jr s v ⟨hv,hl.le⟩).1
  have ex : g s x = v := (jr s v ⟨hv,hl.le⟩).2
  have hx' : x < B := hx.2.lt_of_ne fun e =>
    hl.ne (ex.symm.trans ((congrArg _ e).trans (gf s B hB.le)))
  have dx := gd s x (hx.1.lt_or_eq.imp_right Eq.symm)
  let T (z : ℝ × ℝ) := (z.1,f z)
  have cT : ContDiff ℝ ∞ T := contDiff_fst.prodMk cf
  have hinj : Function.Injective (fderiv ℝ T (s.val,x)) := by
    have hd := (cf.differentiable (by simp) (s.val,x)).hasFDerivAt
    rw [(hasFDerivAt_fst.prodMk hd).fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,y⟩ h
    have h0 : u = 0 := congrArg Prod.fst h
    subst u
    have hy : fderiv ℝ f (s.val,x) (0,y) = 0 := congrArg Prod.snd h
    have he : deriv (g s) x = fderiv ℝ f (s.val,x) (0,1) :=
      (hd.comp x (hasFDerivAt_prodMk_right s.val x)).hasDerivAt.deriv
    rw [show ((0,y) : ℝ × ℝ) = y • ((0,1) : ℝ × ℝ) by simp,map_smul,← he,smul_eq_mul] at hy
    exact Prod.ext rfl ((mul_eq_zero.mp hy).resolve_right dx.ne')
  obtain ⟨e,hs,ee,ce⟩ := Radial.smoothInverse isOpen_univ cT.contDiffOn (mem_univ _) hinj
  have ev : e (s.val,x) = (s.val,v) := by rw [ee]; exact Prod.ext rfl ex
  have ei : e.symm (s.val,v) = (s.val,x) := ev ▸ e.left_inv hs
  have et : (s.val,v) ∈ e.target := ev ▸ e.map_source hs
  have hA : 0 < A (e.symm (s.val,v)) := by rw [ei]; exact pa _ _ hx.1 hx'
  refine ⟨fun z => (A (e.symm z))⁻¹,
    ⟨_,(cA.comp_contDiffOn ce).continuousOn.isOpen_inter_preimage e.open_target isOpen_Ioi,
      ⟨et,hA⟩,((cA.comp_contDiffOn ce).mono inter_subset_left).inv (fun _ h => ne_of_gt h.2)⟩,
    inv_pos.mpr hA,?_⟩
  let K := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) B) \ e.source
  have ck : IsCompact K := (isCompact_Icc.prod isCompact_Icc).diff e.open_source
  have hn : (s.val,v) ∉ T '' K := by
    rintro ⟨⟨u,y⟩,⟨⟨_,hy⟩,hn⟩,eq⟩
    have hu : u = s.val := congrArg Prod.fst eq
    subst u
    have ey : g s y = v := congrArg Prod.snd eq
    have ey' := (mono s).injOn (mem_Ici.mpr hy.1) (mem_Ici.mpr hx.1) (ey.trans ex.symm)
    change y = x at ey'
    exact hn (ey'.symm ▸ hs)
  have cp : Continuous (fun z : unitInterval × ℝ => (z.1.val,z.2)) := by fun_prop
  filter_upwards [cp.continuousAt.preimage_mem_nhds
    ((ck.image cT.continuous).isClosed.isOpen_compl.mem_nhds hn)] with z hz hzB
  obtain ⟨hy,ey⟩ := jr z.1 z.2 hzB
  have he : T (z.1.val,j z.1 z.2) = (z.1.val,z.2) := Prod.ext rfl ey
  have hm' : (z.1.val,j z.1 z.2) ∈ e.source := by
    by_contra h
    exact hz ⟨_,⟨⟨z.1.property,hy⟩,h⟩,he⟩
  rw [show e.symm (z.1.val,z.2) = (z.1.val,j z.1 z.2) by
    rw [← he,← ee,e.left_inv hm']]
  by_cases h : z.2 = 0
  · rw [h,j0,zero_mul]
  have hl' : A (z.1.val,j z.1 z.2) ≠ 0 := by
    intro eq
    rw [ga,eq,mul_zero] at ey
    exact h ey.symm
  exact (eq_mul_inv_iff_mul_eq₀ hl').mpr ((ga _ _).symm.trans ey)
end JointTopology.Surgery.ModelRadialLift
end

noncomputable section
namespace JointTopology.Surgery.ModelRadialLift
open HandleData SurgeryData QuadraticData Quadratic Set Filter Topology
open SmoothManifolds ModelData CollarComparison
open scoped ContDiff
universe u
variable {d k q : ℕ} {L M E : Closed.{u} d} {a : Framing L k q}
  {b R : ℝ} {C : Cobordism L M} {G : Gluing a b C}
  {t : Time} {p : Rim k q} {v : ℝ} {i : E.X → C.W.X}

abbrev Motion (G : Gluing a b C) (R : ℝ) := Family R (b+G.width)

variable (D : Marked G i t) (F : Motion G R)

def Active (G : Gluing a b C) (t : Time) (w : C.W.X) :=
  ∃ p v, AtRadius G t p v w

include D in
lemma move_exists (s : unitInterval) (x : E.X) :
    ∃ y, (¬Active G t (i x) → y = x) ∧
      ∀ p v, AtRadius G t p v (i x) → AtRadius G t p (F.m s v) (i y) := by
  by_cases h : Active G t (i x)
  · obtain ⟨p,v,hv⟩ := h
    obtain ⟨h₁,h₂⟩ := F.bounds s v hv.bounds.1 hv.bounds.2
    obtain ⟨y,hy⟩ := D.point p h₁ h₂
    refine ⟨y,fun e => (e ⟨p,v,hv⟩).elim,?_⟩
    intro q r hr
    obtain ⟨rfl,rfl⟩ := hv.injective hr
    exact hy
  exact ⟨x,fun _ => rfl,fun p v hv => (h ⟨p,v,hv⟩).elim⟩

def move (D : Marked G i t) (F : Motion G R) (s : unitInterval) (x : E.X) :=
  (move_exists D F s x).choose

lemma off (s : unitInterval) (x : E.X) (h : ¬Active G t (i x)) :
    move D F s x = x := (move_exists D F s x).choose_spec.1 h

lemma act (s : unitInterval) {x : E.X} (h : AtRadius G t p v (i x)) :
    AtRadius G t p (F.m s v) (i (move D F s x)) :=
  (move_exists D F s x).choose_spec.2 _ _ h

lemma atZero (s : unitInterval) {x : E.X} {z : block k q b}
    (e : i x = G.inside z) (h : r z.val = 0) : move D F s x = x := by
  apply off
  rintro ⟨p,v,hv⟩
  have hr : r z.val = v := congrArg (fun u => u.2.2) (hv.read e.symm)
  exact hv.bounds.1.ne (h.symm.trans hr)

lemma outsideFixed (s : unitInterval) {x : E.X} {y : complement a}
    (e : i x = G.outside (y,t)) (h : y ∉ range G.collar) : move D F s x = x := by
  apply off
  rintro ⟨p,v,hv⟩
  rw [e] at hv
  rcases hv with ⟨_,_,z,_,hz⟩ | ⟨hs,he⟩
  · exact h (innerMeet hz).2
  exact h ⟨_,congrArg Prod.fst (G.outerEmb.injective he)⟩

lemma initial (x : E.X) : move D F 0 x = x := by
  by_cases h : Active G t (i x)
  · obtain ⟨p,v,hv⟩ := h
    have he := act D F 0 hv
    rw [F.start v ⟨hv.bounds.1.le,hv.bounds.2.le⟩] at he
    exact D.inj (he.unique hv)
  exact off _ _ _ _ h

lemma cancel (J : Motion G R)
    (h : ∀ s v, v ∈ Icc 0 (b+G.width) → J.m s (F.m s v) = v)
    (s : unitInterval) (x : E.X) : move D J s (move D F s x) = x := by
  by_cases ha : Active G t (i x)
  · obtain ⟨p,v,hv⟩ := ha
    have he := act D J s (act D F s hv)
    rw [h s v ⟨hv.bounds.1.le,hv.bounds.2.le⟩] at he
    exact D.inj (he.unique hv)
  rw [off D F s x ha,off D J s x ha]

section Germ
variable {n : ℕ} {S : Set (ModelData.Euclidean n)} {x : S}
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def Germ (x : S) (g : S → X) := ambient id S g x

lemma Germ.congr {g h : S → X} (hg : Germ x g) (e : g =ᶠ[𝓝 x] h) : Germ x h := by
  obtain ⟨U,o,hx,f,hf,ef⟩ := hg
  exact ⟨U,o,hx,f,hf,ef.trans e⟩

lemma Germ.cont {g : S → X} (hg : Germ x g) : ContinuousAt g x := by
  obtain ⟨U,o,hx,f,hf,ef⟩ := hg
  exact ((hf.continuousOn.continuousAt (o.mem_nhds hx)).comp continuous_subtype_val.continuousAt).congr ef

lemma Germ.pair {g : S → X} {h : S → Y} (hg : Germ x g) (hh : Germ x h) :
    Germ x (fun z => (g z,h z)) := by
  obtain ⟨U,o,hx,f,hf,ef⟩ := hg
  obtain ⟨V,l,hy,k,hk,ek⟩ := hh
  refine ⟨_,o.inter l,⟨hx,hy⟩,fun z => (f z,k z),
    (hf.mono inter_subset_left).prodMk (hk.mono inter_subset_right),?_⟩
  filter_upwards [ef,ek] with y e e'
  exact Prod.ext e e'

lemma Germ.mapOn {g : S → X} (hg : Germ x g) {U : Set X} {h : X → Y}
    (ho : IsOpen U) (hx : g x ∈ U) (hh : ContDiffOn ℝ ∞ h U) :
    Germ x (fun y => h (g y)) := by
  obtain ⟨V,l,hy,k,hk,ek⟩ := hg
  have hm : k x.val ∈ U := by rw [ek.eq_of_nhds]; exact hx
  exact ⟨_,hk.continuousOn.isOpen_inter_preimage l ho,⟨hy,hm⟩,
    h ∘ k,hh.comp (hk.mono inter_subset_left) (fun _ h => h.2),ek.fun_comp h⟩

lemma Germ.map {g : S → X} (hg : Germ x g) {h : X → Y} (hh : ContDiff ℝ ∞ h) :
    Germ x (fun y => h (g y)) := hg.mapOn isOpen_univ (mem_univ _) hh.contDiffOn

lemma constant (x : S) (y : X) : Germ x (fun _ => y) :=
  ⟨univ,isOpen_univ,mem_univ _,fun _ => y,contDiffOn_const,.rfl⟩

lemma Germ.sqrt {g : S → ℝ} (hg : Germ x g) (hp : 0 < g x) :
    Germ x (fun y => Real.sqrt (g y)) :=
  hg.mapOn isOpen_Ioi hp (contDiffOn_id.sqrt (fun _ h => ne_of_gt h))

lemma Germ.inv {g : S → ℝ} (hg : Germ x g) (hp : 0 < g x) :
    Germ x (fun y => (g y)⁻¹) :=
  hg.mapOn isOpen_Ioi hp (contDiffOn_id.inv (fun _ h => ne_of_gt h))

lemma Germ.mul {g h : S → ℝ} (hg : Germ x g) (hh : Germ x h) :
    Germ x (fun y => g y * h y) := (hg.pair hh).map (contDiff_fst.mul contDiff_snd)

end Germ
end JointTopology.Surgery.ModelRadialLift
end

noncomputable section
namespace JointTopology.Surgery.ModelRadialLift
open HandleData SurgeryData QuadraticData Quadratic Set Filter Topology
open SmoothManifolds ModelData CollarComparison
open scoped ContDiff
universe u
variable {d k q : ℕ} {L M E : Closed.{u} d} {a : Framing L k q}
  {b R : ℝ} {C : Cobordism L M} {G : Gluing a b C}
  {t : Time} {p : Rim k q} {v : ℝ} {i : E.X → C.W.X}
  {n : ℕ} {S : Set (ModelData.Euclidean n)} {x : S}
  {w : S → C.W.X} {y : S → E.X} {s : S → unitInterval}
set_option maxHeartbeats 600000

lemma chooseNear {X Y : Type*} [TopologicalSpace X] {x : X} {P : X → Y → Prop}
    (h : ∀ᶠ z in 𝓝 x, ∃ y, P z y) : ∃ f : X → Y, ∀ᶠ z in 𝓝 x, P z (f z) := by
  classical
  obtain ⟨y,_⟩ := h.self_of_nhds
  refine ⟨fun z => if h : ∃ a, P z a then h.choose else y,?_⟩
  filter_upwards [h] with z hz
  rw [dite_eq_left hz]
  exact hz.choose_spec

lemma seamRadius (G : Gluing a b C) (u : Side k q G.width) :
    AtRadius G u.2.1 u.1 (b + u.2.2.val) (G.seam u) := by
  rcases le_total u.2.2.val 0 with h|h
  · obtain ⟨z,hz,he⟩ := G.minus u h
    exact Or.inl ⟨by linarith [G.small.2,u.2.2.property.1],by linarith,z,he,hz⟩
  right
  refine ⟨by rw [add_sub_cancel_left]; exact ⟨h,u.2.2.property.2⟩,?_⟩
  rw [G.plus u h]
  congr 4
  exact Subtype.ext (add_sub_cancel_left _ _)

lemma AtRadius.seam (h : AtRadius G t p v (w x)) (hl : b-G.width < v) :
    ∃ u : Side k q G.width, G.seam u = w x ∧ dirs u.1 = dirs p ∧
      u.2.1 = t ∧ u.2.2.val = v-b := by
  let u : Side k q G.width := (p,t,⟨v-b,by linarith,by linarith [h.bounds.2]⟩)
  have hu : AtRadius G t p v (G.seam u) := by
    have he := seamRadius G u
    change AtRadius G t p (b+(v-b)) _ at he
    rwa [add_sub_cancel] at he
  exact ⟨u,hu.unique h,rfl,rfl,rfl⟩

lemma insidePlot {z : block k q b} (hw : charts C.W.smooth S w x)
    (hz : G.inside z = w x) (hr : r z.val < b) :
    ∃ g : S → block k q b, Germ x (fun u => (g u).val) ∧ G.inside ∘ g =ᶠ[𝓝 x] w := by
  have ho : IsOpen (range G.outside)ᶜ := by
    have := C.W.smooth.topologicalManifold.hausdorff
    exact (isCompact_range G.outerEmb.continuous).isClosed.isOpen_compl
  have hm : w x ∈ (range G.outside)ᶜ := by
    rintro ⟨u,hu⟩
    exact hr.ne (innerMeet (hz.trans hu.symm)).1
  have he : ∀ᶠ u in 𝓝 x, ∃ z, G.inside z = w u := by
    filter_upwards [hw.1.preimage_mem_nhds (ho.mem_nhds hm)] with u hu
    obtain ⟨v,hv⟩ := G.quotient.surjective (w u)
    cases v with
    | inl v => exact ⟨v,hv⟩
    | inr v => exact (hu ⟨v,hv⟩).elim
  obtain ⟨g,hg⟩ := chooseNear he
  exact ⟨g,(G.innerSmooth _ n S g x rfl).mpr (charts_congr hw (EventuallyEq.symm hg)),hg⟩

lemma writePositive {P : S → Rim k q} {V : S → ℝ}
    (hp : Germ x (fun z => dirs (P z))) (hv : Germ x V)
    (he : ∀ᶠ z in 𝓝 x, AtRadius G t (P z) (V z) (w z)) :
    charts C.W.smooth S w x := by
  by_cases hl : b-G.width < V x
  · have ha : ∀ᶠ z in 𝓝 x, ∃ u : Side k q G.width, G.seam u = w z ∧
        dirs u.1 = dirs (P z) ∧ u.2.1 = t ∧ u.2.2.val = V z - b := by
      filter_upwards [he,hv.cont.eventually (lt_mem_nhds hl)] with z hz h
      exact hz.seam h
    obtain ⟨u,hu⟩ := chooseNear ha
    apply charts_congr ((G.smooth.2 _ n S u x rfl).mp _)
    · exact hu.mono fun _ h => h.1
    have h := hp.pair ((constant x t.val).pair (hv.map (contDiff_id.sub (contDiff_const (c:=b)))))
    apply h.congr
    filter_upwards [hu] with z hz
    exact Prod.ext hz.2.1.symm (Prod.ext (congrArg Subtype.val hz.2.2.1.symm) hz.2.2.2.symm)
  have hl' : V x < b := by linarith [G.small.1]
  have ha : ∀ᶠ z in 𝓝 x, ∃ u : block k q b,
      u.val = recover (dirs (P z),t.val,V z) ∧ G.inside u = w z := by
    filter_upwards [he,hv.cont.eventually (gt_mem_nhds hl')] with z hz h
    exact hz.inner (le_of_lt h)
  obtain ⟨u,hu⟩ := chooseNear ha
  apply charts_congr ((G.innerSmooth _ n S u x rfl).mp _)
  · exact hu.mono fun _ h => h.2
  have ho : IsOpen {z : Plane k q × ℝ × ℝ | 0 < z.2.2} :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  exact ((hp.pair ((constant x t.val).pair hv)).mapOn ho he.self_of_nhds.bounds.1
    (smooth_recover k q)).congr (hu.mono fun _ h => h.1.symm)

variable (D : Marked G i t) (F : Motion G R)
lemma scalePlot {V : S → ℝ} (hs : Germ x (fun z => (s z).val)) (hv : Germ x V)
    (hb : ∀ᶠ z in 𝓝 x, V z ∈ Ico 0 (b+G.width)) :
    ∃ A : S → ℝ, Germ x A ∧ 0 < A x ∧
      (∀ᶠ z in 𝓝 x, F.m (s z) (V z) = V z * A z) ∧
      Germ x (fun z => F.m (s z) (V z)) := by
  obtain ⟨a,⟨U,ho,hu,ha⟩,hp,he⟩ := F.localScale (s x) (V x)
    hb.self_of_nhds.1 hb.self_of_nhds.2
  have hc : ContinuousAt s x := IsEmbedding.subtypeVal.continuousAt_iff.mpr hs.cont
  have hA := (hs.pair hv).mapOn ho hu ha
  have eq : ∀ᶠ z in 𝓝 x, F.m (s z) (V z) = V z * a ((s z).val,V z) := by
    filter_upwards [hb,(hc.prodMk hv.cont).eventually he] with z hz h
    exact h ⟨hz.1,hz.2.le⟩
  exact ⟨_,hA,hp,eq,(hv.mul hA).congr (EventuallyEq.symm eq)⟩

lemma positivePlot {P : S → Rim k q} {V : S → ℝ}
    (hs : Germ x (fun z => (s z).val))
    (hp : Germ x (fun z => dirs (P z))) (hv : Germ x V)
    (he : ∀ᶠ z in 𝓝 x, AtRadius G t (P z) (V z) (i (y z))) :
    charts C.W.smooth S (fun z => i (move D F (s z) (y z))) x := by
  obtain ⟨_,_,_,_,hm⟩ := scalePlot F hs hv
    (he.mono fun _ h => ⟨h.bounds.1.le,h.bounds.2⟩)
  exact writePositive hp hm (he.mono fun z h => act D F (s z) h)

include D in
lemma heightAt (x : E.X) : G.height (i x) = t.val :=
  (show i x ∈ {w | G.height w = t.val} by rw [← D.level]; exact mem_range_self x)

lemma seamHeight (G : Gluing a b C) (u : Side k q G.width) :
    G.height (G.seam u) = u.2.1.val := by
  have h := seamRadius G u
  rcases h with ⟨hv,_,z,hz,e⟩ | ⟨_,e⟩
  · rw [← e,G.onBlock,hz]
    exact congrArg (fun z => z.2.1) (coords_recover u.1 u.2.1.val _ hv)
  rw [← e,G.onCylinder]

lemma seamPlot (hs : Germ x (fun z => (s z).val))
    (hy : charts C.W.smooth S (i ∘ y) x) (hm : i (y x) ∈ range G.seam) :
    charts C.W.smooth S (fun z => i (move D F (s z) (y z))) x := by
  obtain ⟨u,hu⟩ := chooseNear (P := fun z p => G.seam p = i (y z))
    (hy.1.preimage_mem_nhds (G.smooth.1.isOpen_range.mem_nhds hm))
  have h : Germ x (fun z => (dirs (u z).1,(u z).2.1.val,(u z).2.2.val)) :=
    (G.smooth.2 _ n S u x rfl).mpr (charts_congr hy (EventuallyEq.symm hu))
  refine positivePlot D F (P := fun z => (u z).1) (V := fun z => b+(u z).2.2.val) hs
    (h.map contDiff_fst) (h.map (contDiff_const.add contDiff_snd.snd)) ?_
  filter_upwards [hu] with z hz
  have ht : (u z).2.1 = t := Subtype.ext ((seamHeight G _).symm.trans
    ((congrArg G.height hz).trans (heightAt D _)))
  have he := seamRadius G (u z)
  rwa [ht,hz] at he

lemma innerRadius {z : block k q b} (h : 0 < r z.val) (ht : f z.val = t.val) :
    ∃ p, dirs p = (coords z.val).1 ∧ AtRadius G t p (r z.val) (G.inside z) := by
  obtain ⟨h₁,h₂,e⟩ := recover_coords z.val h
  refine ⟨(⟨_,h₁⟩,⟨_,h₂⟩),rfl,Or.inl ⟨h,z.property.2,z,?_,rfl⟩⟩
  rw [← ht]
  exact e.symm

lemma rSmooth (k q : ℕ) : ContDiff ℝ ∞ (@r k q) :=
  (contDiff_fst.norm_sq ℝ).mul (contDiff_snd.norm_sq ℝ)

lemma blockPositive {u : S → block k q b}
    (hs : Germ x (fun z => (s z).val)) (hu : Germ x (fun z => (u z).val))
    (he : G.inside ∘ u =ᶠ[𝓝 x] i ∘ y) (hr : 0 < r (u x).val) :
    charts C.W.smooth S (fun z => i (move D F (s z) (y z))) x := by
  have hv := hu.map (rSmooth k q)
  have hc := hu.mapOn (isOpen_lt continuous_const (rSmooth k q).continuous) hr (smooth_coords k q)
  have h : ∀ᶠ z in 𝓝 x, ∃ p, dirs p = (coords (u z).val).1 ∧
      AtRadius G t p (r (u z).val) (i (y z)) := by
    filter_upwards [he,hv.cont.eventually (lt_mem_nhds hr)] with z hz h
    change G.inside (u z) = i (y z) at hz
    rw [← hz]
    exact innerRadius h ((G.onBlock _).symm.trans ((congrArg G.height hz).trans (heightAt D _)))
  obtain ⟨P,hP⟩ := chooseNear h
  exact positivePlot D F (P := P) hs ((hc.map contDiff_fst).congr (hP.mono fun _ e => e.1.symm))
    hv (hP.mono fun _ e => e.2)
end JointTopology.Surgery.ModelRadialLift
end

noncomputable section
namespace JointTopology.Surgery.ModelRadialLift
open HandleData SurgeryData QuadraticData Quadratic Set Filter Topology
open SmoothManifolds ModelData CollarComparison
open scoped ContDiff
universe u
variable {d k q : ℕ} {L M E : Closed.{u} d} {a : Framing L k q}
  {b R : ℝ} {C : Cobordism L M} {G : Gluing a b C}
  {t : Time} {p : Rim k q} {v : ℝ} {i : E.X → C.W.X}
  {n : ℕ} {S : Set (ModelData.Euclidean n)} {x : S}
  {w : S → C.W.X} {y : S → E.X} {s : S → unitInterval}
set_option maxHeartbeats 600000

def big (v w : ℝ) := radius 1 w * (radius 1 v)⁻¹
def small (v w A : ℝ) := Real.sqrt A * (big v w)⁻¹

lemma big_eq {w : ℝ} (hv : 0 < v) : big v w * radius 1 v = radius 1 w := by
  rw [big,mul_assoc,inv_mul_cancel₀ (radius_pos _ hv).ne',mul_one]

lemma prod_rad (hv : 0 < v) : radius 1 v * radius (-1) v = Real.sqrt v := by
  have e : radius 1 v ^ 2 = 1 + radius (-1) v ^ 2 := by
    rw [radius_sq _ hv,radius_sq _ hv,neg_sq]; ring
  rw [← Real.sqrt_sq (mul_pos (radius_pos 1 hv) (radius_pos (-1) hv)).le,
    mul_pow,e,radius_equation hv]

lemma small_eq {w A : ℝ} (hv : 0 < v) (hw : 0 < w) (he : w = v * A) :
    small v w A * radius (-1) v = radius (-1) w := by
  have h : 0 < big v w := mul_pos (radius_pos _ hw) (inv_pos.mpr (radius_pos _ hv))
  apply mul_left_cancel₀ (radius_pos 1 hw).ne'
  rw [prod_rad hw,← big_eq (w:=w) hv,small,
    show Real.sqrt w = Real.sqrt v * Real.sqrt A by rw [he,Real.sqrt_mul hv.le],
    ← prod_rad hv]
  field_simp

def stretch (t : Time) (v w A : ℝ) (z : Plane k q) : Plane k q :=
  if t = lowTime then (big v w • z.1,small v w A • z.2)
  else (small v w A • z.1,big v w • z.2)

lemma stretch_eq {w A : ℝ} (ht : t = lowTime ∨ t = highTime)
    (hv : 0 < v) (hw : 0 < w) (he : w = v * A) (p : Rim k q) :
    stretch t v w A (recover (dirs p,t.val,v)) = recover (dirs p,t.val,w) := by
  have hn : highTime ≠ lowTime := by
    intro e
    have : (1:ℝ) = -1 := congrArg Subtype.val e
    norm_num at this
  rcases ht with rfl|rfl
  · simp only [stretch,ite_true,recover,lowTime,neg_neg,smul_smul,big_eq hv,small_eq hv hw he]
  · rw [stretch,ite_eq_right hn]
    simp only [recover,highTime,smul_smul,big_eq hv,small_eq hv hw he]

lemma big_zero : big 0 0 = 1 := by
  have h : 0 < radius 1 0 := by
    unfold radius
    positivity
  exact mul_inv_cancel₀ h.ne'

lemma stretch_zero (A : ℝ) (z : Plane k q) (ht : t = lowTime ∨ t = highTime)
    (hf : f z = t.val) (hr : r z = 0) : stretch t 0 0 A z = z := by
  unfold r at hr
  unfold f at hf
  rcases ht with rfl|rfl
  · change _ = (-1:ℝ) at hf
    have h : z.2 = 0 := by
      rcases mul_eq_zero.mp hr with h|h
      · nlinarith [sq_nonneg ‖z.2‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    apply Prod.ext <;> simp [stretch,big_zero,h]
  have hn : highTime ≠ lowTime := by
    intro e
    have : (1:ℝ) = -1 := congrArg Subtype.val e
    norm_num at this
  change _ = (1:ℝ) at hf
  have h : z.1 = 0 := by
    rcases mul_eq_zero.mp hr with h|h
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    nlinarith [sq_nonneg ‖z.1‖]
  apply Prod.ext <;> simp [stretch,hn,big_zero,h]

lemma radPlot {V : S → ℝ} (hv : Germ x V) (h0 : V x = 0) :
    Germ x (fun z => radius 1 (V z)) := by
  have h := hv.map (h := fun v => (1:ℝ)^2 + 4*v) (by fun_prop)
  have h' := h.sqrt (by rw [h0]; norm_num)
  exact (h'.map (h := fun v => (v+1)/2) (by fun_prop)).sqrt (by rw [h0]; norm_num)

lemma stretchPlot {V W A : S → ℝ} {Z : S → Plane k q}
    (hv : Germ x V) (hw : Germ x W) (ha : Germ x A) (hz : Germ x Z)
    (h0 : V x = 0) (h1 : W x = 0) (hp : 0 < A x) (t : Time) :
    Germ x (fun z => stretch t (V z) (W z) (A z) (Z z)) := by
  have hb : Germ x (fun z => big (V z) (W z)) :=
    (radPlot hw h1).mul ((radPlot hv h0).inv (by rw [h0]; unfold radius; positivity))
  have hl : Germ x (fun z => small (V z) (W z) (A z)) :=
    (ha.sqrt hp).mul (hb.inv (by rw [h0,h1,big_zero]; norm_num))
  unfold stretch
  split_ifs
  · exact ((hb.pair (hz.map contDiff_fst)).map (contDiff_fst.smul contDiff_snd)).pair
      ((hl.pair (hz.map contDiff_snd)).map (contDiff_fst.smul contDiff_snd))
  exact ((hl.pair (hz.map contDiff_fst)).map (contDiff_fst.smul contDiff_snd)).pair
    ((hb.pair (hz.map contDiff_snd)).map (contDiff_fst.smul contDiff_snd))

variable (D : Marked G i t) (F : Motion G R)
lemma corePlot {u : S → block k q b}
    (hs : Germ x (fun z => (s z).val)) (hu : Germ x (fun z => (u z).val))
    (he : G.inside ∘ u =ᶠ[𝓝 x] i ∘ y) (hr : r (u x).val = 0) :
    charts C.W.smooth S (fun z => i (move D F (s z) (y z))) x := by
  let V := fun z => r (u z).val
  let W := fun z => F.m (s z) (V z)
  have hv : Germ x V := hu.map (rSmooth k q)
  have hv' (z) : V z ∈ Ico 0 (b+G.width) :=
    ⟨by unfold V r; positivity,(u z).property.2.trans_lt (lt_add_of_pos_right _ G.small.1)⟩
  obtain ⟨A,ha,hp,eq,hw⟩ := scalePlot F hs hv (.of_forall hv')
  have h0 : W x = 0 := by unfold W V; rw [hr,F.zero]
  have hz := stretchPlot hv hw ha hu hr h0 hp t
  have hm : W x < b := h0.trans_lt (G.small.1.trans G.small.2)
  have hy : ∀ᶠ z in 𝓝 x, ∃ z' : block k q b,
      z'.val = stretch t (V z) (W z) (A z) (u z).val ∧
      G.inside z' = i (move D F (s z) (y z)) := by
    filter_upwards [he,eq,hw.cont.eventually (gt_mem_nhds hm)] with z e ea h
    change G.inside (u z) = i (y z) at e
    have ht := (G.onBlock (u z)).symm.trans ((congrArg G.height e).trans (heightAt D _))
    rcases (hv' z).1.eq_or_lt with hzero|hpos
    · have h1 : W z = 0 := by unfold W; rw [← hzero,F.zero]
      exact ⟨u z,by rw [← hzero,h1,stretch_zero _ _ D.sign ht hzero.symm],
        by rw [atZero D F _ e.symm hzero.symm]; exact e⟩
    obtain ⟨p,hd,hp'⟩ := innerRadius (G := G) (z := u z) (t := t) hpos ht
    rw [e] at hp'
    obtain ⟨z',hz',ez'⟩ := (act D F (s z) hp').inner (le_of_lt h)
    have hu' : (u z).val = recover (dirs p,t.val,V z) := by
      rw [hd,← ht]; exact (recover_coords _ hpos).2.2.symm
    refine ⟨z',?_,ez'⟩
    rw [hu',stretch_eq D.sign hpos (F.bounds _ _ hpos (hv' z).2).1 ea]
    exact hz'
  obtain ⟨Z,hZ⟩ := chooseNear hy
  exact charts_congr ((G.innerSmooth _ n S Z x rfl).mp
    (hz.congr (hZ.mono fun _ h => h.1.symm))) (hZ.mono fun _ h => h.2)
end JointTopology.Surgery.ModelRadialLift
end

noncomputable section
namespace JointTopology.Surgery.ModelRadialLift
open HandleData SurgeryData QuadraticData Quadratic Set Filter Topology
open SmoothManifolds CollarComparison
open scoped ContDiff
universe u
variable {d k q : ℕ} {L M E : Closed.{u} d} {a : Framing L k q}
  {b R : ℝ} {C : Cobordism L M} {G : Gluing a b C}
  {t : Time} {p : Rim k q} {v : ℝ} {i : E.X → C.W.X}
  {n : ℕ} {S : Set (ModelData.Euclidean n)} {x : S}
  {w : S → C.W.X} {y : S → E.X} {s : S → unitInterval}
set_option maxHeartbeats 600000

variable (D : Marked G i t) (F : Motion G R)

include D in
lemma markPlots : charts E.smooth S y x ↔ charts C.W.smooth S (i ∘ y) x := by
  obtain ⟨j⟩ := D.collared
  let z : Ico (0:ℝ) j.width := ⟨0,le_rfl,j.pos⟩
  have h := j.product.2 _ n S (fun a => (y a,z)) x rfl
  rw [show j.j ∘ (fun a => (y a,z)) = i ∘ y from funext fun _ => j.base _] at h
  exact ⟨fun hy => h.mp ⟨hy,constant x (0:ℝ)⟩,fun hy => (h.mpr hy).1⟩

lemma farPlot (hR : R < b+G.width)
    (hy : charts C.W.smooth S (i ∘ y) x)
    (hi : i (y x) ∉ range G.inside) (ht : i (y x) ∉ range G.seam) :
    charts C.W.smooth S (fun z => i (move D F (s z) (y z))) x := by
  have := C.W.smooth.topologicalManifold.hausdorff
  have := isCompact_iff_compactSpace.mp (compactBlock k q b)
  have := Quadratic.sphereCompact k
  have := Quadratic.sphereCompact q
  let j : Rim k q × Icc (0:ℝ) (R-b) → Side k q G.width :=
    fun z => (z.1,t,⟨z.2.val,by linarith [z.2.property.1,G.small.1],
      by linarith [z.2.property.2]⟩)
  have cj : Continuous j := by unfold j; fun_prop
  let K := range G.inside ∪ range (G.seam ∘ j)
  have ck : IsClosed K := ((isCompact_range G.innerEmb.continuous).union
    (isCompact_range (G.smooth.1.continuous.comp cj))).isClosed
  have hn : i (y x) ∈ Kᶜ := by
    rintro (h|⟨z,hz⟩)
    · exact hi h
    exact ht ⟨_,hz⟩
  apply charts_congr hy
  filter_upwards [hy.1.preimage_mem_nhds (ck.isOpen_compl.mem_nhds hn)] with z hz
  change i (y z) = i (move D F (s z) (y z))
  by_cases h : Active G t (i (y z))
  · obtain ⟨p,v,hv⟩ := h
    have hrv : R ≤ v := by
      by_contra! hr
      apply hz
      rcases le_total v b with h|h
      · obtain ⟨u,_,e⟩ := hv.inner h
        exact Or.inl ⟨u,e⟩
      let u : Rim k q × Icc (0:ℝ) (R-b) := (p,⟨v-b,sub_nonneg.mpr h,by linarith⟩)
      have hu : AtRadius G t p (b+(v-b)) (G.seam (j u)) := seamRadius G (j u)
      rw [add_sub_cancel] at hu
      exact Or.inr ⟨u,hu.unique hv⟩
    have he := act D F (s z) hv
    rw [F.fixed _ _ hrv hv.bounds.2.le] at he
    exact hv.unique he
  rw [off D F _ _ h]

lemma movePlots (hR : R < b+G.width) (hs : Germ x (fun z => (s z).val))
    (hy : charts E.smooth S y x) :
    charts E.smooth S (fun z => move D F (s z) (y z)) x := by
  apply (markPlots D).mpr
  have hw := (markPlots D).mp hy
  by_cases ht : i (y x) ∈ range G.seam
  · exact seamPlot D F hs hw ht
  by_cases hi : i (y x) ∈ range G.inside
  · obtain ⟨z,hz⟩ := hi
    have hr : r z.val < b := by
      refine z.property.2.lt_of_ne fun e => ?_
      have hp : 0 < r z.val := e.symm ▸ (G.small.1.trans G.small.2)
      have hf := (G.onBlock z).symm.trans ((congrArg G.height hz).trans (heightAt D _))
      obtain ⟨p,_,ha⟩ := innerRadius (G := G) (t := t) hp hf
      rw [hz] at ha
      obtain ⟨u,he,_⟩ := AtRadius.seam (w := i ∘ y) (x := x) ha (by linarith [G.small.1])
      exact ht ⟨u,he⟩
    obtain ⟨u,hu,he⟩ := insidePlot (G := G) hw hz hr
    have hn : 0 ≤ r (u x).val := by unfold r; positivity
    rcases hn.eq_or_lt with e|h
    · exact corePlot D F hs hu he e.symm
    exact blockPositive D F hs hu he h
  exact farPlot D F hR hw hi ht

abbrev Vec := ModelData.Euclidean

lemma pathOfPlots (H : unitInterval × E.X → E.X)
    (h : ∀ {n} {S : Set (Vec n)} {x : S} {s : S → unitInterval} {y : S → E.X},
      Germ x (fun z => (s z).val) → charts E.smooth S y x →
        charts E.smooth S (fun z => H (s z,y z)) x) :
    IsSmoothPathFamily E.smooth E.smooth H := by
  let V := ℝ × Vec d
  let m := Module.finrank ℝ V
  let e : V ≃L[ℝ] Vec m := ContinuousLinearEquiv.ofFinrankEq (by simp [Vec,ModelData.Euclidean,m])
  let j (p : unitInterval × ModelSpace d E.kind) := e (p.1.val,p.2.val)
  have inj : Function.Injective j := by
    intro p q he
    have he' := e.injective he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he')) (Subtype.ext (congrArg Prod.snd he'))
  let A := Equiv.ofInjective j inj
  let τ (p : range j) := (A.symm p).1
  let q (p : range j) := (A.symm p).2
  have ha (z : range j) : e.symm z.val = ((τ z).val,(q z).val) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (congrArg Subtype.val (A.apply_symm_apply z)).symm
  have aux (z : unitInterval × E.X) (c : ModelChart d E.kind E.X)
      (hc : c ∈ E.smooth.smoothStructure.val) (hz : z.2 ∈ c.source) :
      ContinuousAt H z ∧ ∀ b ∈ E.smooth.smoothStructure.val, H z ∈ b.source →
        JointExtension (fun y : unitInterval × E.X => (y.1.val,(c y.2).val))
          (fun y => (b (H y)).val) z := by
    let l (y : unitInterval × E.X) := A (y.1,c y.2)
    have cl : ContinuousAt l z := by
      apply IsEmbedding.subtypeVal.continuousAt_iff.mpr
      exact e.continuous.continuousAt.comp
        ((continuous_subtype_val.continuousAt.comp continuous_fst.continuousAt).prodMk
          (continuous_subtype_val.continuousAt.comp ((c.continuousAt hz).comp continuous_snd.continuousAt)))
    have hτ : Germ (l z) (fun u => (τ u).val) :=
      ⟨univ,isOpen_univ,mem_univ _,_,e.symm.contDiff.fst.contDiffOn,
        .of_forall fun u => congrArg Prod.fst (ha u)⟩
    have hq : ambient Subtype.val _ q (l z) :=
      ⟨univ,isOpen_univ,mem_univ _,_,e.symm.contDiff.snd.contDiffOn,
        .of_forall fun u => congrArg Prod.snd (ha u)⟩
    have hm : q (l z) ∈ c.target := by simp only [q,l,A.symm_apply_apply]; exact c.map_source hz
    let P (u : range j) := H (τ u,c.symm (q u))
    have hp : charts E.smooth _ P (l z) := h hτ (chart_symm_plot (R:=E.smooth) hc hq hm)
    have he : P ∘ l =ᶠ[𝓝 z] H := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (c.open_source.mem_nhds hz)] with y hy
      simp only [Function.comp_apply,P,τ,q,l,A.symm_apply_apply,c.left_inv hy]
    refine ⟨(hp.1.comp cl).congr he,?_⟩
    intro b hb hy
    obtain ⟨U,ho,hu,g,hg,eg⟩ := hp.2 b hb (by rw [← he.eq_of_nhds] at hy; exact hy)
    refine ⟨e ⁻¹' U,ho.preimage e.continuous,hu,g ∘ e,
      hg.comp e.contDiff.contDiffOn (fun _ h => h),?_⟩
    filter_upwards [cl.eventually eg,he] with y ey eq
    exact ey.trans (congrArg (fun a => (b a).val) eq)
  refine ⟨continuous_iff_continuousAt.mpr ?_,fun z c hc b hb hz hy => (aux z c hc hz).2 b hb hy⟩
  intro z
  obtain ⟨c,hc,hz⟩ := E.smooth.smoothStructure.property.1.1 z.2
  exact (aux z c hc hz).1
end JointTopology.Surgery.ModelRadialLift
end

noncomputable section
namespace JointTopology.Surgery.ModelRadialLift
open HandleData SurgeryData QuadraticData Quadratic Set Filter Topology
open SmoothManifolds ModelData CollarComparison
open scoped ContDiff
universe u
variable {d k q : ℕ} {L M E : Closed.{u} d} {a : Framing L k q}
  {b R : ℝ} {C : Cobordism L M} {G : Gluing a b C}
  {t : Time} {p : Rim k q} {v : ℝ} {i : E.X → C.W.X}
  {n : ℕ} {S : Set (ModelData.Euclidean n)} {x : S}
  {w : S → C.W.X} {y : S → E.X} {s : S → unitInterval}
set_option maxHeartbeats 600000

lemma realize (D : Marked G i t) (F J : Motion G R) (hR : R < b+G.width)
    {m : ℝ → ℝ} (hm : ∀ v, F.m 1 v = m v)
    (h₁ : ∀ s v, v ∈ Icc 0 (b+G.width) → J.m s (F.m s v) = v)
    (h₂ : ∀ s v, v ∈ Icc 0 (b+G.width) → F.m s (J.m s v) = v) :
    Lift G i t m := by
  let H (A : Motion G R) (z : unitInterval × E.X) := move D A z.1 z.2
  have smooth (A) : IsSmoothPathFamily E.smooth E.smooth (H A) := by
    apply pathOfPlots
    intro n S x s y hs hy
    exact movePlots D A hR hs hy
  have iso (A B : Motion G R)
      (hl : ∀ s v, v ∈ Icc 0 (b+G.width) → B.m s (A.m s v) = v)
      (hr : ∀ s v, v ∈ Icc 0 (b+G.width) → A.m s (B.m s v) = v) :
      IsAmbientIsotopy E.smooth (H A) :=
    ⟨smooth A,fun s => ⟨Track.slice (L := E) (smooth A) s,move D B s,
      Track.slice (L := E) (smooth B) s,cancel D A B hl s,cancel D B A hr s⟩,initial D A⟩
  let g : E.X ≃ₜ E.X :=
    { toFun := move D F 1
      invFun := move D J 1
      left_inv := cancel D F J h₁ 1
      right_inv := cancel D J F h₂ 1
      continuous_toFun := (smooth F).1.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := (smooth J).1.comp (continuous_const.prodMk continuous_id) }
  refine ⟨g,H F,H J,iso F J h₁ h₂,iso J F h₂ h₁,fun _ => rfl,cancel D F J h₁ 1,
    fun _ _ e h => atZero D F 1 e h,?_,fun _ _ e h => outsideFixed D F 1 e h⟩
  intro p v hv hu
  rw [← hm v]
  exact ⟨(F.bounds 1 v hv hu).1,(F.bounds 1 v hv hu).2,D.point p hv hu,
    fun _ h => act D F 1 h⟩

theorem liftEnds : liftEndsType.{u} := by
  intro d k q L M a b C G _ _ c hc hw m hm h0 hp hf
  have hr : b+c < b+G.width := by linarith
  obtain ⟨F,J,he,h₁,h₂⟩ := makeFamilies (add_pos (G.small.1.trans G.small.2) hc) hr hm h0 hp hf
  exact ⟨realize (incomingMarked G) F J hr he h₁ h₂,realize (outgoingMarked G) F J hr he h₁ h₂⟩
end JointTopology.Surgery.ModelRadialLift
end
