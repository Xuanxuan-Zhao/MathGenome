import Mathlib.Topology.UniformSpace.Matrix
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.LaurentApprox
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Analysis.Normed.Algebra.Spectrum

noncomputable section
namespace IndexGeometry.AN10.LaurentApprox
open Specs.IndexGeometry.AN10.BasedLoop
open scoped Matrix.Norms.Operator
open Set Filter Topology
universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

inductive LP : (Circle → E) → Prop
| term (j : ℤ) (a : E) : LP (fun z => (z : ℂ)^j • a)
| add {f g} : LP f → LP g → LP (fun z => f z + g z)

lemma LP.const (a : E) : LP (fun _ => a) := by
  simpa using LP.term 0 a

lemma LP.shift {f : Circle → E} (hf : LP f) (i : ℤ) :
    LP (fun z => (z : ℂ)^i • f z) := by
  induction hf with
  | term j a => simpa only [zpow_add₀ (Circle.coe_ne_zero _), mul_smul] using LP.term (i+j) a
  | add h k ih ik => simp only [smul_add]; exact ih.add ik

lemma LP.scale {f : Circle → E} (hf : LP f) (r : ℂ) :
    LP (fun z => r • f z) := by
  induction hf with
  | term j a => simpa only [smul_comm r] using LP.term j (r • a)
  | add h k ih ik => simp only [smul_add]; exact ih.add ik

def polys (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] : Set C(Circle,E) :=
  {f | LP (E := E) f}

lemma scalar (a : E) (f : C(Circle,ℂ)) :
    (f • ContinuousMap.const Circle a) ∈ closure (polys E) := by
  let s : Set ℂ := Submonoid.unitSphere ℂ
  let P := fun q : C(Circle,ℂ) => ∀ g : Circle → E, LP g → LP (fun z => q z • g z)
  have hp : ∀ q ∈ (polynomialFunctions s).starClosure, P q := by
    intro q hq
    rw [polynomialFunctions.starClosure_eq_adjoin_X] at hq
    induction hq using Algebra.adjoin_induction with
    | mem q h =>
      push _ ∈ _ at h
      rw [star_eq_iff_star_eq, eq_comm (b := q)] at h
      obtain (rfl | rfl) := h
      all_goals
        simp only [Polynomial.toContinuousMapOnAlgHom_apply, Polynomial.toContinuousMapOn_X_eq_restrict_id]
        intro g hg
      · change LP (fun z : Circle => (z : ℂ) • g z)
        simpa using hg.shift 1
      · change LP (fun z : Circle => (starRingEnd ℂ) (z : ℂ) • g z)
        simp_rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
        simpa using hg.shift (-1)
    | algebraMap r => exact fun g hg => hg.scale r
    | add q r _ _ ih ik =>
      intro g hg
      change LP (fun z : Circle => (q z + r z) • g z)
      simp only [add_smul]
      exact (ih g hg).add (ik g hg)
    | mul q r _ _ ih ik =>
      intro g hg
      change LP (fun z : Circle => (q z * r z) • g z)
      simp only [mul_smul]
      exact ih _ (ik g hg)
  let : CompactSpace s := inferInstanceAs (CompactSpace Circle)
  let F : C(s,ℂ) := f
  have ht : F ∈ closure ((polynomialFunctions s).starClosure : Set C(s,ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, polynomialFunctions.starClosure_topologicalClosure]
    trivial
  apply map_mem_closure (f := fun q : C(Circle,ℂ) => q • ContinuousMap.const Circle a)
    (ContinuousMap.continuous_of_continuous_uncurry _ (by change Continuous (fun x : C(Circle,ℂ) × Circle => x.1 x.2 • a); fun_prop)) ht
  intro q hq
  exact hp q hq _ (LP.const a)

lemma denseLP (f : C(Circle,E)) : f ∈ closure (polys E) := by
  classical
  rw [← closure_closure (s := polys E), Metric.mem_closure_iff]
  intro ε hε
  let U := fun z : Circle => {w : Circle | ‖f z - f w‖ < ε/2}
  have ho : ∀ z, IsOpen (U z) := fun z => isOpen_lt (by fun_prop) continuous_const
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun z _ => mem_iUnion.mpr ⟨z, by simp [U,hε]⟩)
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : s => U i) (fun i => ho i) (by simpa [iUnion_subtype] using hs)
  let b := fun i : s => (⟨fun z => (ρ i z : ℂ), by fun_prop⟩ : C(Circle,ℂ)) •
    ContinuousMap.const Circle (f i)
  refine ⟨∑ i, b i, ?_, ?_⟩
  · generalize (Finset.univ : Finset s) = t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact subset_closure (LP.const 0)
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi]
      have hb : b i ∈ closure (polys E) := scalar _ _
      apply map_mem_closure (f := fun x : C(Circle,E) × C(Circle,E) => x.1 + x.2)
        (by fun_prop) (s := polys E ×ˢ polys E) (x := (b i, ∑ j ∈ t, b j))
      · rw [closure_prod_eq]; exact ⟨hb, ih⟩
      · exact fun x hx => LP.add hx.1 hx.2
  rw [dist_comm, dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ ε/2)).mpr
  intro z
  have hsum := ρ.sum_eq_one (mem_univ z)
  rw [finsum_eq_sum_of_fintype] at hsum
  simp only [ContinuousMap.sub_apply, ContinuousMap.sum_apply]
  have he : ∑ i, ρ i z • f z = f z := by rw [← Finset.sum_smul, hsum, one_smul]
  conv_lhs => arg 1; rhs; rw [← he]
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, ρ i z * (ε/2) := by
      apply Finset.sum_le_sum
      intro i _
      change ‖(ρ i z : ℂ) • f i - ρ i z • f z‖ ≤ _
      rw [Complex.coe_smul]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (ρ.nonneg i z)]
      by_cases hi : ρ i z = 0
      · simp [hi]
      exact mul_le_mul_of_nonneg_left (le_of_lt (show ‖f i - f z‖ < ε/2 from
        hρ i (subset_tsupport _ hi))) (ρ.nonneg i z)
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

lemma LP.expand {f : Circle → E} (hf : LP f) :
    ∃ d : ℕ, ∀ k : ℕ, d ≤ k → ∃ a : ℤ → E,
      ∀ z : Circle, f z = ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), (z : ℂ)^j • a j := by
  induction hf with
  | term i b =>
    refine ⟨i.natAbs, fun k hk => ⟨fun j => if j = i then b else 0, fun z => ?_⟩⟩
    have hi : i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := Finset.mem_Icc.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem i hi (by intro j _ h; simp [h])]
    simp
  | add h g ih ig =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨e,he⟩ := ig
    refine ⟨max d e, fun k hk => ?_⟩
    obtain ⟨a,ha⟩ := hd k (le_trans (le_max_left _ _) hk)
    obtain ⟨b,hb⟩ := he k (le_trans (le_max_right _ _) hk)
    exact ⟨fun j => a j + b j, fun z => by simp only [ha z,hb z,smul_add,Finset.sum_add_distrib]⟩

lemma LP.map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : Circle → E} (hf : LP f) (L : E → F)
    (ha : ∀ x y, L (x+y) = L x + L y) (hs : ∀ (r : ℂ) x, L (r • x) = r • L x) :
    LP (fun z => L (f z)) := by
  induction hf with
  | term i b => simp only [hs]; exact LP.term _ _
  | add h g ih ig => simp only [ha]; exact ih.add ig

lemma LP.sum {ι : Type*} (s : Finset ι) (f : ι → Circle → E) (hf : ∀ i, LP (f i)) :
    LP (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LP.const (0 : E)
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hf i).add ih

variable {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {n : ℕ}
local notation "I" => unitInterval
local notation "M" => Mat A n

omit [CompleteSpace A] in
lemma endpoint {g : Circle → M} (hg : IsLaurentLoop A n g ∨ IsPolynomialLoop A n g) :
    LP g := by
  rcases hg with ⟨d,_,a,rfl⟩ | ⟨d,_,a,rfl⟩
  · exact LP.sum _ (fun j z => (z : ℂ) ^ (j : ℤ) • a j) (fun j => LP.term _ _)
  · exact LP.sum _ (fun j z => (z : ℂ) ^ (j : ℕ) • a j)
      (fun j => by simpa using LP.term (j : ℤ) (a j))


lemma tube {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (x : X) (P : X × Y → Prop) (h : ∀ y, ∀ᶠ p in 𝓝 (x,y), P p) :
    ∀ᶠ a in 𝓝 x, ∀ y, P (a,y) := by
  obtain ⟨u,v,hu,_,hx,hy,hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x)) (isCompact_univ (X := Y))
    (isOpen_interior (s := {p | P p})) (by
      rintro ⟨a,b⟩ ⟨ha,_⟩
      change a = x at ha
      subst a
      exact mem_interior_iff_mem_nhds.mpr (h b))
  exact (hu.eventually_mem (hx (mem_singleton x))).mono fun a ha y =>
    interior_subset (hsub (show (a,y) ∈ u ×ˢ v from ⟨ha,hy (mem_univ y)⟩))

local instance matComplete : @CompleteSpace M Matrix.linftyOpNormedRing.toMetricSpace.toUniformSpace := by
  have he : (Matrix.linftyOpNormedRing (n := Fin n) (α := A)).toMetricSpace.toUniformSpace = Matrix.instUniformSpace _ _ _ := by
    apply UniformSpace.ext
    exact (uniformity_eq_comap_nhds_zero M).trans (uniformity_eq_comap_nhds_zero M).symm
  rw [he]
  infer_instance

omit [NormedAlgebra ℂ A] in
lemma margin {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {g : X → M} (hg : Continuous g) (hu : ∀ z, IsUnit (g z)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z (e : M), ‖e‖ < δ → IsUnit (g z + e) := by
  have ht := tube (0 : M) (fun p : M × X => IsUnit (g p.2 + p.1)) (fun z =>
    ((show Continuous (fun p : M × X => g p.2 + p.1) by fun_prop).tendsto (0,z)).eventually
      (Units.isOpen.eventually_mem (by change IsUnit (g z + 0); simpa using hu z)))
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp ht
  exact ⟨δ,hδ,fun z e he => hb (Metric.mem_ball.mpr (by simpa using he)) z⟩

theorem closeHomotopic : Specs.IndexGeometry.AN10.LaurentApprox.closeHomotopic.{u} := by
  intro A _ _ _ n g hg
  obtain ⟨δ,hδ,hd⟩ := margin hg.1 hg.2.2
  refine ⟨δ,hδ,fun h hh he => ?_⟩
  let H := fun (t : I) (z : Circle) => g z + (t.val : ℂ) • (h z - g z)
  have cg := hg.1
  have ch := hh.1
  refine ⟨H, by unfold Function.uncurry H; fun_prop, ?_, ?_, fun t =>
    ⟨by unfold H; fun_prop, by simp [H,hg.2.1,hh.2.1], fun z => hd z _ ?_⟩⟩
  · funext z; simp [H]
  · funext z; simp [H]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg t.property.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.property.2) (he z)

lemma normalize {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (f : C(Circle,B)) (hf : f 1 = 1) (S : Set C(Circle,B))
    (hs : f ∈ closure S) (ε : ℝ) (hε : 0 < ε) :
    ∃ p ∈ S, ∃ b : B, p 1 * b = 1 ∧ ∀ z, ‖p z * b - f z‖ < ε := by
  let N := fun p : C(Circle,B) => p * ContinuousMap.const Circle (Ring.inverse (p 1))
  have hi : ContinuousAt Ring.inverse (f 1) := by
    rw [hf]; exact NormedRing.inverse_continuousAt (1 : Bˣ)
  have hc : ContinuousAt N f := by
    have ce : Continuous (fun p : C(Circle,B) => p 1) := by fun_prop
    have ci : ContinuousAt (fun p : C(Circle,B) => Ring.inverse (p 1)) f :=
      hi.comp (f := fun p : C(Circle,B) => p 1) ce.continuousAt
    have cc : Continuous (ContinuousMap.const Circle : B → C(Circle,B)) :=
      ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
    exact continuousAt_id.mul (cc.continuousAt.comp ci)
  have he : N f = f := by ext z; simp [N,hf]
  have hu : ∀ᶠ p : C(Circle,B) in 𝓝 f, IsUnit (p 1) :=
    ((show Continuous (fun p : C(Circle,B) => p 1) by fun_prop).tendsto f).eventually
      (Units.isOpen.eventually_mem (by change IsUnit (f 1); simp [hf]))
  have hn : ∀ᶠ p in 𝓝 f, dist (N p) f < ε :=
    hc.eventually (show Metric.ball f ε ∈ 𝓝 (N f) by rw [he]; exact Metric.ball_mem_nhds _ hε)
  obtain ⟨p,hp,hpu,hpn⟩ := (mem_closure_iff_frequently.mp hs |>.and_eventually (hu.and hn)).exists
  refine ⟨p,hp,_,Ring.mul_inverse_cancel _ hpu,fun z => ?_⟩
  rw [← dist_eq_norm]
  exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := N p) (g := f) z) hpn

theorem approximateLoop : Specs.IndexGeometry.AN10.LaurentApprox.approximateLoop.{u} := by
  intro A _ _ _ n g hg ε hε
  obtain ⟨δ,hδ,hd⟩ := closeHomotopic A n g hg
  obtain ⟨r,hr,hm⟩ := margin hg.1 hg.2.2
  let f : C(Circle, Mat A n) := ⟨g,hg.1⟩
  obtain ⟨p,hp,b,hb,he⟩ := normalize f hg.2.1 _ (denseLP f) (min ε (min δ r))
    (lt_min hε (lt_min hδ hr))
  let h := fun z => p z * b
  have hl : IsLoop A n h := by
    refine ⟨p.continuous.mul continuous_const,hb,fun z => ?_⟩
    have hu := hm z (h z - g z) (lt_min_iff.mp (lt_min_iff.mp (he z)).2).2
    simpa using hu
  have lp : LP h := LP.map hp (fun a => a * b) (fun _ _ => add_mul ..)
    (fun _ _ => smul_mul_assoc ..)
  obtain ⟨d,ha⟩ := lp.expand
  obtain ⟨a,ha⟩ := ha d le_rfl
  exact ⟨h,⟨d,hl,a,funext ha⟩,fun z => (lt_min_iff.mp (he z)).1,
    hd h hl (fun z => (lt_min_iff.mp (lt_min_iff.mp (he z)).2).1)⟩

section Family
variable {B : Type u} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
local notation "D" => C(Circle,C(I,B))

omit [CompleteSpace B] in
lemma liftError (f : D) (p : D) (i : I) (w : C(I,ℂ))
    (hf : LP (fun z => f z i)) (hp : LP (E := C(I,B)) p) :
    LP (E := C(I,B)) (fun z => ⟨fun t => w t • (f z i - p z i), by fun_prop⟩) := by
  have hpi := hp.map (fun a => a i) (by intros; rfl) (by intros; rfl)
  have he : LP (fun z => f z i - p z i) := by
    simpa only [neg_one_smul,sub_eq_add_neg] using hf.add (hpi.scale (-1))
  exact he.map (fun x => (⟨fun t => w t • x,by fun_prop⟩ : C(I,B)))
    (by intro x y; ext t; change w t • (x+y) = _; rw [smul_add]; rfl)
    (by intro r x; ext t; change w t • (r • x) = r • w t • x; rw [smul_comm])

omit [CompleteSpace B] in
lemma correct (f : D) (h0 : LP (fun z => f z 0)) (h1 : LP (fun z => f z 1)) :
    f ∈ closure {p : D | LP (E := C(I,B)) p ∧
      (∀ z, p z 0 = f z 0) ∧ ∀ z, p z 1 = f z 1} := by
  let w : C(I,ℂ) := ⟨fun t => t.val,by fun_prop⟩
  let R := fun (p : D) (z : Circle) (t : I) =>
    p z t + (1 - w t) • (f z 0 - p z 0) + w t • (f z 1 - p z 1)
  have cr : Continuous (fun x : (D × Circle) × I => R x.1.1 x.1.2 x.2) := by
    unfold R
    fun_prop
  let T := fun p : D => (⟨fun z => (⟨R p z,by unfold R; fun_prop⟩ : C(I,B)),
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous (fun x : Circle × I => R p x.1 x.2)
      unfold R; fun_prop)⟩ : D)
  have ct : Continuous T := ContinuousMap.continuous_of_continuous_uncurry _
    (ContinuousMap.continuous_of_continuous_uncurry _ cr)
  have ht : T f = f := by ext z t; change R f z t = _; simp [R]
  conv => arg 2; rw [← ht]
  refine map_mem_closure ct (denseLP f) ?_
  intro p hp
  have lp : LP (E := C(I,B)) p := hp
  refine ⟨(lp.add (liftError f p 0 (1-w) h0 lp)).add (liftError f p 1 w h1 lp),?_,?_⟩
  · intro z; change R p z 0 = _; simp [R,w]
  · intro z; change R p z 1 = _; simp [R,w]

lemma family (H : I → Circle → B) (hc : Continuous (Function.uncurry H))
    (hb : ∀ t, H t 1 = 1) (h0 : LP (H 0)) (h1 : LP (H 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (q : I → Circle → B) (d : ℕ) (a : ℤ → C(I,B)),
      Continuous (Function.uncurry q) ∧ q 0 = H 0 ∧ q 1 = H 1 ∧
      (∀ t, q t 1 = 1) ∧ (∀ t z, ‖q t z - H t z‖ < ε) ∧
      ∀ t z, q t z = ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (z : ℂ)^j • a j t := by
  let f : D := (⟨fun x : Circle × I => H x.2 x.1, hc.comp continuous_swap⟩ :
    C(Circle × I,B)).curry
  have hf : f 1 = 1 := ContinuousMap.ext hb
  obtain ⟨p,⟨hp,hp0,hp1⟩,b,hb',he⟩ := normalize f hf _ (correct f h0 h1) ε hε
  have hb0 : b 0 = 1 := by
    have h : p 1 0 * b 0 = 1 := DFunLike.congr_fun hb' 0
    simpa [hp0,hf] using h
  have hb1 : b 1 = 1 := by
    have h : p 1 1 * b 1 = 1 := DFunLike.congr_fun hb' 1
    simpa [hp1,hf] using h
  have lp := hp.map (fun x => x * b) (fun _ _ => add_mul ..) (fun _ _ => smul_mul_assoc ..)
  obtain ⟨d,ha⟩ := lp.expand
  obtain ⟨a,ha⟩ := ha d le_rfl
  refine ⟨fun t z => p z t * b t,d,a,by unfold Function.uncurry; fun_prop,?_,?_,
    fun t => DFunLike.congr_fun hb' t,fun t z => ?_,fun t z => ?_⟩
  · funext z; dsimp only; rw [hp0,hb0,mul_one]; rfl
  · funext z; dsimp only; rw [hp1,hb1,mul_one]; rfl
  · exact lt_of_le_of_lt ((p z * b - f z).norm_coe_le_norm t) (he z)
  · have hh := DFunLike.congr_fun (ha z) t
    rw [ContinuousMap.sum_apply] at hh
    exact hh
end Family

theorem approximateHomotopy : Specs.IndexGeometry.AN10.LaurentApprox.approximateHomotopy.{u} := by
  intro A _ _ _ n g h H hg hh hH ε hε
  have h0 : LP (H 0) := hH.2.1.symm ▸ endpoint hg
  have h1 : LP (H 1) := hH.2.2.1.symm ▸ endpoint hh
  obtain ⟨δ,hδ,hd⟩ := margin hH.1 (fun x => (hH.2.2.2 x.1).2.2 x.2)
  obtain ⟨q,d,a,hc,hq0,hq1,hb,he,ha⟩ :=
    family H hH.1 (fun t => (hH.2.2.2 t).2.1) h0 h1 (min ε δ) (lt_min hε hδ)
  refine ⟨d,fun t j => a j t,fun j => (a j).continuous,?_,?_⟩
  · have eq : (fun t => laurentValue A n d (fun j => a j t)) = q :=
      (funext fun t => funext (ha t)).symm
    rw [eq]
    refine ⟨hc,hq0.trans hH.2.1,hq1.trans hH.2.2.1,fun t =>
      ⟨hc.comp (continuous_const.prodMk continuous_id),hb t,fun z => ?_⟩⟩
    have hu := hd (t,z) (q t z - H t z) (lt_min_iff.mp (he t z)).2
    simpa [Function.uncurry] using hu
  · intro t z
    have eq : q t z = laurentValue A n d (fun j => a j t) z := ha t z
    rw [← eq]
    exact (lt_min_iff.mp (he t z)).1

end IndexGeometry.AN10.LaurentApprox
