import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D03_PROPER
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ClopenExhaustion
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.EscapingTuple
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D03_RUNGE
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_POLYHEDRON
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ChartQuotient
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.SpecificLimits.Basic

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ClopenExhaustion
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D03_RUNGE
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.EscapingTuple
noncomputable section
open TopologicalSpace Topology Filter CategoryTheory TopCat.Presheaf Set
namespace FourVolumes.AN05.ProperTuple
open SectionTopology Runge
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false
variable {X : TopCat.{0}} {A : ComplexSpace X} {n : ℕ}

lemma proper (F : Fin n → GlobalHolomorphic A) (h : GlobalHolomorphic A)
    (R : ℕ → ℝ) (H : ℕ → Set X) (hr : Tendsto R atTop atTop)
    (cover : (⋃ j, interior (H j)) = univ)
    (hc : ∀ j, IsCompact (H j)) (mono : Monotone H)
    (growth : ∀ j x, x ∈ H (j+1) → ‖tupleValue A F x‖ ≤ R j →
      x ∉ H j → (j : ℝ) ≤ ‖globalValue A h x‖ + 2) :
    IsProperMap (fun x => (tupleValue A F x, globalValue A h x)) := by
  have c : Continuous (fun x => (tupleValue A F x, globalValue A h x)) :=
    (continuous_pi fun i => Polyhedron.cont (F i)).prodMk (Polyhedron.cont h)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨c, fun {K} hk => ?_⟩
  obtain ⟨b,hb⟩ := hk.isBounded.exists_norm_le
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hr.eventually (eventually_ge_atTop b)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (b+2))))
  refine (hc N).of_isClosed_subset (hk.isClosed.preimage c) ?_
  intro x hx
  have bound := hb (tupleValue A F x, globalValue A h x) hx
  rw [Prod.norm_def, max_le_iff] at bound
  classical
  have ex : ∃ i, x ∈ H i := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover.symm ▸ mem_univ x : x ∈ ⋃ j, interior (H j))
    exact ⟨i,interior_subset hi⟩
  apply mono (show Nat.find ex ≤ N from ?_) (Nat.find_spec ex)
  by_contra! hn
  have he := Nat.find_spec ex
  generalize eq : Nat.find ex = m at he hn
  cases m with
  | zero => omega
  | succ j =>
    obtain ⟨r,t⟩ := hN j (by omega)
    have g := growth j x he (bound.1.trans r) (Nat.find_min ex (by omega))
    linarith [bound.2]

abbrev res (A : ComplexSpace X) (U : Opens X) (s : GlobalHolomorphic A) :
    Scalars A.ring U := A.ring.obj.map (homOfLE (show U ≤ ⊤ from le_top)).op s

lemma splitSection (U V : Opens X) (d : Disjoint (U : Set X) V)
    (a b : GlobalHolomorphic A) :
    ∃ s : Scalars A.ring (U ⊔ V),
      (∀ x (h : x ∈ U ⊔ V), x ∈ U → germ A.ring.obj _ x h s = globalGerm A a x) ∧
      (∀ x (h : x ∈ U ⊔ V), x ∈ V → germ A.ring.obj _ x h s = globalGerm A b x) := by
  let W : Bool → Opens X := fun i => if i then U else V
  let t : ∀ i, Scalars A.ring (W i) := fun i => res A (W i) (if i then a else b)
  have l (i) : W i ≤ U ⊔ V := by cases i <;> simp [W]
  have c : U ⊔ V ≤ iSup W := sup_le (le_iSup W true) (le_iSup W false)
  have compat : IsCompatible A.ring.obj W t := by
    intro i j
    apply section_ext A.ring
    intro x hx
    cases i <;> cases j
    · rfl
    · exact (disjoint_left.mp d hx.2 hx.1).elim
    · exact (disjoint_left.mp d hx.1 hx.2).elim
    · rfl
  obtain ⟨s,hs,_⟩ := TopCat.Sheaf.existsUnique_gluing' (C := RingCat) A.ring W _ (fun i => homOfLE (l i)) c t compat
  have e (i) (x) (hx : x ∈ W i) :
      germ A.ring.obj _ x (l i hx) s = globalGerm A (if i then a else b) x := by
    rw [← germ_res_apply A.ring.obj (homOfLE (l i)) x hx s, hs i]
    unfold t res
    rw [germ_res_apply]
    rfl
  exact ⟨s,fun x _ h => e true x h,fun x _ h => e false x h⟩

lemma localEq {U : Opens X} {s : Scalars A.ring U} {a : GlobalHolomorphic A}
    (x : U) (e : germ A.ring.obj U x.val x.property s = globalGerm A a x.val) :
    localValue A U s x = globalValue A a x.val := by
  unfold localValue globalValue
  simp only [e]

/-- Approximate the next partial sum directly on the two components. -/
lemma step (run : approximationType) (stein : IsStein A)
    (H G : Set X) (hc : IsCompact H) (gc : IsCompact G) (d : Disjoint H G)
    (conv : H ∪ G = A.holomorphicHull (H ∪ G))
    (a : GlobalHolomorphic A) (j : ℕ) :
    ∃ p : ℕ → GlobalHolomorphic A,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        (∀ x ∈ H, dist (globalValue A a x) (globalValue A (p k) x) < ε) ∧
        (∀ x ∈ G, dist (j : ℂ) (globalValue A (p k) x) < ε)) ∧
      ∀ L : Opens X, closure (L : Set X) ⊆ H →
        letI := canonical A (O A) L
        Tendsto (fun k => restrict (O A) (show L ≤ ⊤ from le_top) (p k)) atTop
          (𝓝 (restrict (O A) (show L ≤ ⊤ from le_top) a)) := by
  let _ := A.hausdorff
  obtain ⟨U,V,u,v,hu,hv,dd⟩ := SeparatedNhds.of_isCompact_isCompact hc gc d
  let W : Opens X := (⟨U,u⟩ : Opens X) ⊔ ⟨V,v⟩
  obtain ⟨s,sa,sb⟩ := splitSection ⟨U,u⟩ ⟨V,v⟩ dd a (A.scalar ⊤ j)
  have sub : H ∪ G ⊆ W := union_subset_union hu hv
  obtain ⟨Z,_,_,p,hz,_,zw,_,_,unif,lim,_⟩ :=
    run A stein _ (hc.union gc) conv W sub s
  refine ⟨p,fun ε he => ?_,fun L hl => ?_⟩
  · filter_upwards [unif ε he] with k hk
    constructor
    · intro x hx
      have m := sub (Or.inl hx)
      rw [dist_comm, dist_eq_norm, ← localEq (A := A) (U := W) ⟨x,m⟩ (sa x m (hu hx))]
      exact hk ⟨x,m⟩ (Or.inl hx)
    · intro x hx
      have m := sub (Or.inr hx)
      obtain ⟨v',e,ec,_⟩ := Polyhedron.residue A x
      have val : localValue A W s ⟨x,m⟩ = (j : ℂ) :=
        (localEq _ (sb x m (hv hx))).trans ((e _).trans (ec _))
      rw [dist_comm,dist_eq_norm,← val]
      exact hk ⟨x,m⟩ (Or.inr hx)
  · have l : L ≤ W := fun x hx => sub (Or.inl (hl (subset_closure hx)))
    have e : restrict (O A) l s = restrict (O A) (show L ≤ ⊤ from le_top) a := by
      change A.ring.obj.map (homOfLE l).op s = res A L a
      apply section_ext A.ring
      intro x hx
      unfold res
      rw [germ_res_apply,germ_res_apply]
      exact sa x _ (hu (hl (subset_closure hx)))
    rw [← e]
    exact lim L (hc.of_isClosed_subset isClosed_closure hl) (hl.trans (subset_union_left.trans hz)) l

abbrev S (A : ComplexSpace X) (U : Opens X) := Sections (O A) U
abbrev r (A : ComplexSpace X) (U : Opens X) := restrict (O A) (show U ≤ ⊤ from le_top)

lemma growth {f : ℕ → ℂ} {a : ℂ} (j : ℕ) (hf : Tendsto f atTop (𝓝 a))
    (hj : dist (j : ℂ) (f (j+1)) < 1 / 2 / 2 ^ j)
    (step' : ∀ i ≥ j+1, dist (f i) (f (i+1)) < 1 / 2 / 2 ^ i) :
    (j : ℝ) ≤ ‖a‖ + 2 := by
  have D : dist (f (0+(j+1))) a ≤ 1 := by
    apply dist_le_of_le_geometric_two_of_tendsto₀ _ ((tendsto_add_atTop_iff_nat (j+1)).mpr hf)
    intro k
    rw [show k+1+(j+1) = k+(j+1)+1 by omega]
    exact (step' _ (by omega)).le.trans (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))
  rw [zero_add] at D
  have small : (1:ℝ) / 2 / 2 ^ j ≤ 1 := by
    exact (div_le_self (by norm_num) (one_le_pow₀ (by norm_num))).trans (by norm_num)
  have h := dist_triangle (j : ℂ) a 0
  rw [dist_zero_right, dist_zero_right, Complex.norm_natCast] at h
  linarith [dist_triangle (j : ℂ) (f (j+1)) a]

def budget (j : ℕ) : ℝ := 1 / 2 / 2 ^ j

/-- Assemble a section by checking a germ predicate with unique solutions. -/
lemma assemble (A : ComplexSpace X) (U : Opens X)
    (P : ∀ x : X, analyticStalk A.ring x → Prop)
    (uniq : ∀ x ∈ U, ∀ a b, P x a → P x b → a = b)
    (loc : ∀ x : U, ∃ (V : Opens X) (_ : x.val ∈ V) (_ : V ≤ U) (s : Scalars A.ring V),
      ∀ y : V, P y.val (germ A.ring.obj V y.val y.property s)) :
    ∃ s : Scalars A.ring U, ∀ x : U, P x.val (germ A.ring.obj U x.val x.property s) := by
  choose V m l s hs using loc
  have cov : U ≤ iSup V := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,m ⟨x,hx⟩⟩
  have c : IsCompatible A.ring.obj V s := by
    intro i j
    apply section_ext A.ring
    intro x hx
    rw [germ_res_apply,germ_res_apply]
    exact uniq x (l i hx.1) _ _ (hs i ⟨x,hx.1⟩) (hs j ⟨x,hx.2⟩)
  obtain ⟨t,ht,_⟩ := TopCat.Sheaf.existsUnique_gluing' (C := RingCat) A.ring V U
    (fun i => homOfLE (l i)) cov s c
  refine ⟨t,fun x => ?_⟩
  rw [← germ_res_apply A.ring.obj (homOfLE (l x)) x.val (m x) t,ht x]
  exact hs x ⟨_,m x⟩

/-- A coordinate polydisc over U and a smaller open set B with compact closure
inside the polydisc. We control representatives on the closure of B. -/
structure Window (A : ComplexSpace X) (U : Opens X) where
  dim : ℕ
  e : AnalyticChart A.toLocalComplexSheaf dim
  D : Opens (Cn dim)
  disk : ∃ a r, (D : Set (Cn dim)) = polydisc a r
  inside : D ≤ e.ambient
  W : Opens X
  small : W ≤ U
  sub : W ≤ e.domain
  cut : ∀ z : e.domain, z.val ∈ W ↔ e.coord z ∈ D
  B : Opens (Cn dim)
  compact : IsCompact (closure (B : Set (Cn dim)))
  inc : closure (B : Set (Cn dim)) ⊆ D

variable {U : Opens X}

def Window.core (w : Window A U) : Set X :=
  Subtype.val '' (w.e.coord ⁻¹' (w.B : Set _))

lemma Window.op (w : Window A U) : IsOpen w.core :=
  w.e.domain.isOpen.isOpenMap_subtype_val _ (w.B.isOpen.preimage w.e.embedding.continuous)

lemma windowAt (A : ComplexSpace X) (U : Opens X) (x : U) :
    ∃ w : Window A U, x.val ∈ w.core := by
  obtain ⟨n,e,hx⟩ := A.cover x.val
  let y : e.domain := ⟨x.val,hx⟩
  obtain ⟨V,o,h⟩ := e.embedding.isInducing.isOpen_iff.mp
    (U.isOpen.preimage (continuous_subtype_val (p := fun z => z ∈ e.domain)))
  have hy : e.coord y ∈ V := show y ∈ e.coord ⁻¹' V by rw [h]; exact x.property
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp (o.inter e.ambient.isOpen)
    (e.coord y) ⟨hy,e.inside y⟩
  let D : Opens (Cn n) := ⟨Metric.ball (e.coord y) r,Metric.isOpen_ball⟩
  let W : Opens X := ⟨Subtype.val '' (e.coord ⁻¹' (D : Set _)),
    e.domain.isOpen.isOpenMap_subtype_val _ (D.isOpen.preimage e.embedding.continuous)⟩
  obtain ⟨s,hs,k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (D.isOpen.mem_nhds (show e.coord y ∈ D from Metric.mem_ball_self hr))
  let B : Opens (Cn n) := ⟨Metric.ball (e.coord y) s,Metric.isOpen_ball⟩
  have b : closure (B : Set _) ⊆ Metric.closedBall (e.coord y) s :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  refine ⟨⟨n,e,D,⟨e.coord y,⟨fun _ => r,fun _ => hr⟩,?_⟩,fun _ hz => (sub hz).2,
    W,?_,?_,?_,B,(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure b,b.trans k⟩,
    y,Metric.mem_ball_self hs,rfl⟩
  · ext z
    exact Metric.mem_ball.trans (by rw [dist_eq_norm]; exact pi_norm_lt_iff hr)
  · rintro _ ⟨z,hz,rfl⟩
    have m : z ∈ e.coord ⁻¹' V := (sub hz).1
    rw [h] at m
    exact m
  · rintro _ ⟨z,_,rfl⟩
    exact z.property
  · intro z
    exact Subtype.val_injective.mem_set_image

namespace Window
variable (w : Window A U)
abbrev point (y : w.W) : w.e.domain := ⟨y.val,w.sub y.property⟩
lemma mem (y : w.W) : w.e.coord (w.point y) ∈ w.D :=
  (w.cut _).mp y.property

lemma project (f : Cn w.dim → ℂ) (hf : HolomorphicOn f w.D) :
    ∃ s : Scalars A.ring w.W, ∀ y : w.W, germ A.ring.obj w.W y.val y.property s =
      w.e.proj (w.point y) (ambientGerm f w.D.isOpen hf _ (w.mem y)) := by
  let t (y : w.W) := w.e.proj (w.point y) (ambientGerm f w.D.isOpen hf _ (w.mem y))
  obtain ⟨s,hs⟩ := assemble A w.W (fun x a => ∀ h : x ∈ w.W, a = t ⟨x,h⟩)
    (fun x h a b ha hb => (ha h).trans (hb h).symm) (by
      intro x
      obtain ⟨V,l,s,hx,H⟩ := w.e.sections w.D f hf (w.point x) (w.mem x)
      refine ⟨V ⊓ w.W,⟨hx,x.property⟩,inf_le_right,
        A.ring.obj.map (homOfLE (show V ⊓ w.W ≤ V from inf_le_left)).op s,?_⟩
      intro y hy
      rw [germ_res_apply]
      exact (H ⟨_,y.property.1⟩).choose_spec)
  exact ⟨s,fun y => hs y y.property⟩

abbrev rep (f : Cn w.dim → ℂ) (hf : HolomorphicOn f w.D) (y : w.W) :=
  w.e.proj (w.point y) (ambientGerm f w.D.isOpen hf _ (w.mem y))

def Small (ε : ℝ) (a b : Scalars A.ring w.W) : Prop :=
  ∃ (g : Cn w.dim → ℂ) (hg : HolomorphicOn g w.D),
    (∀ z ∈ closure (w.B : Set _), ‖g z‖ < ε) ∧
    ∀ y : w.W, w.rep g hg y = germ A.ring.obj w.W y.val y.property b -
      germ A.ring.obj w.W y.val y.property a

lemma selfSmall (ε : ℝ) (he : 0 < ε) (a : Scalars A.ring w.W) : w.Small ε a a := by
  refine ⟨fun _ => 0,(holomorphicIff w.D.isOpen).mpr (by fun_prop),
    fun _ _ => by simpa using he,fun y => ?_⟩
  rw [sub_self]
  exact map_zero (w.e.proj (w.point y))

def coeffRep (a : Coeff w.D) := a.property.choose
lemma coeffH (a : Coeff w.D) : HolomorphicOn (w.coeffRep a) w.D :=
  a.property.choose_spec.1
lemma coeffE (a : Coeff w.D) (x : w.D) : w.coeffRep a x.val = a.val x :=
  a.property.choose_spec.2 x

def q (a : Coeff w.D) := (w.project _ (w.coeffH a)).choose

lemma qGerm (a : Coeff w.D) (g : Cn w.dim → ℂ) (hg : HolomorphicOn g w.D)
    (h : ∀ x : w.D, g x.val = a.val x) (y : w.W) :
    germ A.ring.obj w.W y.val y.property (w.q a) = w.rep g hg y := by
  refine ((w.project _ (w.coeffH a)).choose_spec y).trans ?_
  apply congrArg (w.e.proj (w.point y))
  apply Subtype.ext
  exact Germ.coe_eq.mpr (w.D.isOpen.eventually_mem (w.mem y) |>.mono fun z hz =>
    (w.coeffE a ⟨z,hz⟩).trans (h ⟨z,hz⟩).symm)

def patch : Patch A (O A) where
  dim := w.dim
  e := w.e
  D := w.D
  disk := w.disk
  inside := w.inside
  W := w.W
  sub := w.sub
  cut := w.cut
  q := w.q
  germs := w.qGerm
  rank := 1
  row := fun _ => (1 : Scalars A.ring w.W)
  gen := by
    intro V l t x hx
    refine ⟨V,le_rfl,hx,fun _ => (t : Scalars A.ring V),?_⟩
    rw [familyMap,Fintype.linearCombination_apply,Fin.sum_univ_one]
    let v : Scalars A.ring V := t
    change v * A.ring.obj.map (homOfLE l).op 1 =
      A.ring.obj.map (𝟙 (Opposite.op V)) t
    rw [map_one,mul_one,CategoryTheory.Functor.map_id]
    rfl

lemma liftEq (a : Fin 1 → Coeff w.D) : w.patch.lift a = w.q (a 0) := by
  unfold Patch.lift
  change (∑ i : Fin 1, w.q (a i) * (1 : Scalars A.ring w.W)) = _
  rw [Fin.sum_univ_one,mul_one]

/-- Openness for the quotient topology can be tested before projection.
Given a lift g of the difference at a, use b - a + g for nearby b.
This argument requires no global lifting theorem for sections on the patch. -/
lemma openSmall (ε : ℝ) (s : Scalars A.ring w.W) :
    @IsOpen _ w.patch.space {b | w.Small ε s b} := by
  apply isOpen_coinduced.mpr
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  change Fin 1 → Coeff w.D at a
  change w.Small ε s (w.patch.lift a) at ha
  rw [w.liftEq] at ha
  obtain ⟨g,hg,bd,eq⟩ := ha
  let K := (Subtype.val : w.D → Cn w.dim) ⁻¹' closure (w.B : Set _)
  have kc : IsCompact K := by
    unfold K
    rw [IsEmbedding.subtypeVal.isCompact_iff,image_preimage_eq_of_subset]
    · exact w.compact
    · rw [Subtype.range_coe]
      exact w.inc
  let G : C(↥w.D,ℂ) := ⟨fun z => g z.val,
    (powerDifferentiable hg).continuousOn.comp_continuous continuous_subtype_val
      (fun z => z.property)⟩
  have ca : Continuous (fun b : Fin 1 → Coeff w.D => (b 0).val - (a 0).val + G) := by
    have h : Continuous (fun b : Fin 1 → Coeff w.D => b 0) := continuous_apply _
    exact ((continuous_subtype_val.comp h).sub continuous_const).add continuous_const
  have ev := (ca.tendsto a).eventually (ContinuousMap.eventually_mapsTo kc
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := ε)) (by
      simp only [sub_self,zero_add]
      intro z hz
      exact Metric.mem_ball.mpr (by rw [dist_zero_right]; exact bd _ hz)))
  filter_upwards [ev] with b hb
  change Fin 1 → Coeff w.D at b
  change w.Small ε s (w.patch.lift b)
  rw [w.liftEq]
  let f := fun z => w.coeffRep (b 0) z - w.coeffRep (a 0) z + g z
  have hf : HolomorphicOn f w.D := (holomorphicIff w.D.isOpen).mpr
    (((powerDifferentiable (w.coeffH (b 0))).sub
      (powerDifferentiable (w.coeffH (a 0)))).add (powerDifferentiable hg))
  refine ⟨f,hf,fun z hz => ?_,fun y => ?_⟩
  · let x : w.D := ⟨z,w.inc hz⟩
    have h := Metric.mem_ball.mp (hb (show x ∈ K from hz))
    rw [dist_zero_right] at h
    change ‖w.coeffRep (b 0) x.val - w.coeffRep (a 0) x.val + g z‖ < ε
    rw [w.coeffE,w.coeffE]
    exact h
  · have E : w.rep f hf y = w.rep _ (w.coeffH (b 0)) y - w.rep _ (w.coeffH (a 0)) y +
        w.rep g hg y := by
      unfold rep
      rw [← map_sub,← map_add]
      rfl
    rw [E,eq y,← w.qGerm _ _ _ (w.coeffE (b 0)),← w.qGerm _ _ _ (w.coeffE (a 0))]
    abel

lemma eventuallySmall (a : GlobalHolomorphic A) (p : ℕ → GlobalHolomorphic A)
    (h : letI := canonical A (O A) U
         Tendsto (fun j => r A U (p j)) atTop (𝓝 (r A U a)))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, w.Small ε (res A w.W a) (res A w.W (p k)) := by
  let P : On A (O A) U := ⟨w.patch,w.small⟩
  let _ := canonical A (O A) U
  let _ : TopologicalSpace (Sections (O A) w.W) := w.patch.space
  have c : Continuous (restrict (O A) w.small) :=
    continuous_iInf_dom (i := P) continuous_induced_dom
  have e (b : GlobalHolomorphic A) : restrict (O A) w.small (r A U b) = res A w.W b :=
    ((O A).val.map_comp_apply (homOfLE (show U ≤ ⊤ from le_top)).op (homOfLE w.small).op b).symm
  have t := (c.tendsto _).comp h
  rw [e] at t
  let _ := w.patch.space
  filter_upwards [t.eventually ((w.openSmall ε _).eventually_mem (w.selfSmall ε he _))] with k hk
  rw [← e (p k)]
  exact hk
end Window

abbrev Chart (A : ComplexSpace X) (n : ℕ) := AnalyticChart A.toLocalComplexSheaf n

def Converges (u : ℕ → GlobalHolomorphic A) (e : Chart A n) (x : e.domain)
    (t : analyticStalk A.ring x.val) : Prop :=
  ∃ (V : Opens (Cn n)) (hx : e.coord x ∈ V) (F : ℕ → Cn n → ℂ) (f : Cn n → ℂ)
    (H : ∀ k, HolomorphicOn (F k) V) (h : HolomorphicOn f V),
    TendstoUniformlyOn F f atTop V ∧
    (∀ᶠ k in atTop, e.proj x (ambientGerm (F k) V.isOpen (H k) _ hx) =
      globalGerm A (u k) x.val) ∧ e.proj x (ambientGerm f V.isOpen h _ hx) = t

def GermLimit (u : ℕ → GlobalHolomorphic A) (x : X) (t : analyticStalk A.ring x) :=
  ∃ (n : ℕ) (e : Chart A n) (h : x ∈ e.domain), Converges u e ⟨x,h⟩ t

variable {u : ℕ → GlobalHolomorphic A}

lemma chartChange {m : ℕ} (e : Chart A n) (x : e.domain) (d : Chart A m)
    (l : x.val ∈ d.domain) (t : analyticStalk A.ring x.val)
    (ht : Converges u d ⟨x.val,l⟩ t) : Converges u e x t := by
  obtain ⟨D,hd,F,f,H,h,lim,seq,eq⟩ := ht
  obtain ⟨V,g,hx,_,hg,_,rel⟩ := ChartQuotient.coordinates A e d x l
  obtain ⟨_,ex,E⟩ := rel x hx
  have dg := (holomorphicMapIff hg.1).mp hg
  let W : Opens (Cn n) := ⟨V ∩ g ⁻¹' (D : Set _),
    dg.continuousOn.isOpen_inter_preimage hg.1 D.isOpen⟩
  have hw : e.coord x ∈ W := ⟨hx,show g (e.coord x) ∈ D by rw [ex]; exact hd⟩
  have comp (a : Cn m → ℂ) (ha : HolomorphicOn a D) : HolomorphicOn (a ∘ g) W :=
    (holomorphicIff W.isOpen).mpr ((powerDifferentiable ha).comp
      (dg.mono inter_subset_left) (fun _ hz => hz.2))
  have same (a : Cn m → ℂ) (ha : HolomorphicOn a D) :
      e.proj x (ambientGerm (a ∘ g) W.isOpen (comp a ha) _ hw) =
        d.proj ⟨x.val,l⟩ (ambientGerm a D.isOpen ha _ hd) := by
    obtain ⟨b,hb,hp⟩ := E a (ambientGerm a D.isOpen ha _ hd) rfl
    exact (congrArg (e.proj x) (Subtype.ext hb.symm)).trans hp
  refine ⟨W,hw,fun k => F k ∘ g,f ∘ g,fun k => comp _ (H k),comp _ h,
    (lim.comp g).mono inter_subset_right,?_,(same _ h).trans eq⟩
  exact seq.mono fun k hk => (same _ (H k)).trans hk

/-- Two sequences representing the same eventual germs have limit difference
in the chart ideal. This retains the nilpotent information of the sections. -/
lemma sameChart (e : Chart A n) (x : e.domain) (a b : analyticStalk A.ring x.val)
    (A₁ : Converges u e x a) (A₂ : Converges u e x b) : a = b := by
  obtain ⟨V,hv,F,f,H,h,L,S,rfl⟩ := A₁
  obtain ⟨W,hw,G,g,K,k,M,T,rfl⟩ := A₂
  obtain ⟨N,hN⟩ := eventually_atTop.1 (S.and T)
  let I := RingHom.ker (e.proj x)
  let J : Submodule (germRing (e.coord x)) (Fin 1 → germRing (e.coord x)) :=
    Submodule.pi univ (fun _ => I)
  let D := V ⊓ W
  have hd : e.coord x ∈ D := ⟨hv,hw⟩
  have hu : TendstoUniformlyOn (fun i => F (i+N) - G (i+N)) (f-g) atTop D := by
    rw [Metric.tendstoUniformlyOn_iff] at L M ⊢
    intro ε he
    filter_upwards [(tendsto_add_atTop_nat N).eventually
        ((L _ (half_pos he)).and (M _ (half_pos he)))] with i hi z hz
    have H' := (add_lt_add (hi.1 z hz.1) (hi.2 z hz.2)).trans_eq (add_halves ε)
    simp only [dist_eq_norm,Pi.sub_apply] at H' ⊢
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans_lt H'
  have rel (i : ℕ) : ∃ v ∈ J, ∀ j, ((F (i+N) - G (i+N) : Cn n → ℂ) :
      Germ (𝓝 (e.coord x)) ℂ) = (v j).val := by
    refine ⟨fun _ => ambientGerm (F (i+N)) V.isOpen (H _) _ hv -
      ambientGerm (G (i+N)) W.isOpen (K _) _ hw,Submodule.mem_pi.mpr ?_,fun _ => rfl⟩
    intro j _
    apply RingHom.mem_ker.mpr
    rw [map_sub,(hN (i+N) (by omega)).1,(hN (i+N) (by omega)).2,sub_self]
  obtain ⟨_,v,m,E⟩ := closedGerms (p := atTop) J
    (fun i _ => F (i+N) - G (i+N)) (fun _ => f-g) D.isOpen hd
    (fun i _ => (holomorphicIff D.isOpen).mpr
      (((powerDifferentiable (H _)).mono inter_subset_left).sub
        ((powerDifferentiable (K _)).mono inter_subset_right))) rel (fun _ => hu)
  · have mem := (Submodule.mem_pi.mp m) 0 (mem_univ _)
    have eq : v 0 = ambientGerm f V.isOpen h _ hv - ambientGerm g W.isOpen k _ hw :=
      Subtype.ext (E 0).symm
    change e.proj x (v 0) = 0 at mem
    rwa [eq,map_sub,sub_eq_zero] at mem

lemma uniqueLimit (x : X) (a b : analyticStalk A.ring x) (ha : GermLimit u x a)
    (hb : GermLimit u x b) : a = b := by
  obtain ⟨_,e,h,l⟩ := ha
  obtain ⟨_,d,k,r⟩ := hb
  exact sameChart e ⟨x,h⟩ a b l (chartChange e ⟨x,h⟩ d k b r)

lemma values {x : X} {a : GlobalHolomorphic A}
    (ha : GermLimit u x (globalGerm A a x)) :
    Tendsto (fun k => globalValue A (u k) x) atTop (𝓝 (globalValue A a x)) := by
  obtain ⟨_,e,hx,V,hv,F,f,H,h,L,S,E⟩ := ha
  let z : e.domain := ⟨x,hx⟩
  have b : globalValue A a x = f (e.coord z) := Polyhedron.value e z a _ E
  rw [b]
  exact (L.tendsto_at hv).congr' (S.mono fun k hk => (Polyhedron.value e z (u k) _ hk).symm)

def LocallyConverges (u : ℕ → GlobalHolomorphic A) (x : X) :=
  ∃ (V : Opens X) (_ : x ∈ V) (s : Scalars A.ring V),
    ∀ y : V, GermLimit u y.val (germ A.ring.obj V y.val y.property s)

lemma glue (hu : ∀ x, LocallyConverges u x) :
    ∃ a : GlobalHolomorphic A, ∀ x, Tendsto (fun k => globalValue A (u k) x) atTop
      (𝓝 (globalValue A a x)) := by
  obtain ⟨a,ha⟩ := assemble A ⊤ (GermLimit u) (fun x _ => uniqueLimit x) (by
    intro x
    obtain ⟨V,m,s,hs⟩ := hu x.val
    exact ⟨V,m,le_top,s,hs⟩)
  exact ⟨a,fun x => values (ha ⟨x,trivial⟩)⟩

/-- Sum lifts of successive differences on B. Only the initial term u N
requires a further local choice of representative. -/
lemma Window.localLimit (w : Window A U) (N : ℕ)
    (small : ∀ j ≥ N, w.Small (budget j) (res A w.W (u j)) (res A w.W (u (j+1))))
    (x : X) (hx : x ∈ w.core) : LocallyConverges u x := by
  obtain ⟨z,hz,rfl⟩ := hx
  change w.e.coord z ∈ w.B at hz
  have zw := (w.cut z).mpr (w.inc (subset_closure hz))
  choose g hg bd eq using fun k : ℕ => small (k+N) (by omega)
  have us : TendstoUniformlyOn (fun k t => ∑ i ∈ Finset.range k, g i t)
      (fun t => ∑' i, g i t) atTop w.B := by
    apply tendstoUniformlyOn_tsum_nat (summable_geometric_two' 1)
    intro i t ht
    exact (bd i t (subset_closure ht)).le.trans (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))
  obtain ⟨V,b,hb,W,l,_,hw,rep⟩ := SpaceCharts.sectionExtension w.e z ⊤ trivial (u N)
  let D := V ⊓ w.B
  have dz : w.e.coord z ∈ D := ⟨(rep ⟨_,hw⟩).choose,hz⟩
  have sub : (D : Set (Cn w.dim)) ⊆ w.D := fun t (h : t ∈ D) => w.inc (subset_closure h.2)
  let F (k : ℕ) (t : Cn w.dim) := b t + ∑ i ∈ Finset.range k, g i t
  let f (t : Cn w.dim) := b t + ∑' i, g i t
  have H (k : ℕ) : HolomorphicOn (F k) D := by
    apply (holomorphicIff D.isOpen).mpr
    exact ((powerDifferentiable hb).mono inter_subset_left).add
      (DifferentiableOn.fun_sum fun i _ => (powerDifferentiable (hg i)).mono sub)
  have lim : TendstoUniformlyOn F f atTop D := by
    rw [Metric.tendstoUniformlyOn_iff] at us ⊢
    intro ε he
    filter_upwards [us ε he] with k hk t ht
    simpa only [F,f,dist_add_left] using hk t ht.2
  have hf : HolomorphicOn f D := (holomorphicLimit D.isOpen H
    (fun _ _ => (lim.comp Subtype.val).mono (fun t _ => t.property))).1
  obtain ⟨T,r,s,ht,hs⟩ := w.e.sections D f hf z dz
  let L := (T ⊓ W) ⊓ w.W
  have i : L ≤ T := inf_le_left.trans inf_le_left
  refine ⟨L,⟨⟨ht,hw⟩,zw⟩,A.ring.obj.map (homOfLE i).op s,fun y => ?_⟩
  rw [germ_res_apply]
  let p : w.e.domain := ⟨y.val,r y.property.1.1⟩
  obtain ⟨hy,ey⟩ := hs ⟨y.val,y.property.1.1⟩
  have part (k : ℕ) : w.e.proj p (ambientGerm (F k) D.isOpen (H k) _ hy) =
      globalGerm A (u (k+N)) y.val := by
    induction k with
    | zero =>
      obtain ⟨m,h⟩ := rep ⟨y.val,y.property.1.2⟩
      rw [zero_add]
      refine Eq.trans ?_ h.symm
      apply congrArg (w.e.proj p)
      apply Subtype.ext
      exact congrArg (fun q : Cn w.dim → ℂ => (q : Germ (𝓝 (w.e.coord p)) ℂ))
        (show F 0 = b by funext t; simp [F])
    | succ k ih =>
      have ae : ambientGerm (F (k+1)) D.isOpen (H _) _ hy =
          ambientGerm (F k) D.isOpen (H _) _ hy + ambientGerm (g k) w.D.isOpen (hg k) _ (sub hy) := by
        apply Subtype.ext
        have h : F (k+1) = F k + g k := by
          funext t
          simp [F,Finset.sum_range_succ,add_assoc]
        exact congrArg (fun q : Cn w.dim → ℂ => (q : Germ (𝓝 (w.e.coord p)) ℂ)) h
      rw [ae,map_add,ih]
      have eg := eq k ⟨y.val,y.property.2⟩
      unfold res at eg
      rw [germ_res_apply,germ_res_apply] at eg
      change w.e.proj p (ambientGerm (g k) w.D.isOpen (hg k) _ (sub hy)) =
        globalGerm A (u (k+N+1)) y.val - globalGerm A (u (k+N)) y.val at eg
      rw [eg,show k+1+N = k+N+1 by omega,add_sub_cancel]
  refine ⟨_,w.e,p.property,D,hy,fun k => F (k-N),f,fun k => H _,hf,?_,?_,ey.symm⟩
  · exact fun v hv => (tendsto_sub_atTop_nat N).eventually (lim v hv)
  · filter_upwards [eventually_ge_atTop N] with k hk
    exact (part (k-N)).trans (by rw [Nat.sub_add_cancel hk])

/-- Finitely many compact subsets of coordinate charts suffice at each stage. -/
lemma controls (A : ComplexSpace X) (K : Set X) (hc : IsCompact K)
    (U : Opens X) (sub : K ⊆ U) :
    ∃ Q : ℕ → GlobalHolomorphic A → GlobalHolomorphic A → Prop,
      (∀ j a (p : ℕ → GlobalHolomorphic A),
        (letI := canonical A (O A) U
         Tendsto (fun k => r A U (p k)) atTop (𝓝 (r A U a))) →
        ∀ᶠ k in atTop, Q j a (p k)) ∧
      ∀ N (u : ℕ → GlobalHolomorphic A), (∀ j ≥ N, Q j (u j) (u (j+1))) →
        ∀ x ∈ K, LocallyConverges u x := by
  choose w hw using fun x : K => windowAt A U ⟨x.val,sub x.property⟩
  obtain ⟨I,hI⟩ := hc.elim_finite_subcover (fun x => (w x).core) (fun x => (w x).op)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hw ⟨x,hx⟩⟩)
  refine ⟨fun j a b => ∀ i ∈ I, (w i).Small (budget j) (res A (w i).W a) (res A (w i).W b),
    fun j a p h => ?_,fun N u h x hx => ?_⟩
  · exact (eventually_all_finset I).mpr fun i _ =>
      (w i).eventuallySmall a p h _ (by unfold budget; positivity)
  · obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hI hx)
    exact (w i).localLimit N (fun j hj => h j hj i hi) x hx'

/-- AN-05 Proposition 9.7, conditional on the exhaustion, Runge approximation
and the escaping tuple. -/
theorem construction
    (cl : ClopenExhaustion.existenceType) (run : approximationType)
    (esc : Expected.escapingTuple) : Expected.properTuple := by
  intro X A n stein hn dim
  let _ := A.hausdorff
  obtain ⟨F,discr,comp⟩ := esc A stein hn dim
  obtain ⟨R,H,_,_,hr,cov,data⟩ := cl A stein dim F (fun r _ x _ => comp r x)
  let L : ℕ → Opens X := fun i => ⟨interior (H i),isOpen_interior⟩
  let G := fun j => (H (j+1) ∩ {x | ‖tupleValue A F x‖ ≤ R j}) \ H j
  have mono : Monotone H :=
    monotone_nat_of_le_succ fun j => (data j).2.2.1.trans interior_subset
  choose Q near conv using fun i =>
    controls A (H i) (data i).1 (L (i+1)) (data i).2.2.1
  have next (j : ℕ) (a : GlobalHolomorphic A) :
      ∃ b : GlobalHolomorphic A,
        (∀ x ∈ H j, dist (globalValue A a x) (globalValue A b x) < budget j) ∧
        (∀ x ∈ G j, dist (j : ℂ) (globalValue A b x) < budget j) ∧
        ∀ i < j, Q i j a b := by
    obtain ⟨hc,_,_,_,_,_,dc,gc,d,eq⟩ := data j
    have hull : H j ∪ G j = A.holomorphicHull (H j ∪ G j) := by
      unfold G
      exact eq.symm.trans (dc.trans (congrArg A.holomorphicHull eq))
    obtain ⟨p,hp,lim⟩ := step run stein _ _ hc gc d hull a j
    have ev : ∀ᶠ k in atTop, ∀ i : Fin j, Q i j a (p k) := by
      apply eventually_all.mpr
      intro i
      have s : closure (L (i+1) : Set X) ⊆ H j :=
        (closure_minimal interior_subset (data (i+1)).1.isClosed).trans (mono i.isLt)
      exact near i j a p (lim _ s)
    obtain ⟨k,⟨h,g⟩,q⟩ := ((hp (budget j) (by unfold budget; positivity)).and ev).exists
    exact ⟨p k,h,g,fun i hi => q ⟨i,hi⟩⟩
  choose b hb using next
  let u : ℕ → GlobalHolomorphic A := Nat.rec 0 b
  have cv (x : X) : ∃ i, x ∈ L i :=
    mem_iUnion.mp (show x ∈ ⋃ j, interior (H j) by rw [cov]; trivial)
  obtain ⟨h,hh⟩ := glue (u := u) (by
    intro x
    obtain ⟨i,hi⟩ := cv x
    exact conv i (i+1) u (fun j hj => (hb j (u j)).2.2 i hj) x (interior_subset hi))
  refine ⟨F,h,discr,proper F h R H hr cov (fun j => (data j).1) mono ?_⟩
  intro j x hx he hn'
  exact growth j (hh x) ((hb j (u j)).2.1 x ⟨⟨hx,he⟩,hn'⟩)
    (fun i hi => (hb i (u i)).1 x (mono hi hx))

end FourVolumes.AN05.ProperTuple

theorem _root_.«FourVolumes».«AN05».«properTuple» : _root_.«FourVolumes».«AN05».«Expected».«properTuple» :=
  @_root_.«FourVolumes».«AN05».«ProperTuple».«construction» (@_root_.«FourVolumes».«AN05».«ClopenExhaustion».«existence») (@_root_.«FourVolumes».«AN05».«Runge».«approximation») (@_root_.«FourVolumes».«AN05».«escapingTuple»)
