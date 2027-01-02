import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativeCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OpenCoreArcs
import Mathlib.Analysis.Convex.Contractible
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Boundary
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransverseHomotopy

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Set Filter IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.OpenCoreArcs
set_option maxHeartbeats 1200000

section
open NormalMapSpec
open SmoothManifolds in
lemma boundary_iff (M : Manifold) (y : M) :
    y ∈ bd M ↔ y ∈ intrinsicBoundary M.presentation := by
  have hr : range M.model = ModelData.modelSet M.dim M.kind :=
    Set.ext fun p => ⟨by rintro ⟨q,rfl⟩; rw [M.inclusion]; exact q.property,
      fun h => ⟨⟨p,h⟩,M.inclusion _⟩⟩
  rw [intrinsicBoundary_iff_chart _ (chartAt _ y) (M.compatible (chart_mem_atlas _ y))
    y (mem_chart_source _ _), mem_modelFace_iff_not_mem_interior]
  change M.model.IsBoundaryPoint y ↔ _
  rw [← not_iff_not, ← M.model.isInteriorPoint_iff_not_isBoundaryPoint, not_not]
  change M.model (chartAt _ y y) ∈ interior (range M.model) ↔ _
  rw [hr,M.inclusion]

end

section
variable {m : ℕ}

/-- Images to avoid need no immersion or closedness assumption. The dimension
is that of the parametrization (allowing redundant coordinates). -/
structure Obstacle (M : Manifold) (d : ℕ) where
  V : Type
  [norm : NormedAddCommGroup V]
  [linear : NormedSpace ℝ V]
  [finite : FiniteDimensional ℝ V]
  dim : d + Module.finrank ℝ V < M.dim
  U : TopologicalSpace.Opens V
  g : U → M
  smooth : ContMDiff 𝓘(ℝ,V) M.model ∞ g

attribute [instance] Obstacle.norm Obstacle.linear Obstacle.finite

section Avoid
open MultiJet JetSpec MeasureTheory JointTopology.DJetTest
open private coincidence_local from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet
variable {M : Manifold} {Q : Fin m → Manifold}
  {F : MapsAt Q M false} {K : Fixed Q false} (S : System F K 2)

def hits (i : Fin m) (B : Set M) : Set S.Params :=
  {p | p ∈ interior {p | S.Good p} ∧ ∃ x : Q i, (0,x) ∉ K i ∧ S.vary p i (0,x) ∈ B}

private lemma dim_obstruction {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] (L R : U →L[ℝ] JetSpec.E M)
    (hd : Module.finrank ℝ U < M.dim) :
    ¬ ∀ w : JetSpec.E M, ∃ v : U, L v - R v = w := by
  intro h
  have he := LinearMap.finrank_le_finrank_of_surjective
    (show Function.Surjective (L-R).toLinearMap from h)
  simp only [JetSpec.E,Module.finrank_pi,Fintype.card_fin] at he
  exact hd.not_ge he

theorem hits_null (rel : Relative K) (i : Fin m) (B : Obstacle M (Q i).dim) :
    volume (coord S.Params '' hits S i (range B.g)) = 0 := by
  let X := Q i
  let Z := X.carrier × ↥B.U
  let I := X.model.prod 𝓘(ℝ,B.V)
  let f := fun w : S.Params × Z => S.vary w.1 i (0,w.2.1)
  let g := fun z : Z => B.g z.2
  let A : Set (S.Params × Z) :=
    {w | w.1 ∈ interior {p | S.Good p} ∧ (0,w.2.1) ∉ K i ∧ f w = g w.2}
  have sub : coord S.Params '' hits S i (range B.g) ⊆ (coord S.Params ∘ Prod.fst) '' A := by
    rintro _ ⟨p,⟨hp,x,hx,y,hy⟩,rfl⟩
    exact ⟨(p,x,y),⟨hp,hx,hy.symm⟩,rfl⟩
  apply measure_mono_null sub
  apply exceptional_null
  rintro ⟨p,x,y⟩ ⟨hp,hx,he⟩
  have ht : (0 : JetSpec.Time false) ∈ cube false := ⟨le_rfl,fun j => Fin.elim0 j⟩
  have hi : (x,y) ∈ I.interior Z := by
    unfold I Z
    rw [ModelWithCorners.interior_prod,show 𝓘(ℝ,B.V).interior (↥B.U) = univ from ModelWithCorners.interior_eq_univ]
    exact ⟨(X.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
      (fun h => hx ((rel i).2 0 ht x (Or.inl h))),trivial⟩
  let r := fun w : S.Params × Z => (w.1,(0 : JetSpec.Time false),w.2.1)
  have dr : ContMDiff (𝓘(ℝ,S.Params).prod I)
      (𝓘(ℝ,S.Params).prod (slabModel false X)) ∞ r :=
    contMDiff_fst.prodMk (contMDiff_const.prodMk (contMDiff_fst.comp contMDiff_snd))
  have near := (dr.continuous.tendsto (p,x,y)).eventually
    (S.smooth_at_free rel i (0,x) hx ht hp)
  apply coincidence_local I f g A p (x,y) hi he
    (near.mono fun w hw => hw.comp (f := r) w (dr w)) (B.smooth.comp contMDiff_snd)
    (S.submersive i (0,x) hx ht (interior_subset hp))
  filter_upwards with w
  intro hw
  let L : JetSpec.E X × B.V →L[ℝ] JetSpec.E M :=
    mfderiv I M.model (fun z => f (w.1,z)) w.2
  let R : JetSpec.E X × B.V →L[ℝ] JetSpec.E M := mfderiv I M.model g w.2
  exact ⟨hw.2.2,dim_obstruction (M := M) L R (by
    rw [Module.finrank_prod,show Module.finrank ℝ (JetSpec.E X) = X.dim by simp [JetSpec.E]]
    exact B.dim)⟩


include S in
/-- Select one perturbation for all multijet and avoidance tests together. -/
lemma generic [∀ i, CompactSpace (Q i)] (had : Admissible F) (rel : Relative K)
    {ι : Type} [Countable ι] (B : ∀ i, ι → Obstacle M (Q i).dim) :
    ∃ G : ℝ → MapsAt Q M false, G 0 = F ∧
      (∀ i, Continuous (fun p : ℝ × Q i => G p.1 i (0,p.2))) ∧
      (∀ a, Admissible (G a) ∧ Stationary K F (G a)) ∧
      ∃ a, General K 2 (G a) ∧
        ∀ i x, (0,x) ∉ K i → ∀ l, G a i (0,x) ∉ range (B i l).g := by
  let s : Fin 0 → PositionSpec.Stratum M := Fin.elim0
  let N := ⋃ j : TestIndex m 0 2, (coord S.Params ∘ Prod.fst) '' S.exceptional s j
  let T := ⋃ i, ⋃ l, coord S.Params '' hits S i (range (B i l).g)
  have hn : volume N = 0 := by
    apply measure_iUnion_null
    rintro (⟨k,i,R,l⟩|⟨i,j⟩)
    · exact Incidence.multi_null S rel (Incidence.branches S) s k i R l
    · exact Fin.elim0 j
  have ht : volume T = 0 := measure_iUnion_null fun i =>
    measure_iUnion_null fun l => hits_null S rel i (B i l)
  obtain ⟨p,hp⟩ := regular_ray (D := S.Params) (N ∪ T) (measure_union_null hn ht)
  obtain ⟨c,dc,hc,ec⟩ := S.short_ray p
  have h0 : c 0 = 0 := by rw [ec.eq_of_nhds,zero_smul]
  have good : ∀ᶠ a in 𝓝 (0:ℝ), c a ∈ interior {p | S.Good p} :=
    (dc.continuous.tendsto 0).eventually (by
      rw [h0]
      exact isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr S.good_near))
  obtain ⟨a,hbad,he,hgood⟩ := (hp.and_eventually
    ((ec.and good).filter_mono nhdsWithin_le_nhds)).exists
  have avoid : coord S.Params (c a) ∉ N ∪ T := by rw [he]; exact hbad
  refine ⟨fun t => S.vary (c t),by change S.vary (c 0) = F; rw [h0,S.start],?_,
    fun t => ⟨S.admissible (hc t),S.stationary had _ (hc t)⟩,a,?_,?_⟩
  · intro i
    exact (S.smooth_vary i).continuousOn.comp_continuous
      ((dc.continuous.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
      (fun w => ⟨hc w.1,⟨le_rfl,fun j => Fin.elim0 j⟩,trivial⟩)
  · refine (regular_of_no_failures s K S.vary (qmax := 2) (c a) ?_).1
    intro j x hx
    exact avoid (Or.inl (mem_iUnion.mpr ⟨j,(c a,x),⟨hx,hgood⟩,rfl⟩))
  · intro i x hx l e
    exact avoid (Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨l,c a,⟨hgood,x,hx,e⟩,rfl⟩⟩))

end Avoid

section Position
open JetSpec
variable {P M : Manifold} {ι : Type} [Countable ι]

/-- Relative general position for the compact portions in the interior.
The obstacles may also include the open continuations of the straight end segments. -/
theorem perturbInterior [CompactSpace P] (hd : 2 * P.dim < M.dim)
    (B : ι → Obstacle M P.dim)
    (f : Fin m → P → M) (C : Fin m → Set P)
    (hf : ∀ i, GEO12.Smooth P M (f i)) (hi : ∀ i x, f i x ∈ M.model.interior M)
    (hc : ∀ i, IsClosed (C i)) (hb : ∀ i, P.model.boundary P ⊆ C i)
    (him : ∀ i x, x ∈ C i → Function.Injective (mfderiv P.model M.model (f i) x))
    (hin : InjOn (fun p : Fin m × P => f p.1 p.2) {p | p.2 ∈ C p.1}) :
    ∃ H : Fin m → unitInterval × P → M, (∀ i, Continuous (H i)) ∧
      (∀ i x, H i (0,x) = f i x) ∧ (∀ i t x, x ∈ C i → H i (t,x) = f i x) ∧
      (∀ i t x, H i (t,x) ∈ M.model.interior M) ∧
      (∀ i, GEO12.Embedding P M (fun x => H i (1,x))) ∧
      Function.Injective (fun p : Fin m × P => H p.1 (1,p.2)) ∧
      ∀ i x, x ∉ C i → ∀ j, H i (1,x) ∉ range (B j).g := by
  let Q : Fin m → Manifold := fun _ => P
  let F : MapsAt Q M false := fun i z => f i z.2
  let K : Fixed Q false := fun i => Prod.snd ⁻¹' C i
  have cu : cube false = univ := Set.eq_univ_of_forall fun _ =>
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have hz : (0 : JetSpec.Time false) ∈ cube false := by rw [cu]; trivial
  have had : Admissible F := fun i =>
    ⟨((hf i).comp contMDiff_snd).contMDiffOn,fun _ _ => ⟨hf i,hi i⟩⟩
  have rel : Relative K := by
    intro i
    refine ⟨(hc i).preimage continuous_snd,fun t _ x h => hb i ?_⟩
    simpa [Q,cu] using h
  obtain ⟨S⟩ := MultiJet.system_exists had rel 2
  obtain ⟨G,h0,hsm,hg,a,hga,hsa⟩ := generic S had rel (fun _ => B)
  have hfix (b : ℝ) (i : Fin m) (x : P) (hx : x ∈ C i) : G b i (0,x) = f i x :=
    (hg b).2 i |>.1 (show (0,x) ∈ K i from hx)
  have imm (i) (x : Q i) (hx : (0,x) ∈ K i) : Function.Injective (spatial (G a) 0 i x) := by
    rw [((hg a).2 i).2 _ hz x hx |>.1]
    exact him i x hx
  have inj : InjOn (fun p : Σ i, Q i => G a p.1 (0,p.2)) {p | (0,p.2) ∈ K p.1} := by
    rintro ⟨i,x⟩ hx ⟨j,y⟩ hy e
    change G a i (0,x) = G a j (0,y) at e
    rw [hfix _ i x hx,hfix _ j y hy] at e
    exact congrArg (fun p : Fin m × P => (⟨p.1,p.2⟩ : Σ i, Q i))
      (hin (x₁ := (i,x)) (x₂ := (j,y)) hx hy e)
  obtain ⟨hem,hjoint⟩ := MultiJet.embedding m Q M (G a) K (hg a).1 hga (fun _ => hd) imm inj
  let H := fun i (p : unitInterval × P) => G (p.1.val * a) i (0,p.2)
  have hend (i) (x : P) : H i (1,x) = G a i (0,x) := by
    change G ((1:ℝ) * a) i _ = _
    rw [one_mul]
  refine ⟨H,?_,?_,fun i t x hx => hfix _ i x hx,
    fun i t x => (((hg (t.val*a)).1 i).2 _ hz).2 x,?_,?_,?_⟩
  · intro i
    exact (hsm i).comp ((continuous_fst.subtype_val.mul continuous_const).prodMk continuous_snd)
  · intro i x
    change G ((0:ℝ) * a) i _ = _
    rw [zero_mul,h0]
  · intro i
    simp_rw [hend]
    exact hem i
  · rintro ⟨i,x⟩ ⟨j,y⟩ e
    simp only [hend] at e
    exact congrArg (fun p : Σ i, Q i => ((p.1,p.2) : Fin m × P))
      (hjoint (a₁ := ⟨i,x⟩) (a₂ := ⟨j,y⟩) e)
  · intro i x hx j
    rw [hend]
    exact hsa i x hx j
end Position

namespace Segment
open SmoothManifolds.TransverseHomotopyData SmoothManifolds.TransverseHomotopy

abbrev T : Manifold := Collars.fromAtlas (Collars.lastModel 0) (Collars.lastModel_val 0)
  intervalAtlas intervalAtlas_isContDiffAtlas

instance : CompactSpace T.carrier := inferInstanceAs (CompactSpace unitInterval)

def val (t : T) : ℝ := (show unitInterval from t).val
def clip : ℝ → T := Set.projIcc 0 1 zero_le_one

theorem clip_cont : Continuous clip := continuous_projIcc

theorem bounds (x : T) : val x ∈ Icc (0:ℝ) 1 := (show unitInterval from x).property

theorem val_clip {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : val (clip s) = s := by
  change (projIcc 0 1 zero_le_one s).val = s
  simp [projIcc_of_mem _ hs]

theorem val_inj : Function.Injective val := fun _ _ h => Subtype.ext h

theorem boundary (x : T) (h : x ∈ T.model.boundary T) : val x = 0 ∨ val x = 1 := by
  have hi := (boundary_iff T x).mp h
  by_cases hx : val x = 1
  · exact Or.inr hx
  left
  exact (Collars.fromAtlas_boundary (Collars.lastModel 0) (Collars.lastModel_val 0)
    intervalAtlas intervalAtlas_isContDiffAtlas (e := intervalLeftChart)
    (by simp [intervalAtlas]) (x := x) ((bounds x).2.lt_of_ne hx)).mp hi

theorem chart (x : T) :
    (extChartAt T.model x : T → Fin 1 → ℝ) = (fun y _ => val y) ∨
    (extChartAt T.model x : T → Fin 1 → ℝ) = (fun y _ => 1 - val y) := by
  let c := chartAt (SmoothManifolds.ModelData.ModelSpace T.dim T.kind) x
  have hc : c ∈ intervalAtlas := chart_mem_atlas (SmoothManifolds.ModelData.ModelSpace T.dim T.kind) x
  have he : (extChartAt T.model x : T → Fin 1 → ℝ) = fun y => (c y).val :=
    funext fun y => T.inclusion _
  rw [he]
  have hh : c = intervalLeftChart ∨ c = intervalRightChart := by
    exact hc
  rcases hh with h|h
  · left; rw [h]; rfl
  · right; rw [h]; rfl

theorem val_smooth : ContMDiff T.model 𝓘(ℝ,ℝ) ∞ val := by
  intro x
  have h : ContMDiffAt T.model 𝓘(ℝ,Fin 1 → ℝ) ∞ (fun y => @id (Fin 1 → ℝ) (extChartAt T.model x y)) x :=
    contMDiffAt_extChartAt (I := T.model) (x := x) (n := ∞)
  have a := ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).contMDiff _).comp x h
  rcases chart x with he|he
  · rw [he] at a
    exact a
  · rw [he] at a
    change ContMDiffAt T.model 𝓘(ℝ,ℝ) ∞ (fun y => 1 - val y) x at a
    have h' := (show ContMDiffAt T.model 𝓘(ℝ,ℝ) ∞ (fun _ => (1:ℝ)) x from contMDiffAt_const).sub a
    simpa only [sub_sub_cancel] using h'

theorem val_rank (x : T) : Function.Injective (mfderiv T.model 𝓘(ℝ,ℝ) val x) := by
  obtain ⟨g,hg,he⟩ : ∃ g : ℝ → Fin 1 → ℝ, ContDiff ℝ ∞ g ∧
      g ∘ val = (extChartAt T.model x : T → Fin 1 → ℝ) := by
    rcases chart x with h|h
    · exact ⟨fun t _ => t,by fun_prop,h.symm⟩
    · exact ⟨fun t _ => 1 - t,by fun_prop,h.symm⟩
  have h := mfderiv_comp x (hg.contMDiff.mdifferentiable (by simp) (val x))
    (val_smooth.mdifferentiable (by simp) x)
  rw [he] at h
  erw [mfderiv_extChartAt_self] at h
  intro v w e
  exact (DFunLike.congr_fun h v).trans ((congrArg (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Fin 1 → ℝ) g (val x)) e).trans
    (DFunLike.congr_fun h w).symm)

theorem clip_smooth {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    ContMDiffAt 𝓘(ℝ,ℝ) T.model ∞ clip s := by
  refine contMDiffAt_iff_target.mpr ⟨clip_cont.continuousAt,?_⟩
  have h : val ∘ clip =ᶠ[𝓝 s] id :=
    (isOpen_Ioo.eventually_mem hs).mono fun _ h => val_clip (Ioo_subset_Icc_self h)
  rcases chart (clip s) with he|he
  · rw [he]
    apply (show ContDiff ℝ ∞ (fun t : ℝ => fun _ : Fin 1 => t) by fun_prop).contMDiff.contMDiffAt.congr_of_eventuallyEq
    exact h.mono fun _ e => funext fun _ => e
  · rw [he]
    apply (show ContDiff ℝ ∞ (fun t : ℝ => fun _ : Fin 1 => 1-t) by fun_prop).contMDiff.contMDiffAt.congr_of_eventuallyEq
    exact h.mono fun _ e => funext fun _ => congrArg (fun v : ℝ => 1-v) e

end Segment

def GoodAt (M : Manifold) (f : ℝ → M) (s : ℝ) : Prop :=
  ContMDiffAt 𝓘(ℝ,ℝ) M.model ∞ f s ∧ Function.Injective (mfderiv 𝓘(ℝ,ℝ) M.model f s)

lemma GoodAt.congr {M : Manifold} {f g : ℝ → M} {s : ℝ} (hf : GoodAt M f s)
    (h : g =ᶠ[𝓝 s] f) : GoodAt M g s := by
  refine ⟨hf.1.congr_of_eventuallyEq h,?_⟩
  rw [h.mfderiv_eq]
  exact (tangentSpaceCast _ _ _).injective.comp hf.2

namespace Segment

def time (x : T) := (6 * val x + 1) / 8
def index (s : ℝ) : T := clip ((8*s-1)/6)

lemma time_inj : Function.Injective time := by
  intro x y h
  apply val_inj
  unfold time at h
  linarith

lemma time_bounds (x : T) : time x ∈ Icc (1/8:ℝ) (7/8) := by
  unfold time
  constructor <;> linarith [(bounds x).1,(bounds x).2]

lemma time_index {s : ℝ} (h : s ∈ Icc (1/8:ℝ) (7/8)) : time (index s) = s := by
  unfold time index
  rw [val_clip (by constructor <;> linarith [h.1,h.2])]
  ring

lemma index_cont : Continuous index := clip_cont.comp (by fun_prop : Continuous (fun s : ℝ => (8*s-1)/6))

lemma time_smooth : ContMDiff T.model 𝓘(ℝ,ℝ) ∞ time := by
  exact (show ContDiff ℝ ∞ (fun s : ℝ => (6*s+1)/8) by fun_prop).contMDiff.comp val_smooth

lemma time_rank (x : T) : Function.Injective (mfderiv T.model 𝓘(ℝ,ℝ) time x) := by
  let r := fun s : ℝ => (8*s-1)/6
  have h : r ∘ time = val := funext fun y => by simp only [Function.comp_apply,r,time]; ring
  have dr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  have eq := mfderiv_comp x (dr.contMDiff.mdifferentiable (by simp) (time x))
    (time_smooth.mdifferentiable (by simp) x)
  rw [h] at eq
  apply Function.Injective.of_comp (f := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) r (time x))
  change Function.Injective ((mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) r (time x)).comp
    (mfderiv T.model 𝓘(ℝ,ℝ) time x))
  rw [← eq]
  exact val_rank x

lemma index_smooth {s : ℝ} (hs : s ∈ Ioo (1/8:ℝ) (7/8)) :
    ContMDiffAt 𝓘(ℝ,ℝ) T.model ∞ index s :=
  (clip_smooth (s := (8*s-1)/6) (by constructor <;> linarith [hs.1,hs.2])).comp s
    ((show ContDiff ℝ ∞ (fun t : ℝ => (8*t-1)/6) by fun_prop).contMDiff s)

lemma index_rank {s : ℝ} (hs : s ∈ Ioo (1/8:ℝ) (7/8)) :
    Function.Injective (mfderiv 𝓘(ℝ,ℝ) T.model index s) := by
  have he : time ∘ index =ᶠ[𝓝 s] id :=
    (isOpen_Ioo.eventually_mem hs).mono fun _ h => time_index (Ioo_subset_Icc_self h)
  have h := mfderiv_comp s (time_smooth.mdifferentiable (by simp) (index s))
    ((index_smooth hs).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,he.fderiv_eq,fderiv_id] at h
  intro v w e
  exact (DFunLike.congr_fun h v).trans ((congrArg (mfderiv T.model 𝓘(ℝ,ℝ) time (index s)) e).trans
    (DFunLike.congr_fun h w).symm)

lemma restrict_rank {M : Manifold} {f : ℝ → M} {x : T} (h : GoodAt M f (time x)) :
    Function.Injective (mfderiv T.model M.model (f ∘ time) x) := by
  rw [mfderiv_comp x (h.1.mdifferentiableAt (by simp)) (time_smooth.mdifferentiable (by simp) x)]
  exact h.2.comp (time_rank x)

lemma pull_rank {M : Manifold} {f : T → M} {s : ℝ} (hs : s ∈ Ioo (1/8:ℝ) (7/8))
    (h : GEO12.Embedding T M f) : GoodAt M (f ∘ index) s := by
  refine ⟨(h.1.1 _).comp s (index_smooth hs),?_⟩
  rw [mfderiv_comp s (h.1.1.mdifferentiable (by simp) _) ((index_smooth hs).mdifferentiableAt (by simp))]
  exact (h.1.2 _).comp (index_rank hs)

end Segment

namespace Segment
variable {M : Manifold}

def collar : Set T := {x | time x ≤ 3/16 ∨ 13/16 ≤ time x}
def larger : Set T := {x | time x ≤ 7/32 ∨ 3/4 ≤ time x}
def ends : Set ℝ := Ico 0 (1/4) ∪ Ioc (1/2) 1

lemma collar_closed : IsClosed collar :=
  (isClosed_le time_smooth.continuous continuous_const).union
    (isClosed_le continuous_const time_smooth.continuous)

lemma collar_boundary : T.model.boundary T ⊆ collar := by
  intro x hx
  change time x ≤ 3/16 ∨ 13/16 ≤ time x
  unfold time
  rcases boundary x hx with h|h <;> rw [h] <;> norm_num

lemma collar_ends {x : T} (hx : x ∈ collar) : time x ∈ ends := by
  have h := time_bounds x
  rcases hx with hx|hx
  · exact Or.inl ⟨by linarith [h.1],by linarith⟩
  · exact Or.inr ⟨by linarith,by linarith [h.2]⟩

lemma smoothMiddle (f : ℝ → M) (hc : Continuous f)
    (hi : ∀ s ∈ Ioo (0:ℝ) 1, f s ∈ M.model.interior M)
    (hr : ∀ s ∈ Ioo (0:ℝ) 1, s ∈ ends → GoodAt M f s) :
    ∃ g : T → M, GEO12.Smooth T M g ∧
      (∀ x, g x ∈ M.model.interior M) ∧
      (∀ x ∈ collar, Function.Injective (mfderiv T.model M.model g x)) ∧
      ∃ H : unitInterval × T → M, Continuous H ∧ (∀ x, H (0,x) = f (time x)) ∧
        (∀ x, H (1,x) = g x) ∧ ∀ t x, x ∈ collar → H (t,x) = f (time x) := by
  have bounds' (x : T) : time x ∈ Ioo (0:ℝ) 1 := by
    have h := time_bounds x
    constructor <;> linarith [h.1,h.2]
  have hL : IsClosed larger := (isClosed_le time_smooth.continuous continuous_const).union
    (isClosed_le continuous_const time_smooth.continuous)
  let D : Set T := {x | time x < 1/4 ∨ 1/2 < time x}
  have hD : IsOpen D := (isOpen_lt time_smooth.continuous continuous_const).union
    (isOpen_lt continuous_const time_smooth.continuous)
  have hsub : larger ⊆ D := by
    intro x h
    rcases h with h|h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have sm : ContMDiffOn T.model M.model ∞ (f ∘ time) D := by
    intro x hx
    have h : time x ∈ ends := Or.imp (fun h => ⟨(bounds' x).1.le,h⟩)
      (fun h => ⟨h,(bounds' x).2.le⟩) hx
    exact ((hr _ (bounds' x) h).1.comp x (time_smooth x)).contMDiffWithinAt
  obtain ⟨H,⟨hcont,h0,hfix,hint⟩,hs⟩ := Position.smoothing T M (f ∘ time) larger
    (univ ×ˢ M.model.interior M) (hc.comp time_smooth.continuous) hL ⟨D,hD,hsub,sm⟩
    (isOpen_univ.prod (M.model.isOpen_interior (n := ∞) (by simp))) (fun x => ⟨trivial,hi _ (bounds' x)⟩)
  have hn (x : T) (hx : x ∈ collar) : larger ∈ 𝓝 x := by
    rcases hx with hx|hx
    · filter_upwards [(isOpen_lt time_smooth.continuous (continuous_const (y := (7/32:ℝ)))).mem_nhds
        (x := x) (by change time x < 7/32; linarith)] with y hy
      exact Or.inl (le_of_lt hy)
    · filter_upwards [(isOpen_lt (continuous_const (y := (3/4:ℝ))) time_smooth.continuous).mem_nhds
        (x := x) (by change 3/4 < time x; linarith)] with y hy
      exact Or.inr (le_of_lt hy)
  refine ⟨_,hs,fun x => (hint 1 x).2,?_,H,hcont,h0,fun _ => rfl,
    fun t x hx => hfix t x (mem_of_mem_nhds (hn x hx))⟩
  intro x hx
  have eq : (fun y => H (1,y)) =ᶠ[𝓝 x] f ∘ time :=
    Filter.eventuallyEq_of_mem (hn x hx) (hfix 1)
  rw [eq.mfderiv_eq]
  exact (tangentSpaceCast _ _ _).injective.comp
    (restrict_rank (hr _ (bounds' x) (collar_ends hx)))

end Segment

namespace Segment

def frozen (s : ℝ) := s ≤ 3/16 ∨ 13/16 ≤ s
def cut := Ioo (1/8:ℝ) (7/8)

lemma active {s : ℝ} (h : ¬ frozen s) : s ∈ cut := by
  unfold frozen at h
  push Not at h
  constructor <;> linarith [h.1,h.2]

lemma near_frozen {s : ℝ} (h : s ∉ cut) : ∀ᶠ t in 𝓝 s, frozen t := by
  by_cases hs : s ≤ 1/8
  · filter_upwards [gt_mem_nhds (show s < 3/16 by linarith)] with t ht
    exact Or.inl (le_of_lt ht)
  · have ht : 7/8 ≤ s := le_of_not_gt fun h' => h ⟨lt_of_not_ge hs,h'⟩
    filter_upwards [lt_mem_nhds (show 13/16 < s by linarith)] with t h'
    exact Or.inr (le_of_lt h')

lemma frozen_ends {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (h : frozen s) : s ∈ ends := by
  rcases h with h|h
  · exact Or.inl ⟨hs.1,by linarith⟩
  · exact Or.inr ⟨by linarith,hs.2⟩

variable {M : Manifold} {ι : Type}

def merge (f : ℝ → M) (H : unitInterval × T → M) (w : unitInterval × ℝ) :=
  if w.2 ∈ cut then H (w.1,index w.2) else f w.2

lemma merge_fixed {f : ℝ → M} {H : unitInterval × T → M}
    (hf : ∀ t x, x ∈ collar → H (t,x) = f (time x))
    (t : unitInterval) {s : ℝ} (hs : frozen s) : merge (M := M) f H (t,s) = f s := by
  unfold merge
  split
  · rename_i h
    have he := time_index (Ioo_subset_Icc_self (show s ∈ cut from h))
    have hc : index s ∈ collar := by
      change frozen (time (index s))
      rwa [he]
    exact (hf _ _ hc).trans (congrArg f he)
  · rfl

lemma merge_cont {f : ℝ → M} {H : unitInterval × T → M}
    (hc : Continuous f) (hH : Continuous H)
    (hf : ∀ t x, x ∈ collar → H (t,x) = f (time x)) :
    Continuous (merge (M := M) f H) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  by_cases h : w.2 ∈ cut
  · apply (hH.comp (continuous_fst.prodMk (index_cont.comp continuous_snd))).continuousAt.congr
    filter_upwards [continuous_snd.continuousAt (isOpen_Ioo.mem_nhds h)] with y hy
    exact (ite_eq_left (show y.2 ∈ cut from hy)).symm
  · apply (hc.comp continuous_snd).continuousAt.congr
    filter_upwards [(continuous_snd.tendsto w).eventually (near_frozen h)] with y hy
    exact (merge_fixed (M := M) hf _ hy).symm

lemma improve [Countable ι] (hd : 2 * T.dim < M.dim)
    (B : ι → Obstacle M T.dim) (f : Fin m → ℝ → M)
    (hc : ∀ i, Continuous (f i))
    (hi : ∀ i s, s ∈ Ioo (0:ℝ) 1 → f i s ∈ M.model.interior M)
    (hr : ∀ i s, s ∈ Ioo (0:ℝ) 1 → s ∈ ends → GoodAt M (f i) s)
    (hin : InjOn (fun z : Fin m × ℝ => f z.1 z.2) {z | z.2 ∈ ends})
    (cover : ∀ i s, s ∈ ends → f i s ∈ M.model.interior M → ∃ l, f i s ∈ range (B l).g) :
    ∃ G : Fin m → unitInterval × ℝ → M,
      (∀ i, Continuous (G i)) ∧ (∀ i s, G i (0,s) = f i s) ∧
      (∀ i t s, frozen s → G i (t,s) = f i s) ∧
      (∀ i s, s ∈ Ioo (0:ℝ) 1 → G i (1,s) ∈ M.model.interior M ∧
        GoodAt M (fun t => G i (1,t)) s) ∧
      (∀ i s, ¬ frozen s → ∀ l, G i (1,s) ∉ range (B l).g) ∧
      InjOn (fun z : Fin m × ℝ => G z.1 (1,z.2)) {z | z.2 ∈ Icc (0:ℝ) 1} := by
  choose g hsm hg hder H hH h0 h1 hfix using fun i =>
    smoothMiddle (M := M) (f i) (hc i) (hi i) (hr i)
  have hgf (i x) (hx : x ∈ collar) : g i x = f i (time x) :=
    (h1 i x).symm.trans (hfix i 1 x hx)
  have gi : InjOn (fun p : Fin m × T => g p.1 p.2) {p | p.2 ∈ collar} := by
    rintro ⟨i,x⟩ hx ⟨j,y⟩ hy he
    change g i x = g j y at he
    rw [hgf i x hx,hgf j y hy] at he
    have eq := hin (x₁ := (i,time x)) (x₂ := (j,time y)) (collar_ends hx) (collar_ends hy) he
    exact Prod.ext (congrArg (fun p : Fin m × ℝ => p.1) eq) (time_inj (congrArg Prod.snd eq))
  obtain ⟨J,hJ,j0,jf,ji,je,jj,ja⟩ := perturbInterior (P := T) hd B g (fun _ => collar)
    hsm hg (fun _ => collar_closed) (fun _ => collar_boundary) hder gi
  let L (i) : C(T.carrier,M) := ⟨f i ∘ time,(hc i).comp time_smooth.continuous⟩
  let D (i) : C(T.carrier,M) := ⟨g i,(hsm i).continuous⟩
  let E (i) : C(T.carrier,M) := ⟨fun x => J i (1,x),(je i).2.continuous⟩
  let A (i) : (L i).HomotopyRel (D i) collar :=
    ⟨⟨⟨H i,hH i⟩,h0 i,h1 i⟩,fun t x h => hfix i t x h⟩
  let A' (i) : (D i).HomotopyRel (E i) collar :=
    ⟨⟨⟨J i,hJ i⟩,j0 i,fun _ => rfl⟩,fun t x h => jf i t x h⟩
  let K (i) := ContinuousMap.HomotopyRel.trans (A i) (A' i)
  let G (i) := merge (M := M) (f i) (K i)
  have fixed (i t s) (h : frozen s) : G i (t,s) = f i s :=
    merge_fixed (M := M) (H := K i) (fun t _ h => (K i).eq_fst t h) t h
  have inside (i s) (h : s ∈ cut) : G i (1,s) = J i (1,index s) := by
    change (if s ∈ cut then K i (1,index s) else _) = _
    rw [ite_eq_left h]
    exact (K i).apply_one _
  have av (i s) (h : ¬ frozen s) (l) : G i (1,s) ∉ range (B l).g := by
    have ht := active h
    rw [inside _ _ ht]
    apply ja
    change ¬ frozen (time (index s))
    rwa [time_index (Ioo_subset_Icc_self ht)]
  have off (i s) (h : ¬ frozen s) (j t) (ht : t ∈ ends) : G i (1,s) ≠ f j t := by
    intro e
    have he : f j t ∈ M.model.interior M := by
      rw [← e,inside _ _ (active h)]
      exact ji _ _ _
    obtain ⟨l,hl⟩ := cover j t ht he
    exact av i s h l (e.symm ▸ hl)
  refine ⟨G,fun i => merge_cont (M := M) (H := K i) (hc i) (K i).continuous
    (fun t _ h => (K i).eq_fst t h),?_,fixed,?_,av,?_⟩
  · intro i s
    by_cases h : s ∈ cut
    · change (if s ∈ cut then K i (0,index s) else _) = _
      rw [ite_eq_left h]
      exact ((K i).apply_zero _).trans (congrArg (f i) (time_index (Ioo_subset_Icc_self h)))
    · exact fixed _ _ _ ((near_frozen h).self_of_nhds)
  · intro i s hs
    by_cases h : s ∈ cut
    · refine ⟨by rw [inside i s h]; exact ji _ _ _,(pull_rank h (je i)).congr ?_⟩
      exact (isOpen_Ioo.eventually_mem h).mono fun t ht => inside i t ht
    · have hf : frozen s := (near_frozen h).self_of_nhds
      refine ⟨by rw [fixed _ _ _ hf]; exact hi i s hs,
        (hr i s hs (frozen_ends (Ioo_subset_Icc_self hs) hf)).congr ?_⟩
      exact (near_frozen h).mono fun t ht => fixed i 1 t ht
  · rintro ⟨i,s⟩ hs ⟨j,t⟩ ht e
    change G i (1,s) = G j (1,t) at e
    by_cases a : frozen s
    · rw [fixed _ _ _ a] at e
      by_cases b : frozen t
      · rw [fixed _ _ _ b] at e
        exact hin (frozen_ends hs a) (frozen_ends ht b) e
      · exact (off j t b i s (frozen_ends hs a) e.symm).elim
    · by_cases b : frozen t
      · rw [fixed _ _ _ b] at e
        exact (off i s a j t (frozen_ends ht b) e).elim
      · rw [inside _ _ (active a),inside _ _ (active b)] at e
        have eq := jj (a₁ := (i,index s)) (a₂ := (j,index t)) e
        exact Prod.ext (congrArg (fun p : Fin m × T => p.1) eq)
          ((time_index (Ioo_subset_Icc_self (active a))).symm.trans
            ((congrArg time (congrArg Prod.snd eq)).trans (time_index (Ioo_subset_Icc_self (active b)))))
end Segment

def Ranked (M : Manifold) (f : ℝ → M) (U : Set ℝ) (s : ℝ) : Prop :=
  ContMDiffWithinAt 𝓘(ℝ,ℝ) M.model ∞ f U s ∧
    Function.Injective (mfderivWithin 𝓘(ℝ,ℝ) M.model f U s)

namespace Ranked
variable {M : Manifold} {f g : ℝ → M} {U V : Set ℝ} {s : ℝ}

lemma congr (h : Ranked M f U s) (hs : s ∈ U) (he : g =ᶠ[𝓝[U] s] f) : Ranked M g U s := by
  refine ⟨h.1.congr_of_eventuallyEq_of_mem he hs,?_⟩
  rw [he.mfderivWithin_eq_of_mem hs]
  exact (tangentSpaceCast _ _ _).injective.comp h.2

lemma iff_good (h : U ∈ 𝓝 s) : Ranked M f U s ↔ GoodAt M f s := by
  unfold Ranked GoodAt
  rw [mfderivWithin_of_mem_nhds h]
  exact and_congr ⟨fun a => a.contMDiffAt h,fun a => a.contMDiffWithinAt⟩ Iff.rfl

lemma affine {r b : ℝ} (hr : r ≠ 0) (h : Ranked M f V (r*s+b))
    (hu : UniqueDiffWithinAt ℝ U s) (hm : MapsTo (fun t => r*t+b) U V) :
    Ranked M (fun t => f (r*t+b)) U s := by
  let a := fun t : ℝ => r*t+b
  have ha : ContDiff ℝ ∞ a := by unfold a; fun_prop
  have da : Function.Injective (mfderivWithin 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) a U s) := by
    have L : HasFDerivAt a (r • ContinuousLinearMap.id ℝ ℝ) s :=
      ((hasFDerivAt_id (𝕜 := ℝ) s).const_smul r).add_const b
    rw [mfderivWithin_eq_fderivWithin,L.hasFDerivWithinAt.fderivWithin hu]
    intro x y e
    have e' : r * (@id ℝ x) = r * (@id ℝ y) := e
    have ex := mul_left_cancel₀ hr e'
    exact ex
  change Ranked M (f ∘ a) U s
  refine ⟨h.1.comp s (ha.contMDiff.contMDiffAt.contMDiffWithinAt) hm,?_⟩
  rw [mfderivWithin_comp s (f := a) (g := f) (u := V)
    (h.1.mdifferentiableWithinAt (by simp))
    (ha.contMDiff.contMDiffAt.contMDiffWithinAt.mdifferentiableWithinAt (by simp)) hm
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hu)]
  exact h.2.comp da


lemma transfer (h : Ranked M f U s) (hv : UniqueDiffWithinAt ℝ V s)
    (hs : s ∈ V) (sub : ∀ᶠ t in 𝓝[V] s, t ∈ U ∧ g t = f t) : Ranked M g V s := by
  apply Ranked.congr (f := f) _ hs (sub.mono fun _ a => a.2)
  have hvu := sub.mono fun _ a => a.1
  have hu := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hv
  have H : MDifferentiableWithinAt 𝓘(ℝ,ℝ) M.model f U s :=
    h.1.mdifferentiableWithinAt (by simp)
  refine ⟨h.1.mono_of_mem_nhdsWithin hvu,?_⟩
  rw [H.mfderivWithin_mono_of_mem_nhdsWithin hu hvu]
  exact h.2

end Ranked

end

open CoreSpec NormalSpec NormalMapSpec OpenCoreSpec OpenCoreArcSpec
variable {k n m : ℕ} {X : TopCat.{0}} {A : Oriented X}
variable {R : Representative n A} {O : Set R.M}

lemma selectDistinct {Y : Type} (s : Fin m → Set Y) (h : ∀ i, (s i).Infinite) :
    ∃ z : Fin m → Y, Function.Injective z ∧ ∀ i, z i ∈ s i := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨z,hz,hs⟩ := ih (fun i => s i.succ) (fun i => h i.succ)
    obtain ⟨y,hy,hn⟩ := (h 0).exists_notMem_finite (finite_range z)
    refine ⟨Fin.cons y z, ?_, ?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun _ => rfl
      · intro e
        exact (hn ⟨_,(Fin.cons_succ _ _ _).symm.trans e.symm⟩).elim
      · intro e
        exact (hn ⟨_,(Fin.cons_succ _ _ _).symm.trans e⟩).elim
      · simp [hz.eq_iff]
    · intro i
      cases i using Fin.cases
      · exact hy
      · simpa using hs _

open SmoothManifolds in
lemma boundaryCoord (M : Manifold) (x : M) (hx : x ∈ bd M) :
    ∃ l : Fin M.dim, l.val + 1 = M.dim ∧
      range M.model = {p | 0 ≤ p l} ∧
      ∀ y ∈ (extChartAt M.model x).source, y ∈ bd M ↔ extChartAt M.model x y l = 0 := by
  have hr : range M.model = ModelData.modelSet M.dim M.kind :=
    Set.ext fun p => ⟨by rintro ⟨q,rfl⟩; rw [M.inclusion]; exact q.property,
      fun h => ⟨⟨p,h⟩,M.inclusion _⟩⟩
  have hface (y : M) (hy : y ∈ (extChartAt M.model x).source) :
      y ∈ bd M ↔ extChartAt M.model x y ∈ modelFace M.dim M.kind := by
    rw [extChartAt_source] at hy
    rw [boundary_iff,intrinsicBoundary_iff_chart _ (chartAt _ x) (M.compatible (chart_mem_atlas _ x)) y hy]
    change _ ↔ M.model (chartAt _ x y) ∈ _
    rw [M.inclusion]
  have H : ∀ (d : ℕ) (b : ModelKind), (modelFace d b).Nonempty →
      ∃ l : Fin d, l.val + 1 = d ∧ ModelData.modelSet d b = {p | 0 ≤ p l} ∧
        modelFace d b = {p | p l = 0} := by
    rintro d (_|_) ⟨p,hp⟩
    · cases d with
      | zero => exact False.elim hp
      | succ d => exact ⟨Fin.last d,rfl,rfl,rfl⟩
    · exact False.elim hp
  obtain ⟨l,hl,hr',hf⟩ := H _ _ ⟨_,(hface x (mem_extChartAt_source x)).mp hx⟩
  refine ⟨l,hl,hr.trans hr',fun y hy => ?_⟩
  rw [hface y hy,hf]
  rfl

lemma infiniteSlice {d : ℕ} (l : Fin d) (hl : l.val + 1 = d) (hd : 2 ≤ d)
    (p : Fin d → ℝ) (hp : p l = 0) {r : ℝ} (hr : 0 < r) :
    (Metric.ball p r ∩ {q | q l = 0}).Infinite := by
  let j : Fin d := ⟨0,by omega⟩
  have hj : l ≠ j := by intro h; have := congrArg Fin.val h; simp [j] at this; omega
  let f := fun t : ℝ => p + t • (Pi.single j (1:ℝ) : Fin d → ℝ)
  have hf : Continuous f := by unfold f; fun_prop
  have hin : Function.Injective f := by
    intro a b e
    simpa [f] using congrFun e j
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp
    (hf.continuousAt (x := 0) |>.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (show f 0 ∈ Metric.ball p r by simp [f,hr])))
  apply Infinite.mono _ (Infinite.image hin.injOn (Ioo_infinite hε))
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨he (by simpa [Real.dist_eq,abs_of_pos ht.1] using ht.2),
    by simp [f,Pi.single_eq_of_ne hj,hp]⟩

lemma outgoingPatch (M : Manifold) (hd : 2 ≤ M.dim) {S : Set M} (hs : S ⊆ bd M)
    (hc : IsClosed (bd M \ S)) (x : M) (hx : x ∈ S) :
    ∃ B : Set M, x ∈ B ∧ B ⊆ S ∧ SimplyConnectedSpace B ∧ B.Infinite := by
  obtain ⟨l,hl,hr,hb⟩ := boundaryCoord M x (hs hx)
  let c := extChartAt M.model x
  have hx' : x ∈ c.source := mem_extChartAt_source _
  have hz : c x l = 0 := (hb x hx').mp (hs hx)
  have ha : (bd M \ S)ᶜ ∈ 𝓝 (c.symm (c x)) := by
    rw [c.left_inv hx']
    exact hc.isOpen_compl.mem_nhds (fun h => h.2 hx)
  obtain ⟨r,hpos,hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (inter_mem (extChartAt_target_mem_nhdsWithin (I := M.model) x)
      (mem_nhdsWithin_of_mem_nhds ((continuousAt_extChartAt_symm (I := M.model) x).preimage_mem_nhds ha)))
  let T := Metric.ball (c x) r ∩ {q | q l = 0}
  have ht : c x ∈ T := ⟨Metric.mem_ball_self hpos,hz⟩
  have hs' (q) (h : q ∈ T) : q ∈ c.target ∧ c.symm q ∉ bd M \ S :=
    hsub ⟨h.1,by rw [hr]; exact le_of_eq (Eq.symm h.2)⟩
  have hm : T ⊆ c.target := fun q h => (hs' q h).1
  let B := c.symm '' T
  have hbs : B ⊆ c.source := image_subset_iff.mpr (fun _ h => c.map_target (hm h))
  have hbt : MapsTo c B T := by
    rintro _ ⟨q,hq,rfl⟩
    rwa [c.right_inv (hm hq)]
  refine ⟨B,⟨c x,ht,c.left_inv hx'⟩,?_,?_,Infinite.image (c.symm.injOn.mono hm)
    (infiniteSlice l hl hd _ hz hpos)⟩
  · rintro _ ⟨q,hq,rfl⟩
    by_contra hn
    apply (hs' q hq).2
    refine ⟨(hb _ (c.map_target (hm hq))).mpr ?_,hn⟩
    change c (c.symm q) l = 0
    rw [c.right_inv (hm hq)]
    exact hq.2
  · have htconv : Convex ℝ T := by
      apply (convex_ball _ _).inter
      intro a ha b hb' u v _ _ _
      change a l = 0 at ha
      change b l = 0 at hb'
      simp [ha,hb']
    let := htconv.contractibleSpace ⟨_,ht⟩
    let e : B ≃ₜ T :=
      { toFun := fun p => ⟨_,hbt p.property⟩
        invFun := fun p => ⟨_,mem_image_of_mem c.symm p.property⟩
        left_inv := fun p => Subtype.ext (c.left_inv (hbs p.property))
        right_inv := fun p => Subtype.ext (c.right_inv (hm p.property))
        continuous_toFun := ((continuousOn_extChartAt (I := M.model) x).mono hbs
          |>.domRestrict).subtype_mk _
        continuous_invFun := ((continuousOn_extChartAt_symm (I := M.model) x).mono hm
          |>.domRestrict).subtype_mk _ }
    exact e.toHomotopyEquiv.simplyConnectedSpace

structure Ends (u : Fin m → Request R O k) where
  z : Fin m → R.M
  outgoing : ∀ i, z i ∈ O
  patch : Fin m → Set R.M
  small : ∀ i, patch i ⊆ O
  localPath : ∀ i, SimplyConnectedSpace (patch i)
  δ : ∀ i, Path (u i).dest (z i)
  localδ : ∀ i t, δ i t ∈ patch i
  U : Fin m → Set R.M
  opened : ∀ i, IsOpen (U i)
  mem : ∀ i, z i ∈ U i
  source : ∀ i, U i ⊆ (extChartAt R.M.model (z i)).source
  face : ∀ i, U i ∩ bd R.M ⊆ O
  separate : Pairwise (fun i l => Disjoint (U i) (U l))

lemma chooseEnds (hd : 2 ≤ n) (ho : O ⊆ bd R.M) (hc : IsClosed (bd R.M \ O))
    (u : Fin m → Request R O k) : Nonempty (Ends u) := by
  choose B hb hs hp hi using fun i =>
    outgoingPatch R.M (R.dim.symm ▸ hd) ho hc _ (u i).inside
  obtain ⟨z,hz,hm⟩ := selectDistinct B hi
  choose δ hδ using fun i =>
    (show IsSimplyConnected (B i) from hp i).isPathConnected.joinedIn _ (hb i) _ (hm i)
  have hd' : Pairwise (fun i j => Disjoint (𝓝 (z i)) (𝓝 (z j))) :=
    fun _ _ h => pairwise_disjoint_nhds (hz.ne h)
  obtain ⟨V,hV,hdis⟩ := hd'.exists_mem_filter_basis_of_disjoint (fun i => nhds_basis_opens (z i))
  let U := fun i => V i ∩ (extChartAt R.M.model (z i)).source ∩ (bd R.M \ O)ᶜ
  refine ⟨⟨z,fun i => hs i (hm i),B,hs,hp,δ,hδ,U,
    fun i => ((hV i).2.inter (isOpen_extChartAt_source _)).inter hc.isOpen_compl,
    fun i => ⟨⟨(hV i).1,mem_extChartAt_source _⟩,fun h => h.2 (hs i (hm i))⟩,
    fun _ _ h => h.1.2,fun _ _ h => ?_,fun i j h => ?_⟩⟩
  · exact by_contra fun hn => h.1.2 ⟨h.2,hn⟩
  · exact (hdis h).mono (fun _ h => h.1.1) (fun _ h => h.1.1)

/-- Vertical line in the preferred chart. The height parameter increases inward. -/
def inward (M : Manifold) (z : M) (l : Fin M.dim) (s : ℝ) :=
  extChartAt M.model z z + Pi.single l s

lemma inward_smooth (M : Manifold) (z : M) (l : Fin M.dim) :
    ContDiff ℝ ∞ (inward M z l) := by
  have h : inward M z l = fun s : ℝ =>
      extChartAt M.model z z + s • (Pi.single l (1:ℝ) : Fin M.dim → ℝ) := by
    ext s j
    by_cases hj : j = l
    · simp [inward,hj]
    · simp [inward,Pi.single_eq_of_ne hj]
  rw [h]
  fun_prop

lemma regular_of_intrinsic {a b : ℝ} (hab : a < b) {f : ℝ → R.M}
    (hf : ContMDiffOn 𝓘(ℝ,ℝ) R.M.model ∞ f (Icc a b)) (hi : InjOn f (Icc a b))
    (hd : ∀ t ∈ Icc a b, Function.Injective
      (mfderivWithin 𝓘(ℝ,ℝ) R.M.model f (Icc a b) t)) :
    regular R f (Icc a b) := by
  refine ⟨contMDiffOn_iff_contDiffOn.mp (R.b.regular.1.comp_contMDiffOn hf),
    (hf.continuousOn.domRestrict.isClosedEmbedding (fun x y e =>
      Subtype.ext (hi x.property y.property e))).isEmbedding,?_⟩
  intro t ht
  have H := mfderiv_comp_mfderivWithin t (R.b.regular.1.mdifferentiable (by simp) _)
    ((hf t ht).mdifferentiableWithinAt (by simp))
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc hab t ht))
  rw [mfderivWithin_eq_fderivWithin] at H
  intro v w e
  apply hd t ht
  apply R.b.regular.2.2 (f t)
  exact (DFunLike.congr_fun H v).symm.trans (e.trans (DFunLike.congr_fun H w))

lemma rank_of_coordinate {M : Manifold} {a b : ℝ} (hab : a < b) {f : ℝ → M}
    (hf : ContMDiffOn 𝓘(ℝ,ℝ) M.model ∞ f (Icc a b)) (p : M → ℝ)
    (hp : ∀ t ∈ Icc a b, ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ p (f t))
    (he : ∀ t ∈ Icc a b, p (f t) = t)
    (t) (ht : t ∈ Icc a b) :
    Function.Injective (mfderivWithin 𝓘(ℝ,ℝ) M.model f (Icc a b) t) := by
  have hu := uniqueDiffOn_Icc hab t ht
  have H := mfderiv_comp_mfderivWithin t ((hp t ht).mdifferentiableAt (by simp))
    ((hf t ht).mdifferentiableWithinAt (by simp))
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hu)
  rw [mfderivWithin_eq_fderivWithin,
    fderivWithin_congr (f := id) (f₁ := p ∘ f) he (he _ ht), fderivWithin_id hu] at H
  intro v w e
  have eq := congrArg (mfderiv M.model 𝓘(ℝ,ℝ) p (f t)) e
  exact (DFunLike.congr_fun H v).trans (eq.trans (DFunLike.congr_fun H w).symm)

lemma terminalLine (ho : O ⊆ bd R.M) {z : R.M} (hz : z ∈ O)
    {U : Set R.M} (hu : IsOpen U) (hm : z ∈ U)
    (hs : U ⊆ (extChartAt R.M.model z).source) (hf : U ∩ bd R.M ⊆ O) :
    ∃ (g : ℝ → R.M) (ε : ℝ), 0 < ε ∧ g 0 = z ∧
      Terminal (R := R) (O := O) z U (fun t => g (1-t)) ∧
      ContMDiffOn 𝓘(ℝ,ℝ) R.M.model ∞ g (Icc 0 ε) ∧ regular R g (Icc 0 ε) ∧
      (∀ s ∈ Icc 0 ε, g s ∈ U) ∧ ∀ s ∈ Ioc 0 ε, g s ∉ bd R.M := by
  let c := extChartAt R.M.model z
  obtain ⟨l,hl,hr,hb⟩ := boundaryCoord R.M z (ho hz)
  have he : c z l = 0 := (hb _ (hs hm)).mp (ho hz)
  let f := inward R.M z l
  have h0 : f 0 = c z := by simp [f,inward,c]
  let g := c.symm ∘ f
  have hg : g 0 = z := by change c.symm (f 0) = z; rw [h0,c.left_inv (hs hm)]
  have hcoord (s : ℝ) : f s l = s := by
    change (c z + Pi.single l s : Fin R.M.dim → ℝ) l = _
    simp [he]
  have hcont := (inward_smooth R.M z l).continuous.continuousAt (x := 0)
  have hgt : ContinuousAt g 0 := ContinuousAt.comp (f := f) (g := c.symm) (x := 0)
    (by rw [h0]; exact continuousAt_extChartAt_symm _) hcont
  have ht : Tendsto f (𝓝[≥] 0) (𝓝[range R.M.model] (c z)) := by
    rw [hr, ← h0]
    exact hcont.continuousWithinAt.tendsto_nhdsWithin (fun s h => by
      change 0 ≤ f s l; rwa [hcoord])
  obtain ⟨r,hpos,hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (inter_mem (ht (extChartAt_target_mem_nhdsWithin (I := R.M.model) z))
      (mem_nhdsWithin_of_mem_nhds (hgt.preimage_mem_nhds (hu.mem_nhds (hg.symm ▸ hm)))))
  have hmem (s) (h : s ∈ Icc 0 (r/2)) : f s ∈ c.target ∧ g s ∈ U := by
    apply hsub
    exact ⟨by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg h.1]; linarith [h.2],h.1⟩
  have hleft (s) (h : s ∈ Icc 0 (r/2)) : c (g s) = f s := c.right_inv (hmem s h).1
  have smooth : ContMDiffOn 𝓘(ℝ,ℝ) R.M.model ∞ g (Icc 0 (r/2)) :=
    (contMDiffOn_extChartAt_symm (I := R.M.model) (n := ∞) z).comp
      (inward_smooth R.M z l).contMDiff.contMDiffOn (fun s h => (hmem s h).1)
  refine ⟨g,r/2,by positivity,hg,⟨hu,hm,hs,hf,l,1,r/2,hl,he,one_pos,by positivity,?_⟩,
    smooth,regular_of_intrinsic (by positivity) smooth ?_ ?_,fun s h => (hmem s h).2,?_⟩
  · intro t h
    have ht' : 1-t ∈ Icc 0 (r/2) := ⟨by linarith [h.2],by linarith [h.1]⟩
    exact ⟨(hmem _ ht').2,by rw [one_mul]; exact hleft _ ht'⟩
  · intro a ha b hb' e
    have eq := congrFun ((hleft a ha).symm.trans ((congrArg c e).trans (hleft b hb'))) l
    rwa [hcoord,hcoord] at eq
  · apply rank_of_coordinate (by positivity) smooth (fun y => c y l)
    · intro s h
      have hh := hs (hmem s h).2
      rw [extChartAt_source] at hh
      exact ((contDiff_apply ℝ (fun _ : Fin R.M.dim => ℝ) l).contMDiff _).comp (g s)
        (contMDiffAt_extChartAt' (I := R.M.model) (n := ∞) hh)
    · intro s h
      rw [hleft _ h,hcoord]
  · intro s h hbd
    have h' : s ∈ Icc 0 (r/2) := ⟨h.1.le,h.2⟩
    have hzero : c (g s) l = 0 := (hb _ (hs (hmem _ h').2)).mp hbd
    rw [hleft _ h',hcoord] at hzero
    exact h.1.ne hzero.symm


def ray (a : Tube R.M (k+1) (k+1)) (p : Sphere (k+1)) (s : ℝ) :=
  a.ext (p.val,s • p.val)

lemma rayDisk (p : Sphere (k+1)) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    s • p.val ∈ Metric.closedBall (0 : E (k+1)) 1 := by
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg hs.1,mem_sphere_zero_iff_norm.mp p.property,mul_one]
  exact hs.2

lemma ray_regular (a : Tube R.M (k+1) (k+1)) (p : Sphere (k+1)) :
    ContMDiffOn 𝓘(ℝ,ℝ) R.M.model ∞ (ray (R := R) a p) (Icc 0 1) ∧
    regular R (ray (R := R) a p) (Icc 0 1) := by
  have hn : p.val ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp p.property]; exact one_ne_zero)
  let F := fun s : ℝ => (p.val,s • p.val)
  have hs : ContDiff ℝ ∞ F := by unfold F; fun_prop
  have hreg (s) (h : s ∈ Icc (0:ℝ) 1) :=
    a.regular (p,⟨_,rayDisk p s h⟩)
  have hsm (s) (h : s ∈ Icc (0:ℝ) 1) :
      ContMDiffAt 𝓘(ℝ,ℝ) R.M.model ∞ (ray (R := R) a p) s :=
    (hreg s h).comp s (hs.contMDiff s)
  have hsm' : ContMDiffOn 𝓘(ℝ,ℝ) R.M.model ∞ (ray (R := R) a p) (Icc 0 1) :=
    fun s h => (hsm s h).contMDiffWithinAt
  refine ⟨hsm',regular_of_intrinsic zero_lt_one hsm' ?_ ?_⟩
  · intro s hs t ht e
    have h := a.embedded.injective (a₁ := (p,⟨_,rayDisk p s hs⟩))
      (a₂ := (p,⟨_,rayDisk p t ht⟩)) e
    exact smul_left_injective ℝ hn (congrArg (fun x : Face (k+1) (k+1) => x.2.val) h)
  · intro s h
    rw [mfderivWithin_eq_mfderiv (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr
      (uniqueDiffOn_Icc zero_lt_one s h)) (hsm s h |>.mdifferentiableAt (by simp))]
    have he := mfderiv_comp s (f := F) (g := a.ext)
      ((hreg s h).mdifferentiableAt (by simp)) (hs.contMDiff.mdifferentiable (by simp) s)
    have d := (hasFDerivAt_const (𝕜 := ℝ) p.val s).prodMk ((hasFDerivAt_id (𝕜 := ℝ) s).smul_const p.val)
    rw [mfderiv_eq_fderiv,show fderiv ℝ F s = _ from d.fderiv] at he
    intro v w eq
    let L := mfderiv 𝓘(ℝ,E (k+1) × E (k+1)) R.M.model a.ext (F s)
    have eh : L (0,(@id ℝ v) • p.val) = L (0,(@id ℝ w) • p.val) :=
      (DFunLike.congr_fun he v).symm.trans (eq.trans (DFunLike.congr_fun he w))
    have ez : L (0,(@id ℝ v) • p.val - (@id ℝ w) • p.val) = 0 := by
      have H := (map_sub L (0,(@id ℝ v) • p.val) (0,(@id ℝ w) • p.val)).trans (sub_eq_zero.mpr eh)
      simp only [Prod.mk_sub_mk,sub_self] at H
      exact H
    exact smul_left_injective ℝ hn (sub_eq_zero.mp
      (a.immersion (p,⟨_,rayDisk p s h⟩) 0 _ (by simp) ez).2)

lemma ray_family (p : Fin m → Sphere (k+1)) (a : Fin m → Tube R.M (k+1) (k+1))
    (hin : Function.Injective (fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2)) :
    Function.Injective (fun z : Fin m × Time => ray (R := R) (a z.1) (p z.1) z.2.val) ∧
    (∀ i t, t ∈ Icc (0:ℝ) 1 → ray (R := R) (a i) (p i) t ∉ bd R.M) ∧
    ∀ i j t x, t ∈ Ioc (0:ℝ) 1 → ray (R := R) (a i) (p i) t ≠ attach (a j) (x,center _) := by
  let P (i : Fin m) (s : Time) : Face (k+1) (k+1) :=
    (p i,⟨_,rayDisk (p i) s.val s.property⟩)
  have hn (i) : (p i).val ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp (p i).property]; exact one_ne_zero)
  refine ⟨?_,?_,?_⟩
  · rintro ⟨i,s⟩ ⟨j,t⟩ e
    have h := hin (a₁ := (i,P i s)) (a₂ := (j,P j t)) e
    have he : i = j := congrArg Prod.fst h
    subst j
    have hv := congrArg (fun q : Fin m × Face (k+1) (k+1) => q.2.2.val) h
    exact Prod.ext rfl (Subtype.ext (smul_left_injective ℝ (hn i) hv))
  · intro i t ht h
    exact (R.M.model.isBoundaryPoint_iff_not_isInteriorPoint _).mp h ((a i).inside (P i ⟨t,ht⟩))
  · intro i j t x ht e
    have h := hin (a₁ := (i,P i ⟨t,ht.1.le,ht.2⟩)) (a₂ := (j,x,center _)) e
    exact smul_ne_zero ht.1.ne' (hn i)
      (congrArg (fun q : Fin m × Face (k+1) (k+1) => q.2.2.val) h)

structure EndSegments (u : Fin m → Request R O k)
    (a : Fin m → Tube R.M (k+1) (k+1)) extends Ends u where
  g : Fin m → ℝ → R.M
  ε : Fin m → ℝ
  pos : ∀ i, 0 < ε i
  zero : ∀ i, g i 0 = z i
  chart : ∀ i, Terminal (R := R) (O := O) (z i) (U i) (fun t => g i (1-t))
  smooth : ∀ i, ContMDiffOn 𝓘(ℝ,ℝ) R.M.model ∞ (g i) (Icc 0 (ε i))
  reg : ∀ i, regular R (g i) (Icc 0 (ε i))
  inside : ∀ i s, s ∈ Icc 0 (ε i) → g i s ∈ U i
  off : ∀ i s, s ∈ Ioc 0 (ε i) → g i s ∉ bd R.M
  away : ∀ i j p, attach (a j) p ∉ U i

lemma endSegments (hd : 2 ≤ n) (ho : O ⊆ bd R.M) (hc : IsClosed (bd R.M \ O))
    (u : Fin m → Request R O k) (a : Fin m → Tube R.M (k+1) (k+1)) :
    Nonempty (EndSegments u a) := by
  obtain ⟨b⟩ := chooseEnds hd ho hc u
  obtain ⟨V,hv,hb,ha⟩ := RelativeCore.avoidBoundary a
  let d : Ends u := { b with
    U := fun i => b.U i ∩ V
    opened := fun i => (b.opened i).inter hv
    mem := fun i => ⟨b.mem i,hb (ho (b.outgoing i))⟩
    source := fun i => inter_subset_left.trans (b.source i)
    face := fun i _ h => b.face i ⟨h.1.1,h.2⟩
    separate := fun _ _ h => (b.separate h).mono inter_subset_left inter_subset_left }
  choose g ε hp hz ht hs hr hi hf using fun i =>
    terminalLine (R := R) ho (d.outgoing i) (d.opened i) (d.mem i) (d.source i) (d.face i)
  exact ⟨⟨d,g,ε,hp,hz,ht,hs,hr,hi,hf,fun _ j p h => ha j p h.2⟩⟩

variable {u : Fin m → Request R O k} {a : Fin m → Tube R.M (k+1) (k+1)}
    {j : Fin m → ℕ} {D : ∀ i, Triv (target R) (u i).c.g (j i)}

def desiredPath (b : EndSegments u a) (e : ∀ i, Extension (u i).c (D i) (a i)) (i : Fin m) :
    Path (attach (a i) ((u i).pole,center _)) (b.z i) :=
  (motion (u i) (e i)).symm.trans ((u i).route.trans (b.δ i))

/-- At the two cut points of a candidate path, the route between them
is prescribed by cancelling the two fixed segments. -/
def cutRoute {Y : Type} [TopologicalSpace Y] {x y z w : Y}
    (start : Path x y) (goal : Path x w) (finish : Path z w) : Path y z :=
  start.symm.trans (goal.trans finish.symm)

lemma restoreRoute {Y : Type} [TopologicalSpace Y] {x y z w : Y}
    (start : Path x y) (goal : Path x w) (finish : Path z w) (middle : Path y z)
    (h : middle.Homotopic (cutRoute start goal finish)) :
    ((start.trans middle).trans finish).Homotopic goal := by
  have e : (start.trans middle).Homotopic (goal.trans finish.symm) :=
    ((Path.Homotopic.refl start).hcomp h).trans
      ((Path.Homotopic.trans_assoc start start.symm _).symm.trans
        (((Path.Homotopic.trans_symm start).hcomp (Path.Homotopic.refl _)).trans
          (Path.Homotopic.refl_trans _)))
  exact (e.hcomp (Path.Homotopic.refl finish)).trans
    ((Path.Homotopic.trans_assoc goal finish.symm finish).trans
      (((Path.Homotopic.refl goal).hcomp (Path.Homotopic.symm_trans finish)).trans
        (Path.Homotopic.trans_refl goal)))

open IndexGeometry.TOP05.CollarSpec SmoothManifolds.CollarData in
/-- Push a path into the interior by raising collar height only on a
neighborhood of the times at which it meets the boundary. -/
lemma pushPath {M : Manifold} [CompactSpace M] {x y : M} (p : Path x y)
    (hx : x ∉ bd M) (hy : y ∉ bd M) :
    ∃ q : Path x y, q.Homotopic p ∧ ∀ s, q s ∈ M.model.interior M := by
  obtain ⟨c⟩ := Collars.collars M
  let K := p ⁻¹' Boundary M
  have hK : IsClosed K := (SmoothManifolds.isClosed_intrinsicBoundary M.presentation).preimage p.continuous
  let D := p ⁻¹' c.neighborhood
  have hD : IsOpen D := c.isOpen_neighborhood.preimage p.continuous
  have hsub : K ⊆ D \ ({0,1} : Set Time) := by
    intro t ht
    refine ⟨c.boundary_subset ht,?_⟩
    intro h
    change p t ∈ Boundary M at ht
    rcases h with h | h
    · rw [show t = 0 from h,p.source] at ht
      exact hx ((boundary_iff M _).mpr ht)
    · rw [show t = 1 from h,p.target] at ht
      exact hy ((boundary_iff M _).mpr ht)
  obtain ⟨U,hu,hku,hcl,_⟩ := exists_open_between_and_isCompact_closure hK.isCompact
    (hD.sdiff ((Set.finite_singleton (1 : Time)).insert 0).isClosed) hsub
  obtain ⟨ρ,hz,ho,hρ⟩ := exists_continuous_zero_one_of_isClosed hu.isClosed_compl hK
    (disjoint_left.mpr fun _ h k => h (hku k))
  let d : D → CollarSource M.presentation := fun t => c.toHomeomorph.symm ⟨p t.val,t.property⟩
  have hd : Continuous d := c.toHomeomorph.symm.continuous.comp
    ((p.continuous.comp continuous_subtype_val).subtype_mk _)
  let height (w : Time × D) : CollarTime :=
    ⟨max (d w.2).2.val (w.1.val * ρ w.2.val / 2),
      (d w.2).2.property.1.trans (le_max_left _ _),max_lt (d w.2).2.property.2 (by
        have h := (mul_le_of_le_one_left (hρ w.2.val).1 w.1.property.2).trans (hρ w.2.val).2
        linarith)⟩
  have hh : Continuous height := by unfold height; fun_prop
  let G := fun w : Time × D => (c.toHomeomorph ((d w.2).1,height w)).val
  have hg : Continuous G := continuous_subtype_val.comp (c.toHomeomorph.continuous.comp
    ((hd.comp continuous_snd).fst.prodMk hh))
  let H := fun w : Time × Time => if h : w.2 ∈ D then G (w.1,⟨w.2,h⟩) else p w.2
  have fixed (t s : Time) (e : t.val * ρ s = 0) : H (t,s) = p s := by
    by_cases h : s ∈ D
    · let u : D := ⟨s,h⟩
      have eq : height (t,u) = (d u).2 := Subtype.ext (by
        change max _ (t.val * ρ s / 2) = _
        rw [e,zero_div,max_eq_left (d u).2.property.1])
      change (if h : s ∈ D then G (t,⟨s,h⟩) else p s) = _
      rw [dite_eq_left h]
      change (c.toHomeomorph ((d u).1,height (t,u))).val = _
      rw [eq]
      exact congrArg Subtype.val (c.toHomeomorph.apply_symm_apply ⟨p s,h⟩)
    · exact dite_eq_right h
  have cont : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro w
    by_cases h : w.2 ∈ D
    · apply ContinuousOn.continuousAt _ ((hD.preimage continuous_snd).mem_nhds h)
      apply continuousOn_iff_continuous_domRestrict.mpr
      refine (hg.comp (continuous_subtype_val.fst.prodMk
        (continuous_subtype_val.snd.subtype_mk fun t => t.property))).congr ?_
      intro t
      change G _ = H t.val
      simp only [H,dite_eq_left (show t.val.2 ∈ D from t.property)]
    · apply (p.continuous.comp continuous_snd).continuousAt.congr
      filter_upwards [continuous_snd.continuousAt (isClosed_closure.isOpen_compl.mem_nhds
        (show w.2 ∉ closure U from fun hw => h (hcl hw).1))] with z hz'
      exact (fixed z.1 z.2 (mul_eq_zero_of_right _ (hz (fun hu' => hz' (subset_closure hu'))))).symm
  have ends (t s : Time) (h : s ∈ ({0,1} : Set Time)) : H (t,s) = p s :=
    fixed _ _ (mul_eq_zero_of_right _ (hz (fun hs => (hcl (subset_closure hs)).2 h)))
  let q : Path x y := ⟨⟨fun s => H (1,s),cont.comp (continuous_const.prodMk continuous_id)⟩,
    (ends 1 0 (by simp)).trans p.source,(ends 1 1 (by simp)).trans p.target⟩
  refine ⟨q,Path.Homotopic.symm ⟨⟨⟨⟨H,cont⟩,fun s => fixed 0 s (zero_mul _),fun _ => rfl⟩,
    fun t s h => ends t s h⟩⟩,?_⟩
  intro s
  apply Collars.interior_coord
  change H (1,s) ∉ Boundary M
  by_cases h : s ∈ D
  · let u : D := ⟨s,h⟩
    rw [show H (1,s) = G (1,u) from dite_eq_left h]
    intro he
    let b : Boundary M := ⟨G (1,u),he⟩
    have eq : (b,timeZero) = ((d u).1,height (1,u)) :=
      c.toHomeomorph.injective (Subtype.ext (c.zero_section b))
    have h0 : (0:ℝ) = max (d u).2.val (1 * ρ s / 2) :=
      congrArg (fun z : CollarSource M.presentation => z.2.val) eq
    have hz' : (d u).2 = timeZero :=
      Subtype.ext (le_antisymm ((le_max_left _ _).trans_eq h0.symm) (d u).2.property.1)
    have he' : p s = (d u).1.val := by
      have hi : (c.toHomeomorph (d u)).val = p s :=
        congrArg Subtype.val (c.toHomeomorph.apply_symm_apply ⟨p s,h⟩)
      rw [← hi]
      exact (congrArg (fun t => (c.toHomeomorph ((d u).1,t)).val) hz').trans
        (c.zero_section (d u).1)
    have hone : ρ s = 1 := ho (show s ∈ K by change p s ∈ Boundary M; rw [he']; exact (d u).1.property)
    linarith [le_max_right (d u).2.val (1 * ρ s / 2)]
  · rw [show H (1,s) = p s from dite_eq_right h]
    exact fun he => h (c.boundary_subset he)

def startPath (u : Request R O k) (a : Tube R.M (k+1) (k+1)) :
    Path (attach a (u.pole,center _)) (ray (R := R) a u.pole 1) where
  toFun t := ray (R := R) a u.pole t.val
  continuous_toFun := (ray_regular (R := R) a u.pole).1.continuousOn.domRestrict
  source' := by change a.ext (_, (0:ℝ) • _) = _; rw [zero_smul]; rfl
  target' := rfl

def lastPath (b : EndSegments u a) (i : Fin m) : Path (b.g i (b.ε i)) (b.z i) where
  toFun t := b.g i ((1-t.val)*b.ε i)
  continuous_toFun := (b.smooth i).continuousOn.comp_continuous
    (show Continuous (fun t : Time => (1-t.val)*b.ε i) by fun_prop)
    (by
      intro t
      exact ⟨mul_nonneg (sub_nonneg.mpr t.property.2) (b.pos i).le,
        mul_le_of_le_one_left (b.pos i).le (sub_le_self _ t.property.1)⟩)
  source' := by change b.g i ((1-(0:ℝ))*_) = _; rw [sub_zero,one_mul]
  target' := by change b.g i ((1-(1:ℝ))*_) = _; rw [sub_self,zero_mul,b.zero]

lemma middlePaths (b : EndSegments u a) (e : ∀ i, Extension (u i).c (D i) (a i)) :
    ∃ q : ∀ i, Path (ray (R := R) (a i) (u i).pole 1) (b.g i (b.ε i)),
      (∀ i t, q i t ∈ R.M.model.interior R.M) ∧
      ∀ i, (((startPath (u i) (a i)).trans (q i)).trans (lastPath b i)).Homotopic
        (desiredPath b e i) := by
  let : CompactSpace R.M := R.compact
  have hx (i) : ray (R := R) (a i) (u i).pole 1 ∉ bd R.M :=
    (R.M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp
      ((a i).inside ((u i).pole,⟨_,rayDisk (u i).pole 1 ⟨zero_le_one,le_rfl⟩⟩))
  choose q he hi using fun i => pushPath (M := R.M)
    (cutRoute (startPath (u i) (a i)) (desiredPath b e i) (lastPath b i))
    (hx i) (b.off i _ ⟨b.pos i,le_rfl⟩)
  exact ⟨q,hi,fun i => restoreRoute _ _ _ _ (he i)⟩

section

lemma ranked_of_regular {f : ℝ → R.M} {d : ℝ} (hd : 0 < d)
    (h : ContMDiffOn 𝓘(ℝ,ℝ) R.M.model ∞ f (Icc 0 d)) (hr : regular R f (Icc 0 d))
    (s : ℝ) (hs : s ∈ Icc 0 d) : Ranked R.M f (Icc 0 d) s := by
  refine ⟨h s hs,?_⟩
  have eq := mfderiv_comp_mfderivWithin s (R.b.regular.1.mdifferentiable (by simp) _)
    ((h s hs).mdifferentiableWithinAt (by simp))
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc hd s hs))
  rw [mfderivWithin_eq_fderivWithin] at eq
  intro v w e
  have h' := congrArg (mfderiv R.M.model 𝓘(ℝ,V R.b.ambient) R.b.emb (f s)) e
  have hv := (DFunLike.congr_fun eq v).trans (h'.trans (DFunLike.congr_fun eq w).symm)
  exact hr.2.2 s hs hv

def sphereObstacle (M : Manifold) (a : Tube M (k+1) (k+1)) (hd : k+2 < M.dim) :
    Obstacle M Segment.T.dim where
  V := E (k+1)
  dim := by
    rw [show Segment.T.dim = 1 from rfl,finrank_euclideanSpace_fin]
    omega
  U := ⟨{0}ᶜ,isClosed_singleton.isOpen_compl⟩
  g x := a.ext (RelativeCore.unitVec x.val,0)
  smooth := by
    intro x
    have hx : x.val ≠ 0 := x.property
    have hn : RelativeCore.unitVec x.val ∈ Metric.sphere (0 : E (k+1)) 1 :=
      mem_sphere_zero_iff_norm.mpr (by
        simp [RelativeCore.unitVec,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])
    apply (contMDiffAt_subtype_iff (f := fun y : E (k+1) => a.ext (RelativeCore.unitVec y,0))).mpr
    exact (a.regular (⟨_,hn⟩,center _)).comp x.val
      ((RelativeCore.unitVec_smooth hx).prodMk (contDiffAt_const (c := (0 : E (k+1))))).contMDiffAt

def tailObstacle (M : Manifold) (hd : 2 < M.dim) (f : ℝ → M) {d : ℝ}
    (h : ContMDiffOn 𝓘(ℝ,ℝ) M.model ∞ f (Icc 0 d)) : Obstacle M Segment.T.dim where
  V := ℝ
  dim := by rw [show Segment.T.dim = 1 from rfl,Module.finrank_self]; exact hd
  U := ⟨Ioo 0 d,isOpen_Ioo⟩
  g x := f x.val
  smooth := by
    intro x
    apply contMDiffAt_subtype_iff.mpr
    exact (h _ (Ioo_subset_Icc_self x.property)).contMDiffAt
      (mem_of_superset (isOpen_Ioo.mem_nhds x.property) Ioo_subset_Icc_self)

variable (b : EndSegments u a)

def obstacles (hd : k+2 < R.M.dim) : Fin m × Option Bool → Obstacle R.M Segment.T.dim
  | (i,none) => sphereObstacle R.M (a i) hd
  | (i,some false) => tailObstacle R.M (by omega) (ray (R := R) (a i) (u i).pole)
      (ray_regular (R := R) (a i) (u i).pole).1
  | (i,some true) => tailObstacle R.M (by omega) (b.g i) (b.smooth i)

lemma sphere_mem (hd : k+2 < R.M.dim) (i) (x : Sphere (k+1)) :
    attach (a i) (x,center _) ∈ range (obstacles b hd (i,none)).g := by
  have hn := mem_sphere_zero_iff_norm.mp x.property
  have hx : x.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  refine ⟨⟨x.val,hx⟩,?_⟩
  change (a i).ext (RelativeCore.unitVec x.val,0) = (a i).ext (x.val,0)
  simp [RelativeCore.unitVec,hn]

structure Raw (b : EndSegments u a) (e : ∀ i, Extension (u i).c (D i) (a i)) where
  path : ∀ i, Path (attach (a i) ((u i).pole,center _)) (b.z i)
  first : ∀ i s, s ∈ Icc (0:ℝ) (1/4) →
    (path i).extend s = ray (R := R) (a i) (u i).pole (4*s)
  last : ∀ i s, s ∈ Icc (1/2:ℝ) 1 →
    (path i).extend s = b.g i ((-2*b.ε i)*s + 2*b.ε i)
  inside : ∀ i s, s ∈ Ioo (0:ℝ) 1 → (path i).extend s ∈ R.M.model.interior R.M
  prescribed : ∀ i, (path i).Homotopic (desiredPath b e i)

lemma final_height (d : ℝ) (hd : 0 < d) (s : ℝ) (h : s ∈ Icc (1/2:ℝ) 1) :
    (-2*d)*s + 2*d ∈ Icc 0 d := by
  constructor <;> nlinarith [h.1,h.2]

lemma makeRaw (b : EndSegments u a) (e : ∀ i, Extension (u i).c (D i) (a i)) :
    Nonempty (Raw b e) := by
  obtain ⟨q,hi,he⟩ := middlePaths b e
  let p := fun i => ((startPath (u i) (a i)).trans (q i)).trans (lastPath b i)
  have first (i s) (h : s ∈ Icc (0:ℝ) (1/4)) :
      (p i).extend s = ray (R := R) (a i) (u i).pole (4*s) := by
    unfold p
    rw [Path.extend_trans_of_le_half _ _ (by linarith [h.2]),
        Path.extend_trans_of_le_half _ _ (by linarith [h.2]),
        show 2*(2*s) = 4*s by ring,
        Path.extend_apply _ (by constructor <;> linarith [h.1,h.2])]
    rfl
  have last (i s) (h : s ∈ Icc (1/2:ℝ) 1) :
      (p i).extend s = b.g i ((-2*b.ε i)*s + 2*b.ε i) := by
    unfold p
    rw [Path.extend_trans_of_half_le _ _ h.1,Path.extend_apply _ (by constructor <;> linarith [h.1,h.2])]
    change b.g i ((1-(2*s-1))*b.ε i) = _
    congr 1
    ring
  refine ⟨⟨p,first,last,?_,he⟩⟩
  intro i s h
  rcases le_total s (1/4) with hs|hs
  · rw [first _ _ ⟨h.1.le,hs⟩]
    exact (a i).inside ((u i).pole,⟨_,rayDisk (u i).pole (4*s)
      (by constructor <;> linarith [h.1])⟩)
  rcases le_total s (1/2) with ht|ht
  · unfold p
    rw [Path.extend_trans_of_le_half _ _ ht,Path.extend_trans_of_half_le _ _ (by linarith),
      Path.extend_apply _ (by constructor <;> linarith)]
    exact hi i _
  rw [last _ _ ⟨ht,h.2.le⟩]
  apply (R.M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
  exact b.off i _ ⟨by nlinarith [b.pos i,h.2],(final_height _ (b.pos i) s ⟨ht,h.2.le⟩).2⟩

end
variable {b : EndSegments u a} {e : ∀ i, Extension (u i).c (D i) (a i)}

namespace Raw
variable (p : Raw b e)
open Segment

def line (i : Fin m) : ℝ → R.M := (p.path i).extend

lemma first_rank (i s) (hs : s ∈ Icc (0:ℝ) (1/4)) :
    Ranked R.M (p.line i) (Icc 0 (1/4)) s := by
  have hm : MapsTo (fun t : ℝ => 4*t+0) (Icc (0:ℝ) (1/4)) (Icc 0 1) := by
    intro t h
    constructor <;> linarith [h.1,h.2]
  obtain ⟨hc,hr⟩ := ray_regular (R := R) (a i) (u i).pole
  have h := ranked_of_regular (R := R) zero_lt_one hc hr _ (hm hs)
  apply (Ranked.affine (r := 4) (b := 0) (by norm_num) h
    (uniqueDiffOn_Icc (by norm_num) s hs) hm).congr hs
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [add_zero]
  exact p.first i t ht

lemma last_rank (i s) (hs : s ∈ Icc (1/2:ℝ) 1) :
    Ranked R.M (p.line i) (Icc (1/2) 1) s := by
  have hm : MapsTo (fun t => (-2*b.ε i)*t+2*b.ε i) (Icc (1/2:ℝ) 1) (Icc 0 (b.ε i)) :=
    fun t ht => final_height _ (b.pos i) t ht
  have h := ranked_of_regular (R := R) (b.pos i) (b.smooth i) (b.reg i) _ (hm hs)
  apply (Ranked.affine (r := -2*b.ε i) (b := 2*b.ε i)
    (mul_ne_zero (by norm_num) (b.pos i).ne') h (uniqueDiffOn_Icc (by norm_num) s hs) hm).congr hs
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact p.last i t ht

lemma ends_rank (i s) (hs : s ∈ Ioo (0:ℝ) 1) (h : s ∈ Segment.ends) :
    GoodAt R.M (p.line i) s := by
  rcases h with h|h
  · exact (Ranked.iff_good (Icc_mem_nhds hs.1 h.2)).mp (p.first_rank i s ⟨h.1,h.2.le⟩)
  · exact (Ranked.iff_good (Icc_mem_nhds h.1 hs.2)).mp (p.last_rank i s ⟨h.1.le,h.2⟩)

lemma first_out (i s) (hs : s ∈ Ico (0:ℝ) (1/4)) (j) : p.line i s ∉ b.U j := by
  unfold line
  rw [p.first _ _ ⟨hs.1,hs.2.le⟩]
  exact b.away j i ((u i).pole,⟨_,rayDisk (u i).pole (4*s)
    (by constructor <;> linarith [hs.1,hs.2])⟩)

lemma last_in (i s) (hs : s ∈ Ioc (1/2:ℝ) 1) : p.line i s ∈ b.U i := by
  unfold line
  rw [p.last _ _ ⟨hs.1.le,hs.2⟩]
  exact b.inside _ _ (final_height _ (b.pos i) s ⟨hs.1.le,hs.2⟩)

lemma ends_inj (hin : Function.Injective
    (fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2)) :
    InjOn (fun z : Fin m × ℝ => p.line z.1 z.2) {z | z.2 ∈ Segment.ends} := by
  rintro ⟨i,s⟩ hs ⟨j,t⟩ ht eq
  change p.line i s = p.line j t at eq
  change s ∈ Segment.ends at hs
  change t ∈ Segment.ends at ht
  rcases hs with hs|hs <;> rcases ht with ht|ht
  · unfold line at eq
    rw [p.first _ _ ⟨hs.1,hs.2.le⟩,p.first j _ ⟨ht.1,ht.2.le⟩] at eq
    have e := (ray_family (R := R) (fun i => (u i).pole) a hin).1
      (a₁ := (i,⟨4*s,by constructor <;> linarith [hs.1,hs.2]⟩))
      (a₂ := (j,⟨4*t,by constructor <;> linarith [ht.1,ht.2]⟩)) eq
    have ee : 4*s = 4*t := congrArg (fun w : Fin m × Time => w.2.val) e
    exact Prod.ext (congrArg (fun w : Fin m × Time => w.1) e) (by dsimp; linarith)
  · exact (p.first_out i s hs j (eq.symm ▸ p.last_in j t ht)).elim
  · exact (p.first_out j t ht i (eq ▸ p.last_in i s hs)).elim
  · have ij : i = j := by
      by_contra h
      exact disjoint_left.mp (b.separate h) (p.last_in i s hs) (eq.symm ▸ p.last_in j t ht)
    subst j
    unfold line at eq
    rw [p.last i s ⟨hs.1.le,hs.2⟩,p.last i t ⟨ht.1.le,ht.2⟩] at eq
    have e := (b.reg i).2.1.injective
      (a₁ := ⟨_,final_height _ (b.pos i) s ⟨hs.1.le,hs.2⟩⟩)
      (a₂ := ⟨_,final_height _ (b.pos i) t ⟨ht.1.le,ht.2⟩⟩) eq
    have he : (-2*b.ε i)*s + 2*b.ε i = (-2*b.ε i)*t + 2*b.ε i := congrArg Subtype.val e
    have hst := mul_left_cancel₀ (mul_ne_zero (show (-2:ℝ) ≠ 0 by norm_num) (b.pos i).ne')
      (add_right_cancel he)
    exact Prod.ext rfl hst

lemma cover (hd : k+2 < R.M.dim) (ho : O ⊆ bd R.M) (i s) (hs : s ∈ Segment.ends)
    (hi : p.line i s ∈ R.M.model.interior R.M) :
    ∃ l, p.line i s ∈ range (obstacles b hd l).g := by
  rcases hs with h|h
  · unfold line
    rw [p.first _ _ ⟨h.1,h.2.le⟩]
    rcases h.1.eq_or_lt with e|e
    · subst s
      simp only [mul_zero,ray,zero_smul]
      exact ⟨(i,none),sphere_mem b hd i (u i).pole⟩
    · have hm : 4*s ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith [h.2]
      exact ⟨(i,some false),⟨4*s,hm⟩,rfl⟩
  · have hlt : s < 1 := h.2.lt_of_ne (by
      intro e
      subst s
      apply (R.M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp hi
      unfold line
      rw [Path.extend_one]
      exact ho (b.outgoing i))
    unfold line
    rw [p.last _ _ ⟨h.1.le,h.2⟩]
    have hm : (-2*b.ε i)*s+2*b.ε i ∈ Ioo 0 (b.ε i) := by
      constructor <;> nlinarith [b.pos i,h.1]
    exact ⟨(i,some true),⟨_,hm⟩,rfl⟩

lemma ends_avoid (hin : Function.Injective
    (fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2))
    (i l s x) (hs : s ∈ Ioc (0:ℝ) 1) (h : s ∈ Segment.ends) :
    p.line i s ≠ attach (a l) (x,center _) := by
  rcases h with h|h
  · unfold line
    rw [p.first _ _ ⟨h.1,h.2.le⟩]
    exact (ray_family (R := R) (fun i => (u i).pole) a hin).2.2 i l _ x
      (by constructor <;> linarith [hs.1,h.2])
  · intro e
    exact b.away i l (x,center _) (e ▸ p.last_in i s h)
end Raw


lemma scaledTerminal (p : Raw b e) (i : Fin m) {f : ℝ → R.M}
    (h : ∀ t, Segment.frozen t → f t = p.line i t) :
    Terminal (R := R) (O := O) (b.z i) (b.U i) f := by
  obtain ⟨hu,hm,hs,hf,l,v,r,hl,hz,hv,hr,hg⟩ := b.chart i
  have he := b.pos i
  let d := min (1/8) (r/(2*b.ε i))
  refine ⟨hu,hm,hs,hf,l,v*(2*b.ε i),d,hl,hz,by positivity,by unfold d; positivity,?_⟩
  intro t ht
  have hd : d ≤ 1/8 := min_le_left _ _
  have htr : 1-t ≤ r/(2*b.ε i) := le_trans (by linarith [ht.1] : 1-t ≤ d) (min_le_right _ _)
  have hnear : 1 - d ≤ t := ht.1
  have hle : t ≤ 1 := ht.2
  let s := 1 - (1-t)*(2*b.ε i)
  have hmem : s ∈ Icc (1-r) 1 := by
    have hlo := (le_div_iff₀ (show 0 < 2*b.ε i by positivity)).mp htr
    unfold s
    constructor
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 2*b.ε i by positivity)]
  have hval : f t = b.g i (1-s) := by
    rw [h t (Or.inr (by linarith))]
    unfold Raw.line
    rw [p.last _ _ ⟨by linarith,hle⟩]
    congr 1
    unfold s
    ring
  rw [hval,show v*(2*b.ε i)*(1-t) = v*(1-s) by unfold s; ring]
  exact hg s hmem

lemma straightenPath {Y : Type} [TopologicalSpace Y] {x y : Y} (p : Path x y)
    (H : unitInterval × ℝ → Y) (hc : Continuous H) (h0 : ∀ t, H (0,t) = p.extend t)
    (hf : ∀ s t, Segment.frozen t → H (s,t) = p.extend t) :
    ∃ q : Path x y, (∀ t : Time, q t = H (1,t.val)) ∧ q.Homotopic p := by
  have hz (s : Time) : H (s,0) = x :=
    (hf s 0 (Or.inl (by norm_num))).trans p.extend_zero
  have ho (s : Time) : H (s,1) = y :=
    (hf s 1 (Or.inr (by norm_num))).trans p.extend_one
  let q : Path x y :=
    ⟨⟨fun t => H (1,t.val),hc.comp (continuous_const.prodMk continuous_subtype_val)⟩,hz 1,ho 1⟩
  refine ⟨q,fun _ => rfl,Path.Homotopic.symm ⟨⟨⟨⟨fun z => H (z.1,z.2.val),
    hc.comp (continuous_fst.prodMk continuous_snd.subtype_val)⟩,?_,fun _ => rfl⟩,?_⟩⟩⟩
  · intro t
    exact (h0 t.val).trans (p.extend_apply t.property)
  · intro s t ht
    rcases ht with h|h
    · rw [show t = 0 from h]
      exact (hz s).trans p.source.symm
    · rw [show t = 1 from h]
      exact (ho s).trans p.target.symm

lemma final_rank (p : Raw b e) (i : Fin m) {f : ℝ → R.M}
    (h : ∀ t, Segment.frozen t → f t = p.line i t)
    (hi : ∀ s ∈ Ioo (0:ℝ) 1, GoodAt R.M f s)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : Ranked R.M f (Icc 0 1) s := by
  rcases hs.1.eq_or_lt with he|hl
  · subst s
    apply (p.first_rank i 0 ⟨le_rfl,by norm_num⟩).transfer
      (uniqueDiffOn_Icc zero_lt_one _ hs) hs
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))] with t ht ht'
    have hlt : t < 1/8 := ht'
    exact ⟨⟨ht.1,by linarith⟩,h _ (Or.inl (by linarith))⟩
  rcases hs.2.eq_or_lt with he|hr
  · subst s
    apply (p.last_rank i 1 ⟨by norm_num,le_rfl⟩).transfer
      (uniqueDiffOn_Icc zero_lt_one _ hs) hs
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (7/8:ℝ) < 1 by norm_num))] with t ht ht'
    have hlt : 7/8 < t := ht'
    exact ⟨⟨by linarith,ht.2⟩,h _ (Or.inr (by linarith))⟩
  exact (Ranked.iff_good (Icc_mem_nhds hl hr)).mpr (hi s ⟨hl,hr⟩)

/-- Simultaneous arcs for the prescribed relative lifts in 4.A13. -/
theorem realization : OpenCoreArcSpec.realization := by
  intro X A k hk R O Z ho hc _ m u j D a e hin
  have hd : k+2 < R.M.dim := by rw [R.dim]; omega
  obtain ⟨b⟩ := endSegments (by omega) ho hc u a
  obtain ⟨p⟩ := makeRaw b e
  obtain ⟨G,hG,h0,hfix,hgood,hav,hjoint⟩ := Segment.improve
    (M := R.M) (by rw [show Segment.T.dim = 1 from rfl]; omega)
    (obstacles b hd) p.line (fun i => (p.path i).continuous_extend)
    p.inside p.ends_rank (p.ends_inj hin) (p.cover hd ho)
  let arc := fun i t => G i (1,t)
  have hr (i t) (ht : t ∈ Icc (0:ℝ) 1) : Ranked R.M (arc i) (Icc 0 1) t :=
    final_rank p i (hfix i 1) (fun s h => (hgood i s h).2) t ht
  have hs (i) : ContMDiffOn 𝓘(ℝ,ℝ) R.M.model ∞ (arc i) (Icc 0 1) :=
    fun t ht => (hr i t ht).1
  choose q hq he using fun i => straightenPath (p.path i) (G i) (hG i) (h0 i) (hfix i)
  refine ⟨⟨b.z,b.outgoing,b.patch,b.small,b.localPath,b.δ,b.localδ,arc,?_,hs,?_,?_,?_,
    q,hq,fun i => (he i).trans (p.prescribed i),?_,b.U,
    fun i => scaledTerminal p i (hfix i 1),b.separate⟩⟩
  · intro i
    refine regular_of_intrinsic zero_lt_one (hs i) ?_ (fun t ht => (hr i t ht).2)
    intro s h t h' eq
    exact congrArg Prod.snd (hjoint (x₁ := (i,s)) (x₂ := (i,t)) h h' eq)
  · intro i s h
    exact (R.M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp (hgood i s h).1
  · rintro ⟨i,s⟩ ⟨j,t⟩ eq
    have h := hjoint (x₁ := (i,s.val)) (x₂ := (j,t.val)) s.property t.property eq
    exact Prod.ext (congrArg (fun z : Fin m × ℝ => z.1) h)
      (Subtype.ext (congrArg Prod.snd h))
  · intro i l s x h
    by_cases hf : Segment.frozen s
    · exact (hfix i 1 s hf).trans_ne (p.ends_avoid hin i l s x h
        (Segment.frozen_ends ⟨h.1.le,h.2⟩ hf))
    · intro eq
      apply hav i s hf (l,none)
      change arc i s ∈ _
      rw [eq]
      exact sphere_mem b hd l x
  · intro i
    refine ⟨(u i).pole.val,4,1/8,mem_sphere_zero_iff_norm.mp (u i).pole.property,
      by norm_num,by norm_num,?_⟩
    intro t ht
    exact (hfix i 1 t (Or.inl (by linarith [ht.2]))).trans
      (p.first i t ⟨ht.1,by linarith [ht.2]⟩)

end IndexGeometry.TOP08.OpenCoreArcs
