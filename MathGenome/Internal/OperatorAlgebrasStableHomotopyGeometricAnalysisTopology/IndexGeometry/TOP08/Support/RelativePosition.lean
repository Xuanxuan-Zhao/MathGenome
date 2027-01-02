import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.EuclideanSard
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.OpenPos
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.RelativePosition
import Mathlib.Geometry.Manifold.PartitionOfUnity
open scoped Manifold ContDiff Topology
open Set Filter Topology IndexGeometry.GEO12 IndexGeometry.TOP08.Geometry
noncomputable section
namespace IndexGeometry.TOP08.Position
open PositionSpec
variable {P M : Space} [CompactSpace P] {f : P → M} {C : Set P} {O : Set (P × M)}
open MeasureTheory
set_option maxHeartbeats 1000000
section
variable {D X Y : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace Y X] [SecondCountableTopology X]
  {I : ModelWithCorners ℝ D Y} [IsManifold I ∞ X] {n : ℕ}

/-- On an open subset of the manifold interior, use countably many inverse charts
and apply Euclidean Sard in each. No compactness of the test stratum is needed. -/
private theorem sard (I : ModelWithCorners ℝ D Y) [IsManifold I ∞ X]
    (F : X → Fin n → ℝ) (U : Set X) (ho : IsOpen U) (hu : U ⊆ I.interior X)
    (hf : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ,Fin n → ℝ) ∞ F x) :
    ∀ᵐ p ∂volume, ∀ x ∈ U, F x = p →
      Function.Surjective (mvfderiv I F x) := by
  let m := Module.finrank ℝ D
  let L : (Fin m → ℝ) ≃L[ℝ] D := ContinuousLinearEquiv.ofFinrankEq (by simp [m])
  let e := extChartAt I (M := X)
  let G := fun a : X => (e a).symm ∘ L
  let V := fun a : X => L ⁻¹' interior (e a).target ∩ G a ⁻¹' U
  have dg (a : X) (y : Fin m → ℝ) (hy : L y ∈ interior (e a).target) :
      ContMDiffAt 𝓘(ℝ,Fin m → ℝ) I ∞ (G a) y :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) a _ (interior_subset hy)).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hy)).comp y (contMDiff_iff_contDiff.mpr L.contDiff).contMDiffAt
  have ov (a : X) : IsOpen (V a) := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact inter_mem ((isOpen_interior.preimage L.continuous).mem_nhds hy.1)
      ((dg a y hy.1).continuousAt (ho.mem_nhds hy.2))
  let W := fun a => (e a).source ∩ (e a) ⁻¹' interior (e a).target
  have cov (x : X) (hx : x ∈ U) : W x ∈ 𝓝 x :=
    inter_mem ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source _))
      ((continuousAt_extChartAt x) (isOpen_interior.mem_nhds
        (I.isInteriorPoint_iff.mp (hu hx))))
  have lind : IsLindelof U := by
    exact isLindelof_iff_countable_subcover.mpr fun s h h' => by
      obtain ⟨T,c,e'⟩ := TopologicalSpace.isOpen_iUnion_countable s h
      exact ⟨T,c,e'.symm ▸ h'⟩
  obtain ⟨T,c,_,cover⟩ := lind.elim_nhds_subcover W cov
  have avoid (a : X) : ∀ᵐ p ∂volume, ∀ y ∈ V a, F (G a y) = p →
      Function.Surjective (fderiv ℝ (F ∘ G a) y) := by
    have null := SmoothManifolds.Ch04.euclidean_sard m n (V a) (F ∘ G a) (ov a)
      (fun y hy => (contMDiffAt_iff_contDiffAt.mp
        ((hf _ hy.2).comp y (dg a y hy.1))).contDiffWithinAt)
    filter_upwards [ae_iff.mpr (show volume {p | ¬ p ∉ (F ∘ G a) ''
        SmoothManifolds.Ch04.criticalSet (V a) (F ∘ G a)} = 0 by simpa only [not_not,ofPred_mem_eq] using null)] with p hp y hy eq
    exact Classical.byContradiction fun hn => hp ⟨y,⟨hy,hn⟩,eq⟩
  filter_upwards [(ae_ball_iff c).mpr (fun a _ => avoid a)] with p hp x hx he
  obtain ⟨a,ha,hx'⟩ := mem_iUnion₂.mp (cover hx)
  let y := L.symm (e a x)
  have eq : G a y = x := by simp only [G,Function.comp_apply,y,L.apply_symm_apply,(e a).left_inv hx'.1]
  have hy : y ∈ V a := ⟨by simpa only [mem_preimage,y,L.apply_symm_apply] using hx'.2,
    show G a y ∈ U from eq.symm ▸ hx⟩
  have sur := hp a ha y hy ((congrArg F eq).trans he)
  have dm := mfderiv_comp y (g := F) ((hf _ hy.2).mdifferentiableAt (by simp))
    ((dg a y hy.1).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at dm
  rw [← eq]
  intro v
  obtain ⟨w,hw⟩ := sur v
  refine ⟨mfderiv 𝓘(ℝ,Fin m → ℝ) I (G a) y w,?_⟩
  have h := DFunLike.congr_fun dm w
  exact h.symm.trans hw
end

section
variable {D X Y : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace Y X]
  {I : ModelWithCorners ℝ D Y} {n : ℕ}

private theorem germ {u v : X → Fin n → ℝ} {x : X} (h : u =ᶠ[𝓝 x] v) :
    mvfderiv I u x = mvfderiv I v x := by
  apply ContinuousLinearMap.ext; intro w
  exact congrArg (fun t : TangentSpace I x →L[ℝ] TangentSpace 𝓘(ℝ,Fin n → ℝ) (u x) => t w)
    (h.mfderiv_eq (I := I) (I' := 𝓘(ℝ,Fin n → ℝ)))

/-- At a hit the factor F - F x vanishes. The derivative of the cutoff therefore
drops out of the product rule, leaving a nonzero multiple of the regular derivative. -/
private theorem quotient {u v F : X → Fin n → ℝ} {b : X → ℝ} {x : X}
    (du : MDifferentiableAt I 𝓘(ℝ,Fin n → ℝ) u x)
    (dv : MDifferentiableAt I 𝓘(ℝ,Fin n → ℝ) v x)
    (db : MDifferentiableAt I 𝓘(ℝ,ℝ) b x)
    (df : MDifferentiableAt I 𝓘(ℝ,Fin n → ℝ) F x)
    (h : (fun y => u y - v y) =ᶠ[𝓝 x] (fun y => b y • (F y - F x)))
    (hb : b x ≠ 0) (sur : Function.Surjective (mvfderiv I F x)) :
    ∀ w, ∃ z, mvfderiv I u x z - mvfderiv I v x z = w := by
  have eq := germ (I := I) h
  rw [mvfderiv_fun_sub du dv, mvfderiv_fun_smul db (g := fun y => F y - F x) (df.sub mdifferentiableAt_const),
    mvfderiv_fun_sub df mdifferentiableAt_const,mvfderiv_const] at eq
  intro w
  obtain ⟨z,hz⟩ := sur ((b x)⁻¹ • w)
  refine ⟨z,?_⟩
  simpa [hz,smul_inv_smul₀ hb] using DFunLike.congr_fun eq z

private theorem flat {u v : X → Fin n → ℝ} {b : X → ℝ} {x : X} (p : Fin n → ℝ)
    (dv : MDifferentiableAt I 𝓘(ℝ,Fin n → ℝ) v x)
    (db : MDifferentiableAt I 𝓘(ℝ,ℝ) b x)
    (h : u =ᶠ[𝓝 x] (fun y => v y + (b y * b y) • p)) (hb : b x = 0) :
    mvfderiv I u x = mvfderiv I v x := by
  rw [germ h,mvfderiv_fun_add (g' := fun y => (b y * b y) • p) dv ((db.mul db).smul mdifferentiableAt_const),
    mvfderiv_fun_smul (a := fun y => b y * b y) (db.mul db) mdifferentiableAt_const,mvfderiv_fun_mul db db]
  simp [hb]
end

private abbrev E (M : Space) := SmoothManifolds.ModelData.Euclidean M.dim

private theorem chartD {a y : M} (h : y ∈ (extChartAt M.model a).source) :
    ContMDiffAt M.model 𝓘(ℝ,E M) ∞ (extChartAt M.model a) y :=
  contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using h)

private theorem hit {g : P → M} (s : Stratum M) (a : M) (x : P) (y : s.domain)
    (hg : Smooth P M g) (he : g x = s.incl y)
    (hy : s.incl y ∈ (extChartAt M.model a).source)
    (sur : let e := extChartAt M.model a
           let I := P.model.prod s.domain.model
           ∀ w : E M, ∃ z, mvfderiv I (e ∘ s.incl ∘ Prod.snd) (x,y) z -
             mvfderiv I (e ∘ g ∘ Prod.fst) (x,y) z = w) :
    LinearMap.range (mfderiv P.model M.model g x).toLinearMap ⊔
    LinearMap.range (mfderiv s.domain.model M.model s.incl y).toLinearMap = ⊤ := by
  let e := extChartAt M.model a
  let I := P.model.prod s.domain.model
  have de := (chartD hy).mdifferentiableAt (by simp)
  have dg := (hg x).mdifferentiableAt (by simp)
  have di := (s.embedded.1.1 y).mdifferentiableAt (by simp)
  have d1 : MDifferentiableAt I P.model Prod.fst (x,y) := mdifferentiableAt_fst
  have d2 : MDifferentiableAt I s.domain.model Prod.snd (x,y) := mdifferentiableAt_snd
  apply top_unique
  intro w _
  obtain ⟨z,hz⟩ := sur (mvfderiv M.model e (s.incl y) w)
  rw [mvfderiv_comp_apply_of_eq _ de (di.comp (x,y) d2) rfl,
      mvfderiv_comp_apply_of_eq _ de (dg.comp (x,y) d1) he,
      mfderiv_comp _ di d2,mfderiv_comp _ dg d1] at hz
  let u := mfderiv I P.model Prod.fst (x,y) z
  let v := mfderiv I s.domain.model Prod.snd (x,y) z
  refine Submodule.mem_sup.mpr ⟨_,⟨-u,rfl⟩,_,⟨v,rfl⟩,?_⟩
  have inj : Function.Injective (mvfderiv M.model e (s.incl y)) :=
    (isInvertible_mfderiv_extChartAt hy).injective
  apply inj
  simp only [ContinuousLinearMap.coe_coe,map_neg]
  rw [add_comm,← sub_eq_add_neg]
  erw [map_sub]
  exact hz

/-- At positive cutoff, solve the incidence equation for the translation parameter
as a function of a source point and a point of the test stratum. Regular values
give transverse translations by the chain rule. -/
private theorem slice (s : Stratum M) (a : M) (hf : Smooth P M f)
    (b : P → ℝ) (db : ContMDiff P.model 𝓘(ℝ,ℝ) ∞ b) :
    ∀ᵐ p : E M ∂volume, ∀ (g : P → M), Smooth P M g → ∀ x : P,
      x ∈ P.model.interior P → f x ∈ (extChartAt M.model a).source →
      g x ∈ (extChartAt M.model a).source →
      (extChartAt M.model a ∘ g) =ᶠ[𝓝 x] (fun z => extChartAt M.model a (f z) + (b z * b z) • p) →
      b x ≠ 0 → transverse P M g s x := by
  let e := extChartAt M.model a
  let I := P.model.prod s.domain.model
  let U := (P.model.interior P ∩ f ⁻¹' e.source ∩ {x | b x ≠ 0}) ×ˢ
    (s.incl ⁻¹' e.source)
  have op : IsOpen e.source := isOpen_extChartAt_source _
  have ou : IsOpen U := (((P.model.isOpen_interior (n := ∞) (by simp)).inter
    (op.preimage (show ContMDiff P.model M.model ∞ f from hf).continuous)).inter
      (isOpen_ne_fun db.continuous continuous_const)).prod
        (op.preimage (show ContMDiff s.domain.model M.model ∞ s.incl from s.embedded.1.1).continuous)
  have ui : U ⊆ I.interior (P × s.domain) := by
    unfold I
    rw [ModelWithCorners.interior_prod]
    intro z hz
    exact ⟨hz.1.1.1,(s.domain.model.isInteriorPoint_iff_not_isBoundaryPoint z.2).mpr
      (show z.2 ∉ s.domain.model.boundary s.domain by rw [s.closedFace]; simp)⟩
  let c := fun z : P × s.domain => b z.1 * b z.1
  let F := fun z : P × s.domain => (c z)⁻¹ • (e (s.incl z.2) - e (f z.1))
  have dc : ContMDiff I 𝓘(ℝ,ℝ) ∞ c :=
    (db.comp contMDiff_fst).mul (db.comp contMDiff_fst)
  have dF (z) (hz : z ∈ U) : ContMDiffAt I 𝓘(ℝ,E M) ∞ F z :=
    ((dc z).inv₀ (mul_ne_zero hz.1.2 hz.1.2)).smul
      (((chartD hz.2).comp z ((s.embedded.1.1 z.2).comp z contMDiffAt_snd)).sub
        ((chartD hz.1.1.2).comp z ((hf z.1).comp z contMDiffAt_fst)))
  filter_upwards [sard I F U ou ui dF] with p hp g hg x hx hfx hgx eq bx y he
  have hy : s.incl y ∈ e.source := he ▸ hgx
  have hu : (x,y) ∈ U := ⟨⟨⟨hx,hfx⟩,bx⟩,hy⟩
  have cp : c (x,y) ≠ 0 := mul_ne_zero bx bx
  have fp : F (x,y) = p := by
    have eg : e (s.incl y) = e (f x) + c (x,y) • p := by rw [← he]; exact eq.eq_of_nhds
    change (c (x,y))⁻¹ • (e (s.incl y) - e (f x)) = p
    rw [eg,add_sub_cancel_left,inv_smul_smul₀ cp]
  apply hit s a x y hg he hy
  have di : ContMDiffAt I 𝓘(ℝ,E M) ∞ (e ∘ s.incl ∘ Prod.snd) (x,y) :=
    (chartD hy).comp (x,y) ((s.embedded.1.1 y).comp (x,y) contMDiffAt_snd)
  have dg : ContMDiffAt I 𝓘(ℝ,E M) ∞ (e ∘ g ∘ Prod.fst) (x,y) :=
    (chartD hgx).comp (x,y) ((hg x).comp (x,y) contMDiffAt_fst)
  refine quotient (di.mdifferentiableAt (by simp)) (dg.mdifferentiableAt (by simp))
    ((dc _).mdifferentiableAt (by simp)) ((dF _ hu).mdifferentiableAt (by simp))
    ?_ cp (hp _ hu fp)
  filter_upwards [(continuous_fst.tendsto (x,y)).eventually eq,
    (dc.continuous.continuousAt.eventually_ne cp)] with z hz nz
  change e (s.incl z.2) - e (g z.1) = c z • (F z - F (x,y))
  rw [fp,smul_sub]
  change e (s.incl z.2) - e (g z.1) =
    c z • ((c z)⁻¹ • (e (s.incl z.2) - e (f z.1))) - _
  rw [smul_inv_smul₀ nz,sub_sub,show e (g z.1) = e (f z.1) + c z • p from hz]

/-- At zero cutoff the squared cutoff has zero derivative. Thus the perturbed map
has the same first derivative and preserves every previously transverse incidence. -/
private theorem stable (s : Stratum M) (a : M) (hf : Smooth P M f)
    (b : P → ℝ) (db : ContMDiff P.model 𝓘(ℝ,ℝ) ∞ b)
    (p : E M) {g : P → M} (hg : Smooth P M g) (x : P)
    (hfx : f x ∈ (extChartAt M.model a).source)
    (eq : (extChartAt M.model a ∘ g) =ᶠ[𝓝 x]
      (fun z => extChartAt M.model a (f z) + (b z * b z) • p))
    (he : g x = f x) (bx : b x = 0) (ht : transverse P M f s x) :
    transverse P M g s x := by
  let e := extChartAt M.model a
  have de := (chartD hfx).mdifferentiableAt (by simp)
  have df := (hf x).mdifferentiableAt (by simp)
  have dg := (hg x).mdifferentiableAt (by simp)
  have h := flat p (de.comp x df) ((db x).mdifferentiableAt (by simp)) eq bx
  have inj : Function.Injective (mvfderiv M.model e (f x)) :=
    (isInvertible_mfderiv_extChartAt hfx).injective
  have d : (mfderiv P.model M.model g x).toLinearMap =
      (mfderiv P.model M.model f x).toLinearMap := by
    apply LinearMap.ext
    intro v
    apply inj
    exact (mvfderiv_comp_apply_of_eq x de dg he v).symm.trans
      ((DFunLike.congr_fun h v).trans (mvfderiv_comp_apply x de df v))
  intro y hy
  erw [d]
  exact ht y (he.symm.trans hy)
private theorem tube {E : Type} [NormedAddCommGroup E] {A : Set P}
    (hA : IsCompact A) (p : E × P → Prop)
    (h : ∀ x ∈ A, ∀ᶠ z in 𝓝 ((0 : E),x), p z) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : E, ‖v‖ < r → ∀ x ∈ A, p (v,x) := by
  obtain ⟨U,V,ho,_,hu,hV,hs⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:E))) hA (isOpen_interior (s := {w | p w})) (by
      rintro ⟨t,y⟩ ⟨ht,hy⟩
      change t = 0 at ht
      subst t
      exact mem_interior_iff_mem_nhds.mpr (h y hy))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hu (mem_singleton _)))
  exact ⟨r,hr,fun v hv x hx => interior_subset (hs (show (v,x) ∈ U ×ˢ V from
    ⟨hr' (by simpa using hv),hV hx⟩))⟩


private theorem control (a : M) {K : Set P} (hk : IsCompact K) (cf : Continuous f)
    (ho : IsOpen O) (hf : ∀ x, (x,f x) ∈ O)
    (hs : MapsTo f K (extChartAt M.model a).source) :
    let e := extChartAt M.model a
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ y : E M, y ∈ range M.model →
      dist y (e (f x)) < r → y ∈ e.target ∧ (x,e.symm y) ∈ O := by
  let e := extChartAt M.model a
  let g := fun z : E M × P => z.1 + e (f z.2)
  obtain ⟨r,hr,sub⟩ := tube hk (fun z : E M × P => g z ∈ range M.model →
      g z ∈ e.target ∧ (z.2,e.symm (g z)) ∈ O) (by
    intro x hx
    have h := hs hx
    have cg : ContinuousAt g (0,x) :=
      continuousAt_fst.add ((continuousAt_extChartAt' h).comp (f := fun z : E M × P => f z.2)
        (cf.continuousAt.comp (f := Prod.snd) continuousAt_snd))
    have ht : g (0,x) ∈ e.target := by simpa [g] using e.map_source h
    have hc : ContinuousAt (fun z => (z.2,e.symm (g z))) (0,x) :=
      continuousAt_snd.prodMk_nhds ((continuousAt_extChartAt_symm'' ht).comp cg)
    filter_upwards [cg (extChartAt_target_union_compl_range_mem_nhds_of_mem ht),
      hc (ho.mem_nhds (by simpa [g,e.left_inv h] using hf x))] with z hz hO hy
    exact ⟨Or.resolve_right hz (fun hn => hn hy),hO⟩)
  refine ⟨r,hr,fun x hx y hy hd => ?_⟩
  have h := sub (y - e (f x)) (by rwa [← dist_eq_norm]) x hx
  simp only [g,sub_add_cancel] at h
  exact h hy

private theorem nearChart (a : M) {K : Set P} (hk : IsClosed K) (cf : Continuous f)
    (hs : MapsTo f K (extChartAt M.model a).source) {r : ℝ} (hr : 0 < r) :
    ∃ u : P → E M, ContMDiff P.model 𝓘(ℝ,E M) ∞ u ∧
      ∀ x ∈ K, u x ∈ range M.model ∧ dist (u x) (extChartAt M.model a (f x)) < r := by
  classical
  let e := extChartAt M.model a
  let t := fun x => if x ∈ K then range M.model ∩ Metric.ball (e (f x)) r else univ
  obtain ⟨u,hu⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const P.model
    (n := ⊤) (t := t) (by
      intro x
      unfold t
      split
      · exact M.model.convex_range.inter (convex_ball _ _)
      · exact convex_univ) (by
      intro x
      refine ⟨e (f x),?_⟩
      by_cases hx : x ∈ K
      · have h := (continuousAt_extChartAt' (hs hx)).comp cf.continuousAt
        filter_upwards [h (Metric.ball_mem_nhds _ hr)] with y hy
        unfold t
        split
        · exact ⟨extChartAt_target_subset_range _ (e.map_source (hs hx)),
            Metric.mem_ball'.mpr (Metric.mem_ball.mp hy)⟩
        · trivial
      · filter_upwards [hk.isOpen_compl.mem_nhds hx] with y hy
        simp [t,show y ∉ K from hy])
  exact ⟨u,u.contMDiff,fun x hx => by simpa only [t,ite_eq_left hx,mem_inter_iff,Metric.mem_ball] using hu x⟩

private def Good (P M : Space) (f : P → M) (x : P) := ContMDiffAt P.model M.model ∞ f x

/-- Smooth the coordinate map into the convex model range, then interpolate with
the original map in the chart. A uniform radius on the closed support controls
both chart membership and the graph throughout the deformation. -/
private theorem smoothPatch (a : M) {A : Set P} (ha : IsClosed A) (hc : IsClosed C)
    (hd : Disjoint A C) (cf : Continuous f) (ho : IsOpen O) (hf : ∀ x, (x,f x) ∈ O)
    (hs : MapsTo f A (extChartAt M.model a).source) :
    ∃ H, Deformation P M f C O H ∧
      ∀ x, x ∈ A ∨ Good P M f x → Good P M (fun y => H (1,y)) x := by
  classical
  let e := extChartAt M.model a
  have op : IsOpen e.source := isOpen_extChartAt_source _
  obtain ⟨W,hw,aw,kw⟩ := normal_exists_closure_subset ha
    ((op.preimage cf).inter hc.isOpen_compl) (subset_inter hs (disjoint_left.mp hd))
  obtain ⟨b,b0,b1,bb⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed P.model (n := ⊤)
    hw.isClosed_compl ha (disjoint_left.mpr fun _ h h' => h (aw h'))
  have ks : MapsTo f (closure W) e.source := fun _ h => (kw h).1
  obtain ⟨r,hr,sub⟩ := control a isClosed_closure.isCompact cf ho hf ks
  obtain ⟨u,du,hu⟩ := nearChart a isClosed_closure cf ks hr
  let v := fun (t : unitInterval) (x : P) =>
    (1 - t.val * b x) • e (f x) + (t.val * b x) • u x
  have ok (t : unitInterval) (x) (hx : x ∈ W) :
      v t x ∈ e.target ∧ (x,e.symm (v t x)) ∈ O := by
    have k := subset_closure hx
    apply sub x k
    all_goals
      have h0 := mul_nonneg t.property.1 (bb x).1
      have h1 := sub_nonneg.mpr (mul_le_one₀ t.property.2 (bb x).1 (bb x).2)
      have add : 1 - t.val * b x + t.val * b x = 1 := sub_add_cancel _ _
    · exact M.model.convex_range (extChartAt_target_subset_range _ (e.map_source (ks k)))
        (hu x k).1 h1 h0 add
    · exact convex_ball (e (f x)) r (Metric.mem_ball_self hr) (hu x k).2 h1 h0 add
  let H := fun z : unitInterval × P => if z.2 ∈ W then e.symm (v z.1 z.2) else f z.2
  have zero (t : unitInterval) (x) (h : b x = 0) : H (t,x) = f x := by
    simp only [H]
    split
    · next hx => simp [v,h,e.left_inv (ks (subset_closure hx))]
    · rfl
  have off (x) (hx : x ∉ W) : ∀ᶠ y in 𝓝 x, b y = 0 :=
    b0.filter_mono (nhds_le_nhdsSet hx)
  refine ⟨H,⟨continuous_iff_continuousAt.mpr ?_,?_,?_,?_⟩,?_⟩
  · rintro ⟨t,x⟩
    by_cases hx : x ∈ W
    · have cv : ContinuousAt (fun z : unitInterval × P => v z.1 z.2) (t,x) := by
        have ce : ContinuousAt (fun z : unitInterval × P => e (f z.2)) (t,x) :=
          (continuousAt_extChartAt' (ks (subset_closure hx))).comp
            (f := fun z : unitInterval × P => f z.2) (cf.comp continuous_snd).continuousAt
        have cb := b.contMDiff.continuous
        have cu := du.continuous
        unfold v
        have ct : ContinuousAt (fun z : unitInterval × P => z.1.val * b z.2) (t,x) :=
          ((continuous_subtype_val.comp continuous_fst).mul (cb.comp continuous_snd)).continuousAt
        exact ((continuousAt_const.sub ct).smul ce).add (ct.smul (cu.comp continuous_snd).continuousAt)
      apply ((continuousAt_extChartAt_symm'' (ok t x hx).1).comp
        (f := fun z : unitInterval × P => v z.1 z.2) cv).congr
      filter_upwards [(hw.preimage continuous_snd).mem_nhds
        (show (t,x) ∈ Prod.snd ⁻¹' W from hx)] with z hz
      exact (ite_eq_left (show z.2 ∈ W from hz)).symm
    · apply (cf.comp continuous_snd).continuousAt.congr
      filter_upwards [(continuous_snd.tendsto (t,x)).eventually (off x hx)] with z hz
      exact (zero z.1 z.2 hz).symm
  · intro x
    by_cases hx : x ∈ W
    · simp [H,hx,v,e.left_inv (ks (subset_closure hx))]
    · simp [H,hx]
  · intro t x hx
    exact ite_eq_right (fun h => (kw (subset_closure h)).2 hx)
  · intro t x
    unfold H
    split
    · next h => exact (ok t x h).2
    · exact hf x
  · intro x h
    by_cases hx : x ∈ W
    · have dv : ContMDiffAt P.model 𝓘(ℝ,E M) ∞ (v 1) x := by
        rcases h with h|h
        · apply (du x).congr_of_eventuallyEq
          filter_upwards [b1.filter_mono (nhds_le_nhdsSet h)] with y hy
          simp [v,hy]
        · have de := (contMDiffAt_extChartAt' (I := M.model) (x := a)
            (by simpa only [e,extChartAt_source] using ks (subset_closure hx))).comp x (show ContMDiffAt P.model M.model ∞ f x from h)
          have db := b.contMDiff x
          simp only [v, show (1 : unitInterval).val = 1 from rfl,one_mul]
          exact ((contMDiffAt_const.sub db).smul de).add (db.smul (du x))
      have d := ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a _
        (ok 1 x hx).1).comp x dv.contMDiffWithinAt
        (show MapsTo (v 1) W e.target from fun y hy => (ok 1 y hy).1)).contMDiffAt (hw.mem_nhds hx)
      apply d.congr_of_eventuallyEq
      filter_upwards [hw.mem_nhds hx] with y hy
      exact ite_eq_left hy
    · have d : ContMDiffAt P.model M.model ∞ f x := h.resolve_left (fun h => hx (aw h))
      apply d.congr_of_eventuallyEq
      filter_upwards [off x hx] with y hy
      exact zero 1 y hy

private theorem append {H J : unitInterval × P → M}
    (h : Deformation P M f C O H)
    (j : Deformation P M (fun x => H (1,x)) C O J) :
    ∃ G, Deformation P M f C O G ∧ (∀ x, G (1,x) = J (1,x)) ∧
      ∀ t, (∃ u, ∀ x, G (t,x) = H (u,x)) ∨ (∃ u, ∀ x, G (t,x) = J (u,x)) := by
  let f₀ : C(P,M) := ⟨f,by
    rw [← funext h.2.1]
    exact h.1.comp (continuous_const.prodMk continuous_id)⟩
  let f₁ : C(P,M) := ⟨fun x => H (1,x), h.1.comp (continuous_const.prodMk continuous_id)⟩
  let f₂ : C(P,M) := ⟨fun x => J (1,x), j.1.comp (continuous_const.prodMk continuous_id)⟩
  let A : f₀.Homotopy f₁ := ⟨⟨H,h.1⟩,h.2.1,fun _ => rfl⟩
  let B : f₁.Homotopy f₂ := ⟨⟨J,j.1⟩,j.2.1,fun _ => rfl⟩
  have sl (t : unitInterval) :
      (∃ u, ∀ x, A.trans B (t,x) = H (u,x)) ∨ (∃ u, ∀ x, A.trans B (t,x) = J (u,x)) := by
    by_cases ht : t.val ≤ 1 / 2
    · left
      refine ⟨⟨2*t.val,by constructor <;> linarith [t.property.1]⟩,fun x => ?_⟩
      rw [ContinuousMap.Homotopy.trans_apply,dite_eq_left ht]
      rfl
    · right
      refine ⟨⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩,fun x => ?_⟩
      rw [ContinuousMap.Homotopy.trans_apply,dite_eq_right ht]
      rfl
  refine ⟨A.trans B,⟨(A.trans B).continuous,(A.trans B).map_zero_left,?_,?_⟩,
    (A.trans B).map_one_left,sl⟩
  · intro t x hx
    rcases sl t with ⟨u,hu⟩|⟨u,hu⟩
    · exact (hu x).trans (h.2.2.1 u x hx)
    · exact (hu x).trans ((j.2.2.1 u x hx).trans (h.2.2.1 1 x hx))
  · intro t x
    rcases sl t with ⟨u,hu⟩|⟨u,hu⟩
    · rw [hu]; exact h.2.2.2 u x
    · rw [hu]; exact j.2.2.2 u x


/-- At each finite induction step reserve a chart for the last patch
by tightening the graph constraint on its closed core. -/
private theorem patching (Q : (P → M) → P → Prop) (R : (P → M) → Prop)
    (hR : R f) (cf : Continuous f) (ho : IsOpen O) (hf : ∀ x, (x,f x) ∈ O)
    {D : Set P} (hd : IsCompact D)
    (loc : ∀ x ∈ D, ∃ A ∈ 𝓝 x, IsClosed A ∧ ∃ V : Set M, IsOpen V ∧ MapsTo f A V ∧
      ∀ (g : P → M) (B : Set (P × M)), R g → Continuous g → IsOpen B →
        (∀ y, (y,g y) ∈ B) → MapsTo g A V →
        ∃ H, Deformation P M g C B H ∧ (∀ t, R (fun y => H (t,y))) ∧
          ∀ y, y ∈ A ∨ Q g y → Q (fun z => H (1,z)) y) :
    ∃ H, Deformation P M f C O H ∧ (∀ t, R (fun y => H (t,y))) ∧
      ∀ y, y ∈ D ∨ Q f y → Q (fun z => H (1,z)) y := by
  classical
  choose! A ha hcl V hv hm step using loc
  obtain ⟨I,hI,cover⟩ := hd.elim_nhds_subcover A ha
  suffices h : ∃ H, Deformation P M f C O H ∧ (∀ t, R (fun y => H (t,y))) ∧
      ∀ y, y ∈ (⋃ i ∈ I, A i) ∨ Q f y → Q (fun z => H (1,z)) y by
    obtain ⟨H,h,d,q⟩ := h
    exact ⟨H,h,d,fun y hy => q y (hy.imp_left fun h => cover h)⟩
  clear cover
  induction I using Finset.induction_on generalizing O with
  | empty =>
    refine ⟨fun z => f z.2,⟨cf.comp continuous_snd,fun _ => rfl,fun _ _ _ => rfl,
      fun _ => hf⟩,fun _ => hR,fun y hy => ?_⟩
    exact hy.resolve_left (by simp)
  | @insert x I hx ih =>
    have xd := hI x (Finset.mem_insert_self _ _)
    let B := O ∩ (Prod.fst ⁻¹' (A x)ᶜ ∪ Prod.snd ⁻¹' V x)
    have ob : IsOpen B := ho.inter (((hcl x xd).isOpen_compl.preimage continuous_fst).union
      ((hv x xd).preimage continuous_snd))
    have fb (y) : (y,f y) ∈ B :=
      ⟨hf y, or_iff_not_imp_left.mpr fun h => hm x xd (not_not.mp h)⟩
    obtain ⟨H,h,d,q⟩ := ih ob fb (fun i hi => hI i (Finset.mem_insert_of_mem hi))
    obtain ⟨J,j,d',q'⟩ := step x xd _ O (d 1) (h.1.comp (continuous_const.prodMk continuous_id))
      ho (fun y => (h.2.2.2 1 y).1) (fun y hy => (h.2.2.2 1 y).2.resolve_left fun hn => hn hy)
    obtain ⟨G,g,eg,sl⟩ := append
      (O := O) (H := H) (f := f) (C := C)
      ⟨h.1,h.2.1,h.2.2.1,fun t y => (h.2.2.2 t y).1⟩ j
    refine ⟨G,g,?_,?_⟩
    · intro t
      rcases sl t with ⟨u,hu⟩|⟨u,hu⟩
      · rw [funext hu]; exact d u
      · rw [funext hu]; exact d' u
    · intro y hy
      rw [funext eg]
      apply q' y
      simp only [Finset.set_biUnion_insert,mem_union] at hy
      exact (or_assoc.mp hy).imp_right (q y)

theorem smoothing : PositionSpec.smoothing := by
  rintro P M _ f C O cf hc ⟨D,od,cd,df⟩ ho hf
  obtain ⟨H,h,_,q⟩ := patching (Good P M) (fun _ => True)
    (C := C) trivial cf ho hf od.isClosed_compl.isCompact (by
      intro x hx
      let V := (extChartAt M.model (f x)).source
      have op : IsOpen V := isOpen_extChartAt_source _
      obtain ⟨A,ha,hcl,sub⟩ := exists_mem_nhds_isClosed_subset
        (((op.preimage cf).inter hc.isOpen_compl).mem_nhds
          (show x ∈ f ⁻¹' V ∩ Cᶜ from ⟨mem_extChartAt_source _,fun h => hx (cd h)⟩))
      refine ⟨A,ha,hcl,V,op,fun _ h => (sub h).1,?_⟩
      intro g B _ cg ob gb mg
      obtain ⟨J,j,q⟩ := smoothPatch (f x) hcl hc
        (disjoint_left.mpr fun _ h => (sub h).2) cg ob gb mg
      exact ⟨J,j,fun _ => trivial,q⟩)
  exact ⟨H,h,fun x => q x (or_iff_not_imp_left.mpr fun hx =>
    (df x (not_not.mp hx)).contMDiffAt (od.mem_nhds (not_not.mp hx)))⟩

private def region (M : Space) (a : M) :=
  (extChartAt M.model a).source ∩ (extChartAt M.model a) ⁻¹' interior (extChartAt M.model a).target

private theorem regionOpen (a : M) : IsOpen (region M a) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact inter_mem ((isOpen_extChartAt_source a).mem_nhds hx.1)
    ((continuousAt_extChartAt' hx.1) (isOpen_interior.mem_nhds hx.2))

private theorem shiftControl (a : M) {K : Set P} (hk : IsCompact K) (cf : Continuous f)
    (ho : IsOpen O) (hf : ∀ x, (x,f x) ∈ O)
    (hs : MapsTo f K (region M a)) :
    let e := extChartAt M.model a
    ∃ r : ℝ, 0 < r ∧ ∀ v : E M, ‖v‖ < r → ∀ x ∈ K,
      e (f x) + v ∈ e.target ∧ (x,e.symm (e (f x) + v)) ∈ O := by
  let e := extChartAt M.model a
  let g := fun z : E M × P => e (f z.2) + z.1
  apply tube hk (fun z : E M × P => g z ∈ e.target ∧ (z.2,e.symm (g z)) ∈ O)
  intro x hx
  have h := (hs hx).1
  have cg : ContinuousAt g (0,x) :=
    ((continuousAt_extChartAt' h).comp (f := fun z : E M × P => f z.2)
      (cf.comp continuous_snd).continuousAt).add continuousAt_fst
  have ht : g (0,x) ∈ interior e.target := by simp only [g,add_zero]; exact (hs hx).2
  have hc : ContinuousAt (fun z => (z.2,e.symm (g z))) (0,x) :=
    continuousAt_snd.prodMk_nhds ((continuousAt_extChartAt_symm'' (interior_subset ht)).comp cg)
  filter_upwards [cg (mem_interior_iff_mem_nhds.mp ht),
    hc (ho.mem_nhds (by simpa [g,e.left_inv h] using hf x))] with z hz hO
  exact ⟨hz,hO⟩

/-- Choose a parameter in the small ball outside the finite union of Sard null
sets. Use the radial segment for the homotopy and the squared cutoff for its support. -/
private theorem shiftPatch {r : ℕ} (s : Fin r → Stratum M) (a : M) {A : Set P}
    (ha : IsClosed A) (hc : IsClosed C) (bd : P.model.boundary P ⊆ C)
    (hd : Disjoint A C) (df : Smooth P M f) (cf : Continuous f)
    (ho : IsOpen O) (hf : ∀ x, (x,f x) ∈ O) (hs : MapsTo f A (region M a)) :
    ∃ H, Deformation P M f C O H ∧ (∀ t, Smooth P M (fun y => H (t,y))) ∧
      ∀ x, x ∈ A ∨ (∀ i, transverse P M f (s i) x) →
        ∀ i, transverse P M (fun y => H (1,y)) (s i) x := by
  classical
  let e := extChartAt M.model a
  obtain ⟨W,hw,aw,kw⟩ := normal_exists_closure_subset ha
    (((regionOpen a).preimage cf).inter hc.isOpen_compl) (subset_inter hs (disjoint_left.mp hd))
  obtain ⟨b,b0,b1,bb⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed P.model (n := ⊤)
    hw.isClosed_compl ha (disjoint_left.mpr fun _ h h' => h (aw h'))
  have ks : MapsTo f (closure W) (region M a) := fun _ h => (kw h).1
  have src (x) (hx : x ∈ W) : f x ∈ e.source := (ks (subset_closure hx)).1
  obtain ⟨δ,hδ,sub⟩ := shiftControl a isClosed_closure.isCompact cf ho hf ks
  obtain ⟨p,hp,reg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.measure_ball_pos (volume : Measure (E M)) 0 hδ).ne'
      (ae_restrict_of_ae (ae_all_iff.mpr (fun i => slice (s i) a df b b.contMDiff)))
  let v := fun (t : unitInterval) (x : P) =>
    e (f x) + (t.val * (b x * b x)) • p
  have ok (t : unitInterval) (x) (hx : x ∈ W) :
      v t x ∈ e.target ∧ (x,e.symm (v t x)) ∈ O := by
    apply sub _ _ _ (subset_closure hx)
    have h0 := (bb x).1
    have h1 := (bb x).2
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg t.property.1 (mul_nonneg h0 h0))]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (mul_le_one₀ t.property.2 (mul_nonneg h0 h0) (mul_le_one₀ h1 h0 h1)))
        (by simpa using hp)
  let H := fun z : unitInterval × P => if z.2 ∈ W then e.symm (v z.1 z.2) else f z.2
  have zero (t : unitInterval) (x) (h : b x = 0) : H (t,x) = f x := by
    by_cases hx : x ∈ W
    · simp [H,hx,v,h,e.left_inv (src x hx)]
    · simp [H,hx]
  have off (x) (hx : x ∉ W) : ∀ᶠ y in 𝓝 x, b y = 0 :=
    b0.filter_mono (nhds_le_nhdsSet hx)
  have smooth (t : unitInterval) : Smooth P M (fun y => H (t,y)) := by
    intro x
    by_cases hx : x ∈ W
    · have db := b.contMDiff x
      have dv : ContMDiffAt P.model 𝓘(ℝ,E M) ∞ (v t) x :=
        ((chartD (src x hx)).comp x (df x)).add
          ((contMDiffAt_const.mul (db.mul db)).smul contMDiffAt_const)
      have d := ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a _
        (ok t x hx).1).comp x dv.contMDiffWithinAt
        (show MapsTo (v t) W e.target from fun y hy => (ok t y hy).1)).contMDiffAt (hw.mem_nhds hx)
      apply d.congr_of_eventuallyEq
      filter_upwards [hw.mem_nhds hx] with y hy
      exact ite_eq_left hy
    · apply (df x).congr_of_eventuallyEq
      filter_upwards [off x hx] with y hy
      exact zero t y hy
  refine ⟨H,⟨continuous_iff_continuousAt.mpr ?_,?_,?_,?_⟩,smooth,?_⟩
  · rintro ⟨t,x⟩
    by_cases hx : x ∈ W
    · have cv : ContinuousAt (fun z : unitInterval × P => v z.1 z.2) (t,x) := by
        have ce : ContinuousAt (fun z : unitInterval × P => e (f z.2)) (t,x) :=
          (continuousAt_extChartAt' (src x hx)).comp
            (f := fun z : unitInterval × P => f z.2) (cf.comp continuous_snd).continuousAt
        have cb := b.contMDiff.continuous.comp (continuous_snd (X := unitInterval))
        exact ce.add (((continuous_subtype_val.comp continuous_fst).mul
          (cb.mul cb)).continuousAt.smul continuousAt_const)
      apply ((continuousAt_extChartAt_symm'' (ok t x hx).1).comp
        (f := fun z : unitInterval × P => v z.1 z.2) cv).congr
      filter_upwards [(hw.preimage continuous_snd).mem_nhds
        (show (t,x) ∈ Prod.snd ⁻¹' W from hx)] with z hz
      exact (ite_eq_left (show z.2 ∈ W from hz)).symm
    · apply (cf.comp continuous_snd).continuousAt.congr
      filter_upwards [(continuous_snd.tendsto (t,x)).eventually (off x hx)] with z hz
      exact (zero z.1 z.2 hz).symm
  · intro x
    by_cases hx : x ∈ W
    · simp [H,hx,v,e.left_inv (src x hx)]
    · simp [H,hx]
  · intro t x hx
    exact ite_eq_right (fun h => (kw (subset_closure h)).2 hx)
  · intro t x
    unfold H
    split
    · next h => exact (ok t x h).2
    · exact hf x
  · intro x h i
    by_cases hx : x ∈ W
    · have eq : (e ∘ fun y => H (1,y)) =ᶠ[𝓝 x]
          (fun z => e (f z) + (b z * b z) • p) := by
        filter_upwards [hw.mem_nhds hx] with y hy
        simp only [Function.comp_apply,H,ite_eq_left hy,e.right_inv (ok 1 y hy).1]
        simp [v]
      by_cases bx : b x = 0
      · exact stable (s i) a df b b.contMDiff p (smooth 1) x (src x hx) eq (zero 1 x bx) bx
          ((h.resolve_left fun ha' => one_ne_zero ((b1.self_of_nhdsSet x ha').symm.trans bx)) i)
      · have xi := (P.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
          (fun h => (kw (subset_closure hx)).2 (bd h))
        have hsrc : H (1,x) ∈ e.source := by
          simp only [H,ite_eq_left hx]
          exact e.map_target (ok 1 x hx).1
        exact reg i _ (smooth 1) x xi (src x hx) hsrc eq bx
    · have ht := (h.resolve_left (fun ha' => hx (aw ha'))) i
      have eg : (fun y => H (1,y)) =ᶠ[𝓝 x] f := by
        filter_upwards [off x hx] with y hy
        exact zero 1 y hy
      intro y hy
      have der : mfderiv P.model M.model (fun z => H (1,z)) x =
          mfderiv P.model M.model f x := eg.mfderiv_eq
      erw [der]
      exact ht y (eg.eq_of_nhds.symm.trans hy)

theorem simultaneous : PositionSpec.simultaneous := by
  intro P M _ r s S unionS closedS inside f C U O df hc bd disj ou fu ho hf
  have cf := (show ContMDiff P.model M.model ∞ f from df).continuous
  have oi : IsOpen (M.model.interior M) := M.model.isOpen_interior (n := ∞) (by simp)
  have sub : f ⁻¹' S ⊆ (U \ C) ∩ f ⁻¹' M.model.interior M :=
    fun _ h => ⟨⟨fu h,fun h' => disjoint_left.mp disj h' h⟩,inside h⟩
  obtain ⟨W,hw,fw,kw⟩ := normal_exists_closure_subset (closedS.preimage cf)
    ((ou.sdiff hc).inter (oi.preimage cf)) sub
  let K := closure W
  let B := O ∩ (Prod.fst ⁻¹' Kᶜ ∪ Prod.snd ⁻¹' M.model.interior M)
  have ob : IsOpen B := ho.inter ((isClosed_closure.isOpen_compl.preimage continuous_fst).union
    (oi.preimage continuous_snd))
  have fb (x) : (x,f x) ∈ B :=
    ⟨hf x,or_iff_not_imp_left.mpr fun h => (kw (not_not.mp h)).2⟩
  have bw : P.model.boundary P ⊆ Wᶜ :=
    fun _ h h' => (kw (subset_closure h')).1.2 (bd h)
  let Q := fun (g : P → M) x => ∀ i, transverse P M g (s i) x
  obtain ⟨H,h,d,q⟩ := patching Q (Smooth P M) (C := Wᶜ) df cf ob fb
    (closedS.preimage cf).isCompact (by
      intro x hx
      have mem : f x ∈ region M (f x) :=
        ⟨mem_extChartAt_source _,M.model.isInteriorPoint_iff.mp (inside hx)⟩
      obtain ⟨A,ha,hcl,hA⟩ := exists_mem_nhds_isClosed_subset
        ((((regionOpen (f x)).preimage cf).inter hw).mem_nhds
          (show x ∈ f ⁻¹' region M (f x) ∩ W from ⟨mem,fw hx⟩))
      exact ⟨A,ha,hcl,region M (f x),regionOpen _,fun _ h => (hA h).1,
        fun _ _ dg cg o g m => shiftPatch s (f x) hcl hw.isClosed_compl bw
          (disjoint_left.mpr fun _ h hn => hn (hA h).2) dg cg o g m⟩)
  refine ⟨H,K,⟨h.1,h.2.1,fun t x hx => h.2.2.1 t x
    (fun hw' => (kw (subset_closure hw')).1.2 hx),fun t x => (h.2.2.2 t x).1⟩,
    isClosed_closure.isCompact,kw,fun t x hx => h.2.2.1 t x (fun h => hx (subset_closure h)),
    fun t x hx => (h.2.2.2 t x).2.resolve_left (fun hn => hn hx),d,?_⟩
  intro i x
  apply q x _ i
  by_cases hx : f x ∈ S
  · exact Or.inl hx
  · right
    intro j y he
    exfalso
    apply hx
    rw [unionS]
    exact mem_iUnion.mpr ⟨j,y,he.symm⟩

end IndexGeometry.TOP08.Position
