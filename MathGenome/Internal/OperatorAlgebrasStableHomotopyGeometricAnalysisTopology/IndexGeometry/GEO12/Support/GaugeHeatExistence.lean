import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeHeatExistence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeHeatSystem
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC06_05

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius Manifold ContDiff Topology
open Set Filter
namespace IndexGeometry.GEO12.GaugeHeat
open Gauge Geometry C606 Sobolev Parabolic Parabolic.Systems
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {M : Manifold} {r : ℕ} {P : Frames M r} {m : RiemannianMetric M}
  {V : M → Set M} (D : ModelData P m V) {I : Set ℝ} {u : Path D.E}
  {A₀ : LocalForms M r}

private def localEval (a b x : M) (w : Tangent M x) :
    Vec D.E →ₗ[ℝ] Gauge.Mat r where
  toFun c := D.decode a x ((D.E.coord b x).symm c) (fun _ => w)
  map_add' := by intros; simp
  map_smul' := by intros; simp

private lemma expandEval (a b x : M) (w : Tangent M x) (v : D.E.fiber x) :
    D.decode a x v (fun _ => w) =
      ∑ k, D.E.coord b x v k • localEval D a b x w (Pi.single k 1) := by
  have h : D.E.coord b x v = ∑ k, D.E.coord b x v k •
      (Pi.single k 1 : Vec D.E) := by
    conv_lhs => rw [← LinearMap.sum_single_apply (fun _ : Fin D.E.rank => ℝ) (D.E.coord b x v)]
    apply Finset.sum_congr rfl
    intro k _
    ext l
    by_cases hl : l = k <;> simp [hl]
  have he := congrArg (localEval D a b x w) h
  simp only [map_sum, map_smul] at he
  simpa only [localEval, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply] using he

private lemma coord_joint (hu : SmoothPath I u) (b : M) (k : Fin D.E.rank) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => D.E.coord b z.2 (u z.1 z.2) k) (I ×ˢ patch D.E b) := by
  have hc : ContMDiffOn M.model 𝓘(ℝ, X M) ∞ (chart b) (patch D.E b) := by
    apply ContMDiffOn.mono _ (show patch D.E b ⊆ (chart b).source from inter_subset_left)
    rw [show (chart b).source = _ from extChartAt_source (I := M.model) b]
    exact contMDiffOn_extChartAt
  have hp : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, X M × ℝ) ∞
      (fun z : ℝ × M => (chart b z.2,z.1)) (I ×ˢ patch D.E b) :=
    (hc.comp contMDiffOn_snd (fun _ hz => hz.2)).prodMk_space contMDiffOn_fst
  apply ((contDiffOn_pi.mp (hu b) k).contMDiffOn.comp hp
    (fun z hz => ⟨⟨z.2,⟨hz.2,mem_univ _⟩,rfl⟩,hz.1⟩)).congr
  intro z hz
  exact congrArg (fun y => D.E.coord b y (u z.1 y) k) ((chart b).left_inv hz.2.1).symm

private lemma decoded_path (hu : SmoothPath I u) (h₀ : Connection P A₀) :
    PathOn P I (fun t => connectionOf D A₀ (u t)) := by
  refine ⟨fun t ht => connection_of_section D h₀ (QuasilinearLocal.smooth_slice hu ht), ?_⟩
  intro a U ho hU X hX i j
  have base : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℂ) ∞
      (fun z : ℝ × M => part (A₀ a) z.2 (X z.2) i j) (I ×ˢ U) :=
    ((h₀.1 a).1 U ho hU (fun _ => X) (fun _ => hX) i j).comp
      contMDiffOn_snd (fun _ hz => hz.2)
  apply base.add
  intro z hz
  let b := z.2
  let W := U ∩ patch D.E b
  have op : IsOpen (patch D.E b) :=
    (isOpen_extChartAt_source b).inter (D.E.opened b)
  have hb : b ∈ patch D.E b := ⟨mem_extChartAt_source b,D.E.covers b⟩
  have hs (k : Fin D.E.rank) : D.E.SectionOn (D.E.patch b)
      (fun y => (D.E.coord b y).symm (Pi.single k 1)) :=
    fun c l => (D.E.transition c b _ l).mono (fun _ hy => ⟨hy.2,hy.1⟩)
  have hl (k : Fin D.E.rank) : ScalarOn M W (fun y =>
      localEval D a b y (X y) (Pi.single k 1) i j) :=
    D.smooth _ (D.E.opened b) _ (hs k) a W (ho.inter op)
      (fun _ hy => ⟨hy.2.2,hU hy.1⟩) (fun _ => X)
      (fun _ => hX.mono inter_subset_left) i j
  have h : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × M => D.decode a p.2 (u p.1 p.2) (fun _ => X p.2) i j) (I ×ˢ W) := by
    apply (contMDiffOn_finsetSum (t := Finset.univ)
      (f := fun k (p : ℝ × M) => D.E.coord b p.2 (u p.1 p.2) k •
        localEval D a b p.2 (X p.2) (Pi.single k 1) i j)
      (fun k _ => ((coord_joint D hu b k).mono
        (show I ×ˢ W ⊆ I ×ˢ patch D.E b from fun _ hp => ⟨hp.1,hp.2.2⟩)).smul
        ((hl k).comp contMDiffOn_snd (fun _ hp => hp.2)))).congr
    intro p _
    rw [expandEval D a b, Matrix.sum_apply]
    rfl
  apply (h z ⟨hz.1,hz.2,hb⟩).mono_of_mem_nhdsWithin
  have n : Prod.snd ⁻¹' patch D.E b ∈ 𝓝 z := continuous_snd.continuousAt (op.mem_nhds hb)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds n] with p hp hq
    using ⟨hp.1,hp.2,hq⟩

private lemma decoded_deriv (hu : SmoothPath I u) {t : ℝ} (ht : t ∈ I)
    (a x : M) (w : Tangent M x) :
    HasDerivWithinAt (fun s => part (connectionOf D A₀ (u s) a) x w)
      (D.decode a x (timeDerivative I u t x) (fun _ => w)) I t := by
  have hd := ((C06_05.fixed_point_smooth hu x).differentiableOn
    (by simp) t ht).hasDerivWithinAt
  let L := (localEval D a x x w).toContinuousLinearMap
  have h := (L.hasFDerivAt.comp_hasDerivWithinAt t hd).const_add (part (A₀ a) x w)
  change HasDerivWithinAt (fun s => part (A₀ a) x w +
    D.decode a x ((D.E.coord x x).symm (D.E.coord x x (u s x))) (fun _ => w))
    (D.decode a x (timeDerivative I u t x) (fun _ => w)) I t at h
  simp only [LinearEquiv.symm_apply_apply] at h
  exact h

theorem fixed_exists : fixedExists := by
  intro hp M hM r P m A₀ h₀
  obtain ⟨V,D,Q,hQ,had,realize⟩ := system_exists hp hM P m A₀ h₀
  have hz : D.E.SectionOn univ 0 := by
    intro a i
    simp only [Pi.zero_apply, map_zero]
    exact contMDiffOn_const
  obtain ⟨T,hT,u,hu,hsol⟩ := C06_05.smooth_short_time D.G Q 0 hQ (Or.inl rfl) 0 0 hz had
  refine ⟨T,hT,fun t => connectionOf D A₀ (u t),decoded_path D hsol.1 h₀,?_,?_⟩
  · intro a x _
    simp [hu,connectionOf]
  intro t ht a
  obtain ⟨ha,he⟩ := hsol.2 t ht
  obtain ⟨F,hF,hr⟩ := realize (u t) (QuasilinearLocal.smooth_slice hsol.1 ht) t ha a
  refine ⟨F,hF,?_⟩
  intro x hx w
  have hd := decoded_deriv D (A₀ := A₀) hsol.1 ht a x w
  rw [he] at hd
  simpa only [evolution, Pi.zero_apply, add_zero, hr x hx w, ite_true] using hd

end IndexGeometry.GEO12.GaugeHeat
