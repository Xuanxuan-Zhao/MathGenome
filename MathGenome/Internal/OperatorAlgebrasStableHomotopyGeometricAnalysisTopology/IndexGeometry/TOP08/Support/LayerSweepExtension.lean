import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LayerSweepExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LayerPosition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BirthTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BandSphereIsotopy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Isotopy

noncomputable section
namespace IndexGeometry.TOP08.LayerSweepExtension
open JointTopology HandleData MorseData SideMorse TestSphere LayerFramedBands Set
open SmoothManifolds.ModelData LayerPosition SideMorse.Simultaneous.Avoidance
open Filter Topology
open scoped ContDiff
variable {d q r : ℕ} {R : Region.{0} d} {J : Height R} {b : ℝ}
set_option maxHeartbeats 900000

open Longitude.Atlas in
lemma lateModel (W : Window J q (r+1)) (hne : W.nextFeet.Nonempty) :
    Nonempty (Model J W.c) := by
  have pos := ((layerSize W.high).resolve_left (fun h => hne.ne_empty h.2.1)).1
  obtain ⟨t,j,⟨P⟩⟩ := Shrink.endPiece ((layerBatch W.high).resolve_left
    (fun h => pos.ne' h.1))
  have cov : ∀ x : level J.h W.c, Covered d (plotsOn R _) x := by
    have eq : level J.h W.c = level J.reverse.h (1-W.c) := by
      change _ = level J.down _
      rw [J.downLevel,sub_sub_cancel]
    rw [eq]
    intro x
    obtain ⟨U,φ,o,m,h,hφ⟩ := BirthTransport.Centers.patches P.reverse x
    rw [← h]
    apply pushChart (C := R) hφ
    let _ : Nonempty U := ⟨⟨0,m⟩⟩
    let e : OpenPartialHomeomorph U (HandleData.V d) :=
      IsOpenEmbedding.toOpenPartialHomeomorph _ o.isOpenEmbedding_subtypeVal
    let L : HandleData.V d ≃L[ℝ] Euclidean d :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [HandleData.V,Euclidean])
    let l := L.toHomeomorph.trans (full d).toHomeomorph.symm
    refine ⟨e.trans l.toOpenPartialHomeomorph,?_,trivial,trivial⟩
    intro n s p y _ _
    change ambient Subtype.val s p y ↔ ambient (L ∘ Subtype.val) s p y
    constructor
    · exact fun a => Surgery.Radial.ambient_comp a isOpen_univ (mem_univ _) L.contDiff.contDiffOn
    intro a
    have k := Surgery.Radial.ambient_comp a isOpen_univ (mem_univ _) L.symm.contDiff.contDiffOn
    simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using k
  obtain ⟨D⟩ := sliceOfCover (H := J) (b := W.c) cov
  exact ⟨⟨D.M,D.dim,D.boundary,D.inc,D.emb,D.image,D.compare⟩⟩

variable {U V : unitInterval × Surgery.S q → R.W.X}

def into (D : Model J b) (h : Stage J b U) (p : unitInterval × Surgery.S q) : D.M :=
  D.equiv.symm ⟨U p,h.atLevel p⟩

lemma stageInto (D : Model J b) (h : Stage J b U) :
    BandSphereIsotopySpec.Stage (M := D.M) (into D h) := by
  refine ⟨D.equiv.symm.continuous.comp (h.continuous.subtype_mk h.atLevel),
    fun t _ _ e => h.inj t (congrArg Subtype.val (D.equiv.symm.injective e)),?_⟩
  intro n s o g cg
  have test (f : s → unitInterval) := D.plots
    (fun x => ⟨U (f x,g x),h.atLevel _⟩) o
  exact ⟨fun f hf hg => (test f).mp ((h.tests cg).1 f hf hg),
    fun t ht => (h.tests cg).2 t ((test (fun _ => t)).mpr ht)⟩

/-- Compose a family smooth up to both time faces with a variable time plot. -/
lemma familyPlot (M : GEO12.Manifold) (f : unitInterval × M → M)
    (hf : IsSmoothPathFamily M.presentation M.presentation f)
    {n : ℕ} {s : Set (Euclidean n)} (t : s → unitInterval) (p : s → M) (x : s)
    (ht : ambient Subtype.val s t x) (hp : charts M.presentation s p x) :
    charts M.presentation s (fun y => f (t y,p y)) x := by
  let z := fun y => (t y,p y)
  obtain ⟨c,hc,m⟩ := M.presentation.smoothStructure.property.1.1 (p x)
  obtain ⟨e,he,k⟩ := M.presentation.smoothStructure.property.1.1 (f (z x))
  obtain ⟨U,o,u,G,hG,eq⟩ := hf.2 (z x) c hc e he m k
  obtain ⟨A,a,i,T,hT,et⟩ := ht
  have ct : ContinuousAt t x := IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
    (((hT.continuousOn.continuousAt (a.mem_nhds i)).comp continuousAt_subtype_val).congr et)
  have cz : ContinuousAt z x := ct.prodMk_nhds hp.1
  refine (DGlue.testChart M.presentation he s (f ∘ z) x k).mpr
    ⟨hf.1.continuousAt.comp cz,?_⟩
  obtain ⟨B,b,j,P,hP,ep⟩ := hp.2 c hc m
  let L := fun y => (T y,P y)
  have hL : ContDiffOn ℝ ∞ L (A ∩ B) :=
    (hT.mono inter_subset_left).prodMk (hP.mono inter_subset_right)
  have el : ∀ᶠ y in 𝓝 x, L y.val = ((t y).val,(c (p y)).val) := by
    filter_upwards [et,ep] with y h g using Prod.ext h g
  refine ⟨(A ∩ B) ∩ L ⁻¹' U,hL.continuousOn.isOpen_inter_preimage (a.inter b) o,
    ⟨⟨i,j⟩,show L x.val ∈ U by rw [el.self_of_nhds]; exact u⟩,
    G ∘ L,hG.comp (hL.mono inter_subset_left) (fun _ h => h.2),?_⟩
  filter_upwards [el,cz.eventually eq] with y h g
  exact (congrArg G h).trans g

def onTrack (D : Model J b) (f : unitInterval × D.M → D.M) (p : Track J b) : Track J b :=
  (D.equiv (f (p.2,D.equiv.symm p.1)),p.2)

lemma onTrackPlot (D : Model J b) (f : unitInterval × D.M → D.M)
    (hf : IsSmoothPathFamily D.M.presentation D.M.presentation f)
    {n : ℕ} {s : Set (Euclidean n)} (p : s → Track J b) (x : s)
    (h : trackPlots J b s p x) : trackPlots J b s (onTrack D f ∘ p) x := by
  refine ⟨(D.plots _ _).mpr ?_,h.2⟩
  have a := familyPlot D.M f hf (Prod.snd ∘ p) _ x h.2 ((D.plots (Prod.fst ∘ p) x).mp h.1)
  simpa only [Function.comp_def,onTrack,Homeomorph.symm_apply_apply] using a

lemma pull (D : Model J b) (f g : unitInterval × D.M → D.M)
    (hf : IsAmbientIsotopy D.M.presentation f)
    (hg : IsSmoothPathFamily D.M.presentation D.M.presentation g)
    (inv : ∀ t, Function.LeftInverse (fun y => g (t,y)) (fun y => f (t,y)) ∧
      Function.RightInverse (fun y => g (t,y)) (fun y => f (t,y)))
    (K : Set D.M) (compact : IsCompact K) (fixed : ∀ t y, y ∉ K → f (t,y) = y) :
    ∃ I : Isotopy J b, Supported I ∅ ∧
      ∀ x t, I.move (x,t) = D.equiv (f (t,D.equiv.symm x)) := by
  have cont (u : unitInterval × D.M → D.M) (hu : Continuous u) : Continuous (onTrack D u) :=
    (D.equiv.continuous.comp (hu.comp (continuous_snd.prodMk
      (D.equiv.symm.continuous.comp continuous_fst)))).prodMk continuous_snd
  have undo (u v : unitInterval × D.M → D.M) (h : ∀ t x, u (t,v (t,x)) = x) :
      Function.LeftInverse (onTrack D u) (onTrack D v) := by
    rintro ⟨x,t⟩
    simp only [onTrack,Homeomorph.symm_apply_apply,h,Homeomorph.apply_symm_apply]
  let e : Track J b ≃ₜ Track J b :=
    { toFun := onTrack D f
      invFun := onTrack D g
      left_inv := undo g f (fun t => (inv t).1)
      right_inv := undo f g (fun t => (inv t).2)
      continuous_toFun := cont f hf.1.1
      continuous_invFun := cont g hg.1 }
  have fix (x : level J.h b) (t : unitInterval) (hx : x.val ∉ D.inc '' K) : e (x,t) = (x,t) := by
    have out : D.equiv.symm x ∉ K :=
      fun h => hx ⟨_,h,congrArg Subtype.val (D.equiv.apply_symm_apply x)⟩
    exact Prod.ext ((congrArg D.equiv (fixed t _ out)).trans (D.equiv.apply_symm_apply x)) rfl
  let A : Motion J b :=
    { e := e
      smooth := by
        intro z n s p x _
        refine ⟨onTrackPlot D f hf.1 p x,fun h => ?_⟩
        have a : trackPlots J b s (e.symm ∘ (e ∘ p)) x := onTrackPlot D g hg _ _ h
        rwa [← Function.comp_assoc,Homeomorph.symm_comp_self,Function.id_comp] at a
      time := fun _ => rfl
      start := fun x => Prod.ext ((congrArg D.equiv (hf.2.2 _)).trans
        (D.equiv.apply_symm_apply x)) rfl
      support := ⟨_,compact.image D.inc.continuous,fix⟩ }
  refine ⟨A.isotopy,⟨D.inc '' K,compact.image D.inc.continuous,?_,by simp,
    fun x h t => congrArg Prod.fst (fix x t h)⟩,fun _ _ => rfl⟩
  rw [← D.image]
  exact image_subset_range _ _

theorem extend : extendType := by
  intro d q r R J W F Z hq _ _ _ ne U V hU hV join
  obtain ⟨D⟩ := lateModel Z.U ne
  have glue (a) : into D hU (1,a) = into D hV (0,a) :=
    congrArg D.equiv.symm (Subtype.ext (join a))
  obtain ⟨kind,S,H,iso,start,finish,_⟩ := BandSphereIsotopy.result
    (M := D.M) (q := q) (by omega) _ _ (stageInto D hU) (stageInto D hV) glue
  have bd : JointTopology.boundary D.M.presentation = ∅ :=
    (Atlas.boundary D.M).symm.trans D.boundary
  obtain ⟨f,g,hf,hg,inv,carry,K,hK,_,fix⟩ :=
    IndexGeometry.TOP08.Isotopy.extension S D.M.presentation H (isCompact_iff_compactSpace.mp (isCompact_sphere _ _))
      iso univ isOpen_univ (subset_univ _) (by rw [bd]; simp)
  obtain ⟨I,supp,move⟩ := pull D f g hf hg inv K hK fix
  refine ⟨I,supp,fun a => ?_⟩
  rw [move]
  change D.equiv (f (1,into D hU (0,a))) = _
  rw [← start a,carry,finish]
  exact D.equiv.apply_symm_apply _

end IndexGeometry.TOP08.LayerSweepExtension
