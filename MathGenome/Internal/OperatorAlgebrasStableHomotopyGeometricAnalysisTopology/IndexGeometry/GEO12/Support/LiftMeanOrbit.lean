import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftMeanOrbit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Quantize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftBundleGeometry
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Manifold ContDiff
open Set JointExpansions.AN19 Topology Filter TopologicalSpace
namespace IndexGeometry.GEO12.LiftMeanOrbit
open Psi LiftBundleGeometry LocalCalculus
set_option maxHeartbeats 800000
variable {K : CompactGroup} {M : Manifold} {z : BaseAction K M}
  {D T : SmoothBundle M ℂ}

section Calculus
variable {X F H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {A : Set (K.G × X)} {u w : K.G × X → F}

def Joint (A : Set (K.G × X)) (u : K.G × X → F) :=
  ∀ p ∈ A, ContMDiffAt (K.G.model.prod 𝓘(ℝ,X)) 𝓘(ℝ,F) ∞ u p

def dx (u : K.G × X → F) (p : K.G × X) := fderiv ℝ (fun x => u (p.1,x)) p.2

lemma Joint.dx (h : Joint A u) : Joint A (dx u) := by
  intro p hp
  have hh : ContMDiffAt ((K.G.model.prod 𝓘(ℝ,X)).prod 𝓘(ℝ,X)) 𝓘(ℝ,F) ∞
      (fun q : (K.G × X) × X => u (q.1.1,q.2)) (p,p.2) :=
    (h p hp).comp _ (contMDiffAt_fst.fst.prodMk contMDiffAt_snd)
  have hd := ContMDiffAt.mfderiv (fun (r : K.G × X) x => u (r.1,x)) Prod.snd hh
    contMDiffAt_snd (by simp : ∞ + 1 ≤ ∞)
  erw [inTangentCoordinates_model_space] at hd
  simp only [mfderiv_eq_fderiv] at hd
  exact hd

lemma Joint.spatial (h : Joint A u) {p} (hp : p ∈ A) :
    DifferentiableAt ℝ (fun x => u (p.1,x)) p.2 :=
  ((h p hp).comp p.2 ((contMDiffAt_const (c := p.1)).prodMk contMDiffAt_id)).contDiffAt.differentiableAt
    (by simp)

lemma Joint.iter (h : Joint A u) (n : ℕ) :
    Joint A (fun p => iteratedFDeriv ℝ n (fun x => u (p.1,x)) p.2) := by
  induction n with
  | zero =>
    intro p hp
    exact (continuousMultilinearCurryFin0 ℝ X F).symm.contDiff.contMDiff.contMDiffAt.comp p (h p hp)
  | succ n ih =>
    intro p hp
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => X) F).symm.contDiff.contMDiff.contMDiffAt.comp p
      (ih.dx p hp)

omit [NormedSpace ℝ X] [NormedSpace ℝ F] in
lemma tube {C : Compacts X} (a : K.G → BoundedContinuousFunction X F)
    (hd : Continuous (fun p : K.G × X => a p.1 p.2))
    (hz : ∀ g x, x ∉ C → a g x = 0) : Continuous a := by
  let d := fun p : K.G × X => a p.1 p.2
  rw [continuous_iff_continuousAt]
  intro g
  apply Metric.continuousAt_iff'.mpr
  intro ε he
  have ho := isOpen_lt (hd.dist (hd.comp (continuous_const.prodMk continuous_snd :
    Continuous (fun p : K.G × X => (g,p.2))))) (continuous_const (y := ε/2))
  obtain ⟨U,V,hU,_,hu,hv,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := g)) C.isCompact ho (by
      rintro ⟨y,x⟩ ⟨rfl : y = g,_⟩
      simp [half_pos he])
  filter_upwards [hU.mem_nhds (hu (mem_singleton g))] with y hy
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos he).le).mpr ?_) (half_lt_self he)
  intro x
  change dist (d (y,x)) (d (g,x)) ≤ _
  by_cases hx : x ∈ C
  · exact le_of_lt (sub (show (y,x) ∈ U ×ˢ V from ⟨hy,hv hx⟩))
  · dsimp only [d]
    rw [hz y x hx,hz g x hx, dist_self]
    exact (half_pos he).le

open ContDiffMapSupportedIn in
lemma continuous_stage {C : Compacts X} (b : K.G → ContDiffMapSupportedIn X F ⊤ C)
    (h : Joint univ (fun p : K.G × X => b p.1 p.2)) : Continuous b := by
  apply (continuous_iff_comp b).mpr
  intro n
  let d := fun p : K.G × X => iteratedFDeriv ℝ n (b p.1) p.2
  have hd : Continuous d := continuous_iff_continuousAt.mpr fun p => (h.iter n p trivial).continuousAt
  apply tube (C := C)
  · simpa only [Function.comp_apply,structureMapCLM_top_apply] using
      (show Continuous (fun p : K.G × X => (structureMapCLM ℝ ⊤ n (b p.1)) p.2) by
        simp only [structureMapCLM_top_apply]; exact hd)
  · intro g x hx
    simp only [Function.comp_apply,structureMapCLM_top_apply]
    exact (b g).iteratedFDeriv_zero_on_compl hx

/-- Joint continuity through order n in the spatial variable. The recursive step
keeps all lower orders and differentiates along every fixed spatial direction. -/
def Reg (A : Set (K.G × X)) : ℕ → (K.G × X → F) → Prop
  | 0, f => ∀ p ∈ A, ContinuousAt f p
  | n+1, f => Reg A n f ∧ (∀ p ∈ A, DifferentiableAt ℝ (fun x => f (p.1,x)) p.2) ∧
      ∀ v : X, Reg A n (fun p => dx f p v)

variable {n : ℕ}
lemma Reg.congr (h : Reg A n u) (ho : IsOpen A) (e : EqOn w u A) : Reg A n w := by
  induction n generalizing w u with
  | zero => exact fun p hp => (h p hp).congr_of_eventuallyEq (e.eventuallyEq_of_mem (ho.mem_nhds hp))
  | succ n ih =>
    have he (p) (hp : p ∈ A) : (fun x => w (p.1,x)) =ᶠ[𝓝 p.2] (fun x => u (p.1,x)) :=
      (e.eventuallyEq_of_mem (ho.mem_nhds hp)).comp_tendsto
        (continuousAt_const.prodMk_nhds continuousAt_id)
    exact ⟨ih h.1 e, fun p hp => (h.2.1 p hp).congr_of_eventuallyEq (he p hp),
      fun v => ih (h.2.2 v) fun p hp => DFunLike.congr_fun ((he p hp).fderiv_eq) v⟩

lemma Joint.reg (h : Joint A u) (n : ℕ) : Reg A n u := by
  induction n generalizing u with
  | zero => exact fun p hp => (h p hp).continuousAt
  | succ n ih => exact ⟨ih h, fun _ hp => h.spatial hp,
      fun v => ih fun p hp => (h.dx p hp).clm_apply contMDiffAt_const⟩
lemma Reg.add (ho : IsOpen A) (h : Reg A n u) (k : Reg A n w) :
    Reg A n (fun p => u p + w p) := by
  induction n generalizing u w with
  | zero => exact fun p hp => (h p hp).add (k p hp)
  | succ n ih =>
    refine ⟨ih h.1 k.1,fun p hp => (h.2.1 p hp).add (k.2.1 p hp),fun v =>
      (ih (h.2.2 v) (k.2.2 v)).congr ho ?_⟩
    intro p hp
    dsimp only [dx]
    rw [fderiv_fun_add (h.2.1 p hp) (k.2.1 p hp)]
    rfl

lemma Reg.applyJoint (ho : IsOpen A) {b : K.G × X → F →L[ℝ] H}
    (hb : Reg A n b) (h : Joint A u) : Reg A n (fun p => b p (u p)) := by
  induction n generalizing b u with
  | zero => exact fun p hp => (hb p hp).clm_apply (h p hp).continuousAt
  | succ n ih =>
    refine ⟨ih hb.1 h,fun p hp => (hb.2.1 p hp).clm_apply (h.spatial hp),fun v => ?_⟩
    have hv : Joint A (fun p => dx u p v) := fun p hp => (h.dx p hp).clm_apply contMDiffAt_const
    apply ((ih hb.1 hv).add ho (ih (hb.2.2 v) h)).congr ho
    intro p hp
    dsimp only [dx]
    rw [fderiv_clm_apply (hb.2.1 p hp) (h.spatial hp)]
    rfl
lemma Reg.mulJoint (ho : IsOpen A) {f g : K.G × X → ℂ}
    (hf : Reg A n f) (hg : Joint A g) : Reg A n (fun p => f p * g p) := by
  induction n generalizing f g with
  | zero => exact fun p hp => (hf p hp).mul (hg p hp).continuousAt
  | succ n ih =>
    refine ⟨ih hf.1 hg,fun p hp => (hf.2.1 p hp).mul (hg.spatial hp),fun v => ?_⟩
    have hv : Joint A (fun p => dx g p v) := fun p hp => (hg.dx p hp).clm_apply contMDiffAt_const
    apply ((ih hf.1 hv).add ho (ih (hf.2.2 v) hg)).congr ho
    intro p hp
    dsimp only [dx]
    rw [fderiv_fun_mul (hf.2.1 p hp) (hg.spatial hp)]
    simp only [add_apply,smul_apply,smul_eq_mul,mul_comm]

/-- Evaluate a continuous family of tests along a moving smooth argument. -/
lemma reg_eval {C : Compacts X} (ho : IsOpen A) {e : K.G × X → X} (he : Joint A e)
    (n : ℕ) (b : K.G → ContDiffMapSupportedIn X F ⊤ C) (hb : Continuous b) :
    Reg A n (fun p => b p.1 (e p)) := by
  induction n generalizing F with
  | zero => exact fun p hp => (hb.comp continuous_fst).continuousAt.eval (he p hp).continuousAt
  | succ n ih =>
    have hd (p : K.G × X) := (b p.1).contDiff.differentiable (by simp) (e p)
    refine ⟨ih b hb, fun p hp => DifferentiableAt.comp (g := ⇑(b p.1)) p.2 (hd p) (he.spatial hp),fun v => ?_⟩
    let B := ContDiffMapSupportedIn.fderivCLM (E := X) (F := F) (K := C) ℝ ⊤ ⊤
    have hv : Joint A (fun p => dx e p v) := fun p hp => (he.dx p hp).clm_apply contMDiffAt_const
    apply ((ih (B ∘ b) (B.continuous.comp hb)).applyJoint ho hv).congr ho
    intro p hp
    simp only [Function.comp_apply, B,ContDiffMapSupportedIn.fderivCLM_apply_of_le ℝ _ (by simp : (⊤ : ℕ∞)+1 ≤ ⊤)]
    exact DFunLike.congr_fun (fderiv_comp p.2 (hd p) (he.spatial hp)) v

lemma reg_sum {ι : Type} (ho : IsOpen A) (s : Finset ι) (f : ι → K.G × X → F)
    (h : ∀ i, Reg A n (f i)) : Reg A n (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Joint.reg (u := fun _ => 0) (fun _ _ => contMDiffAt_const) _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ho ih

lemma reg_partials {u : K.G × X → ℂ} (l : List X) (h : Reg A l.length u) :
    ∀ p ∈ A, ContinuousAt (fun q => partials l (fun t => u (q.1,t)) q.2) p := by
  induction l using List.reverseRecOn generalizing u with
  | nil => exact h
  | append_singleton l v ih =>
    rw [List.length_append,List.length_singleton] at h
    simpa only [partials,List.foldr_append,List.foldr_cons,List.foldr_nil,dx] using ih (h.2.2 v)

end Calculus
open private lp chartEq from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalCalculus
open SymbolRules
open private smoothMul from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules
open private pairCLM pair_apply pair_ext stage_space from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
open P102.U4 (FixedSupport stageInclusion)
open BundleProductKernel

section Graph
variable {n : ℕ} {U : Opens (E n)} {B C : Compacts (E n)}

/-- A stage map specified by its test pairings. -/
lemma stage_map (hc : (C : Set (E n)) ⊆ (U : Set (E n)))
    (L : TestSpace U → FixedSupport n ℂ B →L[ℂ] ℂ)
    (ex : ∀ x, ∃ y, ∀ v, pairCLM v (stageInclusion ℂ hc y) = L v x) :
    ∃ R : FixedSupport n ℂ B →L[ℂ] FixedSupport n ℂ C,
      ∀ x v, pairCLM v (stageInclusion ℂ hc (R x)) = L v x := by
  choose f hf using ex
  let j := stageInclusion ℂ (K := C) (Ω := U) hc
  have ext (x y : FixedSupport n ℂ C) (h : ∀ v, pairCLM v (j x) = pairCLM v (j y)) :
      x = y := ContDiffMapSupportedIn.ext fun t => DFunLike.congr_fun (pair_ext h) t
  let R : FixedSupport n ℂ B →ₗ[ℂ] FixedSupport n ℂ C :=
    { toFun := f
      map_add' := fun x y => ext _ _ fun v => by
        dsimp [j]; rw [hf,map_add,map_add,map_add,hf,hf]
      map_smul' := fun c x => ext _ _ fun v => by
        dsimp [j]; rw [hf,map_smul,map_smul,map_smul,hf] }
  refine ⟨⟨R,?_⟩,hf⟩
  apply ExpandedFA.P1.FspaceOpenGraph.closed_graph ℂ _ _ (stage_space B) (stage_space C)
  have eq : {p : FixedSupport n ℂ B × FixedSupport n ℂ C | p.2 = R p.1} =
      ⋂ v : TestSpace U, {p | pairCLM v (j p.2) = L v p.1} := by
    ext p
    simp only [mem_ofPred_eq,mem_iInter]
    exact ⟨fun e v => by rw [e]; exact hf _ _,fun h => ext _ _ fun v =>
      (h v).trans (hf _ _).symm⟩
  rw [eq]
  exact isClosed_iInter fun v => isClosed_eq
    ((pairCLM v).continuous.comp (j.continuous.comp continuous_snd))
    ((L v).continuous.comp continuous_fst)

def supp (χ : TestSpace U) : Compacts (E n) := ⟨tsupport χ,χ.hasCompactSupport⟩
end Graph

variable (hM : Closed M) (C : Presentation D T)

def piece {B : SmoothBundle M ℂ} (hb : fits C B) {i : C.atlas.Index}
    (χ : TestSpace (patch C.atlas i)) (a : Fin B.rank) (s : B.sections) :
    FixedSupport M.dim ℂ (supp χ) where
  toFun x := χ x * values C B i s a x
  contDiff' := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ tsupport χ
    · exact χ.contDiff.contDiffAt.mul (((coordSmooth s (hb i _ (back_mem C i
        (χ.tsupport_subset ht))) a).comp t (smoothBack C hM i (χ.tsupport_subset ht))).contDiffAt)
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds ht] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
  zero_on_compl' := fun x hx => by dsimp only [Pi.zero_apply]; rw [image_eq_zero_of_notMem_tsupport (f := ⇑χ) hx,zero_mul]

def incl {n : ℕ} {U : Opens (E n)} (χ : TestSpace U) :=
  stageInclusion ℂ (K := supp χ) (Ω := U) χ.tsupport_subset

/-- The kernel determines each localized output component by separate continuity
of the rectangle pairings. This uses only the action of the kernel on tests. -/
lemma block (Q : Action D T) {P : BundleKernel C.src C.dst} (hp : Psi.Acts C P Q)
    {i j : C.atlas.Index} (χ : TestSpace (patch C.atlas i)) (a : Fin T.rank)
    (η : TestSpace (patch C.atlas j)) (b : Fin D.rank) :
    ∃ R : FixedSupport M.dim ℂ (supp η) →L[ℂ] FixedSupport M.dim ℂ (supp χ),
      ∀ x s, sectionSupport s ⊆ C.base ⁻¹' (C.atlas.chart j).source →
        (∀ y, C.base y ∈ (C.atlas.chart j).source → ∀ d,
          single b (incl η x) d (C.atlas.chart j (C.base y)) =
            D.coord (C.center j) y (s.val y) d) →
        piece hM C (fitsDst C) χ a (Q s) = R x := by
  obtain ⟨B,⟨hc,_,he⟩,_⟩ := KernelPairing.forms_of_kernel P
  let cut := fun v : TestSpace (patch C.atlas i) => Fredholm.cutBy χ (Fredholm.ambientTest v)
  let L := fun v => (ContinuousLinearMap.mk (B i j a b (cut v))
    ((hc i j a b).2 (cut v))).comp (incl η)
  have rep (x : FixedSupport M.dim ℂ (supp η)) (s : D.sections)
      (hs : sectionSupport s ⊆ C.base ⁻¹' (C.atlas.chart j).source)
      (es : ∀ y, C.base y ∈ (C.atlas.chart j).source → ∀ d,
          single b (incl η x) d (C.atlas.chart j (C.base y)) =
            D.coord (C.center j) y (s.val y) d) (v) :
      pairCLM v (incl χ (piece hM C (fitsDst C) χ a (Q s))) = L v x := by
    rw [pair_apply]
    change _ = B i j a b (cut v) (incl η x)
    rw [he, ← action_single, hp i j s hs _ es, Fintype.sum_eq_single a]
    · simp only [single,ite_true]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with t
      change χ t * values C T i (Q s) a t * v t = values C T i (Q s) a t * (v t * χ t)
      ring
    · intro d hd
      simp [single,hd,testPairing]
  obtain ⟨R,hR⟩ := stage_map (C := supp χ) (U := patch C.atlas i) χ.tsupport_subset L
    (fun x => by
      obtain ⟨s,hs,es⟩ := realizeTest C j b (incl η x)
      exact ⟨_,rep x s hs es⟩)
  refine ⟨R,fun x s hs es => ?_⟩
  have e : incl χ (piece hM C (fitsDst C) χ a (Q s)) = incl χ (R x) :=
    pair_ext fun v => (rep x s hs es v).trans (hR x v).symm
  exact ContDiffMapSupportedIn.ext fun t => DFunLike.congr_fun e t

lemma output_continuous (Q : Action D T) {P : BundleKernel C.src C.dst} (hp : Psi.Acts C P Q)
    (f : K.G → D.sections)
    (hf : ∀ {j : C.atlas.Index} (η : TestSpace (patch C.atlas j)) b,
      Continuous (fun g => piece hM C (fitsSrc C) η b (f g)))
    {i : C.atlas.Index} (χ : TestSpace (patch C.atlas i)) (a : Fin T.rank) :
    Continuous (fun g => piece hM C (fitsDst C) χ a (Q (f g))) := by
  let _ := hM.1
  let _ : CompactSpace C.atlas.Base := C.base.compactSpace
  obtain ⟨cut⟩ := BundleCalculus.cutoffs C.atlas
  obtain ⟨N,p,hp'⟩ := finite_unity cut isCompact_univ
  let j := fun k => cut.idx (p k)
  let η := fun k => cut.outCut (p k)
  let x := fun k b g => piece hM C (fitsSrc C) (η k) b (f g)
  choose R hR using fun k b => block hM C Q hp χ a (η k) b
  have hc : Continuous (fun g => ∑ k, ∑ b, R k b (x k b g)) :=
    continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun b _ =>
      (R k b).continuous.comp (hf (η k) b)
  apply hc.congr
  intro g
  choose s hs es using fun k b => realizeTest C (j k) b (incl (η k) (x k b g))
  have eq : ∑ k, ∑ b, s k b = f g := by
    apply Quantize.sumInputs C j η (fun y => hp' y trivial) _ s hs
    intro k b y hy
    funext d
    rw [← es k b y hy d]
    by_cases hd : d = b
    · subst d
      simp only [single,ite_true,Pi.single_eq_same]
      let t := C.atlas.chart (j k) (C.base y)
      change η k t * values C D (j k) (f g) b t = η k t * _
      unfold values t
      rw [back_chart C (j k) hy]
    · simp [single,hd]
  rw [← eq]
  simp_rw [← show ∀ k b, piece hM C (fitsDst C) χ a (Q (s k b)) = R k b (x k b g) from
    fun k b => hR k b _ _ (hs k b) (es k b)]
  apply ContDiffMapSupportedIn.ext
  intro t
  let ev : FixedSupport M.dim ℂ (supp χ) →ₗ[ℂ] ℂ :=
    { toFun := fun u => u t
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  change ev (∑ k, ∑ b, piece hM C (fitsDst C) χ a (Q (s k b))) =
    ev (piece hM C (fitsDst C) χ a (Q (∑ k, ∑ b, s k b)))
  simp only [map_sum]
  simp [ev,piece,values,Finset.sum_apply,Finset.mul_sum]
  rfl

section Movement
variable (U : LinearAction z D) (S : K.G → Action D D)
  (hs : ∀ g s, Translates U g s (S g s))

def entry (a b : M) (i : Fin D.rank) (v : Fin D.rank → ℂ) (g : K.G) (x : M) :=
  D.coord b _ (U.map g x ((D.coord a x).symm v)) i

include hs in
lemma expand (a b : M) (i : Fin D.rank) (g : K.G) (x : M) (s : D.sections)
    (y : M) (hy : z.act g y = x) :
    D.coord b x ((S g s).val x) i =
      ∑ j, D.coord a y (s.val y) j * entry U a b i (Pi.single j 1) g y := by
  subst x
  rw [hs g s y]
  have h : D.coord b _ (U.map g y (s.val y)) i =
      entry U a b i (D.coord a y (s.val y)) g y := by simp [entry]
  rw [h]
  conv_lhs => arg 5; rw [pi_eq_sum_univ' (D.coord a y (s.val y))]
  simp only [entry,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

lemma entry_smooth (a b : M) (i : Fin D.rank) (v : Fin D.rank → ℂ)
    {g : K.G} {x : M} (hx : x ∈ D.patch a) (hy : z.act g x ∈ D.patch b) :
    ContMDiffAt (K.G.model.prod M.model) 𝓘(ℝ,ℂ) ∞
      (fun p : K.G × M => entry U a b i v p.1 p.2) (g,x) :=
  (U.smooth a b v i).contMDiffAt
    (((D.opened a).preimage continuous_snd).inter ((D.opened b).preimage z.smooth.continuous)
      |>.mem_nhds ⟨hx,hy⟩)

include hs in
lemma input_continuous (f : D.sections) {j : C.atlas.Index}
    (η : TestSpace (patch C.atlas j)) (b : Fin D.rank) :
    Continuous (fun g : K.G => piece hM C (fitsSrc C) η b (S g⁻¹ f)) := by
  let _ := smoothMul ℂ
  apply continuous_stage
  intro p _
  change ContMDiffAt _ _ _ (fun q : K.G × E M.dim =>
    η q.2 * values C D j (S q.1⁻¹ f) b q.2) p
  by_cases ht : p.2 ∈ tsupport η
  · let x := backPoint C j
    let y := fun q : K.G × E M.dim => z.act q.1 (x q.2)
    let a := y p
    have inv (q) : z.act q.1⁻¹ (y q) = x q.2 := by
      unfold y
      rw [← z.mul,inv_mul_cancel,z.one]
    have hy : ContMDiffAt (K.G.model.prod 𝓘(ℝ,E M.dim)) M.model ∞ y p :=
      z.smooth.contMDiffAt.comp p (contMDiffAt_fst.prodMk
        ((smoothBack C hM j (η.tsupport_subset ht)).comp p contMDiffAt_snd))
    have hi : ContMDiffAt (K.G.model.prod 𝓘(ℝ,E M.dim)) K.G.model ∞
        (fun q : K.G × E M.dim => q.1⁻¹) p :=
      K.inv.contMDiffAt.comp p contMDiffAt_fst
    have ha : z.act p.1⁻¹ (y p) ∈ D.patch (C.center j) := by
      rw [inv]
      exact fitsSrc C j _ (back_mem C j (η.tsupport_subset ht))
    have e (q : K.G × E M.dim) := expand U S hs a (C.center j) b q.1⁻¹ (x q.2) f (y q) (inv q)
    change ContMDiffAt _ _ _ (fun q : K.G × E M.dim =>
      η q.2 * D.coord (C.center j) (x q.2) ((S q.1⁻¹ f).val (x q.2)) b) p
    simp_rw [e]
    refine ContMDiffAt.mul (η.contDiff.contMDiff.contMDiffAt.comp p contMDiffAt_snd) ?_
    apply ContMDiffAt.sum
    intro k _
    exact ((coordSmooth f (D.covers a) k).comp p hy).mul
      ((entry_smooth U a _ b _ (D.covers a) ha).comp p (hi.prodMk hy))
  · apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually
      ((isClosed_tsupport η).isOpen_compl.eventually_mem ht)] with q hq
    rw [image_eq_zero_of_notMem_tsupport hq,zero_mul]

end Movement

/-- Work near a single parameter and spatial point, where a common output cutoff
is one. The frame matrix and evaluation point both depend on the parameter. -/
lemma moving_output (V : LinearAction z T) (Y : K.G → Action T T)
    (hy : ∀ g s, Translates V g s (Y g s)) (F : K.G → T.sections)
    (hf : ∀ {j : C.atlas.Index} (χ : TestSpace (patch C.atlas j)) a,
      Continuous (fun g => piece hM C (fitsDst C) χ a (F g)))
    (b : M) (i : Fin T.rank) (W : Set (E M.dim)) (hw : IsOpen W)
    (e : E M.dim → M) (he : ContMDiffOn 𝓘(ℝ,E M.dim) M.model ∞ e W)
    (hb : MapsTo e W (T.patch b)) (l : List (E M.dim)) :
    ContinuousOn (fun p : K.G × E M.dim => partials l (fun t =>
      T.coord b (e t) ((Y p.1 (F p.1)).val (e t)) i) p.2) (univ ×ˢ W) := by
  intro p hp
  let y := fun q : K.G × E M.dim => z.act q.1⁻¹ (e q.2)
  have inv (q) : z.act q.1 (y q) = e q.2 := by
    unfold y
    rw [← z.mul,mul_inv_cancel,z.one]
  have dy (q : K.G × E M.dim) (hq : q.2 ∈ W) :
      ContMDiffAt (K.G.model.prod 𝓘(ℝ,E M.dim)) M.model ∞ y q :=
    z.smooth.contMDiffAt.comp q
      ((K.inv.contMDiffAt.comp q contMDiffAt_fst).prodMk
        ((he.contMDiffAt (hw.mem_nhds hq)).comp q contMDiffAt_snd))
  obtain ⟨j,hj⟩ := C.atlas.cover (C.base (y p))
  let c := C.atlas.chart j
  let r := fun q => lp M (extChartAt M.model (C.center j) (y q))
  have dr (q) (hq : q.2 ∈ W) (hc : C.base (y q) ∈ c.source) :
      ContMDiffAt (K.G.model.prod 𝓘(ℝ,E M.dim)) 𝓘(ℝ,E M.dim) ∞ r q :=
    (lp M).contDiff.contMDiff.contMDiffAt.comp q
      ((chartSmooth (C.domain j _ hc).1.1).comp q (dy q hq))
  have ht : r p ∈ patch C.atlas j := by
    unfold r
    rw [← chartEq C j _ hj]
    exact c.map_source hj
  obtain ⟨χ,hχ⟩ := ProperAction.compact_cutoff (U := patch C.atlas j)
    (isCompact_singleton (x := r p)) (singleton_subset_iff.mpr ht)
  have hn : ∀ᶠ q in 𝓝 p, q.2 ∈ W ∧ C.base (y q) ∈ c.source ∧ χ (r q) = 1 := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hw.mem_nhds hp.2),
      (C.base.continuous.continuousAt.comp (dy p hp.2).continuousAt).preimage_mem_nhds
        (c.open_source.mem_nhds hj),
      (dr p hp.2 hj).continuousAt.eventually (hχ _ (mem_singleton _))] with q h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨A,ha,ho,hm⟩ := mem_nhds_iff.mp hn
  let u := fun q : K.G × E M.dim => T.coord b (e q.2) ((Y q.1 (F q.1)).val (e q.2)) i
  suffices Reg A l.length u from (reg_partials l this p hm).continuousWithinAt
  have hr : Joint A r := fun q hq => dr q (ha hq).1 (ha hq).2.1
  let v := fun a (q : K.G × E M.dim) => piece hM C (fitsDst C) χ a (F q.1) (r q)
  let w := fun a (q : K.G × E M.dim) => entry V (C.center j) b i (Pi.single a 1) q.1 (y q)
  have hw' (a) : Joint A (w a) := by
    intro q hq
    obtain ⟨h₁,h₂,_⟩ := ha hq
    have h₃ : z.act q.1 (y q) ∈ T.patch b := by rw [inv]; exact hb h₁
    exact (entry_smooth V (C.center j) b i (Pi.single a 1) (fitsDst C j _ h₂) h₃).comp q
      (contMDiffAt_fst.prodMk (dy q h₁))
  apply (reg_sum ho Finset.univ (fun a q => v a q * w a q) (fun a =>
    (reg_eval ho hr l.length _ (hf χ a)).mulJoint ho (hw' a))).congr ho
  intro q hq
  obtain ⟨_,h₂,h₃⟩ := ha hq
  unfold u
  rw [expand V Y hy (C.center j) b i q.1 (e q.2) (F q.1) (y q) (inv q)]
  apply Finset.sum_congr rfl
  intro a _
  change _ = χ (r q) * values C T j (F q.1) a (r q) * w a q
  rw [h₃,one_mul]
  unfold values r
  rw [← chartEq C j _ h₂,back_chart C j h₂]

theorem orbitRegularity : Spec.orbitRegularity := by
  intro K M hM z D T U V S Y hs hy Q a hQ f b i W hw e he hb
  obtain ⟨C,P,_,hp,_⟩ := hQ
  constructor
  · intro g t ht
    exact ((coordSmooth (Y g (Q (S g⁻¹ f))) (hb ht) i).comp t
      (he.contMDiffAt (hw.mem_nhds ht))).contDiffAt.contDiffWithinAt
  · exact moving_output hM C V Y hy (fun g => Q (S g⁻¹ f))
      (fun χ d => output_continuous hM C Q hp (fun g => S g⁻¹ f)
        (fun η k => input_continuous hM C U S hs f η k) χ d) b i W hw e he hb

end IndexGeometry.GEO12.LiftMeanOrbit
