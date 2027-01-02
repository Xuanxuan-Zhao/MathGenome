import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MovieTubePatch
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MovieImmersion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MovieFormal

noncomputable section
open scoped Manifold ContDiff InnerProductSpace Topology
open Filter IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.MovieTubePatch
open NormalSpec NormalMapSpec CoreSpec CoreMovieSpec MovieImmersionSpec MovieFormalSpec
open JointTopology.Homotopy MovieTubePatchSpec
open RelativeCore hiding atCore
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

variable {X : TopCat.{0}} {ξ : Oriented X} {k m : ℕ}
  {P : Representative (2*k+1) ξ} {x : P.M} {d : HMarkedDisk.Spec.Chart k}

abbrev Z (k : ℕ) := ℝ × T k

def normIn (z : Z k) : ℝ × N k := (z.1,unitVec z.2.1)

lemma normEq (s : Time) (y : S k) : normIn (s.val,pt y) = (s.val,y.val) := by
  simp [normIn,pt,unitVec,mem_sphere_zero_iff_norm.mp y.property]

lemma normSmooth (s : Time) (y : S k) :
    ContDiffAt ℝ ∞ normIn (s.val,pt y) :=
  contDiffAt_fst.prodMk ((unitVec_smooth (MovieImmersion.radial_ne y)).comp (s.val,pt y) (f := fun z : Z k => z.2.1)
    (contDiffAt_fst.comp _ contDiffAt_snd))

lemma normD (s : Time) (y : S k) (u : N k) (hu : inner ℝ y.val u = 0) :
    fderiv ℝ normIn (s.val,pt y) (0,u,0) = (0,u) := by
  let z : Z k := (s.val,pt y)
  let p := (ContinuousLinearMap.fst ℝ (N k) (N k)).comp (ContinuousLinearMap.snd ℝ ℝ (T k))
  have e := (ContinuousLinearMap.fst ℝ ℝ (T k)).hasFDerivAt (x := z) |>.prodMk
    ((((unitVec_smooth (MovieImmersion.radial_ne y)).differentiableAt (by simp)).hasFDerivAt).comp z
      p.hasFDerivAt)
  rw [show fderiv ℝ normIn (s.val,pt y) = _ from e.fderiv]
  exact Prod.ext rfl (unitVec_deriv y u hu)

def extendZ (z : ℝ × N k) : Z k := (z.1,z.2,0)

lemma extendD (z : ℝ × N k) (u : N k) :
    fderiv ℝ extendZ z (0,u) = (0,u,0) := by
  have e := (ContinuousLinearMap.fst ℝ ℝ (N k)).hasFDerivAt (x := z) |>.prodMk
    ((ContinuousLinearMap.snd ℝ ℝ (N k)).hasFDerivAt.prodMk (hasFDerivAt_const (0 : N k) z))
  rw [show fderiv ℝ extendZ z = _ from e.fderiv]
  rfl

lemma pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → P.M} {p : ℝ × N k → E} {L : Z k → P.M} {s : Time} {y : S k}
    (eq : L =ᶠ[𝓝 (s.val,pt y)] f ∘ p ∘ normIn)
    (hp : ContDiffAt ℝ ∞ p (s.val,y.val))
    (hf : ContMDiffAt 𝓘(ℝ,E) P.M.model ∞ f (p (s.val,y.val))) :
    ContMDiffAt 𝓘(ℝ,Z k) P.M.model ∞ L (s.val,pt y) ∧
    ∀ u : N k, inner ℝ y.val u = 0 →
      fderiv ℝ (P.b.emb ∘ L) (s.val,pt y) (0,u,0) =
      fderiv ℝ (P.b.emb ∘ f) (p (s.val,y.val)) (fderiv ℝ p (s.val,y.val) (0,u)) := by
  have hn := normSmooth s y
  have hpn := (show ContDiffAt ℝ ∞ p (normIn (s.val,pt y)) by rw [normEq]; exact hp).comp _ hn
  have hf' : ContMDiffAt 𝓘(ℝ,E) P.M.model ∞ f ((p ∘ normIn) (s.val,pt y)) := by
    rw [Function.comp_apply,normEq]; exact hf
  refine ⟨(hf'.comp _ hpn.contMDiffAt).congr_of_eventuallyEq eq,?_⟩
  intro u hu
  rw [(eq.fun_comp P.b.emb).fderiv_eq]
  change fderiv ℝ ((P.b.emb ∘ f) ∘ (p ∘ normIn)) _ _ = _
  rw [fderiv_comp _ (((P.b.regular.1 _).comp _ hf').contDiffAt.differentiableAt (by simp))
    (hpn.differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    fderiv_comp _ (show DifferentiableAt ℝ p (normIn (s.val,pt y)) by
      rw [normEq]; exact hp.differentiableAt (by simp)) (hn.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,normD s y u hu,Function.comp_apply,normEq]

def paste (a : ℝ) (e : T k → P.M) (h : ℝ × N k → T k) (f : Z k → P.M)
    (z : Z k) : P.M :=
  if a ≤ z.1 then f (extendZ (normIn z)) else e (h (normIn z))

lemma pasteRight {a c : ℝ} (ha : a ≤ 1/4) (hc : 0 < c) (hca : c < a)
    (e : T k → P.M) (h : ℝ × N k → T k) (f : Z k → P.M)
    (hh : ∀ (s : Time) (y : S k), a-c ≤ s.val → h (s.val,y.val) = pt y)
    (hf : ∀ (s : Time) (y : S k), s.val ≤ a → f (s.val,pt y) = e (pt y))
    (s : Time) (y : S k) (hs : a ≤ s.val) :
    paste (P := P) a e h f =ᶠ[𝓝 (s.val,pt y)] f ∘ extendZ ∘ normIn := by
  have ht : ContinuousAt (fun z : Z k => z.1) (s.val,pt y) := continuous_fst.continuousAt
  have hn : ContinuousAt (fun z : Z k => z.2.1) (s.val,pt y) :=
    continuous_snd.fst.continuousAt
  filter_upwards [ht.eventually (lt_mem_nhds (show a-c < s.val by linarith)),
    hn.eventually (eventually_ne_nhds (MovieImmersion.radial_ne y))] with z hz zn
  change a-c < z.1 at hz
  change z.2.1 ≠ 0 at zn
  unfold paste
  split
  · rfl
  next hlt =>
    let r : Time := ⟨z.1,by constructor <;> linarith⟩
    let w : S k := ⟨unitVec z.2.1,mem_sphere_zero_iff_norm.mpr (by
      simp [unitVec,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr zn)])⟩
    change e (h (r.val,w.val)) = f (r.val,pt w)
    rw [hh r w hz.le,hf r w (le_of_not_ge hlt)]

lemma tubeFacts (e : Tube P.M (k+1) (k+1)) (z : T k)
    (hz : ‖z.1‖ = 1 ∧ ‖z.2‖ ≤ 1) :
    ContMDiffAt 𝓘(ℝ,T k) P.M.model ∞ e.ext z ∧
    e.ext z ∈ P.M.model.interior P.M ∧
    ∀ v : T k, inner ℝ z.1 v.1 = 0 →
      fderiv ℝ (P.b.emb ∘ e.ext) z v ∈ LinearMap.range (derivative P.M P.b.emb (e.ext z)) ∧
      (fderiv ℝ (P.b.emb ∘ e.ext) z v = 0 → v = 0) := by
  let p : Face (k+1) (k+1) := (⟨z.1,mem_sphere_zero_iff_norm.mpr hz.1⟩,
    ⟨z.2,Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hz.2)⟩)
  have hr : ContMDiffAt 𝓘(ℝ,T k) P.M.model ∞ e.ext z := e.regular p
  refine ⟨hr,e.inside p,?_⟩
  intro v hv
  rw [ambientDeriv P.b.regular hr]
  refine ⟨⟨_,rfl⟩,fun he => ?_⟩
  have h0 := P.b.regular.2.2 (e.ext z) (he.trans (map_zero (derivative P.M P.b.emb (e.ext z))).symm)
  obtain ⟨h1,h2⟩ := e.immersion p v.1 v.2 hv h0
  exact Prod.ext h1 h2

lemma glue {Y : Type} [TopologicalSpace Y] (a : ℝ) (l r : Time × Domain k → Y)
    (hl : Continuous l) (hr : Continuous r)
    (he : ∀ t s y, s.val = a → l (t,s,y) = r (t,s,y)) :
    ∃ g : C(Time × Domain k,Y),
      (∀ t s y, s.val ≤ a → g (t,s,y) = l (t,s,y)) ∧
      ∀ t s y, a ≤ s.val → g (t,s,y) = r (t,s,y) := by
  let g := fun z : Time × Domain k => if a ≤ z.2.1.val then r z else l z
  have cg : Continuous g := continuous_if_le continuous_const
    continuous_snd.fst.subtype_val hr.continuousOn hl.continuousOn
    (fun z hz => (he _ _ _ hz.symm).symm)
  refine ⟨⟨g,cg⟩,?_,fun t s y hs => ite_eq_left hs⟩
  intro t s y hs
  change g _ = _
  unfold g
  split
  next h => exact (he t s y (le_antisymm hs h)).symm
  · rfl

lemma one (A B : ListData P x d m) (F : Family P.M k m) (W : FramesOver P m)
    (hi : Immersed A B F) (hw : Formal A B F W) (i : Fin m)
    (δ : ℝ) (D : C(Domain k,N k →L[ℝ] T k))
    (patch : MovieSpherePatchSpec.PatchData k δ D)
    (collar : ∀ s : Time, s.val ≤ δ → (∀ y, atCore (P := P) F s (i,y) = foot A i y) ∧ agrees A W s)
    (actual : ∀ s y u, inner ℝ y.val u = 0 →
      W i (s,y) (D (s,y) u) = fderiv ℝ (P.b.emb ∘ F i) (s.val,pt y) (0,u,0)) :
    ∃ (l : Z k → P.M) (b : ℝ), 0 < b ∧
      (∀ (s : Time) (y : S k),
        ContMDiffAt 𝓘(ℝ,Z k) P.M.model ∞ l (s.val,pt y) ∧
        l (s.val,pt y) ∈ P.M.model.interior P.M) ∧
      ∀ η ≤ b, Comparison P F (fun _ => l) W η i := by
  obtain ⟨a,b,c,h,G,J,hb,hba,had,ha,hc,hca,hsmooth,hend,inside,g0,g1,gfix,
    tang,inj,j0,jfix,jl,jr⟩ := patch
  let e := A.t i
  let l := paste (P := P) a e.ext h (F i)
  let dE := fderiv ℝ (P.b.emb ∘ e.ext)
  have reg (z : Time × Domain k) := tubeFacts (P := P) e (G z) (inside z.1 z.2.1 z.2.2)
  have left (s : Time) (y : S k) (hs : s.val < a) :
      ContMDiffAt 𝓘(ℝ,Z k) P.M.model ∞ l (s.val,pt y) ∧
      ∀ u : N k, inner ℝ y.val u = 0 →
        fderiv ℝ (P.b.emb ∘ l) (s.val,pt y) (0,u,0) =
        dE (G (1,s,y)) (fderiv ℝ h (s.val,y.val) (0,u)) := by
    rw [g1]
    apply pull (P := P) (f := e.ext) (p := h) _ (hsmooth s y)
    · rw [← g1]; exact (reg (1,s,y)).1
    · filter_upwards [(continuous_fst.continuousAt :
        ContinuousAt (@Prod.fst ℝ (T k)) (s.val,pt y)).eventually (gt_mem_nhds hs)] with z hz
      exact ite_eq_right (not_le.mpr hz)
  have right (s : Time) (y : S k) (hs : a ≤ s.val) :
      ContMDiffAt 𝓘(ℝ,Z k) P.M.model ∞ l (s.val,pt y) ∧
      ∀ u : N k, inner ℝ y.val u = 0 →
        fderiv ℝ (P.b.emb ∘ l) (s.val,pt y) (0,u,0) =
        fderiv ℝ (P.b.emb ∘ F i) (s.val,pt y) (0,u,0) := by
    have eq := pasteRight (P := P) ha hc (show c < a by linarith) e.ext h (F i)
      (fun r w hr => hend r w (.inr hr)) (fun r w hr => (collar r (hr.trans had)).1 w) s y hs
    have hp : ContDiffAt ℝ ∞ extendZ (s.val,y.val) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)
    have t := pull (P := P) (s := s) (y := y) eq hp (hi.1 i s y).1
    refine ⟨t.1,fun u hu => ?_⟩
    rw [t.2 u hu,extendD]; rfl
  have lv (s : Time) (y : S k) (hs : s.val < a) :
      l (s.val,pt y) = e.ext (G (1,s,y)) := by
    unfold l paste
    rw [ite_eq_right (not_le.mpr hs),normEq,g1]
  have rv (s : Time) (y : S k) (hs : a ≤ s.val) :
      l (s.val,pt y) = atCore (P := P) F s (i,y) := by
    unfold l paste
    rw [ite_eq_left hs,normEq]; rfl
  refine ⟨l,b,hb,?_,?_⟩
  · intro s y
    rcases lt_or_ge s.val a with hs|hs
    · exact ⟨(left s y hs).1,by rw [lv s y hs]; exact (reg (1,s,y)).2.1⟩
    · exact ⟨(right s y hs).1,by rw [rv s y hs]; exact (hi.1 i s y).2.1⟩
  have ce : Continuous (fun z : Time × Domain k => e.ext (G z)) :=
    continuous_iff_continuousAt.mpr fun z =>
      (reg z).1.continuousAt.comp G.continuous.continuousAt
  have cf : Continuous (fun z : Time × Domain k => atCore (P := P) F z.2.1 (i,z.2.2)) := by
    have cp : Continuous (fun z : Time × Domain k => (z.2.1.val,pt z.2.2)) :=
      continuous_snd.fst.subtype_val.prodMk (continuous_snd.snd.subtype_val.prodMk continuous_const)
    exact continuous_iff_continuousAt.mpr fun z =>
      (hi.1 i z.2.1 z.2.2).1.continuousAt.comp (f := fun w : Time × Domain k => (w.2.1.val,pt w.2.2)) cp.continuousAt
  obtain ⟨g,gl,gr⟩ := glue a _ _ ce cf (by
    intro t s y hs
    rw [gfix t s y (.inr hs.ge)]
    exact ((collar s (hs.le.trans had)).1 y).symm)
  have cd : Continuous (fun z : Time × Domain k => dE (G z)) :=
    continuous_iff_continuousAt.mpr fun z =>
      (((P.b.regular.1 _).comp _ (reg z).1).contDiffAt.continuousAt_fderiv
        (by simp)).comp G.continuous.continuousAt
  have matchD (s : Time) (y : S k) (hs : s.val ≤ a) (v : T k)
      (hv : inner ℝ y.val v.1 = 0) : dE (pt y) v = W i (s,y) v := by
    have he : ContMDiffAt 𝓘(ℝ,T k) P.M.model ∞ e.ext (pt y) := by
      rw [← g0 s y]; exact (reg (0,s,y)).1
    exact (ambientDeriv P.b.regular he v).trans
      ((collar s (hs.trans had)).2 i y v.1 v.2 hv).symm
  obtain ⟨H,hl,hr⟩ := glue a _ _ (cd.clm_comp J.continuous)
      (((W i).continuous.comp continuous_snd).clm_comp J.continuous) (by
    intro t s y hs
    apply ContinuousLinearMap.ext
    intro u
    change dE (G (t,s,y)) (J (t,s,y) u) = W i (s,y) _
    have ht := tang t s y u
    rw [gfix t s y (.inr hs.ge)] at ht ⊢
    exact matchD s y hs.le _ ht)
  intro η hη
  refine ⟨g,H,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨s,y⟩
    rcases le_total s.val a with hs|hs
    · rw [gl 0 s y hs,g0]; exact ((collar s (hs.trans had)).1 y).symm
    · exact gr 0 s y hs
  · rintro ⟨s,y⟩
    change g (1,s,y) = l (s.val,pt y)
    rcases lt_or_ge s.val a with hs|hs
    · rw [gl 1 s y hs.le,lv s y hs]
    · rw [gr 1 s y hs,rv s y hs]
  · rintro ⟨t,s,y⟩ u hu hz
    apply inj t s y u hu
    rcases le_total s.val a with hs|hs
    · rw [hl t s y hs] at hz
      exact ((reg (t,s,y)).2.2 _ (tang t s y u)).2 hz
    · rw [hr t s y hs] at hz
      have ht := tang t s y u
      rw [gfix t s y (.inr hs)] at ht
      have hv := (hw.1 i s y).2.1 _ _ ht hz
      exact Prod.ext hv.1 hv.2
  · rintro ⟨t,s,y⟩ u
    rcases le_total s.val a with hs|hs
    · rw [gl t s y hs,hl t s y hs]
      exact ((reg (t,s,y)).2.2 _ (tang t s y u)).1
    · rw [gr t s y hs,hr t s y hs,← (hw.1 i s y).2.2]
      exact ⟨J (t,s,y) u,rfl⟩
  · rintro t ⟨s,y⟩ (hs|hs)
    · have hsb : s.val ≤ b := hs.trans hη
      have hsa := hsb.trans hba.le
      rw [gl t s y hsa,gl 0 s y hsa,hl t s y hsa,hl 0 s y hsa,
        gfix t s y (.inl hsb),g0]
      refine ⟨rfl,?_⟩
      have ej : J (t,s,y) = J (0,s,y) := ContinuousLinearMap.ext fun u =>
        (jfix t s y u (.inl hsb)).trans (j0 s y u).symm
      rw [ej]
    · change 1-η ≤ s.val at hs
      have hsa : a ≤ s.val := by linarith
      have ej : J (t,s,y) = J (0,s,y) := ContinuousLinearMap.ext fun u =>
        (jfix t s y u (.inr (by linarith))).trans (j0 s y u).symm
      rw [gr t s y hsa,gr 0 s y hsa,hr t s y hsa,hr 0 s y hsa,ej]
      exact ⟨rfl,rfl⟩
  · rintro ⟨s,y⟩ u hu
    change inner ℝ y.val u = 0 at hu
    have ej : J (0,s,y) u = (u,0) := by rw [j0,hu,zero_smul,sub_zero]
    rcases le_total s.val a with hs|hs
    · rw [hl 0 s y hs]
      change W i (s,y) (u,0) = dE (G (0,s,y)) (J (0,s,y) u)
      rw [g0,ej]; exact (matchD s y hs _ hu).symm
    · rw [hr 0 s y hs]
      change W i (s,y) (u,0) = W i (s,y) (J (0,s,y) u)
      rw [ej]
  · intro s y u hu
    rcases lt_or_ge s.val a with hs|hs
    · rw [hl 1 s y hs.le]
      change dE (G (1,s,y)) (J (1,s,y) u) = _
      rw [jl s y u hu hs.le]; exact ((left s y hs).2 u hu).symm
    · rw [hr 1 s y hs]
      change W i (s,y) (J (1,s,y) u) = _
      rw [jr s y u hu hs,actual s y u hu]
      exact ((right s y hs).2 u hu).symm

lemma common (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (r : ℝ) (hr : 0 < r) :
    ∃ η : ℝ, 0 < η ∧ η ≤ r ∧ ∀ i, η ≤ b i := by
  suffices h : ∀ t : Finset (Fin m), ∃ η : ℝ, 0 < η ∧ η ≤ r ∧ ∀ i ∈ t, η ≤ b i by
    obtain ⟨η,hη,h1,h2⟩ := h Finset.univ
    exact ⟨η,hη,h1,fun i => h2 i (Finset.mem_univ _)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨r,hr,le_rfl,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨η,hη,h1,h2⟩ := ih
    refine ⟨min η (b i),lt_min hη (hb i),(min_le_left _ _).trans h1,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h2 j hj)

theorem realize : MovieTubePatchSpec.realize := by
  intro X ξ k m _ P x d A B F W hi hw data
  choose δ hδ D hD using data
  have per (i : Fin m) := one A B F W hi hw i (δ i) (D i) (hD i).1 (hD i).2.1 (hD i).2.2
  choose L b hb using per
  obtain ⟨r,hr,hA,hB⟩ := hi.2
  obtain ⟨η,hη,hηr,hηb⟩ := common b (fun i => (hb i).1) r hr
  have cmp (i : Fin m) : Comparison P F L W η i := (hb i).2.2 η (hηb i)
  have fixed (s : Time) (hs : s.val ≤ η ∨ 1-η ≤ s.val) (i : Fin m) (y : S k) :
      atCore (P := P) L s (i,y) = atCore (P := P) F s (i,y) := by
    obtain ⟨g,H,h0,h1,_,_,he,_⟩ := cmp i
    exact (h1 (s,y)).symm.trans (((he 1 (s,y) hs).1).trans (h0 (s,y)))
  refine ⟨L,⟨?_,η,hη,?_,?_⟩,η,hη,cmp⟩
  · intro i s y
    obtain ⟨hs,hint⟩ := (hb i).2.1 s y
    refine ⟨hs,hint,?_⟩
    intro u hu hz
    obtain ⟨g,H,_,_,hinj,_,_,_,hD⟩ := cmp i
    apply hinj (1,s,y) u hu
    rw [hD s y u hu]
    have he := mfderiv_comp (s.val,pt y) (P.b.regular.1.mdifferentiable (by simp) _)
      (hs.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at he
    have ee : fderiv ℝ (P.b.emb ∘ L i) (s.val,pt y) (0,u,0) =
        derivative P.M P.b.emb (L i (s.val,pt y))
          (mfderiv 𝓘(ℝ,Z k) P.M.model (L i) (s.val,pt y) (0,u,0)) :=
      congrArg (fun D : Z k →L[ℝ] V P.b.ambient => D (0,u,0)) he
    rw [ee,hz,map_zero]
  · intro s hs i y
    exact (fixed s (.inl hs) i y).trans (hA s (hs.trans hηr) i y)
  · intro s hs i y
    exact (fixed s (.inr hs) i y).trans (hB s (by linarith) i y)

end IndexGeometry.TOP08.MovieTubePatch
