import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.IndexNormal
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Geometry.Manifold.Algebra.SMul
noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12
namespace IndexGeometry.TOP05.IndexNormal
open IndexNormalSpec
variable {M : Manifold} {n : ℕ}

theorem identification : IndexNormalSpec.identification := by
  intro M n i C h
  have aux (z : TM M) : ∃ e : TangentNormal i z ≃ₗ[ℝ] DoubleNormal i z,
      ∀ a b, e ((LinearMap.range (DD i z)).mkQ (a,b)) =
        ((LinearMap.range (D i z.1)).mkQ a, (LinearMap.range (D i z.1)).mkQ (b - C z a)) := by
    let p : Submodule ℝ (V n × V n) := LinearMap.range (DD i z)
    let q := LinearMap.range (D i z.1)
    let f := LinearMap.fst ℝ (V n) (V n)
    let g := LinearMap.snd ℝ (V n) (V n)
    let L := (q.mkQ.comp f).prod (q.mkQ.comp (g - (C z).toLinearMap.comp f))
    have ker : p = LinearMap.ker L := by
      ext ⟨a,b⟩
      rw [LinearMap.mem_ker]
      refine (h.2 z a b).trans ?_
      change _ ↔ (Submodule.Quotient.mk a, Submodule.Quotient.mk (b - C z a)) =
        ((0 : Normal i z.1), (0 : Normal i z.1))
      rw [Prod.mk.injEq, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
    have sur : Function.Surjective L := by
      rintro ⟨u,v⟩
      obtain ⟨a,rfl⟩ := q.mkQ_surjective u
      obtain ⟨b,rfl⟩ := q.mkQ_surjective v
      refine ⟨(a,b + C z a), ?_⟩
      change (q.mkQ a, q.mkQ (b + C z a - C z a)) = _
      rw [add_sub_cancel_right]
    refine ⟨LinearEquiv.ofBijective (p.liftQ L ker.le) ⟨?_,?_⟩, fun a b => rfl⟩
    · exact LinearMap.ker_eq_bot.mp (p.ker_liftQ_eq_bot L ker.le ker.ge)
    · rw [← LinearMap.range_eq_top, Submodule.range_liftQ]
      exact LinearMap.range_eq_top.mpr sur
  choose e he using aux
  have rr {A : Type} [AddCommGroup A] (w : A × A) : rot (rot w) = -w := by ext <;> simp [rot]
  exact ⟨e, he, fun z w => by rw [LinearEquiv.apply_symm_apply, rr, map_neg, LinearEquiv.symm_apply_apply], rr⟩


theorem independent : IndexNormalSpec.independent := by
  intro M n i C F hc hf
  refine ⟨fun (t : ℝ) z => C z + t • (F z - C z), by funext z; exact (congrArg (C z + ·) (zero_smul ℝ (F z - C z))).trans (add_zero _), by funext z; simp,
    ?_, fun t => ⟨hc.1.add ((show ContDiff ℝ ∞ (fun A : EndV n => t • A) from (t • ContinuousLinearMap.id ℝ (EndV n)).contDiff).contMDiff.comp (hf.1.sub hc.1)), ?_⟩⟩
  · exact (hc.1.continuous.comp continuous_snd).add (continuous_fst.smul
      ((hf.1.continuous.sub hc.1.continuous).comp continuous_snd))
  intro z a b
  rw [hc.2]
  apply and_congr_right
  intro ha
  have h := ((hc.2 z a (F z a)).mp ((hf.2 z a (F z a)).mpr
    ⟨ha, by rw [sub_self]; exact Submodule.zero_mem _⟩)).2
  have ht := (LinearMap.range (D i z.1)).smul_mem t h
  simp only [add_apply, smul_apply,
    sub_apply, ← sub_sub]
  exact ⟨fun hb => Submodule.sub_mem _ hb ht, fun hb => by
    simpa using (LinearMap.range (D i z.1)).add_mem hb ht⟩

theorem smooth_di {i : M → V n} (h : Embedded i) :
    ContMDiff M.model.tangent 𝓘(ℝ, V n × V n) ∞ (di i) := by
  have ht := h.1.contMDiff_tangentMap (m := ∞) (by simp)
  exact (h.1.comp (Bundle.contMDiff_proj (TangentSpace M.model : M → Type))).prodMk_space
    ((contMDiff_snd_tangentBundle_modelSpace _ _).comp ht)

def induced {i : M → V n} (h : Embedded i) : RiemannianMetric M where
  g x := (innerₗ (V n)).compl₁₂ (D i x) (D i x)
  symm x v w := real_inner_comm (D i x w) (D i x v)
  positive x v hv := real_inner_self_pos.mpr (fun he => hv (h.2.1 x (he.trans (map_zero _).symm)))
  smooth U _ X Y hx hy := by
    have h₁ : ContDiff ℝ ∞ (fun p : V n × V n => inner ℝ p.1 p.2) :=
      contDiff_fst.inner ℝ contDiff_snd
    have h₂ := (contMDiff_prod_module_iff _).mp (smooth_di h) |>.2
    exact h₁.contMDiff.comp_contMDiffOn ((h₂.comp_contMDiffOn hx).prodMk_space
      (h₂.comp_contMDiffOn hy))

def path (g h : RiemannianMetric M) (t : Set.Icc (0 : ℝ) 1) : RiemannianMetric M where
  g x := (1 - t.val) • g.g x + t.val • h.g x
  symm x v w := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, g.symm x v w, h.symm x v w]
  positive x v hv := by
    change 0 < (1 - t.val) * g.g x v v + t.val * h.g x v v
    rcases t.property.1.eq_or_lt with he|he
    · simpa [← he] using g.positive x v hv
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr t.property.2) (g.positive x v hv).le)
      (mul_pos he (h.positive x v hv))
  smooth U hu X Y hx hy := by
    have hg := g.smooth U hu X Y hx hy
    have hh := h.smooth U hu X Y hx hy
    unfold ScalarOn at *
    have mul (a : ℝ) : ContDiff ℝ ∞ (fun x : ℝ => a * x) := contDiff_const.mul contDiff_id
    exact ((mul (1 - t.val)).contMDiff.comp_contMDiffOn hg).add
      ((mul t.val).contMDiff.comp_contMDiffOn hh)

theorem metrics : IndexNormalSpec.metrics := by
  intro M n i _ hi
  refine ⟨⟨induced hi⟩, ?_, fun g h => ⟨path g h, ?_, ?_, fun _ _ _ _ => rfl⟩⟩
  · intro g x
    have inj : Function.Injective (g.g x) := by
      refine (injective_iff_map_eq_zero _).mpr fun v hv => by_contra fun h => ?_
      exact (g.positive x v h).ne' (by rw [hv]; rfl)
    exact ⟨LinearEquiv.ofBijective (g.g x) ⟨inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp inj⟩,
      fun _ => rfl⟩
  · cases g; simp [path]
  · cases h; simp [path]

open Filter Topology Bundle
abbrev E (M : Manifold) := Fin M.dim → ℝ
abbrev chartTM (x : M) := trivializationAt (E M) (TangentSpace M.model) x

def A (i : M → V n) (x y : M) : E M →L[ℝ] V n :=
  (D i y).toContinuousLinearMap.comp ((chartTM x).symmL ℝ y)

theorem smoothCLM {X H W U Y : Type} [TopologicalSpace H] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {I : ModelWithCorners ℝ W H} [TopologicalSpace X] [ChartedSpace H X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → U →L[ℝ] Y} {x : X}
    (h : ∀ u, ContMDiffAt I 𝓘(ℝ, Y) ∞ (fun y => f y u) x) :
    ContMDiffAt I 𝓘(ℝ, U →L[ℝ] Y) ∞ f x := by
  let d : U ≃L[ℝ] (Fin (Module.finrank ℝ U) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let e := (d.arrowCongr (ContinuousLinearEquiv.refl ℝ Y)).trans
    (ContinuousLinearEquiv.piRing _)
  have hf : ContMDiffAt I 𝓘(ℝ, Fin (Module.finrank ℝ U) → Y) ∞ (e ∘ f) x := by
    apply contMDiffAt_pi_module_iff.mpr
    intro j
    exact h (d.symm (Pi.single j 1))
  simpa [Function.comp_def] using e.symm.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp x hf

def liftT (x y : M) (w : E M) : TM M := ⟨y,(chartTM x).symmL ℝ y w⟩

theorem smoothLift (x y : M) (hy : y ∈ (chartTM x).baseSet) (w : E M) :
    ContMDiffAt (M.model.prod 𝓘(ℝ, E M)) M.model.tangent ∞
      (fun p : M × E M => liftT x p.1 p.2) (y,w) := by
  let e := chartTM x
  have ht : (y,w) ∈ e.target := e.mem_target.mpr hy
  apply ((e.contMDiffOn_symm (IB := M.model) (n := ∞)).contMDiffAt
    (e.open_target.mem_nhds ht)).congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds ht] with p hp
  have hb := e.mem_target.mp hp
  unfold liftT
  rw [e.symmL_apply hb, e.mk_symm hb]

theorem smoothA {i : M → V n} (hi : Embedded i) (x y : M) (hy : y ∈ (chartTM x).baseSet) :
    ContMDiffAt M.model 𝓘(ℝ, E M →L[ℝ] V n) ∞ (A i x) y := by
  apply smoothCLM
  intro w
  exact ((contMDiff_prod_module_iff _).mp (smooth_di hi)).2.contMDiffAt.comp y
    ((smoothLift x y hy w).comp y (contMDiffAt_id.prodMk contMDiffAt_const))

theorem localLeft {i : M → V n} (hi : Embedded i) (x : M) :
    ∃ B : M → V n →L[ℝ] E M, ∀ᶠ y in 𝓝 x,
      ContMDiffAt M.model 𝓘(ℝ, V n →L[ℝ] E M) ∞ B y ∧ ∀ v, B y (A i x y v) = v := by
  have hx : x ∈ (chartTM x).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hin : Function.Injective (A i x x) := by
    intro u v huv
    have h : (chartTM x).symmL ℝ x u = (chartTM x).symmL ℝ x v := hi.2.1 x huv
    simpa only [Trivialization.continuousLinearMapAt_symmL _ hx] using
      congrArg ((chartTM x).continuousLinearMapAt ℝ x) h
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective (A i x x).toLinearMap
    (LinearMap.ker_eq_bot.mpr hin)
  let L := l.toContinuousLinearMap
  let G := fun y => L.comp (A i x y)
  have hG (y : M) (hy : y ∈ (chartTM x).baseSet) :
      ContMDiffAt M.model 𝓘(ℝ, E M →L[ℝ] E M) ∞ G y :=
    contMDiffAt_const.clm_comp (smoothA hi x y hy)
  have hg : ContinuousAt G x := (hG x hx).continuousAt
  have eq : G x = ContinuousLinearMap.id ℝ (E M) := by
    ext v : 1
    exact congrArg (fun f : E M →ₗ[ℝ] E M => f v) hl
  have inv : (G x).IsInvertible := by
    rw [eq]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  refine ⟨fun y => (G y).inverse.comp L, ?_⟩
  filter_upwards [hg.eventually inv.eventually_nhds, (chartTM x).open_baseSet.mem_nhds hx] with y hy hye
  constructor
  · exact (((hy.contDiffAt_map_inverse (n := ∞)).contMDiffAt.comp y (hG y hye))).clm_comp
      contMDiffAt_const
  intro v
  exact hy.inverse_apply_eq.mpr rfl

theorem proper {i : M → V n} (hc : Closed M) (hi : Embedded i) :
    IsProperMap (di i) := by
  let : CompactSpace M := hc.1
  refine isProperMap_iff_ultrafilter.mpr ⟨(smooth_di hi).continuous, ?_⟩
  intro u p hp
  let b : TM M → M := fun z => z.1
  let x := (u.map b).lim
  have hx : Tendsto b u (𝓝 x) := (u.map b).le_nhds_lim
  obtain ⟨B,hBA⟩ := localLeft hi x
  have hB := hBA.self_of_nhds.1.continuousAt
  let e := chartTM x
  have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have happ : Continuous (fun q : (V n →L[ℝ] E M) × V n => q.1 q.2) := by fun_prop
  have ht := hx.prodMk_nhds (happ.continuousAt.tendsto.comp ((hB.tendsto.comp hx).prodMk_nhds hp.snd_nhds))
  have hlim := (e.toOpenPartialHomeomorph.continuousAt_symm
    (e.mem_target.mpr (show (x,B x p.2).1 ∈ e.baseSet from he))).tendsto.comp ht
  have hid : Tendsto (id : TM M → TM M) u (𝓝 (e.toOpenPartialHomeomorph.symm (x,B x p.2))) := by
    apply hlim.congr'
    filter_upwards [hx.eventually hBA, hx.eventually (e.open_baseSet.eventually_mem he)] with z hz hze
    change e.toOpenPartialHomeomorph.symm (z.1, B z.1 (D i z.1 z.2)) = z
    have hv := hz.2 (e.continuousLinearMapAt ℝ z.1 z.2)
    change B z.1 (D i z.1 (e.symmL ℝ z.1 (e.continuousLinearMapAt ℝ z.1 z.2))) = _ at hv
    rw [e.symmL_continuousLinearMapAt hze] at hv
    rw [hv, ← e.mk_symm hze, ← e.symmL_apply (R := ℝ) hze, e.symmL_continuousLinearMapAt hze]
  exact ⟨_, tendsto_nhds_unique ((smooth_di hi).continuous.continuousAt.tendsto.comp hid) hp, hid⟩

theorem closedEmbedding {i : M → V n} (hc : Closed M) (hi : Embedded i) :
    IsClosedEmbedding (di i) := by
  refine .of_continuous_injective_isClosedMap (smooth_di hi).continuous ?_ (proper hc hi).isClosedMap
  rintro ⟨x,v⟩ ⟨y,w⟩ h
  have e : x = y := hi.2.2.injective (congrArg Prod.fst h)
  subst y
  have : v = w := hi.2.1 x (congrArg Prod.snd h)
  rw [this]


theorem derivPost {X H W U Y : Type} [TopologicalSpace H] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {I : ModelWithCorners ℝ W H} [TopologicalSpace X] [ChartedSpace H X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → U} {x : X} (hf : ContMDiffAt I 𝓘(ℝ, U) ∞ f x) (L : U →L[ℝ] Y)
    (v : TangentSpace I x) :
    (mfderiv I 𝓘(ℝ, Y) (L ∘ f) x v : Y) = L (mfderiv I 𝓘(ℝ, U) f x v) := by
  rw [mfderiv_comp x (L.contDiff.contMDiff.contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
    (hf.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, L.fderiv]
  rfl

theorem derivPair {X H W : Type} [TopologicalSpace H] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {I : ModelWithCorners ℝ W H} [TopologicalSpace X] [ChartedSpace H X]
    {f : X → V n × V n} {x : X} (hf : ContMDiffAt I 𝓘(ℝ, V n × V n) ∞ f x)
    (v : TangentSpace I x) :
    (mfderiv I 𝓘(ℝ, V n × V n) f x v : V n × V n) =
    (mfderiv I 𝓘(ℝ, V n) (Prod.fst ∘ f) x v, mfderiv I 𝓘(ℝ, V n) (Prod.snd ∘ f) x v) := by
  exact Prod.ext (derivPost hf (ContinuousLinearMap.fst ℝ _ _) v).symm
    (derivPost hf (ContinuousLinearMap.snd ℝ _ _) v).symm

abbrev imageD (i : M → V n) (z : TM M) : Submodule ℝ (V n × V n) :=
  LinearMap.range (DD i z)

theorem compositeMem {i : M → V n} (hi : Embedded i)
    {X H W : Type} [TopologicalSpace H] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {I : ModelWithCorners ℝ W H} [TopologicalSpace X] [ChartedSpace H X]
    {f : X → TM M} {x : X} (hf : ContMDiffAt I M.model.tangent ∞ f x)
    (v : TangentSpace I x) :
    (mfderiv I 𝓘(ℝ, V n) (Prod.fst ∘ di i ∘ f) x v,
      mfderiv I 𝓘(ℝ, V n) (Prod.snd ∘ di i ∘ f) x v) ∈ imageD i (f x) := by
  have h := derivPair ((smooth_di hi).contMDiffAt.comp x hf) v
  rw [mfderiv_comp x ((smooth_di hi).contMDiffAt.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))] at h
  exact ⟨mfderiv I M.model.tangent f x v,h⟩

theorem vertical {i : M → V n} (hi : Embedded i) (z : TM M) (u : Tangent M z.1) :
    (0,D i z.1 u) ∈ imageD i z := by
  let x := z.1
  let e := chartTM x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let w := e.continuousLinearMapAt ℝ x z.2
  let v := e.continuousLinearMapAt ℝ x u
  have hf : ContMDiffAt 𝓘(ℝ, E M) M.model.tangent ∞ (liftT x x) w :=
    (smoothLift x x hx w).comp w (contMDiffAt_const.prodMk contMDiffAt_id)
  have h := compositeMem hi hf v
  change (mfderiv 𝓘(ℝ, E M) 𝓘(ℝ, V n) (fun _ => i x) w v,
    mfderiv 𝓘(ℝ, E M) 𝓘(ℝ, V n) (A i x x) w v) ∈ imageD i (liftT x x w) at h
  rw [mfderiv_const, mfderiv_eq_fderiv, (A i x x).fderiv] at h
  change ((0 : V n), D i x (e.symmL ℝ x (e.continuousLinearMapAt ℝ x u))) ∈
    imageD i ⟨x,e.symmL ℝ x (e.continuousLinearMapAt ℝ x z.2)⟩ at h
  rw [e.symmL_continuousLinearMapAt hx, e.symmL_continuousLinearMapAt hx] at h
  exact h

def good (i : M → V n) (z : TM M) : Set (EndV n) :=
  {C | ∀ v, (D i z.1 v, C (D i z.1 v)) ∈ imageD i z}

theorem goodConvex (i : M → V n) (z : TM M) : Convex ℝ (good i z) := by
  intro C hc F hf a b _ _ hab v
  have h := (imageD i z).add_mem ((imageD i z).smul_mem a (hc v))
    ((imageD i z).smul_mem b (hf v))
  change (a • D i z.1 v + b • D i z.1 v, a • C (D i z.1 v) + b • F (D i z.1 v)) ∈ _ at h
  rw [← add_smul, hab, one_smul] at h
  exact h

def correction (i : M → V n) (x : M) (B : M → V n →L[ℝ] E M) (z : TM M) : EndV n :=
  let w := B z.1 (D i z.1 z.2)
  let L : Tangent M z.1 →L[ℝ] (E M →L[ℝ] V n) :=
    mfderiv M.model 𝓘(ℝ, E M →L[ℝ] V n) (A i x) z.1
  (ContinuousLinearMap.apply ℝ (V n) w).comp
    (L.comp (((chartTM x).symmL ℝ z.1).comp (B z.1)))

theorem correctionGood {i : M → V n} (hi : Embedded i) (x : M)
    (B : M → V n →L[ℝ] E M) (z : TM M) (hz : z.1 ∈ (chartTM x).baseSet)
    (hb : ∀ v, B z.1 (A i x z.1 v) = v) : correction i x B z ∈ good i z := by
  let e := chartTM x
  have recov (v : Tangent M z.1) : e.symmL ℝ z.1 (B z.1 (D i z.1 v)) = v := by
    have h := hb (e.continuousLinearMapAt ℝ z.1 v)
    change B z.1 (D i z.1 (e.symmL ℝ z.1 (e.continuousLinearMapAt ℝ z.1 v))) = _ at h
    rw [e.symmL_continuousLinearMapAt hz] at h
    rw [h, e.symmL_continuousLinearMapAt hz]
  let w := B z.1 (D i z.1 z.2)
  let f : M → TM M := fun y => liftT x y w
  have hf : ContMDiffAt M.model M.model.tangent ∞ f z.1 :=
    (smoothLift x z.1 hz w).comp z.1 (contMDiffAt_id.prodMk contMDiffAt_const)
  have he : f z.1 = z := by
    change (⟨z.1, e.symmL ℝ z.1 (B z.1 (D i z.1 z.2))⟩ : TM M) = z
    rw [recov]
  intro v
  have h := compositeMem hi hf v
  let L := ContinuousLinearMap.apply ℝ (V n) w
  change (D i z.1 v, (mfderiv M.model 𝓘(ℝ, V n) (L ∘ A i x) z.1 v : V n)) ∈ imageD i (f z.1) at h
  rw [he, derivPost (smoothA hi x z.1 hz)] at h
  change (D i z.1 v, L (mfderiv M.model 𝓘(ℝ, E M →L[ℝ] V n) (A i x) z.1
    (e.symmL ℝ z.1 (B z.1 (D i z.1 v))))) ∈ imageD i z
  rw [recov]
  exact h

theorem correctionSmooth {i : M → V n} (hi : Embedded i) (x : M)
    (B : M → V n →L[ℝ] E M) (z : TM M) (hz : z.1 ∈ (chartTM x).baseSet)
    (hb : ContMDiffAt M.model 𝓘(ℝ, V n →L[ℝ] E M) ∞ B z.1) :
    ContMDiffAt M.model.tangent 𝓘(ℝ, EndV n) ∞ (correction i x B) z := by
  apply smoothCLM
  intro a
  let p : TM M → M := fun q => q.1
  have hp : ContMDiffAt M.model.tangent M.model ∞ p z :=
    (Bundle.contMDiff_proj (TangentSpace M.model : M → Type)).contMDiffAt
  have hB := hb.comp z hp
  let s : TM M → TM M := fun q => liftT x q.1 (B q.1 a)
  have hs : ContMDiffAt M.model.tangent M.model.tangent ∞ s z :=
    (smoothLift x z.1 hz (B z.1 a)).comp z (hp.prodMk (hB.clm_apply contMDiffAt_const))
  have hA := (smoothA hi x z.1 hz).contMDiffAt_tangentMap (X := s z) (m := ∞) (by simp)
  have hD := ((contMDiff_snd_tangentBundle_modelSpace _
    𝓘(ℝ, E M →L[ℝ] V n)).contMDiffAt.comp (s z) hA).comp z hs
  exact hD.clm_apply (hB.clm_apply
    ((contMDiff_prod_module_iff _).mp (smooth_di hi)).2.contMDiffAt)

theorem globalCorrection {i : M → V n} (hc : Closed M) (hi : Embedded i) :
    ∃ C : TM M → EndV n, ContMDiff M.model.tangent 𝓘(ℝ, EndV n) ∞ C ∧
      ∀ z, C z ∈ good i z := by
  have loc (z : TM M) : ∃ U ∈ 𝓝 z, ∃ g : TM M → EndV n,
      ContMDiffOn M.model.tangent 𝓘(ℝ, EndV n) ∞ g U ∧ ∀ y ∈ U, g y ∈ good i y := by
    let x := z.1
    obtain ⟨B,hB⟩ := localLeft hi x
    have hx : x ∈ (chartTM x).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
    have hp : Continuous (fun q : TM M => q.1) :=
      (Bundle.contMDiff_proj (n := ∞) (IB := M.model) (TangentSpace M.model : M → Type)).continuous
    refine ⟨_, hp.continuousAt.preimage_mem_nhds
      (inter_mem ((chartTM x).open_baseSet.mem_nhds hx) hB), correction i x B, ?_, ?_⟩
    · exact fun y hy => (correctionSmooth hi x B y hy.1 hy.2.1).contMDiffWithinAt
    · exact fun y hy => correctionGood hi x B y hy.1 hy.2.2
  let : SigmaCompactSpace (TM M) := (closedEmbedding hc hi).sigmaCompactSpace
  let : T2Space (TM M) := (closedEmbedding hc hi).isEmbedding.t2Space
  obtain ⟨C,hC⟩ := exists_contMDiffMap_forall_mem_convex_of_local M.model.tangent
    (n := ⊤) (goodConvex i) loc
  exact ⟨C,C.contMDiff,hC⟩


theorem fullRange {X Y W : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (f : X →ₗ[ℝ] W) (g : Y →ₗ[ℝ] W) (hg : Function.Injective g)
    (hle : LinearMap.range g ≤ LinearMap.range f)
    (hd : Module.finrank ℝ X = Module.finrank ℝ Y) :
    Function.Injective f ∧ LinearMap.range f = LinearMap.range g := by
  have hr : LinearMap.range g = LinearMap.range f :=
    Submodule.eq_of_le_of_finrank_le hle (by
      rw [LinearMap.finrank_range_of_inj hg, ← hd]
      exact LinearMap.finrank_range_le f)
  refine ⟨LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp ?_), hr.symm⟩
  have h := f.finrank_range_add_finrank_ker
  rw [← hr, LinearMap.finrank_range_of_inj hg, hd] at h
  exact Nat.add_left_cancel (h.trans (Nat.add_zero _).symm)

theorem splitAt {i : M → V n} (hi : Embedded i) (z : TM M) {C : EndV n} (hc : C ∈ good i z) :
    Function.Injective (DD i z) ∧
    ∀ a b, (a,b) ∈ imageD i z ↔
      a ∈ LinearMap.range (D i z.1) ∧ b - C a ∈ LinearMap.range (D i z.1) := by
  let T := Tangent M z.1
  let d := D i z.1
  let f := d.comp (LinearMap.fst ℝ T T)
  let g := f.prod (C.toLinearMap.comp f + d.comp (LinearMap.snd ℝ T T))
  have inj : Function.Injective g := by
    rintro ⟨a,b⟩ ⟨u,v⟩ h
    have ha : a = u := hi.2.1 z.1 (congrArg Prod.fst h)
    subst u
    have h₂ : C (d a) + d b = C (d a) + d v := congrArg Prod.snd h
    rw [hi.2.1 z.1 (add_left_cancel h₂)]
  have le : LinearMap.range g ≤ imageD i z := by
    rintro _ ⟨⟨a,b⟩, rfl⟩
    have h := (imageD i z).add_mem (hc a) (vertical hi z b)
    rw [Prod.mk_add_mk, add_zero] at h
    exact h
  let F : TangentSpace M.model.tangent z →ₗ[ℝ] V n × V n := DD i z
  obtain ⟨hF, he⟩ := fullRange F g inj le (by rfl)
  refine ⟨hF, fun a b => ?_⟩
  change (a,b) ∈ LinearMap.range F ↔ _
  rw [he]
  constructor
  · rintro ⟨⟨u,v⟩,h⟩
    change (d u, C (d u) + d v) = (a,b) at h
    cases h
    exact ⟨⟨u,rfl⟩,⟨v,(add_sub_cancel_left _ _).symm⟩⟩
  · rintro ⟨⟨u,rfl⟩,⟨v,h⟩⟩
    refine ⟨(u,v),Prod.ext rfl ?_⟩
    change C (D i z.1 u) + D i z.1 v = b
    rw [h, add_sub_cancel]

theorem properEmbedding : IndexNormalSpec.properEmbedding := by
  intro M n i hc hi
  obtain ⟨C,_,h⟩ := globalCorrection hc hi
  exact ⟨smooth_di hi, proper hc hi, (closedEmbedding hc hi).isEmbedding,
    fun z => (splitAt hi z (h z)).1⟩

theorem splittingExists : IndexNormalSpec.splittingExists := by
  intro M n i hc hi
  obtain ⟨C,hC,h⟩ := globalCorrection hc hi
  exact ⟨C,hC,fun z => (splitAt hi z (h z)).2⟩

theorem bundleIdentification : IndexNormalSpec.bundleIdentification := by
  intro M n i X _ p C hp hC hs
  let : TopologicalSpace (Σ x, TangentNormal i (p x)) :=
    TopologicalSpace.coinduced (sourceQ i p) inferInstance
  let : TopologicalSpace (Σ x, DoubleNormal i (p x)) :=
    TopologicalSpace.coinduced (targetQ i p) inferInstance
  have hq : IsQuotientMap (sourceQ i p) := by
    refine ⟨⟨rfl⟩, ?_⟩
    rintro ⟨x,w⟩
    obtain ⟨v,rfl⟩ := (imageD i (p x)).mkQ_surjective w
    exact ⟨(x,v),rfl⟩
  have hr : IsQuotientMap (targetQ i p) := by
    refine ⟨⟨rfl⟩, ?_⟩
    rintro ⟨x,a,b⟩
    let q := LinearMap.range (D i (p x).1)
    obtain ⟨u,rfl⟩ := q.mkQ_surjective a
    obtain ⟨v,rfl⟩ := q.mkQ_surjective b
    exact ⟨(x,u,v),rfl⟩
  choose f hf using fun x => identification i (C x) (hs x)
  let e : (Σ x, TangentNormal i (p x)) ≃ (Σ x, DoubleNormal i (p x)) :=
    Equiv.sigmaCongrRight (fun x => (f x (p x)).toEquiv)
  have he (x : X) (a b : V n) :
      e (sourceQ i p (x,a,b)) = targetQ i p (x,a,b - C x (p x) a) :=
    congrArg (Sigma.mk x) ((hf x).1 (p x) a b)
  have hi (x : X) (a b : V n) :
      e.symm (targetQ i p (x,a,b)) = sourceQ i p (x,a,b + C x (p x) a) := by
    apply e.injective
    rw [e.apply_symm_apply, he, add_sub_cancel_right]
  have hc : Continuous (fun u : X × V n × V n => C u.1 (p u.1) u.2.1) :=
    (hC.comp (continuous_fst.prodMk (hp.comp continuous_fst))).clm_apply continuous_snd.fst
  refine ⟨⟨e,hq.continuous_iff.mpr ?_,hr.continuous_iff.mpr ?_⟩,he,hi,
    hr.continuous_iff.mpr ?_⟩
  · exact (hr.continuous.comp (continuous_fst.prodMk
      (continuous_snd.fst.prodMk (continuous_snd.snd.sub hc)))).congr
        fun u => (he u.1 u.2.1 u.2.2).symm
  · exact (hq.continuous.comp (continuous_fst.prodMk
      (continuous_snd.fst.prodMk (continuous_snd.snd.add hc)))).congr
        fun u => (hi u.1 u.2.1 u.2.2).symm
  · apply (hr.continuous.comp (continuous_fst.prodMk
      (continuous_snd.snd.neg.prodMk continuous_snd.fst))).congr
    rintro ⟨x,a,b⟩
    let q := (LinearMap.range (D i (p x).1)).mkQ
    exact congrArg (fun v : Normal i (p x).1 =>
      (⟨x,v,q a⟩ : Σ y, DoubleNormal i (p y))) (map_neg q b)

end IndexGeometry.TOP05.IndexNormal
