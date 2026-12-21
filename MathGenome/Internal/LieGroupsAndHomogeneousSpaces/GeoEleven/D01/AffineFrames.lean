import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.AffineFrames
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GenomeAffine
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0102

open Set Filter
open scoped Topology ContDiff Manifold Matrix
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.FrameData
  SmoothManifolds.SectionExtension
open P202.ConnectionData

namespace GeoEleven.AffineFrames
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Specs.GeoEleven.AffineFrames
noncomputable section
universe u v w t

abbrev FrameCover := @FrameCoverData
abbrev LocalForms := @LocalFormsData
abbrev matrix := @matrixValue
abbrev Compatible := @CompatibleValue
abbrev evaluateLocal := @localValue
abbrev Represents := @RepresentsValue


theorem connectionForms : connectionFormsType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B C U hU b
  refine ⟨⟨connectionForm C b, P202.Geometry.ConnectionForms.connectionForm_smooth B C hU b⟩, rfl, ?_⟩
  intro s p v
  apply (b.basis p).equivFun.injective
  rw [localValue, LinearEquiv.apply_symm_apply]
  funext i
  exact Geo0701.C0102.local_frame_formula B C b s p v i

theorem frameGauge : frameGaugeType.{u,v,w} :=
  Geo0701.C0102.local_frame_transformation

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifolds.AtlasData.SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

theorem connectionCover : connectionCoverType.{u,v,w,t} := by
  intro n r a M _ S ι E _ _ _ B κ A C
  classical
  choose Ω hΩ hRep using fun k => connectionForms C (A.frame k)
  refine ⟨Ω, ?_, fun k => ⟨hΩ k, hRep k⟩⟩
  intro k l p v
  let h := (A.isOpen_domain k).inter (A.isOpen_domain l)
  let b := restrictFrame (hU := h) (A.frame k) inter_subset_left
  let c := restrictFrame (hU := h) (A.frame l) inter_subset_right
  have hb : connectionMatrix C b p v = matrix (Ω k) ⟨p.val, p.property.1⟩ v := by
    ext i j
    change connectionForm C b p i j v = (Ω k).form ⟨p.val, p.property.1⟩ i j v
    rw [hΩ k]
    exact congrArg (fun F : TangentSpace S p.val →ₗ[ℝ] ℝ => F v)
      (P202.Geometry.ConnectionForms.connectionForm_restriction B C (hU := h)
        inter_subset_left (A.frame k) p i j)
  have hc : connectionMatrix C c p v = matrix (Ω l) ⟨p.val, p.property.2⟩ v := by
    ext i j
    change connectionForm C c p i j v = (Ω l).form ⟨p.val, p.property.2⟩ i j v
    rw [hΩ l]
    exact congrArg (fun F : TangentSpace S p.val →ₗ[ℝ] ℝ => F v)
      (P202.Geometry.ConnectionForms.connectionForm_restriction B C (hU := h)
        inter_subset_right (A.frame l) p i j)
  simpa only [hb, hc] using frameGauge B C b c p v

private theorem represents_globals {U : Set M} {hU : IsOpen U}
    {b : LocalFrame B U hU} {Ω : LocalForms S r U} {C : Connection B}
    (h : Represents b Ω C) (X : Field S) (s : Section B) (p : U) :
    (C.cov X s).val p.val = evaluateLocal b Ω (fun q : U => s.val q.val) p (X.val p.val) := by
  rw [← P202.Geometry.ConnectionForms.covOn_global B C U hU X s p, P202.Geometry.ConnectionForms.covOn_pointDerivative B C]
  exact h (restrictGlobalSection s U hU) p (X.val p.val)

private theorem derivative_of_rep (f : M → ℝ) (g : GlobalSmooth S)
    (p : M) (hg : g.val =ᶠ[𝓝 p] f) (X : Field S) :
    scalarDerivative S f p (X.val p) = (act S X g).val p :=
  P202.Geometry.ConnectionForms.scalarDerivative_representative f g p hg (X.val p)

private theorem derivative_congr {f g : M → ℝ} {p : M}
    (hf : VectorSmoothAt S.smoothStructure.val f p) (h : f =ᶠ[𝓝 p] g)
    (v : TangentSpace S p) : scalarDerivative S f p v = scalarDerivative S g p v := by
  obtain ⟨k, hk, he⟩ := SmoothManifolds.exists_global_representative S p f
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr hf)
  let K : GlobalSmooth S := ⟨k, (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr hk⟩
  rw [P202.Geometry.ConnectionForms.scalarDerivative_representative _ K _ he,
    P202.Geometry.ConnectionForms.scalarDerivative_representative _ K _ (he.trans h)]

private theorem form_eval_smooth {U : Set M} (Ω : LocalForms S r U)
    (X : Field S) (p : U) (i j : Fin r) :
    VectorSmoothAt S.smoothStructure.val
      (fun q => totalSection (E := fun z => Module.Dual ℝ (TangentSpace S z))
        (fun z : U => Ω.form z i j) q (X.val q)) p.val := by
  let K : SmoothManifolds.BundleOperationsData.CotangentBundle S := {
    tangent := P202.MetricData.tangentStructure S
    realization := P202.MetricData.tangentRealization S
    dual := cotangentDual S }
  exact SmoothManifolds.Covectors.evaluation_smoothAt S K id _ X.val p.val
    (SmoothManifolds.manifoldContDiff_id _ _ S.smoothStructure.property.1)
    (Ω.smooth i j p.val p.property) ((originalField S X).smooth p.val)


open P202.Geometry.ConnectionForms
  (section_ext section_add_apply section_smul_apply mulSection_apply local_coefficients_representative
    local_frame_representative)

private theorem smooth_germ_representative {f : M → ℝ} {p : M}
    (hf : VectorSmoothAt S.smoothStructure.val f p) :
    ∃ g : GlobalSmooth S, g.val =ᶠ[𝓝 p] f := by
  obtain ⟨g, hg, he⟩ := SmoothManifolds.exists_global_representative S p f
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr hf)
  exact ⟨⟨g, (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr hg⟩, he⟩

private theorem globalSum_apply {J : Type*} [Fintype J] (f : J → GlobalSmooth S) (p : M) :
    (∑ j, f j).val p = ∑ j, (f j).val p := by
  exact (congrFun (map_sum (SmoothManifolds.TangentData.globalSmoothAlgebra S).val
    f Finset.univ) p).trans (Finset.sum_apply p _ _)

private theorem act_mul (X : Field S) (f g : GlobalSmooth S) (p : M) :
    (act S X (f * g)).val p =
      (act S X f).val p * g.val p + f.val p * (act S X g).val p := by
  have h := congrArg (fun z : GlobalSmooth S => z.val p) ((act S X).leibniz f g)
  change _ = f.val p * (act S X g).val p + g.val p * (act S X f).val p at h
  rw [h]
  ring

section OnFrame
variable {U : Set M} {hU : IsOpen U} (b : LocalFrame B U hU) (Ω : LocalForms S r U)

private def coeff (s : Section B) (p : U) : Euclidean r :=
  (b.basis p).equivFun (s.val p.val)

private def deriv (s : Section B) (p : U) (v : TangentSpace S p.val) : Euclidean r :=
  fun i => scalarDerivative S (totalize (fun q : U => coeff b s q i)) p.val v

private theorem localValue_column (s : Section B) (p : U) (v : TangentSpace S p.val) :
    evaluateLocal b Ω (fun q : U => s.val q.val) p v =
      (b.basis p).equivFun.symm (deriv b s p v + matrix Ω p v *ᵥ coeff b s p) := rfl

private theorem coeff_representatives (s : Section B) (p : U) :
    ∃ f : Fin r → GlobalSmooth S, ∀ i,
      (f i).val =ᶠ[𝓝 p.val] totalize (fun q : U => coeff b s q i) :=
  local_coefficients_representative B b _ (restrictGlobalSection s U hU).property p

private theorem localValue_smooth (X : Field S) (s : Section B) (p : U) :
    ManifoldSmoothAt S.smoothStructure.val B.totalManifold.smoothStructure.val
      (fun q => (⟨q, totalSection (fun z : U =>
        evaluateLocal b Ω (fun x : U => s.val x.val) z (X.val z.val)) q⟩ :
        Bundle.TotalSpace (Euclidean r) E)) p.val := by
  classical
  obtain ⟨f, hf⟩ := coeff_representatives b s p
  obtain ⟨e, he⟩ := local_frame_representative B b p
  choose g hg using fun i j => smooth_germ_representative (form_eval_smooth Ω X p i j)
  let v (i : Fin r) : GlobalSmooth S := act S X (f i) + ∑ j, g i j * f j
  let z : Section B := ∑ i, mulSection (v i) (e i)
  apply section_smoothAt_congr B (z.property p.val)
  filter_upwards [hU.mem_nhds p.property, eventually_all.mpr (fun i => (hf i).eventually_nhds),
    eventually_all.mpr he, eventually_all.mpr (fun i => eventually_all.mpr (hg i))] with
      q hq hfq heq hgq
  simp only [totalSection_of_mem _ q hq, localValue_column]
  unfold z
  simp only [Submodule.coe_sum, Finset.sum_apply, mulSection_apply]
  rw [← (b.basis ⟨q, hq⟩).sum_equivFun
    ((b.basis ⟨q, hq⟩).equivFun.symm
      (deriv b s ⟨q, hq⟩ (X.val q) + matrix Ω ⟨q, hq⟩ (X.val q) *ᵥ coeff b s ⟨q, hq⟩))]
  simp only [LinearEquiv.apply_symm_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [heq i, totalSection_of_mem _ q hq, ← (b.basis_eq ⟨q, hq⟩ i)]
  congr 1
  change _ + (∑ j, g i j * f j).val q =
    deriv b s ⟨q, hq⟩ (X.val q) i + ∑ j, Ω.form ⟨q, hq⟩ i j (X.val q) * coeff b s ⟨q, hq⟩ j
  rw [globalSum_apply]
  rw [show deriv b s ⟨q, hq⟩ (X.val q) i = (act S X (f i)).val q from
    derivative_of_rep _ (f i) q (hfq i) X]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change (g i j).val q * (f j).val q = _
  have hj : (f j).val =ᶠ[𝓝 q] totalize (fun x : U => coeff b s x j) := hfq j
  rw [hgq i j, totalSection_of_mem _ q hq, hj.eq_of_nhds, totalize_of_mem _ q hq]

private theorem localValue_congr (s t : ∀ q : U, E q.val) (p : U)
    (hs : ManifoldSmooth (openSubsetAtlas S.smoothStructure.val U hU)
      B.totalManifold.smoothStructure.val
      (fun q => (⟨q.val, s q⟩ : Bundle.TotalSpace (Euclidean r) E)))
    (he : ∀ᶠ q in 𝓝 p.val, totalSection s q = totalSection t q)
    (v : TangentSpace S p.val) :
    evaluateLocal b Ω s p v = evaluateLocal b Ω t p v := by
  have hp : s p = t p := by
    simpa only [totalSection_of_mem _ _ p.property] using he.self_of_nhds
  unfold evaluateLocal localValue
  congr 1
  funext i
  simp only [coefficients, hp]
  congr 1
  apply derivative_congr (S := S)
  · exact VectorSmoothAt.totalize hU
      ((SmoothManifolds.Frames.smooth_section_iff_coefficients B U hU b s).mp hs i p)
  · filter_upwards [he, hU.mem_nhds p.property] with q hq hqU
    simp only [totalSection_of_mem _ _ hqU] at hq
    simp only [totalize_of_mem _ _ hqU, hq]

end OnFrame


private theorem localValue_overlap {κ : Type t} (A : FrameCover B κ)
    (Ω : ∀ k, LocalForms S r (A.domain k)) (hΩ : Compatible A Ω)
    (k l : κ) (q : M) (hk : q ∈ A.domain k) (hl : q ∈ A.domain l)
    (X : Field S) (s : Section B) :
    evaluateLocal (A.frame k) (Ω k) (fun x => s.val x.val) ⟨q, hk⟩ (X.val q) =
      evaluateLocal (A.frame l) (Ω l) (fun x => s.val x.val) ⟨q, hl⟩ (X.val q) := by
  classical
  let W := A.domain k ∩ A.domain l
  have hW : IsOpen W := (A.isOpen_domain k).inter (A.isOpen_domain l)
  let p : W := ⟨q, hk, hl⟩
  let b := restrictFrame (hU := hW) (A.frame k) inter_subset_left
  let c := restrictFrame (hU := hW) (A.frame l) inter_subset_right
  let T := localTransition b c p
  let Ti := localTransition c b p
  let dT := localTransitionDerivative b c p (X.val q)
  let z := coeff (A.frame l) s ⟨q, hl⟩
  let dz := deriv (A.frame l) s ⟨q, hl⟩ (X.val q)
  let Γ := matrix (Ω k) ⟨q, hk⟩ (X.val q)
  let Γ' := matrix (Ω l) ⟨q, hl⟩ (X.val q)
  have hT : T * Ti = 1 := (P202.Geometry.ConnectionForms.local_transition_inverse B b c p).1
  have hgauge : Γ' = Ti * Γ * T + Ti * dT := hΩ k l p (X.val q)
  have hcoeff : coeff (A.frame k) s ⟨q, hk⟩ = T *ᵥ z := by
    funext i
    exact P202.Geometry.ConnectionForms.local_coefficient_change B b c p (s.val q) i
  obtain ⟨f, hf⟩ := coeff_representatives (A.frame l) s ⟨q, hl⟩
  choose g hg using fun i j => smooth_germ_representative (S := S)
    ((P202.Geometry.ConnectionForms.localTransition_smooth B b c i j p).totalize hW)
  have hgc (i j : Fin r) : (g i j).val q = T i j := by
    simpa only [totalize_of_mem _ _ p.property] using (hg i j).eq_of_nhds
  have hfc (j : Fin r) : (f j).val q = z j := by
    simpa only [totalize_of_mem _ _ hl] using (hf j).eq_of_nhds
  have hderiv : deriv (A.frame k) s ⟨q, hk⟩ (X.val q) = dT *ᵥ z + T *ᵥ dz := by
    funext i
    let F : GlobalSmooth S := ∑ j, g i j * f j
    have hF : F.val =ᶠ[𝓝 q] totalize (fun x => coeff (A.frame k) s x i) := by
      filter_upwards [hW.mem_nhds p.property, eventually_all.mpr (hg i), eventually_all.mpr hf]
        with y hy hgy hfy
      change (∑ j, g i j * f j).val y = _
      rw [globalSum_apply]
      have hyk : y ∈ A.domain k := hy.1
      have hyl : y ∈ A.domain l := hy.2
      rw [totalize_of_mem _ _ hyk]
      change _ = (b.basis ⟨y, hy⟩).equivFun (s.val y) i
      rw [P202.Geometry.ConnectionForms.local_coefficient_change B b c ⟨y, hy⟩ (s.val y) i]
      apply Finset.sum_congr rfl
      intro j _
      change (g i j).val y * (f j).val y = _
      rw [hgy j, hfy j, totalize_of_mem _ _ hy, totalize_of_mem _ _ hyl]
      rfl
    change scalarDerivative S _ q (X.val q) = _
    rw [derivative_of_rep _ F q hF X]
    simp only [F, map_sum, globalSum_apply, act_mul, hgc, hfc,
      Pi.add_apply, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [show dT i j = (act S X (g i j)).val q from derivative_of_rep _ (g i j) q (hg i j) X,
      show dz j = (act S X (f j)).val q from derivative_of_rep _ (f j) q (hf j) X]
  simp only [localValue_column, hcoeff, hderiv]
  apply (b.basis p).equivFun.injective
  change (b.basis p).equivFun ((b.basis p).equivFun.symm _) =
    (b.basis p).equivFun ((c.basis p).equivFun.symm (dz + Γ' *ᵥ z))
  rw [LinearEquiv.apply_symm_apply]
  have he : (b.basis p).equivFun ((c.basis p).equivFun.symm (dz + Γ' *ᵥ z)) =
      T *ᵥ (dz + Γ' *ᵥ z) := by
    funext i
    simpa only [Matrix.mulVec, dotProduct, LinearEquiv.apply_symm_apply] using
      P202.Geometry.ConnectionForms.local_coefficient_change B b c p
        ((c.basis p).equivFun.symm (dz + Γ' *ᵥ z)) i
  have hprod : T * Γ' = Γ * T + dT := by
    rw [hgauge, Matrix.mul_add, ← Matrix.mul_assoc T Ti dT,
      ← Matrix.mul_assoc T (Ti * Γ) _, ← Matrix.mul_assoc T Ti Γ, hT, Matrix.one_mul, Matrix.one_mul]
  rw [he, Matrix.mulVec_add, Matrix.mulVec_mulVec z T Γ', hprod, Matrix.add_mulVec,
    Matrix.mulVec_mulVec z Γ T]
  change dT *ᵥ z + T *ᵥ dz + (Γ * T) *ᵥ z = _
  ac_rfl


section Laws
variable {U : Set M} {hU : IsOpen U} (b : LocalFrame B U hU) (Ω : LocalForms S r U)
  (p : U)

/-- At a point the local formula is linear in the tangent direction. -/
private def directionMap (s : Section B) : TangentSpace S p.val →ₗ[ℝ] E p.val :=
  (b.basis p).equivFun.symm.toLinearMap.comp (LinearMap.pi fun i =>
    scalarDerivative S (totalize (fun q : U => coeff b s q i)) p.val +
      ∑ j, coeff b s p j • Ω.form p i j)

private theorem directionMap_apply (s : Section B) (v : TangentSpace S p.val) :
    directionMap b Ω p s v = evaluateLocal b Ω (fun q => s.val q.val) p v := by
  apply (b.basis p).equivFun.injective
  funext i
  simp only [directionMap, evaluateLocal, localValue, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.pi_apply, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, coeff, coefficients, mul_comm]

private theorem deriv_add (X : Field S) (s t : Section B) :
    deriv b (s + t) p (X.val p.val) = deriv b s p (X.val p.val) + deriv b t p (X.val p.val) := by
  obtain ⟨f, hf⟩ := coeff_representatives b s p
  obtain ⟨g, hg⟩ := coeff_representatives b t p
  funext i
  have ha : (f i + g i).val =ᶠ[𝓝 p.val] totalize (fun q => coeff b (s + t) q i) := by
    filter_upwards [hf i, hg i, hU.mem_nhds p.property] with q hq hq' hqU
    change (f i).val q + (g i).val q = _
    simp only [hq, hq', totalize_of_mem _ _ hqU, coeff, section_add_apply, map_add, Pi.add_apply]
  change scalarDerivative S _ p.val (X.val p.val) = _ + _
  rw [derivative_of_rep _ _ _ ha X, map_add]
  exact congrArg₂ (· + ·) (derivative_of_rep _ _ _ (hf i) X).symm
    (derivative_of_rep _ _ _ (hg i) X).symm

private theorem deriv_mul (X : Field S) (g : GlobalSmooth S) (s : Section B) :
    deriv b (mulSection g s) p (X.val p.val) =
      (act S X g).val p.val • coeff b s p + g.val p.val • deriv b s p (X.val p.val) := by
  obtain ⟨f, hf⟩ := coeff_representatives b s p
  funext i
  have ha : (g * f i).val =ᶠ[𝓝 p.val] totalize (fun q => coeff b (mulSection g s) q i) := by
    filter_upwards [hf i, hU.mem_nhds p.property] with q hq hqU
    change g.val q * (f i).val q = _
    simp only [hq, totalize_of_mem _ _ hqU, coeff, mulSection_apply, map_smul, Pi.smul_apply,
      smul_eq_mul]
  change scalarDerivative S _ p.val (X.val p.val) = _ * _ + _ * _
  rw [derivative_of_rep _ _ _ ha X, act_mul, deriv, derivative_of_rep _ _ _ (hf i) X]
  rw [(hf i).eq_of_nhds, totalize_of_mem _ _ p.property]

private theorem deriv_smul (X : Field S) (c : ℝ) (s : Section B) :
    deriv b (c • s) p (X.val p.val) = c • deriv b s p (X.val p.val) := by
  obtain ⟨f, hf⟩ := coeff_representatives b s p
  funext i
  have ha : (c • f i).val =ᶠ[𝓝 p.val] totalize (fun q => coeff b (c • s) q i) := by
    filter_upwards [hf i, hU.mem_nhds p.property] with q hq hqU
    change c * (f i).val q = _
    simp only [hq, totalize_of_mem _ _ hqU, coeff, section_smul_apply, map_smul, Pi.smul_apply,
      smul_eq_mul]
  change scalarDerivative S _ p.val (X.val p.val) = c * scalarDerivative S _ p.val (X.val p.val)
  rw [derivative_of_rep _ _ _ ha X, Derivation.map_smul, derivative_of_rep _ _ _ (hf i) X]
  rfl

end Laws

private theorem connection_ext {C D : Connection B} (h : C.cov = D.cov) : C = D := by
  cases C
  cases D
  cases h
  rfl

theorem glue : glueType.{u,v,w,t} := by
  intro n r a M _ S ι E _ _ _ B κ A Ω hΩ
  classical
  let j (p : M) := (A.covers p).choose
  have hj (p : M) : p ∈ A.domain (j p) := (A.covers p).choose_spec
  let d (X : Field S) (s : Section B) (p : M) : E p :=
    evaluateLocal (A.frame (j p)) (Ω (j p)) (fun q => s.val q.val) ⟨p, hj p⟩ (X.val p)
  have hd (X : Field S) (s : Section B) (k : κ) (p : A.domain k) :
      d X s p.val = evaluateLocal (A.frame k) (Ω k) (fun q => s.val q.val) p (X.val p.val) :=
    localValue_overlap A Ω hΩ (j p.val) k p.val (hj p.val) p.property X s
  have hsmooth (X : Field S) (s : Section B) : SmoothManifolds.SectionExtensionData.SmoothSection B (d X s) := by
    intro p
    apply section_smoothAt_congr B
      (localValue_smooth (A.frame (j p)) (Ω (j p)) X s ⟨p, hj p⟩)
    filter_upwards [(A.isOpen_domain (j p)).mem_nhds (hj p)] with q hq
    rw [totalSection_of_mem _ q hq, hd X s (j p) ⟨q, hq⟩]
  have hdir (X : Field S) (s : Section B) (p : M) :
      d X s p = directionMap (A.frame (j p)) (Ω (j p)) ⟨p, hj p⟩ s (X.val p) :=
    (directionMap_apply _ _ _ _ _).symm
  let C : Connection B := {
    cov := {
      toFun := fun X => {
        toFun := fun s => ⟨d X s, hsmooth X s⟩
        map_add' := by
          intro s t
          apply section_ext
          intro p
          change d X (s + t) p = d X s p + d X t p
          simp only [d, localValue_column]
          rw [deriv_add _ _ X s t]
          simp only [coeff, section_add_apply, map_add, Matrix.mulVec_add]
          abel
        map_smul' := by
          intro c s
          apply section_ext
          intro p
          change d X (c • s) p = c • d X s p
          simp only [d, localValue_column]
          rw [deriv_smul _ _ X c s]
          simp only [coeff, section_smul_apply, map_smul, Matrix.mulVec_smul, ← smul_add] }
      map_add' := by
        intro X Y
        apply LinearMap.ext
        intro s
        apply section_ext
        intro p
        change d (X + Y) s p = d X s p + d Y s p
        simp only [hdir, section_add_apply, map_add]
      map_smul' := by
        intro c X
        apply LinearMap.ext
        intro s
        apply section_ext
        intro p
        change d (c • X) s p = c • d X s p
        simp only [hdir, section_smul_apply, map_smul] }
    linear_field := by
      intro f X s
      apply section_ext
      intro p
      change d (mulSection f X) s p = f.val p • d X s p
      simp only [hdir, mulSection_apply, map_smul]
    leibniz := by
      intro X f s
      apply section_ext
      intro p
      change d X (mulSection f s) p = (act S X f).val p • s.val p + f.val p • d X s p
      simp only [d, localValue_column]
      rw [deriv_mul _ _ X f s]
      simp only [coeff, mulSection_apply, map_smul, Matrix.mulVec_smul, add_assoc, ← smul_add,
        map_add, LinearEquiv.symm_apply_apply] }
  refine ⟨C, ?_, ?_⟩
  · intro k s p v
    obtain ⟨t, ht⟩ := P202.Geometry.ConnectionForms.exists_section_representative B
      (A.domain k) (A.isOpen_domain k) (totalSection s.val)
      (totalSection_smooth B (A.isOpen_domain k) _ s.property) p.val p.property
    obtain ⟨X, hX⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective (tangentBundle S) p.val v
    have he : ∀ᶠ q in 𝓝 p.val, totalSection s.val q =
        totalSection (fun z : A.domain k => t.val z.val) q := by
      filter_upwards [ht, (A.isOpen_domain k).mem_nhds p.property] with q hq hqk
      simpa only [totalSection_of_mem _ q hqk] using hq.symm
    have hpd := P202.Geometry.ConnectionForms.pointDerivative_congr B C t.val
      (totalSection s.val) p.val ⟨t, Eventually.of_forall (fun _ => rfl)⟩ ht
    have hglob : pointDerivative C t.val p.val v = d X t p.val := by
      exact (congrArg (pointDerivative C t.val p.val) hX.symm).trans
        (P202.Geometry.ConnectionForms.pointDerivative_global B C t p.val X)
    have hloc : d X t p.val =
        evaluateLocal (A.frame k) (Ω k) (fun q => t.val q.val) p v :=
      (hd X t k p).trans (congrArg _ hX)
    exact (congrArg (fun L : TangentSpace S p.val →ₗ[ℝ] E p.val => L v) hpd.symm).trans
      (hglob.trans (hloc.trans (localValue_congr (A.frame k) (Ω k) _ _ p s.property he _).symm))
  · intro C' hC'
    have h : C'.cov = C.cov := by
      apply LinearMap.ext
      intro X
      apply LinearMap.ext
      intro s
      apply section_ext
      intro p
      exact (represents_globals (hC' (j p)) X s ⟨p, hj p⟩).trans (hd X s (j p) ⟨p, hj p⟩).symm
    exact connection_ext h

theorem mathlibFrames : mathlibFramesType := by
  intro F₀ M _ _ _ _ _ _ _ _ n a S hS
  obtain ⟨L, F, _, D, hL, hF, _, _, _, _, hcov, _, _⟩ :=
    GeoEleven.GenomeAffine.connectionComparison a S hS
  refine ⟨L, F, D, hL, hF, hcov, ?_, ?_⟩
  · intro C U hU b
    obtain ⟨Ω, hΩ, hr⟩ := connectionForms (D C) b
    refine ⟨Ω, hΩ, hr, ?_⟩
    intro X Y p
    rw [← hF (C.cov X Y) p.val, hcov, represents_globals hr]
    simp only [hF]

  · intro κ A Ω hΩ
    obtain ⟨C, hC, hu⟩ := glue A Ω hΩ
    refine ⟨D.symm C, ?_, ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hC
    · intro C' hC'
      apply D.injective
      rw [Equiv.apply_symm_apply]
      exact hu (D C') hC'


end
end GeoEleven.AffineFrames
