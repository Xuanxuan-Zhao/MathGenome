import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseConversion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BolkerSignature
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerCrossGeometry

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff Real
namespace JointExpansions.AN19.Bolker.PrincipalDensity.CrossGeometry
open Conversion
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
variable {l n r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
  {F : Family Y X r} {C : Set (Rel l n)} {z : E n × E n}
open FioLimits
open AN15
/-- Coordinate description of the differential of the mixed projection
augmented by the phase critical equations. -/
lemma mixed_det {i k N : ℕ} (φ : Space i k N → ℝ) (q : Space i k N)
    (L : Space i k N →ₗ[ℝ] Space i k N)
    (h₁ : ∀ v, (L v).1.1 = v.1.1)
    (h₂ : ∀ v j, (L v).1.2 j = fderiv ℝ (partialsJ φ (.inl j)) q v)
    (h₃ : ∀ v j, (L v).2 j = fderiv ℝ (partialsJ φ (.inr j)) q v) :
    LinearMap.det L = (jac φ q).det := by
  let b (d : ℕ) := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let a := (((b i).prod (b k)).prod (b N)).reindex
    (Equiv.sumAssoc (Fin i) (Fin k) (Fin N))
  have ev (d : ℕ) (x : E d) (j : Fin d) : (b d).repr x j = x j := rfl
  have bv (d : ℕ) (j : Fin d) : b d j = EuclideanSpace.single j 1 :=
    by simp [b]
  have eq : LinearMap.toMatrix a a L = jac φ q := by
    ext u v
    rw [LinearMap.toMatrix_apply]
    rcases u with u | (u | u) <;> rcases v with v | (v | v) <;>
      simp [a,Module.Basis.reindex_apply,
        ev,bv,h₁,h₂,h₃,jac,axis,Matrix.one_apply,Matrix.fromBlocks]
  rw [← LinearMap.det_toMatrix a,eq]

/-- Extend the relation coordinates by the phase equations. In the resulting
coordinates the mixed differential is triangular, with unrestricted shear B. -/
lemma adapted_volume {P : Piece l n} (hp : Piece.Valid F P z C)
    {t} (ht : t ∈ P.U) {N : ℕ}
    (φ : Space P.A.i P.A.k N → ℝ) (q : Space P.A.i P.A.k N)
    (hreg : (jac φ q).det ≠ 0)
    (L : Space P.A.i P.A.k N ≃L[ℝ] Space P.A.i P.A.k N)
    (hdet : LinearMap.det L.toLinearEquiv.toLinearMap = (jac φ q).det)
    (e : Param l n × E N →L[ℝ] Space P.A.i P.A.k N)
    (B : E N →L[ℝ] (E P.A.i × E P.A.k))
    (he : ∀ p v, L (e (p,v)) =
      (fderiv ℝ (project P.A ∘ P.g) (z,t) p + B v,v)) :
    Measure.map e volume =
      ENNReal.ofReal (P.D t * density φ q)⁻¹ • volume := by
  let G := fderiv ℝ (project P.A ∘ P.g) (z,t)
  let Z := E P.A.i × E P.A.k
  have hz : Measure.IsAddHaarMeasure (volume : Measure Z) := by
    unfold Z
    rw [Measure.volume_eq_prod]
    infer_instance
  have hz2 : Measure.IsAddHaarMeasure (volume : Measure (Z × E N)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hg : MeasurePreserving G volume (ENNReal.ofReal (P.D t)⁻¹ • volume) :=
    ⟨G.continuous.measurable,hp.jacobian t ht⟩
  have hs : MeasurePreserving (fun p : E N × Z => (p.1,p.2 + B p.1))
      volume volume := by
    exact (MeasurePreserving.id volume).skew_product (g := fun v x => x + B v)
      (by unfold Function.uncurry; fun_prop)
      (ae_of_all _ fun v => (measurePreserving_add_right volume (B v)).map_eq)
  have shear : MeasurePreserving (fun p : Z × E N => (p.1 + B p.2,p.2))
      volume volume :=
    Measure.measurePreserving_swap.comp (hs.comp Measure.measurePreserving_swap)
  have hcomp : Measure.map (L ∘ e) volume =
      ENNReal.ofReal (P.D t)⁻¹ • volume := by
    have hf : (L ∘ e) = (fun p : Z × E N => (p.1 + B p.2,p.2)) ∘ Prod.map G id :=
      funext fun p => he p.1 p.2
    rw [hf,← Measure.map_map shear.measurable (hg.prod (MeasurePreserving.id volume)).measurable,
      Measure.volume_eq_prod (Param l n) (E N),
      (hg.prod (MeasurePreserving.id volume)).map_eq, Measure.prod_smul_left,
      ← Measure.volume_eq_prod,
      Measure.map_smul _ shear.measurable.aemeasurable,shear.map_eq]
  have hL : Measure.map L volume = ENNReal.ofReal (density φ q) • volume := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdet]; exact hreg :
      LinearMap.det L.toLinearEquiv.toLinearMap ≠ 0)
    rw [hdet,abs_inv] at h
    exact h
  apply (show MeasurableEmbedding L from L.toHomeomorph.measurableEmbedding).map_injective
  rw [Measure.map_map L.continuous.measurable e.continuous.measurable,hcomp,
    Measure.map_smul _ L.continuous.measurable.aemeasurable,hL,smul_smul]
  have hd : 0 < density φ q := inv_pos.mpr (abs_pos.mpr hreg)
  rw [← ENNReal.ofReal_mul (by have := hp.positive t ht; positivity),
    mul_inv, mul_assoc, inv_mul_cancel₀ hd.ne', mul_one]


/-- Use (-ξ,γ) as the first transverse variables and (z-x,η-θ)
as the second. The remaining pure second derivatives are arbitrary. -/
lemma adapted_hessian {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ) :
    Real.sqrt |(Matrix.fromBlocks (0 : Matrix ι ι ℝ) 1 1 H).det| = 1 := by
  let S := Matrix.fromBlocks (0 : Matrix ι ι ℝ) 1 1 (0 : Matrix ι ι ℝ)
  let M := Matrix.fromBlocks (0 : Matrix ι ι ℝ) 1 1 H
  have ss : S * S = 1 := by simp [S,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]
  have ms : M * S = Matrix.fromBlocks 1 0 H 1 := by
    simp [M,S,Matrix.fromBlocks_multiply]
  have hm : M = (M * S) * S := by rw [mul_assoc,ss,mul_one]
  have hd : M.det = S.det := by
    calc
      _ = ((M * S) * S).det := congrArg Matrix.det hm
      _ = _ := by rw [Matrix.det_mul,ms,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul,one_mul]
  have sq : S.det ^ 2 = 1 := by rw [sq,← Matrix.det_mul,ss,Matrix.det_one]
  change Real.sqrt |M.det| = 1
  rw [hd,← Real.sqrt_sq_eq_abs,sq,Real.sqrt_one,Real.sqrt_one]


section Coordinates
variable {i k N : ℕ}

/-- Mixed projection augmented by the critical equations. -/
def augmented (φ : Space i k N → ℝ) (q : Space i k N) : Space i k N :=
  ((q.1.1, WithLp.toLp 2 fun j => partialsJ φ (.inl j) q),
    WithLp.toLp 2 fun j => partialsJ φ (.inr j) q)

lemma augmented_smooth {φ : Space i k N → ℝ} {q}
    (h : ContDiffAt ℝ ∞ φ q) : ContDiffAt ℝ ∞ (augmented φ) q := by
  have hd := h.fderiv_right (m := ∞) (by simp)
  have hc (j : Idx k N) : ContDiffAt ℝ ∞ (partialsJ φ j) q :=
    hd.clm_apply contDiffAt_const
  exact (contDiffAt_fst.fst.prodMk (contDiffAt_euclidean.mpr fun j => hc (.inl j))).prodMk
    (contDiffAt_euclidean.mpr fun j => hc (.inr j))

lemma augmented_det {φ : Space i k N → ℝ} {q}
    (h : ContDiffAt ℝ ∞ φ q) :
    LinearMap.det (fderiv ℝ (augmented φ) q).toLinearMap = (jac φ q).det := by
  have d := ((augmented_smooth h).differentiableAt (by simp)).hasFDerivAt
  apply mixed_det
  · intro v
    have da := (hasFDerivAt_id (𝕜 := ℝ) q).fst.fst
    exact DFunLike.congr_fun (d.fst.fst.unique da) v
  · intro v j
    have dj := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp q d.fst.snd
    exact (DFunLike.congr_fun dj.fderiv v).symm
  · intro v j
    have dj := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp q d.snd
    exact (DFunLike.congr_fun dj.fderiv v).symm

lemma augmented_inverse {φ : Space i k N → ℝ} {q}
    (h : ContDiffAt ℝ ∞ φ q) (hr : (jac φ q).det ≠ 0) :
    ∃ (L : Space i k N ≃L[ℝ] Space i k N) (b : Space i k N → Space i k N),
      HasFDerivAt (augmented φ) L.toContinuousLinearMap q ∧
      LinearMap.det L.toLinearEquiv.toLinearMap = (jac φ q).det ∧
      ContDiffAt ℝ ∞ b (augmented φ q) ∧
      (∀ᶠ x in 𝓝 q, b (augmented φ x) = x) ∧
      ∀ᶠ y in 𝓝 (augmented φ q), augmented φ (b y) = y := by
  have hd := augmented_det h
  have hu := isUnit_iff_ne_zero.mpr (hd.symm ▸ hr :
    LinearMap.det (fderiv ℝ (augmented φ) q).toLinearMap ≠ 0)
  let L := (LinearMap.equivOfIsUnitDet hu).toContinuousLinearEquiv
  have he : L.toContinuousLinearMap = fderiv ℝ (augmented φ) q :=
    ContinuousLinearMap.ext fun v => LinearMap.equivOfIsUnitDet_apply hu v
  have hs := augmented_smooth h
  have d : HasFDerivAt (augmented φ) L.toContinuousLinearMap q :=
    he.symm ▸ (hs.differentiableAt (by simp)).hasFDerivAt
  let b := hs.toOpenPartialHomeomorph _ d (by simp)
  have hq : q ∈ b.source := hs.mem_toOpenPartialHomeomorph_source d _
  refine ⟨L,b.symm,d,?_,?_,b.open_source.eventually_mem hq |>.mono fun _ hx => b.left_inv hx,
    b.open_target.eventually_mem (b.map_source hq) |>.mono fun _ hy => b.right_inv hy⟩
  · rw [← hd,d.fderiv]; rfl
  · have di : HasFDerivAt b L.toContinuousLinearMap (b.symm (b q)) := by
      rw [b.left_inv hq]; exact d
    have si : ContDiffAt ℝ ∞ b (b.symm (b q)) := by rw [b.left_inv hq]; exact hs
    exact b.contDiffAt_symm (b.map_source hq) di si

end Coordinates

section Sheet
variable {N : ℕ}

lemma dual_coord {d : ℕ} (f : E d →L[ℝ] ℝ) (j : Fin d) :
    (InnerProductSpace.toDual ℝ (E d)).symm f j = f (EuclideanSpace.single j 1) := by
  rw [← InnerProductSpace.toDual_symm_apply,EuclideanSpace.inner_single_right]
  simp

lemma project_smooth (A : SplitBase l n) : ContDiff ℝ ∞ (project A) := by
  refine ContDiff.prodMk (f := fun c : Rel l n => (A.B.symm (c.1.1,c.2.1)).1)
    (by fun_prop) (contDiff_euclidean.mpr fun j => ?_)
  simp only [dual_coord,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coprod_apply,
    neg_apply]
  fun_prop

def move (A : SplitBase l n) (N : ℕ) :
    Space A.i A.k N ≃L[ℝ] Space l n N :=
  A.B.prodCongr (ContinuousLinearEquiv.refl ℝ (E N))

lemma move_smooth (A : SplitBase l n) (P : Patch Y X N) {q} (hq : q ∈ P.Ω) :
    ContDiffAt ℝ ∞ (P.φ ∘ move A N) ((move A N).symm q) := by
  apply ContDiffAt.comp _ _ (move A N).contDiff.contDiffAt
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact P.rep.2.1.1.2.1.contDiffAt (P.rep.2.1.1.1.1.mem_nhds hq)

lemma augmented_move (A : SplitBase l n) (P : Patch Y X N) {q}
    (hq : q ∈ criticalSet P.Ω P.φ) :
    augmented (P.φ ∘ move A N) ((move A N).symm q) = (project A (lift P q),0) := by
  have d := ((P.rep.2.1.1.2.1.contDiffAt
    (P.rep.2.1.1.1.1.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt
  have de : fderiv ℝ (P.φ ∘ move A N) ((move A N).symm q) =
      (fderiv ℝ P.φ q).comp (move A N).toContinuousLinearMap := by
    have dd := (move A N).hasFDerivAt (x := (move A N).symm q)
    exact ((show HasFDerivAt P.φ (fderiv ℝ P.φ q) (move A N ((move A N).symm q))
      by rw [ContinuousLinearEquiv.apply_symm_apply]; exact d).comp _ dd).fderiv
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · have dy := d.comp q.1.1
      (((hasFDerivAt_id (𝕜 := ℝ) q.1.1).prodMk (hasFDerivAt_const q.1.2 q.1.1)).prodMk
        (hasFDerivAt_const q.2 q.1.1))
    have dx := d.comp q.1.2
      (((hasFDerivAt_const (𝕜 := ℝ) q.1.1 q.1.2).prodMk (hasFDerivAt_id q.1.2)).prodMk
        (hasFDerivAt_const q.2 q.1.2))
    have ly (y) : (lift P q).1.2 y = fderiv ℝ P.φ q ((y,0),0) :=
      DFunLike.congr_fun dy.fderiv y
    have lx (x) : (lift P q).2.2 x = -fderiv ℝ P.φ q ((0,x),0) :=
      congrArg Neg.neg (DFunLike.congr_fun dx.fderiv x)
    ext j
    simp only [augmented,partialsJ,axis,de,project,dual_coord,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coprod_apply,neg_apply,ly,lx,neg_neg,← map_add]
    simp [move]
  · ext j
    simp only [augmented,partialsJ,axis,de,ContinuousLinearMap.comp_apply]
    simpa [move,phasePartial] using hq.2 j

end Sheet

/-- A local section of a projection on an embedded patch of equal dimension
also inverts it on the patch near the reference point. -/
lemma section_unique {D H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] {S : Set H} {f : D → H} {p : D} {d : ℕ}
    {T : Submodule ℝ H} (hd : Module.finrank ℝ D = d)
    (hp : EmbeddedPatchAt S (f p) d T)
    (hf : ContDiffAt ℝ ∞ f p) (hs : ∀ᶠ x in 𝓝 p, f x ∈ S)
    {m : H → D} (hm : ContDiffAt ℝ ∞ m (f p))
    (hi : ∀ᶠ x in 𝓝 p, m (f x) = x) :
    ∀ᶠ y in 𝓝 (f p), y ∈ S → f (m y) = y := by
  obtain ⟨U,V,a,b,hu,hv,hp',hmem,ha,hb,he,hl,_⟩ := hp
  have inv (y) (hy : y ∈ V) (hy' : y ∈ S) : b y ∈ U ∧ a (b y) = y := by
    obtain ⟨x,hx,rfl⟩ := (show y ∈ a '' U by rw [he]; exact ⟨hy,hy'⟩)
    rw [hl hx]
    exact ⟨hx,rfl⟩
  have h0 := inv _ hp' hmem
  have hb' := hb.contDiffAt (hv.mem_nhds hp')
  have hbf := hb'.comp p hf
  have hma := hm
  rw [← h0.2] at hma
  have ma := hma.comp (b (f p)) (ha.contDiffAt (hu.mem_nhds h0.1))
  have eq : (m ∘ a) ∘ (b ∘ f) =ᶠ[𝓝 p] id := by
    filter_upwards [hf.continuousAt.eventually (hv.eventually_mem hp'),hs,hi] with x hx hxs heq
    simpa only [Function.comp_apply,id_eq,(inv _ hx hxs).2] using heq
  have da := (ma.differentiableAt (by simp)).hasFDerivAt
  have db := (hbf.differentiableAt (by simp)).hasFDerivAt
  have de := (da.comp p db).fderiv
  rw [eq.fderiv_eq,fderiv_id] at de
  have inj : Function.Injective (fderiv ℝ (b ∘ f) p).toLinearMap := by
    intro u v heq
    change fderiv ℝ (b ∘ f) p u = fderiv ℝ (b ∘ f) p v at heq
    have hh := congrArg (fderiv ℝ (m ∘ a) (b (f p))) heq
    exact (DFunLike.congr_fun de u).trans (hh.trans (DFunLike.congr_fun de v).symm)
  have dim : Module.finrank ℝ D = Module.finrank ℝ (E d) := by simp [E,hd]
  let L := (LinearEquiv.ofBijective _ ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩).toContinuousLinearEquiv
  have dl : HasFDerivAt (b ∘ f) L.toContinuousLinearMap p := db
  let e := hbf.toOpenPartialHomeomorph _ dl (by simp)
  have ep : p ∈ e.source := hbf.mem_toOpenPartialHomeomorph_source dl _
  have et : Tendsto e.symm (𝓝 (b (f p))) (𝓝 p) := by
    change Tendsto e.symm (𝓝 (e p)) (𝓝 p)
    simpa only [e.left_inv ep] using (e.symm.continuousAt (e.map_source ep)).tendsto
  filter_upwards [hv.eventually_mem hp',hb'.continuousAt.eventually
    (e.open_target.eventually_mem (e.map_source ep)),(et.comp hb'.continuousAt.tendsto).eventually hi,
    (et.comp hb'.continuousAt.tendsto).eventually hs,
    (et.comp hb'.continuousAt.tendsto).eventually
      (hf.continuousAt.eventually (hv.eventually_mem hp'))] with y hy hby hi' hs' hv' hys
  have h1 : f (e.symm (b y)) = y := by
    have heq : b (f (e.symm (b y))) = b y := e.right_inv hby
    exact (inv _ hv' hs').2.symm.trans ((congrArg a heq).trans (inv _ hy hys).2)
  change m (f (e.symm (b y))) = e.symm (b y) at hi'
  rw [h1] at hi'
  rw [hi',h1]

variable {N : ℕ}
lemma lift_smooth (P : Patch Y X N) {p} (hp : p ∈ P.Ω) :
    ContDiffAt ℝ ∞ (lift P) p := by
  have sm := P.rep.2.1.1.2.1.contDiffAt (P.rep.2.1.1.1.1.mem_nhds hp)
  unfold lift
  refine (contDiffAt_fst.fst.prodMk ?_).prodMk (contDiffAt_fst.snd.prodMk (ContDiffAt.neg ?_))
  · apply ContDiffAt.fderiv (n := ∞) _ contDiffAt_fst.fst (by simp)
    exact sm.comp (p,p.1.1) ((contDiffAt_snd.prodMk contDiffAt_fst.fst.snd).prodMk
      contDiffAt_fst.snd)
  · apply ContDiffAt.fderiv (n := ∞) _ contDiffAt_fst.snd (by simp)
    exact sm.comp (p,p.1.2) ((contDiffAt_fst.fst.fst.prodMk contDiffAt_snd).prodMk
      contDiffAt_fst.snd)

lemma augmented_zero (A : SplitBase l n) (P : Patch Y X N)
    {u : Space A.i A.k N} (hu : move A N u ∈ P.Ω)
    (hz : (augmented (P.φ ∘ move A N) u).2 = 0) :
    move A N u ∈ criticalSet P.Ω P.φ := by
  have d := ((P.rep.2.1.1.2.1.contDiffAt
    (P.rep.2.1.1.1.1.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have de := (d.comp u (move A N).hasFDerivAt).fderiv
  refine ⟨hu,fun j => ?_⟩
  have hj := congrArg (fun v : E N => v j) hz
  change fderiv ℝ (P.φ ∘ move A N) u (0,EuclideanSpace.single j 1) = 0 at hj
  rw [de,ContinuousLinearMap.comp_apply] at hj
  simpa [move,phasePartial] using hj

lemma section_lift {m : ℝ} (h : Hyp F C m) (A : SplitBase l n)
    {j : Fin r} {c : Rel l n} {q} (hq : q ∈ branches F c j)
    (b : Space A.i A.k (F.N j) → Space A.i A.k (F.N j))
    (hb : ContDiffAt ℝ ∞ b (project A c,0))
    (h0 : b (project A c,0) = (move A (F.N j)).symm q)
    (hr : ∀ᶠ y in 𝓝 (project A c,0),
      augmented ((F.P j).φ ∘ move A (F.N j)) (b y) = y) :
    ∀ᶠ y in 𝓝 c, y ∈ C →
      lift (F.P j) (move A (F.N j) (b (project A y,0))) = y := by
  let P := F.P j
  let D := move A (F.N j)
  let p := project A c
  let u := fun x : E A.i × E A.k => D (b (x,0))
  have hu : ContDiffAt ℝ ∞ u p :=
    D.contDiff.contDiffAt.comp _ (hb.comp p (contDiffAt_id.prodMk contDiffAt_const))
  have uq : u p = q := by simp only [u,p,h0,D,ContinuousLinearEquiv.apply_symm_apply]
  have tu : Tendsto u (𝓝 p) (𝓝 q) := uq ▸ hu.continuousAt.tendsto
  have near : ∀ᶠ x in 𝓝 p, u x ∈ criticalSet P.Ω P.φ ∧ project A (lift P (u x)) = x := by
    have ht : ContinuousAt (fun x : E A.i × E A.k => (x,(0 : E (F.N j)))) p :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [tu.eventually (P.rep.2.1.1.1.1.eventually_mem hq.1.1.1),
      ht.eventually hr] with x hx he
    have hc : u x ∈ criticalSet P.Ω P.φ := augmented_zero A P hx (congrArg Prod.snd he)
    have eq := augmented_move A P hc
    change augmented (P.φ ∘ D) (D.symm (D (b (x,0)))) = _ at eq
    rw [ContinuousLinearEquiv.symm_apply_apply] at eq
    exact ⟨hc,congrArg Prod.fst (eq.symm.trans he)⟩
  have tg : Tendsto u (𝓝 p) (𝓝[criticalSet P.Ω P.φ] q) :=
    tendsto_nhdsWithin_iff.mpr ⟨tu,near.mono fun _ hx => hx.1⟩
  have he : (lift P ∘ u) p = c := by rw [Function.comp_apply,uq]; exact hq.2
  obtain ⟨T,hT⟩ := h.embedded c (Set.mem_iUnion.mpr ⟨j,q,hq.1,hq.2⟩)
  have dim : A.i + A.k = l + n := by
    simpa [Module.finrank_prod,E] using A.B.toLinearEquiv.finrank_eq
  have hf : ContDiffAt ℝ ∞ (lift P ∘ u) p := by
    apply ContDiffAt.comp _ _ hu
    rw [uq]
    exact lift_smooth P hq.1.1.1
  have hh := section_unique (f := lift P ∘ u) (p := p) (T := T)
    (d := l+n) (by simp [Module.finrank_prod,E,dim])
    (S := C) (by rw [he]; exact hT) hf (tg.eventually (h.germs j q hq.1))
    (project_smooth A).contDiffAt (near.mono fun _ hx => hx.2)
  rw [he] at hh
  exact hh


/-- An actual extension of a supported critical branch by its phase equations.
The ambient differential is taken in the measure preserving split frame. -/
theorem sheet_extension {m : ℝ} (h : Hyp F C m) {P : Piece l n}
    (hp : Piece.Valid F P z C) {t} (ht : t ∈ P.U) {j : Fin r} {q}
    (hq : q ∈ branches F (P.point z t) j) :
    let D := move P.A (F.N j)
    let φ := (F.P j).φ ∘ D
    ∃ e : Param l n × E (F.N j) → Space P.A.i P.A.k (F.N j),
      e ((z,t),0) = D.symm q ∧ ContDiffAt ℝ ∞ e ((z,t),0) ∧
      (∀ᶠ p in 𝓝 (z,t), lift (F.P j) (D (e (p,0))) = P.g p) ∧
      (∀ᶠ u in 𝓝 ((z,t),(0 : E (F.N j))), D (e u) ∈ (F.P j).Ω ∧
        augmented φ (e u) = (project P.A (P.g u.1),u.2)) ∧
      Measure.map (fderiv ℝ e ((z,t),0)) volume =
        ENNReal.ofReal (P.D t * density φ (D.symm q))⁻¹ • volume := by
  intro D φ
  let c := P.point z t
  let p := ((z,t),(0 : E (F.N j)))
  have hr : (jac φ (D.symm q)).det ≠ 0 := by
    obtain ⟨_,_,hb⟩ := hp.total t ht
    obtain ⟨S,a,hS,ha,_⟩ := hb j
    have hm : q ∈ (S : Set _) := by rw [hS]; exact hq
    exact (ha q hm).1
  have hq0 : augmented φ (D.symm q) = (project P.A c,0) := by
    exact (augmented_move P.A (F.P j) hq.1.1).trans
      (congrArg (fun w => (project P.A w,(0 : E (F.N j)))) hq.2)
  obtain ⟨L,b,dl,hdet,hb,hleft,hright⟩ :=
    augmented_inverse (move_smooth P.A (F.P j) hq.1.1.1) hr
  have h0 := hleft.self_of_nhds
  change augmented φ (D.symm q) = _ at hq0
  change b (augmented φ (D.symm q)) = D.symm q at h0
  change ContDiffAt ℝ ∞ b (augmented φ (D.symm q)) at hb
  change ∀ᶠ y in 𝓝 (augmented φ (D.symm q)), augmented φ (b y) = y at hright
  rw [hq0] at h0 hb hright
  let G := project P.A ∘ P.g
  let W := fun u : Param l n × E (F.N j) => (G u.1,u.2)
  let e := b ∘ W
  have hg := (hp.chart t ht).1
  have hG : ContDiffAt ℝ ∞ G (z,t) := (project_smooth P.A).contDiffAt.comp _ hg
  have hw : ContDiffAt ℝ ∞ W p :=
    (hG.comp p contDiffAt_fst).prodMk contDiffAt_snd
  have he : ContDiffAt ℝ ∞ e p := hb.comp p hw
  have hbase : e p = D.symm q := h0
  have law : augmented φ ∘ e =ᶠ[𝓝 p] W := hw.continuousAt.eventually hright
  refine ⟨e,hbase,he,?_,?_,?_⟩
  · have inv := section_lift h P.A hq b hb h0 hright
    filter_upwards [hg.continuousAt.eventually inv,(hp.chart t ht).2.2] with x hx hx'
    exact hx hx'.1
  · have hc : Tendsto (D ∘ e) (𝓝 p) (𝓝 q) := by
      have hh := (D.continuous.continuousAt.comp he.continuousAt).tendsto
      rwa [Function.comp_apply,hbase,ContinuousLinearEquiv.apply_symm_apply] at hh
    filter_upwards [law,hc.eventually ((F.P j).rep.2.1.1.1.1.eventually_mem hq.1.1.1)]
      with u hu hv
    exact ⟨hv,hu⟩
  · have da : HasFDerivAt (augmented φ) L.toContinuousLinearMap (e p) := by
      rw [hbase]; exact dl
    have de := (da.comp p (he.differentiableAt (by simp)).hasFDerivAt).fderiv
    have dw := (((hG.differentiableAt (by simp)).hasFDerivAt.comp p
      (hasFDerivAt_id p).fst).prodMk (hasFDerivAt_id (𝕜 := ℝ) p).snd).fderiv
    rw [law.fderiv_eq] at de
    apply adapted_volume hp ht φ (D.symm q) hr L hdet _ 0
    intro x v
    rw [zero_apply,add_zero]
    exact DFunLike.congr_fun (de.symm.trans dw) (x,v)


/-- Correct the off-critical extension without changing its density on the
critical slice. The coordinate change fixes that slice pointwise. -/
lemma correct_extension {s : Param l n}
    (f : Param l n × E N → Param l n)
    (hf : ContDiffAt ℝ ∞ f (s,0)) (h0 : ∀ᶠ x in 𝓝 s, f (x,0) = x) :
    ∃ b : Param l n × E N → Param l n × E N,
      ContDiffAt ℝ ∞ b (s,0) ∧
      (∀ᶠ x in 𝓝 s, b (x,0) = (x,0)) ∧
      (∀ᶠ u in 𝓝 (s,(0 : E N)), (f (b u),(b u).2) = u) ∧
      MeasurePreserving (fderiv ℝ b (s,0)) := by
  let p := (s,(0 : E N))
  let g := fun x : Param l n × E N => (f x,x.2)
  let A := fderiv ℝ f p
  let B := A.comp (ContinuousLinearMap.inr ℝ (Param l n) (E N))
  have hgp : g p = p := Prod.ext h0.self_of_nhds rfl
  have dg : HasFDerivAt g (A.prod (ContinuousLinearMap.snd ℝ _ _)) p :=
    (hf.differentiableAt (by simp)).hasFDerivAt.prodMk hasFDerivAt_snd
  have hA (x) : A (x,0) = x := by
    have eq : f ∘ (fun x => (x,(0 : E N))) =ᶠ[𝓝 s] id := h0
    have d := ((hf.differentiableAt (by simp)).hasFDerivAt.comp (f := fun x => (x,(0 : E N))) s
      ((hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const (0 : E N) s))).fderiv
    rw [eq.fderiv_eq,fderiv_id] at d
    exact (DFunLike.congr_fun d x).symm
  have formula (x : Param l n × E N) :
      fderiv ℝ g p x = (x.1 + B x.2,x.2) := by
    rw [dg.fderiv]
    refine Prod.ext ?_ rfl
    change A x = x.1 + A (0,x.2)
    rw [← hA x.1,← map_add]
    simp
  have inj : Function.Injective (fderiv ℝ g p).toLinearMap := by
    apply (injective_iff_map_eq_zero _).2
    intro u hu
    change fderiv ℝ g p u = 0 at hu
    rw [formula] at hu
    have h2 : u.2 = 0 := congrArg Prod.snd hu
    exact Prod.ext (by simpa [h2] using congrArg Prod.fst hu) h2
  let L := (LinearEquiv.ofBijective _ ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj⟩).toContinuousLinearEquiv
  have gs : ContDiffAt ℝ ∞ g p := hf.prodMk contDiffAt_snd
  have dl : HasFDerivAt g L.toContinuousLinearMap p :=
    (gs.differentiableAt (by simp)).hasFDerivAt
  have d := gs.hasStrictFDerivAt' dl (by simp)
  let b := d.localInverse g L p
  have bs : ContDiffAt ℝ ∞ b (g p) := gs.to_localInverse dl (by simp)
  have db : HasFDerivAt b L.symm.toContinuousLinearMap (g p) :=
    d.to_localInverse.hasFDerivAt
  have right : ∀ᶠ u in 𝓝 (g p), g (b u) = u := d.eventually_right_inverse
  rw [hgp] at bs db right
  refine ⟨b,bs,?_,right,?_⟩
  · have ht : ContinuousAt (fun x => (x,(0 : E N))) s :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [ht.eventually d.eventually_left_inverse,h0] with x hx hx'
    have e : g (x,0) = (x,0) := Prod.ext hx' rfl
    change b (g (x,0)) = _ at hx
    rwa [e] at hx
  · have hzn : Measure.IsAddHaarMeasure (volume : Measure (E n × E n)) := by
      rw [Measure.volume_eq_prod]; infer_instance
    have hz : Measure.IsAddHaarMeasure (volume : Measure (Param l n)) := by
      rw [Measure.volume_eq_prod]; infer_instance
    have hs : MeasurePreserving (fun u : E N × Param l n => (u.1,u.2 + B u.1))
        volume volume := by
      exact (MeasurePreserving.id volume).skew_product (g := fun v x => x + B v)
        (by unfold Function.uncurry; fun_prop)
        (ae_of_all _ fun v => (measurePreserving_add_right volume (B v)).map_eq)
    have hl : MeasurePreserving L volume volume := by
      have ee : ⇑L = fun x => (x.1 + B x.2,x.2) := funext formula
      rw [ee]
      exact Measure.measurePreserving_swap.comp (hs.comp Measure.measurePreserving_swap)
    change MeasurePreserving (fderiv ℝ b p)
    rw [db.fderiv]
    exact hl.symm L.toHomeomorph.toMeasurableEquiv


def objectCoords (c : Rel l n) : E n × E n :=
  (c.2.1,(InnerProductSpace.toDual ℝ (E n)).symm c.2.2)

lemma objectCoords_smooth : ContDiff ℝ ∞ (objectCoords (l := l) (n := n)) :=
  contDiff_snd.fst.prodMk
    ((InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearEquiv.contDiff.comp
      contDiff_snd.snd)

/-- Phase coordinates with prescribed object leg and prescribed phase
gradient. At zero phase gradient the entire lift is the chosen relation
chart. The volume formula is in the original base coordinates. -/
theorem adapted_sheet {m : ℝ} (h : Hyp F C m) {P : Piece l n}
    (hp : Piece.Valid F P z C) {t} (ht : t ∈ P.U) {j : Fin r} {q}
    (hq : q ∈ branches F (P.point z t) j) :
    let D := move P.A (F.N j)
    let φ := (F.P j).φ ∘ D
    ∃ a : Param l n × E (F.N j) → Space l n (F.N j),
      a ((z,t),0) = q ∧ ContDiffAt ℝ ∞ a ((z,t),0) ∧
      (∀ᶠ p in 𝓝 (z,t), lift (F.P j) (a (p,0)) = P.g p) ∧
      (∀ᶠ u in 𝓝 ((z,t),(0 : E (F.N j))), a u ∈ (F.P j).Ω ∧
        (lift (F.P j) (a u)).2 = object u.1.1 ∧
        ∀ i, phasePartial (F.P j).φ i (a u) = u.2 i) ∧
      Measure.map (fderiv ℝ a ((z,t),0)) volume =
        ENNReal.ofReal (P.D t * density φ (D.symm q))⁻¹ • volume := by
  intro D φ
  obtain ⟨e,he,hs,hl,ha,hv⟩ := sheet_extension h hp ht hq
  let p := ((z,t),(0 : E (F.N j)))
  let R := F.P j
  let w := D ∘ e
  have hw : w p = q := (congrArg D he).trans (D.apply_symm_apply q)
  have sw : ContDiffAt ℝ ∞ w p := D.contDiff.contDiffAt.comp p hs
  let f := fun u : Param l n × E (F.N j) => (objectCoords (lift R (w u)),u.1.2)
  have sf : ContDiffAt ℝ ∞ f p := by
    have ls : ContDiffAt ℝ ∞ (lift R) (w p) := by
      rw [hw]; exact lift_smooth R hq.1.1.1
    exact (objectCoords_smooth.contDiffAt.comp p (ls.comp p sw)).prodMk contDiffAt_fst.snd
  have hf : ∀ᶠ x in 𝓝 (z,t), f (x,0) = x := by
    filter_upwards [hl,(hp.chart t ht).2.2] with x hx hx'
    change (objectCoords (lift (F.P j) (move P.A (F.N j) (e (x,0)))),x.2) = x
    rw [hx]
    simp [objectCoords,hx'.2.1,object]
  obtain ⟨b,sb,b0,br,bv⟩ := correct_extension f sf hf
  have bp : b p = p := b0.self_of_nhds
  have tw : Tendsto b (𝓝 p) (𝓝 p) := by
    have tb := sb.continuousAt.tendsto
    change Tendsto b (𝓝 p) (𝓝 (b p)) at tb
    rwa [bp] at tb
  have sw' : ContDiffAt ℝ ∞ w (b p) := by rwa [bp]
  refine ⟨w ∘ b,(congrArg w bp).trans hw,sw'.comp p sb,?_,?_,?_⟩
  · filter_upwards [b0,hl] with x hx hxl
    rw [Function.comp_apply,hx]
    exact hxl
  · filter_upwards [br,tw.eventually ha] with u hu hu'
    have hobj : objectCoords (lift R (w (b u))) = u.1.1 :=
      congrArg (fun v => v.1.1) hu
    have hγ : (b u).2 = u.2 := by have hh := congrArg Prod.snd hu; exact hh
    refine ⟨hu'.1,?_,fun i => ?_⟩
    · rw [← hobj]
      exact Prod.ext rfl ((InnerProductSpace.toDual ℝ (E n)).apply_symm_apply _).symm
    · have d := ((R.rep.2.1.1.2.1.contDiffAt
        (R.rep.2.1.1.1.1.mem_nhds hu'.1)).differentiableAt (by simp)).hasFDerivAt
      have de := (d.comp (e (b u)) D.hasFDerivAt).fderiv
      have hh : fderiv ℝ (R.φ ∘ D) (e (b u)) (0,EuclideanSpace.single i 1) =
          (b u).2 i := congrArg (fun v => v.2 i) hu'.2
      rw [de,ContinuousLinearMap.comp_apply,hγ] at hh
      simpa [phasePartial,w,D,move,R] using hh
  · have hD : MeasurePreserving D volume volume :=
      P.A.vol.prod (MeasurePreserving.id volume)
    have dw := (D.hasFDerivAt.comp p (hs.differentiableAt (by simp)).hasFDerivAt).fderiv
    change Measure.map (fderiv ℝ (w ∘ b) p) volume = _
    rw [fderiv_comp p (sw'.differentiableAt (by simp)) (sb.differentiableAt (by simp)),bp]
    change Measure.map (fderiv ℝ w p ∘ fderiv ℝ b p) volume = _
    rw [← Measure.map_map (fderiv ℝ w p).continuous.measurable bv.measurable,bv.map_eq]
    unfold w
    rw [dw]
    change Measure.map (D ∘ fderiv ℝ e p) volume = _
    rw [← Measure.map_map hD.measurable (fderiv ℝ e p).continuous.measurable]
    exact (congrArg (Measure.map D) hv).trans
      ((Measure.map_smul _ hD.measurable.aemeasurable).trans (by rw [hD.map_eq]))


lemma phase_right (R : Patch Y X N) {q} (hq : q ∈ R.Ω)
    {p : E n × E n} (ho : (lift R q).2 = object p)
    {γ : E N} (hγ : ∀ i, phasePartial R.φ i q = γ i) (v : V n N) :
    fderiv ℝ R.φ q (Bolker.right v) =
      -inner ℝ p.2 v.1 + inner ℝ γ v.2 := by
  have d := ((R.rep.2.1.1.2.1.contDiffAt
    (R.rep.2.1.1.1.1.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have dx := d.comp q.1.2
    (((hasFDerivAt_const (𝕜 := ℝ) q.1.1 q.1.2).prodMk (hasFDerivAt_id q.1.2)).prodMk
      (hasFDerivAt_const q.2 q.1.2))
  have hx : -fderiv ℝ R.φ q ((0,v.1),0) = inner ℝ p.2 v.1 :=
    (congrArg Neg.neg (DFunLike.congr_fun dx.fderiv v.1)).symm.trans
      (congrArg (fun c : Axis n => c.2 v.1) ho)
  have hθ : fderiv ℝ R.φ q (0,v.2) = inner ℝ γ v.2 := by
    let G := (fderiv ℝ R.φ q).comp (ContinuousLinearMap.inr ℝ (E l × E n) (E N))
    change G v.2 = InnerProductSpace.toDual ℝ (E N) γ v.2
    rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr v.2,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,map_smul,EuclideanSpace.basisFun_apply,
      show G (EuclideanSpace.single i 1) = γ i from hγ i,
      InnerProductSpace.toDual_apply_apply,EuclideanSpace.inner_single_right]
    simp
  rw [← hx,neg_neg,← hθ,← map_add]
  simp [Bolker.right]

/-- Removing the unchanged object coordinate preserves the Jacobian.
The other components can depend on that coordinate through any shear. -/
lemma fixed_volume {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [MeasureSpace D] [BorelSpace D] [SecondCountableTopology D]
    [SFinite (volume : Measure D)]
    (L : E n × D →ₗ[ℝ] U l N) (c : ENNReal)
    (hc : Continuous L)
    (hv : Measure.map (fun p : E n × D => (p.1,L p)) volume = c • volume) :
    Measure.map (fun u => L (0,u)) volume = c • volume := by
  let B := Metric.ball (0 : E n) 1
  have b₀ : volume B ≠ 0 := Metric.isOpen_ball.measure_ne_zero volume
    ⟨0,Metric.mem_ball_self one_pos⟩
  have b₁ : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hi : Measure.IsAddHaarMeasure (volume : Measure (U l N)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have shear : MeasurePreserving (fun p : E n × U l N => (p.1,p.2 + -L (p.1,0)))
      volume volume := by
    exact (MeasurePreserving.id volume).skew_product (g := fun v x => x + -L (v,0))
      (by unfold Function.uncurry; fun_prop)
      (ae_of_all _ fun v => (measurePreserving_add_right volume (-L (v,0))).map_eq)
  have hp : Measure.map (fun p : E n × D => (p.1,L (0,p.2))) volume = c • volume := by
    have eq : (fun p : E n × D => (p.1,L (0,p.2))) =
        (fun p : E n × U l N => (p.1,p.2 + -L (p.1,0))) ∘
          (fun p : E n × D => (p.1,L p)) := by
      ext1 p
      simp [← map_neg, ← map_add]
      apply congrArg L; ext <;> simp
    rw [eq,← Measure.map_map shear.measurable (by fun_prop),hv,
      Measure.map_smul _ shear.measurable.aemeasurable,shear.map_eq]
  ext S hS
  have hb : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hh := congrArg (fun μ : Measure (E n × U l N) => μ (B ×ˢ S)) hp
  rw [Measure.map_apply (by fun_prop) (hb.prod hS),Measure.smul_apply,smul_eq_mul,
    Measure.volume_eq_prod (E n) D,Measure.volume_eq_prod (E n) (U l N),
    Measure.prod_prod] at hh
  rw [Measure.map_apply (by fun_prop) hS,Measure.smul_apply,smul_eq_mul]
  apply (ENNReal.mul_right_inj b₀ b₁).mp
  rw [mul_left_comm]
  exact (Measure.prod_prod B ((fun u => L (0,u)) ⁻¹' S)).symm.trans hh

abbrev SliceParams (l n N : ℕ) := E n × E (l-n) × E N

def fixedMap (a : Param l n × E N → Space l n N) (p : Param l n × E N)
    (u : SliceParams l n N) : U l N :=
  let q := fderiv ℝ a p (((0,u.1),u.2.1),u.2.2)
  (q.1.1,q.2)

lemma sheet_fixed_volume {a : Param l n × E N → Space l n N} {p}
    (hs : ContDiffAt ℝ ∞ a p)
    (hx : ∀ᶠ u in 𝓝 p, (a u).1.2 = u.1.1.1)
    {c : ENNReal} (hv : Measure.map (fderiv ℝ a p) volume = c • volume) :
    Measure.map (fixedMap a p) volume = c • volume := by
  let R : E n × SliceParams l n N →ₗ[ℝ] Param l n × E N :=
    { toFun := fun x => (((x.1,x.2.1),x.2.2.1),x.2.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hr : MeasurePreserving R volume volume := by
    exact volume_preserving_prodAssoc.symm.comp
      volume_preserving_prodAssoc.symm
  let S : Space l n N → E n × U l N := fun q => (q.1.2,q.1.1,q.2)
  have ht : MeasurePreserving S volume volume := by
    exact volume_preserving_prodAssoc.comp
      (Measure.measurePreserving_swap.prod (MeasurePreserving.id volume))
  let L : E n × SliceParams l n N →ₗ[ℝ] U l N :=
    { toFun := fun x => ((fderiv ℝ a p (R x)).1.1,(fderiv ℝ a p (R x)).2)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have d := (hs.differentiableAt (by simp)).hasFDerivAt.fst.snd
  have e := (hasFDerivAt_id (𝕜 := ℝ) p).fst.fst.fst
  have dx := d.unique (e.congr_of_eventuallyEq hx)
  refine fixed_volume L c (LinearMap.continuous_of_finiteDimensional _) ?_
  have eq : (fun x => (x.1,L x)) = S ∘ fderiv ℝ a p ∘ R := by
    funext x
    exact Prod.ext (DFunLike.congr_fun dx (R x)).symm rfl
  rw [eq,← Measure.map_map ht.measurable
    ((fderiv ℝ a p).continuous.measurable.comp hr.measurable),
    ← Measure.map_map (fderiv ℝ a p).continuous.measurable hr.measurable,
    hr.map_eq,hv,Measure.map_smul _ ht.measurable.aemeasurable,ht.map_eq]

lemma inverse_of_volume {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasureSpace A] [BorelSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [MeasureSpace B] [BorelSpace B] [Measure.IsOpenPosMeasure (volume : Measure B)]
    (dim : Module.finrank ℝ A = Module.finrank ℝ B) {J : ℝ} (hj : 0 < J)
    {a : A → B} {p}
    (hs : ContDiffAt ℝ ∞ a p)
    (hv : Measure.map (fderiv ℝ a p) volume = ENNReal.ofReal J⁻¹ • volume) :
    ∃ b : B → A,
      ContDiffAt ℝ ∞ b (a p) ∧ (∀ᶠ x in 𝓝 p, b (a x) = x) ∧
      ∀ᶠ y in 𝓝 (a p), a (b y) = y := by
  let L := (fderiv ℝ a p).toLinearMap
  have surj : Function.Surjective L := by
    intro y
    by_contra hy
    let U := (LinearMap.range L : Set (B))ᶜ
    have op : IsOpen U := (LinearMap.range L).closed_of_finiteDimensional.isOpen_compl
    have he : (fderiv ℝ a p) ⁻¹' U = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hx ⟨x,rfl⟩
    have hn : volume U ≠ 0 := op.measure_ne_zero volume ⟨y,hy⟩
    have hh := congrArg (fun μ : Measure (B) => μ U) hv
    change (Measure.map (fderiv ℝ a p) volume) U = (ENNReal.ofReal J⁻¹ • volume) U at hh
    rw [Measure.map_apply (fderiv ℝ a p).continuous.measurable op.measurableSet,
      he,measure_empty,Measure.smul_apply,smul_eq_mul] at hh
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr hj)).ne' hn hh.symm
  let A := (LinearEquiv.ofBijective L
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr surj,
      surj⟩).toContinuousLinearEquiv
  have d : HasFDerivAt a A.toContinuousLinearMap p :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have strict := hs.hasStrictFDerivAt' d (by simp)
  exact ⟨hs.localInverse d (by simp),hs.to_localInverse d (by simp),
    strict.eventually_left_inverse,strict.eventually_right_inverse⟩


open private radial from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry

lemma critical_formula (R : Patch Y X N) {q} (hq : q ∈ criticalSet R.Ω R.φ)
    (v : Space l n N) :
    R.φ q = 0 ∧ fderiv ℝ R.φ q v =
      (lift R q).1.2 v.1.1 - (lift R q).2.2 v.1.2 := by
  have hθ : ∀ u : E N, fderiv ℝ R.φ q (0,u) = 0 := by
    have hg := hq
    rw [(phaseGeometry R.rep.2.1).2.1] at hg
    exact fun u => DFunLike.congr_fun hg.2 u
  have d := ((R.rep.2.1.1.2.1.contDiffAt
    (R.rep.2.1.1.1.1.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt
  have dy := d.comp q.1.1
    (((hasFDerivAt_id (𝕜 := ℝ) q.1.1).prodMk (hasFDerivAt_const q.1.2 q.1.1)).prodMk
      (hasFDerivAt_const q.2 q.1.1))
  have dx := d.comp q.1.2
    (((hasFDerivAt_const (𝕜 := ℝ) q.1.1 q.1.2).prodMk (hasFDerivAt_id q.1.2)).prodMk
      (hasFDerivAt_const q.2 q.1.2))
  refine ⟨(radial R.rep.2.1.1 hq.1).symm.trans (hθ _),?_⟩
  have hy : (lift R q).1.2 v.1.1 = fderiv ℝ R.φ q ((v.1.1,0),0) :=
    DFunLike.congr_fun dy.fderiv _
  have hx : (lift R q).2.2 v.1.2 = -fderiv ℝ R.φ q ((0,v.1.2),0) :=
    congrArg Neg.neg (DFunLike.congr_fun dx.fderiv _)
  rw [hy,hx,sub_neg_eq_add,← map_add,← add_zero (fderiv ℝ R.φ q (_ + _)),
    ← hθ v.2,← map_add]
  simp

variable {M : ℕ}
lemma matched_stationary (R : Patch Y X N) (S : Patch Y X M) (z : E n × E n)
    (w : Cross l n N M)
    (hr : firstArg z.1 w ∈ criticalSet R.Ω R.φ)
    (hs : secondArg w ∈ criticalSet S.Ω S.φ)
    (he : lift R (firstArg z.1 w) = lift S (secondArg w))
    (ho : (lift S (secondArg w)).2 = object z) :
    crossPhase R S z w = 0 ∧ fderiv ℝ (crossPhase R S z) w = 0 := by
  have hx : w.2.1 = z.1 := congrArg Prod.fst ho
  refine ⟨by rw [crossPhase,(critical_formula S hs 0).1,(critical_formula R hr 0).1,
    hx, sub_self,sub_self,map_zero,add_zero],?_⟩
  have d := hasFDerivAt_id (𝕜 := ℝ) w
  have dr := ((R.rep.2.1.1.2.1.contDiffAt
    (R.rep.2.1.1.1.1.mem_nhds hr.1)).differentiableAt (by simp)).hasFDerivAt
  have ds := ((S.rep.2.1.1.2.1.contDiffAt
    (S.rep.2.1.1.1.1.mem_nhds hs.1)).differentiableAt (by simp)).hasFDerivAt
  have da := dr.comp w ((d.fst.fst.prodMk (hasFDerivAt_const z.1 w)).prodMk d.fst.snd)
  have db := ds.comp w ((d.fst.fst.prodMk d.snd.fst).prodMk d.snd.snd)
  have dc := (object z).2.hasFDerivAt.comp w (d.snd.fst.sub_const z.1)
  apply ContinuousLinearMap.ext
  intro v
  have eq : fderiv ℝ (crossPhase R S z) w v =
      fderiv ℝ S.φ (secondArg w) (secondArg v) -
      fderiv ℝ R.φ (firstArg z.1 w) (firstArg 0 v) + (object z).2 v.2.1 :=
    DFunLike.congr_fun ((db.sub da).add dc).fderiv v
  rw [eq,(critical_formula S hs _).2,(critical_formula R hr _).2,he,ho]
  change _ - (_ - (object z).2 0) + _ = 0
  rw [map_zero]
  simp only [firstArg,secondArg]
  ring

lemma branch_curve {m : ℝ} (h : Hyp F C m) {P : Piece l n}
    (hp : Piece.Valid F P z C) {t} (ht : t ∈ P.U) {i : Fin r} {q}
    (hq : q ∈ branches F (P.point z t) i) :
    ∃ a : E (l-n) → Space l n (F.N i), a 0 = q ∧ ContDiffAt ℝ ∞ a 0 ∧
      ∀ᶠ v in 𝓝 0, a v ∈ criticalSet (F.P i).Ω (F.P i).φ ∧
        lift (F.P i) (a v) = P.point z (t+v) := by
  obtain ⟨a,ha,hs,hg,hn,_⟩ := adapted_sheet h hp ht hq
  let p := fun v : E (l-n) => (z,t+v)
  let u := fun v => (p v,(0 : E (F.N i)))
  have sp : ContDiff ℝ ∞ p := contDiff_const.prodMk (contDiff_const.add contDiff_id)
  have su : ContDiff ℝ ∞ u := sp.prodMk contDiff_const
  have ep : p 0 = (z,t) := by simp [p]
  have eu : u 0 = ((z,t),0) := by simp [u,ep]
  rw [← eu] at ha hs hn
  rw [← ep] at hg
  refine ⟨a ∘ u,ha,hs.comp 0 su.contDiffAt,?_⟩
  filter_upwards [sp.continuous.continuousAt.eventually hg,
    su.continuous.continuousAt.eventually hn] with v hv hv'
  exact ⟨⟨hv'.1,hv'.2.2⟩,hv⟩

theorem stationary_family {m : ℝ} (h : Hyp F C m) {P : Piece l n}
    (hp : Piece.Valid F P z C) {t} (ht : t ∈ P.U) {i j : Fin r} {q q'}
    (hq : q ∈ branches F (P.point z t) i)
    (hq' : q' ∈ branches F (P.point z t) j) :
    let ψ := crossPhase (F.P i) (F.P j) z
    ∃ w : E (l-n) → Cross l n (F.N i) (F.N j),
      w 0 = ((q.1.1,q.2),(z.1,q'.2)) ∧ ContDiffAt ℝ ∞ w 0 ∧
      ∀ᶠ v in 𝓝 0, ψ (w v) = 0 ∧ fderiv ℝ ψ (w v) = 0 ∧
        lift (F.P i) (firstArg z.1 (w v)) = P.point z (t+v) ∧
        lift (F.P j) (secondArg (w v)) = P.point z (t+v) ∧
        P.point z (t+v) ∈ C ∧ (P.point z (t+v)).2 = object z ∧
        P.inv (P.point z (t+v)) = t+v ∧ t+v ∈ P.U := by
  intro ψ
  obtain ⟨a,ha,sa,na⟩ := branch_curve h hp ht hq
  obtain ⟨b,hb,sb,nb⟩ := branch_curve h hp ht hq'
  let w := fun v => (((a v).1.1,(a v).2),(z.1,(b v).2))
  refine ⟨w,by simp [w,ha,hb],(sa.fst.fst.prodMk sa.snd).prodMk
    (contDiffAt_const.prodMk sb.snd),?_⟩
  have tv : Tendsto (fun v => t+v) (𝓝 0) (𝓝 t) := by
    have htend : ContinuousAt (fun v => t+v) 0 := continuousAt_const.add continuousAt_id
    simpa using htend.tendsto
  have tp : Tendsto (fun v => (z,t+v)) (𝓝 0) (𝓝 (z,t)) :=
    tendsto_const_nhds.prodMk_nhds tv
  filter_upwards [na,nb,tp.eventually (hp.chart t ht).2.2,
    tv.eventually (hp.op.eventually_mem ht)] with v av bv pv uv
  have oa := (congrArg Prod.snd av.2).trans pv.2.1
  have ob := (congrArg Prod.snd bv.2).trans pv.2.1
  have ey : (a v).1.1 = (b v).1.1 :=
    congrArg (fun c : Rel l n => c.1.1) (av.2.trans bv.2.symm)
  have ea : firstArg z.1 (w v) = a v :=
    Prod.ext (Prod.ext rfl (congrArg Prod.fst oa).symm) rfl
  have eb : secondArg (w v) = b v :=
    Prod.ext (Prod.ext ey (congrArg Prod.fst ob).symm) rfl
  have hh := matched_stationary (F.P i) (F.P j) z (w v)
    (ea.symm ▸ av.1) (eb.symm ▸ bv.1) (by rw [ea,eb,av.2,bv.2]) (by rw [eb]; exact ob)
  exact ⟨hh.1,hh.2,by rw [ea,av.2],by rw [eb,bv.2],pv.1,pv.2.1,pv.2.2,uv⟩

/-- The differential of any stationary family lies in the Hessian radical.
The local recovery of its parameter provides a left inverse on tangents. -/
lemma tangent {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {w : A → B} {ψ : B → ℝ} {f : B → A} {t : A}
    (sw : ContDiffAt ℝ ∞ w 0) (sψ : ContDiffAt ℝ ∞ ψ (w 0))
    (sf : ContDiffAt ℝ ∞ f (w 0))
    (hn : ∀ᶠ v in 𝓝 0, fderiv ℝ ψ (w v) = 0 ∧ f (w v) = t + v) :
    (∀ v, hess ψ (w 0) (fderiv ℝ w 0 v) = 0) ∧
    (∀ v, fderiv ℝ f (w 0) (fderiv ℝ w 0 v) = v) ∧
    Function.Injective (fderiv ℝ w 0) := by
  have dw := (sw.differentiableAt (by simp)).hasFDerivAt
  have dh := ((sψ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have df := (sf.differentiableAt (by simp)).hasFDerivAt
  have eh : fderiv ℝ ψ ∘ w =ᶠ[𝓝 0] fun _ => 0 := hn.mono fun _ h => h.1
  have ef : f ∘ w =ᶠ[𝓝 0] fun v => t + v := hn.mono fun _ h => h.2
  have hh := (dh.comp 0 dw).unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq eh)
  have hf := (df.comp 0 dw).unique
    (((hasFDerivAt_id (𝕜 := ℝ) (0 : A)).const_add t).congr_of_eventuallyEq ef)
  have hleft : Function.LeftInverse (fderiv ℝ f (w 0)) (fderiv ℝ w 0) :=
    fun v => DFunLike.congr_fun hf v
  exact ⟨fun v => DFunLike.congr_fun hh v,hleft,hleft.injective⟩

section Stabilization
variable {I J K : Type}
  [NormedAddCommGroup I] [NormedSpace ℝ I]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The right phase Hessian with auxiliary Fourier variables. The base
coordinates are fixed throughout both eliminations. -/
def stabilized (B : I × (J × K) →L[ℝ] I × (J × K) →L[ℝ] ℝ)
    (x : I) (y : J) (u : J × K) (τ : J →L[ℝ] ℝ) : ℝ :=
  B (x,u) (x,u) + 2 * τ (y-u.1)

def frequencyShift (B : I × (J × K) →L[ℝ] I × (J × K) →L[ℝ] ℝ)
    (x : I) (y : J) (η : K) (δ : J) : J →L[ℝ] ℝ :=
  (B (x,(y,η)) + (2:ℝ)⁻¹ • B (0,(δ,0))).comp
    ((ContinuousLinearMap.inr ℝ I (J × K)).comp (ContinuousLinearMap.inl ℝ J K))

lemma stabilize_hyperbolic (B : I × (J × K) →L[ℝ] I × (J × K) →L[ℝ] ℝ)
    (sym : ∀ a b, B a b = B b a)
    (x : I) (y : J) (η : K) (δ : J) (ρ : J →L[ℝ] ℝ) :
    stabilized B x y (y+δ,η) (ρ + frequencyShift B x y η δ) =
      B (x,(y,η)) (x,(y,η)) - 2 * ρ δ := by
  have e : (x,(y+δ,η)) = (x,(y,η)) + (0,(δ,0)) := by simp
  have s : frequencyShift B x y η δ δ =
      B (x,(y,η)) (0,(δ,0)) + (2:ℝ)⁻¹ * B (0,(δ,0)) (0,(δ,0)) := rfl
  unfold stabilized
  simp only [e,show y - (y + δ) = -δ by abel, map_neg,
    add_apply,s,map_add,sym (0,(δ,0)) (x,(y,η))]
  ring

/-- Eliminate the regular mixed block at fixed I and τ. -/
lemma stabilize_mixed (B : I × (J × K) →L[ℝ] I × (J × K) →L[ℝ] ℝ)
    (sym : ∀ a b, B a b = B b a)
    (x : I) (y : J) (u r : J × K) (τ : J →L[ℝ] ℝ)
    (hu : ∀ s : J × K, B (x,u) (0,s) = τ s.1) :
    stabilized B x y (u+r) τ =
      B (0,r) (0,r) + B (x,u) (x,0) + 2 * τ y - τ u.1 := by
  have e : (x,u+r) = (x,u) + (0,r) := by simp
  have b : B (x,u) (x,u) = B (x,u) (x,0) + τ u.1 := by
    rw [← hu u,← map_add]; simp
  unfold stabilized
  simp only [e,map_add,add_apply,b,sym (0,r) (x,u),hu,
    Prod.fst_add,map_sub]
  ring
end Stabilization

section SmoothChart
variable {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

lemma smooth_inverse {f : B → D} {p : B} (e : D ≃L[ℝ] B)
    (hz : f p = 0) (hd : HasFDerivAt f e.symm.toContinuousLinearMap p)
    (hs : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x) :
    ∃ g : OpenPartialHomeomorph D B, 0 ∈ g.source ∧ g 0 = p ∧
      ContDiffOn ℝ ∞ g g.source ∧ ContDiffOn ℝ ∞ g.symm g.target ∧
      HasFDerivAt g e.toContinuousLinearMap 0 ∧ ⇑g.symm = f := by
  have h := hs.self_of_nhds
  let b := h.toOpenPartialHomeomorph _ hd (by simp)
  have hp : p ∈ b.source := h.mem_toOpenPartialHomeomorph_source hd _
  have hi : (fderiv ℝ f p).IsInvertible := ⟨e.symm,hd.fderiv.symm⟩
  have hc := (h.fderiv_right (m := ∞) (by simp)).continuousAt
  obtain ⟨U,hU,op,pu⟩ := mem_nhds_iff.mp (hs.and (hc.eventually hi.eventually_nhds))
  let a := b.restrOpen U op
  have pa : p ∈ a.source := ⟨hp,pu⟩
  have az : a p = 0 := hz
  have za : 0 ∈ a.target := az ▸ a.map_source pa
  have ea : a.symm 0 = p := az ▸ a.left_inv pa
  refine ⟨a.symm,za,ea,?_,?_,?_,rfl⟩
  · intro y hy
    obtain ⟨s,L,hL⟩ := hU (a.map_target hy).2
    have d : HasFDerivAt a L.toContinuousLinearMap (a.symm y) :=
      hL.symm ▸ (s.differentiableAt (by simp)).hasFDerivAt
    exact (a.contDiffAt_symm hy d s).contDiffWithinAt
  · exact fun x hx => (hU hx.2).1.contDiffWithinAt
  · apply a.hasFDerivAt_symm (f' := e.symm) za
    rw [ea]
    exact hd


variable [CompleteSpace A]

omit [CompleteSpace B] in
/-- A stationary germ fills the zero slice of any inverse chart whose
normal coordinates vanish at stationary points. -/
lemma fill_slice {w : A → B} {ψ : B → ℝ} (e : (A × D) ≃L[ℝ] B)
    (sw : ContDiffAt ℝ ∞ w 0)
    (dw : ∀ v, fderiv ℝ w 0 v = e (v,0))
    (hw : ∀ᶠ v in 𝓝 0, fderiv ℝ ψ (w v) = 0)
    (g : OpenPartialHomeomorph (A × D) B) (hg : 0 ∈ g.source)
    (gz : g 0 = w 0) (dg : HasFDerivAt g.symm e.symm.toContinuousLinearMap (w 0))
    (sg : ContDiffAt ℝ ∞ g.symm (w 0))
    (hn : ∀ x, fderiv ℝ ψ x = 0 → (g.symm x).2 = 0) :
    ∃ u : A → A, u 0 = 0 ∧ HasStrictFDerivAt u (ContinuousLinearMap.id ℝ A) 0 ∧
      ∀ᶠ v in 𝓝 0, g (v,0) = w (u v) := by
  let a := fun v => (g.symm (w v)).1
  have az : a 0 = 0 := by simp [a,← gz,g.left_inv hg]
  have d := (dg.comp 0 (sw.differentiableAt (by simp)).hasFDerivAt).fst
  let I := ContinuousLinearEquiv.refl ℝ A
  have da : HasFDerivAt a I.toContinuousLinearMap 0 := by
    convert d using 1
    · rfl
    ext v
    simp [dw,I]
  have ds := (sg.comp 0 sw).fst.hasStrictFDerivAt' da (by simp)
  let u := ds.localInverse a I 0
  have uz : u 0 = 0 := (congrArg u az.symm).trans ds.localInverse_apply_image
  have du : HasStrictFDerivAt u (ContinuousLinearMap.id ℝ A) 0 :=
    az ▸ ds.to_localInverse
  have au : ∀ᶠ v in 𝓝 0, a (u v) = v := az ▸ ds.eventually_right_inverse
  have tu : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [uz] using du.continuousAt.tendsto
  have ht : w 0 ∈ g.target := gz ▸ g.map_source hg
  refine ⟨u,uz,du,?_⟩
  filter_upwards [au,tu.eventually hw,(sw.continuousAt.tendsto.comp tu).eventually
    (g.open_target.eventually_mem ht)] with v av hv tv
  have eq : g.symm (w (u v)) = (v,0) := Prod.ext av (hn _ hv)
  exact eq ▸ g.right_inv tv

/-- Normalize the stationary chart by a prescribed linear frame. The
parameter germ need only be smooth at zero. -/
lemma stationary_chart {w : A → B} {ψ : B → ℝ} (e : (A × D) ≃L[ℝ] B)
    (sw : ContDiffAt ℝ ∞ w 0)
    (dw : ∀ v, fderiv ℝ w 0 v = e (v,0))
    (hw : ∀ᶠ v in 𝓝 0, fderiv ℝ ψ (w v) = 0)
    (hs : ∀ᶠ x in 𝓝 (w 0), ContDiffAt ℝ ∞ ψ x)
    (L : (B →L[ℝ] ℝ) →L[ℝ] D)
    (hl : ∀ x, L (fderiv ℝ (fderiv ℝ ψ) (w 0) x) = (e.symm x).2)
    {R : A → Prop} (hr : ∀ᶠ v in 𝓝 0, R v) :
    ∃ (g : OpenPartialHomeomorph (A × D) B) (u : A → A),
      0 ∈ g.source ∧ g 0 = w 0 ∧
      ContDiffOn ℝ ∞ g g.source ∧ ContDiffOn ℝ ∞ g.symm g.target ∧
      HasFDerivAt g e.toContinuousLinearMap 0 ∧
      u 0 = 0 ∧ HasStrictFDerivAt u (ContinuousLinearMap.id ℝ A) 0 ∧
      (∀ p ∈ g.source, fderiv ℝ ψ (g p) = 0 ↔ p.2 = 0) ∧
      ∀ v, (v,0) ∈ g.source → g (v,0) = w (u v) ∧ R (u v) := by
  let f := fun x => ((e.symm (x - w 0)).1,L (fderiv ℝ ψ x))
  have hz : f (w 0) = 0 := by simp [f,hw.self_of_nhds]
  have sf : ∀ᶠ x in 𝓝 (w 0), ContDiffAt ℝ ∞ f x := by
    filter_upwards [hs] with x sx
    exact (e.symm.contDiff.contDiffAt.comp x
      (contDiffAt_id.sub contDiffAt_const)).fst.prodMk
      (L.contDiff.contDiffAt.comp x (sx.fderiv_right (m := ∞) (by simp)))
  have df : HasFDerivAt f e.symm.toContinuousLinearMap (w 0) := by
    have d := e.symm.hasFDerivAt.comp (w 0) ((hasFDerivAt_id (𝕜 := ℝ) (w 0)).sub_const (w 0))
    have d' := L.hasFDerivAt.comp (w 0)
      (((hs.self_of_nhds.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt)
    convert d.fst.prodMk d' using 1
    · rfl
    ext x
    · rfl
    · exact (hl x).symm
  obtain ⟨g,hg,gz,sg,si,dg,gi⟩ := smooth_inverse e hz df sf
  have hn : ∀ x, fderiv ℝ ψ x = 0 → (g.symm x).2 = 0 := by
    intro x hx
    rw [gi]
    simp [f,hx]
  obtain ⟨u,uz,du,hu⟩ := fill_slice e sw dw hw g hg gz (gi.symm ▸ df)
    (gi.symm ▸ sf.self_of_nhds) hn
  have tu : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [uz] using du.continuousAt.tendsto
  obtain ⟨U,hU,op,zu⟩ := mem_nhds_iff.mp (hu.and (tu.eventually (hw.and hr)))
  let a := g.restrOpen (Prod.fst ⁻¹' U) (op.preimage continuous_fst)
  refine ⟨a,u,⟨hg,zu⟩,gz,sg.mono (fun _ h => h.1),si.mono (fun _ h => h.1),
    dg,uz,du,?_,?_⟩
  · rintro ⟨v,y⟩ hp
    constructor
    · intro h
      exact (congrArg Prod.snd (g.left_inv hp.1)).symm.trans (hn _ h)
    · change y = 0 → _
      intro hy
      subst y
      obtain ⟨eq,st,_⟩ := hU hp.2
      change fderiv ℝ ψ (g (v,0)) = 0
      rw [eq]
      exact st
  · intro v hv
    exact ⟨(hU hv.2).1,(hU hv.2).2.2⟩

omit [CompleteSpace A] [CompleteSpace B] in
lemma critical_pullback {ψ : B → ℝ} {g : A → B} {p : A}
    (hg : ContDiffAt ℝ ∞ g p) (hs : ContDiffAt ℝ ∞ ψ (g p))
    (hz : fderiv ℝ ψ (g p) = 0) (x y : A) :
    fderiv ℝ (fderiv ℝ (ψ ∘ g)) p x y =
      fderiv ℝ (fderiv ℝ ψ) (g p) (fderiv ℝ g p x) (fderiv ℝ g p y) := by
  have dg := (hg.differentiableAt (by simp)).hasFDerivAt
  have d := ((hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have d' := ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h := (d.comp p dg).clm_comp d'
  have eq : fderiv ℝ (ψ ∘ g) =ᶠ[𝓝 p] fun z =>
      (fderiv ℝ ψ (g z)).comp (fderiv ℝ g z) := by
    filter_upwards [(hg.of_le (show 1 ≤ ∞ by simp)).eventually (by simp),
      hg.continuousAt.eventually ((hs.of_le (show 1 ≤ ∞ by simp)).eventually (by simp))] with z gz sz
    exact fderiv_comp z (sz.differentiableAt (by simp)) (gz.differentiableAt (by simp))
  rw [(h.congr_of_eventuallyEq eq).fderiv]
  simp [hz]

omit [CompleteSpace A] [CompleteSpace B] in
lemma normal_projection [FiniteDimensional ℝ B]
    (e : (A × D) ≃L[ℝ] B) (b : B →L[ℝ] B →L[ℝ] ℝ)
    (ht : ∀ v, b (e (v,0)) = 0)
    (hn : ∀ x, (∀ y, b (e (0,x)) (e (0,y)) = 0) → x = 0) :
    ∃ L : (B →L[ℝ] ℝ) →L[ℝ] D, ∀ x, L (b x) = (e.symm x).2 := by
  let T := b.comp (e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ A D))
  have ker : T.toLinearMap.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact hn x fun y => DFunLike.congr_fun (show T x = 0 from hx) (e (0,y))
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective _ ker
  refine ⟨L.toContinuousLinearMap,fun x => ?_⟩
  obtain ⟨⟨v,y⟩,rfl⟩ := e.surjective x
  rw [e.symm_apply_apply,show (v,y) = (v,0) + (0,y) by simp,map_add,map_add,ht,zero_add]
  simp only [Prod.snd_add, zero_add]
  exact LinearMap.congr_fun hL y
end SmoothChart

lemma normal_kernel {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hh : H.det ≠ 0)
    (x : E d) (hx : ∀ y, dot x (H.toEuclideanLin y) = 0) : x = 0 := by
  have hu : IsUnit (LinearMap.det H.toEuclideanLin) := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin]
    exact isUnit_iff_ne_zero.mpr hh
  obtain ⟨y,hy⟩ := (LinearMap.equivOfIsUnitDet hu).surjective x
  rw [LinearMap.equivOfIsUnitDet_apply] at hy
  have h := hx y
  rw [hy] at h
  exact inner_self_eq_zero.mp h

lemma phase_smooth_near (R : Patch Y X N) (S : Patch Y X M)
    {w : Cross l n N M} (hr : firstArg z.1 w ∈ R.Ω) (hs : secondArg w ∈ S.Ω) :
    ∀ᶠ x in 𝓝 w, ContDiffAt ℝ ∞ (crossPhase R S z) x := by
  have a : ContDiff ℝ ∞ (firstArg (l := l) (N := N) (M := M) z.1) :=
    (contDiff_fst.fst.prodMk contDiff_const).prodMk contDiff_fst.snd
  have b : ContDiff ℝ ∞ (secondArg (l := l) (n := n) (N := N) (M := M)) :=
    (contDiff_fst.fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd
  have u := R.rep.2.1.1.1.1
  have v := S.rep.2.1.1.1.1
  filter_upwards [a.continuous.continuousAt.eventually (u.eventually_mem hr),
    b.continuous.continuousAt.eventually (v.eventually_mem hs)] with x hx hy
  exact (((S.rep.2.1.1.2.1.contDiffAt (v.mem_nhds hy)).comp x b.contDiffAt).sub
    ((R.rep.2.1.1.2.1.contDiffAt (u.mem_nhds hx)).comp x a.contDiffAt)).add
    ((object z).2.contDiff.contDiffAt.comp x (contDiffAt_snd.fst.sub contDiffAt_const))

/-- The remaining linear data of the cross phase at a matched pair.
The frame has its first columns fixed by the given fiber parametrization. -/
def Frame (F : Family Y X r) (z : E n × E n) (P : Piece l n)
    (t : E (l-n)) (i j : Fin r) (q : Space l n (F.N i)) (q' : Space l n (F.N j))
    (w : E (l-n) → Cross l n (F.N i) (F.N j)) : Prop :=
  let ψ := crossPhase (F.P i) (F.P j) z
  ∃ (e : Coord l n (F.N i) (F.N j) ≃L[ℝ] Cross l n (F.N i) (F.N j))
    (J : ℝ) (H : Matrix (Fin (2*n+F.N i+F.N j)) (Fin (2*n+F.N i+F.N j)) ℝ),
    (∀ v, fderiv ℝ w 0 v = e (v,0)) ∧
    0 < J ∧ Measure.map e volume = ENNReal.ofReal J⁻¹ • volume ∧
    (∀ x y, dot x (H.toEuclideanLin y) = hess ψ (w 0) (e (0,x)) (e (0,y))) ∧
    H.det ≠ 0 ∧ ∀ a b : ℂ,
      ↑J * Complex.exp (Complex.I * π * ↑(hessianSignature H) / 4) * star a * b /
        ↑(Real.sqrt |H.det|) =
      ↑(P.D t) * star (factor F P.A i q a) * factor F P.A j q' b

theorem chart_of_frame {P : Piece l n} {t : E (l-n)} {i j : Fin r} {q q'}
    (hq : q ∈ branches F (P.point z t) i)
    (hq' : q' ∈ branches F (P.point z t) j)
    {w : E (l-n) → Cross l n (F.N i) (F.N j)}
    (wz : w 0 = ((q.1.1,q.2),(z.1,q'.2))) (sw : ContDiffAt ℝ ∞ w 0)
    (hw : ∀ᶠ v in 𝓝 0, crossPhase (F.P i) (F.P j) z (w v) = 0 ∧
        fderiv ℝ (crossPhase (F.P i) (F.P j) z) (w v) = 0 ∧
        lift (F.P i) (firstArg z.1 (w v)) = P.point z (t+v) ∧
        lift (F.P j) (secondArg (w v)) = P.point z (t+v) ∧
        P.point z (t+v) ∈ C ∧ (P.point z (t+v)).2 = object z ∧
        P.inv (P.point z (t+v)) = t+v ∧ t+v ∈ P.U)
    (hf : Frame F z P t i j q q' w) :
    ∃ g J H, Laws F C z P t i j q q' g J H := by
  let ψ := crossPhase (F.P i) (F.P j) z
  obtain ⟨e,J,H,dw,hj,hvol,hm,hd,coeff⟩ := hf
  have ho : (P.point z t).2 = object z := by
    simpa only [add_zero] using hw.self_of_nhds.2.2.2.2.2.1
  have hx : q.1.2 = z.1 := congrArg Prod.fst ((congrArg Prod.snd hq.2).trans ho)
  have hx' : q'.1.2 = z.1 := congrArg Prod.fst ((congrArg Prod.snd hq'.2).trans ho)
  have hy : q.1.1 = q'.1.1 := congrArg (fun c : Rel l n => c.1.1) (hq.2.trans hq'.2.symm)
  have ha : firstArg z.1 (w 0) = q := by rw [wz,← hx]; rfl
  have hb : secondArg (w 0) = q' := by rw [wz,← hx',hy]; rfl
  have hs : ∀ᶠ x in 𝓝 (w 0), ContDiffAt ℝ ∞ ψ x :=
    phase_smooth_near _ _ (ha.symm ▸ hq.1.1.1) (hb.symm ▸ hq'.1.1.1)
  have hst : ∀ᶠ v in 𝓝 0, fderiv ℝ ψ (w v) = 0 := hw.mono fun _ h => h.2.1
  have dr := ((hs.self_of_nhds.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt
  have de := dr.comp 0 (sw.differentiableAt (by simp)).hasFDerivAt
  have eq : fderiv ℝ ψ ∘ w =ᶠ[𝓝 0] fun _ => 0 := hst
  have rad : ∀ v, hess ψ (w 0) (e (v,0)) = 0 := by
    intro v
    rw [← dw]
    exact DFunLike.congr_fun (de.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq eq)) v
  obtain ⟨L,hl⟩ := normal_projection e _ rad (fun x h => normal_kernel hd x
    (fun y => (hm x y).trans (h y)))
  obtain ⟨g,u,hg,gz,sg,si,dg,uz,du,stat,slice⟩ :=
    stationary_chart e sw dw hst hs L hl hw
  let c := fun v => lift (F.P i) (firstArg z.1 (g (v,0)))
  have near : ∀ᶠ v in 𝓝 0, (v,0) ∈ g.source :=
    (continuousAt_id.prodMk_nhds continuousAt_const).eventually (g.open_source.eventually_mem hg)
  have recov : ∀ᶠ v in 𝓝 0, P.inv (c v) = t + u v ∧
      P.inv (c v) ∈ P.U ∧ P.point z (P.inv (c v)) = c v := by
    filter_upwards [near] with v hv
    obtain ⟨ev,_,_,a,_,_,_,b,d⟩ := slice v hv
    unfold c
    rw [ev,a,b]
    exact ⟨rfl,d,rfl⟩
  refine ⟨g,J,H,hg,gz.trans wz,sg,si,stat,?_,?_,?_,recov.mono (fun _ h => h.2),
    hj,?_,?_,hd,coeff⟩
  · intro v hv
    obtain ⟨ev,s,_,a,b,d,o,_⟩ := slice v hv
    simp only [ev,a,b,s,d,o,and_self]
  · exact recov.self_of_nhds.1.trans (by rw [uz,add_zero])
  · exact (du.const_add t).congr_of_eventuallyEq (recov.mono fun _ h => h.1.symm)
  · rw [dg.fderiv]
    exact hvol
  · intro x y
    let T := ContinuousLinearMap.inr ℝ (E (l-n)) (E (2*n+F.N i+F.N j))
    have ht : T 0 = 0 := map_zero T
    have s := sg.contDiffAt (g.open_source.mem_nhds hg)
    have ss : ContDiffAt ℝ ∞ (g ∘ T) 0 :=
      (show ContDiffAt ℝ ∞ g (T 0) by rw [ht]; exact s).comp 0 T.contDiff.contDiffAt
    have d : HasFDerivAt (g ∘ T) (e.toContinuousLinearMap.comp T) 0 :=
      (show HasFDerivAt g e.toContinuousLinearMap (T 0) by rw [ht]; exact dg).comp 0 T.hasFDerivAt
    have eq0 : (g ∘ T) 0 = w 0 := by rw [Function.comp_apply,ht,gz]
    have h := critical_pullback (ψ := ψ) ss (eq0.symm ▸ hs.self_of_nhds)
      (eq0.symm ▸ hst.self_of_nhds) x y
    rw [eq0,d.fderiv] at h
    exact (hm x y).trans h.symm

/-- The common base and covector variation on the lifted relation determine
the Hessian pairing with every infinitesimal critical sheet. -/
lemma sheet_jet (R : Patch Y X N) {q : Space l n N} {p : Param l n}
    (a : Param l n → Space l n N) (g : Param l n → Rel l n)
    (ha : a p = q) (sa : ContDiffAt ℝ ∞ a p) (sg : ContDiffAt ℝ ∞ g p)
    (hn : ∀ᶠ u in 𝓝 p, a u ∈ criticalSet R.Ω R.φ ∧ lift R (a u) = g u)
    (v : Param l n) :
    (fderiv ℝ a p v).1 = ((fderiv ℝ g p v).1.1,(fderiv ℝ g p v).2.1) ∧
    ∀ w, hess R.φ q (fderiv ℝ a p v) w =
      (fderiv ℝ g p v).1.2 w.1.1 - (fderiv ℝ g p v).2.2 w.1.2 := by
  subst q
  have da := (sa.differentiableAt (by simp)).hasFDerivAt
  have dg := (sg.differentiableAt (by simp)).hasFDerivAt
  constructor
  · have he : (fun u => (a u).1) =ᶠ[𝓝 p] fun u => ((g u).1.1,(g u).2.1) := by
      filter_upwards [hn] with u hu
      rw [← hu.2]
      rfl
    exact DFunLike.congr_fun (da.fst.unique ((dg.fst.fst.prodMk dg.snd.fst).congr_of_eventuallyEq he)) v
  · intro w
    have s := R.rep.2.1.1.2.1.contDiffAt (R.rep.2.1.1.1.1.mem_nhds hn.self_of_nhds.1.1)
    have d := ((s.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have eq : (fun u => fderiv ℝ R.φ (a u) w) =ᶠ[𝓝 p]
        fun u => (g u).1.2 w.1.1 - (g u).2.2 w.1.2 := by
      filter_upwards [hn] with u hu
      rw [← hu.2]
      exact (critical_formula R hu.1 w).2
    have d₁ := (d.comp p da).clm_apply (hasFDerivAt_const w p)
    have d₂ := (dg.fst.snd.clm_apply (hasFDerivAt_const w.1.1 p)).sub
      (dg.snd.snd.clm_apply (hasFDerivAt_const w.1.2 p))
    simpa [hess] using DFunLike.congr_fun (d₁.unique (d₂.congr_of_eventuallyEq eq)) v

def basePart (c : Rel l n) : E l × E n := (c.1.1,c.2.1)
def covPart (c : Rel l n) : (E l × E n) →L[ℝ] ℝ := c.1.2.coprod (-c.2.2)

/-- Elimination in the original base coordinates. The second summand
depends only on the variation of the relation and the prescribed base,
so it cancels when two phase descriptions are compared. -/
lemma eliminate_sheet {B : AN15.Form (Space l n N)}
    (hs : ∀ x y, B x y = B y x) {c : Rel l n} {u : Space l n N}
    (hu : u.1 = basePart c) (hb : ∀ w, B u w = covPart c w.1)
    (b δ : E l × E n) (η : E N) :
    B (b+δ,η) (b+δ,η) - 2 * covPart c δ =
      B (b+δ-basePart c,η-u.2) (b+δ-basePart c,η-u.2) +
        (2 * covPart c b - covPart c (basePart c)) := by
  have eq : (b+δ-basePart c,η-u.2) = (b+δ,η) - u := by rw [← hu]; rfl
  simp only [eq,map_sub,sub_apply,
    hs (b+δ,η) u,hb,hu,map_add]
  ring

lemma projection_jet (A : SplitBase l n) (g : Param l n → Rel l n)
    {p : Param l n} (sg : ContDiffAt ℝ ∞ g p) (v : Param l n) :
    fderiv ℝ (project A ∘ g) p v = project A (fderiv ℝ g p v) := by
  let L : Rel l n →ₗ[ℝ] E A.i × E A.k :=
    { toFun := project A
      map_add' := by
        intro x y
        apply Prod.ext
        · change (A.B.symm (basePart x + basePart y)).1 = _
          rw [map_add]
          rfl
        · ext j
          change (project A (x+y)).2 j = (project A x).2 j + (project A y).2 j
          simp only [project,dual_coord,ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coprod_apply,neg_apply]
          simp
          ring
      map_smul' := by
        intro a x
        apply Prod.ext
        · change (A.B.symm (a • basePart x)).1 = _
          rw [map_smul]
          rfl
        · ext j
          change (project A (a • x)).2 j = a * (project A x).2 j
          simp only [project,dual_coord,ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coprod_apply,neg_apply]
          simp
          ring }
  exact DFunLike.congr_fun (L.toContinuousLinearMap.hasFDerivAt.comp p
    (sg.differentiableAt (by simp)).hasFDerivAt).fderiv v

lemma mixed_tangent (hl : n ≤ l) {P : Piece l n} (hp : Piece.Valid F P z C)
    {t} (ht : t ∈ P.U) :
    ∃ G : Param l n ≃L[ℝ] E P.A.i × E P.A.k,
      ∀ v, G v = project P.A (fderiv ℝ P.g (z,t) v) := by
  have sg := (hp.chart t ht).1
  let a := project P.A ∘ P.g
  have sa := (project_smooth P.A).contDiffAt.comp (z,t) sg
  have dim : Module.finrank ℝ (Param l n) = Module.finrank ℝ (E P.A.i × E P.A.k) := by
    rw [P.A.B.toLinearEquiv.finrank_eq]
    simp only [Param,E,Module.finrank_prod,finrank_euclideanSpace_fin]
    omega
  obtain ⟨b,sb,lb,rb⟩ := inverse_of_volume dim (hp.positive t ht) sa (hp.jacobian t ht)
  have d := (sa.differentiableAt (by simp)).hasFDerivAt
  have db := (sb.differentiableAt (by simp)).hasFDerivAt
  have e := (db.comp (z,t) d).unique ((hasFDerivAt_id _).congr_of_eventuallyEq lb)
  have inj : Function.Injective (fderiv ℝ a (z,t)) :=
    (show Function.LeftInverse (fderiv ℝ b (a (z,t))) (fderiv ℝ a (z,t)) from
      fun v => DFunLike.congr_fun e v).injective
  let L := (fderiv ℝ a (z,t)).toLinearMap
  have surj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
  exact ⟨(LinearEquiv.ofBijective L ⟨inj,surj⟩).toContinuousLinearEquiv,
    projection_jet P.A P.g sg⟩

def mixedBase (A : SplitBase l n) (b : E l × E n) (τ : E A.k) : E A.i × E A.k :=
  ((A.B.symm b).1,τ)

def jAxis (A : SplitBase l n) (δ : E A.k) := A.B (0,δ)

lemma mixed_base_eq (A : SplitBase l n) (b : E l × E n) (τ : E A.k)
    (c : Rel l n) (hc : project A c = mixedBase A b τ) (δ : E A.k) :
    b + jAxis A δ - basePart c =
      jAxis A ((A.B.symm b).2 + δ - (A.B.symm (basePart c)).2) ∧
    covPart c (jAxis A δ) = inner ℝ τ δ := by
  have h₁ : (A.B.symm (basePart c)).1 = (A.B.symm b).1 := by exact (congrArg Prod.fst hc : (project A c).1 = (mixedBase A b τ).1)
  constructor
  · apply A.B.symm.injective
    rw [map_sub,map_add,jAxis,jAxis,A.B.symm_apply_apply,A.B.symm_apply_apply]
    exact Prod.ext (by simp [h₁]) rfl
  · have h₂ : (InnerProductSpace.toDual ℝ (E A.k)).symm
        (((covPart c).comp A.B.toContinuousLinearMap).comp
          (ContinuousLinearMap.inr ℝ (E A.i) (E A.k))) = τ := congrArg Prod.snd hc
    rw [← h₂,InnerProductSpace.toDual_symm_apply]
    rfl

/-- Every branch admits a lift of the common mixed tangent coordinates,
and elimination of its mixed variables leaves the same quadratic term. -/
theorem branch_reduction {m : ℝ} (h : Hyp F C m) {P : Piece l n}
    (hp : Piece.Valid F P z C) {t} (ht : t ∈ P.U) {i : Fin r} {q}
    (hq : q ∈ branches F (P.point z t) i)
    (G : Param l n ≃L[ℝ] E P.A.i × E P.A.k)
    (hg : ∀ v, G v = project P.A (fderiv ℝ P.g (z,t) v)) :
    let B := hess (F.P i).φ q
    let A := P.A
    ∃ T : Param l n →L[ℝ] Space l n (F.N i),
      (∀ v, (T v).1 = basePart (fderiv ℝ P.g (z,t) v)) ∧
      (∀ v w, B (T v) w = covPart (fderiv ℝ P.g (z,t) v) w.1) ∧
      ∀ (b : E l × E n) (τ δ : E A.k) (η : E (F.N i)),
        let v := G.symm (mixedBase A b τ)
        let c := fderiv ℝ P.g (z,t) v
        let r := (jAxis A ((A.B.symm b).2 + δ - (A.B.symm (basePart c)).2),η-(T v).2)
        B (b+jAxis A δ,η) (b+jAxis A δ,η) - 2 * inner ℝ τ δ =
          B r r + (2 * covPart c b - covPart c (basePart c)) := by
  intro B A
  obtain ⟨a,ha,sa,hgerm,hn,_⟩ := adapted_sheet h hp ht hq
  let f := fun p => a (p,0)
  have sf : ContDiffAt ℝ ∞ f (z,t) := sa.comp (z,t) (contDiffAt_id.prodMk contDiffAt_const)
  have near : ∀ᶠ p in 𝓝 (z,t), f p ∈ criticalSet (F.P i).Ω (F.P i).φ ∧
      lift (F.P i) (f p) = P.g p := by
    have hc : ContinuousAt (fun p : Param l n => (p,(0 : E (F.N i)))) (z,t) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hc.eventually hn,hgerm] with p hu hv
    exact ⟨⟨hu.1,hu.2.2⟩,hv⟩
  let T := fderiv ℝ f (z,t)
  have jet := sheet_jet (F.P i) f P.g ha sf (hp.chart t ht).1 near
  have eq (v w) : B (T v) w = covPart (fderiv ℝ P.g (z,t) v) w.1 := by
    rw [show B (T v) w = _ from (jet v).2 w,sub_eq_add_neg]
    rfl
  refine ⟨T,fun v => (jet v).1,eq,?_⟩
  intro b τ δ η v c r
  have hc : project A c = mixedBase A b τ := (hg v).symm.trans (G.apply_symm_apply _)
  have sm := (F.P i).rep.2.1.1.2.1.contDiffAt ((F.P i).rep.2.1.1.1.1.mem_nhds hq.1.1.1)
  have sym : ∀ x y, B x y = B y x := sm.isSymmSndFDerivAt (by simp)
  obtain ⟨e₁,e₂⟩ := mixed_base_eq A b τ c hc δ
  have e := eliminate_sheet (c := c) sym (jet v).1 (eq v) b (jAxis A δ) η
  rw [e₁,e₂] at e
  exact e

lemma transition_product {i k d : ℕ} (φ : Space i k N → ℝ) (q : Space i k N)
    (ψ : Space i k M → ℝ) (q' : Space i k M)
    (H₀ : Matrix (Fin d) (Fin d) ℝ) (J D : ℝ)
    (hs : hessianSignature H₀ = sig (H ψ q') - sig (H φ q))
    (hj : J / Real.sqrt |H₀.det| =
      D * Real.sqrt (density φ q) * Real.sqrt (density ψ q')) (a b : ℂ) :
    ↑J * Complex.exp (Complex.I * π * ↑(hessianSignature H₀) / 4) * star a * b /
        ↑(Real.sqrt |H₀.det|) =
      ↑D * star (Conversion.transition φ q a) * Conversion.transition ψ q' b := by
  have hc : (J : ℂ) / ↑(Real.sqrt |H₀.det|) =
      ↑D * ↑(Real.sqrt (density φ q)) * ↑(Real.sqrt (density ψ q')) := by
    exact_mod_cast hj
  rw [hs,Int.cast_sub,show Complex.I * π * (↑(sig (H ψ q')) - ↑(sig (H φ q))) / 4 =
    -(Complex.I * π * ↑(sig (H φ q)) / 4) +
      Complex.I * π * ↑(sig (H ψ q')) / 4 by ring,Complex.exp_add]
  simp only [Conversion.transition,star_mul,Complex.star_def,← Complex.exp_conj,map_div₀,
    map_mul,Complex.conj_I,Complex.conj_ofReal,map_intCast,map_ofNat]
  simp only [neg_mul,neg_div]
  linear_combination (Complex.exp (-(Complex.I * π * ↑(sig (H φ q)) / 4)) *
    Complex.exp (Complex.I * π * ↑(sig (H ψ q')) / 4) * (starRingEnd ℂ a) * b) * hc

lemma cross_hess (R : Patch Y X N) (S : Patch Y X M)
    {w : Cross l n N M} (hr : firstArg z.1 w ∈ R.Ω) (hs : secondArg w ∈ S.Ω)
    (x y : Cross l n N M) :
    hess (crossPhase R S z) w x y =
      hess S.φ (secondArg w) (secondArg x) (secondArg y) -
      hess R.φ (firstArg z.1 w) (firstArg 0 x) (firstArg 0 y) := by
  let u := ContinuousLinearMap.fst ℝ (U l N) (V n M)
  let v := ContinuousLinearMap.snd ℝ (U l N) (V n M)
  let a := (ContinuousLinearMap.fst ℝ (E l) (E N)).comp u
  let b := (ContinuousLinearMap.fst ℝ (E n) (E M)).comp v
  let A : Cross l n N M →L[ℝ] Space l n N :=
    (a.prod 0).prod ((ContinuousLinearMap.snd ℝ (E l) (E N)).comp u)
  let D : Cross l n N M →L[ℝ] Space l n M :=
    (a.prod b).prod ((ContinuousLinearMap.snd ℝ (E n) (E M)).comp v)
  let L := (object z).2.comp b
  have da (p : Cross l n N M) : HasFDerivAt (firstArg z.1) A p := by
    have d := hasFDerivAt_id (𝕜 := ℝ) p
    exact (d.fst.fst.prodMk (hasFDerivAt_const z.1 p)).prodMk d.fst.snd
  have db (p : Cross l n N M) : HasFDerivAt secondArg D p := D.hasFDerivAt
  have dl (p : Cross l n N M) : HasFDerivAt (fun v => (object z).2 (v.2.1-z.1)) L p :=
    (object z).2.hasFDerivAt.comp p (b.hasFDerivAt.sub_const z.1)
  have sr := R.rep.2.1.1.2.1.contDiffAt (R.rep.2.1.1.1.1.mem_nhds hr)
  have ss := S.rep.2.1.1.2.1.contDiffAt (S.rep.2.1.1.1.1.mem_nhds hs)
  have dr := ((sr.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have ds := ((ss.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h₁ := (A.precomp ℝ).hasFDerivAt.comp w (dr.comp w (da w))
  have h₂ := (D.precomp ℝ).hasFDerivAt.comp w (ds.comp w (db w))
  have eq : fderiv ℝ (crossPhase R S z) =ᶠ[𝓝 w] fun p =>
      (fderiv ℝ S.φ (secondArg p)).comp D -
      (fderiv ℝ R.φ (firstArg z.1 p)).comp A + L := by
    filter_upwards [(da w).continuousAt.eventually (R.rep.2.1.1.1.1.eventually_mem hr),
      (db w).continuousAt.eventually (S.rep.2.1.1.1.1.eventually_mem hs)] with p hp hq
    have s := S.rep.2.1.1.2.1.contDiffAt (S.rep.2.1.1.1.1.mem_nhds hq)
    have r := R.rep.2.1.1.2.1.contDiffAt (R.rep.2.1.1.1.1.mem_nhds hp)
    exact ((((s.differentiableAt (by simp)).hasFDerivAt.comp p (db p)).sub
      ((r.differentiableAt (by simp)).hasFDerivAt.comp p (da p))).add (dl p)).fderiv
  unfold hess
  rw [(((h₂.sub h₁).add_const L).congr_of_eventuallyEq eq).fderiv]
  rfl

variable {k : ℕ}

section Rearrange
variable {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

def flipLast (A B D : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D] :
    ((A × B) × D) ≃L[ℝ] ((A × D) × B) :=
  (ContinuousLinearEquiv.prodAssoc ℝ A B D).trans
    (((ContinuousLinearEquiv.refl ℝ A).prodCongr (ContinuousLinearEquiv.prodComm ℝ B D)).trans
      (ContinuousLinearEquiv.prodAssoc ℝ A D B).symm)

lemma flip_volume [MeasureSpace A] [MeasureSpace B] [MeasureSpace D]
    [SFinite (volume : Measure A)] [SFinite (volume : Measure B)] [SFinite (volume : Measure D)] :
    MeasurePreserving (flipLast A B D) := by
  have h : MeasurePreserving (MeasurableEquiv.prodAssoc : (A × D) × B ≃ᵐ A × D × B) :=
    volume_preserving_prodAssoc
  exact h.symm.comp (((MeasurePreserving.id volume).prod
    Measure.measurePreserving_swap).comp volume_preserving_prodAssoc)

lemma shear_volume [MeasureSpace A] [MeasureSpace B] [BorelSpace A] [BorelSpace B]
    [SecondCountableTopology A] [SecondCountableTopology B]
    [SFinite (volume : Measure A)] [SFinite (volume : Measure B)]
    [Measure.IsAddRightInvariant (volume : Measure B)] (u : A →L[ℝ] B) :
    MeasurePreserving ((ContinuousLinearEquiv.refl ℝ A).skewProd
      (ContinuousLinearEquiv.refl ℝ B) u) := by
  exact (MeasurePreserving.id volume).skew_product (g := fun x y => y + u x)
    (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ fun x => (measurePreserving_add_right volume (u x)).map_eq)
end Rearrange

abbrev Retained (l n N : ℕ) := U l N × E n
abbrev FourierPair (k : ℕ) := E k × E k
abbrev Residual (k M : ℕ) := E k × E M

def groupInputs (l n N M k : ℕ) :
    (Cross l n N M × FourierPair k) ≃L[ℝ] ((Retained l n N × Residual k M) × E k) :=
  let a := (ContinuousLinearEquiv.prodAssoc ℝ (U l N) (E n) (E M)).symm
  let b := (ContinuousLinearEquiv.prodAssoc ℝ (Retained l n N × E M) (E k) (E k)).symm
  let c := (flipLast (Retained l n N) (E M) (E k)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ _ _ _)
  ((a.prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans b).trans
    (c.prodCongr (ContinuousLinearEquiv.refl ℝ _))

lemma groupInputs_volume : MeasurePreserving (groupInputs l n N M k) := by
  have ha : MeasurePreserving (MeasurableEquiv.prodAssoc :
      (Retained l n N × E M) ≃ᵐ Cross l n N M) := volume_preserving_prodAssoc
  have hb : MeasurePreserving (MeasurableEquiv.prodAssoc :
      ((Retained l n N × E M) × E k) × E k ≃ᵐ (Retained l n N × E M) × FourierPair k) :=
    volume_preserving_prodAssoc
  have hc := volume_preserving_prodAssoc.comp
    (flip_volume (A := Retained l n N) (B := E M) (D := E k))
  exact (hc.prod (MeasurePreserving.id volume)).comp
    (hb.symm.comp (ha.symm.prod (MeasurePreserving.id volume)))

def retainedBase (x : Retained l n N) : E l × E n := (x.1.1,x.2)

def insertJ (A : SplitBase l n) (M : ℕ) : E A.k →L[ℝ] Space l n M :=
  (ContinuousLinearMap.inl ℝ (E l × E n) (E M)).comp
    (A.B.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (E A.i) (E A.k)))

def shiftCovector (A : SplitBase l n) (B : Form (Space l n M)) (N : ℕ) :
    (Retained l n N × Residual A.k M) →L[ℝ] E A.k :=
  let L : (Retained l n N × Residual A.k M) →ₗ[ℝ] Space l n M :=
    { toFun := fun p => (retainedBase p.1,p.2.2) + (2:ℝ)⁻¹ • insertJ A M p.2.1
      map_add' := by
        intro x y
        simp only [Prod.snd_add,Prod.fst_add,map_add,smul_add]
        rw [show (retainedBase (x.1+y.1),x.2.2+y.2.2) =
          (retainedBase x.1,x.2.2) + (retainedBase y.1,y.2.2) from rfl]
        abel
      map_smul' := by
        intro a x
        change (a • (retainedBase x.1,x.2.2)) + (2:ℝ)⁻¹ • insertJ A M (a • x.2.1) =
          a • ((retainedBase x.1,x.2.2) + (2:ℝ)⁻¹ • insertJ A M x.2.1)
        rw [map_smul,smul_add,smul_comm] }
  (InnerProductSpace.toDual ℝ (E A.k)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((insertJ A M).precomp ℝ).comp (B.comp L.toContinuousLinearMap))

lemma shift_pairing (A : SplitBase l n) (B : Form (Space l n M)) (x : Retained l n N)
    (δ : E A.k) (η : E M) (y : E A.k) :
    inner ℝ (shiftCovector A B N (x,δ,η)) y =
      B (retainedBase x,η) (jAxis A y,0) + (2:ℝ)⁻¹ * B (jAxis A δ,0) (jAxis A y,0) := by
  change inner ℝ ((InnerProductSpace.toDual ℝ (E A.k)).symm
    ((B ((retainedBase x,η) + (2:ℝ)⁻¹ • insertJ A M δ)).comp (insertJ A M))) y = _
  rw [InnerProductSpace.toDual_symm_apply,ContinuousLinearMap.comp_apply,map_add,map_smul]
  rfl

lemma hyperbolic_identity (A : SplitBase l n) (B : Form (Space l n M))
    (sym : ∀ x y, B x y = B y x) (x : Retained l n N)
    (δ ρ : E A.k) (η : E M) :
    let b := retainedBase x
    B (b+jAxis A δ,η) (b+jAxis A δ,η) -
      2 * inner ℝ (ρ + shiftCovector A B N (x,δ,η)) δ =
      B (b,η) (b,η) - 2 * inner ℝ ρ δ := by
  intro b
  rw [inner_add_left,shift_pairing,show (b+jAxis A δ,η) = (b,η) + (jAxis A δ,0) by simp]
  simp only [b,map_add,add_apply,sym (jAxis A δ,0) (retainedBase x,η)]
  ring

def shiftResidual (A : SplitBase l n) (G : Param l n ≃L[ℝ] E A.i × E A.k)
    (T : Param l n →L[ℝ] Space l n M) (N : ℕ) :
    (Retained l n N × E A.k) →L[ℝ] Residual A.k M :=
  let L : (Retained l n N × E A.k) →ₗ[ℝ] Residual A.k M :=
    { toFun := fun p =>
        let b := retainedBase p.1
        let u := T (G.symm (mixedBase A b p.2))
        ((A.B.symm b).2 - (A.B.symm u.1).2,-u.2)
      map_add' := by
        intro x y
        have e : retainedBase (x+y).1 = retainedBase x.1 + retainedBase y.1 := rfl
        have h : mixedBase A (retainedBase (x+y).1) (x+y).2 =
            mixedBase A (retainedBase x.1) x.2 + mixedBase A (retainedBase y.1) y.2 := by
          unfold mixedBase
          rw [e,map_add]; rfl
        simp only [h]
        simp only [e]
        simp only [map_add,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk]
        congr 1 <;> abel
      map_smul' := by
        intro a x
        have e : retainedBase (a • x).1 = a • retainedBase x.1 := rfl
        have h : mixedBase A (retainedBase (a • x).1) (a • x).2 =
            a • mixedBase A (retainedBase x.1) x.2 := by
          unfold mixedBase
          rw [e,map_smul]; rfl
        simp only [h]
        simp only [e]
        simp only [map_smul,RingHom.id_apply]
        apply Prod.ext <;> simp [smul_sub] }
  L.toContinuousLinearMap

def reduceEquiv (A : SplitBase l n) (G : Param l n ≃L[ℝ] E A.i × E A.k)
    (T : Param l n →L[ℝ] Space l n M) (B : Form (Space l n M)) (N : ℕ) :
    (Cross l n N M × FourierPair A.k) ≃L[ℝ] ((Retained l n N × E A.k) × Residual A.k M) :=
  let s := (ContinuousLinearEquiv.refl ℝ _).skewProd (ContinuousLinearEquiv.refl ℝ _)
    (shiftCovector A B N)
  let r := (ContinuousLinearEquiv.refl ℝ _).skewProd (ContinuousLinearEquiv.refl ℝ _)
    (shiftResidual A G T N)
  (((groupInputs l n N M A.k).trans s).trans (flipLast _ _ _)).trans r

lemma reduce_volume (A : SplitBase l n) (G : Param l n ≃L[ℝ] E A.i × E A.k)
    (T : Param l n →L[ℝ] Space l n M) (B : Form (Space l n M)) :
    MeasurePreserving (reduceEquiv A G T B N) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Residual A.k M)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  exact (shear_volume (shiftResidual A G T N)).comp
    (flip_volume.comp ((shear_volume (shiftCovector A B N)).comp groupInputs_volume))

lemma reduce_apply (A : SplitBase l n) (G : Param l n ≃L[ℝ] E A.i × E A.k)
    (T : Param l n →L[ℝ] Space l n M) (B : Form (Space l n M))
    (x : Retained l n N) (η : E M) (δ ρ : E A.k) :
    let b := retainedBase x
    let τ := ρ + shiftCovector A B N (x,δ,η)
    let u := T (G.symm (mixedBase A b τ))
    reduceEquiv A G T B N ((x.1,x.2,η),δ,ρ) =
      ((x,τ),(A.B.symm b).2 + δ - (A.B.symm u.1).2,η - u.2) := by
  intro b τ u
  change ((x,τ),δ + ((A.B.symm b).2 - (A.B.symm u.1).2),η + -u.2) = _
  rw [sub_eq_add_neg η,← add_sub_assoc,add_comm δ]

lemma reduce_tangent (A : SplitBase l n) (G : Param l n ≃L[ℝ] E A.i × E A.k)
    (T : Param l n →L[ℝ] Space l n M) (B : Form (Space l n M))
    (v : Param l n) (c : Rel l n) (x : Retained l n N)
    (hg : G v = project A c) (ht : (T v).1 = basePart c)
    (hb : ∀ w, B (T v) w = covPart c w.1)
    (hx : retainedBase x = basePart c) :
    reduceEquiv A G T B N ((x.1,x.2,(T v).2),0) = ((x,(G v).2),0) := by
  have hm : project A c = mixedBase A (retainedBase x) (G v).2 := by rw [hg,hx]; rfl
  have e : 0 + shiftCovector A B N (x,0,(T v).2) = (G v).2 := by
    rw [zero_add]
    apply (InnerProductSpace.toDual ℝ (E A.k)).injective
    ext y
    rw [InnerProductSpace.toDual_apply_apply,shift_pairing,
      show (retainedBase x,(T v).2) = T v by rw [hx,← ht],hb]
    have eq := (mixed_base_eq A _ _ _ hm y).2
    rw [show (jAxis A 0,(0 : E M)) = 0 by simp [jAxis],map_zero]
    simpa using eq
  change reduceEquiv A G T B N ((x.1,x.2,(T v).2),0,0) = _
  rw [reduce_apply]
  simp only [e,← hm,← hg,ContinuousLinearEquiv.symm_apply_apply]
  simp only [ht,hx,add_zero,sub_self]
  rfl

def mixedQuad (A : SplitBase l n) (B : Form (Space l n M)) (r : Residual A.k M) :=
  B (jAxis A r.1,r.2) (jAxis A r.1,r.2)

def fourierQuad (p : FourierPair k) := -2 * inner ℝ p.2 p.1

def differenceQuad (L : Form (Space l n N)) (B : Form (Space l n M))
    (w : Cross l n N M) :=
  B (secondArg w) (secondArg w) - L (firstArg 0 w) (firstArg 0 w)

def reducedQuad (A : SplitBase l n) (G : Param l n ≃L[ℝ] E A.i × E A.k)
    (g : Param l n →L[ℝ] Rel l n) (L : Form (Space l n N))
    (p : Retained l n N × E A.k) :=
  let b := retainedBase p.1
  let c := g (G.symm (mixedBase A b p.2))
  let u := ((p.1.1.1,(0 : E n)),p.1.1.2)
  2 * covPart c b - covPart c (basePart c) - L u u

lemma reduce_quadratic (A : SplitBase l n) (G : Param l n ≃L[ℝ] E A.i × E A.k)
    (g : Param l n →L[ℝ] Rel l n) (L : Form (Space l n N))
    (T : Param l n →L[ℝ] Space l n M) (B : Form (Space l n M))
    (sym : ∀ x y, B x y = B y x)
    (hg : ∀ v, G v = project A (g v)) (ht : ∀ v, (T v).1 = basePart (g v))
    (hb : ∀ v w, B (T v) w = covPart (g v) w.1)
    (p : Cross l n N M × FourierPair A.k) :
    let a := reduceEquiv A G T B N p
    differenceQuad L B p.1 + fourierQuad p.2 =
      reducedQuad A G g L a.1 + mixedQuad A B a.2 := by
  obtain ⟨⟨u,x,η⟩,δ,ρ⟩ := p
  let X := (u,x)
  let b := retainedBase X
  let τ := ρ + shiftCovector A B N (X,δ,η)
  let v := G.symm (mixedBase A b τ)
  let c := g v
  let r := ((A.B.symm b).2 + δ - (A.B.symm (basePart c)).2,η - (T v).2)
  have hc : project A c = mixedBase A b τ := (hg v).symm.trans (G.apply_symm_apply _)
  obtain ⟨eq₁,eq₂⟩ := mixed_base_eq A b τ c hc δ
  have h := eliminate_sheet (c := c) sym (ht v) (hb v) b (jAxis A δ) η
  rw [eq₁,eq₂] at h
  have a : reduceEquiv A G T B N ((u,x,η),δ,ρ) = ((X,τ),r) := by
    have e := reduce_apply A G T B X η δ ρ
    dsimp only at e
    rw [ht] at e
    exact e
  dsimp only
  rw [a]
  let lft := L ((u.1,0),u.2) ((u.1,0),u.2)
  change B (b,η) (b,η) - lft + -2 * inner ℝ ρ δ =
    2 * covPart c b - covPart c (basePart c) - lft +
      B (jAxis A r.1,r.2) (jAxis A r.1,r.2)
  have e : B (b,η) (b,η) - 2 * inner ℝ ρ δ =
      B (jAxis A r.1,r.2) (jAxis A r.1,r.2) +
        (2 * covPart c b - covPart c (basePart c)) :=
    (hyperbolic_identity A B sym X δ ρ η).symm.trans h
  linarith only [e]

lemma inverse_preserving {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasureSpace A] [MeasureSpace B]
    [BorelSpace A] [BorelSpace B] {e : A ≃L[ℝ] B} (h : MeasurePreserving e) :
    MeasurePreserving e.symm := by
  refine ⟨e.symm.continuous.measurable,?_⟩
  rw [← h.map_eq,Measure.map_map e.symm.continuous.measurable h.measurable]
  simp

abbrev Stabilized (l n N M k D : ℕ) :=
  (Cross l n N M × FourierPair k) × Residual k D

def sumQuad (L : Form (Space l n N)) (B : Form (Space l n M))
    (A : SplitBase l n) {D : ℕ} (H : Form (Space l n D))
    (x : Stabilized l n N M A.k D) :=
  differenceQuad L B x.1.1 + fourierQuad x.1.2 + mixedQuad A H x.2

/-- Exchange two regular mixed blocks. The comparison fixes the retained
coordinates and preserves the fiber parameter, even for unequal dimensions. -/
theorem stable_comparison {D : ℕ} (A : SplitBase l n)
    (G : Param l n ≃L[ℝ] E A.i × E A.k) (g : Param l n →L[ℝ] Rel l n)
    (L : Form (Space l n N))
    (T : Param l n →L[ℝ] Space l n M) (B : Form (Space l n M))
    (S : Param l n →L[ℝ] Space l n D) (H : Form (Space l n D))
    (hg : ∀ v, G v = project A (g v))
    (sym : ∀ x y, B x y = B y x)
    (ht : ∀ v, (T v).1 = basePart (g v))
    (hb : ∀ v w, B (T v) w = covPart (g v) w.1)
    (sym' : ∀ x y, H x y = H y x)
    (hs : ∀ v, (S v).1 = basePart (g v))
    (hh : ∀ v w, H (S v) w = covPart (g v) w.1) :
    ∃ e : Stabilized l n N M A.k D ≃L[ℝ] Stabilized l n N D A.k M,
      MeasurePreserving e ∧
      (∀ p, sumQuad L B A H p = sumQuad L H A B (e p)) ∧
      ∀ (v : Param l n) (x : Retained l n N), retainedBase x = basePart (g v) →
        e (((x.1,x.2,(T v).2),0),0) = (((x.1,x.2,(S v).2),0),0) := by
  let a := reduceEquiv A G T B N
  let b := reduceEquiv A G S H N
  let e := ((a.prodCongr (ContinuousLinearEquiv.refl ℝ (Residual A.k D))).trans
    (flipLast _ _ _)).trans (b.symm.prodCongr (ContinuousLinearEquiv.refl ℝ (Residual A.k M)))
  have va : MeasurePreserving a := reduce_volume A G T B
  have vb : MeasurePreserving b := reduce_volume A G S H
  refine ⟨e,?_,?_,?_⟩
  · exact ((inverse_preserving vb).prod (MeasurePreserving.id volume)).comp
      (flip_volume.comp (va.prod (MeasurePreserving.id volume)))
  · rintro ⟨p,r⟩
    have eq := reduce_quadratic A G g L T B sym hg ht hb p
    have eq' := reduce_quadratic A G g L S H sym' hg hs hh (b.symm ((a p).1,r))
    change differenceQuad L H _ + _ = reducedQuad _ _ _ _ (b _).1 + mixedQuad _ _ (b _).2 at eq'
    rw [b.apply_symm_apply] at eq'
    change differenceQuad L B p.1 + fourierQuad p.2 + mixedQuad A H r =
      differenceQuad L H (b.symm ((a p).1,r)).1 + fourierQuad (b.symm ((a p).1,r)).2 +
        mixedQuad A B (a p).2
    rw [eq,eq']
    exact add_right_comm _ _ _
  · intro v x hx
    have ea : a ((x.1,x.2,(T v).2),0) = ((x,(G v).2),0) :=
      reduce_tangent A G T B v _ x (hg v) (ht v) (hb v) hx
    have eb : b ((x.1,x.2,(S v).2),0) = ((x,(G v).2),0) :=
      reduce_tangent A G S H v _ x (hg v) (hs v) (hh v) hx
    let p := ((x.1,x.2,(T v).2),(0 : FourierPair A.k))
    change (b.symm ((a p).1,0),(a p).2) = _
    change a p = _ at ea
    rw [ea]
    exact Prod.ext (b.symm_apply_eq.mpr eb.symm) rfl

open private second from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BolkerSignature

lemma common_hessian {Ω : Set (Space l n N)} {φ : Space l n N → ℝ}
    (hp : IsPhase Ω φ) {q} (hq : q ∈ Ω) (ζ : E n →L[ℝ] ℝ) (x y : W l n N) :
    hess (mixedPhase φ q ζ) 0 x y =
      hess φ q (Bolker.left x.1 + Bolker.right x.2) (Bolker.left y.1 + Bolker.right y.2) -
      hess φ q (Bolker.left x.1) (Bolker.left y.1) := by
  have hf : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ φ p :=
    (hp.1.1.eventually_mem hq).mono fun _ h => hp.2.1.contDiffAt (hp.1.1.mem_nhds h)
  let C : W l n N →L[ℝ] Space l n N := Bolker.left.comp (ContinuousLinearMap.fst ℝ _ _)
  let R : W l n N →L[ℝ] Space l n N := Bolker.right.comp (ContinuousLinearMap.snd ℝ _ _)
  let L : W l n N →L[ℝ] ℝ := ζ.comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  unfold mixedPhase
  simp only [map_add ζ]
  exact second hf (C + R) C L (ζ q.1.2) x y

lemma hessian_cross {Ω : Set (Space l n N)} {φ : Space l n N → ℝ}
    (hφ : IsPhase Ω φ) {q} (hq : q ∈ Ω) (ζ : E n →L[ℝ] ℝ)
    (u : U l N) (v : V n N) :
    hess (mixedPhase φ q ζ) 0 (u,0) (0,v) = fiberMap φ q u v := by
  rw [common_hessian hφ hq]
  simp [fiberMap]

def sliceDir (l : ℕ) (v : V n N) : Param l n × E N := (((0,-v.1),0),v.2)

def sliceMap (a : Param l n × E N → Space l n N) (p : Param l n × E N) :
    V n N →ₗ[ℝ] U l N where
  toFun v := ((fderiv ℝ a p (sliceDir l v)).1.1,(fderiv ℝ a p (sliceDir l v)).2)
  map_add' u v := by
    rw [show sliceDir l (u+v) = sliceDir l u + sliceDir l v by simp [sliceDir,add_comm],map_add]
    rfl
  map_smul' s v := by
    rw [show sliceDir l (s • v) = s • sliceDir l v by simp [sliceDir],map_smul]
    rfl

lemma transverse_pairing (R : Patch Y X N)
    {a : Param l n × E N → Space l n N} {p : Param l n × E N}
    (hs : ContDiffAt ℝ ∞ a p)
    (ha : ∀ᶠ u in 𝓝 p, a u ∈ R.Ω ∧ (lift R (a u)).2 = object u.1.1 ∧
      ∀ i, phasePartial R.φ i (a u) = u.2 i)
    (v w : V n N) :
    fiberMap R.φ (a p) (sliceMap a p v) w =
      inner ℝ v.1 w.1 + inner ℝ v.2 w.2 := by
  have da := (hs.differentiableAt (by simp)).hasFDerivAt
  have eq : (fun x => (a x).1.2) =ᶠ[𝓝 p] fun x => x.1.1.1 :=
    ha.mono fun _ hx => congrArg Prod.fst hx.2.1
  have hx := DFunLike.congr_fun (da.fst.snd.unique
    ((hasFDerivAt_id (𝕜 := ℝ) p).fst.fst.fst.congr_of_eventuallyEq eq)) (sliceDir l v)
  change (fderiv ℝ a p (sliceDir l v)).1.2 = 0 at hx
  have he : Bolker.left (sliceMap a p v) = fderiv ℝ a p (sliceDir l v) := by
    exact Prod.ext (Prod.ext rfl hx.symm) rfl
  let G : Param l n × E N →ₗ[ℝ] ℝ :=
    { toFun := fun u => -inner ℝ u.1.1.2 w.1 + inner ℝ u.2 w.2
      map_add' := by intros; simp [inner_add_left]; ring
      map_smul' := by intros; simp [inner_smul_left]; ring }
  have ev : (fun u => fderiv ℝ R.φ (a u) (Bolker.right w)) =ᶠ[𝓝 p] G :=
    ha.mono fun u hu => phase_right R hu.1 hu.2.1 hu.2.2 w
  have dφ := (((R.rep.2.1.1.2.1.contDiffAt
    (R.rep.2.1.1.1.1.mem_nhds ha.self_of_nhds.1)).fderiv_right
      (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hd := (dφ.comp p da).clm_apply (hasFDerivAt_const (Bolker.right w) p)
  have hg : HasFDerivAt G G.toContinuousLinearMap p := G.toContinuousLinearMap.hasFDerivAt
  have h := DFunLike.congr_fun (hd.unique (hg.congr_of_eventuallyEq ev)) (sliceDir l v)
  change hess R.φ (a p) (Bolker.left (sliceMap a p v)) (Bolker.right w) = _
  rw [he]
  simpa [hess,G,sliceDir] using h


def transverse (S : V n N →ₗ[ℝ] U l N) : V n N × V n N →ₗ[ℝ] W l n N :=
  S.prodMap LinearMap.id

lemma normal_complement
    {Ω : Set (Space l n N)} {φ : Space l n N → ℝ}
    (hφ : NondegeneratePhase Ω φ) {q} (hq : q ∈ criticalSet Ω φ)
    (hi : Immersion φ q) (ζ : E n →L[ℝ] ℝ)
    {S : V n N →ₗ[ℝ] U l N}
    (hs : ∀ v w, fiberMap φ q (S v) w = inner ℝ v.1 w.1 + inner ℝ v.2 w.2) :
    Function.Injective (transverse S) ∧
    IsCompl (LinearMap.ker (hess (mixedPhase φ q ζ) 0).toLinearMap)
      (LinearMap.range (transverse S)) := by
  let K := LinearMap.ker (hess (mixedPhase φ q ζ) 0).toLinearMap
  obtain ⟨hk,hd,_⟩ := Bolker.signature hφ q hq hi ζ
  have zero (v : V n N × V n N) (hv : transverse S v ∈ K) : v = 0 := by
    obtain ⟨h2,h1⟩ := (hk _).mp hv
    change fiberMap φ q (S v.1) = 0 at h1
    have hh := hs v.1 v.1
    rw [h1,LinearMap.zero_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
    have a : ‖v.1.1‖ = 0 := by nlinarith [sq_nonneg ‖v.1.2‖]
    have b : ‖v.1.2‖ = 0 := by nlinarith [sq_nonneg ‖v.1.1‖]
    exact Prod.ext (Prod.ext (norm_eq_zero.mp a) (norm_eq_zero.mp b)) h2
  have inj : Function.Injective (transverse S) :=
    (injective_iff_map_eq_zero _).2 fun v hv => zero v (by rw [hv]; exact K.zero_mem)
  refine ⟨inj,(Submodule.isCompl_iff_disjoint K _ ?_).mpr ?_⟩
  · change Module.finrank ℝ K = l-n at hd
    rw [hd,LinearMap.finrank_range_of_inj inj]
    simp only [W,U,V,E,Module.finrank_prod,finrank_euclideanSpace_fin]
    omega
  · apply Submodule.disjoint_def.mpr
    rintro _ hv ⟨v,rfl⟩
    rw [zero v hv,map_zero]

abbrev NormalDim (n N : ℕ) := (n+N)+(n+N)
abbrev NormalIdx (n N : ℕ) := Idx n N ⊕ Idx n N

def indexNormal (n N : ℕ) : NormalIdx n N ≃ Fin (NormalDim n N) :=
  (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv

def vBasis (n N : ℕ) : Module.Basis (Idx n N) ℝ (V n N) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.prod (EuclideanSpace.basisFun (Fin N) ℝ).toBasis

lemma vBasis_inner (i j : Idx n N) :
    inner ℝ (vBasis n N i).1 (vBasis n N j).1 +
      inner ℝ (vBasis n N i).2 (vBasis n N j).2 = if i = j then 1 else 0 := by
  rcases i with i|i <;> rcases j with j|j <;>
    simp [vBasis,EuclideanSpace.inner_single_left,PiLp.single_apply]

def normalEquiv (n N : ℕ) : E (NormalDim n N) ≃ₗ[ℝ] V n N × V n N :=
  (EuclideanSpace.basisFun (Fin (NormalDim n N)) ℝ).toBasis.equiv
    ((vBasis n N).prod (vBasis n N)) (indexNormal n N).symm

lemma matrix_form {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {d : ℕ} (B : A →L[ℝ] A →L[ℝ] ℝ)
    (T : E d →ₗ[ℝ] A) (M : Matrix (Fin d) (Fin d) ℝ)
    (hm : ∀ i j, M i j = B (T (EuclideanSpace.single i 1)) (T (EuclideanSpace.single j 1)))
    (x y : E d) : dot x (M.toEuclideanLin y) = B (T x) (T y) := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x,
    ← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr y]
  rw [dot,PiLp.inner_apply,map_sum,map_sum,map_sum,sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply]
  change (∑ j, M i j * y j) * x i = _
  rw [Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hm,map_smul,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr,
    smul_apply,smul_eq_mul]
  ring

open Matrix in
lemma hermitian_of_form {d : ℕ} {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (B : Form A) (T : E d →ₗ[ℝ] A) (H : Matrix (Fin d) (Fin d) ℝ)
    (sym : ∀ x y, B x y = B y x)
    (h : ∀ x y, dot x (H.toEuclideanLin y) = B (T x) (T y)) : H.IsHermitian := by
  apply Matrix.isHermitian_iff_isSymm.mpr
  ext i j
  have he (i j : Fin d) : H i j =
      B (T (EuclideanSpace.single i 1)) (T (EuclideanSpace.single j 1)) := by
    rw [← h,dot,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
    change H i j = Pi.single i (1 : ℝ) ⬝ᵥ H *ᵥ Pi.single j (1 : ℝ)
    simp
  rw [transpose_apply,he,he,sym]

lemma normal_matrix
    {Ω : Set (Space l n N)} {φ : Space l n N → ℝ}
    (hφ : NondegeneratePhase Ω φ) {q} (hq : q ∈ criticalSet Ω φ)
    (hi : Immersion φ q) (ζ : E n →L[ℝ] ℝ)
    {S : V n N →ₗ[ℝ] U l N}
    (hs : ∀ v w, fiberMap φ q (S v) w = inner ℝ v.1 w.1 + inner ℝ v.2 w.2) :
    let T := (transverse S).comp (normalEquiv n N).toLinearMap
    let B := hess (mixedPhase φ q ζ) 0
    Function.Injective T ∧ IsCompl (LinearMap.ker B.toLinearMap) (LinearMap.range T) ∧
    ∃ M : Matrix (Fin (NormalDim n N)) (Fin (NormalDim n N)) ℝ,
      (∀ x y, dot x (M.toEuclideanLin y) = B (T x) (T y)) ∧
      Real.sqrt |M.det| = 1 ∧ hessianSignature M = 0 ∧ M.IsHermitian := by
  intro T B
  obtain ⟨inj,hc⟩ := normal_complement hφ hq hi ζ hs
  have it : Function.Injective T := inj.comp (normalEquiv n N).injective
  have ct : IsCompl (LinearMap.ker B.toLinearMap) (LinearMap.range T) := by
    unfold T
    rw [LinearMap.range_comp,LinearEquiv.range,Submodule.map_top]
    exact hc
  obtain ⟨_,_,_,iso,_,_,sig⟩ := Bolker.signature hφ q hq hi ζ
  let H : Matrix (Idx n N) (Idx n N) ℝ :=
    fun i j => B (0,vBasis n N i) (0,vBasis n N j)
  let M := Matrix.reindex (indexNormal n N) (indexNormal n N) (Matrix.fromBlocks 0 1 1 H)
  have sm := hφ.1.2.1.contDiffAt (hφ.1.1.1.mem_nhds hq.1)
  have sm' : ContDiffAt ℝ ∞ (mixedPhase φ q ζ) 0 := by
    unfold mixedPhase
    refine ((ContDiffAt.comp _ ?_ (contDiffAt_const.add
      ((Bolker.left.contDiff.contDiffAt.comp _ contDiffAt_fst).add
      (Bolker.right.contDiff.contDiffAt.comp _ contDiffAt_snd)))).sub
      (ContDiffAt.comp _ ?_ (contDiffAt_const.add
        (Bolker.left.contDiff.contDiffAt.comp _ contDiffAt_fst)))).sub
      (ζ.contDiff.contDiffAt.comp _ (contDiffAt_const.add contDiffAt_snd.fst))
    all_goals simpa using sm
  have symm (x y) : B x y = B y x := sm'.isSymmSndFDerivAt (by simp) _ _
  have cross (i j : Idx n N) :
      B (S (vBasis n N i),0) (0,vBasis n N j) = if i = j then 1 else 0 :=
    (hessian_cross hφ.1 hq.1 ζ _ _).trans ((hs _ _).trans (vBasis_inner i j))
  have basis (i : NormalIdx n N) :
      T (EuclideanSpace.single (indexNormal n N i) 1) =
        transverse S (((vBasis n N).prod (vBasis n N)) i) := by
    rw [← EuclideanSpace.basisFun_apply]
    change transverse S (normalEquiv n N ((EuclideanSpace.basisFun (Fin (NormalDim n N)) ℝ).toBasis (indexNormal n N i))) = _
    rw [normalEquiv,Module.Basis.equiv_apply,Equiv.symm_apply_apply]
  have hm : ∀ x y, dot x (M.toEuclideanLin y) = B (T x) (T y) := by
    apply matrix_form
    intro i j
    obtain ⟨i,rfl⟩ := (indexNormal n N).surjective i
    obtain ⟨j,rfl⟩ := (indexNormal n N).surjective j
    rw [basis,basis]
    rcases i with i|i <;> rcases j with j|j <;>
      simp [M,Matrix.reindex_apply,Matrix.fromBlocks,transverse,Matrix.one_apply,H]
    · exact (iso _ (by simp) _ (by simp)).symm
    · exact (cross _ _).symm
    · rw [symm,cross]; simp [eq_comm]
  refine ⟨it,ct,M,hm,?_,(sig T it ct M hm).2.1,hermitian_of_form B T M symm hm⟩
  unfold M
  rw [Matrix.det_reindex_self,adapted_hessian]

lemma normal_volume (n N : ℕ) : MeasurePreserving (normalEquiv n N) volume volume := by
  let b := (vBasis n N).prod (vBasis n N)
  let e := indexNormal n N
  have h (x : E (NormalDim n N)) (i : NormalIdx n N) :
      b.repr (normalEquiv n N x) i = x (e i) := by
    have eq : (b.reindex e).repr (normalEquiv n N x) =
        (EuclideanSpace.basisFun (Fin (NormalDim n N)) ℝ).toBasis.repr x := by
      unfold normalEquiv Module.Basis.equiv
      simp only [Equiv.symm_symm,LinearEquiv.trans_apply,b,e,LinearEquiv.apply_symm_apply]
    have hh := DFunLike.congr_fun eq (e i)
    rw [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply] at hh
    exact hh
  let f : (Idx n N → ℝ) → V n N := fun x =>
    (WithLp.toLp 2 (fun j => x (.inl j)),WithLp.toLp 2 (fun j => x (.inr j)))
  have hf : MeasurePreserving f volume volume :=
    ((PiLp.volume_preserving_toLp (Fin n)).prod
      (PiLp.volume_preserving_toLp (Fin N))).comp
        (volume_measurePreserving_sumPiEquivProdPi (fun _ : Idx n N => ℝ))
  have he : MeasurePreserving (fun x : E (NormalDim n N) => fun i => x (e i)) volume volume :=
    (volume_preserving_arrowCongr' e.symm (MeasurableEquiv.refl ℝ)
      (MeasurePreserving.id volume)).comp (PiLp.volume_preserving_ofLp _)
  have eq : ⇑(normalEquiv n N) =
      (fun x : E (NormalDim n N) =>
        (f (fun i => x (e (.inl i))),f (fun i => x (e (.inr i))))) := by
    funext x
    apply Prod.ext <;> apply Prod.ext <;> ext i
    · exact h x (.inl (.inl i))
    · exact h x (.inl (.inr i))
    · exact h x (.inr (.inl i))
    · exact h x (.inr (.inr i))
  rw [eq]
  exact (hf.prod hf).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : NormalIdx n N => ℝ)).comp he)


def stationDir (l : ℕ) (u : E (l-n) × E (NormalDim n N)) :
    SliceParams l n N × V n N :=
  let w := normalEquiv n N u.2
  ((-w.1.1,u.1,w.1.2),w.2)

lemma stationDir_volume (l n N : ℕ) :
    MeasurePreserving (stationDir (n := n) (N := N) l) volume volume := by
  have h₀ : MeasurePreserving (fun u : E (l-n) × V n N => (-u.2.1,u.1,u.2.2))
      volume volume := by
    have h₁ : MeasurePreserving (fun p : E (l-n) × E n => (-p.2,p.1))
        volume volume :=
      (((LinearIsometryEquiv.neg ℝ (E := E n)).measurePreserving).prod (MeasurePreserving.id volume)).comp
        Measure.measurePreserving_swap
    exact volume_preserving_prodAssoc.comp
      ((h₁.prod (MeasurePreserving.id volume)).comp volume_preserving_prodAssoc.symm)
  exact (h₀.prod (MeasurePreserving.id volume)).comp
    (volume_preserving_prodAssoc.symm.comp
      ((MeasurePreserving.id volume).prod (normal_volume n N)))

def stationMap (a : Param l n × E N → Space l n N) (p : Param l n × E N)
    (u : E (l-n) × E (NormalDim n N)) : W l n N :=
  Prod.map (fixedMap a p) id (stationDir l u)

lemma station_volume {a : Param l n × E N → Space l n N} {p}
    (hs : ContDiffAt ℝ ∞ a p)
    (hx : ∀ᶠ u in 𝓝 p, (a u).1.2 = u.1.1.1)
    {c : ENNReal} (hv : Measure.map (fderiv ℝ a p) volume = c • volume) :
    Measure.map (stationMap a p) volume = c • volume := by
  have hf : MeasurePreserving (fixedMap a p) volume (c • volume) :=
    ⟨by unfold fixedMap; fun_prop, sheet_fixed_volume hs hx hv⟩
  have h := ((hf.prod (MeasurePreserving.id volume)).comp (stationDir_volume l n N)).map_eq
  rw [Measure.prod_smul_left] at h
  exact h


lemma equiv_of_volume {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasureSpace A] [BorelSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [MeasureSpace B] [BorelSpace B] [Measure.IsOpenPosMeasure (volume : Measure B)]
    (dim : Module.finrank ℝ A = Module.finrank ℝ B) {J : ℝ} (hj : 0 < J)
    (L : A →ₗ[ℝ] B) (hv : Measure.map L volume = ENNReal.ofReal J⁻¹ • volume) :
    ∃ e : A ≃L[ℝ] B, ⇑e = L := by
  let a := L.toContinuousLinearMap
  have h : Measure.map (fderiv ℝ a 0) volume = ENNReal.ofReal J⁻¹ • volume := by
    rw [a.hasFDerivAt.fderiv]
    exact hv
  obtain ⟨b,sb,lb,_⟩ := inverse_of_volume dim hj a.contDiff.contDiffAt h
  have db := (sb.differentiableAt (by simp)).hasFDerivAt
  have eq := (db.comp 0 a.hasFDerivAt).unique ((hasFDerivAt_id _).congr_of_eventuallyEq lb)
  have inj : Function.Injective L :=
    (show Function.LeftInverse (fderiv ℝ b (a 0)) L from
      fun v => DFunLike.congr_fun eq v).injective
  exact ⟨(LinearEquiv.ofBijective L ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩).toContinuousLinearEquiv,rfl⟩

def rightShift (l n N : ℕ) : W l n N ≃L[ℝ] Cross l n N N :=
  (ContinuousLinearEquiv.refl ℝ _).skewProd (ContinuousLinearEquiv.refl ℝ _)
    ((ContinuousLinearMap.inr ℝ (E n) (E N)).comp (ContinuousLinearMap.snd ℝ (E l) (E N)))

lemma rightShift_volume : MeasurePreserving (rightShift l n N) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (V n N)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  exact shear_volume _

lemma rightShift_quad {Ω : Set (Space l n N)} {φ : Space l n N → ℝ}
    (hφ : IsPhase Ω φ) {q} (hq : q ∈ Ω) (x : W l n N) :
    differenceQuad (hess φ q) (hess φ q) (rightShift l n N x) =
      hess (mixedPhase φ q 0) 0 x x := by
  rw [common_hessian hφ hq]
  have eq : secondArg (rightShift l n N x) = Bolker.left x.1 + Bolker.right x.2 := by
    change ((x.1.1,x.2.1 + 0),x.2.2 + x.1.2) =
      ((x.1.1 + 0,0+x.2.1),x.1.2 + x.2.2)
    simp [add_comm]
  rw [differenceQuad,eq]
  rfl

def stationLinear (a : Param l n × E N → Space l n N) (p : Param l n × E N) :
    E (l-n) × E (NormalDim n N) →ₗ[ℝ] W l n N where
  toFun := stationMap a p
  map_add' := by
    intro x y
    have e : stationDir l (x+y) = stationDir l x + stationDir l y := by
      simp [stationDir,add_comm]
    rw [stationMap,e]
    let D := fun v : SliceParams l n N × V n N => ((((0 : E n),v.1.1),v.1.2.1),v.1.2.2)
    have h := map_add (fderiv ℝ a p) (D (stationDir l x)) (D (stationDir l y))
    have h' : fderiv ℝ a p (D (stationDir l x + stationDir l y)) =
        fderiv ℝ a p (D (stationDir l x)) + fderiv ℝ a p (D (stationDir l y)) := by
      rw [show D (stationDir l x + stationDir l y) =
          D (stationDir l x) + D (stationDir l y) by simp [D]]
      exact h
    exact Prod.ext (congrArg (fun u : Space l n N => (u.1.1,u.2)) h') rfl
  map_smul' := by
    intro c x
    have e : stationDir l (c • x) = c • stationDir l x := by simp [stationDir]
    rw [stationMap,e]
    let D := fun v : SliceParams l n N × V n N => ((((0 : E n),v.1.1),v.1.2.1),v.1.2.2)
    have h := map_smul (fderiv ℝ a p) c (D (stationDir l x))
    have h' : fderiv ℝ a p (D (c • stationDir l x)) =
        c • fderiv ℝ a p (D (stationDir l x)) := by
      rw [show D (c • stationDir l x) = c • D (stationDir l x) by simp [D]]
      exact h
    exact Prod.ext (congrArg (fun u : Space l n N => (u.1.1,u.2)) h') rfl

def commonTangent (u : Space l n N) : Cross l n N N := ((u.1.1,u.2),(0,u.2))

theorem reference_frame (hl : n ≤ l)
    (R : Patch Y X N) {q} (hq : q ∈ criticalSet R.Ω R.φ) (hi : Immersion R.φ q)
    {a : Param l n × E N → Space l n N} {p : Param l n × E N} (ha : a p = q)
    (hs : ContDiffAt ℝ ∞ a p)
    (hn : ∀ᶠ u in 𝓝 p, a u ∈ R.Ω ∧ (lift R (a u)).2 = object u.1.1 ∧
      ∀ i, phasePartial R.φ i (a u) = u.2 i)
    {J : ℝ} (hj : 0 < J)
    (hv : Measure.map (fderiv ℝ a p) volume = ENNReal.ofReal J⁻¹ • volume) :
    let d := NormalDim n N
    let B := hess R.φ q
    ∃ (e : (E (l-n) × E d) ≃L[ℝ] Cross l n N N) (H : Matrix (Fin d) (Fin d) ℝ),
      Measure.map e volume = ENNReal.ofReal J⁻¹ • volume ∧
      (∀ v, e (v,0) = commonTangent (fderiv ℝ a p ((0,v),0))) ∧
      (∀ x, differenceQuad B B (e (0,x)) = dot x (H.toEuclideanLin x)) ∧
      Real.sqrt |H.det| = 1 ∧ hessianSignature H = 0 ∧ H.IsHermitian := by
  intro d B
  have hx : ∀ᶠ u in 𝓝 p, (a u).1.2 = u.1.1.1 :=
    hn.mono fun _ h => congrArg Prod.fst h.2.1
  have hm := station_volume hs hx hv
  have dim : Module.finrank ℝ (E (l-n) × E d) = Module.finrank ℝ (W l n N) := by
    simp only [W,U,V,d,NormalDim,E,Module.finrank_prod,finrank_euclideanSpace_fin]
    omega
  obtain ⟨b,eb⟩ := equiv_of_volume dim hj (stationLinear a p) hm
  have pair := transverse_pairing R hs hn
  rw [ha] at pair
  obtain ⟨_,_,H,form,det,sig,hH⟩ := normal_matrix R.rep.2.1 hq hi 0 pair
  let s := rightShift l n N
  have vs : MeasurePreserving s := rightShift_volume
  refine ⟨b.trans s,H,?_,?_,?_,det,sig,hH⟩
  · change Measure.map (s ∘ b) volume = _
    rw [← Measure.map_map vs.measurable b.continuous.measurable,eb]
    change Measure.map s (Measure.map (stationMap a p) volume) = _
    rw [hm,Measure.map_smul _ vs.measurable.aemeasurable,vs.map_eq]
  · intro v
    rw [ContinuousLinearEquiv.trans_apply,eb]
    change s (stationMap a p (v,0)) = _
    simp [stationMap,stationDir,fixedMap,s,rightShift,commonTangent]
    exact ⟨rfl,rfl⟩
  · intro x
    rw [ContinuousLinearEquiv.trans_apply,eb,rightShift_quad R.rep.2.1.1 hq.1,form]
    rfl

def sheetDerivative (a : Param l n × E N → Space l n N) (p : Param l n) :
    Param l n →L[ℝ] Space l n N :=
  (fderiv ℝ a (p,0)).comp (ContinuousLinearMap.inl ℝ _ _)

def joined (a : Param l n × E N → Space l n N) (b : Param l n × E M → Space l n M)
    (z : E n × E n) (t v : E (l-n)) : Cross l n N M :=
  let q := a ((z,t+v),0)
  ((q.1.1,q.2),(z.1,(b ((z,t+v),0)).2))

def Fits (R : Patch Y X N) (P : Piece l n) (p : Param l n)
    (a : Param l n × E N → Space l n N) : Prop :=
  ContDiffAt ℝ ∞ a (p,0) ∧
  (∀ᶠ u in 𝓝 p, lift R (a (u,0)) = P.g u) ∧
  ∀ᶠ u in 𝓝 (p,(0 : E N)), a u ∈ R.Ω ∧ (lift R (a u)).2 = object u.1.1 ∧
    ∀ i, phasePartial R.φ i (a u) = u.2 i

lemma Fits.jet {R : Patch Y X N} {P : Piece l n} {p : Param l n}
    {a : Param l n × E N → Space l n N} (h : Fits R P p a)
    (sg : ContDiffAt ℝ ∞ P.g p) (v : Param l n) :
    (sheetDerivative a p v).1 = basePart (fderiv ℝ P.g p v) ∧
    ∀ w, hess R.φ (a (p,0)) (sheetDerivative a p v) w = covPart (fderiv ℝ P.g p v) w.1 := by
  let f := fun u => a (u,0)
  have sf : ContDiffAt ℝ ∞ f p := h.1.comp p (contDiffAt_id.prodMk contDiffAt_const)
  have ne : ∀ᶠ u in 𝓝 p, f u ∈ criticalSet R.Ω R.φ ∧ lift R (f u) = P.g u := by
    have hc : ContinuousAt (fun u : Param l n => (u,(0 : E N))) p :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hc.eventually h.2.2,h.2.1] with u hu hv
    exact ⟨⟨hu.1,hu.2.2⟩,hv⟩
  have eq : fderiv ℝ f p = sheetDerivative a p :=
    ((h.1.differentiableAt (by simp)).hasFDerivAt.comp p
      (ContinuousLinearMap.inl ℝ (Param l n) (E N)).hasFDerivAt).fderiv
  have jet := sheet_jet R f P.g rfl sf sg ne v
  rw [eq] at jet
  exact ⟨jet.1,fun w => by rw [jet.2,sub_eq_add_neg]; rfl⟩

lemma Fits.fiber {R : Patch Y X N} {P : Piece l n} {t : E (l-n)}
    {a : Param l n × E N → Space l n N} (h : Fits R P (z,t) a) :
    let u := fun v => a ((z,t+v),0)
    ContDiffAt ℝ ∞ u 0 ∧
    (∀ v, fderiv ℝ u 0 v = sheetDerivative a (z,t) (0,v)) ∧
    ∀ᶠ v in 𝓝 0, u v ∈ criticalSet R.Ω R.φ ∧ lift R (u v) = P.point z (t+v) := by
  intro u
  let p := fun v : E (l-n) => (z,t+v)
  let i := fun v => (p v,(0 : E N))
  have sp : ContDiff ℝ ∞ p := contDiff_const.prodMk (contDiff_const.add contDiff_id)
  have si : ContDiff ℝ ∞ i := sp.prodMk contDiff_const
  have ep : p 0 = (z,t) := by simp [p]
  have ei : i 0 = ((z,t),0) := by simp [i,ep]
  obtain ⟨sa,hg,hn⟩ := h
  rw [← ei] at sa hn
  rw [← ep] at hg
  have d := ((hasFDerivAt_const (𝕜 := ℝ) z (0 : E (l-n))).prodMk
    ((hasFDerivAt_id _).const_add t)).prodMk (hasFDerivAt_const (0 : E N) _)
  have du := ((sa.differentiableAt (by simp)).hasFDerivAt.comp 0 d).fderiv
  rw [ei] at du
  refine ⟨sa.comp 0 si.contDiffAt,fun v => DFunLike.congr_fun du v,?_⟩
  filter_upwards [sp.continuous.continuousAt.eventually hg,
    si.continuous.continuousAt.eventually hn] with v hv hv'
  exact ⟨⟨hv'.1,hv'.2.2⟩,hv⟩

lemma joined_stationary {P : Piece l n} (hp : Piece.Valid F P z C) {t} (ht : t ∈ P.U)
    {i j : Fin r} {a b} (ha : Fits (F.P i) P (z,t) a) (hb : Fits (F.P j) P (z,t) b) :
    let ψ := crossPhase (F.P i) (F.P j) z
    let w := joined a b z t
    w 0 = (((a ((z,t),0)).1.1,(a ((z,t),0)).2),(z.1,(b ((z,t),0)).2)) ∧ ContDiffAt ℝ ∞ w 0 ∧
      ∀ᶠ v in 𝓝 0, ψ (w v) = 0 ∧ fderiv ℝ ψ (w v) = 0 ∧
        lift (F.P i) (firstArg z.1 (w v)) = P.point z (t+v) ∧
        lift (F.P j) (secondArg (w v)) = P.point z (t+v) ∧
        P.point z (t+v) ∈ C ∧ (P.point z (t+v)).2 = object z ∧
        P.inv (P.point z (t+v)) = t+v ∧ t+v ∈ P.U := by
  intro ψ w
  obtain ⟨sa,_,na⟩ := ha.fiber
  obtain ⟨sb,_,nb⟩ := hb.fiber
  refine ⟨by simp [w,joined],(sa.fst.fst.prodMk sa.snd).prodMk
    (contDiffAt_const.prodMk sb.snd),?_⟩
  have tv : Tendsto (fun v => t+v) (𝓝 0) (𝓝 t) := by
    have htend : ContinuousAt (fun v => t+v) 0 := continuousAt_const.add continuousAt_id
    simpa using htend.tendsto
  have tp : Tendsto (fun v => (z,t+v)) (𝓝 0) (𝓝 (z,t)) :=
    tendsto_const_nhds.prodMk_nhds tv
  filter_upwards [na,nb,tp.eventually (hp.chart t ht).2.2,
    tv.eventually (hp.op.eventually_mem ht)] with v av bv pv uv
  have oa := (congrArg Prod.snd av.2).trans pv.2.1
  have ob := (congrArg Prod.snd bv.2).trans pv.2.1
  have ey : (a ((z,t+v),0)).1.1 = (b ((z,t+v),0)).1.1 :=
    congrArg (fun c : Rel l n => c.1.1) (av.2.trans bv.2.symm)
  have ea : firstArg z.1 (w v) = a ((z,t+v),0) :=
    Prod.ext (Prod.ext rfl (congrArg Prod.fst oa).symm) rfl
  have eb : secondArg (w v) = b ((z,t+v),0) :=
    Prod.ext (Prod.ext ey (congrArg Prod.fst ob).symm) rfl
  have hh := matched_stationary (F.P i) (F.P j) z (w v)
    (ea.symm ▸ av.1) (eb.symm ▸ bv.1) (by rw [ea,eb,av.2,bv.2]) (by rw [eb]; exact ob)
  exact ⟨hh.1,hh.2,by rw [ea,av.2],by rw [eb,bv.2],pv.1,pv.2.1,pv.2.2,uv⟩


lemma joined_derivative {P : Piece l n} {t : E (l-n)} {R : Patch Y X N} {S : Patch Y X M}
    {a b} (ha : Fits R P (z,t) a) (hb : Fits S P (z,t) b) (v : E (l-n)) :
    let u := sheetDerivative a (z,t) (0,v)
    fderiv ℝ (joined a b z t) 0 v =
      ((u.1.1,u.2),(0,(sheetDerivative b (z,t) (0,v)).2)) ∧ u.1.2 = 0 := by
  intro u
  obtain ⟨sa,da,na⟩ := ha.fiber
  obtain ⟨sb,db,_⟩ := hb.fiber
  have d := (sa.differentiableAt (by simp)).hasFDerivAt
  have e := (sb.differentiableAt (by simp)).hasFDerivAt
  have h := (d.fst.fst.prodMk d.snd).prodMk ((hasFDerivAt_const z.1 _).prodMk e.snd)
  have h₁ := DFunLike.congr_fun h.fderiv v
  have hc : ContinuousAt (fun w : E (l-n) => ((z,t+w),(0 : E N))) 0 :=
    (continuousAt_const.prodMk (continuousAt_const.add continuousAt_id)).prodMk continuousAt_const
  have ht := hc.tendsto
  simp only [add_zero] at ht
  have eq : (fun w => (a ((z,t+w),0)).1.2) =ᶠ[𝓝 0] fun _ => z.1 :=
    (ht.eventually ha.2.2).mono fun _ hu => congrArg Prod.fst hu.2.1
  have h₂ := DFunLike.congr_fun (d.fst.snd.unique
    ((hasFDerivAt_const _ _).congr_of_eventuallyEq eq)) v
  simp only [ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
    da,db] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem joined_comparison (hl : n ≤ l) {P : Piece l n} (hp : Piece.Valid F P z C)
    {t} (ht : t ∈ P.U) {R : Patch Y X N} {S : Patch Y X M}
    {a b} (ha : Fits R P (z,t) a) (hb : Fits S P (z,t) b)
    {q q'} (ea : a ((z,t),0) = q) (eb : b ((z,t),0) = q') :
    let L := hess R.φ q
    let B := hess S.φ q'
    ∃ e : Stabilized l n N M P.A.k N ≃L[ℝ] Stabilized l n N N P.A.k M,
      MeasurePreserving e ∧
      (∀ p, sumQuad L B P.A L p = sumQuad L L P.A B (e p)) ∧
      ∀ v, e ((fderiv ℝ (joined a b z t) 0 v,0),0) =
        ((commonTangent (fderiv ℝ a ((z,t),0) ((0,v),0)),0),0) := by
  subst q q'
  intro L B
  obtain ⟨G,hg⟩ := mixed_tangent hl hp ht
  have sa := R.rep.2.1.1.2.1.contDiffAt
    (R.rep.2.1.1.1.1.mem_nhds ha.2.2.self_of_nhds.1)
  have sb := S.rep.2.1.1.2.1.contDiffAt
    (S.rep.2.1.1.1.1.mem_nhds hb.2.2.self_of_nhds.1)
  have da := ha.jet (hp.chart t ht).1
  have db := hb.jet (hp.chart t ht).1
  obtain ⟨e,vol,eq,fix⟩ := stable_comparison P.A G (fderiv ℝ P.g (z,t)) L
    (sheetDerivative b (z,t)) B (sheetDerivative a (z,t)) L hg
    (sb.isSymmSndFDerivAt (by simp)) (fun v => (db v).1) (fun v => (db v).2)
    (sa.isSymmSndFDerivAt (by simp)) (fun v => (da v).1) (fun v => (da v).2)
  refine ⟨e,vol,eq,fun v => ?_⟩
  let u := sheetDerivative a (z,t) (0,v)
  let x : Retained l n N := ((u.1.1,u.2),0)
  obtain ⟨dv,hx⟩ := joined_derivative ha hb v
  rw [dv]
  have hh : retainedBase x = basePart (fderiv ℝ P.g (z,t) (0,v)) :=
    (show retainedBase x = u.1 from Prod.ext rfl hx.symm).trans (da _).1
  exact fix (0,v) x hh

section FrameExtension
open Module
open MeasureTheory.Measure (IsAddHaarMeasure addHaarScalarFactor addHaarScalarFactor_pos_of_isAddHaarMeasure isAddLeftInvariant_eq_smul)
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasureSpace A] [BorelSpace A] [IsAddHaarMeasure (volume : Measure A)]
    {d k : ℕ}

lemma frame_extension (L : E k →L[ℝ] A) (hi : Function.Injective L)
    (hd : k + d = finrank ℝ A) :
    ∃ (e : (E k × E d) ≃L[ℝ] A) (J : ℝ), 0 < J ∧
      Measure.map e volume = ENNReal.ofReal J⁻¹ • volume ∧ ∀ v, L v = e (v,0) := by
  obtain ⟨Q,hQ⟩ := L.toLinearMap.range.exists_isCompl
  have eq := Submodule.finrank_add_eq_of_isCompl hQ
  rw [LinearMap.finrank_range_of_inj (show Function.Injective L.toLinearMap from hi),
    show finrank ℝ (E k) = k by simp [E]] at eq
  let a := LinearEquiv.ofInjective L.toLinearMap hi
  let b := LinearEquiv.ofFinrankEq (R := ℝ) (E d) Q (by
    rw [show finrank ℝ (E d) = d by simp [E]]
    omega)
  let e := ((a.prodCongr b).trans
    (Submodule.prodEquivOfIsCompl _ _ hQ)).toContinuousLinearEquiv
  have : IsAddHaarMeasure (volume : Measure (E k × E d)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  let c := addHaarScalarFactor (volume.map e) volume
  have hc : 0 < (c : ℝ) := addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨e,(c : ℝ)⁻¹,inv_pos.mpr hc,?_,?_⟩
  · rw [inv_inv,ENNReal.ofReal_coe_nnreal]
    exact isAddLeftInvariant_eq_smul _ _
  · intro v
    change L v = (a v : A) + (b 0 : A)
    rw [map_zero,Submodule.coe_zero,add_zero]
    rfl

theorem normal_frame (L : E k →L[ℝ] A) (hi : Function.Injective L)
    (hd : k + d = finrank ℝ A) (B : Form A)
    (hs : ∀ x y, B x y = B y x) (hr : ∀ v, B (L v) = 0) :
    ∃ (e : (E k × E d) ≃L[ℝ] A) (J : ℝ) (H : Matrix (Fin d) (Fin d) ℝ),
      0 < J ∧ Measure.map e volume = ENNReal.ofReal J⁻¹ • volume ∧
      (∀ v, L v = e (v,0)) ∧ H.IsHermitian ∧
      ∀ v w x y, dot x (H.toEuclideanLin y) = B (e (v,x)) (e (w,y)) := by
  obtain ⟨e,J,hj,hv,he⟩ := frame_extension L hi hd
  let T := e.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ (E k) (E d))
  let H : Matrix (Fin d) (Fin d) ℝ := fun i j =>
    B (T (EuclideanSpace.single i 1)) (T (EuclideanSpace.single j 1))
  refine ⟨e,J,H,hj,hv,he,Matrix.isHermitian_iff_isSymm.mpr ?_,?_⟩
  · ext i j
    exact hs _ _
  · intro v w x y
    have eq (a : E k) (b : E d) : e (a,b) = L a + T b := by
      rw [he,show T b = e (0,b) from rfl,← map_add]
      simp
    rw [matrix_form B T H (fun _ _ => rfl),eq,eq,map_add B,hr,zero_add,
      map_add,hs _ (L w),hr]
    simp
end FrameExtension

theorem joined_normal (hl : n ≤ l) {P : Piece l n} (hp : Piece.Valid F P z C)
    {t} (ht : t ∈ P.U) {i j : Fin r} {a b}
    (ha : Fits (F.P i) P (z,t) a) (hb : Fits (F.P j) P (z,t) b)
    {q q'} (ea : a ((z,t),0) = q) (eb : b ((z,t),0) = q') :
    let d := 2*n+F.N i+F.N j
    let w := joined a b z t
    let ψ := crossPhase (F.P i) (F.P j) z
    let L := hess (F.P i).φ q
    let B := hess (F.P j).φ q'
    ∃ (e : (E (l-n) × E d) ≃L[ℝ] Cross l n (F.N i) (F.N j)) (J : ℝ)
      (H : Matrix (Fin d) (Fin d) ℝ),
      0 < J ∧ Measure.map e volume = ENNReal.ofReal J⁻¹ • volume ∧
      (∀ v, fderiv ℝ w 0 v = e (v,0)) ∧ H.IsHermitian ∧
      (∀ x y, dot x (H.toEuclideanLin y) = hess ψ (w 0) (e (0,x)) (e (0,y))) ∧
      ∀ v x, differenceQuad L B (e (v,x)) = dot x (H.toEuclideanLin x) := by
  subst q q'
  intro d w ψ L B
  obtain ⟨wz,sw,near⟩ := joined_stationary hp ht ha hb
  have hx := ha.2.2.self_of_nhds
  have hy := hb.2.2.self_of_nhds
  have ey : (a ((z,t),0)).1.1 = (b ((z,t),0)).1.1 :=
    congrArg (fun c : Rel l n => c.1.1)
      (ha.2.1.self_of_nhds.trans hb.2.1.self_of_nhds.symm)
  have h₁ : firstArg z.1 (w 0) = a ((z,t),0) := by
    change w 0 = _ at wz
    rw [wz]
    exact Prod.ext (Prod.ext rfl (congrArg Prod.fst hx.2.1).symm) rfl
  have h₂ : secondArg (w 0) = b ((z,t),0) := by
    change w 0 = _ at wz
    rw [wz]
    exact Prod.ext (Prod.ext ey (congrArg Prod.fst hy.2.1).symm) rfl
  have u : firstArg z.1 (w 0) ∈ (F.P i).Ω := h₁.symm ▸ hx.1
  have v : secondArg (w 0) ∈ (F.P j).Ω := h₂.symm ▸ hy.1
  have sp : ContDiffAt ℝ ∞ ψ (w 0) := (phase_smooth_near _ _ u v).self_of_nhds
  let f := fun x => P.inv (lift (F.P i) (firstArg (M := F.N j) z.1 x))
  have sf : ContDiffAt ℝ ∞ f (w 0) := by
    have inv := (hp.chart t ht).2.1
    have eq : lift (F.P i) (firstArg z.1 (w 0)) = P.point z t := by
      rw [h₁]; exact ha.2.1.self_of_nhds
    rw [← eq] at inv
    exact inv.comp (w 0) ((lift_smooth (F.P i) u).comp (w 0)
      ((contDiffAt_fst.fst.prodMk contDiffAt_const).prodMk contDiffAt_fst.snd))
  have hn : ∀ᶠ v in 𝓝 0, fderiv ℝ ψ (w v) = 0 ∧ f (w v) = t + v := by
    filter_upwards [near] with v hv
    refine ⟨hv.2.1,?_⟩
    unfold f w
    rw [hv.2.2.1]; exact hv.2.2.2.2.2.2.1
  obtain ⟨rad,_,inj⟩ := tangent sw sp sf hn
  have dim : l-n + d = Module.finrank ℝ (Cross l n (F.N i) (F.N j)) := by
    simp only [Cross,U,V,E,Module.finrank_prod,finrank_euclideanSpace_fin,d]
    omega
  have : Measure.IsAddHaarMeasure (volume : Measure (Cross l n (F.N i) (F.N j))) := by
    simp only [Cross,U,V,Measure.volume_eq_prod]
    infer_instance
  obtain ⟨e,J,H,hj,hv,he,hh,hm⟩ := normal_frame _ inj dim _ (sp.isSymmSndFDerivAt (by simp)) rad
  refine ⟨e,J,H,hj,hv,he,hh,hm 0 0,fun r x => ?_⟩
  have hc := cross_hess _ _ u v (e (r,x)) (e (r,x))
  rw [h₁,h₂] at hc
  exact hc.symm.trans (hm r r x x).symm

section Cancellation
variable {k : ℕ} {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

lemma split_equiv (e : (E k × A) ≃L[ℝ] (E k × B))
    (he : ∀ v, e (v,0) = (v,0)) :
    ∃ (T : A ≃L[ℝ] B) (s : A →L[ℝ] E k),
      ∀ v x, e (v,x) = (v + s x,T x) := by
  let i := ContinuousLinearMap.inr ℝ (E k) A
  let j := ContinuousLinearMap.inr ℝ (E k) B
  let f := (ContinuousLinearMap.snd ℝ (E k) B).comp (e.toContinuousLinearMap.comp i)
  let g := (ContinuousLinearMap.snd ℝ (E k) A).comp (e.symm.toContinuousLinearMap.comp j)
  let s := (ContinuousLinearMap.fst ℝ (E k) B).comp (e.toContinuousLinearMap.comp i)
  have eq (v x) : e (v,x) = (v + s x,f x) := by
    rw [show (v,x) = (v,0) + (0,x) by simp,map_add,he]
    exact Prod.ext rfl (zero_add _)
  have es (v : E k) : e.symm (v,0) = (v,0) := e.symm_apply_eq.mpr (he v).symm
  have eq' (v y) : (e.symm (v,y)).2 = g y := by
    rw [show (v,y) = (v,0) + (0,y) by simp,map_add,es]
    exact zero_add _
  have l : Function.LeftInverse g f := by
    intro x
    rw [← eq' (0 + s x),← eq,e.symm_apply_apply]
  have r : Function.RightInverse g f := by
    intro y
    have h := e.apply_symm_apply (0,y)
    have h1 := eq (e.symm (0,y)).1 (e.symm (0,y)).2
    rw [Prod.mk.eta,h,eq'] at h1
    exact (congrArg Prod.snd h1).symm
  let T : A ≃L[ℝ] B :=
    { toFun := f
      invFun := g
      map_add' := map_add f
      map_smul' := map_smul f
      left_inv := l
      right_inv := r
      continuous_toFun := f.continuous
      continuous_invFun := g.continuous }
  exact ⟨T,s,eq⟩

variable [MeasureSpace A] [BorelSpace A] [SecondCountableTopology A]
    [MeasureSpace B] [BorelSpace B] [SecondCountableTopology B]
    [SFinite (volume : Measure A)] [SFinite (volume : Measure B)]

lemma cancel_fiber (e : (E k × A) ≃L[ℝ] (E k × B))
    (he : ∀ v, e (v,0) = (v,0)) {c : ENNReal} (hv : Measure.map e volume = c • volume) :
    ∃ T : A ≃L[ℝ] B, Measure.map T volume = c • volume ∧
      ∀ x, ∃ v, e (v,x) = (0,T x) := by
  obtain ⟨T,s,eq⟩ := split_equiv e he
  refine ⟨T,?_,fun x => ⟨-s x,by rw [eq,neg_add_cancel]⟩⟩
  let h := fun p : E k × A => (p.1 + -s p.2,p.2)
  have sh : MeasurePreserving h :=
    Measure.measurePreserving_swap.comp ((shear_volume (-s)).comp Measure.measurePreserving_swap)
  have ev : (fun p : E k × A => (p.1,T p.2)) = e ∘ h := by
    funext p
    simp [h,eq]
  have ht : Measure.map (fun p : E k × A => (p.1,T p.2)) volume = c • volume := by
    rw [ev,← Measure.map_map e.continuous.measurable sh.measurable,sh.map_eq,hv]
  let U := Metric.ball (0 : E k) 1
  have u₀ : volume U ≠ 0 := Metric.isOpen_ball.measure_ne_zero volume
    ⟨0,Metric.mem_ball_self one_pos⟩
  have u₁ : volume U ≠ ⊤ := measure_ball_lt_top.ne
  ext S hS
  have hu : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hh := congrArg (fun μ : Measure (E k × B) => μ (U ×ˢ S)) ht
  rw [Measure.map_apply (by fun_prop) (hu.prod hS),Measure.smul_apply,smul_eq_mul,
    Measure.volume_eq_prod (E k) A,Measure.volume_eq_prod (E k) B,Measure.prod_prod] at hh
  rw [Measure.map_apply T.continuous.measurable hS,Measure.smul_apply,smul_eq_mul]
  apply (ENNReal.mul_right_inj u₀ u₁).mp
  rw [mul_left_comm]
  exact (Measure.prod_prod U (T ⁻¹' S)).symm.trans hh
end Cancellation

section Volumes
set_option linter.unusedSectionVars false
variable {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [MeasureSpace A] [BorelSpace A] [SecondCountableTopology A]
    [MeasureSpace B] [BorelSpace B] [SecondCountableTopology B]
    [MeasureSpace D] [BorelSpace D] [SecondCountableTopology D]

lemma map_backward {e : A ≃L[ℝ] B} {J : ℝ} (hj : 0 < J)
    (hv : Measure.map e volume = ENNReal.ofReal J⁻¹ • volume) :
    Measure.map e.symm volume = ENNReal.ofReal J • volume := by
  have h := congrArg (Measure.map e.symm) hv
  rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    Measure.map_smul _ e.symm.continuous.measurable.aemeasurable,
    show (⇑e.symm ∘ ⇑e) = id from funext e.symm_apply_apply,Measure.map_id] at h
  conv_rhs => rw [h,smul_smul,← ENNReal.ofReal_mul hj.le,mul_inv_cancel₀ hj.ne',
    ENNReal.ofReal_one,one_smul]

lemma scale_comparison {e : A ≃L[ℝ] B} {f : B ≃L[ℝ] D}
    {J K : ℝ} (hj : 0 < J) 
    (he : Measure.map e volume = ENNReal.ofReal J⁻¹ • volume)
    (hf : Measure.map f volume = ENNReal.ofReal K • volume) :
    Measure.map (e.trans f) volume = ENNReal.ofReal (K / J) • volume := by
  change Measure.map (f ∘ e) volume = _
  rw [← Measure.map_map f.continuous.measurable e.continuous.measurable,
    he,Measure.map_smul _ f.continuous.measurable.aemeasurable,hf,smul_smul,
    ← ENNReal.ofReal_mul (inv_pos.mpr hj).le,div_eq_mul_inv,mul_comm]

variable [SFinite (volume : Measure A)] [SFinite (volume : Measure B)]
    [SFinite (volume : Measure D)] {k : ℕ}

def extendRight (e : (E k × A) ≃L[ℝ] B) (D : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] :
    (E k × A × D) ≃L[ℝ] (B × D) :=
  (ContinuousLinearEquiv.prodAssoc ℝ _ _ _).symm.trans
    (e.prodCongr (ContinuousLinearEquiv.refl ℝ _))

lemma extend_volume (e : (E k × A) ≃L[ℝ] B) {c : ENNReal}
    (he : Measure.map e volume = c • volume) :
    Measure.map (extendRight e D) volume = c • volume := by
  have h : MeasurePreserving e volume (c • volume) := ⟨e.continuous.measurable,he⟩
  have eq := ((h.prod (MeasurePreserving.id (volume : Measure D))).comp
    volume_preserving_prodAssoc.symm).map_eq
  rw [Measure.prod_smul_left] at eq
  exact eq
end Volumes

abbrev NormalPlus (d k N : ℕ) := (E d × FourierPair k) × Residual k N
def plusQuad {d k N : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (Q : Residual k N → ℝ)
    (x : NormalPlus d k N) :=
  dot x.1.1 (H.toEuclideanLin x.1.1) + fourierQuad x.1.2 + Q x.2

lemma normal_congruence {d d₀ : ℕ} (A : SplitBase l n)
    (L : Form (Space l n N)) (B : Form (Space l n M))
    (e : (E (l-n) × E d) ≃L[ℝ] Cross l n N M)
    (f : (E (l-n) × E d₀) ≃L[ℝ] Cross l n N N)
    (s : Stabilized l n N M A.k N ≃L[ℝ] Stabilized l n N N A.k M)
    {J K : ℝ} (hj : 0 < J) (hk : 0 < K)
    (he : Measure.map e volume = ENNReal.ofReal J⁻¹ • volume)
    (hf : Measure.map f volume = ENNReal.ofReal K⁻¹ • volume)
    (hs : MeasurePreserving s)
    (ht : ∀ v, s ((e (v,0),0),0) = ((f (v,0),0),0))
    (hq : ∀ p, sumQuad L B A L p = sumQuad L L A B (s p))
    (H : Matrix (Fin d) (Fin d) ℝ) (H₀ : Matrix (Fin d₀) (Fin d₀) ℝ)
    (hm : ∀ v x, differenceQuad L B (e (v,x)) = dot x (H.toEuclideanLin x))
    (hm₀ : ∀ x, differenceQuad L L (f (0,x)) = dot x (H₀.toEuclideanLin x)) :
    ∃ T : NormalPlus d A.k N ≃L[ℝ] NormalPlus d₀ A.k M,
      Measure.map T volume = ENNReal.ofReal (K/J) • volume ∧
      ∀ x, plusQuad H (mixedQuad A L) x = plusQuad H₀ (mixedQuad A B) (T x) := by
  let a := extendRight (extendRight e (FourierPair A.k)) (Residual A.k N)
  let b := extendRight (extendRight f (FourierPair A.k)) (Residual A.k M)
  have va : Measure.map a volume = ENNReal.ofReal J⁻¹ • volume :=
    extend_volume _ (extend_volume _ he)
  have vb : Measure.map b volume = ENNReal.ofReal K⁻¹ • volume :=
    extend_volume _ (extend_volume _ hf)
  let r := (a.trans s).trans b.symm
  have vas : Measure.map (a.trans s) volume = ENNReal.ofReal J⁻¹ • volume := by
    change Measure.map (s ∘ a) volume = _
    rw [← Measure.map_map hs.measurable a.continuous.measurable,va,
      Measure.map_smul _ hs.measurable.aemeasurable,hs.map_eq]
  have vr : Measure.map r volume = ENNReal.ofReal (K/J) • volume :=
    scale_comparison hj vas (map_backward hk vb)
  have hr (v) : r (v,0) = (v,0) := b.symm_apply_eq.mpr (ht v)
  obtain ⟨T,vt,et⟩ := cancel_fiber r hr vr
  refine ⟨T,vt,fun x => ?_⟩
  obtain ⟨v,hv⟩ := et x
  have eq : s (a (v,x)) = b (0,T x) := b.symm_apply_eq.mp hv
  have h := hq (a (v,x))
  rw [eq] at h
  change differenceQuad L B (e (v,x.1.1)) + fourierQuad x.1.2 + mixedQuad A L x.2 =
    differenceQuad L L (f (0,(T x).1.1)) + fourierQuad (T x).1.2 + mixedQuad A B (T x).2 at h
  rw [hm,hm₀] at h
  exact h

open Matrix
open scoped Matrix
open private inertia jac_det herm from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseConversion

section Models
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasureSpace A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasureSpace B]

def indexSig (M : Matrix ι ι ℝ) : ℤ :=
  (M.charpoly.roots.countP (fun t => 0 < t) : ℤ) -
    M.charpoly.roots.countP (fun t => t < 0)

def Models (Q : A → ℝ) (M : Matrix ι ι ℝ) : Prop :=
  M.IsHermitian ∧ ∃ e : (ι → ℝ) ≃L[ℝ] A, MeasurePreserving e ∧
    ∀ x, Q (e x) = x ⬝ᵥ M *ᵥ x

lemma Models.relabel {Q : A → ℝ} {M : Matrix ι ι ℝ} (h : Models Q M) (u : ι ≃ κ) :
    Models Q (M.reindex u u) := by
  obtain ⟨hm,e,hv,he⟩ := h
  let a := (LinearEquiv.funCongrLeft ℝ ℝ u).toContinuousLinearEquiv
  have va : MeasurePreserving a :=
    volume_preserving_arrowCongr' u.symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  refine ⟨hm.reindex u,a.trans e,hv.comp va,fun x => ?_⟩
  rw [ContinuousLinearEquiv.trans_apply,he]
  change (x ∘ u) ⬝ᵥ M *ᵥ (x ∘ u) = _
  simp only [dotProduct,mulVec,Function.comp_apply]
  refine Fintype.sum_equiv u _ _ fun i => ?_
  congr 1
  refine Fintype.sum_equiv u _ _ fun j => ?_
  simp [Matrix.reindex_apply]

def direct (M : Matrix ι ι ℝ) (N : Matrix κ κ ℝ) := Matrix.fromBlocks M 0 0 N

lemma direct_sig (M : Matrix ι ι ℝ) (N : Matrix κ κ ℝ) :
    indexSig (direct M N) = indexSig M + indexSig N := by
  simp only [indexSig,direct,charpoly_fromBlocks_zero₁₂,
    Polynomial.roots_mul (mul_ne_zero (charpoly_monic M).ne_zero (charpoly_monic N).ne_zero),
    Multiset.countP_add, Nat.cast_add]
  ring

lemma Models.add [SFinite (volume : Measure A)] [SFinite (volume : Measure B)]
    {Q : A → ℝ} {R : B → ℝ} {M : Matrix ι ι ℝ} {N : Matrix κ κ ℝ}
    (h : Models Q M) (h' : Models R N) :
    Models (fun p : A × B => Q p.1 + R p.2) (direct M N) := by
  obtain ⟨hm,e,ve,eq⟩ := h
  obtain ⟨hn,f,vf,er⟩ := h'
  let a := (LinearEquiv.sumArrowLequivProdArrow ι κ ℝ ℝ).toContinuousLinearEquiv
  have va : MeasurePreserving a :=
    volume_measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ κ => ℝ)
  refine ⟨hm.fromBlocks (by simp) hn,a.trans (e.prodCongr f),(ve.prod vf).comp va,fun x => ?_⟩
  change Q (e (x ∘ Sum.inl)) + R (f (x ∘ Sum.inr)) = _
  rw [eq,er,direct,fromBlocks_mulVec]
  simp [dotProduct,Fintype.sum_sum_type]

lemma matrix_determined {M N : Matrix ι ι ℝ} (hm : M.IsHermitian) (hn : N.IsHermitian)
    (h : ∀ x : ι → ℝ, x ⬝ᵥ M *ᵥ x = x ⬝ᵥ N *ᵥ x) : M = N := by
  ext i j
  have eq := h (Pi.single i 1 + Pi.single j 1)
  simp only [mulVec_add,add_dotProduct,dotProduct_add,h] at eq
  have a : M j i = M i j := congrFun (congrFun (isHermitian_iff_isSymm.mp hm) i) j
  have b : N j i = N i j := congrFun (congrFun (isHermitian_iff_isSymm.mp hn) i) j
  simp [Matrix.col,a,b] at eq
  linarith

lemma model_det {M N : Matrix ι ι ℝ} (hm : M.IsHermitian) (hn : N.IsHermitian)
    (e : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) {c : ℝ} (hc : 0 < c)
    (hv : Measure.map e volume = ENNReal.ofReal c • volume)
    (he : ∀ x, x ⬝ᵥ M *ᵥ x = e x ⬝ᵥ N *ᵥ e x) :
    |M.det| = c⁻¹ ^ 2 * |N.det| := by
  let L := e.toLinearEquiv.toLinearMap
  let P := LinearMap.toMatrix' L
  have det : LinearMap.det L ≠ 0 := e.toLinearEquiv.isUnit_det'.ne_zero
  have eq : M = Pᵀ * N * P := by
    apply matrix_determined hm
    · apply isHermitian_iff_isSymm.mpr
      unfold Matrix.IsSymm
      rw [transpose_mul,transpose_mul,transpose_transpose,
        (isHermitian_iff_isSymm.mp hn).eq,Matrix.mul_assoc]
    · intro x
      have px : P *ᵥ x = e x := by rw [← toLin'_apply]; simp [P,L]
      rw [he,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec x Pᵀ,vecMul_transpose,px]
  have h : ENNReal.ofReal |(LinearMap.det L)⁻¹| • (volume : Measure (ι → ℝ)) =
      ENNReal.ofReal c • volume :=
    (Measure.map_linearMap_addHaar_eq_smul_addHaar volume det).symm.trans hv
  let U := Metric.ball (0 : ι → ℝ) 1
  have h₀ : volume U ≠ 0 := Metric.isOpen_ball.measure_ne_zero volume
    ⟨0,Metric.mem_ball_self one_pos⟩
  have h₁ : volume U ≠ ⊤ := measure_ball_lt_top.ne
  have hh := congrArg (fun μ : Measure (ι → ℝ) => μ U) h
  simp only [Measure.smul_apply,smul_eq_mul] at hh
  have cd := ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) hc.le |>.mp
    ((ENNReal.mul_left_inj h₀ h₁).mp hh)
  rw [abs_inv] at cd
  rw [eq,det_mul,det_mul,det_transpose,abs_mul,abs_mul,
    show P.det = LinearMap.det L from LinearMap.det_toMatrix' _,← cd,inv_inv]
  ring

lemma sig_idx {d : ℕ} (M : Matrix (Idx d 0) (Idx d 0) ℝ) (hm : M.IsHermitian) :
    indexSig M = (sigPos M.toQuadraticForm' : ℤ) -
      sigNeg M.toQuadraticForm' := by
  rw [← inertia hm]
  simp only [indexSig,sig,hessianSignature,charpoly_reindex]

lemma Models.same_index [BorelSpace A] [BorelSpace B]
    {Q : A → ℝ} {R : B → ℝ} {d : ℕ} {M N : Matrix (Idx d 0) (Idx d 0) ℝ}
    (h : Models Q M) (h' : Models R N) (T : A ≃L[ℝ] B) {c : ℝ} (hc : 0 < c)
    (hv : Measure.map T volume = ENNReal.ofReal c • volume) (he : ∀ x, Q x = R (T x)) :
    |M.det| = c⁻¹ ^ 2 * |N.det| ∧ indexSig M = indexSig N := by
  obtain ⟨hm,e,ve,eq⟩ := h
  obtain ⟨hn,f,vf,er⟩ := h'
  let g := (e.trans T).trans f.symm
  have vg : Measure.map g volume = ENNReal.ofReal c • volume := by
    change Measure.map (f.symm ∘ T ∘ e) volume = _
    rw [← Measure.map_map f.symm.continuous.measurable (T.continuous.measurable.comp ve.measurable),
      ← Measure.map_map T.continuous.measurable ve.measurable,ve.map_eq,hv,
      Measure.map_smul _ f.symm.continuous.measurable.aemeasurable,(inverse_preserving vf).map_eq]
  have eg (x) : x ⬝ᵥ M *ᵥ x = g x ⬝ᵥ N *ᵥ g x := by
    rw [← eq,← er,he,show f (g x) = T (e x) from f.apply_symm_apply _]
  have equiv : QuadraticMap.Equivalent M.toQuadraticForm' N.toQuadraticForm' :=
    by
      refine ⟨⟨g.toLinearEquiv,fun x => ?_⟩⟩
      simp only [Matrix.toQuadraticForm',LinearMap.BilinMap.toQuadraticMap_apply,Matrix.toLinearMap₂'_apply']
      exact (eg x).symm
  exact ⟨model_det hm hn g hc vg eg,by
    rw [sig_idx M hm,sig_idx N hn,equiv.sigPos_eq,equiv.sigNeg_eq]⟩

lemma Models.transfer [BorelSpace A] [BorelSpace B]
    {Q : A → ℝ} {R : B → ℝ} {M : Matrix ι ι ℝ} {N : Matrix κ κ ℝ}
    (h : Models Q M) (h' : Models R N) (T : A ≃L[ℝ] B) {c : ℝ} (hc : 0 < c)
    (hv : Measure.map T volume = ENNReal.ofReal c • volume) (he : ∀ x, Q x = R (T x)) :
    |M.det| = c⁻¹ ^ 2 * |N.det| ∧ indexSig M = indexSig N := by
  let d := Fintype.card ι
  have eq : Fintype.card ι = Fintype.card κ := by
    obtain ⟨e,_⟩ := h.2
    obtain ⟨f,_⟩ := h'.2
    simpa using ((e.trans T).trans f.symm).toLinearEquiv.finrank_eq
  let a : ι ≃ Idx d 0 := Fintype.equivOfCardEq (by simp [Idx,d])
  let b : κ ≃ Idx d 0 := Fintype.equivOfCardEq (by simp [Idx,d,eq])
  simpa only [det_reindex_self,indexSig,charpoly_reindex] using
    (h.relabel a).same_index (h'.relabel b) T hc hv he

end Models

variable {d k : ℕ}

def lpFrame (d : ℕ) : (Fin d → ℝ) ≃L[ℝ] E d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm

def pairFrame (k N : ℕ) : (Idx k N → ℝ) ≃L[ℝ] Residual k N :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin N) ℝ ℝ).toContinuousLinearEquiv.trans
    ((lpFrame k).prodCongr (lpFrame N))

lemma pairFrame_volume : MeasurePreserving (pairFrame k N) :=
  ((PiLp.volume_preserving_toLp (Fin k)).prod (PiLp.volume_preserving_toLp (Fin N))).comp
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Idx k N => ℝ))

lemma normal_model {H : Matrix (Fin d) (Fin d) ℝ} (h : H.IsHermitian) :
    Models (fun x => dot x (H.toEuclideanLin x)) H := by
  refine ⟨h,lpFrame d,PiLp.volume_preserving_toLp _,fun x => ?_⟩
  dsimp only
  rw [dot,EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp only [star_trivial]
  rfl

def fourierMatrix (k : ℕ) : Matrix (Idx k k) (Idx k k) ℝ :=
  Matrix.fromBlocks 0 (-1) (-1) 0

lemma fourier_model : Models (@fourierQuad k) (fourierMatrix k) := by
  refine ⟨Matrix.IsHermitian.fromBlocks isHermitian_zero (by simp) isHermitian_zero,
    pairFrame k k,pairFrame_volume,fun x => ?_⟩
  rw [fourierQuad,EuclideanSpace.inner_eq_star_dotProduct,fourierMatrix,fromBlocks_mulVec]
  simp only [star_trivial,zero_mulVec,neg_mulVec,one_mulVec,zero_add,add_zero]
  change -2 * ((x ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inr)) = _
  simp only [dotProduct,Fintype.sum_sum_type,Function.comp_apply,Sum.elim_inl,Sum.elim_inr,
    Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  rw [show (∑ j, x (.inr j) * x (.inl j)) = ∑ j, x (.inl j) * x (.inr j)
    from Finset.sum_congr rfl (fun j _ => mul_comm _ _)]
  ring

lemma fourier_det (k : ℕ) : |(fourierMatrix k).det| ≠ 0 := by
  have eq : fourierMatrix k * fourierMatrix k = 1 := by
    simp [fourierMatrix,fromBlocks_multiply,fromBlocks_one]
  have h := congrArg Matrix.det eq
  rw [Matrix.det_mul,Matrix.det_one] at h
  exact abs_ne_zero.mpr (left_ne_zero_of_mul_eq_one h)

lemma mixed_pullback (A : SplitBase l n) (R : Patch Y X N) {q} (hq : q ∈ R.Ω)
    (x y : Space A.i A.k N) :
    hess (R.φ ∘ move A N) ((move A N).symm q) x y =
      hess R.φ q (move A N x) (move A N y) := by
  let D := move A N
  let p := D.symm q
  have ep : D p = q := D.apply_symm_apply q
  have hn : ∀ᶠ u in 𝓝 p, D u ∈ R.Ω :=
    D.continuous.continuousAt.eventually (R.rep.2.1.1.1.1.eventually_mem (ep.symm ▸ hq))
  have eq : fderiv ℝ (R.φ ∘ D) =ᶠ[𝓝 p]
      D.toContinuousLinearMap.precomp ℝ ∘ (fderiv ℝ R.φ ∘ D) := by
    filter_upwards [hn] with u hu
    have h := R.rep.2.1.1.2.1.contDiffAt (R.rep.2.1.1.1.1.mem_nhds hu)
    exact ((h.differentiableAt (by simp)).hasFDerivAt.comp u D.hasFDerivAt).fderiv
  have s := R.rep.2.1.1.2.1.contDiffAt (R.rep.2.1.1.1.1.mem_nhds hn.self_of_nhds)
  have d := ((s.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h := ((D.toContinuousLinearMap.precomp ℝ).hasFDerivAt.comp p
    (d.comp p D.hasFDerivAt)).congr_of_eventuallyEq eq
  have e := h.fderiv
  rw [ep] at e
  unfold hess
  rw [e]
  rfl

def residualLift (A : SplitBase l n) (N : ℕ) :
    (Idx A.k N → ℝ) →L[ℝ] Space l n N :=
  ((insertJ A N).comp (ContinuousLinearMap.fst ℝ _ (E N)) +
    (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.snd ℝ (E A.k) (E N))).comp
      (pairFrame A.k N).toContinuousLinearMap

lemma residual_basis (A : SplitBase l n) (i : Idx A.k N) :
    residualLift A N (Pi.single i 1) = move A N (axis i) := by
  have e : pairFrame A.k N (Pi.single i 1) = ((axis (m := A.i) i).1.2,(axis (m := A.i) i).2) := by
    change (WithLp.toLp 2 ((Pi.single i (1 : ℝ)) ∘ Sum.inl),
      WithLp.toLp 2 ((Pi.single i (1 : ℝ)) ∘ Sum.inr)) = _
    cases i <;> ext j <;> simp [axis,Pi.single_apply,PiLp.single_apply]
  simp only [residualLift,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,e]
  cases i <;> simp [axis,insertJ,move]

lemma mixed_model (A : SplitBase l n) (R : Patch Y X N) {q} (hq : q ∈ R.Ω) :
    Models (mixedQuad A (hess R.φ q))
      (H (R.φ ∘ move A N) ((move A N).symm q)) := by
  let M := H (R.φ ∘ move A N) ((move A N).symm q)
  let B := hess R.φ q
  let T := residualLift A N
  refine ⟨herm (move_smooth A R hq),pairFrame A.k N,pairFrame_volume,fun x => ?_⟩
  have eq : T x = (jAxis A (pairFrame A.k N x).1,(pairFrame A.k N x).2) := by
    simp [T,residualLift,insertJ,jAxis]
  change B _ _ = x ⬝ᵥ M *ᵥ x
  rw [← eq]
  conv_lhs => rw [← (Pi.basisFun ℝ (Idx A.k N)).sum_repr x]
  simp only [Pi.basisFun_repr,Pi.basisFun_apply,map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,
    smul_eq_mul,dotProduct,mulVec,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [T,residual_basis,M,H,mixed_pullback A R hq,B]
  ring

lemma plus_transfer {d₀ : ℕ}
    {L : Matrix (Idx k N) (Idx k N) ℝ} {R : Matrix (Idx k M) (Idx k M) ℝ}
    {Q : Residual k N → ℝ} {Q' : Residual k M → ℝ}
    (hl : Models Q L) (hr : Models Q' R)
    {H : Matrix (Fin d) (Fin d) ℝ} {H₀ : Matrix (Fin d₀) (Fin d₀) ℝ}
    (hh : H.IsHermitian) (hh₀ : H₀.IsHermitian)
    (hd : Real.sqrt |H₀.det| = 1) (hs : hessianSignature H₀ = 0)
    (T : NormalPlus d k N ≃L[ℝ] NormalPlus d₀ k M) {c : ℝ} (hc : 0 < c)
    (hv : Measure.map T volume = ENNReal.ofReal c • volume)
    (he : ∀ x, plusQuad H Q x = plusQuad H₀ Q' (T x)) :
    |H.det| * |L.det| = c⁻¹ ^ 2 * |R.det| ∧
      hessianSignature H = sig R - sig L := by
  have h := ((normal_model hh).add (fourier_model (k := k))).add hl
  have h' := ((normal_model hh₀).add (fourier_model (k := k))).add hr
  obtain ⟨eq,es⟩ := h.transfer h' T hc hv he
  constructor
  · have eh : |H₀.det| = 1 := by
      rw [← Real.sq_sqrt (abs_nonneg _),hd,one_pow]
    simp only [direct,Matrix.det_fromBlocks_zero₁₂,abs_mul,eh,one_mul] at eq
    apply mul_right_cancel₀ (fourier_det k)
    linear_combination eq
  · simp only [direct_sig] at es
    have sr : sig R = indexSig R := by simp only [sig,hessianSignature,charpoly_reindex,indexSig]
    have sl : sig L = indexSig L := by simp only [sig,hessianSignature,charpoly_reindex,indexSig]
    rw [sr,sl]
    change indexSig H₀ = 0 at hs
    change indexSig H = _
    omega

lemma density_ratio {J D l r m : ℝ} (hj : 0 < J) (hd : 0 < D)
    (hl : 0 < l) (hr : 0 < r)
    (h : m * l = (D * l⁻¹ / J)⁻¹ ^ 2 * r) :
    0 < m ∧ J / Real.sqrt m = D * Real.sqrt l⁻¹ * Real.sqrt r⁻¹ := by
  have hm : 0 < m := pos_of_mul_pos_left (h.symm ▸
    (by positivity : 0 < (D * l⁻¹ / J)⁻¹ ^ 2 * r)) hl.le
  refine ⟨hm,?_⟩
  have e : m = J^2 * l * r / D^2 := by
    apply mul_right_cancel₀ hl.ne'
    rw [h]
    field_simp
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,Real.sq_sqrt hm.le,mul_pow,mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),e]
  field_simp

lemma regular_mixed {P : Piece l n} (hp : Piece.Valid F P z C)
    {t} (ht : t ∈ P.U) {i : Fin r} {q} (hq : q ∈ branches F (P.point z t) i) :
    let D := move P.A (F.N i)
    let φ := (F.P i).φ ∘ D
    0 < |(H φ (D.symm q)).det| ∧
      density φ (D.symm q) = |(H φ (D.symm q)).det|⁻¹ := by
  intro D φ
  have hr : (jac φ (D.symm q)).det ≠ 0 := by
    obtain ⟨_,_,hb⟩ := hp.total t ht
    obtain ⟨S,a,hS,ha,_⟩ := hb i
    have hm : q ∈ (S : Set _) := by rw [hS]; exact hq
    exact (ha q hm).1
  have he : (jac φ (D.symm q)).det = (H φ (D.symm q)).det :=
    jac_det (move_smooth P.A (F.P i) hq.1.1.1)
  rw [density,← he]
  exact ⟨abs_pos.mpr hr,rfl⟩

set_option maxHeartbeats 2400000 in
theorem joined_frame {m : ℝ} (h : Hyp F C m) (hl : n ≤ l)
    {P : Piece l n} (hp : Piece.Valid F P z C) {t} (ht : t ∈ P.U)
    {i j : Fin r} {q q'} (hq : q ∈ branches F (P.point z t) i)
    (hq' : q' ∈ branches F (P.point z t) j)
    {a b} (ha : Fits (F.P i) P (z,t) a) (hb : Fits (F.P j) P (z,t) b)
    (ea : a ((z,t),0) = q) (eb : b ((z,t),0) = q')
    (va : Measure.map (fderiv ℝ a ((z,t),0)) volume = ENNReal.ofReal
      (P.D t * density ((F.P i).φ ∘ move P.A (F.N i)) ((move P.A (F.N i)).symm q))⁻¹ • volume) :
    Frame F z P t i j q q' (joined a b z t) := by
  let D := move P.A (F.N i)
  let D' := move P.A (F.N j)
  let φ := (F.P i).φ ∘ D
  let φ' := (F.P j).φ ∘ D'
  let K := P.D t * density φ (D.symm q)
  obtain ⟨pl,dl⟩ := regular_mixed hp ht hq
  obtain ⟨pr,dr⟩ := regular_mixed hp ht hq'
  have hk : 0 < K := mul_pos (hp.positive t ht) (dl.symm ▸ inv_pos.mpr pl)
  obtain ⟨e,J,M,hj,ve,de,hm,pair,eq⟩ := joined_normal hl hp ht ha hb ea eb
  obtain ⟨f,M₀,vf,df,eq₀,det₀,sig₀,hm₀⟩ := reference_frame hl (F.P i) hq.1.1
    (h.immersed i q hq.1) ea ha.1 ha.2.2 hk va
  obtain ⟨s,vs,qs,ts⟩ := joined_comparison hl hp ht ha hb ea eb
  have htang (v) : s ((e (v,0),0),0) = ((f (v,0),0),0) := by
    rw [← de,df]
    exact ts v
  obtain ⟨T,vt,qt⟩ := normal_congruence P.A (hess (F.P i).φ q) (hess (F.P j).φ q')
    e f s hj hk ve vf vs htang qs M M₀ eq eq₀
  obtain ⟨det,sigM⟩ := plus_transfer (mixed_model P.A (F.P i) hq.1.1.1)
    (mixed_model P.A (F.P j) hq'.1.1.1) hm hm₀ det₀ sig₀ T (div_pos hk hj) vt qt
  unfold K φ D at det
  rw [dl] at det
  obtain ⟨pm,ratio⟩ := density_ratio hj (hp.positive t ht) pl pr det
  rw [← dl,← dr] at ratio
  exact ⟨e,J,M,de,hj,ve,pair,abs_pos.mp pm,
    transition_product φ (D.symm q) φ' (D'.symm q') M J (P.D t) sigM ratio⟩

theorem chart : Expected.chart := by
  intro l n r X Y F C m h hl z _ _ P hp t ht i j q q' hq hq'
  obtain ⟨a,ea,sa,ga,na,va⟩ := adapted_sheet h hp ht hq
  obtain ⟨b,eb,sb,gb,nb,_⟩ := adapted_sheet h hp ht hq'
  have ha : Fits (F.P i) P (z,t) a := ⟨sa,ga,na⟩
  have hb : Fits (F.P j) P (z,t) b := ⟨sb,gb,nb⟩
  obtain ⟨wz,sw,hw⟩ := joined_stationary hp ht ha hb
  rw [ea,eb] at wz
  exact chart_of_frame hq hq' wz sw hw (joined_frame h hl hp ht hq hq' ha hb ea eb va)
end JointExpansions.AN19.Bolker.PrincipalDensity.CrossGeometry
