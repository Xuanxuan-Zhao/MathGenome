import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.NormalQuadratic
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedCoordinates
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.HessianCongruence
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Topology Module
open scoped ContDiff
namespace JointExpansions.AN19.Normal
open Mixed AN15
open private post retract tangent_retract dimCoord kernelEq liftDiff euler fiberDim mappedDim from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedCoordinates

variable {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [FiniteDimensional ℝ P]

theorem density {n : ℕ} {s : Rn n} (hs : ∀ i, s i = -1 ∨ s i = 1) : Density s := by
  intro A ha H
  have h : |H.det| = A.det ^ 2 := by
    have hd : |(Matrix.diagonal s).det| = 1 := by
      rw [Matrix.det_diagonal, Finset.abs_prod]
      exact Finset.prod_eq_one fun i _ => by rcases hs i with h|h <;> simp [h]
    simp only [H, Matrix.det_mul, Matrix.det_transpose, abs_mul, hd, mul_one, ← sq, sq_abs]
  constructor
  · exact abs_ne_zero.mp (h ▸ (pow_ne_zero 2 ha) : |H.det| ≠ 0)
  · intro ρ
    rw [h,Real.sqrt_sq_eq_abs,mul_div_cancel_right₀ _ (abs_ne_zero.mpr ha)]

private theorem localInverse {F : P → W} {p : P}
    (h : ∀ᶠ a in 𝓝 p, ContDiffAt ℝ ∞ F a)
    (dim : finrank ℝ P = finrank ℝ W)
    (inj : ∀ v, fderiv ℝ F p v = 0 → v = 0) :
    ∃ G : W → P, (∀ᶠ a in 𝓝 p, G (F a) = a) ∧
      ∀ᶠ b in 𝓝 (F p), ContDiffAt ℝ ∞ G b ∧ F (G b) = b := by
  let := FiniteDimensional.complete ℝ P
  have hf := h.self_of_nhds
  have hi : Function.Injective (fderiv ℝ F p).toLinearMap :=
    (injective_iff_map_eq_zero _).2 inj
  let L := (LinearEquiv.ofBijective _ ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hi⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt F L.toContinuousLinearMap p :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  let b := hf.toOpenPartialHomeomorph F hd (by simp)
  have hp : p ∈ b.source := hf.mem_toOpenPartialHomeomorph_source hd _
  refine ⟨b.symm, (b.open_source.eventually_mem hp).mono fun _ hx => b.left_inv hx, ?_⟩
  have hb : Tendsto b.symm (𝓝 (b p)) (𝓝 p) := by
    simpa [b.left_inv hp] using (b.symm.continuousAt (b.map_source hp)).tendsto
  have hv := (hf.fderiv_right (m := 1) (by simp)).continuousAt.eventually
    (show (fderiv ℝ F p).IsInvertible from ⟨L,rfl⟩).eventually_nhds
  change ∀ᶠ x in 𝓝 (b p), _
  filter_upwards [hb.eventually hv, hb.eventually h,
    b.open_target.eventually_mem (b.map_source hp)] with x hx hy hz
  obtain ⟨l,he⟩ := hx
  have db : HasFDerivAt F l.toContinuousLinearMap (b.symm x) := by
    rw [he]; exact (hy.differentiableAt (by simp)).hasFDerivAt
  exact ⟨b.contDiffAt_symm hz db hy,b.right_inv hz⟩

private theorem diagonal (H : Form W) (hs : ∀ u v, H u v = H v u)
    (hi : H.IsInvertible) :
    ∃ (s : Rn (finrank ℝ W)) (D : W ≃L[ℝ] Rn (finrank ℝ W)),
      (∀ i, s i = -1 ∨ s i = 1) ∧ ∀ u v, H u v = ∑ i, s i * D u i * D v i := by
  let B : LinearMap.BilinMap ℝ W ℝ := ContinuousLinearMap.toLinearMap₁₂ H
  have hb : (QuadraticMap.associated B.toQuadraticMap).SeparatingLeft := by
    rw [show QuadraticMap.associated B.toQuadraticMap = B from
      QuadraticMap.associated_left_inverse ℝ (B₁ := B) hs]
    intro u hu
    have h : H u = 0 := ContinuousLinearMap.ext hu
    obtain ⟨L,e⟩ := hi
    rw [← e] at h
    exact L.injective (h.trans (map_zero L).symm)
  obtain ⟨s,hs',⟨d⟩⟩ := QuadraticForm.equivalent_one_neg_one_weighted_sum_squared _ hb
  let D := d.toLinearEquiv.toContinuousLinearEquiv
  have h (w : W) : H w w = ∑ i, s i * D w i * D w i := by
    have he := (d.map_app w).symm
    rw [QuadraticMap.weightedSumSquares_apply] at he
    simp only [smul_eq_mul, ← mul_assoc] at he
    exact he
  refine ⟨s,D,hs',fun u v => ?_⟩
  have he := h (u+v)
  simp only [map_add, add_apply, hs v u,h u,h v] at he
  simp only [Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib] at he
  have hx : (∑ i, s i * D v i * D u i) = ∑ i, s i * D u i * D v i :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hx] at he
  linarith

open Metric Set

private theorem fixedFactor {f : P → W → ℝ} {p : P}
    (hf : ∀ᶠ x in 𝓝 (p,(0 : W)), ContDiffAt ℝ ∞ (Function.uncurry f) x)
    (hc : ∀ᶠ a in 𝓝 p, fderiv ℝ (f a) 0 = 0) (h : RegularCenter (f p)) :
    ∃ B : P × W → AN15.Op W, B (p,0) = 1 ∧
      ∀ᶠ x in 𝓝 (p,(0 : W)), ContDiffAt ℝ ∞ B x ∧
        f x.1 x.2 - f x.1 0 = (1/2 : ℝ) * averaged (f x.1) x.2 x.2 x.2 ∧
        ∀ u v, hess (f p) 0 (B x u) (B x v) = averaged (f x.1) x.2 u v := by
  let := FiniteDimensional.complete ℝ W
  obtain ⟨R,ha,h1,hr⟩ := analyticSquareRoot W
  obtain ⟨u,hu,v,hv,ht⟩ := mem_nhds_prod_iff.mp hf
  obtain ⟨V,hV,ho,hp⟩ := _root_.mem_nhds_iff.mp hu
  obtain ⟨r,hpos,hrv⟩ := Metric.mem_nhds_iff.mp hv
  have hv := ho.mem_nhds hp
  have hs : ∀ x ∈ V ×ˢ ball (0 : W) r, ContDiffAt ℝ ∞ (Function.uncurry f) x :=
    fun _ hx => ht ⟨hV hx.1,hrv hx.2⟩
  have hav := joint_average ho hs
  let H := hess (f p) 0
  let A := fun x : P × W => H.inverse.comp (averaged (f x.1) x.2)
  have a0 : A (p,0) = 1 := by simp only [A,H,averaged_zero,normalized_center h]
  have sa : ∀ᶠ x in 𝓝 (p,(0 : W)), ContDiffAt ℝ ∞ A x := by
    filter_upwards [prod_mem_nhds hv (ball_mem_nhds (0 : W) hpos)] with x hx
    exact contDiffAt_const.clm_comp (hav.contDiffAt ((ho.prod isOpen_ball).mem_nhds hx))
  have ta : Tendsto A (𝓝 (p,0)) (𝓝 1) := a0 ▸ sa.self_of_nhds.continuousAt.tendsto
  have hb : ∀ᶠ a in 𝓝 (1 : AN15.Op W), ‖R a - 1‖ < 1 :=
    (ha.continuousAt.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simp [h1]))
  refine ⟨R ∘ A,by simp [a0,h1],?_⟩
  filter_upwards [sa,ta.eventually ha.eventually_analyticAt,ta.eventually hb,ta.eventually hr,
    continuousAt_fst.eventually hc,prod_mem_nhds hv (ball_mem_nhds (0 : W) hpos)] with x sx sr bx ex cx hx
  have seg : ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ ∞ (f x.1) (t • x.2) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact (hs (x.1,t • x.2) ⟨hx.1,segment_ball hx.2 ht⟩).comp (t • x.2)
      (f := fun w => (x.1,w)) (by fun_prop)
  refine ⟨sr.contDiffAt.comp x sx, centeredTaylor seg cx, ?_⟩
  apply squareRootCongruence H _ _ h.2.1 (averaged_symm seg) bx
  intro u v
  change H ((R (A x) * R (A x)) u) v = _
  rw [ex]
  obtain ⟨l,el⟩ := h.2.2
  dsimp only [A,H]
  rw [← el,ContinuousLinearMap.inverse_equiv]
  simp

theorem reduceFamily {f : P → W → ℝ} {p : P}
    (hf : ∀ᶠ x in 𝓝 (p,(0 : W)), ContDiffAt ℝ ∞ (Function.uncurry f) x)
    (hc : ∀ᶠ a in 𝓝 p, fderiv ℝ (f a) 0 = 0) (h : RegularCenter (f p)) :
    Reduction f p := by
  let := FiniteDimensional.complete ℝ W
  obtain ⟨s,D,hs,hd⟩ := diagonal _ h.2.1 h.2.2
  obtain ⟨B,hb,he⟩ := fixedFactor hf hc h
  let n := finrank ℝ W
  let C := fun x => D.toContinuousLinearMap.comp (B x)
  let Y := fun x : P × W => C x x.2
  let F := fun x : P × W => (x.1,Y x)
  have c0 : C (p,0) = D.toContinuousLinearMap := by simp [C,hb]; rfl
  have sc : ∀ᶠ x in 𝓝 (p,(0 : W)), ContDiffAt ℝ ∞ C x :=
    he.mono fun _ hx => contDiffAt_const.clm_comp hx.1
  have sy : ∀ᶠ x in 𝓝 (p,(0 : W)), ContDiffAt ℝ ∞ Y x :=
    sc.mono fun _ hx => hx.clm_apply contDiffAt_snd
  have df := (hasFDerivAt_fst (𝕜 := ℝ) (p := (p,(0 : W)))).prodMk
    ((sc.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.clm_apply hasFDerivAt_snd)
  have inj : ∀ v, fderiv ℝ F (p,0) v = 0 → v = 0 := by
    intro v hv
    rw [show fderiv ℝ F (p,0) = _ from df.fderiv] at hv
    have hv1 := congrArg Prod.fst hv
    refine Prod.ext hv1 ?_
    apply D.injective
    simpa [c0] using congrArg Prod.snd hv
  obtain ⟨G,hl,hr⟩ := localInverse (F := F)
    (sy.mono fun _ hx => contDiffAt_fst.prodMk hx)
    (by rw [finrank_prod,finrank_prod]; exact congrArg _ D.toLinearEquiv.finrank_eq) inj
  have f0 : F (p,0) = (p,0) := Prod.ext rfl (map_zero _)
  rw [f0] at hr
  refine ⟨s,Y,fun y => (G y).2,hs,density hs,?_,?_,?_⟩
  · have hi : (C (p,0)).IsInvertible := ⟨D,c0.symm⟩
    have tv : Tendsto (fun a : P => (a,(0 : W))) (𝓝 p) (𝓝 (p,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [tv.eventually he,tv.eventually sc,
      tv.eventually (sc.self_of_nhds.continuousAt.eventually hi.eventually_nhds)] with a ha ca ia
    obtain ⟨l,el⟩ := ia
    refine ⟨map_zero _,l,?_,?_⟩
    · have dc := (ca.comp (0 : W) (f := fun w => (a,w)) (by fun_prop)).differentiableAt (by simp)
      rw [el]
      have eq := (dc.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) (0 : W))).fderiv
      simpa [Function.comp_def, Y] using eq
    · intro u v
      have eq := ha.2.2 u v
      rw [averaged_zero,hd] at eq
      rw [← eq]
      change _ = ∑ i, s i * (l.toContinuousLinearMap u) i * (l.toContinuousLinearMap v) i
      rw [el]; rfl
  · filter_upwards [sy,hl,he] with x hx lx ex
    refine ⟨hx,congrArg Prod.snd lx,?_⟩
    rw [ex.2.1,← ex.2.2,hd,QuadraticMap.weightedSumSquares_apply]
    simp only [smul_eq_mul, ← mul_assoc]
    rfl
  · filter_upwards [hr] with y hy
    have e : (G y).1 = y.1 := congrArg Prod.fst hy.2
    refine ⟨hy.1.snd,?_⟩
    rw [← e]
    exact congrArg Prod.snd hy.2

private theorem sectionOfPatch {S : Set P} {p : P} {T : Submodule ℝ P} {d : ℕ}
    (h : EmbeddedPatchAt S p d T) {m : P → W}
    (hm : ∀ᶠ a in 𝓝 p, ContDiffAt ℝ ∞ m a)
    (dim : finrank ℝ W = d) (hi : ∀ v ∈ T, fderiv ℝ m p v = 0 → v = 0) :
    ∃ c : W → P, c (m p) = p ∧
      ∀ᶠ a in 𝓝 (m p), ContDiffAt ℝ ∞ c a ∧ c a ∈ S ∧ m (c a) = a := by
  obtain ⟨U,V,b,r,hu,hv,hp,hq,hb,hr,im,inv,rfl⟩ := h
  obtain ⟨a,ha,rfl⟩ := (show p ∈ b '' U by rw [im]; exact ⟨hp,hq⟩)
  rw [inv ha] at hi
  have sb := hb.contDiffAt (hu.mem_nhds ha)
  have db := sb.differentiableAt (by simp)
  have sm : ∀ᶠ t in 𝓝 a, ContDiffAt ℝ ∞ (m ∘ b) t := by
    filter_upwards [db.continuousAt.eventually hm,hu.eventually_mem ha] with t ht ht'
    exact ht.comp t (hb.contDiffAt (hu.mem_nhds ht'))
  have inj : ∀ v, fderiv ℝ (m ∘ b) a v = 0 → v = 0 := by
    intro v hz
    rw [fderiv_comp _ (hm.self_of_nhds.differentiableAt (by simp)) db] at hz
    have eq : fderiv ℝ b a v = 0 := hi _ ⟨v,rfl⟩ hz
    have h := retract db ((hr.contDiffAt (hv.mem_nhds hp)).differentiableAt (by simp))
      ((hu.eventually_mem ha).mono fun _ hx => inv hx) v
    rw [eq,map_zero] at h
    exact h.symm
  obtain ⟨G,hl,hg⟩ := localInverse sm (by simp [E,dim]) inj
  have he : G (m (b a)) = a := hl.self_of_nhds
  refine ⟨b ∘ G,congrArg b he,?_⟩
  have tg : Tendsto G (𝓝 (m (b a))) (𝓝 a) := by
    simpa only [Function.comp_apply,he] using hg.self_of_nhds.1.continuousAt.tendsto
  filter_upwards [hg,tg.eventually (hu.eventually_mem ha)] with x hx hy
  exact ⟨(hb.contDiffAt (hu.mem_nhds hy)).comp x hx.1,
    (show b (G x) ∈ V ∩ S by rw [← im]; exact ⟨_,hy,rfl⟩).2,hx.2⟩

private theorem sliceDeriv (W : Submodule ℝ P) {f : P → ℝ} {y : P}
    (hf : DifferentiableAt ℝ f y) :
    fderiv ℝ (fun w : W => f (y+w)) 0 = (fderiv ℝ f y).comp W.subtypeL := by
  have h : HasFDerivAt (fun w : W => y + (w : P)) W.subtypeL 0 := by
    simpa only [zero_add] using! (hasFDerivAt_const y (0 : W) (𝕜 := ℝ)).add (W.subtypeL.hasFDerivAt (x := 0))
  have d : DifferentiableAt ℝ f (y + ((0 : W) : P)) := by simpa
  simpa only [Submodule.coe_zero,add_zero,Function.comp_def] using (d.hasFDerivAt.comp (f := fun w : W => y + (w : P)) 0 h).fderiv

private theorem regularSlice {f : P → ℝ} {y : P} {K W : Submodule ℝ P}
    (hf : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ f z) (hc : fderiv ℝ f y = 0)
    (hk : ∀ u, u ∈ K ↔ hess f y u = 0) (hw : IsCompl K W) :
    RegularCenter (fun w : W => f (y+w)) := by
  let i := W.subtypeL
  let b := fun w : W => y + i w
  have b0 : b 0 = y := by simp [b]
  have db : HasFDerivAt b i 0 := by
    simpa only [zero_add] using! (hasFDerivAt_const y (0 : W) (𝕜 := ℝ)).add (i.hasFDerivAt (x := 0))
  have sb : ContDiffAt ℝ ∞ f (b 0) := b0.symm ▸ hf.self_of_nhds
  have dh := ((sb.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  let j : (P →L[ℝ] ℝ) →L[ℝ] (W →L[ℝ] ℝ) := i.precomp ℝ
  have eq : fderiv ℝ (f ∘ b) =ᶠ[𝓝 (0 : W)] j ∘ (fderiv ℝ f ∘ b) := by
    have tb := db.continuousAt.tendsto
    rw [b0] at tb
    filter_upwards [tb.eventually hf] with w hw'
    have dw : HasFDerivAt b i w := by
      simpa only [zero_add] using! (hasFDerivAt_const y w (𝕜 := ℝ)).add (i.hasFDerivAt (x := w))
    exact (((hw'.differentiableAt (by simp)).hasFDerivAt).comp w dw).fderiv
  let H := hess (f ∘ b) 0
  have he (u v : W) : H u v = hess f y u v := by
    have d := (j.hasFDerivAt.comp 0 (dh.comp 0 db)).congr_of_eventuallyEq eq
    change fderiv ℝ (fderiv ℝ (f ∘ b)) 0 u v = _
    rw [d.fderiv,b0]; rfl
  have sym : ∀ u v, hess f y u v = hess f y v u :=
    hf.self_of_nhds.isSymmSndFDerivAt (by simp)
  refine ⟨by rw [sliceDeriv W (hf.self_of_nhds.differentiableAt (by simp)),hc]; rfl,
    fun u v => (he u v).trans ((sym _ _).trans (he v u).symm),?_⟩
  have inj : Function.Injective H.toLinearMap := by
    apply (injective_iff_map_eq_zero _).2
    intro u hu
    have mem : (u : P) ∈ K := by
      apply (hk u).mpr
      ext z
      rw [← Submodule.projection_add_projection_eq_self hw z,map_add]
      let k := K.projectionOnto W hw z
      let w := W.projectionOnto K hw.symm z
      change hess f y u k + hess f y u w = 0
      rw [sym _ k,(hk k).mp k.property,← he]
      change H u = 0 at hu
      simp [hu]
    exact Subtype.ext (Submodule.disjoint_def.mp hw.disjoint _ mem u.property)
  have dim : finrank ℝ W = finrank ℝ (W →L[ℝ] ℝ) := by
    have e : (W →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (W →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    rw [← e.finrank_eq,finrank_linearMap ℝ ℝ]; simp
  exact ⟨(LinearEquiv.ofBijective _ ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩).toContinuousLinearEquiv,rfl⟩

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {I J : Submodule ℝ Z} {N e : ℕ} {Ω : Set (Z × E N)} {φ : Z × E N → ℝ}
  {Λ : Set (Cot Z)} {x : Coord I J} {y : J × E N}

private def readDual (J : Submodule ℝ Z) (N : ℕ) :
    ((J × E N) →L[ℝ] ℝ) →L[ℝ] ((J →L[ℝ] ℝ) × (Fin N → ℝ)) :=
  ((ContinuousLinearMap.inl ℝ J (E N)).precomp ℝ).prod
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ
      ((0 : J),EuclideanSpace.single i 1))

private theorem readZero {l : (J × E N) →L[ℝ] ℝ} (h : readDual J N l = 0) : l = 0 := by
  apply ContinuousLinearMap.ext
  rintro ⟨u,v⟩
  have hu : l (u,0) = 0 := DFunLike.congr_fun (congrArg Prod.fst h) u
  have hv (j : Fin N) : l (0,EuclideanSpace.single j 1) = 0 := congrFun (congrArg Prod.snd h) j
  have sum : (u,v) = (u,(0 : E N)) + ∑ j : Fin N, v j • ((0 : J),EuclideanSpace.single j 1) := by
    ext i <;> simp [Prod.fst_sum,Prod.snd_sum,Pi.single_apply]
  rw [sum,map_add,hu,zero_add,map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_smul,hv,smul_zero]

private def inc (J : Submodule ℝ Z) (N : ℕ) :=
  J.subtypeL.prodMap (ContinuousLinearMap.id ℝ (E N))

private theorem pointD (x : Coord I J) (y : J × E N) :
    HasFDerivAt (point x) (inc J N) y := by
  have h := (hasFDerivAt_const ((x.1 : Z),(0 : E N)) y (𝕜 := ℝ)).add (inc J N).hasFDerivAt
  rw [zero_add] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun z => Prod.ext rfl (zero_add z.2).symm)

private theorem readPhase (hf : DifferentiableAt ℝ φ (point x y)) :
    readDual J N (fderiv ℝ (phase φ x) y) = gradient J φ (point x y) - (x.2,0) := by
  let l := x.2.comp (ContinuousLinearMap.fst ℝ J (E N))
  have d := (hf.hasFDerivAt.comp y (pointD x y)).sub l.hasFDerivAt
  have dz := hf.hasFDerivAt.comp (f := fun z => (z,y.2)) (point x y).1
    ((hasFDerivAt_id (𝕜 := ℝ) (point x y).1).prodMk (hasFDerivAt_const y.2 _))
  rw [show fderiv ℝ (phase φ x) y = _ from d.fderiv]
  apply Prod.ext
  · ext u
    change _ = (fderiv ℝ (fun z => φ (z,y.2)) (point x y).1) u - x.2 u
    rw [show fderiv ℝ (fun z => φ (z,y.2)) (point x y).1 = _ from dz.fderiv]
    rfl
  · funext j
    change fderiv ℝ φ (point x y) ((0 : J).val,EuclideanSpace.single j 1) - x.2 0 =
      phasePartial φ j (point x y) - 0
    rw [map_zero]; rfl

private theorem smoothPoint (x : Coord I J) :
    ContDiff ℝ ∞ (point (N := N) x) := by
  change ContDiff ℝ ∞ (fun y : J × E N => ((x.1 : Z) + J.subtypeL y.1,y.2))
  fun_prop

private theorem phaseSmooth (h : IsPhase Ω φ) (hy : point x y ∈ Ω) :
    ContDiffAt ℝ ∞ (phase φ x) y :=
  ((h.2.1.contDiffAt (h.1.1.mem_nhds hy)).comp y (smoothPoint x).contDiffAt).sub
    (x.2.comp (ContinuousLinearMap.fst ℝ J (E N))).contDiff.contDiffAt

private theorem compareDerivs {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : P →L[ℝ] W} {f : U → P} {b : U → V} {i : U →L[ℝ] V}
    {g : V → W} {c : W} {a : U}
    (df : DifferentiableAt ℝ f a) (db : HasFDerivAt b i a)
    (dg : DifferentiableAt ℝ g (b a)) (eq : r ∘ f =ᶠ[𝓝 a] ((g ∘ b) - fun _ => c))
    (u : U) : fderiv ℝ g (b a) (i u) = r (fderiv ℝ f a u) := by
  have d := (dg.hasFDerivAt.comp a db).sub (hasFDerivAt_const c a)
  have he := (d.congr_of_eventuallyEq eq).unique (r.hasFDerivAt.comp a df.hasFDerivAt)
  rw [sub_zero] at he
  exact DFunLike.congr_fun he u

private theorem gradDiff (h : IsPhase Ω φ) (hy : point x y ∈ Ω) :
    DifferentiableAt ℝ (gradient J φ) (point x y) := by
  obtain ⟨dl,dt⟩ := liftDiff h hy
  let b : (Z →L[ℝ] ℝ) →L[ℝ] (J →L[ℝ] ℝ) := J.subtypeL.precomp ℝ
  have dg :=
    (post (X := Z × E N) (Y := Z →L[ℝ] ℝ) (Z := J →L[ℝ] ℝ) dl.hasFDerivAt.snd b).prodMk dt.hasFDerivAt
  exact dg.differentiableAt

private theorem readNear (h : IsPhase Ω φ) (hy : point x y ∈ Ω) :
    (readDual J N) ∘ fderiv ℝ (phase φ x) =ᶠ[𝓝 y]
      ((gradient J φ ∘ point x) - fun _ => (x.2,0)) := by
    filter_upwards [(pointD x y).continuousAt.eventually (h.1.1.eventually_mem hy)] with z hz
    exact readPhase (x := x) (y := z) ((h.2.1.contDiffAt (h.1.1.mem_nhds hz)).differentiableAt (by simp))

private theorem readHess (h : IsPhase Ω φ) (hy : point x y ∈ Ω) (u : J × E N) :
    hessian J φ (point x y) u = readDual J N (hess (phase φ x) y u) := by
  have dd := ((phaseSmooth h hy).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  exact compareDerivs (r := readDual J N) (g := gradient J φ) (f := fderiv ℝ (phase φ x))
    (b := point x) (c := (x.2,0)) dd (pointD x y) (gradDiff h hy) (readNear h hy) u

private theorem kernelPhase (h : IsPhase Ω φ) (hy : point x y ∈ Ω) (u : J × E N) :
    u ∈ LinearMap.ker (hessian J φ (point x y)) ↔ hess (phase φ x) y u = 0 := by
  have hu := readHess h hy u
  rw [LinearMap.mem_ker,hu]
  exact ⟨readZero,fun e => by rw [e,map_zero]⟩

private theorem liftSmooth (h : IsPhase Ω φ) {q : Z × E N} (hq : q ∈ Ω) :
    ContDiffAt ℝ ∞ (phaseLift φ) q := by
  let i := ContinuousLinearMap.inl ℝ Z (E N)
  have eq : phaseLift φ =ᶠ[𝓝 q] (fun p => (p.1,(fderiv ℝ φ p).comp i)) := by
    filter_upwards [h.1.1.eventually_mem hq] with p hp
    have df := ((h.2.1.contDiffAt (h.1.1.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    exact Prod.ext rfl (df.comp p.1 ((hasFDerivAt_id _).prodMk (hasFDerivAt_const p.2 p.1))).fderiv
  have d := (h.2.1.contDiffAt (h.1.1.mem_nhds hq)).fderiv_right (m := ∞) (by simp)
  exact (contDiffAt_fst.prodMk (d.clm_comp contDiffAt_const)).congr_of_eventuallyEq eq

variable {A : Z →L[ℝ] I} {B : Z →L[ℝ] J} {g : Coord I J → Cot Z} {q : Z × E N}

private theorem projections (h : IsCompl I J) (hs : ∀ z, (A z : Z) + (B z : Z) = z) :
    (∀ j : J, A j = 0) ∧ ∀ j : J, B j = j := by
  have ha (j : J) : A j = 0 := by
    have eq := congrArg (I.projectionOnto J h) (hs j)
    rwa [map_add,Submodule.projectionOnto_apply_left,Submodule.projectionOnto_apply_right,
      Submodule.projectionOnto_apply_right,add_zero] at eq
  exact ⟨ha,fun j => Subtype.ext (by simpa [ha j] using hs j)⟩

private theorem smoothPost {a : P} {f : P → W} (hf : ContDiffAt ℝ ∞ f a)
    (b : W →L[ℝ] Z) : ContDiffAt ℝ ∞ (b ∘ f) a :=
  b.contDiff.contDiffAt.comp a hf

set_option maxHeartbeats 900000 in
private theorem centers (h : IsCleanPhase Ω φ e Λ) (hq : q ∈ criticalSet Ω φ)
    (hc : IsCompl I J) (hs : ∀ z, (A z : Z) + (B z : Z) = z)
    (hm : project I J A (phaseLift φ q) = x)
    (dg : DifferentiableAt ℝ g (project I J A (phaseLift φ q)))
    (he : ∀ᶠ v in 𝓝 (phaseLift φ q), v ∈ Λ → g (project I J A v) = v)
    {K : Submodule ℝ (J × E N)} (hk : finrank ℝ K = e)
    (hk' : K.map (J.subtype.prodMap (LinearMap.id : E N →ₗ[ℝ] E N)) = fiberTangent φ q)
    (L : J × E N →L[ℝ] K) (hl : ∀ t : K, L t = t) :
    ∃ c : Coord I J × K → J × E N, c (x,L (B q.1,q.2)) = (B q.1,q.2) ∧
      ∀ᶠ a in 𝓝 (x,L (B q.1,q.2)), ContDiffAt ℝ ∞ c a ∧ L (c a) = a.2 ∧
        point a.1 (c a) ∈ stationaryFiber Ω φ (g a.1) ∧
        phase φ a.1 (c a) = generating I J B g a.1 ∧
        gradient J φ (point a.1 (c a)) = (a.1.2,0) := by
  let m := project I J A
  let b := B.prodMap (ContinuousLinearMap.id ℝ (E N))
  let l := L.comp b
  let F := fun z => (m (phaseLift φ z),l z)
  have sf : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ F z := by
    filter_upwards [h.1.1.1.eventually_mem hq.1] with z hz
    have sm := smoothPost (P := Z × E N) (W := Cot Z) (Z := Coord I J) (liftSmooth h.1 hz) m
    exact sm.prodMk l.contDiff.contDiffAt
  have df := (post (X := Z × E N) (Y := Cot Z) (Z := Coord I J) (liftDiff h.1 hq.1).1.hasFDerivAt m).prodMk l.hasFDerivAt
  have inj : ∀ v ∈ LinearMap.ker (phaseThetaDifferential φ q), fderiv ℝ F q v = 0 → v = 0 := by
    intro v hv hz
    rw [show fderiv ℝ F q = _ from df.fderiv] at hz
    have hz1 : m (fderiv ℝ (phaseLift φ) q v) = 0 := congrArg Prod.fst hz
    have hz2 : l v = 0 := congrArg Prod.snd hz
    have ht := tangent_retract (Z := Cot Z) (Y := Coord I J) (m := m) (g := g) (h.2.2.2.2 q hq).2.2.1 dg he
      (fderiv ℝ (phaseLift φ) q v) ⟨⟨v,hv⟩,rfl⟩
    rw [hz1,map_zero] at ht
    have hv' : v ∈ fiberTangent φ q := ⟨hv,ht.symm⟩
    rw [← hk'] at hv'
    obtain ⟨u,hu,rfl⟩ := hv'
    have eq : L (B u.1,u.2) = 0 := hz2
    rw [(projections hc hs).2,Prod.mk.eta,hl ⟨u,hu⟩] at eq
    have hu0 : u = 0 := congrArg Subtype.val eq
    rw [hu0,map_zero]
  obtain ⟨r,hr,hr'⟩ := sectionOfPatch (h.2.2.2.2 q hq).2.1 sf
    (by rw [finrank_prod,dimCoord hc,hk]) inj
  have f0 : F q = (x,L (B q.1,q.2)) := Prod.ext hm rfl
  rw [f0] at hr hr'
  refine ⟨b ∘ r,congrArg b hr,?_⟩
  have tr := hr'.self_of_nhds.1.continuousAt.tendsto
  rw [hr] at tr
  filter_upwards [hr',tr.eventually ((liftDiff h.1 hq.1).1.continuousAt.eventually he)] with a ha ea
  have ma : m (phaseLift φ (r a)) = a.1 := congrArg Prod.fst ha.2.2
  have ga := ea (by rw [← h.2.2.1]; exact ⟨_,ha.2.1,rfl⟩)
  change g (m _) = _ at ga
  rw [ma] at ga
  have pa : point a.1 ((b ∘ r) a) = r a := by
    have ea : A (r a).1 = a.1.1 := congrArg Prod.fst ma
    apply Prod.ext
    · change (a.1.1 : Z) + (B (r a).1 : Z) = _
      rw [← ea,hs]
    · rfl
  refine ⟨b.contDiff.contDiffAt.comp _ ha.1,congrArg Prod.snd ha.2.2,?_⟩
  unfold phase
  rw [pa]
  refine ⟨⟨ha.2.1,ga.symm⟩,?_,Prod.ext (congrArg Prod.snd ma) (funext ha.2.1.2)⟩
  rw [euler h.1 ha.2.1,zero_sub,generating,ga]; rfl

set_option maxHeartbeats 500000 in
private theorem centerReduction (h : IsPhase Ω φ)
    {K W : Submodule ℝ (J × E N)} (hw : IsCompl K W)
    {c : Coord I J × K → J × E N} {p : Coord I J × K}
    (hc : ∀ᶠ a in 𝓝 p, ContDiffAt ℝ ∞ c a ∧ point a.1 (c a) ∈ Ω ∧
      gradient J φ (point a.1 (c a)) = (a.1.2,0))
    (hk : K = LinearMap.ker (hessian J φ (point p.1 (c p)))) :
    Reduction (fun a (w : W) => phase φ a.1 (c a + w)) p := by
  let f := fun a : Coord I J × K => fun w : W => phase φ a.1 (c a + w)
  have crit (a : Coord I J × K) (ha : point a.1 (c a) ∈ Ω)
      (he : gradient J φ (point a.1 (c a)) = (a.1.2,0)) :
      fderiv ℝ (phase φ a.1) (c a) = 0 := by
    apply readZero
    rw [readPhase ((h.2.1.contDiffAt (h.1.1.mem_nhds ha)).differentiableAt (by simp)),he,sub_self]
  have hp := hc.self_of_nhds
  have hs : ∀ᶠ z in 𝓝 (c p), ContDiffAt ℝ ∞ (phase φ p.1) z :=
    ((pointD _ _).continuousAt.eventually (h.1.1.eventually_mem hp.2.1)).mono
      fun _ hz => phaseSmooth h hz
  have hr : RegularCenter (f p) := regularSlice hs (crit p hp.2.1 hp.2.2)
    (fun u => (SetLike.ext_iff.mp hk u).trans (kernelPhase h hp.2.1 u)) hw
  refine reduceFamily (f := f) ?_ ?_ hr
  · let Y := fun z : (Coord I J × K) × W => c z.1 + W.subtypeL z.2
    let Q := fun z : (Coord I J × K) × W => point z.1.1 (Y z)
    have sy : ∀ᶠ z in 𝓝 (p,(0 : W)), ContDiffAt ℝ ∞ Y z := by
      filter_upwards [continuousAt_fst.eventually hc] with z hz
      exact (hz.1.comp z contDiffAt_fst).add (W.subtypeL.contDiff.contDiffAt.comp z contDiffAt_snd)
    have sq : ∀ᶠ z in 𝓝 (p,(0 : W)), ContDiffAt ℝ ∞ Q z := by
      filter_upwards [sy] with z hz
      exact ((I.subtypeL.contDiff.contDiffAt.comp z contDiffAt_fst.fst.fst).add
        (J.subtypeL.contDiff.contDiffAt.comp z hz.fst)).prodMk hz.snd
    have hq : Q (p,0) ∈ Ω := by simpa [Q,Y] using hp.2.1
    filter_upwards [sy,sq,sq.self_of_nhds.continuousAt.eventually (h.1.1.eventually_mem hq)]
      with z hy hz hmem
    exact ((h.2.1.contDiffAt (h.1.1.mem_nhds hmem)).comp z hz).sub
      (contDiffAt_fst.fst.snd.clm_apply hy.fst)
  · filter_upwards [hc] with a ha
    dsimp only [f]
    rw [sliceDeriv W ((phaseSmooth h ha.2.1).differentiableAt (by simp)),crit a ha.2.1 ha.2.2]
    rfl

set_option maxHeartbeats 700000 in
theorem normalQuadratic : Expected := by
  intro Z _ _ _ I J N e Ω φ Λ A B g x q h hc hs hq hx hg hi
  have eq : phaseLift φ q = g x := hq.2
  have hm : project I J A (phaseLift φ q) = x := by rw [eq,hx]
  have dg : DifferentiableAt ℝ g (project I J A (phaseLift φ q)) := by
    rw [hm]; exact hg.self_of_nhds.differentiableAt (by simp)
  rw [← eq] at hi
  let K := LinearMap.ker (hessian J φ q)
  have ker := kernelEq (A := A) (g := g) h hq.1 (projections hc hs).1 dg hi
  have hk := fiberDim h hq.1
  let i := J.subtype.prodMap (LinearMap.id : E N →ₗ[ℝ] E N)
  have ii : Function.Injective i := fun u v huv =>
    Prod.ext (Subtype.ext (congrArg Prod.fst huv)) (congrArg (@Prod.snd Z (E N)) huv)
  rw [← ker,mappedDim i _ ii] at hk
  obtain ⟨W,hw⟩ := K.exists_isCompl
  let L := (K.projectionOnto W hw).toContinuousLinearMap
  have hl : ∀ t : K, L t = t := Submodule.projectionOnto_apply_left hw
  obtain ⟨c,ce,cp⟩ := centers h hq.1 hc hs hm dg hi (K := K) hk ker L hl
  have dim := Submodule.finrank_add_eq_of_isCompl hw
  rw [show finrank ℝ K = e from hk,finrank_prod,show finrank ℝ (E N) = N by simp [E]] at dim
  refine ⟨K,W,L,c,hk,by omega,hl,Submodule.ker_projectionOnto hw,ce,
    cp.mono (fun a ha => ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1⟩),?_⟩
  apply centerReduction h.1 hw (cp.mono fun a ha => ⟨ha.1,ha.2.2.1.1.1,ha.2.2.2.2⟩)
  have pq : point x (B q.1,q.2) = q := by
    have ea : A q.1 = x.1 := congrArg Prod.fst hm
    unfold point
    rw [← ea,hs]
  dsimp only
  rw [ce,pq]

end JointExpansions.AN19.Normal
