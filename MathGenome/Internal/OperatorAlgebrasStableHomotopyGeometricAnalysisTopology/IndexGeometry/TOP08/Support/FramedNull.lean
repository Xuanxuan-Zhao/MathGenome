import Mathlib.Analysis.Normed.Module.Connected
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativePosition
import Mathlib.Topology.TietzeExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Intersections
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedBands
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedCollar

noncomputable section
namespace IndexGeometry.TOP08.FramedNull
open FramedSumSpec IndexGeometry.TOP08.Geometry GEO12 IntersectionSpec
open JointTopology.Homotopy.HCover.Spec P202Specs.Topology
open scoped Manifold ContDiff Classical Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {m : ℕ} {R : NormalMapSpec.Representative m A} {b : R.M}
  {P : Space} {S : FramedSumSpec.Sphere P} {h : P.dim + P.dim = R.M.dim}
  {n q k : ℕ}

private theorem bound (y : Disk k) : ‖y.val‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall,dist_zero_right] using y.property

theorem null_disk (a : Fin n → Core S R b) (c : Core S R b)
    (g : C(Disk P.dim, Total b)) (hl : ∀ x, c.lift x = g (S.rim x))
    (hf : ∀ y, c.fill y = R.f (down (g y))) : SumCore a [] c := by
  let o : Disk P.dim := ⟨0, by simp⟩
  let W : C(Time × Disk P.dim, Disk P.dim) :=
    ⟨fun p => ⟨(1-p.1.val) • p.2.val,by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr p.1.property.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ p.1.property.1)).trans (bound _)⟩,
      by fun_prop⟩
  have w0 (y) : W (0,y) = y := by ext i; simp [W]
  have w1 (y) : W (1,y) = o := by ext i; simp [W,o]
  let z : Core S R b := ⟨ContinuousMap.const _ (g o),ContinuousMap.const _ (c.fill o),
    fun _ => hf o⟩
  refine .nil c z (g o) ?_ (fun _ => rfl) (fun _ => hf o)
  let H : C(Time × P,Total b) := ⟨fun p => g (W (p.1,S.rim p.2)),by fun_prop⟩
  refine ⟨⟨H,?_,?_⟩,⟨c.fill.comp W,?_,?_⟩,fun t x => hf (W (t,S.rim x))⟩
  · intro x
    exact (congrArg g (w0 _)).trans (hl x).symm
  · intro x
    exact congrArg g (w1 _)
  · exact fun y => congrArg c.fill (w0 y)
  · exact fun y => congrArg c.fill (w1 y)

open Set Filter
/-- Conjugate a triangular involution by a shear. No unit constraint
on v is needed for invertibility, including at the centre of the disk. -/
def radialSwap (v : E k) : (E k × ℝ) ≃ₗ[ℝ] (E k × ℝ) :=
  let A := LinearEquiv.prodComm ℝ (E k) ℝ
  let B := (LinearEquiv.refl ℝ ℝ).skewProd (LinearEquiv.refl ℝ (E k))
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v)
  let U := A.trans (B.trans A.symm)
  let L : E k →ₗ[ℝ] ℝ := ∑ i, v i • LinearMap.proj i
  U.trans (((LinearEquiv.refl ℝ (E k)).skewProd (LinearEquiv.neg ℝ) L).trans U.symm)

theorem radialSwap_apply (v w : E k) (r : ℝ) :
    radialSwap v (w,r) =
      let s := -r + ∑ i, v i * (w + r • v) i
      (w + r • v - s • v,s) := by
  simp [radialSwap,LinearMap.sum_apply]

theorem radialSwap_unit (v w : E k) (t r : ℝ) (hv : ∑ i, (v i)^2 = 1)
    (hw : ∑ i, v i * w i = 0) :
    radialSwap v (w + t • v,r) = (w + r • v,t) := by
  have e : ∑ i, v i * (w + t • v + r • v) i = t+r := by
    calc
      _ = ∑ i, (v i*w i + t*(v i)^2 + r*(v i)^2) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
        ← Finset.mul_sum,hw,hv]; ring
  rw [radialSwap_apply]
  dsimp only
  rw [e,show -r + (t+r) = t by ring]
  exact Prod.ext (by simp only; abel) rfl

theorem radialSwap_continuous :
    Continuous (fun z : E k × E k × ℝ => radialSwap z.1 z.2) := by
  simp_rw [show ∀ z : E k × E k × ℝ, radialSwap z.1 z.2 =
      radialSwap z.1 (z.2.1,z.2.2) from fun _ => rfl,radialSwap_apply]
  fun_prop

theorem radial_extension (S : FramedSumSpec.Sphere P) :
    ∃ v : C(Disk P.dim,E (P.dim+1)), ∀ x, v (S.rim x) = S.radial x := by
  let : CompactSpace P := S.closed.1
  obtain ⟨v,hv⟩ := ContinuousMap.exists_extension'
    (S.rim.continuous.isClosedEmbedding (FramedCollar.rim_injective S))
    (⟨S.radial,S.smooth.continuous⟩ : C(P,E (P.dim+1)))
  exact ⟨v,congrFun hv⟩

theorem tangent_perp (S : FramedSumSpec.Sphere P) (x : P) (w : Tangent P x) :
    ∑ i, S.radial x i * NormalSpec.derivative P S.radial x w i = 0 := by
  let a := extChartAt P.model x
  let F := S.radial ∘ a.symm
  have hi : P.model.IsInteriorPoint x := by
    apply (P.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    change x ∉ P.model.boundary P
    simp [S.closed.2]
  have nh := range_mem_nhds_isInteriorPoint hi
  have cf : ContDiffAt ℝ ∞ F (a x) :=
    ((S.smooth _).comp _ ((contMDiffWithinAt_extChartAt_symm_range_self x).contMDiffAt nh)).contDiffAt
  have eq := ((S.smooth x).mdifferentiableAt (by simp)).mfderiv_abuse
  rw [fderivWithin_of_mem_nhds nh] at eq
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
      Function.id_comp] at eq
  have e : F (a x) = S.radial x := by
    unfold F
    rw [Function.comp_apply,a.left_inv (mem_extChartAt_source x)]
  let L (i : Fin (P.dim+1)) := ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (P.dim+1) => ℝ) i
  have d (i) := ((L i).hasFDerivAt.comp (a x) (cf.differentiableAt (by simp)).hasFDerivAt).pow 2
  have ds := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => d i)
  have unit : (fun z => ∑ i, ((L i ∘ F) z)^2) = fun _ => (1:ℝ) := by
    funext z
    have h : F z ∈ Set.range S.radial := Set.mem_range_self _
    rw [S.onto] at h
    exact h
  rw [unit] at ds
  have hz := ds.unique (hasFDerivAt_const (1:ℝ) (a x))
  have hz' := DFunLike.congr_fun hz (show E P.dim from w)
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,Function.comp_apply,e,L,ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.zero_apply, Nat.reduceSub,pow_one,two_smul,add_mul,
    Finset.sum_add_distrib] at hz'
  change ∑ i, S.radial x i * mfderiv P.model 𝓘(ℝ,E (P.dim+1)) S.radial x w i = 0
  rw [eq]
  change ∑ i, S.radial x i * fderiv ℝ F (a x) (show E P.dim from w) i = 0
  linarith

theorem radialSwap_boundary (S : FramedSumSpec.Sphere P)
    (v : C(Disk P.dim,E (P.dim+1))) (hv : ∀ x, v (S.rim x) = S.radial x)
    (x : P) (w : Tangent P x) (t r : ℝ) :
    radialSwap (v (S.rim x)) (NormalSpec.derivative P S.radial x w + t • S.radial x,r) =
      (NormalSpec.derivative P S.radial x w + r • S.radial x,t) := by
  have mem : S.radial x ∈ Set.range S.radial := Set.mem_range_self x
  rw [S.onto] at mem
  have unit : ∑ i, (S.radial x i)^2 = 1 := mem
  exact (congrArg (fun u => radialSwap u
    (NormalSpec.derivative P S.radial x w + t • S.radial x,r)) (hv x)).trans
    (radialSwap_unit (S.radial x) (NormalSpec.derivative P S.radial x w) t r
      unit (tangent_perp S x w))


open IntersectionFundamental (mat mat_comp coord coord_unit triv chartSign_eq frameSign
  frameSign_stable sign_mul sign_stable)

private theorem mat_id (k : ℕ) : (mat (ContinuousLinearMap.id ℝ (E k))).det = 1 := by
  change (LinearMap.toMatrix' (LinearMap.id (R:=ℝ) (M:=E k))).det = 1
  rw [LinearMap.toMatrix'_id,Matrix.det_one]

theorem change_det {M : Space} {k : ℕ} (h : k+k=M.dim)
    (A B : E k →L[ℝ] E M.dim) (D T : E k →L[ℝ] E k) :
    (block h (A.comp D) (B.comp T)).det =
      (block h A B).det * ((mat D).det * (mat T).det) := by
  have eq := Intersections.block_change h (A.comp D) A (B.comp T) B D T
    (ContinuousLinearMap.id ℝ _) rfl rfl
  have one : (mat (ContinuousLinearMap.id ℝ (E M.dim))).det = 1 := by
    change (LinearMap.toMatrix' (LinearMap.id (R:=ℝ) (M:=E M.dim))).det = 1
    rw [LinearMap.toMatrix'_id,Matrix.det_one]
  rwa [one,one_mul] at eq

def columns {k m : ℕ} (u : Fin k → E m) : E k →L[ℝ] E m :=
  LinearMap.toContinuousLinearMap (LinearMap.pi fun i =>
    ∑ j, (u j i) • LinearMap.proj j)

theorem columns_apply {k m : ℕ} (u : Fin k → E m) (v : E k) :
    columns u v = ∑ i, v i • u i := by
  ext i
  simp [columns,LinearMap.sum_apply,Finset.sum_apply,mul_comm]

theorem frame_det_general (h : P.dim+P.dim=R.M.dim) {f : C(P,Total b)}
    {N : Fin P.dim → P → E R.M.dim} (fr : Framing f N) (x : P) :
    (block h (derivative f x) (columns (fun i => N i x))).det ≠ 0 := by
  let M := block h (derivative f x) (columns (fun i => N i x))
  have onto : Function.Surjective M.mulVecLin := by
    intro y
    obtain ⟨⟨u,v⟩,rfl⟩ := (fr.2 x).2 y
    change derivative f x u + ∑ i, v i • N i x ∈ LinearMap.range M.mulVecLin
    apply Submodule.add_mem
    · have eu : ∑ i, u i • (Pi.single i 1 : E P.dim) = u := by
        simpa [Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin P.dim)).sum_repr u
      rw [← eu,map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul]
      apply Submodule.smul_mem
      refine ⟨Pi.single (finCongr h (Fin.castAdd P.dim i)) 1,?_⟩
      rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
      ext j
      simp [Matrix.col,M,block,finCongr]
    · apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      refine ⟨Pi.single (finCongr h (Fin.natAdd P.dim i)) 1,?_⟩
      rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
      ext j
      simp only [Matrix.col,Matrix.transpose_apply,M,block,Matrix.of_apply,finCongr,Equiv.coe_fn_mk,Fin.cast_cast,Fin.cast_refl,id_eq,Fin.append_right]
      have col : columns (fun i => N i x) (Pi.single i 1) = N i x := by
        rw [columns_apply]; simp [Pi.single_apply]
      exact congrFun col j
  exact ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_surjective_iff_isUnit.mp onto)).ne_zero

variable {I : Type} [Finite I] [ConnectedSpace R.M]
open FramedCollar (SplitIso down_cont V)

/-- A disk in the cover determines the core of a null representative. -/
def liftedCore (S : FramedSumSpec.Sphere P) (R : NormalMapSpec.Representative m A)
    [ConnectedSpace R.M] {b : R.M} (g : C(Disk P.dim, Total b)) : Core S R b where
  lift := g.comp S.rim
  fill := ⟨fun y => R.f (down (g y)),R.f.continuous.comp ((down_cont b).comp g.continuous)⟩
  edge _ := rfl

theorem liftedCore_null (a : Fin n → Core S R b) (g : C(Disk P.dim, Total b)) :
    SumCore a [] (liftedCore S R g) :=
  null_disk a _ g (fun _ => rfl) (fun _ => rfl)

private def regroup {U W Y Z : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z]
    (B : (U × W) ≃ₗ[ℝ] (Y × ℝ)) :
    (U × W × Z × E 0) ≃ₗ[ℝ] ((Y × Z) × ℝ × E 0) where
  toFun p := (((B (p.1,p.2.1)).1,p.2.2.1),(B (p.1,p.2.1)).2,p.2.2.2)
  invFun p := ((B.symm (p.1.1,p.2.1)).1,(B.symm (p.1.1,p.2.1)).2,p.1.2,p.2.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, ← Prod.mk_add_mk, map_add] <;> rfl
  map_smul' r p := by simp only [Prod.smul_fst, Prod.smul_snd, ← Prod.smul_mk, map_smul] <;> rfl


/-- Turn a stabilized tangent frame on a lifted disk into the normal
comparison required by Extends. The actual normal identification
is used pointwise on the entire disk. -/
theorem liftedCore_extends (g : C(Disk P.dim, Total b)) (N : Fin P.dim → P → E R.M.dim)
    (B : Disk P.dim → (E (P.dim+1) × E P.dim) ≃ₗ[ℝ] (E R.M.dim × ℝ))
    (ct : Continuous fun q : Disk P.dim × E (P.dim+1) × E P.dim =>
      (⟨down (g q.1),(B q.1 q.2).1⟩ : TangentBundle R.M.model R.M))
    (cr : Continuous fun q : Disk P.dim × E (P.dim+1) × E P.dim => (B q.1 q.2).2)
    (edge : ∀ x (w : Tangent P x) (t : ℝ) (r : E P.dim),
      B (S.rim x) (NormalSpec.derivative P S.radial x w + t • S.radial x,r) =
        (derivative (g.comp S.rim) x w + ∑ i, r i • N i x,t)) :
    Extends (liftedCore S R g) N := by
  let : CompactSpace R.M := R.compact
  choose L hL using ((NormalBundles.ambient R.M).2 _ R.b.emb R.b.regular).2
  let T (y : Disk P.dim) :=
    let x := down (g y)
    let F := ((LinearEquiv.refl ℝ (E R.M.dim)).prodCongr (R.b.iso x).symm).trans (L x)
    (regroup (Z := (V R).Fiber (R.f x)) (B y)).trans
      (F.prodCongr (LinearEquiv.refl ℝ (ℝ × E 0)))
  refine ⟨0,T,?_,?_⟩
  · intro Y _ p v cv l r z
    let y := fun u => down (g (p u))
    have cy : Continuous y := (down_cont b).comp (g.continuous.comp p.continuous)
    have cn : Continuous fun u => ((R.b.iso (y u)).symm (v u)).val :=
      R.b.inverse.comp ((TOP05.Transport.pull_cont (V R) R.f y cy v).mpr cv)
    let A' := fun q : TangentBundle R.M.model R.M =>
      NormalSpec.derivative R.M R.b.emb q.proj q.2
    have cA : Continuous A' :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E R.b.ambient)).continuous.snd.comp
        (R.b.regular.1.continuous_tangentMap (by simp))
    have cp := p.continuous.prodMk (l.continuous.prodMk r.continuous)
    apply (((cA.comp (ct.comp cp)).add cn).prodMk ((cr.comp cp).prodMk z.continuous)).congr
    intro u
    change (_,_,_) = (L (y u) ((B (p u) (l u,r u)).1,(R.b.iso (y u)).symm (v u)),
      (B (p u) (l u,r u)).2,z u)
    rw [hL]
    rfl
  · intro x w t r v z u hu
    let y := down (g (S.rim x))
    have eq : u = R.b.iso y v := eq_of_heq hu
    subst u
    let l := NormalSpec.derivative P S.radial x w + t • S.radial x
    change (L y ((B (S.rim x) (l,r)).1,(R.b.iso y).symm (R.b.iso y v)),
      (B (S.rim x) (l,r)).2,z) = _
    unfold l
    rw [edge,LinearEquiv.symm_apply_apply,hL]
    rfl

/-- An ambient chart frame along a little bounding disk, with a
distinguished radial normal. -/
def roundComparison {k d : ℕ} (A : E k ≃ₗ[ℝ] (ℝ × E (k-1)))
    (B : (E (k+1) × E (k-1)) ≃ₗ[ℝ] E d) (U : (E (k+1) × ℝ) ≃ₗ[ℝ] (E (k+1) × ℝ)) :
    (E (k+1) × E k) ≃ₗ[ℝ] (E d × ℝ) :=
  ((LinearEquiv.refl ℝ _).prodCongr A).trans
    ((LinearEquiv.prodAssoc ℝ _ _ _).symm.trans
      (((U).prodCongr (LinearEquiv.refl ℝ _)).trans
        ((LinearEquiv.prodAssoc ℝ _ _ _).trans
          (((LinearEquiv.refl ℝ _).prodCongr (LinearEquiv.prodComm ℝ _ _)).trans
            ((LinearEquiv.prodAssoc ℝ _ _ _).symm.trans
              (B.prodCongr (LinearEquiv.refl ℝ _)))))))

theorem round_apply {k d : ℕ} (A : E k ≃ₗ[ℝ] (ℝ × E (k-1)))
    (B : (E (k+1) × E (k-1)) ≃ₗ[ℝ] E d) (U : (E (k+1) × ℝ) ≃ₗ[ℝ] (E (k+1) × ℝ)) (l : E (k+1)) (r : E k) :
    roundComparison A B U (l,r) = (B ((U (l,(A r).1)).1,(A r).2),
      (U (l,(A r).1)).2) := rfl

variable (A₀ : E P.dim ≃ₗ[ℝ] (ℝ × E (P.dim-1)))
  (B₀ : Disk P.dim → (E (P.dim+1) × E (P.dim-1)) ≃ₗ[ℝ] E R.M.dim)
  (g : C(Disk P.dim,Total b)) (v : C(Disk P.dim,E (P.dim+1)))

def roundNormals (S : FramedSumSpec.Sphere P)
    (A₀ : E P.dim ≃ₗ[ℝ] (ℝ × E (P.dim-1)))
    (B₀ : Disk P.dim → (E (P.dim+1) × E (P.dim-1)) ≃ₗ[ℝ] E R.M.dim)
    (i : Fin P.dim) (x : P) : E R.M.dim :=
  let r := A₀ (Pi.single i 1)
  B₀ (S.rim x) (r.1 • S.radial x,r.2)

theorem round_sum (x : P) (r : E P.dim) :
    ∑ i, r i • roundNormals (R:=R) S A₀ B₀ i x =
      B₀ (S.rim x) ((A₀ r).1 • S.radial x,(A₀ r).2) := by
  let F : E P.dim →ₗ[ℝ] E R.M.dim := {
    toFun z := B₀ (S.rim x) ((A₀ z).1 • S.radial x,(A₀ z).2)
    map_add' z w := by simp only [map_add,Prod.fst_add,Prod.snd_add,add_smul,← Prod.mk_add_mk]
    map_smul' t z := by simp only [map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul, mul_smul,← Prod.smul_mk]; rfl }
  have eq : ∑ i, r i • (Pi.single i 1 : E P.dim) = r := by
    simpa [Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin P.dim)).sum_repr r
  have h := congrArg F eq
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h


theorem round_extends_of_swap
    (U : E (P.dim+1) → (E (P.dim+1) × ℝ) ≃ₗ[ℝ] (E (P.dim+1) × ℝ))
    (cu : Continuous fun q : E (P.dim+1) × E (P.dim+1) × ℝ => U q.1 q.2)
    (eu : ∀ x (w : Tangent P x) (t r : ℝ),
      U (v (S.rim x)) (NormalSpec.derivative P S.radial x w + t • S.radial x,r) =
        (NormalSpec.derivative P S.radial x w + r • S.radial x,t))
    (ct : Continuous fun q : Disk P.dim × E (P.dim+1) × E (P.dim-1) =>
      (⟨down (g q.1),B₀ q.1 q.2⟩ : TangentBundle R.M.model R.M))
    (dr : ∀ x (w : Tangent P x), derivative (g.comp S.rim) x w =
      B₀ (S.rim x) (NormalSpec.derivative P S.radial x w,0)) :
    Extends (liftedCore S R g) (roundNormals (R:=R) S A₀ B₀) := by
  let Y := Disk P.dim × E (P.dim+1) × E P.dim
  let l := fun q : Y => q.2.1
  let r := fun q : Y => A₀ q.2.2
  have cl : Continuous l := continuous_snd.fst
  have cr : Continuous r := A₀.toContinuousLinearEquiv.continuous.comp continuous_snd.snd
  let f := fun q : Y => U (v q.1) (l q,(r q).1)
  have cf : Continuous f := cu.comp ((v.continuous.comp continuous_fst).prodMk (cl.prodMk cr.fst))
  refine liftedCore_extends (S:=S) (R:=R) g (roundNormals (R:=R) S A₀ B₀)
    (fun y => roundComparison A₀ (B₀ y) (U (v y)))
    (ct.comp (continuous_fst.prodMk (cf.fst.prodMk cr.snd))) cf.snd ?_
  intro x w t z
  rw [round_apply,eu,dr,round_sum,← map_add]
  simp

theorem round_extends
    (hv : ∀ x, v (S.rim x) = S.radial x)
    (ct : Continuous fun q : Disk P.dim × E (P.dim+1) × E (P.dim-1) =>
      (⟨down (g q.1),B₀ q.1 q.2⟩ : TangentBundle R.M.model R.M))
    (dr : ∀ x (w : Tangent P x), derivative (g.comp S.rim) x w =
      B₀ (S.rim x) (NormalSpec.derivative P S.radial x w,0)) :
    Extends (liftedCore S R g) (roundNormals (R:=R) S A₀ B₀) := by
  exact round_extends_of_swap A₀ B₀ g v radialSwap radialSwap_continuous
    (radialSwap_boundary S v hv) ct dr

theorem polar_bijective (S : FramedSumSpec.Sphere P) (x : P) :
    Function.Bijective (FramedCollar.polar S x) := by
  have unit : ∑ i, (S.radial x i)^2 = 1 := by
    have mem : S.radial x ∈ Set.range S.radial := Set.mem_range_self _
    rw [S.onto] at mem
    exact mem
  have second (w : Tangent P x) (t : ℝ) :
      (radialSwap (S.radial x) (FramedCollar.polar S x (w,t),0)).2 = t :=
    congrArg Prod.snd (radialSwap_unit (S.radial x) (NormalSpec.derivative P S.radial x w) t 0 unit (tangent_perp S x w))
  have inj : Function.Injective (FramedCollar.polar S x) := by
    rintro ⟨w,t⟩ ⟨w',t'⟩ e
    have et : t = t' := by rw [← second w t,e,second]
    subst t'
    change NormalSpec.derivative P S.radial x w + t • S.radial x =
      NormalSpec.derivative P S.radial x w' + t • S.radial x at e
    exact Prod.ext (S.regular x (add_right_cancel e)) rfl
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := FramedCollar.polar S x) (by simp [Module.finrank_prod])).mp inj⟩

theorem round_bijective (dr : ∀ x (w : Tangent P x), derivative (g.comp S.rim) x w =
      B₀ (S.rim x) (NormalSpec.derivative P S.radial x w,0)) (x : P) :
    Function.Bijective (fun q : E P.dim × E P.dim =>
      derivative (g.comp S.rim) x q.1 + ∑ i, q.2 i • roundNormals (R:=R) S A₀ B₀ i x) := by
  let F := fun q : E P.dim × E P.dim =>
    (FramedCollar.polar S x (q.1,(A₀ q.2).1),(A₀ q.2).2)
  have bij : Function.Bijective F := by
    have h₁ := Function.Bijective.prodMap (Function.bijective_id (α := E P.dim)) A₀.bijective
    have h₂ := (Equiv.prodAssoc (E P.dim) ℝ (E (P.dim-1))).symm.bijective
    have h₃ := Function.Bijective.prodMap (polar_bijective S x)
      (Function.bijective_id (α := E (P.dim-1)))
    exact h₃.comp (h₂.comp h₁)
  convert (B₀ (S.rim x)).bijective.comp bij using 1
  funext q
  rw [dr,round_sum,← map_add]
  simp only [Function.comp_apply,F,FramedCollar.polar,LinearMap.coe_mk,AddHom.coe_mk,
    Prod.mk_add_mk,zero_add]

theorem round_immersion (sm : GEO12.Smooth P R.M (baseMap (g.comp S.rim)))
    (dr : ∀ x (w : Tangent P x), derivative (g.comp S.rim) x w =
      B₀ (S.rim x) (NormalSpec.derivative P S.radial x w,0)) :
    Immersion P R.M (baseMap (g.comp S.rim)) := by
  refine ⟨sm,?_⟩
  intro x
  change Function.Injective (derivative (g.comp S.rim) x)
  intro u v e
  rw [dr,dr] at e
  exact S.regular x (congrArg Prod.fst ((B₀ (S.rim x)).injective e))

/-- Local construction for an empty row from a disk in an ambient
coordinate patch. Only the ordinary chart and frame conditions remain
to be checked when using this constructor. -/
theorem bounding_sheet
    (hv : ∀ x, v (S.rim x) = S.radial x)
    (inside : range (g.comp S.rim) ⊆ interiorLift b)
    (inj : Function.Injective (baseMap (g.comp S.rim)))
    (sm : GEO12.Smooth P R.M (baseMap (g.comp S.rim)))
    (ct : Continuous fun q : Disk P.dim × E (P.dim+1) × E (P.dim-1) =>
      (⟨down (g q.1),B₀ q.1 q.2⟩ : TangentBundle R.M.model R.M))
    (dr : ∀ x (w : Tangent P x), derivative (g.comp S.rim) x w =
      B₀ (S.rim x) (NormalSpec.derivative P S.radial x w,0))
    (cn : ∀ i, ContMDiff P.model (R.M.model.prod 𝓘(ℝ,E R.M.dim)) ∞
      (fun x => (⟨baseMap (g.comp S.rim) x,roundNormals (R:=R) S A₀ B₀ i x⟩ :
        TangentBundle R.M.model R.M)))
    (ori : ∀ x, chartSign S.u x * chartSign R.o (baseMap (g.comp S.rim) x) *
      sign (block h (derivative (g.comp S.rim) x)
        (columns (fun i => roundNormals (R:=R) S A₀ B₀ i x))).det = 1)
    (a : Fin n → Core S R b) :
    ∃ e : Sheet S R b h, e.lift = g.comp S.rim ∧ SumCore a [] e.toCore := by
  let e : Sheet S R b h := {
    toCore := liftedCore S R g
    inside := inside
    immersed := round_immersion B₀ g sm dr
    N := roundNormals (R:=R) S A₀ B₀
    framed := ⟨cn,round_bijective A₀ B₀ g dr⟩
    oriented := ori
    extension := round_extends A₀ B₀ g v hv ct dr
    transverse := fun x y ne hit => False.elim (ne (inj hit))
    simple := fun _ _ _ hit _ => Or.inl (inj hit) }
  exact ⟨e,rfl,liftedCore_null a g⟩


open MeasureTheory
open private sard from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativePosition

/-- Every finite family of sheets misses an open part of the interior.
The chart may be centred on the boundary. -/
theorem unused_patch (p : I → Sheet S R b h) :
    ∃ U : Set R.M, IsOpen U ∧ U.Nonempty ∧ U ⊆ R.M.model.interior R.M ∧
      ∀ i x, baseMap (p i).lift x ∉ U := by
  let e := extChartAt R.M.model b
  let f := fun i => baseMap (p i).lift
  have cp (i) : Continuous (f i) := (p i).immersed.1.continuous
  have avoid (i) : ∀ᵐ z ∂(volume : Measure (E R.M.dim)),
      ∀ x, f i x ∈ e.source → e (f i x) ≠ z := by
    let A := (f i) ⁻¹' e.source
    have op : IsOpen A := (isOpen_extChartAt_source b).preimage (cp i)
    have sub : A ⊆ P.model.interior P := by
      intro x _
      apply (P.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
      change x ∉ P.model.boundary P
      simp [S.closed.2]
    have sm : ∀ x ∈ A, ContMDiffAt P.model 𝓘(ℝ,E R.M.dim) ∞ (e ∘ f i) x := by
      intro x hx
      have h₁ : f i x ∈ (extChartAt R.M.model b).source := hx
      have h₂ : ContMDiffAt R.M.model 𝓘(ℝ,E R.M.dim) ∞ e (f i x) :=
        contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using h₁)
      exact h₂.comp x ((p i).immersed.1 x)
    filter_upwards [sard P.model (e ∘ f i) A op sub sm] with z hz
    intro x hx eq
    have bd := LinearMap.finrank_le_finrank_of_surjective
      (f := (mvfderiv P.model (e ∘ f i) x).toLinearMap) (hz x hx eq)
    change Module.finrank ℝ (E R.M.dim) ≤ Module.finrank ℝ (E P.dim) at bd
    simp [E] at bd
    have hp := S.pos
    omega
  have pos : 0 < volume (interior e.target) :=
    isOpen_interior.measure_pos volume (interior_extChartAt_target_nonempty R.M.model b)
  obtain ⟨z,hz,hfree⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos.ne'
    (ae_restrict_of_ae (ae_all_iff.mpr avoid))
  let y := e.symm z
  have hy : y ∈ e.source := e.map_target (interior_subset hz)
  have ey : e y = z := e.right_inv (interior_subset hz)
  have hi : y ∈ R.M.model.interior R.M := by
    have hm := hy
    unfold e at hm
    rw [extChartAt_source] at hm
    apply (R.M.model.isInteriorPoint_iff_of_mem_atlas (n:=∞) (by simp)
      (chart_mem_atlas _ b) hm).mpr
    change e y ∈ interior e.target
    rwa [ey]
  let : CompactSpace P := S.closed.1
  have hc : IsClosed (⋃ i, range (f i)) :=
    isClosed_iUnion_of_finite (fun i => (isCompact_range (cp i)).isClosed)
  refine ⟨R.M.model.interior R.M \ ⋃ i, range (f i),
    (R.M.model.isOpen_interior (n:=∞) (by simp)).sdiff hc,⟨y,hi,?_⟩,
    fun _ h => h.1,fun i x he => he.2 (mem_iUnion.mpr ⟨i,x,rfl⟩)⟩
  intro h
  obtain ⟨i,x,hx⟩ := mem_iUnion.mp h
  exact hfree i x (hx.symm ▸ hy) ((congrArg e hx).trans ey)

section LocalDisk
variable {M : Space}

private theorem chart_smooth (y : M) {z : E M.dim}
    (hz : z ∈ interior (extChartAt M.model y).target) :
    ContMDiffAt 𝓘(ℝ,E M.dim) M.model ∞ (extChartAt M.model y).symm z :=
  (contMDiffOn_extChartAt_symm (I:=M.model) (n:=∞) y z
    (interior_subset hz)).contMDiffAt (mem_interior_iff_mem_nhds.mp hz)

private theorem chart_regular (y : M) {z : E M.dim}
    (hz : z ∈ interior (extChartAt M.model y).target) :
    Function.Bijective (mfderiv 𝓘(ℝ,E M.dim) M.model (extChartAt M.model y).symm z) := by
  let e := extChartAt M.model y
  let D := mfderiv 𝓘(ℝ,E M.dim) M.model e.symm z
  let L := mfderiv M.model 𝓘(ℝ,E M.dim) e (e.symm z)
  have sm : ContMDiffAt M.model 𝓘(ℝ,E M.dim) ∞ e (e.symm z) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using
      (extChartAt M.model y).map_target (interior_subset hz))
  have eq : e ∘ e.symm =ᶠ[𝓝 z] id :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hz : e.target ∈ 𝓝 z) fun _ ht => e.right_inv ht
  have hd : L.comp D = ContinuousLinearMap.id ℝ (E M.dim) := by
    refine (mfderiv_comp z (sm.mdifferentiableAt (by simp))
      ((chart_smooth y hz).mdifferentiableAt (by simp))).symm.trans ?_
    rw [eq.mfderiv_eq,mfderiv_id]
    rfl
  have inj : Function.Injective D := fun a b hab =>
    (DFunLike.congr_fun hd a).symm.trans ((congrArg L hab).trans (DFunLike.congr_fun hd b))
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) rfl).mp inj⟩

private theorem small_frame (S : FramedSumSpec.Sphere P) (h : P.dim + P.dim = M.dim)
    (v : C(Disk P.dim,E (P.dim+1))) {V : Set (E M.dim)} {a : E M.dim} (ha : V ∈ 𝓝 a) :
    ∃ J : (E (P.dim+1) × E (P.dim-1)) ≃ₗ[ℝ] E M.dim, ∀ z, a + J (v z,0) ∈ V := by
  let L : (E (P.dim+1) × E (P.dim-1)) ≃ₗ[ℝ] E M.dim :=
    LinearEquiv.ofFinrankEq _ _ (by
      simp [Module.finrank_prod,E]
      have hp := S.pos
      omega)
  let F := fun p : ℝ × Disk P.dim => a + p.1 • L (v p.2,0)
  have c : Continuous F := continuous_const.add (continuous_fst.smul
    (L.continuous_of_finiteDimensional.comp
      ((v.continuous.comp continuous_snd).prodMk continuous_const)))
  have : CompactSpace (Disk P.dim) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨U,W,op,_,hu,hw,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x:=(0:ℝ))) (isCompact_univ (X:=Disk P.dim))
    ((show IsOpen (interior V) from isOpen_interior).preimage c) (by
      rintro ⟨t,z⟩ ⟨ht,_⟩
      change t = 0 at ht
      subst t
      simpa [F] using mem_interior_iff_mem_nhds.mpr ha)
  obtain ⟨t,ht,ne⟩ := (show ∀ᶠ t in 𝓝[≠] (0:ℝ), t ∈ U ∧ t ≠ 0 from
    (eventually_nhdsWithin_of_eventually_nhds (op.eventually_mem (hu (mem_singleton _)))).and self_mem_nhdsWithin).exists
  exact ⟨L.trans (LinearEquiv.smulOfNeZero ℝ _ t ne),fun z =>
    interior_subset (sub (show (t,z) ∈ U ×ˢ W from ⟨ht,hw (mem_univ _)⟩))⟩

private theorem lift_patch [ConnectedSpace M] (b y : M) {U : Set M}
    (op : IsOpen U) (hy : y ∈ U) (hi : y ∈ M.model.interior M) :
    ∃ (V : Set (E M.dim)) (l : E M.dim → Total b),
      V ∈ 𝓝 (extChartAt M.model y y) ∧ V ⊆ interior (extChartAt M.model y).target ∧
      ContinuousOn l V ∧ ∀ z ∈ V, down (l z) = (extChartAt M.model y).symm z ∧ down (l z) ∈ U := by
  obtain ⟨x,hx⟩ := (((Covering.manifold M.model M).2.2.2 b).2.1.1.1 y)
  obtain ⟨p,hp,he⟩ := (IntersectionFundamental.covering b).isLocalHomeomorph x
  have py : y ∈ p.target := by
    have e : down x = y := hx
    rw [← e,he]
    exact p.map_source hp
  let e := extChartAt M.model y
  let V := interior e.target ∩ e.symm ⁻¹' (p.target ∩ U)
  have ct := (chart_smooth y (M.model.isInteriorPoint_iff.mp hi)).continuousAt
  refine ⟨V,p.symm ∘ e.symm,inter_mem (isOpen_interior.mem_nhds
    (M.model.isInteriorPoint_iff.mp hi)) (ct.preimage_mem_nhds ?_),inter_subset_left,
    p.continuousOn_symm.comp ((continuousOn_extChartAt_symm y).mono
      (fun _ hz => interior_subset hz.1)) (fun _ hz => hz.2.1),?_⟩
  · rw [e.left_inv (mem_extChartAt_source y)]
    exact (p.open_target.inter op).mem_nhds ⟨py,hy⟩
  · intro z hz
    have eq : down (p.symm (e.symm z)) = e.symm z := by rw [he,p.right_inv hz.2.1]
    exact ⟨eq,eq.symm ▸ hz.2.2⟩

private def chartEval (y : M) (q : E M.dim × E M.dim) : TangentBundle M.model M :=
  ⟨(extChartAt M.model y).symm q.1,
    mfderiv 𝓘(ℝ,E M.dim) M.model (extChartAt M.model y).symm q.1 q.2⟩

private theorem chartEval_smooth (y : M) (q : E M.dim × E M.dim)
    (hz : q.1 ∈ interior (extChartAt M.model y).target) :
    ContMDiffAt (𝓘(ℝ,E M.dim).prod 𝓘(ℝ,E M.dim)) (M.model.prod 𝓘(ℝ,E M.dim)) ∞
      (chartEval y) q := by
  let d := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E M.dim)).symm
  have c : ContMDiff (𝓘(ℝ,E M.dim).prod 𝓘(ℝ,E M.dim))
      (𝓘(ℝ,E M.dim).prod 𝓘(ℝ,E M.dim)) ∞ (fun p : E M.dim × E M.dim => d p) := by
    refine contMDiff_iff.2 ⟨?_, fun x y ↦ ?_⟩
    · exact d.continuous
    apply contDiffOn_id.congr
    simp [d,mfld_simps,Bundle.TotalSpace.toProd,PartialEquiv.prod]
    intro a b; rfl
  exact ((chart_smooth y hz).contMDiffAt_tangentMap (X:=d q) (m:=∞) (by simp)).comp q (c q)

private theorem affine_deriv {d : ℕ} (f : P → E d)
    (sm : ContMDiff P.model 𝓘(ℝ,E d) ∞ f) (L : E d →L[ℝ] E M.dim)
    (a : E M.dim) (x : P) :
    mfderiv P.model 𝓘(ℝ,E M.dim) (fun u => a + L (f u)) x =
      L.comp (mfderiv P.model 𝓘(ℝ,E d) f x) := by
  let t := fun z => a + L z
  have dt : HasFDerivAt t L (f x) := L.hasFDerivAt.const_add a
  have mt : MDifferentiableAt 𝓘(ℝ,E d) 𝓘(ℝ,E M.dim) t (f x) :=
    dt.differentiableAt.mdifferentiableAt
  refine (mfderiv_comp x mt ((sm x).mdifferentiableAt (by simp))).trans ?_
  rw [mfderiv_eq_fderiv,dt.fderiv]
  rfl

structure RoundDisk (S : FramedSumSpec.Sphere P) (R : NormalMapSpec.Representative m A)
    (b : R.M) (U : Set R.M) where
  lift : C(Disk P.dim,Total b)
  frame : Disk P.dim → (E (P.dim+1) × E (P.dim-1)) ≃ₗ[ℝ] E R.M.dim
  mem : ∀ z, down (lift z) ∈ U
  inj : Function.Injective (baseMap (lift.comp S.rim))
  sm : GEO12.Smooth P R.M (baseMap (lift.comp S.rim))
  ct : Continuous fun q : Disk P.dim × E (P.dim+1) × E (P.dim-1) =>
    (⟨down (lift q.1),frame q.1 q.2⟩ : TangentBundle R.M.model R.M)
  dr : ∀ x (w : Tangent P x), derivative (lift.comp S.rim) x w =
    frame (S.rim x) (NormalSpec.derivative P S.radial x w,0)
  cn : ∀ (D : E P.dim ≃ₗ[ℝ] (ℝ × E (P.dim-1))) i,
    ContMDiff P.model (R.M.model.prod 𝓘(ℝ,E R.M.dim)) ∞
      (fun x => (⟨baseMap (lift.comp S.rim) x,roundNormals (R:=R) S D frame i x⟩ :
        TangentBundle R.M.model R.M))

theorem roundDisk_exists (S : FramedSumSpec.Sphere P) (R : NormalMapSpec.Representative m A)
    [ConnectedSpace R.M] (b : R.M) (h : P.dim + P.dim = R.M.dim)
    {U : Set R.M} (op : IsOpen U) (ne : U.Nonempty) (sub : U ⊆ R.M.model.interior R.M) :
    Nonempty (RoundDisk S R b U) := by
  obtain ⟨y,hy⟩ := ne
  obtain ⟨V,l,ha,sv,cl,hl⟩ := lift_patch b y op hy (sub hy)
  obtain ⟨v,hv⟩ := radial_extension S
  obtain ⟨J,hJ⟩ := small_frame S h v ha
  let e := extChartAt R.M.model y
  let L := J.toLinearMap.toContinuousLinearMap
  let T := L.comp (ContinuousLinearMap.inl ℝ (E (P.dim+1)) (E (P.dim-1)))
  let f := fun z => e y + T (v z)
  have cf : Continuous f := continuous_const.add (T.continuous.comp v.continuous)
  have hf (z) : f z ∈ interior e.target := sv (hJ z)
  let g : C(Disk P.dim,Total b) := ⟨l ∘ f,cl.comp_continuous cf hJ⟩
  have eg (z) : down (g z) = e.symm (f z) := (hl _ (hJ z)).1
  let B := fun z => J.trans (LinearEquiv.ofBijective
    (mfderiv 𝓘(ℝ,E R.M.dim) R.M.model e.symm (f z)).toLinearMap (chart_regular y (hf z)))
  have Bval (z) (u) : B z u =
      (mfderiv 𝓘(ℝ,E R.M.dim) R.M.model e.symm (f z) : E R.M.dim →L[ℝ] E R.M.dim) (L u) := rfl
  let a := fun x => e y + T (S.radial x)
  have ea (x) : f (S.rim x) = a x := by unfold f a; rw [hv]
  have ma (x) : a x ∈ interior e.target := ea x ▸ hf (S.rim x)
  have sa : ContMDiff P.model 𝓘(ℝ,E R.M.dim) ∞ a :=
    contMDiff_const.add (T.contDiff.contMDiff.comp S.smooth)
  have ge : baseMap (g.comp S.rim) = e.symm ∘ a := funext fun x =>
    (eg _).trans (congrArg e.symm (ea x))
  refine ⟨⟨g,B,fun z => (hl _ (hJ z)).2,?_,?_,?_,?_,?_⟩⟩
  · rw [ge]
    intro x z eq
    have et := e.symm.injOn (interior_subset (ma x)) (interior_subset (ma z)) eq
    exact S.emb.injective (congrArg Prod.fst (J.injective
      (show J (S.radial x,0) = J (S.radial z,0) from add_left_cancel et)))
  · rw [ge]
    exact fun x => (chart_smooth y (ma x)).comp x (sa x)
  · let t := fun q : Disk P.dim × E (P.dim+1) × E (P.dim-1) => (f q.1,L q.2)
    have ct : Continuous t := (cf.comp continuous_fst).prodMk (L.continuous.comp continuous_snd)
    have c : Continuous (chartEval y ∘ t) := continuous_iff_continuousAt.mpr fun q =>
      (chartEval_smooth y (t q) (hf q.1)).continuousAt.comp ct.continuousAt
    apply c.congr
    intro q
    rw [eg]
    rfl
  · intro x w
    unfold derivative
    rw [ge,mfderiv_comp x ((chart_smooth y (ma x)).mdifferentiableAt (by simp))
      ((sa x).mdifferentiableAt (by simp))]
    refine Eq.trans ?_ (Bval (S.rim x) _).symm
    have da := DFunLike.congr_fun (affine_deriv S.radial S.smooth T (e y) x) w
    exact (congrArg (mfderiv 𝓘(ℝ,E R.M.dim) R.M.model e.symm (a x)) da).trans
      (congrArg (fun z => (mfderiv 𝓘(ℝ,E R.M.dim) R.M.model e.symm z : E R.M.dim →L[ℝ] E R.M.dim)
        (L (NormalSpec.derivative P S.radial x w,0))) (ea x).symm)
  · intro D i
    let r := D (Pi.single i 1)
    let t := fun x => (a x,L (r.1 • S.radial x,r.2))
    have sr : ContMDiff P.model 𝓘(ℝ,E (P.dim+1)) ∞ (fun x => r.1 • S.radial x) :=
      (show ContMDiff P.model 𝓘(ℝ,ℝ) ∞ (fun _ : P => r.1) from contMDiff_const).smul S.smooth
    have st : ContMDiff P.model (𝓘(ℝ,E R.M.dim).prod 𝓘(ℝ,E R.M.dim)) ∞ t :=
      sa.prodMk (L.contDiff.contMDiff.comp
        (sr.prodMk_space (contMDiff_const (c:=r.2))))
    have c : ContMDiff P.model (R.M.model.prod 𝓘(ℝ,E R.M.dim)) ∞ (chartEval y ∘ t) :=
      fun x => (chartEval_smooth y (t x) (ma x)).comp x (st x)
    convert c using 1
    funext x
    rw [ge]
    exact congrArg (fun z : E R.M.dim => (⟨e.symm (a x),z⟩ : TangentBundle R.M.model R.M))
      (congrArg (fun u => (mfderiv 𝓘(ℝ,E R.M.dim) R.M.model e.symm u : E R.M.dim →L[ℝ] E R.M.dim)
        (L (r.1 • S.radial x,r.2))) (ea x))

end LocalDisk

theorem sphere_connected (S : FramedSumSpec.Sphere P) : ConnectedSpace P := by
  let : CompactSpace P := S.closed.1
  have emb := Topology.IsEmbedding.subtypeVal.comp
    (S.rim.continuous.isClosedEmbedding (FramedCollar.rim_injective S)).isEmbedding
  have eq : (Subtype.val ∘ S.rim) '' univ = Metric.sphere (0 : E (P.dim+1)) 1 := by
    rw [image_univ,range_comp,S.boundary]
    ext x
    rw [Metric.mem_sphere,dist_zero_right]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hx
      exact ⟨⟨x,by simp [Metric.mem_closedBall,hx]⟩,hx,rfl⟩
  have rk : 1 < Module.rank ℝ (E (P.dim+1)) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    have hp := S.pos
    simp [E]
    omega
  rw [image_univ] at eq
  rw [emb.toHomeomorph.connectedSpace_iff,← isConnected_iff_connectedSpace,eq]
  exact (isPathConnected_sphere rk _ zero_le_one).isConnected

private theorem normal_cont {f : C(P,Total b)} {N : Fin P.dim → P → E R.M.dim}
    (fr : Framing f N) (x : P) :
    ContinuousAt (fun y => (IntersectionFundamental.coord (baseMap f x) (baseMap f y)).comp
      (columns (fun i => N i y))) x := by
  let t := triv (baseMap f x)
  have hx : baseMap f x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have c (i) : ContinuousAt (fun y =>
      IntersectionFundamental.coord (baseMap f x) (baseMap f y) (N i y)) x := by
    let s := fun y => (⟨baseMap f y,N i y⟩ : TangentBundle R.M.model R.M)
    have cs : Continuous s := (fr.1 i).continuous
    have ht : s x ∈ t.source := t.mem_source.mpr hx
    apply ((t.continuousAt ht).comp cs.continuousAt).snd.congr
    filter_upwards [cs.continuousAt.eventually (t.open_source.eventually_mem ht)] with y hy
    exact (t.continuousLinearMapAt_apply_of_mem ℝ (t.mem_source.mp hy) (N i y)).symm
  apply continuousAt_clm_apply.mpr
  intro v
  simp only [ContinuousLinearMap.comp_apply,columns_apply,map_sum,map_smul]
  fun_prop

def frameParity (h : P.dim+P.dim=R.M.dim) (S : FramedSumSpec.Sphere P)
    (f : C(P,Total b)) (N : Fin P.dim → P → E R.M.dim) (x : P) : ℤ :=
  chartSign S.u x * chartSign R.o (baseMap f x) *
    sign (block h (derivative f x) (columns (fun i => N i x))).det

private theorem parity_calc {r t s d : ℝ} (e : sign t * sign s = sign d * sign r) (u v : ℤ) :
    sign r * u * (sign t * v) * sign s = u * v * sign d := by
  have sq : sign r ^ 2 = 1 := by unfold sign; split <;> norm_num
  linear_combination sign r * u * v * e + u * v * sign d * sq

private def framedDet (h : P.dim + P.dim = R.M.dim) (f : C(P,Total b))
    (N : Fin P.dim → P → E R.M.dim) (a z : P) : ℝ :=
  let F := baseMap f
  let D := inTangentCoordinates P.model R.M.model id F (mfderiv P.model R.M.model F) a
  let C := fun z => (IntersectionFundamental.coord (F a) (F z)).comp
    (columns (fun i => N i z))
  (block h (D z) (C z)).det

set_option maxHeartbeats 4000000 in
private theorem parity_local (S : FramedSumSpec.Sphere P) (h : P.dim+P.dim=R.M.dim)
    {f : C(P,Total b)} {N : Fin P.dim → P → E R.M.dim}
    (fr : Framing f N) (a z : P) (hz : z ∈ (triv a).baseSet)
    (hm : baseMap f z ∈ (triv (baseMap f a)).baseSet) :
    framedDet h f N a z ≠ 0 ∧ frameParity h S f N z =
      frameSign S.u a z * frameSign R.o (baseMap f a) (baseMap f z) *
        sign (framedDet h f N a z) := by
  let F := baseMap f
  let D := inTangentCoordinates P.model R.M.model id F (mfderiv P.model R.M.model F) a
  let C := fun z => (IntersectionFundamental.coord (F a) (F z)).comp
    (columns (fun i => N i z))
  let d := fun z => (block h (D z) (C z)).det
  have hc : (IntersectionFundamental.coord (F a) (F z)).comp (derivative f z) =
      (D z).comp (IntersectionFundamental.coord a z) := by
    apply ContinuousLinearMap.ext
    intro v
    have he := (triv a).symmL_continuousLinearMapAt (R:=ℝ) hz v
    exact congrArg (fun w => IntersectionFundamental.coord (F a) (F z) (derivative f z w)) he.symm
  have eq := Intersections.block_change h _ _ (columns (fun i => N i z)) (C z)
    _ (ContinuousLinearMap.id ℝ _) _ hc rfl
  rw [mat_id,mul_one] at eq
  have nz := frame_det_general h fr z
  have ne : d z ≠ 0 := left_ne_zero_of_mul (show d z * (mat (IntersectionFundamental.coord a z)).det ≠ 0 by
    rw [← show _ = d z * _ from eq]; exact mul_ne_zero (coord_unit hm) nz)
  have e := congrArg sign eq
  rw [sign_mul (coord_unit hm) nz,sign_mul ne (coord_unit hz)] at e
  refine ⟨ne,?_⟩
  unfold frameParity
  rw [chartSign_eq S.u hz,chartSign_eq R.o hm]
  exact parity_calc e _ _

set_option maxHeartbeats 4000000 in
theorem frameParity_constant (S : FramedSumSpec.Sphere P) (h : P.dim+P.dim=R.M.dim)
    {f : C(P,Total b)} {N : Fin P.dim → P → E R.M.dim}
    (sm : GEO12.Smooth P R.M (baseMap f)) (fr : Framing f N) (x y : P) :
    frameParity h S f N x = frameParity h S f N y := by
  let : ConnectedSpace P := sphere_connected S
  suffices IsLocallyConstant (frameParity h S f N) from this.apply_eq_of_preconnectedSpace x y
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro a
  let F := baseMap f
  let d := framedDet h f N a
  have local_eq := parity_local S h fr a
  have cd : ContinuousAt d a := by
    have cD := ((sm a).mfderiv_const (m:=∞) (by simp)).continuousAt
    have cC := normal_cont fr a
    exact (Intersections.block_cont h).continuousAt.comp (cD.prodMk cC)
  have ha := local_eq a (FiberBundle.mem_baseSet_trivializationAt _ _ _)
    (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  filter_upwards [sign_stable cd ha.1,frameSign_stable S.u a,
    sm.continuous.continuousAt.eventually (frameSign_stable R.o (F a))] with z hd hz hm
  rw [(local_eq z hz.1 hm.1).2,ha.2,hd.2,hz.2,hm.2]

private def flipFirst (j : ℕ) : E j ≃ₗ[ℝ] E j where
  toFun v i := if i.val = 0 then -v i else v i
  invFun v i := if i.val = 0 then -v i else v i
  left_inv v := by ext i; by_cases hi : i.val = 0 <;> simp [hi]
  right_inv v := by ext i; by_cases hi : i.val = 0 <;> simp [hi]
  map_add' v w := by ext i; by_cases hi : i.val = 0 <;> simp [hi,add_comm]
  map_smul' a v := by ext i; by_cases hi : i.val = 0 <;> simp [hi]

private theorem flip_det {k : ℕ} (hk : 0 < k) :
    (mat (flipFirst k).toLinearMap.toContinuousLinearMap).det = -1 := by
  let d := fun i : Fin k => if i.val = 0 then (-1:ℝ) else 1
  have eq : mat (flipFirst k).toLinearMap.toContinuousLinearMap = Matrix.diagonal d := by
    ext i j
    rw [mat,LinearMap.toMatrix'_apply]
    change (if i.val = 0 then -((Pi.single j 1 : E k) i) else (Pi.single j 1 : E k) i) = _
    by_cases h : i = j
    · subst j; simp [d]
    simp [h]
  rw [eq,Matrix.det_diagonal,Finset.prod_eq_single_of_mem (⟨0,hk⟩ : Fin k)
    (Finset.mem_univ _) (by
      intro i _ hi
      exact ite_eq_right (fun h => hi (Fin.ext h)))]
  simp [d]


variable {U : Set R.M}

theorem RoundDisk.framed (d : RoundDisk S R b U) :
    Framing (d.lift.comp S.rim) (roundNormals (R:=R) S A₀ d.frame) :=
  ⟨d.cn A₀,round_bijective A₀ d.frame d.lift d.dr⟩

theorem RoundDisk.flip (d : RoundDisk S R b U) (x : P) :
    frameParity h S (d.lift.comp S.rim)
      (roundNormals (R:=R) S ((flipFirst _).trans A₀) d.frame) x =
    -frameParity h S (d.lift.comp S.rim) (roundNormals (R:=R) S A₀ d.frame) x := by
  let T := (flipFirst P.dim).toLinearMap.toContinuousLinearMap
  let C := columns (fun i => roundNormals (R:=R) S A₀ d.frame i x)
  have eq : columns (fun i =>
      roundNormals (R:=R) S ((flipFirst _).trans A₀) d.frame i x) = C.comp T := by
    apply ContinuousLinearMap.ext
    intro v
    unfold C
    rw [columns_apply,ContinuousLinearMap.comp_apply,columns_apply,
      round_sum,round_sum]
    rfl
  let D := derivative (d.lift.comp S.rim) x
  have he : (block h D (C.comp T)).det = (block h D C).det * (-1) := by
    have ht : (mat T).det = -1 := flip_det (by have := S.pos; omega)
    have e := change_det h D C (ContinuousLinearMap.id ℝ _) T
    rw [mat_id,ht,one_mul] at e
    exact e
  have nz : (block h D C).det ≠ 0 := frame_det_general h (d.framed A₀) x
  unfold frameParity
  rw [eq,he,sign_mul nz (by norm_num : (-1:ℝ) ≠ 0),show sign (-1) = -1 by norm_num [sign]]
  simp [C,D]

theorem RoundDisk.orient (d : RoundDisk S R b U) (h : P.dim + P.dim = R.M.dim) :
    ∃ D : E P.dim ≃ₗ[ℝ] (ℝ × E (P.dim-1)), ∀ x,
      frameParity h S (d.lift.comp S.rim) (roundNormals (R:=R) S D d.frame) x = 1 := by
  let D : E P.dim ≃ₗ[ℝ] (ℝ × E (P.dim-1)) :=
    LinearEquiv.ofFinrankEq _ _ (by
      have := S.pos
      simp [Module.finrank_prod,E]
      omega)
  let s := frameParity h S (d.lift.comp S.rim) (roundNormals (R:=R) S D d.frame)
  let : ConnectedSpace P := sphere_connected S
  obtain ⟨x⟩ := (inferInstance : Nonempty P)
  have c (y) : s y = s x := frameParity_constant S h d.sm (d.framed D) y x
  by_cases pos : s x = 1
  · exact ⟨D,fun y => (c y).trans pos⟩
  have neg : s x = -1 := by
    unfold s frameParity chartSign sign at *
    split_ifs at * <;> norm_num at *
  refine ⟨(flipFirst _).trans D,fun y => ?_⟩
  rw [d.flip]
  exact (congrArg Neg.neg ((c y).trans neg)).trans (neg_neg _)

theorem null_in_patch (a : Fin n → Core S R b) (h : P.dim + P.dim = R.M.dim)
    (op : IsOpen U) (ne : U.Nonempty) (sub : U ⊆ R.M.model.interior R.M) :
    ∃ e : Sheet S R b h, SumCore a [] e.toCore ∧ Function.Injective (baseMap e.lift) ∧
      ∀ x, baseMap e.lift x ∈ U := by
  obtain ⟨d⟩ := roundDisk_exists S R b h op ne sub
  obtain ⟨D,hd⟩ := d.orient h
  obtain ⟨v,hv⟩ := radial_extension S
  obtain ⟨e,he,hs⟩ := bounding_sheet D d.frame d.lift v hv
    (by rintro _ ⟨x,rfl⟩; exact sub (d.mem (S.rim x))) d.inj d.sm d.ct d.dr (d.cn D) hd a
  refine ⟨e,hs,?_,?_⟩
  · rw [he]; exact d.inj
  · rw [he]; exact fun x => d.mem _

theorem disjoint_null_family (a : Fin n → Core S R b) (h : P.dim + P.dim = R.M.dim)
    (q : ℕ) (avoid : I → Sheet S R b h) :
    ∃ e : Fin q → Sheet S R b h, (∀ i, SumCore a [] (e i).toCore) ∧
      Function.Injective (fun z : Fin q × P => baseMap (e z.1).lift z.2) ∧
      ∀ i j x y, baseMap (e i).lift x ≠ baseMap (avoid j).lift y := by
  induction q with
  | zero =>
    exact ⟨Fin.elim0,fun i => i.elim0,fun z => z.1.elim0,fun i => i.elim0⟩
  | succ q ih =>
    obtain ⟨e,he,inj,disj⟩ := ih
    obtain ⟨V,op,ne,sub,free⟩ := unused_patch (Sum.elim avoid e)
    obtain ⟨s,hs,si,mem⟩ := null_in_patch a h op ne sub
    refine ⟨Fin.cons s e,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hs
      | succ i => simpa using he i
    · rintro ⟨i,x⟩ ⟨j,y⟩
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero,Fin.cons_succ]
      · exact fun eq => congrArg (Prod.mk _) (si eq)
      · rename_i j
        exact fun eq => (free (.inr j) y (eq ▸ mem x)).elim
      · rename_i i
        exact fun eq => (free (.inr i) x (eq.symm ▸ mem y)).elim
      · rename_i i j
        exact fun eq => congrArg (fun z : Fin q × P => (z.1.succ,z.2))
          (inj (a₁:=(i,x)) (a₂:=(j,y)) eq)
    · intro i j x y
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact fun eq => free (.inl j) y (eq ▸ mem x)
      | succ i =>
        rw [Fin.cons_succ]
        exact disj i j x y
end IndexGeometry.TOP08.FramedNull
