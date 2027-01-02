import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.TensorForms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealGluingCore

noncomputable section
namespace IndexGeometry.TOP05.RealGluing
open RealSpec RealGluingSpec Filter Topology Set
open scoped ComplexConjugate
universe u
variable {X : Type u} [TopologicalSpace X]
  {V W : PlaneBundle ℝ X} {E F : RealBundle (fixed X)}

namespace Forms
set_option maxHeartbeats 800000
open PlaneBundle PlaneBundle.Assembly JointTopology Bundle Transport
open scoped Bundle
variable {T : Type u} [TopologicalSpace T]

/-- The assembly map on an entire level, before inserting it into the disjoint union. -/
def pack {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι] (f : C(X,ι))
    (D : ∀ i, VBundle ℝ (Level f i)) (i : ι) (p : (D i).Total) :
    ((assemble f D).part (D i).rank).Total :=
  ⟨⟨p.1.val,congrArg (fun j => (D j).rank) p.1.property⟩,
    coordinates (D i) _ rfl (VectorBundle.continuousLinearEquivAt ℝ (D i).F
      (D i).E p.1 p.2)⟩

lemma pack_iff {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι] (f : C(X,ι))
    (D : ∀ i, VBundle ℝ (Level f i)) (i : ι) (p : T → (D i).Total)
    (hc : Continuous (fun t => (p t).1)) :
    Continuous (fun t => pack f D i (p t)) ↔ Continuous p := by
  let n := (D i).rank
  let c := core f D n
  let y (x : Level f i) : Base f D n := ⟨x.val,congrArg (fun j => (D j).rank) x.property⟩
  have atIndex (x : Level f i) : c.indexAt (y x) = ⟨i,⟨x,rfl⟩⟩ := by
    obtain ⟨x,h⟩ := x
    subst i
    rfl
  have cy : Continuous (fun t => (pack f D i (p t)).1) := (continuous_subtype_val.comp hc).subtype_mk _
  let e := coordinates (D i) n rfl
  rw [continuous_iff_continuousAt,continuous_iff_continuousAt]
  refine forall_congr' fun t => ?_
  rw [FiberBundle.continuousAt_totalSpace,FiberBundle.continuousAt_totalSpace,
    and_iff_right cy.continuousAt,and_iff_right hc.continuousAt]
  let a := chart (D i) (p t).1
  have ev : (fun s => (trivializationAt (Fin n → ℝ) c.Fiber (y (p t).1)
      (pack f D i (p s))).2) =ᶠ[𝓝 t] fun s => e (a (p s)).2 := by
    filter_upwards [hc.continuousAt (a.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt _ _ _))] with s hs
    let l := VectorBundle.continuousLinearEquivAt ℝ (D i).F (D i).E (p s).1
    change (p s).1 ∈ a.baseSet at hs
    change c.coordChange (c.indexAt (y (p s).1)) (c.indexAt (y (p t).1))
      (y (p s).1) (e (l (p s).2)) = _
    rw [atIndex,atIndex]
    change transition f D n _ _ _ _ = _
    rw [same f D n _ _ _ (p s).1.property]
    change e (((chart (D i) (p s).1).coordChangeL ℝ a (p s).1)
      (e.symm (e (l (p s).2)))) = _
    rw [e.symm_apply_apply,← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _
      ⟨FiberBundle.mem_baseSet_trivializationAt _ _ _,hs⟩]
    change e (a.continuousLinearEquivAt ℝ _ hs (l.symm (l (p s).2))) = _
    rw [l.symm_apply_apply]
    rfl
  erw [continuousAt_congr ev]
  exact e.toHomeomorph.isInducing.continuousAt_iff.symm
open scoped TensorProduct

namespace Tensor
abbrev diag (E F : RealBundle (fixed X)) :=
  pull (Products.box E F).bundle (show RealGluingSpec.Map (fixed X) (times (fixed X) (fixed X)) from
    ⟨⟨fun x => (x,x),continuous_id.prodMk continuous_id⟩,fun _ => rfl⟩)

variable (a : Form V E) (b : Form W F)
def raw (x : X) : V.Fiber x ⊗[ℝ] W.Fiber x →ₗ[ℝ] (diag E F).F x :=
  TensorProduct.lift {
    toFun := fun v => ((Products.pure (E.F x) (F.F x) (a.j x v)).restrictScalars ℝ).comp (b.j x)
    map_add' := by intros; ext; simp; rfl
    map_smul' := by
      intro r v
      ext w
      change Products.pure _ _ (a.j x (r • v)) (b.j x w) = r • Products.pure _ _ _ _
      rw [map_smul,← Complex.coe_smul,map_smul,LinearMap.smul_apply,Complex.coe_smul] }

def incl (x : X) := (raw a b x).comp (V.tensorEquiv W x).symm.toLinearMap

lemma onPure (x : X) (v : V.Fiber x) (w : W.Fiber x) :
    incl a b x (V.tensorEquiv W x (v ⊗ₜ[ℝ] w)) =
      Products.pure (E.F x) (F.F x) (a.j x v) (b.j x w) := by
  unfold incl
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rfl

lemma inv (x : X) (v : (V.tensor W).Fiber x) : incl a b x v ∈ invariant (diag E F) x := by
  obtain ⟨z,rfl⟩ := (V.tensorEquiv W x).surjective v
  induction z using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add,map_add]; exact Submodule.add_mem _ h k
  | tmul v w =>
    rw [onPure]
    change TensorProduct.map (E.lift x) (F.lift x) (a.j x v ⊗ₜ[ℂ] b.j x w) = _
    rw [TensorProduct.map_tmul,(a.fixed_iff _ _).mpr ⟨v,rfl⟩,(b.fixed_iff _ _).mpr ⟨w,rfl⟩]
    rfl

lemma dim {A : PlaneBundle ℝ X} {B : RealBundle (fixed X)} (c : Form A B) (x : X) :
    Module.finrank ℝ (A.Fiber x) = Module.finrank ℂ (B.F x) := by
  let l := (c.j x).codRestrict (invariant B x) (fun v => (c.fixed_iff x _).mpr ⟨v,rfl⟩)
  refine (LinearEquiv.ofBijective l ⟨?_,?_⟩).finrank_eq.trans (invariant_rank B x)
  · intro v w h
    have e : c.j x v = c.j x w := congrArg Subtype.val h
    exact congrArg Prod.fst (show (v,(0 : A.Fiber x)) = (w,0) from
      (c.decomp x).1 (by simp only [e]))
  · intro v
    obtain ⟨w,h⟩ := (c.fixed_iff x v.val).mp v.property
    exact ⟨w,Subtype.ext h⟩

def splitMap (x : X) : ((V.tensor W).Fiber x × (V.tensor W).Fiber x) →ₗ[ℝ] (diag E F).F x :=
  (incl a b x).coprod (Complex.I • incl a b x)

lemma bij (x : X) : Function.Bijective (splitMap a b x) := by
  have hs : Function.Surjective (splitMap a b x) := by
    intro z
    change E.F x ⊗[ℂ] F.F x at z
    induction z using TensorProduct.inductionOn with
    | add _ _ h k =>
      obtain ⟨v,rfl⟩ := h
      obtain ⟨w,rfl⟩ := k
      exact ⟨v+w,map_add _ _ _⟩
    | tmul v w =>
      obtain ⟨⟨p,q⟩,rfl⟩ := (a.decomp x).2 v
      obtain ⟨⟨r,s⟩,rfl⟩ := (b.decomp x).2 w
      let e := V.tensorEquiv W x
      refine ⟨(e (p ⊗ₜ[ℝ] r) - e (q ⊗ₜ[ℝ] s),e (p ⊗ₜ[ℝ] s) + e (q ⊗ₜ[ℝ] r)),?_⟩
      change incl a b x (_ - _) + Complex.I • incl a b x (_ + _) = _
      rw [map_sub,map_add,onPure,onPure,onPure,onPure]
      change (a.j x p ⊗ₜ[ℂ] b.j x r) - (a.j x q ⊗ₜ[ℂ] b.j x s) +
        Complex.I • ((a.j x p ⊗ₜ[ℂ] b.j x s) + (a.j x q ⊗ₜ[ℂ] b.j x r)) =
        (a.j x p + Complex.I • a.j x q) ⊗ₜ[ℂ] (b.j x r + Complex.I • b.j x s)
      simp only [TensorProduct.add_tmul,TensorProduct.tmul_add,← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul,smul_smul,Complex.I_mul_I,neg_one_smul,smul_add]
      abel
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr hs,hs⟩
  rw [Module.finrank_prod,← (V.tensorEquiv W x).finrank_eq,Module.finrank_tensorProduct,
    dim a,dim b,← Module.finrank_mul_finrank ℝ ℂ ((diag E F).F x),Complex.finrank_real_complex]
  change _ = 2 * Module.finrank ℂ (E.F x ⊗[ℂ] F.F x)
  rw [Module.finrank_tensorProduct,two_mul]

lemma inj (x : X) : Function.Injective (incl a b x) := by
  intro v w h
  exact congrArg Prod.fst (show (v,(0 : (V.tensor W).Fiber x)) = (w,0) from
    (bij a b x).1 (congrArg (· + Complex.I • incl a b x 0) h))


/-- Recover coordinates by composing with a left inverse at the center and inverting locally. -/
lemma detect {D H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (m : T → D →L[ℝ] H) (t : T) (hm : ContinuousAt m t) (hi : Function.Injective (m t))
    (v : T → D) : ContinuousAt v t ↔ ContinuousAt (fun s => m s (v s)) t := by
  refine ⟨hm.clm_apply,fun hv => ?_⟩
  obtain ⟨l,hl⟩ := (m t).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let k := l.toContinuousLinearMap
  let r := fun s => k.comp (m s)
  have e : r t = 1 := ContinuousLinearMap.ext fun w => DFunLike.congr_fun hl w
  let : CompleteSpace D := FiniteDimensional.complete ℝ _
  have cr : ContinuousAt r t := continuousAt_const.clm_comp hm
  have ci : ContinuousAt Ring.inverse (r t) := by
    rw [e]
    exact NormedRing.inverse_continuousAt (1 : (D →L[ℝ] D)ˣ)
  apply ((ci.comp cr).clm_apply (k.continuous.continuousAt.comp hv)).congr
  filter_upwards [cr (Units.isOpen.mem_nhds (show IsUnit (r t) by rw [e]; exact isUnit_one))] with s hs
  exact DFunLike.congr_fun (Ring.inverse_mul_cancel (r s) hs) (v s)

section Charts
variable (A B : VBundle ℝ X) (p : X)
def rankOne (v : A.F) (w : B.F) : (A.tensor B).F :=
  ((ContinuousLinearMap.apply ℝ ℝ v) : (A.F →L[ℝ] ℝ) →L[ℝ] ℝ).smulRight w

def evDual (l : A.dual.F) (v : A.F) := (show A.F →L[ℝ] ℝ from l) v
def evAt (y : X) (l : A.dual.E y) (v : A.E y) := (show A.E y →L[ℝ] ℝ from l) v

/-- In the Hom model the inverse tensor chart transports both factors of a rank-one map. -/
lemma chartPure (y : X) (hy : y ∈ (chart (A.tensor B) p).baseSet)
    (v : A.F) (w : B.F) :
    (chart (A.tensor B) p).symmL ℝ y (rankOne A B v w) =
      A.tensorEquiv B y (((chart A p).symmL ℝ y v) ⊗ₜ[ℝ] ((chart B p).symmL ℝ y w)) := by
  rw [Trivialization.symmL_apply _ hy,Trivialization.symm_apply _ hy]
  apply ContinuousLinearMap.ext
  intro l
  change (chart B p).symmL ℝ y (evDual A ((chart A.dual p).continuousLinearMapAt ℝ y l) v • w) =
    evAt A y l ((chart A p).symmL ℝ y v) • (chart B p).symmL ℝ y w
  have hd : y ∈ (chart A.dual p).baseSet := hy.1
  rw [map_smul,Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hd]
  have hs : y ∈ (chart (VBundle.scalar ℝ X) p).baseSet := hd.2
  apply congrArg (fun c : ℝ => c • (chart B p).symmL ℝ y w)
  exact (chart (VBundle.scalar ℝ X) p).continuousLinearMapAt_apply_of_mem ℝ hs
    (evAt A y l ((chart A p).symmL ℝ y v))

lemma rankInd (p : X) (P : (A.tensor B).F → Prop)
    (add : ∀ v w, P v → P w → P (v+w)) (pure : ∀ v w, P (rankOne A B v w))
    (z : (A.tensor B).F) : P z := by
  let e := chart (A.tensor B) p
  have h : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  obtain ⟨u,hu⟩ := (A.tensorEquiv B p).surjective (e.symmL ℝ p z)
  rw [← e.continuousLinearMapAt_symmL (R := ℝ) h z,← hu]
  clear hu
  induction u using TensorProduct.inductionOn with
  | add _ _ hv hw => rw [map_add,map_add]; exact add _ _ hv hw
  | tmul v w =>
    have ha : p ∈ (chart A p).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
    have hb : p ∈ (chart B p).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
    rw [← (chart A p).symmL_continuousLinearMapAt (R := ℝ) ha v,
        ← (chart B p).symmL_continuousLinearMapAt (R := ℝ) hb w,← chartPure A B p p h,
        e.continuousLinearMapAt_symmL h]
    exact pure _ _

lemma criterion (D : VBundle ℝ X) {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (y : T → X) (cy : Continuous y) (t : T)
    (m : ∀ q, D.E q →ₗ[ℝ] H) (hi : Function.Injective (m (y t)))
    (hc : ∀ z, ContinuousAt (fun q => m q ((chart D (y t)).symmL ℝ q z)) (y t))
    (v : ∀ s, D.E (y s)) :
    ContinuousAt (fun s => (⟨y s,v s⟩ : D.Total)) t ↔ ContinuousAt (fun s => m (y s) (v s)) t := by
  let e := chart D (y t)
  let k := fun q => ((m q).comp (e.symmL ℝ q).toLinearMap).toContinuousLinearMap
  have ck : ContinuousAt k (y t) := continuousAt_clm_apply.mpr hc
  have h : y t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have ik : Function.Injective (k (y t)) :=
    hi.comp (Function.LeftInverse.injective (g := e.continuousLinearMapAt ℝ (y t))
      (e.continuousLinearMapAt_symmL h))
  let w := fun s => (e (⟨y s,v s⟩ : D.Total)).2
  rw [FiberBundle.continuousAt_totalSpace,and_iff_right cy.continuousAt]
  refine (detect (k ∘ y) t (ck.comp cy.continuousAt) ik w).trans (continuousAt_congr ?_)
  filter_upwards [cy.continuousAt (e.open_baseSet.mem_nhds h)] with s hs
  change m (y s) (e.symmL ℝ (y s) (e ⟨y s,v s⟩).2) = _
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hs,e.symmL_continuousLinearMapAt hs]

end Charts

abbrev joint (V W : PlaneBundle ℝ X) := V.rank.prodMk W.rank
abbrev D (V W : PlaneBundle ℝ X) (i : ℕ × ℕ) :=
  (jointLeft V W i).tensor (jointRight V W i)

variable (i : ℕ × ℕ)
def unpack (q : Level (joint V W) i) :
    (V.tensor W).Fiber q.val ≃ₗ[ℝ] (D V W i).E q := by
  obtain ⟨q,h⟩ := q
  subst i
  exact (fiberEquiv (joint V W) (D V W) q).toLinearEquiv.symm

lemma packed (q : Level (joint V W) i) (v : (V.tensor W).Fiber q.val) :
    (V.tensor W).point q.val v =
      ⟨(D V W i).rank,pack (joint V W) (D V W) i ⟨q,unpack i q v⟩⟩ := by
  obtain ⟨q,h⟩ := q
  subst i
  let e := fiberEquiv (joint V W) (D V W) q
  obtain ⟨w,rfl⟩ := e.surjective v
  have eq : unpack (joint V W q) ⟨q,rfl⟩ (e w) = w := e.symm_apply_apply w
  rw [eq]
  rfl

def left (q : Level (joint V W) i) : Level V.rank i.1 :=
  ⟨q.val,congrArg Prod.fst q.property⟩
def right (q : Level (joint V W) i) : Level W.rank i.2 :=
  ⟨q.val,congrArg Prod.snd q.property⟩

lemma unpackPure (q : Level (joint V W) i) (v : (jointLeft V W i).E q)
    (w : (jointRight V W i).E q) :
    (unpack i q).symm ((jointLeft V W i).tensorEquiv (jointRight V W i) q (v ⊗ₜ[ℝ] w)) =
      V.tensorEquiv W q.val (((atLevel V _ (left i q)).symm v) ⊗ₜ[ℝ]
        ((atLevel W _ (right i q)).symm w)) := by
  obtain ⟨q,h⟩ := q
  subst i
  rfl

lemma factor {Y : Type u} [TopologicalSpace Y] {n : ℕ} (g : C(Y,Level V.rank n))
    (c : Form V E) (p : Y) (v : (V.part n).F) (j : X) (hj : (g p).val ∈ E.U j) :
    let A := (V.part n).pullback g
    ContinuousAt (fun q => E.get j (g q).val (c.j (g q).val
      ((atLevel V n (g q)).symm ((chart A p).symmL ℝ q v)))) p := by
  intro A
  let e := chart A p
  let f : C(e.baseSet,X) := ⟨fun q => (g q.val).val,
    continuous_subtype_val.comp (g.continuous.comp continuous_subtype_val)⟩
  let w := fun q : e.baseSet => (atLevel V n (g q.val)).symm (e.symmL ℝ q.val v)
  have h : Continuous (fun q : e.baseSet => (⟨q.val,e.symmL ℝ q.val v⟩ : A.Total)) := by
    apply (e.continuousOn_symm.comp_continuous
      (continuous_subtype_val.prodMk (continuous_const (y := v)))
      (fun q : e.baseSet => ⟨q.property,mem_univ _⟩)).congr
    intro q
    erw [e.symmL_apply (R := ℝ) q.property v]
    rfl
  have hv : Continuous (fun q => V.point (f q) (w q)) := by
    apply (level_cont V n (fun q : e.baseSet => g q.val) w).mpr
    apply ((Pullback.continuous_lift (V.part n).F (V.part n).E g).comp h).congr
    intro q
    dsimp only [w]
    erw [(atLevel V n (g q.val)).apply_symm_apply]
    rfl
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  apply ContinuousWithinAt.continuousAt _ (e.open_baseSet.mem_nhds hp)
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ hp]
  exact ((c.topology f w).mp hv j).continuousAt
    (((E.isOpen j).preimage f.continuous).mem_nhds (show (⟨p,hp⟩ : e.baseSet) ∈ f ⁻¹' E.U j from hj))

def matrix (j : X) (q : Level (joint V W) i) :
    (D V W i).E q →ₗ[ℝ] (diag E F).F j :=
  (((diag E F).get j q.val).restrictScalars ℝ).comp
    ((incl a b q.val).comp (unpack i q).symm.toLinearMap)

lemma matrixAt (j : X) (p : Level (joint V W) i) (hp : p.val ∈ (diag E F).U j)
    (z : (D V W i).F) :
    ContinuousAt (fun q => matrix a b i j q ((chart (D V W i) p).symmL ℝ q z)) p := by
  let A := jointLeft V W i
  let B := jointRight V W i
  induction z using rankInd A B p with
  | add v w hv hw =>
    simp only [map_add]
    exact hv.add hw
  | pure v w =>
    let l : C(Level (joint V W) i,Level V.rank i.1) := ⟨left i,continuous_subtype_val.subtype_mk _⟩
    let r : C(Level (joint V W) i,Level W.rank i.2) := ⟨right i,continuous_subtype_val.subtype_mk _⟩
    have hv := factor l a p v j hp.1
    have hw := factor r b p w j hp.2
    have hc : Continuous (fun u : E.F j × F.F j => Products.pure (E.F j) (F.F j) u.1 u.2) :=
      continuousOn_univ.mp (Products.pure_cont (D := E.F j) (H := F.F j)
        continuous_fst.continuousOn continuous_snd.continuousOn)
    apply (hc.continuousAt.comp (hv.prodMk hw)).congr
    filter_upwards [(chart (D V W i) p).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt _ _ _)] with q hq
    dsimp only [matrix,LinearMap.comp_apply,LinearMap.restrictScalars_apply,LinearEquiv.coe_coe]
    rw [chartPure A B p q hq,unpackPure]
    erw [onPure a b q.val]
    rfl

lemma levelTest (y : T → Level (joint V W) i) (cy : Continuous y)
    (v : ∀ t, (V.tensor W).Fiber (y t).val) :
    Continuous (fun t => (V.tensor W).point (y t).val (v t)) ↔
      ∀ t j, (y t).val ∈ (diag E F).U j →
        ContinuousAt (fun s => (diag E F).get j (y s).val (incl a b (y s).val (v s))) t := by
  let u := fun t => unpack i (y t) (v t)
  let w := fun t => (⟨y t,u t⟩ : (D V W i).Total)
  simp_rw [packed i]
  refine ((Topology.IsEmbedding.sigmaMk («σ» := fun j => ((V.tensor W).part j).Total)
    (i := (D V W i).rank)).isInducing.continuous_iff (f := fun t =>
      pack (joint V W) (D V W) i (w t))).symm.trans ((pack_iff _ _ i w cy).trans ?_)
  rw [continuous_iff_continuousAt]
  refine forall_congr' fun t => ?_
  have test (j : X) (hj : (y t).val ∈ (diag E F).U j) :
      ContinuousAt w t ↔ ContinuousAt (fun s =>
        (diag E F).get j (y s).val (incl a b (y s).val (v s))) t := by
    have hi : Function.Injective (matrix a b i j (y t)) :=
      ((Function.LeftInverse.injective ((diag E F).right j _ hj)).comp
        (inj a b (y t).val)).comp (unpack i (y t)).symm.injective
    refine (criterion (D V W i) y cy t (matrix a b i j) hi
      (matrixAt a b i j (y t) hj) u).trans (continuousAt_congr ?_)
    filter_upwards with s
    change (diag E F).get j _ (incl a b _ ((unpack i (y s)).symm (unpack i (y s) (v s)))) = _
    rw [LinearEquiv.symm_apply_apply]
  exact ⟨fun h j hj => (test j hj).mp h,fun h =>
    (test _ ((diag E F).mem _)).mpr (h _ ((diag E F).mem _))⟩

lemma topology (x : C(T,X)) (v : ∀ t, (V.tensor W).Fiber (x t)) :
    Continuous (fun t => (V.tensor W).point (x t) (v t)) ↔
      ∀ j, ContinuousOn (fun t => (diag E F).get j (x t) (incl a b (x t) (v t)))
        (x ⁻¹' (diag E F).U j) := by
  let r := (joint V W).comp x
  let y := fun i (s : Level r i) => (⟨x s.val,s.property⟩ : Level (joint V W) i)
  have cy (i) : Continuous (y i) := (x.continuous.comp continuous_subtype_val).subtype_mk _
  constructor
  · intro h j t ht
    have ho : IsOpen {s | r s = r t} :=
      (isOpen_discrete ({r t} : Set (ℕ × ℕ))).preimage r.continuous
    apply ContinuousAt.continuousWithinAt
    apply ContinuousWithinAt.continuousAt _ (ho.mem_nhds (show r t = r t from rfl))
    rw [continuousWithinAt_iff_continuousAt_domRestrict _ (show t ∈ {s | r s = r t} from rfl)]
    exact (levelTest a b (r t) _ (cy _) (fun s => v s.val)).mp
      (h.comp continuous_subtype_val) ⟨t,rfl⟩ j ht
  · intro h
    apply BundleGroup.discreteLocal r
    intro i
    apply (levelTest a b i _ (cy i) (fun s => v s.val)).mpr
    intro s j hj
    exact ((h j).continuousAt (((diag E F).isOpen j |>.preimage x.continuous).mem_nhds
      (show s.val ∈ x ⁻¹' (diag E F).U j from hj))).comp continuous_subtype_val.continuousAt

lemma fixedRange (x : X) (z : (diag E F).F x) :
    (diag E F).lift x z = z ↔ ∃ v, incl a b x v = z := by
  refine ⟨fun hz => ?_,by rintro ⟨v,rfl⟩; exact inv a b x v⟩
  obtain ⟨⟨v,w⟩,h⟩ := (bij a b x).2 z
  let r := fun v => (⟨incl a b x v,inv a b x v⟩ : invariant (diag E F) x)
  have e : (r v,r w) = ((⟨z,hz⟩ : invariant (diag E F) x),0) := by
    apply (decompose (diag E F) x).injective
    change splitMap a b x (v,w) = z + Complex.I • (0 : (diag E F).F x)
    rw [h,smul_zero,add_zero]
  exact ⟨v,congrArg Subtype.val (congrArg Prod.fst e)⟩
end Tensor

theorem tensorForms : tensorFormsType.{u} := by
  intro X _ _ _ V W E F a b
  exact ⟨Products.box E F,⟨⟨Tensor.incl a b,Tensor.fixedRange a b,Tensor.bij a b,
    fun f v => Tensor.topology a b f v⟩⟩⟩

end Forms
end IndexGeometry.TOP05.RealGluing
