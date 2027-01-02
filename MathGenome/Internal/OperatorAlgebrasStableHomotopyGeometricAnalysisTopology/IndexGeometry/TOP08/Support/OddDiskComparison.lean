import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddDiskComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MiddleImmersion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedNull
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.OddDiskComparison
open IndexGeometry.TOP08.Geometry IntersectionSpec FramedSumSpec OddDiskComparisonSpec
open scoped Manifold
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {P : Space} {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {m k r : ℕ} {R : NormalMapSpec.Representative (2*k) A}
  {b : R.M} {S : Sphere P}

private theorem transportBasis (V : TOP05.PlaneBundle ℝ X) {x y : X} (h : x = y)
    (d : Module.Basis (Fin r) ℝ (V.Fiber x)) :
    ∃ q : E r ≃ₗ[ℝ] V.Fiber y, ∀ i, HEq (q (Pi.single i 1)) (d i) := by
  subst y
  refine ⟨d.equivFun.symm, fun i => heq_of_eq ?_⟩
  apply d.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  simp [Pi.single_apply,eq_comm]

private theorem point_eq (V : TOP05.PlaneBundle ℝ X) {x y : X} (h : x = y)
    {v : V.Fiber x} {w : V.Fiber y} (e : HEq v w) :
    V.point x v = V.point y w := by
  subst y
  rw [eq_of_heq e]

private theorem columns_sum (N : E k →ₗ[ℝ] E m) (s : E k) :
    N s = ∑ i, s i • N (Pi.single i 1) := by
  have h := congrArg N ((Pi.basisFun ℝ (Fin k)).sum_repr s)
  simpa [map_sum,Pi.basisFun_apply] using h.symm

/-- After identifying the base points, agreement on standard basis vectors
determines the ambient normal component for every input. -/
private theorem tail_eq (p : R.M) {y : X} (e : y = R.f p)
    (q : E r ≃ₗ[ℝ] (NormalSpec.stabilized A R.b.extra).Fiber y)
    (L : E r →ₗ[ℝ] E R.b.ambient)
    (h : ∀ i, ∃ z, HEq z (q (Pi.single i 1)) ∧
      L (Pi.single i 1) = ((R.b.iso p).symm z).val)
    (v : NormalSpec.normal R.M R.b.emb p)
    (u : (NormalSpec.stabilized A R.b.extra).Fiber y) (hu : HEq u (R.b.iso p v)) :
    L (q.symm u) = v.val := by
  subst y
  let J := (NormalSpec.normal R.M R.b.emb p).subtype.comp
    (q.trans (R.b.iso p).symm).toLinearMap
  have eq : L = J := by
    apply (Pi.basisFun ℝ (Fin r)).ext
    intro i
    obtain ⟨z,hz,hi⟩ := h i
    rw [eq_of_heq hz] at hi
    rw [Pi.basisFun_apply]
    exact hi
  rw [eq]
  change ((R.b.iso p).symm (q (q.symm u))).val = _
  rw [LinearEquiv.apply_symm_apply,eq_of_heq hu,LinearEquiv.symm_apply_apply]

variable (S)

private theorem rim_unit (x : P) : ‖(S.rim x).val‖ = 1 := by
  have mem := Set.mem_range_self (f := S.rim) x
  rwa [S.boundary] at mem

private theorem cone_height (q : Time × P) : ‖(cone S q).val‖ = q.1.val := by
  change ‖q.1.val • (S.rim q.2).val‖ = _
  rw [norm_smul,rim_unit,mul_one,Real.norm_of_nonneg q.1.property.1]

private theorem cone_rim (x : P) : cone S (1,x) = S.rim x := by
  exact Subtype.ext (one_smul ℝ _)

private theorem cone_quotient : Topology.IsQuotientMap (cone S) := by
  let : CompactSpace P := S.closed.1
  refine Topology.IsQuotientMap.of_surjective_continuous ?_ (cone S).continuous
  intro y
  by_cases h : y.val = 0
  · have mem : Pi.single 0 (1 : ℝ) ∈ Set.range S.radial := by
      rw [S.onto]
      simp [Pi.single_apply]
    obtain ⟨x,_⟩ := mem
    exact ⟨(0,x),Subtype.ext ((zero_smul ℝ _).trans h.symm)⟩
  have hn := norm_ne_zero_iff.mpr h
  have n : ‖‖y.val‖⁻¹ • y.val‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hn]
  let u : Disk P.dim := ⟨‖y.val‖⁻¹ • y.val,by rw [Metric.mem_closedBall,dist_zero_right,n]⟩
  have mem : u ∈ Set.range S.rim := by rw [S.boundary]; exact n
  obtain ⟨x,hx⟩ := mem
  have hy : ‖y.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using y.property
  refine ⟨(⟨‖y.val‖,norm_nonneg _,hy⟩,x),Subtype.ext ?_⟩
  change ‖y.val‖ • (S.rim x).val = y.val
  rw [hx]
  exact smul_inv_smul₀ hn _

private theorem cone_eq {p q : Time × P} (e : cone S p = cone S q) :
    p = q ∨ (p.1 = 0 ∧ q.1 = 0) := by
  obtain ⟨t,x⟩ := p
  obtain ⟨s,y⟩ := q
  have ts : t = s := Subtype.ext ((cone_height S (t,x)).symm.trans
    ((congrArg (fun u => ‖u.val‖) e).trans (cone_height S (s,y))))
  subst s
  by_cases ht : t.val = 0
  · exact Or.inr ⟨Subtype.ext ht,Subtype.ext ht⟩
  have xy : x = y := FramedCollar.rim_injective S
    (Subtype.ext (smul_right_injective _ ht (congrArg Subtype.val e)))
  exact Or.inl (congrArg (Prod.mk t) xy)

variable {S}

/-- Choose the basis over a preimage of each disk point. Constancy at the
centre makes the columns independent of that choice, so their continuity
in the total space follows from the quotient topology. -/
private theorem descend_basis (a : Core S R b) (F : MiddleSpec.Family R P)
    (T : MiddleSpec.Triv R F r (fun _ _ => True))
    (hd : ∀ t x, F.disk (t,x) = a.fill (cone S (t,x))) :
    let V := NormalSpec.stabilized A R.b.extra
    ∃ q : ∀ y, E r ≃ₗ[ℝ] V.Fiber (a.fill y),
      (∀ i, Continuous fun y => V.point (a.fill y) (q y (Pi.single i 1))) ∧
      ∀ x i, HEq (q (S.rim x) (Pi.single i 1)) (T.basis (1,x) i) := by
  let V := NormalSpec.stabilized A R.b.extra
  have ex (y : Disk P.dim) : ∃ q : E r ≃ₗ[ℝ] V.Fiber (a.fill y),
      ∀ p, cone S p = y → ∀ i, HEq (q (Pi.single i 1)) (T.basis p i) := by
    obtain ⟨p,rfl⟩ := (cone_quotient S).surjective y
    obtain ⟨q,hq⟩ := transportBasis V (hd p.1 p.2) (T.basis p)
    refine ⟨q,fun z hz i => (hq i).trans ?_⟩
    rcases cone_eq S hz with h|⟨hz0,hp0⟩
    · subst z
      rfl
    · obtain ⟨t,x⟩ := p
      obtain ⟨s,y⟩ := z
      change t = 0 at hp0
      change s = 0 at hz0
      subst t s
      exact T.constant x y trivial i
  choose q hq using ex
  refine ⟨q,fun i => ?_,fun x i => hq _ _ (cone_rim S x) i⟩
  apply (cone_quotient S).continuous_iff.mpr
  exact (T.cont i).congr fun p => point_eq V (hd p.1 p.2) (hq _ p rfl i).symm

private theorem descend_path (S : Sphere P) {F : MiddleSpec.Family R P}
    {T : MiddleSpec.Triv R F r (fun _ _ => True)} {L H}
    (stable : MiddleSpec.Stable T L H) :
    ∃ J : Disk P.dim → E R.b.ambient ≃ₗ[ℝ] E R.b.ambient,
      (∀ w, Continuous fun y => J y w) ∧ ∀ x, J (S.rim x) = H (1,x) := by
  choose p hp using (cone_quotient S).surjective
  have he (z : Time × P) : H (p (cone S z)) = H z := by
    rcases cone_eq S (hp (cone S z)) with h|⟨h,g⟩
    · rw [h]
    · apply LinearEquiv.ext
      intro v
      generalize p (cone S z) = u at *
      obtain ⟨t,x⟩ := u
      obtain ⟨s,y⟩ := z
      change t = 0 at h
      change s = 0 at g
      subst t s
      exact (stable.2.1 x v).trans (stable.2.1 y v).symm
  refine ⟨fun y => H (p y),fun w => ?_,fun x => ?_⟩
  · apply (cone_quotient S).continuous_iff.mpr
    exact (stable.1.comp (continuous_id.prodMk (continuous_const (y := w)))).congr
      fun z => DFunLike.congr_fun (he z).symm w
  · exact (congrArg (fun y => H (p y)) (cone_rim S x).symm).trans (he (1,x))

open private MiddleTangentAdjustment.block MiddleTangentAdjustment.block_apply
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MiddleTangentAdjustment
open FramedNull
open TOP05.BordismSpec (resize)

private def first (hk : 3 ≤ k) (s : E k) := (-1 : ℝ)^k * s ⟨0,by omega⟩
private def rest (hk : 3 ≤ k) (s : E k) : E (k-1) :=
  fun i => s ⟨i.val+1,by omega⟩

/-- Exchange the signed first normal coordinate with the radial direction,
then concatenate the remaining normal and stabilization coordinates. -/
private def rearrange (hk : 3 ≤ k) (size : 2*k+r = m) (v : E (k+1)) :
    (E (k+1) × E k × E r) →ₗ[ℝ] (E m × ℝ) where
  toFun p :=
    let a := radialSwap v (p.1,first hk p.2.1)
    (MiddleTangentAdjustment.block size (MiddleTangentAdjustment.block (show k+1+(k-1) = 2*k by omega) (a.1,rest hk p.2.1),p.2.2),a.2)
  map_add' p q := by
    have h : first hk (p.2.1 + q.2.1) = first hk p.2.1 + first hk q.2.1 := mul_add _ _ _
    have g : rest hk (p.2.1 + q.2.1) = rest hk p.2.1 + rest hk q.2.1 := rfl
    simp only [Prod.fst_add,Prod.snd_add,h,g,← Prod.mk_add_mk,map_add]
  map_smul' c p := by
    have h : first hk (c • p.2.1) = c • first hk p.2.1 := mul_left_comm _ _ _
    have g : rest hk (c • p.2.1) = c • rest hk p.2.1 := rfl
    simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,h,g,← Prod.smul_mk,map_smul]

private theorem rearrange_bijective (hk : 3 ≤ k) (size : 2*k+r = m) (v : E (k+1)) :
    Function.Bijective (rearrange hk size v) := by
  have inj : Function.Injective (rearrange hk size v) := by
    rintro ⟨l,s,z⟩ ⟨l',s',z'⟩ e
    obtain ⟨u,t⟩ := Prod.mk.inj e
    obtain ⟨u,hz⟩ := Prod.mk.inj ((MiddleTangentAdjustment.block size).injective u)
    obtain ⟨u,d⟩ := Prod.mk.inj ((MiddleTangentAdjustment.block (show k+1+(k-1) = 2*k by omega)).injective u)
    have a : radialSwap v (l,first hk s) = radialSwap v (l',first hk s') := Prod.ext u t
    obtain ⟨hl,f⟩ := Prod.mk.inj ((radialSwap v).injective a)
    have hs : s = s' := by
      funext ⟨i,hi⟩
      cases i with
      | zero => exact mul_left_cancel₀ (by norm_num : (-1 : ℝ)^k ≠ 0) f
      | succ i => exact congrFun d ⟨i,by omega⟩
    exact Prod.ext hl (Prod.ext hs hz)
  refine ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj⟩
  simp only [E,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,Module.finrank_self]
  omega

set_option backward.isDefEq.respectTransparency true

private theorem comparison_map (hk : 3 ≤ P.dim) (S : Sphere P)
    (size : 2*P.dim+r = m)
    (J : Disk P.dim → E m ≃ₗ[ℝ] E m) (cJ : ∀ w, Continuous fun y => J y w) :
    ∃ B : Disk P.dim → (E (P.dim+1) × E P.dim × E r) ≃ₗ[ℝ] (E m × ℝ),
      (∀ z, Continuous fun y => B y z) ∧
      ∀ x (w : GEO12.Tangent P x) (t : ℝ) (s : E P.dim) (z : E r),
        B (S.rim x) (NormalSpec.derivative P S.radial x w + t • S.radial x,s,z) =
          (J (S.rim x) (resize size (Fin.append
            (resize (show P.dim+1+(P.dim-1) = 2*P.dim by omega)
              (Fin.append (NormalSpec.derivative P S.radial x w + first hk s • S.radial x)
                (rest hk s))) z)),t) := by
  obtain ⟨v,hv⟩ := radial_extension S
  let B := fun y => (LinearEquiv.ofBijective _ (rearrange_bijective hk size (v y))).trans
    ((J y).prodCongr (LinearEquiv.refl ℝ ℝ))
  let h : P.dim+1+(P.dim-1) = 2*P.dim := by omega
  have eval (y) (l : E (P.dim+1)) (s : E P.dim) (z : E r) :
      B y (l,s,z) =
        let a := radialSwap (v y) (l,first hk s)
        (J y (MiddleTangentAdjustment.block size (MiddleTangentAdjustment.block h (a.1,rest hk s),z)),a.2) := rfl
  refine ⟨B,?_,?_⟩
  · rintro ⟨l,s,z⟩
    have ca : Continuous fun y => radialSwap (v y) (l,first hk s) := by
      have cc : Continuous fun y => (v y,l,first hk s) := v.continuous.prodMk continuous_const
      exact Continuous.comp (f := fun y => (v y,l,first hk s))
        (radialSwap_continuous (k := P.dim+1)) cc
    have cj : Continuous fun y => (J y).toLinearMap.toContinuousLinearMap :=
      continuous_clm_apply.mpr cJ
    simp only [eval]
    exact (cj.clm_apply ((MiddleTangentAdjustment.block size).toLinearMap.continuous_of_finiteDimensional.comp
      (((MiddleTangentAdjustment.block h).toLinearMap.continuous_of_finiteDimensional.comp
        (ca.fst.prodMk (continuous_const (y := rest hk s)))).prodMk (continuous_const (y := z))))).prodMk ca.snd
  · intro x w t s z
    rw [eval,radialSwap_boundary S v hv]
    simp only [MiddleTangentAdjustment.block_apply]

/-- Continuous comparison over the given filling, with the prescribed
differential and normal-map isomorphism on its rim. -/
theorem comparison : OddDiskComparisonSpec.comparison := by
  intro k hk _ X _ A R _ b U
  obtain ⟨P,dim,closed,e,smooth,image,z,gen⟩ := U
  subst k
  intro S he
  change Sphere P at S
  have ee : S.radial = e := eq_of_heq he
  subst e
  intro a F framed hu hd
  let U : MiddleSpec.Sphere P.dim := ⟨P,rfl,closed,S.radial,smooth,image,z,gen⟩
  change Core S R b at a
  change MiddleSpec.Family R P at F
  change OddSpec.Framed R U hk F at framed
  obtain ⟨r,T,L,H,act,stable,endpoint⟩ := framed
  obtain ⟨q,cq,hq⟩ := descend_basis a F T hd
  obtain ⟨J,cJ,hJ⟩ := descend_path S stable
  obtain ⟨B,cB,hB⟩ := comparison_map hk S T.size J cJ
  obtain ⟨N,cN,hN⟩ := MiddleImmersion.normalFrame U hk act stable endpoint
  have uf : (F.u : P → R.M) = baseMap a.lift := funext hu
  refine ⟨r,q,B,fun i x => N x (Pi.single i 1),cq,cB,fun i =>
    cN.comp (continuous_id.prodMk (continuous_const (y := (Pi.single i 1 : E P.dim)))),?_,?_⟩
  · intro i x
    rw [← uf]
    obtain ⟨_,hr,_⟩ := hN x
    change _ ∈ Set.range _
    rw [← hr]
    refine ⟨(0,Pi.single i 1),?_⟩
    simp
  · intro x w t s v u huv
    have tail := T.matchRim x
    rw [uf] at tail
    have ht := tail_eq (R := R) _ (a.edge x) (q (S.rim x)) (T.tail x)
      (fun i => by
        obtain ⟨z,hz,h⟩ := tail i
        exact ⟨z,hz.trans (hq x i).symm,h⟩) v u huv
    rw [hB,hJ]
    have eq := (hN x).2.2 w s ((q (S.rim x)).symm u)
    rw [uf,ht,columns_sum (N x)] at eq
    exact Prod.ext eq rfl

end IndexGeometry.TOP08.OddDiskComparison
