import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CollarTransport
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CollarIsotopyTracks
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.NeatNormalBundle
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Localization.Partitions
import Batteries.Tactic.OpenPrivate
noncomputable section
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.MapClassData
open SmoothManifolds.BoundaryData SmoothManifolds.CollarData
open SmoothManifolds.BundleOperationsData SmoothManifolds.TangentData
open SmoothManifolds.ModelData SmoothManifolds.PartitionData
open Specs.Geo06.TubularParametrizations Set Filter
open Specs.Geo06.NeatNormalBundle Specs.Geo06.TangentDifferential
open scoped Classical Topology
namespace IndexGeometry.GEO12.Support.CollarTransport
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open private manifoldContDiffAt_comp from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps
open private quotient_equiv dimension_pos_of_boundary normal_right_inverse tangent_realization_map_smooth
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.NeatNormalBundle
open private smooth_pullback_lift from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ImmersionNormalBundle
open private collarChart collarChart_mem collarChart_source collarChart_apply collarMap collarMap_openEmbedding
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CollarIsotopyTracks
open private scalar_comp_at from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential

variable {n m : ℕ} {a b : SmoothManifolds.ModelKind} {Y : Type} [TopologicalSpace Y]
    {s : Set Y} {S : SmoothManifold n a s} {T : SmoothManifold m b Y}

private theorem localRep (T : SmoothManifold m b Y) {U : Set Y} (ho : IsOpen U)
    {x : Y} (hx : x ∈ U) (F : Y → Y)
    (hf : ∀ y ∈ U, ManifoldSmoothAt T.smoothStructure.val T.smoothStructure.val F y) :
    ∃ G, IsSmoothMap T T G ∧ G =ᶠ[𝓝 x] F := by
  obtain ⟨e,he,xe⟩ := T.smoothStructure.property.1.1 x
  have ht' : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target ho
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp ht' (e x) ⟨e.map_source xe,by simpa [e.left_inv xe]⟩
  let V := e.source ∩ e ⁻¹' Metric.ball (e x) δ
  have hV : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  obtain ⟨u,hu,ub,u1,us,_⟩ := SmoothManifolds.exists_local_bump T x V hV
    ⟨xe,Metric.mem_ball_self hδ⟩
  let A : Y → ModelSpace m b := fun y =>
    ⟨u y • (e y).val + (1-u y) • (e x).val,
      SmoothManifolds.convex_modelSet m b (e y).property (e x).property
        (ub y).1 (sub_nonneg.mpr (ub y).2) (by ring)⟩
  have az (y : Y) (h : y ∉ sectionSupport u) : A y = e x := by
    have hz : u y = 0 := by
      by_contra hn
      exact h (subset_closure hn)
    exact Subtype.ext (by simp [A,hz])
  have ha (y : Y) : A y ∈ e.target ∩ e.symm ⁻¹' U := by
    apply hd
    by_cases h : y ∈ sectionSupport u
    · exact convex_ball (e x).val δ (show (e y).val ∈ Metric.ball (e x).val δ from (us h).2)
        (Metric.mem_ball_self hδ) (ub y).1 (sub_nonneg.mpr (ub y).2) (by ring)
    · rw [az y h]; exact Metric.mem_ball_self hδ
  refine ⟨F ∘ e.symm ∘ A, fun y => manifoldContDiffAt_comp
    T.smoothStructure.property.1.1 ?_ (hf _ (ha y).2), ?_⟩
  · obtain ⟨d,hd',yd,H,W,hW,yW,hw,eqH⟩ : ∃ d ∈ T.smoothStructure.val, y ∈ d.source ∧
        ∃ H : Euclidean m → Euclidean m, ∃ W, IsOpen W ∧ (d y).val ∈ W ∧ ContDiffOn ℝ (⊤ : ℕ∞) H W ∧
          (fun z => H (d z).val) =ᶠ[𝓝 y] (fun z => (A z).val) := by
      by_cases h : y ∈ sectionSupport u
      · obtain ⟨W,hW,yW,g,hg,eg⟩ := (hu y).2 e he (us h).1
        have hg' := contDiffOn_pi.mp hg 0
        refine ⟨e,he,(us h).1,fun v => g v 0 • v + (1-g v 0) • (e x).val,W,hW,yW,
          (hg'.smul contDiffOn_id).add ((contDiffOn_const.sub hg').smul contDiffOn_const),?_⟩
        filter_upwards [eg] with z hz
        simp only [A,hz]
      · obtain ⟨d,hd',yd⟩ := T.smoothStructure.property.1.1 y
        refine ⟨d,hd',yd,fun _ => (e x).val,univ,isOpen_univ,mem_univ _,contDiffOn_const,?_⟩
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with z hz
        exact congrArg Subtype.val (az z hz).symm
    have ca : ContinuousAt A y := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      ((((hw.contDiffAt (hW.mem_nhds yW)).continuousAt).comp (f := fun z => (d z).val) (continuous_subtype_val.continuousAt.comp (f := fun z => d z) (d.continuousAt yd))).congr eqH)
    apply (Geo06.ManifoldMaps.manifoldContDiffAt_iff_oneChart _ _ _
      T.smoothStructure.property.1 T.smoothStructure.property.1 (e.symm ∘ A) y).mpr
    refine ⟨(e.continuousAt_symm (ha y).1).comp ca,d,hd',e,he,yd,e.map_target (ha y).1,
      W,hW,yW,H,hw,?_⟩
    filter_upwards [eqH] with z hz
    rw [Function.comp_apply,e.right_inv (ha z).1,hz]
  · filter_upwards [u1,e.open_source.mem_nhds xe] with z hz hze
    have hz' : A z = e z := Subtype.ext (by simp [A,hz])
    simp only [Function.comp_apply,hz',e.left_inv hze]

private theorem timeVector {X : Type} [TopologicalSpace X] {R : SmoothManifold n a X}
    (D : SmoothCollar R) (p : intrinsicBoundary R) (t : CollarTime) :
    ∃ v : TangentSpace R (collarMap D (p,t)), ∀ (k : SmoothGerm R (collarMap D (p,t)))
      (f : X → ℝ), Germ.ofFun f = k.val → ∀ c d : ℝ,
      (∀ u : CollarTime, f (collarMap D (p,u)) = c + u.val * d) → v.val k = d := by
  cases n with
  | zero => exact (lt_irrefl _ (dimension_pos_of_boundary R p)).elim
  | succ n =>
    cases a with
    | euclidean => exact False.elim ((show intrinsicBoundary R ⊆ ∅ by
        rw [Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean R]) p.property)
    | halfSpace =>
      let : Nonempty (ModelSpace (n+1) .halfSpace) := ⟨⟨0,by simp [modelSet,halfSpaceSet]⟩⟩
      obtain ⟨e,he,hp⟩ := R.smoothStructure.property.1.1 p.val
      obtain ⟨_,_,hf⟩ := SmoothManifolds.exists_boundary_smoothManifold R
      obtain ⟨b,_,hb⟩ := hf e he ⟨⟨p,hp⟩⟩
      let C := collarChart D b
      have hc := collarChart_mem D he hb
      have hs := (collarChart_source D hb (p,t)).mpr hp
      let w : Euclidean (n+1) := Pi.single (Fin.last n) 1
      obtain ⟨v,hv⟩ := (SmoothManifolds.coordinateDerivationMap_bijective R _ C hc hs).2 w
      refine ⟨v,?_⟩
      intro k f hk c d h
      obtain ⟨H,hH⟩ := SmoothManifolds.exists_germChartExtension R _ C hc hs k
      rw [SmoothManifolds.derivation_coordinate_formula R _ C hc hs v k H hH]
      have hv' (i) : v.val (SmoothManifolds.coordinateGerm R _ C hc hs i) = w i := congrFun hv i
      simp only [hv',w,Pi.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
        ite_true]
      let z := (C (collarMap D (p,t))).val
      let L := fun r : ℝ => z + (r-t.val) • w
      have hl (u : CollarTime) : L u.val = (C (collarMap D (p,u))).val := by
        unfold L z C
        rw [collarChart_apply D hb (p,t) hp,collarChart_apply D hb (p,u) hp]
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [w,collarCoordinates]
      obtain ⟨⟨U,hU,ht,hHU⟩,heq⟩ := hH
      have hL : HasDerivAt L w t.val := by
        simpa [L] using (((hasDerivAt_id' t.val).sub_const t.val).smul_const w).const_add z
      have hh := ((hHU.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
      have hh' : HasFDerivAt H (fderiv ℝ H z) (L t.val) := by rw [hl]; exact hh
      have he : H ∘ L =ᶠ[𝓝[Ico (0:ℝ) 1] t.val] fun r => c + r*d := by
        rw [← map_nhds_subtype_val t]
        apply eventually_map.mpr
        have hcont : Continuous (fun u : CollarTime => collarMap D (p,u)) :=
          (collarMap_openEmbedding D).continuous.comp (continuous_const.prodMk continuous_id)
        filter_upwards [hcont.continuousAt.eventually (Germ.coe_eq.mp (heq.trans hk.symm))] with u hu
        rw [Function.comp_apply,hl,← h u]
        exact hu
      have hd : HasDerivAt (fun r => c + r*d) d t.val := by
        simpa using ((hasDerivAt_id' t.val).mul_const d).const_add c
      have hu := uniqueDiffOn_Ico 0 1 _ t.property
      exact ((hh'.comp_hasDerivAt t.val hL).hasDerivWithinAt.derivWithin hu).symm.trans
        ((hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem he t.property).derivWithin hu)

private def Acts (T : SmoothManifold m b Y) (x y : Y) (F : Y → Y)
    (J : TangentSpace T x →ₗ[ℝ] TangentSpace T y) : Prop :=
  ∀ (v : TangentSpace T x) (h : SmoothGerm T y) (k : SmoothGerm T x) (g : Y → ℝ),
    Germ.ofFun g = h.val → Germ.ofFun (g ∘ F) = k.val → (J v).val h = v.val k

private theorem pullGerm {X : Type} [TopologicalSpace X] {R : SmoothManifold n a X}
    {f : X → Y} (hf : IsSmoothMap R T f) {x : X} {y : Y} (eq : f x = y)
    (g : Y → ℝ) (k : SmoothGerm T y) (hk : Germ.ofFun g = k.val) :
    ∃ l : SmoothGerm R x, Germ.ofFun (g ∘ f) = l.val := by
  subst y
  obtain ⟨u,hu,he⟩ := (SmoothManifolds.mem_smoothGermAlgebra_iff T _ _).mp k.property
  refine ⟨⟨Germ.ofFun (u ∘ f),(SmoothManifolds.mem_smoothGermAlgebra_iff R _ _).mpr
    ⟨_,scalar_comp_at (hf x) hu,rfl⟩⟩,?_⟩
  exact Germ.coe_eq.mpr ((Germ.coe_eq.mp (hk.trans he)).comp_tendsto (hf x).1)

private theorem spanLinear {U V W : Type}
    [AddCommMonoid U] [Module ℝ U] [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid W] [Module ℝ W]
    (i : U →ₗ[ℝ] W) (J : V →ₗ[ℝ] W)
    (E : W →ₗ[ℝ] Euclidean (m+1)) (hE : Function.Injective E)
    (A : V →ₗ[ℝ] Euclidean (m+1)) (hA : Function.Surjective A)
    (hJ : ∀ v (j : Fin m), E (J v) j.castSucc = A v j.castSucc)
    (v : U) (hi : E (i v) = Pi.single (Fin.last m) 1) :
    i.range ⊔ J.range = ⊤ := by
  apply top_unique
  intro w _
  obtain ⟨u,hu⟩ := hA (E w)
  let c := E w (Fin.last m) - E (J u) (Fin.last m)
  refine Submodule.mem_sup.mpr ⟨i (c • v),⟨_,rfl⟩,J u,⟨_,rfl⟩,hE ?_⟩
  rw [map_add,map_smul,map_smul,hi]
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [c,hJ,hu]

variable (D : SmoothCollar S) (B : SmoothCollar T) (N : NormalBundle S T Subtype.val)

private theorem spanCollar (hi : IsSmoothMap S T Subtype.val)
    (p : intrinsicBoundary S) (q : intrinsicBoundary T)
    (hm : ∀ u, (collarMap D (p,u)).val = collarMap B (q,u))
    (α : CollarTime → CollarTime) (F : Y → Y)
    (hf : ∀ z u, F (collarMap B (z,u)) = collarMap B (z,α u))
    (t : CollarTime) (x y : s) (hx : x.val = collarMap B (q,t))
    (hy : y = collarMap D (p,α t))
    (J : TangentSpace T x.val →ₗ[ℝ] TangentSpace T y.val) (hj : Acts T x.val y.val F J) :
    (N.differential y).range ⊔ J.range = ⊤ := by
  subst y
  cases m with
  | zero => exact (lt_irrefl _ (dimension_pos_of_boundary T q)).elim
  | succ m =>
    cases b with
    | euclidean => exact False.elim ((show intrinsicBoundary T ⊆ ∅ by
        rw [Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean T]) q.property)
    | halfSpace =>
      let : Nonempty (ModelSpace (m+1) .halfSpace) := ⟨⟨0,by simp [modelSet,halfSpaceSet]⟩⟩
      obtain ⟨e,he,hq⟩ := T.smoothStructure.property.1.1 q.val
      obtain ⟨_,_,hb⟩ := SmoothManifolds.exists_boundary_smoothManifold T
      obtain ⟨d,_,hd⟩ := hb e he ⟨⟨q,hq⟩⟩
      let C := collarChart B d
      have hc := collarChart_mem B he hd
      have hs : x.val ∈ C.source := hx.symm ▸ (collarChart_source B hd (q,t)).mpr hq
      let y := collarMap D (p,α t)
      have ht : y.val ∈ C.source := by
        rw [show y.val = _ from hm (α t)]
        exact (collarChart_source B hd (q,α t)).mpr hq
      obtain ⟨v,hv⟩ := timeVector D p (α t)
      refine spanLinear _ J _ (SmoothManifolds.coordinateDerivationMap_bijective T y.val C hc ht).1
        _ (SmoothManifolds.coordinateDerivationMap_bijective T x.val C hc hs).2 ?_ v ?_
      · intro w j
        refine hj w _ _ (fun z => (C z).val j.castSucc) rfl ?_
        apply (Germ.coe_eq (g := fun z => (C z).val j.castSucc) (l := 𝓝 x.val)).mpr
        rw [hx,← (collarMap_openEmbedding B).map_nhds_eq (q,t)]
        apply eventually_map.mpr
        have ho : IsOpen {z : CollarSource T | z.1.val ∈ e.source} :=
          e.open_source.preimage (continuous_subtype_val.comp continuous_fst)
        filter_upwards [ho.mem_nhds (show (q,t) ∈ _ from hq)] with z hz
        simp only [Function.comp_apply,C,hf z.1 z.2,collarChart_apply B hd (z.1,α z.2) hz,
          collarChart_apply B hd z hz,collarCoordinates,Fin.snoc_castSucc]
      · funext i
        let g := fun z => (C z).val i
        let k := SmoothManifolds.coordinateGerm T y.val C hc ht i
        obtain ⟨l,hl⟩ := pullGerm hi (x := y) rfl g k rfl
        refine (N.isDifferential y v k l g rfl hl).trans
          (hv l _ hl ((collarCoordinates e (q,timeZero)) i) _ ?_)
        intro u
        change (C (collarMap D (p,u)).val).val i = _
        rw [hm,collarChart_apply B hd (q,u) hq]
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [collarCoordinates,timeZero]

private theorem acts_unique {x y : Y} {F G : Y → Y}
    {J K : TangentSpace T x →ₗ[ℝ] TangentSpace T y}
    (hJ : Acts T x y F J) (hK : Acts T x y G K)
    (hg : IsSmoothMap T T G) (he : G x = y) (eq : G =ᶠ[𝓝 x] F) : J = K := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply LinearMap.ext
  intro k
  obtain ⟨g,_,hk⟩ := (SmoothManifolds.mem_smoothGermAlgebra_iff T _ _).mp k.property
  obtain ⟨l,hl⟩ := pullGerm hg he g k hk.symm
  exact (hJ v k l g hk.symm ((Germ.coe_eq.mpr (eq.symm.fun_comp g)).trans hl)).trans
    (hK v k l g hk.symm hl).symm

private theorem chooseJ (T : SmoothManifold m b Y) {x y : Y} (F G : Y → Y)
    (hg : IsSmoothMap T T G) (he : G x = y) (eq : G =ᶠ[𝓝 x] F) :
    ∃ J, Acts T x y F J := by
  subst y
  refine ⟨differentialValue T T G hg x,fun v h k g hh hk =>
    Geo06.TangentDifferential.differential_spec T T G hg x v h k g hh
      ((Germ.coe_eq.mpr (eq.fun_comp g)).trans hk)⟩

private theorem acts_total {x y : Y} {F G : Y → Y}
    {J : TangentSpace T x →ₗ[ℝ] TangentSpace T y}
    (hJ : Acts T x y F J) (hg : IsSmoothMap T T G) (he : G x = y) (eq : G =ᶠ[𝓝 x] F)
    (w : TangentSpace T x) :
    (⟨y,J w⟩ : Bundle.TotalSpace (Euclidean m) (TangentSpace T)) =
      ⟨G x,differentialValue T T G hg x w⟩ := by
  subst y
  rw [acts_unique hJ (Geo06.TangentDifferential.differential_spec T T G hg x) hg rfl eq]

private theorem mapRange (hi : IsSmoothMap S T Subtype.val)
    (r : s → s) (hr : IsSmoothMap S S r) (x : s)
    (F G : Y → Y) (hg : IsSmoothMap T T G) (eq : G =ᶠ[𝓝 x.val] F)
    (he : G ∘ (Subtype.val : s → Y) =ᶠ[𝓝 x] Subtype.val ∘ r)
    (J : TangentSpace T x.val →ₗ[ℝ] TangentSpace T (r x).val)
    (hJ : Acts T x.val (r x).val F J) :
    (N.differential x).range ≤ (N.differential (r x)).range.comap J := by
  rintro _ ⟨v,rfl⟩
  refine ⟨differentialValue S S r hr x v,?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro k
  obtain ⟨g,_,hk⟩ := (SmoothManifolds.mem_smoothGermAlgebra_iff T _ _).mp k.property
  obtain ⟨l,hl⟩ := pullGerm hi (x := r x) rfl g k hk.symm
  obtain ⟨u,hu⟩ := pullGerm hr (x := x) rfl _ l hl
  obtain ⟨w,hw⟩ := pullGerm hg (x := x.val) he.self_of_nhds g k hk.symm
  exact (N.isDifferential (r x) _ k l g hk.symm hl).trans
    ((Geo06.TangentDifferential.differential_spec S S r hr x v l u _ hl hu).trans
    (((N.isDifferential x v w u _ hw ((Germ.coe_eq.mpr (he.fun_comp g)).trans hu)).symm).trans
    (hJ _ k w g hk.symm ((Germ.coe_eq.mpr (eq.symm.fun_comp g)).trans hw)).symm))

private theorem descend {x y : s} (J : TangentSpace T x.val →ₗ[ℝ] TangentSpace T y.val)
    (hm : (N.differential x).range ≤ (N.differential y).range.comap J)
    (hs : (N.differential y).range ⊔ J.range = ⊤) :
    ∃ P : NormalFiber N x ≃ₗ[ℝ] NormalFiber N y,
      ∀ w, normalProjection N y (J w) = P (normalProjection N x w) := by
  have hx := Geo06.TangentDerivations.tangent_dimension T x.val
  have hy := Geo06.TangentDerivations.tangent_dimension T y.val
  let V := TangentSpace T x.val
  let W := TangentSpace T y.val
  let : AddCommGroup V := inferInstance
  let : Module ℝ V := inferInstance
  let : AddCommGroup W := inferInstance
  let : Module ℝ W := inferInstance
  let : FiniteDimensional ℝ V := hx.1
  let : FiniteDimensional ℝ W := hy.1
  let K : Submodule ℝ V := (N.differential x).range
  let L : Submodule ℝ W := (N.differential y).range
  have hk : Module.finrank ℝ K = n := (LinearMap.finrank_range_of_inj (N.injective x)).trans
    (Geo06.TangentDerivations.tangent_dimension S x).2
  have hl : Module.finrank ℝ L = n := (LinearMap.finrank_range_of_inj (N.injective y)).trans
    (Geo06.TangentDerivations.tangent_dimension S y).2
  have hV : Module.finrank ℝ V = m := hx.2
  have hW : Module.finrank ℝ W = m := hy.2
  obtain ⟨P,hP⟩ := quotient_equiv (V := V) (W := W) K L J hm hs (by rw [hk,hl,hV,hW])
  exact ⟨P,fun w => (hP w).symm⟩

private theorem totalSmooth (r : s → s) (hr : IsSmoothMap S S r)
    (f : s → Y → Y) (hf : ∀ x : s, f x x.val = (r x).val)
    (loc : ∀ x : s, ∃ G, IsSmoothMap T T G ∧ ∀ᶠ y in 𝓝 x, G =ᶠ[𝓝 y.val] f y)
    (J : ∀ x : s, TangentSpace T x.val →ₗ[ℝ] TangentSpace T (r x).val)
    (hj : ∀ x, Acts T x.val (r x).val (f x) (J x))
    (P : ∀ x, NormalFiber N x ≃ₗ[ℝ] NormalFiber N (r x))
    (hp : ∀ x w, normalProjection N (r x) (J x w) = P x (normalProjection N x w)) :
    letI := normalTopology N
    IsSmoothMap (normalBundle N).totalManifold (normalBundle N).totalManifold
      (fun z : NormalTotal N => ⟨r z.proj,P z.proj z.snd⟩) := by
  let := N.ambientRealization.space.topology
  let := N.pullback.space.topology
  let := N.quotient.topology
  let E := fun p : s => TangentSpace T p.val
  let X := N.pullback.space.bundle.totalManifold
  have hBase : IsSmoothMap X S (fun z => r z.proj) := fun z =>
    manifoldContDiffAt_comp S.smoothStructure.property.1.1
      (N.pullback.space.bundle.projection_smooth z) (hr _)
  have hAmb : IsSmoothMap X N.ambientRealization.space.bundle.totalManifold
      (fun z : Bundle.TotalSpace (Euclidean m) E =>
        (⟨(r z.proj).val,J z.proj z.snd⟩ : Bundle.TotalSpace (Euclidean m) (TangentSpace T))) := by
    intro z
    obtain ⟨G,hg,he⟩ := loc z.proj
    have ht := tangent_realization_map_smooth N.ambientRealization N.ambientRealization G hg
    apply SmoothManifolds.manifoldContDiffAt_congr
      (manifoldContDiffAt_comp N.ambientRealization.space.bundle.totalManifold.smoothStructure.property.1.1
        (N.pullback.canonical_smooth z) (ht _))
    filter_upwards [(N.pullback.space.bundle.projection_smooth z).1.eventually he] with w hw
    exact (acts_total (hj w.proj) hg (hw.self_of_nhds.trans (hf w.proj)) hw w.snd).symm
  have hPB := smooth_pullback_lift X N.pullback (g := fun z => r z.proj)
    (fun z => J z.proj z.snd) hBase hAmb
  obtain ⟨j,hj'⟩ := normal_right_inverse N
  intro z
  apply SmoothManifolds.manifoldContDiffAt_congr (manifoldContDiffAt_comp X.smoothStructure.property.1.1
    (manifoldContDiffAt_comp X.smoothStructure.property.1.1 (j.smooth z) (hPB _))
    (N.quotient.projection_smooth _))
  apply Eventually.of_forall
  intro w
  change (⟨r w.proj,normalProjection N _ (J w.proj (j.linearMap w.proj w.snd))⟩ : NormalTotal N) =
    ⟨r w.proj,P w.proj w.snd⟩
  rw [hp,show normalProjection N w.proj (j.linearMap w.proj w.snd) = _ from hj' w.proj w.snd]

private theorem branchLocal [CompactSpace s]
    (h : Subtype.val ⁻¹' intrinsicBoundary T = intrinsicBoundary S)
    (hm : ∀ p t, (collarMap D (p,t)).val = collarMap B (boundaryInclusion h p,t))
    (α : CollarTime → CollarTime) (ha : ∀ t, 2/3 ≤ t.val → α t = t)
    (F : Y → Y) (hs : ∀ y ∈ B.neighborhood,
      ManifoldSmoothAt T.smoothStructure.val T.smoothStructure.val F y)
    (hf : ∀ z u, F (collarMap B (z,u)) = collarMap B (z,α u))
    (x : s) : ∃ G, IsSmoothMap T T G ∧
      ∀ᶠ y in 𝓝 x, G =ᶠ[𝓝 y.val] (if y ∈ D.neighborhood then F else id) := by
  by_cases hx : x ∈ D.neighborhood
  · have hb : x.val ∈ B.neighborhood := by
      obtain ⟨⟨p,t⟩,he⟩ := D.toHomeomorph.surjective ⟨x,hx⟩
      rw [← show collarMap D (p,t) = x from congrArg Subtype.val he,hm]
      exact (B.toHomeomorph _).property
    obtain ⟨G,hg,eq⟩ := localRep T B.isOpen_neighborhood hb F hs
    refine ⟨G,hg,?_⟩
    filter_upwards [D.isOpen_neighborhood.mem_nhds hx,
      continuous_subtype_val.continuousAt.eventually eq.eventually_nhds] with y hy he
    rw [ite_eq_left hy]; exact he
  let := S.topologicalManifold.hausdorff
  let : CompactSpace (intrinsicBoundary S) := isCompact_iff_compactSpace.mp
    (Geo06.IntrinsicBoundary.isClosed_intrinsicBoundary S).isCompact
  let K := intrinsicBoundary S × Icc (0:ℝ) (2/3)
  let g : K → CollarSource S :=
    fun w => (w.1,⟨w.2.val,w.2.property.1,lt_of_le_of_lt w.2.property.2 (by norm_num)⟩)
  have hg : Continuous g := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have hout : x ∉ range (collarMap D ∘ g) := by
    rintro ⟨w,rfl⟩
    exact hx (D.toHomeomorph _).property
  have ho := (isCompact_range ((collarMap_openEmbedding D).continuous.comp hg)).isClosed.isOpen_compl
  refine ⟨id,SmoothManifolds.manifoldContDiff_id ⊤ _ T.smoothStructure.property.1,?_⟩
  filter_upwards [ho.mem_nhds hout] with y hy
  split
  next hY =>
    obtain ⟨⟨p,t⟩,he⟩ := D.toHomeomorph.surjective ⟨y,hY⟩
    have eq : collarMap D (p,t) = y := congrArg Subtype.val he
    have ht : 2/3 < t.val := lt_of_not_ge fun hle =>
      hy ⟨(p,⟨t.val,t.property.1,hle⟩),eq⟩
    rw [← eq,hm,← (collarMap_openEmbedding B).map_nhds_eq]
    apply eventually_map.mpr
    have hc : Continuous (fun w : CollarSource T => w.2.val) :=
      continuous_subtype_val.comp continuous_snd
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ht)] with w hw
    exact ((hf w.1 w.2).trans (by rw [ha w.2 (le_of_lt hw)]; rfl)).symm
  next => exact EventuallyEq.rfl

private theorem idSpan {x y : s} (he : y = x)
    (J : TangentSpace T x.val →ₗ[ℝ] TangentSpace T y.val)
    (hj : Acts T x.val y.val id J) :
    (N.differential y).range ⊔ J.range = ⊤ := by
  subst y
  have hi : Acts T x.val x.val id LinearMap.id := by
    intro v h k g hh hk
    have : h = k := Subtype.ext (hh.symm.trans hk)
    rw [this]; rfl
  rw [acts_unique hj hi (SmoothManifolds.manifoldContDiff_id ⊤ _ T.smoothStructure.property.1)
    rfl EventuallyEq.rfl,LinearMap.range_id, sup_eq_right.mpr le_top]

theorem existsTransport : existsTransportType := by
  intro n m a b Y _ s _ S T D B h hi hm _ _ α _ ha r hr hout hin F hs hf N
  let := normalTopology N
  let f : s → Y → Y := fun x => if x ∈ D.neighborhood then F else id
  have hval (x : s) : f x x.val = (r x).val := by
    unfold f
    split
    next hx =>
      obtain ⟨⟨p,t⟩,he⟩ := D.toHomeomorph.surjective ⟨x,hx⟩
      rw [← show (D.toHomeomorph (p,t)).val = x from congrArg Subtype.val he,
        hin,hm,hm,hf]
    next hx => rw [hout x hx]; rfl
  have loc : ∀ x : s, ∃ G, IsSmoothMap T T G ∧ ∀ᶠ y in 𝓝 x, G =ᶠ[𝓝 y.val] f y :=
    branchLocal D B h hm α ha F hs hf
  have ex (x : s) : ∃ J, Acts T x.val (r x).val (f x) J := by
    obtain ⟨G,hg,he⟩ := loc x
    have e := he.self_of_nhds
    exact chooseJ T _ G hg (e.self_of_nhds.trans (hval x)) e
  choose J hj using ex
  have hmap (x : s) : (N.differential x).range ≤
      (N.differential (r x)).range.comap (J x) := by
    obtain ⟨G,hg,he⟩ := loc x
    refine mapRange N hi.1 r hr x _ G hg he.self_of_nhds ?_ _ (hj x)
    filter_upwards [he] with y hy
    exact hy.self_of_nhds.trans (hval y)
  have hspan (x : s) : (N.differential (r x)).range ⊔ (J x).range = ⊤ := by
    have hJ := hj x
    unfold f at hJ
    split at hJ
    next hx =>
      obtain ⟨⟨p,t⟩,he⟩ := D.toHomeomorph.surjective ⟨x,hx⟩
      have eq : (D.toHomeomorph (p,t)).val = x := congrArg Subtype.val he
      exact spanCollar D B N hi.1 p (boundaryInclusion h p) (hm p) α F hf t x (r x)
        ((congrArg Subtype.val eq.symm).trans (hm p t)) ((congrArg r eq.symm).trans (hin p t))
        (J x) hJ
    next hx => exact idSpan N (hout x hx) _ hJ
  choose P hp using fun x => descend N (J x) (hmap x) (hspan x)
  exact ⟨P,fun x => ⟨hval x,J x,hj x,hp x⟩,totalSmooth N r hr f hval loc J hj P hp⟩

end IndexGeometry.GEO12.Support.CollarTransport
