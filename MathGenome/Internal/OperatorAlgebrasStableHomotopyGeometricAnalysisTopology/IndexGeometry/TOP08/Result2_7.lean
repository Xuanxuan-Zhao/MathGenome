import Mathlib.Geometry.Manifold.LocalDiffeomorph
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Examples.SpheresAndTori
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativePosition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MultiJet
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations
import Mathlib.Analysis.Normed.Module.Connected
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_7

noncomputable section
namespace IndexGeometry.TOP08.Surgery.Reduction
open IndexGeometry.TOP08.Geometry Effects Surgery.Rounding P202Specs.Topology
open Set Function
set_option maxHeartbeats 1000000

section Algebra
variable {X Y Z : Type} [Group X] [Group Y] [Group Z]

lemma kernel_cons (f : X →* Y) (g : Y →* Z) (b : X) (bs : List X)
    (hs : Surjective f) (hf : f.ker = Subgroup.normalClosure {b})
    (hg : g.ker = Subgroup.normalClosure {a | a ∈ bs.map f}) :
    (g.comp f).ker = Subgroup.normalClosure {a | a ∈ b :: bs} := by
  have eq : {a | a ∈ bs.map f} = f '' {a | a ∈ bs} := by
    ext a
    simp [List.mem_map]
  have eq' : {a | a ∈ b :: bs} = {a | a ∈ bs} ∪ {b} := by
    ext a
    simp
  rw [← MonoidHom.comap_ker, hg, eq, ← Subgroup.map_normalClosure _ _ hs,
    Subgroup.comap_map_eq, hf, eq', Subgroup.normalClosure_union]

lemma present (f : X →* Y) (s : Set X) (hs : Surjective f)
    (hf : f.ker = Subgroup.normalClosure s) :
    ∃ e : X ⧸ Subgroup.normalClosure s ≃* Y,
      e.toMonoidHom.comp (QuotientGroup.mk' _) = f := by
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hf.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hs), rfl⟩

lemma cyclic_closure (f : X →* Y) (e : X ≃* Multiplicative ℤ) :
    Subgroup.normalClosure {f (e.symm (Multiplicative.ofAdd 1))} =
    Subgroup.normalClosure (Set.range f) := by
  refine le_antisymm (Subgroup.normalClosure_mono ?_) ?_
  · exact singleton_subset_iff.mpr ⟨_,rfl⟩
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨x,rfl⟩
  have hx : x = (e.symm (Multiplicative.ofAdd 1)) ^ (e x).toAdd := by
    apply e.injective
    rw [map_zpow, MulEquiv.apply_symm_apply]
    rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one]
    rfl
  rw [hx, map_zpow]
  exact Subgroup.zpow_mem _ (Subgroup.subset_normalClosure (mem_singleton _)) _

lemma from_presentation (f : X →* Y) (s : Set X) (e : X ⧸ Subgroup.normalClosure s ≃* Y)
    (h : ∀ a, e (QuotientGroup.mk a) = f a) :
    Surjective f ∧ f.ker = Subgroup.normalClosure s := by
  have eq : f = e.toMonoidHom.comp (QuotientGroup.mk' _) :=
    MonoidHom.ext fun a => (h a).symm
  rw [eq, MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  exact ⟨e.surjective.comp (QuotientGroup.mk'_surjective _),rfl⟩

end Algebra

open JointTopology.HandleData
variable {M : Geometry.Space} {q : ℕ}

/-- Any clopen piece avoiding the new face would already have been
a clopen piece of M, since its complement includes the entire foot. -/
lemma no_piece [ConnectedSpace M] (A : Datum M 1 q) (hc : IsClosed (exterior A))
    (s : Set (Outgoing A)) (hs : IsClopen s)
    (he : insertFace A ⁻¹' s = ∅) : s = ∅ := by
  have ck : Continuous (keep A) := continuous_quot_mk.comp continuous_inl
  let T := keep A ⁻¹' s
  let U : Set M := Subtype.val '' T
  have ht : IsClopen T := hs.preimage ck
  have avoid (z : ↥(exterior A)) (hz : z ∈ T) : z.val ∉ range A.a := by
    rintro ⟨⟨x,y⟩,hy⟩
    have e : ‖y.val‖ = 1 := le_antisymm y.property (le_of_not_gt fun h =>
      z.property ⟨(x,y),h,hy⟩)
    let v : S q := ⟨y.val, mem_sphere_zero_iff_norm.mpr e⟩
    have eq : lip A (x,v) = z := Subtype.ext hy
    have eq' : keep A z = insertFace A (edge x,v) := by
      rw [← eq]
      exact Quot.sound ⟨(x,v),rfl,rfl⟩
    have hh : (edge x,v) ∈ insertFace A ⁻¹' s := by
      change insertFace A _ ∈ s
      rw [← eq']
      exact hz
    rw [he] at hh
    exact hh
  have eu : Uᶜ = Subtype.val '' Tᶜ ∪ range A.a := by
    ext x
    constructor
    · intro h
      by_cases hx : x ∈ exterior A
      · exact Or.inl ⟨⟨x,hx⟩,fun ht => h ⟨_,ht,rfl⟩,rfl⟩
      · have hx' := not_not.mp (show ¬ ¬ x ∈ A.a '' {z | ‖z.2.val‖ < 1} from hx)
        obtain ⟨z,_,rfl⟩ := hx'
        exact Or.inr ⟨z,rfl⟩
    · rintro (⟨z,hz,rfl⟩|h) ⟨w,hw,eq⟩
      · exact hz ((Subtype.ext eq : w = z) ▸ hw)
      · exact avoid w hw (eq.symm ▸ h)
  have hu : IsClopen U := by
    refine ⟨hc.isClosedMap_subtype_val _ ht.1,isClosed_compl_iff.mp ?_⟩
    rw [eu]
    have : CompactSpace (D q) := isCompact_iff_compactSpace.mp (by
      simpa only [Metric.closedBall,dist_zero_right] using! isCompact_closedBall (0 : V (q+1)) 1)
    exact (hc.isClosedMap_subtype_val _ ht.compl.1).union
      (isCompact_range A.embedding.continuous).isClosed
  rcases isClopen_iff.mp hu with h|h
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro a
    refine Quot.inductionOn a ?_
    rintro (z|z) hz
    · have hm : z.val ∈ U := ⟨z,hz,rfl⟩
      rw [h] at hm
      exact hm
    · have hm : z ∈ insertFace A ⁻¹' s := hz
      rw [he] at hm
      exact hm
  · obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : V (1+1)))).mpr zero_le_one
    have hm : core A ⟨x,hx⟩ ∈ U := h.symm ▸ mem_univ _
    obtain ⟨w,hw,eq⟩ := hm
    exact (avoid w hw ⟨_,eq.symm⟩).elim

lemma connected [ConnectedSpace M] (A : Datum M 1 q) (hc : IsClosed (exterior A))
    (hq : 2 ≤ q) : ConnectedSpace (Outgoing A) := by
  have : PreconnectedSpace (S q) := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp [V, show 0 < q by omega])) _ _)
  have : PreconnectedSpace (D 1) := by
    apply isPreconnected_iff_preconnectedSpace.mp
    change IsPreconnected {y : V (1+1) | ‖y‖ ≤ 1}
    simpa only [Metric.closedBall,dist_zero_right] using
      (convex_closedBall (0 : V (1+1)) 1).isPreconnected
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : V (q+1)))).mpr zero_le_one
  refine connectedSpace_iff_clopen.mpr ⟨⟨insertFace A (center 1,⟨x,hx⟩)⟩, fun s hs => ?_⟩
  have ci : Continuous (insertFace A) := continuous_quot_mk.comp continuous_inr
  rcases isClopen_iff.mp (hs.preimage ci) with h|h
  · exact Or.inl (no_piece A hc s hs h)
  · right
    apply compl_empty_iff.mp
    apply no_piece A hc _ hs.compl
    rw [preimage_compl,h,compl_univ]

lemma start_ker [ConnectedSpace M] (twoCells : twoType)
    (A : Datum M 1 q) {x : M} {b : Pi1 M x} (r : Represents A b) :
    Surjective (piMap (start A) x) ∧
      (piMap (start A) x).ker = Subgroup.normalClosure {b} := by
  obtain ⟨z,d,η,rfl⟩ := r
  obtain ⟨ε,h⟩ := twoCells A z
  obtain ⟨e,he⟩ := h x d
  let f := P202.Cellular.DiskAttachment.attachingHom (attach A) z d
  rw [cyclic_closure f η, ← cyclic_closure f ε]
  exact from_presentation _ _ e he

lemma trace_path [PathConnectedSpace M] (A : Datum M 1 q) (x : M) :
    ∃ y, Nonempty (Path (incoming A x) (outgoingMap A y)) := by
  obtain ⟨v,hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : V (q+1)))).mpr zero_le_one
  obtain ⟨u,hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : V (1+1)))).mpr zero_le_one
  let a := lip A (⟨u,hu⟩,⟨v,hv⟩)
  have hc : Continuous (cylinder A) := continuous_quot_mk.comp continuous_inl
  let p := PathConnectedSpace.somePath x a.val
  exact ⟨keep A a, ⟨(show Path (x,(0 : unitInterval)) (a.val,1) from
    ⟨⟨fun t => (p t,t),p.continuous.prodMk continuous_id⟩,Prod.ext p.source rfl,
      Prod.ext p.target rfl⟩).map hc⟩⟩

def FramedRepresentatives : Prop :=
  ∀ (M : Geometry.Space) [ConnectedSpace M], ClosedSpace M → 5 ≤ M.dim →
    GEO12.Orientation M → ∀ (x : M) (b : Pi1 M x), ∃ (q : ℕ) (A : Datum M 1 q), Represents A b

open P202.Topology

section Gluing
open scoped ContinuousMap unitInterval
namespace Span
variable {M B N Z : Type} [TopologicalSpace M] [TopologicalSpace B] [TopologicalSpace N]
  [TopologicalSpace Z] (L : Span M B) (R : Span B N)
local notation "W" => Quot (Seam L R)
local notation "Raw" => L.W ⊕ R.W ⊕ B × I

def tube : C(B × I,W) :=
  ⟨fun p => Quot.mk _ (.inr (.inr p)),continuous_quot_mk.comp (continuous_inr.comp continuous_inr)⟩

lemma tube_zero (b : B) : tube L R (b,0) = left L R (L.last b) :=
  (Quot.sound (Seam.left b)).symm
lemma tube_one (b : B) : tube L R (b,1) = right L R (R.first b) :=
  (Quot.sound (Seam.right b)).symm

def ht : C(W,I) :=
  ⟨Quot.lift (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) Prod.snd))
    (by intro a b h; cases h <;> rfl),
    isQuotientMap_quot_mk.continuous_iff.mpr
      (continuous_const.sumElim (continuous_const.sumElim continuous_snd))⟩

def pieces (s : Set I) := ht L R ⁻¹' s

lemma descend {s : Set I} (hs : IsOpen s) (f : C(L.W,Z)) (g : C(R.W,Z))
    (k : C(B × I,Z))
    (h₀ : 0 ∈ s → ∀ b, f (L.last b) = k (b,0))
    (h₁ : 1 ∈ s → ∀ b, g (R.first b) = k (b,1)) :
    ∃ r : C(↥(pieces L R s), Z),
      (∀ x h, r ⟨left L R x,h⟩ = f x) ∧
      (∀ y h, r ⟨right L R y,h⟩ = g y) ∧
      ∀ p h, r ⟨tube L R p,h⟩ = k p := by
  classical
  let F : C(Raw,Z) := ⟨Sum.elim f (Sum.elim g k),
    f.continuous.sumElim (g.continuous.sumElim k.continuous)⟩
  let Q := Quot.mk (Seam L R)
  let a : W → Option Z := Quot.lift (fun z => if ht L R (Q z) ∈ s then some (F z) else none)
    (by
      intro u v h
      rw [show Q u = Q v from Quot.sound h]
      split
      · rename_i hv
        cases h with
        | left b => exact congrArg some (h₀ hv b)
        | right b => exact congrArg some (h₁ hv b)
      · rfl)
  have ha (z : W) (hz : z ∈ pieces L R s) : ∃ t, a z = some t := by
    induction z using Quot.inductionOn with
    | _ u => exact ⟨F u,ite_eq_left hz⟩
  let r (z : ↥(pieces L R s)) := (ha z.val z.property).choose
  have eq (u : Raw) (h : Q u ∈ pieces L R s) : r ⟨Q u,h⟩ = F u :=
    Option.some.inj ((ha _ h).choose_spec.symm.trans (ite_eq_left h))
  refine ⟨⟨r,?_⟩,fun x h => eq (.inl x) h,fun y h => eq (.inr (.inl y)) h,
    fun p h => eq (.inr (.inr p)) h⟩
  apply ((isQuotientMap_quot_mk (r := Seam L R)).restrictPreimage_isOpen
    (hs.preimage (ht L R).continuous)).continuous_iff.mpr
  exact (F.continuous.comp continuous_subtype_val).congr (fun u => (eq u.val u.property).symm)

def slide (c t u : I) := max (min t u) (min c (max t (σ u)))

@[simp] lemma slide_start (c t : I) : slide c t 0 = c := by simp [slide, show c ≤ (1 : I) from c.property.2]
@[simp] lemma slide_end (c t : I) : slide c t 1 = t := by rw [slide,min_eq_left (show t ≤ (1 : I) from t.property.2),unitInterval.symm_one,max_eq_left (show (0 : I) ≤ t from t.property.1),max_eq_left (min_le_right _ _)]
@[simp] lemma slide_fixed (c u : I) : slide c c u = c := by simp [slide]

lemma slide_mem {s : Set I} (hs : Set.OrdConnected s) {c t : I}
    (hc : c ∈ s) (ht' : t ∈ s) (u : I) : slide c t u ∈ s := by
  have hmin : min c t ∈ s := by rcases min_choice c t with h|h <;> rw [h] <;> assumption
  have hmax : max c t ∈ s := by rcases max_choice c t with h|h <;> rw [h] <;> assumption
  apply hs.out hmin hmax
  exact ⟨le_max_of_le_right (min_le_min_left _ (le_max_left _ _)),
    max_le (le_trans (min_le_left _ _) (le_max_right _ _))
      (le_trans (min_le_left _ _) (le_max_left _ _))⟩

lemma retractPiece {s : Set I} (hs : IsOpen s) (ho : OrdConnected s) (c : I) (hc : c ∈ s)
    (f : C(L.W,Z)) (g : C(R.W,Z)) (k : C(B,Z))
    (j : C(Z,↥(pieces L R s)))
    (h₀ : 0 ∈ s → c = 0 ∧ (∀ b, f (L.last b) = k b) ∧ ∀ x, (j (f x)).val = left L R x)
    (h₁ : 1 ∈ s → c = 1 ∧ (∀ b, g (R.first b) = k b) ∧ ∀ y, (j (g y)).val = right L R y)
    (hj : ∀ b, (j (k b)).val = tube L R (b,c))
    (section_eq : ∀ r : C(↥(pieces L R s),Z),
      (∀ x h, r ⟨left L R x,h⟩ = f x) →
      (∀ y h, r ⟨right L R y,h⟩ = g y) →
      (∀ p h, r ⟨tube L R p,h⟩ = k p.1) → ∀ z, r (j z) = z) :
    ∃ e : ↥(pieces L R s) ≃ₕ Z, e.invFun = j ∧
      ∀ b t h, e ⟨tube L R (b,t),h⟩ = k b := by
  obtain ⟨r,rx,ry,rt⟩ := descend L R hs f g (k.comp ContinuousMap.fst)
    (fun h => (h₀ h).2.1) (fun h => (h₁ h).2.1)
  let H : C((B × I) × I,W) :=
    ⟨fun p => tube L R (p.1.1,slide c p.1.2 p.2),by unfold slide; fun_prop⟩
  let F : C(L.W,C(I,W)) := ((left L R).comp ContinuousMap.fst).curry
  let G : C(R.W,C(I,W)) := ((right L R).comp ContinuousMap.fst).curry
  obtain ⟨a,ax,ay,at'⟩ := descend L R hs F G H.curry (by
    intro h b
    ext u
    change left L R _ = tube L R (b,slide c 0 u)
    rw [(h₀ h).1,slide_fixed,tube_zero]; rfl) (by
    intro h b
    ext u
    change right L R _ = tube L R (b,slide c 1 u)
    rw [(h₁ h).1,slide_fixed,tube_one]; rfl)
  have facts (z : ↥(pieces L R s)) :
      (∀ u, a z u ∈ pieces L R s) ∧ a z 0 = (j (r z)).val ∧ a z 1 = z.val := by
    rcases z with ⟨z,hz⟩
    induction z using Quot.inductionOn with
    | _ v =>
      rcases v with x|y|p
      · erw [ax x hz,rx x hz]
        exact ⟨fun _ => hz,((h₀ hz).2.2 x).symm,rfl⟩
      · erw [ay y hz,ry y hz]
        exact ⟨fun _ => hz,((h₁ hz).2.2 y).symm,rfl⟩
      · erw [at' p hz,rt p hz]
        refine ⟨fun u => slide_mem ho hc (t := p.2) hz u,?_,?_⟩
        · change tube L R (p.1,slide c p.2 0) = (j (k p.1)).val
          rw [slide_start,hj]
        · change tube L R (p.1,slide c p.2 1) = tube L R p
          rw [slide_end]
  have eq : r.comp j = ContinuousMap.id Z :=
    ContinuousMap.ext (section_eq r rx ry rt)
  refine ⟨⟨r,j,⟨?_⟩,by rw [eq]⟩,rfl,fun b t h => rt (b,t) h⟩
  · exact { toFun := fun p => ⟨a p.2 p.1,(facts p.2).1 _⟩
            continuous_toFun := (continuous_eval.comp
              ((a.continuous.comp continuous_snd).prodMk continuous_fst)).subtype_mk _
            map_zero_left := fun z => Subtype.ext (facts z).2.1
            map_one_left := fun z => Subtype.ext (facts z).2.2 }

lemma pc {X : Type} [TopologicalSpace X] [PathConnectedSpace Z] (e : X ≃ₕ Z) :
    PathConnectedSpace X := by
  obtain ⟨H⟩ := e.left_inv
  exact ⟨⟨e.invFun (Classical.arbitrary Z)⟩, fun x y =>
    (Joined.symm ⟨H.evalAt x⟩).trans
      (((PathConnectedSpace.joined (e x) (e y)).map e.invFun.continuous).trans ⟨H.evalAt y⟩)⟩

lemma pi_comp (f : C(M,B)) (g : C(B,N)) (x : M) :
    piMap (g.comp f) x = (piMap g (f x)).comp (piMap f x) :=
  induced_comp (⟨f,rfl⟩ : PointedMap M B x (f x)) (⟨g,rfl⟩ : PointedMap B N (f x) (g (f x)))

lemma move [PathConnectedSpace M] (f : C(M,B)) (x y : M) (h : Bijective (piMap f x)) :
    Bijective (piMap f y) := by
  let d := PathConnectedSpace.somePath x y
  have eq : piMap f y = (changeBasepoint (d.map f.continuous)).symm ∘ piMap f x ∘
      changeBasepoint d := by
    funext a
    exact (MulEquiv.eq_symm_apply _).mpr (inducedChangeBasepoint f d a).symm
  exact eq.symm ▸ (changeBasepoint (d.map f.continuous)).symm.bijective.comp
    (h.comp (changeBasepoint d).bijective)

open VanKampen
lemma vk {U V : Set Z} (hu : IsOpen U) (hv : IsOpen V) (cov : U ∪ V = univ)
    [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace ↥(U ∩ V)]
    (x : Z) (hx : x ∈ U ∩ V) (h : Bijective (leftMap U V x hx)) :
    Bijective (ambientMap V x hx.2).induced := by
  obtain ⟨comm,up⟩ := vanKampen Z U V hu hv cov
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance) x hx
  let a := (ambientMap U x hx.1).induced
  let b := (ambientMap V x hx.2).induced
  let f := (rightMap U V x hx).comp (MulEquiv.ofBijective _ h).symm.toMonoidHom
  obtain ⟨r,⟨ra,rb⟩,_⟩ := up _ f (MonoidHom.id _) (by
    ext z
    exact congrArg (rightMap U V x hx) ((MulEquiv.ofBijective _ h).symm_apply_apply z))
  obtain ⟨k,_,uniq⟩ := up _ a b comm
  have br : b.comp r = MonoidHom.id _ := by
    refine (uniq _ ⟨?_,?_⟩).trans (uniq _ ⟨rfl,rfl⟩).symm
    · rw [MonoidHom.comp_assoc,ra]
      ext z
      obtain ⟨w,rfl⟩ := h.surjective z
      exact (congrArg b (congrArg (rightMap U V x hx)
        ((MulEquiv.ofBijective _ h).symm_apply_apply w))).trans (DFunLike.congr_fun comm w).symm
    · rw [MonoidHom.comp_assoc,rb]; rfl
  exact bijective_iff_has_inverse.mpr ⟨r,fun t => DFunLike.congr_fun rb t,
    fun t => DFunLike.congr_fun br t⟩

lemma bi_equiv (e : M ≃ₕ B) (x : M) : Bijective (piMap e.toFun x) :=
  homotopyEquiv_induced_bijective e x _ rfl

lemma cancel (f : C(M,B)) (g : C(B,N)) (x : M)
    (hg : Bijective (piMap g (f x))) (h : Bijective (piMap (g.comp f) x)) :
    Bijective (piMap f x) := by
  rw [pi_comp] at h
  exact ⟨fun _ _ he => h.injective (congrArg (piMap g (f x)) he),fun y => by
    obtain ⟨a,ha⟩ := h.surjective (piMap g (f x) y)
    exact ⟨a,hg.injective ha⟩⟩

lemma glue_iso [PathConnectedSpace L.W] [PathConnectedSpace R.W] [PathConnectedSpace B]
    (b : B) (hb : Bijective (piMap L.last b)) :
    PathConnectedSpace W ∧ ∀ y, Bijective (piMap (right L R) y) := by
  let U := pieces L R (Iio 1)
  let V := pieces L R (Ioi 0)
  let c : I := ⟨1/2, by constructor <;> norm_num⟩
  have hc : c < 1 := by change (1:ℝ)/2 < 1; norm_num
  have hc' : 0 < c := by change (0:ℝ) < 1/2; norm_num
  have h01 : (0:I) < 1 := by change (0:ℝ) < 1; exact zero_lt_one
  let i : C(L.W,U) := ⟨fun x => ⟨left L R x,h01⟩,(left L R).continuous.subtype_mk _⟩
  let j : C(R.W,V) := ⟨fun x => ⟨right L R x,h01⟩,(right L R).continuous.subtype_mk _⟩
  let m : C(B,↥(U ∩ V)) := ⟨fun z => ⟨tube L R (z,c),hc,hc'⟩,
    ((tube L R).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  obtain ⟨e,_,et⟩ := retractPiece L R (s := Iio 1) isOpen_Iio ordConnected_Iio 0 h01
    (.id _) (.const _ (L.last b)) L.last i (fun _ => ⟨rfl,fun _ => rfl,fun _ => rfl⟩)
    (fun h => (lt_irrefl (1:I) h).elim) (fun z => (tube_zero L R z).symm)
    (fun _ a _ _ x => a x h01)
  obtain ⟨d,dj,_⟩ := retractPiece L R (s := Ioi 0) isOpen_Ioi ordConnected_Ioi 1 h01
    (.const _ (R.first b)) (.id _) R.first j (fun h => (lt_irrefl (0:I) h).elim)
    (fun _ => ⟨rfl,fun _ => rfl,fun _ => rfl⟩) (fun z => (tube_one L R z).symm)
    (fun _ _ a _ y => a y h01)
  obtain ⟨a,am,_⟩ := retractPiece L R (s := Iio 1 ∩ Ioi 0) (isOpen_Iio.inter isOpen_Ioi)
    (by infer_instance) c ⟨hc,hc'⟩ (.const _ b) (.const _ b) (.id _) m
    (fun h => (lt_irrefl (0:I) h.2).elim) (fun h => (lt_irrefl (1:I) h.1).elim)
    (fun _ => rfl) (fun _ _ _ t z => t (z,c) ⟨hc,hc'⟩)
  have pu : PathConnectedSpace U := pc e
  have pv : PathConnectedSpace V := pc d
  have pa : PathConnectedSpace ↥(U ∩ V) := pc a
  have cov : U ∪ V = univ := eq_univ_of_forall fun z =>
    (lt_or_ge (ht L R z) 1).imp_right (lt_of_lt_of_le h01)
  have bm : Bijective (piMap m b) := by rw [← am]; exact bi_equiv a.symm b
  let l := (subspaceMap (inter_subset_left (s := U) (t := V)) (m b).val (m b).property).map
  have bl : Bijective (piMap l (m b)) := by
    apply (Bijective.of_comp_iff _ bm).mp
    change Bijective ⇑((piMap l (m b)).comp (piMap m b))
    rw [← pi_comp]
    apply cancel _ e.toFun _ (bi_equiv e _)
    have eq : e.toFun.comp (l.comp m) = L.last := ContinuousMap.ext fun z => et z c hc
    rw [eq]; exact hb
  have bv := vk (U := U) (V := V) (isOpen_Iio.preimage (ht L R).continuous)
    (isOpen_Ioi.preimage (ht L R).continuous) cov (m b).val (m b).property bl
  constructor
  · rw [pathConnectedSpace_iff_univ,← cov]
    exact (isPathConnected_iff_pathConnectedSpace.mpr pu).union
      (isPathConnected_iff_pathConnectedSpace.mpr pv) ⟨_,(m b).property⟩
  intro y
  let v : C(V,W) := ⟨Subtype.val,continuous_subtype_val⟩
  have bj : Bijective (piMap j y) := by rw [← dj]; exact bi_equiv d.symm y
  change Bijective (piMap (v.comp j) y)
  rw [pi_comp]
  exact (move v ⟨_,(m b).property.2⟩ (j y) bv).comp bj

lemma transport {x y z : M} (p : Path x y) (q : Path y z) (b : Pi1 M z) :
    changeBasepoint (p.trans q) b = changeBasepoint p (changeBasepoint q b) := by
  apply pathClass_injective
  simp only [changeBasepoint_pathClass, Path.trans_symm,
    Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.trans_assoc]

lemma transported_map (i : C(M,Z)) (j : C(B,Z)) (k : C(Z,N)) {x : M} {y : B}
    (p : Path (i x) (j y)) (a : Pi1 M x) (b : Pi1 B y)
    (h : changeBasepoint p (piMap j y b) = piMap i x a) :
    changeBasepoint (p.map k.continuous) (piMap (k.comp j) y b) = piMap (k.comp i) x a := by
  rw [pi_comp,pi_comp,MonoidHom.comp_apply,MonoidHom.comp_apply,← h]
  exact (inducedChangeBasepoint k p _).symm

lemma via (l : C(L.W,Z)) (r : C(R.W,Z))
    (H : (l.comp L.last).Homotopy (r.comp R.first))
    {x : M} {y : B} {z : N} {f : Pi1 M x →* Pi1 B y} {g : Pi1 B y →* Pi1 N z}
    (hf : L.Realizes f) (hg : R.Realizes g) :
    ∃ d : Path ((l.comp L.first) x) ((r.comp R.last) z), ∀ a,
      changeBasepoint d (piMap (r.comp R.last) z (g (f a))) =
        piMap (l.comp L.first) x a := by
  obtain ⟨_,p,hp⟩ := hf
  obtain ⟨_,q,hq⟩ := hg
  refine ⟨(p.map l.continuous).trans ((H.evalAt y).trans (q.map r.continuous)),fun a => ?_⟩
  have mid : piMap (l.comp L.last) y (f a) =
      changeBasepoint (H.evalAt y) (piMap (r.comp R.first) y (f a)) :=
    inducedHomotopyBasepoint _ _ H y _ _ rfl rfl (f a)
  rw [transport,transport,transported_map R.first R.last r q (f a) _ (hq _),← mid]
  exact transported_map L.first L.last l p a _ (hp a)

lemma realize_join [PathConnectedSpace L.W] [PathConnectedSpace R.W] [PathConnectedSpace B]
    {x : M} {y : B} {z : N} {f : Pi1 M x →* Pi1 B y} {g : Pi1 B y →* Pi1 N z}
    (hf : L.Realizes f) (hg : R.Realizes g) :
    PathConnectedSpace (L.join R).W ∧ (L.join R).Realizes (g.comp f) := by
  obtain ⟨pcw,iso⟩ := glue_iso L R y hf.1
  let H : ((left L R).comp L.last).Homotopy ((right L R).comp R.first) :=
    { toFun := fun a => tube L R (a.2,a.1)
      continuous_toFun := (tube L R).continuous.comp continuous_swap
      map_zero_left := tube_zero L R
      map_one_left := tube_one L R }
  refine ⟨pcw,?_,via L R (left L R) (right L R) H hf hg⟩
  change Bijective (piMap ((right L R).comp R.last) z)
  rw [pi_comp]
  exact (iso _).comp hg.1

lemma empty_realizes (x : M) : (empty M).Realizes (MonoidHom.id (Pi1 M x)) := by
  let H : (empty M).first.Homotopy (empty M).last :=
    { toFun := fun a => (a.2,a.1)
      continuous_toFun := continuous_swap
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  refine ⟨?_,H.evalAt x,fun a => (inducedHomotopyBasepoint _ _ H x _ _ rfl rfl a).symm⟩
  let e : M ≃ₕ M × I :=
    { toFun := (empty M).last
      invFun := ContinuousMap.fst
      left_inv := .refl _
      right_inv := ⟨{
        toFun := fun p => (p.2.1,slide 1 p.2.2 p.1)
        continuous_toFun := by unfold slide; fun_prop
        map_zero_left := fun p => Prod.ext rfl (slide_start _ _)
        map_one_left := fun p => Prod.ext rfl (slide_end _ _) }⟩ }
  exact bi_equiv e x

lemma reparam (k : C(B,N)) (e : B ≃ₜ Z)
    (x : M) (y : B) (i : C(M,N)) (d : Path (i x) (k y))
    (f : Pi1 M x →* Pi1 B y) (h : Bijective (piMap k y))
    (comm : ∀ a, changeBasepoint d (piMap k y (f a)) = piMap i x a) :
    (show Span M Z from ⟨N,i,k.comp e.symm.toHomotopyEquiv.toFun⟩).Realizes
      ((piMap e.toHomotopyEquiv.toFun y).comp f) := by
  let l := k.comp e.symm.toHomotopyEquiv.toFun
  let a := e.toHomotopyEquiv.toFun
  have eq : l.comp a = k := ContinuousMap.ext (fun b => congrArg k (e.symm_apply_apply b))
  have gen (u : C(B,N)) (hu : u = k) :
      Bijective (piMap u y) ∧ ∃ p : Path (i x) (u y), ∀ t,
        changeBasepoint p (piMap u y (f t)) = piMap i x t := by
    subst u; exact ⟨h,d,comm⟩
  have hh := gen _ eq
  rw [pi_comp] at hh
  obtain ⟨bi,p,hp⟩ := hh
  exact ⟨(Bijective.of_comp_iff _ (bi_equiv e.toHomotopyEquiv y)).mp bi,p,hp⟩

end Span

open JointTopology.HandleData
lemma interval_pc : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).isPathConnected ⟨0,left_mem_Icc.mpr zero_le_one⟩)

lemma trace_pc {M : Geometry.Space} [PathConnectedSpace M] {q} (A : Datum M 1 q) :
    PathConnectedSpace (Trace A) := by
  have : PathConnectedSpace I := interval_pc
  have disk (n : ℕ) : PathConnectedSpace (D n) := by
    apply isPathConnected_iff_pathConnectedSpace.mp
    change IsPathConnected {y : V (n+1) | ‖y‖ ≤ 1}
    simpa only [Metric.closedBall,dist_zero_right] using
      (convex_closedBall (0 : V (n+1)) 1).isPathConnected
        (Metric.nonempty_closedBall.mpr zero_le_one)
  have : PathConnectedSpace (D 1) := disk 1
  have : PathConnectedSpace (D q) := disk q
  have hc : Continuous (cylinder A) := continuous_quot_mk.comp continuous_inl
  have hb : Continuous (block A) := continuous_quot_mk.comp continuous_inr
  have cov : range (cylinder A) ∪ range (block A) = univ := by
    apply eq_univ_of_forall
    intro z
    induction z using Quot.inductionOn with
    | _ v =>
      rcases v with x|y
      · exact Or.inl ⟨x,rfl⟩
      · exact Or.inr ⟨y,rfl⟩
  rw [pathConnectedSpace_iff_univ,← cov]
  obtain ⟨u,hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : V (1+1)))).mpr zero_le_one
  let z : S 1 × D q := (⟨u,hu⟩,center q)
  exact (isPathConnected_range hc).union (isPathConnected_range hb)
    ⟨_,⟨(A.a z,1),rfl⟩,⟨(edge z.1,z.2),(Quot.sound ⟨z,rfl,rfl⟩).symm⟩⟩

end Gluing

lemma assemble (fr : FramedRepresentatives) (twoCells : twoType) (out : outgoingType)
    (rounding : Surgery.Rounding.realization)
    (closedExt : ∀ {M : Geometry.Space} {q} (A : Datum M 1 q), IsClosed (exterior A))
    (paths : ∀ M : Geometry.Space, ConnectedSpace M → PathConnectedSpace M)
    (M : Geometry.Space) [hm : ConnectedSpace M] (cl : ClosedSpace M) (dim : 5 ≤ M.dim)
    (o : GEO12.Orientation M) (x : M) (bs : List (Pi1 M x)) :
    ∃ (N : Geometry.Space) (u : GEO12.Orientation N) (y : N),
      ClosedSpace N ∧ ConnectedSpace N ∧ N.dim = M.dim ∧
      ∃ f : Pi1 M x →* Pi1 N y, Sequence M o x bs N u y f ∧
        (∃ T : Span M N, Traced M o x bs N u y f T ∧ PathConnectedSpace T.W ∧ T.Realizes f) ∧
        Surjective f ∧
        f.ker = Subgroup.normalClosure {b | b ∈ bs} := by
  cases bs with
  | nil =>
    have : PathConnectedSpace M := paths M hm
    have : PathConnectedSpace unitInterval := interval_pc
    refine ⟨M,o,x,cl,hm,rfl,MonoidHom.id _,Sequence.nil,
      ⟨Span.empty M,Traced.nil,show PathConnectedSpace (M × unitInterval) by infer_instance,
        Span.empty_realizes x⟩,surjective_id,?_⟩
    simp
  | cons b bs =>
    obtain ⟨q,A,r⟩ := fr M cl dim o x b
    have hq : 2 ≤ q := by have := A.dim; omega
    obtain ⟨G,P,⟨ends⟩⟩ := (rounding A).1
    obtain ⟨w,n,neg,pos⟩ := ends.oriented o (by intro h; cases h)
    have c : ConnectedSpace (Outgoing A) := connected A (closedExt A) hq
    have cn : ConnectedSpace P.N := P.level.surjective.connectedSpace P.level.continuous
    have cln : ClosedSpace P.N := by
      refine ⟨(ends.compact cl.1).1,?_⟩
      rw [← ends.full]
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨a,rfl⟩
      have h : G.side.incl a ∈ range G.side.incl := mem_range_self _
      rw [G.full,cl.2] at h
      exact h
    have : PathConnectedSpace M := paths M hm
    obtain ⟨y,⟨d⟩⟩ := trace_path A x
    obtain ⟨h,iso⟩ := out A le_rfl c hq
    let j := (MulEquiv.ofBijective _ (iso y)).trans (changeBasepoint d)
    let f := j.symm.toMonoidHom.comp (piMap (start A) x)
    let k := piMap P.level.toHomotopyEquiv.toFun y
    have hk : Bijective k := homotopyEquiv_induced_bijective P.level.toHomotopyEquiv y _ rfl
    obtain ⟨hs,hker⟩ := start_ker twoCells A r
    have sur : Surjective (k.comp f) := hk.surjective.comp (j.symm.surjective.comp hs)
    have ker : (k.comp f).ker = Subgroup.normalClosure {b} := by
      rw [MonoidHom.ker_comp_of_injective _ _ hk.injective]
      exact (MonoidHom.ker_comp_of_injective _ _ j.symm.injective).trans hker
    obtain ⟨N,u,z,cl',cn',dim',g,t,⟨T,tt,pt,rt⟩,hg,kg⟩ :=
      assemble fr twoCells out rounding closedExt paths P.N cln (by rw [P.levelDim]; exact dim) n (P.level y) (bs.map (k.comp f))
    have : PathConnectedSpace P.N := paths P.N cn
    have : PathConnectedSpace (single P h).W := trace_pc A
    have rs : (single P h).Realizes (k.comp f) :=
      Span.reparam ⟨outgoingMap A,h⟩ P.level x y (start A) d f (iso y)
        (fun a => j.apply_symm_apply _)
    obtain ⟨pc,real⟩ := Span.realize_join (single P h) T rs rt
    exact ⟨N,u,z,cl',cn',dim'.trans P.levelDim,_,Sequence.cons A r G P ends w n neg pos
      y d h (iso y) f (fun a => j.apply_symm_apply _) t,
      ⟨_,Traced.cons A r G P ends w n neg pos y d h (iso y) f
        (fun a => j.apply_symm_apply _) tt,pc,real⟩,hg.comp sur,
      kernel_cons _ _ b bs sur ker kg⟩
termination_by bs.length
decreasing_by simp

open JetSpec
open scoped Manifold ContDiff Topology

lemma disjoint_embeddings (smooth : PositionSpec.smoothing)
    (move : JetSpec.perturbation) (embed : JetSpec.embedding)
    {n : ℕ} (P : Fin n → Geometry.Space) [∀ i, CompactSpace (P i)]
    (bd : ∀ i, (P i).model.boundary (P i) = ∅)
    (cl : ClosedSpace M) (dim : ∀ i, 2 * (P i).dim < M.dim)
    (f : ∀ i, C(P i,M)) :
    ∃ g : ∀ i, C(P i,M), (∀ i, (f i).Homotopic (g i) ∧ GEO12.Embedding (P i) M (g i)) ∧
      Injective (fun p : Σ i, P i => g p.1 p.2) := by
  have sm (i : Fin n) : ∃ g : C(P i,M), (f i).Homotopic g ∧ GEO12.Smooth (P i) M g := by
    obtain ⟨H,⟨hc,h0,_,_⟩,hs⟩ := smooth (P i) M (f i) ∅ univ (f i).continuous
      isClosed_empty ⟨∅,isOpen_empty,Subset.rfl,by intro x hx; cases hx⟩
      isOpen_univ (fun _ => trivial)
    exact ⟨⟨_,hs.continuous⟩,⟨⟨⟨H,hc⟩,h0,fun _ => rfl⟩⟩,hs⟩
  choose g hg hsm using sm
  let F : MapsAt P M false := fun i p => g i p.2
  let C₀ : Fixed P false := fun _ => ∅
  have cubeEq : cube false = univ := by
    ext t
    exact iff_of_true ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩ trivial
  have rel : Relative C₀ := by
    intro i
    refine ⟨isClosed_empty,fun t _ x h => ?_⟩
    simp [bd,cubeEq] at h
  have adm : Admissible F := by
    intro i
    refine ⟨((hsm i).comp contMDiff_snd).contMDiffOn,fun t _ => ⟨hsm i,fun x => ?_⟩⟩
    have e := M.model.interior_union_boundary_eq_univ (M := M)
    rw [cl.2,union_empty] at e
    rw [e]
    trivial
  obtain ⟨H,h0,hc,ha,fre⟩ := move n P M false F C₀ adm rel 2 0 (fun i => Fin.elim0 i)
  obtain ⟨a,gen,_⟩ := fre.exists
  have emp : {p : Σ i, P i | (0,p.2) ∈ C₀ p.1} = ∅ := rfl
  obtain ⟨emb,inj⟩ := embed n P M (H a) C₀ (ha a).1 gen dim (by intro i x h; cases h)
    (by rw [emp]; exact injOn_empty _)
  refine ⟨fun i => ⟨_,(emb i).2.continuous⟩,fun i => ⟨(hg i).trans ?_,emb i⟩,inj⟩
  let J : unitInterval × P i → ℝ × Time false × P i :=
    fun p => (p.1.val * a,0,p.2)
  have cj : Continuous J := by unfold J; fun_prop
  have hj : Continuous (fun p : unitInterval × P i => H (p.1.val * a) i (0,p.2)) :=
    (hc i).continuousOn.comp_continuous cj (fun p =>
      ⟨trivial,by rw [cubeEq]; trivial,trivial⟩)
  refine ⟨⟨⟨_,hj⟩,fun x => ?_,fun x => ?_⟩⟩
  · change H ((0 : unitInterval).val * a) i (0,x) = g i x
    simp [h0,F]
  · change H ((1 : unitInterval).val * a) i (0,x) = H a i (0,x)
    simp

open SurfacePolygonProof

def circleMap {x : M} (p : Path x x) : C(S 1,M) :=
  (loopCircle p).comp ⟨euclideanBoundaryCircleHomeomorph,euclideanBoundaryCircleHomeomorph.continuous⟩

lemma represents_of_homotopy {x : M} (p : Path x x) (A : Datum M 1 q)
    (h : (circleMap (M := M) p).Homotopic (attach A)) :
    Represents A (loopClass p) := by
  obtain ⟨η,hη⟩ := boundarySphereLoop_generator
  have aux (f : C(S 1,M)) (H : f.Homotopic (attach A)) :
      Represents A (loopClass (boundarySphereLoop.map f.continuous)) := by
    obtain ⟨F⟩ := H
    refine ⟨boundarySpherePoint 0,F.evalAt _,η,?_⟩
    rw [hη,unbasedHomotopy _ _ f _ F _ _]
    unfold P202.Cellular.DiskAttachment.attachingHom
    rw [MonoidHom.comp_apply,inducedFormula]
    rfl
  have hx : circleMap (M := M) p (boundarySpherePoint 0) = x := by
    change loopCircle p (euclideanBoundaryCircleHomeomorph _) = _
    rw [boundarySpherePoint_circle_zero,loopCircle_one]
  have castRep (y : M) (a : Path y y) (e : y = x)
      (r : Represents A (loopClass a)) : Represents A (loopClass (a.cast e.symm e.symm)) := by
    subst y
    exact r
  have hh := castRep _ _ hx (aux _ h)
  have he : (boundarySphereLoop.map (circleMap (M := M) p).continuous).cast hx.symm hx.symm = p := by
    ext t
    change loopCircle p (euclideanBoundaryCircleHomeomorph (boundarySpherePoint t.val)) = p t
    rw [boundarySpherePoint_circle,loopCircle_cover]
  rw [he] at hh
  exact hh

theorem reduce_of_framed (fr : FramedRepresentatives) : killLoops := by
  intro M hm cl dim o x bs
  obtain ⟨N,u,y,hc,hn,hd,f,t,⟨T,tt,_,rt⟩,s,k⟩ :=
    assemble fr Effects.two Effects.outgoing IndexGeometry.TOP08.Rounding.realization
      (fun A => IndexGeometry.TOP08.Rounding.exterior_closed A)
      (fun M _ => (Covering.manifold M.model M).2.1) M cl dim o x bs
  obtain ⟨e,he⟩ := present _ _ s k
  refine ⟨N,u,y,hc,hn,hd,e,?_⟩
  dsimp only
  rw [he]
  exact ⟨t,T,tt,rt⟩

open SmoothManifolds.SphereTorusData

def circleSpace : Geometry.Space :=
  TOP05.Collars.fromAtlas (IndexGeometry.TOP08.Rounding.euclideanModel 1) (fun _ => rfl)
    (hemisphereAtlas 1) (SmoothManifolds.SphereTorus.sphereManifold 1).2.1

def circleEquiv : S 1 ≃ₜ circleSpace where
  toFun x := (show SmoothManifolds.SphereTorusData.Sphere 1 from ⟨x.val.ofLp,by
    change ∑ i, x.val i ^ 2 = 1
    rw [← EuclideanSpace.real_norm_sq_eq,mem_sphere_zero_iff_norm.mp x.property,one_pow]⟩)
  invFun x := ⟨WithLp.toLp 2 x.val,by
    rw [mem_sphere_zero_iff_norm,EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs,sq_abs,show ∑ i, x.val i ^ 2 = 1 from x.property]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp continuous_subtype_val).subtype_mk _

lemma circleClosed : ClosedSpace circleSpace := by
  refine ⟨circleEquiv.compactSpace,?_⟩
  rw [Atlas.boundary circleSpace]
  exact SmoothManifolds.intrinsicBoundary_euclidean _

def CircleTubes : Prop :=
  ∀ (M : Geometry.Space) [ConnectedSpace M], ClosedSpace M → 5 ≤ M.dim →
    GEO12.Orientation M → ∀ g : C(circleSpace,M), GEO12.Embedding circleSpace M g →
    ∃ (q : ℕ) (A : Datum M 1 q), ∀ z, core A z = g (circleEquiv z)

/-- General position for the entire family, with no distinctness or
nontriviality condition on its labels. Each resulting core admits an
actual disk framing. -/
theorem finite_framed_cores (tubes : CircleTubes) [ConnectedSpace M]
    (cl : ClosedSpace M) (dim : 5 ≤ M.dim) (o : GEO12.Orientation M)
    {n : ℕ} {x : M} (bs : Fin n → Pi1 M x) :
    ∃ (q : Fin n → ℕ) (A : ∀ i, Datum M 1 (q i)),
      (∀ i, Represents (A i) (bs i)) ∧
        Injective (fun z : Fin n × S 1 => core (A z.1) z.2) := by
  choose p hp using fun i => loopClass_surjective (bs i)
  let e : C(S 1,circleSpace) := ⟨circleEquiv,circleEquiv.continuous⟩
  let f := fun i => (circleMap (M := M) (p i)).comp
    (⟨circleEquiv.symm,circleEquiv.symm.continuous⟩ : C(circleSpace,S 1))
  have : CompactSpace circleSpace := circleClosed.1
  obtain ⟨g,hg,inj⟩ := disjoint_embeddings Position.smoothing MultiJet.perturbation
    MultiJet.embedding (n := n) (fun _ => circleSpace) (fun _ => circleClosed.2) cl
    (fun _ => by change 2 * 1 < M.dim; omega) f
  choose q A ha using fun i => tubes M cl dim o (g i) (hg i).2
  refine ⟨q,A,fun i => ?_,?_⟩
  · rw [← hp i]
    apply represents_of_homotopy
    have h := (hg i).1.comp (ContinuousMap.Homotopic.refl e)
    have h₁ : (f i).comp e = circleMap (M := M) (p i) := by
      ext z
      exact congrArg (circleMap (M := M) (p i)) (circleEquiv.symm_apply_apply z)
    have h₂ : (g i).comp e = attach (A i) := ContinuousMap.ext fun z => (ha i z).symm
    rwa [h₁,h₂] at h
  · rintro ⟨i,z⟩ ⟨j,y⟩ h
    have eq := inj (a₁ := ⟨i,circleEquiv z⟩) (a₂ := ⟨j,circleEquiv y⟩)
      (((ha i z).symm.trans h).trans (ha j y))
    exact Prod.ext (congrArg Sigma.fst eq)
      (circleEquiv.injective (congrArg (fun p : Σ _ : Fin n, circleSpace => p.2) eq))

theorem reduce_of_tubes (tubes : CircleTubes) : killLoops := by
  apply reduce_of_framed
  intro M hm cl dim o x b
  obtain ⟨q,A,h,_⟩ := finite_framed_cores tubes cl dim o (x := x) (fun _ : Fin 1 => b)
  exact ⟨q 0,A 0,h 0⟩

/-- Restrict a normalized open tubular parametrization to the closed disk.
At the rim one has to compare the within derivative to the full derivative. -/
lemma datum_of_tube (cl : ClosedSpace M) (dim : M.dim = 1 + (q+1))
    (F : S 1 × V (q+1) → M) (inj : InjOn F (cut 1 q))
    (sm : ∀ z ∈ cut 1 q, ContMDiffAt (model 1 q) M.model ∞ F z)
    (reg : ∀ z ∈ cut 1 q, Bijective (mfderiv (model 1 q) M.model F z)) :
    ∃ A : Datum M 1 q, ∀ z, core A z = F (z,0) := by
  let i : Foot 1 q → S 1 × V (q+1) := fun z => (z.1,z.2.val)
  have ci : Continuous i := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hi (z) : i z ∈ cut 1 q := z.2.property
  let a := F ∘ i
  have ha : EqOn (Surgery.extend (M := M) a) F (cut 1 q) := by
    intro z hz
    simp [Surgery.extend,show ‖z.2‖ ≤ 1 from hz,a,i]
  have hs : ContMDiffOn (model 1 q) M.model ∞ F (cut 1 q) :=
    fun z hz => (sm z hz).contMDiffWithinAt
  have ca : Continuous a := hs.continuousOn.comp_continuous ci hi
  have ia : Injective a := by
    intro u v h
    have e := inj (hi u) (hi v) h
    exact Prod.ext (show (i u).1 = (i v).1 from congrArg Prod.fst e)
      (Subtype.ext (show (i u).2 = (i v).2 from congrArg Prod.snd e))
  have : CompactSpace (D q) := isCompact_iff_compactSpace.mp (by
    simpa only [Metric.closedBall,dist_zero_right] using! isCompact_closedBall (0 : V (q+1)) 1)
  refine ⟨⟨dim,a,?_,(ca.isClosedEmbedding ia).isEmbedding,hs.congr ha,?_⟩,fun _ => rfl⟩
  · have e := M.model.interior_union_boundary_eq_univ (M := M)
    rw [cl.2,union_empty] at e
    rw [e]
    exact subset_univ _
  · intro z hz
    unfold differential
    rw [mfderivWithin_congr_of_mem (fun _ h => ha h) hz,
      mfderivWithin_eq_mfderiv (IndexGeometry.TOP08.Rounding.cut_unique 1 q z hz)
        ((sm z hz).mdifferentiableAt (by simp))]
    exact (tangentSpaceCast M.model (F z) _).bijective.comp (reg z hz)


open Filter

/-- Local injectivity and persistence of full rank, working in the fixed charts
at the central point. No boundaryless instance on the target is required. -/
lemma regular_near_core (F : S 1 × V (q+1) → M) (x : S 1 × V (q+1))
    (sm : ∀ᶠ y in 𝓝 x, ContMDiffAt (model 1 q) M.model ∞ F y)
    (reg : Bijective (mfderiv (model 1 q) M.model F x)) :
    (∃ U ∈ 𝓝 x, InjOn F U) ∧
    ∀ᶠ y in 𝓝 x, Bijective (mfderiv (model 1 q) M.model F y) := by
  let I := model 1 q
  let e := extChartAt I x
  let c := extChartAt M.model (F x)
  let H := writtenInExtChartAt I M.model x F
  have dx := sm.self_of_nhds
  have dom : range I ∈ 𝓝 (e x) :=
    range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint
  have dh : ContDiffAt ℝ ∞ H (e x) := (contMDiffAt_iff.mp dx).2.contDiffAt dom
  have bh : Bijective (fderiv ℝ H (e x)) := by
    rw [mfderiv,ite_eq_left (dx.mdifferentiableAt (by simp)),
      fderivWithin_of_mem_nhds dom] at reg
    exact reg
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ H (e x))
    (LinearMap.ker_eq_bot.mpr bh.1) (LinearMap.range_eq_top.mpr bh.2)
  have hd : HasFDerivAt H L.toContinuousLinearMap (e x) :=
    (dh.differentiableAt (by simp)).hasFDerivAt
  let k := dh.toOpenPartialHomeomorph H hd (by simp)
  have hk : k.source ∈ 𝓝 (e x) :=
    k.open_source.mem_nhds (dh.mem_toOpenPartialHomeomorph_source hd (by simp))
  have te : ContinuousAt e x := continuousAt_extChartAt x
  have eq : H ∘ e =ᶠ[𝓝 x] c ∘ F := by
    filter_upwards [extChartAt_source_mem_nhds (I := I) x] with z hz
    exact congrArg (c ∘ F) (e.left_inv hz)
  constructor
  · refine ⟨e.source ∩ (e ⁻¹' k.source),inter_mem (extChartAt_source_mem_nhds x)
      (te.preimage_mem_nhds hk),?_⟩
    intro u hu v hv h
    apply e.injOn hu.1 hv.1
    apply k.injOn hu.2 hv.2
    change c (F (e.symm (e u))) = c (F (e.symm (e v)))
    rw [e.left_inv hu.1,e.left_inv hv.1,h]
  have hi : (fderiv ℝ H (e x)).IsInvertible := ⟨L,rfl⟩
  have hn := (dh.continuousAt_fderiv (by simp)).eventually hi.eventually_nhds
  filter_upwards [sm,te.eventually hn,extChartAt_source_mem_nhds (I := I) x,
    dx.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := M.model) (F x)),
    eq.eventually_nhds] with y sy iy hy cy ey
  have de := mdifferentiableAt_extChartAt (I := I) (x := x) (by simpa only [extChartAt_source] using hy)
  change F y ∈ (extChartAt M.model (F x)).source at cy
  have dc := mdifferentiableAt_extChartAt (I := M.model) (x := F x) (by simpa only [extChartAt_source,mem_preimage] using cy)
  have ih : (mfderiv 𝓘(ℝ,V 1 × V (q+1)) 𝓘(ℝ,(Fin M.dim → ℝ)) H (e y)).IsInvertible := by
    rw [mfderiv_eq_fderiv]
    exact iy
  have he := EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ,(Fin M.dim → ℝ))) ey
  rw [mfderiv_comp y (mdifferentiableAt_of_isInvertible_mfderiv ih) de,
    mfderiv_comp y dc (sy.mdifferentiableAt (by simp))] at he
  have hbij := ih.bijective.comp (isInvertible_mfderiv_extChartAt hy).bijective
  change Bijective ((mfderiv 𝓘(ℝ,V 1 × V (q+1)) 𝓘(ℝ,(Fin M.dim → ℝ)) H (e y)).comp
    (mfderiv I 𝓘(ℝ,V 1 × V (q+1)) e y)) at hbij
  rw [he] at hbij
  have post := (tangentSpaceCast 𝓘(ℝ,(Fin M.dim → ℝ)) ((c ∘ F) y) ((H ∘ e) y)).injective.comp
    (isInvertible_mfderiv_extChartAt cy).injective
  exact ⟨fun _ _ h => hbij.1 (by simp only [ContinuousLinearMap.comp_apply,h]),
    fun w => by
      obtain ⟨u,hu⟩ := hbij.2 ((tangentSpaceCast 𝓘(ℝ,(Fin M.dim → ℝ)) ((c ∘ F) y) ((H ∘ e) y))
        (mfderiv M.model 𝓘(ℝ,(Fin M.dim → ℝ)) c (F y) w))
      exact ⟨u,post hu⟩⟩

/-- Compactness turns pointwise inverse function neighborhoods into one
closed disk radius valid simultaneously at all core points. -/
lemma shrink_tube (F : S 1 × V (q+1) → M)
    (inj : Injective (fun z => F (z,0)))
    (sm : ∀ z, ∀ᶠ y in 𝓝 (z, (0 : V (q+1))), ContMDiffAt (model 1 q) M.model ∞ F y)
    (reg : ∀ z, Bijective (mfderiv (model 1 q) M.model F (z,0))) :
    ∃ G : S 1 × V (q+1) → M, (∀ z, G (z,0) = F (z,0)) ∧ InjOn G (cut 1 q) ∧
      (∀ z ∈ cut 1 q, ContMDiffAt (model 1 q) M.model ∞ G z) ∧
      ∀ z ∈ cut 1 q, Bijective (mfderiv (model 1 q) M.model G z) := by
  let K := (univ : Set (S 1)) ×ˢ ({0} : Set (V (q+1)))
  have hi : InjOn F K := by
    rintro ⟨x,u⟩ ⟨_,hu⟩ ⟨y,v⟩ ⟨_,hv⟩ he
    change u = 0 at hu
    change v = 0 at hv
    subst u v
    exact Prod.ext (inj he) rfl
  have loc z := regular_near_core (M := M) F (z,0) (sm z) (reg z)
  obtain ⟨U,op,sub,hU⟩ := hi.exists_isOpen_superset (isCompact_univ.prod isCompact_singleton)
    (by rintro ⟨x,u⟩ ⟨_,hu⟩; change u = 0 at hu; subst u; exact (sm x).self_of_nhds.continuousAt)
    (by rintro ⟨x,u⟩ ⟨_,hu⟩; change u = 0 at hu; subst u; exact (loc x).1)
  let W := {z | ContMDiffAt (model 1 q) M.model ∞ F z ∧ Bijective (mfderiv (model 1 q) M.model F z)}
  have hK : K ⊆ U ∩ interior W := by
    refine subset_inter sub ?_
    rintro ⟨x,u⟩ ⟨_,hu⟩
    change u = 0 at hu
    subst u
    exact mem_interior_iff_mem_nhds.mpr ((sm x).and (loc x).2)
  obtain ⟨_,B,_,bo,ht,hb,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (op.inter isOpen_interior) hK
  obtain ⟨r,hr,br⟩ := Metric.mem_nhds_iff.mp (bo.mem_nhds (hb (mem_singleton _)))
  let L : V (q+1) ≃L[ℝ] V (q+1) :=
    { toFun := fun v => (r/2) • v
      invFun := fun v => (r/2)⁻¹ • v
      map_add' := fun _ _ => smul_add ..
      map_smul' := fun _ _ => smul_comm ..
      left_inv := fun v => inv_smul_smul₀ (by positivity) v
      right_inv := fun v => smul_inv_smul₀ (by positivity) v }
  let j := Prod.map (id : S 1 → S 1) L
  have hj (z) (hz : z ∈ cut 1 q) : j z ∈ U ∩ interior W := by
    refine h ⟨ht trivial,br ?_⟩
    change dist ((r/2) • z.2) 0 < r
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < r/2)]
    exact (mul_le_of_le_one_right (by positivity) (show ‖z.2‖ ≤ 1 from hz)).trans_lt (by linarith)
  have sj : ContMDiff (model 1 q) (model 1 q) ∞ j :=
    contMDiff_id.prodMap (contMDiff_iff_contDiff.mpr L.contDiff)
  have ij : Injective j := fun x y h => Prod.ext (show (j x).1 = (j y).1 from congrArg Prod.fst h) (L.injective (show (j x).2 = (j y).2 from congrArg Prod.snd h))
  refine ⟨F ∘ j,fun z => by simp [j],fun _ hx _ hy e => ij (hU (hj _ hx).1 (hj _ hy).1 e),
    fun z hz => ((interior_subset (s := W) (hj z hz).2).1).comp z sj.contMDiffAt,?_⟩
  intro z hz
  obtain ⟨ds,b⟩ := interior_subset (s := W) (hj z hz).2
  rw [mfderiv_comp z (ds.mdifferentiableAt (by simp)) (sj z |>.mdifferentiableAt (by simp))]
  apply b.comp
  change Bijective (mfderiv (model 1 q) (model 1 q) j z)
  unfold j model
  rw [mfderiv_prodMap mdifferentiableAt_id (contMDiff_iff_contDiff.mpr L.contDiff |>.mdifferentiable
    (by simp : (∞ : ℕ∞ω) ≠ 0) _), mfderiv_id, mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]
  exact (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ _) L).bijective

open SmoothManifolds.SphereTorus SmoothManifolds.ModelData

local instance : ChartedSpace (ModelSpace 1 .euclidean) circleSpace.carrier := circleSpace.charts
local instance : Fact (Module.finrank ℝ (V 2) = 1 + 1) := ⟨by simp [V]⟩
lemma hemisphere_at (x : circleSpace) :
    chartAt (ModelSpace 1 .euclidean) x ∈ hemisphereAtlas 1 :=
  (TOP05.Collars.gluedCharts (hemisphereAtlas 1) (sphereManifold 1).2.1).chart_mem_atlas x

lemma circle_smooth : ContMDiff 𝓘(ℝ,V 1) circleSpace.model ∞ circleEquiv := by
  intro x
  refine contMDiffAt_iff_target.mpr ⟨circleEquiv.continuous.continuousAt,?_⟩
  obtain ⟨i,b,_,_,h,_⟩ := hemisphere_at (circleEquiv x)
  have hs : ContDiff ℝ ∞ (fun v : V 2 => omitCoordinate i v.ofLp) := by
    apply contDiff_pi.mpr
    intro j
    exact ((contDiff_pi.mp (EuclideanSpace.equiv (Fin 2) ℝ).contDiff) (i.succAbove j))
  refine (hs.contMDiff.comp (contMDiff_coe_sphere (n := 1))).contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [circleEquiv.continuous.continuousAt.preimage_mem_nhds
    (chart_source_mem_nhds (ModelSpace 1 .euclidean) (circleEquiv x))] with y hy
  exact h _ hy

lemma circle_inverse_smooth : ContMDiff circleSpace.model 𝓘(ℝ,V 1) ∞ circleEquiv.symm := by
  have hs : ContMDiff circleSpace.model 𝓘(ℝ,V 2) ∞ (fun y => (circleEquiv.symm y).val) := by
    intro x
    let c := chartAt (ModelSpace 1 .euclidean) x
    obtain ⟨i,b,_,ht,_,h⟩ := hemisphere_at x
    have hc : c x ∈ c.target := c.map_source (mem_chart_source (ModelSpace 1 .euclidean) x)
    have hu : squareSum (c x).val < 1 := (show c x ∈ unitBall 1 from ht ▸ hc)
    have hn : {y | squareSum y < 1} ∈ 𝓝 (c x).val :=
      (isOpen_lt (contDiff_squareSum 1).continuous continuous_const).mem_nhds hu
    have ha := (contDiffOn_insertRoot i b).contDiffAt hn
    have hb : ContMDiffAt circleSpace.model 𝓘(ℝ,Euclidean 1) ∞
        (fun y => (c y).val) x := by
      exact contMDiffAt_extChartAt (I := circleSpace.model) (x := x)
    have hd := ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp
      (c x).val ha).contMDiffAt
    refine (hd.comp (f := fun y => (c y).val) x hb).congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds (mem_chart_source (ModelSpace 1 .euclidean) x)] with y hy
    have he : y.val = insertRoot i b (c y).val := by
      exact (congrArg Subtype.val (c.left_inv hy)).symm.trans (h _ (c.map_source hy))
    exact congrArg (WithLp.toLp 2) he
  exact hs.codRestrict_sphere (n := 1) (fun x => (circleEquiv.symm x).property)

def circleDiffeo : Diffeomorph 𝓘(ℝ,V 1) circleSpace.model (S 1) circleSpace ∞ :=
  ⟨circleEquiv.toEquiv,circle_smooth,circle_inverse_smooth⟩

open Filter
abbrev CI := 𝓘(ℝ,V 1)
section Family
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable (H : S 1 × D → M)

def axis (x : S 1) := mfderiv CI M.model (fun y => H (y,0)) x
def vertical (x : S 1) := mfderiv 𝓘(ℝ,D) M.model (fun d => H (x,d)) 0

lemma split_deriv (x : S 1)
    (hs : ContMDiffAt (CI.prod 𝓘(ℝ,D)) M.model ∞ H (x,0)) (u : V 1) (v : D) :
    mfderiv (CI.prod 𝓘(ℝ,D)) M.model H (x,0) (u,v) =
      axis (M := M) H x u + vertical (M := M) H x v := by
  have left := mfderiv_comp x (f := fun z => (z,(0 : D))) (g := H)
    (hs.mdifferentiableAt (by simp)) (mdifferentiableAt_id (I := CI) |>.prodMk mdifferentiableAt_const)
  have right := mfderiv_comp (0 : D) (f := fun z => (x,z)) (g := H)
    (hs.mdifferentiableAt (by simp)) (mdifferentiableAt_const.prodMk (mdifferentiableAt_id (I := 𝓘(ℝ,D))))
  rw [mfderiv_prod_left] at left
  rw [mfderiv_prod_right] at right
  have h := map_add (mfderiv (CI.prod 𝓘(ℝ,D)) M.model H (x,0))
    (show V 1 × D from (u,0)) (show V 1 × D from (0,v))
  rw [show ((u,0) : V 1 × D) + (0,v) = (u,v) by simp] at h
  exact h.trans (congrArg₂ (· + ·) (DFunLike.congr_fun left u).symm
    (DFunLike.congr_fun right v).symm)

def Complement (L : S 1 → V (q+1) →L[ℝ] D) : Prop :=
  ∀ x, Injective (fun p : V 1 × V (q+1) =>
    axis (M := M) H x p.1 + vertical (M := M) H x (L x p.2))

lemma regular_family (dim : M.dim = 1 + (q+1))
    (hs : ∀ x, ∀ᶠ y in 𝓝 (x,(0 : D)), ContMDiffAt (CI.prod 𝓘(ℝ,D)) M.model ∞ H y)
    (L : S 1 → V (q+1) →L[ℝ] D)
    (hl : ContMDiff CI 𝓘(ℝ,V (q+1) →L[ℝ] D) ∞ L)
    (hc : Complement (M := M) H L) :
    ∃ F : S 1 × V (q+1) → M, (∀ z, F (z,0) = H (z,0)) ∧
      (∀ z, ∀ᶠ y in 𝓝 (z, (0 : V (q+1))), ContMDiffAt (model 1 q) M.model ∞ F y) ∧
      ∀ z, Bijective (mfderiv (model 1 q) M.model F (z,0)) := by
  let j : S 1 × V (q+1) → S 1 × D := fun p => (p.1,L p.1 p.2)
  have dj : ContMDiff (model 1 q) (CI.prod 𝓘(ℝ,D)) ∞ j :=
    contMDiff_fst.prodMk ((hl.comp contMDiff_fst).clm_apply contMDiff_snd)
  let F := H ∘ j
  have eq (x) : j (x,0) = (x,0) := Prod.ext rfl (map_zero _)
  have ds (x : S 1) : ∀ᶠ y in 𝓝 (x, (0 : V (q+1))), ContMDiffAt (model 1 q) M.model ∞ F y := by
    have ht : Tendsto j (𝓝 (x,0)) (𝓝 (x,0)) := eq x ▸ dj.continuous.tendsto _
    filter_upwards [ht.eventually (hs x)] with y hy
    exact hy.comp y (dj y)
  refine ⟨F,fun z => congrArg H (eq z),ds,fun x => ?_⟩
  have hor : axis (M := M) F x = axis (M := M) H x := by
    unfold axis
    have he : (fun y => F (y,0)) = fun y => H (y,0) := funext fun z => congrArg H (eq z)
    rw [he]
  have vert (v : V (q+1)) : vertical (M := M) F x v = vertical (M := M) H x (L x v) := by
    have h : MDifferentiableAt 𝓘(ℝ,D) M.model (fun d => H (x,d)) (L x 0) := by
      rw [map_zero]
      exact ((hs x).self_of_nhds.mdifferentiableAt (by simp)).comp (0 : D)
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have e := mfderiv_comp (0 : V (q+1)) h ((L x).contDiff.contMDiff.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
    rw [mfderiv_eq_fderiv,(L x).hasFDerivAt.fderiv,map_zero] at e
    exact DFunLike.congr_fun e v
  have hi : Injective (mfderiv (model 1 q) M.model F (x,0)) := by
    rintro ⟨u,v⟩ ⟨a,b⟩ h
    rw [split_deriv (M := M) F x (ds x).self_of_nhds,
      split_deriv (M := M) F x (ds x).self_of_nhds,hor,vert,vert] at h
    exact hc x h
  refine ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv (model 1 q) M.model F (x,0)).toLinearMap) ?_).mp hi⟩
  change Module.finrank ℝ (V 1 × V (q+1)) = Module.finrank ℝ (Fin M.dim → ℝ)
  simp [V,Module.finrank_prod,dim]
end Family

/-- The parameter family need only be smooth near the zero section.
The chosen parameter directions project to a frame modulo the tangent line. -/
def FrameSelection : Prop :=
  ∀ (M : Geometry.Space) (q : ℕ), M.dim = 1 + (q+1) → GEO12.Orientation M →
    ∀ (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
      (H : S 1 × D → M),
      (∀ x, ∀ᶠ y in 𝓝 (x,(0 : D)), ContMDiffAt (CI.prod 𝓘(ℝ,D)) M.model ∞ H y) →
      (∀ x, Injective (axis (M := M) H x)) →
      (∀ x, Surjective (vertical (M := M) H x)) →
      ∃ L : S 1 → V (q+1) →L[ℝ] D,
        ContMDiff CI 𝓘(ℝ,V (q+1) →L[ℝ] D) ∞ L ∧ Complement (M := M) H L

theorem tubes_of_frames (frames : FrameSelection) : CircleTubes := by
  intro M _ cl dim o g hg
  let f := g ∘ circleEquiv
  have sf : ContMDiff CI M.model ∞ f := hg.1.1.comp circle_smooth
  have df (x) : Injective (mfderiv CI M.model f x) := by
    unfold f
    rw [mfderiv_comp x ((hg.1.1 _).mdifferentiableAt (by simp))
      ((circle_smooth x).mdifferentiableAt (by simp))]
    exact (hg.1.2 _).comp (circleDiffeo.isInvertible_mfderiv (x := x) (by simp)).injective
  have interiorM : M.model.interior M = univ := by
    simpa [cl.2] using M.model.interior_union_boundary_eq_univ (M := M)
  obtain ⟨A,ha⟩ := MultiJet.Motion.of_compact (M := M) (isCompact_range sf.continuous)
    (by rw [interiorM]; exact subset_univ _)
  let j : S 1 × A.V → A.V × M := fun z => (z.2,f z.1)
  let H := A.move ∘ j
  have sj : ContMDiff (CI.prod 𝓘(ℝ,A.V)) (𝓘(ℝ,A.V).prod M.model) ∞ j :=
    contMDiff_snd.prodMk (sf.comp contMDiff_fst)
  have sh (x) : ∀ᶠ y in 𝓝 (x,(0 : A.V)), ContMDiffAt (CI.prod 𝓘(ℝ,A.V)) M.model ∞ H y := by
    filter_upwards [(sj.continuous.tendsto (x,0)).eventually (A.smooth (f x))] with y hy
    exact hy.comp y (sj y)
  have eq : (fun y => H (y,0)) = f := funext fun z => A.zero (f z)
  have dh (x) : Injective (axis (M := M) H x) := by
    unfold axis
    rw [eq]
    exact df x
  have dv (x) : Surjective (vertical (M := M) H x) :=
    MultiJet.Motion.vertical (A.regular_near (by rw [interiorM]; trivial)
      (ha _ (mem_range_self x))).self_of_nhds
  let q := M.dim - 2
  have hq : M.dim = 1 + (q+1) := by unfold q; omega
  obtain ⟨L,hl,hc⟩ := frames M q hq o A.V H sh dh dv
  obtain ⟨F,he,hs,hr⟩ := regular_family (M := M) H hq sh L hl hc
  have eq' : (fun z => F (z,0)) = f := (funext he).trans eq
  obtain ⟨G,eg,ig,sg,bg⟩ := shrink_tube (M := M) F
    (by rw [eq']; exact hg.2.injective.comp circleEquiv.injective) hs hr
  obtain ⟨B,hB⟩ := datum_of_tube cl hq G ig sg bg
  exact ⟨q,B,fun z => (hB z).trans ((eg z).trans (congrFun eq' z))⟩

theorem reduce_of_frames (frames : FrameSelection) : killLoops :=
  reduce_of_tubes (tubes_of_frames frames)

section Selection
open MultiJet JointTopology.DJetAtlas
variable {D W : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable (H : S 1 × D → M)

lemma local_of_eventual {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {x : X}
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) : Local f x := by
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp h
  exact ⟨U,ho,hx,fun y hy => (show ContDiffAt ℝ ∞ f y from hu hy).contDiffWithinAt⟩

abbrev Target (M : Geometry.Space) := Fin M.dim → ℝ

omit [FiniteDimensional ℝ D] in
lemma coordinates (hs : ∀ x, ∀ᶠ y in 𝓝 (x,(0 : D)), ContMDiffAt (CI.prod 𝓘(ℝ,D)) M.model ∞ H y)
    (a : S 1) :
    ∃ K : V 1 → (V 1 × D →L[ℝ] Target M),
      ∀ᶠ x in 𝓝 a, Local K (extChartAt CI a x) ∧
        ∃ (E : V 1 ≃L[ℝ] V 1)
          (B : GEO12.Tangent M (H (x,0)) ≃L[ℝ] Target M),
          ∀ u v, K (extChartAt CI a x) (E u,v) =
            B (axis (M := M) H x u + vertical (M := M) H x v) := by
  let I := CI.prod 𝓘(ℝ,D)
  let e := extChartAt CI a
  let c := extChartAt M.model (H (a,0))
  let j : S 1 × D → V 1 × D := Prod.map e id
  let k : V 1 × D → S 1 × D := Prod.map e.symm id
  let F := c ∘ H ∘ k
  have he : Tendsto e (𝓝 a) (𝓝 (e a)) := continuousAt_extChartAt _
  have hk : k (e a,0) = (a,0) := Prod.ext (e.left_inv (mem_extChartAt_source _)) rfl
  have ek : ∀ᶠ z in 𝓝 (e a,(0 : D)), ContMDiffAt 𝓘(ℝ,V 1 × D) I ∞ k z := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds (extChartAt_target_mem_nhds (I := CI) a)]
      with z hz
    have hm := (contMDiffOn_extChartAt_symm (I := CI) (n := ∞) a).contMDiffAt
      (extChartAt_target_mem_nhds' (show z.1 ∈ e.target from hz))
    exact (hm.comp z (contDiff_fst.contMDiff.contMDiffAt)).prodMk
      (contDiff_snd.contMDiff.contMDiffAt)
  have tk : Tendsto k (𝓝 (e a,0)) (𝓝 (a,0)) := hk ▸ ek.self_of_nhds.continuousAt.tendsto
  have hc := (hs a).self_of_nhds.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := M.model) (H (a,0)))
  have ef : ∀ᶠ z in 𝓝 (e a,(0 : D)), ContDiffAt ℝ ∞ F z := by
    filter_upwards [ek,tk.eventually (hs a),tk hc] with z dz hz cz
    change H (k z) ∈ c.source at cz
    exact ((contMDiffAt_extChartAt' (I := M.model) (x := H (a,0)) (by
      simpa only [c,extChartAt_source,Function.comp_apply] using cz)).comp z (hz.comp z dz)).contDiffAt
  let K := fun t => fderiv ℝ F (t,0)
  have sk : ∀ᶠ t in 𝓝 (e a), ContDiffAt ℝ ∞ K t := by
    filter_upwards [(continuousAt_id.prodMk_nhds continuousAt_const).eventually ef] with t ht
    exact (ht.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).comp t
      (contDiffAt_id.prodMk contDiffAt_const)
  have t0 : Tendsto (fun x : S 1 => (x,(0 : D))) (𝓝 a) (𝓝 (a,0)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  refine ⟨K,?_⟩
  filter_upwards [he.eventually sk.eventually_nhds,extChartAt_source_mem_nhds (I := CI) a,
    t0 hc,(he.prodMk_nhds continuousAt_const).eventually ef] with x hx ex cx fx
  change H (x,0) ∈ c.source at cx
  have de := mdifferentiableAt_extChartAt (I := CI) (x := a) (y := x)
    (by simpa only [extChartAt_source] using ex)
  have dc := mdifferentiableAt_extChartAt (I := M.model) (x := H (a,0)) (y := H (x,0))
    (by simpa only [c,extChartAt_source,Function.comp_apply] using cx)
  obtain ⟨E,hE⟩ := isInvertible_mfderiv_extChartAt ex
  obtain ⟨B,hB⟩ := isInvertible_mfderiv_extChartAt cx
  refine ⟨local_of_eventual hx,E,B,fun u v => ?_⟩
  have eq : F ∘ j =ᶠ[𝓝 (x,(0 : D))] c ∘ H := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds ((isOpen_extChartAt_source (I := CI) a).mem_nhds ex)] with z hz
    exact congrArg (c ∘ H) (show k (j z) = z from Prod.ext (e.left_inv hz) rfl)
  have dj : MDifferentiableAt I 𝓘(ℝ,V 1 × D) j (x,0) :=
    (de.comp _ mdifferentiableAt_fst).prodMk_space mdifferentiableAt_snd
  have eqd := eq.mfderiv_eq (I := I) (I' := 𝓘(ℝ,Target M))
  rw [mfderiv_comp (x,(0 : D)) (f := j) (g := F) (fx.contMDiffAt.mdifferentiableAt (by simp)) dj,
    mfderiv_comp (x,(0 : D)) (f := H) dc ((hs x).self_of_nhds.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at eqd
  have dj' : mfderiv I 𝓘(ℝ,V 1 × D) j (x,0) (u,v) = (E u,v) := by
    have fst := mfderiv_comp (x,(0 : D)) (g := Prod.fst) (f := j)
      (contDiff_fst.contMDiff.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)) dj
    have snd := mfderiv_comp (x,(0 : D)) (g := Prod.snd) (f := j)
      (contDiff_snd.contMDiff.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)) dj
    rw [mfderiv_eq_fderiv, fderiv_fst] at fst
    rw [mfderiv_eq_fderiv, fderiv_snd] at snd
    have fst' := mfderiv_comp (x,(0 : D)) (f := Prod.fst) de
      (mdifferentiableAt_fst (I' := 𝓘(ℝ,D)))
    rw [mfderiv_fst,← hE] at fst'
    apply Prod.ext
    · exact (DFunLike.congr_fun fst (u,v)).symm.trans (DFunLike.congr_fun fst' (u,v))
    · change mfderiv I 𝓘(ℝ,D) Prod.snd (x,0) = _ at snd
      rw [mfderiv_snd] at snd
      exact (DFunLike.congr_fun snd (u,v)).symm
  have hd := DFunLike.congr_fun eqd (u,v)
  rw [← hB] at hd
  change K (e x) (mfderiv I 𝓘(ℝ,V 1 × D) j (x,0) (u,v)) =
    B (mfderiv I M.model H (x,0) (u,v)) at hd
  rw [dj',split_deriv (M := M) H x (hs x).self_of_nhds] at hd
  exact hd

open MeasureTheory JointTopology.DJetTest

/-- With codimension at least two left, one more direction can be chosen
constant in parameter space. The variables on a bad slice are one circle
coordinate and the coefficients of the existing columns. -/
lemma next_direction
    (hs : ∀ x, ∀ᶠ y in 𝓝 (x,(0 : D)), ContMDiffAt (CI.prod 𝓘(ℝ,D)) M.model ∞ H y)
    (hv : ∀ x, Surjective (vertical (M := M) H x))
    (L : W →L[ℝ] D) (dim : 2 + Module.finrank ℝ W < M.dim) :
    ∃ v : D, ∀ (x : S 1) (u : V 1) (w : W),
      axis (M := M) H x u + vertical (M := M) H x (L w + v) ≠ 0 := by
  let A : Set (D × S 1) := {z | ∃ (u : V 1) (w : W),
    axis (M := M) H z.2 u + vertical (M := M) H z.2 (L w + z.1) = 0}
  suffices volume ((coord D ∘ Prod.fst) '' A) = 0 by
    obtain ⟨p,hp⟩ := regular_ray (D := D) _ this
    obtain ⟨r,hr⟩ := hp.exists
    exact ⟨r • p,fun x u w h => hr ⟨(r • p,x),⟨u,w,h⟩,rfl⟩⟩
  apply Incidence.null_of_equations (B := V 1 × V 1 × W) (V := Target M)
  rintro ⟨p,a⟩ _
  obtain ⟨K,hK⟩ := coordinates (M := M) H hs a
  let F : D × V 1 × V 1 × W → Target M :=
    fun z => K z.2.1 (z.2.2.1,L z.2.2.2 + z.1)
  refine ⟨F,?_⟩
  filter_upwards [(continuous_snd.tendsto (p,a)).eventually hK] with z hz
  rintro ⟨u,w,h⟩
  obtain ⟨sk,E,B,he⟩ := hz
  let t := extChartAt CI a z.2
  let y := (t,E u,w)
  have sf : Local F (z.1,y) := by
    apply local_of_eventual
    have tend : Tendsto (fun v : D × V 1 × V 1 × W => v.2.1) (𝓝 (z.1,y)) (𝓝 t) :=
      (continuous_fst.comp continuous_snd).tendsto _
    filter_upwards [tend.eventually sk.eventually] with v h'
    exact (h'.atPoint.comp v (contDiffAt_fst.comp v contDiffAt_snd)).clm_apply (by fun_prop)
  refine ⟨y,sf,?_,?_,?_⟩
  · change K _ (E u,L w + z.1) = _
    rw [he,h,map_zero]
  · have onto : Surjective (fun d : D => K t (0,d)) := by
      intro b
      obtain ⟨d,hd⟩ := hv z.2 (B.symm b)
      refine ⟨d,?_⟩
      change K (extChartAt CI a z.2) (0,d) = b
      rw [← map_zero E]
      exact (he 0 d).trans (by rw [hd, show axis (M := M) H z.2 (0 : V 1) = 0 from map_zero _,zero_add,B.apply_symm_apply])
    let i : D → D × V 1 × V 1 × W := fun d => (d,y)
    have hi : DifferentiableAt ℝ i z.1 := differentiableAt_id.prodMk (differentiableAt_const _)
    have eq := fderiv_comp z.1 (f := i) (g := F) (sf.atPoint.differentiableAt (by simp)) hi
    have aff : F ∘ i = fun d : D => K t (E u,L w) + K t (0,d) := by
      funext d
      rw [← map_add]
      simp [F,i,y]
    let C := (K t).comp (ContinuousLinearMap.inr ℝ (V 1) D)
    have dif : HasFDerivAt (F ∘ i) C z.1 := by
      rw [aff]
      exact C.hasFDerivAt.const_add _
    intro b
    obtain ⟨d,hd⟩ := onto b
    rw [dif.fderiv] at eq
    exact ⟨fderiv ℝ i z.1 d,(DFunLike.congr_fun eq d).symm.trans hd⟩
  · intro sur
    have le := LinearMap.finrank_le_finrank_of_surjective
      (f := (fderiv ℝ (fun b => F (z.1,b)) y).toLinearMap) sur
    simp only [Target,Module.finrank_prod,V,finrank_euclideanSpace_fin,Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at le
    omega

def FreeColumns (L : W →L[ℝ] D) : Prop :=
  ∀ (x : S 1) (u : V 1) (w : W),
    axis (M := M) H x u + vertical (M := M) H x (L w) = 0 → u = 0 ∧ w = 0

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ W] in
lemma add_column {L : W →L[ℝ] D} (hl : FreeColumns (M := M) H L)
    {v : D} (x : S 1) (hv : ∀ (u : V 1) (w : W),
      axis (M := M) H x u + vertical (M := M) H x (L w + v) ≠ 0)
    (u : V 1) (w : W) (r : ℝ)
    (he : axis (M := M) H x u + vertical (M := M) H x (L w + r • v) = 0) :
    u = 0 ∧ w = 0 ∧ r = 0 := by
  by_cases h : r = 0
  · rw [h,zero_smul,add_zero] at he
    exact ⟨(hl x u w he).1,(hl x u w he).2,h⟩
  apply False.elim
  apply hv (r⁻¹ • u) (r⁻¹ • w)
  let A : V 1 →L[ℝ] Target M := axis (M := M) H x
  let B : D →L[ℝ] Target M := vertical (M := M) H x
  change A u + B (L w + r • v) = 0 at he
  change A (r⁻¹ • u) + B (L (r⁻¹ • w) + v) = 0
  have e := congrArg (fun y : Target M => r⁻¹ • y) he
  simp only [map_add,map_smul,smul_add,inv_smul_smul₀ h,smul_zero] at e ⊢
  exact e

lemma partial_frame
    (hs : ∀ x, ∀ᶠ y in 𝓝 (x,(0 : D)), ContMDiffAt (CI.prod 𝓘(ℝ,D)) M.model ∞ H y)
    (ha : ∀ x, Injective (axis (M := M) H x))
    (hv : ∀ x, Surjective (vertical (M := M) H x))
    (n : ℕ) (dim : n + 2 ≤ M.dim) :
    ∃ L : V n →L[ℝ] D, FreeColumns (M := M) H L := by
  induction n with
  | zero =>
    refine ⟨0,fun x u w h => ⟨ha x ?_,Subsingleton.elim _ _⟩⟩
    let A : V 1 →L[ℝ] Target M := axis (M := M) H x
    let B : D →L[ℝ] Target M := vertical (M := M) H x
    change A u + B 0 = 0 at h
    change A u = A 0
    simpa using h
  | succ n ih =>
    obtain ⟨L,hl⟩ := ih (by omega)
    obtain ⟨v,hv'⟩ := next_direction (M := M) H hs hv L (by simp [V]; omega)
    let e : V (n+1) ≃L[ℝ] V n × ℝ :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [V,Module.finrank_prod])
    let J := L.coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight v)
    refine ⟨J.comp e.toContinuousLinearMap,fun x u w h => ?_⟩
    obtain ⟨hu,hw,hr⟩ := add_column (M := M) H hl x (hv' x) u (e w).1 (e w).2 h
    exact ⟨hu,e.injective ((Prod.ext hw hr).trans (map_zero e).symm)⟩
end Selection

section Rotation
local instance : Fact (Module.finrank ℝ (V 2) = 1 + 1) := ⟨by simp [V]⟩

def spin (x : V 2) : V 2 := WithLp.toLp 2 ![-x 1,x 0]

def turnAux (p : S 1 × ℝ) := Real.cos p.2 • p.1.val + Real.sin p.2 • spin p.1.val

lemma turn_norm (p : S 1 × ℝ) : ‖turnAux p‖ = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq p.1.val
  rw [mem_sphere_zero_iff_norm.mp p.1.property,Fin.sum_univ_two] at h
  have he : ‖turnAux p‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    simp [turnAux,spin]
    linear_combination ((p.1.val 0)^2 + (p.1.val 1)^2) * Real.sin_sq_add_cos_sq p.2 - h
  nlinarith [norm_nonneg (turnAux p)]

def turn (p : S 1 × ℝ) : S 1 := ⟨_,mem_sphere_zero_iff_norm.mpr (turn_norm p)⟩
lemma turn_zero (x : S 1) : turn (x,0) = x := Subtype.ext (by simp [turn,turnAux])

lemma turn_smooth : ContMDiff (CI.prod 𝓘(ℝ,ℝ)) CI ∞ turn := by
  have h : ContDiff ℝ ∞ spin := by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (contDiff_piLp_apply (i := (1 : Fin 2)) 2).neg
    · exact contDiff_piLp_apply (i := (0 : Fin 2)) 2
  have hx : ContMDiff (CI.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,V 2) ∞ (fun p : S 1 × ℝ => p.1.val) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  have he : ContMDiff (CI.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,V 2) ∞ turnAux :=
    ((Real.contDiff_cos.contMDiff.comp contMDiff_snd).smul hx).add
      ((Real.contDiff_sin.contMDiff.comp contMDiff_snd).smul (h.contMDiff.comp hx))
  exact he.codRestrict_sphere (n := 1) (fun p => (turn p).property)

def speed (x : S 1) : V 1 :=
  mfderiv 𝓘(ℝ,ℝ) CI (fun t => turn (x,t)) 0 (1 : ℝ)

lemma speed_ne (x : S 1) : speed x ≠ 0 := by
  let r := fun t : ℝ => turn (x,t)
  have dr : MDifferentiableAt 𝓘(ℝ,ℝ) CI r 0 :=
    ((turn_smooth (x,0)).mdifferentiableAt (by simp)).comp 0
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have der := mfderiv_comp 0 (g := (Subtype.val : S 1 → V 2))
    ((contMDiff_coe_sphere (m := ∞) (E := V 2) (n := 1) _).mdifferentiableAt (by simp)) dr
  have h : HasDerivAt (Subtype.val ∘ r) (spin x.val) (0 : ℝ) := by
    simpa [turnAux,turn,r,Function.comp_def] using!
      (((Real.hasDerivAt_cos 0).smul_const x.val).add
        ((Real.hasDerivAt_sin 0).smul_const (spin x.val)))
  intro hz
  have he := DFunLike.congr_fun der (1 : ℝ)
  rw [mfderiv_eq_fderiv,h.hasFDerivAt.fderiv] at he
  have hh : spin x.val = 0 := by
    change mfderiv 𝓘(ℝ,ℝ) CI r 0 (1 : ℝ) = 0 at hz
    change (ContinuousLinearMap.toSpanSingleton ℝ (spin x.val)) 1 = mfderiv CI 𝓘(ℝ,V 2) (Subtype.val : S 1 → V 2) (r 0) (mfderiv 𝓘(ℝ,ℝ) CI r 0 (1 : ℝ)) at he
    rw [hz,map_zero] at he
    simpa using! he
  have hn : x.val = 0 := by
    ext i
    fin_cases i
    · simpa [spin] using congrArg (fun z : V 2 => z 1) hh
    · simpa [spin] using congrArg (fun z : V 2 => z 0) hh
  exact ne_zero_of_mem_unit_sphere x hn

end Rotation

lemma curve_velocity {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {J : ModelWithCorners ℝ E Y} [ChartedSpace Y Z] [IsManifold J ∞ Z]
    (H : S 1 × D → Z)
    (hs : ∀ x, ContMDiffAt (CI.prod 𝓘(ℝ,D)) J ∞ H (x,0)) (v : D) :
    Continuous (fun x : S 1 => (⟨H (x,0),mfderiv 𝓘(ℝ,D) J (fun t => H (x,t)) 0 v⟩ :
      TangentBundle J Z)) := by
  let T : S 1 → TangentBundle (CI.prod 𝓘(ℝ,D)) (S 1 × D) :=
    fun x => ⟨(x,0),((0 : V 1),v)⟩
  have ct : Continuous T := by
    have hz : Continuous (fun x : S 1 => (⟨x,0⟩ : TangentBundle CI (S 1))) :=
      (Bundle.contMDiff_zeroSection (IB := CI) (n := ∞) ℝ (TangentSpace CI)).continuous
    exact (contMDiff_equivTangentBundleProd_symm (I := CI) (M := S 1) (I' := 𝓘(ℝ,D))
      (M' := D) (n := ∞)).continuous.comp (hz.prodMk (continuous_const (y :=
        (⟨0,v⟩ : TangentBundle 𝓘(ℝ,D) D))))
  have c : Continuous (tangentMap (CI.prod 𝓘(ℝ,D)) J H ∘ T) :=
    continuous_iff_continuousAt.mpr fun x => ((hs x).continuousAt_tangentMap (x₀ := T x) (by simp)).comp ct.continuousAt
  refine c.congr fun x => ?_
  change (⟨H (x,0),mfderiv (CI.prod 𝓘(ℝ,D)) J H (x,0) ((0 : V 1),v)⟩ : TangentBundle J Z) = _
  have h := mfderiv_prod_eq_add_apply (v := (show V 1 × D from (0,v)))
    ((hs x).mdifferentiableAt (by simp))
  have hz := map_zero (mfderiv CI J (fun z => H (z,(0 : D))) x)
  erw [hz,zero_add] at h
  exact congrArg (fun w => (⟨H (x,0),w⟩ : TangentBundle J Z)) h

lemma speed_cont : Continuous (fun x : S 1 => (⟨x,speed x⟩ : TangentBundle CI (S 1))) := by
  refine (curve_velocity (J := CI) turn (fun x => turn_smooth _) 1).congr fun x => ?_
  change (⟨turn (x,0),speed x⟩ : TangentBundle CI (S 1)) = _
  exact congrArg (fun y => (⟨y,speed x⟩ : TangentBundle CI (S 1))) (turn_zero x)

section Oriented
open IndexGeometry.GEO12
variable {n : ℕ}

lemma same_positive (o : GEO12.Orientation M) (x : M) (b c : Frame M x)
    (f : Fin M.dim → Tangent M x) :
    0 < o.sign x b * b.det f ↔ 0 < o.sign x c * c.det f := by
  have e := AlternatingMap.eq_smul_basis_det c b.det
  have eq : b.det f = b.det c * c.det f := by
    conv_lhs => rw [e]
    rfl
  have ne := (b.isUnit_det c).ne_zero
  rw [eq,o.change x b c,← Module.Basis.det_apply]
  rcases lt_or_gt_of_ne ne with h|h
  · rw [ite_eq_right h.not_gt,show o.sign x b * (b.det c * c.det f) =
      (-b.det c) * (-1 * o.sign x b * c.det f) by ring]
    exact mul_pos_iff_of_pos_left (neg_pos.mpr h)
  · rw [ite_eq_left h,one_mul,mul_left_comm]
    exact mul_pos_iff_of_pos_left h

lemma chart_coefficients (f : S 1 → M) (v : ∀ x, Tangent M (f x))
    (hv : Continuous (fun x => (⟨f x,v x⟩ : TangentBundle M.model M)))
    (a : S 1) (i : Fin M.dim) :
    ContinuousAt (fun x => (Atlas.chartFrame M (f a) (f x)).repr (v x) i) a := by
  let t := Atlas.triv M (f a)
  let g := fun x => (⟨f x,v x⟩ : TangentBundle M.model M)
  have he : g a ∈ t.source := by
    have h : f a ∈ t.baseSet := mem_chart_source _ _
    exact (t.mem_source.mpr h)
  have ht := t.continuousAt he
  have hc : ContinuousAt (fun x => (t (g x)).2 i) a :=
    (continuous_apply i).continuousAt.comp (ht.comp hv.continuousAt).snd
  apply hc.congr_of_eventuallyEq
  filter_upwards [hv.continuousAt.preimage_mem_nhds (t.open_source.mem_nhds he)] with x hx
  have hb : f x ∈ (Atlas.triv M (f a)).baseSet := t.mem_source.mp hx
  simp only [Atlas.chartFrame,dite_eq_left hb,Bundle.Trivialization.basisAt,
    Module.Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_symm,Pi.basisFun_repr]
  rfl

lemma chart_volume (o : GEO12.Orientation M) (f : S 1 → M) (hf : Continuous f)
    (v : ∀ x, Fin M.dim → Tangent M (f x))
    (hv : ∀ j, Continuous (fun x => (⟨f x,v x j⟩ : TangentBundle M.model M)))
    (a : S 1) :
    ContinuousAt (fun x => o.sign (f x) (Atlas.chartFrame M (f a) (f x)) *
      (Atlas.chartFrame M (f a) (f x)).det (v x)) a := by
  have hs := o.continuous _ (chartAt _ (f a)).open_source _
    (Atlas.chartFrame_smooth M (f a))
  apply ContinuousAt.mul ((hs.continuousAt (chart_source_mem_nhds _ _)).comp hf.continuousAt)
  have h : ContinuousAt (fun x => (Atlas.chartFrame M (f a) (f x)).toMatrix (v x)) a :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
      chart_coefficients f (fun x => v x j) (hv j) a i
  exact continuous_id.matrix_det.continuousAt.comp h

def lastValue {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (o : GEO12.Orientation M) (x : M) (b : Frame M x) (e : Fin M.dim ≃ Fin (n+1))
    (v : Fin n → Tangent M x) (A : D →ₗ[ℝ] Tangent M x) : D →ₗ[ℝ] ℝ where
  toFun d := o.sign x b * (b.reindex e).det (Fin.cons (A d) v)
  map_add' d d' := by
    rw [map_add,← Fin.update_cons_zero (α := fun _ : Fin (n+1) => Tangent M x) (A d) v (A d + A d'),
      AlternatingMap.map_update_add,Fin.update_cons_zero,Fin.update_cons_zero,mul_add]
  map_smul' r d := by
    rw [map_smul,← Fin.update_cons_zero (α := fun _ : Fin (n+1) => Tangent M x) (A d) v (r • A d),
      AlternatingMap.map_update_smul,Fin.update_cons_zero]
    simp [mul_left_comm]

/-- The sign of a determinant is independent of the testing frame after
correction by the orientation. Strict positivity gives convex sets of
parameters, allowing smooth selection by a partition of unity. -/
lemma positive_completion {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (o : GEO12.Orientation M) (f : S 1 → M) (hf : Continuous f)
    (e : Fin M.dim ≃ Fin (n+1))
    (v : ∀ x, Fin n → Tangent M (f x)) (A : ∀ x, D →ₗ[ℝ] Tangent M (f x))
    (hv : ∀ i, Continuous (fun x => (⟨f x,v x i⟩ : TangentBundle M.model M)))
    (hA : ∀ d, Continuous (fun x => (⟨f x,A x d⟩ : TangentBundle M.model M)))
    (hi : ∀ x, LinearIndependent ℝ (v x)) (ho : ∀ x, Surjective (A x)) :
    ∃ g : S 1 → D, ContMDiff CI 𝓘(ℝ,D) ∞ g ∧
      ∀ x, A x (g x) ∉ Submodule.span ℝ (range (v x)) := by
  let b := fun x => Atlas.chartFrame M (f x) (f x)
  let ℓ := fun x => lastValue o (f x) (b x) e (v x) (A x)
  let t := fun x => {d | 0 < ℓ x d}
  have conv (x) : Convex ℝ (t x) := convex_halfSpace_gt (ℓ x).isLinear 0
  have dim (x) : Module.finrank ℝ (Tangent M (f x)) = n+1 := by
    rw [Module.finrank_eq_card_basis ((b x).reindex e),Fintype.card_fin]
  have loc (a : S 1) : ∃ d, ∀ᶠ x in 𝓝 a, d ∈ t x := by
    obtain ⟨w,hw⟩ := exists_linearIndependent_cons_of_lt_finrank (hi a) (by rw [dim]; omega)
    obtain ⟨d,rfl⟩ := ho a w
    have hne : ℓ a d ≠ 0 :=
      mul_ne_zero (Atlas.sign_ne _ _ _) (((b a).reindex e).is_basis_iff_det.mp
        ⟨hw,hw.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin,dim])⟩).ne_zero
    obtain ⟨d',hd⟩ : ∃ d', 0 < ℓ a d' := by
      rcases lt_or_gt_of_ne hne with h|h
      · exact ⟨-d,by rw [map_neg]; exact neg_pos.mpr h⟩
      · exact ⟨d,h⟩
    let U := fun x => (Fin.cons (A x d') (v x) : Fin (n+1) → Tangent M (f x)) ∘ e
    have hu (i) : Continuous (fun x => (⟨f x,U x i⟩ : TangentBundle M.model M)) := by
      simp only [U,Function.comp_apply]
      cases e i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hA d'
      | succ j => simpa only [Fin.cons_succ] using hv j
    have hpos : 0 < o.sign (f a) (b a) * (b a).det (U a) := by
      unfold U
      rw [← Module.Basis.det_reindex]
      exact hd
    refine ⟨d',?_⟩
    filter_upwards [(chart_volume o f hf U hu a).eventually (lt_mem_nhds hpos)] with x hx
    have h := (same_positive o (f x) (Atlas.chartFrame M (f a) (f x)) (b x) (U x)).mp hx
    unfold U at h
    rw [← Module.Basis.det_reindex] at h
    exact h
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) CI conv loc
  refine ⟨g,g.contMDiff,fun x => ?_⟩
  have h := (show 0 < ℓ x (g x) from hg x).ne'
  have hn := right_ne_zero_of_mul (show o.sign (f x) (b x) *
    ((b x).reindex e).det (Fin.cons (A x (g x)) (v x)) ≠ 0 from h)
  exact (linearIndependent_finCons.mp ((((b x).reindex e).is_basis_iff_det.mpr
    (isUnit_iff_ne_zero.mpr hn)).1)).2
end Oriented

lemma independent_tail {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    (A : V 1 →ₗ[ℝ] Y) (B : V q →ₗ[ℝ] Y) (s : V 1) (hs : s ≠ 0)
    (b : Module.Basis (Fin q) ℝ (V q))
    (h : ∀ u w, A u + B w = 0 → u = 0 ∧ w = 0) :
    let v : Fin (q+1) → Y := Fin.cons (A s) (B ∘ b)
    LinearIndependent ℝ v ∧ ∀ u w, A u + B w ∈ Submodule.span ℝ (range v) := by
  have ker : LinearMap.ker B = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    exact (h 0 w (by rw [map_zero,zero_add]; exact hw)).2
  have sp : Submodule.span ℝ (range (B ∘ b)) = LinearMap.range B := by
    rw [range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top]
  constructor
  · apply linearIndependent_finCons.mpr
    refine ⟨b.linearIndependent.map' B ker,?_⟩
    rw [sp]
    rintro ⟨w,hw⟩
    exact hs (h s (-w) (by rw [map_neg,hw,add_neg_cancel])).1
  · intro u w
    rw [Fin.range_cons]
    apply Submodule.add_mem
    · obtain ⟨r,rfl⟩ := exists_smul_eq_of_finrank_eq_one (K := ℝ) (by simp [V]) hs u
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert _ _))
    · apply Submodule.span_mono (subset_insert _ _)
      rw [sp]
      exact ⟨w,rfl⟩

/-- A direct smooth trivialization of the normal quotient. Choose all but
one column by Sard, then complete positively using the rotating tangent
vector and the ambient orientation. -/
theorem selectFrame : FrameSelection := by
  intro M q dim o D _ _ _ H hs ha hv
  obtain ⟨L,hl⟩ := partial_frame (M := M) H hs ha hv q (by omega)
  let f := fun x => H (x,0)
  have sf : ContMDiff CI M.model ∞ f := fun x =>
    (hs x).self_of_nhds.comp x (contMDiffAt_id.prodMk contMDiffAt_const)
  let A : ∀ x, V 1 →ₗ[ℝ] GEO12.Tangent M (f x) :=
    fun x => (axis (M := M) H x).toLinearMap
  let B : ∀ x, D →ₗ[ℝ] GEO12.Tangent M (f x) :=
    fun x => (vertical (M := M) H x).toLinearMap
  let b := (EuclideanSpace.basisFun (Fin q) ℝ).toBasis
  let v : ∀ x, Fin (q+1) → GEO12.Tangent M (f x) :=
    fun x => Fin.cons (A x (speed x)) (((B x).comp L.toLinearMap) ∘ b)
  have ht x := independent_tail (A x) ((B x).comp L.toLinearMap) (speed x) (speed_ne x)
    b (hl x)
  have cv (d : D) : Continuous (fun x => (⟨f x,B x d⟩ : TangentBundle M.model M)) :=
    curve_velocity (J := M.model) H (fun x => (hs x).self_of_nhds) d
  have c (i : Fin (q+1)) : Continuous (fun x => (⟨f x,v x i⟩ : TangentBundle M.model M)) := by
    cases i using Fin.cases with
    | zero =>
      simp only [v,Fin.cons_zero]
      exact (sf.continuous_tangentMap (by simp)).comp speed_cont
    | succ j =>
      simp only [v,Fin.cons_succ]
      exact cv (L (b j))
  let e : Fin M.dim ≃ Fin (q+1+1) := finCongr (by omega)
  obtain ⟨g,sg,hg⟩ := positive_completion (M := M) o f sf.continuous e v B c cv
    (fun x => (ht x).1) hv
  have avoid (x : S 1) (u : V 1) (w : V q) :
      A x u + B x (L w + g x) ≠ 0 := by
    intro he
    apply hg x
    have eq : B x (g x) = -(A x u + B x (L w)) := by
      rw [map_add,← add_assoc] at he
      exact eq_neg_of_add_eq_zero_right he
    rw [eq]
    exact Submodule.neg_mem _ ((ht x).2 u w)
  let j : V (q+1) ≃L[ℝ] V q × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [V,Module.finrank_prod])
  let p := (ContinuousLinearMap.fst ℝ (V q) ℝ).comp j.toContinuousLinearMap
  let r := (ContinuousLinearMap.snd ℝ (V q) ℝ).comp j.toContinuousLinearMap
  let U := ContinuousLinearMap.smulRightL ℝ (V (q+1)) D r
  let J := fun x => L.comp p + U (g x)
  refine ⟨J,contMDiff_const.add (U.contDiff.contMDiff.comp sg),?_⟩
  intro x
  let T := (A x).coprod ((B x).comp (J x).toLinearMap)
  change Injective T
  rw [← LinearMap.ker_eq_bot,eq_bot_iff]
  rintro ⟨u,w⟩ h
  obtain ⟨hu,hw,hr⟩ := add_column (M := M) H hl (v := g x) x (avoid x) u
    (j w).1 (j w).2 h
  exact Prod.ext hu (j.injective ((Prod.ext hw hr).trans (map_zero j).symm))

theorem reduceLoops : killLoops := reduce_of_frames selectFrame
end IndexGeometry.TOP08.Surgery.Reduction
