import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ColumnRange
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ConnectedLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BStiefelConn
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointTopology.Bundles.Stages P202Specs.Topology
open scoped unitInterval InnerProductSpace
open Topology Filter P202.Cellular JointTopology.Homotopy HSphereConn.Spec
namespace IndexGeometry.TOP08.Columns
open TOP05
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {n b : ℕ} {X : Type} [TopologicalSpace X]

theorem prove_stiefel : stiefel := by
  intro a b h
  cases b with
  | zero => exact first _ _ _
  | succ b => exact (prove_realStages a b h).2

open Submodule
open scoped RealInnerProductSpace
private def reflH (v : E n) := (ℝ ∙ v)ᗮ.reflection

private lemma refl_cont {u w : X → E n} {x : X} (hu : ContinuousAt u x)
    (hw : ContinuousAt w x) (h : u x ≠ 0) :
    ContinuousAt (fun z => reflH (u z) (w z)) x := by
  simp only [reflH, reflection_orthogonal_apply, reflection_singleton_apply, RCLike.ofReal_real_eq_id,
    id_eq]
  exact ((((hu.inner hw).div (hu.norm.pow 2) (pow_ne_zero _ (norm_ne_zero_iff.mpr h))).smul
    hu |>.const_smul (2 : ℕ)).sub hw).neg

private def rotate (u v : E n) := (reflH u).trans (reflH (u+v))

private lemma rotate_self (u w : E n) : rotate u u w = w := by
  have e : ℝ ∙ (u+u) = ℝ ∙ u := by
    rw [← two_smul ℝ, span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℝ) ≠ 0))]
  simp only [rotate, LinearIsometryEquiv.trans_apply, reflH,e, reflection_reflection]

private lemma rotate_to {u v : E n} (h : ‖u‖ = ‖v‖) : rotate u v u = v := by
  have e := reflection_sub (v := u) (w := -v) (by rwa [norm_neg])
  rw [sub_neg_eq_add] at e
  simp only [rotate,LinearIsometryEquiv.trans_apply,reflH,
    reflection_orthogonalComplement_singleton_eq_neg,map_neg,e,neg_neg]

private lemma rotate_fix {u v w : E n} (h : ⟪w,u⟫ = 0) (k : ⟪w,v⟫ = 0) :
    rotate u v w = w := by
  unfold rotate
  have e : reflH u w = w := reflection_mem_subspace_eq_self
    (mem_orthogonal_singleton_iff_inner_left.mpr h)
  rw [LinearIsometryEquiv.trans_apply,e]
  exact reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_left.mpr
    (by rw [inner_add_right,h,k,add_zero]))

private def oneO (n : ℕ) : Orth n := LinearIsometryEquiv.refl ℝ (E n)

-- Correct one column at a time by paired hyperplane reflections.
-- Only continuity near equal frames is needed.
private lemma align (n b : ℕ) :
    ∃ R : V ℝ n b × V ℝ n b → Orth n,
      (∀ a w, iso (R (a,a)) w = w) ∧
      (∀ p i, iso (R p) (p.1.val i) = p.2.val i) ∧
      ∀ a, ∀ᶠ p in 𝓝 (a,a), ContinuousAt (op ∘ R) p := by
  induction b with
  | zero => exact ⟨fun _ => oneO n,fun _ _ => rfl, fun _ i => Fin.elim0 i,
      fun _ => Eventually.of_forall fun _ => continuousAt_const⟩
  | succ b ih =>
    obtain ⟨R,hR,eR,cR⟩ := ih
    let d (p : V ℝ n (b+1) × V ℝ n (b+1)) := (drop p.1,drop p.2)
    have cd : Continuous d := (drop.continuous.comp continuous_fst).prodMk
      (drop.continuous.comp continuous_snd)
    let u p := iso (R (d p)) (last p.1)
    let v (p : V ℝ n (b+1) × V ℝ n (b+1)) := last p.2
    have cv : Continuous v := last_cont.comp continuous_snd
    have hu p : ‖u p‖ = 1 := (iso _).norm_map _ |>.trans (last_mem _).1
    have cu p (h : ContinuousAt (op ∘ R) (d p)) : ContinuousAt u p :=
      (h.comp cd.continuousAt).clm_apply (last_cont.comp continuous_fst).continuousAt
    refine ⟨fun p => (iso (R (d p))).trans (rotate (u p) (v p)),?_,?_,?_⟩
    · intro a w
      change rotate (iso (R (drop a,drop a)) (last a)) (last a)
        (iso (R (drop a,drop a)) w) = w
      rw [hR,hR,rotate_self]
    · intro p i
      change rotate (u p) (v p) (iso (R (d p)) _) = _
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact rotate_to ((hu p).trans (last_mem p.2).1.symm)
      change rotate _ _ (iso (R (d p)) ((drop p.1).val j)) = (drop p.2).val j
      rw [show iso (R (d p)) ((drop p.1).val j) = (drop p.2).val j from eR (d p) j]
      apply rotate_fix _ ((last_mem p.2).2 j)
      rw [← show iso (R (d p)) ((drop p.1).val j) = (drop p.2).val j from eR (d p) j]
      unfold u
      rw [LinearIsometryEquiv.inner_map_map]
      exact (last_mem p.1).2 j
    · intro a
      have h : u (a,a) = v (a,a) := hR (drop a) _
      have ne : u (a,a) + v (a,a) ≠ 0 := by
        rw [← h, ← two_smul ℝ]
        exact smul_ne_zero (by norm_num) (norm_ne_zero_iff.mp (by rw [hu]; norm_num))
      have ce := (cR (drop a)).filter_mono (cd.continuousAt (x := (a,a)))
      filter_upwards [ce, ((cu _ ce.self_of_nhds).add cv.continuousAt).eventually_ne ne]
        with p hp hn
      apply continuousAt_clm_apply.mpr
      intro w
      have c : ContinuousAt (fun z => iso (R (d z)) w) p :=
        (hp.comp cd.continuousAt).clm_apply (continuousAt_const (y := w))
      have l := refl_cont (cu p hp) c (norm_ne_zero_iff.mp (by rw [hu]; norm_num))
      change ContinuousAt (fun z => reflH (u z + v z) (reflH (u z) (iso (R (d z)) w))) p
      exact refl_cont (u := fun z => u z + v z) (w := fun z => reflH (u z) (iso (R (d z)) w)) ((cu p hp).add cv.continuousAt) l hn

-- Compactness gives a single subdivision for all x. On each subinterval
-- use the clamped time parameter, so that the factors multiply continuously.
private theorem move [CompactSpace X] {a v : C(X,V ℝ n b)} {A : Set X}
    (h : a.HomotopicRel v A) :
    ∃ T : C(I × X, Orth n), (∀ x w, iso (T (0,x)) w = w) ∧
      (∀ t x, x ∈ A → ∀ w, iso (T (t,x)) w = w) ∧
      ∀ x i, iso (T (1,x)) ((a x).val i) = (v x).val i := by
  obtain ⟨H⟩ := h
  obtain ⟨R,diag,act,reg⟩ := align n b
  let U := interior {p | ContinuousAt (op ∘ R) p}
  let q (p : (I × I) × X) := (H (p.1.1,p.2), H (p.1.2,p.2))
  have cq : Continuous q := (H.continuous.comp
    (continuous_fst.fst.prodMk continuous_snd)).prodMk
    (H.continuous.comp (continuous_fst.snd.prodMk continuous_snd))
  have around (t : I) : ∃ W : Set I, IsOpen W ∧ t ∈ W ∧
      ∀ s ∈ W, ∀ r ∈ W, ∀ x, q ((s,r),x) ∈ U := by
    obtain ⟨u,w,hu,_,hs,hw,sub⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (t,t))) (isCompact_univ (X := X))
      ((show IsOpen U from isOpen_interior).preimage cq)
      (by
        rintro ⟨p,x⟩ ⟨hp,_⟩
        change p = (t,t) at hp
        subst p
        exact mem_interior_iff_mem_nhds.mpr (reg _))
    obtain ⟨S,hS,T,hT,st⟩ := mem_nhds_prod_iff.mp
      (hu.mem_nhds (hs (Set.mem_singleton _)))
    obtain ⟨W,e,o,m⟩ := mem_nhds_iff.mp (inter_mem hS hT)
    exact ⟨W,o,m,fun s h r k x => sub ⟨st ⟨(e h).1,(e k).2⟩,hw (Set.mem_univ x)⟩⟩
  choose W ho hm hw using around
  obtain ⟨t,h0,mono,⟨N,hN⟩,cov⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    ho (fun x _ => Set.mem_iUnion.mpr ⟨x,hm x⟩)
  have step (m : ℕ) : ∃ T : C(I × X,Orth n), (∀ x w, iso (T (0,x)) w = w) ∧
      (∀ t x, x ∈ A → ∀ w, iso (T (t,x)) w = w) ∧
      ∀ x i, iso (T (1,x)) ((a x).val i) = (H (t m,x)).val i := by
    induction m with
    | zero =>
      refine ⟨ContinuousMap.const _ (oneO n),fun _ _ => rfl,fun _ _ _ _ => rfl,?_⟩
      intro x i
      rw [h0,H.apply_zero]
      rfl
    | succ m ih =>
      obtain ⟨T,z,f,e⟩ := ih
      obtain ⟨i,hi⟩ := cov m
      have le := mono (Nat.le_succ m)
      let s (r : I) := max (t m) (min r (t (m+1)))
      have cs : Continuous s := continuous_const.max (continuous_id.min continuous_const)
      let g (p : I × X) := q ((t m,s p.1),p.2)
      have cg : Continuous g := cq.comp
        ((continuous_const.prodMk (cs.comp continuous_fst)).prodMk continuous_snd)
      have cr : Continuous (op ∘ R ∘ g) := continuous_iff_continuousAt.mpr fun p =>
        (show ContinuousAt (op ∘ R) (g p) from interior_subset
          (hw i _ (hi ⟨le_rfl,le⟩) _ (hi ⟨le_max_left _ _,
            max_le le (min_le_right _ _)⟩) p.2)).comp cg.continuousAt
      let L (p : I × X) : Orth n := (iso (T p)).trans (iso (R (g p)))
      have ct : Continuous (op ∘ T) := continuous_induced_rng.mp T.continuous
      have cl : Continuous L := continuous_induced_rng.mpr (cr.clm_comp ct)
      refine ⟨⟨L,cl⟩,?_,?_,?_⟩
      · intro x w
        change iso (R (H (t m,x),H (t m ⊔ ((0 : I) ⊓ t (m+1)),x))) (iso (T (0,x)) w) = w
        rw [inf_eq_left.mpr (show (0 : I) ≤ _ from bot_le),max_eq_left (show (0 : I) ≤ t m from bot_le),diag,z]
      · intro r x hx w
        change iso (R (H (t m,x),H (s r,x))) (iso (T (r,x)) w) = w
        rw [H.eq_fst _ hx,H.eq_fst _ hx,diag,f _ _ hx]
      · intro x j
        change iso (R (H (t m,x),H (s 1,x))) (iso (T (1,x)) _) = _
        have es : s 1 = t (m+1) := by unfold s; rw [min_eq_right (show _ ≤ (1 : I) from le_top),max_eq_right le]
        rw [es,e]
        exact act (H (t m,x),H (t (m+1),x)) j
  obtain ⟨T,z,f,e⟩ := step N
  refine ⟨T,z,f,fun x i => ?_⟩
  rw [e,hN N le_rfl,H.apply_one]
open JointTopology HCG HReplacements JointGeometry.Spectra.Specs
open private reflect from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ConnectedLift
open Spaces

-- The homotopy fiber of the constant map to a point is the frame space.
private theorem nullRel [CWStructure X] (A : Subcomplex X) (hb : b ≤ n)
    (dim : ∀ d, Nonempty (Cell X d) → d < n-b)
    (a : C(X,V ℝ n b)) (v : V ℝ n b) (ha : ∀ x ∈ A.carrier, a x = v) :
    a.HomotopicRel (ContinuousMap.const X v) A.carrier := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    have he : a = ContinuousMap.const X v := ContinuousMap.ext (fun x => isEmptyElim x)
    rw [he]
    exact ContinuousMap.HomotopicRel.refl _
  | inr h =>
    obtain ⟨x⟩ := h
    have hx : x ∈ ⋃ d, ⋃ c : Cell X d, openCell X d c := by
      rw [CWStructure.cover]; trivial
    obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hx
    obtain ⟨c,_⟩ := Set.mem_iUnion.mp hd
    have hd := dim d ⟨c⟩
    let B := based (V ℝ n b) v
    let U := based Unit ()
    let p : Spaces.Maps B U := ⟨ContinuousMap.const _ (),rfl⟩
    have hc : Spaces.connectedMap (n-b) p := by
      intro y
      let F := {z : V ℝ n b × C(I,Unit) // z.2 0 = () ∧ z.2 1 = y}
      let e : K F ≃ₜ V ℝ n b :=
        { toFun := fun z => (forgetK z).val.1
          invFun := fun w => forgetK.symm ⟨(w,ContinuousMap.const _ ()),rfl,Subsingleton.elim _ _⟩
          left_inv := fun z => by
            apply forgetK.injective
            exact Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
          right_inv := fun _ => rfl
          continuous_toFun := (continuous_subtype_val.comp continuous_forgetK).fst
          continuous_invFun := HCGMaps.liftContinuous
            ((continuous_id.prodMk continuous_const).subtype_mk _) }
      have l := transfer e (prove_stiefel n b hb)
      refine ⟨fun _ => l.1, fun _ => l.2.1 (by omega),?_⟩
      rintro (_|m) hm hk z
      · omega
      exact ⟨fun i j => MulOpposite.op_injective
        ((l.2.2 m (by omega) z).elim (MulOpposite.op i) (MulOpposite.op j))⟩
    have hB : IsCGWH B := by
      change UCompactlyGeneratedSpace.{0} (V ℝ n b) ∧ WeakHausdorff (V ℝ n b)
      exact ⟨inferInstance,weakHausdorff_of_t2⟩
    have hU : IsCGWH U := by
      change UCompactlyGeneratedSpace.{0} Unit ∧ WeakHausdorff Unit
      exact ⟨inferInstance,weakHausdorff_of_t2⟩
    apply reflect p hB hU A
      (.inr ⟨n-b,hc,n-b-1,by omega,fun i h => by have := dim i h; omega⟩)
      (fun {z} hz => ha z hz)
    exact ContinuousMap.HomotopicRel.refl _

private theorem positive (g : I → Orth n) (h : Continuous g) (hz : 0 < (op (g 0)).det)
    (t : I) : 0 < (op (g t)).det := by
  have c : Continuous (fun t => (op (g t)).det) :=
    ContinuousLinearMap.continuous_det.comp (show Continuous (op ∘ g) from continuous_induced_rng.mp h)
  by_contra! hn
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc' (show (0 : I) ≤ t from bot_le)
    c.continuousOn ⟨hn,hz.le⟩
  exact (iso (g s)).toLinearEquiv.isUnit_det'.ne_zero hs

theorem prove_relative : relative := by
  intro n b hb X _ _ _ A dim a v ha
  obtain ⟨T,z,f,e⟩ := move (nullRel A hb dim a v ha)
  have ct : Continuous (op ∘ T) := continuous_induced_rng.mp T.continuous
  refine ⟨T,z,?_,f,e,?_⟩
  · intro t x
    apply positive (fun r => T (r,x)) (T.continuous.comp (continuous_id.prodMk continuous_const)) _ t
    have he : op (T (0,x)) = ContinuousLinearMap.id ℝ (E n) := ContinuousLinearMap.ext (z x)
    rw [he]
    change 0 < LinearMap.det (LinearMap.id : E n →ₗ[ℝ] E n)
    simp
  intro D l cl hl
  have cp : Continuous D.proj := continuous_sigma_iff.mpr fun i =>
    continuous_subtype_val.comp (FiberBundle.continuous_proj (D.part i).F (D.part i).E)
  refine ⟨(ct.comp (continuous_fst.prodMk (cp.comp continuous_snd))).clm_apply
    (cl.comp continuous_snd),fun x => ⟨(iso _).injective.comp (hl x).1,?_⟩⟩
  let L := iso (T (1,x))
  have iff (w : E n) : L w ∈ perp v ↔ w ∈ perp (a x) := by
    unfold perp
    simp only [Set.mem_ofPred_eq]
    apply forall_congr'
    intro i
    rw [← show L ((a x).val i) = v.val i from e x i,L.inner_map_map]
  ext w
  obtain ⟨y,rfl⟩ := L.surjective w
  rw [iff,← (hl x).2]
  exact ⟨fun ⟨u,h⟩ => ⟨u,L.injective h⟩, fun ⟨u,h⟩ => ⟨u, congrArg L h⟩⟩

private theorem cubeNull {r j : ℕ} (h : j < r) (v : V ℝ (r+1) 1)
    (a : C(UnitCube j,V ℝ (r+1) 1)) (ha : ∀ z ∈ CubeBoundary j, a z = v) :
    a.HomotopicRel (ContinuousMap.const _ v) (CubeBoundary j) := by
  have hc := prove_stiefel (r+1) 1 (by omega)
  cases j with
  | zero =>
    let := hc.2.1 (by omega)
    let z : UnitCube 0 := fun _ => 0
    obtain ⟨p⟩ := PathConnectedSpace.joined (a z) v
    exact ⟨{ toFun := fun q => p q.1
             continuous_toFun := p.continuous.comp continuous_fst
             map_zero_left := fun y => p.source.trans (congrArg a (Subsingleton.elim z y))
             map_one_left := fun _ => p.target
             prop' := fun _ _ ⟨i,_⟩ => Fin.elim0 i }⟩
  | succ j =>
    let l : CubeMap (j+1) v := ⟨a,ha⟩
    exact (P202.Topology.higherClassEquality _ _ _ l GenLoop.const).mp
      ((hc.2.2 j (by omega) v).elim _ _)

variable {r j : ℕ} {o : Bool} {v : V ℝ (r+1) 1}

-- Straighten the last column relative to all cube faces. This also works
-- for a homotopy cube with different prescribed maps on its two ends.
private theorem reduceCube (h : j < r) (g : C(UnitCube j,GroupSpace (r+1) o))
    (hg : ∀ z ∈ CubeBoundary j, iso (g z).val (v.val 0) = v.val 0) :
    ∃ k : C(UnitCube j,Fix o v),
      (∀ z ∈ CubeBoundary j, (k z).val = g z) ∧
      g.HomotopicRel ((⟨Subtype.val,continuous_subtype_val⟩ : C(Fix o v,GroupSpace (r+1) o)).comp
        k) (CubeBoundary j) := by
  have cg : Continuous (fun z => op (g z).val) :=
    (continuous_induced_rng (f := op) (g := fun z => (g z).val)).mp (continuous_subtype_val.comp g.continuous)
  let a : C(UnitCube j,V ℝ (r+1) 1) :=
    ⟨fun z => ⟨fun i => iso (g z).val (v.val i),
      v.property.comp_linearIsometry (iso (g z).val).toLinearIsometry⟩,
      (continuous_pi fun i => cg.clm_apply (continuous_const (y := v.val i))).subtype_mk _⟩
  have ha (z) (hz : z ∈ CubeBoundary j) : a z = v := by
    apply Subtype.ext
    funext i
    rw [Subsingleton.elim i 0]
    exact hg z hz
  obtain ⟨T,zero,fix,lastEq⟩ := move (cubeNull h v a ha)
  let L (p : I × UnitCube j) : Orth (r+1) :=
    (iso (g p.2).val).trans (iso (T p))
  have cL : Continuous L := continuous_induced_rng.mpr
    ((show Continuous (op ∘ T) from continuous_induced_rng.mp T.continuous).clm_comp
      (cg.comp continuous_snd))
  have eqL (t : I) (z : UnitCube j) (e : ∀ w, iso (T (t,z)) w = w) :
      L (t,z) = (g z).val :=
    LinearIsometryEquiv.ext fun w => e _
  let G : C(I × UnitCube j,GroupSpace (r+1) o) :=
    ⟨fun p => ⟨L p,fun ho => positive (fun t => L (t,p.2))
      (cL.comp (continuous_id.prodMk continuous_const))
      (by rw [eqL _ _ (zero _)]; exact (g p.2).property ho) p.1⟩,cL.subtype_mk _⟩
  let k : C(UnitCube j,Fix o v) := ⟨fun z => ⟨G (1,z),lastEq z 0⟩,
    (G.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have fx (t : I) z (hz : z ∈ CubeBoundary j) : G (t,z) = g z :=
    Subtype.ext (eqL _ _ (fix t z hz))
  exact ⟨k,fx 1,⟨{
                    toFun := G
                    continuous_toFun := G.continuous
                    map_zero_left := fun z => Subtype.ext (eqL _ _ (zero z))
                    map_one_left := fun _ => rfl
                    prop' := fx }⟩⟩

private theorem onto (x : Fix o v) (h : j < r) :
    Function.Surjective (induced x j) := by
  intro y
  induction y using Quotient.inductionOn with
  | _ g =>
    have hg (z) (hz : z ∈ CubeBoundary j) : g.val z = x.val := g.property z hz
    obtain ⟨k,ek,hk⟩ := reduceCube (v := v) h g.val (fun z hz => by rw [hg z hz]; exact x.property)
    let l : CubeMap j x := ⟨k, fun z hz => Subtype.ext ((ek z hz).trans (hg z hz))⟩
    exact ⟨Quotient.mk _ l,Quotient.sound (show GenLoop.Homotopic (cubeMap (inclusion x) l) g
      from hk.symm)⟩

private theorem inj (x : Fix o v) (h : j+1 < r) :
    Function.Injective (induced x j) := by
  intro y z
  induction y using Quotient.inductionOn with
  | _ a =>
    induction z using Quotient.inductionOn with
    | _ b =>
      intro he
      obtain ⟨H⟩ : GenLoop.Homotopic (cubeMap (inclusion x) a) (cubeMap (inclusion x) b) :=
        Quotient.exact he
      let d (p : UnitCube (j+1)) : I × UnitCube j := (p 0,fun i => p i.succ)
      let c (p : I × UnitCube j) : UnitCube (j+1) := Fin.cons p.1 p.2
      have cc : Continuous c := Continuous.finCons (A := fun _ : Fin (j+1) => I)
        continuous_fst continuous_snd
      have dc (p) : d (c p) = p := by
        apply Prod.ext
        · simp [d,c]
        · funext i
          simp [d,c]
      let f : C(UnitCube (j+1),GroupSpace (r+1) o) :=
        ⟨fun p => H (d p), H.continuous.comp ((continuous_apply 0).prodMk
          (continuous_pi fun i => continuous_apply i.succ))⟩
      have edge (p : UnitCube (j+1)) (hp : p ∈ CubeBoundary (j+1)) :
          iso (f p).val (v.val 0) = v.val 0 := by
        change iso (H (p 0,(d p).2)).val _ = _
        obtain ⟨i,hi⟩ := hp
        cases i using Fin.cases with
        | zero =>
          rcases hi with e|e
          · rw [e,H.apply_zero]; exact (a.val _).property
          · rw [e,H.apply_one]; exact (b.val _).property
        | succ i =>
          rw [H.eq_fst _ (show (d p).2 ∈ CubeBoundary j from ⟨i,hi⟩)]
          exact (a.val _).property
      obtain ⟨k,ek,_⟩ := reduceCube (v := v) h f edge
      have border (t : I) (w : UnitCube j) (hw : c (t,w) ∈ CubeBoundary (j+1)) :
          (k (c (t,w))).val = H (t,w) := by
        rw [ek _ hw]
        exact congrArg H (dc _)
      apply Quotient.sound
      show GenLoop.Homotopic a b
      refine ⟨{ toFun := fun p => k (c p)
                continuous_toFun := k.continuous.comp cc
                map_zero_left := fun w => Subtype.ext ?_
                map_one_left := fun w => Subtype.ext ?_
                prop' := fun t w hw => Subtype.ext ?_ }⟩
      · rw [border _ _ ⟨0,Or.inl (Fin.cons_zero _ _)⟩,H.apply_zero]; rfl
      · rw [border _ _ ⟨0,Or.inr (Fin.cons_zero _ _)⟩,H.apply_one]; rfl
      · change (k (c (t,w))).val = (a.val w).val
        rw [border _ _ _,H.eq_fst _ hw]
        · rfl
        obtain ⟨i,hi⟩ := hw
        exact ⟨i.succ,by simpa [c] using hi⟩

theorem prove_stability : stability := by
  intro r o v x j
  exact ⟨fun h => ⟨inj x h,onto x (by omega)⟩,fun h => onto x (by omega)⟩

/-- The fixed target of the descended frame has the standard rank. In particular
for a single last column this identifies its perpendicular plane with ℝ^r. -/
theorem perpendicularCoordinates (a : V ℝ n b) :
    ∃ W : Submodule ℝ (E n), (W : Set (E n)) = perp a ∧
      Nonempty (W ≃ₗᵢ[ℝ] E (n-b)) := by
  let U := Submodule.span ℝ (Set.range a.val)
  have rank := U.finrank_add_finrank_orthogonal
  change Module.finrank ℝ U + Module.finrank ℝ Uᗮ = Module.finrank ℝ (E n) at rank
  have hU : Module.finrank ℝ U = b := by
    rw [show U = Submodule.span ℝ (Set.range a.val) from rfl,
      finrank_span_eq_card a.property.linearIndependent,Fintype.card_fin]
  have hE : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  rw [hU,hE] at rank
  have eq : Module.finrank ℝ Uᗮ = n-b := by omega
  refine ⟨Uᗮ,?_,⟨((stdOrthonormalBasis ℝ Uᗮ).reindex (finCongr eq)).repr⟩⟩
  ext w
  constructor
  · exact fun hw i => inner_right_of_mem_orthogonal (subset_span (Set.mem_range_self i)) hw
  intro hw y hy
  induction hy using Submodule.span_induction with
  | mem z hz => obtain ⟨i,rfl⟩ := hz; exact hw i
  | zero => simp
  | add x y _ _ hx hy => simp [inner_add_left,hx,hy]
  | smul r x _ hx => simp [inner_smul_left,hx]

end IndexGeometry.TOP08.Columns
