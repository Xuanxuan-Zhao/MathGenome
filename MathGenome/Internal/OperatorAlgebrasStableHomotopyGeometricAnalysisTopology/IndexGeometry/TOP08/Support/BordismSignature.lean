import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SmoothPD
import Mathlib.LinearAlgebra.TensorProduct.Basis
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Subdivision
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BordismSignature
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Signature
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct

noncomputable section
namespace IndexGeometry.TOP08.Bordism
open DualCells P202Specs.SingularChains Module P202Specs.AlexanderWhitney
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {K : Type} [Field K] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {n : ℕ} {w : ZChain X (n+n)}

lemma cl_rep (a : H K X n) : cl (rep K X n a) = a :=
  LinearMap.congr_fun ((cob K X n).mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (cob K X n).mkQ_surjective)).choose_spec a

lemma cl_zero (a : Z K X n) : cl a = 0 ↔ a ∈ cob K X n :=
  Submodule.Quotient.mk_eq_zero _

def Good (K : Type) [Field K] (w : ZChain X (n+n)) : Prop :=
  (∀ a b : Z K X n, pairing w a.val b.val = pairing w b.val a.val) ∧
  ∀ a : Z K X n, (∀ b : Z K X n, pairing w a.val b.val = 0) ↔ cl a = 0

lemma Good.congr (h : Good K w) (a b c : Z K X n) (e : cl a = cl b) :
    pairing w a.val c.val = pairing w b.val c.val := by
  have he : cl (a-b) = 0 := by rw [cl,map_sub]; exact sub_eq_zero.mpr e
  have hz := (h.2 _).mpr he c
  change raw K w (a.val-b.val) c.val = 0 at hz
  rw [map_sub,LinearMap.sub_apply] at hz
  exact sub_eq_zero.mp hz

lemma Good.realizes (h : Good K w) : realizes K w := by
  intro a b
  exact (h.congr _ a _ (cl_rep _)).trans ((h.1 _ _).trans
    ((h.congr _ b _ (cl_rep _)).trans (h.1 b a)))

lemma Good.symm (h : Good K w) : (form K w).IsSymm :=
  ⟨fun a b => h.1 (rep K X n a) (rep K X n b)⟩

lemma Good.sep (h : Good K w) (a : H K X n) (ha : ∀ b, form K w a b = 0) : a = 0 := by
  rw [← cl_rep a]
  apply (h.2 _).mp
  intro b
  rw [← h.realizes,cl_rep,ha]

def sample (K : Type) [Field K] (w : ZChain X (n+n)) :
    Z K X n →ₗ[K] (↥w.support → K) where
  toFun a s := a.val (front (p := n) (q := n) rfl s.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma Good.sample_zero (h : Good K w) (a : Z K X n) (ha : sample K w a = 0) : cl a = 0 := by
  apply (h.2 a).mp
  intro b
  apply Finset.sum_eq_zero
  intro s hs
  have he : a.val (front (p := n) (q := n) rfl s) = 0 := congrFun ha ⟨s,hs⟩
  dsimp only
  rw [he,zero_mul,smul_zero]

lemma Good.finite (h : Good K w) : FiniteDimensional K (H K X n) := by
  apply FiniteDimensional.of_injective ((sample K w).comp (rep K X n))
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  exact (cl_rep a).symm.trans (h.sample_zero _ ha)

abbrev liftC (a : C K X n) : P202Specs.CupProduct.Cochain K (TopCat.of X) n :=
  Finsupp.linearCombination K a

lemma lift_closed (a : Z K X n) :
    P202Specs.CupProduct.delta K (TopCat.of X) n (liftC a.val) = 0 := by
  apply (Finsupp.basisSingleOne : Basis _ K (S X (n+1) →₀ K)).ext
  intro s
  change liftC a.val (boundary K K (TopCat.of X) n (Finsupp.single s 1)) = 0
  rw [P202.SingularChains.boundary_single]
  simp only [map_sum,map_zsmul,liftC,Finsupp.linearCombination_single,one_smul]
  exact congrFun a.property s

def convertZ (K : Type) [Field K] (X : Type) [TopologicalSpace X] (n : ℕ) :
    ZChain X n →ₗ[ℤ] (S X n →₀ K) :=
  Finsupp.linearCombination ℤ (fun s => Finsupp.single s (1 : K))

lemma convert_boundary (z : ZChain X (n+1)) :
    boundary K K (TopCat.of X) n (convertZ K X _ z) =
      convertZ K X n (boundary ℤ ℤ (TopCat.of X) n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single s m =>
    rw [show Finsupp.single s m = m • Finsupp.single s (1 : ℤ) by simp]
    simp only [map_zsmul,convertZ,Finsupp.linearCombination_single,one_smul,
      P202.SingularChains.boundary_single,map_sum]

lemma cup_eval (a b : C K X n) :
    P202Specs.CupProduct.cup K (TopCat.of X) n n (liftC a) (liftC b) (convertZ K X _ w)
      = pairing w a b := by
  rw [convertZ,Finsupp.linearCombination_apply]
  simp only [Finsupp.sum,map_sum,map_zsmul,
    P202.CupProduct.cup_single,one_mul,liftC,Finsupp.linearCombination_single,one_smul]
  rfl

lemma sym_pair (hw : relCycle ∅ w) (hn : Even n) (a b : Z K X n) :
    pairing w a.val b.val = pairing w b.val a.val := by
  rw [← cup_eval, ← cup_eval]
  obtain ⟨D⟩ := P202.CupProduct.diagonalHomotopy K
  rcases n with _|n
  · rw [P202.CupProduct.cup_commutator_zero K D _ _ (lift_closed a) (lift_closed b)]
  let m := n+1+n
  have h := P202.CupProduct.cup_commutator_positive K D _ _ (lift_closed a) (lift_closed b) m rfl
  rw [P202.CupProduct.castCochain_rfl,P202.CupProduct.castCochain_rfl,
    (hn.mul_right _).neg_one_pow,one_smul] at h
  have hd : boundary ℤ ℤ (TopCat.of X) m w = 0 := by
    apply Finsupp.ext
    intro s
    exact ((FlagComparison.sup_iff _).mp hw) s (fun hs => hs (base m))
  apply sub_eq_zero.mp
  change (_ - _ : P202Specs.CupProduct.Cochain K (TopCat.of X) (m+1)) (convertZ K X _ w) = 0
  rw [h]
  simp only [P202Specs.CupProduct.delta,LinearMap.lcomp_apply,P202Specs.CupProduct.chainBoundary]
  erw [convert_boundary (n := m) (K := K) w,hd,map_zero]

abbrev const (K : Type) [Field K] (X : Type) [TopologicalSpace X] : LocalSpec.System X where
  F _ := K
  ab _ := inferInstance
  transport _ := AddEquiv.refl _
  refl _ _ := rfl
  comp _ _ _ := rfl

abbrev DChain (K : Type) [Field K] (X : Type) [TopologicalSpace X] (n : ℕ) :=
  DirectSum (S X n) (fun _ => K)

abbrev unitL (K : Type) [Field K] (s : S X n) :=
  DirectSum.lof K (S X n) (fun _ => K) s

def ev (a : C K X n) : DChain K X n →ₗ[K] K :=
  DirectSum.toModule K _ _ (fun s => LinearMap.mulRight K (a s))

lemma ev_unit (a : C K X n) (s : S X n) (x : K) : ev a (unitL K s x) = x * a s := by
  rw [ev,unitL,DirectSum.toModule_lof]
  rfl

lemma d_unit (s : S X (n+1)) (x : K) :
    d (const K X) n (unitL K s x) =
    ∑ i : Fin (n+2), (-1 : ℤ)^i.val • unitL K (face i s) x :=
  FlagComparison.d_incl (const K X) s x

lemma ev_d (b : C K X n) (y : DChain K X (n+1)) :
    ev b (d (const K X) n y) = ev (diff K X n b) y := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | add a c ha hc => simp only [map_add,ha,hc]
  | of s x =>
    change ev b (d (const K X) n (unitL K s x)) = ev _ (unitL K s x)
    rw [d_unit,ev_unit]
    simp [map_sum,ev_unit,diff,Finset.mul_sum,mul_left_comm]

def dLin (K : Type) [Field K] (X : Type) [TopologicalSpace X] (n : ℕ) :
    DChain K X (n+1) →ₗ[K] DChain K X n where
  toFun y := d (const K X) n y
  map_add' _ _ := map_add _ _ _
  map_smul' r y := by
    induction y using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [smul_add,map_add,ha,hb]
    | of s x =>
      change d (const K X) n (r • unitL K s x) = r • d (const K X) n (unitL K s x)
      rw [← map_smul,d_unit,d_unit,Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_comm]

lemma bounds_iff (y : DChain K X n) :
    bounds (const K X) ∅ y ↔ ∀ b : Z K X n, ev b.val y = 0 := by
  constructor
  · rintro ⟨x,hx⟩ b
    have he : y - d (const K X) n x = 0 := by
      ext s
      exact hx s (fun h => h (base n))
    rw [sub_eq_zero.mp he,ev_d,show diff K X n b.val = 0 from b.property]
    clear hx he
    induction x using DirectSum.induction_on with
    | zero => simp
    | add u v hu hv => rw [map_add,hu,hv,add_zero]
    | of s r => exact (ev_unit (0 : C K X (n+1)) s r).trans (mul_zero r)
  intro h
  suffices y ∈ LinearMap.range (dLin K X n) by
    obtain ⟨x,hx⟩ := this
    refine ⟨x,?_⟩
    change onSet (const K X) ∅ (y - dLin K X n x)
    rw [hx,sub_self]
    exact fun _ _ => rfl
  by_contra hn
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem hn
  let b : C K X n := fun s => f (unitL K s 1)
  have eb : ev b = f := by
    apply DirectSum.linearMap_ext
    intro i
    ext
    simp [ev,unitL,b]
  have hb : b ∈ Z K X n := by
    apply LinearMap.mem_ker.mpr
    funext s
    have hz : f (d (const K X) n (unitL K s 1)) = 0 := hk ⟨_,rfl⟩
    rw [← eb,ev_d,ev_unit,one_mul] at hz
    exact hz
  exact hf (eb ▸ h ⟨b,hb⟩)

lemma eval_cap (a b : C K X n) :
    ev b (cap (const K X) (p := n) (q := n) rfl a w) = pairing w a b := by
  unfold cap pairing
  rw [Finsupp.sum,Finsupp.sum,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_zsmul]
  exact congrArg (fun x => w s • x) (ev_unit b _ (a _))

lemma exact_iff (a : Z K X n) : exactCo (const K X) ∅ a.val ↔ cl a = 0 := by
  rw [cl_zero]
  cases n with
  | zero =>
    rw [cob, Submodule.mem_bot,← Subtype.val_inj]
    rfl
  | succ n =>
    constructor
    · rintro ⟨b,_,hb⟩
      exact ⟨b,hb⟩
    · rintro ⟨b,hb⟩
      exact ⟨b,fun s hs => False.elim (hs (base _)),hb⟩

lemma vanish_empty (a : C K X n) : vanishes (const K X) ∅ a :=
  fun _ h => False.elim (h (base _))

lemma radical (hw : relCycle ∅ w) (a : Z K X n) (ha : cl a = 0) (b : Z K X n) :
    pairing w a.val b.val = 0 := by
  rw [← eval_cap]
  exact (bounds_iff _).mp (FlagCap.cap_exact _ (Or.inl Set.Subset.rfl) rfl _
    ((exact_iff a).mpr ha) w hw) b

lemma closed_realizes (hw : relCycle ∅ w) (hn : Even n) : realizes K w := by
  have he (a b : Z K X n) : pairing w (rep K X n (cl a)).val b.val = pairing w a.val b.val := by
    have e : cl (rep K X n (cl a) - a) = 0 := by
      unfold cl
      rw [map_sub,sub_eq_zero]
      exact cl_rep _
    have h := radical hw _ e b
    change raw K w ((rep K X n (cl a)).val - a.val) b.val = 0 at h
    rw [map_sub,LinearMap.sub_apply] at h
    exact sub_eq_zero.mp h
  intro a b
  exact (he a _).trans ((sym_pair hw hn _ _).trans ((he b _).trans (sym_pair hw hn _ _)))

lemma good_of_pd (hw : relCycle ∅ w) (hn : Even n)
    (h : PDSpec.capDuality (X := TopCat.of X) (const K X) ∅ ∅ w) : Good K w := by
  refine ⟨sym_pair hw hn,fun a => ⟨fun ha => ?_,radical hw a⟩⟩
  apply (exact_iff a).mp
  have hh := ((h.1 n n rfl).1 a.val ⟨vanish_empty _,a.property⟩).2.mp
  apply (SmoothBoundaryOrientation.cobounds_iff _ _ _ _).mp
  apply hh
  rw [SmoothBoundaryOrientation.caps]
  apply (bounds_iff (cap (const K X) (p := n) (q := n) rfl a.val w)).mpr
  intro b
  rw [eval_cap,ha]

def pull (f : C(X,Y)) (a : C K Y n) : C K X n := fun s => a (post f s)

lemma diff_pull (f : C(X,Y)) (a : C K Y n) :
    diff K X n (pull f a) = pull f (diff K Y n a) := by
  funext s
  simp [diff,pull,post,P202.AlexanderWhitney.post_face]

def res (f : C(X,Y)) : Z K Y n →ₗ[K] Z K X n where
  toFun a := ⟨pull f a.val,by
    rw [LinearMap.mem_ker,diff_pull,show diff K Y n a.val = 0 from a.property]
    rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma natural (f : C(X,Y)) (a b : C K Y n) :
    pairing (SmoothPDSpec.push f _ w) a b = pairing w (pull f a) (pull f b) := by
  let L (U : Type) [TopologicalSpace U] (u v : C K U n) : ZChain U (n+n) →ₗ[ℤ] K :=
    Finsupp.linearCombination ℤ (fun s => u (front (q := n) rfl s) * v (back (p := n) rfl s))
  change L Y a b (SmoothPDSpec.push f _ w) = L X (pull f a) (pull f b) w
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | single s m =>
    have he : SmoothPDSpec.push f _ (Finsupp.single s m) = Finsupp.single (post f s) m :=
      Finsupp.mapDomain_single
    rw [he]
    simp only [L,Finsupp.linearCombination_single,pull,post,front,back,
      P202.AlexanderWhitney.post_interval]

variable {A : Set X}
abbrev inc (A : Set X) : C(A,X) := ⟨Subtype.val, continuous_subtype_val⟩

lemma lift_boundary (a : Z K A n) :
    ∃ c : C K X n, pull (inc A) c = a.val ∧ vanishes (const K X) A (diff K X n c) := by
  have hi : Function.Injective (post (inc A) (n := n)) :=
    P202.RelativeSingularChains.simplex_injective (FlagComparison.subPair A) n
  let c : C K X n := Function.extend (post (inc A)) a.val 0
  have e : pull (inc A) c = a.val := funext fun s => hi.extend_apply _ _ s
  refine ⟨c,e,?_⟩
  intro s hs
  obtain ⟨t,rfl⟩ := (P202.RelativeSingularChains.simplex_image
    (FlagComparison.subPair A) (n+1) s).mpr hs
  exact congrFun (show pull (inc A) (diff K X n c) = 0 by
    rw [← diff_pull,e]; exact a.property) t

lemma boundary_formula {z : ZChain X (n+n+1)} {w : ZChain A (n+n)}
    (he : FlagComparison.integralD X _ z = SmoothPDSpec.push (inc A) _ w)
    (c : C K X n) (b : Z K X n) :
    pairing w (pull (inc A) c) (res (inc A) b).val =
    ev b.val (cap (const K X) (p := n+1) (q := n) (by omega) (diff K X n c) z) := by
  change pairing w (pull (inc A) c) (pull (inc A) b.val) = _
  rw [← natural,← he,← eval_cap,← FlagCap.cap_boundary]
  rw [map_add,map_zsmul,ev_d,show diff K X n b.val = 0 from b.property]
  have ez : ev (0 : C K X (n+1)) = 0 := by
    apply DirectSum.linearMap_ext
    intro s
    ext
    simp [ev]
  rw [ez,LinearMap.zero_apply,smul_zero,add_zero]
  rfl

lemma im_res (a : Z K X n) : cl (res (inc A) a) ∈ image K A n :=
  ⟨a,_,rfl,fun _ => rfl⟩

lemma lagrangian {z : ZChain X (n+n+1)} {w : ZChain A (n+n)}
    (he : FlagComparison.integralD X _ z = SmoothPDSpec.push (inc A) _ w)
    (pd : PDSpec.capDuality (X := TopCat.of X) (const K X) A ∅ z)
    (h : Good K w) : (form K w).orthogonal (image K A n) = image K A n := by
  ext x
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro hx
    let a := rep K A n x
    obtain ⟨c,hc,hd⟩ := lift_boundary a
    have hz : bounds (const K X) ∅ (cap (const K X) (p := n+1) (q := n)
        (by omega) (diff K X n c) z) := by
      apply (bounds_iff _).mpr
      intro b
      rw [← boundary_formula he,hc,← h.realizes,h.symm.eq,cl_rep]
      exact hx _ (im_res b)
    have hh := ((pd.1 (n+1) n (by omega)).1 (diff K X n c)
      ⟨hd,FlagComparison.δ_squared (const K X) c⟩).2.mp
    rw [SmoothBoundaryOrientation.caps] at hh
    obtain ⟨u,hu,eu⟩ := hh hz
    have eu' : diff K X n u = diff K X n c := eu
    refine ⟨⟨c-u,LinearMap.mem_ker.mpr (by rw [map_sub,eu',sub_self])⟩,a,(cl_rep x).symm,?_⟩
    intro s
    change a.val s = c (post (inc A) s) - u (post (inc A) s)
    rw [hu _ (fun t => (eval s t).property),sub_zero]
    exact (congrFun hc s).symm
  · rintro ⟨a,b,rfl,hb⟩ _ ⟨u,v,rfl,hv⟩
    rw [h.symm.eq,h.realizes,show b.val = pull (inc A) a.val from funext hb,
      show v = res (inc A) u from Subtype.ext (funext hv),boundary_formula he,
      show diff K X n a.val = 0 from a.property,FlagCap.cap_zero,map_zero]

lemma Good.half (h : Good K w) (L : Submodule K (H K X n))
    (hl : (form K w).orthogonal L = L) : 2 * finrank K L = finrank K (H K X n) := by
  let := h.finite
  have ht : (form K w).orthogonal ⊤ = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ha
    apply h.sep
    intro b
    rw [h.symm.eq]
    exact ha b trivial
  have hd := LinearMap.BilinForm.finrank_add_finrank_orthogonal h.symm.isRefl L
  rw [hl,ht,inf_bot_eq,finrank_bot,add_zero] at hd
  rw [two_mul,hd]


section Coefficients
variable {L : Type} [Field L]

def coeff (f : K →+ L) (a : Z K X n) : Z L X n :=
  ⟨fun s => f (a.val s),by
    apply LinearMap.mem_ker.mpr
    funext s
    have h := congrArg f (show (∑ i : Fin (n+2), (-1 : ℤ)^i.val • a.val (face i s)) = 0
      from congrFun a.property s)
    rw [map_sum,map_zero] at h
    simp only [map_zsmul] at h
    exact h⟩

lemma coeff_zero (f : K →+ L) (a : Z K X n) (h : cl a = 0) : cl (coeff f a) = 0 := by
  rw [cl_zero] at h ⊢
  cases n with
  | zero =>
    rw [cob,Submodule.mem_bot] at h ⊢
    subst a
    exact Subtype.ext (funext fun _ => map_zero f)
  | succ n =>
    obtain ⟨b,hb⟩ := h
    refine ⟨fun s => f (b s),?_⟩
    change diff K X n b = a.val at hb
    change _ = fun s => f (a.val s)
    rw [← hb]
    funext s
    simp only [diff,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_zsmul]

abbrev castZ (a : Z ℚ X n) := coeff (Rat.castHom ℝ).toAddMonoidHom a

def changeQ (X : Type) [TopologicalSpace X] (n : ℕ) : H ℚ X n →ₗ[ℚ] H ℝ X n :=
  AddMonoidHom.toRatLinearMap {
    toFun := fun x => cl (castZ (rep ℚ X n x))
    map_zero' := by
      rw [map_zero]
      exact coeff_zero _ _ (map_zero _)
    map_add' := by
      intro x y
      rw [map_add]
      unfold cl
      rw [← map_add (cob ℝ X n).mkQ]
      exact congrArg _ (Subtype.ext (funext fun s => map_add (Rat.castHom ℝ) _ _)) }

lemma change_cl (a : Z ℚ X n) : changeQ X n (cl a) = cl (castZ a) := by
  have he : cl (rep ℚ X n (cl a) - a) = 0 := by
    rw [cl,map_sub,sub_eq_zero]; exact cl_rep _
  have h := coeff_zero (Rat.castHom ℝ).toAddMonoidHom _ he
  have e : castZ (rep ℚ X n (cl a) - a) = castZ (rep ℚ X n (cl a)) - castZ a :=
    Subtype.ext (funext fun s => map_sub (Rat.castHom ℝ) _ _)
  change cl (castZ _) = 0 at h
  rw [e,cl,map_sub,sub_eq_zero] at h
  exact h

abbrev extendQ (X : Type) [TopologicalSpace X] (n : ℕ) :=
  (changeQ X n).liftBaseChange ℝ

lemma change_form (hq : Good ℚ w) (hr : Good ℝ w) (a b : H ℚ X n) :
    form ℝ w (changeQ X n a) (changeQ X n b) = (form ℚ w a b : ℝ) := by
  obtain ⟨a,rfl⟩ := (cob ℚ X n).mkQ_surjective a
  obtain ⟨b,rfl⟩ := (cob ℚ X n).mkQ_surjective b
  change form ℝ w (changeQ X n (cl a)) (changeQ X n (cl b)) = (form ℚ w (cl a) (cl b) : ℝ)
  rw [change_cl,change_cl,hr.realizes,hq.realizes]
  simp [pairing,Finsupp.sum,castZ,coeff]

lemma extend_surj (h : Good ℝ w) : Function.Surjective (extendQ X n) := by
  let P := LinearMap.range (extendQ X n)
  suffices ∀ (s : Finset ↥w.support) (a : Z ℝ X n),
      (∀ i, i ∉ s → sample ℝ w a i = 0) → cl a ∈ P by
    intro x
    rw [← cl_rep x]
    exact this Finset.univ _ (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro a ha
    rw [h.sample_zero a (funext fun i => ha i (Finset.notMem_empty _))]
    exact P.zero_mem
  | @insert i s hi ih =>
    intro a ha
    by_cases he : sample ℝ w a i = 0
    · apply ih
      intro j hj
      by_cases e : j = i
      · exact e.symm ▸ he
      exact ha j (by simp [hj,e])
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ he
    let b := coeff f.toAddMonoidHom a
    let r := sample ℝ w a i
    have hb : cl (castZ b) ∈ P := by
      refine ⟨1 ⊗ₜ[ℚ] cl b,?_⟩
      rw [extendQ,LinearMap.liftBaseChange_one_tmul,change_cl]
    have hc : cl (a - r • castZ b) ∈ P := by
      apply ih
      intro j hj
      change sample ℝ w a j - r * (f (sample ℝ w a j) : ℝ) = 0
      by_cases e : j = i
      · rw [e,hf,Rat.cast_one,mul_one,sub_self]
      rw [ha j (by simp [hj,e]),map_zero,Rat.cast_zero,mul_zero,sub_zero]
    rw [cl,map_sub,map_smul] at hc
    exact (P.sub_mem_iff_left (P.smul_mem r hb)).mp hc

lemma Good.nd (h : Good K w) : (form K w).Nondegenerate :=
  ⟨h.sep,fun a ha => h.sep a fun b => (h.symm.eq _ _).trans (ha b)⟩

lemma extend_inj (hq : Good ℚ w) (hr : Good ℝ w) : Function.Injective (extendQ X n) := by
  let := hq.finite
  let b := finBasis ℚ (H ℚ X n)
  let c := b.baseChange ℝ
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h (i) : c.repr x i = 0 := by
    let v := ((form ℚ w).toDual hq.nd).symm (b.coord i)
    have hz := congrArg (form ℝ w (changeQ X n v)) hx
    rw [← c.sum_repr x,map_sum,map_sum,map_zero] at hz
    simpa [c,extendQ,change_form hq hr,v,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,apply_ite (Rat.cast : ℚ → ℝ),mul_ite] using hz
  apply c.repr.injective
  ext i
  rw [h,map_zero,Finsupp.zero_apply]

theorem comparison (hq : Good ℚ w) (hr : Good ℝ w) : compares w := by
  refine ⟨LinearEquiv.ofBijective (extendQ X n) ⟨extend_inj hq hr,extend_surj hr⟩,?_,?_⟩
  · intro a b hb
    change extendQ X n _ = _
    rw [extendQ,LinearMap.liftBaseChange_one_tmul,change_cl]
    exact congrArg cl (Subtype.ext (funext fun s => (hb s).symm))
  intro x y
  change form ℝ w (extendQ X n x) (extendQ X n y) = _
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz]
  | tmul r a =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add,hy,hz]
    | tmul s b =>
      simp [extendQ,change_form hq hr,Rat.smul_def,mul_comm,mul_assoc,mul_left_comm]

end Coefficients

section Ends
variable {T : Type} [TopologicalSpace T] {f : C(Y,X)} {g : C(T,X)}

lemma post_inj (hf : Topology.IsEmbedding f) : Function.Injective (post f (n := n)) := by
  intro s t e
  apply (simplexEquiv _ _).injective
  ext x
  apply hf.injective
  exact congrArg (fun u => eval u x) e

lemma post_lift (hf : Topology.IsEmbedding f) (s : S X n) (hs : inside (Set.range f) s) :
    ∃ t : S Y n, post f t = s := by
  choose a ha using hs
  have hc : Continuous a := hf.continuous_iff.mpr (by
    rw [show f ∘ a = eval s from funext ha]; exact (eval s).continuous)
  refine ⟨(simplexEquiv _ _).symm ⟨a,hc⟩,?_⟩
  apply (simplexEquiv _ _).injective
  unfold post postSimplex
  rw [P202.SingularChains.simplexEquiv_postcomp,Equiv.apply_symm_apply]
  exact ContinuousMap.ext ha

lemma covers (hf : Topology.IsEmbedding f) (hg : Topology.IsEmbedding g)
    (of' : IsOpen (Set.range f)) (og : IsOpen (Set.range g))
    (hd : Disjoint (Set.range f) (Set.range g)) (hu : Set.range f ∪ Set.range g = Set.univ)
    (s : S X n) : (∃ t, post f t = s) ∨ (∃ t, post g t = s) := by
  have e : (Set.range f)ᶜ = Set.range g := by
    ext x
    have hx : x ∈ Set.range f ∪ Set.range g := hu.symm ▸ Set.mem_univ x
    exact ⟨fun h => hx.resolve_left h,fun h k => Set.disjoint_left.mp hd k h⟩
  have hc : IsClopen (Set.range f) := ⟨isOpen_compl_iff.mp (by rw [e]; exact og),of'⟩
  rcases isClopen_iff.mp (hc.preimage (eval s).continuous) with h|h
  · right
    apply post_lift hg
    rw [← e]
    exact fun x hx => Set.notMem_empty x (h ▸ (show x ∈ eval s ⁻¹' Set.range f from hx))
  · left
    apply post_lift hf
    exact fun x => show x ∈ eval s ⁻¹' Set.range f by rw [h]; trivial

lemma glue (hf : Topology.IsEmbedding f) (hg : Topology.IsEmbedding g)
    (of' : IsOpen (Set.range f)) (og : IsOpen (Set.range g))
    (hd : Disjoint (Set.range f) (Set.range g)) (hu : Set.range f ∪ Set.range g = Set.univ)
    (a : Z K Y n) (b : Z K T n) : ∃ c : Z K X n, res f c = a ∧ res g c = b := by
  let c : C K X n := Function.extend (post f) a.val (Function.extend (post g) b.val 0)
  have ha : pull f c = a.val := funext fun s => (post_inj hf).extend_apply _ _ s
  have hb : pull g c = b.val := by
    funext s
    have hn : ¬ ∃ t, post f t = post g s := by
      rintro ⟨t,ht⟩
      exact Set.disjoint_left.mp hd (Set.mem_range_self (pt t) : f (pt t) ∈ Set.range f)
        ⟨pt s,congrArg (fun u => pt u) ht.symm⟩
    unfold pull c
    rw [Function.extend_apply' _ _ _ hn,(post_inj hg).extend_apply]
  have hc : c ∈ Z K X n := by
    apply LinearMap.mem_ker.mpr
    funext s
    rcases covers hf hg of' og hd hu s with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact congrFun (show pull f (diff K X n c) = 0 by
        rw [← diff_pull,ha]; exact a.property) t
    · exact congrFun (show pull g (diff K X n c) = 0 by
        rw [← diff_pull,hb]; exact b.property) t
  exact ⟨⟨c,hc⟩,Subtype.ext ha,Subtype.ext hb⟩

def restrictH (K : Type) [Field K] (f : C(Y,X)) (n : ℕ) : H K X n →ₗ[K] H K Y n :=
  (cob K Y n).mkQ.comp ((res f).comp (rep K X n))

lemma restrict_cl (f : C(Y,X)) (a : Z K X n) :
    restrictH K f n (cl a) = cl (res f a) := by
  have e : cl (rep K X n (cl a) - a) = 0 := by rw [cl,map_sub,sub_eq_zero]; exact cl_rep _
  have he : ∀ b : Z K X n, cl b = 0 → cl (res f b) = 0 := by
    intro b h
    rw [cl_zero] at h ⊢
    cases n with
    | zero => rw [cob,Submodule.mem_bot] at h ⊢; rw [h,map_zero]
    | succ n =>
      obtain ⟨c,hc⟩ := h
      change diff K X n c = b.val at hc
      exact ⟨pull f c,(diff_pull f c).trans (congrArg (pull f) hc)⟩
  have h := he _ e
  rw [map_sub,cl,map_sub,sub_eq_zero] at h
  exact h

lemma pairing_homologous {w' : ZChain X (n+n)} (he : relZero ∅ (w-w'))
    (a b : Z K X n) : pairing w a.val b.val = pairing w' a.val b.val := by
  have h := cap_homologous (const K X) (B := ∅) (Or.inl Set.Subset.rfl)
    (q := n) rfl a.val ⟨vanish_empty _,a.property⟩ w w' he
  have e := (bounds_iff _).mp h b
  rw [map_sub,eval_cap,eval_cap,sub_eq_zero] at e
  exact e

theorem signed (hw : Good ℝ w) (hn : Even n) : endsResult w := by
  intro Y T _ _ f g hf hg of' og hd hu u v hu' hv' he
  have ru : realizes ℝ u := closed_realizes hu'.1 hn
  have rv : realizes ℝ v := closed_realizes hv'.1 hn
  let F := (restrictH ℝ f n).prod (restrictH ℝ g n)
  let B := orthogonalSum (form ℝ u) (-form ℝ v)
  have hB (x y) : B (F x) (F y) = form ℝ w x y := by
    let a := rep ℝ X n x
    let b := rep ℝ X n y
    change form ℝ u (cl (res f a)) (cl (res f b)) + -(form ℝ v (cl (res g a)) (cl (res g b))) =
      pairing w a.val b.val
    rw [ru,rv,← sub_eq_add_neg,pairing_homologous he a b]
    let L : ZChain X (n+n) →ₗ[ℤ] ℝ := Finsupp.linearCombination ℤ
      (fun s => a.val (front (q := n) rfl s) * b.val (back (p := n) rfl s))
    exact (congrArg₂ (· - ·) (natural (w := u) f a.val b.val).symm
      (natural (w := v) g a.val b.val).symm).trans (map_sub L _ _).symm
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply hw.sep
    intro y
    rw [← hB,hx,map_zero,LinearMap.zero_apply]
  have hs : Function.Surjective F := by
    rintro ⟨x,y⟩
    obtain ⟨c,hc,kc⟩ := glue hf hg of' og hd hu (rep ℝ Y n x) (rep ℝ T n y)
    refine ⟨cl c,Prod.ext ?_ ?_⟩
    · exact (restrict_cl f c).trans (by rw [hc,cl_rep])
    · exact (restrict_cl g c).trans (by rw [kc,cl_rep])
  let := hw.finite
  let := FiniteDimensional.of_surjective F hs
  let := FiniteDimensional.of_surjective (LinearMap.fst ℝ (H ℝ Y n) (H ℝ T n))
    (fun x => ⟨(x,0),rfl⟩)
  let := FiniteDimensional.of_surjective (LinearMap.snd ℝ (H ℝ Y n) (H ℝ T n))
    (fun y => ⟨(0,y),rfl⟩)
  refine ⟨ru,rv,inferInstance,inferInstance,⟨LinearEquiv.ofBijective F ⟨hi,hs⟩,hB⟩,
    (signature_congr _ B (LinearEquiv.ofBijective F ⟨hi,hs⟩) hB).trans ?_⟩
  unfold B
  rw [signature_orthogonalSum,signature_neg,sub_eq_add_neg]

end Ends

open FlagComparison SmoothBoundaryOrientation

lemma toCycles {z : ZChain X n} (h : relCycle A z) :
    z ∈ PDSpec.cycles (X := TopCat.of X) A n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n => exact (support_iff A (integralD X n z)).mp h

lemma induced {z : PDSpec.cycles (X := TopCat.of X) A (n+1)}
    (h : PDSpec.boundaryOrientation.{0,0} (X := TopCat.of X) A (n+1) (PDSpec.cls z))
    (w : PDSpec.cycles (X := TopCat.of A) ∅ n)
    (he : integralD X n z.val = includeChain A n w.val) :
    PDSpec.orientedSpace.{0,0} (TopCat.of A) n (PDSpec.cls w) := by
  obtain ⟨_,⟨c,b,hc,rfl,hb⟩,hp⟩ := h
  have hd : integralD X n c.val = includeChain A n b.val := hb
  obtain ⟨t,ht⟩ := representative_difference c z hc
  obtain ⟨y,hy⟩ := include_lift ht
  have ey : b.val - w.val = integralD A n y := by
    apply (show Function.Injective (includeChain A n) from
      P202.RelativeSingularChains.inclusion_injective ℤ ℤ (subPair A) n)
    rw [map_sub,include_boundary,hy]
    change _ = integralD X n (c.val-z.val-integralD X (n+1) t)
    rw [map_sub,map_sub,integralD_squared,sub_zero,hd,he]
  have eb : PDSpec.cls b = PDSpec.cls w := by
    apply (Submodule.Quotient.eq _).mpr
    change LocalSpec.Singular.π (TopCat.of A) ∅ n (b.val-w.val) ∈
      LinearMap.range (LocalSpec.Singular.diff (TopCat.of A) ∅ n)
    rw [ey]
    refine ⟨LocalSpec.Singular.π (TopCat.of A) ∅ (n+1) y,?_⟩
    exact congrArg (fun g => ModuleCat.Hom.hom g y) ((P202Specs.RelativeSingularChains.projection
      (P202Specs.SingularChains.chainFunctor ℤ ℤ) ⟨TopCat.of A,∅⟩).comm (n+1) n)
  rw [← eb]
  exact hp

lemma smooth_pair (M : Geometry.Space) [CompactSpace M]
    (P : SimpleSpec.SmoothPair M (M.model.boundary M)) (d : ℕ) (e : M.dim = d) :
    ∀ z : PDSpec.cycles (X := TopCat.of M) (M.model.boundary M) d,
    fundamental (M.model.boundary M) z.val →
    PDSpec.orientedPair.{0,0} (X := TopCat.of M) (M.model.boundary M) d (PDSpec.cls z) := by
  subst d
  let := P.cw
  have h : ∀ z : PDSpec.cycles (X := TopCat.of M) P.sub.carrier M.dim,
      fundamental (M.model.boundary M) z.val →
      PDSpec.orientedPair.{0,0} (X := TopCat.of M) P.sub.carrier M.dim (PDSpec.cls z) :=
    fun z hz => (SmoothPD.smooth M P z hz).1.2
  rw [P.carrier] at h
  exact h

theorem pair_result (hn : Even n)
    {z : ZChain X (n+n+1)} {w : ZChain A (n+n)}
    (hz : relCycle A z) (hw : relCycle ∅ w)
    (he : integralD X _ z = SmoothPDSpec.push (inc A) _ w)
    (pd : PDSpec.orientedPair.{0,0} (X := TopCat.of X) A (n+n+1)
      (PDSpec.cls ⟨z,toCycles hz⟩)) : boundaryResult A w ∧ endsResult w := by
  let c : PDSpec.cycles (X := TopCat.of X) A (n+n+1) := ⟨z,toCycles hz⟩
  let b : PDSpec.cycles (X := TopCat.of A) ∅ (n+n) := ⟨w,toCycles hw⟩
  have bd := induced (z := c) pd.2 b he
  have good (K : Type) [Field K] : Good K w :=
    good_of_pd hw hn (bd b rfl (const K A)).1
  have hq := good ℚ
  have hr := good ℝ
  have hL := lagrangian he (pd.1 c rfl (const ℚ X)).1 hq
  have hR := lagrangian he (pd.1 c rfl (const ℝ X)).1 hr
  let := hr.finite
  have sig := signature_lagrangian _ hr.symm _ hR
  have cmp := comparison hq hr
  refine ⟨⟨hq.finite,hr.finite,hq.realizes,hr.realizes,cmp,hL,hq.half _ hL,?_,sig⟩,signed hr hn⟩
  obtain ⟨e,_,h⟩ := cmp
  exact (signature_congr _ _ e h).trans sig

/-- Bordism invariance, with the boundary oriented by the connecting map. -/
theorem invariance : expected := by
  intro M cm r hd A z hz
  have ends : Subdivision.Ends M A := by
    refine ⟨Set.Subset.rfl,?_⟩
    rw [show (Subtype.val ⁻¹' A : Set A) = Set.univ from
      Set.eq_univ_of_forall (fun x => x.property)]
    exact isClopen_univ
  obtain ⟨P⟩ := Subdivision.existence M A ends
  let c : PDSpec.cycles (X := TopCat.of M) A (2*r+2*r+1) := ⟨z,toCycles hz.1⟩
  obtain ⟨b,hb,_⟩ := connecting c hz.1
  have hw := representative_cycle b
  refine ⟨b.val,hw,hb.symm,?_⟩
  exact pair_result (even_two_mul r) hz.1 hw hb.symm (smooth_pair M P _ hd c hz)

end IndexGeometry.TOP08.Bordism
