import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrames
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveDualExistence

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Bundle Filter
open scoped Topology Bundle
namespace JointTopology.ProjectiveDualExistence
open Bundles.Frames
universe w
variable {K : Type} [RCLike K] {X : Type w} [TopologicalSpace X] {V : VBundle K X}

structure Atlas (V : VBundle K X) where
  U : Projective V → Set (Projective V)
  v : Projective V → ∀ q : Projective V, q.line.val
  op : ∀ i, IsOpen (U i)
  mem : ∀ i, i ∈ U i
  nz : ∀ i q, v i q ≠ 0
  cont : ∀ i, ContinuousOn (fun q => (⟨q,v i q⟩ : Tautological V)) (U i)

variable (A : Atlas V)

def basis (i q : Projective V) : K ≃ₗ[K] q.line.val :=
  LinearEquiv.ofInjectiveOfFinrankEq (LinearMap.toSpanSingleton K _ (A.v i q))
    (smul_left_injective K (A.nz i q)) (by rw [Module.finrank_self, q.line.property])

def coord (i q : Projective V) := (basis A i q).symm.toLinearMap

lemma expand (i q : Projective V) (x : q.line.val) : coord A i q x • A.v i q = x :=
  (basis A i q).apply_symm_apply x

lemma unit (i q : Projective V) : coord A i q (A.v i q) = 1 := by
  apply smul_left_injective K (A.nz i q)
  dsimp only
  rw [expand, one_smul]

def underlying (a : Tautological V) : V.Total := ⟨a.base.base,a.vector.val⟩

lemma underlying_cont : Continuous (underlying (V := V)) :=
  (show Continuous (fun a : Tautological V => (a.base, underlying a)) from
    continuous_induced_dom).snd

/-- Near a given point, use one coordinate of the ambient bundle in which
the section is nonzero. Dividing that coordinate of the varying vector by
the corresponding coordinate of the section recovers its scalar. -/
lemma coord_cont {Y : Type*} [TopologicalSpace Y] (i : Projective V)
    (p : Y → Projective V) (x : ∀ y, (p y).line.val) (a : Y)
    (hp : ContinuousAt p a) (hi : p a ∈ A.U i)
    (hx : ContinuousAt (fun y => (⟨p y,x y⟩ : Tautological V)) a) :
    ContinuousAt (fun y => coord A i (p y) (x y)) a := by
  let b := fun y => (p y).base
  let u := fun y => (⟨b y, (A.v i (p y)).val⟩ : V.Total)
  let t := fun y => (⟨b y, (x y).val⟩ : V.Total)
  have hu : ContinuousAt u a := underlying_cont.continuousAt.comp
    (((A.cont i).continuousAt ((A.op i).mem_nhds hi)).comp hp)
  have ht : ContinuousAt t a := underlying_cont.continuousAt.comp hx
  let e := trivializationAt V.F V.E (b a)
  have ha : b a ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hn : V.standard ((e (u a)).2) ≠ 0 := by
    change V.standard (e.continuousLinearEquivAt K _ ha (A.v i (p a)).val) ≠ 0
    rw [map_ne_zero_iff _ V.standard.injective, map_ne_zero_iff _ (e.continuousLinearEquivAt K _ ha).injective]
    exact fun h => A.nz i _ (Subtype.ext h)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  let f := fun z : V.Total => V.standard (e z).2 j
  have cf (z : V.Total) (hz : z.proj ∈ e.baseSet) : ContinuousAt f z :=
    (continuous_apply j).continuousAt.comp (V.standard.continuous.continuousAt.comp
      (e.continuousAt (e.mem_source.mpr hz)).snd)
  have hj' : f (u a) ≠ 0 := hj
  apply (((cf _ ha).comp ht).div ((cf _ ha).comp hu) hj').congr_of_eventuallyEq
  filter_upwards [hu (e.open_source.mem_nhds (e.mem_source.mpr ha)),
    ((cf _ ha).comp hu).eventually_ne hj'] with y hy hne
  apply (eq_div_iff hne).mpr
  let L := (e.continuousLinearEquivAt K (b y) (e.mem_source.mp hy)).trans V.standard
  symm
  exact (congrArg (fun z : (p y).line.val => L z.val j) (expand A i (p y) (x y)) |>.trans rfl)
    |>.symm.trans (by simp [L]; exact Or.inl rfl)

lemma factor (i j q : Projective V) (x : q.line.val) :
    coord A i q x = coord A i q (A.v j q) * coord A j q x := by
  have h := congrArg (coord A i q) (expand A j q x)
  rw [map_smul,smul_eq_mul,mul_comm] at h
  exact h.symm

/-- Chart i records the value of a functional on v i. The fiber at q
uses chart q as its reference coordinate. -/
def core : VectorBundleCore ℝ (Projective V) K (Projective V) where
  baseSet := A.U
  isOpen_baseSet := A.op
  indexAt := id
  mem_baseSet_at := A.mem
  coordChange i j q := ContinuousLinearMap.mul ℝ K (coord A i q (A.v j q))
  coordChange_self i q _ z := by
    change coord A i q (A.v i q) * z = z
    rw [unit,one_mul]
  continuousOn_coordChange i j := by
    intro q hq
    exact ((ContinuousLinearMap.mul ℝ K).continuous.continuousAt.comp
      (coord_cont A i id (A.v j) q continuousAt_id hq.1
        ((A.cont j).continuousAt ((A.op j).mem_nhds hq.2)))).continuousWithinAt
  coordChange_comp i j k q _ z := by
    change coord A j q (A.v k q) * (coord A i q (A.v j q) * z) = coord A i q (A.v k q) * z
    rw [factor A i j q (A.v k q)]
    ac_rfl

def bundle [FiniteDimensional ℝ K] : VBundle ℝ (Projective V) where
  F := K
  E := (core A).Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup K)
  smulE := fun _ => inferInstanceAs (ContinuousSMul ℝ K)

variable [FiniteDimensional ℝ K]

def raw (q : Projective V) (z : (bundle A).E q) : K := z

def dual (q : Projective V) : (bundle A).E q ≃+ (q.line.val →ₗ[K] K) where
  toFun z := (raw A q z) • coord A q q
  invFun l := l (A.v q q)
  left_inv z := by
    change (raw A q z) * coord A q q (A.v q q) = z
    rw [unit,mul_one]
    rfl
  right_inv l := by
    ext x
    change l (A.v q q) * coord A q q x = l x
    rw [mul_comm, ← smul_eq_mul, ← map_smul, expand]
  map_add' z t := add_smul (raw A q z) (raw A q t) _

lemma scalar (q : Projective V) (t : ℝ) (z : (bundle A).E q) :
    dual A q (t • z) = (RCLike.ofReal t : K) • dual A q z := by
  change (t • (raw A q z)) • coord A q q = (RCLike.ofReal t : K) • ((raw A q z) • coord A q q)
  rw [RCLike.real_smul_eq_coe_mul, mul_smul]

abbrev PairSpace := {z : (bundle A).Total × Tautological V // z.1.1 = z.2.base}

lemma eval_eq (i : Projective V) (z : PairSpace A) :
    dual A z.val.2.base (z.property ▸ z.val.1.2) z.val.2.vector =
      ((core A).localTriv i z.val.1).2 * coord A i z.val.2.base z.val.2.vector := by
  rcases z with ⟨⟨⟨q,t⟩,⟨p,x⟩⟩,h⟩
  change q = p at h
  subst p
  change raw A q t * coord A q q x = (coord A q q (A.v i q) * raw A q t) * coord A i q x
  rw [factor A q i q x]
  ac_rfl

lemma evaluation : Continuous (fun z : PairSpace A =>
    dual A z.val.2.base (z.property ▸ z.val.1.2) z.val.2.vector) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let i := a.val.2.base
  have h : a.val.1 ∈ ((core A).localTriv i).source := by
    apply ((core A).localTriv i).mem_source.mpr
    rw [a.property]
    exact A.mem i
  have ht : Continuous (fun z : PairSpace A => z.val.2) := continuous_subtype_val.snd
  have hb : Continuous (fun z : PairSpace A => z.val.2.base) :=
    ((show Continuous (fun t : Tautological V => (t.base, underlying t)) from
      continuous_induced_dom).fst.comp ht)
  simp_rw [eval_eq A i]
  exact ((((core A).localTriv i).continuousAt h).comp (f := fun z : PairSpace A => z.val.1)
    continuous_subtype_val.fst.continuousAt).snd.mul
      (coord_cont A i (fun z : PairSpace A => z.val.2.base) (fun z : PairSpace A => z.val.2.vector) a hb.continuousAt
        (A.mem i) ht.continuousAt)

open CategoryTheory BOrientationSpec LinearSignSpec LocalSystems DiskSpec
open ProjectiveFormula BundleOrientationSpec

def ordered (s : E (bundle A).rank ≃L[ℝ] K) (q : Projective V) :
    BOrientationSpec.Frame (bundle A) q := s

lemma gen_eq {Y : Type*} [TopologicalSpace Y] (W : VBundle ℝ Y) {q : Y}
    (b : BOrientationSpec.Frame W q) (g : H W q) (hg : Oriented ℤ b 1 g) :
    g = BOrientation.gen W b :=
  (DLinearSign.oriented_eq ℤ _ _ hg).trans
    (DLinearSign.oriented_eq ℤ _ _ (BOrientation.oriented W b)).symm

lemma mod_two_map {Y : Type*} [TopologicalSpace Y] (W : VBundle ℝ Y)
    (O : Orientation W) :
    ∃ φ : O.system ⟶ constant (TopCat.of Y) (ModuleCat.of ℤ (ZMod 2)),
      ∀ q (b : BOrientationSpec.Frame W q), φ.app ⟨q⟩ (O.fiber q (BOrientation.gen W b)) =
        (1 : ZMod 2) := by
  obtain ⟨e,he⟩ := BundleOrientation.modTwo W O
  let f := fun x => (e.hom.app x).hom.toAddMonoidHom.comp
    (BundleOrientation.includeFiber (ZMod 2) (O.system.obj x))
  refine ⟨{ app := fun x => ModuleCat.ofHom (BundleOrientation.asLinear (hA := (O.system.obj x).isModule) (B := ZMod 2) (f x))
            naturality := ?_ }, ?_⟩
  · intro x y p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (e.hom.naturality p))
      (BundleOrientation.includeFiber (ZMod 2) _ z)
  · intro q b
    exact he q _ (((BOrientation.fiber W q).1 b).choose_spec.1.2)

def reindex {n d : ℕ} (h : n = d) (s : E d ≃L[ℝ] K) : E n ≃L[ℝ] K := h.symm ▸ s

omit [FiniteDimensional ℝ K] in
lemma reindex_apply {n d : ℕ} (h : n = d) (s : E d ≃L[ℝ] K) (z : E n) :
    reindex h s z = s (h ▸ z) := by subst n; rfl

lemma build {d : ℕ} {R : Type} [CommRing R] (hd : (bundle A).rank = d) (hp : 0 < d)
    (s : E d ≃L[ℝ] K) (O : Orientation (bundle A))
    (φ : O.system ⟶ constant (P V) (ModuleCat.of ℤ R))
    (hn : ∀ q, φ.app ⟨q⟩ (O.fiber q (BOrientation.gen (bundle A)
      (ordered A (reindex hd s) q))) = (1 : R)) :
    Nonempty (DualData V R s) := by
  refine ⟨bundle A, hd, hd.symm ▸ hp, dual A, scalar A, evaluation A, O, φ, ?_⟩
  intro q
  refine ⟨ordered A (reindex hd s) q, coord A q q, ?_, ?_, ?_⟩
  · intro hz
    have h := unit A q q
    rw [hz, LinearMap.zero_apply] at h
    exact zero_ne_one h
  · intro z
    change reindex hd s z • coord A q q = _
    rw [reindex_apply]
  · intro g hg
    rw [gen_eq _ _ g hg]
    exact hn q

def realStd : E 1 ≃ₗ[ℝ] ℝ where
  toFun z := z 0
  invFun a := WithLp.toLp 2 (fun _ => a)
  left_inv z := by ext i; fin_cases i; rfl
  right_inv a := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem real : realType.{w} := by
  intro X _ V h
  choose U v ho hm hn hc using h
  let B : Atlas V := ⟨U,v,ho,hm,hn,hc⟩
  obtain ⟨O⟩ := BOrientation.assembly (bundle B)
  obtain ⟨φ,hφ⟩ := mod_two_map _ O
  exact build B (Module.finrank_self ℝ) one_pos realStd.toContinuousLinearEquiv O φ
    (fun q => hφ q _)

def complexStd : E 2 ≃ₗ[ℝ] ℂ where
  toFun z := (z 0 : ℂ) + Complex.I * z 1
  invFun z := WithLp.toLp 2 ![z.re,z.im]
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv z := by apply Complex.ext <;> simp
  map_add' z w := by simp; ring
  map_smul' a z := by simp [Complex.real_smul]; ring

lemma positive {n : ℕ} (s : E n ≃L[ℝ] ℂ) (f : E n ≃L[ℝ] E n)
    (a : ℂ) (hf : ∀ z, s (f z) = a * s z) : sign f = 1 := by
  let g := LinearMap.mul ℂ ℂ a
  let e := s.toLinearEquiv
  have he : f.toLinearEquiv.toLinearMap = e.symm.toLinearMap ∘ₗ
      g.restrictScalars ℝ ∘ₗ e.symm.symm.toLinearMap := by
    ext z : 1
    apply e.injective
    exact (hf z).trans (e.apply_symm_apply _).symm
  have hp : 0 ≤ LinearMap.det f.toLinearEquiv.toLinearMap := by
    rw [he,LinearMap.det_conj,LinearMap.det_restrictScalars,Algebra.norm_complex_eq]
    exact Complex.normSq_nonneg _
  have hpos : 0 < (LinearEquiv.det f.toLinearEquiv).val :=
    lt_of_le_of_ne (by simpa using hp) (Ne.symm (LinearEquiv.det f.toLinearEquiv).ne_zero)
  rw [sign,ite_eq_left hpos]

lemma sign_unit {n : ℕ} (f : E n ≃L[ℝ] E n) : ∃ u : ℤˣ, u.val = sign f := by
  unfold sign
  split
  · exact ⟨1,rfl⟩
  · exact ⟨-1,rfl⟩

section ComplexCase
variable {D : VBundle ℂ X} (B : Atlas D)

def patch (i : Projective D) : BOrientationSpec.Chart (bundle B) :=
  ⟨(core B).localTriv i, VectorBundleCore.localTriv.isLinear _ _⟩

lemma patch_positive (i q : Projective D) (h : q ∈ (patch B i).val.baseSet) :
    sign ((ordered B (model (bundle B)) q).trans
      (frame (bundle B) (patch B i) q h).symm) = 1 := by
  apply positive (model (bundle B)) _ (coord B q q (B.v i q))
  intro z
  let m : E (bundle B).rank ≃L[ℝ] ℂ := model (bundle B)
  change m (m.symm (coord B q q (B.v i q) * m z)) = _
  exact m.apply_symm_apply _

/-- Complex multiplication preserves the real orientation. The only
remaining sign compares the chosen ordered basis to the fixed model basis
and therefore works throughout each patch. -/
lemma local_choice (s : E (bundle B).rank ≃L[ℝ] ℂ) :
    LocalChoice (bundle B) (fun q => BOrientation.gen (bundle B) (ordered B s q)) := by
  intro i
  let W := bundle B
  let m : E W.rank ≃L[ℝ] ℂ := model W
  obtain ⟨u,hu⟩ := sign_unit (s.trans m.symm)
  refine ⟨patch B i,B.U i,B.op i,B.mem i,fun _ h => h,u,?_⟩
  intro q h
  let c := frame W (patch B i) q h
  refine ⟨BOrientation.gen W c,BOrientation.oriented W c,?_⟩
  have h₁ := BOrientation.transition W q (ordered B s q) (ordered B m q) _ _
    (BOrientation.oriented W _) (BOrientation.oriented W _)
  have h₂ := BOrientation.transition W q (ordered B m q) c _ _
    (BOrientation.oriented W _) (BOrientation.oriented W _)
  rw [patch_positive B i q h, one_smul] at h₂
  rw [hu, ← h₂]
  exact h₁

theorem complex : complexType.{w} := by
  intro X _ V h
  choose U v ho hm hn hc using h
  let C : Atlas V := ⟨U,v,ho,hm,hn,hc⟩
  let W := bundle C
  obtain ⟨O⟩ := BOrientation.assembly W
  have hd : W.rank = 2 := Complex.finrank_real_complex
  let s := complexStd.toContinuousLinearEquiv
  obtain ⟨e,he⟩ := (BundleOrientation.orientation W O _
    (local_choice C (reindex hd s))).2
  refine build C hd (by decide) s O e.inv ?_
  intro q
  rw [← he, ← ModuleCat.comp_apply, e.hom_inv_id_app]
  rfl

end ComplexCase
end JointTopology.ProjectiveDualExistence
