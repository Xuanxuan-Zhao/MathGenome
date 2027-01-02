import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProductOperator
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Gluing
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.Tactic.Module
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealGluingCore
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Analysis.Normed.Ring.Units

noncomputable section
namespace IndexGeometry.TOP05.RealGluing
open RealSpec RealGluingSpec Filter Topology Set
open scoped ComplexConjugate
universe u
variable {X : Type u} [TopologicalSpace X] {t : Action X} {A : Locus t}
  {E F : RealBundle t}

abbrev FieldMap (E F : RealBundle t) := ∀ x, E.F x →ₗ[ℂ] F.F x

def RegularAt (m : FieldMap E F) (x : X) : Prop :=
  ∀ i j, x ∈ E.U i → x ∈ F.U j → ∀ v,
    ContinuousAt (fun y => F.get j y (m y (E.put i y v))) x

lemma evalAt {D H : Model} {x : X} (a : X → D →ₗ[ℂ] H)
    (h : ∀ v, ContinuousAt (fun y => a y v) x)
    {b : X → D} (hb : ContinuousAt b x) :
    ContinuousAt (fun y => a y (b y)) x :=
  ((continuousAt_clm_apply (f := fun y => (a y).toContinuousLinearMap) (x := x)).mpr h).clm_apply hb

lemma localExtension [T2Space X] [CompactSpace X] (a : Seam E F A) (p : X) :
    ∃ (U : Set X) (m : FieldMap E F), IsOpen U ∧ p ∈ U ∧
      (∀ x ∈ U, RegularAt m x) ∧ ∀ (x : A.set), x.val ∈ U → ∀ v, m x.val v = a.e x v := by
  obtain ⟨C,hp,hC,hsub⟩ := exists_mem_nhds_isClosed_subset
    (((E.isOpen p).inter (F.isOpen p)).mem_nhds ⟨E.mem p,F.mem p⟩)
  let r : (C ∩ A.set : Set X) → A.set := fun x => ⟨x.val,x.property.2⟩
  have cr : Continuous r := continuous_subtype_val.subtype_mk _
  let L : (C ∩ A.set : Set X) → E.F p →L[ℂ] F.F p := fun x =>
    ((F.get p x.val).comp ((a.e (r x)).toLinearMap.comp (E.put p x.val))).toContinuousLinearMap
  have cL : Continuous L := by
    apply continuous_clm_apply.mpr
    intro v
    exact (a.cont p p v).comp_continuous cr (fun x => hsub x.property.1)
  let : TietzeExtension.{u,0} (E.F p →L[ℂ] F.F p) := TietzeExtension.of_tvs ℂ
  obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq (hC.inter A.closed) ⟨L,cL⟩
  refine ⟨interior C,fun y => (F.put p y).comp ((g y).toLinearMap.comp (E.get p y)),
    isOpen_interior,mem_interior_iff_mem_nhds.mpr hp,?_,?_⟩
  · intro x hx i j hi hj v
    obtain ⟨he,hf⟩ := hsub (interior_subset hx)
    exact evalAt (D := F.F p) (H := F.F j) (fun y => (F.get j y).comp (F.put p y))
      (fun w => (F.changeChart p j w).continuousAt
        (((F.isOpen p).inter (F.isOpen j)).mem_nhds ⟨hf,hj⟩))
      (g.continuous.continuousAt.clm_apply ((E.changeChart i p v).continuousAt
        (((E.isOpen i).inter (E.isOpen p)).mem_nhds ⟨hi,he⟩)))
  · intro x hx v
    have e : g x.val = L ⟨x.val,interior_subset hx,x.property⟩ :=
      DFunLike.congr_fun hg ⟨x.val,interior_subset hx,x.property⟩
    change F.put p x.val (g x.val (E.get p x.val v)) = _
    rw [e]
    change F.put p x.val (F.get p x.val (a.e x (E.put p x.val (E.get p x.val v)))) = _
    rw [E.right _ _ (hsub (interior_subset hx)).1, F.right _ _ (hsub (interior_subset hx)).2]

private lemma continuousAt_finsetSum {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {f : ι → X → M} {x : X} {s : Finset ι}
    (h : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun y => ∑ i ∈ s, f i y) x :=
  tendsto_finsetSum s h

lemma ordinaryExtension [T2Space X] [CompactSpace X] (a : Seam E F A) :
    ∃ m : FieldMap E F, (∀ x, RegularAt m x) ∧ ∀ (x : A.set) v, m x.val v = a.e x v := by
  classical
  choose U m ho hp hr he using localExtension a
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,hp x⟩)
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : T => U i.val) (fun i => ho i.val) (by
      intro x hx
      obtain ⟨i,h⟩ := mem_iUnion.mp (hT hx)
      obtain ⟨hi,hx⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩)
  refine ⟨fun x => ∑ i : T, (ρ i x : ℂ) • m i.val x, ?_, ?_⟩
  · intro x j k hj hk v
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
    apply continuousAt_finsetSum
    intro i _
    by_cases h : x ∈ tsupport (ρ i)
    · exact (ρ i).continuous.continuousAt.ofReal.smul (hr _ _ (hρ i h) j k hj hk v)
    · apply (continuousAt_const (y := (0 : F.F k))).congr
      filter_upwards [(isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds h] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  · intro x v
    have hs : ∑ i : T, (ρ i x.val : ℂ) = 1 := by
      have eq := ρ.sum_eq_one (mem_univ x.val)
      rw [finsum_eq_sum_of_fintype] at eq
      exact_mod_cast eq
    simp only [LinearMap.sum_apply,LinearMap.smul_apply]
    calc
      _ = ∑ i : T, (ρ i x.val : ℂ) • a.e x v := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : x.val ∈ tsupport (ρ i)
        · rw [he _ x (hρ i h)]
        · simp [image_eq_zero_of_notMem_tsupport h]
      _ = _ := by rw [← Finset.sum_smul,hs,one_smul]

lemma semievalAt {D H : Model} {x : X} (a : X → D →ₛₗ[starRingEnd ℂ] H)
    (h : ∀ v, ContinuousAt (fun y => a y v) x)
    {b : X → D} (hb : ContinuousAt b x) :
    ContinuousAt (fun y => a y (b y)) x := by
  let B := Module.finBasis ℂ D
  have eq : (fun y => a y (b y)) =
      fun y => ∑ i, conj (B.coord i (b y)) • a y (B i) := by
    funext y
    conv => lhs; rw [← B.sum_repr (b y)]
    simp only [map_sum,map_smulₛₗ]
    rfl
  rw [eq]
  apply continuousAt_finsetSum
  intro i _
  exact (((B.coord i).continuous_of_finiteDimensional.continuousAt.comp hb).star).smul (h _)

def move (E : RealBundle t) {x y : X} (h : x = y) : E.F x →ₗ[ℂ] E.F y :=
  h ▸ LinearMap.id

lemma move_heq (E : RealBundle t) {x y : X} (h : x = y) (v : E.F x) :
    HEq (move E h v) v := by subst y; rfl

lemma map_heq (m : FieldMap E F) {x y : X} (h : x = y) {v : E.F x} {w : E.F y}
    (e : HEq v w) : HEq (m x v) (m y w) := by
  subst y
  rw [eq_of_heq e]

lemma lift_heq (F : RealBundle t) {x y : X} (h : x = y) {v : F.F x} {w : F.F y}
    (e : HEq v w) : HEq (F.lift x v) (F.lift y w) := by
  subst y
  rw [eq_of_heq e]

def twist (m : FieldMap E F) : FieldMap E F := fun x =>
  (move F (t.square x)).comp
    ((F.lift (t.act x)).comp ((m (t.act x)).comp (E.lift x)))

lemma twist_left (m : FieldMap E F) (x : X) (v : E.F x) :
    twist m (t.act x) (E.lift x v) = F.lift x (m x v) := by
  apply eq_of_heq
  exact (move_heq F (t.square (t.act x)) _).trans
    (lift_heq F (t.square x) (map_heq m (t.square x) (E.square x v)))

lemma twist_right (m : FieldMap E F) (x : X) (v : E.F x) :
    F.lift x (twist m x v) = m (t.act x) (E.lift x v) := by
  apply eq_of_heq
  exact (lift_heq F (t.square x).symm (move_heq F (t.square x) _)).trans
    (F.square (t.act x) _)

lemma twist_get (m : FieldMap E F) (x j : X) (v : E.F x) :
    F.get j x (twist m x v) =
      F.get j (t.act (t.act x)) (F.lift (t.act x) (m (t.act x) (E.lift x v))) := by
  suffices ∀ y (h : y = x) (w : F.F y), F.get j x (move F h w) = F.get j y w from
    this _ (t.square x) _
  rintro _ rfl _
  rfl

lemma liftAt (E : RealBundle t) (i j x : X) (hi : x ∈ E.U i) (hj : t.act x ∈ E.U j)
    (v : E.F i) :
    ContinuousAt (fun y => E.get j (t.act y) (E.lift y (E.put i y v))) x :=
  (E.continuous i j v).continuousAt
    (((E.isOpen i).inter ((E.isOpen j).preimage t.cont)).mem_nhds ⟨hi,hj⟩)

lemma regular_twist {m : FieldMap E F} (hm : ∀ x, RegularAt m x) (x : X) :
    RegularAt (twist m) x := by
  intro i j hi hj v
  let p := t.act x
  let b := fun y => E.get p (t.act y) (E.lift y (E.put i y v))
  have cb : ContinuousAt b x := liftAt E i p x hi (E.mem p) v
  let M := fun y => (F.get p (t.act y)).comp ((m (t.act y)).comp (E.put p (t.act y)))
  have cM : ContinuousAt (fun y => M y (b y)) x :=
    evalAt (D := E.F p) (H := F.F p) M
      (fun w => (hm p p p (E.mem p) (F.mem p) w).comp t.cont.continuousAt) cb
  let N := fun y => (F.get j (t.act (t.act y))).comp
    ((F.lift (t.act y)).comp (F.put p (t.act y)))
  have h' : t.act p ∈ F.U j := by simpa [p,t.square x]
  apply (semievalAt (D := F.F p) (H := F.F j) N
    (fun w => (liftAt F p j p (F.mem p) h' w).comp t.cont.continuousAt) cM).congr
  filter_upwards [(((E.isOpen p).inter (F.isOpen p)).preimage t.cont).mem_nhds
    (show t.act x ∈ E.U p ∩ F.U p from ⟨E.mem p,F.mem p⟩)] with y hy
  change t.act y ∈ E.U p ∩ F.U p at hy
  simp only [N,M,b,LinearMap.comp_apply,twist_get]
  rw [E.right _ _ hy.1 _,F.right _ _ hy.2 _]

def average (m : FieldMap E F) (hm : ∀ x, RegularAt m x) : Morph E F where
  m x := (2 : ℂ)⁻¹ • (m x + twist m x)
  real x v := by
    simp only [LinearMap.smul_apply,LinearMap.add_apply,twist_left,map_smulₛₗ,map_add,
      twist_right,map_inv₀,map_ofNat,add_comm]
  cont i j v := by
    simp only [LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add]
    intro x hx
    exact (continuousAt_const.smul ((hm x i j hx.1 hx.2 v).add
      (regular_twist hm x i j hx.1 hx.2 v))).continuousWithinAt

lemma average_eq (a : Seam E F A) {m : FieldMap E F} (hm : ∀ x, RegularAt m x)
    (he : ∀ (x : A.set) v, m x.val v = a.e x v) (x : A.set) (v : E.F x.val) :
    (average m hm).m x.val v = a.e x v := by
  have h : twist m x.val v = a.e x v := by
    apply eq_of_heq
    refine (move_heq F (t.square x.val) (F.lift _ (m _ (E.lift x.val v)))).trans ?_
    rw [he ⟨_,A.inv _ x.property⟩, a.real x]
    exact F.square _ _
  change (2 : ℂ)⁻¹ • (m x.val v + twist m x.val v) = _
  rw [he x,h,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

def frame (E : RealBundle t) (i x : X) (h : x ∈ E.U i) : E.F i ≃ₗ[ℂ] E.F x :=
  { E.put i x with invFun := E.get i x, left_inv := E.left i x h, right_inv := E.right i x h }

def matrix (m : Morph E F) (i j y : X) : E.F i →L[ℂ] F.F j :=
  ((F.get j y).comp ((m.m y).comp (E.put i y))).toContinuousLinearMap

lemma matrixAt (m : Morph E F) (i j x : X) (hi : x ∈ E.U i) (hj : x ∈ F.U j) :
    ContinuousAt (matrix m i j) x := by
  apply continuousAt_clm_apply.mpr
  intro v
  exact (m.cont i j v).continuousAt (((E.isOpen i).inter (F.isOpen j)).mem_nhds ⟨hi,hj⟩)

def matEquiv (m : Morph E F) (i j y : X) (hi : y ∈ E.U i) (hj : y ∈ F.U j)
    (h : Function.Bijective (m.m y)) : E.F i ≃L[ℂ] F.F j :=
  ((frame E i y hi).trans ((LinearEquiv.ofBijective (m.m y) h).trans
    (frame F j y hj).symm)).toContinuousLinearEquiv

lemma open_bijective (m : Morph E F) : IsOpen {x | Function.Bijective (m.m x)} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let : CompleteSpace (E.F x) := FiniteDimensional.complete ℂ _
  have h : ∀ᶠ y in 𝓝 x, matrix m x x y ∈ range
      ((↑) : (E.F x ≃L[ℂ] F.F x) → E.F x →L[ℂ] F.F x) :=
    (matrixAt m x x x (E.mem x) (F.mem x)).eventually
      (ContinuousLinearEquiv.isOpen.eventually_mem
        ⟨matEquiv m x x x (E.mem x) (F.mem x) hx,rfl⟩)
  filter_upwards [h,(E.isOpen x).mem_nhds (E.mem x),(F.isOpen x).mem_nhds (F.mem x)]
    with y hy he hf
  obtain ⟨e,eq⟩ := hy
  let l := ((frame E x y he).symm.trans e.toLinearEquiv).trans (frame F x y hf)
  have hl : ⇑l = ⇑(m.m y) := by
    funext v
    change F.put x y ((e : E.F x →L[ℂ] F.F x) (E.get x y v)) = _
    rw [eq]
    change F.put x y (F.get x y (m.m y (E.put x y (E.get x y v)))) = _
    rw [E.right x y he _,F.right x y hf _]
  exact hl ▸ l.bijective

theorem extensionCore : extensionType.{u} := by
  intro X _ _ _ t A E F a
  obtain ⟨m,hm,he⟩ := ordinaryExtension a
  let k := average m hm
  let U := {x | Function.Bijective (k.m x)}
  have sub : A.set ⊆ U := by
    intro x hx
    have e : ⇑(k.m x) = ⇑(a.e ⟨x,hx⟩) := funext (average_eq a hm he ⟨x,hx⟩)
    change Function.Bijective (k.m x)
    rw [e]
    exact (a.e _).bijective
  exact ⟨k,U ∩ t.act ⁻¹' U,fun x h => ⟨sub h,sub (A.inv x h)⟩,
    (open_bijective k).inter ((open_bijective k).preimage t.cont),
    fun x h => ⟨h.2,show t.act (t.act x) ∈ U by rw [t.square]; exact h.1⟩,
    fun _ h => h.1,average_eq a hm he⟩

lemma inverseAt {D H : Model} {x : X} (a : X → D →L[ℂ] H) (ha : ContinuousAt a x)
    (b : X → H → D) (h : ∀ᶠ y in 𝓝 x, ∃ e : D ≃L[ℂ] H,
      (e : D →L[ℂ] H) = a y ∧ ∀ w, e.symm w = b y w) (w : H) :
    ContinuousAt (fun y => b y w) x := by
  obtain ⟨e,he,_⟩ := h.self_of_nhds
  let : CompleteSpace D := FiniteDimensional.complete ℂ _
  let L := fun y => (e.symm : H →L[ℂ] D).comp (a y)
  have cL : ContinuousAt L x := continuousAt_const.clm_comp ha
  have ci : ContinuousAt Ring.inverse (L x) := by
    unfold L
    rw [← he]
    exact NormedRing.inverse_continuousAt (e.trans e.symm).toUnit
  apply ((ci.comp cL).clm_apply (continuousAt_const (y := e.symm w))).congr
  filter_upwards [h] with y hy
  obtain ⟨f,hf,hb⟩ := hy
  change Ring.inverse (L y) (e.symm w) = b y w
  have eq : L y = ((f.trans e.symm).toUnit : D →L[ℂ] D) := by
    unfold L
    rw [← hf]
    rfl
  rw [eq,Ring.inverse_unit]
  change f.symm (e (e.symm w)) = _
  rw [e.apply_symm_apply,hb]

def isoOfBijective (m : Morph E F) (h : ∀ x, Function.Bijective (m.m x)) : Iso E F where
  e x := LinearEquiv.ofBijective _ (h x)
  intertwine := m.real
  continuous := m.cont
  inverse i j v := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply inverseAt (D := E.F j) (H := F.F i) (matrix m j i)
      (matrixAt m j i x hx.2 hx.1)
      (fun y w => E.get j y ((LinearEquiv.ofBijective _ (h y)).symm (F.put i y w))) _ v
    filter_upwards [((F.isOpen i).inter (E.isOpen j)).mem_nhds hx] with y hy
    exact ⟨matEquiv m j i y hy.2 hy.1 (h y),rfl,fun _ => rfl⟩

def isoSymm (e : Iso E F) : Iso F E where
  e x := (e.e x).symm
  continuous := e.inverse
  inverse := e.continuous
  intertwine x v := by
    apply (e.e _).injective
    rw [LinearEquiv.apply_symm_apply,e.intertwine,LinearEquiv.apply_symm_apply]

lemma compRegular {G : RealBundle t} {m : FieldMap E F} {n : FieldMap F G}
    (x : X) (hm : RegularAt m x) (hn : RegularAt n x) :
    RegularAt (fun y => (n y).comp (m y)) x := by
  intro i j hi hj v
  apply (evalAt (D := F.F x) (H := G.F j)
    (fun y => (G.get j y).comp ((n y).comp (F.put x y)))
    (hn x j (F.mem x) hj) (hm i x hi (F.mem x) v)).congr
  filter_upwards [(F.isOpen x).mem_nhds (F.mem x)] with y hy
  simp only [LinearMap.comp_apply]
  rw [F.right x y hy _]

lemma regIso (e : Iso E F) (x : X) : RegularAt (fun y => (e.e y).toLinearMap) x :=
  fun i j hi hj v => (e.continuous i j v).continuousAt
    (((E.isOpen i).inter (F.isOpen j)).mem_nhds ⟨hi,hj⟩)

def isoTrans {G : RealBundle t} (e : Iso E F) (f : Iso F G) : Iso E G where
  e x := (e.e x).trans (f.e x)
  intertwine x v := by simp only [LinearEquiv.trans_apply,e.intertwine,f.intertwine]
  continuous i j v x h :=
    (compRegular x (regIso e x) (regIso f x) i j h.1 h.2 v).continuousWithinAt
  inverse i j v x h :=
    (compRegular x (regIso (isoSymm f) x) (regIso (isoSymm e) x) i j h.1 h.2 v).continuousWithinAt

open scoped unitInterval

def freeze (t : Action X) (a : I) : Map (cylinder t) (cylinder t) :=
  ⟨⟨fun p => (p.1,a),continuous_fst.prodMk continuous_const⟩,fun _ => rfl⟩

def slice (t : Action X) (a : I) : Locus (cylinder t) :=
  ⟨{p | p.2 = a},isClosed_eq continuous_snd continuous_const,fun _ h => h⟩

variable (D : RealBundle (cylinder t))

def transport (E : RealBundle t) {x y : X} (h : x = y) : E.F x ≃ₗ[ℂ] E.F y := by
  subst y
  exact LinearEquiv.refl _ _

def sliceSeam (a : I) : Seam (pull D (freeze t a)) D (slice t a) where
  e x := transport D (show (x.val.1,a) = x.val from Prod.ext rfl
    (show x.val.2 = a from x.property).symm)
  real := by
    rintro ⟨⟨x,b⟩,h⟩ v
    change b = a at h
    subst b
    rfl
  cont i j v := by
    let z : (slice t a).set → X × I := Subtype.val
    apply ((D.changeChart (i.1,a) j v).comp (continuous_subtype_val (p := fun p =>
      p ∈ (slice t a).set)).continuousOn
      (show MapsTo z (Subtype.val ⁻¹' ((pull D (freeze t a)).U i ∩ D.U j)) _ from by
        rintro ⟨⟨x,b⟩,h⟩ hx
        change b = a at h
        subst b
        exact hx)).congr
    rintro ⟨⟨x,b⟩,h⟩ _
    change b = a at h
    subst b
    rfl
  back i j v := by
    let z : (slice t a).set → X × I := Subtype.val
    apply ((D.changeChart i (j.1,a) v).comp (continuous_subtype_val (p := fun p =>
      p ∈ (slice t a).set)).continuousOn
      (show MapsTo z (Subtype.val ⁻¹' (D.U i ∩ (pull D (freeze t a)).U j)) _ from by
        rintro ⟨⟨x,b⟩,h⟩ hx
        change b = a at h
        subst b
        exact hx)).congr
    rintro ⟨⟨x,b⟩,h⟩ _
    change b = a at h
    subst b
    rfl

abbrev atTime (a : I) := pull D (endMap t a)

def timeMap (a b : I) (m : Morph (pull D (freeze t a)) D) :
    Morph (atTime D a) (atTime D b) where
  m x := m.m (x,b)
  real x v := m.real (x,b) v
  cont i j v := (m.cont (i,b) (j,b) v).comp
    (RelativeKSpec.endpoint X b).continuous.continuousOn (fun _ h => h)

lemma nearby [T2Space X] [CompactSpace X] (a : I) :
    ∀ᶠ b in 𝓝 a, Nonempty (Iso (atTime D a) (atTime D b)) := by
  obtain ⟨m,U,hs,ho,_,hb,_⟩ := extensionCore (slice t a) _ _ (sliceSeam D a)
  obtain ⟨V,W,_,hw,hv,ha,h⟩ := generalized_tube_lemma
    (isCompact_univ (X := X)) (isCompact_singleton (x := a)) ho
    (fun _ h => hs h.2)
  filter_upwards [hw.mem_nhds (ha (mem_singleton a))] with b hbw
  exact ⟨isoOfBijective (timeMap D a b m) (fun x => hb (x,b) (h ⟨hv (mem_univ x),hbw⟩))⟩

def isoRefl (E : RealBundle t) : Iso E E where
  e _ := LinearEquiv.refl _ _
  intertwine _ _ := rfl
  continuous := E.changeChart
  inverse := E.changeChart

theorem homotopyCore : homotopyType.{u} := by
  intro X _ _ _ t D
  let S := {a : I | Nonempty (Iso (atTime D 0) (atTime D a))}
  have h : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      refine isOpen_iff_mem_nhds.mpr fun a ha => ?_
      filter_upwards [nearby D a] with b hb
      rintro ⟨e⟩
      exact ha ⟨isoTrans e (isoSymm hb.some)⟩
    · refine isOpen_iff_mem_nhds.mpr fun a ha => ?_
      filter_upwards [nearby D a] with b hb
      exact ⟨isoTrans (show Nonempty _ from ha).some hb.some⟩
  have eq := h.eq_univ ⟨0,⟨isoRefl _⟩⟩
  change (1 : I) ∈ S
  rw [eq]
  exact mem_univ _

abbrev Vec (n : ℕ) := Fin n → ℂ

def Factor (E : RealBundle t) (f : X → ℝ) : Prop :=
  ∃ (n : ℕ) (i : FieldMap E (trivial t n)) (r : FieldMap (trivial t n) E),
    (∀ x, RegularAt i x) ∧ (∀ x, RegularAt r x) ∧ ∀ x v, r x (i x v) = (f x : ℂ) • v

lemma factorZero (E : RealBundle t) : Factor E 0 := by
  refine ⟨0,fun _ => 0,fun _ => 0,?_,?_,?_⟩
  · intro x i j _ _ v
    simp only [LinearMap.zero_apply,map_zero]
    exact continuousAt_const
  · intro x i j _ _ v
    simp only [LinearMap.zero_apply,map_zero]
    exact continuousAt_const
  · simp

def concat (n k : ℕ) : (Vec n × Vec k) ≃L[ℂ] Vec (n+k) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun v j => Sum.elim v.1 v.2 (finSumFinEquiv.symm j)
    invFun := fun f => (fun j => f (finSumFinEquiv (.inl j)),fun j => f (finSumFinEquiv (.inr j)))
    left_inv := by intro v; simp
    right_inv := by
      intro v
      funext j
      obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
      cases i <;> simp
    map_add' := by
      intro a b
      funext j
      simp only [Pi.add_apply]
      cases finSumFinEquiv.symm j <;> rfl
    map_smul' := by
      intro c a
      funext j
      simp only [Pi.smul_apply,RingHom.id_apply]
      cases finSumFinEquiv.symm j <;> rfl }

lemma factorAdd {f g : X → ℝ} (hf : Factor E f) (hg : Factor E g) : Factor E (f+g) := by
  obtain ⟨n,i,r,ci,cr,hi⟩ := hf
  obtain ⟨k,j,s,cj,cs,hj⟩ := hg
  let L := concat n k
  refine ⟨n+k,fun x => L.toLinearEquiv.toLinearMap.comp ((i x).prod (j x)),
    fun x => ((r x).coprod (s x)).comp L.symm.toLinearEquiv.toLinearMap,?_,?_,?_⟩
  · intro x p q hp _ v
    exact L.continuous.continuousAt.comp
      ((ci x p q hp (mem_univ _) v).prodMk (cj x p q hp (mem_univ _) v))
  · intro x p q _ hq v
    change ContinuousAt (fun y => E.get q y (r y (L.symm v).1 + s y (L.symm v).2)) x
    simp only [map_add]
    exact (cr x p q (mem_univ _) hq (L.symm v).1).add (cs x p q (mem_univ _) hq (L.symm v).2)
  · intro x v
    change (r x).coprod (s x) (L.symm (L (i x v,j x v))) = _
    rw [L.symm_apply_apply]
    change r x (i x v) + s x (j x v) = _
    rw [hi,hj,Pi.add_apply,Complex.ofReal_add,add_smul]

lemma factorChart (E : RealBundle t) (p : X) (f : C(X,ℝ)) (hf : ∀ x, 0 ≤ f x)
    (hs : tsupport f ⊆ E.U p) : Factor E f := by
  let n := Module.finrank ℂ (E.F p)
  let L : E.F p ≃L[ℂ] Vec n := ContinuousLinearEquiv.ofFinrankEq (by simp [Vec,n])
  let w := fun y => (Real.sqrt (f y) : ℂ)
  have cw : Continuous w := Complex.continuous_ofReal.comp f.continuous.sqrt
  have hw : ∀ x ∉ tsupport f, w x = 0 := by
    intro x h
    simp [w,image_eq_zero_of_notMem_tsupport h]
  refine ⟨n,fun y => w y • (L.toLinearEquiv.toLinearMap.comp (E.get p y)),
    fun y => w y • ((E.put p y).comp L.symm.toLinearEquiv.toLinearMap),?_,?_,?_⟩
  · intro x i j hi _ v
    change ContinuousAt (fun y => w y • L (E.get p y (E.put i y v))) x
    by_cases h : x ∈ tsupport f
    · exact cw.continuousAt.smul (L.continuous.continuousAt.comp
        ((E.changeChart i p v).continuousAt
          (((E.isOpen i).inter (E.isOpen p)).mem_nhds ⟨hi,hs h⟩)))
    apply (continuousAt_const (y := (0 : Vec n))).congr
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h] with y hy
    rw [hw y hy,zero_smul]
  · intro x i j _ hj v
    change ContinuousAt (fun y => E.get j y (w y • E.put p y (L.symm v))) x
    simp only [map_smul]
    by_cases h : x ∈ tsupport f
    · exact cw.continuousAt.smul ((E.changeChart p j (L.symm v)).continuousAt
        (((E.isOpen p).inter (E.isOpen j)).mem_nhds ⟨hs h,hj⟩))
    apply (continuousAt_const (y := (0 : E.F j))).congr
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h] with y hy
    rw [hw y hy,zero_smul]
  · intro x v
    change w x • E.put p x (L.symm (w x • L (E.get p x v))) = _
    rw [map_smul,L.symm_apply_apply,map_smul,smul_smul]
    have e : w x * w x = (f x : ℂ) := by
      rw [show w x = (Real.sqrt (f x) : ℂ) from rfl,← Complex.ofReal_mul,
        Real.mul_self_sqrt (hf x)]
    rw [e]
    by_cases h : x ∈ tsupport f
    · rw [E.right p x (hs h) _]
    simp [image_eq_zero_of_notMem_tsupport h]

lemma factorOne [T2Space X] [CompactSpace X] (E : RealBundle t) : Factor E 1 := by
  classical
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover E.U E.isOpen
    (fun x _ => mem_iUnion.mpr ⟨x,E.mem x⟩)
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : T => E.U i.val) (fun i => E.isOpen i.val) (by
      intro x hx
      obtain ⟨i,h⟩ := mem_iUnion.mp (hT hx)
      obtain ⟨hi,hx⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩)
  have aux (s : Finset T) : Factor E (∑ i ∈ s, ⇑(ρ i)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact factorZero E
    | @insert i s h ih =>
      rw [Finset.sum_insert h]
      exact factorAdd (factorChart E _ _ (ρ.nonneg i) (hρ i)) ih
  have e : (∑ i : T, ⇑(ρ i)) = 1 := by
    funext x
    rw [Finset.sum_apply,← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ x)
  rw [← e]
  exact aux _

lemma scaleReg {m : FieldMap E F} (hm : ∀ x, RegularAt m x) (c : ℂ) :
    ∀ x, RegularAt (fun y => c • m y) x := by
  intro x i j hi hj v
  simp only [LinearMap.smul_apply,map_smul]
  exact continuousAt_const.smul (hm x i j hi hj v)

def imagPart (m : FieldMap E F) (hm : ∀ x, RegularAt m x) : Morph E F :=
  average _ (scaleReg hm Complex.I)

lemma imagPart_apply {m : FieldMap E F} (hm : ∀ x, RegularAt m x) (x : X) (v : E.F x) :
    (imagPart m hm).m x v = (2 : ℂ)⁻¹ • (Complex.I • m x v - Complex.I • twist m x v) := by
  simp only [imagPart,average,twist,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.comp_apply,map_smulₛₗ,map_neg,RingHom.id_apply,Complex.conj_I,neg_smul,sub_eq_add_neg]

lemma averaged_split {i : FieldMap E F} {r : FieldMap F E}
    (ci : ∀ x, RegularAt i x) (cr : ∀ x, RegularAt r x)
    (h : ∀ x v, r x (i x v) = v) (x : X) (v : E.F x) :
    (average r cr).m x ((average i ci).m x v) -
      (imagPart r cr).m x ((imagPart i ci).m x v) = v := by
  have hh : twist r x (twist i x v) = v := by
    apply eq_of_heq
    refine (move_heq E (t.square x) (E.lift _ (r _ (F.lift x (twist i x v))))).trans ?_
    rw [twist_right,h]
    exact E.square _ _
  rw [imagPart_apply,imagPart_apply]
  simp only [average,LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add,map_sub,hh,h]
  match_scalars <;> ring_nf <;> rw [Complex.I_sq] <;> ring

lemma concat_conj (n : ℕ) (v : Vec n × Vec n) :
    concat n n ((fun j => conj (v.1 j)), (fun j => conj (v.2 j))) =
      fun j => conj (concat n n v j) := by
  funext j
  change Sum.elim _ _ (finSumFinEquiv.symm j) = conj (Sum.elim _ _ (finSumFinEquiv.symm j))
  cases finSumFinEquiv.symm j <;> rfl

def doubled {n : ℕ} (i j : Morph E (trivial t n)) : Morph E (trivial t (n+n)) where
  m x := (concat n n).toLinearEquiv.toLinearMap.comp ((i.m x).prod (j.m x))
  real x v := by
    change concat n n (i.m _ (E.lift x v),j.m _ (E.lift x v)) = _
    erw [i.real x v,j.real x v]
    exact concat_conj n (i.m x v,j.m x v)
  cont a b v := (concat n n).continuous.comp_continuousOn
    ((i.cont a b v).prodMk (j.cont a b v))

def difference {n : ℕ} (r s : Morph (trivial t n) E) : Morph (trivial t (n+n)) E where
  m x := ((r.m x).coprod (-s.m x)).comp (concat n n).symm.toLinearEquiv.toLinearMap
  real x v := by
    let w := (concat n n).symm v
    change r.m _ ((concat n n).symm (fun j => conj (v j))).1 +
      -(s.m _ ((concat n n).symm (fun j => conj (v j))).2) =
        E.lift x (r.m x w.1 + -(s.m x w.2))
    have eq : (fun j => conj (v j)) =
        concat n n ((trivial t n).lift x w.1,(trivial t n).lift x w.2) := by
      refine Eq.trans ?_ (concat_conj n w).symm
      rw [show concat n n w = v from (concat n n).apply_symm_apply v]
    rw [eq,ContinuousLinearEquiv.symm_apply_apply]
    erw [r.real x w.1,s.real x w.2,map_add,map_neg]
  cont a b v := by
    let w := (concat n n).symm v
    change ContinuousOn (fun x => E.get b x (r.m x w.1 + -(s.m x w.2))) _
    simp only [map_add,map_neg]
    exact (r.cont a b w.1).add (s.cont a b w.2).neg

lemma retract [T2Space X] [CompactSpace X] (E : RealBundle t) :
    ∃ (n : ℕ) (i : Morph E (trivial t n)) (r : Morph (trivial t n) E),
      ∀ x v, r.m x (i.m x v) = v := by
  obtain ⟨n,i,r,ci,cr,h⟩ := factorOne E
  simp only [Pi.one_apply,Complex.ofReal_one,one_smul] at h
  refine ⟨n+n,doubled (average i ci) (imagPart i ci),
    difference (average r cr) (imagPart r cr),?_⟩
  intro x v
  let z : Vec n × Vec n := ((average i ci).m x v,(imagPart i ci).m x v)
  change ((average r cr).m x).coprod (-(imagPart r cr).m x)
    ((concat n n).symm (concat n n z)) = v
  erw [(concat n n).symm_apply_apply z]
  change (average r cr).m x ((average i ci).m x v) + -((imagPart r cr).m x ((imagPart i ci).m x v)) = v
  rw [← sub_eq_add_neg,averaged_split ci cr h]

structure Split (E : RealBundle t) (n : ℕ) where
  i : Morph E (trivial t n)
  r : Morph (trivial t n) E
  left : ∀ x v, r.m x (i.m x v) = v

namespace Split
variable {n : ℕ} (S : Split E n)

abbrev incl (x : X) : E.F x →ₗ[ℂ] Vec n := S.i.m x
abbrev proj (x : X) : Vec n →ₗ[ℂ] E.F x := S.r.m x

def ker (x : X) : Model := {carrier := LinearMap.ker (S.proj x)}

abbrev emb (x : X) : S.ker x →ₗ[ℂ] Vec n := (LinearMap.ker (S.proj x)).subtype

lemma proj_incl (x : X) (v : E.F x) : S.proj x (S.incl x v) = v := S.left x v
def rem (x : X) : Vec n →ₗ[ℂ] S.ker x :=
  (LinearMap.id - (S.incl x).comp (S.proj x)).codRestrict _ (by
    intro v
    change S.proj x (v - S.incl x (S.proj x v)) = 0
    rw [map_sub,S.proj_incl x _,sub_self])

lemma emb_rem (x : X) (v : Vec n) : S.emb x (S.rem x v) = v - S.incl x (S.proj x v) := rfl

lemma proj_emb (x : X) (v : S.ker x) : S.proj x (S.emb x v) = 0 :=
  (show ↥(LinearMap.ker (S.proj x)) from v).property

lemma emb_inj (x : X) : Function.Injective (S.emb x) :=
  (LinearMap.ker (S.proj x)).subtype_injective

lemma rem_emb (x : X) (v : S.ker x) : S.rem x (S.emb x v) = v := by
  apply S.emb_inj
  rw [emb_rem,proj_emb,map_zero,sub_zero]

lemma rem_cont (v : Vec n) : Continuous (fun x => S.emb x (S.rem x v)) := by
  have h (x : X) : RegularAt (fun y => (S.i.m y).comp (S.r.m y)) x :=
    compRegular x (fun a b ha hb w => (S.r.cont a b w).continuousAt
      ((((trivial t n).isOpen a).inter (E.isOpen b)).mem_nhds ⟨ha,hb⟩))
      (fun a b ha hb w => (S.i.cont a b w).continuousAt
      (((E.isOpen a).inter ((trivial t n).isOpen b)).mem_nhds ⟨ha,hb⟩))
  simp only [emb_rem]
  exact continuous_iff_continuousAt.mpr fun x =>
    continuousAt_const.sub (h x x x (mem_univ _) (mem_univ _) v)

abbrev source (p : X) := productModel (E.F p) (S.ker p)

def localMatrix (p x : X) : S.source p →L[ℂ] Vec n :=
  (((S.incl x).comp (E.put p x)).coprod
    ((S.emb x).comp ((S.rem x).comp (S.emb p)))).toContinuousLinearMap

lemma mat_apply (p x : X) (v : S.source p) :
    S.localMatrix p x v = S.incl x (E.put p x v.1) + S.emb x (S.rem x (S.emb p v.2)) := rfl

lemma mat_cont (p x : X) (h : x ∈ E.U p) : ContinuousAt (S.localMatrix p) x := by
  apply continuousAt_clm_apply.mpr
  intro v
  simp only [mat_apply]
  have c : ContinuousOn (fun y => S.incl y (E.put p y v.1)) (E.U p ∩ univ) :=
    S.i.cont p p v.1
  exact (c.continuousAt (((E.isOpen p).inter isOpen_univ).mem_nhds ⟨h,mem_univ _⟩)).add
    (S.rem_cont _).continuousAt

lemma mat_invertible (p : X) : (S.localMatrix p p).IsInvertible := by
  have h : Function.Bijective (S.localMatrix p p) := by
    let f : Vec n → S.source p := fun v : Vec n => (E.get p p (S.proj p v), S.rem p v)
    have hr : Function.RightInverse f (S.localMatrix p p) := by
      intro v
      rw [mat_apply]
      dsimp only [f]
      rw [E.right _ _ (E.mem p) _,rem_emb,emb_rem,add_sub_cancel]
    have hl : Function.LeftInverse f (S.localMatrix p p) := by
      intro v
      unfold f
      rw [mat_apply,map_add,S.proj_incl p _,proj_emb,add_zero,E.left _ _ (E.mem p) _]
      refine Prod.ext ?_ ?_
      · rfl
      apply S.emb_inj
      change S.emb p (S.rem p (_ + _)) = _
      rw [emb_rem,map_add,S.proj_incl p _,proj_emb,add_zero,rem_emb,add_sub_cancel_left]
    exact ⟨hl.injective,hr.surjective⟩
  exact ⟨(LinearEquiv.ofBijective (S.localMatrix p p).toLinearMap h).toContinuousLinearEquiv,rfl⟩

def domain (p : X) := {x | x ∈ E.U p ∧ (S.localMatrix p x).IsInvertible}

lemma open_domain (p : X) : IsOpen (S.domain p) := by
  let : CompleteSpace (S.source p) := FiniteDimensional.complete ℂ _
  refine isOpen_iff_mem_nhds.mpr fun x h => ?_
  exact inter_mem ((E.isOpen p).mem_nhds h.1)
    ((S.mat_cont p x h.1).eventually h.2.eventually_nhds)

lemma inv_cont (p x : X) (hx : x ∈ S.domain p) :
    ContinuousAt (fun y => (S.localMatrix p y).inverse) x := by
  apply continuousAt_clm_apply.mpr
  intro w
  apply inverseAt (D := S.source p) (H := (trivial t n).F x) (S.localMatrix p)
    (S.mat_cont p x hx.1) (fun y v => (S.localMatrix p y).inverse v) _ w
  filter_upwards [(S.open_domain p).mem_nhds hx] with y hy
  obtain ⟨e,he⟩ := hy.2
  refine ⟨e,he,fun v => ?_⟩
  erw [← he,ContinuousLinearMap.inverse_equiv]
  rfl

def put (p x : X) := (S.rem x).comp (S.emb p)
def get (p x : X) : S.ker x →ₗ[ℂ] S.ker p :=
  (LinearMap.snd ℂ (E.F p) (S.ker p)).comp
    ((S.localMatrix p x).inverse.toLinearMap.comp (S.emb x))

lemma get_put (p x : X) (h : x ∈ S.domain p) (v : S.ker p) :
    S.get p x (S.put p x v) = v := by
  let w : S.source p := (0,v)
  have eq : S.localMatrix p x w = S.emb x (S.put p x v) := by
    rw [mat_apply]
    simp only [w,map_zero,zero_add]
    rfl
  change ((S.localMatrix p x).inverse (S.emb x (S.put p x v))).2 = _
  rw [← eq,h.2.inverse_apply_self]

lemma put_get (p x : X) (h : x ∈ S.domain p) (v : S.ker x) :
    S.put p x (S.get p x v) = v := by
  let w := (S.localMatrix p x).inverse (S.emb x v)
  have eq : S.localMatrix p x w = S.emb x v := h.2.self_apply_inverse _
  rw [mat_apply] at eq
  have hz := congrArg (S.proj x) eq
  rw [map_add,proj_incl,proj_emb,proj_emb,add_zero] at hz
  rw [hz,map_zero,zero_add] at eq
  exact S.emb_inj x eq

def lift (x : X) : S.ker x →ₛₗ[starRingEnd ℂ] S.ker (t.act x) :=
  (((trivial t n).lift x).comp (S.emb x)).codRestrict (LinearMap.ker (S.proj (t.act x))) (by
    intro v
    change S.r.m _ ((trivial t n).lift x (S.emb x v)) = 0
    erw [S.r.real]
    change E.lift x (S.proj x (S.emb x v)) = _
    rw [proj_emb,map_zero])

lemma lift_sq (x : X) (v : S.ker x) : HEq (S.lift _ (S.lift x v)) v := by
  suffices ∀ y (w : S.ker y), y = x → S.emb y w = S.emb x v → HEq w v by
    apply this _ _ (t.square x)
    funext j
    exact star_star (S.emb x v j)
  rintro _ w rfl e
  exact heq_of_eq (S.emb_inj _ e)

def bundle : RealBundle t where
  F := S.ker
  U := S.domain
  isOpen := S.open_domain
  mem p := ⟨E.mem p,S.mat_invertible p⟩
  put := S.put
  get := S.get
  left := S.get_put
  right := S.put_get
  changeChart i j v x h :=
    ((S.inv_cont j x h.2).clm_apply (S.rem_cont (S.emb i v)).continuousAt).snd.continuousWithinAt
  lift := S.lift
  square := S.lift_sq
  continuous i j v x h := by
    have c : Continuous (fun y => fun k => conj (S.emb y (S.rem y (S.emb i v)) k)) :=
      continuous_pi fun k => ((continuous_apply k).comp (S.rem_cont _)).star
    exact (((S.inv_cont j _ h.2).comp t.cont.continuousAt).clm_apply
      c.continuousAt).snd.continuousWithinAt

def join : Morph (directSum E S.bundle) (trivial t n) where
  m x := (S.incl x).coprod (S.emb x)
  real x v := by
    change S.incl (t.act x) (E.lift x v.1) + S.emb _ (S.lift x v.2) =
      (trivial t n).lift x (S.incl x v.1 + S.emb x v.2)
    exact (congrArg₂ (fun a b : Vec n => a + b) (S.i.real x v.1)
      (show S.emb _ (S.lift x v.2) = (trivial t n).lift x (S.emb x v.2) from rfl)).trans
      (map_add ((trivial t n).lift x) _ _).symm
  cont i j v := by
    have h : ContinuousOn (fun x => S.incl x (E.put i x v.1)) (E.U i ∩ univ) :=
      S.i.cont i j v.1
    exact (h.mono (show (E.U i ∩ S.domain i) ∩ univ ⊆ E.U i ∩ univ from
      fun _ hx => ⟨hx.1.1,hx.2⟩)).add (S.rem_cont (S.emb i v.2)).continuousOn

lemma join_bij (x : X) : Function.Bijective (S.join.m x) := by
  let f : Vec n → S.source x := fun v => (S.proj x v,S.rem x v)
  have h : Function.RightInverse f (S.join.m x) := by
    intro v
    change S.incl x (S.proj x v) + S.emb x (S.rem x v) = v
    rw [emb_rem,add_sub_cancel]
  have k : Function.LeftInverse f (S.join.m x) := by
    intro v
    let w := S.incl x v.1 + S.emb x v.2
    have e : S.proj x w = v.1 := by
      unfold w
      erw [map_add,S.proj_incl,proj_emb,add_zero]
    refine Prod.ext e (S.emb_inj x ?_)
    change S.emb x (S.rem x w) = S.emb x v.2
    rw [emb_rem,e]
    exact add_sub_cancel_left _ _
  exact ⟨k.injective,h.surjective⟩

end Split

theorem complementCore : complementType.{u} := by
  intro X _ _ _ t E
  obtain ⟨n,i,r,h⟩ := retract E
  let S : Split E n := ⟨i,r,h⟩
  exact ⟨S.bundle,n,⟨isoOfBijective S.join S.join_bij⟩⟩

section Classes
open FreeAbelianGroup
variable {Y : Type u} [TopologicalSpace Y] {s : Action Y}

lemma of_iso (e : Iso E F) : ofBundle t E = ofBundle t F := by
  rw [← sub_eq_zero]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure (show Relation t _ from .iso E F e))

lemma of_sum (E F : RealBundle t) :
    ofBundle t (directSum E F) = ofBundle t E + ofBundle t F := by
  rw [← sub_eq_zero]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure (show Relation t _ from .sum E F))

def liftKR {G : Type*} [AddCommGroup G] (f : RealBundle t → G)
    (hi : ∀ {E F}, Iso E F → f E = f F)
    (hs : ∀ E F, f (directSum E F) = f E + f F) : KR0 t →+ G :=
  QuotientAddGroup.lift (relations t) (FreeAbelianGroup.lift f) (by
    rw [relations,AddSubgroup.closure_le]
    intro z hz
    change Relation t z at hz
    change FreeAbelianGroup.lift f z = 0
    cases hz with
    | iso E F e => simp [hi e]
    | sum E F => simp [hs])

lemma liftKR_of {G : Type*} [AddCommGroup G] (f : RealBundle t → G)
    (hi : ∀ {E F}, Iso E F → f E = f F)
    (hs : ∀ E F, f (directSum E F) = f E + f F) (E) :
    liftKR f hi hs (ofBundle t E) = f E :=
  FreeAbelianGroup.lift_apply_of _ _

def pullIso (e : Iso E F) (f : Map s t) : Iso (pull E f) (pull F f) where
  e x := e.e (f.f x)
  intertwine x v := by
    change e.e (f.f (s.act x)) (((f.eqv x).symm ▸ E.lift (f.f x) :
      E.F (f.f x) →ₛₗ[starRingEnd ℂ] E.F (f.f (s.act x))) v) =
      ((f.eqv x).symm ▸ F.lift (f.f x) :
      F.F (f.f x) →ₛₗ[starRingEnd ℂ] F.F (f.f (s.act x))) (e.e (f.f x) v)
    generalize f.eqv x = h
    generalize f.f (s.act x) = y at *
    subst y
    exact e.intertwine _ _
  continuous i j v := (e.continuous _ _ v).comp f.f.continuous.continuousOn (fun _ h => h)
  inverse i j v := (e.inverse _ _ v).comp f.f.continuous.continuousOn (fun _ h => h)

def pullSum (E F : RealBundle t) (f : Map s t) :
    Iso (pull (directSum E F) f) (directSum (pull E f) (pull F f)) where
  e x := LinearEquiv.refl _ _
  intertwine x v := by
    change (((f.eqv x).symm ▸ (directSum E F).lift (f.f x) :
      (directSum E F).F (f.f x) →ₛₗ[starRingEnd ℂ] (directSum E F).F (f.f (s.act x))) v) =
      (((f.eqv x).symm ▸ E.lift (f.f x) :
        E.F (f.f x) →ₛₗ[starRingEnd ℂ] E.F (f.f (s.act x))) v.1,
       ((f.eqv x).symm ▸ F.lift (f.f x) :
        F.F (f.f x) →ₛₗ[starRingEnd ℂ] F.F (f.f (s.act x))) v.2)
    generalize f.eqv x = h
    generalize f.f (s.act x) = y at *
    subst y
    rfl
  continuous := (pull (directSum E F) f).changeChart
  inverse := (pull (directSum E F) f).changeChart

def pullKR (f : Map s t) : KR0 t →+ KR0 s :=
  liftKR (fun E => ofBundle s (pull E f)) (fun e => of_iso (pullIso e f))
    (fun E F => (of_iso (pullSum E F f)).trans (of_sum _ _))

lemma pulls (f : Map s t) : Pulls f (pullKR f) := fun E =>
  FreeAbelianGroup.lift_apply_of (fun D => ofBundle s (pull D f)) E

lemma rank_of (x : X) (E : RealBundle t) :
    rankAt t x (ofBundle t E) = (Module.finrank ℂ (E.F x) : ℤ) :=
  FreeAbelianGroup.lift_apply_of (fun D : RealBundle t => (Module.finrank ℂ (D.F x) : ℤ)) E

def forget (a : Triple A) := ofBundle t a.E - ofBundle t a.F

lemma forget_plus (a b : Triple A) : forget (plus a b) = forget a + forget b := by
  change ofBundle t (directSum a.E b.E) - ofBundle t (directSum a.F b.F) = _
  rw [of_sum,of_sum]
  unfold forget
  abel

lemma forget_res {B : Locus s} {a : Triple A} {b : Triple B} {f : Map t s}
    {h : MapsTo f.f A.set B.set} (e : Restricts a b f h) :
    forget a = pullKR f (forget b) := by
  obtain ⟨l,r,_⟩ := e
  unfold forget
  rw [map_sub,pulls f _,pulls f _,of_iso l,of_iso r]

lemma forget_rel [CompactSpace X] [T2Space X] {a b : Triple A} (h : Rel a b) :
    forget a = forget b := by
  induction h with
  | iso h =>
    obtain ⟨l,r,_⟩ := h
    unfold forget
    rw [of_iso l,of_iso r]
    rfl
  | path c h k =>
    obtain ⟨l,r,_⟩ := h
    obtain ⟨l',r',_⟩ := k
    unfold forget
    rw [of_iso l,of_iso r,of_iso l',of_iso r',
      of_iso (homotopyCore t c.E).some,of_iso (homotopyCore t c.F).some]
  | stabilize a D =>
    rw [forget_plus]
    change forget a = forget a + (ofBundle t D - ofBundle t D)
    rw [sub_self,add_zero]
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | add _ _ ih ik => rw [forget_plus,forget_plus,ih,ik]

end Classes

def sumIso {G H : RealBundle t} (e : Iso E F) (d : Iso G H) :
    Iso (directSum E G) (directSum F H) where
  e x := (e.e x).prodCongr (d.e x)
  intertwine x v := Prod.ext (e.intertwine x v.1) (d.intertwine x v.2)
  continuous i j v :=
    ((e.continuous i j v.1).mono (fun _ h => ⟨h.1.1,h.2.1⟩)).prodMk
      ((d.continuous i j v.2).mono (fun _ h => ⟨h.1.2,h.2.2⟩))
  inverse i j v :=
    ((e.inverse i j v.1).mono (fun _ h => ⟨h.1.1,h.2.1⟩)).prodMk
      ((d.inverse i j v.2).mono (fun _ h => ⟨h.1.2,h.2.2⟩))

def swap (E F : RealBundle t) : Iso (directSum E F) (directSum F E) where
  e _ := LinearEquiv.prodComm ℂ _ _
  intertwine _ _ := rfl
  continuous i j v :=
    ((F.changeChart i j v.2).mono (fun _ h => ⟨h.1.2,h.2.1⟩)).prodMk
      ((E.changeChart i j v.1).mono (fun _ h => ⟨h.1.1,h.2.2⟩))
  inverse i j v :=
    ((E.changeChart i j v.2).mono (fun _ h => ⟨h.1.2,h.2.1⟩)).prodMk
      ((F.changeChart i j v.1).mono (fun _ h => ⟨h.1.1,h.2.2⟩))

def assoc (E F G : RealBundle t) :
    Iso (directSum (directSum E F) G) (directSum E (directSum F G)) where
  e _ := LinearEquiv.prodAssoc ℂ _ _ _
  intertwine _ _ := rfl
  continuous i j v :=
    ((E.changeChart i j v.1.1).mono (fun _ h => ⟨h.1.1.1,h.2.1⟩)).prodMk
      (((F.changeChart i j v.1.2).mono (fun _ h => ⟨h.1.1.2,h.2.2.1⟩)).prodMk
        ((G.changeChart i j v.2).mono (fun _ h => ⟨h.1.2,h.2.2.2⟩)))
  inverse i j v :=
    (((E.changeChart i j v.1).mono (fun _ h => ⟨h.1.1,h.2.1.1⟩)).prodMk
      ((F.changeChart i j v.2.1).mono (fun _ h => ⟨h.1.2.1,h.2.1.2⟩))).prodMk
        ((G.changeChart i j v.2.2).mono (fun _ h => ⟨h.1.2.2,h.2.2⟩))

def dropZero (E : RealBundle t) : Iso (directSum (trivial t 0) E) E :=
  isoOfBijective {
    m := fun _ => LinearMap.snd ℂ _ _
    real := fun _ _ => rfl
    cont := fun i j v => (E.changeChart i j v.2).mono (fun _ h => ⟨h.1.2,h.2⟩) }
    (fun _ => ⟨fun _ _ h => Prod.ext (funext fun j => Fin.elim0 j) h,
      fun v => ⟨(0,v),rfl⟩⟩)

def bundleSetoid (t : Action X) : Setoid (RealBundle t) :=
  ⟨fun E F => Nonempty (Iso E F),fun E => ⟨isoRefl E⟩,
    fun e => e.map isoSymm,fun e d => e.elim fun i => d.map (isoTrans i)⟩

def Mon (t : Action X) := Quotient (bundleSetoid t)
def pos (E : RealBundle t) : Mon t := Quotient.mk _ E

instance : Add (Mon t) := ⟨Quotient.map₂ directSum (by
  rintro _ _ ⟨e⟩ _ _ ⟨d⟩
  exact ⟨sumIso e d⟩)⟩
instance : Zero (Mon t) := ⟨pos (trivial t 0)⟩

lemma pos_iso (e : Iso E F) : pos E = pos F := Quotient.sound ⟨e⟩

instance : AddCommMonoid (Mon t) where
  add_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact pos_iso (assoc a b c)
  add_comm := by
    rintro ⟨a⟩ ⟨b⟩
    exact pos_iso (swap a b)
  zero_add := by
    rintro ⟨a⟩
    exact pos_iso (dropZero a)
  add_zero := by
    rintro ⟨a⟩
    exact pos_iso (isoTrans (swap a _) (dropZero a))
  nsmul := nsmulRec

lemma stable (h : ofBundle t E = ofBundle t F) :
    ∃ D, Nonempty (Iso (directSum E D) (directSum F D)) := by
  let j : Mon t →+ Algebra.GrothendieckAddGroup (Mon t) := Algebra.GrothendieckAddGroup.of
  let g := liftKR (fun V : RealBundle t => j (pos V)) (fun e => congrArg j (pos_iso e))
    (fun V W => map_add j (pos V) (pos W))
  have eq : j (pos E) = j (pos F) := by
    have z := congrArg g h
    unfold g at z
    erw [liftKR_of,liftKR_of] at z
    exact z
  obtain ⟨⟨⟨D⟩,_⟩,hd⟩ :=
    (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (Mon t))).eq_iff_exists.mp eq
  change pos D + pos E = pos D + pos F at hd
  rw [add_comm,add_comm (pos D)] at hd
  exact ⟨D,Quotient.exact (show pos (directSum E D) = pos (directSum F D) from hd)⟩

lemma normal [CompactSpace X] [T2Space X] (z : KR0 t) :
    ∃ E n, z = ofBundle t E - ofBundle t (trivial t n) := by
  have h : ∃ E F, z = ofBundle t E - ofBundle t F := by
    induction z using QuotientAddGroup.induction_on with
    | _ a =>
      change ∃ E F, (QuotientAddGroup.mk' (relations t)) a = ofBundle t E - ofBundle t F
      induction a using FreeAbelianGroup.induction_on with
      | zero => exact ⟨one t,one t,by rw [map_zero,sub_self]⟩
      | of E =>
        refine ⟨directSum E E,E,?_⟩
        rw [of_sum,add_sub_cancel_right]
        rfl
      | neg _ ih =>
        obtain ⟨E,F,h⟩ := ih
        exact ⟨F,E,by rw [map_neg,h,neg_sub]⟩
      | add _ _ ha hb =>
        obtain ⟨E,F,h⟩ := ha
        obtain ⟨G,H,k⟩ := hb
        exact ⟨directSum E G,directSum F H,by rw [map_add,h,k,of_sum,of_sum]; abel⟩
  obtain ⟨E,F,h⟩ := h
  obtain ⟨D,n,⟨e⟩⟩ := complementCore t F
  exact ⟨directSum E D,n,by rw [h,← of_iso e,of_sum,of_sum,add_sub_add_right_eq_sub]⟩


section FixedVectors

variable (V : RealBundle (fixed X)) (x : X)

def tau : V.F x →ₛₗ[starRingEnd ℂ] V.F x := V.lift x

lemma tau_sq (v : V.F x) : tau V x (tau V x v) = v := eq_of_heq (V.square x v)

def invariant : Submodule ℝ (V.F x) where
  carrier := {v | tau V x v = v}
  zero_mem' := map_zero _
  add_mem' := by
    intro a b ha hb
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) ha hb)
  smul_mem' := by
    intro r v hv
    change tau V x (r • v) = r • v
    rw [← Complex.coe_smul, map_smulₛₗ,Complex.conj_ofReal,show tau V x v = v from hv]

def realPart (v : V.F x) : invariant V x :=
  ⟨(2 : ℂ)⁻¹ • (v + tau V x v),by
    change tau V x _ = _
    rw [map_smulₛₗ,map_inv₀,map_ofNat,map_add,tau_sq,add_comm]⟩

lemma realPart_eq (v : invariant V x) : realPart V x v = v := by
  apply Subtype.ext
  change (2 : ℂ)⁻¹ • (v.val + tau V x v.val) = v.val
  rw [show tau V x v.val = v.val from v.property,← two_smul ℂ,
    inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

def decompose : (↥(invariant V x) × ↥(invariant V x)) ≃ₗ[ℝ] V.F x where
  toFun p := p.1.val + Complex.I • p.2.val
  invFun v := (realPart V x v,realPart V x (-Complex.I • v))
  left_inv p := by
    have ha : tau V x p.1.val = p.1.val := p.1.property
    have hb : tau V x p.2.val = p.2.val := p.2.property
    apply Prod.ext <;> apply Subtype.ext
    · change (2 : ℂ)⁻¹ • (_ + tau V x (p.1.val + Complex.I • p.2.val)) = p.1.val
      rw [map_add,ha,map_smulₛₗ,hb,Complex.conj_I]
      module
    · change (2 : ℂ)⁻¹ • (_ + tau V x (-Complex.I • (p.1.val + Complex.I • p.2.val))) = p.2.val
      rw [map_smulₛₗ,map_neg,Complex.conj_I,neg_neg,map_add,ha,map_smulₛₗ,hb,Complex.conj_I]
      match_scalars <;> ring_nf
      rw [Complex.I_sq]
      ring
  right_inv v := by
    change (2 : ℂ)⁻¹ • (v + tau V x v) + Complex.I • ((2 : ℂ)⁻¹ •
      (-Complex.I • v + tau V x (-Complex.I • v))) = v
    rw [map_smulₛₗ,map_neg,Complex.conj_I]
    match_scalars <;> ring_nf <;> rw [Complex.I_sq] <;> ring
  map_add' p q := by
    change p.1.val + q.1.val + Complex.I • (p.2.val + q.2.val) = _
    rw [smul_add]
    abel
  map_smul' r p := by
    change r • p.1.val + Complex.I • (r • p.2.val) = r • (p.1.val + Complex.I • p.2.val)
    rw [smul_add,smul_comm r Complex.I]

lemma invariant_rank : Module.finrank ℝ (invariant V x) = Module.finrank ℂ (V.F x) := by
  have h := (decompose V x).finrank_eq
  rw [Module.finrank_prod, ← Module.finrank_mul_finrank ℝ ℂ (V.F x),Complex.finrank_real_complex] at h
  omega

lemma realPart_cont (i j : X) (v : V.F i) :
    ContinuousOn (fun y => V.get j y (realPart V y (V.put i y v)).val) (V.U i ∩ V.U j) := by
  have c : ContinuousOn (fun y => V.get j y (tau V y (V.put i y v))) (V.U i ∩ V.U j) :=
    V.continuous i j v
  simp only [realPart,map_smul,map_add]
  exact continuousOn_const.smul ((V.changeChart i j v).add c)

end FixedVectors

def inclusion (A : Locus t) : Map (subAction A) t :=
  ⟨⟨Subtype.val,continuous_subtype_val⟩,fun _ => rfl⟩

def seamIso (a : Seam E F A) :
    Iso (pull E (inclusion A)) (pull F (inclusion A)) where
  e := a.e
  intertwine := a.real
  continuous i j v := a.cont i.val j.val v
  inverse i j v := a.back i.val j.val v

lemma iso_cont_sub (e : Iso (pull E (inclusion A)) (pull F (inclusion A)))
    (i j : X) (v : E.F i) :
    ContinuousOn (fun x : A.set => F.get j x.val (e.e x (E.put i x.val v)))
      (Subtype.val ⁻¹' (E.U i ∩ F.U j)) := by
  intro x hx
  let p := x.val
  let b := fun y : A.set => E.get p y.val (E.put i y.val v)
  have cb : ContinuousAt b x :=
    ((E.changeChart i p v).continuousAt
      (((E.isOpen i).inter (E.isOpen p)).mem_nhds ⟨hx.1,E.mem p⟩)).comp
      continuous_subtype_val.continuousAt
  let M := fun y : A.set => (F.get p y.val).comp ((e.e y).toLinearMap.comp (E.put p y.val))
  have cm : ContinuousAt (fun y => M y (b y)) x :=
    evalAt (D := E.F p) (H := F.F p) M (regIso e x x x (E.mem p) (F.mem p)) cb
  apply ContinuousAt.continuousWithinAt
  apply (evalAt (D := F.F p) (H := F.F j)
    (fun y : A.set => (F.get j y.val).comp (F.put p y.val))
    (fun w => ((F.changeChart p j w).continuousAt
      (((F.isOpen p).inter (F.isOpen j)).mem_nhds ⟨F.mem p,hx.2⟩)).comp
        continuous_subtype_val.continuousAt) cm).congr
  filter_upwards [(((E.isOpen p).inter (F.isOpen p)).preimage
    (continuous_subtype_val (p := fun y => y ∈ A.set))).mem_nhds
      (show x.val ∈ E.U p ∩ F.U p from ⟨E.mem p,F.mem p⟩)] with y hy
  change F.get j y.val (F.put p y.val (F.get p y.val
    (e.e y (E.put p y.val (E.get p y.val (E.put i y.val v)))))) = _
  erw [E.right p y.val hy.1 _,F.right p y.val hy.2 _]

def isoSeam (e : Iso (pull E (inclusion A)) (pull F (inclusion A))) : Seam E F A :=
  ⟨e.e,e.intertwine,iso_cont_sub e,iso_cont_sub (isoSymm e)⟩

def restrictTrivial (A : Locus t) (n : ℕ) :
    Iso (pull (trivial t n) (inclusion A)) (trivial (subAction A) n) :=
  isoRefl _

lemma stableTrivial [CompactSpace X] [T2Space X] (h : ofBundle t E = ofBundle t F) :
    ∃ n, Nonempty (Iso (directSum E (trivial t n)) (directSum F (trivial t n))) := by
  obtain ⟨D,⟨d⟩⟩ := stable h
  obtain ⟨W,n,⟨e⟩⟩ := complementCore t D
  let a := fun V : RealBundle t => isoTrans (assoc V D W) (sumIso (isoRefl V) e)
  exact ⟨n,⟨isoTrans (isoSymm (a E)) (isoTrans (sumIso d (isoRefl W)) (a F))⟩⟩

theorem forget_range [CompactSpace X] [T2Space X] (A : Locus t) :
    range (@forget X _ t A) = (pullKR (inclusion A)).ker := by
  ext z
  change _ ↔ pullKR (inclusion A) z = 0
  constructor
  · rintro ⟨a,rfl⟩
    unfold forget
    rw [map_sub,pulls _ _,pulls _ _,sub_eq_zero]
    exact of_iso (seamIso a.a)
  · intro h
    obtain ⟨E,n,rfl⟩ := normal z
    let F := trivial t n
    rw [map_sub,pulls _ _,pulls _ _,sub_eq_zero] at h
    let : CompactSpace A.set := isCompact_iff_compactSpace.mp A.closed.isCompact
    obtain ⟨k,⟨e⟩⟩ := stableTrivial h
    let D := trivial t k
    let a := isoSeam (E := directSum E D) (F := directSum F D)
      (A := A) (isoTrans (pullSum E D _) (isoTrans e (isoSymm (pullSum F D _))))
    refine ⟨⟨_,_,a⟩,?_⟩
    change ofBundle _ (directSum E D) - ofBundle _ (directSum F D) = _
    rw [of_sum,of_sum,add_sub_add_right_eq_sub]

def reframe (a : Triple A) {G H : RealBundle t} (l : Iso a.E G) (r : Iso a.F H) :
    Seam G H A :=
  isoSeam (isoTrans (pullIso (isoSymm l) _) (isoTrans (seamIso a.a) (pullIso r _)))

lemma rel_reframe (a : Triple A) {G H : RealBundle t} (l : Iso a.E G) (r : Iso a.F H) :
    Rel a ⟨G,H,reframe a l r⟩ := by
  refine .iso ⟨l,r,?_⟩
  intro x v
  change r.e x.val (a.a.e x v) = r.e x.val (a.a.e x ((l.e x.val).symm (l.e x.val v)))
  rw [LinearEquiv.symm_apply_apply]

theorem forget_zero [CompactSpace X] [T2Space X] (a : Triple A) :
    forget a = 0 ↔ ∃ (n : ℕ) (g : Seam (trivial t n) (trivial t n) A),
      Rel a ⟨_,_,g⟩ := by
  constructor
  · intro h
    obtain ⟨D,⟨e⟩⟩ := stable (sub_eq_zero.mp h)
    obtain ⟨W,n,⟨l⟩⟩ := complementCore t (directSum a.F D)
    let b := plus a (neutral A D)
    let c := plus b (neutral A W)
    let r : Iso c.E (trivial t n) := isoTrans (sumIso e (isoRefl W)) l
    exact ⟨n,reframe c r l,.trans (.stabilize a D)
      (.trans (.stabilize b W) (rel_reframe c r l))⟩
  · rintro ⟨n,g,h⟩
    rw [forget_rel h]
    exact sub_self _

lemma descent_forget (a : Triple A) {G : RealBundle (quotient A).action} {n : ℕ}
    (h : Descends a G n) :
    pullKR (collapseMap A) (ofBundle _ G - ofBundle _ (trivial _ n)) = forget a := by
  obtain ⟨D,l,r,_,_,_⟩ := h
  rw [map_sub,pulls _ _,pulls _ _,← of_iso l]
  have e : Iso (pull (trivial (quotient A).action n) (collapseMap A)) (trivial t n) := by
    refine ⟨fun _ => LinearEquiv.refl _ _,?_,fun _ _ _ => continuousOn_const,
      fun _ _ _ => continuousOn_const⟩
    intro x v
    let f := collapseMap A
    let B := trivial (quotient A).action n
    change ((f.eqv x).symm ▸ B.lift (f.f x) :
      B.F (f.f x) →ₛₗ[starRingEnd ℂ] B.F (f.f (t.act x))) v = _
    generalize f.eqv x = e
    generalize f.f (t.act x) = y at *
    subst y
    rfl
  rw [of_iso e,← of_iso r]
  change ofBundle _ (directSum a.E D) - ofBundle _ (directSum a.F D) = _
  rw [of_sum,of_sum,add_sub_add_right_eq_sub]
  rfl


lemma fixedFrame (V : RealBundle (fixed X)) (x : X) (n : ℕ)
    (h : Module.finrank ℂ (V.F x) = n) :
    ∃ e : Vec n ≃ₗ[ℂ] V.F x, ∀ v, tau V x (e v) = e (fun j => conj (v j)) := by
  let B := Module.finBasisOfFinrankEq ℝ (invariant V x) ((invariant_rank V x).trans h)
  let L : Vec n →ₗ[ℂ] V.F x := ∑ j, (LinearMap.proj j).smulRight (B j).val
  have app (v : Vec n) : L v = ∑ j, v j • (B j).val := by
    simp only [L,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
  have real (w : invariant V x) : L (fun j => (B.repr w j : ℂ)) = w.val := by
    rw [app]
    simpa only [map_sum,map_smul,Complex.coe_smul,Submodule.subtype_apply] using
      congrArg (invariant V x).subtype (B.sum_repr w)
  have hs : Function.Surjective L := by
    intro w
    obtain ⟨⟨a,b⟩,rfl⟩ := (decompose V x).surjective w
    refine ⟨(fun j => (B.repr a j : ℂ)) + Complex.I • (fun j => (B.repr b j : ℂ)),?_⟩
    rw [map_add,map_smul,real,real]
    rfl
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℂ (Vec n) = Module.finrank ℂ (V.F x) by simp [Vec,h])).mpr hs
  refine ⟨LinearEquiv.ofBijective L ⟨hi,hs⟩,fun v => ?_⟩
  change tau V x (L v) = L _
  rw [app,app,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smulₛₗ,show tau V x (B j).val = (B j).val from (B j).property]

variable {Y : Type u} [TopologicalSpace Y] {s : Action Y}

lemma liftPull_heq (G : RealBundle s) (f : Map t s) (x : X) (v : G.F (f.f x)) :
    HEq ((pull G f).lift x v) (G.lift (f.f x) v) := by
  change HEq (((f.eqv x).symm ▸ G.lift (f.f x) :
    G.F (f.f x) →ₛₗ[starRingEnd ℂ] G.F (f.f (t.act x))) v) _
  generalize f.eqv x = h
  generalize f.f (t.act x) = y at *
  subst y
  rfl

lemma pointFrame (G : RealBundle s) (y : Y) (hy : s.act y = y) (n : ℕ)
    (h : Module.finrank ℂ (G.F y) = n) :
    ∃ e : Vec n ≃ₗ[ℂ] G.F y, ∀ v, HEq (G.lift y (e v)) (e (fun j => conj (v j))) := by
  let f : Map (fixed Y) s := ⟨ContinuousMap.const Y y,fun _ => hy.symm⟩
  obtain ⟨e,he⟩ := fixedFrame (pull G f) y n h
  exact ⟨e,fun v => (liftPull_heq G f y (e v)).symm.trans (heq_of_eq (he v))⟩

open JointGeometry.Spectra.Specs in
lemma castPoint {B C : Pointed.{u}} (e : B = C) (g : Map t C.action) (x : X)
    (h : g.f x = C.base.point) : (Eq.mpr (congrArg (fun Y : Pointed.{u} => Map t Y.action) e) g).f x = B.base.point := by
  subst C
  exact h

open JointGeometry.Spectra.Specs in
lemma collapse_eq (A : Locus t) (x : A.set) :
    (collapseMap A).f x.val = (quotient A).base.point := by
  classical
  have h : A.set.Nonempty := ⟨_,x.property⟩
  unfold collapseMap quotient RealSpec.pairSpace
  simp only [h,dite_eq_left]
  apply castPoint (B := quotient A) (C := collapse t A.set ⟨_,h.choose_spec⟩ A.inv)
    (by unfold quotient RealSpec.pairSpace; rw [dite_eq_left h])
    ⟨⟨Quot.mk (collapseRel (· ∈ A.set)),continuous_quot_mk⟩,fun _ => rfl⟩
  exact Quot.sound (r := collapseRel (· ∈ A.set)) (a := x.val) (b := h.choose) ⟨x.property,h.choose_spec⟩

lemma quotient_compact [CompactSpace X] (A : Locus t) : CompactSpace (quotient A).base := by
  have e : (quotient A).base = BundleKSpec.pairSpace A.set A.closed := by
    classical
    unfold quotient RealSpec.pairSpace BundleKSpec.pairSpace
    by_cases h : A.set.Nonempty <;> simp only [h,dite_eq_left,dite_eq_right,not_false_eq_true]
    rfl
  rw [e]
  exact Gluing.compactPair A.closed

lemma quotient_haus [CompactSpace X] [T2Space X] (A : Locus t) : T2Space (quotient A).base := by
  have e : (quotient A).base = BundleKSpec.pairSpace A.set A.closed := by
    classical
    unfold quotient RealSpec.pairSpace BundleKSpec.pairSpace
    by_cases h : A.set.Nonempty <;> simp only [h,dite_eq_left,dite_eq_right,not_false_eq_true]
    rfl
  rw [e]
  exact Gluing.hausdorffPair A.closed

lemma transport_heq (E : RealBundle t) {x y : X} (h : x = y) (v : E.F x) :
    HEq (transport E h v) v := by subst y; rfl

lemma seam_of_constant (G : RealBundle s) (f : Map t s) (A : Locus t)
    (y : Y) (hc : ∀ x : A.set, f.f x.val = y) {n : ℕ}
    (e : Vec n ≃ₗ[ℂ] G.F y)
    (he : ∀ v, HEq (G.lift y (e v)) (e (fun j => conj (v j)))) :
    ∃ a : Seam (pull G f) (trivial t n) A,
      ∀ x v, HEq v (e (a.e x v)) := by
  let b := fun x : A.set => (transport G (hc x)).trans e.symm
  have hb (x : A.set) (v : G.F (f.f x.val)) : HEq v (e (b x v)) := by
    unfold b
    rw [LinearEquiv.trans_apply,e.apply_symm_apply]
    exact (transport_heq G (hc x) v).symm
  refine ⟨⟨b,?_,?_,?_⟩,hb⟩
  · intro x v
    apply e.injective
    let z : A.set := ⟨_,A.inv _ x.property⟩
    exact eq_of_heq ((hb z ((pull G f).lift x.val v)).symm.trans
      ((liftPull_heq G f x.val v).trans ((lift_heq G (hc x) (hb x v)).trans (he (b x v)))))
  · intro i j v
    refine (continuousOn_const (c := e.symm (G.put (f.f i) y v))).congr ?_
    intro x _
    change e.symm (transport G (hc x) (G.put (f.f i) (f.f x.val) v)) = _
    suffices ∀ z (h : z = y), transport G h (G.put (f.f i) z v) = G.put (f.f i) y v from
      congrArg e.symm (this _ (hc x))
    rintro _ rfl
    rfl
  · intro i j v
    refine (continuousOn_const (c := G.get (f.f j) y (e v))).congr ?_
    intro x _
    change G.get (f.f j) (f.f x.val) ((transport G (hc x)).symm (e v)) = _
    suffices ∀ z (h : z = y), G.get (f.f j) z ((transport G h).symm (e v)) =
        G.get (f.f j) y (e v) from this _ (hc x)
    rintro _ rfl
    rfl

def removeZero (E : RealBundle t) : Iso (directSum E (trivial t 0)) E :=
  isoTrans (swap _ _) (dropZero _)

theorem represents_all [T2Space X] [CompactSpace X] (A : Locus t) (z : K A) :
    ∃ (a : Triple A), ∃ G n, Descends a G n ∧
      z.val = ofBundle _ G - ofBundle _ (trivial (quotient A).action n) := by
  let B := quotient A
  let : CompactSpace B.base := quotient_compact A
  let : T2Space B.base := quotient_haus A
  obtain ⟨G,n,h⟩ := normal z.val
  have hr : Module.finrank ℂ (G.F B.base.point) = n := by
    have hz : rankAt B.action B.base.point z.val = 0 := z.property
    rw [h,map_sub,rank_of,rank_of,sub_eq_zero] at hz
    change (_ : ℤ) = (Module.finrank ℂ (Fin n → ℂ) : ℤ) at hz
    simpa using hz
  obtain ⟨e,he⟩ := pointFrame G B.base.point B.fixed n hr
  obtain ⟨a,ha⟩ := seam_of_constant G (collapseMap A) A B.base.point (collapse_eq A) e he
  exact ⟨⟨_,_,a⟩,G,n,⟨trivial t 0,removeZero _,removeZero _,e,he,fun x v => ha x v.1⟩,h⟩


namespace Image
variable {n : ℕ}

structure Projector (t : Action X) (n : ℕ) where
  P : X → Vec n →L[ℂ] Vec n
  cont : Continuous P
  idem : ∀ x v, P x (P x v) = P x v
  real : ∀ x v, P (t.act x) (star v) = star (P x v)

variable (D : Projector t n)

def space (x : X) : Model := { carrier := LinearMap.range (D.P x).toLinearMap }

abbrev inc (x : X) : space D x →ₗ[ℂ] Vec n :=
  (LinearMap.range (D.P x).toLinearMap).subtype

def project (x : X) : Vec n →ₗ[ℂ] space D x := (D.P x).toLinearMap.rangeRestrict

lemma inc_inj (x : X) : Function.Injective (inc D x) :=
  (LinearMap.range (D.P x).toLinearMap).subtype_injective

lemma inc_project (x : X) (v : Vec n) : inc D x (project D x v) = D.P x v := rfl

lemma fix_inc (x : X) (v : space D x) : D.P x (inc D x v) = inc D x v := by
  obtain ⟨w,hw⟩ := (show ↥(LinearMap.range (D.P x).toLinearMap) from v).property
  change D.P x w = inc D x v at hw
  rw [← hw,D.idem]

def bridge (p x : X) : Vec n →L[ℂ] Vec n :=
  (D.P x).comp (D.P p) + (1 - D.P x).comp (1 - D.P p)

lemma bridge_apply (p x : X) (v : Vec n) : bridge D p x v =
    D.P x (D.P p v) + ((v - D.P p v) - D.P x (v - D.P p v)) := rfl

lemma bridge_cont (p : X) : Continuous (bridge D p) :=
  (D.cont.clm_comp continuous_const).add ((continuous_const.sub D.cont).clm_comp continuous_const)

lemma diagonal (p : X) : (bridge D p p).IsInvertible := by
  have h : bridge D p p = (ContinuousLinearEquiv.refl ℂ (Vec n) : Vec n →L[ℂ] Vec n) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [bridge_apply,map_sub,D.idem]
    change _ = v
    abel
  rw [h]
  exact ⟨_,rfl⟩

lemma intertwines (p x : X) (v : Vec n) :
    bridge D p x (D.P p v) = D.P x (bridge D p x v) := by
  rw [bridge_apply,bridge_apply,D.idem,sub_self,map_zero,sub_zero,add_zero,
    map_add,map_sub,D.idem,D.idem,sub_self,add_zero]

def domain (p : X) := {x | (bridge D p x).IsInvertible}

lemma domain_open (p : X) : IsOpen (domain D p) :=
  ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (bridge_cont D p)

lemma inverse_cont (p x : X) (h : x ∈ domain D p) :
    ContinuousAt (fun y => (bridge D p y).inverse) x := by
  apply continuousAt_clm_apply.mpr
  intro v
  apply inverseAt (D := (trivial t n).F p) (H := (trivial t n).F p) (bridge D p)
    (bridge_cont D p).continuousAt (fun y w => (bridge D p y).inverse w) _ v
  filter_upwards [(domain_open D p).mem_nhds h] with y hy
  obtain ⟨e,he⟩ := hy
  refine ⟨e,he,fun w => ?_⟩
  erw [← he,ContinuousLinearMap.inverse_equiv]
  rfl

def put (p x : X) := (project D x).comp (inc D p)
def get (p x : X) := (project D p).comp ((bridge D p x).inverse.toLinearMap.comp (inc D x))

lemma bridge_inc (p x : X) (v : space D p) :
    bridge D p x (inc D p v) = inc D x (put D p x v) := by
  rw [bridge_apply,fix_inc,sub_self,map_zero,sub_zero,add_zero]
  rfl

lemma left (p x : X) (h : (bridge D p x).IsInvertible) (v : space D p) :
    get D p x (put D p x v) = v := by
  apply inc_inj
  change D.P p ((bridge D p x).inverse (inc D x (put D p x v))) = _
  rw [← bridge_inc,h.inverse_apply_self,fix_inc]

lemma right (p x : X) (h : (bridge D p x).IsInvertible) (v : space D x) :
    put D p x (get D p x v) = v := by
  apply inc_inj
  rw [← bridge_inc]
  change bridge D p x (D.P p ((bridge D p x).inverse (inc D x v))) = _
  rw [intertwines,h.self_apply_inverse,fix_inc]

def lift (x : X) : space D x →ₛₗ[starRingEnd ℂ] space D (t.act x) :=
  (((trivial t n).lift x).comp (inc D x)).codRestrict (LinearMap.range (D.P (t.act x)).toLinearMap)
    (fun v => ⟨star (inc D x v),by
      change D.P (t.act x) (star (inc D x v)) = star (inc D x v)
      rw [D.real,fix_inc]⟩)

lemma lift_sq (x : X) (v : space D x) : HEq (lift D _ (lift D x v)) v := by
  suffices ∀ y (w : space D y), y = x → inc D y w = inc D x v → HEq w v by
    apply this _ _ (t.square x)
    exact star_star (inc D x v)
  rintro _ w rfl e
  exact heq_of_eq (inc_inj D _ e)

lemma get_cont {Z : Type u} [TopologicalSpace Z] (f : C(Z,X)) (p : X) {z : Z}
    (h : f z ∈ domain D p) (v : ∀ y, space D (f y))
    (hv : ContinuousAt (fun y => inc D (f y) (v y)) z) :
    ContinuousAt (fun y => get D p (f y) (v y)) z :=
  (project D p).continuous_of_finiteDimensional.continuousAt.comp
    (((inverse_cont D p _ h).comp f.continuous.continuousAt).clm_apply hv)

def bundle : RealBundle t where
  F := space D
  U := domain D
  isOpen := domain_open D
  mem := diagonal D
  put := put D
  get := get D
  left := left D
  right := right D
  changeChart i j v _ h := (get_cont D (ContinuousMap.id X) j h.2
    (fun y => put D i y v) (D.cont.continuousAt.clm_apply continuousAt_const)).continuousWithinAt
  lift := lift D
  square := lift_sq D
  continuous i j v _ h := (get_cont D ⟨t.act,t.cont⟩ j h.2
    (fun y => lift D y (put D i y v))
    ((D.cont.continuousAt.clm_apply (continuousAt_const (y := inc D i v))).star)).continuousWithinAt

lemma inc_heq {x y : X} (h : x = y) {v : space D x} {w : space D y}
    (e : inc D x v = inc D y w) : HEq v w := by
  subst y
  exact heq_of_eq (inc_inj D x e)

lemma inc_of_heq {x y : X} (h : x = y) {v : space D x} {w : space D y}
    (e : HEq v w) : inc D x v = inc D y w := by
  subst y
  rw [eq_of_heq e]

variable {Y : Type u} [TopologicalSpace Y] {s : Action Y}

set_option maxHeartbeats 600000 in
lemma induced (P : Projector s n) (f : Map t s) (S : Split E n)
    (hp : ∀ x v, P.P (f.f x) v = S.incl x (S.proj x v)) :
    ∃ l : Iso E (pull (bundle P) f), ∀ x v, inc P (f.f x) (l.e x v) = S.incl x v := by
  let m := fun x => (project P (f.f x)).comp (S.incl x)
  have hm (x : X) (v : E.F x) : inc P (f.f x) (m x v) = S.incl x v := by
    change P.P (f.f x) (S.incl x v) = _
    rw [hp,S.proj_incl]
  have hb (x : X) : Function.Bijective (m x) := by
    refine ⟨fun v w h => ?_,fun w => ⟨S.proj x (inc P _ w),?_⟩⟩
    · have e := congrArg (inc P (f.f x)) h
      rw [hm,hm] at e
      exact (show Function.LeftInverse (S.proj x) (S.incl x) from S.proj_incl x).injective e
    · apply inc_inj
      rw [hm,← hp,fix_inc]
  have hr (x : X) (v : E.F x) :
      m (t.act x) (E.lift x v) = (pull (bundle P) f).lift x (m x v) := by
    apply inc_inj P (f.f (t.act x))
    rw [hm,inc_of_heq P (f.eqv x) (liftPull_heq (bundle P) f x (m x v))]
    change S.incl _ _ = star (inc P (f.f x) (m x v))
    rw [hm]
    exact S.i.real x v
  have hc (i j : X) (v : E.F i) : ContinuousOn
      (fun x => (pull (bundle P) f).get j x (m x (E.put i x v)))
      (E.U i ∩ (pull (bundle P) f).U j) := by
    intro x h
    apply ContinuousAt.continuousWithinAt
    apply get_cont P f.f (f.f j) h.2 (fun y => m y (E.put i y v))
    simp only [hm]
    exact (S.i.cont i j v).continuousAt
      (((E.isOpen i).inter isOpen_univ).mem_nhds ⟨h.1,mem_univ _⟩)
  exact ⟨isoOfBijective ⟨m,hr,hc⟩ hb,hm⟩

end Image

open JointGeometry.Spectra.Specs

lemma quotient_lift {Z : Type*} [TopologicalSpace Z] (A : Locus t) (g : C(X,Z)) (z : Z)
    (h : ∀ x : A.set, g x.val = z) :
    ∃ l : C((quotient A).base,Z), (∀ x, l ((collapseMap A).f x) = g x) ∧
      l (quotient A).base.point = z := by
  classical
  have cast {B C : Pointed.{u}} (e : B = C) (q : Map t C.action)
      (k : C(C.base,Z)) (hk : ∀ x, k (q.f x) = g x) (hz : k C.base.point = z) :
      ∃ l : C(B.base,Z),
        (∀ x, l ((Eq.mpr (congrArg (fun Y : Pointed.{u} => Map t Y.action) e) q).f x) = g x) ∧
          l B.base.point = z := by
    subst C
    exact ⟨k,hk,hz⟩
  unfold collapseMap
  by_cases ha : A.set.Nonempty
  · simp only [ha,dite_eq_left]
    have c : ∀ x y, collapseRel (· ∈ A.set) x y → g x = g y :=
      fun x y r => (h ⟨x,r.1⟩).trans (h ⟨y,r.2⟩).symm
    exact cast (B := quotient A) (C := collapse t A.set ⟨_,ha.choose_spec⟩ A.inv)
      (by unfold quotient RealSpec.pairSpace; rw [dite_eq_left ha])
      ⟨⟨Quot.mk (collapseRel (· ∈ A.set)),continuous_quot_mk⟩,fun _ => rfl⟩
      ⟨Quot.lift g c,continuous_quot_lift c g.continuous⟩ (fun _ => rfl) (h ⟨_,ha.choose_spec⟩)
  · simp only [ha]
    let B : Pointed.{u} := {
      base := Spaces.plus (TopCat.of X)
      action := {
        act := Sum.map t.act id
        cont := t.cont.sumMap continuous_id
        square := by rintro (x|x); exact congrArg Sum.inl (t.square x); rfl }
      fixed := rfl }
    exact cast (B := quotient A) (C := B)
      (by unfold quotient RealSpec.pairSpace; rw [dite_eq_right ha])
      ⟨⟨Sum.inl,continuous_inl⟩,fun _ => rfl⟩
      ⟨Sum.elim g (fun _ => z),continuous_sum_dom.mpr ⟨g.continuous,continuous_const⟩⟩
        (fun _ => rfl) rfl

lemma quotient_cover (A : Locus t) (y : (quotient A).base) :
    y = (quotient A).base.point ∨ ∃ x, (collapseMap A).f x = y := by
  classical
  have cast {B C : Pointed.{u}} (e : B = C) (q : Map t C.action)
      (h : ∀ w : C.base, w = C.base.point ∨ ∃ x, q.f x = w) :
      ∀ w : B.base, w = B.base.point ∨ ∃ x,
        (Eq.mpr (congrArg (fun Y : Pointed.{u} => Map t Y.action) e) q).f x = w := by
    subst C
    exact h
  unfold collapseMap
  by_cases ha : A.set.Nonempty
  · simp only [ha,dite_eq_left]
    exact cast (B := quotient A) (C := collapse t A.set ⟨_,ha.choose_spec⟩ A.inv)
      (by unfold quotient RealSpec.pairSpace; rw [dite_eq_left ha])
      ⟨⟨Quot.mk (collapseRel (· ∈ A.set)),continuous_quot_mk⟩,fun _ => rfl⟩
      (by rintro ⟨x⟩; exact .inr ⟨x,rfl⟩) y
  · simp only [ha]
    let B : Pointed.{u} := {
      base := Spaces.plus (TopCat.of X)
      action := {
        act := Sum.map t.act id
        cont := t.cont.sumMap continuous_id
        square := by rintro (x|x); exact congrArg Sum.inl (t.square x); rfl }
      fixed := rfl }
    exact cast (B := quotient A) (C := B)
      (by unfold quotient RealSpec.pairSpace; rw [dite_eq_right ha])
      ⟨⟨Sum.inl,continuous_inl⟩,fun _ => rfl⟩
      (by rintro (x|⟨⟩); exact .inr ⟨x,rfl⟩; exact .inl rfl) y

namespace Ops
variable {G H : RealBundle t} {n k : ℕ}

def comp (g : Morph F G) (f : Morph E F) : Morph E G where
  m x := (g.m x).comp (f.m x)
  real x v := by simp only [LinearMap.comp_apply,f.real,g.real]
  cont i j v x h := (compRegular (m := f.m) (n := g.m) x
    (fun p q hp hq w => (f.cont p q w).continuousAt
      (((E.isOpen p).inter (F.isOpen q)).mem_nhds ⟨hp,hq⟩))
    (fun p q hp hq w => (g.cont p q w).continuousAt
      (((F.isOpen p).inter (G.isOpen q)).mem_nhds ⟨hp,hq⟩))
    i j h.1 h.2 v).continuousWithinAt

def sub (f g : Morph E F) : Morph E F where
  m x := f.m x - g.m x
  real x v := by simp only [LinearMap.sub_apply,map_sub,f.real,g.real]
  cont i j v := by
    simp only [LinearMap.sub_apply,map_sub]
    exact (f.cont i j v).sub (g.cont i j v)

def add (f g : Morph E F) : Morph E F where
  m x := f.m x + g.m x
  real x v := by simp only [LinearMap.add_apply,map_add,f.real,g.real]
  cont i j v := by
    simp only [LinearMap.add_apply,map_add]
    exact (f.cont i j v).add (g.cont i j v)

def ident (E : RealBundle t) : Morph E E :=
  ⟨fun _ => LinearMap.id,fun _ _ => rfl,E.changeChart⟩

def pair (f : Morph E F) (g : Morph E G) : Morph E (directSum F G) where
  m x := (f.m x).prod (g.m x)
  real x v := Prod.ext (f.real x v) (g.real x v)
  cont i j v := ((f.cont i j v).mono (fun _ h => ⟨h.1,h.2.1⟩)).prodMk
    ((g.cont i j v).mono (fun _ h => ⟨h.1,h.2.2⟩))

def fst (E F : RealBundle t) : Morph (directSum E F) E :=
  ⟨fun _ => LinearMap.fst ℂ _ _,fun _ _ => rfl,
    fun i j v => (E.changeChart i j v.1).mono (fun _ h => ⟨h.1.1,h.2⟩)⟩
def snd (E F : RealBundle t) : Morph (directSum E F) F :=
  ⟨fun _ => LinearMap.snd ℂ _ _,fun _ _ => rfl,
    fun i j v => (F.changeChart i j v.2).mono (fun _ h => ⟨h.1.2,h.2⟩)⟩

def ofIso (e : Iso E F) : Morph E F :=
  ⟨fun x => (e.e x).toLinearMap,e.intertwine,e.continuous⟩

lemma star_concat (n k : ℕ) (w : Vec n × Vec k) :
    concat n k (star w.1,star w.2) = star (concat n k w) := by
  funext j
  change Sum.elim _ _ (finSumFinEquiv.symm j) = conj (Sum.elim _ _ (finSumFinEquiv.symm j))
  cases finSumFinEquiv.symm j <;> rfl

def merge (t : Action X) (n k : ℕ) :
    Iso (directSum (trivial t n) (trivial t k)) (trivial t (n+k)) where
  e _ := (concat n k).toLinearEquiv
  intertwine _ v := star_concat n k v
  continuous _ _ v := continuousOn_const (c := concat n k v)
  inverse _ _ v := continuousOn_const (c := (concat n k).symm v)

def encode (S : Split E k) (a : Morph E (trivial t n)) (b : Morph (trivial t n) E) :
    Morph E (trivial t (n+k)) :=
  comp (ofIso (merge _ _ _)) (pair a (comp S.i (sub (ident E) (comp b a))))

def decode (S : Split E k) (a : Morph E (trivial t n)) (b : Morph (trivial t n) E) :
    Morph (trivial t (n+k)) E :=
  let d := ofIso (isoSymm (merge t n k))
  let u := comp (fst _ _) d
  let v := add (comp S.r (comp (snd _ _) d)) (comp b u)
  add v (comp b (sub u (comp a v)))

def adapted (S : Split E k) (a : Morph E (trivial t n)) (b : Morph (trivial t n) E) :
    Split E (n+k) where
  i := encode S a b
  r := decode S a b
  left x v := by
    let z : Vec n × Vec k := (a.m x v,S.incl x (v - b.m x (a.m x v)))
    let w := (concat n k).symm (concat n k z)
    let u := S.proj x w.2 + b.m x w.1
    change u + b.m x ((show (trivial t n).F x from w.1) - a.m x u) = v
    dsimp only [u,w]
    rw [ContinuousLinearEquiv.symm_apply_apply]
    dsimp only [z]
    erw [S.proj_incl,sub_add_cancel,sub_self,map_zero,add_zero]

end Ops

namespace Descent
variable {n k : ℕ}

def projector (S : Split E k) (x : X) : Vec k →L[ℂ] Vec k :=
  ((S.incl x).comp (S.proj x)).toContinuousLinearMap

lemma continuous_projector (S : Split E k) : Continuous (projector S) := by
  apply continuous_clm_apply.mpr
  intro v
  have h := (Ops.comp S.i S.r).cont
  exact continuous_iff_continuousAt.mpr fun x =>
    (h x x v).continuousAt (inter_mem univ_mem univ_mem)

def firstBlock (n k : ℕ) : Vec (n+k) →L[ℂ] Vec (n+k) :=
  (concat n k).toContinuousLinearMap.comp
    ((ContinuousLinearMap.inl ℂ (Vec n) (Vec k)).comp
      ((ContinuousLinearMap.fst ℂ (Vec n) (Vec k)).comp (concat n k).symm.toContinuousLinearMap))

lemma first_apply (n k : ℕ) (v : Vec (n+k)) :
    firstBlock n k v = concat n k (((concat n k).symm v).1,0) := rfl

lemma block_real (n k : ℕ) (v : Vec (n+k)) :
    firstBlock n k (star v) = star (firstBlock n k v) := by
  obtain ⟨w,rfl⟩ := (concat n k).surjective v
  rw [← Ops.star_concat,first_apply,ContinuousLinearEquiv.symm_apply_apply,
    first_apply,ContinuousLinearEquiv.symm_apply_apply,← Ops.star_concat]
  simp

lemma modify [T2Space X] [CompactSpace X] (α : Seam E (trivial t n) A) :
    ∃ (k : ℕ) (S : Split E (n+k)), (∀ (x : A.set) v,
      S.incl x.val v = concat n k (α.e x v,0)) ∧
      ∀ x : A.set, projector S x.val = firstBlock n k := by
  obtain ⟨k,i,r,h⟩ := retract E
  let S : Split E k := ⟨i,r,h⟩
  obtain ⟨a,_,_,_,_,_,ha⟩ := extensionCore A _ _ α
  obtain ⟨b,_,_,_,_,_,hb⟩ := extensionCore A _ _ (isoSeam (isoSymm (seamIso α)))
  let T := Ops.adapted S a b
  have eb (x : A.set) (v : Vec n) : b.m x.val v = (α.e x).symm v := hb x v
  have ei (x : A.set) (v : E.F x.val) : T.incl x.val v = concat n k (α.e x v,0) := by
    change concat n k (a.m x.val v,S.incl x.val (v - b.m x.val (a.m x.val v))) = _
    erw [ha x,eb x,LinearEquiv.symm_apply_apply,sub_self,map_zero]
  refine ⟨k,T,ei,?_⟩
  intro x
  apply ContinuousLinearMap.ext
  intro v
  change T.incl x.val (T.proj x.val v) = _
  rw [ei,first_apply]
  let w := (concat n k).symm v
  let u := S.proj x.val w.2 + b.m x.val w.1
  change concat n k (α.e x (u + b.m x.val ((show (trivial t n).F x.val from w.1) - a.m x.val u)),0) = _
  erw [eb x,ha x,map_add,LinearEquiv.apply_symm_apply,add_sub_cancel]

lemma down (A : Locus t) (S : Split E (n+k))
    (hs : ∀ x : A.set, projector S x.val = firstBlock n k) :
    ∃ D : Image.Projector (quotient A).action (n+k),
      (∀ x, D.P ((collapseMap A).f x) = projector S x) ∧
      D.P (quotient A).base.point = firstBlock n k := by
  obtain ⟨P,hp,hb⟩ := quotient_lift A ⟨projector S,continuous_projector S⟩ (firstBlock n k) hs
  change ∀ x, P ((collapseMap A).f x) = projector S x at hp
  refine ⟨⟨P,P.continuous,?_,?_⟩,hp,hb⟩
  · intro y v
    rcases quotient_cover A y with rfl | ⟨x,rfl⟩
    · rw [hb,first_apply,first_apply,ContinuousLinearEquiv.symm_apply_apply]
    · rw [hp]
      change S.incl x (S.proj x (S.incl x (S.proj x v))) = _
      rw [S.proj_incl]
      rfl
  · intro y v
    rcases quotient_cover A y with rfl | ⟨x,rfl⟩
    · rw [(quotient A).fixed,hb,block_real]
    · rw [← (collapseMap A).eqv,hp,hp]
      exact (Ops.comp S.i S.r).real x v

lemma block_frame {s : Action Y} (D : Image.Projector s (n+k)) (y : Y)
    (hy : D.P y = firstBlock n k) (h : s.act y = y) :
    ∃ e : Vec n ≃ₗ[ℂ] Image.space D y,
      (∀ v, HEq (Image.lift D y (e v)) (e (star v))) ∧
      ∀ v, Image.inc D y (e v) = concat n k (v,0) := by
  let l := (Image.project D y).comp ((concat n k).toLinearEquiv.toLinearMap.comp
    (LinearMap.inl ℂ (Vec n) (Vec k)))
  have hl (v : Vec n) : Image.inc D y (l v) = concat n k (v,0) := by
    change D.P y (concat n k (v,0)) = _
    rw [hy,first_apply,ContinuousLinearEquiv.symm_apply_apply]
  have hb : Function.Bijective l := by
    constructor
    · intro v w e
      have a := congrArg (Image.inc D y) e
      rw [hl,hl] at a
      exact congrArg Prod.fst ((concat n k).injective a)
    · intro w
      refine ⟨((concat n k).symm (Image.inc D y w)).1,Image.inc_inj D y ?_⟩
      rw [hl,← first_apply,← hy,Image.fix_inc]
  refine ⟨LinearEquiv.ofBijective l hb,?_,hl⟩
  intro v
  apply Image.inc_heq D h
  change star (Image.inc D y (l v)) = Image.inc D y (l (star v))
  rw [hl,hl,← Ops.star_concat]
  simp

lemma descend [CompactSpace X] [T2Space X] (a : Triple A) :
    ∃ G n, Descends a G n := by
  obtain ⟨D,n,⟨r⟩⟩ := complementCore t a.F
  let b := plus a (neutral A D)
  let α : Seam b.E (trivial t n) A := reframe b (isoRefl b.E) r
  obtain ⟨k,S,hi,hp⟩ := modify α
  obtain ⟨P,hq,hb⟩ := down A S hp
  obtain ⟨l,hl⟩ := Image.induced P (collapseMap A) S (fun x v => by rw [hq]; rfl)
  obtain ⟨e,he,hv⟩ := block_frame P (quotient A).base.point hb (quotient A).fixed
  refine ⟨Image.bundle P,n,D,l,r,e,he,?_⟩
  intro x v
  apply Image.inc_heq P (collapse_eq A x)
  exact (hl x.val v).trans ((hi x v).trans (hv (α.e x v)).symm)

def Graph (a : Triple A) (z : K A) : Prop :=
  ∃ G n, Descends a G n ∧ z.val = ofBundle _ G - ofBundle _ (trivial (quotient A).action n)

lemma total [CompactSpace X] [T2Space X] (a : Triple A) : ∃ z, Graph a z := by
  obtain ⟨G,n,h⟩ := descend a
  refine ⟨⟨ofBundle _ G - ofBundle _ (trivial (quotient A).action n),?_⟩,G,n,h,rfl⟩
  obtain ⟨_,_,_,e,_⟩ := h
  rw [AddMonoidHom.mem_ker,map_sub,rank_of,rank_of,sub_eq_zero]
  exact congrArg Nat.cast e.finrank_eq.symm

end Descent

namespace Descent
variable {n k : ℕ} {a b : Triple A} {z w : K A}

def Extends (a : Triple A) : Prop :=
  ∃ l : Iso a.E a.F, ∀ (x : A.set) v, l.e x.val v = a.a.e x v

def Stably (a : Triple A) := ∃ D, Extends (plus a (neutral A D))

lemma pair_heq {x y : X} (h : x = y) {u : E.F x} {v : E.F y} {r : F.F x} {s : F.F y}
    (a : HEq u v) (b : HEq r s) : HEq (u,r) (v,s) := by
  subst y
  rw [eq_of_heq a,eq_of_heq b]

def shuffle (E F G H : RealBundle t) :
    Iso (directSum (directSum E F) (directSum G H))
      (directSum (directSum E G) (directSum F H)) :=
  isoTrans (assoc E F _) (isoTrans (sumIso (isoRefl E)
    (isoTrans (isoSymm (assoc F G H))
      (isoTrans (sumIso (swap F G) (isoRefl H)) (assoc G F H)))) (isoSymm (assoc E G _)))

lemma add_desc {G H : RealBundle (quotient A).action} (f : Descends a G n)
    (g : Descends b H k) : Descends (plus a b) (directSum G H) (n+k) := by
  obtain ⟨D,l,r,e,he,hl⟩ := f
  obtain ⟨W,m,s,d,hd,hm⟩ := g
  let L := isoTrans (shuffle a.E b.E D W)
    (isoTrans (sumIso l m) (isoSymm (pullSum G H (collapseMap A))))
  let R := isoTrans (shuffle a.F b.F D W) (isoTrans (sumIso r s) (Ops.merge t n k))
  let B := (concat n k).symm.toLinearEquiv.trans (e.prodCongr d)
  refine ⟨directSum D W,L,R,B,?_,?_⟩
  · intro v
    obtain ⟨p,rfl⟩ := (concat n k).surjective v
    change HEq ((directSum G H).lift _ (B (concat n k p))) (B (star (concat n k p)))
    rw [← Ops.star_concat]
    have eq (q : Vec n × Vec k) : B (concat n k q) = (e q.1,d q.2) := by
      change e.prodCongr d ((concat n k).symm (concat n k q)) = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
      rfl
    rw [eq,eq]
    exact pair_heq (E := G) (F := H) (quotient A).fixed (he p.1) (hd p.2)
  · intro x v
    let u := (v.1.1,v.2.1)
    let p := (v.1.2,v.2.2)
    let q : Vec n × Vec k :=
      (r.e x.val ((plus a (neutral A D)).a.e x u),s.e x.val ((plus b (neutral A W)).a.e x p))
    change HEq (l.e x.val u,m.e x.val p) (e.prodCongr d ((concat n k).symm (concat n k q)))
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact pair_heq (E := G) (F := H) (collapse_eq A x) (hl x u) (hm x p)

lemma add_graph (f : Graph a z) (g : Graph b w) : Graph (plus a b) (z+w) := by
  obtain ⟨G,n,h,hz⟩ := f
  obtain ⟨H,k,i,hw⟩ := g
  refine ⟨_,_,add_desc h i,?_⟩
  change z.val + w.val = _
  rw [hz,hw,← of_iso (Ops.merge _ n k),of_sum,of_sum]
  abel

lemma trivialize [T2Space X] [CompactSpace X] (A : Locus t)
    (G : RealBundle (quotient A).action)
    (l : Iso (trivial t n) (pull G (collapseMap A)))
    (e : Vec n ≃ₗ[ℂ] G.F (quotient A).base.point)
    (he : ∀ v, HEq (G.lift _ (e v)) (e (star v)))
    (hl : ∀ (x : A.set) v, HEq (l.e x.val v) (e v)) :
    Nonempty (Iso (trivial (quotient A).action n) G) := by
  let B := quotient A
  let q := collapseMap A
  let p := B.base.point
  let : CompactSpace B.base := quotient_compact A
  let : T2Space B.base := quotient_haus A
  obtain ⟨k,i,r,h⟩ := retract G
  let S : Split G k := ⟨i,r,h⟩
  let M (x : X) : Vec n →L[ℂ] Vec k :=
    ((S.incl (q.f x)).comp (l.e x).toLinearMap).toContinuousLinearMap
  let N : Vec n →L[ℂ] Vec k := ((S.incl p).comp e.toLinearMap).toContinuousLinearMap
  have cm : Continuous M := by
    apply continuous_clm_apply.mpr
    intro v
    let j : Morph (pull G q) (trivial t k) := {
      m := fun x => S.incl (q.f x)
      cont := fun a b w => (S.i.cont (q.f a) (q.f b) w).comp
        q.f.continuous.continuousOn (fun _ hx => ⟨hx.1,mem_univ _⟩)
      real := by
        intro x w
        have aux {y z : B.base} (hy : y = z) {u : G.F y} {v : G.F z} (a : HEq u v) :
            S.incl y u = S.incl z v := by subst z; rw [eq_of_heq a]
        exact (aux (q.eqv x) (liftPull_heq G q x w)).trans (S.i.real _ _) }
    exact continuous_iff_continuousAt.mpr fun x =>
      ((Ops.comp j (Ops.ofIso l)).cont x x v).continuousAt (inter_mem univ_mem univ_mem)
  have hm (x : A.set) : M x.val = N := by
    apply ContinuousLinearMap.ext
    intro v
    have aux {y : B.base} (hy : y = p) {u : G.F y} (a : HEq u (e v)) :
        S.incl y u = S.incl p (e v) := by subst y; rw [eq_of_heq a]
    exact aux (collapse_eq A x) (hl x v)
  obtain ⟨g,hg,hp⟩ := quotient_lift A ⟨M,cm⟩ N hm
  change ∀ x, g (q.f x) = M x at hg
  let L (y : B.base) := (S.proj y).comp (g y).toLinearMap
  have lp (v : Vec n) : L p v = e v := by
    change S.proj p (g p v) = _
    rw [hp]
    exact S.proj_incl p _
  have lx (x : X) (v : Vec n) : L (q.f x) v = l.e x v := by
    change S.proj (q.f x) (g (q.f x) v) = _
    rw [hg]
    exact S.proj_incl _ _
  let d : Morph (trivial B.action n) (trivial B.action k) :=
    ⟨fun y => (g y).toLinearMap,by
      intro y v
      rcases quotient_cover A y with rfl | ⟨x,rfl⟩
      · change g (B.action.act p) (star v) = star (g p v)
        rw [B.fixed,hp]
        have aux {y : B.base} (hy : y = p) {u : G.F y} {w : G.F p} (a : HEq u w) :
            S.incl y u = S.incl p w := by subst y; rw [eq_of_heq a]
        exact (aux B.fixed (he v)).symm.trans (S.i.real _ _)
      · change g (B.action.act (q.f x)) (star v) = star (g (q.f x) v)
        rw [← q.eqv,hg,hg]
        have aux {y z : B.base} (hy : y = z) {u : G.F y} {w : G.F z} (a : HEq u w) :
            S.incl y u = S.incl z w := by subst z; rw [eq_of_heq a]
        exact (aux (q.eqv x) ((heq_of_eq (l.intertwine x v)).trans
          (liftPull_heq G q x (l.e x v)))).trans (S.i.real _ _),
      fun _ _ v => (g.continuous.clm_apply (continuous_const (y := (show Vec n from v)))).continuousOn⟩
  refine ⟨isoOfBijective (Ops.comp S.r d) ?_⟩
  intro y
  change Function.Bijective (L y)
  rcases quotient_cover A y with rfl | ⟨x,rfl⟩
  · rw [show ⇑(L p) = ⇑e from funext lp]
    exact e.bijective
  · rw [show ⇑(L (q.f x)) = ⇑(l.e x) from funext (lx x)]
    exact (l.e x).bijective

lemma vanish [T2Space X] [CompactSpace X] (f : Graph a z) (g : Extends a) : z = 0 := by
  obtain ⟨G,n,⟨D,l,r,e,he,hl⟩,hz⟩ := f
  obtain ⟨i,hi⟩ := g
  let m := isoTrans (sumIso i (isoRefl D)) r
  let k := isoTrans (isoSymm m) l
  have hk (x : A.set) (v : Vec n) : HEq (k.e x.val v) (e v) := by
    let u := (m.e x.val).symm v
    have h : r.e x.val ((plus a (neutral A D)).a.e x u) = v := by
      change r.e x.val (a.a.e x u.1,u.2) = _
      erw [← hi x]
      exact (m.e x.val).apply_symm_apply v
    exact (hl x u).trans (heq_of_eq (congrArg e h))
  obtain ⟨d⟩ := trivialize A G k e he hk
  apply Subtype.ext
  rw [hz,of_iso (isoSymm d),sub_self]
  rfl

lemma neutral_graph [T2Space X] [CompactSpace X] (A : Locus t) (D : RealBundle t) :
    Graph (neutral A D) 0 := by
  obtain ⟨x,h⟩ := total (neutral A D)
  exact (vanish h ⟨isoRefl D,fun _ _ => rfl⟩) ▸ h

def pullTriv (f : Map t s) (n : ℕ) : Iso (pull (trivial s n) f) (trivial t n) where
  e x := LinearEquiv.refl _ _
  continuous _ _ _ := continuousOn_const
  inverse _ _ _ := continuousOn_const
  intertwine x v := by
    let B := trivial s n
    change ((f.eqv x).symm ▸ B.lift (f.f x) :
      B.F (f.f x) →ₛₗ[starRingEnd ℂ] B.F (f.f (t.act x))) v = _
    generalize f.eqv x = h
    generalize f.f (t.act x) = y at *
    subst y
    rfl

lemma constant_desc (A : Locus t) (k : ℕ) :
    Descends (neutral A (trivial t k)) (trivial (quotient A).action k) k :=
  ⟨trivial t 0,isoTrans (removeZero _) (isoSymm (pullTriv _ _)),
    removeZero _,LinearEquiv.refl _ _,fun _ => HEq.rfl,fun _ _ => HEq.rfl⟩

lemma detect_trivial {G : RealBundle (quotient A).action} (f : Descends a G n)
    (j : Iso G (trivial (quotient A).action n)) : Stably a := by
  obtain ⟨D,l,r,e,he,hl⟩ := f
  let B := quotient A
  let q := collapseMap A
  let p := B.base.point
  let u : Vec n ≃ₗ[ℂ] Vec n := e.trans (j.e p)
  have aux {x y : B.base} (h : x = y) {v : G.F x} {w : G.F y} (k : HEq v w) :
      (show Vec n from j.e x v) = j.e y w := by
    subst y
    rw [eq_of_heq k]
  have hu (v : Vec n) : u (star v) = star (u v) :=
    (aux B.fixed (he v)).symm.trans (j.intertwine p (e v))
  let U : Iso (trivial t n) (trivial t n) :=
    ⟨fun _ => u,fun _ v => hu v,fun _ _ v => continuousOn_const (c := u v),
      fun _ _ v => continuousOn_const (c := u.symm v)⟩
  let L := isoTrans l (isoTrans (pullIso j q) (pullTriv q _))
  let R := isoTrans r U
  refine ⟨D,isoTrans L (isoSymm R),fun x v => ?_⟩
  apply (R.e x.val).injective
  change R.e x.val ((R.e x.val).symm (L.e x.val v)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact aux (collapse_eq A x) (hl x v)

lemma detect [T2Space X] [CompactSpace X] (f : Graph a 0) : Stably a := by
  obtain ⟨G,n,h,hz⟩ := f
  let : CompactSpace (quotient A).base := quotient_compact A
  let : T2Space (quotient A).base := quotient_haus A
  have e : ofBundle _ G = ofBundle _ (trivial (quotient A).action n) := sub_eq_zero.mp hz.symm
  obtain ⟨k,⟨j⟩⟩ := stableTrivial e
  obtain ⟨W,m,hm⟩ := detect_trivial (add_desc h (constant_desc A k))
    (isoTrans j (Ops.merge _ _ _))
  let T := trivial t k
  let d := isoTrans (isoSymm (assoc a.E T W)) (isoTrans m (assoc a.F T W))
  refine ⟨directSum T W,d,?_⟩
  intro x v
  let u := ((v.1,v.2.1),v.2.2)
  exact congrArg ((assoc a.F T W).e x.val) (hm x u)

lemma neutral_cancel (a : Triple A) (h : Stably b) : Rel (plus a b) a := by
  obtain ⟨D,e,he⟩ := h
  let c := plus b (neutral A D)
  have h₁ : Rel (plus (plus a b) (neutral A D)) (plus a c) :=
    .iso ⟨assoc _ _ _,assoc _ _ _,fun _ _ => rfl⟩
  have h₂ : Rel c (neutral A c.F) :=
    .iso ⟨e,isoRefl _,fun x v => (he x v).symm⟩
  exact .trans (.stabilize _ D) (.trans h₁ (.trans (.add (.refl a) h₂) (.symm (.stabilize a c.F))))

lemma permute (a b c : Triple A) : Rel (plus a (plus b c)) (plus b (plus a c)) :=
  .iso ⟨isoTrans (isoSymm (assoc _ _ _)) (isoTrans (sumIso (swap _ _) (isoRefl _)) (assoc _ _ _)),
    isoTrans (isoSymm (assoc _ _ _)) (isoTrans (sumIso (swap _ _) (isoRefl _)) (assoc _ _ _)),
    fun _ _ => rfl⟩

lemma unique [T2Space X] [CompactSpace X] (f : Graph a z) (g : Graph a w) : z = w := by
  obtain ⟨c,G,n,h,hz⟩ := represents_all A (-z)
  have hc : Graph c (-z) := ⟨G,n,h,hz⟩
  have hz' := add_graph f hc
  rw [add_neg_cancel] at hz'
  obtain ⟨D,d⟩ := detect hz'
  have eq := vanish (add_graph (add_graph g hc) (neutral_graph A D)) d
  rw [add_zero,← sub_eq_add_neg,sub_eq_zero] at eq
  exact eq.symm

lemma same [T2Space X] [CompactSpace X] (f : Graph a z) (g : Graph b z) : Rel a b := by
  obtain ⟨c,G,n,h,hz⟩ := represents_all A (-z)
  have hc : Graph c (-z) := ⟨G,n,h,hz⟩
  have ha := add_graph f hc
  have hb := add_graph g hc
  rw [add_neg_cancel] at ha hb
  exact .trans (.symm (neutral_cancel a (detect hb)))
    (.trans (permute a b c) (neutral_cancel b (detect ha)))

variable {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W]
  {r : Action Z} {d : Action W}

def compose (g : Map s r) (f : Map t s) : Map t r :=
  ⟨g.f.comp f.f,fun x => (congrArg g.f (f.eqv x)).trans (g.eqv _)⟩

def pullComp (G : RealBundle r) (g : Map s r) (f : Map t s) :
    Iso (pull (pull G g) f) (pull G (compose g f)) where
  e _ := LinearEquiv.refl _ _
  continuous := (pull (pull G g) f).changeChart
  inverse := (pull (pull G g) f).changeChart
  intertwine x v := eq_of_heq (((liftPull_heq (pull G g) f x v).trans
    (liftPull_heq G g (f.f x) v)).trans (liftPull_heq G (compose g f) x v).symm)

lemma rebase (G : RealBundle r) (g : Map s r) (f : Map t s) (j : Map d r) (i : Map t d)
    (h : ∀ x, g.f (f.f x) = j.f (i.f x)) :
    ∃ L : Iso (pull (pull G g) f) (pull (pull G j) i), ∀ x v, HEq (L.e x v) v := by
  have aux {u v : Map t r} (e : u = v) :
      ∃ l : Iso (pull G u) (pull G v), ∀ x w, HEq (l.e x w) w := by
    subst v
    exact ⟨isoRefl _,fun _ _ => HEq.rfl⟩
  have he : compose g f = compose j i := by
    have ext {u v : Map t r} (e : u.f = v.f) : u = v := by
      cases u
      cases v
      congr
    exact ext (ContinuousMap.ext h)
  obtain ⟨l,hl⟩ := aux he
  exact ⟨isoTrans (pullComp G g f) (isoTrans l (isoSymm (pullComp G j i))),hl⟩

lemma restrict_desc {B : Locus s} {c : Triple B} {f : Map t s}
    {hf : MapsTo f.f A.set B.set} (i : Restricts a c f hf)
    (p : Map (quotient A).action (quotient B).action)
    (hp : ∀ x, (collapseMap B).f (f.f x) = p.f ((collapseMap A).f x))
    (hy : (quotient B).base.point = p.f (quotient A).base.point)
    {G : RealBundle (quotient B).action} (h : Descends c G n) :
    Descends a (pull G p) n := by
  obtain ⟨D,l,r,e,he,hl⟩ := h
  obtain ⟨l',r',hs⟩ := i
  obtain ⟨L,hL⟩ := rebase G (collapseMap B) f p (collapseMap A) hp
  let q := fun {V U} (u : Iso V (pull U f)) =>
    isoTrans (sumIso u (isoRefl (pull D f))) (isoSymm (pullSum U D f))
  let m := isoTrans (q l') (isoTrans (pullIso l f) L)
  let k := isoTrans (q r') (isoTrans (pullIso r f) (pullTriv f n))
  let e' := e.trans (transport G hy)
  have eq (v : Vec n) : HEq (e' v) (e v) := transport_heq G hy _
  refine ⟨pull D f,m,k,e',?_,?_⟩
  · intro v
    exact (liftPull_heq G p _ (e' v)).trans
      ((lift_heq G hy.symm (eq v)).trans ((he v).trans (eq _).symm))
  · intro x v
    let y : B.set := ⟨_,hf x.property⟩
    let u := (l'.e x.val v.1,v.2)
    have eqr : k.e x.val ((plus a (neutral A (pull D f))).a.e x v) =
        r.e y.val ((plus c (neutral B D)).a.e y u) := by
      change r.e y.val (r'.e x.val (a.a.e x v.1),v.2) =
        r.e y.val (c.a.e y (l'.e x.val v.1),v.2)
      erw [hs x]
    exact (hL x.val (l.e y.val u)).trans ((hl y u).trans
      ((heq_of_eq (congrArg e eqr.symm)).trans (eq _).symm))

lemma value [T2Space X] [CompactSpace X] (f : Graph a z)
    {G : RealBundle (quotient A).action} (h : Descends a G n) :
    z.val = ofBundle _ G - ofBundle _ (trivial (quotient A).action n) := by
  have hr : ofBundle _ G - ofBundle _ (trivial (quotient A).action n) ∈
      (rankAt _ (quotient A).base.point).ker := by
    obtain ⟨_,_,_,e,_⟩ := h
    rw [AddMonoidHom.mem_ker,map_sub,rank_of,rank_of,sub_eq_zero]
    exact congrArg Nat.cast e.finrank_eq.symm
  exact congrArg Subtype.val (unique f (show Graph a ⟨_,hr⟩ from ⟨G,n,h,rfl⟩))

lemma iso_invariant [T2Space X] [CompactSpace X]
    (i : Restricts a b ⟨ContinuousMap.id X,fun _ => rfl⟩ (fun _ h => h))
    (f : Graph a z) (g : Graph b w) : z = w := by
  obtain ⟨G,n,h,e⟩ := g
  have H := restrict_desc i ⟨ContinuousMap.id _,fun _ => rfl⟩ (fun _ => rfl) rfl h
  apply Subtype.ext
  rw [value f H,e]
  rfl

open scoped unitInterval

lemma path_invariant [CompactSpace X] [T2Space X] (c : Triple (cyl A))
    (i : Restricts a c (endMap t 0) (fun _ h => h))
    (j : Restricts b c (endMap t 1) (fun _ h => h))
    (f : Graph a z) (g : Graph b w) : z = w := by
  obtain ⟨G,n,h⟩ := descend c
  let B := quotient A
  let C := quotient (cyl A)
  let q := collapseMap (cyl A)
  have hc (x : A.set) : q.f.curry x.val = ContinuousMap.const I C.base.point :=
    ContinuousMap.ext fun u => collapse_eq (cyl A) ⟨(x.val,u),x.property⟩
  obtain ⟨l,hl,hy⟩ := quotient_lift A q.f.curry (ContinuousMap.const I C.base.point) hc
  have hp (x : X) (u : I) : l.uncurry ((collapseMap A).f x,u) = q.f (x,u) :=
    DFunLike.congr_fun (hl x) u
  have hq (u : I) : l.uncurry (B.base.point,u) = C.base.point :=
    DFunLike.congr_fun hy u
  let H : Map (cylinder B.action) C.action := ⟨l.uncurry,by
    rintro ⟨x,u⟩
    change l.uncurry (B.action.act x,u) = C.action.act (l.uncurry (x,u))
    rcases quotient_cover A x with rfl | ⟨y,rfl⟩
    · rw [B.fixed,hq,C.fixed]
    · rw [← (collapseMap A).eqv,hp,hp]
      exact q.eqv (y,u)⟩
  let p := fun u => compose H (endMap B.action u)
  have h₀ := value f (restrict_desc i (p 0) (fun x => (hp x 0).symm) (hq 0).symm h)
  have h₁ := value g (restrict_desc j (p 1) (fun x => (hp x 1).symm) (hq 1).symm h)
  let : CompactSpace B.base := quotient_compact A
  let : T2Space B.base := quotient_haus A
  let e := (homotopyCore B.action (pull G H)).some
  let d : Iso (pull G (p 0)) (pull G (p 1)) :=
    isoTrans (isoSymm (pullComp _ _ _)) (isoTrans e (pullComp _ _ _))
  apply Subtype.ext
  rw [h₀,h₁,of_iso d]

lemma invariant [CompactSpace X] [T2Space X] (h : Rel a b) :
    ∀ {z w}, Graph a z → Graph b w → z = w := by
  induction h with
  | iso i => exact fun f g => iso_invariant i f g
  | path c i j => exact fun f g => path_invariant c i j f g
  | stabilize a D =>
    intro z w f g
    have e := add_graph f (neutral_graph A D)
    rw [add_zero] at e
    exact unique e g
  | refl => exact fun f g => unique f g
  | symm _ ih => exact fun f g => (ih g f).symm
  | @trans a b c _ _ i j =>
    intro z w f g
    obtain ⟨_,hb⟩ := total b
    exact (i f hb).trans (j hb g)
  | @add a b c d _ _ i j =>
    intro z w f g
    obtain ⟨_,ha⟩ := total a
    obtain ⟨_,hb⟩ := total b
    obtain ⟨_,hc⟩ := total c
    obtain ⟨_,hd⟩ := total d
    exact (unique f (add_graph ha hc)).trans
      ((congrArg₂ (· + ·) (i ha hb) (j hc hd)).trans (unique (add_graph hb hd) g))

end Descent

theorem gluingCore : gluingType.{u} := by
  intro X _ _ _ t A
  choose cl hc using (fun a : Triple A => Descent.total a)
  refine ⟨⟨cl,?_,?_,?_,?_,pullKR (collapseMap A),pulls _,?_⟩⟩
  · intro z
    obtain ⟨a,G,n,h,e⟩ := represents_all A z
    exact ⟨a,Descent.unique (hc a) ⟨G,n,h,e⟩⟩
  · intro a b
    exact ⟨fun e => Descent.same (e ▸ hc a : Descent.Graph a (cl b)) (hc b),
      fun i => Descent.invariant i (hc a) (hc b)⟩
  · intro a b
    exact Descent.unique (hc _) (Descent.add_graph (hc a) (hc b))
  · intro a z
    exact ⟨fun h => h ▸ hc a,fun h => Descent.unique (hc a) h⟩
  · intro a
    obtain ⟨G,n,h,e⟩ := hc a
    rw [e]
    exact descent_forget a h

namespace Products
open scoped TensorProduct
variable {G H : RealBundle s} {B : Locus s} {a : Triple A} {b : Triple B}

def finiteModel (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] : Model :=
  let e := (Module.finBasis ℂ V).equivFun
  { carrier := V
    norm := NormedAddCommGroup.induced V _ e e.injective
    space := NormedSpace.induced ℂ V _ e
    finite := inferInstanceAs (FiniteDimensional ℂ V) }

def tensor (D H : Model) := finiteModel (D ⊗[ℂ] H)

def pure (D H : Model) : D →ₗ[ℂ] H →ₗ[ℂ] tensor D H := TensorProduct.mk ℂ _ _

lemma pure_cont {D H : Model} {Z : Type*} [TopologicalSpace Z]
    {u : Z → D} {v : Z → H} {s : Set Z} (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x => pure D H (u x) (v x)) s := by
  let l : D →ₗ[ℂ] H →L[ℂ] tensor D H :=
    { toFun := fun w => (pure D H w).toContinuousLinearMap
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  exact (l.continuous_of_finiteDimensional.comp_continuousOn hu).clm_apply hv

lemma square_tensor (E : RealBundle t) (G : RealBundle s) (x : X) (y : Y)
    (v : E.F x ⊗[ℂ] G.F y) :
    HEq (TensorProduct.map (E.lift (t.act x)) (G.lift (s.act y))
      (TensorProduct.map (E.lift x) (G.lift y) v)) v := by
  have aux {p : X} {q : Y} (hp : p = x) (hq : q = y)
      (i : E.F x →ₗ[ℂ] E.F p) (j : G.F y →ₗ[ℂ] G.F q)
      (hi : ∀ v, HEq (i v) v) (hj : ∀ v, HEq (j v) v) :
      HEq (TensorProduct.map i j v) v := by
    subst p q
    have ei : i = LinearMap.id := LinearMap.ext fun v => eq_of_heq (hi v)
    have ej : j = LinearMap.id := LinearMap.ext fun v => eq_of_heq (hj v)
    rw [ei,ej,TensorProduct.map_id]
    rfl
  rw [TensorProduct.map_map]
  exact aux (t.square x) (s.square y) _ _ (E.square x) (G.square y)

set_option maxHeartbeats 800000 in
def external (E : RealBundle t) (G : RealBundle s) : RealBundle (times t s) where
  F p := tensor (E.F p.1) (G.F p.2)
  U i := E.U i.1 ×ˢ G.U i.2
  isOpen i := (E.isOpen _).prod (G.isOpen _)
  mem i := ⟨E.mem _,G.mem _⟩
  put i p := TensorProduct.map (E.put i.1 p.1) (G.put i.2 p.2)
  get i p := TensorProduct.map (E.get i.1 p.1) (G.get i.2 p.2)
  left i p h := by
    change Function.LeftInverse (TensorProduct.map (E.get i.1 p.1) (G.get i.2 p.2))
      (TensorProduct.map (E.put i.1 p.1) (G.put i.2 p.2))
    intro v
    induction v using TensorProduct.inductionOn with
    | tmul a b => rw [TensorProduct.map_tmul,TensorProduct.map_tmul,
        E.left _ _ h.1 _,G.left _ _ h.2 _]
    | add _ _ u v => rw [map_add,map_add,u,v]
  right i p h := by
    change Function.LeftInverse (TensorProduct.map (E.put i.1 p.1) (G.put i.2 p.2))
      (TensorProduct.map (E.get i.1 p.1) (G.get i.2 p.2))
    intro v
    induction v using TensorProduct.inductionOn with
    | tmul a b => rw [TensorProduct.map_tmul,TensorProduct.map_tmul,
        E.right _ _ h.1 _,G.right _ _ h.2 _]
    | add _ _ u v => rw [map_add,map_add,u,v]
  lift p := TensorProduct.map (E.lift p.1) (G.lift p.2)
  square p v := square_tensor E G _ _ v
  changeChart i j v := by
    change E.F i.1 ⊗[ℂ] G.F i.2 at v
    induction v using TensorProduct.inductionOn with
    | add c d u v =>
      apply (u.add v).congr
      intro x _
      exact map_add ((TensorProduct.map (E.get j.1 x.1) (G.get j.2 x.2)).comp
        (TensorProduct.map (E.put i.1 x.1) (G.put i.2 x.2))) c d
    | tmul a b =>
      exact pure_cont (D := E.F j.1) (H := G.F j.2)
        ((E.changeChart i.1 j.1 a).comp continuous_fst.continuousOn (fun _ h => ⟨h.1.1,h.2.1⟩))
        ((G.changeChart i.2 j.2 b).comp continuous_snd.continuousOn (fun _ h => ⟨h.1.2,h.2.2⟩))
  continuous i j v := by
    change E.F i.1 ⊗[ℂ] G.F i.2 at v
    induction v using TensorProduct.inductionOn with
    | add c d u v =>
      apply (u.add v).congr
      intro x _
      exact map_add ((TensorProduct.map (E.get j.1 (t.act x.1)) (G.get j.2 (s.act x.2))).comp
        ((TensorProduct.map (E.lift x.1) (G.lift x.2)).comp
          (TensorProduct.map (E.put i.1 x.1) (G.put i.2 x.2)))) c d
    | tmul a b =>
      exact pure_cont (D := E.F j.1) (H := G.F j.2)
        ((E.continuous i.1 j.1 a).comp continuous_fst.continuousOn (fun _ h => ⟨h.1.1,h.2.1⟩))
        ((G.continuous i.2 j.2 b).comp continuous_snd.continuousOn (fun _ h => ⟨h.1.2,h.2.2⟩))

def box (E : RealBundle t) (G : RealBundle s) : Box E G where
  bundle := external E G
  e _ _ := LinearEquiv.refl _ _
  real _ _ _ _ := TensorProduct.map_tmul _ _ _ _
  cont i j k v w := (external E G).changeChart (i,j) k (v ⊗ₜ[ℂ] w)

def blocks (a : Triple A) (b : Triple B) : Blocks a b :=
  ⟨box a.E b.E,box a.F b.F,box a.F b.E,box a.E b.F⟩

lemma box_iso (L : Box E G) : ∃ e : Iso (external E G) L.bundle, ∀ p v, e.e p v = L.e p.1 p.2 v := by
  let m : Morph (external E G) L.bundle := {
    m := fun p => (L.e p.1 p.2).toLinearMap
    real := by
      intro p v
      change E.F p.1 ⊗[ℂ] G.F p.2 at v
      change L.e _ _ (TensorProduct.map (E.lift p.1) (G.lift p.2) v) =
        L.bundle.lift p (L.e _ _ v)
      induction v using TensorProduct.inductionOn with
      | add _ _ u v => rw [map_add,map_add,map_add,map_add,u,v]; rfl
      | tmul a b => exact (L.real _ _ _ _).symm
    cont := by
      intro i j v
      change E.F i.1 ⊗[ℂ] G.F i.2 at v
      induction v using TensorProduct.inductionOn with
      | add c d u v =>
        apply (u.add v).congr
        intro x _
        exact map_add ((L.bundle.get j x).comp ((L.e x.1 x.2).toLinearMap.comp
          ((external E G).put i x))) c d
      | tmul a b => exact L.cont i.1 i.2 j a b }
  exact ⟨isoOfBijective m (fun p => (L.e p.1 p.2).bijective),fun _ _ => rfl⟩

def tensorMap (m : Morph E F) (l : Morph G H) : Morph (external E G) (external F H) where
  m p := TensorProduct.map (m.m p.1) (l.m p.2)
  real p v := by
    change E.F p.1 ⊗[ℂ] G.F p.2 at v
    change TensorProduct.map (m.m (t.act p.1)) (l.m (s.act p.2))
      (TensorProduct.map (E.lift p.1) (G.lift p.2) v) =
      TensorProduct.map (F.lift p.1) (H.lift p.2) (TensorProduct.map (m.m p.1) (l.m p.2) v)
    induction v using TensorProduct.inductionOn with
    | add _ _ u v => rw [map_add,map_add,map_add,map_add,u,v]
    | tmul a b => simp only [TensorProduct.map_tmul,m.real,l.real]
  cont i j v := by
    change E.F i.1 ⊗[ℂ] G.F i.2 at v
    induction v using TensorProduct.inductionOn with
    | add c d u v =>
      apply (u.add v).congr
      intro x _
      exact map_add (((external F H).get j x).comp ((TensorProduct.map (m.m x.1) (l.m x.2)).comp
        ((external E G).put i x))) c d
    | tmul a b =>
      exact pure_cont (D := F.F j.1) (H := H.F j.2)
        ((m.cont i.1 j.1 a).comp continuous_fst.continuousOn (fun _ h => ⟨h.1.1,h.2.1⟩))
        ((l.cont i.2 j.2 b).comp continuous_snd.continuousOn (fun _ h => ⟨h.1.2,h.2.2⟩))

@[instance_reducible] def core (g : Metric E) (x : X) : InnerProductSpace.Core ℂ (E.F x) where
  inner := fun v w => g.h x v w
  conj_inner_symm v w := (g.symm x _ _).symm
  add_left a b c := by simp
  smul_left a b r := by simp
  re_inner_nonneg v := by
    by_cases h : v = 0
    · simp [h]
    exact (g.pos x v h).le
  definite v h := by
    by_contra e
    have k := g.pos x v e
    rw [h] at k
    exact lt_irrefl _ k

lemma adj_bij (d : Odd a) (x : X) (h : Function.Bijective (d.up.m x)) :
    Function.Bijective (d.down.m x) := by
  have inj : Function.Injective (d.down.m x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    obtain ⟨v,hv⟩ := h.2 w
    apply (core d.k x).definite
    change d.k.h x w w = 0
    simpa [hv,hw] using d.adj x v w
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (LinearEquiv.ofBijective _ h).finrank_eq.symm).mp inj⟩

lemma seam_bij (d : Odd a) {x : X} (h : x ∈ A.set) : Function.Bijective (d.up.m x) := by
  rw [show ⇑(d.up.m x) = ⇑(a.a.e ⟨x,h⟩) from funext (d.ext ⟨x,h⟩)]
  exact (a.a.e _).bijective

abbrev even (a : Triple A) (b : Triple B) :=
  directSum (external a.E b.E) (external a.F b.F)
abbrev odd (a : Triple A) (b : Triple B) :=
  directSum (external a.F b.E) (external a.E b.F)

def operator (d : Odd a) (k : Odd b) : Morph (even a b) (odd a b) :=
  Ops.pair
    (Ops.sub (Ops.comp (tensorMap d.up (Ops.ident _)) (Ops.fst _ _))
      (Ops.comp (tensorMap (Ops.ident _) k.down) (Ops.snd _ _)))
    (Ops.add (Ops.comp (tensorMap (Ops.ident _) k.up) (Ops.fst _ _))
      (Ops.comp (tensorMap d.down (Ops.ident _)) (Ops.snd _ _)))

lemma operator_bij (d : Odd a) (k : Odd b) (p : X × Y)
    (h : Function.Bijective (d.up.m p.1) ∨ Function.Bijective (k.up.m p.2)) :
    Function.Bijective ((operator d k).m p) :=
  ProductOperator.fromCore (core d.g p.1) (core d.k p.1) (core k.g p.2) (core k.k p.2)
    (d.up.m p.1) (d.down.m p.1) (k.up.m p.2) (k.down.m p.2)
    (fun _ _ => (d.k.symm _ _ _).trans ((congrArg conj (d.adj _ _ _)).trans
      (d.g.symm _ _ _).symm))
    (fun _ _ => (k.k.symm _ _ _).trans ((congrArg conj (k.adj _ _ _)).trans
      (k.g.symm _ _ _).symm))
    (h.imp (fun e => ⟨e,adj_bij d _ e⟩) (fun e => ⟨e,adj_bij k _ e⟩))

def restrict (m : Morph E F) (A : Locus t) : Morph (pull E (inclusion A)) (pull F (inclusion A)) where
  m x := m.m x.val
  real x := m.real x.val
  cont i j v := (m.cont i.val j.val v).comp continuous_subtype_val.continuousOn (fun _ h => h)

def productTriple (d : Odd a) (k : Odd b) : Triple (RealGluingSpec.union A B) :=
  ⟨even a b,odd a b,isoSeam (isoOfBijective (restrict (operator d k) _)
    (fun p => operator_bij d k p.val (Or.imp (seam_bij d) (seam_bij k) p.property)))⟩

lemma change_box (d : Odd a) (k : Odd b) (L : Blocks a b) :
    (∃ f, Computes d k L f) ∧ ∀ f, Computes d k L f →
      Rel (productTriple d k) ⟨_,_,f⟩ := by
  obtain ⟨eg,heg⟩ := box_iso L.eg
  obtain ⟨fh,hfh⟩ := box_iso L.fh
  obtain ⟨fg,hfg⟩ := box_iso L.fg
  obtain ⟨eh,heh⟩ := box_iso L.eh
  let i := sumIso eg fh
  let j := sumIso fg eh
  let a' := productTriple d k
  let f : ProductSeam L := reframe a' i j
  have hf : Computes d k L f := by
    intro p v w
    let u : (even a b).F p.val := (v,w)
    have h : (L.eg.e p.val.1 p.val.2 v,L.fh.e p.val.1 p.val.2 w) = i.e p.val u :=
      Prod.ext (heg p.val v).symm (hfh p.val w).symm
    dsimp only
    erw [h]
    change j.e p.val (a'.a.e p ((i.e p.val).symm (i.e p.val u))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact Prod.ext (hfg p.val (a'.a.e p u).1) (heh p.val (a'.a.e p u).2)
  refine ⟨⟨f,hf⟩,fun g hg => .iso ⟨i,j,?_⟩⟩
  intro p v
  change j.e p.val (a'.a.e p v) = g.e p (i.e p.val v)
  have h : i.e p.val v = (L.eg.e p.val.1 p.val.2 v.1,L.fh.e p.val.1 p.val.2 v.2) :=
    Prod.ext (heg p.val v.1) (hfh p.val v.2)
  erw [h,hg p v.1 v.2]
  exact Prod.ext (hfg p.val (a'.a.e p v).1) (heh p.val (a'.a.e p v).2)

def euclid (n : ℕ) : Vec n →ₛₗ[starRingEnd ℂ] Vec n →ₗ[ℂ] ℂ where
  toFun v := {
    toFun w := ∑ i, conj (v i) * w i
    map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro c w
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _ }
  map_add' := by
    intro v w
    ext u
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro c v
    ext u
    simp [mul_assoc,Finset.mul_sum]

lemma dot_pos {n : ℕ} (v : Vec n) (h : v ≠ 0) : 0 < (euclid n v v).re := by
  change 0 < (∑ i, conj (v i) * v i).re
  rw [Complex.re_sum]
  have aux (i : Fin n) : (conj (v i) * v i).re = ‖v i‖ ^ 2 := by
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp only [aux]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi)⟩

def metric {n : ℕ} (S : Split E n) : Metric E where
  h x := {
    toFun v := (euclid n (S.incl x v)).comp (S.incl x)
    map_add' := by intro a b; ext; simp
    map_smul' := by intro c v; ext; simp }
  symm x v w := by
    change (∑ i, conj (S.incl x v i) * S.incl x w i) =
      conj (∑ i, conj (S.incl x w i) * S.incl x v i)
    simp [mul_comm]
  pos x v h := dot_pos (S.incl x v) (by
    intro e
    apply h
    rw [← S.proj_incl x v,e,map_zero])
  real x v w := by
    change euclid n (S.incl _ (E.lift x v)) (S.incl _ (E.lift x w)) =
      conj (euclid n (S.incl x v) (S.incl x w))
    have aux (u : E.F x) : S.incl _ (E.lift x u) = star (S.incl x u) := S.i.real x u
    rw [aux,aux]
    simp [euclid]
  cont i v w := by
    have c (u : E.F i) : ContinuousOn (fun y => S.incl y (E.put i y u)) (E.U i) :=
      (S.i.cont i i u).mono (fun _ h => ⟨h,mem_univ _⟩)
    change ContinuousOn (fun y => ∑ j, conj (S.incl y (E.put i y v) j) *
      S.incl y (E.put i y w) j) _
    exact continuousOn_finsetSum _ fun j _ =>
      ((continuous_apply j).comp_continuousOn (c v)).star.mul
        ((continuous_apply j).comp_continuousOn (c w))

def degree (E : RealBundle t) (i : X) := Module.finrank ℂ (E.F i)
def basis (E : RealBundle t) (i : X) : Module.Basis (Fin (degree E i)) ℂ (E.F i) :=
  Module.finBasis ℂ (E.F i)

def gram (g : Metric E) (i x : X) : E.F i →L[ℂ] Vec (degree E i) :=
  (LinearMap.pi (fun j =>
    (g.h x (E.put i x (basis E i j))).comp (E.put i x))).toContinuousLinearMap

lemma gram_at (g : Metric E) (i x : X) (hx : x ∈ E.U i) : ContinuousAt (gram g i) x := by
  apply continuousAt_clm_apply.mpr
  intro v
  apply continuousAt_pi.mpr
  intro j
  exact (g.cont i _ v).continuousAt ((E.isOpen i).mem_nhds hx)

lemma ext_basis (i x : X) (hx : x ∈ E.U i)
    (f l : E.F x →ₛₗ[starRingEnd ℂ] ℂ)
    (h : ∀ j, f (E.put i x (basis E i j)) = l (E.put i x (basis E i j))) (v : E.F x) :
    f v = l v := by
  have e : f.comp (E.put i x) = l.comp (E.put i x) := (basis E i).ext h
  have p := DFunLike.congr_fun e (E.get i x v)
  simpa only [LinearMap.comp_apply,E.right i x hx _] using p

def first (g : Metric E) (x : X) (w : E.F x) : E.F x →ₛₗ[starRingEnd ℂ] ℂ where
  toFun v := g.h x v w
  map_add' := by intros; simp
  map_smul' := by intros; simp

lemma metric_ext (g : Metric E) (x : X) (u v : E.F x)
    (h : ∀ w, g.h x w u = g.h x w v) : u = v := by
  apply sub_eq_zero.mp
  apply (core g x).definite
  change g.h x (u-v) (u-v) = 0
  rw [map_sub,h,sub_self]

lemma gram_inv (g : Metric E) (i x : X) (hx : x ∈ E.U i) : (gram g i x).IsInvertible := by
  have hi : Function.Injective (gram g i x) := by
    intro u v h
    apply (frame E i x hx).injective
    exact metric_ext g x (E.put i x u) (E.put i x v)
      (ext_basis i x hx (first g x _) (first g x _) (fun j => congrFun h j))
  have hd : Module.finrank ℂ (E.F i) = Module.finrank ℂ (Vec (degree E i)) := by
    unfold Vec degree; rw [Module.finrank_pi,Fintype.card_fin]
  have hb : Function.Bijective (gram g i x).toLinearMap :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  exact ⟨(LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv,rfl⟩

lemma gram_back (g : Metric E) (i x : X) (hx : x ∈ E.U i) :
    ContinuousAt (fun y => (gram g i y).inverse) x := by
  apply continuousAt_clm_apply.mpr
  intro v
  apply inverseAt (D := E.F i) (H := (trivial t (degree E i)).F i)
    (gram g i) (gram_at g i x hx) (fun y w => (gram g i y).inverse w) _ v
  filter_upwards [(E.isOpen i).mem_nhds hx] with y hy
  obtain ⟨e,he⟩ := gram_inv g i y hy
  refine ⟨e,he,fun w => ?_⟩
  erw [← he,ContinuousLinearMap.inverse_equiv]
  rfl

def rhs (m : Morph E F) (k : Metric F) (i x : X) : F.F x →ₗ[ℂ] Vec (degree E i) :=
  LinearMap.pi fun j => k.h x (m.m x (E.put i x (basis E i j)))

def adj (m : Morph E F) (g : Metric E) (k : Metric F) : FieldMap F E :=
  fun x => (E.put x x).comp ((gram g x x).inverse.toLinearMap.comp (rhs m k x x))

lemma adj_eq (m : Morph E F) (g : Metric E) (k : Metric F) (x : X) (v : E.F x) (w : F.F x) :
    k.h x (m.m x v) w = g.h x v (adj m g k x w) := by
  apply ext_basis x x (E.mem x) ((first k x w).comp (m.m x)) (first g x _) _ v
  intro j
  exact congrFun ((gram_inv g x x (E.mem x)).self_apply_inverse (rhs m k x x w)).symm j

lemma adj_real (m : Morph E F) (g : Metric E) (k : Metric F) (x : X) (w : F.F x) :
    adj m g k (t.act x) (F.lift x w) = E.lift x (adj m g k x w) := by
  apply metric_ext g
  intro v
  have hs : Function.Surjective (E.lift x) := by
    intro u
    refine ⟨move E (t.square x) (E.lift _ u),?_⟩
    exact eq_of_heq ((lift_heq E (t.square x).symm (move_heq E (t.square x) _)).trans
      (E.square _ u))
  obtain ⟨a,rfl⟩ := hs v
  rw [← adj_eq,m.real,k.real,g.real,adj_eq]

lemma rhs_cont (m : Morph E F) (k : Metric F) (i j : X) (w : F.F j) :
    ContinuousOn (fun x => rhs m k i x (F.put j x w)) (E.U i ∩ F.U j) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro a
  let N : X → F.F j →ₛₗ[starRingEnd ℂ] ℂ :=
    fun y => (first k y (F.put j y w)).comp (F.put j y)
  have c (v : F.F j) : ContinuousAt (fun y => N y v) x :=
    (k.cont j v w).continuousAt ((F.isOpen j).mem_nhds hx.2)
  apply (semievalAt (D := F.F j) (H := complexModel) N c
    ((m.cont i j (basis E i a)).continuousAt
      (((E.isOpen i).inter (F.isOpen j)).mem_nhds hx))).congr
  filter_upwards [(F.isOpen j).mem_nhds hx.2] with y hy
  change k.h y (F.put j y (F.get j y (m.m y (E.put i y (basis E i a))))) _ = _
  rw [F.right _ _ hy _]
  rfl

def adjoint (m : Morph E F) (g : Metric E) (k : Metric F) : Morph F E where
  m := adj m g k
  real := adj_real m g k
  cont j i w := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply ((gram_back g i x hx.2).clm_apply
      ((rhs_cont m k i j w).continuousAt
        (((E.isOpen i).inter (F.isOpen j)).mem_nhds ⟨hx.2,hx.1⟩))).congr
    filter_upwards [(E.isOpen i).mem_nhds hx.2] with y hy
    apply (gram_inv g i y hy).injective
    rw [(gram_inv g i y hy).self_apply_inverse]
    funext a
    change k.h y (m.m y (E.put i y (basis E i a))) (F.put j y w) =
      g.h y (E.put i y (basis E i a)) (E.put i y (E.get i y (adj m g k y (F.put j y w))))
    rw [E.right _ _ hy _,adj_eq]

lemma existsMetric [CompactSpace X] [T2Space X] (E : RealBundle t) : Nonempty (Metric E) := by
  obtain ⟨n,i,r,h⟩ := retract E
  exact ⟨metric (n := n) ⟨i,r,h⟩⟩

lemma existsOdd [CompactSpace X] [T2Space X] (a : Triple A) : Nonempty (Odd a) := by
  obtain ⟨u,_,_,_,_,_,e⟩ := extensionCore A _ _ a.a
  obtain ⟨g⟩ := existsMetric a.E
  obtain ⟨k⟩ := existsMetric a.F
  exact ⟨⟨u,adjoint u g k,g,k,adj_eq u g k,e⟩⟩

open scoped unitInterval

def blend (a b : Morph E F) (u : I) : Morph E F where
  m x := (1 - (u.val : ℂ)) • a.m x + (u.val : ℂ) • b.m x
  real x v := by
    simp only [LinearMap.add_apply,LinearMap.smul_apply,a.real,b.real,map_add,map_smulₛₗ,
      map_sub,map_one,Complex.conj_ofReal]
  cont i j v := by
    simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
    exact (continuousOn_const.smul (a.cont i j v)).add (continuousOn_const.smul (b.cont i j v))

lemma blend_same {D : Model} (u : I) (v : D) :
    (1 - (u.val : ℂ)) • v + (u.val : ℂ) • v = v := by
  rw [← add_smul,sub_add_cancel,one_smul]

def deform (d : Odd a) (e : Iso a.E a.F) (he : ∀ x : A.set, ∀ v, e.e x.val v = a.a.e x v)
    (u : I) : Odd a where
  up := blend d.up (Ops.ofIso e) u
  down := blend d.down (adjoint (Ops.ofIso e) d.g d.k) u
  g := d.g
  k := d.k
  adj x v w := by
    change d.k.h x ((1 - (u.val : ℂ)) • d.up.m x v + (u.val : ℂ) • (Ops.ofIso e).m x v) w =
      d.g.h x v ((1 - (u.val : ℂ)) • d.down.m x w +
        (u.val : ℂ) • adj (Ops.ofIso e) d.g d.k x w)
    simp only [map_add,map_smulₛₗ,map_sub,map_one,Complex.conj_ofReal,LinearMap.add_apply,
      LinearMap.smul_apply,d.adj,adj_eq (Ops.ofIso e) d.g d.k x v w,RingHom.id_apply]
  ext x v := by
    change (1 - (u.val : ℂ)) • d.up.m x.val v + (u.val : ℂ) • e.e x.val v = _
    rw [he,d.ext]
    exact blend_same (D := a.F.F x.val) u _

def pr (t : Action X) : Map (cylinder t) t := ⟨⟨Prod.fst,continuous_fst⟩,fun _ => rfl⟩

def line (m l : Morph E F) : Morph (pull E (pr t)) (pull F (pr t)) where
  m x := (blend m l x.2).m x.1
  real x := (blend m l x.2).real x.1
  cont i j v := by
    let c : X × I → ℂ := fun x => x.2.val
    have hc : Continuous c := Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_snd)
    change ContinuousOn (fun x : X × I => F.get j.1 x.1
      ((1-c x) • m.m x.1 (E.put i.1 x.1 v) + c x • l.m x.1 (E.put i.1 x.1 v))) _
    simp only [map_add,map_smul]
    exact ((continuous_const.sub hc).continuousOn.smul
      ((m.cont i.1 j.1 v).comp continuous_fst.continuousOn (fun _ h => h))).add
        (hc.continuousOn.smul ((l.cont i.1 j.1 v).comp continuous_fst.continuousOn (fun _ h => h)))

def seamOn (A : Locus t) (m : Morph E F) (h : ∀ x ∈ A.set, Function.Bijective (m.m x)) :
    Triple A :=
  ⟨E,F,isoSeam (isoOfBijective (restrict m A) (fun x => h x.val x.property))⟩

lemma homotopic_ext (m l : Morph E F) (α : Seam E F A)
    (hs : ∀ (x : A.set) v, α.e x v = m.m x.val v)
    (h : ∀ u x, x ∈ A.set → Function.Bijective ((blend m l u).m x))
    (hl : ∀ x, Function.Bijective (l.m x)) :
    ∃ b, Rel (A := A) ⟨E,F,α⟩ b ∧ Descent.Extends b := by
  let b := seamOn A l (fun x _ => hl x)
  let c := seamOn (cyl A) (line m l) (fun x hx => h x.2 x.1 hx)
  refine ⟨b,.path c ⟨isoRefl E,isoRefl F,?_⟩ ⟨isoRefl E,isoRefl F,?_⟩,
    isoOfBijective l hl,fun _ _ => rfl⟩
  · intro x v
    change α.e x v = (blend m l 0).m x.val v
    simp [blend,hs]
  · intro x v
    change l.m x.val v = (blend m l 1).m x.val v
    simp [blend]

lemma operator_apply (d : Odd a) (k : Odd b) (p : X × Y) (v : (even a b).F p) :
    (operator d k).m p v =
      (TensorProduct.map (d.up.m p.1) LinearMap.id v.1 -
        TensorProduct.map LinearMap.id (k.down.m p.2) v.2,
       TensorProduct.map LinearMap.id (k.up.m p.2) v.1 +
        TensorProduct.map (d.down.m p.1) LinearMap.id v.2) := rfl

lemma blend_apply (m l : Morph E F) (x : X) (u : I) (v : E.F x) :
    (blend m l u).m x v = (1 - (u.val : ℂ)) • m.m x v + (u.val : ℂ) • l.m x v := rfl

lemma mixBlocks {U V W Z : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup Z] [Module ℂ U] [Module ℂ V] [Module ℂ W] [Module ℂ Z]
    (f f' : U →ₗ[ℂ] W) (g g' : V →ₗ[ℂ] W) (h h' : U →ₗ[ℂ] Z) (l l' : V →ₗ[ℂ] Z)
    (x : U) (y : V) (r s : ℂ) :
    r • (f x - g y,h x + l y) + s • (f' x - g' y,h' x + l' y) =
      ((r • f + s • f') x - (r • g + s • g') y,(r • h + s • h') x + (r • l + s • l') y) := by
  ext <;> simp only [LinearMap.add_apply,LinearMap.smul_apply,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_add,smul_sub] <;> abel

lemma operator_path (d d' : Odd a) (k k' : Odd b) (u : I)
    (f : Odd a) (g : Odd b)
    (hu : f.up = blend d.up d'.up u) (hd : f.down = blend d.down d'.down u)
    (hv : g.up = blend k.up k'.up u) (hl : g.down = blend k.down k'.down u)
    (p : X × Y) :
    (blend (operator d k) (operator d' k') u).m p = (operator f g).m p := by
  apply LinearMap.ext
  intro v
  rw [blend_apply,operator_apply,operator_apply,operator_apply,hu,hd,hv,hl]
  simp only [blend,TensorProduct.map_add_left,TensorProduct.map_add_right,
    TensorProduct.map_smul_left,TensorProduct.map_smul_right]
  exact mixBlocks (TensorProduct.map (d.up.m p.1) LinearMap.id)
    (TensorProduct.map (d'.up.m p.1) LinearMap.id) (TensorProduct.map LinearMap.id (k.down.m p.2))
    (TensorProduct.map LinearMap.id (k'.down.m p.2)) (TensorProduct.map LinearMap.id (k.up.m p.2))
    (TensorProduct.map LinearMap.id (k'.up.m p.2)) (TensorProduct.map (d.down.m p.1) LinearMap.id)
    (TensorProduct.map (d'.down.m p.1) LinearMap.id) v.1 v.2 (1 - (u.val : ℂ)) u.val

lemma blend_const (m : Morph E F) (u : I) : m = blend m m u := by
  have h : ∀ x, m.m x = (blend m m u).m x := fun x =>
    LinearMap.ext fun v => (blend_same (D := F.F x) u (m.m x v)).symm
  exact (show ∀ a b : Morph E F, a.m = b.m → a = b by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ e
    congr) m _ (funext h)

def replacement (d : Odd a) (e : Iso a.E a.F)
    (he : ∀ x : A.set, ∀ v, e.e x.val v = a.a.e x v) : Odd a :=
  ⟨Ops.ofIso e,adjoint (Ops.ofIso e) d.g d.k,d.g,d.k,adj_eq _ _ _,he⟩

lemma cl_zero (c : Classification A) (a : Triple A) (e : Descent.Extends a) :
    c.cl a = 0 := by
  obtain ⟨m,h⟩ := e
  have he : Rel a (neutral A a.F) := .iso ⟨m,isoRefl _,fun x v => (h x v).symm⟩
  have add := (c.eq _ _).mpr (Rel.stabilize a a.F)
  rw [c.sum] at add
  rw [(c.eq _ _).mpr he]
  exact (left_eq_add.mp add).symm.symm

lemma product_vanish (d : Odd a) (k : Odd b)
    (c : Classification (RealGluingSpec.union A B)) (h : Descent.Extends a ∨ Descent.Extends b) :
    c.cl (productTriple d k) = 0 := by
  suffices ∃ d' : Odd a, ∃ k' : Odd b,
      (∀ u p, p ∈ (RealGluingSpec.union A B).set →
        Function.Bijective ((blend (operator d k) (operator d' k') u).m p)) ∧
      ∀ p, Function.Bijective ((operator d' k').m p) by
    obtain ⟨d',k',hp,he⟩ := this
    obtain ⟨l,i,e⟩ := homotopic_ext (operator d k) (operator d' k')
      (productTriple d k).a (fun _ _ => rfl) hp he
    exact ((c.eq _ _).mpr i).trans (cl_zero c l e)
  rcases h with ⟨e,he⟩|⟨e,he⟩
  · let d' := replacement d e he
    refine ⟨d',k,?_,fun p => operator_bij d' k p (.inl (e.e _).bijective)⟩
    intro u p hp
    let f := deform d e he u
    rw [operator_path d d' k k u f k rfl rfl (blend_const _ _) (blend_const _ _)]
    exact operator_bij f k p (Or.imp (seam_bij f) (seam_bij k) hp)
  · let k' := replacement k e he
    refine ⟨d,k',?_,fun p => operator_bij d k' p (.inr (e.e _).bijective)⟩
    intro u p hp
    let g := deform k e he u
    rw [operator_path d d k k' u d g (blend_const _ _) (blend_const _ _) rfl rfl]
    exact operator_bij d g p (Or.imp (seam_bij d) (seam_bij g) hp)

def sumMetric (g : Metric E) (h : Metric F) : Metric (directSum E F) where
  h x := {
    toFun v := (g.h x v.1).coprod (h.h x v.2)
    map_add' := by
      intro v w
      apply LinearMap.ext
      intro u
      change g.h x (v.1+w.1) u.1 + h.h x (v.2+w.2) u.2 = (g.h x v.1 u.1 + h.h x v.2 u.2) + (g.h x w.1 u.1 + h.h x w.2 u.2)
      simp only [map_add,LinearMap.add_apply]
      abel
    map_smul' := by
      intro c v
      apply LinearMap.ext
      intro w
      change g.h x (c • v.1) w.1 + h.h x (c • v.2) w.2 =
        conj c • (g.h x v.1 w.1 + h.h x v.2 w.2)
      rw [map_smulₛₗ,map_smulₛₗ,smul_add]
      rfl }
  symm x v w := by
    change g.h x v.1 w.1 + h.h x v.2 w.2 = conj (g.h x w.1 v.1 + h.h x w.2 v.2)
    rw [map_add,← g.symm,← h.symm]
  pos x v hv := by
    change 0 < (g.h x v.1 v.1 + h.h x v.2 v.2).re
    rw [Complex.add_re]
    by_cases e : v.1 = 0
    · have f : v.2 ≠ 0 := fun f => hv (Prod.ext e f)
      simpa [e] using h.pos x v.2 f
    exact add_pos_of_pos_of_nonneg (g.pos x v.1 e) ((core h x).re_inner_nonneg v.2)
  real x v w := by
    change g.h _ (E.lift x v.1) (E.lift x w.1) + h.h _ (F.lift x v.2) (F.lift x w.2) =
      conj (g.h x v.1 w.1 + h.h x v.2 w.2)
    rw [g.real,h.real,map_add]
  cont i v w := ((g.cont i v.1 w.1).mono inter_subset_left).add
    ((h.cont i v.2 w.2).mono inter_subset_right)

def sumMorph {D J : RealBundle t} (f : Morph E F) (g : Morph D J) :
    Morph (directSum E D) (directSum F J) :=
  Ops.pair (Ops.comp f (Ops.fst _ _)) (Ops.comp g (Ops.snd _ _))

def sumOdd {a' : Triple A} (d : Odd a) (d' : Odd a') : Odd (plus a a') where
  up := sumMorph d.up d'.up
  down := sumMorph d.down d'.down
  g := sumMetric d.g d'.g
  k := sumMetric d.k d'.k
  adj x v w := congrArg₂ (· + ·) (d.adj x v.1 w.1) (d'.adj x v.2 w.2)
  ext x v := Prod.ext (d.ext x v.1) (d'.ext x v.2)

def distL (E F : RealBundle t) (G : RealBundle s) :
    Iso (external (directSum E F) G) (directSum (external E G) (external F G)) :=
  isoOfBijective (Ops.pair (tensorMap (Ops.fst E F) (Ops.ident G))
    (tensorMap (Ops.snd E F) (Ops.ident G))) (by
      intro p
      let e := TensorProduct.prodLeft ℂ ℂ (E.F p.1) (F.F p.1) (G.F p.2)
      suffices h : (fun v : ((E.F p.1) × (F.F p.1)) ⊗[ℂ] (G.F p.2) =>
          (TensorProduct.map (LinearMap.fst ℂ _ _) LinearMap.id v,
           TensorProduct.map (LinearMap.snd ℂ _ _) LinearMap.id v)) = e by
        exact (congrArg Function.Bijective h).mpr e.bijective
      funext v
      induction v using TensorProduct.inductionOn with
      | tmul => rfl
      | add _ _ h k => rw [map_add,map_add,map_add,← h,← k]; rfl)

def distR (E : RealBundle t) (G H : RealBundle s) :
    Iso (external E (directSum G H)) (directSum (external E G) (external E H)) :=
  isoOfBijective (Ops.pair (tensorMap (Ops.ident E) (Ops.fst G H))
    (tensorMap (Ops.ident E) (Ops.snd G H))) (by
      intro p
      let e := TensorProduct.prodRight ℂ ℂ (E.F p.1) (G.F p.2) (H.F p.2)
      suffices h : (fun v : (E.F p.1) ⊗[ℂ] ((G.F p.2) × (H.F p.2)) =>
          (TensorProduct.map LinearMap.id (LinearMap.fst ℂ _ _) v,
           TensorProduct.map LinearMap.id (LinearMap.snd ℂ _ _) v)) = e by
        exact (congrArg Function.Bijective h).mpr e.bijective
      funext v
      induction v using TensorProduct.inductionOn with
      | tmul => rfl
      | add _ _ h k => rw [map_add,map_add,map_add,← h,← k]; rfl)

section Algebra
variable {D J P Q D' J' P' Q' : Type}
  [AddCommGroup D] [AddCommGroup J] [AddCommGroup P] [AddCommGroup Q]
  [AddCommGroup D'] [AddCommGroup J'] [AddCommGroup P'] [AddCommGroup Q']
  [Module ℂ D] [Module ℂ J] [Module ℂ P] [Module ℂ Q]
  [Module ℂ D'] [Module ℂ J'] [Module ℂ P'] [Module ℂ Q']

lemma naturalBlock (f : D →ₗ[ℂ] J) (l : J →ₗ[ℂ] D) (g : P →ₗ[ℂ] Q) (k : Q →ₗ[ℂ] P)
    (f' : D' →ₗ[ℂ] J') (l' : J' →ₗ[ℂ] D') (g' : P' →ₗ[ℂ] Q') (k' : Q' →ₗ[ℂ] P')
    (u : D →ₗ[ℂ] D') (v : J →ₗ[ℂ] J') (w : P →ₗ[ℂ] P') (z : Q →ₗ[ℂ] Q')
    (hu : v.comp f = f'.comp u) (hv : u.comp l = l'.comp v)
    (hw : z.comp g = g'.comp w) (hz : w.comp k = k'.comp z)
    (a : D ⊗[ℂ] P) (b : J ⊗[ℂ] Q) :
    (TensorProduct.map v w (TensorProduct.map f LinearMap.id a - TensorProduct.map LinearMap.id k b),
     TensorProduct.map u z (TensorProduct.map LinearMap.id g a + TensorProduct.map l LinearMap.id b)) =
    (TensorProduct.map f' LinearMap.id (TensorProduct.map u w a) -
      TensorProduct.map LinearMap.id k' (TensorProduct.map v z b),
     TensorProduct.map LinearMap.id g' (TensorProduct.map u w a) +
      TensorProduct.map l' LinearMap.id (TensorProduct.map v z b)) := by
  simp only [map_sub,map_add,TensorProduct.map_map,LinearMap.id_comp,LinearMap.comp_id,hu,hv,hw,hz]

end Algebra

lemma natural_op {a' : Triple A} {b' : Triple B} (d : Odd a) (l : Odd a') (k : Odd b) (r : Odd b')
    (u : Morph a.E a'.E) (v : Morph a.F a'.F) (w : Morph b.E b'.E) (z : Morph b.F b'.F)
    (hu : ∀ x, (v.m x).comp (d.up.m x) = (l.up.m x).comp (u.m x))
    (hv : ∀ x, (u.m x).comp (d.down.m x) = (l.down.m x).comp (v.m x))
    (hw : ∀ y, (z.m y).comp (k.up.m y) = (r.up.m y).comp (w.m y))
    (hz : ∀ y, (w.m y).comp (k.down.m y) = (r.down.m y).comp (z.m y))
    (p : X × Y) (x : (even a b).F p) :
    (sumMorph (tensorMap v w) (tensorMap u z)).m p ((operator d k).m p x) =
      (operator l r).m p ((sumMorph (tensorMap u w) (tensorMap v z)).m p x) :=
  naturalBlock _ _ _ _ _ _ _ _ (u.m _) (v.m _) (w.m _) (z.m _)
    (hu p.1) (hv p.1) (hw p.2) (hz p.2) x.1 x.2

lemma rel_left {a' : Triple A} (d : Odd a) (l : Odd a') (k : Odd b) :
    Rel (productTriple (sumOdd d l) k) (plus (productTriple d k) (productTriple l k)) := by
  let i := isoTrans (sumIso (distL a.E a'.E b.E) (distL a.F a'.F b.F)) (Descent.shuffle _ _ _ _)
  let j := isoTrans (sumIso (distL a.F a'.F b.E) (distL a.E a'.E b.F)) (Descent.shuffle _ _ _ _)
  refine .iso ⟨i,j,?_⟩
  intro p x
  exact Prod.ext
    (natural_op (sumOdd d l) d k k (Ops.fst _ _) (Ops.fst _ _) (Ops.ident _) (Ops.ident _)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) p.val x)
    (natural_op (sumOdd d l) l k k (Ops.snd _ _) (Ops.snd _ _) (Ops.ident _) (Ops.ident _)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) p.val x)

lemma rel_right {b' : Triple B} (d : Odd a) (k : Odd b) (r : Odd b') :
    Rel (productTriple d (sumOdd k r)) (plus (productTriple d k) (productTriple d r)) := by
  let i := isoTrans (sumIso (distR a.E b.E b'.E) (distR a.F b.F b'.F)) (Descent.shuffle _ _ _ _)
  let j := isoTrans (sumIso (distR a.F b.E b'.E) (distR a.E b.F b'.F)) (Descent.shuffle _ _ _ _)
  refine .iso ⟨i,j,?_⟩
  intro p x
  exact Prod.ext
    (natural_op d d (sumOdd k r) k (Ops.ident _) (Ops.ident _) (Ops.fst _ _) (Ops.fst _ _)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) p.val x)
    (natural_op d d (sumOdd k r) r (Ops.ident _) (Ops.ident _) (Ops.snd _ _) (Ops.snd _ _)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) p.val x)

lemma factors [T2Space X] [CompactSpace X] {D : Type*} [AddCommGroup D]
    (c : Classification A) (f : ∀ a : Triple A, Odd a → D)
    (add : ∀ a b d k, f (plus a b) (sumOdd d k) = f a d + f b k)
    (zero : ∀ a d, Descent.Extends a → f a d = 0) :
    ∃ m : K A →+ D, ∀ a d, m (c.cl a) = f a d := by
  have null (a : Triple A) (d : Odd a) (h : c.cl a = 0) : f a d = 0 := by
    obtain ⟨W,e⟩ := Descent.detect ((c.descent a 0).mp h)
    obtain ⟨k⟩ := existsOdd (neutral A W)
    have v := zero _ (sumOdd d k) e
    rw [add,zero _ k ⟨isoRefl W,fun _ _ => rfl⟩,add_zero] at v
    exact v
  have eq (a b : Triple A) (d : Odd a) (l : Odd b) (h : c.cl a = c.cl b) : f a d = f b l := by
    obtain ⟨p,hp⟩ := c.onto (-c.cl b)
    obtain ⟨k⟩ := existsOdd p
    have u := null _ (sumOdd d k) (by rw [c.sum,h,hp,add_neg_cancel])
    have v := null _ (sumOdd l k) (by rw [c.sum,hp,add_neg_cancel])
    rw [add] at u v
    exact add_right_cancel (u.trans v.symm)
  choose a ha using c.onto
  let d := fun x => (existsOdd (a x)).some
  let m := fun x => f (a x) (d x)
  have hm (b : Triple A) (k : Odd b) : m (c.cl b) = f b k := eq _ _ _ _ (ha _)
  refine ⟨⟨⟨m,null _ _ (ha 0)⟩,?_⟩,hm⟩
  intro x y
  exact (eq _ _ _ (sumOdd (d x) (d y)) (by rw [ha,c.sum,ha,ha])).trans (add _ _ _ _)

lemma pairing [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (l : Classification A) (r : Classification B) (p : Classification (RealGluingSpec.union A B)) :
    ∃ m : K A →+ K B →+ K (RealGluingSpec.union A B),
      ∀ (a : Triple A) (b : Triple B) (d : Odd a) (k : Odd b), m (l.cl a) (r.cl b) = p.cl (productTriple d k) := by
  have right (a : Triple A) (d : Odd a) : ∃ m : K B →+ K (RealGluingSpec.union A B),
      ∀ (b : Triple B) (k : Odd b), m (r.cl b) = p.cl (productTriple d k) :=
    factors r (fun _ k => p.cl (productTriple d k))
      (fun _ _ k j => ((p.eq _ _).mpr (rel_right d k j)).trans (p.sum _ _))
      (fun _ k e => product_vanish d k p (.inr e))
  choose f hf using right
  have add (a a' : Triple A) (d : Odd a) (d' : Odd a') :
      f _ (sumOdd d d') = f _ d + f _ d' := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨b,rfl⟩ := r.onto x
    obtain ⟨k⟩ := existsOdd b
    rw [AddMonoidHom.add_apply,hf _ _ b k,hf _ d b k,hf _ d' b k,
      (p.eq _ _).mpr (rel_left d d' k),p.sum]
  have zero (a : Triple A) (d : Odd a) (e : Descent.Extends a) : f _ d = 0 := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨b,rfl⟩ := r.onto x
    obtain ⟨k⟩ := existsOdd b
    exact (hf a d b k).trans (product_vanish d k p (.inl e))
  obtain ⟨m,hm⟩ := factors l f add zero
  exact ⟨m,fun a b d k => by rw [hm a d,hf a d b k]⟩

end Products

theorem productCore : productType.{u} := by
  intro X Y _ _ _ _ _ _ t s A B
  obtain ⟨l⟩ := gluingCore A
  obtain ⟨r⟩ := gluingCore B
  obtain ⟨p⟩ := gluingCore (RealGluingSpec.union A B)
  obtain ⟨m,hm⟩ := Products.pairing l r p
  refine ⟨l,r,p,m,fun a b => ⟨Products.existsOdd a,Products.existsOdd b,
    ⟨Products.blocks a b⟩,?_⟩⟩
  intro d k L
  obtain ⟨h,g⟩ := Products.change_box d k L
  exact ⟨h,fun f e => (hm a b d k).trans ((p.eq _ _).mpr (g f e))⟩
