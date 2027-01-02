import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.VectorPaths
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Grassmann
import Mathlib.Topology.TietzeExtension
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointTopology JointTopology.Bundles JointTopology.Bundles.Grass
open Frames Models Set unitInterval Topology
namespace IndexGeometry.TOP08.VectorPaths
open VectorSpec TOP05
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  {W : JointTopology.VBundle ℝ X}

lemma bc (W : JointTopology.VBundle ℝ X) : Continuous (base (P := P) W) :=
  continuous_fst.prodMk ((FiberBundle.continuous_proj W.F W.E).comp continuous_snd)

lemma fc (a : Family W P) :
    Continuous (fun z : P × W.Total => a.j z.1 z.2.1 z.2.2) :=
  continuousOn_univ.mp a.valid.1

def cut (n : ℕ) : (ℕ → ℝ) →ₗ[ℝ] Std ℝ n :=
  LinearMap.pi fun i => LinearMap.proj i.val

lemma classify (a : Family W P) : ∃ f, Over a f := by
  obtain ⟨n,hn⟩ := a.valid.2.2
  let q : C(P × X,X) := ⟨Prod.snd,continuous_snd⟩
  let V := W.pullback q
  have eq (p x) : zeroPad.comp ((cut n).comp (a.j p x)) = a.j p x := by
    ext v k
    by_cases h : k < n
    · simp [zeroPad,h,cut]
    · simp [zeroPad,h,hn p x trivial v k (le_of_not_gt h)]
  let i : GrassSpec.Injection V n := {
    i := fun z => (cut n).comp (a.j z.1 z.2)
    inj := by
      intro z v w h
      apply a.valid.2.1 z.1 z.2 trivial
      rw [← eq z.1 z.2]
      exact congrArg zeroPad h
    cont := by
      have c := (fc a).comp ((Operations.base_cont W q).fst.prodMk (Operations.lift_cont W q))
      exact continuous_pi fun k => (continuous_apply k.val).comp c }
  obtain ⟨f,h⟩ := Grassmann.classifyOrdinary i
  refine ⟨⟨fun z => extendPlane le_top (f z),?_⟩, fun p x => ?_⟩
  · have c : Continuous (extendPlane (𝕜 := ℝ) (r := V.rank) (s := ↑n) le_top) := by
      unfold unionPlanes
      exact continuous_iSup_rng (i := n) continuous_coinduced_rng
    exact c.comp f.continuous
  · exact (congrArg LinearMap.range (eq p x).symm).trans
      (Grassmann.imageRange i h (p,x)).symm

lemma padCont {n : ℕ} : Continuous (zeroPad (K := ℝ) (N := n)) := by
  apply continuous_pi
  intro k
  by_cases h : k < n
  · simpa [zeroPad,h] using (continuous_apply (A := fun _ : Fin n => ℝ) ⟨k,h⟩)
  · simp [zeroPad,h,continuous_const]

lemma padCut {n : ℕ} (v : ℕ → ℝ) (hv : ∀ k, n ≤ k → v k = 0) :
    zeroPad (cut n v) = v := by
  funext k
  by_cases h : k < n
  · simp [zeroPad,h,cut]
  · simp [zeroPad,h,hv k (le_of_not_gt h)]

def joinBlocks {n m : ℕ} : (Std ℝ n × Std ℝ m) →ₗ[ℝ] Std ℝ (n+m) where
  toFun p := Fin.append p.1 p.2
  map_add' p q := by
    funext k
    cases k using Fin.addCases <;> simp
  map_smul' c p := by
    funext k
    cases k using Fin.addCases <;> simp

lemma joinLeft {n m : ℕ} (v : Std ℝ n) :
    zeroPad (joinBlocks (v,(0 : Std ℝ m))) = zeroPad v := by
  funext k
  by_cases h : k < n+m
  · have e (l : Fin (n+m)) : joinBlocks (v,(0 : Std ℝ m)) l = zeroPad v l.val := by
      cases l using Fin.addCases with
      | left i => simp [joinBlocks,zeroPad,i.isLt]
      | right i =>
        change Fin.append v (0 : Std ℝ m) (Fin.natAdd n i) = _
        rw [Fin.append_right]
        simp [zeroPad]
    exact (zeroPad_fin _ ⟨k,h⟩).trans (e ⟨k,h⟩)
  · simp [zeroPad,h,show ¬k < n by omega]

variable [CompactSpace X] [T2Space X] [CompactSpace P] [T2Space P]

lemma finiteExtension {S : Set (P × X)} (hs : IsClosed S) {j : Maps W P}
    (hj : ValidOn W S j) (n : ℕ) {m : ℕ}
    (i : ∀ x, W.E x →ₗ[ℝ] Std ℝ m) (r : ∀ x, Std ℝ m →ₗ[ℝ] W.E x)
    (cr : Continuous fun z : X × Std ℝ m => (⟨z.1,r z.1 z.2⟩ : W.Total))
    (hi : ∀ x v, r x (i x v) = v) :
    ∃ T : C(P × X, Matrix (Fin n) (Fin m) ℝ),
      ∀ p x, (p,x) ∈ S → ∀ v, (T (p,x)).mulVec (i x v) = cut n (j p x v) := by
  let L (y : S) := (cut n).comp ((j y.val.1 y.val.2).comp (r y.val.2))
  let M (y : S) := LinearMap.toMatrix' (L y)
  have cm : Continuous M := by
    apply continuous_matrix
    intro a b
    let u : S → P × W.Total := fun y =>
      (y.val.1,⟨y.val.2,r y.val.2 (Pi.single b 1)⟩)
    have cu : Continuous u := continuous_subtype_val.fst.prodMk
      (cr.comp (continuous_subtype_val.snd.prodMk continuous_const))
    exact (continuous_apply a.val).comp
      (hj.1.comp_continuous cu (fun y => y.property))
  have ex (a : Fin n) (b : Fin m) := ContinuousMap.exists_restrict_eq hs
    (⟨fun y => M y a b, (continuous_apply b).comp ((continuous_apply a).comp cm)⟩ : C(S,ℝ))
  choose g hg using ex
  let T (z : P × X) := Matrix.of fun a b => g a b z
  refine ⟨⟨T,continuous_matrix fun a b => (g a b).continuous⟩,fun p x h v => ?_⟩
  have e : T (p,x) = M ⟨(p,x),h⟩ := by
    ext a b
    exact DFunLike.congr_fun (hg a b) ⟨(p,x),h⟩
  change (T (p,x)).mulVec _ = _
  rw [e]
  exact (LinearMap.toMatrix'_mulVec _ _).trans (by simp [L,hi])

theorem extension : VectorSpec.extension := by
  intro X P _ _ _ _ _ _ W S hs j hj
  obtain ⟨n,hn⟩ := hj.2.2
  obtain ⟨m,i,r,ci,cr,hi,_⟩ := Ambient.fixed W none
  obtain ⟨T,hT⟩ := finiteExtension hs hj n i r cr hi
  let R (x : X) := (i x).comp (r x)
  let B := {z : (P × X) × Std ℝ m | R z.1.2 z.2 = z.2 ∧ (T z.1).mulVec z.2 = 0}
  have cb : IsClosed B := (isClosed_eq
    ((ci.comp cr).comp (continuous_fst.snd.prodMk continuous_snd)) continuous_snd).inter
      (isClosed_eq ((T.continuous.comp continuous_fst).matrix_mulVec continuous_snd)
        continuous_const)
  let D := Prod.fst '' ((univ ×ˢ Metric.sphere (0 : Std ℝ m) 1) ∩ B)
  have cd : IsClosed D := (((isCompact_univ.prod (isCompact_sphere _ _)).inter_right cb).image
    continuous_fst).isClosed
  have dis : Disjoint S D := by
    rw [disjoint_left]
    rintro _ h ⟨⟨⟨p,x⟩,w⟩,⟨⟨_,hw⟩,hr,ht⟩,rfl⟩
    change i x (r x w) = w at hr
    have hz : j p x (r x w) = 0 := by
      rw [← padCut _ (hn p x h (r x w)), ← hT p x h, hr]
      change (T (p,x)).mulVec w = 0 at ht
      rw [ht,map_zero]
    have he := hj.2.1 p x h (hz.trans (map_zero _).symm)
    rw [he,map_zero] at hr
    simp [← hr] at hw
  obtain ⟨d,ds,dd,_⟩ := exists_continuous_zero_one_of_isClosed hs cd dis
  let L (p : P) (x : X) := ((T (p,x)).mulVecLin.prod (d (p,x) • LinearMap.id)).comp (i x)
  let k : Maps W P := fun p x => zeroPad.comp (joinBlocks.comp (L p x))
  have inj (p x) : Function.Injective (k p x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have he : joinBlocks (L p x v) = 0 := by
      funext l
      exact (zeroPad_fin _ l).symm.trans (congrFun hv l.val)
    have e : L p x v = (0,0) := by
      apply (Fin.appendEquiv n m (α := ℝ)).injective
      exact he.trans (by ext l; cases l using Fin.addCases <;> simp [Fin.appendEquiv])
    obtain ⟨hl,hr⟩ := Prod.mk.inj e
    change (T (p,x)).mulVec (i x v) = 0 at hl
    change d (p,x) • i x v = 0 at hr
    by_contra h
    have hw : i x v ≠ 0 := fun h' => h (by rw [← hi x v,h',map_zero])
    let c := ‖i x v‖⁻¹
    have hm : (p,x) ∈ D := by
      refine ⟨((p,x),c • i x v),⟨⟨trivial,?_⟩,?_,?_⟩,rfl⟩
      · simp [c,norm_smul,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
      · simp [R,hi]
      · change (T (p,x)).mulVecLin (c • i x v) = 0
        rw [map_smul,show (T (p,x)).mulVecLin (i x v) = 0 from hl,smul_zero]
    rw [show d (p,x) = 1 from dd hm,one_smul] at hr
    exact hw hr
  have ck : Continuous (fun z : P × W.Total => k z.1 z.2.1 z.2.2) := by
    have c := ci.comp (continuous_snd (X := P))
    exact padCont.comp (joinBlocks.continuous_of_finiteDimensional.comp
      (((T.continuous.comp (bc W)).matrix_mulVec c).prodMk
        ((d.continuous.comp (bc W)).smul c)))
  let a : Family W P := ⟨k,ck.continuousOn,fun p x _ => inj p x,n+m,
    fun p x _ v l h => by simp [k,zeroPad,not_lt.mpr h]⟩
  obtain ⟨f,hf⟩ := classify a
  refine ⟨a,f,hf,fun p x h => LinearMap.ext fun v => ?_⟩
  change zeroPad (joinBlocks ((T (p,x)).mulVec (i x v),d (p,x) • i x v)) = _
  rw [show d (p,x) = 0 from ds h,zero_smul,joinLeft,hT p x h,padCut _ (hn p x h v)]

def reparam {Q : Type} [TopologicalSpace Q] (a : Family W P) (u : Q → P)
    (hu : Continuous u) : Family W Q where
  j q := a.j (u q)
  valid := by
    obtain ⟨n,hn⟩ := a.valid.2.2
    exact ⟨((fc a).comp ((hu.comp continuous_fst).prodMk continuous_snd)).continuousOn,
      fun q x _ => a.valid.2.1 _ x trivial,n,fun q x _ => hn _ x trivial⟩

lemma glue (a b : Family W P) {S T : Set (P × X)} (hs : IsClosed S) (ht : IsClosed T)
    (e : ∀ p x, (p,x) ∈ S → (p,x) ∈ T → a.j p x = b.j p x) :
    ∃ c : Family W P, (∀ p x, (p,x) ∈ S → c.j p x = a.j p x) ∧
      ∀ p x, (p,x) ∈ T → c.j p x = b.j p x := by
  classical
  let j : Maps W P := fun p x => if (p,x) ∈ S then a.j p x else b.j p x
  have l (p x) (h : (p,x) ∈ S) : j p x = a.j p x := ite_eq_left h
  have r (p x) (h : (p,x) ∈ T) : j p x = b.j p x :=
    by by_cases k : (p,x) ∈ S; exact (l _ _ k).trans (e _ _ k h); exact ite_eq_right k
  have v : ValidOn W (S ∪ T) j := by
    obtain ⟨n,hn⟩ := a.valid.2.2
    obtain ⟨m,hm⟩ := b.valid.2.2
    refine ⟨?_,?_,max n m,?_⟩
    · rw [preimage_union]
      apply ContinuousOn.union_of_isClosed _ _ (hs.preimage (bc W)) (ht.preimage (bc W))
      · exact (fc a).continuousOn.congr fun z h => DFunLike.congr_fun (l _ _ h) _
      · exact (fc b).continuousOn.congr fun z h => DFunLike.congr_fun (r _ _ h) _
    · rintro p x (h|h)
      · rw [l _ _ h]; exact a.valid.2.1 p x trivial
      · rw [r _ _ h]; exact b.valid.2.1 p x trivial
    · rintro p x (h|h) w k hk
      · rw [l _ _ h]; exact hn p x trivial w k (le_trans (le_max_left _ _) hk)
      · rw [r _ _ h]; exact hm p x trivial w k (le_trans (le_max_right _ _) hk)
  obtain ⟨c,_,_,hc⟩ := extension W _ (hs.union ht) j v
  exact ⟨c,fun p x h => (hc p x (.inl h)).trans (l p x h),
    fun p x h => (hc p x (.inr h)).trans (r p x h)⟩

theorem realization : VectorSpec.realization := by
  intro X _ _ _ W A ha a b e
  let S := {z : I × X | z.1 = 0} ∪ Prod.snd ⁻¹' A
  have hs : IsClosed S := (isClosed_eq continuous_fst continuous_const).union
    (ha.preimage continuous_snd)
  let T := {z : I × X | z.1 = 1}
  have ht : IsClosed T := isClosed_eq continuous_fst continuous_const
  obtain ⟨c,l,r⟩ := glue (reparam a (fun _ => ()) continuous_const)
    (reparam b (fun _ => ()) continuous_const) hs ht (by
      rintro t x (h|h) k
      · exact ((zero_ne_one : (0:I) ≠ 1) ((show t = 0 from h).symm.trans k)).elim
      · exact e x h)
  obtain ⟨f,h⟩ := classify c
  exact ⟨c,f,h,fun x => l 0 x (.inl rfl),fun x => r 1 x rfl,fun t x h => l t x (.inr h)⟩

open Charts hiding assemble
section Transport
open Schubert
open private assemble from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGridTransport
variable {r n : ℕ}
abbrev Pl (r n : ℕ) := Plane ℝ r ↑n
abbrev St (r n : ℕ) := Stiefel ℝ r ↑n

def inc (w : Pl r n) (v : w.space) := (w,v.val)
def op (c : Option ℝ) (w : Pl r n) (v u : w.space) : w.space :=
  match c with
  | none => v + u
  | some t => t • v

def frameIso {w : Pl r n} (a : St r n) (h : spanMap a = w) :
    Std ℝ r ≃ₗ[ℝ] w.space :=
  (fiberEquiv a).trans (LinearEquiv.ofEq _ _ (congrArg Plane.space h))

lemma coords (U : Set (Pl r n)) (a : C(U,St r n)) (ha : ∀ x, spanMap (a x) = x.val) :
    ∃ c : Grid.Coordinates (D := fun w : Pl r n => ↥w.space) inc op (Std ℝ r), c.U = U := by
  let e (w : U) := frameIso (a w) (ha w)
  have read {Z : Type} [TopologicalSpace Z] (f : Z → U) (hf : Continuous f)
      (v : ∀ z, (f z).val.space) (hv : Continuous fun z => (v z).val) :
      Continuous fun z => (e (f z)).symm (v z) := by
    apply continuous_pi
    intro i
    let b : Std ℝ r := Pi.single i 1
    have ca := (vector_cont (K := ℝ) (N := n) (r := r)).comp
      ((a.continuous.comp hf).prodMk (continuous_const (y := b)))
    have cc : Continuous (cut n) := continuous_pi fun k => continuous_apply k.val
    apply (Grassmann.pairContinuous (cc.comp ca) (cc.comp hv)).congr
    intro z
    let y := (e (f z)).symm (v z)
    have he : (a (f z)).eval y = (v z).val :=
      congrArg Subtype.val ((e (f z)).apply_symm_apply (v z))
    have l := finite_inner (a (f z)) b y
    rw [← show eu (cut n ((a (f z)).eval b)) = clip n ((a (f z)).eval b) from rfl,
        ← show eu (cut n ((a (f z)).eval y)) = clip n ((a (f z)).eval y) from rfl, eu_pair] at l
    change pairing (cut n ((a (f z)).eval b)) (cut n ((a (f z)).eval y)) = _ at l
    rw [he] at l
    exact l.trans (by simp [b,pairing,Pi.single_apply,y])
  have write {Z : Type} [TopologicalSpace Z] (f : Z → U) (hf : Continuous f)
      (v : Z → Std ℝ r) (hv : Continuous v) :
      Continuous fun z => (e (f z) (v z)).val :=
    vector_cont.comp ((a.continuous.comp hf).prodMk hv)
  let H (w : U) : w.val.space ≃ₜ Std ℝ r :=
    ⟨(e w).symm.toEquiv,read (fun _ => w) continuous_const (fun z => z) continuous_subtype_val,
      (write (fun _ => w) continuous_const _ continuous_id).subtype_mk _⟩
  refine ⟨⟨U,fun w h => H ⟨w,h⟩,
    fun c v u => match c with | none => v + u | some t => t • v,?_,?_,?_⟩,rfl⟩
  · intro w h c v u
    cases c with
    | none => exact map_add (e ⟨w,h⟩).symm v u
    | some t => exact map_smul (e ⟨w,h⟩).symm t v
  · intro Z _ f h v hv
    exact read (fun z => ⟨f z,h z⟩) (hv.fst.subtype_mk _) v hv.snd
  · intro Z _ f h v hf hv
    exact hf.prodMk (write (fun z => ⟨f z,h z⟩) (hf.subtype_mk _) v hv)

abbrev Tr {Y : Type} [TopologicalSpace Y] (F : C(Y × I,Pl r n)) :=
  Grid.Transport F (D := fun w : Pl r n => ↥w.space) inc op

lemma transport {Y : Type} [TopologicalSpace Y] (F : C(Y × I,Pl r n)) : Nonempty (Tr F) := by
  let Cvr (S : Set (Pl r n)) := ∃ U : Set (Pl r n), S ⊆ U ∧
    ∃ a : C(U,St r n), ∀ x, spanMap (a x) = x.val
  refine Covering.glue (Cvr := Cvr) ?_ ?_ F
  · by_cases h : 1 ≤ r
    · exact ⟨_,domain,((minors ℝ r h).1 n).2.2.2,fun i S hs =>
        ⟨_,hs,span_section ((principal ℝ r h).1 n) i⟩⟩
    · have h0 : r = 0 := by omega
      have : Subsingleton (Pl r n) := ⟨by
        intro x y
        obtain ⟨a,rfl⟩ := span_surjective x
        obtain ⟨b,rfl⟩ := span_surjective y
        rw [Grassmann.zeroFrameUnique h0 a b]⟩
      choose a ha using (span_surjective (K := ℝ) (r := r) (s := ↑n))
      let U : Unit → Set (Pl r n) := fun _ => univ
      exact ⟨Unit,U,paracompactNumerable U (fun _ => isOpen_univ) (fun _ => ⟨(),trivial⟩),
        fun i S hs => ⟨_,hs,⟨fun z => a z.val,continuous_of_discreteTopology⟩,fun z => ha _⟩⟩
  · intro Z _ K h
    refine assemble.{0,0,0} K h ?_
    rintro S ⟨U,hs,a,ha⟩
    obtain ⟨c,hc⟩ := coords U a ha
    exact ⟨_,_,c,hc.symm ▸ hs⟩

lemma bounded (w : Pl r n) (z : ℕ → ℝ) (hz : z ∈ w.space) (k : ℕ) (hk : n ≤ k) :
    z k = 0 := by
  obtain ⟨a,rfl⟩ := span_surjective w
  obtain ⟨v,rfl⟩ := hz
  obtain ⟨m,hm,h,_⟩ := a.orth
  exact h v k ((WithTop.coe_le_coe.mp hm).trans hk)

variable {Y : Type} [TopologicalSpace Y] {F : C(Y × I,Pl r n)}

def motion (T : Tr F) (y : Y) (s t : I) :
    (F (y,s)).space ≃ₗ[ℝ] (F (y,t)).space where
  toEquiv := (T.move y s t).toEquiv
  map_add' v w := T.respects y s t none v w
  map_smul' c v := T.respects y s t (some c) v v

omit [CompactSpace X] [T2Space X] [CompactSpace P] [T2Space P] in
lemma push (T : Tr F) (y : P × X → Y) (hy : Continuous y)
    (s t : P → I) (hs : Continuous s) (ht : Continuous t)
    (a : Family W P)
    (h : ∀ p x, LinearMap.range (a.j p x) = (F (y (p,x),s p)).space) :
    ∃ b : Family W P, (∀ p x, LinearMap.range (b.j p x) = (F (y (p,x),t p)).space) ∧
      ∀ p x, s p = t p ∨ (∀ u v, F (y (p,x),u) = F (y (p,x),v)) →
        b.j p x = a.j p x := by
  let e (p x) := (LinearEquiv.ofInjective (a.j p x) (a.valid.2.1 p x trivial)).trans
    (LinearEquiv.ofEq _ _ (h p x))
  let d (p x) := (e p x).trans (motion T (y (p,x)) (s p) (t p))
  let b : Maps W P := fun p x => (F (y (p,x),t p)).space.subtype.comp (d p x).toLinearMap
  have cb : Continuous (fun z : P × W.Total => b z.1 z.2.1 z.2.2) := by
    have cy := hy.comp (bc W)
    have cs := hs.comp (continuous_fst (Y := W.Total))
    exact (T.joint (y ∘ base W) (s ∘ Prod.fst) (t ∘ Prod.fst)
      (fun z => e z.1 z.2.1 z.2.2) cy cs (ht.comp continuous_fst)
      ((F.continuous.comp (cy.prodMk cs)).prodMk (fc a))).snd
  refine ⟨⟨b,cb.continuousOn,fun p x _ => Subtype.val_injective.comp (d p x).injective,
    n,fun p x _ v => bounded _ _ (d p x v).property⟩,?_,?_⟩
  · intro p x
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      exact (d p x v).property
    · intro hz
      exact ⟨(d p x).symm ⟨z,hz⟩,congrArg Subtype.val ((d p x).apply_symm_apply _)⟩
  · intro p x hp
    apply LinearMap.ext
    intro v
    change (T.move (y (p,x)) (s p) (t p) (e p x v)).val = _
    rcases hp with hst|hc
    · rw [← hst,T.same]; rfl
    · exact congrArg Prod.snd (T.stationary _ hc _ _ _)
end Transport

lemma planeEq {r : ℕ} {a b : Plane ℝ r ⊤} (h : a.space = b.space) : a = b := by
  cases a
  cases b
  exact (Plane.mk.injEq ..).mpr h

omit [CompactSpace X] [T2Space X] [CompactSpace P] [T2Space P] in
lemma liftFamily {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (F : C(Y × I,G W)) (y : P × X → Y) (hy : Continuous y)
    (s t : P → I) (hs : Continuous s) (ht : Continuous t)
    (a : Family W P)
    (h : ∀ p x, LinearMap.range (a.j p x) = (F (y (p,x),s p)).space) :
    ∃ b : Family W P, (∀ p x, LinearMap.range (b.j p x) = (F (y (p,x),t p)).space) ∧
      ∀ p x, s p = t p ∨ (∀ u v, F (y (p,x),u) = F (y (p,x),v)) →
        b.j p x = a.j p x := by
  obtain ⟨n,g,hg⟩ := Grassmann.reduction.1 ℝ W.rank _ F
  have he (z) : (g z).space = (F z).space := congrArg Plane.space (hg z)
  obtain ⟨T⟩ := transport g
  obtain ⟨b,hb,fix⟩ := push T y hy s t hs ht a (fun p x => (h p x).trans (he _).symm)
  refine ⟨b,fun p x => (hb p x).trans (he _),fun p x hp => fix p x ?_⟩
  apply hp.imp_right
  intro e u v
  have eq := (he (y (p,x),u)).trans ((congrArg Plane.space (e u v)).trans (he _).symm)
  cases h1 : g (y (p,x),u)
  cases h2 : g (y (p,x),v)
  rw [h1,h2] at eq
  exact (Plane.mk.injEq ..).mpr eq

theorem lifting : VectorSpec.lifting := by
  intro X _ _ _ W f a ha
  let F : C(X × I,G W) := ⟨fun z => f (z.2,z.1),f.continuous.comp continuous_swap⟩
  obtain ⟨b,hb,k⟩ := liftFamily F (P := I) Prod.snd continuous_snd
    (fun _ => 0) id continuous_const continuous_id (reparam a (fun _ => ()) continuous_const)
    (fun _ x => ha x)
  exact ⟨b,hb,fun x => k 0 x (.inl rfl),
    fun x h t => k t x (.inr fun u v => (h u).trans (h v).symm)⟩

omit [CompactSpace X] [T2Space X] [CompactSpace P] [T2Space P] in
lemma reflect {B : JointTopology.VBundle ℝ X} (a : Family W P) (d : P → ∀ x, B.E x ≃ₗ[ℝ] W.E x)
    (hd : Continuous fun z : P × B.Total => a.j z.1 z.2.1 (d z.1 z.2.1 z.2.2)) :
    Continuous fun z : P × B.Total => (⟨z.2.1,d z.1 z.2.1 z.2.2⟩ : W.Total) := by
  obtain ⟨n,hn⟩ := a.valid.2.2
  let q : C(P × X,X) := ⟨Prod.snd,continuous_snd⟩
  let V := W.pullback q
  have cc : Continuous (cut n) := continuous_pi fun k => continuous_apply k.val
  let i : GrassSpec.Injection V n := {
    i := fun z => (cut n).comp (a.j z.1 z.2)
    inj := by
      intro z v w h
      apply a.valid.2.1 z.1 z.2 trivial
      exact (padCut _ (hn z.1 z.2 trivial v)).symm.trans
        ((congrArg zeroPad h).trans (padCut _ (hn z.1 z.2 trivial w)))
    cont := cc.comp ((fc a).comp
      ((Operations.base_cont W q).fst.prodMk (Operations.lift_cont W q))) }
  let u : P × B.Total → V.Total := fun z => ⟨base B z,d z.1 z.2.1 z.2.2⟩
  exact (Operations.lift_cont W q).comp (Grassmann.reflects i u (bc B) (cc.comp hd))

omit [CompactSpace X] [T2Space X] in
lemma difference (a b : Family W I) (e : ∀ t x, LinearMap.range (a.j t x) =
    LinearMap.range (b.j t x)) :
    ∃ c : Family W I, (∀ x, c.j 1 x = b.j 1 x) ∧
      (∀ t x, LinearMap.range (c.j t x) = LinearMap.range (a.j 1 x)) ∧
      ∀ t x, a.j t x = b.j t x → c.j t x = a.j 1 x := by
  let d (t x) := ((LinearEquiv.ofInjective (b.j t x) (b.valid.2.1 t x trivial)).trans
    (LinearEquiv.ofEq _ _ (e t x).symm)).trans
      (LinearEquiv.ofInjective (a.j t x) (a.valid.2.1 t x trivial)).symm
  have he (t x v) : a.j t x (d t x v) = b.j t x v := by
    exact congrArg Subtype.val ((LinearEquiv.ofInjective (a.j t x)
      (a.valid.2.1 t x trivial)).apply_symm_apply
        (⟨b.j t x v,by rw [e]; exact ⟨v,rfl⟩⟩))
  have hd := reflect a d (by simp_rw [he]; exact fc b)
  let c : Maps W I := fun t x => (a.j 1 x).comp (d t x).toLinearMap
  obtain ⟨n,hn⟩ := a.valid.2.2
  have hc : ValidOn W univ c :=
    ⟨((fc a).comp ((continuous_const (y := (1:I))).prodMk hd)).continuousOn,
      fun t x _ => (a.valid.2.1 1 x trivial).comp (d t x).injective,
      n,fun t x _ v => hn 1 x trivial (d t x v)⟩
  refine ⟨⟨c,hc⟩,fun x => LinearMap.ext (he 1 x),?_,?_⟩
  · intro t x
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨d t x v,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨(d t x).symm v,congrArg (a.j 1 x) ((d t x).apply_symm_apply _)⟩
  · intro t x h
    apply LinearMap.ext
    intro v
    exact congrArg (a.j 1 x) (a.valid.2.1 t x trivial
      ((he t x v).trans (DFunLike.congr_fun h.symm v)))

lemma square (A : Set X) (ha : IsClosed A) (a b c : Family W I)
    (e : ∀ x, a.j 0 x = b.j 0 x) (k : ∀ t x, x ∈ A → a.j t x = b.j t x)
    (l : ∀ x, c.j 0 x = a.j 1 x) (r : ∀ x, c.j 1 x = b.j 1 x)
    (u : ∀ s x, x ∈ A → c.j s x = a.j 1 x) :
    ∃ d : Family W (I × I), (∀ t x, d.j (0,t) x = a.j t x) ∧
      (∀ t x, d.j (1,t) x = b.j t x) ∧ (∀ s x, d.j (s,0) x = a.j 0 x) ∧
      (∀ s x, d.j (s,1) x = c.j s x) ∧ ∀ s t x, x ∈ A → d.j (s,t) x = a.j t x := by
  let L := {z : (I × I) × X | z.1.1 = 0} ∪
    ({z | z.1.2 = 0} ∪ Prod.snd ⁻¹' A)
  let R := {z : (I × I) × X | z.1.1 = 1}
  let U := {z : (I × I) × X | z.1.2 = 1}
  have hL : IsClosed L := (isClosed_eq continuous_fst.fst continuous_const).union
    ((isClosed_eq continuous_fst.snd continuous_const).union (ha.preimage continuous_snd))
  have hR : IsClosed R := isClosed_eq continuous_fst.fst continuous_const
  have hU : IsClosed U := isClosed_eq continuous_fst.snd continuous_const
  obtain ⟨d,dl,dr⟩ := glue (reparam a Prod.snd continuous_snd)
    (reparam b Prod.snd continuous_snd) hL hR (by
      rintro ⟨s,t⟩ x (h|h|h) hs
      · exact ((zero_ne_one : (0:I) ≠ 1) ((show s = 0 from h).symm.trans hs)).elim
      · change t = 0 at h
        subst t
        exact e x
      · exact k t x h)
  obtain ⟨D,dd,du⟩ := glue d (reparam c Prod.fst continuous_fst) (hL.union hR) hU (by
    rintro ⟨s,t⟩ x h ht
    change t = 1 at ht
    subst t
    rcases h with h|h
    · rw [dl _ _ h]
      change a.j 1 x = c.j s x
      rcases h with h|h|h
      · change s = 0 at h
        subst s
        exact (l x).symm
      · exact ((one_ne_zero : (1:I) ≠ 0) h).elim
      · exact (u s x h).symm
    · rw [dr _ _ h]
      change s = 1 at h
      subst s
      exact (r x).symm)
  have left (s t x) (h : ((s,t),x) ∈ L) : D.j (s,t) x = a.j t x :=
    (dd _ _ (.inl h)).trans (dl _ _ h)
  exact ⟨D,fun t x => left 0 t x (.inl rfl),
    fun t x => (dd (1,t) x (.inr rfl)).trans (dr _ _ rfl),
    fun s x => left s 0 x (.inr (.inl rfl)),fun s x => du _ _ rfl,
    fun s t x h => left s t x (.inr (.inr h))⟩

theorem comparison : VectorSpec.comparison := by
  intro X _ _ _ W A ha a b f g af bg e i k
  constructor
  · rintro ⟨c,l,r,hc,u⟩
    obtain ⟨d,dl,dr,db,dt,da⟩ := square A ha a b c e k l r u
    obtain ⟨H,hH⟩ := classify d
    refine ⟨H,?_,?_,?_,?_,?_⟩
    · intro t x
      apply planeEq
      rw [← hH,dl,af]
    · intro t x
      apply planeEq
      rw [← hH,dr,bg]
    · intro s x
      apply planeEq
      rw [← hH,db,af]
    · intro s x
      apply planeEq
      rw [← hH,dt,hc]
    · intro s t x h
      apply planeEq
      rw [← hH,da s t x h,af]
  · rintro ⟨H,hl,hr,h₀,h₁,hA⟩
    let F : C((I × X) × I,G W) := ⟨fun z => H ((z.2,z.1.1),z.1.2),
      H.continuous.comp ((continuous_snd.prodMk continuous_fst.fst).prodMk continuous_fst.snd)⟩
    obtain ⟨d,hd,fix⟩ := liftFamily F id continuous_id (fun _ => 0) (fun _ => 1)
      continuous_const continuous_const a (fun t x =>
        (af t x).trans (congrArg Plane.space (hl t x).symm))
    have d₀ (x) : d.j 0 x = a.j 0 x :=
      fix 0 x (.inr fun u v => (h₀ u x).trans (h₀ v x).symm)
    have d₁ (x) : d.j 1 x = a.j 1 x :=
      fix 1 x (.inr fun u v => (h₁ u x).trans (h₁ v x).symm)
    have da (t x) (h : x ∈ A) : d.j t x = b.j t x :=
      (fix t x (.inr fun u v => (hA u t x h).trans (hA v t x h).symm)).trans (k t x h)
    obtain ⟨c,r,hc,h⟩ := difference d b (fun t x =>
      (hd t x).trans ((congrArg Plane.space (hr t x)).trans (bg t x).symm))
    exact ⟨c,fun x => (h 0 x ((d₀ x).trans (e x))).trans (d₁ x),r,
      fun s x => (hc s x).trans ((congrArg LinearMap.range (d₁ x)).trans (af 1 x)),
      fun s x hx => (h s x (da s x hx)).trans (d₁ x)⟩


theorem identification : VectorSpec.identification := by
  intro X P _ _ V W a b h
  let e (p x) := ((LinearEquiv.ofInjective (a.j p x) (a.valid.2.1 p x trivial)).trans
    (LinearEquiv.ofEq _ _ (h p x))).trans
      (LinearEquiv.ofInjective (b.j p x) (b.valid.2.1 p x trivial)).symm
  have he (p x v) : b.j p x (e p x v) = a.j p x v := by
    exact congrArg Subtype.val ((LinearEquiv.ofInjective (b.j p x)
      (b.valid.2.1 p x trivial)).apply_symm_apply
        (⟨a.j p x v,by rw [← h]; exact ⟨v,rfl⟩⟩))
  have hi (p x v) : a.j p x ((e p x).symm v) = b.j p x v := by
    rw [← he,LinearEquiv.apply_symm_apply]
  have c := reflect (B := V) b e (by simp_rw [he]; exact fc a)
  have d := reflect (B := W) a (fun p x => (e p x).symm) (by simp_rw [hi]; exact fc b)
  exact ⟨fun p => ⟨e p,c.comp (continuous_const.prodMk continuous_id),
    d.comp (continuous_const.prodMk continuous_id)⟩,he,c,d⟩

theorem compose : VectorSpec.compose := by
  intro X P _ _ V W b d hd
  let j : Maps V P := fun p x => (b.j p x).comp ((d p).equiv x).toLinearMap
  obtain ⟨n,hn⟩ := b.valid.2.2
  have hj : ValidOn V univ j :=
    ⟨((fc b).comp (continuous_fst.prodMk hd)).continuousOn,
      fun p x _ => (b.valid.2.1 p x trivial).comp ((d p).equiv x).injective,
      n,fun p x _ v => hn p x trivial ((d p).equiv x v)⟩
  refine ⟨⟨j,hj⟩,fun _ _ _ => rfl,fun p x => ?_⟩
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨(d p).equiv x v,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨((d p).equiv x).symm v,congrArg (b.j p x) (((d p).equiv x).apply_symm_apply _)⟩

theorem stabilize : VectorSpec.stabilize := by
  intro X P _ _ W a
  let L := JointTopology.VBundle.scalar ℝ X
  let V := L.sum W
  let j : Maps V P := fun p x => {
    toFun := fun v n => Nat.casesOn n v.1 (a.j p x v.2)
    map_add' := by
      intro v w
      funext n
      cases n with
      | zero => rfl
      | succ k => exact congrFun (map_add (a.j p x) v.2 w.2) k
    map_smul' := by
      intro c v
      funext n
      cases n with
      | zero => rfl
      | succ k => exact congrFun (map_smul (a.j p x) c v.2) k }
  have cj : Continuous (fun z : P × V.Total => j z.1 z.2.1 z.2.2) := by
    have h := (FiberBundle.Prod.isInducing_diag L.F L.E W.F W.E).continuous
    apply continuous_pi
    intro n
    cases n with
    | zero =>
      exact ((Bundle.Trivial.homeomorphProd X ℝ).continuous.comp
        (h.fst.comp continuous_snd)).snd
    | succ k =>
      exact (continuous_apply k).comp ((fc a).comp
        (continuous_fst.prodMk (h.snd.comp continuous_snd)))
  obtain ⟨n,hn⟩ := a.valid.2.2
  have v : ValidOn V univ j := by
    refine ⟨cj.continuousOn,?_,n+1,?_⟩
    · intro p x _ v w h
      exact Prod.ext (congrFun h 0) (a.valid.2.1 p x trivial (funext fun k => congrFun h (k+1)))
    · intro p x _ v k hk
      cases k with
      | zero => omega
      | succ k => exact hn p x trivial v.2 k (by omega)
  refine ⟨⟨j,v⟩,fun _ _ _ => ⟨rfl,fun _ => rfl⟩,fun p x z => ?_⟩
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w.2,rfl⟩
  · rintro ⟨w,hw⟩
    refine ⟨(z 0,w),?_⟩
    funext k
    cases k with
    | zero => rfl
    | succ k => exact congrFun hw k

end IndexGeometry.TOP08.VectorPaths
