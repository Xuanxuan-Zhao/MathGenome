import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LiftWhitneyJoin
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftSphereModels

noncomputable section
open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial unitInterval
namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Whitney

namespace WhitneyJoin
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000

variable {X : Base} {U : RealTower} {m n : ℕ} {v : X ⟶ Stage U m} {q : X ⟶ Stage U n}

lemma vectorPath {a b : X ⟶ BO U}
    (h : (Quot.mk VectorRel a : Vectors U X) = Quot.mk _ b) : VectorRel a b := by
  have : KanComplex (BO U) :=
    kanLimit (reindex ⋙ vectorStages U)
      (fun i => JointFoundations.FND08.singularKan (PlaneSpace i.down))
  exact Cylinder.single (Quot.eqvGen_exact h)

lemma sum_congr {a b c a' b' c' : X ⟶ BO U}
    (h : SumClass a b c)
    (ha : Quot.mk VectorRel a = Quot.mk VectorRel a')
    (hb : Quot.mk VectorRel b = Quot.mk VectorRel b')
    (hc : Quot.mk VectorRel c = Quot.mk VectorRel c') : SumClass a' b' c' := by
  obtain ⟨i,j,f,g,k,hf,hg,hk,w⟩ := h
  exact ⟨i,j,f,g,k,vectorPath (ha.symm.trans (Quot.sound hf)),
    vectorPath (hb.symm.trans (Quot.sound hg)),vectorPath (hc.symm.trans (Quot.sound hk)),w⟩

lemma hasVector_iff (x : Classes U v) (b : X ⟶ BO U) :
    HasVector x b ↔ vector x = Quot.mk VectorRel b := by
  constructor
  · rintro ⟨r,rfl,h⟩
    exact h
  · induction x using Quot.ind with
    | _ r => exact fun h => ⟨r,rfl,h⟩

lemma isIdentity_iff [X.Finite] (x : Classes U v) : IsIdentity x ↔ x = identity U v := by
  constructor
  · rintro ⟨N,w,hw,rfl⟩
    exact (identitySpecProof U v).choose_spec w hw
  · rintro rfl
    exact identity_isIdentity _ _

/-- Descend a construction on comparisons and transport its source formula
to any choices of representatives of the two stable vector classes. -/
lemma descend (η : X ⟶ BO U) (F : Rep U v → Rep U q)
    (h : ∀ r s, Step r s → Quot.mk Step (F r) = Quot.mk Step (F s))
    (hs : ∀ r, SumClass r.vector η (F r).vector) :
    ∃ f : Classes U v → Classes U q, (∀ r, f (Quot.mk _ r) = Quot.mk _ (F r)) ∧
      ∀ x b c, HasVector x b → HasVector (f x) c → SumClass b η c := by
  refine ⟨Quot.lift (fun r => Quot.mk _ (F r)) h,fun _ => rfl,?_⟩
  intro x
  induction x using Quot.ind with
  | _ r =>
    intro b c hb hc
    exact sum_congr (hs r) ((hasVector_iff _ _).mp hb) rfl ((hasVector_iff _ _).mp hc)

lemma assemble [X.Finite] (η a : X ⟶ BO U)
    (F : Rep U v → Rep U q) (G : Rep U q → Rep U v)
    (hf : ∀ r s, Step r s → Quot.mk Step (F r) = Quot.mk Step (F s))
    (hg : ∀ r s, Step r s → Quot.mk Step (G r) = Quot.mk Step (G s))
    (sf : ∀ r, SumClass r.vector η (F r).vector)
    (sg : ∀ r, SumClass r.vector a (G r).vector)
    (gf : ∀ r, Quot.mk Step (G (F r)) = Quot.mk Step r)
    (fg : ∀ r, Quot.mk Step (F (G r)) = Quot.mk Step r)
    (pt : ∀ r, IsIdentity (Quot.mk Step r) → IsIdentity (Quot.mk Step (F r))) :
    ∃ e : Classes U v ≃ Classes U q,
      (∀ x, IsIdentity x ↔ IsIdentity (e x)) ∧
      ∀ x b c, HasVector x b → HasVector (e x) c → SumClass b η c ∧ SumClass c a b := by
  obtain ⟨f,ef,hf'⟩ := descend η F hf sf
  obtain ⟨g,eg,hg'⟩ := descend a G hg sg
  have l : Function.LeftInverse g f := by
    intro x
    induction x using Quot.ind with
    | _ r => rw [ef,eg,gf]
  have k : Function.RightInverse g f := by
    intro x
    induction x using Quot.ind with
    | _ r => rw [eg,ef,fg]
  refine ⟨⟨f,g,l,k⟩,?_,?_⟩
  · have h : ∀ x, IsIdentity x → IsIdentity (f x) := by
      intro x
      induction x using Quot.ind with
      | _ r => rw [ef]; exact pt r
    intro x
    refine ⟨h x,fun hx => (isIdentity_iff _).mpr (l.injective ?_)⟩
    exact ((isIdentity_iff (f x)).mp hx).trans
      ((isIdentity_iff _).mp (h _ (identity_isIdentity U v))).symm
  · intro x b c hb hc
    exact ⟨hf' x b c hb hc,hg' (f x) c b hc (by rw [l x]; exact hb)⟩

open Join
section Radial
variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : B → Submodule ℝ E} {T : B → Submodule ℝ F} {W : B → Submodule ℝ G}

def pull (p : C(A,B)) (a : Radial S T) : Radial (S ∘ p) (T ∘ p) where
  act x := a.act (p x)
  mem _ _ h := a.mem _ _ h
  length _ _ h := a.length _ _ h
  scale _ _ h := a.scale _ _ h
  cont := a.cont.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun _ h => h)

lemma pullDeforms (p : C(A,B)) {a b : Radial S T} (h : a.Deforms b) :
    (pull p a).Deforms (pull p b) := by
  obtain ⟨H,l,r⟩ := h
  exact ⟨pull (A := I × A) ⟨fun x => (x.1,p x.2),by fun_prop⟩ H,
    fun x => l (p x),fun x => r (p x)⟩

lemma pullInverse (p : C(A,B)) {a : Radial S T} {b : Radial T S} (h : a.Inverse b) :
    (pull p a).Inverse (pull p b) :=
  ⟨pullDeforms p h.1,pullDeforms p h.2⟩

lemma chain {a b c : Radial S T} (h : a.Deforms b) (k : b.Deforms c) :
    a.Deforms c := by
  obtain ⟨H,e⟩ := h.onUnit
  obtain ⟨K,d⟩ := k.onUnit
  apply (deforms_iff a c).mpr
  refine ⟨H.trans K,fun p => ?_⟩
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact e _
  · exact d _

lemma whiskerLeft (f : Radial T W) {a b : Radial S T} (h : a.Deforms b) :
    (f.comp a).Deforms (f.comp b) := by
  obtain ⟨H,l,r⟩ := h
  exact ⟨f.fixed.comp H,fun x u hu => congrArg (f.act x) (l x u hu),
    fun x u hu => congrArg (f.act x) (r x u hu)⟩

lemma whiskerRight {a b : Radial T W} (h : a.Deforms b) (f : Radial S T) :
    (a.comp f).Deforms (b.comp f) := by
  obtain ⟨H,l,r⟩ := h
  exact ⟨H.comp f.fixed,fun x u hu => l x _ (f.mem x u hu),
    fun x u hu => r x _ (f.mem x u hu)⟩

lemma compInverse {a : Radial S T} {b : Radial T S} {c : Radial T W} {d : Radial W T}
    (h : a.Inverse b) (k : c.Inverse d) : (c.comp a).Inverse (b.comp d) :=
  ⟨chain (whiskerLeft b (whiskerRight k.1 a)) h.1,
    chain (whiskerLeft c (whiskerRight h.2 d)) k.2⟩

/-- Contract the parameter towards zero before applying the original
inverse homotopies. This supplies a single inverse over the prism. -/
lemma prismInverse (H : Radial (param S) (param T)) {a : Radial S T} {b : Radial T S}
    (h : a.Inverse b) (l : ∀ x u, u ∈ S x → H.act (0,x) u = a.act x u) :
    H.Inverse b.fixed := by
  let p : C(I × (I × B), I × B) :=
    ⟨fun x => (unitInterval.symm x.1 * x.2.1,x.2.2),by fun_prop⟩
  have d : H.Deforms a.fixed := by
    refine ⟨pull p H,?_,?_⟩
    · rintro ⟨t,x⟩ u _
      change H.act (unitInterval.symm 0 * t,x) u = H.act (t,x) u
      simp
    · rintro ⟨t,x⟩ u hu
      change H.act (unitInterval.symm 1 * t,x) u = a.act x u
      simpa using l x u hu
  have k : a.fixed.Inverse b.fixed := pullInverse (A := I × B) ⟨Prod.snd,continuous_snd⟩ h
  exact ⟨chain (whiskerLeft b.fixed d) k.1,chain (whiskerRight d b.fixed) k.2⟩
end Radial

open JointTopology.Bundles JointTopology.Bundles.Grass Charts Schubert Suspension

lemma space_pre {Y : Base} (i : Y ⟶ X) (x : |Y|) :
    spaceAt (U := U) (i ≫ v) x = spaceAt (U := U) v (SSet.toTop.map i x) := by
  unfold spaceAt
  rw [pre]; rfl

lemma clip_mem {N : ℕ} (w : C(↥|X|,Pl (m+3) N)) (x : |X|) (z : Whitney.Seq)
    (hz : z ∈ (w x).space) : clip N z ∈ normalField w x := by
  change pad N (clip N z) ∈ (w x).space
  rw [pad_clip (finite_supported (w x) hz)]
  exact hz

def Pair.repad (a : Pair U q) {N M : ℕ}
    (w : C(↥|X|,Pl (n+3) N)) (u : C(↥|X|,Pl (n+3) M))
    (hw : ∀ x, (w x).space = spaceAt (U := U) a.source x)
    (hu : ∀ x, (u x).space = spaceAt (U := U) q x) : Pair U q where
  source := a.source
  N := N
  M := M
  left := w
  right := u
  src := hw
  dst := hu
  map := (padding (fun x => (a.dst x).trans (hu x).symm)).comp
    (a.map.comp (padding (fun x => (hw x).trans (a.src x).symm)))
  equiv := by
    obtain ⟨b,hb⟩ := a.equiv
    exact ⟨_,compInverse (compInverse (paddingIso _).isInverse hb) (paddingIso _).isInverse⟩

lemma Pair.repad_same (a : Pair U q) {N M : ℕ}
    (w : C(↥|X|,Pl (n+3) N)) (u : C(↥|X|,Pl (n+3) M))
    (hw : ∀ x, (w x).space = spaceAt (U := U) a.source x)
    (hu : ∀ x, (u x).space = spaceAt (U := U) q x) :
    Same (Pair.repad a w u hw hu) a := by
  refine ⟨rfl,?_⟩
  intro x z hz
  change z ∈ spaceAt (U := U) a.source x at hz
  change pad M (clip M (pad a.M (a.map.act x (clip a.N (pad N (clip N z)))))) = _
  rw [pad_clip (finite_supported (w x) (by rw [hw]; exact hz))]
  exact Whitney.repad (fun y => (a.dst y).trans (hu y).symm) x _
    (a.map.mem x _ (clip_mem a.left x z (by rw [a.src]; exact hz)))

def prismCoords (X : Base) : C(↥|X ⊗ Δ[1]|, I × ↥|X|) :=
  ⟨fun y => ((prism X y).2,SSet.toTop.map (fst X Δ[1]) y),
    (prism X).continuous.snd.prodMk (SSet.toTop.map _).hom.continuous⟩

lemma coords_lo (x : |X|) : prismCoords X (SSet.toTop.map ι₀ x) = (0,x) := by
  change ((prism X (SSet.toTop.map ι₀ x)).2,SSet.toTop.map (fst X Δ[1]) (SSet.toTop.map ι₀ x)) = _
  rw [prism_lo,← TopCat.comp_app,← Functor.map_comp,ι₀_fst,CategoryTheory.Functor.map_id]; rfl

lemma coords_hi (x : |X|) : prismCoords X (SSet.toTop.map ι₁ x) = (1,x) := by
  change ((prism X (SSet.toTop.map ι₁ x)).2,SSet.toTop.map (fst X Δ[1]) (SSet.toTop.map ι₁ x)) = _
  rw [prism_hi,← TopCat.comp_app,← Functor.map_comp,ι₁_fst,CategoryTheory.Functor.map_id]; rfl

lemma deformation_step (h : m ≤ n) (a b : Pair U (later U v h))
    (e : a.source = b.source)
    (f : FamilyMap a.left a.right) (d : a.map.Deforms f)
    (hf : ∀ x z, z ∈ spaceAt (U := U) b.source x →
      pad a.M (f.act x (clip a.N z)) = b.act x z) :
    Step (v := v) (U := U) ⟨n,h,a⟩ ⟨n,h,b⟩ := by
  obtain ⟨H,l,r⟩ := d
  obtain ⟨g,k⟩ := a.equiv
  let p := (SSet.toTop.map (fst X Δ[1])).hom
  let c : Pair U (fst X Δ[1] ≫ later U v h) := {
    source := fst X Δ[1] ≫ a.source
    N := a.N
    M := a.M
    left := a.left.comp p
    right := a.right.comp p
    src := fun x => (a.src (p x)).trans (space_pre _ _).symm
    dst := fun x => (a.dst (p x)).trans (space_pre _ _).symm
    map := pull (prismCoords X) H
    equiv := ⟨_,pullInverse (prismCoords X) (prismInverse H k l)⟩ }
  refine Or.inl ⟨n,h,a,b,rfl,rfl,Or.inr ⟨c,⟨?_,?_⟩,⟨?_,?_⟩⟩⟩
  · change ι₀ ≫ fst _ _ ≫ a.source = _
    simp
  · intro x z hz
    change pad a.M (H.act (prismCoords X (SSet.toTop.map ι₀ x)) (clip a.N z)) = _
    rw [coords_lo,l x _ (clip_mem a.left x z (by rw [a.src]; exact hz))]
    rfl
  · change ι₁ ≫ fst _ _ ≫ a.source = _
    simp [e]
  · intro x z hz
    change pad a.M (H.act (prismCoords X (SSet.toTop.map ι₁ x)) (clip a.N z)) = _
    rw [coords_hi,r x _ (clip_mem a.left x z (by rw [a.src,e]; exact hz))]
    exact hf x z hz

section Realization
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ}

lemma mapProjection {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {B : Type*} [TopologicalSpace B] (S : B → Submodule ℝ E)
    (hs : ContinuousProjection S) (e : E ≃ₗᵢ[ℝ] F) :
    ContinuousProjection (fun x => (S x).map e.toLinearEquiv.toLinearMap) := by
  unfold ContinuousProjection at *
  have h := e.continuous.comp (hs.comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd) :
      Continuous (fun p : B × F => (p.1,e.symm p.2))))
  exact h.congr fun p => (Submodule.starProjection_map_apply e (S p.1) p.2).symm

lemma atFixed {B : Type*} [TopologicalSpace B] (T : B → Submodule ℝ E)
    (h : ContinuousProjection T) (u : E) : Continuous (fun x => (T x).starProjection u) := by
  unfold ContinuousProjection at h
  exact Continuous.comp (f := fun x : B => (x,u)) (g := fun p : B × E => (T p.1).starProjection p.2) h (continuous_id.prodMk continuous_const)

lemma finitePlanes (T : ↥|X| → Submodule ℝ (Euc ℝ N)) (h : ContinuousProjection T)
    (rank : ∀ x, Module.finrank ℝ (T x) = m+3) :
    ∃ w : C(↥|X|,Pl (m+3) N), ∀ x, normalField w x = T x := by
  have plane (x) : ∃ w : Pl (m+3) N, sub w = T x := by
    have hl : (T x).map (pad N) ≤ flag ℝ N := by
      rintro _ ⟨u,_,rfl⟩
      exact pad_mem u
    have hd := (Submodule.equivMapOfInjective _ (pad_inj ℝ N) (T x)).finrank_eq
    obtain ⟨a,ha⟩ := represent hl (hd.symm.trans (rank x))
    refine ⟨spanMap a,Submodule.map_injective_of_injective (pad_inj ℝ N) ?_⟩
    exact (section_map (finite_supported (spanMap a))).trans ha
  choose w hw using plane
  refine ⟨⟨w,?_⟩,hw⟩
  apply (axes_embedding ℝ (m+3) N).continuous_iff.mpr
  refine continuous_pi fun i => ?_
  change Continuous (fun x => (sub (w x)).starProjection (EuclideanSpace.single i 1))
  simp_rw [hw]
  exact atFixed T h (EuclideanSpace.single i 1)

/-- Classify a finite-dimensional field on the realization itself. In
particular this works with the universe of the realization of a prism. -/
lemma realizeField (S : ↥|X| → Submodule ℝ E) (hs : ContinuousProjection S)
    (hr : ∀ x, Module.finrank ℝ (S x) = m+3) (e : E ≃ₗᵢ[ℝ] Euc ℝ N) :
    ∃ w : C(↥|X|,Pl (m+3) N), ∀ x,
      normalField w x = (S x).map e.toLinearEquiv.toLinearMap := by
  let T := fun x => (S x).map e.toLinearEquiv.toLinearMap
  have rank (x) : Module.finrank ℝ (T x) = m+3 :=
    (Submodule.equivMapOfInjective e.toLinearEquiv.toLinearMap e.injective (S x)).finrank_eq.symm.trans (hr x)
  exact finitePlanes T (mapProjection S hs e) rank

lemma stageOfField (U : RealTower) (w : C(↥|X|,Pl (m+3) N)) :
    ∃ v : X ⟶ Stage U m, ∀ x, (w x).space = spaceAt (U := U) v x := by
  let g : |X| ⟶ PlaneSpace m := TopCat.ofHom
    ⟨fun x => ULift.up (extendPlane le_top (w x)),continuous_uliftUp.comp
      ((embedding_plane ℝ _ _).continuous.comp w.continuous)⟩
  let v := sSetTopAdj.homEquiv _ _ g
  have hv : adj v = g := (sSetTopAdj.homEquiv _ _).symm_apply_apply _
  refine ⟨v,fun x => ?_⟩
  unfold spaceAt
  rw [hv]; rfl

def fieldMap {S : ↥|X| → Submodule ℝ E} {w : C(↥|X|,Pl (m+3) N)}
    (e : E ≃ₗᵢ[ℝ] Euc ℝ N) (hw : ∀ x, normalField w x = (S x).map e.toLinearEquiv.toLinearMap) :
    Radial S (normalField w) where
  act _ u := e u
  mem x u h := by rw [hw]; exact ⟨u,h,rfl⟩
  length _ u _ := e.norm_map u
  scale _ _ _ _ _ := map_smul _ _ _
  cont := (e.continuous.comp continuous_snd).continuousOn

def fieldIso {S : ↥|X| → Submodule ℝ E} {w : C(↥|X|,Pl (m+3) N)}
    (e : E ≃ₗᵢ[ℝ] Euc ℝ N) (hw : ∀ x, normalField w x = (S x).map e.toLinearEquiv.toLinearMap) :
    LinearIdentification (fieldMap e hw) where
  linear _ _ _ _ := by simp [fieldMap]
  back _ u := e.symm u
  continuous := e.symm.continuous.comp continuous_snd
  into x u h := by
    rw [hw] at h
    obtain ⟨v,hv,rfl⟩ := h
    exact (e.symm_apply_apply v).symm ▸ hv
  left _ u _ := e.symm_apply_apply u
  right _ u _ := e.apply_symm_apply u

lemma representField (U : RealTower) (S : ↥|X| → Submodule ℝ E) (hs : ContinuousProjection S)
    (hr : ∀ x, Module.finrank ℝ (S x) = m+3) :
    ∃ (N : ℕ) (w : C(↥|X|,Pl (m+3) N)) (v : X ⟶ Stage U m)
      (f : Radial S (normalField w)), Nonempty (LinearIdentification f) ∧
        ∀ x, (w x).space = spaceAt (U := U) v x := by
  let e := (stdOrthonormalBasis ℝ E).repr
  obtain ⟨w,hw⟩ := realizeField S hs hr e
  obtain ⟨v,hv⟩ := stageOfField U w
  exact ⟨_,w,v,fieldMap e hw,⟨fieldIso e hw⟩,hv⟩
end Realization

section Sum
open WithLp
variable {B : Type*} [TopologicalSpace B]
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {S : B → Submodule ℝ E} {T : B → Submodule ℝ F}

lemma sumProjection (h : ContinuousProjection S) (k : ContinuousProjection T) :
    ContinuousProjection (sum S T) := by
  have proj (x : B) (u : SumSpace E F) :
      (sum S T x).starProjection u =
        toLp 2 ((S x).starProjection u.fst,(T x).starProjection u.snd) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      ⟨(S x).starProjection_apply_mem _,(T x).starProjection_apply_mem _⟩ ?_
    intro w hw
    change inner ℝ (u.fst - (S x).starProjection u.fst) w.fst +
      inner ℝ (u.snd - (T x).starProjection u.snd) w.snd = 0
    rw [
      Submodule.starProjection_inner_eq_zero u.fst w.fst hw.1,
      Submodule.starProjection_inner_eq_zero u.snd w.snd hw.2,add_zero]
  unfold ContinuousProjection at *
  have c := (prod_continuous_toLp 2 E F).comp
    ((h.comp (show Continuous (fun p : B × SumSpace E F => (p.1,p.2.fst)) by fun_prop)).prodMk
      (k.comp (show Continuous (fun p : B × SumSpace E F => (p.1,p.2.snd)) by fun_prop)))

  exact c.congr fun p => (proj p.1 p.2).symm

omit [TopologicalSpace B] in
lemma sumRank (S : B → Submodule ℝ E) (T : B → Submodule ℝ F) (x : B) :
    Module.finrank ℝ (sum S T x) = Module.finrank ℝ (S x) + Module.finrank ℝ (T x) := by
  let e : sum S T x ≃ₗ[ℝ] ((S x) × (T x)) := {
    toFun := fun u => (⟨u.val.fst,u.property.1⟩,⟨u.val.snd,u.property.2⟩)
    invFun := fun u => ⟨toLp 2 (u.1.val,u.2.val),u.1.property,u.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq,Module.finrank_prod]
end Sum

lemma fieldRank {N : ℕ} (w : C(↥|X|,Pl (m+3) N)) (x : |X|) :
    Module.finrank ℝ (normalField w x) = m+3 :=
  (section_rank (finite_supported (w x))).trans (plane_rank (w x))

lemma later_self (U : RealTower) (v : X ⟶ Stage U m) : later U v le_rfl = v := by
  unfold later
  rw [show homOfLE (le_refl m) = 𝟙 m from Subsingleton.elim _ _,CategoryTheory.Functor.map_id,Category.comp_id]

lemma later_succ (U : RealTower) (v : X ⟶ Stage U m) (h : m ≤ n) :
    later U v (Nat.le_succ_of_le h) = later U v h ≫ nextMap (vectorStages U) n := by
  unfold later nextMap
  rw [Category.assoc,← Functor.map_comp]
  congr 2

lemma next_mem (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    (v : X ⟶ Stage U m) (x : |X|) (z : Whitney.Seq) :
    z ∈ spaceAt (U := U) (v ≫ nextMap (vectorStages U) m) x ↔
      (fun j => z (j+1)) ∈ spaceAt (U := U) v x := by
  unfold spaceAt nextMap vectorStages
  rw [Functor.ofSequence_map_homOfLE_succ,post]
  exact hu.1 (m+3) _ z

lemma later_mem (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    (v : X ⟶ Stage U m) (k : ℕ) (x : |X|) (z : Whitney.Seq) :
    z ∈ spaceAt (U := U) (later U v (Nat.le_add_right m k)) x ↔
      (fun j => z (j+k)) ∈ spaceAt (U := U) v x := by
  induction k generalizing z with
  | zero => rw [later_self]; rfl
  | succ k ih =>
    rw [later_succ U v (Nat.le_add_right m k),next_mem hu,ih]
    simp only [Nat.add_assoc]

lemma later_stage (U : RealTower) (v : X ⟶ Stage U m) (h : m ≤ n) :
    later U v h ≫ stageMap U n = v ≫ stageMap U m := by
  unfold later stageMap
  rw [Category.assoc]
  exact congrArg (v ≫ ·) (colimit.w (reindex ⋙ vectorStages U)
    (homOfLE (show (ULift.up m : ULift.{1} ℕ) ≤ ULift.up n from h)))

/-- Make the constant target available at the very rank at which the
chosen normal field and its complement fill the ambient space. -/
structure Setup (U : RealTower) (a : X ⟶ BO U) (p : Δ[0] ⟶ BO U) where
  i : ℕ
  j : ℕ
  evenLeft : Even (i+3)
  evenRight : Even (j+3)
  ref : X ⟶ Stage U i
  comp : X ⟶ Stage U j
  point : Δ[0] ⟶ Stage U (i+j+3)
  exactRef : ref ≫ stageMap U i = a
  exactPoint : point ≫ stageMap U _ = p
  field : C(↥|X|,Pl (i+3) (i+j+3+3))
  src : ∀ x, (field x).space = spaceAt (U := U) ref x
  dst : ∀ x, spaceAt (U := U) comp x = (normalField field x)ᗮ.map (pad _)
  trivial : SumClass a (comp ≫ stageMap U j) (stdSimplex.isTerminalObj₀.from X ≫ p)

lemma setup [X.Finite] (a : X ⟶ BO U) (p : Δ[0] ⟶ BO U) : Nonempty (Setup U a p) := by
  obtain ⟨l,hl⟩ := factorAt p
  obtain ⟨i,j,v,b,_,w,hi,_,ei,ej,hv,hw,hb,_,_,hs⟩ := evenComplement a p l
  obtain ⟨q,hq⟩ := hl (i+j+3) (by omega)
  exact ⟨⟨i,j,ei,ej,v,b,q,hv,hq,w,hw,hb,hs⟩⟩

section Line
open WithLp
open Support.UnitSphereGeometry (tail)
local notation "cons" => Support.UnitSphereGeometry.join

def unconsMap (M N : ℕ) : Euc ℝ M →ₗ[ℝ] SumSpace ℝ (Euc ℝ N) where
  toFun u := toLp 2 (pad M u 0,clip N (tail (pad M u)))
  map_add' u v := by
    rw [map_add,show tail (pad M u + pad M v) = tail (pad M u) + tail (pad M v) from rfl,map_add]
    rfl
  map_smul' c u := by
    rw [map_smul,show tail (c • pad M u) = c • tail (pad M u) from rfl,map_smul]
    rfl

def consMap (M N : ℕ) : SumSpace ℝ (Euc ℝ N) →ₗ[ℝ] Euc ℝ M where
  toFun u := clip M (cons u.fst (pad N u.snd))
  map_add' u v := by
    rw [← map_add]
    apply congrArg
    funext i
    cases i with
    | zero => rfl
    | succ j => exact congrFun (map_add (pad N) u.snd v.snd) j
  map_smul' c u := by
    simp only [RingHom.id_apply]
    rw [← map_smul]
    apply congrArg
    funext i
    cases i with
    | zero => rfl
    | succ j => exact congrFun (map_smul (pad N) c u.snd) j

variable {M N k : ℕ} {w : C(↥|X|,Pl (m+3) N)} {d : C(↥|X|,Pl (k+3) M)}
    (hd : ∀ x z, z ∈ (d x).space ↔ tail z ∈ (w x).space)

include hd in
lemma tail_pad (x : |X|) (u : Euc ℝ M) (hu : u ∈ normalField d x) :
    pad N (clip N (tail (pad M u))) = tail (pad M u) :=
  pad_clip (finite_supported (w x) ((hd x _).mp hu))

def lineMap (hd : ∀ x z, z ∈ (d x).space ↔ tail z ∈ (w x).space) :
    Radial (normalField d) (sum (full ↥|X| ℝ) (normalField w)) where
  act _ := unconsMap M N
  mem x u hu := ⟨trivial,clip_mem w x _ ((hd x _).mp hu)⟩
  length x u hu := by
    have hz : tail (pad M u) ∈ (extendPlane le_top (w x)).space := (hd x _).mp hu
    have e := Support.UnitSphereGeometry.split (n := m)
      (z := ULift.up (extendPlane le_top (w x))) (v := pad M u) hz
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),prod_norm_sq_eq_of_L2]
    change ‖pad M u 0‖^2 + ‖clip N (tail (pad M u))‖^2 = _
    rw [Real.norm_eq_abs,sq_abs,← pad_square,tail_pad hd x u hu,← e,pad_square]
  scale _ _ _ _ _ := map_smul _ _ _
  cont := ((unconsMap M N).continuous_of_finiteDimensional.comp continuous_snd).continuousOn

include hd in
lemma cons_pad (x : |X|) (u : SumSpace ℝ (Euc ℝ N))
    (hu : u ∈ sum (full ↥|X| ℝ) (normalField w) x) :
    pad M (consMap M N u) = cons u.fst (pad N u.snd) :=
  pad_clip (finite_supported (d x) ((hd x _).mpr hu.2))

def lineIso (hd : ∀ x z, z ∈ (d x).space ↔ tail z ∈ (w x).space) :
    LinearIdentification (lineMap hd) where
  linear _ _ _ _ := by simp only [lineMap,map_add,map_smul]
  back _ := consMap M N
  continuous := (consMap M N).continuous_of_finiteDimensional.comp continuous_snd
  into x u h := by
    change pad M (consMap M N u) ∈ (d x).space
    rw [cons_pad hd x u h,hd]
    exact h.2
  left x u h := by
    change clip M (cons (pad M u 0) (pad N (clip N (tail (pad M u))))) = u
    rw [tail_pad hd x u h,show cons (pad M u 0) (tail (pad M u)) = pad M u by
      funext i; cases i <;> rfl,clip_pad]
  right x u h := by
    change toLp 2 (pad M (consMap M N u) 0,clip N (tail (pad M (consMap M N u)))) = u
    rw [cons_pad hd x u h]
    change toLp 2 (u.fst,clip N (pad N u.snd)) = u
    rw [clip_pad]; rfl
end Line
lemma suspension_exists [X.Finite] (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    (r : Rep U v) : ∃ s, Suspends r s := by
  rcases r with ⟨i,h,a⟩
  let y := a.source ≫ nextMap (vectorStages U) i
  let t := later U v (Nat.le_succ_of_le h)
  obtain ⟨N,hN⟩ := finiteSupport (U := U) y
  obtain ⟨w,hw⟩ := hN N le_rfl
  obtain ⟨M,hM⟩ := finiteSupport (U := U) t
  obtain ⟨u,hU⟩ := hM M le_rfl
  have l (x) (z) : z ∈ (w x).space ↔ Support.UnitSphereGeometry.tail z ∈ (a.left x).space := by
    rw [hw,a.src]
    exact next_mem hu _ _ _
  have k (x) (z) : z ∈ (u x).space ↔ Support.UnitSphereGeometry.tail z ∈ (a.right x).space := by
    rw [hU,a.dst]
    unfold t
    rw [later_succ]
    exact next_mem hu _ _ _
  let f := (Radial.id (full ↥|X| ℝ)).join a.map
  let b : Pair U t := {
    source := y
    N := N
    M := M
    left := w
    right := u
    src := hw
    dst := hU
    map := (lineIso k).inverse.comp (f.comp (lineMap l))
    equiv := by
      obtain ⟨g,hg⟩ := a.equiv
      have e := (lineIso k).isInverse
      have d : (lineIso k).inverse.Inverse (lineMap k) := ⟨e.2,e.1⟩
      exact ⟨_,compInverse (compInverse (lineIso l).isInverse
        ((Radial.idInverse (full ↥|X| ℝ)).join hg)) d⟩ }
  refine ⟨⟨i+1,Nat.le_succ_of_le h,b⟩,rfl,HEq.rfl,?_⟩
  intro x z hz
  have hz' : z ∈ (w x).space := by rw [hw]; exact hz
  have e := cons_pad k x _ (f.mem x _ ((lineMap l).mem x _ (clip_mem w x z hz')))
  change b.act x z 0 = z 0 ∧ ∀ j, b.act x z (j+1) = a.act x (fun i => z (i+1)) j
  have eb : b.act x z = Support.UnitSphereGeometry.join (z 0)
      (a.act x (fun i => z (i+1))) := by
    refine e.trans ?_
    change Support.UnitSphereGeometry.join (pad N (clip N z) 0)
      (a.act x (Support.UnitSphereGeometry.tail (pad N (clip N z)))) = _
    rw [pad_clip (finite_supported (w x) hz')]
    rfl
  rw [eb]
  exact ⟨rfl,fun _ => rfl⟩

section Interlace
open WithLp Stable.UnitSphere
variable {N : ℕ}

def interlace (N : ℕ) : SumSpace (Euc ℝ N) (Euc ℝ N) →ₗ[ℝ] Euc ℝ (2*N) :=
  (clip _).comp (weave.comp (((pad N).prodMap (pad N)).comp
    (WithLp.linearEquiv 2 ℝ _).toLinearMap))

lemma interlace_pad (u : SumSpace (Euc ℝ N) (Euc ℝ N)) :
    pad (2*N) (interlace N u) = weave (pad N u.fst,pad N u.snd) := by
  apply pad_clip
  intro i hi
  change (if i % 2 = 0 then pad N u.fst (i/2) else pad N u.snd (i/2)) = 0
  split <;> exact pad_mem _ _ (by omega)

lemma pad_summable (v : Euc ℝ N) : Summable (fun i => (pad N v i)^2) := by
  apply summable_of_ne_finset_zero (s := Finset.range N)
  intro i hi
  rw [pad_mem v i (Nat.le_of_not_lt (mt Finset.mem_range.mpr hi)),zero_pow (by decide : 2 ≠ 0)]

def interlaceIsometry (N : ℕ) : SumSpace (Euc ℝ N) (Euc ℝ N) →ₗᵢ[ℝ] Euc ℝ (2*N) where
  toLinearMap := interlace N
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← pad_square,interlace_pad,
      prod_norm_sq_eq_of_L2,← pad_square,← pad_square]
    unfold square
    rw [← tsum_even_add_odd]
    · simp only [weave_even,weave_odd]
    · simp only [weave_even]; exact pad_summable _
    · simp only [weave_odd]; exact pad_summable _

def interlaceEquiv (N : ℕ) : SumSpace (Euc ℝ N) (Euc ℝ N) ≃ₗᵢ[ℝ] Euc ℝ (2*N) := by
  apply LinearIsometryEquiv.ofSurjective (interlaceIsometry N)
  intro v
  let a : Whitney.Seq := fun i => pad (2*N) v (2*i)
  let b : Whitney.Seq := fun i => pad (2*N) v (2*i+1)
  have ha : a ∈ flag ℝ N := fun i h => pad_mem _ _ (by omega)
  have hb : b ∈ flag ℝ N := fun i h => pad_mem _ _ (by omega)
  refine ⟨toLp 2 (clip N a,clip N b),pad_inj ℝ (2*N) ?_⟩
  change pad (2*N) (interlace N _) = _
  rw [interlace_pad,toLp_fst,toLp_snd,pad_clip ha,pad_clip hb]
  exact seq_ext (weave_even a b) (weave_odd a b)
end Interlace
section SumStage
variable {N : ℕ}
lemma interlace_space (w : C(↥|X|,Pl (m+3) N)) (u : C(↥|X|,Pl (n+3) N))
    (d : C(↥|X|,Pl (m+n+3+3) (2*N)))
    (hd : ∀ x, normalField d x =
      (sum (normalField w) (normalField u) x).map (interlaceEquiv N).toLinearEquiv.toLinearMap)
    (x : |X|) (z : Whitney.Seq) :
    z ∈ (d x).space ↔ (fun i => z (2*i)) ∈ (w x).space ∧
      (fun i => z (2*i+1)) ∈ (u x).space := by
  have e : (d x).space = (normalField d x).map (pad (2*N)) :=
    (section_map (finite_supported (d x))).symm
  rw [e,hd]
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    change (fun i => pad (2*N) (interlace N v) (2*i)) ∈ (w x).space ∧
      (fun i => pad (2*N) (interlace N v) (2*i+1)) ∈ (u x).space
    simp only [interlace_pad,weave_even,weave_odd]
    exact ⟨hv.1,hv.2⟩
  · rintro ⟨a,b⟩
    let v : SumSpace (Euc ℝ N) (Euc ℝ N) :=
      WithLp.toLp 2 (clip N (fun i => z (2*i)),clip N (fun i => z (2*i+1)))
    refine ⟨_,⟨v,⟨clip_mem w x _ a,clip_mem u x _ b⟩,rfl⟩,?_⟩
    change pad (2*N) (interlace N v) = z
    rw [interlace_pad]
    dsimp only [v,WithLp.toLp_fst,WithLp.toLp_snd]
    rw [pad_clip (finite_supported (w x) a),pad_clip (finite_supported (u x) b)]
    exact seq_ext (weave_even _ _) (weave_odd _ _)

lemma joinStage (v : X ⟶ Stage U m) (q : X ⟶ Stage U n)
    (w : C(↥|X|,Pl (m+3) N)) (u : C(↥|X|,Pl (n+3) N))
    (hw : ∀ x, (w x).space = spaceAt (U := U) v x)
    (hu : ∀ x, (u x).space = spaceAt (U := U) q x) :
    ∃ (d : C(↥|X|,Pl (m+n+3+3) (2*N))) (f : X ⟶ Stage U (m+n+3)),
      (∀ x, (d x).space = spaceAt (U := U) f x) ∧
      (∀ x, normalField d x =
        (sum (normalField w) (normalField u) x).map (interlaceEquiv N).toLinearEquiv.toLinearMap) ∧
      SumClass (v ≫ stageMap U m) (q ≫ stageMap U n) (f ≫ stageMap U _) := by
  have hr (x : |X|) :
      Module.finrank ℝ (sum (normalField w) (normalField u) x) = m+n+3+3 := by
    rw [sumRank,fieldRank,fieldRank]; omega
  obtain ⟨d,hd⟩ := realizeField (m := m+n+3) _
    (sumProjection (normalContinuous w) (normalContinuous u)) hr (interlaceEquiv N)
  obtain ⟨f,hf⟩ := stageOfField U d
  refine ⟨d,f,hf,hd,m,n,v,q,f,⟨RelativeMorphism.Homotopy.refl _⟩,
    ⟨RelativeMorphism.Homotopy.refl _⟩,⟨RelativeMorphism.Homotopy.refl _⟩,?_⟩
  intro x z
  rw [← hf,← hw,← hu]
  exact interlace_space w u d hd x z
end SumStage

section Identify
variable {B : Type*} [TopologicalSpace B]
    {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : B → Submodule ℝ E} {T : B → Submodule ℝ F} {W : B → Submodule ℝ G}

def idIso (S : B → Submodule ℝ E) : LinearIdentification (Radial.id S) where
  linear _ _ _ _ := rfl
  back _ u := u
  continuous := continuous_snd
  into _ _ h := h
  left _ _ _ := rfl
  right _ _ _ := rfl

def compIso {f : Radial S T} {g : Radial T W} (e : LinearIdentification f)
    (d : LinearIdentification g) : LinearIdentification (g.comp f) where
  linear x u v c := by
    change g.act x (f.act x (u + c • v)) = _
    rw [e.linear,d.linear]; rfl
  back x v := e.back x (d.back x v)
  continuous := e.continuous.comp (continuous_fst.prodMk d.continuous)
  into x v hv := e.into _ _ (d.into _ _ hv)
  left x u hu := by
    change e.back x (d.back x (g.act x (f.act x u))) = _
    rw [d.left _ _ (f.mem _ _ hu),e.left _ _ hu]
  right x v hv := by
    change g.act x (f.act x (e.back x (d.back x v))) = _
    rw [e.right _ _ (d.into _ _ hv),d.right _ _ hv]
end Identify


section IsoAlgebra
open WithLp
variable {B : Type*} [TopologicalSpace B]
  {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {S : B → Submodule ℝ E} {T : B → Submodule ℝ F} {W : B → Submodule ℝ G}
  {D : B → Submodule ℝ H}

def joinIso {f : Radial S T} {g : Radial W D} (e : LinearIdentification f)
    (d : LinearIdentification g) : LinearIdentification (f.join g) where
  linear x u v c := by
    simp only [Radial.join,add_fst,add_snd,smul_fst,smul_snd,e.linear,d.linear]
    rfl
  back x v := toLp 2 (e.back x v.fst,d.back x v.snd)
  continuous := (prod_continuous_toLp 2 E G).comp
    ((e.continuous.comp (show Continuous (fun p : B × SumSpace F H => (p.1,p.2.fst)) by fun_prop)).prodMk
      (d.continuous.comp (show Continuous (fun p : B × SumSpace F H => (p.1,p.2.snd)) by fun_prop)))
  into x v hv := ⟨e.into _ _ hv.1,d.into _ _ hv.2⟩
  left x u hu := by
    simp only [Radial.join,toLp_fst,toLp_snd,e.left x u.fst hu.1,d.left x u.snd hu.2]
    rfl
  right x u hu := by
    simp only [Radial.join,toLp_fst,toLp_snd,e.right x u.fst hu.1,d.right x u.snd hu.2]
    rfl

def assocMap (S : B → Submodule ℝ E) (T : B → Submodule ℝ F) (W : B → Submodule ℝ G) :
    Radial (sum (sum S T) W) (sum S (sum T W)) where
  act _ v := toLp 2 (v.fst.fst,toLp 2 (v.fst.snd,v.snd))
  mem _ _ h := ⟨h.1.1,h.1.2,h.2⟩
  length x v _ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [prod_norm_sq_eq_of_L2,toLp_fst,toLp_snd,add_assoc]
  scale _ _ _ _ _ := rfl
  cont := by apply Continuous.continuousOn; fun_prop

def assocIso (S : B → Submodule ℝ E) (T : B → Submodule ℝ F) (W : B → Submodule ℝ G) :
    LinearIdentification (assocMap S T W) where
  linear _ _ _ _ := rfl
  back _ v := toLp 2 (toLp 2 (v.fst,v.snd.fst),v.snd.snd)
  continuous := by fun_prop
  into _ _ h := ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  left _ _ _ := rfl
  right _ _ _ := rfl
end IsoAlgebra


section Motion
open scoped InnerProductSpace
variable {B : Type*} [TopologicalSpace B]
  {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : B → Submodule ℝ E}

/-- Isometric parametrizations with a continuous adjoint landing in the domain field. -/
structure Placement (S : B → Submodule ℝ E) (F : Type) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] where
  put : B → E →ₗ[ℝ] F
  get : B → F → E
  into : ∀ x v, get x v ∈ S x
  left : ∀ x u, u ∈ S x → get x (put x u) = u
  dual : ∀ x v u, u ∈ S x → inner ℝ v (put x u) = inner ℝ (get x v) u
  forward : ContinuousOn (fun p : B × E => put p.1 p.2) (Join.total S)
  backward : Continuous (fun p : B × F => get p.1 p.2)

namespace Placement
variable (a : Placement S F)

def field (x : B) := (S x).map (a.put x)

lemma length (x : B) (u : E) (h : u ∈ S x) : ‖a.put x u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,a.dual _ _ _ h,a.left _ _ h]

lemma projection : ContinuousProjection a.field := by
  have h := a.forward.comp_continuous (continuous_fst.prodMk a.backward)
    (fun p => a.into p.1 p.2)
  refine h.congr fun p => Eq.symm ?_
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (show a.put p.1 (a.get p.1 p.2) ∈ a.field p.1 from ⟨_,a.into _ _,rfl⟩)
  rintro _ ⟨u,hu,rfl⟩
  rw [inner_sub_left,a.dual _ _ _ hu,a.dual _ _ _ hu,a.left _ _ (a.into _ _),sub_self]

def radial : Radial S a.field where
  act x u := a.put x u
  mem _ _ h := ⟨_,h,rfl⟩
  length := a.length
  scale _ _ _ _ _ := map_smul _ _ _
  cont := a.forward

def iso : LinearIdentification a.radial where
  linear x u v c := by change a.put x _ = _; rw [map_add,map_smul]; rfl
  back := a.get
  continuous := a.backward
  into x u _ := a.into x u
  left := a.left
  right := by
    rintro x _ ⟨u,hu,rfl⟩
    change a.put x (a.get x (a.put x u)) = _
    rw [a.left _ _ hu]

lemma rank (x : B) : Module.finrank ℝ (a.field x) = Module.finrank ℝ (S x) :=
  (a.iso.fibre x).toLinearEquiv.finrank_eq.symm

variable (b : Placement S F)

def swing (c d : C(B,ℝ)) (unitLength : ∀ x, c x ^ 2 + d x ^ 2 = 1)
    (ab : ∀ x u, u ∈ S x → a.get x (b.put x u) = 0)
    (ba : ∀ x u, u ∈ S x → b.get x (a.put x u) = 0)
    (al : ∀ x, IsLinearMap ℝ (a.get x)) (bl : ∀ x, IsLinearMap ℝ (b.get x)) :
    Placement S F where
  put x := c x • a.put x + d x • b.put x
  get x v := c x • a.get x v + d x • b.get x v
  into x v := (S x).add_mem ((S x).smul_mem _ (a.into _ _)) ((S x).smul_mem _ (b.into _ _))
  left x u hu := by
    simp only [LinearMap.add_apply,LinearMap.smul_apply,(al x).map_add,(bl x).map_add,
      (al x).map_smul,(bl x).map_smul,ab x u hu,ba x u hu,a.left x u hu,b.left x u hu,
      smul_zero,add_zero,zero_add,smul_smul,← add_smul,← sq,unitLength,one_smul]
  dual x v u hu := by
    simp only [LinearMap.add_apply,LinearMap.smul_apply,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,a.dual _ _ _ hu,b.dual _ _ _ hu]
  forward := ((c.continuous.comp continuous_fst).continuousOn.smul a.forward).add
    ((d.continuous.comp continuous_fst).continuousOn.smul b.forward)
  backward := ((c.continuous.comp continuous_fst).smul a.backward).add
    ((d.continuous.comp continuous_fst).smul b.backward)
end Placement
end Motion

lemma stage_ext {f g : X ⟶ Stage U n}
    (h : ∀ x, spaceAt (U := U) f x = spaceAt (U := U) g x) : f = g := by
  apply adj_inj (X := PlaneSpace n)
  apply ConcreteCategory.hom_ext
  intro x
  apply ULift.ext
  have he : ∀ a b : Plane ℝ (n+3) ⊤, a.space = b.space → a = b := by
    rintro ⟨_,_⟩ ⟨_,_⟩ e
    exact (Plane.mk.injEq ..).mpr e
  exact he _ _ (h x)

section MovingSource
variable {N M : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S : ↥|X| → Submodule ℝ E}
  {w : C(↥|X|,Pl (n+3) M)}

def Tracks (A : Placement (S ∘ (SSet.toTop.map (fst X Δ[1])).hom) (Euc ℝ N))
    (f : Radial S (normalField w)) (i : X ⟶ X ⊗ Δ[1]) (b : Pair U q) : Prop :=
  (∀ x, spaceAt (U := U) b.source x =
    (A.field (SSet.toTop.map i x)).map (pad N)) ∧
  ∀ x u, u ∈ S x → b.act x (pad N (A.put (SSet.toTop.map i x) u)) =
    pad M (f.act x u)

/-- Transport a fixed comparison over a moving isometric embedding.
The two boundary comparisons may have different finite supports. -/
lemma motion_step (h : m ≤ n) (a b : Pair U (later U v h))
    (hw : ∀ x, (w x).space = spaceAt (U := U) (later U v h) x)
    (hr : ∀ x, Module.finrank ℝ (S x) = n+3)
    (f : Radial S (normalField w)) (hf : ∃ g, f.Inverse g)
    (A : Placement (S ∘ (SSet.toTop.map (fst X Δ[1])).hom) (Euc ℝ N))
    (ha : Tracks A f ι₀ a) (hb : Tracks A f ι₁ b) :
    Step (v := v) (U := U) ⟨n,h,a⟩ ⟨n,h,b⟩ := by
  let p := (SSet.toTop.map (fst X Δ[1])).hom
  obtain ⟨d,hd⟩ := finitePlanes (X := X ⊗ Δ[1]) (m := n) A.field A.projection
    (fun x => (A.rank x).trans (hr (p x)))
  obtain ⟨y,hy⟩ := stageOfField U d
  have eq : normalField d = A.field := funext hd
  let map : Radial (normalField d) (normalField (w.comp p)) :=
    (pull p f).comp (show Radial (normalField d) (S ∘ p) from
      eq.symm ▸ A.iso.inverse)
  have hm : ∃ g, map.Inverse g := by
    obtain ⟨g,hg⟩ := hf
    have k : A.iso.inverse.Inverse A.radial := ⟨A.iso.isInverse.2,A.iso.isInverse.1⟩
    have aux : ∀ (T : ↥|X ⊗ Δ[1]| → Submodule ℝ (Euc ℝ N)) (e : T = A.field),
        ∃ g, ((pull p f).comp (show Radial T (S ∘ p) from e.symm ▸ A.iso.inverse)).Inverse g := by
      rintro _ rfl
      exact ⟨_,compInverse k (pullInverse p hg)⟩
    exact aux _ eq
  let c : Pair U (fst X Δ[1] ≫ later U v h) :=
    ⟨y,N,M,d,w.comp p,hy,fun x => (hw (p x)).trans (space_pre _ _).symm,map,hm⟩
  have boundary (i : X ⟶ X ⊗ Δ[1]) (hi : i ≫ fst X Δ[1] = 𝟙 X)
      (r : Pair U (later U v h)) (t : Tracks A f i r) : Boundary c i r := by
    have pi (x : |X|) : p (SSet.toTop.map i x) = x := by
      change SSet.toTop.map (fst X Δ[1]) (SSet.toTop.map i x) = _
      rw [← TopCat.comp_app,← Functor.map_comp,hi,CategoryTheory.Functor.map_id]; rfl
    constructor
    · apply stage_ext
      intro x
      change spaceAt (U := U) (i ≫ y) x = _
      rw [space_pre,← hy,t.1,← hd]
      exact (section_map (finite_supported (d _))).symm
    · intro x z hz
      rw [t.1] at hz
      obtain ⟨_,⟨u,hu,rfl⟩,rfl⟩ := hz
      have hu' : u ∈ S x := by
        change u ∈ S (p (SSet.toTop.map i x)) at hu
        rwa [pi] at hu
      rw [t.2 x u hu']
      let l := SSet.toTop.map i x
      have act (T : ↥|X ⊗ Δ[1]| → Submodule ℝ (Euc ℝ N)) (e : T = A.field) (z) :
          (show Radial T (S ∘ p) from e.symm ▸ A.iso.inverse).act l z = A.get l z := by
        subst T
        rfl
      change pad M (f.act (p l) ((show Radial (normalField d) (S ∘ p) from
        eq.symm ▸ A.iso.inverse).act l (clip N (pad N (A.put l u))))) = _
      rw [act _ eq,clip_pad,A.left l u hu,show p l = x from pi x]
  exact Or.inl ⟨n,h,a,b,rfl,rfl,Or.inr ⟨c,boundary _ (ι₀_fst X) a ha,boundary _ (ι₁_fst X) b hb⟩⟩
end MovingSource

namespace Placement
open scoped InnerProductSpace
variable {B : Type*} [TopologicalSpace B]
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {S : B → Submodule ℝ E} {T : B → Submodule ℝ F}

def ofIso {f : Radial S T} (e : LinearIdentification f) (h : ContinuousProjection T) :
    Placement S F where
  put x := {
    toFun := f.act x
    map_add' := fun u v => by simpa using e.linear x u v 1
    map_smul' := fun c v => by
      have z : f.act x 0 = 0 := norm_eq_zero.mp ((f.length x _ (S x).zero_mem).trans norm_zero)
      simpa [z] using e.linear x 0 v c }
  get x v := e.back x ((T x).starProjection v)
  into x v := e.into x _ ((T x).starProjection_apply_mem v)
  left x u hu := by
    change e.back x ((T x).starProjection (f.act x u)) = u
    rw [Submodule.starProjection_eq_self_iff.mpr (f.mem x u hu),e.left _ _ hu]
  dual x v u hu := by
    change inner ℝ v (f.act x u) = _
    have z := Submodule.starProjection_inner_eq_zero v (f.act x u) (f.mem x u hu)
    rw [inner_sub_left,sub_eq_zero] at z
    rw [z]
    let w : T x := ⟨_,(T x).starProjection_apply_mem v⟩
    have eq := (e.fibre x).inner_map_map ((e.fibre x).symm w) ⟨u,hu⟩
    rw [LinearIsometryEquiv.apply_symm_apply] at eq
    exact eq
  forward := f.cont
  backward := e.continuous.comp (continuous_fst.prodMk h)

variable (a : Placement S F)
lemma get_linear (x : B) : IsLinearMap ℝ (a.get x) := by
  have ext (u v : E) (hu : u ∈ S x) (hv : v ∈ S x)
      (h : ∀ z, z ∈ S x → inner ℝ u z = inner ℝ v z) : u = v := by
    have e : (⟨u,hu⟩ : S x) = ⟨v,hv⟩ := ext_inner_right ℝ fun z => h z z.property
    exact congrArg Subtype.val e
  constructor
  · intro u v
    apply ext _ _ (a.into _ _) ((S x).add_mem (a.into _ _) (a.into _ _))
    intro z hz
    rw [inner_add_left,← a.dual _ _ _ hz,← a.dual _ _ _ hz,← a.dual _ _ _ hz,inner_add_left]
  · intro c u
    apply ext _ _ (a.into _ _) ((S x).smul_mem _ (a.into _ _))
    intro z hz
    rw [real_inner_smul_left,← a.dual _ _ _ hz,← a.dual _ _ _ hz,real_inner_smul_left]

def baseChange {D : Type*} [TopologicalSpace D] (p : C(D,B)) : Placement (S ∘ p) F where
  put x := a.put (p x)
  get x := a.get (p x)
  into x := a.into (p x)
  left x := a.left (p x)
  dual x := a.dual (p x)
  forward := a.forward.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun _ h => h)
  backward := a.backward.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd)
end Placement

section Blocks
open WithLp
variable {B : Type*} [TopologicalSpace B] {E F G : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    {S : B → Submodule ℝ E}

def Placement.first (a : Placement S F) (e : SumSpace F F ≃ₗᵢ[ℝ] G) : Placement S G where
  put x := e.toLinearEquiv.toLinearMap.comp
    ((WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp ((a.put x).prod 0))
  get x v := a.get x (e.symm v).fst
  into x v := a.into _ _
  left x u hu := by
    change a.get x (e.symm (e (toLp 2 (a.put x u,0)))).fst = u
    rw [e.symm_apply_apply,toLp_fst,a.left x u hu]
  dual x v u hu := by
    change inner ℝ v (e (toLp 2 (a.put x u,0))) = _
    have k := e.inner_map_map (e.symm v) (toLp 2 (a.put x u,0))
    rw [e.apply_symm_apply] at k
    rw [k]
    change inner ℝ (e.symm v).fst (a.put x u) + inner ℝ (e.symm v).snd (0 : F) = _
    rw [inner_zero_right,add_zero,a.dual _ _ _ hu]
  forward := by
    exact e.continuous.comp_continuousOn ((prod_continuous_toLp 2 F F).comp_continuousOn
      (a.forward.prodMk (continuousOn_const (c := (0 : F)))))
  backward := a.backward.comp (show Continuous (fun p : B × G => (p.1,(e.symm p.2).fst)) by fun_prop)

def blocks (N : ℕ) : SumSpace (Euc ℝ N) (Euc ℝ N) ≃ₗᵢ[ℝ] Euc ℝ (N+N) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℝ))).symm

lemma blocks_left {N : ℕ} (v : Euc ℝ N) (i : Fin N) :
    blocks N (toLp 2 (v,0)) (Fin.castAdd N i) = v i := by
  exact congrArg (fun w : SumSpace (Euc ℝ N) (Euc ℝ N) => w.fst i)
    ((blocks N).symm_apply_apply (toLp 2 (v,0)))

lemma blocks_right {N : ℕ} (v : Euc ℝ N) (i : Fin N) :
    blocks N (toLp 2 (v,0)) (Fin.natAdd N i) = 0 := by
  exact congrArg (fun w : SumSpace (Euc ℝ N) (Euc ℝ N) => w.snd i)
    ((blocks N).symm_apply_apply (toLp 2 (v,0)))
def reverseBlocks (N : ℕ) : SumSpace (Euc ℝ N) (Euc ℝ N) ≃ₗᵢ[ℝ] Euc ℝ (N+N) :=
  (LinearIsometryEquiv.withLpProdComm 2 ℝ _ _).trans (blocks N)

lemma Placement.get_zero (a : Placement S F) (x) : a.get x 0 = 0 := by
  simpa using (a.get_linear x).map_smul 0 0

variable {N : ℕ}
lemma first_second (a b : Placement S (Euc ℝ N)) (x) (u : E) :
    (a.first (blocks N)).get x ((b.first (reverseBlocks N)).put x u) = 0 := by
  change a.get x ((blocks N).symm (blocks N (toLp 2 (0,b.put x u)))).fst = 0
  rw [LinearIsometryEquiv.symm_apply_apply,toLp_fst,a.get_zero]

lemma second_first (a b : Placement S (Euc ℝ N)) (x) (u : E) :
    (a.first (reverseBlocks N)).get x ((b.first (blocks N)).put x u) = 0 := by
  change a.get x ((blocks N).symm (blocks N (toLp 2 (b.put x u,0)))).snd = 0
  rw [LinearIsometryEquiv.symm_apply_apply,toLp_snd,a.get_zero]
end Blocks

section Rotate
variable {N M : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : ↥|X| → Submodule ℝ E}
    {w : C(↥|X|,Pl (n+3) M)}

def Displays (a : Placement S (Euc ℝ N)) (f : Radial S (normalField w))
    (b : Pair U q) : Prop :=
  (∀ x, spaceAt (U := U) b.source x = (a.field x).map (pad N)) ∧
  ∀ x u, u ∈ S x → b.act x (pad N (a.put x u)) = pad M (f.act x u)

lemma tracks_of_displays (a : Placement S (Euc ℝ N)) (f : Radial S (normalField w))
    (b : Pair U q) (d : Displays a f b)
    (A : Placement (S ∘ (SSet.toTop.map (fst X Δ[1])).hom) (Euc ℝ N))
    (i : X ⟶ X ⊗ Δ[1]) (hi : i ≫ fst X Δ[1] = 𝟙 X)
    (e : ∀ x, A.put (SSet.toTop.map i x) = a.put x) :
    Tracks A f i b := by
  constructor
  · intro x
    have pi : (SSet.toTop.map (fst X Δ[1])).hom (SSet.toTop.map i x) = x := by
      change SSet.toTop.map (fst X Δ[1]) (SSet.toTop.map i x) = _
      rw [← TopCat.comp_app,← Functor.map_comp,hi,CategoryTheory.Functor.map_id]; rfl
    rw [d.1]
    unfold Placement.field
    rw [Function.comp_apply,pi,e]
  · intro x u hu
    rw [e,d.2 x u hu]

lemma rotation_step (h : m ≤ n) (a b : Pair U (later U v h))
    (hw : ∀ x, (w x).space = spaceAt (U := U) (later U v h) x)
    (hr : ∀ x, Module.finrank ℝ (S x) = n+3)
    (f : Radial S (normalField w)) (hf : ∃ g, f.Inverse g)
    (l r : Placement S (Euc ℝ N)) (ha : Displays l f a) (hb : Displays r f b)
    (lr : ∀ x u, u ∈ S x → l.get x (r.put x u) = 0)
    (rl : ∀ x u, u ∈ S x → r.get x (l.put x u) = 0) :
    Step (v := v) (U := U) ⟨n,h,a⟩ ⟨n,h,b⟩ := by
  let p := (SSet.toTop.map (fst X Δ[1])).hom
  let c : C(↥|X ⊗ Δ[1]|,ℝ) :=
    ⟨fun x => Real.cos (Real.pi / 2 * (prismCoords X x).1.val),by fun_prop⟩
  let d : C(↥|X ⊗ Δ[1]|,ℝ) :=
    ⟨fun x => Real.sin (Real.pi / 2 * (prismCoords X x).1.val),by fun_prop⟩
  let A := (l.baseChange p).swing (r.baseChange p) c d
    (fun _ => Real.cos_sq_add_sin_sq _) (fun x => lr (p x)) (fun x => rl (p x))
    (fun x => l.get_linear (p x)) (fun x => r.get_linear (p x))
  refine motion_step h a b hw hr f hf A (tracks_of_displays l f a ha A _ (ι₀_fst X) ?_)
    (tracks_of_displays r f b hb A _ (ι₁_fst X) ?_)
  · intro x
    have hp : p (SSet.toTop.map ι₀ x) = x := congrArg Prod.snd (coords_lo x)
    change c _ • l.put (p _) + d _ • r.put (p _) = _
    simp [c,d,coords_lo,hp]
  · intro x
    have hp : p (SSet.toTop.map ι₁ x) = x := congrArg Prod.snd (coords_hi x)
    change c _ • l.put (p _) + d _ • r.put (p _) = _
    simp [c,d,coords_hi,hp]

lemma display_exists (hw : ∀ x, (w x).space = spaceAt (U := U) q x)
    (hr : ∀ x, Module.finrank ℝ (S x) = n+3)
    (f : Radial S (normalField w)) (hf : ∃ g, f.Inverse g)
    (A : Placement S (Euc ℝ N)) : ∃ b : Pair U q, Displays A f b := by
  obtain ⟨d,hd⟩ := finitePlanes (X := X) (m := n) A.field A.projection
    (fun x => (A.rank x).trans (hr x))
  obtain ⟨y,hy⟩ := stageOfField U d
  obtain ⟨g,hg⟩ := hf
  have k : A.iso.inverse.Inverse A.radial := ⟨A.iso.isInverse.2,A.iso.isInverse.1⟩
  have aux (T : ↥|X| → Submodule ℝ (Euc ℝ N)) (e : T = A.field) :
      ∃ l : Radial T (normalField w), (∃ r, l.Inverse r) ∧
      ∀ x u, u ∈ S x → l.act x (A.put x u) = f.act x u := by
    subst T
    refine ⟨f.comp A.iso.inverse,⟨_,compInverse k hg⟩,?_⟩
    intro x u hu
    change f.act x (A.get x (A.put x u)) = _
    rw [A.left x u hu]
  obtain ⟨l,hl,el⟩ := aux (normalField d) (funext hd)
  refine ⟨⟨y,N,M,d,w,hy,hw,l,hl⟩,?_,?_⟩
  · intro x
    change spaceAt (U := U) y x = _
    rw [← hy,← hd]
    exact (section_map (finite_supported (d x))).symm
  · intro x u hu
    change pad M (l.act x (clip N (pad N (A.put x u)))) = _
    rw [clip_pad,el x u hu]

lemma through_orthogonal (h : m ≤ n) (a b : Pair U (later U v h))
    (hw : ∀ x, (w x).space = spaceAt (U := U) (later U v h) x)
    (hr : ∀ x, Module.finrank ℝ (S x) = n+3)
    (f : Radial S (normalField w)) (hf : ∃ g, f.Inverse g)
    (l r t : Placement S (Euc ℝ N)) (ha : Displays l f a) (hb : Displays r f b)
    (lt : ∀ x u, u ∈ S x → l.get x (t.put x u) = 0)
    (tl : ∀ x u, u ∈ S x → t.get x (l.put x u) = 0)
    (rt : ∀ x u, u ∈ S x → r.get x (t.put x u) = 0)
    (tr : ∀ x u, u ∈ S x → t.get x (r.put x u) = 0) :
    (Quot.mk Step (⟨n,h,a⟩ : Rep U v)) = Quot.mk Step ⟨n,h,b⟩ := by
  obtain ⟨c,hc⟩ := display_exists hw hr f hf t
  exact (Quot.sound (rotation_step h a c hw hr f hf l t ha hc lt tl)).trans
    (Quot.sound (rotation_step h b c hw hr f hf r t hb hc rt tr)).symm
end Rotate

section Relocate
open WithLp
variable {N M : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : ↥|X| → Submodule ℝ E}
    {w : C(↥|X|,Pl (n+3) M)}

lemma blocks_pad (v : Euc ℝ N) : pad (N+N) (blocks N (toLp 2 (v,0))) = pad N v := by
  funext i
  change (if h : i < N+N then blocks N (toLp 2 (v,0)) ⟨i,h⟩ else 0) =
    (if h : i < N then v ⟨i,h⟩ else 0)
  split
  · split
    · rename_i _ h
      exact blocks_left v ⟨i,h⟩
    · rename_i hi h
      let j : Fin N := ⟨i-N,by omega⟩
      rw [show (⟨i,hi⟩ : Fin (N+N)) = Fin.natAdd N j from Fin.ext (by
        change i = N+(i-N); omega)]
      exact blocks_right v j
  · split <;> first | rfl | omega

lemma Displays.first {a : Pair U q} {l : Placement S (Euc ℝ N)}
    {f : Radial S (normalField w)} (ha : Displays l f a) :
    Displays (l.first (blocks N)) f a := by
  have eq (x u) : pad (N+N) ((l.first (blocks N)).put x u) = pad N (l.put x u) :=
    blocks_pad (l.put x u)
  constructor
  · intro x
    rw [ha.1]
    apply le_antisymm
    · rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨_,⟨v,hv,rfl⟩,eq x v⟩
    · rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨_,⟨v,hv,rfl⟩,(eq x v).symm⟩
  · intro x u hu
    rw [eq,ha.2 x u hu]

lemma relocate (h : m ≤ n) (a b : Pair U (later U v h))
    (hw : ∀ x, (w x).space = spaceAt (U := U) (later U v h) x)
    (hr : ∀ x, Module.finrank ℝ (S x) = n+3)
    (f : Radial S (normalField w)) (hf : ∃ g, f.Inverse g)
    (l r : Placement S (Euc ℝ N)) (ha : Displays l f a) (hb : Displays r f b) :
    (Quot.mk Step (⟨n,h,a⟩ : Rep U v)) = Quot.mk Step ⟨n,h,b⟩ :=
  through_orthogonal h a b hw hr f hf _ _ (l.first (reverseBlocks N)) ha.first hb.first
    (fun x u _ => first_second l l x u) (fun x u _ => second_first l l x u)
    (fun x u _ => first_second r l x u) (fun x u _ => second_first l r x u)
end Relocate
section CoordinateChange
variable {N : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S : ↥|X| → Submodule ℝ E}

lemma sourcePlacement (a : Pair U q)
    (u : C(↥|X|,Pl (n+3) N)) (hu : ∀ x, (u x).space = spaceAt (U := U) a.source x)
    {f : Radial S (normalField a.left)} (e : LinearIdentification f) :
    ∃ l : Placement S (Euc ℝ N),
      (∀ x, spaceAt (U := U) a.source x = (l.field x).map (pad N)) ∧
      ∀ x v, v ∈ S x → pad N (l.put x v) = pad a.N (f.act x v) := by
  have k (x) := (a.src x).trans (hu x).symm
  let d := compIso e (paddingIso k)
  let l := Placement.ofIso d (normalContinuous u)
  refine ⟨l,?_,fun x v hv => Whitney.repad k x _ (f.mem _ _ hv)⟩
  intro x
  have eq : l.field x = normalField u x := by
    apply le_antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact (padding k).mem _ _ (f.mem _ _ hv)
    · intro v hv
      exact ⟨_,d.into x v hv,d.right x v hv⟩
  rw [eq,← hu]
  exact (section_map (finite_supported (u x))).symm

/-- A bundle isometry on the source induces equality of geometric classes
when the spherical comparison is transported by this same isometry. -/
lemma isometry_eq [X.Finite] (h : m ≤ n) (a b : Pair U (later U v h))
    {f : FamilyMap a.left b.left} (e : LinearIdentification f)
    (comm : ∀ x u, u ∈ normalField a.left x →
      pad b.M (b.map.act x (f.act x u)) = pad a.M (a.map.act x u)) :
    (Quot.mk Step (⟨n,h,a⟩ : Rep U v)) = Quot.mk Step ⟨n,h,b⟩ := by
  obtain ⟨A,hA⟩ := finiteSupport (U := U) a.source
  obtain ⟨B,hB⟩ := finiteSupport (U := U) b.source
  obtain ⟨u,hu⟩ := hA (max A B) (le_max_left _ _)
  obtain ⟨w,hw⟩ := hB (max A B) (le_max_right _ _)
  obtain ⟨l,hl,el⟩ := sourcePlacement a u hu (idIso _)
  obtain ⟨r,hr,er⟩ := sourcePlacement b w hw e
  refine relocate h a b a.dst (fieldRank a.left) a.map a.equiv l r ⟨hl,?_⟩ ⟨hr,?_⟩
  · intro x z hz
    rw [el x z hz]
    change pad a.M (a.map.act x (clip a.N (pad a.N z))) = _
    rw [clip_pad]
  · intro x z hz
    rw [er x z hz]
    unfold Pair.act
    rw [clip_pad,comm x z hz]
end CoordinateChange

lemma isometry_deformation_eq [X.Finite] (h : m ≤ n) (a b : Pair U (later U v h))
    {f : FamilyMap a.left b.left} (e : LinearIdentification f)
    (d : a.map.Deforms ((padding (fun x => (b.dst x).trans (a.dst x).symm)).comp
      (b.map.comp f))) :
    (Quot.mk Step (⟨n,h,a⟩ : Rep U v)) = Quot.mk Step ⟨n,h,b⟩ := by
  have k (x) := (b.dst x).trans (a.dst x).symm
  let c : Pair U (later U v h) :=
    ⟨a.source,a.N,b.M,a.left,b.right,a.src,b.dst,b.map.comp f,by
      obtain ⟨g,hg⟩ := b.equiv
      exact ⟨_,compInverse e.isInverse hg⟩⟩
  refine Eq.trans (Quot.sound (deformation_step h a c rfl _ d ?_))
    (isometry_eq h c b (f := f) e (fun _ _ _ => rfl))
  intro x z hz
  exact Whitney.repad k x _ ((b.map.comp f).mem x _ (clip_mem a.left x z (by
    rw [a.src]; exact hz)))

section Point
variable {N : ℕ}

def diagonal (y : X ⟶ Stage U n) (w : C(↥|X|,Pl (n+3) N))
    (hw : ∀ x, (w x).space = spaceAt (U := U) y x) : Pair U y :=
  ⟨y,N,N,w,w,hw,hw,Radial.id _,⟨_,Radial.idInverse _⟩⟩

lemma diagonal_act (y : X ⟶ Stage U n) (w : C(↥|X|,Pl (n+3) N))
    (hw : ∀ x, (w x).space = spaceAt (U := U) y x)
    (x) (z) (hz : z ∈ spaceAt (U := U) y x) :
    (diagonal (U := U) y w hw).act x z = z :=
  pad_clip (finite_supported (w x) (by rw [hw]; exact hz))

lemma diagonal_identity [X.Finite] (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    (h : m ≤ n) (w : C(↥|X|,Pl (n+3) N))
    (hw : ∀ x, (w x).space = spaceAt (U := U) (later U v h) x) :
    IsIdentity (Quot.mk Step (⟨n,h,diagonal _ w hw⟩ : Rep U v)) := by
  induction n, h using Nat.le_induction generalizing N with
  | base =>
    have hv : ∀ x, (w x).space = spaceAt (U := U) v x := by
      intro x
      rw [hw,later_self]
    refine ⟨N,w,hv,Quot.sound (Or.inl ⟨m,le_rfl,_,_,rfl,rfl,Or.inl ⟨?_,?_⟩⟩)⟩
    · exact (later_self U v).symm
    · exact fun _ _ _ => rfl
  | succ i h ih =>
    obtain ⟨L,hL⟩ := finiteSupport (U := U) (later U v h)
    obtain ⟨d,hd⟩ := hL L le_rfl
    have e : Suspends (⟨i,h,diagonal _ d hd⟩ : Rep U v)
        ⟨i+1,Nat.le_succ_of_le h,diagonal _ w hw⟩ := by
      refine ⟨rfl,heq_of_eq (later_succ U v h),?_⟩
      intro x z hz
      have ht : (fun j => z (j+1)) ∈ spaceAt (U := U) (later U v h) x := by
        change z ∈ spaceAt (U := U) (later U v (Nat.le_succ_of_le h)) x at hz
        rwa [later_succ U v h,next_mem hu] at hz
      exact ⟨congrFun (diagonal_act _ w hw x z hz) 0,fun j =>
        (congrFun (diagonal_act _ w hw x z hz) (j+1)).trans (congrFun (diagonal_act _ d hd x _ ht) j).symm⟩
    rw [← Quot.sound (show Step _ _ from Or.inr e)]
    exact ih d hd

lemma linear_isIdentity [X.Finite] (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    (h : m ≤ n) (a : Pair U (later U v h)) (e : LinearIdentification a.map) :
    IsIdentity (Quot.mk Step (⟨n,h,a⟩ : Rep U v)) := by
  rw [isometry_eq h a (diagonal _ a.right a.dst) (f := a.map) e (fun _ _ _ => rfl)]
  exact diagonal_identity hu h a.right a.dst
end Point

section Slide
open WithLp
variable {B : Type*} [TopologicalSpace B] {E F V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {S : B → Submodule ℝ E} {T : B → Submodule ℝ F}
    {D : B → Submodule ℝ V}

lemma reverseDeformation {f g : Radial S T} (d : f.Deforms g) : g.Deforms f := by
  obtain ⟨H,l,r⟩ := d
  let p : C(I × B,I × B) := ⟨fun x => (unitInterval.symm x.1,x.2),by fun_prop⟩
  refine ⟨pull p H,?_,?_⟩
  · intro x u hu
    change H.act (unitInterval.symm 0,x) u = _
    simpa using r x u hu
  · intro x u hu
    change H.act (unitInterval.symm 1,x) u = _
    simpa using l x u hu

lemma agrees {f g : Radial S T} (h : ∀ x u, u ∈ S x → f.act x u = g.act x u) :
    f.Deforms g := ⟨f.fixed,fun _ _ _ => rfl,h⟩

def unsplitIso (h : ContinuousProjection D) :
    LinearIdentification (trivialization h).inverse where
  linear x u v c := by
    change toLp 2 ((D x).starProjection (u+c • v),(D x)ᗮ.starProjection (u+c • v)) = _
    rw [map_add,map_smul,map_add,map_smul]; rfl
  back _ p := p.fst + p.snd
  continuous := by fun_prop
  into := (trivialize D).mem
  left := (trivialization h).right
  right := (trivialization h).left

def extendAutomorphism (h : ContinuousProjection D) (e : Radial D D) :
    Radial (full B V) (full B V) :=
  (trivialize D).comp ((e.join (.id (perp D))).comp (trivialization h).inverse)

def extendAutomorphismIso (h : ContinuousProjection D) {e : Radial D D}
    (k : LinearIdentification e) : LinearIdentification (extendAutomorphism h e) :=
  compIso (compIso (unsplitIso h) (joinIso k (idIso _))) (trivialization h)

/-- Slide an automorphism of the target onto a newly added full block.
Both changes of position use the signed quarter turn, so the signs cancel. -/
lemma slide (h : ContinuousProjection D) (e : Radial D D) (f : Radial S D) :
    ((Radial.id (full B V)).join (e.comp f)).Deforms
      ((Radial.id (full B V)).join f |>.comp ((extendAutomorphism h e).join (.id S))) := by
  let p := (Radial.id (full B V)).join e
  let r := (trivialization h).inverse.join f
  have a := whiskerRight (whiskerLeft p (cancelFirst (Radial.id D))) r
  have b := whiskerRight (cancelFirst e) r
  refine chain (agrees ?_) (chain a (reverseDeformation b))
  intro x v _
  change toLp 2 (v.fst,e.act x (f.act x v.snd)) =
    toLp 2 ((D x).starProjection v.fst + (D x)ᗮ.starProjection v.fst,e.act x (f.act x v.snd))
  rw [Submodule.starProjection_add_starProjection_orthogonal]
end Slide

section ReverseIso
variable {B : Type*} [TopologicalSpace B] {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {S : B → Submodule ℝ E} {T : B → Submodule ℝ F}

def projectedInverse {f : Radial S T} (e : LinearIdentification f) (k : ContinuousProjection T) :
    Radial T S where
  act := (Placement.ofIso e k).get
  mem x v _ := (Placement.ofIso e k).into x v
  length x v hv := by
    change ‖e.back x ((T x).starProjection v)‖ = _
    rw [Submodule.starProjection_eq_self_iff.mpr hv]
    exact e.inverse.length x v hv
  scale x v _ r _ := ((Placement.ofIso e k).get_linear x).map_smul r v
  cont := (Placement.ofIso e k).backward.continuousOn

def reverseIso {f : Radial S T} (e : LinearIdentification f) (h : ContinuousProjection S)
    (k : ContinuousProjection T) : LinearIdentification (projectedInverse e k) where
  linear x u v c := by
    have l := (Placement.ofIso e k).get_linear x
    exact (l.map_add u (c • v)).trans (congrArg ((Placement.ofIso e k).get x u + ·) (l.map_smul c v))
  back x v := f.act x ((S x).starProjection v)
  continuous := f.cont.comp_continuous (continuous_fst.prodMk h)
    (fun p => (S p.1).starProjection_apply_mem _)
  into x v _ := f.mem x _ ((S x).starProjection_apply_mem v)
  left x v hv := by
    change f.act x ((S x).starProjection (e.back x ((T x).starProjection v))) = _
    rw [Submodule.starProjection_eq_self_iff.mpr hv,
      Submodule.starProjection_eq_self_iff.mpr (e.into _ _ hv),e.right _ _ hv]
  right x u hu := by
    change e.back x ((T x).starProjection (f.act x ((S x).starProjection u))) = _
    rw [Submodule.starProjection_eq_self_iff.mpr hu,
      Submodule.starProjection_eq_self_iff.mpr (f.mem _ _ hu),e.left _ _ hu]
end ReverseIso

section Similar
variable {B : Type*} [TopologicalSpace B]
  {E F G H P Q : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : B → Submodule ℝ E} {T : B → Submodule ℝ F}
  {A : B → Submodule ℝ G} {D : B → Submodule ℝ H}
  {C : B → Submodule ℝ P} {W : B → Submodule ℝ Q}

def Similar (f : Radial S T) (g : Radial A D) : Prop :=
  ∃ (l : Radial S A) (r : Radial T D), Nonempty (LinearIdentification l) ∧
    Nonempty (LinearIdentification r) ∧ ∀ x u, u ∈ S x → g.act x (l.act x u) = r.act x (f.act x u)

namespace Similar
variable {f : Radial S T} {g : Radial A D} {k : Radial C W}

lemma refl (f : Radial S T) : Similar f f :=
  ⟨_,_,⟨idIso _⟩,⟨idIso _⟩,fun _ _ _ => rfl⟩

lemma trans (a : Similar f g) (b : Similar g k) : Similar f k := by
  obtain ⟨l,r,⟨el⟩,⟨er⟩,h⟩ := a
  obtain ⟨u,v,⟨eu⟩,⟨ev⟩,d⟩ := b
  refine ⟨_,_,⟨compIso el eu⟩,⟨compIso er ev⟩,?_⟩
  intro x z hz
  exact (d x _ (l.mem x z hz)).trans (congrArg (v.act x) (h x z hz))

lemma symm (a : Similar f g) (hs : ContinuousProjection S) (ht : ContinuousProjection T)
    (ha : ContinuousProjection A) (hd : ContinuousProjection D) : Similar g f := by
  obtain ⟨l,r,⟨el⟩,⟨er⟩,h⟩ := a
  refine ⟨_,_,⟨reverseIso el hs ha⟩,⟨reverseIso er ht hd⟩,?_⟩
  intro x z hz
  change f.act x (el.back x ((A x).starProjection z)) =
    er.back x ((D x).starProjection (g.act x z))
  rw [Submodule.starProjection_eq_self_iff.mpr hz,
    Submodule.starProjection_eq_self_iff.mpr (g.mem x z hz)]
  have d := h x _ (el.into x z hz)
  rw [el.right x z hz] at d
  rw [d,er.left _ _ (f.mem _ _ (el.into x z hz))]

lemma add {u : Radial C C} {v : Radial W W} (a : Similar f g) (b : Similar u v) :
    Similar (f.join u) (g.join v) := by
  obtain ⟨l,r,⟨el⟩,⟨er⟩,h⟩ := a
  obtain ⟨p,q,⟨ep⟩,⟨eq⟩,d⟩ := b
  refine ⟨_,_,⟨joinIso el ep⟩,⟨joinIso er eq⟩,?_⟩
  intro x z hz
  exact congrArg (WithLp.toLp 2) (Prod.ext (h x _ hz.1) (d x _ hz.2))

lemma units {l : Radial S T} (e : LinearIdentification l) :
    Similar (Radial.id S) (Radial.id T) :=
  ⟨_,_,⟨e⟩,⟨e⟩,fun _ _ _ => rfl⟩

lemma swap (f : Radial S T) (A : B → Submodule ℝ G) :
    Similar (f.join (.id A)) ((Radial.id A).join f) := by
  let sw {J K : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
      [NormedAddCommGroup K] [InnerProductSpace ℝ K] (L : B → Submodule ℝ J)
      (R : B → Submodule ℝ K) : Radial (sum L R) (sum R L) :=
    { act := fun _ => LinearIsometryEquiv.withLpProdComm 2 ℝ J K
      mem := fun _ _ h => ⟨h.2,h.1⟩
      length := fun _ v _ => (LinearIsometryEquiv.withLpProdComm 2 ℝ J K).norm_map v
      scale := fun _ _ _ _ _ => map_smul _ _ _
      cont := ((LinearIsometryEquiv.withLpProdComm 2 ℝ J K).continuous.comp continuous_snd).continuousOn }
  let iso {J K : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
      [NormedAddCommGroup K] [InnerProductSpace ℝ K] (L : B → Submodule ℝ J)
      (R : B → Submodule ℝ K) : LinearIdentification (sw L R) :=
    { linear := fun _ _ _ _ => rfl
      back := (sw R L).act
      continuous := (LinearIsometryEquiv.withLpProdComm 2 ℝ K J).continuous.comp continuous_snd
      into := (sw R L).mem
      left := fun _ _ _ => rfl
      right := fun _ _ _ => rfl }
  exact ⟨_,_,⟨iso S A⟩,⟨iso T A⟩,fun _ _ _ => rfl⟩

lemma reassoc (f : Radial S T) (A : B → Submodule ℝ G) (D : B → Submodule ℝ H) :
    Similar ((f.join (.id A)).join (.id D)) (f.join (.id (sum A D))) :=
  ⟨_,_,⟨assocIso S A D⟩,⟨assocIso T A D⟩,fun _ _ _ => rfl⟩
end Similar
end Similar
section Adjoin
variable {i j : ℕ} {y : X ⟶ Stage U i} {c : X ⟶ Stage U j}
    {z : X ⟶ Stage U (i+j+3)} {N M : ℕ}

def Adjoined (a : Pair U y) (u : C(↥|X|,Pl (j+3) N))
    (w : C(↥|X|,Pl (i+j+3+3) M))
    (t : Radial (sum (normalField a.right) (normalField u)) (normalField w))
    (b : Pair U z) : Prop :=
  ∀ x s r, s ∈ spaceAt (U := U) a.source x → r ∈ (u x).space →
    b.act x (weave (s,r)) =
      pad M (t.act x (WithLp.toLp 2 (a.map.act x (clip a.N s),clip N r)))

/-- Adjoin a summand by the radial join, then apply the prescribed
identification on the target. The source uses the interlaced embedding. -/
lemma adjoin [X.Finite] (a : Pair U y) (u : C(↥|X|,Pl (j+3) N))
    (hu : ∀ x, (u x).space = spaceAt (U := U) c x)
    (w : C(↥|X|,Pl (i+j+3+3) M)) (hw : ∀ x, (w x).space = spaceAt (U := U) z x)
    (t : Radial (sum (normalField a.right) (normalField u)) (normalField w))
    (ht : LinearIdentification t) :
    ∃ b : Pair U z, Adjoined a u w t b ∧
      (∀ x s, s ∈ spaceAt (U := U) b.source x ↔
        (fun i => s (2*i)) ∈ spaceAt (U := U) a.source x ∧
        (fun i => s (2*i+1)) ∈ spaceAt (U := U) c x) ∧
      SumClass (a.source ≫ stageMap U i) (c ≫ stageMap U j) (b.source ≫ stageMap U _) ∧
      Similar (a.map.join (.id (normalField u))) b.map ∧
      (LinearIdentification a.map → Nonempty (LinearIdentification b.map)) := by
  obtain ⟨L,hL⟩ := finiteSupport (U := U) a.source
  obtain ⟨K,hK⟩ := finiteSupport (U := U) c
  let P := max L K
  obtain ⟨A,hA⟩ := hL P (le_max_left _ _)
  obtain ⟨B,hB⟩ := hK P (le_max_right _ _)
  obtain ⟨d,f,hf,hd,hs⟩ := joinStage a.source c A B hA hB
  let e := fieldIso (interlaceEquiv P) hd
  have l (x) := (hA x).trans (a.src x).symm
  have r (x) := (hB x).trans (hu x).symm
  let g := (a.map.comp (padding l)).join (padding r)
  let b : Pair U z := {
    source := f
    N := 2*P
    M := M
    left := d
    right := w
    src := hf
    dst := hw
    map := t.comp (g.comp e.inverse)
    equiv := by
      obtain ⟨a',ha'⟩ := a.equiv
      have hg := (compInverse (paddingIso l).isInverse ha').join (paddingIso r).isInverse
      have k : e.inverse.Inverse (fieldMap (interlaceEquiv P) hd) :=
        ⟨e.isInverse.2,e.isInverse.1⟩
      exact ⟨_,ht.after (compInverse k hg)⟩ }
  have src (x) (s) : s ∈ spaceAt (U := U) f x ↔
      (fun i => s (2*i)) ∈ spaceAt (U := U) a.source x ∧
      (fun i => s (2*i+1)) ∈ spaceAt (U := U) c x := by
    rw [← hf,← hA,← hB]
    exact interlace_space A B d hd x s
  have inv : LinearIdentification e.inverse := {
    linear := by
      intro x u v z
      change (interlaceEquiv P).symm (u + z • v) = _
      rw [map_add,map_smul]; rfl
    back := fun _ v => interlaceEquiv P v
    continuous := (interlaceEquiv P).continuous.comp continuous_snd
    into := (fieldMap (interlaceEquiv P) hd).mem
    left := e.right
    right := e.left }
  have sim : Similar (a.map.join (.id (normalField u))) b.map := by
    let L := compIso inv (joinIso (paddingIso l) (paddingIso r))
    have cp := sumProjection (normalContinuous a.left) (normalContinuous u)
    refine ⟨_,_,⟨reverseIso L (normalContinuous d) cp⟩,⟨ht⟩,?_⟩
    intro x v hv
    let F := ((padding l).join (padding r)).comp e.inverse
    change t.act x ((a.map.join (.id (normalField u))).act x
      (F.act x (L.back x ((sum (normalField a.left) (normalField u) x).starProjection v)))) = _
    rw [Submodule.starProjection_eq_self_iff.mpr hv]
    have eq : F.act x (L.back x v) = v := L.right x v hv
    rw [eq]
  refine ⟨b,?_,src,hs,sim,fun aIso => ⟨compIso (compIso inv
    (joinIso (compIso (paddingIso l) aIso) (paddingIso r))) ht⟩⟩
  intro x s r' h₁ h₂
  have sa := finite_supported (A x) (show s ∈ (A x).space by rw [hA]; exact h₁)
  have rb := finite_supported (B x) (show r' ∈ (B x).space by rw [hB,← hu]; exact h₂)
  let p : SumSpace (Euc ℝ P) (Euc ℝ P) := WithLp.toLp 2 (clip P s,clip P r')
  have ep : weave (s,r') = pad (2*P) (interlace P p) := by
    rw [interlace_pad]
    dsimp only [p,WithLp.toLp_fst,WithLp.toLp_snd]
    rw [pad_clip sa,pad_clip rb]
  have hp : p ∈ sum (normalField A) (normalField B) x :=
    ⟨clip_mem A x s (by rw [hA]; exact h₁),clip_mem B x r' (by rw [hB,← hu]; exact h₂)⟩
  rw [ep]
  change pad M (t.act x (g.act x (e.back x (clip (2*P) (pad (2*P) (interlace P p)))))) = _
  rw [clip_pad]
  have he : e.back x (interlace P p) = p := e.left x p hp
  rw [he]
  change pad M (t.act x (WithLp.toLp 2
    (a.map.act x (clip a.N (pad P (clip P s))),clip N (pad P (clip P r'))))) = _
  rw [pad_clip sa,pad_clip rb]
end Adjoin

section FixedJoin
variable {i j : ℕ} {y : X ⟶ Stage U i} {c : X ⟶ Stage U j}
    {z : X ⟶ Stage U (i+j+3)}

/-- Target coordinates for adjoining a fixed bundle. -/
structure Target (U : RealTower) (y : X ⟶ Stage U i) (c : X ⟶ Stage U j)
    (z : X ⟶ Stage U (i+j+3)) where
  L : ℕ
  N : ℕ
  M : ℕ
  left : C(↥|X|,Pl (i+3) L)
  extra : C(↥|X|,Pl (j+3) N)
  right : C(↥|X|,Pl (i+j+3+3) M)
  src : ∀ x, (left x).space = spaceAt (U := U) y x
  mid : ∀ x, (extra x).space = spaceAt (U := U) c x
  dst : ∀ x, (right x).space = spaceAt (U := U) z x
  map : Radial (sum (normalField left) (normalField extra)) (normalField right)
  iso : LinearIdentification map

namespace Target
variable (t : Target U y c z)
def act (x : |X|) (s r : Whitney.Seq) :=
  pad t.M (t.map.act x (WithLp.toLp 2 (clip t.L s,clip t.N r)))

def Joins (a : Pair U y) (b : Pair U z) : Prop :=
  (∀ x s, s ∈ spaceAt (U := U) b.source x ↔
    (fun k => s (2*k)) ∈ spaceAt (U := U) a.source x ∧
    (fun k => s (2*k+1)) ∈ spaceAt (U := U) c x) ∧
  ∀ x s r, s ∈ spaceAt (U := U) a.source x → r ∈ spaceAt (U := U) c x →
    b.act x (weave (s,r)) = t.act x (a.act x s) r

lemma exists_join_linear [X.Finite] (a : Pair U y) : ∃ b, t.Joins a b ∧
    Similar (a.map.join (.id (normalField t.extra))) b.map ∧
    (LinearIdentification a.map → Nonempty (LinearIdentification b.map)) := by
  let d := Pair.repad a a.left t.left a.src t.src
  have e : Same d a := Pair.repad_same a _ _ _ _
  obtain ⟨b,hb,hs,_,sim,iso⟩ := adjoin d t.extra t.mid t.right t.dst t.map t.iso
  have sameMap : Similar a.map d.map := by
    refine ⟨_,_,⟨idIso _⟩,⟨paddingIso (w := a.right) (v := t.left)
      (fun x => (a.dst x).trans (t.src x).symm)⟩,?_⟩
    intro x v hv
    change clip t.L (pad a.M (a.map.act x (clip a.N (pad a.N v)))) = _
    rw [clip_pad]; rfl
  refine ⟨b,⟨hs,?_⟩,(sameMap.add (Similar.refl (.id _))).trans sim,fun ha => iso (compIso (compIso (paddingIso (w := a.left) (v := a.left) (fun _ => rfl)) ha) (paddingIso (w := a.right) (v := t.left) (fun x => (a.dst x).trans (t.src x).symm)))⟩
  intro x s r h k
  rw [hb x s r h (by rw [t.mid]; exact k),← e.2 x s h]
  change _ = pad t.M (t.map.act x (WithLp.toLp 2
    (clip t.L (pad t.L (d.map.act x (clip d.N s))),clip t.N r)))
  rw [clip_pad]

lemma exists_join [X.Finite] (a : Pair U y) : ∃ b, t.Joins a b := by
  obtain ⟨b,hb,_⟩ := t.exists_join_linear a
  exact ⟨b,hb⟩

lemma sumClass {a : Pair U y} {b : Pair U z} (h : t.Joins a b) :
    SumClass (a.source ≫ stageMap U i) (c ≫ stageMap U j) (b.source ≫ stageMap U _) :=
  ⟨i,j,a.source,c,b.source,⟨RelativeMorphism.Homotopy.refl _⟩,
    ⟨RelativeMorphism.Homotopy.refl _⟩,⟨RelativeMorphism.Homotopy.refl _⟩,h.1⟩

lemma same {a a' : Pair U y} {b b' : Pair U z} (h : t.Joins a b) (k : t.Joins a' b')
    (e : Same a a') : Same b b' := by
  constructor
  · apply stage_ext
    intro x
    ext s
    rw [h.1,k.1,e.1]
  · intro x s hs
    obtain ⟨l,r⟩ := (h.1 x s).mp hs
    have l' := l
    rw [e.1] at l'
    have eq : weave ((fun i => s (2*i)),fun i => s (2*i+1)) = s :=
      seq_ext (weave_even _ _) (weave_odd _ _)
    rw [← eq,h.2 _ _ _ l r,k.2 _ _ _ l' r,e.2 x _ l]

def prismTarget : Target U (fst X Δ[1] ≫ y) (fst X Δ[1] ≫ c) (fst X Δ[1] ≫ z) :=
  let p := (SSet.toTop.map (fst X Δ[1])).hom
  { L := t.L
    N := t.N
    M := t.M
    left := t.left.comp p
    extra := t.extra.comp p
    right := t.right.comp p
    src := fun x => (t.src (p x)).trans (space_pre _ _).symm
    mid := fun x => (t.mid (p x)).trans (space_pre _ _).symm
    dst := fun x => (t.dst (p x)).trans (space_pre _ _).symm
    map := pull p t.map
    iso := {
      linear := fun x => t.iso.linear (p x)
      back := fun x => t.iso.back (p x)
      continuous := t.iso.continuous.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd)
      into := fun x => t.iso.into (p x)
      left := fun x => t.iso.left (p x)
      right := fun x => t.iso.right (p x) } }

lemma boundary {a : Pair U y} {b : Pair U z} (h : t.Joins a b)
    {d : Pair U (fst X Δ[1] ≫ y)} {g : Pair U (fst X Δ[1] ≫ z)}
    (k : t.prismTarget.Joins d g) (u : X ⟶ X ⊗ Δ[1]) (hu : u ≫ fst X Δ[1] = 𝟙 X)
    (e : Boundary d u a) : Boundary g u b := by
  have p (x : |X|) : SSet.toTop.map (fst X Δ[1]) (SSet.toTop.map u x) = x := by
    rw [← TopCat.comp_app,← Functor.map_comp,hu,CategoryTheory.Functor.map_id]; rfl
  constructor
  · apply stage_ext
    intro x
    ext s
    rw [space_pre,k.1,h.1,← space_pre (v := d.source) u x,e.1,space_pre,p]
  · intro x s hs
    obtain ⟨l,r⟩ := (h.1 x s).mp hs
    have l' := l
    rw [← e.1,space_pre] at l'
    have r' : (fun i => s (2*i+1)) ∈ spaceAt (U := U) (fst X Δ[1] ≫ c)
        (SSet.toTop.map u x) := by rw [space_pre,p]; exact r
    have eq : weave ((fun i => s (2*i)),fun i => s (2*i+1)) = s :=
      seq_ext (weave_even _ _) (weave_odd _ _)
    rw [← eq,h.2 _ _ _ l r,k.2 _ _ _ l' r',e.2 x _ l]
    exact congrArg (fun w => t.act w (a.act x (fun i => s (2*i))) (fun i => s (2*i+1))) (p x)

lemma concordance [X.Finite] {a a' : Pair U y} {b b' : Pair U z}
    (h : t.Joins a b) (k : t.Joins a' b')
    (d : Pair U (fst X Δ[1] ≫ y)) (l : Boundary d ι₀ a) (r : Boundary d ι₁ a') :
    ∃ g : Pair U (fst X Δ[1] ≫ z), Boundary g ι₀ b ∧ Boundary g ι₁ b' := by
  obtain ⟨g,hg⟩ := t.prismTarget.exists_join d
  exact ⟨g,t.boundary h hg _ (ι₀_fst X) l,t.boundary k hg _ (ι₁_fst X) r⟩
end Target
end FixedJoin

section Permute
open Stable.UnitSphere
def permute (pm : Equiv.Perm ℕ) : Whitney.Seq →ₗ[ℝ] Whitney.Seq where
  toFun s := s ∘ pm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma permute_inv (pm : Equiv.Perm ℕ) (s : Whitney.Seq) :
    permute pm.symm (permute pm s) = s := by
  funext i
  exact congrArg s (pm.apply_symm_apply i)

variable {N M : ℕ} {w : C(↥|X|,Pl (n+3) N)} {u : C(↥|X|,Pl (n+3) M)}
  (pm : Equiv.Perm ℕ)

def permMap (k : ∀ x s, s ∈ (w x).space ↔ permute pm s ∈ (u x).space) :
    Radial (normalField w) (normalField u) where
  act _ v := clip M (permute pm (pad N v))
  mem x v hv := clip_mem u x _ ((k x _).mp hv)
  length x v hv := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← pad_square,← pad_square,
      pad_clip (finite_supported (u x) ((k x _).mp hv))]
    exact pm.tsum_eq (fun i => (pad N v i)^2)
  scale _ _ _ _ _ := by rw [map_smul,map_smul,map_smul]
  cont := (((clip M).comp ((permute pm).comp (pad N))).continuous_of_finiteDimensional.comp
    continuous_snd).continuousOn

def permIso (k : ∀ x s, s ∈ (w x).space ↔ permute pm s ∈ (u x).space) :
    LinearIdentification (permMap pm k) := by
  have p (x) (v : Euc ℝ M) (hv : v ∈ normalField u x) :
      permute pm.symm (pad M v) ∈ (w x).space := by
    rw [k,show permute pm (permute pm.symm (pad M v)) = pad M v from permute_inv pm.symm _]
    exact hv
  exact {
    linear := by intros; simp only [permMap,map_add,map_smul]
    back := fun _ v => clip N (permute pm.symm (pad M v))
    continuous := ((clip N).comp ((permute pm.symm).comp (pad M))).continuous_of_finiteDimensional.comp
      continuous_snd
    into := fun x v hv => clip_mem w x _ (p x v hv)
    left := by
      intro x v hv
      change clip N (permute pm.symm (pad M (clip M (permute pm (pad N v))))) = v
      rw [pad_clip (finite_supported (u x) ((k x _).mp hv)),permute_inv,clip_pad]
    right := by
      intro x v hv
      change clip M (permute pm (pad N (clip N (permute pm.symm (pad M v))))) = v
      rw [pad_clip (finite_supported (w x) (p x v hv)),
        show permute pm (permute pm.symm (pad M v)) = pad M v from permute_inv pm.symm _,clip_pad] }

lemma permute_eq [X.Finite] (h : m ≤ n) (a b : Pair U (later U v h))
    (k : ∀ x s, s ∈ spaceAt (U := U) a.source x ↔ permute pm s ∈ spaceAt (U := U) b.source x)
    (e : ∀ x s, s ∈ spaceAt (U := U) a.source x → b.act x (permute pm s) = a.act x s) :
    (Quot.mk Step (⟨n,h,a⟩ : Rep U v)) = Quot.mk Step ⟨n,h,b⟩ := by
  have d (x) (s) : s ∈ (a.left x).space ↔ permute pm s ∈ (b.left x).space := by
    rw [a.src,b.src,k]
  refine isometry_eq h a b (permIso pm d) ?_
  intro x v hv
  have r := e x (pad a.N v) (by rw [← a.src]; exact hv)
  unfold Pair.act at r
  rw [clip_pad] at r
  exact r

def frontSwap : Equiv.Perm ℕ :=
  let f (i : ℕ) := if i = 0 then 0 else if i % 2 = 1 then i+1 else i-1
  have h : Function.Involutive f := by
    intro i
    unfold f
    split_ifs <;> first | contradiction | omega
  ⟨f,f,h,h⟩

open Support.UnitSphereGeometry (tail)
local notation "cons" => Support.UnitSphereGeometry.join
lemma frontSwap_weave (s r : Whitney.Seq) (t : ℝ) :
    permute frontSwap (cons t (weave (s,r))) = weave (cons t s,r) := by
  apply seq_ext
  · rintro (_|i)
    · rw [weave_even]; rfl
    rw [weave_even]
    change cons t (weave (s,r)) (frontSwap (2*(i+1))) = s i
    rw [show frontSwap (2*(i+1)) = 2*i+1 by simp [frontSwap] <;> omega]
    exact weave_even _ _ _
  · intro i
    rw [weave_odd]
    change cons t (weave (s,r)) (frontSwap (2*i+1)) = r i
    rw [show frontSwap (2*i+1) = 2*i+1+1 by simp [frontSwap] <;> omega]
    exact weave_odd _ _ _
end Permute

section Stabilize
open Support.UnitSphereGeometry (tail)
local notation "cons" => Support.UnitSphereGeometry.join
variable {i j : ℕ} {y : X ⟶ Stage U i} {c : X ⟶ Stage U j}
    {z : X ⟶ Stage U (i+j+3)}

lemma weave_split (s : Whitney.Seq) :
    weave ((fun i => s (2*i)),fun i => s (2*i+1)) = s :=
  seq_ext (weave_even _ _) (weave_odd _ _)

lemma Target.weave_mem {t : Target U y c z} {a : Pair U y} {b : Pair U z}
    (d : t.Joins a b) (x) (s r : Whitney.Seq) :
    weave (s,r) ∈ spaceAt (U := U) b.source x ↔
      s ∈ spaceAt (U := U) a.source x ∧ r ∈ spaceAt (U := U) c x := by
  rw [d.1]
  simp only [weave_even,weave_odd]

def AddsLine {y' : X ⟶ Stage U (i+1)} (a : Pair U y) (b : Pair U y') : Prop :=
  (∀ x s, s ∈ spaceAt (U := U) b.source x ↔ tail s ∈ spaceAt (U := U) a.source x) ∧
  ∀ x s, s ∈ spaceAt (U := U) b.source x → b.act x s = cons (s 0) (a.act x (tail s))

lemma suspends_line (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    (h : m ≤ n) (a : Pair U (later U v h)) (b : Pair U (later U v (Nat.le_succ_of_le h)))
    (e : Suspends (⟨n,h,a⟩ : Rep U v) ⟨n+1,_,b⟩) : AddsLine a b := by
  have k : b.source = a.source ≫ nextMap (vectorStages U) n := eq_of_heq e.2.1
  refine ⟨fun x s => ?_,?_⟩
  · rw [k]; exact next_mem hu _ x s
  · intro x s hs
    funext j
    cases j with
    | zero => exact (e.2.2 x s hs).1
    | succ j => exact (e.2.2 x s hs).2 j

lemma stabilize_join [X.Finite] {y' : X ⟶ Stage U (i+1)}
    (h : m ≤ i+j+3+1)
    (a : Pair U y) (a' : Pair U y') (b : Pair U z)
    (b' d : Pair U (later U v h))
    (t : Target U y c z)
    (k : t.Joins a b) (l : AddsLine a a') (r : AddsLine b b')
    (hd : ∀ x s w, weave (s,w) ∈ spaceAt (U := U) d.source x ↔
      s ∈ spaceAt (U := U) a'.source x ∧ w ∈ spaceAt (U := U) c x)
    (ed : ∀ x s w, s ∈ spaceAt (U := U) a'.source x → w ∈ spaceAt (U := U) c x →
      d.act x (weave (s,w)) = cons (a'.act x s 0) (t.act x (tail (a'.act x s)) w)) :
    (Quot.mk Step (⟨_,h,b'⟩ : Rep U v)) = Quot.mk Step ⟨_,h,d⟩ := by
  have splitSeq (s : Whitney.Seq) : ∃ α u w, s = cons α (weave (u,w)) := by
    refine ⟨s 0,fun i => tail s (2*i),fun i => tail s (2*i+1),?_⟩
    rw [weave_split]
    funext i
    cases i <;> rfl
  apply permute_eq frontSwap h
  · intro x s
    obtain ⟨α,u,w,rfl⟩ := splitSeq s
    rw [r.1,frontSwap_weave,hd,l.1]
    exact Target.weave_mem k x u w
  · intro x s hs
    obtain ⟨α,u,w,rfl⟩ := splitSeq s
    obtain ⟨hu,hw⟩ := (Target.weave_mem k x u w).mp ((r.1 x _).mp hs)
    have hu' : cons α u ∈ spaceAt (U := U) a'.source x := (l.1 _ _).mpr hu
    rw [frontSwap_weave,ed _ _ _ hu' hw,l.2 _ _ hu',r.2 _ _ hs]
    exact congrArg (cons α) (k.2 x u w hu hw).symm
end Stabilize

section ExtendTarget
open Support.UnitSphereGeometry (tail)
local notation "cons" => Support.UnitSphereGeometry.join
open WithLp

def consIso {k M N : ℕ} {w : C(↥|X|,Pl (m+3) N)} {d : C(↥|X|,Pl (k+3) M)}
    (hd : ∀ x z, z ∈ (d x).space ↔ tail z ∈ (w x).space) :
    LinearIdentification (lineIso hd).inverse where
  linear x u v c := by
    change consMap M N (u + c • v) = _
    rw [map_add,map_smul]; rfl
  back _ := unconsMap M N
  continuous := (unconsMap M N).continuous_of_finiteDimensional.comp continuous_snd
  into := (lineMap hd).mem
  left := (lineIso hd).right
  right := (lineIso hd).left

variable {i j : ℕ} {y : X ⟶ Stage U i} {c : X ⟶ Stage U j} {z : X ⟶ Stage U (i+j+3)}
    {y' : X ⟶ Stage U (i+1)} {z' : X ⟶ Stage U (i+1+j+3)}

def Target.Extends (t : Target U y c z) (s : Target U y' c z') : Prop :=
  ∀ x u w, u ∈ spaceAt (U := U) y' x → w ∈ spaceAt (U := U) c x →
    s.act x u w = cons (u 0) (t.act x (tail u) w)

lemma Target.extend [X.Finite] (t : Target U y c z)
    (l : ∀ x u, u ∈ spaceAt (U := U) y' x ↔ tail u ∈ spaceAt (U := U) y x)
    (r : ∀ x u, u ∈ spaceAt (U := U) z' x ↔ tail u ∈ spaceAt (U := U) z x) :
    ∃ s : Target U y' c z', t.Extends s := by
  obtain ⟨L,hL⟩ := finiteSupport (U := U) y'
  obtain ⟨M,hM⟩ := finiteSupport (U := U) z'
  obtain ⟨A,hA⟩ := hL L le_rfl
  obtain ⟨D,hD⟩ := hM M le_rfl
  have a (x) (u) : u ∈ (A x).space ↔ tail u ∈ (t.left x).space := by rw [hA,t.src,l]
  have d (x) (u) : u ∈ (D x).space ↔ tail u ∈ (t.right x).space := by rw [hD,t.dst,r]
  let e := compIso (compIso (joinIso (lineIso a) (idIso (normalField t.extra)))
    (assocIso _ _ _)) (compIso (joinIso (idIso (full ↥|X| ℝ)) t.iso) (consIso d))
  refine ⟨⟨L,t.N,M,A,t.extra,D,hA,t.mid,hD,_,e⟩,?_⟩
  intro x u w hu hw
  change pad M (consMap M t.M (toLp 2 (pad L (clip L u) 0,
    t.map.act x (toLp 2 (clip t.L (tail (pad L (clip L u))),clip t.N w))))) = _
  rw [pad_clip (finite_supported (A x) (by rw [hA]; exact hu)),cons_pad d x]
  · rfl
  · exact ⟨trivial,t.map.mem _ _ ⟨clip_mem t.left x _ ((a x u).mp (by rw [hA]; exact hu)),
      clip_mem t.extra x w (by rw [t.mid]; exact hw)⟩⟩
end ExtendTarget

section Series
variable {j : ℕ} {c : X ⟶ Stage U j}

lemma later_tail (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    (q : X ⟶ Stage U n) {i k : ℕ} (h : n ≤ i) (l : n ≤ k) (e : k = i+1)
    (x) (s) : s ∈ spaceAt (U := U) (later U q l) x ↔
      Support.UnitSphereGeometry.tail s ∈ spaceAt (U := U) (later U q h) x := by
  subst k
  rw [later_succ U q h]
  exact next_mem hu _ _ _

abbrev AtRank (v : X ⟶ Stage U m) (c : X ⟶ Stage U j) (q : X ⟶ Stage U n)
    (l : n ≤ m+j+3) (i : ℕ) (h : m ≤ i) :=
  Target U (later U v h) c (later U q (show n ≤ i+j+3 by omega))

structure Series (U : RealTower) (v : X ⟶ Stage U m) (c : X ⟶ Stage U j) (q : X ⟶ Stage U n)
    (l : n ≤ m+j+3) where
  atRank : ∀ {i : ℕ} (h : m ≤ i), AtRank (U := U) v c q l i h
  compat : ∀ {i : ℕ} (h : m ≤ i), (atRank h).Extends (atRank (Nat.le_succ_of_le h))

lemma series_exists [X.Finite] (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    (l : n ≤ m+j+3) (t : AtRank (U := U) v c q l m le_rfl) :
    ∃ s : Series U v c q l, s.atRank le_rfl = t := by
  have step {i} (h : m ≤ i) (a : AtRank (U := U) v c q l i h) :
      ∃ b : AtRank (U := U) v c q l (i+1) (Nat.le_succ_of_le h), a.Extends b :=
    a.extend (later_tail hu v h _ rfl) (later_tail hu q _ _ (by omega))
  let f : ∀ ⦃i⦄ (h : m ≤ i), AtRank (U := U) v c q l i h →
      AtRank (U := U) v c q l (i+1) (Nat.le_succ_of_le h) :=
    fun _ h a => (step h a).choose
  refine ⟨⟨fun h => Nat.leRec (motive := AtRank (U := U) v c q l) t f h,?_⟩,?_⟩
  · intro i h
    rw [Nat.leRec_succ _ _ h]
    exact (step h _).choose_spec
  · exact Nat.leRec_self (motive := AtRank (U := U) v c q l) t f
end Series

section Push
open Support.UnitSphereGeometry (tail)
local notation "cons" => Support.UnitSphereGeometry.join
variable {j : ℕ} {c : X ⟶ Stage U j} {l : n ≤ m+j+3}

lemma Pair.act_mem {i : ℕ} {y : X ⟶ Stage U i} (a : Pair U y) (x) (s)
    (h : s ∈ spaceAt (U := U) a.source x) : a.act x s ∈ spaceAt (U := U) y x := by
  rw [← a.dst]
  exact a.map.mem x _ (clip_mem a.left x s (by rw [a.src]; exact h))

lemma cast_stable [X.Finite] {i : ℕ} {y : X ⟶ Stage U i} {y' : X ⟶ Stage U (i+1)}
    {z : X ⟶ Stage U (i+j+3)}
    (h : m ≤ i+j+3+1)
    (a : Pair U y) (a' : Pair U y') (b : Pair U z)
    (b' : Pair U (later U v h)) (t : Target U y c z)
    (k : t.Joins a b) (la : AddsLine a a') (lb : AddsLine b b')
    {r : ℕ} (hr : m ≤ r) (er : r = i+j+3+1) (d : Pair U (later U v hr))
    (hd : ∀ x s w, weave (s,w) ∈ spaceAt (U := U) d.source x ↔
      s ∈ spaceAt (U := U) a'.source x ∧ w ∈ spaceAt (U := U) c x)
    (ed : ∀ x s w, s ∈ spaceAt (U := U) a'.source x → w ∈ spaceAt (U := U) c x →
      d.act x (weave (s,w)) = cons (a'.act x s 0) (t.act x (tail (a'.act x s)) w)) :
    (Quot.mk Step (⟨_,h,b'⟩ : Rep U v)) = Quot.mk Step ⟨_,hr,d⟩ := by
  subst r
  exact stabilize_join h a a' b b' d t k la lb hd ed

lemma represent_suspension [X.Finite] (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    {i : ℕ} (h : m ≤ i) (a : Pair U (later U v h)) :
    ∃ b : Pair U (later U v (Nat.le_succ_of_le h)), AddsLine a b ∧
      (Quot.mk Step (⟨_,h,a⟩ : Rep U v)) = Quot.mk Step ⟨_,Nat.le_succ_of_le h,b⟩ := by
  obtain ⟨⟨r,hr,b⟩,k⟩ := suspension_exists hu (⟨_,h,a⟩ : Rep U v)
  have e : r = i+1 := k.1
  subst r
  exact ⟨b,suspends_line hu h a b k,Quot.sound (Or.inr k)⟩

namespace Series
variable [X.Finite] (t : Series U v c q l)

def push (r : Rep U v) : Rep U q :=
  ⟨r.rank+j+3,by have := r.le; omega,((t.atRank r.le).exists_join r.data).choose⟩

lemma push_sum (r : Rep U v) :
    SumClass r.vector (c ≫ stageMap U j) (t.push r).vector :=
  (t.atRank r.le).sumClass ((t.atRank r.le).exists_join r.data).choose_spec

lemma push_suspends (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    {r s : Rep U v} (e : Suspends r s) :
    Quot.mk Step (t.push r) = Quot.mk Step (t.push s) := by
  rcases r with ⟨i,h,a⟩
  rcases s with ⟨k,hk,a'⟩
  have eq : k = i+1 := e.1
  subst k
  let b := ((t.atRank h).exists_join a).choose
  let d := ((t.atRank hk).exists_join a').choose
  have hb : (t.atRank h).Joins a b := ((t.atRank h).exists_join a).choose_spec
  have hd : (t.atRank hk).Joins a' d := ((t.atRank hk).exists_join a').choose_spec
  have hi : n ≤ i+j+3 := by omega
  obtain ⟨b',lb,E⟩ := represent_suspension (v := q) hu hi b
  refine E.trans (cast_stable _ a a' b b' _ hb (suspends_line hu h a a' e) lb
    (show n ≤ i+1+j+3 by omega) (by omega) d (Target.weave_mem hd) ?_)
  intro x s w hs hw
  rw [hd.2 x s w hs hw]
  exact t.compat h x _ w (Pair.act_mem a' x s hs) hw

lemma push_step (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    (r s : Rep U v) (e : Step r s) : Quot.mk Step (t.push r) = Quot.mk Step (t.push s) := by
  rcases e with ⟨i,h,a,b,rfl,rfl,e⟩ | e
  · have ha := ((t.atRank h).exists_join a).choose_spec
    have hb := ((t.atRank h).exists_join b).choose_spec
    apply Quot.sound
    refine Or.inl ⟨i+j+3,by omega,_,_,rfl,rfl,?_⟩
    rcases e with e | ⟨d,l₀,l₁⟩
    · exact Or.inl ((t.atRank h).same ha hb e)
    · exact Or.inr ((t.atRank h).concordance ha hb d l₀ l₁)
  · exact t.push_suspends hu e
end Series
end Push

lemma Series.push_point [X.Finite] {j : ℕ} {c : X ⟶ Stage U j} {l : n ≤ m+j+3}
    (t : Series U v c q l) (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    (r : Rep U v) (hr : IsIdentity (Quot.mk Step r)) :
    IsIdentity (Quot.mk Step (t.push r)) := by
  obtain ⟨L,hL⟩ := finiteSupport (U := U) (later U v le_rfl)
  obtain ⟨w,hw⟩ := hL L le_rfl
  let a := diagonal (U := U) _ w hw
  let s : Rep U v := ⟨m,le_rfl,a⟩
  have e : Quot.mk Step r = Quot.mk Step s :=
    ((isIdentity_iff _).mp hr).trans ((isIdentity_iff _).mp (diagonal_identity hu le_rfl w hw)).symm
  have eq : Quot.mk Step (t.push r) = Quot.mk Step (t.push s) :=
    congrArg (Quot.lift (fun p => Quot.mk Step (t.push p)) (t.push_step hu)) e
  rw [eq]
  let u := t.atRank (le_refl m)
  obtain ⟨b,hb,_,k⟩ := u.exists_join_linear a
  obtain ⟨eb⟩ := k (idIso _)
  have same := u.same (u.exists_join a).choose_spec hb (show Same a a from ⟨rfl,fun _ _ _ => rfl⟩)
  have e' : Quot.mk Step (t.push s) = Quot.mk Step (⟨m+j+3,l,b⟩ : Rep U q) :=
    Quot.sound (Or.inl ⟨m+j+3,l,_,_,rfl,rfl,Or.inl same⟩)
  rw [e']
  exact linear_isIdentity hu l b eb

section Forward
variable {N M : ℕ} {a : X ⟶ BO U} {p : Δ[0] ⟶ BO U}

def ontoPlane (T : Submodule ℝ (Euc ℝ M)) (e : Euc ℝ N ≃ₗᵢ[ℝ] T) :
    Radial (full ↥|X| (Euc ℝ N)) (fun _ => T) where
  act _ u := e u
  mem _ u _ := (e u).property
  length _ u _ := e.norm_map u
  scale _ u _ r _ := congrArg Subtype.val (e.map_smul r u)
  cont := (continuous_subtype_val.comp (e.continuous.comp continuous_snd)).continuousOn

def ontoPlaneIso (T : Submodule ℝ (Euc ℝ M)) (e : Euc ℝ N ≃ₗᵢ[ℝ] T) :
    LinearIdentification (ontoPlane (X := X) T e) where
  linear x u v r := congrArg Subtype.val (show e (u+r • v) = e u + r • e v by rw [map_add,map_smul])
  back _ u := e.symm (T.orthogonalProjectionOnto u)
  continuous := e.symm.continuous.comp (T.orthogonalProjectionOnto.continuous.comp continuous_snd)
  into _ _ _ := trivial
  left x u _ := by
    change e.symm (T.orthogonalProjectionOnto (e u).val) = u
    rw [show T.orthogonalProjectionOnto (e u).val = e u from Subtype.ext
      (Submodule.starProjection_eq_self_iff.mpr (e u).property),e.symm_apply_apply]
  right x u h := by
    change (e (e.symm (T.orthogonalProjectionOnto u))).val = u
    rw [e.apply_symm_apply]
    exact Submodule.starProjection_eq_self_iff.mpr h

def Setup.zero (s : Setup U a p) : X ⟶ Stage U (s.i+s.j+3) :=
  stdSimplex.isTerminalObj₀.from X ≫ s.point

lemma Setup.exactZero (s : Setup U a p) :
    s.zero ≫ stageMap U _ = stdSimplex.isTerminalObj₀.from X ≫ p := by
  unfold Setup.zero
  rw [Category.assoc,s.exactPoint]

lemma Setup.auxiliary (s : Setup U a p) :
    ∃ u : C(↥|X|,Pl (s.j+3) (s.i+s.j+3+3)),
      normalField u = perp (normalField s.field) ∧
      ∀ x, (u x).space = spaceAt (U := U) s.comp x := by
  have h (x : |X|) : Module.finrank ℝ (perp (normalField s.field) x) = s.j+3 := by
    have d := (normalField s.field x).finrank_add_finrank_orthogonal
    rw [fieldRank,finrank_euclideanSpace_fin] at d
    unfold perp
    omega
  obtain ⟨u,hu⟩ := finitePlanes (X := X) (m := s.j) _
    (perpContinuous (normalContinuous s.field)) h
  refine ⟨u,funext hu,fun x => ?_⟩
  rw [s.dst]
  exact (section_map (finite_supported (u x))).symm.trans
    (congrArg (fun T => Submodule.map (pad _) T) (hu x))

lemma Setup.forward (s : Setup U a p) : Nonempty (Target U s.ref s.comp s.zero) := by
  obtain ⟨u,hu,hs⟩ := s.auxiliary
  obtain ⟨K,hK⟩ := finiteSupport (U := U) s.point
  obtain ⟨d,hd⟩ := hK K le_rfl
  let w : C(↥|X|,Pl (s.i+s.j+3+3) K) := ContinuousMap.const _ (d default)
  have hw (x : |X|) : (w x).space = spaceAt (U := U) s.zero x := by
    unfold Setup.zero
    rw [space_pre,← hd,Subsingleton.elim (SSet.toTop.map (stdSimplex.isTerminalObj₀.from X) x) default]
    rfl
  let T := normalField d default
  let e : Euc ℝ (s.i+s.j+3+3) ≃ₗᵢ[ℝ] T :=
    ((stdOrthonormalBasis ℝ T).reindex (finCongr (fieldRank d default))).repr.symm
  suffices ∃ f : Radial (sum (normalField s.field) (normalField u)) (normalField w),
      Nonempty (LinearIdentification f) by
    obtain ⟨f,⟨hf⟩⟩ := this
    exact ⟨⟨_,_,_,s.field,u,w,s.src,hs,hw,f,hf⟩⟩
  rw [hu]
  exact ⟨_,⟨compIso (trivialization (normalContinuous s.field)) (ontoPlaneIso (X := X) T e)⟩⟩
end Forward

lemma forward_difference [X.Finite] (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    (a : X ⟶ BO U) (p : Δ[0] ⟶ BO U) :
    let z := stdSimplex.isTerminalObj₀.from X ≫ p
    ∃ (m n : ℕ) (v : X ⟶ Stage U m) (q : X ⟶ Stage U n) (η : X ⟶ BO U),
      v ≫ stageMap U m = a ∧ q ≫ stageMap U n = z ∧ SumClass a η z ∧
      ∃ f : Classes U v → Classes U q,
        (∀ x, IsIdentity x → IsIdentity (f x)) ∧
        ∀ x b c, HasVector x b → HasVector (f x) c → SumClass b η c := by
  obtain ⟨s⟩ := setup a p
  obtain ⟨t⟩ := s.forward
  have h : Nonempty (AtRank (U := U) s.ref s.comp s.zero le_rfl s.i le_rfl) := by
    unfold AtRank
    rw [later_self,later_self]
    exact ⟨t⟩
  obtain ⟨u,_⟩ := series_exists hu le_rfl h.some
  obtain ⟨f,ef,hf⟩ := descend _ u.push (u.push_step hu) u.push_sum
  refine ⟨_,_,s.ref,s.zero,_,s.exactRef,s.exactZero,s.trivial,f,?_,hf⟩
  intro x
  induction x using Quot.ind with
  | _ r => rw [ef]; exact u.push_point hu r

section Restore
open WithLp
variable {N M : ℕ} {a : X ⟶ BO U} {p : Δ[0] ⟶ BO U}

def fromPlaneIso (T : Submodule ℝ (Euc ℝ M)) (e : Euc ℝ N ≃ₗᵢ[ℝ] T) :
    LinearIdentification (ontoPlaneIso (X := X) T e).inverse where
  linear x u v r := by
    change e.symm (T.orthogonalProjectionOnto (u + r • v)) = _
    rw [map_add,map_smul,map_add,map_smul]; rfl
  back _ u := e u
  continuous := continuous_subtype_val.comp (e.continuous.comp continuous_snd)
  into := (ontoPlane (X := X) T e).mem
  left := (ontoPlaneIso (X := X) T e).right
  right := (ontoPlaneIso (X := X) T e).left

def stack (N M : ℕ) : SumSpace (Euc ℝ N) (Euc ℝ M) ≃ₗᵢ[ℝ] Euc ℝ (N+M) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℝ))).symm

lemma stack_head (v : SumSpace (Euc ℝ N) (Euc ℝ M)) (i : ℕ) (h : i < N) :
    pad (N+M) (stack N M v) i = v.fst ⟨i,h⟩ := by
  change (if k : i < N+M then stack N M v ⟨i,k⟩ else 0) = _
  rw [dite_eq_left (by omega)]
  exact congrArg (fun w : SumSpace (Euc ℝ N) (Euc ℝ M) => w.fst ⟨i,h⟩)
    ((stack N M).symm_apply_apply v)

lemma blocks_tail (v : SumSpace (Euc ℝ N) (Euc ℝ M)) :
    (fun i => pad (N+M) (stack N M v) (i+N)) = pad M v.snd := by
  funext i
  by_cases h : i < M
  · rw [Nat.add_comm i N]
    change (if k : N+i < N+M then stack N M v ⟨N+i,k⟩ else 0) =
      (if k : i < M then v.snd ⟨i,k⟩ else 0)
    rw [dite_eq_left (by omega),dite_eq_left h]
    exact congrArg (fun w : SumSpace (Euc ℝ N) (Euc ℝ M) => w.snd ⟨i,h⟩)
      ((stack N M).symm_apply_apply v)
  · rw [pad_mem _ _ (by omega),pad_mem _ _ (by omega)]

lemma lineBlock (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    (w : C(↥|X|,Pl (m+3) M)) (hw : ∀ x, (w x).space = spaceAt (U := U) v x)
    (l : m ≤ n) (e : n = m+N) :
    ∃ d : C(↥|X|,Pl (n+3) (N+M)),
      (∀ x, normalField d x = (sum (full ↥|X| (Euc ℝ N)) (normalField w) x).map
        (stack N M).toLinearEquiv.toLinearMap) ∧
      ∀ x, (d x).space = spaceAt (U := U) (later U v l) x := by
  subst n
  have cp : ContinuousProjection (full ↥|X| (Euc ℝ N)) := by
    refine (continuous_snd : Continuous (fun p : ↥|X| × Euc ℝ N => p.2)).congr ?_
    exact fun p => (Submodule.starProjection_eq_self_iff.mpr (show p.2 ∈ (⊤ : Submodule ℝ (Euc ℝ N)) from True.intro)).symm
  have hr (x : |X|) : Module.finrank ℝ (sum (full ↥|X| (Euc ℝ N)) (normalField w) x) =
      m+N+3 := by
    rw [sumRank,fieldRank]
    unfold full
    rw [finrank_top,finrank_euclideanSpace_fin]
    omega
  obtain ⟨d,hd⟩ := realizeField (m := m+N) _ (sumProjection cp (normalContinuous w)) hr (stack N M)
  refine ⟨d,hd,fun x => ?_⟩
  have : FiniteDimensional ℝ (spaceAt (U := U) (later U v l) x) := plane_finite (adj (X := PlaneSpace (m+N)) (later U v l) x).down
  refine Submodule.eq_of_le_of_finrank_eq ?_ (by unfold spaceAt; rw [plane_rank,plane_rank])
  rw [← section_map (finite_supported (d x))]
  change (normalField d x).map (pad _) ≤ _
  rw [hd]
  rintro _ ⟨_,⟨u,hu',rfl⟩,rfl⟩
  change pad (N+M) (stack N M u) ∈ spaceAt (U := U) (later U v l) x
  rw [later_mem hu v N,blocks_tail,← hw]
  exact hu'.2

lemma Setup.backward (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U) (s : Setup U a p) :
    Nonempty (Target U s.zero s.ref (later U s.ref
      (show s.i ≤ s.i+s.j+3+s.i+3 by omega))) := by
  obtain ⟨K,hK⟩ := finiteSupport (U := U) s.point
  obtain ⟨d,hd⟩ := hK K le_rfl
  let w : C(↥|X|,Pl (s.i+s.j+3+3) K) := ContinuousMap.const _ (d default)
  have hw (x : |X|) : (w x).space = spaceAt (U := U) s.zero x := by
    unfold Setup.zero
    rw [space_pre,← hd,Subsingleton.elim (SSet.toTop.map (stdSimplex.isTerminalObj₀.from X) x) default]
    rfl
  let T := normalField d default
  let e : Euc ℝ (s.i+s.j+3+3) ≃ₗᵢ[ℝ] T :=
    ((stdOrthonormalBasis ℝ T).reindex (finCongr (fieldRank d default))).repr.symm
  obtain ⟨u,h₁,h₂⟩ := lineBlock (N := s.i+s.j+3+3) hu s.field s.src
    (show s.i ≤ s.i+s.j+3+s.i+3 by omega) (by omega)
  exact ⟨⟨_,_,_,w,s.field,u,hw,s.src,h₂,_,
    compIso (joinIso (fromPlaneIso (X := X) T e) (idIso (normalField s.field)))
      (fieldIso (stack _ _) h₁)⟩⟩
end Restore

lemma Series.descends [X.Finite] {j : ℕ} {c : X ⟶ Stage U j} {l : n ≤ m+j+3}
    (t : Series U v c q l) (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U) :
    ∃ f : Classes U v → Classes U q, (∀ r, f (Quot.mk Step r) = Quot.mk Step (t.push r)) ∧
      (∀ x, IsIdentity x → IsIdentity (f x)) ∧
      ∀ x b d, HasVector x b → HasVector (f x) d → SumClass b (c ≫ stageMap U j) d := by
  obtain ⟨f,ef,hf⟩ := descend _ t.push (t.push_step hu) t.push_sum
  refine ⟨f,ef,?_,hf⟩
  intro x
  induction x using Quot.ind with
  | _ r => rw [ef]; exact t.push_point hu r

lemma Setup.both [X.Finite] {a : X ⟶ BO U} {p : Δ[0] ⟶ BO U}
    (s : Setup U a p) (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U) :
    ∃ (f : Classes U s.ref → Classes U s.zero) (g : Classes U s.zero → Classes U s.ref),
      (∀ x, IsIdentity x → IsIdentity (f x)) ∧
      (∀ y, IsIdentity y → IsIdentity (g y)) ∧
      (∀ x b d, HasVector x b → HasVector (f x) d → SumClass b (s.comp ≫ stageMap U _) d) ∧
      (∀ y d b, HasVector y d → HasVector (g y) b → SumClass d a b) := by
  have h : Nonempty (AtRank (U := U) s.ref s.comp s.zero le_rfl s.i le_rfl) := by
    unfold AtRank
    rw [later_self,later_self]
    exact s.forward
  have l : s.i ≤ s.i+s.j+3+s.i+3 := by omega
  have k : Nonempty (AtRank (U := U) s.zero s.ref s.ref l _ le_rfl) := by
    unfold AtRank
    rw [later_self]
    exact s.backward hu
  obtain ⟨u,_⟩ := series_exists hu le_rfl h.some
  obtain ⟨w,_⟩ := series_exists hu l k.some
  obtain ⟨f,_,fp,fs⟩ := u.descends hu
  obtain ⟨g,_,gp,gs⟩ := w.descends hu
  rw [s.exactRef] at gs
  exact ⟨f,g,fp,gp,fs,gs⟩

lemma Same.similar {a b : Pair U q} (e : Same a b) : Similar a.map b.map := by
  have l (x) : (a.left x).space = (b.left x).space := by rw [a.src,b.src,e.1]
  have r (x) := (a.dst x).trans (b.dst x).symm
  refine ⟨_,_,⟨paddingIso l⟩,⟨paddingIso r⟩,?_⟩
  intro x v hv
  have h := e.2 x (pad a.N v) (by rw [← a.src]; exact hv)
  unfold Pair.act at h
  rw [clip_pad] at h
  change b.map.act x (clip b.N (pad a.N v)) = clip b.M (pad a.M (a.map.act x v))
  rw [h,clip_pad]

lemma Series.push_similar [X.Finite] {j : ℕ} {c : X ⟶ Stage U j} {l : n ≤ m+j+3}
    (t : Series U v c q l) (r : Rep U v) :
    Similar (r.data.map.join (.id (normalField (t.atRank r.le).extra))) (t.push r).data.map := by
  let u := t.atRank r.le
  obtain ⟨b,hb,sim,_⟩ := u.exists_join_linear r.data
  have k := u.same hb (u.exists_join r.data).choose_spec (show Same r.data r.data from
    ⟨rfl,fun _ _ _ => rfl⟩)
  exact sim.trans (Same.similar k)

section Many
open WithLp
lemma later_later {k : ℕ} (h : m ≤ n) (l : n ≤ k) :
    later U (later U v h) l = later U v (h.trans l) := by
  unfold later
  rw [Category.assoc,← Functor.map_comp]
  congr 2

lemma suspend_many [X.Finite] (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    (h : m ≤ n) (a : Pair U (later U v h)) (k : ℕ) :
    ∃ b : Pair U (later U v (show m ≤ n+k by omega)),
      Quot.mk Step (⟨n+k,by omega,b⟩ : Rep U v) = Quot.mk Step ⟨_,h,a⟩ ∧
      b.source = later U a.source (Nat.le_add_right n k) ∧
      ∀ x s, s ∈ spaceAt (U := U) b.source x →
        (∀ i, i < k → b.act x s i = s i) ∧
        (fun i => b.act x s (i+k)) = a.act x (fun i => s (i+k)) := by
  induction k with
  | zero =>
    exact ⟨a,rfl,(later_self U a.source).symm,fun _ _ _ => ⟨fun i h => by omega,rfl⟩⟩
  | succ k ih =>
    obtain ⟨b,e,d,g⟩ := ih
    obtain ⟨c,l,r⟩ := represent_suspension (v := v) hu (show m ≤ n+k by omega) b
    refine ⟨c,r.symm.trans e,?_,?_⟩
    · apply stage_ext
      intro x
      ext s
      rw [l.1,d,later_succ U a.source (Nat.le_add_right n k),next_mem hu]
      rfl
    · intro x s hs
      obtain ⟨p,q⟩ := g x _ ((l.1 x _).mp hs)
      rw [l.2 x s hs]
      constructor
      · rintro (_|i) hi
        · rfl
        · exact p i (by omega)
      · exact q

lemma stack_action {K L J : ℕ} (s : Whitney.Seq)
    (v : SumSpace (Euc ℝ K) (Euc ℝ L)) (w : SumSpace (Euc ℝ K) (Euc ℝ J))
    (e : v.fst = w.fst)
    (h : ∀ i, i < K → s i = pad (K+L) (stack K L v) i)
    (k : (fun i => s (i+K)) = pad J w.snd) :
    s = pad (K+J) (stack K J w) := by
  funext i
  by_cases hi : i < K
  · rw [h i hi,stack_head v i hi,stack_head w i hi,e]
  · have d := k.trans (blocks_tail w).symm
    have z := congrFun d (i-K)
    rwa [Nat.sub_add_cancel (by omega : K ≤ i)] at z

lemma block_realization [X.Finite] (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    (h : m ≤ n) (a : Pair U (later U v h)) (K : ℕ) :
    ∃ b : Pair U (later U v (show m ≤ n+K by omega)),
      Quot.mk Step (⟨n+K,by omega,b⟩ : Rep U v) = Quot.mk Step ⟨_,h,a⟩ ∧
      ∃ (l : Radial (sum (full ↥|X| (Euc ℝ K)) (normalField a.left)) (normalField b.left))
        (r : Radial (sum (full ↥|X| (Euc ℝ K)) (normalField a.right)) (normalField b.right)),
        Nonempty (LinearIdentification l) ∧ Nonempty (LinearIdentification r) ∧
        (∀ x u, pad b.M (r.act x u) = pad (K+a.M) (stack K a.M u)) ∧
        ∀ x u, u ∈ sum (full ↥|X| (Euc ℝ K)) (normalField a.left) x →
          b.map.act x (l.act x u) = r.act x (((Radial.id (full ↥|X| (Euc ℝ K))).join a.map).act x u) := by
  obtain ⟨b,e,d,g⟩ := suspend_many hu h a K
  obtain ⟨l,hl,sl⟩ := lineBlock (N := K) hu a.left a.src (Nat.le_add_right n K) rfl
  obtain ⟨r,hr,sr⟩ := lineBlock (N := K) hu a.right a.dst (Nat.le_add_right n K) rfl
  rw [later_later] at sr
  have ls (x) : (l x).space = spaceAt (U := U) b.source x := by rw [d,sl]
  let c := Pair.repad b l r ls sr
  have same : Same c b := Pair.repad_same b _ _ _ _
  have ec : Quot.mk Step (⟨n+K,by omega,c⟩ : Rep U v) = Quot.mk Step ⟨n+K,by omega,b⟩ :=
    Quot.sound (Or.inl ⟨n+K,by omega,c,b,rfl,rfl,Or.inl same⟩)
  refine ⟨c,ec.trans e,
    _,_,⟨fieldIso (stack _ _) hl⟩,⟨fieldIso (stack _ _) hr⟩,fun _ _ => rfl,?_⟩
  intro x u hu'
  let z := pad (K+a.N) (stack K a.N u)
  have hz : z ∈ spaceAt (U := U) b.source x := by
    rw [← ls]
    exact (fieldMap (stack _ _) hl).mem x u hu'
  obtain ⟨p,q⟩ := g x z hz
  let w : SumSpace (Euc ℝ K) (Euc ℝ a.M) := toLp 2 (u.fst,a.map.act x u.snd)
  have k : c.act x z = pad (K+a.M) (stack K a.M w) := by
    rw [same.2 x z hz]
    apply stack_action _ u w rfl p
    rw [q]
    unfold z Pair.act
    rw [blocks_tail,clip_pad]; rfl
  change pad (K+a.M) (c.map.act x (clip (K+a.N) (pad (K+a.N) (stack K a.N u)))) = _ at k
  rw [clip_pad] at k
  exact pad_inj ℝ _ k
end Many

section Post
variable (h : m ≤ n) (a : Pair U (later U v h))
  {e : FamilyMap a.right a.right} (k : LinearIdentification e)

def postPair (a : Pair U q) {e : FamilyMap a.right a.right} (k : LinearIdentification e) :
    Pair U q :=
  { a with map := e.comp a.map
           equiv := by
             obtain ⟨g,hg⟩ := a.equiv
             exact ⟨_,k.after hg⟩ }

include k in
lemma post_eq [X.Finite] (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U) :
    Quot.mk Step (⟨n,h,postPair a k⟩ : Rep U v) = Quot.mk Step ⟨n,h,a⟩ := by
  obtain ⟨b,hb,l,r,⟨el⟩,⟨er⟩,pr,hbr⟩ := block_realization hu h (postPair a k) a.M
  obtain ⟨d,hd,j,t,⟨ej⟩,⟨et⟩,pt,hdt⟩ := block_realization hu h a a.M
  let V := full ↥|X| (Euc ℝ a.M)
  let S := normalField a.left
  have cp : ContinuousProjection V := by
    refine (continuous_snd : Continuous (fun p : ↥|X| × Euc ℝ a.M => p.2)).congr ?_
    exact fun p => (Submodule.starProjection_eq_self_iff.mpr
      (show p.2 ∈ (⊤ : Submodule ℝ (Euc ℝ a.M)) from True.intro)).symm
  have cs := sumProjection cp (normalContinuous a.left)
  let inv := projectedInverse el (normalContinuous b.left)
  let ei := reverseIso el cs (normalContinuous b.left)
  let ex := extendAutomorphism (normalContinuous a.right) e
  let p := ex.join (Radial.id S)
  let m₀ := compIso (compIso ei (joinIso (extendAutomorphismIso (normalContinuous a.right) k)
    (idIso S))) ej
  rw [← hb,← hd]
  apply isometry_deformation_eq _ b d m₀
  have H := whiskerLeft r (whiskerRight (slide (normalContinuous a.right) e a.map) inv)
  refine chain (agrees ?_) (chain H (agrees ?_))
  · intro x u hu'
    have hi : inv.act x u ∈ sum V S x := inv.mem x u hu'
    have g := hbr x _ hi
    have z : l.act x (inv.act x u) = u := by
      change l.act x (el.back x ((normalField b.left x).starProjection u)) = _
      rw [Submodule.starProjection_eq_self_iff.mpr hu',el.right _ _ hu']
    rw [z] at g
    exact g
  · intro x u hu'
    let y := p.act x (inv.act x u)
    have hy : y ∈ sum V S x := p.mem x _ (inv.mem x u hu')
    let z := ((Radial.id V).join a.map).act x y
    change r.act x z = clip b.M (pad d.M (d.map.act x (j.act x y)))
    rw [hdt x y hy]
    change r.act x z = clip b.M (pad d.M (t.act x z))
    rw [pt x z,← show pad b.M (r.act x z) = pad (a.M+a.M) (stack a.M a.M z) from pr x z,clip_pad]

lemma similar_eq [X.Finite] (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    (b : Pair U (later U v h)) (d : Similar a.map b.map) :
    Quot.mk Step (⟨n,h,a⟩ : Rep U v) = Quot.mk Step ⟨n,h,b⟩ := by
  obtain ⟨l,r,⟨el⟩,⟨er⟩,he⟩ := d
  have p (x) := (b.dst x).trans (a.dst x).symm
  let k' := compIso er (paddingIso p)
  refine (post_eq h a k' hu).symm.trans (isometry_eq h (postPair a k') b (f := l) el ?_)
  intro x u h'
  rw [he x u h']
  exact (Whitney.repad p x _ (r.mem _ _ (a.map.mem x u h'))).symm
end Post

section Composite
variable {j k K : ℕ} {c : X ⟶ Stage U j} {d : X ⟶ Stage U k}

def Cancels (U : RealTower) (c : X ⟶ Stage U j) (d : X ⟶ Stage U k) (K : ℕ) : Prop :=
  ∀ {L M : ℕ} (u : C(↥|X|,Pl (j+3) L)) (w : C(↥|X|,Pl (k+3) M)),
    (∀ x, (u x).space = spaceAt (U := U) c x) →
    (∀ x, (w x).space = spaceAt (U := U) d x) →
    Similar (Radial.id (sum (normalField u) (normalField w))) (Radial.id (full ↥|X| (Euc ℝ K)))

lemma Cancels.flip (e : Cancels U c d K) : Cancels U d c K := by
  intro L M u w hu hw
  exact (Similar.swap (Radial.id (normalField u)) (normalField w)).trans (e w u hw hu)

lemma Setup.cancels {a : X ⟶ BO U} {p : Δ[0] ⟶ BO U}
    (s : Setup U a p) : Cancels U s.ref s.comp (s.i+s.j+3+3) := by
  intro L M u w hu hw
  obtain ⟨r,hr,hs⟩ := s.auxiliary
  let l := paddingIso (w := u) (v := s.field) (fun x => (hu x).trans (s.src x).symm)
  let k := paddingIso (w := w) (v := r) (fun x => (hw x).trans (hs x).symm)
  refine (Similar.units (joinIso l k)).trans ?_
  rw [hr]
  exact Similar.units (trivialization (normalContinuous s.field))

lemma Series.double [X.Finite] {l : n ≤ m+j+3} {p : m ≤ n+k+3}
    (t : Series U v c q l) (s : Series U q d v p)
    (e : Cancels U c d K) (r : Rep U v) :
    Similar (s.push (t.push r)).data.map
      ((Radial.id (full ↥|X| (Euc ℝ K))).join r.data.map) := by
  let A := t.atRank r.le
  let D := s.atRank (t.push r).le
  have h := ((t.push_similar r).add (Similar.refl (Radial.id (normalField D.extra)))).trans
    (s.push_similar (t.push r))
  have l₁ := normalContinuous r.data.left
  have l₂ := normalContinuous r.data.right
  have p₁ := normalContinuous A.extra
  have p₂ := normalContinuous D.extra
  refine (h.symm (sumProjection (sumProjection l₁ p₁) p₂)
    (sumProjection (sumProjection l₂ p₁) p₂) (normalContinuous _) (normalContinuous _)).trans ?_
  refine (Similar.reassoc r.data.map (normalField A.extra) (normalField D.extra)).trans ?_
  refine ((Similar.refl r.data.map).add (e A.extra D.extra A.mid D.mid)).trans ?_
  exact Similar.swap _ _

lemma equal_rank [X.Finite] (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    (r s : Rep U v) (e : r.rank = s.rank) (d : Similar r.data.map s.data.map) :
    Quot.mk Step r = Quot.mk Step s := by
  rcases r with ⟨i,h,a⟩
  rcases s with ⟨j,l,b⟩
  change i = j at e
  subst j
  exact similar_eq h a hu b d

lemma Series.cancel [X.Finite] (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    {l : n ≤ m+j+3} {p : m ≤ n+k+3}
    (t : Series U v c q l) (s : Series U q d v p)
    (e : Cancels U c d K) (hK : K = j+k+3+3) (r : Rep U v) :
    Quot.mk Step (s.push (t.push r)) = Quot.mk Step r := by
  obtain ⟨b,hb,l₁,l₂,h₁,h₂,_,eq⟩ := block_realization hu r.le r.data K
  refine Eq.trans (equal_rank hu (s.push (t.push r)) (⟨r.rank+K,by have := r.le; omega,b⟩ : Rep U v) ?_ ((t.double s e r).trans ⟨l₁,l₂,h₁,h₂,eq⟩)) hb
  change r.rank+j+3+k+3 = r.rank+K
  omega
end Composite

end WhitneyJoin

open WhitneyJoin in
theorem difference : DifferenceSpec := by
  intro X inst U hu a p
  obtain ⟨s⟩ := setup a p
  have h : Nonempty (AtRank (U := U) s.ref s.comp s.zero le_rfl s.i le_rfl) := by
    unfold AtRank
    rw [later_self,later_self]
    exact s.forward
  have l : s.i ≤ s.i+s.j+3+s.i+3 := by omega
  have k : Nonempty (AtRank (U := U) s.zero s.ref s.ref l _ le_rfl) := by
    unfold AtRank
    rw [later_self]
    exact s.backward hu
  obtain ⟨u,_⟩ := series_exists hu le_rfl h.some
  obtain ⟨w,_⟩ := series_exists hu l k.some
  refine ⟨_,_,s.ref,s.zero,_,s.exactRef,s.exactZero,s.trivial,?_⟩
  exact assemble _ a u.push w.push (u.push_step hu) (w.push_step hu) u.push_sum
    (by intro r; have g := w.push_sum r; rw [s.exactRef] at g; exact g)
    (u.cancel hu w (Cancels.flip (Setup.cancels s)) (by omega)) (w.cancel hu u s.cancels rfl)
    (u.push_point hu)
end IndexGeometry.TOP08.Difference.Geometry
