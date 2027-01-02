import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Collars
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.TraceGlue
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section
open scoped Manifold ContDiff Topology
open IndexGeometry.GEO12 IndexGeometry.TOP05.BordismSpec Set
namespace IndexGeometry.TOP05.TraceGlue
universe u
variable {g : StructureGroup} {n d q r e p s : ℕ} {X : Type u} [TopologicalSpace X]
variable {A B C : Cycle g n X} {T S : Trace g n X}

/-- The inverse transpose of the linear part of either half-height embedding. -/
def stretch (d : ℕ) : V (d+1) ≃ₗ[ℝ] V (d+1) where
  toFun v i := if i = Fin.last d then 2 * v i else v i
  invFun v i := if i = Fin.last d then v i / 2 else v i
  left_inv v := by ext i; by_cases h : i = Fin.last d <;> simp [h]
  right_inv v := by ext i; by_cases h : i = Fin.last d <;> simp [h]; ring
  map_add' x y := by ext i; by_cases h : i = Fin.last d <;> simp [h,mul_add]
  map_smul' a x := by ext i; by_cases h : i = Fin.last d <;> simp [h,mul_left_comm]

theorem stretch_eq (v : V (d+1)) :
    stretch d v = Fin.snoc (Fin.init v) (2 * v (Fin.last d)) := by
  ext i
  change (if i = Fin.last d then 2 * v i else v i) = _
  cases i using Fin.lastCases <;> simp [Fin.init]

theorem stretch_dot (v w : V (d+1)) :
    ∑ i, stretch d v i * (stretch d).symm w i = ∑ i, v i * w i := by
  simp [Fin.sum_univ_castSucc, stretch]
  ring

abbrev pushed (a : Datum g r (d+1) q) : Datum g r (d+1) q :=
  let L := (stretch d).submoduleMap a.normal
  ⟨_,a.plane,L.symm.trans a.iso⟩

theorem push_sign (a : Datum g r (d+1) q) (b : Module.Basis (Fin r) ℝ a.normal) :
    orient (pushed a) (b.map ((stretch d).submoduleMap a.normal)) = orient a b := by
  apply congrArg a.plane.sign
  ext i
  simp only [Module.Basis.map_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem push_map {a : Datum g s e p} {b : Datum g r (d+1) q}
    {i : V e → V (d+1)} {j : V p → V q} (h : Carries a b i j) :
    Carries a (pushed b) (stretch d ∘ i) j := by
  let L := (stretch d).submoduleMap b.normal
  refine ⟨h.1,?_,?_⟩
  · intro v
    obtain ⟨w,hw,he⟩ := h.2.1 v
    refine ⟨L w,congrArg (stretch d) hw,?_⟩
    change (b.iso (L.symm (L w))).val = _
    rw [L.symm_apply_apply,he]
  · intro u
    obtain ⟨v,hv,hr,he⟩ := h.2.2 u
    exact ⟨v.map L,(push_sign _ _).trans hv,hr,fun k => by
      rw [Module.Basis.map_apply]; exact congrArg (stretch d) (he k)⟩

theorem push_regular {Y : Type} [TopologicalSpace Y] {F : Y → Datum g r (d+1) q}
    (hf : Family F) : Family (pushed ∘ F) := by
  intro x
  obtain ⟨U,ho,hx,b,hb,hc,hs⟩ := hf x
  refine ⟨U,ho,hx,fun y => (b y).map ((stretch d).submoduleMap _),?_,?_,?_⟩
  · intro i
    simp only [Module.Basis.map_apply]
    exact (stretch d).toContinuousLinearEquiv.continuous.comp (hb i)
  · intro i
    simp only [Function.comp_apply,Module.Basis.map_apply,LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply]
    exact hc i
  · intro y
    exact (push_sign _ _).trans ((hs y).trans (push_sign _ _).symm)

def half (T : Trace g n X) (z : ℝ) (w : T.W) : V (T.d+1) :=
  Fin.snoc (T.space w) ((T.height w + z)/2)

theorem half_regular (T : Trace g n X) (z : ℝ) :
    Embedded T.W (half T z) ∧ ∀ w, NormalAt T.W (half T z) w (pushed (T.data w)) := by
  let f : T.W → V (T.d+1) := fun w => Fin.snoc (T.space w) (T.height w)
  let L := (stretch T.d).symm
  let K := L.toContinuousLinearEquiv.toContinuousLinearMap
  let c : V (T.d+1) := Fin.snoc (0 : V T.d) (z/2)
  let G := fun v => L v + c
  have eq : half T z = G ∘ f := by
    funext w i
    change _ = (if i = Fin.last T.d then f w i / 2 else f w i) + c i
    cases i using Fin.lastCases <;> simp [half,f,c,add_div]
  rw [eq]
  have hg : ContDiff ℝ ∞ G := K.contDiff.add contDiff_const
  have hs := hg.comp_contMDiff T.embedded.1
  have he (w : T.W) (v : Tangent T.W w) :
      mfderiv T.W.model 𝓘(ℝ,V (T.d+1)) (G ∘ f) w v =
        L (mfderiv T.W.model 𝓘(ℝ,V (T.d+1)) f w v) := by
    have hd : HasFDerivAt G K (f w) := K.hasFDerivAt.add_const c
    rw [mfderiv_comp w hd.differentiableAt.mdifferentiableAt
      (T.embedded.1.mdifferentiable (by simp) w),mfderiv_eq_fderiv,hd.fderiv]
    rfl
  let _ := T.compact
  refine ⟨⟨hs,(hs.continuous.isClosedEmbedding ?_).isEmbedding,?_⟩,?_⟩
  · intro a b h
    exact T.embedded.2.1.injective (L.injective (add_right_cancel h))
  · intro w v u h
    exact T.embedded.2.2 w (L.injective ((he w v).symm.trans (h.trans (he w u))))
  · intro w v
    obtain ⟨v,rfl⟩ := (stretch T.d).surjective v
    have mem : stretch T.d v ∈ (pushed (T.data w)).normal ↔ v ∈ (T.data w).normal :=
      ⟨fun ⟨u,hu,e⟩ => (stretch T.d).injective e ▸ hu, fun hv => ⟨v,hv,rfl⟩⟩
    rw [mem,T.normal w v]
    refine forall_congr' fun u => iff_of_eq ?_
    exact (congrArg (fun t : V (T.d+1) => (∑ i, stretch T.d v i * t i) = 0) (he w u)).trans
      (congrArg (fun t : ℝ => t = 0) (stretch_dot v _)) |>.symm

theorem carries_self (a : Datum g r d q) : Carries a a id id :=
  ⟨rfl,fun v => ⟨v,rfl,rfl⟩,fun b => ⟨b,rfl,rfl,fun _ => rfl⟩⟩

theorem push_collar {a : Datum g s e p} {b : Datum g r (d+1) q}
    {hd : e = d} {hq : p = q}
    (h : Carries a b (fun v => Fin.snoc (resize hd v) 0) (resize hq)) :
    Carries a (pushed b) (fun v => Fin.snoc (resize hd v) 0) (resize hq) := by
  have eq : (stretch d ∘ fun v => (Fin.snoc (resize hd v) 0 : V (d+1))) =
      fun v => (Fin.snoc (resize hd v) 0 : V (d+1)) := by
    funext v
    simp [stretch_eq]
  exact eq ▸ push_map h

def liftVec (d : ℕ) : V d →ₗ[ℝ] V (d+1) where
  toFun v := Fin.snoc v 0
  map_add' v w := by ext i; cases i using Fin.lastCases <;> simp
  map_smul' t v := by ext i; cases i using Fin.lastCases <;> simp

theorem lift_inj : Function.Injective (liftVec d) := by
  intro a b h
  funext i
  simpa [liftVec] using congrFun h i.castSucc

theorem carried_equiv {a : Datum g r d q} {b : Datum g r (d+1) q}
    (h : Carries a b (liftVec d) id) :
    ∃ L : a.normal ≃ₗ[ℝ] b.normal, (∀ v, (L v).val = liftVec d v.val) ∧
      (∀ v, (b.iso (L v)).val = (a.iso v).val) ∧
      ∀ u : Module.Basis (Fin r) ℝ a.normal, orient b (u.map L) = orient a u := by
  let f := ((liftVec d).comp a.normal.subtype).codRestrict b.normal (by
    intro v
    obtain ⟨w,hw,_⟩ := h.2.1 v
    exact hw ▸ w.property)
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (lift_inj (congrArg Subtype.val h))
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f)
    (by rw [a.iso.finrank_eq,b.iso.finrank_eq,a.plane.rank,b.plane.rank])).mp hi
  let L := LinearEquiv.ofBijective f ⟨hi,hs⟩
  refine ⟨L,fun _ => rfl,?_,?_⟩
  · intro v
    obtain ⟨w,hw,he⟩ := h.2.1 v
    rw [show L v = w from Subtype.ext hw.symm]
    exact he
  · intro u
    obtain ⟨v,hv,hr,he⟩ := h.2.2 u
    have eq : u.map L = v := by
      ext i
      exact congrFun (by simpa using (he i).symm : liftVec d (u i).val = (v i).val) _
    rwa [eq]

/-- The two extensions of a seam datum coincide. The basis condition in Carries
also determines the sign function on the entire target plane, even in rank zero. -/
theorem carried_unique {a : Datum g r d q} {b c : Datum g r (d+1) q}
    (h : Carries a b (liftVec d) id) (k : Carries a c (liftVec d) id) : b = c := by
  obtain ⟨L,hl,il,sl⟩ := carried_equiv h
  obtain ⟨K,hk,ik,sk⟩ := carried_equiv k
  have hn : b.normal = c.normal := by
    ext v
    constructor
    · intro hv
      obtain ⟨w,hw⟩ := L.surjective ⟨v,hv⟩
      have eq := (hk w).trans (hl w).symm
      rw [hw] at eq
      dsimp only at eq
      exact eq ▸ (K w).property
    · intro hv
      obtain ⟨w,hw⟩ := K.surjective ⟨v,hv⟩
      have eq := (hl w).trans (hk w).symm
      rw [hw] at eq
      dsimp only at eq
      exact eq ▸ (L w).property
  have hp : b.plane.space = c.plane.space := by
    ext v
    constructor
    · intro hv
      obtain ⟨w,hw⟩ := (L.trans b.iso).surjective ⟨v,hv⟩
      change b.iso (L w) = _ at hw
      have eq := (ik w).trans (il w).symm
      rw [hw] at eq
      dsimp only at eq
      exact eq ▸ (c.iso (K w)).property
    · intro hv
      obtain ⟨w,hw⟩ := (K.trans c.iso).surjective ⟨v,hv⟩
      change c.iso (K w) = _ at hw
      have eq := (il w).trans (ik w).symm
      rw [hw] at eq
      dsimp only at eq
      exact eq ▸ (b.iso (L w)).property
  clear h k
  rcases b with ⟨N,⟨P,_,_,_,σ,_,_⟩,i⟩
  rcases c with ⟨N',⟨P',_,_,_,τ,_,_⟩,j⟩
  change N = N' at hn
  change P = P' at hp
  subst N' P'
  have e : L = K := LinearEquiv.ext fun v => Subtype.ext ((hl v).trans (hk v).symm)
  subst K
  have ei : i = j := by
    apply LinearEquiv.ext
    intro v
    obtain ⟨w,rfl⟩ := L.surjective v
    exact Subtype.ext ((il w).trans (ik w).symm)
  subst j
  have es : σ = τ := by
    funext b
    let u := (b.map i.symm).map L.symm
    have eq : (u.map L).map i = b := by
      ext k
      simp [u,Module.Basis.map_apply]
    have he := (sl u).trans (sk u).symm
    change σ ((u.map L).map i) = τ ((u.map L).map i) at he
    rwa [eq] at he
  subst τ
  rfl

def reindex (hr : r = s) (hd : d = e) (hq : q = p) (a : Datum g r d q) :
    Datum g s e p := hr ▸ hd ▸ hq ▸ a

theorem resize_comp {l : ℕ} (h : d = e) (k : e = l) (v : V d) :
    resize k (resize h v) = resize (h.trans k) v := by subst e l; rfl

theorem resize_refl (v : V d) : resize rfl v = v := rfl

theorem carry_index {l m t : ℕ} {a : Datum g l m t} {b : Datum g r (d+1) q}
    {hd : m = d} {hq : t = q}
    (h : Carries a b (fun v => Fin.snoc (resize hd v) 0) (resize hq))
    (hr : r = s) (he : d = e) (hp : q = p) :
    Carries a (reindex hr (congrArg (·+1) he) hp (pushed b))
      (fun v => Fin.snoc (resize (hd.trans he) v) 0) (resize (hq.trans hp)) := by
  subst s e p
  exact push_collar h

theorem piece_index (a : Datum g r (d+1) q) (hr : r = s) (he : d = e) (hp : q = p) :
    Carries a (reindex hr (congrArg (·+1) he) hp (pushed a))
      (fun v => Fin.snoc (resize he (Fin.init v)) (2 * v (Fin.last d))) (resize hp) := by
  subst s e p
  have h := push_map (d := d) (carries_self a)
  rw [Function.comp_id,show (stretch d : V (d+1) → V (d+1)) =
    (fun v => Fin.snoc (Fin.init v) (2 * v (Fin.last d))) from funext stretch_eq] at h
  exact h

theorem unique_index {l m t : ℕ} {a : Datum g l m t} {b c : Datum g r (d+1) q}
    {hd : m = d} {hq : t = q}
    (h : Carries a b (fun v => Fin.snoc (resize hd v) 0) (resize hq))
    (k : Carries a c (fun v => Fin.snoc (resize hd v) 0) (resize hq)) : b = c := by
  have hr := h.1
  subst l m t
  exact carried_unique (a := a) h k

theorem indexed_family {Y : Type} [TopologicalSpace Y] {F : Y → Datum g r (d+1) q}
    (hf : Family F) (hr : r = s) (he : d = e) (hp : q = p) :
    Family (fun y => reindex hr (congrArg (·+1) he) hp (pushed (F y))) := by
  subst s e p
  exact push_regular hf

def FamilyAt {Z : Type} [TopologicalSpace Z] (G : Z → Datum g r e q) (x : Z) :=
    ∃ D : Set Z, IsOpen D ∧ ∃ h : x ∈ D,
    ∃ b : ∀ y : D, Module.Basis (Fin r) ℝ (G y.val).normal,
      (∀ i, Continuous (fun y : D => ((b y i).val : V e))) ∧
      (∀ i, Continuous (fun y : D => ((G y.val).iso (b y i)).val)) ∧
      ∀ y : D, orient (G y.val) (b y) = orient (G x) (b ⟨x,h⟩)

theorem local_family {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {F : Y → Datum g r d q} {G : Z → Datum g r e q} (hf : Family F)
    {U : Set Z} (ho : IsOpen U) (f : U → Y) (hc : Continuous f)
    (L : ∀ z : U, (F (f z)).normal ≃ₗ[ℝ] (G z.val).normal)
    (K : V d → V e) (hk : Continuous K)
    (hl : ∀ z v, (L z v).val = K v.val)
    (hi : ∀ z v, ((G z.val).iso (L z v)).val = ((F (f z)).iso v).val)
    (hs : ∀ z (b : Module.Basis (Fin r) ℝ (F (f z)).normal),
      orient (G z.val) (b.map (L z)) = orient (F (f z)) b)
    (x : Z) (hx : x ∈ U) :
    FamilyAt G x := by
  obtain ⟨V,hV,hxV,b,hb,hi',hs'⟩ := hf (f ⟨x,hx⟩)
  let D := Subtype.val '' (f ⁻¹' V)
  have hD := ho.isOpenEmbedding_subtypeVal.isOpenMap _ (hV.preimage hc)
  have hmem (z : D) : z.val ∈ U := by obtain ⟨y,_,hy⟩ := z.property; exact hy ▸ y.property
  let j : D → U := fun z => ⟨z.val,hmem z⟩
  have hmem' (z : D) : f (j z) ∈ V := by
    obtain ⟨y,hy,he⟩ := z.property
    rw [show j z = y from Subtype.ext he.symm]
    exact hy
  let k : D → V := fun z => ⟨f (j z),hmem' z⟩
  have ck : Continuous k := (hc.comp (continuous_subtype_val.subtype_mk hmem)).subtype_mk hmem'
  refine ⟨D,hD,⟨⟨x,hx⟩,hxV,rfl⟩,fun z => (b (k z)).map (L (j z)),?_,?_,?_⟩
  · intro i
    simp only [Module.Basis.map_apply,hl]
    exact hk.comp ((hb i).comp ck)
  · intro i
    simp only [Module.Basis.map_apply]
    apply ((hi' i).comp ck).congr
    intro y
    exact (hi (j y) (b (k y) i)).symm
  · intro y
    exact (hs _ _).trans ((hs' (k y)).trans (hs _ _).symm)

theorem family_side {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {F : Y → Datum g r d q} {G : Z → Datum g r d q} (hf : Family F)
    {U : Set Z} (ho : IsOpen U) (f : U → Y) (hc : Continuous f)
    (he : ∀ z, G z.val = F (f z)) (x : Z) (hx : x ∈ U) : FamilyAt G x := by
  have aux (a b : Datum g r d q) (h : b = a) :
      ∃ L : a.normal ≃ₗ[ℝ] b.normal, (∀ v, (L v).val = v.val) ∧
      (∀ v, (b.iso (L v)).val = (a.iso v).val) ∧
      ∀ u : Module.Basis (Fin r) ℝ a.normal, orient b (u.map L) = orient a u := by
    subst b
    exact ⟨LinearEquiv.refl _ _,fun _ => rfl,fun _ => rfl,fun u => by rw [show u.map (LinearEquiv.refl ℝ _) = u by ext; rfl]⟩
  choose L hl hi hs using fun z => aux _ _ (he z)
  exact local_family hf ho f hc L id continuous_id hl hi hs x hx

theorem family_seam {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {F : Y → Datum g r d q} {G : Z → Datum g r (d+1) q} (hf : Family F)
    {U : Set Z} (ho : IsOpen U) (f : U → Y) (hc : Continuous f)
    (he : ∀ z : U, Carries (F (f z)) (G z.val) (liftVec d) id)
    (x : Z) (hx : x ∈ U) : FamilyAt G x := by
  choose L hl hi hs using fun z => carried_equiv (he z)
  exact local_family hf ho f hc L (liftVec d) (liftVec d).continuous_of_finiteDimensional
    hl hi hs x hx

structure Alignment (T : Trace g n X) (B : Cycle g n X) where
  hr : T.r = B.r
  hd : T.d = B.d
  hq : T.q = B.q

namespace Alignment
variable (a : Alignment T B)
def data (w : T.W) : Datum g B.r (B.d+1) B.q :=
  reindex a.hr (congrArg (·+1) a.hd) a.hq (pushed (T.data w))

def pos (w : T.W) := resize a.hd (T.space w)

theorem slab {z : ℝ} (h : Collar T B z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w, |T.height w - z| < ε →
    ∃ x, a.pos w = B.emb x ∧ T.label w = B.label x ∧
      Carries (B.data x) (a.data w) (liftVec B.d) id := by
  obtain ⟨ε,hε,_,hd,hq,_,H⟩ := h
  refine ⟨ε,hε,?_⟩
  intro w hw
  obtain ⟨l,r⟩ := H _ (T.interval w) hw
  obtain ⟨x,hx⟩ := l w rfl
  obtain ⟨v,hv,he,hl,hc⟩ := r x
  have eq : v = w := T.embedded.2.1.injective (by rw [he,hx,hv])
  subst v
  exact ⟨x,by unfold pos; rw [hx,resize_comp]; rfl,hl,carry_index hc a.hr a.hd a.hq⟩
end Alignment

/-- Geometric input to the assembly of the trace. UnionSpace.build constructs
this manifold and both embeddings from the two product slabs. -/
structure Join (a : Alignment T B) (b : Alignment S B) where
  W : Manifold
  dim : W.dim = n+1
  compact : CompactSpace W
  space : W → V B.d
  height : W → ℝ
  boundary : ∀ y, y ∈ W.model.boundary W ↔ height y = 0 ∨ height y = 1
  smooth : ContMDiff W.model 𝓘(ℝ,V (B.d+1)) ∞ (fun y => (Fin.snoc (space y) (height y) : V (B.d+1)))
  inj : Function.Injective (fun y => (Fin.snoc (space y) (height y) : V (B.d+1)))
  i : T.W → W
  j : S.W → W
  left : Embedding T.W W i
  right : Embedding S.W W j
  cover : ∀ y, y ∈ range i ∨ y ∈ range j
  il : ∀ w, space (i w) = a.pos w
  ir : ∀ w, space (j w) = b.pos w
  hl : ∀ w, height (i w) = T.height w / 2
  hr : ∀ w, height (j w) = (S.height w + 1) / 2

theorem paste {Y Z W : Type} {D : Type*} {i : Y → W} {j : Z → W}
    (hi : Function.Injective i) (hj : Function.Injective j)
    (h : ∀ y, y ∈ range i ∨ y ∈ range j)
    (f : Y → D) (g : Z → D) (he : ∀ y z, i y = j z → f y = g z) :
    ∃ F : W → D, (∀ y, F (i y) = f y) ∧ ∀ z, F (j z) = g z := by
  have H (w : W) : ∃ v : D, (∀ y, i y = w → v = f y) ∧ ∀ z, j z = w → v = g z := by
    rcases h w with ⟨y,rfl⟩|⟨z,rfl⟩
    · exact ⟨f y,fun y' h => congrArg f (hi h.symm),fun z h => he _ _ h.symm⟩
    · exact ⟨g z,fun y h => (he _ _ h).symm,fun z' h => congrArg g (hj h.symm)⟩
  choose F h₁ h₂ using H
  exact ⟨F,fun y => h₁ _ y rfl,fun z => h₂ _ z rfl⟩

namespace Join
variable {a : Alignment T B} {b : Alignment S B} (J : Join a b)
include J

theorem cont_height : Continuous J.height := by
  simpa [Function.comp_def] using (continuous_apply (Fin.last B.d)).comp J.smooth.continuous

theorem cont_space : Continuous J.space := by
  apply continuous_pi
  intro i
  simpa [Function.comp_def] using (continuous_apply i.castSucc).comp J.smooth.continuous

theorem interval (y : J.W) : J.height y ∈ Icc (0:ℝ) 1 := by
  rcases J.cover y with ⟨x,rfl⟩|⟨x,rfl⟩
  · rw [J.hl]
    obtain ⟨h,k⟩ := T.interval x
    constructor <;> linarith
  · rw [J.hr]
    obtain ⟨h,k⟩ := S.interval x
    constructor <;> linarith

theorem match_data (ht : Collar T B 1) (hs : Collar S B 0)
    (w : T.W) (v : S.W) (h : J.i w = J.j v) :
    T.label w = S.label v ∧ a.data w = b.data v := by
  have hh := congrArg J.height h
  rw [J.hl,J.hr] at hh
  have h₁ := (T.interval w).2
  have h₂ := (S.interval v).1
  obtain ⟨_,he,H⟩ := a.slab ht
  obtain ⟨_,hf,K⟩ := b.slab hs
  obtain ⟨x,hx,lx,cx⟩ := H w (by rwa [show T.height w - 1 = 0 by linarith,abs_zero])
  obtain ⟨y,hy,ly,cy⟩ := K v (by rwa [show S.height v - 0 = 0 by linarith,abs_zero])
  have e : x = y := B.embedded.2.1.injective (by rw [← hx,← hy,← J.il,← J.ir,h])
  subst y
  exact ⟨lx.trans ly.symm,carried_unique cx cy⟩

theorem labels (ht : Collar T B 1) (hs : Collar S B 0) :
    ∃ F : C(J.W,X), (∀ w, F (J.i w) = T.label w) ∧ ∀ v, F (J.j v) = S.label v := by
  obtain ⟨F,h,k⟩ := paste J.left.2.injective J.right.2.injective J.cover T.label S.label
    (fun w v e => (J.match_data ht hs w v e).1)
  refine ⟨⟨F,?_⟩,h,k⟩
  let _ := T.compact
  let _ := S.compact
  apply continuous_iff_isClosed.mpr
  intro U hU
  have eq : F ⁻¹' U = J.i '' (T.label ⁻¹' U) ∪ J.j '' (S.label ⁻¹' U) := by
    ext y
    constructor
    · intro hy
      rcases J.cover y with ⟨w,rfl⟩|⟨w,rfl⟩
      · exact Or.inl ⟨w,show T.label w ∈ U by rw [← h]; exact hy,rfl⟩
      · exact Or.inr ⟨w,show S.label w ∈ U by rw [← k]; exact hy,rfl⟩
    · rintro (⟨w,hw,rfl⟩|⟨w,hw,rfl⟩)
      · rwa [mem_preimage,h]
      · rwa [mem_preimage,k]
  rw [eq]
  exact ((hU.preimage T.label.continuous).isCompact.image J.left.2.continuous).isClosed.union
    ((hU.preimage S.label.continuous).isCompact.image J.right.2.continuous).isClosed

omit J in
theorem off_seam {W : Manifold} (a : Alignment T B) (i : T.W → W)
    (hi : Embedding T.W W i) {G : W → Datum g B.r (B.d+1) B.q}
    (he : ∀ w, G (i w) = a.data w) {U : Set W} (ho : IsOpen U)
    (hu : U ⊆ range i) (x : W) (hx : x ∈ U) : FamilyAt G x := by
  choose f hf using fun y : U => hu y.property
  have hc : Continuous f := hi.2.isInducing.continuous_iff.mpr
    (continuous_subtype_val.congr fun y => (hf y).symm)
  exact family_side (indexed_family T.regular a.hr a.hd a.hq) ho f hc
    (fun y => by rw [← hf y]; exact he _) x hx

/-- Away from the middle use frames on the corresponding piece. Near the middle
use the same lifted frame from B on both sides of the seam. -/
theorem data_family (ht : Collar T B 1) (hs : Collar S B 0)
    {G : J.W → Datum g B.r (B.d+1) B.q}
    (h : ∀ w, G (J.i w) = a.data w) (k : ∀ v, G (J.j v) = b.data v) : Family G := by
  intro x
  rcases lt_trichotomy (J.height x) (1/2) with hx|hx|hx
  · apply off_seam a J.i J.left h (isOpen_lt J.cont_height (continuous_const (y := 1/2))) _ x hx
    intro y hy
    change J.height y < 1/2 at hy
    rcases J.cover y with H|⟨v,rfl⟩
    · exact H
    rw [J.hr] at hy
    linarith [(S.interval v).1]
  · obtain ⟨ε,he,H⟩ := a.slab ht
    obtain ⟨δ,hd,K⟩ := b.slab hs
    let U := {y : J.W | |2 * J.height y - 1| < min ε δ}
    have ho : IsOpen U := isOpen_lt
      ((continuous_const.mul J.cont_height).sub continuous_const).abs continuous_const
    have hm (y : U) : ∃ z, J.space y.val = B.emb z ∧
        Carries (B.data z) (G y.val) (liftVec B.d) id := by
      obtain ⟨y,hy⟩ := y
      change |2 * J.height y - 1| < min ε δ at hy
      rcases J.cover y with ⟨w,rfl⟩|⟨v,rfl⟩
      · rw [J.hl,show 2 * (T.height w / 2) = T.height w by ring] at hy
        obtain ⟨z,hz,_,hc⟩ := H w (lt_min_iff.mp hy).1
        exact ⟨z,(J.il w).trans hz,by dsimp only; rw [h]; exact hc⟩
      · rw [J.hr,show 2 * ((S.height v + 1) / 2) - 1 = S.height v - 0 by ring] at hy
        obtain ⟨z,hz,_,hc⟩ := K v (lt_min_iff.mp hy).2
        exact ⟨z,(J.ir v).trans hz,by dsimp only; rw [k]; exact hc⟩
    choose f hf hc using hm
    have cf : Continuous f := B.embedded.2.1.isInducing.continuous_iff.mpr
      ((J.cont_space.comp continuous_subtype_val).congr hf)
    exact family_seam B.regular ho f cf hc x (by
      change |2 * J.height x - 1| < min ε δ
      rw [hx,show (2:ℝ) * (1/2) - 1 = 0 by norm_num,abs_zero]
      exact lt_min he hd)
  · apply off_seam b J.j J.right k (isOpen_lt (continuous_const (y := 1/2)) J.cont_height) _ x hx
    intro y hy
    change 1/2 < J.height y at hy
    rcases J.cover y with ⟨v,rfl⟩|H
    · rw [J.hl] at hy
      linarith [(T.interval v).2]
    exact H

omit J in
/-- The derivative of a piece inclusion is bijective by equal dimensions. Thus
normality can be tested against tangent vectors in the piece, including at the seam. -/
theorem side_deriv {W : Manifold} (hdim : W.dim = n+1) (i : T.W → W)
    (hi : Embedding T.W W i) (z : ℝ) {F : W → V (d+1)}
    (hf : ContMDiff W.model 𝓘(ℝ,V (d+1)) ∞ F)
    (hd : T.d = d) (hr : T.r = r) (hq : T.q = q)
    (he : ∀ w, F (i w) = Fin.snoc (resize hd (T.space w)) ((T.height w + z)/2))
    (w : T.W) :
    Function.Injective (mfderiv W.model 𝓘(ℝ,V (d+1)) F (i w)) ∧
    NormalAt W F (i w) (reindex hr (congrArg (·+1) hd) hq (pushed (T.data w))) := by
  subst d r q
  have eq : half T z = F ∘ i := funext fun w => (he w).symm
  obtain ⟨h₁,h₂⟩ := half_regular T z
  have hin := h₁.2.2 w
  have hn := h₂ w
  have hc := mfderiv_comp w (hf.mdifferentiable (by simp) (i w))
    (hi.1.1.mdifferentiable (by simp) w)
  rw [eq,hc] at hin
  let L := mfderiv T.W.model W.model i w
  have sur : Function.Surjective L := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) ?_).mp
      (hi.1.2 w)
    change Module.finrank ℝ (SmoothManifolds.ModelData.Euclidean T.W.dim) =
      Module.finrank ℝ (SmoothManifolds.ModelData.Euclidean W.dim)
    rw [T.dim,hdim]
  constructor
  · intro u v huv
    obtain ⟨u,rfl⟩ := sur u
    obtain ⟨v,rfl⟩ := sur v
    exact congrArg L (hin huv)
  · intro v
    have hv := hn v
    rw [eq,hc] at hv
    refine hv.trans ⟨fun h u => ?_,fun h u => h (L u)⟩
    obtain ⟨u,rfl⟩ := sur u
    exact h u

def ambient (y : J.W) : V (B.d+1) := Fin.snoc (J.space y) (J.height y)

theorem regular {G : J.W → Datum g B.r (B.d+1) B.q}
    (h : ∀ w, G (J.i w) = a.data w) (k : ∀ v, G (J.j v) = b.data v) :
    Embedded J.W J.ambient ∧ ∀ y, NormalAt J.W J.ambient y (G y) := by
  have H (y : J.W) : Function.Injective (mfderiv J.W.model 𝓘(ℝ,V (B.d+1)) J.ambient y) ∧
      NormalAt J.W J.ambient y (G y) := by
    rcases J.cover y with ⟨w,rfl⟩|⟨v,rfl⟩
    · rw [h]
      exact side_deriv J.dim J.i J.left 0 J.smooth a.hd a.hr a.hq
        (fun w => by rw [J.il,J.hl,add_zero]; rfl) w
    · rw [k]
      exact side_deriv J.dim J.j J.right 1 J.smooth b.hd b.hr b.hq
        (fun w => by rw [J.ir,J.hr]; rfl) v
  let _ := J.compact
  exact ⟨⟨J.smooth,(J.smooth.continuous.isClosedEmbedding J.inj).isEmbedding,fun y => (H y).1⟩,
    fun y => (H y).2⟩

def trace (F : C(J.W,X)) (G : J.W → Datum g B.r (B.d+1) B.q)
    (h : ∀ w, G (J.i w) = a.data w) (k : ∀ v, G (J.j v) = b.data v)
    (hf : Family G) : Trace g n X where
  W := J.W
  dim := J.dim
  compact := J.compact
  label := F
  r := B.r
  d := B.d
  q := B.q
  size := B.size
  fits := B.fits
  unitaryStage := B.unitaryStage
  framedStage := B.framedStage
  space := J.space
  height := J.height
  interval := J.interval
  boundary := J.boundary
  embedded := (J.regular h k).1
  data := G
  normal := (J.regular h k).2
  regular := hf

omit J in
theorem outer {R : Trace g n X} (ar : T.r = R.r) (ad : T.d = R.d) (aq : T.q = R.q)
    (i : T.W → R.W) (hi : Embedding T.W R.W i)
    (z : ℝ) (hz : z = 0 ∨ z = 1)
    (hh : ∀ w, R.height (i w) = (T.height w + z)/2)
    (hp : ∀ w, R.space (i w) = resize ad (T.space w))
    (hl : ∀ w, R.label (i w) = T.label w)
    (hg : ∀ w, R.data (i w) = reindex ar (congrArg (·+1) ad) aq (pushed (T.data w)))
    (hcov : ∀ y, |R.height y - z| < 1/2 → y ∈ range i)
    (hc : Collar T A z) : Collar R A z ∧ NormalTransportSpec.Piece T R z := by
  refine ⟨?_,i,hi,ad,aq,fun w => ⟨hh w,hp w,hl w,?_⟩⟩
  · obtain ⟨ε,he,he',hd,hq,hr,H⟩ := hc
    refine ⟨ε/2,by linarith,by linarith,hd.trans ad,hq.trans aq,hr.trans ar,?_⟩
    intro t ht htz
    have hsmall := abs_lt.mp htz
    obtain ⟨lo,up⟩ := ht
    have hm : 2*t-z ∈ Icc (0:ℝ) 1 := by
      rcases hz with rfl|rfl <;> constructor <;> linarith
    obtain ⟨l,r⟩ := H (2*t-z) hm (abs_lt.mpr ⟨by linarith,by linarith⟩)
    constructor
    · intro y hy
      obtain ⟨w,rfl⟩ := hcov y (by rw [hy]; linarith)
      rw [hh] at hy
      obtain ⟨x,hx⟩ := l w (by linarith)
      exact ⟨x,by rw [hp,hx,resize_comp]⟩
    · intro x
      obtain ⟨w,hw,hs,hx,hd'⟩ := r x
      refine ⟨i w,by rw [hh,hw]; ring,by rw [hp,hs,resize_comp],by rw [hl,hx],?_⟩
      rw [hg]
      exact carry_index hd' ar ad aq
  · rw [hg]
    exact piece_index _ _ _ _

theorem assemble (ha : Collar T A 0) (ht : Collar T B 1)
    (hs : Collar S B 0) (hc : Collar S C 1) :
    ∃ R : Trace g n X, Collar R A 0 ∧ Collar R C 1 ∧
      NormalTransportSpec.Piece T R 0 ∧ NormalTransportSpec.Piece S R 1 ∧
      ∀ y, (∃ w, R.height y = T.height w / 2 ∧
        ∃ hd : T.d = R.d, R.space y = resize hd (T.space w)) ∨
        (∃ w, R.height y = (S.height w + 1) / 2 ∧
        ∃ hd : S.d = R.d, R.space y = resize hd (S.space w)) := by
  obtain ⟨F,fl,fr⟩ := J.labels ht hs
  obtain ⟨G,h,k⟩ := paste J.left.2.injective J.right.2.injective J.cover a.data b.data
    (fun w v e => (J.match_data ht hs w v e).2)
  let R := J.trace F G h k (J.data_family ht hs h k)
  have l := outer (R := R) a.hr a.hd a.hq J.i J.left 0 (Or.inl rfl)
    (fun w => by rw [add_zero]; exact J.hl w) J.il fl h (by
      intro y hy
      change |J.height y - 0| < 1/2 at hy
      rcases J.cover y with H|⟨v,rfl⟩
      · exact H
      rw [J.hr] at hy
      linarith [(abs_lt.mp hy).2,(S.interval v).1]) ha
  have r := outer (R := R) b.hr b.hd b.hq J.j J.right 1 (Or.inr rfl)
    J.hr J.ir fr k (by
      intro y hy
      change |J.height y - 1| < 1/2 at hy
      rcases J.cover y with ⟨w,rfl⟩|H
      · rw [J.hl] at hy
        linarith [(abs_lt.mp hy).1,(T.interval w).2]
      exact H) hc
  refine ⟨R,l.1,r.1,l.2,r.2,?_⟩
  intro y
  rcases J.cover y with ⟨w,rfl⟩|⟨v,rfl⟩
  · exact Or.inl ⟨w,J.hl w,a.hd,J.il w⟩
  · exact Or.inr ⟨v,J.hr v,b.hd,J.ir v⟩
end Join

namespace Alignment
variable (a : Alignment T B)

def point (z : ℝ) (w : T.W) : V B.d × ℝ := (a.pos w,(T.height w + z)/2)

theorem point_emb (z : ℝ) : Topology.IsClosedEmbedding (a.point z) := by
  let _ := T.compact
  have ch : Continuous T.height := by
    simpa [Function.comp_def] using
      (continuous_apply (Fin.last T.d)).comp T.embedded.1.continuous
  have cp : Continuous a.pos := by
    apply continuous_pi
    intro i
    simpa [Function.comp_def,pos,resize] using
      (continuous_apply (Fin.cast a.hd.symm i).castSucc).comp T.embedded.1.continuous
  apply (cp.prodMk ((ch.add continuous_const).div_const 2)).isClosedEmbedding
  intro v w h
  have h₁ : a.pos v = a.pos w := congrArg Prod.fst h
  have h₂ : (T.height v + z)/2 = (T.height w + z)/2 := congrArg Prod.snd h
  have hp := congrArg (resize a.hd.symm) h₁
  unfold pos at hp
  rw [resize_comp,resize_comp,resize_refl,resize_refl] at hp
  exact T.embedded.2.1.injective (by rw [hp,show T.height v = T.height w by linarith])

theorem product_slab {z : ℝ} (h : Collar T B z) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧
    ∀ t ∈ Icc (0:ℝ) 1, |t-z| < ε → ∀ p : V B.d,
      (∃ w, a.pos w = p ∧ T.height w = t) ↔ p ∈ range B.emb := by
  obtain ⟨ε,he,he',hd,_,_,H⟩ := h
  refine ⟨ε,he,he',?_⟩
  intro t ht htz p
  obtain ⟨l,r⟩ := H t ht htz
  constructor
  · rintro ⟨w,rfl,hw⟩
    obtain ⟨x,hx⟩ := l w hw
    exact ⟨x,by unfold pos; rw [hx,resize_comp]; rfl⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨w,hw,hx,_⟩ := r x
    exact ⟨w,by unfold pos; rw [hx,resize_comp]; rfl,hw⟩
end Alignment

open Collars
namespace UnionSpace
variable (a : Alignment T B) (b : Alignment S B)

def region := range (a.point 0) ∪ range (b.point 1)

abbrev Space := ↥(region a b)

def left (w : T.W) : Space a b := ⟨a.point 0 w,Or.inl ⟨w,rfl⟩⟩
def right (w : S.W) : Space a b := ⟨b.point 1 w,Or.inr ⟨w,rfl⟩⟩

theorem cover (y : Space a b) : y ∈ range (left a b) ∨ y ∈ range (right a b) := by
  rcases y.property with ⟨w,h⟩|⟨v,h⟩
  · exact Or.inl ⟨w,Subtype.ext h⟩
  · exact Or.inr ⟨v,Subtype.ext h⟩

theorem left_closed : Topology.IsClosedEmbedding (left a b) := by
  let _ := T.compact
  exact ((a.point_emb 0).continuous.subtype_mk _).isClosedEmbedding
    (fun _ _ e => (a.point_emb 0).injective (congrArg Subtype.val e))

theorem right_closed : Topology.IsClosedEmbedding (right a b) := by
  let _ := S.compact
  exact ((b.point_emb 1).continuous.subtype_mk _).isClosedEmbedding
    (fun _ _ e => (b.point_emb 1).injective (congrArg Subtype.val e))

instance compact : CompactSpace (Space a b) := by
  let _ := T.compact
  let _ := S.compact
  exact isCompact_iff_compactSpace.mp ((isCompact_range (a.point_emb 0).continuous).union
    (isCompact_range (b.point_emb 1).continuous))

/-- In an open strip around half height, membership in the union depends only
on the spatial coordinate. Both directions use the full slab property. -/
theorem band_exists (ht : Collar T B 1) (hs : Collar S B 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ ∀ p : V B.d × ℝ, |2*p.2-1| < δ →
      (p ∈ region a b ↔ p.1 ∈ range B.emb) := by
  obtain ⟨ε,he,he',H⟩ := a.product_slab ht
  obtain ⟨η,hf,hf',K⟩ := b.product_slab hs
  refine ⟨min ε η,lt_min he hf,(min_le_left _ _).trans_lt he',?_⟩
  rintro ⟨p,t⟩ h
  change |2*t-1| < min ε η at h
  obtain ⟨u,v⟩ := lt_min_iff.mp h
  constructor
  · rintro (⟨w,hw⟩|⟨w,hw⟩)
    · have hp : a.pos w = p := congrArg Prod.fst hw
      have hz : (T.height w + 0)/2 = t := congrArg Prod.snd hw
      exact (H _ (T.interval w) (by rw [show T.height w = 2*t by linarith]; exact u) p).mp
        ⟨w,hp,rfl⟩
    · have hp : b.pos w = p := congrArg Prod.fst hw
      have hz : (S.height w + 1)/2 = t := congrArg Prod.snd hw
      exact (K _ (S.interval w) (by rw [sub_zero,show S.height w = 2*t-1 by linarith]; exact v)
        p).mp ⟨w,hp,rfl⟩
  · intro hp
    rcases le_total (2*t) 1 with hl|hr
    · obtain ⟨w,hw,hy⟩ := (H (2*t) ⟨by linarith [(abs_lt.mp u).1],hl⟩ u p).mpr hp
      exact Or.inl ⟨w,Prod.ext hw (show (T.height w + 0)/2 = t by linarith)⟩
    · obtain ⟨w,hw,hy⟩ := (K (2*t-1) ⟨by linarith,by linarith [(abs_lt.mp v).2]⟩
        (by rwa [sub_zero]) p).mpr hp
      exact Or.inr ⟨w,Prod.ext hw (show (S.height w + 1)/2 = t by linarith)⟩

structure BandMap where
  δ : ℝ
  pos : 0 < δ
  small : δ < 1/2
  f : Strip B.M → Space a b
  emb : Topology.IsOpenEmbedding f
  eq : ∀ z, (f z).val = (B.emb z.1,(δ*z.2.val+1)/2)
  full : ∀ y : Space a b, |2*y.val.2-1| < δ → y ∈ range f

theorem product_chart (ht : Collar T B 1) (hs : Collar S B 0) :
    Nonempty (BandMap a b) := by
  obtain ⟨δ,hδ,hs',H⟩ := band_exists a b ht hs
  let g := fun t : ℝ => (δ*t+1)/2
  let k := fun t : ℝ => (2*t-1)/δ
  have kg : Function.LeftInverse k g := by
    intro t
    unfold k g
    field_simp
    ring
  have eg : Topology.IsEmbedding g :=
    Topology.IsEmbedding.of_leftInverse kg (by unfold k; fun_prop) (by unfold g; fun_prop)
  have small (z : Strip B.M) : |2*g z.2.val - 1| < δ := by
    rw [show 2*g z.2.val - 1 = δ*z.2.val by unfold g; ring,abs_mul,abs_of_pos hδ]
    exact mul_lt_of_lt_one_right hδ (abs_lt.mpr z.2.property)
  let f : Strip B.M → Space a b := fun z =>
    ⟨(B.emb z.1,g z.2.val),(H _ (small z)).mpr ⟨_,rfl⟩⟩
  have ef : Topology.IsEmbedding f := (Topology.IsEmbedding.of_comp_iff
    Topology.IsEmbedding.subtypeVal).mp
      (B.embedded.2.1.prodMap (eg.comp Topology.IsEmbedding.subtypeVal))
  have full (y : Space a b) (hy : |2*y.val.2-1| < δ) : y ∈ range f := by
    obtain ⟨x,hx⟩ := (H _ hy).mp y.property
    have hm : k y.val.2 ∈ Ioo (-1:ℝ) 1 := by
      obtain ⟨l,r⟩ := abs_lt.mp hy
      exact ⟨(lt_div_iff₀ hδ).mpr (by linarith),(div_lt_iff₀ hδ).mpr (by linarith)⟩
    refine ⟨(x,⟨_,hm⟩),Subtype.ext (Prod.ext hx ?_)⟩
    change g (k y.val.2) = y.val.2
    unfold g k
    field_simp
    ring
  refine ⟨δ,hδ,hs',f,⟨ef,?_⟩,fun _ => rfl,full⟩
  rw [show range f = {y : Space a b | |2*y.val.2-1| < δ} from
    Subset.antisymm (by rintro _ ⟨z,rfl⟩; exact small z) (fun y => full y)]
  exact isOpen_lt (by fun_prop) continuous_const
end UnionSpace

open SmoothManifolds.ModelData SmoothManifolds.AtlasData Filter

/-- At an interior point project the ambient coordinates onto a left inverse of
the derivative in local coordinates. Invert this projected map on an open set. -/
theorem local_inverse {M : Manifold} {f : M → V d} (hf : Embedded M f)
    (x : M) (hx : M.model.IsInteriorPoint x) :
    Change f (extChartAt M.model x) x := by
  let e := extChartAt M.model x
  have ht : e.target ∈ 𝓝 (e x) :=
    mem_interior_iff_mem_nhds.mp (ModelWithCorners.isInteriorPoint_iff.mp hx)
  have he : ContMDiffAt 𝓘(ℝ,Euclidean M.dim) M.model ∞ e.symm (e x) :=
    (contMDiffWithinAt_extChartAt_symm_target_self x).contMDiffAt ht
  have hl : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
  let g := f ∘ e.symm
  have hg : ContDiffAt ℝ ∞ g (e x) := ((hf.1 _).comp _ he).contDiffAt
  have hi : Function.Injective (mfderiv 𝓘(ℝ,Euclidean M.dim) 𝓘(ℝ,V d) g (e x)) := by
    unfold g
    rw [mfderiv_comp _ (hf.1.mdifferentiable (by simp) _) (he.mdifferentiableAt (by simp))]
    apply (hf.2.2 _).comp
    rw [← mfderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hx),
      mfderivWithin_range_extChartAt_symm]
    exact Function.injective_id
  rw [mfderiv_eq_fderiv] at hi
  obtain ⟨P,hP⟩ := (fderiv ℝ g (e x)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let L := P.toContinuousLinearMap
  let F := L ∘ g
  have hF : ContDiffAt ℝ ∞ F (e x) := L.contDiff.contDiffAt.comp _ hg
  have hd : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ (Euclidean M.dim)).toContinuousLinearMap
      (e x) := by
    have eq : L.comp (fderiv ℝ g (e x)) =
        (ContinuousLinearEquiv.refl ℝ (Euclidean M.dim)).toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro v
      exact DFunLike.congr_fun hP v
    rw [← eq]
    exact L.hasFDerivAt.comp _ (hg.differentiableAt (by simp)).hasFDerivAt
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let b := hF.toOpenPartialHomeomorph F hd h0
  have hn : b.source ∈ 𝓝 (e x) := b.open_source.mem_nhds
    (hF.mem_toOpenPartialHomeomorph_source hd h0)
  have ec : ContinuousAt e x := (contMDiffAt_extChartAt (n := ∞)).continuousAt
  have hnear : ∀ᶠ z in 𝓝 (e x), ContDiffAt ℝ ∞ F z ∧ (fderiv ℝ F z).IsInvertible := by
    have hi' : (fderiv ℝ F (e x)).IsInvertible :=
      ⟨ContinuousLinearEquiv.refl _ _,hd.fderiv.symm⟩
    filter_upwards [eventually_mem_nhds_iff.mpr ht,
      (hF.continuousAt_fderiv h0).eventually hi'.eventually_nhds] with z hz hz'
    have hs : ContMDiffAt 𝓘(ℝ,Euclidean M.dim) M.model ∞ e.symm z :=
      (contMDiffOn_extChartAt_symm x).contMDiffAt hz
    exact ⟨L.contDiff.contDiffAt.comp _ ((hf.1 _).comp _ hs).contDiffAt,hz'⟩
  have hb : L (f x) ∈ b.target := by
    rw [show L (f x) = F (e x) by unfold F g; simp [hl]]
    exact hF.image_mem_toOpenPartialHomeomorph_target hd h0
  have hv : b.symm (L (f x)) = e x := by
    rw [show L (f x) = b (e x) from (congrArg (L ∘ f) hl).symm]
    exact b.left_inv (mem_of_mem_nhds hn)
  have hev : ∀ᶠ y in 𝓝 (f x), ContDiffAt ℝ ∞ (b.symm ∘ L) y := by
    rw [← hv] at hnear
    filter_upwards [L.continuous.continuousAt.preimage_mem_nhds (b.open_target.mem_nhds hb),
      ((b.symm.continuousAt hb).comp L.continuous.continuousAt).eventually hnear] with y hy hy'
    obtain ⟨hs,E,hE⟩ := hy'
    have hder := (hs.differentiableAt (by simp)).hasFDerivAt
    rw [← hE] at hder
    exact (b.contDiffAt_symm hy hder hs).comp _ L.contDiff.contDiffAt
  obtain ⟨U,hu,ho,hx'⟩ := mem_nhds_iff.mp hev
  refine ⟨U,ho,hx',b.symm ∘ L,fun z hz =>
    (show ContDiffAt ℝ ∞ (b.symm ∘ L) z from hu hz).contDiffWithinAt,?_⟩
  filter_upwards [ec.preimage_mem_nhds hn,extChartAt_source_mem_nhds (I := M.model) x]
    with y hy hy'
  have eq : b (e y) = L (f y) := congrArg (L ∘ f) (e.left_inv hy')
  change b.symm (L (f y)) = e y
  rw [← eq,b.left_inv hy]

theorem snoc_change {Y : Type} [TopologicalSpace Y] {x : Y}
    {f : Y → V d} {g : Y → V e} {u v : Y → ℝ} {k : ℝ → ℝ}
    (h : Change f g x) (hk : ContDiff ℝ ∞ k) (he : ∀ y, k (u y) = v y) :
    Change (fun y => Fin.snoc (f y) (u y) : Y → V (d+1))
      (fun y => Fin.snoc (g y) (v y) : Y → V (e+1)) x := by
  obtain ⟨U,ho,hx,F,hF,heq⟩ := h
  let P : V (d+1) → V d := Fin.init
  have hp : ContDiff ℝ ∞ P := by unfold P Fin.init; fun_prop
  refine ⟨P ⁻¹' U,ho.preimage hp.continuous,by simpa [P] using hx,
    fun z => joinTime (F (P z),k (z (Fin.last d))),?_,?_⟩
  · apply (joinTime_smooth _).comp_contDiffOn
    exact (hF.comp hp.contDiffOn (mapsTo_preimage _ _)).prodMk
      (hk.comp (by fun_prop)).contDiffOn
  · filter_upwards [heq] with y hy
    simp only [P,joinTime,Fin.init_snoc,Fin.snoc_last,he,hy]

theorem change_smooth {M : Manifold} {x : M} {f : M → V d} {g : M → V e}
    (h : Change f g x) (hf : ContMDiffAt M.model 𝓘(ℝ,V d) ∞ f x) :
    ContMDiffAt M.model 𝓘(ℝ,V e) ∞ g x := by
  obtain ⟨U,ho,hx,F,hF,heq⟩ := h
  exact (((hF.contDiffAt (ho.mem_nhds hx)).contMDiffAt).comp x hf).congr_of_eventuallyEq heq.symm

theorem change_injective {M : Manifold} {x : M} {f : M → V d} {g : M → V e}
    (h : Change f g x) (hf : ContMDiffAt M.model 𝓘(ℝ,V d) ∞ f x)
    (hg : Function.Injective (mfderiv M.model 𝓘(ℝ,V e) g x)) :
    Function.Injective (mfderiv M.model 𝓘(ℝ,V d) f x) := by
  obtain ⟨U,ho,hx,F,hF,heq⟩ := h
  exact recover_diff hf hg F (hF.contDiffAt (ho.mem_nhds hx)) heq.symm

namespace UnionSpace
variable {a : Alignment T B} {b : Alignment S B}
def amb (y : Space a b) : V (B.d+1) := Fin.snoc y.val.1 y.val.2

theorem amb_inj : Function.Injective (@amb _ _ _ _ B T S a b) := by
  intro x y h
  apply Subtype.ext
  exact Prod.ext (by simpa [amb] using congrArg Fin.init h)
    (by simpa [amb] using congrFun h (Fin.last B.d))

theorem indexed_regular (T : Trace g n X) (z : ℝ) (hd : T.d = d) :
    Embedded T.W (fun w => Fin.snoc (resize hd (T.space w)) ((T.height w + z)/2) :
      T.W → V (d+1)) := by
  subst d
  exact (half_regular T z).1

theorem left_reg : Embedded T.W (amb ∘ left a b) := indexed_regular T 0 a.hd
theorem right_reg : Embedded S.W (amb ∘ right a b) := indexed_regular S 1 b.hd

variable (D : BandMap a b)
abbrev seam (x : B.M) := seamChart D.emb B.closed x

theorem seam_both (z : Strip B.M) :
    Change (coords (seam D z.1)) amb (D.f z) ∧
    Change amb (coords (seam D z.1)) (D.f z) := by
  have hi : B.M.model.IsInteriorPoint z.1 := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    change z.1 ∉ B.M.model.boundary B.M
    rw [B.closed.2]
    simp
  have h1 := change_of_smooth (mem_extChartAt_source (I := B.M.model) z.1)
    hi (Eventually.of_forall B.embedded.1)
  have h2 := local_inverse B.embedded z.1 hi
  have ec : coords (seam D z.1) ∘ D.f =
      (fun p : Strip B.M => Fin.snoc (extChartAt B.M.model z.1 p.1) (2+p.2.val) :
        Strip B.M → V (B.M.dim+1)) := funext (seamChart_apply D.emb B.closed z.1)
  have ea : amb ∘ D.f = (fun p : Strip B.M => Fin.snoc (B.emb p.1) ((D.δ*p.2.val+1)/2) :
        Strip B.M → V (B.d+1)) := by
    funext p
    simp [amb,D.eq]
  constructor
  · apply Change.descend (D.emb.map_nhds_eq z)
    rw [ec,ea]
    exact snoc_change (h1.pull (continuous_fst.continuousAt (x := z)) rfl)
      (k := fun t => (D.δ*(t-2)+1)/2) (by fun_prop) (fun _ => by ring)
  · apply Change.descend (D.emb.map_nhds_eq z)
    rw [ec,ea]
    exact snoc_change (h2.pull (continuous_fst.continuousAt (x := z)) rfl)
      (k := fun t => 2+(2*t-1)/D.δ) (by fun_prop) (fun _ => by
        have := D.pos
        field_simp
        ring)

abbrev PatchChart (B : Cycle g n X) (Y : Type) [TopologicalSpace Y] :=
  ModelChart (B.M.dim+1) .halfSpace Y

def SeamPatch (e : PatchChart B (Space a b)) : Prop :=
  ∃ x, seam D x = e

theorem seam_changes {e : PatchChart B (Space a b)} (h : SeamPatch D e)
    {y : Space a b} (hy : y ∈ e.source) :
    Change (coords e) amb y ∧ Change amb (coords e) y := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨z,_,rfl⟩ := id hy
  have hz := (seamChart_source D.emb B.closed z.1 z).mpr (mem_extChartAt_source _)
  obtain ⟨u,v⟩ := seam_both D z
  exact ⟨Change.trans (seam_change D.emb B.closed x z.1 hy hz) u,
    Change.trans v (seam_change D.emb B.closed z.1 x hz hy)⟩

end UnionSpace

open SmoothManifolds.BoundaryData UnionSpace
section Side
variable {Y : Type} [TopologicalSpace Y] {M : Manifold} {i : M → Y}
    {U : Set Y} {m : ℕ}

theorem boundary_eq (M : Manifold) (x : M) :
    x ∈ CollarSpec.Boundary M ↔ x ∈ M.model.boundary M := by
  have hr : range M.model = modelSet M.dim M.kind := by
    ext v
    constructor
    · rintro ⟨w,rfl⟩
      rw [M.inclusion]
      exact w.property
    exact fun h => ⟨⟨v,h⟩,M.inclusion _⟩
  rw [SmoothManifolds.intrinsicBoundary_iff_chart M.presentation _
    (M.compatible (chart_mem_atlas (CSpace M) x)) x (mem_chart_source _ _),
    SmoothManifolds.mem_modelFace_iff_not_mem_interior]
  change _ ↔ M.model.IsBoundaryPoint x
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
  unfold ModelWithCorners.IsInteriorPoint
  rw [hr,ext_value]

def Adapted (M : Manifold) (i : M → Y) (U : Set Y)
    (e : ModelChart (m+1) .halfSpace Y) :=
  e.source ⊆ U ∧ ∀ x, i x ∈ e.source →
    Change (coords e ∘ i) (extChartAt M.model x) x ∧
    Change (extChartAt M.model x) (coords e ∘ i) x

theorem usual_change (M : Manifold) (p q x : M)
    (hp : x ∈ (extChartAt M.model p).source)
    (hq : x ∈ (extChartAt M.model q).source) :
    Change (extChartAt M.model p) (extChartAt M.model q) x := by
  have hc := M.presentation.smoothStructure.property.1.2 _
    (M.compatible (chart_mem_atlas (CSpace M) p)) _ (M.compatible (chart_mem_atlas (CSpace M) q))
  rw [extChartAt_source] at hp hq
  have ht := SmoothManifolds.chartContDiffAt_of_compatible hc hp hq
  simpa only [show (extChartAt M.model p : M → Euclidean M.dim) =
    coords (chartAt (CSpace M) p) from funext (ext_value p),
    show (extChartAt M.model q : M → Euclidean M.dim) =
    coords (chartAt (CSpace M) q) from funext (ext_value q)] using
    (show Change (coords (chartAt (CSpace M) p)) (coords (chartAt (CSpace M) q)) x from ht)

theorem side_exists (hd : M.dim = m+1) (hi : Topology.IsEmbedding i)
    (ho : IsOpen U) (hu : U ⊆ range i) (x : M) (hx : i x ∈ U) :
    ∃ e : ModelChart (m+1) .halfSpace Y, Adapted M i U e ∧ i x ∈ e.source ∧
      (x ∈ M.model.boundary M ↔ (e (i x)).val ∈ modelFace (m+1) .halfSpace) := by
  let _ : Nonempty M := ⟨x⟩
  let V := i ⁻¹' U
  have hv : IsOpen V := ho.preimage hi.continuous
  have hop : IsOpenMap (V.domRestrict i) := by
    intro s hs
    have op := hv.isOpenEmbedding_subtypeVal.isOpenMap s hs
    obtain ⟨W,hW,he⟩ := hi.isInducing.isOpen_iff.mp op
    rw [show V.domRestrict i = i ∘ Subtype.val from rfl,image_comp,← he,image_preimage_eq_inter_range]
    have sub : W ∩ range i ⊆ U := by
      rintro _ ⟨hw,y,rfl⟩
      obtain ⟨z,_,rfl⟩ := (show y ∈ Subtype.val '' s by rw [← he]; exact hw)
      exact z.property
    rw [show W ∩ range i = W ∩ U from Subset.antisymm
      (subset_inter inter_subset_left sub) (inter_subset_inter_right _ hu)]
    exact hW.inter ho
  let q := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hi.injective.injOn.toPartialEquiv i V) hi.continuous.continuousOn hop hv
  let C := chartAt (CSpace M) x
  obtain ⟨D,g,h,hD,hg,hh,hl,hface,he⟩ := recenter hd (C x)
  let e := q.symm.trans (C.trans D)
  have hsub : e.source ⊆ U := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := (show y ∈ i '' V from hy.1)
    exact hz
  have hmem : i x ∈ e.source := by
    change q x ∈ (q.symm.trans (C.trans D)).source
    refine ⟨q.map_source hx,?_⟩
    change q.symm (q x) ∈ (C.trans D).source
    rw [q.left_inv hx]
    exact ⟨mem_chart_source _ _,hD⟩
  have form (y : M) (hy : i y ∈ e.source) :
      y ∈ (extChartAt M.model x).source ∧ (e (i y)).val = g (extChartAt M.model x y) := by
    have H : q.symm (q y) ∈ (C.trans D).source := hy.2
    rw [q.left_inv (hsub hy)] at H
    refine ⟨by rw [extChartAt_source]; exact H.1,?_⟩
    change (D (C (q.symm (q y)))).val = _
    rw [q.left_inv (hsub hy),he (C y) H.2,ext_value]
  refine ⟨e,⟨hsub,?_⟩,hmem,?_⟩
  · intro y hy
    have eq : ∀ᶠ z in 𝓝 y, (e (i z)).val = g (extChartAt M.model x z) :=
      (hi.continuous.continuousAt.eventually (e.open_source.eventually_mem hy)).mono
        fun z hz => (form z hz).2
    exact ⟨Change.trans (Change.by_map hh (eq.mono fun z hz => (congrArg h hz).trans (hl _)))
        (usual_change M x y y (form y hy).1 (mem_extChartAt_source _)),
      Change.trans (usual_change M y x y (mem_extChartAt_source _) (form y hy).1)
        (Change.by_map hg (eq.mono fun _ hz => hz.symm))⟩
  · rw [← boundary_eq, (form x hmem).2,ext_value,← he _ hD]
    exact (SmoothManifolds.intrinsicBoundary_iff_chart M.presentation C
      (M.compatible (chart_mem_atlas _ _)) x (mem_chart_source _ _)).trans hface

theorem side_near (hi : Topology.IsEmbedding i) (ho : IsOpen U) (hu : U ⊆ range i)
    {x : M} (hx : i x ∈ U) : map i (𝓝 x) = 𝓝 (i x) := by
  rw [hi.map_nhds_eq]
  exact nhdsWithin_eq_nhds.mpr (mem_of_superset (ho.mem_nhds hx) hu)

theorem same_side (hi : Topology.IsEmbedding i) (ho : IsOpen U) (hu : U ⊆ range i)
    {e f : ModelChart (m+1) .halfSpace Y} (he : Adapted M i U e) (hf : Adapted M i U f)
    {y : Y} (h : y ∈ e.source) (k : y ∈ f.source) : ExtendsAt e f y := by
  obtain ⟨x,rfl⟩ := hu (he.1 h)
  exact Change.descend (u := coords e) (v := coords f) (side_near hi ho hu (he.1 h))
    ((he.2 x h).1.trans (hf.2 x k).2)

theorem mixed_side (hi : Topology.IsEmbedding i) (ho : IsOpen U) (hu : U ⊆ range i)
    {F : Y → V d} (hF : Embedded M (F ∘ i))
    {e f : ModelChart (m+1) .halfSpace Y} (he : Adapted M i U e)
    {y : Y} (h : y ∈ e.source) (hf : Change (coords f) F y ∧ Change F (coords f) y)
    (hx : ∀ x, i x = y → M.model.IsInteriorPoint x) :
    ExtendsAt e f y ∧ ExtendsAt f e y := by
  obtain ⟨x,rfl⟩ := hu (he.1 h)
  have hn := side_near hi ho hu (he.1 h)
  have h₁ := change_of_smooth (mem_extChartAt_source (I := M.model) x)
    (hx x rfl) (Eventually.of_forall hF.1)
  have h₂ := local_inverse hF x (hx x rfl)
  exact ⟨Change.descend (u := coords e) (v := coords f) hn
      (((he.2 x h).1.trans h₁).trans (hf.2.pull hi.continuous.continuousAt rfl)),
    Change.descend (u := coords f) (v := coords e) hn
      (((hf.1.pull hi.continuous.continuousAt rfl).trans h₂).trans (he.2 x h).2)⟩

end Side

namespace UnionSpace
variable {a : Alignment T B} {b : Alignment S B} (D : BandMap a b)
def lower (a : Alignment T B) (b : Alignment S B) : Set (Space a b) := {y | y.val.2 < 1/2}
def upper (a : Alignment T B) (b : Alignment S B) : Set (Space a b) := {y | 1/2 < y.val.2}
theorem lo_open : IsOpen (lower a b) := isOpen_lt continuous_subtype_val.snd continuous_const
theorem up_open : IsOpen (upper a b) := isOpen_lt continuous_const continuous_subtype_val.snd

theorem lo_range : lower a b ⊆ range (left a b) := by
  intro y hy
  rcases cover a b y with h|⟨w,rfl⟩
  · exact h
  change (S.height w + 1)/2 < 1/2 at hy
  linarith [(S.interval w).1]

theorem up_range : upper a b ⊆ range (right a b) := by
  intro y hy
  rcases cover a b y with ⟨w,rfl⟩|h
  · change 1/2 < (T.height w + 0)/2 at hy
    linarith [(T.interval w).2]
  exact h

theorem near_middle {e : PatchChart B (Space a b)} (he : SeamPatch D e)
    {y : Space a b} (hy : y ∈ e.source) : 0 < y.val.2 ∧ y.val.2 < 1 := by
  obtain ⟨x,rfl⟩ := he
  obtain ⟨z,_,rfl⟩ := hy
  rw [D.eq]
  dsimp
  have hl := mul_lt_mul_of_pos_left z.2.property.1 D.pos
  have hr := mul_lt_mul_of_pos_left z.2.property.2 D.pos
  constructor <;> linarith [D.small]

def patches : Set (PatchChart B (Space a b)) :=
  {e | Adapted T.W (left a b) (lower a b) e ∨
    Adapted S.W (right a b) (upper a b) e ∨ SeamPatch D e}

theorem lo_patch (x : T.W) (hx : left a b x ∈ lower a b) :
    ∃ e ∈ patches D, left a b x ∈ e.source ∧
      (x ∈ T.W.model.boundary T.W ↔ (e (left a b x)).val ∈ modelFace (B.M.dim+1) .halfSpace) ∧
      Adapted T.W (left a b) (lower a b) e := by
  obtain ⟨e,he,h,k⟩ := side_exists (M := T.W) (m := B.M.dim) (by rw [T.dim,B.dim])
    (left_closed a b).isEmbedding lo_open lo_range x hx
  exact ⟨e,Or.inl he,h,k,he⟩

theorem up_patch (x : S.W) (hx : right a b x ∈ upper a b) :
    ∃ e ∈ patches D, right a b x ∈ e.source ∧
      (x ∈ S.W.model.boundary S.W ↔ (e (right a b x)).val ∈ modelFace (B.M.dim+1) .halfSpace) ∧
      Adapted S.W (right a b) (upper a b) e := by
  obtain ⟨e,he,h,k⟩ := side_exists (M := S.W) (m := B.M.dim) (by rw [S.dim,B.dim])
    (right_closed a b).isEmbedding up_open up_range x hx
  exact ⟨e,Or.inr (Or.inl he),h,k,he⟩

theorem mid_patch (y : Space a b) (hy : y.val.2 = 1/2) :
    ∃ e ∈ patches D, y ∈ e.source ∧ SeamPatch D e := by
  obtain ⟨z,rfl⟩ := D.full y (by rw [hy,show (2:ℝ)*(1/2)-1=0 by norm_num, abs_zero]; exact D.pos)
  exact ⟨seam D z.1,Or.inr (Or.inr ⟨_,rfl⟩),
    (seamChart_source D.emb B.closed z.1 z).mpr (mem_extChartAt_source _),⟨_,rfl⟩⟩

/-- Use the original charts away from the seam and product charts across it.
Mixed overlaps lie in the interiors of the original pieces, where ambient
coordinates recover both charts smoothly. -/
theorem compatible : IsContDiffAtlas ⊤ (patches D) := by
  apply atlas_of_extends
  · intro y
    rcases lt_trichotomy y.val.2 (1/2) with h|h|h
    · obtain ⟨x,rfl⟩ := lo_range (a := a) (b := b) h
      obtain ⟨e,he,hy,_⟩ := lo_patch D x h
      exact ⟨e,he,hy⟩
    · obtain ⟨e,he,hy,_⟩ := mid_patch D y h
      exact ⟨e,he,hy⟩
    · obtain ⟨x,rfl⟩ := up_range (a := a) (b := b) h
      obtain ⟨e,he,hy,_⟩ := up_patch D x h
      exact ⟨e,he,hy⟩
  intro e he f hf y h k
  have l {u v : PatchChart B (Space a b)} (hu : Adapted T.W (left a b) (lower a b) u)
      (hv : SeamPatch D v) (hy : y ∈ u.source) (hz : y ∈ v.source) :
      ExtendsAt u v y ∧ ExtendsAt v u y := by
    apply mixed_side (left_closed a b).isEmbedding lo_open lo_range left_reg hu hy
      (seam_changes D hv hz)
    intro x hx
    have h₁ : y.val.2 < 1/2 := hu.1 hy
    have h₂ := (near_middle D hv hz).1
    rw [← hx] at h₁ h₂
    change (T.height x + 0)/2 < 1/2 at h₁
    change 0 < (T.height x + 0)/2 at h₂
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    change x ∉ T.W.model.boundary T.W
    rw [T.boundary]
    rintro (H|H) <;> linarith
  have r {u v : PatchChart B (Space a b)} (hu : Adapted S.W (right a b) (upper a b) u)
      (hv : SeamPatch D v) (hy : y ∈ u.source) (hz : y ∈ v.source) :
      ExtendsAt u v y ∧ ExtendsAt v u y := by
    apply mixed_side (right_closed a b).isEmbedding up_open up_range right_reg hu hy
      (seam_changes D hv hz)
    intro x hx
    have h₁ : 1/2 < y.val.2 := hu.1 hy
    have h₂ := (near_middle D hv hz).2
    rw [← hx] at h₁ h₂
    change 1/2 < (S.height x + 1)/2 at h₁
    change (S.height x + 1)/2 < 1 at h₂
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    change x ∉ S.W.model.boundary S.W
    rw [S.boundary]
    rintro (H|H) <;> linarith
  rcases he with he|he|he <;> rcases hf with hf|hf|hf
  · exact same_side (left_closed a b).isEmbedding lo_open lo_range he hf h k
  · exact (lt_asymm (show y.val.2 < 1/2 from he.1 h) (hf.1 k)).elim
  · exact (l he hf h k).1
  · exact (lt_asymm (show y.val.2 < 1/2 from hf.1 k) (he.1 h)).elim
  · exact same_side (right_closed a b).isEmbedding up_open up_range he hf h k
  · exact (r he hf h k).1
  · exact (l hf he k h).2
  · exact (r hf he k h).2
  · exact Change.trans (seam_changes D he h).1 (seam_changes D hf k).2

abbrev glued := fromAtlas (lastModel B.M.dim) (lastModel_val _) (patches D) (compatible D)

theorem boundary (y : Space a b) :
    y ∈ (glued D).model.boundary (glued D).carrier ↔ y.val.2 = 0 ∨ y.val.2 = 1 := by
  refine (boundary_eq (glued D) y).symm.trans ?_
  rcases lt_trichotomy y.val.2 (1/2) with h|h|h
  · obtain ⟨x,rfl⟩ := lo_range (a := a) (b := b) h
    obtain ⟨e,he,hy,hb,_⟩ := lo_patch D x h
    refine (fromAtlas_boundary _ _ _ (compatible D) he hy).trans (hb.symm.trans ((T.boundary x).trans ?_))
    change (T.height x + 0)/2 < 1/2 at h
    change _ ↔ (T.height x + 0)/2 = 0 ∨ (T.height x + 0)/2 = 1
    constructor <;> rintro (hx|hx) <;> left <;> linarith
  · obtain ⟨e,he,hy,⟨x,rfl⟩⟩ := mid_patch D y h
    refine (fromAtlas_boundary _ _ _ (compatible D) he hy).trans ?_
    exact iff_of_false (seamChart_interior D.emb B.closed x hy) (by rintro (H|H) <;> linarith)
  · obtain ⟨x,rfl⟩ := up_range (a := a) (b := b) h
    obtain ⟨e,he,hy,hb,_⟩ := up_patch D x h
    refine (fromAtlas_boundary _ _ _ (compatible D) he hy).trans (hb.symm.trans ((S.boundary x).trans ?_))
    change 1/2 < (S.height x + 1)/2 at h
    change _ ↔ (S.height x + 1)/2 = 0 ∨ (S.height x + 1)/2 = 1
    constructor <;> rintro (hx|hx) <;> right <;> linarith

end UnionSpace

section Regularity
variable {M W : Manifold}

theorem coord_smooth {e : Chart W} (he : e ∈ atlas (CSpace W) W.carrier)
    {y : W} (hy : y ∈ e.source) :
    ContMDiffAt W.model 𝓘(ℝ,V W.dim) ∞ (coords e) y := by
  have hm : e ∈ IsManifold.maximalAtlas W.model ∞ W.carrier :=
    IsManifold.subset_maximalAtlas he
  exact (e.contMDiffAt_extend hm hy).congr_of_eventuallyEq
    (Eventually.of_forall fun z => (W.inclusion (e z)).symm)

theorem side_smooth {i : M → W} (hi : Topology.IsEmbedding i)
    {x : M} (hn : map i (𝓝 x) = 𝓝 (i x))
    {e : Chart W} (he : e ∈ atlas (CSpace W) W.carrier)
    (hx : i x ∈ e.source)
    (h : Change (coords e ∘ i) (extChartAt M.model x) x)
    {F : W → V d} (hf : Embedded M (F ∘ i)) :
    ContMDiffAt W.model 𝓘(ℝ,V d) ∞ F (i x) := by
  let _ : Nonempty M := ⟨x⟩
  let j := Function.invFun i
  have hj : Function.LeftInverse j i := Function.leftInverse_invFun hi.injective
  have hc : Change (coords e) (extChartAt M.model x ∘ j) (i x) := by
    apply Change.descend hn
    rwa [Function.comp_assoc, hj.id, Function.comp_id]
  have hs := change_smooth (M := W) hc (coord_smooth (W := W) he hx)
  let c := extChartAt M.model x
  have hv : (c ∘ j) (i x) = c x := congrArg c (hj x)
  have ht : ∀ᶠ y in 𝓝 (i x), j y ∈ c.source ∧ i (j y) = y := by
    rw [← hn]
    apply eventually_map.mpr
    filter_upwards [extChartAt_source_mem_nhds (I := M.model) x] with z hz
    rw [hj z]
    exact ⟨hz,rfl⟩
  let U := {y | j y ∈ c.source ∧ i (j y) = y}
  have hmaps : MapsTo (c ∘ j) U c.target := fun _ hy => c.map_source hy.1
  have hsym : ContMDiffWithinAt 𝓘(ℝ,V M.dim) M.model ∞ c.symm c.target ((c ∘ j) (i x)) := by
    rw [hv]
    exact contMDiffWithinAt_extChartAt_symm_target_self x
  have hj' : ContMDiffAt W.model M.model ∞ j (i x) := by
    apply ((hsym.comp _ hs.contMDiffWithinAt hmaps).contMDiffAt ht).congr_of_eventuallyEq
    exact ht.mono fun _ hy => (c.left_inv hy.1).symm
  apply ((hf.1 _).comp _ hj').congr_of_eventuallyEq
  exact ht.mono fun _ hy => congrArg F hy.2.symm

theorem chart_embedding {i : M → W} (hi : Topology.IsEmbedding i)
    {x : M} {e : Chart W} (he : e ∈ atlas (CSpace W) W.carrier)
    (hx : i x ∈ e.source)
    {f : M → V d} (hf : Embedded M f)
    (u : Change f (coords e ∘ i) x) (v : Change (coords e ∘ i) f x) :
    ContMDiffAt M.model W.model ∞ i x ∧ Function.Injective (mfderiv M.model W.model i x) := by
  have hg := change_smooth (M := M) u (hf.1 x)
  exact chart_criterion W hi.continuous.continuousAt he hx hg (Eventually.of_forall fun _ => rfl)
    (change_injective (M := M) v hg (hf.2.2 x))

theorem chart_side {i : M → W} (hi : Topology.IsEmbedding i)
    {x : M} {e : Chart W} (he : e ∈ atlas (CSpace W) W.carrier)
    (hx : i x ∈ e.source)
    (u : Change (coords e ∘ i) (extChartAt M.model x) x)
    (v : Change (extChartAt M.model x) (coords e ∘ i) x) :
    ContMDiffAt M.model W.model ∞ i x ∧ Function.Injective (mfderiv M.model W.model i x) := by
  have hg := change_smooth (M := M) v contMDiffAt_extChartAt
  apply chart_criterion W hi.continuous.continuousAt he hx hg (Eventually.of_forall fun _ => rfl)
  apply change_injective (M := M) u hg
  rw [mfderiv_extChartAt_self]
  exact Function.injective_id
end Regularity

namespace UnionSpace
variable {a : Alignment T B} {b : Alignment S B} (D : BandMap a b)

theorem smooth : ContMDiff (glued D).model 𝓘(ℝ,V (B.d+1)) ∞
    (fun y : glued D => amb (a := a) (b := b) y) := by
  intro y
  change Space a b at y
  rcases lt_trichotomy y.val.2 (1/2) with h|h|h
  · obtain ⟨x,rfl⟩ := lo_range (a := a) (b := b) h
    obtain ⟨e,he,hy,_,had⟩ := lo_patch D x h
    have hi := (left_closed a b).isEmbedding
    exact side_smooth (M := T.W) (W := glued D) (i := left a b) (x := x) (e := e)
      (F := amb (a := a) (b := b)) hi (side_near hi lo_open lo_range h)
      he hy (had.2 x hy).1 left_reg
  · obtain ⟨e,he,hy,hp⟩ := mid_patch D y h
    exact change_smooth (M := glued D) (seam_changes D hp hy).1
      (coord_smooth (W := glued D) (e := e) he hy)
  · obtain ⟨x,rfl⟩ := up_range (a := a) (b := b) h
    obtain ⟨e,he,hy,_,had⟩ := up_patch D x h
    have hi := (right_closed a b).isEmbedding
    exact side_smooth (M := S.W) (W := glued D) (i := right a b) (x := x) (e := e)
      (F := amb (a := a) (b := b)) hi (side_near hi up_open up_range h)
      he hy (had.2 x hy).1 right_reg

theorem left_embedding : Embedding T.W (glued D) (left a b) := by
  have hi := (left_closed a b).isEmbedding
  let i : T.W → glued D := left a b
  have H (x : T.W) : ContMDiffAt T.W.model (glued D).model ∞ i x ∧
      Function.Injective (mfderiv T.W.model (glued D).model i x) := by
    rcases lt_or_eq_of_le (show (left a b x).val.2 ≤ 1/2 from
      show (T.height x + 0)/2 ≤ 1/2 by linarith [(T.interval x).2]) with hx|hx
    · obtain ⟨e,he,hy,_,had⟩ := lo_patch D x hx
      exact chart_side (W := glued D) (M := T.W) (i := i) (e := e) hi he hy
        (had.2 x hy).1 (had.2 x hy).2
    · obtain ⟨e,he,hy,hp⟩ := mid_patch D _ hx
      obtain ⟨u,v⟩ := seam_changes D hp hy
      exact chart_embedding (W := glued D) (M := T.W) (i := i) (e := e)
        hi he hy (left_reg (a := a) (b := b))
        (v.pull hi.continuous.continuousAt rfl) (u.pull hi.continuous.continuousAt rfl)
  exact ⟨⟨fun x => (H x).1,fun x => (H x).2⟩,hi⟩

theorem right_embedding : Embedding S.W (glued D) (right a b) := by
  have hi := (right_closed a b).isEmbedding
  let i : S.W → glued D := right a b
  have H (x : S.W) : ContMDiffAt S.W.model (glued D).model ∞ i x ∧
      Function.Injective (mfderiv S.W.model (glued D).model i x) := by
    rcases lt_or_eq_of_le (show 1/2 ≤ (right a b x).val.2 from
      show 1/2 ≤ (S.height x + 1)/2 by linarith [(S.interval x).1]) with hx|hx
    · obtain ⟨e,he,hy,_,had⟩ := up_patch D x hx
      exact chart_side (W := glued D) (M := S.W) (i := i) (e := e) hi he hy
        (had.2 x hy).1 (had.2 x hy).2
    · obtain ⟨e,he,hy,hp⟩ := mid_patch D _ hx.symm
      obtain ⟨u,v⟩ := seam_changes D hp hy
      exact chart_embedding (W := glued D) (M := S.W) (i := i) (e := e)
        hi he hy (right_reg (a := a) (b := b))
        (v.pull hi.continuous.continuousAt rfl) (u.pull hi.continuous.continuousAt rfl)
  exact ⟨⟨fun x => (H x).1,fun x => (H x).2⟩,hi⟩

def build : Join a b where
  W := glued D
  dim := congrArg (·+1) B.dim
  compact := compact a b
  space := fun y : Space a b => y.val.1
  height := fun y : Space a b => y.val.2
  boundary := boundary D
  smooth := smooth D
  inj := amb_inj (a := a) (b := b)
  i := left a b
  j := right a b
  left := left_embedding D
  right := right_embedding D
  cover := cover a b
  il := fun _ => rfl
  ir := fun _ => rfl
  hl := fun w => show (T.height w + 0)/2 = T.height w / 2 by rw [add_zero]
  hr := fun _ => rfl

end UnionSpace

theorem alignment_exists {z : ℝ} (h : Collar T B z) : Nonempty (Alignment T B) := by
  obtain ⟨_,_,_,hd,hq,hr,_⟩ := h
  exact ⟨hr.symm,hd.symm,hq.symm⟩

/-- Concatenate two traces along a common structured end, keeping both pieces. -/
theorem glue : NormalTransportSpec.glue := by
  intro g n X _ A B C T S ha ht hs hc
  obtain ⟨a⟩ := alignment_exists ht
  obtain ⟨b⟩ := alignment_exists hs
  obtain ⟨D⟩ := product_chart a b ht hs
  exact (build D).assemble ha ht hs hc

end IndexGeometry.TOP05.TraceGlue
