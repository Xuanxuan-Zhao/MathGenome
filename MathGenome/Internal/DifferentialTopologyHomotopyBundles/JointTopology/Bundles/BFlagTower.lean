import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFlagTower
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjection
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BOrtho
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Batteries.Tactic.OpenPrivate

noncomputable section
open Module Bundle Filter Topology Set
open scoped Bundle
namespace JointTopology.Bundles.FlagTower
open Frames
universe u v
variable {𝕜 : Type} [RCLike 𝕜] {X : Type u} [TopologicalSpace X]
  {Y : Type v} [TopologicalSpace Y] {V : VBundle 𝕜 X} (m : V.Metric)
  {k n l : ℕ} {x : X} {S T : Submodule 𝕜 (V.E x)}

private theorem orthFacts (x : X) (S : Submodule 𝕜 (V.E x)) :
    Disjoint S (perp m x S) ∧ finrank 𝕜 S + finrank 𝕜 (perp m x S) = V.rank ∧
    (∃ P : End 𝕜 (V.E x), ∀ v, P v ∈ S ∧ v - P v ∈ perp m x S) ∧
    ∀ T : Submodule 𝕜 (V.E x), S ≤ T →
      S ⊔ (T ⊓ perp m x S) = T := by
  have hd := (VectorBundle.continuousLinearEquivAt 𝕜 V.F V.E x).toLinearEquiv.finrank_eq
  let : InnerProductSpace.Core 𝕜 (V.E x) := metricCore V m x
  let : NormedAddCommGroup (V.E x) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := 𝕜)
  let : InnerProductSpace 𝕜 (V.E x) := InnerProductSpace.ofCore (metricCore V m x).toCore
  refine ⟨S.orthogonal_disjoint, S.finrank_add_finrank_orthogonal.trans hd,
    ⟨S.projection _ S.isCompl_orthogonal, fun v => ⟨Submodule.projection_apply_mem S.isCompl_orthogonal v,
      Submodule.sub_projection_mem S.isCompl_orthogonal v⟩⟩, ?_⟩
  intro T h
  rw [inf_comm]
  exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection h

def proj (S : Submodule 𝕜 (V.E x)) := (orthFacts m x S).2.2.1.choose
lemma parts (S : Submodule 𝕜 (V.E x)) (v : V.E x) :
    proj m S v ∈ S ∧ v - proj m S v ∈ perp m x S :=
  (orthFacts m x S).2.2.1.choose_spec v
lemma unique (S : Submodule 𝕜 (V.E x)) {v w : V.E x} (hw : w ∈ S)
    (h : v - w ∈ perp m x S) : proj m S v = w := by
  apply sub_eq_zero.mp
  apply (Submodule.disjoint_def.mp (orthFacts m x S).1) _ (S.sub_mem (parts m S v).1 hw)
  simpa using (perp m x S).sub_mem h (parts m S v).2

lemma fixP (S : Submodule 𝕜 (V.E x)) {v} (h : v ∈ S) : proj m S v = v :=
  unique m S h (by simp)

lemma swap {v w : V.E x} (h : m.inner x w v = 0) : m.inner x v w = 0 := by
  rw [← m.symm,h,star_zero]

lemma addP (h : T ≤ perp m x S) (v : V.E x) :
    proj m (S ⊔ T) v = proj m S v + proj m T v := by
  apply unique m _ (Submodule.add_mem_sup (parts m S v).1 (parts m T v).1)
  intro w hw
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hw
  apply swap
  rw [m.add]
  have aux (c d : V.E x) (hc : m.inner x c (v - d) = 0)
      (z : V.E x) (hz : m.inner x c z = 0) : m.inner x (v - (d + z)) c = 0 := by
    apply swap
    rw [← sub_sub,sub_eq_add_neg (v - d),m.add,hc,← neg_one_smul 𝕜 z,m.smul,hz,mul_zero,add_zero]
  rw [aux a _ ((parts m S v).2 a ha) _ (h (parts m T v).1 a ha), zero_add,add_comm]
  exact aux b _ ((parts m T v).2 b hb) _ (swap m (h hb _ (parts m S v).1))

lemma dimSup (h : T ≤ perp m x S) :
    finrank 𝕜 (S ⊔ T : Submodule 𝕜 (V.E x)) = finrank 𝕜 S + finrank 𝕜 T := by
  have H := Submodule.finrank_sup_add_finrank_inf_eq S T
  have d : Disjoint S T := (orthFacts m x S).1.mono_right h
  rw [d.eq_bot,finrank_bot,add_zero] at H
  exact H

section algebra
variable {A : Type} [AddCommGroup A] [Module 𝕜 A] (L : Fin k → Line 𝕜 A)
lemma start : initial L 0 = ⊥ := by simp [initial]
lemma step (i : Fin k) : initial L (i.val+1) = initial L i.val ⊔ (L i).val := by
  unfold initial
  apply le_antisymm
  · refine iSup_le fun j => iSup_le fun hj => ?_
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
    · exact le_sup_of_le_left (le_iSup₂_of_le j h le_rfl)
    · rw [Fin.ext h]; exact le_sup_right
  · exact sup_le (iSup_le fun j => iSup_le fun h =>
      le_iSup₂_of_le j (Nat.lt_succ_of_lt h) le_rfl)
      (le_iSup₂_of_le i (Nat.lt_succ_self _) le_rfl)
end algebra

variable {f : C(Y,X)}
lemma dims (a : Stage m f k) (j : ℕ) (h : j ≤ k) :
    finrank 𝕜 (initial a.lines j) = j := by
  induction j with
  | zero => simp [start]
  | succ j ih =>
    let i : Fin k := ⟨j,h⟩
    rw [step a.lines i,dimSup m (a.allowed i),(a.lines i).property,ih (by omega)]

lemma diffDim (h : S ≤ T) : finrank 𝕜 S +
    finrank 𝕜 (T ⊓ perp m x S : Submodule 𝕜 (V.E x)) = finrank 𝕜 T := by
  rw [← dimSup m (S := S) (T := T ⊓ perp m x S) inf_le_right,
    (orthFacts m x S).2.2.2 T h]

def sequence (a : Flags (V := V) f) (i : Fin V.rank) : Line 𝕜 (V.E (f a.base)) :=
  ⟨a.flag.spaces i.succ ⊓ perp m _ (a.flag.spaces i.castSucc), by
    have h := diffDim m (a.flag.nested (Fin.castSucc_le_succ i))
    rw [a.flag.dim,a.flag.dim] at h
    exact Nat.add_left_cancel h⟩

lemma recover (a : Flags (V := V) f) (j : Fin (V.rank+1)) :
    a.flag.spaces j = initial (sequence m a) j.val := by
  induction j using Fin.induction with
  | zero =>
    rw [Fin.val_zero,start]
    exact Submodule.finrank_eq_zero.mp (a.flag.dim _)
  | succ i ih =>
    rw [Fin.val_succ,step,← Fin.val_castSucc i,← ih]
    exact ((orthFacts m _ _).2.2.2 _ (a.flag.nested (Fin.castSucc_le_succ i))).symm

def forward (a : Flags (V := V) f) : Stage m f V.rank :=
  ⟨a.base,sequence m a,fun i => by
    rw [← Fin.val_castSucc i,← recover]
    exact inf_le_right⟩

def backward (a : Stage m f V.rank) : Flags (V := V) f :=
  ⟨a.base, fun i => initial a.lines i.val, fun _ _ h =>
    iSup_le fun j => iSup_le fun hj => le_iSup₂_of_le j (lt_of_lt_of_le hj h) le_rfl,
    fun j => dims m a j.val (Nat.le_of_lt_succ j.isLt)⟩

lemma left : Function.LeftInverse (backward m (f := f)) (forward m) := by
  intro a
  exact congrArg (Flags.mk a.base) (flag_ext (funext fun j => (recover m a j).symm))

lemma right : Function.RightInverse (backward m (f := f)) (forward m) := by
  intro a
  have h : sequence m (backward m a) = a.lines := by
    funext i
    apply Subtype.ext
    symm
    refine Submodule.eq_of_le_of_finrank_eq (le_inf ?_ (a.allowed i))
      ((a.lines i).property.trans (sequence m (backward m a) i).property.symm)
    change _ ≤ initial a.lines (i.val+1)
    rw [step]; exact le_sup_right
  unfold forward
  generalize_proofs d
  change Stage.mk a.base _ _ = _
  revert d
  rw [h]
  intro
  rfl

open private graph_mem from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BOrtho

private lemma graph_inj (e : (Std 𝕜 k × Std 𝕜 l) ≃ₗ[𝕜] Std 𝕜 n) :
    Function.Injective (graphChart e) := by
  intro a b h
  apply Matrix.toLin'.injective
  apply LinearMap.ext; intro v; funext i
  have hm := (graph_mem e a _).mpr ⟨v,rfl⟩
  rw [h,graph_mem] at hm
  obtain ⟨u,hu⟩ := hm
  obtain ⟨rfl,hv⟩ := Prod.mk.inj (e.injective hu)
  exact congrFun hv.symm i

private lemma patch (D : Y → Submodule 𝕜 (Std 𝕜 n)) (hd : Continuous D) (y : Y) :
    ∃ (U : Set Y), IsOpen U ∧ y ∈ U ∧
      ∃ (r : ℕ) (A : U → Matrix (Fin n) (Fin r) 𝕜), Continuous A ∧
        (∀ z, Function.Injective (A z).mulVec) ∧
        ∀ z, LinearMap.range (A z).mulVecLin = D z.val := by
  classical
  obtain ⟨T,hT⟩ := exists_isCompl (D y)
  let k := finrank 𝕜 (D y)
  let l := finrank 𝕜 T
  let b := (finBasis 𝕜 (D y)).equivFun.symm
  let c := (finBasis 𝕜 T).equivFun.symm
  let e : (Std 𝕜 k × Std 𝕜 l) ≃ₗ[𝕜] Std 𝕜 n :=
    (b.prodCongr c).trans (Submodule.prodEquivOfIsCompl _ _ hT)
  have h0 : graphChart e 0 = D y := by
    ext w
    rw [graph_mem]
    simp only [map_zero,LinearMap.zero_apply]
    have he (v : Std 𝕜 k) : e (v,0) = (b v).val := by
      change (b v).val + (c 0).val = _
      simp
    constructor
    · rintro ⟨v,rfl⟩
      rw [he]
      exact (b v).property
    · intro h
      exact ⟨b.symm ⟨w,h⟩,by rw [he,b.apply_symm_apply]⟩
  have op (W : Set (Matrix (Fin l) (Fin k) 𝕜)) (hw : IsOpen W) :
      IsOpen (D ⁻¹' (graphChart e '' W)) :=
    IsOpen.preimage hd (show IsOpen (graphChart e '' W) from TopologicalSpace.isOpen_generateFrom_of_mem ⟨k,l,e,W,hw,rfl⟩)
  let U := D ⁻¹' (graphChart e '' univ)
  have ex (z : U) : ∃ t, graphChart e t = D z.val := by
    obtain ⟨t,_,ht⟩ := z.property
    exact ⟨t,ht⟩
  choose t ht using ex
  have ct : Continuous t := by
    rw [continuous_def]
    intro W hw
    convert (op W hw).preimage (continuous_subtype_val (p := fun z => z ∈ U)) using 1
    ext z
    change t z ∈ W ↔ D z.val ∈ graphChart e '' W
    rw [← ht]
    exact ⟨fun h => ⟨_,h,rfl⟩,by rintro ⟨w,hw,he⟩; rwa [← graph_inj e he]⟩
  let B (z : U) := e.toLinearMap.comp ((LinearMap.id : Std 𝕜 k →ₗ[𝕜] _).prod (Matrix.toLin' (t z)))
  let A (z : U) := LinearMap.toMatrix' (B z)
  have ca (v : Std 𝕜 k) : Continuous fun z => B z v :=
    e.toContinuousLinearEquiv.continuous.comp
      (continuous_const.prodMk (ct.matrix_mulVec continuous_const))
  refine ⟨U,op _ isOpen_univ,⟨0,mem_univ _,h0⟩,k,A,
    continuous_matrix fun i j => (continuous_apply i).comp (ca (Pi.single j 1)),?_,?_⟩
  · intro z u v h
    change Matrix.toLin' (LinearMap.toMatrix' (B z)) u =
      Matrix.toLin' (LinearMap.toMatrix' (B z)) v at h
    rw [Matrix.toLin'_toMatrix'] at h
    exact congrArg Prod.fst (e.injective h)
  · intro z
    change LinearMap.range (Matrix.toLin' (LinearMap.toMatrix' (B z))) = _
    rw [Matrix.toLin'_toMatrix',← ht]
    ext w
    exact (graph_mem e (t z) w).symm

lemma range_cont (D : Y → Submodule 𝕜 (Std 𝕜 n))
    (P : Y → End 𝕜 (Std 𝕜 n))
    (mem : ∀ y v, P y v ∈ D y) (fix : ∀ y v, v ∈ D y → P y v = v)
    (hc : ∀ v, Continuous fun y => P y v)
    (hd : ∀ y z, finrank 𝕜 (D y) = finrank 𝕜 (D z)) : Continuous D := by
  apply continuous_iff_continuousAt.mpr
  intro y
  let A (z : Y) := P z - P y + LinearMap.id
  have ca (v) : Continuous fun z => A z v :=
    ((hc v).sub continuous_const).add continuous_const
  have cd : Continuous fun z => LinearMap.det (A z) := by
    simp_rw [← LinearMap.det_toMatrix']
    exact (continuous_matrix (fun i j => (continuous_apply i).comp
      (ca (Pi.single j 1))) (f := fun z => LinearMap.toMatrix' (A z))).matrix_det
  let U := {z | LinearMap.det (A z) ≠ 0}
  have op : IsOpen U := isOpen_ne_fun cd continuous_const
  have hy : y ∈ U := by simp [U,A]
  let g (z : U) := (A z.val).equivOfDetNeZero z.property
  have cg : Continuous g := gl_cont fun v => (ca v).comp continuous_subtype_val
  apply (op.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨y,hy⟩) (g := D)).mp
  have eq : D ∘ Subtype.val (p := fun z => z ∈ U) =
      fun z => (D y).map (g z).toLinearMap := by
    funext z
    symm
    refine Submodule.eq_of_le_of_finrank_eq ?_
      (((g z).submoduleMap (D y)).finrank_eq.symm.trans (hd _ _))
    rintro _ ⟨v,hv,rfl⟩
    change P z.val v - P y v + v ∈ D z.val
    rw [fix y v hv,sub_add_cancel]
    exact mem _ _
  rw [eq]
  exact (subspace_action.comp (cg.prodMk continuous_const)).continuousAt

section coordinates
variable {p : Y → X} (b : ∀ y, Std 𝕜 V.rank ≃ₗ[𝕜] V.E (p y))
  (D : ∀ y, Submodule 𝕜 (V.E (p y)))

def coordSpace (y : Y) := (D y).map (b y).symm.toLinearMap

def coordProj (y : Y) : End 𝕜 (Std 𝕜 V.rank) :=
  (b y).symm.toLinearMap.comp ((proj m (D y)).comp (b y).toLinearMap)

lemma space_cont (hc : ∀ v, Continuous fun y => coordProj m b D y v)
    (hd : ∀ y z, finrank 𝕜 (D y) = finrank 𝕜 (D z)) : Continuous (coordSpace b D) := by
  apply range_cont _ (coordProj m b D) _ _ hc
  · intro y z
    exact ((b y).symm.submoduleMap (D y)).finrank_eq.symm.trans
      ((hd y z).trans ((b z).symm.submoduleMap (D z)).finrank_eq)
  · exact fun y v => ⟨_,(parts m _ _).1,rfl⟩
  · rintro y _ ⟨v,hv,rfl⟩
    change (b y).symm (proj m (D y) (b y ((b y).symm v))) = _
    rw [LinearEquiv.apply_symm_apply,fixP m _ hv]
    rfl

lemma proj_cont (ho : ∀ y v w, m.inner (p y) (b y v) (b y w) = pairing v w)
    (hc : Continuous (coordSpace b D)) (v : Std 𝕜 V.rank) :
    Continuous fun y => coordProj m b D y v := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨U,op,hy,r,A,ca,hi,hr⟩ := patch _ hc y
  obtain ⟨cp,_,hp⟩ := Projection.orthogonal A ca hi
  apply (op.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨y,hy⟩)
    (g := fun y => coordProj m b D y v)).mp
  suffices h : Continuous fun z : U => coordProj m b D z.val v from h.continuousAt
  refine (cp.matrix_mulVec (continuous_const (y := v))).congr ?_
  intro z
  let P := (Projection.ortho (A z)).mulVecLin
  have H := hp z
  change (∀ w, P (P w) = P w) ∧ LinearMap.range P = _ ∧ _ at H
  have hm (w) : w ∈ LinearMap.range (A z).mulVecLin ↔ b z.val w ∈ D z.val := by
    rw [hr,coordSpace,Submodule.mem_map_equiv]
    rfl
  symm
  change (b z.val).symm (proj m (D z.val) (b z.val v)) = P v
  apply (b z.val).symm_apply_eq.mpr
  apply unique
  · exact (hm _).mp (H.2.1 ▸ (show P v ∈ LinearMap.range P from ⟨v,rfl⟩))
  · intro w hw
    obtain ⟨u,rfl⟩ := (b z.val).surjective w
    rw [← map_sub,ho]
    apply (H.2.2 _).mp _ _ ((hm u).mpr hw)
    change P (v - P v) = 0
    rw [map_sub,H.1,sub_self]

lemma change_cont (c : ∀ y, V.E (p y) ≃ₗ[𝕜] Std 𝕜 V.rank)
    (hg : Continuous fun y => (b y).trans (c y)) :
    Continuous (coordSpace b D) ↔ Continuous fun y => (D y).map (c y).toLinearMap := by
  constructor
  · intro h
    refine (subspace_action.comp (hg.prodMk h)).congr ?_
    intro y
    symm
    change _ = ((D y).map (b y).symm.toLinearMap).map ((b y).trans (c y)).toLinearMap
    rw [map_comp,← LinearEquiv.trans_assoc,LinearEquiv.symm_trans_self,LinearEquiv.refl_trans]
  · intro h
    refine (subspace_action.comp ((gl_symm hg).prodMk h)).congr ?_
    intro y
    symm
    change _ = ((D y).map (c y).toLinearMap).map ((c y).symm.trans (b y).symm).toLinearMap
    rw [map_comp,← LinearEquiv.trans_assoc,
      LinearEquiv.self_trans_symm,LinearEquiv.refl_trans]
    rfl
end coordinates

section regular
variable {p : Y → X}
abbrev Patch (p : Y → X) (e : Chart V) := {y // p y ∈ e.baseSet}

def orthoFrame (p : Y → X) (e : Chart V) [MemTrivializationAtlas e]
    (y : Patch p e) : Std 𝕜 V.rank ≃ₗ[𝕜] V.E (p y.val) :=
  (gs_chart V e m).choose ⟨p y.val,y.property⟩

def Good (p : Y → X) (D : ∀ y, Submodule 𝕜 (V.E (p y))) : Prop :=
  ∀ (e : Chart V) [MemTrivializationAtlas e] (v : Std 𝕜 V.rank),
    Continuous fun y : Patch p e =>
      coordProj m (p := fun z : Patch p e => p z.val) (orthoFrame m p e)
        (fun z => D z.val) y v

variable {D R : ∀ y, Submodule 𝕜 (V.E (p y))}

def Regular (p : Y → X) (D : ∀ y, Submodule 𝕜 (V.E (p y))) : Prop :=
  ∀ (e : Chart V) [MemTrivializationAtlas e], Continuous fun y : Patch p e =>
    (D y.val).map (coordinates V e (p y.val) y.property).toLinearMap

lemma frameChange (hp : Continuous p) (e : Chart V) [MemTrivializationAtlas e] :
    Continuous fun y : Patch p e =>
      (orthoFrame m p e y).trans (coordinates V e (p y.val) y.property) :=
  (gs_chart V e m).choose_spec.2.comp
    ((hp.comp (continuous_subtype_val (p := fun y => p y ∈ e.baseSet))).subtype_mk
      (fun y => y.property))

lemma fromRegular (hp : Continuous p) (h : Regular (V := V) p D) : Good m p D := by
  intro e he
  apply proj_cont
  · exact fun y => (gs_chart V e m).choose_spec.1 ⟨p y.val,y.property⟩
  · exact (change_cont _ _ _ (frameChange m hp e)).mpr (h e)

lemma toRegular (hp : Continuous p) (h : Good m p D)
    (hd : ∀ y z, finrank 𝕜 (D y) = finrank 𝕜 (D z)) : Regular (V := V) p D := by
  intro e he
  apply (change_cont (p := fun y : Patch p e => p y.val) (orthoFrame m p e)
    (fun y => D y.val) _ (frameChange m hp e)).mp
  exact space_cont m _ _ (h e) (fun _ _ => hd _ _)

lemma goodSup (h : Good m p D) (g : Good m p R) (o : ∀ y, R y ≤ perp m _ (D y)) :
    Good m p (fun y => D y ⊔ R y) := by
  intro e he v
  refine ((h e v).add (g e v)).congr ?_
  intro y
  simp only [Pi.add_apply,coordProj, LinearMap.comp_apply, LinearEquiv.coe_coe, addP m (o _),map_add]

lemma goodDiff (h : Good m p D) (g : Good m p R) (o : ∀ y, D y ≤ R y) :
    Good m p (fun y => R y ⊓ perp m _ (D y)) := by
  intro e he v
  refine ((g e v).sub (h e v)).congr ?_
  intro y
  have a (z) (w : V.E (p z)) : proj m (R z) w - proj m (D z) w =
      proj m (R z ⊓ perp m _ (D z)) w := by
    have H := addP m (S := D z) (T := R z ⊓ perp m _ (D z)) inf_le_right w
    rw [(orthFacts m _ _).2.2.2 _ (o z)] at H
    rw [H,add_sub_cancel_left]
  simp only [Pi.sub_apply,coordProj,LinearMap.comp_apply,LinearEquiv.coe_coe,← map_sub,a]

lemma goodTop (p : Y → X) : Good m p (fun _ => ⊤) := by
  intro e he v
  refine (continuous_const (y := v)).congr ?_
  intro y
  simp only [coordProj,LinearMap.comp_apply,LinearEquiv.coe_coe,
    fixP m ⊤ (Submodule.mem_top),LinearEquiv.symm_apply_apply]

lemma goodBot (p : Y → X) : Good m p (fun _ => ⊥) := by
  intro e he v
  refine (continuous_const (y := 0)).congr ?_
  intro y
  have H (x : X) (w : V.E x) : proj m (⊥ : Submodule 𝕜 (V.E x)) w = 0 :=
    (parts m ⊥ w).1
  simp only [coordProj,LinearMap.comp_apply,LinearEquiv.coe_coe,H,map_zero]

lemma proj_section (hp : Continuous p) (h : Good m p D)
    {Z : Type*} [TopologicalSpace Z] (q : Z → Y) (hq : Continuous q)
    (w : ∀ z, V.E (p (q z)))
    (hw : Continuous fun z => (⟨p (q z),w z⟩ : V.Total)) :
    Continuous fun z => (⟨p (q z),proj m (D (q z)) (w z)⟩ : V.Total) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let e := trivializationAt V.F V.E (p (q z))
  let U := {a | p (q a) ∈ e.baseSet}
  have op : IsOpen U := e.open_baseSet.preimage (hp.comp hq)
  have hz : z ∈ U := FiberBundle.mem_baseSet_trivializationAt _ _ _
  apply (op.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z,hz⟩)
    (g := fun z => (⟨p (q z),proj m (D (q z)) (w z)⟩ : V.Total))).mp
  let t : U → Patch p e := fun a => ⟨q a.val,a.property⟩
  have ht : Continuous t := (hq.comp continuous_subtype_val).subtype_mk _
  let A := coordProj m (p := fun y : Patch p e => p y.val) (orthoFrame m p e)
    (fun y => D y.val)
  have ca : Continuous fun y => LinearMap.toMatrix' (A y) :=
    continuous_matrix fun i j => (continuous_apply i).comp (h e (Pi.single j 1))
  have cg := (frameChange m hp e).comp ht
  have cw := to_std V e (x := fun a : U => p (q a.val)) (fun a => a.property)
    (v := fun a => w a.val) (hw.comp continuous_subtype_val)
  have cd := (ca.comp ht).matrix_mulVec (gl_eval (gl_symm cg) cw)
  simp only [Function.comp_apply, ← Matrix.toLin'_apply,Matrix.toLin'_toMatrix',
    LinearEquiv.symm_trans_apply] at cd
  have ce := gl_eval cg cd
  have cf := from_std V e (x := fun a : U => p (q a.val))
    ((hp.comp hq).comp continuous_subtype_val) (fun a => a.property) ce
  simp only [Function.comp_apply,t,A,coordProj,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply] at cf
  exact cf.continuousAt

lemma subbundle (hp : Continuous p) (h : Good m p D)
    (hd : ∀ y z, finrank 𝕜 (D y) = finrank 𝕜 (D z)) :
    Projection.Subbundle (V.pullback ⟨p,hp⟩) D := by
  let W := V.pullback (⟨p,hp⟩ : C(Y,X))
  let P : ∀ y, End 𝕜 (W.E y) := fun y => proj m (D y)
  have hc : Continuous (fun a : W.Total => (⟨a.1,P a.1 a.2⟩ : W.Total)) := by
    have q := Pullback.continuous_proj V.F V.E p
    exact (inducing_pullbackTotalSpaceEmbedding V.F V.E p).continuous_iff.mpr
      (q.prodMk (proj_section m hp h _ q (fun a => a.2) (Pullback.continuous_lift V.F V.E p)))
  have hr (y) : LinearMap.range (P y) = D y := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact (parts m _ _).1
    · intro v hv
      exact ⟨v,fixP m _ hv⟩
  have hs := (Projection.projection W P hc (fun y v => fixP m (D y) (parts m _ v).1)
    (fun y => Eventually.of_forall fun z => by rw [hr,hr]; exact hd _ _)).1
  simp_rw [hr] at hs
  exact hs
end regular

lemma stageCoords : Continuous (fun a : Stage m f k =>
    (a.base, fun i => (⟨f a.base,a.lines i⟩ : Projective V))) :=
  continuous_induced_dom

lemma flagCoords : Continuous (fun a : Flags (V := V) f =>
    (a.base,(⟨f a.base,a.flag⟩ : Flag V))) :=
  continuous_induced_dom

lemma lineGood (i : Fin k) :
    Good m (fun a : Stage m f k => f a.base) (fun a => (a.lines i).val) := by
  apply fromRegular m (f.continuous.comp (stageCoords m).fst)
  intro e he
  have hc := (continuous_apply i).comp (stageCoords (f := f) m).snd
  let t : Patch (fun a : Stage m f k => f a.base) e →
      {a : Projective V // a.base ∈ e.baseSet} :=
    fun z => ⟨⟨f z.val.base,z.val.lines i⟩,z.property⟩
  have ht : Continuous t := (hc.comp continuous_subtype_val).subtype_mk _
  exact continuous_subtype_val.comp ((chart_out V Projective.base (lineCoordinates V) e).comp ht).snd

lemma flagGood (i : Fin (V.rank+1)) :
    Good m (fun a : Flags (V := V) f => f a.base) (fun a => a.flag.spaces i) := by
  apply fromRegular m (f.continuous.comp flagCoords.fst)
  intro e he
  let t : Patch (fun a : Flags (V := V) f => f a.base) e →
      {a : Flag V // a.base ∈ e.baseSet} :=
    fun z => ⟨⟨f z.val.base,z.val.flag⟩,z.property⟩
  have ht : Continuous t := (flagCoords.snd.comp continuous_subtype_val).subtype_mk _
  have hc := ((chart_out V Flag.base (flagCoordinates V) e).comp ht).snd
  exact (continuous_apply i).comp (continuous_induced_rng.mp hc)

lemma sequenceGood (i : Fin V.rank) :
    Good m (fun a : Flags (V := V) f => f a.base) (fun a => (sequence m a i).val) :=
  goodDiff m (flagGood m i.castSucc) (flagGood m i.succ)
    (fun a => a.flag.nested (Fin.castSucc_le_succ i))

lemma sumGood (j : ℕ) (hj : j ≤ k) :
    Good m (fun a : Stage m f k => f a.base) (fun a => initial a.lines j) := by
  induction j with
  | zero => simp only [start]; exact goodBot m _
  | succ j ih =>
    let i : Fin k := ⟨j,hj⟩
    rw [show (fun a : Stage m f k => initial a.lines (j+1)) =
        (fun a => initial a.lines j ⊔ (a.lines i).val) from funext fun a => step a.lines i]
    exact goodSup m (ih (by omega)) (lineGood m i) (fun a => a.allowed i)

lemma forward_cont : Continuous (forward (f := f) m) := by
  apply continuous_induced_rng.mpr
  apply flagCoords.fst.prodMk
  apply continuous_pi
  intro i
  apply chart_in V Projective.base (lineCoordinates V)
    (fun a : Flags (V := V) f => ⟨f a.base,sequence m a i⟩)
    (f.continuous.comp (flagCoords (V := V) (f := f)).fst)
  intro e he
  exact (toRegular m (f.continuous.comp flagCoords.fst) (sequenceGood m i)
    (fun a b => (sequence m a i).property.trans (sequence m b i).property.symm) e).subtype_mk _

lemma backward_cont : Continuous (backward (f := f) m) := by
  apply continuous_induced_rng.mpr
  apply (stageCoords m).fst.prodMk
  apply chart_in V Flag.base (flagCoordinates V)
    (fun a : Stage m f V.rank => ⟨f a.base,(backward m a).flag⟩)
    (f.continuous.comp (stageCoords (f := f) (k := V.rank) m).fst)
  intro e he
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  have hi : i.val ≤ V.rank := Nat.le_of_lt_succ i.isLt
  exact toRegular m (f.continuous.comp (stageCoords m).fst) (sumGood m i.val hi)
    (fun a b => (dims m a _ hi).trans (dims m b _ hi).symm) e

lemma remaining (f : C(Y,X)) (k : ℕ) : Remaining m f k := by
  have h := goodDiff m (sumGood (f := f) m k (le_refl k)) (goodTop m _) (fun _ => le_top)
  simp only [top_inf_eq] at h
  have d (a : Stage m f k) :
      finrank 𝕜 (perp m (f a.base) (initial a.lines k)) + k = V.rank := by
    have H := (orthFacts m _ (initial a.lines k)).2.1
    rw [dims m a k le_rfl,add_comm] at H
    exact H
  exact ⟨f.continuous.comp (stageCoords m).fst,
    subbundle m _ h (fun a b => Nat.add_right_cancel ((d a).trans (d b).symm)),d⟩

def empty (f : C(Y,X)) : Stage m f 0 ≃ₜ Y where
  toFun := Stage.base
  invFun y := ⟨y,Fin.elim0,fun i => Fin.elim0 i⟩
  left_inv := by
    rintro ⟨y,L,h⟩
    have e : L = Fin.elim0 := funext fun i => Fin.elim0 i
    subst L
    rfl
  right_inv _ := rfl
  continuous_toFun := (stageCoords m).fst
  continuous_invFun := continuous_induced_rng.mpr
    (continuous_id.prodMk (continuous_pi fun i => Fin.elim0 i))

theorem splitting : Statement.{u,v} := by
  intro K _ B _ Z _ W g q
  have hc : Continuous fun a : Flags (V := W) q => q a.base :=
    q.continuous.comp flagCoords.fst
  refine ⟨⟨empty g q,fun _ => rfl⟩,fun k _ => remaining g q k,
    ⟨⟨forward g,backward g,left g,right g⟩,forward_cont g,backward_cont g⟩,
    sequence g,hc,fun a => ⟨(forward g a).allowed,rfl⟩,recover g,fun _ _ => rfl,?_,?_⟩
  · intro a
    apply Submodule.eq_top_of_finrank_eq
    exact (dims g (forward g a) W.rank le_rfl).trans
      (VectorBundle.continuousLinearEquivAt K W.F W.E (q a.base)).toLinearEquiv.finrank_eq.symm
  · intro i
    exact subbundle g hc (sequenceGood g i)
      (fun a b => (sequence g a i).property.trans (sequence g b i).property.symm)

/-! Explicit transition maps for the incidence model. -/

lemma truncate_initial (a : Stage m f (k+1)) (j : ℕ) (hj : j ≤ k) :
    initial (fun i : Fin k => a.lines i.castSucc) j = initial a.lines j := by
  induction j with
  | zero => rw [start,start]
  | succ j ih =>
    let i : Fin k := ⟨j,hj⟩
    rw [step _ i,show initial a.lines (j+1) = initial a.lines j ⊔ (a.lines i.castSucc).val from step a.lines i.castSucc]
    exact congrArg (· ⊔ (a.lines i.castSucc).val) (ih (by omega))

def truncate (a : Stage m f (k+1)) : Stage m f k :=
  ⟨a.base,fun i => a.lines i.castSucc,fun i => by
    rw [truncate_initial m a _ i.isLt.le]
    exact a.allowed i.castSucc⟩

lemma truncate_cont : Continuous (truncate (f := f) (k := k) m) := by
  apply continuous_induced_rng.mpr
  apply (stageCoords m).fst.prodMk
  exact continuous_pi fun i => (continuous_apply i.castSucc).comp (stageCoords m).snd

/-- Projective space of the remaining subbundle, with its subspace topology
in the pullback of the original projective bundle. -/
structure Next (m : V.Metric) (f : C(Y,X)) (k : ℕ) where
  prev : Stage m f k
  line : Line 𝕜 (V.E (f prev.base))
  mem : line.val ≤ perp m _ (initial prev.lines k)

instance nextTopology : TopologicalSpace (Next m f k) :=
  TopologicalSpace.induced (fun a => (a.prev,(⟨f a.prev.base,a.line⟩ : Projective V))) inferInstance

def separate (a : Stage m f (k+1)) : Next m f k :=
  ⟨truncate m a,a.lines (Fin.last k),by
    change _ ≤ perp m _ (initial (fun i : Fin k => a.lines i.castSucc) k)
    rw [truncate_initial m a _ le_rfl]
    exact a.allowed (Fin.last k)⟩

lemma snoc_initial (a : Next m f k) (j : ℕ) (h : j ≤ k) :
    initial (Fin.snoc a.prev.lines a.line) j = initial a.prev.lines j := by
  induction j with
  | zero => rw [start,start]
  | succ j ih =>
    let i : Fin k := ⟨j,h⟩
    rw [show initial (Fin.snoc a.prev.lines a.line) (j+1) = initial (Fin.snoc a.prev.lines a.line) j ⊔ (a.prev.lines i).val from by
      simpa only [Fin.snoc_castSucc,Fin.val_castSucc,i] using step (Fin.snoc a.prev.lines a.line) i.castSucc, step _ i]
    exact congrArg (· ⊔ (a.prev.lines i).val) (ih (by omega))

def append (a : Next m f k) : Stage m f (k+1) :=
  ⟨a.prev.base,Fin.snoc a.prev.lines a.line,by
    intro i
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last,Fin.val_last,snoc_initial m a _ le_rfl]
      exact a.mem
    | cast i =>
      rw [Fin.snoc_castSucc,Fin.val_castSucc,snoc_initial m a _ i.isLt.le]
      exact a.prev.allowed i⟩

lemma nextCoords : Continuous (fun a : Next m f k =>
    (a.prev,(⟨f a.prev.base,a.line⟩ : Projective V))) := continuous_induced_dom
lemma same_stage (a b : Stage m f k) (e : a.base = b.base)
    (h : ∀ i, (⟨f a.base,a.lines i⟩ : Projective V) = ⟨f b.base,b.lines i⟩) : a = b := by
  cases a with | mk y l d =>
  cases b with | mk z r g =>
  change y = z at e
  subst z
  have he : l = r := funext fun i => by simpa using h i
  subst r
  rfl


def successor (f : C(Y,X)) (k : ℕ) : Stage m f (k+1) ≃ₜ Next m f k where
  toFun := separate m
  invFun := append m
  left_inv a := by
    refine same_stage m _ _ rfl ?_
    intro i
    cases i using Fin.lastCases <;> simp [append,separate,truncate]
  right_inv a := by
    have he : truncate m (append m a) = a.prev := by
      refine same_stage m _ _ rfl ?_
      intro i
      simp [truncate,append]
    have inj : Function.Injective (fun a : Next m f k =>
        (a.prev,(⟨f a.prev.base,a.line⟩ : Projective V))) := by
      rintro ⟨p,l,h⟩ ⟨q,r,g⟩ H
      obtain ⟨rfl,H⟩ := Prod.mk.inj H
      simp at H
      subst r
      rfl
    apply inj
    apply Prod.ext he
    simp [separate,append,truncate]
  continuous_toFun := continuous_induced_rng.mpr ((truncate_cont m).prodMk
    ((continuous_apply (Fin.last k)).comp (stageCoords m).snd))
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    apply ((stageCoords m).fst.comp (nextCoords m).fst).prodMk
    apply continuous_pi
    intro i
    change Continuous fun a : Next m f k =>
      (⟨f a.prev.base,Fin.snoc (α := fun _ => Line 𝕜 (V.E (f a.prev.base))) a.prev.lines a.line i⟩ : Projective V)
    cases i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact (nextCoords m).snd
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact ((continuous_apply i).comp (stageCoords m).snd).comp (nextCoords m).fst

section baseChange
variable {Z : Type*} [TopologicalSpace Z] (g : C(Z,Y))

def changeStage (f : C(Y,X)) (k : ℕ) : C(Stage m (f.comp g) k,Stage m f k) where
  toFun a := ⟨g a.base,a.lines,a.allowed⟩
  continuous_toFun := continuous_induced_rng.mpr
    ((g.continuous.comp (stageCoords m).fst).prodMk (stageCoords m).snd)

def changeFlags (V : VBundle 𝕜 X) (f : C(Y,X)) :
    C(Flags (V := V) (f.comp g), Flags (V := V) f) where
  toFun a := ⟨g a.base,a.flag⟩
  continuous_toFun := continuous_induced_rng.mpr
    ((g.continuous.comp flagCoords.fst).prodMk flagCoords.snd)

lemma natural (a : Flags (V := V) (f.comp g)) :
    changeStage m g f V.rank (forward m a) = forward m (changeFlags g V f a) := rfl

lemma natural_truncate (a : Stage m (f.comp g) (k+1)) :
    changeStage m g f k (truncate m a) = truncate m (changeStage m g f (k+1) a) := rfl
end baseChange

lemma base_cont (V : VBundle 𝕜 X) : Continuous (Flag.base (V := V)) := by
  rw [continuous_def]
  intro U hu
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  let e := trivializationAt V.F V.E a.base
  have h : IsOpen {z : Flag V | ∃ h : z.base ∈ e.baseSet,
      (z.base,flagCoordinates V e z h) ∈ U ×ˢ univ} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨e,inferInstance,_,hu.prod isOpen_univ,rfl⟩
  exact mem_of_superset (h.mem_nhds ⟨FiberBundle.mem_baseSet_trivializationAt _ _ _,ha,mem_univ _⟩)
    (fun _ hz => hz.choose_spec.1)

def identityFlags (V : VBundle 𝕜 X) :
    Flag V ≃ₜ Flags (V := V) (ContinuousMap.id X) where
  toFun a := ⟨a.base,a.flag⟩
  invFun a := ⟨a.base,a.flag⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.mpr ((base_cont V).prodMk continuous_id)
  continuous_invFun := flagCoords.snd

def original : Flag V ≃ₜ Stage m (ContinuousMap.id X) V.rank :=
  (identityFlags V).trans
    ⟨⟨forward m,backward m,left m,right m⟩,forward_cont m,backward_cont m⟩

end JointTopology.Bundles.FlagTower
