import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BClutch
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_1

noncomputable section
namespace JointTopology.Bundles.Clutch
open Specs.Geo0702.Core.Principal
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {G E F : Type} [Group G] [TopologicalSpace G] [TopologicalSpace E]
  [TopologicalSpace F]

lemma horizontal_ne (x : Rim n) : ‖x.val.val.1‖ = 1 := by
  have h := x.val.property
  rw [x.property] at h
  nlinarith [norm_nonneg x.val.val.1]

def band : Set (Sphere n) := {x | x.val.1 ≠ 0}

def retract (x : ↥(band (n := n))) : Rim n :=
  ⟨⟨(‖x.val.val.1‖⁻¹ • x.val.val.1, 0), by
    have h : x.val.val.1 ≠ 0 := x.property
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩,rfl⟩

def patch (i : Bool) : Set (Sphere n) :=
  band ∪ {x | if i then 0 < x.val.2 else x.val.2 < 0}

lemma inside (i : Bool) : half (n := n) i ⊆ patch i := by
  intro x hx
  by_cases h : x.val.2 = 0
  · left
    intro he
    have k := x.property
    simp [he,h] at k
  right
  cases i <;> simp [half] at hx ⊢ <;> exact lt_of_le_of_ne hx (by tauto)

section
variable (g : C(Rim n,G))
open Classical in
def extG (x : Sphere n) : G :=
  if h : x ∈ band then g (retract ⟨x,h⟩) else 1

lemma ext_eq (x : Rim n) : extG g x.val = g x := by
  have hx : x.val ∈ band := norm_ne_zero_iff.mp (by rw [horizontal_ne]; norm_num)
  rw [extG,dite_eq_left hx]
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (by simp [retract,horizontal_ne x]) x.property.symm

lemma ext_cont : ContinuousOn (extG g) band := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (fun x : ↥(band (n := n)) => x.val.val.1) :=
    continuous_subtype_val.subtype_val.fst
  have hr : Continuous (@retract n) :=
    (((hc.norm.inv₀ fun x => norm_ne_zero_iff.mpr x.property).smul hc).prodMk
      continuous_const).subtype_mk _ |>.subtype_mk _
  exact (g.continuous.comp hr).congr fun x => by simp [extG,x.property]

def changeG (i j : Bool) (x : Sphere n) : G :=
  if i = j then 1 else if j then extG g x else (extG g x)⁻¹

variable [IsTopologicalGroup G]

def core : FiberBundleCore Bool (Sphere n) G where
  baseSet := patch
  isOpen_baseSet i := by
    apply IsOpen.union (isOpen_ne_fun continuous_subtype_val.fst continuous_const)
    cases i
    · exact isOpen_lt continuous_subtype_val.snd continuous_const
    · exact isOpen_lt continuous_const continuous_subtype_val.snd
  indexAt x := decide (0 ≤ x.val.2)
  mem_baseSet_at x := by
    apply inside
    simp [half]
    exact le_of_lt
  coordChange i j x v := changeG g i j x * v
  coordChange_self i x _ v := by simp [changeG]
  continuousOn_coordChange i j := by
    apply ContinuousOn.mul _ continuous_snd.continuousOn
    by_cases h : i = j
    · simp only [changeG, ite_eq_left h]; exact continuousOn_const
    have hc := (ext_cont g).comp (continuous_fst.continuousOn
      (s := (patch (n := n) i ∩ patch j) ×ˢ (Set.univ : Set G))) (by
        intro p hp
        obtain ⟨⟨hi,hj⟩,_⟩ := hp
        rcases hi with hi|hi
        · exact hi
        rcases hj with hj|hj
        · exact hj
        cases i <;> cases j <;> simp_all <;> linarith)
    cases i <;> cases j <;> simp_all [changeG,Function.comp_def]
    all_goals exact hc.inv
  coordChange_comp i j k x _ v := by
    cases i <;> cases j <;> cases k <;> simp [changeG]

def action : RightAction G (core g).TotalSpace where
  act p v := ⟨p.1,(show G from p.2) * v⟩
  act_one p := congrArg (fun a : G => (⟨p.1,a⟩ : (core g).TotalSpace)) (mul_one _)
  act_mul p _a _b := congrArg (fun c : G => (⟨p.1,c⟩ : (core g).TotalSpace)) (mul_assoc _ _ _)

lemma coord_act (i : Bool) (p : (core g).TotalSpace) (v : G) :
    ((core g).localTriv i ((action g).act p v)).2 =
      ((core g).localTriv i p).2 * v := (mul_assoc (changeG g ((core g).indexAt p.1) i p.1) (show G from p.2) v).symm

def chart (i : Bool) : PrincipalChart (core g).proj (action g) where
  baseSet := patch i
  isOpen_baseSet := (core g).isOpen_baseSet i
  trivialization := ((core g).localTriv i).preimageHomeomorph (Set.Subset.refl _)
  over_base p := by rw [Bundle.Trivialization.preimageHomeomorph_apply]
  equivariant p v _ := by
    rw [Bundle.Trivialization.preimageHomeomorph_apply,Bundle.Trivialization.preimageHomeomorph_apply]
    exact coord_act g i p.val v

def glued : PrincipalBundle G (Sphere n) (core g).TotalSpace where
  group_topology := inferInstance
  proj := (core g).proj
  continuous_proj := (core g).continuous_proj
  action := action g
  continuous_action := by
    apply continuous_iff_continuousAt.mpr
    intro z
    rw [FiberBundle.continuousAt_totalSpace]
    have h := (FiberBundle.continuousAt_totalSpace G (E := (core g).Fiber)
      (Prod.fst : (core g).TotalSpace × G → _) (x₀ := z)).mp continuous_fst.continuousAt
    refine ⟨h.1,?_⟩
    exact (h.2.mul continuous_snd.continuousAt).congr
      (Filter.Eventually.of_forall fun w => (coord_act g _ w.1 w.2).symm)
  proj_act _ _ := rfl
  charts := Set.range (chart g)
  covers x := ⟨_,Set.mem_range_self _,(core g).mem_baseSet_at x⟩

def disks : Sections (glued g) where
  s i := ⟨fun x => (((core g).localTriv i).toOpenPartialHomeomorph.symm (x.val,1)), by
    apply ((core g).localTriv i).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (continuous_subtype_val.prodMk continuous_const)
    exact fun x => ((core g).mem_localTriv_target i _).mpr (inside i x.property)⟩
  proj _ _ := rfl

lemma seam (x : Rim n) :
    (glued g).action.act ((disks g).s true (edge true x)) (g x) =
    (disks g).s false (edge false x) := by
  change (⟨x.val, (changeG g true ((core g).indexAt x.val) x.val * 1) * g x⟩ :
    (core g).TotalSpace) = ⟨x.val,changeG g false ((core g).indexAt x.val) x.val * 1⟩
  cases ((core g).indexAt x.val) <;> simp [changeG,ext_eq]

end

theorem construct : constructStatement := by
  intro n _ G _ _ _ b g hg
  refine ⟨⟨_,glued g⟩,(disks g).s true (edge true b),rfl,disks g,?_,seam g⟩
  rintro (_|_)
  · have h := seam g b
    rw [hg,(glued g).action.act_one] at h
    exact h.symm
  · rfl

variable {B : PrincipalBundle G (Sphere n) E} {D : PrincipalBundle G (Sphere n) F}
  (S : Sections B) (T : Sections D)

lemma free (B : PrincipalBundle G (Sphere n) E) (p : E) {a b : G}
    (h : B.action.act p a = B.action.act p b) : a = b :=
  (API.uniqueAction B p _ (B.proj_act p b).symm).unique h rfl

def Reads (g : C(Rim n,G)) : Prop :=
  ∀ x, B.action.act (S.s true (edge true x)) (g x) = S.s false (edge false x)

def side (x : Sphere n) := decide (0 ≤ x.val.2)

lemma side_mem (x : Sphere n) : x ∈ half (side x) := by
  simp [half,side]
  exact le_of_lt

lemma generate (p : E) : ∃ i x v, B.action.act (S.s i x) v = p := by
  let x := B.proj p
  exact ⟨side x,⟨x,side_mem x⟩,(API.uniqueAction B _ p (S.proj _ _)).exists⟩

def transfer (p : E) : F :=
  let x := B.proj p
  let y : ↥(half (n := n) (side x)) := ⟨x,side_mem x⟩
  D.action.act (T.s _ y) (API.uniqueAction B (S.s _ y) p (S.proj _ y)).exists.choose

lemma transfer_side (i : Bool) (x : ↥(half (n := n) i)) (v : G)
    (hx : side x.val = i) :
    transfer S T (B.action.act (S.s i x) v) = D.action.act (T.s i x) v := by
  generalize hp : B.action.act (S.s i x) v = p
  have he : B.proj p = x.val := by rw [← hp,B.proj_act,S.proj]
  have hi : side (B.proj p) = i := by rw [he,hx]
  subst i
  have hy : (⟨B.proj p,side_mem _⟩ : ↥(half (n := n) (side (B.proj p)))) = x :=
    Subtype.ext he
  unfold transfer
  dsimp only
  have hu := API.uniqueAction B (S.s _ ⟨B.proj p,side_mem _⟩) p
    (S.proj (side (B.proj p)) _)
  rw [hu.unique hu.exists.choose_spec (show B.action.act (S.s _ ⟨B.proj p,side_mem _⟩) v = p
    by rw [hy,hp]),hy]

variable {g : C(Rim n,G)} (hs : Reads S g) (ht : Reads T g)
include hs ht

lemma transfer_apply (i : Bool) (x : ↥(half (n := n) i)) (v : G) :
    transfer S T (B.action.act (S.s i x) v) = D.action.act (T.s i x) v := by
  by_cases h : side x.val = i
  · exact transfer_side S T i x v h
  have hx := x.property
  cases i
  · have hz : x.val.val.2 = 0 := by
      simp [side] at h
      exact le_antisymm hx h
    let y : Rim n := ⟨x.val,hz⟩
    change transfer S T (B.action.act (S.s false (edge false y)) v) =
      D.action.act (T.s false (edge false y)) v
    rw [← hs y,← ht y,B.action.act_mul,D.action.act_mul]
    exact transfer_side S T _ _ _ (by simp [side,edge,y,hz])
  · exact (h (by simp [side,show 0 ≤ x.val.val.2 from hx])).elim

lemma transfer_cont : Continuous (transfer S T) := by
  have hc (i : Bool) : ContinuousOn (transfer S T) (B.proj ⁻¹' half i) := by
    let j : ↥(B.proj ⁻¹' half i) → ↥(half (n := n) i) := fun p => ⟨B.proj p.val,p.property⟩
    have hj : Continuous j := (B.continuous_proj.comp continuous_subtype_val).subtype_mk _
    obtain ⟨a,ha⟩ := Associated.division B ((S.s i) ∘ j) Subtype.val
      ((S.s i).continuous.comp hj) continuous_subtype_val (fun p => S.proj i (j p))
    rw [continuousOn_iff_continuous_domRestrict]
    refine (D.continuous_action.comp (((T.s i).continuous.comp hj).prodMk a.continuous)).congr ?_
    intro p
    exact ((transfer_apply S T hs ht i (j p) (a p)).symm.trans (congrArg (transfer S T) (ha p)))
  have hu : (B.proj ⁻¹' half true) ∪ (B.proj ⁻¹' half false) = Set.univ :=
    Set.eq_univ_of_forall fun p => le_total 0 (B.proj p).val.2
  rw [← continuousOn_univ,← hu]
  exact (hc true).union_of_isClosed (hc false)
    ((isClosed_le continuous_const continuous_subtype_val.snd).preimage B.continuous_proj)
    ((isClosed_le continuous_subtype_val.snd continuous_const).preimage B.continuous_proj)

lemma transfer_inv : Function.LeftInverse (transfer T S) (transfer S T) := by
  intro p
  obtain ⟨i,x,v,rfl⟩ := generate S p
  rw [transfer_apply S T hs ht,transfer_apply T S ht hs]

def matching : PrincipalIso B D where
  toHomeomorph := {
    toFun := transfer S T
    invFun := transfer T S
    left_inv := transfer_inv S T hs ht
    right_inv := transfer_inv T S ht hs
    continuous_toFun := transfer_cont S T hs ht
    continuous_invFun := transfer_cont T S ht hs }
  over_base p := by
    change D.proj (transfer S T p) = _
    obtain ⟨i,x,v,rfl⟩ := generate S p
    rw [transfer_apply S T hs ht,D.proj_act,B.proj_act,S.proj,T.proj]
  equivariant p a := by
    change transfer S T _ = D.action.act (transfer S T p) a
    obtain ⟨i,x,v,rfl⟩ := generate S p
    rw [B.action.act_mul,transfer_apply S T hs ht,transfer_apply S T hs ht,D.action.act_mul]

lemma matching_section (i : Bool) (x : ↥(half (n := n) i)) :
    (matching S T hs ht).toHomeomorph (S.s i x) = T.s i x := by
  change transfer S T (S.s i x) = _
  simpa only [B.action.act_one,D.action.act_one] using transfer_apply S T hs ht i x 1

omit hs ht

def twist (a : ∀ i, C(↥(half (n := n) i), G)) : Sections B where
  s i := ⟨fun x => B.action.act (S.s i x) (a i x),
    B.continuous_action.comp ((S.s i).continuous.prodMk (a i).continuous)⟩
  proj i x := (B.proj_act _ _).trans (S.proj i x)

theorem compare : compareStatement := by
  intro n G E F _ _ _ _ B D p q b g h H K framed
  obtain ⟨S,sp,sg⟩ := H
  obtain ⟨T,tq,th⟩ := K
  constructor
  · rintro ⟨e,he⟩
    choose a ha using fun i => Associated.division B (S.s i) (e.toHomeomorph ∘ T.s i)
      (S.s i).continuous (e.toHomeomorph.continuous.comp (T.s i).continuous)
      (fun x => by rw [Function.comp_apply,e.over_base,S.proj,T.proj])
    simp only [Function.comp_apply] at ha
    have hb (i : Bool) : B.action.act p (a i (edge i b)) = e.toHomeomorph q := by
      simpa only [sp,tq] using ha i (edge i b)
    refine ⟨a,free B p ((hb true).trans (hb false).symm),fun hf =>
      free B p ((hb true).trans ((he hf).trans (B.action.act_one p).symm)),?_⟩
    intro x
    rw [mul_assoc,eq_inv_mul_iff_mul_eq]
    apply free B (S.s true (edge true x))
    rw [← B.action.act_mul,ha,← e.equivariant,th,
      ← B.action.act_mul,sg,ha]
  · rintro ⟨a,_,ha,hg⟩
    have hu : Reads (twist S a) h := by
      intro x
      change B.action.act (B.action.act (S.s true _) (a true _)) (h x) =
        B.action.act (S.s false _) (a false _)
      rw [B.action.act_mul,hg,mul_assoc,mul_inv_cancel_left,
        ← B.action.act_mul,sg]
    refine ⟨matching T (twist S a) (g := h) th hu,?_⟩
    intro hf
    rw [← tq true,matching_section]
    change B.action.act (S.s true _) (a true _) = p
    rw [sp,ha hf,B.action.act_one]

lemma edge_cont (i : Bool) : Continuous (@edge n i) :=
  continuous_subtype_val.subtype_mk _

theorem recover : recoverStatement := by
  intro n G E _ _ _ B S b p hp
  choose a ha using fun i =>
    (API.uniqueAction B (S.s i (edge i b)) p ((S.proj i _).trans hp.symm)).exists
  let U := twist S (fun i => ContinuousMap.const _ (a i))
  have hu (i : Bool) : U.s i (edge i b) = p := ha i
  obtain ⟨g,hg⟩ := Associated.division B (U.s true ∘ edge true) (U.s false ∘ edge false)
    ((U.s true).continuous.comp (edge_cont true)) ((U.s false).continuous.comp (edge_cont false))
    (fun x => (U.proj true _).trans (U.proj false (edge false x)).symm)
  simp only [Function.comp_apply] at hg
  have hb := hg b
  rw [hu,hu] at hb
  refine ⟨g,free B p (hb.trans (B.action.act_one p).symm),⟨U,hu,hg⟩,?_⟩
  rintro F _ D q ⟨T,ht,h⟩
  refine ⟨matching T U (g := g) h hg,?_⟩
  rw [← ht true,matching_section,hu]
end JointTopology.Bundles.Clutch
