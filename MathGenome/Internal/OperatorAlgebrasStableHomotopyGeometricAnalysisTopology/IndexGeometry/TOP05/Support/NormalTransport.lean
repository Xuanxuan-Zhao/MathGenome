import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.IsotopyLift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.DeformationTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.TraceGlue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.NormalTransport

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP05.NormalTransport
universe u
variable {g : StructureGroup} {n d q r : ℕ} {X : Type u} [TopologicalSpace X]
variable {A B C D : Cycle g n X}

def changeEnds (p : Comparison A B) (q : Comparison C D) (T : Bordism A C) :
    Bordism B D :=
  { T with left := .compose (.reverse p) T.left, right := .compose (.reverse q) T.right }

theorem ends : NormalTransportSpec.ends := by
  intro g n X _ A B C D p q
  exact ⟨Nonempty.map (changeEnds p q), Nonempty.map (changeEnds p.reverse q.reverse)⟩

theorem stableEquivalence : Equivalence (Stable (g := g) (n := n) (X := X)) :=
  ⟨fun A => ⟨.refl A⟩, fun ⟨p⟩ => ⟨p.reverse⟩, fun ⟨p⟩ ⟨q⟩ => ⟨p.compose q⟩⟩

variable {e s l : ℕ}

open DeformationTrace (push push_iso push_orient push_family push_carries family_comp carries_id)
theorem transport : NormalTransportSpec.transport.{u} := IsotopyLift.transport
theorem independent : NormalTransportSpec.independent.{u} := IsotopyLift.independent
theorem realize : NormalTransportSpec.realize.{u} := DeformationTrace.realize
theorem glue : NormalTransportSpec.glue.{u} := TraceGlue.glue

def flipLast (d : ℕ) : V (d+1) ≃ₗ[ℝ] V (d+1) where
  toFun v i := if i = Fin.last d then -v i else v i
  invFun v i := if i = Fin.last d then -v i else v i
  left_inv v := by ext i; by_cases h : i = Fin.last d <;> simp [h]
  right_inv v := by ext i; by_cases h : i = Fin.last d <;> simp [h]
  map_add' x y := by ext i; by_cases h : i = Fin.last d <;> simp [h, add_comm]
  map_smul' a x := by ext i; by_cases h : i = Fin.last d <;> simp [h]

theorem flip_snoc (v : V d) (z : ℝ) :
    flipLast d (Fin.snoc v z) = Fin.snoc v (-z) := by
  ext i
  change (if i = Fin.last d then -_ else _) = _
  cases i using Fin.lastCases <;> simp

theorem flip_dot (v w : V (d+1)) :
    ∑ i, (flipLast d v) i * (flipLast d w) i = ∑ i, v i * w i := by
  simp [Fin.sum_univ_castSucc, flipLast]

theorem affine_embedding {M : Manifold} [CompactSpace M] {f : M → V d}
    (hf : Embedded M f) (L : V d ≃ₗ[ℝ] V d) (c : V d) :
    Embedded M (fun w => L (f w) + c) ∧
    ∀ w (v : Tangent M w), mfderiv M.model 𝓘(ℝ,V d) (fun x => L (f x) + c) w v =
      L (mfderiv M.model 𝓘(ℝ,V d) f w v) := by
  let G : V d → V d := fun y => L y + c
  let K := L.toContinuousLinearEquiv.toContinuousLinearMap
  have hg : ContDiff ℝ ∞ G := K.contDiff.add contDiff_const
  have hs := hg.comp_contMDiff hf.1
  have he (w : M) (v : Tangent M w) :
      mfderiv M.model 𝓘(ℝ,V d) (G ∘ f) w v = L (mfderiv M.model 𝓘(ℝ,V d) f w v) := by
    have hd : HasFDerivAt G K (f w) := K.hasFDerivAt.add_const c
    rw [mfderiv_comp w hd.differentiableAt.mdifferentiableAt (hf.1.mdifferentiable (by simp) w),
      mfderiv_eq_fderiv, hd.fderiv]
    rfl
  refine ⟨⟨hs, (hs.continuous.isClosedEmbedding ?_).isEmbedding, ?_⟩, he⟩
  · intro a b h
    exact hf.2.1.injective (L.injective (add_right_cancel h))
  · intro w v u h
    exact hf.2.2 w (L.injective ((he w v).symm.trans (h.trans (he w u))))

def reflected (a : Datum g r (d+1) q) : Datum g r (d+1) q :=
  push a ((flipLast d).submoduleMap a.normal)

theorem reverse_embedding (T : Trace g n X) :
    Embedded T.W (fun w => Fin.snoc (T.space w) (1 - T.height w)) ∧
    ∀ w, NormalAt T.W (fun y => Fin.snoc (T.space y) (1 - T.height y)) w
      (reflected (T.data w)) := by
  let _ := T.compact
  have h := affine_embedding T.embedded (flipLast T.d) (Fin.snoc (0 : V T.d) (1 : ℝ))
  have eq : (fun w => flipLast T.d (Fin.snoc (T.space w) (T.height w)) +
      Fin.snoc (0 : V T.d) (1 : ℝ)) =
      (fun w => (Fin.snoc (T.space w) (1 - T.height w) : V (T.d+1))) := by
    funext w i
    rw [flip_snoc]
    cases i using Fin.lastCases <;> simp [sub_eq_add_neg,add_comm]
  rw [eq] at h
  refine ⟨h.1, ?_⟩
  intro w v
  obtain ⟨v,rfl⟩ := (flipLast T.d).surjective v
  have mem : flipLast T.d v ∈ (reflected (T.data w)).normal ↔ v ∈ (T.data w).normal :=
    ⟨fun ⟨u,hu,e⟩ => (flipLast T.d).injective e ▸ hu, fun hv => ⟨v,hv,rfl⟩⟩
  rw [mem,T.normal w v]
  refine forall_congr' fun u => iff_of_eq ?_
  exact (congrArg (fun z : V (T.d+1) => (∑ i, flipLast T.d v i * z i) = 0) (h.2 w u)).trans
    (congrArg (fun z : ℝ => z = 0) (flip_dot v _)) |>.symm

def reverseTrace (T : Trace g n X) : Trace g n X :=
  { T with
    height := fun w => 1 - T.height w
    interval := by
      intro w
      obtain ⟨a,b⟩ := T.interval w
      exact ⟨by linarith,by linarith⟩
    boundary := by
      intro w
      rw [T.boundary]
      constructor <;> rintro (h|h) <;> [right; left; right; left] <;> linarith
    embedded := (reverse_embedding T).1
    data := fun w => reflected (T.data w)
    normal := (reverse_embedding T).2
    regular := push_family T.regular (fun w => (flipLast T.d).submoduleMap (T.data w).normal)
      (fun _ _ hv => (flipLast T.d).toContinuousLinearEquiv.continuous.comp hv) }

theorem reverse_collar {T : Trace g n X} {z : ℝ} (h : Collar T A z) :
    Collar (reverseTrace T) A (1-z) := by
  obtain ⟨ε,hε,he,hd,hq,hr,H⟩ := h
  refine ⟨ε,hε,he,hd,hq,hr,?_⟩
  intro t ht htz
  obtain ⟨lo,hi⟩ := ht
  have hh := H (1-t) ⟨by linarith,by linarith⟩ (by
    rw [show 1-t-z = -(t-(1-z)) by ring,abs_neg]; exact htz)
  constructor
  · intro w hw
    change 1 - T.height w = t at hw
    exact hh.1 w (by linarith)
  · intro x
    obtain ⟨w,hw,hs,hl,hc⟩ := hh.2 x
    refine ⟨w,show 1 - T.height w = t by linarith,hs,hl,?_⟩
    apply push_carries hc ((flipLast T.d).submoduleMap (T.data w).normal)
    intro v u hu
    rw [LinearEquiv.submoduleMap_apply,hu,flip_snoc,neg_zero]
    rfl

def reverseBordism (T : Bordism A B) : Bordism B A where
  trace := reverseTrace T.trace
  incoming := T.outgoing
  outgoing := T.incoming
  left := T.right
  right := T.left
  bottom := by simpa only [sub_self] using reverse_collar T.top
  top := by simpa only [sub_zero] using reverse_collar T.bottom

theorem symmetry (h : Bordant A B) : Bordant B A := h.map reverseBordism

namespace Rounded
open Real Filter Topology

def p (t : ℝ) := t * smoothTransition (8*t-1) + (1-t) * smoothTransition (8*t-6)
def h (t : ℝ) := t + (1-2*t) * smoothTransition (4*t-3/2)

theorem p_middle {t : ℝ} (lo : 1/4 ≤ t) (hi : t ≤ 3/4) : p t = t := by
  unfold p
  rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ 8*t-1),
    smoothTransition.zero_of_nonpos (by linarith : 8*t-6 ≤ 0)]
  ring

theorem h_left {t : ℝ} (ht : t ≤ 3/8) : h t = t := by
  unfold h
  rw [smoothTransition.zero_of_nonpos (by linarith : 4*t-3/2 ≤ 0)]
  ring

theorem h_right {t : ℝ} (ht : 5/8 ≤ t) : h t = 1-t := by
  unfold h
  rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ 4*t-3/2)]
  ring

theorem p_left {t : ℝ} (ht : 0 ≤ t) (hi : t < 1/4) : p t < 1/4 := by
  unfold p
  rw [smoothTransition.zero_of_nonpos (by linarith : 8*t-6 ≤ 0)]
  nlinarith [smoothTransition.le_one (8*t-1)]

theorem p_right {t : ℝ} (ht : t ≤ 1) (lo : 3/4 < t) : 3/4 < p t := by
  unfold p
  rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ 8*t-1)]
  nlinarith [smoothTransition.nonneg (8*t-6)]

theorem inj : Set.InjOn (fun t => (p t,h t)) (Set.Icc 0 1) := by
  rintro x ⟨xl,xh⟩ y ⟨yl,yh⟩ e
  obtain ⟨ep,eh⟩ := Prod.mk.inj e
  rcases lt_or_ge x (1/4) with a|a
  · have ax := p_left xl a
    rw [h_left (by linarith : x ≤ 3/8)] at eh
    rcases lt_or_ge y (1/4) with b|b
    · rwa [h_left (by linarith : y ≤ 3/8)] at eh
    rcases le_or_gt y (3/4) with c|c
    · linarith [p_middle b c]
    · linarith [p_right yh c]
  rcases le_or_gt x (3/4) with b|b
  · rw [p_middle a b] at ep
    rcases lt_or_ge y (1/4) with c|c
    · linarith [p_left yl c]
    rcases le_or_gt y (3/4) with d|d
    · rwa [p_middle c d] at ep
    · linarith [p_right yh d]
  have bx := p_right xh b
  rcases lt_or_ge y (1/4) with c|c
  · linarith [p_left yl c]
  rcases le_or_gt y (3/4) with d|d
  · linarith [p_middle c d]
  rw [h_right (by linarith : 5/8 ≤ x),h_right (by linarith : 5/8 ≤ y)] at eh
  linarith

theorem dh_left {t : ℝ} (ht : t < 3/8) : deriv h t = 1 := by
  have e : h =ᶠ[𝓝 t] fun x => x := (gt_mem_nhds ht).mono fun _ hx => h_left (le_of_lt hx)
  rw [e.deriv_eq]; exact (hasDerivAt_id' t).deriv

theorem dh_right {t : ℝ} (ht : 5/8 < t) : deriv h t = -1 := by
  have e : h =ᶠ[𝓝 t] fun x => 1-x := (lt_mem_nhds ht).mono fun _ hx => h_right (le_of_lt hx)
  rw [e.deriv_eq]
  exact ((hasDerivAt_id' t).const_sub 1).deriv

theorem regular (t : ℝ) : deriv p t ≠ 0 ∨ deriv h t ≠ 0 := by
  rcases lt_or_ge t (3/8) with a|a
  · right; rw [dh_left a]; norm_num
  rcases lt_or_ge (5/8) t with b|b
  · right; rw [dh_right b]; norm_num
  have e : p =ᶠ[𝓝 t] fun x => x := by
    filter_upwards [Ioo_mem_nhds (by linarith : 1/4 < t) (by linarith : t < 3/4)]
      with x hx using p_middle hx.1.le hx.2.le
  left
  rw [e.deriv_eq]
  rw [(hasDerivAt_id' t).deriv]; norm_num

theorem arc : NormalTransportSpec.Arc p h := by
  refine ⟨?_,?_,inj,fun t _ => regular t,?_,1/8,by norm_num,?_⟩
  · unfold p
    exact (contDiff_id.mul (smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞
      (fun t : ℝ => 8*t-1)))).add ((contDiff_const.sub contDiff_id).mul
        (smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 8*t-6))))
  · unfold h
    exact contDiff_id.add ((by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 1-2*t)).mul
      (smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 4*t-3/2))))
  · rintro t ⟨a,b⟩
    unfold h
    have l := smoothTransition.nonneg (4*t-3/2)
    have u := smoothTransition.le_one (4*t-3/2)
    rcases le_total 0 (1-2*t) with c|c <;> constructor <;> nlinarith
  · rintro t ⟨a,b⟩
    unfold p
    rw [smoothTransition.zero_of_nonpos (by linarith : 8*t-1 ≤ 0),
      smoothTransition.zero_of_nonpos (by linarith : 8*t-6 ≤ 0),
      smoothTransition.one_of_one_le (by linarith : 1 ≤ 8*(1-t)-1),
      smoothTransition.one_of_one_le (by linarith : 1 ≤ 8*(1-t)-6),
      h_left (by linarith : t ≤ 3/8), h_right (by linarith : 5/8 ≤ 1-t)]
    simp

def speed (t : ℝ) := √(deriv p t ^ 2 + deriv h t ^ 2)
def a (t : ℝ) := deriv h t / speed t
def b (t : ℝ) := -deriv p t / speed t

theorem speed_pos (t : ℝ) : 0 < speed t := by
  apply Real.sqrt_pos_of_pos
  rcases regular t with hp|hh
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hh)

theorem continuous_normal : Continuous a ∧ Continuous b := by
  have hp := arc.1.continuous_deriv (by simp)
  have hh := arc.2.1.continuous_deriv (by simp)
  have hs : Continuous speed := ((hp.pow 2).add (hh.pow 2)).sqrt
  exact ⟨hh.div hs (fun t => (speed_pos t).ne'),hp.neg.div hs (fun t => (speed_pos t).ne')⟩

theorem normal (t : ℝ) :
    a t ^ 2 + b t ^ 2 = 1 ∧ a t * deriv p t + b t * deriv h t = 0 := by
  have hn := (speed_pos t).ne'
  have hs : speed t ^ 2 = deriv p t ^ 2 + deriv h t ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  unfold a b
  constructor
  · rw [div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero 2 hn),hs]
    ring
  · field_simp
    ring

theorem left {t : ℝ} (ht : t < 1/8) : a t = 1 ∧ b t = 0 := by
  have e : p =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [gt_mem_nhds ht] with x hx
    simp [p,smoothTransition.zero_of_nonpos (by linarith : 8*x-1 ≤ 0),
      smoothTransition.zero_of_nonpos (by linarith : 8*x-6 ≤ 0)]
  simp [a,b,speed,e.deriv_eq,dh_left (by linarith : t < 3/8)]

theorem right {t : ℝ} (ht : 7/8 < t) : a t = -1 ∧ b t = 0 := by
  have e : p =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds ht] with x hx
    simp [p,smoothTransition.one_of_one_le (by linarith : 1 ≤ 8*x-1),
      smoothTransition.one_of_one_le (by linarith : 1 ≤ 8*x-6)]
  norm_num [a,b,speed,e.deriv_eq,dh_right (by linarith : 5/8 < t)]

end Rounded

open Filter
def stationary (A : Cycle g n X) : Deformation A A where
  u := Equiv.refl _
  param := ⟨contMDiff_id, contMDiff_id, fun _ => rfl⟩
  hd := rfl
  hq := rfl
  hr := rfl
  path z := A.emb z.2
  smooth := (A.embedded.1.comp contMDiff_snd).contMDiffOn
  slices _ := A.embedded
  data z := A.data z.2
  regular := family_comp A.regular continuous_snd
  normal _ := A.normal
  start _ := ⟨rfl,rfl⟩
  finish _ := ⟨rfl,carries_id _⟩

def Direct (A B : Cycle g n X) :=
  ∃ T : Trace g n X, Collar T A 0 ∧ Collar T B 1

theorem Direct.bordant (h : Direct A B) : Bordant A B := by
  obtain ⟨T,p,q⟩ := h
  exact ⟨⟨T,A,B,.refl _,.refl _,p,q⟩⟩

theorem Direct.symm (h : Direct A B) : Direct B A := by
  obtain ⟨T,p,q⟩ := h
  exact ⟨reverseTrace T,by simpa only [sub_self] using reverse_collar q,
    by simpa only [sub_zero] using reverse_collar p⟩

theorem Direct.trans (G : NormalTransportSpec.glue.{u}) (h : Direct A B) (k : Direct B C) : Direct A C := by
  obtain ⟨T,p,q⟩ := h
  obtain ⟨S,r,s⟩ := k
  obtain ⟨R,a,b,_⟩ := G A B C T S p q r s
  exact ⟨R,a,b⟩

theorem direct_deform (R : NormalTransportSpec.realize.{u}) (D : Deformation A B) : Direct A B := by
  obtain ⟨T,p,q,_⟩ := R D
  exact ⟨T,p,q⟩

/- A cofinal sequence of common stages with room for rotating classifying blocks. -/
open scoped Classical
def Upgrade (A P : Cycle g n X) (k : ℕ) :=
  P.r = 2*k ∧ P.q = (if g = .framed then 2*k else 4*k) ∧
    ∃ M, Stabilizes A M ∧ Enlarges M P

theorem Upgrade.stable {k : ℕ} (h : Upgrade A B k) : Stable A B := by
  obtain ⟨_,_,M,p,q⟩ := h
  exact ⟨.compose (.add p) (.includeStage q)⟩

def Common (A B : Cycle g n X) :=
  ∀ᶠ k in atTop, ∀ P Q, Upgrade A P k → Upgrade B Q k → Direct P Q

def Cofinal (g : StructureGroup) (n : ℕ) (X : Type u) [TopologicalSpace X] :=
  ∀ A : Cycle g n X, ∀ᶠ k in atTop, ∃ P, Upgrade A P k

theorem Common.symm (h : Common A B) : Common B A :=
  h.mono fun _ hk _ _ p q => (hk _ _ q p).symm

theorem Common.trans (G : NormalTransportSpec.glue.{u}) (cof : Cofinal g n X)
    (h : Common A B) (j : Common B C) : Common A C := by
  filter_upwards [h,j,cof B] with k hk jk hB
  obtain ⟨Q,q⟩ := hB
  exact fun P R p r => Direct.trans G (hk P Q p q) (jk Q R q r)

theorem Common.bordant (cof : Cofinal g n X) (h : Common A B) : Bordant A B := by
  obtain ⟨k,hk,⟨P,p⟩,Q,q⟩ := (h.and ((cof A).and (cof B))).exists
  obtain ⟨a⟩ := p.stable
  obtain ⟨b⟩ := q.stable
  exact (ends a b).mpr (hk _ _ p q).bordant

structure StageLemmas (g : StructureGroup) (n : ℕ) (X : Type u) [TopologicalSpace X] : Prop where
  cofinal : Cofinal g n X
  trace : ∀ {A B : Cycle g n X}, Direct A B → Common A B
  add : ∀ {A B : Cycle g n X}, Stabilizes A B → Common A B
  enlarge : ∀ {A B : Cycle g n X}, Enlarges A B → Common A B

theorem compare_common (G : NormalTransportSpec.glue.{u}) (R : NormalTransportSpec.realize.{u}) (L : StageLemmas g n X)
    (p : Comparison A B) : Common A B := by
  induction p with
  | refl A => exact L.trace (direct_deform R (stationary A))
  | add p => exact L.add p
  | includeStage p => exact L.enlarge p
  | deform D => exact L.trace (direct_deform R D)
  | reverse _ ih => exact ih.symm
  | compose _ _ i j => exact Common.trans G L.cofinal i j

theorem bordant_common (G : NormalTransportSpec.glue.{u}) (R : NormalTransportSpec.realize.{u}) (L : StageLemmas g n X)
    (h : Bordant A B) : Common A B := by
  obtain ⟨T⟩ := h
  exact Common.trans G L.cofinal (compare_common G R L T.left)
    (Common.trans G L.cofinal (L.trace ⟨T.trace,T.bottom,T.top⟩)
      (compare_common G R L T.right).symm)

theorem equivalence_of_stages (G : NormalTransportSpec.glue.{u}) (R : NormalTransportSpec.realize.{u}) (L : StageLemmas g n X) :
    Equivalence (Bordant (g := g) (n := n) (X := X)) :=
  ⟨fun A => (direct_deform R (stationary A)).bordant, fun h => symmetry h,
    fun h j => Common.bordant L.cofinal (Common.trans G L.cofinal
      (bordant_common G R L h) (bordant_common G R L j))⟩

theorem reflexivity (A : Cycle g n X) : Bordant A A :=
  (direct_deform realize (stationary A)).bordant

section Double
open SmoothManifolds.ModelData SmoothManifolds.AtlasData Topology
abbrev H (M : Manifold) := ModelSpace M.dim M.kind

theorem doubleAtlas (M : Manifold) :
    IsContDiffAtlas ⊤ (atlas (H M) (M ⊕ M)) := by
  refine ⟨fun x => ⟨_,chart_mem_atlas (H M) x,mem_chart_source _ _⟩,?_⟩
  intro e he f hf
  have main := M.presentation.smoothStructure.property.1.2
  obtain h|h := isEmpty_or_nonempty (H M)
  · constructor <;> intro x <;> exact isEmptyElim x
  obtain (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩) := ChartedSpace.mem_atlas_sum he <;>
    obtain (⟨v,hv,rfl⟩|⟨v,hv,rfl⟩) := ChartedSpace.mem_atlas_sum hf
  · unfold ContDiffCompatible
    rw [u.lift_openEmbedding_trans v IsOpenEmbedding.inl]
    exact main u (M.compatible hu) v (M.compatible hv)
  · constructor <;> rintro x ⟨hx,hy⟩ <;> simp_all
  · constructor <;> rintro x ⟨hx,hy⟩ <;> simp_all
  · unfold ContDiffCompatible
    rw [u.lift_openEmbedding_trans v IsOpenEmbedding.inr]
    exact main u (M.compatible hu) v (M.compatible hv)

abbrev doubleM (M : Manifold) : Manifold where
  dim := M.dim
  kind := M.kind
  carrier := M ⊕ M
  presentation :=
    ⟨⟨inferInstance,inferInstance,_,(doubleAtlas M).1⟩,
      ⟨_,SmoothManifolds.maximalExtension_isMaximal (doubleAtlas M)⟩⟩
  model := M.model
  inclusion := M.inclusion
  compatible := SmoothManifolds.subset_maximalExtension (doubleAtlas M)

theorem doubleClosed (M : Manifold) (h : Closed M) : Closed (doubleM M) := by
  let _ := h.1
  constructor
  · exact (inferInstance : CompactSpace (M ⊕ M))
  · change M.model.boundary (M ⊕ M) = ∅
    simp [ModelWithCorners.boundary_disjointUnion,h.2]

theorem leftEmb (M : Manifold) : Embedding M (doubleM M) Sum.inl := by
  refine ⟨⟨ContMDiff.inl,?_⟩,IsOpenEmbedding.inl.isEmbedding⟩
  intro x
  change Function.Injective (mfderiv M.model M.model (@Sum.inl M M) x)
  rw [mfderiv_sumInl (p := Sum.inl x)]
  exact Function.injective_id

theorem rightEmb (M : Manifold) : Embedding M (doubleM M) Sum.inr := by
  refine ⟨⟨ContMDiff.inr,?_⟩,IsOpenEmbedding.inr.isEmbedding⟩
  intro x
  change Function.Injective (mfderiv M.model M.model (@Sum.inr M M) x)
  rw [mfderiv_sumInr]
  exact Function.injective_id

theorem sumFamily {M : Type} [TopologicalSpace M] {f h : M → Datum g r d q}
    (hf : Family f) (hh : Family h) : Family (Sum.elim f h) := by
  apply IsotopyLift.family_local
  have hc : Continuous (Sum.elim (id : M → M) (id : M → M)) :=
    continuous_id.sumElim continuous_id
  rintro (x|x)
  · refine ⟨_,family_comp hf hc,?_⟩
    filter_upwards [IsOpenEmbedding.inl.isOpen_range.mem_nhds
      (show Sum.inl x ∈ Set.range (@Sum.inl M M) from ⟨x,rfl⟩)] with y hy
    obtain ⟨z,rfl⟩ := hy
    rfl
  · refine ⟨_,family_comp hh hc,?_⟩
    filter_upwards [IsOpenEmbedding.inr.isOpen_range.mem_nhds
      (show Sum.inr x ∈ Set.range (@Sum.inr M M) from ⟨x,rfl⟩)] with y hy
    obtain ⟨z,rfl⟩ := hy
    rfl

abbrev voidM (M : Manifold) : Manifold :=
  Collars.fromAtlas (X := _root_.Empty) M.model M.inclusion ∅
    ⟨(fun x => nomatch x), fun _ h => False.elim h⟩

def emptyLike (A : Cycle g n X) : Cycle g n X :=
  { A with
    M := voidM A.M
    closed := ⟨(inferInstance : CompactSpace _root_.Empty), Set.eq_empty_of_forall_notMem fun x => nomatch x⟩
    label := ⟨(fun x => nomatch x),continuous_iff_continuousAt.mpr (fun x => nomatch x)⟩
    emb := _root_.Empty.elim
    embedded := ⟨(fun x => nomatch x),
      (show Continuous (@_root_.Empty.elim (V A.d)) from continuous_of_discreteTopology).isClosedEmbedding (fun x => nomatch x) |>.isEmbedding,
      fun x => nomatch x⟩
    data := fun x => nomatch x
    normal := fun x => nomatch x
    regular := fun x => nomatch x }
end Double

open IsotopyLift (first pad ordered stabilize stab_family stab_normal trivialBlock standard append_cont)
open DeformationTrace (domain diffLinear joinLinear)
open Module

theorem enough_normal {M : Manifold} {f : M → V d} (hf : Embedded M f)
    (x : M) (a : Datum g r d q) (hd : M.dim + r = d)
    (h : ∀ v : a.normal, ∀ u : Tangent M x,
      v.val ⬝ᵥ (mfderiv M.model 𝓘(ℝ,V d) f x u : V d) = 0) : NormalAt M f x a := by
  rw [IsotopyLift.normal_iff]
  apply Submodule.eq_of_le_of_finrank_eq
  · intro v hv
    rw [IsotopyLift.normalSpace, Submodule.mem_comap, Submodule.mem_orthogonal]
    simp only [LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact h ⟨v,hv⟩
  · let L := (IsotopyLift.derivE M f x).toLinearMap
    have hi : Function.Injective L := (IsotopyLift.flat d).symm.injective.comp (hf.2.2 x)
    have eq := L.range.finrank_add_finrank_orthogonal
    rw [LinearMap.finrank_range_of_inj hi] at eq
    have ec : finrank ℝ (IsotopyLift.normalSpace M f x) = finrank ℝ L.rangeᗮ :=
      (LinearEquiv.ofSubmodule' (IsotopyLift.flat d).symm.toLinearEquiv L.rangeᗮ).finrank_eq
    rw [a.iso.finrank_eq,a.plane.rank,ec]
    have eq2 : M.dim + finrank ℝ L.rangeᗮ = d := by
      convert eq using 2 <;> simp [SmoothManifolds.ModelData.Euclidean,IsotopyLift.Eu]
    exact Nat.add_left_cancel (hd.trans eq2.symm)

theorem blockEmbedded {M : Manifold} [CompactSpace M] {f : M → V d}
    (hf : Embedded M f) (k : ℕ) :
    Embedded M (fun x => Fin.append (f x) (0 : V k)) := by
  apply Collars.regular_of_recovery (f := (pad d k).toContinuousLinearMap ∘ f)
    ((pad d k).toContinuousLinearMap.contMDiff.comp hf.1) hf (first d k).toContinuousLinearMap
  intro x
  ext i
  exact Fin.append_left _ _ i

namespace Rounded

def position (v : V d) (u : ℝ) : V (d+2) := Fin.append v ![0,u]

theorem decomp (v : V (d+2)) :
    Fin.append (first d 2 v) ![v (Fin.natAdd d 0),v (Fin.natAdd d 1)] = v := by
  funext i
  cases i using Fin.addCases with
  | left i => simp [first]
  | right i => fin_cases i <;> simp

theorem last_eq (d : ℕ) : Fin.natAdd d (1 : Fin 2) = Fin.last (d+1) := by
  apply Fin.ext; simp

def normalMap (d : ℕ) (t : ℝ) : V (d+2) →ₗ[ℝ] V (d+2+1) where
  toFun v := Fin.snoc (Fin.append (first d 2 v)
    ![v (Fin.natAdd d 0),a t * v (Fin.natAdd d 1)]) (b t * v (Fin.natAdd d 1))
  map_add' v w := by
    funext i
    cases i using Fin.lastCases with
    | last => simp [mul_add]
    | cast i =>
      cases i using Fin.addCases with
      | left i => simp
      | right i => fin_cases i <;> simp [-Fin.castSucc_natAdd,mul_add]
  map_smul' c v := by
    funext i
    cases i using Fin.lastCases with
    | last => simp [-Fin.castSucc_natAdd,mul_left_comm]
    | cast i =>
      cases i using Fin.addCases with
      | left i => simp
      | right i => fin_cases i <;> simp [-Fin.castSucc_natAdd,mul_left_comm]

theorem normalMap_inj (t : ℝ) : Function.Injective (normalMap d t) := by
  intro v w he
  have e1 : first d 2 v = first d 2 w := by
    funext i
    simpa [-Fin.castSucc_natAdd,normalMap] using congrFun he (Fin.castAdd 2 i).castSucc
  have e2 : v (Fin.natAdd d 0) = w (Fin.natAdd d 0) := by
    simpa [-Fin.castSucc_natAdd,normalMap] using congrFun he (Fin.natAdd d (0 : Fin 2)).castSucc
  have e3 : a t * v (Fin.natAdd d 1) = a t * w (Fin.natAdd d 1) := by
    simpa [-Fin.castSucc_natAdd,normalMap] using congrFun he (Fin.natAdd d (1 : Fin 2)).castSucc
  have e4 : b t * v (Fin.natAdd d 1) = b t * w (Fin.natAdd d 1) := by
    simpa [-Fin.castSucc_natAdd,normalMap] using congrFun he (Fin.last _)
  have e5 : v (Fin.natAdd d 1) = w (Fin.natAdd d 1) := by
    by_cases h : a t = 0
    · exact mul_left_cancel₀ (show b t ≠ 0 by
        intro hb; have := (normal t).1; simp [h,hb] at this) e4
    · exact mul_left_cancel₀ h e3
  exact (decomp v).symm.trans (by rw [e1,e2,e5,decomp])

theorem normalMap_cont {Y : Type} [TopologicalSpace Y] {v : Y → V (d+2)} {f : Y → ℝ}
    (hv : Continuous v) (hf : Continuous f) : Continuous (fun y => normalMap d (f y) (v y)) := by
  have ca := continuous_normal.1.comp hf
  have cb := continuous_normal.2.comp hf
  apply continuous_pi
  intro i
  cases i using Fin.lastCases with
  | last => simp only [normalMap,LinearMap.coe_mk,AddHom.coe_mk,Fin.snoc_last]
            exact cb.mul ((continuous_apply _).comp hv)
  | cast i =>
    cases i using Fin.addCases with
    | left i => simpa [-Fin.castSucc_natAdd,normalMap,first] using! (continuous_apply (Fin.castAdd 2 i)).comp hv
    | right i =>
      fin_cases i
      · simpa [-Fin.castSucc_natAdd,normalMap] using! (continuous_apply (Fin.natAdd d (0 : Fin 2))).comp hv
      · simpa [-Fin.castSucc_natAdd,normalMap] using! ca.mul ((continuous_apply (Fin.natAdd d (1 : Fin 2))).comp hv)

abbrev move (c : Datum g r (d+2) q) (t : ℝ) :=
  LinearEquiv.ofInjective ((normalMap d t).comp c.normal.subtype)
    ((normalMap_inj t).comp c.normal.subtype_injective)

abbrev bentDatum (c : Datum g r (d+2) q) (t : ℝ) := push c (move c t)

theorem move_carries (c : Datum g r (d+2) q) (t : ℝ) :
    Carries c (bentDatum c t) (normalMap d t) id :=
  push_carries (TraceGlue.carries_self c) (move c t) _ (by rintro v w rfl; rfl)

theorem orthog (v : V (d+2)) (w : V d) (t u : ℝ) :
    (normalMap d t v) ⬝ᵥ (Fin.snoc (position w (deriv p t * u)) (deriv h t * u) : V (d+2+1))
      = first d 2 v ⬝ᵥ w := by
  unfold dotProduct
  rw [Fin.sum_univ_castSucc]
  simp only [normalMap,LinearMap.coe_mk,AddHom.coe_mk,Fin.snoc_last,Fin.snoc_castSucc,position]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Fin.sum_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination (v (Fin.natAdd d 1) * u) * (normal t).2

end Rounded

namespace Rounded
theorem pos_eq (v : V d) (u : ℝ) :
    position v u = Fin.append v (0 : V 2) + position (0 : V d) u := by
  funext i
  cases i using Fin.addCases <;> simp [position]

theorem pos_inj {v w : V d} {u z : ℝ} (he : position v u = position w z) :
    v = w ∧ u = z := by
  constructor
  · funext i
    simpa [position] using congrFun he (Fin.castAdd 2 i)
  · simpa [position] using congrFun he (Fin.natAdd d (1 : Fin 2))

def amb (A : Cycle g n X) (z : ℝ × A.M) : V (A.d+2+1) :=
  Fin.snoc (position (A.emb z.2) (p z.1)) (h z.1)

theorem amb_smooth (A : Cycle g n X) :
    ContMDiff (domain A.M) 𝓘(ℝ,V (A.d+2+1)) ∞ (amb A) := by
  apply contMDiff_pi_module_iff.mpr
  intro i
  cases i using Fin.lastCases with
  | last =>
    simp only [amb,Fin.snoc_last]
    exact arc.2.1.comp_contMDiff contMDiff_fst
  | cast i =>
    simp only [amb,Fin.snoc_castSucc,position]
    cases i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact (contMDiff_pi_module_iff.mp A.embedded.1 i).comp contMDiff_snd
    | right i =>
      simp only [Fin.append_right]
      fin_cases i
      · exact contMDiff_const
      · exact arc.1.comp_contMDiff contMDiff_fst

theorem diffTime {M : Manifold} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (z : ℝ × M) (u : ℝ) (v : Tangent M z.2) :
    (mfderiv (domain M) 𝓘(ℝ) (f ∘ Prod.fst) z (u,v) : ℝ) = deriv f z.1 * u := by
  rw [mfderiv_comp _ (hf.differentiable (by simp) _).mdifferentiableAt mdifferentiableAt_fst,
    mfderiv_eq_fderiv,mfderiv_fst]
  change fderiv ℝ f z.1 u = _
  exact fderiv_eq_deriv_mul

theorem amb_deriv (A : Cycle g n X) (z : ℝ × A.M) (u : ℝ) (v : Tangent A.M z.2) :
    (mfderiv (domain A.M) 𝓘(ℝ,V (A.d+2+1)) (amb A) z (u,v) : V (A.d+2+1)) =
      Fin.snoc (position (mfderiv A.M.model 𝓘(ℝ,V A.d) A.emb z.2 v) (deriv p z.1 * u))
        (deriv h z.1 * u) := by
  funext i
  have he := diffLinear (amb_smooth A) z u v (ContinuousLinearMap.proj i)
  refine he.symm.trans ?_
  cases i using Fin.lastCases with
  | last =>
    have e : (ContinuousLinearMap.proj (Fin.last (A.d+2)) : V (A.d+2+1) →L[ℝ] ℝ) ∘ amb A =
        h ∘ Prod.fst := by ext; simp [amb]
    rw [e,Fin.snoc_last]
    exact diffTime arc.2.1 z u v
  | cast i =>
    rw [Fin.snoc_castSucc]
    cases i using Fin.addCases with
    | left i =>
      let L := (ContinuousLinearMap.proj i : V A.d →L[ℝ] ℝ)
      have e : (ContinuousLinearMap.proj (Fin.castAdd 2 i).castSucc : V (A.d+2+1) →L[ℝ] ℝ)
          ∘ amb A = L ∘ (A.emb ∘ Prod.snd) := by ext; simp [amb,L,position]
      rw [e,diffLinear (A.embedded.1.comp contMDiff_snd),
        mfderiv_comp z (A.embedded.1.mdifferentiable (by simp) _) mdifferentiableAt_snd,mfderiv_snd]
      exact (Fin.append_left _ _ i).symm
    | right i =>
      have e : (ContinuousLinearMap.proj (Fin.natAdd A.d i).castSucc : V (A.d+2+1) →L[ℝ] ℝ)
          ∘ amb A = (fun z => ![(0:ℝ),p z.1] i) := by
        ext; simp [amb,position,-Fin.castSucc_natAdd]
      rw [e]
      refine Eq.trans ?_ (Fin.append_right (mfderiv A.M.model 𝓘(ℝ,V A.d) A.emb z.2 v : V A.d) ![0,deriv p z.1 * u] i).symm
      fin_cases i
      · simp [mfderiv_const]; rfl
      · exact diffTime arc.1 z u v

theorem amb_inj (A : Cycle g n X) (z : ℝ × A.M) :
    Function.Injective (mfderiv (domain A.M) 𝓘(ℝ,V (A.d+2+1)) (amb A) z) := by
  suffices ∀ u w : ℝ, ∀ v y : Tangent A.M z.2,
      mfderiv (domain A.M) 𝓘(ℝ,V (A.d+2+1)) (amb A) z (u,v) =
      mfderiv (domain A.M) 𝓘(ℝ,V (A.d+2+1)) (amb A) z (w,y) → (u,v) = (w,y) from
    fun u v => this u.1 v.1 u.2 v.2
  intro u w v y e
  have e' := (amb_deriv A z u v).symm.trans (e.trans (amb_deriv A z w y))
  have ep := Prod.mk.inj (DeformationTrace.joinInjective _ e')
  obtain ⟨ev,eu⟩ := pos_inj ep.1
  refine Prod.ext ?_ (A.embedded.2.2 _ ev)
  rcases regular z.1 with hp|hh
  · exact mul_left_cancel₀ hp eu
  · exact mul_left_cancel₀ hh ep.2

variable {W : Manifold}
theorem bendEmbedded (A : Cycle g n X) [CompactSpace W] (j : W ≃ₜ Time × A.M)
    (hj : ContMDiff W.model (domain A.M) ∞ (fun y => ((j y).1.val,(j y).2)))
    (hd : ∀ w, Function.Bijective (mfderiv W.model (domain A.M)
      (fun y => ((j y).1.val,(j y).2)) w)) :
    Embedded W (amb A ∘ fun y => ((j y).1.val,(j y).2)) := by
  have hf := (amb_smooth A).comp hj
  refine ⟨hf,(hf.continuous.isClosedEmbedding ?_).isEmbedding,?_⟩
  · intro x y e
    have ep := Prod.mk.inj (DeformationTrace.joinInjective _ e)
    obtain ⟨es,eh⟩ := pos_inj ep.1
    exact j.injective (Prod.ext (Subtype.ext (inj (j x).1.property (j y).1.property
      (Prod.ext eh ep.2))) (A.embedded.2.1.injective es))
  · intro w
    rw [mfderiv_comp w ((amb_smooth A).mdifferentiable (by simp) _)
      (hj.mdifferentiable (by simp) _)]
    exact (amb_inj A _).comp (hd w).1

abbrev two : Even 2 := ⟨1,rfl⟩
abbrev extended (A : Cycle g n X) (x : A.M) := stabilize (A.data x) two

theorem bendNormal (A : Cycle g n X) [CompactSpace W] (j : W ≃ₜ Time × A.M)
    (hj : ContMDiff W.model (domain A.M) ∞ (fun y => ((j y).1.val,(j y).2)))
    (hd : ∀ w, Function.Bijective (mfderiv W.model (domain A.M)
      (fun y => ((j y).1.val,(j y).2)) w)) (hw : W.dim = n+1) (w : W) :
    NormalAt W (amb A ∘ fun y => ((j y).1.val,(j y).2)) w
      (bentDatum (extended A (j w).2) (j w).1.val) := by
  apply enough_normal (bendEmbedded A j hj hd) w _ (by rw [hw,A.size]; omega)
  intro v u
  obtain ⟨v,rfl⟩ := (move (extended A (j w).2) (j w).1.val).surjective v
  rw [mfderiv_comp w ((amb_smooth A).mdifferentiable (by simp) _)
    (hj.mdifferentiable (by simp) _)]
  let z := ((j w).1.val,(j w).2)
  let y : ℝ × Tangent A.M z.2 :=
    mfderiv W.model (domain A.M) (fun x => ((j x).1.val,(j x).2)) w u
  change normalMap A.d z.1 v.val ⬝ᵥ
    (mfderiv (domain A.M) 𝓘(ℝ,V (A.d+2+1)) (amb A) z (y.1,y.2) : V (A.d+2+1)) = 0
  rw [amb_deriv]
  refine (orthog v.val (mfderiv A.M.model 𝓘(ℝ,V A.d) A.emb z.2 y.2) z.1 y.1).trans ?_
  exact (A.normal z.2 (first A.d 2 v.val)).mp v.property y.2

end Rounded

theorem sideRegular {M W : Manifold} {i : M → W} (hi : Embedding M W i)
    (hd : M.dim = W.dim) {f : W → V d} (hf : ContMDiff W.model 𝓘(ℝ,V d) ∞ f)
    (he : Embedded M (f ∘ i)) (x : M) {c : Datum g r d q}
    (hn : NormalAt M (f ∘ i) x c) :
    Function.Injective (mfderiv W.model 𝓘(ℝ,V d) f (i x)) ∧ NormalAt W f (i x) c := by
  have hc := mfderiv_comp x (hf.mdifferentiable (by simp) (i x))
    (hi.1.1.mdifferentiable (by simp) x)
  have sur : Function.Surjective (mfderiv M.model W.model i x) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv M.model W.model i x).toLinearMap) ?_).mp (hi.1.2 x)
    change finrank ℝ (SmoothManifolds.ModelData.Euclidean M.dim) =
      finrank ℝ (SmoothManifolds.ModelData.Euclidean W.dim)
    rw [hd]
  have hh := he.2.2 x
  rw [hc] at hh
  constructor
  · intro u v e
    obtain ⟨p,rfl⟩ := sur u
    obtain ⟨q,rfl⟩ := sur v
    exact congrArg _ (hh (a₁ := p) (a₂ := q) e)
  · intro v
    rw [hn v,hc]
    symm; apply sur.forall

namespace Rounded
theorem posReg (A : Cycle g n X) (z : ℝ) :
    Embedded A.M (fun x => position (A.emb x) z) ∧
    ∀ x, NormalAt A.M (fun x => position (A.emb x) z) x (extended A x) := by
  let _ := A.closed.1
  let f := fun x => Fin.append (A.emb x) (0 : V 2)
  have eq : (fun x => position (A.emb x) z) =
      (fun x => LinearEquiv.refl ℝ (V (A.d+2)) (f x) + position (0 : V A.d) z) :=
    funext fun _ => pos_eq _ _
  rw [eq]
  obtain ⟨h,e⟩ := affine_embedding (blockEmbedded A.embedded 2)
    (LinearEquiv.refl ℝ _) (position (0 : V A.d) z)
  refine ⟨h,fun x v => ?_⟩
  rw [stab_normal A.embedded (A.normal x) two v]
  exact forall_congr' fun u => iff_of_eq (congrArg
    (fun z : V (A.d+2) => (∑ i, v i * z i) = 0) (e x u).symm)

theorem flip_first (v : V (d+2)) : first d 2 (flipLast (d+1) v) = first d 2 v := by
  funext i
  have ne : Fin.castAdd 2 i ≠ Fin.last (d+1) := fun e => by
    have := congrArg Fin.val e
    simp at this; omega
  simp [first,flipLast,ne]

theorem posReflected (A : Cycle g n X) (x : A.M) :
    NormalAt A.M (fun x => position (A.emb x) 1) x (reflected (extended A x)) := by
  intro v
  obtain ⟨v,rfl⟩ := (flipLast (A.d+1)).surjective v
  refine Iff.trans ?_ ((posReg A 1).2 x _)
  have mem : flipLast (A.d+1) v ∈ (reflected (extended A x)).normal ↔
      v ∈ (extended A x).normal :=
    ⟨fun ⟨u,hu,e⟩ => (flipLast _).injective e ▸ hu,fun hv => ⟨v,hv,rfl⟩⟩
  rw [mem]
  change first A.d 2 v ∈ (A.data x).normal ↔ first A.d 2 (flipLast (A.d+1) v) ∈ (A.data x).normal
  rw [flip_first]

theorem reflected_family (A : Cycle g n X) :
    Family (fun x => reflected (extended A x)) :=
  push_family (stab_family A.regular two)
    (fun x => (flipLast (A.d+1)).submoduleMap (extended A x).normal)
    (fun _ _ hv => (flipLast (A.d+1)).toContinuousLinearEquiv.continuous.comp hv)

abbrev front (A : Cycle g n X) : Cycle g n X where
  M := A.M
  dim := A.dim
  closed := A.closed
  label := A.label
  r := A.r+2
  d := A.d+2
  q := A.q+2
  size := by rw [A.size, Nat.add_assoc]
  fits := Nat.add_le_add_right A.fits _
  unitaryStage := fun h => ⟨(A.unitaryStage h).1.add two,(A.unitaryStage h).2.add two⟩
  framedStage := fun h => by rw [A.framedStage h]
  emb x := position (A.emb x) 0
  embedded := (posReg A 0).1
  data := extended A
  normal := (posReg A 0).2
  regular := stab_family A.regular two

abbrev back (A : Cycle g n X) : Cycle g n X :=
  { front A with
    emb := fun x => position (A.emb x) 1
    embedded := (posReg A 1).1
    data := fun x => reflected (extended A x)
    normal := posReflected A
    regular := reflected_family A }

theorem frontStable (A : Cycle g n X) : Stable A (front A) := by
  refine ⟨.add ⟨Equiv.refl _,⟨contMDiff_id,contMDiff_id,fun _ => rfl⟩,2,_,standard g two,
    rfl,rfl,fun x => ⟨?_,ordered _ two⟩⟩⟩
  exact congrArg (Fin.append (A.emb x)) (show ![(0:ℝ),0] = (0 : V 2) by
    funext i; fin_cases i <;> rfl)

def bothEmb (A : Cycle g n X) : (A.M ⊕ A.M) → V (A.d+2) :=
  Sum.elim (front A).emb (back A).emb

def bothData (A : Cycle g n X) : (A.M ⊕ A.M) → Datum g (A.r+2) (A.d+2) (A.q+2) :=
  Sum.elim (front A).data (back A).data

theorem bothReg (A : Cycle g n X) :
    Embedded (doubleM A.M) (bothEmb A) ∧
    ∀ x, NormalAt (doubleM A.M) (bothEmb A) x (bothData A x) := by
  let _ := A.closed.1
  have hs : ContMDiff A.M.model 𝓘(ℝ,V (A.d+2)) ∞ (bothEmb A) :=
    ContMDiff.sumElim (posReg A 0).1.1 (posReg A 1).1.1
  have he : Function.Injective (bothEmb A) := by
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl ((front A).embedded.2.1.injective e)
    · exact (zero_ne_one (pos_inj e).2).elim
    · exact (one_ne_zero (pos_inj e).2).elim
    · exact congrArg Sum.inr ((back A).embedded.2.1.injective e)
  have hh : ∀ x, Function.Injective (mfderiv A.M.model 𝓘(ℝ,V (A.d+2)) (bothEmb A) x) ∧
      NormalAt (doubleM A.M) (bothEmb A) x (bothData A x) := by
    rintro (x|x)
    · exact sideRegular (leftEmb A.M) rfl (f := bothEmb A) hs (front A).embedded x ((front A).normal x)
    · exact sideRegular (rightEmb A.M) rfl (f := bothEmb A) hs (back A).embedded x ((back A).normal x)
  exact ⟨⟨hs,(hs.continuous.isClosedEmbedding he).isEmbedding,fun x => (hh x).1⟩,fun x => (hh x).2⟩

abbrev both (A : Cycle g n X) : Cycle g n X :=
  { front A with
    M := doubleM A.M
    closed := doubleClosed A.M A.closed
    label := ⟨Sum.elim A.label A.label,A.label.continuous.sumElim A.label.continuous⟩
    emb := bothEmb A
    embedded := (bothReg A).1
    data := bothData A
    normal := (bothReg A).2
    regular := sumFamily (front A).regular (back A).regular }

theorem union (A : Cycle g n X) : Union A (back A) (both A) := by
  refine ⟨front A,back A,frontStable A,⟨.refl _⟩,Sum.inl,Sum.inr,
    ⟨leftEmb A.M,rfl,rfl,rfl,fun x => ⟨rfl,rfl,carries_id _⟩⟩,
    ⟨rightEmb A.M,rfl,rfl,rfl,fun x => ⟨rfl,rfl,carries_id _⟩⟩,?_⟩
  have e : Sum.elim (@Sum.inl A.M A.M) Sum.inr = id := by funext x; cases x <;> rfl
  rw [e]
  exact Function.bijective_id
end Rounded

theorem push_compare (c : Datum g r d q) {P : Submodule ℝ (V e)} {Q : Submodule ℝ (V l)}
    (L : c.normal ≃ₗ[ℝ] P) (K : c.normal ≃ₗ[ℝ] Q)
    (i : V e → V l) (hi : ∀ v, (K v).val = i (L v).val) :
    Carries (push c L) (push c K) i id := by
  refine ⟨rfl,fun v => ⟨K (L.symm v),?_,?_⟩,fun b => ⟨(b.map L.symm).map K,?_,rfl,?_⟩⟩
  · rw [hi,L.apply_symm_apply]
  · exact congrArg Subtype.val (push_iso c K _)
  · rw [push_orient]
    have hb : (b.map L.symm).map L = b := by
      ext i; simp [Basis.map_apply]
    exact (push_orient c L (b.map L.symm)).symm.trans (congrArg _ hb)
  · intro j
    simp only [Basis.map_apply,hi,L.apply_symm_apply]
    rfl

namespace Rounded
open Real

theorem p_zero {t : ℝ} (ht : t < 1/8) : p t = 0 := by
  simp [p,smoothTransition.zero_of_nonpos (by linarith : 8*t-1 ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith : 8*t-6 ≤ 0)]

theorem p_one {t : ℝ} (ht : 7/8 < t) : p t = 1 := by
  simp [p,smoothTransition.one_of_one_le (by linarith : 1 ≤ 8*t-1),
    smoothTransition.one_of_one_le (by linarith : 1 ≤ 8*t-6)]

theorem mid {t : ℝ} (hl : 1/8 ≤ t) (hu : t ≤ 7/8) : 1/8 ≤ h t ∧ h t ≤ 7/8 := by
  unfold h
  have a := smoothTransition.nonneg (4*t-3/2)
  have b := smoothTransition.le_one (4*t-3/2)
  rcases le_total 0 (1-2*t) with c|c <;> constructor <;> nlinarith

theorem region (t : Time) :
    (t.val < 1/8 ∧ h t.val = t.val) ∨
      (7/8 < t.val ∧ h t.val = 1-t.val) ∨ (1/8 ≤ h t.val ∧ h t.val ≤ 7/8) := by
  rcases lt_or_ge t.val (1/8) with e|e
  · exact Or.inl ⟨e,h_left (by linarith)⟩
  rcases lt_or_ge (7/8) t.val with e'|e'
  · exact Or.inr (Or.inl ⟨e',h_right (by linarith)⟩)
  exact Or.inr (Or.inr (mid e e'))

theorem upper (t : Time) : 0 ≤ h t.val ∧ h t.val ≤ 7/8 := by
  obtain ⟨lo,hi⟩ := t.property
  rcases region t with ⟨_,e⟩|⟨_,e⟩|⟨_,_⟩ <;> constructor <;> linarith

theorem face (t : Time) : t.val = 0 ∨ t.val = 1 ↔ h t.val = 0 ∨ h t.val = 1 := by
  constructor
  · rintro (e|e)
    · rw [e,h_left (by norm_num : (0:ℝ) ≤ 3/8)]; exact Or.inl rfl
    · rw [e,h_right (by norm_num : (5:ℝ)/8 ≤ 1),sub_self]; exact Or.inl rfl
  · rintro (e|e)
    · rcases region t with ⟨_,a⟩|⟨_,a⟩|⟨_,_⟩
      · left; linarith
      · right; linarith
      · linarith
    · linarith [(upper t).2]

theorem leftCarry (c : Datum g r (d+2) q) (t : ℝ) (ht : t < 1/8) :
    Carries c (bentDatum c t) (fun v => Fin.snoc v 0) id := by
  apply push_carries (TraceGlue.carries_self c)
  intro v w hw
  change normalMap d t w.val = Fin.snoc v 0
  rw [show w.val = v from hw]
  simp only [normalMap,LinearMap.coe_mk,AddHom.coe_mk,(left ht).1,(left ht).2,one_mul,zero_mul,decomp]

theorem flip_eq (v : V (d+2)) :
    flipLast (d+1) v =
    Fin.append (first d 2 v) ![v (Fin.natAdd d 0),-v (Fin.natAdd d 1)] := by
  have eq := decomp (flipLast (d+1) v)
  rw [flip_first] at eq
  have e : Fin.natAdd d (0 : Fin 2) ≠ Fin.last (d+1) := by
    intro e; have := congrArg Fin.val e; simp at this
  rw [← eq]
  simp [flipLast,e,last_eq]

theorem rightCarry (c : Datum g r (d+2) q) (t : ℝ) (ht : 7/8 < t) :
    Carries (reflected c) (bentDatum c t) (fun v => Fin.snoc v 0) id := by
  apply push_compare
  intro v
  change normalMap d t v.val = Fin.snoc (flipLast (d+1) v.val) 0
  rw [flip_eq]
  simp [normalMap,(right ht).1,(right ht).2]

theorem existsBent (A : Cycle g n X) :
    ∃ T : Trace g n X, NormalTransportSpec.Bent A T ∧
      Collar T (both A) 0 ∧ Collar T (emptyLike (front A)) 1 := by
  obtain ⟨W,hW,hw,j,hj,hs,hd⟩ := DeformationTrace.cylinder A.M A.closed
  let T : Trace g n X := {
    W := W
    dim := hw.trans (congrArg (· + 1) A.dim)
    compact := hW
    label := ⟨fun w => A.label (j w).2,A.label.continuous.comp j.continuous.snd⟩
    r := A.r+2
    d := A.d+2
    q := A.q+2
    size := (front A).size
    fits := (front A).fits
    unitaryStage := (front A).unitaryStage
    framedStage := (front A).framedStage
    space := fun w => position (A.emb (j w).2) (p (j w).1.val)
    height := fun w => h (j w).1.val
    interval := fun w => ⟨(upper (j w).1).1,le_trans (upper (j w).1).2 (by norm_num)⟩
    boundary := fun w => (hj w).trans (face _)
    embedded := bendEmbedded A j hs hd
    data := fun w => bentDatum (extended A (j w).2) (j w).1.val
    normal := bendNormal A j hs hd (hw.trans (congrArg (·+1) A.dim))
    regular := push_family (family_comp (stab_family A.regular two) j.continuous.snd)
      (fun w => move (extended A (j w).2) (j w).1.val)
      (fun U _ hv => normalMap_cont hv
        ((continuous_subtype_val.comp j.continuous.fst).comp continuous_subtype_val)) }
  refine ⟨T,?_,?_,?_⟩
  · refine ⟨p,h,a,b,arc,continuous_normal.1,continuous_normal.2,(left (by norm_num)).1,
      (right (by norm_num)).1,fun t _ => normal t,rfl,rfl,_,standard g two,
      (Equiv.prodComm _ _).trans j.symm.toEquiv,?_⟩
    intro x t
    change h (j (j.symm (t,x))).1.val = h t.val ∧ A.label (j (j.symm (t,x))).2 = _ ∧
      position (A.emb (j (j.symm (t,x))).2) (p (j (j.symm (t,x))).1.val) = _ ∧
      ∃ c, OrderedSum _ _ c _ _ ∧ Carries c
        (bentDatum (extended A (j (j.symm (t,x))).2) (j (j.symm (t,x))).1.val) _ _
    rw [j.apply_symm_apply]
    exact ⟨rfl,rfl,rfl,_,ordered (A.data x) two,move_carries (extended A x) t.val⟩
  · refine ⟨1/8,by norm_num,by norm_num,rfl,rfl,rfl,?_⟩
    intro z hz he
    have h0 : z < 1/8 := by linarith [le_abs_self (z-0)]
    constructor
    · intro w ew
      change h (j w).1.val = z at ew
      rcases region (j w).1 with ⟨e,_⟩|⟨e,_⟩|⟨_,_⟩
      · exact ⟨Sum.inl (j w).2,congrArg (position (A.emb (j w).2)) (p_zero e)⟩
      · exact ⟨Sum.inr (j w).2,congrArg (position (A.emb (j w).2)) (p_one e)⟩
      · linarith
    · change ∀ x : A.M ⊕ A.M, ∃ w : W, h (j w).1.val = z ∧
        position (A.emb (j w).2) (p (j w).1.val) = bothEmb A x ∧
        A.label (j w).2 = Sum.elim A.label A.label x ∧
        Carries (bothData A x) (bentDatum (extended A (j w).2) (j w).1.val)
          (fun v => Fin.snoc v 0) id
      rintro (x|x)
      · refine ⟨j.symm (⟨z,hz⟩,x),?_⟩
        rw [j.apply_symm_apply]
        exact ⟨h_left (by dsimp; linarith),congrArg (position (A.emb x)) (p_zero h0),
          rfl,leftCarry _ z h0⟩
      · have h1 : 7/8 < 1-z := by linarith
        refine ⟨j.symm (⟨1-z,sub_nonneg.mpr hz.2,sub_le_self _ hz.1⟩,x),?_⟩
        rw [j.apply_symm_apply]
        exact ⟨(h_right (by dsimp; linarith)).trans (sub_sub_cancel 1 z),
          congrArg (position (A.emb x)) (p_one h1),rfl,rightCarry _ (1-z) h1⟩
  · refine ⟨1/8,by norm_num,by norm_num,rfl,rfl,rfl,?_⟩
    intro z _ hz
    refine ⟨?_,fun x => nomatch x⟩
    intro w ew
    change h (j w).1.val = z at ew
    linarith [(upper (j w).1).2,neg_le_abs (z-1)]
end Rounded

/-- A linear inclusion of classifying spaces. The conditions apply to
the image of the complex plane and the size of the framed model. -/
structure Inclusion (g : StructureGroup) (q e : ℕ) where
  L : V q →ₗ[ℝ] V e
  inj : Function.Injective L
  unitary : g = .U → ∀ S : Submodule ℝ (V q), complexPlane S → complexPlane (S.map L)
  framed : g = .framed → e = q

namespace Inclusion
variable (i : Inclusion g q e)

abbrev equiv (S : Submodule ℝ (V q)) : S ≃ₗ[ℝ] S.map i.L :=
  LinearEquiv.ofBijective (i.L.submoduleMap S)
    ⟨LinearMap.submoduleMap_injective i.inj S,i.L.submoduleMap_surjective S⟩

abbrev change (a : Datum g r d q) : Datum g r d e where
  normal := a.normal
  plane := {
    space := a.plane.space.map i.L
    rank := (i.equiv _).finrank_eq.symm.trans a.plane.rank
    unitary := fun h => ⟨(a.plane.unitary h).1,i.unitary h _ (a.plane.unitary h).2⟩
    standard := by
      intro h
      have he := (i.framed h).trans (a.plane.standard h).1
      exact ⟨he,Submodule.eq_top_of_finrank_eq
        ((i.equiv _).finrank_eq.symm.trans (a.plane.rank.trans (by simp [V,he])))⟩
    sign := fun b => a.plane.sign (b.map (i.equiv _).symm)
    unsigned := fun h _ => a.plane.unsigned h _
    oriented := by
      intro h b c
      simpa only [IsotopyLift.matrix_map] using
        a.plane.oriented h (b.map (i.equiv _).symm) (c.map (i.equiv _).symm) }
  iso := a.iso.trans (i.equiv _)

theorem orient_eq (a : Datum g r d q) (u : Basis (Fin r) ℝ a.normal) :
    orient (i.change a) u = orient a u := by
  apply congrArg a.plane.sign
  ext k
  simp only [Basis.map_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem carries (a : Datum g r d q) : Carries a (i.change a) id i.L :=
  ⟨rfl,fun v => ⟨v,rfl,rfl⟩,fun u => ⟨u,i.orient_eq a u,rfl,fun _ => rfl⟩⟩

theorem family {Y : Type} [TopologicalSpace Y] (I : Y → Inclusion g q e)
    {F : Y → Datum g r d q} (h : Family F)
    (hc : ∀ (U : Set Y) (v : U → V q), Continuous v →
      Continuous (fun z => (I z.val).L (v z))) :
    Family (fun z => (I z).change (F z)) := by
  intro x
  obtain ⟨U,hU,hx,b,hb,hi,hs⟩ := h x
  exact ⟨U,hU,hx,b,hb,fun j => hc U _ (hi j), fun z =>
    ((I _).orient_eq _ _).trans ((hs z).trans ((I _).orient_eq _ _).symm)⟩
end Inclusion

theorem append_one (x : V d) : Fin.append x (0 : V 1) = (Fin.snoc x (0:ℝ) : V (d+1)) := by
  funext i
  cases i using Fin.addCases with
  | left i => change Fin.append x (0 : V 1) (Fin.castAdd 1 i) = (Fin.snoc x (0:ℝ) : V (d+1)) i.castSucc; rw [Fin.append_left,Fin.snoc_castSucc]
  | right i =>
    rw [Fin.append_right]
    have h : Fin.natAdd d i = Fin.last d := by fin_cases i; rfl
    rw [h,Fin.snoc_last]
    rfl

namespace Rounded
def rotateTarget (q : ℕ) (t : ℝ) : Inclusion .O (q+2) (q+2+1) :=
  ⟨normalMap q t,normalMap_inj t,by simp,by simp⟩

theorem frontMap (c : Datum .O r (d+2) (q+2)) :
    Carries c ((rotateTarget q 0).change c) id (fun v => Fin.append v (0 : V 1)) := by
  have eq : (fun v : V (q+2) => Fin.append v (0 : V 1)) = (rotateTarget q 0).L := by
    funext v
    have h := left (by norm_num : (0:ℝ) < 1/8)
    rw [append_one]
    simp only [rotateTarget,normalMap,LinearMap.coe_mk,AddHom.coe_mk,h.1,h.2,one_mul,zero_mul,decomp]
  rw [eq]
  exact Inclusion.carries _ _

theorem flip_iso (c : Datum .O r d q) (v : (stabilize c two).normal)
    (w : (stabilize c two).normal) (hw : w.val = flipLast (d+1) v.val) :
    ((stabilize c two).iso w).val =
      flipLast (q+1) ((stabilize c two).iso v).val := by
  let f : (stabilize c two).normal → c.normal := fun z => ⟨first d 2 z.val,z.property⟩
  have he : f w = f v := Subtype.ext (by change first d 2 w.val = _; rw [hw]; exact flip_first _)
  have h (z : (stabilize c two).normal) :
      ((stabilize c two).iso z).val =
      Fin.append (c.iso (f z)).val (fun j : Fin 2 => z.val (Fin.natAdd d j)) := rfl
  rw [h,h,he,hw,flip_eq,flip_eq]
  funext i
  cases i using Fin.addCases with
  | left i => simp [first]
  | right i => fin_cases i <;> simp

theorem backMap (c : Datum .O r d q) :
    Carries (reflected (d := d+1) (stabilize (k := 2) c two)) ((rotateTarget q 1).change (stabilize c two))
      id (fun v => Fin.append v (0 : V 1)) := by
  let a := stabilize c two
  let L := (flipLast (d+1)).submoduleMap a.normal
  have he : a.normal.map (flipLast (d+1)).toLinearMap = a.normal := by
    apply Submodule.eq_of_le_of_finrank_eq _ L.finrank_eq.symm
    rintro _ ⟨v,hv,rfl⟩
    change first d 2 (flipLast _ v) ∈ c.normal
    rw [flip_first]
    exact hv
  let K := LinearEquiv.ofEq _ _ he
  refine ⟨rfl,fun v => ⟨K v,rfl,?_⟩,fun b => ⟨b.map K,?_,rfl,?_⟩⟩
  · have hh : (K v).val = flipLast (d+1) (L.symm v).val :=
      (congrArg Subtype.val (L.apply_symm_apply v)).symm
    change normalMap q 1 (a.iso (K v)).val = Fin.append (a.iso (L.symm v)).val (0 : V 1)
    have ee := flip_iso c (L.symm v) (K v) hh
    have e1 (z : V (q+2)) : normalMap q 1 z = Fin.snoc (flipLast (q+1) z) 0 := by
      have h := right (by norm_num : (7:ℝ)/8 < 1)
      rw [flip_eq]
      simp [normalMap,h.1,h.2]
    rw [e1,append_one]
    have e2 : (a.iso (K v)).val = flipLast (q+1) (a.iso (L.symm v)).val := ee
    rw [e2]
    exact congrArg (fun z : V (q+2) => (Fin.snoc z (0:ℝ) : V (q+2+1)))
      ((flipLast (q+1)).symm_apply_apply _)
  · unfold orient
    rw [Grass.unsigned _ (by simp),Grass.unsigned _ (by simp)]
  · intro j; erw [Basis.map_apply]; rfl

abbrev turning (A : Cycle .O n X) (t : ℝ) : Cycle .O n X :=
  { front A with
    q := A.q+2+1
    fits := Nat.le.step (front A).fits
    unitaryStage := by simp
    framedStage := by simp
    emb := fun x => position (A.emb x) t
    embedded := (posReg A t).1
    data := fun x => (rotateTarget A.q t).change (extended A x)
    normal := (posReg A t).2
    regular := Inclusion.family (fun _ => rotateTarget A.q t) (front A).regular
      (fun _ _ hv => normalMap_cont hv continuous_const) }

set_option maxHeartbeats 700000 in
def turn (A : Cycle .O n X) : Deformation (turning A 0) (turning A 1) where
  u := Equiv.refl _
  param := ⟨contMDiff_id,contMDiff_id,fun _ => rfl⟩
  hd := rfl
  hq := rfl
  hr := rfl
  path z := position (A.emb z.2) z.1
  smooth := by
    apply ContMDiff.contMDiffOn
    apply contMDiff_pi_module_iff.mpr
    intro i
    unfold position
    cases i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact (contMDiff_pi_module_iff.mp A.embedded.1 i).comp contMDiff_snd
    | right i =>
      simp only [Fin.append_right]
      fin_cases i
      · exact contMDiff_const
      · exact contMDiff_fst
  slices t := (posReg A t.val).1
  data z := (rotateTarget A.q z.1.val).change (extended A z.2)
  regular := Inclusion.family (fun z : Time × A.M => rotateTarget A.q z.1.val)
    (family_comp (stab_family A.regular two) (show Continuous (Prod.snd : Time × A.M → A.M) from continuous_snd))
    (fun _ _ hv => normalMap_cont hv (continuous_subtype_val.comp continuous_subtype_val.fst))
  normal t := (posReg A t.val).2
  start _ := ⟨rfl,rfl⟩
  finish _ := ⟨rfl,carries_id _⟩

theorem sameO (A : Cycle .O n X) : Stable A (back A) := by
  have h0 : Enlarges (front A) (turning A 0) :=
    ⟨Equiv.refl _,⟨contMDiff_id,contMDiff_id,fun _ => rfl⟩,rfl,1,rfl,rfl,
      fun x => ⟨rfl,frontMap (extended A x)⟩⟩
  have h1 : Enlarges (back A) (turning A 1) :=
    ⟨Equiv.refl _,⟨contMDiff_id,contMDiff_id,fun _ => rfl⟩,rfl,1,rfl,rfl,
      fun x => ⟨rfl,backMap (A.data x)⟩⟩
  obtain ⟨p⟩ := frontStable A
  exact ⟨.compose (.compose p (.includeStage h0))
    (.compose (.deform (turn A)) (.reverse (.includeStage h1)))⟩
end Rounded

theorem inverse : NormalTransportSpec.inverse := by
  intro g n X _ A
  exact ⟨Rounded.back A,Rounded.both A,emptyLike (Rounded.front A),Rounded.union A,
    (inferInstance : IsEmpty _root_.Empty),by rintro rfl; exact Rounded.sameO A,
    Rounded.existsBent A⟩
variable {k m p t : ℕ}

namespace Stages

theorem compose {a : Datum g r d q} {b : Datum g s e p} {c : Datum g t l m}
    {i : V d → V e} {j : V q → V p} {f : V e → V l} {h : V p → V m}
    (hab : Carries a b i j) (hbc : Carries b c f h) :
    Carries a c (f ∘ i) (h ∘ j) := by
  obtain ⟨rfl,ab,uv⟩ := hab
  obtain ⟨rfl,bc,vw⟩ := hbc
  refine ⟨rfl,?_,?_⟩
  · intro v
    obtain ⟨w,hw,iw⟩ := ab v
    obtain ⟨z,hz,iz⟩ := bc w
    exact ⟨z,hz.trans (congrArg f hw), iz.trans (congrArg h iw)⟩
  · intro u
    obtain ⟨v,hv,_,ev⟩ := uv u
    obtain ⟨w,hw,_,ew⟩ := vw v
    exact ⟨w,hw.trans hv,rfl,fun k => (ew k).trans (congrArg f (ev k))⟩

theorem fromBasis {a : Datum g r d q} {b : Datum g s e p}
    (u : Basis (Fin r) ℝ a.normal) (v : Basis (Fin s) ℝ b.normal)
    (i : V d →ₗ[ℝ] V e) (j : V q →ₗ[ℝ] V p)
    (hr : s = r) (hs : orient b v = orient a u)
    (he : ∀ k, (v k).val = i (u (Fin.cast hr k)).val)
    (hf : ∀ k, (b.iso (v k)).val = j (a.iso (u (Fin.cast hr k))).val) :
    Carries a b i j := by
  subst s
  let L := u.equiv v (Equiv.refl _)
  have hL (k : Fin r) : L (u k) = v k := by simp [L]
  have hv : u.map L = v := by ext k : 1; rw [Basis.map_apply,hL]
  have ev : b.normal.subtype.comp L.toLinearMap = i.comp a.normal.subtype := by
    apply u.ext
    intro k
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hL]
    exact he k
  have ef : b.plane.space.subtype.comp (b.iso.toLinearMap.comp L.toLinearMap) =
      j.comp (a.plane.space.subtype.comp a.iso.toLinearMap) := by
    apply u.ext
    intro k
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hL]
    exact hf k
  refine ⟨rfl,fun w => ⟨L w, DFunLike.congr_fun ev w, DFunLike.congr_fun ef w⟩,
    fun w => ⟨w.map L,?_,rfl,fun k => ?_⟩⟩
  · rw [← hv] at hs
    unfold orient at *
    by_cases hg : g = .SO
    · rw [(b.plane.oriented hg ((u.map L).map b.iso) _).2,
          (a.plane.oriented hg (u.map a.iso) _).2,
          IsotopyLift.matrix_map,IsotopyLift.matrix_map,IsotopyLift.matrix_map,hs]
    · rw [Grass.unsigned _ hg,Grass.unsigned _ hg]
  · rw [Basis.map_apply]
    exact DFunLike.congr_fun ev (w k)

def atN (v : V d) (j : ℕ) : ℝ := if h : j < d then v ⟨j,h⟩ else 0

theorem atN_ext {v w : V d} (h : ∀ j, atN v j = atN w j) : v = w := by
  funext i; simpa [atN] using h i.val

theorem atN_resize (h : d = e) (v : V d) : atN (resize h v) = atN v := by subst e; rfl

theorem pad_at (v : V d) (i : ℕ) :
    atN (Fin.append v (0 : V k)) i = atN v i := by
  unfold atN
  split_ifs with h f f
  · exact Fin.append_left v (0 : V k) ⟨i,f⟩
  · let u : Fin k := ⟨i-d,by omega⟩
    rw [show (⟨i,h⟩ : Fin (d+k)) = Fin.natAdd d u by ext; simp [u]; omega,Fin.append_right]
    rfl
  · omega
  · rfl

def cols (v : Fin r → V d) (i j : ℕ) : ℝ :=
  if h : i < r then atN (v ⟨i,h⟩) j else if j+r = i+d then 1 else 0

theorem cols_old (v : Fin r → V d) (i : Fin r) (j : ℕ) :
    cols v i.val j = atN (v i) j := by simp [cols]

theorem cols_pad (v : Fin r → V d) (k : ℕ) (i : Fin r) (j : ℕ) :
    atN (Fin.append (v i) (0 : V k)) j = cols v i.val j := by rw [pad_at,cols_old]

theorem cols_new (v : Fin r → V d) (i : Fin k) (j : ℕ) :
    atN (Fin.append (0 : V d) ((Pi.basisFun ℝ (Fin k)) i)) j = cols v (r+i.val) j := by
  rw [cols,dite_eq_right (by omega : ¬r+i.val < r)]
  unfold atN
  split_ifs with h h' h'
  · rw [show (⟨j,h⟩ : Fin (d+k)) = Fin.natAdd d i by ext; simp; omega,Fin.append_right]
    simp
  · by_cases hj : j < d
    · exact Fin.append_left _ _ ⟨j,hj⟩
    · let u : Fin k := ⟨j-d,by omega⟩
      have hu : u ≠ i := by intro e; have := congrArg Fin.val e; simp [u] at this; omega
      rw [show (⟨j,h⟩ : Fin (d+k)) = Fin.natAdd d u by ext; simp [u]; omega,Fin.append_right]
      simp [Pi.basisFun_apply,Pi.single_eq_of_ne hu]
  · omega
  · rfl

def source (a : Datum g r d q) (u : Basis (Fin r) ℝ a.normal) : Fin r → V d :=
  fun i => (u i).val

def target (a : Datum g r d q) (u : Basis (Fin r) ℝ a.normal) : Fin r → V q :=
  fun i => (a.iso (u i)).val

def Records (a : Datum g r d q) (b : Datum g s e p) :=
  ∀ u : Basis (Fin r) ℝ a.normal, ∃ v : Basis (Fin s) ℝ b.normal,
    orient b v = orient a u ∧ ∀ (i : Fin s) (j : ℕ),
      atN (source b v i) j = cols (source a u) i.val j ∧
      atN (target b v i) j = cols (target a u) i.val j

theorem records_sum {a : Datum g r d q} {b : Datum g s e p} {c : Datum g k k k}
    (hc : Standard c) {hd : d+k = e} {hq : q+k = p}
    (hs : OrderedSum a c b hd hq) : Records a b := by
  obtain ⟨hr,hi,hb⟩ := hs
  subst s e p
  let L : (⊤ : Submodule ℝ (V k)) ≃ₗ[ℝ] c.normal := LinearEquiv.ofEq _ _ hc.1.symm
  let v := ((Pi.basisFun ℝ (Fin k)).map (IsotopyLift.topL k).symm).map L
  have hv (i : Fin k) : (v i).val = (Pi.basisFun ℝ (Fin k)) i := by
    unfold v; rw [Basis.map_apply,Basis.map_apply]; rfl
  have hv1 : orient c v = 1 := by
    by_cases h : g = .SO
    · rw [hc.2.2 h]
      have hh : (fun i j : Fin k => (v j).val i) = (1 : Matrix (Fin k) (Fin k) ℝ) := by
        ext i j
        simp [hv,Pi.basisFun_apply,Matrix.one_apply,Pi.single_apply]
      rw [hh,Matrix.det_one,ite_eq_left zero_lt_one]
    · exact c.plane.unsigned h _
  intro u
  obtain ⟨w,hw,_,ew⟩ := hb u v
  refine ⟨w,by rw [hw,hv1,mul_one],?_⟩
  have ei (i : Fin (r+k)) (x : a.normal) (y : c.normal)
      (e : (w i).val = Fin.append x.val y.val) :
      (b.iso (w i)).val = Fin.append (a.iso x).val y.val := by
    obtain ⟨z,hz,iz⟩ := hi x y
    have he : w i = z := Subtype.ext (e.trans hz.symm)
    rw [he]; rw [hc.2.1 y] at iz; exact iz
  intro i j
  specialize ew i
  simp only [Fin.cast_refl,resize,id_eq,Function.comp_id] at ew
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left] at ew
    have e := ei _ (u i) 0 ew
    simp only [ZeroMemClass.coe_zero] at e
    unfold source target
    rw [ew,e]
    exact ⟨cols_pad (source a u) k i j,cols_pad (target a u) k i j⟩
  | right i =>
    rw [Fin.append_right] at ew
    have e := ei _ 0 (v i) ew
    simp only [map_zero,ZeroMemClass.coe_zero,hv] at e ew
    unfold source target
    rw [ew,e]
    exact ⟨cols_new _ _ _,cols_new _ _ _⟩

theorem carries_basis {a : Datum g r d q} {b : Datum g s e p}
    {i : V d → V e} {j : V q → V p} (h : Carries a b i j)
    (u : Basis (Fin r) ℝ a.normal) :
    ∃ v : Basis (Fin s) ℝ b.normal, orient b v = orient a u ∧
      ∀ k, source b v k = i (source a u (Fin.cast h.1.symm k)) ∧
        target b v k = j (target a u (Fin.cast h.1.symm k)) := by
  obtain ⟨v,hv,h',ev⟩ := h.2.2 u
  refine ⟨v,hv,fun k => ⟨ev k,?_⟩⟩
  obtain ⟨w,hw,ew⟩ := h.2.1 (u (Fin.cast h' k))
  have e : v k = w := Subtype.ext ((ev k).trans hw.symm)
  unfold target; rw [e]; exact ew

theorem records_enlarge {a : Datum g r d q} {b : Datum g s e p}
    {hd : d = e} {hq : q+k = p}
    (h : Carries a b (resize hd) (fun v => resize hq (Fin.append v (0 : V k)))) :
    Records a b := by
  intro u
  obtain ⟨v,hv,ev⟩ := carries_basis h u
  refine ⟨v,hv,fun i j => ?_⟩
  obtain ⟨e1,e2⟩ := ev i
  rw [e1,e2,atN_resize,atN_resize,pad_at]
  exact ⟨(cols_old _ (Fin.cast h.1.symm i) _).symm,(cols_old _ (Fin.cast h.1.symm i) _).symm⟩

theorem cols_trans {v : Fin r → V d} {w : Fin s → V e} (hr : r ≤ s)
    (hd : e + r = d + s) (h : ∀ i j, atN (w i) j = cols v i.val j) :
    cols w = cols v := by
  funext i j
  by_cases hi : i < s
  · exact (cols_old w ⟨i,hi⟩ j).trans (h _ _)
  rw [cols,dite_eq_right hi,cols,dite_eq_right (by omega : ¬i < r)]
  split_ifs <;> first | rfl | omega

theorem Records.trans {a : Datum g r d q} {b : Datum g s e p} {c : Datum g t l m}
    (ab : Records a b) (bc : Records b c) (hr : r ≤ s)
    (hd : e+r=d+s) (hq : p+r=q+s) : Records a c := by
  intro u
  obtain ⟨v,hv,ev⟩ := ab u
  obtain ⟨w,hw,ew⟩ := bc v
  have ee := cols_trans hr hd (v := source a u) (w := source b v) (fun i j => (ev i j).1)
  have ef := cols_trans hr hq (v := target a u) (w := target b v) (fun i j => (ev i j).2)
  exact ⟨w,hw.trans hv,by rw [← ee,← ef]; exact ew⟩

def Extends (A B : Cycle g n X) :=
  ∃ u : A.M ≃ B.M, Param A B u ∧ ∀ x,
    atN (B.emb (u x)) = atN (A.emb x) ∧ Records (A.data x) (B.data (u x))

theorem Extends.trans (h : Extends A B) (j : Extends B C) (hr : A.r ≤ B.r)
    (hq : B.q+A.r = A.q+B.r) : Extends A C := by
  obtain ⟨u,⟨hu,hi,hl⟩,he⟩ := h
  obtain ⟨v,⟨hv,hj,hk⟩,hf⟩ := j
  exact ⟨u.trans v,⟨hv.comp hu,hi.comp hj,fun x => (hk _).trans (hl _)⟩,fun x =>
    ⟨(hf _).1.trans (he _).1,(he x).2.trans (hf _).2 hr
      (by rw [A.size,B.size]; omega) hq⟩⟩

theorem sum_extends (h : Stabilizes A B) :
    Extends A B ∧ A.r ≤ B.r ∧ B.q+A.r = A.q+B.r := by
  obtain ⟨u,hu,k,c,hc,hd,hq,he⟩ := h
  have hd' := A.size
  have he' := B.size
  refine ⟨⟨u,hu,fun x => ⟨?_,records_sum hc (he x).2⟩⟩,by omega,by omega⟩
  rw [(he x).1,atN_resize]
  exact funext (pad_at _)

theorem enlarge_extends (h : Enlarges A B) : Extends A B := by
  obtain ⟨u,hu,hd,k,hq,hr,he⟩ := h
  exact ⟨u,hu,fun x => ⟨by rw [(he x).1,atN_resize],records_enlarge (he x).2⟩⟩

theorem upgrade_extends (h : Upgrade A B k) : Extends A B := by
  obtain ⟨_,_,M,ha,hb⟩ := h
  obtain ⟨e,r,q⟩ := sum_extends ha
  exact e.trans (enlarge_extends hb) r q

theorem same_records {a : Datum g r d q} {b : Datum g s e p} {c : Datum g t l m}
    (ab : Records a b) (ac : Records a c) (hd : e = l) (hq : p = m) (hr : s = t) :
    Carries b c (resize hd) (resize hq) := by
  subst l m t
  let u := (finBasisOfFinrankEq ℝ _ a.plane.rank).map a.iso.symm
  obtain ⟨v,hv,ev⟩ := ab u
  obtain ⟨w,hw,ew⟩ := ac u
  exact fromBasis v w (LinearMap.id) (LinearMap.id) rfl (hw.trans hv.symm)
    (fun i => atN_ext fun j => (ew i j).1.trans (ev i j).1.symm)
    (fun i => atN_ext fun j => (ew i j).2.trans (ev i j).2.symm)

theorem resized {v : V d} {w : V e} (hd : d = e) (h : atN v = atN w) :
    resize hd v = w := by subst e; exact atN_ext (congrFun h)

theorem match_direct (ab : Extends A B) (ac : Extends A C) (hr : B.r = C.r)
    (hq : B.q = C.q) : Direct B C := by
  obtain ⟨u,⟨hu,hi,hl⟩,he⟩ := ab
  obtain ⟨v,⟨hv,hj,hk⟩,hf⟩ := ac
  have hd : B.d = C.d := by rw [B.size,C.size,hr]
  refine direct_deform realize { stationary B with
    u := u.symm.trans v
    param := ⟨hv.comp hi,hu.comp hj,?_⟩
    hd := hd
    hq := hq
    hr := hr
    finish := ?_ }
  · intro x
    exact (hk _).trans ((hl _).symm.trans (congrArg B.label (u.apply_symm_apply x)))
  · intro x
    obtain ⟨x,rfl⟩ := u.surjective x
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact ⟨resized hd ((he x).1.trans (hf x).1.symm),
      same_records (he x).2 (hf x).2 hd hq hr⟩

theorem add_common (h : Stabilizes A B) : Common A B := by
  obtain ⟨e,r,q⟩ := sum_extends h
  exact Eventually.of_forall fun _ _ _ p t =>
    match_direct (upgrade_extends p) (e.trans (upgrade_extends t) r q)
      (p.1.trans t.1.symm) (p.2.1.trans t.2.1.symm)
end Stages

namespace Stages
open IsotopyLift (grass std topL join joined joined_left joined_right joined_cont
  block sgn sgn_mul dn det_joined matrix_map)

def CanAdd (g : StructureGroup) (k : ℕ) := g = .U → Even k

/-- Orient the full standard block by its coordinate basis, also for odd
real rank. Only a unitary stage needs pairs. -/
abbrev coords (h : CanAdd g k) : Datum g k k k :=
  ⟨⊤,grass g ⊤ ((std k).map (topL k).symm) 1 (by simp)
    (fun e => ⟨h e,h e,fun _ _ _ _ => trivial⟩) (fun _ => ⟨rfl,rfl⟩),LinearEquiv.refl _ _⟩

theorem coord_sign (h : CanAdd g k) (e : g = .SO)
    (v : Basis (Fin k) ℝ (coords h).normal) :
    orient (coords h) v = sgn ((std k).toMatrix (v.map (topL k))).det := by
  unfold orient coords grass
  simp only [ite_eq_left e,mul_one]
  congr 2

theorem coords_std (h : CanAdd g k) : Standard (coords h) :=
  ⟨rfl,fun _ => rfl,fun e v => coord_sign h e v⟩

abbrev sumIso (a : Datum g r d q) (k : ℕ) :=
  (join a.normal k).symm.trans
    ((a.iso.prodCongr (LinearEquiv.refl ℝ (V k))).trans (join a.plane.space k))

theorem sumIso_val (a : Datum g r d q) (v : a.normal) (w : V k) :
    (sumIso a k (join a.normal k (v,w))).val = Fin.append (a.iso v).val w := by
  unfold sumIso
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem sum_frame (a : Datum g r d q) (u : Basis (Fin r) ℝ a.normal)
    (v : Basis (Fin k) ℝ (V k)) :
    (joined u v).map (sumIso a k) = joined (u.map a.iso) v := by
  ext j : 1
  rw [Basis.map_apply]
  cases j using Fin.addCases with
  | left i =>
    have he : joined u v (Fin.castAdd k i) = join a.normal k (u i,0) :=
      Subtype.ext (joined_left u v i)
    apply Subtype.ext
    rw [he,sumIso_val,joined_left,Basis.map_apply]
  | right i =>
    have he : joined u v (Fin.natAdd r i) = join a.normal k (0,v i) :=
      Subtype.ext (joined_right u v i)
    apply Subtype.ext
    rw [he,sumIso_val,joined_right,map_zero]; rfl

abbrev grow (a : Datum g r d q) (h : CanAdd g k) : Datum g (r+k) (d+k) (q+k) :=
  let u := (finBasisOfFinrankEq ℝ _ a.plane.rank).map a.iso.symm
  ⟨block a.normal k,grass g (block a.plane.space k)
    ((joined u (std k)).map (sumIso a k)) (orient a u)
    (fun e => (a.plane.oriented e _ (u.map a.iso)).1)
    (fun e =>
      let t := a.plane.unitary e
      ⟨t.1.add (h e),t.2.1.add (h e),
        fun v hv w hw => t.2.2 (first q k v) hv (first q k w)
          (fun i j ei ej => hw (Fin.castAdd k i) (Fin.castAdd k j) ei ej)⟩)
    (fun e => ⟨congrArg (· + k) (a.plane.standard e).1,
      by simp [block,(a.plane.standard e).2]⟩),
    sumIso a k⟩

theorem grow_sign (a : Datum g r d q) (h : CanAdd g k) (b : Basis (Fin r) ℝ a.normal)
    (v : Basis (Fin k) ℝ (coords h).normal) :
    orient (grow a h) (joined b (v.map (topL k))) = orient a b * orient (coords h) v := by
  by_cases e : g = .SO
  · let u := (finBasisOfFinrankEq ℝ _ a.plane.rank).map a.iso.symm
    have he : orient a b = sgn (u.toMatrix b).det * orient a u := by
      unfold orient
      rw [(a.plane.oriented e (u.map a.iso) (b.map a.iso)).2,matrix_map]; rfl
    rw [he,coord_sign h e]
    change (if g = .SO then sgn (((joined u (std k)).map (sumIso a k)).toMatrix
      ((joined b (v.map (topL k))).map (sumIso a k))).det * orient a u else 1) = _
    rw [ite_eq_left e,matrix_map,det_joined,sgn_mul (dn _ _) (dn _ _)]
    ring
  · unfold orient
    rw [Grass.unsigned _ e,Grass.unsigned _ e,Grass.unsigned _ e,mul_one]

theorem grow_order (a : Datum g r d q) (h : CanAdd g k) :
    OrderedSum a (coords h) (grow a h) rfl rfl := by
  refine ⟨rfl,fun v w => ⟨join a.normal k (v,w.val),rfl,sumIso_val a v w.val⟩,?_⟩
  intro u v
  let w := v.map (topL k)
  refine ⟨joined u w,grow_sign a h u v,rfl,?_⟩
  intro i
  simp only [resize,Fin.cast_refl,Function.comp_id,id_eq]
  cases i using Fin.addCases
  · rw [Fin.append_left]; exact joined_left _ _ _
  · rw [Fin.append_right]; exact joined_right _ _ _

theorem grow_family {Y : Type} [TopologicalSpace Y] {F : Y → Datum g r d q}
    (hf : Family F) (h : CanAdd g k) : Family (fun y => grow (F y) h) := by
  intro x
  obtain ⟨U,ho,hx,b,hb,hi,hs⟩ := hf x
  let c := (std k).map (topL k).symm
  let v := c.map (topL k)
  refine ⟨U,ho,hx,fun z => joined (b z) v,joined_cont b hb v,?_,?_⟩
  · intro j
    apply (joined_cont (S := fun z : U => (F z.val).plane.space)
      (fun z => (b z).map (F z.val).iso)
      (fun i => by simp only [Basis.map_apply]; exact hi i) v j).congr
    intro z
    exact congrArg (fun u => (u j).val) (sum_frame (F z.val) (b z) v).symm
  · intro z
    exact (grow_sign _ h (b z) c).trans
      ((congrArg (· * orient (coords h) c) (hs z)).trans (grow_sign _ h (b ⟨x,hx⟩) c).symm)

theorem grow_normal {M : Manifold} {f : M → V d} (hf : Embedded M f) (x : M)
    {a : Datum g r d q} (ha : NormalAt M f x a) (h : CanAdd g k) :
    NormalAt M (fun y => Fin.append (f y) (0 : V k)) x (grow a h) := by
  let L := (pad d k).toContinuousLinearMap
  intro v
  change first d k v ∈ a.normal ↔ ∀ u : Tangent M x,
    v ⬝ᵥ (mfderiv M.model 𝓘(ℝ,V (d+k)) (L ∘ f) x u : V (d+k)) = 0
  rw [ha,mfderiv_comp x L.differentiableAt.mdifferentiableAt (hf.1.mdifferentiable (by simp) x),
    mfderiv_eq_fderiv,L.hasFDerivAt.fderiv]
  apply forall_congr'
  intro u
  suffices ∀ z : V d, first d k v ⬝ᵥ z = v ⬝ᵥ L z from iff_of_eq (congrArg (· = 0)
    (this (mfderiv M.model 𝓘(ℝ,V d) f x u)))
  intro z
  change _ = v ⬝ᵥ Fin.append z (0 : V k)
  simp [dotProduct,Fin.sum_univ_add,first]

abbrev growCycle (A : Cycle g n X) (h : CanAdd g k) : Cycle g n X :=
  { A with
    r := A.r+k
    d := A.d+k
    q := A.q+k
    size := by rw [A.size,Nat.add_assoc]
    fits := Nat.add_le_add_right A.fits k
    unitaryStage := fun e => ⟨(A.unitaryStage e).1.add (h e),(A.unitaryStage e).2.add (h e)⟩
    framedStage := fun e => congrArg (·+k) (A.framedStage e)
    emb := fun x => Fin.append (A.emb x) (0 : V k)
    embedded := by let _ := A.closed.1; exact blockEmbedded A.embedded k
    data := fun x => grow (A.data x) h
    normal := fun x => grow_normal A.embedded x (A.normal x) h
    regular := grow_family A.regular h }

theorem grows (A : Cycle g n X) (h : CanAdd g k) : Stabilizes A (growCycle A h) :=
  ⟨Equiv.refl _,⟨contMDiff_id,contMDiff_id,fun _ => rfl⟩,k,_,coords_std h,rfl,rfl,
    fun _ => ⟨rfl,grow_order _ h⟩⟩
end Stages

namespace Stages
open IsotopyLift (std topL join joined joined_left joined_right block)

def lastPart (d k : ℕ) : V (d+k) →ₗ[ℝ] V k where
  toFun v i := v (Fin.natAdd d i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem fst_app (v : V d) (w : V k) :
    first d k (Fin.append v w) = v := by ext; simp [first]
@[simp] theorem lst_app (v : V d) (w : V k) :
    lastPart d k (Fin.append v w) = w := by ext; simp [lastPart]
theorem app_parts (v : V (d+k)) :
    Fin.append (first d k v) (lastPart d k v) = v := by
  ext i; cases i using Fin.addCases <;> simp [first,lastPart]

def extendL (L : V d →ₗ[ℝ] V e) (k : ℕ) : V (d+k) →ₗ[ℝ] V (e+k) where
  toFun v := Fin.append (L (first d k v)) (lastPart d k v)
  map_add' v w := by ext i; cases i using Fin.addCases <;> simp
  map_smul' t v := by ext i; cases i using Fin.addCases <;> simp
@[simp] theorem extend_apply (L : V d →ₗ[ℝ] V e) (v : V d) (w : V k) :
    extendL L k (Fin.append v w) = Fin.append (L v) w := by simp [extendL]

def resizeL (h : d = e) : V d →ₗ[ℝ] V e where
  toFun := resize h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem extResize (hd : d = e) :
    extendL (resizeL hd) k = resizeL (congrArg (·+k) hd) := by
  subst e
  exact LinearMap.ext fun v => app_parts v

theorem grow_carries {a : Datum g r d q} {b : Datum g s e p}
    (i : V d →ₗ[ℝ] V e) (j : V q →ₗ[ℝ] V p) (h : Carries a b i j) (hk : CanAdd g k) :
    Carries (grow a hk) (grow b hk) (extendL i k) (extendL j k) := by
  have hr := h.1
  subst s
  let u := (finBasisOfFinrankEq ℝ _ a.plane.rank).map a.iso.symm
  obtain ⟨v,hv,he⟩ := carries_basis h u
  let c := (std k).map (topL k).symm
  let w := c.map (topL k)
  refine fromBasis (joined u w) (joined v w) _ _ rfl ?_ ?_ ?_
  · exact (grow_sign b hk v c).trans (by rw [hv]; exact (grow_sign a hk u c).symm)
  · intro l
    change (joined v w l).val = extendL i k (joined u w l).val
    cases l using Fin.addCases with
    | left l =>
      rw [joined_left,joined_left,extend_apply]
      exact congrArg (fun z => Fin.append z (0 : V k)) (he l).1
    | right l => rw [joined_right,joined_right,extend_apply,map_zero]
  · intro l
    change (((joined v w).map (sumIso b k)) l).val =
      extendL j k (((joined u w).map (sumIso a k)) l).val
    rw [sum_frame,sum_frame]
    cases l using Fin.addCases with
    | left l =>
      rw [joined_left,joined_left,extend_apply]
      exact congrArg (fun z => Fin.append z (0 : V k)) (he l).2
    | right l => rw [joined_right,joined_right,extend_apply,map_zero]

/-- Multiplication by i in the adjacent-pair model. -/
def J (v : V q) : V q := fun i =>
  if Even i.val then -atN v (i.val+1) else atN v (i.val-1)

theorem Jpair (v : V q) (i j : Fin q) (hi : Even i.val) (hj : j.val = i.val+1) :
    J v i = -v j ∧ J v j = v i := by
  have hn : ¬Even j.val := by simp only [Nat.even_iff] at *; omega
  have e : j.val-1 = i.val := by omega
  simp only [J,ite_eq_left hi,ite_eq_right hn,← hj,e]
  simp [atN]

theorem J_unique (hq : Even q) (v w : V q)
    (h : ∀ i j : Fin q, Even i.val → j.val = i.val + 1 →
      w i = -v j ∧ w j = v i) : w = J v := by
  funext i
  by_cases hi : Even i.val
  · let j : Fin q := ⟨i.val+1,by simp only [Nat.even_iff] at *; omega⟩
    exact (h i j hi rfl).1.trans (Jpair v i j hi rfl).1.symm
  · let j : Fin q := ⟨i.val-1,by omega⟩
    have he : Even j.val := by simp only [j,Nat.even_iff] at *; omega
    have hh : i.val = j.val+1 := by simp only [j,Nat.even_iff] at *; omega
    exact (h j i he hh).2.trans (Jpair v j i he hh).2.symm

theorem Japp (hq : Even q) (hk : Even k) (v : V q) (w : V k) :
    J (Fin.append v w) = Fin.append (J v) (J w) := by
  symm
  apply J_unique (hq.add hk)
  intro i j hi hj
  cases i using Fin.addCases with
  | left i =>
    have lt : i.val+1 < q := by simp only [Fin.val_castAdd,Nat.even_iff] at *; omega
    let b : Fin q := ⟨i.val+1,lt⟩
    rw [show j = Fin.castAdd k b from Fin.ext hj]
    simp only [Fin.append_left]
    exact Jpair v i b hi rfl
  | right i =>
    have lt : i.val+1 < k := by simp only [Fin.val_natAdd] at *; omega
    let b : Fin k := ⟨i.val+1,lt⟩
    rw [show j = Fin.natAdd q b by ext; simpa [b,add_assoc] using hj]
    simp only [Fin.append_right]
    exact Jpair w i b (by simp only [Fin.val_natAdd,Nat.even_iff] at *; omega) rfl

@[simp] theorem J_zero (q : ℕ) : J (0 : V q) = 0 := by
  ext i; simp [J,atN]

theorem J_comb (v w : V q) (a b : ℝ) :
    J (a • v + b • w) = a • J v + b • J w := by
  ext i; simp [J,atN]; split_ifs <;> simp; ring

theorem J_resize (h : d = e) (v : V d) :
    J (resize h v) = resize h (J v) := by subst e; rfl

theorem map_complex (i : V q →ₗ[ℝ] V p) (hp : Even p) (hi : ∀ v, J (i v) = i (J v))
    (S : Submodule ℝ (V q)) (h : complexPlane S) : complexPlane (S.map i) := by
  refine ⟨hp,?_⟩
  rintro _ ⟨v,hv,rfl⟩ w hw
  exact ⟨J v,h.2 v hv _ (Jpair v), (hi v).symm.trans (J_unique hp _ _ hw).symm⟩

theorem pad_inj (q k : ℕ) : Function.Injective (pad q k) :=
  Function.LeftInverse.injective (g := first q k) (fun v => fst_app v _)

def Room (g : StructureGroup) (k : ℕ) :=
  CanAdd g k ∧ (g = .framed → k = 0)

def widening (q : ℕ) (h : Room g k) : Inclusion g q (q+k) where
  L := pad q k
  inj := pad_inj _ _
  unitary e S hS := map_complex _ (hS.1.add (h.1 e))
    (fun v => by change J (Fin.append v (0 : V k)) = _; rw [Japp hS.1 (h.1 e),J_zero]; rfl) S hS
  framed e := by rw [h.2 e,Nat.add_zero]

abbrev widen (A : Cycle g n X) (h : Room g k) : Cycle g n X :=
  { A with
    q := A.q+k
    fits := A.fits.trans (Nat.le_add_right _ _)
    unitaryStage := fun e => ⟨(A.unitaryStage e).1,(A.unitaryStage e).2.add (h.1 e)⟩
    framedStage := fun e => by rw [h.2 e,Nat.add_zero,A.framedStage e]
    data := fun x => (widening A.q h).change (A.data x)
    normal := A.normal
    regular := Inclusion.family (fun _ => widening A.q h) A.regular
      (fun _ _ hv => append_cont hv continuous_const) }

theorem widens (A : Cycle g n X) (h : Room g k) : Enlarges A (widen A h) :=
  ⟨Equiv.refl _,⟨contMDiff_id,contMDiff_id,fun _ => rfl⟩,rfl,k,rfl,rfl,
    fun x => ⟨rfl, (widening _ h).carries (A.data x)⟩⟩

def bound (g : StructureGroup) (m : ℕ) := if g = .framed then 2*m else 4*m

theorem large (A : Cycle g n X) (hm : A.q ≤ m) :
    ∃ k l, CanAdd g k ∧ Room g l ∧ A.r+k = 2*m ∧ A.q+k+l = bound g m := by
  have hr := A.fits
  refine ⟨2*m-A.r,bound g m-(A.q+(2*m-A.r)),?_,⟨?_,?_⟩,by omega,?_⟩
  · intro h
    have := (A.unitaryStage h).1
    simp only [Nat.even_iff] at *; omega
  · intro h
    have ha := (A.unitaryStage h).1
    have hb := (A.unitaryStage h).2
    simp [bound,h,Nat.even_iff] at ha hb ⊢
    omega
  · intro h
    rw [bound,ite_eq_left h,A.framedStage h]; omega
  · unfold bound
    split
    · rename_i h; rw [A.framedStage h]; omega
    · omega

theorem cofinal : Cofinal g n X := by
  intro A
  filter_upwards [eventually_ge_atTop A.q] with m hm
  obtain ⟨k,l,h,j,hr,hq⟩ := large A hm
  exact ⟨widen (growCycle A h) j,hr,hq,_,grows A h,widens _ j⟩

end Stages

namespace Stages
def shift (d k : ℕ) (v : V (d+1+k)) : V (d+k+1) :=
  Fin.snoc (Fin.append (Fin.init (first (d+1) k v)) (lastPart (d+1) k v))
    (first (d+1) k v (Fin.last d))

def restore (d k : ℕ) (v : V (d+k+1)) : V (d+1+k) :=
  Fin.append (Fin.snoc (first d k (Fin.init v)) (v (Fin.last (d+k))) : V (d+1))
    (lastPart d k (Fin.init v))

theorem shift_app (v : V (d+1)) (w : V k) :
    shift d k (Fin.append v w) = Fin.snoc (Fin.append (Fin.init v) w) (v (Fin.last d)) := by
  simp only [shift,fst_app,lst_app]

def shuffle (d k : ℕ) : V (d+1+k) ≃ₗ[ℝ] V (d+k+1) where
  toFun := shift d k
  invFun := restore d k
  left_inv v := by
    unfold shift restore
    simp only [Fin.init_snoc,Fin.snoc_last,fst_app,lst_app,Fin.snoc_init_self,app_parts]
  right_inv v := by
    unfold restore
    rw [shift_app]
    simp only [Fin.init_snoc,Fin.snoc_last,app_parts,Fin.snoc_init_self]
  map_add' v w := by
    ext i
    cases i using Fin.lastCases with
    | last => simp [shift]
    | cast i =>
      simp only [shift,Pi.add_apply,Fin.snoc_castSucc]
      cases i using Fin.addCases <;> simp [Fin.init]
  map_smul' c v := by
    ext i
    cases i using Fin.lastCases with
    | last => simp [shift]
    | cast i =>
      simp only [shift,RingHom.id_apply,Pi.smul_apply,Fin.snoc_castSucc]
      cases i using Fin.addCases <;> simp [Fin.init]

theorem shuffle_dot (v w : V (d+1+k)) :
    shuffle d k v ⬝ᵥ shuffle d k w = v ⬝ᵥ w := by
  change shift d k v ⬝ᵥ shift d k w = _
  rw [← app_parts v,← app_parts w,shift_app,shift_app]
  generalize first (d+1) k v = x
  generalize first (d+1) k w = y
  generalize lastPart (d+1) k v = x'
  generalize lastPart (d+1) k w = y'
  unfold dotProduct
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_add,Fin.sum_univ_add]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.append_left,Fin.append_right]
  rw [Fin.sum_univ_castSucc (fun i => x i * y i)]
  simp [Fin.init,add_right_comm]

theorem shuffle_emb {M : Manifold} [CompactSpace M] {f : M → V (d+1+k)}
    (hf : Embedded M f) :
    Embedded M (shuffle d k ∘ f) ∧ ∀ x (c : Datum g r (d+1+k) q),
      NormalAt M f x c → NormalAt M (shuffle d k ∘ f) x
        (push c ((shuffle d k).submoduleMap c.normal)) := by
  let K := (shuffle d k).toContinuousLinearEquiv.toContinuousLinearMap
  have hs := K.contMDiff.comp hf.1
  have hv (x : M) (u : Tangent M x) :
      mfderiv M.model 𝓘(ℝ,V (d+k+1)) (K ∘ f) x u = shuffle d k (mfderiv M.model 𝓘(ℝ,V (d+1+k)) f x u) := by
    rw [mfderiv_comp x K.differentiableAt.mdifferentiableAt (hf.1.mdifferentiable (by simp) x),
        mfderiv_eq_fderiv,K.hasFDerivAt.fderiv]; rfl
  refine ⟨Collars.regular_of_recovery hs hf (shuffle d k).symm.toContinuousLinearEquiv.toContinuousLinearMap (fun _ => (shuffle d k).symm_apply_apply _),?_⟩
  intro x c hc v
  obtain ⟨v,rfl⟩ := (shuffle d k).surjective v
  have hm : shuffle d k v ∈ c.normal.map (shuffle d k).toLinearMap ↔ v ∈ c.normal :=
    ⟨fun ⟨u,hu,e⟩ => (shuffle d k).injective e ▸ hu,fun hu => ⟨v,hu,rfl⟩⟩
  refine hm.trans ((hc v).trans ?_)
  refine forall_congr' fun u => iff_of_eq ?_
  exact ((congrArg (fun z : V (d+k+1) => (shuffle d k v ⬝ᵥ z) = 0) (hv x u)).trans
    (congrArg (· = 0) (shuffle_dot v _))).symm

abbrev traceDatum (a : Datum g r (d+1) q) (h : CanAdd g k) :=
  push (grow a h) ((shuffle d k).submoduleMap (grow a h).normal)

theorem shuffle_eq (x : V d) (z : ℝ) (k : ℕ) :
    shuffle d k (Fin.append (Fin.snoc x z : V (d+1)) (0 : V k)) =
      Fin.snoc (Fin.append x (0 : V k)) z := by
  change shift _ _ _ = _
  rw [shift_app,Fin.init_snoc,Fin.snoc_last]

abbrev growTrace (T : Trace g n X) (h : CanAdd g k) : Trace g n X :=
  { T with
    r := T.r+k
    d := T.d+k
    q := T.q+k
    size := by rw [T.size,Nat.add_assoc]
    fits := Nat.add_le_add_right T.fits _
    unitaryStage := fun e => ⟨(T.unitaryStage e).1.add (h e),(T.unitaryStage e).2.add (h e)⟩
    framedStage := fun e => congrArg (·+k) (T.framedStage e)
    space := fun w => Fin.append (T.space w) (0 : V k)
    embedded := by
      let _ := T.compact
      simpa only [Function.comp_def,shuffle_eq] using
        (shuffle_emb (g := g) (r := T.r+k) (q := T.q+k) (blockEmbedded T.embedded k)).1
    data := fun w => traceDatum (T.data w) h
    normal := by
      let _ := T.compact
      intro w
      simpa only [Function.comp_def,shuffle_eq] using
        (shuffle_emb (blockEmbedded T.embedded k)).2 w _ (grow_normal T.embedded w (T.normal w) h)
    regular := push_family (grow_family T.regular h)
      (fun w => (shuffle T.d k).submoduleMap (grow (T.data w) h).normal)
      (fun _ _ hv => (shuffle T.d k).toContinuousLinearEquiv.continuous.comp hv) }

theorem grow_collar_data {a : Datum g r d q} {b : Datum g s (e+1) p}
    {hd : d = e} {hq : q = p}
    (hc : Carries a b (fun v => Fin.snoc (resize hd v) 0) (resize hq)) (h : CanAdd g k) :
    Carries (grow a h) (traceDatum b h)
      (fun v => Fin.snoc (resize (congrArg (·+k) hd) v) 0)
      (resize (congrArg (·+k) hq)) := by
  subst e p
  have hh := grow_carries (TraceGlue.liftVec d) (resizeL (rfl : q=q)) hc h
  rw [extResize] at hh
  apply push_carries hh
  intro v w hw
  rw [LinearEquiv.submoduleMap_apply,hw]
  change shift d k (Fin.append (Fin.snoc (first d k v) 0 : V (d+1)) (lastPart d k v)) = _
  rw [shift_app,Fin.init_snoc,Fin.snoc_last,app_parts]
  rfl

theorem append_resize (h : d = e) (v : V d) (w : V k) :
    Fin.append (resize h v) w = resize (congrArg (·+k) h) (Fin.append v w) := by subst e; rfl

theorem grow_collar {T : Trace g n X} {z : ℝ} (hc : Collar T A z) (h : CanAdd g k) :
    Collar (growTrace T h) (growCycle A h) z := by
  obtain ⟨ε,hε,hu,hd,hq,hr,he⟩ := hc
  refine ⟨ε,hε,hu,congrArg (·+k) hd,congrArg (·+k) hq,congrArg (·+k) hr,?_⟩
  intro t ht hz
  have eq (w : T.W) (x : A.M) (e : T.space w = resize hd (A.emb x)) :
      (growTrace T h).space w = resize (congrArg (·+k) hd) ((growCycle A h).emb x) :=
    (congrArg (fun v => Fin.append v (0 : V k)) e).trans (append_resize _ _ _)
  obtain ⟨hl,hb⟩ := he _ ht hz
  constructor
  · intro w hw
    obtain ⟨x,hx⟩ := hl w hw
    exact ⟨x,eq w x hx⟩
  · intro x
    obtain ⟨w,hw,hs,hl,hc⟩ := hb x
    exact ⟨w,hw,eq w x hs,hl,grow_collar_data hc h⟩

theorem direct_grow (h : Direct A B) (hk : CanAdd g k) :
    Direct (growCycle A hk) (growCycle B hk) := by
  obtain ⟨T,h1,h2⟩ := h
  exact ⟨growTrace T hk,grow_collar h1 hk,grow_collar h2 hk⟩
end Stages

namespace Stages
theorem change_carries {a : Datum g r d q} {b : Datum g s e p}
    {i : V d → V e} {j : V q → V p} (hab : Carries a b i j)
    (L : Inclusion g q k) (K : Inclusion g p l)
    (f : V k → V l) (he : ∀ v, K.L (j v) = f (L.L v)) :
    Carries (L.change a) (K.change b) i f := by
  refine ⟨hab.1,?_,?_⟩
  · intro v
    obtain ⟨w,hw,ew⟩ := hab.2.1 v
    exact ⟨w,hw,(congrArg K.L ew).trans (he _)⟩
  · intro u
    obtain ⟨v,hv,hr,ev⟩ := hab.2.2 u
    exact ⟨v,(K.orient_eq b v).trans (hv.trans (L.orient_eq a u).symm),hr,ev⟩

abbrev widerTrace (T : Trace g n X) (h : Room g k) : Trace g n X :=
  { T with
    q := T.q+k
    fits := T.fits.trans (Nat.le_add_right _ _)
    unitaryStage := fun e => ⟨(T.unitaryStage e).1,(T.unitaryStage e).2.add (h.1 e)⟩
    framedStage := fun e => by rw [h.2 e,Nat.add_zero,T.framedStage e]
    data := fun x => (widening T.q h).change (T.data x)
    normal := T.normal
    regular := Inclusion.family (fun _ => widening T.q h) T.regular
      (fun _ _ hv => append_cont hv continuous_const) }

theorem wider_collar {T : Trace g n X} {z : ℝ} (hc : Collar T A z) (h : Room g k) :
    Collar (widerTrace T h) (widen A h) z := by
  obtain ⟨ε,hε,hu,hd,hq,hr,he⟩ := hc
  refine ⟨ε,hε,hu,hd,congrArg (·+k) hq,hr,fun t ht hz => ⟨(he t ht hz).1,?_⟩⟩
  intro x
  obtain ⟨w,hw,hs,hl,hc⟩ := (he t ht hz).2 x
  exact ⟨w,hw,hs,hl,change_carries hc (widening _ h) (widening _ h)
    (resize (congrArg (·+k) hq)) (fun v => append_resize hq v (0 : V k))⟩

theorem direct_widen (h : Direct A B) (hk : Room g k) : Direct (widen A hk) (widen B hk) := by
  obtain ⟨T,h1,h2⟩ := h
  exact ⟨widerTrace T hk,wider_collar h1 hk,wider_collar h2 hk⟩

theorem direct_size (h : Direct A B) : A.r = B.r ∧ A.q = B.q := by
  obtain ⟨T,⟨_,_,_,_,a,h,_⟩,⟨_,_,_,_,b,l,_⟩⟩ := h
  exact ⟨h.trans l.symm,a.trans b.symm⟩

theorem Extends.wider (h : Extends A B) (hk : Room g k) : Extends A (widen B hk) := by
  obtain ⟨u,hu,he⟩ := h
  refine ⟨u,hu,fun x => ⟨(he x).1,?_⟩⟩
  intro b
  obtain ⟨v,hv,ev⟩ := (he x).2 b
  refine ⟨v,((widening _ hk).orient_eq _ _).trans hv,fun i j => ⟨(ev i j).1,?_⟩⟩
  exact (pad_at (k := k) _ _).trans (ev i j).2

theorem transfer {P Q : Cycle g n X} (a : Upgrade A P m) (b : Upgrade B Q m)
    (e : Extends A C) (f : Extends B D) (h : Direct C D) (hr : C.r = 2*m)
    (hq : C.q ≤ bound g m) : Direct P Q := by
  let l := bound g m - C.q
  have he : C.q+l = bound g m := Nat.add_sub_of_le hq
  have hl : Room g l := by
    constructor
    · intro hg
      have hc := (C.unitaryStage hg).2
      have hb : Even (bound g m) := by unfold bound; split <;> simp [Nat.even_iff]
      simp only [Nat.even_iff] at *
      omega
    · intro hg
      rw [C.framedStage hg,hr,bound,ite_eq_left hg] at he
      omega
  obtain ⟨r,q⟩ := direct_size h
  refine Direct.trans glue (match_direct (upgrade_extends a) (e.wider hl)
    (a.1.trans hr.symm) (a.2.1.trans he.symm)) ?_
  exact Direct.trans glue (direct_widen h hl)
    (match_direct (f.wider hl) (upgrade_extends b) (r.symm.trans (hr.trans b.1.symm))
      ((congrArg (·+l) q.symm).trans (he.trans b.2.1.symm)))

theorem trace_common (h : Direct A B) : Common A B := by
  filter_upwards [eventually_ge_atTop A.q] with m hm
  obtain ⟨k,l,hk,hl,hr,hq⟩ := large A hm
  intro P Q a b
  exact transfer a b (sum_extends (grows A hk)).1 (sum_extends (grows B hk)).1
    (direct_grow h hk) hr (show A.q+k ≤ bound g m by omega)

end Stages

namespace Stages

def ins (h : q+m = p) := (resizeL h).comp (pad q m)

theorem ins_at (h : q+m = p) (v : V q) (i : ℕ) : atN (ins h v) i = atN v i := by
  subst p
  exact pad_at v i

theorem ins_inj (h : q+m = p) : Function.Injective (ins h) := by
  intro v w e
  apply atN_ext
  intro j
  rw [← ins_at h v,← ins_at h w,e]

theorem extend_inj (L : V d →ₗ[ℝ] V e) (h : Function.Injective L) (k : ℕ) :
    Function.Injective (extendL L k) := by
  intro v w he
  have hf := congrArg (first e k) he
  have hg := congrArg (lastPart e k) he
  simp only [extendL,LinearMap.coe_mk,AddHom.coe_mk,fst_app,lst_app] at hf hg
  rw [← app_parts v,← app_parts w,h hf,hg]

theorem app_at (v : V q) (w : V k) (i : ℕ) :
    atN (Fin.append v w) i =
      if i < q then atN v i else atN w (i-q) := by
  by_cases hi : i < q
  · rw [ite_eq_left hi,atN,dite_eq_left (by omega),atN,dite_eq_left hi]
    exact Fin.append_left v w ⟨i,hi⟩
  rw [ite_eq_right hi]
  by_cases h : i < q+k
  · let u : Fin k := ⟨i-q,by omega⟩
    rw [atN,dite_eq_left h,show (⟨i,h⟩ : Fin (q+k)) = Fin.natAdd q u by ext; simp [u]; omega,
        Fin.append_right,atN,dite_eq_left (by omega)]
  · rw [atN,dite_eq_right h,atN,dite_eq_right (by omega)]

theorem extend_at (h : q+m = p) (v : V (q+k)) (i : ℕ) :
    atN (extendL (ins h) k v) i =
      if i < q then atN v i else if i < p then 0 else atN v (i-m) := by
  rw [← app_parts v,extend_apply,app_at,ins_at]
  by_cases hi : i < q
  · rw [ite_eq_left (by omega : i < p),ite_eq_left hi,app_at,ite_eq_left hi]
  rw [ite_eq_right hi]
  by_cases hp : i < p
  · rw [ite_eq_left hp,ite_eq_left hp,atN,dite_eq_right hi]
  rw [ite_eq_right hp,ite_eq_right hp,app_at,ite_eq_right (by omega : ¬ i-m < q),
    show i-m-q = i-p by omega]

theorem insJ (h : q+m = p) (hq : Even q) (hm : Even m) (v : V q) :
    J (ins h v) = ins h (J v) := by
  change J (resize h (Fin.append v (0 : V m))) = _
  rw [J_resize,Japp hq hm,J_zero]
  rfl

theorem extendJ (h : q+m = p) (hq : Even q) (hm : Even m) (hk : Even k)
    (v : V (q+k)) : J (extendL (ins h) k v) = extendL (ins h) k (J v) := by
  rw [← app_parts v,extend_apply,Japp hq hk,Japp (h ▸ hq.add hm) hk,extend_apply,insJ h hq hm]

theorem swapSize (h : q+m = p) (k : ℕ) : q+k+m = p+k := by omega

/-- The zero padding slides past the added standard block. On the
overlap, the interpolation is triangular in increasing coordinate order. -/
def mix (h : q+m = p) (k : ℕ) (t : ℝ) : V (q+k) →ₗ[ℝ] V (p+k) :=
  (1-t) • ins (swapSize h k) + t • extendL (ins h) k

theorem mix_inj (h : q+m = p) (k : ℕ) (t : ℝ) : Function.Injective (mix h k t) := by
  by_cases ht : t = 1
  · rw [ht,mix,sub_self,zero_smul,zero_add,one_smul]
    exact extend_inj _ (ins_inj h) _
  have nz := sub_ne_zero.mpr (Ne.symm ht)
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have eq (i : ℕ) : atN v i = 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < p+k
      · have e : (1-t) * atN v i + t * atN (extendL (ins h) k v) i = 0 := by
          rw [← ins_at (swapSize h k) v i,atN,atN,dite_eq_left hi,dite_eq_left hi]
          exact congrFun hv ⟨i,hi⟩
        rw [extend_at h] at e
        split_ifs at e
        · linarith
        · rw [mul_zero,add_zero] at e
          exact (mul_eq_zero.mp e).resolve_left nz
        · by_cases em : m = 0
          · rw [em,Nat.sub_zero] at e; linarith
          · rw [ih (i-m) (by omega),mul_zero,add_zero] at e
            exact (mul_eq_zero.mp e).resolve_left nz
      · exact dite_eq_right (by omega)
  funext j
  simpa [atN] using eq j.val

def blend (h : q+m = p) (hq : CanAdd g q) (hm : Room g m) (hk : CanAdd g k)
    (t : ℝ) : Inclusion g (q+k) (p+k) where
  L := mix h k t
  inj := mix_inj h k t
  unitary e := by
    apply map_complex _ ((show Even p from h ▸ (hq e).add (hm.1 e)).add (hk e))
    intro v
    change J ((1-t) • ins (swapSize h k) v + t • extendL (ins h) k v) = _
    rw [J_comb,insJ _ ((hq e).add (hk e)) (hm.1 e),extendJ h (hq e) (hm.1 e) (hk e)]
    rfl
  framed e := by rw [← h,hm.2 e,Nat.add_zero]

theorem mix_cont {Y : Type} [TopologicalSpace Y] (h : q+m = p) {v : Y → V (q+k)}
    {t : Y → ℝ} (ht : Continuous t) (hv : Continuous v) :
    Continuous (fun y => mix h k (t y) (v y)) :=
  ((continuous_const.sub ht).smul ((ins (swapSize h k)).toContinuousLinearMap.continuous.comp hv)).add
    (ht.smul ((extendL (ins h) k).toContinuousLinearMap.continuous.comp hv))

@[simp] theorem blend_zero (h : q+m = p) (hq : CanAdd g q) (hm : Room g m) (hk : CanAdd g k) :
    (blend h hq hm hk 0).L = ins (swapSize h k) := by
  change mix h k 0 = _
  simp [mix]

@[simp] theorem blend_one (h : q+m = p) (hq : CanAdd g q) (hm : Room g m) (hk : CanAdd g k) :
    (blend h hq hm hk 1).L = extendL (ins h) k := by
  change mix h k 1 = _
  simp [mix]
end Stages

namespace Stages
theorem change_left {a : Datum g r d q} {b : Datum g s e p} {i : V d → V e}
    (L : Inclusion g q p) (h : Carries a b i L.L) :
    Carries (L.change a) b i id := by
  refine ⟨h.1,h.2.1,?_⟩
  intro u
  obtain ⟨v,hv,hr,ev⟩ := h.2.2 u
  exact ⟨v,hv.trans (L.orient_eq a u).symm,hr,ev⟩

def cycleBlend (A : Cycle g n X) (h : A.q+m = p) (hm : Room g m)
    (hk : CanAdd g k) (t : ℝ) : Inclusion g (A.q+k) (p+k) :=
  blend h (fun e => (A.unitaryStage e).2) hm hk t

abbrev readyCycle (A : Cycle g n X) (h : A.q+m = p) (hm : Room g m)
    (hk : CanAdd g k) : Cycle g n X :=
  { growCycle A hk with
    q := p+k
    fits := by change A.r+k ≤ p+k; have := A.fits; omega
    unitaryStage := fun e =>
      ⟨(A.unitaryStage e).1.add (hk e),by rw [← h]; exact ((A.unitaryStage e).2.add (hm.1 e)).add (hk e)⟩
    framedStage := fun e => by
      change p+k = A.r+k
      rw [← h,hm.2 e,Nat.add_zero,A.framedStage e]
    data := fun x => (cycleBlend A h hm hk 0).change (grow (A.data x) hk)
    normal := (growCycle A hk).normal
    regular := Inclusion.family (fun _ => cycleBlend A h hm hk 0) (grow_family A.regular hk)
      (fun _ _ hv => (cycleBlend A h hm hk 0).L.toContinuousLinearMap.continuous.comp hv) }

theorem ready_enlarges (A : Cycle g n X) (h : A.q+m = p) (hm : Room g m)
    (hk : CanAdd g k) :
    Enlarges (growCycle A hk) (readyCycle A h hm hk) := by
  refine ⟨Equiv.refl _,⟨contMDiff_id,contMDiff_id,fun _ => rfl⟩,rfl,m,swapSize h k,rfl,
    fun x => ⟨rfl,?_⟩⟩
  have he := (cycleBlend A h hm hk 0).carries (grow (A.data x) hk)
  have e : (cycleBlend A h hm hk 0).L = ins (swapSize h k) := blend_zero _ _ _ _
  rw [e] at he
  exact he

theorem interchange {u : A.M ≃ B.M} (hu : Param A B u) {hd : A.d = B.d}
    {h : A.q+m = B.q} (hm : Room g m) (hk : CanAdd g k) (hr : A.r = B.r)
    (e : ∀ x, B.emb (u x) = resize hd (A.emb x) ∧
      Carries (A.data x) (B.data (u x)) (resize hd) (fun v => resize h (Fin.append v (0 : V m)))) :
    Direct (readyCycle A h hm hk) (growCycle B hk) := by
  apply direct_deform realize
  refine {
    u := u
    param := hu
    hd := congrArg (·+k) hd
    hq := rfl
    hr := congrArg (·+k) hr
    path := fun z => (growCycle A hk).emb z.2
    smooth := ((growCycle A hk).embedded.1.comp contMDiff_snd).contMDiffOn
    slices := fun _ => (growCycle A hk).embedded
    data := fun z => (cycleBlend A h hm hk z.1.val).change (grow (A.data z.2) hk)
    regular := ?_
    normal := fun _ => (growCycle A hk).normal
    start := fun _ => ⟨rfl,rfl⟩
    finish := ?_ }
  · exact Inclusion.family (fun z : Time × A.M => cycleBlend A h hm hk z.1.val)
      (family_comp (grow_family A.regular hk) continuous_snd)
      (fun _ _ hv => mix_cont h (continuous_subtype_val.comp continuous_subtype_val.fst) hv)
  · intro x
    constructor
    · exact ((congrArg (fun v => Fin.append v (0 : V k)) (e x).1).trans
        (append_resize _ _ _)).symm
    · apply change_left (cycleBlend A h hm hk 1)
      have hh := grow_carries (resizeL hd) (ins h) (e x).2 hk
      have h1 : (cycleBlend A h hm hk 1).L = extendL (ins h) k := blend_one _ _ _ _
      rw [extResize] at hh
      rw [h1]
      exact hh

theorem enlarge_common (h : Enlarges A B) : Common A B := by
  obtain ⟨u,hu,hd,t,hq,hr,e⟩ := h
  have ht : Room g t := by
    constructor
    · intro hg
      have ha := (A.unitaryStage hg).2
      have hb := (B.unitaryStage hg).2
      simp only [Nat.even_iff] at ha hb; rw [Nat.even_iff]; omega
    · intro hg
      rw [A.framedStage hg,B.framedStage hg] at hq
      omega
  filter_upwards [eventually_ge_atTop B.q] with m hm
  obtain ⟨k,l,hk,hl,hs,hb⟩ := large B hm
  intro P Q a b
  have he := interchange hu ht hk hr (h := hq) (hd := hd) e
  obtain ⟨ea,h1,h2⟩ := sum_extends (grows A hk)
  exact transfer a b (ea.trans (enlarge_extends (ready_enlarges A hq ht hk)) h1 h2)
    (sum_extends (grows B hk)).1 he ((congrArg (·+k) hr).trans hs)
    (show B.q+k ≤ bound g m by omega)

theorem stages : StageLemmas g n X :=
  ⟨cofinal,trace_common,add_common,enlarge_common⟩
end Stages

theorem equivalence : NormalTransportSpec.equivalence := by
  intro g n X _
  exact equivalence_of_stages glue realize Stages.stages

end IndexGeometry.TOP05.NormalTransport
