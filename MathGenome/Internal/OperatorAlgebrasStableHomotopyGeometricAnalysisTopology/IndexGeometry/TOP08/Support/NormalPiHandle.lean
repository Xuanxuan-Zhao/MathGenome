import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result4_6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativeCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.NormalPiHandle

noncomputable section
open scoped Manifold ContDiff InnerProductSpace Topology
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.Support.NormalPiHandle
open NormalSpec NormalMapSpec PDSpec Surgery Surgery.Normal NormalPiSpec NormalPiHandleSpec
open CoreSpec (E Tube ClassData Triv target rim attach)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
variable {p r n k : ℕ}

/-- At time zero use the inner half disk. Time one gives the full disk. -/
def shrink (t : Time) (x : CoreSpec.Disk (p+1)) : D p :=
  ⟨((1+t.val)/2) • x.val, by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [t.property.1] : 0 ≤ (1+t.val)/2)]
    nlinarith [t.property.2, norm_nonneg x.val, (disk x).property,
      show ‖x.val‖ ≤ 1 from (disk x).property]⟩

abbrev Inner (p r : ℕ) := CoreSpec.Disk (p+1) × CoreSpec.Disk (r+1)
abbrev Outer (p r : ℕ) := Time × CoreSpec.Face (p+1) (r+1)

def inside (x : Inner p r) : Handle p r := (shrink 0 x.1,disk x.2)
def outside (x : Outer p r) : Handle p r := (shrink x.1 (rim x.2.1),disk x.2.2)
def cover : Inner p r ⊕ Outer p r → Handle p r := Sum.elim inside outside

lemma shrink_cont : Continuous (fun x : Time × CoreSpec.Disk (p+1) => shrink x.1 x.2) := by
  unfold shrink
  fun_prop

lemma cover_surj : Function.Surjective (cover (p:=p) (r:=r)) := by
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  let b : CoreSpec.Disk (r+1) := ⟨y,mem_closedBall_zero_iff.mpr hy⟩
  by_cases h : 2 * ‖x‖ ≤ 1
  · let a : CoreSpec.Disk (p+1) := ⟨(2:ℝ) • x,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; exact h)⟩
    refine ⟨.inl (a,b),Prod.ext (Subtype.ext ?_) rfl⟩
    change ((1+(0:ℝ))/2) • (2:ℝ) • x = x
    norm_num [smul_smul]
  · have hp : 0 < ‖x‖ := by linarith
    let a : S p := ⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne'])⟩
    let t : Time := ⟨2*‖x‖-1,by constructor <;> linarith⟩
    refine ⟨.inr (t,a,b),Prod.ext (Subtype.ext ?_) rfl⟩
    change ((1+(2*‖x‖-1))/2) • ‖x‖⁻¹ • x = x
    rw [show (1+(2*‖x‖-1))/2 = ‖x‖ by ring,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]

lemma quotient : Topology.IsQuotientMap (cover (p:=p) (r:=r)) := by
  have h : Continuous (cover (p:=p) (r:=r)) := by
    unfold cover inside outside shrink disk rim
    fun_prop
  exact h.isClosedMap.isQuotientMap h cover_surj


/-- The compact radial cover remains a quotient after taking a product with
any parameter space, in particular the unbounded space of frame coordinates. -/
lemma descend_cont {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]
    (f : Handle p r × W → Z)
    (hi : Continuous (fun z : Inner p r × W => f (inside z.1,z.2)))
    (ho : Continuous (fun z : Outer p r × W => f (outside z.1,z.2))) :
    Continuous f := by
  have h := (quotient (p:=p) (r:=r)).continuous.isProperMap.prodMap (isProperMap_id (X:=W))
  apply (h.isClosedMap.isQuotientMap h.continuous
    (cover_surj.prodMap Function.surjective_id)).continuous_iff.mpr
  apply (Homeomorph.sumProdDistrib.symm.isQuotientMap).continuous_iff.mpr
  exact continuous_sum_dom.mpr ⟨hi,ho⟩

lemma scaled_eq {x y : E (p+1)} {s : ℝ} (hs : 0 < s)
    (h : s • x = s • y) : x = y := smul_right_injective _ hs.ne' h

lemma outer_norm (x : Outer p r) : ‖(outside x).1.val‖ = (1+x.1.val)/2 := by
  change ‖((1+x.1.val)/2) • x.2.1.val‖ = _
  rw [norm_smul,mem_sphere_zero_iff_norm.mp x.2.1.property,mul_one,
    Real.norm_of_nonneg (by linarith [x.1.property.1])]

lemma glue_data {Z : Type} (i : Inner p r → Z) (o : Outer p r → Z)
    (match0 : ∀ x, i (rim x.1,x.2) = o (0,x)) :
    ∃ f : Handle p r → Z, (∀ x, f (inside x) = i x) ∧ ∀ x, f (outside x) = o x := by
  have cross (x : Inner p r) (y : Outer p r) (e : inside x = outside y) : i x = o y := by
    have he := outer_norm y
    rw [← e] at he
    change ‖((1+(0:ℝ))/2) • x.1.val‖ = _ at he
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ (1+0)/2)] at he
    have eq : y.1 = 0 := Subtype.ext (show y.1.val = 0 by
      linarith [y.1.property.1,show ‖x.1.val‖ ≤ 1 from (disk x.1).property])
    rcases y with ⟨t,y⟩
    change t = 0 at eq
    subst t
    have ex : x = (rim y.1,y.2) := Prod.ext
      (Subtype.ext (scaled_eq (s:=(1+0)/2) (by norm_num) (congrArg (fun z => z.1.val) e)))
      (Subtype.ext (congrArg (fun z => z.2.val) e))
    rw [ex,match0]
  have unique (x y : Inner p r ⊕ Outer p r) (e : cover x = cover y) :
      Sum.elim i o x = Sum.elim i o y := by
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg i (Prod.ext
        (Subtype.ext (scaled_eq (s:=(1+0)/2) (by norm_num) (congrArg (fun z => z.1.val) e)))
        (Subtype.ext (congrArg (fun z => z.2.val) e)))
    · exact cross x y e
    · exact (cross y x e.symm).symm
    · change outside x = outside y at e
      have h := outer_norm x
      rw [e,outer_norm] at h
      have ht : x.1 = y.1 := Subtype.ext (by linarith)
      rcases x with ⟨s,x⟩
      rcases y with ⟨t,y⟩
      change s = t at ht
      subst t
      exact congrArg o (Prod.ext rfl (Prod.ext
        (Subtype.ext (scaled_eq (s:=(1+s.val)/2) (by linarith [s.property.1])
          (congrArg (fun z => z.1.val) e)))
        (Subtype.ext (congrArg (fun z => z.2.val) e))))
  choose a ha using (cover_surj (p:=p) (r:=r))
  exact ⟨fun z => Sum.elim i o (a z),fun x => unique _ (.inl x) (ha _),
    fun x => unique _ (.inr x) (ha _)⟩

section TubeConversion
variable {M : Manifold}

def face (x : Foot p r) : CoreSpec.Face (p+1) (r+1) :=
  (x.1,⟨x.2.val,mem_closedBall_zero_iff.mpr x.2.property⟩)

def footMap (a : Tube M (p+1) (r+1)) (x : Foot p r) : M := attach a (face x)

def incl (z : S p × E (r+1)) : E (p+1) × E (r+1) := (z.1.val,z.2)

lemma incl_smooth : ContMDiff (model p r) 𝓘(ℝ,E (p+1) × E (r+1)) ∞ (incl (p:=p) (r:=r)) := by
  let : Fact (Module.finrank ℝ (E (p+1)) = p+1) := ⟨by simp [E]⟩
  exact ((contMDiff_coe_sphere (n:=p)).comp contMDiff_fst).prodMk_space contMDiff_snd

def angular (x : S p) (v : E p) : E (p+1) :=
  mfderiv 𝓘(ℝ,E p) 𝓘(ℝ,E (p+1)) (fun a : S p => a.val) x v

lemma incl_deriv (z : S p × E (r+1)) (v : E p × E (r+1)) :
    mfderiv (model p r) 𝓘(ℝ,E (p+1) × E (r+1)) incl z v = (angular z.1 v.1,v.2) := by
  let : Fact (Module.finrank ℝ (E (p+1)) = p+1) := ⟨by simp [E]⟩
  have ha : MDifferentiableAt 𝓘(ℝ,E p) 𝓘(ℝ,E (p+1)) (fun a : S p => a.val) z.1 :=
    (contMDiff_coe_sphere (n:=p) (m:=∞) z.1).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt 𝓘(ℝ,E (r+1)) 𝓘(ℝ,E (r+1)) id z.2 := mdifferentiableAt_id
  have H := ha.hasMFDerivAt.prodMap (p:=z) hb.hasMFDerivAt
  have he : HasMFDerivAt (model p r) 𝓘(ℝ,E (p+1) × E (r+1)) incl z _ := H
  rw [he.mfderiv,mfderiv_id]
  rfl

lemma perp (x : S p) (v : E p) : inner ℝ x.val (angular x v) = 0 := by
  let : Fact (Module.finrank ℝ (E (p+1)) = p+1) := ⟨by simp [E]⟩
  have ho : angular x v ∈ (Submodule.span ℝ {x.val})ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := p) x]
    exact ⟨v,rfl⟩
  exact ho _ (Submodule.mem_span_singleton_self _)

lemma extends_eq (a : Tube M (p+1) (r+1)) (z : S p × E (r+1)) (hz : z ∈ cut p r) :
    Surgery.extend (M:=M) (footMap a) z = (a.ext ∘ incl) z := by
  unfold Surgery.extend
  rw [dite_eq_left (show ‖z.2‖ ≤ 1 from hz)]
  rfl

variable (hu : UniqueMDiffOn (model p r) (cut p r))
include hu in
lemma foot_deriv (a : Tube M (p+1) (r+1)) (z : S p × E (r+1)) (hz : z ∈ cut p r)
    (v : E p × E (r+1)) :
    differential (M:=M) (footMap a) z v =
    mfderiv 𝓘(ℝ,E (p+1) × E (r+1)) M.model a.ext (incl z) (angular z.1 v.1,v.2) := by
  have h : ContMDiffAt 𝓘(ℝ,E (p+1) × E (r+1)) M.model ∞ a.ext (incl z) :=
    a.regular (face (z.1,⟨z.2,hz⟩))
  have hi := (incl_smooth z).mdifferentiableAt (by simp)
  have ha := h.mdifferentiableAt (by simp)
  unfold differential
  rw [mfderivWithin_congr_of_mem (extends_eq a) hz,
    mfderivWithin_eq_mfderiv (hu z hz) (ha.comp z hi),mfderiv_comp z ha hi]
  exact congrArg (mfderiv 𝓘(ℝ,E (p+1) × E (r+1)) M.model a.ext (incl z)) (incl_deriv z v)

/-- Restrict the ambient tube to the sphere times the closed normal disk. -/
def datum (a : Tube M (p+1) (r+1)) (hd : M.dim = p+(r+1))
    (uniq : UniqueMDiffOn (model p r) (cut p r)) : Datum M p r where
  dim := hd
  a := footMap a
  inside := by rintro _ ⟨x,rfl⟩; exact a.inside (face x)
  embedding := by
    have h : Topology.IsEmbedding (face (p:=p) (r:=r)) := by
      let he : (Foot p r) ≃ₜ CoreSpec.Face (p+1) (r+1) := {
        toFun := face
        invFun := fun x => (x.1,disk x.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by unfold face; fun_prop
        continuous_invFun := by unfold disk; fun_prop }
      exact he.isEmbedding
    exact a.embedded.comp h
  smooth := by
    intro z hz
    have h : ContMDiffAt 𝓘(ℝ,E (p+1) × E (r+1)) M.model ∞ a.ext (incl z) :=
      a.regular (face (z.1,⟨z.2,hz⟩))
    exact (h.comp z (incl_smooth z)).contMDiffWithinAt.congr (extends_eq a) (extends_eq a z hz)
  rank := by
    intro z hz
    let : Fact (Module.finrank ℝ (E (p+1)) = p+1) := ⟨by simp [E]⟩
    let F : E p × E (r+1) →ₗ[ℝ] (Fin M.dim → ℝ) :=
      (differential (M:=M) (footMap a) z).toLinearMap
    have hi : Function.Injective F := by
      apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      change differential (M:=M) (footMap a) z v = 0 at hv
      rw [foot_deriv uniq a z hz] at hv
      obtain ⟨h1,h2⟩ := a.immersion (face (z.1,⟨z.2,hz⟩)) _ _ (perp z.1 v.1) hv
      have hin : Function.Injective (angular z.1) := injective_mvfderiv_subtypeVal_sphere (n:=p) z.1
      exact Prod.ext (hin (h1.trans (map_zero (mfderiv 𝓘(ℝ,E p) 𝓘(ℝ,E (p+1))
        (fun x : S p => x.val) z.1)).symm)) h2
    exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=F) (by simp [Module.finrank_prod,E,hd])).mp hi⟩

end TubeConversion

section Inverse
open Bundle
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
/-- Read off inverse coordinates in one bundle chart at a time. -/
lemma recover_bundle (B : JointTopology.VBundle ℝ Y) (a : Z → Y) (ca : Continuous a)
    (f : ∀ z, V k ≃ₗ[ℝ] B.E (a z)) (u : Z → V k)
    (cf : ∀ w, Continuous (fun z => (⟨a z,f z w⟩ : B.Total)))
    (cu : Continuous (fun z => (⟨a z,f z (u z)⟩ : B.Total))) : Continuous u := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let e := trivializationAt B.F B.E (a x)
  have hx : a x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have aux (s : ∀ z, B.E (a z)) (cs : Continuous (fun z => (⟨a z,s z⟩ : B.Total))) :
      ContinuousAt (fun z => e.linearMapAt ℝ (a z) (s z)) x := by
    have h := (e.continuousAt (show (⟨a x,s x⟩ : B.Total) ∈ e.source by
      rw [e.source_eq]; exact hx)).comp (x:=x) cs.continuousAt
    apply h.snd.congr
    filter_upwards [ca.continuousAt.eventually (e.open_baseSet.eventually_mem hx)] with z hz
    rw [e.coe_linearMapAt_of_mem hz]
    rfl
  apply SurgeryTraceTangents.recover (fun z => (e.linearMapAt ℝ (a z)).comp (f z).toLinearMap) u x
  · rw [e.linearMapAt_def_of_mem hx]
    exact (e.linearEquivAt ℝ _ hx).injective.comp (f x).injective
  · exact fun w => aux _ (cf w)
  · exact aux _ cu

lemma inverse_cont (B : PlaneBundle ℝ Y) (a : Z → Y) (ca : Continuous a)
    (f : ∀ z, V k ≃ₗ[ℝ] B.Fiber (a z)) (u : Z → V k)
    (cf : ∀ w, Continuous (fun z => B.point _ (f z w)))
    (cu : Continuous (fun z => B.point _ (f z (u z)))) : Continuous u := by
  let g := B.rank.comp (⟨a,ca⟩ : C(Z,Y))
  apply Transport.local_rank g
  intro j
  let b : TOP05.Level g j → TOP05.Level B.rank j := fun z => ⟨a z.val,z.property⟩
  exact recover_bundle (B.part j) b ((ca.comp continuous_subtype_val).subtype_mk _)
    (fun z => (f z.val).trans (Transport.atLevel B j (b z))) (fun z => u z.val)
    (fun w => (Transport.level_cont B j b (fun z => f z.val w)).mp
      ((cf w).comp continuous_subtype_val))
    ((Transport.level_cont B j b (fun z => f z.val (u z.val))).mp
      (cu.comp continuous_subtype_val))

end Inverse

variable {X : TopCat.{0}} {ξ : Oriented X} {R : Representative n ξ}
abbrev matrix (R : Representative n ξ) (p r k : ℕ) :=
  (Directions p r × V k) ≃ₗ[ℝ] Ambient R.b.ambient

/-- Keep the base label, transported frame and stable comparison together
so they descend through the same radial identification. -/
structure Packet (R : Representative n ξ) (p r k : ℕ) where
  x : X
  F : V k ≃ₗ[ℝ] (target R).Fiber x
  L : matrix R p r k

lemma point_eq {B : PlaneBundle ℝ X} {x y : X} {u : B.Fiber x} {v : B.Fiber y}
    (h : B.point x u = B.point y v) : HEq u v := by
  have e : x = y := congrArg B.proj h
  subst y
  exact heq_of_eq (Bundle.TotalSpace.mk_injective (E := (B.part (B.rank x)).E) ⟨x,rfl⟩
    (eq_of_heq (Sigma.mk.inj h).2))

lemma packet_eq {x y : X} (f : V k ≃ₗ[ℝ] (target R).Fiber x)
    (g : V k ≃ₗ[ℝ] (target R).Fiber y) {L L' : matrix R p r k}
    (h : ∀ w, (target R).point _ (f w) = (target R).point _ (g w)) (e : L = L') :
    Packet.mk x f L = Packet.mk y g L' := by
  have a : x = y := congrArg (target R).proj (h 0)
  subst y
  rw [show f = g from LinearEquiv.ext fun w => eq_of_heq (point_eq (h w)),e]

def Packet.eval (P : Packet R p r k) (w : V k) := (target R).point _ (P.F w)

structure Regular (f : Handle p r → Packet R p r k) : Prop where
  base : Continuous (fun z => (f z).x)
  coord : Continuous (fun z : Handle p r × V k => (f z.1).eval z.2)
  lin : Continuous (fun z : Handle p r × (Directions p r × V k) => (f z.1).L z.2)

variable {c : ClassData R (p+1)} {D₀ : Triv (target R) c.g k}
  {a : Tube R.M (p+1) (r+1)}

/-- The transport and the matrix homotopy may run simultaneously since
the matrix acts on the fixed coordinate space of the moving frame. -/
lemma packets (d : CoreSpec.Extension c D₀ a) :
    ∃ f : Handle p r → Packet R p r k, Regular f ∧
      (∀ x, (f (inside x)).x = c.g x.1) ∧
      (∀ y, (f (outside y)).x = R.f (d.H y)) ∧
      ∀ y, f (outside (1,y)) =
        ⟨R.f (attach a y),d.last.coord y,d.L 1 y⟩ := by
  obtain ⟨u⟩ : Nonempty (S p) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  let l := d.L 0 (u,CoreSpec.center (r+1))
  let i : Inner p r → Packet R p r k := fun x => ⟨c.g x.1,D₀.coord x.1,l⟩
  let o : Outer p r → Packet R p r k := fun x => ⟨R.f (d.H x),d.transport.coord x,d.L x.1 x.2⟩
  obtain ⟨f,hi,ho⟩ := glue_data i o (fun x =>
    packet_eq _ _ (fun w => (d.initial x w).symm) (d.constant _ _))
  refine ⟨f,⟨?_,?_,?_⟩,fun x => congrArg Packet.x (hi x),
    fun y => congrArg Packet.x (ho y),?_⟩
  · apply quotient.continuous_iff.mpr
    apply continuous_sum_dom.mpr
    change Continuous (fun x => (f (inside x)).x) ∧ Continuous (fun y => (f (outside y)).x)
    simp_rw [hi,ho]
    exact ⟨c.g.continuous.comp continuous_fst,R.f.continuous.comp d.H.continuous⟩
  · apply descend_cont
    · simp_rw [hi]
      exact D₀.cont.comp (continuous_fst.fst.prodMk continuous_snd)
    · simp_rw [ho]
      exact d.transport.cont
  · apply descend_cont
    · simp_rw [hi]
      exact l.toLinearMap.continuous_of_finiteDimensional.comp continuous_snd
    · simp_rw [ho]
      exact d.continuous
  · intro y
    rw [ho]
    exact packet_eq _ _ (d.terminal y) rfl

def Packet.frame (b : Packet R p r k) :
    (Directions p r × (target R).Fiber b.x × V 0) ≃ₗ[ℝ] (Ambient R.b.ambient × V 0) :=
  (LinearEquiv.prodAssoc ℝ _ _ _).symm.trans
    ((((LinearEquiv.refl ℝ _).prodCongr b.F.symm).trans b.L).prodCongr (LinearEquiv.refl ℝ _))

variable {f : Handle p r → Packet R p r k}

def label (hf : Regular f) : C(Handle p r,X) := ⟨_,hf.base⟩

lemma varies (hf : Regular f) :
    Continuous (fun a : Directions p r × ((target R).pullback (label hf)).Total × V 0 =>
      let B := (target R).pullback (label hf)
      (f (B.proj a.2.1)).frame (a.1,B.vector a.2.1,a.2.2)) := by
  let B := (target R).pullback (label hf)
  let u (z : B.Total) := (f (B.proj z)).F.symm (B.vector z)
  have cp := Transport.proj_cont B
  have cu : Continuous u := by
    apply inverse_cont B B.proj cp (fun z => (f (B.proj z)).F)
    · intro w
      exact (Transport.pull_cont (target R) (label hf) B.proj cp _).mpr
        (hf.coord.comp (cp.prodMk continuous_const))
    · have h (z : B.Total) : B.point (B.proj z) ((f (B.proj z)).F (u z)) = z := by
        unfold u
        rw [LinearEquiv.apply_symm_apply]
        exact Transport.point_vector B z
      exact continuous_id.congr fun z => (h z).symm
  exact (hf.lin.comp ((cp.comp continuous_snd.fst).prodMk
    (continuous_fst.prodMk (cu.comp continuous_snd.fst)))).prodMk continuous_snd.snd


/-- The angular derivative is orthogonal to the radius. The inward radial
component therefore contributes positive trace time. -/
lemma wall_calc (d : CoreSpec.Extension c D₀ a)
    (uniq : UniqueMDiffOn (model p r) (cut p r))
    (u : Foot p r) (t : ℝ) (v : E p × E (r+1)) (w : V k) :
    d.L 1 (face u) (wallVector u t v,w) =
      (t,derivative R.M R.b.emb (footMap a u)
        (differential (M:=R.M) (footMap a) (u.1,u.2.val) v) +
          ((R.b.iso (footMap a u)).symm (d.last.coord (face u) w)).val) := by
  have he : inner ℝ u.1.val (angular u.1 v.1 - t • u.1.val) = -t := by
    rw [inner_sub_right,perp,real_inner_smul_right,real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp u.1.property]
    ring
  have e : (angular u.1 v.1 - t • u.1.val) - (-t) • u.1.val = angular u.1 v.1 := by
    rw [neg_smul,sub_neg_eq_add,sub_add_cancel]
  change d.L 1 (face u) ((angular u.1 v.1 - t • u.1.val,v.2),w) = _
  rw [d.boundary,foot_deriv uniq a _ (show (u.1,u.2.val) ∈ cut p r from u.2.property)]
  dsimp only [face]
  rw [he,neg_neg,e]
  rfl

lemma at_wall (d : CoreSpec.Extension c D₀ a)
    (uniq : UniqueMDiffOn (model p r) (cut p r))
    (u : Foot p r) (P : Packet R p r k)
    (h : P = ⟨R.f (attach a (face u)),d.last.coord (face u),d.L 1 (face u)⟩)
    (t : ℝ) (v : E p × E (r+1)) (b : (target R).Fiber (R.f (footMap a u))) (j : V 0) :
    ∃ w : (target R).Fiber P.x, HEq w b ∧ P.frame (wallVector u t v,w,j) =
      ((t,derivative R.M R.b.emb (footMap a u)
        (differential (M:=R.M) (footMap a) (u.1,u.2.val) v) +
          ((R.b.iso (footMap a u)).symm b).val),j) := by
  subst P
  refine ⟨b,HEq.rfl,Prod.ext ?_ rfl⟩
  change d.L 1 (face u) (wallVector u t v,(d.last.coord (face u)).symm b) = _
  rw [wall_calc d uniq,LinearEquiv.apply_symm_apply]

lemma shrink_one (x : CoreSpec.Disk (p+1)) : shrink 1 x = disk x := by
  apply Subtype.ext
  change ((1+(1:ℝ))/2) • x.val = x.val
  norm_num

lemma on_wall (u : Foot p r) : outside (1,face u) = wall u :=
  Prod.ext (shrink_one (rim u.1)) rfl

variable {Y : Set X} {z : H Y n}

lemma move_of_extension (L : NormalPiSpec.Level z ξ) (bound : p+1 ≤ n-1)
    (c : ClassData L.R (p+1)) {D₀ : Triv (target L.R) c.g k}
    {a : Tube L.R.M (p+1) (r+1)} (hd : L.R.M.dim = p+(r+1))
    (d : CoreSpec.Extension c D₀ a) (surgery : surgeryType) :
    ∃ (K : NormalPiSpec.Level z ξ) (h : Move p L K)
      (F : C(unitInterval × S p,L.R.M)) (G : C(unitInterval × CoreSpec.Disk (p+1),X)),
      (∀ x, F (0,x) = c.e x) ∧ (∀ x, F (1,x) = core h.a x) ∧
      (∀ x, G (0,x) = c.g x) ∧
      (∀ x, G (1,x) = h.ext.g (disk x,center h.r)) ∧
      ∀ t x, G (t,rim x) = L.R.f (F (t,x)) := by
  obtain ⟨f,hf,hi,ho,hw⟩ := packets d
  let uq := Rounding.cut_unique p r
  let A := datum a hd uq
  have H (u : Foot p r) : f (wall u) =
      ⟨L.R.f (attach a (face u)),d.last.coord (face u),d.L 1 (face u)⟩ :=
    (congrArg f (on_wall u).symm).trans (hw _)
  let ext : Surgery.Normal.Extension (pair L) A := {
    g := label hf
    agrees := fun u => congrArg Packet.x (H u)
    pad := 0
    even := ⟨0,rfl⟩
    frame := fun y => (f y).frame
    varies := varies hf
    restricts := fun u => at_wall d uq u _ (H u) }
  obtain ⟨J,P,_,indices,g,hg,N,w,realized,degree⟩ := surgery (pair L) A bound ext
  let K : NormalPiSpec.Level z ξ := ⟨N,degree⟩
  let h : Move p L K := ⟨r,A,ext,J,P,indices,g,hg,w,realized⟩
  let b := CoreSpec.center (r+1)
  let F : C(Time × S p,L.R.M) :=
    ⟨fun x => d.H (x.1,x.2,b),d.H.continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))⟩
  let G : C(Time × CoreSpec.Disk (p+1),X) :=
    ⟨fun x => label hf (shrink x.1 x.2,center r),
      hf.base.comp (shrink_cont.prodMk continuous_const)⟩
  refine ⟨K,h,F,G,fun x => d.start (x,b),fun x => d.finish (x,b),
    fun x => hi (x,b),?_,fun t x => ho (t,x,b)⟩
  intro x
  exact congrArg (fun y => label hf (y,center r)) (shrink_one x)

lemma of_realization (realize : CoreSpec.realization) (surgery : surgeryType) :
    realizeMoveType := by
  intro X Y n z ξ L hn p hp c
  obtain ⟨frames,tubes⟩ := realize L.R (p+1) (by omega) (by omega) 1 (fun _ => c)
  obtain ⟨k,⟨D₀⟩⟩ := frames 0
  have e := tubes (fun _ => k) (fun _ => D₀)
  generalize hm : n - (p+1-1) = m at e
  cases m with
  | zero => omega
  | succ r =>
    obtain ⟨a,_,_,_,_,_,hs⟩ := e
    obtain ⟨d⟩ := hs 0
    exact move_of_extension L (by omega) c (a:=a 0) (D₀:=D₀)
      (by rw [L.R.dim]; omega) d surgery

/-- Interior index-one or index-two surgery with a marked homotopy of pairs. -/
theorem realizeMove : realizeMoveType :=
  of_realization RelativeCore.realization framedNormalSurgery

end IndexGeometry.TOP08.Support.NormalPiHandle
