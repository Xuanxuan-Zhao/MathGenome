import Mathlib.LinearAlgebra.Quotient.Bilinear
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LocalCoefficients
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CapProducts
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section
namespace IndexGeometry.TOP08.Splitting
open CategoryTheory PDSpec LocalSpec P202Specs.SingularChains P202Specs.CapProducts
open P202Specs.CupProduct (Cochain delta pullback)
open LocalCoefficients.Singular
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
universe u v
variable {M X : TopCat.{u}} {n j p : ℕ}

lemma injπ (X : TopCat.{u}) (n : ℕ) : Function.Injective (Singular.π X ∅ n) := by
  apply LinearMap.ker_eq_bot.mp
  rw [π_ker]
  apply LinearMap.range_eq_bot.mpr
  apply LinearMap.ext
  intro c
  have hc : c = 0 := by
    apply Finsupp.ext
    intro s
    exact ((simplexEquiv _ n s (.single 0)).property : False).elim
  rw [hc, map_zero, map_zero]

lemma closed (c : Z X (n+1)) : boundary ℤ ℤ X n c.val = 0 :=
  injπ X n (c.property.trans (map_zero _).symm)

lemma cls_zero (c : Z X n) :
    cls c = 0 ↔ ∃ b, boundary ℤ ℤ X n b = c.val := by
  change Submodule.Quotient.mk c = (0 : Absolute X n) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  change (∃ y, Singular.diff X ∅ n y = Singular.π X ∅ n c.val) ↔ _
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨b,rfl⟩ := π_surj X ∅ _ y
    exact ⟨b,injπ X n ((diff_π b).symm.trans hy)⟩
  · rintro ⟨b,hb⟩
    exact ⟨Singular.π X ∅ _ b,(diff_π b).trans (congrArg _ hb)⟩

abbrev constZ (X : TopCat.{u}) : System.{u,v} X where
  F _ := ULift.{v} ℤ
  ab _ := inferInstance
  transport _ := AddEquiv.refl _
  refl _ _ := rfl
  comp _ _ _ := rfl

abbrev LC (X : TopCat.{u}) (n : ℕ) := Cn (constZ.{u,v} X) n

def encode : Chains ℤ X n →ₗ[ℤ] LC.{u,v} X n :=
  Finsupp.llift _ ℤ ℤ _ fun s => insertCoeff (constZ X) (@point X n) s (ULift.up 1)

def decode : LC.{u,v} X n →ₗ[ℤ] Chains ℤ X n :=
  DirectSum.toModule ℤ _ _ fun s => (Finsupp.lsingle s).comp
    (show ULift.{v} ℤ →ₗ[ℤ] ℤ from
      { toFun := ULift.down
        map_add' := by intros; rfl
        map_smul' := by intros; rfl })

lemma enc (s : Simplex X n) (r : ℤ) :
    encode.{u,v} (Finsupp.single s r) =
      insertCoeff (constZ X) (@point X n) s (ULift.up r) := by
  simp only [encode,Finsupp.llift_apply,Finsupp.lift_apply,Finsupp.sum_single_index,
    zero_smul]
  rw [← map_smul]
  congr 1
  exact ULift.ext (mul_one r)

lemma dec_enc (c : Chains ℤ X n) : decode (encode.{u,v} c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,h,k]
  | single s r => rw [enc,decode,insertCoeff,DirectSum.toModule_lof]; rfl

lemma enc_dec (c : LC.{u,v} X n) : encode (decode c) = c := by
  induction c using DirectSum.induction_on with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,h,k]
  | of s r =>
    change encode (decode (insertCoeff (constZ X) (@point X n) s r)) = _
    rw [decode,insertCoeff,DirectSum.toModule_lof]
    exact enc s r.down

lemma enc_d (c : Chains ℤ X (n+1)) :
    d (constZ.{u,v} X) n (encode c) = encode (boundary ℤ ℤ X n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]
  | single s r =>
    rw [enc,d,insertCoeff,DirectSum.toModule_lof,P202.SingularChains.boundary_single,map_sum]
    rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,enc,LinearMap.smul_apply]
    rfl

abbrev co (a : Cochain ℤ X n) : Co (constZ.{u,v} X) n :=
  fun s => ULift.up (a (Finsupp.single s 1))

lemma co_surj (a : Co (constZ.{u,v} X) n) : ∃ b, co b = a := by
  refine ⟨Finsupp.llift ℤ ℤ ℤ _ (fun s => (a s).down), ?_⟩
  funext s
  apply ULift.ext
  simp [co,Finsupp.llift_apply,Finsupp.lift_apply]

lemma co_delta (a : Cochain ℤ X n) :
    PDSpec.delta (constZ.{u,v} X) n (co a) = co (delta ℤ X n a) := by
  funext s
  change (∑ i : Fin (n+2), (-1 : ℤ)^i.val • co a (face i s)) =
    ULift.up (a (boundary ℤ ℤ X n (Finsupp.single s 1)))
  rw [P202.SingularChains.boundary_single,map_sum]
  let up : ℤ →+ ULift.{v} ℤ := { toFun := ULift.up, map_zero' := rfl, map_add' := by intros; rfl }
  rw [show ULift.up = (up : ℤ → ULift.{v} ℤ) from rfl, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,map_zsmul]
  rfl

lemma co_cap (e : p+j=n) (a : Cochain ℤ X p) (c : Chains ℤ X n) :
    PDSpec.cap (constZ.{u,v} X) e (co a) c = encode (capAt ℤ X p n j e a c) := by
  suffices PDSpec.cap (constZ.{u,v} X) e (co a) = encode.comp (capAt ℤ X p n j e a) from
    DFunLike.congr_fun this c
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ X n)).ext
  intro s
  rw [Finsupp.coe_basisSingleOne,LinearMap.comp_apply,P202.CapProducts.formula ℤ X p n j e a s 1,one_mul,Finsupp.smul_single,smul_eq_mul,mul_one,enc]
  simp only [
    PDSpec.cap,
    Finsupp.llift_apply,Finsupp.lift_apply,Finsupp.sum_single_index,zero_smul,one_smul]
  rfl

lemma supp_zero (c : LC.{u,v} X n) : supported (constZ X) ∅ c ↔ c = 0 := by
  constructor
  · intro h
    ext s
    exact congrArg ULift.down (h s fun a => a (.single 0))
  · rintro rfl s _
    rfl

lemma bounds_iff (c : Chains ℤ X n) :
    bounds (constZ.{u,v} X) ∅ (encode c) ↔ ∃ b, boundary ℤ ℤ X n b = c := by
  constructor
  · rintro ⟨b,h⟩
    rw [supp_zero,sub_eq_zero,← enc_dec b,enc_d] at h
    exact ⟨decode b,by simpa only [dec_enc] using congrArg decode h.symm⟩
  · rintro ⟨b,rfl⟩
    exact ⟨encode b,(supp_zero _).mpr (sub_eq_zero.mpr (enc_d b).symm)⟩

lemma cyc_iff (c : Chains ℤ X n) :
    cycle (constZ.{u,v} X) ∅ n (encode c) ↔ c ∈ cycles (X := X) ∅ n := by
  cases n with
  | zero => exact iff_of_true trivial Submodule.mem_top
  | succ n =>
    rw [cycle,supp_zero,enc_d]
    constructor
    · intro h
      have h' := congrArg decode h
      rw [dec_enc,map_zero] at h'
      change Singular.π X ∅ n (boundary ℤ ℤ X n c) = 0
      rw [h',map_zero]
    · intro h
      rw [closed (X := X) (n := n) ⟨c,h⟩,map_zero]

lemma van (a : Co (constZ.{u,v} X) n) : vanishes (constZ X) ∅ a :=
  fun _ h => (h (.single 0) : False).elim

lemma co_inj : Function.Injective (co.{u,v} (X := X) (n := n)) := by
  intro a b h
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ X n)).ext
  intro s
  exact congrArg ULift.down (congrFun h s)

lemma coc_iff (a : Cochain ℤ X n) :
    cocycle (constZ.{u,v} X) ∅ (co a) ↔ delta ℤ X n a = 0 := by
  rw [cocycle,co_delta,and_iff_right (van _)]
  change co.{u,v} (delta ℤ X n a) = co 0 ↔ _
  exact co_inj.eq_iff

def Exact (a : Cochain ℤ X n) : Prop := match n,a with
  | 0,a => a = 0
  | k+1,a => ∃ b, delta ℤ X k b = a

lemma exact_iff (a : Cochain ℤ X n) :
    cobounds (constZ.{u,v} X) ∅ n (co a) ↔ Exact a := by
  cases n with
  | zero =>
    change co.{u,v} a = co 0 ↔ a = 0
    exact co_inj.eq_iff
  | succ n =>
    rw [cobounds,Exact]
    constructor
    · rintro ⟨b,_,h⟩
      obtain ⟨t,rfl⟩ := co_surj b
      rw [co_delta] at h
      exact ⟨t,co_inj h⟩
    · rintro ⟨t,rfl⟩
      exact ⟨co t,van _,co_delta _⟩

abbrev CC (X : TopCat.{u}) (p : ℕ) := LinearMap.ker (delta ℤ X p)
abbrev Dual (c : Z X n) := capDuality (constZ.{u,v} X) ∅ ∅ c.val

lemma dual {x : Absolute X n} (hx : orientedSpace.{u,v} X n x)
    (c : Z X n) (hc : cls c = x) : Dual.{u,v} c := (hx c hc _).1

lemma above {x : Absolute X n} (hx : orientedSpace.{u,v} X n x)
    (h : n < j) (y : Absolute X j) : y = 0 := by
  obtain ⟨c,hc⟩ := (nullCycles (X := X) ∅ n).mkQ_surjective x
  obtain ⟨b,rfl⟩ := (nullCycles (X := X) ∅ j).mkQ_surjective y
  exact (cls_zero b).mpr ((bounds_iff.{u,v} _).mp
    (((dual hx c hc).2 j h).2 _ ((cyc_iff _).mpr b.property)))

variable (e : p+j=n) {c : Z X n} (h : Dual.{u,v} c)
include h in
lemma cap_mem (a : CC X p) : capAt ℤ X p n j e a.val c.val ∈ cycles (X := X) ∅ j := by
  apply (cyc_iff.{u,v} _).mp
  rw [← co_cap]
  exact ((h.1 p j e).1 _ ((coc_iff _).mpr a.property)).1

def capCycle (e : p+j=n) {c : Z X n} (h : Dual.{u,v} c) : CC X p →ₗ[ℤ] Z X j :=
  (((capAt ℤ X p n j e).flip c.val).comp (LinearMap.ker (delta ℤ X p)).subtype).codRestrict
    _ (cap_mem e h)

def pd (e : p+j=n) {c : Z X n} (h : Dual.{u,v} c) : CC X p →ₗ[ℤ] Absolute X j :=
  (nullCycles ∅ j).mkQ.comp (capCycle e h)

lemma pd_zero (a : CC X p) : pd e h a = 0 ↔ Exact a.val := by
  change cls (capCycle e h a) = 0 ↔ _
  rw [cls_zero,← bounds_iff.{u,v},← exact_iff.{u,v}]
  change bounds _ _ (encode (capAt ℤ X p n j e a.val c.val)) ↔ _
  rw [← co_cap]
  exact ((h.1 p j e).1 _ ((coc_iff _).mpr a.property)).2

lemma pd_onto : Function.Surjective (pd e h) := by
  intro y
  obtain ⟨b,rfl⟩ := (nullCycles (X := X) ∅ j).mkQ_surjective y
  obtain ⟨a,ha,he⟩ := (h.1 p j e).2 _ ((cyc_iff _).mpr b.property)
  obtain ⟨t,rfl⟩ := co_surj a
  let z : CC X p := ⟨t,(coc_iff _).mp ha⟩
  refine ⟨z,Eq.symm (sub_eq_zero.mp ?_)⟩
  change cls b - cls (capCycle e h z) = 0
  rw [cls,cls,← map_sub]
  apply (cls_zero _).mpr
  rw [co_cap,← map_sub,bounds_iff] at he
  exact he

lemma pd_same {b : Z X n} (k : Dual.{u,v} b) (eq : cls c = cls b) (a : CC X p) :
    pd e h a = pd e k a := by
  have hz : cls (c-b) = 0 := by rw [cls,map_sub]; exact sub_eq_zero.mpr eq
  obtain ⟨t,ht⟩ := (cls_zero _).mp hz
  apply sub_eq_zero.mp
  change cls (capCycle e h a) - cls (capCycle e k a) = 0
  rw [cls,cls,← map_sub]
  apply (cls_zero _).mpr
  refine ⟨(-1 : ℤ)^p • capAt ℤ X p (n+1) (j+1) (by omega) a.val t, ?_⟩
  rw [map_zsmul,P202.CapProducts.boundary ℤ X p n j e,ht,
    show delta ℤ X p a.val = 0 from a.property,map_zero,LinearMap.zero_apply,
    sub_zero,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]
  exact map_sub _ _ _

variable (f : M ⟶ X)
abbrev pushC (j : ℕ) := ((chainMap ℤ ℤ f).f j).hom

lemma push_d (t : Chains ℤ M (j+1)) :
    boundary ℤ ℤ X j (pushC f (j+1) t) = pushC f j (boundary ℤ ℤ M j t) :=
  congrArg (fun g => g t) ((chainMap ℤ ℤ f).comm (j+1) j)

lemma pull_d (a : Cochain ℤ X p) :
    delta ℤ M p (pullback ℤ f p a) = pullback ℤ f (p+1) (delta ℤ X p a) := by
  apply LinearMap.ext
  intro t
  exact congrArg a (push_d f t).symm

def pullCC (p : ℕ) : CC X p →ₗ[ℤ] CC M p :=
  ((pullback ℤ f p).comp (CC X p).subtype).codRestrict _ fun a => by
    change delta ℤ M p (pullback ℤ f p a.val) = 0
    rw [pull_d,show delta ℤ X p a.val = 0 from a.property,map_zero]

lemma pull_exact (a : Cochain ℤ X p) (ha : Exact a) : Exact (pullback ℤ f p a) := by
  cases p with
  | zero => change a = 0 at ha; rw [ha,map_zero]; rfl
  | succ p =>
    rw [Exact] at ha ⊢
    obtain ⟨b,rfl⟩ := ha
    exact ⟨_,pull_d f b⟩

def pushZ (j : ℕ) : Z M j →ₗ[ℤ] Z X j :=
  ((pushC f j).comp (cycles (X := M) ∅ j).subtype).codRestrict _ fun c => by
    cases j with
    | zero => exact Submodule.mem_top
    | succ j =>
      change Singular.π X ∅ j (boundary ℤ ℤ X j (pushC f _ c.val)) = 0
      rw [push_d,closed c,map_zero,map_zero]

def pushH (j : ℕ) : Absolute M j →ₗ[ℤ] Absolute X j :=
  (nullCycles ∅ j).liftQ (((nullCycles ∅ j).mkQ).comp (pushZ f j)) (by
    intro b hb
    have hz : cls b = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr hb
    obtain ⟨t,ht⟩ := (cls_zero b).mp hz
    exact (cls_zero (pushZ f j b)).mpr ⟨pushC f _ t,(push_d f t).trans (congrArg _ ht)⟩)

lemma splitting {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    {F : A →ₗ[ℤ] B} {T : B →ₗ[ℤ] A} (ht : ∀ y, F (T y) = y) : Split F T := by
  refine ⟨LinearMap.ext ht,Submodule.disjoint_def.mpr ?_,codisjoint_iff.mpr ?_⟩
  · rintro _ ⟨y,rfl⟩ hy
    have := (ht y).symm.trans (LinearMap.mem_ker.mp hy)
    rw [this,map_zero]
  · apply top_unique
    intro a _
    exact Submodule.mem_sup.mpr ⟨T (F a),⟨_,rfl⟩,a-T (F a),
      LinearMap.mem_ker.mpr (by rw [map_sub,ht,sub_self]),add_sub_cancel _ _⟩

lemma transfer {m : Absolute M n} {x : Absolute X n} (hm : orientedSpace.{u,v} M n m)
    (hx : orientedSpace.{u,v} X n x) (hd : degreeOne f m x) (j : ℕ) :
    ∃ T, Maps f m x (pushH f j) T ∧ Split (pushH f j) T := by
  have hf : ∀ c : Z M j, ∃ b : Z X j, b.val = pushC f j c.val ∧ pushH f j (cls c) = cls b :=
    fun c => ⟨pushZ f j c,rfl,rfl⟩
  have hv := fun (lt : n < j) a b => And.intro (above hm lt a) (above hx lt b)
  by_cases lt : n < j
  · exact ⟨0,⟨hf,hv,fun p e => by omega⟩,
      splitting fun y => (above hx lt _).trans (above hx lt y).symm⟩
  obtain ⟨p,e⟩ : ∃ p, p+j=n := ⟨n-j,by omega⟩
  obtain ⟨_,c,b,hc,hb,he⟩ := hd
  have k := dual hm c hc
  have l := dual hx b hb
  let g := (pd e k).comp (pullCC f p)
  have ker : (pd e l).ker ≤ g.ker := by
    intro a ha
    exact (pd_zero e k _).mpr (pull_exact f _ ((pd_zero e l a).mp ha))
  let T := LinearMap.liftOfSurjective (pd_onto e l) ⟨g,ker⟩
  have ht (a : CC X p) : T (pd e l a) = pd e k (pullCC f p a) :=
    LinearMap.equivOfSurjective_apply _ _
  refine ⟨T,⟨hf,hv,?_⟩,splitting ?_⟩
  · intro q eq d r hd hr
    obtain rfl : p = q := by omega
    have kd := dual hm d hd
    have lr := dual hx r hr
    constructor
    · intro y
      obtain ⟨a,rfl⟩ := pd_onto e lr y
      exact ⟨a.val,capCycle e lr a,a.property,rfl,rfl⟩
    intro a z ha hz
    let t : CC X p := ⟨a,ha⟩
    have ez : z = capCycle e lr t := Subtype.ext hz.symm
    refine ⟨capCycle e kd (pullCC f p t),rfl,?_⟩
    rw [ez]
    change pd e kd _ = T (pd e lr t)
    rw [pd_same e lr l (hr.trans hb.symm),ht,pd_same e kd k (hd.trans hc.symm)]
  · intro y
    obtain ⟨a,rfl⟩ := pd_onto e l y
    rw [ht]
    change cls (pushZ f j (capCycle e k (pullCC f p a))) = cls (capCycle e l a)
    apply congrArg (fun z : Z X j => cls z)
    apply Subtype.ext
    exact (P202.CapProducts.naturality ℤ f p n j e a.val c.val).trans
      (congrArg (capAt ℤ X p n j e a.val) he)

def evalH (a : CC X j) : Absolute X j →ₗ[ℤ] ℤ :=
  (nullCycles ∅ j).liftQ (a.val.comp (cycles ∅ j).subtype) (by
    intro b hb
    have hz : cls b = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hb
    obtain ⟨t,ht⟩ := (cls_zero b).mp hz
    change a.val b.val = 0
    rw [← ht]
    exact DFunLike.congr_fun (show delta ℤ X j a.val = 0 from a.property) t)

def evaluation (X : TopCat.{u}) (j : ℕ) : CC X j →ₗ[ℤ] Absolute X j →ₗ[ℤ] ℤ where
  toFun := evalH
  map_add' a b := by
    apply LinearMap.ext
    intro y
    obtain ⟨t,rfl⟩ := (nullCycles (X := X) ∅ j).mkQ_surjective y
    rfl
  map_smul' r a := by
    apply LinearMap.ext
    intro y
    obtain ⟨t,rfl⟩ := (nullCycles (X := X) ∅ j).mkQ_surjective y
    rfl

lemma exact_eval (a : Cochain ℤ X j) (ha : Exact a) (b : Z X j) : a b.val = 0 := by
  cases j with
  | zero => change a = 0 at ha; rw [ha]; rfl
  | succ j =>
    rw [Exact] at ha
    obtain ⟨t,rfl⟩ := ha
    change t (boundary ℤ ℤ X j b.val) = 0
    rw [closed b,map_zero]

lemma integral {c : Z X (j+j)} (k : Dual.{u,v} c) :
    ∃ B : Absolute X j →ₗ[ℤ] Absolute X j →ₗ[ℤ] ℤ,
      ∀ (a : CC X j) (b : Z X j), B (pd rfl k a) (cls b) = a.val b.val := by
  have hk : (pd (p := j) (j := j) rfl k).ker ≤ (evaluation X j).ker := by
    intro a ha
    apply LinearMap.ext
    intro y
    obtain ⟨b,rfl⟩ := (nullCycles (X := X) ∅ j).mkQ_surjective y
    exact exact_eval _ ((pd_zero rfl k a).mp ha) b
  refine ⟨LinearMap.liftOfSurjective (pd_onto rfl k) ⟨evaluation X j,hk⟩,?_⟩
  intro a b
  rw [LinearMap.equivOfSurjective_apply]
  rfl

section Torsion
variable {A : Type u} {D : Type v} [AddCommGroup A] [AddCommGroup D]

lemma tors_map (g : A →ₗ[ℤ] D) : Submodule.torsion ℤ A ≤ (Submodule.torsion ℤ D).comap g := by
  rintro a ⟨r,hr⟩
  refine ⟨r,?_⟩
  change (r.val : ℤ) • g a = 0
  rw [← map_smul,show (r.val : ℤ) • a = 0 from hr,map_zero]

def freeMap (g : A →ₗ[ℤ] D) :
    A ⧸ Submodule.torsion ℤ A →ₗ[ℤ] D ⧸ Submodule.torsion ℤ D :=
  Submodule.mapQ _ _ g (tors_map g)

lemma tors_ker (B : A →ₗ[ℤ] A →ₗ[ℤ] ℤ) : Submodule.torsion ℤ A ≤ B.ker := by
  intro a ha
  apply LinearMap.ext
  intro b
  have h : B.flip b a ∈ Submodule.torsion ℤ ℤ := tors_map (B.flip b) ha
  rw [(Submodule.isTorsionFree_iff_torsion_eq_bot (R := ℤ) (M := ℤ)).mp inferInstance] at h
  exact h

def freeForm (B : A →ₗ[ℤ] A →ₗ[ℤ] ℤ) :=
  B.liftQ₂ _ _ (tors_ker B) (tors_ker B.flip)
end Torsion

lemma int_cap (a : Cochain ℤ X j) : integerCap j j a = capAt ℤ X j (j+j) j rfl a := by
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ X (j+j))).ext
  intro s
  rw [Finsupp.coe_basisSingleOne,P202.CapProducts.formula ℤ X j (j+j) j rfl a s 1,
    one_mul,Finsupp.smul_single,smul_eq_mul,mul_one]
  simp only [integerCap,Finsupp.llift_apply,Finsupp.lift_apply,Finsupp.sum_single_index,zero_smul,one_smul]

lemma getForm {x : Absolute X (j+j)} (hx : orientedSpace.{u,v} X (j+j) x) :
    ∃ B, Form x hx B := by
  obtain ⟨c,hc⟩ := (nullCycles (X := X) ∅ (j+j)).mkQ_surjective x
  have k := dual hx c hc
  obtain ⟨B,hB⟩ := integral k
  refine ⟨freeForm B,?_⟩
  intro y z
  have iffval (r : ℤ) : middleValue x y z r ↔ B y z = r := by
    constructor
    · rintro ⟨d,a,b,t,hd,ha,he,rfl,rfl,rfl⟩
      rw [int_cap] at he
      let w : CC X j := ⟨a,ha⟩
      have l := dual hx d hd
      have eq : cls b = pd rfl k w :=
        (congrArg (fun s : Z X j => cls s)
          (show b = capCycle rfl l w from Subtype.ext he.symm)).trans
            (pd_same rfl l k (hd.trans hc.symm) w)
      rw [eq,hB]
    · intro hr
      obtain ⟨a,rfl⟩ := pd_onto (p := j) rfl k y
      obtain ⟨t,rfl⟩ := (nullCycles (X := X) ∅ j).mkQ_surjective z
      exact ⟨c,a.val,capCycle rfl k a,t,hc,a.property,by rw [int_cap]; rfl,rfl,rfl,
        (hB a t).symm.trans hr⟩
  exact ⟨(iffval _).mp (Classical.epsilon_spec ⟨_,(iffval _).mpr rfl⟩),iffval⟩

lemma onCap {x : Absolute X (j+j)} {hx : orientedSpace.{u,v} X (j+j) x}
    {B} (hb : Form x hx B) (c : Z X (j+j)) (hc : cls c = x)
    (a : CC X j) (b t : Z X j) (eq : capAt ℤ X j (j+j) j rfl a.val c.val = b.val) :
    B (reduce (cls b)) (reduce (cls t)) = a.val t.val :=
  ((hb _ _).2 _).mp ⟨c,a.val,b,t,hc,a.property,by rw [int_cap]; exact eq,rfl,rfl,rfl⟩

lemma cup_swap (c : Z X (j+j)) (a b : CC X j) :
    a.val (capAt ℤ X j (j+j) j rfl b.val c.val) =
      (-1 : ℤ)^(j*j) • b.val (capAt ℤ X j (j+j) j rfl a.val c.val) := by
  rw [P202.CapProducts.pairing,P202.CapProducts.pairing]
  obtain ⟨H⟩ := P202.CupProduct.diagonalHomotopy.{0,u} ℤ
  cases j with
  | zero =>
    rw [Nat.mul_zero,pow_zero,one_smul]
    exact DFunLike.congr_fun (P202.CupProduct.cup_commutator_zero ℤ H b.val a.val
      b.property a.property) c.val
  | succ j =>
    have h := DFunLike.congr_fun (P202.CupProduct.cup_commutator_positive ℤ H b.val a.val
      b.property a.property (j+1+j) rfl) c.val
    apply sub_eq_zero.mp
    refine h.trans ?_
    change P202.CupProduct.commutativityPrimitive ℤ H b.val a.val (j+1+j) rfl
      (boundary ℤ ℤ X (j+1+j) c.val) = 0
    exact (congrArg (P202.CupProduct.commutativityPrimitive ℤ H b.val a.val (j+1+j) rfl)
      (closed (n := j+1+j) c)).trans (map_zero _)

lemma swap {x : Absolute X (j+j)} {hx : orientedSpace.{u,v} X (j+j) x}
    {B} (hb : Form x hx B) (y z : FreeH X j) :
    B y z = (-1 : ℤ)^(j*j) • B z y := by
  obtain ⟨c,hc⟩ := (nullCycles (X := X) ∅ (j+j)).mkQ_surjective x
  have k := dual hx c hc
  obtain ⟨y,rfl⟩ := (Submodule.torsion ℤ (Absolute X j)).mkQ_surjective y
  obtain ⟨z,rfl⟩ := (Submodule.torsion ℤ (Absolute X j)).mkQ_surjective z
  obtain ⟨a,rfl⟩ := pd_onto (p := j) rfl k y
  obtain ⟨b,rfl⟩ := pd_onto (p := j) rfl k z
  let s := capCycle (p := j) (j := j) rfl k a
  let t := capCycle (p := j) (j := j) rfl k b
  change B (reduce (cls s)) (reduce (cls t)) = _ • B (reduce (cls t)) (reduce (cls s))
  rw [onCap hb c hc a s t rfl,onCap hb c hc b t s rfl]
  exact cup_swap c a b

lemma adjoint {m : Absolute M (j+j)} {x : Absolute X (j+j)}
    {hm : orientedSpace.{u,v} M (j+j) m} {hx : orientedSpace.{u,v} X (j+j) x}
    {B C T} (hb : Form m hm B) (hc : Form x hx C) (ht : Maps f m x (pushH f j) T)
    (y : FreeH X j) (z : FreeH M j) :
    B (freeMap T y) z = C y (freeMap (pushH f j) z) := by
  obtain ⟨c,hcm⟩ := (nullCycles (X := M) ∅ (j+j)).mkQ_surjective m
  obtain ⟨d,hdx⟩ := (nullCycles (X := X) ∅ (j+j)).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (Submodule.torsion ℤ (Absolute X j)).mkQ_surjective y
  obtain ⟨z,rfl⟩ := (Submodule.torsion ℤ (Absolute M j)).mkQ_surjective z
  obtain ⟨t,rfl⟩ := (nullCycles (X := M) ∅ j).mkQ_surjective z
  obtain ⟨hs,hu⟩ := ht.2.2 j rfl c d hcm hdx
  obtain ⟨a,b,ha,he,rfl⟩ := hs y
  obtain ⟨s,hs,eq⟩ := hu a b ha he
  change B (reduce (T (cls b))) (reduce (cls t)) =
    C (reduce (cls b)) (reduce (cls (pushZ f j t)))
  let w : CC X j := ⟨a,ha⟩
  rw [← eq,onCap hb c hcm (pullCC f j w) s t hs,onCap hc d hdx w b (pushZ f j t) he]
  rfl

theorem degreeOneSplitting : Statement.{u,v} := by
  constructor
  · intro M X n f m x hm hx hd j
    exact ⟨pushH f j,transfer f hm hx hd j⟩
  intro M X j f m x hm hx hd
  obtain ⟨T,ht,hs⟩ := transfer f hm hx hd j
  obtain ⟨B,hb⟩ := getForm hm
  obtain ⟨C,hc⟩ := getForm hx
  let G := freeMap (pushH f j)
  let U := freeMap T
  have gu (y : FreeH X j) : G (U y) = y := by
    obtain ⟨a,rfl⟩ := (Submodule.torsion ℤ (Absolute X j)).mkQ_surjective y
    exact congrArg reduce (DFunLike.congr_fun hs.1 a)
  refine ⟨pushH f j,T,G,U,B,C,ht,hs,splitting gu,fun _ => rfl,fun _ => rfl,hb,hc,?_,?_⟩
  · intro a b h
    have hz : B (U a) b = 0 := (adjoint f hb hc ht a b).trans
      ((congrArg (C a) h).trans (map_zero _))
    exact ⟨hz,by rw [swap hb b (U a),hz,smul_zero]⟩
  · intro a b
    exact (adjoint f hb hc ht a (U b)).trans (congrArg (C a) (gu b))

end IndexGeometry.TOP08.Splitting
