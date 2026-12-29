import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.FspaceOpenMapping
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.RingTheory.Filtration
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_NOETHERIAN
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_DENSITY
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GlobalApprox
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PolyhedronLift
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OPERATIONS
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.BlockGenerators
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Manifold
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ClosedPush

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OKA
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Stein
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SectionTopology
import Mathlib.Topology.Metrizable.ContinuousMap
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_CLOSED_GERMS
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import Batteries.Tactic.OpenPrivate

noncomputable section
open TopologicalSpace Topology Filter Set
namespace FourVolumes.AN05.Density
open SectionTopology SpaceCharts GermSeries TopCat.Presheaf CategoryTheory
open private ClosedGerms.coefficient ClosedGerms.finiteJet from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_CLOSED_GERMS
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ} (D : Opens (Cn n))

/-- Model the coefficient subtype as a closed linear subspace of continuous functions. -/
def hol : Submodule ℂ C(↥D,ℂ) where
  carrier := {f | ∃ g : Cn n → ℂ, HolomorphicOn g D ∧ ∀ z : D, g z.val = f z}
  zero_mem' := ⟨fun _ => 0,(holomorphicIff D.isOpen).mpr (differentiableOn_const _), fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨f,hf,ea⟩ ⟨g,hg,eb⟩
    exact ⟨f+g,(holomorphicIff D.isOpen).mpr ((powerDifferentiable hf).add (powerDifferentiable hg)),
      fun z => congrArg₂ (· + ·) (ea z) (eb z)⟩
  smul_mem' := by
    rintro c a ⟨f,hf,ea⟩
    exact ⟨fun z => c * f z,(holomorphicIff D.isOpen).mpr
      ((powerDifferentiable hf).const_mul c),fun z => congrArg (c * ·) (ea z)⟩

variable {D}
def extend (a : C(↥D,ℂ)) : Cn n → ℂ := Function.extend Subtype.val a 0
lemma extend_eq (a : C(↥D,ℂ)) (z : D) : extend a z.val = a z :=
  Subtype.val_injective.extend_apply _ _ _
lemma extend_hol (a : hol D) : HolomorphicOn (extend a.val) D := by
  obtain ⟨g,hg,eg⟩ := a.property
  apply (holomorphicIff D.isOpen).mpr
  exact (powerDifferentiable hg).congr fun z hz =>
    (extend_eq a.val ⟨z,hz⟩).trans (eg ⟨z,hz⟩).symm

lemma extend_tendsto {v : ℕ → C(↥D,ℂ)} {a : C(↥D,ℂ)} (h : Tendsto v atTop (𝓝 a)) :
    TendstoCompactOpenOn (fun i => extend (v i)) (extend a) atTop D := by
  intro K hK
  simp only [extend_eq]
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h K hK

local instance localCompact (D : Opens (Cn n)) : LocallyCompactSpace D := D.isOpen.locallyCompactSpace
local instance holComplete : CompleteSpace (hol D) := by
  have cl : IsClosed (hol D : Set C(↥D,ℂ)) := by
    apply IsSeqClosed.isClosed
    intro v a hv h
    have H := holomorphicLimit D.isOpen (fun i => extend_hol (D := D) ⟨v i,hv i⟩)
      (extend_tendsto h)
    exact ⟨_,H.1,extend_eq a⟩
  exact cl.completeSpace_coe

def germOf (x : D) (a : hol D) : germRing x.val :=
  ambientGerm (extend a.val) D.isOpen (extend_hol a) _ x.property

lemma germOf_eq (x : D) (a : hol D) (g : Cn n → ℂ) (h : ∀ y : D, g y.val = a.val y) :
    (germOf x a).val = (g : Germ (𝓝 x.val) ℂ) :=
  Germ.coe_eq.mpr ((D.isOpen.eventually_mem x.property).mono
    fun z hz => (extend_eq a.val ⟨z,hz⟩).trans (h ⟨z,hz⟩).symm)

lemma germOf_add (x : D) (a b : hol D) : germOf x (a+b) = germOf x a + germOf x b :=
  Subtype.ext (germOf_eq x (a+b) (extend a.val + extend b.val)
    (fun y => congrArg₂ (· + ·) (extend_eq a.val y) (extend_eq b.val y)))

lemma germOf_smul (x : D) (c : ℂ) (a : hol D) :
    germOf x (c • a) = Model.atPoint (Model.constRep c) x.val trivial * germOf x a :=
  Subtype.ext (germOf_eq x (c • a) (fun z => c * extend a.val z)
    (fun y => congrArg (c * ·) (extend_eq a.val y)))

def centered (x : D) (a : hol D) := translateGerm x.val 0 (germOf x a)

lemma centerCoeff (x : D) (a : hol D) (α : MultiIndex n) :
    coeff n (centered x a) α = mixedDeriv α (extend a.val) x.val / (multiFactorial α : ℂ) :=
  ClosedGerms.coefficient x.property (extend_hol a) (germOf x a) rfl α

lemma coeff_smul (x : D) (a : hol D) (c : ℂ) :
    coeff n (centered x (c • a)) = c • coeff n (centered x a) := by
  unfold centered
  rw [germOf_smul,map_mul]
  apply (rep _).unique
  obtain ⟨f,hf,H⟩ := rep (translateGerm x.val 0 (germOf x a))
  refine ⟨fun z => c * f z,?_,H.mono fun z hz => ?_⟩
  · change _ = _ * (translateGerm x.val 0 (germOf x a)).val
    rw [← hf]; rfl
  · simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hz.mul_left c

def jets (x : D) (k : ℕ) : hol D →ₗ[ℂ] (JetIndex n k → ℂ) where
  toFun a α := coeff n (centered x a) α.val
  map_add' a b := by ext α; simp [centered,germOf_add]
  map_smul' c a := by ext α; simp [coeff_smul]

lemma jets_cont (x : D) (k : ℕ) : Continuous (jets x k) := by
  apply SeqContinuous.continuous
  intro v a hv
  have H := holomorphicLimit D.isOpen (fun i => extend_hol (v i))
    (extend_tendsto (continuous_subtype_val.continuousAt.tendsto.comp hv))
  apply tendsto_pi_nhds.mpr
  intro α
  change Tendsto (fun i => coeff n (centered x (v i)) α.val) _ (𝓝 (coeff n (centered x a) α.val))
  simp only [centerCoeff]
  exact ((H.2 α.val _ (isCompact_singleton (x := x))).tendsto_at (mem_singleton _)).div_const _

lemma jets_small (x : D) (k : ℕ) (a : hol D) (h : jets x k a = 0) :
    centered x a ∈ IsLocalRing.maximalIdeal (Rn n) ^ k := by
  rw [germMaximal,germCoordinates]
  apply GermSeries.mem_pow
  intro α hα
  exact congrFun h ⟨α,hα⟩

end FourVolumes.AN05.Density

namespace FourVolumes.AN05.Density
open SectionTopology SpaceCharts GermSeries TopCat.Presheaf CategoryTheory Opposite
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false

lemma projected_closed {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (N : Submodule ℂ E) {T : ℕ → Type} [∀ k, AddCommGroup (T k)]
    [∀ k, Module ℂ (T k)] [∀ k, TopologicalSpace (T k)] [∀ k, T2Space (T k)]
    [∀ k, IsTopologicalAddGroup (T k)] [∀ k, ContinuousSMul ℂ (T k)]
    [∀ k, FiniteDimensional ℂ (T k)] (J : ∀ k, E →ₗ[ℂ] T k)
    (hc : ∀ k, Continuous (J k))
    (hs : ∀ a : E, (∀ k, ∃ b ∈ N, J k (a - b) = 0) → a ∈ N) :
    IsClosed (N : Set E) := by
  apply isClosed_of_closure_subset
  intro a ha
  apply hs a
  intro k
  have h : J k a ∈ N.map (J k) := by
    apply closure_minimal _ (N.map (J k)).closed_of_finiteDimensional (mem_closure_image (hc k).continuousAt ha)
    exact fun _ ⟨z,hz,e⟩ => ⟨z,hz,e⟩
  obtain ⟨b,hb,e⟩ := h
  exact ⟨b,hb,by rw [map_sub,e,sub_self]⟩

variable {X : TopCat.{0}} {A : ComplexSpace X} {F : Modules A.ring}
variable (P : Patch A F)

abbrev Inputs := Fin P.rank → hol P.D
abbrev Spot (x : X) (hx : x ∈ P.W) : P.D :=
  ⟨P.e.coord ⟨x,P.sub hx⟩,(P.cut ⟨x,P.sub hx⟩).mp hx⟩

def rowJets (x : X) (hx : x ∈ P.W) (k : ℕ) :
    Inputs P →ₗ[ℂ] (Fin P.rank → JetIndex P.dim k → ℂ) :=
  LinearMap.pi fun j => (jets (Spot P x hx) k).comp (LinearMap.proj j)

lemma rowJets_cont (x : X) (hx : x ∈ P.W) (k : ℕ) : Continuous (rowJets P x hx k) :=
  continuous_pi fun j => (jets_cont (Spot P x hx) k).comp (continuous_apply j)

abbrev projAt (x : X) (hx : x ∈ P.W) :=
  (P.e.proj ⟨x,P.sub hx⟩).comp (translateGerm 0 (Spot P x hx).val)

lemma proj_surj (x : X) (hx : x ∈ P.W) : Function.Surjective (projAt P x hx) :=
  (P.e.onto _).comp (translate_onto 0 _)

lemma germ_q (x : X) (hx : x ∈ P.W) (a : hol P.D) :
    Oka.st A.ring P.W x hx (P.q a) =
      projAt P x hx (centered (Spot P x hx) a) := by
  simp only [projAt,RingHom.comp_apply,centered,translate_cancel]
  exact P.germs a _ (extend_hol a) (extend_eq a.val) ⟨x,hx⟩

lemma lift_add (a b : Inputs P) : P.lift (a+b) = P.lift a + P.lift b := by
  have h (j) : P.q ((a+b) j) = P.q (a j) + P.q (b j) := by
    apply section_ext A.ring
    intro x hx
    change Oka.st A.ring _ _ hx (P.q (a j + b j)) = Oka.st A.ring _ _ hx _
    rw [map_add,germ_q,germ_q,germ_q]
    simp only [centered,germOf_add,map_add]
  unfold Patch.lift
  simp only [h,add_smul,Finset.sum_add_distrib]

lemma lift_smul (c : ℂ) (a : Inputs P) :
    P.lift (c • a) = A.scalar P.W c • P.lift a := by
  have h (j) : P.q ((c • a) j) = A.scalar P.W c * P.q (a j) := by
    apply section_ext A.ring
    intro x hx
    change Oka.st A.ring _ _ hx (P.q (c • a j)) = Oka.st A.ring _ _ hx _
    rw [map_mul,germ_q,germ_q]
    simp only [centered,germOf_smul,map_mul]
    congr 1
    refine (P.e.constants ⟨x,P.sub hx⟩ c _ rfl).trans ?_
    rw [← A.natural (homOfLE P.sub) c]
    exact (germ_res_apply _ _ _ hx _).symm
  unfold Patch.lift
  simp only [h,mul_smul,Finset.smul_sum]

abbrev realize : Inputs P → Sections F P.W := P.lift

lemma rowOpen : @IsOpenMap _ _ inferInstance P.space (realize P) := by
  intro S hS
  change IsOpen (realize P ⁻¹' (realize P '' S))
  apply isOpen_iff_forall_mem_open.mpr
  rintro a ⟨b,hb,e⟩
  have ez : realize P (a-b) = 0 := by
    apply add_right_cancel (b := realize P b)
    rw [zero_add,← lift_add]
    exact (congrArg (realize P) (sub_add_cancel a b)).trans e.symm
  refine ⟨(· + (a-b)) '' S,?_,isOpenMap_add_right _ _ hS,b,hb,by abel_nf⟩
  rintro _ ⟨c,hc,rfl⟩
  exact ⟨c,hc,by unfold realize at ez ⊢; rw [lift_add,ez,add_zero]⟩

end FourVolumes.AN05.Density

namespace FourVolumes.AN05.Density
open SectionTopology SpaceCharts GermSeries TopCat.Presheaf CategoryTheory Opposite
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false
variable {X : TopCat.{0}} {A : ComplexSpace X} {F : Modules A.ring}
variable (P Q : Patch A F) {x : X}

abbrev St {R : Rings X} (M : Modules R) (x : X) := ↥(TopCat.Presheaf.stalk M.val.presheaf x)
abbrev stM {R : Rings X} (M : Modules R) (V : Opens X) (x : X) (h : x ∈ V) :
    Sections M V →+ St M x := (germ M.val.presheaf V x h).hom

lemma st_restrict {U V : Opens X} (l : V ≤ U) (h : x ∈ V) (a : Sections F U) :
    stM F V x h (restrict F l a) = stM F U x (l h) a :=
  germ_res_apply F.val.presheaf (homOfLE l) x h a

lemma st_finite (hx : x ∈ P.W) : Module.Finite (analyticStalk A.ring x) (St F x) := by
  let L := Fintype.linearCombination (analyticStalk A.ring x) (fun i => stM F P.W x hx (P.row i))
  apply Module.Finite.of_surjective L
  intro b
  obtain ⟨V,v,hv,s,rfl⟩ := exists_le_germ_eq F.val.presheaf b hx
  obtain ⟨U,l,hu,c,e⟩ := P.gen V v s x hv
  refine ⟨fun j => Oka.st A.ring U x hu (c j),?_⟩
  change _ = stM F V x hv s
  rw [← st_restrict l hu,← e]
  change (∑ i, Oka.st A.ring U x hu (c i) • stM F P.W x hx (P.row i)) =
    stM F U x hu (∑ i, c i • restrict F (l.trans v) (P.row i))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (F.val.germ_ringCat_smul x U hu _ _).trans
    (congrArg (Oka.st A.ring U x hu (c i) • ·) (st_restrict (l.trans v) hu (P.row i))) |>.symm

abbrev commStalk (hx : x ∈ P.W) : CommRing (analyticStalk A.ring x) :=
  { (inferInstance : Ring (analyticStalk A.ring x)) with
    mul_comm := by
      intro a b
      obtain ⟨u,rfl⟩ := proj_surj P x hx a
      obtain ⟨v,rfl⟩ := proj_surj P x hx b
      rw [← map_mul,← map_mul,mul_comm] }

lemma st_small (hy : x ∈ Q.W)
    (hx : x ∈ P.W) (k : ℕ) (a : Inputs P) (ha : rowJets P x hx k a = 0) :
    letI := commStalk Q hy
    letI := A.localRing x
    stM F P.W x hx (realize P a) ∈
      IsLocalRing.maximalIdeal (analyticStalk A.ring x) ^ k •
        (⊤ : Submodule (analyticStalk A.ring x) (St F x)) := by
  let _ := commStalk Q hy
  let _ := A.localRing x
  let p := projAt P x hx
  have _ := IsLocalHom.of_surjective p (proj_surj P x hx)
  let I := IsLocalRing.maximalIdeal (analyticStalk A.ring x)
  have le : IsLocalRing.maximalIdeal (Rn P.dim) ≤ I.comap p :=
    fun r h => map_nonunit p r h
  unfold realize Patch.lift
  rw [map_sum]
  apply Submodule.sum_mem
  intro i _
  have h : p (centered (Spot P x hx) (a i)) ∈ I ^ k :=
    Ideal.le_comap_pow p k (Ideal.pow_right_mono le k (jets_small (Spot P x hx) k (a i) (congrFun ha i)))
  unfold p at h
  rw [← germ_q] at h
  have hs := F.val.germ_ringCat_smul x P.W hx (P.q (a i)) (P.row i)
  unfold stM
  erw [hs]
  exact Submodule.smul_mem_smul h Submodule.mem_top

def equalAt (x : X) (h : x ∈ P.W) (j : x ∈ Q.W) : Submodule ℂ (Inputs P × Inputs Q) where
  carrier := {a | stM F P.W x h (realize P a.1) = stM F Q.W x j (realize Q a.2)}
  zero_mem' := by
    have hz (C : Patch A F) : realize C 0 = 0 := by
      have H := lift_add C 0 0
      rw [zero_add] at H
      exact (add_left_cancel (H.symm.trans (add_zero _).symm))
    change stM F _ x h (realize P 0) = stM F _ x j (realize Q 0)
    rw [hz,hz,map_zero,map_zero]
  add_mem' := by
    intro a b ha hb
    change stM F _ x h (P.lift (a.1+b.1)) = stM F _ x j (Q.lift (a.2+b.2))
    rw [lift_add,lift_add,map_add,map_add]
    exact congrArg₂ (· + ·) ha hb
  smul_mem' := by
    intro c a ha
    have sc (C : Patch A F) (l : x ∈ C.W) (v : Inputs C) :
        stM F C.W x l (C.lift (c • v)) = globalGerm A (A.scalar ⊤ c) x •
          stM F C.W x l (C.lift v) := by
      rw [lift_smul]
      refine (F.val.germ_ringCat_smul x C.W l _ _).trans ?_
      rw [← A.natural (homOfLE (show C.W ≤ ⊤ from le_top)) c,germ_res_apply]
      rfl
    change stM F _ x h (P.lift (c • a.1)) = stM F _ x j (Q.lift (c • a.2))
    rw [sc,sc]
    exact congrArg (globalGerm A (A.scalar ⊤ c) x • ·) ha

open private ClosedGerms.finiteJet from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_CLOSED_GERMS

/-- The overlap condition is detected by finite jets via Krull intersection. -/
lemma equalAt_closed (h : x ∈ P.W) (j : x ∈ Q.W) :
    IsClosed (equalAt P Q x h j : Set (Inputs P × Inputs Q)) := by
  let _ (k : ℕ) := ClosedGerms.finiteJet P.dim k
  let _ (k : ℕ) := ClosedGerms.finiteJet Q.dim k
  let J := fun k => (rowJets P x h k).prodMap (rowJets Q x j k)
  refine projected_closed (E := Inputs P × Inputs Q) (T := fun k => (Fin P.rank → JetIndex P.dim k → ℂ) × (Fin Q.rank → JetIndex Q.dim k → ℂ)) (equalAt P Q x h j) J ?_ ?_
  · intro k
    exact (rowJets_cont P x h k).prodMap (rowJets_cont Q x j k)
  intro a H
  let _ := commStalk P h
  let _ := A.localRing x
  let _ := (isNoetherianRing_iff_ideal_fg (Rn P.dim)).2 (germNoetherian P.dim)
  let _ := isNoetherianRing_of_surjective _ _ (projAt P x h) (proj_surj P x h)
  let _ := st_finite P h
  change stM F P.W x h (realize P a.1) = stM F Q.W x j (realize Q a.2)
  apply sub_eq_zero.mp
  rw [← Submodule.mem_bot (R := analyticStalk A.ring x),
    ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top]
  apply (Submodule.mem_iInf _).mpr
  intro k
  obtain ⟨b,hb,e⟩ := H k
  have u := st_small P P h h k (a.1 - b.1) (congrArg Prod.fst e)
  have v := st_small Q P h j k (a.2 - b.2) (congrArg Prod.snd e)
  have sub (C : Patch A F) (a b : Inputs C) : realize C (a-b) = realize C a - realize C b := by
    apply eq_sub_iff_add_eq.mpr
    unfold realize
    rw [← lift_add]
    exact congrArg (realize C) (sub_add_cancel a b)
  change stM F _ x h (realize P b.1) = stM F _ x j (realize Q b.2) at hb
  rw [sub,map_sub,hb] at u
  rw [sub,map_sub] at v
  rw [← sub_sub_sub_cancel_right _ _ (stM F _ x j (realize Q b.2))]
  exact Submodule.sub_mem _ u v

end FourVolumes.AN05.Density

namespace FourVolumes.AN05.Density
open SectionTopology TopCat.Presheaf CategoryTheory Opposite
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] localCompact holComplete
variable {X : TopCat.{0}} {A : ComplexSpace X} {F : Modules A.ring} {U : Opens X}
  (S : Set (On A F U)) (P : On A F U)

abbrev Fam := ∀ i : S, Inputs i.val.val

def Good : Submodule ℂ (Fam S) where
  carrier := {a | ∀ (i j : S) (x : X) (h : x ∈ i.val.val.W) (k : x ∈ j.val.val.W),
    (a i,a j) ∈ equalAt i.val.val j.val.val x h k}
  zero_mem' := fun _ _ _ _ _ => Submodule.zero_mem _
  add_mem' := fun {_ _} ha hb i j x h k => Submodule.add_mem _ (ha i j x h k) (hb i j x h k)
  smul_mem' := fun c _ ha i j x h k => Submodule.smul_mem _ c (ha i j x h k)

lemma good_closed : IsClosed (Good S : Set (Fam S)) := by
  unfold Good
  change IsClosed {a : Fam S | ∀ (i j : S) (x : X) (h : x ∈ i.val.val.W) (k : x ∈ j.val.val.W),
    (a i,a j) ∈ equalAt i.val.val j.val.val x h k}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun x =>
    isClosed_iInter fun h => isClosed_iInter fun k =>
      (equalAt_closed i.val.val j.val.val h k).preimage ((continuous_apply i).prodMk (continuous_apply j))


def Graph : Submodule ℂ (Good S × Inputs P.val) where
  carrier := {a | ∀ (i : S) (x : X) (h : x ∈ i.val.val.W) (k : x ∈ P.val.W),
    (a.1.val i,a.2) ∈ equalAt i.val.val P.val x h k}
  zero_mem' := fun _ _ _ _ => Submodule.zero_mem _
  add_mem' := fun {_ _} ha hb i x h k => Submodule.add_mem _ (ha i x h k) (hb i x h k)
  smul_mem' := fun c _ ha i x h k => Submodule.smul_mem _ c (ha i x h k)

lemma graph_closed : IsClosed (Graph S P : Set (Good S × Inputs P.val)) := by
  change IsClosed {a : Good S × Inputs P.val | ∀ (i : S) (x : X) (h : x ∈ i.val.val.W) (k : x ∈ P.val.W),
    (a.1.val i,a.2) ∈ equalAt i.val.val P.val x h k}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun x =>
    isClosed_iInter fun h => isClosed_iInter fun k =>
      (equalAt_closed i.val.val P.val h k).preimage
        (((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)

def forgetPatch : Graph S P →ₗ[ℂ] Good S :=
  (LinearMap.fst ℂ _ _).comp (Graph S P).subtype

lemma glueGood (cover : Covers A F U S) (a : Good S) :
    ∃ s : Sections F U, ∀ i : S, restrict F i.val.property s = realize i.val.val (a.val i) := by
  let W := fun i : S => i.val.val.W
  let v := fun i : S => realize i.val.val (a.val i)
  have comp : IsCompatible (underlying F).obj W v := by
    intro i j
    apply section_ext (underlying F)
    intro x hx
    rw [germ_res_apply,germ_res_apply]
    exact a.property i j x hx.1 hx.2
  obtain ⟨s,h,_⟩ := TopCat.Sheaf.existsUnique_gluing' (underlying F) W U
    (fun i => homOfLE i.val.property) (by
      intro x hx
      obtain ⟨i,hi,k⟩ := cover x hx
      exact Opens.mem_iSup.mpr ⟨⟨i,hi⟩,k⟩) v comp
  exact ⟨s,h⟩

lemma fspaceOfComplete (E : Type) [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [MetrizableSpace E] [CompleteSpace E] :
    ExpandedFA.P1.FSpace ℂ E := by
  refine ⟨inferInstance,inferInstance,inferInstance,?_⟩
  unfold ExpandedFA.P1.TranslationComplete
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  infer_instance

lemma openGraphProjection {E B : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [MetrizableSpace E] [CompleteSpace E]
    [AddCommGroup B] [Module ℂ B] [UniformSpace B] [IsUniformAddGroup B]
    [ContinuousSMul ℂ B] [MetrizableSpace B] [CompleteSpace B]
    (N : Submodule ℂ E) (M : Submodule ℂ (N × B))
    (hn : IsClosed (N : Set E)) (hm : IsClosed (M : Set (N × B)))
    (sur : Function.Surjective (fun a : M => a.val.1)) :
    IsOpenMap (fun a : M => a.val.1) := by
  let _ : MetrizableSpace N := MetrizableSpace.subtype (N : Set E)
  let _ : MetrizableSpace M := MetrizableSpace.subtype (M : Set (N × B))
  let _ : IsUniformAddGroup N := N.toAddSubgroup.isUniformAddGroup
  let _ : IsUniformAddGroup M := M.toAddSubgroup.isUniformAddGroup
  let := hn.completeSpace_coe
  let := hm.completeSpace_coe
  exact ExpandedFA.P1.FspaceOpenMapping.open_mapping ℂ M N (fspaceOfComplete _)
    (fspaceOfComplete _) ((LinearMap.fst ℂ _ _).comp M.subtype)
    (continuous_fst.comp continuous_subtype_val) sur


end FourVolumes.AN05.Density

namespace FourVolumes.AN05.Density
open SectionTopology TopCat.Presheaf CategoryTheory Opposite
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] localCompact holComplete
variable {X : TopCat.{0}} {A : ComplexSpace X} {F : Modules A.ring} {U : Opens X}
  (S : Set (On A F U)) (P : On A F U)
open scoped Uniformity
local instance holMetric {n : ℕ} {D : Opens (Cn n)} : MetrizableSpace (hol D) :=
  MetrizableSpace.subtype (hol D : Set C(↥D,ℂ))

lemma uniformOnMaps (Y : Type) [TopologicalSpace Y] : IsUniformAddGroup C(Y,ℂ) := by
  constructor
  let B := (Metric.uniformity_basis_dist (α := ℂ)).compactConvergenceUniformity (α := Y)
  apply B.tendsto_right_iff.mpr
  rintro ⟨K,r⟩ ⟨hK,hr⟩
  have H : {fg : C(Y,ℂ) × C(Y,ℂ) | ∀ x ∈ K, dist (fg.1 x) (fg.2 x) < r/2} ∈ 𝓤 C(Y,ℂ) :=
    B.mem_of_mem (i := (K,r/2)) ⟨hK,half_pos hr⟩
  have a := (uniformContinuous_fst (α := C(Y,ℂ)) (β := C(Y,ℂ))).eventually (eventually_mem_set.mpr H)
  have b := (uniformContinuous_snd (α := C(Y,ℂ)) (β := C(Y,ℂ))).eventually (eventually_mem_set.mpr H)
  filter_upwards [a,b] with p u v
  intro x hx
  change dist (p.1.1 x - p.1.2 x) (p.2.1 x - p.2.2 x) < r
  rw [dist_eq_norm,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans_lt (by rw [← dist_eq_norm,← dist_eq_norm]; exact (add_lt_add (u x hx) (v x hx)).trans_eq (add_halves r))
local instance holUniform {n : ℕ} {D : Opens (Cn n)} : IsUniformAddGroup (hol D) :=
  let _ := uniformOnMaps (↥D)
  (hol D).toAddSubgroup.isUniformAddGroup

/-- Forgetting one extra chart gives an open map if all compatible families extend. -/
lemma openForget [Countable S] (sur : Function.Surjective (forgetPatch S P)) :
    IsOpenMap (forgetPatch S P) :=
  let _ : (𝓤 (Fam S)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let _ : MetrizableSpace (Fam S) := inferInstance
  openGraphProjection (E := Fam S) (B := Inputs P.val) (Good S) (Graph S P)
    (good_closed S) (graph_closed S P) sur

end FourVolumes.AN05.Density

namespace FourVolumes.AN05.Density
open SectionTopology TopCat.Presheaf CategoryTheory Opposite
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] localCompact holComplete
variable {X : TopCat.{0}} {A : ComplexSpace X} {F : Modules A.ring} {U : Opens X}
  (S : Set (On A F U)) (P : On A F U)
def PatchLifts : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X) (F : Modules A.ring), coherent F →
    ∀ P : Patch A F, Function.Surjective P.lift

def Fits (s : Sections F U) (a : Fam S) : Prop :=
  ∀ i : S, realize i.val.val (a i) = restrict F i.val.property s

lemma fits_good {s : Sections F U} {a : Fam S} (e : Fits S s a) : a ∈ Good S := by
  intro i j x h k
  change stM F _ x h (realize i.val.val (a i)) = stM F _ x k (realize j.val.val (a j))
  rw [e i,e j,st_restrict,st_restrict]

lemma graph_iff (cover : Covers A F U S) {s : Sections F U} {a : Good S}
    (e : Fits S s a.val) (b : Inputs P.val) :
    (a,b) ∈ Graph S P ↔ realize P.val b = restrict F P.property s := by
  constructor
  · intro H
    apply section_ext (underlying F)
    intro x k
    obtain ⟨i,hi,h⟩ := cover x (P.property k)
    have E := H ⟨i,hi⟩ x h k
    change stM F _ x h (realize i.val (a.val ⟨i,hi⟩)) = stM F _ x k (realize P.val b) at E
    rw [e ⟨i,hi⟩,st_restrict] at E
    exact E.symm.trans (st_restrict P.property k s).symm
  · intro H i x h k
    change stM F _ x h (realize i.val.val (a.val i)) = stM F _ x k (realize P.val b)
    rw [e i,H,st_restrict,st_restrict]

lemma surForget (cover : Covers A F U S) (sur : Function.Surjective (realize P.val)) :
    Function.Surjective (forgetPatch S P) := by
  intro a
  obtain ⟨s,h⟩ := glueGood S cover a
  obtain ⟨b,hb⟩ := sur (restrict F P.property s)
  exact ⟨⟨(a,b),(graph_iff S P cover (a := a) (s := s) (fun i => (h i).symm) b).mpr hb⟩,rfl⟩

lemma patchOpen [Countable S] (cover : Covers A F U S) (sur : Function.Surjective (realize P.val))
    (O : Set (Sections F P.val.W)) (ho : @IsOpen _ P.val.space O) :
    ∃ W : Set (Fam S), IsOpen W ∧ ∀ s a, Fits S s a →
      (a ∈ W ↔ restrict F P.property s ∈ O) := by
  have h : IsOpen (realize P.val ⁻¹' O) := ho
  let V := {p : Graph S P | realize P.val p.val.2 ∈ O}
  have hv : IsOpen V := h.preimage (continuous_snd.comp continuous_subtype_val)
  obtain ⟨W,w,e⟩ := isOpen_induced_iff.mp (openForget S P (surForget S P cover sur) V hv)
  refine ⟨W,w,?_⟩
  intro s a ha
  let b : Good S := ⟨a,fits_good S ha⟩
  change b ∈ Subtype.val ⁻¹' W ↔ _
  rw [e]
  constructor
  · rintro ⟨p,hp,hp'⟩
    have g : (b,p.val.2) ∈ Graph S P := hp' ▸ (show (forgetPatch S P p,p.val.2) ∈ Graph S P from p.property)
    rw [← (graph_iff S P cover (a := b) (s := s) ha _).mp g]
    exact hp
  · intro H
    obtain ⟨c,hc⟩ := sur (restrict F P.property s)
    exact ⟨⟨(b,c),(graph_iff S P cover (a := b) (s := s) ha _).mpr hc⟩,
      show realize P.val c ∈ O from hc.symm ▸ H,rfl⟩

lemma descentOpen {I Z : Type} {B C : I → Type}
    [∀ i, TopologicalSpace (B i)] [∀ i, TopologicalSpace (C i)]
    (r : ∀ i, Z → C i) (L : ∀ i, B i → C i)
    (op : ∀ i, IsOpenMap (L i)) (sur : ∀ i, Function.Surjective (L i))
    (V : Set Z) (W : Set (∀ i, B i)) (w : IsOpen W)
    (e : ∀ z (a : ∀ i, B i), (∀ i, L i (a i) = r i z) → (a ∈ W ↔ z ∈ V)) :
    @IsOpen Z (⨅ i, induced (r i) inferInstance) V := by
  let : TopologicalSpace Z := ⨅ i, induced (r i) inferInstance
  let R : Z → ∀ i, C i := fun z i => r i z
  have cr : Continuous R := continuous_pi fun i => continuous_iff_le_induced.mpr
    (iInf_le (fun j => induced (r j) inferInstance) i)
  have H : V = R ⁻¹' (Pi.map L '' W) := by
    ext z
    constructor
    · intro hz
      choose a ha using fun i => sur i (r i z)
      exact ⟨a,(e z a ha).mpr hz,funext ha⟩
    · rintro ⟨a,ha,h⟩
      exact (e z a (fun i => congrFun h i)).mp ha
  rw [H]
  exact (IsOpenMap.piMap op (Eventually.of_forall sur) W w).preimage cr

/-- Descend from the product of coefficient spaces to the prescribed patch topologies. -/
lemma cover_induces [Countable S] (cover : Covers A F U S)
    (sur : ∀ Q : Patch A F, Function.Surjective (realize Q)) :
    canonical A F U = ⨅ i : S, test A F U i.val := by
  unfold canonical
  refine le_antisymm (le_iInf fun i => iInf_le (test A F U) i.val) (le_iInf fun Q => ?_)
  intro V hV
  obtain ⟨O,ho,rfl⟩ := @isOpen_induced_iff _ _ Q.val.space V (restrict F Q.property) |>.mp hV
  obtain ⟨W,w,e⟩ := patchOpen S Q cover (sur Q.val) O ho
  exact @descentOpen S (Sections F U) (fun i => Inputs i.val.val)
    (fun i => Sections F i.val.val.W) (fun _ => inferInstance) (fun i => i.val.val.space)
    (fun i => restrict F i.val.property) (fun i => realize i.val.val)
    (fun i => rowOpen i.val.val) (fun i => sur i.val.val) _ W w e
def CoverEquality : Prop :=
  ∀ {X : TopCat.{0}} [SecondCountableTopology X] (A : ComplexSpace X)
    (F : Modules A.ring), coherent F → ∀ U : Opens X,
    ∀ S : Set (On A F U), S.Countable → Covers A F U S →
      canonical A F U = ⨅ P : S, test A F U P.val

lemma cover_of_lifts (lift : PatchLifts) : CoverEquality := by
  intro X _ A F hc U S count cover
  let _ := count.to_subtype
  exact cover_induces S cover (lift A F hc)

end FourVolumes.AN05.Density


open TopologicalSpace Topology Filter Set
namespace FourVolumes.AN05.Density
open PolyhedronLift SectionTopology GlobalApprox Operations
set_option maxHeartbeats 800000

variable {X Y : TopCat.{0}} {A : ComplexSpace X} {F : Modules A.ring}
  {B : ComplexSpace Y} {G : Modules B.ring} {s t : PolyhedralStage A}

def unitRadius (n : ℕ) : Polyradius n := ⟨fun _ => 1, fun _ => zero_lt_one⟩

def traceOpen (t : PolyhedralStage A) (D : Domain B t.n) (V : Opens Y) : Opens X :=
  ⟨t.W ∩ tupleValue A t.F ⁻¹' (D.e '' (V : Set Y)), by
    obtain ⟨f,hf,he,_⟩ := t.embedding
    have ho := D.emb.isOpenMap _ V.isOpen
    have eq : t.W ∩ tupleValue A t.F ⁻¹' (D.e '' (V : Set Y)) =
        Subtype.val '' ((fun x : t.W => (f x).val) ⁻¹' (D.e '' (V : Set Y))) := by
      ext x
      constructor
      · rintro ⟨hx,h⟩
        exact ⟨⟨x,hx⟩,show (f ⟨x,hx⟩).val ∈ D.e '' (V : Set Y) by rw [hf]; exact h,rfl⟩
      · rintro ⟨x,h,rfl⟩
        exact ⟨x.property,by change (f x).val ∈ D.e '' (V : Set Y) at h; rwa [hf] at h⟩
    rw [eq]
    exact t.openW.isOpenMap_subtype_val _ (ho.preimage (continuous_subtype_val.comp he.continuous))⟩

lemma trace_mono (D : Domain B t.n) {V W : Opens Y} (h : V ≤ W) :
    traceOpen t D V ≤ traceOpen t D W :=
  fun _ hx => ⟨hx.1, image_mono (show (V : Set Y) ⊆ W from h) hx.2⟩

/-- Identification of direct image sections with sections on the trace. -/
structure Comparison (F : Modules A.ring) (t : PolyhedralStage A)
    (D : Domain B t.n) (G : Modules B.ring) where
  disk : range D.e = polydisc 0 (unitRadius t.n)
  coh : coherent G
  sections : ∀ V, Sections G V ≃ Sections F (traceOpen t D V)
  natural : ∀ {V W} (h : V ≤ W) z, sections V (restrict G h z) =
    restrict F (trace_mono D h) (sections W z)
  cont : ∀ V, Continuous[canonical B G V, canonical A F (traceOpen t D V)] (sections V)

lemma trace_top {D : Domain B t.n} (C : Comparison F t D G) :
    traceOpen t D ⊤ = stageOpen t := by
  obtain ⟨f,hf,_⟩ := t.embedding
  apply le_antisymm (fun _ hx => hx.1)
  intro x hx
  refine ⟨hx,?_⟩
  have h : tupleValue A t.F x ∈ range D.e := by
    rw [C.disk, ← hf ⟨x,hx⟩]
    intro i
    simpa [unitRadius] using (f ⟨x,hx⟩).property i
  obtain ⟨y,hy⟩ := h
  exact ⟨y,trivial,hy⟩

/-- Cover independence in the form needed for finite neighborhood tests. -/
def CompactTests (A : ComplexSpace X) (F : Modules A.ring) (U : Opens X) : Prop :=
  ∃ S : Set (On A F U), (∀ p ∈ S, IsCompact (closure (p.val.W : Set X)) ∧
    closure (p.val.W : Set X) ⊆ U) ∧
    canonical A F U = ⨅ p : S, test A F U p.val

lemma finite_control {U : Opens X} (tests : CompactTests A F U)
    (x : Sections F U) (N : Set (Sections F U)) (hn : N ∈ @nhds _ (canonical A F U) x) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧ ∀ V : Opens X, K ⊆ V →
      ∀ y : Sections F V, restrict F (inf_le_left : V ⊓ U ≤ V) y = restrict F inf_le_right x →
      ∃ M ∈ @nhds _ (canonical A F V) y, ∀ z ∈ M, ∀ w : Sections F U,
        restrict F (inf_le_left : V ⊓ U ≤ V) z = restrict F inf_le_right w → w ∈ N := by
  obtain ⟨S,hS,eq⟩ := tests
  rw [eq,nhds_iInf,mem_iInf_finite] at hn
  obtain ⟨I,hI⟩ := hn
  obtain ⟨p,hp,rfl⟩ := mem_iInf_finset.mp hI
  refine ⟨⋃ i ∈ I, closure (i.val.val.W : Set X),
    I.isCompact_biUnion (fun i _ => (hS i.val i.property).1),
    iUnion₂_subset fun i _ => (hS i.val i.property).2,?_⟩
  intro V hV y hy
  have h : ∀ i ∈ I, ∃ M ∈ @nhds _ (canonical A F V) y, ∀ z ∈ M, ∀ w : Sections F U,
      restrict F (inf_le_left : V ⊓ U ≤ V) z = restrict F inf_le_right w → w ∈ p i := by
    intro i hi
    let P := i.val.val
    have hv : P.W ≤ V := fun _ hx => hV (mem_iUnion₂.mpr ⟨i,hi,subset_closure hx⟩)
    have hu : P.W ≤ U := i.val.property
    have agree : ∀ z : Sections F V, ∀ w : Sections F U,
        restrict F (inf_le_left : V ⊓ U ≤ V) z = restrict F inf_le_right w →
        restrict F hv z = restrict F hu w := by
      intro z w e
      simpa only [rr] using congrArg (restrict F (le_inf hv hu)) e
    let _ := P.space
    let _ := canonical A F V
    obtain ⟨L,hL,sub⟩ := (mem_nhds_induced (restrict F hu) x (p i)).mp (hp i hi)
    have c : Continuous[canonical A F V, P.space] (restrict F hv) :=
      continuous_iff_le_induced.mpr (iInf_le (test A F V) ⟨P,hv⟩)
    rw [← agree y x hy] at hL
    refine ⟨_,c.continuousAt.preimage_mem_nhds hL,?_⟩
    intro z hz w e
    apply sub
    change restrict F hu w ∈ L
    rwa [← agree z w e]
  choose! M hM hm using h
  refine ⟨⋂ i ∈ I, M i,biInter_mem I.finite_toSet |>.mpr hM,?_⟩
  intro z hz w e
  exact mem_iInter₂.mpr fun i hi => hm i hi z (mem_iInter₂.mp hz i hi) w e

lemma image_cut {D : Domain B t.n} (C : Comparison F t D G)
    (U : Set (Cn t.n)) (hU : ∀ z ∈ U, ∀ j, ‖z j‖ < 1) :
    D.e '' (D.e ⁻¹' U) = U := by
  rw [image_preimage_eq_inter_range,C.disk]
  exact inter_eq_left.mpr fun z hz j => by simpa [unitRadius] using hU z hz j

theorem dense_of_comparison (approx : GlobalApprox.statement) (lift : PolyhedronLift.liftType.{0})
    (h : s.Extends t) (hc : coherent F) (tests : CompactTests A F (stageOpen s))
    {D : Domain B t.n} (C : Comparison F t D G) :
    let i : stageOpen s ≤ stageOpen t := fun _ hx => h.1 (subset_closure hx)
    letI := canonical A F (stageOpen s)
    DenseRange (restrict F i) := by
  intro i
  let _ := canonical A F (stageOpen s)
  intro x
  apply mem_closure_iff_nhds.mpr
  intro N hn
  obtain ⟨K,hK,ks,ctrl⟩ := finite_control tests x N hn
  obtain ⟨_,_,_,r₀,r,U,P,_,_,_,hr,_,hk,_,hu,hu1,hp,_,_,_,_,ext⟩ :=
    lift A s t h F hc K hK ks
  let V : Opens Y := ⟨D.e ⁻¹' U,U.isOpen.preimage D.emb.continuous⟩
  have ep : P = traceOpen t D V := by
    apply SetLike.coe_injective
    exact hp.trans (congrArg (fun S => t.W ∩ tupleValue A t.F ⁻¹' S) (image_cut C U hu1).symm)
  subst P
  obtain ⟨y,hy,_⟩ := ext x
  obtain ⟨b,rfl⟩ := (C.sections V).surjective y
  let W := region D 0 r
  have wv : W ≤ V := fun _ hw => hu (fun j => (hw j).le)
  have kw : K ⊆ (traceOpen t D W : Set X) := by
    intro z hz
    refine ⟨i (ks hz),?_⟩
    change tupleValue A t.F z ∈ D.e '' (D.e ⁻¹' polydisc 0 r)
    rw [image_cut C _ (fun a ha => hu1 a (hu (fun j => (ha j).le)))]
    exact hk ⟨z,hz,rfl⟩
  have agree : restrict F (inf_le_left : traceOpen t D W ⊓ stageOpen s ≤ traceOpen t D W)
      (C.sections W (restrict G wv b)) = restrict F inf_le_right x := by
    rw [C.natural,rr]
    simpa only [rr] using congrArg (restrict F (inf_le_inf_right (stageOpen s)
      (trace_mono (t := t) D wv))) hy
  obtain ⟨M,hm,control⟩ := ctrl _ kw _ agree
  let _ := canonical B G W
  let _ := canonical A F (traceOpen t D W)
  have nh : (C.sections W) ⁻¹' M ∈ 𝓝 (restrict G wv b) :=
    (C.cont W).continuousAt.preimage_mem_nhds hm
  obtain ⟨g,_,_,_,_,hg,_⟩ := approx B D G C.coh 0 (unitRadius t.n) r C.disk
    (fun j => lt_of_le_of_lt (hr j).1 (hr j).2) V (fun _ hx => hu hx) b
    _ nh (fun _ => univ) (fun _ => univ_mem)
  let a := restrict F (trace_top C).ge (C.sections ⊤ g)
  refine ⟨restrict F i a,control _ hg _ ?_,a,rfl⟩
  unfold a
  rw [C.natural,rr,rr,rr]

lemma patch_basis [SecondCountableTopology X] (matching : CoverEquality)
    (hc : coherent F) (U : Opens X) (Good : On A F U → Prop)
    (cover : ∀ x ∈ U, ∃ P : On A F U, Good P ∧ x ∈ P.val.W) :
    ∃ S : Set (On A F U), (∀ p ∈ S, Good p) ∧
      canonical A F U = ⨅ p : S, test A F U p.val := by
  obtain ⟨S,sub,count,eq⟩ := isOpen_biUnion_countable {P | Good P}
    (fun P => (P.val.W : Set X)) (fun P _ => P.val.W.isOpen)
  refine ⟨S,fun _ hp => sub hp,matching A F hc U S count ?_⟩
  intro x hx
  have hxS : x ∈ ⋃ i ∈ S, (i.val.W : Set X) := by
    rw [eq]
    obtain ⟨P,hP,hxP⟩ := cover x hx
    exact mem_iUnion₂.mpr ⟨P,hP,hxP⟩
  obtain ⟨P,hP,hxP⟩ := mem_iUnion₂.mp hxS
  exact ⟨P,hP,hxP⟩

/-- Test the map on a covering family by lifting the composite on coefficients. -/
def LocalTest {U : Opens X} {V : Opens Y} (T : Sections G V → Sections F U)
    (P : On A F U) : Prop :=
  ∃ Q : On B G V, ∃ L : Sections G Q.val.W → Sections F P.val.W,
    (∀ z, restrict F P.property (T z) = L (restrict G Q.property z)) ∧
    ∃ b : (Fin Q.val.rank → Coeff Q.val.D) → (Fin P.val.rank → Coeff P.val.D),
      Continuous b ∧ ∀ a, L (Q.val.lift a) = P.val.lift (b a)

lemma continuous_of_local [SecondCountableTopology X] (matching : CoverEquality)
    (hc : coherent F) {U : Opens X} {V : Opens Y} (T : Sections G V → Sections F U)
    (cover : ∀ x ∈ U, ∃ P : On A F U, LocalTest (B := B) T P ∧ x ∈ P.val.W) :
    Continuous[canonical B G V, canonical A F U] T := by
  obtain ⟨S,hS,e⟩ := patch_basis matching hc U (LocalTest (B := B) T) cover
  rw [e,continuous_iInf_rng]
  intro p
  obtain ⟨Q,L,hL,b,hb,h⟩ := hS p.val p.property
  let _ := canonical B G V
  let _ := Q.val.space
  let _ := p.val.val.space
  have cl : Continuous[Q.val.space,p.val.val.space] L := by
    apply continuous_coinduced_dom.mpr
    rw [show L ∘ Q.val.lift = p.val.val.lift ∘ b from funext h]
    exact continuous_coinduced_rng.comp hb
  apply continuous_induced_rng.mpr
  rw [show restrict F p.val.property ∘ T = L ∘ restrict G Q.property from funext hL]
  exact cl.comp (continuous_iff_le_induced.mpr (iInf_le (test B G V) Q))

/-- Local data required from the coherent direct image, before passing to topologies. -/
structure Presentation (F : Modules A.ring) (t : PolyhedralStage A)
    (D : Domain B t.n) (G : Modules B.ring) where
  disk : range D.e = polydisc 0 (unitRadius t.n)
  coh : coherent G
  sections : ∀ V, Sections G V ≃ Sections F (traceOpen t D V)
  natural : ∀ {V W} (h : V ≤ W) z, sections V (restrict G h z) =
    restrict F (trace_mono D h) (sections W z)
  localTest : ∀ V, ∀ x ∈ traceOpen t D V, ∃ P : On A F (traceOpen t D V),
    LocalTest (B := B) (sections V) P ∧ x ∈ P.val.W

def Presentation.comparison [SecondCountableTopology X] (matching : CoverEquality)
    (hc : coherent F) {D : Domain B t.n} (C : Presentation F t D G) : Comparison F t D G where
  disk := C.disk
  coh := C.coh
  sections := C.sections
  natural := C.natural
  cont V := continuous_of_local matching hc _ (C.localTest V)

lemma trace_exists {D : Domain B t.n} (C : Comparison F t D G)
    (U : Opens X) (hu : U ≤ stageOpen t) : ∃ V, traceOpen t D V = U := by
  obtain ⟨f,hf,he,_⟩ := t.embedding
  have emb := IsEmbedding.subtypeVal.comp he.isEmbedding
  obtain ⟨O,ho,eq⟩ := emb.isInducing.isOpen_iff.mp (U.isOpen.preimage
    (continuous_subtype_val : Continuous (Subtype.val : t.W → X)))
  refine ⟨⟨D.e ⁻¹' O,ho.preimage D.emb.continuous⟩,?_⟩
  have mem (x : t.W) : tupleValue A t.F x.val ∈ O ↔ x.val ∈ U := by
    rw [← hf x]
    exact Set.ext_iff.mp eq x
  apply le_antisymm
  · rintro x ⟨hx,y,hy,ey⟩
    apply (mem ⟨x,hx⟩).mp
    exact ey ▸ (show D.e y ∈ O from hy)
  · intro x hx
    obtain ⟨_,y,_,hy⟩ := (trace_top C).ge (hu hx)
    refine ⟨hu hx,y,?_,hy⟩
    change D.e y ∈ O
    rw [hy]
    exact (mem ⟨x,hu hx⟩).mpr hx

lemma compact_tests [SecondCountableTopology X] [WeaklyLocallyCompactSpace X]
    (matching : CoverEquality) (hc : coherent F) {D : Domain B t.n}
    (C : Presentation F t D G) (U : Opens X) (hu : U ≤ stageOpen t) :
    CompactTests A F U := by
  let _ := A.hausdorff
  apply patch_basis matching hc U
  intro x hx
  obtain ⟨K,hK,hxK,sub⟩ := exists_compact_subset U.isOpen hx
  let L : Opens X := ⟨interior K,isOpen_interior⟩
  have lu : L ≤ U := interior_subset.trans sub
  obtain ⟨V,eq⟩ := trace_exists (C.comparison matching hc) L (lu.trans hu)
  obtain ⟨P,_,hp⟩ := C.localTest V x (eq.ge (show x ∈ L from hxK))
  have pk : (P.val.W : Set X) ⊆ K := fun _ h => interior_subset (eq.le (P.property h))
  have ck := closure_minimal pk hK.isClosed
  exact ⟨⟨P.val,pk.trans sub⟩,⟨hK.of_isClosed_subset isClosed_closure ck,ck.trans sub⟩,hp⟩

theorem reduction (approx : GlobalApprox.statement) (lift : PolyhedronLift.liftType.{0})
    (matching : CoverEquality)
    (push : ∀ {X : TopCat.{0}} (A : ComplexSpace X), IsStein A →
      ∀ (t : PolyhedralStage A) (F : Modules A.ring), coherent F →
      ∃ (Y : TopCat.{0}) (B : ComplexSpace Y) (D : Domain B t.n) (G : Modules B.ring),
        Nonempty (Presentation F t D G)) : Expected.density := by
  intro X A ha seq exh h F hc j
  let _ := ha.1
  let _ : WeaklyLocallyCompactSpace X := ⟨fun x => by
    obtain ⟨k,hk⟩ := mem_iUnion.mp (exh.symm ▸ (mem_univ x) : x ∈ ⋃ k, (seq k).W)
    exact ⟨_,(seq k).compactW,mem_of_superset ((seq k).openW.mem_nhds hk) subset_closure⟩⟩
  obtain ⟨Y,B,D,G,⟨C⟩⟩ := push A ha (seq (j+1)) F hc
  exact dense_of_comparison approx lift (h j) hc
    (compact_tests matching hc C _ (fun _ hx => (h j).1 (subset_closure hx)))
    (C.comparison matching hc)

end FourVolumes.AN05.Density

namespace FourVolumes.AN05.Density
open SpaceCharts TopCat.Presheaf GlobalApprox
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
variable {X : TopCat.{0}} {n : ℕ}

lemma openDomain [Nonempty X] (e : X → Cn n) (he : IsOpenEmbedding e) :
    ∃ (B : ComplexSpace X) (D : Domain B n), D.e = e ∧
      D.chart.domain = ⊤ ∧ (D.chart.ambient : Set _) = range e := by
  let M := BlockGenerators.atlas e he
  obtain ⟨O⟩ := Manifold.holoRingExists M
  have chart := BlockGenerators.atlasChart e he
  have stalk (x : X) : ∃ E : analyticStalk O.ring x ≃+* germRing (e x),
      ∀ (U : Opens X) (h : x ∈ U) (s : Scalars O.ring U) (g : Cn n → ℂ),
        (∀ y : U, g (e y.val) = O.eval U s y) →
        (E (germ O.ring.obj U x h s)).val = (g : Germ (𝓝 (e x)) ℂ) := by
    obtain ⟨E,hE⟩ := manifoldStalk O (he.toOpenPartialHomeomorph e)
      BlockGenerators.Single.self x trivial
    refine ⟨E,fun U h s g hg => hE U h s g ?_⟩
    exact Eventually.of_forall fun y hy => (hg ⟨y,hy⟩).symm
  choose E hE using stalk
  have const (U : Opens X) (c : ℂ) : ∃ s, O.eval U s = fun _ => c := by
    apply (O.image _ _).mpr
    exact (chart _ _).mpr ⟨fun _ => c,
      (holomorphicIff (he.isOpenMap _ U.isOpen)).mpr (differentiableOn_const _),fun _ => rfl⟩
  choose a ha using const
  let scalar (U : Opens X) : ℂ →+* Scalars O.ring U := {
    toFun := a U
    map_zero' := O.inj U (by rw [ha,map_zero]; rfl)
    map_one' := O.inj U (by rw [ha,map_one]; rfl)
    map_add' := fun c d => O.inj U (by rw [ha,map_add,ha,ha]; rfl)
    map_mul' := fun c d => O.inj U (by rw [ha,map_mul,ha,ha]; rfl) }
  let R : LocalComplexSheaf X := {
    ring := O.ring
    comm := fun U s t => O.inj U (by rw [map_mul,map_mul,mul_comm])
    scalar := scalar
    natural := by
      intro U V i c
      apply O.inj V
      funext x
      change O.eval V (O.ring.obj.map i.op (a U c)) x = O.eval V (a V c) x
      rw [O.res,ha,ha]
    localRing := fun x => by
      let p := (E x).symm.toRingHom.comp (translateGerm 0 (e x))
      let _ := (E x).toRingHom.domain_nontrivial
      exact IsLocalRing.of_surjective' p ((E x).symm.surjective.comp (translate_onto 0 _)) }
  let C : AnalyticChart R n := {
    domain := ⊤
    coord := fun x => e x.val
    embedding := he.isEmbedding.comp IsEmbedding.subtypeVal
    ambient := ⟨range e,he.isOpen_range⟩
    count := 0
    eqn := Fin.elim0
    holo := fun i => Fin.elim0 i
    image := by
      ext z
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨⟨x.val,rfl⟩,fun i => Fin.elim0 i⟩
      · rintro ⟨⟨x,rfl⟩,_⟩
        exact ⟨⟨x,trivial⟩,rfl⟩
    inside := fun x => ⟨x.val,rfl⟩
    proj := fun x => (E x.val).symm.toRingHom
    onto := fun x => (E x.val).symm.surjective
    kernel := by
      intro x g
      rw [map_eq_zero_iff (E x.val).symm.toRingHom (E x.val).symm.injective]
      simp
    constants := by
      intro x c g hg
      apply (E x.val).symm_apply_eq.mpr
      exact Subtype.ext (hg.trans (hE x.val ⊤ x.property (a ⊤ c) (fun _ => c)
        (by intro y; rw [ha])).symm)
    sections := by
      intro V g hg x hx
      let U : Opens X := ⟨e ⁻¹' (V : Set _),V.isOpen.preimage he.continuous⟩
      have H : ∃ s, O.eval U s = fun y => g (e y.val) := by
        apply (O.image _ _).mpr
        apply (chart _ _).mpr
        refine ⟨g,?_,fun _ => rfl⟩
        exact (holomorphicIff (he.isOpenMap _ U.isOpen)).mpr
          ((powerDifferentiable hg).mono (image_preimage_subset _ _))
      obtain ⟨s,hs⟩ := H
      refine ⟨U,le_top,s,hx,fun y => ⟨y.property,?_⟩⟩
      symm
      apply (E y.val).symm_apply_eq.mpr
      exact Subtype.ext (hE y.val U y.property s g (by intro z; rw [hs])).symm }
  let B : ComplexSpace X := ⟨R,he.isEmbedding.t2Space,fun _ => ⟨n,C,trivial⟩⟩
  refine ⟨B,⟨e,he,C,rfl,fun _ => rfl,_,O.eval,O.inj,O.image,O.res,chart,?_⟩,rfl,rfl,rfl⟩
  intro U s V g hg eq x h k _
  symm
  apply (E x.val).symm_apply_eq.mpr
  exact Subtype.ext (hE x.val U x.property s g eq).symm

end FourVolumes.AN05.Density

namespace FourVolumes.AN05.Density
open SpaceCharts GlobalApprox SectionTopology Operations TopCat.Presheaf
set_option maxHeartbeats 1200000
variable {X Y : TopCat.{0}} {A : ComplexSpace X} {F : Modules A.ring}
  {B : ComplexSpace Y} {G : Modules B.ring} {t : PolyhedralStage A} {D : Domain B t.n}

abbrev BallSpace (n : ℕ) := TopCat.of {z : Cn n // ∀ j, ‖z j‖ < 1}

lemma ballDomain (n : ℕ) :
    ∃ (B : ComplexSpace (BallSpace n)) (D : Domain B n),
      D.e = Subtype.val ∧ (D.chart.ambient : Set _) = range D.e ∧
      range D.e = polydisc 0 (unitRadius n) := by
  have ho : IsOpen {z : Cn n | ∀ j, ‖z j‖ < 1} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  let _ : Nonempty (BallSpace n) := ⟨⟨0,by simp⟩⟩
  obtain ⟨B,D,h,_,e⟩ := openDomain (X := BallSpace n) _ ho.isOpenEmbedding_subtypeVal
  refine ⟨B,D,h,by rw [h]; exact e,?_⟩
  rw [h,Subtype.range_val]
  ext z
  simp [polydisc,unitRadius]

/-- Every open in the trace of V comes from an ambient subopen of V. -/
lemma trace_cut (D : Domain B t.n) {U : Opens X} {V : Opens Y}
    (h : U ≤ traceOpen t D V) : ∃ W ≤ V, traceOpen t D W = U := by
  obtain ⟨f,hf,he,_⟩ := t.embedding
  have emb := IsEmbedding.subtypeVal.comp he.isEmbedding
  obtain ⟨O,ho,eq⟩ := emb.isInducing.isOpen_iff.mp (U.isOpen.preimage
    (continuous_subtype_val : Continuous (Subtype.val : t.W → X)))
  refine ⟨V ⊓ ⟨D.e ⁻¹' O,ho.preimage D.emb.continuous⟩,inf_le_left,?_⟩
  have mem (x : t.W) : tupleValue A t.F x.val ∈ O ↔ x.val ∈ U := by
    rw [← hf x]
    exact Set.ext_iff.mp eq x
  apply le_antisymm
  · rintro x ⟨hx,y,⟨_,hy⟩,ey⟩
    apply (mem ⟨x,hx⟩).mp
    exact ey ▸ (show D.e y ∈ O from hy)
  · intro x hx
    obtain ⟨hxt,y,hy,ey⟩ := h hx
    refine ⟨hxt,y,⟨hy,?_⟩,ey⟩
    change D.e y ∈ O
    rw [ey]
    exact (mem ⟨x,hxt⟩).mpr hx

/-- Sectionwise direct image over the ambient structure ring. -/
structure ImageData (F : Modules A.ring) (t : PolyhedralStage A) (D : Domain B t.n)
    (G : Modules B.ring) where
  coh : coherent G
  sections : ∀ V, Sections G V ≃+ Sections F (traceOpen t D V)
  natural : ∀ {V W} (h : V ≤ W) z, sections V (restrict G h z) =
    restrict F (trace_mono D h) (sections W z)
  pull : ∀ V, Scalars B.ring V →+* Scalars A.ring (traceOpen t D V)
  action : ∀ V a z, sections V (a • z) = pull V a • sections V z

lemma ImageData.generators (I : ImageData F t D G) {V : Opens Y} {m : ℕ}
    {r : Fin m → Sections G V} (hr : generates G r) :
    generates F (fun i => I.sections V (r i)) := by
  intro U hu z x hx
  obtain ⟨W,hw,rfl⟩ := trace_cut D hu
  obtain ⟨b,rfl⟩ := (I.sections W).surjective z
  obtain ⟨ht,y,hy,ey⟩ := hx
  obtain ⟨L,l,hl,a,eq⟩ := hr W hw b y hy
  refine ⟨traceOpen t D L,trace_mono D l,⟨ht,y,hl,ey⟩,fun j => I.pull L (a j),?_⟩
  have H := congrArg (I.sections L) eq
  change I.sections L (∑ i, a i • restrict G (l.trans hw) (r i)) = _ at H
  rw [map_sum,I.natural] at H
  simp only [I.action,I.natural] at H
  exact H

end FourVolumes.AN05.Density

namespace FourVolumes.AN05.Density
open SpaceCharts GlobalApprox SectionTopology Operations TopCat.Presheaf
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : TopCat.{0}} {A : ComplexSpace X} {F : Modules A.ring}
  {B : ComplexSpace Y} {G : Modules B.ring} {t : PolyhedralStage A} {D : Domain B t.n}

/-- A chart of the embedding in which the scalar action is the chart projection. -/
def ImageData.Compatible (I : ImageData F t D G) (e : AnalyticChart A.toLocalComplexSheaf t.n) :=
  (e.domain : Set X) = t.W ∩ tupleValue A t.F ⁻¹' (e.ambient : Set _) ∧
  (∀ y, e.coord y = tupleValue A t.F y.val) ∧
  ∀ (V : Opens Y) (a : Scalars B.ring V) (H : Opens (Cn t.n))
    (g : Cn t.n → ℂ) (hg : HolomorphicOn g H),
    (∀ y : V, g (D.e y.val) = D.eval V a y) → D.e '' (V : Set Y) ⊆ H →
    ∀ (x : traceOpen t D V) (h : x.val ∈ e.domain) (k : e.coord ⟨x.val,h⟩ ∈ H),
      germ A.ring.obj _ x.val x.property (I.pull V a) =
        e.proj ⟨x.val,h⟩ (ambientGerm g H.isOpen hg _ k)

lemma ImageData.test (I : ImageData F t D G)
    (charts : ∀ x ∈ t.W, ∃ e : AnalyticChart A.toLocalComplexSheaf t.n, x ∈ e.domain ∧ I.Compatible e)
    (V : Opens Y) (x : X) (hx : x ∈ traceOpen t D V) :
    ∃ P : On A F (traceOpen t D V), LocalTest (B := B) (I.sections V) P ∧ x ∈ P.val.W := by
  obtain ⟨e,hxe,dom,co,proj⟩ := charts x hx.1
  obtain ⟨y,hy,ey⟩ := hx.2
  obtain ⟨U,hu,m,r,hr⟩ := I.coh.1 y
  have hxD : D.e y ∈ D.chart.ambient := by
    have h := D.chart.inside ⟨y,D.full.symm ▸ (show y ∈ (⊤ : Opens Y) from trivial)⟩
    rwa [D.coord] at h
  have hxe' : D.e y ∈ e.ambient := by
    rw [ey,← co ⟨x,hxe⟩]
    exact e.inside _
  have ho := (D.emb.isOpenMap _ (U ⊓ V).isOpen).inter (e.ambient.isOpen.inter D.chart.ambient.isOpen)
  obtain ⟨ρ,hρ,_⟩ := (holomorphicIff ho).mpr
    (differentiableOn_const (0 : ℂ)) (D.e y) ⟨⟨y,⟨hu,hy⟩,rfl⟩,hxe',hxD⟩
  let H : Opens (Cn t.n) := ⟨polydisc (D.e y) ρ,discOpen _ _⟩
  let W : Opens Y := ⟨D.e ⁻¹' (H : Set _),H.isOpen.preimage D.emb.continuous⟩
  have sub : W ≤ U ⊓ V := by
    intro z hz
    obtain ⟨w,hw,eq⟩ := (hρ hz).1
    exact D.emb.injective eq ▸ hw
  have im : D.e '' (W : Set Y) = (H : Set _) := by
    refine Subset.antisymm (image_preimage_subset D.e (H : Set _)) ?_
    intro z hz
    obtain ⟨w,_,rfl⟩ := (hρ hz).1
    exact ⟨w,hz,rfl⟩
  have existsQ (f : Coeff H) :
      ∃ a, ∀ z : W, D.eval W a z = f.val ⟨D.e z.val,z.property⟩ := by
    obtain ⟨g,hg,eg⟩ := f.property
    suffices h : ∃ a, D.eval W a = fun z : W => f.val ⟨D.e z.val,z.property⟩ from
      h.imp fun _ eq z => congrFun eq z
    apply (D.image _ _).mpr
    apply (D.holo _ _).mpr
    exact ⟨g,by rw [im]; exact hg,fun z => eg ⟨_,z.property⟩⟩
  choose q hq using existsQ
  have subD : W ≤ D.chart.domain := D.full.symm ▸ le_top
  have cutD (z : D.chart.domain) : z.val ∈ W ↔ D.chart.coord z ∈ H := by
    rw [D.coord]; rfl
  let row := fun i => restrict G (sub.trans inf_le_left) (r i)
  have gen : generates G row := smaller hr _
  let Q : Patch B G := {
    dim := t.n, e := D.chart, D := H, disk := ⟨_,ρ,rfl⟩
    inside := fun _ hz => (hρ hz).2.2
    W := W, sub := subD, cut := cutD, q := q
    germs := fun f g hg eq z => D.germs W (q f) H g hg
      (fun a => (eq ⟨_,a.property⟩).trans (hq f a).symm) z _ _ im.le
    rank := m, row := row, gen := gen }
  have subE : traceOpen t D W ≤ e.domain := by
    intro z hz
    rw [← SetLike.mem_coe,dom]
    exact ⟨hz.1,(hρ (im.le hz.2)).2.1⟩
  have cutE (z : e.domain) : z.val ∈ traceOpen t D W ↔ e.coord z ∈ H := by
    rw [co]
    have hz := z.property
    rw [← SetLike.mem_coe,dom] at hz
    exact ⟨fun h => im.le h.2,fun h => ⟨hz.1,im.ge h⟩⟩
  let P : Patch A F := {
    dim := t.n, e := e, D := H, disk := ⟨_,ρ,rfl⟩
    inside := fun _ hz => (hρ hz).2.1
    W := traceOpen t D W, sub := subE, cut := cutE, q := fun f => I.pull W (q f)
    germs := fun f g hg eq z => proj W (q f) H g hg
      (fun a => (eq ⟨_,a.property⟩).trans (hq f a).symm) im.le z _ _
    rank := m, row := fun i => I.sections W (row i), gen := I.generators gen }
  have wv : W ≤ V := sub.trans inf_le_right
  refine ⟨⟨P,trace_mono D wv⟩,⟨⟨Q,wv⟩,I.sections W,fun z => (I.natural wv z).symm,
    id,continuous_id,?_⟩,hx.1,y,?_,ey⟩
  · intro a
    change I.sections W (∑ i, q (a i) • row i) = ∑ i, I.pull W (q (a i)) • I.sections W (row i)
    rw [map_sum]
    simp only [I.action]
  · change D.e y ∈ polydisc (D.e y) ρ
    intro j
    simpa using ρ.property j

end FourVolumes.AN05.Density

namespace FourVolumes.AN05.Density
open CategoryTheory Opposite BlockGenerators GlobalApprox PolyhedronLift Operations
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : TopCat.{0}} {A : ComplexSpace X} {F : Modules A.ring}
  {B : ComplexSpace Y} {G : Modules B.ring} {t : PolyhedralStage A} {D : Domain B t.n}

abbrev onOpen {R : Rings X} (F : Modules R) (U : Opens X) : Modules (onDomain R U) := by
  let H : IsOpenEmbedding (TopCat.Hom.hom (TopCat.ofHom ⟨_, continuous_subtype_val⟩)) :=
    U.isOpenEmbedding
  let _ := H.functor_isContinuous
  exact (SheafOfModules.pushforward (F := H.isOpenMap.functor) (R := R)
    (S := onDomain R U) (𝟙 _)).obj F

lemma onOpen_coherent {R : Rings X} {M : Modules R} (c : coherent M) (U : Opens X) :
    coherent (onOpen M U) := by
  constructor
  · intro x
    obtain ⟨W,hx,n,r,hr⟩ := c.1 x.val
    let V : Opens (domain U) := ⟨Subtype.val ⁻¹' (W : Set X),W.isOpen.preimage continuous_subtype_val⟩
    have i : big U V ≤ W := by rintro _ ⟨y,h,rfl⟩; exact h
    refine ⟨V,hx,n,fun j => restrict M i (r j),?_⟩
    intro T l z y hy
    obtain ⟨L,k,hL,b,hb⟩ := smaller hr i (big U T) (push l) z y.val ⟨y,hy,rfl⟩
    obtain ⟨P,p,rfl⟩ := shrinkOpen k
    exact ⟨P,p,down hL,b,hb⟩
  intro V n r x hx
  obtain ⟨W,i,hw,m,a,g⟩ := c.2 (big U V) n r x.val ⟨x,hx,rfl⟩
  obtain ⟨T,k,rfl⟩ := shrinkOpen i
  refine ⟨T,k,down hw,m,a,?_⟩
  intro P l b y hy
  obtain ⟨L,j,hL,d,hd⟩ := g (big U P) (push l) b y.val ⟨y,hy,rfl⟩
  obtain ⟨Q,q,rfl⟩ := shrinkOpen j
  exact ⟨Q,q,down hL,d,hd⟩

/-- The section identification along equal open sets uses only restriction. -/
def reindex {R : Rings X} (M : Modules R) {U V : Opens X} (h : U = V) :
    Sections M U ≃+ Sections M V where
  toFun := restrict M h.ge
  invFun := restrict M h.le
  left_inv z := by rw [rr,rid]
  right_inv z := by rw [rr,rid]
  map_add' := map_add (M.val.restrictₛₗ (homOfLE h.ge).op)

variable (f : domain (stageOpen t) ⟶ Y)
    (q : B.ring ⟶ directImage f (onDomain A.ring (stageOpen t)))

abbrev imageModule (F : Modules A.ring) :=
  (ClosedPush.modules f q).obj (onOpen F (stageOpen t))

lemma trace_eq (hf : ∀ z, D.e (f z) = tupleValue A t.F z.val) (V : Opens Y) :
    big (stageOpen t) ((Opens.map f).obj V) = traceOpen t D V := by
  ext x
  constructor
  · rintro ⟨z,h,rfl⟩
    exact ⟨z.property,f z,h,hf z⟩
  · rintro ⟨h,y,hy,ey⟩
    let z : domain (stageOpen t) := ⟨x,h⟩
    have e : y = f z := D.emb.injective (ey.trans (hf z).symm)
    exact ⟨z,show f z ∈ V from e ▸ hy,rfl⟩

def scalarPull (hf : ∀ z, D.e (f z) = tupleValue A t.F z.val) (V : Opens Y) :
    Scalars B.ring V →+* Scalars A.ring (traceOpen t D V) :=
  (A.ring.obj.map (homOfLE (trace_eq f hf V).ge).op).hom.comp (q.hom.app (op V)).hom

def directData (hc : coherent F) (emb : IsClosedEmbedding f)
    (hf : ∀ z, D.e (f z) = tupleValue A t.F z.val)
    {J : Modules B.ring} (i : J ⟶ SheafOfModules.unit B.ring)
    (hq : ringQuotient J i q) (hj : locallyFG J) :
    ImageData F t D (imageModule f q F) where
  coh := ClosedPush.quotientPush emb i q hq hj _ (onOpen_coherent hc _)
  sections V := reindex F (trace_eq f hf V)
  natural := by
    intro V W h z
    change restrict F (trace_eq f hf V).ge
      (restrict F (push ((Opens.map f).monotone h)) z) =
      restrict F _ (restrict F (trace_eq f hf W).ge z)
    rw [rr,rr]
  pull := scalarPull f q hf
  action := by
    intro V a z
    exact map_smulₛₗ (F.val.restrictₛₗ (homOfLE (trace_eq f hf V).ge).op)
      ((q.hom.app (op V)) a) z


/-- Compatibility is a statement solely about the scalar homomorphism. -/
def Projects (hf : ∀ z, D.e (f z) = tupleValue A t.F z.val) : Prop :=
  ∀ x ∈ t.W, ∃ e : FourVolumes.AN05.AnalyticChart A.toLocalComplexSheaf t.n,
    x ∈ e.domain ∧
    (e.domain : Set X) = t.W ∩ tupleValue A t.F ⁻¹' (e.ambient : Set _) ∧
    (∀ y, e.coord y = tupleValue A t.F y.val) ∧
    ∀ (V : Opens Y) (a : Scalars B.ring V) (H : Opens (Cn t.n))
      (g : Cn t.n → ℂ) (hg : HolomorphicOn g H),
      (∀ y : V, g (D.e y.val) = D.eval V a y) → D.e '' (V : Set Y) ⊆ H →
      ∀ (z : traceOpen t D V) (h : z.val ∈ e.domain) (k : e.coord ⟨z.val,h⟩ ∈ H),
        TopCat.Presheaf.germ A.ring.obj _ z.val z.property (scalarPull f q hf V a) =
          e.proj ⟨z.val,h⟩ (ambientGerm g H.isOpen hg _ k)

def fromQuotient (hc : coherent F) (emb : IsClosedEmbedding f)
    (hf : ∀ z, D.e (f z) = tupleValue A t.F z.val)
    (disk : range D.e = polydisc 0 (unitRadius t.n))
    {J : Modules B.ring} (i : J ⟶ SheafOfModules.unit B.ring)
    (hq : ringQuotient J i q) (hj : locallyFG J) (charts : Projects f q hf) :
    Presentation F t D (imageModule f q F) :=
  let I := directData f q hc emb hf i hq hj
  { disk := disk, coh := I.coh
    sections := fun V => (I.sections V).toEquiv
    natural := I.natural
    localTest := I.test charts }

/-- Scalar quotient needed on the unit polydisc. -/
def ScalarQuotient : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X) (t : PolyhedralStage A)
    (B : ComplexSpace (BallSpace t.n)) (D : Domain B t.n),
    D.e = Subtype.val → (D.chart.ambient : Set _) = range D.e →
    ∀ (f : domain (stageOpen t) ⟶ BallSpace t.n), IsClosedEmbedding f →
    ∀ hf : ∀ z, D.e (f z) = tupleValue A t.F z.val,
    ∃ (q : B.ring ⟶ directImage f (onDomain A.ring (stageOpen t)))
      (J : Modules B.ring) (i : J ⟶ SheafOfModules.unit B.ring),
      ringQuotient J i q ∧ locallyFG J ∧ Projects f q hf

theorem density_of_scalar (approx : GlobalApprox.statement) (lift : PolyhedronLift.liftType.{0})
    (matching : CoverEquality) (quot : ScalarQuotient) : Expected.density := by
  apply reduction approx lift matching
  intro X A _ t F hc
  obtain ⟨B,D,eq,amb,disk⟩ := ballDomain t.n
  obtain ⟨u,hu,he,_⟩ := t.embedding
  let f : domain (stageOpen t) ⟶ BallSpace t.n := TopCat.ofHom ⟨u,he.continuous⟩
  have hf : ∀ z, D.e (f z) = tupleValue A t.F z.val := by rw [eq]; exact hu
  obtain ⟨q,J,i,hq,hj,hc'⟩ := quot A t B D eq amb f he hf
  exact ⟨_,B,D,_,⟨fromQuotient f q hc he hf disk i hq hj hc'⟩⟩

end FourVolumes.AN05.Density

namespace FourVolumes.AN05.Density
open SpaceCharts TopCat.Presheaf
set_option maxHeartbeats 1000000

/-- There is no need to assume continuity of the quotient maps on stalks.
Successively remove the constant term and factor through the coordinates. -/
lemma projections_unique {n : ℕ} {S : Type} [Ring S] (p q : Rn n →+* S)
    (hp : Function.Surjective p)
    (hc : ∀ c : ℂ, p (Model.atPoint (Model.constRep c) 0 trivial) =
      q (Model.atPoint (Model.constRep c) 0 trivial))
    (hx : ∀ i, p (coordinateGerm i) = q (coordinateGerm i)) :
    ∀ u, p u = q u := by
  let _ := (isNoetherianRing_iff_ideal_fg (Rn n)).2 (germNoetherian n)
  let _ := Module.compHom S p
  let P : Rn n →ₗ[Rn n] S :=
    { toFun := p, map_add' := map_add p, map_smul' := fun a b => map_mul p a b }
  let _ := Module.Finite.of_surjective P hp
  let I := IsLocalRing.maximalIdeal (Rn n)
  have step : ∀ k : ℕ, ∀ u, p u - q u ∈ I ^ k • (⊤ : Submodule (Rn n) S) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro u
      let c := germValue 0 u
      let d : Rn n := Model.atPoint (Model.constRep c) 0 trivial
      have hd : u - d ∈ I := by
        rw [show I = _ from germMaximal n,RingHom.mem_ker,map_sub]
        exact sub_self _
      have hI : I = Ideal.span (range (@coordinateGerm n)) :=
        (germMaximal n).trans (germCoordinates n)
      rw [hI] at hd
      obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun (Rn n)).mp hd
      have he : (∑ i, coordinateGerm i * a i) = u - d := by
        simpa only [smul_eq_mul,mul_comm] using ha
      have e : p u - q u = ∑ i, coordinateGerm i • (p (a i) - q (a i)) := by
        calc
          _ = p (u - d) - q (u - d) := by
            rw [map_sub,map_sub,show p d = q d from hc c,sub_sub_sub_cancel_right]
          _ = _ := by
            rw [← he,map_sum,map_sum,← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i _
            change _ = p (coordinateGerm i) * _
            rw [map_mul,map_mul,← hx,mul_sub]
      rw [e,pow_succ',mul_smul]
      apply Submodule.sum_mem
      intro i _
      exact Submodule.smul_mem_smul (by rw [hI]; exact Ideal.subset_span (mem_range_self i)) (ih _)
  intro u
  apply sub_eq_zero.mp
  rw [← Submodule.mem_bot (R := Rn n),← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing I
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top]
  exact (Submodule.mem_iInf _).mpr fun k => step k u

end FourVolumes.AN05.Density

namespace FourVolumes.AN05.Density
open SpaceCharts TopCat.Presheaf CategoryTheory Opposite GlobalApprox PolyhedronLift
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : TopCat.{0}} {A : ComplexSpace X} {t : PolyhedralStage A}
  {B : ComplexSpace Y} {D : Domain B t.n}

structure StageChart (t : PolyhedralStage A) where
  e : AnalyticChart A.toLocalComplexSheaf t.n
  dom : (e.domain : Set X) = t.W ∩ tupleValue A t.F ⁻¹' (e.ambient : Set _)
  coord : ∀ y, e.coord y = tupleValue A t.F y.val
  values : ∀ (y : e.domain) (j : Fin t.n), ∃ g : germRing (e.coord y),
    g.val = ((fun z : Cn t.n => z j) : Germ (𝓝 (e.coord y)) ℂ) ∧
    e.proj y g = globalGerm A (t.F j) y.val

lemma chartAt (t : PolyhedralStage A) (x : X) (hx : x ∈ t.W) :
    ∃ C : StageChart t, x ∈ C.e.domain := by
  obtain ⟨_,_,_,_,h⟩ := t.embedding
  obtain ⟨e,m,_,a,b,c⟩ := h x hx
  exact ⟨⟨e,a,b,c⟩,m⟩

def centerMap (C : StageChart t) (x : X) (h : x ∈ C.e.domain) :
    Rn t.n →+* analyticStalk A.ring x :=
  (C.e.proj ⟨x,h⟩).comp (translateGerm 0 (C.e.coord ⟨x,h⟩))

lemma center_const (C : StageChart t) (x : X) (h : x ∈ C.e.domain) (c : ℂ) :
    centerMap C x h (Model.atPoint (Model.constRep c) 0 trivial) =
      globalGerm A (A.scalar ⊤ c) x := by
  refine (C.e.constants ⟨x,h⟩ c _ rfl).trans ?_
  change germ A.ring.obj C.e.domain x h (A.scalar C.e.domain c) = _
  rw [← A.natural (homOfLE (show C.e.domain ≤ ⊤ from le_top)) c,germ_res_apply]
  rfl

lemma center_coord (C : StageChart t) (x : X) (h : x ∈ C.e.domain) (j : Fin t.n) :
    centerMap C x h (coordinateGerm j) =
      globalGerm A (t.F j) x - globalGerm A (A.scalar ⊤ (tupleValue A t.F x j)) x := by
  let y : C.e.domain := ⟨x,h⟩
  obtain ⟨g,hg,eg⟩ := C.values y j
  let c := tupleValue A t.F x j
  rw [← center_const C x h,← eg]
  unfold centerMap
  simp only [RingHom.comp_apply]
  rw [← map_sub]
  apply congrArg (C.e.proj y)
  apply Subtype.ext
  change ((fun z : Cn t.n => (z - C.e.coord y + 0) j) : Germ (𝓝 (C.e.coord y)) ℂ) =
    g.val - ((fun _ : Cn t.n => c) : Germ (𝓝 (C.e.coord y)) ℂ)
  rw [hg]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun z => by simp [C.coord,c,y]

lemma center_unique (C E : StageChart t) (x : X) (h : x ∈ C.e.domain) (k : x ∈ E.e.domain) :
    ∀ u, centerMap C x h u = centerMap E x k u :=
  projections_unique _ _ ((C.e.onto ⟨x,h⟩).comp (translate_onto 0 _))
    (fun c => (center_const C x h c).trans (center_const E x k c).symm)
    (fun i => (center_coord C x h i).trans (center_coord E x k i).symm)

lemma agree_chart (C E : StageChart t) (x : X) (h : x ∈ C.e.domain) (k : x ∈ E.e.domain)
    (H : Opens (Cn t.n)) (g : Cn t.n → ℂ) (hg : HolomorphicOn g H)
    (a : C.e.coord ⟨x,h⟩ ∈ H) (b : E.e.coord ⟨x,k⟩ ∈ H) :
    C.e.proj ⟨x,h⟩ (ambientGerm g H.isOpen hg _ a) =
      E.e.proj ⟨x,k⟩ (ambientGerm g H.isOpen hg _ b) := by
  let u (z : Cn t.n) (hz : z ∈ H) := translateGerm z 0 (ambientGerm g H.isOpen hg z hz)
  have eq : u _ a = u _ b := by
    have he := (C.coord ⟨x,h⟩).trans (E.coord ⟨x,k⟩).symm
    exact (show ∀ (z w : Cn t.n) (i : z ∈ H) (j : w ∈ H), z = w → u z i = u w j from
      by rintro z w i j rfl; rfl) _ _ _ _ he
  have e := (center_unique C E x h k (u _ a)).trans (congrArg (centerMap E x k) eq)
  simpa only [centerMap,RingHom.comp_apply,u,translate_cancel] using e

end FourVolumes.AN05.Density

namespace FourVolumes.AN05.Density
open SpaceCharts TopCat.Presheaf CategoryTheory Opposite GlobalApprox PolyhedronLift
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : TopCat.{0}} {A : ComplexSpace X} {t : PolyhedralStage A}
  {B : ComplexSpace Y} {D : Domain B t.n}

lemma project_function (t : PolyhedralStage A) (U : Opens X) (hu : (U : Set X) ⊆ t.W)
    (H : Opens (Cn t.n)) (g : Cn t.n → ℂ) (hg : HolomorphicOn g H)
    (hi : ∀ x ∈ U, tupleValue A t.F x ∈ H) :
    ∃ s : Scalars A.ring U, ∀ (x : X) (hx : x ∈ U), ∀ (C : StageChart t) (h : x ∈ C.e.domain)
      (a : C.e.coord ⟨x,h⟩ ∈ H),
      germ A.ring.obj U x hx s =
        C.e.proj ⟨x,h⟩ (ambientGerm g H.isOpen hg _ a) := by
  have localS (x : U) : ∃ W : Opens X, W ≤ U ∧ x.val ∈ W ∧ ∃ s : Scalars A.ring W,
      ∀ (y : X) (hy : y ∈ W) (E : StageChart t) (k : y ∈ E.e.domain)
        (b : E.e.coord ⟨y,k⟩ ∈ H), germ A.ring.obj W y hy s =
          E.e.proj ⟨y,k⟩ (ambientGerm g H.isOpen hg _ b) := by
    obtain ⟨C,hx⟩ := chartAt t x.val (hu x.property)
    have a : C.e.coord ⟨x.val,hx⟩ ∈ H := by rw [C.coord]; exact hi _ x.property
    obtain ⟨W,w,s,m,hs⟩ := C.e.sections H g hg ⟨x.val,hx⟩ a
    let i := homOfLE (inf_le_left : W ⊓ U ≤ W)
    refine ⟨W ⊓ U,inf_le_right,⟨m,x.property⟩,A.ring.obj.map i.op s,?_⟩
    intro y hy E k b
    obtain ⟨a',eq⟩ := hs ⟨y,hy.1⟩
    rw [germ_res_apply]
    exact eq.trans (agree_chart C E y _ k H g hg a' b)
  choose W w m s hs using localS
  have comp : IsCompatible A.ring.obj W s := by
    intro i j
    apply section_ext A.ring
    intro z hz
    obtain ⟨C,hzC⟩ := chartAt t z (hu (w i hz.1))
    have a : C.e.coord ⟨z,hzC⟩ ∈ H := by rw [C.coord]; exact hi _ (w i hz.1)
    rw [germ_res_apply,germ_res_apply]
    exact (hs i z hz.1 C hzC a).trans (hs j z hz.2 C hzC a).symm
  obtain ⟨b,hb,_⟩ := TopCat.Sheaf.existsUnique_gluing' A.ring W U (fun i => homOfLE (w i))
    (fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,m ⟨x,hx⟩⟩) s comp
  refine ⟨b,fun x hx C h a => ?_⟩
  have e := hs ⟨x,hx⟩ x (m ⟨x,hx⟩) C h a
  rw [← hb,germ_res_apply] at e
  exact e

lemma function_rep (D : Domain B t.n) {V : Opens Y} (a : Scalars B.ring V) :
    ∃ g : Cn t.n → ℂ, HolomorphicOn g (D.e '' (V : Set Y)) ∧
      ∀ y : V, g (D.e y.val) = D.eval V a y :=
  (D.holo V _).mp ((D.image V _).mp ⟨a,rfl⟩)

variable (f : BlockGenerators.domain (stageOpen t) ⟶ Y)
  (hf : ∀ z, D.e (f z) = tupleValue A t.F z.val)

abbrev rawTrace (V : Opens Y) :=
  BlockGenerators.big (stageOpen t) ((Opens.map f).obj V)

include hf in
lemma pull_exists (V : Opens Y) (a : Scalars B.ring V) :
    ∃ s : Scalars A.ring (rawTrace f V),
      ∀ (H : Opens (Cn t.n)) (g : Cn t.n → ℂ) (hg : HolomorphicOn g H),
      (∀ y : V, g (D.e y.val) = D.eval V a y) → D.e '' (V : Set Y) ⊆ H →
      ∀ (x : X) (hx : x ∈ rawTrace f V) (C : StageChart t) (h : x ∈ C.e.domain)
        (k : C.e.coord ⟨x,h⟩ ∈ H), germ A.ring.obj _ x hx s =
          C.e.proj ⟨x,h⟩ (ambientGerm g H.isOpen hg _ k) := by
  let L : Opens (Cn t.n) := ⟨D.e '' (V : Set Y),D.emb.isOpenMap _ V.isOpen⟩
  obtain ⟨g,hg,eg⟩ := function_rep (t := t) D a
  have hi (x : X) (hx : x ∈ rawTrace f V) : tupleValue A t.F x ∈ L :=
    ((trace_eq f hf V).le hx).2
  obtain ⟨s,hs⟩ := project_function t _ (BlockGenerators.inside _ _) L g hg hi
  refine ⟨s,?_⟩
  intro H u hu eu _ x hx C h k
  have m : C.e.coord ⟨x,h⟩ ∈ L := by rw [C.coord]; exact hi x hx
  rw [hs x hx C h m]
  apply congrArg (C.e.proj _)
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [L.isOpen.mem_nhds m] with z hz
  obtain ⟨y,hy,rfl⟩ := hz
  exact (eg ⟨y,hy⟩).trans (eu ⟨y,hy⟩).symm


open Model
def Represents (V : Opens Y) (a : Scalars B.ring V) (D : Domain B t.n) (r : Rep t.n) :=
  (∀ y : V, r.f (D.e y.val) = D.eval V a y) ∧ D.e '' (V : Set Y) ⊆ r.V

lemma represent (D : Domain B t.n) {V : Opens Y} (a : Scalars B.ring V) :
    ∃ r : Rep t.n, Represents V a D r := by
  obtain ⟨g,hg,eg⟩ := function_rep (t := t) D a
  exact ⟨⟨⟨_,D.emb.isOpenMap _ V.isOpen⟩,g,hg⟩,eg,Subset.rfl⟩

def rawPull (hf : ∀ z, D.e (f z) = tupleValue A t.F z.val)
    (V : Opens Y) (a : Scalars B.ring V) := (pull_exists f hf V a).choose

include hf
lemma point_in {V : Opens Y} {a : Scalars B.ring V} {r : Rep t.n}
    (hr : Represents V a D r) {x : X} (hx : x ∈ rawTrace f V)
    (C : StageChart t) (h : x ∈ C.e.domain) : C.e.coord ⟨x,h⟩ ∈ r.V := by
  rw [C.coord]
  exact hr.2 ((trace_eq f hf V).le hx).2

lemma raw_germ {V : Opens Y} {a : Scalars B.ring V} {r : Rep t.n}
    (hr : Represents V a D r) {x : X} (hx : x ∈ rawTrace f V)
    (C : StageChart t) (h : x ∈ C.e.domain) :
    germ A.ring.obj _ x hx (rawPull f hf V a) =
      C.e.proj ⟨x,h⟩ (atPoint r _ (point_in f hf hr hx C h)) :=
  (pull_exists f hf V a).choose_spec _ _ r.H hr.1 hr.2 x hx C h _

def pullRing (hf : ∀ z, D.e (f z) = tupleValue A t.F z.val) (V : Opens Y) :
    Scalars B.ring V →+* Scalars A.ring (rawTrace f V) where
  toFun := rawPull f hf V
  map_zero' := by
    apply section_ext A.ring
    intro x hx
    obtain ⟨C,h⟩ := chartAt t x ((trace_eq f hf V).le hx).1
    have hr : Represents V 0 D (constRep 0) := ⟨fun y => by rw [map_zero]; rfl,subset_univ _⟩
    erw [raw_germ f hf hr hx C h, map_zero (germ A.ring.obj (rawTrace f V) x hx).hom]
    exact map_zero (C.e.proj ⟨x,h⟩)
  map_one' := by
    apply section_ext A.ring
    intro x hx
    obtain ⟨C,h⟩ := chartAt t x ((trace_eq f hf V).le hx).1
    have hr : Represents V 1 D (constRep 1) := ⟨fun y => by rw [map_one]; rfl,subset_univ _⟩
    erw [raw_germ f hf hr hx C h, map_one (germ A.ring.obj (rawTrace f V) x hx).hom]
    exact map_one (C.e.proj ⟨x,h⟩)
  map_add' := by
    intro a b
    obtain ⟨r,hr⟩ := represent (t := t) D a
    obtain ⟨s,hs⟩ := represent (t := t) D b
    have ht : Represents V (a+b) D (plus r s) := by
      refine ⟨fun y => ?_,fun _ hz => ⟨hr.2 hz,hs.2 hz⟩⟩
      rw [map_add]
      exact congrArg₂ (· + ·) (hr.1 y) (hs.1 y)
    apply section_ext A.ring
    intro x hx
    obtain ⟨C,h⟩ := chartAt t x ((trace_eq f hf V).le hx).1
    erw [raw_germ f hf ht hx C h, map_add (germ A.ring.obj (rawTrace f V) x hx).hom,
      raw_germ f hf hr hx C h, raw_germ f hf hs hx C h, ← map_add]
    rfl
  map_mul' := by
    intro a b
    obtain ⟨r,hr⟩ := represent (t := t) D a
    obtain ⟨s,hs⟩ := represent (t := t) D b
    have ht : Represents V (a*b) D (times r s) := by
      refine ⟨fun y => ?_,fun _ hz => ⟨hr.2 hz,hs.2 hz⟩⟩
      rw [map_mul]
      exact congrArg₂ (· * ·) (hr.1 y) (hs.1 y)
    apply section_ext A.ring
    intro x hx
    obtain ⟨C,h⟩ := chartAt t x ((trace_eq f hf V).le hx).1
    erw [raw_germ f hf ht hx C h, map_mul (germ A.ring.obj (rawTrace f V) x hx).hom,
      raw_germ f hf hr hx C h, raw_germ f hf hs hx C h, ← map_mul]
    rfl

def pullSheaf (hf : ∀ z, D.e (f z) = tupleValue A t.F z.val) :
    B.ring ⟶ directImage f (BlockGenerators.onDomain A.ring (stageOpen t)) :=
  ⟨{ app := fun V => RingCat.ofHom (pullRing f hf V.unop)
     naturality := by
       intro U V i
       apply ConcreteCategory.hom_ext
       intro a
       let b := B.ring.obj.map i a
       let l : rawTrace f V.unop ≤ rawTrace f U.unop :=
         BlockGenerators.push ((Opens.map f).monotone i.unop.le)
       change rawPull f hf V.unop b = A.ring.obj.map (homOfLE l).op (rawPull f hf U.unop a)
       obtain ⟨r,hr⟩ := represent (t := t) D a
       have hs : Represents V.unop b D r := by
         refine ⟨fun y => ?_,fun _ hz => hr.2 (image_mono i.unop.le hz)⟩
         exact (hr.1 (i.unop y)).trans (D.res i.unop a y).symm
       apply section_ext A.ring
       intro x hx
       obtain ⟨C,h⟩ := chartAt t x ((trace_eq f hf V.unop).le hx).1
       rw [germ_res_apply,raw_germ f hf hs hx C h,raw_germ f hf hr (l hx) C h] }⟩

lemma pull_projects : Projects f (pullSheaf f hf) hf := by
  intro x hx
  obtain ⟨C,h⟩ := chartAt t x hx
  refine ⟨C.e,h,C.dom,C.coord,?_⟩
  intro V a H g hg eg hi z hz k
  change germ A.ring.obj _ z.val z.property
    (A.ring.obj.map (homOfLE (trace_eq f hf V).ge).op (rawPull f hf V a)) = _
  rw [germ_res_apply]
  exact (pull_exists f hf V a).choose_spec H g hg eg hi z.val _ C hz k


omit hf in
lemma realize_rep (D : Domain B t.n) (V : Opens Y) (r : Rep t.n)
    (h : D.e '' (V : Set Y) ⊆ r.V) : ∃ a, Represents V a D r := by
  have H : ∃ a, D.eval V a = fun y : V => r.f (D.e y.val) := by
    apply (D.image _ _).mpr
    apply (D.holo _ _).mpr
    exact ⟨r.f,(holomorphicIff (D.emb.isOpenMap _ V.isOpen)).mpr
      ((powerDifferentiable r.H).mono h),fun _ => rfl⟩
  obtain ⟨a,ha⟩ := H
  exact ⟨a,fun y => (congrFun ha y).symm,h⟩

lemma pull_surj (emb : IsClosedEmbedding f) :
    IsLocallySurjective (pullSheaf f hf).hom := by
  apply (isLocallySurjective_iff _).mpr
  intro U a y hy
  by_cases e : y ∈ range f
  · obtain ⟨z,rfl⟩ := e
    obtain ⟨C,hC⟩ := chartAt t z.val z.property
    obtain ⟨H,g,hg,W,w,i,hz,hs⟩ := sectionExtension C.e ⟨z.val,hC⟩ (rawTrace f U)
      ⟨z,hy,rfl⟩ a
    obtain ⟨T,k,eq⟩ := BlockGenerators.shrinkOpen i
    obtain ⟨L,l,el⟩ := ClosedPush.cut emb T k
    have m : f z ∈ L := by
      change z ∈ ClosedPush.pre f L
      rw [el]
      exact BlockGenerators.down (eq.ge hz)
    have em : D.e (f z) ∈ H := by
      rw [hf,← C.coord ⟨z.val,hC⟩]
      exact (hs ⟨z.val,hz⟩).choose
    let V : Opens Y := L ⊓ ⟨D.e ⁻¹' (H : Set _),H.isOpen.preimage D.emb.continuous⟩
    have v : V ≤ U := inf_le_left.trans l
    obtain ⟨b,hb⟩ := realize_rep (t := t) D V ⟨H,g,hg⟩ (by rintro _ ⟨u,h,rfl⟩; exact h.2)
    refine ⟨V,v,⟨b,?_⟩,m,em⟩
    let j : rawTrace f V ≤ rawTrace f U :=
      BlockGenerators.push ((Opens.map f).monotone v)
    change rawPull f hf V b = A.ring.obj.map (homOfLE j).op a
    apply section_ext A.ring
    intro x hx
    have hW : x ∈ W := by
      apply eq.le
      apply BlockGenerators.push (show ClosedPush.pre f V ≤ T from
        ((Opens.map f).monotone (show V ≤ L from inf_le_left)).trans el.le)
      exact hx
    rw [germ_res_apply,raw_germ f hf hb hx C (w hW)]
    exact (hs ⟨x,hW⟩).choose_spec.symm
  · obtain ⟨V,i,hv,empty⟩ := ClosedPush.away emb e hy
    refine ⟨V,i,⟨0,?_⟩,hv⟩
    apply section_ext A.ring (rawTrace f V)
    rintro _ ⟨z,h,rfl⟩
    exact (empty z h).elim

end FourVolumes.AN05.Density

namespace FourVolumes.AN05.Density
open SpaceCharts TopCat.Presheaf CategoryTheory CategoryTheory.Limits Opposite GlobalApprox
open PolyhedronLift Operations Oka
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : TopCat.{0}} {A : ComplexSpace X} {t : PolyhedralStage A}
  {B : ComplexSpace Y} {D : Domain B t.n}

def KernelRows {R Q : Rings Y} (q : R ⟶ Q) : Prop :=
  ∀ y : Y, ∃ U : Opens Y, y ∈ U ∧ ∃ n, ∃ r : Vec R U n,
    (∀ i, q.hom.app (op U) (r i) = 0) ∧
    ∀ (V : Opens Y) (l : V ≤ U) (a : Scalars R V), q.hom.app (op V) a = 0 →
      ∀ (z : Y) (hz : z ∈ V), ∃ b : Fin n → analyticStalk R z,
        ∑ i, b i * st R U z (l hz) (r i) = st R V z hz a

lemma quotient_of_rows {R Q : Rings Y} (q : R ⟶ Q) (surj : IsLocallySurjective q.hom)
    (rows : KernelRows q) :
    ∃ (J : Modules R) (i : J ⟶ reg R), ringQuotient J i q ∧ locallyFG J := by
  let p := SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 (Opens Y)) (R := Q) (S := R) q
  let J := kernel p
  let i : J ⟶ reg R := kernel.ι p
  have injI (U) : Function.Injective (act i U) := inj i U
  have eq (U : Opens Y) (a : Scalars R U) :
      q.hom.app (op U) a = 0 ↔ ∃ b : Sections J U, act i U b = a := by
    constructor
    · exact fun h => pre (ShortComplex.kernelSequence p) (ShortComplex.kernelSequence_exact p) a h
    · rintro ⟨b,rfl⟩
      exact vanish (ShortComplex.kernelSequence p) b
  refine ⟨J,i,⟨fun U => ⟨injI U,?_⟩,surj,eq⟩,?_⟩
  · intro a b
    apply (eq U ((show Scalars R U from act i U a) * b)).mp
    change (q.hom.app (op U)).hom ((show Scalars R U from act i U a) * b) = 0
    rw [map_mul,show (q.hom.app (op U)).hom (act i U a) = 0 from (eq U _).mpr ⟨a,rfl⟩,zero_mul]
  intro y
  obtain ⟨U,hy,n,r,zero,gen⟩ := rows y
  choose s hs using fun j => (eq U _).mp (zero j)
  refine ⟨U,hy,n,s,?_⟩
  intro V l a z hz
  obtain ⟨b,hb⟩ := gen V l (act i V a) ((eq V _).mpr ⟨a,rfl⟩) z hz
  obtain ⟨L,o,hl,d,hd⟩ := common hz (fun L => Scalars R L)
    (fun j L _ v => ∀ m : z ∈ L, st R L z m v = b j)
    (fun _ L _ v hv N k => ⟨rs R k v,fun hn => (stRes R k hn v).trans (hv _)⟩)
    (fun j => by
      obtain ⟨N,k,hn,w,hw⟩ := exists_le_germ_eq R.obj (b j) hz
      exact ⟨N,k,hn,w,fun _ => hw⟩)
  have e : st R L z hl (familyMap (reg R) r (o.trans l) d) = st R V z hz (act i V a) := by
    rw [stComb]
    simpa only [hd] using hb
  obtain ⟨N,hn,k,u,hu⟩ := germ_eq R.obj z hl hz _ _ e
  refine ⟨N,u.le,hn,restrictTuple R k.le d,injI N ?_⟩
  rw [amap,nat,show (fun j => act i U (s j)) = r from funext hs,
    ← familyMap_restrict (reg R) r (o.trans l) k.le]
  exact hu


open Model
variable (f : BlockGenerators.domain (stageOpen t) ⟶ Y)
  (hf : ∀ z, D.e (f z) = tupleValue A t.F z.val)

def equation (C : StageChart t) (j : Fin C.e.count) : Rep t.n :=
  ⟨C.e.ambient,C.e.eqn j,C.e.holo j⟩

lemma chart_span (C : StageChart t) (z : Cn t.n) (hz : z ∈ C.e.ambient)
    (r : Rep t.n) (hr : z ∈ r.V)
    (zero : ∀ (u : C.e.domain) (_h : C.e.coord u = z) (k : C.e.coord u ∈ r.V),
      C.e.proj u (atPoint r _ k) = 0) :
    ∃ b : Fin C.e.count → germRing z, ∑ i, b i * atPoint (equation C i) z hz =
      atPoint r _ hr := by
  suffices h : atPoint r _ hr ∈ Ideal.span (range fun i => atPoint (equation C i) z hz) by
    exact (Submodule.mem_span_range_iff_exists_fun (germRing z)).mp h
  by_cases e : z ∈ range C.e.coord
  · obtain ⟨u,rfl⟩ := e
    exact (C.e.kernel u _).mp (zero u rfl hr)
  rw [C.e.image] at e
  have ne : ¬ ∀ i, C.e.eqn i z = 0 := fun a => e ⟨hz,a⟩
  obtain ⟨i,hi⟩ := not_forall.mp ne
  let g := atPoint (equation C i) z hz
  have h : IsUnit (translateGerm z 0 g) := (germUnit _).mpr (by rw [value_translate]; exact hi)
  have hu : IsUnit g := by
    simpa only [translate_cancel] using h.map (translateGerm 0 z)
  rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (mem_range_self i)) hu]
  exact Submodule.mem_top

include hf in
lemma pull_rows (emb : IsClosedEmbedding f) : KernelRows (pullSheaf f hf) := by
  intro y
  by_cases e : y ∈ range f
  · obtain ⟨x,rfl⟩ := e
    obtain ⟨C,hC⟩ := chartAt t x.val x.property
    let U : Opens Y := ⟨D.e ⁻¹' (C.e.ambient : Set _),C.e.ambient.isOpen.preimage D.emb.continuous⟩
    have hU : f x ∈ U := by
      change D.e (f x) ∈ C.e.ambient
      rw [hf,← C.coord ⟨x.val,hC⟩]
      exact C.e.inside _
    choose a ha using fun j => realize_rep (t := t) D U (equation C j)
      (show D.e '' (U : Set Y) ⊆ C.e.ambient from image_preimage_subset D.e (C.e.ambient : Set _))
    refine ⟨U,hU,C.e.count,a,?_,?_⟩
    · intro j
      change rawPull f hf U (a j) = 0
      apply section_ext A.ring
      intro w hw
      have hc : w ∈ C.e.domain := by
        rw [← SetLike.mem_coe,C.dom]
        obtain ⟨u,hu,rfl⟩ := hw
        exact ⟨u.property,by change tupleValue A t.F u.val ∈ C.e.ambient; rw [← hf u]; exact hu⟩
      rw [raw_germ f hf (ha j) hw C hc]
      erw [map_zero (germ A.ring.obj (rawTrace f U) w hw).hom]
      exact (C.e.kernel ⟨w,hc⟩ _).mpr (Ideal.subset_span (mem_range_self j))
    intro V l s hs z hz
    obtain ⟨r,hr⟩ := represent (t := t) D s
    have hz' : D.e z ∈ C.e.ambient := l hz
    have hzR : D.e z ∈ r.V := hr.2 ⟨z,hz,rfl⟩
    have span := chart_span C (D.e z) hz' r hzR (by
      intro u he k
      have hu := u.property
      rw [← SetLike.mem_coe,C.dom] at hu
      let w : BlockGenerators.domain (stageOpen t) := ⟨u.val,hu.1⟩
      have ew : f w = z := D.emb.injective ((hf w).trans ((C.coord u).symm.trans he))
      have m : u.val ∈ rawTrace f V := ⟨w,show f w ∈ V by rwa [ew],rfl⟩
      change rawPull f hf V s = 0 at hs
      have h := (raw_germ f hf hr m C u.property).symm
      rw [hs] at h
      exact h.trans (map_zero (germ A.ring.obj _ _ m).hom))
    let v : D.chart.domain := ⟨z,by rw [D.full]; trivial⟩
    have aux (p : Cn t.n) (hp : p = D.e z) :
        ∀ (m : p ∈ C.e.ambient) (k : p ∈ r.V),
        ∃ b : Fin C.e.count → germRing p, ∑ i, b i * atPoint (equation C i) p m =
          atPoint r _ k := by subst p; exact fun _ _ => span
    have m : D.chart.coord v ∈ C.e.ambient := by rw [D.coord]; exact hz'
    have k : D.chart.coord v ∈ r.V := by rw [D.coord]; exact hzR
    obtain ⟨b,hb⟩ := aux _ (D.coord v) m k
    refine ⟨fun i => D.chart.proj v (b i),?_⟩
    have g (i) : st B.ring U z (l hz) (a i) =
        D.chart.proj v (atPoint (equation C i) _ m) :=
      D.germs U (a i) _ _ (equation C i).H (ha i).1 ⟨z,l hz⟩ v.property m (ha i).2
    have g' : st B.ring V z hz s = D.chart.proj v (atPoint r _ k) :=
      D.germs V s _ _ r.H hr.1 ⟨z,hz⟩ v.property k hr.2
    simp only [g,g',← hb,map_sum,map_mul]
  · obtain ⟨V,_,hy,empty⟩ := ClosedPush.away emb e (U := ⊤) trivial
    refine ⟨V,hy,1,fun _ => 1,?_,?_⟩
    · intro i
      apply section_ext A.ring (rawTrace f V)
      rintro _ ⟨z,h,rfl⟩
      exact (empty z h).elim
    intro W l a _ z hz
    exact ⟨fun _ => st B.ring W z hz a,by simp⟩

theorem scalarQuotient : ScalarQuotient := by
  intro X A t B D _ _ f emb hf
  obtain ⟨J,i,hq,hj⟩ := quotient_of_rows (pullSheaf f hf) (pull_surj f hf emb) (pull_rows f hf emb)
  exact ⟨_,J,i,hq,hj,pull_projects f hf⟩

theorem density_of_cover (approx : GlobalApprox.statement) (lift : PolyhedronLift.liftType.{0})
    (matching : CoverEquality) : Expected.density :=
  density_of_scalar approx lift matching scalarQuotient


theorem density_of_lifts (approx : GlobalApprox.statement) (lift : PolyhedronLift.liftType.{0})
    (hl : PatchLifts) : Expected.density :=
  density_of_cover approx lift (cover_of_lifts hl)

theorem density_of_charts (approx : GlobalApprox.statement) (lift : PolyhedronLift.liftType.{0})
    (charts : SectionTopology.chartType) : Expected.density :=
  density_of_lifts approx lift (fun A F hc P => ((charts A F hc).2 P).1)

theorem density_of_matching (approx : GlobalApprox.statement) (lift : PolyhedronLift.liftType.{0})
    (matching : SectionTopology.matchingType) : Expected.density :=
  density_of_cover approx lift (fun A F hc U => (matching A F hc U).2)

end FourVolumes.AN05.Density

namespace FourVolumes.AN05

/-- Restriction between successive stages of a Stein exhaustion has dense range. -/
theorem density : Expected.density :=
  Density.density_of_matching GlobalApprox.approximate PolyhedronLift.lift
    SectionTopology.matching

end FourVolumes.AN05
