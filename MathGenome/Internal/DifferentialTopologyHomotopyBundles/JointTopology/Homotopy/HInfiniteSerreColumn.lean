import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFiberSystem
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCGMaps
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HInfiniteSerreColumn
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

noncomputable section
open CategoryTheory HomologicalComplex
universe u v w
namespace JointTopology.Homotopy.HInfiniteSerre
namespace FiberEdge
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
section
variable (A : Pages.{w}) (n : ℤ)

def advance (i : ℤ) (hi : 2 ≤ i) : A.E i 0 n →+ A.E (i+1) 0 n :=
  (A.next i 0 n).comp ((AddMonoidHom.id _).codRestrict _ fun x => by
    change A.d i 0 n x = 0
    let := A.quadrant i (0-i) (n-1) hi (.inl (by omega))
    exact Subsingleton.elim _ _)

def SingleColumn : Prop := ∀ p m : ℤ, 0 < p → Subsingleton (A.E 2 p m)

lemma vanish (h : SingleColumn A) (p m : ℤ) (hp : 0 < p) (i : ℤ) (hi : 2 ≤ i) :
    Subsingleton (A.E i p m) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = 2 + k := ⟨(i-2).toNat, by omega⟩
  clear hi
  induction k with
  | zero => simpa using h p m hp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc]
    constructor
    intro x y
    obtain ⟨x,rfl⟩ := A.onto _ p m (by omega) x
    obtain ⟨y,rfl⟩ := A.onto _ p m (by omega) y
    exact congrArg _ (Subtype.ext (ih.elim _ _))

lemma advance_bij (h : SingleColumn A) (i : ℤ) (hi : 2 ≤ i) :
    Function.Bijective (advance A n i hi) := by
  have aux (m : ℤ) : Function.Injective (A.next i (i-i) (m-1)) := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    obtain ⟨y,hy⟩ := (A.exact i i m hi x.val).mp ⟨x,rfl,hx⟩
    let := vanish A h i m (by omega) i hi
    rw [Subsingleton.elim y 0,map_zero] at hy
    exact Subtype.ext hy.symm
  have inj := aux (n+1)
  rw [sub_self,add_sub_cancel_right] at inj
  constructor
  · intro x y e
    exact congrArg Subtype.val (inj e)
  · intro y
    obtain ⟨z,rfl⟩ := A.onto i 0 n hi y
    exact ⟨z.val,rfl⟩

lemma traceExists (k : ℕ) :
    ∃ z : ∀ i, A.E 2 0 n →+ A.E i 0 n,
      z 2 = AddMonoidHom.id _ ∧
      ∀ (i : ℤ) (hi : 2 ≤ i), i < 2 + k → z (i+1) = (advance A n i hi).comp (z i) := by
  classical
  induction k with
  | zero =>
    refine ⟨Function.update (fun _ => 0) 2 (AddMonoidHom.id _), Function.update_self .., ?_⟩
    intro i hi h
    omega
  | succ k ih =>
    obtain ⟨z,hz,hs⟩ := ih
    let j : ℤ := 2 + k
    refine ⟨Function.update z (j+1) ((advance A n j (by omega)).comp (z j)), ?_, ?_⟩
    · rw [Function.update_of_ne (by omega : (2:ℤ) ≠ j+1), hz]
    intro i hi h
    rw [Function.update_of_ne (by omega : i ≠ j+1)]
    by_cases e : i = j
    · subst i
      rw [Function.update_self]
    rw [Function.update_of_ne (by omega : i+1 ≠ j+1),hs i hi (by omega)]

variable {A n} {T : ℤ → ModuleCat.{w} ℤ} (C : Abutment A T)

def grade (hn : 0 ≤ n) : C.F 0 n ≃+ A.E (n+2) 0 n :=
  AddEquiv.ofBijective (C.gr 0 n) ⟨by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    have e := (C.ker 0 n hn x).mp hx
    rw [C.below _ _ (by decide)] at e
    exact Subtype.ext e, C.onto _ _ hn⟩

lemma traceBij (h : SingleColumn A)
    (z : ∀ i, A.E 2 0 n →+ A.E i 0 n)
    (hz : z 2 = AddMonoidHom.id _)
    (hs : ∀ (i : ℤ) (hi : 2 ≤ i), i < n+2 → z (i+1) = (advance A n i hi).comp (z i))
    (i : ℤ) (hi : 2 ≤ i) (hu : i ≤ n+2) : Function.Bijective (z i) := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, i = 2 + k := ⟨(i-2).toNat, by omega⟩
  clear hi
  induction k with
  | zero =>
    rw [Nat.cast_zero,add_zero,hz]
    exact Function.bijective_id
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc] at hu ⊢
    rw [hs _ (by omega) (by omega)]
    exact (advance_bij A n h _ (by omega)).comp (ih (by omega))

lemma makeEdge (hn : 0 ≤ n) :
    ∃ e : A.E 2 0 n →+ C.F 0 n,
      (∀ x, Survives A 0 n x (C.gr 0 n (e x))) ∧
      (SingleColumn A → Function.Bijective e) := by
  obtain ⟨z,hz,hs⟩ := traceExists A n n.toNat
  rw [show 2 + (n.toNat : ℤ) = n+2 by omega] at hs
  refine ⟨(grade C hn).symm.toAddMonoidHom.comp (z (n+2)), ?_, fun h =>
    (grade C hn).symm.bijective.comp (traceBij h z hz hs _ (by omega) le_rfl)⟩
  intro x
  refine ⟨fun i => z i x, by dsimp only; rw [hz]; rfl, ((grade C hn).apply_symm_apply _).symm, ?_⟩
  dsimp only
  intro i hi hu
  rw [hs i hi hu]
  exact ⟨⟨z i x,by
    change A.d i 0 n _ = 0
    let := A.quadrant i (0-i) (n-1) hi (.inl (by omega))
    exact Subsingleton.elim _ _⟩,rfl,rfl⟩

lemma unique {x : A.E 2 0 n} {y y' : A.E (n+2) 0 n}
    (hn : 0 ≤ n) (s : Survives A 0 n x y) (t : Survives A 0 n x y') : y = y' := by
  obtain ⟨z,hz,rfl,hs⟩ := s
  obtain ⟨w,hw,rfl,ht⟩ := t
  suffices aux : ∀ i, 2 ≤ i → i ≤ n+2 → z i = w i from aux _ (by omega) le_rfl
  intro i hi hu
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, i = 2 + k := ⟨(i-2).toNat, by omega⟩
  clear hi
  induction k with
  | zero => rw [Nat.cast_zero,add_zero,hz,hw]
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc] at hu ⊢
    obtain ⟨a,ha,ea⟩ := hs (2+k) (by omega) (by omega)
    obtain ⟨b,hb,eb⟩ := ht (2+k) (by omega) (by omega)
    rw [← ea, ← eb, show a = b from Subtype.ext (ha.trans ((ih (by omega)).trans hb.symm))]

lemma full (h : SingleColumn A) (hn : 0 ≤ n) (x : T n) : x ∈ C.F 0 n := by
  suffices aux : ∀ k : ℕ, x ∈ C.F k n → x ∈ C.F 0 n by
    apply aux n.toNat
    rw [C.full _ _ hn (by omega)]
    trivial
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hx
    apply ih
    have e := (C.ker _ _ hn ⟨x,hx⟩).mp
    let := vanish A h (k+1 : ℕ) n (by omega) (n+2) (by omega)
    simpa using e (Subsingleton.elim _ _)
open HSerreH HFiberSystem.Spec
open P202Specs.SingularChains (Simplex simplexEquiv face)

variable {M : Type v} [AddCommGroup M] {r : Rules.{u,v}} {X Y : Fibration.{u}}
    {S : Sequence M X r} {U : Sequence M Y r}

lemma natural {g : Square X Y} {f : PageMap S.pages U.pages}
    (hf : Natural S U g f) (hn : 0 ≤ n)
    {e : S.pages.E 2 0 n →+ S.abut.F 0 n}
    {d : U.pages.E 2 0 n →+ U.abut.F 0 n}
    (he : ∀ x, Survives S.pages 0 n x (S.abut.gr 0 n (e x)))
    (hd : ∀ x, Survives U.pages 0 n x (U.abut.gr 0 n (d x))) (x) :
    (d (f.f 2 0 n x)).val = push M X Y g n (e x).val := by
  let y : U.abut.F 0 n := ⟨_,hf.1 0 n _ (e x).property⟩
  suffices d (f.f 2 0 n x) = y from congrArg Subtype.val this
  apply (grade U.abut hn).injective
  apply unique hn (hd _)
  obtain ⟨z,hz,hl,hs⟩ := he x
  refine ⟨fun i => f.f i 0 n (z i), by dsimp only; rw [hz], ?_, fun i hi hu =>
    f.step _ _ _ hi _ _ (hs i hi hu)⟩
  dsimp only
  rw [hl]
  exact hf.2.1 0 n hn _ _ rfl

open P202.Cellular HCG.Spec HCGMaps HReplacements.Spec C4_2.Spec
abbrev Pt := ULift.{u} Unit
abbrev ptCW : CWStructure Pt.{u} where
  Cell n := ULift.{u} (PLift (n = 0))
  characteristic _ _ := ContinuousMap.const _ default
  hausdorff := inferInstance
  interior_embedding n c := by
    obtain rfl : n = 0 := c.down.down
    exact Topology.IsEmbedding.of_leftInverse
      (f := fun _ => (⟨0,by simp⟩ : OpenDisk 0))
      (fun _ => Subsingleton.elim _ _) continuous_const continuous_const
  disjoint_interiors := by
    rintro ⟨i,a⟩ _ ⟨j,b⟩ _ h
    obtain rfl : i = 0 := a.down.down
    obtain rfl : j = 0 := b.down.down
    exact (h (congrArg (Sigma.mk 0) (show a = b from Subsingleton.elim (α := ULift (PLift (0 = 0))) a b))).elim
  cover := Set.eq_univ_of_forall fun x =>
    Set.mem_iUnion.mpr ⟨0,Set.mem_iUnion.mpr ⟨⟨⟨rfl⟩⟩,⟨⟨0,by simp⟩,Subsingleton.elim _ _⟩⟩⟩
  boundary_lands n c := by
    obtain rfl : n = 0 := c.down.down
    rintro ⟨x,hx⟩ _
    simp [Subsingleton.elim x 0] at hx
  closure_finite n c := by
    obtain rfl : n = 0 := c.down.down
    exact ⟨{⟨0,c⟩}, fun x _ => Set.mem_iUnion₂.mpr
      ⟨⟨0,c⟩,by simp, ⟨⟨0,by simp⟩,Subsingleton.elim _ _⟩⟩⟩
  weak_topology A := ⟨fun h n c => h.preimage continuous_const,
    fun _ => isClosed_discrete _⟩
  attachment_quotient n := by
    apply IsOpenMap.isQuotientMap (fun s _ => isOpen_discrete _)
      (continuous_of_const fun _ _ => Subsingleton.elim _ _)
    intro x
    cases n with
    | zero => exact ⟨.inr ⟨⟨⟨rfl⟩⟩,⟨0,by simp⟩⟩,Subsingleton.elim _ _⟩
    | succ n =>
      exact ⟨.inl ⟨default,Set.mem_iUnion.mpr ⟨0,Set.mem_iUnion.mpr ⟨Nat.zero_lt_succ _,
        Set.mem_iUnion.mpr ⟨⟨⟨rfl⟩⟩,⟨⟨0,by simp⟩,rfl⟩⟩⟩⟩⟩,Subsingleton.elim _ _⟩

def point (Z : TopCat.{u}) [Generated Z] : Fibration.{u} where
  E := Z
  B := TopCat.of Pt
  cw := ptCW
  s := ContinuousMap.const _ default
  serre := by
    intro m h f _
    exact ⟨⟨_,f.continuous.comp (continuous_fst.comp forgetContinuous)⟩,
      fun _ => rfl,fun _ _ => Subsingleton.elim _ _⟩

open JointTopology.LocalSystems JointTopology.LocalHomology
open Top03Specs.LocalSingular (vertex postcompose simplexArrow)
open scoped Classical DirectSum
variable (R : Rules.{u,v}) {B Y' : TopCat.{u}} (L : System.{0,max u v} ℤ B)

abbrev LC := chains R (emptyPair B) L

def zeroCycles (D : ChainComplex (ModuleCat.{w} ℤ) ℕ) :
    D.cycles 0 ≅ D.X 0 := D.iCyclesIso 0 _ rfl (D.shape _ _ (by simp))

def project (D : ChainComplex (ModuleCat.{w} ℤ) ℕ) : D.X 0 ⟶ D.homology 0 :=
  (zeroCycles D).inv ≫ D.homologyπ 0

lemma project_nat {D E : ChainComplex (ModuleCat.{w} ℤ) ℕ} (f : D ⟶ E) :
    project D ≫ homologyMap f 0 = f.f 0 ≫ project E := by
  rw [← cancel_epi (zeroCycles D).hom]
  simp only [project,← Category.assoc,Iso.hom_inv_id,Category.id_comp]
  simp only [Category.assoc]
  change _ = D.iCycles 0 ≫ _ ≫ _
  rw [← cyclesMap_i_assoc, homologyπ_naturality]
  change _ = cyclesMap f 0 ≫ (zeroCycles E).hom ≫ _
  simp

lemma project_ker (D : ChainComplex (ModuleCat.{w} ℤ) ℕ) (x : D.X 0) :
    project D x = 0 ↔ ∃ y, D.d 1 0 y = x := by
  let C := ShortComplex.mk (D.toCycles 1 0) (D.homologyπ 0) (D.toCycles_comp_homologyπ _ _)
  have hex : C.Exact := C.exact_of_g_is_cokernel (D.homologyIsCokernel 1 0 (by simp))
  have he (y) : D.d 1 0 y = x ↔ D.toCycles 1 0 y = (zeroCycles D).inv x := by
    rw [← (ModuleCat.mono_iff_injective (zeroCycles D).hom).mp inferInstance |>.eq_iff
      (a := D.toCycles 1 0 y), Iso.inv_hom_id_apply]
    change _ ↔ D.iCycles 0 _ = _
    rw [← ModuleCat.comp_apply,toCycles_i]
  simp_rw [he]
  constructor
  · exact C.moduleCat_exact_iff.mp hex _
  · rintro ⟨y,hy⟩
    rw [project,ModuleCat.comp_apply,← hy,← ModuleCat.comp_apply,toCycles_comp_homologyπ]
    rfl


def constS (n : ℕ) (b : B) : Simplex B n :=
  (simplexEquiv B n).symm (ContinuousMap.const _ b)

abbrev elem {R₀ : Type} [CommRing R₀] (L : System.{0,max u v} R₀ B) {i : ℕ} (s : Simplex B i) :=
  (supported (emptyPair B) L i).mkQ.comp (generator L s)

def enter (b : B) : L.obj ⟨b⟩ →+ (LC R L).homology 0 :=
  (project (LC R L)).hom.toAddMonoidHom.comp (elem L (constS 0 b)).toAddMonoidHom

abbrev quot {R₀ : Type} [CommRing R₀] (L : System.{0,max u v} R₀ B) (i : ℕ) :=
  (supported (emptyPair B) L i).mkQ.toAddMonoidHom

lemma quotOnto {R₀ : Type} [CommRing R₀] (L : System.{0,max u v} R₀ B) (i : ℕ) :
    Function.Surjective (quot L i) := (supported (emptyPair B) L i).mkQ_surjective

lemma quotInj {R₀ : Type} [CommRing R₀] (L : System.{0,max u v} R₀ B) (i : ℕ) :
    Function.Injective (quot L i) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  have he : supported (emptyPair B) L i ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,hs,_⟩
    exact (hs (Top03Specs.LocalSingular.initial _)).elim
  exact he ((Submodule.Quotient.mk_eq_zero _).mp hx)

lemma enter_nat {N : System.{0,max u v} ℤ Y'} (g : C(B,Y'))
    (a : L ⟶ pullback (TopCat.ofHom g) N) (b : B) (x : L.obj ⟨b⟩) :
    homologyMap (cov R (baseMap (B := B) (Y := Y') g) a) 0 (enter R L b x) =
      enter R N (g b) (a.app ⟨b⟩ x) := by
  let f := cov R (baseMap (B := B) (Y := Y') g) a
  change homologyMap f 0 (project _ (elem L (constS 0 b) x)) = _
  rw [← ModuleCat.comp_apply,project_nat,ModuleCat.comp_apply]
  change project (LC R N) (quot N 0 (LocalSystems.push (TopCat.ofHom g) a 0
    (generator L (constS 0 b) x))) = _
  unfold LocalSystems.push generator
  rw [DirectSum.toModule_lof]
  rfl

lemma all_zero (s : Simplex B 0) : s = constS 0 (vertex s 0) := by
  apply (simplexEquiv B 0).injective
  ext x
  exact congrArg (simplexEquiv B 0 s) (Subsingleton.elim _ _)


lemma generates {P : AddSubgroup ((LC R L).homology 0)}
    (h : ∀ b x, enter R L b x ∈ P) (z) : z ∈ P := by
  obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective (project (LC R L))).mp
    (by unfold project; infer_instance) z
  obtain ⟨x,rfl⟩ := quotOnto L 0 x
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add]; exact P.add_mem hx hy
  | of s a =>
    change project (LC R L) (elem L s a) ∈ P
    have aux (t : Simplex B 0) (b : B) (e : t = constS 0 b) (y : LocalSystems.Fiber L t) :
        project (LC R L) (elem L t y) ∈ P := by
      subst t
      exact h b y
    exact aux s _ (all_zero s) a

def loops (b : B) : AddSubgroup (L.obj ⟨b⟩) :=
  AddSubgroup.closure {y | ∃ (g : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b)
    (x : L.obj ⟨b⟩), y = L.map g x - x}

lemma loops_lift (b : B) (c : FundamentalGroupoid B) (f g : c ⟶ ⟨b⟩) (x : L.obj c) :
    QuotientAddGroup.mk' (loops L b) (L.map f x) =
    QuotientAddGroup.mk' (loops L b) (L.map g x) := by
  rw [← sub_eq_zero,← map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  apply AddSubgroup.subset_closure
  refine ⟨inv g ≫ f,L.map g x,?_⟩
  rw [← ModuleCat.comp_apply, ← L.map_comp, IsIso.hom_inv_id_assoc]

variable (b : B) (paths : ∀ x : FundamentalGroupoid B, x ⟶ ⟨b⟩)
def sumToBase : Chain L 0 →+ (L.obj ⟨b⟩ ⧸ loops L b) :=
  DirectSum.toAddMonoid fun s => (QuotientAddGroup.mk' (loops L b)).comp
    (L.map (paths ⟨vertex s 0⟩)).hom.toAddMonoidHom

lemma sum_gen (s : Simplex B 0) (x : LocalSystems.Fiber L s) :
    sumToBase L b paths (generator L s x) =
      QuotientAddGroup.mk' (loops L b) (L.map (paths ⟨vertex s 0⟩) x) := by
  unfold sumToBase
  change DirectSum.toAddMonoid _ (DirectSum.of (fun t : Simplex B 0 => LocalSystems.Fiber L t) s x) = _
  rw [DirectSum.toAddMonoid_of]
  rfl

lemma kills (y : Chain L 1) : sumToBase L b paths (boundary L 0 y) = 0 := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | of s x =>
    change sumToBase L b paths (boundary L 0 (generator L s x)) = 0
    have e : boundary L 0 (generator L s x) =
        generator L (face 0 s) (faceTransport L 0 s x) -
        generator L (face 1 s) (faceTransport L 1 s x) := by
      unfold boundary generator
      rw [DirectSum.toModule_lof]
      simp [Fin.sum_univ_two, sub_eq_add_neg]
    rw [e,map_sub,sum_gen,sum_gen,sub_eq_zero]
    have h := loops_lift L b ⟨vertex s 0⟩
      (simplexArrow (SimplexCategory.δ 0).op s ≫ paths _)
      (simplexArrow (SimplexCategory.δ 1).op s ≫ paths _) x
    rw [L.map_comp,L.map_comp] at h
    exact h

include paths in
lemma ker_le : (enter R L b).ker ≤ loops L b := by
  intro x hx
  obtain ⟨y,hy⟩ := (project_ker (LC R L) (elem L (constS 0 b) x)).mp hx
  obtain ⟨c,rfl⟩ := quotOnto L 1 y
  have e : boundary L 0 c = generator L (constS 0 b) x := quotInj L 0 hy
  have h := kills L b paths c
  rw [e,sum_gen] at h
  have t := loops_lift L b ⟨b⟩ (paths ⟨b⟩) (𝟙 _) x
  rw [L.map_id] at t
  exact (QuotientAddGroup.eq_zero_iff _).mp (t.symm.trans h)

lemma bd {R₀ : Type} [CommRing R₀] (N : System.{0,max u v} R₀ B) (i : ℕ)
    (s : Simplex B (i+1)) (x : LocalSystems.Fiber N s) :
    boundary N i (generator N s x) =
      ∑ j : Fin (i+2), (-1 : ℤ)^j.val • generator N (face j s) (faceTransport N j s x) := by
  unfold boundary generator
  rw [DirectSum.toModule_lof,LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,LinearMap.comp_apply]
  rfl

lemma pointBoundary {Z : TopCat.{u}} [Subsingleton Z]
    (N : System.{0,max u v} ℤ Z) (z : Z) (i : ℕ) (x : N.obj ⟨z⟩) :
    (LC R N).d (i+1) i (elem N (constS (i+1) z) x) =
    (if Even i then 0 else elem N (constS i z) x) := by
  have e (j : Fin (i+2)) : faceTransport N j (constS (i+1) z) x = (x : N.obj ⟨z⟩) := by
    have t : (simplexArrow (SimplexCategory.δ j).op (constS (i+1) z) :
        FundamentalGroupoid.mk z ⟶ FundamentalGroupoid.mk z) = 𝟙 _ := by
      apply Quotient.sound
      apply Path.Homotopic.refl
    change N.map (simplexArrow (SimplexCategory.δ j).op (constS (i+1) z)) x = _
    rw [t,N.map_id]
    rfl
  simp only [LC,chains,ChainComplex.of_d]
  change quot N i (boundary N i (generator N (constS (i+1) z) x)) = _
  rw [bd]
  have eq (j : Fin (i+2)) : generator N (face j (constS (i+1) z)) (faceTransport N j (constS (i+1) z) x) = generator N (constS i z) x := congrArg (generator N (constS i z)) (e j)
  simp_rw [eq]
  rw [← Finset.sum_smul,Fin.sum_neg_one_pow]
  simp only [Nat.even_add_one,not_not]
  split <;> simp [quot,elem]

lemma pointRep {Z : TopCat.{u}} [Subsingleton Z]
    (N : System.{0,max u v} ℤ Z) (z : Z) (i : ℕ) (y : (LC R N).X i) :
    ∃ x : N.obj ⟨z⟩, elem N (constS i z) x = y := by
  obtain ⟨c,rfl⟩ := quotOnto N i y
  induction c using DirectSum.induction_on with
  | zero => exact ⟨0,by rw [map_zero,map_zero]⟩
  | add c d hc hd =>
    obtain ⟨x,hx⟩ := hc
    obtain ⟨y,hy⟩ := hd
    exact ⟨x+y,by rw [map_add,hx,hy,map_add]⟩
  | of s a =>
    have e : s = constS i z := (simplexEquiv Z i).injective (by ext; exact Subsingleton.elim _ _)
    subst s
    exact ⟨a,rfl⟩

lemma pointVanish {Z : TopCat.{u}} [Subsingleton Z]
    (N : System.{0,max u v} ℤ Z) (z : Z) (i : ℕ) :
    Subsingleton ((LC R N).homology (i+1)) := by
  let D := LC R N
  suffices ∀ a : D.homology (i+1), a = 0 from ⟨fun a b => (this a).trans (this b).symm⟩
  intro a
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective (D.homologyπ (i+1))).mp inferInstance a
  obtain ⟨x,hx⟩ := pointRep R N z (i+1) (D.iCycles _ y)
  by_cases he : Even i
  · have h : D.toCycles (i+2) (i+1) (elem N (constS (i+2) z) x) = y := by
      apply (ModuleCat.mono_iff_injective (D.iCycles _)).mp inferInstance
      rw [← ModuleCat.comp_apply,toCycles_i,← hx]
      simpa [Nat.even_add_one,he] using pointBoundary R N z (i+1) x
    rw [← h,← ModuleCat.comp_apply,toCycles_comp_homologyπ]
    rfl
  · have h : elem N (constS i z) x = 0 := by
      have e := pointBoundary R N z i x
      rw [ite_eq_right he,hx,← ModuleCat.comp_apply,iCycles_d] at e
      exact e.symm
    have eq : generator N (constS i z) x = 0 :=
      quotInj N i (h.trans (map_zero (quot N i)).symm)
    have ex : x = 0 := DirectSum.of_injective (β := fun s : Simplex Z i => LocalSystems.Fiber N s)
      (constS i z) (eq.trans (map_zero _).symm)
    rw [ex,map_zero] at hx
    rw [show y = 0 from (ModuleCat.mono_iff_injective (D.iCycles _)).mp inferInstance
      (hx.symm.trans (map_zero _).symm),map_zero]


end
section
open HSerreH HFiberSystem.Spec
open P202.Cellular HCG.Spec HCGMaps HReplacements.Spec C4_2.Spec
open JointTopology.LocalSystems JointTopology.LocalHomology
open scoped Classical DirectSum
variable {M : Type v} [AddCommGroup M] {r : Rules.{u,v}} {X Y : Fibration.{u}}
variable (R : Rules.{u,v}) {B : TopCat.{u}} (L : System.{0,max u v} ℤ B) (b : B)
variable (homot : homotopyType.{0,max u v,u})
include homot in
lemma along {c : B} (g : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk c)
    (x : L.obj ⟨b⟩) : enter R L b x = enter R L c (L.map g x) := by
  obtain ⟨p⟩ := g
  let Z := TopCat.of Pt.{u}
  let f := baseMap (B := Z) (Y := B) (ContinuousMap.const _ b)
  let k := baseMap (B := Z) (Y := B) (ContinuousMap.const _ c)
  let J : ContinuousMap.Homotopy f.map.hom k.map.hom :=
    { toFun := fun y => p y.1
      continuous_toFun := p.continuous.comp continuous_fst
      map_zero_left := fun _ => p.source
      map_one_left := fun _ => p.target }
  let N := pullback f.map L
  let a : N ⟶ pullback f.map L := 𝟙 _
  have h := (homot R N L f k J (fun t y => y.property.elim) 0).1 a
  have e := congrArg (fun m => ModuleCat.Hom.hom m (enter R N (default : Pt) x)) h
  exact (enter_nat R N (N := L) (ContinuousMap.const _ b) a default x).symm.trans
    (e.trans (enter_nat R N (N := L) (ContinuousMap.const _ c)
      (a ≫ (homotopyIso J L).hom) default x))

include homot in
lemma coinvariants [PathConnectedSpace B] :
    Function.Surjective (enter R L b) ∧ (enter R L b).ker = loops L b := by
  let t (c : FundamentalGroupoid B) : c ⟶ ⟨b⟩ :=
    FundamentalGroupoid.fromPath ⟦PathConnectedSpace.somePath c.as b⟧
  constructor
  · intro y
    change y ∈ (enter R L b).range
    exact generates R L (P := (enter R L b).range) (fun c x => ⟨_,(along R L c homot (t ⟨c⟩) x).symm⟩) y
  · refine le_antisymm (ker_le R L b t) ((AddSubgroup.closure_le _).mpr ?_)
    rintro _ ⟨g,x,rfl⟩
    change enter R L b (L.map g x - x) = 0
    rw [map_sub,← along R L b homot g,sub_self]

include homot in
lemma pointEnter {Z : TopCat.{u}} [Subsingleton Z] (N : System.{0,max u v} ℤ Z) (z : Z) :
    Function.Bijective (enter R N z) := by
  let : Nonempty Z := ⟨z⟩
  have h := coinvariants R N z homot
  refine ⟨(injective_iff_map_eq_zero _).2 ?_,h.1⟩
  have e : loops N z ≤ ⊥ := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨g,x,rfl⟩
    have eg : g = 𝟙 _ := by
      obtain ⟨p⟩ := g
      exact congrArg (fun t : Path z z => FundamentalGroupoid.fromPath ⟦t⟧)
        (show p = Path.refl z by ext; exact Subsingleton.elim _ _)
    rw [eg,N.map_id]
    exact sub_self x
  exact fun x hx => e (h.2 ▸ (show x ∈ (enter R N z).ker from hx))

variable (S : Sequence M X r) (n : ℕ)
abbrev stalk {M : Type v} [AddCommGroup M] (n : ℕ) (b : X.B) := (H M n).obj (TopCat.of (hofib X.s b))

def reindex (A : Pages.{w}) {i j : ℤ} (h : i = j) : A.E 2 0 i ≃+ A.E 2 0 j :=
  h ▸ AddEquiv.refl _

lemma reindex_nat {A B : Pages.{w}} (f : PageMap A B) {i j : ℤ} (h : i = j) (x) :
    f.f 2 0 j (reindex A h x) = reindex B h (f.f 2 0 i x) := by
  subst j
  rfl

def second0 := (S.second 0 n).symm.trans (reindex S.pages (zero_add (n:ℤ)))
def input (b : X.B) : stalk (M := M) (X := X) n b →+ S.pages.E 2 0 n :=
  (second0 S n).toAddMonoidHom.comp (enter r (system (S.act n)) b)

lemma input_nat (U : Sequence M Y r) (g : Square X Y) (f : PageMap S.pages U.pages)
    (hf : Natural S U g f) (b : X.B) :
    ∃ F : C(hofib X.s b,hofib Y.s (g.b b)),
      (∀ x, F x = image X.s Y.s g.e g.b g.w x) ∧
      ∀ x, f.f 2 0 n (input S n b x) = input U n (g.b b) ((H M n).map (TopCat.ofHom F) x) := by
  obtain ⟨F,a,hF,ha,he⟩ := hf.2.2 n
  refine ⟨F b,hF b,fun x => ?_⟩
  simp only [input,second0,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.trans_apply]
  refine (reindex_nat f (zero_add (n:ℤ)) _).trans ?_
  apply congrArg (reindex U.pages (zero_add (n:ℤ)))
  apply (U.second 0 n).injective
  refine (he 0 _).trans ?_
  rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
  exact (enter_nat r (system (S.act n)) (N := system (U.act n)) g.b a b x).trans
    (congrArg (enter r (system (U.act n)) (g.b b)) (by rw [ha]; rfl))

lemma collapsed {Z : TopCat.{u}} [Generated Z] (W : Sequence M (point Z) r) :
    SingleColumn W.pages := by
  intro p m hp
  by_cases h : m < p
  · exact W.pages.quadrant _ _ _ le_rfl (.inr h)
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, p = (↑(k+1 : ℕ) : ℤ) := ⟨(p-1).toNat,by omega⟩
  obtain ⟨q,rfl⟩ : ∃ q : ℕ, m = (↑(k+1 : ℕ) : ℤ) + q := ⟨(m-k-1).toNat,by omega⟩
  have h0 := pointVanish r (Z := TopCat.of Pt) (system (W.act q)) default k
  exact ⟨fun x y => (W.second _ _).injective (h0.elim _ _)⟩

variable (Z : TopCat.{u}) [Generated Z]

def sectionPt : Z ⟶ TopCat.of (hofib (point Z).s (default : Pt)) :=
  TopCat.ofHom ⟨fun x => HCG.forgetK.symm ⟨constantPath (point Z).s x,rfl⟩,
    liftContinuous ((HReplacements.continuous_constantPath (point Z).s).subtype_mk _)⟩

instance : IsIso (sectionPt Z) := by
  let t : TopCat.of (hofib (point Z).s (default : Pt)) ⟶ Z := TopCat.ofHom
    ⟨fun x => pathSource (point Z).s (HCG.forgetK x).val,
      (HReplacements.continuous_pathSource (point Z).s).comp
        (continuous_subtype_val.comp forgetContinuous)⟩
  refine ⟨t,rfl,?_⟩
  apply TopCat.ext
  intro x
  apply HCG.forgetK.injective
  apply Subtype.ext
  apply HCG.forgetK.injective
  apply Subtype.ext
  apply Prod.ext rfl
  apply HCG.forgetK.injective
  ext
  exact Subsingleton.elim (α := Pt) _ _

variable (D : ∀ X : Fibration.{u}, Sequence M X r)

def edge := (makeEdge S.abut (n := (n:ℤ)) (by omega)).choose

def comparePoint : (H M n).obj Z →+ C4_4.HSpace M Z n :=
  ((D (point Z)).abut.F 0 n).subtype.comp ((edge (D (point Z)) n).comp
    ((input (D (point Z)) n (default : Pt)).comp
      ((H M n).map (sectionPt Z)).hom.toAddMonoidHom))

include homot in
lemma compare_bij : Function.Bijective (comparePoint n Z D) := by
  let W := D (point Z)
  have h := collapsed W
  have h1 : Function.Bijective ((W.abut.F 0 n).subtype) :=
    ⟨Subtype.val_injective,fun y => ⟨⟨y,full W.abut h (by omega) y⟩,rfl⟩⟩
  have h2 : Function.Bijective (edge W n) :=
    (makeEdge W.abut (n := (n:ℤ)) (by omega)).choose_spec.2 h
  have h3 : Function.Bijective (input W n (default : Pt)) :=
    (second0 W n).bijective.comp (pointEnter r homot (Z := TopCat.of Pt)
      (system (W.act n)) default)
  exact h1.comp (h2.comp (h3.comp ((ConcreteCategory.isIso_iff_bijective _).mp
    (inferInstance : IsIso ((H M n).map (sectionPt Z))))))

variable (maps : ∀ {X Y} (g : Square X Y), ∃ f : PageMap (D X).pages (D Y).pages,
    Natural (D X) (D Y) g f)
include maps in
lemma onPoint (g : Square (point Z) X)
    (j : Z ⟶ TopCat.of (hofib X.s (g.b (default : Pt))))
    (hj : ∀ x, image (point Z).s X.s g.e g.b g.w (sectionPt Z x) = j x)
    (x : (H M n).obj Z) :
    (edge (D X) n (input (D X) n (g.b (default : Pt)) ((H M n).map j x))).val =
      push M _ _ g n (comparePoint n Z D x) := by
  obtain ⟨f,hf⟩ := maps g
  obtain ⟨F,hF,ht⟩ := input_nat (D (point Z)) n (D X) g f hf (default : Pt)
  have eq : sectionPt Z ≫ TopCat.ofHom F = j :=
    TopCat.ext fun y => (hF _).trans (hj y)
  have e := natural hf (n := (n:ℤ)) (by omega)
    (e := edge (D (point Z)) n) (d := edge (D X) n)
    (makeEdge _ (n := (n:ℤ)) (by omega)).choose_spec.1 (makeEdge _ (n := (n:ℤ)) (by omega)).choose_spec.1
    (input (D (point Z)) n (default : Pt) ((H M n).map (sectionPt Z) x))
  rw [ht,← ModuleCat.comp_apply,← Functor.map_comp,eq] at e
  exact e

include maps in
lemma compare_nat {W : TopCat.{u}} [Generated W] (g : Z ⟶ W) (x : (H M n).obj Z) :
    comparePoint n W D ((H M n).map g x) =
      homologyMap ((K M).map g) (n:ℤ) (comparePoint n Z D x) := by
  let sq : Square (point Z) (point W) := ⟨g.hom,ContinuousMap.id _,fun _ => rfl⟩
  have e := onPoint n Z D maps sq (g ≫ sectionPt W) (fun _ => rfl) x
  rw [Functor.map_comp,ModuleCat.comp_apply] at e
  exact e

include maps homot in
lemma mapLoops (b : X.B) :
    (loops (system ((D X).act n)) b).map
      (comparePoint n (TopCat.of (hofib X.s b)) D) = relations (D X) b n := by
  unfold loops relations
  rw [AddMonoidHom.map_closure]
  apply congrArg AddSubgroup.closure
  ext y
  constructor
  · rintro ⟨_,⟨⟨g⟩,x,rfl⟩,rfl⟩
    refine ⟨g,comparePoint n (TopCat.of (hofib X.s b)) D x,?_⟩
    rw [map_sub]
    exact congrArg (fun t => t - comparePoint n (TopCat.of (hofib X.s b)) D x)
      (compare_nat n (TopCat.of (hofib X.s b)) D maps (TopCat.ofHom ((D X).T g)) x)
  · rintro ⟨g,x,rfl⟩
    obtain ⟨z,rfl⟩ := (compare_bij homot n (TopCat.of (hofib X.s b)) D).2 x
    refine ⟨_,⟨FundamentalGroupoid.fromPath ⟦g⟧,z,rfl⟩,?_⟩
    rw [map_sub]
    exact congrArg (fun t => t - comparePoint n (TopCat.of (hofib X.s b)) D z)
      (compare_nat n (TopCat.of (hofib X.s b)) D maps (TopCat.ofHom ((D X).T g)) z)

include maps homot in
lemma build (b : X.B) (cmp : comparisonType.{u,v})
    (loc : LocallyPathConnectedSpace X.B) : Column (D X) b n := by
  let W := D X
  let Z := TopCat.of (hofib X.s b)
  let E := TopCat.of (HFiberWeak.Spec.Fiber X.s b)
  let e : (H M n).obj Z ≃+ FiberGroup M X b n :=
    AddEquiv.ofBijective (comparePoint n Z D) (compare_bij homot n Z D)
  obtain ⟨j,hj,_⟩ := cmp X.s X.serre b
  let k : C(E,X.E) := ⟨fun x => (HCG.forgetK x).val,continuous_subtype_val.comp forgetContinuous⟩
  let g : Square (point E) X := ⟨k,ContinuousMap.const _ b,fun x => (HCG.forgetK x).property⟩
  let a := (input W n b).comp e.symm.toAddMonoidHom
  refine ⟨edge W n,a,j,TopCat.ofHom k,hj,fun _ => rfl,
    (makeEdge _ (n := (n:ℤ)) (by omega)).choose_spec.1,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := (compare_bij homot n E D).2 y
    have he : e.symm (homologyMap ((K M).map (TopCat.ofHom j)) (n:ℤ)
        (comparePoint n E D x)) = (H M n).map (TopCat.ofHom j) x :=
      e.symm_apply_eq.mpr (compare_nat n E D maps (TopCat.ofHom j) x).symm
    have h (x : E) : image (point E).s X.s g.e g.b g.w (sectionPt E x) = j x := by
      apply HCG.forgetK.injective
      apply Subtype.ext
      refine Eq.trans ?_ (hj x).symm
      apply HCG.forgetK.injective
      apply Subtype.ext
      apply Prod.ext
      · rfl
      apply HCG.forgetK.injective
      apply ContinuousMap.ext
      intro t
      exact (HCG.forgetK x).property.symm
    change (edge W n (input W n b (e.symm _))).val = _
    rw [he]
    exact onPoint n E D maps g (TopCat.ofHom j) h x
  · intro hc
    let : PathConnectedSpace X.B := PathConnectedSpace.of_locallyPathConnectedSpace
    obtain ⟨hs,hk⟩ := coinvariants r (system (W.act n)) b homot
    constructor
    · exact ((second0 W n).surjective.comp hs).comp e.symm.surjective
    · rw [← mapLoops homot n D maps b,← hk]
      ext x
      change second0 W n (enter r (system (W.act n)) b (e.symm x)) = 0 ↔
        ∃ y, y ∈ (enter r (system (W.act n)) b).ker ∧ e y = x
      rw [map_eq_zero_iff _ (second0 W n).injective]
      exact ⟨fun h => ⟨_,h,e.apply_symm_apply x⟩,by
        rintro ⟨y,hy,rfl⟩
        rw [e.symm_apply_apply]
        exact hy⟩

end
end FiberEdge

theorem column : columnType.{u,v} := by
  intro M _ r D maps _ X _ n b _
  exact FiberEdge.build LocalHomology.homotopy n D maps b HFiberSystem.comparison
    (JointTopology.CWTopology.localPaths X.B)

end JointTopology.Homotopy.HInfiniteSerre
