import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Compactness
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Triangles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_4
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.CWReplacement.Specs JointGeometry.StableWedges.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open scoped DirectSum unitInterval
universe u
namespace IndexGeometry.TOP05.Compactness
open Spaces IndexGeometry.TOP05.Sequential TriangleSpec CompactSpec
set_option maxHeartbeats 800000

theorem derivedWedge : CompactSpec.derivedWedge.{u} := by
  intro J E
  choose C q h using fun i => JointGeometry.CWReplacement.cwReplacement (E i)
  have hw := fun i => (h i).1
  have iq (i : J) : IsIso (L.map (q i)) :=
    convenientStableEquivalence.Q_inverts _ (h i).2.2
  let b := fun i => L.map (convenientWedgeSummand C i)
  let a := fun i => inv (L.map (q i)) ≫ b i
  obtain ⟨hc⟩ := JointGeometry.StableWedges.wedgeCoproduct C hw
  refine ⟨C,q,fun i => ⟨hw i,(h i).2.2⟩,JointGeometry.StableWedges.wedgePi C hw,
    a,fun i => IsIso.hom_inv_id_assoc _ _,⟨?_⟩⟩
  refine Cofan.IsColimit.mk _ (fun s => Cofan.IsColimit.desc hc
    (fun i => L.map (q i) ≫ s.inj i)) ?_ ?_
  · intro s i
    change (inv (L.map (q i)) ≫ _) ≫ _ = _
    rw [Category.assoc]
    exact (congrArg (inv (L.map (q i)) ≫ ·) (Cofan.IsColimit.fac hc (fun k => L.map (q k) ≫ s.inj k) i)).trans (IsIso.inv_hom_id_assoc _ _)
  · intro s m hm
    apply Cofan.IsColimit.hom_ext hc
    intro i
    rw [Cofan.IsColimit.fac,← hm i]
    change b i ≫ m = L.map (q i) ≫ (inv (L.map (q i)) ≫ b i) ≫ m
    simp

lemma retract {A B : stableCategory.{u}} (h : Compact A) (i : B ⟶ A) (r : A ⟶ B)
    (hr : i ≫ r = 𝟙 B) : Compact B := by
  intro J D c hc f
  obtain ⟨s,hs⟩ := h c hc (r ≫ f)
  refine ⟨s,fun g k e => ?_⟩
  simpa only [← Category.assoc,hr,Category.id_comp] using
    congrArg (i ≫ ·) (hs g k e)

lemma iso {A B : stableCategory.{u}} (h : Compact A) (i : A ≅ B) : Compact B :=
  retract h i.inv i.hom i.inv_hom_id

lemma sphereCompact {A : stableCategory.{u}} (ha : Sphere A) : Compact A := by
  classical
  obtain ⟨S,j,hS,⟨a⟩⟩ := ha
  obtain ⟨T,hT,p,e⟩ := Triangles.spheres.{u}
  have st : S = T := by
    cases S; cases T; congr; exact hS.trans hT.symm
  subst S
  suffices h : Compact (L.obj (convenientShift j T)) from fun {_ _} => iso h a.symm
  let := p
  obtain ⟨v,hv⟩ := e j
  intro J D c hc f
  choose E he using fun i => (Localization.Construction.objEquiv
    convenientStableEquivalence).surjective (D i)
  change ∀ i, L.obj (E i) = D i at he
  have hd : (fun i => L.obj (E i)) = D := funext he
  subst D
  obtain ⟨C,q,_,w,b,hb,⟨hc'⟩⟩ := derivedWedge E
  let d := Cofan.mk _ b
  change IsColimit d at hc'
  let m := hc.desc d
  let r := hc'.desc c
  have mr : m ≫ r = 𝟙 c.pt := by
    apply Cofan.IsColimit.hom_ext hc
    intro i
    rw [← Category.assoc, Cofan.IsColimit.inj_desc _ hc, Cofan.IsColimit.inj_desc _ hc',
      Category.comp_id]
  let W := convenientWedge C
  obtain ⟨x,hx⟩ := (w j).surjective (v W (f ≫ m))
  have hf : f = (v W).symm (wedgePiComparison C j x) ≫ r := by
    rw [hx,AddEquiv.symm_apply_apply,Category.assoc,mr,Category.comp_id]
  rw [hf]
  clear hf hx
  induction x using DirectSum.induction_on with
  | zero => exact ⟨∅,fun _ _ _ => by simp⟩
  | of i z =>
    have hz : (v W).symm (wedgePiComparison C j (DirectSum.of _ i z)) =
        (v (C i)).symm z ≫ L.map (convenientWedgeSummand C i) := by
      apply (v W).injective
      rw [AddEquiv.apply_symm_apply,hv,AddEquiv.apply_symm_apply]
      exact DirectSum.toAddMonoid_of _ _ _
    refine ⟨{i},fun g k h => ?_⟩
    have t : b i ≫ r = c.inj i := Cofan.IsColimit.inj_desc c hc' i
    rw [hz,← hb i]
    simp only [Category.assoc,← Category.assoc (b i),t,h i (Finset.mem_singleton_self i)]
  | add x y ix iy =>
    obtain ⟨s,hs⟩ := ix
    obtain ⟨t,ht⟩ := iy
    refine ⟨s ∪ t,fun g k h => ?_⟩
    simp only [map_add,Preadditive.add_comp,
      hs g k (fun i hi => h i (Finset.mem_union_left _ hi)),
      ht g k (fun i hi => h i (Finset.mem_union_right _ hi))]

open private forwardShift_convenientShift from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

lemma sphereSusp {X : ConvenientSpectrum.{u}} (h : Sphere (L.obj X)) :
    Sphere (L.obj (convenientSuspension X)) := by
  obtain ⟨S,j,hs,⟨i⟩⟩ := h
  obtain ⟨e,⟨a⟩,⟨b⟩⟩ := Triangles.suspensionEquivalence.{u}
  exact ⟨S,j+1,hs,⟨a.app X ≪≫ e.functor.mapIso i ≪≫
    (b.app (convenientShift j S)).symm ≪≫
    L.mapIso (eqToIso (forwardShift_convenientShift S j))⟩⟩

lemma coneCompact {X Y : ConvenientSpectrum.{u}} (a : X ⟶ Y)
    (hx : Sphere (L.obj X)) (hy : Compact (L.obj Y)) :
    Compact (L.obj (convenientMappingCofiber a)) := by
  classical
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let := p
  let i := L.map (convenientCofiberInclusion a)
  let d := L.map (convenientBoundary a)
  intro J D c hc f
  obtain ⟨s,hs⟩ := hy c hc (i ≫ f)
  let k := fun j => if j ∈ s then (0 : D j ⟶ c.pt) else c.inj j
  let q := Cofan.IsColimit.desc hc k
  have hq (j) : c.inj j ≫ q = k j := Cofan.IsColimit.fac hc k j
  have hzero : i ≫ f ≫ q = 0 := by
    rw [← Category.assoc,hs q 0 (fun j hj => by simp [hq,k,hj]),comp_zero]
  obtain ⟨y,hy'⟩ := ((Triangles.exactness p a).2.1 c.pt).1 (f ≫ q) |>.mp hzero
  change d ≫ y = f ≫ q at hy'
  obtain ⟨t,ht⟩ := sphereCompact (sphereSusp hx) c hc y
  refine ⟨s ∪ t,fun g h e => ?_⟩
  have eq : q ≫ (g - h) = g - h := by
    apply Cofan.IsColimit.hom_ext hc
    intro j
    rw [← Category.assoc,hq]
    by_cases hj : j ∈ s
    · simp [k,hj,Preadditive.comp_sub,e j (Finset.mem_union_left _ hj)]
    · simp [k,hj]
  apply sub_eq_zero.mp
  rw [← Preadditive.comp_sub,← eq,← Category.assoc,← hy',Category.assoc,
    Preadditive.comp_sub,ht g h (fun j hj => e j (Finset.mem_union_right _ hj)),
    sub_self,comp_zero]

theorem compactness : CompactSpec.compactness.{u} := by
  intro A h
  suffices k : Compact A from ⟨k,fun _ => retract k⟩
  induction h with
  | zero hz => exact fun _ _ _ => ⟨∅, fun _ _ _ => hz.eq_of_src _ _⟩
  | sphere hs => exact sphereCompact hs
  | iso _ i ih => exact iso ih i
  | attach f hx _ ih => exact coneCompact f hx ih

open JointGeometry.CWReplacement.LoopTelescopeModel Set Topology
open ConnectedLiftSpec (post)
open private telescopeStageBasedMap from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_LoopTelescope

section Telescope
variable {X : BasedSpace.{u}} {Z : ℕ → BasedSpace.{u}}
  (a : ∀ n, BasedMap (Z n) (Z (n+1)))

lemma seam (n : ℕ) (f : BasedMap X (Z n)) :
    (⟦(telescopeStageBasedMap a n).comp f⟧ : Classes X (rawTelescope Z a)) =
      ⟦(telescopeStageBasedMap a (n+1)).comp ((a n).comp f)⟧ := by
  apply Quotient.sound
  refine ⟨{
    toFun := fun v => rawTelescopeStrip a n (v.1, f v.2)
    continuous_toFun := (rawTelescopeStrip a n).continuous.comp
      (continuous_fst.prodMk (f.hom.continuous.comp continuous_snd))
    map_zero_left := fun _ => rfl
    map_one_left := fun x => rawTelescopeStrip_seam n (f x)
    prop' := ?_ }⟩
  rintro t x (rfl : x = X.point)
  change rawTelescopeStrip a n (t,f X.point) = rawTelescopeStrip a n (0,f X.point)
  rw [f.point_eq,rawTelescopeStrip_basepoint,rawTelescopeStrip_basepoint]

variable {B : Type u}
def endpoint (v : ∀ k, Classes X (Z k) → B) (N : ℕ) (g : X → rawTelescope Z a) (b : B) :=
  ∃ k ≤ N, ∃ f : BasedMap X (Z k), (∀ x, rawTelescopeStage a k (f x) = g x) ∧ v k ⟦f⟧ = b

lemma bounded [∀ k, T1Space (Z k)] (N : ℕ) (v : ∀ k, Classes X (Z k) → B)
    (hv : ∀ k (f : BasedMap X (Z k)), v k ⟦f⟧ = v (k+1) ⟦(a k).comp f⟧)
    (H : C(I × X,rawTelescope Z a)) (hH : ∀ t, H (t,X.point) = (rawTelescope Z a).point)
    (hb : range H ⊆ ⋃ k ≤ N, range (rawTelescopeStrip a k))
    (b c : B) (l : endpoint a v N (fun x => H (0,x)) b)
    (r : endpoint a v N (fun x => H (1,x)) c) : b = c := by
  induction N generalizing Z with
  | zero =>
    obtain ⟨j,hj,f,hf,rfl⟩ := l
    obtain ⟨k,hk,g,hg,rfl⟩ := r
    obtain rfl := Nat.eq_zero_of_le_zero hj
    obtain rfl := Nat.eq_zero_of_le_zero hk
    let p := rawTelescopeTailRetraction a
    let i := rawTelescopeStage (tailStep a) 0
    have hi : IsClosedEmbedding i := JointGeometry.CWReplacement.rawTelescopeFirstStage_closedEmbedding
    have hr (z : I × X) : p (H z) ∈ range i := by
      obtain ⟨m,hm,⟨⟨t,y⟩,hy⟩⟩ := mem_iUnion₂.mp (hb (mem_range_self z))
      obtain rfl := Nat.eq_zero_of_le_zero hm
      exact ⟨a 0 y,congrArg p hy⟩
    rw [hv 0 f,hv 0 g]
    apply congrArg (v 1)
    apply Quotient.sound
    refine ⟨{
      toFun := fun z => (hr z).choose
      continuous_toFun := hi.isEmbedding.continuous_iff.mpr
        ((p.hom.continuous.comp H.continuous).congr fun z => (hr z).choose_spec.symm)
      map_zero_left := fun x => hi.injective ((hr (0,x)).choose_spec.trans (congrArg p (hf x).symm))
      map_one_left := fun x => hi.injective ((hr (1,x)).choose_spec.trans (congrArg p (hg x).symm))
      prop' := ?_ }⟩
    rintro t x (rfl : x = X.point)
    exact hi.injective ((hr (t,X.point)).choose_spec.trans
      (congrArg p ((hH t).trans ((hH 0).symm.trans (hf X.point).symm))))
  | succ N ih =>
    let p := rawTelescopeTailRetraction a
    let w := fun k => v (k+1)
    have move (t : I) (d : B) (e : endpoint a v (N+1) (fun x => H (t,x)) d) :
        endpoint (tailStep a) w N (fun x => p (H (t,x))) d := by
      obtain ⟨k,hk,f,hf,rfl⟩ := e
      cases k with
      | zero => exact ⟨0,Nat.zero_le _,(a 0).comp f,fun x => congrArg p (hf x),(hv 0 f).symm⟩
      | succ k => exact ⟨k,Nat.le_of_succ_le_succ hk,f,fun x => congrArg p (hf x),rfl⟩
    refine ih (tailStep a) w (fun k => hv (k+1)) (p.hom.comp H)
      (fun t => (congrArg p (hH t)).trans p.point_eq) ?_ (move 0 b l) (move 1 c r)
    rintro _ ⟨z,rfl⟩
    obtain ⟨k,hk,⟨⟨s,y⟩,hy⟩⟩ := mem_iUnion₂.mp (hb (mem_range_self z))
    cases k with
    | zero => exact mem_iUnion₂.mpr ⟨0,Nat.zero_le _,⟨(0,a 0 y),congrArg p hy⟩⟩
    | succ k => exact mem_iUnion₂.mpr ⟨k,Nat.le_of_succ_le_succ hk,⟨(s,y),congrArg p hy⟩⟩
end Telescope

open FiniteMaps (S adj)
section Transpose
variable (X : Objects.{u}) (E : ConvenientSpectrum.{u})

def curryStage (n k m : ℕ) (h : n + k = m)
    (f : BasedMap (S X.val m) (E.obj.stage m)) :
    BasedMap (S X.val n) (towerStages E.obj n k) := by
  induction k generalizing n with
  | zero => obtain rfl := h; exact f
  | succ k ih => exact adjoint (ih (n+1) (by omega))

def curryEquiv (n k m : ℕ) (h : n + k = m) :
    Term X E m ≃ Classes (S X.val n) (towerStages E.obj n k) := by
  induction k generalizing n with
  | zero => obtain rfl := h; exact Equiv.refl _
  | succ k ih => exact (ih (n+1) (by omega)).trans (adj _ _)

lemma curry_mk (n k m : ℕ) (h : n+k=m) (f : BasedMap (S X.val m) (E.obj.stage m)) :
    curryEquiv X E n k m h ⟦f⟧ = ⟦curryStage X E n k m h f⟧ := by
  induction k generalizing n with
  | zero => obtain rfl := h; rfl
  | succ k ih =>
    change adj (S X.val n) (towerStages E.obj (n+1) k)
      (curryEquiv X E (n+1) k m (by omega) ⟦f⟧) = _
    rw [ih]
    rfl

lemma curry_step (n k m : ℕ) (h : n+k=m) (f : BasedMap (S X.val m) (E.obj.stage m))
    (x : S X.val n) :
    curryStage X E n (k+1) (m+1) (by omega) ((E.obj.structureMap m).comp (suspMap f)) x =
      towerStep E.obj n k (curryStage X E n k m h f x) := by
  induction k generalizing n with
  | zero => obtain rfl := h; exact loop_ext fun _ => rfl
  | succ k ih =>
    apply loop_ext
    intro t
    exact ih (n+1) (by omega) (suspMk _ t x)

lemma curry_nat (Y : Objects.{u}) (F : ConvenientSpectrum.{u})
    (a : suspensionSpectrumOf X ⟶ suspensionSpectrumOf Y) (b : E ⟶ F)
    (n k m : ℕ) (h : n+k=m) (f : BasedMap (S Y.val m) (E.obj.stage m))
    (x : S X.val n) :
    curryStage X F n k m h (((b.hom.level m).comp f).comp (a.hom.level m)) x =
      (loopTowerMap b.hom k).level n (curryStage Y E n k m h f (a.hom.level n x)) := by
  induction k generalizing n with
  | zero => obtain rfl := h; rfl
  | succ k ih =>
    apply loop_ext
    intro t
    have ht : a.hom.level (n+1) (suspMk _ t x) = suspMk _ t (a.hom.level n x) :=
      a.hom.commute n t x
    have eq := ih (n+1) (by omega) (suspMk _ t x)
    rw [ht] at eq
    exact eq

end Transpose

section Stages
variable (X : Objects.{u}) (E : ConvenientSpectrum.{u})

abbrev tr (n : ℕ) := curryEquiv X E 0 n n (Nat.zero_add n)
abbrev cm (n : ℕ) := curryStage X E 0 n n (Nat.zero_add n)
abbrev z := towerStages E.obj 0
abbrev up := towerStep E.obj 0
abbrev raw := omegaRawStage E.obj 0

def send (n : ℕ) (a : Term X E n) : Classes X.val (raw E) :=
  post (telescopeStageBasedMap (up E) n) X.val (tr X E n a)

lemma compat (n : ℕ) (f : BasedMap (S X.val n) (E.obj.stage n)) :
    tr X E (n+1) ⟦(E.obj.structureMap n).comp (suspMap f)⟧ =
      ⟦(up E n).comp (cm X E n f)⟧ := by
  unfold tr
  rw [curry_mk]
  exact congrArg (Quotient.mk _) (BasedMap.ext (curry_step X E 0 n n (Nat.zero_add n) f))

def toRaw : Col X E → Classes X.val (raw E) :=
  Quot.lift (fun p => send X E p.1 p.2) (by
    intro p q h
    cases h with
    | step n f =>
      change send X E n ⟦f⟧ = send X E (n+1) _
      unfold send
      rw [compat]
      unfold tr
      rw [curry_mk]
      exact seam (up E) n (cm X E n f))

def mark (n : ℕ) (f : Classes X.val (z E n)) : Col X E :=
  stage n ((tr X E n).symm f)

lemma mark_step (n : ℕ) (f : BasedMap X.val (z E n)) :
    mark X E n ⟦f⟧ = mark X E (n+1) ⟦(up E n).comp f⟧ := by
  obtain ⟨a,ha⟩ := (tr X E n).surjective ⟦f⟧
  obtain ⟨g,rfl⟩ := Quotient.exists_rep a
  have h : (⟦cm X E n g⟧ : Classes X.val (z E n)) = ⟦f⟧ :=
    (curry_mk X E 0 n n (Nat.zero_add n) g).symm.trans ha
  have h' := congrArg (post (up E n) X.val) h
  change (⟦(up E n).comp (cm X E n g)⟧ : Classes X.val (z E (n+1))) = _ at h'
  unfold mark
  refine (congrArg (stage (X := X) (E := E) n) ((tr X E n).symm_apply_eq.mpr ha.symm)).trans ?_
  refine (Quot.sound (Raise.step (X := X) (E := E) n g)).trans ?_
  exact congrArg (stage (X := X) (E := E) (n+1))
    ((tr X E (n+1)).eq_symm_apply.mpr ((compat X E n g).trans h'))

lemma compactSource (hx : CompactSpec.Fin X) : CompactSpace X.val := by
  obtain ⟨C,h⟩ := hx
  let := C.val
  let : Finite (Σ n, P202.Cellular.Cell X.val n) := h
  constructor
  apply IsCompact.of_isClosed_subset
    (isCompact_iUnion (fun i : Σ n, P202.Cellular.Cell X.val n =>
      isCompact_range (P202.Cellular.characteristic X.val i.1 i.2).continuous)) isClosed_univ
  intro x hx
  rw [← P202.Cellular.CWStructure.cover (X := X.val)] at hx
  obtain ⟨n,j,t,rfl⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion.mpr ⟨⟨n,j⟩,P202.Cellular.interiorInclusion n t,rfl⟩

lemma rawBij (hx : CompactSpec.Fin X) : Function.Bijective (toRaw X E) := by
  let := compactSource X hx
  let : ∀ k, T1Space (z E k) := JointGeometry.CWReplacement.towerStages_t1 E 0
  have repr (a : Col X E) : ∃ n, ∃ f : BasedMap X.val (z E n),
      mark X E n ⟦f⟧ = a ∧ toRaw X E a = ⟦(telescopeStageBasedMap (up E) n).comp f⟧ := by
    induction a using Quot.inductionOn with
    | h p =>
      obtain ⟨n,q⟩ := p
      obtain ⟨f,hf⟩ := Quotient.exists_rep (tr X E n q)
      refine ⟨n,f,?_,?_⟩
      · unfold mark
        exact congrArg (stage (X := X) (E := E) n) ((tr X E n).symm_apply_eq.mpr hf)
      · exact congrArg (post (telescopeStageBasedMap (up E) n) X.val) hf.symm
  constructor
  · intro a b eq
    obtain ⟨j,f,hf,ha⟩ := repr a
    obtain ⟨k,g,hg,hb⟩ := repr b
    obtain ⟨H⟩ := (show ((telescopeStageBasedMap (up E) j).comp f).hom.HomotopicRel
      ((telescopeStageBasedMap (up E) k).comp g).hom {X.val.point} from
        Quotient.exact (ha.symm.trans (eq.trans hb)))
    obtain ⟨N,hN⟩ := JointGeometry.CWReplacement.rawTelescope_compact_bounded
      (isCompact_range H.continuous)
    refine bounded (up E) (N+j+k) (mark X E) (mark_step X E)
      H.toHomotopy.toContinuousMap (fun t => (H.eq_fst t (Set.mem_singleton _)).trans
        ((telescopeStageBasedMap (up E) j).comp f).point_eq) ?_ a b
      ⟨j,by omega,f,fun x => (H.apply_zero x).symm,hf⟩
      ⟨k,by omega,g,fun x => (H.apply_one x).symm,hg⟩
    intro y hy
    obtain ⟨m,hm,h⟩ := mem_iUnion₂.mp (hN hy)
    exact mem_iUnion₂.mpr ⟨m,by omega,h⟩
  · intro q
    obtain ⟨g,rfl⟩ := Quotient.exists_rep q
    obtain ⟨n,f,h,hf⟩ := JointGeometry.CWReplacement.rawTelescope_compress_compact
      (up E) g.hom {X.val.point} (by rintro x (rfl : x = X.val.point); exact g.point_eq)
    let a : BasedMap X.val (z E n) := ⟨f,hf _ rfl⟩
    refine ⟨mark X E n ⟦a⟧,?_⟩
    change send X E n ((tr X E n).symm ⟦a⟧) = _
    unfold send
    refine (congrArg (post (telescopeStageBasedMap (up E) n) X.val) ((tr X E n).apply_symm_apply ⟦a⟧)).trans ?_
    exact Quotient.sound h.symm

open private intoK family from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private compactlyGenerated_interval_prod from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

def liftRaw (f : BasedMap X.val (raw E)) : BasedMap X.val (omegaStage E.obj 0) :=
  letI := X.property.1
  ⟨⟨f.hom,@intoK.{u} X.val (raw E) _ _ _ f.hom f.hom.continuous⟩, f.point_eq⟩

def kEquiv : Classes X.val (raw E) ≃ Classes X.val (omegaStage E.obj 0) where
  toFun := Quotient.map (liftRaw X E) (by
    intro f g h
    obtain ⟨H,h0,h1,hc⟩ := (family f g).mp h
    let := X.property.1
    let : UCompactlyGeneratedSpace.{u} (I × X.val) := compactlyGenerated_interval_prod
    exact (family _ _).mpr ⟨fun t => liftRaw X E (H t),congrArg _ h0,congrArg _ h1,
      @intoK.{u} (I × X.val) (raw E) _ _ _ _ hc⟩)
  invFun := post (telescopeToRaw E.obj 0) X.val
  left_inv := fun q => Quotient.inductionOn q fun _ => rfl
  right_inv := fun q => Quotient.inductionOn q fun _ => rfl

open private convenientTelescopeFunctor convenientTelescopeUnit from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement

abbrev Q := convenientTelescopeFunctor.{u}
abbrev η := convenientTelescopeUnit.{u}
lemma unitStable (F : ConvenientSpectrum.{u}) : convenientStableEquivalence (η.app F) :=
  JointGeometry.CWReplacement.telescopeUnit_stableEquivalence F

def extend (n : ℕ) (f : BasedMap (S X.val n) (E.obj.stage n)) :
    suspensionSpectrumOf X ⟶ Q.obj E :=
  ⟨suspensionSpectrumExtension (E := (Q.obj E).obj)
    (liftRaw X E ((telescopeStageBasedMap (up E) n).comp (cm X E n f)))⟩

lemma realization (hx : CompactSpec.Fin X) :
    ∃ e : Col X E ≃ stableMap (suspensionSpectrumOf X) E,
      ∀ n (f : BasedMap (S X.val n) (E.obj.stage n)),
      e (stage n ⟦f⟧) ≫ L.map (η.app E) = L.map (extend X E n f) := by
  have C := hx.choose
  obtain ⟨D,⟨h,_⟩,_⟩ := cwComparison X.val C
  let A := BasedCW.mk X.val C.val.hausdorff D h
  obtain ⟨v,hv⟩ := JointGeometry.StableModels.suspensionSpectrumAdjunction Q η
    JointGeometry.CWReplacement.OmegaAdjoints.telescopeSpectrum_isOmega unitStable A E
  refine ⟨((Equiv.ofBijective _ (rawBij X E hx)).trans (kEquiv X E)).trans v,?_⟩
  intro n f
  change v (kEquiv X E (send X E n ⟦f⟧)) ≫ _ = _
  unfold send tr
  rw [curry_mk]
  exact hv (liftRaw X E ((telescopeStageBasedMap (up E) n).comp (cm X E n f)))
end Stages

theorem comparison : CompactSpec.comparison.{u} := by
  choose e he using fun X hx E => realization X E hx
  have iu (F : ConvenientSpectrum.{u}) : IsIso (L.map (η.app F)) :=
    convenientStableEquivalence.Q_inverts _ (unitStable F)
  refine ⟨e,?_,?_⟩
  · intro X hx E f
    apply (cancel_mono (L.map (η.app E))).mp
    erw [he X hx E 0 f,← L.map_comp]
    apply congrArg L.map
    apply ObjectProperty.hom_ext convenientStages
    exact Triangles.free_ext (fun x => rfl)
  · intro X hx Y hy a E F b n f g
    have nat : L.map b ≫ L.map (η.app F) = L.map (η.app E) ≫ L.map (Q.map b) := by
      rw [← L.map_comp,← L.map_comp]
      exact congrArg L.map (η.naturality b)
    apply (cancel_mono (L.map (η.app F))).mp
    erw [he X hx F n (((b.hom.level n).comp f).comp (g.hom.level n)),Category.assoc,Category.assoc,nat,← Category.assoc (e Y hy E _),he Y hy E n f,
      ← L.map_comp,← L.map_comp]
    apply congrArg L.map
    apply ObjectProperty.hom_ext convenientStages
    apply Triangles.free_ext
    intro x
    exact congrArg (telescopeMk (up F) n 0)
      (curry_nat X E Y F g b 0 n n (Nat.zero_add n) f x)

/-- Identify the full quotient with the cofinal tower of TOP05-1.4 on every
representative, including stages zero and one. -/
theorem suspensionStages (X Y : Objects.{u}) :
    ∃ v : FiniteMaps.Stable X Y ≃ Col X (suspensionSpectrumOf Y),
      ∀ n a, v (FiniteMaps.stageIncl X Y n a) = stage n a := by
  let p := fun n => stage (X := X) (E := suspensionSpectrumOf Y) n
  have step (n) (a : FiniteMaps.Stage X.val Y.val n) :
      p n a = p (n+1) (FiniteMaps.step (S X.val n) (S Y.val n) a) := by
    obtain ⟨f,rfl⟩ := Quotient.exists_rep a
    rw [FiniteMaps.step_mk]
    exact Quot.sound (Raise.step (X := X) (E := suspensionSpectrumOf Y) n f)
  obtain ⟨v,hv,_⟩ := FiniteMaps.fullColimit X Y p step
  let w : Col X (suspensionSpectrumOf Y) → FiniteMaps.Stable X Y :=
    Quot.lift (fun a => FiniteMaps.stageIncl X Y a.1 a.2) (by
      intro a b h
      cases h with
      | step n f =>
        have e := FiniteMaps.stageIncl_step X Y n ⟦f⟧
        rw [FiniteMaps.step_mk] at e
        exact e.symm)
  have l : Function.LeftInverse w v := by
    intro a
    obtain ⟨i,x,rfl⟩ := DirectLimit.exists_eq_mk (FiniteMaps.tower X Y).up a
    change w (v (FiniteMaps.stageIncl X Y (i+2) x)) = _
    rw [hv]
    rfl
  have r : Function.RightInverse w v := by
    intro a
    induction a using Quot.inductionOn with
    | h a => exact hv a.1 a.2
  exact ⟨⟨v,w,l,r⟩,hv⟩

open Triangles (P πfac)
open scoped Classical

/-- Transport the CW calculation to the actual inclusions of any coproduct,
using the localized stable group functor. -/
theorem piCoproduct {J : Type u} {D : J → stableCategory.{u}}
    {c : Cofan D} (hc : IsColimit c) (j : ℤ) :
    Function.Bijective (DirectSum.toAddMonoid (fun i => ((P j).map (c.inj i)).hom)) := by
  choose E he using fun i => (Localization.Construction.objEquiv
    convenientStableEquivalence).surjective (D i)
  have hd : (fun i => L.obj (E i)) = D := funext he
  subst D
  obtain ⟨C,q,hq,w,b,hb,⟨hw⟩⟩ := derivedWedge E
  have iq (i : J) : IsIso (L.map (q i)) :=
    convenientStableEquivalence.Q_inverts _ (hq i).2
  let W := convenientWedge C
  let t : L.obj W ≅ c.pt := hw.coconePointUniqueUpToIso hc
  have ht (i) : b i ≫ t.hom = c.inj i :=
    hw.comp_coconePointUniqueUpToIso_hom hc ⟨i⟩
  let src (i) : stablePi (C i).obj j ≅ (P j).obj (L.obj (E i)) :=
    ((πfac j).app (C i)).symm ≪≫ (P j).mapIso (asIso (L.map (q i)))
  let dst : stablePi W.obj j ≅ (P j).obj c.pt :=
    ((πfac j).app W).symm ≪≫ (P j).mapIso t
  let d := DirectSum.map fun i => (src i).hom.hom
  have sur : Function.Surjective d :=
    (DirectSum.map_surjective _).mpr (fun i => (src i).addCommGroupIsoToAddEquiv.surjective)
  let l := DirectSum.toAddMonoid (fun i => ((P j).map (c.inj i)).hom)
  have comm : l.comp d = dst.hom.hom.comp (wedgePiComparison C j) := by
    apply DirectSum.addHom_ext
    intro i x
    have eq : (src i).hom ≫ (P j).map (c.inj i) =
        (stableGroupFunctor j).map (convenientWedgeSummand C i) ≫ dst.hom := by
      change ((πfac j).inv.app (C i) ≫ (P j).map (L.map (q i))) ≫ _ =
        _ ≫ (πfac j).inv.app W ≫ (P j).map t.hom
      rw [Category.assoc,← Functor.map_comp,← ht,← Category.assoc,hb,Functor.map_comp,
        ← Category.assoc,← Category.assoc]
      exact congrArg (· ≫ (P j).map t.hom)
        ((πfac j).inv.naturality (convenientWedgeSummand C i)).symm
    unfold l d wedgePiComparison
    simp only [AddMonoidHom.comp_apply, DirectSum.map_of, DirectSum.toAddMonoid_of]
    exact ConcreteCategory.congr_hom eq x
  have bij : Function.Bijective (l.comp d) := by
    rw [comm]
    exact dst.addCommGroupIsoToAddEquiv.bijective.comp (w j)
  constructor
  · intro x y h
    obtain ⟨a,rfl⟩ := sur x
    obtain ⟨b,rfl⟩ := sur y
    exact congrArg d (bij.1 h)
  · intro x
    obtain ⟨y,hy⟩ := bij.2 x
    exact ⟨d y,hy⟩

end IndexGeometry.TOP05.Compactness
