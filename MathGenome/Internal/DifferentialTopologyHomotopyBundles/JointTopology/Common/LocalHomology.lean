import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.LocalHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalSmall
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

noncomputable section
open CategoryTheory HomologicalComplex Classical
open scoped DirectSum
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.SingularChains (Simplex)
open Top03Specs.LocalSingular (postcompose realize)
open JointTopology.LocalSystems JointTopology.Compare
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
namespace JointTopology.LocalHomology
universe u v w t
variable {R : Type u} [CommRing R]

lemma sequence_of_degreewise {c : ComplexShape ℕ}
    {A B C : HomologicalComplex (ModuleCat.{v} R) c} (f : A ⟶ B) (g : B ⟶ C)
    (hs : ∀ n, Function.Injective (f.f n) ∧ Function.Surjective (g.f n) ∧
      ∀ b, g.f n b = 0 ↔ ∃ a, f.f n a = b) : longExact f g := by
  have z : f ≫ g = 0 := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact ModuleCat.hom_ext (LinearMap.ext (fun a => ((hs n).2.2 _).mpr ⟨a,rfl⟩))
  have e : (ShortComplex.mk f g z).ShortExact := by
    apply shortExact_of_degreewise_shortExact
    intro n
    refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).mpr (hs n).1)
      ((ModuleCat.epi_iff_surjective _).mpr (hs n).2.1)
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr (hs n).2.2
  refine ⟨z,e,HomologySequence.composableArrows₅_exact e,?_,?_,?_⟩
  · have : Epi g := e.epi_g
    exact fun i => epi_homologyMap_of_epi_of_not_rel g i
  · have : Mono f := e.mono_f
    exact fun i => mono_homologyMap_of_mono_of_not_rel f i
  · intro S e' φ
    exact HomologySequence.δ_naturality φ e e'

/-- Extend dependent data along an injection, using zero off the image. -/
lemma extendZero {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (M : β → Type*) [∀ b, Zero (M b)] (a : ∀ x, M (f x)) :
    ∃ b : ∀ y, M y, (∀ x, b (f x) = a x) ∧ (∀ y, y ∉ Set.range f → b y = 0) := by
  have : ∀ y, ∃ m : M y, (∀ x (e : f x = y), e ▸ a x = m) ∧ (y ∉ Set.range f → m = 0) := by
    intro y
    by_cases hy : y ∈ Set.range f
    · obtain ⟨x,rfl⟩ := hy
      refine ⟨a x, ?_, fun h => (h ⟨x,rfl⟩).elim⟩
      intro z e
      cases hf e
      rfl
    · exact ⟨0, fun x e => (hy ⟨x,e⟩).elim, fun _ => rfl⟩
  choose b hb using this
  exact ⟨b, fun x => ((hb _).1 x rfl).symm, fun y => (hb y).2⟩

variable (P : Pair.{w}) (L : System.{u,v} R P.space) (U : Set P.space) {n : ℕ}

abbrev emb (s : Simplex (cut P U).space n) := postcompose (incl P U).map s

lemma emb_inj (n : ℕ) : Function.Injective (emb P U (n := n)) :=
  P202.RelativeSingularChains.simplex_injective ⟨P.space,U⟩ n

lemma emb_mem (s : Simplex P.space n) :
    s ∈ Set.range (emb P U) ↔ ∀ x, realize s x ∈ U :=
  P202.RelativeSingularChains.simplex_image ⟨P.space,U⟩ n s

abbrev gen (s : Simplex P.space n) := (supported P L n).mkQ.comp (generator L s)

abbrev inc (n : ℕ) := relativePush (incl P U) (K := L) (𝟙 (res P L U)) n
abbrev rest (n : ℕ) := relativePull (incl P U) (K := L) (𝟙 (res P L U)) n

lemma inc_gen (s : Simplex (cut P U).space n) (a : Fiber (res P L U) s) :
    inc P L U n (gen (cut P U) (res P L U) s a) = gen P L (emb P U s) a := by
  change (supported P L n).mkQ (push (incl P U).map (K := L) (𝟙 (res P L U)) n
    (generator (res P L U) s a)) = _
  rw [push_gen]
  rfl

lemma gen_zero (s : Simplex P.space n) (hs : inside P s) (a : Fiber L s) :
    gen P L s a = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨s,hs,a,rfl⟩)

lemma rel_induct {p : RelativeChain P L n → Prop} (c : RelativeChain P L n)
    (hz : p 0) (hg : ∀ s a, p (gen P L s a)) (ha : ∀ x y, p x → p y → p (x+y)) : p c := by
  obtain ⟨x,rfl⟩ := (supported P L n).mkQ_surjective c
  induction x using DirectSum.induction_on with
  | zero => rwa [map_zero]
  | of s a => exact hg s a
  | add x y hx hy => rw [map_add]; exact ha _ _ hx hy

lemma inc_split (n : ℕ) :
    ∃ r : RelativeChain P L n →ₗ[R] RelativeChain (cut P U) (res P L U) n,
      (∀ x, r (inc P L U n x) = x) ∧
      ∀ s : Simplex P.space n, s ∉ Set.range (emb P U) → ∀ a, r (gen P L s a) = 0 := by
  obtain ⟨b,hb,hz⟩ := extendZero _ (emb_inj P U n)
    (fun s => Fiber L s →ₗ[R] RelativeChain (cut P U) (res P L U) n)
    (fun s => gen (cut P U) (res P L U) s)
  let r := DirectSum.toModule R _ _ b
  have hr (s : Simplex P.space n) (a : Fiber L s) : r (generator L s a) = b s a :=
    DirectSum.toModule_lof .. 
  have h : supported P L n ≤ LinearMap.ker r := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,hs,a,rfl⟩
    change r (generator L s a) = 0
    rw [hr]
    by_cases he : s ∈ Set.range (emb P U)
    · obtain ⟨t,rfl⟩ := he
      rw [hb]
      exact gen_zero _ _ t hs _
    · rw [hz s he,LinearMap.zero_apply]
  refine ⟨(supported P L n).liftQ r h, ?_, ?_⟩
  · intro c
    induction c using rel_induct (cut P U) (res P L U) with
    | hz => simp
    | ha x y hx hy => rw [map_add,map_add,hx,hy]
    | hg s a =>
      rw [inc_gen]
      change r (generator L (emb P U s) a) = _
      rw [hr,hb]
      rfl
  · intro s hs a
    change r (generator L s a) = _
    rw [hr,hz s hs,LinearMap.zero_apply]

lemma rest_surj (n : ℕ) : Function.Surjective (rest P L U n) := by
  intro x
  obtain ⟨b,hb,hz⟩ := extendZero _ (emb_inj P U n) (fun s => Fiber L s) x.val
  have h : b ∈ vanishing P L n := by
    intro s hs
    by_cases he : s ∈ Set.range (emb P U)
    · obtain ⟨t,rfl⟩ := he
      rw [hb]
      exact x.property t hs
    · exact hz s he
  exact ⟨⟨b,h⟩,Subtype.ext (funext hb)⟩

abbrev proj (n : ℕ) := relativePush (project P U) (K := (show System R (enlarge P U).space from L))
  (unitIso L).hom n
abbrev back (n : ℕ) := relativePull (project P U) (K := (show System R (enlarge P U).space from L))
  (unitIso L).inv n

lemma proj_mk (x : Chain L n) :
    proj P L U n ((supported P L n).mkQ x) = (supported (enlarge P U) L n).mkQ x :=
  congrArg (supported (enlarge P U) L n).mkQ ((absolute L n).2.1 x)

lemma back_val (x : RelativeCochain (enlarge P U) L n) :
    (back P L U n x).val = x.val := (absolute L n).2.2 x.val

lemma full_inside (hU : P.subspace ⊆ U) (s : Simplex P.space n) :
    inside (enlarge P U) s ↔ s ∈ Set.range (emb P U) := by
  rw [emb_mem]
  exact ⟨fun a x => (a x).elim (fun h => hU h) id, fun a x => Or.inr (a x)⟩

lemma chain_exact (hU : P.subspace ⊆ U) (n : ℕ) (x : RelativeChain P L n) :
    proj P L U n x = 0 ↔ ∃ y, inc P L U n y = x := by
  constructor
  · obtain ⟨a,rfl⟩ := (supported P L n).mkQ_surjective x
    rw [proj_mk]
    intro ha
    have h : supported (enlarge P U) L n ≤
        (LinearMap.range (inc P L U n)).comap (supported P L n).mkQ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨s,hs,b,rfl⟩
      obtain ⟨t,rfl⟩ := (full_inside P U hU s).mp hs
      exact ⟨_, inc_gen P L U t b⟩
    exact h ((Submodule.Quotient.mk_eq_zero _).mp ha)
  · rintro ⟨y,rfl⟩
    induction y using rel_induct (cut P U) (res P L U) with
    | hz => simp
    | ha x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
    | hg s a =>
      rw [inc_gen,gen,LinearMap.comp_apply,proj_mk]
      exact gen_zero _ _ _ ((full_inside P U hU _).mpr ⟨s,rfl⟩) _

lemma cochain_exact (hU : P.subspace ⊆ U) (n : ℕ) (x : RelativeCochain P L n) :
    rest P L U n x = 0 ↔ ∃ y, back P L U n y = x := by
  constructor
  · intro hx
    have h : x.val ∈ vanishing (enlarge P U) L n := by
      intro s hs
      obtain ⟨t,rfl⟩ := (full_inside P U hU s).mp hs
      exact congrArg (fun z : RelativeCochain (cut P U) (res P L U) n => z.val t) hx
    exact ⟨⟨_,h⟩,Subtype.ext (back_val P L U _)⟩
  · rintro ⟨y,rfl⟩
    apply Subtype.ext
    funext s
    change (back P L U n y).val (emb P U s) = 0
    rw [back_val]
    exact y.property _ ((full_inside P U hU _).mpr ⟨s,rfl⟩)

theorem triple : tripleType.{u,v,w} := by
  intro h R _ P L U hU
  constructor
  · apply sequence_of_degreewise
    intro n
    obtain ⟨r,hr,_⟩ := inc_split P L U n
    refine ⟨Function.LeftInverse.injective (f := inc P L U n) (g := r) hr, ?_,
      chain_exact P L U hU n⟩
    intro x
    obtain ⟨y,rfl⟩ := (supported (enlarge P U) L n).mkQ_surjective x
    exact ⟨_,proj_mk P L U y⟩
  · apply sequence_of_degreewise
    intro n
    refine ⟨?_,rest_surj P L U n,cochain_exact P L U hU n⟩
    change Function.Injective (back P L U n)
    intro x y e
    apply Subtype.ext
    rw [← back_val P L U x, ← back_val P L U y,e]

open P202Specs.SmallChainHomology (OpenCover)
open LocalSmall (part nullPart small)
variable (h : pairsType.{u,v,w}) {ι : Type t} (V : OpenCover P.space ι)

lemma small_chain_map :
    ∃ p : chains h P L ⟶ chains h P L,
    (∀ n, homologyMap p n = 𝟙 _) ∧
    (∀ n x, p.f n x ∈ part P V L n) ∧
    ∀ n x, x ∈ part P V L n → p.f n x = x := by
  obtain ⟨p,k,hp,hfix,hcomm,hz,hs⟩ := (LocalSmall.chains_result P V L).2
  let C := chains h P L
  let f : C ⟶ C := ChainComplex.ofHom (fun n => ModuleCat.ofHom (p n)) (by
    intro n
    simp only [C,chains,ChainComplex.of_d]
    exact ModuleCat.hom_ext (LinearMap.ext (hcomm n)))
  refine ⟨f,?_,hp,fun n x hx => (hfix n x hx).1⟩
  let H : Homotopy (𝟙 C) f := {
    hom := fun i j => if e : j = i+1 then e.symm ▸ (show C.X i ⟶ C.X (i+1) from ModuleCat.ofHom (k i)) else 0
    zero := by
      intro i j hij
      split
      · exact (hij ‹j = i+1›.symm).elim
      · rfl
    comm := by
      intro i
      rw [Homotopy.prevD_chainComplex]
      cases i with
      | zero =>
        rw [Homotopy.dNext_zero_chainComplex, zero_add]
        simp only [C,chains,ChainComplex.of_d]
        exact ModuleCat.hom_ext (LinearMap.ext (fun x => sub_eq_iff_eq_add.mp (hz x)))
      | succ n =>
        rw [Homotopy.dNext_succ_chainComplex, add_comm (_ ≫ _) (_ ≫ _)]
        simp only [C,chains,ChainComplex.of_d]
        exact ModuleCat.hom_ext (LinearMap.ext (fun x => sub_eq_iff_eq_add.mp (hs n x))) }
  intro n
  exact (H.homologyMap_eq n).symm.trans (homologyMap_id _ _)

lemma small_cochain_map :
    ∃ p : cochains h P L ⟶ cochains h P L,
    (∀ n, homologyMap p n = 𝟙 _) ∧
    (∀ n x, x - p.f n x ∈ nullPart P V L n) ∧
    ∀ n x, x ∈ nullPart P V L n → p.f n x = 0 := by
  obtain ⟨p,k,hp,_,hkill,hcomm,hz,hs⟩ := (LocalSmall.cochains_result P V L).2
  let C := cochains h P L
  let f : C ⟶ C := CochainComplex.ofHom (fun n => ModuleCat.ofHom (p n)) (by
    intro n
    simp only [C,cochains,CochainComplex.of_d]
    exact ModuleCat.hom_ext (LinearMap.ext (hcomm n)))
  refine ⟨f,?_,hp,hkill⟩
  let H : Homotopy (𝟙 C) f := {
    hom := fun i j => if e : j+1 = i then e ▸ (show C.X (j+1) ⟶ C.X j from ModuleCat.ofHom (k j)) else 0
    zero := by
      intro i j hij
      split
      · exact (hij ‹_›).elim
      · rfl
    comm := by
      intro i
      rw [Homotopy.dNext_cochainComplex]
      cases i with
      | zero =>
        rw [Homotopy.prevD_zero_cochainComplex, add_zero]
        simp only [C,cochains,CochainComplex.of_d]
        exact ModuleCat.hom_ext (LinearMap.ext (fun x => sub_eq_iff_eq_add.mp (hz x)))
      | succ n =>
        rw [Homotopy.prevD_succ_cochainComplex, add_comm (_ ≫ _) (_ ≫ _)]
        simp only [C,cochains,CochainComplex.of_d]
        exact ModuleCat.hom_ext (LinearMap.ext (fun x => sub_eq_iff_eq_add.mp (hs n x))) }
  intro n
  exact (H.homologyMap_eq n).symm.trans (homologyMap_id _ _)

section Factor
variable {c : ComplexShape ℕ} {A B : HomologicalComplex (ModuleCat.{v} R) c}
    (f : A ⟶ B) (p : A ⟶ A) (q : B ⟶ B)
    (hp : ∀ n, homologyMap p n = 𝟙 _) (hq : ∀ n, homologyMap q n = 𝟙 _)

include hp hq

lemma quasi_mono (hi : ∀ n, Function.Injective (f.f n))
    (hr : ∀ n x, ∃ y, f.f n y = q.f n x) (he : p ≫ f ≫ q = p ≫ f) : QuasiIso f := by
  have : ∀ n, Mono (f.f n) := fun n => (ModuleCat.mono_iff_injective _).mpr (hi n)
  have : Mono f := mono_of_mono_f f inferInstance
  let e n := LinearEquiv.ofInjective (f.f n).hom (hi n)
  let g (n : ℕ) : B.X n ⟶ A.X n := ModuleCat.ofHom ((e n).symm.toLinearMap.comp
    ((q.f n).hom.codRestrict (LinearMap.range (f.f n).hom) (hr n)))
  have hg (n) : g n ≫ f.f n = q.f n := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg Subtype.val ((e n).apply_symm_apply ⟨q.f n x, hr n x⟩)
  let r : B ⟶ A := { f := g,
                      comm' := by
                        intro i j _
                        apply (cancel_mono (f.f j)).mp
                        rw [Category.assoc, ← f.comm, ← Category.assoc, hg,
                          Category.assoc,hg,q.comm] }
  have er : r ≫ f = q := HomologicalComplex.Hom.ext (funext hg)
  have ep : p ≫ f ≫ r = p := by
    apply (cancel_mono f).mp
    rwa [Category.assoc,Category.assoc,er]
  refine (quasiIso_iff f).mpr fun n => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_
  refine ⟨homologyMap r n,?_,?_⟩
  · have a := congrArg (fun z => homologyMap z n) ep
    simpa only [homologyMap_comp,hp,Category.id_comp] using a
  · rw [← homologyMap_comp,er,hq]

lemma quasi_epi (hi : ∀ n, Function.Surjective (f.f n))
    (hr : ∀ n x, f.f n x = 0 → p.f n x = 0) (he : p ≫ f ≫ q = f ≫ q) : QuasiIso f := by
  have : ∀ n, Epi (f.f n) := fun n => (ModuleCat.epi_iff_surjective _).mpr (hi n)
  have : Epi f := epi_of_epi_f f inferInstance
  let g (n : ℕ) : B.X n ⟶ A.X n := ModuleCat.ofHom
    (LinearMap.liftOfSurjective (f := (f.f n).hom) (hi n) ⟨(p.f n).hom,hr n⟩)
  have hg (n) : f.f n ≫ g n = p.f n := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact LinearMap.equivOfSurjective_apply (f := (f.f n).hom) (g := (p.f n).hom) (hi n) (hr n)
  let r : B ⟶ A := { f := g,
                      comm' := by
                        intro i j _
                        apply (cancel_epi (f.f i)).mp
                        rw [← Category.assoc,hg,← Category.assoc,f.comm,Category.assoc,hg,p.comm] }
  have er : f ≫ r = p := HomologicalComplex.Hom.ext (funext hg)
  have ep : r ≫ f ≫ q = q := by
    apply (cancel_epi f).mp
    rwa [← Category.assoc,er]
  refine (quasiIso_iff f).mpr fun n => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_
  refine ⟨homologyMap r n,?_,?_⟩
  · rw [← homologyMap_comp,er,hp]
  · have a := congrArg (fun z => homologyMap z n) ep
    simpa only [homologyMap_comp,hq,Category.comp_id] using a
end Factor

def inverseCover : OpenCover (cut P U).space ι where
  sets i := Subtype.val ⁻¹' V.sets i
  isOpen i := (V.isOpen i).preimage continuous_subtype_val
  covers x := V.covers x.val

lemma inc_inj (n : ℕ) : Function.Injective (inc P L U n) := by
  obtain ⟨r,hr,_⟩ := inc_split P L U n
  exact Function.LeftInverse.injective (g := r) hr

lemma inc_small (n : ℕ) :
    part (cut P U) (inverseCover P U V) (res P L U) n ≤
      (part P V L n).comap (inc P L U n) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s,hs,a,rfl⟩
  change inc P L U n (gen (cut P U) (res P L U) s a) ∈ part P V L n
  rw [inc_gen]
  exact Submodule.subset_span ⟨emb P U s,hs,a,rfl⟩

lemma small_excision
    (hc : ∀ n (s : Simplex P.space n), small V s → inside P s ∨ s ∈ Set.range (emb P U)) :
    QuasiIso (enter h P L U) ∧ QuasiIso (restrict h P L U) := by
  let W := inverseCover P U V
  constructor
  · obtain ⟨p,hp,hsp,_⟩ := small_chain_map (cut P U) (res P L U) h W
    obtain ⟨q,hq,hsq,hfix⟩ := small_chain_map P L h V
    apply quasi_mono _ p q hp hq (inc_inj P L U)
    · intro n x
      have hh : part P V L n ≤ LinearMap.range (inc P L U n) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s,hs,a,rfl⟩
        rcases hc n s hs with ha|⟨t,rfl⟩
        · exact ⟨0,(map_zero _).trans (gen_zero P L s ha a).symm⟩
        · exact ⟨_,inc_gen P L U t a⟩
      exact hh (hsq n x)
    · apply HomologicalComplex.Hom.ext
      funext n
      exact ModuleCat.hom_ext (LinearMap.ext fun x => hfix n _ (inc_small P L U V n (hsp n x)))
  · obtain ⟨p,hp,hsp,hkill⟩ := small_cochain_map P L h V
    obtain ⟨q,hq,_,hzero⟩ := small_cochain_map (cut P U) (res P L U) h W
    apply quasi_epi _ p q hp hq (rest_surj P L U)
    · intro n x hx
      apply hkill
      intro s hs
      rcases hc n s hs with ha|⟨t,rfl⟩
      · exact (show RelativeCochain P L n from x).property _ ha
      · exact congrArg (fun z : RelativeCochain (cut P U) (res P L U) n => z.val t) hx
    · apply HomologicalComplex.Hom.ext
      funext n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change q.f n (rest P L U n (p.f n x)) = q.f n (rest P L U n x)
      symm
      rw [← sub_eq_zero, ← map_sub]
      erw [← map_sub (rest P L U n)]
      apply hzero
      intro t ht
      exact hsp n x (emb P U t) ht

def binaryCover {X : TopCat.{w}} (A B : Set X) (ha : IsOpen A) (hb : IsOpen B)
    (hc : ∀ x, x ∈ A ∨ x ∈ B) : OpenCover X Bool where
  sets i := if i then A else B
  isOpen i := by cases i <;> simp [ha,hb]
  covers x := (hc x).elim (fun a => ⟨true,a⟩) (fun b => ⟨false,b⟩)

theorem excision : excisionType.{u,v,w} := by
  intro h R _ P L Z hz
  let V := binaryCover (X := P.space) (interior P.subspace) (closure Z)ᶜ
    isOpen_interior isClosed_closure.isOpen_compl (fun x =>
      or_iff_not_imp_right.mpr fun hx => hz (not_not.mp hx))
  apply small_excision P L Zᶜ h V
  rintro n s ⟨i,hi⟩
  cases i
  · exact Or.inr ((emb_mem P Zᶜ s).mpr fun x hx => hi x (subset_closure hx))
  · exact Or.inl (fun x => interior_subset (hi x))

open CategoryTheory.Limits
section Binary
variable {c : ComplexShape ℕ} {A B C D : HomologicalComplex (ModuleCat.{v} R) c}
  (a : A ⟶ B) (b : A ⟶ C) (f : B ⟶ D) (g : C ⟶ D)

def coords (B C : HomologicalComplex (ModuleCat.{v} R) c) (n : ℕ) :
    (B ⊞ C).X n ≃ₗ[R] (B.X n × C.X n) where
  toFun x := ((biprod.fst : B ⊞ C ⟶ B).f n x,(biprod.snd : B ⊞ C ⟶ C).f n x)
  invFun p := (biprod.inl : B ⟶ B ⊞ C).f n p.1 + (biprod.inr : C ⟶ B ⊞ C).f n p.2
  left_inv x := congrArg (fun k : (B ⊞ C).X n ⟶ (B ⊞ C).X n => k x) (biprod_total_f B C n)
  right_inv p := by simp [← ModuleCat.comp_apply]
  map_add' x y := by simp
  map_smul' x y := by simp

lemma coords_lift (n : ℕ) (x : A.X n) :
    coords B C n ((biprod.lift a b).f n x) = (a.f n x,b.f n x) := by
  simp [coords,← ModuleCat.comp_apply]

lemma desc_coords (n : ℕ) (x : B.X n × C.X n) :
    (biprod.desc f g).f n ((coords B C n).symm x) = f.f n x.1 + g.f n x.2 := by
  simp [coords,← ModuleCat.comp_apply]

lemma image_fac_apply {X Y : HomologicalComplex (ModuleCat.{v} R) c} (k : X ⟶ Y)
    (n : ℕ) (x : X.X n) : (image.ι k).f n ((factorThruImage k).f n x) = k.f n x := by
  rw [← ModuleCat.comp_apply, ← comp_f,image.fac]

lemma image_inj {X Y : HomologicalComplex (ModuleCat.{v} R) c} (k : X ⟶ Y)
    (n : ℕ) : Function.Injective ((image.ι k).f n) :=
  (ModuleCat.mono_iff_injective _).mp inferInstance

lemma image_surj {X Y : HomologicalComplex (ModuleCat.{v} R) c} (k : X ⟶ Y)
    (n : ℕ) : Function.Surjective ((factorThruImage k).f n) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

lemma binary_chain (ha : ∀ n, Function.Injective (a.f n))
    (he : ∀ n x y, f.f n x + g.f n y = 0 ↔ ∃ z, a.f n z = x ∧ -(b.f n z) = y) :
    longExact (biprod.lift a (-b)) (factorThruImage (biprod.desc f g)) := by
  apply sequence_of_degreewise
  intro n
  refine ⟨?_,image_surj _ n,?_⟩
  · intro x y hxy
    apply ha n
    simpa only [coords_lift] using congrArg (fun z => (coords B C n z).1) hxy
  · intro x
    obtain ⟨p,rfl⟩ := (coords B C n).symm.surjective x
    rw [← (image_inj (biprod.desc f g) n).eq_iff, map_zero,image_fac_apply,desc_coords,he]
    apply exists_congr
    intro z
    rw [← (coords B C n).injective.eq_iff,coords_lift,LinearEquiv.apply_symm_apply]
    simp [Prod.ext_iff]

lemma binary_cochain (hf : ∀ n, Function.Surjective (f.f n))
    (he : ∀ n x y, f.f n x + -(g.f n y) = 0 ↔ ∃ z, a.f n z = x ∧ b.f n z = y) :
    longExact (image.ι (biprod.lift a b)) (biprod.desc f (-g)) := by
  apply sequence_of_degreewise
  intro n
  refine ⟨image_inj _ n,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := hf n x
    exact ⟨(coords B C n).symm (y,0),by rw [desc_coords]; simp⟩
  · intro x
    obtain ⟨p,rfl⟩ := (coords B C n).symm.surjective x
    rw [desc_coords]
    change f.f n p.1 + -(g.f n p.2) = 0 ↔ _
    rw [he]
    constructor
    · rintro ⟨z,hz,hz'⟩
      refine ⟨(factorThruImage (biprod.lift a b)).f n z,?_⟩
      rw [image_fac_apply,← (coords B C n).injective.eq_iff,coords_lift,
        LinearEquiv.apply_symm_apply,hz,hz']
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := image_surj _ n y
      rw [image_fac_apply,← (coords B C n).injective.eq_iff,coords_lift,
        LinearEquiv.apply_symm_apply,Prod.ext_iff] at hy
      exact ⟨z,hy⟩
end Binary

lemma enter_sub {A B : Set P.space} (hab : A ⊆ B) (n : ℕ)
    (x : RelativeChain (cut P A) (res P L A) n) :
    inc P L B n ((subEnter h P L hab).f n x) = inc P L A n x := by
  induction x using rel_induct (cut P A) (res P L A) with
  | hz => simp
  | ha x y hx hy => simp only [map_add,hx,hy]
  | hg s a =>
    have he : (subEnter h P L hab).f n (gen (cut P A) (res P L A) s a) =
        gen (cut P B) (res P L B) (postcompose (subIncl P hab).map s) a := by
      change (supported (cut P B) (res P L B) n).mkQ
        (push (subIncl P hab).map (L := res P L A) (K := res P L B)
        (compIso (subIncl P hab).map (incl P B).map L).inv n (generator (res P L A) s a)) = _
      rw [push_gen]
      rfl
    rw [he,inc_gen,inc_gen]
    rfl

lemma rest_sub {A B : Set P.space} (hab : A ⊆ B) (n : ℕ)
    (x : RelativeCochain P L n) :
    (subRestrict h P L hab).f n (rest P L B n x) = rest P L A n x := by
  apply Subtype.ext
  funext s
  rfl

variable (W : Set P.space)
lemma intersect_range (n : ℕ) (x : RelativeChain (cut P U) (res P L U) n)
    (y : RelativeChain (cut P W) (res P L W) n) (he : inc P L U n x = inc P L W n y) :
    ∃ z, inc P L (U ∩ W) n z = inc P L U n x := by
  obtain ⟨r,hr,hz⟩ := inc_split P L U n
  rw [← hr x,he]
  clear he
  induction y using rel_induct (cut P W) (res P L W) with
  | hz => exact ⟨0,by simp⟩
  | ha a b ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    exact ⟨i+j,by rw [map_add,hi,hj,map_add,map_add,map_add]⟩
  | hg s a =>
    rw [inc_gen]
    by_cases hs : emb P W s ∈ Set.range (emb P U)
    · have hh := (emb_mem P (U ∩ W) (emb P W s)).mpr
        (fun t => ⟨(emb_mem P U _).mp hs t,(realize s t).property⟩)
      have aux : ∀ (q : Simplex P.space n), q ∈ Set.range (emb P U) →
          q ∈ Set.range (emb P (U ∩ W)) → ∀ b : Fiber L q,
          ∃ z, inc P L (U ∩ W) n z = inc P L U n (r (gen P L q b)) := by
        rintro _ ⟨t,rfl⟩ ht b
        rw [← inc_gen P L U t b,hr,inc_gen]
        exact (show ∀ (q : Simplex P.space n), q ∈ Set.range (emb P (U ∩ W)) →
          ∀ b : Fiber L q, ∃ z, inc P L (U ∩ W) n z = gen P L q b from by
            rintro _ ⟨t,rfl⟩ c
            exact ⟨_,inc_gen P L _ t c⟩) _ ht b
      exact aux _ hs hh a
    · exact ⟨0,by rw [hz _ hs,map_zero,map_zero]⟩

lemma rest_extend (n : ℕ) (x : RelativeCochain (cut P U) (res P L U) n) :
    ∃ y : RelativeCochain P L n, rest P L U n y = x ∧
      ∀ s, s ∉ Set.range (emb P U) → y.val s = 0 := by
  obtain ⟨b,hb,hz⟩ := extendZero _ (emb_inj P U n) (fun s => Fiber L s) x.val
  have hh : b ∈ vanishing P L n := by
    intro s hs
    by_cases he : s ∈ Set.range (emb P U)
    · obtain ⟨t,rfl⟩ := he
      rw [hb]
      exact x.property t hs
    · exact hz s he
  exact ⟨⟨b,hh⟩,Subtype.ext (funext hb),hz⟩

lemma glue (n : ℕ) (x : RelativeCochain (cut P U) (res P L U) n)
    (y : RelativeCochain (cut P W) (res P L W) n)
    (he : (subRestrict h P L (Set.inter_subset_left (s := U) (t := W))).f n x =
      (subRestrict h P L Set.inter_subset_right).f n y) :
    ∃ z, rest P L U n z = x ∧ rest P L W n z = y := by
  obtain ⟨b,rfl⟩ := rest_surj P L U n x
  obtain ⟨d,hd,hz⟩ := rest_extend P L W n (y - rest P L W n b)
  refine ⟨b+d,?_,by rw [map_add,hd,add_sub_cancel]⟩
  rw [map_add,add_eq_left]
  apply Subtype.ext
  funext s
  change d.val (emb P U s) = 0
  by_cases hs : emb P U s ∈ Set.range (emb P W)
  · have hh := (emb_mem P (U ∩ W) (emb P U s)).mpr
      (fun t => ⟨(realize s t).property,(emb_mem P W _).mp hs t⟩)
    have h0 : rest P L (U ∩ W) n d = 0 := by
      rw [← rest_sub P L h Set.inter_subset_right,hd,map_sub,← he,rest_sub,rest_sub,sub_self]
    exact (show ∀ q, q ∈ Set.range (emb P (U ∩ W)) → d.val q = 0 from by
      rintro _ ⟨t,rfl⟩
      exact congrArg (fun z : RelativeCochain (cut P (U ∩ W)) (res P L (U ∩ W)) n =>
        z.val t) h0) _ hh
  · exact hz _ hs

lemma image_small {B : ChainComplex (ModuleCat.{max v w} R) ℕ} (f : B ⟶ chains h P L)
    (hf : ∀ n, LinearMap.range (f.f n).hom = part P V L n) :
    QuasiIso (image.ι f) := by
  obtain ⟨q,hq,hs,hfix⟩ := small_chain_map P L h V
  apply quasi_mono _ (𝟙 _) q (fun n => homologyMap_id _ n) hq (image_inj f)
  · intro n x
    obtain ⟨y,hy⟩ := (show q.f n x ∈ LinearMap.range (f.f n).hom by rw [hf]; exact hs n x)
    exact ⟨_, (image_fac_apply f n y).trans hy⟩
  · rw [Category.id_comp,Category.id_comp]
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := image_surj f n x
    apply hfix
    rw [← hf]
    exact ⟨y,(image_fac_apply f n y).symm⟩

lemma coimage_small {B : CochainComplex (ModuleCat.{max v w} R) ℕ} (f : cochains h P L ⟶ B)
    (hf : ∀ n, LinearMap.ker (f.f n).hom = nullPart P V L n) :
    QuasiIso (factorThruImage f) := by
  obtain ⟨p,hp,hs,hkill⟩ := small_cochain_map P L h V
  apply quasi_epi _ p (𝟙 _) hp (fun n => homologyMap_id _ n) (image_surj f)
  · intro n x hx
    apply hkill
    rw [← hf,LinearMap.mem_ker]
    change f.f n x = 0
    rw [← image_fac_apply,hx,map_zero]
  · rw [Category.comp_id]
    apply (cancel_mono (image.ι f)).mp
    rw [Category.assoc,image.fac]
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx := hs n x
    rw [← hf,LinearMap.mem_ker,map_sub,sub_eq_zero] at hx
    exact hx.symm

theorem cover : coverType.{u,v,w} := by
  intro h R _ P L U W hu hw hc
  let V := binaryCover (X := P.space) U W hu hw (fun x => by
    change x ∈ U ∪ W
    rw [hc]
    trivial)
  have sm {n : ℕ} (s : Simplex P.space n) :
      small V s ↔ s ∈ Set.range (emb P U) ∨ s ∈ Set.range (emb P W) := by
    rw [emb_mem,emb_mem]
    constructor
    · rintro ⟨i,hi⟩
      cases i
      · exact Or.inr hi
      · exact Or.inl hi
    · exact fun a => a.elim (fun b => ⟨true,b⟩) (fun b => ⟨false,b⟩)
  constructor
  · let k := biprod.desc (enter h P L U) (enter h P L W)
    refine ⟨_,image.ι k,factorThruImage k,image_small P L h V k ?_,image.fac _,?_⟩
    · intro n
      apply le_antisymm
      · rintro _ ⟨x,rfl⟩
        obtain ⟨p,rfl⟩ := (coords _ _ n).symm.surjective x
        change (biprod.desc (enter h P L U) (enter h P L W)).f n _ ∈ _
        rw [desc_coords]
        have aux (A : Set P.space) (ha : A = U ∨ A = W)
            (x : RelativeChain (cut P A) (res P L A) n) : inc P L A n x ∈ part P V L n := by
          induction x using rel_induct (cut P A) (res P L A) with
          | hz => rw [map_zero]; exact Submodule.zero_mem _
          | ha x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
          | hg s a =>
            rw [inc_gen]
            apply LocalSmall.part_gen
            rw [sm]
            rcases ha with rfl|rfl
            · exact Or.inl ⟨s,rfl⟩
            · exact Or.inr ⟨s,rfl⟩
        exact Submodule.add_mem _ (aux U (.inl rfl) p.1) (aux W (.inr rfl) p.2)
      · apply Submodule.span_le.mpr
        rintro _ ⟨s,hs,a,rfl⟩
        rcases (sm s).mp hs with ⟨t,rfl⟩|⟨t,rfl⟩
        · refine ⟨(coords _ _ n).symm (gen (cut P U) (res P L U) t a,0),?_⟩
          exact (desc_coords _ _ _ _).trans (by rw [map_zero,add_zero]; exact inc_gen P L U t a)
        · refine ⟨(coords _ _ n).symm (0,gen (cut P W) (res P L W) t a),?_⟩
          exact (desc_coords _ _ _ _).trans (by rw [map_zero,zero_add]; exact inc_gen P L W t a)
    · apply binary_chain
      · intro n x y e
        apply inc_inj P L (U ∩ W) n
        rw [← enter_sub P L h Set.inter_subset_left n x,e,enter_sub]
      · intro n x y
        change inc P L U n x + inc P L W n y = 0 ↔ _
        rw [add_eq_zero_iff_eq_neg,← map_neg]
        constructor
        · intro e
          obtain ⟨z,hz⟩ := intersect_range P L U W n x (-y) e
          refine ⟨z,inc_inj P L U n ?_,neg_eq_iff_eq_neg.mpr (inc_inj P L W n ?_)⟩
          · rw [enter_sub,hz]
          · rw [enter_sub,hz,e]
        · rintro ⟨z,rfl,rfl⟩
          rw [neg_neg,enter_sub,enter_sub]
  · let k := biprod.lift (restrict h P L U) (restrict h P L W)
    refine ⟨_,factorThruImage k,image.ι k,coimage_small P L h V k ?_,image.fac _,?_⟩
    · intro n
      apply Submodule.ext
      intro x
      rw [LinearMap.mem_ker]
      change k.f n x = 0 ↔ _
      rw [← (coords _ _ n).injective.eq_iff,map_zero]
      unfold k
      rw [coords_lift,Prod.ext_iff]
      constructor
      · rintro ⟨a,b⟩ s hs
        rcases (sm s).mp hs with ⟨t,rfl⟩|⟨t,rfl⟩
        · exact congrArg (fun z : RelativeCochain (cut P U) (res P L U) n => z.val t) a
        · exact congrArg (fun z : RelativeCochain (cut P W) (res P L W) n => z.val t) b
      · intro hx
        exact ⟨Subtype.ext (funext fun t => hx _ ((sm _).mpr (.inl ⟨t,rfl⟩))),
          Subtype.ext (funext fun t => hx _ ((sm _).mpr (.inr ⟨t,rfl⟩)))⟩
    · apply binary_cochain
      · intro n x
        obtain ⟨z,rfl⟩ := rest_surj P L (U ∩ W) n x
        exact ⟨_,rest_sub P L h Set.inter_subset_left n z⟩
      · intro n x y
        rw [← sub_eq_add_neg,sub_eq_zero]
        constructor
        · exact glue P L U h W n x y
        · rintro ⟨z,rfl,rfl⟩
          exact (rest_sub P L h Set.inter_subset_left n z).trans
            (rest_sub P L h Set.inter_subset_right n z).symm

section Families
variable {c : ComplexShape ℕ} {A : HomologicalComplex (ModuleCat.{v} R) c}
  {B : ι → HomologicalComplex (ModuleCat.{v} R) c}

lemma cycle_lift (n : ℕ) (x : A.X n) (hx : A.d n (c.next n) x = 0) :
    ∃ z, A.iCycles n z = x := by
  let S := A.sc n
  let y : LinearMap.ker S.g.hom := ⟨x,hx⟩
  exact ⟨S.moduleCatCyclesIso.inv y,
    congrArg (fun k : S.moduleCatLeftHomologyData.K ⟶ S.X₂ => k y)
      S.moduleCatCyclesIso_inv_iCycles⟩

lemma class_zero (n : ℕ) (x : A.cycles n) :
    A.homologyπ n x = 0 ↔ ∃ y, A.d (c.prev n) n y = A.iCycles n x := by
  rw [← ((ModuleCat.mono_iff_injective (A.homologyι n)).mp inferInstance).eq_iff,
    map_zero,← ModuleCat.comp_apply,homology_π_ι,ModuleCat.comp_apply]
  exact (A.sc n).moduleCat_pOpcycles_eq_zero_iff _

lemma class_map {D : HomologicalComplex (ModuleCat.{v} R) c} (f : A ⟶ D) (n : ℕ) (x : A.cycles n) :
    homologyMap f n (A.homologyπ n x) = D.homologyπ n (cyclesMap f n x) := by
  rw [← ModuleCat.comp_apply, homologyπ_naturality, ModuleCat.comp_apply]

lemma cycle_map {D : HomologicalComplex (ModuleCat.{v} R) c} (f : A ⟶ D) (n : ℕ) (x : A.cycles n) :
    D.iCycles n (cyclesMap f n x) = f.f n (A.iCycles n x) := by
  rw [← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply]

lemma product_homology (f : ∀ i, A ⟶ B i)
    (hb : ∀ n, Function.Bijective (LinearMap.pi fun i => ((f i).f n).hom)) (n : ℕ) :
    Function.Bijective (LinearMap.pi fun i => (homologyMap (f i) n).hom) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ n)).mp inferInstance x
    have ht (i : ι) := (class_zero n (cyclesMap (f i) n z)).mp
      ((class_map (f i) n z).symm.trans (congrFun hx i))
    choose y hy using ht
    obtain ⟨w,hw⟩ := (hb (c.prev n)).2 y
    apply (class_zero n z).mpr
    refine ⟨w,(hb n).1 ?_⟩
    funext i
    change (f i).f n (A.d _ n w) = (f i).f n (A.iCycles n z)
    rw [← ModuleCat.comp_apply,← (f i).comm,ModuleCat.comp_apply,
      show (f i).f _ w = y i from congrFun hw i,hy,cycle_map]
  · intro x
    choose z hz using fun i => (ModuleCat.epi_iff_surjective ((B i).homologyπ n)).mp
      inferInstance (x i)
    obtain ⟨y,hy⟩ := (hb n).2 (fun i => (B i).iCycles n (z i))
    have hy' (i) : (f i).f n y = (B i).iCycles n (z i) := congrFun hy i
    have h0 : A.d n (c.next n) y = 0 := by
      apply (hb _).1
      rw [map_zero]
      funext i
      change (f i).f _ (A.d n _ y) = 0
      rw [← ModuleCat.comp_apply,← (f i).comm,ModuleCat.comp_apply,hy',
        ← ModuleCat.comp_apply,iCycles_d]
      rfl
    obtain ⟨w,rfl⟩ := cycle_lift n y h0
    refine ⟨A.homologyπ n w,?_⟩
    funext i
    change homologyMap (f i) n _ = x i
    rw [class_map,← hz]
    congr 1
    apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono ((B i).iCycles n))
    rw [cycle_map,hy']

lemma sum_homology (f : ∀ i, B i ⟶ A) (g : ∀ i, A ⟶ B i)
    (hs : ∀ i, f i ≫ g i = 𝟙 _) (hd : ∀ i j, i ≠ j → f i ≫ g j = 0)
    (hf : ∀ n (x : A.X n), ∃ s : Finset ι, (∑ i ∈ s, (f i).f n ((g i).f n x)) = x)
    (n : ℕ) : Function.Bijective (DirectSum.toModule R ι _ fun i => (homologyMap (f i) n).hom) := by
  let M i := ↥((B i).homology n)
  let k := DirectSum.toModule R ι _ (fun i => (homologyMap (f i) n).hom)
  constructor
  · have comp (i) (x : ⨁ j, M j) : homologyMap (g i) n (k x) = DirectSum.component R ι M i x := by
      induction x using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
      | of j a =>
        change homologyMap (g i) n (k (DirectSum.lof R ι M j a)) = DirectSum.component R ι M i (DirectSum.lof R ι M j a)
        unfold k
        rw [DirectSum.toModule_lof,DirectSum.component.of]
        change homologyMap (g i) n (homologyMap (f j) n a) = _
        rw [← ModuleCat.comp_apply,← homologyMap_comp]
        by_cases e : j = i
        · subst j
          simp [hs]
        · simp [hd j i e,e]
    intro x y e
    apply DFinsupp.ext
    intro i
    exact (comp i x).symm.trans ((congrArg (fun a => homologyMap (g i) n a) e).trans (comp i y))
  · intro x
    obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ n)).mp inferInstance x
    obtain ⟨s,hs'⟩ := hf n (A.iCycles n z)
    refine ⟨∑ i ∈ s, DirectSum.lof R ι M i ((B i).homologyπ n (cyclesMap (g i) n z)),?_⟩
    rw [map_sum]
    simp only [M,DirectSum.toModule_lof]
    change (∑ i ∈ s, homologyMap (f i) n ((B i).homologyπ n (cyclesMap (g i) n z))) = _
    simp only [class_map,← map_sum]
    apply congrArg
    apply (ModuleCat.mono_iff_injective (A.iCycles n)).mp inferInstance
    simp only [map_sum,cycle_map,hs']
end Families

section Partition
open Top03Specs.LocalSingular (initial)
variable (D : ι → Set P.space) (ho : ∀ i, IsOpen (D i))
  (hd : Pairwise (fun i j => Disjoint (D i) (D j))) (hc : ⋃ i, D i = Set.univ)

include hd in
lemma unique_piece {i j : ι} {s : Simplex P.space n}
    (hi : s ∈ Set.range (emb P (D i))) (hj : s ∈ Set.range (emb P (D j))) : i = j := by
  by_contra hne
  exact Set.disjoint_left.mp (hd hne) ((emb_mem P _ s).mp hi (initial _))
    ((emb_mem P _ s).mp hj (initial _))

include ho hd hc in
lemma in_piece (s : Simplex P.space n) : ∃ i, s ∈ Set.range (emb P (D i)) := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (show realize s (initial _) ∈ ⋃ i, D i by rw [hc]; trivial)
  have hcl : IsClopen (D i) := by
    refine ⟨?_,ho i⟩
    rw [← isOpen_compl_iff, Set.compl_eq_univ_sdiff, ← hc,Set.iUnion_sdiff]
    apply isOpen_iUnion
    intro j
    by_cases e : j = i
    · simp [e]
    · rw [(hd e).sdiff_eq_left]
      exact ho j
  have he := (hcl.preimage (realize s).continuous).eq_univ ⟨initial _,hi⟩
  refine ⟨i,(emb_mem P _ s).mpr fun x => ?_⟩
  change x ∈ realize s ⁻¹' D i
  rw [he]
  trivial

include ho hd hc in
lemma pieces_induct {p : RelativeChain P L n → Prop} (x : RelativeChain P L n)
    (hz : p 0) (hi : ∀ i y, p (inc P L (D i) n y))
    (ha : ∀ a b, p a → p b → p (a+b)) : p x := by
  refine rel_induct P L x hz ?_ ha
  intro s a
  obtain ⟨i,t,rfl⟩ := in_piece P D ho hd hc s
  rw [← inc_gen]
  exact hi _ _

include ho hd hc in
lemma chain_partition (n : ℕ) : Function.Bijective (DirectSum.toModule R ι _
    fun i => (homologyMap (enter h P L (D i)) n).hom) := by
  let A := chains h P L
  let B i := chains h (cut P (D i)) (res P L (D i))
  let f (i) : B i ⟶ A := enter h P L (D i)
  choose r hr hz using fun i n => inc_split P L (D i) n
  have off (i j : ι) (e : j ≠ i) (n : ℕ) (x : RelativeChain (cut P (D j)) (res P L (D j)) n) :
      r i n (inc P L (D j) n x) = 0 := by
    induction x using rel_induct (cut P (D j)) (res P L (D j)) with
    | hz => simp
    | ha x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
    | hg s a =>
      rw [inc_gen]
      exact hz i n _ (fun he => e (unique_piece P D hd ⟨s,rfl⟩ he)) a
  let g (i) : A ⟶ B i := ChainComplex.ofHom (fun n => ModuleCat.ofHom (r i n)) (by
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (B i).d (m+1) m (r i _ x) = r i m (A.d _ m x)
    induction x using pieces_induct P L D ho hd hc with
    | hz => simp
    | ha a b ha hb => simp only [map_add,ha,hb]
    | hi j y =>
      have eq : A.d (m+1) m (inc P L (D j) _ y) =
          inc P L (D j) m ((B j).d (m+1) m y) :=
        congrArg (fun k : (B j).X (m+1) ⟶ A.X m => k y) ((f j).comm _ _)
      rw [eq]
      by_cases e : j = i
      · subst j
        rw [hr,hr]
      · rw [off i j e,off i j e,map_zero])
  apply sum_homology f g
  · intro i
    exact HomologicalComplex.Hom.ext (funext fun m => ModuleCat.hom_ext (LinearMap.ext (hr i m)))
  · intro i j he
    exact HomologicalComplex.Hom.ext (funext fun m => ModuleCat.hom_ext (LinearMap.ext (off j i he m)))
  · intro m x
    suffices ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t →
        (∑ i ∈ t, inc P L (D i) m (r i m x)) = x by
      obtain ⟨s,hs⟩ := this
      exact ⟨s,hs s le_rfl⟩
    induction x using pieces_induct P L D ho hd hc with
    | hz => exact ⟨∅,by simp⟩
    | ha a b ha hb =>
      obtain ⟨s,hs⟩ := ha
      obtain ⟨t,ht⟩ := hb
      refine ⟨s ∪ t, fun u hu => ?_⟩
      simp only [map_add, Finset.sum_add_distrib,hs u (Finset.subset_union_left.trans hu),
        ht u (Finset.subset_union_right.trans hu)]
    | hi j y =>
      refine ⟨{j},fun t ht => ?_⟩
      rw [Finset.sum_eq_single_of_mem j (ht (Finset.mem_singleton_self _)),hr]
      intro i _ e
      rw [off i j e.symm,map_zero]

include ho hd hc in
lemma cochain_partition (n : ℕ) : Function.Bijective
    (LinearMap.pi fun i => (homologyMap (restrict h P L (D i)) n).hom) := by
  apply product_homology
  intro m
  constructor
  · intro x y e
    apply Subtype.ext
    funext s
    obtain ⟨i,t,rfl⟩ := in_piece P D ho hd hc s
    exact congrArg (fun z : RelativeCochain (cut P (D i)) (res P L (D i)) m => z.val t)
      (congrFun e i)
  · intro x
    let k (p : Σ i, Simplex (cut P (D i)).space m) := emb P (D p.1) p.2
    have hk : Function.Injective k := by
      rintro ⟨i,s⟩ ⟨j,t⟩ he
      have hij : i = j := unique_piece P D hd ⟨s,rfl⟩ ⟨t,he.symm⟩
      subst j
      cases emb_inj P (D i) m he
      rfl
    obtain ⟨b,hb,_⟩ := extendZero k hk (fun s => Fiber L s)
      (fun p => (show RelativeCochain (cut P (D p.1)) (res P L (D p.1)) m from x p.1).val p.2)
    have hv : b ∈ vanishing P L m := by
      intro s hs
      obtain ⟨i,t,rfl⟩ := in_piece P D ho hd hc s
      exact (hb ⟨i,t⟩).trans ((show RelativeCochain (cut P (D i)) (res P L (D i)) m from x i).property t hs)
    refine ⟨(show RelativeCochain P L m from ⟨b,hv⟩),?_⟩
    funext i
    exact Subtype.ext (funext fun t => hb ⟨i,t⟩)
end Partition

theorem union : unionType.{u,v,w,t} := by
  intro h R _ P L ι D ho hd hc n
  exact ⟨chain_partition P L h D ho hd hc n,cochain_partition P L h D ho hd hc n⟩
end JointTopology.LocalHomology

namespace JointTopology.LocalHomology.Prism
open Opposite
open LocalSmall (D unitS unitC)
open scoped Simplicial
open P202Specs.SingularChains (simplexEquiv chainMap face faceInclusion finsuppFunctor)
open P202.PrismHomotopy (chainPrism)
open Top03Specs.LocalSingular (initial vertex straightPath)

abbrev cylinder (n : ℕ) := TopCat.of (unitInterval × D n)
abbrev formal (n k : ℕ) := Simplex (cylinder n) k →₀ ℤ
abbrev bd (n k : ℕ) : formal n (k+1) →ₗ[ℤ] formal n k := P202Specs.SingularChains.boundary ℤ ℤ (cylinder n) k
def endMap (n : ℕ) (t : unitInterval) : D n ⟶ cylinder n :=
  TopCat.ofHom ⟨fun x => (t,x),by fun_prop⟩
def slide (n : ℕ) : TopCat.Homotopy (endMap n 0) (endMap n 1) where
  toFun x := x
  continuous_toFun := continuous_id
  map_zero_left _ := rfl
  map_one_left _ := rfl

variable {n k : ℕ}
def wall (i : Fin (n+2)) : cylinder n ⟶ cylinder (n+1) :=
  TopCat.ofHom ⟨fun x => (x.1,faceInclusion i x.2),by fun_prop⟩

open MonoidalCategory Functor.LaxMonoidal in
lemma wall_nat (i : Fin (n+2)) :
    (TopCat.toSSet.map (LocalSmall.inc i) ▷ _) ≫ (slide (n+1)).toSSet.h =
    (slide n).toSSet.h ≫ TopCat.toSSet.map (wall i) := by
  have hh : (LocalSmall.inc i ▷ TopCat.I) ≫ (slide (n+1)).h = (slide n).h ≫ wall i := by
    ext x <;> rfl
  dsimp [TopCat.Homotopy.toSSet]
  rw [← whisker_exchange_assoc, μ_natural_left_assoc, ← TopCat.toSSet.map_comp,
    hh,TopCat.toSSet.map_comp]
  simp only [Category.assoc]

open MonoidalCategory in
lemma wall_simplex (i : Fin (n+2)) (j : Fin (n+1)) :
    (TopCat.toSSet.map (LocalSmall.inc i)).app (op ⦋n⦌) ≫
      (slide (n+1)).toSSet.toSimplicialObjectHomotopy.h j =
    (slide n).toSSet.toSimplicialObjectHomotopy.h j ≫
      (TopCat.toSSet.map (wall i)).app (op ⦋n+1⦌) := by
  ext s
  change ((SSet.yonedaEquiv.symm ((TopCat.toSSet.map (LocalSmall.inc i)).app _ s) ▷ _ ≫
      (slide (n+1)).toSSet.h).app _ _) =
    (((SSet.yonedaEquiv.symm s ▷ _ ≫ (slide n).toSSet.h) ≫
      TopCat.toSSet.map (wall i)).app _ _)
  rw [← SSet.yonedaEquiv_symm_comp, comp_whiskerRight, Category.assoc,wall_nat,Category.assoc]

abbrev side (i : Fin (n+2)) (k : ℕ) : formal n k →ₗ[ℤ] formal (n+1) k := ((chainMap ℤ ℤ (wall i)).f k).hom
abbrev prism (n : ℕ) : formal n (n+1) := (chainPrism ℤ ℤ (slide n)).hom n (n+1) (unitC n)
abbrev capS (n : ℕ) (t : unitInterval) := postcompose (endMap n t) (unitS n)
abbrev capC (n : ℕ) (t : unitInterval) : formal n n := Finsupp.single (capS n t) 1

lemma side_prism (i : Fin (n+2)) :
    (chainPrism ℤ ℤ (slide (n+1))).hom n (n+1) (Finsupp.single (face i (unitS (n+1))) 1) =
    side i (n+1) (prism n) := by
  have e : (chainMap ℤ ℤ (LocalSmall.inc i)).f n ≫
      (chainPrism ℤ ℤ (slide (n+1))).hom n (n+1) =
      (chainPrism ℤ ℤ (slide n)).hom n (n+1) ≫ (chainMap ℤ ℤ (wall i)).f (n+1) := by
    simp only [chainPrism, Homotopy.symm_hom,
      CategoryTheory.SimplicialObject.Homotopy.toChainHomotopy,
      CategoryTheory.SimplicialObject.Homotopy.ToChainHomotopy.hom_eq,
      neg_neg, Preadditive.comp_sum, Preadditive.sum_comp,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    simpa [chainMap,P202Specs.SingularChains.chainFunctor,
      CategoryTheory.SimplicialObject.Homotopy.whiskerRight] using
      congrArg ((finsuppFunctor ℤ ℤ).map) (wall_simplex i j)
  have eq : Finsupp.single (face i (unitS (n+1))) (1:ℤ) =
      (chainMap ℤ ℤ (LocalSmall.inc i)).f n (unitC n) :=
    (P202.SingularChains.chainMap_single ℤ ℤ (LocalSmall.inc i) n (unitS n) 1).symm
  rw [eq,← ModuleCat.comp_apply,e]
  rfl

lemma cap_map (n : ℕ) (t : unitInterval) :
    (chainMap ℤ ℤ (endMap n t)).f n (unitC n) = capC n t :=
  P202.SingularChains.chainMap_single ℤ ℤ _ _ (unitS n) 1

lemma prism_zero : capC 0 1 = bd 0 0 (prism 0) + capC 0 0 := by
  have h := (chainPrism ℤ ℤ (slide 0)).comm 0
  rw [Homotopy.dNext_zero_chainComplex,zero_add,Homotopy.prevD_chainComplex] at h
  rw [← cap_map,← cap_map,h]
  rfl

lemma prism_succ (n : ℕ) :
    capC (n+1) 1 = (∑ i : Fin (n+2), (-1:ℤ)^i.val • side i (n+1) (prism n)) +
      bd (n+1) (n+1) (prism (n+1)) + capC (n+1) 0 := by
  have h := (chainPrism ℤ ℤ (slide (n+1))).comm (n+1)
  rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex] at h
  rw [← cap_map,← cap_map,h]
  have e : (P202Specs.SingularChains.complex ℤ ℤ (D (n+1))).d (n+1) n (unitC (n+1)) =
      ∑ i : Fin (n+2), (-1:ℤ)^i.val • Finsupp.single (face i (unitS (n+1))) 1 :=
    P202.SingularChains.boundary_single ℤ ℤ _ _ _ _
  change (show formal (n+1) (n+1) from (chainPrism ℤ ℤ (slide (n+1))).hom n (n+1)
      ((P202Specs.SingularChains.complex ℤ ℤ (D (n+1))).d (n+1) n (unitC (n+1)))) +
      bd (n+1) (n+1) (prism (n+1)) + (show formal (n+1) (n+1) from (chainMap ℤ ℤ (endMap (n+1) 0)).f (n+1) (unitC (n+1))) = _
  rw [e,map_sum]
  simp only [map_zsmul,side_prism]

open private domainContractible from MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.LocalSingularComplexes
local instance cylContr (n : ℕ) : ContractibleSpace (cylinder n) := by
  let : ContractibleSpace unitInterval := (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  let : ContractibleSpace (D n) := domainContractible (op ⦋n⦌)
  exact inferInstanceAs (ContractibleSpace (unitInterval × D n))

universe u v w
variable {R : Type u} [CommRing R] {X Y : TopCat.{w}}
  (G : C(unitInterval × X,Y)) (K : System.{u,v} R Y)
def endpoint (t : unitInterval) : X ⟶ Y :=
  TopCat.ofHom ⟨fun x => G (t,x), by fun_prop⟩
def tracks : ContinuousMap.Homotopy (endpoint G 0).hom (endpoint G 1).hom where
  toContinuousMap := G
  map_zero_left _ := rfl
  map_one_left _ := rfl

abbrev base (n : ℕ) : cylinder n := (0, initial (op ⦋n⦌))
abbrev chart (s : Simplex X n) : C(cylinder n,Y) :=
  ⟨fun x => G (x.1,realize s x.2),by fun_prop⟩
abbrev cell (s : Simplex X n) (q : Simplex (cylinder n) k) : Simplex Y k :=
  (simplexEquiv _ _).symm ((chart G s).comp (realize q))
abbrev route (s : Simplex X n) (q : Simplex (cylinder n) k) :=
  (FundamentalGroupoid.map (chart G s)).map (FundamentalGroupoid.fromPath
    ⟦PathConnectedSpace.somePath (base n) (realize q (initial (op ⦋k⦌)))⟧)
abbrev start (s : Simplex X n) := Fiber K (postcompose (endpoint G 0) s)
def move (s : Simplex X n) (q : Simplex (cylinder n) k) :
    start G K s ≃ₗ[R] Fiber K (cell G s q) :=
  (K.mapIso ((Groupoid.isoEquivHom _ _).symm (route G s q))).toLinearEquiv

open Top03Specs.LocalSingular (simplexArrow)
lemma move_face (s : Simplex X n) (q : Simplex (cylinder n) (k+1)) (i : Fin (k+2))
    (a : start G K s) :
    faceTransport K i (cell G s q) (move G K s q a) = move G K s (face i q) a := by
  let r := simplexArrow (SimplexCategory.δ i).op q
  have e : route G s q ≫ (FundamentalGroupoid.map (chart G s)).map r = route G s (face i q) := by
    unfold route
    rw [← Functor.map_comp]
    congr 1
    exact @Subsingleton.elim (Path.Homotopic.Quotient (base n) (realize (face i q) (initial _))) _ _ _
  change K.map ((FundamentalGroupoid.map (chart G s)).map r) (K.map (route G s q) a) =
    K.map (route G s (face i q)) a
  rw [← e,K.map_comp]
  rfl

lemma move_wall (s : Simplex X (n+1)) (i : Fin (n+2)) (q : Simplex (cylinder n) k)
    (a : start G K s) :
    move G K (face i s) q (faceTransport K i (postcompose (endpoint G 0) s) a) =
      move G K s (postcompose (wall i) q) a := by
  let r := (FundamentalGroupoid.map (endMap (n+1) 0).hom).map
    (FundamentalGroupoid.fromPath ⟦straightPath (initial (op ⦋n+1⦌))
      (faceInclusion i (initial (op ⦋n⦌)))⟧)
  let t := (FundamentalGroupoid.map (wall i).hom).map (FundamentalGroupoid.fromPath
    ⟦PathConnectedSpace.somePath (base n) (realize q (initial (op ⦋k⦌)))⟧)
  let F := FundamentalGroupoid.map (chart G s)
  have e : F.map r ≫ F.map t = route G s (postcompose (wall i) q) := by
    rw [← Functor.map_comp]
    unfold route
    congr 1
    exact @Subsingleton.elim (Path.Homotopic.Quotient (base (n+1))
      (realize (postcompose (wall i) q) (initial _))) _ _ _
  change K.map (F.map t) (K.map (F.map r) a) = K.map (route G s (postcompose (wall i) q)) a
  rw [← e,K.map_comp]
  rfl

lemma move_zero (s : Simplex X n) (a : start G K s) :
    move G K s (capS n 0) a = a := by
  have e : route G s (capS n 0) = 𝟙 _ := by
    unfold route
    rw [← (FundamentalGroupoid.map (chart G s)).map_id]
    congr 1
    exact @Subsingleton.elim (Path.Homotopic.Quotient (base n) (base n)) _ _ _
  change K.map (route G s (capS n 0)) a = a
  rw [e,K.map_id]
  rfl

abbrev η := (homotopyIso (tracks G) K).hom
lemma move_one (s : Simplex X n) (a : start G K s) :
    move G K s (capS n 1) a = (η G K).app ⟨vertex s 0⟩ a := by
  let p : Path (base n) (realize (capS n 1) (initial _)) :=
    ⟨⟨fun t => (t,initial (op ⦋n⦌)),by fun_prop⟩,rfl,rfl⟩
  have e : route G s (capS n 1) = (FundamentalGroupoid.map (chart G s)).map
      (FundamentalGroupoid.fromPath ⟦p⟧) := by
    unfold route
    congr 1
    exact @Subsingleton.elim (Path.Homotopic.Quotient (base n)
      (realize (capS n 1) (initial _))) _ _ _
  change K.map (route G s (capS n 1)) a = _
  rw [e]
  rfl

def act (s : Simplex X n) (k : ℕ) : formal n k →ₗ[ℤ] (start G K s →ₗ[R] Chain K k) :=
  Finsupp.linearCombination ℤ fun q =>
    (generator K (cell G s q)).comp (move G K s q).toLinearMap

def test (s : Simplex X n) (k : ℕ) : formal n k →ₗ[ℤ] (Cochain K k →ₗ[R] start G K s) :=
  Finsupp.linearCombination ℤ fun q =>
    (move G K s q).symm.toLinearMap.comp
      (LinearMap.proj (φ := fun t : Simplex Y k => Fiber K t) (cell G s q))

lemma act_single (s : Simplex X n) (q : Simplex (cylinder n) k) (a : start G K s) :
    act G K s k (Finsupp.single q 1) a = generator K (cell G s q) (move G K s q a) := by
  unfold act
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

lemma test_single (s : Simplex X n) (q : Simplex (cylinder n) k) (b : Cochain K k) :
    test G K s k (Finsupp.single q 1) b = (move G K s q).symm (b (cell G s q)) := by
  unfold test
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

lemma elementary {p : formal n k → Prop} (c : formal n k) (hz : p 0)
    (ha : ∀ x y, p x → p y → p (x+y))
    (hs : ∀ z : ℤ, ∀ q, p (z • Finsupp.single q 1)) : p c := by
  induction c using Finsupp.induction_linear with
  | zero => exact hz
  | add x y hx hy => exact ha x y hx hy
  | single q z => simpa [← Finsupp.single_smul] using hs z q

lemma act_bd (s : Simplex X n) (c : formal n (k+1)) (a : start G K s) :
    act G K s k (bd n k c) a = boundary K k (act G K s (k+1) c a) := by
  induction c using elementary with
  | hz => simp
  | ha x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | hs z q =>
    have e : bd n k (Finsupp.single q 1) =
        ∑ i : Fin (k+2), (-1:ℤ)^i.val • Finsupp.single (face i q) 1 :=
      P202.SingularChains.boundary_single ℤ ℤ _ _ _ _
    simp only [map_zsmul,LinearMap.smul_apply,e,map_sum,LinearMap.sum_apply,act_single,boundary_gen]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun x => (-1:ℤ)^i.val • generator K (face i (cell G s q)) x)
      (move_face G K s q i a).symm

lemma test_bd (s : Simplex X n) (c : formal n (k+1)) (b : Cochain K k) :
    test G K s k (bd n k c) b = test G K s (k+1) c (coboundary K k b) := by
  induction c using elementary with
  | hz => simp
  | ha x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | hs z q =>
    have e : bd n k (Finsupp.single q 1) =
        ∑ i : Fin (k+2), (-1:ℤ)^i.val • Finsupp.single (face i q) 1 :=
      P202.SingularChains.boundary_single ℤ ℤ _ _ _ _
    simp only [map_zsmul,LinearMap.smul_apply,e,map_sum,LinearMap.sum_apply,test_single,coboundary_eval]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (fun x : start G K s => (-1:ℤ)^i.val • x)
    apply (move G K s (face i q)).injective
    rw [LinearEquiv.apply_symm_apply,← move_face,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    rfl

lemma side_single (i : Fin (n+2)) (q : Simplex (cylinder n) k) :
    side i k (Finsupp.single q 1) = Finsupp.single (postcompose (wall i) q) 1 :=
  P202.SingularChains.chainMap_single ℤ ℤ (wall i) k q 1

lemma act_wall (s : Simplex X (n+1)) (i : Fin (n+2)) (c : formal n k) (a : start G K s) :
    act G K s k (side i k c) a =
      act G K (face i s) k c (faceTransport K i (postcompose (endpoint G 0) s) a) := by
  induction c using elementary with
  | hz => simp
  | ha x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | hs z q =>
    simp only [map_zsmul,LinearMap.smul_apply,side_single,act_single,move_wall]
    rfl

lemma test_wall (s : Simplex X (n+1)) (i : Fin (n+2)) (c : formal n k) (b : Cochain K k) :
    test G K s k (side i k c) b =
      (faceTransport K i (postcompose (endpoint G 0) s)).symm (test G K (face i s) k c b) := by
  induction c using elementary with
  | hz => simp
  | ha x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | hs z q =>
    simp only [map_zsmul,LinearMap.smul_apply,side_single,test_single]
    apply congrArg (fun x : start G K s => z • x)
    apply (move G K s (postcompose (wall i) q)).injective
    rw [LinearEquiv.apply_symm_apply,← move_wall,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    rfl

open private transport_natural inverse_natural from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalCompare
variable {K} {L : System.{u,v} R X} (a : L ⟶ pullback (endpoint G 0) K)
    (b : pullback (endpoint G 1) K ⟶ L)

def forward (n : ℕ) : Chain L n →ₗ[R] Chain K (n+1) :=
  DirectSum.toModule (M := fun s : Simplex X n => Fiber L s) R _ _ fun s =>
    (act G K s (n+1) (prism n)).comp (a.app ⟨vertex s 0⟩).hom

def backward (n : ℕ) : Cochain K (n+1) →ₗ[R] Cochain L n :=
  LinearMap.pi (φ := fun s : Simplex X n => Fiber L s) fun s =>
    ((η G K ≫ b).app ⟨vertex s 0⟩).hom.comp (test G K s (n+1) (prism n))

lemma forward_gen (s : Simplex X n) (x : Fiber L s) :
    forward G a n (generator L s x) = act G K s (n+1) (prism n) (a.app ⟨vertex s 0⟩ x) := by
  unfold forward generator
  rw [DirectSum.toModule_lof]
  rfl

lemma backward_eval (s : Simplex X n) (x : Cochain K (n+1)) :
    backward G b n x s = (η G K ≫ b).app ⟨vertex s 0⟩ (test G K s (n+1) (prism n) x) := rfl

lemma forward_zero (x : Chain L 0) :
    push (endpoint G 1) (K := K) (a ≫ η G K) 0 x =
    boundary K 0 (forward G a 0 x) + push (endpoint G 0) a 0 x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]; abel
  | of s y =>
    change push _ _ _ (generator L s y) = boundary K 0 (forward G a 0 (generator L s y)) + push _ _ _ (generator L s y)
    have e := congrArg (fun c => act G K s 0 c (a.app ⟨vertex s 0⟩ y)) prism_zero
    simp only [map_add,LinearMap.add_apply,act_bd,capC,act_single,move_zero,move_one] at e
    rw [push_gen,push_gen,forward_gen]
    exact e

lemma forward_succ (n : ℕ) (x : Chain L (n+1)) :
    push (endpoint G 1) (K := K) (a ≫ η G K) (n+1) x =
    forward G a n (boundary L n x) + boundary K (n+1) (forward G a (n+1) x) +
      push (endpoint G 0) a (n+1) x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]; abel
  | of s y =>
    have e := congrArg (fun c => act G K s (n+1) c (a.app ⟨vertex s 0⟩ y)) (prism_succ n)
    simp only [map_add,LinearMap.add_apply,act_bd,capC,act_single,move_zero,move_one,
      map_sum,LinearMap.sum_apply,map_zsmul,LinearMap.smul_apply,act_wall] at e
    change push (endpoint G 1) (K := K) (a ≫ η G K) (n+1) (generator L s y) =
      forward G a n (boundary L n (generator L s y)) +
        boundary K (n+1) (forward G a (n+1) (generator L s y)) +
        push (endpoint G 0) a (n+1) (generator L s y)
    simp only [push_gen,boundary_gen,map_sum,map_zsmul,forward_gen,transport_natural]
    exact e

lemma test_zero (s : Simplex X n) (x : Cochain K n) :
    test G K s n (capC n 0) x = x (postcompose (endpoint G 0) s) := by
  unfold capC
  rw [test_single]
  exact (LinearEquiv.symm_apply_eq _).mpr (move_zero G K s _).symm

lemma test_one (s : Simplex X n) (x : Cochain K n) :
    (η G K ≫ b).app ⟨vertex s 0⟩ (test G K s n (capC n 1) x) =
      b.app ⟨vertex s 0⟩ (x (postcompose (endpoint G 1) s)) := by
  unfold capC
  rw [test_single]
  change b.app _ ((η G K).app ⟨vertex s 0⟩ _) = _
  rw [← move_one,LinearEquiv.apply_symm_apply]
  rfl

lemma backward_zero (x : Cochain K 0) :
    pull (endpoint G 1) b 0 x = backward G b 0 (coboundary K 0 x) +
      pull (endpoint G 0) (K := K) (η G K ≫ b) 0 x := by
  funext s
  have e := congrArg (fun c => (η G K ≫ b).app ⟨vertex s 0⟩ (test G K s 0 c x)) prism_zero
  simp only [map_add,LinearMap.add_apply,test_bd,test_zero,test_one] at e
  exact e

lemma backward_succ (n : ℕ) (x : Cochain K (n+1)) :
    pull (endpoint G 1) b (n+1) x = backward G b (n+1) (coboundary K (n+1) x) +
      coboundary L n (backward G b n x) + pull (endpoint G 0) (K := K) (η G K ≫ b) (n+1) x := by
  funext s
  have e := congrArg (fun c => (η G K ≫ b).app ⟨vertex s 0⟩ (test G K s (n+1) c x)) (prism_succ n)
  simp only [map_add,LinearMap.add_apply,test_bd,test_zero,test_one,map_sum,LinearMap.sum_apply,
    map_zsmul,LinearMap.smul_apply,test_wall] at e
  simp only [Pi.add_apply,pull_eval,coboundary_eval,backward_eval,inverse_natural]
  exact e.trans (congrArg (· + _) (add_comm _ _))

section Relative
variable {P Q : Pair.{w}} (T : C(unitInterval × P.space,Q.space))
  (ht : ∀ t (x : P.subspace), T (t,x.val) ∈ Q.subspace)
  {A : System.{u,v} R P.space} {B : System.{u,v} R Q.space}
  (α : A ⟶ pullback (endpoint T 0) B) (β : pullback (endpoint T 1) B ⟶ A)

def atTime (t : unitInterval) : P ⟶ Q :=
  ⟨endpoint T t, fun x hx => ht t ⟨x,hx⟩⟩

include ht in
lemma inside_cell (s : Simplex P.space n) (hs : inside P s) (q : Simplex (cylinder n) k) :
    inside Q (cell T s q) :=
  fun x => ht (realize q x).1 ⟨_,hs (realize q x).2⟩

def relForward (ht : ∀ t (x : P.subspace), T (t,x.val) ∈ Q.subspace) (n : ℕ) :
    RelativeChain P A n →ₗ[R] RelativeChain Q B (n+1) :=
  (supported P A n).mapQ (supported Q B (n+1)) (forward T α n) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,hs,x,rfl⟩
    change forward T α n (generator A s x) ∈ supported Q B (n+1)
    rw [forward_gen]
    generalize prism n = c
    induction c using elementary with
    | hz => simp
    | ha c d hc hd =>
      rw [map_add,LinearMap.add_apply]
      exact Submodule.add_mem _ hc hd
    | hs z q =>
      rw [map_zsmul,LinearMap.smul_apply,act_single]
      exact (supported Q B (n+1)).toAddSubgroup.zsmul_mem
        (Submodule.subset_span ⟨cell T s q,inside_cell T ht s hs q,_,rfl⟩) _)

def relBackward (ht : ∀ t (x : P.subspace), T (t,x.val) ∈ Q.subspace) (n : ℕ) :
    RelativeCochain Q B (n+1) →ₗ[R] RelativeCochain P A n :=
  (backward T β n).restrict (by
    intro x hx s hs
    rw [backward_eval]
    generalize prism n = c
    induction c using elementary with
    | hz => simp
    | ha c d hc hd => rw [map_add,LinearMap.add_apply,map_add,hc,hd,add_zero]
    | hs z q =>
      rw [map_zsmul,LinearMap.smul_apply,test_single,hx _ (inside_cell T ht s hs q),
        map_zero,smul_zero,map_zero])

variable (h : pairsType.{u,v,w})

def chainHomotopy (ht : ∀ t (x : P.subspace), T (t,x.val) ∈ Q.subspace) :
    Homotopy (cov h (atTime T ht 1) (K := B) (α ≫ η T B)) (cov h (atTime T ht 0) (K := B) α) where
  hom i j := if e : j = i+1 then e.symm ▸
    (show (chains h P A).X i ⟶ (chains h Q B).X (i+1) from ModuleCat.ofHom (relForward T α ht i))
    else 0
  zero i j hij := by split; exact (hij ‹j = i+1›.symm).elim; rfl
  comm i := by
    rw [Homotopy.prevD_chainComplex]
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex,zero_add]
      simp only [chains,ChainComplex.of_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨y,rfl⟩ := (supported P A 0).mkQ_surjective x
      have e := congrArg (supported Q B 0).mkQ (forward_zero T α y)
      rw [map_add] at e
      exact e
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex]
      simp only [chains,ChainComplex.of_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨y,rfl⟩ := (supported P A (n+1)).mkQ_surjective x
      have e := congrArg (supported Q B (n+1)).mkQ (forward_succ T α n y)
      rw [map_add,map_add] at e
      exact e

def cochainHomotopy (ht : ∀ t (x : P.subspace), T (t,x.val) ∈ Q.subspace) :
    Homotopy (contra h (atTime T ht 1) (K := B) β)
      (contra h (atTime T ht 0) (K := B) (η T B ≫ β)) where
  hom i j := if e : j+1 = i then e ▸
    (show (cochains h Q B).X (j+1) ⟶ (cochains h P A).X j from ModuleCat.ofHom (relBackward T β ht j))
    else 0
  zero i j hij := by split; exact (hij ‹_›).elim; rfl
  comm i := by
    rw [Homotopy.dNext_cochainComplex]
    cases i with
    | zero =>
      rw [Homotopy.prevD_zero_cochainComplex,add_zero]
      simp only [cochains,CochainComplex.of_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (backward_zero T β x.val))
    | succ n =>
      rw [Homotopy.prevD_succ_cochainComplex]
      simp only [cochains,CochainComplex.of_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (backward_succ T β n x.val))

include ht in
lemma along (A : System.{u,v} R P.space) (B : System.{u,v} R Q.space)
    (f g : P ⟶ Q) (H : ContinuousMap.Homotopy f.map.hom g.map.hom)
    (e : H.toContinuousMap = T) (ef : atTime T ht 0 = f) (eg : atTime T ht 1 = g) (n : ℕ) :
    (∀ a : A ⟶ pullback f.map B, homologyMap (cov h f a) n =
      homologyMap (cov h g (a ≫ (homotopyIso H B).hom)) n) ∧
    (∀ b : pullback g.map B ⟶ A, homologyMap (contra h f ((homotopyIso H B).hom ≫ b)) n =
      homologyMap (contra h g b) n) := by
  subst f g
  have eH : H = tracks T := by
    ext x
    exact DFunLike.congr_fun e x
  subst H
  exact ⟨fun a => ((chainHomotopy T a h ht).homologyMap_eq n).symm,
    fun b => ((cochainHomotopy T b h ht).homologyMap_eq n).symm⟩
end Relative
end JointTopology.LocalHomology.Prism

namespace JointTopology.LocalHomology
universe u v w
theorem homotopy : homotopyType.{u,v,w} := by
  intro h R _ P Q A B f g H hH n
  apply Prism.along H.toContinuousMap hH h A B f g H rfl _ _ n
  · apply P202Specs.RelativeSingularChains.PairMap.ext
    ext x
    exact H.map_zero_left x
  · apply P202Specs.RelativeSingularChains.PairMap.ext
    ext x
    exact H.map_one_left x

variable {R : Type u} [CommRing R] {P Q : Pair.{w}}
  {L : System.{u,v} R P.space} {K : System.{u,v} R Q.space}

lemma cov_gen (h : pairsType.{u,v,w}) (f : P ⟶ Q) (a : L ⟶ pullback f.map K)
    (n : ℕ) (s : Simplex P.space n) (x : Fiber L s) :
    (cov h f a).f n (gen P L s x) =
      gen Q K (postcompose f.map s) (a.app ⟨Top03Specs.LocalSingular.vertex s 0⟩ x) := by
  change (supported Q K n).mkQ (push f.map a n (generator L s x)) = _
  rw [push_gen]
  rfl

lemma cov_ext (h : pairsType.{u,v,w}) {D : ChainComplex (ModuleCat.{max v w} R) ℕ}
    (f g : chains h P L ⟶ D)
    (he : ∀ n (s : Simplex P.space n) (x : Fiber L s),
      f.f n (gen P L s x) = g.f n (gen P L s x)) : f = g := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change f.f n c = g.f n c
  induction c using rel_induct P L with
  | hz => simp
  | ha x y hx hy => simp only [map_add,hx,hy]
  | hg s x => exact he n s x

theorem tripleNaturality : tripleNaturalityType.{u,v,w} := by
  intro h R _ P Q L K U V f m
  constructor
  · intro a
    constructor
    · apply cov_ext
      intro n s x
      simp only [enter,comp_f,ModuleCat.comp_apply,cov_gen]
      rfl
    · apply cov_ext
      intro n s x
      simp only [quotientMap,comp_f,ModuleCat.comp_apply,cov_gen]
      rfl
  · intro b
    constructor <;> apply HomologicalComplex.Hom.ext <;> funext n <;>
      apply ModuleCat.hom_ext <;> apply LinearMap.ext <;> intro x <;>
      apply Subtype.ext <;> funext s <;> rfl
end JointTopology.LocalHomology
