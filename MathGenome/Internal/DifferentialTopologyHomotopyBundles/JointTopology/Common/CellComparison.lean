import Mathlib.RepresentationTheory.Rep.Basic
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Homology.Refinements
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CellComparison
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CellChains
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFreeCone
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202.Cellular P202Specs.RelativeSingularChains P202Specs.CellularChains
open P202Specs.SingularChains JointTopology.CellQuotients JointTopology.CellChains
open P202Specs.RelativeFundamentalClass.Triple
universe u v w
namespace JointTopology.CellComparison
variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] {G : Type u} {H : Type v} [Group G] [Group H]
variable {A : Subcomplex X} (a : Action G A)
open Set
set_option backward.isDefEq.respectTransparency false

lemma pointFree {x : X} (hx : x ∉ A.carrier) (g : G) (hg : (a.act g).map x = x) :
    g = 1 := by
  have hc : x ∈ ⋃ n, ⋃ c : Cell X n, openCell X n c := by
    rw [CWStructure.cover]
    exact mem_univ _
  obtain ⟨n,hn⟩ := mem_iUnion.mp hc
  obtain ⟨c,z,rfl⟩ := mem_iUnion.mp hn
  let i : Index A n := ⟨c, fun h => hx (mem_iUnion.mpr ⟨n,
    mem_iUnion.mpr ⟨⟨c,h⟩,z,rfl⟩⟩)⟩
  apply a.free n g i
  apply Subtype.ext
  have he : interiorMap X n (a.perm n g i).val z = interiorMap X n c z :=
    (a.transport n g i (interiorInclusion n z)).symm.trans hg
  have eq : (⟨n,(a.perm n g i).val⟩ : Σ m, Cell X m) = ⟨n,c⟩ :=
    CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _
      ⟨z,he⟩ ⟨z,rfl⟩
  exact eq_of_heq (Sigma.mk.inj eq).2

theorem simplexFree : Expected.simplexFree.{u,w} := by
  rintro X _ _ A G _ a n s ⟨t,ht⟩ g hg
  exact pointFree a ht g (hg t)

lemma perm_ext (n : ℕ) (i j : Index A n)
    (h : ∀ z, characteristic X n i.val z = characteristic X n j.val z) : i = j := by
  let z : OpenDisk n := ⟨0, by simp⟩
  have eq : (⟨n,i.val⟩ : Σ m, Cell X m) = ⟨n,j.val⟩ :=
    CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _
      ⟨z,h (interiorInclusion n z)⟩ ⟨z,rfl⟩
  exact Subtype.ext (eq_of_heq (Sigma.mk.inj eq).2)

lemma perm_mul (n : ℕ) (g h : G) (i : Index A n) :
    a.perm n (g*h) i = a.perm n g (a.perm n h i) := by
  apply perm_ext
  intro z
  rw [← a.transport, a.mul, a.transport, a.transport]

lemma perm_one (n : ℕ) (i : Index A n) : a.perm n 1 i = i := by
  apply perm_ext
  intro z
  rw [← a.transport, a.one]

lemma cellBasis (n : ℕ) :
    ∃ b : Module.Basis (Index A n) ℤ (group A ℤ ℤ n),
      ∀ g i, leftC a g n (b i) = b (a.perm n g i) := by
  obtain ⟨d⟩ := (columns ℤ ℤ A n).2.1
  obtain ⟨e,he⟩ := diskSum ℤ ℤ A n n
  let b : Module.Basis (Index A n) ℤ (group A ℤ ℤ n) :=
    .ofRepr ((Finsupp.mapRange.linearEquiv d).trans e).symm
  let T := relativeHomologyFunctor ℤ ℤ (n : ℤ)
  have hb (i : Index A n) : b i = T.map (diskMap A n i) (d 1) := by
    dsimp [b, Module.Basis.coe_ofRepr]
    rw [Finsupp.mapRange.linearEquiv_apply,Finsupp.mapRange_single,he]
  refine ⟨b,fun g i => ?_⟩
  rw [hb,hb]
  have eq : diskMap A n i ≫ onLayer A A (a.act g) (a.stable g) n =
      diskMap A n (a.perm n g i) := by
    apply PairMap.ext
    ext x
    apply Subtype.ext
    exact a.transport n g i x.down
  change (T.map (diskMap A n i) ≫ T.map _) (d 1) = _
  rw [← T.map_comp,eq]

/-- Choose equivariant lifts for a free permutation action. No finiteness,
and no freeness on the target, are needed. -/
lemma chooseFree {I : Type w} {V : Type v} (ρ : G → I → I)
    (one : ∀ i, ρ 1 i = i) (mul : ∀ g h i, ρ (g*h) i = ρ g (ρ h i))
    (free : ∀ g i, ρ g i = i → g = 1)
    (τ : G → V → V) (comp : ∀ g h x, τ (g*h) x = τ g (τ h x))
    (P : I → V → Prop) (ex : ∀ i, ∃ x, P i x)
    (stable : ∀ g i x, P i x → P (ρ g i) (τ g x)) :
    ∃ f : I → V, (∀ i, P i (f i)) ∧ ∀ g i, f (ρ g i) = τ g (f i) := by
  classical
  let O (i : I) := range (fun g => ρ g i)
  have same (g : G) (i : I) : O (ρ g i) = O i := by
    ext j
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨h*g,mul h g i⟩
    · rintro ⟨h,rfl⟩
      exact ⟨h*g⁻¹,by dsimp only; rw [← mul, inv_mul_cancel_right]⟩
  have mem (i : I) : (O i).Nonempty := ⟨i,1,one i⟩
  let r (i : I) := (mem i).choose
  have re (g : G) (i : I) : r (ρ g i) = r i := by
    unfold r
    congr 1
    exact same g i
  have reach (i : I) : ∃ g, ρ g (r i) = i := by
    obtain ⟨h,hh⟩ := (show r i ∈ O i from (mem i).choose_spec)
    exact ⟨h⁻¹,by rw [← hh, ← mul, inv_mul_cancel,one]⟩
  choose k hk using reach
  choose y hy using ex
  refine ⟨fun i => τ (k i) (y (r i)),fun i => ?_,fun g i => ?_⟩
  · simpa only [hk] using stable (k i) (r i) _ (hy (r i))
  · have ke : k (ρ g i) = g * k i := by
      apply inv_mul_eq_one.mp
      apply free _ (r i)
      rw [mul,mul,hk]
      have h := hk (ρ g i)
      rw [re] at h
      conv_lhs => arg 2; rw [← h]
      rw [← mul,inv_mul_cancel,one]
    dsimp only
    rw [ke,re,comp]

open CategoryTheory.Preadditive
section Correction
variable {S : ShortComplex (ChainComplex (ModuleCat.{w} ℤ) ℤ)}
    (hS : S.ShortExact) {P : ModuleCat.{w} ℤ} [Projective P]

/-- A projective family of cycles with zero class can be filled linearly. -/
lemma fill (K : ChainComplex (ModuleCat.{w} ℤ) ℤ) {i j : ℤ}
    (h : (ComplexShape.down ℤ).Rel i j) (z : P ⟶ K.cycles j)
    (hz : z ≫ K.homologyπ j = 0) :
    ∃ x : P ⟶ K.X i, x ≫ K.d i j = z ≫ K.iCycles j := by
  obtain ⟨Q,π,hπ,x,hx⟩ :=
    (K.comp_homologyπ_eq_zero_iff_up_to_refinements i j
      (ComplexShape.prev_eq' _ h) z).mp hz
  refine ⟨Projective.factorThru (𝟙 P) π ≫ x,?_⟩
  rw [Category.assoc, ← K.toCycles_i, ← Category.assoc x, ← hx,
    Category.assoc π, Projective.factorThru_comp_assoc,Category.id_comp]

/-- Correct a lifted relative cycle by a lower-stage chain to prescribe
its boundary exactly, keeping its projection unchanged. -/
lemma correct {i j : ℤ} (h : (ComplexShape.down ℤ).Rel i j)
    (z : P ⟶ S.X₃.cycles i) (b : P ⟶ S.X₁.cycles j)
    (hb : z ≫ S.X₃.homologyπ i ≫ hS.δ i j h = b ≫ S.X₁.homologyπ j) :
    ∃ t : P ⟶ S.X₂.X i, t ≫ S.g.f i = z ≫ S.X₃.iCycles i ∧
      t ≫ S.X₂.d i j = b ≫ S.X₁.iCycles j ≫ S.f.f j := by
  have := hS.epi_g
  let x := Projective.factorThru (z ≫ S.X₃.iCycles i) (S.g.f i)
  have hx : x ≫ S.g.f i = z ≫ S.X₃.iCycles i := Projective.factorThru_comp _ _
  have hz : (z ≫ S.X₃.iCycles i) ≫ S.X₃.d i j = 0 := by simp
  have hy : (x ≫ S.X₂.d i j) ≫ S.g.f j = 0 := by
    rw [Category.assoc, ← S.g.comm, ← Category.assoc,hx,hz]
  have := hS.mono_f
  have he := (hS.map (HomologicalComplex.eval _ _ j)).exact
  let y := he.liftFromProjective (x ≫ S.X₂.d i j) hy
  have ey : y ≫ S.f.f j = x ≫ S.X₂.d i j := he.liftFromProjective_comp _ hy
  have hd := hS.δ_eq i j h _ hz x hx y ey _ rfl
  rw [show S.X₃.liftCycles _ _ _ hz = z by
    rw [← cancel_mono (S.X₃.iCycles i),liftCycles_i], hb] at hd
  generalize hw : S.X₁.liftCycles y _ _ _ = w at hd
  obtain ⟨r,hr⟩ := fill S.X₁ h (b - w) (by rw [sub_comp,hd,sub_self])
  refine ⟨x + r ≫ S.f.f i,?_,?_⟩
  · rw [add_comp,hx,Category.assoc, ← comp_f, S.zero, zero_f, comp_zero,add_zero]
  · rw [add_comp,Category.assoc,S.f.comm,← Category.assoc r,hr,sub_comp,sub_comp,
      ← hw,liftCycles_i,ey,Category.assoc,add_sub_cancel]
end Correction

/-- Replace a solution by an equivariant one by translating its values
on representatives. All equivariant linear constraints are preserved. -/
lemma rectify (n : ℕ) {V : ModuleCat.{w} ℤ}
    (τ : G → (V ⟶ V)) (comp : ∀ g h, τ (g*h) = τ h ≫ τ g)
    (t : group A ℤ ℤ n ⟶ V) :
    ∃ F : group A ℤ ℤ n ⟶ V, (∀ g, leftC a g n ≫ F = F ≫ τ g) ∧
      ∀ {W : ModuleCat.{w} ℤ} (d : V ⟶ W) (σ : G → (W ⟶ W)),
        (∀ g, τ g ≫ d = d ≫ σ g) →
        (∀ g, leftC a g n ≫ t ≫ d = t ≫ d ≫ σ g) → F ≫ d = t ≫ d := by
  obtain ⟨b,hb⟩ := cellBasis a n
  let P (i : Index A n) (y : V) := ∃ (g : G) (j : Index A n),
    a.perm n g j = i ∧ y = τ g (t (b j))
  obtain ⟨y,hy,he⟩ := chooseFree (fun g i => a.perm n g i)
    (perm_one a n) (perm_mul a n) (a.free n) (fun g x => τ g x)
    (fun g h x => by rw [comp]; rfl) P
    (fun i => ⟨_,1,i,perm_one a n i,rfl⟩) (by
      rintro g _ _ ⟨h,j,rfl,rfl⟩
      exact ⟨g*h,j,perm_mul a n g h j,by rw [comp]; rfl⟩)
  let F := ModuleCat.ofHom (b.constr ℕ y)
  have hF (i) : F (b i) = y i := b.constr_basis ℕ y i
  refine ⟨F,fun g => ?_,fun {W} d σ hd ht => ?_⟩
  · apply ModuleCat.hom_ext
    apply b.ext
    intro i
    change F (leftC a g n (b i)) = τ g (F (b i))
    rw [hb,hF,hF,he]
  · apply ModuleCat.hom_ext
    apply b.ext
    intro i
    change d (F (b i)) = d (t (b i))
    obtain ⟨g,j,hj,ey⟩ := hy i
    rw [hF,ey,← hj,← hb]
    change (τ g ≫ d) (t (b j)) = (leftC a g n ≫ t ≫ d) (b j)
    rw [hd,ht]
    rfl

open private JointTopology.CellQuotients.flatten from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CellQuotients
abbrev R := relativeFunctor (ordinaryFunctor ℤ ℤ : TopCat.{w} ⥤ _)
abbrev St (A : Subcomplex X) (n : ℕ) := ordinary ℤ ℤ (stagePair A (n+1))
abbrev L (A : Subcomplex X) (n : ℕ) := ordinary ℤ ℤ (layer A n)
abbrev pr (A : Subcomplex X) (n : ℕ) : St A n ⟶ L A n :=
  R.map (tripleProjection (base A n))
abbrev inc (A : Subcomplex X) (n : ℕ) : St A n ⟶ St A (n+1) :=
  R.map (step A (n+1))
abbrev move (n : ℕ) (g : G) : St A n ⟶ St A n :=
  R.map (onStage A A (a.act g) (a.stable g) (n+1))
abbrev rot (n : ℕ) (g : G) : L A n ⟶ L A n :=
  R.map (onLayer A A (a.act g) (a.stable g) n)

lemma move_mul (n : ℕ) (g h : G) : move a n (g*h) = move a n h ≫ move a n g := by
  unfold move
  rw [← Functor.map_comp]
  congr 1
  apply PairMap.ext
  ext x
  apply Subtype.ext
  exact a.mul g h x.val

lemma move_pr (n : ℕ) (g : G) :
    move a n g ≫ pr A n = pr A n ≫ rot a n g := by
  unfold move pr rot
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

lemma move_inc (n : ℕ) (g : G) :
    move a n g ≫ inc A n = inc A n ≫ move a (n+1) g := by
  unfold move inc
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

lemma cellProjective (n : ℕ) (a : Action G A) : Projective (group A ℤ ℤ n) :=
  ModuleCat.projective_of_free (cellBasis a n).choose

lemma representatives (n : ℕ) :
    ∃ z : group A ℤ ℤ n ⟶ (L A n).cycles (n : ℤ),
      z ≫ (L A n).homologyπ (n : ℤ) = 𝟙 _ ∧
      ∀ g, leftC a g n ≫ z = z ≫ cyclesMap (rot a n g) (n : ℤ) := by
  have := cellProjective n a
  let p := (L A n).homologyπ (n : ℤ)
  let t := Projective.factorThru (𝟙 (group A ℤ ℤ n)) p
  have ht : t ≫ p = 𝟙 _ := Projective.factorThru_comp _ _
  have hm (g h : G) : rot a n (g*h) = rot a n h ≫ rot a n g := by
    unfold rot
    rw [← Functor.map_comp]
    congr 1
    apply PairMap.ext
    ext x
    apply Subtype.ext
    exact a.mul g h x.val
  obtain ⟨z,hz,h⟩ := rectify a n (fun g => cyclesMap (rot a n g) (n : ℤ))
    (fun g h => by rw [hm,cyclesMap_comp]) t
  refine ⟨z,?_,hz⟩
  exact (h p (fun g => leftC a g n)
    (fun g => (homologyπ_naturality (rot a n g) (n : ℤ)).symm)
    (fun g => by rw [ht,← Category.assoc,ht,Category.id_comp]; exact Category.comp_id _)).trans ht

structure StageMap (a : Action G A) (n : ℕ) where
  t : group A ℤ ℤ n ⟶ (St A n).X (n : ℤ)
  z : group A ℤ ℤ n ⟶ (L A n).cycles (n : ℤ)
  projects : t ≫ (pr A n).f (n : ℤ) = z ≫ (L A n).iCycles (n : ℤ)
  sectionπ : z ≫ (L A n).homologyπ (n : ℤ) = 𝟙 _
  equiv : ∀ g, leftC a g n ≫ t = t ≫ (move a n g).f (n : ℤ)

lemma stageLift (n : ℕ) (j : ℤ) (b : group A ℤ ℤ n ⟶ (St A n).X j)
    (be : ∀ g, leftC a g n ≫ b = b ≫ (move a n g).f j)
    (lift : ∀ z : group A ℤ ℤ n ⟶ (L A n).cycles (n : ℤ),
      z ≫ (L A n).homologyπ (n : ℤ) = 𝟙 _ →
      ∃ t : group A ℤ ℤ n ⟶ (St A n).X (n : ℤ),
        t ≫ (pr A n).f (n : ℤ) = z ≫ (L A n).iCycles (n : ℤ) ∧
        t ≫ (St A n).d (n : ℤ) j = b) :
    ∃ s : StageMap a n, s.t ≫ (St A n).d (n : ℤ) j = b := by
  obtain ⟨z,hz,ze⟩ := representatives a n
  obtain ⟨t,ht,hd⟩ := lift z hz
  obtain ⟨F,hF,h⟩ := rectify a n (fun g => (move a n g).f (n : ℤ))
    (fun g h => by rw [move_mul,comp_f]) t
  refine ⟨⟨F,z,?_,hz,hF⟩,?_⟩
  · refine (h _ (fun g => (rot a n g).f (n : ℤ)) ?_ ?_).trans ht
    · intro g
      rw [← comp_f,move_pr,comp_f]
    · intro g
      rw [ht,← Category.assoc t,ht,← Category.assoc,ze,Category.assoc,
        Category.assoc,cyclesMap_i]
  · refine (h _ (fun g => (move a n g).f j) (fun g => (move a n g).comm _ _) ?_).trans hd
    intro g
    rw [hd,← Category.assoc t,hd,be]

set_option maxHeartbeats 350000
abbrev D (A : Subcomplex X) (n : ℕ) := CellChains.boundary A ℤ ℤ n

lemma commuteD (n : ℕ) (g : G) :
    leftC a g (n+1) ≫ D A n = D A n ≫ leftC a g n :=
  CellChains.commute ℤ ℤ (onLayer A A (a.act g) (a.stable g) (n+1)) (onLayer A A (a.act g) (a.stable g) n) (lower A (n+1)) (lower A (n+1)) rfl n

def Good {n : ℕ} (s : StageMap a n) :=
  (D A n ≫ s.t) ≫ (St A n).d (n : ℤ) ((ComplexShape.down ℤ).next (n : ℤ)) = 0

def Extends {n : ℕ} (s : StageMap a n) (t : StageMap a (n+1)) :=
  t.t ≫ (St A (n+1)).d ((n+1 : ℕ) : ℤ) (n : ℤ) =
    D A n ≫ s.t ≫ (inc A n).f (n : ℤ)

lemma start : ∃ s : StageMap a 0, Good a s := by
  have := cellProjective 0 a
  have := (ses A ℤ ℤ 0).epi_g
  have hz := (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (stagePair A 1) (-1) (by decide)).1
  obtain ⟨s,hs⟩ := stageLift a 0 (-1) 0 (by intros; simp) (by
    intro z _
    have : Epi ((pr A 0).f (0 : ℤ)) := by
      change Epi (((seqT A ℤ ℤ 0).g).f (0 : ℤ))
      infer_instance
    exact ⟨Projective.factorThru (z ≫ (L A 0).iCycles _) ((pr A 0).f _),
      Projective.factorThru_comp _ _,hz.eq_zero_of_tgt _⟩)
  refine ⟨s,?_⟩
  unfold Good
  rw [(ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel ((0 : ℕ) : ℤ) (-1)
    by simp),Category.assoc,hs,comp_zero]

lemma successor {n : ℕ} (s : StageMap a n) (hs : Good a s) :
    ∃ t : StageMap a (n+1), Good a t ∧ Extends a s t := by
  have := cellProjective (n+1) a
  let b := D A n ≫ s.t ≫ (inc A n).f (n : ℤ)
  have be (g : G) : leftC a g (n+1) ≫ b = b ≫ (move a (n+1) g).f (n : ℤ) := by
    unfold b
    rw [← Category.assoc,commuteD,Category.assoc,← Category.assoc (leftC a g n),
      s.equiv,Category.assoc,← comp_f,move_inc,comp_f,Category.assoc,Category.assoc]
  suffices ∃ t : StageMap a (n+1), Extends a s t by
    obtain ⟨t,ht⟩ := this
    refine ⟨t,?_,ht⟩
    unfold Good
    unfold Extends at ht
    rw [(ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel ((n+1 : ℕ) : ℤ)
      (n : ℤ) by simp),Category.assoc,ht,← Category.assoc,CellChains.square,zero_comp]
  apply stageLift a (n+1) (n : ℤ) b be
  intro z hz
  let e := R.mapIso (JointTopology.CellQuotients.flatten A (n+1))
  let c := (St A n).liftCycles (D A n ≫ s.t) _ rfl hs
  have hc : c ≫ (St A n).iCycles (n : ℤ) = D A n ≫ s.t := liftCycles_i _ _ _ _ _
  have cl : c ≫ (St A n).homologyπ (n : ℤ) = link A ℤ ℤ n := by
    rw [← cancel_mono (proj A ℤ ℤ n),link_proj,Category.assoc]
    change c ≫ _ ≫ homologyMap (pr A n) (n : ℤ) = _
    rw [homologyπ_naturality,← Category.assoc]
    have eq : c ≫ cyclesMap (pr A n) (n : ℤ) = D A n ≫ s.z := by
      rw [← cancel_mono ((L A n).iCycles (n : ℤ)),Category.assoc,cyclesMap_i,
        ← Category.assoc,hc,Category.assoc,s.projects,Category.assoc]
    rw [eq,Category.assoc,s.sectionπ]
    exact Category.comp_id _
  let y := c ≫ cyclesMap e.inv (n : ℤ)
  have hy : z ≫ (L A (n+1)).homologyπ ((n+1 : ℕ) : ℤ) ≫ delta A ℤ ℤ n =
      y ≫ (seqT A ℤ ℤ (n+1)).X₁.homologyπ (n : ℤ) := by
    unfold y
    erw [← Category.assoc,hz,Category.id_comp,Category.assoc,← homologyπ_naturality,
      ← Category.assoc,cl]
    change _ = (delta A ℤ ℤ n ≫ homologyMap e.hom (n : ℤ)) ≫ homologyMap e.inv (n : ℤ)
    erw [Category.assoc,← homologyMap_comp,e.hom_inv_id,homologyMap_id,Category.comp_id]
  obtain ⟨t,ht,hd⟩ := correct (ses A ℤ ℤ (n+1))
    (show (ComplexShape.down ℤ).Rel ((n+1 : ℕ) : ℤ) (n : ℤ) by simp) z y hy
  refine ⟨t,ht,hd.trans ?_⟩
  change (c ≫ cyclesMap e.inv (n : ℤ)) ≫ _ ≫ _ = _
  erw [Category.assoc,← Category.assoc (cyclesMap _ _),cyclesMap_i,Category.assoc,
    ← Category.assoc c,hc,Category.assoc,← comp_f]
  unfold b inc step
  rw [Functor.map_comp]
  rfl

lemma stages : ∃ s : ∀ n, StageMap a n, ∀ n, Extends a (s n) (s (n+1)) := by
  let V (n : ℕ) := {s : StageMap a n // Good a s}
  have init : Nonempty (V 0) := by
    obtain ⟨s,h⟩ := start a
    exact ⟨⟨s,h⟩⟩
  have next (n : ℕ) (s : V n) : ∃ t : V (n+1), Extends a s.val t.val := by
    obtain ⟨t,ht,e⟩ := successor a s.val s.property
    exact ⟨⟨t,ht⟩,e⟩
  let v : ∀ n, V n := Nat.rec init.some (fun n s => (next n s).choose)
  exact ⟨fun n => (v n).val,fun n => (next n (v n)).choose_spec⟩

abbrev unionMap (A : Subcomplex X) (n : ℕ) : St A n ⟶ ordinary ℤ ℤ (total A) :=
  R.map (toUnion A (n+1))

lemma inc_union (n : ℕ) : inc A n ≫ unionMap A (n+1) = unionMap A n := by
  unfold inc unionMap
  rw [← Functor.map_comp]
  rfl

lemma move_union (n : ℕ) (g : G) : move a n g ≫ unionMap A n =
    unionMap A n ≫ R.map (onTotal A A (a.act g) (a.stable g)) := by
  unfold move unionMap
  rw [← Functor.map_comp,← Functor.map_comp]
  rfl

lemma filteredMap (s : ∀ n, StageMap a n) (hs : ∀ n, Extends a (s n) (s (n+1))) :
    ∃ f : CCell A ⟶ Sing A, Filtered f ∧
      (∀ g n, leftC a g n ≫ f.f n = f.f n ≫ (leftS a g).f n) ∧
      ∀ n, f.f n = (s n).t ≫ (unionMap A n).f (n : ℤ) ≫
        (ordinaryDegreeIso ℤ ℤ (total A) n).hom := by
  let f (n : ℕ) : (CCell A).X n ⟶ (Sing A).X n :=
    (s n).t ≫ (unionMap A n).f (n : ℤ) ≫ (ordinaryDegreeIso ℤ ℤ (total A) n).hom
  have comm (n : ℕ) : f (n+1) ≫ (Sing A).d (n+1) n = (CCell A).d (n+1) n ≫ f n := by
    have e := hs n
    unfold Extends at e
    unfold f Sing
    rw [← P202.RelativeSingularChains.ordinary_boundary ℤ ℤ (total A) n,
      Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,
      ← Category.assoc ((unionMap A (n+1)).f _),HomologicalComplex.Hom.comm,
      Category.assoc,← Category.assoc,e]
    simp only [Category.assoc,CCell,CellChains.complex,ChainComplex.of_d,D]
    rw [← Category.assoc ((inc A n).f _),← comp_f,inc_union]
  refine ⟨ChainComplex.ofHom f comm,fun n => ⟨(s n).t,rfl,(s n).z,
    (s n).projects,(s n).sectionπ⟩,fun g n => ?_, fun n => rfl⟩
  change leftC a g n ≫ f n = f n ≫ (leftS a g).f n
  unfold f
  rw [← Category.assoc,(s n).equiv,Category.assoc,← Category.assoc ((move a n g).f _),
    ← comp_f,move_union,comp_f,Category.assoc,Category.assoc,Category.assoc]
  exact congrArg (fun k => (s n).t ≫ (unionMap A n).f (n : ℤ) ≫ k)
    (P202.MayerVietoris.ordinaryDegreeIso_naturality ℤ
      (onTotal A A (a.act g) (a.stable g)) n)

abbrev N (A : Subcomplex X) (n : ℕ) := (Sing A).sc' (n+1) n ((ComplexShape.down ℕ).next n)
abbrev U (A : Subcomplex X) := ordinary ℤ ℤ (total A)
abbrev deg (A : Subcomplex X) (n : ℕ) := ordinaryDegreeIso ℤ ℤ (total A) n

lemma degreeComm (n : ℕ) :
    (deg A (n+1)).hom ≫ (Sing A).d (n+1) n =
    (U A).d ((n+1 : ℕ) : ℤ) (n : ℤ) ≫ (deg A n).hom := by
  unfold Sing deg
  rw [← P202.RelativeSingularChains.ordinary_boundary,Iso.hom_inv_id_assoc]

lemma degreeWindow (n : ℕ) :
    ∃ φ : (U A).sc (n : ℤ) ⟶ N A n,
      IsIso (ShortComplex.homologyMap φ) ∧ φ.τ₂ = (deg A n).hom := by
  have hp : (ComplexShape.down ℤ).prev (n : ℤ) = ((n+1 : ℕ) : ℤ) :=
    (ComplexShape.down ℤ).prev_eq' (by simp)
  have h₁ : ∃ p : ((U A).sc (n : ℤ)).X₁ ⟶ (N A n).X₁, Epi p ∧
      p ≫ (N A n).f = ((U A).sc (n : ℤ)).f ≫ (deg A n).hom := by
    change ∃ p : (U A).X _ ⟶ (Sing A).X (n+1), Epi p ∧
      p ≫ (Sing A).d (n+1) n = (U A).d _ (n : ℤ) ≫ _
    rw [hp]
    exact ⟨_,inferInstance,degreeComm n⟩
  have h₃ : ∃ p : ((U A).sc (n : ℤ)).X₃ ⟶ (N A n).X₃, Mono p ∧
      (deg A n).hom ≫ (N A n).g = ((U A).sc (n : ℤ)).g ≫ p := by
    change ∃ p : (U A).X ((ComplexShape.down ℤ).next (n : ℤ)) ⟶
      (Sing A).X ((ComplexShape.down ℕ).next n), Mono p ∧
      _ ≫ (Sing A).d n _ = (U A).d (n : ℤ) _ ≫ p
    cases n with
    | zero =>
      rw [(ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel ((0 : ℕ) : ℤ) (-1)
        by simp)]
      have hz := (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (total A) (-1) (by decide)).1
      refine ⟨0,⟨fun f g _ => hz.eq_of_tgt _ _⟩,?_⟩
      rw [(Sing A).shape _ _ (by simp),comp_zero,comp_zero]
    | succ m =>
      rw [(ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel ((m+1 : ℕ) : ℤ)
        (m : ℤ) by simp),(ComplexShape.down ℕ).next_eq'
          (show (ComplexShape.down ℕ).Rel (m+1) m by simp)]
      exact ⟨(deg A m).hom,inferInstance,degreeComm m⟩
  obtain ⟨p,hp',ep⟩ := h₁
  obtain ⟨q,hq,eq⟩ := h₃
  let φ : (U A).sc (n : ℤ) ⟶ N A n := ⟨p,(deg A n).hom,q,ep,eq⟩
  have : Epi φ.τ₁ := hp'
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (deg A n).hom)
  have : Mono φ.τ₃ := hq
  exact ⟨φ,inferInstance,rfl⟩

lemma stageClass (s : ∀ n, StageMap a n) (hs : ∀ n, Extends a (s n) (s (n+1))) (n : ℕ) :
    ∃ c : (St A n).homology (n : ℤ) ⟶ (St A n).cycles (n : ℤ),
      c ≫ (St A n).iCycles (n : ℤ) = proj A ℤ ℤ n ≫ (s n).t ∧
      c ≫ (St A n).homologyπ (n : ℤ) = 𝟙 _ := by
  have hz : (proj A ℤ ℤ n ≫ (s n).t) ≫
      (St A n).d (n : ℤ) ((ComplexShape.down ℤ).next (n : ℤ)) = 0 := by
    cases n with
    | zero =>
      rw [(ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel ((0 : ℕ) : ℤ) (-1)
        by simp)]
      exact (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (stagePair A 1) (-1)
        (by decide)).1.eq_zero_of_tgt _
    | succ m =>
      have h := proj_zero A ℤ ℤ (m+1)
      change proj A ℤ ℤ (m+1) ≫ (CCell A).d (m+1) ((ComplexShape.down ℕ).next (m+1)) = 0 at h
      rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (m+1) m by simp)] at h
      simp only [CCell,CellChains.complex,ChainComplex.of_d] at h
      have e := hs m
      unfold Extends at e
      rw [(ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel ((m+1 : ℕ) : ℤ)
        (m : ℤ) by simp),Category.assoc,e,← Category.assoc,h,zero_comp]
  let c := (St A n).liftCycles _ _ rfl hz
  have hc : c ≫ (St A n).iCycles (n : ℤ) = proj A ℤ ℤ n ≫ (s n).t := liftCycles_i _ _ _ _ _
  refine ⟨c,hc,?_⟩
  rw [← cancel_mono (proj A ℤ ℤ n),Category.id_comp,Category.assoc]
  change c ≫ _ ≫ homologyMap (pr A n) (n : ℤ) = _
  rw [homologyπ_naturality,← Category.assoc]
  have eq : c ≫ cyclesMap (pr A n) (n : ℤ) = proj A ℤ ℤ n ≫ (s n).z := by
    rw [← cancel_mono ((L A n).iCycles (n : ℤ)),Category.assoc,cyclesMap_i,
      ← Category.assoc,hc,Category.assoc,(s n).projects,Category.assoc]
  rw [eq,Category.assoc,(s n).sectionπ]
  exact Category.comp_id _

lemma compareWindows {I J K : ShortComplex (ModuleCat.{w} ℤ)}
    (h : I.LeftHomologyData) (φ : I ⟶ K) (ψ : J ⟶ K)
    [IsIso (ShortComplex.homologyMap ψ)]
    (c : h.K ⟶ J.cycles) (e : h.H ⟶ J.homology) [IsIso e]
    (hc : c ≫ J.iCycles ≫ ψ.τ₂ = h.i ≫ φ.τ₂)
    (he : c ≫ J.homologyπ = h.π ≫ e) :
    IsIso (ShortComplex.homologyMap φ) := by
  have eq : h.cyclesIso.inv ≫ ShortComplex.cyclesMap φ = c ≫ ShortComplex.cyclesMap ψ := by
    rw [← cancel_mono K.iCycles,Category.assoc,Category.assoc,ShortComplex.cyclesMap_i,
      ShortComplex.cyclesMap_i,← Category.assoc,h.cyclesIso_inv_comp_iCycles,hc]
  have hh : ShortComplex.homologyMap φ =
      h.homologyIso.hom ≫ e ≫ ShortComplex.homologyMap ψ := by
    rw [← cancel_epi h.homologyIso.inv,Iso.inv_hom_id_assoc,← cancel_epi h.π,
      ← Category.assoc,h.π_comp_homologyIso_inv,Category.assoc,
      ShortComplex.homologyπ_naturality,← Category.assoc,eq,Category.assoc,
      ← ShortComplex.homologyπ_naturality,← Category.assoc,he,Category.assoc]
  rw [hh]
  infer_instance

lemma quasi (s : ∀ n, StageMap a n) (hs : ∀ n, Extends a (s n) (s (n+1)))
    (f : CCell A ⟶ Sing A)
    (hf : ∀ n, f.f n = (s n).t ≫ (unionMap A n).f (n : ℤ) ≫
        (ordinaryDegreeIso ℤ ℤ (total A) n).hom) : QuasiIso f := by
  constructor
  intro n
  rw [quasiIsoAt_iff' f (n+1) n ((ComplexShape.down ℕ).next n)
    ((ComplexShape.down ℕ).prev_eq' (by simp)) rfl,ShortComplex.quasiIso_iff]
  obtain ⟨ψ,hψ,eψ⟩ := degreeWindow (A := A) n
  obtain ⟨c,hc,hπ⟩ := stageClass a s hs n
  let e := (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (toUnion A (n+2))
  have : IsIso e := stabilization ℤ ℤ A (n+2) n le_rfl
  refine compareWindows (dataAt A ℤ ℤ n) _ ψ
    (c ≫ cyclesMap (unionMap A n) (n : ℤ)) e ?_ ?_
  · rw [eψ]
    change (c ≫ cyclesMap (unionMap A n) (n : ℤ)) ≫
      (U A).iCycles (n : ℤ) ≫ (deg A n).hom = proj A ℤ ℤ n ≫ f.f n
    rw [hf,Category.assoc,← Category.assoc (cyclesMap _ _),cyclesMap_i,
      Category.assoc,← Category.assoc c,hc,Category.assoc]
  · change (c ≫ cyclesMap (unionMap A n) (n : ℤ)) ≫ (U A).homologyπ (n : ℤ) =
      advance A ℤ ℤ n ≫ e
    rw [Category.assoc,← homologyπ_naturality,← Category.assoc,hπ,Category.id_comp]
    change (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (toUnion A (n+1)) = _
    unfold advance e
    rw [← Functor.map_comp]
    rfl

theorem filteredQuasiIso :
    ∃ f : CCell A ⟶ Sing A, Filtered f ∧ QuasiIso f ∧
      ∀ g n, leftC a g n ≫ f.f n = f.f n ≫ (leftS a g).f n := by
  obtain ⟨s,hs⟩ := stages a
  obtain ⟨f,hf,he,h⟩ := filteredMap a s hs
  exact ⟨f,hf,quasi a s hs f h,he⟩

section Equivariant
abbrev forgetRep (G : Type u) [Group G] := forget₂ (Rep.{w} ℤ G) (ModuleCat.{w} ℤ)

lemma projectiveRep {V : Rep.{w} ℤ G} {I : Type w}
    (b : Module.Basis I ℤ V) (ρ : G → I → I)
    (one : ∀ i, ρ 1 i = i) (mul : ∀ g h i, ρ (g*h) i = ρ g (ρ h i))
    (free : ∀ g i, ρ g i = i → g = 1)
    (hb : ∀ g i, V.ρ g (b i) = b (ρ g i)) : Projective V := by
  constructor
  intro E W f e he
  obtain ⟨y,hy,ey⟩ := chooseFree ρ one mul free (fun g x => E.ρ g x)
    (fun g h x => by rw [map_mul]; rfl) (fun i x => e.hom x = f.hom (b i))
    (fun i => (Rep.epi_iff_surjective _).mp he _) (by
      intro g i x hx
      rw [Rep.hom_comm_apply,hx,← hb,Rep.hom_comm_apply])
  let F := b.constr ℕ y
  have hF (i) : F (b i) = y i := b.constr_basis ℕ y i
  let t : V ⟶ E := Rep.ofHom {
    toLinearMap := F, isIntertwining' := by
      intro g
      apply b.ext
      intro i
      change F (V.ρ g (b i)) = E.ρ g (F (b i))
      rw [hb,hF,hF,ey] }
  refine ⟨t, (forgetRep G).map_injective ?_⟩
  apply ModuleCat.hom_ext
  apply b.ext
  intro i
  change e.hom (F (b i)) = f.hom (b i)
  rw [hF,hy]

variable {K M : ChainComplex (ModuleCat.{w} ℤ) ℕ}
structure ChainAction (G : Type u) [Group G] (K : ChainComplex (ModuleCat.{w} ℤ) ℕ) where
  act : G → (K ⟶ K)
  one : act 1 = 𝟙 K
  mul : ∀ g h, act (g*h) = act h ≫ act g

namespace ChainAction
variable (r : ChainAction G K) (s : ChainAction G M)
def rep (n : ℕ) : Representation ℤ G (K.X n) where
  toFun g := ((r.act g).f n).hom
  map_one' := by rw [r.one]; rfl
  map_mul' g h := by rw [r.mul]; rfl

def chains : ChainComplex (Rep.{w} ℤ G) ℕ where
  X n := Rep.of (r.rep n)
  d i j := Rep.ofHom { toLinearMap := (K.d i j).hom, isIntertwining' := fun g => congrArg ModuleCat.Hom.hom ((r.act g).comm i j) }
  shape i j h := (forgetRep G).map_injective (by rw [Functor.map_zero]; exact K.shape i j h)
  d_comp_d' i j k _ _ := (forgetRep G).map_injective (by
    rw [Functor.map_zero]; exact K.d_comp_d i j k)

def lift (f : K ⟶ M) (hf : ∀ g i, (r.act g).f i ≫ f.f i = f.f i ≫ (s.act g).f i) :
    r.chains ⟶ s.chains where
  f i := Rep.ofHom { toLinearMap := (f.f i).hom, isIntertwining' := fun g => congrArg ModuleCat.Hom.hom (hf g i) }
  comm' i j _ := (forgetRep G).map_injective (f.comm i j)

lemma liftQuasi (f : K ⟶ M) (hf : ∀ g i, (r.act g).f i ≫ f.f i = f.f i ≫ (s.act g).f i)
    (hq : QuasiIso f) : QuasiIso (r.lift s f hf) := by
  apply (quasiIso_map_iff_of_preservesHomology _ (forgetRep G)).mp
  exact hq

def forgetEquiv (e : HomotopyEquiv r.chains s.chains) : HomotopyEquiv K M where
  hom := ((forgetRep G).mapHomologicalComplex _).map e.hom
  inv := ((forgetRep G).mapHomologicalComplex _).map e.inv
  homotopyHomInvId := (forgetRep G).mapHomotopy e.homotopyHomInvId
  homotopyInvHomId := (forgetRep G).mapHomotopy e.homotopyInvHomId

lemma intertwine {i j : ℕ} (f : r.chains.X i ⟶ s.chains.X j) (g : G) :
    (r.act g).f i ≫ (forgetRep G).map f = (forgetRep G).map f ≫ (s.act g).f j :=
  ModuleCat.hom_ext (f.hom.2 g)
end ChainAction
end Equivariant

def cellularAction : ChainAction G (CCell A) where
  act g := chainMapOf A A ℤ ℤ (a.act g) (a.stable g)
  one := by
    apply HomologicalComplex.hom_ext
    intro i
    change (relativeHomologyFunctor ℤ ℤ (i : ℤ)).map (onLayer A A (a.act 1) _ i) = 𝟙 _
    rw [show onLayer A A (a.act 1) (a.stable 1) i = 𝟙 _ from
      PairMap.ext _ _ (by ext x; exact Subtype.ext (a.one x.val)),CategoryTheory.Functor.map_id]
  mul g h := by
    apply HomologicalComplex.hom_ext
    intro i
    change leftC a (g*h) i = leftC a h i ≫ leftC a g i
    unfold leftC layerPush
    rw [← Functor.map_comp]
    exact congrArg _ (PairMap.ext _ _ (by ext x; exact Subtype.ext (a.mul g h x.val)))

def singularAction : ChainAction G (Sing A) where
  act := leftS a
  one := by
    unfold leftS push
    rw [show onTotal A A (a.act 1) (a.stable 1) = 𝟙 _ from
      PairMap.ext _ _ (by ext x; exact a.one x)]; exact CategoryTheory.Functor.map_id _ _
  mul g h := by
    unfold leftS push
    rw [← Functor.map_comp]
    exact congrArg _ (PairMap.ext _ _ (by ext x; exact a.mul g h x))

lemma projectiveCell (n : ℕ) : Projective ((cellularAction a).chains.X n) := by
  obtain ⟨b,hb⟩ := cellBasis a n
  exact projectiveRep b (fun g i => a.perm n g i) (perm_one a n) (perm_mul a n) (a.free n) hb

open scoped Simplicial
open Opposite
def moveSimplex (n : ℕ) (g : G) (s : Outside (total A) n) : Outside (total A) n :=
  ⟨(TopCat.toSSet.map (onTotal A A (a.act g) (a.stable g)).map).app (op ⦋n⦌) s.val,by
    intro h
    apply s.property
    intro x
    have hx := a.stable g⁻¹ (h x)
    change (a.act g⁻¹).map ((a.act g).map (simplexEquiv (total A).space n s.val x)) ∈ A.carrier at hx
    rw [← a.mul,inv_mul_cancel,a.one] at hx
    exact hx⟩

lemma projectiveSing (n : ℕ) : Projective ((singularAction a).chains.X n) := by
  obtain ⟨b,hb⟩ := P202.RelativeSingularChains.quotient_basis ℤ (total A) n
  apply projectiveRep b (moveSimplex a n)
  · intro i
    apply Subtype.ext
    apply (simplexEquiv (total A).space n).injective
    ext x
    exact a.one _
  · intro g h i
    apply Subtype.ext
    apply (simplexEquiv (total A).space n).injective
    ext x
    exact a.mul g h _
  · intro g i hi
    obtain ⟨x,hx⟩ := not_forall.mp i.property
    exact pointFree a hx g (congrArg (fun t : Outside (total A) n =>
      simplexEquiv (total A).space n t.val x) hi)
  · intro g i
    change (leftS a g).f n (b i) = b _
    rw [hb,hb]
    let f := onTotal A A (a.act g) (a.stable g)
    let p := projection (chainFunctor ℤ ℤ) (total A)
    change (p.f n ≫ (relativeMap (chainFunctor ℤ ℤ) f).f n) (Finsupp.single i.val 1) = _
    rw [← comp_f,projection_map,comp_f]
    change p.f n (Finsupp.mapDomain ((TopCat.toSSet.map f.map).app (op ⦋n⦌))
      (Finsupp.single i.val (1 : ℤ))) = _
    rw [Finsupp.mapDomain_single]
    rfl

theorem existsComparison : Expected.existsComparison.{u,w} := by
  intro X _ _ A G _ a
  refine ⟨?_,fun n q h => layerZero A ℤ ℤ n q h⟩
  obtain ⟨f,hf,hq,he⟩ := filteredQuasiIso a
  let r := cellularAction a
  let s := singularAction a
  have : ∀ n, Projective (r.chains.X n) := projectiveCell a
  have : ∀ n, Projective (s.chains.X n) := projectiveSing a
  obtain ⟨e,ee⟩ := (ChainComplex.quasiIso_iff_of_projective _).mp
    (r.liftQuasi s f he hq)
  refine ⟨⟨r.forgetEquiv s e,?_,fun g n => r.intertwine s (e.hom.f n) g,?_,?_,?_⟩⟩
  · change Filtered (((forgetRep G).mapHomologicalComplex _).map e.hom)
    rw [ee]
    exact hf
  · exact fun g n => s.intertwine r (e.inv.f n) g
  · exact fun g i j => r.intertwine r (e.homotopyHomInvId.hom i j) g
  · exact fun g i j => s.intertwine s (e.homotopyInvHomId.hom i j) g

lemma unionMono (n : ℕ) : Mono (unionMap A n) := by
  have h : A.carrier ⊆ stage A (n+1) := fun _ hx => Or.inl hx
  exact (shortExact_of_degreewise_shortExact _
    (Singular.tripleHomology ℤ ℤ X _ _ h).1.1).mono_f

section Natural
variable {B : Subcomplex Y} (b : Action H B) (φ : G →* H)
abbrev into (B : Subcomplex Y) (n j : ℕ) : (St B n).X (j : ℤ) ⟶ (Sing B).X j :=
  (unionMap B n).f (j : ℤ) ≫ (deg B j).hom

instance intoMono (n j : ℕ) : Mono (into B n j) := by
  have := unionMono (A := B) n
  unfold into
  infer_instance

lemma into_d (n j : ℕ) : into B n (j+1) ≫ (Sing B).d (j+1) j =
    (St B n).d ((j+1 : ℕ) : ℤ) (j : ℤ) ≫ into B n j := by
  unfold into
  rw [Category.assoc,degreeComm,← Category.assoc,HomologicalComplex.Hom.comm,Category.assoc]

lemma move_into (n j : ℕ) (g : H) :
    (move b n g).f (j : ℤ) ≫ into B n j = into B n j ≫ (leftS b g).f j := by
  unfold into
  rw [← Category.assoc,← comp_f,move_union,comp_f,Category.assoc,Category.assoc]
  exact congrArg (fun k => (unionMap B n).f (j : ℤ) ≫ k)
    (P202.MayerVietoris.ordinaryDegreeIso_naturality ℤ
      (onTotal B B (b.act g) (b.stable g)) j)

def SmallClass (n : ℕ) (x : group A ℤ ℤ n ⟶ (Sing B).X n) : Prop :=
  ∃ t : group A ℤ ℤ n ⟶ (St B n).X (n : ℤ), t ≫ into B n n = x ∧
    t ≫ (pr B n).f (n : ℤ) ≫ (L B n).pOpcycles (n : ℤ) = 0

def EquivAt (i j : ℕ) (x : group A ℤ ℤ i ⟶ (Sing B).X j) : Prop :=
  ∀ g, leftC a g i ≫ x = x ≫ (leftS b (φ g)).f j

lemma fillSmall (n : ℕ) (x : group A ℤ ℤ n ⟶ (Sing B).X n)
    (hx : SmallClass n x) (he : EquivAt a b φ n n x)
    (hd : ∀ j, x ≫ (Sing B).d n j = 0) :
    ∃ y : group A ℤ ℤ n ⟶ (Sing B).X (n+1),
      y ≫ (Sing B).d (n+1) n = x ∧ EquivAt a b φ n (n+1) y ∧
      ∃ t, y = t ≫ into B n (n+1) := by
  have := cellProjective n a
  obtain ⟨t,rfl,ht⟩ := hx
  have te (g : G) : leftC a g n ≫ t = t ≫ (move b n (φ g)).f (n : ℤ) := by
    rw [← cancel_mono (into B n n),Category.assoc,he,Category.assoc,Category.assoc t ((move b n (φ g)).f _),move_into]
  have dz : t ≫ (St B n).d (n : ℤ) ((ComplexShape.down ℤ).next (n : ℤ)) = 0 := by
    cases n with
    | zero =>
      rw [(ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel ((0 : ℕ) : ℤ) (-1)
        by simp)]
      exact (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (stagePair B 1) (-1)
        (by decide)).1.eq_zero_of_tgt _
    | succ m =>
      rw [(ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel ((m+1 : ℕ) : ℤ)
        (m : ℤ) by simp),← cancel_mono (into B (m+1) m),Category.assoc,
        ← into_d,← Category.assoc,hd,zero_comp]
  let c := (St B n).liftCycles t _ rfl dz
  have hc : c ≫ (St B n).iCycles (n : ℤ) = t := liftCycles_i _ _ _ _ _
  have hz : c ≫ (St B n).homologyπ (n : ℤ) = 0 := by
    rw [← cancel_mono (proj B ℤ ℤ n),zero_comp,Category.assoc]
    change c ≫ _ ≫ homologyMap (pr B n) (n : ℤ) = _
    rw [← cancel_mono ((L B n).homologyι (n : ℤ)),zero_comp,Category.assoc,
      Category.assoc,homologyι_naturality,← Category.assoc ((St B n).homologyπ _),
      homology_π_ι,Category.assoc,p_opcyclesMap,← Category.assoc,hc,ht]
  obtain ⟨y,hy⟩ := fill (St B n)
    (show (ComplexShape.down ℤ).Rel ((n+1 : ℕ) : ℤ) (n : ℤ) by simp) c hz
  rw [hc] at hy
  obtain ⟨F,hF,h⟩ := rectify a n (fun g => (move b n (φ g)).f ((n+1 : ℕ) : ℤ))
    (fun g h => by rw [map_mul,move_mul,comp_f]) y
  have hf := h ((St B n).d ((n+1 : ℕ) : ℤ) (n : ℤ))
    (fun g => (move b n (φ g)).f (n : ℤ)) (fun g => (move b n (φ g)).comm _ _)
    (fun g => by rw [hy,← Category.assoc y,hy,te])
  refine ⟨F ≫ into B n (n+1),?_,fun g => ?_,F,rfl⟩
  · rw [Category.assoc,into_d,← Category.assoc,hf,hy]
  · rw [← Category.assoc,hF,Category.assoc,move_into,← Category.assoc F]

lemma smallSub (n : ℕ) {x y : group A ℤ ℤ n ⟶ (Sing B).X n}
    (hx : SmallClass n x) (hy : SmallClass n y) : SmallClass n (x-y) := by
  obtain ⟨t,rfl,ht⟩ := hx
  obtain ⟨s,rfl,hs⟩ := hy
  exact ⟨t-s,sub_comp _ _ _,by rw [sub_comp,ht,hs,sub_self]⟩

lemma previousSmall (n : ℕ) (t : group A ℤ ℤ n ⟶ (St B n).X ((n+1 : ℕ) : ℤ)) :
    SmallClass (n+1) (D A n ≫ t ≫ into B n (n+1)) := by
  have hz : inc B n ≫ pr B (n+1) = 0 := by
    unfold inc step pr
    rw [Functor.map_comp,Category.assoc]
    exact (show R.map _ ≫ (seqT B ℤ ℤ (n+1)).f ≫ (seqT B ℤ ℤ (n+1)).g = 0 by
      rw [ShortComplex.zero,comp_zero])
  refine ⟨D A n ≫ t ≫ (inc B n).f _,?_,?_⟩
  · unfold into
    rw [Category.assoc,Category.assoc,← Category.assoc ((inc B n).f _),
      ← comp_f,inc_union]
  · rw [Category.assoc,Category.assoc,← Category.assoc ((inc B n).f _),← comp_f,hz,
      zero_f,zero_comp,comp_zero,comp_zero]

structure Filling (a : Action G A) (b : Action H B) (φ : G →* H)
    (x : CCell A ⟶ Sing B) (n : ℕ) where
  y : group A ℤ ℤ n ⟶ (Sing B).X (n+1)
  equiv : EquivAt a b φ n (n+1) y
  stage : ∃ t, y = t ≫ into B n (n+1)
  compat : D A n ≫ y ≫ (Sing B).d (n+1) n = D A n ≫ x.f n

lemma buildFillings (x : CCell A ⟶ Sing B)
    (h : ∀ n, SmallClass n (x.f n)) (he : ∀ n, EquivAt a b φ n n (x.f n)) :
    ∃ y : ∀ n, Filling a b φ x n,
      (y 0).y ≫ (Sing B).d 1 0 = x.f 0 ∧
      ∀ n, (y (n+1)).y ≫ (Sing B).d (n+2) (n+1) = (show group A ℤ ℤ (n+1) ⟶ (Sing B).X (n+1) from x.f (n+1)) - D A n ≫ (y n).y := by
  obtain ⟨z,hz,ez,tz⟩ := fillSmall a b φ 0 _ (h 0) (he 0) (by
    intro j
    rw [(Sing B).shape 0 j (by simp),comp_zero])
  let first : Filling a b φ x 0 := ⟨z,ez,tz,by rw [hz]⟩
  have next (n : ℕ) (p : Filling a b φ x n) : ∃ q : Filling a b φ x (n+1),
      q.y ≫ (Sing B).d (n+2) (n+1) = (show group A ℤ ℤ (n+1) ⟶ (Sing B).X (n+1) from x.f (n+1)) - D A n ≫ p.y := by
    let r := (show group A ℤ ℤ (n+1) ⟶ (Sing B).X (n+1) from x.f (n+1)) - D A n ≫ p.y
    have hr : SmallClass (n+1) r := by
      obtain ⟨t,ht⟩ := p.stage
      unfold r
      rw [ht]
      exact smallSub _ (h _) (previousSmall n t)
    have er : EquivAt a b φ (n+1) (n+1) r := by
      intro g
      unfold r
      rw [comp_sub,sub_comp,he _ g,← Category.assoc,commuteD,Category.assoc,
        p.equiv g,Category.assoc]
    have dr (j : ℕ) : r ≫ (Sing B).d (n+1) j = 0 := by
      by_cases hj : j = n
      · subst j
        unfold r
        rw [sub_comp,x.comm,Category.assoc,p.compat]
        simp only [CCell,CellChains.complex,ChainComplex.of_d,D,sub_self]
      · rw [(Sing B).shape _ _ (by simp [hj]),comp_zero]
    obtain ⟨y,dy,ey,ty⟩ := fillSmall a b φ (n+1) r hr er dr
    refine ⟨⟨y,ey,ty,?_⟩,dy⟩
    rw [dy]
    unfold r
    rw [comp_sub,← Category.assoc,CellChains.square,zero_comp,sub_zero]
  let v : ∀ n, Filling a b φ x n := Nat.rec first (fun n p => (next n p).choose)
  exact ⟨v,hz,fun n => (next n (v n)).choose_spec⟩

lemma homotopic (f g : CCell A ⟶ Sing B)
    (h : ∀ n, SmallClass n ((f-g).f n))
    (he : ∀ n, EquivAt a b φ n n ((f-g).f n)) :
    ∃ K : Homotopy f g, ∀ u i j, leftC a u i ≫ K.hom i j =
      K.hom i j ≫ (leftS b (φ u)).f j := by
  obtain ⟨y,h0,hs⟩ := buildFillings a b φ (f-g) h he
  let k (i j : ℕ) : (CCell A).X i ⟶ (Sing B).X j :=
    if h : i+1 = j then h ▸ (show (CCell A).X i ⟶ (Sing B).X (i+1) from (y i).y) else 0
  have hk (i : ℕ) : k i (i+1) = (y i).y := by simp [k]
  refine ⟨⟨k,?_,?_⟩,?_⟩
  · intro i j hij
    exact dite_eq_right (show i+1 ≠ j from fun e => hij (by simp [← e]))
  · intro i
    rw [← sub_eq_iff_eq_add,prevD_eq k (show (ComplexShape.down ℕ).Rel (i+1) i by simp),hk]
    cases i with
    | zero =>
      rw [dNext_eq_zero _ _ (by simp),zero_add,h0,HomologicalComplex.sub_f_apply]
    | succ i =>
      rw [dNext_eq k (show (ComplexShape.down ℕ).Rel (i+1) i by simp),hk,hs]
      simp only [CCell,CellChains.complex,ChainComplex.of_d,D,HomologicalComplex.sub_f_apply,add_sub_cancel]
  · intro u i j
    change leftC a u i ≫ k i j = k i j ≫ _
    by_cases hj : i+1 = j
    · subst j
      rw [hk]
      exact (y i).equiv u
    · simp [k,hj]

lemma filteredOp {f : CCell A ⟶ Sing A} (hf : Filtered f) (n : ℕ) :
    ∃ t : group A ℤ ℤ n ⟶ (St A n).X (n : ℤ), f.f n = t ≫ into A n n ∧
    t ≫ (pr A n).f (n : ℤ) ≫ (L A n).pOpcycles (n : ℤ) = (L A n).homologyι (n : ℤ) := by
  obtain ⟨t,ht,z,hz,hπ⟩ := hf n
  refine ⟨t,ht,?_⟩
  change t ≫ (pr A n).f (n : ℤ) = z ≫ (L A n).iCycles (n : ℤ) at hz
  change z ≫ (L A n).homologyπ (n : ℤ) = 𝟙 _ at hπ
  rw [← Category.assoc,hz,Category.assoc,← homology_π_ι,← Category.assoc,hπ,Category.id_comp]

variable (p : Comparison a) (q : Comparison b) (f : CellularMap X Y)
    (h : MapsTo f.map A.carrier B.carrier)

abbrev stagePush (n : ℕ) : St A n ⟶ St B n :=
  R.map (onStage A B f h (n+1))
abbrev layerMap (n : ℕ) : L A n ⟶ L B n := R.map (onLayer A B f h n)

lemma stage_into (n : ℕ) :
    (stagePush f h n).f (n : ℤ) ≫ into B n n = into A n n ≫ (push A B f h).f n := by
  have eq : stagePush f h n ≫ unionMap B n = unionMap A n ≫ R.map (onTotal A B f h) := by
    unfold stagePush unionMap
    rw [← Functor.map_comp,← Functor.map_comp]
    rfl
  unfold into
  rw [← Category.assoc,← comp_f,eq,comp_f,Category.assoc,Category.assoc]
  exact congrArg (fun k => (unionMap A n).f (n : ℤ) ≫ k)
    (P202.MayerVietoris.ordinaryDegreeIso_naturality ℤ (onTotal A B f h) n)

abbrev difference : CCell A ⟶ Sing B :=
  (show CCell A ⟶ Sing B from p.e.hom ≫ push A B f h) -
    (show CCell A ⟶ Sing B from chainMapOf A B ℤ ℤ f h ≫ q.e.hom)

lemma differenceSmall (n : ℕ) : SmallClass n ((difference a b p q f h).f n) := by
  obtain ⟨t,ht,ct⟩ := filteredOp p.filtered n
  obtain ⟨s,hs,cs⟩ := filteredOp q.filtered n
  let F : group A ℤ ℤ n ⟶ group B ℤ ℤ n := layerPush A B f h n
  have eq : stagePush f h n ≫ pr B n = pr A n ≫ layerMap f h n := by
    unfold stagePush pr layerMap
    rw [← Functor.map_comp,← Functor.map_comp]
    rfl
  refine ⟨t ≫ (stagePush f h n).f (n : ℤ) - F ≫ s,?_,?_⟩
  · unfold difference
    rw [sub_comp,Category.assoc,stage_into,← Category.assoc t,← ht,
      Category.assoc,← hs,HomologicalComplex.sub_f_apply,comp_f,comp_f]
    rfl
  · rw [sub_comp,Category.assoc,← Category.assoc ((stagePush f h n).f _),← comp_f,
      eq,comp_f,Category.assoc ((pr A n).f _),← p_opcyclesMap,← Category.assoc ((pr A n).f _),
      ← Category.assoc t,ct,Category.assoc F,cs]
    change _ - homologyMap (layerMap f h n) (n : ℤ) ≫ _ = _
    rw [homologyι_naturality,sub_self]

lemma differenceEquiv (hf : ∀ g x, f.map ((a.act g).map x) = (b.act (φ g)).map (f.map x))
    (n : ℕ) : EquivAt a b φ n n ((difference a b p q f h).f n) := by
  intro g
  have hc : leftC a g n ≫ layerPush A B f h n =
      layerPush A B f h n ≫ leftC b (φ g) n := by
    unfold leftC layerPush
    rw [← Functor.map_comp,← Functor.map_comp]
    exact congrArg _ (PairMap.ext _ _ (by ext x; exact Subtype.ext (hf g x.val)))
  have hs : leftS a g ≫ push A B f h = push A B f h ≫ leftS b (φ g) := by
    unfold leftS push
    rw [← Functor.map_comp,← Functor.map_comp]
    exact congrArg _ (PairMap.ext _ _ (by ext x; exact hf g x))
  unfold difference
  rw [HomologicalComplex.sub_f_apply,comp_f,comp_f,comp_sub,sub_comp]
  congr 1
  · rw [← Category.assoc,p.forward,Category.assoc,← comp_f,hs,comp_f,Category.assoc]
  · change leftC a g n ≫ layerPush A B f h n ≫ q.e.hom.f n =
      (layerPush A B f h n ≫ q.e.hom.f n) ≫ _
    rw [← Category.assoc,hc,Category.assoc,q.forward,Category.assoc]

theorem naturality : Expected.naturality.{u,v,w} := by
  intro X Y _ _ _ _ A B G H _ _ a b p q φ f h hf
  exact ⟨chainMapOf A B ℤ ℤ f h,fun _ => rfl,homotopic a b φ _ _
    (differenceSmall a b p q f h) (differenceEquiv a b φ p q f h hf)⟩
end Natural
end JointTopology.CellComparison
