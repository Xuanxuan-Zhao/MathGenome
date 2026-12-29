import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.BlockGenerators
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_BLOCK_O
import Mathlib.Algebra.Category.Grp.Zero
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_POLYDISK_B
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ExhaustionSequence
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.BlockDimension
import Mathlib.Analysis.SpecificLimits.Basic

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CompactLimits
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set Filter Topology
namespace FourVolumes.AN05.PolydiskB
open CompactLimits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Extend the last entry by density, and propagate corrections down the tower. -/
lemma approximate {G : ℕ → Type} [∀ j, AddCommGroup (G j)]
    (p : ∀ j, G j → ℝ) (zero : ∀ j, p j 0 = 0)
    (neg : ∀ j v, p j (-v) = p j v)
    (tri : ∀ j v w, p j (v+w) ≤ p j v + p j w)
    (r : ∀ j, G (j+1) →+ G j) (con : ∀ j v, p j (r j v) ≤ p (j+1) v)
    (dense : ∀ j v ε, 0 < ε → ∃ w, p j (v - r j w) < ε)
    (a : ∀ j, G j) :
    ∃ b : ∀ i, ℕ → G i, (∀ i n, i < n → b i n = a i + r i (b (i+1) n)) ∧
      ∀ i ε, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, p i (b i m - b i n) < ε := by
  let t (n : ℕ) := (1/2 : ℝ)^n
  choose f hf using fun j (v : G j) => dense j (v - a j) (t j) (by unfold t; positivity)
  let c : ∀ j, G j := Nat.rec 0 f
  let T (v : ∀ j, G j) (i : ℕ) := a i + r i (v (i+1))
  let b (i n : ℕ) : G i := (T^[n-i] c) i
  have eq (i n : ℕ) (h : i < n) : b i n = a i + r i (b (i+1) n) := by
    unfold b
    rw [show n-i = (n-(i+1))+1 by omega, Function.iterate_succ_apply']
  have step (n i : ℕ) (h : i ≤ n) : p i (b i n - b i (n+1)) ≤ t n := by
    induction h using Nat.decreasingInduction with
    | self =>
      rw [eq n (n+1) (by omega), ← sub_sub]
      simp only [b,Nat.sub_self,Function.iterate_zero_apply]
      exact (hf n (c n)).le
    | of_succ i hi ih =>
      rw [eq i n hi,eq i (n+1) (by omega),add_sub_add_left_eq_sub,← map_sub]
      exact (con i _).trans ih
  refine ⟨b,eq,fun i ε he => ?_⟩
  have lim : Tendsto t atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (half_pos he)))
  have bound (m n : ℕ) (hm : max N i ≤ m) (h : m ≤ n) :
      p i (b i m - b i n) < ε := by
    have aux : p i (b i m - b i n) ≤ 2 * (t m - t n) := by
      induction n,h using Nat.le_induction with
      | base => simp [zero]
      | succ n hn ih =>
        rw [← sub_add_sub_cancel (b i m) (b i n) (b i (n+1))]
        apply (tri i _ _).trans
        have ht : t (n+1) = t n * (1/2) := pow_succ _ _
        linarith [step n i (by omega)]
    have ht : 0 ≤ t n := by unfold t; positivity
    linarith [hN m (by omega)]
  refine ⟨max N i, fun m hm n hn => ?_⟩
  rcases le_total m n with h|h
  · exact bound m n hm h
  · rw [← neg_sub (b i n),neg]
    exact bound n m hn h


namespace Transport
open Godement CompactSections TopCat.Presheaf
variable {X Y : TopCat.{0}} {e : X ⟶ Y} (he : IsOpenEmbedding e)

abbrev res : AbSheaf Y ⥤ AbSheaf X :=
  haveI := he.functor_isContinuous
  he.isOpenMap.functor.sheafPushforwardContinuous AddCommGrpCat _ _

lemma shrink {U : Opens X} {V : Opens Y} (h : V ≤ he.functor.obj U) :
    ∃ D : Opens X, D ≤ U ∧ he.functor.obj D = V := by
  refine ⟨(Opens.map e).obj V,?_,Opens.ext (image_preimage_eq_of_subset ?_)⟩
  · intro x hx
    obtain ⟨y,hy,eq⟩ := h hx
    exact he.injective eq ▸ hy
  · intro y hy
    obtain ⟨x,_,rfl⟩ := h hy
    exact mem_range_self _

lemma back {U : Opens X} {x : X} (hx : e x ∈ he.functor.obj U) : x ∈ U := by
  obtain ⟨y,hy,eq⟩ := hx
  exact he.injective eq ▸ hy

def stalk (B : AbSheaf Y) (x : X) :
    ((res he).obj B).presheaf.stalk x ⟶ B.presheaf.stalk (e x) :=
  colimit.desc ((OpenNhds.inclusion x).op ⋙ ((res he).obj B).obj)
    { pt := B.presheaf.stalk (e x)
      ι := { app := fun U => B.presheaf.germ (he.functor.obj U.unop.val) (e x)
                ⟨x,U.unop.property,rfl⟩
             naturality := by
               intro U V i
               erw [Functor.const_obj_map,Category.comp_id]
               exact B.presheaf.germ_res (he.functor.map ((OpenNhds.inclusion x).map i.unop))
                 (e x) ⟨x,V.unop.property,rfl⟩ } }

lemma stalk_germ (B : AbSheaf Y) (x : X) (U : Opens X) (hx : x ∈ U) :
    ((res he).obj B).presheaf.germ U x hx ≫ stalk he B x =
      B.presheaf.germ (he.functor.obj U) (e x) ⟨x,hx,rfl⟩ :=
  colimit.ι_desc _ (op (⟨U,hx⟩ : OpenNhds x))

lemma stalk_iso (B : AbSheaf Y) (x : X) : IsIso (stalk he B x) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro s t eq
    obtain ⟨U,hU,a,rfl⟩ := exists_germ_eq ((res he).obj B).obj s
    obtain ⟨V,hV,b,rfl⟩ := exists_germ_eq ((res he).obj B).obj t
    rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,stalk_germ,stalk_germ] at eq
    obtain ⟨W,hw,i,j,w⟩ := B.presheaf.germ_eq (e x) _ _ a b eq
    obtain ⟨D,d,rfl⟩ := shrink he i.le
    exact ((res he).obj B).presheaf.germ_ext D (back he hw) (homOfLE d)
      (homOfLE (fun y hy => back he (j.le (show e y ∈ he.functor.obj D from ⟨y,hy,rfl⟩)))) w
  · intro s
    obtain ⟨U,hU,a,rfl⟩ := exists_germ_eq B.obj s
    let D := (Opens.map e).obj U
    let i : he.functor.obj D ⟶ U := homOfLE (image_preimage_subset e _)
    refine ⟨((res he).obj B).presheaf.germ D x hU (B.obj.map i.op a),?_⟩
    rw [← ConcreteCategory.comp_apply,stalk_germ]
    exact B.presheaf.germ_res_apply i _ _ _

lemma natural {B D : AbSheaf Y} (f : B ⟶ D) (x : X) :
    (atPoint x).map ((res he).map f) ≫ stalk he D x =
      stalk he B x ≫ (atPoint (e x)).map f := by
  apply stalk_hom_ext ((res he).obj B).obj
  intro U hx
  change _ ≫ (stalkFunctor _ x).map ((res he).map f).hom ≫ _ =
    _ ≫ _ ≫ (stalkFunctor _ (e x)).map f.hom
  rw [← Category.assoc,stalkFunctor_map_germ,Category.assoc,stalk_germ,
    ← Category.assoc,stalk_germ,stalkFunctor_map_germ]
  rfl

instance : (res he).PreservesZeroMorphisms := ⟨by intros; rfl⟩

lemma short (T : ShortComplex (AbSheaf Y)) (ht : stalkShort T) :
    stalkShort (T.map (res he)) := by
  intro x
  have := stalk_iso he T.X₁ x
  have := stalk_iso he T.X₂ x
  have := stalk_iso he T.X₃ x
  exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk (asIso (stalk he T.X₁ x))
    (asIso (stalk he T.X₂ x)) (asIso (stalk he T.X₃ x))
    (natural he T.f x).symm (natural he T.g x).symm).symm (ht (e x))


variable {K : Set X}
def Lifts {A B : AbSheaf X} (K : Set X) (f : A ⟶ B) : Prop :=
  ∀ U : Opens X, K ⊆ U → ∀ s : B.obj.obj (op U),
    ∃ (V : Opens X) (_ : K ⊆ V) (i : V ≤ U) (t : A.obj.obj (op V)),
      f.hom.app (op V) t = B.obj.map (homOfLE i).op s

lemma lifts_iff {A B : AbSheaf Y} (f : A ⟶ B) :
    Lifts K ((res he).map f) ↔ Lifts (e '' K) f := by
  constructor
  · intro h U hu s
    let D := (Opens.map e).obj U
    let i : he.functor.obj D ⟶ U := homOfLE (image_preimage_subset e _)
    obtain ⟨V,hV,j,t,w⟩ := h D (fun x hx => hu ⟨x,hx,rfl⟩) (B.obj.map i.op s)
    let k := he.functor.map (homOfLE j)
    refine ⟨he.functor.obj V,image_mono hV,(k ≫ i).le,t,?_⟩
    exact w.trans ((AddCommGrpCat.comp_apply (B.obj.map i.op) (B.obj.map k.op) _).symm.trans
      (congrArg (fun g : B.obj.obj (op U) ⟶ B.obj.obj (op (he.functor.obj V)) => g s)
        (B.obj.map_comp i.op k.op).symm))
  · intro h U hu s
    obtain ⟨V,hV,j,t,w⟩ := h (he.functor.obj U) (image_mono hu) s
    obtain ⟨D,d,rfl⟩ := shrink he j
    exact ⟨D,fun x hx => back he (hV ⟨x,hx,rfl⟩),d,t,w⟩

lemma soft [MetrizableSpace X] [LocallyCompactSpace X] (hk : IsCompact K)
    (A : AbSheaf X) (ha : flabby A) : Acyclic (inverseImage K A) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  exact fun n => softAcyclic _ (softRestriction A ha _ hk) _ (Nat.succ_pos n)

lemma one [MetrizableSpace X] [LocallyCompactSpace X] (hk : IsCompact K)
    (T : ShortComplex (AbSheaf X)) (ht : stalkShort T) (hb : flabby T.X₂) :
    IsZero ((H (TopCat.of K) 1).obj (inverseImage K T.X₁)) ↔ Lifts K T.g := by
  constructor
  · intro h
    exact BlockGenerators.liftOnCompact hk T (fun x _ => ht x)
      (AddCommGrpCat.subsingleton_of_isZero h)
  intro h
  obtain ⟨d,hd,ex,_⟩ := Exhaustion.boundary _ (Exhaustion.pull_short T ht K)
    (soft hk _ hb)
  rw [IsZero.iff_id_eq_zero]
  apply AddCommGrpCat.ext
  intro z
  obtain ⟨s,rfl⟩ := hd z
  apply (ex s).mpr
  obtain ⟨U,hu,u,hs⟩ := (comparison T.X₃ K hk).1 s
  obtain ⟨V,hv,i,v,hv'⟩ := h U hu u
  obtain ⟨t,ht',_⟩ := (comparison T.X₂ K hk).2.1 V hv v
  refine ⟨t,?_⟩
  apply Exhaustion.extS (A := T.X₃) (K := K)
  intro x hx
  exact (Exhaustion.val_rep (BlockHolomorphic.mapped T.g ht') x hx).trans (by
    rw [hv',germ_res_apply,Exhaustion.val_rep hs])

lemma vanishes [MetrizableSpace X] [LocallyCompactSpace X] [MetrizableSpace Y]
    [LocallyCompactSpace Y] (hk : IsCompact K) (n : ℕ) (B : AbSheaf Y) :
    IsZero ((H (TopCat.of K) (n+1)).obj (inverseImage K ((res he).obj B))) ↔
    IsZero ((H (TopCat.of (e '' K)) (n+1)).obj (inverseImage (e '' K) B)) := by
  induction n generalizing B with
  | zero =>
    have b : flabby (Exhaustion.row B).X₂ := flabby_C B
    have b' : flabby ((Exhaustion.row B).map (res he)).X₂ :=
      fun _ _ i => b (he.functor.map (homOfLE i)).le
    exact (one hk _ (short he _ (Exhaustion.rowShort B)) b').trans
      ((lifts_iff he (Exhaustion.row B).g).trans
        (one (hk.image he.continuous) _ (Exhaustion.rowShort B) b).symm)
  | succ n ih =>
    let T := Exhaustion.row B
    have b : flabby T.X₂ := flabby_C B
    have b' : flabby (T.map (res he)).X₂ := fun _ _ i => b (he.functor.map (homOfLE i)).le
    have z := soft (hk.image he.continuous) _ b
    have z' := soft hk _ b'
    have a := (longExact _ (Exhaustion.pull_short T (Exhaustion.rowShort B) (e '' K))).choose
    have a' := (longExact _ (Exhaustion.pull_short _ (short he T (Exhaustion.rowShort B)) K)).choose
    let u := a.δIso (n+1) (n+2) rfl (z n) (z (n+1))
    let v := a'.δIso (n+1) (n+2) rfl (z' n) (z' (n+1))
    exact ⟨fun h => ((ih T.X₃).mp (h.of_iso v)).of_iso u.symm,
      fun h => ((ih T.X₃).mpr (h.of_iso u)).of_iso v.symm⟩

end Transport

namespace Free
open BlockGenerators Operations Godement CompactSections
variable {X : TopCat.{0}} (R : Rings X) {p : ℕ}

def proj (i : Fin p) : tuples R p ⟶ underlying (reg R) :=
  ⟨{app := fun U => AddCommGrpCat.ofHom (Pi.evalAddMonoidHom _ i)
    naturality := by intros; rfl}⟩

def inj (i : Fin p) : underlying (reg R) ⟶ tuples R p :=
  ⟨{app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun a : Scalars R U.unop => (Pi.single i a : Fin p → Scalars R U.unop)) (by intro a b; simp [Pi.single_add]))
    naturality := by
      intro U V g
      apply ConcreteCategory.hom_ext
      intro a
      funext j
      change (Pi.single i (R.obj.map g a) : Fin p → R.obj.obj V) j = R.obj.map g ((Pi.single i a : Fin p → R.obj.obj U) j)
      by_cases h : j = i
      · subst j; simp
      · simp [Pi.single_eq_of_ne h]}⟩

lemma total (p : ℕ) : ∑ i : Fin p, proj R i ≫ inj R i = 𝟙 (tuples R p) := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro a
  let ev : (tuples R p ⟶ tuples R p) →+ (tuples R p).obj.obj U :=
    AddMonoidHom.mk' (fun f => f.hom.app U a) (by intros; rfl)
  change ev _ = a
  rw [map_sum]
  change (∑ i, Pi.single i (a i) : Fin p → Scalars R U.unop) = a
  exact Finset.univ_sum_single a

abbrev pull (K : Set X) : AbSheaf X ⥤ AbSheaf (TopCat.of K) :=
  TopCat.Sheaf.forget _ X ⋙ TopCat.Presheaf.pullback AddCommGrpCat (inclusion K) ⋙
    presheafToSheaf _ _

open private stalk_apply from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CompactSections
open TopCat.Presheaf
instance pullAdd (K : Set X) : (pull K).Additive := by
  constructor
  intro A B f g
  change pullMap K (f+g) = pullMap K f + pullMap K g
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro a
  apply section_ext (inverseImage K B) U.unop
  intro x hx
  change (inverseImage K B).presheaf.germ U.unop x hx ((pullMap K (f+g)).hom.app _ a) =
    (inverseImage K B).presheaf.germ U.unop x hx
      ((pullMap K f).hom.app _ a + (pullMap K g).hom.app _ a)
  rw [map_add,← stalkFunctor_map_germ_apply,← stalkFunctor_map_germ_apply,
    ← stalkFunctor_map_germ_apply]
  obtain ⟨z,hz⟩ := (ConcreteCategory.bijective_of_isIso (inverseImageStalk K A x).hom).2
    ((inverseImage K A).presheaf.germ U.unop x hx a)
  rw [← hz,← stalk_apply,← stalk_apply,← stalk_apply]
  change (inverseImageStalk K B x).hom ((atPoint x.val).map (f+g) z) = _
  rw [Functor.map_add,← map_add]
  rfl

lemma tuples_acyclic (K : Set X) (h : Acyclic (inverseImage K (underlying (reg R))))
    (p : ℕ) : Acyclic (inverseImage K (tuples R p)) := by
  intro n
  let D := pull K ⋙ H (TopCat.of K) (n+1)
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 (D.obj (tuples R p)) = 0
  rw [← D.map_id,← total R p,D.map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Functor.map_comp,show D.map (proj R i) = 0 from (h n).eq_of_tgt _ _,zero_comp]
end Free

namespace Charts
open BlockHolomorphic ManifoldForms Operations Godement BlockGenerators
variable {X : TopCat.{0}} {m : ℕ} {P : TopCat.LocalPredicate (fun _ : X => ℂ)}
    {e : X ⟶ ambient m} (he : IsOpenEmbedding e) (O : FunctionRingSheaf P)
    (ho : BlockGenerators.AnalyticChart e P) (C : Dolbeault (standard m) 0)

def eval (U : Opens (ambient m)) (s : C.omega.sheaf.obj.obj (op U)) (x : U) : ℂ :=
  C.omega.ev U s x m ⟨coord m,⟨rfl,HEq.rfl⟩,trivial⟩ 0

lemma inj (U : Opens (ambient m)) {s t : C.omega.sheaf.obj.obj (op U)}
    (h : ∀ x, eval C U s x = eval C U t x) : s = t := by
  apply C.omega.inj U
  funext x n d
  obtain ⟨d,⟨hn,hd⟩,hx⟩ := d
  subst n
  obtain rfl := eq_of_heq hd
  ext v
  rw [show v = 0 by funext i; exact Fin.elim0 i]
  exact h x

def pt (U : Opens X) (x : U) : he.functor.obj U := ⟨e x.val,x.val,x.property,rfl⟩

lemma onto (U : Opens X) : Function.Surjective (pt he U) := by
  rintro ⟨y,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

include ho in
lemma matching (U : Opens X) (s : Scalars O.ring U) :
    ∃ t, ∀ x : U, eval C (he.functor.obj U) t (pt he U x) = O.eval U s x := by
  obtain ⟨g,hg,h⟩ := (ho U _).mp ((O.image U _).mp ⟨s,rfl⟩)
  obtain ⟨t,ht,_⟩ := (scalarSections (A := standard m) ⟨rfl,HEq.rfl⟩ C.omega
    (he.functor.obj U) g).mp hg
  exact ⟨t,fun x => (ht (pt he U x)).trans (h x)⟩

include ho in
lemma scalarIso : Nonempty (underlying (reg O.ring) ≅ (Transport.res he).obj C.omega.sheaf) := by
  classical
  choose f hf using matching he O ho C
  have extn (U : Opens X) (s t : C.omega.sheaf.obj.obj (op (he.functor.obj U)))
      (h : ∀ x, eval C _ s (pt he U x) = eval C _ t (pt he U x)) : s = t := by
    apply inj C
    intro y
    obtain ⟨x,rfl⟩ := onto he U y
    exact h x
  let g (U : Opens X) : Scalars O.ring U →+ C.omega.sheaf.obj.obj (op (he.functor.obj U)) :=
    AddMonoidHom.mk' (f U) (by
      intro s t
      apply extn
      intro x
      rw [hf,map_add,Pi.add_apply,← hf,← hf]
      unfold eval
      rw [map_add]
      rfl)
  have bg (U : Opens X) : Function.Bijective (g U) := by
    constructor
    · intro s t h
      apply O.inj U
      funext x
      change f U s = f U t at h
      rw [← hf,← hf,h]
    intro s
    let D := he.functor.obj U
    let b (x : Cn m) := if h : x ∈ D then eval C D s ⟨x,h⟩ else 0
    have val (x : D) : eval C D s x = b x.val := by simp [b,x.property]
    have hb : HolomorphicOn b D := by
      apply (scalarSections (A := standard m) ⟨rfl,HEq.rfl⟩ C.omega D b).mpr
      exact ⟨s,val,fun t ht => inj C D fun x => (ht x).trans (val x).symm⟩
    obtain ⟨t,ht⟩ := (O.image U (fun x => b (e x.val))).mpr
      ((ho U _).mpr ⟨b,hb,fun _ => rfl⟩)
    refine ⟨t,extn U (f U t) s (fun x => ?_)⟩
    exact (hf U t x).trans ((congrFun ht x).trans (val (pt he U x)).symm)
  let φ : underlying (reg O.ring) ⟶ (Transport.res he).obj C.omega.sheaf :=
    ⟨{app := fun U => AddCommGrpCat.ofHom (g U.unop)
      naturality := by
        intro U V i
        apply ConcreteCategory.hom_ext
        intro s
        change f V.unop (O.ring.obj.map i s) =
          C.omega.sheaf.obj.map (he.functor.map i.unop).op (f U.unop s)
        apply extn
        intro x
        erw [hf,O.res i.unop,← hf]
        unfold eval
        rw [C.omega.res]
        rfl}⟩
  have : ∀ U, IsIso (φ.hom.app U) := fun U =>
    (ConcreteCategory.isIso_iff_bijective _).mpr (bg U.unop)
  have : IsIso ((TopCat.Sheaf.forget AddCommGrpCat X).map φ) := NatIso.isIso_of_isIso_app φ.hom
  have : IsIso φ := isIso_of_reflects_iso φ (TopCat.Sheaf.forget _ X)
  exact ⟨asIso φ⟩
end Charts

variable {X : TopCat.{0}} {P : TopCat.LocalPredicate (fun _ : X => ℂ)}
  {O : FunctionRingSheaf P} {F : Modules O.ring} {K : Set X}

lemma symmetric [T2Space X] [LocallyCompactSpace X] (hk : IsCompact K)
    (A : Level O F K) (v : Sec O F K) : A.p (-v) = A.p v := by
  obtain ⟨U,h,s,hs⟩ := (CompactSections.comparison (underlying F) K hk).1 v
  have hn : Rep O F K (-v) U h (-s) := by
    intro x
    simp only [map_neg,hs x]
  have hh := A.homogeneous (-1) U h (-1) (by intro x; simp) s v (-v) hs
  simpa using hh (by simpa using hn)


lemma solve [T2Space X] [LocallyCompactSpace X] (E : ℕ → Set X)
    (compact : ∀ j, IsCompact (E j)) (h : ∀ j, E j ⊆ interior (E (j+1)))
    (A : ∀ j, Level O F (E j)) (R : ∀ j, Step (A j) (A (j+1)) (h j))
    (complete : ∀ j v, Cauchy (A j) v → ∃! s, Converges (A j) v s)
    (a : ∀ j, Sec O F (E j)) :
    ∃ b : ∀ j, Sec O F (E j), ∀ j, b j - (R j).r (b (j+1)) = a j := by
  obtain ⟨b,eq,cau⟩ := approximate (G := fun j => Sec O F (E j))
    (fun j => (A j).p) (fun j => (A j).zero) (fun j => symmetric (compact j) (A j))
    (fun j => (A j).triangle) (fun j => (R j).r) (fun j => (R j).contract)
    (fun j => (R j).dense) a
  choose s hs using fun j => (complete j (b j) (cau j)).exists
  choose u hu using fun j => ((CompactSections.comparison (underlying F) (E j)
    (compact j)).2.1 (inside (E (j+1))) (h j) (s (j+1))).exists
  let v (j : ℕ) : Sec O F (E j) := a j + u j
  have lim (j : ℕ) : (A j).toOpen (v j) = s j := by
    apply (complete j (b j) (cau j)).unique _ (hs j)
    intro ε he
    filter_upwards [(R j).compatible _ _ (hs (j+1)) ε he, eventually_gt_atTop j] with n hn lt
    obtain ⟨w,hw,bw⟩ := hn
    refine ⟨w,?_,bw⟩
    rw [eq j n lt]
    unfold v
    rw [map_add,map_add,add_sub_add_left_eq_sub,(A j).agrees _ _ _ _ (hu j)]
    exact hw
  refine ⟨v, fun j => ?_⟩
  have e : (R j).r (v (j+1)) = u j := by
    have hr := (R j).agrees (v (j+1))
    rw [lim] at hr
    exact ((CompactSections.comparison (underlying F) (E j) (compact j)).2.1
      (inside (E (j+1))) (h j) (s (j+1))).unique hr (hu j)
  rw [e]
  exact add_sub_cancel_right _ _

lemma exhaust {m : ℕ} (e : X → Cn m) (he : IsOpenEmbedding e)
    (a : Cn m) (r : Polyradius m) (range_eq : range e = polydisc a r) :
    ∃ (ρ : ℕ → Polyradius m) (E : ℕ → Set X),
      (∀ j, e '' E j = closedPolydisc a (ρ j)) ∧
      (∀ j, IsCompact (E j) ∧ MetrizableSpace (E j)) ∧
      (∀ j, E j ⊆ interior (E (j+1))) ∧ (⋃ j, interior (E j)) = univ ∧
      ∀ j, E j ⊆ e ⁻¹' polydisc a (ρ (j+1)) := by
  let t (j : ℕ) := (1/2 : ℝ)^(j+1)
  have pos (j : ℕ) : 0 < t j := by unfold t; positivity
  have lt (j : ℕ) : t j < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero j)
  let ρ (j : ℕ) : Polyradius m :=
    ⟨fun i => (1-t j)*r.val i, fun i => mul_pos (sub_pos.mpr (lt j)) (r.property i)⟩
  let E (j : ℕ) := e ⁻¹' closedPolydisc a (ρ j)
  have eq (j : ℕ) : e '' E j = closedPolydisc a (ρ j) := by
    apply image_preimage_eq_of_subset
    rw [range_eq]
    intro z hz i
    exact (hz i).trans_lt (mul_lt_of_lt_one_left (r.property i) (sub_lt_self _ (pos j)))
  have op (j : ℕ) : e ⁻¹' polydisc a (ρ j) ⊆ interior (E j) := by
    refine interior_maximal ?_ ?_
    · intro x hx i
      exact (hx i).le
    apply IsOpen.preimage he.continuous
    unfold polydisc
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  refine ⟨ρ,E,eq,?_,?_,?_,?_⟩
  · have : MetrizableSpace X := he.isEmbedding.metrizableSpace
    intro j
    refine ⟨he.isEmbedding.isCompact_iff.mpr ?_,inferInstance⟩
    rw [eq]
    simpa only [closedPolydisc,Metric.closedBall,dist_eq_norm,mem_ofPred_eq,
      forall_true_left] using isCompact_pi_infinite (fun i => isCompact_closedBall (a i) ((ρ j).val i))
  · intro j x hx
    apply op
    intro i
    have ht : t (j+1) = t j * (1/2) := pow_succ _ _
    exact (hx i).trans_lt (mul_lt_mul_of_pos_right (by linarith [pos j] :
      1 - t j < 1 - t (j+1)) (r.property i))
  · apply eq_univ_of_forall
    intro x
    have hx : e x ∈ polydisc a r := range_eq ▸ mem_range_self x
    have lim : Tendsto t atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).comp (tendsto_add_atTop_nat 1)
    have ev : ∀ᶠ j in atTop, ∀ i, ‖e x i - a i‖ < (ρ j).val i := by
      apply eventually_all.mpr
      intro i
      have li : Tendsto (fun j => (1-t j)*r.val i) atTop (𝓝 (r.val i)) := by
        simpa using (tendsto_const_nhds (x := (1:ℝ)) |>.sub lim).mul_const (r.val i)
      exact li.eventually (lt_mem_nhds (hx i))
    obtain ⟨j,hj⟩ := ev.exists
    exact mem_iUnion.mpr ⟨j,op j hj⟩
  · intro j x hx i
    have ht : t (j+1) = t j * (1/2) := pow_succ _ _
    exact (hx i).trans_lt (mul_lt_mul_of_pos_right (by linarith [pos j] :
      1 - t j < 1 - t (j+1)) (r.property i))


/-- Solve the difference equation for *any* restrictions with the prescribed stalk
values. This uses no cohomology vanishing on the compact members. -/
lemma difference_surjective [T2Space X] [LocallyCompactSpace X]
    (E : ℕ → Set X) (c : ∀ j, IsCompact (E j))
    (h : ∀ j, E j ⊆ interior (E (j+1)))
    (A : ∀ j, Level O F (E j)) (steps : ∀ j, Nonempty (Step (A j) (A (j+1)) (h j)))
    (complete : ∀ j v, Cauchy (A j) v → ∃! s, Converges (A j) v s)
    (r' : ∀ j, Exhaustion.S (underlying F) (E (j+1)) →+ Exhaustion.S (underlying F) (E j))
    (hr : ∀ j s x (hx : x ∈ E j) (k : x ∈ E (j+1)),
      Exhaustion.value (underlying F) (E j) x hx (r' j s) =
        Exhaustion.value (underlying F) (E (j+1)) x k s) :
    Function.Surjective (Exhaustion.difference (A := underlying F) (E := E) r') := by
  let R := fun j => Classical.choice (steps j)
  have same (j : ℕ) (v : Sec O F (E (j+1))) : r' j v = (R j).r v := by
    apply Exhaustion.extS
    intro x hx
    have k : x ∈ E (j+1) := interior_subset (h j hx)
    rw [hr j v x hx k,Exhaustion.val_rep ((R j).agrees v) x hx]
    obtain ⟨V,hV,t,ht⟩ := (CompactSections.comparison (underlying F) (E (j+1))
      (c (j+1))).1 v
    rw [Exhaustion.val_rep ht x k,(A (j+1)).agrees _ _ _ _ ht]
    exact ((underlying F).presheaf.germ_res_apply
      (homOfLE (show inside (E (j+1)) ≤ V from interior_subset.trans hV)) x (h j hx) t).symm
  intro z
  obtain ⟨b,hb⟩ := solve E c h A R complete z
  refine ⟨b,funext fun j => ?_⟩
  exact (congrArg (fun w : Sec O F (E j) => b j - w) (same j (b (j+1)))).trans (hb j)

open Godement Exhaustion in
/-- Dimension shifting through the flabby resolution reduces a uniform tail
bound on the compact members to acyclicity there. -/
lemma tail_bound {E : ℕ → Set X} (c : Cover E) (d : ℕ) (B : AbSheaf X)
    (localBound : ∀ j q, d < q →
      IsZero ((H (TopCat.of (E j)) q).obj (inverseImage (E j) B))) :
    ∀ q, d + 1 < q → IsZero ((H X q).obj B) := by
  induction d generalizing B with
  | zero =>
    have ac (j : ℕ) : Acyclic (inverseImage (E j) B) :=
      fun n => localBound j (n+1) (Nat.succ_pos _)
    rintro (_|_|n) h
    · omega
    · omega
    · exact higher c n B ac
  | succ d ih =>
    let T := row B
    have fl : flabby T.X₂ := flabby_C B
    have shifted (j q : ℕ) (hq : d < q) :
        IsZero ((H (TopCat.of (E j)) q).obj (inverseImage (E j) T.X₃)) := by
      cases q with
      | zero => omega
      | succ n =>
        have z := c.ac j _ fl
        have h := (longExact _ (pull_short T (rowShort B) (E j))).choose
        exact (localBound j (n+2) (by omega)).of_iso
          (h.δIso (n+1) (n+2) rfl (z n) (z (n+1)))
    rintro (_|_|n) hq
    · omega
    · omega
    have z := flabbyAcyclic _ fl
    have h := (longExact T (rowShort B)).choose
    exact (ih T.X₃ shifted (n+1) (by omega)).of_iso
      (h.δIso (n+1) (n+2) rfl (z n) (z (n+1))).symm

lemma compact_bound {m : ℕ} (e : X → Cn m) (he : IsOpenEmbedding e)
    (hk : IsCompact K) : BlockDimension.Bound (TopCat.of K) (2*m) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have : MetrizableSpace X := he.isEmbedding.metrizableSpace
  apply BlockDimension.bound_of_fine
  let f (x : K) (j : Fin m ⊕ Fin m) : ℝ :=
    Sum.elim (fun i => (e x.val i).re) (fun i => (e x.val i).im) j
  rw [show 2*m = Fintype.card (Fin m ⊕ Fin m) by simp [two_mul]]
  apply BlockDimension.fine_of_embedding (X := TopCat.of K) f
  · apply continuous_pi
    rintro (i|i)
    · exact Complex.continuous_re.comp ((continuous_apply i).comp
        (he.continuous.comp continuous_subtype_val))
    · exact Complex.continuous_im.comp ((continuous_apply i).comp
        (he.continuous.comp continuous_subtype_val))
  · intro x y h
    apply Subtype.ext
    apply he.injective
    exact funext fun i => Complex.ext (congrFun h (.inl i)) (congrFun h (.inr i))

/-- Above the dimension bound plus one, no analytic hypothesis is needed. -/
lemma high_degrees {m : ℕ} (e : X → Cn m) (he : IsOpenEmbedding e)
    (a : Cn m) (r : Polyradius m) (hr : range e = polydisc a r)
    (B : AbSheaf X) (q : ℕ) (hq : 2*m + 1 < q) :
    Subsingleton ((Godement.H X q).obj B) := by
  obtain ⟨_,E,_,c,h,cov,_⟩ := exhaust e he a r hr
  apply AddCommGrpCat.subsingleton_of_isZero
  exact tail_bound (Exhaustion.compactCover c h cov) (2*m) B
    (fun j => (compact_bound e he (c j).1).2 _) q hq


namespace Compact
open BlockGenerators BlockHolomorphic Godement Operations
variable {X : TopCat.{0}} {m : ℕ} {P : TopCat.LocalPredicate (fun _ : X => ℂ)}
    {K : Set X}

lemma disc_compact (a : Cn m) (ρ : Polyradius m) : IsCompact (closedPolydisc a ρ) := by
  simpa only [closedPolydisc,Metric.closedBall,dist_eq_norm,mem_ofPred_eq] using
    isCompact_pi_infinite (fun i => isCompact_closedBall (a i) (ρ.val i))

lemma free (e : X → Cn m) (he : IsOpenEmbedding e) (O : FunctionRingSheaf P)
    (ho : BlockGenerators.AnalyticChart e P) (a : Cn m) (ρ : Polyradius m)
    (eq : e '' K = closedPolydisc a ρ) (p : ℕ) :
    Acyclic (inverseImage K (tuples O.ring p)) := by
  have : MetrizableSpace X := he.isEmbedding.metrizableSpace
  have : LocallyCompactSpace X := he.locallyCompactSpace
  have hk := he.isEmbedding.isCompact_iff.mpr (eq.symm ▸ disc_compact a ρ :
    IsCompact (e '' K))
  let f : X ⟶ ambient m := TopCat.ofHom ⟨e,he.continuous⟩
  have hf : IsOpenEmbedding f := he
  obtain ⟨C⟩ := ManifoldForms.existsComplex (standard m) 0
  obtain ⟨i⟩ := Charts.scalarIso hf O ho C
  apply Free.tuples_acyclic
  intro n
  apply IsZero.of_iso _ ((Free.pull K ⋙ H (TopCat.of K) (n+1)).mapIso i)
  apply (Transport.vanishes hf hk n C.omega.sheaf).mpr
  change IsZero ((H (TopCat.of (e '' K)) (n+1)).obj
    (inverseImage (X := ambient m) (e '' K) C.omega.sheaf))
  have eq' : e '' K = LocalDolbeault.box (fun j => Metric.closedBall (a j) (ρ.val j)) := by
    rw [eq]
    ext z
    simp [closedPolydisc,LocalDolbeault.box,Metric.mem_closedBall,dist_eq_norm]
  rw [eq']
  exact productAcyclic (A := standard m) ⟨rfl,HEq.rfl⟩ C _
    (fun j => isCompact_closedBall (a j) (ρ.val j)) n

/-- Choose generators on an open concentric polydisc large enough to contain K. -/
lemma generators (limits : CompactLimits.statement) (e : X → Cn m) (he : IsOpenEmbedding e)
    (a : Cn m) (r : Polyradius m) (hr : range e = polydisc a r)
    (O : FunctionRingSheaf P) (ho : BlockGenerators.AnalyticChart e P)
    (F : Modules O.ring) (hf : coherent F) (hk : IsCompact K) :
    ∃ (U : Opens X) (t : Polyradius m) (p : ℕ) (s : Fin p → Sections F U),
      range (embedding e U) = polydisc a t ∧ Attaching.GeneratesOn F s K := by
  obtain ⟨ρ,E,eq,_,step,cover,inner⟩ := exhaust e he a r hr
  obtain ⟨A,_⟩ := limits e he O ho F hf a ρ E eq step cover
  have mono : Monotone E := monotone_nat_of_le_succ fun j => (step j).trans interior_subset
  obtain ⟨j,hj⟩ := hk.elim_directed_cover (fun i => interior (E i))
    (fun _ => isOpen_interior) (by rw [cover]; exact subset_univ _)
    (fun i k => ⟨max i k,interior_mono (mono (le_max_left i k)),
      interior_mono (mono (le_max_right i k))⟩)
  let t := ρ (j+1)
  let U : Opens X := ⟨e ⁻¹' polydisc a t,by
    apply IsOpen.preimage he.continuous
    unfold polydisc
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const⟩
  have ku : K ⊆ U := (hj.trans interior_subset).trans (inner j)
  have sub : polydisc a t ⊆ closedPolydisc a t := fun _ hz i => (hz i).le
  have ue : (U : Set X) ⊆ E (j+1) := by
    intro x hx
    obtain ⟨y,hy,h⟩ := (show e x ∈ e '' E (j+1) by rw [eq]; exact sub hx)
    exact he.injective h ▸ hy
  let R := (A (j+1)).row
  have i : U ≤ R.U := ue.trans R.gen.1
  refine ⟨U,t,R.p,fun k => restrict F i (R.s k),?_,ku,?_⟩
  · rw [embedding,range_comp,Subtype.range_val]
    change e '' (e ⁻¹' polydisc a t) = polydisc a t
    apply image_preimage_eq_of_subset
    exact sub.trans ((eq (j+1)).symm.subset.trans (image_subset_range _ _))
  intro V l b x hx hv
  obtain ⟨W,k,hw,c,hc⟩ := R.gen.2 V (l.trans i) b x (ue (ku hx)) hv
  exact ⟨W,k,hw,c,(Operations.shrink R.s i (k.trans l) c).trans hc⟩

/-- Each step replaces the sheaf by a coherent kernel on a smaller open
polydisc, keeping the same closed polydisc in coordinates. -/
lemma shift (limits : CompactLimits.statement) (a : Cn m) (ρ : Polyradius m) (d : ℕ) :
    ∀ {Y : TopCat.{0}} (e : Y → Cn m) (_ : IsOpenEmbedding e) (r : Polyradius m),
      range e = polydisc a r →
      ∀ {Q : TopCat.LocalPredicate (fun _ : Y => ℂ)} (B : FunctionRingSheaf Q),
      BlockGenerators.AnalyticChart e Q → ∀ G : Modules B.ring, coherent G →
      ∀ L : Set Y, e '' L = closedPolydisc a ρ → ∀ n : ℕ, 2*m < n+1+d →
        IsZero ((H (TopCat.of L) (n+1)).obj (inverseImage L (underlying G))) := by
  induction d with
  | zero =>
    intro Y e he r hr Q B ho G hg L eq n hn
    have hk := he.isEmbedding.isCompact_iff.mpr (eq.symm ▸ disc_compact a ρ :
      IsCompact (e '' L))
    exact (compact_bound e he hk).2 _ _ hn
  | succ d ih =>
    intro Y e he r hr Q B ho G hg L eq n hn
    have : MetrizableSpace Y := he.isEmbedding.metrizableSpace
    have : LocallyCompactSpace Y := he.locallyCompactSpace
    have hk := he.isEmbedding.isCompact_iff.mpr (eq.symm ▸ disc_compact a ρ :
      IsCompact (e '' L))
    obtain ⟨U,t,p,s,rangeU,hs⟩ := generators limits e he a r hr B ho G hg hk
    let Z := domain U
    let j : Z ⟶ Y := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
    have hj : IsOpenEmbedding j := U.isOpen.isOpenEmbedding_subtypeVal
    have : MetrizableSpace Z := hj.isEmbedding.metrizableSpace
    have : LocallyCompactSpace Z := hj.locallyCompactSpace
    let M : Set Z := j ⁻¹' L
    have jm : j '' M = L := image_preimage_eq_of_subset (fun y hy => ⟨⟨y,hs.1 hy⟩,rfl⟩)
    have hm : IsCompact M := hj.isEmbedding.isCompact_iff.mpr (jm.symm ▸ hk)
    have eqM : embedding e U '' M = closedPolydisc a ρ := by
      change (e ∘ j) '' M = _
      exact (image_image e (fun x : Z => j x) M).symm.trans ((congrArg (image e) jm).trans eq)
    have : Nonempty Z := by
      have ha : a ∈ closedPolydisc a ρ := fun i => by
        simpa using (ρ.property i).le
      obtain ⟨x,_,_⟩ := (show a ∈ embedding e U '' M by rw [eqM]; exact ha)
      exact ⟨x⟩
    let D := localO (U := U) e he ho B
    have hed := embOpen he U
    have hod := atlasChart (embedding e U) hed
    let T := rowSequence (rowMap s)
    have coh := kerCoherent (rowMap s) (rowClosed s) (rowFG s hg) (Oka.okaManifold D)
    have next : IsZero ((H (TopCat.of M) (n+2)).obj (inverseImage M T.X₁)) :=
      ih (embedding e U) hed t rangeU D hod _ coh M eqM (n+1) (by omega)
    have middle : Acyclic (inverseImage M T.X₂) :=
      free (embedding e U) hed D hod a ρ eqM p
    obtain ⟨w,sh⟩ := shortOnCompact (K := M) T (fun x hx => rowShortAt hs x hx)
    have δ := (longExact _ sh).choose
    have last : IsZero ((H (TopCat.of M) (n+1)).obj (inverseImage M T.X₃)) :=
      next.of_iso (δ.δIso (n+1) (n+2) rfl (middle n) (middle (n+1)))
    have result := (Transport.vanishes hj hm n (underlying G)).mp last
    rw [jm] at result
    exact result

end Compact

/-- Only the first 2m positive degrees on the closed members require analytic
input. The compact dimension bound supplies the entire remaining tail. -/
lemma of_compact_low_degrees (limits : CompactLimits.statement)
    {m : ℕ} (e : X → Cn m) (he : IsOpenEmbedding e)
    (a : Cn m) (r : Polyradius m) (range_eq : range e = polydisc a r)
    (O : FunctionRingSheaf P)
    (ho : ∀ (U : Opens X) (f : U → ℂ), P.pred (U := U) f ↔
      ∃ g : Cn m → ℂ, HolomorphicOn g (e '' (U : Set X)) ∧ ∀ x : U, g (e x.val) = f x)
    (F : Modules O.ring) (hf : coherent F)
    (low : ∀ (ρ : Polyradius m) (L : Set X), e '' L = closedPolydisc a ρ →
      ∀ n, 0 < n → n ≤ 2*m →
        Subsingleton ((Godement.H (TopCat.of L) n).obj (inverseImage L (underlying F)))) :
    ∀ q : ℕ, 0 < q → Subsingleton ((Godement.H X q).obj (underlying F)) := by
  intro q hq
  have : T2Space X := he.isEmbedding.t2Space
  have : LocallyCompactSpace X := he.locallyCompactSpace
  obtain ⟨ρ,E,eq,c,h,cov,_⟩ := exhaust e he a r range_eq
  have ac (j : ℕ) : Godement.Acyclic (inverseImage (E j) (underlying F)) := by
    intro n
    rcases le_or_gt (n+1) (2*m) with hle|hgt
    · exact AddCommGrpCat.isZero_iff_subsingleton.mpr
        (low (ρ j) (E j) (eq j) _ (Nat.succ_pos _) hle)
    · exact (compact_bound e he (c j).1).2 _ _ hgt
  obtain ⟨⟨r',hr,d,onto,ex,_⟩,higher⟩ :=
    Exhaustion.exhaustion (underlying F) E (.inr ⟨c,h,cov⟩) ac
  by_cases hq' : 2 ≤ q
  · exact AddCommGrpCat.subsingleton_of_isZero (higher q hq')
  obtain rfl : q = 1 := by omega
  obtain ⟨A,steps,complete⟩ := limits e he O ho F hf a ρ E eq h cov
  have surj := difference_surjective E (fun j => (c j).1) h A steps complete r' hr
  have trivialH (y : (Godement.H X 1).obj (underlying F)) : y = 0 := by
    obtain ⟨z,rfl⟩ := onto y
    exact (ex z).mpr (surj z)
  exact ⟨fun x y => (trivialH x).trans (trivialH y).symm⟩

theorem vanishing_conditional (limits : CompactLimits.statement) : statement := by
  intro m X e he a r hr P O ho F hf
  apply of_compact_low_degrees limits e he a r hr O ho F hf
  intro ρ L eq q hq _
  cases q with
  | zero => omega
  | succ n =>
    exact AddCommGrpCat.subsingleton_of_isZero
      (Compact.shift limits a ρ (2*m) e he r hr O ho F hf L eq n (by omega))

end FourVolumes.AN05.PolydiskB

theorem _root_.«FourVolumes».«AN05».«PolydiskB».«vanishing» : _root_.«FourVolumes».«AN05».«PolydiskB».«statement» :=
  @_root_.«FourVolumes».«AN05».«PolydiskB».«vanishing_conditional» (@_root_.«FourVolumes».«AN05».«CompactLimits».«construct»)
