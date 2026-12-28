import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.CubeTopology
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.SetTopology
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.BooleanData
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
open JointFoundations.FND02 (L Form omegaExists existsRange pairExists pairEquality existsMaps existsRestriction univClause existClause)
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Topology JointFoundations.FND07.Topology.Syntax
open JointFoundations.FND07 (isFiniteSemantics)
open private memReal extSet graphExt two unionSet power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private extendGraph indBy cut restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private graphReal evalReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.SetTopology
universe w
namespace JointFoundations.FND07.Cube
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))

omit [Nonempty M] in
private theorem emptyGraph {z : M} (hz : voidSet E z) : graphOn E z z := by
  exact ⟨⟨fun i => ⟨fun h => (hz i h).elim, fun ⟨_,p,hp,_⟩ => (hz p hp).elim⟩,
    fun i h => (hz i h).elim⟩,fun i h => (hz i h).elim⟩

theorem finiteEmpty (H : modelsZF E) : ∃ z, voidSet E z ∧ Topology.isFinite E z := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨z,hz,h⟩ := ho.1.1
  exact ⟨z,h,o,ho,z,hz,z,emptyGraph h,fun y =>
    ⟨fun k => (h y k).elim,fun ⟨_,p,hp,_⟩ => (h p hp).elim⟩⟩

theorem finiteInsert (H : modelsZF E) {A : M} (ha : Topology.isFinite E A) (b : M) :
    ∃ C, Topology.isFinite E C ∧ ∀ t, E t C ↔ E t A ∨ t = b := by
  obtain ⟨o,ho,n,hn,f,hf,hr⟩ := ha
  obtain ⟨s,hs,k⟩ := ho.1.2 n hn
  obtain ⟨g,app,hg⟩ := extendGraph H hf k b
  obtain ⟨C,hc,_⟩ := existsRange E H g
  refine ⟨C,⟨o,ho,s,hs,g,hg,hc⟩,fun t => ?_⟩
  rw [hc,hr]
  constructor
  · rintro ⟨i,p,hp,q⟩
    rcases (app p).mp hp with h | h
    · exact .inl ⟨i,p,h,q⟩
    · exact .inr (((pairEquality E H i t n b p p q h).mp rfl).2)
  · rintro (⟨i,p,hp,q⟩ | rfl)
    · exact ⟨i,p,(app p).mpr (.inl hp),q⟩
    · obtain ⟨p,hp,_⟩ := pairExists E H n t
      exact ⟨n,p,(app p).mpr (.inr hp),hp⟩

theorem finiteUnion (H : modelsZF E) {A B : M} (ha : Topology.isFinite E A)
    (hb : Topology.isFinite E B) :
    ∃ C, Topology.isFinite E C ∧ ∀ t, E t C ↔ E t A ∨ E t B := by
  obtain ⟨o,ho,n,hn,f,hf,hr⟩ := hb
  let P := fun m => ∃ C, Topology.isFinite E C ∧ ∀ t,
    E t C ↔ E t A ∨ ∃ i, E i m ∧ graphValue E f i t
  have h : P n := by
    apply indBy H ho P (k := 2)
      (exist (isFiniteF v0 ⊓ exactSet (mem v0 (some (some (some 0))) ⊔
        bex v2 (eval (some (some (some (some 1)))) v0 v1)) v0))
      ![A,f] _ _ _ n hn
    · let _ := interpret E
      intro x
      simp only [satisfies, P, isFiniteSemantics, exactSet, bex, existClause, univClause,
        Formula.realize_iff, Formula.realize_inf, Formula.realize_sup, memReal, evalReal,
        Option.elim]
      rfl
    · intro z hz
      exact ⟨A,ha,fun t => ⟨Or.inl,fun h => h.elim id (fun ⟨i,hi,_⟩ => (hz i hi).elim)⟩⟩
    · rintro m s _ hs ⟨C,hc,he⟩
      have step (t : M) : (E t A ∨ ∃ i, E i s ∧ graphValue E f i t) ↔
          E t C ∨ graphValue E f m t := by
        rw [he]
        constructor
        · rintro (a | ⟨i,hi,g⟩)
          · exact .inl (.inl a)
          rcases (hs i).mp hi with l | rfl
          · exact .inl (.inr ⟨i,l,g⟩)
          · exact .inr g
        · rintro ((a | ⟨i,hi,g⟩) | g)
          · exact .inl a
          · exact .inr ⟨i,(hs i).mpr (.inl hi),g⟩
          · exact .inr ⟨m,(hs m).mpr (.inr rfl),g⟩
      by_cases hm : E m n
      · obtain ⟨b,hb,hu⟩ := hf.1.2 m hm
        obtain ⟨D,hd,k⟩ := finiteInsert H hc b
        exact ⟨D,hd,fun t => (k t).trans ((or_congr_right
          ⟨fun e => e.symm ▸ hb,hu t⟩).trans (step t).symm)⟩
      · exact ⟨C,hc,fun t => Iff.trans
          ⟨Or.inl,fun l => l.elim id (fun g => (hm ((hf.1.1 m).mpr ⟨t,g⟩)).elim)⟩
          (step t).symm⟩
  obtain ⟨C,hc,k⟩ := h
  refine ⟨C,hc,fun t => ?_⟩
  rw [k,hr]
  exact or_congr_right ⟨fun ⟨i,_,g⟩ => ⟨i,g⟩,
    fun ⟨i,g⟩ => ⟨i,(hf.1.1 i).mpr ⟨t,g⟩,g⟩⟩

variable {α : Type}
private def agreeF (D x y : α) : Form α :=
  ball D (univ ((eval (some (some x)) v1 v0).imp (eval (some (some y)) v1 v0)))

private theorem agreeReal (E : M → M → Prop) (s : α → M) (D x y : α) :
    @Formula.Realize L M (interpret E) α (agreeF D x y) s ↔ agrees E (s D) (s x) (s y) := by
  let _ := interpret E
  simp only [agreeF, agrees, ball, univClause, Formula.realize_imp, evalReal, Option.elim]
  rfl

private def cylF (X D p V : α) : Form α :=
  exactSet (mem v0 (some X) ⊓ agreeF (some D) (some p) v0) V

private theorem cylReal (E : M → M → Prop) (s : α → M) (X D p V : α) :
    @Formula.Realize L M (interpret E) α (cylF X D p V) s ↔
      cylinder E (s X) (s D) (s p) (s V) := by
  let _ := interpret E
  simp only [cylF, cylinder, exactSet, univClause, Formula.realize_iff, Formula.realize_inf,
    memReal, agreeReal, Option.elim]

private def presF (S Y D p : α) : Form α :=
  subset D S ⊓ (isFiniteF D ⊓ (functionGraph p D ⊓
    univ (univ ((eval (some (some p)) v1 v0).imp (mem v0 (some (some Y)))))))

private theorem presReal (E : M → M → Prop) (s : α → M) (S Y D p : α) :
    @Formula.Realize L M (interpret E) α (presF S Y D p) s ↔
      prescription E (s S) (s Y) (s D) (s p) := by
  let _ := interpret E
  simp only [presF, prescription, subset, incl, ball, univClause, Formula.realize_imp,
    Formula.realize_inf, memReal, graphReal, isFiniteSemantics, evalReal, Option.elim]

private theorem basisSet (H : modelsZF E) (S Y X : M) :
    ∃ B, ∀ V, E V B ↔ ∃ D p, prescription E S Y D p ∧ cylinder E X D p V := by
  obtain ⟨P,hp⟩ := power H X
  obtain ⟨B,hb⟩ := cut H P
    (fun V => ∃ D p, prescription E S Y D p ∧ cylinder E X D p V) (k := 3)
    (exist (exist (presF (some (some (some 0))) (some (some (some 1))) v1 v0 ⊓
      cylF (some (some (some 2))) v1 v0 v2))) ![S,Y,X] (by
        intro V
        let _ := interpret E
        simp only [satisfies, existClause, Formula.realize_inf, presReal, cylReal, Option.elim]
        rfl)
  exact ⟨B,fun V => (hb V).trans ⟨And.right,fun h => ⟨(hp V).mpr
    (fun x hx => by obtain ⟨_,_,_,k⟩ := h; exact ((k x).mp hx).1),h⟩⟩⟩

private theorem openSet (H : modelsZF E) (S X : M) : ∃ T, productOpens E S X T := by
  obtain ⟨P,hp⟩ := power H X
  obtain ⟨T,ht⟩ := cut H P (fun U => ∀ x, E x U →
      ∃ D, incl E D S ∧ Topology.isFinite E D ∧ ∀ y, E y X → agrees E D x y → E y U)
    (k := 2) (ball v0 (exist (subset v0 (some (some (some 0))) ⊓
      (isFiniteF v0 ⊓ ball (some (some (some 1))) ((agreeF v1 v2 v0).imp (mem v0 v3))))))
    ![S,X] (by
      intro U
      let _ := interpret E
      simp only [satisfies, ball, subset, incl, existClause, univClause, Formula.realize_inf,
        Formula.realize_imp, memReal, agreeReal, isFiniteSemantics, Option.elim]
      rfl)
  exact ⟨T,fun U => (ht U).trans (and_congr_left' (hp U))⟩

variable {S Y X T D p V : M}

private theorem cylinderExists (H : modelsZF E) (X D p : M) :
    ∃ V, cylinder E X D p V :=
  cut H X (agrees E D p) (k := 2) (agreeF (some 0) (some 1) v0) ![D,p]
    (fun _ => agreeReal E _ _ _ _)

private theorem topology (H : modelsZF E) (ht : productOpens E S X T) :
    Topology.isTopology E X T := by
  obtain ⟨z,hz,fz⟩ := finiteEmpty H
  have l : incl E z S := fun i h => (hz i h).elim
  have sub := fun U h => ((ht U).mp h).1
  refine ⟨sub,⟨z,(ht z).mpr ⟨fun i h => (hz i h).elim,fun i h => (hz i h).elim⟩,hz⟩,
    (ht X).mpr ⟨fun _ h => h,fun _ _ => ⟨z,l,fz,fun _ h _ => h⟩⟩,?_,?_⟩
  · intro C hc
    obtain ⟨U,hu⟩ := unionSet H C
    refine ⟨U,(ht U).mpr ⟨?_,?_⟩,hu⟩
    · intro x hx
      obtain ⟨W,hw,k⟩ := (hu x).mp hx
      exact sub W (hc W hw) x k
    · intro x hx
      obtain ⟨W,hw,k⟩ := (hu x).mp hx
      obtain ⟨A,a,b,c⟩ := ((ht W).mp (hc W hw)).2 x k
      exact ⟨A,a,b,fun y hy g => (hu y).mpr ⟨W,hw,c y hy g⟩⟩
  · intro U hu W hw
    obtain ⟨V,hv⟩ := cut H U (fun x => E x W) (k := 1) (mem v0 (some 0))
      (fun _ => W) (fun _ => Iff.rfl)
    refine ⟨V,(ht V).mpr ⟨fun x hx => sub U hu x ((hv x).mp hx).1,?_⟩,hv⟩
    intro x hx
    obtain ⟨u,w⟩ := (hv x).mp hx
    obtain ⟨A,a,b,c⟩ := ((ht U).mp hu).2 x u
    obtain ⟨B,d,e,f⟩ := ((ht W).mp hw).2 x w
    obtain ⟨C,fc,hc⟩ := finiteUnion H b e
    exact ⟨C,fun i h => ((hc i).mp h).elim (a i) (d i),fc,fun y hy g =>
      (hv y).mpr ⟨c y hy (fun i h => g i ((hc i).mpr (.inl h))),
        f y hy (fun i h => g i ((hc i).mpr (.inr h)))⟩⟩

omit [Nonempty M] in
private theorem reverseAgreement {x y : M} (hx : graphOn E x S) (hy : graphOn E y S)
    (l : incl E D S) (a : agrees E D x y) : agrees E D y x := by
  intro i hi b hb
  obtain ⟨c,hc,_⟩ := hx.1.2 i (l i hi)
  exact ((hy.1.2 i (l i hi)).unique (a i hi c hc) hb) ▸ hc

private theorem clopen (H : modelsZF E) (hm : isMaps E S Y X) (ht : productOpens E S X T)
    (l : incl E D S) (f : Topology.isFinite E D) (hv : cylinder E X D p V) :
    Topology.isClopen E X T V := by
  have sub : incl E V X := fun x h => ((hv x).mp h).1
  obtain ⟨W,hw⟩ := cut H X (fun x => ¬ E x V) (k := 1) (mem v0 (some 0)).not
    (fun _ => V) (by
      intro x
      let _ := interpret E
      exact Formula.realize_not)
  refine ⟨(ht V).mpr ⟨sub,?_⟩,sub,W,(ht W).mpr ⟨fun x h => ((hw x).mp h).1,?_⟩,hw⟩
  · intro x hx
    exact ⟨D,l,f,fun y hy g => (hv y).mpr ⟨hy,fun i hi b h =>
      g i hi b (((hv x).mp hx).2 i hi b h)⟩⟩
  · intro x hx
    obtain ⟨a,b⟩ := (hw x).mp hx
    refine ⟨D,l,f,fun y hy g => (hw y).mpr ⟨hy,fun k => b ((hv x).mpr ⟨a,?_⟩)⟩⟩
    exact fun i hi t h => reverseAgreement ((hm x).mp a).1 ((hm y).mp hy).1 l g i hi t
      (((hv y).mp k).2 i hi t h)

private theorem hausdorff (H : modelsZF E) (hm : isMaps E S Y X)
    (ht : productOpens E S X T) : Topology.isHausdorff E X T := by
  refine ⟨topology H ht,?_⟩
  intro x hx y hy ne
  have gx := ((hm x).mp hx).1
  have gy := ((hm y).mp hy).1
  have diff : ¬ agrees E S x y := by
    intro a
    have b := reverseAgreement gx gy (fun _ h => h) a
    exact ne (graphExt H gx gy (fun i t =>
      ⟨fun h => a i ((gx.1.1 i).mpr ⟨t,h⟩) t h,
       fun h => b i ((gy.1.1 i).mpr ⟨t,h⟩) t h⟩))
  unfold agrees at diff
  push Not at diff
  obtain ⟨i,hi,t,k,n⟩ := diff
  obtain ⟨z,hz,fz⟩ := finiteEmpty H
  obtain ⟨D,fd,hd⟩ := finiteInsert H fz i
  have l : incl E D S := fun j h => ((hd j).mp h).elim (fun a => (hz j a).elim)
    (fun e => e.symm ▸ hi)
  obtain ⟨V,hv⟩ := cylinderExists H X D x
  obtain ⟨v,_,W,w,hw⟩ := clopen H hm ht l fd hv
  exact ⟨V,v,(hv x).mpr ⟨hx,fun _ _ _ h => h⟩,W,w,
    (hw y).mpr ⟨hy,fun h => n (((hv y).mp h).2 i ((hd i).mpr (.inr rfl)) t k)⟩,
    fun u h h' => ((hw u).mp h').2 h⟩

private theorem centered (H : modelsZF E) (hm : isMaps E S Y X)
    {x : M} (hx : E x X) (l : incl E D S) (f : Topology.isFinite E D) :
    ∃ p, prescription E S Y D p ∧ agrees E D p x ∧ agrees E D x p := by
  obtain ⟨gx,r⟩ := (hm x).mp hx
  obtain ⟨p,hp,_⟩ := existsRestriction E H x D
  refine ⟨p,⟨l,f,restrOn H gx l hp,?_⟩,?_,?_⟩
  · rintro i b ⟨q,hq,g⟩
    obtain ⟨j,_,t,ht,k⟩ := r q ((hp q).mp hq).1
    exact ((pairEquality E H j t i b q q k g).mp rfl).2 ▸ ht
  · rintro i _ b ⟨q,hq,g⟩
    exact ⟨q,((hp q).mp hq).1,g⟩
  · rintro i hi b ⟨q,hq,g⟩
    exact ⟨q,(hp q).mpr ⟨hq,i,hi,b,g⟩,g⟩

private theorem build (H : modelsZF E) (S Y : M) : ∃ X T B, cubeData E S Y X T B := by
  obtain ⟨X,hm,_⟩ := existsMaps E H S Y
  obtain ⟨T,ht⟩ := openSet H S X
  obtain ⟨B,hb⟩ := basisSet H S Y X
  have closed : ∀ V, E V B → Topology.isClopen E X T V := by
    intro V h
    obtain ⟨D,p,k,v⟩ := (hb V).mp h
    exact clopen H hm ht k.1 k.2.1 v
  obtain ⟨z,hz,fz⟩ := finiteEmpty H
  have full : E X B := by
    refine (hb X).mpr ⟨z,z,⟨fun i h => (hz i h).elim,fz,emptyGraph hz,?_⟩,
      fun x => ⟨fun h => ⟨h,fun i k => (hz i k).elim⟩,And.left⟩⟩
    rintro i b ⟨q,hq,_⟩
    exact (hz q hq).elim
  refine ⟨X,T,B,hm,ht,hb,?_,⟨topology H ht,fun V h => (closed V h).1,?_⟩,
    closed,full,hausdorff H hm ht,?_⟩
  · intro D p k
    obtain ⟨V,hv⟩ := cylinderExists H X D p
    exact ⟨V,(hb V).mpr ⟨D,p,k,hv⟩,hv⟩
  · intro U hu x hx
    obtain ⟨l,r⟩ := (ht U).mp hu
    obtain ⟨D,d,f,w⟩ := r x hx
    obtain ⟨p,k,a,b⟩ := centered H hm (l x hx) d f
    obtain ⟨V,hv⟩ := cylinderExists H X D p
    refine ⟨V,(hb V).mpr ⟨D,p,k,hv⟩,(hv x).mpr ⟨l x hx,a⟩,?_⟩
    intro y hy
    obtain ⟨u,g⟩ := (hv y).mp hy
    exact w y u (fun i hi t h => g i hi t (b i hi t h))
  · intro hs
    have single : ∀ x, E x X ↔ x = S := by
      intro x
      rw [hm]
      constructor
      · intro h
        apply extSet H
        intro q
        exact iff_of_false (fun k => by
          obtain ⟨i,hi,_⟩ := h.2 q k
          exact hs i hi) (hs q)
      · rintro rfl
        exact ⟨emptyGraph hs,fun q k => (hs q k).elim⟩
    refine ⟨single,?_,?_⟩
    · intro U
      rw [ht]
      exact ⟨And.left,fun l => ⟨l,fun x hx =>
        ⟨z,fun i h => (hz i h).elim,fz,fun y hy _ =>
          ((single y).mp hy).symm ▸ ((single x).mp (l x hx) ▸ hx : E S U)⟩⟩⟩
    · intro V
      refine ⟨fun h => ?_,fun e => e.symm ▸ full⟩
      obtain ⟨D,p,k,v⟩ := (hb V).mp h
      exact extSet H (fun x => (v x).trans ⟨And.left,fun h =>
        ⟨h,fun i hi => (hs i (k.1 i hi)).elim⟩⟩)

end JointFoundations.FND07.Cube

namespace JointFoundations.FND07

theorem cubeTopology {M : Type w} [Nonempty M] (E : M → M → Prop) (H : modelsZF E)
    (S Y low high : M) (_ : Core.binaryCarrier E Y low high) :
    ∃ X T B, Cube.cubeData E S Y X T B :=
  Cube.build H S Y

end JointFoundations.FND07
