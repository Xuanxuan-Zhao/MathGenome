import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.B2RestrictActive
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CopyCut
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.DescentDiagram
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.DescentCopy

open JointFoundations.FND02
namespace PC2D1.FND06.B2RestrictActive
open Iteration FiniteClosure DescentDiagram PreExtender ExtenderTruth ChangeBase
open DescentDiagram.Segments DescentDiagram.Transport DescentCopy
universe u
noncomputable section
set_option maxHeartbeats 1200000
variable {S P T X Y Z : Model.{u}}

structure Match (S X : Model.{u}) where
  e : S.S.X ≃ X.S.X
  val : ∀ i, X.val (e i) = S.val i

theorem matchLevel {α : S.S.X} (L : Segments.Level S α)
    (h : ∀ z, z ∈ X.set ↔ ∃ x, S.val x = z ∧ z.rank < (S.val α).rank) :
    Nonempty (Match L.model X) := by
  have same (z) : z ∈ X.set ↔ z ∈ L.model.set := (h z).trans (L.modelMem z).symm
  choose f hf using fun i => ZFSet.mem_range.mp ((same (L.model.val i)).mpr
    (ZFSet.mem_range_self (f := L.model.val) i))
  have inj : Function.Injective f := by
    intro i j eq
    apply L.model.inj
    rw [← hf,← hf,eq]
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨i,hi⟩ := ZFSet.mem_range.mp ((same _).mp (ZFSet.mem_range_self (f := X.val) x))
    exact ⟨i,X.inj ((hf i).trans hi)⟩
  exact ⟨⟨Equiv.ofBijective f ⟨inj,onto⟩,hf⟩⟩

theorem Match.elem (m : Match S X) : SetTheory.elementary S.S.r X.S.r m.e := by
  apply Cuts.Levels.truthEquiv
  intro i j
  rw [← memCollapse S.images S.inj,← memCollapse X.images X.inj,m.val,m.val]

open private agreeIff from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.DescentBase

theorem matchSquare (m : Match S X) (n : Match P Y) (A : Active S.S P.S T.S)
    (hs : LocalTheory S.S A.B.support) (hp : LocalTheory P.S A.B.cut) :
    ∃ B : Base X.S.X Y.S.X, B.r = X.S.r ∧ B.s = Y.S.r ∧
      Square A.B B n.e m.e ∧ Fragment B := by
  have su := localSupport (A := S) (D := P) A.supply hs
  have es : SetTheory.elementary A.B.r X.S.r m.e := by rw [A.supply]; exact m.elem
  have ep : SetTheory.elementary A.B.s Y.S.r n.e := by rw [A.parent]; exact n.elem
  obtain ⟨cut,ids⟩ := alignBase (A := S) (D := P) A.supply A.parent
  have eq : Y.val (n.e A.B.cut) = X.val (m.e A.B.κ) := by rw [n.val,m.val,cut]
  have oc : IsOrdinal Y.S.r (n.e A.B.cut) :=
    (elementaryFinite ep (Core.ordinal ()) (fun _ => A.B.cut)).mp A.B.ground.ord
  obtain ⟨B,r,s,c,k,l⟩ := newBase (M := S.S) (Q := P.S) X Y su es eq oc
  obtain ⟨cut',ids'⟩ := alignBase (A := X) (D := Y) r s
  have sub (x y) : SubsetName A.B x y ↔ SubsetName B (n.e x) (m.e y) := by
    rw [subsetValues (A := S) (D := P) A.supply A.parent cut ids,
      subsetValues (A := X) (D := Y) r s cut' ids',← c,n.val,n.val,m.val]
  have ag : Agree B := by
    obtain ⟨left,right⟩ := agreeIff.mp A.agree
    apply agreeIff.mpr
    constructor
    · intro i hi
      obtain ⟨x,rfl⟩ := n.e.surjective i
      rw [subVal Y s,← c,n.val,n.val,← subVal P A.parent] at hi
      obtain ⟨y,hy⟩ := left x hi
      exact ⟨_,(sub x y).mp hy⟩
    · intro i hi
      obtain ⟨y,rfl⟩ := m.e.surjective i
      rw [subVal X r,← k,m.val,m.val,← subVal S A.supply] at hi
      obtain ⟨x,hx⟩ := right y hi
      exact ⟨_,(sub x y).mp hx⟩
  have lx := moveLocal m.elem hs
  have ly := moveLocal n.elem hp
  rw [l] at lx
  rw [c] at ly
  have sq : Square A.B B n.e m.e :=
    ⟨A.agree,ag,by rw [s]; exact ep,by rw [r]; exact es,c,k,l,
      fun x y => (sub x y).mp,su,localSupport (A := X) (D := Y) r lx⟩
  exact ⟨B,r,s,sq,transportedFragment (M := S.S) (Q := P.S) (N := X.S) (P := Y.S)
    sq A.fragment s Y.wf ly⟩

theorem copyBijective {U V : Stage.{u}} (A : Active S.S P.S U) (B : Active X.S Y.S V)
    {π : P.S.X ≃ Y.S.X} {σ : S.S.X ≃ X.S.X} (sq : Square A.B B.B π σ)
    (g : B.E.graph = σ A.E.graph) :
    ∃ k : U.X ≃ V.X, SetTheory.elementary U.r V.r k ∧ ∀ x, k (A.map x) = B.map (π x) := by
  obtain ⟨f,ef,act⟩ := copyMap A B sq g
  have inj : Function.Injective f := fun x y h => (ef (Core.eq (0 : Fin 2) 1) ![x,y]).mpr h
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨⟨_,⟨y,b⟩,rfl⟩,rfl⟩ := B.repr.surjective z
    obtain ⟨i,hi⟩ := π.surjective y.val
    obtain ⟨j,hj⟩ := σ.surjective b.val
    have fn : Core.graphOn A.B.s i A.B.cut := by
      apply (graphFormulas A.B.s ![i,A.B.cut] 0 1 0).2.2.1.mp
      apply (sq.left (Core.functionGraph 0 1) ![i,A.B.cut]).mpr
      apply (graphFormulas B.B.s (π ∘ ![i,A.B.cut]) 0 1 0).2.2.1.mpr
      change Core.graphOn B.B.s (π i) (π A.B.cut)
      rw [hi,sq.cut]
      exact y.property
    have seed : A.B.r j A.B.support := by
      apply (sq.right (Core.mem (0 : Fin 2) 1) ![j,A.B.support]).mpr
      change B.B.r (σ j) (σ A.B.support)
      rw [hj,sq.support]
      exact b.property
    obtain ⟨w,d,hw,hd,e⟩ := act ⟨i,fn⟩ ⟨j,seed⟩
    rw [show w = y from Subtype.ext (hw.trans hi), show d = b from Subtype.ext (hd.trans hj)] at e
    exact ⟨_,e⟩
  refine ⟨Equiv.ofBijective f ⟨inj,onto⟩,ef,fun x => ?_⟩
  obtain ⟨w,d,hw,_,e⟩ := act (A.const x) ⟨A.B.κ,A.B.lt⟩
  let F : Fn A.B → Fn B.B := fun u => ⟨π u.val,moveFn sq u⟩
  have cw : ∀ i, value w i = π x := by
    rw [show w = F (A.const x) from Subtype.ext hw]
    exact moveConstant sq F (fun _ => rfl) _ _ (A.constant x)
  refine e.trans (congrArg B.repr ((same B.fragment B.F B.rank _ _).mpr
    ((eqIff B.fragment B.F _ _).mpr ?_)))
  exact (bigTrue B.F).mono fun v _ => (cw (v d)).trans (B.constant _ _).symm

theorem changePresentation (m : Match S X) (n : Match P Y) (p : Match T Z)
    (A : Active S.S P.S T.S) (hs : LocalTheory S.S A.B.support) (hp : LocalTheory P.S A.B.cut) :
    ∃ b : Active X.S Y.S Z.S, b.E.graph = m.e A.E.graph ∧ b.B.κ = m.e A.B.κ ∧
      b.B.support = m.e A.B.support ∧ b.B.cut = n.e A.B.cut ∧
      ∀ i, b.map (n.e i) = p.e (A.map i) := by
  obtain ⟨B,r,s,sq,H⟩ := matchSquare m n A hs hp
  obtain ⟨E,g⟩ := moveExtender (M := S.S) (Q := P.S) (N := X.S) (P := Y.S) sq A.E
  obtain ⟨F,hF,_⟩ := ChangeBase.transfer sq.target E.toShort
  let ρ : Rep B → Ordinal.{u} := fun _ => 0
  obtain ⟨c,j,hc,_⟩ := (ExtenderTruth.laws H F ρ).embedding
  let V : Stage.{u} := ⟨Ult F ρ,⟨j B.cut⟩,edge F ρ⟩
  let b : Active X.S Y.S V :=
    ⟨B,r,s,sq.target,E,F,hF,H,ρ,Equiv.refl _,fun _ _ => Iff.rfl,c,hc⟩
  obtain ⟨e,el,comm⟩ := copyBijective (S := S) (P := P) (X := X) (Y := Y)
    A b (π := n.e) (σ := m.e) sq g
  let d := e.symm.trans p.e
  have iso (x y) : edge F ρ x y ↔ Z.S.r (d x) (d y) := by
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    simp only [d,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact (el (Core.mem (0 : Fin 2) 1) ![a,b]).symm.trans (p.elem _ _)
  refine ⟨⟨B,r,s,sq.target,E,F,hF,H,ρ,d,Cuts.Levels.truthEquiv d iso,c,hc⟩,
    g,sq.critical.symm,sq.support.symm,sq.cut.symm,fun i => ?_⟩
  change p.e (e.symm (b.map (n.e i))) = _
  rw [← comm,Equiv.symm_apply_apply]

section Canonical
variable {α : S.S.X} {β : P.S.X} (L : Segments.Level S α) (K : Segments.Level P β)
    (A : Active S.S P.S T.S)
    (hk : S.S.r A.B.κ L.V) (ht : S.S.r A.B.support L.V) (hc : P.S.r A.B.cut K.V)

def base := L.restrictBase K A.B A.supply A.parent hk ht hc

local notation "B₀" => base L K A hk ht hc

def coord : Coordinates (supplier B₀) (supplier A.B) where
  i := L.indices A.supply ⟨_,hk⟩
  j := L.indices A.supply ⟨_,ht⟩
  small := L.recode_pair A.supply ⟨_,hk⟩ A.B.small
  large := L.recode_pair A.supply ⟨_,ht⟩ A.B.large
  lift _ := rfl
  order x y := (congrFun (congrFun A.supply x.val.val) y.val.val).symm.to_iff
  sets := L.represented (supplier B₀) (supplier A.B) A.supply rfl rfl (L.indices A.supply ⟨_,hk⟩) (fun _ => rfl)

local notation "C₀" => coord L K A hk ht hc

def parentCoord : Coordinates B₀ A.B where
  i := (C₀).i
  j := (C₀).j
  small := (C₀).small
  large := (C₀).large
  lift := (C₀).lift
  order := (C₀).order
  sets := K.represented B₀ A.B A.parent rfl rfl (C₀).i (fun _ => rfl)

theorem inclusion : DomainCopy.Diagram L.model.S.r A.B.r (fun x y => x.val = y) := by
  rw [A.supply]
  exact L.inclusion

theorem inputName (x : L.model.S.X) (I : (supplier B₀).Input) :
    Names x I.val ↔ Names x.val (input C₀ I).val :=
  L.names A.supply ⟨_,hk⟩ x I.val

theorem graphCode (g : L.model.S.X) (hg : g.val = A.E.graph) :
    Graph (short C₀ A.E.toShort) g := by
  have out (x : L.model.S.X) (I : (supplier B₀).Input) :
      Names x ((short C₀ A.E.toShort).image I) ↔ Names x.val (A.E.image (input C₀ I)) := by
    apply (L.names A.supply ⟨_,ht⟩ x _).trans
    change Names x.val ((C₀).j.symm ⁻¹' ((C₀).j ⁻¹' A.E.image (input C₀ I))) ↔ _
    simp [Set.preimage_preimage]
  have D := inclusion L A
  constructor
  · intro I
    obtain ⟨a,b,ha,hb,v⟩ := A.E.codes.1 (input C₀ I)
    obtain ⟨i,j,ei,ej,u⟩ := D.rev.val hg v
    exact ⟨i,j,(inputName L K A hk ht hc i I).mpr (ei.symm ▸ ha),
      (out j I).mpr (ej.symm ▸ hb),u⟩
  · intro z hz
    obtain ⟨I,a,b,ha,hb,p⟩ := A.E.codes.2 z.val ((D.mem (a := z) rfl hg).mp hz)
    obtain ⟨J,rfl⟩ := inputs C₀ I
    obtain ⟨i,j,ei,ej,u⟩ := D.rev.pair (q := z) rfl p
    exact ⟨J,i,j,(inputName L K A hk ht hc i J).mpr (ei.symm ▸ ha),
      (out j J).mpr (ej.symm ▸ hb),u⟩

theorem evalExists (G i : L.model.S.X)
    (p : L.model.S.X → Prop) (q : S.S.X → Prop) (h : ∀ x, p x ↔ q x.val) :
    (∃ x, Core.graphValue L.model.S.r G i x ∧ p x) ↔
    ∃ x, Core.graphValue A.B.r G.val i.val x ∧ q x := by
  rw [A.supply]
  constructor
  · rintro ⟨x,v,t⟩
    exact ⟨_,(L.evalIff G i x).mp v,(h x).mp t⟩
  · rintro ⟨x,v,t⟩
    obtain ⟨j,y,ej,ey,u⟩ := L.inclusion.rev.val (g := G) rfl v
    have ji : j = i := Subtype.ext ej
    exact ⟨y,ji ▸ u,(h y).mpr (ey.symm ▸ t)⟩

theorem complete : InternalComplete (short C₀ A.E.toShort) := by
  obtain ⟨w,hw,comp⟩ := A.E.complete
  have ow : Core.Omega.leastInductive S.S.r w := by
    rw [← A.supply]
    exact (UP.omegaReal w).mp hw
  obtain ⟨o,ho,ob⟩ := L.reg.2.1
  have wb : S.S.r w α := by
    have eq : w = o := S.ext _ _ fun i => ⟨ow.2 o ho.1 i,ho.2 w ow.1 i⟩
    exact eq.symm ▸ ob
  let W : L.model.S.X := ⟨w,(L.mem _).mpr (Segments.Level.lt (M := S) wb)⟩
  refine ⟨W,(UP.omegaReal W).mpr (L.omegaDown W ow),?_⟩
  intro G graph names br
  have D := inclusion L A
  have up : Core.graphOn A.B.r G.val w := D.graph (f := G) (x := W) rfl rfl graph
  have data : ∀ i, A.B.r i w → ∃ x, Core.graphValue A.B.r G.val i x ∧
      ∃ I : (supplier A.B).Input, Names x I.val := by
    intro i hi
    obtain ⟨j,rfl⟩ := D.right (x := W) rfl i hi
    obtain ⟨x,v,I,hI⟩ := names j ((D.mem (a := j) (x := W) rfl rfl).mpr hi)
    refine ⟨x.val,?_,_,(inputName L K A hk ht hc x I).mp hI⟩
    rw [A.supply]
    exact (L.evalIff G j x).mp v
  refine (L.branch A.supply ⟨_,hk⟩ W wb A.B.small _
    (fun i y => ∃ x, Core.graphValue A.B.r G.val i x ∧ A.B.r y.val x) ?_).mpr
      (comp G.val up data ?_)
  · intro i y
    exact evalExists L A G i _ _ fun x => D.mem (a := y.val) (x := x) rfl rfl
  · refine (L.branch A.supply ⟨_,ht⟩ W wb A.B.large
      (fun i y => ∃ x, Core.graphValue L.model.S.r G i x ∧ ∃ I : (supplier B₀).Input,
        Names x I.val ∧ y ∈ image C₀ A.E.toShort I) _ ?_).mp br
    intro i y
    apply evalExists L A G i
    intro x
    constructor
    · rintro ⟨I,hI,m⟩
      exact ⟨_,(inputName L K A hk ht hc x I).mp hI,m⟩
    · rintro ⟨J,hJ,m⟩
      obtain ⟨I,rfl⟩ := inputs C₀ J
      exact ⟨I,(inputName L K A hk ht hc x I).mpr hJ,m⟩

theorem parentFragment (R : DomainCopy.LimitRank A.B β K.V)
    (tr : ∀ i, DomainCopy.Trans A.B.s (R.stage i)) : Fragment B₀ := by
  have ZF : SetTheory.models A.B.s Core.ZF := by
    rw [A.parent]
    exact fun p h => K.zfc p (.inr h)
  have ord : IsOrdinal A.B.s β := by
    rw [A.parent]
    exact (ordinalRealize _ (fun _ => β) ()).2.1.mpr K.reg.1.1
  let e : K.model.S.X ≃ Below A.B.s K.V :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun x => by
      change P.S.r x K.V ↔ A.B.s x K.V
      rw [A.parent])
  have mem (x y : K.model.S.X) : K.model.S.r x y ↔ A.B.s (e x).val (e y).val :=
    (congrFun (congrFun A.parent x.val) y.val).symm.to_iff
  exact (CopyCut.fragment (C := B₀) ZF A.fragment β K.V ord R tr e rfl
    (Cuts.Levels.truthEquiv e mem) K.model.wf).1

theorem targetEquiv (U : Segments.Level T (A.map β)) :
    ∃ e : Below (edge A.F A.rank) (name A.F A.rank (A.const K.V,⟨A.B.κ,A.B.lt⟩)) ≃
      U.model.S.X, ∀ i, (e i).val = A.repr i.val := by
  have m (x y) : edge A.F A.rank x y ↔ T.S.r (A.repr x) (A.repr y) :=
    A.iso (Core.mem (0 : Fin 2) 1) ![x,y]
  refine ⟨Equiv.subtypeEquiv A.repr ?_,fun _ => rfl⟩
  intro i
  rw [m]
  change T.S.r _ (A.map K.V) ↔ T.S.r _ U.V
  rw [K.moveLevel U (activeElementary A) rfl]

include hk ht hc in
theorem canonical (U : Segments.Level T (A.map β)) (g : L.model.S.X)
    (hg : g.val = A.E.graph) (lt : P.S.r A.B.cut β) :
    ∃ b : Active L.model.S K.model.S U.model.S,
      b.E.graph = g ∧ b.B.κ.val = A.B.κ ∧ b.B.support.val = A.B.support ∧
      b.B.cut.val = A.B.cut ∧ ∀ i, (b.map i).val = A.map i.val := by
  let C := parentCoord L K A hk ht hc
  let E : Extender (supplier B₀) :=
    ⟨short C₀ A.E.toShort,g,graphCode L K A hk ht hc g hg,complete L K A hk ht hc⟩
  let F := short C A.F
  have uses : Uses E.toShort F := by
    intro I J h
    exact congrArg (fun d => C.j ⁻¹' d)
      (A.uses (input C I) (input C₀ J) (congrArg (fun d => C.i.symm ⁻¹' d) h))
  obtain ⟨R,tr⟩ := K.limitRank A.B A.parent lt
  have H := parentFragment L K A hk ht hc R tr
  let ρ : Rep B₀ → Ordinal.{u} := fun _ => 0
  choose c const using ExtenderTruth.constant H
  let D := fun (x : K.model.S.X) (y : P.S.X) => x.val = y
  have di : DomainCopy.Diagram K.model.S.r A.B.s D := by
    rw [A.parent]
    exact K.inclusion
  have pr : CopyCut.Presents D A.B.s K.V := by
    rw [A.parent]
    exact ⟨fun _ => ⟨_,rfl⟩,fun y => ⟨fun h => ⟨⟨y,h⟩,rfl⟩,fun ⟨x,h⟩ => h ▸ x.property⟩⟩
  obtain ⟨q,mq,cq⟩ := Transport.quotient C A.F di rfl (fun _ => rfl)
    H A.fragment R pr ρ A.rank c A.const const A.constant ⟨A.B.κ,A.B.lt⟩
  obtain ⟨e,ve⟩ := targetEquiv K A U
  have iso (x y) : edge F ρ x y ↔ U.model.S.r ((q.trans e) x) ((q.trans e) y) := by
    change _ ↔ T.S.r (e (q x)).val (e (q y)).val
    rw [ve,ve,mq]
    exact A.iso (Core.mem (0 : Fin 2) 1) ![(q x).val,(q y).val]
  have ag := L.agree K A.B A.supply A.parent hk ht hc A.agree
  refine ⟨⟨B₀,rfl,rfl,ag,E,F,uses,H,ρ,q.trans e,Cuts.Levels.truthEquiv _ iso,c,const⟩,
    rfl,rfl,rfl,rfl,fun i => ?_⟩
  let a : (B₀).Lg := ⟨(B₀).κ,(B₀).lt⟩
  exact (ve _).trans (congrArg A.repr (cq i i.val rfl a))

end Canonical

/-- Restrict a single edge before applying any smaller target cut. -/
theorem restrict : Expected.{u} := by
  intro S P T _ _ _ zs zp zt A _ α β ra rb ri lt room X Y Z sx sy sz _ _ _ _ _ _
  obtain ⟨L⟩ := Segments.existsLevel (M := S) zs ra
  obtain ⟨K⟩ := Segments.existsLevel (M := P) zp rb
  obtain ⟨U⟩ := Segments.existsLevel (M := T) zt ri
  obtain ⟨m⟩ := matchLevel L sx
  obtain ⟨n⟩ := matchLevel K sy
  obtain ⟨p⟩ := matchLevel U sz
  obtain ⟨s,hs,sa,graph⟩ := room
  have low : S.S.r A.B.support α := ra.1.1.1 _ sa _ hs.2.2.1
  have ht := (L.mem _).mpr (Segments.Level.lt (M := S) low)
  have hk := L.trans _ ht A.B.κ (by rw [← A.supply]; exact A.B.lt)
  have hc := (K.mem _).mpr (Segments.Level.lt (M := P) lt)
  let g : L.model.S.X := ⟨A.E.graph,(L.mem _).mpr graph⟩
  obtain ⟨b,bg,bk,bt,bc,bm⟩ := canonical L K A hk ht hc U g rfl lt
  have sup := L.theory b.B.support (by rw [bt]; exact low)
  have par := K.theory b.B.cut (by rw [bc]; exact lt)
  obtain ⟨d,dg,dk,dt,dc,dm⟩ := changePresentation m n p b sup par
  refine ⟨d,?_,?_,?_,?_,?_⟩
  · rw [dg,m.val,bg]; rfl
  · rw [dk,m.val]; exact congrArg S.val bk
  · rw [dt,m.val]; exact congrArg S.val bt
  · rw [dc,n.val]; exact congrArg P.val bc
  · intro i x h
    obtain ⟨j,rfl⟩ := n.e.surjective i
    rw [n.val] at h
    have eq : j.val = x := P.inj h
    rw [dm,p.val]
    exact congrArg T.val ((bm j).trans (congrArg A.map eq))

end
end PC2D1.FND06.B2RestrictActive
