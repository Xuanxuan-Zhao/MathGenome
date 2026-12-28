import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.D03_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.SpectrumCompact
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.D03_02
import Batteries.Tactic.OpenPrivate

universe w
open FirstOrder.Language
open JointFoundations.FND02 (existClause univClause)
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Core
open private extSet memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private indBy from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private cut valSem from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.LatticePoints
open private flipComp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CompactFIP
open private total filterLaws Laws Laws.mk from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.InternalPrime

namespace JointFoundations.FND07.Points
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
variable {B b a m j X R S T U F C Y : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "up4" i:max => some (some (some (some i)))

/-- A directed open cover of a closed subset has a single covering member.
Induction is on the internal enumeration of the finite subcover. -/
private theorem directedCover (H : modelsZF E) (cp : Topology.isCompact E X T)
    (cl : Topology.isClosed E X T Y) (op : incl E C T)
    (start : ∃ V, E V C)
    (dir : ∀ V W, E V C → E W C → ∃ D, E D C ∧ incl E V D ∧ incl E W D)
    (cov : Topology.covers E Y C) : ∃ V, E V C ∧ incl E Y V := by
  obtain ⟨Q,q,_⟩ := (traceTopology E H X T Y cp.1 cl.1).1
  obtain ⟨D,sub,⟨o,ho,n,hn,f,hf,hr⟩,cover⟩ :=
    (compactAmbient E H X T Y Q q).mp (compactClosed E H X T Y Q cp cl q) C op cov
  let P := fun k => ∃ V, E V C ∧ ∀ i, E i k → ∀ W, graphValue E f i W → incl E W V
  have full : P n := by
    apply indBy H ho P (k := 2)
      (bex (some 0) (ball v1 (univ ((eval (up4 1) v1 v0).imp (subset v0 v2)))))
      ![C,f] _ _ _ n hn
    · intro k
      let _ := interpret E
      simp only [satisfies,P,bex,subset,incl,ball,existClause,univClause,Formula.realize_inf,
        Formula.realize_imp,memReal,valSem,Option.elim]
      rfl
    · obtain ⟨V,v⟩ := start
      exact fun z hz => ⟨V,v,fun i hi => (hz i hi).elim⟩
    · rintro k s _ hs ⟨V,v,old⟩
      by_cases hk : E k n
      · obtain ⟨W,w,uniq⟩ := hf.1.2 k hk
        obtain ⟨Z,z,l,r⟩ := dir V W v (sub W ((hr W).mpr ⟨k,w⟩))
        refine ⟨Z,z,?_⟩
        intro i hi A g
        rcases (hs i).mp hi with prev|rfl
        · exact fun x h => l x (old i prev A g x h)
        rw [uniq A g]
        exact r
      · refine ⟨V,v,?_⟩
        intro i hi A g
        rcases (hs i).mp hi with prev|rfl
        · exact old i prev A g
        · exact (hk ((hf.1.1 _).mpr ⟨A,g⟩)).elim
  obtain ⟨V,v,h⟩ := full
  refine ⟨V,v,?_⟩
  intro x hx
  obtain ⟨W,w,e⟩ := cover x hx
  obtain ⟨i,g⟩ := (hr W).mp w
  exact h i ((hf.1.1 i).mpr ⟨W,g⟩) W g x e

private theorem localHat (H : modelsZF E) (L : boolDistribLattice E B b a m j)
    (sp : spectrum E B b a m j X R S T) (cp : Topology.isCompact E X T)
    (u : cu E X T R U) (hF : E F U) :
    ∃ x, E x B ∧ E x F ∧ ∀ G, E G X → E x G → E G U := by
  have pt := (sp.1 F).mp (u.1.2.1 F hF)
  obtain ⟨Y,_,cy⟩ := u.1.2.2
  have cl : Topology.isClosed E X T Y :=
    ⟨fun G h => ((cy G).mp h).1,U,u.1.1,flipComp u.1.2.1 cy⟩
  let neg := fun x V => ∀ G, E G V ↔ E G X ∧ ¬ E x G
  obtain ⟨C,c⟩ := cut H T (fun V => ∃ x, E x F ∧ neg x V) (n := 2)
    (bex (some 0) (exactSet (mem v0 (some (some (some 1))) ⊓ (mem v1 v0).not) v1))
    ![F,X] (by
      intro V
      let _ := interpret E
      simp only [satisfies,neg,bex,exactSet,existClause,univClause,Formula.realize_inf,
        Formula.realize_iff,Formula.realize_not,memReal,Option.elim]
      rfl)
  have single (x) (hx : E x F) : ∃ V, E V C ∧ neg x V := by
    obtain ⟨V,v⟩ := cut H X (fun G => ¬ E x G) (mem (some 0) none).not
      (fun _ : Fin 1 => x) (by
        intro G
        let _ := interpret E
        simp only [satisfies,Formula.realize_not,memReal,Option.elim])
    have s := (sp.2.2.2.1 V).mpr ⟨x,pt.1.1.1 x hx,.inr v⟩
    exact ⟨V,(c V).mpr ⟨sp.2.2.2.2.2.1 V s,x,hx,v⟩,v⟩
  obtain ⟨V,v,_⟩ := single a pt.1.1.2.1
  have dir : ∀ P Q, E P C → E Q C → ∃ D, E D C ∧ incl E P D ∧ incl E Q D := by
    intro P Q p q
    obtain ⟨x,hx,i⟩ := ((c P).mp p).2
    obtain ⟨y,hy,k⟩ := ((c Q).mp q).2
    have bx := pt.1.1.1 x hx
    have by' := pt.1.1.1 y hy
    obtain ⟨z,_,e⟩ := total H L.1.2.2.1 bx by'
    obtain ⟨D,d,l⟩ := single z (pt.1.1.2.2.2 x y z hx hy e)
    have law (G) (g : E G X) : E z G → E x G ∧ E y G := by
      obtain ⟨_,_,inf,_⟩ := filterLaws L.1 ((sp.1 G).mp g)
      exact (inf x y z bx by' e).mp
    refine ⟨D,d,?_,?_⟩
    · intro G h
      obtain ⟨g,n⟩ := (i G).mp h
      exact (l G).mpr ⟨g,fun t => n (law G g t).1⟩
    · intro G h
      obtain ⟨g,n⟩ := (k G).mp h
      exact (l G).mpr ⟨g,fun t => n (law G g t).2⟩
  have cov : Topology.covers E Y C := by
    intro G h
    obtain ⟨g,n⟩ := (cy G).mp h
    have bad : ¬ incl E F G := fun t =>
      n (u.2 F hF G g ((sp.2.2.1 F G (u.1.2.1 F hF) g).mpr t))
    unfold incl at bad
    push Not at bad
    obtain ⟨x,hx,nx⟩ := bad
    obtain ⟨W,w,k⟩ := single x hx
    exact ⟨W,w,(k G).mpr ⟨g,nx⟩⟩
  obtain ⟨D,d,sub⟩ := directedCover H cp cl (fun W h => ((c W).mp h).1) ⟨V,v⟩ dir cov
  obtain ⟨x,hx,k⟩ := ((c D).mp d).2
  exact ⟨x,pt.1.1.1 x hx,hx,fun G g t => Classical.byContradiction fun n =>
    ((k G).mp (sub G ((cy G).mpr ⟨g,n⟩))).2 t⟩

private theorem represent (H : modelsZF E) (L : boolDistribLattice E B b a m j)
    (sp : spectrum E B b a m j X R S T) (cp : Topology.isCompact E X T)
    {A z i u f : M} (K : upsetLattice E X T R A z i u)
    (map : boundedLatticeMap E B b a m j A z X i u f)
    (val : ∀ x V, graphValue E f x V ↔ E x B ∧ hat E X x V)
    (hU : E U A) : ∃ x, graphValue E f x U := by
  have cuU := (K.1 U).mp hU
  obtain ⟨C,c⟩ := cut H T (fun V => incl E V U ∧ ∃ x, graphValue E f x V) (n := 2)
    (subset v0 (some 0) ⊓ exist (eval (some (some 1)) v0 v1))
    ![U,f] (by
      intro V
      let _ := interpret E
      simp only [satisfies,subset,incl,ball,existClause,univClause,Formula.realize_inf,
        Formula.realize_imp,memReal,valSem,Option.elim]
      rfl)
  have member (x V) (g : graphValue E f x V) (sub : incl E V U) : E V C := by
    have h := map.2.1 x V ((val x V).mp g).1 g
    exact (c V).mpr ⟨((K.1 V).mp h).1.1,sub,x,g⟩
  have start := member b z map.2.2.1 (fun F h => (K.2.1 F h).elim)
  have dir : ∀ P Q, E P C → E Q C → ∃ D, E D C ∧ incl E P D ∧ incl E Q D := by
    intro P Q p q
    obtain ⟨_,subP,x,g⟩ := (c P).mp p
    obtain ⟨_,subQ,y,h⟩ := (c Q).mp q
    have hx := ((val x P).mp g).1
    have hy := ((val y Q).mp h).1
    obtain ⟨w,hw,e⟩ := total H L.1.2.2.2.1 hx hy
    obtain ⟨D,d,_⟩ := map.1.1.2 w hw
    have un := ((K.2.2.2 P Q (map.2.1 x P hx g) (map.2.1 y Q hy h)).2.2 D).mp
      (map.2.2.2.2.2 x y w P Q D hx hy e g h d)
    refine ⟨D,member w D d ?_,fun F r => (un F).mpr (.inl r),fun F r => (un F).mpr (.inr r)⟩
    exact fun F r => ((un F).mp r).elim (subP F) (subQ F)
  have cov : Topology.covers E U C := by
    intro F hF
    obtain ⟨x,hx,e,k⟩ := localHat H L sp cp cuU hF
    obtain ⟨V,g,_⟩ := map.1.1.2 x hx
    have h := ((val x V).mp g).2
    refine ⟨V,member x V g ?_,(h F).mpr ⟨cuU.1.2.1 F hF,e⟩⟩
    exact fun G r => k G ((h G).mp r).1 ((h G).mp r).2
  obtain ⟨V,v,sub⟩ := directedCover H cp cuU.1.2 (fun W h => ((c W).mp h).1)
    ⟨z,start⟩ dir cov
  obtain ⟨_,back,x,g⟩ := (c V).mp v
  have eq : V = U := extSet H fun F => ⟨back F,sub F⟩
  exact ⟨x,eq ▸ g⟩

theorem priestleyRepresentation :
    Specs.JointFoundations.FND07.Points.priestleyRepresentation_type.{w} := by
  intro M _ E H bp B b a m j L
  refine ⟨formSpectrum E H B b a m j L,?_⟩
  intro X R S T sp
  have cp := (spectrumCompact E H bp B b a m j L X R S T sp).1
  obtain ⟨sep,maps⟩ := hatMap E H B b a m j L X R S T sp
  refine ⟨⟨cp,sp.2.1,sep⟩,formUpsets E H X T R cp.1,?_⟩
  intro A z i u K
  obtain ⟨f,map,val⟩ := maps A z i u K
  have order (x y U V) (g : graphValue E f x U) (h : graphValue E f y V) :
      boolLE E m x y ↔ incl E U V := by
    obtain ⟨hx,p⟩ := (val x U).mp g
    obtain ⟨hy,q⟩ := (val y V).mp h
    constructor
    · intro le F r
      obtain ⟨pt,t⟩ := (p F).mp r
      exact (q F).mpr ⟨pt,((sp.1 F).mp pt).1.1.2.2.1 x y t hy le⟩
    · intro sub
      by_contra n
      obtain ⟨F,prime,t,s⟩ := primeFilterSeparation E H bp B b a m j L x y hx hy n
      exact s ((q F).mp (sub F ((p F).mpr ⟨(sp.1 F).mpr prime,t⟩))).2
  refine ⟨f,map,val,order,?_⟩
  intro U
  constructor
  · intro hU
    obtain ⟨x,g⟩ := represent H L sp cp K map val hU
    refine ⟨x,g,?_⟩
    intro y h
    exact L.1.2.2.2.2.2.1 y x ((val y U).mp h).1 ((val x U).mp g).1
      ((order y x U U h g).mpr fun _ t => t) ((order x y U U g h).mpr fun _ t => t)
  · rintro ⟨x,g,_⟩
    exact map.2.1 x U ((val x U).mp g).1 g

end JointFoundations.FND07.Points
