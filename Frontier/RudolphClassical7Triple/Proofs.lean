module

public import Frontier.RudolphClassical7Triple.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift
open Frontier.RudolphClassical7Local Frontier.RudolphClassical7Track Frontier.RudolphClassical7Port Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Corner
namespace Frontier.RudolphClassical7Triple

private theorem same {k l : Loop} (S : SmoothNear circle1 k) (K : Knot l) (e : EqOn k l circle1) :
    Knot k := by
  refine ⟨S,fun z hz => (e hz).symm ▸ K.round hz,
    fun _ h _ t eq => K.injective h t ((e h).symm.trans (eq.trans (e t))),?_⟩
  intro z hz
  obtain ⟨_,op,sub,d⟩ := S
  obtain ⟨_,op',sub',d'⟩ := K.smooth
  rw [same_tangent _ _ _ hz ((d.contDiffAt (op.mem_nhds (sub hz))).differentiableAt (by simp))
    ((d'.contDiffAt (op'.mem_nhds (sub' hz))).differentiableAt (by simp))
    (Eventually.of_forall fun _ p => e p)]
  exact K.regular _ hz


theorem glued {a b} (A : Upper a) (B : Lower b) : Splice a b (sumLoop a b) := by
  obtain ⟨c,S⟩ := splice A B
  have H : SmoothNear circle1 (sumLoop a b) := by
    obtain ⟨U,u,j,d⟩ := A.1.smooth
    obtain ⟨V,v,l,e⟩ := B.1.smooth
    exact ⟨U ∩ V,u.inter v,subset_inter j l,((d.mono inter_subset_left).add
      (e.mono inter_subset_right)).sub (contDiff_id.prodMk contDiff_const).contDiffOn⟩
  have q := agreement S
  exact ⟨A.1,B.1,same H S.result q,fun _ h e =>
    ⟨(S.upper _ h e).1,(q h).trans (S.upper _ h e).2⟩,fun _ h e =>
    ⟨(S.lower _ h e).1,(q h).trans (S.lower _ h e).2⟩,S.above,S.below⟩

theorem commute (a b : Loop) : sumLoop a b = sumLoop b a :=
  funext fun z => by simp [sumLoop,add_comm]

theorem assoc (a b c : Loop) : sumLoop (sumLoop a b) c = sumLoop a (sumLoop b c) :=
  funext fun z => by simp only [sumLoop]; abel

theorem ci : I ∈ circle1 := by simp [circle1]

theorem rotSum (a b : Loop) :
    rot I (sumLoop a b) = sumLoop (rot I a) (rot I b) := by
  funext z
  simp only [rot,sumLoop,smul_sub,smul_add,fix ci]

theorem unrot (k : Loop) : rot (-I) (rot I k) = k := by
  funext z
  simp [rot,smul_smul,← mul_assoc]

theorem turnJoin {a b} (ka : Knot a) (kb : Knot b)
    (A : Lower (rot I a)) (B : Upper (rot I b)) : Plus a b (sumLoop a b) := by
  have J : Splice (rot I b) (rot I a) (rot I (sumLoop a b)) := by
    rw [rotSum,commute]
    exact glued B A
  have k : Knot (sumLoop a b) := by
    simpa only [unrot] using (rotate (-I) (by simp [circle1]) J.result).1
  apply laws.2.1
  exact ⟨kb,ka,k,_,_,_,.rel _ _ (rotate _ ci kb).2,.rel _ _ (rotate _ ci ka).2,J,
    .symm _ _ (.rel _ _ (rotate _ ci k).2)⟩

theorem together {a b} (A : Upper a) (B : Upper b)
    (k : Knot (sumLoop a b)) (sep : ∀ z ∈ circle1, a z = standard z ∨ b z = standard z) :
    Upper (sumLoop a b) := by
  obtain ⟨_,u,r,p,e⟩ := A
  obtain ⟨_,v,s,q,f⟩ := B
  refine ⟨k,?_,min r s,lt_min p q,?_⟩
  · intro z hz l
    rcases sep z hz with d|d
    · rw [sumLoop,d,add_sub_cancel_left]
      exact v z hz l
    rw [sumLoop,d,add_sub_cancel_right]
    exact u z hz l
  intro z hz l
  rw [sumLoop,e z hz (lt_min_iff.mp l).1,f z hz (lt_min_iff.mp l).2,add_sub_cancel_right]

theorem disjoint {a b} (s : Splice a b (sumLoop a b)) (z) (hz : z ∈ circle1) :
    a z = standard z ∨ b z = standard z :=
  (le_total z.im 0).imp (fun p => (s.lower _ hz p).1) fun p => (s.upper _ hz p).1

theorem matching : Matching_Stmt := by
  intro a b c ka kb kc
  obtain ⟨x,i,X⟩ := corner ka 1 1 (by norm_num) (by norm_num)
  obtain ⟨y,j,Y⟩ := corner kb 1 (-1) (by norm_num) (by norm_num)
  obtain ⟨z,k,Z⟩ := corner kc (-1) (-1) (by norm_num) (by norm_num)
  have A := (sides X).1 rfl
  have B := (sides Y).1 rfl
  have C := (sides Z).2.1 rfl
  have D := (sides X).2.2.1 rfl
  have F := (sides Y).2.2.2 rfl
  have G := (sides Z).2.2.2 rfl
  have ab := turnJoin X.1 Y.1 D F
  have bc := glued B C
  have abTop : Upper (sumLoop x y) := by
    refine together A B ab.2.2.1 ?_
    intro w hw
    by_cases l : x w = standard w
    · exact .inl l
    right
    by_contra e
    obtain ⟨_,r,p,u⟩ := X
    obtain ⟨_,s,q,v⟩ := Y
    have f := (lt_min_iff.mp (u w hw l).1).2
    have g := (lt_min_iff.mp (v w hw e).1).2
    linarith
  have bcTop : Upper (rot I (sumLoop y z)) := by
    have e := (rotate _ ci bc.result).1
    rw [rotSum] at e ⊢
    refine together F G e ?_
    intro w hw
    rcases disjoint bc _ (cmul ci hw) with l|l
    · left; rw [rot,l,fix ci]
    right; rw [rot,l,fix ci]
  refine ⟨x,y,z,i,j,k,ab,actual bc,actual (glued abTop C),?_⟩
  rw [assoc]
  exact turnJoin X.1 bc.result D bcTop

theorem associative : Associative_Stmt := by
  intro a b c ab bc u v l r m n
  obtain ⟨x,y,z,i,j,k,p,q,s,t⟩ := matching l.1 r.1 r.2.1
  have f := laws.2.2.2 l p i j
  have g := laws.2.2.2 r q j k
  exact .trans _ _ _ (laws.2.2.2 m s f k) (.symm _ _ (laws.2.2.2 n t i g))

end Frontier.RudolphClassical7Triple
end

